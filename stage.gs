costumes "assets/empty-stage.svg" as "blank";

# ---------------------------------------------------------------------------
# Classic terminal + asker + free-canvas rendering API.
#
# Green flag runs asker.gs, which asks for an expression and broadcasts
# "compute"; printer.gs draws the terminal.  The ui_* variables below are the
# small API a hand-written UI can use instead of the asker.
# ---------------------------------------------------------------------------

var ui_input = 0;
list term_lines;
list term_styles;
var term_scroll = 0;
var term_step = 21;
# Columns per terminal line. 50 (not 51) keeps the rightmost glyph clear of
# the white margin bars that hide formula overflow.
var term_cols = 50;
var term_view = 285;
var term_top = 165;
var term_clip_x = 252;
var term_clip_top = 180;
var term_clip_bottom = 180;
var term_overscan = 24;
var term_bottom = 120;

var zm_a = "0";
var zm_b = "0";
var zm_out = "0";

list term_kind;
list term_math;
list term_heights;
# Horizontal scroll state per line: the formula's unscaled width and how far
# it is scrolled to the left (only used by math lines, 0 = left aligned).
list term_width;
# Parsed-formula cache: every math line keeps its node tree so a redraw (e.g.
# while dragging a wide formula) does not parse the LaTeX again.
list rl_tex;
list rl_size;
list rl_up;
list rl_wid;
list rl_hgt;
list rl_off;
list rl_cnt;
list rl_tok;
var rl_total = 0;
var rc_clear_pending = 0;
list term_scrollx;
var term_pending_latex = "";
var term_pending_text = "";
var term_pending_style = 2;
var cas_tex = "";
var cas_result = "";
var term_total_h = 0;
var app_ready = 0;
var stage_ready = 0;
var main_ready = 0;
var printer_ready = 0;
var drag_active = 0;
var drag_mode = 0;
var drag_line = 0;

# ---------------------------------------------------------------------------
# Hand-written-UI API.
# ---------------------------------------------------------------------------
var ui_text = "";          # linear input buffer (the UI owns the caret)
var ui_input_tex = "";     # LaTeX of ui_text, produced by on "ui_format" in printer
var ui_result = 0;        # linear result of the last compute
var ui_result_tex = 0;    # LaTeX result of the last compute
var ui_error_en = 0;      # English error text (empty on success)
var ui_pending = 0;       # optional: a UI may set this while waiting
var ui_done = 0;          # set to 1 when on "compute" has finished
var ui_ms = 0;            # compute time in milliseconds
var ui_start = 0;         # timer() taken at the start of compute

# Render request: set these and broadcast "ui_draw_formula".
var ui_req_tex = 0;
var ui_req_x = 20;        # page x (0..480)
var ui_req_y = 100;       # page y (0..360, from top)
var ui_req_size = 24;
var ui_req_style = 1;     # 1 black / 2 blue / 3 red / 4 orange
var ui_req_maxw = 420;
var ui_req_maxh = 140;

onflag {
    app_ready = 0;
    stage_ready = 0;
    main_ready = 0;
    printer_ready = 0;
    # Classic terminal geometry.
    term_top = 165;
    term_view = 285;
    term_overscan = 24;
    term_clip_x = 252;
    term_clip_top = 180;
    term_clip_bottom = 180;
    term_cols = 50;
    term_step = 21;
    switch_backdrop "blank";

    # API state.
    ui_input = "";
    ui_text = "";
    ui_input_tex = "";
    ui_result = "";
    ui_result_tex = "";
    ui_error_en = "";
    ui_pending = 0;
    ui_done = 0;
    ui_ms = 0;
    ui_start = 0;
    ui_req_tex = "";
    ui_req_x = 20;
    ui_req_y = 100;
    ui_req_size = 24;
    ui_req_style = 1;
    ui_req_maxw = 420;
    ui_req_maxh = 140;
    term_pending_text = "";
    drag_active = 0;
    drag_mode = 0;
    drag_line = 0;
    stage_ready = 1;
    broadcast "app_init";
}

# ---------------------------------------------------------------------------
# Terminal touch handling.
#
# The touch code used to be a "forever" poll in printer.gs.  It now starts from
# the "when stage clicked" hat and only runs while the pointer is held down:
# one plain broadcast per frame advances the drag state machine in printer.gs
# (waiting for each redraw would make dragging lag).
# ---------------------------------------------------------------------------
onclick {
    until not mouse_down() {
        broadcast "term_touch";
        wait 0;
    }
    broadcast "term_touch_end";
}
