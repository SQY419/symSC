costumes "assets/glyphs/ascii_032.svg" as "space", "assets/glyphs/ascii_033.svg" as "!", "assets/glyphs/ascii_034.svg" as "\"", "assets/glyphs/ascii_035.svg" as "#", "assets/glyphs/ascii_036.svg" as "$", "assets/glyphs/ascii_037.svg" as "%", "assets/glyphs/ascii_038.svg" as "&", "assets/glyphs/ascii_039.svg" as "'", "assets/glyphs/ascii_040.svg" as "(", "assets/glyphs/ascii_041.svg" as ")", "assets/glyphs/ascii_042.svg" as "*", "assets/glyphs/ascii_043.svg" as "+", "assets/glyphs/ascii_044.svg" as ",", "assets/glyphs/ascii_045.svg" as "-", "assets/glyphs/ascii_046.svg" as ".", "assets/glyphs/ascii_047.svg" as "/", "assets/glyphs/ascii_048.svg" as "0", "assets/glyphs/ascii_049.svg" as "1", "assets/glyphs/ascii_050.svg" as "2", "assets/glyphs/ascii_051.svg" as "3", "assets/glyphs/ascii_052.svg" as "4", "assets/glyphs/ascii_053.svg" as "5", "assets/glyphs/ascii_054.svg" as "6", "assets/glyphs/ascii_055.svg" as "7", "assets/glyphs/ascii_056.svg" as "8", "assets/glyphs/ascii_057.svg" as "9", "assets/glyphs/ascii_058.svg" as ":", "assets/glyphs/ascii_059.svg" as ";", "assets/glyphs/ascii_060.svg" as "<", "assets/glyphs/ascii_061.svg" as "=", "assets/glyphs/ascii_062.svg" as ">", "assets/glyphs/ascii_063.svg" as "?", "assets/glyphs/ascii_064.svg" as "@", "assets/glyphs/ascii_065.svg" as "A", "assets/glyphs/ascii_066.svg" as "B", "assets/glyphs/ascii_067.svg" as "C", "assets/glyphs/ascii_068.svg" as "D", "assets/glyphs/ascii_069.svg" as "E", "assets/glyphs/ascii_070.svg" as "F", "assets/glyphs/ascii_071.svg" as "G", "assets/glyphs/ascii_072.svg" as "H", "assets/glyphs/ascii_073.svg" as "I", "assets/glyphs/ascii_074.svg" as "J", "assets/glyphs/ascii_075.svg" as "K", "assets/glyphs/ascii_076.svg" as "L", "assets/glyphs/ascii_077.svg" as "M", "assets/glyphs/ascii_078.svg" as "N", "assets/glyphs/ascii_079.svg" as "O", "assets/glyphs/ascii_080.svg" as "P", "assets/glyphs/ascii_081.svg" as "Q", "assets/glyphs/ascii_082.svg" as "R", "assets/glyphs/ascii_083.svg" as "S", "assets/glyphs/ascii_084.svg" as "T", "assets/glyphs/ascii_085.svg" as "U", "assets/glyphs/ascii_086.svg" as "V", "assets/glyphs/ascii_087.svg" as "W", "assets/glyphs/ascii_088.svg" as "X", "assets/glyphs/ascii_089.svg" as "Y", "assets/glyphs/ascii_090.svg" as "Z", "assets/glyphs/ascii_091.svg" as "[", "assets/glyphs/ascii_092.svg" as "\\", "assets/glyphs/ascii_093.svg" as "]", "assets/glyphs/ascii_094.svg" as "^", "assets/glyphs/ascii_095.svg" as "_", "assets/glyphs/ascii_096.svg" as "`", "assets/glyphs/ascii_097.svg" as "a", "assets/glyphs/ascii_098.svg" as "b", "assets/glyphs/ascii_099.svg" as "c", "assets/glyphs/ascii_100.svg" as "d", "assets/glyphs/ascii_101.svg" as "e", "assets/glyphs/ascii_102.svg" as "f", "assets/glyphs/ascii_103.svg" as "g", "assets/glyphs/ascii_104.svg" as "h", "assets/glyphs/ascii_105.svg" as "i", "assets/glyphs/ascii_106.svg" as "j", "assets/glyphs/ascii_107.svg" as "k", "assets/glyphs/ascii_108.svg" as "l", "assets/glyphs/ascii_109.svg" as "m", "assets/glyphs/ascii_110.svg" as "n", "assets/glyphs/ascii_111.svg" as "o", "assets/glyphs/ascii_112.svg" as "p", "assets/glyphs/ascii_113.svg" as "q", "assets/glyphs/ascii_114.svg" as "r", "assets/glyphs/ascii_115.svg" as "s", "assets/glyphs/ascii_116.svg" as "t", "assets/glyphs/ascii_117.svg" as "u", "assets/glyphs/ascii_118.svg" as "v", "assets/glyphs/ascii_119.svg" as "w", "assets/glyphs/ascii_120.svg" as "x", "assets/glyphs/ascii_121.svg" as "y", "assets/glyphs/ascii_122.svg" as "z", "assets/glyphs/ascii_123.svg" as "{", "assets/glyphs/ascii_124.svg" as "|", "assets/glyphs/ascii_125.svg" as "}", "assets/glyphs/ascii_126.svg" as "~", "assets/glyphs/cdot.svg" as "cdot", "assets/glyphs/pi.svg" as "pi", "assets/glyphs/big_int.svg" as "big_int", "assets/glyphs/parenL2.svg" as "parenL2", "assets/glyphs/parenR2.svg" as "parenR2", "assets/glyphs/parenL3.svg" as "parenL3", "assets/glyphs/parenR3.svg" as "parenR3", "assets/glyphs/sym_sqrt.svg" as "√", "assets/glyphs/sym_int.svg" as "∫", "assets/glyphs/sym_sum.svg" as "Σ", "assets/glyphs/sym_prod.svg" as "∏", "assets/glyphs/sym_inf.svg" as "∞", "assets/glyphs/sym_pi.svg" as "π", "assets/glyphs/sym_partial.svg" as "∂", "assets/glyphs/sym_arrow.svg" as "→", "assets/glyphs/sym_back.svg" as "←", "assets/glyphs/infty.svg" as "infty", "assets/glyphs/complex_i.svg" as "complex_i";

%include lib/stex
%include lib/restex


# Terminal print engine.  The sprite is hidden; stamp still draws hidden sprites.
# Font metrics baked into the costumes:
#   advance = 19.2px at size 100, line height = 47.36px
#   print size 45 -> advance 9.0, line step 24 in render_term
var print_x = 0;
var print_idx = 0;
# Horizontal clip window (set by the math renderer to the terminal viewport).
var print_clip_on = 0;
var print_clip_lo = 0;
var print_clip_hi = 0;
var term_size = 45;
var term_x = 228;
var term_y = 165;
# Width of the formula viewport (the 50 terminal columns).
var term_w = 456;

# Same custom block as print (1).sb3, with the space costume corrected to the
# actual "space" costume instead of "~".
nowarp proc print_text text, size, x, y {
    switch_costume "space";
    # Glyph costumes carry a 2x canvas (and 2x ink) for extra raster
    # resolution, so the costume is stamped at half the requested size; the
    # cell positions below stay in unscaled stage units.
    set_size $size * 0.5;
    print_x = $x + $size / 10;
    print_idx = 0;
    repeat length($text) {
        print_idx++;
        local ch = $text[print_idx];
        if ch == " " {
            switch_costume "space";
        } elif (ch >= "!" and ch <= "~") or (ch in "√∫Σ∏∞π∂→←") {
            switch_costume ch;
        } else {
            switch_costume "?";
        }
        if print_clip_on == 0 or (print_x >= print_clip_lo and print_x <= print_clip_hi) {
            goto print_x, $y - $size * 0.16;
            stamp;
        }
        print_x += $size / 5;
    }
}

proc set_style style {
    if $style == 1 {
        # input: black
        set_color_effect 0;
        set_brightness_effect 0 - 100;
        set_ghost_effect 0;
    } elif $style == 2 {
        # result: blue (red base, hue 240 deg = 133.33 on Scratch's 0..200 scale)
        set_color_effect 133.33;
        set_brightness_effect 0;
        set_ghost_effect 0;
    } elif $style == 3 {
        # error: red
        set_color_effect 0;
        set_brightness_effect 0;
        set_ghost_effect 0;
    } elif $style == 4 {
        # In/Out label: Mathematica orange
        set_color_effect 11;
        set_brightness_effect 0;
        set_ghost_effect 0;
    } else {
        # hints/help/header: gray (black + ghost 50)
        set_color_effect 0;
        set_brightness_effect 0 - 100;
        set_ghost_effect 50;
    }
}

proc term_total_p {
    local i = 1;
    local total = 0;
    until i > length(term_heights) {
        total += term_heights[i];
        i += 1;
    }
    term_total_h = total;
}

proc term_scroll_bottom_p {
    term_total_p;
    term_scroll = term_total_h - term_view + term_overscan;
    if term_scroll < 0 {
        term_scroll = 0;
    }
}

proc term_evict_5000 {
    until length(term_lines) <= 5000 {
        delete term_lines[1];
        delete term_styles[1];
        delete term_kind[1];
        delete term_math[1];
        delete term_heights[1];
        delete term_width[1];
        delete term_scrollx[1];
        if drag_line > 0 {
            drag_line -= 1;
            if drag_line < 1 {
                drag_line = 0;
                drag_active = 0;
                drag_mode = 0;
            }
        }
    }
}

func printer_ascii_char(c) {
    if $c >= " " and $c <= "~" {
        return $c;
    }
    return "?";
}

proc term_append_plain_p text, style {
    local line = "";
    local i = 1;
    until i > length($text) {
        line &= printer_ascii_char($text[i]);
        if length(line) == term_cols or i == length($text) {
            add line to term_lines;
            add $style to term_styles;
            add 0 to term_kind;
            add "" to term_math;
            add term_step to term_heights;
            add 0 to term_width;
            add 0 to term_scrollx;
            line = "";
        }
        i++;
    }
    if length($text) == 0 {
        add "" to term_lines;
        add $style to term_styles;
        add 0 to term_kind;
        add "" to term_math;
        add term_step to term_heights;
        add 0 to term_width;
        add 0 to term_scrollx;
    }
    term_evict_5000;
    term_scroll_bottom_p;
}

proc render_term {
    if rc_clear_pending == 1 {
        rt_cache_clear;
        drag_active = 0;
        drag_mode = 0;
        drag_line = 0;
        rc_clear_pending = 0;
    }
    erase_all;
    # The formula may overshoot the viewport by a few pixels; the overflow is
    # covered by the two white bars drawn once at the end.
    print_clip_on = 1;
    print_clip_lo = 0 - term_clip_x;
    print_clip_hi = term_clip_x;
    local i = 1;
    local y = term_top + term_scroll;
    until i > length(term_lines) or y < -240 {
        local h = term_heights[i];
        if term_kind[i] == 1 {
            # Math lines may be dragged partly off-stage: keep drawing while
            # ymin < 200 and ymax > -200, so a formula that is clipped at the
            # top/bottom edge still shows its visible part.
            if y > -200 and y - h < 200 {
                # Short formulas stay centred; wide ones are drawn at their
                # natural size, left aligned, and can be dragged sideways.
                local mw = term_width[i];
                local mx = 0 - mw / 2;
                if mw > term_w {
                    mx = 0 - term_x - term_scrollx[i];
                }
                local hit = restex_replay(term_math[i], term_size, mx, y, term_styles[i]);
                if hit == 0 {
                    restex_render term_math[i], term_size, mx, y, term_styles[i];
                }
                if mw > term_w {
                    term_scrollbar i, y - h + 4;
                }
            }
        } elif term_styles[i] != 1 and y <= term_clip_top and y - h >= 0 - term_clip_bottom {
            set_style term_styles[i];
            local tx = 0 - term_x;
            if term_styles[i] == 2 {
                tx = 0 - length(term_lines[i]) * term_size * 0.1;
            }
            print_text term_lines[i], term_size, tx, y;
        }
        y -= h;
        i++;
    }
    # Hide the few pixels that overshoot the terminal's viewport.
    set_pen_color "#ffffff";
    set_pen_size 24;
    pen_up; goto 0 - 240, 190; pen_down; goto 0 - 240, -190; pen_up;
    pen_up; goto 243, 190; pen_down; goto 243, -190; pen_up;

    # Black input/prompt lines are drawn after the white margin masks, so a
    # line inside -240..240 is never clipped by the internal viewport.
    set_pen_color "#000000";
    local bj = 1;
    local by = term_top + term_scroll;
    until bj > length(term_lines) or by < -240 {
        local bh = term_heights[bj];
        if term_kind[bj] != 1 and term_styles[bj] == 1 and by > -240 and by - bh < 240 {
            set_style 1;
            print_clip_on = 0;
            print_text term_lines[bj], term_size, 0 - term_x, by;
            print_clip_on = 1;
        }
        by -= bh;
        bj++;
    }
}

proc term_add_math_impl {
    local fallback = term_pending_text;
    if length(fallback) == 0 { fallback = term_pending_latex; }
    term_pending_text = "";
    if length(term_pending_latex) > 2000 {
        term_append_plain_p fallback, term_pending_style;
        return 0;
    }
    restex_measure term_pending_latex, term_size;
    if length(rt_err) > 0 or rt_height == 0 {
        term_append_plain_p fallback, term_pending_style;
    } else {
        # One blank text line between the prompt line and the typeset result.
        add "" to term_lines;
        add 0 to term_styles;
        add 0 to term_kind;
        add "" to term_math;
        add 21 to term_heights;
        add 0 to term_width;
        add 0 to term_scrollx;
        add "" to term_lines;
        add term_pending_style to term_styles;
        add 1 to term_kind;
        add term_pending_latex to term_math;
        # Wide formulas get a scrollbar below them, so their line keeps a
        # little extra room: the bar must not touch radicals/descenders.
        local mh = rt_height + 4;
        if rt_ew[rt_ret] > term_w { mh = rt_height + 12; }
        add mh to term_heights;
        add rt_ew[rt_ret] to term_width;
        add 0 to term_scrollx;
        term_evict_5000;
        term_scroll_bottom_p;
    }
}

on "term_add_math" {
    term_add_math_impl;
}

proc scroll_drag dy {
    term_scroll += $dy;
    if term_scroll < 0 {
        term_scroll = 0;
    }
    term_total_p;
    local max_scroll = term_total_h - term_view + term_overscan;
    if max_scroll < 0 {
        max_scroll = 0;
    }
    if term_scroll > max_scroll {
        term_scroll = max_scroll;
    }
    render_term;
}

proc drag_to mouse_y_now {
    local dy = $mouse_y_now - drag_last_y;
    if dy != 0 {
        drag_last_y = $mouse_y_now;
        scroll_drag dy;
    }
}

var drag_last_y = 0;
var drag_press_x = 0;
var drag_press_y = 0;
var drag_scroll0 = 0;
var drag_dx = 0;
var drag_dy = 0;
# Set while one "term_touch" tick is running, so a slow redraw cannot stack a
# second copy of the state machine.
var touch_busy = 0;

# Index of the terminal line under a stage y coordinate (0 when none).
func term_line_at(my) {
    local i = 1;
    local y = term_y + term_scroll;
    until i > length(term_heights) {
        local h = term_heights[i];
        if $my <= y and $my >= y - h { return i; }
        y -= h;
        i += 1;
    }
    return 0;
}

# Top y coordinate of a terminal line.
func term_line_top(idx) {
    local i = 1;
    local y = term_y + term_scroll;
    until i >= $idx {
        y -= term_heights[i];
        i += 1;
    }
    return y;
}

# y coordinate of the scrollbar drawn under a math line.
func term_bar_y(idx) {
    return term_line_top($idx) - term_heights[$idx] + 4;
}

# Can the line under the press point be dragged sideways?
func term_hz_ok() {
    if drag_line < 1 or drag_line > length(term_width) { return false; }
    if term_kind[drag_line] != 1 { return false; }
    return term_width[drag_line] > term_w;
}

proc drag_hz {
    if drag_line < 1 or drag_line > length(term_width) or term_kind[drag_line] != 1 {
        drag_active = 0;
        drag_mode = 0;
        drag_line = 0;
        return 0;
    }
    local maxs = term_width[drag_line] - term_w;
    if maxs <= 0 { return 0; }
    local s = drag_scroll0 - (mouse_x() - drag_press_x);
    if s < 0 { s = 0; }
    if s > maxs { s = maxs; }
    if term_scrollx[drag_line] != s {
        term_scrollx[drag_line] = s;
        render_term;
    }
}

# Move the formula so that the scrollbar thumb follows the finger.
proc drag_bar_to {
    if drag_line < 1 or drag_line > length(term_width) or term_kind[drag_line] != 1 {
        drag_active = 0;
        drag_mode = 0;
        drag_line = 0;
        return 0;
    }
    local w = term_width[drag_line];
    local maxs = w - term_w;
    if maxs <= 0 { return 0; }
    local tw = term_w * term_w / w;
    if tw < 30 { tw = 30; }
    local denom = term_w - tw;
    local t = 0;
    if denom > 0 { t = (mouse_x() + term_w / 2 - tw / 2) / denom; }
    if t < 0 { t = 0; }
    if t > 1 { t = 1; }
    local s = t * maxs;
    if term_scrollx[drag_line] != s {
        term_scrollx[drag_line] = s;
        render_term;
    }
}

# Grey scrollbar under the formula that is being dragged.
proc term_scrollbar line, y {
    local w = term_width[$line];
    local maxs = w - term_w;
    if maxs <= 0 { return 0; }
    local x0 = 0 - term_x;
    local sx = term_scrollx[$line];
    local tw = term_w * term_w / w;
    if tw < 30 { tw = 30; }
    local tx = x0 + sx / maxs * (term_w - tw);
    set_pen_color "#c8c8c8";
    set_pen_size 1.5;
    pen_up; goto x0, $y; pen_down; goto x0 + term_w, $y; pen_up;
    set_pen_color "#6a6a6a";
    set_pen_size 1.5;
    pen_up; goto tx, $y; pen_down; goto tx + tw, $y; pen_up;
}

onflag {
    hide;
}

on "app_init" {
    until stage_ready == 1 {
        wait 0;
    }
    hide;
    touch_busy = 0;
    drag_mode = 0;
    drag_line = 0;
    drag_active = 0;
    print_clip_on = 0;
    print_clip_lo = 0 - term_clip_x;
    print_clip_hi = term_clip_x;
    printer_ready = 1;
    if main_ready == 1 {
        app_ready = 1;
    }
}

# ---------------------------------------------------------------------------
# Terminal touch handling (driven by the stage).
#
# The stage's "when stage clicked" hat broadcasts "term_touch" once per frame
# while the pointer is down, and "term_touch_end" when it is released.  A plain
# broadcast is intentional: waiting for every frame's pen redraw (broadcast and
# wait) is what makes dragging lag.  One call below advances the drag state
# machine by one frame; the drawing stays here because printer.gs owns the
# glyphs, the pen and the hit tests.
# ---------------------------------------------------------------------------
on "term_touch" {
    # A redraw can outlast a frame; drop the extra ticks instead of running two
    # copies of the state machine at once.
    if touch_busy == 0 {
        touch_busy = 1;
        term_touch_poll;
        touch_busy = 0;
    }
}

on "term_touch_end" {
    touch_busy = 0;
    drag_mode = 0;
    drag_line = 0;
    drag_active = 0;
}

proc term_touch_poll {
    if mouse_down() {
        if drag_active == 0 {
            drag_active = 1;
            drag_press_x = mouse_x();
            drag_press_y = mouse_y();
            drag_last_y = mouse_y();
            drag_mode = 0;
            drag_line = term_line_at(mouse_y());
            drag_scroll0 = 0;
            if drag_line > 0 and term_kind[drag_line] == 1 and term_width[drag_line] > term_w {
                drag_scroll0 = term_scrollx[drag_line];
                # Pressing the scrollbar itself moves the formula by the
                # finger's horizontal position.
                if abs(mouse_y() - term_bar_y(drag_line)) <= 9 and abs(mouse_x()) <= term_w / 2 {
                    drag_mode = 3;
                    drag_bar_to;
                }
            }
        } elif drag_mode == 0 {
            drag_dx = mouse_x() - drag_press_x;
            drag_dy = mouse_y() - drag_press_y;
            if abs(drag_dx) > 4 or abs(drag_dy) > 4 {
                if term_hz_ok() and abs(drag_dx) > abs(drag_dy) {
                    drag_mode = 1;
                } else {
                    drag_mode = 2;
                    drag_last_y = mouse_y();
                }
            }
        } elif drag_mode == 3 {
            drag_bar_to;
        } elif drag_mode == 1 {
            drag_hz;
        } else {
            drag_to mouse_y();
        }
    } else {
        drag_mode = 0;
        drag_line = 0;
        drag_active = 0;
    }
}

on "term_render" {
    render_term;
}

# ---------------------------------------------------------------------------
# TeX renderer: consumes the render_stex command stream from lib/stex.gs
# and draws it with the terminal's ASCII glyphs + pen.
# ---------------------------------------------------------------------------
var tex_origin_x = 0;
var tex_origin_y = 120;
var tex_style = 2;
var tex_height = 0;
var tex_draw_i = 1;

proc tex_pen_style style {
    if $style == 3 {
        set_pen_color "#cc2222";
    } elif $style == 1 {
        set_pen_color "#111111";
    } else {
        set_pen_color "#1f4fd1";
    }
    set_pen_hue 0;
}

proc tex_draw_line x1, y1, x2, y2, w {
    pen_up;
    goto $x1, $y1;
    pen_down;
    set_pen_size $w;
    goto $x2, $y2;
    pen_up;
}

proc tex_draw_fence bx, by, h, d, dir, kind, fsz {
    local top = $by + $h;
    local bottom = $by - $d;
    local mid = (top + bottom) / 2;
    local penw = $fsz / 110;
    tex_pen_style tex_style;
    if $kind == "|" {
        tex_draw_line $bx, top, $bx, bottom, penw;
    } elif $kind == "[" or $kind == "]" {
        local tick = $fsz * 0.10;
        local sx = $bx + tick;
        if $kind == "]" { sx = $bx - tick; }
        tex_draw_line $bx, top, $bx, bottom, penw;
        tex_draw_line $bx, top, sx, top, penw;
        tex_draw_line $bx, bottom, sx, bottom, penw;
    } elif $kind == "f" or $kind == "r" {
        local tick = $fsz * 0.10;
        local sx = $bx + $dir * tick;
        tex_draw_line $bx, top, $bx, bottom, penw;
        if $kind == "f" {
            tex_draw_line $bx, bottom, sx, bottom, penw;
        } else {
            tex_draw_line $bx, top, sx, top, penw;
        }
    } elif $kind == "<" or $kind == ">" {
        local w = $fsz * 0.16;
        tex_draw_line $bx, top, $bx + $dir * w, mid, penw;
        tex_draw_line $bx + $dir * w, mid, $bx, bottom, penw;
    } elif $kind == "{" or $kind == "}" {
        local w = $fsz * 0.12;
        local steps = 8;
        local i = 0;
        pen_up;
        goto $bx, top;
        pen_down;
        set_pen_size penw;
        repeat steps {
            i += 1;
            local t = i / steps;
            goto $bx + $dir * w * sin(180 * t), top - (top - mid) * t;
        }
        goto $bx, mid;
        i = 0;
        repeat steps {
            i += 1;
            local t = i / steps;
            goto $bx + $dir * w * sin(180 * (1 - t)), mid - (mid - bottom) * t;
        }
        pen_up;
    } else {
        local rx = $fsz * 0.13;
        local ry = (top - bottom) / 2;
        local steps = 14;
        local i = 0;
        pen_up;
        goto $bx, top;
        pen_down;
        set_pen_size penw;
        repeat steps {
            i += 1;
            local a = 90 - 180 * i / steps;
            goto $bx + $dir * rx * cos(a), mid + ry * sin(a);
        }
        pen_up;
    }
}

proc tex_draw_root bx, by, h, d, width, fsz {
    local penw = $fsz / 120;
    local x0 = $bx + $fsz * 0.04;
    local x1 = $bx + $fsz * 0.16;
    local x2 = $bx + $fsz * 0.30;
    local ytop = $by + $h + 1;
    tex_pen_style tex_style;
    tex_draw_line x0, $by + $fsz * 0.08, x1, $by - $d, penw;
    tex_draw_line x1, $by - $d, x2, ytop, penw;
    tex_draw_line x2, ytop, $bx + $width, ytop, penw;
}

proc tex_draw_over bx, by, h, d, width, fsz, kind {
    tex_pen_style tex_style;
    local y = $by + $h + 2;
    local x2 = $bx + $width;
    local ax = x2 - ($fsz * 0.08);
    local ay1 = y + ($fsz * 0.05);
    local ay2 = y - ($fsz * 0.05);
    tex_draw_line $bx, y, x2, y, $fsz / 120;
    if $kind == 0 {
        tex_draw_line x2, y, ax, ay1, $fsz / 120;
        tex_draw_line x2, y, ax, ay2, $fsz / 120;
    }
}

proc tex_draw {
    tex_draw_i = 1;
    until tex_draw_i > length(render_stex) {
        local kind = render_stex[tex_draw_i];
        if kind == "Text" {
            tex_draw_i += 1;
            local fsz = render_stex[tex_draw_i];
            tex_draw_i += 1;
            local units = render_stex[tex_draw_i];
            tex_draw_i += 1;
            local text = render_stex[tex_draw_i];
            tex_draw_i += 1;
            local x = tex_origin_x + render_stex[tex_draw_i];
            tex_draw_i += 1;
            local y = tex_origin_y + render_stex[tex_draw_i];
            tex_draw_i += 4;
            set_style tex_style;
            print_text text, fsz, x - fsz / 10, y;
        } elif kind == "FracLine" {
            tex_draw_i += 1;
            local fsz = render_stex[tex_draw_i];
            tex_draw_i += 1;
            local units = render_stex[tex_draw_i];
            tex_draw_i += 1;
            local x = tex_origin_x + render_stex[tex_draw_i];
            tex_draw_i += 1;
            local y = tex_origin_y + render_stex[tex_draw_i];
            tex_draw_i += 1;
            local width = render_stex[tex_draw_i];
            tex_draw_i += 1;
            tex_pen_style tex_style;
            tex_draw_line x, y + fsz * 0.0875, x + width, y + fsz * 0.0875, fsz / 120;
        } elif kind == "RootSym" {
            tex_draw_i += 1;
            local fsz = render_stex[tex_draw_i];
            tex_draw_i += 1;
            local units = render_stex[tex_draw_i];
            tex_draw_i += 1;
            local x = tex_origin_x + render_stex[tex_draw_i];
            tex_draw_i += 1;
            local y = tex_origin_y + render_stex[tex_draw_i];
            tex_draw_i += 1;
            local h = render_stex[tex_draw_i];
            tex_draw_i += 1;
            local d = render_stex[tex_draw_i];
            tex_draw_i += 1;
            local width = render_stex[tex_draw_i];
            tex_draw_i += 1;
            tex_draw_root x, y, h, d, width, fsz;
        } elif kind == "()" {
            tex_draw_i += 1;
            local fsz = render_stex[tex_draw_i];
            tex_draw_i += 1;
            local units = render_stex[tex_draw_i];
            tex_draw_i += 1;
            local x = tex_origin_x + render_stex[tex_draw_i];
            tex_draw_i += 1;
            local y = tex_origin_y + render_stex[tex_draw_i];
            tex_draw_i += 1;
            local h = render_stex[tex_draw_i];
            tex_draw_i += 1;
            local width = render_stex[tex_draw_i];
            tex_draw_i += 1;
            local dir = render_stex[tex_draw_i];
            tex_draw_i += 1;
            local fkind = render_stex[tex_draw_i];
            tex_draw_i += 1;
            local d = render_stex[tex_draw_i];
            tex_draw_i += 1;
            tex_draw_fence x, y, h, d, dir, fkind, fsz;
        } elif kind == "gb" {
            tex_draw_i += 3;
        } elif "-over" in kind {
            tex_draw_i += 1;
            local fsz = render_stex[tex_draw_i];
            tex_draw_i += 1;
            local units = render_stex[tex_draw_i];
            tex_draw_i += 1;
            local x = tex_origin_x + render_stex[tex_draw_i];
            tex_draw_i += 1;
            local y = tex_origin_y + render_stex[tex_draw_i];
            tex_draw_i += 1;
            local h = render_stex[tex_draw_i];
            tex_draw_i += 1;
            local d = render_stex[tex_draw_i];
            tex_draw_i += 1;
            local width = render_stex[tex_draw_i];
            tex_draw_i += 1;
            tex_draw_over x, y, h, d, width, fsz, 1 - (kind == "-over0");
        } else {
            tex_draw_i += 1;
        }
    }
}

proc tex_measure latex, fsz {
    tex3 = $fsz;
    tex_error = "";
    latexstex $latex, 1;
    tex_height = 0;
    if length(tex_error) > 0 {
        tex_height = 0;
    } else {
        _457;
        if length(tex_error) > 0 {
            tex_height = 0;
        } else {
            local i = 1;
            local m = 0;
            until i > length(temp24) {
                local hh = temp24[i] + temp26[i];
                if hh > m { m = hh; }
                i += 1;
            }
            tex_height = m;
        }
    }
}

proc tex_render latex, fsz, x, y, style {
    tex3 = $fsz;
    tex_style = $style;
    tex_origin_x = $x;
    tex_origin_y = $y;
    tex_error = 0;
    latexstex $latex, 1;
    if length(tex_error) > 0 {
        return 0;
    }
    _457;
    if length(tex_error) > 0 {
        return 0;
    }
    tex_height = temp24[1] + temp26[1];
    tex_draw;
    return 1;
}

# ---------------------------------------------------------------------------
# Free-canvas reSTeX rendering service for hand-written UIs.
#
# A UI sprite sets ui_req_* on the Stage and broadcasts "ui_draw_formula";
# printer.gs owns all glyph costumes, so the actual drawing happens here.
# Coordinates are page coordinates (0..480, 0..360 from the top).
# ---------------------------------------------------------------------------

var ui_math_ok = 0;
var ui_math_w = 0;
var ui_math_h = 0;
var ui_math_size = 0;

proc ui_measure_formula tex, base_size, max_w, max_h {
    ui_math_ok = 0;
    ui_math_w = 0;
    ui_math_h = 0;
    ui_math_size = $base_size;
    local size = $base_size;
    restex_measure_only $tex, size;
    if length(rt_err) == 0 {
        local w = rt_ew[rt_ret];
        local h = rt_height;
        if w > $max_w {
            size = size * $max_w / w;
            if size < 8 { size = 8; }
            restex_measure_only $tex, size;
            if length(rt_err) == 0 {
                w = rt_ew[rt_ret];
                h = rt_height;
            }
        }
        if length(rt_err) == 0 and h > $max_h {
            size = size * $max_h / h;
            if size < 8 { size = 8; }
            restex_measure_only $tex, size;
            if length(rt_err) == 0 {
                w = rt_ew[rt_ret];
                h = rt_height;
            }
        }
        if length(rt_err) == 0 {
            ui_math_ok = 1;
            ui_math_w = w;
            ui_math_h = h;
            ui_math_size = size;
        }
    }
}

proc restex_render_ui latex, size, x, top, style {
    delete restex_debug;
    rt_size = $size;
    rt_track_depth = 0;
    rt_fdepth = 0;
    rt_frac_seen = 0;
    add "RESTEX" to restex_debug;
    rt_parse $latex;
    if length(rt_err) == 0 {
        rt_root_size = $size;
        rt_layout rt_ret, $size;
        rt_est_widths rt_ret;
        rt_height = rt_up[rt_ret] + rt_dn[rt_ret];
        local saved_clip_on = print_clip_on;
        local saved_clip_lo = print_clip_lo;
        local saved_clip_hi = print_clip_hi;
        print_clip_on = 0;
        print_clip_lo = 0 - 400;
        print_clip_hi = 400;
        local base = $top - rt_up[rt_ret];
        rt_draw rt_ret, $x + 1, base, $style;
        print_clip_on = saved_clip_on;
        print_clip_lo = saved_clip_lo;
        print_clip_hi = saved_clip_hi;
    }
}

proc ui_draw_formula_top tex, base_size, max_w, max_h, x, top_y, style {
    ui_measure_formula $tex, $base_size, $max_w, $max_h;
    if ui_math_ok == 1 {
        restex_render_ui $tex, ui_math_size, $x - 240, 180 - $top_y, $style;
    }
}

on "ui_draw_formula" {
    ui_draw_formula_top ui_req_tex, ui_req_size, ui_req_maxw, ui_req_maxh, ui_req_x, ui_req_y, ui_req_style;
}

on "ui_erase_pen" {
    erase_all;
}
