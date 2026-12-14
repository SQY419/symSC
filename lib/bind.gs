list bind_name;
list bind_node;
list bind_struct;
list hold_raw_txt;
var bind_count = 0;

proc bind_clear {
    delete bind_name;
    delete bind_node;
    delete bind_struct;
    delete hold_raw_txt;
    bind_count = 0;
}

proc bind_add_struct name, node, is_struct {
    local nm = norm_ident($name);
    local i = 1;
    local found = 0;
    until i > length(bind_name) {
        if bind_name[i] == nm {
            found = i;
            i = length(bind_name) + 1;
        } else {
            i++;
        }
    }
    if found > 0 {
        bind_node[found] = $node;
        bind_struct[found] = $is_struct;
    } else {
        add nm to bind_name;
        add $node to bind_node;
        add $is_struct to bind_struct;
    }
    bind_count = length(bind_name);
}

proc bind_add name, node {
    bind_add_struct $name, $node, 0;
}

func bind_is_struct_name(name) {
    local nm = norm_ident($name);
    local i = 1;
    until i > length(bind_name) {
        if bind_name[i] == nm {
            return bind_struct[i] == 1;
        }
        i++;
    }
    return false;
}

func hold_make_node(raw_txt) {
    add $raw_txt to hold_raw_txt;
    local idx = length(hold_raw_txt);
    local marker = new_node(K.Var, 0, 0, idx, 1, "__h" & idx);
    if marker != 0 {
        nd_sig[marker] = "Vh" & idx;
    }
    local h = new_node(K.Unknown, marker, idx, 0, 1, "hold");
    if h != 0 {
        nd_sig[h] = "Uh" & idx;
    }
    return h;
}

func bind_lookup(name) {
    local nm = norm_ident($name);
    local i = 1;
    until i > length(bind_name) {
        if bind_name[i] == nm {
            return bind_node[i];
        }
        i++;
    }
    return 0;
}
