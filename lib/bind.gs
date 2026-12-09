list bind_name;
list bind_node;
var bind_count = 0;

proc bind_clear {
    delete bind_name;
    delete bind_node;
    bind_count = 0;
}

proc bind_add name, node {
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
    } else {
        add nm to bind_name;
        add $node to bind_node;
    }
    bind_count = length(bind_name);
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
