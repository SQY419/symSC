costumes "assets/blank.svg";

onflag {
    hide;
    forever {
        ask "输入表达式";
        until app_ready == 1 {
            wait 0;
        }
        ui_input = answer();
        broadcast_and_wait "compute";
    }
}
