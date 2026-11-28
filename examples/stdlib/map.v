From Stdlib Require Import String ZArith.
From shift_reset.core Require Import syntax syntax_notation coerce.

Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope term_scope.

Example Map :=
  <{ fun "K" =>
       let "empty" := `"Leaf" in
       let "is_empty" "m" :=
         match "m" with
         | `"Leaf" => true
         | `"Node" _ => false
         end
       in
       let "member" ("k", "m") :=
         let fix "go" "m" :=
           match "m" with
           | `"Leaf" => false
           | `"Node" `("l", "k'", _, "r", _) =>
               match by ("K".`"compare" ("k", "k'")) with
               | `"Lt" => "go" "l"
               | `"Eq" => true
               | `"Gt" => "go" "r"
               end
           end
         in
         "go" "m"
       in
       let "find" ("k", "m") :=
         let fix "go" "m" :=
           match "m" with
           | `"Leaf" => Inl ()
           | `"Node" `("l", "k'", "v", "r", _) =>
               match by ("K".`"compare" ("k", "k'")) with
               | `"Lt" => "go" "l"
               | `"Eq" => Inr "v"
               | `"Gt" => "go" "r"
               end
           end
         in
         "go" "m"
       in
       let "height" "m" :=
         match "m" with
         | `"Leaf" => 0
         | `"Node" `(_, _, _, _, "h") => "h"
         end
       in
       let "node" `("l", "k", "v", "r") :=
         let "lh" := "height" "l" in
         let "rh" := "height" "r" in
         `"Node" `("l", "k", "v", "r", by (if "lh" > "rh" then "lh" else "rh") + 1)
       in
       let "ne_unnode" "m" :=
         match "m" with
         | `"Leaf" => raise `"Empty"
         | `"Node" `("l", "k", "v", "r", _) => `("l", "k", "v", "r")
         end
       in
       let "balance" `("l", "k", "v", "r") :=
         let "lh" := "height" "l" in
         let "rh" := "height" "r" in
         if "lh" > "rh" + 2 then
           let `("ll", "lk", "lv", "lr") := "ne_unnode" "l" in
           if by ("height" "ll") >= by ("height" "lr") then
             let "lr'" := "node" `("lr", "k", "v", "r") in
             "node" `("ll", "lk", "lv", "lr'")
           else
             let `("lrl", "lrk", "lrv", "lrr") := "ne_unnode" "lr" in
             let "lrl'" := "node" `("ll", "lk", "lv", "lrl") in
             let "lrr'" := "node" `("lrr", "k", "v", "r") in
             "node" `("lrl'", "lrk", "lrv", "lrr'")
         else
           if "rh" > "lh" + 2 then
             let `("rl", "rk", "rv", "rr") := "ne_unnode" "r" in
             if by ("height" "rr") >= by ("height" "rl") then
               let "rl'" := "node" `("l", "k", "v", "rl") in
               "node" `("rl'", "rk", "rv", "rr")
             else
               let `("rll", "rlk", "rlv", "rlr") := "ne_unnode" "rl" in
               let "rll'" := "node" `("l", "k", "v", "rll") in
               let "rlr'" := "node" `("rlr", "rk", "rv", "rr") in
               "node" `("rll'", "rlk", "rlv", "rlr'")
           else "node" `("l", "k", "v", "r")
       in
       let "singleton" ("k", "v") := `"Node" `(`"Leaf", "k", "v", `"Leaf", 1) in
       let "is_singleton" "m" :=
         match "m" with
         | `"Node" `(`"Leaf", _, _, `"Leaf", _) => true
         | _ => false
         end
       in
       let "add" `("k", "v", "m") :=
         let fix "go" "m" :=
           match "m" with
           | `"Leaf" => "singleton" ("k", "v")
           | `"Node" `("l", "k'", "v'", "r", "h") =>
               match by ("K".`"compare" ("k", "k'")) with
               | `"Lt" => "balance" `(by ("go" "l"), "k'", "v'", "r")
               | `"Eq" => `"Node" `("l", "k", "v", "r", "h")
               | `"Gt" => "balance" `("l", "k'", "v'", by ("go" "r"))
               end
           end
         in
         "go" "m"
       in
       let fix "pop_min_binding_aux" `("l", "k", "v", "r") :=
         match "l" with
         | `"Leaf" => (("k", "v"), "r")
         | `"Node" `("ll", "lk", "lv", "lr", _) =>
             let ("b", "l'") := "pop_min_binding_aux" `("ll", "lk", "lv", "lr") in
             ("b", by ("balance" `("l'", "k", "v", "r")))
         end
       in
       let "pop_min_binding" "m" :=
         match "m" with
         | `"Leaf" => Inl ()
         | `"Node" `("l", "k", "v", "r", _) =>
             Inr (by ("pop_min_binding_aux" `("l", "k", "v", "r")))
         end
       in
       let "glue" ("m1", "m2") :=
         match "m1" with
         | `"Leaf" => "m2"
         | `"Node" _ =>
             match "m2" with
             | `"Leaf" => "m1"
             | `"Node" `("l", "k", "v", "r", _) =>
                 let (("k'", "v'"), "m2'") := "pop_min_binding_aux" `("l", "k", "v", "r") in
                 "balance" `("m1", "k'", "v'", "m2'")
             end
         end
       in
       let "remove" ("k", "m") :=
         let fix "go" "m" :=
           match "m" with
           | `"Leaf" => `"Leaf"
           | `"Node" `("l", "k'", "v", "r", _) =>
               match by ("K".`"compare" ("k", "k'")) with
               | `"Lt" => "balance" `(by ("go" "l"), "k'", "v", "r")
               | `"Eq" => "glue" ("l", "r")
               | `"Gt" => "balance" `("l", "k'", "v", by ("go" "r"))
               end
           end
         in
         "go" "m"
       in
       let "fold_left" `("f", "z", "m") :=
         let fix "go" ("acc", "m") :=
           match "m" with
           | `"Leaf" => "acc"
           | `"Node" `("l", _, "v", "r", _) =>
               let "acc" := "go" ("acc", "l") in
               let "acc" := "f" ("acc", "v") in
               "go" ("acc", "r")
           end
         in
         "go" ("z", "m")
       in
       let "fold_lefti" `("f", "z", "m") :=
         let fix "go" ("acc", "m") :=
           match "m" with
           | `"Leaf" => "acc"
           | `"Node" `("l", "k", "v", "r", _) =>
               let "acc" := "go" ("acc", "l") in
               let "acc" := "f" `("acc", "k", "v") in
               "go" ("acc", "r")
           end
         in
         "go" ("z", "m")
       in
       let "fold_right" `("f", "z", "m") :=
         let fix "go" ("m", "acc") :=
           match "m" with
           | `"Leaf" => "acc"
           | `"Node" `("l", _, "v", "r", _) =>
               let "acc" := "go" ("r", "acc") in
               let "acc" := "f" ("v", "acc") in
               "go" ("l", "acc")
           end
         in
         "go" ("m", "z")
       in
       let "fold_righti" `("f", "z", "m") :=
         let fix "go" ("m", "acc") :=
           match "m" with
           | `"Leaf" => "acc"
           | `"Node" `("l", "k", "v", "r", _) =>
               let "acc" := "go" ("r", "acc") in
               let "acc" := "f" `("k", "v", "acc") in
               "go" ("l", "acc")
           end
         in
         "go" ("m", "z")
       in
       let fix "bindings_append" ("m", "bs") :=
         match "m" with
         | `"Leaf" => "bs"
         | `"Node" `("l", "k", "v", "r", _) =>
             "bindings_append" ("l", ("k", "v") :: by ("bindings_append" ("r", "bs")))
         end
       in
       let fix "bindings" "m" :=
         match "m" with
         | `"Leaf" => []
         | `"Node" `("l", "k", "v", "r", _) =>
             "bindings_append" ("l", ("k", "v") :: by ("bindings" "r"))
         end
       in
       let fix "cardinal" "m" :=
         match "m" with
         | `"Leaf" => 0
         | `"Node" `("l", _, _, "r", _) => by ("cardinal" "l") + 1 + by ("cardinal" "r")
         end
       in
       let "map" ("f", "m") :=
         let fix "go" "m" :=
           match "m" with
           | `"Leaf" => `"Leaf"
           | `"Node" `("l", "k", "v", "r", "h") =>
               let "l'" := "go" "l" in
               let "v'" := "f" "v" in
               let "r'" := "go" "r" in
               `"Node" `("l'", "k", "v'", "r'", "h")
           end
         in
         "go" "m"
       in
       let "iter" ("f", "m") :=
         let fix "go" "m" :=
           match "m" with
           | `"Leaf" => ()
           | `"Node" `("l", _, "v", "r", _) => "go" "l"; "f" "v"; "go" "r"
           end
         in
         "go" "m"
       in
       let "iteri" ("f", "m") :=
         let fix "go" "m" :=
           match "m" with
           | `"Leaf" => ()
           | `"Node" `("l", "k", "v", "r", _) => "go" "l"; "f" ("k", "v"); "go" "r"
           end
         in
         "go" "m"
       in
       `{ "empty"
        ; "is_empty"
        ; "member"
        ; "find"
        ; "singleton"
        ; "is_singleton"
        ; "add"
        ; "remove"
        ; "pop_min_binding"
        ; "fold_left"
        ; "fold_lefti"
        ; "fold_right"
        ; "fold_righti"
        ; "bindings_append"
        ; "bindings"
        ; "cardinal"
        ; "map"
        ; "iter"
        ; "iteri" } }>.
