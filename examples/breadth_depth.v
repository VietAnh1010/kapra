From Stdlib Require Import List String ZArith.
From shift_reset.core Require Import syntax syntax_notation coerce val.
From examples Require Import common.
From examples.stdlib Require Import delayed_list delayed_tree queue stack.
Import ListNotations.

Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope term_scope.

Example stern_brocot :=
  <{ fun () =>
       let fix "go" `("a", "b", "x", "y") :=
         let "m" := "a" + "x" in
         let "n" := "b" + "y" in
         let "t1" () := "go" `("a", "b", "m", "n") in
         let "t2" () := "go" `("m", "n", "x", "y") in
         `"Node" `(("m", "n"), "t1", "t2")
       in
       "go" `(0, 1, 1, 0) }>.

Example delayed_level :=
  let fix go i n :=
    match n with
    | O => <{ fun () => `"Leaf" }>
    | S n' => let t := go (i + 1) n' in <{ fun () => `"Node" `(i, t, t) }>
    end
  in
  go 0.

Example breadth_it_queue :=
  <{ fun "t" () =>
       let "Queue" := Queue in
       let "q" := "Queue".`"create" () in
       "Queue".`"push" ("t", "q");
       let fix "go" () :=
         if by ("Queue".`"is_empty" "q") then `"Nil"
         else
           let "t" := "Queue".`"pop" "q" in
           let "t" := "t" () in
           match "t" with
           | `"Leaf" => "go" ()
           | `"Node" `("x", "t1", "t2") =>
               "Queue".`"push" ("t1", "q");
               "Queue".`"push" ("t2", "q");
               `"Cons" ("x", "go")
           end
       in
       "go" () }>.

Example breadth_it_dcont :=
  <{ fun "t" () =>
       let "DelayedTree" := DelayedTree in
       let "f" `("x", "t1", "t2") :=
         control (fun "k" => `"Cons" ("x", fun () => prompt ("k" (); "t1" (); "t2" (); `"Nil")))
       in
       let "t" := "DelayedTree".`"fold" `((), "f", "t") in
       prompt ("t" (); `"Nil") }>.

Example breadth_it_effect :=
  <{ fun "t" () =>
       let "DelayedTree" := DelayedTree in
       let "f" "args" := perform (`"Yield" "args") in
       let "t" := "DelayedTree".`"fold" `((), "f", "t") in
       let fix "go" "t" :=
         shallow handle ("t" ()) with
         | return () => `"Nil"
         | `"Yield" `("x", "t1", "t2"), "k" =>
             `"Cons" ("x", fun () => "go" (fun () => "k" (); "t1" (); "t2" ()))
         end
       in
       "go" "t" }>.

Example depth_it_stack :=
  <{ fun "t" () =>
       let "Stack" := Stack in
       let "s" := "Stack".`"create" () in
       "Stack".`"push" ("t", "s");
       let fix "go" () :=
         if by ("Stack".`"is_empty" "s") then `"Nil"
         else
           let "t" := "Stack".`"pop" "s" in
           let "t" := "t" () in
           match "t" with
           | `"Leaf" => "go" ()
           | `"Node" `("x", "t1", "t2") =>
               "Stack".`"push" ("t2", "s");
               "Stack".`"push" ("t1", "s");
               `"Cons" ("x", "go")
           end
       in
       "go" () }>.

Example depth_it_dcont :=
  <{ fun "t" () =>
       let "DelayedTree" := DelayedTree in
       let "f" "x" := shift (fun "k" => `"Cons" ("x", "k")) in
       reset ("DelayedTree".`"iter" ("f", "t"); `"Nil") }>.

Example depth_it_effect :=
  <{ fun "t" () =>
       let "DelayedTree" := DelayedTree in
       let "f" "x" := perform (`"Yield" "x") in
       handle ("DelayedTree".`"iter" ("f", "t")) with
       | return () => `"Nil"
       | `"Yield" "x", "k" => `"Cons" ("x", "k")
       end }>.

Definition eval_it {A} (f : val -> option A) (candidate : expr) (fuel : nat) (n : Z) (t : expr) :=
  eval_comp_to_list_of f fuel
  <{ let `{"take"; "to_list"; .._} := DelayedList in
     let "it" := candidate t in
     let "it" := "take" (n, "it") in
     "to_list" "it" }>.

Definition eval_it_int := eval_it val_to_int.
Definition eval_it_prod_int_int := eval_it val_to_prod_int_int.

Time Compute (eval_it_prod_int_int breadth_it_queue 17 10 stern_brocot).
Time Compute (eval_it_prod_int_int breadth_it_dcont 17 10 stern_brocot).
Time Compute (eval_it_prod_int_int breadth_it_effect 23 10 stern_brocot).
Time Compute (eval_it_prod_int_int depth_it_stack 17 10 stern_brocot).
Time Compute (eval_it_prod_int_int depth_it_dcont 17 10 stern_brocot).
Time Compute (eval_it_prod_int_int depth_it_effect 17 10 stern_brocot).

Time Compute (eval_it_int breadth_it_queue 40 20 (delayed_level 4)).
Time Compute (eval_it_int breadth_it_dcont 40 20 (delayed_level 4)).
Time Compute (eval_it_int breadth_it_effect 40 20 (delayed_level 4)).
Time Compute (eval_it_int depth_it_stack 40 20 (delayed_level 4)).
Time Compute (eval_it_int depth_it_dcont 40 20 (delayed_level 4)).
Time Compute (eval_it_int depth_it_effect 40 20 (delayed_level 4)).

Example level :=
  let fix go i n :=
    match n with
    | O => <{ `"Leaf" }>
    | S n' => let t := go (i + 1) n' in <{ `"Node" `(i, t, t) }>
    end
  in
  go 0.

Example breadth_list_dcont :=
  <{ fun "t" =>
       let fix "go" "t" :=
         match "t" with
         | `"Leaf" => ()
         | `"Node" `("x", "t1", "t2") =>
             control
               (fun "k" =>
                  let "xs" := "k" () in
                  "go" "t1";
                  "go" "t2";
                  "x" :: "xs")
         end
       in
       prompt ("go" "t"; []) }>.

Example depth_list_dcont :=
  <{ fun "t" =>
       let fix "go" "t" :=
         match "t" with
         | `"Leaf" => ()
         | `"Node" `("x", "t1", "t2") =>
             shift
               (fun "k" =>
                  let "xs" := "k" () in
                  "go" "t1";
                  "go" "t2";
                  "x" :: "xs")
         end
       in
       reset ("go" "t"; []) }>.

Definition eval_list (candidate : expr) (fuel : nat) (t : expr) :=
  eval_comp_to_list_int fuel <{ candidate t }>.

Compute (eval_list breadth_list_dcont 100 (level 0)).
Compute (eval_list breadth_list_dcont 100 (level 1)).
Compute (eval_list breadth_list_dcont 100 (level 2)).
Compute (eval_list breadth_list_dcont 100 (level 3)).

Compute (eval_list depth_list_dcont 100 (level 0)).
Compute (eval_list depth_list_dcont 100 (level 1)).
Compute (eval_list depth_list_dcont 100 (level 2)).
Compute (eval_list depth_list_dcont 100 (level 3)).
