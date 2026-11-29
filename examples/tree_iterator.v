From Stdlib Require Import List String ZArith.
From shift_reset.core Require Import syntax syntax_notation coerce.
From shift_reset.interpreter Require Import interpreter.
From examples Require Import common.
From examples.stdlib Require Import delayed_list.
Import ListNotations.

Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope term_scope.

Fixpoint level n :=
  match n with
  | O => <{ `"Leaf" 0 }>
  | S n' => let t := level n' in <{ `"Node" (t, t) }>
  end.

Example iter :=
  <{ fun ("f", "t") =>
       let fix "go" "t" :=
         match "t" with
         | `"Leaf" "x" => "f" "x"
         | `"Node" ("l", "r") => "go" "l"; "go" "r"
         end
       in
       "go" "t" }>.

Example persistent_it :=
  <{ fun "t" =>
       let "f" "x" := shift (fun "k" => `"Cons" ("x", "k")) in
       fun () => reset (iter ("f", "t"); `"Nil") }>.

Example ephemeral_it :=
  <{ fun "t" =>
       let "r" := ref () in
       let "f" "x" := shift (fun "k" => "r" <- "k"; Inr "x") in
       "r" <- (fun () => reset (iter ("f", "t"); Inl ()));
       fun () => !"r" () }>.

Definition eval_persistent_it (fuel : nat) (t : expr) :=
  eval_comp_to_list_int fuel <{ (by DelayedList).`"to_list" (by (persistent_it t)) }>.

Definition eval_ephemeral_it (fuel : nat) (t : expr) :=
  eval_comp_to_list_int fuel
  <{ let fix "to_list" "it" :=
       match by ("it" ()) with
       | Inl () => []
       | Inr "x" => "x" :: by ("to_list" "it")
       end
     in
     "to_list" (by (ephemeral_it t)) }>.

Time Compute (eval_persistent_it 100 (level 5)).
Time Compute (eval_ephemeral_it 100 (level 5)).

Example sum_tree :=
  <{ fun "t" =>
       let fix "go" "xs" :=
         let "xs" := "xs" () in
         match "xs" with
         | `"Nil" => 0
         | `"Cons" ("x", "xs'") => "x" + by ("go" "xs'")
         end
       in
       "go" (by (persistent_it "t")) }>.

Example same_fringe :=
  <{ fun ("t1", "t2") =>
       let fix "go" ("xs", "ys") :=
         let "xs" := "xs" () in
         let "ys" := "ys" () in
         match "xs", "ys" with
         | `"Nil", `"Nil" => true
         | `"Cons" ("x", "xs'"), `"Cons" ("y", "ys'") => "x" = "y" && by ("go" ("xs'", "ys'"))
         | _ => false
         end
       in
       "go" (by (persistent_it "t1"), by (persistent_it "t2")) }>.

Example tree1 :=
  <{ `"Node" (`"Leaf" 1, `"Node" (`"Leaf" 2, `"Leaf" 3)) }>.

Example tree2 :=
  <{ `"Node" (`"Node" (`"Leaf" 1, `"Leaf" 2), `"Leaf" 3) }>.

Example tree3 :=
  <{ `"Node" (`"Leaf" 1, `"Node" (`"Leaf" 2, `"Leaf" 4)) }>.

Compute (eq_refl : eval_comp 100 <{ sum_tree (`"Leaf" 0) }> = eval_comp 1 <{ 0 }>).
Compute (eq_refl : eval_comp 100 <{ sum_tree tree1 }> = eval_comp 1 <{ 6 }>).

Compute (eq_refl : eval_comp 100 <{ same_fringe (tree1, tree2) }> = eval_comp 1 <{ true }>).
Compute (eq_refl : eval_comp 100 <{ same_fringe (tree1, tree3) }> = eval_comp 1 <{ false }>).
