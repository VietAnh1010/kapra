From Stdlib Require Import List String ZArith.
From shift_reset.core Require Import syntax syntax_notation coerce.
From shift_reset.interpreter Require Import interpreter.
From examples Require Import common.
Import ListNotations.

Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope term_scope.

Example either :=
  <{ fun "x" "y" => shift (fun "k" => "k" "x"; "k" "y") }>.

Example ex1 :=
  <{ let "result" := ref false in
     reset
       (let "either1" := either true in
        let "p" := "either1" false in
        let "q" := "either1" false in
        if ("p" || "q") && ("p" || not "q") && (not "p" || not "q") then "result" <- true
        else ());
     let "answer" := !"result" || "crash" in
     %"ref_free" "result";
     "answer" }>.

Compute (eq_refl : eval_comp 5 ex1 = eval_comp 1 <{ true }>).

Example choice :=
  <{ fun "xs" =>
       shift
         (fun "k" =>
            let fix "go" "xs" :=
              match "xs" with
              | [] => ()
              | "x" :: "xs'" => "k" "x"; "go" "xs'"
              end
            in
            "go" "xs") }>.

Example sum :=
  <{ fun "xs" =>
       let "result" := ref 0 in
       reset (let "x" := choice "xs" in "result" <- "x" + !"result");
       let "answer" := !"result" in
       %"ref_free" "result";
       "answer" }>.

Definition eval_sum (fuel : nat) (xs : list Z) :=
  eval_comp fuel <{ sum {list_int_to_expr xs} }>.

Definition test_sum (fuel : nat) (xs : list Z) (t : comp) :=
  eval_sum fuel xs = eval_comp 1 t.

Compute (eq_refl : test_sum 10 [] <{ 0 }>).
Compute (eq_refl : test_sum 10 [1] <{ 1 }>).
Compute (eq_refl : test_sum 10 [1; 2] <{ 3 }>).
Time Compute (eval_sum 5005 (range 0 5000)).
