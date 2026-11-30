From Stdlib Require Import List String ZArith.
From shift_reset.core Require Import syntax syntax_notation coerce.
From shift_reset.interpreter Require Import interpreter.
From examples Require Import common.
Import ListNotations.

Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope term_scope.

Example counting_sort_lt_10 :=
  <{ fun "xs" =>
       let "xs_ref" := ref "xs" in
       let "cs_arr" := %"array_make" (10, 0) in
       try
         (while true do
            match !"xs_ref" with
            | [] => raise `"Exit"
            | "x" :: "xs'" =>
                "cs_arr".["x"] <- "cs_arr".["x"] + 1;
                "xs_ref" <- "xs'"
            end)
       with
       | `"Exit" => ()
       end;
       for "i" from 9 downto 0 do
         (for _ from ("cs_arr".["i"]) downto 1 do
            "xs_ref" <- "i" :: !"xs_ref");
       !"xs_ref" }>.

Definition eval_counting_sort_lt_10 (fuel : nat) (xs : list Z) :=
  eval_comp fuel <{ counting_sort_lt_10 {list_int_to_expr xs} }>.

Definition test_counting_sort_lt_10 (fuel : nat) (xs : list Z) (t : comp) :=
  eval_counting_sort_lt_10 fuel xs = eval_comp 1 t.

Compute (eq_refl : test_counting_sort_lt_10 11 [] <{ [] }>).
Compute (eq_refl : test_counting_sort_lt_10 11 [0] <{ [0] }>).
Compute (eq_refl : test_counting_sort_lt_10 11 [0; 9; 1] <{ [0; 1; 9] }>).
Compute (eq_refl : test_counting_sort_lt_10 11 [8; 7; 0; 9; 1] <{ [0; 1; 7; 8; 9] }>).
Compute (eq_refl : test_counting_sort_lt_10 11 [8; 7; 0; 7; 9; 1; 7] <{ [0; 1; 7; 7; 7; 8; 9] }>).
