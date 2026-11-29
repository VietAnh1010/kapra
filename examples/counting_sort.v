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
       let "ref_xs" := ref "xs" in
       let "arr_fs" := array [0; 0; 0; 0; 0; 0; 0; 0; 0; 0] in
       (try
          (while true do
             (match !"ref_xs" with
              | [] => raise `"Exit"
              | "x" :: "xs'" =>
                  "arr_fs".["x"] <- "arr_fs".["x"] + 1;
                  "ref_xs" <- "xs'"
              end))
        with
        | `"Exit" => ()
        end);
       (for "i" from 9 downto 0 do
          (for _ from ("arr_fs".["i"]) downto 1 do
             "ref_xs" <- "i" :: !"ref_xs"));
       !"ref_xs" }>.

Definition eval_counting_sort_lt_10 (fuel : nat) (xs : list Z) :=
  eval_comp fuel <{ counting_sort_lt_10 {list_int_to_expr xs} }>.

Definition test_counting_sort_lt_10 (fuel : nat) (xs : list Z) (t : comp) :=
  eval_counting_sort_lt_10 fuel xs = eval_comp 1 t.

Compute (eq_refl : test_counting_sort_lt_10 11 [] <{ [] }>).
Compute (eq_refl : test_counting_sort_lt_10 11 [0] <{ [0] }>).
Compute (eq_refl : test_counting_sort_lt_10 11 [0; 9; 1] <{ [0; 1; 9] }>).
Compute (eq_refl : test_counting_sort_lt_10 11 [8; 7; 0; 9; 1] <{ [0; 1; 7; 8; 9] }>).
Compute (eq_refl : test_counting_sort_lt_10 11 [8; 7; 0; 7; 9; 1; 7] <{ [0; 1; 7; 7; 7; 8; 9] }>).
