From Stdlib Require Import List String ZArith.
From shift_reset.core Require Import syntax syntax_notation coerce.
From shift_reset.interpreter Require Import interpreter.
From examples Require Import common.
Import ListNotations.

Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope term_scope.

Example compare_int :=
  <{ fun ("x", "y") =>
       if "x" < "y" then `"Lt"
       else if "x" = "y" then `"Eq"
            else `"Gt" }>.

Example partition :=
  <{ fun ("pivot", "xs") =>
       let fix "go" "xs" :=
         match "xs" with
         | [] => []
         | "x" :: "xs'" =>
             let () :=
               match by (compare_int ("pivot", "x")) with
               | `"Lt" => perform (`"Larger" "x")
               | `"Eq" => perform (`"Equal" "x")
               | `"Gt" => perform (`"Smaller" "x")
               end
             in
             "go" "xs'"
         end
       in
       handle
         (handle
            (handle ("go" "xs") with
             | `"Larger" "x", "k" => let "r" := "k" () in "x" :: "r"
             end)
          with
          | `"Equal" "x", "k" => let "r" := "k" () in "x" :: "r"
          end)
       with
       | `"Smaller" "x", "k" => let "r" := "k" () in "x" :: "r"
       end }>.

Definition eval_partition (fuel : nat) (pivot : Z) (xs : list Z) :=
  eval_comp fuel <{ partition (pivot, {list_int_to_expr xs}) }>.

Definition test_partition (fuel : nat) (pivot : Z) (xs : list Z) (t : comp) :=
  eval_partition fuel pivot xs = eval_comp 1 t.

Compute (eq_refl : test_partition 20 1 [4; 1; 3; 5; 2; 3] <{ [1; 4; 3; 5; 2; 3] }>).
Compute (eq_refl : test_partition 20 2 [4; 1; 3; 5; 2; 3] <{ [1; 2; 4; 3; 5; 3] }>).
Compute (eq_refl : test_partition 20 3 [4; 1; 3; 5; 2; 3] <{ [1; 2; 3; 3; 4; 5] }>).
