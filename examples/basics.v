From Stdlib Require Import String QArith Qcanon ZArith.
From shift_reset.core Require Import syntax syntax_notation coerce.
From shift_reset.interpreter Require Import interpreter.
From examples.stdlib Require Import list.

Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope term_scope.

Definition test_comp (fuel : nat) (c t : comp) :=
  eval_comp fuel c = eval_comp 1 t.

Example arith1 :=
  <{ 1 + 2 * 3 }>.

Compute (eq_refl : test_comp 1 arith1 <{ 7 }>).

Example arith2 :=
  <{ 1 + 6 / 6 }>.

Compute (eq_refl : test_comp 1 arith2 <{ 2 }>).

Example arith3 :=
  <{ {Q2Qc (4 # 6)} + {Q2Qc (4 # 5)} }>.

Compute (eq_refl : test_comp 1 arith3 <{ {Q2Qc (22 # 15)} }>).

Example arith4 :=
  <{ 10 / 0 }>.

Compute (eq_refl : test_comp 1 arith4 <{ raise (`"Invalid_argument" ('"division by zero", 0)) }>).

Example arith5 :=
  <{ 10 mod 0 }>.

Compute (eq_refl : test_comp 1 arith5 <{ raise (`"Invalid_argument" ('"division by zero", 0)) }>).

Example arith6 :=
  <{ {Q2Qc (6 # 9)} / {0%Qc} }>.

Compute (eq_refl : test_comp 1 arith6 <{ raise (`"Invalid_argument" ('"division by zero", {0%Qc})) }>).

Example cmp1 :=
  <{ 4 + 2 < 6 + 9 }>.

Compute (eq_refl : test_comp 1 cmp1 <{ true }>).

Example cmp2 :=
  <{ true < true }>.

Compute (eq_refl : test_comp 1 cmp2 <{ false }>).

Example cmp3 :=
  <{ (4, 2) < (6, 9) }>.

Compute (eq_refl : test_comp 1 cmp3 <{ true }>).

Example shift1 :=
  <{ let "f" :=
       reset
         (let "x" := 6 * 9 in
          let "y" := shift (fun "k" => "k") in
          "x" * "y")
     in
     "f" 10 }>.

Compute (eq_refl : test_comp 2 shift1 <{ 540 }>).

Example handle_exception (tag : string) :=
  <{ try (raise (`tag 10)) with
     | `"Exn1" "code" => true
     | `"Exn2" _ => false
     | "exn" => raise "exn"
     end }>.

Compute (eq_refl : test_comp 1 (handle_exception "Exn1") <{ true }>).
Compute (eq_refl : test_comp 1 (handle_exception "Exn2") <{ false }>).
Compute (eq_refl : test_comp 1 (handle_exception "Exception") <{ raise (`"Exception" 10) }>).

Example unhandled_effect :=
  <{ handle (perform `"Effect0") with
     | `"Effect1", _ => ()
     | `"Effect2", _ => ()
     end }>.

Compute (eq_refl : test_comp 1 unhandled_effect <{ raise (`"Unhandled_effect" `"Effect0") }>).

Example print :=
  <{ fun "x" => perform (`"Print" "x") }>.

Example run_ex :=
  <{ fun "f" =>
       let "List" := List in
       let "log" := ref [] in
       handle ("f" ()) with
       | return () => "List".`"reverse" !"log"
       | `"Print" "x", "k" => "log" <- "x" :: !"log"; "k" ()
       end }>.

Example basic_exn_eff :=
  <{ fun () =>
       handle
         (handle
            (try
               (let "eff0" := `"Effect0" 0 in
                let "eff1" := `"Effect1" 1 in
                let "exn" := `"Exception" in
                perform "eff0";
                print "eff0";
                perform "eff1";
                print "eff1";
                raise "exn";
                print "exn")
             with
             | `"Failure" "s" => print "s"
             | `"Exception" as "e" => print "e"
             end)
          with
          | `"Effect1" "x", "k" => print "x"; "k" ()
          | (`"Effect2" "x" as "e"), _ => print "e"
          end;
          perform (`"Effect2" 2);
          print 69)
       with
       | `"Effect0" "x", "k" => print "x"; "k" ()
       | (`"Effect2" "x" as "e"), "k" => print "e"; "k" ()
       end }>.

Compute (eq_refl : test_comp 20 <{ run_ex basic_exn_eff }> <{ [0; `"Effect0" 0; 1; `"Effect1" 1; `"Exception"; `"Effect2" 2; 69] }>).

Example collatz :=
  <{ fun "n" =>
       let "i_ref" := ref 1 in
       let "l_ref" := ref 1 in
       let "collatz_len" "i" :=
         "i_ref" <- "i";
         "l_ref" <- 1;
         while (!"i_ref" <> 1) do
           ("i_ref" <- by (if !"i_ref" mod 2 = 0 then !"i_ref" / 2 else 3 * !"i_ref" + 1);
            "l_ref" <- !"l_ref" + 1);
         !"l_ref"
       in
       let "mi_ref" := ref 0 in
       let "ml_ref" := ref 0 in
       for "i" from 1 upto "n" do
         (let "l" := "collatz_len" "i" in
          if "l" > !"ml_ref" then
            "mi_ref" <- "i";
            "ml_ref" <- "l"
          else ());
       !"mi_ref", !"ml_ref" }>.

Time Compute (eval_comp 150 <{ collatz 500 }>).

Example eval_ltr :=
  <{ fix "eval" "e" :=
       match "e" with
       | `"Num" "n" => "n"
       | `"Add" `{"lhs"; "rhs"} => by ("eval" "lhs") + by ("eval" "rhs")
       | `"Mul" `{"lhs"; "rhs"} => by ("eval" "lhs") * by ("eval" "rhs")
       | _ => raise (`"Failure" "e")
       end }>.

Example eval_ltr_input1 :=
  <{ `"Add" `{"lhs" := `"Num" 2; "rhs" := `"Mul" `{"lhs" := `"Num" 3; "rhs" := `"Num" 4}} }>.

Example eval_ltr_input2 :=
  <{ `"Sub" `{"lhs" := `"Num" 6; "rhs" := `"Num" 9} }>.

Compute (eq_refl : test_comp 10 <{ eval_ltr eval_ltr_input1 }> <{ 14 }>).
Compute (eq_refl : test_comp 10 <{ eval_ltr eval_ltr_input2 }> <{ raise (`"Failure" eval_ltr_input2) }>).

Example loop :=
  <{ fun () =>
       let "clock" := ref 0 in
       let "f" () :=
         print !"clock";
         "clock" <- !"clock" + 1;
         let "f" := perform () in
         "f" ()
       in
       handle ("f" ()) with
       | (), "k" => "k" "f"
       end }>.

Compute (run_comp 10 <{ run_ex loop }>).

Example even :=
  <{ fix "odd" "x" := if "x" = 0 then false else "even" ("x" - 1)
     with "even" "x" := if "x" = 0 then true else "odd" ("x" - 1)
     for "even" }>.

Compute (eq_refl : test_comp 100 <{ even 50 }> <{ true }>).
Compute (eq_refl : test_comp 100 <{ even 49 }> <{ false }>).
Compute (eq_refl : test_comp 100 <{ even (-1) }> <{ raise `"Out_of_fuel" }>).
