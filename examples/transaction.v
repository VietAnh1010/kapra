From Stdlib Require Import String ZArith.
From shift_reset.core Require Import syntax syntax_notation coerce.
From shift_reset.interpreter Require Import interpreter.
From examples.stdlib Require Import list.

Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope term_scope.

Example get :=
  <{ fun "r" => perform (`"Get" "r") }>.

Example set :=
  <{ fun "args" => perform (`"Set" "args") }>.

Example atomically :=
  <{ fun "f" =>
       let "k" :=
         (handle
            (try
               (let "x" := "f" () in
                fun _ => "x")
             with
             | "e" => fun "rb" => "rb" (); raise "e"
             end)
          with
          | `"Get" "r", "k" => "k" !"r"
          | `"Set" ("r", "v"), "k" =>
              fun "rb" =>
                let "old_v" := !"r" in
                "r" <- "v";
                let "k" := "k" () in
                "k" (fun () => "r" <- "old_v"; "rb" ())
          end)
       in
       "k" (fun () => ()) }>.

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

Example ex1 :=
  <{ fun () =>
       atomically
         (fun () =>
            let "r" := ref 10 in
            let "v" := get "r" in
            print "v";
            try
              (atomically
                 (fun () =>
                    set ("r", 20);
                    set ("r", 21);
                    let "v" := get "r" in
                    print "v";
                    let "v" := get "r" in
                    raise (`"Result" "v");
                    let "v" := get "r" in
                    print "v";
                    set ("r", 30)))
            with
            | `"Result" "v" =>
                print "v";
                let "v" := get "r" in
                print "v"
            end) }>.

Compute (eq_refl : eval_comp 100 <{ run_ex ex1 }> = eval_comp 1 <{ [10; 21; 21; 10] }>).
