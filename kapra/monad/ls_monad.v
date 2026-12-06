From Stdlib Require Import List.
Import ListNotations.

Inductive ls_step (S A : Type) : Type :=
| LSEmpty : S -> ls_step S A
| LSCons : A -> (S -> ls_step S A) -> S -> ls_step S A.

Arguments LSEmpty {S A} _.
Arguments LSCons {S A} _ _ _.

Record ls_monad (S A : Type) : Type := LSMonad { run_ls_monad : S -> ls_step S A }.
Definition t : Type -> Type -> Type := ls_monad.

Arguments LSMonad {S A} _.
Arguments run_ls_monad {S A} _ _.

Definition empty {S A} : ls_monad S A :=
  LSMonad LSEmpty.

Definition pure {S A} (x : A) : ls_monad S A :=
  LSMonad (LSCons x LSEmpty).

Definition cons {S A} (x : A) (m : ls_monad S A) : ls_monad S A :=
  LSMonad (LSCons x (run_ls_monad m)).

Fixpoint ls_step_combine {S A} (m1 : ls_step S A) (m2 : S -> ls_step S A) : ls_step S A :=
  match m1 with
  | LSEmpty s => m2 s
  | LSCons x m1' s => LSCons x (fun s => ls_step_combine (m1' s) m2) s
  end.

Definition combine {S A} (m1 m2 : ls_monad S A) : ls_monad S A :=
  LSMonad (fun s => ls_step_combine (run_ls_monad m1 s) (run_ls_monad m2)).

Definition split {S A} (m : ls_monad S A) : ls_monad S (option (A * ls_monad S A)) :=
  LSMonad
    (fun s =>
       match run_ls_monad m s with
       | LSEmpty s => LSCons None LSEmpty s
       | LSCons x m' s => LSCons (Some (x, LSMonad m')) LSEmpty s
       end).

Fixpoint ls_step_map {S A B} (f : A -> B) (m : ls_step S A) : ls_step S B :=
  match m with
  | LSEmpty s => LSEmpty s
  | LSCons x m' s => LSCons (f x) (fun s => ls_step_map f (m' s)) s
  end.

Definition map {S A B} (f : A -> B) (m : ls_monad S A) : ls_monad S B :=
  LSMonad (fun s => ls_step_map f (run_ls_monad m s)).

Fixpoint ls_step_map_const {S A B} (x : B) (m : ls_step S A) : ls_step S B :=
  match m with
  | LSEmpty s => LSEmpty s
  | LSCons _ m' s => LSCons x (fun s => ls_step_map_const x (m' s)) s
  end.

Definition map_const {S A B} (x : B) (m : ls_monad S A) : ls_monad S B :=
  LSMonad (fun s => ls_step_map_const x (run_ls_monad m s)).

Fixpoint ls_step_apply {S A B} (m1 : ls_step S (A -> B)) (m2 : S -> ls_step S A) : ls_step S B :=
  match m1 with
  | LSEmpty s => LSEmpty s
  | LSCons f m1' s =>
      let fix go n :=
        match n with
        | LSEmpty s => ls_step_apply (m1' s) m2
        | LSCons x n' s => LSCons (f x) (fun s => go (n' s)) s
        end
      in go (m2 s)
  end.

Definition apply {S A B} (m1 : ls_monad S (A -> B)) (m2 : ls_monad S A) : ls_monad S B :=
  LSMonad (fun s => ls_step_apply (run_ls_monad m1 s) (run_ls_monad m2)).

Fixpoint ls_step_seq_left {S A B} (m1 : ls_step S A) (m2 : S -> ls_step S B) : ls_step S A :=
  match m1 with
  | LSEmpty s => LSEmpty s
  | LSCons x m1' s =>
      let fix go n :=
        match n with
        | LSEmpty s => ls_step_seq_left (m1' s) m2
        | LSCons _ n' s => LSCons x (fun s => go (n' s)) s
        end
      in go (m2 s)
  end.

Definition seq_left {S A B} (m1 : ls_monad S A) (m2 : ls_monad S B) : ls_monad S A :=
  LSMonad (fun s => ls_step_seq_left (run_ls_monad m1 s) (run_ls_monad m2)).

Fixpoint ls_step_seq_right {S A B} (m1 : ls_step S A) (m2 : S -> ls_step S B) : ls_step S B :=
  match m1 with
  | LSEmpty s => LSEmpty s
  | LSCons _ m1' s =>
      let fix go n :=
        match n with
        | LSEmpty s => ls_step_seq_right (m1' s) m2
        | LSCons x n' s => LSCons x (fun s => go (n' s)) s
        end
      in go (m2 s)
  end.

Definition seq_right {S A B} (m1 : ls_monad S A) (m2 : ls_monad S B) : ls_monad S B :=
  LSMonad (fun s => ls_step_seq_right (run_ls_monad m1 s) (run_ls_monad m2)).

Fixpoint ls_step_bind {S A B} (m : ls_step S A) (f : A -> S -> ls_step S B) : ls_step S B :=
  match m with
  | LSEmpty s => LSEmpty s
  | LSCons x m' s =>
      let fix go n :=
        match n with
        | LSEmpty s => ls_step_bind (m' s) f
        | LSCons y n' s => LSCons y (fun s => go (n' s)) s
        end
      in go (f x s)
  end.

Definition bind {S A B} (m : ls_monad S A) (f : A -> ls_monad S B) : ls_monad S B :=
  LSMonad (fun s => ls_step_bind (run_ls_monad m s) (fun x => run_ls_monad (f x))).

Definition join {S A} (m : ls_monad S (ls_monad S A)) : ls_monad S A :=
  LSMonad (fun s => ls_step_bind (run_ls_monad m s) run_ls_monad).

Fixpoint ls_step_of_list {S A} (xs : list A) (s : S) : ls_step S A :=
  match xs with
  | [] => LSEmpty s
  | x :: xs' => LSCons x (ls_step_of_list xs') s
  end.

Definition of_list {S A} (xs : list A) : ls_monad S A :=
  LSMonad (ls_step_of_list xs).

Fixpoint ls_step_take {S A} (n : nat) (m : S -> ls_step S A) (s : S) : ls_step S A :=
  match n with
  | O => LSEmpty s
  | S n' =>
      match m s with
      | LSEmpty s => LSEmpty s
      | LSCons x m' s => LSCons x (ls_step_take n' m') s
      end
  end.

Definition take {S A} (n : nat) (m : ls_monad S A) : ls_monad S A :=
  LSMonad (ls_step_take n (run_ls_monad m)).

Fixpoint ls_step_drop {S A} (n : nat) (m : S -> ls_step S A) (s : S) : ls_step S A :=
  match n with
  | O => m s
  | S n' =>
      match m s with
      | LSEmpty s => LSEmpty s
      | LSCons _ m' s => ls_step_drop n' m' s
      end
  end.

Definition drop {S A} (n : nat) (m : ls_monad S A) : ls_monad S A :=
  LSMonad (ls_step_drop n (run_ls_monad m)).

Fixpoint ls_step_filter {S A} (f : A -> bool) (m : ls_step S A) : ls_step S A :=
  match m with
  | LSEmpty s => LSEmpty s
  | LSCons x m' s => if f x then LSCons x (fun s => ls_step_filter f (m' s)) s else ls_step_filter f (m' s)
  end.

Definition filter {S A} (f : A -> bool) (m : ls_monad S A) : ls_monad S A :=
  LSMonad (fun s => ls_step_filter f (run_ls_monad m s)).

Fixpoint ls_step_take_while {S A} (f : A -> bool) (m : ls_step S A) : ls_step S A :=
  match m with
  | LSEmpty s => LSEmpty s
  | LSCons x m' s => if f x then LSCons x (fun s => ls_step_take_while f (m' s)) s else LSEmpty s
  end.

Definition take_while {S A} (f : A -> bool) (m : ls_monad S A) : ls_monad S A :=
  LSMonad (fun s => ls_step_take_while f (run_ls_monad m s)).

Fixpoint ls_step_drop_while {S A} (f : A -> bool) (m : ls_step S A) : ls_step S A :=
  match m with
  | LSEmpty s => LSEmpty s
  | LSCons x m' s => if f x then ls_step_drop_while f (m' s) else LSCons x m' s
  end.

Definition drop_while {S A} (f : A -> bool) (m : ls_monad S A) : ls_monad S A :=
  LSMonad (fun s => ls_step_drop_while f (run_ls_monad m s)).

Fixpoint ls_step_zip {S A B} (m1 : ls_step S A) (m2 : S -> ls_step S B) : ls_step S (A * B) :=
  match m1 with
  | LSEmpty s => LSEmpty s
  | LSCons x m1' s =>
      match m2 s with
      | LSEmpty s => LSEmpty s
      | LSCons y m2' s => LSCons (x, y) (fun s => ls_step_zip (m1' s) m2') s
      end
  end.

Definition zip {S A B} (m1 : ls_monad S A) (m2 : ls_monad S B) : ls_monad S (A * B) :=
  LSMonad (fun s => ls_step_zip (run_ls_monad m1 s) (run_ls_monad m2)).

Definition get {S} : ls_monad S S :=
  LSMonad (fun s => LSCons s LSEmpty s).

Definition put {S} (s : S) : ls_monad S unit :=
  LSMonad (fun _ => LSCons tt LSEmpty s).

Definition state {S A} (f : S -> A * S) : ls_monad S A :=
  LSMonad (fun s => let (x, s) := f s in LSCons x LSEmpty s).

Definition gets {S A} (f : S -> A) : ls_monad S A :=
  LSMonad (fun s => LSCons (f s) LSEmpty s).

Definition modify {S} (f : S -> S) : ls_monad S unit :=
  LSMonad (fun s => LSCons tt LSEmpty (f s)).

Fixpoint ls_step_map_state {S A B} (f : A * S -> B * S) (m : ls_step S A) : ls_step S B :=
  match m with
  | LSEmpty s => LSEmpty s
  | LSCons x m' s => let (y, s) := f (x, s) in LSCons y (fun s => ls_step_map_state f (m' s)) s
  end.

Definition map_state {S A B} (f : A * S -> B * S) (m : ls_monad S A) : ls_monad S B :=
  LSMonad (fun s => ls_step_map_state f (run_ls_monad m s)).

Fixpoint ls_step_with_state {S A} (f : S -> S) (m : ls_step S A) : ls_step S A :=
  match m with
  | LSEmpty s => LSEmpty s
  | LSCons x m' s => LSCons x (fun s => ls_step_with_state f (m' (f s))) s
  end.

Definition with_state {S A} (f : S -> S) (m : ls_monad S A) : ls_monad S A :=
  LSMonad (fun s => ls_step_with_state f (run_ls_monad m (f s))).

Definition with_state' {S A} (f : S -> S) (m : ls_monad S A) : ls_monad S A :=
  LSMonad (fun s => run_ls_monad m (f s)).

Module LSMonadNotations.
  Declare Scope ls_monad_scope.
  Delimit Scope ls_monad_scope with ls_monad.
  Bind Scope ls_monad_scope with ls_monad.

  Notation "f <$> m" := (map f m) (at level 65, right associativity) : ls_monad_scope.
  Notation "x <$ m" := (map_const x m) (at level 65, right associativity) : ls_monad_scope.
  Notation "m1 <*> m2" := (apply m1 m2) (at level 55, left associativity) : ls_monad_scope.
  Notation "m1 <* m2" := (seq_left m1 m2) (at level 55, left associativity) : ls_monad_scope.
  Notation "m1 *> m2" := (seq_right m1 m2) (at level 55, left associativity) : ls_monad_scope.
  Notation "m >>= f" := (bind m f) (at level 50, left associativity) : ls_monad_scope.
  Notation "m1 <|> m2" := (combine m1 m2) (at level 55, left associativity) : ls_monad_scope.

  Notation "let+ x := m 'in' k" := (map (fun x => k) m) (at level 200, x binder, right associativity) : ls_monad_scope.
  Notation "let* x := m 'in' k" := (bind m (fun x => k)) (at level 200, x binder, right associativity) : ls_monad_scope.
End LSMonadNotations.
