From Stdlib Require Import List.
Import ListNotations.

Inductive le_step (E A : Type) : Type :=
| LEThrow : E -> le_step E A
| LEEmpty : le_step E A
| LECons : A -> le_step E A -> le_step E A.

Arguments LEThrow {E A} _.
Arguments LEEmpty {E A}.
Arguments LECons {E A} _ _.

Record le_monad (E A : Type) : Type := LEMonad { run_le_monad : le_step E A }.
Definition t : Type -> Type -> Type := le_monad.

Arguments LEMonad {E A} _.
Arguments run_le_monad {E A} _.

Definition empty {E A} : le_monad E A :=
  LEMonad LEEmpty.

Definition pure {E A} (x : A) : le_monad E A :=
  LEMonad (LECons x LEEmpty).

Definition cons {E A} (x : A) (m : le_monad E A) : le_monad E A :=
  LEMonad (LECons x (run_le_monad m)).

Fixpoint le_step_combine {E A} (m1 m2 : le_step E A) : le_step E A :=
  match m1 with
  | LEThrow e => LEThrow e
  | LEEmpty => m2
  | LECons x m1' => LECons x (le_step_combine m1' m2)
  end.

Definition combine {E A} (m1 m2 : le_monad E A) : le_monad E A :=
  LEMonad (le_step_combine (run_le_monad m1) (run_le_monad m2)).

Definition split {E A} (m : le_monad E A) : le_monad E (option (A * le_monad E A)) :=
  LEMonad match run_le_monad m with
    | LEThrow e => LEThrow e
    | LEEmpty => LECons None LEEmpty
    | LECons x m' => LECons (Some (x, LEMonad m')) LEEmpty
    end.

Fixpoint le_step_map {E A B} (f : A -> B) (m : le_step E A) : le_step E B :=
  match m with
  | LEThrow e => LEThrow e
  | LEEmpty => LEEmpty
  | LECons x m' => LECons (f x) (le_step_map f m')
  end.

Definition map {E A B} (f : A -> B) (m : le_monad E A) : le_monad E B :=
  LEMonad (le_step_map f (run_le_monad m)).

Fixpoint le_step_map_const {E A B} (x : B) (m : le_step E A) : le_step E B :=
  match m with
  | LEThrow e => LEThrow e
  | LEEmpty => LEEmpty
  | LECons _ m' => LECons x (le_step_map_const x m')
  end.

Definition map_const {E A B} (x : B) (m : le_monad E A) : le_monad E B :=
  LEMonad (le_step_map_const x (run_le_monad m)).

Fixpoint le_step_apply {E A B} (m1 : le_step E (A -> B)) (m2 : le_step E A) : le_step E B :=
  match m1 with
  | LEThrow e => LEThrow e
  | LEEmpty => LEEmpty
  | LECons f m1' =>
      let fix go n :=
        match n with
        | LEThrow e => LEThrow e
        | LEEmpty => le_step_apply m1' m2
        | LECons x n' => LECons (f x) (go n')
        end
      in go m2
  end.

Definition apply {E A B} (m1 : le_monad E (A -> B)) (m2 : le_monad E A) : le_monad E B :=
  LEMonad (le_step_apply (run_le_monad m1) (run_le_monad m2)).

Fixpoint le_step_seq_left {E A B} (m1 : le_step E A) (m2 : le_step E B) : le_step E A :=
  match m1 with
  | LEThrow e => LEThrow e
  | LEEmpty => LEEmpty
  | LECons x m1' =>
      let fix go n :=
        match n with
        | LEThrow e => LEThrow e
        | LEEmpty => le_step_seq_left m1' m2
        | LECons _ n' => LECons x (go n')
        end
      in go m2
  end.

Definition seq_left {E A B} (m1 : le_monad E A) (m2 : le_monad E B) : le_monad E A :=
  LEMonad (le_step_seq_left (run_le_monad m1) (run_le_monad m2)).

Fixpoint le_step_seq_right {E A B} (m1 : le_step E A) (m2 : le_step E B) : le_step E B :=
  match m1 with
  | LEThrow e => LEThrow e
  | LEEmpty => LEEmpty
  | LECons _ m1' =>
      let fix go n :=
        match n with
        | LEThrow e => LEThrow e
        | LEEmpty => le_step_seq_right m1' m2
        | LECons x n' => LECons x (go n')
        end
      in go m2
  end.

Definition seq_right {E A B} (m1 : le_monad E A) (m2 : le_monad E B) : le_monad E B :=
  LEMonad (le_step_seq_right (run_le_monad m1) (run_le_monad m2)).

Fixpoint le_step_bind {E A B} (m : le_step E A) (f : A -> le_step E B) : le_step E B :=
  match m with
  | LEThrow e => LEThrow e
  | LEEmpty => LEEmpty
  | LECons x m' =>
      let fix go n :=
        match n with
        | LEThrow e => LEThrow e
        | LEEmpty => le_step_bind m' f
        | LECons y n' => LECons y (go n')
        end
      in go (f x)
  end.

Definition bind {E A B} (m : le_monad E A) (f : A -> le_monad E B) : le_monad E B :=
  LEMonad (le_step_bind (run_le_monad m) (fun x => run_le_monad (f x))).

Definition join {E A} (m : le_monad E (le_monad E A)) : le_monad E A :=
  LEMonad (le_step_bind (run_le_monad m) run_le_monad).

Fixpoint le_step_of_list {E A} (xs : list A) : le_step E A :=
  match xs with
  | [] => LEEmpty
  | x :: xs' => LECons x (le_step_of_list xs')
  end.

Definition of_list {E A} (xs : list A) : le_monad E A :=
  LEMonad (le_step_of_list xs).

Fixpoint le_step_take {E A} (n : nat) (m : le_step E A) : le_step E A :=
  match n with
  | O => LEEmpty
  | S n' =>
      match m with
      | LEThrow e => LEThrow e
      | LEEmpty => LEEmpty
      | LECons x m' => LECons x (le_step_take n' m')
      end
  end.

Definition take {E A} (n : nat) (m : le_monad E A) : le_monad E A :=
  LEMonad (le_step_take n (run_le_monad m)).

Fixpoint le_step_drop {E A} (n : nat) (m : le_step E A) : le_step E A :=
  match n with
  | O => m
  | S n' =>
      match m with
      | LEThrow e => LEThrow e
      | LEEmpty => LEEmpty
      | LECons _ m' => le_step_drop n' m'
      end
  end.

Definition drop {E A} (n : nat) (m : le_monad E A) : le_monad E A :=
  LEMonad (le_step_drop n (run_le_monad m)).

Fixpoint le_step_filter {E A} (f : A -> bool) (m : le_step E A) : le_step E A :=
  match m with
  | LEThrow e => LEThrow e
  | LEEmpty => LEEmpty
  | LECons x m' => if f x then LECons x (le_step_filter f m') else le_step_filter f m'
  end.

Definition filter {E A} (f : A -> bool) (m : le_monad E A) : le_monad E A :=
  LEMonad (le_step_filter f (run_le_monad m)).

Fixpoint le_step_take_while {E A} (f : A -> bool) (m : le_step E A) : le_step E A :=
  match m with
  | LEThrow e => LEThrow e
  | LEEmpty => LEEmpty
  | LECons x m' => if f x then LECons x (le_step_take_while f m') else LEEmpty
  end.

Definition take_while {E A} (f : A -> bool) (m : le_monad E A) : le_monad E A :=
  LEMonad (le_step_take_while f (run_le_monad m)).

Fixpoint le_step_drop_while {E A} (f : A -> bool) (m : le_step E A) : le_step E A :=
  match m with
  | LEThrow e => LEThrow e
  | LEEmpty => LEEmpty
  | LECons x m' => if f x then le_step_drop_while f m' else LECons x m'
  end.

Definition drop_while {E A} (f : A -> bool) (m : le_monad E A) : le_monad E A :=
  LEMonad (le_step_drop_while f (run_le_monad m)).

Fixpoint le_step_zip {E A B} (m1 : le_step E A) (m2 : le_step E B) : le_step E (A * B) :=
  match m1 with
  | LEThrow e => LEThrow e
  | LEEmpty => LEEmpty
  | LECons x m1' =>
      match m2 with
      | LEThrow e => LEThrow e
      | LEEmpty => LEEmpty
      | LECons y m2' => LECons (x, y) (le_step_zip m1' m2')
      end
  end.

Definition zip {E A B} (m1 : le_monad E A) (m2 : le_monad E B) : le_monad E (A * B) :=
  LEMonad (le_step_zip (run_le_monad m1) (run_le_monad m2)).

Definition throw {E A} (e : E) : le_monad E A :=
  LEMonad (LEThrow e).

Definition except {E A} (m : E + A) : le_monad E A :=
  LEMonad match m with
    | inl e => LEThrow e
    | inr x => LECons x LEEmpty
    end.

Fixpoint le_step_catch {E A} (m : le_step E A) (f : E -> le_step E A) : le_step E A :=
  match m with
  | LEThrow e => f e
  | LEEmpty => LEEmpty
  | LECons x m' => LECons x (le_step_catch m' f)
  end.

Definition catch {E A} (m : le_monad E A) (f : E -> le_monad E A) : le_monad E A :=
  LEMonad (le_step_catch (run_le_monad m) (fun e => run_le_monad (f e))).

Definition catch' {E A} (m : le_monad E A) (f : E -> le_monad E A) : le_monad E A :=
  LEMonad match run_le_monad m with
    | LEThrow e => run_le_monad (f e)
    | LEEmpty => LEEmpty
    | LECons x m' => LECons x m'
    end.

Fixpoint le_step_try {E A} (m : le_step E A) : le_step E (E + A) :=
  match m with
  | LEThrow e => LECons (inl e) LEEmpty
  | LEEmpty => LEEmpty
  | LECons x m' => LECons (inr x) (le_step_try m')
  end.

Definition try {E A} (m : le_monad E A) : le_monad E (E + A) :=
  LEMonad (le_step_try (run_le_monad m)).

Fixpoint le_step_map_except {E E' A B} (f : E + A -> E' + B) (m : le_step E A) : le_step E' B :=
  match m with
  | LEThrow e =>
      match f (inl e) with
      | inl e => LEThrow e
      | inr x => LECons x LEEmpty
      end
  | LEEmpty => LEEmpty
  | LECons x m' =>
      match f (inr x) with
      | inl e => LEThrow e
      | inr y => LECons y (le_step_map_except f m')
      end
  end.

Definition map_except {E E' A B} (f : E + A -> E' + B) (m : le_monad E A) : le_monad E' B :=
  LEMonad (le_step_map_except f (run_le_monad m)).

Fixpoint le_step_with_except {E E' A} (f : E -> E') (m : le_step E A) : le_step E' A :=
  match m with
  | LEThrow e => LEThrow (f e)
  | LEEmpty => LEEmpty
  | LECons x m' => LECons x (le_step_with_except f m')
  end.

Definition with_except {E E' A} (f : E -> E') (m : le_monad E A) : le_monad E' A :=
  LEMonad (le_step_with_except f (run_le_monad m)).

Module LEMonadNotations.
  Declare Scope le_monad_scope.
  Delimit Scope le_monad_scope with le_monad.
  Bind Scope le_monad_scope with le_monad.

  Notation "f <$> m" := (map f m) (at level 65, right associativity) : le_monad_scope.
  Notation "x <$ m" := (map_const x m) (at level 65, right associativity) : le_monad_scope.
  Notation "m1 <*> m2" := (apply m1 m2) (at level 55, left associativity) : le_monad_scope.
  Notation "m1 <* m2" := (seq_left m1 m2) (at level 55, left associativity) : le_monad_scope.
  Notation "m1 *> m2" := (seq_right m1 m2) (at level 55, left associativity) : le_monad_scope.
  Notation "m >>= f" := (bind m f) (at level 50, left associativity) : le_monad_scope.
  Notation "m1 <|> m2" := (combine m1 m2) (at level 55, left associativity) : le_monad_scope.

  Notation "let+ x := m 'in' k" := (map (fun x => k) m) (at level 200, x binder, right associativity) : le_monad_scope.
  Notation "let* x := m 'in' k" := (bind m (fun x => k)) (at level 200, x binder, right associativity) : le_monad_scope.
End LEMonadNotations.
