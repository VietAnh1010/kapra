From Stdlib Require Import List.
Import ListNotations.

Inductive le_monad (E A : Type) : Type :=
| LEThrow : E -> le_monad E A
| LEEmpty : le_monad E A
| LECons : A -> le_monad E A -> le_monad E A.

Definition t : Type -> Type -> Type := le_monad.

Arguments LEThrow {E A} _.
Arguments LEEmpty {E A}.
Arguments LECons {E A} _ _.

Definition empty {E A} : le_monad E A := LEEmpty.

Definition pure {E A} (x : A) : le_monad E A :=
  LECons x LEEmpty.

Definition cons {E A} : A -> le_monad E A -> le_monad E A := LECons.

Fixpoint combine {E A} (m1 m2 : le_monad E A) : le_monad E A :=
  match m1 with
  | LEThrow e => LEThrow e
  | LEEmpty => m2
  | LECons x m1' => LECons x (combine m1' m2)
  end.

Definition split {E A} (m : le_monad E A) : le_monad E (option (A * le_monad E A)) :=
  match m with
  | LEThrow e => LEThrow e
  | LEEmpty => LECons None LEEmpty
  | LECons x m' => LECons (Some (x, m')) LEEmpty
  end.

Fixpoint map {E A B} (f : A -> B) (m : le_monad E A) : le_monad E B :=
  match m with
  | LEThrow e => LEThrow e
  | LEEmpty => LEEmpty
  | LECons x m' => LECons (f x) (map f m')
  end.

Fixpoint map_const {E A B} (x : B) (m : le_monad E A) : le_monad E B :=
  match m with
  | LEThrow e => LEThrow e
  | LEEmpty => LEEmpty
  | LECons _ m' => LECons x (map_const x m')
  end.

Fixpoint apply {E A B} (m1 : le_monad E (A -> B)) (m2 : le_monad E A) : le_monad E B :=
  match m1 with
  | LEThrow e => LEThrow e
  | LEEmpty => LEEmpty
  | LECons f m1' =>
      let fix go n :=
        match n with
        | LEThrow e => LEThrow e
        | LEEmpty => apply m1' m2
        | LECons x n' => LECons (f x) (go n')
        end
      in go m2
  end.

Fixpoint seq_left {E A B} (m1 : le_monad E A) (m2 : le_monad E B) : le_monad E A :=
  match m1 with
  | LEThrow e => LEThrow e
  | LEEmpty => LEEmpty
  | LECons x m1' =>
      let fix go n :=
        match n with
        | LEThrow e => LEThrow e
        | LEEmpty => seq_left m1' m2
        | LECons _ n' => LECons x (go n')
        end
      in go m2
  end.

Fixpoint seq_right {E A B} (m1 : le_monad E A) (m2 : le_monad E B) : le_monad E B :=
  match m1 with
  | LEThrow e => LEThrow e
  | LEEmpty => LEEmpty
  | LECons _ m1' =>
      let fix go n :=
        match n with
        | LEThrow e => LEThrow e
        | LEEmpty => seq_right m1' m2
        | LECons x n' => LECons x (go n')
        end
      in go m2
  end.

Fixpoint bind {E A B} (m : le_monad E A) (f : A -> le_monad E B) : le_monad E B :=
  match m with
  | LEThrow e => LEThrow e
  | LEEmpty => LEEmpty
  | LECons x m' =>
      let fix go n :=
        match n with
        | LEThrow e => LEThrow e
        | LEEmpty => bind m' f
        | LECons y n' => LECons y (go n')
        end
      in go (f x)
  end.

Fixpoint join {E A} (m : le_monad E (le_monad E A)) : le_monad E A :=
  match m with
  | LEThrow e => LEThrow e
  | LEEmpty => LEEmpty
  | LECons m m' =>
      let fix go n :=
        match n with
        | LEThrow e => LEThrow e
        | LEEmpty => join m'
        | LECons x n' => LECons x (go n')
        end
      in go m
  end.

Fixpoint of_list {E A} (xs : list A) : le_monad E A :=
  match xs with
  | [] => LEEmpty
  | x :: xs' => LECons x (of_list xs')
  end.

Fixpoint take {E A} (n : nat) (m : le_monad E A) : le_monad E A :=
  match n with
  | O => LEEmpty
  | S n' =>
      match m with
      | LEThrow e => LEThrow e
      | LEEmpty => LEEmpty
      | LECons x m' => LECons x (take n' m')
      end
  end.

Fixpoint drop {E A} (n : nat) (m : le_monad E A) : le_monad E A :=
  match n with
  | O => m
  | S n' =>
      match m with
      | LEThrow e => LEThrow e
      | LEEmpty => LEEmpty
      | LECons _ m' => drop n' m'
      end
  end.

Fixpoint filter {E A} (f : A -> bool) (m : le_monad E A) : le_monad E A :=
  match m with
  | LEThrow e => LEThrow e
  | LEEmpty => LEEmpty
  | LECons x m' => if f x then LECons x (filter f m') else filter f m'
  end.

Fixpoint take_while {E A} (f : A -> bool) (m : le_monad E A) : le_monad E A :=
  match m with
  | LEThrow e => LEThrow e
  | LEEmpty => LEEmpty
  | LECons x m' => if f x then LECons x (take_while f m') else LEEmpty
  end.

Fixpoint drop_while {E A} (f : A -> bool) (m : le_monad E A) : le_monad E A :=
  match m with
  | LEThrow e => LEThrow e
  | LEEmpty => LEEmpty
  | LECons x m' => if f x then drop_while f m' else LECons x m'
  end.

Fixpoint zip {E A B} (m1 : le_monad E A) (m2 : le_monad E B) : le_monad E (A * B) :=
  match m1 with
  | LEThrow e => LEThrow e
  | LEEmpty => LEEmpty
  | LECons x m1' =>
      match m2 with
      | LEThrow e => LEThrow e
      | LEEmpty => LEEmpty
      | LECons y m2' => LECons (x, y) (zip m1' m2')
      end
  end.

Definition throw {E A} : E -> le_monad E A := LEThrow.

Definition except {E A} (m : E + A) : le_monad E A :=
  match m with
  | inl e => LEThrow e
  | inr x => LECons x LEEmpty
  end.

Fixpoint catch {E A} (m : le_monad E A) (f : E -> le_monad E A) : le_monad E A :=
  match m with
  | LEThrow e => f e
  | LEEmpty => LEEmpty
  | LECons x m' => LECons x (catch m' f)
  end.

Definition catch' {E A} (m : le_monad E A) (f : E -> le_monad E A) : le_monad E A :=
  match m with
  | LEThrow e => f e
  | LEEmpty => LEEmpty
  | LECons x m' => LECons x m'
  end.

Fixpoint try {E A} (m : le_monad E A) : le_monad E (E + A) :=
  match m with
  | LEThrow e => LECons (inl e) LEEmpty
  | LEEmpty => LEEmpty
  | LECons x m' => LECons (inr x) (try m')
  end.

Fixpoint map_except {E E' A B} (f : E + A -> E' + B) (m : le_monad E A) : le_monad E' B :=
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
      | inr y => LECons y (map_except f m')
      end
  end.

Fixpoint with_except {E E' A} (f : E -> E') (m : le_monad E A) : le_monad E' A :=
  match m with
  | LEThrow e => LEThrow (f e)
  | LEEmpty => LEEmpty
  | LECons x m' => LECons x (with_except f m')
  end.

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
