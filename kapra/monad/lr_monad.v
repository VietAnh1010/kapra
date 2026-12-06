From Stdlib Require Import List.
Import ListNotations.

Inductive lr_step (R A : Type) : Type :=
| LREmpty : lr_step R A
| LRCons : A -> (R -> lr_step R A) -> lr_step R A.

Arguments LREmpty {R A}.
Arguments LRCons {R A} _ _.

Record lr_monad (R A : Type) : Type := LRMonad { run_lr_monad : R -> lr_step R A }.
Definition t : Type -> Type -> Type := lr_monad.

Arguments LRMonad {R A} _.
Arguments run_lr_monad {R A} _ _.

Definition empty {R A} : lr_monad R A :=
  LRMonad (fun _ => LREmpty).

Definition pure {R A} (x : A) : lr_monad R A :=
  LRMonad (fun _ => LRCons x (fun _ => LREmpty)).

Definition cons {R A} (x : A) (m : lr_monad R A) : lr_monad R A :=
  LRMonad (fun _ => LRCons x (run_lr_monad m)).

Fixpoint lr_step_combine {R A} (m1 : lr_step R A) (m2 : R -> lr_step R A) (r : R) : lr_step R A :=
  match m1 with
  | LREmpty => m2 r
  | LRCons x m1' => LRCons x (fun r => lr_step_combine (m1' r) m2 r)
  end.

Definition combine {R A} (m1 m2 : lr_monad R A) : lr_monad R A :=
  LRMonad (fun r => lr_step_combine (run_lr_monad m1 r) (run_lr_monad m2) r).

Definition split {R A} (m : lr_monad R A) : lr_monad R (option (A * lr_monad R A)) :=
  LRMonad
    (fun r =>
       match run_lr_monad m r with
       | LREmpty => LRCons None (fun _ => LREmpty)
       | LRCons x m' => LRCons (Some (x, LRMonad m')) (fun _ => LREmpty)
       end).

Fixpoint lr_step_map {R A B} (f : A -> B) (m : lr_step R A) : lr_step R B :=
  match m with
  | LREmpty => LREmpty
  | LRCons x m' => LRCons (f x) (fun r => lr_step_map f (m' r))
  end.

Definition map {R A B} (f : A -> B) (m : lr_monad R A) : lr_monad R B :=
  LRMonad (fun r => lr_step_map f (run_lr_monad m r)).

Fixpoint lr_step_map_const {R A B} (x : B) (m : lr_step R A) : lr_step R B :=
  match m with
  | LREmpty => LREmpty
  | LRCons _ m' => LRCons x (fun r => lr_step_map_const x (m' r))
  end.

Definition map_const {R A B} (x : B) (m : lr_monad R A) : lr_monad R B :=
  LRMonad (fun r => lr_step_map_const x (run_lr_monad m r)).

Fixpoint lr_step_apply {R A B} (m1 : lr_step R (A -> B)) (m2 : R -> lr_step R A) (r : R) : lr_step R B :=
  match m1 with
  | LREmpty => LREmpty
  | LRCons f m1' =>
      let fix go n r :=
        match n with
        | LREmpty => lr_step_apply (m1' r) m2 r
        | LRCons x n' => LRCons (f x) (fun r => go (n' r) r)
        end
      in go (m2 r) r
  end.

Definition apply {R A B} (m1 : lr_monad R (A -> B)) (m2 : lr_monad R A) : lr_monad R B :=
  LRMonad (fun r => lr_step_apply (run_lr_monad m1 r) (run_lr_monad m2) r).

Fixpoint lr_step_seq_left {R A B} (m1 : lr_step R A) (m2 : R -> lr_step R B) (r : R) : lr_step R A :=
  match m1 with
  | LREmpty => LREmpty
  | LRCons x m1' =>
      let fix go n r :=
        match n with
        | LREmpty => lr_step_seq_left (m1' r) m2 r
        | LRCons _ n' => LRCons x (fun r => go (n' r) r)
        end
      in go (m2 r) r
  end.

Definition seq_left {R A B} (m1 : lr_monad R A) (m2 : lr_monad R B) : lr_monad R A :=
  LRMonad (fun r => lr_step_seq_left (run_lr_monad m1 r) (run_lr_monad m2) r).

Fixpoint lr_step_seq_right {R A B} (m1 : lr_step R A) (m2 : R -> lr_step R B) (r : R) : lr_step R B :=
  match m1 with
  | LREmpty => LREmpty
  | LRCons _ m1' =>
      let fix go n r :=
        match n with
        | LREmpty => lr_step_seq_right (m1' r) m2 r
        | LRCons x n' => LRCons x (fun r => go (n' r) r)
        end
      in go (m2 r) r
  end.

Definition seq_right {R A B} (m1 : lr_monad R A) (m2 : lr_monad R B) : lr_monad R B :=
  LRMonad (fun r => lr_step_seq_right (run_lr_monad m1 r) (run_lr_monad m2) r).

Fixpoint lr_step_bind {R A B} (m : lr_step R A) (f : A -> R -> lr_step R B) (r : R) : lr_step R B :=
  match m with
  | LREmpty => LREmpty
  | LRCons x m' =>
      let fix go n r :=
        match n with
        | LREmpty => lr_step_bind (m' r) f r
        | LRCons y n' => LRCons y (fun r => go (n' r) r)
        end
      in go (f x r) r
  end.

Definition bind {R A B} (m : lr_monad R A) (f : A -> lr_monad R B) : lr_monad R B :=
  LRMonad (fun r => lr_step_bind (run_lr_monad m r) (fun x => run_lr_monad (f x)) r).

Definition join {R A} (m : lr_monad R (lr_monad R A)) : lr_monad R A :=
  LRMonad (fun r => lr_step_bind (run_lr_monad m r) run_lr_monad r).

Fixpoint lr_step_of_list {R A} (xs : list A) : lr_step R A :=
  match xs with
  | [] => LREmpty
  | x :: xs' => LRCons x (fun _ => lr_step_of_list xs')
  end.

Definition of_list {R A} (xs : list A) : lr_monad R A :=
  LRMonad (fun _ => lr_step_of_list xs).

Fixpoint lr_step_take {R A} (n : nat) (m : R -> lr_step R A) (r : R) : lr_step R A :=
  match n with
  | O => LREmpty
  | S n' =>
      match m r with
      | LREmpty => LREmpty
      | LRCons x m' => LRCons x (lr_step_take n' m')
      end
  end.

Definition take {R A} (n : nat) (m : lr_monad R A) : lr_monad R A :=
  LRMonad (lr_step_take n (run_lr_monad m)).

Fixpoint lr_step_drop {R A} (n : nat) (m : R -> lr_step R A) (r : R) : lr_step R A :=
  match n with
  | O => m r
  | S n' =>
      match m r with
      | LREmpty => LREmpty
      | LRCons _ m' => lr_step_drop n' m' r
      end
  end.

Definition drop {R A} (n : nat) (m : lr_monad R A) : lr_monad R A :=
  LRMonad (lr_step_drop n (run_lr_monad m)).

Fixpoint lr_step_filter {R A} (f : A -> bool) (m : lr_step R A) (r : R) : lr_step R A :=
  match m with
  | LREmpty => LREmpty
  | LRCons x m' => if f x then LRCons x (fun r => lr_step_filter f (m' r) r) else lr_step_filter f (m' r) r
  end.

Definition filter {R A} (f : A -> bool) (m : lr_monad R A) : lr_monad R A :=
  LRMonad (fun r => lr_step_filter f (run_lr_monad m r) r).

Fixpoint lr_step_take_while {R A} (f : A -> bool) (m : lr_step R A) : lr_step R A :=
  match m with
  | LREmpty => LREmpty
  | LRCons x m' => if f x then LRCons x (fun r => lr_step_take_while f (m' r)) else LREmpty
  end.

Definition take_while {R A} (f : A -> bool) (m : lr_monad R A) : lr_monad R A :=
  LRMonad (fun r => lr_step_take_while f (run_lr_monad m r)).

Fixpoint lr_step_drop_while {R A} (f : A -> bool) (m : lr_step R A) (r : R) : lr_step R A :=
  match m with
  | LREmpty => LREmpty
  | LRCons x m' => if f x then lr_step_drop_while f (m' r) r else LRCons x m'
  end.

Definition drop_while {R A} (f : A -> bool) (m : lr_monad R A) : lr_monad R A :=
  LRMonad (fun r => lr_step_drop_while f (run_lr_monad m r) r).

Fixpoint lr_step_zip {R A B} (m1 : lr_step R A) (m2 : R -> lr_step R B) (r : R) : lr_step R (A * B) :=
  match m1 with
  | LREmpty => LREmpty
  | LRCons x m1' =>
      match m2 r with
      | LREmpty => LREmpty
      | LRCons y m2' => LRCons (x, y) (fun r => lr_step_zip (m1' r) m2' r)
      end
  end.

Definition zip {R A B} (m1 : lr_monad R A) (m2 : lr_monad R B) : lr_monad R (A * B) :=
  LRMonad (fun r => lr_step_zip (run_lr_monad m1 r) (run_lr_monad m2) r).

Definition ask {R} : lr_monad R R :=
  LRMonad (fun r => LRCons r (fun _ => LREmpty)).

Definition reader {R A} (f : R -> A) : lr_monad R A :=
  LRMonad (fun r => LRCons (f r) (fun _ => LREmpty)).

Fixpoint lr_step_local {R A} (f : R -> R) (m : lr_step R A) : lr_step R A :=
  match m with
  | LREmpty => LREmpty
  | LRCons x m' => LRCons x (fun r => lr_step_local f (m' (f r)))
  end.

Definition local {R A} (f : R -> R) (m : lr_monad R A) : lr_monad R A :=
  LRMonad (fun r => lr_step_local f (run_lr_monad m (f r))).

Definition local' {R A} (f : R -> R) (m : lr_monad R A) : lr_monad R A :=
  LRMonad (fun r => run_lr_monad m (f r)).

Fixpoint lr_step_with_reader {R' R A} (f : R' -> R) (m : lr_step R A) : lr_step R' A :=
  match m with
  | LREmpty => LREmpty
  | LRCons x m' => LRCons x (fun r => lr_step_with_reader f (m' (f r)))
  end.

Definition with_reader {R' R A} (f : R' -> R) (m : lr_monad R A) : lr_monad R' A :=
  LRMonad (fun r => lr_step_with_reader f (run_lr_monad m (f r))).

Module LRMonadNotations.
  Declare Scope lr_monad_scope.
  Delimit Scope lr_monad_scope with lr_monad.
  Bind Scope lr_monad_scope with lr_monad.

  Notation "f <$> m" := (map f m) (at level 65, right associativity) : lr_monad_scope.
  Notation "x <$ m" := (map_const x m) (at level 65, right associativity) : lr_monad_scope.
  Notation "m1 <*> m2" := (apply m1 m2) (at level 55, left associativity) : lr_monad_scope.
  Notation "m1 <* m2" := (seq_left m1 m2) (at level 55, left associativity) : lr_monad_scope.
  Notation "m1 *> m2" := (seq_right m1 m2) (at level 55, left associativity) : lr_monad_scope.
  Notation "m >>= f" := (bind m f) (at level 50, left associativity) : lr_monad_scope.
  Notation "m1 <|> m2" := (combine m1 m2) (at level 55, left associativity) : lr_monad_scope.

  Notation "let+ x := m 'in' k" := (map (fun x => k) m) (at level 200, x binder, right associativity) : lr_monad_scope.
  Notation "let* x := m 'in' k" := (bind m (fun x => k)) (at level 200, x binder, right associativity) : lr_monad_scope.
End LRMonadNotations.
