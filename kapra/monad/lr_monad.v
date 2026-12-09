From Stdlib Require Import List.
Import ListNotations.

Local Unset Elimination Schemes.
Local Unset Case Analysis Schemes.

Inductive lr_step (R A : Type) : Type :=
| LREmpty : lr_step R A
| LRCons : A -> lr_monad R A -> lr_step R A
with lr_monad (R A : Type) : Type :=
| LRMonad : (R -> lr_step R A) -> lr_monad R A.

Definition t : Type -> Type -> Type := lr_monad.

Arguments LREmpty {R A}.
Arguments LRCons {R A} _ _.
Arguments LRMonad {R A} _.

Definition next_lr_step {R A} : lr_monad R A -> R -> lr_step R A :=
  fun '(LRMonad m) => m.

Definition empty {R A} : lr_monad R A :=
  LRMonad (fun _ => LREmpty).

Definition pure {R A} (x : A) : lr_monad R A :=
  LRMonad (fun _ => LRCons x empty).

Definition cons {R A} (x : A) (m : lr_monad R A) : lr_monad R A :=
  LRMonad (fun _ => LRCons x m).

Fixpoint combine {R A} (m1 m2 : lr_monad R A) : lr_monad R A :=
  LRMonad
    (fun r =>
       match next_lr_step m1 r with
       | LREmpty => next_lr_step m2 r
       | LRCons x m1' => LRCons x (combine m1' m2)
       end).

Definition split {R A} (m : lr_monad R A) : lr_monad R (option (A * lr_monad R A)) :=
  LRMonad
    (fun r =>
       match next_lr_step m r with
       | LREmpty => LRCons None empty
       | LRCons x m' => LRCons (Some (x, m')) empty
       end).

Fixpoint map {R A B} (f : A -> B) (m : lr_monad R A) : lr_monad R B :=
  LRMonad
    (fun r =>
       match next_lr_step m r with
       | LREmpty => LREmpty
       | LRCons x m' => LRCons (f x) (map f m')
       end).

Fixpoint map_const {R A B} (x : B) (m : lr_monad R A) : lr_monad R B :=
  LRMonad
    (fun r =>
       match next_lr_step m r with
       | LREmpty => LREmpty
       | LRCons _ m' => LRCons x (map_const x m')
       end).

Fixpoint apply {R A B} (m1 : lr_monad R (A -> B)) (m2 : lr_monad R A) : lr_monad R B :=
  LRMonad
    (fun r =>
       match next_lr_step m1 r with
       | LREmpty => LREmpty
       | LRCons f m1' =>
           let fix go n :=
             LRMonad
               (fun r =>
                  match next_lr_step n r with
                  | LREmpty => next_lr_step (apply m1' m2) r
                  | LRCons x n' => LRCons (f x) (go n')
                  end)
           in next_lr_step (go m2) r
       end).

Fixpoint seq_left {R A B} (m1 : lr_monad R A) (m2 : lr_monad R B) : lr_monad R A :=
  LRMonad
    (fun r =>
       match next_lr_step m1 r with
       | LREmpty => LREmpty
       | LRCons x m1' =>
           let fix go n :=
             LRMonad
               (fun r =>
                  match next_lr_step n r with
                  | LREmpty => next_lr_step (seq_left m1' m2) r
                  | LRCons _ n' => LRCons x (go n')
                  end)
           in next_lr_step (go m2) r
       end).

Fixpoint seq_right {R A B} (m1 : lr_monad R A) (m2 : lr_monad R B) : lr_monad R B :=
  LRMonad
    (fun r =>
       match next_lr_step m1 r with
       | LREmpty => LREmpty
       | LRCons _ m1' =>
           let fix go n :=
             LRMonad
               (fun r =>
                  match next_lr_step n r with
                  | LREmpty => next_lr_step (seq_right m1' m2) r
                  | LRCons x n' => LRCons x (go n')
                  end)
           in next_lr_step (go m2) r
       end).

Fixpoint bind {R A B} (m : lr_monad R A) (f : A -> lr_monad R B) : lr_monad R B :=
  LRMonad
    (fun r =>
       match next_lr_step m r with
       | LREmpty => LREmpty
       | LRCons x m' =>
           let fix go n :=
             LRMonad
               (fun r =>
                  match next_lr_step n r with
                  | LREmpty => next_lr_step (bind m' f) r
                  | LRCons y n' => LRCons y (go n')
                  end)
           in next_lr_step (go (f x)) r
       end).

Fixpoint join {R A} (m : lr_monad R (lr_monad R A)) : lr_monad R A :=
  LRMonad
    (fun r =>
       match next_lr_step m r with
       | LREmpty => LREmpty
       | LRCons m m' =>
           let fix go n :=
             LRMonad
               (fun r =>
                  match next_lr_step n r with
                  | LREmpty => next_lr_step (join m') r
                  | LRCons x n' => LRCons x (go n')
                  end)
           in next_lr_step (go m) r
       end).

Fixpoint of_list {R A} (xs : list A) : lr_monad R A :=
  LRMonad
    (fun _ =>
       match xs with
       | [] => LREmpty
       | x :: xs' => LRCons x (of_list xs')
       end).

Fixpoint take {R A} (n : nat) (m : lr_monad R A) : lr_monad R A :=
  LRMonad
    (fun r =>
       match n with
       | O => LREmpty
       | S n' =>
           match next_lr_step m r with
           | LREmpty => LREmpty
           | LRCons x m' => LRCons x (take n' m')
           end
       end).

Fixpoint drop {R A} (n : nat) (m : lr_monad R A) : lr_monad R A :=
  LRMonad
    (fun r =>
       match n with
       | O => next_lr_step m r
       | S n' =>
           match next_lr_step m r with
           | LREmpty => LREmpty
           | LRCons _ m' => next_lr_step (drop n' m') r
           end
       end).

Fixpoint filter {R A} (f : A -> bool) (m : lr_monad R A) : lr_monad R A :=
  LRMonad
    (fun r =>
       match next_lr_step m r with
       | LREmpty => LREmpty
       | LRCons x m' => if f x then LRCons x (filter f m') else next_lr_step (filter f m') r
       end).

Fixpoint take_while {R A} (f : A -> bool) (m : lr_monad R A) : lr_monad R A :=
  LRMonad
    (fun r =>
       match next_lr_step m r with
       | LREmpty => LREmpty
       | LRCons x m' => if f x then LRCons x (take_while f m') else LREmpty
       end).

Fixpoint drop_while {R A} (f : A -> bool) (m : lr_monad R A) : lr_monad R A :=
  LRMonad
    (fun r =>
       match next_lr_step m r with
       | LREmpty => LREmpty
       | LRCons x m' => if f x then next_lr_step (drop_while f m') r else LRCons x m'
       end).

Fixpoint zip {R A B} (m1 : lr_monad R A) (m2 : lr_monad R B) : lr_monad R (A * B) :=
  LRMonad
    (fun r =>
       match next_lr_step m1 r with
       | LREmpty => LREmpty
       | LRCons x m1' =>
           match next_lr_step m2 r with
           | LREmpty => LREmpty
           | LRCons y m2' => LRCons (x, y) (zip m1' m2')
           end
       end).

Definition ask {R} : lr_monad R R :=
  LRMonad (fun r => LRCons r empty).

Definition reader {R A} (f : R -> A) : lr_monad R A :=
  LRMonad (fun r => LRCons (f r) empty).

Fixpoint local {R A} (f : R -> R) (m : lr_monad R A) : lr_monad R A :=
  LRMonad
    (fun r =>
       match next_lr_step m (f r) with
       | LREmpty => LREmpty
       | LRCons x m' => LRCons x (local f m')
       end).

Definition local' {R A} (f : R -> R) (m : lr_monad R A) : lr_monad R A :=
  LRMonad (fun r => next_lr_step m (f r)).

Fixpoint with_reader {R' R A} (f : R' -> R) (m : lr_monad R A) : lr_monad R' A :=
  LRMonad
    (fun r =>
       match next_lr_step m (f r) with
       | LREmpty => LREmpty
       | LRCons x m' => LRCons x (with_reader f m')
       end).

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
