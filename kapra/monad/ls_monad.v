From Stdlib Require Import List.
Import ListNotations.

Local Unset Elimination Schemes.
Local Unset Case Analysis Schemes.

Inductive ls_step (S A : Type) : Type :=
| LSEmpty : S -> ls_step S A
| LSCons : A -> ls_monad S A -> S -> ls_step S A
with ls_monad (S A : Type) : Type :=
| LSMonad : (S -> ls_step S A) -> ls_monad S A.

Definition t : Type -> Type -> Type := ls_monad.

Arguments LSEmpty {S A} _.
Arguments LSCons {S A} _ _ _.
Arguments LSMonad {S A} _.

Definition next_ls_step {S A} : ls_monad S A -> S -> ls_step S A :=
  fun '(LSMonad m) => m.

Definition empty {S A} : ls_monad S A :=
  LSMonad LSEmpty.

Definition pure {S A} (x : A) : ls_monad S A :=
  LSMonad (LSCons x empty).

Definition cons {S A} (x : A) (m : ls_monad S A) : ls_monad S A :=
  LSMonad (LSCons x m).

Fixpoint combine {S A} (m1 m2 : ls_monad S A) : ls_monad S A :=
  LSMonad
    (fun s =>
       match next_ls_step m1 s with
       | LSEmpty s => next_ls_step m2 s
       | LSCons x m1' s => LSCons x (combine m1' m2) s
       end).

Definition split {S A} (m : ls_monad S A) : ls_monad S (option (A * ls_monad S A)) :=
  LSMonad
    (fun s =>
       match next_ls_step m s with
       | LSEmpty s => LSCons None empty s
       | LSCons x m' s => LSCons (Some (x, m')) empty s
       end).

Fixpoint map {S A B} (f : A -> B) (m : ls_monad S A) : ls_monad S B :=
  LSMonad
    (fun s =>
       match next_ls_step m s with
       | LSEmpty s => LSEmpty s
       | LSCons x m' s => LSCons (f x) (map f m') s
       end).

Fixpoint map_const {S A B} (x : B) (m : ls_monad S A) : ls_monad S B :=
  LSMonad
    (fun s =>
       match next_ls_step m s with
       | LSEmpty s => LSEmpty s
       | LSCons _ m' s => LSCons x (map_const x m') s
       end).

Fixpoint apply {S A B} (m1 : ls_monad S (A -> B)) (m2 : ls_monad S A) : ls_monad S B :=
  LSMonad
    (fun s =>
       match next_ls_step m1 s with
       | LSEmpty s => LSEmpty s
       | LSCons f m1' s =>
           let fix go n :=
             LSMonad
               (fun s =>
                  match next_ls_step n s with
                  | LSEmpty s => next_ls_step (apply m1' m2) s
                  | LSCons x n' s => LSCons (f x) (go n') s
                  end)
           in next_ls_step (go m2) s
       end).

Fixpoint seq_left {S A B} (m1 : ls_monad S A) (m2 : ls_monad S B) : ls_monad S A :=
  LSMonad
    (fun s =>
       match next_ls_step m1 s with
       | LSEmpty s => LSEmpty s
       | LSCons x m1' s =>
           let fix go n :=
             LSMonad
               (fun s =>
                  match next_ls_step n s with
                  | LSEmpty s => next_ls_step (seq_left m1' m2) s
                  | LSCons _ n' s => LSCons x (go n') s
                  end)
           in next_ls_step (go m2) s
       end).

Fixpoint seq_right {S A B} (m1 : ls_monad S A) (m2 : ls_monad S B) : ls_monad S B :=
  LSMonad
    (fun s =>
       match next_ls_step m1 s with
       | LSEmpty s => LSEmpty s
       | LSCons _ m1' s =>
           let fix go n :=
             LSMonad
               (fun s =>
                  match next_ls_step n s with
                  | LSEmpty s => next_ls_step (seq_right m1' m2) s
                  | LSCons x n' s => LSCons x (go n') s
                  end)
           in next_ls_step (go m2) s
       end).

Fixpoint bind {S A B} (m : ls_monad S A) (f : A -> ls_monad S B) : ls_monad S B :=
  LSMonad
    (fun s =>
       match next_ls_step m s with
       | LSEmpty s => LSEmpty s
       | LSCons x m' s =>
           let fix go n :=
             LSMonad
               (fun s =>
                  match next_ls_step n s with
                  | LSEmpty s => next_ls_step (bind m' f) s
                  | LSCons y n' s => LSCons y (go n') s
                  end)
           in next_ls_step (go (f x)) s
       end).

Fixpoint join {S A} (m : ls_monad S (ls_monad S A)) : ls_monad S A :=
  LSMonad
    (fun s =>
       match next_ls_step m s with
       | LSEmpty s => LSEmpty s
       | LSCons m m' s =>
           let fix go n :=
             LSMonad
               (fun s =>
                  match next_ls_step n s with
                  | LSEmpty s => next_ls_step (join m') s
                  | LSCons x n' s => LSCons x (go n') s
                  end)
           in next_ls_step (go m) s
       end).

Fixpoint of_list {S A} (xs : list A) : ls_monad S A :=
  LSMonad
    (fun s =>
       match xs with
       | [] => LSEmpty s
       | x :: xs' => LSCons x (of_list xs') s
       end).

Fixpoint take {S A} (n : nat) (m : ls_monad S A) : ls_monad S A :=
  LSMonad
    (fun s =>
       match n with
       | O => LSEmpty s
       | S n' =>
           match next_ls_step m s with
           | LSEmpty s => LSEmpty s
           | LSCons x m' s => LSCons x (take n' m') s
           end
       end).

Fixpoint drop {S A} (n : nat) (m : ls_monad S A) : ls_monad S A :=
  LSMonad
    (fun s =>
       match n with
       | O => next_ls_step m s
       | S n' =>
           match next_ls_step m s with
           | LSEmpty s => LSEmpty s
           | LSCons _ m' s => next_ls_step (drop n' m') s
           end
       end).

Fixpoint filter {S A} (f : A -> bool) (m : ls_monad S A) : ls_monad S A :=
  LSMonad
    (fun s =>
       match next_ls_step m s with
       | LSEmpty s => LSEmpty s
       | LSCons x m' s => if f x then LSCons x (filter f m') s else next_ls_step (filter f m') s
       end).

Fixpoint take_while {S A} (f : A -> bool) (m : ls_monad S A) : ls_monad S A :=
  LSMonad
    (fun s =>
       match next_ls_step m s with
       | LSEmpty s => LSEmpty s
       | LSCons x m' s => if f x then LSCons x (take_while f m') s else LSEmpty s
       end).

Fixpoint drop_while {S A} (f : A -> bool) (m : ls_monad S A) : ls_monad S A :=
  LSMonad
    (fun s =>
       match next_ls_step m s with
       | LSEmpty s => LSEmpty s
       | LSCons x m' s => if f x then next_ls_step (drop_while f m') s else LSCons x m' s
       end).

Fixpoint zip {S A B} (m1 : ls_monad S A) (m2 : ls_monad S B) : ls_monad S (A * B) :=
  LSMonad
    (fun s =>
       match next_ls_step m1 s with
       | LSEmpty s => LSEmpty s
       | LSCons x m1' s =>
           match next_ls_step m2 s with
           | LSEmpty s => LSEmpty s
           | LSCons y m2' s => LSCons (x, y) (zip m1' m2') s
           end
       end).

Definition get {S} : ls_monad S S :=
  LSMonad (fun s => LSCons s empty s).

Definition put {S} (s : S) : ls_monad S unit :=
  LSMonad (fun _ => LSCons tt empty s).

Definition state {S A} (f : S -> A * S) : ls_monad S A :=
  LSMonad (fun s => let (x, s) := f s in LSCons x empty s).

Definition gets {S A} (f : S -> A) : ls_monad S A :=
  LSMonad (fun s => LSCons (f s) empty s).

Definition modify {S} (f : S -> S) : ls_monad S unit :=
  LSMonad (fun s => LSCons tt empty (f s)).

Fixpoint map_state {S A B} (f : A * S -> B * S) (m : ls_monad S A) : ls_monad S B :=
  LSMonad
    (fun s =>
       match next_ls_step m s with
       | LSEmpty s => LSEmpty s
       | LSCons x m' s => let (y, s) := f (x, s) in LSCons y (map_state f m') s
       end).

Fixpoint with_state {S A} (f : S -> S) (m : ls_monad S A) : ls_monad S A :=
  LSMonad
    (fun s =>
       match next_ls_step m (f s) with
       | LSEmpty s => LSEmpty s
       | LSCons x m' s => LSCons x (with_state f m') s
       end).

Definition with_state' {S A} (f : S -> S) (m : ls_monad S A) : ls_monad S A :=
  LSMonad (fun s => next_ls_step m (f s)).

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
