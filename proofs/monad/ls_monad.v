From Stdlib Require Import FunctionalExtensionality.
From kapra.monad Require Import ls_monad.

Lemma ls_monad_extensionality {S A} (m1 m2 : ls_monad S A) :
  (forall s : S, next_ls_step m1 s = next_ls_step m2 s) -> m1 = m2.
Proof.
  intros H_ext.
  destruct m1 as [m1]. cbn in *.
  destruct m2 as [m2]. cbn in *.
  exact (f_equal LSMonad (functional_extensionality m1 m2 H_ext)).
Qed.

Lemma next_ls_step_empty {S A} (s : S) :
  next_ls_step (@empty S A) s = LSEmpty s.
Proof. cbv. reflexivity. Qed.

Lemma next_ls_step_pure {S A} (x : A) (s : S) :
  next_ls_step (pure x) s = LSCons x empty s.
Proof. cbv. reflexivity. Qed.

Lemma next_ls_step_combine {S A} (m1 m2 : ls_monad S A) (s : S) :
  next_ls_step (combine m1 m2) s =
  match next_ls_step m1 s with
  | LSEmpty s => next_ls_step m2 s
  | LSCons x m1' s => LSCons x (combine m1' m2) s
  end.
Proof. destruct m1 as [m1]. cbn. reflexivity. Qed.

Lemma next_ls_step_map {S A B} (f : A -> B) (m : ls_monad S A) (s : S) :
  next_ls_step (map f m) s =
  match next_ls_step m s with
  | LSEmpty s => LSEmpty s
  | LSCons x m' s => LSCons (f x) (map f m') s
  end.
Proof. destruct m as [m]. cbn. reflexivity. Qed.

Lemma next_ls_step_apply {S A B} (m1 : ls_monad S (A -> B)) (m2 : ls_monad S A) (s : S) :
  next_ls_step (apply m1 m2) s =
  match next_ls_step m1 s with
  | LSEmpty s => LSEmpty s
  | LSCons f m1' s => next_ls_step (combine (map f m2) (apply m1' m2)) s
  end.
Proof.
  destruct m1 as [m1]. cbn.
  destruct (m1 s) as [s' | f m1' s'].
  - reflexivity.
  - assert
      (lemma : forall n : ls_monad S A,
          (fix go n :=
             LSMonad
               (fun s =>
                  match next_ls_step n s with
                  | LSEmpty s => next_ls_step (apply m1' m2) s
                  | LSCons x n' s => LSCons (f x) (go n') s
                  end)) n =
          combine (map f n) (apply m1' m2)).
    { fix IH 1. intros n.
      destruct n as [n]. cbn.
      apply (f_equal LSMonad).
      apply functional_extensionality. intros s''.
      destruct (n s'') as [s''' | x n' s'''].
      - reflexivity.
      - rewrite -> IH. reflexivity. }
    rewrite -> (lemma m2).
    reflexivity.
Qed.

Lemma next_ls_step_bind {S A B} (m : ls_monad S A) (f : A -> ls_monad S B) (s : S) :
  next_ls_step (bind m f) s =
  match next_ls_step m s with
  | LSEmpty s => LSEmpty s
  | LSCons x m' s => next_ls_step (combine (f x) (bind m' f)) s
  end.
Proof.
  destruct m as [m]. cbn.
  destruct (m s) as [s' | x m' s'].
  - reflexivity.
  - assert
      (lemma : forall n : ls_monad S B,
          (fix go n :=
             LSMonad
               (fun s =>
                  match next_ls_step n s with
                  | LSEmpty s => next_ls_step (bind m' f) s
                  | LSCons y n' s => LSCons y (go n') s
                  end)) n =
          combine n (bind m' f)).
    { fix IH 1. intros n.
      destruct n as [n]. cbn.
      apply (f_equal LSMonad).
      apply functional_extensionality. intros s''.
      destruct (n s'') as [s''' | y n' s'''].
      - reflexivity.
      - rewrite -> IH. reflexivity. }
    rewrite -> (lemma (f x)).
    reflexivity.
Qed.

Lemma next_ls_step_with_state {S A} (f : S -> S) (m : ls_monad S A) (s : S) :
  next_ls_step (with_state f m) s =
  match next_ls_step m (f s) with
  | LSEmpty s => LSEmpty s
  | LSCons x m' s => LSCons x (with_state f m') s
  end.
Proof. destruct m as [m]. cbn. reflexivity. Qed.

Lemma split_empty {S A} :
  split (@empty S A) = pure None.
Proof. cbv. reflexivity. Qed.

Lemma split_cons {S A} (x : A) (m : ls_monad S A) :
  split (cons x m) = pure (Some (x, m)).
Proof. cbv. reflexivity. Qed.

Lemma map_id {S A} (m : ls_monad S A) :
  map (fun x => x) m = m.
Proof.
  revert m. fix IH 1. intros m.
  apply ls_monad_extensionality. intros s.
  rewrite -> next_ls_step_map.
  destruct (next_ls_step m s) as [s' | x m' s'].
  - reflexivity.
  - rewrite -> IH. reflexivity.
Qed.

Lemma map_comp {S A B C} (f : B -> C) (g : A -> B) (m : ls_monad S A) :
  map (fun x => f (g x)) m = map f (map g m).
Proof.
  revert m. fix IH 1. intros m.
  apply ls_monad_extensionality. intros s.
  rewrite -> next_ls_step_map.
  rewrite -> next_ls_step_map.
  rewrite -> next_ls_step_map.
  destruct (next_ls_step m s) as [s' | x m' s'].
  - reflexivity.
  - rewrite -> IH. reflexivity.
Qed.

Lemma combine_empty_l {S A} (m : ls_monad S A) :
  combine empty m = m.
Proof. cbv. destruct m as [m]. reflexivity. Qed.

Lemma combine_empty_r {S A} (m : ls_monad S A) :
  combine m empty = m.
Proof.
  revert m. fix IH 1. intros m.
  apply ls_monad_extensionality. intros s.
  rewrite -> next_ls_step_combine.
  destruct (next_ls_step m s) as [s' | x m' s'].
  - rewrite -> next_ls_step_empty. reflexivity.
  - rewrite -> IH. reflexivity.
Qed.

Lemma combine_assoc {S A} (m1 m2 m3 : ls_monad S A) :
  combine (combine m1 m2) m3 = combine m1 (combine m2 m3).
Proof.
  revert m1. fix IH 1. intros m1.
  apply ls_monad_extensionality. intros s.
  rewrite -> next_ls_step_combine.
  rewrite -> next_ls_step_combine.
  rewrite -> next_ls_step_combine.
  destruct (next_ls_step m1 s) as [s' | x m1' s'].
  - rewrite <- next_ls_step_combine. reflexivity.
  - rewrite -> IH. reflexivity.
Qed.

Lemma map_combine_distr {S A B} (f : A -> B) (m1 m2 : ls_monad S A) :
  map f (combine m1 m2) = combine (map f m1) (map f m2).
Proof.
  revert m1. fix IH 1. intros m1.
  apply ls_monad_extensionality. intros s.
  rewrite -> next_ls_step_map.
  rewrite -> next_ls_step_combine.
  rewrite -> next_ls_step_combine.
  rewrite -> next_ls_step_map.
  destruct (next_ls_step m1 s) as [s' | x m1' s'].
  - rewrite <- next_ls_step_map. reflexivity.
  - rewrite -> IH. reflexivity.
Qed.

Lemma apply_combine_distr {S A B} (m1 m2 : ls_monad S (A -> B)) (m3 : ls_monad S A) :
  apply (combine m1 m2) m3 = combine (apply m1 m3) (apply m2 m3).
Proof.
  revert m1. fix IH 1. intros m1.
  apply ls_monad_extensionality. intros s.
  rewrite -> next_ls_step_apply.
  rewrite -> next_ls_step_combine.
  rewrite -> next_ls_step_combine.
  rewrite -> next_ls_step_apply.
  destruct (next_ls_step m1 s) as [s' | f m1' s'].
  - rewrite <- next_ls_step_apply. reflexivity.
  - rewrite <- next_ls_step_combine.
    rewrite -> combine_assoc.
    rewrite -> IH.
    reflexivity.
Qed.

Lemma bind_combine_distr {S A B} (m1 m2 : ls_monad S A) (f : A -> ls_monad S B) :
  bind (combine m1 m2) f = combine (bind m1 f) (bind m2 f).
Proof.
  revert m1. fix IH 1. intros m1.
  apply ls_monad_extensionality. intros s.
  rewrite -> next_ls_step_bind.
  rewrite -> next_ls_step_combine.
  rewrite -> next_ls_step_combine.
  rewrite -> next_ls_step_bind.
  destruct (next_ls_step m1 s) as [s' | x m1' s'].
  - rewrite <- next_ls_step_bind. reflexivity.
  - rewrite <- next_ls_step_combine.
    rewrite -> combine_assoc.
    rewrite -> IH.
    reflexivity.
Qed.

Lemma map_empty {S A B} (f : A -> B) :
  map f (@empty S A) = empty.
Proof. cbv. reflexivity. Qed.

Lemma apply_empty {S A B} (m : ls_monad S A) :
  apply (@empty S (A -> B)) m = empty.
Proof. cbv. reflexivity. Qed.

Lemma bind_empty {S A B} (f : A -> ls_monad S B) :
  bind empty f = empty.
Proof. cbv. reflexivity. Qed.

Lemma map_pure {S A B} (f : A -> B) (x : A) :
  map f (@pure S A x) = pure (f x).
Proof. cbv. reflexivity. Qed.

Lemma apply_pure_l {S A B} (f : A -> B) (m : ls_monad S A) :
  apply (pure f) m = map f m.
Proof.
  apply ls_monad_extensionality. intros s.
  rewrite -> next_ls_step_apply.
  rewrite -> next_ls_step_pure.
  rewrite -> apply_empty.
  rewrite -> combine_empty_r.
  reflexivity.
Qed.

Lemma apply_pure_r {S A B} (m : ls_monad S (A -> B)) (x : A) :
  apply m (pure x) = map (fun f => f x) m.
Proof.
  revert m. fix IH 1. intros m.
  apply ls_monad_extensionality. intros s.
  rewrite -> next_ls_step_apply.
  rewrite -> next_ls_step_map.
  destruct (next_ls_step m s) as [s' | f m' s'].
  - reflexivity.
  - rewrite -> next_ls_step_combine.
    rewrite -> next_ls_step_map.
    rewrite -> next_ls_step_pure.
    rewrite -> map_empty.
    rewrite -> combine_empty_l.
    rewrite -> IH.
    reflexivity.
Qed.

Lemma map_apply {S A B C} (f : B -> C) (m1 : ls_monad S (A -> B)) (m2 : ls_monad S A) :
  map f (apply m1 m2) = apply (map (fun g x => f (g x)) m1) m2.
Proof.
  revert m1. fix IH 1. intros m1.
  apply ls_monad_extensionality. intros s.
  rewrite -> next_ls_step_map.
  rewrite -> next_ls_step_apply.
  rewrite -> next_ls_step_apply.
  rewrite -> next_ls_step_map.
  destruct (next_ls_step m1 s) as [s' | g m1' s'].
  - reflexivity.
  - rewrite <- next_ls_step_map.
    rewrite -> map_combine_distr.
    rewrite <- map_comp.
    rewrite <- IH.
    reflexivity.
Qed.

Lemma apply_assoc {S A B C} (m1 : ls_monad S (B -> C)) (m2 : ls_monad S (A -> B)) (m3 : ls_monad S A) :
  apply m1 (apply m2 m3) = apply (apply (map (fun f g x => f (g x)) m1) m2) m3.
Proof.
  revert m1. fix IH 1. intros m1.
  apply ls_monad_extensionality. intros s.
  rewrite -> next_ls_step_apply.
  rewrite -> next_ls_step_apply.
  rewrite -> next_ls_step_apply.
  rewrite -> next_ls_step_map.
  destruct (next_ls_step m1 s) as [s' | f m1' s'].
  - reflexivity.
  - rewrite <- next_ls_step_apply.
    rewrite -> apply_combine_distr.
    rewrite <- map_apply.
    rewrite <- IH.
    reflexivity.
Qed.

Lemma bind_pure_l {S A B} (x : A) (f : A -> ls_monad S B) :
  bind (pure x) f = f x.
Proof.
  apply ls_monad_extensionality. intros s.
  rewrite -> next_ls_step_bind.
  rewrite -> next_ls_step_pure.
  rewrite -> bind_empty.
  rewrite -> combine_empty_r.
  reflexivity.
Qed.

Lemma bind_pure_r {S A} (m : ls_monad S A) :
  bind m pure = m.
Proof.
  revert m. fix IH 1. intros m.
  apply ls_monad_extensionality. intros s.
  rewrite -> next_ls_step_bind.
  destruct (next_ls_step m s) as [s' | x m' s'].
  - reflexivity.
  - rewrite -> next_ls_step_combine.
    rewrite -> next_ls_step_pure.
    rewrite -> combine_empty_l.
    rewrite -> IH.
    reflexivity.
Qed.

Lemma bind_map {S A B} (m1 : ls_monad S (A -> B)) (m2 : ls_monad S A) :
  bind m1 (fun f => map f m2) = apply m1 m2.
Proof.
  revert m1. fix IH 1. intros m1.
  apply ls_monad_extensionality. intros s.
  rewrite -> next_ls_step_bind.
  rewrite -> next_ls_step_apply.
  destruct (next_ls_step m1 s) as [s' | f m1' s'].
  - reflexivity.
  - rewrite -> IH. reflexivity.
Qed.

Lemma bind_assoc {S A B C} (m : ls_monad S A) (f : A -> ls_monad S B) (g : B -> ls_monad S C) :
  bind (bind m f) g = bind m (fun x => bind (f x) g).
Proof.
  revert m. fix IH 1. intros m.
  apply ls_monad_extensionality. intros s.
  rewrite -> next_ls_step_bind.
  rewrite -> next_ls_step_bind.
  rewrite -> next_ls_step_bind.
  destruct (next_ls_step m s) as [s' | x m' s'].
  - reflexivity.
  - rewrite <- next_ls_step_bind.
    rewrite -> bind_combine_distr.
    rewrite -> IH.
    reflexivity.
Qed.

Lemma get_put {S} :
  bind (@get S) put = pure tt.
Proof. cbv. reflexivity. Qed.

Lemma put_get {S} (s : S) :
  seq_right (put s) get = seq_right (put s) (pure s).
Proof. cbv. reflexivity. Qed.

Lemma put_put {S} (s1 s2 : S) :
  seq_right (put s1) (put s2) = put s2.
Proof. cbv. reflexivity. Qed.

Lemma with_state_id {S A} (m : ls_monad S A) :
  with_state (fun s => s) m = m.
Proof.
  revert m. fix IH 1. intros m.
  apply ls_monad_extensionality. intros s.
  rewrite -> next_ls_step_with_state.
  destruct (next_ls_step m s) as [s' | x m' s'].
  - reflexivity.
  - rewrite -> IH. reflexivity.
Qed.

Lemma with_state_comp {S A} (f g : S -> S) (m : ls_monad S A) :
  with_state (fun s => f (g s)) m = with_state g (with_state f m).
Proof.
  revert m. fix IH 1. intros m.
  apply ls_monad_extensionality. intros s.
  rewrite -> next_ls_step_with_state.
  rewrite -> next_ls_step_with_state.
  rewrite -> next_ls_step_with_state.
  destruct (next_ls_step m (f (g s))) as [s' | x m' s'].
  - reflexivity.
  - rewrite -> IH. reflexivity.
Qed.

Lemma with_state'_id {S A} (m : ls_monad S A) :
  with_state' (fun s => s) m = m.
Proof. cbv. destruct m as [m]. reflexivity. Qed.

Lemma with_state'_comp {S A} (f g : S -> S) (m : ls_monad S A) :
  with_state' (fun s => f (g s)) m = with_state' g (with_state' f m).
Proof. cbv. reflexivity. Qed.
