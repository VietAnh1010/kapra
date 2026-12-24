From Stdlib Require Import FunctionalExtensionality.
From kapra.monad Require Import lr_monad.

Lemma lr_monad_extensionality {R A} (m1 m2 : lr_monad R A) :
  (forall r : R, next_lr_step m1 r = next_lr_step m2 r) -> m1 = m2.
Proof.
  intros H_ext.
  destruct m1 as [m1]. cbn in *.
  destruct m2 as [m2]. cbn in *.
  exact (f_equal LRMonad (functional_extensionality m1 m2 H_ext)).
Qed.

Lemma next_lr_step_empty {R A} (r : R) :
  next_lr_step (@empty R A) r = LREmpty.
Proof. cbv. reflexivity. Qed.

Lemma next_lr_step_pure {R A} (x : A) (r : R) :
  next_lr_step (pure x) r = LRCons x empty.
Proof. cbv. reflexivity. Qed.

Lemma next_lr_step_combine {R A} (m1 m2 : lr_monad R A) (r : R) :
  next_lr_step (combine m1 m2) r =
  match next_lr_step m1 r with
  | LREmpty => next_lr_step m2 r
  | LRCons x m1' => LRCons x (combine m1' m2)
  end.
Proof. destruct m1 as [m1]. cbn. reflexivity. Qed.

Lemma next_lr_step_map {R A B} (f : A -> B) (m : lr_monad R A) (r : R) :
  next_lr_step (map f m) r =
  match next_lr_step m r with
  | LREmpty => LREmpty
  | LRCons x m' => LRCons (f x) (map f m')
  end.
Proof. destruct m as [m]. cbn. reflexivity. Qed.

Lemma next_lr_step_apply {R A B} (m1 : lr_monad R (A -> B)) (m2 : lr_monad R A) (r : R) :
  next_lr_step (apply m1 m2) r =
  match next_lr_step m1 r with
  | LREmpty => LREmpty
  | LRCons f m1' => next_lr_step (combine (map f m2) (apply m1' m2)) r
  end.
Proof.
  destruct m1 as [m1]. cbn.
  destruct (m1 r) as [| f m1'].
  - reflexivity.
  - assert
      (lemma : forall n : lr_monad R A,
          (fix go n :=
             LRMonad
               (fun r =>
                  match next_lr_step n r with
                  | LREmpty => next_lr_step (apply m1' m2) r
                  | LRCons x n' => LRCons (f x) (go n')
                  end)) n =
          combine (map f n) (apply m1' m2)).
    { fix IH 1. intros n.
      destruct n as [n]. cbn.
      apply (f_equal LRMonad).
      apply functional_extensionality. intros r'.
      destruct (n r') as [| x n'].
      - reflexivity.
      - rewrite -> IH. reflexivity. }
    rewrite -> (lemma m2).
    reflexivity.
Qed.

Lemma next_lr_step_bind {R A B} (m : lr_monad R A) (f : A -> lr_monad R B) (r : R) :
  next_lr_step (bind m f) r =
  match next_lr_step m r with
  | LREmpty => LREmpty
  | LRCons x m' => next_lr_step (combine (f x) (bind m' f)) r
  end.
Proof.
  destruct m as [m]. cbn.
  destruct (m r) as [| x m'].
  - reflexivity.
  - assert
      (lemma : forall n : lr_monad R B,
          (fix go n :=
             LRMonad
               (fun r =>
                  match next_lr_step n r with
                  | LREmpty => next_lr_step (bind m' f) r
                  | LRCons y n' => LRCons y (go n')
                  end)) n =
          combine n (bind m' f)).
    { fix IH 1. intros n.
      destruct n as [n]. cbn.
      apply (f_equal LRMonad).
      apply functional_extensionality. intros r'.
      destruct (n r') as [| y n'].
      - reflexivity.
      - rewrite -> IH. reflexivity. }
    rewrite -> (lemma (f x)).
    reflexivity.
Qed.

Lemma next_lr_step_local {R' R A} (f : R' -> R) (m : lr_monad R A) (r : R') :
  next_lr_step (local f m) r =
  match next_lr_step m (f r) with
  | LREmpty => LREmpty
  | LRCons x m' => LRCons x (local f m')
  end.
Proof. destruct m as [m]. cbn. reflexivity. Qed.

Lemma split_empty {R A} :
  split (@empty R A) = pure None.
Proof. cbv. reflexivity. Qed.

Lemma split_cons {R A} (x : A) (m : lr_monad R A) :
  split (cons x m) = pure (Some (x, m)).
Proof. cbv. reflexivity. Qed.

Lemma map_id {R A} (m : lr_monad R A) :
  map (fun x => x) m = m.
Proof.
  revert m. fix IH 1. intros m.
  apply lr_monad_extensionality. intros r.
  rewrite -> next_lr_step_map.
  destruct (next_lr_step m r) as [| x m'].
  - reflexivity.
  - rewrite -> IH. reflexivity.
Qed.

Lemma map_comp {R A B C} (f : B -> C) (g : A -> B) (m : lr_monad R A) :
  map (fun x => f (g x)) m = map f (map g m).
Proof.
  revert m. fix IH 1. intros m.
  apply lr_monad_extensionality. intros r.
  rewrite -> next_lr_step_map.
  rewrite -> next_lr_step_map.
  rewrite -> next_lr_step_map.
  destruct (next_lr_step m r) as [| x m'].
  - reflexivity.
  - rewrite -> IH. reflexivity.
Qed.

Lemma combine_empty_l {R A} (m : lr_monad R A) :
  combine empty m = m.
Proof. cbv. destruct m as [m]. reflexivity. Qed.

Lemma combine_empty_r {R A} (m : lr_monad R A) :
  combine m empty = m.
Proof.
  revert m. fix IH 1. intros m.
  apply lr_monad_extensionality. intros r.
  rewrite -> next_lr_step_combine.
  destruct (next_lr_step m r) as [| x m'].
  - rewrite -> next_lr_step_empty. reflexivity.
  - rewrite -> IH. reflexivity.
Qed.

Lemma combine_assoc {R A} (m1 m2 m3 : lr_monad R A) :
  combine (combine m1 m2) m3 = combine m1 (combine m2 m3).
Proof.
  revert m1. fix IH 1. intros m1.
  apply lr_monad_extensionality. intros r.
  rewrite -> next_lr_step_combine.
  rewrite -> next_lr_step_combine.
  rewrite -> next_lr_step_combine.
  destruct (next_lr_step m1 r) as [| x m1'].
  - rewrite <- next_lr_step_combine. reflexivity.
  - rewrite -> IH. reflexivity.
Qed.

Lemma map_combine_distr {R A B} (f : A -> B) (m1 m2 : lr_monad R A) :
  map f (combine m1 m2) = combine (map f m1) (map f m2).
Proof.
  revert m1. fix IH 1. intros m1.
  apply lr_monad_extensionality. intros r.
  rewrite -> next_lr_step_map.
  rewrite -> next_lr_step_combine.
  rewrite -> next_lr_step_combine.
  rewrite -> next_lr_step_map.
  destruct (next_lr_step m1 r) as [| x m1'].
  - rewrite <- next_lr_step_map. reflexivity.
  - rewrite -> IH. reflexivity.
Qed.

Lemma apply_combine_distr {R A B} (m1 m2 : lr_monad R (A -> B)) (m3 : lr_monad R A) :
  apply (combine m1 m2) m3 = combine (apply m1 m3) (apply m2 m3).
Proof.
  revert m1. fix IH 1. intros m1.
  apply lr_monad_extensionality. intros r.
  rewrite -> next_lr_step_apply.
  rewrite -> next_lr_step_combine.
  rewrite -> next_lr_step_combine.
  rewrite -> next_lr_step_apply.
  destruct (next_lr_step m1 r) as [| f m1'].
  - rewrite <- next_lr_step_apply. reflexivity.
  - rewrite <- next_lr_step_combine.
    rewrite -> combine_assoc.
    rewrite -> IH.
    reflexivity.
Qed.

Lemma bind_combine_distr {R A B} (m1 m2 : lr_monad R A) (f : A -> lr_monad R B) :
  bind (combine m1 m2) f = combine (bind m1 f) (bind m2 f).
Proof.
  revert m1. fix IH 1. intros m1.
  apply lr_monad_extensionality. intros r.
  rewrite -> next_lr_step_bind.
  rewrite -> next_lr_step_combine.
  rewrite -> next_lr_step_combine.
  rewrite -> next_lr_step_bind.
  destruct (next_lr_step m1 r) as [| x m1'].
  - rewrite <- next_lr_step_bind. reflexivity.
  - rewrite <- next_lr_step_combine.
    rewrite -> combine_assoc.
    rewrite -> IH.
    reflexivity.
Qed.

Lemma map_empty {R A B} (f : A -> B) :
  map f (@empty R A) = empty.
Proof. cbv. reflexivity. Qed.

Lemma apply_empty {R A B} (m : lr_monad R A) :
  apply (@empty R (A -> B)) m = empty.
Proof. cbv. reflexivity. Qed.

Lemma bind_empty {R A B} (f : A -> lr_monad R B) :
  bind empty f = empty.
Proof. cbv. reflexivity. Qed.

Lemma map_pure {R A B} (f : A -> B) (x : A) :
  map f (@pure R A x) = pure (f x).
Proof. cbv. reflexivity. Qed.

Lemma apply_pure_l {R A B} (f : A -> B) (m : lr_monad R A) :
  apply (pure f) m = map f m.
Proof.
  apply lr_monad_extensionality. intros r.
  rewrite -> next_lr_step_apply.
  rewrite -> next_lr_step_pure.
  rewrite -> apply_empty.
  rewrite -> combine_empty_r.
  reflexivity.
Qed.

Lemma apply_pure_r {R A B} (m : lr_monad R (A -> B)) (x : A) :
  apply m (pure x) = map (fun f => f x) m.
Proof.
  revert m. fix IH 1. intros m.
  apply lr_monad_extensionality. intros r.
  rewrite -> next_lr_step_apply.
  rewrite -> next_lr_step_map.
  destruct (next_lr_step m r) as [| f m'].
  - reflexivity.
  - rewrite -> next_lr_step_combine.
    rewrite -> next_lr_step_map.
    rewrite -> next_lr_step_pure.
    rewrite -> map_empty.
    rewrite -> combine_empty_l.
    rewrite -> IH.
    reflexivity.
Qed.

Lemma map_apply {R A B C} (f : B -> C) (m1 : lr_monad R (A -> B)) (m2 : lr_monad R A) :
  map f (apply m1 m2) = apply (map (fun g x => f (g x)) m1) m2.
Proof.
  revert m1. fix IH 1. intros m1.
  apply lr_monad_extensionality. intros r.
  rewrite -> next_lr_step_map.
  rewrite -> next_lr_step_apply.
  rewrite -> next_lr_step_apply.
  rewrite -> next_lr_step_map.
  destruct (next_lr_step m1 r) as [| g m1'].
  - reflexivity.
  - rewrite <- next_lr_step_map.
    rewrite -> map_combine_distr.
    rewrite <- map_comp.
    rewrite <- IH.
    reflexivity.
Qed.

Lemma apply_assoc {R A B C} (m1 : lr_monad R (B -> C)) (m2 : lr_monad R (A -> B)) (m3 : lr_monad R A) :
  apply m1 (apply m2 m3) = apply (apply (map (fun f g x => f (g x)) m1) m2) m3.
Proof.
  revert m1. fix IH 1. intros m1.
  apply lr_monad_extensionality. intros r.
  rewrite -> next_lr_step_apply.
  rewrite -> next_lr_step_apply.
  rewrite -> next_lr_step_apply.
  rewrite -> next_lr_step_map.
  destruct (next_lr_step m1 r) as [| f m1'].
  - reflexivity.
  - rewrite <- next_lr_step_apply.
    rewrite -> apply_combine_distr.
    rewrite <- map_apply.
    rewrite <- IH.
    reflexivity.
Qed.

Lemma bind_pure_l {R A B} (x : A) (f : A -> lr_monad R B) :
  bind (pure x) f = f x.
Proof.
  apply lr_monad_extensionality. intros r.
  rewrite -> next_lr_step_bind.
  rewrite -> next_lr_step_pure.
  rewrite -> bind_empty.
  rewrite -> combine_empty_r.
  reflexivity.
Qed.

Lemma bind_pure_r {R A} (m : lr_monad R A) :
  bind m pure = m.
Proof.
  revert m. fix IH 1. intros m.
  apply lr_monad_extensionality. intros r.
  rewrite -> next_lr_step_bind.
  destruct (next_lr_step m r) as [| x m'].
  - reflexivity.
  - rewrite -> next_lr_step_combine.
    rewrite -> next_lr_step_pure.
    rewrite -> combine_empty_l.
    rewrite -> IH.
    reflexivity.
Qed.

Lemma bind_map {R A B} (m1 : lr_monad R (A -> B)) (m2 : lr_monad R A) :
  bind m1 (fun f => map f m2) = apply m1 m2.
Proof.
  revert m1. fix IH 1. intros m1.
  apply lr_monad_extensionality. intros r.
  rewrite -> next_lr_step_bind.
  rewrite -> next_lr_step_apply.
  destruct (next_lr_step m1 r) as [| f m1'].
  - reflexivity.
  - rewrite -> IH. reflexivity.
Qed.

Lemma bind_assoc {R A B C} (m : lr_monad R A) (f : A -> lr_monad R B) (g : B -> lr_monad R C) :
  bind (bind m f) g = bind m (fun x => bind (f x) g).
Proof.
  revert m. fix IH 1. intros m.
  apply lr_monad_extensionality. intros r.
  rewrite -> next_lr_step_bind.
  rewrite -> next_lr_step_bind.
  rewrite -> next_lr_step_bind.
  destruct (next_lr_step m r) as [| x m'].
  - reflexivity.
  - rewrite <- next_lr_step_bind.
    rewrite -> bind_combine_distr.
    rewrite -> IH.
    reflexivity.
Qed.

Lemma ask_ask {R} :
  apply (map pair (@ask R)) ask = map (fun r => (r, r)) ask.
Proof. cbv. reflexivity. Qed.

Lemma local_id {R A} (m : lr_monad R A) :
  local (fun r => r) m = m.
Proof.
  revert m. fix IH 1. intros m.
  apply lr_monad_extensionality. intros r.
  rewrite -> next_lr_step_local.
  destruct (next_lr_step m r) as [| x m'].
  - reflexivity.
  - rewrite -> IH. reflexivity.
Qed.

Lemma local_comp {R'' R' R A} (f : R' -> R) (g : R'' -> R') (m : lr_monad R A) :
  local (fun r => f (g r)) m = local g (local f m).
Proof.
  revert m. fix IH 1. intros m.
  apply lr_monad_extensionality. intros r.
  rewrite -> next_lr_step_local.
  rewrite -> next_lr_step_local.
  rewrite -> next_lr_step_local.
  destruct (next_lr_step m (f (g r))) as [| x m'].
  - reflexivity.
  - rewrite -> IH. reflexivity.
Qed.

Lemma local'_id {R A} (m : lr_monad R A) :
  local' (fun r => r) m = m.
Proof. cbv. destruct m as [m]. reflexivity. Qed.

Lemma local'_comp {R A} (f g : R -> R) (m : lr_monad R A) :
  local' (fun r => f (g r)) m = local' g (local' f m).
Proof. cbv. reflexivity. Qed.
