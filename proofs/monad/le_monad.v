From kapra.monad Require Import le_monad.

Lemma fold_unfold_le_step_combine_LECons {E A} (x : A) (m1' m2 : le_step E A) :
  le_step_combine (LECons x m1') m2 =
  LECons x (le_step_combine m1' m2).
Proof. reflexivity. Qed.

Lemma fold_unfold_le_step_map_LECons {E A B} (f : A -> B) (x : A) (m' : le_step E A) :
  le_step_map f (LECons x m') =
  LECons (f x) (le_step_map f m').
Proof. reflexivity. Qed.

Lemma fold_unfold_le_step_apply_LEEmpty {E A B} (m2 : le_step E A) :
  le_step_apply (@LEEmpty E (A -> B)) m2 = LEEmpty.
Proof. reflexivity. Qed.

Lemma fold_unfold_le_step_bind_LEEmpty {E A B} (f : A -> le_step E B) :
  le_step_bind LEEmpty f = LEEmpty.
Proof. reflexivity. Qed.

Lemma le_step_apply_LECons {E A B} (f : A -> B) (m1' : le_step E (A -> B)) (m2 : le_step E A) :
  le_step_apply (LECons f m1') m2 =
  le_step_combine (le_step_map f m2) (le_step_apply m1' m2).
Proof.
  cbn. assert
    (lemma : forall n : le_step E A,
        (fix go n :=
           match n with
           | LEThrow e => LEThrow e
           | LEEmpty => le_step_apply m1' m2
           | LECons x n' => LECons (f x) (go n')
           end) n =
        le_step_combine (le_step_map f n) (le_step_apply m1' m2)).
  { intros n.
    induction n as [e | | x n' IHn'].
    - cbn. reflexivity.
    - cbn. reflexivity.
    - cbn. rewrite -> IHn'. reflexivity. }
  exact (lemma m2).
Qed.

Lemma le_step_seq_left_LECons {E A B} (x : A) (m1' : le_step E A) (m2 : le_step E B) :
  le_step_seq_left (LECons x m1') m2 =
  le_step_combine (le_step_map_const x m2) (le_step_seq_left m1' m2).
Proof.
  cbn. assert
    (lemma : forall n : le_step E B,
        (fix go n :=
           match n with
           | LEThrow e => LEThrow e
           | LEEmpty => le_step_seq_left m1' m2
           | LECons _ n' => LECons x (go n')
           end) n =
        le_step_combine (le_step_map_const x n) (le_step_seq_left m1' m2)).
  { intros n.
    induction n as [e | | y n' IHn'].
    - cbn. reflexivity.
    - cbn. reflexivity.
    - cbn. rewrite -> IHn'. reflexivity. }
  exact (lemma m2).
Qed.

Lemma le_step_seq_right_LECons {E A B} (x : A) (m1' : le_step E A) (m2 : le_step E B) :
  le_step_seq_right (LECons x m1') m2 =
  le_step_combine m2 (le_step_seq_right m1' m2).
Proof.
  cbn. assert
    (lemma : forall n : le_step E B,
        (fix go n :=
           match n with
           | LEThrow e => LEThrow e
           | LEEmpty => le_step_seq_right m1' m2
           | LECons y n' => LECons y (go n')
           end) n =
        le_step_combine n (le_step_seq_right m1' m2)).
  { intros n.
    induction n as [e | | y n' IHn'].
    - cbn. reflexivity.
    - cbn. reflexivity.
    - cbn. rewrite -> IHn'. reflexivity. }
  exact (lemma m2).
Qed.

Lemma le_step_bind_LECons {E A B} (x : A) (m' : le_step E A) (f : A -> le_step E B) :
  le_step_bind (LECons x m') f =
  le_step_combine (f x) (le_step_bind m' f).
Proof.
  cbn. assert
    (lemma : forall n : le_step E B,
        (fix go n :=
           match n with
           | LEThrow e => LEThrow e
           | LEEmpty => le_step_bind m' f
           | LECons y n' => LECons y (go n')
           end) n =
        le_step_combine n (le_step_bind m' f)).
  { intros n.
    induction n as [e | | y n' IHn'].
    - cbn. reflexivity.
    - cbn. reflexivity.
    - cbn. rewrite -> IHn'. reflexivity. }
  exact (lemma (f x)).
Qed.

Lemma split_empty {E A} :
  split (@empty E A) = pure None.
Proof. cbv. reflexivity. Qed.

Lemma split_cons {E A} (x : A) (m : le_monad E A) :
  split (cons x m) = pure (Some (x, m)).
Proof. cbv. destruct m as [m]. reflexivity. Qed.

Lemma le_step_map_id {E A} (m : le_step E A) :
  le_step_map (fun x => x) m = m.
Proof.
  induction m as [e | | x m' IHm'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - cbn. rewrite -> IHm'. reflexivity.
Qed.

Lemma map_id {E A} (m : le_monad E A) :
  map (fun x => x) m = m.
Proof.
  unfold map. destruct m as [m]. cbn. f_equal.
  exact (le_step_map_id m).
Qed.

Lemma le_step_map_comp {E A B C} (f : B -> C) (g : A -> B) (m : le_step E A) :
  le_step_map (fun x => f (g x)) m =
  le_step_map f (le_step_map g m).
Proof.
  induction m as [e | | x m' IHm'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - cbn. rewrite -> IHm'. reflexivity.
Qed.

Lemma map_comp {E A B C} (f : B -> C) (g : A -> B) (m : le_monad E A) :
  map (fun x => f (g x)) m = map f (map g m).
Proof.
  unfold map. cbn. f_equal.
  exact (le_step_map_comp f g (run_le_monad m)).
Qed.

Lemma combine_empty_l {E A} (m : le_monad E A) :
  combine empty m = m.
Proof. cbv. destruct m as [m]. reflexivity. Qed.

Lemma le_step_combine_empty_r {E A} (m : le_step E A) :
  le_step_combine m LEEmpty = m.
Proof.
  induction m as [e | | x m' IHm'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - cbn. rewrite -> IHm'. reflexivity.
Qed.

Lemma combine_empty_r {E A} (m : le_monad E A) :
  combine m empty = m.
Proof.
  unfold combine. destruct m as [m]. cbn. f_equal.
  exact (le_step_combine_empty_r m).
Qed.

Lemma le_step_combine_assoc {E A} (m1 m2 m3 : le_step E A) :
  le_step_combine (le_step_combine m1 m2) m3 =
  le_step_combine m1 (le_step_combine m2 m3).
Proof.
  induction m1 as [e | | x m1' IHm1'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - cbn. rewrite -> IHm1'. reflexivity.
Qed.

Lemma combine_assoc {E A} (m1 m2 m3 : le_monad E A) :
  combine (combine m1 m2) m3 = combine m1 (combine m2 m3).
Proof.
  unfold combine. cbn. f_equal.
  exact (le_step_combine_assoc (run_le_monad m1) (run_le_monad m2) (run_le_monad m3)).
Qed.

Lemma le_step_map_combine_distr {E A B} (f : A -> B) (m1 m2 : le_step E A) :
  le_step_map f (le_step_combine m1 m2) =
  le_step_combine (le_step_map f m1) (le_step_map f m2).
Proof.
  induction m1 as [e | | x m1' IHm1'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - cbn. rewrite -> IHm1'. reflexivity.
Qed.

Lemma map_combine_distr {E A B} (f : A -> B) (m1 m2 : le_monad E A) :
  map f (combine m1 m2) = combine (map f m1) (map f m2).
Proof.
  unfold map, combine. cbn. f_equal.
  exact (le_step_map_combine_distr f (run_le_monad m1) (run_le_monad m2)).
Qed.

Lemma le_step_apply_combine_distr {E A B} (m1 m2 : le_step E (A -> B)) (m3 : le_step E A) :
  le_step_apply (le_step_combine m1 m2) m3 =
  le_step_combine (le_step_apply m1 m3) (le_step_apply m2 m3).
Proof.
  induction m1 as [e | | f m1' IHm1'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - rewrite -> fold_unfold_le_step_combine_LECons.
    rewrite -> le_step_apply_LECons.
    rewrite -> le_step_apply_LECons.
    rewrite -> le_step_combine_assoc.
    rewrite -> IHm1'.
    reflexivity.
Qed.

Lemma apply_combine_distr {E A B} (m1 m2 : le_monad E (A -> B)) (m3 : le_monad E A) :
  apply (combine m1 m2) m3 = combine (apply m1 m3) (apply m2 m3).
Proof.
  unfold apply, combine. cbn. f_equal.
  exact (le_step_apply_combine_distr (run_le_monad m1) (run_le_monad m2) (run_le_monad m3)).
Qed.

Lemma le_step_bind_combine_distr {E A B} (m1 m2 : le_step E A) (f : A -> le_step E B) :
  le_step_bind (le_step_combine m1 m2) f =
  le_step_combine (le_step_bind m1 f) (le_step_bind m2 f).
Proof.
  induction m1 as [e | | x m1' IHm1'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - rewrite -> fold_unfold_le_step_combine_LECons.
    rewrite -> le_step_bind_LECons.
    rewrite -> le_step_bind_LECons.
    rewrite -> le_step_combine_assoc.
    rewrite -> IHm1'.
    reflexivity.
Qed.

Lemma bind_combine_distr {E A B} (m1 m2 : le_monad E A) (f : A -> le_monad E B) :
  bind (combine m1 m2) f = combine (bind m1 f) (bind m2 f).
Proof.
  unfold bind, combine. cbn. f_equal.
  exact (le_step_bind_combine_distr (run_le_monad m1) (run_le_monad m2) (fun x => run_le_monad (f x))).
Qed.

Lemma map_empty {E A B} (f : A -> B) :
  map f (@empty E A) = empty.
Proof. cbv. reflexivity. Qed.

Lemma apply_empty {E A B} (m : le_monad E A) :
  apply (@empty E (A -> B)) m = empty.
Proof. cbv. reflexivity. Qed.

Lemma bind_empty {E A B} (f : A -> le_monad E B) :
  bind empty f = empty.
Proof. cbv. reflexivity. Qed.

Lemma map_pure {E A B} (f : A -> B) (x : A) :
  map f (@pure E A x) = pure (f x).
Proof. cbv. reflexivity. Qed.

Lemma apply_pure_l {E A B} (f : A -> B) (m : le_monad E A) :
  apply (pure f) m = map f m.
Proof.
  unfold apply, pure, map. cbn [run_le_monad]. f_equal.
  rewrite -> le_step_apply_LECons.
  rewrite -> fold_unfold_le_step_apply_LEEmpty.
  rewrite -> le_step_combine_empty_r.
  reflexivity.
Qed.

Lemma le_step_apply_pure_r {E A B} (m : le_step E (A -> B)) (x : A) :
  le_step_apply m (LECons x LEEmpty) =
  le_step_map (fun f => f x) m.
Proof.
  induction m as [e | | f m' IHm'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - cbn. rewrite -> IHm'. reflexivity.
Qed.

Lemma apply_pure_r {E A B} (m : le_monad E (A -> B)) (x : A) :
  apply m (pure x) = map (fun f => f x) m.
Proof.
  unfold apply, map. cbn. f_equal.
  exact (le_step_apply_pure_r (run_le_monad m) x).
Qed.

Lemma le_step_map_apply {E A B C} (f : B -> C) (m1 : le_step E (A -> B)) (m2 : le_step E A) :
  le_step_map f (le_step_apply m1 m2) =
  le_step_apply (le_step_map (fun g x => f (g x)) m1) m2.
Proof.
  induction m1 as [e | | g m1' IHm1'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - rewrite -> le_step_apply_LECons.
    rewrite -> fold_unfold_le_step_map_LECons.
    rewrite -> le_step_apply_LECons.
    rewrite -> le_step_map_combine_distr.
    rewrite <- le_step_map_comp.
    rewrite <- IHm1'.
    reflexivity.
Qed.

Lemma map_apply {E A B C} (f : B -> C) (m1 : le_monad E (A -> B)) (m2 : le_monad E A) :
  map f (apply m1 m2) = apply (map (fun g x => f (g x)) m1) m2.
Proof.
  unfold map, apply. cbn. f_equal.
  exact (le_step_map_apply f (run_le_monad m1) (run_le_monad m2)).
Qed.

Lemma le_step_apply_assoc {E A B C} (m1 : le_step E (B -> C)) (m2 : le_step E (A -> B)) (m3 : le_step E A) :
  le_step_apply m1 (le_step_apply m2 m3) =
  le_step_apply (le_step_apply (le_step_map (fun f g x => f (g x)) m1) m2) m3.
Proof.
  induction m1 as [e | | f m1' IHm1'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - rewrite -> le_step_apply_LECons.
    rewrite -> fold_unfold_le_step_map_LECons.
    rewrite -> le_step_apply_LECons.
    rewrite -> le_step_apply_combine_distr.
    rewrite <- le_step_map_apply.
    rewrite <- IHm1'.
    reflexivity.
Qed.

Lemma apply_assoc {E A B C} (m1 : le_monad E (B -> C)) (m2 : le_monad E (A -> B)) (m3 : le_monad E A) :
  apply m1 (apply m2 m3) = apply (apply (map (fun f g x => f (g x)) m1) m2) m3.
Proof.
  unfold apply, map. cbn. f_equal.
  exact (le_step_apply_assoc (run_le_monad m1) (run_le_monad m2) (run_le_monad m3)).
Qed.

Lemma bind_pure_l {E A B} (x : A) (f : A -> le_monad E B) :
  bind (pure x) f = f x.
Proof.
  unfold bind, pure. cbn [run_le_monad].
  rewrite -> le_step_bind_LECons.
  rewrite -> fold_unfold_le_step_bind_LEEmpty.
  rewrite -> le_step_combine_empty_r.
  destruct (f x) as [m]. cbn. reflexivity.
Qed.

Lemma le_step_bind_pure_r {E A} (m : le_step E A) :
  le_step_bind m (fun x => LECons x LEEmpty) = m.
Proof.
  induction m as [e | | x m' IHm'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - cbn. rewrite -> IHm'. reflexivity.
Qed.

Lemma bind_pure_r {E A} (m : le_monad E A) :
  bind m pure = m.
Proof.
  unfold bind. destruct m as [m]. cbn. f_equal.
  exact (le_step_bind_pure_r m).
Qed.

Lemma le_step_bind_map {E A B} (m1 : le_step E (A -> B)) (m2 : le_step E A) :
  le_step_bind m1 (fun f => le_step_map f m2) =
  le_step_apply m1 m2.
Proof.
  induction m1 as [e | | f m1' IHm1'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - rewrite -> le_step_bind_LECons.
    rewrite -> le_step_apply_LECons.
    rewrite -> IHm1'.
    reflexivity.
Qed.

Lemma bind_map {E A B} (m1 : le_monad E (A -> B)) (m2 : le_monad E A) :
  bind m1 (fun f => map f m2) = apply m1 m2.
Proof.
  unfold bind, map, apply. cbn. f_equal.
  exact (le_step_bind_map (run_le_monad m1) (run_le_monad m2)).
Qed.

Lemma le_step_bind_assoc {E A B C} (m : le_step E A) (f : A -> le_step E B) (g : B -> le_step E C) :
  le_step_bind (le_step_bind m f) g =
  le_step_bind m (fun x => le_step_bind (f x) g).
Proof.
  induction m as [e | | x m' IHm'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - rewrite -> le_step_bind_LECons.
    rewrite -> le_step_bind_LECons.
    rewrite -> le_step_bind_combine_distr.
    rewrite -> IHm'.
    reflexivity.
Qed.

Lemma bind_assoc {E A B C} (m : le_monad E A) (f : A -> le_monad E B) (g : B -> le_monad E C) :
  bind (bind m f) g = bind m (fun x => bind (f x) g).
Proof.
  unfold bind. cbn. f_equal.
  exact (le_step_bind_assoc (run_le_monad m) (fun x => run_le_monad (f x)) (fun x => run_le_monad (g x))).
Qed.

Lemma bind_throw {E A B} (e : E) (f : A -> le_monad E B) :
  bind (throw e) f = throw e.
Proof. cbv. reflexivity. Qed.

Lemma catch_empty {E A} (f : E -> le_monad E A) :
  catch empty f = empty.
Proof. cbv. reflexivity. Qed.

Lemma catch_pure {E A} (x : A) (f : E -> le_monad E A) :
  catch (pure x) f = pure x.
Proof. cbv. reflexivity. Qed.

Lemma catch_throw_l {E A} (e : E) (f : E -> le_monad E A) :
  catch (throw e) f = f e.
Proof. cbv. destruct (f e) as [m]. reflexivity. Qed.

Lemma le_step_catch_throw_r {E A} (m : le_step E A) :
  le_step_catch m LEThrow = m.
Proof.
  induction m as [e | | x m' IHm'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - cbn. rewrite -> IHm'. reflexivity.
Qed.

Lemma catch_throw_r {E A} (m : le_monad E A) :
  catch m throw = m.
Proof.
  unfold catch. destruct m as [m]. cbn. f_equal.
  exact (le_step_catch_throw_r m).
Qed.

Lemma le_step_catch_assoc {E A} (m : le_step E A) (f g : E -> le_step E A) :
  le_step_catch (le_step_catch m f) g =
  le_step_catch m (fun e => le_step_catch (f e) g).
Proof.
  induction m as [e | | x m' IHm'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - cbn. rewrite -> IHm'. reflexivity.
Qed.

Lemma catch_assoc {E A} (m : le_monad E A) (f g : E -> le_monad E A) :
  catch (catch m f) g = catch m (fun e => catch (f e) g).
Proof.
  unfold catch. cbn. f_equal.
  exact (le_step_catch_assoc (run_le_monad m) (fun e => run_le_monad (f e)) (fun e => run_le_monad (g e))).
Qed.

Lemma catch'_empty {E A} (f : E -> le_monad E A) :
  catch' empty f = empty.
Proof. cbv. reflexivity. Qed.

Lemma catch'_pure {E A} (x : A) (f : E -> le_monad E A) :
  catch' (pure x) f = pure x.
Proof. cbv. reflexivity. Qed.

Lemma catch'_cons {E A} (x : A) (m : le_monad E A) (f : E -> le_monad E A) :
  catch' (cons x m) f = cons x m.
Proof. cbv. reflexivity. Qed.

Lemma catch'_throw_l {E A} (e : E) (f : E -> le_monad E A) :
  catch' (throw e) f = f e.
Proof. cbv. destruct (f e) as [m]. reflexivity. Qed.

Lemma catch'_throw_r {E A} (m : le_monad E A) :
  catch' m throw = m.
Proof.
  cbv. destruct m as [m]. f_equal.
  destruct m as [e | | x m'].
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma catch'_assoc {E A} (m : le_monad E A) (f g : E -> le_monad E A) :
  catch' (catch' m f) g = catch' m (fun e => catch' (f e) g).
Proof.
  cbv. destruct m as [m]. f_equal.
  destruct m as [e | | x m'].
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.
