From kapra.monad Require Import le_monad.

Lemma map_cons {E A B} (f : A -> B) (x : A) (m : le_monad E A) :
  map f (cons x m) = cons (f x) (map f m).
Proof. cbn. reflexivity. Qed.

Lemma combine_cons {E A} (x : A) (m1 m2 : le_monad E A) :
  combine (cons x m1) m2 = cons x (combine m1 m2).
Proof. cbn. reflexivity. Qed.

Lemma apply_cons {E A B} (f : A -> B) (m1 : le_monad E (A -> B)) (m2 : le_monad E A) :
  apply (cons f m1) m2 = combine (map f m2) (apply m1 m2).
Proof.
  cbn. assert
    (lemma : forall n : le_monad E A,
        (fix go n :=
           match n with
           | LEThrow e => LEThrow e
           | LEEmpty => apply m1 m2
           | LECons x n' => LECons (f x) (go n')
           end) n =
        combine (map f n) (apply m1 m2)).
  { intros n.
    induction n as [e | | x n' IHn'].
    - cbn. reflexivity.
    - cbn. reflexivity.
    - cbn. rewrite -> IHn'. reflexivity. }
  exact (lemma m2).
Qed.

Lemma seq_left_cons {E A B} (x : A) (m1 : le_monad E A) (m2 : le_monad E B) :
  seq_left (cons x m1) m2 = combine (map_const x m2) (seq_left m1 m2).
Proof.
  cbn. assert
    (lemma : forall n : le_monad E B,
        (fix go n :=
           match n with
           | LEThrow e => LEThrow e
           | LEEmpty => seq_left m1 m2
           | LECons _ n' => LECons x (go n')
           end) n =
        combine (map_const x n) (seq_left m1 m2)).
  { intros n.
    induction n as [e | | y n' IHn'].
    - cbn. reflexivity.
    - cbn. reflexivity.
    - cbn. rewrite -> IHn'. reflexivity. }
  exact (lemma m2).
Qed.

Lemma seq_right_cons {E A B} (x : A) (m1 : le_monad E A) (m2 : le_monad E B) :
  seq_right (cons x m1) m2 = combine m2 (seq_right m1 m2).
Proof.
  cbn. assert
    (lemma : forall n : le_monad E B,
        (fix go n :=
           match n with
           | LEThrow e => LEThrow e
           | LEEmpty => seq_right m1 m2
           | LECons y n' => LECons y (go n')
           end) n =
        combine n (seq_right m1 m2)).
  { intros n.
    induction n as [e | | y n' IHn'].
    - cbn. reflexivity.
    - cbn. reflexivity.
    - cbn. rewrite -> IHn'. reflexivity. }
  exact (lemma m2).
Qed.

Lemma bind_cons {E A B} (x : A) (m : le_monad E A) (f : A -> le_monad E B) :
  bind (cons x m) f = combine (f x) (bind m f).
Proof.
  cbn. assert
    (lemma : forall n : le_monad E B,
        (fix go n :=
           match n with
           | LEThrow e => LEThrow e
           | LEEmpty => bind m f
           | LECons y n' => LECons y (go n')
           end) n =
        combine n (bind m f)).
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
Proof. cbv. reflexivity. Qed.

Lemma map_id {E A} (m : le_monad E A) :
  map (fun x => x) m = m.
Proof.
  induction m as [e | | x m' IHm'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - cbn. rewrite -> IHm'. reflexivity.
Qed.

Lemma map_comp {E A B C} (f : B -> C) (g : A -> B) (m : le_monad E A) :
  map (fun x => f (g x)) m = map f (map g m).
Proof.
  induction m as [e | | x m' IHm'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - cbn. rewrite -> IHm'. reflexivity.
Qed.

Lemma combine_empty_l {E A} (m : le_monad E A) :
  combine empty m = m.
Proof. cbv. reflexivity. Qed.

Lemma combine_empty_r {E A} (m : le_monad E A) :
  combine m empty = m.
Proof.
  induction m as [e | | x m' IHm'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - cbn. rewrite -> IHm'. reflexivity.
Qed.

Lemma combine_assoc {E A} (m1 m2 m3 : le_monad E A) :
  combine (combine m1 m2) m3 = combine m1 (combine m2 m3).
Proof.
  induction m1 as [e | | x m1' IHm1'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - cbn. rewrite -> IHm1'. reflexivity.
Qed.

Lemma map_combine_distr {E A B} (f : A -> B) (m1 m2 : le_monad E A) :
  map f (combine m1 m2) = combine (map f m1) (map f m2).
Proof.
  induction m1 as [e | | x m1' IHm1'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - cbn. rewrite -> IHm1'. reflexivity.
Qed.

Lemma apply_combine_distr {E A B} (m1 m2 : le_monad E (A -> B)) (m3 : le_monad E A) :
  apply (combine m1 m2) m3 = combine (apply m1 m3) (apply m2 m3).
Proof.
  induction m1 as [e | | f m1' IHm1'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - rewrite -> combine_cons.
    rewrite -> apply_cons.
    rewrite -> apply_cons.
    rewrite -> combine_assoc.
    rewrite -> IHm1'.
    reflexivity.
Qed.

Lemma bind_combine_distr {E A B} (m1 m2 : le_monad E A) (f : A -> le_monad E B) :
  bind (combine m1 m2) f = combine (bind m1 f) (bind m2 f).
Proof.
  induction m1 as [e | | x m1' IHm1'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - rewrite -> combine_cons.
    rewrite -> bind_cons.
    rewrite -> bind_cons.
    rewrite -> combine_assoc.
    rewrite -> IHm1'.
    reflexivity.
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
  unfold pure.
  rewrite -> apply_cons.
  rewrite -> apply_empty.
  rewrite -> combine_empty_r.
  reflexivity.
Qed.

Lemma apply_pure_r {E A B} (m : le_monad E (A -> B)) (x : A) :
  apply m (pure x) = map (fun f => f x) m.
Proof.
  induction m as [e | | f m' IHm'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - cbn. rewrite -> IHm'. reflexivity.
Qed.

Lemma map_apply {E A B C} (f : B -> C) (m1 : le_monad E (A -> B)) (m2 : le_monad E A) :
  map f (apply m1 m2) = apply (map (fun g x => f (g x)) m1) m2.
Proof.
  induction m1 as [e | | g m1' IHm1'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - rewrite -> apply_cons.
    rewrite -> map_cons.
    rewrite -> apply_cons.
    rewrite -> map_combine_distr.
    rewrite <- map_comp.
    rewrite <- IHm1'.
    reflexivity.
Qed.

Lemma apply_assoc {E A B C} (m1 : le_monad E (B -> C)) (m2 : le_monad E (A -> B)) (m3 : le_monad E A) :
  apply m1 (apply m2 m3) = apply (apply (map (fun f g x => f (g x)) m1) m2) m3.
Proof.
  induction m1 as [e | | f m1' IHm1'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - rewrite -> apply_cons.
    rewrite -> map_cons.
    rewrite -> apply_cons.
    rewrite -> apply_combine_distr.
    rewrite <- map_apply.
    rewrite <- IHm1'.
    reflexivity.
Qed.

Lemma bind_pure_l {E A B} (x : A) (f : A -> le_monad E B) :
  bind (pure x) f = f x.
Proof.
  unfold pure.
  rewrite -> bind_cons.
  rewrite -> bind_empty.
  rewrite -> combine_empty_r.
  reflexivity.
Qed.

Lemma bind_pure_r {E A} (m : le_monad E A) :
  bind m pure = m.
Proof.
  induction m as [e | | x m' IHm'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - cbn. rewrite -> IHm'. reflexivity.
Qed.

Lemma bind_map {E A B} (m1 : le_monad E (A -> B)) (m2 : le_monad E A) :
  bind m1 (fun f => map f m2) = apply m1 m2.
Proof.
  induction m1 as [e | | f m1' IHm1'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - rewrite -> bind_cons.
    rewrite -> apply_cons.
    rewrite -> IHm1'.
    reflexivity.
Qed.

Lemma bind_assoc {E A B C} (m : le_monad E A) (f : A -> le_monad E B) (g : B -> le_monad E C) :
  bind (bind m f) g = bind m (fun x => bind (f x) g).
Proof.
  induction m as [e | | x m' IHm'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - rewrite -> bind_cons.
    rewrite -> bind_cons.
    rewrite -> bind_combine_distr.
    rewrite -> IHm'.
    reflexivity.
Qed.

Lemma bind_throw {E A B} (e : E) (f : A -> le_monad E B) :
  bind (throw e) f = throw e.
Proof. cbv. reflexivity. Qed.

Lemma catch_empty {E E' A} (f : E -> le_monad E' A) :
  catch empty f = empty.
Proof. cbv. reflexivity. Qed.

Lemma catch_pure {E E' A} (x : A) (f : E -> le_monad E' A) :
  catch (pure x) f = pure x.
Proof. cbv. reflexivity. Qed.

Lemma catch_throw_l {E E' A} (e : E) (f : E -> le_monad E' A) :
  catch (throw e) f = f e.
Proof. cbv. reflexivity. Qed.

Lemma catch_throw_r {E A} (m : le_monad E A) :
  catch m throw = m.
Proof.
  induction m as [e | | x m' IHm'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - cbn. rewrite -> IHm'. reflexivity.
Qed.

Lemma catch_assoc {E E' E'' A} (m : le_monad E A) (f : E -> le_monad E' A) (g : E' -> le_monad E'' A) :
  catch (catch m f) g = catch m (fun e => catch (f e) g).
Proof.
  induction m as [e | | x m' IHm'].
  - cbn. reflexivity.
  - cbn. reflexivity.
  - cbn. rewrite -> IHm'. reflexivity.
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
Proof. cbv. reflexivity. Qed.

Lemma catch'_throw_r {E A} (m : le_monad E A) :
  catch' m throw = m.
Proof.
  cbv. destruct m as [e | | x m'].
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma catch'_assoc {E A} (m : le_monad E A) (f g : E -> le_monad E A) :
  catch' (catch' m f) g = catch' m (fun e => catch' (f e) g).
Proof.
  cbv. destruct m as [e | | x m'].
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.
