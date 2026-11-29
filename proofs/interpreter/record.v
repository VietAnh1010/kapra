From Stdlib Require Import String.
From shift_reset.core Require Import syntax ident record.
From shift_reset.monad Require Import except.
From shift_reset.interpreter Require Import error record.
Import ExceptNotations.

Local Open Scope except_scope.

Lemma fold_unfold_add_field_RecordNil :
  forall (l : ident) (v : val), add_field l v RecordNil = pure (record_singleton l v).
Proof. reflexivity. Qed.

Lemma fold_unfold_add_field_RecordCons :
  forall (l : ident)
         (v : val)
         (l' : ident)
         (v' : val)
         (r' : record),
    add_field l v (RecordCons l' v' r') =
    match ident_compare l l' with
    | Lt => pure (RecordCons l v (RecordCons l' v' r'))
    | Eq => throw (Invalid_argument "duplicate label" (VString (ident_car l)))
    | Gt => RecordCons l' v' <$> add_field l v r'
    end.
Proof. reflexivity. Qed.

Lemma fold_unfold_extend_record_RecordNil :
  forall (r2 : record), extend_record RecordNil r2 = pure r2.
Proof. reflexivity. Qed.

Lemma fold_unfold_extend_record_RecordCons_RecordNil :
  forall (l1 : ident)
         (v1 : val)
         (r1' : record),
    extend_record (RecordCons l1 v1 r1') RecordNil = pure (RecordCons l1 v1 r1').
Proof. reflexivity. Qed.

Lemma fold_unfold_extend_record_RecordCons_RecordCons :
  forall (l1 : ident)
         (v1 : val)
         (r1' : record)
         (l2 : ident)
         (v2 : val)
         (r2' : record),
    extend_record (RecordCons l1 v1 r1') (RecordCons l2 v2 r2') =
    match ident_compare l1 l2 with
    | Lt => RecordCons l1 v1 <$> extend_record r1' (RecordCons l2 v2 r2')
    | Eq => throw (Invalid_argument "duplicate label" (VString (ident_car l2)))
    | Gt => RecordCons l2 v2 <$> extend_record (RecordCons l1 v1 r1') r2'
    end.
Proof. reflexivity. Qed.

Lemma fold_unfold_update_record_RecordNil_RecordNil :
  update_record RecordNil RecordNil = pure RecordNil.
Proof. reflexivity. Qed.

Lemma fold_unfold_update_record_RecordCons_RecordNil :
  forall (l1 : ident)
         (v1 : val)
         (r1' : record),
    update_record (RecordCons l1 v1 r1') RecordNil = pure (RecordCons l1 v1 r1').
Proof. reflexivity. Qed.

Lemma fold_unfold_update_record_RecordNil_RecordCons :
  forall (l : ident)
         (v : val)
         (r : record),
    update_record RecordNil (RecordCons l v r) = throw (Name_error (ident_car l)).
Proof. reflexivity. Qed.

Lemma fold_unfold_update_record_RecordCons_RecordCons :
  forall (l1 : ident)
         (v1 : val)
         (r1' : record)
         (l2 : ident)
         (v2 : val)
         (r2' : record),
    update_record (RecordCons l1 v1 r1') (RecordCons l2 v2 r2') =
    match ident_compare l1 l2 with
    | Lt => RecordCons l1 v1 <$> update_record r1' (RecordCons l2 v2 r2')
    | Eq => RecordCons l2 v2 <$> update_record r1' r2'
    | Gt => throw (Name_error (ident_car l2))
    end.
Proof. reflexivity. Qed.
