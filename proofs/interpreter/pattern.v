From Stdlib Require Import Ascii String Qcanon ZArith.
From shift_reset.lib Require option.
From shift_reset.lib Require Import float.
From shift_reset.core Require Import syntax ident record.
From shift_reset.interpreter Require Import pattern.
Import option.OptionNotations.

Local Open Scope option_scope.

Lemma fold_unfold_match_pattern_PAny :
  forall (v : val) (e : env), match_pattern PAny v e = Some e.
Proof. reflexivity. Qed.

Lemma fold_unfold_match_pattern_PVar :
  forall (x : ident) (v : val) (e : env), match_pattern (PVar x) v e = Some (EnvCons x v e).
Proof. reflexivity. Qed.

Lemma fold_unfold_match_pattern_PAlias :
  forall (p' : pattern)
         (x : ident)
         (v : val)
         (e : env),
    match_pattern (PAlias p' x) v e = EnvCons x v <$> match_pattern p' v e.
Proof. reflexivity. Qed.

Lemma fold_unfold_match_pattern_POr :
  forall (p1 p2 : pattern)
         (v : val)
         (e : env),
    match_pattern (POr p1 p2) v e =
    match match_pattern p1 v e with
    | None => match_pattern p2 v e
    | Some e => Some e
    end.
Proof. reflexivity. Qed.

Lemma fold_unfold_match_pattern_PTt_VTt :
  forall (e : env), match_pattern PTt VTt e = Some e.
Proof. reflexivity. Qed.

Lemma fold_unfold_match_pattern_PInt_VInt :
  forall (z1 z2 : Z)
         (e : env),
    match_pattern (PInt z1) (VInt z2) e = if (z1 =? z2)%Z then Some e else None.
Proof. reflexivity. Qed.

Lemma fold_unfold_match_pattern_PFloat_VFloat :
  forall (q1 q2 : Qc)
         (e : env),
    match_pattern (PFloat q1) (VFloat q2) e = if (q1 =? q2)%Qc then Some e else None.
Proof. reflexivity. Qed.

Lemma fold_unfold_match_pattern_PTrue_VTrue :
  forall (e : env), match_pattern PTrue VTrue e = Some e.
Proof. reflexivity. Qed.

Lemma fold_unfold_match_pattern_PFalse_VFalse :
  forall (e : env), match_pattern PFalse VFalse e = Some e.
Proof. reflexivity. Qed.

Lemma fold_unfold_match_pattern_PChar_VChar :
  forall (a1 a2 : ascii)
         (e : env),
    match_pattern (PChar a1) (VChar a2) e = if (a1 =? a2)%char then Some e else None.
Proof. reflexivity. Qed.

Lemma fold_unfold_match_pattern_PString_VString :
  forall (s1 s2 : string)
         (e : env),
    match_pattern (PString s1) (VString s2) e = if (s1 =? s2)%string then Some e else None.
Proof. reflexivity. Qed.

Lemma fold_unfold_match_pattern_PPair_VPair :
  forall (p1 p2 : pattern)
         (v1 v2 : val)
         (e : env),
    match_pattern (PPair p1 p2) (VPair v1 v2) e = match_pattern p1 v1 e >>= match_pattern p2 v2.
Proof. reflexivity. Qed.

Lemma fold_unfold_match_pattern_PTuple_VTuple :
  forall (ps : patterns)
         (vs : vals)
         (e : env),
    match_pattern (PTuple ps) (VTuple vs) e = match_patterns ps vs e.
Proof. reflexivity. Qed.

Lemma fold_unfold_match_pattern_PRecord_VRecord :
  forall (p' : record_pattern)
         (r : record)
         (e : env),
    match_pattern (PRecord p') (VRecord r) e = match_record_pattern p' r e.
Proof. reflexivity. Qed.

Lemma fold_unfold_match_pattern_PInl_VInl :
  forall (p' : pattern)
         (v' : val)
         (e : env),
    match_pattern (PInl p') (VInl v') e = match_pattern p' v' e.
Proof. reflexivity. Qed.

Lemma fold_unfold_match_pattern_PInr_VInr :
  forall (p' : pattern)
         (v' : val)
         (e : env),
    match_pattern (PInr p') (VInr v') e = match_pattern p' v' e.
Proof. reflexivity. Qed.

Lemma fold_unfold_match_pattern_PVariant_VVariant :
  forall (l1 : ident)
         (p' : pattern)
         (l2 : ident)
         (v' : val)
         (e : env),
    match_pattern (PVariant l1 p') (VVariant l2 v') e =
    if ident_eqb l1 l2 then match_pattern p' v' e else None.
Proof. reflexivity. Qed.

Lemma fold_unfold_match_pattern_PEnum_VEnum :
  forall (l1 l2 : ident)
         (e : env),
    match_pattern (PEnum l1) (VEnum l2) e = if ident_eqb l1 l2 then Some e else None.
Proof. reflexivity. Qed.

Lemma fold_unfold_match_pattern_PNil_VNil :
  forall (e : env), match_pattern PNil VNil e = Some e.
Proof. reflexivity. Qed.

Lemma fold_unfold_match_pattern_PCons_VCons :
  forall (p1 p2 : pattern)
         (v1 v2 : val)
         (e : env),
    match_pattern (PCons p1 p2) (VCons v1 v2) e = match_pattern p1 v1 e >>= match_pattern p2 v2.
Proof. reflexivity. Qed.

Lemma fold_unfold_match_patterns_PsNil_VsNil :
  forall (e : env), match_patterns PsNil VsNil e = Some e.
Proof. reflexivity. Qed.

Lemma fold_unfold_match_patterns_PsCons_VsCons :
  forall (p : pattern)
         (ps' : patterns)
         (v : val)
         (vs' : vals)
         (e : env),
    match_patterns (PsCons p ps') (VsCons v vs') e = match_pattern p v e >>= match_patterns ps' vs'.
Proof. reflexivity. Qed.

Lemma fold_unfold_match_record_pattern_PRecordNil_RecordNil :
  forall (e : env), match_record_pattern PRecordNil RecordNil e = Some e.
Proof. reflexivity. Qed.

Lemma fold_unfold_match_record_pattern_PRecordNil_RecordCons :
  forall (l : ident)
         (v : val)
         (r : record)
         (e : env),
    match_record_pattern PRecordNil (RecordCons l v r) e = None.
Proof. reflexivity. Qed.

Lemma fold_unfold_match_record_pattern_PRecordRest :
  forall (p' : pattern)
         (r : record)
         (e : env),
    match_record_pattern (PRecordRest p') r e = match_pattern p' (VRecord r) e.
Proof. reflexivity. Qed.

Lemma fold_unfold_match_record_pattern_PRecordCons :
  forall (l : ident)
         (p1 : pattern)
         (p2 : record_pattern)
         (r : record)
         (e : env),
    match_record_pattern (PRecordCons l p1 p2) r e =
    let* '(v, r') := record_pop l r in
    match_pattern p1 v e >>= match_record_pattern p2 r'.
Proof. reflexivity. Qed.

Lemma fold_unfold_match_record_pattern_PRecordConsPun :
  forall (l : ident)
         (p' : record_pattern)
         (r : record)
         (e : env),
    match_record_pattern (PRecordConsPun l p') r e =
    let* '(v, r') := record_pop l r in
    match_record_pattern p' r' (EnvCons l v e).
Proof. reflexivity. Qed.
