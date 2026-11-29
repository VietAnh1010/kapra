From Stdlib Require Import Ascii Bool String Qcanon ZArith.
From shift_reset.core Require Import syntax env ident loc record vals.
From shift_reset.monad Require Import es_monad.
From shift_reset.interpreter Require op prim.
From shift_reset.interpreter Require Import error iheap imonad interpreter pattern record unwrap.
Import ESMonadNotations.

Local Open Scope Z_scope.
Local Open Scope es_monad_scope.
Local Open Scope lazy_bool_scope.

Lemma fold_unfold_interpret_exprs_EsNil :
  forall (interpret : expr_interpreter)
         (rho : env),
    interpret_exprs interpret EsNil rho = pure VsNil.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_exprs_EsCons :
  forall (interpret : expr_interpreter)
         (e : expr)
         (es' : exprs)
         (rho : env),
    interpret_exprs interpret (EsCons e es') rho =
    let* v := interpret e rho in
    VsCons v <$> interpret_exprs interpret es' rho.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EVar :
  forall (interpret : comp_interpreter_with_barrier)
         (x : ident)
         (rho : env),
    interpret_expr interpret (EVar x) rho =
    match env_find x rho with
    | None => throw (Name_error (ident_car x))
    | Some v => pure v
    end.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_ETt :
  forall (interpret : comp_interpreter_with_barrier)
         (rho : env),
    interpret_expr interpret ETt rho = pure VTt.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EInt :
  forall (interpret : comp_interpreter_with_barrier)
         (z : Z)
         (rho : env),
    interpret_expr interpret (EInt z) rho = pure (VInt z).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EFloat :
  forall (interpret : comp_interpreter_with_barrier)
         (q : Qc)
         (rho : env),
    interpret_expr interpret (EFloat q) rho = pure (VFloat q).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_ETrue :
  forall (interpret : comp_interpreter_with_barrier)
         (rho : env),
    interpret_expr interpret ETrue rho = pure VTrue.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EFalse :
  forall (interpret : comp_interpreter_with_barrier)
         (rho : env),
    interpret_expr interpret EFalse rho = pure VFalse.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EChar :
  forall (interpret : comp_interpreter_with_barrier)
         (a : ascii)
         (rho : env),
    interpret_expr interpret (EChar a) rho = pure (VChar a).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EString :
  forall (interpret : comp_interpreter_with_barrier)
         (s : string)
         (rho : env),
    interpret_expr interpret (EString s) rho = pure (VString s).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EAnd :
  forall (interpret : comp_interpreter_with_barrier)
         (e1 e2 : expr)
         (rho : env),
    interpret_expr interpret (EAnd e1 e2) rho =
    let* v := interpret_expr interpret e1 rho in
    let* b := iv_monad_to_ivh_monad (unwrap_bool v) in
    if b then interpret_expr interpret e2 rho else pure VFalse.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EOr :
  forall (interpret : comp_interpreter_with_barrier)
         (e1 e2 : expr)
         (rho : env),
    interpret_expr interpret (EOr e1 e2) rho =
    let* v := interpret_expr interpret e1 rho in
    let* b := iv_monad_to_ivh_monad (unwrap_bool v) in
    if b then pure VTrue else interpret_expr interpret e2 rho.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EFun :
  forall (interpret : comp_interpreter_with_barrier)
         (p : pattern)
         (c : comp)
         (rho : env),
    interpret_expr interpret (EFun p c) rho = pure (VFun p c rho).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EFix :
  forall (interpret : comp_interpreter_with_barrier)
         (f : ident)
         (p : pattern)
         (c : comp)
         (rho : env),
    interpret_expr interpret (EFix f p c) rho = pure (VFix f p c rho).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EFixMut :
  forall (interpret : comp_interpreter_with_barrier)
         (ds : fix_mut_defs)
         (f : ident)
         (rho : env),
    interpret_expr interpret (EFixMut ds f) rho = pure (VFixMut ds f rho).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EPair :
  forall (interpret : comp_interpreter_with_barrier)
         (e1 e2 : expr)
         (rho : env),
    interpret_expr interpret (EPair e1 e2) rho =
    let* v := interpret_expr interpret e1 rho in
    VPair v <$> interpret_expr interpret e2 rho.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_ETuple :
  forall (interpret : comp_interpreter_with_barrier)
         (es : exprs)
         (rho : env),
    interpret_expr interpret (ETuple es) rho =
    VTuple <$> interpret_exprs (interpret_expr interpret) es rho.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_ERecord :
  forall (interpret : comp_interpreter_with_barrier)
         (e' : record_expr)
         (rho : env),
    interpret_expr interpret (ERecord e') rho =
    VRecord <$> interpret_record_expr (interpret_expr interpret) e' rho.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EFst :
  forall (interpret : comp_interpreter_with_barrier)
         (e' : expr)
         (rho : env),
    interpret_expr interpret (EFst e') rho =
    let* v := interpret_expr interpret e' rho in
    fst <$> iv_monad_to_ivh_monad (unwrap_prod v).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_ESnd :
  forall (interpret : comp_interpreter_with_barrier)
         (e' : expr)
         (rho : env),
    interpret_expr interpret (ESnd e') rho =
    let* v := interpret_expr interpret e' rho in
    snd <$> iv_monad_to_ivh_monad (unwrap_prod v).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EProjTuple :
  forall (interpret : comp_interpreter_with_barrier)
         (e' : expr)
         (n : nat)
         (rho : env),
    interpret_expr interpret (EProjTuple e' n) rho =
    let* v := interpret_expr interpret e' rho in
    let* '(Tuple vs) := iv_monad_to_ivh_monad (unwrap_tuple v) in
    match vals_get n vs with
    | None => throw (Invalid_argument "index out of bounds" (VInt (Z.of_nat n)))
    | Some v' => pure v'
    end.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EProjRecord :
  forall (interpret : comp_interpreter_with_barrier)
         (e' : expr)
         (l : ident)
         (rho : env),
    interpret_expr interpret (EProjRecord e' l) rho =
    let* v := interpret_expr interpret e' rho in
    let* r := iv_monad_to_ivh_monad (unwrap_record v) in
    match record_find l r with
    | None => throw (Name_error (ident_car l))
    | Some v' => pure v'
    end.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EUpdateRecord :
  forall (interpret : comp_interpreter_with_barrier)
         (e1 : expr)
         (e2 : record_expr)
         (rho : env),
    interpret_expr interpret (EUpdateRecord e1 e2) rho =
    let* v := interpret_expr interpret e1 rho in
    let* r2 := interpret_record_expr (interpret_expr interpret) e2 rho in
    let* r1 := iv_monad_to_ivh_monad (unwrap_record v) in
    VRecord <$> iv_monad_to_ivh_monad (update_record r1 r2).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EInl :
  forall (interpret : comp_interpreter_with_barrier)
         (e' : expr)
         (rho : env),
    interpret_expr interpret (EInl e') rho = VInl <$> interpret_expr interpret e' rho.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EInr :
  forall (interpret : comp_interpreter_with_barrier)
         (e' : expr)
         (rho : env),
    interpret_expr interpret (EInr e') rho = VInr <$> interpret_expr interpret e' rho.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EVariant :
  forall (interpret : comp_interpreter_with_barrier)
         (l : ident)
         (e' : expr)
         (rho : env),
    interpret_expr interpret (EVariant l e') rho = VVariant l <$> interpret_expr interpret e' rho.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EEnum :
  forall (interpret : comp_interpreter_with_barrier)
         (l : ident)
         (rho : env),
    interpret_expr interpret (EEnum l) rho = pure (VEnum l).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_ENil :
  forall (interpret : comp_interpreter_with_barrier)
         (rho : env),
    interpret_expr interpret ENil rho = pure VNil.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_ECons :
  forall (interpret : comp_interpreter_with_barrier)
         (e1 e2 : expr)
         (rho : env),
    interpret_expr interpret (ECons e1 e2) rho =
    let* v := interpret_expr interpret e1 rho in
    VCons v <$> interpret_expr interpret e2 rho.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_ERef :
  forall (interpret : comp_interpreter_with_barrier)
         (e' : expr)
         (rho : env),
    interpret_expr interpret (ERef e') rho =
    let* v := interpret_expr interpret e' rho in
    VRef <$> state (iheap_alloc v).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EArray :
  forall (interpret : comp_interpreter_with_barrier)
         (es : exprs)
         (rho : env),
    interpret_expr interpret (EArray es) rho =
    let* vs := interpret_exprs (interpret_expr interpret) es rho in
    let+ l := state (iheap_alloc_vals vs) in
    VArray l (Z.of_nat (vals_length vs)).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EGet :
  forall (interpret : comp_interpreter_with_barrier)
         (e' : expr)
         (rho : env),
    interpret_expr interpret (EGet e') rho =
    let* v := interpret_expr interpret e' rho in
    let* l := iv_monad_to_ivh_monad (unwrap_ref v) in
    let* h := get in
    match iheap_read l h with
    | None => throw (Memory_error v)
    | Some v' => pure v'
    end.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_ESet :
  forall (interpret : comp_interpreter_with_barrier)
         (e1 e2 : expr)
         (rho : env),
    interpret_expr interpret (ESet e1 e2) rho =
    let* v1 := interpret_expr interpret e1 rho in
    let* v2 := interpret_expr interpret e2 rho in
    let* l := iv_monad_to_ivh_monad (unwrap_ref v1) in
    let* h := get in
    match iheap_write l v2 h with
    | None => throw (Memory_error v1)
    | Some h => VTt <$ put h
    end.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EGetAt :
  forall (interpret : comp_interpreter_with_barrier)
         (e1 e2 : expr)
         (rho : env),
    interpret_expr interpret (EGetAt e1 e2) rho =
    let* v := interpret_expr interpret e1 rho in
    interpret_expr interpret e2 rho >>= interpret_get_at v.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_ESetAt :
  forall (interpret : comp_interpreter_with_barrier)
         (e1 e2 e3 : expr)
         (rho : env),
    interpret_expr interpret (ESetAt e1 e2 e3) rho =
    let* v1 := interpret_expr interpret e1 rho in
    let* v2 := interpret_expr interpret e2 rho in
    let* v3 := interpret_expr interpret e3 rho in
    let* '(Array l z) := iv_monad_to_ivh_monad (unwrap_array v1) in
    let* i := iv_monad_to_ivh_monad (unwrap_int v2) in
    if (i <? 0) ||| (z <=? i) then
      throw (Invalid_argument "index out of bounds" v2)
    else
      let* h := get in
      match iheap_write (loc_add l i) v3 h with
      | None => throw (Memory_error v1)
      | Some h => VTt <$ put h
      end.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EUnOp :
  forall (interpret : comp_interpreter_with_barrier)
         (op : un_op)
         (e' : expr)
         (rho : env),
    interpret_expr interpret (EUnOp op e') rho =
    let* v := interpret_expr interpret e' rho in
    iv_monad_to_ivh_monad (op.dispatch_un_op op v).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EBinOp :
  forall (interpret : comp_interpreter_with_barrier)
         (op : bin_op)
         (e1 e2 : expr)
         (rho : env),
    interpret_expr interpret (EBinOp op e1 e2) rho =
    let* v1 := interpret_expr interpret e1 rho in
    let* v2 := interpret_expr interpret e2 rho in
    iv_monad_to_ivh_monad (op.dispatch_bin_op op v1 v2).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EPrim :
  forall (interpret : comp_interpreter_with_barrier)
         (l : ident)
         (rho : env),
    interpret_expr interpret (EPrim l) rho = pure (VPrim l).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_expr_EBy :
  forall (interpret : comp_interpreter_with_barrier)
         (c : comp)
         (rho : env),
    interpret_expr interpret (EBy c) rho = interpret c rho.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_match_cases_CasesNil :
  forall (interpret : comp_interpreter)
         (rho : env)
         (k : kont)
         (v : val),
    interpret_match_cases interpret CasesNil rho k v = throw (IRRaise (Match_failure v)).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_match_cases_CasesCons :
  forall (interpret : comp_interpreter)
         (p : pattern)
         (c : comp)
         (cs' : match_cases)
         (rho : env)
         (k : kont)
         (v : val),
    interpret_match_cases interpret (CasesCons p c cs') rho k v =
    match match_pattern p v rho with
    | None => interpret_match_cases interpret cs' rho k v
    | Some rho => interpret c rho k
    end.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_try_cases_CasesNil :
  forall (interpret : comp_interpreter)
         (rho : env)
         (k : kont)
         (v : val),
    interpret_try_cases interpret CasesNil rho k v = throw (IRRaise v).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_try_cases_CasesCons :
  forall (interpret : comp_interpreter)
         (p : pattern)
         (c : comp)
         (cs' : try_cases)
         (rho : env)
         (k : kont)
         (v : val),
    interpret_try_cases interpret (CasesCons p c cs') rho k v =
    match match_pattern p v rho with
    | None => interpret_try_cases interpret cs' rho k v
    | Some rho => interpret c rho k
    end.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_effect_cases_EffectCasesNil :
  forall (interpret : comp_interpreter)
         (rho : env)
         (k : kont)
         (v1 v2 : val)
         (mk : metakont),
    interpret_effect_cases interpret EffectCasesNil rho k v1 v2 mk = throw (IRPerform mk v1).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_effect_cases_EffectCasesCons :
  forall (interpret : comp_interpreter)
         (p : pattern)
         (b : binder)
         (c : comp)
         (cs' : effect_cases)
         (rho : env)
         (k : kont)
         (v1 v2 : val)
         (mk : metakont),
    interpret_effect_cases interpret (EffectCasesCons p b c cs') rho k v1 v2 mk =
    match match_pattern p v1 rho with
    | None => interpret_effect_cases interpret cs' rho k v1 v2 mk
    | Some rho => interpret c (with_binder b v2 rho) k
    end.
Proof. reflexivity. Qed.

Lemma fold_unfold_unwind_reset_IRShift :
  forall (k : kont)
         (mk : metakont)
         (f : val -> irh_monad val),
    unwind_reset k (IRShift mk f) = catch (f (VMKReset mk)) (unwind_reset k).
Proof. reflexivity. Qed.

Lemma fold_unfold_unwind_reset_IRControl :
  forall (k : kont)
         (mk : metakont)
         (f : val -> irh_monad val),
    unwind_reset k (IRControl mk f) = throw (IRControl (MKReset mk k) f).
Proof. reflexivity. Qed.

Lemma fold_unfold_unwind_reset_IRRaise :
  forall (k : kont) (v : val), unwind_reset k (IRRaise v) = throw (IRRaise v).
Proof. reflexivity. Qed.

Lemma fold_unfold_unwind_reset_IRPerform :
  forall (k : kont)
         (mk : metakont)
         (v : val),
    unwind_reset k (IRPerform mk v) = throw (IRPerform (MKReset mk k) v).
Proof. reflexivity. Qed.

Lemma fold_unfold_unwind_prompt_IRShift :
  forall (k : kont)
         (mk : metakont)
         (f : val -> irh_monad val),
    unwind_prompt k (IRShift mk f) = throw (IRShift (MKPrompt mk k) f).
Proof. reflexivity. Qed.

Lemma fold_unfold_unwind_prompt_IRControl :
  forall (k : kont)
         (mk : metakont)
         (f : val -> irh_monad val),
    unwind_prompt k (IRControl mk f) = catch (f (VMKPure mk)) (unwind_prompt k).
Proof. reflexivity. Qed.

Lemma fold_unfold_unwind_prompt_IRRaise :
  forall (k : kont) (v : val), unwind_prompt k (IRRaise v) = throw (IRRaise v).
Proof. reflexivity. Qed.

Lemma fold_unfold_unwind_prompt_IRPerform :
  forall (k : kont)
         (mk : metakont)
         (v : val),
    unwind_prompt k (IRPerform mk v) = throw (IRPerform (MKPrompt mk k) v).
Proof. reflexivity. Qed.

Lemma fold_unfold_invoke_kont_append_KNil :
  forall (interpret : comp_interpreter)
         (k2 : kont)
         (v : val),
    invoke_kont_append interpret KNil k2 v = pure v.
Proof. reflexivity. Qed.

Lemma fold_unfold_invoke_kont_append_KConsSeq :
  forall (interpret : comp_interpreter)
         (c : comp)
         (rho : env)
         (k1' k2 : kont)
         (v : val),
    invoke_kont_append interpret (KConsSeq c rho k1') k2 v =
    interpret c rho (KAppend k1' k2) >>= invoke_kont_append interpret k1' k2.
Proof. reflexivity. Qed.

Lemma fold_unfold_invoke_kont_append_KConsLet :
  forall (interpret : comp_interpreter)
         (p : pattern)
         (c : comp)
         (rho : env)
         (k1' k2 : kont)
         (v : val),
    invoke_kont_append interpret (KConsLet p c rho k1') k2 v =
    let* rho := iv_monad_to_irh_monad (match_irrefutable_pattern p v rho) in
    interpret c rho (KAppend k1' k2) >>= invoke_kont_append interpret k1' k2.
Proof. reflexivity. Qed.

Lemma fold_unfold_invoke_kont_append_KAppend :
  forall (interpret : comp_interpreter)
         (k11 k12 k2 : kont)
         (v : val),
    invoke_kont_append interpret (KAppend k11 k12) k2 v =
    invoke_kont_append interpret k11 (KAppend k12 k2) v >>= invoke_kont_append interpret k12 k2.
Proof. reflexivity. Qed.

Lemma fold_unfold_invoke_kont_KNil :
  forall (interpret : comp_interpreter) (v : val), invoke_kont interpret KNil v = pure v.
Proof. reflexivity. Qed.

Lemma fold_unfold_invoke_kont_KConsSeq :
  forall (interpret : comp_interpreter)
         (c : comp)
         (rho : env)
         (k' : kont)
         (v : val),
    invoke_kont interpret (KConsSeq c rho k') v = interpret c rho k' >>= invoke_kont interpret k'.
Proof. reflexivity. Qed.

Lemma fold_unfold_invoke_kont_KConsLet :
  forall (interpret : comp_interpreter)
         (p : pattern)
         (c : comp)
         (rho : env)
         (k' : kont)
         (v : val),
    invoke_kont interpret (KConsLet p c rho k') v =
    let* rho := iv_monad_to_irh_monad (match_irrefutable_pattern p v rho) in
    interpret c rho k' >>= invoke_kont interpret k'.
Proof. reflexivity. Qed.

Lemma fold_unfold_invoke_kont_KAppend :
  forall (interpret : comp_interpreter)
         (k1 k2 : kont)
         (v : val),
    invoke_kont interpret (KAppend k1 k2) v =
    invoke_kont_append interpret k1 k2 v >>= invoke_kont interpret k2.
Proof. reflexivity. Qed.

Lemma fold_unfold_invoke_metakont_MKPure :
  forall (interpret : comp_interpreter)
         (k : kont)
         (v : val),
    invoke_metakont interpret (MKPure k) v = invoke_kont interpret k v.
Proof. reflexivity. Qed.

Lemma fold_unfold_invoke_metakont_MKReset :
  forall (interpret : comp_interpreter)
         (mk' : metakont)
         (k : kont)
         (v : val),
    invoke_metakont interpret (MKReset mk' k) v =
    catch (invoke_metakont interpret mk' v) (unwind_reset k) >>= invoke_kont interpret k.
Proof. reflexivity. Qed.

Lemma fold_unfold_invoke_metakont_MKPrompt :
  forall (interpret : comp_interpreter)
         (mk' : metakont)
         (k : kont)
         (v : val),
    invoke_metakont interpret (MKPrompt mk' k) v =
    catch (invoke_metakont interpret mk' v) (unwind_prompt k) >>= invoke_kont interpret k.
Proof. reflexivity. Qed.

Lemma fold_unfold_invoke_metakont_MKTry :
  forall (interpret : comp_interpreter)
         (mk' : metakont)
         (cs : try_cases)
         (rho : env)
         (k : kont)
         (v : val),
    invoke_metakont interpret (MKTry mk' cs rho k) v =
    catch (invoke_metakont interpret mk' v) (unwind_try interpret cs rho k) >>= invoke_kont interpret k.
Proof. reflexivity. Qed.

Lemma fold_unfold_invoke_metakont_MKHandle :
  forall (interpret : comp_interpreter)
         (mk' : metakont)
         (cs : handle_cases)
         (rho : env)
         (k : kont)
         (v : val),
    invoke_metakont interpret (MKHandle mk' cs rho k) v =
    let* m := try (invoke_metakont interpret mk' v) in
    unwind_handle interpret cs rho k m >>= invoke_kont interpret k.
Proof. reflexivity. Qed.

Lemma fold_unfold_invoke_metakont_MKShallowHandle :
  forall (interpret : comp_interpreter)
         (mk' : metakont)
         (cs : handle_cases)
         (rho : env)
         (k : kont)
         (v : val),
    invoke_metakont interpret (MKShallowHandle mk' cs rho k) v =
    let* m := try (invoke_metakont interpret mk' v) in
    unwind_shallow_handle interpret cs rho k m >>= invoke_kont interpret k.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_comp'_aux_CReturn :
  forall (interpret : comp_interpreter)
         (dispatch : prim_dispatcher)
         (e : expr)
         (rho : env)
         (k : kont),
    interpret_comp'_aux interpret dispatch (CReturn e) rho k =
    interpret_expr' (interpret_comp'_aux interpret dispatch) e rho.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_comp'_aux_CApp :
  forall (interpret : comp_interpreter)
         (dispatch : prim_dispatcher)
         (e1 e2 : expr)
         (rho : env)
         (k : kont),
    interpret_comp'_aux interpret dispatch (CApp e1 e2) rho k =
    let* v := interpret_expr' (interpret_comp'_aux interpret dispatch) e1 rho in
    interpret_expr' (interpret_comp'_aux interpret dispatch) e2 rho >>= apply_val interpret dispatch k v.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_comp'_aux_CSeq :
  forall (interpret : comp_interpreter)
         (dispatch : prim_dispatcher)
         (c1 c2 : comp)
         (rho : env)
         (k : kont),
    interpret_comp'_aux interpret dispatch (CSeq c1 c2) rho k =
    let* _ := interpret_comp'_aux interpret dispatch c1 rho (KConsSeq c2 rho k) in
    interpret_comp'_aux interpret dispatch c2 rho k.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_comp'_aux_CLet :
  forall (interpret : comp_interpreter)
         (dispatch : prim_dispatcher)
         (p : pattern)
         (c1 c2 : comp)
         (rho : env)
         (k : kont),
    interpret_comp'_aux interpret dispatch (CLet p c1 c2) rho k =
    let* v := interpret_comp'_aux interpret dispatch c1 rho (KConsLet p c2 rho k) in
    let* rho := iv_monad_to_irh_monad (match_irrefutable_pattern p v rho) in
    interpret_comp'_aux interpret dispatch c2 rho k.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_comp'_aux_CMatch :
  forall (interpret : comp_interpreter)
         (dispatch : prim_dispatcher)
         (e : expr)
         (cs : match_cases)
         (rho : env)
         (k : kont),
    interpret_comp'_aux interpret dispatch (CMatch e cs) rho k =
    interpret_expr' (interpret_comp'_aux interpret dispatch) e rho >>= interpret_match_cases (interpret_comp'_aux interpret dispatch) cs rho k.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_comp'_aux_CIf :
  forall (interpret : comp_interpreter)
         (dispatch : prim_dispatcher)
         (e : expr)
         (c1 c2 : comp)
         (rho : env)
         (k : kont),
    interpret_comp'_aux interpret dispatch (CIf e c1 c2) rho k =
    let* v := interpret_expr' (interpret_comp'_aux interpret dispatch) e rho in
    let* b := iv_monad_to_irh_monad (unwrap_bool v) in
    if b then interpret_comp'_aux interpret dispatch c1 rho k else interpret_comp'_aux interpret dispatch c2 rho k.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_comp'_aux_CWhile :
  forall (interpret : comp_interpreter)
         (dispatch : prim_dispatcher)
         (e : expr)
         (c' : comp)
         (rho : env)
         (k : kont),
    interpret_comp'_aux interpret dispatch (CWhile e c') rho k =
    let* v := interpret_expr' (interpret_comp'_aux interpret dispatch) e rho in
    let* b := iv_monad_to_irh_monad (unwrap_bool v) in
    if b then
      let* _ := interpret_comp'_aux interpret dispatch c' rho (KConsSeq (CWhile e c') rho k) in
      interpret (CWhile e c') rho k
    else pure VTt.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_comp'_aux_CFor :
  forall (interpret : comp_interpreter)
         (dispatch : prim_dispatcher)
         (b : binder)
         (e1 : expr)
         (d : direction_flag)
         (e2 : expr)
         (c' : comp)
         (rho : env)
         (k : kont),
    interpret_comp'_aux interpret dispatch (CFor b e1 d e2 c') rho k =
    let* v := interpret_expr' (interpret_comp'_aux interpret dispatch) e1 rho in
    interpret_expr' (interpret_comp'_aux interpret dispatch) e2 rho >>= interpret_for (interpret_comp'_aux interpret dispatch) b d c' rho k v.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_comp'_aux_CLetFun :
  forall (interpret : comp_interpreter)
         (dispatch : prim_dispatcher)
         (f : ident)
         (p : pattern)
         (c1 c2 : comp)
         (rho : env)
         (k : kont),
    interpret_comp'_aux interpret dispatch (CLetFun f p c1 c2) rho k =
    interpret_comp'_aux interpret dispatch c2 (EnvCons f (VFun p c1 rho) rho) k.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_comp'_aux_CLetFix :
  forall (interpret : comp_interpreter)
         (dispatch : prim_dispatcher)
         (f : ident)
         (p : pattern)
         (c1 c2 : comp)
         (rho : env)
         (k : kont),
    interpret_comp'_aux interpret dispatch (CLetFix f p c1 c2) rho k =
    interpret_comp'_aux interpret dispatch c2 (EnvCons f (VFix f p c1 rho) rho) k.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_comp'_aux_CLetFixMut :
  forall (interpret : comp_interpreter)
         (dispatch : prim_dispatcher)
         (ds : fix_mut_defs)
         (c' : comp)
         (rho : env)
         (k : kont),
    interpret_comp'_aux interpret dispatch (CLetFixMut ds c') rho k =
    interpret_comp'_aux interpret dispatch c' (with_fix_mut_defs ds rho) k.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_comp'_aux_CShift :
  forall (interpret : comp_interpreter)
         (dispatch : prim_dispatcher)
         (b : binder)
         (c' : comp)
         (rho : env)
         (k : kont),
    interpret_comp'_aux interpret dispatch (CShift b c') rho k =
    throw (IRShift (MKPure k) (fun v => interpret_comp'_aux interpret dispatch c' (with_binder b v rho) KNil)).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_comp'_aux_CControl :
  forall (interpret : comp_interpreter)
         (dispatch : prim_dispatcher)
         (b : binder)
         (c' : comp)
         (rho : env)
         (k : kont),
    interpret_comp'_aux interpret dispatch (CControl b c') rho k =
    throw (IRControl (MKPure k) (fun v => interpret_comp'_aux interpret dispatch c' (with_binder b v rho) KNil)).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_comp'_aux_CReset :
  forall (interpret : comp_interpreter)
         (dispatch : prim_dispatcher)
         (c' : comp)
         (rho : env)
         (k : kont),
    interpret_comp'_aux interpret dispatch (CReset c') rho k =
    catch (interpret_comp'_aux interpret dispatch c' rho KNil) (unwind_reset k).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_comp'_aux_CPrompt :
  forall (interpret : comp_interpreter)
         (dispatch : prim_dispatcher)
         (c' : comp)
         (rho : env)
         (k : kont),
    interpret_comp'_aux interpret dispatch (CPrompt c') rho k =
    catch (interpret_comp'_aux interpret dispatch c' rho KNil) (unwind_prompt k).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_comp'_aux_CRaise :
  forall (interpret : comp_interpreter)
         (dispatch : prim_dispatcher)
         (e : expr)
         (rho : env)
         (k : kont),
    interpret_comp'_aux interpret dispatch (CRaise e) rho k =
    let* v := interpret_expr' (interpret_comp'_aux interpret dispatch) e rho in
    throw (IRRaise v).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_comp'_aux_CPerform :
  forall (interpret : comp_interpreter)
         (dispatch : prim_dispatcher)
         (e : expr)
         (rho : env)
         (k : kont),
    interpret_comp'_aux interpret dispatch (CPerform e) rho k =
    let* v := interpret_expr' (interpret_comp'_aux interpret dispatch) e rho in
    throw (IRPerform (MKPure k) v).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_comp'_aux_CTry :
  forall (interpret : comp_interpreter)
         (dispatch : prim_dispatcher)
         (c' : comp)
         (cs : try_cases)
         (rho : env)
         (k : kont),
    interpret_comp'_aux interpret dispatch (CTry c' cs) rho k =
    catch (interpret_comp'_aux interpret dispatch c' rho KNil) (unwind_try (interpret_comp'_aux interpret dispatch) cs rho k).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_comp'_aux_CHandle :
  forall (interpret : comp_interpreter)
         (dispatch : prim_dispatcher)
         (c' : comp)
         (cs : handle_cases)
         (rho : env)
         (k : kont),
    interpret_comp'_aux interpret dispatch (CHandle c' cs) rho k =
    try (interpret_comp'_aux interpret dispatch c' rho KNil) >>= unwind_handle (interpret_comp'_aux interpret dispatch) cs rho k.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_comp'_aux_CShallowHandle :
  forall (interpret : comp_interpreter)
         (dispatch : prim_dispatcher)
         (c' : comp)
         (cs : handle_cases)
         (rho : env)
         (k : kont),
    interpret_comp'_aux interpret dispatch (CShallowHandle c' cs) rho k =
    try (interpret_comp'_aux interpret dispatch c' rho KNil) >>= unwind_shallow_handle (interpret_comp'_aux interpret dispatch) cs rho k.
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_comp'_O :
  forall (c : comp) (rho : env) (k : kont), interpret_comp' O c rho k = throw (IRRaise Out_of_fuel).
Proof. reflexivity. Qed.

Lemma fold_unfold_interpret_comp'_S :
  forall (fuel' : nat)
         (c : comp)
         (rho : env)
         (k : kont),
    interpret_comp' (S fuel') c rho k =
    interpret_comp'_aux (interpret_comp' fuel') (dispatch_prim fuel') c rho k.
Proof. reflexivity. Qed.

Lemma fold_unfold_dispatch_prim_O :
  forall (l : ident) (v : val), dispatch_prim O l v = throw Out_of_fuel.
Proof. reflexivity. Qed.

Lemma fold_unfold_dispatch_prim_S :
  forall (fuel' : nat)
         (l : ident)
         (v : val),
    dispatch_prim (S fuel') l v =
    prim.dispatch_prim_aux (apply_val_with_barrier (interpret_comp' fuel') (dispatch_prim fuel')) l v.
Proof. reflexivity. Qed.

Create Rewrite HintDb fold_unfold_interpret_db.

Hint Rewrite
  fold_unfold_interpret_exprs_EsNil
  fold_unfold_interpret_exprs_EsCons
  fold_unfold_interpret_expr_EVar
  fold_unfold_interpret_expr_ETt
  fold_unfold_interpret_expr_EInt
  fold_unfold_interpret_expr_EFloat
  fold_unfold_interpret_expr_ETrue
  fold_unfold_interpret_expr_EFalse
  fold_unfold_interpret_expr_EChar
  fold_unfold_interpret_expr_EString
  fold_unfold_interpret_expr_EAnd
  fold_unfold_interpret_expr_EOr
  fold_unfold_interpret_expr_EFun
  fold_unfold_interpret_expr_EFix
  fold_unfold_interpret_expr_EFixMut
  fold_unfold_interpret_expr_EPair
  fold_unfold_interpret_expr_ETuple
  fold_unfold_interpret_expr_ERecord
  fold_unfold_interpret_expr_EFst
  fold_unfold_interpret_expr_ESnd
  fold_unfold_interpret_expr_EProjTuple
  fold_unfold_interpret_expr_EProjRecord
  fold_unfold_interpret_expr_EUpdateRecord
  fold_unfold_interpret_expr_EInl
  fold_unfold_interpret_expr_EInr
  fold_unfold_interpret_expr_EVariant
  fold_unfold_interpret_expr_EEnum
  fold_unfold_interpret_expr_ENil
  fold_unfold_interpret_expr_ECons
  fold_unfold_interpret_expr_ERef
  fold_unfold_interpret_expr_EArray
  fold_unfold_interpret_expr_EGet
  fold_unfold_interpret_expr_ESet
  fold_unfold_interpret_expr_EGetAt
  fold_unfold_interpret_expr_ESetAt
  fold_unfold_interpret_expr_EUnOp
  fold_unfold_interpret_expr_EBinOp
  fold_unfold_interpret_expr_EPrim
  fold_unfold_interpret_expr_EBy
  fold_unfold_interpret_match_cases_CasesNil
  fold_unfold_interpret_match_cases_CasesCons
  fold_unfold_interpret_try_cases_CasesNil
  fold_unfold_interpret_try_cases_CasesCons
  fold_unfold_interpret_effect_cases_EffectCasesNil
  fold_unfold_interpret_effect_cases_EffectCasesCons
  fold_unfold_unwind_reset_IRShift
  fold_unfold_unwind_reset_IRControl
  fold_unfold_unwind_reset_IRRaise
  fold_unfold_unwind_reset_IRPerform
  fold_unfold_unwind_prompt_IRShift
  fold_unfold_unwind_prompt_IRControl
  fold_unfold_unwind_prompt_IRRaise
  fold_unfold_unwind_prompt_IRPerform
  fold_unfold_invoke_kont_append_KNil
  fold_unfold_invoke_kont_append_KConsSeq
  fold_unfold_invoke_kont_append_KConsLet
  fold_unfold_invoke_kont_append_KAppend
  fold_unfold_invoke_kont_KNil
  fold_unfold_invoke_kont_KConsSeq
  fold_unfold_invoke_kont_KConsLet
  fold_unfold_invoke_kont_KAppend
  fold_unfold_invoke_metakont_MKPure
  fold_unfold_invoke_metakont_MKReset
  fold_unfold_invoke_metakont_MKPrompt
  fold_unfold_invoke_metakont_MKTry
  fold_unfold_invoke_metakont_MKHandle
  fold_unfold_invoke_metakont_MKShallowHandle
  fold_unfold_interpret_comp'_aux_CReturn
  fold_unfold_interpret_comp'_aux_CApp
  fold_unfold_interpret_comp'_aux_CSeq
  fold_unfold_interpret_comp'_aux_CLet
  fold_unfold_interpret_comp'_aux_CMatch
  fold_unfold_interpret_comp'_aux_CIf
  fold_unfold_interpret_comp'_aux_CWhile
  fold_unfold_interpret_comp'_aux_CFor
  fold_unfold_interpret_comp'_aux_CLetFun
  fold_unfold_interpret_comp'_aux_CLetFix
  fold_unfold_interpret_comp'_aux_CLetFixMut
  fold_unfold_interpret_comp'_aux_CShift
  fold_unfold_interpret_comp'_aux_CControl
  fold_unfold_interpret_comp'_aux_CReset
  fold_unfold_interpret_comp'_aux_CPrompt
  fold_unfold_interpret_comp'_aux_CRaise
  fold_unfold_interpret_comp'_aux_CPerform
  fold_unfold_interpret_comp'_aux_CTry
  fold_unfold_interpret_comp'_aux_CHandle
  fold_unfold_interpret_comp'_aux_CShallowHandle
  fold_unfold_interpret_comp'_O
  fold_unfold_interpret_comp'_S
  fold_unfold_dispatch_prim_O
  fold_unfold_dispatch_prim_S : fold_unfold_interpret_db.
