From kapra.monad Require Import datatypes signatures.

Record ew_monad (E W A : Type) : Type := EWMonad { run_ew_monad : ep_result E W A }.
Definition t : Type -> Type -> Type -> Type := ew_monad.

Arguments EWMonad {E W A} _.
Arguments run_ew_monad {E W A} _.

Definition map {E W A B} (f : A -> B) (m : ew_monad E W A) : ew_monad E W B :=
  EWMonad match run_ew_monad m with
    | EPThrow e w => EPThrow e w
    | EPPure x w => EPPure (f x) w
    end.

Definition map_const {E W A B} (x : B) (m : ew_monad E W A) : ew_monad E W B :=
  EWMonad match run_ew_monad m with
    | EPThrow e w => EPThrow e w
    | EPPure _ w => EPPure x w
    end.

Module EWMonadNotations.
  Declare Scope ew_monad_scope.
  Delimit Scope ew_monad_scope with ew_monad.
  Bind Scope ew_monad_scope with ew_monad.

  Notation "f <$> m" := (map f m) (at level 65, right associativity) : ew_monad_scope.
  Notation "x <$ m" := (map_const x m) (at level 65, right associativity) : ew_monad_scope.
  Notation "let+ x := m 'in' k" := (map (fun x => k) m) (at level 200, x binder, right associativity) : ew_monad_scope.
End EWMonadNotations.

Module Make (W : Monoid).
  Definition pure {E A} (x : A) : ew_monad E W.t A :=
    EWMonad (EPPure x W.empty).

  Definition apply {E A B} (m1 : ew_monad E W.t (A -> B)) (m2 : ew_monad E W.t A) : ew_monad E W.t B :=
    EWMonad match run_ew_monad m1 with
      | EPThrow e w => EPThrow e w
      | EPPure f w1 =>
          match run_ew_monad m2 with
          | EPThrow e w2 => EPThrow e (W.combine w1 w2)
          | EPPure x w2 => EPPure (f x) (W.combine w1 w2)
          end
      end.

  Definition seq_left {E A B} (m1 : ew_monad E W.t A) (m2 : ew_monad E W.t B) : ew_monad E W.t A :=
    EWMonad match run_ew_monad m1 with
      | EPThrow e w => EPThrow e w
      | EPPure x w1 =>
          match run_ew_monad m2 with
          | EPThrow e w2 => EPThrow e (W.combine w1 w2)
          | EPPure _ w2 => EPPure x (W.combine w1 w2)
          end
      end.

  Definition seq_right {E A B} (m1 : ew_monad E W.t A) (m2 : ew_monad E W.t B) : ew_monad E W.t B :=
    EWMonad match run_ew_monad m1 with
      | EPThrow e w => EPThrow e w
      | EPPure _ w1 =>
          match run_ew_monad m2 with
          | EPThrow e w2 => EPThrow e (W.combine w1 w2)
          | EPPure x w2 => EPPure x (W.combine w1 w2)
          end
      end.

  Definition bind {E A B} (m : ew_monad E W.t A) (f : A -> ew_monad E W.t B) : ew_monad E W.t B :=
    EWMonad match run_ew_monad m with
      | EPThrow e w => EPThrow e w
      | EPPure x w1 =>
          match run_ew_monad (f x) with
          | EPThrow e w2 => EPThrow e (W.combine w1 w2)
          | EPPure y w2 => EPPure y (W.combine w1 w2)
          end
      end.

  Definition join {E A} (m : ew_monad E W.t (ew_monad E W.t A)) : ew_monad E W.t A :=
    EWMonad match run_ew_monad m with
      | EPThrow e w => EPThrow e w
      | EPPure m w1 =>
          match run_ew_monad m with
          | EPThrow e w2 => EPThrow e (W.combine w1 w2)
          | EPPure x w2 => EPPure x (W.combine w1 w2)
          end
      end.

  Definition throw {E A} (e : E) : ew_monad E W.t A :=
    EWMonad (EPThrow e W.empty).

  Definition except {E A} (m : E + A) : ew_monad E W.t A :=
    EWMonad match m with
      | inl e => EPThrow e W.empty
      | inr x => EPPure x W.empty
      end.

  Definition catch {E A} (m : ew_monad E W.t A) (f : E -> ew_monad E W.t A) : ew_monad E W.t A :=
    EWMonad match run_ew_monad m with
      | EPThrow e w1 =>
          match run_ew_monad (f e) with
          | EPThrow e w2 => EPThrow e (W.combine w1 w2)
          | EPPure x w2 => EPPure x (W.combine w1 w2)
          end
      | EPPure x w => EPPure x w
      end.

  Definition finally {E A B} (m1 : ew_monad E W.t A) (m2 : ew_monad E W.t B) : ew_monad E W.t A :=
    EWMonad match run_ew_monad m1 with
      | EPThrow e1 w1 =>
          match run_ew_monad m2 with
          | EPThrow e2 w2 => EPThrow e2 (W.combine w1 w2)
          | EPPure _ w2 => EPThrow e1 (W.combine w1 w2)
          end
      | EPPure x w1 =>
          match run_ew_monad m2 with
          | EPThrow e w2 => EPThrow e (W.combine w1 w2)
          | EPPure _ w2 => EPPure x (W.combine w1 w2)
          end
      end.

  Definition combine {E A} (m1 m2 : ew_monad E W.t A) : ew_monad E W.t A :=
    EWMonad match run_ew_monad m1 with
      | EPThrow _ w1 =>
          match run_ew_monad m2 with
          | EPThrow e w2 => EPThrow e (W.combine w1 w2)
          | EPPure x w2 => EPPure x (W.combine w1 w2)
          end
      | EPPure x w => EPPure x w
      end.

  Module Notations.
    Notation "m1 <*> m2" := (apply m1 m2) (at level 55, left associativity) : ew_monad_scope.
    Notation "m1 <* m2" := (seq_left m1 m2) (at level 55, left associativity) : ew_monad_scope.
    Notation "m1 *> m2" := (seq_right m1 m2) (at level 55, left associativity) : ew_monad_scope.
    Notation "m >>= f" := (bind m f) (at level 50, left associativity) : ew_monad_scope.
    Notation "m1 <|> m2" := (combine m1 m2) (at level 55, left associativity) : ew_monad_scope.
    Notation "let* x := m 'in' k" := (bind m (fun x => k)) (at level 200, x binder, right associativity) : ew_monad_scope.
  End Notations.
End Make.

Definition try {E W A} (m : ew_monad E W A) : ew_monad E W (E + A) :=
  EWMonad match run_ew_monad m with
    | EPThrow e w => EPPure (inl e) w
    | EPPure x w => EPPure (inr x) w
    end.

Definition tell {E W} (w : W) : ew_monad E W unit :=
  EWMonad (EPPure tt w).

Definition writer {E W A} (m : A * W) : ew_monad E W A :=
  EWMonad (let (x, w) := m in EPPure x w).

Definition listen {E W A} (m : ew_monad E W A) : ew_monad E W (A * W) :=
  EWMonad match run_ew_monad m with
    | EPThrow e w => EPThrow e w
    | EPPure x w => EPPure (x, w) w
    end.

Definition pass {E W A} (m : ew_monad E W (A * (W -> W))) : ew_monad E W A :=
  EWMonad match run_ew_monad m with
    | EPThrow e w => EPThrow e w
    | EPPure (x, f) w => EPPure x (f w)
    end.

Definition censor {E W A} (f : W -> W) (m : ew_monad E W A) : ew_monad E W A :=
  EWMonad match run_ew_monad m with
    | EPThrow e w => EPThrow e w
    | EPPure x w => EPPure x (f w)
    end.

Definition listens {E W A B} (f : W -> B) (m : ew_monad E W A) : ew_monad E W (A * B) :=
  EWMonad match run_ew_monad m with
    | EPThrow e w => EPThrow e w
    | EPPure x w => EPPure (x, f w) w
    end.

Definition map_except {E E' W A B} (f : E + A -> E' + B) (m : ew_monad E W A) : ew_monad E' W B :=
  EWMonad match run_ew_monad m with
    | EPThrow e w =>
        match f (inl e) with
        | inl e => EPThrow e w
        | inr x => EPPure x w
        end
    | EPPure x w =>
        match f (inr x) with
        | inl e => EPThrow e w
        | inr y => EPPure y w
        end
    end.

Definition with_except {E E' W A} (f : E -> E') (m : ew_monad E W A) : ew_monad E' W A :=
  EWMonad match run_ew_monad m with
    | EPThrow e w => EPThrow (f e) w
    | EPPure x w => EPPure x w
    end.
