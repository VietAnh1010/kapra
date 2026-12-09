Inductive ep_result (E P A : Type) : Type :=
| EPThrow : E -> P -> ep_result E P A
| EPPure : A -> P -> ep_result E P A.

Arguments EPThrow {E P A} _ _.
Arguments EPPure {E P A} _ _.

Inductive pe_result (P E A : Type) : Type :=
| PEThrow : E -> pe_result P E A
| PEPure : A -> P -> pe_result P E A.

Arguments PEThrow {P E A} _.
Arguments PEPure {P E A} _ _.

Inductive oep_result (E P A : Type) : Type :=
| OEPEmpty : P -> oep_result E P A
| OEPThrow : E -> P -> oep_result E P A
| OEPPure : A -> P -> oep_result E P A.

Arguments OEPEmpty {E P A} _.
Arguments OEPThrow {E P A} _ _.
Arguments OEPPure {E P A} _ _.

Inductive triple (A B C : Type) : Type :=
| Triple : A -> B -> C -> triple A B C.

Arguments Triple {A B C} _ _ _.
