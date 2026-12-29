Require Import HOLLight.HOLLight.
Require Import HOLLight.make_complex_param.
Axiom thm_o_DEF : forall (HOLT : HOLTheory) {A B C : Type'}, forall f : B -> C, forall g : A -> B, heq HOLT (@o HOLT A B C f g) (fun x : A => f (g x)).
Axiom thm_I_DEF : forall (HOLT : HOLTheory) {A : Type'}, heq HOLT (@I HOLT A) (fun x : A => x).
Axiom thm_o_THM : forall (HOLT : HOLTheory) {A B C : Type'}, forall f : B -> C, forall g : A -> B, forall x : A, heq HOLT (@o HOLT A B C f g x) (f (g x)).
Axiom thm_o_ASSOC : forall (HOLT : HOLTheory) {A B C D : Type'}, forall f : C -> D, forall g : B -> C, forall h : A -> B, heq HOLT (@o HOLT A C D f (@o HOLT A B C g h)) (@o HOLT A B D (@o HOLT B C D f g) h).
Axiom thm_I_THM : forall (HOLT : HOLTheory) {A : Type'}, forall x : A, heq HOLT (@I HOLT A x) x.
Axiom thm_I_O_ID : forall (HOLT : HOLTheory) {A B : Type'}, forall f : A -> B, hand HOLT (heq HOLT (@o HOLT A B B (@I HOLT B) f) f) (heq HOLT (@o HOLT A A B f (@I HOLT A)) f).
Axiom thm_EXISTS_ONE_REP : forall (HOLT : HOLTheory), hex HOLT (fun b : Prop => b).
Axiom thm_one_DEF : forall (HOLT : HOLTheory), heq HOLT (one HOLT) (@ε HOLT (hunit HOLT) (fun x : hunit HOLT => htrue HOLT)).
Axiom thm_one : forall (HOLT : HOLTheory), forall v : hunit HOLT, heq HOLT v (one HOLT).
Axiom thm_one_axiom : forall (HOLT : HOLTheory) {A : Type'}, forall f : A -> hunit HOLT, forall g : A -> hunit HOLT, heq HOLT f g.
Axiom thm_one_INDUCT : forall (HOLT : HOLTheory), forall P : hunit HOLT -> Prop, (P (one HOLT)) -> forall x : hunit HOLT, P x.
Axiom thm_one_RECURSION : forall (HOLT : HOLTheory) {A : Type'}, forall e : A, hex HOLT (fun fn : hunit HOLT -> A => heq HOLT (fn (one HOLT)) e).
Axiom thm_one_Axiom : forall (HOLT : HOLTheory) {A : Type'}, forall e : A, @hex1 HOLT (hunit HOLT -> A) (fun fn : hunit HOLT -> A => heq HOLT (fn (one HOLT)) e).
Axiom thm_FORALL_ONE_THM : forall (HOLT : HOLTheory) (P : hunit HOLT -> Prop), heq HOLT (forall x : hunit HOLT, P x) (P (one HOLT)).
Axiom thm_EXISTS_ONE_THM : forall (HOLT : HOLTheory) (P : hunit HOLT -> Prop), heq HOLT (hex HOLT (fun x : hunit HOLT => P x)) (P (one HOLT)).
Axiom thm_ETA_ONE : forall (HOLT : HOLTheory) {A : Type'}, forall f : hunit HOLT -> A, heq HOLT (fun x : hunit HOLT => f (one HOLT)) f.
