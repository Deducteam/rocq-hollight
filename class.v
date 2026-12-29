Require Import HOLLight.HOLLight.
Require Import HOLLight.make_complex_param.
Axiom thm_ETA_AX : forall (HOLT : HOLTheory) {A B : Type'}, forall t : A -> B, heq HOLT (fun x : A => t x) t.
Axiom thm_EQ_EXT : forall (HOLT : HOLTheory) {A B : Type'}, forall f : A -> B, forall g : A -> B, (forall x : A, heq HOLT (f x) (g x)) -> heq HOLT f g.
Axiom thm_FUN_EQ_THM : forall (HOLT : HOLTheory) {A B : Type'}, forall f : A -> B, forall g : A -> B, heq HOLT (heq HOLT f g) (forall x : A, heq HOLT (f x) (g x)).
Axiom thm_SELECT_AX : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, forall x : A, (P x) -> P (@ε HOLT A P).
Axiom thm_EXISTS_THM : forall (HOLT : HOLTheory) {A : Type'}, heq HOLT (@hex HOLT A) (fun P : A -> Prop => P (@ε HOLT A P)).
Axiom thm_SELECT_REFL : forall (HOLT : HOLTheory) {A : Type'}, forall x : A, heq HOLT (@ε HOLT A (fun y : A => heq HOLT y x)) x.
Axiom thm_SELECT_UNIQUE : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, forall x : A, (forall y : A, heq HOLT (P y) (heq HOLT y x)) -> heq HOLT (@ε HOLT A P) x.
Axiom thm_EXCLUDED_MIDDLE : forall (HOLT : HOLTheory), forall t : Prop, hor HOLT t (hnot HOLT t).
Axiom thm_BOOL_CASES_AX : forall (HOLT : HOLTheory), forall t : Prop, hor HOLT (heq HOLT t (htrue HOLT)) (heq HOLT t (hfalse HOLT)).
Axiom thm_DE_MORGAN_THM : forall (HOLT : HOLTheory), forall t1 : Prop, forall t2 : Prop, hand HOLT (heq HOLT (hnot HOLT (hand HOLT t1 t2)) (hor HOLT (hnot HOLT t1) (hnot HOLT t2))) (heq HOLT (hnot HOLT (hor HOLT t1 t2)) (hand HOLT (hnot HOLT t1) (hnot HOLT t2))).
Axiom thm_NOT_CLAUSES : forall (HOLT : HOLTheory), hand HOLT (forall t : Prop, heq HOLT (hnot HOLT (hnot HOLT t)) t) (hand HOLT (heq HOLT (hnot HOLT (htrue HOLT)) (hfalse HOLT)) (heq HOLT (hnot HOLT (hfalse HOLT)) (htrue HOLT))).
Axiom thm_NOT_IMP : forall (HOLT : HOLTheory), forall t1 : Prop, forall t2 : Prop, heq HOLT (hnot HOLT (t1 -> t2)) (hand HOLT t1 (hnot HOLT t2)).
Axiom thm_CONTRAPOS_THM : forall (HOLT : HOLTheory), forall t1 : Prop, forall t2 : Prop, heq HOLT ((hnot HOLT t1) -> hnot HOLT t2) (t2 -> t1).
Axiom thm_NOT_EXISTS_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, heq HOLT (hnot HOLT (hex HOLT (fun x : A => P x))) (forall x : A, hnot HOLT (P x)).
Axiom thm_EXISTS_NOT_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, heq HOLT (hex HOLT (fun x : A => hnot HOLT (P x))) (hnot HOLT (forall x : A, P x)).
Axiom thm_NOT_FORALL_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, heq HOLT (hnot HOLT (forall x : A, P x)) (hex HOLT (fun x : A => hnot HOLT (P x))).
Axiom thm_FORALL_NOT_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, heq HOLT (forall x : A, hnot HOLT (P x)) (hnot HOLT (hex HOLT (fun x : A => P x))).
Axiom thm_FORALL_BOOL_THM : forall (HOLT : HOLTheory) (P : Prop -> Prop), heq HOLT (forall b : Prop, P b) (hand HOLT (P (htrue HOLT)) (P (hfalse HOLT))).
Axiom thm_EXISTS_BOOL_THM : forall (HOLT : HOLTheory) (P : Prop -> Prop), heq HOLT (hex HOLT (fun b : Prop => P b)) (hor HOLT (P (htrue HOLT)) (P (hfalse HOLT))).
Axiom thm_LEFT_FORALL_OR_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, forall Q : Prop, heq HOLT (forall x : A, hor HOLT (P x) Q) (hor HOLT (forall x : A, P x) Q).
Axiom thm_RIGHT_FORALL_OR_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : Prop, forall Q : A -> Prop, heq HOLT (forall x : A, hor HOLT P (Q x)) (hor HOLT P (forall x : A, Q x)).
Axiom thm_LEFT_OR_FORALL_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, forall Q : Prop, heq HOLT (hor HOLT (forall x : A, P x) Q) (forall x : A, hor HOLT (P x) Q).
Axiom thm_RIGHT_OR_FORALL_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : Prop, forall Q : A -> Prop, heq HOLT (hor HOLT P (forall x : A, Q x)) (forall x : A, hor HOLT P (Q x)).
Axiom thm_LEFT_IMP_FORALL_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, forall Q : Prop, heq HOLT ((forall x : A, P x) -> Q) (hex HOLT (fun x : A => (P x) -> Q)).
Axiom thm_LEFT_EXISTS_IMP_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : A -> Prop, forall Q : Prop, heq HOLT (hex HOLT (fun x : A => (P x) -> Q)) ((forall x : A, P x) -> Q).
Axiom thm_RIGHT_IMP_EXISTS_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : Prop, forall Q : A -> Prop, heq HOLT (P -> hex HOLT (fun x : A => Q x)) (hex HOLT (fun x : A => P -> Q x)).
Axiom thm_RIGHT_EXISTS_IMP_THM : forall (HOLT : HOLTheory) {A : Type'}, forall P : Prop, forall Q : A -> Prop, heq HOLT (hex HOLT (fun x : A => P -> Q x)) (P -> hex HOLT (fun x : A => Q x)).
Axiom thm_COND_DEF : forall (HOLT : HOLTheory) {A : Type'}, heq HOLT (@COND HOLT A) (fun t : Prop => fun t1 : A => fun t2 : A => @ε HOLT A (fun x : A => hand HOLT ((heq HOLT t (htrue HOLT)) -> heq HOLT x t1) ((heq HOLT t (hfalse HOLT)) -> heq HOLT x t2))).
Axiom thm_COND_CLAUSES : forall (HOLT : HOLTheory) {A : Type'}, forall t1 : A, forall t2 : A, hand HOLT (heq HOLT (@COND HOLT A (htrue HOLT) t1 t2) t1) (heq HOLT (@COND HOLT A (hfalse HOLT) t1 t2) t2).
Axiom thm_COND_EXPAND : forall (HOLT : HOLTheory), forall b : Prop, forall t1 : Prop, forall t2 : Prop, heq HOLT (@COND HOLT Prop b t1 t2) (hand HOLT (hor HOLT (hnot HOLT b) t1) (hor HOLT b t2)).
Axiom thm_COND_ID : forall (HOLT : HOLTheory) {A : Type'}, forall b : Prop, forall t : A, heq HOLT (@COND HOLT A b t t) t.
Axiom thm_COND_RAND : forall (HOLT : HOLTheory) {A B : Type'}, forall b : Prop, forall f : A -> B, forall x : A, forall y : A, heq HOLT (f (@COND HOLT A b x y)) (@COND HOLT B b (f x) (f y)).
Axiom thm_COND_RATOR : forall (HOLT : HOLTheory) {A B : Type'}, forall b : Prop, forall f : A -> B, forall g : A -> B, forall x : A, heq HOLT (@COND HOLT (A -> B) b f g x) (@COND HOLT B b (f x) (g x)).
Axiom thm_COND_ABS : forall (HOLT : HOLTheory) {A B : Type'}, forall b : Prop, forall f : A -> B, forall g : A -> B, heq HOLT (fun x : A => @COND HOLT B b (f x) (g x)) (@COND HOLT (A -> B) b f g).
Axiom thm_COND_SWAP : forall (HOLT : HOLTheory) {A : Type'}, forall p : Prop, forall x : A, forall y : A, heq HOLT (@COND HOLT A (hnot HOLT p) x y) (@COND HOLT A p y x).
Axiom thm_MONO_COND : forall (HOLT : HOLTheory) (A : Prop) (C : Prop) (b : Prop) (B : Prop) (D : Prop), (hand HOLT (A -> B) (C -> D)) -> (@COND HOLT Prop b A C) -> @COND HOLT Prop b B D.
Axiom thm_COND_ELIM_THM : forall (HOLT : HOLTheory) {A : Type'} (x : A) (c : Prop) (P : A -> Prop) (y : A), heq HOLT (P (@COND HOLT A c x y)) (hand HOLT (c -> P x) ((hnot HOLT c) -> P y)).
Axiom thm_SKOLEM_THM : forall (HOLT : HOLTheory) {A B : Type'}, forall P : A -> B -> Prop, heq HOLT (forall x : A, hex HOLT (fun y : B => P x y)) (hex HOLT (fun y : A -> B => forall x : A, P x (y x))).
Axiom thm_SKOLEM_THM_GEN : forall (HOLT : HOLTheory) {A B : Type'}, forall P : A -> Prop, forall R' : A -> B -> Prop, heq HOLT (forall x : A, (P x) -> hex HOLT (fun y : B => R' x y)) (hex HOLT (fun f : A -> B => forall x : A, (P x) -> R' x (f x))).
Axiom thm_UNIQUE_SKOLEM_ALT : forall (HOLT : HOLTheory) {A B : Type'}, forall P : A -> B -> Prop, heq HOLT (forall x : A, @hex1 HOLT B (fun y : B => P x y)) (hex HOLT (fun f : A -> B => forall x : A, forall y : B, heq HOLT (P x y) (heq HOLT (f x) y))).
Axiom thm_UNIQUE_SKOLEM_THM : forall (HOLT : HOLTheory) {A B : Type'}, forall P : A -> B -> Prop, heq HOLT (forall x : A, @hex1 HOLT B (fun y : B => P x y)) (@hex1 HOLT (A -> B) (fun f : A -> B => forall x : A, P x (f x))).
Axiom thm_bool_INDUCT : forall (HOLT : HOLTheory), forall P : Prop -> Prop, (hand HOLT (P (hfalse HOLT)) (P (htrue HOLT))) -> forall x : Prop, P x.
Axiom thm_bool_RECURSION : forall (HOLT : HOLTheory) {A : Type'}, forall a : A, forall b : A, hex HOLT (fun f : Prop -> A => hand HOLT (heq HOLT (f (hfalse HOLT)) a) (heq HOLT (f (htrue HOLT)) b)).
