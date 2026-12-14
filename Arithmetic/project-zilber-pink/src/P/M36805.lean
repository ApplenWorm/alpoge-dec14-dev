import P.M50004
import P.M70704

set_option autoImplicit false
noncomputable section
namespace w581521.w167885
open Polynomial w581521.w933418 Subring w128585

theorem w689986 (V : ValuationSubring ℂ) (G : Subgroup (ℂ ≃+* ℂ)) (A : Finset w340002) (h : ∀ σ : ℂ ≃+* ℂ, (∀ c ∈ A, σ c = c) → σ ∈ G) :
    ∃ a : w340002, a.1 ∈ V ∧ ∀ σ, σ ∈ G ↔ σ a = a := by
  classical
  obtain ⟨a, -, -, k⟩ := w288477 V A
  haveI := (w583116 (G := G) ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (w119897 a))).fintype
  let P : w340002[X] := ∏ w : MulAction.orbit G a.1, (X - .C ⟨w.1, let ⟨g, e⟩ := w.2; e ▸ (v728589 g a).2⟩)
  have e : P.map (algebraMap w340002 ℂ) = ∏ w : MulAction.orbit G a.1, (X - .C w.1) := by simp [P, Polynomial.map_prod]
  obtain ⟨b, m, u, w⟩ := w288477 V P.coeffs
  refine ⟨b, m, fun σ => ⟨fun s => ?_, fun s => ?_⟩⟩
  · refine IntermediateField.adjoin_le_iff (T := (σ.toRingHom.eqLocusField (.id ℂ)).toIntermediateField fun q => by simp) |>.2 ?_ u
    rintro _ ⟨c, t, rfl⟩
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 t
    have := (w169297 (G := G) (C := FixedPoints.subring ℂ G) (fun _ u => u) (fun w : MulAction.orbit G a.1 => X - .C w.1)
      (fun g w => by rw [smul_sub, smul_X, smul_C]; rfl) n).2 ⟨σ, s⟩
    rwa [← e, coeff_map] at this
  · have : (P.map (algebraMap w340002 ℂ)).map σ.toRingHom = P.map (algebraMap w340002 ℂ) := Polynomial.ext fun n => by
      rw [coeff_map, coeff_map]
      by_cases z : P.coeff n = 0
      · simp [z]
      · exact w σ s _ (coeff_mem_coeffs z)
    have := congrArg (eval (σ a)) this
    simp only [e, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, eval_prod, eval_sub, eval_X, eval_C] at this
    obtain ⟨⟨_, g, rfl⟩, -, t⟩ := Finset.prod_eq_zero_iff.1 (this.symm.trans (Finset.prod_eq_zero
      (Finset.mem_univ ⟨a.1, MulAction.mem_orbit_self _⟩) (sub_self _)))
    simpa using G.mul_mem g.2 (h (g.1⁻¹ * σ) (k _ (g.1.symm_apply_eq.2 (sub_eq_zero.1 t))))
theorem w059051 (w278648 : w877933) {F : Type} [Field F] [Algebra w340002 F] {S : Subring F} {n : ℕ} {t : Fin n → S} (h : w957932 t) {W : Subring ℂ}
    (e : (Int.castRingHom W).Etale) (q : ∀ a ∈ W, a ∈ w340002) : (inclusion (le_sup_left : S ≤ S ⊔ w220534 F W)).Etale := by
  letI := (inclusion (le_sup_left : S ≤ S ⊔ w220534 F W)).toAlgebra
  obtain ⟨w408590, -, -, -, nm⟩ := w278648 n S t h
  haveI := (nm inferInstance).1
  haveI : FaithfulSMul S ↥(S ⊔ w220534 F W) := (faithfulSMul_iff_algebraMap_injective _ _).2 (inclusion_injective _)
  obtain ⟨_, w785716⟩ := w178477 (R := S) (((algebraMap w340002 F).comp (W.subtype.codRestrict w340002 fun x => q _ x.2)).codRestrict (S ⊔ w220534 F W)
    fun x => le_sup_right (a := S) (w320738 x.2)) e Empty.elim (fun T u _ => top_unique fun x _ => by
      obtain ⟨y, r, e⟩ := (sup_le (fun y m => ⟨_, T.algebraMap_mem ⟨y, m⟩, rfl⟩) (w647731 fun c m => ⟨_, u ⟨c, m⟩, rfl⟩) :
        S ⊔ w220534 F W ≤ T.toSubring.map (S ⊔ w220534 F W).subtype) x.2
      exact (Subtype.ext e : y = x) ▸ r) fun i => i.elim
  haveI := Algebra.FinitePresentation.of_finiteType.1 w785716
  exact RingHom.etale_algebraMap.2 w934757.w839382

theorem w499190 (w566004 : w164138) (dec : w024916) (w278648 : w877933) : w681056 := by
  intro D C s K W l H N A p hp v P M j E lv w073250 hE
  classical
  haveI := A.fin.1
  obtain ⟨-, d2, d3⟩ := dec p v.V hp.out v.lt
  obtain ⟨h, e1, e2⟩ := P.w368920 M lv w073250 j
  generalize hB : W.S j ⊔ W.B v.V.toSubring M (W.i j) = B at *
  have w283160 : B ≤ W.v080436 M := hB ▸ sup_le (A.w936024 lv.2) inf_le_left
  let G : Subgroup ((ℂ ≃+* ℂ) × (B ≃+* B)) :=
    { carrier := {g | v821721 v.V g.1 ∧ w704268 C g.1 M ∧ ∀ b : B, W.w773707 g.1 M 1 b (g.2 b)}
      mul_mem' := fun u w => ⟨w.1.trans u.1, w.2.1.trans u.2.1 lv, fun b =>
        A.w086033 lv w.2.1 u.2.1 (w283160 (Subtype.prop _)) (w.2.2 b) (u.2.2 _)⟩
      one_mem' := ⟨fun _ _ => Iff.rfl, .v419109, fun b => A.w081426 lv.1 (w283160 b.2)⟩
      inv_mem' := fun {g} u => ⟨u.1.symm, u.2.1.symm lv, fun b =>
        A.w066414 (P.v062926 u.1) lv u.2.1 (w283160 b.2) (by simpa using u.2.2 (g.2.symm b))⟩ }
  have un : ∀ g ∈ G, ∀ (b : B) a, W.w773707 g.1 M 1 b a → (g.2 b).1 = a := fun g u b a w =>
    let ⟨_, _, _, k⟩ := A.w134035 (P.v062926 u.1) lv u.2.1; ((k _ (w283160 b.2) _).1 (u.2.2 b)).symm.trans ((k _ (w283160 b.2) _).1 w)
  have ex : ∀ σ, v821721 v.V σ → w704268 C σ M → ∃ Ψ, (σ, Ψ) ∈ G := fun σ d m => by
    obtain ⟨_, Ψ, c, k⟩ := A.w134035 (P.v062926 d) lv m
    have f := fun a => A.w034092 (a := a) (j := j) c (P.v062926 d)
    have st : ∀ Φ : W.F →+* W.F, (∀ a ∈ W.S j, Φ a = a) → (∀ a ∈ W.B v.V.toSubring M (W.i j), Φ a ∈ W.B v.V.toSubring M (W.i j)) →
        B ≤ B.comap Φ := fun Φ u w => hB.ge.trans (sup_le (fun a m => (congrArg (· ∈ B) (u a m)).mpr (hB.le (v212333 m)))
          fun a m => hB.le (v836320 (w a m)))
    exact ⟨Ψ.restrict B B fun a => ⟨@st Ψ f (fun _ => (c.B d lv).2) a, fun m => Ψ.symm_apply_apply a ▸ st Ψ.symm
      (fun a m => Ψ.symm_apply_eq.2 (f a m).symm) (fun a m => (c.B d lv).1 ((Ψ.apply_symm_apply a).symm ▸ m)) m⟩,
      d, m, fun b => (k _ (w283160 b.2) _).2 rfl⟩
  have m768693 : ∀ σ, w231743 v.V σ → w704268 C σ M := fun σ i => let ⟨y, y', u, a, b, _⟩ := P.w711549 σ M i lv w073250; ⟨y, y', u, a, b⟩
  obtain ⟨S, le, w368920, sp, fx⟩ := w566004 p v.V W.F _ B h _ _ G (E.subtype (· ∈ B)) hp.out v.lt (A.w368920 j).1 e1 e2
    (fun σ i => ex σ (d2 σ i).1 (m768693 σ i)) (fun g u => ⟨u.1, fun b => ⟨fun m => Subtype.ext (un g u b _ (m.elim (A.w755668 (P.v062926 u.1) lv)
      fun m => (hE _ (Finset.mem_subtype.1 m)).2 _ u.1)), fun i => by
        obtain ⟨_, _, w, q, c, r⟩ := P.w711549 _ M i lv w073250
        obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (P.v062926 u.1) q
        let I := (Ideal.span {(p : B)}).radical
        obtain ⟨x, m, e⟩ := (hB.ge.trans (sup_le (fun a m => ⟨⟨a, hB.le (v212333 m)⟩, congrArg (Ideal.Quotient.mk I)
          (Subtype.ext (un g u _ _ (A.w755668 (P.v062926 u.1) lv m))), rfl⟩) fun a m => ⟨⟨a, hB.le (v836320 m)⟩, Ideal.Quotient.eq.2 (by
            obtain ⟨n, z⟩ := r Ψ t _ a m
            refine ⟨n, Ideal.mem_span_singleton.2 ⟨⟨_, hB.le (v836320 z)⟩, Subtype.ext ?_⟩⟩
            have := un g u ⟨a, hB.le (v836320 m)⟩ _ (((t.lv M lv a).2 m.1).v694194 (w125699 c))
            have p0 : (p : W.F) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
            simp [this, mul_div_cancel₀ _ p0]), rfl⟩) :
          B ≤ (((Ideal.Quotient.mk I).comp g.2.toRingHom).eqLocus (Ideal.Quotient.mk I)).map B.subtype) b.2
        exact (Subtype.ext e : x = b) ▸ Ideal.Quotient.eq.1 m,
      fun c c' e w => un g u b _ (w ▸ (Subtype.ext e : c' = v728589 g.1 c) ▸ A.w633468 c)⟩⟩)
    fun b => (A.w955998 M lv _ (w283160 b.2)).imp fun _ k g u w => Subtype.ext (un g u b _ (k _ w).2)
  have w582664 : S ≤ B := le_sup_left.trans sp.le
  have w337609 := ((w278648 _ _ _ (A.w368920 j).1).2.2.2.1 S (inclusion le)).1.2 w368920
  obtain ⟨t, ht⟩ := (w278648 _ _ _ w337609).2.1.out
  obtain ⟨k, hk⟩ := (inferInstance : Module.Finite ℚ K).fg_top
  choose o ho using fun a : S => A.w955998 M lv _ (w283160 (w582664 a.2))
  let G₁ : Subgroup (ℂ ≃+* ℂ) :=
    { carrier := {σ | v050344 K σ ∧ w704268 C σ M ∧ ∀ a ∈ S, W.w773707 σ M 1 a a}
      mul_mem' := fun u w => ⟨w.1.trans u.1, w.2.1.trans u.2.1 lv, fun b m =>
        A.w086033 lv w.2.1 u.2.1 (w283160 (w582664 m)) (w.2.2 b m) (u.2.2 b m)⟩
      one_mem' := ⟨fun _ _ => rfl, .v419109, fun b m => A.w081426 lv.1 (w283160 (w582664 m))⟩
      inv_mem' := fun u => ⟨u.1.symm, u.2.1.symm lv, fun b m => A.w066414 u.1 lv u.2.1 (w283160 (w582664 m)) (u.2.2 b m)⟩ }
  obtain ⟨a, w691979, ha⟩ := w689986 v.V G₁ ((insert 1 t).biUnion o ∪ k.image fun x : K =>
      ⟨x, mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic x).algHom K.val)⟩) fun σ u => by
    have f : v050344 K σ := fun x m => DFunLike.congr_fun (LinearMap.ext_on hk (f := (σ.toRingHom.toRatAlgHom.comp K.val).toLinearMap)
      (g := K.val.toLinearMap) fun x m => u _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))) ⟨x, m⟩
    have w := fun b m => ho b σ fun c r => u c (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨b, m, r⟩))
    obtain ⟨T, hT⟩ := A.w752694 f lv
    exact ⟨f, (w 1 (Finset.mem_insert_self _ _)).1, fun b m => (hT b (w283160 (w582664 m))).1 (Algebra.adjoin_le
      (S := subalgebraOfSubring (T.comap S.subtype)) (fun x r => (hT _ (w283160 (w582664 x.2))).2 (w x (Finset.mem_insert_of_mem r)).2)
        (ht.ge (trivial : (⟨b, m⟩ : S) ∈ ⊤)))⟩
  have dg : ∀ σ, v821721 v.V σ → w704268 C σ M → σ ∈ G₁ := fun σ d m => ⟨P.v062926 d, m, fun b r => by
    obtain ⟨Ψ, u⟩ := ex σ d m
    simpa only [(fx ⟨b, w582664 r⟩).2 r _ u] using u.2.2 ⟨b, w582664 r⟩⟩
  obtain ⟨O, w802905, w538570, w179563⟩ := (d3 {a.1} (by simpa using w119897 a)).1 (by simpa using ⟨w691979, fun σ i => (ha σ).1 (dg σ (d2 σ i).1 (m768693 σ i))⟩)
  have cl : ∀ L : Subfield ℂ, a.1 ∈ L → ∀ x ∈ O, x ∈ L := fun L u x m => Subfield.closure_le.2 (by simpa using u) (w538570 m).2
  have w557745 : S ⊔ w220534 W.F O ≤ B := (sup_le_sup_left (w658033 fun x m => (w538570 m).1) _).trans sp.le
  have gi : ∀ σ ∈ G₁, ∀ b ∈ S ⊔ w220534 W.F O, W.w773707 σ M 1 b b := fun σ u b m => by
    obtain ⟨T, hT⟩ := A.w752694 u.1 lv
    refine (hT b (w283160 (w557745 m))).1 (sup_le (fun x r => (hT x (w283160 (w582664 r))).2 (u.2.2 x r)) (w647731 fun c r => (hT _ (w768671 (w320738 r))).2 ?_) m)
    simpa only [(Subtype.ext (cl (σ.toRingHom.eqLocusField (.id ℂ)) ((ha σ).1 u) _ r) : v728589 σ c = c)] using A.w633468 (σ := σ) (M := M) c
  have fs : ∀ σ, W.v869863 (S ⊔ w220534 W.F O) σ → σ ∈ G₁ := fun σ u => (ha σ).2 (u a (v836320 (w320738 (w179563 _ (Finset.mem_singleton_self _)))))
  exact ⟨S ⊔ w220534 W.F O, ⟨le.trans le_sup_left, RingHom.Etale.stableUnderComposition _ _ w368920 (w059051 w278648 w337609 w802905 (cl w340002.toSubfield a.2)),
    (le_sup_right.trans hB.le).trans (sp.ge.trans (sup_le_sup_right le_sup_left _)), A.w065914 P.v885041 lv (le.trans le_sup_left) (w557745.trans hB.ge),
    fun σ => ⟨fun u => (fs σ u).2.1, fun u => u.elim (fun u => gi σ (fs σ u)) fun d b m y y' w z q c =>
      gi σ (dg σ d ⟨y, y', w, q, c⟩) b m y y' w z q c⟩⟩, w557745, fun b m =>
        v212333 ((fx ⟨b, (hE b m).1⟩).1 (Finset.mem_subtype.2 m))⟩

end w581521.w167885
