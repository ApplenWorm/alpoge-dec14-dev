import P.M49963
import P.M32220

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

section Degree

variable {L Ω Y Y' : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup Y] [Module Ω Y] [AddCommGroup Y']
  [Module Ω Y'] (hA : w900823) (ht : v696127 L t)

include hA ht

theorem w745794 : v463997 (fun _ : w267866 L t => (0 : ℝ)) = 0 := (hA.mean L Ω t ht).w327158.v665726

theorem w390442 (ν : w267866 L t → Y → ℝ≥0) : w180682 ν (⊥ : Submodule Ω Y) = 0 := by
  have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω Y))) := by rw [finrank_bot]; infer_instance
  simp [w180682, w907786, w094607, w745794 hA ht]

theorem w034456 {ν : w267866 L t → Y → ℝ≥0} {U U' : Submodule Ω Y} (h : w092911 ν U) (h' : U' ≤ U) : w092911 ν U' :=
  (hA.degree L Ω t ht Y Y Y).sub ν U U' h h'

theorem v871893 {ν : w267866 L t → Y → ℝ≥0} {ν' : w267866 L t → Y' → ℝ≥0} (f : Y →ₗ[Ω] Y') {U : Submodule Ω Y}
    (h : w092911 ν U) (h' : w092911 ν' (U.map f)) (hf : ∀ b, ∀ v ∈ U, ν' b (f v) ≤ ν b v) :
    w180682 ν U ≤ w180682 ν (U ⊓ LinearMap.ker f) + w180682 ν' (U.map f) := by
  have := (hA.degree L Ω t ht Y Y' Y).map_le ν ν' f U (fun _ => 1) h h' (fun _ => one_pos)
    (by simp only [w094607]; exact w702783) (by simpa using hf)
  simp only [w094607, w745794 hA ht] at this
  linarith

theorem w296584 {ν : w267866 L t → Y → ℝ≥0} {ν' : w267866 L t → Y' → ℝ≥0} (f : Y →ₗ[Ω] Y') {U : Submodule Ω Y}
    (h : w092911 ν U) (h' : w092911 ν' (U.map f)) (hf : ∀ b, ∀ v ∈ U, ν' b (f v) ≤ ν b v)
    (hi : ∀ v ∈ U, f v = 0 → v = 0) : w180682 ν U ≤ w180682 ν' (U.map f) := by
  have := v871893 hA ht f h h' hf
  rwa [(Submodule.eq_bot_iff (U ⊓ LinearMap.ker f)).mpr fun v w573381 => hi v w573381.1 w573381.2, w390442 hA ht, zero_add] at this

omit hA ht in
theorem v074912.v585129 {l : w267866 L t → ℝ≥0} (h : v074912 l) (b : w267866 L t) : 0 < l b := by
  obtain ⟨c, h0, e⟩ := h.1 b
  rw [← e]
  exact zero_lt_iff.mpr (by simpa using h0)

omit hA ht in
theorem w523857 {J : Type} [Fintype J] {l : J → w267866 L t → ℝ≥0} (h : ∀ j, v074912 (l j)) {b : w267866 L t} {z : J → Ω}
    {r : ℝ≥0} : v930599 l b z ≤ r ↔ ∀ j, b.1 (z j) ≤ l j b * r := by
  simp only [v930599, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  exact forall_congr' fun j => by rw [div_le_iff₀ ((h j).v585129 b), mul_comm]

end Degree

section w569116

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F] (hC : w325526)

theorem w221478 (P : w877358 Ω F) (n : ℤ) : v211053.v957260 (Finsupp.single P n) = n := by simp [v211053.v957260]

theorem w363373 (Z : Finset (w877358 Ω F)) : v211053.v957260 (∑ P ∈ Z, Finsupp.single P 1 : v211053 Ω F) = Z.card := by
  induction Z using Finset.induction_on with
  | empty => simp [v211053.v957260]
  | insert P Z h ih => rw [Finset.sum_insert h, v211053.w763942, ih, w221478, Finset.card_insert_of_notMem h]; omega

theorem w990008 (n : ℕ) (D : v211053 Ω F) : (n • D).v957260 = n * D.v957260 := by
  rw [← v211053.w276862, natCast_zsmul]

include hC

theorem v672245 {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : v964276 Ω (a * b) = v964276 Ω a + v964276 Ω b := by
  ext P
  rw [Finsupp.add_apply, v432712 hC.w907986 (mul_ne_zero ha hb), v432712 hC.w907986 ha,
    v432712 hC.w907986 hb, hC.w633397 Ω F P a b ha hb]

theorem w231587 {ι : Type} (s : Finset ι) {a : ι → F} (ha : ∀ i ∈ s, a i ≠ 0) :
    v964276 Ω (∏ i ∈ s, a i) = ∑ i ∈ s, v964276 Ω (a i) := by
  induction s using Finset.induction_on with
  | empty => ext P; simp [v432712 hC.w907986, P.v976526 hC.w633397]
  | insert i s hi ih =>
    have h' : ∀ j ∈ s, a j ≠ 0 := fun j hj => ha j (by simp [hj])
    rw [Finset.prod_insert hi, Finset.sum_insert hi, v672245 hC (ha i (by simp)) (Finset.prod_ne_zero_iff.mpr h'),
      ih h']

theorem w194022 {E : v211053 Ω F} {a : F} (ha : a ∈ w169090 Ω E) (P : w877358 Ω F) : P.v494659 0 (a * P.v901826 ^ E P) := by
  have h := P.w058150 hC.w633397 ((hC.w335429 Ω F E a).mp ha P) (m := E P) (b := P.v901826 ^ E P) (Or.inr (by
    rw [P.w674486 hC.w633397 (P.w211839 hC.w477299), P.w768506 hC.w477299, mul_one]))
  rwa [neg_add_cancel] at h

theorem w218599 {E E' : v211053 Ω F} {a a' : F} (ha : a ∈ w169090 Ω E) (ha' : a' ∈ w169090 Ω E') (P : w877358 Ω F) :
    P.val (a * a' * P.v901826 ^ (E + E') P) = P.val (a * P.v901826 ^ E P) * P.val (a' * P.v901826 ^ E' P) := by
  rw [← P.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (w194022 hC ha P) (w194022 hC ha' P), Finsupp.add_apply,
    zpow_add₀ (P.w211839 hC.w477299), mul_mul_mul_comm]

theorem v468098.card {L : Type} [Field L] [Algebra L Ω] {S : Finset F} {a : F} {Z : Finset (w877358 Ω F)} (h : v468098 L S a Z) :
    (Z.card : ℤ) = (w269440 Ω S).v957260 := by
  rw [← w363373, ← h.2.2, v211053.w763942, hC.w962636 Ω F a h.1, zero_add]

end w569116

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]
  [Algebra F K] {t : Ω} {x : K} {y : F} {B : v445937 K →ₗ[ℚ] v445937 K →ₗ[ℚ] ℝ} [IsAlgClosed K]

theorem w900565.v580090 (hB : w706670 L t x B) {D D' E E' : v445937 K} (h : w900565 L Ω D D') (h' : w900565 L Ω E E') :
    v580090 Ω y B D E = v580090 Ω y B D' E' := by rw [w657597.v580090, w657597.v580090, h.both hB h']

theorem w900565.v153280 (hB : w706670 L t x B) {D D' : v445937 K} (h : w900565 L Ω D D') : v153280 t y B D = v153280 t y B D' := by
  rw [w657597.v153280, w657597.v153280, w900565.rfl.v580090 hB h]

omit [IsAlgClosed K] in
theorem v061018.w118672 {N N' : v445937 K} {ν : w267866 L t → F → ℝ≥0} {U : Submodule Ω F} (h : v061018 (v532100 F N) ν U)
    (e : w694117 L Ω N N') : v061018 (v532100 F N') ν U :=
  ⟨h.1, fun b V hV φ hφ hn => by
    have := h.2 b V hV φ hφ hn
    simp only [v532100, Set.mem_setOf_eq] at this ⊢
    rwa [← e V hV.over]⟩

theorem v010796.w118672 (hB : w706670 L t x B) {N N' : v445937 K} (h : v010796 L t y B N) (e : w694117 L Ω N' N) : v010796 L t y B N' :=
  ⟨h.1.congr e, h.2.trans_eq (w900565.rfl.v580090 hB e.v957874).symm⟩

theorem Loc.v246168 {E : v445937 K → v211053 Ω F} {l : v445937 K → w877358 Ω F → w267866 L t → ℝ≥0} (h : Loc y B E l) {N A : v445937 K}
    (hN : v282432 L Ω F N) (hA : v282432 L Ω F A) (j : ℕ) :
    E (N + (j : ℚ) • A) = E N + j • E A ∧ l (N + (j : ℚ) • A) = l N * l A ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨h1, h2⟩ := h.add _ _ (N + ((j + 1 : ℕ) : ℚ) • A) (hN.add (hA.v246168 j)) hA fun V _ => by
      congr 1; push_cast; module
    rw [h1, h2, ih.1, ih.2, succ_nsmul, pow_succ, add_assoc, mul_assoc]
    exact ⟨rfl, rfl⟩

end w439130.w893729.w657597
