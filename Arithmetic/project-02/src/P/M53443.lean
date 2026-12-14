import P.M03498
import P.M92955

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace w321415

section
variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F] (hC : w325526)
include hC

theorem w187840 {E : v211053 Ω F} {a : F} (ha0 : a ≠ 0) (P : w877358 Ω F) :
    P.v121985 (a * P.v901826 ^ E P) = P.v121985 a + E P := by
  rw [hC.w633397 Ω F P _ _ ha0 (zpow_ne_zero _ (P.w211839 hC.w477299)),
    P.w674486 hC.w633397 (P.w211839 hC.w477299), P.w768506 hC.w477299, mul_one]

theorem v479103 {E : v211053 Ω F} {a : F} (ha : a ∈ w169090 Ω E) (ha0 : a ≠ 0) (P : w877358 Ω F) :
    0 ≤ P.v121985 a + E P := by
  have h := w194022 hC ha P
  rwa [P.w428718 (mul_ne_zero ha0 (zpow_ne_zero _ (P.w211839 hC.w477299))),
    w187840 hC ha0] at h

theorem v935271 {E : v211053 Ω F} {a : F} (ha : a ∈ w169090 Ω E) (ha0 : a ≠ 0) (P : w877358 Ω F) :
    P.val (a * P.v901826 ^ E P) = 0 ↔ P.v121985 a + E P ≠ 0 := by
  have hy : a * P.v901826 ^ E P ≠ 0 :=
    mul_ne_zero ha0 (zpow_ne_zero _ (P.w211839 hC.w477299))
  have h0 := v479103 hC ha ha0 P
  constructor
  · intro h
    have h1 := P.w086193 hC.w701526 (w194022 hC ha P)
    rw [h, map_zero, sub_zero, P.w428718 hy, w187840 hC ha0] at h1
    omega
  · intro h
    apply P.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526
    rw [map_zero, sub_zero, P.w428718 hy, w187840 hC ha0]
    omega

theorem v767216 (P : w877358 Ω F) : P.val (0 : F) = 0 := by
  simpa using P.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (0 : Ω)

theorem v082918 {ι : Type} (s : Finset ι) (c : ι → Ω) (f : ι → F) (P : w877358 Ω F)
    (hf : ∀ i ∈ s, P.v494659 0 (f i)) :
    P.v494659 0 (∑ i ∈ s, algebraMap Ω F (c i) * f i) ∧
      P.val (∑ i ∈ s, algebraMap Ω F (c i) * f i) = ∑ i ∈ s, c i * P.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using P.w919951 0, by simpa using v767216 hC P⟩
  | insert j s hj ih =>
    obtain ⟨hg, w573381⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have w316654 := hf j (Finset.mem_insert_self j s)
    have hm : P.v494659 0 (algebraMap Ω F (c j) * f j) := by
      simpa using P.w058150 hC.w633397 (P.w133803 hC.w041664 (c j)) w316654
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    refine ⟨hC.w252861 Ω F P 0 _ _ hm hg, ?_⟩
    rw [P.v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526 hm hg, w573381,
      P.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (P.w133803 hC.w041664 (c j)) w316654,
      P.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526]

theorem v426801 {E : v211053 Ω F} {a : F} (ha : a ∈ w169090 Ω E) (ha0 : a ≠ 0) (P : w877358 Ω F) :
    P ∈ (v964276 Ω a + E).support ↔ P.val (a * P.v901826 ^ E P) = 0 := by
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, v432712 hC.w907986 ha0,
    v935271 hC ha ha0]

end

section
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F]

variable (Ω) in
def v248192 (S : Finset F) (l : S → L) : F := ∑ i : S, w220534 Ω (l i) * (i : F)

def v821038 (S : Finset F) (P : w877358 Ω F) (i : S) : Ω := P.val ((i : F) * P.v901826 ^ w269440 Ω S P)

omit [w030724 Ω F] in
theorem w005155 {S : Finset F} (hS : ∀ s ∈ S, s ∈ w169090 Ω (w269440 Ω S)) (l : S → L) :
    v248192 Ω S l ∈ w169090 Ω (w269440 Ω S) := by
  refine Submodule.sum_mem _ fun i _ => ?_
  show algebraMap Ω F (algebraMap L Ω (l i)) * (i : F) ∈ w169090 Ω (w269440 Ω S)
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (hS i i.2)

theorem w168609 (hC : w325526) {S : Finset F} (hS : ∀ s ∈ S, s ∈ w169090 Ω (w269440 Ω S)) (l : S → L)
    (P : w877358 Ω F) :
    P.val (v248192 Ω S l * P.v901826 ^ w269440 Ω S P) = ∑ i, algebraMap L Ω (l i) * v821038 S P i := by
  simp only [v248192, Finset.sum_mul, mul_assoc]
  exact (v082918 hC Finset.univ (fun i => algebraMap L Ω (l i))
    (fun i : S => (i : F) * P.v901826 ^ w269440 Ω S P) P fun i _ => w194022 hC (hS i i.2) P).2

omit [w030724 Ω F] in
theorem w175212 {S : Finset F} (P : w877358 Ω F) (h : w269440 Ω S P = -low (fun s : S => (s : F)) P)
    (b : Valuation Ω ℝ≥0) :
    v807956 (fun s : S => (s : F)) P b = Finset.univ.sup fun i => b (v821038 S P i) := by
  simp only [v807956, v821038, h, zpow_neg, div_eq_mul_inv]

end

end w321415

theorem w321415 : w873087 := by
  intro hB hAv w649543 L Ω K _ _ _ _ _ t x hL hx F _ _ _ _ _ S hS w795580 Q hQ
  have hC := hB.1
  obtain ⟨w147088, -, w161208⟩ := w649543 Ω F
  obtain ⟨hmem, -, w672845⟩ := w147088 S hS
  obtain ⟨hA1, hA2, w427030⟩ := hAv L Ω t hL S
  have := hL.w861047
  have w619250 : ∀ P : w877358 Ω F, w321415.v821038 S P ≠ 0 := by
    intro P h
    obtain ⟨-, s, hs, hs0, w472461⟩ := w672845 P
    exact (w321415.v935271 hC (hmem s hs) hs0 P).mp (congrFun h ⟨s, hs⟩) (by omega)
  obtain ⟨z0, w333658, w353545⟩ := hA2 F (fun i : S => (i : F)) hS.v164908
  obtain ⟨w702372, w308160⟩ := hA1 (insert z0 Q) (by
    rw [Finset.mem_insert, not_or]; exact ⟨fun h => w333658 h.symm, hQ⟩)
  have hs0 : w321415.v248192 Ω S w702372 ≠ 0 := by
    have := w353545 w702372 (w308160 z0 (Finset.mem_insert_self _ _))
    simp only [Algebra.smul_def] at this
    exact this
  have w562358 := w321415.w005155 hmem w702372
  have w019127 := w321415.v426801 hC w562358 hs0
  obtain ⟨w260135, hP2⟩ : (v964276 Ω (w321415.v248192 Ω S w702372) + w269440 Ω S).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    intro h
    have h1 := congrArg v211053.v957260 h
    have h0 : v211053.v957260 (0 : v211053 Ω F) = 0 := by simp [v211053.v957260]
    rw [v211053.w763942, hC.w962636 Ω F _ hs0, h0] at h1
    omega
  have := hC.w807625 Ω F
  obtain ⟨w047994, hP1⟩ := Infinite.exists_notMem_finset (v964276 Ω (w321415.v248192 Ω S w702372) + w269440 Ω S).support
  have w530338 : ∑ i, algebraMap L Ω (w702372 i) * w321415.v821038 S w047994 i ≠ 0 := by
    rw [← w321415.w168609 hC hmem w702372 w047994]
    exact fun h => hP1 ((w019127 w047994).mpr h)
  obtain ⟨-, w413276, w586426, w146387⟩ := w427030 (w321415.v821038 S w047994) w702372 w530338
  have hz : ∀ P : w877358 Ω F, ∃ z : S → L, z ≠ 0 ∧ ∀ l : S → L, l ⬝ᵥ z ≠ 0 →
      ∑ i, algebraMap L Ω (l i) • w321415.v821038 S P i ≠ 0 := fun P => hA2 Ω (w321415.v821038 S P) (w619250 P)
  choose w733844 w761483 hzf using hz
  obtain ⟨l1, w239942⟩ := hA1 (w413276 ∪ (v964276 Ω (w321415.v248192 Ω S w702372) + w269440 Ω S).support.image w733844) (by
    rw [Finset.mem_union, not_or, Finset.mem_image]
    exact ⟨w586426, fun ⟨P, _, h⟩ => w761483 P h⟩)
  have hV1 : ∀ P ∈ (v964276 Ω (w321415.v248192 Ω S w702372) + w269440 Ω S).support,
      ∑ i, algebraMap L Ω (l1 i) * w321415.v821038 S P i ≠ 0 := fun P hP => by
    have := hzf P l1 (w239942 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem w733844 hP)))
    simpa only [smul_eq_mul] using this
  have w525413 := hV1 w260135 hP2
  have hp2 := (w427030 (w321415.v821038 S w260135) l1 w525413).1
  have w821773 := w146387 l1 (fun z hz => w239942 z (Finset.mem_union_left _ hz)) _ hp2
  have w017804 := w321415.w005155 hmem l1
  have hs1 : w321415.v248192 Ω S l1 ≠ 0 := fun h => w525413 (by
    rw [← w321415.w168609 hC hmem l1 w260135, h, zero_mul, w321415.v767216 hC])
  have w248070 : w345138 Ω [-w321415.v248192 Ω S w702372 / w321415.v248192 Ω S l1] := by
    intro v w573381 e he
    rw [List.mem_singleton] at w573381
    subst w573381
    have h1 : w321415.v248192 Ω S w702372 = algebraMap Ω F (-e) * w321415.v248192 Ω S l1 := by
      rw [map_neg, ← he, neg_div, neg_neg, div_mul_cancel₀ _ hs1]
    have h2 := (w019127 w260135).mp hP2
    rw [h1, mul_assoc, w260135.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526
      (w260135.w133803 hC.w041664 _) (w194022 hC w017804 w260135),
      w260135.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526, w321415.w168609 hC hmem l1 w260135] at h2
    rcases mul_eq_zero.mp h2 with h3 | h3
    · rw [neg_eq_zero.mp h3, map_zero, div_eq_zero_iff] at he
      rcases he with h4 | h4
      · exact hs0 (neg_eq_zero.mp h4)
      · exact hs1 h4
    · exact w525413 h3
  have w652731 := Set.Finite.preimage (f := algebraMap L Ω)
    (fun _ _ _ _ h => (algebraMap L Ω).injective h) (w161208 _ w248070).1
  have hfin := ((w821773.union w652731).union
    (Q.image fun z => -(w702372 ⬝ᵥ z) / (l1 ⬝ᵥ z)).finite_toSet).union (Set.finite_singleton 0)
  obtain ⟨c, hc⟩ := hfin.exists_notMem
  simp only [Set.mem_union, not_or, Set.mem_singleton_iff] at hc
  obtain ⟨⟨⟨w754203, w598057⟩, w645461⟩, hc0⟩ := hc
  have hsplit : ∀ P : w877358 Ω F,
      P.val (w321415.v248192 Ω S (fun i => w702372 i + c * l1 i) * P.v901826 ^ w269440 Ω S P) =
        P.val (w321415.v248192 Ω S w702372 * P.v901826 ^ w269440 Ω S P) +
          algebraMap L Ω c * P.val (w321415.v248192 Ω S l1 * P.v901826 ^ w269440 Ω S P) := by
    intro P
    simp only [w321415.w168609 hC hmem, map_add, map_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  have hsum : w321415.v248192 Ω S (fun i => w702372 i + c * l1 i) =
      w321415.v248192 Ω S w702372 + algebraMap Ω F (algebraMap L Ω c) * w321415.v248192 Ω S l1 := by
    simp only [w321415.v248192, w220534, map_add, map_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  have ha0 : w321415.v248192 Ω S (fun i => w702372 i + c * l1 i) ≠ 0 := by
    intro h
    have h1 := hsplit w260135
    rw [h, zero_mul, w321415.v767216 hC, (w019127 w260135).mp hP2, zero_add,
      w321415.w168609 hC hmem l1 w260135] at h1
    exact mul_ne_zero ((map_ne_zero _).mpr hc0) w525413 h1.symm
  have ham := w321415.w005155 hmem (fun i => w702372 i + c * l1 i)
  refine ⟨fun i => w702372 i + c * l1 i, w321415.v248192 Ω S (fun i => w702372 i + c * l1 i),
    (v964276 Ω (w321415.v248192 Ω S (fun i => w702372 i + c * l1 i)) + w269440 Ω S).support, ?_, rfl, ?_, ?_⟩
  ·
    intro z hz h
    have w303175 : (fun i => w702372 i + c * l1 i) ⬝ᵥ z = w702372 ⬝ᵥ z + c * (l1 ⬝ᵥ z) := by
      simp only [dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [w303175] at h
    have h0 := w308160 z (Finset.mem_insert_of_mem hz)
    by_cases h1 : l1 ⬝ᵥ z = 0
    · rw [h1, mul_zero, add_zero] at h
      exact h0 h
    · apply w645461
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨z, hz, ?_⟩
      rw [div_eq_iff h1]
      linear_combination -h
  ·
    refine ⟨ha0, ⟨_, rfl⟩, ?_⟩
    ext P
    have w734129 : (v964276 Ω (w321415.v248192 Ω S (fun i => w702372 i + c * l1 i)) + w269440 Ω S) P =
        P.v121985 (w321415.v248192 Ω S (fun i => w702372 i + c * l1 i)) + w269440 Ω S P := by
      rw [Finsupp.add_apply, v432712 hC.w907986 ha0]
    have hn := w321415.v479103 hC ham ha0 P
    have hle : P.v121985 (w321415.v248192 Ω S (fun i => w702372 i + c * l1 i)) + w269440 Ω S P ≤ 1 := by
      by_contra hgt
      by_cases h1 : P.val (w321415.v248192 Ω S l1 * P.v901826 ^ w269440 Ω S P) = 0
      · have hP : P ∉ (v964276 Ω (w321415.v248192 Ω S w702372) + w269440 Ω S).support := fun hP =>
          hV1 P hP (by rw [← w321415.w168609 hC hmem l1 P]; exact h1)
        have h0 : P.val (w321415.v248192 Ω S w702372 * P.v901826 ^ w269440 Ω S P) ≠ 0 := fun h =>
          hP ((w019127 P).mpr h)
        have h2 := hsplit P
        rw [h1, mul_zero, add_zero] at h2
        have h3 := (w321415.v935271 hC ham ha0 P).mpr (by omega)
        rw [h2] at h3
        exact h0 h3
      · have w839340 : P.v121985 (w321415.v248192 Ω S l1) + w269440 Ω S P = 0 := by
          by_contra h
          exact h1 ((w321415.v935271 hC w017804 hs1 P).mpr h)
        have hdc : w321415.v248192 Ω S l1 * (w321415.v248192 Ω S w702372 / w321415.v248192 Ω S l1) =
            w321415.v248192 Ω S w702372 := mul_div_cancel₀ _ hs1
        have hu : w321415.v248192 Ω S (fun i => w702372 i + c * l1 i) = -w321415.v248192 Ω S l1 *
            (-w321415.v248192 Ω S w702372 / w321415.v248192 Ω S l1 - algebraMap Ω F (algebraMap L Ω c)) := by
          rw [hsum]
          linear_combination -hdc
        have w713276 : -w321415.v248192 Ω S w702372 / w321415.v248192 Ω S l1 -
            algebraMap Ω F (algebraMap L Ω c) ≠ 0 := by
          intro h
          rw [h, mul_zero] at hu
          exact ha0 hu
        have h4 := hC.w633397 Ω F P _ _ (neg_ne_zero.mpr hs1) w713276
        rw [← hu, P.v755959 hC.w633397] at h4
        apply w598057
        show ∃ P : w877358 Ω F, 2 ≤ P.v121985 (-w321415.v248192 Ω S w702372 / w321415.v248192 Ω S l1 -
          algebraMap Ω F (algebraMap L Ω c))
        exact ⟨P, by omega⟩
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', Finsupp.mem_support_iff]
    rw [w734129]
    split_ifs <;> omega
  ·
    intro b
    by_cases hb : b.1 (∑ i, algebraMap L Ω (l1 i) * w321415.v821038 S w260135 i) =
        Finset.univ.sup fun i => b.1 (w321415.v821038 S w260135 i)
    · refine ⟨w260135, ?_⟩
      rw [hsplit, (w019127 w260135).mp hP2, zero_add, w321415.w168609 hC hmem l1 w260135, map_mul, b.2.1 c hc0,
        one_mul, hb, w321415.w175212 w260135 (w672845 w260135).1]
    · refine ⟨w047994, ?_⟩
      rw [w321415.w168609 hC hmem _ w047994, w321415.w175212 w047994 (w672845 w047994).1]
      by_contra h
      exact w754203 ⟨b, hb, h⟩

end w439130.w893729.w657597
