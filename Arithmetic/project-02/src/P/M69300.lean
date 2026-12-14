import P.M98742
import P.M51342

noncomputable section

namespace w439130.w893729.v024315.v232698

open Module w439130.w902588
open scoped Classical Matrix


variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F]

theorem w252195 (hC : w325526) (f : F) : {P : w877358 Ω F | ¬P.v494659 0 f}.Finite := by
  by_cases hf : f = 0
  · simp [hf, w877358.v494659]
  · exact (hC.w907986 Ω F f hf).subset fun P hP h0 => hP (Or.inr h0.ge)

omit [w030724 Ω F] in
theorem w557550 (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := by
  intro h
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem w496052 (hC : w325526) (P : w877358 Ω F) {z : F} (hz : P.v121985 z = 1) {i : ℤ} (hi : 1 ≤ i) :
    P.v010477 z i 1 = 0 := by
  have h := (hC.w368870 Ω F P z 1 0 0 (i + 1) (fun j => if j = 0 then 1 else 0) hz
    (P.w919951 0) (by omega) ?_).2 i (by simp; omega)
  · simpa [show i ≠ 0 by omega] using h
  · simp [apply_ite, ite_mul]
    omega

theorem w134406 (hC : w325526) (X : Frame Ω F) (P : w877358 Ω F) (hx : P.v494659 0 X.x) (hK : X.K P = 0) :
    P.v121985 (X.x - algebraMap Ω F (P.val X.x)) = 1 := by
  set z' := X.x - algebraMap Ω F (P.val X.x) with hz'
  have w333658 : z' ≠ 0 := sub_ne_zero.2 (w557550 X _)
  have h1 : 1 ≤ P.v121985 z' := (P.w424189 hC hx).resolve_left w333658
  by_contra w713276
  have hz : P.v121985 P.v901826 = 1 := P.w768506 hC.w477299
  obtain ⟨w853493, w845572⟩ := X.w992032 hC.w041664 hC.w348956 hC.w302471 hC.w381394 P hz
  have hDz : P.v121985 (X.D P.v901826) = 0 := by omega
  obtain ⟨-, w354342⟩ := hC.w078483 Ω F P P.v901826 (X.D.restrictScalars ℤ) 0 hz (fun c => by simp)
  have e := w354342 z' (P.v121985 z' - 1)
  have hD1 : (X.D.restrictScalars ℤ) z' = 1 := by simp [z', X.hD]
  rw [hD1, w496052 hC P hz (by omega)] at e
  simp only [Derivation.coe_restrictScalars, hDz, Derivation.zero_apply, zero_add] at e
  have hI : Finset.Icc (0 : ℤ) (P.v121985 z' - 1 + 1 - P.v121985 z') = {0} := by
    rw [show P.v121985 z' - 1 + 1 - P.v121985 z' = 0 by ring]
    rfl
  rw [hI, Finset.sum_singleton] at e
  have c1 := (hC.w604795 Ω F P P.v901826 (X.D P.v901826) hz w853493).2
  have c2 := (hC.w604795 Ω F P P.v901826 z' hz w333658).2
  rw [hDz] at c1
  have w915672 : ((P.v121985 z' - 1 - 0 + 1 : ℤ) : Ω) ≠ 0 := by
    have := w030724.w734117 (k := Ω) (F := F)
    rw [show P.v121985 z' - 1 - 0 + 1 = P.v121985 z' by ring]
    exact_mod_cast (show P.v121985 z' ≠ 0 by omega)
  rw [show P.v121985 z' - 1 - 0 + 1 = P.v121985 z' by ring] at e w915672
  exact mul_ne_zero (mul_ne_zero c1 w915672) c2 e.symm

theorem w982464 (hC : w325526) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : w076961 d a) : ∃ B : Finset (w877358 Ω F), ∀ P, P ∉ B → P.v494659 0 (a P.v901826) := by
  refine ⟨(w252195 hC X.x).toFinset ∪ (w252195 hC (a X.x)).toFinset ∪ X.K.support, fun P hP => ?_⟩
  simp only [Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.mem_support_iff, not_or,
    not_not] at hP
  obtain ⟨⟨hx, hax⟩, hK⟩ := hP
  have hz := w134406 hC X P hx hK
  obtain ⟨w028350, -⟩ := hC.w078483 Ω F P _ a d hz ha
  have hmem : a (X.x - algebraMap Ω F (P.val X.x)) ∈ P.R := by
    rw [map_sub, ha, hC.w130204]
    exact P.w305260 hC.w633397 hC.w252861 hax (P.w133803 hC.w041664 _)
  have w484628 : P.v901826 ∈ P.R :=
    (hC.w130204 Ω F P _).2 (Or.inr (by rw [P.w768506 hC.w477299]; omega))
  exact (hC.w130204 Ω F P _).1 (w028350.2 hmem _ w484628)


def w937517 (hC : w325526) (X : Frame Ω F) (P : w877358 Ω F) : F →ₗ[Ω] Ω where
  toFun := X.v163401 P
  map_add' f g := (hC.w848692 Ω F X P f g 0).1
  map_smul' c f := by
    rw [Algebra.smul_def, (hC.w848692 Ω F X P f 0 c).2, smul_eq_mul, RingHom.id_apply]

theorem w914846 (hC : w325526) (X : Frame Ω F) (P : w877358 Ω F) (f : F) : w937517 hC X P f = X.v163401 P f :=
  rfl

def v908891 (hC : w325526) (X : Frame Ω F) (S : Finset (w877358 Ω F)) : F →ₗ[Ω] Dual Ω (X.R 2 0) :=
  LinearMap.mk₂ Ω (fun h (q : X.R 2 0) => ∑ P ∈ S, w937517 hC X P (h * q))
    (fun h h' q => by simp [add_mul, Finset.sum_add_distrib])
    (fun c h q => by simp [Finset.mul_sum])
    (fun h q q' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c h q => by simp [Finset.mul_sum])

theorem w080302 (hC : w325526) (X : Frame Ω F) (S : Finset (w877358 Ω F)) (h : F) (q : X.R 2 0) :
    v908891 hC X S h q = ∑ P ∈ S, X.v163401 P (h * q) :=
  rfl

theorem w020249 (hC : w325526) (X : Frame Ω F) (P : w877358 Ω F) {u : F} (hu : P.v494659 0 u) :
    P.v494659 (X.K P) (u / X.D P.v901826) := by
  obtain ⟨hD0, hK⟩ := X.w992032 hC.w041664 hC.w348956 hC.w302471 hC.w381394 P (P.w768506 hC.w477299)
  have hi : P.v494659 (X.K P) (X.D P.v901826)⁻¹ := Or.inr (by rw [P.w926864 hC.w633397 hD0]; omega)
  simpa [div_eq_mul_inv] using P.w058150 hC.w633397 hu hi

theorem w771430 (hC : w325526) (X : Frame Ω F) (S : Finset (w877358 Ω F)) {P : w877358 Ω F} (hP : P ∈ S)
    {q : F} (hq : q ≠ 0) : ∃ h, ∑ Q ∈ S, X.v163401 Q (h * q) ≠ 0 := by
  have hM := hC.w633397
  set z := P.v901826
  have hz : P.v121985 z = 1 := P.w768506 hC.w477299
  have w333658 : z ≠ 0 := P.w211839 hC.w477299
  obtain ⟨hD0, hK⟩ := X.w992032 hC.w041664 hC.w348956 hC.w302471 hC.w381394 P hz
  set m : ℤ := -X.K P - 1 - P.v121985 q
  obtain ⟨h, hh⟩ := hC.w160688 Ω F S (fun Q => if Q = P then z ^ m else 0)
    (fun Q => if Q = P then m + 1 else -X.K Q - Q.v121985 q)
  refine ⟨h, ?_⟩
  have w271268 : z ^ m ≠ 0 := zpow_ne_zero _ w333658
  have w172296 : P.v121985 (z ^ m) = m := by rw [P.w674486 hM w333658, hz, mul_one]
  have w002306 : P.v121985 h = m := by
    have e := hh P hP
    simp only [ite_true] at e
    have hsum : z ^ m + (h - z ^ m) = h := by ring
    rcases e with e | e
    · rw [sub_eq_zero] at e
      rw [e, w172296]
    · rw [← hsum, P.w762136 hC w271268 (by omega), w172296]
  have w767044 : h ≠ 0 := by
    intro e
    rw [e, w877358.v511322] at w002306
    rcases hh P hP with e' | e'
    · simp only [ite_true, e, zero_sub, neg_eq_zero] at e'
      exact w271268 e'
    · simp only [ite_true, e, zero_sub, P.v755959 hM, w172296] at e'
      omega
  rw [Finset.sum_eq_single P]
  · have hg : P.v494659 (-X.K P - 1) (h * q) := Or.inr (by rw [hM Ω F P h q w767044 hq, w002306]; omega)
    rw [hC.w359461 Ω F X P z (h * q) hz hg]
    have w713276 : h * q * z / X.D z ≠ 0 := by
      simp [w767044, hq, w333658, hD0]
    have w472461 : P.v121985 (h * q * z / X.D z) = 0 := by
      rw [P.w620740 hM (by simp [w767044, hq, w333658]) hD0, hM Ω F P _ _ (mul_ne_zero w767044 hq) w333658,
        hM Ω F P h q w767044 hq, w002306, hz]
      omega
    exact (P.v385516 hC w713276 (Or.inr w472461.ge)).2 w472461
  · intro Q hQ hQP
    apply hC.w921809 Ω F X Q
    have e := hh Q hQ
    simp only [hQP, ite_false, sub_zero] at e
    have := Q.w058150 hM e (Or.inr le_rfl : Q.v494659 (Q.v121985 q) q)
    exact Q.w826404 (le_of_eq (by ring)) this
  · intro h'
    exact absurd hP h'

theorem w162238 (hC : w325526) (X : Frame Ω F) [FiniteDimensional Ω (X.R 2 0)] (S : Finset (w877358 Ω F))
    {P : w877358 Ω F} (hP : P ∈ S) : LinearMap.range (v908891 hC X S) = ⊤ := by
  have hW : (LinearMap.range (v908891 hC X S)).dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    rw [Submodule.mem_dualCoannihilator] at hq
    rw [Submodule.mem_bot]
    by_contra h0
    obtain ⟨h, hh⟩ := w771430 hC X S hP (q := (q : F)) (by simpa using h0)
    exact hh (hq _ ⟨h, rfl⟩)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range (v908891 hC X S)), hW,
    Submodule.dualAnnihilator_bot]

end w439130.w893729.v024315.v232698

namespace w439130.w893729.v024315

open Module w439130.w902588 v232698
open scoped Classical Matrix

theorem w264464 : w724279 := by
  intro k w265582 L Ω F _ _ _ _ _ _ t hB hg C r ξ d a w110546 w718289 hlift w099518
  have hC : w325526 := k.w482450
  have hM := hC.w633397
  set X := C.X with hX
  have : FiniteDimensional Ω (X.R 2 0) := hC.w581873 Ω F _
  set bas := Module.finBasis Ω (X.R 2 0)
  set η : Fin (finrank Ω (X.R 2 0)) → F := fun j => (bas j : F) with hη
  obtain ⟨-, θ, hθ, -⟩ := k.pairing Ω F X
  set κ : Fin (finrank Ω (X.R 2 0)) → Ω := fun j => w076561 X a (η j) with hκ
  have w315482 : ∀ j, κ j = θ d (bas j) := fun j => hθ d a hlift (bas j)
  set S := (w252195 (Ω := Ω) hC X.x).toFinset with w677583
  have hS : ∀ P : w877358 Ω F, P ∈ S ↔ X.x ∉ P.R := fun P => by
    rw [w677583, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hC.w130204]
  obtain ⟨P₀, hP₀⟩ : ∃ P, P ∈ S := by
    by_contra h
    push Not at h
    obtain ⟨c, hc⟩ := hC.w596665 Ω F X.x fun P => by
      have := h P
      rwa [hS, not_not, hC.w130204] at this
    exact w557550 X c hc
  have w721131 : ∀ i, ∃ h, v908891 hC X S h = bas.coord i := fun i => by
    have : bas.coord i ∈ LinearMap.range (v908891 hC X S) := by
      rw [w162238 hC X S hP₀]
      exact Submodule.mem_top
    exact this
  choose h hh using w721131
  obtain ⟨B, w421561⟩ := w982464 hC X hlift
  set T := S ∪ B with hT
  set w152601 : ValuationSubring F → Fin (finrank Ω (X.R 2 0)) → F := fun V j => if X.x ∈ V then 0 else h j
    with w611584
  set g : w877358 Ω F → F := fun P => a P.v901826 / X.D P.v901826 - ∑ j, κ j • w152601 P.R j with hg'
  have w579418 : ∀ P j, P ∉ S → w152601 P.R j = 0 := fun P j hP => by
    rw [hS, not_not] at hP
    simp [w152601, hP]
  have hon : ∀ P j, P ∈ S → w152601 P.R j = h j := fun P j hP => by
    rw [hS] at hP
    simp [w152601, hP]
  have w637352 : ∀ q ∈ X.R 1 (-(-X.K)), ∑ P ∈ T, X.v163401 P (g P * q) = 0 := by
    intro q hq
    have hR : X.R 1 (-(-X.K)) = X.R 2 0 := by
      simp only [Frame.R]
      congr 1
      abel
    rw [hR] at hq
    set q' : X.R 2 0 := ⟨q, hq⟩
    have w937401 : ∀ P : w877358 Ω F, P.v494659 (-(2 * X.K P)) q := fun P => by
      have := (hC.w335429 Ω F _ q).1 hq P
      simpa using this
    have hsplit : ∀ P, X.v163401 P (g P * q) = X.v163401 P (q * a P.v901826 / X.D P.v901826) -
        ∑ j, κ j * X.v163401 P (w152601 P.R j * q) := fun P => by
      rw [← w914846 hC, ← w914846 hC]
      have : g P * q = q * a P.v901826 / X.D P.v901826 - ∑ j, κ j • (w152601 P.R j * q) := by
        simp only [g, sub_mul, Finset.sum_mul, smul_mul_assoc]
        ring
      rw [this, map_sub, map_sum]
      simp [w914846]
    simp only [hsplit, Finset.sum_sub_distrib]
    have hA : ∑ P ∈ T, X.v163401 P (q * a P.v901826 / X.D P.v901826) = w076561 X a q := by
      rw [w076561, finsum_eq_sum_of_support_subset _ (s := T)]
      intro P hP
      by_contra w790002
      apply hP
      apply hC.w921809 Ω F X P
      have h1 := P.w058150 hM (w937401 P) (w020249 hC X P (w421561 P fun hb => w790002 (Finset.mem_union_right _ hb)))
      rw [mul_div_assoc]
      exact P.w826404 (le_of_eq (by ring)) h1
    have hB' : ∑ P ∈ T, ∑ j, κ j * X.v163401 P (w152601 P.R j * q) = ∑ j, κ j * bas.repr q' j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [← Finset.sum_subset (Finset.subset_union_left (s₂ := B)) fun P _ hP => by
        rw [w579418 P j hP, zero_mul, ← w914846 hC, map_zero]]
      rw [Finset.sum_congr rfl fun P hP => by rw [hon P j hP]]
      rw [← Module.Basis.coord_apply, ← hh j, w080302]
    rw [hA, hB', show (q : F) = (q' : F) from rfl, hθ d a hlift q']
    have e1 : θ d q' = ∑ j, bas.repr q' j * κ j := by
      conv_lhs => rw [← bas.sum_repr q']
      simp only [map_sum, map_smul, smul_eq_mul, ← w315482]
    rw [e1, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨f, w860469, w820976⟩ := (hC.w055158 Ω F X (-X.K) T g).2 w637352
  set a' : Derivation ℤ F F := a - f • X.D.restrictScalars ℤ with ha'
  have hlift' : w076961 d a' := fun c => by simp [a', hlift c]
  have hκ' : ∀ q : X.R 2 0, w076561 X a' q = w076561 X a q := fun q => by rw [hθ d a' hlift', hθ d a hlift]
  obtain ⟨k₀, hk₀⟩ := w265582.w945019 L Ω t hB F (C.ν 3) (C.X.R 3 0) (k.w614348 L Ω F t hB hg C 3 (by norm_num)).1
  obtain ⟨A, hA⟩ := hk₀ k₀ le_rfl
  refine ⟨finrank Ω (X.R 2 0), ⟨X, a', h, κ, fun i j => ξ i (η j), A, k₀⟩, η, rfl,
    ⟨?_, ?_, ?_, ⟨d, w110546, w718289, hlift'⟩, fun j => (hκ' (bas j)).symm, ?_, fun _ _ => rfl, hA⟩, ?_⟩
  ·
    have : Set.range η = (X.R 2 0).subtype '' Set.range bas := Set.range_comp _ _
    rw [this, Submodule.span_image, bas.span_eq, Submodule.map_top, Submodule.range_subtype]
  · exact bas.linearIndependent.map' (X.R 2 0).subtype (Submodule.ker_subtype _)
  ·
    intro i j
    show ∑ᶠ y : w877358 Ω F, X.v163401 y (w152601 y.R i * η j) = _
    rw [finsum_eq_sum_of_support_subset _ (s := S)]
    · rw [Finset.sum_congr rfl fun P hP => by rw [hon P i hP], ← w080302 hC X S (h i) (bas j), hh i,
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      simp [eq_comm]
    · intro P hP
      by_contra w572634
      apply hP
      simp [w579418 P i w572634, ← w914846 hC]
  ·
    intro y
    obtain ⟨hD0, -⟩ := X.w992032 hC.w041664 hC.w348956 hC.w302471 hC.w381394 y (y.w768506 hC.w477299)
    have he : a' y.v901826 / X.D y.v901826 - ∑ j, κ j • (if X.x ∈ y.R then 0 else h j) = g y - f := by
      simp only [a', g, w152601, Derivation.coe_sub, Pi.sub_apply, Derivation.coe_smul, Pi.smul_apply,
        Derivation.coe_restrictScalars, smul_eq_mul]
      field_simp
      ring
    show y.v494659 (X.K y) (a' y.v901826 / X.D y.v901826 - ∑ j, κ j • (if X.x ∈ y.R then 0 else h j))
    rw [he]
    by_cases hy : y ∈ T
    · have := y.w621548 hM (w860469 y hy)
      simpa using this
    · have hyS : y ∉ S := fun h' => hy (Finset.mem_union_left _ h')
      have w310462 : y ∉ B := fun h' => hy (Finset.mem_union_right _ h')
      have hgy : g y = a y.v901826 / X.D y.v901826 := by simp [g, w579418 y _ hyS]
      have hf := w820976 y hy
      simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg] at hf
      rw [hgy]
      exact y.w305260 hM hC.w252861 (w020249 hC X y (w421561 y w310462)) hf
  ·
    intro v w573381
    set q' : X.R 2 0 := ∑ j, v j • bas j
    have hξ : ∀ i, ξ i (q' : F) = 0 := fun i => by
      have e := congrFun w573381 i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at e
      rw [← e]
      simp only [q', Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, smul_eq_mul, η]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have e := w099518 (q' : F) q'.2 hξ
    rw [hθ d a hlift q'] at e
    simp only [q', map_sum, map_smul, smul_eq_mul, ← w315482] at e
    show ∑ j, κ j * v j = 0
    rw [← e]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

end w439130.w893729.v024315
