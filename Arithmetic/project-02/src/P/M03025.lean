import P.M14858
import P.M54676
import P.M32220

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace w039223

variable {L K : Type} [Field L] [Field K] [Algebra L K] [w030724 L K]

theorem w396874 (φ : K ≃ₐ[L] K) (P : w877358 L K) (x : K) : x ∈ (v089970 φ P).R ↔ φ.symm x ∈ P.R := Iff.rfl

theorem w963817 (φ ψ : K ≃ₐ[L] K) (P : w877358 L K) : v089970 (φ * ψ) P = v089970 φ (v089970 ψ P) := by
  apply w877358.w906786
  ext x
  rw [w396874, w396874, w396874]
  have : (φ * ψ).symm x = ψ.symm (φ.symm x) := by
    apply (φ * ψ).injective
    simp [AlgEquiv.mul_apply]
  rw [this]

theorem v834731 (P : w877358 L K) : v089970 1 P = P := by
  apply w877358.w906786
  ext x
  rw [w396874]
  have : (1 : K ≃ₐ[L] K).symm x = x := by
    apply (1 : K ≃ₐ[L] K).injective
    simp
  rw [this]

theorem w000423 (φ : K ≃ₐ[L] K) (n : ℕ) : v089970 (φ ^ n) = (v089970 φ)^[n] := by
  induction n with
  | zero => funext P; simp only [pow_zero, Function.iterate_zero, id_eq]; exact v834731 P
  | succ n ih => funext P; rw [pow_succ, w963817, ih, Function.iterate_succ_apply]

theorem v754893 (φ : K ≃ₐ[L] K) : Function.Bijective (v089970 φ) :=
  Function.bijective_iff_has_inverse.2 ⟨v089970 φ⁻¹, fun P => by rw [← w963817, inv_mul_cancel, v834731],
    fun P => by rw [← w963817, mul_inv_cancel, v834731]⟩

theorem w213174 (φ : K ≃ₐ[L] K) (hφ : IsOfFinOrder φ) (P : w877358 L K) :
    0 < w443008 φ P ∧ w443008 φ P ∣ orderOf φ := by
  have hp : Function.IsPeriodicPt (v089970 φ) (orderOf φ) P := by
    show (v089970 φ)^[orderOf φ] P = P
    rw [← w000423, pow_orderOf_eq_one, v834731]
  exact ⟨hp.minimalPeriod_pos hφ.orderOf_pos, hp.minimalPeriod_dvd⟩

theorem w875580 (X : Frame L K) (φ : K ≃ₐ[L] K) (q : K) : pull X φ q = φ q * X.D (φ X.x) ^ 2 := rfl

theorem w402456 (X : Frame L K) : pull X 1 = 1 := by
  apply LinearMap.ext; intro f
  rw [w875580, AlgEquiv.one_apply, AlgEquiv.one_apply, X.hD, one_pow, mul_one, Module.End.one_apply]

theorem w710825 (w775492 : v743419) (X : Frame L K) (φ ψ : K ≃ₐ[L] K) :
    pull X (φ * ψ) = pull X φ * pull X ψ := by
  apply LinearMap.ext; intro f
  rw [Module.End.mul_apply, w875580, w875580, w875580, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
    map_mul, map_pow, (w775492 L K K X X φ).2.1 (ψ X.x)]
  ring

theorem w968531 (w775492 : v743419) (X : Frame L K) (φ : K ≃ₐ[L] K) (n : ℕ) : pull X (φ ^ n) = pull X φ ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact w402456 X
  | succ n ih => rw [pow_succ, pow_succ, w710825 w775492, ih]

theorem v159054 (hC : w325526) (φ : K ≃ₐ[L] K) (P : w877358 L K) (f : K) :
    (v089970 φ P).v121985 (φ f) = P.v121985 f ∧ (v089970 φ P).val (φ f) = P.val f :=
  hC.w716734 L K K ⟨φ.toRingEquiv, .refl L, φ.commutes⟩ P f

theorem v062926 (hC : w325526) (φ : K ≃ₐ[L] K) (P : w877358 L K) (h : v089970 φ P = P) (f : K) :
    P.v121985 (φ f) = P.v121985 f ∧ P.val (φ f) = P.val f := by
  have := v159054 hC φ P f
  rw [h] at this
  exact this

theorem w266277 (hC : w325526) (P : w877358 L K) : w645499 1 P = 1 := by
  unfold w645499
  rw [AlgEquiv.one_apply, div_self (P.w211839 hC.w477299), P.v511997 hC]

theorem inj (φ : K ≃ₐ[L] K) (f : K) (hf : f ≠ 0) : φ f ≠ 0 :=
  fun h => hf (φ.injective (h.trans (map_zero φ).symm))

theorem v321794 (hC : w325526) (φ : K ≃ₐ[L] K) (P : w877358 L K) (h : v089970 φ P = P) (f : K) (hf : f ≠ 0) :
    P.v121985 (φ f / f) = 0 ∧ P.val (φ f / f) = w645499 φ P ^ P.v121985 f := by
  have hM := hC.w633397
  refine ⟨by rw [P.w620740 hM (inj φ f hf) hf, (v062926 hC φ P h f).1, sub_self], ?_⟩
  have hz := P.w768506 hC.w477299
  have w333658 := P.w211839 hC.w477299
  obtain ⟨m, hm⟩ : ∃ m, m = P.v121985 f := ⟨_, rfl⟩
  rw [← hm]
  obtain ⟨u, hu⟩ : ∃ u, u = f * P.v901826 ^ (-m) := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [hu]; exact mul_ne_zero hf (zpow_ne_zero _ w333658)
  have w074567 : P.v121985 u = 0 := by
    rw [hu, hM L K P _ _ hf (zpow_ne_zero _ w333658), P.w674486 hM w333658, hz, hm]; ring
  have hfu : f = u * P.v901826 ^ m := by
    rw [hu, mul_assoc, ← zpow_add₀ w333658, neg_add_cancel, zpow_zero, mul_one]
  have w836293 := inj φ _ w333658
  have hs0 : φ P.v901826 / P.v901826 ≠ 0 := div_ne_zero w836293 w333658
  have ha : P.v121985 (φ P.v901826 / P.v901826) = 0 := by
    rw [P.w620740 hM w836293 w333658, (v062926 hC φ P h _).1, sub_self]
  have hb : P.v121985 (φ u / u) = 0 := by rw [P.w620740 hM (inj φ _ hu0) hu0, (v062926 hC φ P h _).1, sub_self]
  have w759487 : φ f / f = φ u / u * (φ P.v901826 / P.v901826) ^ m := by
    rw [hfu, map_mul, map_zpow₀, div_zpow]
    have := inj φ _ hu0
    field_simp
  have hvb : P.val (φ u / u) = 1 := by
    rw [P.v834441 hC (Or.inr ((v062926 hC φ P h u).1.trans w074567).ge) hu0 w074567, (v062926 hC φ P h u).2]
    exact div_self ((P.v385516 hC hu0 (Or.inr w074567.ge)).2 w074567)
  have w884877 : P.v121985 ((φ P.v901826 / P.v901826) ^ m) = 0 := by rw [P.w674486 hM hs0, ha, mul_zero]
  rw [w759487, P.v939105 hM hC.w252861 hC.w041664 hC.w701526 (Or.inr hb.ge) (Or.inr w884877.ge), hvb, one_mul,
    P.v722519 hC hs0 ha]
  rfl

theorem v113116 (hC : w325526) (w775492 : v743419) (X : Frame L K) (φ : K ≃ₐ[L] K) (P : w877358 L K)
    (h : v089970 φ P = P) (q : K) (hq : q ≠ 0) :
    P.v121985 (pull X φ q / q) = 0 ∧ P.val (pull X φ q / q) = w645499 φ P ^ (P.v121985 q + 2 * X.K P + 2) := by
  have hM := hC.w633397
  have hz := P.w768506 hC.w477299
  have w333658 := P.w211839 hC.w477299
  obtain ⟨hDz, hK⟩ := X.w992032 hC.w041664 hC.w348956 hC.w302471 hC.w381394 P hz
  have hu : P.v121985 (φ P.v901826) = 1 := (v062926 hC φ P h _).1.trans hz
  have hu0 := inj φ _ w333658
  obtain ⟨w575570, hK'⟩ := X.w992032 hC.w041664 hC.w348956 hC.w302471 hC.w381394 P hu
  have hc := (w775492 L K K X X φ).1
  have w241417 := (w775492 L K K X X φ).2.1 P.v901826
  have w050652 := inj φ _ hDz
  obtain ⟨s, hs⟩ : ∃ s, s = X.D (φ P.v901826) / φ P.v901826 * P.v901826 / X.D P.v901826 := ⟨_, rfl⟩
  have ha0 : X.D (φ P.v901826) / φ P.v901826 ≠ 0 := div_ne_zero w575570 hu0
  have hs0 : s ≠ 0 := by rw [hs]; exact div_ne_zero (mul_ne_zero ha0 w333658) hDz
  have w936555 : P.v121985 s = 0 := by
    rw [hs, P.w620740 hM (mul_ne_zero ha0 w333658) hDz, hM L K P _ _ ha0 w333658, P.w620740 hM w575570 hu0, hz, hu]
    linarith [hK, hK']
  have w855972 := hC.w353015 L K X P (φ P.v901826) hu0
  rw [hu, Int.cast_one] at w855972
  have w112245 : P.v494659 (-(X.K P) - 1) (X.D (φ P.v901826) / φ P.v901826) := by
    rw [P.w428718 ha0, P.w620740 hM w575570 hu0, hu, hK']
    linarith
  have w460915 := hC.w359461 L K X P P.v901826 _ hz w112245
  have hvs : P.val s = 1 := by rw [hs, ← w460915, w855972]
  have hw0 : (P.v901826 / X.D P.v901826) ^ 2 ≠ 0 := pow_ne_zero _ (div_ne_zero w333658 hDz)
  have w029106 : q * (P.v901826 / X.D P.v901826) ^ 2 ≠ 0 := mul_ne_zero hq hw0
  obtain ⟨ho, w573381⟩ := v321794 hC φ P h _ w029106
  have w392376 : P.v121985 (q * (P.v901826 / X.D P.v901826) ^ 2) = P.v121985 q + 2 * X.K P + 2 := by
    rw [hM L K P _ _ hq hw0, P.v182947 hM (div_ne_zero w333658 hDz), P.w620740 hM w333658 hDz, hz, hK]
    push_cast; ring
  have w759487 : pull X φ q / q =
      φ (q * (P.v901826 / X.D P.v901826) ^ 2) / (q * (P.v901826 / X.D P.v901826) ^ 2) * s ^ 2 := by
    rw [w875580, hs, map_mul, map_pow, map_div₀, w241417]
    field_simp
    try ring
  have w344415 : P.v121985 (s ^ 2) = 0 := by rw [P.v182947 hM hs0, w936555, mul_zero]
  refine ⟨?_, ?_⟩
  · rw [w759487, hM L K P _ _ (div_ne_zero (inj φ _ w029106) w029106) (pow_ne_zero _ hs0), ho, w344415, add_zero]
  · rw [w759487, P.v939105 hM hC.w252861 hC.w041664 hC.w701526 (Or.inr ho.ge) (Or.inr w344415.ge), w573381,
      P.v855644 hC (Or.inr w936555.ge), hvs, one_pow, mul_one, w392376]

theorem w731638 (hC : w325526) (φ ψ : K ≃ₐ[L] K) (P : w877358 L K) (h : v089970 φ P = P) (h' : v089970 ψ P = P) :
    w645499 (φ * ψ) P = w645499 φ P * w645499 ψ P := by
  have w333658 := P.w211839 hC.w477299
  have hu0 := inj φ _ w333658
  have ho := (v321794 hC ψ P h' P.v901826 w333658).1
  have w741467 := v062926 hC φ P h (ψ P.v901826 / P.v901826)
  have w759487 : (φ * ψ) P.v901826 / P.v901826 = φ (ψ P.v901826 / P.v901826) * (φ P.v901826 / P.v901826) := by
    rw [AlgEquiv.mul_apply, map_div₀]
    field_simp
  have hb : P.v121985 (φ P.v901826 / P.v901826) = 0 := (v321794 hC φ P h _ w333658).1
  unfold w645499
  rw [w759487, P.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (Or.inr (w741467.1.trans ho).ge) (Or.inr hb.ge),
    w741467.2, mul_comm]

end w039223

theorem w495727 : w665814 := by
  intro hC w775492 L K _ _ _ _ X
  exact ⟨fun P => ⟨w039223.v834731 P, w039223.w266277 hC P⟩, w039223.w402456 X, fun φ ψ =>
    ⟨w039223.w963817 φ ψ, w039223.w710825 w775492 X φ ψ, fun n => ⟨w039223.w000423 φ n, w039223.w968531 w775492 X φ n⟩,
      w039223.v754893 φ, w039223.v159054 hC φ, fun hφ P => w039223.w213174 φ hφ P,
      fun P h => ⟨w039223.v321794 hC φ P h, w039223.v113116 hC w775492 X φ P h, w039223.w731638 hC φ ψ P h⟩⟩⟩

end w439130.w902588.w526801
