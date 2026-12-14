import P.M03498
import P.M70313

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace w929994

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] {ρ : ℕ}

theorem w860240 (e : Basis (Fin ρ) K W) {i j : Fin ρ} {z : W}
    (hz : z ∈ Submodule.span K (e '' {k | k < i})) (hj : i ≤ j) : e.repr z j = 0 := by
  rw [e.mem_span_image] at hz
  by_contra h
  exact absurd (hz (Finsupp.mem_support_iff.mpr h)) (not_lt.mpr hj)

theorem w113518 (e : Basis (Fin ρ) K W) (S : Set W) (i : Fin ρ) (a : K) :
    (∃ z ∈ Submodule.span K (e '' {k | k < i}), a • e i + z ∈ S) ↔
      ∃ w ∈ S, (∀ j, i < j → e.repr w j = 0) ∧ e.repr w i = a := by
  constructor
  · rintro ⟨z, hz, hw⟩
    refine ⟨_, hw, fun j hj => ?_, ?_⟩
    · simp [w860240 e hz hj.le, hj.ne]
    · simp [w860240 e hz le_rfl]
  · rintro ⟨w, hw, w974735, hi⟩
    refine ⟨w - a • e i, ?_, by simpa using hw⟩
    rw [e.mem_span_image]
    intro j hj
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hj
    simp only [Set.mem_ofPred_eq]
    by_contra hji
    rcases (not_lt.mp hji).lt_or_eq with h | h
    · exact hj (by simp [w974735 j h, h.ne])
    · subst h
      exact hj (by simp [hi])

end w929994

theorem w929994 : w670263 := by
  intro L Ω K _ _ _ _ _ t x _ hx W _ _ ρ G e o M w979946
  have := hx.closed
  have hA : ∀ i : Fin ρ, {j | w790937 o j i} = {j | j < i} := fun i => Set.ext fun j => w979946 j i
  have key : ∀ (V : ValuationSubring K) i a,
      (∃ z ∈ Submodule.span K (e '' {j | w790937 o j i}), a • e i + z ∈ v509008 V 1 (G : Set W)) ↔
        w813283 G e V i a := by
    intro V i a
    rw [hA i]
    refine (w929994.w113518 e (v509008 V 1 (G : Set W)) i a).trans ?_
    simp only [w813283, w439119, SetLike.mem_coe]
  have w868757 : ∀ i, e i ∉ Submodule.span K (e '' {j | w790937 o j i}) := by
    intro i h
    rw [hA i, e.mem_span_image, e.repr_self, Finsupp.support_single_ne_zero _ one_ne_zero] at h
    exact lt_irrefl i (h (Finset.mem_singleton_self i))
  have w049509 : v887503 L Ω o G e M ↔
      ∀ V, Over L Ω V → ∀ i a, w813283 G e V i a ↔ V.valuation a ≤ v115716 (M i) V := by
    constructor
    · intro h V hV i a
      rw [← key]
      exact (h i).2 V hV a
    · intro h i
      exact ⟨w868757 i, fun V hV a => (key V i a).trans (h V hV i a)⟩
  refine ⟨?_, fun h => ?_⟩
  · rw [w049509]
    constructor
    · rintro ⟨hab, hle⟩ V hV i a
      obtain ⟨u, hu⟩ := w211147 (M i) V
      have hu0 := w113527 hu
      have w573381 := w023851.mp hu
      have hvu : V.valuation u ≠ 0 := (map_ne_zero _).mpr hu0
      constructor
      · intro ha
        have h1 := (V.valuation_le_one_iff _).mpr (hle V hV i u a hu ha)
        calc V.valuation a = V.valuation (a / u) * V.valuation u := by
              rw [← map_mul, div_mul_cancel₀ a hu0]
          _ ≤ 1 * V.valuation u := mul_le_mul_left h1 _
          _ = v115716 (M i) V := by rw [one_mul, w573381]
      · intro ha
        rw [← w573381] at ha
        have h1 : V.valuation (a / u) ≤ 1 := by
          rw [map_div₀, div_eq_mul_inv]
          calc _ ≤ V.valuation u * (V.valuation u)⁻¹ := mul_le_mul_left ha _
            _ = 1 := mul_inv_cancel₀ hvu
        obtain ⟨w, hw, w974735, hi⟩ := hab V hV i u hu
        refine ⟨(a / u) • w, w439119.mpr (v981480 _ (by simpa using h1) (w439119.mp hw)),
          fun j hj => by simp [w974735 j hj], ?_⟩
        simp [hi, div_mul_cancel₀ a hu0]
    · intro h
      refine ⟨fun V hV i u hu => (h V hV i u).mpr (w023851.mp hu).le,
        fun V hV i u u' hu hu' => ?_⟩
      have h1 := (h V hV i u').mp hu'
      rw [← w023851.mp hu] at h1
      have hvu : V.valuation u ≠ 0 := (map_ne_zero _).mpr (w113527 hu)
      rw [← V.valuation_le_one_iff, map_div₀, div_eq_mul_inv]
      calc _ ≤ V.valuation u * (V.valuation u)⁻¹ := mul_le_mul_left h1 _
        _ = 1 := mul_inv_cancel₀ hvu
  · have w264725 : ∀ i, e i ∈ Submodule.span K (G : Set W) := by
      intro i
      induction i using WellFoundedLT.induction with
      | _ i ih =>
        obtain ⟨u, hu0, hu⟩ := w828199 (M i) (⊤ : ValuationSubring K)
        obtain ⟨z, hz, hw⟩ := ((h i).2 ⊤ w109430 u).mpr hu.le
        have w382856 : z ∈ Submodule.span K (G : Set W) := by
          refine Submodule.span_le.mpr ?_ hz
          rintro _ ⟨j, hj, rfl⟩
          exact ih j ((w979946 j i).mp hj)
        have h2 : u • e i ∈ Submodule.span K (G : Set W) := by
          simpa using Submodule.sub_mem _ (v361618 hw) w382856
        exact (Submodule.smul_mem_iff _ hu0).mp h2
    rw [eq_top_iff, ← e.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact w264725 i

end w439130.w893729.w657597
