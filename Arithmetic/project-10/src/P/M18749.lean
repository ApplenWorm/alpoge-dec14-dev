module
public import P.M89754
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Northcott

namespace w387988

open Real Filter Topology WeierstrassCurve

private lemma w792391 (A B : ℤ) : 0 ≤ w444119 A B :=
  Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _))

private lemma w880944 (hL : w003640) {A B : ℤ} (hΔ : w160820 A B ≠ 0)
    (P : w131508 A B) : 0 ≤ w633609 P :=
  ge_of_tendsto (hL A B hΔ P) (Eventually.of_forall fun m ↦ div_nonneg
    (by rw [Affine.Point.naiveHeight_eq_logHeight]; exact Height.logHeight_nonneg _)
    (by positivity))

private lemma w965446 (J₀ : ℝ) : {p : ℤ × ℤ | w444119 p.1 p.2 < J₀}.Finite := by
  set N : ℤ := ⌈exp J₀⌉
  refine ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset ?_
  rintro ⟨a, b⟩ hab
  replace hab : w444119 a b < J₀ := hab
  have hmax : max (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) 2 < exp J₀ :=
    (Real.log_lt_iff_lt_exp (by positivity)).mp hab
  have hN : exp J₀ ≤ (N : ℝ) := Int.le_ceil _
  have ha : |(a : ℝ)| ≤ |(a : ℝ)| ^ 3 := by
    rcases eq_or_ne a 0 with rfl | h
    · simp
    · exact le_self_pow₀ (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h) (by norm_num)
  have hb : |(b : ℝ)| ≤ (b : ℝ) ^ 2 := by
    rw [← sq_abs]
    rcases eq_or_ne b 0 with rfl | h
    · simp
    · exact le_self_pow₀ (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h) (by norm_num)
  have ha' : |(a : ℝ)| ≤ N :=
    (ha.trans ((le_max_left _ _).trans (le_max_left _ _))).trans (hmax.le.trans hN)
  have hb' : |(b : ℝ)| ≤ N :=
    (hb.trans ((le_max_right _ _).trans (le_max_left _ _))).trans (hmax.le.trans hN)
  rw [← Int.cast_abs] at ha' hb'
  simp only [Set.mem_prod, Set.mem_Icc]
  exact ⟨abs_le.mp (by exact_mod_cast ha'), abs_le.mp (by exact_mod_cast hb')⟩

private lemma w421681 (hL : w003640) (hC : w311496)
    (w512847 : w902613) {A B : ℤ} (hΔ : w160820 A B ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P : w131508 A B, ¬ IsOfFinAddOrder P → ε ≤ w633609 P := by
  obtain ⟨C, w144644⟩ := hC
  let S : Set (w131508 A B) := {P | ¬ IsOfFinAddOrder P ∧ w633609 P ≤ 1}
  have hS : S.Finite :=
    (Affine.finite_naiveHeight_le (w923474 A B).toAffine (1 + C * w444119 A B)).subset
      fun P hP ↦ by
        have := (abs_le.mp (w144644 A B hΔ P)).1
        show P.naiveHeight ≤ 1 + C * w444119 A B
        linarith [hP.2]
  have hpos : ∀ P ∈ S, 0 < w633609 P := fun P hP ↦
    (w880944 hL hΔ P).lt_of_ne fun h ↦ hP.1 ((w512847 A B hΔ P).mp h.symm)
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 := nhdsWithin_le_nhds (eventually_le_nhds one_pos)
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P ∈ S, ε ≤ w633609 P :=
    hS.eventually_all.2 fun P hP ↦ nhdsWithin_le_nhds (eventually_le_nhds (hpos P hP))
  filter_upwards [h1, h2] with ε w316566 hε2 P hP
  by_cases h : w633609 P ≤ 1
  · exact hε2 P ⟨hP, h⟩
  · linarith [not_le.mp h]

public theorem w727556 : w724111 := by
  intro hL hC w512847 w028192
  obtain ⟨c₁, J₀, hc₁, w657095⟩ := w028192
  let I : Set (ℤ × ℤ) := {p | w160820 p.1 p.2 ≠ 0 ∧ w444119 p.1 p.2 < J₀}
  have hI : I.Finite := (w965446 J₀).subset fun p hp ↦ hp.2
  have w000881 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ I, ∀ P : w131508 p.1 p.2,
      ¬ IsOfFinAddOrder P → ε ≤ w633609 P :=
    hI.eventually_all.2 fun p hp ↦ w421681 hL hC w512847 hp.1
  obtain ⟨m, hm, w155656⟩ := (w000881.and self_mem_nhdsWithin).exists
  have w701983 : 0 < m := w155656
  have hK : 0 < max J₀ 1 := one_pos.trans_le (le_max_right _ _)
  refine ⟨min c₁ (m / max J₀ 1), lt_min hc₁ (div_pos w701983 hK), fun A B hΔ w418967 P hP ↦ ?_⟩
  have w513829 := w792391 A B
  by_cases w619423 : J₀ ≤ w444119 A B
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) w513829).trans (w657095 A B hΔ w418967 w619423 P hP)
  · rw [not_le] at w619423
    calc min c₁ (m / max J₀ 1) * w444119 A B ≤ m / max J₀ 1 * max J₀ 1 :=
          mul_le_mul (min_le_right _ _) (w619423.le.trans (le_max_left _ _)) w513829
            (div_pos w701983 hK).le
      _ = m := div_mul_cancel₀ _ hK.ne'
      _ ≤ w633609 P := hm (A, B) ⟨hΔ, w619423⟩ P hP

end w387988
