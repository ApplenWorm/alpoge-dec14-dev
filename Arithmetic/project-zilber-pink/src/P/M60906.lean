module
public import P.M44901
public import P.M96829
public import P.M88785

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open Filter
open scoped BigOperators NumberField
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

theorem w482337 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {A : ℝ} (hA : 0 < A) :
    ∃ B C : ℝ, 0 < C ∧ ∀ w : w178017 L, C ≤ w.w809109 → ∀ᶠ x : ℝ in atTop, ∀ ζ : ℝ,
      x ^ (-(A / (3 * Module.finrank ℚ L))) ≤ ζ → ζ ≤ 1 →
        ∃ (w' : w178017 L) (ω : v052466) (Y : ℕ), w'.tov166225 = w.tov166225 ∧ w'.w809109 = w.w809109 ∧ w'.m0 = w.m0 ∧
          x ^ A ≤ Y ∧ (Y : ℝ) ≤ x ^ B ∧ w'.w183439 ω Y ζ ∧ ω.v804745 Y (2 * Y) ∧
          ζ ^ (Module.finrank ℚ L + 1) * Y / C ≤ ω.Λ := by
  classical
  obtain ⟨B, C₀, m₀, hC₀, hm₀, w000881⟩ := w883580.w275523 L hA
  refine ⟨B, max C₀ m₀, lt_of_lt_of_le hC₀ (le_max_left _ _), fun w hw => ?_⟩
  have w412808 : C₀ ≤ w.w809109 := (le_max_left _ _).trans hw
  have w067087 : (m₀ : ℝ) ≤ w.w809109 := (le_max_right _ _).trans hw
  have w895355 : ∀ᶠ x : ℝ in atTop, (7 : ℝ) ≤ x ^ A :=
    (tendsto_rpow_atTop hA).eventually_ge_atTop 7
  filter_upwards [w000881, w895355, eventually_gt_atTop 0] with x hx h7 hx0
  intro ζ hζ1 w413642
  obtain ⟨Y, S, 𝔞, H, 𝔓, w364623, w108896, w904298, w887369, w749115⟩ := hx ζ hζ1 w413642
  obtain ⟨-, w118711, -, hdvd, w246726, hS⟩ := w887369
  have w396909 : 0 < ζ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hζ1
  have w180309 : (7 : ℝ) ≤ Y := h7.trans w364623
  have w597482 : (0 : ℝ) < Y := by linarith
  set S' : Finset Nat.Primes := S.subtype Nat.Prime with hS'
  have hmem : ∀ P : Nat.Primes, P ∈ S' ↔ (P : ℕ) ∈ S := fun P => Finset.mem_subtype
  set Λ : ℝ := ∑ P ∈ S', Real.log ((P : ℕ) : ℝ) with hΛ
  have w222472 : Λ = ∑ P ∈ S, Real.log (P : ℝ) := by
    rw [hΛ, hS']
    exact Finset.sum_subtype_of_mem (fun p : ℕ => Real.log (p : ℝ)) (fun p hp => (hS p hp).1.1)
  have w163632 : 0 < max C₀ (m₀ : ℝ) := lt_of_lt_of_le hC₀ (le_max_left _ _)
  have hnum : 0 < ζ ^ (Module.finrank ℚ L + 1) * (Y : ℝ) := mul_pos (pow_pos w396909 _) w597482
  have w951818 : 0 < Λ := by
    rw [w222472]
    exact lt_of_lt_of_le (div_pos hnum hC₀) w749115
  have w463900 : ∀ P : Nat.Primes, 0 ≤ Real.log ((P : ℕ) : ℝ) := fun P => Real.log_natCast_nonneg _
  let ω : v052466 :=
    { S := S'
      w := fun P => if P ∈ S' then Real.log ((P : ℕ) : ℝ) / Λ else 0
      Λ := Λ
      w077387 := w951818
      w899016 := by
        intro P hP
        have h1 : (Y : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast (hS _ ((hmem P).1 hP)).2.1
        have h2 : (7 : ℝ) < ((P : ℕ) : ℝ) := by linarith
        exact_mod_cast h2.le
      nonneg := by
        intro P
        by_cases hP : P ∈ S'
        · simp only [hP, if_true]
          exact div_nonneg (w463900 P) w951818.le
        · simp only [hP, if_false, le_refl]
      supp := by
        intro P hP
        simp only [hP, if_false]
      w654244 := by
        rw [Finset.sum_congr rfl (fun P hP => if_pos hP), ← Finset.sum_div, div_self w951818.ne']
      w719171 := by
        intro P hP
        simp only [hP, if_true, le_refl] }
  have w114966 : ∀ P ∈ (↑S' : Set Nat.Primes), w767388 L P ∧ (𝔓 (P : ℕ)).IsPrime ∧
      Ideal.absNorm (𝔓 (P : ℕ)) = (P : ℕ) := by
    intro P hP
    have w572634 := hS _ ((hmem P).1 (Finset.mem_coe.1 hP))
    exact ⟨w310184 w572634.1, w572634.2.2.2.1.1, w831470 w572634.1 w572634.2.2.2.1⟩
  refine ⟨w.w067962 (↑S') (fun P => 𝔓 (P : ℕ)) w114966, ω, Y, rfl, rfl, rfl, w364623, w108896, ?_, ?_, ?_⟩
  · have hd : (Fintype.card (w.w067962 (↑S') (fun P => 𝔓 (P : ℕ)) w114966).D : ℝ) =
        (Module.finrank ℚ L : ℝ) := by
      rw [Module.finrank_eq_card_basis (w.w067962 (↑S') (fun P => 𝔓 (P : ℕ)) w114966).b]
    refine ⟨fun P hP => ⟨(hS _ ((hmem P).1 hP)).2.1, (hS _ ((hmem P).1 hP)).2.2.1⟩, fun P hP => hP,
      m₀, H, 𝔞, hm₀, w067087, w118711, hdvd, ?_, ?_⟩
    · intro φ
      rw [hd]
      obtain ⟨h1, h2⟩ := w246726 φ
      have hn : 0 ≤ ‖φ (H : L)‖ := norm_nonneg _
      refine ⟨h1.trans (mul_le_mul_of_nonneg_right w412808 hn), ?_⟩
      refine h2.trans (mul_le_mul_of_nonneg_right w412808 (Real.rpow_nonneg w597482.le _))
    · intro P hP
      have w572634 := hS _ ((hmem P).1 hP)
      have w140879 : P ∈ (↑S' : Set Nat.Primes) := Finset.mem_coe.2 hP
      obtain ⟨u, hu, hu1, hu2⟩ := w572634.2.2.2.2.2
      refine ⟨?_, u, ?_, ?_, ?_⟩
      · rw [Ne, w.w482857 _ _ w114966 w140879, pow_one]
        exact w572634.2.2.2.2.1
      · rw [hd]; exact hu
      · rw [w.w482857 _ _ w114966 w140879, pow_one]
        exact hu1
      · rw [Ne, w.w482857 _ _ w114966 w140879]
        exact hu2
  · intro P hP
    have w572634 := hS _ ((hmem P).1 hP)
    have h1 : (Y : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast w572634.2.1
    refine ⟨h1.le, w572634.2.2.1.trans ?_⟩
    nlinarith
  · show ζ ^ (Module.finrank ℚ L + 1) * Y / max C₀ (m₀ : ℝ) ≤ Λ
    rw [w222472]
    exact (div_le_div_of_nonneg_left hnum.le hC₀ (le_max_left _ _)).trans w749115

end w883580.Field.v690086
