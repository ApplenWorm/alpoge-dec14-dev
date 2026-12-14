module

public import P.M39483

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField IsDedekindDomain Module w960567

theorem w160412 : w080012 := by
  intro M₀ w089798 D w688233 hθ h₁ h₂ h₃ h₄ h₅ h₆ g n d K _ A hd hg w920755 S hS m hm
  obtain ⟨_, w425588⟩ := hθ g n
  set M := 8 * M₀ g n
  have hM : 0 < M := by positivity
  obtain ⟨_, w291879⟩ := h₁ M hM (dvd_mul_right 8 _) g d
  set D' := D M g d
  have w742565 := h₄ D' d
  obtain ⟨σ, Ω, w976298, w796801⟩ := w920755
  subst hg
  obtain ⟨L, _, _, _, j, i, y, _, w795580, hi, hy, hζ, w537724, hunr⟩ :=
    w291879 K A σ Ω S hd rfl w976298 w796801 hS
  obtain ⟨F, _, _, ρ, φ, hρ, hφ⟩ :=
    h₂ M hM (dvd_mul_right 8 _) K A σ Ω w976298 w796801 L j i y hi hy w537724
  obtain ⟨m', hm', hle⟩ :=
    h₃ A.dim K L A.v777681 (w508860 hM ρ) φ hφ (h₅ K A) m hm
  obtain ⟨U, t, u, N, w349350⟩ := id w796801
  have w799057 := h₆ M hM (dvd_mul_right 8 _) K A σ Ω U t u N w976298 w349350 L j i y hi hy w537724
  have hL := w425588 M hM (dvd_mul_left (M₀ A.dim n) 8) (finrank ℚ L) Ω w976298 L i y rfl hy hζ w799057
    F ρ hρ m' hm'
  have hdisc := w742565 K L hd w795580 S hunr
  have w718289 : finrank ℚ L ≤ D' * d := by
    rw [← Module.finrank_mul_finrank ℚ K L, hd, mul_comm]
    exact Nat.mul_le_mul_right d w795580
  set T := ∑ d' ∈ Finset.range (D' * d + 1), (w089798 A.dim n M d' : ℝ)
  have w534937 : (w089798 A.dim n M (finrank ℚ L) : ℝ) ≤ T :=
    Finset.single_le_sum (f := fun d' => (w089798 A.dim n M d' : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le w718289))
  have hn : (1 : ℝ) ≤ (finrank K L : ℝ) := by exact_mod_cast Module.finrank_pos
  set X := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|
  set k : ℝ := (finrank K L : ℝ)
  set B : ℝ := (A.dim : ℝ) + 1 / (n + 1 : ℝ)
  have hB : 0 ≤ B := by positivity
  have w259668 : B * w688233 D' d ≤ B * |w688233 D' d| := mul_le_mul_of_nonneg_left (le_abs_self _) hB
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have w220781 : 0 ≤ B * |w688233 D' d| + T := add_nonneg (mul_nonneg hB (abs_nonneg _)) hT
  have w688553 : B * Real.log |(discr L : ℝ)| + (w089798 A.dim n M (finrank ℚ L) : ℝ) ≤
      k * (B * X + (B * |w688233 D' d| + T)) := by
    have h1 : B * Real.log |(discr L : ℝ)| ≤ B * (k * X + w688233 D' d) :=
      mul_le_mul_of_nonneg_left hdisc hB
    nlinarith
  have key : (k : EReal) * m.w309385 ≤
      ((k * (B * X + (B * |w688233 D' d| + T)) : ℝ) : EReal) :=
    hle.trans (hL.trans (EReal.coe_le_coe_iff.2 w688553))
  have hbound := w441139 (by linarith) key
  refine hbound.trans (EReal.coe_le_coe_iff.2 ?_)
  have hceil : B * |w688233 D' d| + T ≤ (w283176 M₀ w089798 D w688233 A.dim n d : ℝ) := by
    unfold w283176
    exact Nat.le_ceil _
  linarith

end w439130.w611278
