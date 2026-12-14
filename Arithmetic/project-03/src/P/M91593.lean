module
public import P.M40813

@[expose] public section

noncomputable section

namespace w439130.w611278.w681870

open NumberField IsDedekindDomain Module w960567
open scoped Nat

namespace w301415

theorem w302951 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {m : w219925 L K g} {H H' : ℝ} (h : w002538 m H) (le : H ≤ H') : w002538 m H' := by
  obtain ⟨L₁, _, _, a, hL⟩ := h
  exact ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => by
    obtain ⟨I, h₀, h₁, h₂⟩ := hL L' K' b hb
    exact ⟨I, h₀, h₁, h₂.trans le⟩⟩

theorem w003290 (D d : ℕ) :
    0 ≤ w945773 D d ∧ w945773 D d ≤ D * d * (D + D !) := by
  have h₁ : 0 ≤ Real.log D := Real.log_natCast_nonneg D
  have h₂ : 0 ≤ Real.log (D ! : ℕ) := Real.log_natCast_nonneg _
  have h₃ : Real.log D ≤ D := Real.log_le_self (Nat.cast_nonneg _)
  have h₄ : Real.log (D ! : ℕ) ≤ (D ! : ℕ) := Real.log_le_self (Nat.cast_nonneg _)
  unfold w945773
  exact ⟨by positivity, mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (by positivity)⟩

theorem w014367 {h B w918349 X w359147 E c₁ T c₂ d k q g : ℝ} (hh : 2 * h ≤ B * w918349 + c₁)
    (hΔ : w918349 ≤ k * X + w359147) (hq : q = d * k) (hd : 1 ≤ d) (hk : 1 ≤ k) (hB : 0 ≤ B)
    (hBg : B ≤ g + 1) (hCD : 0 ≤ w359147) (hCE : w359147 ≤ E) (hc₁ : 0 ≤ c₁) (w251034 : c₁ ≤ T) :
    2 * h / q + c₂ ≤ B * (X / d) + ((g + 1) * E + T + c₂) := by
  have hdk : 1 ≤ d * k := one_le_mul_of_one_le_of_one_le hd hk
  have w579870 : d ≠ 0 := by positivity
  have hR : 0 ≤ B * w359147 + c₁ := by positivity
  have main : 2 * h / q ≤ B * (X / d) + (B * w359147 + c₁) := by
    rw [hq, div_le_iff₀ (by positivity)]
    have e : (B * (X / d) + (B * w359147 + c₁)) * (d * k) = B * X * k + (B * w359147 + c₁) * (d * k) := by
      field_simp
    have h₁ : B * w918349 ≤ B * (k * X + w359147) := mul_le_mul_of_nonneg_left hΔ hB
    have h₂ : B * w359147 + c₁ ≤ (B * w359147 + c₁) * (d * k) := le_mul_of_one_le_right hR hdk
    nlinarith
  have w550553 : B * w359147 ≤ (g + 1) * E :=
    (mul_le_mul_of_nonneg_right hBg hCD).trans (mul_le_mul_of_nonneg_left hCE (by linarith))
  linarith

end w301415

open w301415 in
public theorem w619622 : w301415 := by
  intro w127870 w098827 w523915 w291879 w121828 hdisc hrel M₁ M₂ C₁ C₂ hθ w387345 n K _ A w920755 S hS m hm
  obtain ⟨_, w425588⟩ := hθ A.dim n
  obtain ⟨_, w480449⟩ := w387345 A.dim
  obtain ⟨M, w357003⟩ : ∃ M, 8 * M₁ A.dim n * M₂ A.dim = M := ⟨_, rfl⟩
  have hM : 0 < M := by rw [← w357003]; positivity
  have w376869 : 8 ∣ M := ⟨M₁ A.dim n * M₂ A.dim, by rw [← w357003, mul_assoc]⟩
  have h1 : M₁ A.dim n ∣ M := ⟨8 * M₂ A.dim, by rw [← w357003]; ring⟩
  have h2 : M₂ A.dim ∣ M := ⟨8 * M₁ A.dim n, by rw [← w357003]; ring⟩
  obtain ⟨_, w378092⟩ := w523915 M hM w376869 A.dim (finrank ℚ K)
  obtain ⟨σ, Ω, w976298, w796801⟩ := id w920755
  obtain ⟨L, _, _, _, j, i, y, w779677, w795580, hi, hy, hζ, w537724, hunr⟩ :=
    w378092 K A σ Ω S rfl rfl w976298 w796801 hS
  haveI := w779677
  obtain ⟨F, _, _, ρ, ψ, hρ, hψ⟩ := w291879 M hM w376869 K A σ Ω w976298 w796801 L j i y hi hy w537724
  obtain ⟨m', w721131, hcoeff, w075085⟩ :=
    w121828 A.dim K L A.v777681 (w508860 hM ρ) ψ hψ m
  have hm' : m'.v703907 := fun s => by rw [w075085]; exact hm _
  have hc : w705884 m := w098827 n K A w920755 S hS m hm
  obtain ⟨hmul, hdn⟩ :=
    w127870 A.dim K L A.v777681 (w508860 hM ρ) ψ m m' hψ w721131 hcoeff w075085
  obtain ⟨U, t, u, N, w349350⟩ := id w796801
  have hr := hrel M hM w376869 K A σ Ω U t u N w976298 w349350 L j i y hi hy w537724
  have hst := w480449 M hM h2 Ω w976298 L i y hy hζ hr F ρ hρ m' hm' (hmul.2 hc)
  have hh := w425588 M hM h1 Ω w976298 L i y hy
  obtain ⟨D, w134855⟩ : ∃ D, w800876 M A.dim (finrank ℚ K) = D := ⟨_, rfl⟩
  rw [w134855] at w795580 hunr
  have hΔ := hdisc D (finrank ℚ K) K L rfl w795580 S hunr
  have hrank : finrank ℚ K * finrank K L = finrank ℚ L := Module.finrank_mul_finrank ℚ K L
  have w480655 : 0 < finrank ℚ L := Module.finrank_pos
  have w306636 : 0 < finrank K L := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hrank; omega
  have w372449 : 0 < finrank ℚ K := Module.finrank_pos
  have w114902 : finrank ℚ L ≤ D * finrank ℚ K := by
    rw [← hrank, mul_comm]; exact Nat.mul_le_mul_right _ w795580
  have w251034 : (C₁ A.dim n M (finrank ℚ L) : ℝ) ≤
      ∑ d' ∈ Finset.range (D * finrank ℚ K + 1), (C₁ A.dim n M d' : ℝ) :=
    Finset.single_le_sum (f := fun d' => (C₁ A.dim n M d' : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le w114902))
  have hBg : (A.dim : ℝ) / 2 + 1 / (n + 1 : ℝ) ≤ A.dim + 1 := by
    have : (1 : ℝ) / (n + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    linarith [(A.dim.cast_nonneg : (0 : ℝ) ≤ A.dim)]
  obtain ⟨hCD, hCE⟩ := w003290 D (finrank ℚ K)
  refine w302951 (hdn _ hst) ?_
  simp only [w888671, w357003, w134855]
  push_cast
  exact w014367 hh hΔ (by exact_mod_cast hrank.symm) (by exact_mod_cast w372449)
    (by exact_mod_cast w306636) (by positivity) hBg hCD hCE (Nat.cast_nonneg _) w251034

end w439130.w611278.w681870
