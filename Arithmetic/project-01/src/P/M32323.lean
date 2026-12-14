import P.M90018
import P.M70020

set_option autoImplicit false
noncomputable section
namespace w872523.P.v463352
open Matrix
open w810138 (w654877)
open w299695 (w524132)
open Fintype (card)

variable {Γ ι κ μ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

theorem v509008 {L : w911996 Γ ι} {L' : w911996 Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ v930430 ℝ a * L.j = L'.j * v930430 ℝ a ∧ ∀ s ∈ Δ, v930430 w603599 a * L.ρ s = L'.ρ s * v930430 w603599 a := Iff.rfl

theorem comp {L₁ : w911996 Γ ι} {L₂ : w911996 Γ κ} {L₃ : w911996 Γ μ} {Δ Δ₁ Δ₂ : Subgroup Γ} {a : Matrix κ ι ℤ}
    {b : Matrix μ κ ℤ} (ha : a ∈ Hom L₁ L₂ Δ₁) (hb : b ∈ Hom L₂ L₃ Δ₂) (h₁ : Δ ≤ Δ₁) (h₂ : Δ ≤ Δ₂) :
    b * a ∈ Hom L₁ L₃ Δ := by
  rw [v509008] at ha hb ⊢
  refine ⟨?_, fun s hs => ?_⟩
  · rw [w099627, Matrix.mul_assoc, ha.1, ← Matrix.mul_assoc, hb.1, Matrix.mul_assoc]
  · rw [w099627, Matrix.mul_assoc, ha.2 s (h₁ hs), ← Matrix.mul_assoc, hb.2 s (h₂ hs), Matrix.mul_assoc]

theorem inj {a : Matrix κ ι ℤ} {δ : ℕ} (u : GL κ ℤ) (v : GL ι ℤ) (h : w310676 a δ) : w310676 (u.1 * (a * v.1)) δ := by
  unfold w872523.w310676 at h ⊢
  obtain ⟨hδ, a', ha'⟩ := h
  refine ⟨hδ, v⁻¹.1 * (a' * u⁻¹.1), ?_⟩
  calc v⁻¹.1 * (a' * u⁻¹.1) * (u.1 * (a * v.1)) = v⁻¹.1 * (a' * (u⁻¹.1 * u.1) * a * v.1) := by
        simp only [Matrix.mul_assoc]
    _ = δ • 1 := by
        rw [Units.inv_mul, Matrix.mul_one, ha', Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Units.inv_mul]

theorem w199353 {L₁ L : w911996 Γ ι} (γ : GL ι ℤ) (h : γ.1 ∈ Hom L₁ L ⊤) : w571054 L₁ L := by
  have hi : w310676 γ.1 1 := by
    unfold w872523.w310676
    exact ⟨one_pos, γ⁻¹.1, by rw [one_smul, Units.inv_mul]⟩
  unfold w872523.w571054
  exact ⟨rfl, γ.1, h, 1, hi⟩

theorem w569586 {n : ℕ} {Q : Matrix ι ι ℝ} {w : ι → ℝ} (hn : card ι ≤ n)
    (h : w654877 (1 / (card ι + 1).factorial) Q w) : w654877 (1 / (n + 1).factorial) Q w :=
  (w810138.w650836 ι ι _ Q w (one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))) h).1 _
    (one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _)))
    (one_div_le_one_div_of_le (Nat.cast_pos.2 (Nat.factorial_pos _)) (Nat.cast_le.2 (Nat.factorial_le (by omega))))

end w872523.P.v463352

open w872523 w872523.P.v463352 in
theorem w872523.P.v939934 (h1 : w872523.w733392) (h2 : w872523.w883958) (h3 : w872523.w933428) (h4 : w872523.w802107) (h5 : w872523.w181703) : w872523.w007594 := by
  intro Γ ι κ _ _ _ _ _ L L' R X χ Δ hR hn hP hP' hF
  unfold w872523.v463352
  rintro ⟨a0, ha0, δ0, w802658⟩
  obtain ⟨γ, L₁, E, w, hγ, w183926, hE, hw⟩ := h2 Γ ι L χ hP
  obtain ⟨γ', L₁', E', w', hγ', w321177, w745764, hw'⟩ := h2 Γ κ L' χ hP'
  have hS := (h1 Γ ι κ L L').2.2.2.1 L₁ L₁' (w199353 γ hγ) (w199353 γ' hγ')
  obtain ⟨N, hNX, hN⟩ := hF _ hS
  have hB : w299695.w524132 (w299695.E 1 R) := hR.E 1
  have hn' : Fintype.card ι + Fintype.card κ ≤ w299695.E 1 R := w299695.w718892 1 hn
  have hf : (Fintype.card ι + Fintype.card κ + 1).factorial ≤ w299695.E 1 R :=
    w299695.w938564 hR (w299695.Le.v576702 (w299695.Le.add (j := 0) (w299695.Le.v570375 hn) w299695.Le.v952775)).mono
  have w387345 := h3 Γ ι κ L₁ L₁' (w299695.E 1 R) N (1 / (Fintype.card ι + Fintype.card κ + 1).factorial) χ E E' w w' Δ hB hn'
    (one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))) (by rw [one_div, inv_inv]; exact_mod_cast hf)
    hE w745764 (w569586 (by omega) hw) (w569586 (by omega) hw') hN
  obtain ⟨b, hb, δ, hδ, b', w522544, hb', -⟩ := h4 ι κ (w299695.E 1 R) _ (Hom L₁ L₁' Δ) hB hn' w387345
    ⟨_, comp (comp hγ ha0 le_top le_rfl) w321177 le_rfl le_top, δ0, inj _ _ w802658⟩
  refine ⟨γ'.1 * (b * γ⁻¹.1), comp (comp w183926 hb le_top le_rfl) hγ' le_rfl le_top, δ, ?_, inj _ _ ?_⟩
  · rw [(h5.2.1 12 R N hR).2.1, (h5.2.1 1 R _ hR).2.1] at hδ
    exact hδ.trans (h5.1 _ (12 + 1) 16 R _ X hR (by norm_num) (by norm_num)
      (by unfold w872523.w857491; exact Nat.pow_le_pow_left (by omega) _))
  · unfold w872523.w310676
    exact ⟨w522544, b', hb'⟩
