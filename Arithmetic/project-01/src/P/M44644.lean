import Mathlib
import P.M68118
import P.M97892
import P.M60956

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w629660

open w733392.w556726 w733392.w556726.A

noncomputable section

theorem w887837 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0

theorem w881448 (L : PeriodPair) : L.ω₂ ≠ 0 := by
  simpa using L.indep.ne_zero 1

section w207321

variable {l : ℂ} (Λ : v885827 l)

theorem w744326 (i : Fin 4) : Λ.w722624 i = Λ.L2.ω₁ * Λ.w247127 i + Λ.L2.ω₂ * Λ.w187560 i := by
  fin_cases i <;> simp [v885827.w722624, v885827.w247127, v885827.w187560, v885827.w309980, Λ.w646646, Λ.hM1] <;> ring

theorem w940519 (i : Fin 4) : Λ.w722624 i ≠ 0 := by
  fin_cases i <;> simp [v885827.w722624, w887837, w881448]

theorem w817673 : Λ.N ≠ 0 := by
  intro hN
  have w557112 : Λ.M.det = 0 := by
    have : Λ.M.det.natAbs = 0 := hN
    exact Int.natAbs_eq_zero.mp this
  rw [Matrix.det_fin_two] at w557112
  have hind := LinearIndependent.pair_iff.mp Λ.L1.indep
  have e0 := Λ.w646646
  have e1 := Λ.hM1
  have hA : ((Λ.M 1 0 : ℝ) • Λ.L1.ω₁ + (-(Λ.M 0 0 : ℝ)) • Λ.L1.ω₂) = 0 := by
    simp only [Complex.real_smul, Complex.ofReal_intCast, Complex.ofReal_neg]
    rw [e0, e1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [w557112]; simp
    push_cast at this
    linear_combination (-Λ.L2.ω₂) * this
  have hB : ((Λ.M 1 1 : ℝ) • Λ.L1.ω₁ + (-(Λ.M 0 1 : ℝ)) • Λ.L1.ω₂) = 0 := by
    simp only [Complex.real_smul, Complex.ofReal_intCast, Complex.ofReal_neg]
    rw [e0, e1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [w557112]; simp
    push_cast at this
    linear_combination (Λ.L2.ω₁) * this
  obtain ⟨w754179, w783849⟩ := hind _ _ hA
  obtain ⟨w206190, w254759⟩ := hind _ _ hB
  have w636863 : Λ.M 0 0 = 0 := by exact_mod_cast neg_eq_zero.mp w783849
  have w791923 : Λ.M 0 1 = 0 := by exact_mod_cast neg_eq_zero.mp w254759
  apply w887837 Λ.L1
  rw [e0, w636863, w791923]
  simp

theorem w716599 (ℓ : ℕ) (hη : (v066965 Λ ℓ : ℂ) ≠ 0) (a : ℕ) (w : ℂ) (i : Fin 4) :
    Λ.w722624 i * w882505 Λ ℓ i (w / Λ.L2.ω₁) (w * ((a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁) / (v066965 Λ ℓ : ℂ)) =
      Λ.w722624 i / 2 + w * (Λ.w247127 + (a : ℂ) • Λ.w187560) i := by
  simp only [w882505, ev, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have w573381 := w940519 Λ i
  have h1 := w887837 Λ.L2
  have e := w744326 Λ i
  obtain ⟨p, hp⟩ : ∃ p, Λ.w722624 i = p := ⟨_, rfl⟩
  rw [hp] at w573381 e ⊢
  subst e
  field_simp
  ring

theorem w436110 {z : ℂ} (h : 0 < z.im) : (z⁻¹).im ≠ 0 := by
  rw [Complex.inv_im]
  have hz : z ≠ 0 := by rintro rfl; simp at h
  exact div_ne_zero (by linarith) (Complex.normSq_pos.2 hz).ne'

theorem w091070 (i : Fin 4) : (w222087 Λ i).im ≠ 0 := by
  have h1 := Λ.w950841.1
  have h2 := Λ.w244363.1
  fin_cases i
  · simpa [w222087] using h1.ne'
  · have := w436110 h1
    rw [inv_div] at this
    simpa [w222087] using this
  · simpa [w222087] using h2.ne'
  · have := w436110 h2
    rw [inv_div] at this
    simpa [w222087] using this

theorem w782634 (i : Fin 4) (ζ : ℂ) (h : Λ.w722624 i * ζ ∈ (Λ.w683382 i).lattice) :
    ∃ m k : ℤ, ζ = m + k * w222087 Λ i := by
  have a1 := w887837 Λ.L1
  have a2 := w881448 Λ.L1
  have w747348 := w887837 Λ.L2
  have w583709 := w881448 Λ.L2
  fin_cases i
  · simp only [v885827.w722624, v885827.w683382] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨m, n, ?_⟩
    simp [w222087]
    field_simp
    linear_combination -hmn
  · simp only [v885827.w722624, v885827.w683382] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨n, m, ?_⟩
    simp [w222087]
    field_simp
    linear_combination -hmn
  · simp only [v885827.w722624, v885827.w683382] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨m, n, ?_⟩
    simp [w222087]
    field_simp
    linear_combination -hmn
  · simp only [v885827.w722624, v885827.w683382] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨n, m, ?_⟩
    simp [w222087]
    field_simp
    linear_combination -hmn

theorem w325294 (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) (w740289 : |ζ.im| ≤ w733392.w556726.A.w545725 ℓ + 2)
    (h : Λ.w722624 i * ζ ∈ (Λ.w683382 i).lattice) : w312367 Λ ℓ i ζ = 0 := by
  obtain ⟨m, k, rfl⟩ := w782634 Λ i ζ h
  have hτ := w091070 Λ i
  have w588651 : ((m : ℂ) + (k : ℂ) * w222087 Λ i).im = (k : ℝ) * (w222087 Λ i).im := by simp
  rw [w588651, abs_mul] at w740289
  have hk : (k.natAbs : ℝ) ≤ (w733392.w556726.A.w545725 ℓ + 2) / |(w222087 Λ i).im| := by
    rw [le_div_iff₀ (abs_pos.2 hτ)]
    simpa [Nat.cast_natAbs, Int.cast_abs] using w740289
  have w053627 : k.natAbs ≤ w733392.w556726.A.w176945 Λ ℓ i := Nat.le_floor hk
  apply Finset.prod_eq_zero (i := k)
  · rw [Finset.mem_Icc]
    constructor <;> omega
  · have : (Real.pi : ℂ) * ((m : ℂ) + (k : ℂ) * w222087 Λ i - (k : ℂ) * w222087 Λ i) = m * Real.pi := by
      ring
    rw [this, Complex.sin_int_mul_pi]

end w207321

section Num

theorem w703408 {x : ℝ} (hx : 3200 ≤ x) : x ≤ Real.exp (x / 40) := by
  have h := Real.quadratic_le_exp_of_nonneg (x := x / 40) (by linarith)
  nlinarith

theorem w205747 {x : ℝ} (hx : 3200 ≤ x) (n : ℕ) : x ^ n ≤ Real.exp (n * x / 40) := by
  calc x ^ n ≤ Real.exp (x / 40) ^ n := pow_le_pow_left₀ (by linarith) (w703408 hx) n
    _ = Real.exp (n * x / 40) := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem w078659 (ℓ : ℕ) : ((w445784 ℓ : ℕ) : ℝ) = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 28 := by
  simp only [w445784, w407988]; push_cast; ring

theorem w231909 (ℓ : ℕ) : ((w407988 ℓ : ℕ) : ℝ) = (ℓ : ℝ) ^ 14 := by
  simp only [w407988]; push_cast; ring

theorem w338500 {L : ℝ} (hL : 46000 ≤ L) : 2 * 10 ^ 5 * L ^ 28 ≤ Real.exp L := by
  have w687945 := w205747 (x := L) (by linarith) 30
  have w831488 : 1 ≤ L := by linarith
  calc 2 * 10 ^ 5 * L ^ 28 ≤ L ^ 2 * L ^ 28 := by gcongr; nlinarith
    _ = L ^ 30 := by ring
    _ ≤ Real.exp (30 * L / 40) := by exact_mod_cast w687945
    _ ≤ Real.exp L := Real.exp_le_exp.2 (by linarith)

theorem w867532 {L N : ℝ} (hL : 46000 ≤ L) (hN : N ≤ Real.exp (L / 26000)) (w324566 : 0 ≤ N) :
    4 * L * (2 * N * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L) * Real.exp (L / 100)) ≤ Real.exp L := by
  have h32 := w205747 (x := L) (by linarith) 32
  have w831488 : 1 ≤ L := by linarith
  have hA : 4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L)) ≤ L ^ 32 := by
    have hp : L ≤ L ^ 28 := le_self_pow₀ w831488 (by norm_num)
    have h1 : 1 ≤ L ^ 28 := one_le_pow₀ w831488
    have h3 : (1 + 2 * 10 ^ 5 * L ^ 28 + L) ≤ 3 * 10 ^ 5 * L ^ 28 := by nlinarith
    calc 4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L))
        ≤ 4 * L * (2 * L * (3 * 10 ^ 5 * L ^ 28)) := by gcongr
      _ = 24 * 10 ^ 5 * L ^ 30 := by ring
      _ ≤ L ^ 2 * L ^ 30 := by gcongr; nlinarith
      _ = L ^ 32 := by ring
  have w671926 : 0 ≤ 4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L)) := by positivity
  calc 4 * L * (2 * N * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L) * Real.exp (L / 100))
      = N * (4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L))) * Real.exp (L / 100) := by ring
    _ ≤ Real.exp (L / 26000) * L ^ 32 * Real.exp (L / 100) := by gcongr
    _ ≤ Real.exp (L / 26000) * Real.exp (32 * L / 40) * Real.exp (L / 100) := by
        gcongr; exact_mod_cast h32
    _ = Real.exp (L / 26000 + 32 * L / 40 + L / 100) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp L := Real.exp_le_exp.2 (by linarith)

theorem w850281 (ℓ k : ℕ) (hℓ : 46000 ≤ ℓ) (hk : k < w445784 ℓ) :
    (k.factorial : ℝ) * Real.exp (-(14 / 10 * w687699 ℓ * w445784 ℓ) + 160 * (ℓ : ℝ) ^ 2 * w733392.w556726.A.w545725 ℓ * w407988 ℓ) /
        Real.exp (-(w687699 ℓ + ℓ)) ^ k ≤ Real.exp (-(w687699 ℓ * w445784 ℓ / 4)) := by
  have hL : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hT := w078659 ℓ
  have hD := w231909 ℓ
  have w706548 : ((w445784 ℓ : ℕ) : ℝ) ≤ Real.exp ℓ := by rw [hT]; exact w338500 hL
  have w602379 : (k : ℝ) ≤ w445784 ℓ := by exact_mod_cast hk.le
  have w532320 : (0 : ℝ) ≤ k := by positivity
  have w618006 : (k.factorial : ℝ) ≤ Real.exp (k * ℓ) := by
    have h1 : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    calc (k.factorial : ℝ) ≤ (k : ℝ) ^ k := h1
      _ ≤ Real.exp ℓ ^ k := pow_le_pow_left₀ w532320 (w602379.trans w706548) k
      _ = Real.exp (k * ℓ) := by rw [← Real.exp_nat_mul]
  have hR : Real.exp (-(w687699 ℓ + ℓ)) ^ k = Real.exp (-(k * (w687699 ℓ + ℓ))) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hR, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
  have hpos : 0 < Real.exp (-(14 / 10 * w687699 ℓ * w445784 ℓ) + 160 * (ℓ : ℝ) ^ 2 * w733392.w556726.A.w545725 ℓ * w407988 ℓ) :=
    Real.exp_pos _
  calc (k.factorial : ℝ) * Real.exp (-(14 / 10 * w687699 ℓ * w445784 ℓ) + 160 * (ℓ : ℝ) ^ 2 * w733392.w556726.A.w545725 ℓ * w407988 ℓ) *
        Real.exp (k * (w687699 ℓ + ℓ))
      ≤ Real.exp (k * ℓ) * Real.exp (-(14 / 10 * w687699 ℓ * w445784 ℓ) + 160 * (ℓ : ℝ) ^ 2 * w733392.w556726.A.w545725 ℓ * w407988 ℓ) *
        Real.exp (k * (w687699 ℓ + ℓ)) := by gcongr
    _ = Real.exp (k * (w687699 ℓ + 2 * ℓ) - 14 / 10 * w687699 ℓ * w445784 ℓ +
          160 * (ℓ : ℝ) ^ 2 * w733392.w556726.A.w545725 ℓ * w407988 ℓ) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(w687699 ℓ * w445784 ℓ / 4)) := by
        apply Real.exp_le_exp.2
        have hρ : 0 ≤ w687699 ℓ + 2 * ℓ := by unfold w687699; positivity
        have h1 : (k : ℝ) * (w687699 ℓ + 2 * ℓ) ≤ w445784 ℓ * (w687699 ℓ + 2 * ℓ) :=
          mul_le_mul_of_nonneg_right w602379 hρ
        simp only [w687699, w733392.w556726.A.w545725] at h1 ⊢
        rw [hT, hD]
        set L : ℝ := (ℓ : ℝ)
        have w831488 : 1 ≤ L := by linarith
        have h23 : L ^ 23 ≤ L ^ 30 := pow_le_pow_right₀ w831488 (by norm_num)
        have w846214 : 40 * L ^ 29 ≤ L ^ 30 := by
          have : L ^ 30 = L * L ^ 29 := by ring
          rw [this]; gcongr; linarith
        nlinarith

end Num

section Main

variable {l : ℂ} (Λ : v885827 l)

theorem w880545 {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ} {l1 : K1}
    {r : Fin 3 → K1} (H : v724991 Λ ℓ K1 ι l1 r) : (Λ.N : ℝ) ≤ Real.exp (ℓ / 26000) := by
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (w817673 Λ)
  have w463900 : 0 ≤ Real.log (6 * (Λ.N : ℝ)) := Real.log_nonneg (by linarith)
  have hh : 0 ≤ v818239 l1 := w733392.w556726.w457279.w663510 l1
  have w110546 : (1 : ℝ) ≤ (Module.finrank ℚ K1 : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Module.finrank_pos (R := ℚ) (M := K1)).ne'
  have hd := H.hd
  have h0 : v750528 l1 Λ.N = 3 * v818239 l1 + 26 * Real.log (6 * (Λ.N : ℝ)) := rfl
  rw [h0] at hd
  have w406896 : Real.log (6 * (Λ.N : ℝ)) ≤ ℓ / 26000 := by nlinarith
  have w911673 : 6 * (Λ.N : ℝ) ≤ Real.exp (ℓ / 26000) := by
    rw [← Real.log_le_iff_le_exp (by linarith)]; exact w406896
  linarith

end Main

section Proof

theorem w363882 {l : ℂ} (Λ : v885827 l) (E : ℝ) (h1 : ‖Λ.L1.ω₁‖⁻¹ ≤ E)
    (h2 : ‖Λ.L2.ω₁‖⁻¹ ≤ E) (i : Fin 4) : ‖Λ.w722624 i‖⁻¹ ≤ E := by
  have r1 := Λ.w950841.2.2
  have r2 := Λ.w244363.2.2
  have a1 := w887837 Λ.L1
  have w747348 := w887837 Λ.L2
  have w087246 : ‖Λ.L1.ω₁‖ ≤ ‖Λ.L1.ω₂‖ := by
    rw [norm_div, le_div_iff₀ (norm_pos_iff.2 a1)] at r1; linarith
  have w105579 : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L2.ω₂‖ := by
    rw [norm_div, le_div_iff₀ (norm_pos_iff.2 w747348)] at r2; linarith
  fin_cases i
  · simpa [v885827.w722624] using h1
  · simp only [v885827.w722624]
    simpa using (inv_anti₀ (norm_pos_iff.2 a1) w087246).trans h1
  · simpa [v885827.w722624] using h2
  · simp only [v885827.w722624]
    simpa using (inv_anti₀ (norm_pos_iff.2 w747348) w105579).trans h2

theorem w730047 {l : ℂ} (Λ : v885827 l) (a : ℕ) (B : ℝ) (hB : ∀ i j, |(Λ.M i j : ℝ)| ≤ B)
    (hB1 : 1 ≤ B) (i : Fin 4) : ‖(Λ.w247127 + (a : ℂ) • Λ.w187560) i‖ ≤ B * (1 + a) := by
  have ha : (0 : ℝ) ≤ a := by positivity
  have key : ∀ m n : ℤ, |(m : ℝ)| ≤ B → |(n : ℝ)| ≤ B → ‖(m : ℂ) + (a : ℂ) * (n : ℂ)‖ ≤ B * (1 + a) := by
    intro m n hm hn
    calc ‖(m : ℂ) + (a : ℂ) * (n : ℂ)‖ ≤ ‖(m : ℂ)‖ + ‖(a : ℂ)‖ * ‖(n : ℂ)‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ B + a * B := by
          rw [Complex.norm_intCast, Complex.norm_intCast, Complex.norm_natCast]; gcongr
      _ = B * (1 + a) := by ring
  fin_cases i
  · simpa [v885827.w247127, v885827.w187560, v885827.w309980] using key _ _ (hB 0 0) (hB 0 1)
  · simpa [v885827.w247127, v885827.w187560, v885827.w309980] using key _ _ (hB 1 0) (hB 1 1)
  · simp [v885827.w247127, v885827.w187560, v885827.w309980]; nlinarith
  · simp [v885827.w247127, v885827.w187560, v885827.w309980]; nlinarith

theorem w946793 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Real.exp (-(20 * (ℓ : ℝ) ^ 2 * w733392.w556726.A.w545725 ℓ)) ≤ (4 * (ℓ : ℝ)) ^ (-(5 * (ℓ : ℝ) * w733392.w556726.A.w545725 ℓ)) := by
  have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [Real.rpow_def_of_pos (by positivity)]
  apply Real.exp_le_exp.2
  have w463900 : Real.log (4 * ℓ) ≤ 4 * ℓ := Real.log_le_self (by positivity)
  have hY : 0 ≤ 5 * (ℓ : ℝ) * w733392.w556726.A.w545725 ℓ := by unfold w733392.w556726.A.w545725; positivity
  nlinarith

set_option maxHeartbeats 400000 in
theorem w860791 (w032940 : w400043) (h2f : w240517) (h2g : w311539) (w658379 : w467504) (w508974 : w266832) : w436334 := by
  intro l Λ ℓ K1 _ _ ι l1 r H F w795580 w740289 a ha k hk
  have w006114 := H.w006114
  have w848464 : 1 ≤ ℓ := le_trans (by norm_num) w006114
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast w006114
  have w122429 : (0 : ℝ) < ℓ := by linarith
  obtain ⟨he1, w441559⟩ := w032940 l Λ ℓ K1 ι l1 r H
  obtain ⟨-, hf2⟩ := h2f l Λ ℓ K1 ι l1 r H
  have hg := h2g l Λ ℓ K1 ι l1 r H
  have w729679 := w880545 Λ H
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (w817673 Λ)
  have w404379 : (a : ℝ) ≤ w445784 ℓ := by exact_mod_cast ha
  have hT := w078659 ℓ
  have w404670 : (0 : ℝ) ≤ w445784 ℓ := by positivity
  have hB1 : (1 : ℝ) ≤ 2 * Λ.N * ℓ := by nlinarith
  have w347809 : (1 : ℝ) ≤ 2 * Λ.N * ℓ * (1 + w445784 ℓ + ℓ) :=
    one_le_mul_of_one_le_of_one_le hB1 (by linarith)
  obtain ⟨R, w726349⟩ : ∃ R : ℝ, R = Real.exp (-(w687699 ℓ + ℓ)) := ⟨_, rfl⟩
  have w221876 : 0 < R := by rw [w726349]; exact Real.exp_pos _
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (ℓ / 100) := ⟨_, rfl⟩
  have w076856 : 0 < E := by rw [hE]; exact Real.exp_pos _
  rw [← hE] at he1 w441559
  obtain ⟨w702044, w594884⟩ : ∃ w702044 : ℝ, w702044 = 2 * Λ.N * ℓ * (1 + w445784 ℓ + ℓ) * E := ⟨_, rfl⟩
  have w653668 : 4 * ℓ * w702044 ≤ Real.exp ℓ := by
    rw [w594884, hT, hE]; exact w867532 hℓ w729679 (by linarith)
  have w152082 : E ≤ w702044 := by rw [w594884]; exact le_mul_of_one_le_left w076856.le w347809
  have w942115 : 0 < v153280 ℓ := Real.exp_pos _
  have hrr1 : v153280 ℓ ≤ 1 := Real.exp_le_one_iff.2 (by unfold w687699; nlinarith)
  have w314317 : 1 / (4 * (ℓ : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hRK : R * w702044 ≤ 1 / (4 * ℓ) * v153280 ℓ := by
    have hR' : R = v153280 ℓ * Real.exp (-ℓ) := by
      rw [w726349, v153280, ← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (-ℓ) * w702044 ≤ 1 / (4 * ℓ) := by
      rw [le_div_iff₀ (by positivity), Real.exp_neg]
      have : (Real.exp ℓ)⁻¹ * w702044 * (4 * ℓ) = (4 * ℓ * w702044) / Real.exp ℓ := by ring
      rw [this]
      exact div_le_one_of_le₀ w653668 (Real.exp_pos _).le
    rw [hR']
    calc v153280 ℓ * Real.exp (-ℓ) * w702044 = v153280 ℓ * (Real.exp (-ℓ) * w702044) := by ring
      _ ≤ v153280 ℓ * (1 / (4 * ℓ)) := by gcongr
      _ = 1 / (4 * ℓ) * v153280 ℓ := by ring
  have w955511 : R * w702044 ≤ v153280 ℓ := hRK.trans (mul_le_of_le_one_left w942115.le w314317)
  have w794187 : R * w702044 ≤ 1 / (4 * ℓ) := hRK.trans (mul_le_of_le_one_right (by positivity) hrr1)
  obtain ⟨w016332, w659589⟩ : ∃ w016332 : ℝ,
      w016332 = Real.exp (-(14 / 10 * w687699 ℓ * w445784 ℓ) + 160 * (ℓ : ℝ) ^ 2 * w733392.w556726.A.w545725 ℓ * w407988 ℓ) :=
    ⟨_, rfl⟩
  have w458178 : 0 < v066965 Λ ℓ := by
    unfold v066965
    have := norm_pos_iff.2 (w887837 Λ.L2)
    positivity
  have hη : (v066965 Λ ℓ : ℂ) ≠ 0 := by exact_mod_cast w458178.ne'
  have key : ∀ w : ℂ, ‖w‖ ≤ R →
      w ∈ w752047 Λ (fun i => Λ.w722624 i / 2) (Λ.w247127 + (a : ℂ) • Λ.w187560) ∧
      ‖MvPolynomial.eval (Λ.v034202 fun i => Λ.w722624 i / 2 + w * (Λ.w247127 + (a : ℂ) • Λ.w187560) i)
        (w843103 (MvPolynomial.map (Int.castRingHom ℂ) F))‖ ≤ w016332 := by
    intro w hw
    have w554030 := w716599 Λ ℓ hη a w
    obtain ⟨t, ht⟩ : ∃ t : ℂ, t = w / Λ.L2.ω₁ := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : ℂ, s = w * ((a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁) / (v066965 Λ ℓ : ℂ) := ⟨_, rfl⟩
    rw [← ht, ← hs] at w554030
    have hzt : ∀ i, ‖w882505 Λ ℓ i t s - 1 / 2‖ ≤ 1 / (4 * ℓ) := by
      intro i
      have w731994 := w940519 Λ i
      have hsub : w882505 Λ ℓ i t s - 1 / 2 = w * (Λ.w247127 + (a : ℂ) • Λ.w187560) i / Λ.w722624 i := by
        have := w554030 i
        rw [eq_div_iff w731994]
        linear_combination this
      rw [hsub, norm_div, norm_mul, div_eq_mul_inv]
      have h1 := w730047 Λ a (2 * Λ.N * ℓ) hg hB1 i
      have h2 := w363882 Λ E he1 w441559 i
      calc ‖w‖ * ‖(Λ.w247127 + (a : ℂ) • Λ.w187560) i‖ * ‖Λ.w722624 i‖⁻¹
          ≤ R * (2 * Λ.N * ℓ * (1 + a)) * E :=
            mul_le_mul (mul_le_mul hw h1 (norm_nonneg _) w221876.le) h2 (by positivity) (by positivity)
        _ = R * (2 * Λ.N * ℓ * (1 + a) * E) := by ring
        _ ≤ R * w702044 := by
          have h3 : 1 + (a : ℝ) ≤ 1 + w445784 ℓ + ℓ := by linarith
          rw [w594884]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h3 (by positivity)) w076856.le) w221876.le
        _ ≤ 1 / (4 * ℓ) := w794187
    have w802162 : ‖t‖ ≤ v153280 ℓ := by
      rw [ht, norm_div, div_eq_mul_inv]
      calc ‖w‖ * ‖Λ.L2.ω₁‖⁻¹ ≤ R * E := mul_le_mul hw w441559 (by positivity) w221876.le
        _ ≤ R * w702044 := by gcongr
        _ ≤ v153280 ℓ := w955511
    have w718680 : ‖s‖ ≤ v153280 ℓ := by
      have w516342 : ‖(v066965 Λ ℓ : ℂ)‖ = ‖Λ.L2.ω₁‖ / (2 * Λ.N * ℓ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg w458178.le]; rfl
      have hτ : ‖(a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ w445784 ℓ + ℓ := by
        calc ‖(a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ ‖(a : ℂ)‖ + ‖Λ.L2.ω₂ / Λ.L2.ω₁‖ := norm_sub_le _ _
          _ ≤ w445784 ℓ + ℓ := by rw [Complex.norm_natCast]; linarith
      have hb := norm_pos_iff.2 (w887837 Λ.L2)
      have w238911 : (0 : ℝ) < 2 * Λ.N * ℓ := by linarith
      calc ‖s‖ = ‖w‖ * ‖(a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁‖ * (2 * Λ.N * ℓ) * ‖Λ.L2.ω₁‖⁻¹ := by
            rw [hs, norm_div, norm_mul, w516342]; field_simp
        _ ≤ R * (w445784 ℓ + ℓ) * (2 * Λ.N * ℓ) * E := by gcongr
        _ = R * (2 * Λ.N * ℓ * (w445784 ℓ + ℓ) * E) := by ring
        _ ≤ R * w702044 := by
          have h3 : (w445784 ℓ : ℝ) + ℓ ≤ 1 + w445784 ℓ + ℓ := by linarith
          rw [w594884]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h3 (by positivity)) w076856.le) w221876.le
        _ ≤ v153280 ℓ := w955511
    have hS : ∀ i, Real.exp (-(20 * (ℓ : ℝ) ^ 2 * w733392.w556726.A.w545725 ℓ)) ≤
        ‖w312367 Λ ℓ i (w882505 Λ ℓ i t s)‖ :=
      fun i => (w946793 ℓ w848464).trans (w658379 l Λ ℓ K1 ι l1 r H i _ (hzt i))
    have hoff : ∀ i, Λ.w722624 i * w882505 Λ ℓ i t s ∉ (Λ.w683382 i).lattice := by
      intro i hm
      have hY : 1 / (4 * (ℓ : ℝ)) ≤ w733392.w556726.A.w545725 ℓ + 2 := by
        have : 0 ≤ w733392.w556726.A.w545725 ℓ := by unfold w733392.w556726.A.w545725; positivity
        linarith
      have w588651 : |(w882505 Λ ℓ i t s).im| ≤ w733392.w556726.A.w545725 ℓ + 2 := by
        have e1 : (w882505 Λ ℓ i t s - 1 / 2).im = (w882505 Λ ℓ i t s).im := by simp
        have := Complex.abs_im_le_norm (w882505 Λ ℓ i t s - 1 / 2)
        rw [e1] at this
        linarith [hzt i]
      have h0 := w325294 Λ ℓ i _ w588651 hm
      have := hS i
      rw [h0, norm_zero] at this
      exact absurd this (not_le.2 (Real.exp_pos _))
    refine ⟨?_, ?_⟩
    · simp only [w752047, Set.mem_ofPred_eq]
      intro i
      rw [← w554030 i]
      exact hoff i
    · have heq := w508974 l Λ ℓ F t s w795580 hoff
      have hG : MvPolynomial.eval (Λ.v034202 fun i => Λ.w722624 i / 2 + w * (Λ.w247127 + (a : ℂ) • Λ.w187560) i)
            (w843103 (MvPolynomial.map (Int.castRingHom ℂ) F)) =
          MvPolynomial.aeval (Λ.v034202 fun i => Λ.w722624 i * w882505 Λ ℓ i t s)
            (w843103 (MvPolynomial.map (Int.castRingHom ℂ) F)) := by
        have hf : (fun i => Λ.w722624 i / 2 + w * (Λ.w247127 + (a : ℂ) • Λ.w187560) i) =
            fun i => Λ.w722624 i * w882505 Λ ℓ i t s := funext fun i => (w554030 i).symm
        rw [hf]
        rfl
      rw [hG]
      have hp0 : 0 < Real.exp (-(160 * (ℓ : ℝ) ^ 2 * w733392.w556726.A.w545725 ℓ * w407988 ℓ)) := Real.exp_pos _
      have hP : Real.exp (-(160 * (ℓ : ℝ) ^ 2 * w733392.w556726.A.w545725 ℓ * w407988 ℓ)) ≤
          ‖∏ i, w312367 Λ ℓ i (w882505 Λ ℓ i t s) ^ (2 * w407988 ℓ)‖ := by
        rw [norm_prod]
        simp_rw [norm_pow]
        calc Real.exp (-(160 * (ℓ : ℝ) ^ 2 * w733392.w556726.A.w545725 ℓ * w407988 ℓ))
            = ∏ _i : Fin 4, Real.exp (-(20 * (ℓ : ℝ) ^ 2 * w733392.w556726.A.w545725 ℓ)) ^ (2 * w407988 ℓ) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
                ← Real.exp_nat_mul]
              congr 1; push_cast; ring
          _ ≤ ∏ i, ‖w312367 Λ ℓ i (w882505 Λ ℓ i t s)‖ ^ (2 * w407988 ℓ) :=
              Finset.prod_le_prod₀ (fun i _ => by positivity)
                (fun i _ => pow_le_pow_left₀ (by positivity) (hS i) _)
      have w402477 := w740289 t s w802162 w718680
      rw [heq, norm_mul] at w402477
      have w094430 := lt_of_lt_of_le hp0 hP
      calc _ ≤ Real.exp (-(14 / 10 * w687699 ℓ * w445784 ℓ)) /
              ‖∏ i, w312367 Λ ℓ i (w882505 Λ ℓ i t s) ^ (2 * w407988 ℓ)‖ := by
            rw [le_div_iff₀ w094430]; linarith
        _ ≤ Real.exp (-(14 / 10 * w687699 ℓ * w445784 ℓ)) /
              Real.exp (-(160 * (ℓ : ℝ) ^ 2 * w733392.w556726.A.w545725 ℓ * w407988 ℓ)) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le hp0 hP
        _ = w016332 := by rw [w659589, ← Real.exp_sub]; congr 1; ring
  have hsub : Metric.closedBall (0 : ℂ) R ⊆ w752047 Λ (fun i => Λ.w722624 i / 2) (Λ.w247127 + (a : ℂ) • Λ.w187560) :=
    fun w hw => (key w (mem_closedBall_zero_iff.1 hw)).1
  have hdc : DiffContOnCl ℂ (fun w => MvPolynomial.eval
      (Λ.v034202 fun i => Λ.w722624 i / 2 + w * (Λ.w247127 + (a : ℂ) • Λ.w187560) i)
      (w843103 (MvPolynomial.map (Int.castRingHom ℂ) F))) (Metric.ball 0 R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0 : ℂ) w221876.ne']
    exact (w757101 Λ (fun i => Λ.w722624 i / 2) (Λ.w247127 + (a : ℂ) • Λ.w187560) _).mono hsub
  have hC : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖MvPolynomial.eval
      (Λ.v034202 fun i => Λ.w722624 i / 2 + w * (Λ.w247127 + (a : ℂ) • Λ.w187560) i)
      (w843103 (MvPolynomial.map (Int.castRingHom ℂ) F))‖ ≤ w016332 :=
    fun w hw => (key w (by rw [mem_sphere_zero_iff_norm] at hw; exact hw.le)).2
  have w680367 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k w221876 hdc hC
  have w152636 : w868153 Λ F a k = iteratedDeriv k (fun w => MvPolynomial.eval
      (Λ.v034202 fun i => Λ.w722624 i / 2 + w * (Λ.w247127 + (a : ℂ) • Λ.w187560) i)
      (w843103 (MvPolynomial.map (Int.castRingHom ℂ) F))) 0 := by
    rw [w544494 Λ (fun i => Λ.w722624 i / 2) (Λ.w247127 + (a : ℂ) • Λ.w187560) _ k 0
      (hsub (Metric.mem_closedBall_self w221876.le))]
    simp [w868153, v885827.v918797]
  rw [w152636]
  refine w680367.trans ?_
  rw [w659589, w726349]
  exact w850281 ℓ k w006114 hk

end Proof

end

end w733392.w556726.w629660
