import P.M62208
import P.M01412
import P.M02420

section

noncomputable section

namespace w403962.w179356.v298554.w692081
open _root_.w351061

theorem w808776 (h y c : ℕ) : w719260 h y + c ≤ w719260 h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    show 2 ^ w719260 h y + c ≤ 2 ^ w719260 h (y + c)
    have key : ∀ a b : ℕ, 0 < a → c + 1 ≤ b → a + c ≤ a * b := fun a b ha hb => by nlinarith
    calc 2 ^ w719260 h y + c ≤ 2 ^ w719260 h y * 2 ^ c :=
          key _ _ (Nat.two_pow_pos _) Nat.lt_two_pow_self
      _ = 2 ^ (w719260 h y + c) := (pow_add _ _ _).symm
      _ ≤ 2 ^ w719260 h (y + c) := Nat.pow_le_pow_right two_pos ih

theorem w834081 (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : w719260 h y ≤ w719260 h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (w808776 h y c)

theorem w661786 (g : ℕ) : g ^ g ≤ 2 ^ (g * g) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le g

theorem w167848 (g : ℕ) : w179356.w411380.w771552 g < 2 ^ (g + 4) ^ 2 := by
  unfold w179356.w411380.w771552 w693281.w153122
  have hP : g + 1 ≤ 2 ^ g := Nat.lt_two_pow_self
  have hQ : g ^ g ≤ (2 ^ g) ^ g := Nat.pow_le_pow_left Nat.lt_two_pow_self.le g
  have hsq : (g + 4) ^ 2 = g * g + g * 8 + 16 := by ring
  have w354342 : 2 ^ (g + 4) ^ 2 = (2 ^ g) ^ g * (2 ^ g) ^ 8 * 2 ^ 16 := by
    rw [hsq, pow_add, pow_add, pow_mul, pow_mul]
  rw [w354342]
  generalize 2 ^ g = P at hP hQ ⊢
  have hP1 : 1 ≤ P := by omega
  have w146387 : 1 ≤ P ^ g := Nat.one_le_pow _ _ hP1
  have h3 : (g + 1) ^ 3 ≤ P ^ 8 := (Nat.pow_le_pow_left hP 3).trans
      (Nat.pow_le_pow_right hP1 (by norm_num))
  have w643135 : P ≤ P ^ 8 := by simpa using Nat.pow_le_pow_right hP1 (show 1 ≤ 8 by norm_num)
  have h1 : g ^ g * (g + 1) ≤ P ^ g * P ^ 8 := Nat.mul_le_mul hQ (hP.trans w643135)
  have w376869 : P ^ 8 ≤ P ^ g * P ^ 8 := Nat.le_mul_of_pos_left _ w146387
  have w306891 : (2 : ℕ) ^ 16 = 65536 := by norm_num
  rw [w306891]
  generalize g ^ g * (g + 1) = a at h1 ⊢
  generalize (g + 1) ^ 3 = b at h3 ⊢
  generalize P ^ g * P ^ 8 = X at h1 w376869 ⊢
  omega

theorem w230112 (g A : ℕ) (hA : A = w719260 5 (6 * (g + 4) ^ 4 + 24)) :
    (3 ^ A + 1) ^ (g ^ g) ≤ w719260 6 (7 * (g + 4) ^ 4) := by
  have hy : 6 * (g + 4) ^ 4 + 24 + (1 + g * g) ≤ 7 * (g + 4) ^ 4 := by
    have h4 : (g + 4) ^ 4 = (g + 4) ^ 2 * (g + 4) ^ 2 := by ring
    have h2 : g * g + 16 ≤ (g + 4) ^ 2 := by nlinarith
    have w306891 : 16 * (g + 4) ^ 2 ≤ (g + 4) ^ 2 * (g + 4) ^ 2 := Nat.mul_le_mul_right _ (by omega)
    rw [h4]
    generalize (g + 4) ^ 2 = Z at h2 w306891 ⊢
    generalize Z * Z = W at w306891 ⊢
    omega
  generalize 6 * (g + 4) ^ 4 + 24 = y at hy hA
  generalize 7 * (g + 4) ^ 4 = y' at hy
  have w574061 : A = 2 ^ w719260 4 y := hA
  have w727708 : w719260 6 y' = 2 ^ w719260 5 y' := rfl
  have w046404 : w719260 5 y' = 2 ^ w719260 4 y' := rfl
  have hT : w719260 4 y + (1 + g * g) ≤ w719260 4 y' := (w808776 4 y _).trans (w834081 4 hy)
  rw [w727708, w046404, w574061]
  generalize w719260 4 y = B at hT
  generalize w719260 4 y' = B' at hT
  have w341115 : 3 ^ 2 ^ B + 1 ≤ 4 ^ 2 ^ B :=
    Nat.pow_lt_pow_left (by norm_num : 3 < 4) (Nat.two_pow_pos B).ne'
  have h4 : (4 ^ 2 ^ B) ^ (g ^ g) = 2 ^ (2 * (2 ^ B * g ^ g)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
  have hgg : 2 * (2 ^ B * g ^ g) ≤ 2 ^ B' := by
    calc 2 * (2 ^ B * g ^ g) ≤ 2 ^ 1 * (2 ^ B * 2 ^ (g * g)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (w661786 g))
      _ = 2 ^ (B + (1 + g * g)) := by rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ B' := Nat.pow_le_pow_right two_pos hT
  calc (3 ^ 2 ^ B + 1) ^ (g ^ g) ≤ (4 ^ 2 ^ B) ^ (g ^ g) := Nat.pow_le_pow_left w341115 _
    _ = 2 ^ (2 * (2 ^ B * g ^ g)) := h4
    _ ≤ 2 ^ 2 ^ B' := Nat.pow_le_pow_right two_pos hgg

end w403962.w179356.v298554.w692081

namespace w403962.w179356.v298554
open _root_.NumberField Module w702762 _root_.w351061
  w179356.v298554.w692081

theorem w903958 : w692081 := by
  intro discriminant generated count g d w375690 m M hm hmM
  classical
  cases d with
  | zero =>
    have hS : {K : w061165 | finrank ℚ K.1 = 0 ∧ (discr K.1).natAbs ≤ M ∧
        ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m} = ∅ := by
      ext K
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h
      exact absurd h (Module.finrank_pos).ne'
    rw [hS]
    refine ⟨Set.finite_empty, ?_⟩
    rw [Set.ncard_empty, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  | succ n =>
    set N : ℕ := Fintype.card (Fin (n + 1) → Fin (n + 1)) with hN
    have hg0 : 0 < g := by omega
    have hn : n ≤ g := by omega
    have w762611 : N ≤ g ^ g := by
      have hN' : N = (n + 1) ^ (n + 1) := by
        simp only [hN, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hN']
      exact (Nat.pow_le_pow_left w375690 _).trans (Nat.pow_le_pow_right hg0 w375690)
    have hcs : w179356.w411380.w771552 g < 2 ^ (g + 4) ^ 2 :=
        w692081.w167848 g
    have w790653 : N * (g + 1) < 2 ^ (g + 4) ^ 2 := by
      have : N * (g + 1) ≤ w179356.w411380.w771552 g := by
        unfold w179356.w411380.w771552
        exact (Nat.mul_le_mul_right _ w762611).trans
            ((Nat.le_add_right _ (2 * g)).trans (Nat.le_add_right _ _))
      omega
    have w798568 : w693281.w153122 (n + 1) ≤
        w693281.w153122 g := by
      unfold w693281.w153122
      exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 3)
    have w302204 : 2 * (n + 1) + w693281.w153122 (n + 1) < 2 ^ (g + 4) ^ 2 :=
        by
      have : 2 * (n + 1) + w693281.w153122 (n + 1) ≤
          w179356.w411380.w771552 g := by
        unfold w179356.w411380.w771552
        omega
      omega
    have w612204 : ((2 ^ (g + 4) ^ 2 : ℕ) : ℝ) = (2 : ℝ) ^ (g + 4) ^ 2 := by push_cast; rfl
    have hS1 : (1 : ℝ) ≤ (2 : ℝ) ^ (g + 4) ^ 2 := one_le_pow₀ (by norm_num)
    obtain ⟨A, hA⟩ : ∃ A, A = w719260 5 (6 * (g + 4) ^ 4 + 24) := ⟨_, rfl⟩
    have w548704 : 1 ≤ A := by
      rw [hA, show w719260 5 (6 * (g + 4) ^ 4 + 24) = 2 ^ w719260 4 (6 * (g + 4) ^ 4 + 24) from rfl]
      exact Nat.one_le_two_pow
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (le_trans hm hmM)
    have w646646 : (0 : ℝ) < M := by linarith
    have w260099 : 0 ≤ Real.log M := Real.log_nonneg hM1
    set J : ℝ := (A : ℝ) + Real.log M with w513829
    have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast w548704
    have w178129 : 1 + Real.log M ≤ J := by rw [w513829]; linarith
    have w662867 : ((w719260 5 (6 * (g + 4) ^ 4 + 24) : ℕ) : ℝ) ≤ J := by
      rw [← hA, w513829]; linarith
    have w430291 : (m : ℝ) ≤ Real.exp J := by
      have h1 : (m : ℝ) ≤ M := by exact_mod_cast hmM
      have h2 : Real.exp (Real.log M) = M := Real.exp_log w646646
      have h3 : Real.exp (Real.log M) ≤ Real.exp J := Real.exp_le_exp.mpr (by linarith)
      linarith
    set P : w061165 → Prop := fun K => finrank ℚ K.1 = n + 1 ∧ (discr K.1).natAbs ≤ M ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m with hP
    have hgen : ∀ K : w061165, P K → ∃ α : (Fin (n + 1) → Fin (n + 1)) → K.1,
        IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨
          ∃ z, w290609.v379691 m π z ∧ ‖z‖ ≤ Real.exp ((2 : ℝ) ^ (g + 4) ^ 2 * J) ∧
            z 0 = w290609.w647378.v243971 K (α π) := by
      intro K hK
      obtain ⟨hd, hD, hp⟩ := hK
      obtain ⟨α, hα, w159613⟩ := generated n K.1 (w290609.w647378.v243971 K) m hd
        (fun x => discriminant K.1 (w290609.w647378.v243971 K) m x hp)
      refine ⟨α, hα, fun π => ?_⟩
      rcases w159613 π with h0 | ⟨z, hz, w815141, w333658⟩
      · exact Or.inl h0
      · refine Or.inr ⟨z, hz, le_trans w815141 (Real.exp_le_exp.mpr ?_), w333658⟩
        have hD1 := w290609.w647378.w678574 K.1
        have w696391 : |(discr K.1 : ℝ)| ≤ M := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]
          exact_mod_cast hD
        have w463900 : Real.log |(discr K.1 : ℝ)| ≤ Real.log M := Real.log_le_log (by linarith) w696391
        have w823810 : 0 ≤ Real.log |(discr K.1 : ℝ)| := Real.log_nonneg hD1
        have w387794 : ((2 * (n + 1) + w693281.w153122 (n + 1) : ℕ) : ℝ) ≤ (2
            : ℝ) ^ (g + 4) ^ 2 := by
          rw [← w612204]; exact_mod_cast w302204.le
        calc ((2 * (n + 1) + w693281.w153122 (n + 1) : ℕ) : ℝ) * (1 +
            Real.log |(discr K.1 : ℝ)|)
            ≤ (2 : ℝ) ^ (g + 4) ^ 2 * (1 + Real.log |(discr K.1 : ℝ)|) :=
              mul_le_mul_of_nonneg_right w387794 (by linarith)
          _ ≤ (2 : ℝ) ^ (g + 4) ^ 2 * J := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    choose α w625108 w013706 using hgen
    let γ : w061165 → (Fin (n + 1) → Fin (n + 1)) → ℂ := fun K π =>
      if h : P K then w290609.w647378.v243971 K (α K h π) else 0
    have hinj : Set.InjOn γ {K | P K} := by
      intro K₁ h₁ K₂ h₂ hg
      have h₁' : P K₁ := h₁
      have h₂' : P K₂ := h₂
      have w107972 : (fun π => (α K₁ h₁' π : AlgebraicClosure ℚ)) = fun π =>
          (α K₂ h₂' π : AlgebraicClosure ℚ) := by
        funext π
        have := congrFun hg π
        have e₁ : γ K₁ π = w290609.w647378.v243971 K₁ (α K₁ h₁' π) := dite_eq_left h₁'
        have e₂ : γ K₂ π = w290609.w647378.v243971 K₂ (α K₂ h₂' π) := dite_eq_left h₂'
        rw [e₁, e₂] at this
        exact w290609.w647378.v965315.toRingHom.injective this
      apply Subtype.ext
      rw [w290609.w647378.w070944 K₁ _ (w625108 K₁ h₁'),
          w290609.w647378.w070944 K₂ _ (w625108 K₂ h₂'), w107972]
    set E : ℝ := Real.exp (J / (2 : ℝ) ^ (g + 4) ^ 2) with hE
    have hbound : ∀ t : Finset w061165, ↑t ⊆ {K | P K} → (t.card : ℝ) ≤ (E + 1) ^ N := by
      intro t ht
      let T : (Fin (n + 1) → Fin (n + 1)) → Finset ℂ := fun π => (t.image fun K => γ K π).erase 0
      have hT : ∀ π, ((T π).card : ℝ) ≤ E := by
        intro π
        refine count g n m π J (T π) hn w662867 hm w430291 fun y hy => ?_
        simp only [T, Finset.mem_erase, Finset.mem_image] at hy
        obtain ⟨hy0, K, hK, rfl⟩ := hy
        have hPK : P K := ht hK
        simp only [γ, dite_eq_left hPK] at hy0 ⊢
        rcases w013706 K hPK π with h0 | ⟨z, hz, w815141, w333658⟩
        · exact absurd (by rw [h0, map_zero] :
                             w290609.w647378.v243971 K (α K hPK π) = 0) hy0
        · exact ⟨z, hz, w815141, w333658⟩
      have hsub : t.image γ ⊆ Fintype.piFinset fun π => insert 0 (T π) := by
        intro y hy
        obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hy
        rw [Fintype.mem_piFinset]
        intro π
        by_cases h0 : γ K π = 0
        · rw [h0]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h0, Finset.mem_image_of_mem _ hK⟩)
      have hcard : t.card = (t.image γ).card :=
        (Finset.card_image_of_injOn (fun K₁ h₁ K₂ h₂ => hinj (ht h₁) (ht h₂))).symm
      have h1 : ((t.image γ).card : ℝ) ≤ ∏ π, ((insert 0 (T π)).card : ℝ) := by
        have := Finset.card_le_card hsub
        rw [Fintype.card_piFinset] at this
        exact_mod_cast this
      have h2 : ∏ π, ((insert 0 (T π)).card : ℝ) ≤ ∏ w423293 : Fin (n + 1) → Fin (n + 1), (E + 1) := by
        refine Finset.prod_le_prod₀ (fun π _ => Nat.cast_nonneg _) fun π _ => ?_
        have := Finset.card_insert_le (0 : ℂ) (T π)
        have h3 : ((insert 0 (T π)).card : ℝ) ≤ (T π).card + 1 := by exact_mod_cast this
        linarith [hT π]
      rw [Finset.prod_const, Finset.card_univ, ← hN] at h2
      rw [hcard]
      linarith
    set R : ℝ := (M : ℝ) ^ (1 / (2 : ℝ) ^ (g + 4) ^ 2) with hR
    have hR1 : 1 ≤ R := Real.one_le_rpow hM1 (by positivity)
    have w536535 : Real.exp A ≤ (3 : ℝ) ^ A := by
      rw [← mul_one (A : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) A
    have w313138 : E + 1 ≤ ((3 : ℝ) ^ A + 1) * R := by
      have hsplit : J / (2 : ℝ) ^ (g + 4) ^ 2 =
          A / (2 : ℝ) ^ (g + 4) ^ 2 + Real.log M * (1 / (2 : ℝ) ^ (g + 4) ^ 2) := by
        rw [w513829, add_div, mul_one_div]
      have w147365 : Real.exp (Real.log M * (1 / (2 : ℝ) ^ (g + 4) ^ 2)) = R := by
        rw [hR, Real.rpow_def_of_pos w646646]
      have hAs : (A : ℝ) / (2 : ℝ) ^ (g + 4) ^ 2 ≤ A := div_le_self (by linarith) hS1
      have h1 : E ≤ (3 : ℝ) ^ A * R := by
        rw [hE, hsplit, Real.exp_add, w147365]
        exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr hAs).trans w536535) (by linarith)
      have h2 : ((3 : ℝ) ^ A + 1) * R = (3 : ℝ) ^ A * R + R := by ring
      rw [h2]
      exact add_le_add h1 hR1
    have w354342 : (1 / (2 : ℝ) ^ (g + 4) ^ 2) * N ≤ 1 / ((g : ℝ) + 1) := by
      have w884066 : (N : ℝ) * ((g : ℝ) + 1) ≤ (2 : ℝ) ^ (g + 4) ^ 2 := by
        rw [← w612204]; exact_mod_cast w790653.le
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have w266954 : R ^ N ≤ (M : ℝ) ^ (1 / ((g : ℝ) + 1)) := by
      rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul w646646.le]
      exact Real.rpow_le_rpow_of_exponent_le hM1 w354342
    have hconst : ((3 : ℝ) ^ A + 1) ^ N ≤ (w719260 6 (7 * (g + 4) ^ 4) : ℕ) := by
      have h1 : (3 ^ A + 1) ^ N ≤ (3 ^ A + 1) ^ (g ^ g) := Nat.pow_le_pow_right (Nat.succ_pos _) w762611
      have h2 : (3 ^ A + 1) ^ N ≤ w719260 6 (7 * (g + 4) ^ 4) := h1.trans
          (w692081.w230112 g A hA)
      exact_mod_cast h2
    apply w290609.w647378.w246964
    intro t ht
    refine le_trans (hbound t ht) ?_
    calc (E + 1) ^ N ≤ (((3 : ℝ) ^ A + 1) * R) ^ N := pow_le_pow_left₀ (by positivity) w313138 N
      _ = ((3 : ℝ) ^ A + 1) ^ N * R ^ N := mul_pow _ _ _
      _ ≤ (w719260 6 (7 * (g + 4) ^ 4) : ℕ) * (M : ℝ) ^ (1 / ((g : ℝ) + 1)) :=
          mul_le_mul hconst w266954 (pow_nonneg (zero_le_one.trans hR1) N) (Nat.cast_nonneg _)

end w403962.w179356.v298554
