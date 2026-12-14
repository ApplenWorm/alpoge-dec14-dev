module
public import P.M09036
public import P.M30483
public import P.M76719
public import P.M42796
public import P.M75752
public import P.M99242
public import P.M99927
public import P.M17937
public import P.M12591

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field w883580.Field.v690086.w723885

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w632221 {C : ℕ} (hC : ∀ (w : w178017 L) (β : L ≃ₐ[ℚ] L) (T : ℝ), 2 ≤ T → w.w809109 ≤ T →
    ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ) (ω : v052466) (q : ℕ) [NeZero q],
    (n : ℝ) ≤ T → j ≤ n → T ^ C ≤ lam → 0.96 * lam < lo → lo < hi → hi < 1.09 * lam →
    ω.v804745 (lam ^ C) Y → w.w183439 ω Y₀ (T ^ C)⁻¹ → Real.log Y ≤ T → lam ^ C ≤ ω.Λ → Y ^ n * lam ^ C ≤ q →
    (q : ℝ) ≤ Real.exp T →
    Nonempty (w.w223076 ω β q n (v108763 j (Set.Ioc lo hi)) (T ^ C) (lam * T ^ C) T⁻¹ (T ^ 4)⁻¹ T⁻¹))
    (k c : ℕ) (hk : 1 ≤ k) (hc : k * C + 1 ≤ c) (w : w178017 L) (β : L ≃ₐ[ℚ] L) (sc : w816080) (g : w566519)
    (hW : w.w819806 c sc g sc.T) (q : ℕ) [NeZero q] (hq : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q)
    (w679150 : (q : ℝ) ≤ Real.exp sc.T) (i : Fin g.K) (j : Fin sc.n) :
    Nonempty (w.w223076 sc.ω β q sc.n (v108763 (j + 1) (g.w158275 i)) ((sc.T ^ k) ^ C) (g.β * sc.T * (sc.T ^ k) ^ C)
      (sc.T ^ k)⁻¹ ((sc.T ^ k) ^ 4)⁻¹ (sc.T ^ k)⁻¹) := by
  obtain ⟨⟨hK, w491383, hβ, hlo, hΛ, -, -, -⟩, w593843, w881279⟩ := hW
  obtain ⟨h7, w108215, w517172⟩ := w162195 sc
  have hT := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w814361 := g.w751549
  have hη := g.w890138
  have w772902 : C ≤ c := by nlinarith
  have w633647 : k * C ≤ c := by omega
  have w195375 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ w857782) hβ
  have w813904 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have w336675 : (1 : ℝ) ≤ w.w809109 := le_trans (by norm_num) w.w949725.hundred
  have w798550 : w.w809109 ≤ sc.T := le_trans (le_self_pow₀ w336675 (by norm_num)) w881279
  set lam := g.β * Real.exp ((i : ℕ) * g.η) with w605702
  have w585435 : g.β ≤ lam := le_mul_of_one_le_right w814361.le (Real.one_le_exp (by positivity))
  have w438896 : lam ≤ g.β * sc.T := by
    refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.2 ?_) w491383) w814361.le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.2.le) hη.le
  have w944431 : (2 : ℝ) ≤ sc.T ^ k := le_trans (by linarith) (le_self_pow₀ w857782 (by omega))
  have w143330 : (sc.T ^ k) ^ C ≤ lam := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ w857782 w633647) (le_trans hβ w585435)
  have w746533 : lam ^ C ≤ (g.β * sc.T) ^ c :=
    le_trans (pow_le_pow_left₀ (by linarith) w438896 C) (pow_le_pow_right₀ w813904 w772902)
  have w354342 : Real.exp g.η < 1.09 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := g.η) (by rw [abs_of_pos hη]; linarith [g.w551512])
    have h2 := g.w551512
    have h3 := (abs_le.1 h1).2
    nlinarith
  have hhi : g.β * Real.exp (((i : ℕ) + 1 : ℝ) * g.η) = lam * Real.exp g.η := by
    rw [w605702, mul_assoc, ← Real.exp_add]; ring_nf
  have w740422 : 0 < lam := by positivity
  have w154330 : Real.log sc.Y ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.w098468
    nlinarith [sc.w746105]
  have hinv : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ k) ^ C)⁻¹ := by
    rw [← pow_mul]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w857782 w633647)
  have J := hC w β (sc.T ^ k) w944431 (le_trans w798550 (le_self_pow₀ w857782 (by omega))) sc.n (j + 1) lam lam
    (g.β * Real.exp (((i : ℕ) + 1 : ℝ) * g.η)) sc.Y ⌊sc.lo⌋₊
    sc.ω q (le_trans w517172 (le_self_pow₀ w857782 (by omega))) j.2 w143330 (by linarith)
    (by rw [hhi]; exact lt_mul_of_one_lt_right w740422 (Real.one_lt_exp_iff.2 hη))
    (by rw [hhi]; nlinarith)
    (fun P hP => ⟨le_trans (le_trans w746533 hlo) (sc.w694196 P hP).1, (sc.w694196 P hP).2⟩)
    (w178017.w183439.mono w hinv w593843)
    (le_trans w154330 (le_self_pow₀ w857782 (by omega)))
    (le_trans w746533 hΛ)
    (le_trans (mul_le_mul_of_nonneg_left w746533 (by positivity)) hq)
    (le_trans w679150 (Real.exp_le_exp.2 (le_self_pow₀ w857782 (by omega))))
  obtain ⟨J⟩ := J
  obtain ⟨J', -⟩ := w178017.w223076.mono w J le_rfl (mul_le_mul_of_nonneg_right w438896 (by positivity)) le_rfl le_rfl
    le_rfl
  exact ⟨J'⟩

theorem w694777 (h : w202927 L) : w416668 L := by
  obtain ⟨C, hC⟩ := h
  intro c₁
  refine ⟨(c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40, ?_⟩
  intro w β sc g hW a q _ ha hg w350689 hq w679150
  have w860707 : (c₁ + 3) * C + 1 ≤ (c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40 := by nlinarith
  have hT := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨h7, w108215, w517172⟩ := w162195 sc
  have hω : w.w231743 sc.ω := hW.2.1.2.1
  have w336675 : (1 : ℝ) ≤ w.w809109 := le_trans (by norm_num) w.w949725.hundred
  have w798550 : w.w809109 ≤ sc.T := le_trans (le_self_pow₀ w336675 (by norm_num)) hW.2.2
  have w958299 : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans (w.w284840) w798550
  have J : ∀ p : Fin g.K × Fin sc.n, w.w223076 sc.ω β q sc.n (v108763 (p.2 + 1) (g.w158275 p.1))
      ((sc.T ^ (c₁ + 3)) ^ C) (g.β * sc.T * (sc.T ^ (c₁ + 3)) ^ C) (sc.T ^ (c₁ + 3))⁻¹
      ((sc.T ^ (c₁ + 3)) ^ 4)⁻¹ (sc.T ^ (c₁ + 3))⁻¹ :=
    fun p => Classical.choice (w632221 hC (c₁ + 3) _ (by omega) w860707 w β sc g hW q hq w679150 p.1 p.2)
  set X := sc.T ^ (c₁ + 3) with w836095
  set R₀ := X ^ C with w218164
  set w268332 := sc.T ^ c₁ with w736853
  have hX : w268332 * sc.T ^ 3 = X := by rw [w736853, w836095, pow_add]
  have w236722 : 1 ≤ w268332 := one_le_pow₀ w857782
  have hX1 : 1 ≤ X := one_le_pow₀ w857782
  have hR : 1 ≤ R₀ := one_le_pow₀ hX1
  obtain ⟨⟨hK, -, hβ, -, hΛ, -, -, -⟩, -, -⟩ := hW
  have w195375 : 1 ≤ g.β := le_trans (one_le_pow₀ w857782) hβ
  have hK0 : (0 : ℝ) ≤ g.K := Nat.cast_nonneg _
  have w143865 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  obtain ⟨s1, s2, w624511, w886459⟩ := w001522 (K₀ := w.w809109) hT hX w236722 hR w195375 hK0 hK w143865 w517172 (by linarith) w798550
  have w313674 : sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by
    rw [w218164, w836095, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
  have w813904 : sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) w195375) _
  have w971392 : g.β * sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤
      (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ w195375 (by omega)) (by positivity)
  have w720758 : (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := le_rfl
  have w291209 : ((g.K * sc.n + 1 : ℕ) : ℝ) = g.K * sc.n + 1 := by push_cast; ring
  have hN1 : (1 : ℝ) ≤ g.K * sc.n + 1 := le_add_of_nonneg_left (mul_nonneg hK0 w143865)
  have hN2 : (g.K : ℝ) * sc.n + 1 ≤ 2 * sc.T ^ 2 := by nlinarith
  have w214926 : ((g.K : ℝ) * sc.n + 1) * (R₀ + 2) ≤ 6 * sc.T ^ 2 * R₀ := by nlinarith
  have w966046 : 0 < X := by positivity
  have w823810 : 0 ≤ Real.log (2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) / X⁻¹) := by
    apply Real.log_nonneg
    rw [div_inv_eq_mul]
    have p2 : (1 : ℝ) ≤ 2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) :=
      le_trans (by norm_num) (mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hN1 (by linarith))
        (by norm_num : (0 : ℝ) ≤ 2))
    exact one_le_mul_of_one_le_of_one_le p2 hX1
  have w628739 : (0 : ℝ) ≤ w.w809109 := by linarith
  have w827815 : (Fintype.card w.D : ℝ) * (8 * (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) * ((g.K * sc.n + 1 : ℕ) : ℝ) ^ 3 *
      (((g.K * sc.n + 1 : ℕ) : ℝ) * (g.β * sc.T * R₀) + w.w809109 * ((g.K * sc.n + 1 : ℕ) : ℝ) *
        (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) *
        Real.log (2 * (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) / X⁻¹)) / (w268332⁻¹ / 10) ^ 3) ≤ sc.ω.Λ := by
    rw [w291209]
    have hB0 : (0 : ℝ) ≤ ((g.K : ℝ) * sc.n + 1) * (g.β * sc.T * R₀) + w.w809109 * ((g.K : ℝ) * sc.n + 1) *
        (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) * Real.log (2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) / X⁻¹) :=
      add_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg w628739 (by positivity)) (by positivity)) w823810)
    have hM := w944430 hT hX w236722 hR w195375 hN1 hN2 (by positivity) w214926 hB0 s2
    refine le_trans (mul_le_mul w958299 hM (by positivity) (by linarith)) ?_
    refine le_trans ?_ (le_trans w971392 (le_trans w720758 hΛ))
    rw [w313674]
    have a1 : sc.T ^ 22 ≤ sc.T ^ 40 := pow_le_pow_right₀ w857782 (by norm_num)
    have a2 : R₀ ^ 3 ≤ R₀ ^ 4 := pow_le_pow_right₀ hR (by norm_num)
    have a3 : X ^ 4 ≤ X ^ 8 := pow_le_pow_right₀ hX1 (by norm_num)
    have : sc.T ^ 22 * R₀ ^ 3 * X ^ 4 ≤ X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by
      calc sc.T ^ 22 * R₀ ^ 3 * X ^ 4 ≤ sc.T ^ 40 * R₀ ^ 4 * X ^ 8 := by gcongr
        _ = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by ring
    calc sc.T * (g.β * sc.T ^ 21 * R₀ ^ 3 * X ^ 4) = g.β * (sc.T ^ 22 * R₀ ^ 3 * X ^ 4) := by ring
      _ ≤ g.β * (X ^ 8 * R₀ ^ 4 * sc.T ^ 40) := by gcongr
  let cf : Fin g.K × Fin sc.n → ℝ≥0 := fun p =>
    a p.2 (g.β * Real.exp ((((p.1 : ℕ) : ℝ) + 1) * g.η)) - a ((p.2 : ℕ) + 1) (g.β * Real.exp ((((p.1 : ℕ) : ℝ) + 1) * g.η))
  obtain ⟨J₁, -⟩ := w178017.w518522 w (Finset.univ : Finset (Fin g.K × Fin sc.n)) (N := g.K * sc.n + 1)
    (by simp) (by omega) (fun p => v108763 ((p.2 : ℕ) + 1) (g.w158275 p.1)) cf J hω (inv_pos.2 w966046).le
    (fun p _ => w003311 p.2.2 measurableSet_Ioc) (fun p _ => tsub_le_self.trans (w350689 _ _)) hR
    (by positivity) (inv_pos.2 w966046) (inv_le_one_of_one_le₀ hX1) (by positivity) rfl ((mul_div_assoc _ _ _).trans_le w827815)
  have w990265 : (fun m μ => ∑ p ∈ (Finset.univ : Finset (Fin g.K × Fin sc.n)),
      cf p * v108763 ((p.2 : ℕ) + 1) (g.w158275 p.1) m μ) = a := by
    funext m μ
    rw [hg.w528481 ha m μ, Finset.sum_product, Fintype.sum_prod_type]
    simp only [Finset.sum_range]
    rfl
  have J₂ := w990265 ▸ J₁
  have w284504 : X ^ 4 ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := by
    refine le_trans ?_ w813904
    rw [w313674]
    calc X ^ 4 ≤ X ^ 8 * 1 * 1 := by rw [mul_one, mul_one]; exact pow_le_pow_right₀ hX1 (by norm_num)
      _ ≤ X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by gcongr <;> exact one_le_pow₀ (by assumption)
  have w925897 : (sc.T ^ (4 * c₁ + 4))⁻¹ = (w268332 ^ 4 * sc.T ^ 4)⁻¹ := by rw [w736853, ← pow_mul, ← pow_add]; ring_nf
  have hq' : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / q ≤ (X ^ 4)⁻¹ := by
    intro P hP
    have w190203 : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    rw [div_le_iff₀ w190203, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have w768970 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.w694196 P hP).2 _
    calc ((P : ℕ) : ℝ) ^ sc.n * X ^ 4 ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) :=
          mul_le_mul w768970 w284504 (by positivity) (by positivity)
      _ ≤ q := hq
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have w134757 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.w899016 P hP
    have hl : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) (sc.w694196 P hP).2
    exact le_trans (mul_le_mul_of_nonneg_left hl w143865) sc.w746105
  have hτ1 : (X ^ 4)⁻¹ ≤ (sc.T ^ (4 * c₁ + 4))⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    rw [w836095, ← pow_mul]; exact pow_le_pow_right₀ w857782 (by omega)
  have hτ2 : 2 * (sc.T ^ (4 * c₁ + 4))⁻¹ ≤ 1 := by
    have : (2 : ℝ) ≤ sc.T ^ (4 * c₁ + 4) := le_trans (by linarith) (le_self_pow₀ w857782 (by omega))
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact this
  obtain ⟨w072758, -⟩ := w178017.w223076.w124723 w hω J₂ ha w350689 hτ1 hτ2 hq' hh
  have hk := w657684 hT w236722
  rw [← w925897] at hk
  rw [w291209] at w072758
  refine Exists.elim (w178017.w223076.mono w w072758 (R' := sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40))
    (B' := g.β * sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40)) (e' := (sc.T ^ c₁)⁻¹) (ε' := (sc.T ^ c₁)⁻¹)
    ?_ ?_ ?_ le_rfl ?_) fun w826102 _ => ⟨w826102⟩
  · refine le_trans s1 ?_
    rw [w313674]
    have w404670 : (0 : ℝ) ≤ sc.T := by linarith
    have h1 : sc.T ^ 3 ≤ sc.T ^ 40 := pow_le_pow_right₀ w857782 (by norm_num)
    have h2 : R₀ ≤ R₀ ^ 4 := by simpa using pow_le_pow_right₀ hR (show 1 ≤ 4 by norm_num)
    have h3 : (1 : ℝ) ≤ X ^ 8 := one_le_pow₀ hX1
    have h4 : R₀ ≤ R₀ ^ 4 * X ^ 8 := le_trans h2 (le_mul_of_one_le_right (by positivity) h3)
    calc sc.T ^ 3 * R₀ ≤ sc.T ^ 40 * (R₀ ^ 4 * X ^ 8) := mul_le_mul h1 h4 (by linarith) (pow_nonneg w404670 _)
      _ = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by ring
  · refine le_trans s2 ?_
    rw [w313674]
    have w404670 : (0 : ℝ) ≤ sc.T := by linarith
    have hβ : 0 ≤ g.β := g.w751549.le
    have h1 : sc.T ^ 10 ≤ sc.T ^ 40 := pow_le_pow_right₀ w857782 (by norm_num)
    have h2 : R₀ ^ 2 ≤ R₀ ^ 4 := pow_le_pow_right₀ hR (by norm_num)
    have h3 : X ≤ X ^ 8 := by simpa using pow_le_pow_right₀ hX1 (show 1 ≤ 8 by norm_num)
    have w043364 : 0 ≤ R₀ ^ 2 := by positivity
    have w966046 : 0 ≤ X := by linarith
    have hA : 0 ≤ g.β * sc.T ^ 40 := mul_nonneg hβ (pow_nonneg w404670 _)
    have hB : 0 ≤ g.β * sc.T ^ 40 * R₀ ^ 4 := mul_nonneg hA (by positivity)
    calc g.β * sc.T ^ 10 * R₀ ^ 2 * X ≤ g.β * sc.T ^ 40 * R₀ ^ 4 * X ^ 8 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 hβ) h2 w043364 hA) h3 w966046 hB
      _ = g.β * (X ^ 8 * R₀ ^ 4 * sc.T ^ 40) := by ring
  · linarith
  · linarith

theorem w334618 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (h : w416668 L) :
    ∃ c : ℕ, ∀ (w : w178017 L) (β : L ≃ₐ[ℚ] L) (sc : w816080) (g : w566519) (T' : ℝ), sc.T ≤ T' →
    T'⁻¹ ≤ sc.e → w.w819806 c sc g T' → (g.β * T') ^ c ≤ sc.G → sc.τ ≤ (T' ^ c)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], w849085 sc.n a → g.w616240 a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * T') ^ c ≤ q → (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T →
      Nonempty (w.w514595 sc β q a) :=
  w251056 L h

end w883580.Field.v690086
