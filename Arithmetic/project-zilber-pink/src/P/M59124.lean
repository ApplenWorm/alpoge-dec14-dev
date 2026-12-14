module
public import P.M52190
public import P.M01786
public import P.M10356
public import P.M11065
public import P.M99927
public import P.M17259
public import P.M08801

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w903466

private theorem w003311 {n j : ℕ} (hj : j ≤ n) {I : Set ℝ} (hI : MeasurableSet I) : w849085 n (v108763 j I) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold v108763; split_ifs
    · exact measurable_const.indicator hI
    · exact measurable_const
  · unfold v108763; split_ifs
    · by_cases h : μ ∈ I <;> simp [Set.indicator, h]
    · exact zero_le_one
  · unfold v108763
    by_cases h1 : m + 1 < j
    · have h2 : m < j := by omega
      simp [h1, h2]
    · by_cases h2 : m < j
      · simp [h1, h2]
      · simp [h1, h2]
  · unfold v108763; funext μ; simp [show ¬ m < j by omega]

theorem w694777 (h : w202927) : w416668 := by
  obtain ⟨C, hC⟩ := h
  intro c₁
  refine ⟨(c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40, ?_⟩
  intro w sc g hW a q _ ha hg w350689 hq w679150
  have w860707 : (c₁ + 3) * C + 1 ≤ (c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40 := by nlinarith
  have hT := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨h7, w108215, w517172⟩ := sc.w722368
  have J : ∀ p : Fin g.K × Fin sc.n, w.w223076 sc.ω q sc.n (v108763 (p.2 + 1) (g.w158275 p.1))
      ((sc.T ^ (c₁ + 3)) ^ C) (g.β * sc.T * (sc.T ^ (c₁ + 3)) ^ C) (sc.T ^ (c₁ + 3))⁻¹
      ((sc.T ^ (c₁ + 3)) ^ 4)⁻¹ (sc.T ^ (c₁ + 3))⁻¹ :=
    fun p => Classical.choice (w632221 hC (c₁ + 3) _ (by omega) w860707 w sc g hW q hq w679150 p.1 p.2)
  set X := sc.T ^ (c₁ + 3) with w836095
  set R₀ := X ^ C with w218164
  set w268332 := sc.T ^ c₁ with w736853
  have hX : w268332 * sc.T ^ 3 = X := by rw [w736853, w836095, pow_add]
  have w236722 : 1 ≤ w268332 := one_le_pow₀ w857782
  have hX1 : 1 ≤ X := one_le_pow₀ w857782
  have hR : 1 ≤ R₀ := one_le_pow₀ hX1
  obtain ⟨hK, -, hβ, -, hΛ, -, -, -⟩ := hW
  have w195375 : 1 ≤ g.β := le_trans (one_le_pow₀ w857782) hβ
  have hK0 : (0 : ℝ) ≤ g.K := Nat.cast_nonneg _
  have w143865 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  obtain ⟨s1, s2, w624511, w886459⟩ := w387257 hT hX w236722 hR w195375 hK0 hK w143865 w517172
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
  have w827815 : 8 * (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) * ((g.K * sc.n + 1 : ℕ) : ℝ) ^ 3 *
      (((g.K * sc.n + 1 : ℕ) : ℝ) * (g.β * sc.T * R₀) + 2000 * ((g.K * sc.n + 1 : ℕ) : ℝ) *
        (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) *
        Real.log (2 * (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) / X⁻¹)) / (w268332⁻¹ / 10) ^ 3 ≤ sc.ω.Λ := by
    rw [w291209]
    refine le_trans (w870187 hT hX w236722 hR w195375 hN1 hN2 (by positivity) w214926 ?_ s2) ?_
    · have : (0 : ℝ) ≤ g.β * sc.T * R₀ := by positivity
      positivity
    · refine le_trans ?_ (le_trans w971392 (le_trans w720758 hΛ))
      rw [w313674]
      have a1 : sc.T ^ 21 ≤ sc.T ^ 40 := pow_le_pow_right₀ w857782 (by norm_num)
      have a2 : R₀ ^ 3 ≤ R₀ ^ 4 := pow_le_pow_right₀ hR (by norm_num)
      have a3 : X ^ 4 ≤ X ^ 8 := pow_le_pow_right₀ hX1 (by norm_num)
      have : sc.T ^ 21 * R₀ ^ 3 * X ^ 4 ≤ X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by
        calc sc.T ^ 21 * R₀ ^ 3 * X ^ 4 ≤ sc.T ^ 40 * R₀ ^ 4 * X ^ 8 := by gcongr
          _ = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by ring
      calc g.β * sc.T ^ 21 * R₀ ^ 3 * X ^ 4 = g.β * (sc.T ^ 21 * R₀ ^ 3 * X ^ 4) := by ring
        _ ≤ g.β * (X ^ 8 * R₀ ^ 4 * sc.T ^ 40) := by gcongr
  let cf : Fin g.K × Fin sc.n → ℝ≥0 := fun p =>
    a p.2 (g.β * Real.exp ((((p.1 : ℕ) : ℝ) + 1) * g.η)) - a ((p.2 : ℕ) + 1) (g.β * Real.exp ((((p.1 : ℕ) : ℝ) + 1) * g.η))
  obtain ⟨J₁, -⟩ := w178017.w518522 w (Finset.univ : Finset (Fin g.K × Fin sc.n)) (N := g.K * sc.n + 1)
    (by simp) (by omega) (fun p => v108763 ((p.2 : ℕ) + 1) (g.w158275 p.1)) cf J (inv_pos.2 w966046).le
    (fun p _ => w003311 p.2.2 measurableSet_Ioc) (fun p _ => tsub_le_self.trans (w350689 _ _)) hR
    (by positivity) (inv_pos.2 w966046) (inv_le_one_of_one_le₀ hX1) (by positivity) rfl w827815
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
  obtain ⟨w072758, -⟩ := w178017.w223076.w124723 w J₂ ha w350689 hτ1 hτ2 hq' hh
  have hk := w071759 hT w236722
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

theorem w334618 (h : w416668) : ∃ c : ℕ, ∀ (w : w178017) (sc : w816080) (g : w566519) (T' : ℝ), sc.T ≤ T' →
    T'⁻¹ ≤ sc.e → w386538 c sc g T' → (g.β * T') ^ c ≤ sc.G → sc.τ ≤ (T' ^ c)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], w849085 sc.n a → g.w616240 a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * T') ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T → Nonempty (w.w514595 sc q a) :=
  w251056 h

end w883580
