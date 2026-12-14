import P.M44110

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v208099.w727035.v037641
open w357961 w357961.w075803 w903466 w439130.E w439130.E.v208099

theorem w164929 {n : ℕ} {σ : Type} [Fintype σ] (J t w794754 : ℝ) (z : σ → ℝ)
    (w513829 : 20 ≤ J) (w463900 : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t) (w464893 : w794754 = 11 * t)
    (hz : ∀ α, t ^ 2 ≤ z α) (hcard : (Fintype.card σ : ℝ) ≤ J) :
    ∑ α, 2 * Real.exp (n * w794754 - z α) ≤ J⁻¹ := by
  have w632629 : 0 < J := by linarith
  have w946225 : 0 ≤ Real.log J := Real.log_nonneg (by linarith)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w846707 : 0 ≤ t := by linarith
  have h3 : 3 * Real.log J = Real.log (J ^ 3) := by rw [Real.log_pow]; norm_num
  have hw : Real.exp (-(3 * Real.log J)) = (J ^ 3)⁻¹ := by
    rw [Real.exp_neg, h3, Real.exp_log (by positivity)]
  have w220495 : ∀ α, 2 * Real.exp (n * w794754 - z α) ≤ 2 * (J ^ 3)⁻¹ := by
    intro α
    rw [← hw]
    have h1 : (n : ℝ) * w794754 - z α ≤ -(3 * Real.log J) := by
      rw [w464893]
      have := hz α
      nlinarith [mul_nonneg w846707 (sub_nonneg.2 ht)]
    have := Real.exp_le_exp.mpr h1
    linarith
  have hc0 : (0 : ℝ) ≤ 2 * (J ^ 3)⁻¹ := by positivity
  calc ∑ α, 2 * Real.exp (n * w794754 - z α) ≤ ∑ _α : σ, 2 * (J ^ 3)⁻¹ :=
        Finset.sum_le_sum fun α _ => w220495 α
    _ = (Fintype.card σ : ℝ) * (2 * (J ^ 3)⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ J * (2 * (J ^ 3)⁻¹) := mul_le_mul_of_nonneg_right hcard hc0
    _ = 2 / J * J⁻¹ := by field_simp <;> ring
    _ ≤ 1 * J⁻¹ := by
        have : 2 / J ≤ 1 := by rw [div_le_one w632629]; linarith
        exact mul_le_mul_of_nonneg_right this (inv_nonneg.2 w632629.le)
    _ = J⁻¹ := one_mul _

theorem w266034 (hR : w552555) : w900808 := by
  obtain ⟨w807590, -⟩ := hR
  intro A d n S σ _ _ b C J t Z z π hN hB hC hz hcard
  have h := w807590 S Z z π hC
  have hs := w164929 (n := n) J t S.w794754 z hB.w144903 hB.w115411 hB.w115822.2.1 hN.w794754 hz hcard
  unfold w889322 w143928.w953472 at h ⊢
  obtain ⟨B, hBc, hq⟩ := h
  refine ⟨B, hBc, fun P hP w982678 => ?_⟩
  obtain ⟨E, w400209, w238992⟩ := hq P hP w982678
  exact ⟨E, w400209, w238992.trans (by linarith)⟩

theorem w487773 : w260971 := fun _ _ hR => w266034 hR

theorem tol (J : ℝ) (w513829 : 64 ≤ J) :
    J⁻¹ ^ 4 + J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) ∧ 2 * J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by
  have w632629 : 0 < J := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = J ^ (-1 / 6 : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.rpow_nonneg w632629.le _
  have w462571 : ∀ k : ℕ, s ^ k = J ^ (-1 / 6 * (k : ℝ)) := by
    intro k; rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul w632629.le]
  have w911673 : s ^ 6 = J⁻¹ := by
    rw [w462571, show (-1 / 6 * ((6 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  have h2 : s ^ 2 = J ^ (-1 / 3 : ℝ) := by
    rw [w462571, show (-1 / 6 * ((2 : ℕ) : ℝ)) = -1 / 3 by norm_num]
  have h3 : s ^ 3 = J ^ (-1 / 2 : ℝ) := by
    rw [w462571, show (-1 / 6 * ((3 : ℕ) : ℝ)) = -1 / 2 by norm_num]
  have hJi : J⁻¹ ≤ 1 / 64 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) w513829
  have w117673 : s ≤ 1 / 2 := by
    by_contra h
    push_neg at h
    have : (1 / 2 : ℝ) ^ 6 < s ^ 6 := by gcongr
    rw [w911673] at this
    norm_num at this
    linarith
  have w777271 : J⁻¹ ^ 4 = s ^ 2 * s ^ 22 := by rw [← w911673, ← pow_mul, ← pow_add]
  have w209487 : s ^ 22 ≤ 1 / 2 := (pow_le_of_le_one hs0 (by linarith) (by norm_num)).trans w117673
  rw [← h2, ← h3, w777271]
  have w344415 : 0 ≤ s ^ 2 := by positivity
  constructor
  · have e : s ^ 3 = s ^ 2 * s := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left w209487 w344415, mul_le_mul_of_nonneg_left w117673 w344415]
  · nlinarith [mul_le_mul_of_nonneg_left w117673 hs0]

theorem w874809 {A : v746865} {d : v622112 A} {n : ℕ} (S : w143928 d n) {σ : Type} [Fintype σ]
    [DecidableEq σ]
    (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    w858620 S z a = (1 + S.hL) * ∑ α, v296260 n S.κ (fun j => a (α, j)) * z α + S.w967804 * ∑ x, (a x : ℝ) +
      Fintype.card (σ × Fin n) * (2 * S.c₀ * (S.w392597 : ℝ) ^ 2) := by
  unfold w858620
  congr 1
  simp only [w075803.v296260, Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem w876153 {n : ℕ} {σ : Type} [Fintype σ] (κ : ℝ) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    ∑ α, v296260 n κ (fun j => a (α, j)) * z α = ∑ x : σ × Fin n,
        (a x : ℝ) * (((x.2 : ℕ) + 1) * κ * z x.1) := by
  simp only [w075803.v296260, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring

set_option maxHeartbeats 1600000 in
theorem w060603 (hW : w564478) (hR : w552555) : w161405 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, w790653⟩ := hW
  obtain ⟨-, -, -, -, -, -, -, -, w152082, -, w171548, -⟩ := hR
  intro A d n S σ _ _ b C J t Z z π a hN hB hz hπ hcard ha
  obtain ⟨-, w592256, w472331⟩ := w790653 S b C J t hN hB
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have w556494 := hB.w115822.2.1
  have w579674 : 20 ≤ t := by linarith
  have w038255 : 1 ≤ t := by linarith
  have w846707 : 0 ≤ t := by linarith
  have hnt : (n : ℝ) ≤ t := by linarith
  have hb20 : 20 ≤ b := hB.w233750
  have w729380 : t ^ (10 * (b + 30)) ≤ J := hB.w006057
  have htJ : t ^ 2 ≤ J := (pow_le_pow_right₀ w038255 (by omega)).trans w729380
  have w022844 : 400 ≤ J := by nlinarith
  have w632629 : 0 < J := by linarith
  have ha0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun x _ => (a x).2
  have hax : ∀ x, (a x : ℝ) ≤ t ^ 3 := fun x =>
    (Finset.single_le_sum (f := fun y => (a y : ℝ)) (fun y _ => (a y).2)
        (Finset.mem_univ x)).trans ha
  have hK : (Fintype.card (σ × Fin n) : ℝ) ≤ t ^ 7 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; exact hcard
  have hK0 : (0 : ℝ) ≤ Fintype.card (σ × Fin n) := Nat.cast_nonneg _
  have w311639 : (0 : ℝ) ≤ t ^ b := by positivity
  have w831488 : t ^ b ≤ (S.lam : ℝ) := by rw [hN.lam]; exact Nat.le_ceil _
  have hL2 : (S.lam : ℝ) ≤ t ^ b + 1 := by rw [hN.lam]; exact (Nat.ceil_lt_add_one w311639).le
  have w262360 : (0 : ℝ) ≤ S.lam := S.lam.2
  have w074740 : 1 ≤ t ^ b := one_le_pow₀ w038255
  obtain ⟨w914423, w216166⟩ := tol J (by linarith)
  have hp0 : 0 ≤ J ^ (-1 / 3 : ℝ) := Real.rpow_nonneg w632629.le _
  have w767044 : 0 ≤ J ^ (-1 / 2 : ℝ) := Real.rpow_nonneg w632629.le _
  have hπ' : max π 0 ≤ J ^ (-1 / 2 : ℝ) := max_le hπ w767044
  have hz' : ∀ α, z α ∈ S.sizes ∧ v686540 (Z α) (z α) (max π 0) := fun α =>
    ⟨(hz α).1, (hz α).2.1, (hz α).2.2.trans (le_max_left _ _)⟩
  have w190203 : 0 ≤ S.w004169 + max π 0 + J ^ (-1 / 3 : ℝ) := by
    have := hN.w004169.1; have := le_max_right π 0; linarith
  have w094685 : S.w004169 + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 2 * J ^ (-1 / 3 : ℝ) := by
    have := hN.w004169.2; linarith
  have w348626 : S.w004169 + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by linarith
  have hρ := hN.w397178
  have hr : ∀ x, ⌈(a x : ℝ) * S.w397178⌉₊ + 1 ≤ ⌈t ^ 3 * (S.w397178 : ℝ)⌉₊ + 1 := fun x =>
    Nat.add_le_add_right (Nat.ceil_mono (mul_le_mul_of_nonneg_right (hax x) (Nat.cast_nonneg _))) 1
  have hrR : ((⌈t ^ 3 * (S.w397178 : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤ t ^ (b + 8) + 2 := by
    have h1 := Nat.ceil_lt_add_one (mul_nonneg (pow_nonneg w846707 3) (Nat.cast_nonneg S.w397178))
    have h2 : t ^ 3 * (S.w397178 : ℝ) ≤ t ^ (b + 8) := by
      calc t ^ 3 * (S.w397178 : ℝ) ≤ t ^ 3 * t ^ (b + 5) := mul_le_mul_of_nonneg_left hρ (by positivity)
        _ = t ^ (b + 8) := by ring
    push_cast
    linarith
  have hKr : (((Fintype.card (σ × Fin n)) * (⌈t ^ 3 * (S.w397178 : ℝ)⌉₊ + 1) : ℕ) : ℝ) ≤
      t ^ (b + 16) := by
    rw [Nat.cast_mul]
    have h1 : (Fintype.card (σ × Fin n) : ℝ) * ((⌈t ^ 3 * (S.w397178 : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤
        t ^ 7 * (t ^ (b + 8) + 2) :=
      mul_le_mul hK hrR (Nat.cast_nonneg _) (by positivity)
    have e1 : t ^ 7 * (t ^ (b + 8) + 2) = t ^ (b + 15) + 2 * t ^ 7 := by ring
    have e2 : t ^ (b + 16) = t * t ^ (b + 15) := by ring
    have h7 : t ^ 7 ≤ t ^ (b + 15) := pow_le_pow_right₀ w038255 (by omega)
    have hpos : 0 ≤ t ^ (b + 15) := by positivity
    nlinarith
  have h4 : (t ^ (b + 16)) ^ 4 ≤ J := by
    calc (t ^ (b + 16)) ^ 4 = t ^ (4 * b + 64) := by ring
      _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ w038255 (by omega)
      _ ≤ J := w729380
  have w802162 : t ^ (b + 16) ≤ J ^ (1 / 4 : ℝ) := by
    calc t ^ (b + 16) = ((t ^ (b + 16)) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ J ^ ((4 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h4 (by positivity)
      _ = J ^ (1 / 4 : ℝ) := by norm_num
  have w907243 : Fintype.card (σ × Fin n) * (⌈t ^ 3 * (S.w397178 : ℝ)⌉₊ + 1) ≤ S.w392597 := by
    rw [hN.w392597]; exact Nat.le_floor (hKr.trans w802162)
  have w037866 : (S.w392597 : ℝ) ^ 2 ≤ J := by
    have h1 : (S.w392597 : ℝ) ≤ J ^ (1 / 4 : ℝ) := by
      rw [hN.w392597]; exact Nat.floor_le (Real.rpow_nonneg w632629.le _)
    have h2 : (J ^ (1 / 4 : ℝ)) ^ 4 = J := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul w632629.le]; norm_num
    have h3 : (1 : ℝ) ≤ S.w392597 := by exact_mod_cast S.one_le
    calc (S.w392597 : ℝ) ^ 2 ≤ (S.w392597 : ℝ) ^ 4 := pow_le_pow_right₀ h3 (by norm_num)
      _ ≤ (J ^ (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
      _ = J := h2
  obtain ⟨y, w674138, w361177, hD, w188411⟩ := w152082 S Z z (max π 0) (J ^ (-1 / 3 : ℝ)) a _ hz' hr w907243 w348626
  have w017120 : S.hL = 3 / √t := hN.hL
  have hsq : 3 ≤ √t := Real.le_sqrt_of_sq_le (by nlinarith)
  have w494859 : 0 < √t := by linarith
  have h3s : 3 / √t ≤ 1 := (div_le_one w494859).2 hsq
  have w708568 : 0 ≤ 3 / √t := by positivity
  have w336326 := S.w963999
  have hκ : S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2 := hN.w927159.2.1.trans hN.w927159.2.2.2
  set L : ℝ := (S.lam : ℝ) with w842274
  set M : ℝ := ∑ α, v296260 n S.κ (fun j => a (α, j)) * z α with w357003
  have hsplit := w874809 S z a
  rw [← w357003, w017120] at hsplit
  have hX : t ^ 26 ≤ L ^ 2 / t ^ 14 := by
    rw [le_div_iff₀ (by positivity)]
    calc t ^ 26 * t ^ 14 = (t ^ 20) ^ 2 := by ring
      _ ≤ (t ^ b) ^ 2 := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ w038255 hb20) 2
      _ ≤ L ^ 2 := pow_le_pow_left₀ w311639 w831488 2
  have w073567 : S.w967804 * ∑ x, (a x : ℝ) ≤ L ^ 2 / t ^ 14 * J := by
    calc S.w967804 * ∑ x, (a x : ℝ) ≤ L ^ 2 * J / t ^ 17 * t ^ 3 :=
          mul_le_mul hN.w967804.2 ha ha0 (by positivity)
      _ = L ^ 2 / t ^ 14 * J := by field_simp <;> ring
  have hc : (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.w392597 : ℝ) ^ 2) ≤ 2 * t ^ 9 * J := by
    have h1 : 2 * S.c₀ * (S.w392597 : ℝ) ^ 2 ≤ 2 * t ^ 2 * J := by
      have w221876 : (0 : ℝ) ≤ (S.w392597 : ℝ) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right hN.c₀ w221876
      have := mul_le_mul_of_nonneg_left w037866 (sq_nonneg t)
      linarith
    calc (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.w392597 : ℝ) ^ 2)
        ≤ (Fintype.card (σ × Fin n) : ℝ) * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_left h1 hK0
      _ ≤ t ^ 7 * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 2 * t ^ 9 * J := by ring
  have w740289 : S.w967804 * ∑ x, (a x : ℝ) + (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.w392597 : ℝ) ^ 2)
      ≤ L ^ 2 * J / t ^ 13 := by
    have e : L ^ 2 * J / t ^ 13 = L ^ 2 / t ^ 14 * t * J := by field_simp <;> ring
    rw [e]
    have w004267 : t ^ 9 ≤ t ^ 26 := pow_le_pow_right₀ w038255 (by norm_num)
    have w966046 : 0 ≤ L ^ 2 / t ^ 14 := by positivity
    have : 2 * t ^ 9 ≤ L ^ 2 / t ^ 14 * (t - 1) := by
      have hA : t ^ 26 * 19 ≤ t ^ 26 * (t - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hB' := mul_le_mul_of_nonneg_right hX (by linarith : (0 : ℝ) ≤ t - 1)
      have : (0 : ℝ) ≤ t ^ 9 := by positivity
      linarith
    have w812727 := mul_le_mul_of_nonneg_right this w632629.le
    have e2 : L ^ 2 / t ^ 14 * (t - 1) * J = L ^ 2 / t ^ 14 * t * J - L ^ 2 / t ^ 14 * J := by ring
    have w694113 : 2 * t ^ 9 * J = 2 * t ^ 9 * J := rfl
    linarith
  have w526491 : w858620 S z a ≤ (1 + 3 / √t) * M + L ^ 2 * J / t ^ 13 := by
    rw [hsplit]; linarith
  have hMb : M ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
    rw [w357003, w876153]
    have w220495 : ∀ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * S.κ * z x.1) ≤
        (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
      intro x
      have hj : ((x.2 : ℕ) : ℝ) + 1 ≤ t := by
        have : (x.2 : ℕ) + 1 ≤ n := x.2.isLt
        have : (((x.2 : ℕ) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
        push_cast at this; linarith
      have hzx := hN.sizes _ (hz x.1).1
      have w333658 : 0 ≤ z x.1 := (sq_nonneg t).trans hzx.1
      apply mul_le_mul_of_nonneg_left _ (a x).2
      apply mul_le_mul _ hzx.2 w333658 (by positivity)
      exact mul_le_mul hj hκ w336326 w846707
    calc ∑ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * S.κ * z x.1)
        ≤ ∑ x : σ × Fin n, (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) :=
            Finset.sum_le_sum fun x _ => w220495 x
      _ = (∑ x, (a x : ℝ)) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by rw [Finset.sum_mul]
      _ ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := mul_le_mul_of_nonneg_right ha (by positivity)
  have w891130 : L ^ 2 ≤ 4 * (t ^ b) ^ 2 := by
    have := pow_le_pow_left₀ w262360 (by linarith : L ≤ 2 * t ^ b) 2
    linarith [show (2 * t ^ b) ^ 2 = 4 * (t ^ b) ^ 2 by ring]
  have hJ2 : t ^ (2 * b + 7) ≤ J := (pow_le_pow_right₀ w038255 (by omega)).trans w729380
  have w154889 : w858620 S z a ≤ J ^ 3 / 2 := by
    have h1 : (1 + 3 / √t) * M ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) := by
      calc (1 + 3 / √t) * M ≤ (1 + 3 / √t) * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
            mul_le_mul_of_nonneg_left hMb (by linarith)
        _ ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : L ^ 2 * J / t ^ 13 ≤ L ^ 2 * J := div_le_self (by positivity) (one_le_pow₀ w038255)
    have h3 : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J ≤ t ^ (2 * b + 7) * J := by
      have e : t ^ (2 * b + 7) = (t ^ b) ^ 2 * t ^ 4 * t ^ 3 := by ring
      have w000344 : 8000 ≤ t ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) w579674 3
        norm_num at this; linarith
      have w404545 : 1 ≤ t ^ 4 := one_le_pow₀ w038255
      have hA : 0 ≤ (t ^ b) ^ 2 * t ^ 4 := by positivity
      rw [e]
      have : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J =
          (8 / 5 * t ^ 4 + 1) * L ^ 2 * J := by ring
      rw [this]
      have w482157 : (8 / 5 * t ^ 4 + 1) * L ^ 2 ≤ (8 / 5 * t ^ 4 + 1) * (4 * (t ^ b) ^ 2) :=
        mul_le_mul_of_nonneg_left w891130 (by positivity)
      have : (8 / 5 * t ^ 4 + 1) * (4 * (t ^ b) ^ 2) ≤ (t ^ b) ^ 2 * t ^ 4 * t ^ 3 := by
        have w087246 := mul_le_mul_of_nonneg_left w404545 (sq_nonneg (t ^ b))
        have w105579 := mul_le_mul_of_nonneg_right w000344 hA
        linarith
      have := mul_le_mul_of_nonneg_right (w482157.trans this) w632629.le
      linarith
    have h4 : t ^ (2 * b + 7) * J ≤ J * J := mul_le_mul_of_nonneg_right hJ2 w632629.le
    have h5 : J * J ≤ J ^ 3 / 2 := by
      have := mul_le_mul_of_nonneg_left w022844 (mul_self_nonneg J)
      nlinarith [mul_self_nonneg J]
    linarith
  refine ⟨y, w674138, w361177.mono (Nat.le_floor hKr), ⟨w674138, w361177.mono w907243, ?_⟩, hD.trans w526491, ?_⟩
  · rw [hN.w806956]; have : (0 : ℝ) ≤ J ^ 3 := by positivity
    linarith
  · refine w171548 S Z (fun P E => S.ζ P E a) y _ _ _ _ _ _ w188411 ?_ le_rfl ?_
    ·
      have hf := w472331 _ w190203 w094685
      have w842380 := hN.eL
      have w003158 : S.v159054 ≤ 3 := by
        have : J ^ (-7 / 8 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
            (by norm_num)
        linarith
      have w438255 : (Fintype.card (σ × Fin n) : ℝ) * (2 + S.v159054) ≤ 5 * t ^ 7 := by
        calc (Fintype.card (σ × Fin n) : ℝ) * (2 + S.v159054) ≤ (Fintype.card (σ × Fin n) : ℝ) * 5 :=
              mul_le_mul_of_nonneg_left (by linarith) hK0
          _ ≤ t ^ 7 * 5 := mul_le_mul_of_nonneg_right hK (by norm_num)
          _ = 5 * t ^ 7 := by ring
      have h1 : 1 / t ^ 5 + 1 / t ^ 6 ≤ 1 / t ^ 4 := by
        have e : 1 / t ^ 5 + 1 / t ^ 6 = 1 / t ^ 4 * (1 / t + 1 / t ^ 2) := by field_simp <;> ring
        rw [e]
        have : 1 / t ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) w579674
        have : 1 / t ^ 2 ≤ 1 / 400 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        have : 0 ≤ 1 / t ^ 4 := by positivity
        have := mul_le_mul_of_nonneg_left (by linarith : 1 / t + 1 / t ^ 2 ≤ 1) this
        linarith
      have h2 : 5 * t ^ 7 ≤ L / t ^ 4 := by
        rw [le_div_iff₀ (by positivity)]
        have : t ^ 12 ≤ t ^ b := pow_le_pow_right₀ w038255 (by omega)
        have e : 5 * t ^ 7 * t ^ 4 = 5 * t ^ 11 := by ring
        have e2 : t ^ 12 = t * t ^ 11 := by ring
        have : 0 ≤ t ^ 11 := by positivity
        have := mul_le_mul_of_nonneg_right w579674 this
        linarith
      set w753068 : ℝ := ∑ x, (a x : ℝ) with w873088
      calc w753068 * (S.eL + S.w176568 (S.w004169 + max π 0 + J ^ (-1 / 3 : ℝ))) +
            (Fintype.card (σ × Fin n) : ℝ) * (2 + S.v159054)
          ≤ w753068 * (L * (4 / t ^ 3 + 1 / t ^ 5) + L / t ^ 6) + 5 * t ^ 7 :=
            add_le_add (mul_le_mul_of_nonneg_left (add_le_add w842380 hf) ha0) w438255
        _ = 4 * w753068 * L / t ^ 3 + w753068 * L * (1 / t ^ 5 + 1 / t ^ 6) + 5 * t ^ 7 := by ring
        _ ≤ 4 * w753068 * L / t ^ 3 + w753068 * L * (1 / t ^ 4) + L / t ^ 4 :=
            add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (mul_nonneg ha0 w262360))) h2
        _ = L * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + w753068) / t ^ 4) := by
            rw [← Finset.sum_div, ← w873088]; ring
    ·
      rw [hN.η, div_eq_mul_inv, inv_pow, inv_inv]
      have : 0 ≤ J ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right w154889 this
      linarith

theorem w942349 : w840646 := fun _ hW hR => w060603 hW hR

end w439130.E.v208099.w727035.v037641
