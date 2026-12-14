import P.M65210

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w895625

variable [v074912]


private theorem w894530 (k : ℕ) : 100 * k ^ 3 ≤ v074912.sz k :=
    by have := v074912.w641148 k; omega

private theorem w423376 (k s j : ℕ) (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hjs : j ≤ s) :
    0 < v823908.w749975 k s j ∧ 0 ≤ v823908.w749975 k s (j - 1) ∧ v823908.w749975 k s (j
        - 1) ≤ v823908.w749975 k s j * (1 / (12 * (k : ℝ) ^ 4)) ∧
      0 ≤ v823908.w004386 k s ∧ v823908.w004386 k s ≤ v823908.w749975 k s j * (1 / (12 *
          (k : ℝ) ^ 4)) / 20 := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hq : 0 < 1 / (4 * v823908.w871036 k) := by
    unfold v823908.w871036; apply one_div_pos.mpr; nlinarith
  have hr : v823908.w929299 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) :=
      by unfold v823908.w929299; ring
  have h12 : (0 : ℝ) < 12 * (k : ℝ) ^ 4 := mul_pos (by norm_num) (pow_pos hK0 4)
  have hr0 : 0 < 1 / (12 * (k : ℝ) ^ 4) := one_div_pos.mpr h12
  have hr1 : 1 / (12 * (k : ℝ) ^ 4) ≤ 1 := by
    rw [div_le_one h12]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
    linarith
  have hcj : v823908.w749975 k s j = 1 / (4 * v823908.w871036 k) * (1 / (12 * (k : ℝ) ^ 4)) ^
      (s - j) := by
    unfold v823908.w749975; rw [if_neg (by omega), hr]
  have hc1 : v823908.w749975 k s 1 = 1 / (4 * v823908.w871036 k) * (1 / (12 * (k : ℝ) ^ 4)) ^
      (s - 1) := by
    unfold v823908.w749975; rw [if_neg (by omega), hr]
  have hcpos : 0 < v823908.w749975 k s j := by rw [hcj]; exact mul_pos hq (pow_pos hr0 _)
  have w290353 : 0 < v823908.w749975 k s 1 := by rw [hc1]; exact mul_pos hq (pow_pos hr0 _)
  have w405475 : 0 ≤ v823908.w749975 k s (j - 1) ∧ v823908.w749975 k s (j - 1) ≤
      v823908.w749975 k s j * (1 / (12 * (k : ℝ) ^ 4)) := by
    rcases Nat.lt_or_ge 1 j with h | h
    · have hc' : v823908.w749975 k s (j - 1) = 1 / (4 * v823908.w871036 k) * (1 / (12 * (k :
        ℝ) ^ 4)) ^ (s - (j - 1)) := by
        unfold v823908.w749975; rw [if_neg (by omega), hr]
      have hsj : s - (j - 1) = s - j + 1 := by omega
      rw [hc', hsj, pow_succ, hcj]
      exact ⟨mul_nonneg hq.le (mul_nonneg (pow_nonneg hr0.le _) hr0.le), le_of_eq (by ring)⟩
    · have h0 : v823908.w749975 k s (j - 1) = 0 := by
        have : j - 1 = 0 := by omega
        rw [this]; unfold v823908.w749975; simp
      rw [h0]
      exact ⟨le_refl 0, mul_nonneg hcpos.le hr0.le⟩
  have w125360 : v823908.w004386 k s = v823908.w749975 k s 1 * (1 / (12 * (k : ℝ) ^ 4)) / 20 :=
      by
    unfold v823908.w004386; rw [← hr]; ring
  have w792323 : v823908.w749975 k s 1 ≤ v823908.w749975 k s j := by
    rw [hc1, hcj]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0.le hr1 (by omega)) hq.le
  refine ⟨hcpos, w405475.1, w405475.2, ?_, ?_⟩
  · rw [w125360]; exact div_nonneg (mul_nonneg w290353.le hr0.le) (by norm_num)
  · rw [w125360]
    have := mul_le_mul_of_nonneg_right w792323 hr0.le
    linarith

private theorem w555309 (K R w c e c1 w456816 mu ga w362906 S : ℝ) (hK : 1 ≤ K) (hR : 100 * K ^ 3 ≤ R)
    (hw : 0 ≤ w)
    (hc : c = 12 * K ^ 4 * w) (he : e = 1 / (12 * K ^ 2)) (w450995 : 0 ≤ c1) (hc1 : c1 ≤ w)
    (w690632 : 0 ≤ w456816) (w125360 : w456816 ≤ w / 20) (w952903 : mu ≤ (1 + 2 * K) * w456816) (w722207 : 0 ≤ ga)
    (hga : ga ≤ K ^ 2 / 4) (w854799 : w362906 ≤ ga + 2 * e + 1 / R)
    (hS : (c - 2 * c1 - 4 * w456816) * (ga + 1 / K - K ^ 2 * (1 / R)) - K * w456816 ≤ S) :
    c * w362906 + mu + w456816 + c * e ≤ S := by
  subst hc he
  have hK0 : 0 < K := by linarith
  have w053404 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have w221876 : 0 < R := by linarith
  have w961853 : 0 ≤ 1 / R := one_div_nonneg.mpr w221876.le
  have hu1 : 1 / K ≤ 1 := by rw [div_le_one hK0]; exact hK
  have hKu : K * (1 / K) = 1 := mul_one_div_cancel hK0.ne'
  have h12 : 12 * K ^ 2 * (1 / (12 * K ^ 2)) = 1 :=
    mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 2)).ne'
  have hF : 100 * K ^ 3 * (1 / R) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hR w961853
    have w666257 : R * (1 / R) = 1 := mul_one_div_cancel w221876.ne'
    linarith
  have w834004 : 0 ≤ K * w := mul_nonneg hK0.le hw
  have w172921 : 0 ≤ K ^ 3 * w := mul_nonneg (pow_nonneg hK0.le 3) hw
  have w459039 := mul_le_mul_of_nonneg_left hF w834004
  have w367924 := mul_le_mul_of_nonneg_left hF w172921
  have w926895 : K ^ 4 * w * (1 / K) = K ^ 3 * w := by linear_combination (K ^ 3 * w) * hKu
  have E2 : K ^ 4 * w * (1 / (12 * K ^ 2)) = K ^ 2 * w / 12 := by
    linear_combination (K ^ 2 * w / 12) * h12
  have w047994 : c1 * (1 / K) ≤ c1 := mul_le_of_le_one_right w450995 hu1
  have w260135 : w456816 * (1 / K) ≤ w456816 := mul_le_of_le_one_right w690632 hu1
  have w645496 : 0 ≤ c1 * (K ^ 2 * (1 / R)) := mul_nonneg w450995 (mul_nonneg (by positivity) w961853)
  have w239012 : 0 ≤ w456816 * (K ^ 2 * (1 / R)) := mul_nonneg w690632 (mul_nonneg (by positivity) w961853)
  have w210908 : c1 * ga ≤ w * (K ^ 2 / 4) := mul_le_mul hc1 hga w722207 hw
  have w881752 : w456816 * ga ≤ w / 20 * (K ^ 2 / 4) := mul_le_mul w125360 hga w722207 (by linarith)
  have w413376 : K * w456816 ≤ K * (w / 20) := mul_le_mul_of_nonneg_left w125360 hK0.le
  have w921354 : w456816 ≤ K * w456816 := le_mul_of_one_le_left w690632 hK
  have w247991 : 12 * K ^ 4 * w * w362906 ≤ 12 * K ^ 4 * w * (ga + 2 * (1 / (12 * K ^ 2)) + 1 / R) :=
    mul_le_mul_of_nonneg_left w854799 (mul_nonneg (by positivity) hw)
  have M0 : K ≤ K ^ 2 := by nlinarith
  have w064955 : K ^ 2 ≤ K ^ 3 := by nlinarith
  have M2 : K ^ 2 * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right w064955 hw
  have w654583 : K * w ≤ K ^ 3 * w := mul_le_mul_of_nonneg_right (M0.trans w064955) hw
  have w882884 : w ≤ K ^ 3 * w := le_mul_of_one_le_left hw w053404
  linarith

private theorem w292457 {φ : Type} [Fintype φ] (A : Finset φ) (K c b θ : ℝ) (G : φ → ℕ)
    (d : φ → ℝ)
    (hK : 0 ≤ K) (hc : 0 ≤ c) (hb : b ≤ c) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K) :
    ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ c * K ^ 2 / 3 := by
  have hKc : 0 ≤ K * c := mul_nonneg hK hc
  have w220495 : ∀ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ 1 / 4 * (K * c) := by
    intro f
    have w736210 : (0 : ℝ) ≤ G f := Nat.cast_nonneg _
    have hm : max 0 ((G f : ℝ) * b - 4 * θ) ≤ K * c := by
      apply max_le hKc
      have : (G f : ℝ) * b ≤ (G f : ℝ) * c := mul_le_mul_of_nonneg_left hb w736210
      have : (G f : ℝ) * c ≤ K * c := mul_le_mul_of_nonneg_right (hG f) hc
      linarith
    exact mul_le_mul (hd f).2 hm (le_max_left _ _) (by norm_num)
  have w000095 := mul_nonneg hK hKc
  calc ∑ f ∈ A, d f * max 0 ((G f : ℝ) * b - 4 * θ) ≤ ∑ f, d f * max 0 ((G f : ℝ) * b - 4 * θ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
          (fun f _ _ => mul_nonneg (hd f).1 (le_max_left _ _))
    _ ≤ ∑ _f : φ, 1 / 4 * (K * c) := Finset.sum_le_sum (fun f _ => w220495 f)
    _ = (Fintype.card φ : ℝ) * (1 / 4 * (K * c)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ K * (1 / 4 * (K * c)) := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ c * K ^ 2 / 3 := by linarith

private theorem w751227 {φ : Type} [Fintype φ] (A : Finset φ) (K R a θ γ : ℝ) (G : φ → ℕ)
    (d : φ → ℝ)
    (hK : 0 ≤ K) (w221876 : 0 < R) (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hcard : (Fintype.card φ : ℝ) ≤ K)
    (hd : ∀ f, 0 ≤ d f ∧ d f ≤ 1 / 4) (hG : ∀ f, (G f : ℝ) ≤ K)
    (hA : ∀ f, f ∉ A → G f = 0 ∨ d f < 1 / R)
    (hsum : γ + 1 / K ≤ ∑ f, (G f : ℝ) * d f) :
    a * (γ + 1 / K - K ^ 2 * (1 / R)) - K * θ ≤ ∑ f ∈ A, d f * max 0 ((G f : ℝ) * a - 4 * θ) := by
  classical
  have w205450 : 0 ≤ K * (1 / R) := mul_nonneg hK (one_div_nonneg.mpr w221876.le)
  have w143579 : ∑ f ∈ A, d f ≤ K / 4 := by
    calc ∑ f ∈ A, d f ≤ ∑ f, d f :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun f _ _ => (hd f).1)
      _ ≤ ∑ _f : φ, (1 / 4 : ℝ) := Finset.sum_le_sum (fun f _ => (hd f).2)
      _ = (Fintype.card φ : ℝ) * (1 / 4) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K / 4 := by linarith
  have hex : ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K ^ 2 * (1 / R) := by
    have w220495 : ∀ f ∈ Aᶜ, (G f : ℝ) * d f ≤ K * (1 / R) := by
      intro f hf
      rw [Finset.mem_compl] at hf
      rcases hA f hf with h | h
      · rw [h, Nat.cast_zero, zero_mul]; exact w205450
      · exact mul_le_mul (hG f) h.le (hd f).1 hK
    calc ∑ f ∈ Aᶜ, (G f : ℝ) * d f ≤ ∑ _f ∈ Aᶜ, K * (1 / R) := Finset.sum_le_sum w220495
      _ ≤ ∑ _f : φ, K * (1 / R) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => w205450)
      _ = (Fintype.card φ : ℝ) * (K * (1 / R)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ K * (K * (1 / R)) := mul_le_mul_of_nonneg_right hcard w205450
      _ = K ^ 2 * (1 / R) := by ring
  have hsplit : ∑ f ∈ A, (G f : ℝ) * d f + ∑ f ∈ Aᶜ, (G f : ℝ) * d f = ∑ f, (G f : ℝ) * d f :=
    Finset.sum_add_sum_compl A _
  have w660186 : γ + 1 / K - K ^ 2 * (1 / R) ≤ ∑ f ∈ A, (G f : ℝ) * d f := by linarith
  have w800715 : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) ≤ ∑ f ∈ A, d f * max 0
      ((G f : ℝ) * a - 4 * θ) :=
    Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (le_max_right _ _) (hd f).1)
  have w354342 : ∑ f ∈ A, d f * ((G f : ℝ) * a - 4 * θ) =
      a * ∑ f ∈ A, (G f : ℝ) * d f - 4 * θ * ∑ f ∈ A, d f := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun f _ => by ring)
  have h1 : a * (γ + 1 / K - K ^ 2 * (1 / R)) ≤ a * ∑ f ∈ A, (G f : ℝ) * d f :=
    mul_le_mul_of_nonneg_left w660186 ha
  have h2 : 4 * θ * ∑ f ∈ A, d f ≤ 4 * θ * (K / 4) := mul_le_mul_of_nonneg_left w143579 (by linarith)
  linarith

theorem w328886 : w492506 := by
  intro ι φ _ _ s k _hι hφ hk _hs g τ γ w371900 hτ hj
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have w053404 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ hK
  have hK2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
  have hR : 100 * (k : ℝ) ^ 3 ≤ (v074912.sz k : ℝ) := by exact_mod_cast w894530 k
  have w221876 : (0 : ℝ) < v074912.sz k := by linarith
  have w078812 : (Fintype.card φ : ℝ) ≤ k := by exact_mod_cast hφ
  have heC : v823908.w929299 k = 1 / (12 * (k : ℝ) ^ 2) := rfl
  have he0 : 0 ≤ v823908.w929299 k := by rw [heC]; positivity
  have w176982 : v823908.w929299 k ≤ 1 / 12 := by
    rw [heC]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have w789554 : v823908.w929299 k / k ≤ 1 / 12 := le_trans (div_le_self he0 hK) w176982
  have w532511 : 0 ≤ v823908.w929299 k / k := div_nonneg he0 hK0.le
  have w980654 : ∀ j, j < s → ∑ f, (g j f : ℝ) * w371900 j f ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h := hj j hj'
    calc ∑ f, (g j f : ℝ) * w371900 j f ≤ ∑ _f : φ, (k : ℝ) * (1 / 4) :=
          Finset.sum_le_sum (fun f _ => mul_le_mul (by exact_mod_cast (h.1 f).1) (h.1 f).2.2
            (h.1 f).2.1 hK0.le)
      _ = (Fintype.card φ : ℝ) * ((k : ℝ) * (1 / 4)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((k : ℝ) * (1 / 4)) := mul_le_mul_of_nonneg_right w078812 (by positivity)
      _ = (k : ℝ) ^ 2 / 4 := by ring
  have w148649 : ∀ j, j < s → γ j ≤ (k : ℝ) ^ 2 / 4 := by
    intro j hj'
    have h1 := (hj j hj').2.2
    have h2 := w980654 j hj'
    have h3 : 0 ≤ 1 / (k : ℝ) := by positivity
    linarith
  have w710418 : ∀ l, ⌈(τ l + v823908.w929299 k / k) * (v074912.sz k : ℝ)⌉₊ < v074912.sz k := by
    intro l
    have hy0 : 0 ≤ (τ l + v823908.w929299 k / k) * (v074912.sz k : ℝ) := mul_nonneg
        (by linarith [(hτ l).1]) w221876.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (τ l + v823908.w929299 k / k) * (v074912.sz k : ℝ) ≤ (1 / 4 + 1 / 12) * (v074912.sz k :
        ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith [(hτ l).2]) w221876.le
    have h3 : (⌈(τ l + v823908.w929299 k / k) * (v074912.sz k : ℝ)⌉₊ : ℝ) < v074912.sz k :=
        by linarith
    exact_mod_cast h3
  have hgq : ∀ i : Fin s, ⌈(γ i + 2 * v823908.w929299 k) * (v074912.sz k : ℝ)⌉₊ ≤ k * k * v074912.sz
      k := by
    intro i
    have w183926 := w148649 i i.isLt
    have w528902 := (hj i i.isLt).2.1
    have hy0 : 0 ≤ (γ i + 2 * v823908.w929299 k) * (v074912.sz k : ℝ) := mul_nonneg
        (by linarith) w221876.le
    have h1 := Nat.ceil_lt_add_one hy0
    have h2 : (γ i + 2 * v823908.w929299 k) * (v074912.sz k : ℝ) ≤ ((k : ℝ) ^ 2 / 4 + 1 / 6) *
        (v074912.sz k : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) w221876.le
    have h4 : (v074912.sz k : ℝ) ≤ (k : ℝ) ^ 2 * (v074912.sz k : ℝ) := le_mul_of_one_le_left w221876.le hK2
    have h3 : (⌈(γ i + 2 * v823908.w929299 k) * (v074912.sz k : ℝ)⌉₊ : ℝ) ≤ ((k * k * v074912.sz k :
        ℕ) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast h3
  refine ⟨(fun l => ⟨⌈(τ l + v823908.w929299 k / k) * (v074912.sz k : ℝ)⌉₊, w710418 l⟩,
      fun i => ⟨⌈(γ i + 2 * v823908.w929299 k) * (v074912.sz k : ℝ)⌉₊, Nat.lt_succ_of_le (hgq i)⟩,
      fun i f => ⟨g i f, Nat.lt_succ_of_le ((hj i i.isLt).1 f).1⟩,
      fun i f => decide (1 ≤ g i f ∧ 1 / (v074912.sz k : ℝ) ≤ w371900 i f)), ?_, ?_, ?_⟩

  · unfold w778776
    refine ⟨?_, ?_, ?_⟩
    · intro i f h
      dsimp only at h ⊢
      simp only [decide_eq_true_eq] at h
      exact ⟨rfl, h.1⟩
    · intro l
      have hy0 : 0 ≤ (τ l + v823908.w929299 k / k) * (v074912.sz k : ℝ) := mul_nonneg
          (by linarith [(hτ l).1]) w221876.le
      have h1 := Nat.ceil_lt_add_one hy0
      have h0 := Nat.le_ceil ((τ l + v823908.w929299 k / k) * (v074912.sz k : ℝ))
      have h3 : (τ l + v823908.w929299 k / k + 3 / (v074912.sz k : ℝ)) * (v074912.sz k : ℝ) = (τ l +
          v823908.w929299 k / k) *
          (v074912.sz k : ℝ) + 3 := by
        rw [add_mul, div_mul_cancel₀ (3 : ℝ) w221876.ne']
      unfold w523261
      dsimp only
      push_cast
      constructor
      · rw [le_div_iff₀ w221876]
        exact le_trans h0 (le_max_right _ _)
      · rw [div_le_iff₀ w221876, h3]
        apply max_le <;> linarith
    · intro i
      unfold w862382
      dsimp only
      rw [le_div_iff₀ w221876]
      exact Nat.le_ceil _
  · unfold w706972
    refine ⟨?_, ?_, ?_⟩
    · intro i f _
      exact ((hj i i.isLt).1 f).2.1
    · intro i
      unfold v823908.w051713 v823908.w770292 v823908.w477834 w862382
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, w911698, w036250, w965683, w440749⟩ := w423376 k s (↑i + 1) hk (by omega) (by omega)
      have h12 : 12 * (k : ℝ) ^ 4 * (1 / (12 * (k : ℝ) ^ 4)) = 1 :=
        mul_one_div_cancel (mul_pos (by norm_num) (pow_pos hK0 4)).ne'
      have hw : 0 ≤ v823908.w749975 k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) :=
        mul_nonneg hcpos.le (one_div_nonneg.mpr (by positivity))
      have hwc : v823908.w749975 k s (↑i + 1) * (1 / (12 * (k : ℝ) ^ 4)) ≤ v823908.w749975 k
          s (↑i + 1) * (1 / 12) := by
        apply mul_le_mul_of_nonneg_left _ hcpos.le
        apply one_div_le_one_div_of_le (by norm_num)
        have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hK
        linarith
      have w952903 : v823908.w936705 k s (↑i + 1) ≤ (1 + 2 * (k : ℝ)) * v823908.w004386 k s := by
        unfold v823908.w936705
        have : ((s - (↑i + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - (↑i + 1) ≤ k)
        exact mul_le_mul_of_nonneg_right (by linarith) w965683
      have w854799 : (⌈(γ ↑i + 2 * v823908.w929299 k) * (v074912.sz k : ℝ)⌉₊ : ℝ) / (v074912.sz k : ℝ) ≤
          γ ↑i + 2 * v823908.w929299 k + 1 / (v074912.sz k : ℝ) := by
        have h5 : (γ ↑i + 2 * v823908.w929299 k + 1 / (v074912.sz k : ℝ)) * (v074912.sz k : ℝ) =
            (γ ↑i + 2 * v823908.w929299 k) * (v074912.sz k : ℝ) + 1 := by
          linear_combination one_div_mul_cancel w221876.ne'
        rw [div_le_iff₀ w221876, h5]
        exact (Nat.ceil_lt_add_one (mul_nonneg (by linarith [hi.2.1]) w221876.le)).le
      refine w555309 (k : ℝ) (v074912.sz k : ℝ) (v823908.w749975 k s (↑i + 1) * (1 / (12 * (k : ℝ)
          ^ 4))) _ _
        (v823908.w749975 k s (↑i + 1 - 1)) _ _ (γ ↑i) _ _ hK hR hw
        (by linear_combination (-v823908.w749975 k s (↑i + 1)) * h12) heC w911698 w036250 w965683 w440749 w952903 hi.2.1
        (w148649 i i.isLt) w854799 ?_
      refine w751227 _ (k : ℝ) (v074912.sz k : ℝ) _ (v823908.w004386 k s) (γ ↑i)
          (fun f => g ↑i f)
        (fun f => w371900 ↑i f) hK0.le w221876 (by linarith) w965683 w078812 (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩)
        (fun f => by exact_mod_cast (hi.1 f).1) (fun f hf => ?_) hi.2.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, not_and,
        not_le] at hf
      by_cases hg : g ↑i f = 0
      · exact Or.inl hg
      · exact Or.inr (hf (by omega))
    · intro i
      unfold v823908.w770292 v823908.w477834
      dsimp only
      have hi := hj i i.isLt
      obtain ⟨hcpos, w911698, -, w965683, -⟩ := w423376 k s (↑i + 1) hk (by omega) (by omega)
      have hb : v823908.w749975 k s (↑i + 1) - 2 * v823908.w749975 k s (↑i + 1 - 1) - 4 *
          v823908.w004386 k s ≤ v823908.w749975 k s (↑i + 1) :=
          by linarith
      exact w292457 _ (k : ℝ) (v823908.w749975 k s (↑i + 1)) _ (v823908.w004386 k s)
          (fun f => g ↑i f)
        (fun f => w371900 ↑i f) hK0.le hcpos.le hb w965683 w078812
        (fun f => ⟨(hi.1 f).2.1, (hi.1 f).2.2⟩) (fun f => by exact_mod_cast (hi.1 f).1)
  · intro i f
    simp only [decide_eq_true_eq]

end w403962.w895625
