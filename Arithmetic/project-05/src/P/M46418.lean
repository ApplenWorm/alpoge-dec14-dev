module
public import P.M77983

@[expose] public section

namespace w439130.V.w850248

open Finset

variable {F : Type} [Field F]

theorem w777179 (w : AbsoluteValue F ℝ) (n : ℕ) (b : ℕ → F) (x : F)
    (h : x ^ n + ∑ k ∈ range n, b k * x ^ k = 0) : w x ≤ max 1 (∑ k ∈ range n, w (b k)) := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have h1 : 1 < w x := lt_of_le_of_lt (le_max_left _ _) hlt
  have h2 : ∑ k ∈ range n, w (b k) < w x := lt_of_le_of_lt (le_max_right _ _) hlt
  obtain _ | n := n
  · simp at h
  have hx : x ^ (n + 1) = -∑ k ∈ range (n + 1), b k * x ^ k := eq_neg_of_add_eq_zero_left h
  have key : w x ^ (n + 1) ≤ (∑ k ∈ range (n + 1), w (b k)) * w x ^ n := by
    calc w x ^ (n + 1) = w (x ^ (n + 1)) := (w.map_pow x _).symm
      _ = w (∑ k ∈ range (n + 1), b k * x ^ k) := by rw [hx, AbsoluteValue.map_neg]
      _ ≤ ∑ k ∈ range (n + 1), w (b k * x ^ k) := w.sum_le _ _
      _ ≤ ∑ k ∈ range (n + 1), w (b k) * w x ^ n := by
          refine sum_le_sum fun k hk => ?_
          rw [w.map_mul, w.map_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.mp (mem_range.mp hk)))
            (w.nonneg _)
      _ = (∑ k ∈ range (n + 1), w (b k)) * w x ^ n := by rw [sum_mul]
  have hpos : 0 < w x ^ n := pow_pos (by linarith) n
  have w415429 : w x ^ n * w x ≤ w x ^ n * ∑ k ∈ range (n + 1), w (b k) := by
    calc w x ^ n * w x = w x ^ (n + 1) := (pow_succ _ _).symm
      _ ≤ (∑ k ∈ range (n + 1), w (b k)) * w x ^ n := key
      _ = w x ^ n * ∑ k ∈ range (n + 1), w (b k) := mul_comm _ _
  linarith [le_of_mul_le_mul_left w415429 hpos]

theorem w795075 {w : AbsoluteValue F ℝ} (hw : IsNonarchimedean w) {α : Type} (s : Finset α)
    (f : α → F) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ a ∈ s, w (f a) ≤ M) : w (∑ a ∈ s, f a) ≤ M :=
  Finset.sum_induction f (fun z => w z ≤ M) (fun a b ha hb => (hw a b).trans (max_le ha hb))
    (by rw [w.map_zero]; exact hM) hf

theorem w805587 (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) (n : ℕ) (b : ℕ → F)
    (x : F) {M : ℝ} (hM : 1 ≤ M) (hb : ∀ k ∈ range n, w (b k) ≤ M)
    (h : x ^ n + ∑ k ∈ range n, b k * x ^ k = 0) : w x ≤ M := by
  by_contra hlt
  replace hlt := not_le.mp hlt
  have h1 : 1 < w x := lt_of_le_of_lt hM hlt
  obtain _ | n := n
  · simp at h
  have hx : x ^ (n + 1) = -∑ k ∈ range (n + 1), b k * x ^ k := eq_neg_of_add_eq_zero_left h
  have key : w x ^ (n + 1) ≤ M * w x ^ n := by
    rw [← w.map_pow, hx, AbsoluteValue.map_neg]
    refine w795075 hw _ _ (mul_nonneg (by linarith) (pow_nonneg (w.nonneg _) _))
      fun k hk => ?_
    rw [w.map_mul, w.map_pow]
    exact mul_le_mul (hb k hk) (pow_le_pow_right₀ h1.le (Nat.lt_succ_iff.mp (mem_range.mp hk)))
      (pow_nonneg (w.nonneg _) _) (by linarith)
  have hpos : 0 < w x ^ n := pow_pos (by linarith) n
  have w415429 : w x ^ n * w x ≤ w x ^ n * M := by
    calc w x ^ n * w x = w x ^ (n + 1) := (pow_succ _ _).symm
      _ ≤ M * w x ^ n := key
      _ = w x ^ n * M := mul_comm _ _
  linarith [le_of_mul_le_mul_left w415429 hpos]

theorem w474531 : w644346 := by
  classical
  intro K _ _ κ ι y ρ w681658
  obtain ⟨p, w295639, hp⟩ := w681658
  set n := p.natDegree with hn
  have w787427 : ∀ k, ∃ P : MvPolynomial ι κ,
      (k < n → MvPolynomial.aeval y P = (p.coeff k : K)) ∧ (n ≤ k → P = 0) := by
    intro k
    by_cases hk : k < n
    · obtain ⟨P, hP⟩ : (p.coeff k : K) ∈ (MvPolynomial.aeval (R := κ) y).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]
        exact (p.coeff k).2
      exact ⟨P, fun _ => hP, fun h => absurd hk (not_lt.mpr h)⟩
    · exact ⟨0, fun h => absurd h hk, fun _ => rfl⟩
  choose P hP hP0 using w787427
  obtain ⟨S, w146114, w404613⟩ : ∃ S : Finset K, (∀ c ∈ S, c ∈ κ) ∧
      ∀ k, ∀ d ∈ (P k).support, ((P k).coeff d : K) ∈ S := by
    refine ⟨(range n).biUnion fun k => (P k).support.image fun d => ((P k).coeff d : K), ?_, ?_⟩
    · intro c hc
      simp only [mem_biUnion, mem_image] at hc
      obtain ⟨k, -, d, -, rfl⟩ := hc
      exact ((P k).coeff d).2
    · intro k d hd
      by_cases hk : k < n
      · exact mem_biUnion.mpr ⟨k, mem_range.mpr hk, mem_image_of_mem _ hd⟩
      · rw [hP0 k (not_lt.mp hk)] at hd
        simp at hd
  have w576019 : ρ ^ n + ∑ k ∈ range n, (p.coeff k : K) * ρ ^ k = 0 := by
    have h := hp
    rw [Polynomial.eval₂_eq_sum_range, sum_range_succ, ← hn, w295639.coeff_natDegree, map_one, one_mul,
      add_comm] at h
    exact h
  refine ⟨S, ∑ k ∈ range n, (P k).support.card + 1, w146114, ?_⟩
  intro A hSA hy w574023 F _ φ w m hm w945463 hwy
  have w970366 : ∀ k d, ((P k).coeff d : K) ∈ A := by
    intro k d
    by_cases hd : d ∈ (P k).support
    · exact hSA _ (w404613 k d hd)
    · rw [MvPolynomial.mem_support_iff, not_not] at hd
      rw [hd, ZeroMemClass.coe_zero]
      exact A.zero_mem
  have w728137 : ∀ d : ι →₀ ℕ, w (∏ i ∈ d.support, φ ((⟨y i, hy i⟩ : A) ^ d i)) ≤ 1 := fun d =>
    Finset.prod_induction _ (fun z => w z ≤ 1)
      (fun a b ha hb => by
        rw [w.map_mul]
        exact (mul_le_mul ha hb (w.nonneg _) zero_le_one).trans (mul_one 1).le)
      (by rw [w.map_one]) (fun i _ => by
        rw [map_pow, w.map_pow]
        exact pow_le_one₀ (w.nonneg _) (hwy i))
  have w220495 : ∀ k, ∀ d ∈ (P k).support,
      w (φ ((⟨_, w970366 k d⟩ : A) * ∏ i ∈ d.support, (⟨y i, hy i⟩ : A) ^ d i)) ≤ m := by
    intro k d hd
    rw [map_mul, w.map_mul, map_prod]
    exact (mul_le_mul (w945463 _ (w404613 k d hd)) (w728137 d) (w.nonneg _) (by linarith)).trans (mul_one m).le
  obtain ⟨w435247, w772803, w203463, w314666⟩ : ∃ w435247 : ℕ → A, (∀ k < n, (w435247 k : K) = p.coeff k) ∧
      (∀ k, w (φ (w435247 k)) ≤ (P k).support.card * m) ∧ (IsNonarchimedean w → ∀ k, w (φ (w435247 k)) ≤ m) := by
    refine ⟨fun k => ∑ d ∈ (P k).support, (⟨_, w970366 k d⟩ : A) * ∏ i ∈ d.support, (⟨y i, hy i⟩ : A) ^ d i,
      ?_, ?_, ?_⟩
    · intro k hk
      rw [← hP k hk, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
      push_cast
      rfl
    · intro k
      dsimp only
      rw [map_sum]
      refine (w.sum_le _ _).trans ((sum_le_sum fun d hd => w220495 k d hd).trans_eq ?_)
      rw [sum_const, nsmul_eq_mul]
    · intro hw k
      dsimp only
      rw [map_sum]
      exact w795075 hw _ _ (by linarith) (w220495 k)
  have w114503 : (⟨ρ, w574023⟩ : A) ^ n + ∑ k ∈ range n, w435247 k * (⟨ρ, w574023⟩ : A) ^ k = 0 := by
    apply Subtype.val_injective
    push_cast
    rw [← w576019]
    congr 1
    exact sum_congr rfl fun k hk => by rw [w772803 k (mem_range.mp hk)]
  have w844770 : φ ⟨ρ, w574023⟩ ^ n + ∑ k ∈ range n, φ (w435247 k) * φ ⟨ρ, w574023⟩ ^ k = 0 := by
    simpa only [map_add, map_pow, map_sum, map_mul, map_zero] using congrArg φ w114503
  have hsum : ∑ k ∈ range n, w (φ (w435247 k)) ≤ (∑ k ∈ range n, ((P k).support.card : ℝ)) * m := by
    rw [sum_mul]
    exact sum_le_sum fun k _ => w203463 k
  have hcard : 0 ≤ ∑ k ∈ range n, ((P k).support.card : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨(w777179 w n (fun k => φ (w435247 k)) _ w844770).trans (max_le ?_ ?_),
    fun hw => w805587 w hw n (fun k => φ (w435247 k)) _ hm (fun k _ => w314666 hw k) w844770⟩
  · push_cast
    nlinarith
  · push_cast
    nlinarith

end w439130.V.w850248
