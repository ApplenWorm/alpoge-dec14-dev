import P.M44798

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w089526
open w357961 MvPolynomial

private theorem w291279 (a b : ℤ) : w439130.v023688 (a * b) ≤ w439130.v023688 a + w439130.v023688 b := by
  unfold w439130.v023688
  have ha : (0 : ℝ) < max 1 |(a : ℝ)| := lt_max_of_lt_left one_pos
  have hb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_max_of_lt_left one_pos
  rw [← Real.log_mul ha.ne' hb.ne']
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le ?_ ?_)
  · nlinarith [le_max_left 1 |(a : ℝ)|, le_max_left 1 |(b : ℝ)|]
  · push_cast
    rw [abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) ha.le

private theorem w729829 {α : Type} (t : Finset α) (x : α → ℤ) :
    w439130.v023688 (∏ i ∈ t, x i) ≤ ∑ i ∈ t, w439130.v023688 (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [w439130.v023688]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (w291279 _ _).trans (by linarith)

private theorem w232990 {ι : Type} {w : ι → ℕ} {B : ℕ} (U : MvPolynomial ι ℤ)
    (hw : ∀ i, w i ≤ B) :
    w940087 w U ≤ U.totalDegree * B := by
  refine Finset.sup_le fun a ha => ?_
  calc Finsupp.weight w a ≤ (a.sum fun _ e => e) * B := by
        rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hw i)
    _ ≤ U.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree ha)

private theorem w060593 {n k : ℕ} :
    (w283026 n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [w283026]

private theorem w540645 {ι : Type} {n k : ℕ} {τ : ι → ℝ} {l : ι} (h : τ l ≤ 1 / 4) :
    w445442 n k τ l ≤ (n + 1) * k ^ 2 := by
  rw [w445442, Nat.ceil_le, w060593]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

private theorem w391437 {k : ℕ} (hk : 1 ≤ k) :
    0 < w776732 k ∧ w776732 k ≤ 1 / 40 := by
  have w911673 : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hk)
  exact ⟨by unfold w776732; positivity,
    one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

private theorem w931846 {n k : ℕ} (hk : 1 ≤ k) :
    0 < 1 / (w283026 n k : ℝ) ∧ 1 / (w283026 n k : ℝ) ≤ 1 / 4 := by
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hk)
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [w060593]
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by nlinarith)⟩

private theorem w790921 {n k : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) :
    0 ≤ w534108 n k ∧
      ((n : ℝ) + 1) * (k : ℝ) ^ 2 * w534108 n k ≤ 3 / (40 * (k : ℝ)) := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have w156710 : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * w534108 n k =
      (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold w534108 w776732 w330807
    rw [w060593]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨?_, ?_⟩
  · unfold w534108
    have := (w391437 hk).1
    have := (w931846 (n := n) hk).1
    positivity
  · rw [e, show (3 : ℝ) / (40 * k) = (3 / 10) / (4 * k) by ring]
    gcongr
    linarith

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem w900454 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) :
    Fintype.card (w443265 ι φ s) ≤ w871630 k ∧
      Fintype.card (w866719 κ φ s) ≤ w871630 k ∧
      Fintype.card φ ≤ w871630 k ∧ n ≤ w871630 k ∧ s ≤ w871630 k ∧ k < w871630 k ∧
      1 ≤ k := by
  have hk : 1 ≤ k := by omega
  have w809874 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h12 : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  have w963968 : s * Fintype.card φ ≤ k ^ 2 := sq k ▸ Nat.mul_le_mul hs hφ
  simp only [w871630, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hk⟩ <;> nlinarith

theorem w594641 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {w993658 : ℕ} {J : ℝ} {z : ι → ℤ}
    {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ}
    {γ : ℕ → ℝ} {M : ℤ} (w513829 : 0 < J) (hC : w439130.w949381.w776062 s k w993658 J z ρ u g τ γ) (hM : M
        ≠ 0)
    (w354958 : w439130.v023688 M ≤ k * J) :
    (∀ l, 0 ≤ w468229 (s := s) n k τ u l ∧ w468229 (s := s) n k τ u l ≤ 1 / 4) ∧
    (∀ j < s, (∀ f, g j f ≤ w871630 k ∧ 0 < eval z (u j f) ∧
        eval z (u j f) ∣ w964840 s z u M ∧ w439130.v023688 (eval z (u j f)) ≤ (w330807 k * J) / 4) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ w172225 k γ j ∧
      w172225 k γ j + 1 / (w871630 k : ℝ) ≤
        ∑ f, g j f * (w439130.v023688 (eval z (u j f)) / (w330807 k * J))) ∧
    w964840 s z u M ≠ 0 ∧
      w439130.v023688 (w964840 s z u M) ≤ (w871630 k : ℝ) * (w330807 k * J) := by
  obtain ⟨hz, -, hu⟩ := hC
  have hk : 1 ≤ k := by omega
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have w890153 : (w330807 k : ℝ) = 4 * k := by simp [w330807]
  have w121855 : (w871630 k : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [w871630]
  obtain ⟨w404670, hT⟩ := w790921 hk hnk
  obtain ⟨he0, he1⟩ := w391437 hk
  obtain ⟨hr0, hr1⟩ := w931846 (n := n) hk
  have w560937 : 3 / (40 * (k : ℝ)) ≤ 3 / 40 := by gcongr; linarith
  have hN1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
    nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have w764905 : ∀ l, (w445442 n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := fun l => by
    exact_mod_cast w540645 (hz l).2
  refine ⟨fun l => ?_, fun j hj => ?_, ?_, ?_⟩
  · rcases l with l | _ | ⟨⟨j, f⟩, a⟩
    · change 0 ≤ (w445442 n k τ l : ℝ) * w534108 n k ∧
        (w445442 n k τ l : ℝ) * w534108 n k ≤ 1 / 4
      exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_right (w764905 l) w404670]⟩
    · change 0 ≤ w534108 n k ∧ w534108 n k ≤ 1 / 4
      exact ⟨w404670, by nlinarith [mul_le_mul_of_nonneg_right hN1 w404670]⟩
    · fin_cases a
      · change 0 ≤ 1 / (4 * (w330807 k : ℝ)) ∧ 1 / (4 * (w330807 k : ℝ)) ≤ 1 / 4
        rw [w890153]
        exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
      · change 0 ≤ (w940087 (w445442 n k τ) (u j f) : ℝ) * w534108 n k ∧
          (w940087 (w445442 n k τ) (u j f) : ℝ) * w534108 n k ≤ 1 / 4
        have hE : (w940087 (w445442 n k τ) (u j f) : ℝ) ≤
            k * (((n : ℝ) + 1) * (k : ℝ) ^ 2) := by
          have := (w232990 (u j f) fun l => w540645 (hz l).2).trans
            (Nat.mul_le_mul_right ((n + 1) * k ^ 2) ((hu j j.isLt).1 f).1.1)
          exact_mod_cast this
        have : (k : ℝ) * (3 / (40 * k)) = 3 / 40 := by field_simp
        refine ⟨by positivity, ?_⟩
        nlinarith [mul_le_mul_of_nonneg_right hE w404670, mul_le_mul_of_nonneg_left hT hK0.le]
      · change 0 ≤ (1 / 4 + w776732 k) / (w330807 k : ℝ) ∧
          (1 / 4 + w776732 k) / (w330807 k : ℝ) ≤ 1 / 4
        rw [w890153, div_le_iff₀ (by linarith)]
        exact ⟨by positivity, by linarith⟩
      · change 0 ≤ (1 / (w283026 n k : ℝ) + 2 * w776732 k) / (w330807 k : ℝ) ∧
          (1 / (w283026 n k : ℝ) + 2 * w776732 k) / (w330807 k : ℝ) ≤ 1 / 4
        rw [w890153, div_le_iff₀ (by linarith)]
        exact ⟨by positivity, by linarith⟩
  · obtain ⟨hf, w683248, w528902, hγ⟩ := hu j hj
    refine ⟨fun f => ⟨?_, (hf f).2.2.1, ?_, ?_⟩, w683248, ?_, ?_⟩
    · have := Nat.le_self_pow (by norm_num : 8 ≠ 0) k
      have := (hf f).2.1
      unfold w871630
      omega
    · have h1 : eval z (u j f) ∣ ∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f') :=
        Finset.dvd_prod_of_mem (fun f' => eval z (u j f')) (Finset.mem_univ f)
      exact dvd_mul_of_dvd_right (h1.trans (Finset.dvd_prod_of_mem
        (fun j' : Fin s => ∏ f', eval z (u j' f')) (Finset.mem_univ _))) M
    · rw [w890153]
      nlinarith [(hf f).2.2.2, mul_le_mul_of_nonneg_right hK w513829.le]
    · exact div_nonneg (add_nonneg w528902 (by positivity)) (Nat.cast_nonneg _)
    · have hsum : ∑ f, (g j f : ℝ) * (w439130.v023688 (eval z (u j f)) / (w330807 k * J)) =
          (∑ f, (g j f : ℝ) * (w439130.v023688 (eval z (u j f)) / J)) / (4 * k) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [w890153]
        ring
      have w740289 : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (2 * k) / (4 * k) := by
        rw [div_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith [pow_le_pow_right₀ hK (by norm_num : 2 ≤ 8)]
      rw [hsum, w172225, w890153, w121855]
      calc (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (1000 * (k : ℝ) ^ 8)
          ≤ (γ j + 1 / k) / (4 * k) := by
            rw [show (γ j + 1 / k) / (4 * k) = (γ j + 1 / (2 * (k : ℝ))) / (4 * k) +
              1 / (2 * k) / (4 * k) by ring]
            linarith
        _ ≤ _ := by gcongr
  · exact mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ =>
      Finset.prod_ne_zero_iff.mpr fun f _ => ((hu j j.isLt).1 f).2.2.1.ne')
  · have w728137 : w439130.v023688 (∏ j : Fin s, ∏ f, eval z (u j f)) ≤ (s * Fintype.card φ : ℕ) * (J / 4) :=
      calc w439130.v023688 (∏ j : Fin s, ∏ f, eval z (u j f)) ≤ ∑ j : Fin s, ∑ f, w439130.v023688 (eval z (u j
          f)) :=
            (w729829 _ _).trans (Finset.sum_le_sum fun j _ => w729829 _ _)
        _ ≤ ∑ _j : Fin s, ∑ _f : φ, J / 4 :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun f _ => ((hu j j.isLt).1 f).2.2.2
        _ = (s * Fintype.card φ : ℕ) * (J / 4) := by simp [mul_assoc]
    have w963968 : ((s * Fintype.card φ : ℕ) : ℝ) ≤ (k : ℝ) ^ 9 := by
      have : s * Fintype.card φ ≤ k ^ 9 :=
        (Nat.mul_le_mul hs hφ).trans (sq k ▸ Nat.pow_le_pow_right hk (by norm_num))
      exact_mod_cast this
    have w986159 : (k : ℝ) ≤ (k : ℝ) ^ 9 := le_self_pow₀ hK (by norm_num)
    rw [w964840, w121855, w890153]
    nlinarith [w291279 M (∏ j : Fin s, ∏ f, eval z (u j f)),
      mul_le_mul_of_nonneg_right w986159 w513829.le,
      mul_le_mul_of_nonneg_right w963968 (by linarith : (0 : ℝ) ≤ J / 4)]

end w403962.w089526
