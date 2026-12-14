module

public import P.M90396
public import P.M49100
public import P.M94009
public import P.M72927

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.v426013

open w883580 w920300.w771498 w920300.v468098.w784141 w920300.w932334

open Classical

theorem w352092 (η β : ℝ) (r h₀ : ℕ) (t : Fin (w809580 β r h₀)) (k : ℤ) : w137773 η β r h₀ t k ≤ r :=
  w378254 η β r h₀ _ k

theorem w565882 {η β : ℝ} {r h₀ : ℕ} {x : Fin (w021946 β r + 1) × Fin (2 ^ h₀)} {k : ℤ}
    (hk : w881689 η β r h₀ x k ≠ 0) : w185362 1 η β k := by
  by_contra hI
  apply hk
  unfold w881689
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro ν _
  simp [w719490, hI]

private lemma w012704 {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 500) :
    Real.log (7 / 5 * (1 + β)) - Real.log (7 / 5 * (1 - β)) ≤ 3 * β := by
  rw [Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith)]
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + β by linarith)
  have h2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - β by linarith)
  have h3 : (1 - β)⁻¹ ≤ 1 + 2 * β := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

theorem w484585 {η β : ℝ} {r h₀ : ℕ} (hη : 0 < η) (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 500) :
    w875043 η (w137773 η β r h₀) := by
  intro t k w713276
  obtain ⟨hk, -, he, -⟩ := w849958 one_pos hη (by linarith) (w565882 (x := w404753 β r h₀ t) w713276)
  exact ⟨hk.le, he.trans (by norm_num)⟩

theorem w663940 {η β β₀ : ℝ} {r h₀ : ℕ} (hη : 0 < η) (hβ : 0 ≤ β) (hβ₀ : 3 * β ≤ β₀) (hβ' : β ≤ 1 / 500)
    (t : Fin (w809580 β r h₀)) (k : ℤ) (hk : w137773 η β r h₀ t k ≠ 0) :
    0 ≤ k - w493548 η β ∧ (k - w493548 η β + 1) * η ≤ β₀ := by
  have hI := w565882 (x := w404753 β r h₀ t) hk
  simp only [w185362, w841399, w716089, one_mul, mul_one] at hI
  obtain ⟨h1, h2⟩ := hI
  have hP : (0 : ℝ) < 7 / 5 * (1 - β) := by nlinarith
  have w890963 : Real.log (7 / 5 * (1 - β)) ≤ k * η := (Real.log_le_iff_le_exp hP).2 h1
  have w578897 : ((k : ℝ) + 1) * η ≤ Real.log (7 / 5 * (1 + β)) :=
    (Real.le_log_iff_exp_le (by nlinarith)).2 h2
  have w532320 : Real.log (7 / 5 * (1 - β)) ≤ w493548 η β * η := by
    have := Int.le_ceil (Real.log (7 / 5 * (1 - β)) / η)
    rw [div_le_iff₀ hη] at this
    exact this
  have hle : w493548 η β ≤ k := by
    unfold w493548
    exact Int.ceil_le.2 ((div_le_iff₀ hη).2 w890963)
  have w463900 := w012704 hβ hβ'
  refine ⟨by omega, ?_⟩
  nlinarith

theorem w694326 {η β : ℝ} (hη : 0 < η) (hβ' : β ≤ 1 / 500) : 0 ≤ w493548 η β := by
  unfold w493548
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by linarith)) hη.le)

theorem w067616 {η β : ℝ} (hη : 0 < η) (w018422 : η ≤ 1 / 100) (hβ : 0 ≤ β) (hβ' : β ≤ 1 / 500) :
    |(w493548 η β : ℝ) * η| ≤ 1 := by
  have h0 := w694326 hη hβ'
  have w918091 : (0 : ℝ) ≤ w493548 η β := by exact_mod_cast h0
  have hc := Int.ceil_lt_add_one (Real.log (7 / 5 * (1 - β)) / η)
  have hc' : (w493548 η β : ℝ) * η < Real.log (7 / 5 * (1 - β)) + η := by
    have := mul_lt_mul_of_pos_right hc hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    exact this
  have hl := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 7 / 5 * (1 - β) by nlinarith)
  rw [abs_le]
  constructor <;> nlinarith

private lemma w193420 (n : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy : y < n) :
    ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ ((Finset.univ.filter fun l : Fin n => ((l : ℕ) : ℝ) ≤ y).card : ℝ) := by
  have hfl : ⌊y⌋₊ < n := by
    have : (⌊y⌋₊ : ℝ) < n := (Nat.floor_le hy0).trans_lt hy
    exact_mod_cast this
  have hle : ⌊y⌋₊ + 1 ≤ n := hfl
  have key := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin (⌊y⌋₊ + 1))))
    (t := Finset.univ.filter fun l : Fin n => ((l : ℕ) : ℝ) ≤ y) (Fin.castLE hle)
    (fun i _ => by
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      have hi : (i : ℕ) ≤ ⌊y⌋₊ := Nat.lt_succ_iff.1 i.isLt
      simp only [Fin.val_castLE]
      exact (Nat.cast_le.2 hi).trans (Nat.floor_le hy0))
    (Fin.castLE_injective hle).injOn
  simp only [Finset.card_univ, Fintype.card_fin] at key
  exact_mod_cast key

private lemma w610997 {η β : ℝ} {r h₀ : ℕ} (hN : v037641 1 η β r 0) (x : Fin (w021946 β r + 1) × Fin (2 ^ h₀))
    (hl : ((x.1 : ℕ) : ℝ) ≤ β * w021946 β r / 20) (w573381 : ((x.2 : ℕ) : ℝ) + 1 ≤ β * 2 ^ h₀ / 70) {k : ℤ}
    (hk : 7 / 5 * (1 - β / 20) ≤ Real.exp (k * η))
    (hk' : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β / 20)) :
    β * r / 20 ≤ (w881689 η β r h₀ x k : ℝ) := by
  have hβ := hN.w751549
  have hβ' := hN.w496059
  have hr : (1 : ℝ) ≤ r := by exact_mod_cast hN.w879364
  have hy0 : 0 ≤ β * r / 20 := by positivity
  have hylt : β * r / 20 < r := by nlinarith
  have hfl : ⌊β * r / 20⌋₊ < r := by
    have : (⌊β * r / 20⌋₊ : ℝ) < r := (Nat.floor_le hy0).trans_lt hylt
    exact_mod_cast this
  have hcard : ⌊β * r / 20⌋₊ + 1 ≤ w881689 η β r h₀ x k := by
    unfold w881689
    rw [← Finset.card_range (⌊β * r / 20⌋₊ + 1)]
    apply Finset.card_le_card
    intro ν hν
    rw [Finset.mem_range] at hν
    have w976881 : (ν : ℝ) ≤ β * r / 20 := (Nat.cast_le.2 (Nat.lt_succ_iff.1 hν)).trans (Nat.floor_le hy0)
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have w112245 := w696133 (k := k) (l := (x.1 : ℕ)) (ν := ν) hN w976881 hl
      (by unfold w841399; linarith) (by unfold w716089 w841399; linarith)
    rw [← NNReal.coe_le_coe]
    push_cast
    have h2 : (0 : ℝ) ≤ 2 ^ h₀ := by positivity
    nlinarith
  have h1 : β * r / 20 < (⌊β * r / 20⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : ((⌊β * r / 20⌋₊ + 1 : ℕ) : ℝ) ≤ (w881689 η β r h₀ x k : ℝ) := by exact_mod_cast hcard
  push_cast at h2
  linarith

private lemma w954686 {η β : ℝ} {r h₀ : ℕ} (hN : v037641 1 η β r 0) (hh : 2 ≤ β * 2 ^ h₀ / 70) {k : ℤ}
    (hk : 7 / 5 * (1 - β / 20) ≤ Real.exp (k * η))
    (hk' : Real.exp ((k + 1) * η) ≤ 7 / 5 * (1 + β / 20)) :
    β ^ 3 * r / 112000 ≤ (∑ t, (w137773 η β r h₀ t k : ℝ)) / w809580 β r h₀ := by
  have hβ := hN.w751549
  have hβ' := hN.w496059
  have hsum : ∑ t, (w137773 η β r h₀ t k : ℝ) = ∑ x, (w881689 η β r h₀ x k : ℝ) :=
    Equiv.sum_comp (w404753 β r h₀) (fun x => (w881689 η β r h₀ x k : ℝ))
  rw [hsum]
  set n := w021946 β r with hn
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : (0 : ℝ) < 2 ^ h₀ := by positivity
  set A := Finset.univ.filter fun l : Fin (n + 1) => ((l : ℕ) : ℝ) ≤ β * n / 20 with hA
  set B := Finset.univ.filter fun v : Fin (2 ^ h₀) => ((v : ℕ) : ℝ) ≤ β * 2 ^ h₀ / 70 - 1 with hB
  have w970366 := w193420 (n + 1) (y := β * n / 20) (by positivity) (by push_cast; nlinarith)
  have w536415 := w193420 (2 ^ h₀) (y := β * 2 ^ h₀ / 70 - 1) (by linarith) (by push_cast; nlinarith)
  rw [← hA] at w970366
  rw [← hB] at w536415
  push_cast at w970366 w536415
  have hfA := Nat.lt_floor_add_one (β * n / 20)
  have w511706 : (0 : ℝ) ≤ ⌊β * n / 20⌋₊ := Nat.cast_nonneg _
  have hfB := Nat.lt_floor_add_one (β * 2 ^ h₀ / 70 - 1)
  have hA' : β * (n + 1) / 40 ≤ (A.card : ℝ) := by nlinarith
  have hB' : β * 2 ^ h₀ / 140 ≤ (B.card : ℝ) := by nlinarith
  have hD : ∀ x ∈ A ×ˢ B, β * r / 20 ≤ (w881689 η β r h₀ x k : ℝ) := fun x hx => by
    rw [Finset.mem_product] at hx
    have h1 := (Finset.mem_filter.1 hx.1).2
    have h2 := (Finset.mem_filter.1 hx.2).2
    exact w610997 hN x h1 (by linarith) hk hk'
  have hS : ((A ×ˢ B).card : ℝ) * (β * r / 20) ≤ ∑ x, (w881689 η β r h₀ x k : ℝ) := by
    calc ((A ×ˢ B).card : ℝ) * (β * r / 20) ≤ ∑ x ∈ A ×ˢ B, (w881689 η β r h₀ x k : ℝ) := by
          have := Finset.card_nsmul_le_sum (A ×ˢ B) (fun x => (w881689 η β r h₀ x k : ℝ)) (β * r / 20) hD
          simpa [nsmul_eq_mul] using this
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
  rw [Finset.card_product] at hS
  push_cast at hS
  have hN' : (w809580 β r h₀ : ℝ) = (n + 1) * 2 ^ h₀ := by simp only [w809580]; push_cast; ring
  rw [hN', le_div_iff₀ (by positivity)]
  have hr0 : (0 : ℝ) ≤ β * r / 20 := by positivity
  calc β ^ 3 * r / 112000 * ((n + 1) * 2 ^ h₀)
        = (β * (n + 1) / 40) * (β * 2 ^ h₀ / 140) * (β * r / 20) := by ring
    _ ≤ (A.card : ℝ) * (B.card : ℝ) * (β * r / 20) := by gcongr
    _ ≤ _ := hS

theorem w439975 : ∃ c : ℝ, 0 < c ∧ ∀ {η β₀ : ℝ} {r h₀ : ℕ}, 0 < β₀ → β₀ ≤ 1 / 100 → 0 < η →
    η ≤ β₀ ^ 2 / 10 ^ 6 → 10 ^ 6 / β₀ ≤ r → 10 ^ 6 / β₀ ≤ 2 ^ h₀ →
    c * β₀ ^ 4 * r ≤ η * ∑ k ∈ Finset.Ico (w493548 η (w558871 β₀)) (w493548 η (w558871 β₀) + ⌈β₀ / η⌉),
      (∑ t, (w137773 η (w558871 β₀) r h₀ t k : ℝ)) / w809580 (w558871 β₀) r h₀ := by
  refine ⟨1 / 10 ^ 10, by norm_num, ?_⟩
  intro η β₀ r h₀ h0 h1 hη w018422 hr hh
  have hb1 : β₀ / 5 ≤ w558871 β₀ := le_min (by linarith) (by linarith)
  have hb2 : 3 * w558871 β₀ ≤ β₀ := by
    have := min_le_left (β₀ / 3) (1 / 500)
    unfold w558871
    linarith
  have w924906 : w558871 β₀ ≤ 1 / 500 := min_le_right _ _
  set β := w558871 β₀ with w499597
  have hβ : 0 < β := by linarith
  have hsq : β₀ ^ 2 ≤ β₀ / 100 := by nlinarith
  have w333829 : η ≤ β / 100 := by linarith
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ 10 ^ 6 / β₀ := (one_le_div h0).2 (by linarith)
    exact_mod_cast this.trans hr
  have hN : v037641 1 η β r 0 := ⟨one_pos, hβ, by linarith, hη, w333829, hr1, le_rfl⟩
  have w004599 : 2 ≤ β * 2 ^ h₀ / 70 := by
    have w911673 : 10 ^ 6 ≤ β₀ * (2 : ℝ) ^ h₀ := by
      rw [div_le_iff₀ h0] at hh
      linarith
    have := mul_le_mul_of_nonneg_right hb1 (show (0 : ℝ) ≤ 2 ^ h₀ by positivity)
    nlinarith
  set x := β / 20 with hx
  have hx0 : 0 < x := by positivity
  have w984379 : x ≤ 1 / 10000 := by linarith
  set w829584 := Real.log (7 / 5 * (1 - x)) with w364312
  set w084172 := Real.log (7 / 5 * (1 + x)) with w836084
  set w763331 := Real.log (7 / 5 * (1 - β)) with w262360
  set w456038 : ℤ := ⌈w829584 / η⌉ with w578897
  set m : ℕ := ⌊β / 40 / η⌋₊ with hm
  set w450000 := w493548 η β with w532320
  have w361177 : w829584 + 3 * β / 40 ≤ w084172 := by
    rw [w364312, w836084, Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith)]
    have e1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 + x by linarith)
    have e2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - x by linarith)
    have w694113 : (1 + x)⁻¹ ≤ 1 - x / 2 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have w759826 : w829584 ≤ w763331 + 2 * β := by
    rw [w364312, w262360, Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by linarith)]
    have e1 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1 - β by linarith)
    have e2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - x by linarith)
    have w694113 : (1 - β)⁻¹ ≤ 1 + 2 * β := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have w146449 : w829584 ≤ w456038 * η := by
    have := Int.le_ceil (w829584 / η)
    rwa [div_le_iff₀ hη] at this
  have w057556 : (w456038 : ℝ) * η < w829584 + η := by
    have := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (w829584 / η)) hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have w871349 : w763331 ≤ w450000 * η := by
    have := Int.le_ceil (w763331 / η)
    rwa [div_le_iff₀ hη] at this
  have w012411 : (m : ℝ) * η ≤ β / 40 := (le_div_iff₀ hη).1 (Nat.floor_le (by positivity))
  have w354547 : β / 40 - η ≤ (m : ℝ) * η := by
    have := Nat.sub_one_lt_floor (β / 40 / η)
    have := mul_lt_mul_of_pos_right this hη
    rw [sub_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
    linarith
  have w661201 : w450000 ≤ w456038 := by
    rw [w532320, w578897]
    unfold w493548
    exact Int.ceil_mono ((div_le_div_iff_of_pos_right hη).2
      (Real.log_le_log (by linarith) (by linarith)))
  have w890221 : w456038 + m ≤ w450000 + ⌈β₀ / η⌉ := by
    have w795422 : ((w456038 + m - w450000 : ℤ) : ℝ) ≤ β₀ / η := by
      rw [le_div_iff₀ hη]
      push_cast
      rw [sub_mul, add_mul]
      linarith
    have := w795422.trans (Int.le_ceil (β₀ / η))
    have : w456038 + m - w450000 ≤ ⌈β₀ / η⌉ := by exact_mod_cast this
    omega
  have hsub : Finset.Ico w456038 (w456038 + m) ⊆ Finset.Ico w450000 (w450000 + ⌈β₀ / η⌉) := Finset.Ico_subset_Ico w661201 w890221
  have hT : ∀ k ∈ Finset.Ico w456038 (w456038 + m),
      β ^ 3 * r / 112000 ≤ (∑ t, (w137773 η β r h₀ t k : ℝ)) / w809580 β r h₀ := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have w370123 : (w456038 : ℝ) ≤ k := by exact_mod_cast hk.1
    have w393272 : (k : ℝ) + 1 ≤ w456038 + m := by
      have : k + 1 ≤ w456038 + m := hk.2
      exact_mod_cast this
    refine w954686 hN w004599 ?_ ?_
    · refine (Real.log_le_iff_le_exp (by linarith)).1 ?_
      have := mul_le_mul_of_nonneg_right w370123 hη.le
      linarith
    · refine (Real.le_log_iff_exp_le (by linarith)).1 ?_
      have := mul_le_mul_of_nonneg_right w393272 hη.le
      rw [add_mul] at this
      linarith
  have hS1 := Finset.card_nsmul_le_sum _ _ _ hT
  rw [Int.card_Ico, show w456038 + (m : ℤ) - w456038 = m by ring, Int.toNat_natCast, nsmul_eq_mul] at hS1
  have hS2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun k => (∑ t, (w137773 η β r h₀ t k : ℝ)) / w809580 β r h₀) (fun _ _ _ => by positivity)
  have hS := hS1.trans hS2
  have hB : 0 ≤ β ^ 3 * r / 112000 := by positivity
  have h4 : (β₀ / 5) ^ 4 ≤ β ^ 4 := pow_le_pow_left₀ (by positivity) hb1 4
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have w554280 := mul_le_mul_of_nonneg_right h4 hr0
  calc 1 / 10 ^ 10 * β₀ ^ 4 * r ≤ (3 * β / 200) * (β ^ 3 * r / 112000) := by nlinarith
    _ ≤ ((m : ℝ) * η) * (β ^ 3 * r / 112000) := mul_le_mul_of_nonneg_right (by linarith) hB
    _ = η * ((m : ℝ) * (β ^ 3 * r / 112000)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hS hη.le

theorem w907028 {β₀ : ℝ} (h0 : 0 < β₀) (h1 : β₀ ≤ 1 / 100) :
    β₀ / 5 ≤ w558871 β₀ ∧ 3 * w558871 β₀ ≤ β₀ ∧ w558871 β₀ ≤ 1 / 500 := by
  unfold w558871
  refine ⟨le_min (by linarith) (by linarith), ?_, min_le_right _ _⟩
  have := min_le_left (β₀ / 3) (1 / 500)
  linarith

end w920300.v468098.v426013
