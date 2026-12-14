import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w439130.E.w816080 (w544844 v987712)
open w439130.E (v936915 w932892 w060389)
open w357961 w357961.w075803
open w439130.G (w036615 w536022)

section w178761
variable {A : v166225} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w435107 {κ : ℝ} (hκ : 0 ≤ κ) (x y : σ × Fin n) :
    |v376252 σ n κ x y| ≤ if x.1 = y.1 then (n : ℝ) * κ else 0 := by
  have hm : min (x.2 : ℕ) (y.2 : ℕ) + 1 ≤ n := by have := x.2.isLt; omega
  have hm' : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hm
  unfold v376252
  split_ifs
  · rw [abs_of_nonneg (mul_nonneg (by positivity) hκ)]
    exact mul_le_mul_of_nonneg_right (by simpa using hm') hκ
  · simp

theorem w688004 (f : σ × Fin n → σ × Fin n → ℝ) :
    ∑ x, ∑ y, (if x.1 = y.1 then f x y else 0) = ∑ α, ∑ j, ∑ k, f (α, j) (α, k) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp

theorem w262840 (S : v501792 A n) (v : σ × Fin n → ℝ) :
    w915440 S v v ≤ n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
  have hκ := S.w963999
  calc w915440 S v v = ∑ x, ∑ y, v x * v376252 σ n S.κ x y * v y := rfl
    _ ≤ ∑ x, ∑ y, (if x.1 = y.1 then |v x| * (n * S.κ) * |v y| else 0) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        calc v x * v376252 σ n S.κ x y * v y ≤ |v x * v376252 σ n S.κ x y * v y| := le_abs_self _
          _ = |v x| * |v376252 σ n S.κ x y| * |v y| := by rw [abs_mul, abs_mul]
          _ ≤ |v x| * (if x.1 = y.1 then (n : ℝ) * S.κ else 0) * |v y| :=
              mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (w435107 hκ x y) (abs_nonneg _))
                (abs_nonneg _)
          _ = _ := by split_ifs <;> simp
    _ = ∑ α, ∑ j, ∑ k, |v (α, j)| * (n * S.κ) * |v (α, k)| := w688004 _
    _ = n * S.κ * ∑ α, (∑ j, |v (α, j)|) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring

theorem w403157 (S : v501792 A n) (a b : σ × Fin n → ℝ≥0) (B : σ → ℝ) {c : ℝ}
    (hB : ∀ α, ∑ j, |(a (α, j) : ℝ) - b (α, j)| ≤ B α) (hc : 0 ≤ c)
    (h : n * S.κ * ∑ α, B α ^ 2 ≤ c ^ 2) : w113447 S a b ≤ c := by
  have hnk : 0 ≤ (n : ℝ) * S.κ := mul_nonneg (Nat.cast_nonneg n) S.w963999
  have hsq : ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 ≤ ∑ α, B α ^ 2 :=
    Finset.sum_le_sum fun α _ =>
      pow_le_pow_left₀ (Finset.sum_nonneg fun j _ => abs_nonneg _) (hB α) 2
  unfold w113447
  calc √(w915440 S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x) ≤ √(c ^ 2) :=
        Real.sqrt_le_sqrt ((w262840 S _).trans ((mul_le_mul_of_nonneg_left hsq hnk).trans h))
    _ = c := Real.sqrt_sq hc

end w178761

section Weights
variable {n : ℕ}

theorem w322695 {c : ℝ} (hc : 0 ≤ c) (o : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = o then c else 0) ≤ c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h1 : (Finset.univ.filter fun j : Fin n => (j : ℕ) = o).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact Fin.ext (ha.trans hb.symm)
  calc ((Finset.univ.filter fun j : Fin n => (j : ℕ) = o).card : ℝ) * c ≤ 1 * c :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hc
    _ = c := one_mul c

theorem w286640 {c : ℝ} (hc : 0 ≤ c) (o : ℕ) (f : Fin n → ℝ)
    (hf : ∀ j, f j ≤ (if (j : ℕ) = o then c else 0) + 1) : ∑ j, f j ≤ c + n := by
  calc ∑ j, f j ≤ ∑ j : Fin n, ((if (j : ℕ) = o then c else 0) + 1) :=
        Finset.sum_le_sum fun j _ => hf j
    _ = (∑ j : Fin n, if (j : ℕ) = o then c else 0) + n := by rw [Finset.sum_add_distrib]; simp
    _ ≤ c + n := by gcongr; exact w322695 hc o

theorem w948033 (o i : ℕ) (j : Fin n) : (w544844 o i j : ℝ) ≤
    (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold w544844
  split_ifs <;> simp

theorem w804272 (o i : ℕ) : ∑ j : Fin n, (w544844 o i j : ℝ) ≤ i + n :=
  w286640 (Nat.cast_nonneg i) o _ (w948033 o i)

end Weights

section Laws
variable {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  (K : v479324 A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)

theorem w017125 (M : ℝ) :
    ∑ x : w536022 dep, (if x.2 then M else 0) ^ 2 = Fintype.card (w036615 dep) * M ^ 2 := by
  simp [Fintype.sum_prod_type, Fintype.sum_bool]

theorem w634782 (hN : K.w306008) (hS : v088177 K dep τ) :
    w113447 K.S (v604374 K dep τ) (w656684 K dep τ) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam := by
  have hQ := hN.w955518
  have hc : (Fintype.card (w036615 dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  refine w403157 K.S _ _ (Sum.elim (fun _ => 0) fun x : w536022 dep =>
      if x.2 then 0 else (n : ℝ)) ?_
    (by have := hN.w885716; positivity) ?_
  · rintro (x | ⟨β, _ | _⟩)
    · simp [v604374, w656684]
    · calc ∑ j, |(v604374 K dep τ (.inr (β, false), j) : ℝ) - w656684 K dep τ (.inr (β, false), j)|
            ≤ ∑ j : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ => by simpa [v604374, w656684] using w948033 (n := n) (G.w036615.v879376 β) 0 j
        _ = _ := by simp
    · simp [v604374, w656684]
  · have hs : ∑ α : w529675 K dep, (Sum.elim (fun _ : w001217 K dep => (0 : ℝ))
        (fun x : w536022 dep => if x.2 then 0 else (n : ℝ)) α) ^ 2 =
        Fintype.card (w036615 dep) * (n : ℝ) ^ 2 := by
      simp [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [hs]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.lam ^ 2 := by positivity
    calc n * K.S.κ * (Fintype.card (w036615 dep) * (n : ℝ) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * (K.Q : ℝ) ^ 2) :=
          mul_le_mul hN.w086607
            (mul_le_mul hc (pow_le_pow_left₀ (Nat.cast_nonneg n) hN.w719420 2) (by positivity) hQ.le)
            (by positivity) (by positivity)
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam) ^ 2 := by nlinarith [h4]

theorem w195322 (hN : K.w306008) : (K.Q : ℝ) ^ 13 + K.Q + 1 ≤ 11 / 10 * (K.Q : ℝ) ^ 13 := by
  have h := hN.w189020 (i := 1) (j := 13) (by norm_num)
  rw [pow_one] at h
  linarith [hN.w521076]

theorem w071850 (hN : K.w306008) (hS : v088177 K dep τ) :
    K.L * w113447 K.S (v604374 K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2 := by
  have hQ := hN.w955518
  have hc : (Fintype.card (w036615 dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  have hM := w195322 K hN
  have w094685 : (K.Q : ℝ) ^ 13 + 1 ≤ 2 * (K.Q : ℝ) ^ 13 := by linarith [hN.v523752 13]
  have hgd : w113447 K.S (v604374 K dep τ) 0 ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine w403157 K.S _ _
      (Sum.elim (fun _ => (K.Q : ℝ) ^ 13 + K.Q + 1) fun _ => 0) ?_
          (by have := hN.w885716; positivity) ?_
    · rintro (⟨β, i⟩ | x)
      · have hi : ((i : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
          have := Nat.lt_succ_iff.mp i.isLt
          exact_mod_cast this
        calc ∑ j, |(v604374 K dep τ (.inl (β, i), j) : ℝ) - (0 : w529675 K dep × Fin n → ℝ≥0)
              (.inl (β, i), j)|
              ≤ ∑ j : Fin n, (w544844 (G.w036615.v879376 β) ((i : ℕ) + 1) j : ℝ) :=
                  Finset.sum_le_sum fun j _ => by
                rw [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
                simp only [v604374, w959806]
                split_ifs
                · exact le_rfl
                · simp
          _ ≤ (((i : ℕ) + 1 : ℕ) : ℝ) + n := w804272 _ _
          _ ≤ _ := by simp only [Sum.elim_inl]; push_cast; linarith [hN.w719420]
      · simp [v604374]
    · have hs : ∑ α : w529675 K dep, (Sum.elim (fun _ : w001217 K dep => (K.Q : ℝ) ^ 13 + K.Q + 1)
          (fun _ : w536022 dep => (0 : ℝ)) α) ^ 2 =
          Fintype.card (w036615 dep) * ((K.Q : ℝ) ^ 13 + 1) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 := by
        simp [Fintype.sum_sum_type, Fintype.card_prod] <;> ring
      rw [hs]
      have h0 : 0 ≤ (K.Q : ℝ) ^ 13 + K.Q + 1 := by positivity
      have w405886 : 0 ≤ (K.Q : ℝ) ^ 41 * K.lam ^ 2 := by positivity
      calc n * K.S.κ * (Fintype.card (w036615 dep) * ((K.Q : ℝ) ^ 13 + 1) *
            ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
          ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * (2 * (K.Q : ℝ) ^ 13) *
              ((11 / 10) ^ 2 * ((K.Q : ℝ) ^ 13) ^ 2)) := by
            refine mul_le_mul hN.w086607
                (mul_le_mul (mul_le_mul hc w094685 (by positivity) hQ.le) ?_
              (by positivity) (by positivity)) (by positivity) (by positivity)
            calc ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 ≤ (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2 :=
                  pow_le_pow_left₀ h0 hM 2
              _ = _ := by ring
        _ ≤ ((K.Q : ℝ) ^ 21 * K.lam / 2) ^ 2 := by
            nlinarith [mul_nonneg (sub_nonneg.2 hN.w311877) w405886]
  calc K.L * w113447 K.S (v604374 K dep τ) 0 ≤ K.L * ((K.Q : ℝ) ^ 21 * K.lam / 2) :=
        mul_le_mul_of_nonneg_left hgd hN.w848826.le
    _ = (K.Q : ℝ) ^ 13 * K.L * ((K.Q : ℝ) ^ 8 * K.lam / 2) := by ring
    _ = _ := by rw [hN.w085039]; ring

theorem w676700 (hN : K.w306008) (hS : v088177 K dep τ) (w072722 : w240415 K dep τ) (ω : ι → ℝ≥0) :
    w113447 K.S (w456816 K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 * K.lam := by
  have hQ := hN.w955518
  have hc : (Fintype.card (w036615 dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  have hM := w195322 K hN
  refine w403157 K.S _ _ (fun x : w536022 dep => if x.2 then (K.Q : ℝ) ^ 13 + K.Q + 1 else 0) ?_
    (by have := hN.w885716; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [w456816]
    · have hr : ((v153280 K τ (G.w036615.v153197 β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by
        exact_mod_cast (w072722.w825512 (G.w036615.v153197 β)).2.1
      calc ∑ j, |(w456816 K dep τ ω ((β, true), j) : ℝ) - (0 : w536022 dep × Fin n → ℝ≥0) ((β, true), j)|
            ≤ ∑ j : Fin n, (w544844 (G.w036615.v879376 β) (v153280 K τ (G.w036615.v153197 β)) j : ℝ) :=
                Finset.sum_le_sum fun j _ => by
              rw [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
              simp only [w456816]
              split_ifs
              · exact le_rfl
              · simp
        _ ≤ ((v153280 K τ (G.w036615.v153197 β) : ℕ) : ℝ) + n := w804272 _ _
        _ ≤ _ := by simp only [if_true]; linarith [hN.w719420]
  · rw [w017125]
    have h0 : 0 ≤ (K.Q : ℝ) ^ 13 + K.Q + 1 := by positivity
    have w809874 : 0 ≤ (K.Q : ℝ) ^ 28 * K.lam ^ 2 := by positivity
    calc n * K.S.κ * (Fintype.card (w036615 dep) * ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * ((11 / 10) ^ 2 * ((K.Q : ℝ) ^ 13) ^ 2)) := by
          refine mul_le_mul hN.w086607 (mul_le_mul hc ?_ (by positivity) hQ.le) (by positivity)
            (by positivity)
          calc ((K.Q : ℝ) ^ 13 + K.Q + 1) ^ 2 ≤ (11 / 10 * (K.Q : ℝ) ^ 13) ^ 2 :=
                pow_le_pow_left₀ h0 hM 2
            _ = _ := by ring
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 14 * K.lam) ^ 2 := by nlinarith [w809874]

theorem w954750 (hN : K.w306008) (hS : v088177 K dep τ) (w072722 : w240415 K dep τ) (ω : ι → ℝ≥0)
    (hω : ∀ l, ω l = τ l ∨ ω l = 0) :
    w113447 K.S (w456816 K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0 fun β => ω (G.w036615.v153197 β)) ≤
      7 / 10 * (K.Q : ℝ) ^ 2 * K.lam := by
  have hQ := hN.w955518
  have hc : (Fintype.card (w036615 dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  refine w403157 K.S _ _ (fun x : w536022 dep => if x.2 then 2 + (n : ℝ) else 0) ?_
    (by have := hN.w885716; positivity) ?_
  · rintro ⟨β, _ | _⟩
    · simp [w456816, G.wt]
    · refine w286640 (by norm_num) (G.w036615.v879376 β) _ fun j => ?_
      simp only [w456816, G.wt, Pi.smul_apply, smul_eq_mul, if_true]
      by_cases hτ : ω (G.w036615.v153197 β) = τ (G.w036615.v153197 β)
      · obtain ⟨-, -, h1, h2⟩ := w072722.w825512 (G.w036615.v153197 β)
        by_cases hj : (j : ℕ) = G.w036615.v879376 β
        · simp only [hτ, hj, w544844, if_true]
          push_cast
          rw [abs_le]
          constructor <;> linarith
        · simp only [hτ, hj, w544844, if_true, if_false, mul_zero]
          split_ifs <;> simp
      · have h0 : ω (G.w036615.v153197 β) = 0 := (hω _).resolve_left hτ
        rw [if_neg hτ, h0]
        split_ifs <;> norm_num
  · rw [w017125]
    have h4 : 0 ≤ (K.Q : ℝ) ^ 4 * K.lam ^ 2 := by positivity
    have hn2 : 2 + (n : ℝ) ≤ 11 / 10 * K.Q := by linarith [hN.w719420, hN.w311877]
    calc n * K.S.κ * (Fintype.card (w036615 dep) * (2 + (n : ℝ)) ^ 2)
        ≤ (2 / 5 * K.Q * K.lam ^ 2) * (K.Q * ((11 / 10) ^ 2 * (K.Q : ℝ) ^ 2)) := by
          refine mul_le_mul hN.w086607 (mul_le_mul hc ?_ (by positivity) hQ.le) (by positivity)
            (by positivity)
          calc (2 + (n : ℝ)) ^ 2 ≤ (11 / 10 * (K.Q : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hn2 2
            _ = _ := by ring
      _ ≤ (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam) ^ 2 := by nlinarith [h4]

theorem w899580 {s t : w036615 dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) (β : w036615 dep) (b : Bool)
    (j : Fin n) : (G.wt dep s t ((β, b), j) : ℝ) ≤ if (j : ℕ) = G.w036615.v879376 β then 1 else 0 := by
  unfold G.wt
  dsimp only
  split_ifs <;> simp [(hst β).1, (hst β).2]

theorem w255425 (hN : K.w306008) (hS : v088177 K dep τ) (N : ℕ) (s t : w036615 dep → ℝ≥0)
    (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    w113447 K.S ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lam) ∧
      ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := by
  have hQ := hN.w955518
  have hc : (Fintype.card (w036615 dep) : ℝ) ≤ K.Q := by exact_mod_cast hS.card
  have hcard : ∑ _x : w536022 dep, (1 : ℝ) = 2 * Fintype.card (w036615 dep) := by
    simp [Fintype.card_prod] <;> ring
  constructor
  · refine w403157 K.S _ _ (fun _ : w536022 dep => (N : ℝ)) ?_
        (by have := hN.w885716; positivity) ?_
    · rintro ⟨β, b⟩
      calc ∑ j, |(((N : ℝ≥0) • G.wt dep s t) ((β, b), j) : ℝ) - (0 : w536022 dep × Fin n → ℝ≥0)
            ((β, b), j)|
            ≤ ∑ j : Fin n, if (j : ℕ) = G.w036615.v879376 β then (N : ℝ) else 0 :=
                Finset.sum_le_sum fun j _ => by
              rw [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq, Pi.smul_apply,
                  smul_eq_mul,
                NNReal.coe_mul, NNReal.coe_natCast]
              calc (N : ℝ) * (G.wt dep s t ((β, b), j) : ℝ) ≤
                    N * (if (j : ℕ) = G.w036615.v879376 β then 1 else 0) :=
                    mul_le_mul_of_nonneg_left (w899580 dep hst β b j) (Nat.cast_nonneg N)
                _ = _ := by split_ifs <;> simp
        _ ≤ N := w322695 (Nat.cast_nonneg N) _
    · have hs : ∑ _x : w536022 dep, (N : ℝ) ^ 2 = 2 * Fintype.card (w036615 dep) * (N : ℝ) ^ 2 := by
        rw [← hcard, Finset.sum_mul, one_mul]
      rw [hs]
      have h2 : 0 ≤ (N : ℝ) ^ 2 * (K.Q : ℝ) ^ 2 * K.lam ^ 2 := by positivity
      calc n * K.S.κ * (2 * Fintype.card (w036615 dep) * (N : ℝ) ^ 2)
          ≤ (2 / 5 * K.Q * K.lam ^ 2) * (2 * K.Q * (N : ℝ) ^ 2) :=
            mul_le_mul hN.w086607 (by gcongr) (by positivity) (by positivity)
        _ ≤ ((N : ℝ) * (9 / 10 * K.Q * K.lam)) ^ 2 := by nlinarith [h2]
  · calc ∑ x, (G.wt (n := n) dep s t x : ℝ) = ∑ α : w536022 dep, ∑ j : Fin n,
          (G.wt dep s t (α, j) : ℝ) :=
          Fintype.sum_prod_type _
      _ ≤ ∑ _α : w536022 dep, (1 : ℝ) := Finset.sum_le_sum fun α _ =>
          (Finset.sum_le_sum fun j _ => w899580 dep hst α.1 α.2 j).trans
              (w322695 zero_le_one _)
      _ = 2 * Fintype.card (w036615 dep) := hcard
      _ ≤ 2 * K.Q := by linarith

end Laws

theorem w872704 : w713963 := by
  intro _ w267844 A n ι _ _ K dep τ hN hS
  have w072722 := w267844 K dep τ hN hS
  exact ⟨w634782 K dep τ hN hS, w071850 K dep τ hN hS, w676700 K dep τ hN hS w072722,
    w954750 K dep τ hN hS w072722, fun N s t hst => w255425 K dep τ hN hS N s t hst⟩

end w439130.w906888.w682013.v992012
