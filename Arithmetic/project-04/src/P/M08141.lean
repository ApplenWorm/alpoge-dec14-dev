module

public import P.M66627

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
namespace w748890
open v746865 v747052.Sub Matrix
variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

theorem w798173 (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) : w522081 (fromRows g g') = w522081 g + w522081 g' :=
  Fintype.sum_sum_type _

theorem w126189 {g : Matrix κ ι ℤ} {n : ℕ} (h : ∀ k, ∃ s : Finset ι, s.card ≤ n ∧ ∀ i, g k i ≠ 0 → i ∈ s) :
    w522081 g ≤ Fintype.card κ * Real.log (1 + n) := by
  rw [w522081, ← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => Real.log_le_log (by positivity) ?_
  obtain ⟨s, hs, mem⟩ := h k
  have : (Finset.univ.filter fun i => g k i ≠ 0).card ≤ n :=
    (Finset.card_le_card fun i hi => mem i (Finset.mem_filter.1 hi).2).trans hs
  exact add_le_add_right (Nat.cast_le.2 this) 1

theorem w322115 {m : ℕ} {x : ℝ} (hx : 0 < x) (h : x ≤ 1 + m) : m * Real.log x ≤ w894435 m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [w894435]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hx (by linarith)) (by positivity)

theorem w081766 (m : ℕ) : m * Real.log 2 ≤ w894435 m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [w894435]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    exact w322115 two_pos     (by linarith)

theorem w722260 {g : Matrix κ ι ℤ} {q : ℕ} (h : ∀ k i, (g k i).natAbs ≤ q) :
    Real.log (v232916 g) ≤ Real.log q := by
  rcases (v232916 g).eq_zero_or_pos with h₀ | h₀
  · rw [h₀, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (Nat.cast_pos.2 h₀) (Nat.cast_le.2 (Finset.sup_le fun p _ => h p.1 p.2))

variable {A : v746865} (d : v622112 A) {S S' : A.M.Sub ι}

theorem w590737 [DecidableEq ι] (hS : A.v968609 S) {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ} (hc : c ≠ 0)
    (hs : s * g = c • 1) {q : ℕ} (hq : ∀ k i, (g k i).natAbs ≤ q) :
    d.w907786 S g ≤ w322504.w553964 S * Real.log q + w522081 g := by
  have inj : Function.Injective g.mulVec := fun x y h => by
    have := congrArg s.mulVec h
    simp only [mulVec_mulVec, hs, smul_mulVec, one_mulVec] at this
    exact smul_right_injective _ hc this
  have hs' : ((c : ℚ)⁻¹ • w837720 ℚ s) * w837720 ℚ g = 1 := by
    rw [Matrix.smul_mul, ← v146168, hs, w295454, v719688, smul_smul, inv_mul_cancel₀ (Int.cast_ne_zero.2 hc),
      one_smul]
  have := d.w373349 g S hS inj
  have := mul_le_mul_of_nonneg_left (w722260 hq) (w322504.w847496 S)
  rw [v622112.w907786, v569334, v751309 hs', inf_bot_eq, w978364]
  linarith

theorem w959115 {X : A.M.Sub (ι ⊕ κ)} (hX : A.v968609 X) :
    d.w907786 X (w179921 ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2 := by
  have := d.cut X hX
  rw [v622112.w907786, w394381, d.w530411 _ _ w870049 (w258868 _ hX), w978364]
  linarith

theorem w841445 (hS : A.v968609 S) {q : ℤ} (hq : q ≠ 0) :
    d.w907786 S (q • w788089 κ ι) = w322504.w553964 S * Real.log |(q : ℝ)| := by
  classical
  have split : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * w788089 κ ι = 1 := by
    ext i j
    simp [mul_apply, w788089, one_apply]
  rw [w713460 d hS hq, w852024 d split, w039631, d.w530411 _ _ w870049 hS, w978364, w322504.w008455, w322504.w629957]
  ring

theorem w204477 (hS : A.v968609 S) {t : Matrix κ ι ℤ} {q : ℕ} (hq : q ≠ 0) (ht : ∀ k i, (t k i).natAbs ≤ q) :
    d.w907786 S t ≤ w322504.w553964 (w373349 t S) * Real.log q + 2 * w894435 (Fintype.card ι + Fintype.card κ) := by
  classical
  have hq' : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hq
  let g : Matrix (κ ⊕ ι) ι ℤ := fromRows t ((q : ℤ) • 1)
  have proj : w179921 κ ι * g = t := by
    ext k i
    simp [g, mul_apply, w179921]
  have left : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * g = (q : ℤ) • 1 := by
    rw [fromCols_mul_fromRows, Matrix.zero_mul, Matrix.one_mul, zero_add]
  have norm : ∀ k i, (g k i).natAbs ≤ q := by
    rintro (k | k) i
    · exact ht k i
    · change ((q : ℤ) * (1 : Matrix ι ι ℤ) k i).natAbs ≤ q
      rw [one_apply]
      split_ifs <;> simp
  have w286306 : v569334 t S ≤ v663963 (w837720 ℚ g - w837720 ℚ ((q : ℤ) • w788089 κ ι)) ⊥ := fun x hx => by
    rw [v205885, v860310, w234840, sub_eq_zero, w582225, w668979, v860310.1 (v205885.1 hx.2),
      w295454, w295454, w744018, w744018, v719688, v834731, w830084]
    ext (k | i) <;> simp
  have hmul := w808305 d hS (w179921 κ ι) g
  rw [proj, w819844 d w286306, w841445 d (w943417 t hS) hq', Int.cast_natCast, Nat.abs_cast] at hmul
  have w102701 := w590737 d hS hq' left norm
  have w469651 := w959115 d (w807091 (w837720 ℚ g) hS)
  have hrows := w126189 (g := g) fun _ => ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have h₁ := w322115 (m := Fintype.card (κ ⊕ ι)) (x := 1 + Fintype.card ι) (by positivity)
    (by simp [Fintype.card_sum])
  have h₂ := w081766 (Fintype.card (κ ⊕ ι))
  rw [w322504.w361357 (w837720 ℚ t) S, add_mul] at w102701
  rw [add_comm (Fintype.card ι), ← Fintype.card_sum]
  linarith

theorem v281426 [DecidableEq ι] (hS : A.v968609 S) (hS' : A.v968609 S') :
    d.deg S + d.deg S' + A.v918804 (fromCols (1 : Matrix ι ι ℤ) 1) (w550236 S S') - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  have hX := w999643 hS hS'
  let g : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 1 0 1
  have split : fromBlocks 1 (-1) 0 1 * g = 1 := by simp [g, fromBlocks_multiply]
  have proj : w179921 ι ι * g = fromCols 1 1 := by
    ext k (i | i) <;> simp [g, mul_apply, w179921]
  have cast : w837720 ℚ g = fromBlocks 1 1 0 1 := by
    ext (k | k) (i | i) <;> simp [g, one_apply]
  have w770440 : w771921 (w373349 g (w550236 S S')) = S ⊔ S' := by
    rw [w771921, ← w373349, ← w325085, proj, w373349, w443614, v719688, w182493, v747052.Sub.v117787, v747052.Sub.v117787]
  have w947021 : flat (w373349 g (w550236 S S')) = S ⊓ S' := w998530 fun y => by
    simp only [v205885, v501117, v695908, w509559, w830084, cast, w458368, v834731, w237600, zero_add]
    constructor
    · rintro ⟨x, ⟨h, h'⟩, e⟩
      have e₁ : ((fun i => x (.inl i)) + fun i => x (.inr i)) = 0 := funext fun i => congrFun e (.inl i)
      obtain rfl : (fun i => x (.inr i)) = y := funext fun i => congrFun e (.inr i)
      exact ⟨eq_neg_of_add_eq_zero_right e₁ ▸ S.1.neg_mem h, h'⟩
    · rintro ⟨h, h'⟩
      refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem h, h'⟩, ?_⟩
      ext (i | i) <;> simp
  have norm : ∀ k i, (g k i).natAbs ≤ 1 := by
    rintro (k | k) (i | i) <;> by_cases h : k = i <;> simp [g, h]
  have hrows : w522081 g ≤ Fintype.card ι * Real.log (1 + (2 : ℕ)) + Fintype.card ι * Real.log (1 + (1 : ℕ)) := by
    refine (w798173 (fromCols 1 1) (fromCols 0 1)).trans_le (add_le_add (w126189 fun k => ?_)
      (w126189 fun k => ?_))
    · refine ⟨{.inl k, .inr k}, Finset.card_le_two, ?_⟩
      rintro (i | i) <;> simp +contextual [one_apply, eq_comm]
    · refine ⟨{.inr k}, (Finset.card_singleton _).le, ?_⟩
      rintro (i | i) <;> simp +contextual [one_apply, eq_comm]
  have w240723 := w553196 d hX (w179921 ι ι) g
  rw [proj, w536047 split, w536047 split] at w240723
  have w102701 := w590737 d hX one_ne_zero (split.trans (one_smul _ _).symm) norm
  rw [w852024 d split, d.w530411 _ _ hS hS', Nat.cast_one, Real.log_one] at w102701
  have w469651 := d.cut _ (w807091 (w837720 ℚ g) hX)
  rw [w770440, w947021, Fintype.card_sum] at w469651
  have w280941 : Real.log (1 + (2 : ℕ)) ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have w460442 := Real.log_two_lt_d9
  have card : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  rw [Nat.cast_one, one_add_one_eq_two] at hrows
  push_cast at w469651
  nlinarith

end w748890
end w357961
