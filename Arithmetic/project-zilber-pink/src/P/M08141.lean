module
public import P.M66627

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961
namespace w748890
open v746865 v747052.Sub Matrix
variable {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

theorem w798173 (g : Matrix κ ι ℤ) (g' : Matrix κ' ι ℤ) :
    w522081 (fromRows g g') = w522081 g + w522081 g' := by
  rw [w522081, Fintype.sum_sum_type]
  rfl

theorem w126189 {g : Matrix κ ι ℤ} {n : ℕ}
    (h : ∀ k, ∃ s : Finset ι, s.card ≤ n ∧ ∀ i, g k i ≠ 0 → i ∈ s) :
    w522081 g ≤ Fintype.card κ * Real.log (1 + n) := by
  unfold w522081
  refine (Finset.sum_le_card_nsmul _ _ (Real.log (1 + n)) fun k _ => ?_).trans (by simp)
  obtain ⟨s, hs, hk⟩ := h k
  gcongr
  exact (Finset.card_le_card fun i hi => hk i (by simpa using hi)).trans hs

theorem w322115 {m : ℕ} {x : ℝ} (hx : 0 < x) (h : x ≤ 1 + m) : m * Real.log x ≤ w894435 m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [w894435]
  · unfold w894435
    gcongr
    linarith [show (1 : ℝ) ≤ m by exact_mod_cast hm]

theorem w081766 (m : ℕ) : m * Real.log 2 ≤ w894435 m := by
  rcases m.eq_zero_or_pos with rfl | hm
  · simp [w894435]
  · exact w322115 two_pos (by norm_cast; omega)

theorem w722260 {g : Matrix κ ι ℤ} {q : ℕ} (h : ∀ k i, (g k i).natAbs ≤ q) :
    Real.log (v232916 g) ≤ Real.log q := by
  rcases (v232916 g).eq_zero_or_pos with h0 | h0
  · simp [h0, Real.log_natCast_nonneg]
  · exact Real.log_le_log (by exact_mod_cast h0) (mod_cast Finset.sup_le fun p _ => h p.1 p.2)

variable {A : v746865} (d : v622112 A) {S S' : A.M.Sub ι}

theorem w590737 [DecidableEq ι] (hS : A.v968609 S) {g : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} {c : ℤ}
    (hc : c ≠ 0) (hs : s * g = c • 1) {q : ℕ} (hq : ∀ k i, (g k i).natAbs ≤ q) :
    d.w907786 S g ≤ w322504.w553964 S * Real.log q + w522081 g := by
  have hinj : Function.Injective g.mulVec := fun v w hvw => by
    simpa [mulVec_mulVec, hs, hc, funext_iff] using congrArg (s *ᵥ ·) hvw
  have w441061 : v569334 g S = ⊥ := by
    have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
    rw [← w650706 s g S, hs, v933488 hc' (t := 1) (by rw [w748890.w295454, w748890.v719688]) S,
      v747052.Sub.w814341, inf_bot_eq]
    exact bot_inf_eq _
  unfold v622112.w907786
  rw [w441061, w978364]
  linarith [d.w373349 g S hS hinj, mul_le_mul_of_nonneg_left (w722260 hq) (w322504.w847496 S)]

theorem w959115 {X : A.M.Sub (ι ⊕ κ)} (hX : A.v968609 X) :
    d.w907786 X (w179921 ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2 := by
  unfold v622112.w907786
  rw [w394381, d.w530411 _ _ (v747052.v968609.bot ι) (w258868 _ hX), w978364, zero_add]
  linarith [d.cut X hX]

theorem w841445 (hS : A.v968609 S) {q : ℤ} (hq : q ≠ 0) :
    d.w907786 S (q • w788089 κ ι) = w322504.w553964 S * Real.log |(q : ℝ)| := by
  classical
  have hsplit : (w788089 κ ι)ᵀ * w788089 κ ι = 1 := by
    ext i j
    simp [w788089, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  rw [w713460 d hS hq, w852024 d hsplit, w039631, d.w530411 _ _ (v747052.v968609.bot κ) hS, w978364]
  simp [w550236, w322504.w008455, w322504.w629957]

theorem w204477 (hS : A.v968609 S) {t : Matrix κ ι ℤ} {q : ℕ} (hq : q ≠ 0)
    (ht : ∀ k i, (t k i).natAbs ≤ q) :
    d.w907786 S t ≤ w322504.w553964 (w373349 t S) * Real.log q + 2 * w894435 (Fintype.card ι + Fintype.card κ) := by
  classical
  set g : Matrix (κ ⊕ ι) ι ℤ := fromRows t (diagonal fun _ => (q : ℤ))
  have hq' : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hq
  have hs : fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) * g = (q : ℤ) • 1 := by
    ext i j
    by_cases h : i = j <;> simp [g, fromCols_mul_fromRows, h]
  have hg : ∀ k i, (g k i).natAbs ≤ q := by
    rintro (k | k) i
    · simpa [g] using ht k i
    · by_cases h : k = i <;> simp [g, h]
  have hmul := w808305 d hS (w179921 κ ι) g
  rw [show w179921 κ ι * g = t by ext k i; simp [g, w179921, Matrix.mul_apply]] at hmul
  have w441061 : d.w907786 (v569334 t S) g = w322504.w553964 (v569334 t S) * Real.log q := by
    rw [w819844 d (t' := (q : ℤ) • w788089 κ ι), w841445 d (w943417 t hS) hq']
    · simp
    · intro x hx
      have h0 := congrFun (v747052.Sub.v860310.1 (v747052.Sub.v695908.1 hx).2)
      refine v747052.Sub.v205885.2 (v747052.Sub.v860310.2 (funext ?_))
      rintro (k | i) <;> simp_all [g, w830422, w788089, Matrix.diagonal_apply]
  have hlg := congrArg (· * Real.log q) (w322504.w361357 (w837720 ℚ t) S)
  have hrows := w126189 (g := g) fun _ =>
    ⟨Finset.univ, Finset.card_univ.le, fun i _ => Finset.mem_univ i⟩
  have w291978 := w959115 d (w807091 (w837720 ℚ g) hS)
  rw [Fintype.card_sum, Nat.add_comm (Fintype.card κ)] at hrows w291978
  linarith [w590737 d hS hq' hs hg, w081766 (Fintype.card ι + Fintype.card κ),
    w322115 (m := Fintype.card ι + Fintype.card κ) (x := 1 + Fintype.card ι)
      (by positivity) (by norm_cast; omega)]

theorem v281426 [DecidableEq ι] (hS : A.v968609 S) (hS' : A.v968609 S') :
    d.deg S + d.deg S' + A.v918804 (fromCols (1 : Matrix ι ι ℤ) 1) (w550236 S S') - 4 * Fintype.card ι ≤
      d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
  set u : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 1 0 1
  have hX : A.v968609 (w550236 S S') := v747052.v968609.w530411 hS hS'
  set s : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ := fromBlocks 1 (-1) 0 1
  have w905690 : s * u = 1 := by
    simp [s, u, fromBlocks_multiply, ← fromBlocks_one]
  have hinj : Function.Injective u.mulVec := fun v w h => by
    simpa [mulVec_mulVec, w905690] using congrArg (s *ᵥ ·) h
  have hpu : w179921 ι ι * u = fromCols 1 1 := by
    ext i (j | j) <;> simp [u, w179921, Matrix.mul_apply]
  have w102701 := d.w373349 u _ hX hinj
  rw [w536047 w905690, d.w530411 _ _ hS hS'] at w102701
  have hsup := mul_le_mul_of_nonneg_left (w722260 (g := u) (q := 1) fun k i => by
    rcases k with k | k <;> rcases i with i | i <;> by_cases h : k = i <;>
      simp [u, h]) (w322504.w847496 (w550236 S S'))
  have hrows := w126189 (g := u) (n := 2) fun k =>
    ⟨{.inl (Sum.elim id id k), .inr (Sum.elim id id k)}, Finset.card_le_two, by
      rintro (i | i) h <;> rcases k with k | k <;> by_cases hki : k = i <;> simp_all [u]⟩
  have w469651 := d.cut _ (w807091 (w837720 ℚ u) hX)
  have w240723 := w553196 d hX (w179921 ι ι) u
  rw [hpu, w536047 w905690, w536047 w905690, add_zero, add_zero] at w240723
  have w770440 : w771921 (w373349 u (w550236 S S')) = S ⊔ S' := by
    unfold w771921 w373349 w550236
    rw [v747052.Sub.v708928, ← w748890.v146168, hpu, w748890.w443614, w748890.v719688, v747052.Sub.w182493,
      v747052.Sub.v117787, v747052.Sub.v117787]
  have hact : ∀ x, v089970 A.M.W (w837720 ℚ u) x = Sum.elim (fun i => x (.inl i) + x (.inr i))
      fun i => x (.inr i) := fun x => by
    funext j
    rcases j with i | i <;> simp [u, w830422, Fintype.sum_sum_type, Matrix.one_apply]
  have w947021 : flat (w373349 u (w550236 S S')) = S ⊓ S' := by
    refine v747052.Sub.w998530 fun y => ?_
    simp only [flat, w373349, w550236, v747052.Sub.v205885, v747052.Sub.v501117, v747052.Sub.v695908, v747052.Sub.w509559,
      w830084, hact]
    constructor
    · rintro ⟨x, ⟨ha, hb⟩, e⟩
      obtain rfl : (fun i => x (.inr i)) = y := funext fun i => by simpa using congrFun e (.inr i)
      have ha' : (fun i => x (.inl i)) = -fun i => x (.inr i) := funext fun i => by
        simpa [add_eq_zero_iff_eq_neg] using congrFun e (.inl i)
      rw [ha'] at ha
      exact ⟨by simpa using S.1.neg_mem ha, hb⟩
    · rintro ⟨ha, hb⟩
      refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem ha, hb⟩, ?_⟩
      funext j
      rcases j with i | i <;> simp
  norm_num [Fintype.card_sum, w770440, w947021] at hrows w469651 hsup
  have w911673 : Real.log 2 + Real.log 3 ≤ 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), Real.log_le_iff_le_exp (by norm_num),
      ← one_add_one_eq_two, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  linarith [mul_le_mul_of_nonneg_left w911673 (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]

end w748890
end w357961
