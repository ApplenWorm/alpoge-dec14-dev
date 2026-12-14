module
public import P.M99512
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w830403
open w903466 v767560 w904492

section Cone
variable {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] {x y z : X} {n : ℝ}
theorem w067919 (hx : w225675 x ^ 2 = n) (hxy : w530770 x y = 0) : n ≤ w530770 x (x ⊞₂ y) := by
  have h := w828581 x x y; rw [w206583, hx, hxy] at h; linarith
theorem w495406 (hx : w225675 x ^ 2 = n) (hy : w225675 y ^ 2 = n) (hxy : w530770 x y = 0) :
    w225675 (x ⊞₂ y) ^ 2 = 2 * n := by rw [w909958, hx, hy, hxy]; ring
theorem w250868 (hx : w225675 x ^ 2 = n) (hy : w225675 y ^ 2 = n) (hz : w225675 z ^ 2 = n) (hxy : w530770 x y = 0)
    (hxz : w530770 x z = 0) : w225675 (x ⊞₂ y) = w225675 (x ⊞₂ z) :=
  (pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).1 <|
    (w495406 hx hy hxy).trans (w495406 hx hz hxz).symm
theorem w576687 (hx : w225675 x ^ 2 = n) (hy : w225675 y ^ 2 = n) (hz : w225675 z ^ 2 = n)
    (hxy : w530770 x y = 0) (hxz : w530770 x z = 0) : w530770 (x ⊞₂ y) z ≤ n := by
  have h := w000746 z (x ⊞₂ y) x
  rw [dist_comm, w809199, w044525 z x, hxz, sub_zero] at h
  rw [w044525]
  nlinarith [sq_nonneg (w225675 z - w225675 y)]
theorem w634562 (hx : w225675 x ^ 2 = n) (hy : w225675 y ^ 2 = n) (hz : w225675 z ^ 2 = n)
    (hxy : w530770 x y = 0) (hxz : w530770 x z = 0) (h : n ≤ w530770 (x ⊞₂ y) z) : x ⊞₂ y = x ⊞₂ z :=
  w966426 (w250868 hx hy hz hxy hxz).le <| by
    linarith [w495406 hx hz hxz, w044525 x (x ⊞₂ y), w067919 hx hxy]
end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : w322504.{0} K}
theorem w612760 : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])
theorem w973904 (z : OnePoint (ZMod p) → M.F) : ∃ h : w250134 p M, h.w106031 ∧ w225675 h = w980156 z ∧
    w980156 z ^ 2 = ∑ s, w628217.v748064 (v343061 p s) (z s) h - h.v201174 := by
  have H := w518792 p (Finset.univ.map (v343061 (K := K) p)) fun v => z (Function.invFun (v343061 p) v)
  refine ⟨_, H.fin, (w943002 z).symm, ?_⟩
  rw [w943002, ← H.eq, w628217.w943908, Finset.sum_map]
  simp only [w737623]
theorem w928691 [DecidableEq (OnePoint (ZMod p))] (z : OnePoint (ZMod p) → M.F)
    {a b : OnePoint (ZMod p)} (hab : a ≠ b) {c : ℝ≥0} (hc : (c : ℝ) = p - 1) :
    ∑ s ∈ (Finset.univ.erase a).erase b, (w980156 z ^ 2 - w980156 z * w225675 ((z a ⊞₂ z b) ⊞₂ c • z s)) ≤ 0 := by
  obtain ⟨h, hfin, hn, hS⟩ := w973904 (K := K) z
  set V := z a ⊞₂ z b
  have w220495 : ∀ s, w530770 (w628217.w220534 _ V) h + c * w628217.v748064 (v343061 p s) (z s) h ≤
      w980156 z * w225675 (V ⊞₂ c • z s) := fun s => by
    have h2 := w628217.w935685 h (v343061 p s) 0 V
    rw [w628217.w831344, zero_add, w305512] at h2
    have h4 := w828581 (h.v892529 (v343061 p s)) V (c • z s)
    rw [w044525 _ V, w044525 _ (c • z s), w126598] at h4
    have h5 := w248048 (V ⊞₂ c • z s) (h.v892529 (v343061 p s))
    rw [w628217.w528274, hn, w044525 (V ⊞₂ c • z s)] at h5
    have h3 : w628217.v748064 (v343061 p s) V h ≤ w530770 V (h.v892529 (v343061 p s)) := w628217.w863831 h (v343061 p s) V
    linarith [le_abs_self (w530770 (h.v892529 (v343061 p s)) (V ⊞₂ c • z s)),
      mul_le_mul_of_nonneg_left (w628217.w863831 h (v343061 p s) (z s)) c.coe_nonneg]
  have htwo := w145365 p ((v343061 (K := K) p).injective.ne hab) (z a) (z b) hfin
  have w105713 : b ∈ Finset.univ.erase a := by simp [hab.symm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ w105713] at hS
  have hcard : (((Finset.univ.erase a).erase b).card : ℝ) = c := by
    rw [Finset.card_erase_of_mem w105713, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, w612760, hc, Nat.add_sub_cancel, Nat.cast_pred (Fact.out : p.Prime).pos]
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ.erase a).erase b) => w220495 s
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
  rw [w044525] at htwo
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : w980156 z ^ 2 ≤ w530770 (w628217.w220534 _ V) h +
    ∑ s ∈ (Finset.univ.erase a).erase b, w628217.v748064 (v343061 p s) (z s) h) c.coe_nonneg]
theorem w687075 (z : OnePoint (ZMod p) → M.F) {n : ℝ} (hn : ∀ s, w225675 (z s) ^ 2 = n)
    (h0 : ∀ s s', s ≠ s' → w530770 (z s) (z s') = 0) (hS : (p ^ 2 + 1) * n ≤ w980156 z ^ 2)
    {a b s : OnePoint (ZMod p)} (hab : a ≠ b) (w994966 : a ≠ s) (hbs : b ≠ s) :
    z a ⊞₂ z b = z a ⊞₂ z s := by
  classical
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hc : (((p : ℝ) - 1).toNNReal : ℝ) = p - 1 := Real.coe_toNNReal _ (by linarith)
  set c : ℝ≥0 := ((p : ℝ) - 1).toNNReal
  have hsum := w928691 (K := K) z hab hc
  have hS0 : 0 ≤ w980156 z := w603083 _
  have hV := w495406 (hn a) (hn b) (h0 a b hab)
  set V := z a ⊞₂ z b
  have hsq : ∀ t, w225675 (V ⊞₂ c • z t) ^ 2 = (2 + (p - 1) ^ 2) * n + 2 * (p - 1) * w530770 V (z t) :=
    fun t => by
    rw [w909958, hV, w889675, mul_pow, hn t, w659468, hc]
    ring
  have hle : ∀ t, t ≠ a → w225675 (V ⊞₂ c • z t) ≤ w980156 z := fun t w630299 => by
    by_contra hlt
    nlinarith [not_le.mp hlt, hsq t, w603083 (V ⊞₂ c • z t), mul_le_mul_of_nonneg_left
      (w576687 (hn a) (hn b) (hn t) (h0 a b hab) (h0 a t w630299.symm))
      (by linarith : (0 : ℝ) ≤ 2 * (p - 1))]
  have w201631 : ∀ t ∈ (Finset.univ.erase a).erase b,
      0 ≤ w980156 z ^ 2 - w980156 z * w225675 (V ⊞₂ c • z t) := fun t ht => by
    nlinarith [mul_le_mul_of_nonneg_left
      (hle t (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht))) hS0]
  have w579418 := (Finset.sum_eq_zero_iff_of_nonneg w201631).1
    (le_antisymm hsum (Finset.sum_nonneg w201631)) s (by simp [w994966.symm, hbs.symm])
  rcases hS0.eq_or_lt with w334506 | w871604
  · have hz : ∀ t, z t = 0 := fun t => w196176.1 <| by
      rw [← w334506] at hS
      nlinarith [hn t, w603083 (z t), sq_nonneg (p : ℝ)]
    simp only [V, hz]
  · have heq := mul_left_cancel₀ w871604.ne'
      (show w980156 z * w225675 (V ⊞₂ c • z s) = w980156 z * w980156 z by linarith [sq (w980156 z)])
    have hb := hsq s
    rw [heq] at hb
    refine w634562 (hn a) (hn b) (hn s) (h0 a b hab) (h0 a s w994966) (not_lt.1 fun hlt => ?_)
    nlinarith [mul_lt_mul_of_pos_left hlt (by linarith : (0 : ℝ) < 2 * (p - 1))]

end w357961.w080701.w830403
