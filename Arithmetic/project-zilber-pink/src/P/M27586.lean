module

public import P.M44698

@[expose] public section

open Filter Topology Set
namespace w357961.v767560.w372068

theorem w092012 {S : Set ℝ} (hc : IsClosed S) (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    (hm : ∀ s ∈ S, ∀ t ∈ S, (s + t) / 2 ∈ S) : Icc (0:ℝ) 1 ⊆ S := by
  have hd : ∀ n k : ℕ, k ≤ 2 ^ n → (k : ℝ) / 2 ^ n ∈ S := by
    intro n
    induction n with
    | zero =>
      intro k hk
      rw [pow_zero] at hk
      interval_cases k <;> simpa
    | succ n ih =>
      intro k hk
      rw [pow_succ] at hk
      convert hm _ (ih (k / 2) (by omega)) _ (ih (k - k / 2) (by omega)) using 1
      rw [← add_div, ← Nat.cast_add, Nat.add_sub_cancel' (Nat.div_le_self k 2)]
      ring
  intro x hx
  exact hc.mem_of_tendsto ((tendsto_nat_floor_mul_div_atTop hx.1).comp
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)) (Eventually.of_forall fun n => hd n _
      (Nat.floor_le_of_le (by simpa using mul_le_of_le_one_left (pow_nonneg zero_le_two n) hx.2)))

variable {X : Type*} [MetricSpace X]

def w037192 (x y : X) (t : ℝ) (p : X) : Prop :=
  ∀ z, dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

variable {x y p q : X} {s t : ℝ}

theorem w037192.v528829 (h : w037192 x y t p) (ht : t ∈ Icc (0:ℝ) 1) : dist x p ≤ t * dist x y := by
  have h1 := h x
  rw [dist_self] at h1
  nlinarith [dist_nonneg (x := x) (y := p), mul_nonneg ht.1 (dist_nonneg (x := x) (y := y))]

theorem w037192.v400569 (h : w037192 x y t p) (ht : t ∈ Icc (0:ℝ) 1) :
    dist p y ≤ (1 - t) * dist x y := by
  have h1 := h y
  rw [dist_self, dist_comm y x, dist_comm y p] at h1
  nlinarith [dist_nonneg (x := p) (y := y),
    mul_nonneg (sub_nonneg.2 ht.2) (dist_nonneg (x := x) (y := y))]

theorem w037192.left (h : w037192 x y t p) (ht : t ∈ Icc (0:ℝ) 1) : dist x p = t * dist x y := by
  linarith [h.v528829 ht, h.v400569 ht, dist_triangle x p y]

theorem w037192.right (h : w037192 x y t p) (ht : t ∈ Icc (0:ℝ) 1) :
    dist p y = (1 - t) * dist x y := by
  linarith [h.v528829 ht, h.v400569 ht, dist_triangle x p y]

theorem w037192.v930172 (hp : w037192 x y s p) (hq : w037192 x y t q) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    dist p q = |s - t| * dist x y := by
  have hD := dist_nonneg (x := x) (y := y)
  have h1 := hp q
  rw [dist_comm q x, hq.left ht, hq.right ht, dist_comm q p] at h1
  have hl := abs_dist_sub_le p q x
  rw [dist_comm p x, dist_comm q x, hp.left hs, hq.left ht, ← sub_mul, abs_mul,
    abs_of_nonneg hD] at hl
  nlinarith [mul_nonneg (abs_nonneg (s - t)) hD, sq_abs (s - t)]

theorem w037192.mid (hp : w037192 x y s p) (hq : w037192 x y t q) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) {m : X}
    (hm : ∀ z, dist z m ^ 2 ≤ (dist z p ^ 2 + dist z q ^ 2) / 2 - dist p q ^ 2 / 4) :
    w037192 x y ((s + t) / 2) m := by
  intro z
  have h2 : dist p q ^ 2 = (s - t) ^ 2 * dist x y ^ 2 := by
    rw [hp.v930172 hq hs ht, mul_pow, sq_abs]
  linarith [hm z, hp z, hq z]

theorem w357084 [CompleteSpace X] (x y : X) :
    IsClosed {t | t ∈ Icc (0:ℝ) 1 ∧ ∃ p, w037192 x y t p} := by
  refine IsSeqClosed.isClosed fun u t hu hlim => ?_
  choose hI p hp using hu
  obtain ⟨b, w055743, hb, hbt⟩ := cauchySeq_iff_le_tendsto_0.1 hlim.cauchySeq
  have hc : CauchySeq p := cauchySeq_iff_le_tendsto_0.2 ⟨_, fun N => mul_nonneg (w055743 N) dist_nonneg,
    fun n m N hn hm => by
      rw [(hp n).v930172 (hp m) (hI n) (hI m), ← Real.dist_eq]
      exact mul_le_mul_of_nonneg_right (hb n m N hn hm) dist_nonneg,
    by simpa using hbt.mul_const (dist x y)⟩
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall hI), q, fun z => ?_⟩
  have hR := ((by fun_prop : Continuous fun r : ℝ =>
    (1 - r) * dist z x ^ 2 + r * dist z y ^ 2 - r * (1 - r) * dist x y ^ 2).tendsto t).comp hlim
  exact le_of_tendsto_of_tendsto' ((tendsto_const_nhds.dist hq).pow 2) hR fun n => hp n z

theorem w685202 [v767560 X] (x y : X) (t : ℝ) : ∃ p : X, t ∈ Icc (0:ℝ) 1 → ∀ z,
    dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2 := by
  by_cases ht : t ∈ Icc (0:ℝ) 1
  · obtain ⟨-, p, hp⟩ := w092012 (w357084 x y) ⟨by norm_num, x, fun z => by simp⟩
      ⟨by norm_num, y, fun z => by simp⟩ (by
        rintro s ⟨hs, p, hp⟩ r ⟨hr, q, hq⟩
        obtain ⟨m, hm⟩ := v767560.w323410 p q
        exact ⟨⟨by linarith [hs.1, hr.1], by linarith [hs.2, hr.2]⟩, m, hp.mid hq hs hr hm⟩) ht
    exact ⟨p, fun _ => hp⟩
  · exact ⟨x, (absurd · ht)⟩

end w357961.v767560.w372068
