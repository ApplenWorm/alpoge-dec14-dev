import P.M56032

open w439130.w772194 w439130.V.w052580

namespace w439130.w772194.w367944

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

variable (k) in
def w557413 (ξ : Fin n → K) (J : ℕ) (w : K) : Prop :=
  w685947 k (fun i => (Fin.cons 1 ξ : Fin (n + 1) → K) i ^ J) w

variable {ξ : Fin n → K} {J J' : ℕ} {w w' : K}

theorem w768667 : w557413 k ξ J w ↔
    ∀ O : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ O) →
    ∀ i0 : Fin (n + 1), (∀ i, O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i) ≤
      O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0)) →
        O.valuation w ≤ O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0) ^ J := by
  constructor
  · intro h O hO i0 hmax
    obtain ⟨j, hj⟩ := h O hO
    rw [map_pow] at hj
    exact hj.trans (pow_le_pow_left₀ zero_le (hmax j) J)
  · intro h O hO
    obtain ⟨i0, w802658⟩ := Finite.exists_max fun i => O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i)
    exact ⟨i0, by rw [map_pow]; exact h O hO i0 w802658⟩

theorem w991282 {O : ValuationSubring K} {i0 : Fin (n + 1)}
    (hmax : ∀ i, O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i) ≤
      O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0)) :
    1 ≤ O.valuation ((Fin.cons 1 ξ : Fin (n + 1) → K) i0) := by
  simpa using hmax 0

theorem w557413.v665726 : w557413 k ξ J 0 :=
  w768667.2 fun O _ _ _ => by simp

theorem w557413.add (h : w557413 k ξ J w) (h' : w557413 k ξ J w') :
    w557413 k ξ J (w + w') := by
  refine w768667.2 fun O hO i0 hmax => ?_
  exact (O.valuation.map_add w w').trans
    (max_le (w768667.1 h O hO i0 hmax) (w768667.1 h' O hO i0 hmax))

theorem w557413.smul (c : k) (h : w557413 k ξ J w) :
    w557413 k ξ J (algebraMap k K c * w) := by
  refine w768667.2 fun O hO i0 hmax => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hO c⟩)).trans
    (w768667.1 h O hO i0 hmax)

theorem w557413.mul (h : w557413 k ξ J w) (h' : w557413 k ξ J' w') :
    w557413 k ξ (J + J') (w * w') := by
  refine w768667.2 fun O hO i0 hmax => ?_
  rw [map_mul, pow_add]
  exact mul_le_mul' (w768667.1 h O hO i0 hmax) (w768667.1 h' O hO i0 hmax)

theorem w557413.mono (w513829 : J ≤ J') (h : w557413 k ξ J w) : w557413 k ξ J' w := by
  refine w768667.2 fun O hO i0 hmax => ?_
  exact (w768667.1 h O hO i0 hmax).trans (pow_le_pow_right₀ (w991282 hmax) w513829)

theorem w557413.v078602 {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ a ∈ s, w557413 k ξ J (f a)) :
    w557413 k ξ J (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (w557413.v665726 : w557413 k ξ J 0)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem w884518.w989086 {N r E : ℕ} {x : Fin N → K} (c : Fin r → k) (s : Fin r → K)
    (h : ∀ a, w884518 k x ξ E J (s a)) :
    w884518 k x ξ E J (∑ a, algebraMap k K (c a) * s a) := by
  intro b
  rw [Finset.sum_mul]
  refine w557413.v078602 _ _ fun a _ => ?_
  rw [mul_assoc]
  exact w557413.smul (c a) (h a b : w557413 k ξ J _)

theorem w884518.v202846 {E : ℕ} (Y : v827334 k K) {s : K} (h : w884518 k Y.x ξ E J s) :
    w557413 k ξ J s := by
  simpa [w557413, Y.x_zero] using h 0

end w439130.w772194.w367944
