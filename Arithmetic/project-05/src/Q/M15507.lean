module
public import Q.M67946
public import Q.M79276
public import Q.M01956

@[expose] public section

namespace w552359
open Finset

variable {k : ℕ}
lemma w775305 (x y : v188849 k) : ∑ t, w049739 ℝ k x t * w049739 ℝ k y t = v777704 (x = y) * 2 ^ k := by
  rw [← w879925 two_ne_zero, sum_mul]
  exact sum_congr rfl fun t _ => by rw [w772122 t]; field_simp
lemma w849168 (x : v188849 k) : w049739 ℝ k 0 x = 1 := by simp [w049739]
lemma v715385 (f : v188849 k → ℝ) : ∃ c : v188849 k → ℝ, c 0 * 2 ^ k = ∑ u, f u ∧
    ∀ u, f u = ∑ ξ, c ξ * w049739 ℝ k ξ u := by
  refine ⟨fun ξ => ∑ v, f v / 2 ^ k * w049739 ℝ k ξ v, by simp [w849168, sum_mul], fun u => ?_⟩
  simp only [sum_mul]; rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, w772122 _ u]
  rw [← w967944 u f]
  refine sum_congr rfl fun v _ => ?_
  simp only [w772122 _ v, w775305]; field_simp
lemma conv (c : v188849 k → ℝ) (g : v188849 k) :
    ∑ u, (∑ ξ, c ξ * w049739 ℝ k ξ u) * (∑ ξ, c ξ * w049739 ℝ k ξ (u + g)) =
      2 ^ k * ∑ ξ, c ξ ^ 2 * w049739 ℝ k ξ g := by
  simp only [sum_mul_sum, w512891]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun ξ _ => ?_
  rw [sum_comm, sum_congr rfl (g := fun η => v777704 (ξ = η) * (2 ^ k * (c ξ * c η * w049739 ℝ k η g)))
    fun η _ => by rw [← mul_assoc, ← w775305, sum_mul]; exact sum_congr rfl fun _ _ => by ring,
    w963056, sq]

lemma w083519 (a : ℕ) (h : k ≤ a * a) : ∃ g : Fin (4 ^ a) → v188849 k, ∀ ξ ≠ 0,
    2 * ∑ p, w049739 ℝ k ξ (g p) ≤ 4 ^ a := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := Fin a × Fin a) (by simpa)
  let q : Fin (4 ^ a) ≃ v188849 a × v188849 a := (Fintype.equivFinOfCardEq (by simp [← mul_pow])).symm
  refine ⟨fun p s => (q p).1 (e s).1 * (q p).2 (e s).2, fun ξ hξ => ?_⟩
  let w : v188849 a → v188849 a := fun u j => ∑ s, if (e s).2 = j then ξ s * u (e s).1 else 0
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hξ
  rw [q.sum_comp fun p => w049739 ℝ k ξ fun s => p.1 (e s).1 * p.2 (e s).2, Fintype.sum_prod_type,
    sum_congr rfl (g := fun u => v777704 (w u = 0) * 2 ^ a) fun u _ => by
      rw [← w775305]
      refine sum_congr rfl fun v _ => ?_
      simp only [w849168, mul_one]
      simp only [w049739, w, sum_mul]; rw [sum_comm]; simp [mul_assoc], ← sum_mul, ← mul_assoc,
    show (4:ℝ) = 2 * 2 by norm_num, mul_pow, two_mul]
  gcongr
  nth_rewrite 2 [← Equiv.sum_comp (Equiv.addRight (Pi.single (e s).1 1))]
  rw [← sum_add_distrib]
  refine (sum_le_card_nsmul _ _ 1 fun u _ => ?_).trans (by simp)
  by_cases h0 : w u = 0
  · rw [w689352 (p := w (Equiv.addRight _ u) = 0) fun h1 => hs ?_]; · simp [h0]
    have : w (u + Pi.single (e s).1 1) (e s).2 = w u (e s).2 + ξ s := by
      rw [← sum_ite_eq_of_mem' univ s ξ (mem_univ s), ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      have := e.injective.eq_iff (a := t) (b := s)
      simp only [Pi.add_apply, Pi.single_apply, Prod.ext_iff] at this ⊢
      grind
    rw [show w (u + Pi.single (e s).1 1) = 0 from h1] at this
    simpa [h0] using this.symm
  · rw [w689352 h0, w077934]; split_ifs <;> simp

end w552359
