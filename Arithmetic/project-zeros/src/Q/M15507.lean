module
public import Q.M67946
public import Q.M79276
public import Q.M01956

@[expose] public section

namespace w552359
open Finset

variable {k : ℕ}
lemma w775305 (x y : v188849 k) : ∑ t, w049739 ℝ k x t * w049739 ℝ k y t = v777704 (x = y) * 2 ^ k := by
  rw [← w879925 two_ne_zero x y, sum_mul]
  exact sum_congr rfl fun t _ => by rw [w772122 t y]; field_simp
lemma w849168 (x : v188849 k) : w049739 ℝ k 0 x = 1 := by
  simp [w049739]
lemma v715385 (f : v188849 k → ℝ) : ∃ c : v188849 k → ℝ, c 0 * 2 ^ k = ∑ u, f u ∧
    ∀ u, f u = ∑ ξ, c ξ * w049739 ℝ k ξ u := by
  refine ⟨fun ξ => ∑ v, f v * ((2 ^ k)⁻¹ * w049739 ℝ k v ξ), by
    rw [sum_mul]; simp [w772122 _ 0, w849168], fun u => ?_⟩
  rw [← w967944 u f]
  simp only [← w879925 (K := ℝ) two_ne_zero, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma conv (c : v188849 k → ℝ) (g : v188849 k) :
    ∑ u, (∑ ξ, c ξ * w049739 ℝ k ξ u) * (∑ ξ, c ξ * w049739 ℝ k ξ (u + g)) =
      2 ^ k * ∑ ξ, c ξ ^ 2 * w049739 ℝ k ξ g := by
  have h ξ η : ∑ u, c ξ * w049739 ℝ k ξ u * (c η * (w049739 ℝ k η u * w049739 ℝ k η g)) =
      v777704 (ξ = η) * (2 ^ k * (c ξ * c η * w049739 ℝ k η g)) := by
    rw [← mul_assoc, ← w775305, sum_mul]
    exact sum_congr rfl fun u _ => by ring
  simp only [sum_mul_sum, w512891]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun ξ _ => by rw [sum_comm]; simp only [h, w963056]; ring

lemma w083519 (a : ℕ) (h : k ≤ a * a) : ∃ g : Fin (4 ^ a) → v188849 k, ∀ ξ ≠ 0,
    2 * ∑ p, w049739 ℝ k ξ (g p) ≤ 4 ^ a := by
  have e : Fin k ↪ Fin a × Fin a := (Fin.castLEEmb h).trans finProdFinEquiv.symm.toEmbedding
  have E : Fin (4 ^ a) ≃ v188849 a × v188849 a := (Fintype.equivFinOfCardEq (by simp [← mul_pow])).symm
  refine ⟨fun p s => (E p).1 (e s).1 * (E p).2 (e s).2, fun ξ hξ => ?_⟩
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hξ
  let w : v188849 a → v188849 a := fun u j => ∑ i, u i * ∑ t, if e t = (i, j) then ξ t else 0
  let δ : v188849 a := Pi.single (e s).1 1
  have hw u : w (u + δ) (e s).2 = w u (e s).2 + ξ s := by
    simp [w, δ, add_mul, sum_add_distrib, Pi.single_apply]
  have hg u v : w049739 ℝ k ξ (fun t => u (e t).1 * v (e t).2) = w049739 ℝ a (w u) v := by
    simp only [w049739, w, mul_sum, sum_mul]
    rw [sum_comm, ← Fintype.sum_prod_type', sum_comm]
    simp [mul_ite, ite_mul, mul_comm, mul_left_comm]
  have hp u : v777704 (w u = 0) + v777704 (w (u + δ) = 0) ≤ (1 : ℝ) := by
    by_cases h0 : w u = 0 <;> by_cases h1 : w (u + δ) = 0 <;> simp [h0, h1]
    exact (hs (by simpa [h0, h1] using (hw u).symm)).elim
  have hS : 2 * ∑ u, (v777704 (w u = 0) : ℝ) ≤ 2 ^ a := by
    have := Fintype.sum_equiv (Equiv.addRight δ) (fun u => (v777704 (w (u + δ) = 0) : ℝ))
      (fun u => v777704 (w u = 0)) fun _ => rfl
    calc _ = ∑ u, (v777704 (w u = 0) + v777704 (w (u + δ) = 0)) := by
          rw [sum_add_distrib, this]; ring
      _ ≤ ∑ _u : v188849 a, 1 := sum_le_sum fun u _ => hp u
      _ = 2 ^ a := by simp
  rw [E.sum_comp fun q => w049739 ℝ k ξ fun t => q.1 (e t).1 * q.2 (e t).2, Fintype.sum_prod_type]
  have w573381 u : ∑ v, w049739 ℝ a (w u) v = v777704 (w u = 0) * 2 ^ a := by simpa [w849168] using w775305 (w u) 0
  simp only [hg, w573381, ← sum_mul]
  rw [← mul_assoc, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
  gcongr

end w552359
