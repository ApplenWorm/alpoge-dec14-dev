import P.M94436
import P.M09640

section

noncomputable section
namespace w403962.w820376.w233111
open w439130 MvPolynomial w439130.V.w618655 w820376.w057328
open Fintype (card)

namespace w606052

theorem v190449 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b : ℕ) : b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold w522146
  calc b ≤ (a + b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
        (Nat.one_le_pow _ _ (by omega))

theorem w016201 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (v190449 hG _)

theorem w818721 (a g : ℕ) : g * (g + g) ≤ w522146 a g := by
  unfold w522146
  have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by norm_num)
      (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2)
  calc g * (g + g) ≤ (g + 2) * ((g + 2) * (g + 2)) := Nat.mul_le_mul (by omega) (by nlinarith)
    _ = (g + 2) ^ 3 := by ring
    _ ≤ (a + g + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3

theorem w909809 {a : ℕ} {G G' : ℕ → ℕ} (h : v155653 a G G') (g : ℕ) : g * (g + g) ≤ G' g := by
  have w004267 : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply']
    exact h.1.1 (w016201 h.1 8 g)
  exact (w818721 a g).trans ((h.1.2 g).trans (w004267.trans (h.2 g)))

end w606052

open w606052 in
theorem w947997 : w382187 := by
  intro a G G' hS g κ π μ ι _ _ p A hι hA w050337
  classical
  set M : μ → ι → κ := fun m l => aeval p (A m l)
  obtain ⟨r, f, e, w557112, w477261⟩ := w408800.v483322.v074912.w199437.w486278 M
  have he := w408800.v126221.w024726.w296970 M w557112
  obtain ⟨l₀, hl₀⟩ := w408800.v126221.w024726.w697141 M w557112 w050337
  set P : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ) := Matrix.of fun i j => A (f i) (e j)
  set Q : ι → MvPolynomial π ℤ :=
    w408800.v126221.w024726.w977184 e l₀
        (fun k => (P.updateCol k fun i => A (f i) l₀).det) (-P.det)
  set φ : MvPolynomial π ℤ →+* κ := (aeval p : MvPolynomial π ℤ →ₐ[ℤ] κ).toRingHom
  have w428092 : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), φ N.det = (φ.mapMatrix N).det :=
    fun N => RingHom.map_det φ N
  have heval : ∀ l, φ (Q l) = w408800.v126221.w024726.w977184 e l₀
      (fun k => ((Matrix.of fun i j => M (f i) (e j)).updateCol k fun i => M (f i) l₀).det)
      (-(Matrix.of fun i j => M (f i) (e j)).det) l := by
    intro l
    rw [w408800.v126221.w024726.w083041]
    congr 1
    · funext k
      simp only [Function.comp_apply, w428092]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, P,
          Matrix.of_apply]
      split_ifs <;> rfl
    · rw [map_neg, w428092]
      rfl
  have hr : r ≤ g := by simpa using (Fintype.card_le_of_injective e he).trans hι
  have hsize : r * (g + r) ≤ G' g :=
    (Nat.mul_le_mul hr (Nat.add_le_add_left hr g)).trans (w909809 hS g)
  have w912086 : ∀ N : Matrix (Fin r) (Fin r) (MvPolynomial π ℤ), (∀ i j, v992012 g (N i j)) →
      v992012 (G' g) N.det := fun N hN =>
    w408800.v483322.w450958.w586498
        (by simpa using hsize) (w408800.v483322.w450958.w975226 N hN)
  refine ⟨Q, fun l => ?_, ⟨l₀, ?_⟩, fun m => ?_⟩
  · by_cases hl : l ∈ Set.range e
    · obtain ⟨k, rfl⟩ := hl
      have w713276 : e k ≠ l₀ := fun h => hl₀ ⟨k, h⟩
      simp only [Q, w408800.v126221.w024726.w977184, Pi.add_apply, he.extend_apply,
          Pi.single_apply, w713276, ↓reduceIte,
          add_zero]
      refine w912086 _ fun i j => ?_
      simp only [Matrix.updateCol_apply, P, Matrix.of_apply]
      split_ifs
      · exact hA _ _
      · exact hA _ _
    · simp only [Q, w408800.v126221.w024726.w977184, Pi.add_apply,
        Function.extend_apply' _ _ _ (fun ⟨k, hk⟩ => hl ⟨k, hk⟩), Pi.zero_apply, zero_add]
      by_cases h : l = l₀
      · subst h
        simp only [Pi.single_eq_same]
        exact w408800.v483322.w450958.w480969 (w912086 _ fun i j => hA _ _)
      · simp only [Pi.single_apply, h, ↓reduceIte]
        exact w408800.v483322.w450958.w231464 _
  · change φ (Q l₀) ≠ 0
    rw [heval]
    simp only [w408800.v126221.w024726.w977184, Pi.add_apply, Function.extend_apply'
        _ _ _ (fun ⟨k, hk⟩ => hl₀ ⟨k, hk⟩),
      Pi.zero_apply, Pi.single_eq_same, zero_add, ne_eq, neg_eq_zero]
    exact w557112
  · have h := w408800.v126221.w024726.w030226 M he l₀ w477261 m
    rw [← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    change M m l * φ (Q l) = _
    rw [heval]

end w403962.w820376.w233111
