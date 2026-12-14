module

public import P.M80111

@[expose] public section

open Finset Filter Topology

namespace w357961

variable {P V : Type} {X Y U : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]
  [∀ v, Fintype (U v)]

namespace v407128

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem w590065 {x : (∀ v, X v) → ℚ} {M : ℝ} (hM : ∀ z, |(x z : ℝ)| ≤ M) (n : ℕ)
    (z : ∀ v, Fin n → X v) :
    |(w857491 n x z : ℝ)| ≤ M ^ n := by
  simp only [w857491, Rat.cast_prod, abs_prod]
  exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => hM _).trans_eq (by simp)

theorem w014162 (x : (∀ v, X v) → ℚ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z, |(x z : ℝ)| ≤ Real.exp A := by
  refine ⟨∑ z, |(x z : ℝ)|, by positivity, fun z => ?_⟩
  linarith [Real.add_one_le_exp (∑ z, |(x z : ℝ)|),
    single_le_sum (f := fun z => |(x z : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ z)]

omit [DecidableEq V] in
theorem w093946 {B : ℝ} (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) :
    ∏ v, (Fintype.card (X v) : ℝ) ≤ Real.exp B := by
  exact (prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => Real.le_exp_log _).trans
    ((Real.exp_sum _ _).symm.trans_le (Real.exp_le_exp.2 hX))

theorem w217651 {B : ℝ} (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B)
    (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B) (l : ℕ) :
    (Fintype.card (∀ v, Fin l → X v × Y v) : ℝ) ≤ Real.exp (2 * B * l) := by
  simp only [Fintype.card_pi, Fintype.card_prod, prod_const, card_univ, Fintype.card_fin]
  push_cast
  rw [prod_pow, prod_mul_distrib, show 2 * B * l = l * (B + B) by ring, Real.exp_nat_mul,
    Real.exp_add]
  gcongr
  exacts [w093946 hX, w093946 hY]

omit [DecidableEq V] in
theorem w706116 {N : ℝ} (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N) (l : ℕ) :
    ∑ v, Real.log (Fintype.card (Fin l → X v)) ≤ N * l := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_sum]
  rw [mul_comm]
  gcongr

end v407128

namespace v412880.w623087

variable {F : v412880 P} {x : (∀ v, X v) → ℚ} {y : V → P} {θ δ h s : ℝ}

theorem w186045 {l : ℕ} (H : F.w623087 (w857491 l x) y θ δ h s) {b : (∀ v, Y v) → ℚ} (hb : Integral b)
    {β : ℝ}
    (hβ : ∀ z, |(b z : ℝ)| ≤ β) :
    F.w623087 (w857491 l (w357961.w595371 x b)) y θ (δ * β ^ l) (h * β ^ l) (s + l * F.val (w156992 b y)) := by
  have := (H.w595371 (hb.w857491 l) (v407128.w590065 hβ l)).v121055 (S := w857491 l (w357961.w595371 x b))
    (fun v w => (Prod.fst ∘ w, Prod.snd ∘ w)) fun z => by
      simp [w857491, w357961.w595371, prod_mul_distrib]
  rwa [F.pow] at this

theorem v758983 {m r l ϱ : ℕ} (H : F.w623087 (w857491 m x) y θ δ h s) (hx : Integral x) {M : ℝ}
    (hM : ∀ z, |(x z : ℝ)| ≤ M)
    (hm : m + r = l * ϱ) :
    F.w623087 (w857491 l (w857491 ϱ x)) y θ (δ * M ^ r) (h * M ^ r) (s + r * F.val (w156992 x y)) := by
  have e := (finSumFinEquiv.trans (finCongr hm)).trans finProdFinEquiv.symm
  have := (H.w595371 (hx.w857491 r) (v407128.w590065 hM r)).v121055 (S := w857491 l (w857491 ϱ x))
    (fun v w => (Function.uncurry w ∘ e ∘ .inl, Function.uncurry w ∘ e ∘ .inr)) fun z => by
      simp only [w857491, w357961.w595371, Function.comp_apply, Function.uncurry_def]
      rw [← Fintype.prod_prod_type', ← e.prod_comp, Fintype.prod_sum_type]
  rwa [F.pow] at this

theorem w650354 {S : (∀ v, U v) → ℚ} {acc : ℝ} {J : ℕ} (hS : w186463 θ acc J S x)
    (H : ∀ θ', F.w623087 x y θ' δ h s) :
    F.w623087 S y θ (acc + J * (Fintype.card (∀ v, X v) * δ))
      (J * (Fintype.card (∀ v, X v) * h)) (s + F.g y * Real.log J) := by
  obtain ⟨A, k, Z, w512847⟩ := hS
  simpa only [Fintype.card_fin] using w623087.v078602 (x := S) (fun j => (H (2 ^ k j)⁻¹).w780338 (A j))
    (H θ).v479103 fun z => by simpa only [inv_mul_eq_div] using w512847 z

end v412880.w623087

end w357961
