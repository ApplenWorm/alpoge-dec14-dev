import Mathlib
set_option autoImplicit false

namespace w249175.P.w366016
open Matrix
variable {K ι T : Type} [Field K] {e e' : ℕ}
def V (K ι : Type) [Field K] (e : ℕ) : Submodule K ((ι → K) → K) := .span K (Set.range fun (w : Fin e → ι) y => ∏ s, y (w s))
theorem w855191 {f g : (ι → K) → K} (a : f ∈ V K ι e) (b : g ∈ V K ι e') : f * g ∈ V K ι (e + e') := by
  refine (show V K ι e * V K ι e' ≤ _ from ?_) (Submodule.mul_mem_mul a b)
  rw [V, V, Submodule.span_mul_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
  exact ⟨Fin.append u v, funext fun y => by simp [Fin.prod_univ_add]⟩
theorem w985942 (g : Fin e → (ι → K) → K) (h : ∀ s, g s ∈ V K ι 2) : ∏ s, g s ∈ V K ι (2 * e) := by
  induction e with
  | zero => exact Submodule.subset_span ⟨Fin.elim0, funext fun y => by simp⟩
  | succ e ih =>
    rw [Fin.prod_univ_castSucc]
    exact w855191 (ih _ fun s => h _) (h _)
variable [Fintype ι]
theorem comp (G : (ι → K) → ι → K) (h : ∀ j, (fun y => G y j) ∈ V K ι 2) (p : (Fin e → ι) → K) :
    ∃ q : (Fin (2 * e) → ι) → K, ∀ y, (q ⬝ᵥ fun w => ∏ s, y (w s)) = p ⬝ᵥ fun w => ∏ s, G y (w s) := by
  obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun K).1
    (Submodule.sum_mem (V K ι (2 * e)) (t := Finset.univ) fun w _ => Submodule.smul_mem _ (p w) (w985942 (fun s y => G y (w s)) fun s => h _))
  exact ⟨q, fun y => by simpa only [Finset.sum_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul, dotProduct] using congrFun hq y⟩
def Z (x : T → ι → K) (S : Set T) : Set T := {b | ∀ e (p : (Fin e → ι) → K), (∀ a ∈ S, (p ⬝ᵥ fun w => ∏ s, x a (w s)) = 0) → (p ⬝ᵥ fun w => ∏ s, x b (w s)) = 0}
theorem v791119 {x : T → ι → K} (φ : T → T) {S : Set T} (G : ι → (ι → K) → ι → K) (hG : ∀ k j, (fun y => G k y j) ∈ V K ι 2) (u : T → ι → K) (u0 : ∀ a, ∃ k, u a k ≠ 0)
    (h : ∀ a k j, G k (x a) j = u a k * x (φ a) j) (m : ∀ a ∈ S, φ a ∈ Z x S) : ∀ b ∈ Z x S, φ b ∈ Z x S := fun b hb e p hp => by
  obtain ⟨k, w450000⟩ := u0 b
  obtain ⟨q, hq⟩ := comp (G k) (hG k) p
  have w942729 : ∀ a, (q ⬝ᵥ fun w => ∏ s, x a (w s)) = u a k ^ e * (p ⬝ᵥ fun w => ∏ s, x (φ a) (w s)) := fun a => by
    rw [hq]
    simp only [h, dotProduct, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum, mul_left_comm]
  exact (mul_eq_zero.1 ((w942729 b).symm.trans (hb _ q fun a ha => by rw [w942729, m a ha e p hp, mul_zero]))).resolve_left (pow_ne_zero e w450000)
variable [AddCommGroup T] {x : T → ι → K} {L : ι × ι → (Fin 2 → ι) × (Fin 2 → ι) → K} {lw : (ι → K) → (ι → K) → ι × ι → K}
  (hl : ∀ y z r, lw y z r = ∑ w, L r w * ((∏ s, y (w.1 s)) * ∏ s, z (w.2 s))) (ne : ∀ a, x a ≠ 0)
  (add : ∀ a b, ∃ c : K, c ≠ 0 ∧ lw (x a) (x b) = c • fun r => x (a + b) r.1 * x (a - b) r.2)
include hl ne add
theorem v453658 (Γ : AddSubgroup T) : ∃ Γ' : AddSubgroup T, (Γ' : Set T) = Z x Γ := by
  choose c c0 hc using add
  have up : ∀ a ∈ Γ, a ∈ Z x Γ := fun a m e p h => h a m
  have u0 : ∀ a b, ∃ k, c a b * x (a + b) k ≠ 0 := fun a b => (Function.ne_iff.1 (ne (a + b))).imp fun k n => mul_ne_zero (c0 a b) n
  have ev : ∀ a b k j, lw (x a) (x b) (k, j) = c a b * x (a + b) k * x (a - b) j := fun a b k j => (congrFun (hc a b) _).trans (mul_assoc _ _ _).symm
  have q : ∀ (d : (Fin 2 → ι) × (Fin 2 → ι) → K) (t : (Fin 2 → ι) × (Fin 2 → ι) → Fin 2 → ι) (f : (ι → K) → K), (∀ y, f y = ∑ w, d w * ∏ s, y (t w s)) → f ∈ V K ι 2 := fun d t f h => by
    rw [show f = ∑ w, d w • fun y : ι → K => ∏ s, y (t w s) from funext fun y => by simp only [h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]]
    exact Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  refine ⟨.ofSub _ ⟨0, up 0 Γ.zero_mem⟩ fun a ha b hb => ?_, rfl⟩
  rw [← sub_eq_add_neg]
  refine v791119 (a - ·) (fun k y j => lw (x a) y (k, j)) (fun k j => q (fun w => L (k, j) w * ∏ s, x a (w.1 s)) Prod.snd _ fun y => by simp only [hl, mul_assoc])
    _ (u0 a) (ev a) (fun g m => ?_) b hb
  exact v791119 (· - g) (fun k y j => lw y (x g) (k, j)) (fun k j => q (fun w => L (k, j) w * ∏ s, x g (w.2 s)) Prod.fst _ fun y => by simp only [hl, mul_assoc, mul_comm (∏ s, x g _)])
    _ (u0 · g) (ev · g) (fun g' m' => up _ (Γ.sub_mem m' m)) a ha
theorem w700363 {σ : Type} [SetLike σ K] [SubsemiringClass σ K] (k : σ) (m : ∀ r w, L r w ∈ k) (a b : T) (ha : ∃ y : ι → K, (∀ i, y i ∈ k) ∧ ∃ c : K, c ≠ 0 ∧ x a = c • y)
    (hb : ∃ y : ι → K, (∀ i, y i ∈ k) ∧ ∃ c : K, c ≠ 0 ∧ x b = c • y) :
    (∃ y : ι → K, (∀ i, y i ∈ k) ∧ ∃ c : K, c ≠ 0 ∧ x (a + b) = c • y) ∧ ∃ y : ι → K, (∀ i, y i ∈ k) ∧ ∃ c : K, c ≠ 0 ∧ x (a - b) = c • y := by
  obtain ⟨y, my, s, s0, w445233⟩ := ha
  obtain ⟨z, w646542, t, t0, w337609⟩ := hb
  obtain ⟨c, c0, hc⟩ := add a b
  have mem : ∀ r, lw y z r ∈ k := fun r => hl y z r ▸ sum_mem fun w _ => mul_mem (m r w) (mul_mem (prod_mem fun _ _ => my _) (prod_mem fun _ _ => w646542 _))
  have ev : ∀ i j, c * (x (a + b) i * x (a - b) j) = s ^ 2 * t ^ 2 * lw y z (i, j) := fun i j => (congrFun hc (i, j)).symm.trans (by
    simp only [hl, w445233, w337609, Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by ring)
  have n0 := mul_ne_zero (pow_ne_zero 2 s0) (pow_ne_zero 2 t0)
  obtain ⟨i, i0⟩ := Function.ne_iff.1 (ne (a + b))
  obtain ⟨j, w271445⟩ := Function.ne_iff.1 (ne (a - b))
  have i0 := mul_ne_zero c0 i0
  have w271445 := mul_ne_zero c0 w271445
  refine ⟨⟨fun l => lw y z (l, j), fun _ => mem _, _, div_ne_zero n0 w271445, funext fun l => ?_⟩, fun l => lw y z (i, l), fun _ => mem _, _, div_ne_zero n0 i0, funext fun l => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff w271445, ← ev]
    ring
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff i0, ← ev]
    ring
end w249175.P.w366016
