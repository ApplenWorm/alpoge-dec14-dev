import Mathlib
set_option autoImplicit false

namespace w249175.P.w958293
open Matrix
variable {F ι : Type} [Field F] [Fintype ι] {v : AbsoluteValue F ℝ} {s : F →+* F}
theorem w222901 (x : ι → F) (i : ι) : v (x i) ≤ ⨆ i, v (x i) := le_ciSup (Finite.bddAbove_range fun i => v (x i)) i
theorem w582664 (h : IsNonarchimedean v) {a b : F} {c : ℝ} (p : v a < c) (q : v b < c) : v (a - b) < c := by
  rw [sub_eq_add_neg]
  exact (h _ _).trans_lt (max_lt p ((v.map_neg b).trans_lt q))
theorem w222759 {a b : F} {c : ℝ} (c0 : 0 < c) (p : v a ≤ c) (q : v b < 1) : v (a * b) < c :=
  (v.map_mul a b).trans_lt ((mul_le_mul_of_nonneg_right p (v.nonneg b)).trans_lt (mul_lt_of_lt_one_right c0 q))
theorem sym (h : IsNonarchimedean v) (t : ∀ z, v z ≤ 1 → v (s z - z) < 1) {a b : F} (p : v a ≤ 1) (q : v b ≤ 1) : v (a * s b - b * s a) < 1 := by
  rw [show a * s b - b * s a = a * (s b - b) - b * (s a - a) by ring]
  exact w582664 h (w222759 one_pos p (t b q)) (w222759 one_pos q (t a p))
theorem w811618 (h : IsNonarchimedean v) (t : ∀ z, v z ≤ 1 → v (s z - z) < 1) {X W : ι → F} (w214124 : X ≠ 0) (w492572 : W ≠ 0) {i j : ι}
    (c : v (X i * s (W j) - X j * s (W i)) < ⨆ p : ι × ι, v (X p.1 * s (W p.2))) : v (X i * W j - X j * W i) < (⨆ i, v (X i)) * ⨆ i, v (W i) := by
  have : Nonempty ι := ⟨i⟩
  have p : ∀ {Z : ι → F}, Z ≠ 0 → 0 < ⨆ i, v (Z i) := fun {Z} n => (Function.ne_iff.1 n).elim fun l u => (v.pos u).trans_le (w222901 Z l)
  obtain ⟨o, e⟩ := exists_eq_ciSup_of_finite (f := fun i => v (W i))
  have w012489 := (p w492572).trans_eq e.symm
  have n := v.pos_iff.1 w012489
  have l : ∀ l, v (W l / W o) ≤ 1 := fun l => by
    rw [map_div₀, div_le_one w012489]
    exact (w222901 W l).trans_eq e.symm
  have s0 := v.pos ((map_ne_zero s).2 n)
  have w : ∀ l, s (W l) = s (W l / W o) * s (W o) := fun l => by rw [← map_mul, div_mul_cancel₀ _ n]
  replace c := c.trans_le (ciSup_le (c := (⨆ i, v (X i)) * v (s (W o))) fun q => by
    rw [map_mul, w q.2, map_mul]
    refine mul_le_mul (w222901 X _) (mul_le_of_le_one_left s0.le ?_) (by positivity) (p w214124).le
    rw [← sub_add_cancel (s _) (W q.2 / W o)]
    exact (h _ _).trans (max_le (t _ (l _)).le (l _)))
  rw [w j, w i, ← mul_assoc, ← mul_assoc, ← sub_mul, map_mul, mul_lt_mul_iff_left₀ s0] at c
  rw [← e, show X i * W j - X j * W i = (X i * s (W j / W o) - X j * s (W i / W o) - (X i * (s (W j / W o) - W j / W o) - X j * (s (W i / W o) - W i / W o))) * W o by
    field_simp; ring, map_mul]
  exact mul_lt_mul_of_pos_right (w582664 h c (w582664 h (w222759 (p w214124) (w222901 X i) (t _ (l j))) (w222759 (p w214124) (w222901 X j) (t _ (l i))))) w012489
theorem v757872 {α : Type} {Y : α → ι → F} {z : ι → F} (h : ∀ p : ι → F, (∀ a, p ⬝ᵥ Y a = 0) → p ⬝ᵥ z = 0) : z ∈ Submodule.span F (Set.range Y) := by
  classical
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ z).1 fun f m => ?_
  have e : ∀ y, (fun i => f (Pi.single i 1)) ⬝ᵥ y = f y := fun y => by
    rw [f.pi_apply_eq_sum_univ, dotProduct_comm]
    exact Finset.sum_congr rfl fun i _ => congrArg (y i * f ·) (funext fun j => (Pi.single_apply _ _ _).trans (if_congr eq_comm rfl rfl))
  exact (e z).symm.trans (h _ fun a => (e _).trans ((Submodule.mem_dualAnnihilator f).1 m _ (Submodule.subset_span ⟨a, rfl⟩)))
theorem v881710 (p z : ι → F) : ((fun w : Fin 1 → ι => p (w 0)) ⬝ᵥ fun w => ∏ l, z (w l)) = p ⬝ᵥ z :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ fun _ => congrArg _ (Fin.prod_univ_one _)
theorem w066881 (p : ι × ι → F) (y z : ι → F) : ((fun w : (Fin 1 → ι) × (Fin 1 → ι) => p (w.1 0, w.2 0)) ⬝ᵥ fun w => (∏ l, y (w.1 l)) * ∏ l, z (w.2 l)) = p ⬝ᵥ fun q => y q.1 * z q.2 :=
  Fintype.sum_equiv ((Equiv.funUnique (Fin 1) ι).prodCongr (Equiv.funUnique (Fin 1) ι)) _ _ fun _ => congrArg _ (congrArg₂ _ (Fin.prod_univ_one _) (Fin.prod_univ_one _))
theorem v187697 {P : ι → AbsoluteValue F ℝ → Prop} {H : ι → ℝ} (h : ∀ i, ∃ N : ℕ, 0 < N ∧ Real.log N ≤ H i ∧ ∀ v : AbsoluteValue F ℝ, IsNonarchimedean v → v N = 1 → P i v) :
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ ∑ i, H i ∧ ∀ v : AbsoluteValue F ℝ, IsNonarchimedean v → v N = 1 → ∀ i, P i v := by
  choose N a b c using h
  refine ⟨∏ i, N i, Finset.prod_pos fun i _ => a i, ?_, fun v u e i => c i v u ?_⟩
  · rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.2 (a i).ne']
    exact Finset.sum_le_sum fun i _ => b i
  · have l : ∀ n : ℕ, v n ≤ 1 := fun n => Int.cast_natCast (R := F) n ▸ IsNonarchimedean.apply_intCast_le_one (by simp) v.map_one v.map_neg u
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ i)
    rw [hm, Nat.cast_mul, map_mul] at e
    exact (l _).antisymm (e.ge.trans (mul_le_of_le_one_right (v.nonneg _) (l m)))
theorem w490058 {P P' : AbsoluteValue F ℝ → Prop} {H H' : ℝ} (h : ∃ N : ℕ, 0 < N ∧ Real.log N ≤ H ∧ ∀ v : AbsoluteValue F ℝ, IsNonarchimedean v → v N = 1 → P v)
    (h' : ∃ N : ℕ, 0 < N ∧ Real.log N ≤ H' ∧ ∀ v : AbsoluteValue F ℝ, IsNonarchimedean v → v N = 1 → P' v) :
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ H + H' ∧ ∀ v : AbsoluteValue F ℝ, IsNonarchimedean v → v N = 1 → P v ∧ P' v :=
  (v187697 (P := ![P, P']) (H := ![H, H']) (Fin.forall_fin_two.2 ⟨h, h'⟩)).imp fun _ w => ⟨w.1, w.2.1.trans_eq (Fin.sum_univ_two _), fun v a b => ⟨w.2.2 v a b 0, w.2.2 v a b 1⟩⟩
theorem w857491 {x e : ℕ} (h : 2 ≤ x) (l : e ≤ x * x) : x ^ e ≤ (x ^ x ^ x ^ x ^ x).factorial :=
  (Nat.pow_le_pow_right (by omega) (l.trans ((sq x).ge.trans (Nat.pow_le_pow_right (by omega) (h.trans (Nat.le_self_pow (by positivity) x)))))).trans (Nat.self_le_factorial _)
theorem w741510 {c A : ℕ} (l : c + 81 ≤ A) : ((2 * 1 + 1) ^ c * (2 * 1 + 1) ^ c) ^ 2 ≤ A ^ A := by
  rw [← mul_pow, ← pow_mul, mul_comm c, pow_mul]
  exact (Nat.pow_le_pow_left (by omega) c).trans (Nat.pow_le_pow_right (by omega) (by omega))
theorem v952775 {d B E H t h a₁ a₂ a₃ n : ℝ} (d1 : 1 ≤ d) (w493630 : 9 ≤ B) (H0 : 0 ≤ H) (t0 : 0 ≤ t) (h0 : 0 ≤ h) (p : h ≤ a₁ * (H + 1)) (l₁ : a₁ ≤ B) (l₂ : a₂ ≤ B) (l₃ : a₃ ≤ B)
    (z₂ : 0 ≤ a₂) (l : n ≤ B) (e : B ^ 4 ≤ E) : d * a₃ * (h + 1) + d * (d * d * a₂ * (2 * (n * t + a₃ * (h + 1)) + 1)) ≤ d ^ 3 * E * (H + t + 1) := by
  obtain ⟨U, u⟩ : ∃ U, U = H + t + 1 := ⟨_, rfl⟩
  have w383021 : 1 ≤ U := by linarith
  have w858269 : 0 ≤ B := by linarith
  have w747348 : 1 ≤ B * U := one_le_mul_of_one_le_of_one_le (by linarith) w383021
  have w583709 : B * U ≤ B * (B * U) := le_mul_of_one_le_left (by linarith) (by linarith)
  have w462446 : B * (B * U) ≤ B * (B * (B * U)) := mul_le_mul_of_nonneg_left w583709 w858269
  have w087246 : a₃ * (h + 1) ≤ B * (2 * (B * U)) := mul_le_mul l₃ (by linarith [mul_le_mul l₁ (show H + 1 ≤ U by linarith) (by linarith) w858269]) (by linarith) w858269
  have w105579 : n * t ≤ B * U := mul_le_mul l (by linarith) t0 w858269
  have w358612 : a₂ * (2 * (n * t + a₃ * (h + 1)) + 1) ≤ B * (7 * (B * (B * U))) :=
    (mul_le_mul_of_nonneg_left (by linarith) z₂).trans (mul_le_mul_of_nonneg_right l₂ (by linarith))
  have w862949 : 9 * (B * (B * (B * U))) ≤ E * U := by linarith [mul_le_mul_of_nonneg_right w493630 (show 0 ≤ B * (B * (B * U)) by linarith), mul_le_mul_of_nonneg_right e (show 0 ≤ U by linarith)]
  have d3 : 0 ≤ d ^ 3 := by positivity
  have w343697 : d * (a₃ * (h + 1)) ≤ d ^ 3 * (2 * (B * (B * (B * U)))) :=
    (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans (mul_le_mul_of_nonneg_right (le_self_pow₀ d1 three_ne_zero) (by linarith))
  rw [← u]
  linarith [mul_le_mul_of_nonneg_left w358612 d3, mul_le_mul_of_nonneg_left w862949 d3]
theorem w397363 {E : Type} [Field E] [Algebra F E] [Normal F E] (k : IntermediateField F E) [FiniteDimensional F k] : ∃ (A : Type) (_ : Fintype A) (f : A → E →+* E)
    (M : A → IntermediateField F E), Fintype.card A ≤ Module.finrank F k ∧ (∀ σ, FiniteDimensional F (M σ) ∧ Module.finrank F (M σ) ≤ Module.finrank F k * Module.finrank F k ∧
      ∀ z ∈ k, z ∈ M σ ∧ f σ z ∈ M σ) ∧ ∀ s : E →+* E, (∀ c, s (algebraMap F E c) = algebraMap F E c) → ∃ σ, ∀ z ∈ k, f σ z = s z := by
  let _ := Fintype.ofFinite (k →ₐ[F] E)
  refine ⟨k →ₐ[F] E, inferInstance, fun σ => σ.liftNormal E, fun σ => k ⊔ σ.fieldRange, Nat.card_eq_fintype_card.ge.trans (card_algHom_le_finrank F k E), fun σ => ?_,
    fun s h => ⟨(⟨s, h⟩ : E →ₐ[F] E).comp k.val, fun z m => AlgHom.liftNormal_commutes _ E (⟨z, m⟩ : k)⟩⟩
  have e := (AlgEquiv.ofInjectiveField σ).toLinearEquiv
  have : FiniteDimensional F σ.fieldRange := e.finiteDimensional
  exact ⟨inferInstance, (IntermediateField.finrank_sup_le _ _).trans_eq (congrArg _ e.finrank_eq.symm), fun z m =>
    ⟨le_sup_left (a := k) (b := σ.fieldRange) m, le_sup_right (a := k) (b := σ.fieldRange) ⟨⟨z, m⟩, (σ.liftNormal_commutes E ⟨z, m⟩).symm⟩⟩⟩
end w249175.P.w958293
