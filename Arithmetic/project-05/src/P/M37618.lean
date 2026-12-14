module

public import P.M06599

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w136327
variable {B Z W V Q : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]

def v476793 (θ : B → Z → ℚ) : Prop := ∀ b z, θ b z = 0 ∨ θ b z = 1

theorem w782420 (T : w889322 B Z W V X) (u : B → Z → W) (θ : B → Z → ℚ) (m : ℕ) :
    w857491 m (T.v038025 u θ) = (T.w857491 m).v038025 (fun b z i => u b (z i)) fun b z => ∏ i, θ b (z i) := by
  funext x
  simp only [w857491, w889322.v038025, w889322.w857491, Fintype.prod_sum, prod_mul_distrib]
  rw [← (Equiv.piComm fun (_ : B) (_ : Fin m) => Z).sum_comp]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.prod_comm]
  rfl

private def split (m ν : ℕ) (Y : Type) : (Fin (m * ν) → Y) ≃ (Fin m → Fin ν → Y) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Y)).trans (Equiv.curry _ _ _)

private theorem w127234 (T : w889322 B Z W V X) (m ν : ℕ) (u : B → (Fin m → Fin ν → Z) → Fin m → Fin ν → W)
    (θ : B → (Fin m → Fin ν → Z) → ℚ) (x : ∀ v, Fin (m * ν) → X v) :
    (T.w857491 (m * ν)).v038025 (fun b z => (split m ν W).symm (u b (split m ν Z z))) (fun b z => θ b (split m ν Z z)) x =
      ((T.w857491 ν).w857491 m).v038025 u θ fun v => split m ν (X v) (x v) := by
  simp only [w889322.v038025, w889322.w857491]
  rw [← (Equiv.piCongrRight fun _ : B => split m ν Z).sum_comp]
  refine sum_congr rfl fun z _ => ?_
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  simp [split, Function.uncurry]

private theorem w590515 {J : Type} [Fintype J] [DecidableEq J] (T : w889322 B Z W V X) (u : B → Z → W)
    (key : Z → J) (c : B → J → ℚ) : T.v038025 u (fun b z => c b (key z)) =
      ∑ γ : B → J, (∏ b, c b (γ b)) • T.v038025 u fun b z => if key z = γ b then 1 else 0 := by
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w889322.v038025, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (fun b => key (z b))]
  · simp
  · intro γ _ hγ
    rw [Fintype.prod_boole, ite_eq_right fun h => hγ (funext h).symm, zero_mul, mul_zero]
  · simp

private def w661374 [DecidableEq Z] {m : ℕ} (z : Fin m → Z) (a : Z) : Fin (m + 1) :=
  ⟨#{i | z i = a}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin m))⟩

private theorem w200454 [DecidableEq Z] {m : ℕ} (f : Z → ℚ) (z : Fin m → Z) :
    ∏ i, f (z i) = ∏ a, f a ^ (w661374 z a : ℕ) := by
  rw [← prod_fiberwise univ z]
  refine prod_congr rfl fun a _ => ?_
  rw [prod_congr rfl fun i hi => congrArg f (mem_filter.1 hi).2, prod_const]
  rfl

private theorem w953935 {a b c : ℝ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + c * Real.log (m + 1)) : a ≤ b := by
  have w463900 : Tendsto (fun m : ℕ => Real.log (m + 1) / m) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun m : ℕ => b + c * (Real.log (m + 1) / m)) atTop (𝓝 b) := by
    simpa using (w463900.const_mul c).const_add b
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hm']
  linarith [h m hm]

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : v412880 Q) {T : w889322 B Z W V X} (y : V → Q)

private theorem w781966 {s : ℝ} (h : ∀ m : ℕ, 0 < m → ∀ u θ, v476793 θ → (T.w857491 m).v038025 u θ ≠ 0 →
    F.val (w156992 ((T.w857491 m).v038025 u θ) y) ≤ m * s) (u : B → Z → W) (θ : B → Z → ℚ) (h0 : T.v038025 u θ ≠ 0) :
    F.val (w156992 (T.v038025 u θ) y) ≤ s := by
  classical
  refine w953935 (c := F.g y * (Fintype.card B * Fintype.card Z)) fun m hm => ?_
  have hsum := w782420 T u θ m
  simp only [w200454] at hsum
  rw [w590515 (T.w857491 m) _ w661374 fun b τ => ∏ a, θ b a ^ (τ a : ℕ)] at hsum
  have hle := F.v812981 _ y (s := m * s) (fun γ hγ => by
    rw [F.smul (left_ne_zero_of_smul hγ)]
    exact h m hm _ _ (fun b z => by split_ifs <;> simp) (right_ne_zero_of_smul hγ))
    (hsum ▸ w357961.w825182 h0 m)
  rw [← hsum, F.pow] at hle
  simpa [mul_assoc] using hle

theorem w416532 {s : ℝ} (h : ∀ ν : ℕ, 0 < ν → ∀ u θ, v476793 θ → (T.w857491 ν).v038025 u θ ≠ 0 →
    F.val (w156992 ((T.w857491 ν).v038025 u θ) y) ≤ ν * s) (ν : ℕ) (u : B → (Fin ν → Z) → Fin ν → W)
    (θ : B → (Fin ν → Z) → ℚ) (h0 : (T.w857491 ν).v038025 u θ ≠ 0) : F.val (w156992 ((T.w857491 ν).v038025 u θ) y) ≤ ν * s := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · simpa using w555932 F ((T.w857491 0).v038025 u θ) y
  refine w781966 F y (fun m hm u' θ' hθ w918091 => ?_) u θ h0
  have hequiv := w280625.v230986 (fun v => split m ν (X v)) (w127234 T m ν u' θ')
  rw [← F.congr hequiv, ← mul_assoc, ← Nat.cast_mul]
  exact h _ (Nat.mul_pos hm hν) _ _ (fun b z => hθ b _) (hequiv.2.v163401.v915263 w918091)

end w357961.v174784.w136327
