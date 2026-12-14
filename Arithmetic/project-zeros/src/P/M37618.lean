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
  simp only [w357961.w857491, w889322.v038025, w889322.w857491, Fintype.prod_sum, prod_mul_distrib]
  refine Fintype.sum_equiv (Equiv.piComm fun _ _ => Z) _ _ fun p => ?_
  simp only [Equiv.piComm_apply, Function.swap]
  rw [Finset.prod_comm]

private def split (m ν : ℕ) (Y : Type) : (Fin (m * ν) → Y) ≃ (Fin m → Fin ν → Y) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Y)).trans (Equiv.curry _ _ _)

private theorem w127234 (T : w889322 B Z W V X) (m ν : ℕ)
    (u : B → (Fin m → Fin ν → Z) → Fin m → Fin ν → W)
    (θ : B → (Fin m → Fin ν → Z) → ℚ) (x : ∀ v, Fin (m * ν) → X v) :
    (T.w857491 (m * ν)).v038025 (fun b z => (split m ν W).symm (u b (split m ν Z z)))
        (fun b z => θ b (split m ν Z z)) x =
      ((T.w857491 ν).w857491 m).v038025 u θ fun v => split m ν (X v) (x v) := by
  simp only [w889322.v038025, w889322.w857491]
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => split m ν Z) _ _ fun z => ?_
  simp only [Equiv.piCongrRight_apply]
  congr 1
  rw [← Fintype.prod_prod_type']
  refine Eq.symm (Fintype.prod_equiv finProdFinEquiv _ _ fun p => ?_)
  exact congrArg (fun w => T _ w _) (funext fun b => congrArg
    (fun q : Fin m × Fin ν => u b (split m ν Z (z b)) q.1 q.2)
    (finProdFinEquiv.symm_apply_apply p).symm)

private theorem w590515 {J : Type} [Fintype J] [DecidableEq J] (T : w889322 B Z W V X)
    (u : B → Z → W) (key : Z → J) (c : B → J → ℚ) : T.v038025 u (fun b z => c b (key z)) =
      ∑ γ : B → J, (∏ b, c b (γ b)) • T.v038025 u fun b z => if key z = γ b then 1 else 0 := by
  funext x
  simp only [w889322.v038025, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single fun b => key (z b)]
  · simp
  · intro γ _ hγ
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hγ
    exact mul_eq_zero_of_right _
      (mul_eq_zero_of_left (prod_eq_zero (mem_univ b) (ite_eq_right hb.symm)) _)
  · simp

private def w661374 [DecidableEq Z] {m : ℕ} (z : Fin m → Z) (a : Z) : Fin (m + 1) :=
  ⟨#{i | z i = a}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin m))⟩

private theorem w953935 {a b c : ℝ}
    (h : ∀ m : ℕ, 0 < m → m * a ≤ m * b + c * Real.log (m + 1)) : a ≤ b := by
  have h1 : Tendsto (fun m : ℕ => c * (Real.log (m + 1) / m)) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul c
  refine sub_nonpos.1 (ge_of_tendsto h1 ?_)
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.2 hm)]
  linarith [h m hm]

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : v412880 Q) {T : w889322 B Z W V X}
  (y : V → Q)

private theorem w781966 {s : ℝ} (h : ∀ m : ℕ, 0 < m → ∀ u θ, v476793 θ →
    (T.w857491 m).v038025 u θ ≠ 0 → F.val (w156992 ((T.w857491 m).v038025 u θ) y) ≤ m * s) (u : B → Z → W)
    (θ : B → Z → ℚ) (h0 : T.v038025 u θ ≠ 0) :
    F.val (w156992 (T.v038025 u θ) y) ≤ s := by
  classical
  refine w953935 (c := F.g y * (Fintype.card B * Fintype.card Z)) fun m hm => ?_
  have h1 := w357961.w825182 h0 m
  rw [← F.pow]
  rw [w782420, funext₂ fun b (z : Fin m → Z) =>
      ((prod_fiberwise univ z fun i => θ b (z i)).symm.trans (prod_congr rfl fun a _ =>
        (prod_congr rfl fun i hi => congrArg (θ b) (mem_filter.1 hi).2).trans (prod_const _)) :
        _ = ∏ a, θ b a ^ (w661374 z a : ℕ)),
    w590515 _ _ w661374 fun b k => ∏ a, θ b a ^ (k a : ℕ)] at h1 ⊢
  refine (F.v812981 _ y (s := m * s) (fun γ hγ => ?_) h1).trans ?_
  · rw [F.smul (smul_ne_zero_iff.1 hγ).1]
    exact h m hm _ _ (fun _ _ => (ite_eq_or_eq _ _ _).symm) (smul_ne_zero_iff.1 hγ).2
  · push_cast [Fintype.card_fun, Fintype.card_fin, Real.log_pow]
    linarith

theorem w416532 {s : ℝ} (h : ∀ ν : ℕ, 0 < ν → ∀ u θ, v476793 θ →
    (T.w857491 ν).v038025 u θ ≠ 0 → F.val (w156992 ((T.w857491 ν).v038025 u θ) y) ≤ ν * s) (ν : ℕ)
    (u : B → (Fin ν → Z) → Fin ν → W) (θ : B → (Fin ν → Z) → ℚ) (h0 : (T.w857491 ν).v038025 u θ ≠ 0) :
    F.val (w156992 ((T.w857491 ν).v038025 u θ) y) ≤ ν * s := by
  obtain rfl | hν := ν.eq_zero_or_pos
  · simpa using w555932 F ((T.w857491 0).v038025 u θ) y
  refine w781966 F y (fun m hm u' θ' hz w713276 => ?_) u θ h0
  have w512847 := w280625.v230986 (fun v => split m ν (X v)) (w127234 T m ν u' θ')
  rw [← F.congr w512847 y]
  exact (h _ (Nat.mul_pos hm hν) _ _ (fun b z => hz b _) (w512847.2.v163401.v915263 w713276)).trans_eq
    (by push_cast; ring)

end w357961.v174784.w136327
