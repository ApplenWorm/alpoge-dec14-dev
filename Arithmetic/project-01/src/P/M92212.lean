import Mathlib
set_option autoImplicit false

namespace w249175.P.w910407
open MvPolynomial
section
variable {k I I' : Type} [Field k] (e : k →+* ℂ)
theorem v081207 [Infinite k] {x : I → k} {x' : I' → k} {P : MvPolynomial (I ⊕ I') k} (h : ∀ c c' : k, eval (Sum.elim (c • x) (c' • x')) P = 0) (s s' : ℂ) :
    eval₂ e (Sum.elim (s • (e ∘ x)) (s' • (e ∘ x'))) P = 0 := by
  obtain ⟨R, hR⟩ : ∃ R : MvPolynomial Bool k, ∀ (L : Type) [Field L] (j : k →+* L) (v : Bool → L),
      eval₂ j v R = eval₂ j (Sum.elim (v true • (j ∘ x)) (v false • (j ∘ x'))) P :=
    ⟨bind₁ (Sum.elim (fun i => X true * C (x i)) fun i => X false * C (x' i)) P, fun L _ j v =>
      (eval₂Hom_bind₁ j v _ P).trans (congrArg (eval₂ j · P) (funext fun i => by cases i <;> simp))⟩
  have z : R = 0 := MvPolynomial.funext fun v => (hR k (RingHom.id k) v).trans ((h _ _).trans (map_zero _).symm)
  have := hR ℂ e fun b => cond b s s'
  rw [z, eval₂_zero] at this
  exact this.symm
theorem ev {σ : Type} (w : σ → k) (P : MvPolynomial σ k) : eval₂ e (fun i => e (w i)) P = 0 ↔ eval w P = 0 :=
  (congrArg (· = 0) (eval₂_comp e w P).symm).to_iff.trans (map_eq_zero e)
theorem w521630 {x : I → k} {x' : I' → k} {P : MvPolynomial (I ⊕ I') k} (h : eval (Sum.elim x x') P = 0) : eval₂ e (Sum.elim (e ∘ x) (e ∘ x')) P = 0 := by
  rw [← Sum.comp_elim]
  exact (ev e _ P).2 h
theorem nz {η : I → k} (h : η ≠ 0) : e ∘ η ≠ 0 := fun z => h (funext fun i => (map_eq_zero e).1 (congrFun z i))
theorem v308409 {x y : I → ℂ} {c : ℂ} (h : x ≠ 0) (q : x = c • y) : y = c⁻¹ • x := by
  rw [q, inv_smul_smul₀ fun z => h (by rw [q, z, zero_smul])]
theorem v477196 {η x : I → k} (h : η ≠ 0) {s s' : ℂ} {p : I → ℂ} (q : e ∘ η = s • p) (r : p = s' • (e ∘ x)) : ∃ c : k, c ≠ 0 ∧ η = c • x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  rw [r, smul_smul] at q
  have q' : ∀ j, e (η j) = s * s' * e (x j) := congrFun q
  have x0 : x i ≠ 0 := fun z => hi ((map_eq_zero e).1 (by rw [q', z, map_zero, mul_zero]))
  refine ⟨η i / x i, div_ne_zero hi x0, funext fun j => e.injective ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, q', q', mul_div_cancel_right₀ _ ((map_ne_zero e).2 x0)]
theorem lift {x : I → k} {x' : I' → k} {p : I → ℂ} {p' : I' → ℂ} {c c' : ℂ} (h : p ≠ 0) (h' : p' ≠ 0) (q : p = c • (e ∘ x)) (q' : p' = c' • (e ∘ x')) (d d' : k) :
    ∃ s s' : ℂ, (fun i => e (Sum.elim (d • x) (d' • x') i)) = Sum.elim (s • p) (s' • p') :=
  ⟨e d * c⁻¹, e d' * c'⁻¹, by
    rw [mul_smul, mul_smul, ← v308409 h q, ← v308409 h' q']
    funext i
    cases i <;> simp⟩
theorem v046139 {E : Type} [TopologicalSpace E] {f : E → I → ℂ} {f' : E → I' → ℂ} (h : Continuous f) (h' : Continuous f') (s s' : ℂ) (P : MvPolynomial (I ⊕ I') k) :
    Continuous fun z => eval₂ e (Sum.elim (s • f z) (s' • f' z)) P := by
  simp only [← eval_map]
  refine (continuous_eval _).comp (continuous_pi fun i => ?_)
  cases i with
  | inl i => exact (continuous_apply i).comp (h.const_smul s)
  | inr i => exact (continuous_apply i).comp (h'.const_smul s')
def v157470 (p : I → ℂ) (p' : I' → ℂ) (b : Bool) : I ⊕ I' → ℂ := cond b (Sum.elim p 0) (Sum.elim 0 p')
variable {p q : I → ℂ} {p' q' : I' → ℂ}
theorem w194760 (h : p ≠ 0) (h' : p' ≠ 0) (b : Bool) : v157470 p p' b ≠ 0 := fun z => by
  cases b
  · exact h' (funext fun i => congrFun z (.inr i))
  · exact h (funext fun i => congrFun z (.inl i))
theorem w426820 (c c' : ℂ) (b : Bool) : v157470 (c • p) (c' • p') b = cond b c c' • v157470 p p' b := funext fun i => by
  cases b <;> cases i <;> simp [v157470]
theorem w756523 : (∀ b, ∃ c : ℂ, v157470 p p' b = c • v157470 q q' b) ↔ (∃ c : ℂ, p = c • q) ∧ ∃ c : ℂ, p' = c • q' := by
  refine ⟨fun h => ⟨(h true).imp fun c z => funext fun i => congrFun z (.inl i), (h false).imp fun c z => funext fun i => congrFun z (.inr i)⟩, ?_⟩
  rintro ⟨⟨c, rfl⟩, c', rfl⟩ b
  exact ⟨_, w426820 c c' b⟩
theorem pull (m : MvPolynomial (Σ _ : Bool, I ⊕ I') ℂ) (c : Bool → ℂ) : ∃ m' : MvPolynomial (I ⊕ I') ℂ, (∀ p p',
    eval (Sum.elim p p') m' = eval₂ (RingHom.id ℂ) (fun x => c x.1 * v157470 p p' x.1 x.2) m) ∧ ∀ p p' (s s' : ℂ),
      eval (Sum.elim (s • p) (s' • p')) m' = eval₂ (RingHom.id ℂ) (fun x => c x.1 * cond x.1 s s' * v157470 p p' x.1 x.2) m := by
  have a : ∀ p p', eval (Sum.elim p p') (bind₁ (fun x => C (c x.1 * v157470 1 1 x.1 x.2) * X x.2) m) = eval₂ (RingHom.id ℂ) (fun x => c x.1 * v157470 p p' x.1 x.2) m :=
    fun p p' => (eval₂Hom_bind₁ (RingHom.id ℂ) _ _ m).trans (congrArg (eval₂ (RingHom.id ℂ) · m) (funext fun ⟨b, i⟩ => by cases b <;> cases i <;> simp [v157470]))
  exact ⟨_, a, fun p p' s s' => by simp only [a, w426820, Pi.smul_apply, smul_eq_mul, mul_assoc]⟩
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype I] {f : E → I → ℂ}
theorem v532100 (h : Differentiable ℂ f) (u t : E) : DifferentiableAt ℂ (fun s : ℂ => f (u + s • t)) 0 := by fun_prop
theorem w201695 [Fintype I'] {f' : E → I' → ℂ} (h : Differentiable ℂ f) (h' : Differentiable ℂ f') (b : Bool) : Differentiable ℂ fun z => v157470 (f z) (f' z) b :=
  differentiable_pi.2 fun i => by
    cases b <;> cases i
    exacts [differentiable_const 0, differentiable_pi.1 h' _, differentiable_pi.1 h _, differentiable_const 0]
end

variable {g : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} (h : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤)
include h
theorem v279909 : Dense {z : Fin g → ℂ | ∃ n : ℕ, n ≠ 0 ∧ n • z ∈ Λ} := fun z => by
  induction (h.ge Submodule.mem_top : z ∈ _) using Submodule.span_induction with
  | mem x m => exact subset_closure ⟨1, one_ne_zero, by rwa [one_smul]⟩
  | zero => exact subset_closure ⟨1, one_ne_zero, by rw [smul_zero]; exact Λ.zero_mem⟩
  | add x y _ _ p q =>
    refine map_mem_closure₂ continuous_add p q ?_
    rintro a ⟨n, n0, ha⟩ b ⟨m, m0, hb⟩
    refine ⟨n * m, mul_ne_zero n0 m0, ?_⟩
    rw [smul_add]
    exact Λ.add_mem (by rw [mul_comm, mul_smul]; exact Λ.nsmul_mem ha m) (by rw [mul_smul]; exact Λ.nsmul_mem hb n)
  | smul t x _ p =>
    refine map_mem_closure₂ (f := fun (t : ℝ) (x : Fin g → ℂ) => t • x) continuous_smul (Rat.denseRange_cast t) p ?_
    rintro _ ⟨r, rfl⟩ a ⟨n, n0, ha⟩
    refine ⟨r.den * n, mul_ne_zero r.den_nz n0, ?_⟩
    rw [mul_smul, smul_comm n, ← Nat.cast_smul_eq_nsmul ℝ r.den, ← mul_smul, show (r.den : ℝ) * r = r.num by exact_mod_cast r.den_mul_eq_num,
      Int.cast_smul_eq_zsmul]
    exact Λ.zsmul_mem ha _
theorem w115587 : ∃ C : Set (Fin g → ℂ), IsCompact C ∧ ∀ z, ∃ w ∈ C, ∃ l ∈ Λ, z = w + l := by
  have s := Module.Basis.ofSpan_subset h.ge
  generalize Module.Basis.ofSpan h.ge = b at s
  have := Module.Finite.finite_basis b
  have := Fintype.ofFinite ((linearIndepOn_empty ℝ id).extend (Set.empty_subset (Λ : Set (Fin g → ℂ))))
  refine ⟨Metric.closedBall 0 (∑ i, ‖b i‖), isCompact_closedBall _ _, fun z => ⟨ZSpan.fract b z, mem_closedBall_zero_iff.2 (ZSpan.norm_fract_le b z),
    ZSpan.floor b z, (Submodule.span_le (p := Λ.toIntSubmodule)).2 s (ZSpan.floor b z).2, ?_⟩⟩
  rw [ZSpan.fract_apply, sub_add_cancel]
end w249175.P.w910407
