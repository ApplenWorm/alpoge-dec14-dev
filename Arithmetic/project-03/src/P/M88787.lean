import P.M63081
import P.M39144
import P.M89814

namespace w239205.T

open CategoryTheory AlgebraicGeometry Matrix w217432 w242173.K Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : w870640} {e : w340002 →+* ℂ} {B : w589644 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ v790910.w300491 B (e.comp (algebraMap M w340002))} {σ : RingAut ℂ}

theorem w192181 {a : V (Fin g)} (h : a ∈ w433119 g) : ∃ l, w502884 l = a := by
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, w561525.w488219⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨l', rfl⟩ := b
    exact ⟨_, w561525.w240570 l l'⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [w502884]⟩

theorem w655918 (A : V (Fin g) ≃L[ℝ] (Fin g → ℂ)) :
    v885827 ((w433119 g).map A.toLinearEquiv.toLinearMap.toAddMonoidHom) := by
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, by_contra fun c => ?_⟩
  · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
      (A.symm.continuous.comp continuous_subtype_val) using 1
    ext ⟨_, a, ha, rfl⟩
    obtain ⟨l, rfl⟩ := w192181 ha
    have k : ∀ z : ℤ, ‖(z : ℝ)‖ < 1 → (z : ℝ) = 0 := fun z hz => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at hz
      exact_mod_cast Int.abs_lt_one_iff.1 hz
    simp only [Set.mem_singleton_iff, Subtype.ext_iff, Set.mem_preimage, Function.comp,
      mem_ball_zero_iff]
    change A _ = 0 ↔ ‖A.symm (A _)‖ < 1
    rw [A.symm_apply_apply, A.map_eq_zero_iff]
    exact ⟨fun e => by simp [e], fun e => Prod.ext
      (funext fun i => k _ (((norm_le_pi_norm (w502884 l).1 i).trans (norm_fst_le _)).trans_lt e))
      (funext fun i => k _ (((norm_le_pi_norm (w502884 l).2 i).trans (norm_snd_le _)).trans_lt e))⟩
  · obtain ⟨f, w085608, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 c)
    have := w157043 (N := f ∘ₗ A.toLinearEquiv.toLinearMap) fun l =>
      hf (Submodule.subset_span ⟨_, AddSubgroup.subset_closure ⟨l, rfl⟩, rfl⟩)
    exact w085608 (LinearMap.ext fun z => by simpa using LinearMap.congr_fun this (A.symm z))

theorem w193117 (h : w421579 Ω) {l : V (Fin g)} (hl : l ∈ w433119 g) : ∃ c : (Fin g → ℂ) → ℂ, Continuous c ∧
    ∀ z, w619250 4 Ω (z + w443008 Ω l) = c z • w619250 4 Ω z := by
  obtain ⟨l, rfl⟩ := w192181 hl
  obtain ⟨P, hP⟩ := h.w867373
  refine ⟨fun z => (ex (((4 : ℕ) : ℂ) ^ 2 * (w040329 (P.symm z + w502884 l).1 ⬝ᵥ P (P.symm z + w502884 l))))⁻¹ *
    (ex (((4 : ℕ) : ℂ) ^ 2 * sym (P.symm z) (w502884 l)) *
      ex (((4 : ℕ) : ℂ) ^ 2 * (w040329 (P.symm z).1 ⬝ᵥ P (P.symm z)))), ?_, fun z => ?_⟩
  · have := w617999.continuous
    refine Continuous.mul (Continuous.inv₀ ?_ fun _ => w384488 _) ?_ <;>
      simp only [sym, w040329, dotProduct] <;> fun_prop
  · obtain ⟨a, rfl⟩ := P.surjective z
    have := h.w520184 (m := 4) (by decide) a l
    rw [h.w176660, h.w176660, ← hP, map_add] at this
    simp only [P.symm_apply_apply]
    rw [mul_smul, mul_smul, ← this, ← hP, map_add, inv_smul_smul₀ (w384488 _)]

theorem w697240 {T J : Type} [AddCommGroup T] {x : T → J → ℂ} (h : w462184 2 x) (σ : RingAut ℂ) :
    w462184 2 fun a i => σ (x a i) := by
  refine ⟨fun a e => h.ne a (funext fun i => by simpa using congrFun e i), fun i i' l => ?_⟩
  obtain ⟨P, h1, h2⟩ := h.law i i' l
  refine ⟨P.map σ, fun d hd => h1 fun c => hd (by rw [MvPolynomial.coeff_map, c, map_zero]),
    fun a b => ?_⟩
  rw [← map_prod, ← map_mul, ← map_mul, ← h2, ← MvPolynomial.eval₂_eq_eval_map]
  refine Eq.trans ?_ (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ P).symm
  congr 1
  funext s
  cases s <;> rfl

end w239205.T
