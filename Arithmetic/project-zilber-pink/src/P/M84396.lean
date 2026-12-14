import P.M35156
import P.M46436

set_option autoImplicit false
noncomputable section
namespace w175273.w915989
open w581521 w892357 Matrix MvPolynomial
open w810138 (w478944 w300491)
open w810138.F (w340002 v089376 w174506)

section
variable {κ κ' ι : Type} {x y z : κ → ℂ} {x' y' : κ' → ℂ} {α : ι → κ →₀ ℕ} {N : ℕ}
theorem w909157 (h : w478944 x y) (c₀ c : κ) : y c / y c₀ = x c / x c₀ := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_div_mul_left _ _ s0
theorem w203803 (h : w478944 x y) : w478944 y x :=
  let ⟨s, s0, e⟩ := h
  ⟨s⁻¹, inv_ne_zero s0, by rw [e, inv_smul_smul₀ s0]⟩
theorem w864450 (h : w478944 x y) (h' : w478944 y z) : w478944 x z :=
  let ⟨s, s0, e⟩ := h
  let ⟨t, t0, e'⟩ := h'
  ⟨t * s, mul_ne_zero t0 s0, by rw [e', e, smul_smul]⟩
theorem w399228 (f : κ' → κ) (h : w478944 x y) : w478944 (fun i => x (f i)) fun i => y (f i) := by
  obtain ⟨s, s0, rfl⟩ := h
  exact ⟨s, s0, rfl⟩
theorem w772619 {c : κ} (h : x c ≠ 0) : w478944 (fun k => x k / x c) x := ⟨x c, h, funext fun _ => (mul_div_cancel₀ _ h).symm⟩
def w482155 (x : κ → ℂ) (x' : κ' → ℂ) (i : κ × κ') : ℂ := x i.1 * x' i.2
theorem w039350 (n : x ≠ 0) (n' : x' ≠ 0) : w482155 x x' ≠ 0 :=
  let ⟨c, h⟩ := Function.ne_iff.1 n
  let ⟨c', h'⟩ := Function.ne_iff.1 n'
  Function.ne_iff.2 ⟨(c, c'), mul_ne_zero h h'⟩
theorem w143258 (i j : κ × κ') : w482155 x x' i / w482155 x x' j = x i.1 / x j.1 * (x' i.2 / x' j.2) := mul_div_mul_comm _ _ _ _
theorem w926844 (h : w478944 x y) (h' : w478944 x' y') : w478944 (w482155 x x') (w482155 y y') := by
  obtain ⟨s, s0, rfl⟩ := h
  obtain ⟨t, t0, rfl⟩ := h'
  exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => mul_mul_mul_comm _ _ _ _⟩
theorem w523322 (n : y ≠ 0) (n' : y' ≠ 0) (h : w478944 (w482155 x x') (w482155 y y')) : w478944 x y ∧ w478944 x' y' := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  obtain ⟨c', hc'⟩ := Function.ne_iff.1 n'
  replace hc : y c ≠ 0 := hc
  replace hc' : y' c' ≠ 0 := hc'
  replace e : ∀ i j, y i * y' j = s * (x i * x' j) := fun i j => congrFun e (i, j)
  have n0 := right_ne_zero_of_mul ((e c c').symm.trans_ne (mul_ne_zero hc hc'))
  refine ⟨⟨s * x' c' / y' c', div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n0)) hc', funext fun i => ?_⟩,
    s * x c / y c, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n0)) hc, funext fun j => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hc', e]; ring
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hc, mul_comm, e]; ring
theorem w248699 (α : ι → κ →₀ ℕ) (x : κ → ℂ) (i : ι) : w228282.v454453 α x i = eval x (monomial (α i) 1) := by
  rw [eval_monomial, one_mul]; rfl
theorem w225183 (h : ∀ i, (α i).degree = N) (p : w478944 x y) : w478944 (w228282.v454453 α x) (w228282.v454453 α y) := by
  obtain ⟨s, s0, rfl⟩ := p
  exact ⟨s ^ N, pow_ne_zero _ s0, funext fun i => by
    rw [Pi.smul_apply, w248699, w248699, w228282.w145791 (isHomogeneous_monomial _ (h i))]; rfl⟩
theorem w141389 (h : ∀ i, (α i).degree = N) {K : Subfield ℂ} (x0 : x ≠ 0) (m : ∀ c₀ c, x c / x c₀ ∈ K) (i₀ i : ι) :
    w228282.v454453 α x i / w228282.v454453 α x i₀ ∈ K := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 x0
  rw [w909157 (w225183 h (w772619 hc))]
  exact div_mem (prod_mem fun k _ => pow_mem (m c k) _) (prod_mem fun k _ => pow_mem (m c k) _)
end

theorem w754098 (w303567 : w810138.F.w513889) {A κ : Type} [Fintype κ] [TopologicalSpace A] {θ : A → κ → ℂ} {W : Set A}
    (hc : ∀ i, ContinuousOn (fun T => θ T i) W) (ne : ∀ T ∈ W, θ T ≠ 0)
    (d : ∀ T ∈ W, T ∈ closure {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ w340002}) : w174506 θ w340002 W :=
  (w303567 _ _ W θ).2 w340002 W {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ w340002} (fun _ h => h.1) (fun x h => ⟨ne x h.1, h.2⟩) (by
    rintro _ ⟨k, P, -, -, rfl⟩ h T hT
    exact closure_minimal (t := {0}) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) isClosed_singleton
      ((((MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 hc) T hT).mono
        fun _ h => h.1).mem_closure_image (d T hT)))

theorem v418731 {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    ∃ c, IsAlgebraic ℚ c ∧ ∀ σ : ℂ ≃+* ℂ, σ c = c → σ a = a ∧ σ b = b := by
  have := IntermediateField.finiteDimensional_adjoin_pair ha.isIntegral hb.isIntegral
  obtain ⟨c, hc⟩ := Field.exists_primitive_element ℚ (IntermediateField.adjoin ℚ {a, b})
  refine ⟨c, (IsAlgebraic.of_finite ℚ c).algebraMap, fun σ s => ?_⟩
  have f : ∀ t ∈ IntermediateField.adjoin ℚ {c}, σ t = t := fun t h => by
    induction h using IntermediateField.adjoin_induction with
    | mem t h => exact h ▸ s
    | algebraMap q => simp
    | add _ _ _ _ u v => simp [u, v]
    | inv _ _ u => simp [u]
    | mul _ _ _ _ u v => simp [u, v]
  exact ⟨f ⟨a, IntermediateField.subset_adjoin _ _ (by simp)⟩ (hc.ge trivial),
    f ⟨b, IntermediateField.subset_adjoin _ _ (by simp)⟩ (hc.ge trivial)⟩

variable {g r M : ℕ} {𝔲 : w228282.Sub r} {B : w892357 g} {σ : ℂ ≃+* ℂ}
theorem w995024 (D : w228282.v974137 g r M 𝔲) : ∃ N, ∀ i, (D.α i).degree = N := by
  rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
  exacts [⟨0, isEmptyElim⟩, ⟨_, fun j => (D.hom j i).1⟩]
theorem w469259 (D : w228282.v974137 g r M 𝔲) {κ : Type} {θ : w295602 B.D.n ℝ → κ → ℂ} {p p' : B.P r}
    (h : v089376 (w228282.w982834 g r) (w228282.co M) σ p.1 p'.1) (h' : v089376 B.D.X θ σ p.2 p'.2) : v089376 (B.X r) (w228768 D.θ θ) σ p p' := by
  obtain ⟨N, hN⟩ := w995024 D
  refine ⟨⟨h.1, h'.1⟩, ⟨h.2.1, h'.2.1⟩, ?_⟩
  rw [show (fun i => σ (w228768 D.θ θ p i)) = w482155 (w228282.v454453 D.α fun i => σ (w228282.co M p.1 i)) fun i => σ (θ p.2 i) from
    funext fun i => by simp only [w228768, w482155, w228282.v974137.θ, w228282.v454453, map_mul, map_finsuppProd, map_pow]]
  exact w926844 (w225183 hN h.2.2) h'.2.2
theorem w105584 {p : B.P r} (h : p ∈ B.X r) : B.v687841 p ∈ B.E.X := (B.w938532.2.1 _ _).2 ⟨B.w979631.2.2.2.2.1.1 h.1.2, h.2⟩

theorem w633310 (a : w481439) (x : w037870) (y : w281848) : w823841 := fun D C M p m0 w894543 h i j => by
  refine w228282.w996827 ((a.G.f.w948529 w340002 inferInstance).2.1 _ (((x.w059456 D).1.image fun z => C.θ M z i / C.θ M z j).mono ?_))
  rintro _ ⟨σ, s, rfl⟩
  have e := C.ex M σ m0 w894543 (s _ (w228282.w556295.2 (C.base M m0 w894543).2))
  obtain ⟨p', u, m, c⟩ := e.1 p h.1
  exact ⟨p', (y.w858088 D C σ p p' u m h).1, (w909157 (e.2 p p' u m c).2.2 j i).trans (map_div₀ σ _ _).symm⟩
end w175273.w915989
