import Mathlib
import P.M17692
import P.M80857
set_option autoImplicit false

noncomputable section

namespace w810138.w231670

open Matrix Complex

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E}

private theorem w511220 {ι : Type*} (u : Finset ι) {f : ι → E → ℂ}
    (hf : ∀ i ∈ u, DifferentiableOn ℂ (f i) s) :
    DifferentiableOn ℂ (fun x => ∏ i ∈ u, f i x) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem w764602 {M : E → Matrix n n ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun x => M x i j) s) :
    DifferentiableOn ℂ (fun x => (M x).det) s := by
  simp_rw [det_apply']
  exact DifferentiableOn.fun_sum fun σ _ =>
    (differentiableOn_const _).mul (w511220 _ fun i _ => hM _ _)

omit [DecidableEq n] in
private theorem w905711 {M N : E → Matrix n n ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun x => M x i j) s)
    (hN : ∀ i j, DifferentiableOn ℂ (fun x => N x i j) s) (i j : n) :
    DifferentiableOn ℂ (fun x => (M x * N x) i j) s := by
  simp_rw [mul_apply]
  exact DifferentiableOn.fun_sum fun l _ => (hM i l).mul (hN l j)

private theorem w143866 {M : E → Matrix n n ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun x => M x i j) s) (hd : ∀ x ∈ s, (M x).det ≠ 0)
    (i j : n) : DifferentiableOn ℂ (fun x => (M x)⁻¹ i j) s := by
  have hinv : ∀ x, (M x)⁻¹ i j = ((M x).det)⁻¹ * ((M x).updateRow j (Pi.single i 1)).det := by
    intro x
    rw [Matrix.inv_def, Matrix.smul_apply, adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]
  simp_rw [hinv]
  refine ((w764602 hM).inv hd).mul (w764602 fun a b => ?_)
  by_cases hab : a = j
  · simp [updateRow_apply, hab]
  · simpa [updateRow_apply, hab] using hM a b

end Calculus

variable {g : ℕ}

private theorem w633697 (P Q : w300491 g) (S : Set (Fin g → Fin g → ℂ))
    (i j : Fin g) : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => (P * of τ + Q) i j) S := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply]
  exact Differentiable.differentiableOn (by fun_prop)

section Action

variable (hL : v972529)
include hL

private theorem w893910 (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) : v089970 γ.1 τ ∈ w499241 g := by
  rw [(hL g).1]
  exact (((hL g).2.2.2 _ ((hL g).2.1 γ).1).2 τ hτ).1

private theorem w963817 (δ γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 (δ * γ).1 τ = v089970 δ.1 (v089970 γ.1 τ) := by
  have hm : v886128 (δ * γ).1 = v886128 δ.1 * v886128 γ.1 := by
    simpa [v886128] using Matrix.map_mul (f := Int.castRingHom ℚ) (L := δ.1) (M := γ.1)
  simp only [(hL g).1]
  rw [hm]
  exact (((hL g).2.2.2 _ ((hL g).2.1 γ).1).2 τ hτ).2.2 _ ((hL g).2.1 δ).1

private theorem w698875 (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) : (den γ.1 τ).det ≠ 0 :=
  (((hL g).2.1 γ).2 τ hτ).1

private theorem v481606 (δ γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    den (δ * γ).1 τ = den δ.1 (v089970 γ.1 τ) * den γ.1 τ :=
  (((hL g).2.1 γ).2 τ hτ).2 δ

end Action

private def v960169 (k : ℕ) (h : w300491 g → ℂ) (γ : w467740 g) (τ : w300491 g) : ℂ :=
  h (v089970 γ.1 τ) / (den γ.1 τ).det ^ k

section w771883

variable (hL : v972529) {k : ℕ} {h : w300491 g → ℂ}
include hL

private theorem w871239 (γ δ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v960169 k h γ (v089970 δ.1 τ) = (den δ.1 τ).det ^ k * v960169 k h (γ * δ) τ := by
  have h₁ := w698875 hL δ hτ
  have h₂ := w698875 hL γ (w893910 hL δ hτ)
  rw [v960169, v960169, w963817 hL γ δ hτ, v481606 hL γ δ hτ, det_mul, mul_pow]
  field_simp

private theorem w326824 {Γ' : Subgroup (w467740 g)} (hh : w232148 Γ' k h) {η : w467740 g} (hη : η ∈ Γ')
    (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) : v960169 k h (η * γ) τ = v960169 k h γ τ := by
  have h₁ := w698875 hL γ hτ
  have h₂ := w698875 hL η (w893910 hL γ hτ)
  rw [v960169, v960169, w963817 hL η γ hτ, hh.inv η hη _ (w893910 hL γ hτ), v481606 hL η γ hτ,
    det_mul, mul_pow]
  field_simp

private theorem w119121 {γ : w467740 g} {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v960169 k h γ τ = 0 ↔ h (v089970 γ.1 τ) = 0 := by
  simp [v960169, w698875 hL γ hτ]

private theorem w286324 {Γ' : Subgroup (w467740 g)} (hh : w232148 Γ' k h) (γ : w467740 g) :
    DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => v960169 k h γ (of τ))
      {τ | of τ ∈ w499241 g} := by
  have hd : ∀ τ ∈ {τ : Fin g → Fin g → ℂ | of τ ∈ w499241 g}, (den γ.1 (of τ)).det ≠ 0 :=
    fun τ hτ => w698875 hL γ hτ
  have hden : ∀ i j, DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => den γ.1 (of τ) i j)
      {τ | of τ ∈ w499241 g} := fun i j => w633697 _ _ _ i j
  have hact : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => fun i j => v089970 γ.1 (of τ) i j)
      {τ | of τ ∈ w499241 g} := by
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
    exact w905711 (fun a b => w633697 _ _ _ a b)
      (w143866 hden hd) i j
  have hcomp : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => h (v089970 γ.1 (of τ)))
      {τ | of τ ∈ w499241 g} :=
    hh.holo.comp hact fun τ hτ => w893910 hL γ hτ
  have w462571 : DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => (den γ.1 (of τ)).det ^ k)
      {τ | of τ ∈ w499241 g} := (w764602 hden).pow k
  simp_rw [v960169, div_eq_mul_inv]
  exact hcomp.mul (w462571.inv fun τ hτ => pow_ne_zero _ (hd τ hτ))

private theorem w934068 {Γ' : Subgroup (w467740 g)} (hh : w232148 Γ' k h) (γ γ₀ : w467740 g) {c : ℝ}
    (hc : 0 < c) : ∃ C : ℝ, ∀ τ ∈ w499241 g,
      (τ.map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef →
        ‖v960169 k h γ (v089970 γ₀.1 τ)‖ ≤ C * ‖(den γ₀.1 τ).det‖ ^ k := by
  obtain ⟨C, hC⟩ := hh.bdd (γ * γ₀) c hc
  refine ⟨C, fun τ hτ hy => ?_⟩
  have h₁ := hC τ hτ hy
  rw [v481606 hL γ γ₀ hτ, det_mul, norm_mul, mul_pow, w963817 hL γ γ₀ hτ] at h₁
  have hpos : 0 < ‖(den γ.1 (v089970 γ₀.1 τ)).det‖ ^ k :=
    pow_pos (norm_pos_iff.2 (w698875 hL γ (w893910 hL γ₀ hτ))) k
  rw [v960169, norm_div, norm_pow, div_le_iff₀ hpos]
  linarith

end w771883

end w810138.w231670

open w810138 w810138.w231670 Complex in
theorem w810138.w231670.w316260 : w810138.v972529 → w810138.w902830 := by
  intro hL g Γ Γ' k h hfin hh
  classical
  have := hfin
  let _ : Fintype (Γ ⧸ Γ'.subgroupOf Γ) := Fintype.ofFinite _
  let rep : Γ ⧸ Γ'.subgroupOf Γ → w467740 g := fun q => ((Quotient.out q : Γ) : w467740 g)⁻¹
  have key : ∀ (x : Γ) (τ : w300491 g), τ ∈ w499241 g →
      v960169 k h (rep (x : Γ ⧸ Γ'.subgroupOf Γ)) τ = v960169 k h (x : w467740 g)⁻¹ τ := by
    intro x τ hτ
    obtain ⟨η, hη⟩ := QuotientGroup.mk_out_eq_mul (Γ'.subgroupOf Γ) x
    have w018422 : ((η : Γ) : w467740 g)⁻¹ ∈ Γ' := Γ'.inv_mem (Subgroup.mem_subgroupOf.1 η.2)
    simp only [rep]
    rw [hη, Subgroup.coe_mul, mul_inv_rev]
    exact w326824 hL hh w018422 _ hτ
  refine ⟨fun τ => ∏ q, v960169 k h (rep q) τ, ⟨k * Fintype.card (Γ ⧸ Γ'.subgroupOf Γ), ?_, ?_, ?_⟩, ?_⟩
  · exact w511220 _ fun q _ => w286324 hL hh (rep q)
  · intro δ hδ τ hτ
    let d : Γ := ⟨δ, hδ⟩
    calc ∏ q, v960169 k h (rep q) (v089970 δ.1 τ)
        = ∏ q, (den δ.1 τ).det ^ k * v960169 k h (rep (d⁻¹ • q)) τ := by
          refine Finset.prod_congr rfl fun q _ => ?_
          rw [w871239 hL (rep q) δ hτ]
          have hq : d⁻¹ • q = ((d⁻¹ * Quotient.out q : Γ) : Γ ⧸ Γ'.subgroupOf Γ) := by
            conv_lhs => rw [← QuotientGroup.out_eq' q]
            exact MulAction.Quotient.smul_mk _ _ _
          rw [hq, key _ τ hτ]
          congr 2
          simp [rep, d]
      _ = (den δ.1 τ).det ^ (k * Fintype.card (Γ ⧸ Γ'.subgroupOf Γ)) *
            ∏ q, v960169 k h (rep q) τ := by
          have w063764 : ∏ q, v960169 k h (rep (d⁻¹ • q)) τ = ∏ q, v960169 k h (rep q) τ :=
            Fintype.prod_equiv (MulAction.toPerm d⁻¹) _ _ fun q => rfl
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul, w063764]
  · intro γ₀ c hc
    choose C hC using fun q => w934068 hL hh (rep q) γ₀ hc
    refine ⟨∏ q, C q, fun τ hτ hy => ?_⟩
    rw [norm_prod]
    calc ∏ q, ‖v960169 k h (rep q) (v089970 γ₀.1 τ)‖
        ≤ ∏ q, (C q * ‖(den γ₀.1 τ).det‖ ^ k) :=
          Finset.prod_le_prod₀ (fun q _ => norm_nonneg _) fun q _ => hC q τ hτ hy
      _ = (∏ q, C q) * ‖(den γ₀.1 τ).det‖ ^ (k * Fintype.card (Γ ⧸ Γ'.subgroupOf Γ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← pow_mul]
  · intro τ hτ
    simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨rep q, Γ.inv_mem (Quotient.out q).2, (w119121 hL hτ).1 hq⟩
    · rintro ⟨γ, hγ, h₀⟩
      refine ⟨(((⟨γ, hγ⟩ : Γ)⁻¹ : Γ) : Γ ⧸ Γ'.subgroupOf Γ), ?_⟩
      rw [key _ τ hτ, w119121 hL hτ]
      simpa using h₀
