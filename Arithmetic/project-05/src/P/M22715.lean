module
public import P.M62515
public import P.M43385
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import P.M56140
import P.M71365

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

namespace w618655
open w439130.V.w618655

variable {r : ℕ} {B : Finset (Fin (r + 1))}

private lemma w948934 {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    (x : ι → K) (d : Derivation ℚ K K) (q : MvPolynomial ι ℤ) :
    d (aeval x q) = ∑ i, d (x i) * aeval x (pderiv i q) := by
  simpa only [aeval_map_algebraMap, pderiv_map] using
    w936188 (k := ℚ) x d (map (algebraMap ℤ ℚ) q)

open Matrix in
theorem w464136 {G : ℕ → ℕ} (hG : w767388 G) {g : ℕ} {k : Type} [Field k]
    [NumberField k] {θ : k} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : w352902 ρ) (w270241 : w605312 g θ ρ ω) {qs : MvPolynomial (Option (Fin (r + 1))) ℤ}
    {e : ℕ} {F : Type} [Field F] [Algebra k F] {z : Fin (r + 1) → F} {o : Fin (r + 1)}
    {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀) (w473844 : w870827 G θ ρ μ qs e z o B m₀) :
    ∃ (σ ν : Type) (_ : Fintype σ) (_ : DecidableEq σ) (_ : Fintype ν) (_ : DecidableEq ν)
      (ρ' : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → F) (v' : σ → σ ⊕ ν → F)
      (eq : w421540 r B ≃ σ ⊕ ν) (τ : Fin w473844.Z.n ≃ σ),
      Fintype.card (σ ⊕ ν) ≤ w473844.m ∧ (∀ i, v992012 w473844.m (ρ' i)) ∧ v732650 ρ' x' v' ∧
      (∀ i, x' (eq i) = w034303 θ qs e z o i) ∧ ¬ w536890 (w441508 G w473844.m) (x' ∘ Sum.inl) ∧
      ∀ φ : w439130.V.v294081 w473844.Z.K F, (∀ i, w473844.w i ∈ φ.A ∧ φ.val (w473844.w i) = w034303 θ qs e z o i) →
        (∀ j i, w473844.Z.D j (w473844.w i) ∈ φ.A) → ∀ I : Fin w473844.Z.n → w421540 r B,
          w105166 w473844.Z w473844.w φ I = w015344 x' v' (fun s => eq (I (τ.symm s))) := by
  set ζ : w421540 r B → F := w034303 θ qs e z o
  let σ := {c // c ∈ w473844.T}
  let ν := {c // c ∉ w473844.T}
  let eq : w421540 r B ≃ σ ⊕ ν := (Equiv.sumCompl (· ∈ w473844.T)).symm
  let ρ' : ν → MvPolynomial (σ ⊕ ν) ℤ := fun i => rename eq (w473844.w528699 i.1)
  let x' : σ ⊕ ν → F := fun l => ζ (eq.symm l)
  have hx' : ∀ c, x' (eq c) = ζ c := fun c => by simp [x']
  have w479008 : x' ∘ eq = ζ := funext hx'
  have hA : ∀ i c, aeval x' (pderiv (eq c) (ρ' i)) = aeval ζ (pderiv c (w473844.w528699 i.1)) := by
    intro i c
    simp only [ρ']
    rw [pderiv_rename eq.injective, aeval_rename, w479008]
  have w579418 : ∀ i, aeval x' (ρ' i) = 0 := by
    intro i
    simp only [ρ']
    rw [aeval_rename, w479008]
    exact w473844.etale.1 i.1 i.2
  have huniq : ∀ y : σ ⊕ ν → F, (∀ t, y (.inl t) = 0) →
      (∀ i, ∑ l, y l * aeval x' (pderiv l (ρ' i)) = 0) → y = 0 := by
    intro y hy hsum
    have hY := w473844.etale.2 (y ∘ eq) (fun l hl => by
        simp only [Function.comp_apply, eq, Equiv.sumCompl_symm_apply_of_pos hl]
        exact hy _) (fun i hi => by
        have h := hsum ⟨i, hi⟩
        rw [← eq.sum_comp] at h
        simpa only [Function.comp_apply, hA] using h)
    funext l
    simpa using congrFun hY (eq.symm l)
  let M : Matrix ν ν F := Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ' i))
  have w557112 : M.det ≠ 0 := by
    intro h
    obtain ⟨v, w961853, w975856⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    refine w961853 (funext fun j => ?_)
    have h0 := huniq (Sum.elim 0 v) (fun t => rfl) (fun i => by
      rw [Fintype.sum_sum_type]
      have := congrFun w975856 i
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply] at this
      simpa [mul_comm] using this)
    simpa using congrFun h0 (.inr j)
  let v' : σ → σ ⊕ ν → F := fun s =>
    Sum.elim (fun t => if s = t then 1 else 0)
      (M.det⁻¹ • M.cramer fun i => -aeval x' (pderiv (.inl s) (ρ' i)))
  have htan : v732650 ρ' x' v' := by
    refine ⟨w579418, w557112, fun s t => rfl, fun s i => ?_⟩
    have w317217 : M *ᵥ (M.det⁻¹ • M.cramer fun i => -aeval x' (pderiv (.inl s) (ρ' i))) =
        fun i => -aeval x' (pderiv (.inl s) (ρ' i)) := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ w557112]
    have w050337 := congrFun w317217 i
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply] at w050337
    rw [Fintype.sum_sum_type]
    simp only [v', Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    have hcomm : ∀ a b : ν → F, ∑ j, a j * b j = ∑ j, b j * a j := fun a b =>
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hcomm, w050337]
    ring
  refine ⟨σ, ν, inferInstance, inferInstance, inferInstance, inferInstance, ρ', x', v', eq,
    w473844.free, ?_, ?_, htan, hx', ?_, ?_⟩
  · rw [← Fintype.card_congr eq]
    exact (w807436 hG w270241.w849612).trans (hm₀.trans w473844.w400744)
  · exact fun i => (w473844.bounded i.1 i.2).rename _
  · exact w473844.w958032
  intro φ hφ hD I
  have w329082 : ζ = fun c => φ.val (w473844.w c) := funext fun c => (hφ c).2.symm
  have hy : ∀ j, (fun l => φ.val (w473844.Z.D j (w473844.w (eq.symm l)))) = v' (w473844.free j) := by
    intro j
    refine sub_eq_zero.mp (huniq _ (fun t => ?_) (fun i => ?_))
    · have hd := w473844.dual j (w473844.free.symm t)
      rw [Equiv.apply_symm_apply] at hd
      change φ.val (w473844.Z.D j (w473844.w t.1)) - (if w473844.free j = t then 1 else 0) = 0
      rw [hd]
      by_cases hj : j = w473844.free.symm t
      · subst hj
        simp [φ.v511997]
      · have hj' : w473844.free j ≠ t := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
        simp [hj, hj', φ.v767216]
    · have hw : ∀ c, w473844.w c ∈ φ.A := fun c => (hφ c).1
      have hmem : ∀ c, aeval w473844.w (pderiv c (w473844.w528699 i.1)) ∈ φ.A := fun c =>
        (w459132.w921950 φ w473844.w hw _).1
      have w220495 : ∀ c, φ.val (w473844.Z.D j (w473844.w c)) *
          aeval (fun c => φ.val (w473844.w c)) (pderiv c (w473844.w528699 i.1)) =
          φ.val (w473844.Z.D j (w473844.w c) * aeval w473844.w (pderiv c (w473844.w528699 i.1))) := fun c => by
        rw [φ.v939105 (hD j c) (hmem c), (w459132.w921950 φ w473844.w hw _).2]
      have hfst : ∑ l, φ.val (w473844.Z.D j (w473844.w (eq.symm l))) * aeval x' (pderiv l (ρ' i)) = 0 := by
        rw [← eq.sum_comp]
        simp only [Equiv.symm_apply_apply, hA, w329082, w220495]
        rw [← (w459132.v082918 φ Finset.univ _ fun c => mul_mem (hD j c) (hmem c)).2,
          ← w948934, w473844.rel i.1 i.2, map_zero, φ.v767216]
      rw [← htan.2.2.2 (w473844.free j) i] at hfst
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hfst, htan.2.2.2 (w473844.free j) i,
        sub_self]
  rw [w105166, w015344, ← Matrix.det_submatrix_equiv_self w473844.free.symm]
  congr 1
  ext s t
  simp only [Matrix.submatrix_apply, Matrix.of_apply]
  have w573381 := congrFun (hy (w473844.free.symm s)) (eq (I (w473844.free.symm t)))
  rw [Equiv.apply_symm_apply] at w573381
  rw [← w573381, hx', w329082, Equiv.symm_apply_apply]

end w618655

end w387988.w607049
