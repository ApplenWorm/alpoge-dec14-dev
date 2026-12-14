import P.M33156
import P.M04040

noncomputable section
namespace w439130.v819083.w842224
open w351061 NumberField Height MvPolynomial w439130.V.w618655
open w439130.V.v992012 (w560558 w632995 w984113
  w751256)
open Fintype (card)

section w410055

theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem w390746 {σ : Type} (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (hs : P.support ⊆ s) :
    ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset hs fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem w900371 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [w390746 (P - Q) (support_sub σ P Q),
    w390746 P Finset.subset_union_left, w390746 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa [coeff_sub] using Int.natAbs_sub_le _ _

theorem w498248 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [w390746 (P + Q) support_add,
    w390746 P Finset.subset_union_left, w390746 Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le _ _

theorem w801087 {σ α : Type} (S : Finset α) (f : α → MvPolynomial σ ℤ) :
    ∑ a ∈ (∑ i ∈ S, f i).support, ((∑ i ∈ S, f i).coeff a).natAbs ≤
      ∑ i ∈ S, ∑ a ∈ (f i).support, ((f i).coeff a).natAbs := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (w498248 _ _).trans (Nat.add_le_add_left ih _)

theorem w858201 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    ∑ a ∈ (P * X i).support, ((P * X i).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  rw [support_mul_X, Finset.sum_map]
  simp [coeff_mul_X]

theorem w903527 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (hP : v992012 g P) : v992012 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using hP.2

theorem w817619 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 g P)
    (hQ : v992012 g Q) (i : σ) : v992012 (g + 1) (Q * X i - P) := by
  refine ⟨(totalDegree_sub _ _).trans
    (max_le ((totalDegree_mul _ _).trans ?_) (hP.1.trans (by omega))),
    (w900371 _ _).trans ?_⟩
  · rw [totalDegree_X]
    exact Nat.add_le_add_right hQ.1 1
  · rw [w858201, pow_succ]
    have := hP.2
    have := hQ.2
    omega

theorem w749643 {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (hP : v992012 g P) :
    ∑ s ∈ (w560558 g P).support, |((w560558 g P).coeff s : ℝ)| ≤ 2 ^ g := by
  classical
  have w220495 : ∀ s, ∑ a ∈ (monomial (Finsupp.single none (g - s.degree)) (P.coeff s) *
      rename some (monomial s (1 : ℤ))).support, ((monomial (Finsupp.single none (g - s.degree))
        (P.coeff s) * rename some (monomial s (1 : ℤ))).coeff a).natAbs = (P.coeff s).natAbs := by
    intro s
    rw [rename_monomial, monomial_mul_monomial, mul_one]
    by_cases hc : P.coeff s = 0
    · simp [hc]
    · simp [support_monomial, hc]
  have w083233 : ∑ s ∈ (w560558 g P).support, ((w560558 g P).coeff s).natAbs ≤
      2 ^ g := by
    refine (w801087 _ _).trans ?_
    simp only [w220495]
    exact hP.2
  calc ∑ s ∈ (w560558 g P).support, |((w560558 g P).coeff s : ℝ)|
      = ((∑ s ∈ (w560558 g P).support, ((w560558 g P).coeff s).natAbs : ℕ) :
          ℝ) := by
        push_cast [Nat.cast_sum, Nat.cast_natAbs, Int.cast_abs]
        rfl
    _ ≤ 2 ^ g := by exact_mod_cast w083233

end w410055

section Quotients

variable {σ ν κ F : Type} [Field F]

def v710062 : σ ⊕ ν → σ ⊕ (ν ⊕ κ) := Sum.map id Sum.inl

theorem w868765 : Function.Injective (v710062 : σ ⊕ ν → σ ⊕ (ν ⊕ κ)) :=
  Sum.map_injective.2 ⟨Function.injective_id, Sum.inl_injective⟩

def v973109 {α : Type} (x : σ ⊕ ν → α) (u : κ → α) : σ ⊕ (ν ⊕ κ) → α :=
  Sum.elim (x ∘ Sum.inl) (Sum.elim (x ∘ Sum.inr) u)

theorem w850605 {α : Type} (x : σ ⊕ ν → α) (u : κ → α) :
    v973109 x u ∘ v710062 = x :=
  funext fun l => by cases l <;> rfl

theorem w955525 (x : σ ⊕ ν → F) (u : κ → F) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (v973109 x u) (rename v710062 P) = aeval x P := by
  rw [aeval_rename, w850605]

theorem w739252 (x : σ ⊕ ν → F) (u : κ → F) (l : σ ⊕ ν)
    (P : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (v973109 x u) (pderiv (v710062 l) (rename v710062 P)) = aeval x (pderiv l P) := by
  rw [pderiv_rename w868765, w955525]

theorem w190277 (k : κ) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    pderiv (.inr (.inr k)) (rename (v710062 : σ ⊕ ν → σ ⊕ (ν ⊕ κ)) P) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨l, -, hl⟩ := Finset.mem_image.1 (vars_rename _ P h)
  cases l <;> simp [v710062] at hl

theorem w768872 [Fintype σ] [Fintype ν] [Fintype κ] (x : σ ⊕ ν → F) (u : κ → F)
    (v : σ ⊕ ν → F) (v' : κ → F) (P : MvPolynomial (σ ⊕ ν) ℤ) :
    ∑ l, v973109 v v' l * aeval (v973109 x u) (pderiv l (rename v710062 P)) =
      ∑ l, v l * aeval x (pderiv l P) := by
  simp only [Fintype.sum_sum_type, w190277, map_zero, mul_zero, Finset.sum_const_zero,
    add_zero]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun t _ => congrArg (v (.inl t) * ·) (w739252 x u (.inl t) P))
    (Finset.sum_congr rfl fun j _ => congrArg (v (.inr j) * ·) (w739252 x u (.inr j) P))

def w063309 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ) :
    ν ⊕ κ → MvPolynomial (σ ⊕ (ν ⊕ κ)) ℤ :=
  Sum.elim (fun i => rename v710062 (ρ i))
    fun k => rename v710062 (q k) * X (.inr (.inr k)) - rename v710062 (p k)

theorem w633123 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
    [Fintype κ] [DecidableEq κ] {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {p q : κ → MvPolynomial (σ ⊕ ν) ℤ}
    {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} {u : κ → F} {v' : σ → κ → F} (hT : v732650 ρ x v)
    (hu : ∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k))
    (hv' : ∀ s k, aeval x (q k) * v' s k =
      ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) :
    v732650 (w063309 ρ p q) (v973109 x u) fun s => v973109 (v s) (v' s) := by
  refine ⟨?_, ?_, fun s t => hT.2.2.1 s t, ?_⟩
  · rintro (i | k)
    · exact (w955525 x u _).trans (hT.1 i)
    · simp only [w063309, Sum.elim_inr, map_sub, map_mul, w955525, aeval_X]
      exact sub_eq_zero.2 (hu k).2
  · set M : Matrix (ν ⊕ κ) (ν ⊕ κ) F :=
      Matrix.of fun i j => aeval (v973109 x u) (pderiv (.inr j) (w063309 ρ p q i))
    have w206190 : M.toBlocks₁₁ = Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i)) := by
      ext i j
      exact w739252 x u (.inr j) (ρ i)
    have h12 : M.toBlocks₁₂ = 0 := by
      ext i k
      simp [M, Matrix.toBlocks₁₂, w063309, w190277]
    have w209487 : M.toBlocks₂₂ = Matrix.diagonal fun k => aeval x (q k) := by
      ext k k'
      simp [M, Matrix.toBlocks₂₂, w063309, w190277, Derivation.leibniz, pderiv_X,
        Pi.single_apply, Matrix.diagonal_apply, eq_comm]
      split_ifs <;> simp [w955525]
    rw [← Matrix.fromBlocks_toBlocks M, w206190, h12, w209487, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_diagonal]
    exact mul_ne_zero hT.2.1 (Finset.prod_ne_zero_iff.2 fun k _ => (hu k).1)
  · rintro s (i | k)
    · exact (w768872 x u (v s) (v' s) (ρ i)).trans (hT.2.2.2 s i)
    · have key : ∀ l, aeval (v973109 x u) (pderiv l (w063309 ρ p q (.inr k))) =
          aeval (v973109 x u) (pderiv l (rename v710062 (q k))) * u k +
            (if l = .inr (.inr k) then aeval x (q k) else 0) -
            aeval (v973109 x u) (pderiv l (rename v710062 (p k))) := by
        intro l
        simp only [w063309, Sum.elim_inr, map_sub, Derivation.leibniz, pderiv_X,
          Pi.single_apply, smul_eq_mul, map_add, map_mul, apply_ite (aeval (v973109 x u)), map_zero,
          mul_ite, mul_one, mul_zero, w955525, aeval_X,
          eq_comm (a := (Sum.inr (Sum.inr k) : σ ⊕ (ν ⊕ κ)))]
        split_ifs <;> simp only [v973109, Sum.elim_inr, add_zero] <;> ring
      have h := hv' s k
      simp only [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul] at h
      simp only [key, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← mul_assoc, ← Finset.sum_mul,
        w768872]
      simp only [v973109, Sum.elim_inr]
      linear_combination h

end Quotients

end w439130.v819083.w842224
