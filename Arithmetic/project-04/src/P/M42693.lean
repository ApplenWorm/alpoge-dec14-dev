import P.M82773
import P.M37481
set_option autoImplicit false
set_option maxSynthPendingDepth 3


namespace w955610
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

structure w436027 (S : w911996 w687479) (Ω : Type) [Field Ω] [Algebra w687479 Ω] where
  w : ℕ → S.ι → Ω
  on : ∀ u, S.w662836 (w u)
  app : ∀ u, S.v987712 (w (u + 1)) = w u
  hom : ∀ u, Hom (w001567 w687479 (w u))
  alg : Algebra.IsAlgebraic (S.w397363 (w 0)) Ω
  Z : Finset Ω
  w986816 : ∀ z ∈ Z, IsAlgebraic (adjoin w687479 (v343061 (w 0))) z
  t : ℕ
  w162176 : 0 < t
  trdeg : v159054 w687479 (v343061 (w 0)) = t
  null : ∀ (e : ℕ) (P : S.R), P.IsHomogeneous e → P ∉ S.I → w418408 {u | aeval (w u) P = 0}
  s : ℕ → Fin (t + 1) → Ω
  w973594 : ∀ u a, s u a ∈ Submodule.span w687479 (Set.range (w u))
  w293828 : ∀ u i, IsIntegral (Algebra.adjoin w687479 (Set.range (s u))) (w u i)
  D : ℕ → Fin (t + 1) → Derivation w687479 Ω Ω
  dual : ∀ u a b, D u a (s u b) = if a = b then 1 else 0

namespace w436027
variable {S : w911996 w687479} {Ω : Type} [Field Ω] [Algebra w687479 Ω] (T : w436027 S Ω)
def Φ (u : ℕ) : IntermediateField w687479 Ω := adjoin w687479 (v343061 (T.w u) ∪ T.Z)
def w284578 (u : ℕ) : IntermediateField w687479 Ω := adjoin w687479 (Set.range (T.w u) ∪ T.Z)
def w830580 (u : ℕ) (g : Ω) (m : ℤ) : Prop := g / T.s u 0 ^ m ∈ T.Φ u
def Int (u : ℕ) (g : Ω) : Prop := IsIntegral (Algebra.adjoin w687479 (Set.range (T.s u))) g
def A (u n : ℕ) : Submodule w687479 Ω := Submodule.span w687479 {x | ∃ L : List (List (Fin (T.t + 1)) × Ω × ℤ),
  (∀ p ∈ L, T.Int u p.2.1 ∧ T.w830580 u p.2.1 p.2.2) ∧ (L.map fun p => p.1.length).sum ≤ n ∧
    (L.map fun p => p.2.2 - (p.1.length : ℤ)).sum = (n : ℤ) ∧ x = (L.map fun p => w107538 (T.D u) p.1 p.2.1).prod}
def v405171 (u β : ℕ) : Prop := ∃ c, ∀ n (a : (Fin T.t →₀ ℕ) →₀ Ω), (∀ α ∈ a.support, α.degree + c ≤ β * n) →
  (∀ g ∈ T.A u n, (a.sum fun α r => r * w107538 (fun i => T.D u i.succ) α.toMultiset.toList g) = 0) → a = 0
structure w261951 (s : Set ℕ) (E : ℕ → IntermediateField w687479 Ω) (m β : ℕ) : Prop where
  w865349 : ¬ w418408 s
  pos : 0 < m
  le : ∀ u ∈ s, E u ≤ T.Φ u
  tr : ∀ u ∈ s, v159054 (E u) (v343061 (T.w u)) = m
  closed : ∀ u ∈ s, ∀ a ∈ T.Φ u, IsAlgebraic (E u) a → a ∈ E u
  rank : ∀ u ∈ s, ∀ n, Module.rank (E u) (Submodule.span (E u) (T.A u n : Set Ω)) ≤ ((β * n + m).choose m : ℕ)
  mono : ∀ b, w418408 {u | u ∈ s ∧ u + b ∈ s ∧ ¬ E u ≤ E (u + b)}

theorem w648720 {ι : Type} [Fintype ι] (P : MvPolynomial ι w687479) (d : ℕ)
    (hP : P.IsHomogeneous d) (y : ι → Ω) (c : Ω) (hc : c ≠ 0) :
    aeval (fun i => y i / c) P * c ^ d = aeval y P := by
  rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, coe_eval₂Hom, coe_eval₂Hom, eval₂_eq', eval₂_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have w795580 : ∑ i, m i = d := by
    have := hP (mem_support_iff.mp hm)
    have h2 : m.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact this
    rw [← h2, Finsupp.degree_eq_sum]
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  field_simp

theorem w976797 {ι : Type} (E : IntermediateField w687479 Ω)
    (P : MvPolynomial ι w687479) (y : ι → Ω) (hy : ∀ i, y i ∈ E) : aeval y P ∈ E := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact E.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact E.mul_mem hp (hy i)

theorem w338286 (u : ℕ) : T.Φ u ≤ T.Φ (u + 1) := by
  unfold Φ
  rw [adjoin_le_iff]
  rintro a (⟨i, j, rfl⟩ | ha)
  · set y := T.w (u + 1) with hy
    have hw : ∀ l, T.w u l = aeval y (S.F l) := fun l => by rw [← T.app u]; rfl
    by_cases hj : T.w u j = 0
    · rw [hj, _root_.div_zero]; exact zero_mem _
    obtain ⟨k, hk⟩ : ∃ k, y k ≠ 0 := by
      by_contra h
      push Not at h
      apply hj
      rw [hw j, show y = 0 from funext h, aeval_zero]
      have := (S.w169362 j).coeff_eq_zero (d := 0) (by have := S.two_le; simp; omega)
      rw [constantCoeff, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at *
      simp [this]
    have hmem : ∀ l, (fun l => y l / y k) l ∈ adjoin w687479 (v343061 y ∪ T.Z) :=
      fun l => subset_adjoin _ _ (Or.inl ⟨l, k, rfl⟩)
    rw [hw i, hw j, ← w648720 (S.F i) S.d (S.w169362 i) y (y k) hk,
      ← w648720 (S.F j) S.d (S.w169362 j) y (y k) hk,
      _root_.mul_div_mul_right _ _ (_root_.pow_ne_zero _ hk)]
    exact div_mem (w976797 _ _ _ hmem) (w976797 _ _ _ hmem)
  · exact subset_adjoin _ _ (Or.inr ha)

theorem w476183 (u : ℕ) : T.w284578 u ≤ T.w284578 (u + 1) := by
  unfold w284578
  rw [adjoin_le_iff]
  rintro a (⟨i, rfl⟩ | ha)
  · have hw : T.w u i = aeval (T.w (u + 1)) (S.F i) := by rw [← T.app u]; rfl
    rw [hw]
    exact w976797 _ _ _ fun l => subset_adjoin _           _ (Or.inl ⟨l, rfl⟩)
  · exact subset_adjoin _ _ (Or.inr ha)

theorem w298112 {u u' : ℕ} (h : u ≤ u') : T.Φ u ≤ T.Φ u' :=
  Nat.le_induction le_rfl (fun n _ ih => ih.trans (T.w338286 n)) u' h
theorem w493760 {u u' : ℕ} (h : u ≤ u') : T.w284578 u ≤ T.w284578 u' :=
  Nat.le_induction le_rfl (fun n _ ih => ih.trans (T.w476183 n)) u' h
theorem w243623 (u : ℕ) : T.Φ u ≤ T.w284578 u := by
  unfold Φ w284578
  rw [adjoin_le_iff]
  rintro a (⟨i, j, rfl⟩ | ha)
  · exact div_mem (subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)) (subset_adjoin _ _ (Or.inl ⟨j, rfl⟩))
  · exact subset_adjoin _ _ (Or.inr ha)
theorem w250482 (u a) : T.s u a ∈ T.w284578 u := by
  have h : Submodule.span w687479 (Set.range (T.w u)) ≤ (T.w284578 u).toSubalgebra.toSubmodule := by
    rw [Submodule.span_le]
    rintro x ⟨i, rfl⟩
    exact subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
  exact h (T.w973594 u a)
def w785456 (u : ℕ) (a : Fin (T.t + 1)) : T.w284578 u := ⟨T.s u a, T.w250482 u a⟩
def w841992 (u : ℕ) (v : w877358 w687479 (T.w284578 u)) : Prop := w764325 (T.w785456 u) v ∧ ∃ a : T.w284578 u, (a : Ω) ∈ T.Φ u ∧ v.v121985 a ≠ 0
def w767388 (u J e₀ θ : ℕ) (v : w877358 w687479 (T.w284578 u)) : Prop := T.w841992 u v ∧
  (∀ n (g : T.w284578 u), (g : Ω) ∈ T.A u n → v.w961495 g (-(θ * n : ℕ))) ∧
  ∃ (s : Finset (w877358 w687479 (T.w284578 (u + J)))) (e f : w877358 w687479 (T.w284578 (u + J)) → ℕ),
    (∀ w ∈ s, w070328 (inclusion (T.w493760 (Nat.le_add_right u J))) w v (e w) ∧ 2 ≤ e w ∧ e w ≤ e₀ ∧
      ∃ ψ : v949032 v →ₐ[w687479] v949032 w, (∀ a, ψ (v040221 v a) = v040221 w (inclusion (T.w493760 (Nat.le_add_right u J)) a)) ∧
        v857391 ψ = f w) ∧ (T.w284578 u).relfinrank (T.w284578 (u + J)) ≤ e₀ * ∑ w ∈ s, e w * f w
def w922525 (c : ℕ) : Prop := ∀ (u n q : ℕ) (a : Finset Ω) (g : Ω) (m : ℤ), (∀ x ∈ a, x ∈ T.A u n) → 0 < n → 0 < q → g ≠ 0 →
  T.w830580 u g m → ¬ ∀ O : ValuationSubring Ω, Over w687479 O →
    O.valuation g * w874281 O (T.s u) ^ (c * n * q) ≤ a.sup O.valuation ^ q
end w436027

end
end w955610
