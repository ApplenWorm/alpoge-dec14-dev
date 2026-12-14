module
public import P.M94844

@[expose] public section

noncomputable section
namespace w387988.w430892.w711204
open w196361

section Combination
variable {E C K : Type} [Field E] [Field C] [Field K] [Algebra E C] [Algebra E K] [Algebra C K]
  [IsScalarTower E C K]

theorem w910200 {n : ℕ} (D : Fin n → Derivation E K K) (x : K) : (∑ i, D i) x = ∑ i, D i x := by
  have := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := E) (A := K) (M := K)) D Finset.univ) x
  simpa [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply] using this

theorem w856467 [CharZero E] {σ : Type} [Finite σ] {ξ : σ → K}
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) (u : Derivation E K K) :
    ∃ (n : ℕ) (f : Fin n → K) (u' : Fin n → Derivation E C C), ∀ ũ : Fin n → Derivation E K K,
      (∀ i c, ũ i (algebraMap C K c) = algebraMap C K (u' i c)) →
        ∀ c : C, (u - ∑ i, f i • ũ i) (algebraMap C K c) = 0 := by
  classical
  obtain ⟨n, y, hy⟩ := w671996.w741882 (C := C) hξ
  choose u' hu' using fun i => w671996.v682046 (K := C) hy.1 fun j => if i = j then (1 : C) else 0
  refine ⟨n, fun i => u (algebraMap C K (y i)), u', fun ũ w295161 c => ?_⟩
  have w215061 : ∀ s ∈ Set.range y, ((u - ∑ i, u (algebraMap C K (y i)) • ũ i).compAlgebraMap C) s = 0 := by
    rintro _ ⟨j, rfl⟩
    rw [Derivation.compAlgebraMap_apply, Derivation.sub_apply, w910200]
    simp only [Derivation.smul_apply, w295161, hu', smul_eq_mul, apply_ite (algebraMap C K), map_one, map_zero,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
  haveI := hy.isAlgebraic_field
  have := w671996.w715105 _ w215061 (Algebra.IsAlgebraic.isAlgebraic c)
  rwa [Derivation.compAlgebraMap_apply] at this

end Combination

section Descent
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ}
  {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

theorem w281518 [CharZero E] (hSp : ω.v862333) (h : ω.w402805 o ξ)
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) :
    Function.Injective (w594367 (E := E) ω o ξ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro D hD
  have hl := hSp K o ξ h (D.restrictScalars k) fun a => congrFun hD a
  refine Derivation.ext fun x => ?_
  rw [Derivation.zero_apply]
  have hx : x ∈ IntermediateField.adjoin E (Set.range ξ) := hξ ▸ IntermediateField.mem_top
  exact w671996.w715105 D (S := Set.range ξ) (by rintro _ ⟨l, rfl⟩; exact hl l)
    (isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin E (Set.range ξ)))

theorem w557187 {m : ℕ} (D : Derivation E K K) (f : Fin m → K) (ũ : Fin m → Derivation E K K)
    (ν : Derivation E K K) (s : Fin m → Derivation E K K) (w384013 : Derivation E K K) (a : Fin ω.g)
    (ha : ∀ i, D (w594367 ω o ξ (ũ i) a) = w594367 ω o ξ (s i) a)
    (hν : D (w594367 ω o ξ ν a) = w594367 ω o ξ w384013 a) :
    D (w594367 ω o ξ (∑ i, f i • ũ i + ν) a) =
      w594367 ω o ξ (∑ i, D (f i) • ũ i + ∑ i, f i • s i + w384013) a := by
  simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Derivation.leibniz, ha, hν, Finset.sum_add_distrib]
  simp only [mul_comm]
  ring

variable [CharZero E] {C : IntermediateField E K}
  (hN : ∀ D : Derivation E K K, w243684 (w594367 (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0)
  {p : ℕ} {lam : Fin p → Fin ω.g → E}
  (w605702 : ∀ t : Fin ω.g → K, (∀ i, ∑ a, lam i a • t a = 0) →
    ∃ D, w243684 (w594367 (E := E) ω o ξ) D ∧ w594367 ω o ξ D = t)
  {w' : Derivation E C C → Fin p → C} {n : ℕ} (hn : 0 < n)
  (hrel : ∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
    ∀ i, algebraMap C K (w' D' i) = n • ∑ a, lam i a • ω.v080867 a o ξ D)
include hN

theorem w931809 {D : Derivation E K K} {D' : Derivation E C C}
    (hD : ∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) (hst : w243684 (w594367 (E := E) ω o ξ) D) :
    D' = 0 := by
  refine Derivation.ext fun f => ?_
  rw [Derivation.zero_apply]
  apply (algebraMap C K).injective
  rw [← hD, map_zero]
  exact (hN D).1 hst _ f.2

include w605702 hn hrel

theorem w116743 (hSp : ω.v862333) (h : ω.w402805 o ξ)
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) {D' : Derivation E C C} (hw : w' D' = 0) : D' = 0 := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  obtain ⟨D, hD⟩ := w671996.w924966 (K := K) D'
  have h0 : ∀ i, ∑ a, lam i a • ω.v080867 a o ξ D = 0 := fun i => by
    have := hrel D D' hD i
    rw [hw, Pi.zero_apply, map_zero] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (Nat.pos_iff_ne_zero.1 hn)
  obtain ⟨w109557, hD0, w717105⟩ := w605702 _ h0
  have : w109557 = D := w281518 hSp h hξ (w717105.trans rfl)
  subst this
  exact w931809 hN hD hD0

theorem w585561 (hSp : ω.v862333) (hC : ω.v556251) (h : ω.w402805 o ξ)
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) {D' : Derivation E C C} (hst : w243684 w' D') :
    D' = 0 := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  obtain ⟨D, hD⟩ := w671996.w924966 (K := K) D'
  refine w931809 hN hD fun u => ?_
  obtain ⟨m, f, u', w554030⟩ := w856467 (C := C) hξ u
  choose ũ w295161 using fun i => w671996.w924966 (K := K) (u' i)
  have hν := w554030 ũ w295161
  have w359384 : w243684 (w594367 (E := E) ω o ξ) (u - ∑ i, f i • ũ i) :=
    (hN _).2 fun x hx => hν ⟨x, hx⟩
  have hs : ∀ i, ∃ s : Derivation E K K, (fun a => D (w594367 ω o ξ (ũ i) a)) = w594367 ω o ξ s := by
    intro i
    obtain ⟨s', hs'⟩ := hst (u' i)
    obtain ⟨s, hs⟩ := w671996.w924966 (K := K) s'
    have hδ : ∀ l, ∑ a, lam l a • (D (ω.v080867 a o ξ (ũ i)) - ω.v080867 a o ξ s) = 0 := by
      intro l
      have h1 := hrel (ũ i) (u' i) (w295161 i) l
      have h2 := hrel s s' hs l
      have h3 : D (algebraMap C K (w' (u' i) l)) = algebraMap C K (w' s' l) := by
        rw [hD, ← congrFun hs' l]
      rw [h1, h2, map_nsmul, map_sum] at h3
      simp only [Derivation.map_smul] at h3
      rw [← sub_eq_zero, ← smul_sub, ← Finset.sum_sub_distrib] at h3
      simp only [← smul_sub] at h3
      exact (smul_eq_zero.1 h3).resolve_left (Nat.pos_iff_ne_zero.1 hn)
    obtain ⟨d, -, hde⟩ := w605702 _ hδ
    refine ⟨s + d, funext fun a => ?_⟩
    rw [map_add, Pi.add_apply, hde, w477108, w477108]
    ring
  choose s hs using hs
  obtain ⟨w384013, w109850⟩ := (w101723 hC h).1 w359384 D
  have hu : u = ∑ i, f i • ũ i + (u - ∑ i, f i • ũ i) := (add_sub_cancel _ _).symm
  refine ⟨∑ i, D (f i) • ũ i + ∑ i, f i • s i + w384013, funext fun a => ?_⟩
  have ha : ∀ i, D (w594367 ω o ξ (ũ i) a) = w594367 ω o ξ (s i) a := fun i => congrFun (hs i) a
  have w630996 := congrFun w109850 a
  conv_lhs => rw [hu]
  exact w557187 D f ũ _ s w384013 a ha w630996

end Descent

end w387988.w430892.w711204
