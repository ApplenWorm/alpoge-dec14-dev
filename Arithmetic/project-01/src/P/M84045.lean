import Mathlib

set_option autoImplicit false
noncomputable section
namespace w803620.w826208
open IntermediateField Set Cardinal MvPolynomial
variable {k K A L L' Ω₀ Ω σ ι : Type} [Field k] [Field K] [Field A] [Field L] [Field L'] [Field Ω₀] [Field Ω]

theorem v072991 [Algebra A Ω] {u : σ → Ω} (hu : AlgebraicIndependent A u) : ∃ (M : IntermediateField A Ω) (w : σ → M), M.val ∘ w = u ∧
    IsTranscendenceBasis A w ∧ ∀ a, ¬ AlgebraicIndependent A (fun o : Option σ => o.elim a u) → a ∈ M := by
  have m : ∀ a, a ∈ (algebraicClosure (adjoin A (range u)) Ω).restrictScalars A ↔ ¬ AlgebraicIndependent A (fun o : Option σ => o.elim a u) := fun a => by
    rw [hu.option_iff_transcendental, Transcendental, not_not, ← isAlgebraic_adjoin_iff]
    exact mem_algebraicClosure_iff
  have m0 : ∀ i, u i ∈ (algebraicClosure (adjoin A (range u)) Ω).restrictScalars A := fun i =>
    (algebraicClosure (adjoin A (range u)) Ω).algebraMap_mem ⟨u i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  generalize (algebraicClosure (adjoin A (range u)) Ω).restrictScalars A = M at m m0
  have hw : AlgebraicIndependent A fun i => (⟨u i, m0 i⟩ : M) := AlgebraicIndependent.of_comp M.val hu
  refine ⟨M, fun i => ⟨u i, m0 i⟩, rfl, hw.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a => ?_⟩, fun a => (m a).2⟩
  by_contra h
  refine (m a).1 a.2 ?_
  convert ((hw.option_iff_transcendental a).2 h).map' (f := M.val) Subtype.val_injective using 1
  funext o
  cases o <;> rfl

theorem mono [Algebra A Ω] (w : σ → Ω) : AlgebraicIndependent A w ↔ LinearIndependent A fun m : σ →₀ ℕ => m.prod fun i e => w i ^ e := by
  have e : (fun m : σ →₀ ℕ => m.prod fun i e => w i ^ e) = (aeval w : MvPolynomial σ A →ₐ[A] Ω).toLinearMap ∘ basisMonomials σ A :=
    funext fun m => by simp [aeval_monomial]
  rw [e]
  exact ⟨fun h => (basisMonomials σ A).linearIndependent.map' _ (LinearMap.ker_eq_bot.2 h),
    fun h => LinearMap.injective_of_linearIndependent (basisMonomials σ A).span_eq h⟩

theorem w730013 {J : Type} [Algebra k Ω₀] [Algebra A Ω₀] [Algebra Ω₀ Ω] (B : J → IntermediateField k Ω₀) (Y : Set J) (H : IntermediateField A Ω₀)
    (hH : ∀ c, (∀ y ∈ Y, c ∈ B y) → c ∈ H) (v : ι → Ω) (hB : ∀ y ∈ Y, ∀ s : Finset ι, LinearIndepOn (B y) v s → LinearIndepOn Ω₀ v s)
    (h : LinearIndependent H v) : LinearIndependent Ω₀ v := by
  classical
  refine linearIndependent_iff'.2 fun s => ?_
  induction s using Finset.eraseInduction with
  | H s ih =>
  intro g₀ h₀ i₀ m₀
  by_contra n₀
  obtain ⟨g, hg, g1⟩ : ∃ g : ι → Ω₀, ∑ i ∈ s, g i • v i = 0 ∧ g i₀ = 1 :=
    ⟨fun i => (g₀ i₀)⁻¹ * g₀ i, by simp only [mul_smul, ← Finset.smul_sum, h₀, smul_zero], inv_mul_cancel₀ n₀⟩
  have mem : ∀ i ∈ s, g i ∈ H := fun i hi => hH _ fun y hy => by
    obtain ⟨f, hf, i₁, m₁, n₁⟩ := not_linearIndepOn_finset_iff.1 fun l => n₀ (linearIndepOn_finset_iff.1 (hB y hy s l) g₀ h₀ i₀ m₀)
    have hf' : ∑ i ∈ s, (f i : Ω₀) • v i = 0 := hf
    have z : (f i₀ : Ω₀) - f i₀ * g i₀ = 0 := by rw [g1, mul_one, sub_self]
    have e : ∀ i ∈ s, (f i : Ω₀) - f i₀ * g i = 0 := fun i hi => by
      by_cases k : i = i₀
      · rw [k, z]
      · refine ih i₀ m₀ (fun i => (f i : Ω₀) - f i₀ * g i) ?_ i (Finset.mem_erase.2 ⟨k, hi⟩)
        rw [Finset.sum_erase s (by rw [z, zero_smul])]
        simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hf', hg, smul_zero, sub_self]
    have w085608 : (f i₀ : Ω₀) ≠ 0 := fun k => n₁ (Subtype.ext (by
      have := e i₁ m₁
      rwa [k, zero_mul, sub_zero] at this))
    rw [eq_div_of_mul_eq w085608 ((mul_comm _ _).trans (sub_eq_zero.1 (e i hi)).symm)]
    exact div_mem (f i).2 (f i₀).2
  have := linearIndependent_iff'.1 h s (fun i => if hi : i ∈ s then ⟨g i, mem i hi⟩ else 0)
    ((Finset.sum_congr rfl fun i hi => by rw [dif_pos hi]; rfl).trans hg) i₀ m₀
  rw [dif_pos m₀] at this
  exact one_ne_zero (g1.symm.trans (congrArg Subtype.val this))

theorem w973213 [Algebra A L] {d : ℕ} (hσ : #σ = d) (h : Algebra.trdeg A L ≤ d) (w : Option σ → L) : ¬ AlgebraicIndependent A w := fun i => by
  have := i.cardinalMk_le_trdeg.trans h
  rw [mk_option, hσ] at this
  norm_cast at this
  omega
theorem w312980 [Algebra A L] {d : ℕ} (hσ : #σ = d) {S : Set L} (h : Algebra.trdeg A (adjoin A S) ≤ d) (w : Option σ → L) (m : ∀ o, w o ∈ S) :
    ¬ AlgebraicIndependent A w := fun i =>
  w973213 hσ h (fun o => ⟨w o, subset_adjoin _ _ (m o)⟩) (AlgebraicIndependent.of_comp (adjoin A S).val i)

variable [Algebra k K] [Algebra k L] [Algebra k L']
theorem v934469 (y : K →ₐ[k] L) (v : L' →ₐ[k] L) (h : ∀ a, ∃ b, v b = y a) : ∃ y₁ : K →ₐ[k] L', v.comp y₁ = y :=
  ⟨(AlgEquiv.ofInjective v v.injective).symm.toAlgHom.comp (y.codRestrict v.range h),
    AlgHom.ext fun _ => congrArg Subtype.val ((AlgEquiv.ofInjective v v.injective).apply_symm_apply _)⟩

def ac (y : K →ₐ[k] L) : IntermediateField k L := (algebraicClosure y.fieldRange L).restrictScalars k
theorem w451896 {y : K →ₐ[k] L} {c : L} : c ∈ ac y ↔ IsAlgebraic y.fieldRange c := mem_algebraicClosure_iff
theorem w015082 [IsAlgClosed L] (y : K →ₐ[k] L) : IsAlgClosed (ac y) := (algebraicClosure.isAlgClosure y.fieldRange L).isAlgClosed
theorem w252582 (y : K →ₐ[k] L) (s : L →ₐ[k] L') {c : L} (h : s c ∈ ac (s.comp y)) : c ∈ ac y :=
  w451896.2 ((w451896.1 h).of_ringHom_of_comp_eq (y.equivFieldRange.symm.trans (s.comp y).equivFieldRange).toAlgHom.toRingHom s.toRingHom
    (y.equivFieldRange.symm.trans (s.comp y).equivFieldRange).surjective s.injective (RingHom.ext fun c => by
      obtain ⟨a, rfl⟩ := y.equivFieldRange.surjective c
      show s (y (y.equivFieldRange.symm (y.equivFieldRange a))) = s (y a)
      rw [AlgEquiv.symm_apply_apply]))
theorem w069943 [Algebra K L] [IsScalarTower k K L] {c : L} (h : c ∈ ac (IsScalarTower.toAlgHom k K L)) : IsAlgebraic K c :=
  IsAlgebraic.of_ringHom_of_comp_eq (IsScalarTower.toAlgHom k K L).equivFieldRange.toAlgHom.toRingHom (RingHom.id L) (w451896.1 h)
    (IsScalarTower.toAlgHom k K L).equivFieldRange.surjective Function.injective_id rfl
omit [Algebra k L] [Algebra k L'] in
theorem v159054 [Algebra k A] [Algebra k Ω₀] [Algebra A L] [Algebra Ω₀ L'] (e : K ≃ₐ[k] A) (y : K →ₐ[k] Ω₀) (g : L →+* L')
    (h : ∀ a, algebraMap Ω₀ L' (y a) = g (algebraMap A L (e a))) {w : σ → L} (H : AlgebraicIndependent (ac y) (g ∘ w)) : AlgebraicIndependent A w :=
  H.of_ringHom_of_comp_eq ((y.toRingHom.codRestrict (ac y) fun a => (algebraicClosure y.fieldRange Ω₀).algebraMap_mem ⟨y a, a, rfl⟩).comp
    e.symm.toAlgHom.toRingHom) g (RingHom.injective _) (RingHom.ext fun c => by
      obtain ⟨a, rfl⟩ := e.surjective c
      show algebraMap Ω₀ L' (y (e.symm (e a))) = _
      rw [e.symm_apply_apply]
      exact h a)

end w803620.w826208
