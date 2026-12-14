import P.M56513

namespace w630365

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial w387988.w430892

namespace w827606

variable {K : w186652} {A : w864268 K}

theorem v915263 {m : ℕ} (c : A.w874488 m) : m ≠ 0 := by
  rintro rfl
  let x : Spec (.of v864631) := ⟨⊥, Ideal.isPrime_bot⟩
  have h : (1 : A.v294081 (algebraMap K v864631)).left.base x ∈ (⊤ : A.X.left.Opens) := trivial
  rw [← c.cover] at h
  obtain ⟨j, -⟩ := TopologicalSpace.Opens.mem_iSup.1 h
  exact j.elim0

theorem w398425 (w290048 : w351732) (presentation : v897773) {r : ℕ} (c : A.w874488 (r + 1)) :
    ∃ (n : ℕ) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K) (ω : w473788 ρ) (G : ω.w606158)
      (f : Additive (A.v294081 (algebraMap K v864631)) ≃+ G.v294081 v864631), v178736 ρ ∧ ω.v862333 ∧
      ω.v556251 ∧ (∀ b, ω.Λ b = ∅) ∧ ∀ P x, (f (.ofMul P)).v753664 x ↔ c.w806029 P x := by
  obtain ⟨n, ρ, T, e, hρ, w667821, he⟩ := w290048 K A r c
  obtain ⟨ω, G, span, closed, hΛ, hG⟩ := presentation K r (Fin n) ρ hρ T w667821
  obtain ⟨e', w681963⟩ := hG v864631
  exact ⟨n, ρ, ω, G, e.trans e', hρ, span, closed, hΛ, fun P x => (w681963 _ x).trans (he P x)⟩

variable {r n : ℕ} {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : w473788 ρ} {G : ω.w606158}

theorem w660725 {c : A.w874488 (r + 1)} {f : Additive (A.v294081 (algebraMap K v864631)) ≃+ G.v294081 v864631}
    (hf : ∀ P x, (f (.ofMul P)).v753664 x ↔ c.w806029 P x) {X : Set A.X.left} {n' : ℕ}
    {σ : Fin n' → MvPolynomial (Fin (r + 1)) K}
    (hσ : ∀ P y, c.w806029 P y → (Set.range P.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0))
    (P : A.v294081 (algebraMap K v864631)) : (f (.ofMul P)).w662836 σ ↔ Set.range P.left ⊆ X :=
  (hσ P _ ((hf P _).1 ⟨(f (.ofMul P)).1.rep_nonzero, (f (.ofMul P)).1.mk_rep⟩)).symm

theorem w767303 (hΛ : ∀ b, ω.Λ b = ∅) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) :
    ω.w166049 z = 0 := by
  classical
  refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
  rw [finsum_eq_if, if_neg]
  intro h
  obtain ⟨o, ho⟩ := Finite.exists_max fun j => v.valuation F (z j)
  obtain ⟨j, hj⟩ := h o (hΛ o)
  exact absurd (ho j) (not_le.2 hj)

def v576004 {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) (H : AddSubgroup N) : Subgroup M :=
  Subgroup.toAddSubgroup.symm (H.comap f.toAddMonoidHom)

theorem w901920 {M N : Type} [Group M] [AddCommGroup N] (f : Additive M ≃+ N) (H : AddSubgroup N)
    (b : M) : b ∈ v576004 f H ↔ f (.ofMul b) ∈ H :=
  Iff.rfl

end w827606

open w827606 in
theorem w380397 : w827606 := by
  intro w290048 cut presentation w517735 K _ A m c X hX
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (v915263 c)
  obtain ⟨n', σ, w845741, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := w398425 w290048 presentation c
  obtain ⟨A₀, B₀, h⟩ := w517735 K r (Fin n) (Fin n') ρ hρ ω G span closed σ w845741
  refine ⟨B₀, fun F _ w345919 P z hz hP => ?_⟩
  letI : Algebra K F := (IntermediateField.inclusion w345919).toRingHom.toAlgebra
  haveI : IsScalarTower K F v864631 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F v864631 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F v864631 z (f (.ofMul P)) ((hf P _).2 hz) ((w660725 hf hσ P).2 hP) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨v576004 f H, ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [w901920, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · rw [← w660725 hf hσ, ofMul_mul, map_add]
      exact hb _ ((w901920 f H b).1 hb')
  · exact .inr (by simpa [w767303 hΛ] using hz')

end w630365
