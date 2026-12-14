module
public import P.M69911
public import P.M60378

@[expose] public section

noncomputable section
namespace w387988.w430892.w775300
open MvPolynomial

variable (S : w192698)

theorem w074812 {H₀ : AddSubgroup (S.G.v294081 S.E)} (hfi : (H₀.addSubgroupOf ⊤).FiniteIndex) :
    ∃ R : Set (S.G.v294081 S.E), R.Finite ∧ ∀ p, ∃ c ∈ R, -c + p ∈ H₀ := by
  have : Finite (↥(⊤ : AddSubgroup (S.G.v294081 S.E)) ⧸ H₀.addSubgroupOf ⊤) :=
    AddSubgroup.finite_quotient_of_finiteIndex
  refine ⟨Set.range fun a : ↥(⊤ : AddSubgroup (S.G.v294081 S.E)) ⧸ H₀.addSubgroupOf ⊤ =>
    ((Quotient.out a : ↥(⊤ : AddSubgroup (S.G.v294081 S.E))) : S.G.v294081 S.E), Set.finite_range _, fun p => ?_⟩
  let a : ↥(⊤ : AddSubgroup (S.G.v294081 S.E)) ⧸ H₀.addSubgroupOf ⊤ :=
    QuotientAddGroup.mk ⟨p, AddSubgroup.mem_top p⟩
  refine ⟨_, ⟨a, rfl⟩, ?_⟩
  have h : (QuotientAddGroup.mk (Quotient.out a) : ↥(⊤ : AddSubgroup (S.G.v294081 S.E)) ⧸ H₀.addSubgroupOf ⊤) =
      QuotientAddGroup.mk ⟨p, AddSubgroup.mem_top p⟩ := Quotient.out_eq a
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at h
  simpa using h

theorem w205952 {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    {Z : S.G.v294081 K₀} (w512847 : S.w213036 Z = Set.univ) {R : Set (S.G.v294081 S.E)} (hR : R.Finite)
    (A : S.G.v294081 S.E → Set (S.G.v294081 S.E)) (hcov : ∀ p, ∃ c ∈ R, p ∈ A c) : ∃ c ∈ R, S.w785189 (A c) Z := by
  classical
  by_contra hno
  push Not at hno
  have hq : ∀ c ∈ R, ∃ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e ∧
      (∀ p ∈ A c, aeval p.1.rep q = 0) ∧ aeval Z.1.rep q ≠ 0 := by
    intro c hc
    have h := hno c hc
    unfold w192698.w785189 at h
    push Not at h
    exact h
  choose! q e w221290 hqv w774880 using hq
  have w264725 : S.w785189 Set.univ Z := w512847 ▸ (w192698.w223748 S Z Z).2 fun _ _ _ h => h
  have h0 := w264725 (∏ c ∈ hR.toFinset, q c) (∑ c ∈ hR.toFinset, e c)
    (IsHomogeneous.prod _ _ _ fun c hc => w221290 c (hR.mem_toFinset.1 hc)) fun p _ => by
      obtain ⟨c, hc, hcp⟩ := hcov p
      rw [map_prod]
      exact Finset.prod_eq_zero (hR.mem_toFinset.2 hc) (hqv c hc p hcp)
  rw [map_prod] at h0
  exact (Finset.prod_ne_zero_iff.2 fun c hc => w774880 c (hR.mem_toFinset.1 hc)) h0

theorem w307692 (hCE : w366495) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.v294081 K₀} (w512847 : S.w213036 Z = Set.univ) :
    v140306 (⊤ : AddSubgroup (S.G.v294081 S.E)) := by
  obtain ⟨H₀, -, hfi, w157548, K₁, _, _, _, _, Z₀, -, w901225⟩ := hCE S ⊤ fun _ _ => AddSubgroup.mem_top _
  obtain ⟨R, hR, hcov⟩ := w074812 S hfi
  obtain ⟨c, -, w005232⟩ := w205952 S w512847 hR (fun c => S.w213036 (Z₀ + S.const K₁ c)) fun p => by
    obtain ⟨c, hc, hcp⟩ := hcov p
    refine ⟨c, hc, ?_⟩
    rw [w192698.w686111.w149171, w901225, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    exact hcp
  have w217862 := (w192698.w223748 S _ Z).1 w005232
  have hmem : ∀ p, -c + p ∈ H₀ := fun p => by
    have w253622 : p ∈ S.w213036 Z := w512847 ▸ Set.mem_univ p
    have hp : p ∈ S.w213036 (Z₀ + S.const K₁ c) := fun q e hq h => w253622 q e hq (w217862 q e hq h)
    rw [w192698.w686111.w149171, w901225, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hp
    exact hp
  have w264725 : ∀ p, p ∈ H₀ := fun p => by
    have h := H₀.sub_mem (hmem p) (hmem 0)
    rwa [add_zero, add_sub_cancel_left] at h
  intro m hm s _
  obtain ⟨s', -, hs'⟩ := w157548 m hm s (w264725 s)
  exact ⟨s', AddSubgroup.mem_top s', hs'⟩

theorem w130920 (hΛ : ∀ b, S.ω.Λ b = ∅) (O : ValuationSubring S.E) (p : S.G.v294081 S.E) :
    S.Integral O p := by
  obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (p.1.rep l)) Finset.univ_nonempty
  have w713276 : p.1.rep o ≠ 0 := by
    intro h0
    apply (w473788.v294081.w627354 p).v915263
    funext l
    have h := ho l (Finset.mem_univ l)
    rw [h0, map_zero] at h
    exact (Valuation.zero_iff _).1 (le_antisymm h zero_le)
  refine (w192698.w466619 S O (w473788.v294081.w627354 p)).2 ⟨o, hΛ o, w713276, fun l => ?_⟩
  rw [← O.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ (ho l (Finset.mem_univ l)) zero_le

end w387988.w430892.w775300
