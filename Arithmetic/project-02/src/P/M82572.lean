import P.M58238

noncomputable section

namespace w439130.w285463.v861911



namespace v420879
open AlgebraicGeometry CategoryTheory w919280 TopologicalSpace

lemma w910457 (Φ : w919280) : NoetherianSpace Φ.T := by
  have : IsLocallyNoetherian Φ.T := LocallyOfFiniteType.isLocallyNoetherian Φ.b
  have : CompactSpace Φ.T := QuasiCompact.compactSpace_of_compactSpace Φ.b
  have : IsNoetherian Φ.T := {}
  infer_instance

lemma w201314 (Φ : w919280) : CompactSpace Φ.X := by
  have : CompactSpace Φ.T := QuasiCompact.compactSpace_of_compactSpace Φ.b
  exact QuasiCompact.compactSpace_of_compactSpace Φ.π

lemma w301045 {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) (x : Γ(X, U))
    (s : Set Γ(X, U)) (h : ∀ z ∈ X.basicOpen x, ∃ b ∈ s, z ∈ X.basicOpen b) :
    x ∈ (Ideal.span s).radical := by
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro p ⟨hp, hpp⟩
  by_contra hx
  let q : Spec Γ(X, U) := (⟨p, hpp⟩ : PrimeSpectrum Γ(X, U))
  have hq : q ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen x := by
    rw [hU.fromSpec_preimage_basicOpen]; exact hx
  obtain ⟨b, hb, hz⟩ := h _ hq
  have hq' : q ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen b := hz
  rw [hU.fromSpec_preimage_basicOpen] at hq'
  exact hq' (hp (Ideal.subset_span hb))

lemma w544479 (hS : w633263) (hC : w518864) (Φ : w919280) (χ : Φ.w289150) :
    ∃ P : Φ.w689945, P.U = χ.U := by
  have : NoetherianSpace Φ.T := w910457 Φ
  have hft : Algebra.FiniteType χ.A χ.B := by
    obtain ⟨n, P, -⟩ := χ.w829620
    exact P.toGenerators.finiteType
  obtain ⟨n, u, hu, w513829⟩ := hS _ _ χ.δ hft χ.nodal
  have hmem : ∀ b ∈ Ideal.span (Set.range χ.δ),
      ∃ c : Fin n → χ.B, ∑ l, c l * χ.δ (u l) = b := by
    intro b hb
    rw [← w513829] at hb
    exact Ideal.mem_span_range_iff_exists_fun.mp hb
  choose γ hγ using fun l => hmem _ (hu l)
  let S : Set Φ.T := {τ | Φ.w978773 τ}
  have hSo : IsOpen S := (hC Φ).2.1
  let G : Set χ.A := {a | (Φ.T.basicOpen (U := χ.V) a : Set Φ.T) ⊆ S ∧
    algebraMap χ.A χ.B a ∈ Ideal.span (Set.range χ.δ)}
  have hcov : S ∩ χ.V ⊆ ⋃ a ∈ G, (Φ.T.basicOpen (U := χ.V) a : Set Φ.T) := by
    rintro τ ⟨w438600, w619818⟩
    obtain ⟨f, hf, hτ⟩ :=
      χ.w250295.exists_basicOpen_le (V := χ.V ⊓ ⟨S, hSo⟩) ⟨τ, w619818, w438600⟩ w619818
    have w296595 : (Φ.T.basicOpen f : Set Φ.T) ⊆ S := fun t ht => (hf ht).2
    have w062432 : algebraMap χ.A χ.B f ∈ (Ideal.span (Set.range χ.δ)).radical := by
      apply w301045 χ.affine
      intro z hz
      change z ∈ Φ.X.basicOpen (Φ.π.appLE χ.V χ.U χ.le f) at hz
      rw [Scheme.basicOpen_appLE] at hz
      obtain ⟨w453528, hzf⟩ := hz
      have w387345 : Φ.v412393 z := w296595 hzf z rfl
      obtain ⟨b, hb⟩ := ((hC Φ).2.2 χ z w453528).mp w387345
      exact ⟨_, ⟨b, rfl⟩, hb⟩
    obtain ⟨k, hk⟩ := w062432
    refine Set.mem_biUnion (x := f ^ (k + 1)) ⟨?_, ?_⟩ ?_
    · rw [Scheme.basicOpen_pow _ _ k.succ_pos]; exact w296595
    · convert Ideal.mul_mem_right (algebraMap χ.A χ.B f) _ hk using 1
      exact (map_pow (algebraMap χ.A χ.B) f (k + 1)).trans (pow_succ _ _)
    · rw [Scheme.basicOpen_pow _ _ k.succ_pos]; exact hτ
  obtain ⟨g, w839725, hgf, w783857⟩ := (NoetherianSpace.isCompact (S ∩ χ.V)).elim_finite_subcover_image
    (fun a _ => (Φ.T.basicOpen (U := χ.V) a).isOpen) hcov
  have w455385 : ∀ a : χ.A, ∃ c : Fin n → χ.B,
      a ∈ G → ∑ l, c l * χ.δ (u l) = algebraMap χ.A χ.B a := by
    intro a
    by_cases ha : a ∈ G
    · obtain ⟨c, hc⟩ := hmem _ ha.2
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose h hh using w455385
  refine ⟨{
    tow289150 := χ
    n := n
    u := u
    γ := γ
    g := g
    h := h
    finite := hgf
    eq := fun l => (hγ l).symm
    eq' := fun a ha => (hh a (w839725 ha)).symm
    smooth := ?_ }, rfl⟩
  intro τ hτ
  constructor
  · intro hs
    obtain ⟨a, ha, w035608⟩ := Set.mem_iUnion₂.mp (w783857 ⟨hs, hτ⟩)
    exact ⟨a, ha, w035608⟩
  · rintro ⟨a, ha, w035608⟩
    exact (w839725 ha).1 w035608

end v420879

theorem w863257 : w042591 := by
  intro _ hS hC Φ
  have := v420879.w201314 Φ
  have hP : ∀ y : Φ.X, ∃ P : Φ.w689945, y ∈ P.U := by
    intro y
    obtain ⟨χ, hy⟩ := Φ.w196662 y
    obtain ⟨P, hP⟩ := v420879.w544479 hS hC Φ χ
    exact ⟨P, hP ▸ hy⟩
  choose P hP using hP
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => ((P y).U : Set Φ.X))
    (fun y => (P y).U.isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y, hP y⟩)
  refine ⟨t.card, fun j => P (t.equivFin.symm j), eq_top_iff.mpr fun z _ => ?_⟩
  obtain ⟨i, hi, hz⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ z))
  rw [TopologicalSpace.Opens.mem_iSup]
  exact ⟨t.equivFin ⟨i, hi⟩, by simpa using hz⟩

end w439130.w285463.v861911
