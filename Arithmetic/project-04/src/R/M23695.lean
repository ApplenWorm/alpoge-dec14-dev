import Mathlib
import R.M97060
import R.M26590
import R.M29553
import R.M95754
import R.M19847
import R.M99152
import R.M27649

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace w947660

theorem w883010 {X : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian X]
    (J : X.IdealSheafData) :
    IsOpen {x : ↥X | w787969 J x = (⊥ : Ideal (X.presheaf.stalk x))} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have hx' : w787969 J x = (⊥ : Ideal (X.presheaf.stalk x)) := hx
  obtain ⟨U, hxU⟩ : ∃ U : X.affineOpens, x ∈ (U : X.Opens) := by
    have h1 : x ∈ (⨆ i : X.affineOpens, (i : X.Opens)) := by
      rw [AlgebraicGeometry.iSup_affineOpens_eq_top X]
      trivial
    exact TopologicalSpace.Opens.mem_iSup.mp h1
  have : IsNoetherianRing Γ(X, (U : X.Opens)) :=
    AlgebraicGeometry.IsLocallyNoetherian.component_noetherian U
  obtain ⟨s, hs⟩ : (J.ideal U).FG := IsNoetherian.noetherian (J.ideal U)
  have w579418 : ∀ g ∈ s, (X.presheaf.germ (U : X.Opens) x hxU).hom g = 0 := by
    intro g hg
    have w249795 : g ∈ J.ideal U := by
      rw [← hs]
      exact Submodule.subset_span (Finset.mem_coe.mpr hg)
    have hmem := w733985 J x U hxU w249795
    rw [hx'] at hmem
    simpa using hmem
  have w158451 : ∀ g : Γ(X, (U : X.Opens)), ∃ (W : X.Opens) (i : W ⟶ (U : X.Opens)),
      x ∈ W ∧ (g ∈ s → (X.presheaf.map i.op).hom g = 0) := by
    intro g
    by_cases hg : g ∈ s
    · obtain ⟨V, w616812, hxV, hi⟩ :=
        X.toLocallyRingedSpace.toRingedSpace.exists_res_eq_zero_of_germ_eq_zero
          (U : X.Opens) g ⟨x, hxU⟩ (w579418 g hg)
      exact ⟨V, w616812, hxV, fun _ => hi⟩
    · exact ⟨(U : X.Opens), 𝟙 _, hxU, fun h => absurd h hg⟩
  choose W i hxW hres using w158451
  refine ⟨((U : X.Opens) : Set ↥X) ∩
      ⋂ g ∈ (s : Set Γ(X, (U : X.Opens))), ((W g : X.Opens) : Set ↥X), ?_, ?_, ?_⟩
  · rintro y ⟨hyU, w072924⟩
    have w515876 : ∀ g ∈ s, y ∈ W g := fun g hg =>
      Set.mem_iInter₂.mp w072924 g (Finset.mem_coe.mpr hg)
    have w137697 : ∀ g ∈ s, (X.presheaf.germ (U : X.Opens) y hyU).hom g = 0 := by
      intro g hg
      have h3 : (X.presheaf.germ (W g) y (w515876 g hg)).hom
          ((X.presheaf.map (i g).op).hom g) = 0 := by
        rw [hres g hg, map_zero]
      exact (X.presheaf.germ_res_apply (i g) y (w515876 g hg) g).symm.trans h3
    show w787969 J y = ⊥
    rw [w259104 J y U hyU, ← le_bot_iff, Ideal.map_le_iff_le_comap, ← hs,
      Submodule.span_le]
    intro g hg
    have hg0 := w137697 g (Finset.mem_coe.mp hg)
    have hmem : (X.presheaf.germ (U : X.Opens) y hyU).hom g ∈
        (⊥ : Ideal (X.presheaf.stalk y)) := by
      rw [hg0]
      exact Submodule.zero_mem _
    simpa using hmem
  · exact (TopologicalSpace.Opens.isOpen (U : X.Opens)).inter
      (Set.Finite.isOpen_biInter s.finite_toSet
        (fun g _ => TopologicalSpace.Opens.isOpen (W g)))
  · exact ⟨hxU, Set.mem_iInter₂.mpr (fun g _ => hxW g)⟩

private theorem w281730 (T : w933046.{u}) (hT : T.v225906) :
    AlgebraicGeometry.IsLocallyNoetherian T.scheme := by
  have := hT.w921582
  have : IsNoetherianRing T.base := inferInstance
  constructor
  intro U
  exact @w411460 T.base _ _ T.scheme T.w011900 _ U
    (w574930 T.base T.w011900 U.1)
    (w689981 T.base T.w011900 U.1)

private theorem w727187 (T : w933046.{u}) (hT : T.v225906)
    (J : T.scheme.IdealSheafData) (w513829 : w378854 J) (x : ↥T.scheme) :
    w787969 J x ≠ ⊥ := by
  have := w281730 T hT
  intro hbot
  obtain ⟨y, w567796, w100784⟩ := Set.not_subset.mp
    (w513829 (irreducibleComponent x) (irreducibleComponent_mem_irreducibleComponents x))
  have hirr : IsIrreducible (irreducibleComponent x) := isIrreducible_irreducibleComponent
  have w005232 : IsClosed ((J.support : Set ↥T.scheme)) := J.support.2
  obtain ⟨z, hzC, w922698, hz2⟩ :=
    hirr.2 {w : ↥T.scheme | w787969 J w = ⊥} ((J.support : Set ↥T.scheme)ᶜ)
      (w883010 J) w005232.isOpen_compl
      ⟨x, mem_irreducibleComponent, hbot⟩ ⟨y, w567796, w100784⟩
  have w050641 : w787969 J z = ⊥ := w922698
  have w886603 : w787969 J z = ⊤ := by
    by_contra w713276
    exact hz2 ((w784718 J z).2 w713276)
  have h1 : (1 : T.scheme.presheaf.stalk z) ∈ (⊥ : Ideal (T.scheme.presheaf.stalk z)) := by
    rw [← w050641, w886603]
    exact Submodule.mem_top
  rw [Ideal.mem_bot] at h1
  exact one_ne_zero h1

theorem w427240 (T : w933046.{u}) (hT : T.v225906)
    (J : T.scheme.IdealSheafData) (w513829 : w378854 J) :
    ∃ B : ℕ, ∀ x : ↥T.scheme, w900427 J x ≤ (B : ℕ∞) := by
  have := hT.charZero
  have := hT.smooth
  have := hT.w921582
  have := w281730 T hT
  have hfin : ∀ x : ↥T.scheme, w900427 J x ≠ ⊤ := fun x =>
    w412157 J x
      (w727187 T hT J w513829 x)
  have hclosed : ∀ m : ℕ, IsClosed (w185976 J m) := fun m =>
    w016028 T.base T.w011900 J m
  have hspec : IsCompact (Set.univ : Set ↥(Spec (CommRingCat.of T.base))) := by
    simp
  have w359596 : IsCompact (Set.univ : Set ↥T.scheme) := by
    have h := hT.w004176.isCompact_preimage Set.univ isOpen_univ hspec
    simpa using h
  have hempty : (Set.univ : Set ↥T.scheme) ∩ (⋂ m : ℕ, w185976 J m) = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty]
    rintro ⟨x, -, hx⟩
    have hx' := Set.mem_iInter.mp hx
    have h1 : ∀ m : ℕ, (m : ℕ∞) ≤ w900427 J x := fun m => (w995370 J m x).1 (hx' m)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, w900427 J x = (n : ℕ∞) :=
      ⟨(w900427 J x).toNat, (ENat.natCast_toNat (hfin x)).symm⟩
    have h3 : ((n + 1 : ℕ) : ℕ∞) ≤ ((n : ℕ) : ℕ∞) := by
      rw [← hn]
      exact h1 (n + 1)
    have h4 : n + 1 ≤ n := by exact_mod_cast h3
    omega
  obtain ⟨u, hu⟩ := w359596.elim_finite_subfamily_closed (fun m : ℕ => w185976 J m) hclosed
    (Set.disjoint_iff_inter_eq_empty.mpr hempty)
  have w182481 : ¬ ((Set.univ : Set ↥T.scheme) ∩ ⋂ i ∈ u, w185976 J i).Nonempty := by
    rw [Set.not_nonempty_iff_eq_empty]
    exact Set.disjoint_iff_inter_eq_empty.mp hu
  refine ⟨u.sup id, fun x => ?_⟩
  have w488256 : x ∉ w185976 J (u.sup id) := by
    intro hx
    refine w182481 ⟨x, Set.mem_univ x, ?_⟩
    simp only [Set.mem_iInter]
    intro i hi
    exact w178857 J (Finset.le_sup (f := id) hi) hx
  rw [w995370] at w488256
  exact le_of_lt (not_le.mp w488256)

end w947660
