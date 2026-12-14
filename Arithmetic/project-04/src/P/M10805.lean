import P.M56032
import P.M25376

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization w439130.V.w052580

namespace w439130.w772194.w098202

variable {k K : Type} [Field k] [Field K] [Algebra k K] (Y : v827334 k K)

lemma w795893 {v : K} (w573381 : v ∈ w838881 Y) : v ∈ w838881 Y ^ 1 := by
  rwa [pow_one]

lemma w687069 {w : K} (hw : w ∈ w838881 Y) (h : w ∈ w838881 Y ^ 1) :
    DirectSum.of (fun d => ↥(w838881 Y ^ d)) 1 ⟨w, h⟩ ∈
      Ideal.span (Set.range (v724479 Y)) := by
  induction hw using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨i, rfl⟩ := hx
    exact Ideal.subset_span ⟨i, rfl⟩
  | zero =>
    rw [show (⟨0, h⟩ : ↥(w838881 Y ^ 1)) = 0 from rfl, map_zero]
    exact zero_mem _
  | add x y hx hy h1 h2 =>
    rw [show (⟨x + y, h⟩ : ↥(w838881 Y ^ 1)) =
      ⟨x, w795893 Y hx⟩ + ⟨y, w795893 Y hy⟩ from rfl, map_add]
    exact add_mem (h1 _) (h2 _)
  | smul c x hx h1 =>
    rw [show (⟨c • x, h⟩ : ↥(w838881 Y ^ 1)) = c • ⟨x, w795893 Y hx⟩ from rfl,
      ← DirectSum.lof_eq_of k, LinearMap.map_smul, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (h1 _)

lemma w695645 {n : ℕ} {v : K} (w573381 : v ∈ w838881 Y ^ n * w838881 Y) :
    v ∈ w838881 Y ^ (n + 1) := by
  rwa [pow_succ]

lemma w455098 (n : ℕ) {v : K} (w573381 : v ∈ w838881 Y ^ (n + 1)) :
    DirectSum.of (fun d => ↥(w838881 Y ^ d)) (n + 1) ⟨v, w573381⟩ ∈
      Ideal.span (Set.range (v724479 Y)) := by
  have hv' : v ∈ w838881 Y ^ n * w838881 Y := by rwa [← pow_succ]
  refine Submodule.mul_induction_on' (C := fun v w573381 =>
    DirectSum.of (fun d => ↥(w838881 Y ^ d)) (n + 1) ⟨v, w695645 Y w573381⟩ ∈
      Ideal.span (Set.range (v724479 Y))) ?_ ?_ hv'
  · intro u hu w hw
    have e : DirectSum.of (fun d => ↥(w838881 Y ^ d)) (n + 1)
        ⟨u * w, w695645 Y (Submodule.mul_mem_mul hu hw)⟩ =
        DirectSum.of _ n ⟨u, hu⟩ * DirectSum.of _ 1 ⟨w, w795893 Y hw⟩ := by
      rw [DirectSum.of_mul_of]
      rfl
    rw [e]
    exact Ideal.mul_mem_left _ _ (w687069 Y hw _)
  · intro x hx y hy h1 h2
    rw [show (⟨x + y, w695645 Y (add_mem hx hy)⟩ : ↥(w838881 Y ^ (n + 1))) =
      ⟨x, w695645 Y hx⟩ + ⟨y, w695645 Y hy⟩ from rfl, map_add]
    exact add_mem h1 h2

lemma v755721 :
    (HomogeneousIdeal.irrelevant (v545618 Y)).toIdeal ≤ Ideal.span (Set.range (v724479 Y)) := by
  classical
  intro a ha
  have ha' := (HomogeneousIdeal.mem_irrelevant_iff _ _).mp ha
  rw [GradedRing.proj_apply] at ha'
  rw [← DirectSum.sum_support_decompose (v545618 Y) a]
  refine Ideal.sum_mem _ fun i _ => ?_
  cases i with
  | zero => rw [ha']; exact zero_mem _
  | succ n =>
    obtain ⟨v, w573381⟩ := w663482 Y (DirectSum.decompose (v545618 Y) a (n + 1)).2
    rw [w573381]
    exact w455098 Y n v.2

def w444382 : Proj (v545618 Y) ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (v545618 Y) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (v545618 Y 0)))

def w165926 (b : Fin (Y.M + 1)) : Spec (CommRingCat.of (Y.w667821 b)) ⟶ Proj (v545618 Y) :=
  Spec.map (CommRingCat.ofHom (w528147 Y b).toRingHom) ≫
    Proj.awayι (v545618 Y) (v724479 Y b) (w408226 Y b) one_pos

instance (b : Fin (Y.M + 1)) : IsIso (Spec.map (CommRingCat.ofHom (w528147 Y b).toRingHom)) := by
  have : IsIso (CommRingCat.ofHom (w528147 Y b).toRingHom) :=
    (w528147 Y b).toCommRingCatIso.isIso_hom
  infer_instance

lemma w699977 {f : v147945 Y} (h0 : v080867 Y f ≠ 0) (a : v545618 Y 0) :
    v341367 Y h0 (fromZeroRingHom (v545618 Y) _ a) = v080867 Y a := by
  rw [v341367, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply]
  have : (fromZeroRingHom (v545618 Y) (Submonoid.powers f) a).val =
      algebraMap (v147945 Y) (Localization.Away f) a := by
    rw [← Localization.mk_one_eq_algebraMap]
    rfl
  rw [this, IsLocalization.lift_eq]
  rfl

lemma w627623 (b : Fin (Y.M + 1)) :
    Spec.map (CommRingCat.ofHom (Y.w667821 b).val.toRingHom) ≫ w165926 Y b =
      Spec.map (CommRingCat.ofHom (w757807 Y b)) ≫
        Proj.awayι (v545618 Y) (v724479 Y b) (w408226 Y b) one_pos := by
  rw [w165926, ← Category.assoc, ← Spec.map_comp]
  rfl

lemma w459106 (b c : Fin (Y.M + 1)) : v080867 Y (v724479 Y b * v724479 Y c) ≠ 0 := by
  rw [map_mul]
  exact mul_ne_zero (w045502 Y b) (w045502 Y c)

lemma w989856 (b c : Fin (Y.M + 1)) :
    Spec.map (CommRingCat.ofHom (w757807 Y b)) ≫
        Proj.awayι (v545618 Y) (v724479 Y b) (w408226 Y b) one_pos =
      Spec.map (CommRingCat.ofHom (w757807 Y c)) ≫
        Proj.awayι (v545618 Y) (v724479 Y c) (w408226 Y c) one_pos := by
  have e1 := w427890 Y (w408226 Y b) (w408226 Y c) rfl (w045502 Y b)
    (w459106 Y b c)
  have e2 := w427890 Y (w408226 Y c) (w408226 Y b) (mul_comm _ _)
    (w045502 Y c)
    (w459106 Y b c)
  rw [show w757807 Y b = _ from e1.symm, show w757807 Y c = _ from e2.symm,
    CommRingCat.ofHom_comp,
    CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]

lemma w347731 (b c : Fin (Y.M + 1)) :
    w528147 Y b (Away.isLocalizationElem (w408226 Y b) (w408226 Y c)) =
      ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ := by
  apply Subtype.ext
  rw [w470263, w159061]
  simp

theorem w379040 : w200862 Y (w444382 Y) := by
  refine ⟨w165926 Y, Spec.map (CommRingCat.ofHom (w757807 Y 0)) ≫
    Proj.awayι (v545618 Y) (v724479 Y 0) (w408226 Y 0) one_pos, fun b => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [w165926]
    infer_instance
  · rw [w165926, w444382, Category.assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp,
      ← Spec.map_comp]
    congr 1
    ext r
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, w470263, w699977, Subalgebra.coe_algebraMap]
    rw [SetLike.GradeZero.coe_algebraMap, AlgHom.commutes]
  · rw [w627623, w989856 Y b 0]
  · intro z
    have hz : z ∈ ⨆ b, Proj.basicOpen (v545618 Y) (v724479 Y b) := by
      rw [Proj.iSup_basicOpen_eq_top _ _ (v755721 Y)]
      trivial
    obtain ⟨b, hb⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
    rw [← Proj.opensRange_awayι _ _ (w408226 Y b) one_pos] at hb
    obtain ⟨p, rfl⟩ := hb
    obtain ⟨q, rfl⟩ :=
      (Spec.map (CommRingCat.ofHom (w528147 Y b).toRingHom)).homeomorph.surjective p
    exact ⟨b, q, rfl⟩
  · intro b c q
    have hr : Set.range (w165926 Y c).base =
        (Proj.basicOpen (v545618 Y) (v724479 Y c) : Set (Proj (v545618 Y))) := by
      ext y
      constructor
      · rintro ⟨q', rfl⟩
        rw [← Proj.opensRange_awayι _ _ (w408226 Y c) one_pos]
        exact ⟨_, rfl⟩
      · intro hy
        rw [← Proj.opensRange_awayι _ _ (w408226 Y c) one_pos] at hy
        obtain ⟨p, rfl⟩ := hy
        obtain ⟨q', rfl⟩ :=
          (Spec.map (CommRingCat.ofHom (w528147 Y c).toRingHom)).homeomorph.surjective p
        exact ⟨q', rfl⟩
    have key := SetLike.ext_iff.mp (Proj.awayι_preimage_basicOpen (v545618 Y) (w408226 Y b) one_pos
      (w408226 Y c) one_pos) ((Spec.map (CommRingCat.ofHom (w528147 Y b).toRingHom)).base q)
    change (w165926 Y b).base q ∈ Set.range (w165926 Y c).base ↔ _
    rw [hr, ← w347731]
    exact key.trans ((PrimeSpectrum.mem_basicOpen _ _).trans Iff.rfl)

end w439130.w772194.w098202

namespace w439130.w772194

theorem w441560 : w432258 := fun _ _ _ _ _ Y =>
  ⟨_, w098202.w444382 Y, w098202.w379040 Y⟩

end w439130.w772194
