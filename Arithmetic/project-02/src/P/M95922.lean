import P.M49752
import P.M29029
import P.M71337
import P.M96894
import P.M49201
import P.M61539

noncomputable section
namespace w439130.w893729.w052580.w746832
open CategoryTheory w285463 AlgebraicGeometry v287062 KaehlerDifferential
open w135607 (w189907)
open v240138 (w930632)
open scoped TensorProduct
variable {F K O : Type} [Field K] [CommRing O] [Algebra O K]

theorem v688444 (hK : Scheme.w123865) {𝒳 : Scheme.{0}} [IsIntegral 𝒳] (t : 𝒳 ⟶ Spec (.of O)) [IsProper t] {x : K}
    (j : Spec (.of (v911682 O x)) ⟶ 𝒳) [IsOpenImmersion j] {ι : v911682 O x →+* 𝒳.functionField}
    (g : genericPoint 𝒳 ∈ j.opensRange) (h : spec ι ≫ j = 𝒳.fromSpecStalk (genericPoint 𝒳)) {z : 𝒳} {m}
    (h1 : ι ⟨x, m⟩ ^ 2 ∈ w461946 z) (h2 : ∀ a, ι (algebraMap O _ a) ∈ w461946 z) : z ∈ j.opensRange := by
  refine w930632 hK t (isAffineOpen_opensRange j) g fun W hW => ?_
  have int : ∀ f, _root_.IsIntegral W f → f ∈ W := fun f hf => by
    obtain ⟨w, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hf
    exact w.2
  have h3 := int _ (IsIntegral.of_pow two_pos (isIntegral_algebraMap (x := (⟨_, hW _ h1⟩ : W))))
  let χ : integralClosure (Algebra.adjoin O {x}) K →+* 𝒳.functionField := ι
  let χ' := χ.comp (algebraMap (Algebra.adjoin O {x}) _)
  let φ : Algebra.adjoin O {x} →+* W := χ'.codRestrict W
    fun ⟨a, ha⟩ => by
      induction ha using Algebra.adjoin_induction with
      | mem y hy => obtain rfl : y = x := hy; exact h3
      | algebraMap a => exact hW _ (h2 a)
      | add y w h h' hy hw => exact (congrArg (· ∈ W) (map_add χ' ⟨y, h⟩ ⟨w, h'⟩)).mpr (add_mem hy hw)
      | mul y w h h' hy hw => exact (congrArg (· ∈ W) (map_mul χ' ⟨y, h⟩ ⟨w, h'⟩)).mpr (mul_mem hy hw)
  rintro _ ⟨g, a, rfl⟩
  have le : ⊤ ≤ j ⁻¹ᵁ j.opensRange := fun q _ => ⟨q, rfl⟩
  have e : j.appLE _ _ le ≫ (Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom ι = 𝒳.presheaf.germ _ _ g := by
    have e1 : ∀ f : Spec _ ⟶ 𝒳, f = 𝒳.fromSpecStalk (genericPoint 𝒳) → ∀ h', f.appLE j.opensRange ⊤ h' ≫
        (Scheme.ΓSpecIso _).hom = 𝒳.presheaf.germ _ _ g := by
      rintro _ rfl h'
      rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app g, Category.assoc, Category.assoc, Category.assoc,
        ← Functor.map_comp_assoc, Subsingleton.elim (_ ≫ _ : _ ⟶ Opposite.op ⊤) (𝟙 _)]
      simp
    rw [← e1 _ h fun q _ => ⟨_, rfl⟩, ← Scheme.ΓSpecIso_naturality, ← Category.assoc, Scheme.Hom.appTop,
      Scheme.Hom.app_eq_appLE]
    exact congrArg (· ≫ _) (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _)
  rw [← e]
  exact int _ ((integralClosure.isIntegral _).map_of_comp_eq φ χ rfl)

def v407544 (O : Type) [CommRing O] [Algebra O K] (x y : K) : Prop :=
  Module.Finite (Algebra.adjoin O {x}) (integralClosure (Algebra.adjoin O {x}) K) ∧
    (∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] v911682 O x)) ∧
    ∃ (δ : Derivation O (v911682 O x) (v911682 O x)) (m : x ∈ v911682 O x), (δ ⟨x, m⟩ : K) = -y ∧ w251316 δ ∧
      w300133 δ

theorem flat [IsDedekindDomain O] (inj : Function.Injective (algebraMap O K)) {x : K} (G : w993481 O x) : Flat G.t := by
  have := G.w745998
  have := G.w666647
  have H : ∀ (S : Subalgebra O K) (j : Spec (.of S) ⟶ G.X) [IsOpenImmersion j], j ≫ G.t = spec (algebraMap O S) →
      Flat (j.opensRange.ι ≫ G.t) := fun S j _ h => by
    have : Module.IsTorsionFree O S := Module.isTorsionFree_iff_algebraMap_injective.mpr fun a b e =>
      inj (congrArg Subtype.val e)
    have : Flat (spec (algebraMap O S)) := by
      rw [HasRingHomProperty.Spec_iff (P := @Flat)]
      exact RingHom.flat_algebraMap_iff.2 inferInstance
    rw [← j.isoOpensRange_inv_comp, Category.assoc, h]
    infer_instance
  have : IsZariskiLocalAtSource @Flat.{0} := HasRingHomProperty.instIsZariskiLocalAtSource
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Flat.{0})
    (fun b : Bool => cond b G.a.opensRange G.b.opensRange)
    (top_le_iff.mp fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ?_) ?_
  · rcases G.cover.ge (Set.mem_univ y) with h | h
    exacts [⟨true, h⟩, ⟨false, h⟩]
  · rintro (_ | _)
    exacts [H _ _ G.w771102, H _ _ G.w375495]

theorem v847804 (w537204 : w032377) (hB : w625153) (hC : v861911.w199437) [Field F] [NumberField F] [IsDedekindDomain O]
    [Algebra O F] [IsFractionRing O F] [Algebra F K] [IsScalarTower O F K] {x y : K} (hK : w199692 F K)
    (hx : Transcendental F x) (hy : y ≠ 0) (h1 : v407544 O x y) (h2 : v407544 O x⁻¹ (y / x ^ 4)) :
    ∃ (C : w285463 F) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
      Nonempty (C.field ≃ₐ[F] K) ∧ v776336 C f i := by
  have hk := w537204.tow123865
  classical
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx isAlgebraic_zero
  obtain ⟨G⟩ := hB.w113344 O K x hx0
  obtain ⟨G', i, hi⟩ := v288850 (F := F) hB.w848839 G hx0
  obtain ⟨C, e, he, ⟨eK⟩, -⟩ := hB.w567347 F K x G' hK hx
  have hI := w549434.v950772 O K x G
  have w031074 : IsProper G.t := (hB.w387956 O K x G hx0).1 (by
    rintro ψ (rfl | rfl)
    exacts [h1.1, h2.1])
  have w418967 : GeometricallyReduced G.t := w549434.w468206 O K x G (by
    rintro ψ (rfl | rfl) k _ _
    exacts [h1.2.1 k, h2.2.1 k])
  have hpb : IsPullback (e.hom ≫ i) C.hom G.t (Spec.map (CommRingCat.ofHom (algebraMap O F))) := by
    have h0 : IsPullback e.hom C.hom G'.t (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp [he]⟩
    simpa using h0.paste_horiz hi
  have := G.w745998
  have := G.w666647
  obtain ⟨δ, m, d, hD, hN⟩ := h1.2.2
  obtain ⟨δ', m', d', hD', hN'⟩ := h2.2.2
  have d0 : δ ⟨x, m⟩ ≠ 0 := fun h => hy (neg_eq_zero.1 (d.symm.trans (congrArg Subtype.val h)))
  have w396367 : (δ' ⟨x⁻¹, m'⟩ : K) * x ^ 4 = δ ⟨x, m⟩ := by rw [d, d']; field_simp
  have h0 : δ ≠ 0 := fun h => d0 (by simp [h])
  obtain ⟨θ, ι, c1, c2, w915672, w905775, -⟩ := w189907 hC G.t G.a δ G.w375495 h0 hD hN
  obtain ⟨θ', ι', w306810, -, w688658, w004264, -⟩ := w189907 hC G.t G.b δ' G.w771102
    (fun h => d0 (Subtype.ext (by simp [← w396367, h]))) hD' hN'
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (G.meet.lift _ _ (w915672.trans w688658.symm))
  have w997924 := G.meet.lift_fst _ _ (w915672.trans w688658.symm)
  have w693812 := G.meet.lift_snd _ _ (w915672.trans w688658.symm)
  rw [← hψ, ← Spec.map_comp, Spec.map_inj] at w997924 w693812
  replace w997924 : ∀ b, ι b = ψ.hom (Subalgebra.inclusion le_sup_left b) := fun b => (congrArg (·.hom b) w997924).symm
  replace w693812 : ∀ b, ι' b = ψ.hom (Subalgebra.inclusion le_sup_right b) := fun b => (congrArg (·.hom b) w693812).symm
  have e1 : ι' ⟨x⁻¹, m'⟩ * ι ⟨x, m⟩ = 1 := by
    rw [w997924, w693812, ← map_mul, ← map_one ψ.hom]
    exact congrArg _ (Subtype.ext (inv_mul_cancel₀ hx0))
  have e2 : ι' (δ' ⟨x⁻¹, m'⟩) * ι ⟨x, m⟩ ^ 4 = ι (δ ⟨x, m⟩) := by
    rw [w997924, w997924, w693812, ← map_pow, ← map_mul]
    exact congrArg _ (Subtype.ext w396367)
  have w694113 : θ' = -ι ⟨x, m⟩ ^ 2 • θ := by
    have h := congrArg (D (Base G.t) _) e1
    rw [Derivation.leibniz, (w905775 _).2, (w004264 _).2, Derivation.map_one_eq_zero, smul_smul, smul_smul,
      add_eq_zero_iff_neg_eq] at h
    refine smul_right_injective _ ((map_ne_zero_iff ι c2).2 d0) ?_
    calc ι (δ ⟨x, m⟩) • θ' = ι ⟨x, m⟩ ^ 3 • (ι ⟨x, m⟩ * ι' (δ' ⟨x⁻¹, m'⟩)) • θ' := by
          rw [smul_smul, ← e2]; congr 1; ring
      _ = ι (δ ⟨x, m⟩) • -ι ⟨x, m⟩ ^ 2 • θ := by
          rw [← h, ← neg_smul, smul_smul, smul_smul]
          congr 1
          linear_combination -(ι ⟨x, m⟩ ^ 2 * ι (δ ⟨x, m⟩)) * e1
  have ga := Scheme.w683706.w809505 c1
  have gb := Scheme.w683706.w809505 w306810
  have la : ∀ z ∈ G.a.opensRange, ∀ b, ι b ∈ w461946 z := fun z hz b =>
    ((hk.sections O _ G.t _ ga).2.1 _).1 (w905775 b).1 z hz
  have lb : ∀ z ∈ G.b.opensRange, ∀ b, ι' b ∈ w461946 z := fun z hz b =>
    ((hk.sections O _ G.t _ gb).2.1 _).1 (w004264 b).1 z hz
  have w511153 : ∀ z ∉ G.a.opensRange, z ∈ G.b.opensRange := fun z => (G.cover.ge (Set.mem_univ z)).resolve_left
  have cc : ∀ a, ι' (algebraMap O _ a) = ι (algebraMap O _ a) := fun a => by
    rw [w997924, w693812, AlgHom.commutes, AlgHom.commutes]
  obtain ⟨u, hu⟩ : ∃ u, u = -ι ⟨x, m⟩ ^ 2 := ⟨_, rfl⟩
  have u0 : u ≠ 0 := hu ▸ neg_ne_zero.2 (pow_ne_zero 2 (right_ne_zero_of_mul_eq_one e1))
  have u1 : u⁻¹ = -ι' ⟨x⁻¹, m'⟩ ^ 2 := by rw [hu, eq_inv_of_mul_eq_one_left e1, inv_neg, inv_pow]
  have w026888 : ∀ z, z ∈ G.a.opensRange ↔ u ∈ w461946 z := fun z => ⟨fun h => hu ▸ neg_mem (pow_mem (la z h _) 2),
    fun h => by_contra fun hz => hz (v688444 hk G.t G.a ga w915672 (neg_mem_iff.1 (hu ▸ h)) fun a =>
      cc a ▸ lb z (w511153 z hz) _)⟩
  have ub : ∀ z, z ∈ G.b.opensRange ↔ u⁻¹ ∈ w461946 z := fun z => ⟨fun h => u1 ▸ neg_mem (pow_mem (lb z h _) 2),
    fun h => by_contra fun hz => hz (v688444 hk G.t G.b gb w688658 (neg_mem_iff.1 (u1 ▸ h)) fun a =>
      cc a ▸ la z (by_contra fun h' => hz (w511153 z h')) _)⟩
  have one : ∀ z : G.X, w784698 z 1 := fun z => ⟨one_ne_zero, one_mem _, by simp⟩
  rw [← hu] at w694113
  obtain ⟨c, w032096, w246440⟩ : ∃ c : G.X → G.X.functionField, (∀ z ∈ G.a.opensRange, c z = 1) ∧ ∀ z ∉ G.a.opensRange, c z = u :=
    ⟨fun z => if z ∈ G.a.opensRange then 1 else u, fun z h => if_pos h, fun z h => if_neg h⟩
  have w226739 : w440953 c := fun y => by
    by_cases hy : y ∈ G.a.opensRange
    · refine ⟨1, one_pos, 1, _, hy, isAffineOpen_opensRange _, fun z => ?_⟩
      by_cases hz : z ∈ G.a.opensRange
      · rw [w032096 z hz, one_pow, div_one]
        exact ⟨one_mem _, iff_of_true hz (one z)⟩
      · rw [w246440 z hz, pow_one, one_div]
        exact ⟨(ub z).1 (w511153 z hz), iff_of_false hz fun h => hz ((w026888 z).2 (inv_inv u ▸ h.2.2))⟩
    · refine ⟨1, one_pos, u, _, w511153 y hy, isAffineOpen_opensRange _, fun z => ?_⟩
      by_cases hz : z ∈ G.a.opensRange
      · rw [w032096 z hz, one_pow, div_one, ub]
        exact ⟨(w026888 z).1 hz, fun h => ⟨u0, (w026888 z).1 hz, h⟩, fun h => h.2.2⟩
      · rw [w246440 z hz, pow_one, div_self u0]
        exact ⟨one_mem _, iff_of_true (w511153 z hz) (one z)⟩
  obtain ⟨U, hU⟩ : ∃ U : G.X → G.X.Opens, ∀ y, y ∈ U y ∧ w290935 G.t (U y) (c y • θ) := by
    refine ⟨fun z => if z ∈ G.a.opensRange then G.a.opensRange else G.b.opensRange, fun y => ?_⟩
    dsimp only
    split_ifs with hy
    · rw [w032096 y hy, one_smul]
      exact ⟨hy, c1⟩
    · rw [w246440 y hy, ← w694113]
      exact ⟨w511153 y hy, w306810⟩
  have hM : w887255 C G.t (e.hom ≫ i) := by
    refine ⟨hpb, w031074, flat ?_ G, w418967, fun y => ?_⟩
    · rw [IsScalarTower.algebraMap_eq O F K]
      exact (algebraMap F K).injective.comp (IsFractionRing.injective O F)
    · obtain ⟨hy, V, h, g, hU, hV, δ, hD, hn, -⟩ := hU y
      exact ⟨U y, δ, hy, V, h, hU, hV, δ, fun _ => rfl, hD, hn⟩
  let : Algebra O C.field := ((algebraMap F C.field).comp (algebraMap O F)).toAlgebra
  have : IsScalarTower O F C.field := .of_algebraMap_eq fun _ => rfl
  exact ⟨C, G.X, G.t, _, ⟨eK⟩, (w474720.w649625 w537204 (w154988 w537204) (w974365 w537204) hM hU).1 w226739⟩

end w439130.w893729.w052580.w746832
