import R.M68094
import P.M53518

noncomputable section

open CategoryTheory AlgebraicGeometry w947660

namespace w439130.w772194.v795747

theorem w191258 : v378907 := by
  obtain ⟨R, hR, -, -⟩ := w649273.{0}
  exact ⟨R, hR⟩

namespace w560590

def w062008 {X : Scheme.{0}} (Q : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ V : X.affineOpens, x ∈ V.1 ∧ ∃ g : Γ(X, V.1), Q.ideal V = Ideal.span {g}

theorem w809203 {X : Scheme.{0}} {x : X} {O : X.Opens} (hx : x ∈ O) :
    ∃ W : X.affineOpens, x ∈ W.1 ∧ W.1 ≤ O := by
  obtain ⟨U, hU, hxU, w683070⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens X) hx
  exact ⟨⟨U, hU⟩, hxU, w683070⟩

theorem w103426 {X : Scheme.{0}} (Q : X.IdealSheafData) {V W : X.affineOpens}
    (h : W.1 ≤ V.1) {g : Γ(X, V.1)} (hg : Q.ideal V = Ideal.span {g}) :
    ∃ g' : Γ(X, W.1), Q.ideal W = Ideal.span {g'} := by
  have e := Scheme.IdealSheafData.w513275 Q (𝟙 X) V W h
  rw [Scheme.IdealSheafData.comap_id, hg, Ideal.map_span, Set.image_singleton] at e
  exact ⟨_, e⟩

theorem w477163 (X : Scheme.{0}) : w062008 (⊤ : X.IdealSheafData) := by
  intro x
  obtain ⟨V, hV⟩ := Scheme.w441420 x
  exact ⟨V, hV, 1, by rw [Ideal.span_singleton_one, Scheme.IdealSheafData.ideal_top]; rfl⟩

theorem w150539 {X : Scheme.{0}} {Q : X.IdealSheafData}
    (h : w700544 Q) : w062008 Q := by
  intro x
  obtain ⟨U, f, hx, -, hf⟩ := h x
  exact ⟨U, hx, f, hf⟩

theorem w062008.mul {X : Scheme.{0}} {Q R : X.IdealSheafData} (hQ : w062008 Q)
    (hR : w062008 R) : w062008 (Q * R) := by
  intro x
  obtain ⟨V₁, hx₁, g₁, h₁⟩ := hQ x
  obtain ⟨V₂, hx₂, g₂, h₂⟩ := hR x
  obtain ⟨W, hxW, hW⟩ := w809203 (show x ∈ V₁.1 ⊓ V₂.1 from ⟨hx₁, hx₂⟩)
  obtain ⟨a, ha⟩ := w103426 Q (hW.trans inf_le_left) h₁
  obtain ⟨b, hb⟩ := w103426 R (hW.trans inf_le_right) h₂
  refine ⟨W, hxW, a * b, ?_⟩
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, ha, hb,
    Ideal.span_singleton_mul_span_singleton]

theorem w062008.v663963 {X Y : Scheme.{0}} {Q : Y.IdealSheafData} (hQ : w062008 Q)
    (f : X ⟶ Y) : w062008 (Q.comap f) := by
  intro x
  obtain ⟨V, hxV, g, hg⟩ := hQ (f x)
  obtain ⟨W, hxW, hW⟩ := w809203 (show x ∈ f ⁻¹ᵁ V.1 from hxV)
  have e := Scheme.IdealSheafData.w513275 Q f V W hW
  rw [hg, Ideal.map_span, Set.image_singleton] at e
  exact ⟨W, hxW, _, e⟩

theorem w036452 {X : Scheme.{0}} [IsReduced X] {Q : X.IdealSheafData}
    (hQ : w062008 Q) (hnz : w378854 Q) : w700544 Q := by
  intro x
  obtain ⟨V, hxV, g, hg⟩ := hQ x
  refine ⟨V, g, hxV, ?_, hg⟩
  have key : ∀ h : Γ(X, V.1), h * g = 0 → h = 0 := by
    intro h hh
    rw [← AlgebraicGeometry.basicOpen_eq_bot_iff]
    by_contra w713276
    obtain ⟨y, hy⟩ : ∃ y, y ∈ X.basicOpen h := by
      by_contra hc
      apply w713276
      ext z
      exact ⟨fun hz => (hc ⟨z, hz⟩).elim, fun hz => hz.elim⟩
    have hsub : ((X.basicOpen h : X.Opens) : Set X) ⊆ (Q.support : Set X) := by
      intro z hz
      have hzV : z ∈ V.1 := X.basicOpen_le h hz
      rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem hzV, hg,
        Scheme.mem_zeroLocus_iff]
      intro f hf hzf
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hf
      rw [Scheme.basicOpen_mul] at hzf
      have h1 : z ∈ X.basicOpen (h * g) := by
        rw [Scheme.basicOpen_mul]
        exact ⟨hz, hzf.2⟩
      rw [hh, Scheme.basicOpen_zero] at h1
      exact h1
    have hC := irreducibleComponent_mem_irreducibleComponents y
    apply hnz _ hC
    intro c hc
    by_contra w645461
    obtain ⟨z, -, w490566, w500641⟩ := hC.1.isPreirreducible _ _ (X.basicOpen h).isOpen
      (Q.support.isClosed.isOpen_compl) ⟨y, mem_irreducibleComponent, hy⟩ ⟨c, hc, w645461⟩
    exact w500641 (hsub w490566)
  rw [mem_nonZeroDivisors_iff]
  exact ⟨fun h hh => key h (by rw [mul_comm]; exact hh), key⟩

theorem w909994 {X X₁ : Scheme.{0}} [IsNoetherian X₁] (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    π ⁻¹' (D.support : Set X) ⊆
      ((w138317 π Z D).support : Set X₁) ∪ ((Z.comap π).support : Set X₁) := by
  intro y hy
  by_cases w687878 : y ∈ (Z.comap π).support
  · exact Or.inr w687878
  · left
    have hyU : y ∈ w357036 π Z := by
      rw [← SetLike.mem_coe, w484713]
      exact w687878
    have h1 : (⟨y, hyU⟩ : (w357036 π Z).toScheme) ∈
        ((D.comap π).comap (w357036 π Z).ι).support := by
      exact Scheme.IdealSheafData.w987728.mpr
        (Scheme.IdealSheafData.w987728.mpr hy)
    rw [← w771216 π Z D] at h1
    exact Scheme.IdealSheafData.w987728.mp h1

theorem w068895 {X : Scheme.{0}} (L : List X.IdealSheafData) :
    (L.prod.support : Set X) = ⋃ D ∈ L, (D.support : Set X) := by
  induction L with
  | nil =>
      simp [Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.support_top]
  | cons D L ih =>
      rw [List.prod_cons, Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup, ih]
      simp

theorem w400677 {W Y : Scheme.{0}} (φ : Y ⟶ W) [IsIso φ] (D : W.IdealSheafData)
    (h : w628910 (D.comap φ).radical) : w628910 D.radical := by
  have e : D.radical.comap φ = (D.comap φ).radical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support (I := D),
      w498932,
      ← Scheme.IdealSheafData.vanishingIdeal_support (I := D.comap φ)]
    congr 1
    apply SetLike.ext'
    ext z
    rw [w396812]
    exact Scheme.IdealSheafData.w987728.symm
  refine w628910.w103356 _ (fun _ : PUnit.{1} => Y) (fun _ => φ)
    (fun _ => inferInstance) ?_ (fun _ => by rw [e]; exact h)
  intro x
  refine ⟨PUnit.unit, (inv φ) x, ?_⟩
  rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
  rfl

theorem w475394 {k : Type} [Field k] {W : Scheme.{0}} (p : W ⟶ Spec (CommRingCat.of k))
    [Smooth p] (E : List W.IdealSheafData) (hE : w059955 p E) : w628910 E.prod.radical := by
  have w512847 : w537593 p (⊥ : W.IdealSheafData) E := by
    intro x _
    obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hE.2 x
    refine ⟨U, hxU, m, c, a, ∅, h1, h2, h3, ?_⟩
    rw [w830706, w624375.w165618, w864848]
    simp
  haveI : IsIso (⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).ι := by
    rw [← Scheme.topIso_hom]
    infer_instance
  have hcomp : ∀ D ∈ E, ∀ C ∈ irreducibleComponents
      ↥(⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).toScheme,
      ¬ (((⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).ι ≫
        (⊥ : W.IdealSheafData).subschemeι).base '' C ⊆ (D.support : Set W)) := by
    intro D hD C hC w102701
    have hc : w700544 (D.comap (asIso ((⊤ : (⊥ : W.IdealSheafData).subscheme.Opens).ι ≫
        (⊥ : W.IdealSheafData).subschemeι)).hom) :=
      (hE.1 D hD).1.w619923 _
    apply hc.w681368 hC
    intro c w772902
    exact Scheme.IdealSheafData.w987728.mpr (w102701 ⟨c, w772902, rfl⟩)
  have h := w703097 k W p E ⊥ hE w512847 ⊤
    (by rw [TopologicalSpace.Opens.coe_top]; exact isClosed_univ) hcomp
  exact w400677 _ _ h

end w560590

open w560590 in
theorem w118091 : v137734 := by
  intro k _ _ X f _ _ _ J w513829
  haveI : IsNoetherian X := w811734 f
  have w149917 : (J.support : Set X) ≠ Set.univ := by
    intro h
    apply w513829
    rw [← Scheme.IdealSheafData.support_eq_top_iff]
    exact SetLike.ext' (by rw [h, TopologicalSpace.Closeds.coe_top])
  have hnz : w378854 J := w461469 J w149917
  have hE : w059955 f ([] : List X.IdealSheafData) := w215506 f
  let s := w650186.{0} k X f J hnz [] hE
  have htop : s.ideal s.length = ⊤ :=
    w183916.w666222 k X f J hnz [] hE
  let U₀ : X.Opens := J.support.compl
  have inv : ∀ i, i ≤ s.length → ∃ Q : (s.v482225 i).IdealSheafData,
      J.comap (s.w011900 i) = Q * s.ideal i ∧ w062008 Q ∧
      w378854 (J.comap (s.w011900 i)) ∧
      (Q.support : Set (s.v482225 i)) ⊆ ⋃ D ∈ s.boundary i, (D.support : Set (s.v482225 i)) ∧
      (⋃ D ∈ s.boundary i, (D.support : Set (s.v482225 i))) ⊆
        (s.w011900 i) ⁻¹' (J.support : Set X) ∧
      ∃ g : U₀.toScheme ⟶ s.v482225 i, g ≫ s.w011900 i = U₀.ι := by
    intro i
    induction i with
    | zero =>
        intro _
        refine ⟨⊤, ?_, w477163 _, ?_, ?_, ?_, ?_⟩
        · rw [s.w263128, Scheme.IdealSheafData.top_mul]
        · rw [w129261.w019596]
          exact w393985 s.isoZero J hnz
        · simp [Scheme.IdealSheafData.support_top]
        · rw [s.boundary_zero]
          simp
        · refine ⟨U₀.ι ≫ s.isoZero.inv, ?_⟩
          rw [w129261.w019596, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    | succ i ih =>
        intro hi
        have hlt : i < s.length := hi
        obtain ⟨Q, hQ, w297989, w706638, w290141, w517688, g, hg⟩ := ih hlt.le
        haveI : IsNoetherian (s.v482225 (i + 1)) := s.w052950 (i + 1) hi
        have hb : w718279 (s.w058096 i) (s.center i) := s.tow129261.w836267 i hlt
        have hcomp : J.comap (s.w011900 (i + 1)) =
            (J.comap (s.w011900 i)).comap (s.w058096 i) := by
          rw [w129261.w877406, Scheme.IdealSheafData.comap_comp]
        have w781847 : ((s.center i).support : Set (s.v482225 i)) ⊆
            (s.w011900 i) ⁻¹' (J.support : Set X) := by
          intro y hy
          have h1 : y ∈ (s.ideal i).support :=
            Scheme.IdealSheafData.support_antitone (s.w589360 i hlt) hy
          have h2 : y ∈ (J.comap (s.w011900 i)).support := by
            rw [hQ, ← SetLike.mem_coe, Scheme.IdealSheafData.support_mul,
              TopologicalSpace.Closeds.coe_sup]
            exact Or.inr h1
          exact Scheme.IdealSheafData.w987728.mp h2
        refine ⟨Q.comap (s.w058096 i) * w642662 (s.w058096 i) (s.center i),
          ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hcomp, hQ, Scheme.IdealSheafData.w918994, ← s.w723795 i hlt, mul_assoc]
        · exact (w297989.v663963 _).mul
            (w150539 (w861720 hb))
        · rw [hcomp]
          exact w887952 w653086
            (s.w058096 i) (s.center i) hb 0 _ _ (by rw [pow_zero, one_mul]) w706638
        · intro y hy
          rw [SetLike.mem_coe, ← SetLike.mem_coe, Scheme.IdealSheafData.support_mul,
            TopologicalSpace.Closeds.coe_sup, Set.mem_union] at hy
          rw [s.w014886 i hlt]
          have w647923 : w642662 (s.w058096 i) (s.center i) ∈
              (s.boundary i).map (w138317 (s.w058096 i) (s.center i)) ++
                [w642662 (s.w058096 i) (s.center i)] :=
            List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
          rcases hy with hy | hy
          · have hy' : s.w058096 i y ∈ ⋃ D ∈ s.boundary i, (D.support : Set (s.v482225 i)) :=
              w290141 (Scheme.IdealSheafData.w987728.mp hy)
            obtain ⟨D, hD, w492350⟩ := Set.mem_iUnion₂.mp hy'
            rcases w909994 (s.w058096 i) (s.center i) D w492350 with h | h
            · exact Set.mem_iUnion₂.mpr ⟨_, List.mem_append.mpr
                (Or.inl (List.mem_map.mpr ⟨D, hD, rfl⟩)), h⟩
            · exact Set.mem_iUnion₂.mpr ⟨_, w647923, h⟩
          · exact Set.mem_iUnion₂.mpr ⟨_, w647923, hy⟩
        · rw [s.w014886 i hlt]
          intro y hy
          obtain ⟨D', hD', w448733⟩ := Set.mem_iUnion₂.mp hy
          rw [w129261.w877406, Set.mem_preimage, Scheme.Hom.comp_apply]
          rcases List.mem_append.mp hD' with hD' | hD'
          · obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hD'
            have h1 := w376465.w264097 (s.w058096 i)
              (s.center i) D w448733
            exact w517688 (Set.mem_iUnion₂.mpr ⟨D, hD, h1⟩)
          · rw [List.mem_singleton] at hD'
            subst hD'
            rw [w319826] at w448733
            exact w781847 (Scheme.IdealSheafData.w987728.mp w448733)
        · have w631137 : (s.center i).comap g = ⊤ := by
            rw [Scheme.IdealSheafData.w241542]
            ext u
            simp only [Set.mem_empty_iff_false, iff_false]
            intro hu
            have h1 := w781847 (Scheme.IdealSheafData.w987728.mp hu)
            have h2 : s.w011900 i (g u) = U₀.ι u := by
              rw [← Scheme.Hom.comp_apply, hg]
            rw [Set.mem_preimage, h2] at h1
            exact u.2 h1
          have w846563 : w700544 ((s.center i).comap g) := by
            rw [w631137]
            exact w262084 _
          obtain ⟨h', hh', -⟩ := hb.2 U₀.toScheme g w846563
          refine ⟨h', ?_⟩
          rw [w129261.w877406, ← Category.assoc, hh', hg]
  obtain ⟨Q, hQ, w297989, w128491, w290141, w517688, g, -⟩ := inv s.length le_rfl
  rw [htop, Scheme.IdealSheafData.mul_top] at hQ
  have w387345 : Smooth (s.tow129261.v387898 ≫ f) := by
    have := s.w648523 s.length le_rfl
    rwa [w165114.w883308, ← w129261.w440137] at this
  haveI : IsReduced s.tow129261.top := w555145 _ w387345
  have hB : w059955 (s.tow129261.v387898 ≫ f) (s.boundary s.length) := by
    have := s.w708461 hE s.length le_rfl
    rwa [w165114.w883308, ← w129261.w440137] at this
  refine ⟨s.tow129261, ?_, w387345, ?_, ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x : X, x ∉ (J.support : Set X) := by
      by_contra hc
      push_neg at hc
      exact w149917 (Set.eq_univ_of_forall hc)
    exact ⟨g ⟨x, hx⟩⟩
  · rw [w129261.w440137, hQ]
    refine w036452 w297989 ?_
    rw [← hQ]
    exact w128491
  · have hsupp : (((s.boundary s.length).prod).support : Set s.tow129261.top) =
        s.tow129261.v387898 ⁻¹' (J.support : Set X) := by
      rw [w068895, w129261.w440137]
      refine Set.Subset.antisymm w517688 ?_
      intro y hy
      apply w290141
      have h1 : y ∈ (J.comap (s.w011900 s.length)).support :=
        Scheme.IdealSheafData.w987728.mpr hy
      rwa [hQ] at h1
    rw [w852578 _ _ _ hsupp]
    exact w475394 _ _ hB

end w439130.w772194.v795747
