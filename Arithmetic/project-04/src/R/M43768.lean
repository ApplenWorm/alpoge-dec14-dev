import Mathlib
import R.M25534
import R.M92840
import R.M86799
import R.M28118
import R.M14291
import R.M86160
import R.M67315
import R.M88175
import R.M73645
import R.M97060
import R.M04562
import R.M62918
import R.M17658
import R.M18840
import R.M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

private theorem w945361 {X : Scheme.{u}} (U : X.affineOpens) :
    (⊤ : X.IdealSheafData).ideal U = ⊤ := by simp

private theorem w827769 {X Y : Scheme.{u}} (g : X ⟶ Y) (U : Y.affineOpens)
    (V : X.affineOpens) (e : (V : X.Opens) ≤ g ⁻¹ᵁ (U : Y.Opens)) (I J : Y.IdealSheafData) :
    ((I * J).comap g).ideal V = (I.comap g).ideal V * (J.comap g).ideal V := by
  rw [Scheme.IdealSheafData.w513275 (I * J) g U V e,
    Scheme.IdealSheafData.w513275 I g U V e,
    Scheme.IdealSheafData.w513275 J g U V e,
    Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, Ideal.map_mul]

private theorem w986094 {Y : Scheme.{u}} (V : Y.Opens) :
    (⊤ : V.toScheme.Opens) ≤ (Opens.map V.ι.base).obj V := by
  intro x _
  exact x.2

private theorem w248482 {Y : Scheme.{u}} (V : Y.Opens) :
    V.ι.appLE V ⊤ (w986094 V) = V.topIso.inv := by
  simp
  rfl

private theorem w855847 {Y : Scheme.{u}} (V : Y.Opens) :
    Function.Injective (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (w986094 V))) ∧
      Function.Surjective (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (w986094 V))) := by
  rw [w248482]
  exact V.topIso.commRingCatIsoToRingEquiv.symm.bijective

private theorem w833216 {Y : Scheme.{u}} (D : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) (htop : w360251 D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have : IsAffine V.toScheme := hV
  have key := Scheme.IdealSheafData.w513275 D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ (w986094 V)
  rw [← w830706, htop] at key
  have h0 : ((⊤ : V.toScheme.IdealSheafData).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩) = ⊤ := by
    simp
  rw [h0] at key
  have w362322 : Ideal.map (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (w986094 V)))
      (D.ideal ⟨V, hV⟩) = ⊤ := key.symm
  have hbij := w855847 V
  have hcomap : Ideal.comap (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (w986094 V)))
      (Ideal.map (CommRingCat.Hom.hom (V.ι.appLE V ⊤ (w986094 V)))
        (D.ideal ⟨V, hV⟩)) = D.ideal ⟨V, hV⟩ := by
    apply Ideal.comap_map_of_bijective
    exact hbij
  rw [w362322, Ideal.comap_top] at hcomap
  exact hcomap.symm

private theorem w817441 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {V : X.Opens} {m : ℕ} (c : w624375 p V m) (j : Fin m) :
    @w721974 k _ m Γ(X, V) _ c.algebra j = c.v724479 j := by
  rw [w588875, c.w163235, c.w162317]

private theorem w030809 {X : Scheme.{u}} {V V' : X.Opens} (h : V' ≤ V) :
    Scheme.Hom.appTop (X.homOfLE h) ≫ V'.topIso.hom =
      V.topIso.hom ≫ X.presheaf.map (homOfLE h).op := by
  simp
  exact (X.presheaf.map_comp _ _).symm.trans
    ((AlgebraicGeometry.Scheme.w870747 _ _ _).trans (X.presheaf.map_comp _ _))

private theorem w584757 {X : Scheme.{u}} {V V' : X.Opens}
    (hV : IsAffineOpen V) (hV' : IsAffineOpen V') (hle : V' ≤ V) (x : ↥X)
    (hxV : x ∈ V) (w074868 : x ∈ V') (s : Γ(X, V))
    (hs : s ∈ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal) :
    (X.presheaf.map (homOfLE hle).op).hom s ∈ (hV'.primeIdealOf ⟨x, w074868⟩).asIdeal := by
  have hres : X.presheaf.map (homOfLE hle).op ≫ X.presheaf.germ V' x w074868
      = X.presheaf.germ V x hxV := X.presheaf.germ_res (homOfLE hle) x w074868
  have w732136 := congrArg
    (fun φ : Γ(X, V) ⟶ X.presheaf.stalk x => CommRingCat.Hom.hom φ s) hres
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at w732136
  have h1 : X.presheaf.germ V x hxV s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (w684228 hV x hxV s).mpr hs
  refine (w684228 hV' x w074868 _).mp ?_
  show (X.presheaf.germ V' x w074868).hom ((X.presheaf.map (homOfLE hle).op).hom s) ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)
  rw [w732136]
  exact h1

private theorem w719842 {Y W : Scheme.{u}} {k : Type u}
    [Field k] {w864074 : Y ⟶ Spec (CommRingCat.of k)} (g : Y ⟶ W) (U : W.affineOpens) {V : Y.Opens}
    (hV : IsAffineOpen V) (e : V ≤ g ⁻¹ᵁ (U : W.Opens)) {n : ℕ} (c : w624375 w864074 V n) :
    ∀ (F : List W.IdealSheafData) (γ : ℕ → Option (Fin n)),
      (∀ i, ∀ h : i < F.length, γ i = none → w360251 ((F[i]'h).comap g) V = ⊤) →
      (∀ i, ∀ h : i < F.length, ∀ j, γ i = some j →
        w360251 ((F[i]'h).comap g) V = c.w230504 {j}) →
      (∀ i i', i < F.length → i' < F.length → ∀ j, γ i = some j → γ i' = some j → i = i') →
      ∃ J : Finset (Fin n),
        (∀ j ∈ J, ∃ i, ∃ _ : i < F.length, γ i = some j) ∧
        (F.prod.comap g).ideal ⟨V, hV⟩ = Ideal.span {∏ j ∈ J, c.v724479 j} := by
  intro F
  induction F with
  | nil =>
      intro γ _ _ _
      refine ⟨∅, by simp, ?_⟩
      have h1 : (([] : List W.IdealSheafData).prod).comap g = (⊤ : Y.IdealSheafData) := by
        rw [w935319]
        simp
      rw [h1, Finset.prod_empty, Ideal.span_singleton_one]
      exact w945361 _
  | cons D F ih =>
      intro γ hnone hsome hinj
      have hlen : ∀ i, i < F.length → i + 1 < (D :: F).length := by
        intro i hi
        simp only [List.length_cons]
        omega
      have hD0 : (0 : ℕ) < (D :: F).length := by
        simp only [List.length_cons]
        omega
      obtain ⟨J', w137905, hJ'⟩ := ih (fun i => γ (i + 1))
        (fun i h hg => hnone (i + 1) (hlen i h) hg)
        (fun i h j hg => hsome (i + 1) (hlen i h) j hg)
        (fun i i' hi hi' j h1 h2 => by
          have h3 := hinj (i + 1) (i' + 1) (hlen i hi) (hlen i' hi') j h1 h2
          omega)
      have w728137 : ((D :: F).prod.comap g).ideal ⟨V, hV⟩
          = (D.comap g).ideal ⟨V, hV⟩ * ((F.prod).comap g).ideal ⟨V, hV⟩ := by
        rw [w059999]
        exact w827769 g U ⟨V, hV⟩ e D F.prod
      cases w528902 : γ 0 with
      | none =>
          have hD : (D.comap g).ideal ⟨V, hV⟩ = ⊤ :=
            w833216 _ hV (hnone 0 hD0 w528902)
          refine ⟨J', ?_, ?_⟩
          · intro j hj
            obtain ⟨i, hi, w183926⟩ := w137905 j hj
            exact ⟨i + 1, hlen i hi, w183926⟩
          · rw [w728137, hD, hJ', Ideal.top_mul]
      | some w271445 =>
          have hD : (D.comap g).ideal ⟨V, hV⟩ = Ideal.span {c.v724479 w271445} := by
            have h2 := w624375.w301477 c hV (D.comap g) {w271445}
              (hsome 0 hD0 w271445 w528902)
            rw [Finset.coe_singleton, Set.image_singleton] at h2
            exact h2
          have hj0 : w271445 ∉ J' := by
            intro w605340
            obtain ⟨i, hi, w183926⟩ := w137905 w271445 w605340
            have h3 := hinj 0 (i + 1) hD0 (hlen i hi) w271445 w528902 w183926
            omega
          refine ⟨insert w271445 J', ?_, ?_⟩
          · intro j hj
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact ⟨0, hD0, w528902⟩
            · obtain ⟨i, hi, w183926⟩ := w137905 j hj'
              exact ⟨i + 1, hlen i hi, w183926⟩
          · rw [w728137, hD, hJ', Ideal.span_singleton_mul_span_singleton,
              Finset.prod_insert hj0]

theorem w703097 : w100512.{u} := by
  intro k _ W p _ E Z hE w512847 T w473840 hcomp y
  have w674063 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) :=
    w283135 Z E w512847
  have w805141 : AlgebraicGeometry.Smooth (T.ι ≫ (Z.subschemeι ≫ p)) := inferInstance
  obtain ⟨V, hV, hyV, n, c, γ, hγ, w923276, hmem⟩ :=
    w415674 p E hE Z w512847 T w473840 hcomp y
  obtain ⟨U, hyU, hU⟩ : ∃ U : W.Opens, (T.ι ≫ Z.subschemeι).base y ∈ U ∧ IsAffineOpen U := by
    obtain ⟨U, w612980, hxU, -⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens W)
        (show (T.ι ≫ Z.subschemeι).base y ∈ (⊤ : W.Opens) from trivial)
    exact ⟨U, hxU, w612980⟩
  have w133830 : y ∈ (V ⊓ (T.ι ≫ Z.subschemeι) ⁻¹ᵁ U : (T.toScheme).Opens) := ⟨hyV, hyU⟩
  obtain ⟨fs, w858944, hyf⟩ := hV.exists_basicOpen_le ⟨y, w133830⟩ hyV
  obtain ⟨V', hV', w527709, w677765, w782347⟩ :
      ∃ V' : (T.toScheme).Opens, IsAffineOpen V' ∧ V' ≤ V ∧
        V' ≤ (T.ι ≫ Z.subschemeι) ⁻¹ᵁ U ∧ y ∈ V' :=
    ⟨T.toScheme.basicOpen fs, hV.basicOpen fs, le_trans w858944 inf_le_left,
      le_trans w858944 inf_le_right, hyf⟩
  have hγ' : ∀ i, ∀ h : i < E.length,
      (γ i = none → w360251 ((E[i]'h).comap (T.ι ≫ Z.subschemeι)) V' = ⊤) ∧
      (∀ j, γ i = some j →
        w360251 ((E[i]'h).comap (T.ι ≫ Z.subschemeι)) V'
          = (c.v243971 w527709).w230504 {j}) := by
    intro i h
    refine ⟨fun hg => w723250 _ w527709 ((hγ i h).1 hg), fun j hg => ?_⟩
    exact w575961 w527709 c _ {j} ((hγ i h).2 j hg)
  obtain ⟨J₀, w796147, hJ₀⟩ :=
    w719842 (T.ι ≫ Z.subschemeι) ⟨U, hU⟩ hV' w677765
      (c.v243971 w527709) E γ (fun i h => (hγ' i h).1) (fun i h => (hγ' i h).2) w923276
  have w314558 : ∀ j ∈ J₀,
      (c.v243971 w527709).v724479 j ∈ (hV'.primeIdealOf ⟨y, w782347⟩).asIdeal := by
    intro j hj
    obtain ⟨i, hi, w183926⟩ := w796147 j hj
    rw [w947660.w624375.w415454 c w527709 j]
    exact w584757 hV hV' w527709 y hyV w782347 (c.v724479 j) (hmem i hi j w183926)
  have w119689 : Nontrivial ↥(T.toScheme.presheaf.obj (op V')) := by
    rcases subsingleton_or_nontrivial ↥(T.toScheme.presheaf.obj (op V')) with hs | hs
    · exfalso
      refine (hV'.primeIdealOf ⟨y, w782347⟩).isPrime.ne_top ?_
      rw [Ideal.eq_top_iff_one]
      have w754179 : (1 : ↥(T.toScheme.presheaf.obj (op V'))) = 0 := @Subsingleton.elim _ hs 1 0
      rw [w754179]
      exact Submodule.zero_mem _
    · exact hs
  have w985009 : Function.Injective (c.v243971 w527709).v724479 := by
    have h := @w651881 k _ n ↥(T.toScheme.presheaf.obj (op V')) _
      (c.v243971 w527709).algebra ((c.v243971 w527709).w295334 hV') w119689
    intro a b hab
    refine h ?_
    simp only [w817441]
    exact hab
  have w062432 := @w667574 k _ n
    ↥(T.toScheme.presheaf.obj (op V')) _ (c.v243971 w527709).algebra
    ((c.v243971 w527709).w295334 hV') J₀
  simp only [w817441] at w062432
  obtain ⟨N, f, w693958, w570106⟩ :=
    w086651 hV' (c.v243971 w527709) y w782347
      J₀ w314558
  choose ι hι using w693958
  have w642015 : ∀ a ∈ J₀.attach, ∀ b ∈ J₀.attach,
      (fun j : { x // x ∈ J₀ } => ι j.1 j.2) a = (fun j : { x // x ∈ J₀ } => ι j.1 j.2) b →
        a = b := by
    intro a _ b _ hab
    have h1 : (c.v243971 w527709).v724479 a.1 = (c.v243971 w527709).v724479 b.1 := by
      rw [← hι a.1 a.2, ← hι b.1 b.2]
      exact congrArg f hab
    exact Subtype.ext (w985009 h1)
  have w036316 : (∏ i ∈ J₀.attach.image (fun j : { x // x ∈ J₀ } => ι j.1 j.2), f i)
      = ∏ j ∈ J₀, (c.v243971 w527709).v724479 j := by
    rw [Finset.prod_image w642015, ← Finset.prod_attach J₀ (fun j => (c.v243971 w527709).v724479 j)]
    exact Finset.prod_congr rfl fun j _ => hι j.1 j.2
  refine ⟨w398629 (T.ι ≫ (Z.subschemeι ≫ p)) y,
    ⟨V', hV'⟩, w782347, N, f, J₀.attach.image (fun j : { x // x ∈ J₀ } => ι j.1 j.2), w570106, ?_⟩
  rw [Scheme.IdealSheafData.radical_ideal, hJ₀, w062432.radical, w036316]

end w947660

end
