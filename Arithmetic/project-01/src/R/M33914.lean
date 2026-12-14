import Mathlib
import R.M25534
import R.M61719
import R.M68617
import R.M78761
import R.M86160
import R.M67315
import R.M88175
import R.M95398
import R.M81565
import R.M69633
import R.M97060
import R.M04562
import R.M32175
import R.M33473
import R.M26590
import R.M29073
import R.M17658
import R.M18840
import R.M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

section w605853

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}

private theorem w370435 {Y Q : Scheme.{u}} (f : Y ⟶ Q) {A B : Q.Opens}
    (h : B ≤ A) (h' : f ⁻¹ᵁ B ≤ f ⁻¹ᵁ A) (z : Γ(Q, A)) :
    (f.appLE B (f ⁻¹ᵁ B) le_rfl).hom ((Q.presheaf.map (homOfLE h).op).hom z)
      = (Y.presheaf.map (homOfLE h').op).hom ((f.appLE A (f ⁻¹ᵁ A) le_rfl).hom z) := by
  have key : Q.presheaf.map (homOfLE h).op ≫ f.appLE B (f ⁻¹ᵁ B) le_rfl
      = f.appLE A (f ⁻¹ᵁ A) le_rfl ≫ Y.presheaf.map (homOfLE h').op := by
    rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
  have h2 := congrArg (fun φ : Γ(Q, A) ⟶ Γ(Y, f ⁻¹ᵁ B) => CommRingCat.Hom.hom φ z) key
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  exact h2

end w605853

section w766026

variable {X : Scheme.{u}}

theorem w660585 {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hVU : V ≤ U) {x : X} (hx : x ∈ V) (f : Γ(X, U)) :
    (X.presheaf.map (homOfLE hVU).op).hom f ∈ (hV.primeIdealOf ⟨x, hx⟩).asIdeal ↔
      f ∈ (hU.primeIdealOf ⟨x, hVU hx⟩).asIdeal := by
  have hbo : X.basicOpen ((X.presheaf.map (homOfLE hVU).op).hom f) = V ⊓ X.basicOpen f := by
    simp
  constructor
  · intro hmem
    by_contra hf
    have hxb : x ∈ X.basicOpen f := w438598 hU (hVU hx) f hf
    refine w578586 hV hx _ hmem ?_
    rw [hbo]
    exact ⟨hx, hxb⟩
  · intro hmem
    by_contra hf
    have hxb : x ∈ X.basicOpen ((X.presheaf.map (homOfLE hVU).op).hom f) :=
      w438598 hV hx _ hf
    rw [hbo] at hxb
    exact w578586 hU (hVU hx) f hmem hxb.2

end w766026

section w456558

variable {k : Type*} [CommRing k] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem w919723 {B : Type*} [CommRing B] [Algebra k B]
    (δ : ι → Derivation k B B) (v x : ι → B) (m : Ideal B)
    (h : ∀ b : ι, v b = 1 ∨ x b ∈ m) :
    (Matrix.of fun a b : ι => δ a (v b * x b)).det
        - (Matrix.of fun a b : ι => δ a (x b)).det * ∏ b : ι, v b ∈ m := by
  have w841431 : (Matrix.of fun a b : ι => (Ideal.Quotient.mk m) (δ a (v b * x b)))
      = (Matrix.of fun a b : ι => (Ideal.Quotient.mk m) (δ a (x b)))
        * Matrix.diagonal (fun b : ι => (Ideal.Quotient.mk m) (v b)) := by
    ext a b
    rcases h b with w573381 | hxb
    · simp [Matrix.mul_diagonal, w573381]
    · have hx0 : (Ideal.Quotient.mk m) (x b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hxb
      simp [Matrix.mul_diagonal, Derivation.leibniz, hx0, mul_comm]
  have h1 : (Ideal.Quotient.mk m) (Matrix.of fun a b : ι => δ a (v b * x b)).det
      = (Matrix.of fun a b : ι => (Ideal.Quotient.mk m) (δ a (v b * x b))).det := by
    rw [RingHom.map_det]
    rfl
  have h2 : (Ideal.Quotient.mk m) (Matrix.of fun a b : ι => δ a (x b)).det
      = (Matrix.of fun a b : ι => (Ideal.Quotient.mk m) (δ a (x b))).det := by
    rw [RingHom.map_det]
    rfl
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_prod, h1, h2, w841431,
    Matrix.det_mul, Matrix.det_diagonal, sub_self]

theorem w443158 {R S : Type*} [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (q : R →+* S) (δ : ι → Derivation k R R)
    (δ' : ι → Derivation k S S)
    (w119278 : ∀ (a : ι) (r : R), q (δ a r) = δ' a (q r))
    (f : ι → R) (v : ι → Sˣ) (x : ι → S)
    (hf : ∀ b : ι, q (f b) = (v b : S) * x b)
    (m : Ideal S) (hm : m ≠ ⊤)
    (h : ∀ b : ι, v b = 1 ∨ x b ∈ m)
    (w557112 : IsUnit (Matrix.of fun a b : ι => δ' a (x b)).det) :
    (Matrix.of fun a b : ι => δ a (f b)).det ∉ Ideal.comap q m := by
  intro hcon
  rw [Ideal.mem_comap] at hcon
  have w841431 : q.mapMatrix (Matrix.of fun a b : ι => δ a (f b))
      = Matrix.of fun a b : ι => δ' a ((v b : S) * x b) := by
    ext a b
    show q (δ a (f b)) = δ' a ((v b : S) * x b)
    rw [w119278, hf]
  have hq : q (Matrix.of fun a b : ι => δ a (f b)).det
      = (Matrix.of fun a b : ι => δ' a ((v b : S) * x b)).det := by
    rw [RingHom.map_det, w841431]
  rw [hq] at hcon
  have hv1 : ∀ b : ι, ((v b : S)) = 1 ∨ x b ∈ m := by
    intro b
    rcases h b with hb | hb
    · exact Or.inl (by rw [hb, Units.val_one])
    · exact Or.inr hb
  have h3 := w919723 (k := k) δ' (fun b : ι => ((v b : S))) x m hv1
  have h4 : (Matrix.of fun a b : ι => δ' a (x b)).det * ∏ b : ι, ((v b : S)) ∈ m := by
    have h5 := Ideal.sub_mem m hcon h3
    simpa using h5
  have hp : IsUnit (∏ b : ι, ((v b : S))) :=
    Finset.prod_induction (fun b : ι => ((v b : S))) IsUnit (fun r s hr hs => hr.mul hs)
      isUnit_one fun b _ => (v b).isUnit
  exact hm (Ideal.eq_top_of_isUnit_mem m h4 (w557112.mul hp))

end w456558

section w456823

theorem w334952 (k : Type*) [CommRing k] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (S : Type*) [CommRing S] [Algebra (MvPolynomial ι k) S] [Algebra k S]
    [IsScalarTower k (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (w : ι → S) :
    (w165449.v928173 k ι S).det
        (fun i : ι => KaehlerDifferential.D k S (w i)) =
      (Matrix.of fun i j : ι => w165449.w175951 k ι S i (w j)).det := by
  have hM : (w165449.v928173 k ι S).toMatrix
        (fun i : ι => KaehlerDifferential.D k S (w i))
      = Matrix.of fun i j : ι => w165449.w175951 k ι S i (w j) := by
    ext i j
    simp only [Matrix.of_apply, Module.Basis.toMatrix_apply]
    rw [w165449.w329764]
  rw [Module.Basis.det_apply, hM]

end w456823

section w198344

private theorem w550326 {Y Q : Scheme.{u}} (f : Y ⟶ Q) {U : Q.Opens}
    (hU : IsAffineOpen U) (hW : IsAffineOpen (f ⁻¹ᵁ U)) {y : Y} (hy : y ∈ f ⁻¹ᵁ U) :
    (hU.primeIdealOf ⟨f.base y, hy⟩).asIdeal
      = Ideal.comap (Scheme.Hom.app f U).hom (hW.primeIdealOf ⟨y, hy⟩).asIdeal := by
  have hbo : ∀ s : Γ(Q, U),
      f ⁻¹ᵁ Q.basicOpen s = Y.basicOpen ((Scheme.Hom.app f U).hom s) := by
    intro s
    simp
  ext s
  simp only [Ideal.mem_comap]
  constructor
  · intro hs
    by_contra hcon
    have hyb : y ∈ Y.basicOpen ((Scheme.Hom.app f U).hom s) :=
      w438598 hW hy _ hcon
    rw [← hbo s] at hyb
    exact w578586 hU hy s hs hyb
  · intro hs
    by_contra hcon
    have hxb : f.base y ∈ Q.basicOpen s :=
      w438598 hU hy s hcon
    have hyb : y ∈ f ⁻¹ᵁ Q.basicOpen s := hxb
    rw [hbo s] at hyb
    exact w578586 hW hy _ hs hyb

private theorem w039756 {Q : Scheme.{u}} (H : Q.IdealSheafData)
    {x : ↥Q} (hx : x ∈ H.support) : ∃ y : ↥H.subscheme, H.subschemeι.base y = x :=
  (Scheme.IdealSheafData.range_subschemeι H).ge hx

private theorem w349899 {Q : Scheme.{u}} (H : Q.IdealSheafData) {U : Q.Opens}
    (hU : IsAffineOpen U) (V : H.subscheme.Opens) {y : ↥H.subscheme}
    (hyU : y ∈ H.subschemeι ⁻¹ᵁ U) (hyV : y ∈ V) :
    ∃ f : Γ(Q, U), y ∈ H.subschemeι ⁻¹ᵁ (Q.basicOpen f) ∧
      H.subschemeι ⁻¹ᵁ (Q.basicOpen f) ≤ V ∧ Q.basicOpen f ≤ U := by
  have w799750 : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := w044898 H hU
  obtain ⟨g, w053551, hyg⟩ :=
    w799750.exists_basicOpen_le (⟨y, ⟨hyV, hyU⟩⟩ : ↥(V ⊓ H.subschemeι ⁻¹ᵁ U)) hyU
  obtain ⟨f, hf⟩ := Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩ g
  have hpre : H.subschemeι ⁻¹ᵁ (Q.basicOpen f) = H.subscheme.basicOpen g := by
    rw [← hf]
    simp
  refine ⟨f, ?_, ?_, Q.basicOpen_le f⟩
  · rw [hpre]
    exact hyg
  · rw [hpre]
    exact le_trans w053551 inf_le_left

private theorem w880088 {R : Type*} [CommRing R] {ι : Type*} (s : Set ι)
    (a b : ι → R) (h : ∀ i ∈ s, ∃ u : R, IsUnit u ∧ a i = u * b i) :
    Ideal.span (a '' s) = Ideal.span (b '' s) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro z ⟨i, hi, rfl⟩
    obtain ⟨u, -, hu⟩ := h i hi
    rw [hu]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)
  · rw [Ideal.span_le]
    rintro z ⟨i, hi, rfl⟩
    obtain ⟨u, hunit, hu⟩ := h i hi
    obtain ⟨u', hu'⟩ := hunit.exists_left_inv
    have hb : b i = u' * a i := by
      rw [hu, ← mul_assoc, hu', one_mul]
    rw [hb]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, hi, rfl⟩)

private theorem w720100 {n m : ℕ} (hnm : m + 1 = n) (j₀ : Fin n) (len : ℕ)
    (γ : ℕ → Option (Fin n)) (a' : ℕ → Option (Fin m))
    (w923276 : ∀ i i' : ℕ, i < len → i' < len → ∀ j : Fin n,
      γ i = some j → γ i' = some j → i = i')
    (w069872 : ∀ i i' : ℕ, i < len → i' < len → ∀ b : Fin m,
      a' i = some b → a' i' = some b → i = i')
    (w095346 : ∀ i : ℕ, i < len → γ i ≠ some j₀)
    (w319936 : ∀ i : ℕ, i < len → ∀ j : Fin n, γ i = some j → ∃ b : Fin m, a' i = some b) :
    ∃ ρ : Fin m ≃ {j : Fin n // j ≠ j₀},
      ∀ i : ℕ, i < len → ∀ (j : Fin n) (b : Fin m), γ i = some j → a' i = some b →
        ((ρ b : Fin n) = j) := by
  classical
  have hQ : ∀ w403562 : {w403562 : {j : Fin n // j ≠ j₀} //
        ∃ i, i < len ∧ γ i = some ((w403562 : {j : Fin n // j ≠ j₀}) : Fin n)},
      ∃ b : Fin m, ∀ i, i < len →
        γ i = some (((w403562 : {j : Fin n // j ≠ j₀}) : Fin n)) → a' i = some b := by
    rintro ⟨w403562, i₀, hi₀, w730233⟩
    obtain ⟨b, hb⟩ := w319936 i₀ hi₀ _ w730233
    refine ⟨b, ?_⟩
    intro i hi hγ
    have : i₀ = i := w923276 i₀ i hi₀ hi _ w730233 hγ
    rw [← this]
    exact hb
  choose g hg using hQ
  have hginj : Function.Injective g := by
    intro j₁ j₂ w163131
    obtain ⟨i₁, hi₁, he₁⟩ := j₁.2
    obtain ⟨i₂, hi₂, he₂⟩ := j₂.2
    have h1 := hg j₁ i₁ hi₁ he₁
    have h2 : a' i₂ = some (g j₁) := by
      rw [w163131]
      exact hg j₂ i₂ hi₂ he₂
    have hii : i₁ = i₂ := w069872 i₁ i₂ hi₁ hi₂ (g j₁) h1 h2
    subst hii
    have : (some (((j₁ : {j : Fin n // j ≠ j₀}) : Fin n)))
        = some (((j₂ : {j : Fin n // j ≠ j₀}) : Fin n)) := by rw [← he₁, ← he₂]
    exact Subtype.ext (Subtype.ext (Option.some.inj this))
  have he1 : ∃ e1 : {w403562 : {j : Fin n // j ≠ j₀} //
        ∃ i, i < len ∧ γ i = some ((w403562 : {j : Fin n // j ≠ j₀}) : Fin n)}
      ≃ {b : Fin m // ∃ w403562, g w403562 = b}, ∀ w403562, ((e1 w403562 : {b : Fin m // ∃ w403562, g w403562 = b}) : Fin m)
        = g w403562 := by
    refine ⟨Equiv.ofBijective (fun w403562 => ⟨g w403562, ⟨w403562, rfl⟩⟩) ⟨?_, ?_⟩, fun w403562 => rfl⟩
    · intro a b hab
      exact hginj (congrArg Subtype.val hab)
    · rintro ⟨b, w403562, rfl⟩
      exact ⟨w403562, rfl⟩
  obtain ⟨e1, w129283⟩ := he1
  have w990578 : Fintype.card {j : Fin n // j ≠ j₀} = m := by
    have h1 : Fintype.card {j : Fin n // ¬ (j = j₀)}
        = Fintype.card (Fin n) - Fintype.card {j : Fin n // j = j₀} :=
      Fintype.card_subtype_compl _
    have h2 : Fintype.card {j : Fin n // j ≠ j₀} = n - 1 := by
      rw [show Fintype.card {j : Fin n // j ≠ j₀}
          = Fintype.card {j : Fin n // ¬ (j = j₀)} from rfl, h1, Fintype.card_subtype_eq,
        Fintype.card_fin]
    omega
  have hA : Fintype.card {w403562 : {j : Fin n // j ≠ j₀} //
        ¬ ∃ i, i < len ∧ γ i = some ((w403562 : {j : Fin n // j ≠ j₀}) : Fin n)}
      = Fintype.card {j : Fin n // j ≠ j₀}
        - Fintype.card {w403562 : {j : Fin n // j ≠ j₀} //
            ∃ i, i < len ∧ γ i = some ((w403562 : {j : Fin n // j ≠ j₀}) : Fin n)} :=
    Fintype.card_subtype_compl _
  have hB : Fintype.card {b : Fin m // ¬ ∃ w403562, g w403562 = b}
      = Fintype.card (Fin m) - Fintype.card {b : Fin m // ∃ w403562, g w403562 = b} :=
    Fintype.card_subtype_compl _
  have w568529 := Fintype.card_congr e1
  have w331605 : Fintype.card (Fin m) = m := Fintype.card_fin m
  have hcompl : Fintype.card {w403562 : {j : Fin n // j ≠ j₀} //
        ¬ ∃ i, i < len ∧ γ i = some ((w403562 : {j : Fin n // j ≠ j₀}) : Fin n)}
      = Fintype.card {b : Fin m // ¬ ∃ w403562, g w403562 = b} := by
    omega
  have e2 := Fintype.equivOfCardEq hcompl
  obtain ⟨σ, hσ⟩ : ∃ σ : {j : Fin n // j ≠ j₀} ≃ Fin m,
      ∀ (w403562 : {j : Fin n // j ≠ j₀})
        (hQ : ∃ i, i < len ∧ γ i = some ((w403562 : Fin n))), σ w403562 = g ⟨w403562, hQ⟩ := by
    refine ⟨(Equiv.sumCompl (fun w403562 : {j : Fin n // j ≠ j₀} =>
        ∃ i, i < len ∧ γ i = some ((w403562 : Fin n)))).symm.trans
      ((e1.sumCongr e2).trans (Equiv.sumCompl (fun b : Fin m => ∃ w403562, g w403562 = b))), ?_⟩
    intro w403562 hQ
    have hsymm : (Equiv.sumCompl (fun w403562 : {j : Fin n // j ≠ j₀} =>
        ∃ i, i < len ∧ γ i = some ((w403562 : Fin n)))).symm w403562 = Sum.inl ⟨w403562, hQ⟩ := by
      apply (Equiv.sumCompl _).injective
      rw [Equiv.apply_symm_apply]
      rfl
    show (Equiv.sumCompl (fun b : Fin m => ∃ w403562, g w403562 = b))
      ((e1.sumCongr e2) ((Equiv.sumCompl (fun w403562 : {j : Fin n // j ≠ j₀} =>
        ∃ i, i < len ∧ γ i = some ((w403562 : Fin n)))).symm w403562)) = g ⟨w403562, hQ⟩
    rw [hsymm]
    show ((e1 ⟨w403562, hQ⟩ : {b : Fin m // ∃ w403562, g w403562 = b}) : Fin m) = g ⟨w403562, hQ⟩
    exact w129283 ⟨w403562, hQ⟩
  refine ⟨σ.symm, ?_⟩
  intro i hi j b hγ hb
  have w717114 : j ≠ j₀ := by
    intro hcon
    exact w095346 i hi (by rw [hγ, hcon])
  have w871645 : ∃ i', i' < len ∧ γ i' = some (((⟨j, w717114⟩ : {j : Fin n // j ≠ j₀}) : Fin n)) :=
    ⟨i, hi, hγ⟩
  have hgb : g ⟨⟨j, w717114⟩, w871645⟩ = b :=
    Option.some.inj ((hg ⟨⟨j, w717114⟩, w871645⟩ i hi hγ).symm.trans hb)
  have w359668 : σ ⟨j, w717114⟩ = b := by
    rw [hσ ⟨j, w717114⟩ w871645, hgb]
  have hfin : σ.symm b = ⟨j, w717114⟩ := by
    rw [← w359668, Equiv.symm_apply_apply]
  exact congrArg Subtype.val hfin

end w198344

section w353198

variable {X : Scheme.{u}} {k : Type u} [Field k]

private theorem w454171 {p : X ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.Smooth p]
    {U : X.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : w624375 p U n)
    (H : X.IdealSheafData) [AlgebraicGeometry.Smooth (H.subschemeι ≫ p)] (j₀ : Fin n)
    (hH : w360251 H U = c.w230504 {j₀})
    (i : Fin (n - ({j₀} : Finset (Fin n)).card)) (r : Γ(X, U)) :
    (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
        (w666417 hU c (w677404 n {j₀} i) r)
      = w666417 (w044898 H hU)
          (c.w417310 hU H {j₀} hH) i
          ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom r) := by
  classical
  have w799750 : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := w044898 H hU
  let w688176 : Algebra k Γ(X, U) := w574930 k p U
  let w496009 : Algebra k Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) :=
    w574930 k (H.subschemeι ≫ p) (H.subschemeι ⁻¹ᵁ U)
  let w599380 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
  have w470824 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.v648322
  have w880724 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
    c.w808649 hU
  let w650327 : Algebra
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) := (c.w417310 hU H {j₀} hH).algebra
  have w126652 : IsScalarTower k
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) := (c.w417310 hU H {j₀} hH).v648322
  have w934648 : Algebra.FormallyEtale
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) :=
    (c.w417310 hU H {j₀} hH).w808649 w799750
  have hcomm : ∀ a : k,
      (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (algebraMap k Γ(X, U) a)
        = algebraMap k Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) a := by
    intro a
    exact w115742 k p H.subschemeι U (H.subschemeι ⁻¹ᵁ U) le_rfl a
  let π : Γ(X, U) →ₐ[k] Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) :=
    { (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom with commutes' := hcomm }
  have w094235 : Function.Surjective π := by
    intro z
    obtain ⟨w, hw⟩ := Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩ z
    refine ⟨w, ?_⟩
    show (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom w = z
    rw [Scheme.Hom.appLE_eq_app]
    exact hw
  have w441061 : RingHom.ker π.toRingHom = Ideal.span ({c.v724479 j₀} : Set Γ(X, U)) := by
    have h1 : RingHom.ker (Scheme.Hom.app H.subschemeι U).hom = H.ideal ⟨U, hU⟩ :=
      Scheme.IdealSheafData.ker_subschemeι_app H ⟨U, hU⟩
    have h2 : H.ideal ⟨U, hU⟩
        = Ideal.span (c.v724479 '' ((({j₀} : Finset (Fin n))) : Set (Fin n))) :=
      c.w301477 hU H {j₀} hH
    have h3 : (c.v724479 '' ((({j₀} : Finset (Fin n))) : Set (Fin n)))
        = ({c.v724479 j₀} : Set Γ(X, U)) := by
      simp
    show RingHom.ker (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom = _
    rw [Scheme.Hom.appLE_eq_app, h1, h2, h3]
  have w713276 : w677404 n {j₀} i ≠ j₀ := by
    have hnm := w246968 n {j₀} i
    simpa using hnm
  have hD0 : (w165449.w175951 k (ULift.{u} (Fin n)) Γ(X, U)
      (ULift.up (w677404 n {j₀} i))) (c.v724479 j₀) = 0 := by
    rw [← c.w603858 j₀]
    refine w165449.w484034 k (ULift.{u} (Fin n)) Γ(X, U)
      (ULift.up (w677404 n {j₀} i)) (ULift.up j₀) ?_
    intro hcon
    exact w713276 (congrArg ULift.down hcon)
  set δ := w165449.w175951 k (ULift.{u} (Fin n)) Γ(X, U)
      (ULift.up (w677404 n {j₀} i)) with w930953
  set δ' := w981223 π w094235 (c.v724479 j₀) w441061 δ hD0 with w975505
  have hdesc : ∀ z : Γ(X, U), δ' (π z) = π (δ z) := fun z =>
    w545335 π w094235 (c.v724479 j₀) w441061 δ hD0 z
  have w107972 : ∀ b : ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)),
      δ' (w165449.v724479 k (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) b)
        = if b = ULift.up i then (1 : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U)) else 0 := by
    intro b
    have hcb : w165449.v724479 k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) b
        = (c.w417310 hU H {j₀} hH).v724479 b.down :=
      (c.w417310 hU H {j₀} hH).w603858 b.down
    have hcd : (c.w417310 hU H {j₀} hH).v724479 b.down
        = π (c.v724479 (w677404 n {j₀} b.down)) :=
      w624375.w275204 c hU H {j₀} hH b.down
    rw [hcb, hcd, hdesc]
    by_cases hb : b.down = i
    · have h1 : δ (c.v724479 (w677404 n {j₀} b.down)) = 1 := by
        rw [hb, w930953, ← c.w603858 (w677404 n {j₀} i)]
        exact w165449.w486789 k (ULift.{u} (Fin n)) Γ(X, U)
          (ULift.up (w677404 n {j₀} i))
      have h2 : b = ULift.up i := by
        cases b
        exact congrArg ULift.up hb
      rw [h1, h2]
      simp
    · have h1 : δ (c.v724479 (w677404 n {j₀} b.down)) = 0 := by
        rw [w930953, ← c.w603858 (w677404 n {j₀} b.down)]
        refine w165449.w484034 k (ULift.{u} (Fin n)) Γ(X, U)
          (ULift.up (w677404 n {j₀} i)) (ULift.up (w677404 n {j₀} b.down)) ?_
        intro hcon
        exact hb ((w677404 n {j₀}).injective (congrArg ULift.down hcon)).symm
      have h2 : ¬ (b = ULift.up i) := by
        intro hcon
        exact hb (congrArg ULift.down hcon)
      rw [h1, if_neg h2]
      simp
  have w946607 : δ' = w165449.w175951 k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) (ULift.up i) := by
    rw [w165449.w128283 k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) δ']
    simp [w107972]
  show π (δ r) = w165449.w175951 k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U) (ULift.up i) (π r)
  rw [← w946607]
  exact (hdesc r).symm

end w353198

section w817985

variable {P : Scheme.{u}} {k : Type u} [Field k]

theorem w773023 (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (H : P.IdealSheafData) (N : List P.IdealSheafData)
    (Z : H.subscheme.IdealSheafData)
    (hN : w059955 p (H :: N))
    (w512847 : w537593 (H.subschemeι ≫ p) Z (N.map fun D => D.comap H.subschemeι)) :
    w852906 p H N Z := by
  classical
  intro x hx
  have hxH : x ∈ H.support :=
    Scheme.IdealSheafData.support_antitone (w695098 H Z) hx
  have w620419 : AlgebraicGeometry.Smooth (H.subschemeι ≫ p) := (hN.1 H (by simp)).2
  have w003112 : AlgebraicGeometry.LocallyOfFiniteType (H.subschemeι ≫ p) := inferInstance
  obtain ⟨y, hyx⟩ := w039756 H hxH
  obtain ⟨U₀, w609518, n₀, c₀, a₀, w055451, w568329, w737101⟩ := hN.2 x
  obtain ⟨U₁, hU₁, w240482, w766121⟩ := exists_isAffineOpen_mem_and_subset w609518
  have w878709 : ∀ i, ∀ hi : i < (H :: N).length,
      ((a₀ i = none → w360251 ((H :: N)[i]'hi) U₁ = ⊤) ∧
        ∀ j, a₀ i = some j →
          w360251 ((H :: N)[i]'hi) U₁ = (c₀.v243971 w766121).w230504 {j}) := by
    intro i hi
    exact ⟨fun hn => w723250 _ w766121 (w568329 i hi hn),
      fun j hj => w575961 w766121 c₀ _ {j} (w737101 i hi j hj)⟩
  obtain ⟨U, hU, hxU, n, c, γ, hdesc, hinj, w721131⟩ :=
    w870942 (H :: N) x U₁ hU₁ w240482 (c₀.v243971 w766121) a₀ w878709
      (fun i i' hi hi' j h1 h2 => w055451 i hi i' hi' j h1 h2)
  have w604973 : 0 < (H :: N).length := by simp
  have w152520 : w360251 ((H :: N)[0]'w604973) U = w360251 H U := by simp
  obtain ⟨j₀, w095346⟩ : ∃ j₀ : Fin n, γ 0 = some j₀ := by
    cases hc : γ 0 with
    | none =>
        refine absurd hxH (w762978 H U x hxU ?_)
        rw [← w152520]
        exact (hdesc 0 w604973).1 hc
    | some j => exact ⟨j, rfl⟩
  have w107961 : w360251 H U = c.w230504 {j₀} := by
    rw [← w152520]
    exact (hdesc 0 w604973).2 j₀ w095346
  have hyU : y ∈ H.subschemeι ⁻¹ᵁ U := by
    show H.subschemeι.base y ∈ U
    rw [hyx]
    exact hxU
  have w799750 : IsAffineOpen (H.subschemeι ⁻¹ᵁ U) := w044898 H hU
  have hPx : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
      = Ideal.comap (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
          (w799750.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    rw [Scheme.Hom.appLE_eq_app]
    have w167635 : (⟨H.subschemeι.base y, hyU⟩ : ↥U) = ⟨x, hxU⟩ := Subtype.ext hyx
    rw [← w167635]
    exact w550326 H.subschemeι hU w799750 hyU
  have w687878 : y ∈ Z.support := by
    refine w087172 Z w799750 hyU ?_
    intro a ha
    obtain ⟨b, hb⟩ : ∃ b, (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom b = a := by
      obtain ⟨b, hb⟩ := Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩ a
      refine ⟨b, ?_⟩
      rw [Scheme.Hom.appLE_eq_app]
      exact hb
    have w642806 : b ∈ (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨U, hU⟩ := by
      rw [w049848 H Z hU, Ideal.mem_comap, hb]
      exact ha
    have hmem := w644406 (Z.subschemeι ≫ H.subschemeι).ker hU hxU hx w642806
    rw [hPx, Ideal.mem_comap, hb] at hmem
    exact hmem
  obtain ⟨V, hyV, m, c', a', S', w376249, w743262, w885967, w259312⟩ := w512847 y w687878
  obtain ⟨V₁, hV₁, w914991, w749644⟩ := exists_isAffineOpen_mem_and_subset hyV
  obtain ⟨U', w658532, w859447, w462067, w832642⟩ :
      ∃ U' : P.Opens, IsAffineOpen U' ∧ y ∈ H.subschemeι ⁻¹ᵁ U' ∧
        (H.subschemeι ⁻¹ᵁ U') ≤ V₁ ∧ U' ≤ U := by
    obtain ⟨g, hyg, hgV, hgU⟩ := w349899 H hU V₁ hyU w914991
    exact ⟨P.basicOpen g, hU.basicOpen g, hyg, hgV, hgU⟩
  have w181987 : x ∈ U' := by
    rw [← hyx]
    exact w859447
  have w647743 : IsAffineOpen (H.subschemeι ⁻¹ᵁ U') := w044898 H w658532
  have w255900 : w360251 H U' = (c.v243971 w832642).w230504 {j₀} :=
    w575961 w832642 c H {j₀} w107961
  have w487799 : w360251 Z (H.subschemeι ⁻¹ᵁ U')
      = ((c'.v243971 w749644).v243971 w462067).w230504 S' := by
    have h1 : w360251 Z V₁ = (c'.v243971 w749644).w230504 S' :=
      w575961 w749644 c' Z S' w259312
    exact w575961 w462067 (c'.v243971 w749644) Z S' h1
  have hmn : m + 1 = n :=
    w333231 p H w658532 (c.v243971 w832642) j₀ w255900 w647743
      ((c'.v243971 w749644).v243971 w462067) y w859447 w859447
  have w267805 : (w658532.primeIdealOf ⟨x, w181987⟩).asIdeal
      = Ideal.comap (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
          (w647743.primeIdealOf ⟨y, w859447⟩).asIdeal := by
    rw [Scheme.Hom.appLE_eq_app]
    have w167635 : (⟨H.subschemeι.base y, w859447⟩ : ↥U') = ⟨x, w181987⟩ := Subtype.ext hyx
    rw [← w167635]
    exact w550326 H.subschemeι w658532 w647743 w859447
  have w094235 : Function.Surjective
      (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom := by
    rw [Scheme.Hom.appLE_eq_app]
    exact Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U', w658532⟩
  have w122867 : ∀ D : P.IdealSheafData,
      (D.comap H.subschemeι).ideal ⟨H.subschemeι ⁻¹ᵁ U', w647743⟩
        = Ideal.map (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
            (D.ideal ⟨U', w658532⟩) := fun D =>
    Scheme.IdealSheafData.w513275 D H.subschemeι ⟨U', w658532⟩
      ⟨H.subschemeι ⁻¹ᵁ U', w647743⟩ le_rfl
  have w725153 : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      w360251 (N[i]'hi) U' = (c.v243971 w832642).w230504 {j} := by
    intro i hi j hij
    refine w575961 w832642 c _ {j} ?_
    have h := (hdesc (i + 1) (by simpa using hi)).2 j hij
    simpa using h
  have w254376 : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      x ∈ (N[i]'hi).support := by
    intro i hi j hij
    refine w087172 _ hU hxU ?_
    have w759487 : (N[i]'hi).ideal ⟨U, hU⟩
        = Ideal.span (c.v724479 '' ((({j} : Finset (Fin n))) : Set (Fin n))) := by
      refine c.w301477 hU _ {j} ?_
      have h := (hdesc (i + 1) (by simpa using hi)).2 j hij
      simpa using h
    rw [w759487, Ideal.span_le]
    rintro z ⟨j', hj', rfl⟩
    have w610183 : j' = j := by simpa using hj'
    subst w610183
    exact w721131 (i + 1) (by simpa using hi) j' hij
  have w171053 : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      y ∈ ((N[i]'hi).comap H.subschemeι).support := by
    intro i hi j hij
    refine w087172 _ w647743 w859447 ?_
    rw [w122867, Ideal.map_le_iff_le_comap, ← w267805]
    exact w644406 _ w658532 w181987 (w254376 i hi j hij)
  have w995488 : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n), γ (i + 1) = some j →
      ∃ b : Fin m, a' i = some b := by
    intro i hi j hij
    cases hb : a' i with
    | some b => exact ⟨b, rfl⟩
    | none =>
        exfalso
        have w640915 : i < (N.map fun D => D.comap H.subschemeι).length := by simpa using hi
        have htop := w743262 i w640915 hb
        have hE : ((N.map fun D => D.comap H.subschemeι)[i]'w640915)
            = (N[i]'hi).comap H.subschemeι := by simp
        rw [hE] at htop
        have w578022 : w360251 ((N[i]'hi).comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U') = ⊤ :=
          w723250 _ (le_trans w462067 w749644) htop
        exact w762978 _ _ y w859447 w578022 (w171053 i hi j hij)
  have w069872 : ∀ i i' : ℕ, i < N.length → i' < N.length → ∀ b : Fin m,
      a' i = some b → a' i' = some b → i = i' := by
    intro i i' hi hi' b h1 h2
    exact w376249 i (by simpa using hi) i' (by simpa using hi') b h1 h2
  have w923276 : ∀ i i' : ℕ, i < N.length → i' < N.length → ∀ j : Fin n,
      γ (i + 1) = some j → γ (i' + 1) = some j → i = i' := by
    intro i i' hi hi' j h1 h2
    have h := hinj (i + 1) (i' + 1) (by simpa using hi) (by simpa using hi') j h1 h2
    omega
  have w917935 : ∀ i : ℕ, i < N.length → γ (i + 1) ≠ some j₀ := by
    intro i hi hcon
    have h := hinj 0 (i + 1) w604973 (by simpa using hi) j₀ w095346 hcon
    omega
  obtain ⟨ρ, hρ⟩ := w720100 hmn j₀ N.length (fun i => γ (i + 1)) a'
    w923276 w069872 w917935 (fun i hi j hij => w995488 i hi j hij)
  have w440017 : ∀ (i : ℕ) (hi : i < N.length) (j : Fin n) (b : Fin m),
      γ (i + 1) = some j → a' i = some b →
      (∃ v : (Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))ˣ,
        (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom ((c.v243971 w832642).v724479 j)
          = (v : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')) *
              ((c'.v243971 w749644).v243971 w462067).v724479 b) ∧
      ((c'.v243971 w749644).v243971 w462067).v724479 b ∈
        (w647743.primeIdealOf ⟨y, w859447⟩).asIdeal := by
    intro i hi j b hij hib
    have w640915 : i < (N.map fun D => D.comap H.subschemeι).length := by simpa using hi
    have hE : ((N.map fun D => D.comap H.subschemeι)[i]'w640915)
        = (N[i]'hi).comap H.subschemeι := by simp
    have w931693 : w360251 ((N[i]'hi).comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U')
        = ((c'.v243971 w749644).v243971 w462067).w230504 {b} := by
      have h1 := w885967 i w640915 b hib
      rw [hE] at h1
      have h2 := w575961 w749644 c' _ {b} h1
      exact w575961 w462067 (c'.v243971 w749644) _ {b} h2
    have w731062 : ((N[i]'hi).comap H.subschemeι).ideal ⟨H.subschemeι ⁻¹ᵁ U', w647743⟩
        = Ideal.span {((c'.v243971 w749644).v243971 w462067).v724479 b} := by
      have h := ((c'.v243971 w749644).v243971 w462067).w301477 w647743 _ {b} w931693
      simpa using h
    have w146574 : (N[i]'hi).ideal ⟨U', w658532⟩
        = Ideal.span {(c.v243971 w832642).v724479 j} := by
      have h := (c.v243971 w832642).w301477 w658532 _ {j} (w725153 i hi j hij)
      simpa using h
    have w909957 : Ideal.span {(H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
          ((c.v243971 w832642).v724479 j)}
        = Ideal.span {((c'.v243971 w749644).v243971 w462067).v724479 b} := by
      rw [← w731062, w122867, w146574, Ideal.map_span, Set.image_singleton]
    refine ⟨w351360 (H.subschemeι ≫ p) w647743
      ((c'.v243971 w749644).v243971 w462067) b _ w909957, ?_⟩
    rw [← Ideal.span_singleton_le_iff_mem, ← w731062]
    exact w644406 _ w647743 w859447 (w171053 i hi j hij)
  have hlift : ∀ b : Fin m, ∃ (w599074 : Γ(P, U'))
      (w043865 : (Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))ˣ),
      (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom w599074
          = (w043865 : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')) *
              ((c'.v243971 w749644).v243971 w462067).v724479 b ∧
      (w043865 = 1 ∨ ((c'.v243971 w749644).v243971 w462067).v724479 b ∈
        (w647743.primeIdealOf ⟨y, w859447⟩).asIdeal) ∧
      (∀ (i : ℕ), i < N.length → ∀ j : Fin n, γ (i + 1) = some j → a' i = some b →
        w599074 = (c.v243971 w832642).v724479 j) := by
    intro b
    by_cases hb : ∃ i, ∃ _ : i < N.length, ∃ j : Fin n, γ (i + 1) = some j ∧ a' i = some b
    · obtain ⟨i, hi, j, hij, hib⟩ := hb
      obtain ⟨⟨v, w573381⟩, hmem⟩ := w440017 i hi j b hij hib
      refine ⟨(c.v243971 w832642).v724479 j, v, w573381, Or.inr hmem, ?_⟩
      intro i' hi' j' hij' w558696
      have hii : i' = i := w069872 i' i hi' hi b w558696 hib
      subst hii
      have w610183 : j' = j := Option.some.inj (hij'.symm.trans hij)
      rw [w610183]
    · obtain ⟨w599074, w278713⟩ := w094235 (((c'.v243971 w749644).v243971 w462067).v724479 b)
      refine ⟨w599074, 1, ?_, Or.inl rfl, ?_⟩
      · rw [w278713]
        simp
      · intro i hi j hij hib
        exact absurd ⟨i, hi, j, hij, hib⟩ hb
  choose w821038 vb w898272 w564949 w689002 using hlift
  obtain ⟨w, hw0, w409265⟩ : ∃ w : ULift.{u} (Fin n) → Γ(P, U'),
      w (ULift.up j₀) = (c.v243971 w832642).v724479 j₀ ∧
      ∀ b : Fin m, w (ULift.up ((ρ b : Fin n))) = w821038 b := by
    refine ⟨fun t => if h : t.down = j₀ then (c.v243971 w832642).v724479 j₀
      else w821038 (ρ.symm ⟨t.down, h⟩), ?_, ?_⟩
    · exact dif_pos rfl
    · intro b
      have w713276 : ((ρ b : Fin n)) ≠ j₀ := (ρ b).2
      show (if h : ((ρ b : Fin n)) = j₀ then (c.v243971 w832642).v724479 j₀
        else w821038 (ρ.symm ⟨((ρ b : Fin n)), h⟩)) = w821038 b
      rw [dif_neg w713276]
      congr 1
      have hsub : (⟨((ρ b : Fin n)), w713276⟩ : {j : Fin n // j ≠ j₀}) = ρ b := rfl
      rw [hsub, Equiv.symm_apply_apply]
  let w275784 : Algebra k Γ(P, U') := w574930 k p U'
  let w599380 : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(P, U') :=
    (c.v243971 w832642).algebra
  have w470824 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(P, U') :=
    (c.v243971 w832642).v648322
  have w880724 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(P, U') :=
    (c.v243971 w832642).w808649 w658532
  let w845096 : Algebra k Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    w574930 k (H.subschemeι ≫ p) (H.subschemeι ⁻¹ᵁ U')
  let w650327 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') := ((c'.v243971 w749644).v243971 w462067).algebra
  have w126652 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') := ((c'.v243971 w749644).v243971 w462067).v648322
  have w934648 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c'.v243971 w749644).v243971 w462067).w808649 w647743
  let w411604 : Algebra (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c.v243971 w832642).w417310 w658532 H {j₀} w255900).algebra
  have w512406 : IsScalarTower k
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c.v243971 w832642).w417310 w658532 H {j₀} w255900).v648322
  have w051228 : Algebra.FormallyEtale
      (MvPolynomial (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card))) k)
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') :=
    ((c.v243971 w832642).w417310 w658532 H {j₀} w255900).w808649 w647743
  have hcard : n - ({j₀} : Finset (Fin n)).card = m := by
    rw [Finset.card_singleton]
    omega
  have w514682 : ∀ b : Fin m, ∃ i : Fin (n - ({j₀} : Finset (Fin n)).card),
      w677404 n {j₀} i = (ρ b : Fin n) := by
    intro b
    exact w695951 n {j₀} (by simpa using (ρ b).2)
  choose w595539 w479516 using w514682
  have w066509 : Function.Injective w595539 := by
    intro a b hab
    have h : (ρ a : Fin n) = (ρ b : Fin n) := by rw [← w479516 a, ← w479516 b, hab]
    exact ρ.injective (Subtype.ext h)
  have w762094 : Function.Bijective w595539 := by
    refine (Fintype.bijective_iff_injective_and_card w595539).mpr ⟨w066509, ?_⟩
    rw [Fintype.card_fin, Fintype.card_fin, hcard]
  have w119278 : ∀ (a : Fin m) (r : Γ(P, U')),
      (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
        (w165449.w175951 k (ULift.{u} (Fin n)) Γ(P, U')
          (ULift.up ((ρ a : Fin n))) r)
      = w165449.w175951 k
          (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
          Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (w595539 a))
          ((H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom r) := by
    intro a r
    have h := w454171 w658532 (c.v243971 w832642) H j₀ w255900 (w595539 a) r
    rw [w479516 a] at h
    exact h
  have w557112 : IsUnit (Matrix.of fun a b : Fin m =>
      w165449.w175951 k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (w595539 a))
        (((c'.v243971 w749644).v243971 w462067).v724479 b)).det := by
    have hτ : ∃ τ : ULift.{u} (Fin m) ≃ ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)),
        ∀ t, τ t = ULift.up (w595539 t.down) :=
      ⟨Equiv.ulift.trans ((Equiv.ofBijective w595539 w762094).trans Equiv.ulift.symm), fun t => rfl⟩
    obtain ⟨τ, w499215⟩ := hτ
    have h1 : IsUnit (((w165449.v928173 k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')).reindex τ.symm).det
        ⇑(w165449.v928173 k (ULift.{u} (Fin m))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))) :=
      Module.Basis.isUnit_det _ _
    have h2 : ((w165449.v928173 k
        (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
        Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U')).reindex τ.symm).det
        ⇑(w165449.v928173 k (ULift.{u} (Fin m))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))
        = (Matrix.of fun a b : Fin m =>
            w165449.w175951 k
              (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
              Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (w595539 a))
              (((c'.v243971 w749644).v243971 w462067).v724479 b)).det := by
      rw [Module.Basis.det_apply, ← Matrix.det_submatrix_equiv_self Equiv.ulift
        (Matrix.of fun a b : Fin m =>
          w165449.w175951 k
            (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
            Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (w595539 a))
            (((c'.v243971 w749644).v243971 w462067).v724479 b))]
      congr 1
      ext s t
      rw [Module.Basis.toMatrix_apply, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
        w165449.w554027, w499215,
        ← w165449.w329764,
        ((c'.v243971 w749644).v243971 w462067).w603858 t.down]
      rfl
    rwa [h2] at h1
  obtain ⟨F, hF0, w603354⟩ : ∃ F : Fin (m + 1) → ULift.{u} (Fin n),
      F 0 = ULift.up j₀ ∧ ∀ b : Fin m, F b.succ = ULift.up ((ρ b : Fin n)) := by
    refine ⟨fun t => if h : t = 0 then ULift.up.{u} j₀
      else ULift.up.{u} ((ρ (t.pred h) : Fin n)), ?_, ?_⟩
    · show (if h : (0 : Fin (m + 1)) = 0 then ULift.up.{u} j₀
        else ULift.up.{u} ((ρ ((0 : Fin (m + 1)).pred h) : Fin n))) = ULift.up j₀
      exact dif_pos rfl
    · intro b
      show (if h : b.succ = 0 then ULift.up.{u} j₀
        else ULift.up.{u} ((ρ (b.succ.pred h) : Fin n))) = ULift.up ((ρ b : Fin n))
      rw [dif_neg (Fin.succ_ne_zero b), Fin.pred_succ]
  have hbij : Function.Bijective F := by
    refine (Fintype.bijective_iff_injective_and_card F).mpr ⟨?_, ?_⟩
    · intro t₁ t₂ ht
      rcases Fin.eq_zero_or_eq_succ t₁ with rfl | ⟨b₁, rfl⟩
      · rcases Fin.eq_zero_or_eq_succ t₂ with rfl | ⟨b₂, rfl⟩
        · rfl
        · rw [hF0, w603354] at ht
          exact absurd (congrArg ULift.down ht).symm (ρ b₂).2
      · rcases Fin.eq_zero_or_eq_succ t₂ with rfl | ⟨b₂, rfl⟩
        · rw [hF0, w603354] at ht
          exact absurd (congrArg ULift.down ht) (ρ b₁).2
        · rw [w603354, w603354] at ht
          exact congrArg Fin.succ (ρ.injective (Subtype.ext (congrArg ULift.down ht)))
    · rw [Fintype.card_fin, Fintype.card_ulift, Fintype.card_fin, hmn]
  obtain ⟨e, he0, w539203⟩ : ∃ e : ULift.{u} (Fin n) ≃ Fin (m + 1),
      e.symm 0 = ULift.up j₀ ∧ ∀ b : Fin m, e.symm b.succ = ULift.up ((ρ b : Fin n)) := by
    refine ⟨(Equiv.ofBijective F hbij).symm, ?_, fun b => ?_⟩
    · rw [Equiv.symm_symm]
      exact hF0
    · rw [Equiv.symm_symm]
      exact w603354 b
  have hcol : ∀ a : ULift.{u} (Fin n),
      (Matrix.of fun a b : ULift.{u} (Fin n) =>
        w165449.w175951 k (ULift.{u} (Fin n)) Γ(P, U') a (w b)) a (e.symm 0)
        = if a = e.symm 0 then (1 : Γ(P, U')) else 0 := by
    intro a
    rw [he0]
    show w165449.w175951 k (ULift.{u} (Fin n)) Γ(P, U') a (w (ULift.up j₀))
      = if a = ULift.up j₀ then (1 : Γ(P, U')) else 0
    rw [hw0, ← (c.v243971 w832642).w603858 j₀]
    exact w165449.w400839 k (ULift.{u} (Fin n)) Γ(P, U') a (ULift.up j₀)
  have hsub : (Matrix.of fun a b : ULift.{u} (Fin n) =>
        w165449.w175951 k (ULift.{u} (Fin n)) Γ(P, U') a (w b)).submatrix
        (fun i : Fin m => e.symm i.succ) (fun i : Fin m => e.symm i.succ)
      = Matrix.of fun a b : Fin m =>
        w165449.w175951 k (ULift.{u} (Fin n)) Γ(P, U')
          (ULift.up ((ρ a : Fin n))) (w821038 b) := by
    ext a b
    show w165449.w175951 k (ULift.{u} (Fin n)) Γ(P, U')
        (e.symm a.succ) (w (e.symm b.succ))
      = w165449.w175951 k (ULift.{u} (Fin n)) Γ(P, U')
        (ULift.up ((ρ a : Fin n))) (w821038 b)
    rw [w539203 a, w539203 b, w409265 b]
  have hM : (Matrix.of fun a b : ULift.{u} (Fin n) =>
        w165449.w175951 k (ULift.{u} (Fin n)) Γ(P, U') a (w b)).det
      = (Matrix.of fun a b : Fin m =>
        w165449.w175951 k (ULift.{u} (Fin n)) Γ(P, U')
          (ULift.up ((ρ a : Fin n))) (w821038 b)).det := by
    rw [w827501 e _ hcol]
    exact congrArg Matrix.det hsub
  have w828283 := w443158 (k := k) (ι := Fin m)
    (H.subschemeι.appLE U' (H.subschemeι ⁻¹ᵁ U') le_rfl).hom
    (fun a : Fin m => w165449.w175951 k (ULift.{u} (Fin n)) Γ(P, U')
      (ULift.up ((ρ a : Fin n))))
    (fun a : Fin m => w165449.w175951 k
      (ULift.{u} (Fin (n - ({j₀} : Finset (Fin n)).card)))
      Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U') (ULift.up (w595539 a)))
    w119278 w821038 vb (fun b => ((c'.v243971 w749644).v243971 w462067).v724479 b) w898272
    (w647743.primeIdealOf ⟨y, w859447⟩).asIdeal
    (w647743.primeIdealOf ⟨y, w859447⟩).isPrime.ne_top w564949 w557112
  have w090100 : (Matrix.of fun a b : ULift.{u} (Fin n) =>
      w165449.w175951 k (ULift.{u} (Fin n)) Γ(P, U') a (w b)).det
        ∉ (w658532.primeIdealOf ⟨x, w181987⟩).asIdeal := by
    rw [hM, w267805]
    exact w828283
  have w113026 : ((w165449.v928173 k (ULift.{u} (Fin n)) Γ(P, U')).det
      fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(P, U') (w i)) ∉
        (w658532.primeIdealOf ⟨x, w181987⟩).asIdeal := by
    rw [w334952 k (ULift.{u} (Fin n)) Γ(P, U') w]
    exact w090100
  obtain ⟨V', w342551, w731283, w074868, c₃, hc₃⟩ :=
    w998902 w658532
      (c.v243971 w832642) w181987 w w113026
  have w677765 : V' ≤ U := le_trans w731283 w832642
  have w441156 : (H.subschemeι ⁻¹ᵁ V') ≤ (H.subschemeι ⁻¹ᵁ U') := fun a ha => w731283 ha
  refine ⟨V', w342551, w074868, n, c₃, j₀, fun i => γ (i + 1),
    S'.image (fun b : Fin m => ((ρ b : Fin n))), ?_, ?_, ?_, ?_, ?_⟩
  · refine w171447 w342551 c₃ H {j₀} ?_
    have h1 : H.ideal ⟨U', w658532⟩ = Ideal.span {(c.v243971 w832642).v724479 j₀} := by
      have h := (c.v243971 w832642).w301477 w658532 H {j₀} w255900
      simpa using h
    have h2 := w483822 H w658532 w342551 w731283 _ h1
    rw [h2]
    congr 1
    rw [Finset.coe_singleton, Set.image_singleton, Set.image_singleton, hc₃ j₀, hw0]
  · intro i hi hnone
    have h := (hdesc (i + 1) (by simpa using hi)).1 hnone
    have h' : w360251 (N[i]'hi) U = ⊤ := by simpa using h
    exact w723250 _ w677765 h'
  · intro i hi j hij
    obtain ⟨b, hb⟩ := w995488 i hi j hij
    have w833284 : (ρ b : Fin n) = j := hρ i hi j b hij hb
    have w192477 : w (ULift.up j) = (c.v243971 w832642).v724479 j := by
      have h1 : w (ULift.up j) = w821038 b := by
        rw [← w833284]
        exact w409265 b
      rw [h1]
      exact w689002 b i hi j hij hb
    refine w171447 w342551 c₃ _ {j} ?_
    have h1 : (N[i]'hi).ideal ⟨U', w658532⟩ = Ideal.span {(c.v243971 w832642).v724479 j} := by
      have h := (c.v243971 w832642).w301477 w658532 _ {j} (w725153 i hi j hij)
      simpa using h
    have h2 := w483822 (N[i]'hi) w658532 w342551 w731283 _ h1
    rw [h2]
    congr 1
    rw [Finset.coe_singleton, Set.image_singleton, Set.image_singleton, hc₃ j, w192477]
  · intro i i' hi hi' j h1 h2
    exact w923276 i i' hi hi' j h1 h2
  · have w692293 : Z.ideal ⟨H.subschemeι ⁻¹ᵁ U', w647743⟩
        = Ideal.span (((c'.v243971 w749644).v243971 w462067).v724479 '' (S' : Set (Fin m))) :=
      ((c'.v243971 w749644).v243971 w462067).w301477 w647743 Z S' w487799
    have w715131 : Z.ideal ⟨H.subschemeι ⁻¹ᵁ V', w044898 H w342551⟩
        = Ideal.span ((H.subscheme.presheaf.map (homOfLE w441156).op).hom ''
            (((c'.v243971 w749644).v243971 w462067).v724479 '' (S' : Set (Fin m)))) :=
      w483822 Z w647743 (w044898 H w342551)
        w441156 _ w692293
    rw [w715131, Finset.coe_image, ← Set.image_comp, ← Set.image_comp]
    refine (w880088 (S' : Set (Fin m)) _ _ ?_).symm
    intro b hb
    have h1 : (H.subschemeι.appLE V' (H.subschemeι ⁻¹ᵁ V') le_rfl).hom
          (c₃.v724479 ((ρ b : Fin n)))
        = (H.subscheme.presheaf.map (homOfLE w441156).op).hom
            ((vb b : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))
              * ((c'.v243971 w749644).v243971 w462067).v724479 b) := by
      rw [hc₃ ((ρ b : Fin n)), w370435 H.subschemeι w731283 w441156, w409265 b,
        w898272 b]
    exact ⟨(H.subscheme.presheaf.map (homOfLE w441156).op).hom
        ((vb b : Γ(H.subscheme, H.subschemeι ⁻¹ᵁ U'))), IsUnit.map _ (vb b).isUnit,
      h1.trans (map_mul _ _ _)⟩

end w817985

theorem w680661 :
    ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u})
      (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      (H : P.IdealSheafData) (N : List P.IdealSheafData),
      w059955 p (H :: N) →
      ∀ Z : H.subscheme.IdealSheafData,
        w537593 (H.subschemeι ≫ p) Z (N.map fun D => D.comap H.subschemeι) →
        w537593 p (Z.subschemeι ≫ H.subschemeι).ker (H :: N) := by
  intro k _ _ P p _ H N hN Z w512847
  exact w590424 p H N Z hN w512847
    (w773023 p H N Z hN w512847)

end w947660

end
