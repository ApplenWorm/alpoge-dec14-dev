import Mathlib
import R.M86160
import R.M67315
import R.M88175
import R.M73645
import R.M97060
import R.M26590
import R.M18840
import R.M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

section Perm

variable {X : Scheme.{u}} {k : Type u} [Field k]

private def w812299 (f : ℕ → ℕ) (i : ℕ) : ℕ := if i = 0 then 0 else f (i - 1) + 1

private def w176137 (i : ℕ) : ℕ := if i = 0 then 1 else if i = 1 then 0 else i

private theorem w800603 {f : ℕ → ℕ} (hf : Function.Injective f) :
    Function.Injective (w812299 f) := by
  intro i i' hii
  simp only [w812299] at hii
  by_cases h1 : i = 0
  · by_cases h2 : i' = 0
    · omega
    · rw [if_pos h1, if_neg h2] at hii
      omega
  · by_cases h2 : i' = 0
    · rw [if_neg h1, if_pos h2] at hii
      omega
    · rw [if_neg h1, if_neg h2] at hii
      have h3 : f (i - 1) = f (i' - 1) := by omega
      have h4 := hf h3
      omega

private theorem w760727 : Function.Injective w176137 := by
  intro i i' hii
  simp only [w176137] at hii
  split_ifs at hii <;> omega

private theorem w527228 {α : Type*} {l l' : List α} (hp : l.Perm l') :
    ∃ f : ℕ → ℕ, Function.Injective f ∧ ∀ i : ℕ, l'[i]? = l[f i]? := by
  induction hp with
  | nil => exact ⟨id, Function.injective_id, fun i => by simp⟩
  | cons _b _hq ih =>
      obtain ⟨f, hfinj, w915809⟩ := ih
      refine ⟨w812299 f, w800603 hfinj, ?_⟩
      intro i
      simp only [w812299]
      by_cases h1 : i = 0
      · subst h1
        simp
      · rw [if_neg h1]
        obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = j + 1 := ⟨i - 1, by omega⟩
        simpa using w915809 j
  | swap _u _v _t =>
      refine ⟨w176137, w760727, ?_⟩
      intro i
      simp only [w176137]
      by_cases h1 : i = 0
      · subst h1
        simp
      · by_cases h2 : i = 1
        · subst h2
          simp
        · rw [if_neg h1, if_neg h2]
          obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n + 2 := ⟨i - 2, by omega⟩
          simp
  | trans w468123 w586685 ih₁ ih₂ =>
      obtain ⟨f₁, hf₁, hg₁⟩ := ih₁
      obtain ⟨f₂, hf₂, hg₂⟩ := ih₂
      refine ⟨fun i => f₁ (f₂ i), ?_, ?_⟩
      · intro i i' hii
        exact hf₂ (hf₁ hii)
      · intro i
        rw [hg₂ i]
        exact hg₁ (f₂ i)

theorem w713808 (p : X ⟶ Spec (CommRingCat.of k))
    {E E' : List X.IdealSheafData} (h : E.Perm E') (x : X)
    (hE : w914489 p E x) : w914489 p E' x := by
  obtain ⟨f, hfinj, w915809⟩ := w527228 h
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hE.w196662
  have hflt : ∀ i, i < E'.length → f i < E.length := by
    intro i hi
    by_contra hcon
    have hnone : E[f i]? = none := List.getElem?_eq_none (by omega)
    have hg := w915809 i
    rw [hnone, List.getElem?_eq_getElem hi] at hg
    exact Option.some_ne_none _ hg
  have w036682 : ∀ (i : ℕ) (hi : i < E'.length), E'[i]'hi = E[f i]'(hflt i hi) := by
    intro i hi
    have hg := w915809 i
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hflt i hi)] at hg
    exact Option.some.inj hg
  refine w418904 ⟨U, hxU, m, c, fun i => a (f i), ?_, ?_, ?_⟩
  · intro i hi j hj t hti w271128
    exact hfinj (h1 (f i) (hflt i hi) (f j) (hflt j hj) t hti w271128)
  · intro i hi ha
    rw [w036682 i hi]
    exact h2 (f i) (hflt i hi) ha
  · intro i hi t ht
    rw [w036682 i hi]
    exact h3 (f i) (hflt i hi) t ht

theorem w058932 (p : X ⟶ Spec (CommRingCat.of k))
    {E E' : List X.IdealSheafData} (h : E.Perm E')
    (hE : w059955 p E) : w059955 p E' := by
  obtain ⟨w387345, hpos⟩ := (w992416 p E).mp hE
  exact (w992416 p E').mpr
    ⟨fun D hD => w387345 D (h.mem_iff.mpr hD), fun x => w713808 p h x (hpos x)⟩

private theorem w029175 {α : Type*} {l l' : List α} (w063764 : l.Perm l') :
    ∃ g : ℕ → ℕ,
      (∀ i, i < l'.length → g i < l.length) ∧
      (∀ i, i < l'.length → l[g i]? = l'[i]?) ∧
      (∀ i i', i < l'.length → i' < l'.length → g i = g i' → i = i') := by
  induction w063764 with
  | nil =>
    refine ⟨id, fun i hi => ?_, fun i hi => ?_, fun i i' hi _ _ => ?_⟩
    · exact absurd hi (Nat.not_lt_zero i)
    · exact absurd hi (Nat.not_lt_zero i)
    · exact absurd hi (Nat.not_lt_zero i)
  | cons _x _hp ih =>
    obtain ⟨g, hg1, hg2, hg3⟩ := ih
    obtain ⟨G, w736210, w391614⟩ : ∃ G : ℕ → ℕ, G 0 = 0 ∧ ∀ j, G (j + 1) = g j + 1 := by
      refine ⟨fun i => if i = 0 then 0 else g (i - 1) + 1, by simp, fun j => ?_⟩
      simp
    refine ⟨G, fun i hi => ?_, fun i hi => ?_, fun i i' hi hi' he => ?_⟩
    · by_cases h0 : i = 0
      · subst h0
        rw [w736210]
        simp only [List.length_cons]
        omega
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        have w163131 := hg1 j (by simp only [List.length_cons] at hi; omega)
        rw [w391614 j]
        simp only [List.length_cons]
        omega
    · by_cases h0 : i = 0
      · subst h0
        rw [w736210, List.getElem?_cons_zero, List.getElem?_cons_zero]
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        rw [w391614 j, List.getElem?_cons_succ, List.getElem?_cons_succ]
        exact hg2 j (by simp only [List.length_cons] at hi; omega)
    · by_cases h0 : i = 0
      · by_cases w918091 : i' = 0
        · rw [h0, w918091]
        · obtain ⟨j', rfl⟩ : ∃ j', i' = j' + 1 := ⟨i' - 1, by omega⟩
          rw [h0, w736210, w391614 j'] at he
          omega
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        by_cases w918091 : i' = 0
        · rw [w918091, w736210, w391614 j] at he
          omega
        · obtain ⟨j', rfl⟩ : ∃ j', i' = j' + 1 := ⟨i' - 1, by omega⟩
          rw [w391614 j, w391614 j'] at he
          have w610183 := hg3 j j' (by simp only [List.length_cons] at hi; omega)
            (by simp only [List.length_cons] at hi'; omega) (by omega)
          omega
  | swap _a _b w061619 =>
    obtain ⟨G, w736210, w417284, w391614⟩ :
        ∃ G : ℕ → ℕ, G 0 = 0 + 1 ∧ G (0 + 1) = 0 ∧ ∀ j, G (j + 1 + 1) = j + 1 + 1 := by
      refine ⟨fun i => if i = 0 then 1 else if i = 1 then 0 else i, by simp, by simp,
        fun j => ?_⟩
      simp
    have w633919 : ∀ n, G (G n) = n := by
      intro n
      by_cases h0 : n = 0
      · subst h0
        rw [w736210, w417284]
      · by_cases h1 : n = 0 + 1
        · subst h1
          rw [w417284, w736210]
        · obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 + 1 := ⟨n - 2, by omega⟩
          rw [w391614 j, w391614 j]
    refine ⟨G, fun i hi => ?_, fun i hi => ?_, fun i i' hi hi' he => ?_⟩
    · by_cases h0 : i = 0
      · subst h0
        rw [w736210]
        simp only [List.length_cons]
        omega
      · by_cases h1 : i = 0 + 1
        · subst h1
          rw [w417284]
          simp only [List.length_cons]
          omega
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 + 1 := ⟨i - 2, by omega⟩
          simp only [List.length_cons] at hi
          rw [w391614 j]
          simp only [List.length_cons]
          omega
    · by_cases h0 : i = 0
      · subst h0
        rw [w736210, List.getElem?_cons_succ, List.getElem?_cons_zero,
          List.getElem?_cons_zero]
      · by_cases h1 : i = 0 + 1
        · subst h1
          rw [w417284, List.getElem?_cons_zero, List.getElem?_cons_succ,
            List.getElem?_cons_zero]
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 + 1 := ⟨i - 2, by omega⟩
          rw [w391614 j, List.getElem?_cons_succ, List.getElem?_cons_succ,
            List.getElem?_cons_succ, List.getElem?_cons_succ]
    · rw [← w633919 i, he, w633919 i']
  | trans w103729 w425701 ih₁ ih₂ =>
    obtain ⟨g₁, hA1, hA2, w427030⟩ := ih₁
    obtain ⟨g₂, hB1, w347809, w789047⟩ := ih₂
    refine ⟨fun i => g₁ (g₂ i), fun i hi => ?_, fun i hi => ?_, fun i i' hi hi' he => ?_⟩
    · exact hA1 (g₂ i) (hB1 i hi)
    · exact (hA2 (g₂ i) (hB1 i hi)).trans (w347809 i hi)
    · exact w789047 i i' hi hi' (w427030 (g₂ i) (g₂ i') (hB1 i hi) (hB1 i' hi') he)

theorem w801278 (p : X ⟶ Spec (CommRingCat.of k)) (Z : X.IdealSheafData)
    {E E' : List X.IdealSheafData} (h : E.Perm E')
    (w512847 : w537593 p Z E) : w537593 p Z E' := by
  obtain ⟨g, hg1, hg2, hg3⟩ := w029175 h
  have heq : ∀ (i : ℕ) (hi : i < E'.length), E[g i]'(hg1 i hi) = E'[i]'hi := by
    intro i hi
    have hh := hg2 i hi
    rw [List.getElem?_eq_getElem (hg1 i hi), List.getElem?_eq_getElem hi] at hh
    exact Option.some.inj hh
  refine w954014 ?_
  intro x hx
  obtain ⟨U, hxU, m, c, a, S, h1, h2, h3, h4⟩ := w512847 x hx
  refine ⟨U, hxU, m, c, fun i => a (g i), S, ?_, ?_, ?_, h4⟩
  · intro i hi j hj t hti w271128
    exact hg3 i j hi hj (h1 (g i) (hg1 i hi) (g j) (hg1 j hj) t hti w271128)
  · intro i hi hnone
    rw [← heq i hi]
    exact h2 (g i) (hg1 i hi) hnone
  · intro i hi t hti
    rw [← heq i hi]
    exact h3 (g i) (hg1 i hi) t hti

end Perm

section Pushforward

variable {P : Scheme.{u}}

private theorem w231200 {A B : Scheme.{u}} (f : A ⟶ B) [QuasiCompact f]
    (V : B.affineOpens) :
    f.ker.ideal V = RingHom.ker (f.appLE (V : B.Opens) (f ⁻¹ᵁ (V : B.Opens)) le_rfl).hom := by
  simp only [Scheme.Hom.appLE_eq_app]
  simp

private theorem w141009 {A B : Scheme.{u}} (f : A ⟶ B) (W : B.Opens)
    {V₁ V₂ : A.Opens} (h : V₁ = V₂) (e₁ : V₁ ≤ f ⁻¹ᵁ W) (e₂ : V₂ ≤ f ⁻¹ᵁ W) :
    RingHom.ker (f.appLE W V₁ e₁).hom = RingHom.ker (f.appLE W V₂ e₂).hom := by
  subst h
  rfl

theorem w049848 (H : P.IdealSheafData) (Z : H.subscheme.IdealSheafData)
    {U : P.Opens} (hU : IsAffineOpen U) :
    (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨U, hU⟩ =
      Ideal.comap (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
        (Z.ideal ⟨H.subschemeι ⁻¹ᵁ U, w044898 H hU⟩) := by
  have w778292 : QuasiCompact Z.subschemeι := inferInstance
  have w398448 : QuasiCompact (Z.subschemeι ≫ H.subschemeι) := inferInstance
  have hopen : (Z.subschemeι ≫ H.subschemeι) ⁻¹ᵁ U
      = Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U) :=
    Scheme.Hom.comp_preimage ..
  have hle : Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)
      ≤ (Z.subschemeι ≫ H.subschemeι) ⁻¹ᵁ U := le_of_eq hopen.symm
  have h1 : (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨U, hU⟩ =
      RingHom.ker ((Z.subschemeι ≫ H.subschemeι).appLE U
        (Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)) hle).hom :=
    (w231200 (Z.subschemeι ≫ H.subschemeι) ⟨U, hU⟩).trans
      (w141009 (Z.subschemeι ≫ H.subschemeι) U hopen le_rfl hle)
  have h2 : Z.ideal ⟨H.subschemeι ⁻¹ᵁ U, w044898 H hU⟩ =
      RingHom.ker (Z.subschemeι.appLE (H.subschemeι ⁻¹ᵁ U)
        (Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)) le_rfl).hom :=
    (congrArg (fun I : H.subscheme.IdealSheafData =>
        I.ideal ⟨H.subschemeι ⁻¹ᵁ U, w044898 H hU⟩)
      (Scheme.IdealSheafData.ker_subschemeι Z)).symm.trans
      (w231200 Z.subschemeι
        ⟨H.subschemeι ⁻¹ᵁ U, w044898 H hU⟩)
  have hcomp : H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl ≫
      Z.subschemeι.appLE (H.subschemeι ⁻¹ᵁ U)
        (Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)) le_rfl
      = (Z.subschemeι ≫ H.subschemeι).appLE U
        (Z.subschemeι ⁻¹ᵁ (H.subschemeι ⁻¹ᵁ U)) hle := by
    simp only [Scheme.Hom.appLE_comp_appLE]
  rw [h1, h2, ← hcomp, CommRingCat.hom_comp]
  ext x
  simp only [RingHom.mem_ker, Ideal.mem_comap, RingHom.comp_apply]

private theorem w887572 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (U : C.Opens) (x : Γ(C, U)) :
    ((f ≫ g).app U).hom x = (f.app (g ⁻¹ᵁ U)).hom ((g.app U).hom x) := rfl

private theorem w750142 {P : Scheme.{u}} (H : P.IdealSheafData)
    (U : P.affineOpens) (x : Γ(P, U.1)) (hx : x ∈ H.ideal U) :
    (H.subschemeι.app U.1).hom x = 0 := by
  have w167635 : (H.subschemeι.app U.1).hom x
      = (H.subschemeObjIso U).inv.hom (Ideal.Quotient.mk (H.ideal U) x) :=
    congrArg (fun g => CommRingCat.Hom.hom g x) (Scheme.IdealSheafData.subschemeι_app H U)
  rw [w167635, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]

theorem w695098 (H : P.IdealSheafData) (Z : H.subscheme.IdealSheafData) :
    H ≤ (Z.subschemeι ≫ H.subschemeι).ker := by
  simp only [Scheme.Hom.ker]
  refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr ?_
  intro U x hx
  simp only [RingHom.mem_ker]
  rw [w887572 Z.subschemeι H.subschemeι U.1 x,
    w750142 H U x hx]
  exact map_zero _

variable {k : Type u} [Field k]

theorem w940281 (p : P ⟶ Spec (CommRingCat.of k)) (H : P.IdealSheafData)
    (Z : H.subscheme.IdealSheafData) {U : P.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : w624375 p U n) (j₀ : Fin n) (S : Finset (Fin n))
    (hH : w360251 H U = c.w230504 {j₀})
    (w512847 : Z.ideal ⟨H.subschemeι ⁻¹ᵁ U, w044898 H hU⟩ =
      Ideal.span
        ((fun j : Fin n =>
          (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.v724479 j)) ''
            (S : Set (Fin n)))) :
    (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨U, hU⟩ =
      Ideal.span (c.v724479 '' ((insert j₀ S : Finset (Fin n)) : Set (Fin n))) := by
  classical
  have happ : H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl = H.subschemeι.app U := by
    rw [Scheme.Hom.appLE_eq_app]
  have hsurj : Function.Surjective (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom := by
    rw [happ]
    exact Scheme.IdealSheafData.subschemeι_app_surjective H ⟨U, hU⟩
  have hcomap : Ideal.comap (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom ⊥
      = H.ideal ⟨U, hU⟩ := by
    rw [happ, ← RingHom.ker_eq_comap_bot]
    exact Scheme.IdealSheafData.ker_subschemeι_app H ⟨U, hU⟩
  have w863813 : H.ideal ⟨U, hU⟩ = Ideal.span {c.v724479 j₀} := by
    rw [c.w301477 hU H {j₀} hH, Finset.coe_singleton, Set.image_singleton]
  have key := w049848 H Z hU
  rw [w512847] at key
  have w102701 : ((fun j : Fin n =>
        (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.v724479 j)) ''
          (S : Set (Fin n)))
      = (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom ''
          (c.v724479 '' (S : Set (Fin n))) :=
    (Set.image_image _ _ _).symm
  have w428092 : Ideal.map (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom
        (Ideal.span (c.v724479 '' (S : Set (Fin n))))
      = Ideal.span ((H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom ''
          (c.v724479 '' (S : Set (Fin n)))) :=
    Ideal.map_span _ _
  rw [key, w102701, ← w428092, Ideal.comap_map_of_surjective _ hsurj, hcomap, w863813,
    Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert]
  exact le_antisymm (sup_le le_sup_right le_sup_left) (sup_le le_sup_right le_sup_left)

end Pushforward

section w067722

variable {X : Scheme.{u}} {k : Type u} [Field k]

theorem w676380 (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] {U : X.Opens} (hU : IsAffineOpen U) (x : X)
    (hx : x ∈ U) {m m' : ℕ} (c : w624375 p U m) (c' : w624375 p U m') : m = m' := by
  let w238239 : Algebra k Γ(X, U) := w574930 k p U
  let w636070 : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  let w021510 : Algebra (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) := c'.algebra
  have w712001 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.v648322
  have w783686 : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) :=
    c'.v648322
  have w616032 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.w808649 hU
  have w269674 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m')) k) Γ(X, U) :=
    c'.w808649 hU
  have w159439 : Nontrivial Γ(X, U) :=
    RingHom.domain_nontrivial (X.presheaf.germ U x hx).hom
  have h1 : Module.finrank Γ(X, U) (KaehlerDifferential k Γ(X, U))
      = Fintype.card (ULift.{u} (Fin m)) :=
    Module.finrank_eq_card_basis (w165449.v928173 k (ULift.{u} (Fin m)) Γ(X, U))
  have h2 : Module.finrank Γ(X, U) (KaehlerDifferential k Γ(X, U))
      = Fintype.card (ULift.{u} (Fin m')) :=
    Module.finrank_eq_card_basis (w165449.v928173 k (ULift.{u} (Fin m')) Γ(X, U))
  have h3 : Fintype.card (ULift.{u} (Fin m)) = Fintype.card (ULift.{u} (Fin m')) :=
    h1.symm.trans h2
  simpa using h3

end w067722

section w269409

variable {P : Scheme.{u}} {k : Type u} [Field k]

theorem w333231 (p : P ⟶ Spec (CommRingCat.of k))
    (H : P.IdealSheafData)
    [AlgebraicGeometry.LocallyOfFiniteType (H.subschemeι ≫ p)]
    {U : P.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : w624375 p U n) (j₁ : Fin n)
    (hH : w360251 H U = c.w230504 {j₁})
    {V : H.subscheme.Opens} (_hV : IsAffineOpen V) {m' : ℕ}
    (c' : w624375 (H.subschemeι ≫ p) V m')
    (y : H.subscheme) (hyU : y ∈ H.subschemeι ⁻¹ᵁ U) (hyV : y ∈ V) :
    m' + 1 = n := by
  have w441031 : y ∈ (H.subschemeι ⁻¹ᵁ U) ⊓ V := ⟨hyU, hyV⟩
  obtain ⟨W, w012153, w072924, w571209⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp H.subscheme.isBasis_affineOpens w441031
  have hW : IsAffineOpen W := w012153
  have w399561 : W ≤ H.subschemeι ⁻¹ᵁ U := le_trans w571209 inf_le_left
  have w400025 : W ≤ V := le_trans w571209 inf_le_right
  have key := w676380 (H.subschemeι ≫ p) hW y w072924
    ((c.w417310 hU H {j₁} hH).v243971 w399561) (c'.v243971 w400025)
  have hcard : ({j₁} : Finset (Fin n)).card = 1 := Finset.card_singleton j₁
  have hlt : (j₁ : ℕ) < n := j₁.isLt
  omega

def w852906 (p : P ⟶ Spec (CommRingCat.of k)) (H : P.IdealSheafData)
    (N : List P.IdealSheafData) (Z : H.subscheme.IdealSheafData) : Prop :=
  ∀ x ∈ (Z.subschemeι ≫ H.subschemeι).ker.support,
    ∃ (U : P.Opens) (hU : IsAffineOpen U) (_ : x ∈ U) (n : ℕ) (c : w624375 p U n)
      (j₀ : Fin n) (w501155 : ℕ → Option (Fin n)) (S : Finset (Fin n)),
      w360251 H U = c.w230504 {j₀} ∧
      (∀ i, ∀ hi : i < N.length, w501155 i = none → w360251 (N[i]'hi) U = ⊤) ∧
      (∀ i, ∀ hi : i < N.length, ∀ j : Fin n, w501155 i = some j →
        w360251 (N[i]'hi) U = c.w230504 {j}) ∧
      (∀ i i' : ℕ, i < N.length → i' < N.length → ∀ j : Fin n,
        w501155 i = some j → w501155 i' = some j → i = i') ∧
      Z.ideal ⟨H.subschemeι ⁻¹ᵁ U, w044898 H hU⟩ =
        Ideal.span
          ((fun j : Fin n =>
            (H.subschemeι.appLE U (H.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.v724479 j)) ''
              (S : Set (Fin n)))

private theorem w544878 {X₁ : Scheme.{u}} {R : CommRingCat.{u}}
    {A B C : (X₁.Opens)ᵒᵖ} (h : R ⟶ X₁.presheaf.obj A) (g₁ : A ⟶ B) (g₂ : B ⟶ C) (g₃ : A ⟶ C) :
    (h ≫ X₁.presheaf.map g₁) ≫ X₁.presheaf.map g₂ = h ≫ X₁.presheaf.map g₃ := by
  rw [Category.assoc, ← Functor.map_comp, X₁.w870747 (g₁ ≫ g₂) g₃]

private theorem w701660 {X₁ Y₁ : Scheme.{u}} (f : X₁ ⟶ Y₁) (U : Y₁.Opens)
    {A B : X₁.Opens} (e : A ≤ f ⁻¹ᵁ U) (e' : B ≤ f ⁻¹ᵁ U) (hAB : A ≤ B) :
    f.appLE U A e = f.appLE U B e' ≫ X₁.presheaf.map (homOfLE hAB).op := by
  have h1 : f.appLE U A e = f.app U ≫ X₁.presheaf.map (homOfLE e).op := rfl
  have h2 : f.appLE U B e' = f.app U ≫ X₁.presheaf.map (homOfLE e').op := rfl
  rw [h1, h2]
  exact (w544878 (f.app U) (homOfLE e').op (homOfLE hAB).op (homOfLE e).op).symm

private theorem w248482 {X₁ : Scheme.{u}} (V : X₁.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp
  exact X₁.w870747 _ _

private theorem w013113 {X₁ Y₁ : Scheme.{u}} (V : X₁.Opens)
    (g : V.toScheme ⟶ Y₁) {W : V.toScheme.Opens} (e1 : W ≤ V.ι ⁻¹ᵁ V)
    (e2 : W ≤ g ⁻¹ᵁ (⊤ : Y₁.Opens)) (x : Γ(Y₁, ⊤)) :
    (V.ι.appLE V W e1).hom (V.topIso.hom.hom (g.appTop.hom x))
      = (g.appLE ⊤ W e2).hom x := by
  have htop : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro y _
    exact y.2
  have ha : V.ι.appLE V W e1
      = V.topIso.inv ≫ V.toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op := by
    rw [w701660 V.ι V e1 htop le_top, w248482 V htop]
  have hb : g.appLE (⊤ : Y₁.Opens) W e2
      = g.appTop ≫ V.toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op := by
    have h1 : g.appLE (⊤ : Y₁.Opens) W e2
        = g.appTop ≫ V.toScheme.presheaf.map (homOfLE e2).op := rfl
    rw [h1]
    exact congrArg (fun z => g.appTop ≫ z) (V.toScheme.w870747 _ _)
  rw [ha, hb]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  rw [Iso.hom_inv_id_apply]

private theorem w396587 {Y : Scheme.{u}} [IsAffine Y] (J : Ideal Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop J).ideal ⟨⊤, isAffineOpen_top Y⟩ = J := by
  simp

private theorem w315452 {X₁ : Scheme.{u}} {K : Type u} [Field K]
    {q : X₁ ⟶ Spec (CommRingCat.of K)} {U : X₁.Opens} {m : ℕ} (c : w624375 q U m)
    {W : U.toScheme.Opens} (e1 : W ≤ U.ι ⁻¹ᵁ U)
    (e2 : W ≤ c.map ⁻¹ᵁ (⊤ : (w517865 K m).Opens)) (j : Fin m) :
    (U.ι.appLE U W e1).hom (c.v724479 j)
      = (c.map.appLE ⊤ W e2).hom
          (AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up j : ULift.{u} (Fin m))) := by
  rw [w624375.w581783]
  exact w013113 U c.map e1 e2 _

private theorem w171447 {X₁ : Scheme.{u}} {K : Type u}
    [Field K] {q : X₁ ⟶ Spec (CommRingCat.of K)} {U : X₁.Opens} {m : ℕ}
    (c : w624375 q U m) (hU : IsAffineOpen U) (I : X₁.IdealSheafData) (S : Finset (Fin m))
    (h : I.ideal ⟨U, hU⟩ = Ideal.span (c.v724479 '' (S : Set (Fin m)))) :
    w360251 I U = c.w230504 S := by
  have w135706 : IsAffine (w517865 K m) := inferInstance
  have w721131 : (w774289 K m S).ideal ⟨⊤, isAffineOpen_top (w517865 K m)⟩
      = Ideal.span ((fun i : Fin m =>
          AffineSpace.coord (Spec (CommRingCat.of K)) (ULift.up i)) '' (S : Set (Fin m))) := by
    rw [w583822]
    exact w396587 _
  refine Scheme.IdealSheafData.ext (funext ?_)
  intro W
  have htop : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := by
    intro y _
    exact y.2
  have w638097 : (W.1 : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := le_trans le_top htop
  have w910611 : (W.1 : U.toScheme.Opens) ≤ c.map ⁻¹ᵁ (⊤ : (w517865 K m).Opens) := by
    intro y _
    trivial
  show (I.comap U.ι).ideal W = ((w774289 K m S).comap c.map).ideal W
  rw [I.w513275 U.ι ⟨U, hU⟩ W w638097,
    (w774289 K m S).w513275 c.map
      ⟨⊤, isAffineOpen_top (w517865 K m)⟩ W w910611,
    h, w721131, Ideal.map_span, Ideal.map_span, ← Set.image_comp, ← Set.image_comp]
  refine congrArg Ideal.span (Set.image_congr fun j _ => ?_)
  exact w315452 c w638097 w910611 j

theorem w928208 (p : P ⟶ Spec (CommRingCat.of k))
    (H : P.IdealSheafData) (N : List P.IdealSheafData) (Z : H.subscheme.IdealSheafData)
    (w270241 : w852906 p H N Z) :
    w537593 p (Z.subschemeι ≫ H.subschemeι).ker N := by
  refine w954014 ?_
  intro x hx
  obtain ⟨U, hU, hxU, n, c, j₀, w501155, S, h1, h2, h3, h4, h5⟩ := w270241 x hx
  refine ⟨U, hxU, n, c, w501155, insert j₀ S, ?_, h2, h3, ?_⟩
  · intro i hi j hj t hti w271128
    exact h4 i j hi hj t hti w271128
  · exact w171447 c hU _ (insert j₀ S)
      (w940281 p H Z hU c j₀ S h1 h5)

private theorem w263623 {Y : Scheme.{u}} (I : Y.IdealSheafData) {V : Y.Opens}
    (hV : IsAffineOpen V) {x : Y} (hxV : x ∈ V) (hx : x ∈ I.support) :
    I.ideal ⟨V, hV⟩ ≠ ⊤ := by
  obtain ⟨y, hy⟩ : ∃ y : I.subscheme, I.subschemeι.base y = x := by
    have hxs : x ∈ (I.support : Set Y) := hx
    have hxr : x ∈ Set.range I.subschemeι.base := by simpa using hxs
    exact hxr
  have hyV : y ∈ I.subschemeι ⁻¹ᵁ V := by
    show I.subschemeι.base y ∈ V
    rw [hy]
    exact hxV
  have hnt : Nontrivial Γ(I.subscheme, I.subschemeι ⁻¹ᵁ V) :=
    RingHom.domain_nontrivial (I.subscheme.presheaf.germ (I.subschemeι ⁻¹ᵁ V) y hyV).hom
  intro htop
  have w441061 : RingHom.ker (I.subschemeι.app V).hom = I.ideal ⟨V, hV⟩ :=
    Scheme.IdealSheafData.ker_subschemeι_app I ⟨V, hV⟩
  have w632446 : (1 : Γ(Y, V)) ∈ RingHom.ker (I.subschemeι.app V).hom := by
    rw [w441061, htop]
    exact Submodule.mem_top
  have w579418 : (1 : Γ(I.subscheme, I.subschemeι ⁻¹ᵁ V)) = 0 := by
    have h' := RingHom.mem_ker.mp w632446
    rwa [map_one] at h'
  exact one_ne_zero w579418

private theorem w833216 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {V : Y.Opens} (hV : IsAffineOpen V) (h : w360251 I V = ⊤) :
    I.ideal ⟨V, hV⟩ = ⊤ := by
  have w440107 : IsAffine V.toScheme := hV
  have htop : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro y _
    exact y.2
  have key := I.w513275 V.ι ⟨V, hV⟩ ⟨⊤, isAffineOpen_top V.toScheme⟩ htop
  rw [w248482 V htop] at key
  have h' : I.comap V.ι = ⊤ := h
  rw [h'] at key
  have h0 : ((⊤ : V.toScheme.IdealSheafData).ideal ⟨⊤, isAffineOpen_top V.toScheme⟩) = ⊤ := by
    simp
  rw [h0] at key
  rw [Ideal.eq_top_iff_one]
  have w313712 : (1 : Γ(V.toScheme, ⊤)) ∈ Ideal.map V.topIso.inv.hom (I.ideal ⟨V, hV⟩) := by
    rw [← key]
    exact Submodule.mem_top
  have hsurj : Function.Surjective V.topIso.inv.hom :=
    V.topIso.symm.commRingCatIsoToRingEquiv.surjective
  have hinj : Function.Injective V.topIso.inv.hom :=
    V.topIso.symm.commRingCatIsoToRingEquiv.injective
  obtain ⟨a, haI, w741467⟩ :=
    (Ideal.mem_map_iff_of_surjective _ hsurj).mp w313712
  have w350689 : a = 1 := hinj (by rw [w741467, map_one])
  exact w350689 ▸ haI

private theorem w723250 {Y : Scheme.{u}} (I : Y.IdealSheafData) {U V : Y.Opens}
    (hVU : V ≤ U) (h : w360251 I U = ⊤) : w360251 I V = ⊤ := by
  have e1 : I.comap V.ι = (I.comap U.ι).comap (Y.homOfLE hVU) := by
    rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
  have h' : I.comap U.ι = ⊤ := h
  show I.comap V.ι = ⊤
  rw [e1, h']
  simp

private theorem w557380 {X₁ : Scheme.{u}} {K : Type u} [Field K]
    {q : X₁ ⟶ Spec (CommRingCat.of K)} {U V : X₁.Opens} (hVU : V ≤ U) {m : ℕ}
    (c : w624375 q U m) (I : X₁.IdealSheafData) (S : Finset (Fin m))
    (h : w360251 I U = c.w230504 S) :
    w360251 I V = (c.v243971 hVU).w230504 S := by
  have h' : I.comap U.ι = (w774289 K m S).comap c.map := by
    rw [← w830706, h, w624375.w165618]
  rw [w830706, w624375.w165618, w624375.v720014,
    Scheme.IdealSheafData.comap_comp, ← h', ← Scheme.IdealSheafData.comap_comp,
    Scheme.homOfLE_ι]

private theorem w798407 {σ : Type u} {K : Type u} [Field K]
    {j s : σ} (hjs : j ≠ s) (r : MvPolynomial σ K)
    (hr : MvPolynomial.X s * r ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)}) :
    r ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)} := by
  classical
  obtain ⟨ψ, w225531, w088964, w401018⟩ : ∃ ψ : MvPolynomial σ K →+* MvPolynomial σ K,
      (∀ a : K, ψ (MvPolynomial.C a) = MvPolynomial.C a) ∧
        ψ (MvPolynomial.X j) = 0 ∧
        ∀ i : σ, i ≠ j → ψ (MvPolynomial.X i) = MvPolynomial.X i := by
    refine ⟨MvPolynomial.eval₂Hom (MvPolynomial.C : K →+* MvPolynomial σ K)
        (fun i : σ => if i = j then (0 : MvPolynomial σ K) else MvPolynomial.X i), ?_, ?_, ?_⟩
    · intro a
      simp
    · simp
    · intro i hi
      simp [hi]
  have w111379 : (MvPolynomial.X j : MvPolynomial σ K)
      ∈ Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)} := Ideal.mem_span_singleton_self _
  have key : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)})).comp ψ
      = Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)}) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, w225531]
    · intro i
      rw [RingHom.comp_apply]
      by_cases h : i = j
      · subst h
        rw [w088964, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr w111379).symm
      · rw [w401018 i h]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hr
  have h0 : ψ (MvPolynomial.X s * r) = 0 := by
    rw [ht, map_mul, w088964, zero_mul]
  rw [map_mul, w401018 s (Ne.symm hjs)] at h0
  have hXs : (MvPolynomial.X s : MvPolynomial σ K) ≠ 0 := MvPolynomial.X_ne_zero _
  have w183767 : ψ r = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hXs
    · exact h
  have h3 := DFunLike.congr_fun key r
  rw [RingHom.comp_apply, w183767, map_zero] at h3
  exact Ideal.Quotient.eq_zero_iff_mem.mp h3.symm

private theorem w270671 {σ : Type u} {K : Type u} [Field K] {j s : σ} (hjs : j ≠ s)
    (a b : MvPolynomial σ K ⧸ Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)})
    (h : (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)}))
            (MvPolynomial.X s) * a
        = (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X j : MvPolynomial σ K)}))
            (MvPolynomial.X s) * b) : a = b := by
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at h
  exact Ideal.Quotient.eq.mpr (w798407 hjs (a' - b') h)

private theorem w856323 {w682678 A : Type u} [CommRing w682678] [CommRing A]
    {f : w682678 →+* A} (hf : f.Etale) (I : Ideal w682678) (w : w682678)
    (hw : ∀ a b : w682678 ⧸ I,
      (Ideal.Quotient.mk I) w * a = (Ideal.Quotient.mk I) w * b → a = b)
    (x : A) (hx : f w * x ∈ Ideal.map f I) : x ∈ Ideal.map f I := by
  have hg : (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).Etale :=
    w263189 hf I
  have hy : (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map)
        ((Ideal.Quotient.mk I) w) * (Ideal.Quotient.mk (Ideal.map f I)) x = 0 := by
    rw [Ideal.quotientMap_mk, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  let w371943 : Algebra (w682678 ⧸ I) (A ⧸ Ideal.map f I) :=
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).toAlgebra
  have w339112 : Algebra.Etale (w682678 ⧸ I) (A ⧸ Ideal.map f I) := hg
  have w256916 : Module.Flat (w682678 ⧸ I) (A ⧸ Ideal.map f I) := inferInstance
  have hreg : IsSMulRegular (w682678 ⧸ I) ((Ideal.Quotient.mk I) w) := fun a b h => hw a b h
  have w766953 : IsSMulRegular (A ⧸ Ideal.map f I) ((Ideal.Quotient.mk I) w) := hreg.of_flat
  have w239453 : (Ideal.Quotient.mk I) w • (Ideal.Quotient.mk (Ideal.map f I)) x
      = (Ideal.Quotient.mk I) w • (0 : A ⧸ Ideal.map f I) := by
    rw [smul_zero]
    exact hy
  exact Ideal.Quotient.eq_zero_iff_mem.mp (w766953 w239453)

private theorem w662076 {X₁ : Scheme.{u}} {K : Type u} [Field K]
    {q : X₁ ⟶ Spec (CommRingCat.of K)} {V : X₁.Opens} (hV : IsAffineOpen V) {m : ℕ}
    (c : w624375 q V m) {j s : Fin m} (hjs : j ≠ s)
    (hmem : c.v724479 s ∈ Ideal.span {c.v724479 j}) :
    Ideal.span {c.v724479 j} = (⊤ : Ideal Γ(X₁, V)) := by
  classical
  have w860493 : Ideal.map c.w501774
      (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)})
      = Ideal.span {c.v724479 j} := by
    rw [Ideal.map_span, Set.image_singleton, c.w162317]
  have w844594 : (ULift.up j : ULift.{u} (Fin m)) ≠ ULift.up s := by
    intro h
    exact hjs (congrArg ULift.down h)
  have hu : ∀ a b : MvPolynomial (ULift.{u} (Fin m)) K ⧸
        Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)},
      (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)}))
          (MvPolynomial.X (ULift.up s)) * a
        = (Ideal.Quotient.mk
          (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)}))
          (MvPolynomial.X (ULift.up s)) * b → a = b :=
    fun a b h => w270671 w844594 a b h
  have hx' : c.w501774 (MvPolynomial.X (ULift.up s)) * 1
      ∈ Ideal.map c.w501774
        (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)}) := by
    rw [w860493, c.w162317, mul_one]
    exact hmem
  have hfin := w856323 (c.w042043 hV)
    (Ideal.span {(MvPolynomial.X (ULift.up j) : MvPolynomial (ULift.{u} (Fin m)) K)})
    (MvPolynomial.X (ULift.up s)) hu 1 hx'
  rw [w860493] at hfin
  exact (Ideal.eq_top_iff_one _).mpr hfin

theorem w590424 [CharZero k] (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] (H : P.IdealSheafData) (N : List P.IdealSheafData)
    (Z : H.subscheme.IdealSheafData)
    (hN : w059955 p (H :: N))
    (w880133 : w537593 (H.subschemeι ≫ p) Z (N.map fun D => D.comap H.subschemeι))
    (w270241 : w852906 p H N Z) :
    w537593 p (Z.subschemeι ≫ H.subschemeι).ker (H :: N) := by
  classical
  refine w954014 ?_
  intro x hx
  obtain ⟨U, hU, hxU, n, c, j₀, w501155, S, h1, h2, h3, h4, h5⟩ := w270241 x hx
  obtain ⟨-, w128625⟩ := (w992416 p (H :: N)).mp hN
  have w095810 : ∀ i : ℕ, i < N.length → w501155 i ≠ some j₀ := by
    intro i hi w787559
    obtain ⟨U', w181987, m', c', a', w376249, w743262, w885967⟩ := (w128625 x).w196662
    obtain ⟨V, w245832, hxV, w525143⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp P.isBasis_affineOpens
        (show x ∈ U ⊓ U' from ⟨hxU, w181987⟩)
    have hV : IsAffineOpen V := w245832
    have hVU : V ≤ U := le_trans w525143 inf_le_left
    have hVU' : V ≤ U' := le_trans w525143 inf_le_right
    have w856241 : w360251 (N[i]'hi) U = w360251 H U := by
      rw [h3 i hi j₀ w787559, h1]
    have w151346 : w360251 (N[i]'hi) V = w360251 H V :=
      w825490 hVU w856241
    have w068509 : (Z.subschemeι ≫ H.subschemeι).ker.ideal ⟨V, hV⟩ ≠ ⊤ :=
      w263623 _ hV hxV hx
    have w240785 : H.ideal ⟨V, hV⟩ ≠ ⊤ := by
      intro htop
      have hle := w695098 H Z ⟨V, hV⟩
      rw [htop] at hle
      exact w068509 (top_le_iff.mp hle)
    have hlen0 : 0 < (H :: N).length := by simp
    have w834501 : i + 1 < (H :: N).length := by simpa using hi
    cases w825371 : a' 0 with
    | none =>
      have w876690 : w360251 H U' = ⊤ := by simpa using w743262 0 hlen0 w825371
      exact w240785 (w833216 H hV
        (w723250 H hVU' w876690))
    | some t₀ =>
      cases w878216 : a' (i + 1) with
      | none =>
        have w365757 : w360251 (N[i]'hi) U' = ⊤ := by
          simpa using w743262 (i + 1) w834501 w878216
        have w209202 : w360251 (N[i]'hi) V = ⊤ := w723250 _ hVU' w365757
        rw [w151346] at w209202
        exact w240785 (w833216 H hV w209202)
      | some t₁ =>
        have w713276 : t₀ ≠ t₁ := by
          intro w136205
          have w783849 := w376249 0 hlen0 (i + 1) w834501 t₀ w825371 (by rw [w878216, w136205])
          exact absurd w783849 (by omega)
        have w255900 : w360251 H U' = c'.w230504 {t₀} := by
          simpa using w885967 0 hlen0 t₀ w825371
        have w341293 : w360251 (N[i]'hi) U' = c'.w230504 {t₁} := by
          simpa using w885967 (i + 1) w834501 t₁ w878216
        have w122441 : w360251 H V = (c'.v243971 hVU').w230504 {t₀} :=
          w557380 hVU' c' H {t₀} w255900
        have w189277 : w360251 H V = (c'.v243971 hVU').w230504 {t₁} := by
          rw [← w151346]
          exact w557380 hVU' c' (N[i]'hi) {t₁} w341293
        have hA : H.ideal ⟨V, hV⟩ = Ideal.span {(c'.v243971 hVU').v724479 t₀} := by
          simpa using (c'.v243971 hVU').w301477 hV H {t₀} w122441
        have hB : H.ideal ⟨V, hV⟩ = Ideal.span {(c'.v243971 hVU').v724479 t₁} := by
          simpa using (c'.v243971 hVU').w301477 hV H {t₁} w189277
        have hmem : (c'.v243971 hVU').v724479 t₁
            ∈ Ideal.span {(c'.v243971 hVU').v724479 t₀} := by
          rw [← hA, hB]
          exact Ideal.mem_span_singleton_self _
        exact w240785 (hA.trans (w662076 hV (c'.v243971 hVU') w713276 hmem))
  obtain ⟨a, ha0, w994966⟩ : ∃ a : ℕ → Option (Fin n), a 0 = some j₀ ∧ ∀ i, a (i + 1) = w501155 i :=
    ⟨fun i => if i = 0 then some j₀ else w501155 (i - 1), if_pos rfl, fun i => by
      show (if i + 1 = 0 then some j₀ else w501155 (i + 1 - 1)) = w501155 i
      rw [if_neg (by omega : ¬ (i + 1 = 0)), Nat.add_sub_cancel]⟩
  refine ⟨U, hxU, n, c, a, insert j₀ S, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t hti w271128
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        have heq : j₀ = t := by
          rw [ha0] at hti
          exact Option.some.inj hti
        rw [w994966 j'] at w271128
        rw [← heq] at w271128
        exact absurd w271128 (w095810 j' (by simpa using hj))
    | succ i' =>
      cases j with
      | zero =>
        have heq : j₀ = t := by
          rw [ha0] at w271128
          exact Option.some.inj w271128
        rw [w994966 i'] at hti
        rw [← heq] at hti
        exact absurd hti (w095810 i' (by simpa using hi))
      | succ j' =>
        rw [w994966 i'] at hti
        rw [w994966 j'] at w271128
        have hij := h4 i' j' (by simpa using hi) (by simpa using hj) t hti w271128
        omega
  · intro i hi hn
    cases i with
    | zero =>
      rw [ha0] at hn
      exact absurd hn (by simp)
    | succ i' =>
      rw [w994966 i'] at hn
      have hi' : i' < N.length := by simpa using hi
      simpa using h2 i' hi' hn
  · intro i hi t ht
    cases i with
    | zero =>
      have heq : j₀ = t := by
        rw [ha0] at ht
        exact Option.some.inj ht
      rw [← heq]
      simpa using h1
    | succ i' =>
      rw [w994966 i'] at ht
      have hi' : i' < N.length := by simpa using hi
      simpa using h3 i' hi' t ht
  · exact w171447 c hU _ (insert j₀ S)
      (w940281 p H Z hU c j₀ S h1 h5)

end w269409

end w947660
