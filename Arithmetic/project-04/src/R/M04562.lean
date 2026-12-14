import Mathlib
import R.M86799
import R.M86160
import R.M67315
import R.M73645
import R.M97060
import R.M17658

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

private theorem w850791 {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    {o : Option (Fin n)} {j : Fin n}
    (h : o.bind (fun w271445 => if P w271445 then none else some w271445) = some j) : o = some j ∧ ¬ P j := by
  cases o with
  | none => simp at h
  | some w271445 =>
    by_cases hb : P w271445
    · simp [hb] at h
    · simp [hb] at h
      subst h
      exact ⟨rfl, hb⟩

private theorem w139752 {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    {o : Option (Fin n)} {j : Fin n} (hg : o = some j)
    (h : o.bind (fun w271445 => if P w271445 then none else some w271445) = none) : P j := by
  subst hg
  by_contra hb
  simp [hb] at h

private theorem w127831 {X : Scheme.{u}} (I : X.IdealSheafData)
    (h : ∀ W : X.affineOpens, I.ideal W = ⊤) : I = ⊤ := by
  have w990265 : I.ideal = (⊤ : X.IdealSheafData).ideal := by
    funext W
    have htop : (⊤ : X.IdealSheafData).ideal W = ⊤ := rfl
    rw [h W, htop]
  exact Scheme.IdealSheafData.ext w990265

private theorem w408353 {X : Scheme.{u}} (I : X.IdealSheafData)
    {x : ↥X} {U : X.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) :
    x ∈ I.support ↔ ∀ f ∈ I.ideal ⟨U, hU⟩, x ∉ X.basicOpen f := by
  have h0 : x ∈ I.support ↔
      x ∈ X.zeroLocus (↑(I.ideal ⟨U, hU⟩) : Set Γ(X, U)) :=
    Scheme.IdealSheafData.mem_support_iff_of_mem hx
  rw [h0, Scheme.mem_zeroLocus_iff]
  exact Iff.rfl

private theorem w721720 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (f : Γ(X, U)) (x : ↥U) :
    (x : ↥X) ∈ X.basicOpen f ↔ f ∉ (hU.primeIdealOf x).asIdeal := by
  have h2 : (AlgebraicGeometry.IsAffineOpen.fromSpec hU).base
      (AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x) = (x : ↥X) :=
    AlgebraicGeometry.IsAffineOpen.fromSpec_primeIdealOf hU x
  have h1 : AlgebraicGeometry.IsAffineOpen.fromSpec hU ⁻¹ᵁ X.basicOpen f
      = PrimeSpectrum.basicOpen f :=
    AlgebraicGeometry.IsAffineOpen.fromSpec_preimage_basicOpen hU f
  constructor
  · intro hx
    have hmem : AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x
        ∈ AlgebraicGeometry.IsAffineOpen.fromSpec hU ⁻¹ᵁ X.basicOpen f := by
      show (AlgebraicGeometry.IsAffineOpen.fromSpec hU).base
        (AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x) ∈ X.basicOpen f
      rw [h2]
      exact hx
    rw [h1] at hmem
    exact (PrimeSpectrum.mem_basicOpen f _).mp hmem
  · intro hx
    have hmem : AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x ∈ PrimeSpectrum.basicOpen f :=
      (PrimeSpectrum.mem_basicOpen f _).mpr hx
    rw [← h1] at hmem
    have h3 : (AlgebraicGeometry.IsAffineOpen.fromSpec hU).base
        (AlgebraicGeometry.IsAffineOpen.primeIdealOf hU x) ∈ X.basicOpen f := hmem
    rw [h2] at h3
    exact h3

private theorem w940725 {X : Scheme.{u}} (I : X.IdealSheafData) {x : ↥X}
    {U : X.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) (g : Γ(X, U))
    (hI : I.ideal ⟨U, hU⟩ = Ideal.span {g}) (hg : x ∉ X.basicOpen g) : x ∈ I.support := by
  rw [w408353 I hU hx]
  intro f hf
  rw [hI, Ideal.mem_span_singleton] at hf
  obtain ⟨a, rfl⟩ := hf
  have hle : X.basicOpen (g * a) ≤ X.basicOpen g := by
    rw [Scheme.basicOpen_mul]
    exact inf_le_left
  exact fun hc => hg (hle hc)

private theorem w952409 {X : Scheme.{u}} (I : X.IdealSheafData) {x : ↥X}
    {U : X.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) (g : Γ(X, U))
    (hI : I.ideal ⟨U, hU⟩ = Ideal.span {g}) (hs : x ∈ I.support) :
    g ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h := (w408353 I hU hx).mp hs g
    (by rw [hI]; exact Ideal.mem_span_singleton_self g)
  by_contra hc
  exact h ((w721720 hU g ⟨x, hx⟩).mpr hc)

private theorem w972817 {W : Scheme.{u}} (Z : W.IdealSheafData)
    (z : ↥Z.subscheme) : Z.subschemeι.base z ∈ Z.support := by
  have h : Z.subschemeι.base z ∈ Set.range Z.subschemeι.base := ⟨z, rfl⟩
  rwa [Scheme.IdealSheafData.range_subschemeι] at h

private theorem w581975 {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (I : X.IdealSheafData) (f : Γ(X, U))
    (hI : I.ideal ⟨U, hU⟩ = Ideal.span {f}) {V : X.Opens} (w245832 : V ≤ X.basicOpen f) :
    w360251 I V = ⊤ := by
  have w105713 : X.basicOpen f ≤ U := X.basicOpen_le f
  have hVU : V ≤ U := w245832.trans w105713
  rw [w830706]
  refine w127831 _ ?_
  intro w989068
  have e : (w989068 : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ U := fun x _ => hVU x.2
  have e' : (w989068 : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ X.basicOpen f := fun x _ => w245832 x.2
  rw [Scheme.IdealSheafData.w214996 I V.ι ⟨U, hU⟩ w989068 e {f} hI,
    Set.image_singleton, Ideal.span_singleton_eq_top]
  have hfac : V.ι.appLE U (w989068 : (V.toScheme).Opens) e
      = X.presheaf.map (homOfLE w105713).op ≫
        V.ι.appLE (X.basicOpen f) (w989068 : (V.toScheme).Opens) e' := by
    rw [Scheme.Hom.map_appLE]
  have hcp : ((X.presheaf.map (homOfLE w105713).op ≫
        V.ι.appLE (X.basicOpen f) (w989068 : (V.toScheme).Opens) e').hom) f
      = (V.ι.appLE (X.basicOpen f) (w989068 : (V.toScheme).Opens) e').hom
          ((X.presheaf.map (homOfLE w105713).op).hom f) := rfl
  rw [hfac, hcp]
  exact IsUnit.map _ (X.toRingedSpace.isUnit_res_basicOpen f)

private def w478141 (m : ℕ) (S : Finset (Fin m)) (t : Fin m) : Option (Fin (m - S.card)) :=
  if h : t ∈ S then none else some (Classical.choose (w695951 m S h))

private theorem w803426 (m : ℕ) (S : Finset (Fin m)) (t : Fin m) :
    w478141 m S t =
      if h : t ∈ S then none else some (Classical.choose (w695951 m S h)) :=
  rfl

private theorem w066996 (m : ℕ) (S : Finset (Fin m)) {t : Fin m}
    {j : Fin (m - S.card)} : w478141 m S t = some j ↔ w677404 m S j = t := by
  constructor
  · intro h
    by_cases ht : t ∈ S
    · rw [w803426, dif_pos ht] at h
      simp at h
    · rw [w803426, dif_neg ht] at h
      have hj : Classical.choose (w695951 m S ht) = j := Option.some.inj h
      have hspec := Classical.choose_spec (w695951 m S ht)
      rw [hj] at hspec
      exact hspec
  · intro h
    have ht : t ∉ S := by
      rw [← h]
      exact w246968 m S j
    rw [w803426, dif_neg ht]
    have hspec := Classical.choose_spec (w695951 m S ht)
    have heq : Classical.choose (w695951 m S ht) = j :=
      (w677404 m S).injective (by rw [hspec, h])
    rw [heq]

private theorem w217081 (m : ℕ) (S : Finset (Fin m)) (o : Option (Fin m))
    (j : Fin (m - S.card)) (h : o.bind (w478141 m S) = some j) :
    o = some (w677404 m S j) := by
  cases o with
  | none => simp at h
  | some t =>
    have h' : w478141 m S t = some j := h
    rw [(w066996 m S).mp h']

private theorem w023273 (m : ℕ) (S : Finset (Fin m)) (o : Option (Fin m))
    (hnot : ∀ t, o = some t → t ∉ S) (h : o.bind (w478141 m S) = none) : o = none := by
  cases o with
  | none => rfl
  | some t =>
    exfalso
    have h' : w478141 m S t = none := h
    rw [w803426, dif_neg (hnot t rfl)] at h'
    simp at h'

section Pullback

variable {Y Y' : Scheme.{u}} {k : Type u} [Field k] {p : Y ⟶ Spec (CommRingCat.of k)}
  {V : Y.Opens} {n : ℕ}

theorem w170254 (c : w624375 p V n) (f : Y' ⟶ Y)
    [IsOpenImmersion f] :
    (morphismRestrict f V ≫ c.map) ≫ w382548 k n = (f ⁻¹ᵁ V).ι ≫ (f ≫ p) := by
  rw [Category.assoc, c.w876678, ← Category.assoc, morphismRestrict_ι, Category.assoc]

theorem w091015 (c : w624375 p V n) (f : Y' ⟶ Y) [IsOpenImmersion f] :
    Etale (morphismRestrict f V ≫ c.map) := by
  have h0 : IsOpenImmersion (morphismRestrict f V ≫ V.ι) := by
    rw [morphismRestrict_ι]
    infer_instance
  have h1 : IsOpenImmersion (morphismRestrict f V) :=
    IsOpenImmersion.of_comp (morphismRestrict f V) V.ι
  have h2 : Etale c.map := c.w790410
  have h3 : Etale (morphismRestrict f V) := inferInstance
  infer_instance

def w624375.w237243 (c : w624375 p V n) (f : Y' ⟶ Y) [IsOpenImmersion f] :
    w624375 (f ≫ p) (f ⁻¹ᵁ V) n :=
  ⟨morphismRestrict f V ≫ c.map, w170254 c f,
    w091015 c f⟩

theorem w624375.w418444 (c : w624375 p V n) (f : Y' ⟶ Y)
    [IsOpenImmersion f] :
    (c.w237243 f).map = morphismRestrict f V ≫ c.map :=
  rfl

private theorem w599368 (c : w624375 p V n)
    (f : Y' ⟶ Y) [IsOpenImmersion f] (D : Y.IdealSheafData) (S : Finset (Fin n))
    (h : w360251 D V = c.w230504 S) :
    w360251 (D.comap f) (f ⁻¹ᵁ V) = (c.w237243 f).w230504 S := by
  have h1 : (c.w237243 f).w230504 S
      = (c.w230504 S).comap (morphismRestrict f V) := by
    rw [w624375.w165618, w624375.w165618,
      w624375.w418444, Scheme.IdealSheafData.comap_comp]
  rw [h1, ← h, w830706, w830706, ← Scheme.IdealSheafData.comap_comp,
    ← morphismRestrict_ι, Scheme.IdealSheafData.comap_comp]

end Pullback

theorem w502470 {Y Y' : Scheme.{u}} (f : Y' ⟶ Y) (V : Y.Opens)
    (D : Y.IdealSheafData) (h : w360251 D V = ⊤) :
    w360251 (D.comap f) (f ⁻¹ᵁ V) = ⊤ := by
  have h1 : w360251 (D.comap f) (f ⁻¹ᵁ V)
      = (w360251 D V).comap (morphismRestrict f V) := by
    rw [w830706, w830706, ← Scheme.IdealSheafData.comap_comp,
      ← morphismRestrict_ι, Scheme.IdealSheafData.comap_comp]
  rw [h1, h, Scheme.IdealSheafData.comap_top]

theorem w538088 {α : Type*} {β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {A O : Set α} {g : α → β} {C : Set β} (hA : IsIrreducible A)
    (hO : IsOpen O) (w287946 : (A ∩ O).Nonempty) (hg : Continuous g) (hC : IsClosed C)
    (h : g '' (A ∩ O) ⊆ C) : g '' A ⊆ C := by
  have hsub : A ⊆ closure (A ∩ O) := by
    intro x hx
    rw [mem_closure_iff]
    intro u hu hxu
    obtain ⟨z, hz⟩ := hA.2 u O hu hO ⟨x, hx, hxu⟩ w287946
    exact ⟨z, hz.2.1, hz.1, hz.2.2⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 : g x ∈ g '' closure (A ∩ O) := ⟨x, hsub hx, rfl⟩
  exact closure_minimal h hC (image_closure_subset_closure_image hg h1)

section Normalize

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}

theorem w870942 (F : List X.IdealSheafData) (y : ↥X) (U : X.Opens)
    (hU : IsAffineOpen U) (hyU : y ∈ U) {n : ℕ} (c : w624375 p U n) (γ : ℕ → Option (Fin n))
    (hdesc : ∀ i, ∀ hi : i < F.length,
      (γ i = none → w360251 (F[i]'hi) U = ⊤) ∧
        ∀ j, γ i = some j → w360251 (F[i]'hi) U = c.w230504 {j})
    (hinj : ∀ i i', i < F.length → i' < F.length → ∀ j, γ i = some j → γ i' = some j → i = i') :
    ∃ (U' : X.Opens) (hU' : IsAffineOpen U') (hy' : y ∈ U') (n' : ℕ)
      (c' : w624375 p U' n') (γ' : ℕ → Option (Fin n')),
      (∀ i, ∀ hi : i < F.length,
        (γ' i = none → w360251 (F[i]'hi) U' = ⊤) ∧
          ∀ j, γ' i = some j → w360251 (F[i]'hi) U' = c'.w230504 {j}) ∧
      (∀ i i', i < F.length → i' < F.length → ∀ j, γ' i = some j → γ' i' = some j → i = i') ∧
      (∀ i, i < F.length → ∀ j, γ' i = some j →
        c'.v724479 j ∈ (hU'.primeIdealOf ⟨y, hy'⟩).asIdeal) := by
  classical
  set w839332 : Finset (Fin n) :=
    Finset.univ.filter (fun j => c.v724479 j ∉ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal) with w024305
  have w967068 : ∀ j : Fin n, j ∈ w839332 ↔ c.v724479 j ∉ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    intro j
    rw [w024305]
    simp
  set t : Γ(X, U) := ∏ j ∈ w839332, c.v724479 j with w709570
  have ht : t ∉ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    have hmem : ∀ j ∈ w839332, c.v724479 j ∈ Ideal.primeCompl (hU.primeIdealOf ⟨y, hyU⟩).asIdeal :=
      fun j hj => (w967068 j).mp hj
    have w728137 := Submonoid.prod_mem (Ideal.primeCompl (hU.primeIdealOf ⟨y, hyU⟩).asIdeal) hmem
    rw [← w709570] at w728137
    exact w728137
  have hUt : IsAffineOpen (X.basicOpen t) := hU.basicOpen t
  have hle : X.basicOpen t ≤ U := X.basicOpen_le t
  have hy' : y ∈ X.basicOpen t := (w721720 hU t ⟨y, hyU⟩).mpr ht
  have w457587 : ∀ j ∈ w839332, X.basicOpen t ≤ X.basicOpen (c.v724479 j) := by
    intro j hj
    have hsplit : t = c.v724479 j * ∏ i ∈ w839332.erase j, c.v724479 i := by
      rw [w709570]
      exact (Finset.mul_prod_erase w839332 (fun i => c.v724479 i) hj).symm
    rw [hsplit, Scheme.basicOpen_mul]
    exact inf_le_left
  refine ⟨X.basicOpen t, hUt, hy', n, c.v243971 hle,
    fun i => (γ i).bind (fun w271445 => if w271445 ∈ w839332 then none else some w271445), ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hA, hB⟩ := hdesc i hi
    constructor
    · intro hnone
      have w743262 : (γ i).bind (fun w271445 => if w271445 ∈ w839332 then none else some w271445) = none := hnone
      by_cases hg : γ i = none
      · exact w723250 _ hle (hA hg)
      · obtain ⟨w271445, hj0⟩ := Option.ne_none_iff_exists'.mp hg
        have hb : w271445 ∈ w839332 := w139752 (fun w630743 => w630743 ∈ w839332) hj0 w743262
        have w547959 : (F[i]'hi).ideal ⟨U, hU⟩ = Ideal.span {c.v724479 w271445} := by
          rw [c.w301477 hU _ _ (hB w271445 hj0), Finset.coe_singleton,
            Set.image_singleton]
        exact w581975 hU _ (c.v724479 w271445) w547959 (w457587 w271445 hb)
    · intro j hj
      have hj' : (γ i).bind (fun w271445 => if w271445 ∈ w839332 then none else some w271445) = some j := hj
      obtain ⟨hg, hb⟩ := w850791 (fun w630743 => w630743 ∈ w839332) hj'
      exact w575961 hle c _ _ (hB j hg)
  · intro i i' hi hi' j hj hj'
    have w110581 : (γ i).bind (fun w271445 => if w271445 ∈ w839332 then none else some w271445) = some j := hj
    have w246939 : (γ i').bind (fun w271445 => if w271445 ∈ w839332 then none else some w271445) = some j := hj'
    exact hinj i i' hi hi' j (w850791 (fun w630743 => w630743 ∈ w839332) w110581).1
      (w850791 (fun w630743 => w630743 ∈ w839332) w246939).1
  · intro i hi j hj
    obtain ⟨_, hB⟩ := hdesc i hi
    have hj' : (γ i).bind (fun w271445 => if w271445 ∈ w839332 then none else some w271445) = some j := hj
    obtain ⟨hg, hb⟩ := w850791 (fun w630743 => w630743 ∈ w839332) hj'
    have w141082 : c.v724479 j ∈ (hU.primeIdealOf ⟨y, hyU⟩).asIdeal := by
      by_contra hcon
      exact hb ((w967068 j).mpr hcon)
    have w124356 : (F[i]'hi).ideal ⟨U, hU⟩ = Ideal.span {c.v724479 j} := by
      rw [c.w301477 hU _ _ (hB j hg), Finset.coe_singleton, Set.image_singleton]
    have w178864 : y ∉ X.basicOpen (c.v724479 j) := fun hc =>
      (w721720 hU (c.v724479 j) ⟨y, hyU⟩).mp hc w141082
    have w792578 : y ∈ (F[i]'hi).support :=
      w940725 _ hU hyU (c.v724479 j) w124356 w178864
    have w568390 : (F[i]'hi).ideal ⟨X.basicOpen t, hUt⟩
        = Ideal.span {(c.v243971 hle).v724479 j} := by
      rw [(c.v243971 hle).w301477 hUt _ _
        (w575961 hle c _ _ (hB j hg)), Finset.coe_singleton,
        Set.image_singleton]
    exact w952409 _ hUt hy' _ w568390 w792578

end Normalize

section w717634

variable {W : Scheme.{u}} {k : Type u} [Field k]

theorem w163849 (q : W ⟶ Spec (CommRingCat.of k))
    (E : List W.IdealSheafData) (Z : W.IdealSheafData) (w512847 : w537593 q Z E)
    (T : Z.subscheme.Opens)
    (hcomp : ∀ D ∈ E, ∀ C ∈ irreducibleComponents ↥T.toScheme,
      ¬ ((T.ι ≫ Z.subschemeι).base '' C ⊆ (D.support : Set ↥W)))
    (y : ↥T.toScheme) :
    ∃ (U : T.toScheme.Opens) (_ : IsAffineOpen U) (_ : y ∈ U) (n : ℕ)
      (c : w624375 (T.ι ≫ (Z.subschemeι ≫ q)) U n) (γ : ℕ → Option (Fin n)),
      (∀ i, ∀ hi : i < E.length,
        (γ i = none → w360251 ((E[i]'hi).comap (T.ι ≫ Z.subschemeι)) U = ⊤) ∧
          ∀ j, γ i = some j →
            w360251 ((E[i]'hi).comap (T.ι ≫ Z.subschemeι)) U = c.w230504 {j}) ∧
      (∀ i i', i < E.length → i' < E.length → ∀ j, γ i = some j → γ i' = some j → i = i') := by
  classical
  have hbase : ∀ z : ↥T.toScheme,
      (T.ι ≫ Z.subschemeι).base z = Z.subschemeι.base (T.ι.base z) := fun _ => rfl
  have hcont : Continuous fun z : ↥T.toScheme => (T.ι ≫ Z.subschemeι).base z :=
    (T.ι ≫ Z.subschemeι).base.hom.continuous
  have hw : Z.subschemeι.base (T.ι.base y) ∈ Z.support := w972817 Z _
  obtain ⟨U, w616946, m, c, a, S, hainj, w221168, w189300, hZU⟩ := w512847.w196662 hw
  obtain ⟨U₀, w073576, w369790, w585544⟩ := exists_isAffineOpen_mem_and_subset w616946
  have w774986 : w360251 Z U₀ = (c.v243971 w585544).w230504 S :=
    w575961 w585544 c Z S hZU
  have w164718 : ∀ (i : ℕ) (hi : i < E.length), a i = none →
      w360251 (E[i]'hi) U₀ = ⊤ := fun i hi h =>
    w723250 _ w585544 (w221168 i hi h)
  have w839519 : ∀ (i : ℕ) (hi : i < E.length) (t : Fin m), a i = some t →
      w360251 (E[i]'hi) U₀ = (c.v243971 w585544).w230504 {t} := fun i hi t h =>
    w575961 w585544 c _ _ (w189300 i hi t h)
  have w324186 : ∀ (i : ℕ) (hi : i < E.length) (t : Fin m), a i = some t → t ∉ S := by
    intro i hi t hat htS
    have w525367 : (E[i]'hi).ideal ⟨U₀, w073576⟩ ≤ Z.ideal ⟨U₀, w073576⟩ := by
      rw [(c.v243971 w585544).w301477 w073576 _ _ (w839519 i hi t hat),
        (c.v243971 w585544).w301477 w073576 _ _ w774986,
        Finset.coe_singleton, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨t, Finset.mem_coe.mpr htS, rfl⟩
    refine hcomp (E[i]'hi) (List.getElem_mem hi) (irreducibleComponent y)
      (irreducibleComponent_mem_irreducibleComponents y) ?_
    refine w538088 isIrreducible_irreducibleComponent
      (U₀.2.preimage hcont) ⟨y, mem_irreducibleComponent, ?_⟩ hcont
      (E[i]'hi).support.2 ?_
    · show (T.ι ≫ Z.subschemeι).base y ∈ (U₀ : Set ↥W)
      rw [hbase y]
      exact w369790
    · rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
      have w013879 : (T.ι ≫ Z.subschemeι).base z ∈ U₀ := hz
      have w023101 : (T.ι ≫ Z.subschemeι).base z ∈ Z.support := by
        rw [hbase z]
        exact w972817 Z _
      exact (w408353 _ w073576 w013879).mpr
        (fun f hf => (w408353 Z w073576 w013879).mp w023101 f (w525367 hf))
  have hyV : y ∈ T.ι ⁻¹ᵁ (Z.subschemeι ⁻¹ᵁ U₀) := w369790
  obtain ⟨U₁, w359897, w241600, w526952⟩ := exists_isAffineOpen_mem_and_subset hyV
  set d := (c.v243971 w585544).w417310 w073576 Z S w774986 with hd
  set d' := d.w237243 T.ι with hd'
  refine ⟨U₁, w359897, w241600, m - S.card, d'.v243971 w526952,
    fun i => (a i).bind (w478141 m S), ?_, ?_⟩
  · intro i hi
    constructor
    · intro hnone
      have w743262 : (a i).bind (w478141 m S) = none := hnone
      have ha : a i = none :=
        w023273 m S (a i) (fun t ht => w324186 i hi t ht) w743262
      have h1 := w164718 i hi ha
      have h2 : w360251 ((E[i]'hi).comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U₀) = ⊤ :=
        w475252 Z U₀ _ h1
      have h3 : w360251 (((E[i]'hi).comap Z.subschemeι).comap T.ι)
          (T.ι ⁻¹ᵁ (Z.subschemeι ⁻¹ᵁ U₀)) = ⊤ :=
        w502470 T.ι _ _ h2
      have h4 := w723250 _ w526952 h3
      rw [Scheme.IdealSheafData.comap_comp]
      exact h4
    · intro j hj
      have hj' : (a i).bind (w478141 m S) = some j := hj
      have ha : a i = some (w677404 m S j) := w217081 m S (a i) j hj'
      have h1 := w839519 i hi _ ha
      have h2 : w360251 ((E[i]'hi).comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U₀)
          = d.w230504 {j} :=
        (c.v243971 w585544).w886291 w073576 Z S w774986 j _ h1
      have h3 : w360251 (((E[i]'hi).comap Z.subschemeι).comap T.ι)
          (T.ι ⁻¹ᵁ (Z.subschemeι ⁻¹ᵁ U₀)) = d'.w230504 {j} :=
        w599368 d T.ι _ _ h2
      have h4 := w575961 w526952 d' _ _ h3
      rw [Scheme.IdealSheafData.comap_comp]
      exact h4
  · intro i i' hi hi' j hj hj'
    have w110581 : (a i).bind (w478141 m S) = some j := hj
    have w246939 : (a i').bind (w478141 m S) = some j := hj'
    exact hainj i hi i' hi' (w677404 m S j) (w217081 m S (a i) j w110581)
      (w217081 m S (a i') j w246939)

theorem w415674 (q : W ⟶ Spec (CommRingCat.of k)) [Smooth q]
    (E : List W.IdealSheafData) (w800076 : w059955 q E) (Z : W.IdealSheafData)
    (w512847 : w537593 q Z E) (T : Z.subscheme.Opens)
    (w513203 : IsClosed (T : Set ↥Z.subscheme))
    (hcomp : ∀ D ∈ E, ∀ C ∈ irreducibleComponents ↥T.toScheme,
      ¬ ((T.ι ≫ Z.subschemeι).base '' C ⊆ (D.support : Set ↥W)))
    (y : ↥T.toScheme) :
    ∃ (U : T.toScheme.Opens) (hU : IsAffineOpen U) (hy : y ∈ U) (n : ℕ)
      (c : w624375 (T.ι ≫ (Z.subschemeι ≫ q)) U n) (γ : ℕ → Option (Fin n)),
      (∀ i, ∀ hi : i < E.length,
        (γ i = none → w360251 ((E[i]'hi).comap (T.ι ≫ Z.subschemeι)) U = ⊤) ∧
          ∀ j, γ i = some j →
            w360251 ((E[i]'hi).comap (T.ι ≫ Z.subschemeι)) U = c.w230504 {j}) ∧
      (∀ i i', i < E.length → i' < E.length → ∀ j, γ i = some j → γ i' = some j → i = i') ∧
      (∀ i, i < E.length → ∀ j, γ i = some j → c.v724479 j ∈ (hU.primeIdealOf ⟨y, hy⟩).asIdeal) := by
  classical
  obtain ⟨U, hU, hy, n, c, γ, hdesc, hinj⟩ :=
    w163849 q E Z w512847 T hcomp y
  have hlen : (E.map fun D : W.IdealSheafData => D.comap (T.ι ≫ Z.subschemeι)).length
      = E.length := by
    simp
  have w329843 : ∀ i, ∀ hi : i < (E.map fun D : W.IdealSheafData =>
        D.comap (T.ι ≫ Z.subschemeι)).length,
      (γ i = none → w360251 ((E.map fun D : W.IdealSheafData =>
          D.comap (T.ι ≫ Z.subschemeι))[i]'hi) U = ⊤) ∧
        ∀ j, γ i = some j → w360251 ((E.map fun D : W.IdealSheafData =>
          D.comap (T.ι ≫ Z.subschemeι))[i]'hi) U = c.w230504 {j} := by
    intro i hi
    have hi' : i < E.length := by rwa [hlen] at hi
    obtain ⟨hA, hB⟩ := hdesc i hi'
    simp only [List.getElem_map]
    exact ⟨hA, hB⟩
  have w376249 : ∀ i i', i < (E.map fun D : W.IdealSheafData =>
      D.comap (T.ι ≫ Z.subschemeι)).length →
      i' < (E.map fun D : W.IdealSheafData => D.comap (T.ι ≫ Z.subschemeι)).length →
      ∀ j, γ i = some j → γ i' = some j → i = i' := by
    intro i i' hi hi' j h1 h2
    rw [hlen] at hi hi'
    exact hinj i i' hi hi' j h1 h2
  obtain ⟨U', hU', hy', n', c', γ', h1, h2, h3⟩ :=
    w870942
      (E.map fun D : W.IdealSheafData => D.comap (T.ι ≫ Z.subschemeι)) y U hU hy c γ
      w329843 w376249
  refine ⟨U', hU', hy', n', c', γ', ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < (E.map fun D : W.IdealSheafData =>
        D.comap (T.ι ≫ Z.subschemeι)).length := by
      rw [hlen]; exact hi
    obtain ⟨hA, hB⟩ := h1 i hi'
    simp only [List.getElem_map] at hA hB
    exact ⟨hA, hB⟩
  · intro i i' hi hi' j hj hj'
    exact h2 i i' (by rw [hlen]; exact hi) (by rw [hlen]; exact hi') j hj hj'
  · intro i hi j hj
    exact h3 i (by rw [hlen]; exact hi) j hj

end w717634

end w947660
