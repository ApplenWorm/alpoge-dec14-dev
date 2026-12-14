import Mathlib
import R.M73586
import R.M98547
import R.M66304
import R.M09965
import R.M97060
import R.M97966
import R.M29553
import R.M20108
import R.M17658
import R.M91027
import R.M44920
import R.M37205
import R.M63285
import R.M50169
import R.M28420
import R.M99844
import R.M83030
import R.M42939
import R.M20838
import R.M04777
import R.M88987
import R.M07460
import R.M49967
import R.M19847
import R.M99152
import R.M95436
import R.M25883
import R.M94005
import R.M45287
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

section w116301

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {N : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}

def w570236.w428175 (s : w570236 p N μ E) (M : X.IdealSheafData) (m : ℕ) :
    ∀ i : ℕ, (s.v482225 i).IdealSheafData
  | 0 => M.comap s.isoZero.hom
  | i + 1 =>
      (w570236.w428175 s M m i).comap (s.w058096 i) * s.w504989 i ^ (μ - m)

@[simp]
theorem w570236.w642683 (s : w570236 p N μ E) (M : X.IdealSheafData)
    (m : ℕ) : w570236.w428175 s M m 0 = M.comap s.isoZero.hom :=
  rfl

@[simp]
theorem w570236.w877838 (s : w570236 p N μ E) (M : X.IdealSheafData)
    (m i : ℕ) :
    w570236.w428175 s M m (i + 1) =
      (w570236.w428175 s M m i).comap (s.w058096 i) * s.w504989 i ^ (μ - m) :=
  rfl

def w570236.w509121 (s : w570236 p N μ E) (I : X.IdealSheafData) (m : ℕ) :
    ∀ i : ℕ, (s.v482225 i).IdealSheafData
  | 0 => I.comap s.isoZero.hom
  | i + 1 =>
      v224228 ((w570236.w509121 s I m i).comap (s.w058096 i)) (s.w504989 i) m

@[simp]
theorem w570236.w570185 (s : w570236 p N μ E) (I : X.IdealSheafData)
    (m : ℕ) : w570236.w509121 s I m 0 = I.comap s.isoZero.hom :=
  rfl

@[simp]
theorem w570236.w585524 (s : w570236 p N μ E) (I : X.IdealSheafData)
    (m i : ℕ) :
    w570236.w509121 s I m (i + 1) =
      v224228 ((w570236.w509121 s I m i).comap (s.w058096 i)) (s.w504989 i) m :=
  rfl

end w116301

section Transport

variable {A B : Scheme.{u}}

private theorem w628731 {A' B' : Scheme.{u}} (f : A' ⟶ B') (I : B'.IdealSheafData) :
    (↑(I.comap f).support : Set ↥A') = ⇑f.base ⁻¹' (↑I.support : Set ↥B') := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
  rfl

private theorem w151530 {A' B' : Scheme.{u}} (f : A' ⟶ B') :
    (1 : B'.IdealSheafData).comap f = 1 := by
  simp

private theorem v555468 {Y : Scheme.{u}} (P Q : Y.IdealSheafData) :
    (↑(P * Q).support : Set ↥Y) ⊆ (↑P.support : Set ↥Y) ∪ (↑Q.support : Set ↥Y) := by
  rw [Scheme.IdealSheafData.support_mul]
  exact Set.Subset.rfl

private theorem w193919 {Y : Scheme.{u}} (P : Y.IdealSheafData) (n : ℕ) :
    (↑(P ^ n).support : Set ↥Y) ⊆ (↑P.support : Set ↥Y) := by
  rcases eq_or_ne n 0 with rfl | hn
  · intro x hx
    have h1 : w787969 (P ^ 0) x = ⊤ := by
      rw [w519673, pow_zero, ← Ideal.one_eq_top]
    exact absurd h1 ((w784718 (P ^ 0) x).1 hx)
  · rw [Scheme.IdealSheafData.support_pow]
    exact hn

private theorem w239068 {Y : Scheme.{u}} (P Q : Y.IdealSheafData) :
    (↑Q.support : Set ↥Y) ⊆ (↑(P * Q).support : Set ↥Y) := by
  rw [Scheme.IdealSheafData.support_mul]
  exact Set.subset_union_right

private theorem w833010 {Y : Scheme.{u}} {C S : Set ↥Y} (h1 : IsIrreducible C)
    (h2 : C ⊆ S) (h3 : ∀ C', IsIrreducible C' → C' ⊆ S → C ⊆ C' → C' ⊆ C) :
    w127129 C S := by
  unfold w127129
  exact ⟨h1, h2, fun C' hC' w422697 w444808 => Set.Subset.antisymm (h3 C' hC' w444808 w422697) w422697⟩

private theorem w074973 {Y : Scheme.{u}} {C S : Set ↥Y} (h : w127129 C S) :
    IsIrreducible C ∧ C ⊆ S ∧ ∀ C', IsIrreducible C' → C' ⊆ S → C ⊆ C' → C' ⊆ C := by
  unfold w127129 at h
  exact ⟨h.1, h.2.1, fun C' hC' w444808 w422697 => (h.2.2 C' hC' w422697 w444808).subset⟩

private theorem w243746 {Y : Scheme.{u}} {U V : Y.Opens} (h : U ≤ V)
    (D : Y.IdealSheafData) : (D.comap V.ι).comap (Y.homOfLE h) = D.comap U.ι := by
  rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]

private theorem w173675 {Y : Scheme.{u}} {E : List Y.IdealSheafData}
    {U V : Y.Opens} (h : U ≤ V) :
    ∀ y ∈ Submonoid.closure ((fun D : Y.IdealSheafData => D.comap V.ι) '' {D | D ∈ E}),
      y.comap (Y.homOfLE h) ∈
        Submonoid.closure ((fun D : Y.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}) := by
  intro y hy
  induction hy using Submonoid.closure_induction with
  | mem D hD =>
      obtain ⟨D₀, w341762, rfl⟩ := hD
      rw [w243746]
      exact Submonoid.subset_closure ⟨D₀, w341762, rfl⟩
  | one =>
      rw [w151530]
      exact one_mem _
  | mul a b _ _ iha ihb =>
      rw [Scheme.IdealSheafData.w918994]
      exact mul_mem iha ihb

private theorem w863163 {Y : Scheme.{u}} {E : List Y.IdealSheafData}
    {D : Y.IdealSheafData} (hD : D ∈ E) : w872467 E D := by
  rw [w900416]
  intro x
  refine ⟨⊤, trivial, ?_⟩
  exact Submonoid.subset_closure ⟨D, hD, rfl⟩

private theorem w155942 {Y : Scheme.{u}} (E : List Y.IdealSheafData)
    {P Q : Y.IdealSheafData} (hP : w872467 E P) (hQ : w872467 E Q) :
    w872467 E (P * Q) := by
  rw [w900416] at hP hQ ⊢
  intro x
  obtain ⟨w383021, hx1, h1⟩ := hP x
  obtain ⟨w851666, hx2, h2⟩ := hQ x
  refine ⟨w383021 ⊓ w851666, ⟨hx1, hx2⟩, ?_⟩
  have w456038 := w173675 (E := E) (inf_le_left : w383021 ⊓ w851666 ≤ w383021) _ h1
  have w475049 := w173675 (E := E) (inf_le_right : w383021 ⊓ w851666 ≤ w851666) _ h2
  rw [w243746] at w456038 w475049
  rw [Scheme.IdealSheafData.w918994]
  exact mul_mem w456038 w475049

private theorem w750566 {Y : Scheme.{u}} (E : List Y.IdealSheafData)
    {P : Y.IdealSheafData} (hP : w872467 E P) (n : ℕ) : w872467 E (P ^ n) := by
  rw [w900416] at hP ⊢
  intro x
  obtain ⟨U, hxU, h⟩ := hP x
  refine ⟨U, hxU, ?_⟩
  rw [Scheme.IdealSheafData.w074049]
  exact pow_mem h n

private theorem w038173 {Y : Scheme.{u}} (L2 : List Y.IdealSheafData) :
    ∀ (L : List Y.IdealSheafData), (∀ D ∈ L, w872467 L2 D) → ∀ x : ↥Y,
      ∃ V : Y.Opens, x ∈ V ∧ ∀ D ∈ L, D.comap V.ι ∈
        Submonoid.closure ((fun D' : Y.IdealSheafData => D'.comap V.ι) '' {D' | D' ∈ L2}) := by
  intro L
  induction L with
  | nil =>
      intro _ x
      refine ⟨⊤, trivial, ?_⟩
      intro D hD
      exact absurd hD (by simp)
  | cons w109557 L ih =>
      intro w264725 x
      obtain ⟨w844658, w173526, hV1⟩ := ih (fun D hD => w264725 D (by simp [hD])) x
      obtain ⟨w486047, w809055, hV2⟩ :=
        (w900416 L2 w109557).1 (w264725 w109557 (by simp)) x
      refine ⟨w844658 ⊓ w486047, ⟨w173526, w809055⟩, ?_⟩
      intro D hD
      rcases List.mem_cons.1 hD with rfl | hD'
      · have hk := w173675 (E := L2) (inf_le_right : w844658 ⊓ w486047 ≤ w486047) _ hV2
        rwa [w243746] at hk
      · have hk := w173675 (E := L2) (inf_le_left : w844658 ⊓ w486047 ≤ w844658) _ (hV1 D hD')
        rwa [w243746] at hk

private theorem w361315 {Y : Scheme.{u}} {L1 L2 : List Y.IdealSheafData}
    (h : ∀ D ∈ L1, w872467 L2 D) {P : Y.IdealSheafData} (hP : w872467 L1 P) :
    w872467 L2 P := by
  rw [w900416] at hP ⊢
  intro x
  obtain ⟨U, hxU, hU⟩ := hP x
  obtain ⟨w105420, w534310, hV0⟩ := w038173 L2 L1 h x
  refine ⟨U ⊓ w105420, ⟨hxU, w534310⟩, ?_⟩
  have h1 := w173675 (E := L1) (inf_le_left : U ⊓ w105420 ≤ U) _ hU
  rw [w243746] at h1
  refine Submonoid.closure_le.2 ?_ h1
  rintro y ⟨D, hD, rfl⟩
  have h2 := w173675 (E := L2) (inf_le_right : U ⊓ w105420 ≤ w105420) _ (hV0 D hD)
  rwa [w243746] at h2

private theorem w973720 {Y : Scheme.{u}} (D' A' B' : Y.IdealSheafData)
    (h : ∀ x : ↥Y, ∃ (U : Y.Opens) (ε : ℕ), x ∈ U ∧
      D'.comap U.ι = A'.comap U.ι * B'.comap U.ι ^ ε) :
    (↑D'.support : Set ↥Y) ⊆ (↑A'.support : Set ↥Y) ∪ (↑B'.support : Set ↥Y) := by
  intro x hx
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨hA, hB⟩ := hcon
  obtain ⟨U, ε, hxU, heq⟩ := h x
  have w671926 : w900427 A' x = 0 := (w392610 A' x).2 hA
  have hB0 : w900427 B' x = 0 := (w392610 B' x).2 hB
  have w771466 : w900427 (A'.comap U.ι) (⟨x, hxU⟩ : ↥U) = 0 := by
    rw [w602465 U.ι A' (⟨x, hxU⟩ : ↥U)]
    exact w671926
  have w349350 : w900427 (B'.comap U.ι) (⟨x, hxU⟩ : ↥U) = 0 := by
    rw [w602465 U.ι B' (⟨x, hxU⟩ : ↥U)]
    exact hB0
  have hnA := (w392610 (A'.comap U.ι) (⟨x, hxU⟩ : ↥U)).1 w771466
  have hnB := (w392610 (B'.comap U.ι) (⟨x, hxU⟩ : ↥U)).1 w349350
  have w215061 : w900427 (D'.comap U.ι) (⟨x, hxU⟩ : ↥U) = 0 := by
    refine (w392610 (D'.comap U.ι) (⟨x, hxU⟩ : ↥U)).2 ?_
    rw [heq]
    intro hmem
    rcases v555468 (A'.comap U.ι) (B'.comap U.ι ^ ε) hmem with h1 | h2
    · exact hnA h1
    · exact hnB (w193919 (B'.comap U.ι) ε h2)
  rw [w602465 U.ι D' (⟨x, hxU⟩ : ↥U)] at w215061
  exact (w392610 D' x).1 w215061 hx

private theorem w996822 {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (D' A' B' : Y.IdealSheafData) (hA : A' ∈ L) (hB : B' ∈ L)
    (h : ∀ x : ↥Y, ∃ (U : Y.Opens) (ε : ℕ), x ∈ U ∧
      D'.comap U.ι = A'.comap U.ι * B'.comap U.ι ^ ε) :
    w872467 L D' := by
  rw [w900416]
  intro x
  obtain ⟨U, ε, hxU, heq⟩ := h x
  refine ⟨U, hxU, ?_⟩
  have hA2 : A'.comap U.ι ∈
      Submonoid.closure ((fun w109557 : Y.IdealSheafData => w109557.comap U.ι) '' {w109557 | w109557 ∈ L}) :=
    Submonoid.subset_closure ⟨A', hA, rfl⟩
  have w347809 : B'.comap U.ι ∈
      Submonoid.closure ((fun w109557 : Y.IdealSheafData => w109557.comap U.ι) '' {w109557 | w109557 ∈ L}) :=
    Submonoid.subset_closure ⟨B', hB, rfl⟩
  rw [heq]
  exact mul_mem hA2 (pow_mem w347809 ε)

theorem w872467.w163358 (f : A ⟶ B) {E : List B.IdealSheafData} {M : B.IdealSheafData}
    (h : w872467 E M) :
    w872467 (List.map (fun D : B.IdealSheafData => D.comap f) E) (M.comap f) := by
  rw [w900416] at h ⊢
  intro x
  obtain ⟨U, hxU, hmem⟩ := h (f.base x)
  refine ⟨f ⁻¹ᵁ U, hxU, ?_⟩
  have hcomp : f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f :=
    Scheme.Hom.resLE_comp_ι f le_rfl
  have key : ∀ J : B.IdealSheafData,
      (J.comap f).comap (f ⁻¹ᵁ U).ι = (J.comap U.ι).comap (f.resLE U (f ⁻¹ᵁ U) le_rfl) := by
    intro J
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hcomp]
  have main : ∀ y ∈ Submonoid.closure ((fun D : B.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}),
      y.comap (f.resLE U (f ⁻¹ᵁ U) le_rfl) ∈
        Submonoid.closure ((fun D : A.IdealSheafData => D.comap (f ⁻¹ᵁ U).ι) ''
          {D | D ∈ List.map (fun D : B.IdealSheafData => D.comap f) E}) := by
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem D hD =>
        obtain ⟨D₀, w341762, rfl⟩ := hD
        rw [← key D₀]
        exact Submonoid.subset_closure ⟨D₀.comap f, List.mem_map.2 ⟨D₀, w341762, rfl⟩, rfl⟩
    | one =>
        rw [w151530]
        exact one_mem _
    | mul a b _ _ iha ihb =>
        rw [Scheme.IdealSheafData.w918994]
        exact mul_mem iha ihb
  rw [key M]
  exact main _ hmem

theorem w879862.v197415 (e : A ≅ B) {E : List B.IdealSheafData}
    {I M N : B.IdealSheafData} (h : w879862 E I M N) :
    w879862 (List.map (fun D : B.IdealSheafData => D.comap e.hom) E) (I.comap e.hom)
      (M.comap e.hom) (N.comap e.hom) := by
  have hAB : ∀ x : ↥A, (e.inv).base ((e.hom).base x) = x := by
    intro x
    simp
  have hBA : ∀ y : ↥B, (e.hom).base ((e.inv).base y) = y := by
    intro y
    simp
  have hcont : Continuous (⇑e.hom.base) := (Scheme.homeoOfIso e).continuous
  have hcont' : Continuous (⇑e.inv.base) := (Scheme.homeoOfIso e).symm.continuous
  refine ⟨?_, ?_, h.monomial.w163358 e.hom, ?_⟩
  · rw [h.eq_mul, Scheme.IdealSheafData.w918994]
  · intro x hx
    rw [w628731] at hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 (h.w555017 hx)
    refine Set.mem_iUnion₂.2 ⟨D.comap e.hom, List.mem_map.2 ⟨D, hD, rfl⟩, ?_⟩
    rw [w628731]
    exact hxD
  · rintro D hD C w714616 hCD w357194 w226095
    obtain ⟨D₀, w341762, rfl⟩ := List.mem_map.1 hD
    rw [w628731] at hCD
    rw [w628731] at w226095
    refine h.w716046 D₀ w341762 (⇑e.hom.base '' C) (w714616.image _ hcont.continuousOn)
      (Set.image_subset_iff.2 hCD) ?_ (Set.image_subset_iff.2 w226095)
    intro C' w378704 w322666 w422697
    have hsub : ⇑e.inv.base '' C' ⊆ (↑((D₀.comap e.hom)).support : Set ↥A) := by
      rw [w628731]
      rintro x ⟨y, hy, rfl⟩
      simp only [Set.mem_preimage, hBA]
      exact w322666 hy
    have w535141 : C ⊆ ⇑e.inv.base '' C' := by
      intro x hx
      exact ⟨(e.hom).base x, w422697 ⟨x, hx, rfl⟩, hAB x⟩
    have hfin := w357194 (⇑e.inv.base '' C') (w378704.image _ hcont'.continuousOn) hsub w535141
    intro y hy
    exact ⟨(e.inv).base y, hfin ⟨y, hy, rfl⟩, hBA y⟩

end Transport

section w954621

def w933046.w927469 (T : w933046.{u}) (N : T.scheme.IdealSheafData) (μ : ℕ) :
    w933046.{u} :=
  { base := T.base
    instField := T.instField
    scheme := T.scheme
    w011900 := T.w011900
    ideal := N
    mult := μ
    boundary := T.boundary }

@[simp]
theorem w933046.w070561 (T : w933046.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.w927469 N μ).base = T.base :=
  rfl

@[simp]
theorem w933046.w645225 (T : w933046.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.w927469 N μ).scheme = T.scheme :=
  rfl

@[simp]
theorem w933046.w337834 (T : w933046.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.w927469 N μ).w011900 = T.w011900 :=
  rfl

@[simp]
theorem w933046.w863315 (T : w933046.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.w927469 N μ).ideal = N :=
  rfl

@[simp]
theorem w933046.w259111 (T : w933046.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.w927469 N μ).mult = μ :=
  rfl

@[simp]
theorem w933046.w450187 (T : w933046.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.w927469 N μ).boundary = T.boundary :=
  rfl

theorem w933046.v225906.w927469 {T : w933046.{u}} (hT : T.v225906)
    {M N : T.scheme.IdealSheafData} (hsplit : w879862 T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) :
    (T.w927469 N μ).v225906 :=
  { charZero := hT.charZero
    w921582 := hT.w921582
    w388907 := hsplit.w367160 hT.w388907
    one_le_mult := le_trans hT.one_le_mult hμ
    w004176 := hT.w004176
    smooth := hT.smooth
    w240350 := hT.w240350 }

end w954621

section Helpers

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {N : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}

private theorem w327863 (s : w570236 p N μ E) (i : ℕ) :
    s.w504989 i = w642662 (s.w058096 i) (s.center i) := by
  rw [w570236.w354559, w319826]

private theorem w350731 (s : w570236 p N μ E) (i : ℕ)
    (hi : i < s.length) : w700544 (s.w504989 i) := by
  rw [w327863]
  exact w861720 (s.w836267 i hi)

private theorem w622400 {Y : Scheme.{u}} (Mi w539071 w076845 : Y.IdealSheafData)
    (h : w076845 = Mi * w539071) (m : ℕ) (S : Set ↥Y) (hS : S ⊆ w185976 w539071 m) :
    S ⊆ w185976 w076845 m := by
  intro x hx
  have h1 : (m : ℕ∞) ≤ w900427 w539071 x := (w995370 _ _ _).1 (hS hx)
  have h2 := w926251 Mi w539071 x
  rw [← h] at h2
  exact (w995370 _ _ _).2 (le_trans h1 (le_trans le_add_self h2))

private theorem w030078 (s : w570236 p N μ E) (m : ℕ) (hm : m ≤ μ)
    (i : ℕ) (hi : i < s.length) (w076845 Mi : (s.v482225 i).IdealSheafData)
    (h : w076845 = Mi * s.ideal i) :
    s.w504989 i ^ m *
        (Mi.comap (s.w058096 i) * s.w504989 i ^ (μ - m) * s.ideal (i + 1))
      = w076845.comap (s.w058096 i) := by
  have w759487 : s.w504989 i ^ μ * s.ideal (i + 1) = (s.ideal i).comap (s.w058096 i) := by
    rw [w327863]
    exact s.w723795 i hi
  have hF : s.w504989 i ^ m * s.w504989 i ^ (μ - m) = s.w504989 i ^ μ := by
    rw [← pow_add, Nat.add_sub_cancel' hm]
  calc s.w504989 i ^ m *
          (Mi.comap (s.w058096 i) * s.w504989 i ^ (μ - m) * s.ideal (i + 1))
      = Mi.comap (s.w058096 i) *
          ((s.w504989 i ^ m * s.w504989 i ^ (μ - m)) * s.ideal (i + 1)) := by
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = Mi.comap (s.w058096 i) * ((s.ideal i).comap (s.w058096 i)) := by rw [hF, w759487]
    _ = w076845.comap (s.w058096 i) := by rw [h, Scheme.IdealSheafData.w918994]

private theorem w992577 (s : w570236 p N μ E)
    (I : X.IdealSheafData) (m i : ℕ) :
    w570236.w509121 s I m i
      = ((w519411.w673309 s).tow389887).w152738 I m i := by
  induction i with
  | zero =>
      exact (w389887.w987355 ((w519411.w673309 s).tow389887) I m).symm
  | succ n ih =>
      have h2 := w389887.w865336 ((w519411.w673309 s).tow389887) I m n
      refine Eq.trans ?_ h2.symm
      exact congrArg
        (fun J : (s.v482225 n).IdealSheafData =>
          v224228 (J.comap (s.w058096 n)) (s.w504989 n) m) ih

private theorem w997419 (s : w570236 p N μ E)
    (I : X.IdealSheafData) (m i : ℕ) :
    (w570236.w509121 s I m i).comap (s.w058096 i)
      = (((w519411.w673309 s).tow389887).w152738 I m i).comap
          (((w519411.w673309 s).tow389887).map i) :=
  congrArg (fun J : (s.v482225 i).IdealSheafData => J.comap (s.w058096 i))
    (w992577 s I m i)

private theorem w160608 (s : w570236 p N μ E)
    (I : X.IdealSheafData) (m i : ℕ)
    (h : ∃ w488775, s.w504989 i ^ m * w488775
        = (w570236.w509121 s I m i).comap (s.w058096 i)) :
    s.w504989 i ^ m * w570236.w509121 s I m (i + 1)
      = (w570236.w509121 s I m i).comap (s.w058096 i) := by
  obtain ⟨w488775, w259668⟩ := h
  have hd := w389887.w212573 ((w519411.w673309 s).tow389887)
    I m i ⟨w488775, w259668.trans (w997419 s I m i)⟩
  exact (congrArg (fun J : (s.v482225 (i + 1)).IdealSheafData => s.w504989 i ^ m * J)
      (w992577 s I m (i + 1))).trans
    (hd.trans (w997419 s I m i).symm)

private theorem w273673 (s : w570236 p N μ E) (i : ℕ) (hi : i ≤ s.length) :
    ((w519411.w673309 s).tow389887).w512112 E i = s.boundary i :=
  (w519411.w660809 (w519411.w673309 s) i hi).trans
    (w519411.w360368 s i)

private theorem w858966 (s : w570236 p N μ E)
    (w472461 : ∀ i ≤ s.length, ∀ x : ↥(s.v482225 i), w900427 (s.ideal i) x ≤ (μ : ℕ∞))
    (i : ℕ) (hi : i < s.length) (x : ↥(s.v482225 i)) (hx : x ∈ (s.center i).support) :
    w900427 (s.ideal i) x = (μ : ℕ∞) :=
  le_antisymm (w472461 i (le_of_lt hi) x) ((w995370 _ _ _).1 (s.w425098 i hi hx))

end Helpers

section w689066

theorem w573187 (hG : w649854.{u}) {T : w933046.{u}} (hT : T.v225906)
    {M N : T.scheme.IdealSheafData} (hsplit : w879862 T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : w570236 T.w011900 N μ T.boundary)
    (w472461 : ∀ i ≤ s.length, ∀ x : ↥(s.v482225 i), w900427 (s.ideal i) x ≤ (μ : ℕ∞))
    (i : ℕ) (hi : i ≤ s.length) :
    w879862 (s.boundary i) (w570236.w509121 s T.ideal T.mult i)
        (w570236.w428175 s M T.mult i) (s.ideal i) ∧
      (i < s.length →
        (∀ x ∈ (s.center i).support, w900427 (s.ideal i) x = (μ : ℕ∞)) ∧
        (↑(s.center i).support : Set ↥(s.v482225 i)) ⊆
          w185976 (w570236.w509121 s T.ideal T.mult i) T.mult ∧
        ∃ w488775 : (s.v482225 (i + 1)).IdealSheafData,
          s.w504989 i ^ T.mult * w488775 =
            (w570236.w509121 s T.ideal T.mult i).comap (s.w058096 i)) := by
  have w438451 : w949953.{u} := w653086
  have w665134 : (T.w927469 N μ).v225906 := hT.w927469 hsplit hμ
  have w147362 : ∀ j, j ≤ s.length →
      w879862 (s.boundary j) (w570236.w509121 s T.ideal T.mult j)
        (w570236.w428175 s M T.mult j) (s.ideal j) := by
    intro j
    induction j with
    | zero =>
        intro _
        rw [s.boundary_zero, s.w263128]
        exact hsplit.v197415 s.isoZero
    | succ n ih =>
        intro hn
        have hn' : n < s.length := hn
        have w217862 := ih (le_of_lt hn')
        have w157548 : s.w504989 n ^ T.mult *
            ((w570236.w428175 s M T.mult n).comap (s.w058096 n)
              * s.w504989 n ^ (μ - T.mult) * s.ideal (n + 1))
            = (w570236.w509121 s T.ideal T.mult n).comap (s.w058096 n) :=
          w030078 s T.mult hμ n hn' _ _ w217862.eq_mul
        have w895881 := w160608 s T.ideal T.mult n ⟨_, w157548⟩
        have heq : w570236.w509121 s T.ideal T.mult (n + 1)
            = w570236.w428175 s M T.mult (n + 1) * s.ideal (n + 1) := by
          refine w919331 (w350731 s n hn')
            T.mult ?_
          rw [w895881, ← w157548]
          simp only [w570236.w877838, mul_comm, mul_left_comm]
        have w536135 := w933046.v225906.v538031 w438451 w665134 s n (le_of_lt hn')
        have w387345 : AlgebraicGeometry.Smooth ((s.center n).subschemeι ≫ s.w468724 n) := by
          rw [w570236.w636240]
          exact s.w402044 n hn'
        have w937731 : w537593 (s.w468724 n) (s.center n) (s.boundary n) := by
          rw [w570236.w636240]
          exact s.w164846 n hn'
        have hbl : w718279 (s.w058096 n) (s.center n) := s.w836267 n hn'
        have w162088 : s.boundary (n + 1) =
            List.map (w138317 (s.w058096 n) (s.center n)) (s.boundary n) ++
              [w642662 (s.w058096 n) (s.center n)] := s.w014886 n hn'
        have w804370 : w642662 (s.w058096 n) (s.center n) ∈ s.boundary (n + 1) := by
          rw [w162088]
          simp
        have w431516 : s.w504989 n ∈ s.boundary (n + 1) := by
          rw [w327863]
          exact w804370
        have w922054 : ∀ D₀ ∈ s.boundary n,
            w138317 (s.w058096 n) (s.center n) D₀ ∈ s.boundary (n + 1) := by
          intro D₀ w341762
          rw [w162088]
          exact List.mem_append_left _ (List.mem_map.2 ⟨D₀, w341762, rfl⟩)
        have hfac : ∀ D₀ ∈ s.boundary n, ∀ x' : ↥(s.v482225 (n + 1)),
            ∃ (U : (s.v482225 (n + 1)).Opens) (ε : ℕ), x' ∈ U ∧
              (D₀.comap (s.w058096 n)).comap U.ι =
                (w138317 (s.w058096 n) (s.center n) D₀).comap U.ι *
                  (w642662 (s.w058096 n) (s.center n)).comap U.ι ^ ε := by
          intro D₀ w341762 x'
          obtain ⟨U, ε, hxU, _, _, w214820⟩ :=
            hG.w657666.w563350 _ w536135 (s.center n) w387345 w937731 _
              (s.w058096 n) hbl D₀ w341762 x'
          exact ⟨U, ε, hxU, w214820⟩
        have w001313 : ∀ D₀ ∈ s.boundary n,
            w872467 (s.boundary (n + 1)) (D₀.comap (s.w058096 n)) := by
          intro D₀ w341762
          exact w996822 _ _ _ _ (w922054 D₀ w341762) w804370 (hfac D₀ w341762)
        have w399790 : w872467 (s.boundary (n + 1))
            ((w570236.w428175 s M T.mult n).comap (s.w058096 n)) := by
          refine w361315 ?_ (w217862.monomial.w163358 (s.w058096 n))
          intro D hD
          obtain ⟨D₀, w341762, rfl⟩ := List.mem_map.1 hD
          exact w001313 D₀ w341762
        refine ⟨heq, ?_, ?_, ?_⟩
        · intro x hx
          rw [w570236.w877838] at hx
          rcases v555468 _ _ hx with hx1 | hx2
          · rw [w628731] at hx1
            obtain ⟨D₀, w341762, hxD⟩ := Set.mem_iUnion₂.1 (w217862.w555017 hx1)
            have hx' : x ∈ (↑((D₀.comap (s.w058096 n))).support : Set ↥(s.v482225 (n + 1))) := by
              rw [w628731]
              exact hxD
            rcases w973720 _ _ _ (hfac D₀ w341762) hx' with h1 | h2
            · exact Set.mem_iUnion₂.2 ⟨_, w922054 D₀ w341762, h1⟩
            · exact Set.mem_iUnion₂.2 ⟨_, w804370, h2⟩
          · exact Set.mem_iUnion₂.2 ⟨_, w431516, w193919 _ _ hx2⟩
        · rw [w570236.w877838]
          exact w155942 _ w399790 (w750566 _ (w863163 w431516) _)
        · intro D hD C w714616 hCD w357194 w535141
          rw [w162088] at hD
          rcases List.mem_append.1 hD with hD' | hD'
          · obtain ⟨D₀, w341762, rfl⟩ := List.mem_map.1 hD'
            obtain ⟨η', C0, w794002, _, w323641, _, w263981⟩ :=
              hG.w192978 _ w536135 (s.center n) w387345 w937731 _ (s.w058096 n) hbl
                D₀ w341762 C (w833010 w714616 hCD w357194)
            obtain ⟨hc1, w009678, hc3⟩ := w074973 w323641
            have w564544 : η' ∈ C := by
              rw [w794002]
              exact subset_closure (Set.mem_singleton η')
            have h2 : η' ∈
                (↑((s.ideal n).comap (s.w058096 n)).support : Set ↥(s.v482225 (n + 1))) := by
              rw [← s.w723795 n hn']
              exact w239068 _ _ (w535141 w564544)
            rw [w628731] at h2
            have w431527 : C0 ⊆ (↑(s.ideal n).support : Set ↥(s.v482225 n)) := by
              rw [w263981]
              exact closure_minimal (Set.singleton_subset_iff.2 h2) (s.ideal n).support.2
            exact w217862.w716046 D₀ w341762 C0 hc1 w009678 hc3 w431527
          · rw [List.mem_singleton] at hD'
            subst hD'
            exact hG.w331507 _ w536135 (s.center n) w387345 w937731 _
              (s.w058096 n) hbl (s.ideal n) μ (w858966 s w472461 n hn')
              (s.ideal (n + 1)) (s.w723795 n hn') C (w833010 w714616 hCD w357194) w535141
  refine ⟨w147362 i hi, ?_⟩
  intro hilt
  refine ⟨fun x hx => w858966 s w472461 i hilt x hx, ?_, ?_⟩
  · refine w622400 _ _ _ (w147362 i hi).eq_mul T.mult _ ?_
    intro x hx
    exact w178857 (s.ideal i) hμ (s.w425098 i hilt hx)
  · exact ⟨_, w030078 s T.mult hμ i hilt _ _ (w147362 i hi).eq_mul⟩

theorem w498706 (hG : w649854.{u}) {T : w933046.{u}}
    (hT : T.v225906) {M N : T.scheme.IdealSheafData}
    (hsplit : w879862 T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : w570236 T.w011900 N μ T.boundary)
    (w472461 : ∀ i ≤ s.length, ∀ x : ↥(s.v482225 i), w900427 (s.ideal i) x ≤ (μ : ℕ∞)) :
    (w519411.w673309 s).tow389887.w817765 T.w011900 T.ideal T.mult
      T.boundary := by
  have w547274 := (w519411.w673309 s).w832926
  refine ⟨?_, ?_, w547274.w402044, w547274.w164846⟩
  · intro i hi
    have hi' : i < s.length := hi
    obtain ⟨w488775, w259668⟩ := ((w573187 hG hT hsplit hμ s w472461 i (le_of_lt hi')).2 hi').2.2
    exact ⟨w488775, w259668.trans (w997419 s T.ideal T.mult i)⟩
  · intro i hi
    have hi' : i < s.length := hi
    have hsub := ((w573187 hG hT hsplit hμ s w472461 i (le_of_lt hi')).2 hi').2.1
    intro x hx
    have h1 : (T.mult : ℕ∞) ≤ w900427 (w570236.w509121 s T.ideal T.mult i) x :=
      (w995370 _ _ _).1 (hsub hx)
    have he : w900427 (w570236.w509121 s T.ideal T.mult i) x
        = w900427 (((w519411.w673309 s).tow389887).w152738 T.ideal T.mult i) x :=
      congrArg (fun J : (s.v482225 i).IdealSheafData => w900427 J x)
        (w992577 s T.ideal T.mult i)
    exact (w995370 _ _ _).2 (he ▸ h1)

theorem w131676 (hG : w649854.{u}) {T : w933046.{u}} (hT : T.v225906)
    {M N : T.scheme.IdealSheafData} (hsplit : w879862 T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : w570236 T.w011900 N μ T.boundary)
    (w472461 : ∀ i ≤ s.length, ∀ x : ↥(s.v482225 i), w900427 (s.ideal i) x ≤ (μ : ℕ∞))
    (w632393 : ∀ i < s.length,
      w082766 (s.v482225 i) (s.w468724 i) (s.ideal i) μ (s.w157866 i) (s.center i))
    (i : ℕ) (hi : i < s.length) :
    w515323 (s.v482225 i) (s.w468724 i) (w570236.w509121 s T.ideal T.mult i) T.mult
      (s.w157866 i) (s.center i) := by
  have w217862 := (w573187 hG hT hsplit hμ s w472461 i (le_of_lt hi)).1
  have w463259 : (↑(w570236.w428175 s M T.mult i).support : Set ↥(s.v482225 i)) ⊆
      s.w157866 i := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 (w217862.w555017 hx)
    exact (w570236.w776708 s i x).2 ⟨D, hD, hxD⟩
  exact w515323.w276122 (w570236.w428175 s M T.mult i) (s.ideal i) μ w217862.eq_mul
    w463259 hμ (s.w425098 i hi) (w632393 i hi)

theorem w389138 (hG : w649854.{u})
    {T : w933046.{u}} (hT : T.v225906) {M N : T.scheme.IdealSheafData}
    (hsplit : w879862 T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : w570236 T.w011900 N μ T.boundary)
    (w472461 : ∀ i ≤ s.length, ∀ x : ↥(s.v482225 i), w900427 (s.ideal i) x ≤ (μ : ℕ∞))
    (hTop : (T.subst (s.v482225 s.length) (s.w468724 s.length)
      (w570236.w509121 s T.ideal T.mult s.length) (s.boundary s.length)).v225906) :
    w610157 (s.boundary s.length)
        (w570236.w509121 s T.ideal T.mult s.length) = s.ideal s.length ∧
      w626947 (s.boundary s.length)
        (w570236.w509121 s T.ideal T.mult s.length) =
          w570236.w428175 s M T.mult s.length := by
  have w749051 := (w573187 hG hT hsplit hμ s w472461 s.length le_rfl).1
  exact ⟨hG.w847870 _ hTop _ _ w749051, hG.w812301 _ hTop _ _ w749051⟩

theorem w395199 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {N : X.IdealSheafData} {μ : ℕ}
    {E : List X.IdealSheafData} (s : w570236 p N μ E)
    (w472461 : ∀ i ≤ s.length, ∀ x : ↥(s.v482225 i), w900427 (s.ideal i) x ≤ (μ : ℕ∞))
    (hempty : w185976 (s.ideal s.length) μ = ∅) (hμ : 1 ≤ μ) :
    w347878 (s.ideal s.length) < μ :=
  w267337 (s.ideal s.length) (w472461 s.length le_rfl) hμ hempty

end w689066

section w433168

private theorem w099693 {a : ℕ∞} {m s : ℕ}
    (h : (m : ℕ∞) ≤ a + (s : ℕ∞)) : ((m - s : ℕ) : ℕ∞) ≤ a := by
  rcases eq_or_ne a ⊤ with rfl | w713276
  · exact le_top
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp w713276
    have h' : m ≤ n + s := by exact_mod_cast h
    have h'' : m - s ≤ n := by omega
    exact_mod_cast h''

theorem w100982 (w385820 : w649854.{u}) (T : w933046.{u})
    (hT : T.v225906) (Z : T.scheme.IdealSheafData)
    (w216696 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.w011900))
    (w937731 : w537593 T.w011900 Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : w718279 π Z)
    (w488775 Mon w691908 : T.scheme.IdealSheafData) (m w508339 : ℕ)
    (hsplit : w879862 T.boundary w488775 Mon w691908)
    (w892869 : (↑Z.support : Set ↥T.scheme) ⊆ w185976 w488775 m)
    (w280183 : ∀ x ∈ Z.support, w900427 w691908 x = (w508339 : ℕ∞))
    (B' : X'.IdealSheafData) (w698951 : w642662 π Z ^ m * B' = w488775.comap π)
    (A' : X'.IdealSheafData) (w015765 : w642662 π Z ^ w508339 * A' = w691908.comap π) :
    ∃ C : X'.IdealSheafData,
      w642662 π Z ^ m * C = Mon.comap π * w642662 π Z ^ w508339 := by
  rcases Nat.lt_or_ge w508339 m with hms | hms
  · have := hT.charZero
    have := hT.smooth
    have : AlgebraicGeometry.IsNoetherian T.scheme := hT.v980632
    have : AlgebraicGeometry.IsNoetherian X' := w090975 hbl
    have hsub : (↑Z.support : Set ↥T.scheme) ⊆ w185976 Mon (m - w508339) := by
      intro x hx
      refine (w995370 Mon (m - w508339) x).2 ?_
      have h1 : (m : ℕ∞) ≤ w900427 w488775 x := (w995370 w488775 m x).1 (w892869 hx)
      rw [hsplit.w009182 T.w011900 x, w280183 x hx] at h1
      exact w099693 h1
    have hle : Mon ≤ Z ^ (m - w508339) :=
      w545916 T.w011900 Z Mon T.boundary w937731 (m - w508339) hsub
    obtain ⟨C, hC, -⟩ := w374717 π Z Mon (m - w508339) hbl hle
    refine ⟨C, ?_⟩
    have w841483 : m - w508339 + w508339 = m := Nat.sub_add_cancel hms.le
    calc w642662 π Z ^ m * C
        = w642662 π Z ^ (m - w508339) * w642662 π Z ^ w508339 * C := by
          rw [← pow_add, w841483]
      _ = w642662 π Z ^ (m - w508339) * C * w642662 π Z ^ w508339 := by
          simp only [mul_comm, mul_left_comm]
      _ = Mon.comap π * w642662 π Z ^ w508339 := by rw [hC]
  · refine ⟨Mon.comap π * w642662 π Z ^ (w508339 - m), ?_⟩
    have w462571 : w642662 π Z ^ m * w642662 π Z ^ (w508339 - m)
        = w642662 π Z ^ w508339 := by
      rw [← pow_add, Nat.add_sub_cancel' hms]
    calc w642662 π Z ^ m * (Mon.comap π * w642662 π Z ^ (w508339 - m))
        = Mon.comap π * (w642662 π Z ^ m * w642662 π Z ^ (w508339 - m)) := by
          simp only [mul_assoc, mul_comm]
      _ = Mon.comap π * w642662 π Z ^ w508339 := by rw [w462571]

private theorem w515341 {Y : Scheme.{u}} (S : TopologicalSpace.Closeds ↥Y)
    (x : ↥Y) : x ∈ S.compl ↔ x ∉ S := Iff.rfl

private theorem w650292 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.Opens) (h : ∀ x : ↥Y, x ∈ U → x ∉ (↑I.support : Set ↥Y)) : I.comap U.ι = 1 := by
  rw [Scheme.IdealSheafData.one_eq_top]
  exact w764008 U.ι I (fun y => h y.1 y.2)

private theorem w772405 {Y : Scheme.{u}} (U : Y.Opens) (I : Y.IdealSheafData)
    (x : ↥Y) (hx : x ∈ U) : w900427 (I.comap U.ι) ⟨x, hx⟩ = w900427 I x := by
  have h := w602465 U.ι I ⟨x, hx⟩
  simpa using h

private theorem w378071 {A B : Scheme.{u}} (f : A ⟶ B) :
    ∀ L : List B.IdealSheafData,
      (L.prod).comap f = (L.map (fun D : B.IdealSheafData => D.comap f)).prod := by
  intro L
  induction L with
  | nil =>
      rw [List.prod_nil, List.map_nil, List.prod_nil]
      exact w151530 f
  | cons D L ih =>
      rw [List.prod_cons, Scheme.IdealSheafData.w918994, ih, List.map_cons, List.prod_cons]

private theorem w707220 {A B : Scheme.{u}} (f : A ⟶ B)
    (E : List B.IdealSheafData) {y : A.IdealSheafData}
    (hy : y ∈ Submonoid.closure ((fun D : B.IdealSheafData => D.comap f) '' {D | D ∈ E})) :
    ∃ L : List B.IdealSheafData, (∀ D ∈ L, D ∈ E) ∧
      y = (L.map (fun D : B.IdealSheafData => D.comap f)).prod := by
  induction hy using Submonoid.closure_induction with
  | mem a ha =>
      obtain ⟨D, hD, rfl⟩ := ha
      refine ⟨[D], ?_, ?_⟩
      · intro D' hD'
        rw [List.mem_singleton.1 hD']
        exact hD
      · simp
  | one => exact ⟨[], by simp, by simp⟩
  | mul a b _ _ iha ihb =>
      obtain ⟨L1, h1, e1⟩ := iha
      obtain ⟨L2, h2, e2⟩ := ihb
      refine ⟨L1 ++ L2, ?_, ?_⟩
      · intro D hD
        rcases List.mem_append.1 hD with h | h
        · exact h1 D h
        · exact h2 D h
      · rw [e1, e2, List.map_append, List.prod_append]

private theorem w654793 {α : Type u} [TopologicalSpace α] {S O : Set α}
    (hS : IsIrreducible S) (hO : IsOpen O) (w713276 : (S ∩ O).Nonempty) :
    IsIrreducible (S ∩ O) := by
  refine ⟨w713276, ?_⟩
  intro u v hu w573381 w905690 w401429
  obtain ⟨a, ha, hau⟩ := w905690
  obtain ⟨b, hb, hbv⟩ := w401429
  obtain ⟨c, w234599, hc⟩ :=
    hS.2 (u ∩ O) (v ∩ O) (hu.inter hO) (w573381.inter hO) ⟨a, ha.1, hau, ha.2⟩ ⟨b, hb.1, hbv, hb.2⟩
  exact ⟨c, ⟨w234599, hc.1.2⟩, hc.1.1, hc.2.1⟩

private theorem w845426 (X : Scheme.{u}) {S : Set ↥X}
    (hS : IsIrreducible S) : ∃ η : ↥X, closure ({η} : Set ↥X) = closure S := by
  obtain ⟨η, hη⟩ := QuasiSober.sober hS.closure isClosed_closure
  exact ⟨η, hη⟩

private theorem w703272 {α : Type u} [TopologicalSpace α] {S : Set α}
    {η : α} (hη : closure ({η} : Set α) = closure S) {O : Set α} (hO : IsOpen O)
    (w713276 : (S ∩ O).Nonempty) : η ∈ O := by
  by_contra hx
  have h1 : closure ({η} : Set α) ⊆ Oᶜ :=
    closure_minimal (Set.singleton_subset_iff.2 hx) hO.isClosed_compl
  rw [hη] at h1
  obtain ⟨a, haS, w278159⟩ := w713276
  exact (h1 (subset_closure haS)) w278159

private theorem w446893 {α : Type u} [TopologicalSpace α]
    {S : Set α} {η : α} (hη : closure ({η} : Set α) = closure S) {F : Set α} (hF : IsClosed F)
    (hmem : η ∈ F) : S ⊆ F := by
  have h1 : closure ({η} : Set α) ⊆ F := closure_minimal (Set.singleton_subset_iff.2 hmem) hF
  rw [hη] at h1
  exact fun a ha => h1 (subset_closure ha)

private theorem w975313 (k : Type u) [Field k] :
    AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of k)) := by
  rw [AlgebraicGeometry.isNoetherian_Spec]
  infer_instance

private theorem w259412 (T : w933046.{u}) (hT : T.v225906)
    (Z : T.scheme.IdealSheafData)
    (w387345 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.w011900)) :
    AlgebraicGeometry.IsNoetherian Z.subscheme := by
  have := w387345
  have := hT.w004176
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of T.base)) :=
    w975313 T.base
  have : AlgebraicGeometry.LocallyOfFiniteType (Z.subschemeι ≫ T.w011900) := inferInstance
  have : AlgebraicGeometry.QuasiCompact (Z.subschemeι ≫ T.w011900) := inferInstance
  exact w811734 (Z.subschemeι ≫ T.w011900)

private theorem w905605 (T : w933046.{u}) (hT : T.v225906)
    (Z : T.scheme.IdealSheafData)
    (w387345 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.w011900))
    (y : ↥T.scheme) (hy : y ∈ (↑Z.support : Set ↥T.scheme)) :
    ∃ V : T.scheme.Opens, y ∈ V ∧
      IsIrreducible ((↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme)) := by
  have := hT.charZero
  have := hT.smooth
  have : AlgebraicGeometry.IsNoetherian Z.subscheme := w259412 T hT Z w387345
  have : TopologicalSpace.NoetherianSpace ↥Z.subscheme := inferInstance
  have w246726 : Topology.IsClosedEmbedding (⇑(Z.subschemeι).base) :=
    AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding Z.subschemeι
  have hrange : Set.range (⇑(Z.subschemeι).base) = (↑Z.support : Set ↥T.scheme) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
  obtain ⟨y', hy'⟩ : ∃ y' : ↥Z.subscheme, (Z.subschemeι).base y' = y := by
    have h1 : y ∈ Set.range (⇑(Z.subschemeι).base) := by rw [hrange]; exact hy
    exact h1
  have hfin : (irreducibleComponents ↥Z.subscheme).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hC₁ : irreducibleComponent y' ∈ irreducibleComponents ↥Z.subscheme :=
    irreducibleComponent_mem_irreducibleComponents y'
  have w467894 : y' ∈ irreducibleComponent y' := mem_irreducibleComponent
  have w877709 : IsClosed
      (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
        C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C) := by
    refine Set.Finite.isClosed_biUnion (hfin.subset (fun C hC => hC.1)) ?_
    intro C hC
    exact w246726.isClosedMap _ (isClosed_of_mem_irreducibleComponents C hC.1)
  have hyR : y ∉ (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
      C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C) := by
    intro hmem
    obtain ⟨C, hC, w567796⟩ := Set.mem_iUnion₂.1 hmem
    obtain ⟨c, w772902, w215363⟩ := w567796
    have w924030 : c = y' := w246726.injective (by rw [w215363, hy'])
    have hdisj := w594767 T.base Z.subscheme (Z.subschemeι ≫ T.w011900) w387345
      C hC.1 (irreducibleComponent y') hC₁ hC.2
    exact (Set.disjoint_left.mp hdisj (w924030 ▸ w772902)) w467894
  have w939350 : (↑Z.support : Set ↥T.scheme) ∩
        (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
          C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C)ᶜ
      = ((⇑(Z.subschemeι).base) '' (irreducibleComponent y')) ∩
        (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
          C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C)ᶜ := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro a ⟨haS, w350021⟩
      rw [← hrange] at haS
      obtain ⟨c, rfl⟩ := haS
      refine ⟨⟨c, ?_, rfl⟩, w350021⟩
      by_contra hcc
      have w713276 : irreducibleComponent c ≠ irreducibleComponent y' := by
        intro w214820
        exact hcc (w214820 ▸ mem_irreducibleComponent)
      exact w350021 (Set.mem_iUnion₂.2 ⟨irreducibleComponent c,
        ⟨irreducibleComponent_mem_irreducibleComponents c, w713276⟩,
        ⟨c, mem_irreducibleComponent, rfl⟩⟩)
    · rintro a ⟨w677414, w350021⟩
      refine ⟨?_, w350021⟩
      rw [← hrange]
      exact Set.image_subset_range _ _ w677414
  have w471838 : IsIrreducible ((↑Z.support : Set ↥T.scheme) ∩
      (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
        C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C)ᶜ) := by
    rw [w939350]
    exact w654793
      (isIrreducible_irreducibleComponent.image _ w246726.continuous.continuousOn)
      w877709.isOpen_compl ⟨y, ⟨y', w467894, hy'⟩, hyR⟩
  exact ⟨⟨_, w877709.isOpen_compl⟩, hyR, w471838⟩

private theorem w141911 (hG : w649854.{u}) (T : w933046.{u})
    (hT : T.v225906) (Z : T.scheme.IdealSheafData)
    (w387345 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.w011900))
    (w937731 : w537593 T.w011900 Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : w718279 π Z)
    (Mon : T.scheme.IdealSheafData) (w817078 : w872467 T.boundary Mon) :
    w872467 (List.map (w138317 π Z) T.boundary ++ [w642662 π Z])
      (Mon.comap π) := by
  have w804370 : w642662 π Z ∈
      List.map (w138317 π Z) T.boundary ++ [w642662 π Z] := by simp
  have w922054 : ∀ D₀ ∈ T.boundary, w138317 π Z D₀ ∈
      List.map (w138317 π Z) T.boundary ++ [w642662 π Z] := by
    intro D₀ w341762
    exact List.mem_append_left _ (List.mem_map.2 ⟨D₀, w341762, rfl⟩)
  have hfac : ∀ D₀ ∈ T.boundary, ∀ x' : ↥X',
      ∃ (U : X'.Opens) (ε : ℕ), x' ∈ U ∧
        (D₀.comap π).comap U.ι =
          (w138317 π Z D₀).comap U.ι * (w642662 π Z).comap U.ι ^ ε := by
    intro D₀ w341762 x'
    obtain ⟨U, ε, hxU, _, _, w214820⟩ :=
      hG.w657666.w563350 T hT Z w387345 w937731 X' π hbl D₀ w341762 x'
    exact ⟨U, ε, hxU, w214820⟩
  have w001313 : ∀ D₀ ∈ T.boundary,
      w872467 (List.map (w138317 π Z) T.boundary ++ [w642662 π Z])
        (D₀.comap π) := fun D₀ w341762 =>
    w996822 _ _ _ _ (w922054 D₀ w341762) w804370 (hfac D₀ w341762)
  refine w361315 ?_ (w817078.w163358 π)
  intro D hD
  obtain ⟨D₀, w341762, rfl⟩ := List.mem_map.1 hD
  exact w001313 D₀ w341762

private theorem w367503 (hG : w649854.{u}) (T : w933046.{u})
    (hT : T.v225906) (Z : T.scheme.IdealSheafData)
    (w387345 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.w011900))
    (w937731 : w537593 T.w011900 Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : w718279 π Z)
    (x' : ↥X') (z : ↥T.scheme)
    (w922698 : ∀ D ∈ T.boundary,
      (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
      z ∈ D.support)
    (w333658 : ∀ D ∈ T.boundary,
      ¬ (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
      z ∉ D.support) :
    ∀ L : List T.scheme.IdealSheafData, (∀ D ∈ L, D ∈ T.boundary) →
      ∃ (U : X'.Opens) (m : U.toScheme.IdealSheafData) (s : ℕ), x' ∈ U ∧
        m ∈ Submonoid.closure ((fun D : X'.IdealSheafData => D.comap U.ι) ''
          {D | D ∈ List.map (w138317 π Z) T.boundary}) ∧
        ((L.prod).comap π).comap U.ι = m * ((w642662 π Z).comap U.ι) ^ s ∧
        w900427 (L.prod) z = (s : ℕ∞) := by
  have := hT.charZero
  have := hT.smooth
  intro L
  induction L with
  | nil =>
      intro _
      refine ⟨⊤, 1, 0, trivial, one_mem _, ?_, ?_⟩
      · rw [List.prod_nil, w151530, w151530, pow_zero, mul_one]
      · rw [List.prod_nil, Scheme.IdealSheafData.one_eq_top, w915864]
        simp
  | cons D L ih =>
      intro w264725
      have hD : D ∈ T.boundary := w264725 D List.mem_cons_self
      obtain ⟨U₁, m₁, s₁, hx1, hm1, heq1, w065186⟩ :=
        ih (fun D' hD' => w264725 D' (List.mem_cons_of_mem _ hD'))
      obtain ⟨U₂, ε, hx2, w701913, w388397, heq2⟩ :=
        hG.w657666.w563350 T hT Z w387345 w937731 X' π hbl D hD x'
      have w404953 : (D.comap π).comap (U₁ ⊓ U₂).ι
          = (w138317 π Z D).comap (U₁ ⊓ U₂).ι
            * ((w642662 π Z).comap (U₁ ⊓ U₂).ι) ^ ε := by
        have h : ((D.comap π).comap U₂.ι).comap
              (X'.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂))
            = ((w138317 π Z D).comap U₂.ι
              * ((w642662 π Z).comap U₂.ι) ^ ε).comap
                (X'.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)) := by
          rw [heq2]
        simp only [Scheme.IdealSheafData.w918994, Scheme.IdealSheafData.w074049,
          w243746] at h
        exact h
      have w102878 : ((L.prod).comap π).comap (U₁ ⊓ U₂).ι
          = (m₁.comap (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)))
            * ((w642662 π Z).comap (U₁ ⊓ U₂).ι) ^ s₁ := by
        have h : (((L.prod).comap π).comap U₁.ι).comap
              (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))
            = (m₁ * ((w642662 π Z).comap U₁.ι) ^ s₁).comap
                (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) := by
          rw [heq1]
        simp only [Scheme.IdealSheafData.w918994, Scheme.IdealSheafData.w074049,
          w243746] at h
        exact h
      have w212253 : w900427 D z = (ε : ℕ∞) := by
        rcases w701913 with h0 | h1
        · have w968466 : ¬ (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
              (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme)
                ⊆ (↑D.support : Set ↥T.scheme)) := by
            intro hex
            have w860464 : ε = 1 := w388397.2 hex
            rw [h0] at w860464
            simp at w860464
          have w815141 := w333658 D hD w968466
          rw [h0, (w392610 D z).2 w815141]
          simp
        · have w172296 := w922698 D hD (w388397.1 h1)
          rw [h1, w120771.w744815 T hT D hD z w172296]
          simp
      refine ⟨U₁ ⊓ U₂, (w138317 π Z D).comap (U₁ ⊓ U₂).ι
        * (m₁.comap (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))), ε + s₁, ⟨hx1, hx2⟩, ?_, ?_, ?_⟩
      · refine mul_mem (Submonoid.subset_closure ⟨w138317 π Z D, ?_, rfl⟩) ?_
        · exact List.mem_map.2 ⟨D, hD, rfl⟩
        · exact w173675
            (E := List.map (w138317 π Z) T.boundary) inf_le_left m₁ hm1
      · rw [List.prod_cons, Scheme.IdealSheafData.w918994, Scheme.IdealSheafData.w918994,
          w404953, w102878, pow_add, mul_mul_mul_comm]
      · rw [List.prod_cons, w539693 T.base T.w011900 D L.prod z, w212253, w065186,
          Nat.cast_add]

theorem w501229 (hG : w649854.{u}) (T : w933046.{u})
    (hT : T.v225906) (Z : T.scheme.IdealSheafData)
    (w387345 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.w011900))
    (w937731 : w537593 T.w011900 Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : w718279 π Z)
    (Mon : T.scheme.IdealSheafData) (w817078 : w872467 T.boundary Mon)
    (d : ℕ) (hd : Mon ≤ Z ^ d)
    (C : X'.IdealSheafData) (hC : w642662 π Z ^ d * C = Mon.comap π) :
    w872467 (List.map (w138317 π Z) T.boundary ++ [w642662 π Z]) C := by
  have := hT.charZero
  have := hT.smooth
  have w355375 : w700544 (w642662 π Z) := w861720 hbl
  have w804370 : w642662 π Z ∈
      List.map (w138317 π Z) T.boundary ++ [w642662 π Z] := by simp
  have w899395 := w141911 hG T hT Z w387345 w937731 X' π hbl Mon w817078
  have w333162 : ∀ U : X'.Opens,
      ((fun D : X'.IdealSheafData => D.comap U.ι) ''
          {D | D ∈ List.map (w138317 π Z) T.boundary})
        ⊆ ((fun D : X'.IdealSheafData => D.comap U.ι) ''
          {D | D ∈ List.map (w138317 π Z) T.boundary ++ [w642662 π Z]}) := by
    intro U
    exact Set.image_mono (fun D hD => List.mem_append_left _ hD)
  rw [w900416]
  intro x'
  by_cases w800127 : x' ∈ (w642662 π Z).support
  · have w687878 : (π.base x') ∈ (↑Z.support : Set ↥T.scheme) := by
      have h0 : (↑(w642662 π Z).support : Set ↥X')
          = ⇑π.base ⁻¹' (↑Z.support : Set ↥T.scheme) := by
        rw [w319826, w628731]
      have h1 : x' ∈ (↑(w642662 π Z).support : Set ↥X') := w800127
      rw [h0] at h1
      exact h1
    obtain ⟨V₀, w576740, w675621⟩ :=
      w905605 T hT Z w387345 (π.base x') w687878
    obtain ⟨W, w072924, w012153⟩ :=
      (w900416 T.boundary Mon).1 w817078 (π.base x')
    obtain ⟨L, w547329, w102878⟩ := w707220 W.ι T.boundary w012153
    have w608196 : Mon.comap W.ι = (L.prod).comap W.ι := by
      rw [w378071 W.ι L]
      exact w102878
    have w024194 : π.base x' ∈ ((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
        ∩ (↑W : Set ↥T.scheme) := ⟨⟨w687878, w576740⟩, w072924⟩
    have hirr : IsIrreducible (((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
        ∩ (↑W : Set ↥T.scheme)) := w654793 w675621 W.2 ⟨_, w024194⟩
    obtain ⟨η, hη⟩ := w845426 T.scheme hirr
    have w010039 : η ∈ (↑Z.support : Set ↥T.scheme) := by
      have h1 : closure (((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
          ∩ (↑W : Set ↥T.scheme)) ⊆ (↑Z.support : Set ↥T.scheme) :=
        closure_minimal (fun a ha => ha.1.1) (Z.support).2
      have h2 : η ∈ closure (((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
          ∩ (↑W : Set ↥T.scheme)) := by
        rw [← hη]
        exact subset_closure rfl
      exact h1 h2
    have w017661 : η ∈ W := w703272 hη W.2 ⟨_, w024194, w072924⟩
    have w922698 : ∀ D ∈ T.boundary, (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
        η ∈ D.support := by
      rintro D hD ⟨V, hyV, hsub⟩
      have w442535 : η ∈ V := w703272 hη V.2 ⟨_, w024194, hyV⟩
      exact hsub ⟨w010039, w442535⟩
    have w333658 : ∀ D ∈ T.boundary, ¬ (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
        η ∉ D.support := by
      intro D _ hnot hmem
      refine hnot ⟨V₀ ⊓ W, ⟨w576740, w072924⟩, ?_⟩
      have hsub := w446893 hη (D.support).2 hmem
      intro a ha
      have w350689 : a ∈ (↑Z.support : Set ↥T.scheme) := ha.1
      have w158765 : a ∈ (↑(V₀ ⊓ W) : Set ↥T.scheme) := ha.2
      rw [TopologicalSpace.Opens.coe_inf] at w158765
      exact hsub ⟨⟨w350689, w158765.1⟩, w158765.2⟩
    obtain ⟨U₂, m, s, hx2, w372193, w382373, w496906⟩ :=
      w367503 hG T hT Z w387345 w937731 X' π hbl x' η w922698 w333658 L w547329
    have w253458 : ((d : ℕ) : ℕ∞) ≤ w900427 Mon η := by
      have h1 : η ∈ w185976 Z 1 := (w344998 Z η).2 w010039
      have h2 : η ∈ w185976 (Z ^ d) (d * 1) := w452431 Z d 1 h1
      rw [mul_one] at h2
      have h3 : ((d : ℕ) : ℕ∞) ≤ w900427 (Z ^ d) η := (w995370 _ _ _).1 h2
      exact le_trans h3 (w599721 hd η)
    have w349229 : w900427 Mon η = w900427 (L.prod) η := by
      rw [← w772405 W Mon η w017661, ← w772405 W (L.prod) η w017661, w608196]
    have hds : d ≤ s := by
      rw [w349229, w496906] at w253458
      exact_mod_cast w253458
    refine ⟨U₂ ⊓ π ⁻¹ᵁ W, ⟨hx2, w072924⟩, ?_⟩
    have w036682 : ∀ J : T.scheme.IdealSheafData,
        (J.comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
          = (J.comap W.ι).comap (π.resLE W (U₂ ⊓ π ⁻¹ᵁ W) inf_le_right) := by
      intro J
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        Scheme.Hom.resLE_comp_ι]
    have w137416 : (Mon.comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
        = ((L.prod).comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := by
      rw [w036682 Mon, w036682 (L.prod), w608196]
    have w618006 : ((L.prod).comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
        = (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
          * ((w642662 π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ s := by
      have h : (((L.prod).comap π).comap U₂.ι).comap
            (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂))
          = (m * ((w642662 π Z).comap U₂.ι) ^ s).comap
              (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)) := by
        rw [w382373]
      simp only [Scheme.IdealSheafData.w918994, Scheme.IdealSheafData.w074049,
        w243746] at h
      exact h
    have hm' : (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂))) ∈
        Submonoid.closure ((fun D : X'.IdealSheafData => D.comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ''
          {D | D ∈ List.map (w138317 π Z) T.boundary}) :=
      w173675 (E := List.map (w138317 π Z) T.boundary)
        inf_le_left m w372193
    have w354342 : d + (s - d) = s := Nat.add_sub_cancel' hds
    have w181380 : ((w642662 π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
          * (C.comap (U₂ ⊓ π ⁻¹ᵁ W).ι)
        = ((w642662 π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
          * ((m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
            * ((w642662 π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (s - d)) := by
      calc ((w642662 π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
              * (C.comap (U₂ ⊓ π ⁻¹ᵁ W).ι)
          = (((w642662 π Z) ^ d) * C).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := by
            rw [Scheme.IdealSheafData.w918994]
        _ = (Mon.comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := by rw [hC]
        _ = ((L.prod).comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := w137416
        _ = (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
              * ((w642662 π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ s := w618006
        _ = (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
              * ((w642662 π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (d + (s - d)) := by
            rw [w354342]
        _ = ((w642662 π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ d
              * ((m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
                * ((w642662 π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (s - d)) := by
            rw [pow_add]
            exact mul_left_comm _ _ _
        _ = ((w642662 π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
              * ((m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
                * ((w642662 π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (s - d)) := by
            rw [Scheme.IdealSheafData.w074049]
    have w794002 := (w355375.pow d).w960880 (U₂ ⊓ π ⁻¹ᵁ W) w181380
    rw [w794002]
    have w558622 : (w642662 π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι ∈
        ((fun D : X'.IdealSheafData => D.comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ''
          {D | D ∈ List.map (w138317 π Z) T.boundary ++ [w642662 π Z]}) :=
      ⟨w642662 π Z, w804370, rfl⟩
    refine mul_mem (Submonoid.closure_mono (w333162 (U₂ ⊓ π ⁻¹ᵁ W)) hm') ?_
    exact pow_mem (Submonoid.subset_closure w558622) (s - d)
  · obtain ⟨U₀, hx0, w992234⟩ :=
      (w900416 _ _).1 w899395 x'
    have w665185 : x' ∈ (w642662 π Z).support.compl :=
      (w515341 _ _).2 w800127
    refine ⟨U₀ ⊓ (w642662 π Z).support.compl, ⟨hx0, w665185⟩, ?_⟩
    have w400209 : (w642662 π Z).comap (U₀ ⊓ (w642662 π Z).support.compl).ι = 1 := by
      refine w650292 _ _ ?_
      intro x hx
      exact (w515341 _ _).1 hx.2
    have w768911 : C.comap (U₀ ⊓ (w642662 π Z).support.compl).ι
        = (Mon.comap π).comap (U₀ ⊓ (w642662 π Z).support.compl).ι := by
      calc C.comap (U₀ ⊓ (w642662 π Z).support.compl).ι
          = (1 : (U₀ ⊓ (w642662 π Z).support.compl).toScheme.IdealSheafData) ^ d
              * C.comap (U₀ ⊓ (w642662 π Z).support.compl).ι := by
            rw [one_pow, one_mul]
        _ = ((w642662 π Z).comap (U₀ ⊓ (w642662 π Z).support.compl).ι) ^ d
              * C.comap (U₀ ⊓ (w642662 π Z).support.compl).ι := by rw [w400209]
        _ = (((w642662 π Z) ^ d) * C).comap
              (U₀ ⊓ (w642662 π Z).support.compl).ι := by
            rw [Scheme.IdealSheafData.w918994, Scheme.IdealSheafData.w074049]
        _ = (Mon.comap π).comap (U₀ ⊓ (w642662 π Z).support.compl).ι := by rw [hC]
    rw [w768911]
    have hfin := w173675
      (E := List.map (w138317 π Z) T.boundary ++ [w642662 π Z])
      (inf_le_left : U₀ ⊓ (w642662 π Z).support.compl ≤ U₀) _ w992234
    rwa [w243746] at hfin

theorem w794920 (hG : w649854.{u}) (T : w933046.{u})
    (hT : T.v225906) (Z : T.scheme.IdealSheafData)
    (w387345 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.w011900))
    (w937731 : w537593 T.w011900 Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : w718279 π Z)
    (w488775 Mon w691908 : T.scheme.IdealSheafData) (m w508339 : ℕ)
    (hsplit : w879862 T.boundary w488775 Mon w691908)
    (w892869 : (↑Z.support : Set ↥T.scheme) ⊆ w185976 w488775 m)
    (w280183 : ∀ x ∈ Z.support, w900427 w691908 x = (w508339 : ℕ∞))
    (B' : X'.IdealSheafData) (hB' : w642662 π Z ^ m * B' = w488775.comap π)
    (A' : X'.IdealSheafData) (hA' : w642662 π Z ^ w508339 * A' = w691908.comap π)
    (C : X'.IdealSheafData)
    (hC : w642662 π Z ^ m * C = Mon.comap π * w642662 π Z ^ w508339) :
    w879862
      (List.map (w138317 π Z) T.boundary ++ [w642662 π Z]) B' C A' := by
  have := hT.charZero
  have := hT.smooth
  have w355375 : w700544 (w642662 π Z) := w861720 hbl
  have w804370 : w642662 π Z ∈
      List.map (w138317 π Z) T.boundary ++ [w642662 π Z] := by
    simp
  have w922054 : ∀ D₀ ∈ T.boundary, w138317 π Z D₀ ∈
      List.map (w138317 π Z) T.boundary ++ [w642662 π Z] := by
    intro D₀ w341762
    exact List.mem_append_left _ (List.mem_map.2 ⟨D₀, w341762, rfl⟩)
  have hfac : ∀ D₀ ∈ T.boundary, ∀ x' : ↥X',
      ∃ (U : X'.Opens) (ε : ℕ), x' ∈ U ∧
        (D₀.comap π).comap U.ι =
          (w138317 π Z D₀).comap U.ι * (w642662 π Z).comap U.ι ^ ε := by
    intro D₀ w341762 x'
    obtain ⟨U, ε, hxU, _, _, w214820⟩ :=
      hG.w657666.w563350 T hT Z w387345 w937731 X' π hbl D₀ w341762 x'
    exact ⟨U, ε, hxU, w214820⟩
  have w001313 : ∀ D₀ ∈ T.boundary,
      w872467 (List.map (w138317 π Z) T.boundary ++ [w642662 π Z])
        (D₀.comap π) := by
    intro D₀ w341762
    exact w996822 _ _ _ _ (w922054 D₀ w341762) w804370 (hfac D₀ w341762)
  have w050414 : w872467 (List.map (w138317 π Z) T.boundary ++ [w642662 π Z])
      (Mon.comap π) := by
    refine w361315 ?_ (hsplit.monomial.w163358 π)
    intro D hD
    obtain ⟨D₀, w341762, rfl⟩ := List.mem_map.1 hD
    exact w001313 D₀ w341762
  have key : w642662 π Z ^ m * B' = w642662 π Z ^ m * (C * A') := by
    rw [← mul_assoc (w642662 π Z ^ m) C A', hC, hB', hsplit.eq_mul,
      Scheme.IdealSheafData.w918994,
      mul_assoc (Mon.comap π) (w642662 π Z ^ w508339) A', hA']
  refine ⟨(w355375.pow m).w345241 key, ?_, ?_, ?_⟩
  · intro x hx
    have hx1 : x ∈ (↑(w642662 π Z ^ m * C).support : Set ↥X') :=
      w239068 _ C hx
    rw [hC] at hx1
    rcases v555468 _ _ hx1 with h1 | h2
    · rw [w628731] at h1
      obtain ⟨D₀, w341762, hxD⟩ := Set.mem_iUnion₂.1 (hsplit.w555017 h1)
      have hx' : x ∈ (↑((D₀.comap π)).support : Set ↥X') := by
        rw [w628731]
        exact hxD
      rcases w973720 _ _ _ (hfac D₀ w341762) hx' with h3 | h4
      · exact Set.mem_iUnion₂.2 ⟨_, w922054 D₀ w341762, h3⟩
      · exact Set.mem_iUnion₂.2 ⟨_, w804370, h4⟩
    · exact Set.mem_iUnion₂.2 ⟨_, w804370, w193919 _ _ h2⟩
  · rcases Nat.lt_or_ge w508339 m with hms | hms
    · have hsub : (↑Z.support : Set ↥T.scheme) ⊆ w185976 Mon (m - w508339) := by
        intro x hx
        refine (w995370 Mon (m - w508339) x).2 ?_
        have h1 : (m : ℕ∞) ≤ w900427 w488775 x := (w995370 w488775 m x).1 (w892869 hx)
        rw [hsplit.w009182 T.w011900 x, w280183 x hx] at h1
        exact w099693 h1
      have hle : Mon ≤ Z ^ (m - w508339) :=
        w545916 T.w011900 Z Mon T.boundary w937731 (m - w508339) hsub
      have w221389 : w642662 π Z ^ (m - w508339) * C = Mon.comap π := by
        refine (w355375.pow w508339).w345241 ?_
        rw [← mul_assoc (w642662 π Z ^ w508339) (w642662 π Z ^ (m - w508339)) C,
          ← pow_add, Nat.add_sub_cancel' hms.le, hC,
          mul_comm (Mon.comap π) (w642662 π Z ^ w508339)]
      exact w501229 hG T hT Z w387345 w937731 X' π hbl Mon
        hsplit.monomial (m - w508339) hle C w221389
    · have w234689 : C = Mon.comap π * w642662 π Z ^ (w508339 - m) := by
        refine (w355375.pow m).w345241 ?_
        rw [hC,
          ← mul_assoc (w642662 π Z ^ m) (Mon.comap π)
            (w642662 π Z ^ (w508339 - m)),
          mul_comm (w642662 π Z ^ m) (Mon.comap π),
          mul_assoc (Mon.comap π) (w642662 π Z ^ m)
            (w642662 π Z ^ (w508339 - m)),
          ← pow_add, Nat.add_sub_cancel' hms]
      rw [w234689]
      exact w155942 _ w050414 (w750566 _ (w863163 w804370) _)
  · rintro D hD w779472 w714616 hCD w357194 hCA
    rcases List.mem_append.1 hD with hD' | hD'
    · obtain ⟨D₀, w341762, rfl⟩ := List.mem_map.1 hD'
      obtain ⟨η', C0, w794002, _, w323641, _, w263981⟩ :=
        hG.w192978 T hT Z w387345 w937731 X' π hbl D₀ w341762 w779472
          (w833010 w714616 hCD w357194)
      obtain ⟨hc1, w009678, hc3⟩ := w074973 w323641
      have w564544 : η' ∈ w779472 := by
        rw [w794002]
        exact subset_closure (Set.mem_singleton η')
      have h2 : η' ∈ (↑(w691908.comap π).support : Set ↥X') := by
        rw [← hA']
        exact w239068 _ _ (hCA w564544)
      rw [w628731] at h2
      have w431527 : C0 ⊆ (↑w691908.support : Set ↥T.scheme) := by
        rw [w263981]
        exact closure_minimal (Set.singleton_subset_iff.2 h2) w691908.support.2
      exact hsplit.w716046 D₀ w341762 C0 hc1 w009678 hc3 w431527
    · rw [List.mem_singleton] at hD'
      subst hD'
      exact hG.w331507 T hT Z w387345 w937731 X' π hbl w691908 w508339 w280183 A' hA'
        w779472 (w833010 w714616 hCD w357194) hCA

end w433168

end w947660

end
