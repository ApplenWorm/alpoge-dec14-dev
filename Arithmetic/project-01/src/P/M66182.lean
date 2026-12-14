import P.M91906
import P.M33116
import P.M68833

noncomputable section

open MvPolynomial w439130.V.w052580

namespace w439130.w772194.v795747.w171244

section Spread

variable {σ τ : Type} (ι : τ → σ)

def w946033 {L : Type} [Zero L] (y : τ → L) : σ → L := Function.extend ι y 0

def w013096 {R : Type} [CommRing R] (P : MvPolynomial σ R) : MvPolynomial τ R :=
  aeval (w946033 ι X) P

variable {ι}

theorem w047822 {L : Type} [Zero L] (hι : Function.Injective ι) (y : τ → L) (j : τ) :
    w946033 ι y (ι j) = y j :=
  hι.extend_apply y 0 j

theorem w734000 {L : Type} [Zero L] (y : τ → L) {i : σ}
    (hi : i ∉ Set.range ι) :
    w946033 ι y i = 0 := by
  rw [w946033, Function.extend_apply' _ _ _ hi, Pi.zero_apply]

theorem w112437 {L : Type} [Zero L] (hι : Function.Injective ι) (x : σ → L)
    (hx : ∀ i ∉ Set.range ι, x i = 0) : w946033 ι (x ∘ ι) = x := by
  funext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hi
    exact w047822 hι _ j
  · rw [w734000 _ hi, hx i hi]

theorem w131118 {L : Type} [MulZeroClass L] (hι : Function.Injective ι) (c : L)
    (y : τ → L) :
    w946033 ι (c • y) = c • w946033 ι y := by
  funext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hi
    simp only [Pi.smul_apply, w047822 hι]
  · simp only [Pi.smul_apply, w734000 _ hi, smul_zero]

theorem w628467 {L : Type} [Zero L] (hι : Function.Injective ι) :
    Function.Injective (w946033 (L := L) ι) := by
  intro y y' h
  funext j
  rw [← w047822 hι y j, ← w047822 hι y' j, h]

theorem w796554 {R L : Type} [CommRing R] [CommRing L] [Algebra R L]
    (hι : Function.Injective ι) (y : τ → L) (P : MvPolynomial σ R) :
    aeval y (w013096 ι P) = aeval (w946033 ι y) P := by
  change aeval y (bind₁ (w946033 ι X) P) = _
  rw [aeval_bind₁]
  congr 2
  funext i
  by_cases hi : i ∈ Set.range ι
  · obtain ⟨j, rfl⟩ := hi
    rw [w047822 hι, w047822 hι, aeval_X]
  · rw [w734000 _ hi, w734000 _ hi, map_zero]

theorem w634024 {R : Type} [CommRing R] (hι : Function.Injective ι)
    {P : MvPolynomial σ R} {e : ℕ} (hP : P.IsHomogeneous e) :
    (w013096 ι P).IsHomogeneous e := by
  have h := hP.aeval (w946033 ι X) (n := 1) fun i => by
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      rw [w047822 hι]
      exact isHomogeneous_X R j
    · rw [w734000 _ hi]
      exact isHomogeneous_zero _ _ _
  simpa [w013096] using h

theorem w716552 {R : Type} [CommRing R] (hι : Function.Injective ι)
    (G : MvPolynomial τ R) :
    w013096 ι (rename ι G) = G := by
  rw [w013096, aeval_rename]
  have : (w946033 ι X ∘ ι : τ → MvPolynomial τ R) = X := funext fun j => w047822 hι _ j
  rw [this, aeval_X_left_apply]

end Spread

section Model

variable {F : Type} [Field F] (V : w475708 F)

theorem w261923 (i : Fin (V.M + 1)) : V.v724479 i = 0 ↔ X i ∈ V.ideal := by
  rw [w475708.v724479, map_eq_zero_iff _ (IsFractionRing.injective _ _),
    Ideal.Quotient.eq_zero_iff_mem]

theorem w240595 (P : MvPolynomial (Fin (V.M + 1)) F) :
    aeval V.v724479 P = algebraMap _ V.w045115 (Ideal.Quotient.mk V.ideal P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, IsScalarTower.algebraMap_apply F (MvPolynomial (Fin (V.M + 1)) F ⧸ V.ideal)
      V.w045115]
    rfl
  | add p q hp hq => rw [map_add, hp, hq, map_add, map_add]
  | mul_X p i hp => rw [map_mul, hp, aeval_X, w475708.v724479, map_mul, map_mul]

theorem w355376 (P : MvPolynomial (Fin (V.M + 1)) F) :
    aeval V.v724479 P = 0 ↔ P ∈ V.ideal := by
  rw [w240595, map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

variable {m : ℕ} {ι : Fin (m + 1) → Fin (V.M + 1)}

variable (ι) in
def v455516 : Fin (V.M + 1) → V.w045115 := fun i => V.v724479 i / V.v724479 (ι 0)

variable (hS : ∀ i, X i ∉ V.ideal ↔ i ∈ Set.range ι)
include hS

theorem w654253 (j : Fin (m + 1)) : V.v724479 (ι j) ≠ 0 := fun h =>
  (hS (ι j)).2 ⟨j, rfl⟩ ((w261923 V _).1 h)

theorem w776923 {i : Fin (V.M + 1)} (hi : i ∉ Set.range ι) : V.v724479 i = 0 :=
  (w261923 V i).2 (not_not.1 fun h => hi ((hS i).1 h))

theorem w277897 {P : MvPolynomial (Fin (V.M + 1)) F} {e : ℕ}
    (hP : P.IsHomogeneous e) :
    aeval (v455516 V ι) P = 0 ↔ P ∈ V.ideal := by
  have hr : v455516 V ι = (V.v724479 (ι 0))⁻¹ • V.v724479 := funext fun i => by
    simp [v455516, div_eq_inv_mul]
  rw [hr, w933697.w465852 hP, mul_eq_zero, w355376]
  simp [w654253 V hS 0]

def w046771 : Fin (m + 1) → V.v777681 := fun j =>
  ⟨v455516 V ι (ι j),
    IntermediateField.subset_adjoin F _ ⟨ι j, ι 0, (hS (ι 0)).2 ⟨0, rfl⟩, rfl⟩⟩

theorem w719405 (j : Fin (m + 1)) : (w046771 V hS j : V.w045115) = v455516 V ι (ι j) := rfl

theorem w726282 : IntermediateField.adjoin F (Set.range (w046771 V hS)) = ⊤ := by
  set A := IntermediateField.adjoin F (Set.range (w046771 V hS)) with hA
  have hle : V.v777681 ≤ A.map V.v777681.val := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨i, j, hj, rfl⟩
    obtain ⟨b, rfl⟩ := (hS j).1 hj
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨a, rfl⟩ := hi
      refine (IntermediateField.mem_map _).2 ⟨w046771 V hS a / w046771 V hS b,
        A.div_mem (IntermediateField.subset_adjoin F _ ⟨a, rfl⟩)
          (IntermediateField.subset_adjoin F _ ⟨b, rfl⟩), ?_⟩
      have h0 := w654253 V hS 0
      have hb := w654253 V hS b
      rw [map_div₀]
      change v455516 V ι (ι a) / v455516 V ι (ι b) = _
      simp only [v455516]
      field_simp
    · rw [w776923 V hS hi, zero_div]
      exact zero_mem _
  rw [eq_top_iff]
  intro y _
  obtain ⟨y', hy', w315725⟩ := (IntermediateField.mem_map _).1 (hle y.2)
  rwa [show y' = y from Subtype.ext w315725] at hy'

abbrev v452872 : v827334 F V.v777681 where
  M := m
  x := w046771 V hS
  x_zero := by
    apply Subtype.ext
    rw [w719405]
    simp [v455516, w654253 V hS 0]
  x_ne b h := by
    have h' := congrArg Subtype.val h
    rw [w719405, ZeroMemClass.coe_zero] at h'
    exact div_ne_zero (w654253 V hS b) (w654253 V hS 0) h'
  w501751 := w726282 V hS

theorem w689347 (hι : Function.Injective ι) (P : MvPolynomial (Fin (V.M + 1)) F) :
    ((aeval (v452872 V hS).x (w013096 ι P) : V.v777681) : V.w045115) =
      aeval (v455516 V ι) P := by
  have h := congrArg (fun f => f (w013096 ι P))
    (MvPolynomial.comp_aeval (f := (v452872 V hS).x) V.v777681.val)
  simp only [AlgHom.comp_apply] at h
  refine h.trans ?_
  change aeval (v455516 V ι ∘ ι) (w013096 ι P) = _
  rw [w796554 hι, w112437 hι]
  intro i hi
  simp [v455516, w776923 V hS hi]

theorem w520985 (hι : Function.Injective ι)
    {P : MvPolynomial (Fin (V.M + 1)) F} {e : ℕ} (hP : P.IsHomogeneous e) :
    aeval (v452872 V hS).x (w013096 ι P) = 0 ↔ P ∈ V.ideal := by
  rw [← w277897 V hS hP, ← w689347 V hS hι P]
  simp

theorem w964460 (hι : Function.Injective ι) {G : MvPolynomial (Fin (m + 1)) F}
    {e : ℕ}
    (hG : G.IsHomogeneous e) : aeval (v452872 V hS).x G = 0 ↔ rename ι G ∈ V.ideal := by
  rw [← w520985 V hS hι hG.rename_isHomogeneous,
    w716552 hι]

variable {L : Type} [Field L] [Algebra F L]

omit hS in
theorem w100318 {x : Fin (V.M + 1) → L} (hx : x ≠ 0)
    (h : ∀ (P : MvPolynomial (Fin (V.M + 1)) F) (e : ℕ), P.IsHomogeneous e → P ∈ V.ideal →
      aeval x P = 0) : V.w884527 x := by
  refine ⟨hx, fun p hp => ?_⟩
  rw [← sum_homogeneousComponent p, map_sum]
  exact Finset.sum_eq_zero fun i _ =>
    h _ i (homogeneousComponent_isHomogeneous i p) (V.homogeneous p hp i)

theorem w142803 {x : Fin (V.M + 1) → L} (hx : V.w884527 x) {i : Fin (V.M + 1)}
    (hi : i ∉ Set.range ι) : x i = 0 := by
  have h := hx.2 (X i) (not_not.1 fun h => hi ((hS i).1 h))
  rwa [aeval_X] at h

theorem w498896 (hι : Function.Injective ι) {y : Fin (m + 1) → L}
    (hy : w733592.w405265 (v452872 V hS) y) : V.w884527 (w946033 ι y) := by
  refine w100318 V (fun h => hy.1 ?_) fun P e hP w903072 => ?_
  · funext j
    rw [← w047822 hι y j, h]
    rfl
  · rw [← w796554 hι]
    exact hy.2 _ e (w634024 hι hP)
      ((w520985 V hS hι hP).2 w903072)

theorem w173792 (hι : Function.Injective ι) {x : Fin (V.M + 1) → L}
    (hx : V.w884527 x) :
    w946033 ι (x ∘ ι) = x :=
  w112437 hι x fun _ hi => w142803 V hS hx hi

theorem w134927 (hι : Function.Injective ι) {x : Fin (V.M + 1) → L} (hx : V.w884527 x) :
    w733592.w405265 (v452872 V hS) (x ∘ ι) := by
  refine ⟨fun h => hx.1 ?_, fun G e hG w860779 => ?_⟩
  · rw [← w173792 V hS hι hx, h]
    funext i
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hi
      exact w047822 hι _ j
    · exact w734000 _ hi
  · rw [← aeval_rename]
    exact hx.2 _ ((w964460 V hS hι hG).1 w860779)

end Model

end w439130.w772194.v795747.w171244
