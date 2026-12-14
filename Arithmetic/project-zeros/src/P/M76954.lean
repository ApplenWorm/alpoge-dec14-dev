module
public import P.M68326

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace w920300.w196431

open w357961 w883580.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

variable {Γ : Type} [Group Γ]


namespace w266046

variable {B : v640539 𝔽 O M P 𝔓}

def w474329 (l : w514072 B) : w431610.Lift B.T O where
  M := l.N
  above := l.above
  range := l.range
  w553964 := l.w553964
  map t X := by
    have h := l.map (tov129527 t) X
    have h2 : B.v847465 (tov129527 t) (l.above X) = (l.above X).map t := by
      unfold v640539.v847465; rw [B.iso_map, OrderIso.apply_symm_apply]
    rw [h2] at h; exact h
  comap t X := by
    have h := l.comap (tov129527 t) X
    have h2 : B.w073250 (tov129527 t) (l.above X) = (l.above X).v663963 t := by
      unfold v640539.w073250; rw [B.w798789, OrderIso.apply_symm_apply]
    rw [h2] at h; exact h

theorem w821497 (l : w514072 B) {κ : Type} [Fintype κ] (S : M.Sub κ) :
    ∃ X : l.N.Sub κ, l.above X = B.T.w247121 1 (B.w199037 S) := by
  have hp := (B.w087250 S).1
  exact (l.range _).2 ⟨w431610.w365692 hp.1, le_sup_right, w431610.w843891 hp.2.1⟩

def v756376 (l : w514072 B) {κ : Type} [Fintype κ] (S : M.Sub κ) : l.N.Sub κ :=
  Classical.choose (w821497 l S)

theorem w835579 (l : w514072 B) {κ : Type} [Fintype κ] (S : M.Sub κ) :
    l.above (v756376 l S) = B.T.w247121 1 (B.w199037 S) :=
  Classical.choose_spec (w821497 l S)

theorem w463716 (l : w514072 B) {κ : Type} [Fintype κ] {S : M.Sub κ} {X : l.N.Sub κ}
    (h : l.above X = B.T.w247121 1 (B.w199037 S)) : v756376 l S = X :=
  l.above.injective ((w835579 l S).trans h.symm)

theorem w675642 (l : w514072 B) {κ : Type} [Fintype κ] : Monotone (v756376 l (κ := κ)) := by
  intro S S' h
  rw [← l.above.le_iff_le, w835579, w835579]
  exact sup_le_sup_right (B.w199037.monotone h) _

theorem w139199 {κ : Type} [Fintype κ] (A : B.T.Sub κ) : B.T.v857391 (B.T.w247121 1 A) = B.T.v857391 A := by
  unfold v556251.v857391 v556251.w247121
  rw [w924590.w899563]

theorem w995540 {R' : Type} [CommRing R'] {N : w322504.{0} R'} {κ : Type} [Fintype κ] (X Y : N.Sub κ) :
    N.rel X Y = ENNReal.ofReal (w322504.w553964 (X ⊔ Y) - w322504.w553964 Y) := by
  rw [w322504.w903916, w919496.w759258, w322504.w230914, w322504.w230914]

theorem w471148 (l : w514072 B) {κ : Type} [Fintype κ] (X Y : l.N.Sub κ) :
    l.N.rel X Y = B.T.rel (l.above X) (l.above Y) := by
  have hs : l.above (X ⊔ Y) = l.above X ⊔ l.above Y := (w474329 l).w819697 X Y
  have hY : w431610.low B.T κ ≤ l.above Y := (w474329 l).w671802 Y
  have w375411 : l.above X ≤ B.T.o.pow κ := (w474329 l).w665029 X
  have w937838 : l.above Y ≤ B.T.o.pow κ := (w474329 l).w665029 Y
  have hXY : l.above Y ≤ l.above X ⊔ l.above Y := le_sup_right
  have w081924 := B.T.rel_add hY hXY
  have hne1 : B.T.rel (l.above X ⊔ l.above Y) (l.above Y) ≠ ⊤ :=
    ne_top_of_le_ne_top (w431610.w456856 (sup_le w375411 w937838))
      (w924590.w895721 _ _ hY)
  have hne2 : B.T.rel (l.above Y) (w431610.low B.T κ) ≠ ⊤ :=
    w431610.w456856 w937838
  rw [w995540, l.w553964, l.w553964, hs]
  unfold v556251.v857391
  change ENNReal.ofReal ((B.T.rel (l.above X ⊔ l.above Y) (w431610.low B.T κ)).toReal -
    (B.T.rel (l.above Y) (w431610.low B.T κ)).toReal) = _
  rw [w081924, ENNReal.toReal_add hne1 hne2, add_sub_cancel_right, ENNReal.ofReal_toReal hne1, w924590.w899563]

theorem w791316 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] {N₁ : w322504.{0} R₁} {N₂ : w322504.{0} R₂}
    {κ : Type} [Fintype κ] (f : N₁.Sub κ → N₂.Sub κ) (hs : ∀ X Y, f (X ⊔ Y) = f X ⊔ f Y)
    (hl : ∀ X, w322504.w553964 (f X) = w322504.w553964 X) (X Y : N₁.Sub κ) : N₂.rel (f X) (f Y) = N₁.rel X Y := by
  rw [w995540, w995540, ← hs, hl, hl]

theorem w102943 (hP : ((P : ℕ) : O) ∈ 𝔓) [𝔓.IsMaximal] (ι' : O ⧸ 𝔓 →+* w637941 P) :
    @Algebra.IsAlgebraic (O ⧸ 𝔓) (w637941 P) _ _ ι'.toAlgebra := by
  letI : Field (O ⧸ 𝔓) := Ideal.Quotient.field 𝔓
  letI : Algebra (O ⧸ 𝔓) (w637941 P) := ι'.toAlgebra
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : CharP (O ⧸ 𝔓) P := (CharP.charP_iff_prime_eq_zero P.2).2 (by
    rw [← map_natCast (Ideal.Quotient.mk 𝔓), Ideal.Quotient.eq_zero_iff_mem]; exact hP)
  letI := ZMod.algebra (O ⧸ 𝔓) P
  haveI : IsScalarTower (ZMod P) (O ⧸ 𝔓) (w637941 P) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact Algebra.IsAlgebraic.tower_top (K := ZMod P) (L := O ⧸ 𝔓) (A := w637941 P)

theorem w592427 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ R₂] {N₁ : w322504.{0} R₁}
    {N₂ : w322504.{0} R₂} (e : w322504.w196431 N₁ N₂) {κ κ' : Type} [Fintype κ] [Fintype κ'] (X : N₁.Sub κ)
    (Y : N₁.Sub κ') : e.app _ (X.w530411 Y) = (e.app κ X).w530411 (e.app κ' Y) := by
  rw [v747052.Sub.w747032, v747052.Sub.w747032, OrderIso.map_inf, e.w884161, e.w884161]
  congr 2 <;> ext i j <;> simp [w996693]

end w266046

theorem w280025 (B : v640539 𝔽 O M P 𝔓) (ι : O →+* w637941 P) (w441061 : RingHom.ker ι = 𝔓) [𝔓.IsMaximal]
    (a : B.T.w696799 Γ) (w243174 : w322504.w696799 Γ M)
    (w640775 : ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ), a.app g (B.w199037 S) = B.w199037 ((w243174.hom g).app κ S))
    (w825371 : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
      ∀ S ∈ B.T.C κ, a.app g (B.v847465 t S) = B.v847465 t (a.app g S)) :
    ∃ (R : w322504.{0} (w637941 P)) (Z : w507421 B ι R) (w604354 : w322504.w696799 Γ R),
      ∀ (g : Γ) {κ : Type} [Fintype κ] (S : M.Sub κ), Z.red ((w243174.hom g).app κ S) = (w604354.hom g).app κ (Z.red S) := by
  classical
  obtain ⟨l⟩ := w528805 B
  obtain ⟨N', ⟨e⟩⟩ := w118164 (𝔓 := 𝔓) l.N l.v407508
  letI : Field (O ⧸ 𝔓) := Ideal.Quotient.field 𝔓
  have hmem : ∀ a ∈ 𝔓, ι a = 0 := fun a ha => by rw [← RingHom.mem_ker, w441061]; exact ha
  let ι' : O ⧸ 𝔓 →+* w637941 P := Ideal.Quotient.lift 𝔓 ι hmem
  letI : Algebra (O ⧸ 𝔓) (w637941 P) := ι'.toAlgebra
  have hP : ((P : ℕ) : O) ∈ 𝔓 := w441061 ▸ w883580.Field.w575112 ι
  haveI : Algebra.IsAlgebraic (O ⧸ 𝔓) (w637941 P) := w266046.w102943 hP ι'
  obtain ⟨R, ⟨w910061⟩⟩ := w322504.w332460 (K := O ⧸ 𝔓) (K' := w637941 P) N'
  obtain ⟨w466947, haN⟩ := l.w677320 a w825371
  obtain ⟨w042674, w854456⟩ := w966061 e w466947
  obtain ⟨w604354, w350021⟩ := w910061.w677320 w042674
  have hcomp : ∀ {κ κ' : Type} (t : Matrix κ' κ O),
      (t.map (algebraMap O (O ⧸ 𝔓))).map (algebraMap (O ⧸ 𝔓) (w637941 P)) = t.map ι := by
    intro κ κ' t
    rw [Matrix.map_map]
    congr 1
  have w939932 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (A C : B.T.Sub κ),
      B.v847465 t (A ⊔ C) = B.v847465 t A ⊔ B.v847465 t C := by
    intro κ κ' _ _ t A C
    unfold v640539.v847465
    rw [OrderIso.map_sup, v747052.Sub.v732127, OrderIso.map_sup]
  have w631608 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
      B.v847465 t (w431610.low B.T κ) ≤ w431610.low B.T κ' := by
    intro κ κ' _ _ t
    have h := l.map t ⊥
    have hb : ∀ {μ : Type} [Fintype μ], l.above (⊥ : l.N.Sub μ) = w431610.low B.T μ :=
      fun {μ} _ => (w266046.w474329 l).w535105
    rw [v747052.Sub.v985778, hb, hb] at h
    exact h ▸ le_sup_left
  have w920541 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
      l.above ((w266046.v756376 l S).map t) = B.v847465 t (B.w199037 S) ⊔ w431610.low B.T κ' := by
    intro κ κ' _ _ t S
    rw [l.map, w266046.w835579]
    change B.v847465 t (B.w199037 S ⊔ w431610.low B.T κ) ⊔ _ = _
    rw [w939932, sup_assoc, sup_eq_right.2 (w631608 t)]
  have w337848 : ∀ {κ : Type} [Fintype κ] (X : l.N.Sub κ), w322504.w553964 (w910061.app κ (e.app κ X)) = w322504.w553964 X :=
    fun X => by rw [w910061.w694423, e.w694423]
  have hR : R.v296260 = 1 := by
    have h1 : w910061.app Unit (e.app Unit (⊤ : l.N.Sub Unit)) = ⊤ := by
      rw [OrderIso.map_top]; exact (w910061.app Unit).map_top'
    have h2 := w337848 (⊤ : l.N.Sub Unit)
    rw [h1] at h2
    unfold w322504.v296260
    rw [h2]
    exact l.v296260
  let red : ∀ {κ : Type} [Fintype κ], M.Sub κ →o R.tov747052.Sub κ := fun {κ} _ =>
    ⟨fun S => w910061.app κ (e.app κ (w266046.v756376 l S)),
      fun S S' h => OrderHomClass.mono (w910061.app κ) ((e.app κ).monotone (w266046.w675642 l h))⟩
  have w418967 : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), red S = w910061.app κ (e.app κ (w266046.v756376 l S)) :=
    fun _ => rfl
  have w480736 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ),
      (red S).map (t.map ι) = w910061.app κ' (e.app κ' ((w266046.v756376 l S).map t)) := by
    intro κ κ' _ _ t S
    rw [e.w169061, w910061.w169061, hcomp, w418967]
  have w539059 : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), w322504.w553964 (M := R) (red S) = w322504.w553964 S := by
    intro κ _ S
    rw [w418967, w337848, l.w553964, w266046.w835579, w266046.w139199, (B.w087250 S).2]
  refine ⟨R,
    { ker := w441061
      w955167 := hR
      red := red
      w884336 := w539059
      w771813 := ?_
      w099784 := ?_
      w738573 := ?_
      w817150 := ?_
      w920861 := ?_ }, w604354, ?_⟩
  · by_contra h
    have hlt := w322504.w367611 (M := R) (lt_of_le_of_ne le_top h)
    rw [w539059] at hlt
    have h1 : w322504.w553964 (⊤ : M.Sub Unit) = 1 := B.w136977
    have h2 : w322504.w553964 (⊤ : R.Sub Unit) = 1 := hR
    linarith
  · intro κ κ' _ _ S S'
    rw [w418967, w418967, w418967, ← w910061.w077665, ← w266046.w592427]
    congr 2
    apply w266046.w463716
    have ho : l.above (v747052.Sub.w530411 (w266046.v756376 l S) (w266046.v756376 l S')) =
        (l.above (w266046.v756376 l S)).w530411 (l.above (w266046.v756376 l S')) :=
      (w266046.w474329 l).w057568 _ _
    have hw : B.T.w247121 1 ((B.w199037 S).w530411 (B.w199037 S')) =
        (B.T.w247121 1 (B.w199037 S)).w530411 (B.T.w247121 1 (B.w199037 S')) := by
      show _ ⊔ w431610.low B.T (κ ⊕ κ') = (_ ⊔ w431610.low B.T κ).w530411 (_ ⊔ w431610.low B.T κ')
      rw [w431610.w489325, v747052.Sub.w264073]
    rw [ho, w266046.w835579, w266046.w835579,
      ← hw, B.w789482]
  · intro κ κ' _ _ t S
    rw [w480736, w418967]
    refine OrderHomClass.mono (w910061.app κ') ((e.app κ').monotone ?_)
    rw [← l.above.le_iff_le, w920541, w266046.w835579]
    exact sup_le_sup_right (B.w536965 t S) _
  · intro κ κ' _ _ t S
    rw [w480736, w418967]
    rw [w266046.w791316 (fun X => w910061.app κ' (e.app κ' X))
      (fun X Y => by rw [OrderIso.map_sup]; exact (w910061.app κ').map_sup' _ _) w337848, w266046.w471148, w920541, w266046.w835579]
    exact w924590.w650781 _ _ _ _
  · intro κ κ' _ _ t S
    rw [w480736, w337848, l.w553964, w920541]
    exact w266046.w139199 _
  · intro g κ _ S
    change w910061.app κ (e.app κ (w266046.v756376 l ((w243174.hom g).app κ S))) =
      (w604354.hom g).app κ (w910061.app κ (e.app κ (w266046.v756376 l S)))
    have hx : w266046.v756376 l ((w243174.hom g).app κ S) = (w466947.hom g).app κ (w266046.v756376 l S) := by
      apply w266046.w463716
      rw [haN, w266046.w835579]
      change a.app g (B.w199037 S ⊔ w431610.low B.T κ) = B.w199037 _ ⊔ w431610.low B.T κ
      rw [a.sup g _ (B.w087250 S).1.1 _ w431610.w619282, w640775, a.w103770]
    rw [hx, w854456, w350021]

end w920300.w196431
