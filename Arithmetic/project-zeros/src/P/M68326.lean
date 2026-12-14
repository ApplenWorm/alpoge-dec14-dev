module
public import P.M77838
import P.M21712
import P.M38715

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace w920300.w196431

open w357961 w883580.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

variable {Γ : Type} [Group Γ]

theorem w514072.w677320 {B : v640539 𝔽 O M P 𝔓} (l : w514072 B) (a : B.T.w696799 Γ)
    (w825371 : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O),
      ∀ S ∈ B.T.C κ, a.app g (B.v847465 t S) = B.v847465 t (a.app g S)) :
    ∃ w466947 : w322504.w696799 Γ l.N, ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ),
      l.above ((w466947.hom g).app κ X) = a.app g (l.above X) := by
  have hC : ∀ {κ : Type} [Fintype κ] (X : l.N.Sub κ), l.above X ∈ B.T.C κ :=
    fun X => ((l.range _).1 ⟨X, rfl⟩).1
  have w800715 : ∀ (g : Γ) {κ : Type} [Fintype κ],
      a.app g (w431610.low B.T κ) = w431610.low B.T κ := by
    intro g κ _
    exact a.w103770 g 1
  have hR : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), ∃ Y, l.above Y = a.app g (l.above X) := by
    intro g κ _ X
    obtain ⟨hX, hlo, hhi⟩ := (l.range (l.above X)).1 ⟨X, rfl⟩
    refine (l.range _).2 ⟨a.mem g _ hX, ?_, ?_⟩
    · have h := (a.v171196 g w431610.w619282 hX).2 hlo
      rwa [w800715] at h
    · have h := (a.v171196 g hX v556251.w909028).2 hhi
      rwa [a.o g κ] at h
  have hspec : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ),
      l.above (hR g X).choose = a.app g (l.above X) := by
    intro g κ _ X
    exact (hR g X).choose_spec
  have hinv : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), (hR g⁻¹ (hR g X).choose).choose = X := by
    intro g κ _ X
    apply l.above.injective
    rw [hspec, hspec, a.v392018 g (hC X)]
  have hinv' : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), (hR g (hR g⁻¹ X).choose).choose = X := by
    intro g κ _ X
    apply l.above.injective
    rw [hspec, hspec, a.v886177 g (hC X)]
  let φ : Γ → ∀ (κ : Type) [Fintype κ], l.N.Sub κ ≃o l.N.Sub κ := fun g κ _ =>
    { toFun := fun X => (hR g X).choose
      invFun := fun X => (hR g⁻¹ X).choose
      left_inv := fun X => hinv g X
      right_inv := fun X => hinv' g X
      map_rel_iff' := by
        intro X Y
        change (hR g X).choose ≤ (hR g Y).choose ↔ X ≤ Y
        rw [← l.above.le_iff_le, hspec, hspec, a.v171196 g (hC X) (hC Y), l.above.le_iff_le] }
  have hφ : ∀ (g : Γ) {κ : Type} [Fintype κ] (X : l.N.Sub κ), l.above (φ g κ X) = a.app g (l.above X) := by
    intro g κ _ X
    exact hspec g X
  have w779677 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (Y : B.T.Sub κ)
      (S' : B.T.Sub κ'), Y ≤ B.w073250 t S' ↔ B.v847465 t Y ≤ S' := by
    intro κ κ' _ _ t Y S'
    have h1 : Y ≤ B.w073250 t S' ↔ (B.iso κ).symm Y ≤ ((B.iso κ').symm S').v663963 t :=
      (B.iso κ).symm.le_symm_apply
    have h2 : B.v847465 t Y ≤ S' ↔ ((B.iso κ).symm Y).map t ≤ (B.iso κ').symm S' :=
      (B.iso κ').le_symm_apply.symm
    rw [h1, h2]
    exact Submodule.map_le_iff_le_comap.symm
  have w899486 : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S' : B.T.Sub κ'),
      S' ∈ B.T.C κ' → B.w073250 t S' ⊓ B.T.o.pow κ ∈ B.T.C κ := by
    intro κ κ' _ _ t S' hS'
    rw [inf_comm]
    exact B.w875086 t _ v556251.w909028 S' hS'
  have w036682 : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S' : B.T.Sub κ'),
      S' ∈ B.T.C κ' → a.app g (B.w073250 t S' ⊓ B.T.o.pow κ) ≤ B.w073250 t (a.app g S') ⊓ B.T.o.pow κ := by
    intro g κ κ' _ _ t S' hS'
    have hU := w899486 t S' hS'
    refine le_inf ?_ ?_
    · rw [w779677, ← w825371 g t _ hU, a.v171196 g (show B.v847465 t _ ∈ B.T.C κ' from B.w859572 t _ hU) hS', ← w779677]
      exact inf_le_left
    · have h := (a.v171196 g hU v556251.w909028).2 inf_le_right
      rwa [a.o g κ] at h
  have hcop : ∀ (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S' : B.T.Sub κ'),
      S' ∈ B.T.C κ' → a.app g (B.w073250 t S' ⊓ B.T.o.pow κ) = B.w073250 t (a.app g S') ⊓ B.T.o.pow κ := by
    intro g κ κ' _ _ t S' hS'
    refine le_antisymm (w036682 g t S' hS') ?_
    have hS'' := a.mem g S' hS'
    have hV := w899486 t _ hS''
    have h1 := w036682 g⁻¹ t _ hS''
    rw [a.v392018 g hS'] at h1
    rw [← a.v886177 g hV]
    exact (a.v171196 g (a.mem g⁻¹ _ hV) (w899486 t S' hS')).2 h1
  let hom : Γ → l.N.tov747052.Hom l.N.tov747052 := fun g =>
    { app := fun κ _ =>
        { toFun := φ g κ
          map_sup' := fun X Y => SupHomClass.map_sup (φ g κ) X Y
          map_inf' := fun X Y => InfHomClass.map_inf (φ g κ) X Y
          map_top' := TopHomClass.map_top (φ g κ)
          map_bot' := BotHomClass.map_bot (φ g κ) }
      w169061 := by
        intro κ κ' _ _ t X
        change φ g κ' (X.map t) = (φ g κ X).map t
        apply l.above.injective
        rw [hφ, l.map, l.map, hφ, a.sup g _ (show B.v847465 t (l.above X) ∈ B.T.C κ' from B.w859572 t _ (hC X)) _ w431610.w619282, w825371 g t _ (hC X),
          w800715]
      w884161 := by
        intro κ κ' _ _ t X
        change φ g κ (X.v663963 t) = (φ g κ' X).v663963 t
        apply l.above.injective
        rw [hφ, l.comap, l.comap, hφ, hcop g t _ (hC X)] }
  refine ⟨{ hom := hom, one := ?_, mul := ?_, w553964 := ?_ }, ?_⟩
  · intro κ _ X
    change φ 1 κ X = X
    apply l.above.injective
    rw [hφ, a.one _ (hC X)]
  · intro g g' κ _ X
    change φ (g * g') κ X = φ g κ (φ g' κ X)
    apply l.above.injective
    rw [hφ, hφ, hφ, a.mul g g' _ (hC X)]
  · intro g κ _ X
    change w322504.w553964 (φ g κ X) = w322504.w553964 X
    rw [l.w553964, l.w553964, hφ]
    have h := a.rel g _ (hC X) _ (w431610.w619282 (T := B.T) (ι := κ))
    rw [w800715] at h
    exact congrArg ENNReal.toReal h
  · intro g κ _ X
    exact hφ g X

theorem w966061 {N : w322504.{0} O} {N' : w322504.{0} (O ⧸ 𝔓)} (e : w322504.w196431 N N')
    (w466947 : w322504.w696799 Γ N) :
    ∃ w042674 : w322504.w696799 Γ N', ∀ (g : Γ) {κ : Type} [Fintype κ] (X : N.Sub κ),
      e.app κ ((w466947.hom g).app κ X) = (w042674.hom g).app κ (e.app κ X) := by
  have hlift : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (O ⧸ 𝔓)),
      ∃ t₀ : Matrix κ ι O, t₀.map (algebraMap O (O ⧸ 𝔓)) = t := by
    intro ι κ _ _ t
    refine ⟨fun i j => (Ideal.Quotient.mk_surjective (t i j)).choose, ?_⟩
    ext i j
    simp only [Matrix.map_apply, Ideal.Quotient.algebraMap_eq]
    exact (Ideal.Quotient.mk_surjective (t i j)).choose_spec
  have w387345 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t₀ : Matrix κ ι O) (A : N'.Sub ι),
      (e.app κ).symm (A.map (t₀.map (algebraMap O (O ⧸ 𝔓)))) = ((e.app ι).symm A).map t₀ := by
    intro ι κ _ _ t₀ A
    rw [OrderIso.symm_apply_eq, e.w169061, OrderIso.apply_symm_apply]
  have w890153 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t₀ : Matrix κ ι O) (B : N'.Sub κ),
      (e.app ι).symm (B.v663963 (t₀.map (algebraMap O (O ⧸ 𝔓)))) = ((e.app κ).symm B).v663963 t₀ := by
    intro ι κ _ _ t₀ B
    rw [OrderIso.symm_apply_eq, e.w884161, OrderIso.apply_symm_apply]
  let h : Γ → N'.tov747052.Hom N'.tov747052 := fun g =>
    { app := fun ι _ =>
        { toFun := fun A => e.app ι ((w466947.hom g).app ι ((e.app ι).symm A))
          map_sup' := fun A B => by
            change e.app ι ((w466947.hom g).app ι ((e.app ι).symm (A ⊔ B))) = _
            rw [SupHomClass.map_sup, SupHomClass.map_sup, SupHomClass.map_sup]
          map_inf' := fun A B => by
            change e.app ι ((w466947.hom g).app ι ((e.app ι).symm (A ⊓ B))) = _
            rw [InfHomClass.map_inf, InfHomClass.map_inf, InfHomClass.map_inf]
          map_top' := by
            change e.app ι ((w466947.hom g).app ι ((e.app ι).symm ⊤)) = ⊤
            rw [TopHomClass.map_top, TopHomClass.map_top, TopHomClass.map_top]
          map_bot' := by
            change e.app ι ((w466947.hom g).app ι ((e.app ι).symm ⊥)) = ⊥
            rw [BotHomClass.map_bot, BotHomClass.map_bot, BotHomClass.map_bot] }
      w169061 := by
        intro ι κ _ _ t A
        obtain ⟨t₀, rfl⟩ := hlift t
        show e.app κ ((w466947.hom g).app κ ((e.app κ).symm (A.map _))) =
          (e.app ι ((w466947.hom g).app ι ((e.app ι).symm A))).map _
        rw [w387345, (w466947.hom g).w169061, e.w169061]
      w884161 := by
        intro ι κ _ _ t B
        obtain ⟨t₀, rfl⟩ := hlift t
        show e.app ι ((w466947.hom g).app ι ((e.app ι).symm (B.v663963 _))) =
          (e.app κ ((w466947.hom g).app κ ((e.app κ).symm B))).v663963 _
        rw [w890153, (w466947.hom g).w884161, e.w884161] }
  refine ⟨{ hom := h, one := ?_, mul := ?_, w553964 := ?_ }, ?_⟩
  · intro ι _ A
    show e.app ι ((w466947.hom 1).app ι ((e.app ι).symm A)) = A
    rw [w466947.one, OrderIso.apply_symm_apply]
  · intro g g' ι _ A
    show e.app ι ((w466947.hom (g * g')).app ι ((e.app ι).symm A)) =
      e.app ι ((w466947.hom g).app ι ((e.app ι).symm (e.app ι ((w466947.hom g').app ι ((e.app ι).symm A)))))
    rw [w466947.mul, OrderIso.symm_apply_apply]
  · intro g ι _ A
    show w322504.w553964 (e.app ι ((w466947.hom g).app ι ((e.app ι).symm A))) = w322504.w553964 A
    rw [e.w694423, w466947.w553964, ← e.w694423, OrderIso.apply_symm_apply]
  · intro g κ _ X
    show _ = e.app κ ((w466947.hom g).app κ ((e.app κ).symm (e.app κ X)))
    rw [OrderIso.symm_apply_apply]

end w920300.w196431
