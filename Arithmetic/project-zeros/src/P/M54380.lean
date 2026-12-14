module

public import P.M21712
import P.M88680

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 w431610
set_option warn.classDefReducibility false
universe u

namespace v556251

structure w507421 (T : v556251) (K : Type) [Field K] where
  M : w322504.{0} K
  mass : M.v296260 = 1
  ρ : ∀ {ι : Type} [Fintype ι], T.Sub ι →o M.Sub ι
  surj : ∀ {ι} [Fintype ι] (B : M.Sub ι), ∃ S ∈ T.C ι, S ≤ T.o.pow ι ∧ ρ S = B
  w640717 : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → w322504.w553964 (M := M) (ρ S) = T.v857391 S
  w262822 : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ρ (T.w247121 1 S) = ρ S
  w195692 : ∀ {ι} [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ S' ∈ T.C ι, S' ≤ T.o.pow ι →
    ρ (S ⊔ S') = ρ S ⊔ ρ S'
  w271187 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ρ (S.map t) = (ρ S).map (w837720 K t)
  w251906 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ), ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
    ∀ B ∈ T.C κ, B ≤ T.o.pow κ →
      ρ (T.w247121 1 S ⊓ (T.w247121 1 B).v663963 t) = ρ S ⊓ (ρ B).v663963 (w837720 K t)
  w734335 : ∀ {ι κ} [Fintype ι] [Fintype κ], ∀ S ∈ T.C ι, S ≤ T.o.pow ι → ∀ B ∈ T.C κ,
    B ≤ T.o.pow κ →
    ρ (S.w530411 B) = ((ρ S).w530411 (ρ B) : M.Sub (ι ⊕ κ))

section w492778
variable {T : v556251} {K : Type} [Field K] {ι : Type} [Fintype ι]

private def v500975 (l : Lift T K) : T.Sub ι →o l.M.Sub ι where
  toFun S := sSup {X | l.above X ≤ T.w247121 1 S}
  monotone' _ _ h := sSup_le_sSup fun _ hX => hX.trans (sup_le_sup_right h _)

private theorem w518914 (l : Lift T K) {S : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    l.above (v500975 l S) = T.w247121 1 S := by
  obtain ⟨X, hX⟩ := (l.range (T.w247121 1 S)).2 ⟨w365692 hS, le_sup_right, w843891 ho⟩
  have e : sSup {Y | l.above Y ≤ T.w247121 1 S} = X :=
    le_antisymm (sSup_le fun Y hY => l.above.le_iff_le.1 ((show l.above Y ≤ _ from hY).trans hX.ge))
      (le_sSup hX.le)
  exact (congrArg l.above e).trans hX
private def w538847 (l : Lift T K) : T.w507421 K where
  M := l.M
  mass := l.v296260
  ρ := v500975 l
  surj B := ⟨l.above B, l.v509008 B, l.w665029 B,
    l.above.injective ((w518914 l (l.v509008 B) (l.w665029 B)).trans (w373628 (l.w671802 B)))⟩
  w640717 S hS ho := by rw [l.w553964, w518914 l hS ho, v857391, w247121, T.w899563, v857391]
  w262822 S hS ho := l.above.injective <| by
    rw [w518914 l (w365692 hS) (w843891 ho), w518914 l hS ho]
    exact w373628 le_sup_right
  w195692 {ι} _ S hS ho S' hS' ho' := l.above.injective <| by
    rw [w518914 l ((T.C ι).sup_mem hS hS') (sup_le ho ho'), l.w819697, w518914 l hS ho,
      w518914 l hS' ho']
    exact sup_sup_distrib_right _ _ _
  w271187 t S hS ho := l.above.injective <| by
    rw [w518914 l (T.w944867 t S hS) (w112036 t ho), l.map, w518914 l hS ho, w247121, w247121,
      v747052.Sub.v732127,
      sup_assoc, sup_eq_right.2 (w875723 t)]
  w251906 t S hS ho B hB ho' := l.above.injective <| by
    rw [w518914 l (T.w088030 t _ (w365692 hS) _ (w365692 hB)) (inf_le_of_left_le (w843891 ho)),
      l.w754683, l.comap, w518914 l hS ho, w518914 l hB ho', ← inf_assoc,
      inf_eq_left.2 (inf_le_of_left_le (w843891 ho))]
    exact w373628 (le_inf le_sup_right (v747052.Sub.w122697.1 ((w875723 t).trans le_sup_right)))
  w734335 S hS ho B hB ho' := l.above.injective <| by
    rw [w518914 l (T.w576429 S hS B hB) (w352853 ho ho'), l.w057568, w518914 l hS ho,
      w518914 l hB ho', w247121, w247121, w247121, v747052.Sub.w264073, ← w489325]
end w492778

theorem w060196 (T : v556251) (h : T.w693797) : Nonempty (T.w507421 ℚ) :=
  (w048025 h).map w538847
theorem w554955 (T : v556251) (P : ℕ) [Fact P.Prime] (h : T.v001542 P) :
    Nonempty (T.w507421 (ZMod P)) :=
  (w209515 P h).map w538847
namespace w507421
variable {T : v556251} {K : Type} [Field K] (r : T.w507421 K) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem w492905 : r.ρ (T.o.pow ι) = ⊤ := by
  obtain ⟨S, -, hS, e⟩ := r.surj (⊤ : r.M.Sub ι)
  exact top_le_iff.1 (e.ge.trans (r.ρ.monotone hS))
theorem w666669 {S S' : T.Sub ι} (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι) : r.M.rel (r.ρ S) (r.ρ S') = T.rel S (T.w247121 1 S') := by
  have e : T.rel (S ⊔ T.w247121 1 S') (low T ι) =
      T.rel S (T.w247121 1 S') + T.rel (T.w247121 1 S') (low T ι) := by
    rw [T.rel_add (B := T.w247121 1 S') le_sup_right le_sup_right, T.w899563]
  have fin := w456856 (sup_le ho (w843891 ho'))
  rw [e, ENNReal.add_ne_top] at fin
  have l1 := r.w640717 _ ((T.C ι).sup_mem hS hS') (sup_le ho ho')
  rw [r.w195692 S hS ho S' hS' ho'] at l1
  rw [w247121] at e fin ⊢
  rw [← ENNReal.toReal_eq_toReal_iff' (w322504.w306537 _ _) fin.1, w322504.w377411,
    w919496.w759258,
    w322504.w230914, w322504.w230914, l1, r.w640717 S' hS' ho', v857391, v857391, ← T.w899563 S',
    ← T.w899563 (S ⊔ S'),
    sup_assoc, e, ENNReal.toReal_add fin.1 fin.2, add_sub_cancel_right]
private theorem w643283 : r.ρ (⊥ : T.Sub ι) = ⊥ := by
  have h := r.w640717 _ (T.bot_mem' ι) bot_le
  rw [w762388.2, w322504.w553964, ENNReal.toReal_eq_zero_iff] at h
  exact le_bot_iff.1 (r.M.strict (h.resolve_right (w322504.w306537 _ _)))
private theorem w413878 (s : Finset κ) (f : κ → T.Sub ι)
    (h : ∀ i, f i ∈ T.C ι ∧ f i ≤ T.o.pow ι) :
    r.ρ (s.sup f) = s.sup (r.ρ ∘ f) ∧ s.sup f ∈ T.C ι ∧ s.sup f ≤ T.o.pow ι := by
  classical
  refine Finset.induction_on s ?_ fun i s _ ih => ?_
  · rw [Finset.sup_empty, Finset.sup_empty]
    exact ⟨r.w643283, T.bot_mem' ι, bot_le⟩
  rw [Finset.sup_insert, Finset.sup_insert, r.w195692 _ (h i).1 (h i).2 _ ih.2.1 ih.2.2, ih.1]
  exact ⟨rfl, (T.C ι).sup_mem (h i).1 ih.2.1, sup_le (h i).2 ih.2.2⟩
theorem w722569 (v : Matrix ι κ ℤ) {V : κ → T.Sub Unit}
    (h : ∀ i, V i ∈ T.C Unit ∧ V i ≤ T.o.pow Unit) :
    r.ρ (v747052.Sub.v814383 v V) = v747052.Sub.v814383 (w837720 K v) fun i => r.ρ (V i) := by
  exact (r.w413878 _ _ fun i => ⟨T.w944867 _ _ (h i).1, w112036 _ (h i).2⟩).1.trans
    (Finset.sup_congr rfl fun i _ => r.w271187 _ _ (h i).1 (h i).2)
section w696799
variable {Γ : Type} [Group Γ] (a : T.w696799 Γ) (g : Γ) {S S' : T.Sub ι}

private theorem w963480 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) : a.app g S ≤ T.o.pow ι :=
  a.o g ι ▸ (a.v171196 g hS w909028).2 ho
private theorem w274847 (hS : S ∈ T.C ι) : a.app g (T.w247121 1 S) = T.w247121 1 (a.app g S) := by
  rw [w247121, w247121, a.sup g S hS _ (T.w647272 1 _ w909028), a.w103770]
private theorem w541852 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) (hS' : S' ∈ T.C ι)
    (ho' : S' ≤ T.o.pow ι)
    (h : r.ρ S ≤ r.ρ S') : r.ρ (a.app g S) ≤ r.ρ (a.app g S') := by
  refine r.M.strict ((r.w666669 (a.mem g S hS) (w963480 a g hS ho) (a.mem g S' hS')
    (w963480 a g hS' ho')).trans
      (T.w644840 (((a.v171196 g hS (w365692 hS')).2 ?_).trans_eq (w274847 a g hS'))))
  exact T.strict ((r.w666669 hS ho hS' ho').symm.trans (r.M.w644840 h))
private def v105279 (B : r.M.Sub ι) : r.M.Sub ι := r.ρ (a.app g (r.surj B).choose)

private theorem w577443 (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) :
    r.v105279 a g (r.ρ S) = r.ρ (a.app g S) := by
  obtain ⟨h0, w116903, e⟩ := (r.surj (r.ρ S)).choose_spec
  exact le_antisymm (r.w541852 a g h0 w116903 hS ho e.le) (r.w541852 a g hS ho h0 w116903 e.ge)
private theorem v477553 : r.v105279 a g (⊤ : r.M.Sub ι) = ⊤ := by
  rw [← r.w492905, r.w577443 a g w909028 le_rfl, a.o]
private theorem v163184 : r.v105279 a g (⊥ : r.M.Sub ι) = ⊥ := by
  rw [← r.w643283, r.w577443 a g (T.bot_mem' ι) bot_le, a.v906890]
private theorem v995282 (X Y : r.M.Sub ι) : r.v105279 a g (X ⊔ Y) = r.v105279 a g X ⊔ r.v105279 a g Y := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨S', hS', ho', rfl⟩ := r.surj Y
  rw [← r.w195692 S hS ho S' hS' ho', r.w577443 a g ((T.C ι).sup_mem hS hS') (sup_le ho ho'),
    r.w577443 a g hS ho, r.w577443 a g hS' ho', a.sup g S hS S' hS',
    r.w195692 _ (a.mem g S hS) (w963480 a g hS ho) _ (a.mem g S' hS') (w963480 a g hS' ho')]
private theorem v224109 (t : Matrix κ ι ℤ) (X : r.M.Sub ι) :
    r.v105279 a g (X.map (w837720 K t)) = (r.v105279 a g X).map (w837720 K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  rw [← r.w271187 t S hS ho, r.w577443 a g (T.w944867 t S hS) (w112036 t ho), r.w577443 a g hS ho,
    a.map g t S hS, r.w271187 t _ (a.mem g S hS) (w963480 a g hS ho)]
private theorem w126909 (t : Matrix κ ι ℤ) (X : r.M.Sub ι) (Y : r.M.Sub κ) :
    r.v105279 a g (X ⊓ Y.v663963 (w837720 K t)) = r.v105279 a g X ⊓ (r.v105279 a g Y).v663963 (w837720 K t) := by
  obtain ⟨S, hS, ho, rfl⟩ := r.surj X
  obtain ⟨B, hB, ho', rfl⟩ := r.surj Y
  rw [← r.w251906 t S hS ho B hB ho',
    r.w577443 a g (T.w088030 t _ (w365692 hS) _ (w365692 hB)) (inf_le_of_left_le (w843891 ho)),
    r.w577443 a g hS ho, r.w577443 a g hB ho', a.w088030 g t _ (w365692 hS) _ (w365692 hB),
    w274847 a g hS, w274847 a g hB,
    r.w251906 t _ (a.mem g S hS) (w963480 a g hS ho) _ (a.mem g B hB) (w963480 a g hB ho')]
private theorem v759385 (X Y : r.M.Sub ι) : r.v105279 a g (X ⊓ Y) = r.v105279 a g X ⊓ r.v105279 a g Y := by
  classical
  have e : w837720 K (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have h := r.w126909 a g 1 X Y
  rwa [e, v747052.Sub.w814341, v747052.Sub.w814341] at h
private theorem w923115 (t : Matrix κ ι ℤ) (Y : r.M.Sub κ) :
    r.v105279 a g (Y.v663963 (w837720 K t)) = (r.v105279 a g Y).v663963 (w837720 K t) := by
  simpa only [top_inf_eq, r.v477553] using r.w126909 a g t ⊤ Y
end w696799

theorem w677320 (hK : Function.Surjective (Int.cast : ℤ → K)) {Γ : Type} [Group Γ]
    (a : T.w696799 Γ) :
    ∃ b : v747052.w696799 Γ r.M.tov747052,
      (∀ g ι [Fintype ι] (B : r.M.Sub ι), w322504.w553964 (M := r.M) ((b.hom g).app ι B) = w322504.w553964 B) ∧
      ∀ g ι [Fintype ι], ∀ S ∈ T.C ι, S ≤ T.o.pow ι →
        (b.hom g).app ι (r.ρ S) = r.ρ (a.app g S) := by
  have lift : ∀ {ι κ} (t : Matrix κ ι K), ∃ t' : Matrix κ ι ℤ, w837720 K t' = t := fun t =>
    ⟨fun i j => (hK (t i j)).choose, Matrix.ext fun i j => (hK (t i j)).choose_spec⟩
  let hom : Γ → r.M.tov747052.Hom r.M.tov747052 := fun g =>
    { app := fun ι _ =>
        { toFun := r.v105279 a g
          map_sup' := r.v995282 a g
          map_inf' := r.v759385 a g
          map_top' := r.v477553 a g
          map_bot' := r.v163184 a g }
      w169061 := fun t X => by
        obtain ⟨t', rfl⟩ := lift t
        exact r.v224109 a g t' X
      w884161 := fun t Y => by
        obtain ⟨t', rfl⟩ := lift t
        exact r.w923115 a g t' Y }
  refine ⟨⟨hom, fun ι _ B => ?_, fun g h ι _ B => ?_⟩, fun g ι _ B => ?_,
    fun g ι _ S hS ho => r.w577443 a g hS ho⟩
  · obtain ⟨S, hS, ho, rfl⟩ := r.surj B
    exact (r.w577443 a 1 hS ho).trans (congrArg r.ρ (a.one S hS))
  · obtain ⟨S, hS, ho, rfl⟩ := r.surj B
    show r.v105279 a (g * h) (r.ρ S) = r.v105279 a g (r.v105279 a h (r.ρ S))
    rw [r.w577443 a _ hS ho, r.w577443 a h hS ho, r.w577443 a g (a.mem h S hS) (w963480 a h hS ho),
      a.mul g h S hS]
  · obtain ⟨S, hS, ho, rfl⟩ := r.surj B
    show w322504.w553964 (r.v105279 a g (r.ρ S)) = _
    rw [r.w577443 a g hS ho, r.w640717 _ (a.mem g S hS) (w963480 a g hS ho), r.w640717 S hS ho, v857391, v857391,
      ← a.rel g S hS _ (T.w647272 1 _ w909028), a.w103770]
end w507421
end v556251

end w357961
