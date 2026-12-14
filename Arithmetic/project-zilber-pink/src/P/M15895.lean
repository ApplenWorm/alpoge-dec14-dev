module
public import P.M87540
public import P.M90421

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace w883580.Field.v690086.w993584.w150658
open w357961 w357961.w080701 w357961.w080701.w063112 w903466 w883580.Field w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w665376 {w : w178017 L} {c₂ cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : w446630 w c₂ cF sc g w465045 σ p κ) (hΓ : 1 < K.Γ) {N : ℕ} [NeZero N]
    (hN : K.v886155 N) {X : w131897 → w778835 w.D N} (hX : w369767 X) :
    ∃ (m : ℕ) (R : w131897 → Fin m), w369767 R ∧ Indep (w487558 p X) R ∧
      Setoid.ker (v908891 (w487558 p X) R) = Setoid.ker X ∧ (m : ℝ) ≤ (N : ℝ) ^ Fintype.card w.D := by
  classical
  have hPN : (p.1.P : ℕ) ∣ N := by
    obtain ⟨k, hk⟩ := K.w329261
    have w532320 : k ≠ 0 := by
      rintro rfl
      rw [hk, pow_zero] at hΓ
      exact lt_irrefl _ hΓ
    have h1 : (p.1.P : ℕ) ∣ K.Γ := by
      rw [hk]
      exact dvd_pow_self _ w532320
    exact h1.trans ((dvd_pow_self _ two_ne_zero).trans hN.2.1)
  let φ : w778835 w.D N →+ w637941 p.1.P :=
    { toFun := fun x => ∑ c, ZMod.castHom hPN (w637941 p.1.P) (x c) * p.1.ι (w.v072991 1 c)
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib] }
  have hcap : ∀ o, w487558 p X o = φ (X o) := by
    intro o
    simp only [w487558, w178017.w623945, w136914, map_sum, zsmul_eq_mul, Int.cast_natCast, φ,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZMod.castHom_apply, ZMod.cast_eq_val, map_mul, map_natCast]
  let f : w778835 w.D N →+ φ.range := φ.rangeRestrict
  let E : w131897 → φ.range := fun o => f (X o)
  have hE : w369767 E := hX.comp (w904530 f φ.rangeRestrict_surjective)
  have w273405 : ∀ o, w487558 p X o = (E o : w637941 p.1.P) := fun o => hcap o
  have w107990 : 0 < Fintype.card (w778835 w.D N) := Fintype.card_pos_iff.2 ⟨X (Classical.arbitrary w131897)⟩
  have w072802 : 0 < Fintype.card φ.range := Fintype.card_pos_iff.2 ⟨E (Classical.arbitrary w131897)⟩
  have w423081 : ∀ d, Fintype.card {a // f a = d} * Fintype.card φ.range = Fintype.card (w778835 w.D N) := by
    intro d
    have h1 : v780494 (fun ω => E ω = d) = 1 / Fintype.card φ.range := hE.2 d
    rw [w134808 hX (fun a => f a = d), w932335.v780494] at h1
    rw [Fintype.card_subtype]
    have w542817 : (0 : ℝ) < Fintype.card (w778835 w.D N) := by exact_mod_cast w107990
    have w939362 : (0 : ℝ) < Fintype.card φ.range := by exact_mod_cast w072802
    rw [div_eq_div_iff w542817.ne' w939362.ne', one_mul] at h1
    norm_cast at h1
    convert h1 using 3
    ext a
    simp only [Finset.mem_filter]
  set m := Fintype.card (w778835 w.D N) / Fintype.card φ.range with w358442
  have hm : ∀ d, Fintype.card {a // f a = d} = m := fun d => Nat.eq_div_of_mul_eq_left w072802.ne' (w423081 d)
  let e : ∀ d, {a // f a = d} ≃ Fin m := fun d => Fintype.equivFinOfCardEq (hm d)
  let Φ : w778835 w.D N ≃ φ.range × Fin m :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaEquivProd _ (Fin m)))
  have hΦ : ∀ a, (Φ a).1 = f a := fun a => rfl
  set R : w131897 → Fin m := fun ω => (Φ (X ω)).2 with w726349
  have hp : v908891 E R = fun ω => Φ (X ω) := by
    funext ω
    exact Prod.ext (hΦ (X ω)).symm rfl
  have hu : w369767 (v908891 E R) := by
    rw [hp]
    exact w063112.w523873 hX Φ
  obtain ⟨-, hR, w120792⟩ := w250976.1 hu
  refine ⟨m, R, hR, ?_, ?_, ?_⟩
  · refine w120792.mono ?_ (w656511 R)
    intro ω ω' h
    rw [w273405, w273405, h]
  · ext ω ω'
    rw [Setoid.ker_def, Setoid.ker_def]
    constructor
    · intro h
      simp only [v908891, Prod.mk.injEq] at h
      apply Φ.injective
      refine Prod.ext ?_ h.2
      rw [hΦ, hΦ]
      apply Subtype.ext
      have := h.1
      rw [w273405, w273405] at this
      exact this
    · intro h
      simp only [v908891, Prod.mk.injEq]
      exact ⟨by rw [w273405, w273405]; simp only [E, h], by simp only [w726349, h]⟩
  · have h1 : m ≤ Fintype.card (w778835 w.D N) := Nat.div_le_self _ _
    have h2 : Fintype.card (w778835 w.D N) = N ^ Fintype.card w.D := by
      rw [Fintype.card_fun, ZMod.card]
    rw [h2] at h1
    exact_mod_cast h1

end w883580.Field.v690086.w993584.w150658
