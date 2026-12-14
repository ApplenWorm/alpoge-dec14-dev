module
public import P.M91243
public import P.M59638
public import P.M52545
public import P.M03106
public import P.M47067
public import P.M74183
public import P.M67268
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w198344.w758188
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w851277 (w : w178017 L) (p : v921748 L) {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν]
    [DecidableEq ν] {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] (X : ∀ γ, w131897 → w778835 w.D (w340002 γ))
    (hX : w369767 (fun o γ => X γ o)) (pos : κ → ν) (hpos : Function.Injective pos) (t : κ → ℝ≥0)
    (ht : ∀ α, t α ≤ 1) :
    w225675 (w233149 w p X pos t) ^ 2 ≤ Fintype.card κ * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) := by
  classical
  let r : (∀ γ, w778835 w.D (w340002 γ)) →+ (∀ α : κ, w778835 w.D (w340002 (pos α))) :=
    { toFun := fun y α => y (pos α)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hr : Function.Surjective r := by
    intro z
    refine ⟨fun γ => if h : ∃ α, pos α = γ then h.choose_spec ▸ z h.choose else 0, ?_⟩
    funext α
    have key : ∀ β (e : pos β = pos α), (e ▸ z β : w778835 w.D (w340002 (pos α))) = z α := by
      intro β e
      obtain rfl := hpos e
      rfl
    show (if h : ∃ β, pos β = pos α then h.choose_spec ▸ z h.choose else 0) = z α
    rw [dif_pos ⟨α, rfl⟩]
    exact key _ _
  have hU : w369767 fun o (α : κ) => X (pos α) o := hX.comp (w904530 r hr)
  have hI : w380137 fun α => X (pos α) := (w834876.mp hU).2
  have hC : w380137 fun α => w487558 p (X (pos α)) :=
    w908958 hI (fun _ x => p.1.ι (w136914 (w.v072991 1) x))
  have hKP : ∃ a : w637941 p.1.P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (w637941 p.1.P))
    exact ⟨a, fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
  have hsq : w225675 (w233149 w p X pos t) ^ 2 = ∑ α, (t α : ℝ) * t α * H (w487558 p (X (pos α))) := by
    rw [← w206583]
    exact w366109 (w.A.res p.1.P) hKP hC hC.1 t t
  have w713276 : RingHom.ker p.1.ι ≠ ⊥ := by
    intro h0
    have hm := w575112 p.1.ι
    rw [h0, Ideal.mem_bot] at hm
    exact (Nat.cast_ne_zero (R := 𝓞 L)).2 p.1.P.2.ne_zero hm
  have : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) := Ideal.finiteQuotientOfFreeOfNeBot _ w713276
  let _ : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofFinite _
  set q : ℝ := Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) with hq
  have hH : ∀ α, H (w487558 p (X (pos α))) ≤ q := by
    intro α
    let Y : w131897 → 𝓞 L ⧸ RingHom.ker p.1.ι := fun o => Ideal.Quotient.mk _ (w136914 (w.v072991 1) (X (pos α) o))
    have hY : Loc Y := (hI.1 α).comp (fun x => Ideal.Quotient.mk (RingHom.ker p.1.ι) (w136914 (w.v072991 1) x))
    have w990265 : w704569 (w487558 p (X (pos α))) Y := by
      intro o o' e
      have e' := Ideal.Quotient.eq.mp e
      exact (RingHom.sub_mem_ker_iff p.1.ι).mp e'
    rw [hq, Nat.card_eq_fintype_card]
    exact (w899499 hY w990265).trans (w883580.w340130 hY)
  rw [hsq, show (Fintype.card κ : ℝ) * q = ∑ _α : κ, q by simp]
  refine Finset.sum_le_sum fun α _ => ?_
  have h0 : 0 ≤ H (w487558 p (X (pos α))) := w763856 _
  have w846707 : (0 : ℝ) ≤ t α := (t α).2
  have w038255 : (t α : ℝ) ≤ 1 := by exact_mod_cast ht α
  have w654578 : (t α : ℝ) * t α ≤ 1 := by nlinarith
  calc (t α : ℝ) * t α * H (w487558 p (X (pos α))) ≤ 1 * H (w487558 p (X (pos α))) :=
        mul_le_mul_of_nonneg_right w654578 h0
    _ ≤ q := by rw [one_mul]; exact hH α

end w883580.Field.v690086.w993584.w198344.w758188
