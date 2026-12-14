module
public import P.M65123
import P.M42796
import P.M11481
import P.M17797

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w357961.w080701.w063112 w903466 w883580.Field

namespace w991146

theorem w076045 {a b l l' : ℕ} (h : l ≠ l') : v558972 a l ≠ v558972 b l' := by
  intro e
  have := congrArg Prod.snd e
  simp [v558972] at this
  exact h this

def w881442 (Y M : ℕ) : w131897 → ZMod Y × ZMod M × ZMod M := v908891 (v724479 Y 0) (v908891 (v724479 M 1) (v724479 M 2))

theorem w599473 (Y M : ℕ) : Loc (w881442 Y M) :=
  Loc.v908891 ⟨_, v724198.w542097 Y 0⟩ (Loc.v908891 ⟨_, v724198.w542097 M 1⟩ ⟨_, v724198.w542097 M 2⟩)

theorem w543922 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L) {Y N' : ℕ}
    (hY : 2 ≤ Y) (hN : 2 ≤ N') : 2 ≤ w.w116540 Y N' := by
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card w.D = k + 1 := ⟨Fintype.card w.D - 1, by have := w.v598649; omega⟩
  unfold w178017.w116540
  rw [hk, pow_succ, mul_comm ((Y * N') ^ k) (Y * N'), mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < Y)]
  have : 1 ≤ (Y * N') ^ k := Nat.one_le_pow _ _ (by positivity)
  nlinarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {ω : v052466} {Y : ℕ} {ζ : ℝ}

theorem w370985 (T : w.w874671 ω Y ζ) (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    w704569 (T.U β N') (w881442 Y (w.w116540 Y N')) := by
  intro o o' h
  have h0 : v724479 Y 0 o = v724479 Y 0 o' := congrArg Prod.fst h
  have h1 : v724479 (w.w116540 Y N') 1 o = v724479 (w.w116540 Y N') 1 o' := congrArg (fun x => x.2.1) h
  simp only [w178017.w874671.U, w178017.w874671.w365126, w178017.w623945, h0, h1]

theorem w633496 (T : w.w874671 ω Y ζ) (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] :
    w704569 (T.U' β N') (w881442 Y (w.w116540 Y N')) := by
  intro o o' h
  have h0 : v724479 Y 0 o = v724479 Y 0 o' := congrArg Prod.fst h
  have h2 : v724479 (w.w116540 Y N') 2 o = v724479 (w.w116540 Y N') 2 o' := congrArg (fun x => x.2.2) h
  simp only [w178017.w874671.U', w178017.w874671.w246095, w178017.w623945, h0, h2]

theorem w384872 (T : w.w874671 ω Y ζ) (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) :
    w704569 (T.v080436 β N' l) (w881442 Y (w.w116540 Y N')) := by
  intro o o' h
  have hU := w370985 T β N' o o' h
  have hU' := w633496 T β N' o o' h
  have w082042 : T.w249891 β N' o = T.w249891 β N' o' := by
    unfold w178017.w874671.w249891
    rw [hU, hU']
  simp only [w178017.w874671.v080436, w178017.w874671.w174256, hU, hU', w082042]

end w991146

end w883580.Field.v690086
