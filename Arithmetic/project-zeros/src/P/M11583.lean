module

public import P.M98452
public import P.M98193
public import P.M78862

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w567369
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w357961.w080701.w063112 w357961.w080701.v724198

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w565813 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    {Ω v : ℕ} [NeZero Ω] [NeZero v] {X : w131897 → w778835 w.D (Ω * v)} (hX : w369767 X) (hm : (P : ℕ) ^ n ≤ Ω) :
    ∃ E : Unit × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n),
      w.w356504 P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / Ω) E (fun _ => w.w623945 1 X) ∧
        Indep (fun o i => E i o) fun o => (w416953 w.D Ω v (X o)).2 := by
  letI : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨hU, -, hUV⟩ := w666749 hX
  have w455506 : Loc fun o => (w416953 w.D Ω v (X o)).2 := hUV.2.1
  obtain ⟨E', w745764, w605691⟩ := w883580.Field.v690086.w564933.w632481 w hP n hm hU w455506 hUV
  let g : (w.D → Fin v) → (Unit × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) := fun k i =>
    w.w293067 P n (i.2 • ∑ c, (((Ω * (k c).val : ℕ) : ℤ)) • w.v072991 1 c)
  obtain ⟨w845739, w128469⟩ := Indep.w381272 w745764.1 w605691 fun k => Equiv.addRight (g k)
  refine ⟨fun i o => E' i o + g ((w416953 w.D Ω v (X o)).2) i, ⟨w845739, fun α τ' => ?_⟩, w128469⟩
  refine le_trans (w344807 ?_) (w745764.2 α τ')
  intro o w713276 heq
  apply w713276
  show E' (α, τ') o + g ((w416953 w.D Ω v (X o)).2) (α, τ') = w.w293067 P n (τ' • w136914 (w.v072991 1) (X o))
  rw [heq, w907262 (w.v072991 1) (X o), smul_add, map_add]

end w920300.v476373.w567369
