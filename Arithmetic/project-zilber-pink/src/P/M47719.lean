module
public import P.M73993
public import P.M48199

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w177933 (w : w178017 L) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → w131897 → w778835 w.D (q α)} (hX : w369767 fun o α => X α o) {P : Nat.Primes} (hP : P ∈ w.w467740)
    {n : ℕ} [NeZero ((P : ℕ) ^ n)] (hm : ∀ α, (P : ℕ) ^ n ≤ q α) :
    ∃ E : σ → w131897 → ZMod ((P : ℕ) ^ n), w369767 (fun o α => E α o) ∧
      ∀ α, v780494 (fun o => E α o ≠ w.w293067 P n (w.w623945 β (X α) o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := by
  have w512847 : Loc (fun _ : w131897 => ()) := ⟨∅, fun _ _ _ => rfl⟩
  have hind : Indep (fun o α => X α o) (fun _ : w131897 => ()) := by
    refine ⟨hX.1, w512847, fun c z => ?_⟩
    cases z
    simp [v780494]
  obtain ⟨Θ, _, _, _, E, Q, dec, -, w554030, w089491, -, hpr⟩ := w327327 w (β := β) hX w512847 hind hP hm
  refine ⟨E, ?_, fun α => ?_⟩
  · have w766263 : v527728 (fun (x : (α : σ) → ZMod ((P : ℕ) ^ n) × Θ α) (α : σ) => (x α).1) := by
      intro c
      have e : {x : (α : σ) → ZMod ((P : ℕ) ^ n) × Θ α // (fun α => (x α).1) = c} ≃ ((α : σ) → Θ α) :=
        { toFun := fun x α => (x.1 α).2
          invFun := fun b => ⟨fun α => (c α, b α), rfl⟩
          left_inv := fun x => by
            obtain ⟨x, hx⟩ := x
            subst hx
            rfl
          right_inv := fun b => rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_pi, Fintype.card_pi,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun α _ => ?_
      rw [Fintype.card_prod, mul_comm]
    exact w089491.comp w766263
  · refine le_trans ?_ (hpr α)
    unfold v780494
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro o ho
    simp only [Set.mem_setOf_eq] at ho ⊢
    intro heq
    apply ho
    show E α o = w.w293067 P n (w136914 (w.v072991 β) (X α o))
    rw [heq, w554030]

theorem w178017.w210545 (w : w178017 L) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
    {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, w849085 n (A α)) (hB : ∀ α, w849085 n (B α))
    {E : σ → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 fun o α => E α o) :
    dist (w.v886128.v896483 P n A E) (w.v886128.v896483 P n B E) ^ 2 = ∑ α, Cone.w521941 (P : ℕ) n (A α) (B α) := by
  exact w.v886128.w210545 hP hA hB hE

end w883580.Field.v690086
