module

public import P.M79979
public import P.M19182
public import P.M87564

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w273651
open w357961 w357961.w080701 w903466 w883580 w883580.Field w920300.v476373.w031335

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w883580.Field.v690086.w178017 L)

theorem w953967 {P : Nat.Primes} (hP : P ∈ w.w467740) (n : ℕ) {q q' : ℕ} [NeZero q] [NeZero q'] (Q : ℕ)
    (hPQ : (P : ℕ) ^ n ≤ Q) (hQ : Q ≤ q) (hQ' : Q ≤ q') {X : w131897 → w778835 w.D q} {Y : w131897 → w778835 w.D q'}
    (hXY : w369767 (v908891 X Y)) :
    ∃ E : Fin 2 × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n),
      w.w356504 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q) E ![w.w623945 1 X, w.w623945 1 Y] := by
  classical
  let w814766 : Fin 2 → ℕ := ![q, q']
  haveI : ∀ α, NeZero (w814766 α) := fun α => by
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · exact ‹NeZero q›
    · exact ‹NeZero q'›
  let e := (piFinTwoEquiv fun α => w778835 w.D (w814766 α)).symm
  let w946805 : ∀ α, w131897 → w778835 w.D (w814766 α) := fun α o => e (X o, Y o) α
  have w636690 : w369767 fun o α => w946805 α o := w357961.w080701.w063112.w523873 hXY e
  have hQf : ∀ α, Q ≤ w814766 α := fun α => by
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · exact hQ
    · exact hQ'
  obtain ⟨E, hE⟩ := w.w715382 hP n (ν := Fin 2) (q := w814766) Q hPQ hQf w946805 w636690
  refine ⟨E, ?_⟩
  have hV : (fun α => w.w623945 1 (w946805 α)) = ![w.w623945 1 X, w.w623945 1 Y] := by
    funext α
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · rfl
    · rfl
  rw [← hV]
  exact hE

theorem w515137 {P : Nat.Primes} (hP : P ∈ w.w467740) {n : ℕ} {ε δ : ℝ}
    {E : Fin 2 × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)} {V W V' : w131897 → 𝓞 L}
    (hE : w.w356504 P n ε E ![V, W]) (s : 𝓞 L) (hs : s = 1 ∨ s = -1)
    (h : v780494 (fun o => V' o ≠ V o + s * W o) ≤ δ) :
    w.w356504 P n (δ + 2 * ε) (w292614 (w.w293067 P n s) E) ![V', W] := by
  classical
  unfold w883580.Field.v690086.w178017.w356504 at hE ⊢
  obtain ⟨hU, hpr⟩ := hE
  have hε : 0 ≤ ε := le_trans measureReal_nonneg (hpr 0 1)
  have hδ : 0 ≤ δ := le_trans measureReal_nonneg h
  refine ⟨?_, fun α τ' => ?_⟩
  · let F : ZMod ((P : ℕ) ^ n) → (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →
        (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      fun σ e i => if i.1 = 0 then e i + σ * e (1, i.2) else e i
    have hF : ∀ σ e, F (-σ) (F σ e) = e := by
      intro σ e
      funext i
      by_cases hi : i.1 = 0
      · simp only [F, hi, if_true, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
        ring
      · simp only [F, hi, if_false]
    let eqv : (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃ (Fin 2 × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := F (w.w293067 P n s)
        invFun := F (-w.w293067 P n s)
        left_inv := hF _
        right_inv := fun e => by simpa using hF (-w.w293067 P n s) e }
    have hU' : w369767 (fun o i => E i o) := by convert hU
    convert w357961.w080701.w063112.w523873 hU' eqv
    rfl
  · have w925897 : τ' • s = s := by
      rcases hs with rfl | rfl
      · exact smul_one τ'
      · rw [smul_neg, smul_one]
    obtain rfl | rfl : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    · have h0 := hpr 0 τ'
      have h1 := hpr 1 τ'
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1 ⊢
      have hsub : {o | w292614 (w.w293067 P n s) E (0, τ') o ≠ w.w293067 P n (τ' • V' o)} ⊆
          ({o | E (0, τ') o ≠ w.w293067 P n (τ' • V o)} ∪ {o | E (1, τ') o ≠ w.w293067 P n (τ' • W o)}) ∪
            {o | V' o ≠ V o + s * W o} := by
        intro o ho
        by_contra hn
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hn
        apply ho
        obtain ⟨⟨e0, e1⟩, w951878⟩ := hn
        simp only [w292614, if_true]
        rw [e0, e1, w951878, smul_add, smul_mul', w925897, map_add, w.w305434 hP]
      calc v780494 (fun o => w292614 (w.w293067 P n s) E (0, τ') o ≠ w.w293067 P n (τ' • V' o))
          ≤ w682678.real (({o | E (0, τ') o ≠ w.w293067 P n (τ' • V o)} ∪
              {o | E (1, τ') o ≠ w.w293067 P n (τ' • W o)}) ∪ {o | V' o ≠ V o + s * W o}) :=
            measureReal_mono hsub
        _ ≤ (ε + ε) + δ := by
            refine (measureReal_union_le _ _).trans (add_le_add ?_ h)
            exact (measureReal_union_le _ _).trans (add_le_add h0 h1)
        _ = δ + 2 * ε := by ring
    · have h1 := hpr 1 τ'
      simp only [Matrix.cons_val_one, Matrix.head_cons] at h1 ⊢
      have w800729 : ∀ o, w292614 (w.w293067 P n s) E (1, τ') o = E (1, τ') o := fun o => by
        simp only [w292614, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
      simp only [w800729]
      linarith

end w920300.v476373.w273651
