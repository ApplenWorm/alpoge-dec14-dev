module
public import P.M70818
public import P.M42796
public import P.M87564
public import P.M32419
public import P.M31066
public import P.M23836
public import P.M72875
public import P.M01722

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w467527 (w : w178017 L) {q : ℕ} [NeZero q] {β : L ≃ₐ[ℚ] L} {X : w131897 → w778835 w.D q} (hX : w369767 X)
    {Δ : Type} {Z : w131897 → Δ} (hXZ : Indep X Z) (w568087 : Δ → 𝓞 L) {b : ℝ}
    (hκ : ∀ c, (Fintype.card w.D : ℝ) * (w154501 (w.v072991 β) (w568087 c) : ℝ) ≤ b) {P : Nat.Primes} (hP : P ∈ w.w467740)
    (n : ℕ) [NeZero ((P : ℕ) ^ n)] :
    ∃ E : w131897 → ZMod ((P : ℕ) ^ n), w369767 E ∧ Indep E Z ∧
      v780494 (fun o => E o ≠ w.w293067 P n (w.w623945 β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q ∧
      v780494 (fun o => E o + w.w293067 P n (w568087 (Z o)) ≠ w.w293067 P n (w.w623945 β (w.w425505 β X (w568087 ∘ Z)) o)) ≤
        (((P : ℕ) ^ n : ℕ) : ℝ) / q + b / q := by
  obtain ⟨E₀, w636585⟩ := w178017.w104564 w hP (n := n) (β := β) hX
  obtain ⟨E, w904687, w952469, w455779⟩ := w181844.w477446 (V := fun o => w.w293067 P n (w.w623945 β X o)) hXZ
    (fun ω ω' h => by simp only [w178017.w623945, h]) w636585.1
  have w478534 : Indep E Z := v724198.w838602 (Y := E) w952469 (fun ω ω' h => congrArg Prod.fst h)
  have hE : v780494 (fun o => E o ≠ w.w293067 P n (w.w623945 β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q := le_trans w455779 w636585.2
  refine ⟨E, w904687, w478534, hE, ?_⟩
  obtain ⟨w737203⟩ : Nonempty w131897 := inferInstance
  have hd : (0 : ℝ) < Fintype.card w.D := by exact_mod_cast w.v598649
  have hb : 0 ≤ b := le_trans (by positivity) (hκ (Z w737203))
  have hB : ∀ o, w154501 (w.v072991 β) ((w568087 ∘ Z) o) ≤ ⌊b / Fintype.card w.D⌋₊ := fun o =>
    Nat.le_floor (by rw [le_div_iff₀ hd, mul_comm]; exact hκ (Z o))
  have w600512 : (Fintype.card w.D : ℝ) * (⌊b / Fintype.card w.D⌋₊ : ℕ) ≤ b := by
    have h1 := Nat.floor_le (div_nonneg hb hd.le)
    calc (Fintype.card w.D : ℝ) * (⌊b / Fintype.card w.D⌋₊ : ℕ) ≤ Fintype.card w.D * (b / Fintype.card w.D) :=
          mul_le_mul_of_nonneg_left h1 hd.le
      _ = b := by field_simp
  have hw := w155340 (w.v072991 β) hX (t := w568087 ∘ Z)
    (v724198.w667195 (Y := w568087 ∘ Z) hXZ (fun ω ω' h => by simp only [Function.comp_apply, h])) hB
  have hw' := le_trans hw (div_le_div_of_nonneg_right w600512 (Nat.cast_nonneg q))
  refine le_trans (v724198.w268309 (B := fun o => E o ≠ w.w293067 P n (w.w623945 β X o))
    (C := fun o => w136914 (w.v072991 β) (w251105 (w.v072991 β) (X o) ((w568087 ∘ Z) o)) ≠ w136914 (w.v072991 β) (X o) + (w568087 ∘ Z) o) ?_)
    (add_le_add hE hw')
  intro o hB' hC hA
  apply hA
  push_neg at hB' hC
  simp only [w178017.w623945, w178017.w425505, Function.comp_apply] at hB' hC ⊢
  rw [hC, hB']
  simp only [w.w191849 hP, map_add]

theorem w256455 (w : w178017 L) {q q' : ℕ} [NeZero q] [NeZero q'] {β : L ≃ₐ[ℚ] L}
    {X : w131897 → w778835 w.D q} {Y' : w131897 → w778835 w.D q'} (hXY : w369767 (v908891 X Y')) {P : Nat.Primes} (hP : P ∈ w.w467740)
    (n : ℕ) [NeZero ((P : ℕ) ^ n)] :
    ∃ E w614549 : w131897 → ZMod ((P : ℕ) ^ n), w369767 (v908891 E w614549) ∧
      v780494 (fun o => E o ≠ w.w293067 P n (w.w623945 β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q ∧
      v780494 (fun o => w614549 o ≠ w.w293067 P n (w.w623945 β Y' o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q' ∧
      v780494 (fun o => E o + w614549 o ≠ w.w293067 P n (w.w623945 β (w.w425505 β X (w.w623945 β Y')) o)) ≤
        (((P : ℕ) ^ n : ℕ) : ℝ) / q + (((P : ℕ) ^ n : ℕ) : ℝ) / q' + (Fintype.card w.D : ℝ) * q' / q := by
  obtain ⟨hX, hY, w001648⟩ := w250976.1 hXY
  obtain ⟨F₀, hF₀⟩ := w178017.w104564 w hP (n := n) (β := β) hY
  obtain ⟨w614549, w532379, w290780, w367906⟩ := w181844.w477446 (V := fun o => w.w293067 P n (w.w623945 β Y' o))
    w001648.symm (fun ω ω' h => by simp only [w178017.w623945, h]) hF₀.1
  obtain ⟨E₀, w636585⟩ := w178017.w104564 w hP (n := n) (β := β) hX
  obtain ⟨E, w904687, w952469, w455779⟩ := w181844.w477446 (V := fun o => w.w293067 P n (w.w623945 β X o))
    w290780.symm (fun ω ω' h => by simp only [w178017.w623945, h]) w636585.1
  have hind : Indep E w614549 :=
    v724198.w667195 (Y := w614549) (v724198.w838602 (Y := E) w952469 (fun ω ω' h => congrArg Prod.fst h))
      (fun ω ω' h => congrArg Prod.fst h)
  have hE : v780494 (fun o => E o ≠ w.w293067 P n (w.w623945 β X o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q := le_trans w455779 w636585.2
  have w676859 : v780494 (fun o => w614549 o ≠ w.w293067 P n (w.w623945 β Y' o)) ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q' :=
    le_trans w367906 hF₀.2
  refine ⟨E, w614549, w250976.2 ⟨w904687, w532379, hind⟩, hE, w676859, ?_⟩
  have hw := w155340 (w.v072991 β) hX (t := w.w623945 β Y')
    (v724198.w667195 (Y := w.w623945 β Y') w001648 (fun ω ω' h => by simp only [w178017.w623945, h]))
    (B := q') (fun o => w.w090722 β (Y' o))
  have h2 : v780494 (fun o => w614549 o ≠ w.w293067 P n (w.w623945 β Y' o) ∨
      w136914 (w.v072991 β) (w251105 (w.v072991 β) (X o) (w.w623945 β Y' o)) ≠ w136914 (w.v072991 β) (X o) + w.w623945 β Y' o) ≤
      (((P : ℕ) ^ n : ℕ) : ℝ) / q' + (Fintype.card w.D : ℝ) * q' / q :=
    le_trans (v724198.w268309 (fun o h1 h2 h => h.elim h1 h2)) (add_le_add w676859 hw)
  refine le_trans (v724198.w268309 (B := fun o => E o ≠ w.w293067 P n (w.w623945 β X o))
    (C := fun o => w614549 o ≠ w.w293067 P n (w.w623945 β Y' o) ∨
      w136914 (w.v072991 β) (w251105 (w.v072991 β) (X o) (w.w623945 β Y' o)) ≠ w136914 (w.v072991 β) (X o) + w.w623945 β Y' o) ?_) ?_
  · intro o hB hC hA
    apply hA
    push_neg at hB hC
    simp only [w178017.w623945, w178017.w425505] at hB hC ⊢
    rw [hC.2, hB, hC.1]
    simp only [w.w191849 hP, map_add]
  · linarith

end w883580.Field.v690086
