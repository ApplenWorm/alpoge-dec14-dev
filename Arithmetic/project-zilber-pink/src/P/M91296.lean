module
public import P.M70160
public import P.M95510
public import P.M58307
public import P.M83414

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

namespace w588881
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w232467 {w : w178017 L} {P : Nat.Primes} (hP : P ∈ w.w467740) (n : ℕ) (a : 𝓞 L) :
    w.w293067 P n a = w.w834790 P hP n a := by
  unfold w178017.w293067
  rw [dif_pos hP]
  rfl

theorem w961513 {σ : Type} [Fintype σ] [DecidableEq σ] {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hab : ∀ P ∈ ω.S, a P = b P) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {B B' e e' : ℝ} (hB : B ≤ B') (he : e ≤ e') (h : w.v753664 ω S n a β q B e) :
    w.v753664 ω S n b β q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, w029106, hfe, hf⟩ := h X hX
  refine ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, w029106, hfe.trans he, fun P hP E hE => ?_⟩
  rw [← hab P hP]
  exact hf P hP E hE

theorem w108609 (w : w178017 L) (q₁ w073512 : ℕ) [NeZero q₁] [NeZero w073512] :
    ∃ (X : w131897 → w778835 w.D q₁) (Y : w131897 → w778835 w.D w073512), w369767 (v908891 X Y) ∧ Loc (v908891 X Y) := by
  exact w381464 (D := w.D) q₁ w073512

theorem w418397 {w : w178017 L} {β : L ≃ₐ[ℚ] L} {q₁ w073512 : ℕ} [NeZero q₁] [NeZero w073512] {X : w131897 → w778835 w.D q₁}
    {Y : w131897 → w778835 w.D w073512} (h : w369767 (v908891 X Y)) (k : ℤ) :
    w369767 (w.w425505 β X fun o => (k : 𝓞 L) * w.w623945 β Y o) := by
  exact w337875 (w.v072991 β) h (k : 𝓞 L)

theorem w677651 {w : w178017 L} {β : L ≃ₐ[ℚ] L} {q₁ w073512 : ℕ} {X : w131897 → w778835 w.D q₁} {Y : w131897 → w778835 w.D w073512}
    (h : Loc (v908891 X Y)) (k : ℤ) : Loc (w.w623945 β (w.w425505 β X fun o => (k : 𝓞 L) * w.w623945 β Y o)) := by
  exact w277766 (w.v072991 β) h (k : 𝓞 L)

theorem w806608 {w : w178017 L} {β : L ≃ₐ[ℚ] L} {q₁ w073512 : ℕ} [NeZero q₁] [NeZero w073512] {X : w131897 → w778835 w.D q₁}
    {Y : w131897 → w778835 w.D w073512} (hXY : w369767 (v908891 X Y)) {P : Nat.Primes} (hP : P ∈ w.w467740) {n : ℕ}
    [NeZero ((P : ℕ) ^ n)] {E₆ E' : w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 (v908891 E₆ E')) {τ : ℝ}
    (hτ : v780494 (fun ω => E₆ ω ≠ w.w293067 P n (w.w623945 β (w.w425505 β X fun o => 6 * w.w623945 β Y o) ω)) +
      v780494 (fun ω => E' ω ≠ w.w293067 P n (w.w623945 β Y ω)) + 12 * Fintype.card w.D * (w073512 : ℝ) / q₁ ≤ τ)
    (v : ℕ) (w573381 : v ≤ 6) :
    w.w098394 P n τ (fun (_ : Unit) ω => E₆ ω - ((6 - v : ℕ) : ZMod ((P : ℕ) ^ n)) * E' ω)
      (fun _ => w.w623945 β (w.w425505 β X fun o => ((v : ℤ) : 𝓞 L) * w.w623945 β Y o)) := by
  have hrd := w232467 hP n
  have h := w753626 (w.v072991 β) hXY (w.w834790 P hP n) hE (τ := τ) (by simpa only [hrd] using hτ) v w573381
  unfold w178017.w098394
  simp only [hrd]
  exact h

theorem w488488 {w : w178017 L} {β : L ≃ₐ[ℚ] L} {q₁ w073512 : ℕ} [NeZero q₁] [NeZero w073512] {X : w131897 → w778835 w.D q₁}
    {Y : w131897 → w778835 w.D w073512} (hXY : w369767 (v908891 X Y)) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) (hSp : P ∈ w.w467740)
    {E₆ E' : w131897 → ZMod ((P : ℕ) ^ 1)} (hE : w369767 (v908891 E₆ E'))
    (hind : Indep E' (v908891 (w.w623945 β (w.w425505 β X fun o => 6 * w.w623945 β Y o)) E₆)) {τ : ℝ}
    (hτ : v780494 (fun ω => E₆ ω ≠ w.w293067 P 1 (w.w623945 β (w.w425505 β X fun o => 6 * w.w623945 β Y o) ω)) +
      v780494 (fun ω => E' ω ≠ w.w293067 P 1 (w.w623945 β Y ω)) + 12 * Fintype.card w.D * (w073512 : ℝ) / q₁ ≤ τ) :
    w.w098394 P 1 τ (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))
        (Sum.elim (fun (_ : Unit) => w.w623945 β (w.w425505 β X fun o => 6 * w.w623945 β Y o))
          (fun (_ : Unit) => w.w623945 β (w.w425505 β X fun o => (((2 : ℕ) : ℤ) : 𝓞 L) * w.w623945 β Y o))) ∧
      Indep (fun o (_ : Unit) => E₆ o - 4 * E' o)
        (v908891 (fun o (_ : Unit) => w.w623945 β (w.w425505 β X fun o => 6 * w.w623945 β Y o) o)
          (fun o (_ : Unit) => E₆ o)) := by
  have hrd := w232467 hSp 1
  have h := w328990 (w.v072991 β) hXY hP (w.w834790 P hSp 1) hE hind (τ := τ) (by simpa only [hrd] using hτ)
  refine ⟨?_, h.2⟩
  unfold w178017.w098394
  simp only [hrd]
  exact h.1

theorem w303254 {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {w : w178017 L}
    {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ} {E : σ → w131897 → ZMod ((P : ℕ) ^ n)}
    {E' : σ' → w131897 → ZMod ((P : ℕ) ^ n)} {V : σ → w131897 → 𝓞 L} {V' : σ' → w131897 → 𝓞 L}
    (h : w.w098394 P n τ (Sum.elim E E') (Sum.elim V V')) : w.w098394 P n τ E V := by
  exact w612531 (f := fun a => w.w293067 P n a) h

theorem w979383 {σ : Type} [Fintype σ] [DecidableEq σ] {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : w263960 ω S n a) {V : σ → w131897 → 𝓞 L} (hV : ∀ α, Loc (V α))
    (hE : ∀ P ∈ ω.S, ∃ E : σ → w131897 → ZMod ((P : ℕ) ^ n), w.w098394 P n (v918804 S) E V) : w.w733139 ω S n a V := by
  exact ⟨hV, hst.2.1, fun P hP => ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, hE P hP⟩⟩

end w588881

end w883580.Field.v690086
