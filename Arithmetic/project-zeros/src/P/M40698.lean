module

public import P.M22798
public import P.M41434
public import P.M73360
public import P.M77822
public import P.M01601

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w417168
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w763269 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) {n q q' : ℕ} [NeZero q] [NeZero q']
    [NeZero ((P : ℕ) ^ n)] {κ : Type} [Fintype κ] [DecidableEq κ]
    [DecidableEq (L ≃ₐ[ℚ] L)] (w157548 : (P : ℕ) ^ n ∣ q ∨ Fintype.card κ ≤ 1) (w158248 : (P : ℕ) ^ n ≤ q')
    (X : w131897 → w778835 w.D q') (w975236 : κ → w131897 → w778835 w.D q) (hU : w369767 (v908891 X fun o k => w975236 k o)) :
    ∃ E' : Unit × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n),
      w.w356504 P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q') E' (fun _ => w.w623945 1 X) ∧
      Indep (fun o i => E' i o) (fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o) ∧
      w369767 (fun o (i : κ × (L ≃ₐ[ℚ] L)) => E' ((), i.2) o +
        w.w293067 P n (i.2 • w136914 (w.v072991 1) (w.w425505 1 (w975236 i.1) (fun o' => -w.w623945 1 X o') o))) ∧
      w.w356504 P n ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q' + (Fintype.card w.D : ℝ) * q' / q)
        (fun i o => E' ((), i.2) o + w.w293067 P n (i.2 • w136914 (w.v072991 1) (w.w425505 1 (w975236 i.1) (fun o' => -w.w623945 1 X o') o)))
        (fun k => w.w623945 1 (w975236 k)) := by
  classical
  have hD := w083122.w892282 w X w975236 hU
  obtain ⟨hX, w020695, w493827⟩ := w250976.1 hD
  obtain ⟨E', w745764, hind⟩ := w083122.w145387 w hP n w158248 hX w493827
  have w005286 := w745764
  unfold w883580.Field.v690086.w178017.w356504 at w005286
  have w105017 := w083122.w200914 w hP w157548
    (fun k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o')) w020695 E' (by convert w005286.1) hind
  refine ⟨E', w745764, hind, by convert w105017, ?_⟩
  unfold w883580.Field.v690086.w178017.w356504
  refine ⟨by convert w105017, fun k τ' => ?_⟩
  dsimp only
  have h1 := w005286.2 () τ'
  have h2 := w083122.w968880 w hP n X w975236 hU k τ'
  refine le_trans (v724198.w268309 (B := fun o => E' ((), τ') o ≠ w.w293067 P n (τ' • w.w623945 1 X o))
    (C := fun o => w.w293067 P n (τ' • w.w623945 1 (w975236 k) o) ≠
      w.w293067 P n (τ' • w136914 (w.v072991 1) (w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o)) +
        w.w293067 P n (τ' • w.w623945 1 X o)) ?_) (add_le_add h1 h2)
  intro o hB hC hA
  apply hA
  push_neg at hB hC
  rw [hC, hB, add_comm]

end w920300.v476373.w417168
