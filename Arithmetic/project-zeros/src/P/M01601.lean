module

public import P.M22798
public import P.M73360
public import P.M07382
public import P.M74183
public import P.M01722

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w083122
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w968880 (w : w178017 L) {P : Nat.Primes} (hP : P ∈ w.w467740) (n : ℕ) {q q' : ℕ} [NeZero q]
    [NeZero q'] {κ : Type} [Fintype κ] [DecidableEq κ] (Y : w131897 → w778835 w.D q') (X : κ → w131897 → w778835 w.D q)
    (hU : w369767 (v908891 Y fun o k => X k o)) (k : κ) (τ : L ≃ₐ[ℚ] L) :
    v780494 (fun o => w.w293067 P n (τ • w.w623945 1 (X k) o) ≠
      w.w293067 P n (τ • w136914 (w.v072991 1) (w.w425505 1 (X k) (fun o' => -w.w623945 1 Y o') o)) + w.w293067 P n (τ • w.w623945 1 Y o)) ≤
      (Fintype.card w.D : ℝ) * q' / q := by
  classical
  set A : w131897 → w778835 w.D q := w.w425505 1 (X k) (fun o' => -w.w623945 1 Y o') with hA
  obtain ⟨hY, w004698, w418712⟩ := w357961.w080701.w250976.1 (w892282 w Y X hU)
  have w093010 : w369767 A :=
    ((w357961.w080701.w834876 (E := fun k o => w.w425505 1 (X k) (fun o' => -w.w623945 1 Y o') o)).1 w004698).1 k
  have w577582 : Indep A Y :=
    (w418712.mono (w357961.w080701.w063112.w656511 Y) (fun o o' h => congrFun h k)).symm
  have w797287 : w369767 (v908891 A Y) := w357961.w080701.w250976.2 ⟨w093010, hY, w577582⟩
  have hw := w883580.Field.v690086.w993584.w864223.w500728 w w797287 1
  have w266882 : w.w425505 1 A (fun o => ((1 : ℤ) : 𝓞 L) * w.w623945 1 Y o) = X k := by
    funext o j
    show (X k o + w909024 (w.v072991 1) q (-w136914 (w.v072991 1) (Y o))) j +
      w909024 (w.v072991 1) q (((1 : ℤ) : 𝓞 L) * w136914 (w.v072991 1) (Y o)) j = X k o j
    simp only [w909024, Int.cast_one, one_mul, Pi.add_apply, map_neg, Finsupp.coe_neg, Pi.neg_apply,
      Int.cast_neg]
    ring
  calc v780494 _ ≤ v780494 (fun o => w.w623945 1 (w.w425505 1 A (fun o => ((1 : ℤ) : 𝓞 L) * w.w623945 1 Y o)) o ≠
        w.w623945 1 A o + ((1 : ℤ) : 𝓞 L) * w.w623945 1 Y o) := by
        refine w357961.w080701.v724198.w344807 fun o w713276 heq => w713276 ?_
        rw [w266882] at heq
        simp only [Int.cast_one, one_mul] at heq
        rw [heq, smul_add, map_add]
    _ ≤ _ := by simpa using hw

end w920300.v476373.w083122
