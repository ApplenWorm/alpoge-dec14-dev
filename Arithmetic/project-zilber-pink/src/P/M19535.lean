module
public import P.M77087
public import P.M74183
public import P.M29175
public import P.M54326

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w080701.w063112 w903466

variable {Γ : Type} [Fintype Γ]

theorem w866054 {E : w131897 → Γ} (h : w369767 E) : w369767 fun o (_ : Unit) => E o :=
  w523873 h (Equiv.funUnique Unit Γ).symm

theorem w637036 {E E' : w131897 → Γ} (h : w369767 (v908891 E E')) :
    w369767 fun o (α : Unit ⊕ Unit) => Sum.elim (fun _ => E) (fun _ => E') α o := by
  have := w523873 h (((Equiv.funUnique Unit Γ).symm.prodCongr (Equiv.funUnique Unit Γ).symm).trans
      (Equiv.sumArrowEquivProdArrow Unit Unit Γ).symm)
  convert this using 1
  funext o α
  cases α <;> rfl

theorem w559891 {m : ℕ} [NeZero m] {τ : ℝ} {E : w131897 → ZMod m} {V : w131897 → ℤ} (h : w239044 τ E V) :
    w098394 τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨w866054 h.1, fun _ => h.2⟩

theorem w894570 {m : ℕ} [NeZero m] {τ : ℝ} {E E' : w131897 → ZMod m} {V V' : w131897 → ℤ} (h : w239044 τ E V)
    (h' : w239044 τ E' V') (hp : w369767 (v908891 E E')) :
    w098394 τ (Sum.elim (fun _ : Unit => E) (fun _ : Unit => E')) (Sum.elim (fun _ => V) (fun _ => V')) := by
  refine ⟨w637036 hp, fun α => ?_⟩
  cases α with
  | inl _ => exact h.2
  | inr _ => exact h'.2

theorem w178017.w107396 (w : w178017) (P : Nat.Primes) {γ : ℝ → ℝ≥0} (w418518 : Measurable γ)
    (hγ : ∀ μ, γ μ ≤ 1) {e : w131897 → ZMod (P : ℕ)} (he : w369767 e) :
    w225675 (w.w173384 P γ e) ≤ Real.sqrt (Real.log P) := by
  have hb : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B := ⟨1, hγ⟩
  have w054073 : w485894 (P : ℕ) (v036057 P γ) := by
    have := Cone.w158941.w945975 (p := (P : ℕ)) (w228168 w418518 hb) 0
    simpa [w710744] using this
  have w469651 : ∀ μ, (v036057 P γ μ : ℝ) ≤ 1 := by
    intro μ
    unfold v036057
    by_cases hμ : μ ∈ w357961.w560388.v383305 (P : ℕ)
    · rw [Set.indicator_of_mem hμ]
      exact_mod_cast hγ μ
    · rw [Set.indicator_of_notMem hμ]
      simp
  unfold w178017.w173384
  rw [((w.core P).w870966 ((w.digits P).w173384 (v036057 P γ) e) ((w.digits P).w173384 (v036057 P γ) e)).2]
  have hip := (w.digits P).w360990 w054073 w054073 he
  have hsq : w225675 ((w.digits P).w173384 (v036057 P γ) e) ^ 2 = w530770 ((w.digits P).w173384 (v036057 P γ) e) ((w.digits P).w173384 (v036057 P γ) e) := by
    unfold w530770
    rw [dist_self]
    ring
  obtain ⟨hfin, -, w749115⟩ := (w.digits P).w550038
  have hle : ∫ μ, ((v036057 P γ μ : ℝ) * (v036057 P γ μ : ℝ)) ∂(w.digits P).m ≤ Real.log P := by
    rw [← w749115]
    have : ∫ μ, ((v036057 P γ μ : ℝ) * (v036057 P γ μ : ℝ)) ∂(w.digits P).m ≤ ∫ _μ, (1 : ℝ) ∂(w.digits P).m := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
      · exact integrable_const 1
      · exact Filter.Eventually.of_forall fun μ => by
          have h1 := w469651 μ
          have h0 : (0 : ℝ) ≤ v036057 P γ μ := NNReal.coe_nonneg _
          nlinarith
    simpa [Measure.real] using this
  rw [← Real.sqrt_sq (w603083 _)]
  exact Real.sqrt_le_sqrt (by rw [hsq, hip]; exact hle)

end w883580
