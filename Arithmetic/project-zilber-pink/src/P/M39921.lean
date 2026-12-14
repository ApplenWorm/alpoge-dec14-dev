module
public import P.M75994
public import P.M46026
public import P.M55214
public import P.M62434
public import P.M42796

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

private def w621784 {σ : Type} [DecidableEq σ] (α : σ) : Unit ⊕ {γ : σ // γ ≠ α} ≃ σ where
  toFun := Sum.elim (fun _ => α) Subtype.val
  invFun γ := if h : γ = α then Sum.inl () else Sum.inr ⟨γ, h⟩
  left_inv y := by
    rcases y with u | ⟨γ, hγ⟩
    · simp
    · simp [hγ]
  right_inv γ := by
    by_cases h : γ = α
    · subst h
      simp
    · simp [h]

private theorem w240753 {D : Type} [Fintype D] [DecidableEq D] {σ : Type} [Fintype σ] [DecidableEq σ]
    {Q : σ → ℕ} [∀ γ, NeZero (Q γ)] {X : (γ : σ) → w131897 → w778835 D (Q γ)} (hX : w369767 fun o γ => X γ o) (α : σ) :
    w369767 fun o (_ : Unit) => X α o := by
  let f : ((γ : σ) → w778835 D (Q γ)) →+ (Unit → w778835 D (Q α)) :=
    { toFun := fun g _ => g α, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro c
    refine ⟨Function.update (0 : (γ : σ) → w778835 D (Q γ)) α (c ()), ?_⟩
    funext u
    simp [f]
  exact w369767.comp hX (w904530 f hf)

theorem w178017.v753664.w411200 {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] [DecidableEq σ] (hσ : (Fintype.card σ : ℝ) ≤ S) {s : σ → Nat.Primes → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : σ → ℝ} (hB : ∀ α, B α ≤ G) (hBs : ∑ α, B α ≤ G)
    (he : ∀ α, e α ≤ 1) (hst : ∀ α, ∀ P ∈ ω.S, w849085 n (s α P)) (hle : ∀ α P m μ, (s α P m μ : ℝ) ≤ 1)
    (w604799 : w.w323743 ω S n q) (h : ∀ α, w.v753664 ω S n (fun P (_ : Unit) => s α P) β (fun _ => q α) (B α) (e α)) :
    w.v753664 ω S n (fun P α => s α P) β q (∑ α, B α + S ^ 31) (∑ α, e α + 1 / S) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have w579418 : w849085 n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  rcases isEmpty_or_nonempty σ with w789497 | ⟨⟨α₀⟩⟩
  · intro X _
    have h0 : (fun P (α : σ) => s α P) = 0 := by
      funext P α
      exact (IsEmpty.false α).elim
    rw [h0]
    refine (w.w194635 ω hS0 n _).mono ?_ ?_
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      positivity
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      positivity
  have w683593 : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
    intro P hP
    obtain ⟨w463900, hq⟩ := w178017.w323743.v886128 w w604799 α₀
    have h4 := hq P hP
    have hpos : (0 : ℝ) < (P : ℝ) ^ n := by
      have : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.2.pos
      positivity
    have w739633 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have hle' : (P : ℝ) ^ n ≤ (q α₀ : ℝ) := by nlinarith
    calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := by rw [Real.log_pow]
      _ ≤ Real.log (q α₀ : ℝ) := Real.log_le_log hpos hle'
      _ ≤ S := w463900
  set t : σ → Nat.Primes → σ → ℕ → ℝ → ℝ≥0 :=
    fun α P γ => if γ = α then s α P else 0 with ht
  have w712203 : ∀ α, w263960 ω S n (t α) := by
    intro α
    refine ⟨fun P hP => ⟨fun γ => ?_, fun γ m μ => ?_⟩, hσ, w683593⟩
    · by_cases hγ : γ = α
      · simp only [ht, hγ, if_true]
        exact hst α P hP
      · simp only [ht, hγ, if_false]
        exact w579418
    · by_cases hγ : γ = α
      · simp only [ht, hγ, if_true]
        exact (hle α P m μ).trans hS1
      · simp only [ht, hγ, if_false, Pi.zero_apply, NNReal.coe_zero]
        exact hS0
  have hsum : ∑ α, t α = fun P (γ : σ) => s γ P := by
    funext P γ
    simp [ht, Finset.sum_apply]
  have w037698 : w263960 ω S n (fun P (α : σ) => s α P) :=
    ⟨fun P hP => ⟨fun α => hst α P hP, fun α m μ => (hle α P m μ).trans hS1⟩, hσ, w683593⟩
  have w378092 : ∀ α, w.v753664 ω S n (t α) β q (B α) (e α) := by
    intro α X hX
    have h1 := h α (fun _ => X α) (w240753 hX α)
    have hsa : w263960 ω S n (fun P (_ : Unit) => s α P) :=
      ⟨fun P hP => ⟨fun _ => hst α P hP, fun _ m μ => (hle α P m μ).trans hS1⟩, by simpa using hS1, w683593⟩
    have h2 := h1.v729508 hsa (fun (y : {γ : σ // γ ≠ α}) o => w136914 (w.v072991 β) (X y.1 o))
    have w671154 : w263960 ω S n
        (fun P => Sum.elim (fun _ : Unit => s α P) (0 : {γ : σ // γ ≠ α} → ℕ → ℝ → ℝ≥0)) := by
      refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, w683593⟩
      · rintro (u | y)
        · exact hst α P hP
        · exact w579418
      · rintro (u | y) m μ
        · exact (hle α P m μ).trans hS1
        · simpa using hS0
      · rw [Fintype.card_congr (w621784 α)]
        exact hσ
    have h3 := h2.v182645 w671154 (w621784 α)
    have e1 : t α = fun P => Sum.elim (fun _ : Unit => s α P) (0 : {γ : σ // γ ≠ α} → ℕ → ℝ → ℝ≥0) ∘
        (w621784 α).symm := by
      funext P γ
      by_cases hγ : γ = α
      · subst hγ
        simp [ht, w621784]
      · simp [ht, w621784, hγ]
    have e2 : (fun (γ : σ) o => w136914 (w.v072991 β) (X γ o)) = Sum.elim (fun (_ : Unit) o => w136914 (w.v072991 β) (X α o))
        (fun (y : {γ : σ // γ ≠ α}) o => w136914 (w.v072991 β) (X y.1 o)) ∘ (w621784 α).symm := by
      funext γ
      by_cases hγ : γ = α
      · subst hγ
        simp [w621784]
      · simp [w621784, hγ]
    rw [e1, e2]
    exact h3
  have hS := w178017.v753664.v078602 hreg Finset.univ (by simpa using hσ) (fun α _ => w712203 α) (by rw [hsum]; exact w037698)
    w604799 (fun α _ => hB α) hBs (fun α _ => he α) (fun α _ => w378092 α)
  rw [hsum] at hS
  intro X hX
  exact (hS X hX).mono (by linarith [pow_le_pow_right₀ hS1 (show 30 ≤ 31 by norm_num)]) le_rfl

end w883580.Field.v690086
