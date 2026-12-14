module
public import P.M90666
public import P.M65344
public import P.M70872
public import P.M47195

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

def w980387 {σ : Type} [DecidableEq σ] (α : σ) : Unit ⊕ {β : σ // β ≠ α} ≃ σ where
  toFun := Sum.elim (fun _ => α) Subtype.val
  invFun β := if h : β = α then Sum.inl () else Sum.inr ⟨β, h⟩
  left_inv y := by
    rcases y with u | ⟨β, hβ⟩
    · simp
    · simp [hβ]
  right_inv β := by
    by_cases h : β = α
    · subst h
      simp
    · simp [h]

theorem w501333 {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ} [∀ β, NeZero (Q β)]
    {X : (β : σ) → w131897 → ZMod (Q β)} (hX : w369767 fun o β => X β o) (α : σ) :
    w369767 fun o (_ : Unit) => X α o := by
  let f : ((β : σ) → ZMod (Q β)) →+ (Unit → ZMod (Q α)) :=
    { toFun := fun g _ => g α, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro c
    refine ⟨Function.update (0 : (β : σ) → ZMod (Q β)) α (c ()), ?_⟩
    funext u
    simp [f]
  exact w369767.comp hX (w904530 f hf)

theorem w178017.v753664.w411200 {w : w178017} {ω : v052466} {S G : ℝ} (hreg : w913560 ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] [DecidableEq σ] (hσ : (Fintype.card σ : ℝ) ≤ S) {s : σ → Nat.Primes → ℕ → ℝ → ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : σ → ℝ} (hB : ∀ α, B α ≤ G) (hBs : ∑ α, B α ≤ G)
    (he : ∀ α, e α ≤ 1) (hst : ∀ α, ∀ P ∈ ω.S, w849085 n (s α P)) (hle : ∀ α P m μ, (s α P m μ : ℝ) ≤ 1)
    (w604799 : w323743 ω S n q) (h : ∀ α, w.v753664 ω S n (fun P (_ : Unit) => s α P) (fun _ => q α) (B α) (e α)) :
    w.v753664 ω S n (fun P α => s α P) q (∑ α, B α + S ^ 31) (∑ α, e α + 1 / S) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have w462571 : S ^ 30 ≤ S ^ 31 := pow_le_pow_right₀ hS1 (by norm_num)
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
    obtain ⟨w463900, hq⟩ := w604799 α₀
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
    fun α P β => if β = α then s α P else 0 with ht
  have w712203 : ∀ α, w263960 ω S n (t α) := by
    intro α
    refine ⟨fun P hP => ⟨fun β => ?_, fun β m μ => ?_⟩, hσ, w683593⟩
    · by_cases hβ : β = α
      · simp only [ht, hβ, if_true]
        exact hst α P hP
      · simp only [ht, hβ, if_false]
        exact w579418
    · by_cases hβ : β = α
      · simp only [ht, hβ, if_true]
        exact (hle α P m μ).trans hS1
      · simp only [ht, hβ, if_false, Pi.zero_apply, NNReal.coe_zero]
        exact hS0
  have hsum : ∑ α, t α = fun P (β : σ) => s β P := by
    funext P β
    simp [ht, Finset.sum_apply]
  have w037698 : w263960 ω S n (fun P (α : σ) => s α P) :=
    ⟨fun P hP => ⟨fun α => hst α P hP, fun α m μ => (hle α P m μ).trans hS1⟩, hσ, w683593⟩
  have w378092 : ∀ α, w.v753664 ω S n (t α) q (B α) (e α) := by
    intro α X hX
    have h1 := h α (fun _ => X α) (w501333 hX α)
    have hsa : w263960 ω S n (fun P (_ : Unit) => s α P) :=
      ⟨fun P hP => ⟨fun _ => hst α P hP, fun _ m μ => (hle α P m μ).trans hS1⟩, by simpa using hS1, w683593⟩
    have h2 := h1.v729508 hsa (fun y : {β : σ // β ≠ α} => w136914 (X y.1))
    have w671154 : w263960 ω S n
        (fun P => Sum.elim (fun _ : Unit => s α P) (0 : {β : σ // β ≠ α} → ℕ → ℝ → ℝ≥0)) := by
      refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, w683593⟩
      · rintro (u | y)
        · exact hst α P hP
        · exact w579418
      · rintro (u | y) m μ
        · exact (hle α P m μ).trans hS1
        · simpa using hS0
      · rw [Fintype.card_congr (w980387 α)]
        exact hσ
    have h3 := h2.v182645 w671154 (w980387 α)
    have e1 : t α = fun P => Sum.elim (fun _ : Unit => s α P) (0 : {β : σ // β ≠ α} → ℕ → ℝ → ℝ≥0) ∘
        (w980387 α).symm := by
      funext P β
      by_cases hβ : β = α
      · subst hβ
        simp [ht, w980387]
      · simp [ht, w980387, hβ]
    have e2 : (fun β : σ => w136914 (X β)) = Sum.elim (fun _ : Unit => w136914 (X α))
        (fun y : {β : σ // β ≠ α} => w136914 (X y.1)) ∘ (w980387 α).symm := by
      funext β
      by_cases hβ : β = α
      · subst hβ
        simp [w980387]
      · simp [w980387, hβ]
    rw [e1, e2]
    exact h3
  have hS := w178017.v753664.v078602 hreg Finset.univ (by simpa using hσ) (fun α _ => w712203 α) (by rw [hsum]; exact w037698)
    w604799 (fun α _ => hB α) hBs (fun α _ => he α) (fun α _ => w378092 α)
  rw [hsum] at hS
  intro X hX
  exact (hS X hX).mono (by linarith) le_rfl

end w883580
