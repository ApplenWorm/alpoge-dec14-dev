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

private def w004596 (A : ℕ) (a : Fin A) : Fin A ⊕ {x : Fin A × Fin A // x.2 ≠ a} ≃ Fin A × Fin A where
  toFun := Sum.elim (fun α => (α, a)) Subtype.val
  invFun x := if h : x.2 = a then Sum.inl x.1 else Sum.inr ⟨x, h⟩
  left_inv y := by
    rcases y with α | ⟨x, hx⟩
    · simp
    · simp [hx]
  right_inv x := by
    by_cases h : x.2 = a
    · obtain ⟨α, b⟩ := x
      simp only at h
      subst h
      simp
    · simp [h]

private theorem w937881 {A : ℕ} {D : Type} [Fintype D] [DecidableEq D] {Q : Fin A × Fin A → ℕ}
    [∀ x, NeZero (Q x)] {X : (x : Fin A × Fin A) → w131897 → w778835 D (Q x)} (hX : w369767 fun o x => X x o)
    (a : Fin A) : w369767 fun o (α : Fin A) => X (α, a) o := by
  let f : ((x : Fin A × Fin A) → w778835 D (Q x)) →+ ((α : Fin A) → w778835 D (Q (α, a))) :=
    { toFun := fun g α => g (α, a), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro c
    refine ⟨fun x => if h : x.2 = a then cast (congrArg (fun b => w778835 D (Q (x.1, b))) h.symm) (c x.1) else 0, ?_⟩
    funext α
    simp [f]
  exact w369767.comp hX (w904530 f hf)

theorem w178017.v753664.v227210 {w : w178017 L} {ω : v052466} {S G : ℝ} (hreg : w.w913560 ω S G) {n A : ℕ}
    (hA : (A : ℝ) ^ 2 ≤ S) {β : L ≃ₐ[ℚ] L} {s : Fin A → Nat.Primes → Fin A → ℕ → ℝ → ℝ≥0}
    {q : Fin A → Fin A → ℕ} [∀ a α, NeZero (q a α)] {B e : Fin A → ℝ} (hB : ∀ a, B a ≤ G)
    (hBs : ∑ a, B a ≤ G) (he : ∀ a, e a ≤ 1) (hst : ∀ a, ∀ P ∈ ω.S, ∀ α, w849085 n (s a P α))
    (hle : ∀ a P α m μ, (s a P α m μ : ℝ) ≤ 1) (w604799 : w.w323743 ω S n fun x : Fin A × Fin A => q x.2 x.1)
    (h : ∀ a, w.v753664 ω S n (s a) β (q a) (B a) (e a)) :
    w.v753664 ω S n (fun P (x : Fin A × Fin A) => s x.2 P x.1) β (fun x : Fin A × Fin A => q x.2 x.1)
      (∑ a, B a + S ^ 31) (∑ a, e a + 1 / S) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have w462571 : S ^ 30 ≤ S ^ 31 := pow_le_pow_right₀ hS1 (by norm_num)
  have w579418 : w849085 n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  rcases Nat.eq_zero_or_pos A with rfl | w921895
  · intro X _
    have h0 : (fun P (x : Fin 0 × Fin 0) => s x.2 P x.1) = 0 := by
      funext P x
      exact x.1.elim0
    rw [h0]
    refine (w.w194635 ω hS0 n _).mono ?_ ?_
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      positivity
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      positivity
  have w683593 : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
    intro P hP
    obtain ⟨w463900, hq⟩ := w604799 (⟨0, w921895⟩, ⟨0, w921895⟩)
    have h4 := hq P hP
    have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.2.one_lt.le
    have hpos : (0 : ℝ) < (P : ℝ) ^ n := by positivity
    have w739633 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have hle' : (P : ℝ) ^ n ≤ (q ⟨0, w921895⟩ ⟨0, w921895⟩ : ℝ) := by nlinarith
    have w094685 : (1 : ℝ) ≤ (q ⟨0, w921895⟩ ⟨0, w921895⟩ : ℝ) := by
      have := NeZero.pos (q ⟨0, w921895⟩ ⟨0, w921895⟩)
      exact_mod_cast this
    have hlq : 0 ≤ Real.log (q ⟨0, w921895⟩ ⟨0, w921895⟩ : ℝ) := Real.log_nonneg w094685
    have hd : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.v304463
    calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := by rw [Real.log_pow]
      _ ≤ Real.log (q ⟨0, w921895⟩ ⟨0, w921895⟩ : ℝ) := Real.log_le_log hpos hle'
      _ ≤ (Fintype.card w.D : ℝ) * Real.log (q ⟨0, w921895⟩ ⟨0, w921895⟩ : ℝ) := by nlinarith
      _ ≤ S := w463900
  have w001722 : (A : ℝ) ≤ S := by
    have h1 : (1 : ℝ) ≤ A := by exact_mod_cast w921895
    nlinarith
  have hcard : ((Fintype.card (Fin A × Fin A) : ℕ) : ℝ) ≤ S := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    nlinarith
  set t : Fin A → Nat.Primes → Fin A × Fin A → ℕ → ℝ → ℝ≥0 :=
    fun a P x => if x.2 = a then s a P x.1 else 0 with ht
  have w712203 : ∀ a, w263960 ω S n (t a) := by
    intro a
    refine ⟨fun P hP => ⟨fun x => ?_, fun x m μ => ?_⟩, hcard, w683593⟩
    · by_cases hx : x.2 = a
      · simp only [ht, hx, if_true]
        exact hst a P hP x.1
      · simp only [ht, hx, if_false]
        exact w579418
    · by_cases hx : x.2 = a
      · simp only [ht, hx, if_true]
        exact (hle a P x.1 m μ).trans hS1
      · simp only [ht, hx, if_false, Pi.zero_apply, NNReal.coe_zero]
        exact hS0
  have hsum : ∑ a, t a = fun P (x : Fin A × Fin A) => s x.2 P x.1 := by
    funext P x
    simp [ht, Finset.sum_apply]
  have w037698 : w263960 ω S n (fun P (x : Fin A × Fin A) => s x.2 P x.1) :=
    ⟨fun P hP => ⟨fun x => hst x.2 P hP x.1, fun x m μ => (hle x.2 P x.1 m μ).trans hS1⟩, hcard, w683593⟩
  have w378092 : ∀ a, w.v753664 ω S n (t a) β (fun x : Fin A × Fin A => q x.2 x.1) (B a) (e a) := by
    intro a X hX
    have h1 := h a (fun α => X (α, a)) (w937881 hX a)
    have hsa : w263960 ω S n (s a) :=
      ⟨fun P hP => ⟨hst a P hP, fun α m μ => (hle a P α m μ).trans hS1⟩, by simpa using w001722, w683593⟩
    have h2 := h1.v729508 hsa
      (fun (y : {x : Fin A × Fin A // x.2 ≠ a}) o => w136914 (w.v072991 β) (X y.1 o))
    have w671154 : w263960 ω S n (fun P => Sum.elim (s a P) (0 : {x : Fin A × Fin A // x.2 ≠ a} → ℕ → ℝ → ℝ≥0)) := by
      refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, w683593⟩
      · rintro (α | y)
        · exact hst a P hP α
        · exact w579418
      · rintro (α | y) m μ
        · exact (hle a P α m μ).trans hS1
        · simpa using hS0
      · rw [Fintype.card_congr (w004596 A a)]
        exact hcard
    have h3 := h2.v182645 w671154 (w004596 A a)
    have e1 : t a = fun P => Sum.elim (s a P) (0 : {x : Fin A × Fin A // x.2 ≠ a} → ℕ → ℝ → ℝ≥0) ∘
        (w004596 A a).symm := by
      funext P x
      by_cases hx : x.2 = a
      · obtain ⟨α, b⟩ := x
        simp only at hx
        subst hx
        simp [ht, w004596]
      · simp [ht, w004596, hx]
    have e2 : (fun (x : Fin A × Fin A) o => w136914 (w.v072991 β) (X x o)) =
        Sum.elim (fun (α : Fin A) o => w136914 (w.v072991 β) (X (α, a) o))
          (fun (y : {x : Fin A × Fin A // x.2 ≠ a}) o => w136914 (w.v072991 β) (X y.1 o)) ∘
          (w004596 A a).symm := by
      funext x
      by_cases hx : x.2 = a
      · obtain ⟨α, b⟩ := x
        simp only at hx
        subst hx
        simp [w004596]
      · simp [w004596, hx]
    show w.w463243 ω S n (t a) (fun (x : Fin A × Fin A) o => w136914 (w.v072991 β) (X x o)) (B a) (e a)
    rw [e1, e2]
    exact h3
  have hS := w178017.v753664.v078602 hreg Finset.univ (by simpa using w001722) (fun a _ => w712203 a) (by rw [hsum]; exact w037698)
    w604799 (fun a _ => hB a) hBs (fun a _ => he a) (fun a _ => w378092 a)
  rw [hsum] at hS
  intro X hX
  exact (hS X hX).mono (by linarith) le_rfl

end w883580.Field.v690086
