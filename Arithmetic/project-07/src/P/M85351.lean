module
public import P.M32676

@[expose] public section

noncomputable section
namespace w387988.w897473
open MvPolynomial

variable {R M : Type} [CommRing R] [Algebra ℚ R] {L : ℕ} {J : Type}

private def w818946 (wt : J → M → ℤ) (β : J →₀ ℕ) : M → ℤ := β.sum fun j k => k • wt j

private theorem w294215 (wt : J → M → ℤ) (β β' : J →₀ ℕ) :
    w818946 wt (β + β') = w818946 wt β + w818946 wt β' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)

private theorem w004830 (wt : J → M → ℤ) : w818946 wt (0 : J →₀ ℕ) = 0 :=
  Finsupp.sum_zero_index

private inductive w730643 (S : v100803 R M L) (wt : J → M → ℤ) :
    (M → ℤ) → ℝ → ℕ → MvPolynomial J R → Prop
  | term (α : M → ℤ) (ρ : ℝ) (l : ℕ) (β : J →₀ ℕ) (c : R) :
      c ∈ S.V (α + w818946 wt β) ρ l → w730643 S wt α ρ l (monomial β c)
  | add (α : M → ℤ) (ρ : ℝ) (l : ℕ) (a b : MvPolynomial J R) :
      w730643 S wt α ρ l a → w730643 S wt α ρ l b → w730643 S wt α ρ (l + 1) (a + b)
  | mono (α : M → ℤ) (ρ ρ' : ℝ) (l l' : ℕ) (a : MvPolynomial J R) :
      ρ ≤ ρ' → l ≤ l' → w730643 S wt α ρ l a → w730643 S wt α ρ' l' a

variable {S : v100803 R M L} {wt : J → M → ℤ}

private theorem w404357 (α : M → ℤ) (ρ : ℝ) (l : ℕ) : w730643 S wt α ρ l 0 := by
  simpa using w730643.term (S := S) (wt := wt) (α := α) ρ l 0 0 (S.zero_mem _ _ _)

private theorem w947895 {α : M → ℤ} {ρ : ℝ} {l : ℕ} {a : MvPolynomial J R}
    (h : w730643 S wt α ρ l a) : w730643 S wt α ρ l (-a) := by
  induction h with
  | term ρ l β c hc =>
    rw [← map_neg]
    exact w730643.term _ ρ l β (-c) (S.neg_mem _ _ _ _ hc)
  | add ρ l a b _ _ iha ihb =>
    rw [neg_add]
    exact w730643.add _ ρ l _ _ iha ihb
  | mono ρ ρ' l l' a hρ hl _ ih => exact w730643.mono _ ρ ρ' l l' _ hρ hl ih

private theorem w403686 {α β : M → ℤ} {ρ ρ' : ℝ} {l l' : ℕ} {a : MvPolynomial J R}
    {γ : J →₀ ℕ} {c : R} (h : w730643 S wt α ρ l a) (hc : c ∈ S.V (β + w818946 wt γ) ρ' l') :
    w730643 S wt (α + β) (ρ + ρ') (l + l') (a * monomial γ c) := by
  induction h with
  | term ρ l δ d hd =>
    rw [monomial_mul_monomial]
    refine w730643.term _ _ _ _ _ ?_
    have hw : α + β + w818946 wt (δ + γ) = (α + w818946 wt δ) + (β + w818946 wt γ) := by
      rw [w294215]; abel
    rw [hw]
    exact S.mul_mem _ _ _ _ _ _ _ _ hd hc
  | add ρ l a b _ _ iha ihb =>
    rw [add_mul, Nat.add_right_comm]
    exact w730643.add _ _ _ _ _ iha ihb
  | mono ρ ρ₁ l l₁ a hρ hl _ ih =>
    exact w730643.mono _ _ _ _ _ _ (by linarith) (by omega) ih

private theorem w266968 {α β : M → ℤ} {ρ ρ' : ℝ} {l l' : ℕ} {a b : MvPolynomial J R}
    (ha : w730643 S wt α ρ l a) (hb : w730643 S wt β ρ' l' b) :
    w730643 S wt (α + β) (ρ + ρ') (l + l') (a * b) := by
  induction hb with
  | term ρ' l' γ c hc => exact w403686 ha hc
  | add ρ' l' b₁ b₂ _ _ ih₁ ih₂ =>
    rw [mul_add, ← Nat.add_assoc]
    exact w730643.add _ _ _ _ _ ih₁ ih₂
  | mono ρ' ρ₁ l' l₁ b hρ hl _ ih =>
    exact w730643.mono _ _ _ _ _ _ (by linarith) (by omega) ih

private theorem w582022 {α : M → ℤ} {ρ : ℝ} {l : ℕ} {a : MvPolynomial J R}
    (h : w730643 S wt α ρ l a) (β : J →₀ ℕ) : a.coeff β ∈ S.V (α + w818946 wt β) ρ l := by
  classical
  induction h with
  | term ρ l γ c hc =>
    rw [coeff_monomial]
    split_ifs with hγ
    · subst hγ; exact hc
    · exact S.zero_mem _ _ _
  | add ρ l a b _ _ iha ihb =>
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact S.add_mem _ _ _ _ _ iha ihb
  | mono ρ ρ' l l' a hρ hl _ ih => exact S.mono _ _ _ _ _ hρ hl ih

private theorem w685064 {α : M → ℤ} {ρ : ℝ} {l : ℕ} {c : R} (hc : c ∈ S.V α ρ l) :
    w730643 S wt α ρ l (C c) := by
  rw [C_apply]
  exact w730643.term α ρ l 0 c (by rwa [w004830, add_zero])

private def w074659 (S : v100803 R M L) (wt : J → M → ℤ) : v100803 (MvPolynomial J R) M L where
  V α ρ l := {a | w730643 S wt α ρ l a}
  mono α ρ ρ' l l' hρ hl a ha := w730643.mono α ρ ρ' l l' a hρ hl ha
  zero_mem α ρ l := w404357 α ρ l
  one_mem := by
    rw [← C_1]
    exact w685064 S.one_mem
  neg_mem _ _ _ _ ha := w947895 ha
  add_mem α ρ l a b ha hb := w730643.add α ρ l a b ha hb
  mul_mem _ _ _ _ _ _ _ _ ha hb := w266968 ha hb
  inv_mem j hj := by
    rw [MvPolynomial.algebraMap_apply]
    exact w685064 (S.inv_mem j hj)

private theorem w824377 {S : v100803 R M L} {wt : J → M → ℤ} {α : M → ℤ} {ρ : ℝ} {l : ℕ}
    {a : MvPolynomial J R} : a ∈ (w074659 S wt).V α ρ l ↔ w730643 S wt α ρ l a :=
  Iff.rfl

theorem w359944 : w203728 := by
  intro w079452 R M _ _ L S n J wt
  refine ⟨w074659 S wt, fun α ρ l a ha => w685064 ha, fun j => ?_, ?_,
    fun α ρ l H hH β => w582022 hH β⟩
  · refine w730643.term _ _ _ _ _ ?_
    have hw : -wt j + w818946 wt (Finsupp.single j 1) = 0 := by
      simp [w818946, Finsupp.sum_single_index]
    rw [hw]
    exact S.one_mem
  · intro α ρ l H hH hcard
    classical
    have hsum := (w079452 (MvPolynomial J R) M L (w074659 S wt)).1 (J →₀ ℕ) H.support
      (fun β => monomial β (H.coeff β)) α ρ l n hcard
      (fun β _ => w824377.2 (w730643.term α ρ l β _ (hH β)))
    rwa [← H.as_sum] at hsum

end w387988.w897473
