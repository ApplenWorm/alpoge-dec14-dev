import P.M28137
import P.M74175

noncomputable section

namespace w403962.w759676

open w357961 w357961.w560388.w846893 MvPolynomial

def w373893 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) :
    Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → (∀ l, w439130.v023688 (z l) ≤ τ l * J ∧ τ l ≤
        k) →
    (∀ i, w439130.v665907 k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, w439130.v665907 k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        w439130.v023688 (eval z (u j f)) ≤ k * J) ∧
      Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (w439130.v023688 (eval z (u j f)) / J)) →
    M ≠ 0 → w439130.v023688 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ w439130.null p (w080701.w702044 p) n k
          (fun i => aeval (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ i)) τ γ
          (fun j f => w199037 p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (w080701.w702044 p) (fun _ : ι => n) (w664217 p (w080701.w702044 p) z) F = 0

theorem w767548 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') {c : ℝ} (hc : 0 < c) (r : w300491 p κ (v129527 K fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → v129527 K fun _ : ι => n) (j : ℕ) :
    w439130.null p K n k r τ γ U j ≤
      w439130.null p K n k' r (fun l => τ l / c) (fun j => γ j / c) U j := by
  have one : ∀ {ν : Type}, w271546 p (fun _ : ν => n) K 1 k ≤ w271546 p (fun _ : ν => n) K 1 k' :=
    fun h => w606670.2 fun a ha => (w606670.1 h a ha).trans (Nat.cast_le.2 hk)
  have div : ∀ x : ℝ,
      w271546 p (fun _ : ι => n) K τ x ≤ w271546 p (fun _ : ι => n) K (fun l => τ l / c) (x / c) := by
    intro x Q h
    refine w606670.2 fun a ha => ?_
    have e : v957260 p (fun l => τ l / c) a = v957260 p τ a / c := by
      simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e]
    exact div_le_div_of_nonneg_right (w606670.1 h a ha) hc.le
  have base : w439130.w783971 p K n k r ≤ w439130.w783971 p K n k' r := Submodule.map_mono
      (inf_le_inf_left _ one)
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact sup_le_sup ih (inf_le_inf (inf_le_inf one (div _))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup_left base _) ih) one))

theorem w410161 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]
    {n s k J₀ Q : ℕ} (hk : 0 < k) (h : w439130.v285448 ι κ φ n s (4 * k ^ 2) J₀ Q) :
    w373893 ι κ φ n s k J₀ Q := by
  intro J z ρ u g τ γ M w513829 hz hρ hu hM w354958
  have hc : (0 : ℝ) < 4 * k := by positivity
  have w847787 : 0 ≤ J := (Nat.cast_nonneg J₀).trans w513829
  have w058584 : k ≤ 4 * k ^ 2 := by nlinarith
  have w303204 : J ≤ 4 * k * J := by nlinarith [(Nat.one_le_cast (α := ℝ)).2 hk]
  have w373745 {F : MvPolynomial ι ℤ} (hF : w439130.v665907 k Q J F) : w439130.v665907 (4 * k ^ 2)
      Q (4 * k * J) F :=
    ⟨hF.1.trans w058584, fun a => (hF.2 a).trans w303204⟩
  obtain ⟨p, hp, w729626, hkp, hF⟩ :=
    h (4 * k * J) z ρ u g (fun l => τ l / (4 * k)) (fun j => γ j / (4 * k)) M (w513829.trans w303204)
      (fun l => ⟨(hz l).1.trans_eq (by field_simp), by rw [div_le_iff₀ hc]; linarith [(hz l).2]⟩)
      (fun i => ⟨w373745 (hρ i).1, (hρ i).2⟩)
      (fun j hj => by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := hu j hj
        refine ⟨fun f => ⟨w373745 (h₁ f).1, (h₁ f).2.1.trans w058584, (h₁ f).2.2.1,
          by linarith [(h₁ f).2.2.2]⟩, h₂, div_nonneg h₃ hc.le, ?_⟩
        have e₁ : γ j / (4 * k) + 1 / ((4 * k ^ 2 : ℕ) : ℝ) = (γ j + 1 / k) / (4 * k) := by
          push_cast
          field_simp
        have e₂ : ∑ f, (g j f : ℝ) * (w439130.v023688 (eval z (u j f)) / (4 * k * J)) =
            (∑ f, (g j f : ℝ) * (w439130.v023688 (eval z (u j f)) / J)) / (4 * k) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun f _ => by
            rw [mul_comm (4 * (k : ℝ)) J, ← div_div, mul_div_assoc]
        rw [e₁, e₂]
        exact div_le_div_of_nonneg_right h₄ hc.le)
      hM (w354958.trans (mul_le_mul (Nat.cast_le.2 w058584) w303204 w847787 (Nat.cast_nonneg _)))
  exact ⟨p, hp, w729626, w058584.trans_lt hkp,
    fun F hF' => hF F (w767548 p _ n w058584 hc _ τ γ _ s hF')⟩

end w403962.w759676
