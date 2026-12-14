import P.M17190

noncomputable section

open MeasureTheory Set Filter Topology

namespace w439130.w705092.v262492
open w772194 (v506607)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private def v524605 (U : w166840 X (n + 1)) (Λ : X → ℝ) (μ : ℕ) {r : ℕ} (ξ : Fin r → v506607 (n + 1)) : Prop :=
  ∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0 ∧ ∃ k : ℕ, 0 < k ∧ ∃ σ ∈ U.v832321 ((k : ℝ) • Λ),
    (∀ x ∈ U.v288850 (ξ i), σ x ≠ 0) ∧ ∀ j < i, U.w138053 σ (ξ j) (k * μ)

omit [TopologicalSpace X] in
private lemma w847692 {U : w166840 X (n + 1)} {σ : X → ℂ} {ξ : v506607 (n + 1)} {m : ℕ}
    (h : U.w138053 σ ξ m) (hm : 0 < m) : ∀ x ∈ U.v288850 ξ, σ x = 0 := by
  obtain ⟨C, hC⟩ := h
  intro x hx
  have := hC.self_of_nhds x hx
  rw [sub_self, norm_zero, zero_pow hm.ne', mul_zero] at this
  exact norm_le_zero_iff.mp this

private lemma w821556 {U : w166840 X (n + 1)} {Λ : X → ℝ} {μ r : ℕ} {ξ : Fin r → v506607 (n + 1)}
    (hξ : v524605 U Λ μ ξ) {η : v506607 (n + 1)} (hη : MvPolynomial.eval η U.Δ ≠ 0) {k : ℕ} (hk : 0 < k)
    {σ : X → ℂ} (hσ : σ ∈ U.v832321 ((k : ℝ) • Λ)) (w713276 : ∀ x ∈ U.v288850 η, σ x ≠ 0)
    (w307406 : ∀ j, U.w138053 σ (ξ j) (k * μ)) :
    v524605 U Λ μ (Fin.snoc ξ η : Fin (r + 1) → v506607 (n + 1)) := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    refine ⟨hη, k, hk, σ, hσ, w713276, fun j hj => ?_⟩
    induction j using Fin.lastCases with
    | last => exact absurd hj (lt_irrefl _)
    | cast j => simpa only [Fin.snoc_castSucc] using w307406 j
  | cast i =>
    obtain ⟨hi, k', hk', σ', hσ', hne', w901158⟩ := hξ i
    simp only [Fin.snoc_castSucc]
    refine ⟨hi, k', hk', σ', hσ', hne', fun j hj => ?_⟩
    induction j using Fin.lastCases with
    | last => exact absurd hj (not_lt.mpr (Fin.castSucc_lt_last i).le)
    | cast j => simpa only [Fin.snoc_castSucc] using w901158 j (Fin.castSucc_lt_castSucc_iff.mp hj)

theorem w953900 : w933543 := by
  intro l _ w982678 n μ X _ U Λ hU hΛ hμ
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have w291618 := l.w793227 (n + 1) X U hU.1
  have w541364 : MvPolynomial.eval (U.p x₀) U.Δ ≠ 0 := hU.1.2.1 x₀ hx₀
  have w795580 : 0 < U.v957260 := by
    rw [← w291618.2.1 _ w541364]
    exact (Set.ncard_pos (hU.1.2.2.2 _)).mpr ⟨x₀, hx₀, rfl⟩
  have w423081 : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (U.v288850 ξ).Nonempty := fun ξ hξ =>
    Set.nonempty_of_ncard_ne_zero (by rw [w291618.2.1 ξ hξ]; exact w795580.ne')
  have w968821 : ∀ r (ξ : Fin r → v506607 (n + 1)), v524605 U Λ μ ξ →
      r ≤ ⌈U.w907786 (Λ + (μ : ℝ) • U.α)⌉₊ := by
    intro r ξ h
    have h1 := w982678 n μ r X U Λ ξ hU hΛ h
    have hpos : (1 : ℝ) ≤ U.v957260 * μ ^ (n + 1) := by
      have : 1 ≤ U.v957260 * μ ^ (n + 1) :=
        Nat.one_le_iff_ne_zero.mpr (mul_ne_zero w795580.ne' (pow_ne_zero _ hμ.ne'))
      exact_mod_cast this
    have : (r : ℝ) ≤ ⌈U.w907786 (Λ + (μ : ℝ) • U.α)⌉₊ :=
      calc (r : ℝ) = r * 1 := (mul_one _).symm
        _ ≤ r * (U.v957260 * μ ^ (n + 1)) := by gcongr
        _ = r * U.v957260 * μ ^ (n + 1) := by ring
        _ ≤ U.w907786 (Λ + (μ : ℝ) • U.α) := h1
        _ ≤ ⌈U.w907786 (Λ + (μ : ℝ) • U.α)⌉₊ := Nat.le_ceil _
    exact_mod_cast this
  let S := {r : ℕ | ∃ ξ : Fin r → v506607 (n + 1), v524605 U Λ μ ξ}
  have hS0 : 0 ∈ S := ⟨Fin.elim0, fun i => i.elim0⟩
  have w773264 : BddAbove S := ⟨_, fun r ⟨ξ, h⟩ => w968821 r ξ h⟩
  obtain ⟨ξ, hξ⟩ := Nat.sSup_mem ⟨0, hS0⟩ w773264
  refine ⟨sSup S, ξ, ?_, fun i => (hξ i).1, w982678 n μ _ X U Λ ξ hU hΛ hξ, ?_⟩
  · have key : ∀ i j, i < j → ξ i ≠ ξ j := by
      intro i j h hij
      obtain ⟨hΔ, k, hk, σ, -, hσ, w573381⟩ := hξ j
      obtain ⟨x, hx⟩ := w423081 _ hΔ
      exact hσ x hx (w847692 (w573381 i h) (Nat.mul_pos hk hμ) x (hij ▸ hx))
    intro i j hij
    by_contra w713276
    rcases lt_or_gt_of_ne w713276 with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  · intro k hk σ hσ w307406
    by_contra w732630
    have hsupp : ∃ x ∈ U.Ω, σ x ≠ 0 := by
      by_contra w264725
      push Not at w264725
      apply w732630
      funext x
      by_cases hx : x ∈ U.Ω
      · exact w264725 x hx
      · exact hσ.2.1 x hx
    have w532567 := (w291618.2.2.2.2.2.2.1 hU.2.isPreconnected σ hσ.1 hsupp).2
    have hO : IsOpen {η : v506607 (n + 1) | MvPolynomial.eval η U.Δ ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
    have w672135 := (hO.measure_pos volume ⟨U.p x₀, w541364⟩).ne'
    obtain ⟨η, w293111, w010039⟩ : ({η : v506607 (n + 1) | MvPolynomial.eval η U.Δ ≠ 0} \
        U.p '' {x ∈ U.Ω | σ x = 0}).Nonempty :=
      nonempty_of_measure_ne_zero (by rwa [measure_sdiff_null w532567])
    have w855606 := w821556 hξ w293111 hk hσ (fun x hx h0 => w010039 ⟨x, ⟨hx.1, h0⟩, hx.2⟩) w307406
    have := le_csSup w773264 ⟨_, w855606⟩
    omega

end w439130.w705092.v262492
