module

public import P.M19020

@[expose] public section

open Filter Topology
noncomputable section
namespace w357961
open v767560
namespace w010284

structure w359103 {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ) :
    Prop where
  bdd : BddAbove (Ψ '' 𝓕)
  mid : ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, ∃ u ∈ 𝓕, (Ψ y + Ψ z) / 2 + Λ * dist (π y) (π z) ^ 2 / 8 - ε ≤ Ψ u

structure w976403 {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ)
    (y : F) : Prop where
  mem : y ∈ 𝓕
  le : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + ε
  w771921 : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + 4 * ε - Λ * dist (π y) (π z) ^ 2 / 4

section Metric
variable {F X : Type} [MetricSpace X] {𝓕 : Set F} {π : F → X} {Λ ε a : ℝ} {Ψ w306442 : F → ℝ} {y y' : F}

theorem w359103.w460425 (h : w359103 𝓕 π Λ ε Ψ) (ne : 𝓕.Nonempty) (hε : 0 < ε) :
    ∃ y, w976403 𝓕 π Λ ε Ψ y := by
  have top : ∀ z ∈ 𝓕, Ψ z ≤ sSup (Ψ '' 𝓕) := fun z hz => le_csSup h.bdd ⟨z, hz, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, w641148⟩ :=
    exists_lt_of_lt_csSup (ne.image Ψ) (sub_lt_self (sSup (Ψ '' 𝓕)) hε)
  refine ⟨y, hy, fun z hz => by linarith [top z hz], fun z hz => ?_⟩
  obtain ⟨u, hu, hmid⟩ := h.mid y hy z hz
  linarith [top u hu]

theorem w976403.w339390 (h : w976403 𝓕 π Λ ε Ψ y) (hΛ : 0 < Λ) {z : F} (hz : z ∈ 𝓕)
    (e : Ψ z = Ψ y) : dist (π y) (π z) ≤ 4 * √(ε / Λ) := by
  have sq : (dist (π y) (π z) / 4) ^ 2 ≤ ε / Λ := by
    rw [le_div_iff₀ hΛ]
    nlinarith [h.w771921 z hz]
  linarith [(le_abs_self _).trans (Real.abs_le_sqrt sq)]

theorem w976403.v591684 (h : w976403 𝓕 π Λ ε Ψ y) (h' : w976403 𝓕 π Λ ε w306442 y') (hΛ : 0 < Λ)
    (hε : 0 ≤ ε) (ha : 0 ≤ a) (w994276 : (Ψ y - w306442 y) - (Ψ y' - w306442 y') ≤ a * dist (π y) (π y')) :
    dist (π y) (π y') ≤ 2 * a / Λ + 4 * √(ε / Λ) := by
  have s1 := h.w771921 y' h'.mem
  have s2 := h'.w771921 y h.mem
  rw [dist_comm (π y')] at s2
  have hr := Real.sq_sqrt (div_nonneg hε hΛ.le)
  have w575353 := Real.sqrt_nonneg (ε / Λ)
  generalize dist (π y) (π y') = d at *
  generalize √(ε / Λ) = r at *
  have key : Λ * d ^ 2 ≤ 2 * a * d + 16 * (Λ * r ^ 2) := by
    rw [hr, mul_div_cancel₀ _ hΛ.ne']
    linarith
  have main : d * Λ ≤ 2 * a + 4 * r * Λ := by
    by_contra! hlt
    have w485701 : 4 * r ≤ d := by nlinarith
    have d0 : 0 < d := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left hlt d0,
      mul_le_mul_of_nonneg_left w485701 (by positivity : 0 ≤ 4 * r * Λ)]
  rw [div_add' _ _ _ hΛ.ne', le_div_iff₀ hΛ]
  linarith

end Metric

variable {X : Type} [MetricSpace X] [v767560 X] [MulAction (w354531 v642603) X]
  [IsIsometricSMul (w354531 v642603) X]
  (fix : (MulAction.fixedPoints (w354531 v642603) X).Nonempty)
include fix

theorem w239759 (Z : v973332 v642603) (p : X) : proj (w547644 X Z) p ∈ w547644 X Z :=
  w441289 (w025697 fix Z) p

theorem w602099 (Z : v973332 v642603) (p q : X) :
    dist p (proj (w547644 X Z) p) ≤ dist p q + dist q (proj (w547644 X Z) q) :=
  (w655158 (w025697 fix Z) p (w239759 fix Z q)).trans (dist_triangle _ _ _)

theorem w990813 {β : Type} (J : β → Finset v642603) (p : X) {s : Finset β} (hs : s.Nonempty) :
    dist p (proj (w547644 X (w253013 (s.inf' hs J))) p) ^ 2 ≤
      ∑ i ∈ s, dist p (proj (w547644 X (w253013 (J i))) p) ^ 2 := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    rw [Finset.inf'_cons hs, Finset.sum_cons, Finset.inf_eq_inter]
    exact (w184729 fix _ _ p).trans (add_le_add le_rfl ih)

omit fix in
theorem w656693 {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] {I : β → Finset v642603}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) :
    Finset.univ.inf' Finset.univ_nonempty (fun i => (Finset.univ.erase i).biUnion I) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun n hn => ?_
  have all : ∀ i, ∃ j, j ≠ i ∧ n ∈ I j := fun i => by
    simpa using Finset.mem_of_subset (Finset.inf'_le _ (Finset.mem_univ i)) hn
  obtain ⟨j, -, hj⟩ := all (Classical.arbitrary β)
  obtain ⟨k, hkj, hk⟩ := all j
  exact Finset.disjoint_left.1 (hI hkj) hk hj

theorem w000990 {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]
    {I : β → Finset v642603} (hI : Pairwise fun i j => Disjoint (I i) (I j)) {𝓕 : Set X}
    (ne : 𝓕.Nonempty) {π : X → X}
    (smul_mem : ∀ g : w354531 v642603, ∀ y ∈ 𝓕, g • y ∈ 𝓕) (w574827 : ∀ (g : w354531 v642603) y, π (g • y) = g • π y)
    {Λ ε a : ℝ} (hΛ : 0 < Λ) (hε : 0 < ε) (ha : 0 ≤ a) {Ψ : Finset β → X → ℝ}
    (w075877 : ∀ s, w359103 𝓕 π Λ ε (Ψ s))
    (inv : ∀ s, ∀ g ∈ w006465 (w253013 (s.biUnion I)), ∀ y ∈ 𝓕, Ψ s (g • y) = Ψ s y)
    (w994276 : ∀ i, ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, (Ψ .univ y - Ψ (Finset.univ.erase i) y) -
      (Ψ .univ z - Ψ (Finset.univ.erase i) z) ≤ a * dist (π y) (π z)) :
    ∃ y ∈ 𝓕, (∀ z ∈ 𝓕, Ψ .univ z ≤ Ψ .univ y + ε) ∧ ∃ q ∈ MulAction.fixedPoints (w354531 v642603) X,
      dist (π y) q ^ 2 ≤ Fintype.card β * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 := by
  obtain ⟨y, hy⟩ := (w075877 .univ).w460425 ne hε
  have w305471 : ∀ i, dist (π y) (proj (w547644 X (w253013 ((Finset.univ.erase i).biUnion I))) (π y)) ≤
      2 * a / Λ + 8 * √(ε / Λ) := fun i => by
    obtain ⟨y', hy'⟩ := (w075877 (Finset.univ.erase i)).w460425 ne hε
    have orbit := w339159 fix (w253013 ((Finset.univ.erase i).biUnion I)) (π y')
      (4 * √(ε / Λ)) fun g hg => by
        rw [← w574827, dist_comm]
        exact hy'.w339390 hΛ (smul_mem g y' hy'.mem) (inv _ g hg y' hy'.mem)
    linarith [w602099 fix (w253013 ((Finset.univ.erase i).biUnion I)) (π y) (π y'),
      hy.v591684 hy' hΛ hε.le ha (w994276 i y hy.mem y' hy'.mem)]
  refine ⟨y, hy.mem, hy.le, proj (w547644 X (w253013 ∅)) (π y), ?_, ?_⟩
  · rw [← w066851]
    exact w239759 fix _ _
  have w410163 := w990813 fix (fun i => (Finset.univ.erase i).biUnion I) (π y) Finset.univ_nonempty
  rw [w656693 hI] at w410163
  refine w410163.trans ((Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (w305471 i) 2).trans ?_)
  simp

end w010284
end w357961
