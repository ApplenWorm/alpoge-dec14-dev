module

public import P.M19020

@[expose] public section

open Filter Topology
noncomputable section
namespace w357961
open v767560
namespace w010284

structure w359103 {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ) : Prop where
  bdd : BddAbove (Ψ '' 𝓕)
  mid : ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, ∃ u ∈ 𝓕, (Ψ y + Ψ z) / 2 + Λ * dist (π y) (π z) ^ 2 / 8 - ε ≤ Ψ u

structure w976403 {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ) (y : F) : Prop where
  mem : y ∈ 𝓕
  le : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + ε
  w771921 : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + 4 * ε - Λ * dist (π y) (π z) ^ 2 / 4

section Metric
variable {F X : Type} [MetricSpace X] {𝓕 : Set F} {π : F → X} {Λ ε a : ℝ} {Ψ w306442 : F → ℝ} {y y' : F}

theorem w359103.w460425 (h : w359103 𝓕 π Λ ε Ψ) (ne : 𝓕.Nonempty) (hε : 0 < ε) :
    ∃ y, w976403 𝓕 π Λ ε Ψ y := by
  obtain ⟨_, ⟨y, hy, rfl⟩, w305471⟩ := exists_lt_of_lt_csSup (ne.image Ψ) (sub_lt_self (sSup (Ψ '' 𝓕)) hε)
  have le : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + ε := fun z hz => by linarith [le_csSup h.bdd ⟨z, hz, rfl⟩]
  refine ⟨y, hy, le, fun z hz => ?_⟩
  obtain ⟨u, hu, mid⟩ := h.mid y hy z hz
  linarith [le u hu]

theorem w976403.w339390 (h : w976403 𝓕 π Λ ε Ψ y) (hΛ : 0 < Λ) {z : F} (hz : z ∈ 𝓕) (e : Ψ z = Ψ y) :
    dist (π y) (π z) ≤ 4 * √(ε / Λ) := by
  have w771921 := h.w771921 z hz
  have : (dist (π y) (π z) / 4) ^ 2 ≤ ε / Λ := by rw [le_div_iff₀ hΛ]; linarith
  linarith [Real.le_sqrt_of_sq_le this]

theorem w976403.v591684 (h : w976403 𝓕 π Λ ε Ψ y) (h' : w976403 𝓕 π Λ ε w306442 y') (hΛ : 0 < Λ) (hε : 0 ≤ ε)
    (ha : 0 ≤ a) (w994276 : (Ψ y - w306442 y) - (Ψ y' - w306442 y') ≤ a * dist (π y) (π y')) :
    dist (π y) (π y') ≤ 2 * a / Λ + 4 * √(ε / Λ) := by
  have s₁ := h.w771921 y' h'.mem
  have s₂ := h'.w771921 y h.mem
  rw [dist_comm] at s₂
  set t := dist (π y) (π y')
  set e := √(ε / Λ)
  set α := a / Λ
  have he : e ^ 2 * Λ = ε := by rw [Real.sq_sqrt (div_nonneg hε hΛ.le), div_mul_cancel₀ _ hΛ.ne']
  have hα : α * Λ = a := div_mul_cancel₀ _ hΛ.ne'
  have w098123 : t ^ 2 ≤ 2 * α * t + (4 * e) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hΛ
    rw [show (2 * α * t + (4 * e) ^ 2) * Λ = 2 * (α * Λ) * t + 16 * (e ^ 2 * Λ) by ring, he, hα]
    linarith
  have e0 : 0 ≤ e := Real.sqrt_nonneg _
  have α0 : 0 ≤ α := div_nonneg ha hΛ.le
  rw [mul_div_assoc]
  by_contra! w641148
  nlinarith [mul_pos (sub_pos.2 w641148) (show 0 < t + 4 * e by linarith), mul_nonneg α0 e0]
end Metric

variable {X : Type} [MetricSpace X] [v767560 X] [MulAction (w354531 v642603) X] [IsIsometricSMul (w354531 v642603) X]
  (fix : (MulAction.fixedPoints (w354531 v642603) X).Nonempty)
include fix

theorem w239759 (Z : v973332 v642603) (p : X) : proj (w547644 X Z) p ∈ w547644 X Z :=
  ((w615601 _ p).choose_spec (w025697 fix Z)).1

theorem w602099 (Z : v973332 v642603) (p q : X) :
    dist p (proj (w547644 X Z) p) ≤ dist p q + dist q (proj (w547644 X Z) q) := by
  have w305471 := ((w615601 _ p).choose_spec (w025697 fix Z)).2 _ (w239759 fix Z q)
  refine le_trans ((sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_) (dist_triangle p q _)
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) w305471

theorem w990813 {β : Type} (J : β → Finset v642603) (p : X) {s : Finset β} (hs : s.Nonempty) :
    dist p (proj (w547644 X (w253013 (s.inf' hs J))) p) ^ 2 ≤ ∑ i ∈ s, dist p (proj (w547644 X (w253013 (J i))) p) ^ 2 := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    rw [Finset.inf'_cons hs, Finset.sum_cons]
    exact (w184729 fix _ _ p).trans (add_le_add le_rfl ih)

omit fix in
theorem w656693 {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] {I : β → Finset v642603}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) :
    Finset.univ.inf' Finset.univ_nonempty (fun i => (Finset.univ.erase i).biUnion I) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun n hn => ?_
  have all : ∀ i, ∃ j ≠ i, n ∈ I j := fun i => by
    simpa using Finset.inf'_le (fun i => (Finset.univ.erase i).biUnion I) (Finset.mem_univ i) hn
  obtain ⟨j, -, hj⟩ := all (Classical.arbitrary β)
  obtain ⟨k, ne, hk⟩ := all j
  exact Finset.disjoint_left.1 (hI ne) hk hj

theorem w000990 {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] {I : β → Finset v642603}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) {𝓕 : Set X} (ne : 𝓕.Nonempty) {π : X → X}
    (smul_mem : ∀ g : w354531 v642603, ∀ y ∈ 𝓕, g • y ∈ 𝓕) (w574827 : ∀ (g : w354531 v642603) y, π (g • y) = g • π y)
    {Λ ε a : ℝ} (hΛ : 0 < Λ) (hε : 0 < ε) (ha : 0 ≤ a) {Ψ : Finset β → X → ℝ}
    (w075877 : ∀ s, w359103 𝓕 π Λ ε (Ψ s))
    (inv : ∀ s, ∀ g ∈ w006465 (w253013 (s.biUnion I)), ∀ y ∈ 𝓕, Ψ s (g • y) = Ψ s y)
    (w994276 : ∀ i, ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, (Ψ .univ y - Ψ (Finset.univ.erase i) y) -
      (Ψ .univ z - Ψ (Finset.univ.erase i) z) ≤ a * dist (π y) (π z)) :
    ∃ y ∈ 𝓕, (∀ z ∈ 𝓕, Ψ .univ z ≤ Ψ .univ y + ε) ∧ ∃ q ∈ MulAction.fixedPoints (w354531 v642603) X,
      dist (π y) q ^ 2 ≤ Fintype.card β * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 := by
  choose y hy using fun s => (w075877 s).w460425 ne hε
  have orbit : ∀ s, dist (π (y s)) (proj (w547644 X (w253013 (s.biUnion I))) (π (y s))) ≤ 4 * √(ε / Λ) := fun s =>
    w339159 fix _ _ _ fun g hg => by
      rw [← w574827, dist_comm]
      exact (hy s).w339390 hΛ (smul_mem g _ (hy s).mem) (inv s g hg _ (hy s).mem)
  refine ⟨y .univ, (hy _).mem, (hy _).le, proj (w547644 X (w253013 ∅)) (π (y .univ)),
    w066851 (X := X) ▸ w239759 fix _ _, ?_⟩
  rw [← w656693 hI, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (w990813 fix _ _ _).trans (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg ?_ 2)
  have w305471 := (hy .univ).v591684 (hy (Finset.univ.erase i)) hΛ hε.le ha (w994276 i _ (hy _).mem _ (hy _).mem)
  linarith [w602099 fix (w253013 ((Finset.univ.erase i).biUnion I)) (π (y .univ))
    (π (y (Finset.univ.erase i))), orbit (Finset.univ.erase i)]

end w010284
end w357961
