module
public import P.M39855
public import P.M25117
public import P.M71243

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial w439130.w250134.w274735
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [w523590 k K]
  [CharP K p] [CommRing A] [Algebra (w274735 p k) A] {σ : v088177} {x : σ.w420227 → w274735 p k}
  {M : w794575 p k K A} {z : A}
  {β : w609803 σ} {y : β.w204133 → w274735 p k}

open v088177 w609803

namespace v088177.w776175

omit [IsAlgClosed k] [w523590 k K] [CharP K p] in
theorem w336769 (M : w794575 p k K A) (y : β.w204133 → w274735 p k) :
    M.red (aeval M.coord (w270279 y)) = aeval M.v929462 (w270279 (w356867 y)) := by
  rw [M.w345017, ← w926879]

omit [Fact p.Prime] [IsAlgClosed k] [w523590 k K] [CharP K p] in
private theorem w034843 {P : v921748 k K} {t : K} (ht : P.1 t ≤ 1) (f : k[X]) : P.1 (aeval t f) ≤ 1 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hf hg)
  | monomial n a =>
    rw [aeval_monomial, map_mul, map_pow]
    exact mul_le_one' (w425345 P a) (pow_le_one' ht n)

variable (h : w776175 x M z) (hy : v782116 y x)
include h

omit [CharP K p] in
private theorem w696971 {c : σ.Γ} {P : v921748 k K} (hc : (h.w667821 c).w767388 P) (s : σ.w380327) :
    P.1 (σ.w000012 M.v929462 (M.red z) (w399135 (w356867 x)) (w872776 (w356867 x)) s) =
      P.1 (M.red (aevalAeval (h.w667821 c).x (h.w667821 c).y (w136368 x c s))) *
        WithZero.exp (((σ.wt s : ℤ) • w963748 k M.v929462) P) := by
  rw [h.w630916.value c s, h.w630916.tov420879.w915059.w593506 ((h.w765298 c P).1 hc),
    M.w920808, h.w090643, h.w130386, w993234]

omit [CharP K p] in
private theorem v491841 {c : σ.Γ} {P : v921748 k K} (hc : (h.w667821 c).w767388 P) (s : σ.w380327) :
    P.1 (M.red (aevalAeval (h.w667821 c).x (h.w667821 c).y (w136368 x c s))) = 1 ↔
      w279540 ((σ.wt s : ℤ) • w963748 k M.v929462)
        (σ.w000012 M.v929462 (M.red z) (w399135 (w356867 x)) (w872776 (w356867 x)) s) P := by
  rw [w279540, h.w696971 hc s]
  constructor
  · intro e
    rw [e, one_mul]
  · intro e
    exact (mul_eq_right₀ WithZero.exp_ne_zero).1 e

omit [CharP K p] [IsAlgClosed k] [w523590 k K] h in
private theorem w165907 (c : σ.Γ) (j : Fin 3) :
    σ.w000012 M.v929462 (M.red z) (w399135 (w356867 x)) (w872776 (w356867 x)) (σ.s c j) =
      σ.w462496 M.v929462 (M.red z) (w399135 (w356867 x)) (w872776 (w356867 x)) c j := by
  change σ.w777204 _ _ _ (σ.wt (σ.s c j)) _ = σ.w777204 _ _ _ 4 _
  rw [σ.w778034]

omit [CharP K p] in
private theorem w715976 {c : σ.Γ} {P : v921748 k K} (hc : (h.w667821 c).w767388 P) (j : Fin 3) :
    P.1 (M.red (aevalAeval (h.w667821 c).x (h.w667821 c).y (w136368 x c (σ.s σ.w827718 j)))) = 1 ↔
      w279540 (((4 : ℕ) : ℤ) • w963748 k M.v929462)
        (σ.w462496 M.v929462 (M.red z) (w399135 (w356867 x)) (w872776 (w356867 x)) σ.w827718 j)
        P := by
  rw [h.v491841 hc, σ.w778034, w165907]

theorem w408226 {P : v921748 k K} (hP : P.1 M.v929462 ≤ 1) : M.coord ∈ M.w557198 (w186083 x M.coord z) P := by
  obtain ⟨c, hc⟩ := h.w284972 P
  have hA := h.w630916.tov420879
  have hex := ((hA.w667821 σ.w827718).tow449565.w709603 P).1
    (by rw [← w940468, hA.w598979]; exact hP)
  have hmul := h.w253531 c σ.w827718
  rw [h.w701259.1] at hmul
  exact w794575.w389495 (hc.w729564 _) ((h.w715976 hc 0).2 hex)
    (hc.w729564 _) hmul

include hy

omit [CharP K p] in
theorem w409720 : β.w565711 M.v929462
    (σ.w000012 M.v929462 (M.red z) (w399135 (w356867 x)) (w872776 (w356867 x)))
    (w270279 (w356867 y)) (w527508 (w356867 y)) :=
  (hy.map w038842).w409720 h.w630916

theorem w989038 (i : Fin β.r) {P : v921748 k K}
    (hP : P.1 (M.red (aeval M.coord (w270279 y)) - algebraMap k K (w038842 (w527508 y i))) < 1) :
    M.w611105 (w186083 x M.coord z) P
      (aeval M.coord (w270279 y) - algebraMap (w274735 p k) A (w527508 y i)) := by
  rw [w336769] at hP
  obtain ⟨e, -, -, w707163, w727716, htop, hbot⟩ := (h.w409720 hy).w825250 P i hP
  obtain ⟨c, hc⟩ := h.w284972 P
  obtain ⟨κ, hκ, w573381⟩ := h.w188078 c
  have hfac : (aeval M.coord (w270279 y) - algebraMap (w274735 p k) A (w527508 y i)) *
      aevalAeval (h.w667821 c).x (h.w667821 c).y (w136368 x c (β.bot i e)) =
      aevalAeval (h.w667821 c).x (h.w667821 c).y (w136368 x c (β.top i e)) *
        aevalAeval (h.w667821 c).x (h.w667821 c).y (w136368 x c β.eta) ^ (e.val + 1) := by
    obtain ⟨q, hq⟩ := hy.identities.factor i e
    have e0 := congrArg (aevalAeval M.coord z) hq
    rw [map_sub, map_mul (aevalAeval M.coord z) (w197318 x), h.aeval_eq_zero, zero_mul, sub_eq_zero] at e0
    simp only [map_mul, map_pow, w573381, aevalAeval_C, map_sub, aeval_C, β.w935412] at e0
    refine (hκ.pow (σ.wt (β.bot i e))).mul_right_cancel ?_
    rw [β.w935412]
    linear_combination e0
  have hw := h.w696971 hc β.eta
  have w019127 : M.red (aevalAeval (h.w667821 c).x (h.w667821 c).y (w136368 x c β.eta)) ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hw
    exact w707163 ((Valuation.zero_iff _).1 hw)
  have w081952 : P.v121985 (M.red (aevalAeval (h.w667821 c).x (h.w667821 c).y (w136368 x c β.eta))) ≤ 1 := by
    rw [P.w719894 w707163, P.w719894 w019127, ← WithZero.exp_add] at hw
    have := WithZero.exp_injective hw
    simp only [Finsupp.smul_apply, smul_eq_mul] at this
    linarith
  exact w794575.w502175 hfac (hc.w729564 _) ((h.v491841 hc _).2 hbot)
    (hc.w729564 _) ((h.v491841 hc _).2 htop) (hc.w729564 _) w019127 w081952

omit hy in
theorem w488189 (y : β.w204133 → w274735 p k) {P : v921748 k K} (hP : 1 < P.1 M.v929462) :
    M.w611105 (w186083 x M.coord z) P (aeval M.coord (w270279 y)) := by
  have hA := h.w630916.tov420879
  obtain ⟨c, hc⟩ := h.w284972 P
  have hmul : M.coord * aevalAeval (h.w667821 c).x (h.w667821 c).y (w136368 x c (σ.s σ.w827718 0)) =
      aevalAeval (h.w667821 c).x (h.w667821 c).y (w136368 x c (σ.s σ.w827718 1)) := by
    have hm := h.w253531 c σ.w827718
    rwa [h.w701259.1] at hm
  have hex := ((hA.w667821 σ.w827718).tow449565.free P).resolve_left fun e => (not_le.2 hP) (by
    rw [← hA.w598979]
    exact ((hA.w667821 σ.w827718).tow449565.w709603 P).2 e)
  have h1 := (h.w715976 hc 1).2 hex
  have hN1 : IsUnit (aevalAeval (h.w667821 c).x (h.w667821 c).y (w136368 x c (σ.s σ.w827718 1))) :=
    M.w945283 _ fun e => by rw [e, map_zero] at h1; exact zero_ne_one h1
  have huw : M.coord * (aevalAeval (h.w667821 c).x (h.w667821 c).y (w136368 x c (σ.s σ.w827718 0)) *
      Ring.inverse (aevalAeval (h.w667821 c).x (h.w667821 c).y (w136368 x c (σ.s σ.w827718 1)))) = 1 := by
    rw [← mul_assoc, hmul, Ring.mul_inverse_cancel _ hN1]
  have hw := w794575.w389495 (hc.w729564 _) h1 (hc.w729564 _)
    (u := aevalAeval (h.w667821 c).x (h.w667821 c).y (w136368 x c (σ.s σ.w827718 0)) *
      Ring.inverse (aevalAeval (h.w667821 c).x (h.w667821 c).y (w136368 x c (σ.s σ.w827718 1))))
    (by rw [mul_assoc, Ring.inverse_mul_cancel _ hN1, mul_one])
  have hrw := eq_inv_of_mul_eq_one_right (by rw [← map_mul, huw, map_one] : M.red M.coord * M.red _ = 1)
  have w218222 : M.v929462 ≠ 0 := fun e => by simp [e] at hP
  refine w794575.w019970 huw hw ?_ (w794575.w428459 hw ?_ ?_) (w312038 y)
  · rw [hrw, map_inv₀]
    exact inv_lt_one_of_one_lt₀ hP
  · rw [hrw]
    exact inv_ne_zero w218222
  · rw [hrw, ← zpow_neg_one, P.w674486]
    have := hA.w595605 P
    linarith

theorem w900932 (hk : w368040 k (σ.w095456 * β.d)) (F : w901597 M (w186083 x M.coord z))
    {f : K} (hf : f ∈ w943667 k M.v929462 (p + 1)) :
    F.w342140 f = ∑ i, w081683 k (aeval M.v929462 (w270279 (w356867 y)))
      (w222366 (aeval M.v929462 (w270279 (w356867 y))) (w038842 (w527508 y i))
        (f / w093574 k M.v929462 (aeval M.v929462 (w270279 (w356867 y))) ^ (p + 1) *
          w645089 (w527508 y i) (aeval M.v929462 (w270279 (w356867 y))))) := by
  have hB := h.w409720 hy
  have w579870 := β.d_pos
  have hn := σ.w234588
  have hξ : ∀ P : v921748 k K, P.1 (M.red (aeval M.coord (w270279 y))) ≤ 1 → P.1 M.v929462 ≤ 1 := by
    intro P ht
    by_contra hP
    have h1 := (hB.infinity P hP).2
    rw [w336769] at ht
    have := (P.w866371 _).2 ht
    omega
  rw [← w336769 M y]
  refine F.w792952 h.w346957 h.w705138 (by rw [w336769]; exact hB.w346957)
    hB.injective (fun i P hP => ⟨h.w989038 hy i hP, ?_⟩)
    (fun P hP => ⟨h.w488189 y (lt_of_not_ge fun c => (not_le.2 hP) ?_), ?_⟩)
    (fun P h1 hP => ⟨?_, ?_⟩) hf
  · rw [w336769] at hP ⊢
    obtain ⟨e, he, -⟩ := hB.w825250 P i hP
    have := hk (e.val + 1) (Nat.succ_pos _) (by have := e.isLt; omega)
    have w681963 : P.v121985 (aeval M.v929462 (w270279 (w356867 y)) - algebraMap k K (w038842 (y (.value i)))) =
        e.val + 1 := he
    rw [w681963]
    exact_mod_cast this
  · rw [w336769]
    exact w034843 c _
  · have hP' : ¬P.1 M.v929462 ≤ 1 := fun c => (not_le.2 hP) (by rw [w336769]; exact w034843 c _)
    rw [w336769, (hB.infinity P hP').2]
    have := hk β.d w579870 (Nat.le_mul_of_pos_left _ (by omega))
    push_cast
    exact neg_ne_zero.2 this
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.2 (h.w408226 (hξ P hP))) (aeval_mem_adjoin_singleton _ _)
  · have hs : w903725 k (M.red (aeval M.coord (w270279 y))) := by rw [w336769]; exact hB.w346957
    rw [w038727 hs P, w336769]
    refine hB.w595605 P (hξ P hP) fun i => ?_
    have := (h1 i).ge
    rw [w336769] at this
    exact not_lt.2 this

end v088177.w776175

end w439130.w250134
