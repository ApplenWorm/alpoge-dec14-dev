module
public import P.M72557
import P.M35996

@[expose] public section

noncomputable section
namespace w439130.v875870.w037203
open w351061 NumberField Height Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328 w439130.V.w052580
open MvPolynomial

private theorem w077248 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem w568469 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    w854558 g y (0 : K) := by
  classical
  refine ⟨X none, X_ne_zero _, ⟨by rw [totalDegree_X]; exact hg, ?_⟩, by simp⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem w354289 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    w854558 g y (1 : K) := by
  classical
  have w713276 : (Finsupp.single none 1 : Option τ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hs : (X none - 1 : MvPolynomial (Option τ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
    refine (support_sub _ _ _).trans ?_
    rw [support_X, support_one]
    intro a ha
    simp only [Finset.mem_union, Finset.mem_singleton] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ha
  have hc1 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff (Finsupp.single none 1) = 1 := by
    rw [coeff_sub, coeff_X_same, coeff_one, ite_eq_right w713276.symm, sub_zero]
  have hc0 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff 0 = -1 := by
    rw [coeff_sub, coeff_zero_X, coeff_one, ite_eq_left rfl, zero_sub]
  refine ⟨X none - 1, fun h => by simp [h] at hc1, ⟨?_, ?_⟩, by simp⟩
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    omega
  · rw [Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha]; rfl,
      Finset.sum_pair w713276, hc1, hc0]
    calc (1 : ℤ).natAbs + (-1 : ℤ).natAbs = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right two_pos hg

theorem w293780 {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : w260337 g P T) : P.n ≤ g := by
  obtain ⟨hMr, hind, -, -⟩ := hP
  have hT : Function.Injective T := Function.Injective.of_comp hind.injective
  have h0 : ∀ i, T i ≠ 0 := fun i hi => hind.transcendental i (by
    rw [Function.comp_apply, hi, P.x_zero]
    exact isAlgebraic_one)
  have hle : P.n ≤ P.M := by
    simpa using Fintype.card_le_of_injective (fun i => (T i).pred (h0 i))
      fun i j hij => hT (Fin.pred_inj.mp hij)
  omega

theorem w533009 {G : ℕ → ℕ} (hG : w767388 G) (hL : v074912.v602443 G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : w260337 g P T) (hT : w798481.w360299 P T) {b : P.K} {u : Fin P.n → P.K}
    (hb : w854558 g (P.x ∘ T) b) (hu : ∀ i, w854558 g (P.x ∘ T) (u i)) :
    w854558 (G^[3] g) (P.x ∘ T) (P.w965591 u) ∧ w854558 (G^[4] g) (P.x ∘ T) (b * P.w965591 u) := by
  classical
  have hn := w293780 hP
  let E : w198150 := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have h2 : g ≤ G^[2] g := hG.w016201 2 g
  have h3 : g ≤ G^[3] g := hG.w016201 3 g
  have w887369 : ∀ j, E.w889322 g fun i => P.w107538 j (E.y i) := by
    intro j
    refine ⟨by change Fintype.card (Fin P.n) ≤ g; rw [Fintype.card_fin]; exact hn,
      by rw [Fintype.card_fin]; exact hn, fun l => ?_⟩
    have hg : 1 ≤ g := by have := l.pos; omega
    change w854558 g (P.x ∘ T) (P.w107538 j (P.x (T l)))
    rw [hT l j]
    split_ifs
    · exact w354289 _ hg
    · exact w568469 _ hg
  have hdu : ∀ i j, w854558 (G g) (P.x ∘ T) (P.w107538 j (u i)) := fun i j =>
    hL.2.2.2.2.2.2.2.1 E g (P.w107538 j) (u i) (w887369 j) (hu i)
  have hui : ∀ i, w854558 (G g) (P.x ∘ T) (u i)⁻¹ := fun i =>
    (hL.1 E g (u i) (u i) (hu i) (hu i)).2.2.2.1
  have w023342 : ∀ i j, w854558 (G^[2] g) (P.x ∘ T) (P.w107538 j (u i) / u i) := fun i j => by
    rw [div_eq_mul_inv, Function.iterate_succ_apply', Function.iterate_one]
    exact (hL.1 E (G g) _ _ (hdu i j) (hui i)).2.1
  have w083319 : w854558 (G^[3] g) (P.x ∘ T) (P.w965591 u) := by
    rw [Function.iterate_succ_apply']
    exact (hL.2.1 E (G^[2] g) (Fin P.n)).2 _ (by rw [Fintype.card_fin]; omega) fun i j => w023342 i j
  refine ⟨w083319, ?_⟩
  rw [Function.iterate_succ_apply']
  exact (hL.1 E (G^[3] g) _ _ (w077248 h3 hb) w083319).2.1

end w439130.v875870.w037203
