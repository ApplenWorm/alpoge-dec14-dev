module
public import P.M19990
import P.M81379

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v074912
open MvPolynomial

open w439130.w966260.w930355 (w526300 w856059 w289370 w748342 w473754 w192587)

namespace w027337

theorem w586498 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : v992012 e P) :
    v992012 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w248387 {σ : Type} {e e' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : v992012 e P) (hQ : v992012 e' Q) :
    v992012 (e + e') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  rw [pow_add]
  exact (w748342 P Q).trans (Nat.mul_le_mul hP.2 hQ.2)

theorem w266155 {σ : Type} {e : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 e P) (k : ℕ) :
    v992012 (k * e) (P ^ k) := by
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1), ?_⟩
  rw [mul_comm k e, pow_mul]
  exact (w473754 P k).trans (Nat.pow_le_pow_left hP.2 k)

theorem w524220 {σ ι : Type} [Fintype ι] (f : ι → MvPolynomial σ ℤ) {e : ℕ} (hf : ∀ i, v992012 e (f i)) :
    v992012 (Fintype.card ι * e) (∏ i, f i) := by
  refine ⟨(totalDegree_finsetProd _ f).trans ?_, ?_⟩
  · calc ∑ i, (f i).totalDegree ≤ ∑ _i : ι, e := Finset.sum_le_sum fun i _ => (hf i).1
      _ = Fintype.card ι * e := by simp
  · refine (w192587 Finset.univ f).trans ?_
    calc ∏ i, w526300 (f i) ≤ ∏ _i : ι, 2 ^ e := Finset.prod_le_prod fun i _ => (hf i).2
      _ = 2 ^ (Fintype.card ι * e) := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]

theorem w804609 {R K : Type} [CommRing R] [CommRing K] (f : R →+* K) {W : Polynomial R}
    (hW : W.Monic) {g : ℕ} (hd : W.natDegree ≤ g) {t : K} (ht : W.eval₂ f t = 0) (k : ℕ) :
    t ^ k = ∑ j : Fin (g + 1), f ((Polynomial.X ^ k %ₘ W).coeff j) * t ^ (j : ℕ) := by
  have h : (Polynomial.X ^ k : Polynomial R).eval₂ f t = (Polynomial.X ^ k %ₘ W).eval₂ f t := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div (Polynomial.X ^ k) W]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, ht, zero_mul, add_zero]
  rw [Polynomial.eval₂_X_pow] at h
  rw [h, Polynomial.eval₂_eq_sum_range' f
    ((Polynomial.natDegree_modByMonic_le _ hW).trans_lt (Nat.lt_succ_of_le hd)) t]
  exact (Fin.sum_univ_eq_sum_range (fun j => f ((Polynomial.X ^ k %ₘ W).coeff j) * t ^ j) (g + 1)).symm

theorem w734961 (g : ℕ) : w734277 g = w002986 g * w002986 g := by
  unfold w734277 w002986
  rw [← pow_add]
  congr 1
  ring

theorem w101561 (g : ℕ) : g * g * g + g * g + 3 * g ≤ w002986 g := by
  unfold w002986
  have h : (4 * (g + 1)) ^ 3 = 64 * (g * g * g) + 192 * (g * g) + 192 * g + 64 := by ring
  calc g * g * g + g * g + 3 * g ≤ (4 * (g + 1)) ^ 3 := by rw [h]; linarith [Nat.zero_le (g * g * g), Nat.zero_le (g * g)]
    _ ≤ (4 * (g + 1)) ^ (4 * g + 4) := Nat.pow_le_pow_right (by omega) (by omega)

theorem w951967 (g : ℕ) : (g + 1) ^ (4 * g) * 4 ≤ w002986 g := by
  unfold w002986
  calc (g + 1) ^ (4 * g) * 4 ≤ (4 * (g + 1)) ^ (4 * g) * (4 * (g + 1)) ^ 4 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
          ((show 4 ≤ 4 * (g + 1) by omega).trans (Nat.le_self_pow (by norm_num) _))
    _ = (4 * (g + 1)) ^ (4 * g + 4) := by rw [← pow_add]

theorem w543458 {n m g : ℕ} (hnm : n < m) (w575453 : m ≤ g) :
    2 * (g + 1) ^ m * (g * (g * w002986 g + (g * g + 1) * w002986 g) + 1) ^ n <
      (w002986 g + 1) ^ m := by
  have h4 := w951967 g
  generalize w002986 g = D at *
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hpos : 0 < (g + 1) ^ (4 * g) := by positivity
  have hD : 1 ≤ D := by linarith
  have hs : g * (g * D + (g * g + 1) * D) + 1 ≤ (g + 1) ^ 3 * D := by
    have e : (g + 1) ^ 3 * D = g * (g * D + (g * g + 1) * D) + D * (2 * g * g + 2 * g + 1) := by ring
    have h1 : 1 ≤ D * (2 * g * g + 2 * g + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [e]; linarith
  have hlt : 2 * (g + 1) ^ (4 * k + 1) < D := by
    have h1 : (g + 1) ^ (4 * k + 1) ≤ (g + 1) ^ (4 * g) := Nat.pow_le_pow_right (by omega) (by omega)
    linarith
  calc 2 * (g + 1) ^ (k + 1) * (g * (g * D + (g * g + 1) * D) + 1) ^ n
      ≤ 2 * (g + 1) ^ (k + 1) * ((g + 1) ^ 3 * D) ^ k := by
        refine Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by omega) (by omega : n ≤ k)).trans ?_)
        exact Nat.pow_le_pow_left hs k
    _ = 2 * (g + 1) ^ (4 * k + 1) * D ^ k := by
        rw [mul_pow, ← pow_mul, show 4 * k + 1 = (k + 1) + 3 * k by ring, pow_add]; ring
    _ < D * D ^ k := Nat.mul_lt_mul_of_pos_right hlt (by positivity)
    _ = D ^ (k + 1) := by ring
    _ ≤ (D + 1) ^ (k + 1) := Nat.pow_le_pow_left (by omega) _

theorem v798563 {m g : ℕ} (w575453 : m ≤ g) :
    (w002986 g + 1) ^ m * ((w002986 g + 1) ^ m *
      2 ^ (g * (g * w002986 g + (g * g + 1) * w002986 g))) ≤ 2 ^ w734277 g := by
  have hc := w101561 g
  rw [w734961]
  generalize w002986 g = D at *
  have h1 : (D + 1) ^ m ≤ 2 ^ (D * g) :=
    calc (D + 1) ^ m ≤ (2 ^ D) ^ m := Nat.pow_le_pow_left Nat.lt_two_pow_self m
      _ = 2 ^ (D * m) := by rw [← pow_mul]
      _ ≤ 2 ^ (D * g) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left D w575453)
  have h2 : D * g + (D * g + g * (g * D + (g * g + 1) * D)) ≤ D * D := by
    have e : D * g + (D * g + g * (g * D + (g * g + 1) * D)) = D * (g * g * g + g * g + 3 * g) := by ring
    rw [e]
    exact Nat.mul_le_mul_left D hc
  calc (D + 1) ^ m * ((D + 1) ^ m * 2 ^ (g * (g * D + (g * g + 1) * D)))
      ≤ 2 ^ (D * g) * (2 ^ (D * g) * 2 ^ (g * (g * D + (g * g + 1) * D))) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ h1)
    _ = 2 ^ (D * g + (D * g + g * (g * D + (g * g + 1) * D))) := by rw [pow_add, pow_add]
    _ ≤ 2 ^ (D * D) := Nat.pow_le_pow_right (by norm_num) h2

def w335448 {σ κ : Type} [Fintype κ] (D g : ℕ) (a : κ → MvPolynomial σ ℤ)
    (W : κ → Polynomial (MvPolynomial σ ℤ)) (α : κ → Fin (D + 1)) (β : κ → Fin (g + 1)) : MvPolynomial σ ℤ :=
  ∏ l, a l ^ (D - α l) * (Polynomial.X ^ (α l : ℕ) %ₘ W l).coeff (β l)

def w986759 {κ : Type} [Fintype κ] {D : ℕ} (α : κ → Fin (D + 1)) : κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l => (α l : ℕ)

theorem w461521 {κ : Type} [Fintype κ] {D : ℕ} (α : κ → Fin (D + 1)) (l : κ) : w986759 α l = α l :=
  Finsupp.equivFunOnFinite_symm_apply_apply _ _

theorem w264020 {κ : Type} [Fintype κ] {D : ℕ} : Function.Injective (w986759 (κ := κ) (D := D)) := by
  intro α β h
  funext l
  have := DFunLike.congr_fun h l
  rw [w461521, w461521] at this
  exact Fin.ext this

theorem w718998 {σ κ K : Type} [Fintype κ] [DecidableEq κ] [Field K] {D g : ℕ} (y : σ → K) (z : κ → K)
    (a : κ → MvPolynomial σ ℤ) (W : κ → Polynomial (MvPolynomial σ ℤ))
    (hW : ∀ l, (W l).Monic ∧ (W l).natDegree ≤ g)
    (hz : ∀ l, (W l).eval₂ (aeval y).toRingHom (aeval y (a l) * z l) = 0) (α : κ → Fin (D + 1)) :
    ∏ l, aeval y (a l) ^ D * z l ^ (α l : ℕ) =
      ∑ β : κ → Fin (g + 1), aeval y (w335448 D g a W α β) * ∏ l, (aeval y (a l) * z l) ^ (β l : ℕ) := by
  have hl : ∀ l, aeval y (a l) ^ D * z l ^ (α l : ℕ) = ∑ j : Fin (g + 1),
      aeval y (a l ^ (D - α l) * (Polynomial.X ^ (α l : ℕ) %ₘ W l).coeff j) * (aeval y (a l) * z l) ^ (j : ℕ) := by
    intro l
    have hα : (α l : ℕ) ≤ D := Nat.lt_succ_iff.mp (α l).isLt
    have hD : aeval y (a l) ^ D = aeval y (a l) ^ (D - α l) * aeval y (a l) ^ (α l : ℕ) := by
      rw [← pow_add, Nat.sub_add_cancel hα]
    rw [hD, mul_assoc, ← mul_pow, w804609 (aeval y).toRingHom (hW l).1 (hW l).2 (hz l) (α l),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring
  rw [Finset.prod_congr rfl fun l _ => hl l, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.prod_mul_distrib, w335448, map_prod]

end w027337

open w027337 in
theorem w124601 : w027337 := by
  intro hMod w270285 σ κ K _ _ _ g y z a W w722074 w374946 ha hW hz
  classical
  set D := w002986 g
  set s := g * (g * D + (g * g + 1) * D)
  have hc : ∀ (α : κ → Fin (D + 1)) (β : κ → Fin (g + 1)), v992012 s (w335448 D g a W α β) := by
    intro α β
    have hf : ∀ l, v992012 (g * D + (g * g + 1) * D)
        (a l ^ (D - α l) * (Polynomial.X ^ (α l : ℕ) %ₘ W l).coeff (β l)) := by
      intro l
      have hα : (α l : ℕ) ≤ D := Nat.lt_succ_iff.mp (α l).isLt
      refine w248387 (w586498 ?_ (w266155 (ha l).1 (D - α l)))
        (w586498 ?_ (hMod σ (g * g) (α l) (W l) (hW l).1 (hW l).2.2 (β l)))
      · calc (D - α l) * g ≤ D * g := Nat.mul_le_mul_right g (Nat.sub_le _ _)
          _ = g * D := mul_comm _ _
      · exact Nat.mul_le_mul_left _ hα
    exact w586498 (Nat.mul_le_mul_right _ w374946) (w524220 _ hf)
  have hcard : 2 * Fintype.card (κ → Fin (g + 1)) * (s + 1) ^ Fintype.card σ < Fintype.card (κ → Fin (D + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact w543458 w722074 w374946
  obtain ⟨ξ, w218222, w074061, hξ⟩ := w270285 (κ → Fin (D + 1)) (κ → Fin (g + 1)) σ s (w335448 D g a W) hc hcard
  refine ⟨∑ α, monomial (w986759 α) (ξ α), ?_, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨α₀, hα₀⟩ := Function.ne_iff.mp w218222
    intro h0
    have w639332 : (∑ α, monomial (w986759 α) (ξ α)).coeff (w986759 α₀) = ξ α₀ := by
      rw [coeff_sum, Finset.sum_eq_single α₀]
      · simp
      · intro α _ w713276
        rw [coeff_monomial]
        exact ite_eq_right_iff.mpr fun h => absurd (w264020 h) w713276
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [h0] at w639332
    exact hα₀ (by simpa using w639332.symm)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α _ => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp only [id_eq, w461521]
    calc ∑ l, (α l : ℕ) ≤ ∑ _l : κ, D := Finset.sum_le_sum fun l _ => Nat.lt_succ_iff.mp (α l).isLt
      _ = Fintype.card κ * D := by simp
      _ ≤ D * D := Nat.mul_le_mul_right D (w374946.trans
          (((by omega : g ≤ 3 * g).trans (Nat.le_add_left _ _)).trans (w101561 g)))
      _ = w734277 g := (w734961 g).symm
  · show w526300 (∑ α, monomial (w986759 α) (ξ α)) ≤ 2 ^ w734277 g
    calc w526300 (∑ α, monomial (w986759 α) (ξ α)) ≤ ∑ α, w526300 (monomial (w986759 α) (ξ α)) := w856059 _ _
      _ = ∑ α, (ξ α).natAbs := by simp only [w289370]
      _ ≤ ∑ _α : κ → Fin (D + 1), Fintype.card (κ → Fin (D + 1)) * 2 ^ s :=
          Finset.sum_le_sum fun α _ => w074061 α
      _ = (D + 1) ^ Fintype.card κ * ((D + 1) ^ Fintype.card κ * 2 ^ s) := by
          simp [Fintype.card_fin]
      _ ≤ 2 ^ w734277 g := v798563 w374946
  · have hP : (∏ l, aeval y (a l) ^ D) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => pow_ne_zero _ (ha l).2
    have key : (∏ l, aeval y (a l) ^ D) * aeval z (∑ α, monomial (w986759 α) (ξ α)) = 0 := by
      calc (∏ l, aeval y (a l) ^ D) * aeval z (∑ α, monomial (w986759 α) (ξ α))
          = ∑ α, (ξ α : K) * ∏ l, aeval y (a l) ^ D * z l ^ (α l : ℕ) := by
            rw [map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Finset.prod_mul_distrib]
            simp only [w461521, algebraMap_int_eq, eq_intCast]
            ring
        _ = ∑ α, (ξ α : K) * ∑ β : κ → Fin (g + 1),
              aeval y (w335448 D g a W α β) * ∏ l, (aeval y (a l) * z l) ^ (β l : ℕ) := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [w718998 y z a W (fun l => ⟨(hW l).1, (hW l).2.1⟩) hz α]
        _ = ∑ β : κ → Fin (g + 1), aeval y (∑ α, ξ α • w335448 D g a W α β) *
              ∏ l, (aeval y (a l) * z l) ^ (β l : ℕ) := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [map_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [map_zsmul, zsmul_eq_mul]
            ring
        _ = 0 := by simp only [hξ, map_zero, zero_mul, Finset.sum_const_zero]
    exact (mul_eq_zero.mp key).resolve_left hP

end w439130.V.w618655.v074912
