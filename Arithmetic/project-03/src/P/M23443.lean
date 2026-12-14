module
public import P.M88671
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.Perfect

@[expose] public section

noncomputable section

namespace w387988.w623502

open Polynomial w387988.w897473

variable {k : Type} [Field k]

private theorem w124754 {p : k[X]} (hp : p ≠ 0) :
    {y : k | p.eval y = 0}.encard ≤ p.natDegree := by
  classical
  have : {y : k | p.eval y = 0} = ↑p.roots.toFinset := by
    ext y
    simp [mem_roots hp]
  rw [this, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (Multiset.toFinset_card_le _).trans (card_roots' p)

private theorem w958051 {R : Type*} [CommRing R] [IsDomain R]
    {G a : R[X]} (hG : Irreducible G) (ha : ¬ IsUnit a) (h : a ∣ G) :
    G.natDegree ≤ a.natDegree := by
  obtain ⟨c, rfl⟩ := h
  have hc : IsUnit c := (hG.isUnit_or_isUnit rfl).resolve_left ha
  exact natDegree_mul_le.trans (by rw [natDegree_eq_zero_of_isUnit hc, add_zero])

private theorem w041573 {G : k[X][X]} (hG : Irreducible G)
    (h : 0 < G.natDegree) (x : k) : G.map (evalRingHom x) ≠ 0 := by
  intro h0
  have hdvd : C (X - C x) ∣ G := (C_dvd_iff_dvd_coeff _ _).2 fun i ↦ dvd_iff_isRoot.2 <| by
    simpa using congr_arg (coeff · i) h0
  have := w958051 hG (by rw [isUnit_C]; exact not_isUnit_X_sub_C x)
    hdvd
  simp only [natDegree_C] at this
  omega

private theorem w893705 {G : k[X][X]} (hG : Irreducible G) (h : 1 < G.natDegree) (y : k) :
    G.eval (C y) ≠ 0 := by
  intro h0
  have := w958051 hG (not_isUnit_X_sub_C _) (dvd_iff_isRoot.2 h0)
  rw [natDegree_X_sub_C] at this
  omega

private theorem w987435 {G : k[X][X]} {n : ℕ} (hG : w027929 G n) (y : k) :
    (G.eval (C y)).natDegree ≤ n := by
  rw [eval_eq_sum_range]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_
  rw [← C_pow]
  exact (natDegree_mul_C_le _ _).trans (hG.2 i)

private theorem w250281 {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι k[X]}
    {n : ℕ} (h : ∀ i j, (A i j).natDegree ≤ n) : A.det.natDegree ≤ Fintype.card ι * n := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  have := Finset.sum_le_card_nsmul Finset.univ (fun i ↦ (A (σ i) i).natDegree) n fun i _ ↦ h _ _
  rwa [Finset.card_univ, smul_eq_mul] at this

private theorem w963527 {G : k[X][X]} {n : ℕ} (hG : w027929 G n) (i : ℕ) :
    (G.derivative.coeff i).natDegree ≤ n := by
  rw [coeff_derivative]
  refine natDegree_mul_le.trans ?_
  rw [← Nat.cast_add_one, natDegree_natCast, add_zero]
  exact hG.2 (i + 1)

private theorem w921179 {G : k[X][X]} {n : ℕ} (hG : w027929 G n) :
    (resultant G G.derivative).natDegree ≤ 2 * G.natDegree * n := by
  refine (w250281 (n := n) fun i j ↦ ?_).trans ?_
  · simp only [sylvester, Matrix.of_apply]
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.addCases_left]
      split_ifs
      exacts [w963527 hG _, by simp]
    | right j =>
      rw [Fin.addCases_right]
      split_ifs
      exacts [hG.2 _, by simp]
  · have := natDegree_derivative_le G
    rw [Fintype.card_fin, two_mul]
    exact mul_le_mul_of_nonneg_right (by omega) (Nat.zero_le n)

private theorem w224062 {G : k[X][X]} (h0 : 0 < G.natDegree) {x : k}
    (hx : (G.leadingCoeff * resultant G G.derivative).eval x ≠ 0) : w756882 G x := by
  rw [eval_mul, mul_ne_zero_iff] at hx
  refine ⟨natDegree_map_of_leadingCoeff_ne_zero _ hx.1, ?_⟩
  obtain ⟨p, q, -, -, e⟩ :=
    exists_mul_add_mul_eq_C_resultant G G.derivative le_rfl le_rfl (Or.inl h0.ne')
  have e' := congr_arg (map (evalRingHom x)) e
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, ← derivative_map,
    coe_evalRingHom] at e'
  refine ⟨C (eval x (resultant G G.derivative))⁻¹ * p.map (evalRingHom x),
    C (eval x (resultant G G.derivative))⁻¹ * q.map (evalRingHom x), ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, mul_comm (p.map _), mul_comm (q.map _), e', ← C_mul,
    inv_mul_cancel₀ hx.2, C_1]

private theorem w241324 [CharZero k] {G : k[X][X]} (hG : Irreducible G)
    (h0 : 0 < G.natDegree) : resultant G G.derivative ≠ 0 := by
  have hinj : Function.Injective (algebraMap k[X] (FractionRing k[X])) :=
    IsFractionRing.injective k[X] (FractionRing k[X])
  have : CharZero (FractionRing k[X]) := charZero_of_injective_algebraMap hinj
  have hirr : Irreducible (G.map (algebraMap k[X] (FractionRing k[X]))) :=
    (hG.isPrimitive h0.ne').irreducible_iff_irreducible_map_fraction_map.1 hG
  have := resultant_ne_zero _ _ hirr.separable
  rwa [derivative_map, natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj,
    resultant_map_map, map_ne_zero_iff _ hinj] at this

theorem w601196 : w924157 := by
  intro k _ _ G n hG h2 hn
  have h0 : 0 < G.natDegree := by omega
  refine ⟨fun x ↦ ?_, fun y ↦ ?_, ?_⟩
  · simp_rw [← map_evalRingHom_eval]
    exact (w124754 (w041573 hG h0 x)).trans
      (by exact_mod_cast natDegree_map_le.trans hn.1)
  · exact (w124754 (w893705 hG h2 y)).trans
      (by exact_mod_cast w987435 hn y)
  · have hP : G.leadingCoeff * resultant G G.derivative ≠ 0 :=
      mul_ne_zero (leadingCoeff_ne_zero.2 hG.ne_zero) (w241324 hG h0)
    refine (Set.encard_le_encard fun x hx ↦ ?_).trans ((w124754 hP).trans ?_)
    · by_contra h
      exact hx (w224062 h0 h)
    · have h1 := natDegree_mul_le (p := G.leadingCoeff) (q := resultant G G.derivative)
      have h3 := w921179 hn
      have h4 := hn.2 G.natDegree
      rw [coeff_natDegree] at h4
      have h5 := hn.1
      norm_cast
      nlinarith

end w387988.w623502
