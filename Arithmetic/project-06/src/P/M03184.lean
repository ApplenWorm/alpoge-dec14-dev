import P.M41258
import P.M06562

noncomputable section
namespace w439130.w660845.w517469.v827334
open Polynomial NumberField w439130.w660845.v827334

section Quotient
variable {R : Type} [CommRing R]

def w469088 (G : R[X]) (u : R) : AdjoinRoot (taylor u G) ≃ₐ[R] AdjoinRoot G :=
  Ideal.quotientEquivAlg (Ideal.span {taylor u G}) (Ideal.span {G}) (taylorEquiv u).symm (by
    rw [Ideal.map_span, Set.image_singleton]
    congr 2
    exact ((taylorEquiv u).symm_apply_apply G).symm)

theorem w288520 (G H : R[X]) (u : R) :
    Algebra.norm R (AdjoinRoot.mk (taylor u G) (taylor u H)) = Algebra.norm R (AdjoinRoot.mk G H) := by
  rw [← Algebra.norm_eq_of_algEquiv (w469088 G u) (AdjoinRoot.mk (taylor u G) (taylor u H))]
  congr 1
  exact congrArg (Ideal.Quotient.mk (Ideal.span {G})) ((taylorEquiv u).symm_apply_apply H)

theorem w022017 [IsDomain R] {G : R[X]} (hG : Irreducible G) (u : R) : Irreducible (taylor u G) :=
  (MulEquiv.irreducible_iff (f := (taylorEquiv u).toRingEquiv.toMulEquiv)).2 hG

end Quotient

section w065918
variable {K : Type} [Field K]

theorem w273768 (u v : K[X][X]) : D.v409239 (u * v) = D.v409239 u * v + u * D.v409239 v :=
  Polynomial.ext fun n => by
    simp only [coeff_add, D.w385417, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

theorem w839752 : D.v409239 (X : K[X][X]) = 0 := by
  have h := D.w727980 (1 : K[X][X])
  rwa [one_mul, ← C_1, D.w764091, derivative_one, C_0, zero_mul] at h

theorem w580989 (u : K[X]) (G : K[X][X]) :
    D.v409239 (taylor u G) = taylor u (D.v409239 G) + C (derivative u) * taylor u (derivative G) := by
  have hY : D.v409239 (X + C u : K[X][X]) = C (derivative u) := by rw [D.w673528, w839752, D.w764091, zero_add]
  refine Polynomial.induction_on G (fun b => ?_) (fun p q hp hq => ?_) (fun n b h => ?_)
  · rw [taylor_C, D.w764091, taylor_C, derivative_C, map_zero, mul_zero, add_zero]
  · rw [map_add, D.w673528, hp, hq, D.w673528, map_add, derivative_add, map_add]
    ring
  · have e : C b * X ^ (n + 1) = C b * X ^ n * X := by ring
    have hd : derivative (C b * X ^ n * X) = derivative (C b * X ^ n) * X + C b * X ^ n := by
      rw [derivative_mul, derivative_X, mul_one]
    rw [e, taylor_mul, taylor_X, w273768, h, hY, D.w727980, hd]
    simp only [map_add, taylor_mul, taylor_X]
    ring

theorem w372823 {R : Type} [CommRing R] (u : R) (G : R[X]) :
    derivative (taylor u G) = taylor u (derivative G) := by
  rw [taylor_apply, taylor_apply, derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul]

def w381272 (l : K) (G : K[X][X]) : K[X][X] := taylor (-(C l * X)) G

theorem w914731 (l : K) (G H : K[X][X]) : w381272 l (G * H) = w381272 l G * w381272 l H := taylor_mul _ _ _

theorem w680900 (l : K) (p : K[X]) : w381272 l (C p) = C p := taylor_C _ _

theorem w138671 (l : K) (G : K[X][X]) :
    D.v409239 (w381272 l G) = w381272 l (D.v409239 G) - C (C l) * w381272 l (derivative G) := by
  rw [w381272, w580989, derivative_neg, derivative_C_mul_X, map_neg, neg_mul, ← sub_eq_add_neg]
  rfl

theorem w695690 (l : K) (G : K[X][X]) : derivative (w381272 l G) = w381272 l (derivative G) :=
  w372823 _ _

theorem w905420 (l : K) (G H : K[X][X]) : w225675 (w381272 l G) (w381272 l H) = w225675 G H :=
  w288520 G H _

theorem w874526 {a N : ℕ} (ha : 1 ≤ a) {G : K[X][X]} (hS : v088177 a N G) (l : K) (i : ℕ) :
    ((w381272 l G).coeff i).natDegree ≤ a * (N - i) := by
  have hlt : (hasseDeriv i G).natDegree < N + 1 :=
    Nat.lt_succ_of_le ((natDegree_hasseDeriv_le G i).trans ((Nat.sub_le _ _).trans hS.deg.le))
  have hu : (-(C l * X) : K[X]).natDegree ≤ 1 := by
    rw [natDegree_neg]
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  rw [w381272, taylor_coeff, eval_eq_sum_range' hlt]
  refine natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
  rw [hasseDeriv_coeff]
  by_cases hm : m + i ≤ N
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
    have h1 : ((((m + i).choose i : ℕ) : K[X]) * G.coeff (m + i)).natDegree ≤ a * (N - (m + i)) := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_natCast, zero_add]
      exact hS.wt _
    have h2 := natDegree_pow_le_of_le m hu
    refine natDegree_mul_le.trans ((add_le_add h1 h2).trans ?_)
    have e1 : N - (m + i) = k := by omega
    have e2 : N - i = m + k := by omega
    rw [e1, e2]
    nlinarith
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hS.deg]; omega), mul_zero, zero_mul, natDegree_zero]
    exact Nat.zero_le _

theorem w882511 {a N : ℕ} (ha : 1 ≤ a) {G : K[X][X]} (hS : v088177 a N G) (l : K) : v088177 a N (w381272 l G) :=
  ⟨by rw [Monic, w381272, leadingCoeff_taylor]; exact hS.monic, by rw [w381272, natDegree_taylor]; exact hS.deg,
    w874526 ha hS l⟩

theorem w197845 {a N l : ℕ} {G : K[X][X]} (hD : v999155 a N l G) : v999155 a N 0 (w381272 (l : K) G) := by
  have e1 : w225675 (w381272 (l : K) G) (derivative (w381272 (l : K) G)) = w225675 G (derivative G) := by
    rw [w695690, w905420]
  have e2 : w225675 (w381272 (l : K) G) (((0 : ℕ) : K[X][X]) * derivative (w381272 (l : K) G) - D.v409239 (w381272 (l : K) G)) =
      w225675 G ((l : K[X][X]) * derivative G - D.v409239 G) := by
    rw [← w905420 (l : K) G ((l : K[X][X]) * derivative G - D.v409239 G)]
    congr 1
    have hl : ((l : ℕ) : K[X][X]) = C (C (l : K)) := by simp
    rw [w138671, hl]
    simp only [w381272, map_sub, taylor_mul, taylor_C, Nat.cast_zero, zero_mul]
    ring
  refine ⟨hD.a1, hD.N2, w882511 hD.a1 hD.shape _, by rw [e1]; exact hD.ne, fun h h1 h2 => ?_⟩
  rw [e1] at h1 ⊢
  rw [e2] at h2
  exact hD.R h h1 h2

theorem w034074 {L : Type} [Field L] (ι : K →+* L) {G : K[X][X]}
    (hG : Irreducible (G.map (mapRingHom ι))) (l : K) : Irreducible ((w381272 l G).map (mapRingHom ι)) := by
  rw [w381272, map_taylor]
  exact w022017 hG _

theorem w124213 (G : K[X][X]) (q : K[X]) (t : K) :
    (G.eval q).eval t = (G.map (evalRingHom t)).eval (q.eval t) := by
  rw [eval_map]
  change evalRingHom t (eval₂ (RingHom.id _) q G) = _
  rw [hom_eval₂, RingHom.comp_id]
  rfl

theorem w665519 (l : K) (G : K[X][X]) (s t : K) : D.w672347 (w381272 l G) t (s + l * t) = D.w672347 G t s := by
  simp only [D.w672347]
  rw [w381272, taylor_eval, w124213, w124213]
  congr 1
  simp only [eval_add, eval_C, eval_neg, eval_mul, eval_X]
  ring

theorem w185034 {a N : ℕ} {c : K} {G : K[X][X]} (hD : v999155 a N 0 G) (hc : c ≠ 0) :
    v999155 a N 0 (G.scaleRoots (C c)) := by
  have w295639 := hD.shape.monic
  have w795580 := hD.shape.deg
  have hN : 1 ≤ N := by have := hD.N2; omega
  have hk : IsUnit (C c) := Polynomial.isUnit_C.2 (Ne.isUnit hc)
  have e1 : w225675 (G.scaleRoots (C c)) (derivative (G.scaleRoots (C c))) =
      Algebra.norm K[X] (AdjoinRoot.of G (C c ^ (N - 1))) * w225675 G (derivative G) := by
    show Algebra.norm K[X] _ = _
    rw [w465019 G _ hk, w529443 w795580, w779344]
    rfl
  have e2 : w225675 (G.scaleRoots (C c)) (((0 : ℕ) : K[X][X]) * derivative (G.scaleRoots (C c)) -
      D.v409239 (G.scaleRoots (C c))) =
      Algebra.norm K[X] (AdjoinRoot.of G (C c ^ N)) * w225675 G (((0 : ℕ) : K[X][X]) * derivative G - D.v409239 G) := by
    simp only [Nat.cast_zero, zero_mul, zero_sub]
    show Algebra.norm K[X] _ = _
    rw [w465019 G _ hk, neg_comp, w292761 w795580, ← mul_neg, w779344]
    rfl
  have hu1 := w100677 G (hk.pow (N - 1))
  have hu2 := w100677 G (hk.pow N)
  have w221256 : ∀ {v : K[X]} (x : K[X]), IsUnit v → (v * x).natDegree = x.natDegree := fun x w573381 => by
    obtain ⟨e, he, rfl⟩ := Polynomial.isUnit_iff.1 w573381
    exact natDegree_C_mul he.ne_zero
  refine ⟨hD.a1, hD.N2, ⟨(monic_scaleRoots_iff _).2 w295639, by rw [natDegree_scaleRoots, w795580], fun i => ?_⟩,
    ?_, fun h h1 h2 => ?_⟩
  · rw [coeff_scaleRoots, ← C_pow]
    exact (natDegree_mul_C_le _ _).trans (hD.shape.wt i)
  · rw [e1]
    exact mul_ne_zero hu1.ne_zero hD.ne
  · rw [e1] at h1 ⊢
    rw [e2] at h2
    rw [w221256 _ hu1]
    exact hD.R h (hu1.dvd_mul_left.1 h1) (hu2.dvd_mul_left.1 h2)

end w065918

section w991617
variable {F : Type} [Field F] [NumberField F]

theorem w646067 (S : Subring F) {G : F[X][X]} {N l : ℕ} (hG : G.natDegree ≤ N) {B : ℝ} (hB0 : 0 ≤ B)
    (hS : ∀ i k, (G.coeff i).coeff k ∈ S) (hB : ∀ i k, house ((G.coeff i).coeff k) ≤ B) (i k : ℕ) :
    ((w381272 (l : F) G).coeff i).coeff k ∈ S ∧
      house (((w381272 (l : F) G).coeff i).coeff k) ≤ (N + 1) * ((2 * (l + 1)) ^ N * B) := by
  have hlt : (hasseDeriv i G).natDegree < N + 1 :=
    Nat.lt_succ_of_le ((natDegree_hasseDeriv_le G i).trans ((Nat.sub_le _ _).trans hG))
  have w220495 : ∀ m, ((hasseDeriv i G).coeff m * (-(C (l : F) * X)) ^ m).coeff k =
      (((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m * (if m ≤ k then (G.coeff (m + i)).coeff (k - m) else 0) := by
    intro m
    have hc : ((((m + i).choose i : ℕ)) : F[X]) = C ((((m + i).choose i : ℕ)) : F) := (map_natCast C _).symm
    have e : (hasseDeriv i G).coeff m * (-(C (l : F) * X)) ^ m =
        C ((((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m) * (G.coeff (m + i) * X ^ m) := by
      rw [hasseDeriv_coeff, hc, C_mul, C_pow, C_neg]
      ring
    rw [e, coeff_C_mul, coeff_mul_X_pow']
  have hsum : ((w381272 (l : F) G).coeff i).coeff k = ∑ m ∈ Finset.range (N + 1),
      (((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m * (if m ≤ k then (G.coeff (m + i)).coeff (k - m) else 0) := by
    rw [w381272, taylor_coeff, eval_eq_sum_range' hlt, finsetSum_coeff]
    exact Finset.sum_congr rfl fun m _ => w220495 m
  have hl : house (-(l : F)) = l := by
    rw [show -(l : F) = ((-(l : ℤ) : ℤ) : F) by push_cast; ring, house_intCast]
    simp
  have h0 : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  have w633280 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
  rw [hsum]
  refine ⟨S.sum_mem fun m _ => S.mul_mem (S.mul_mem (natCast_mem S _) (S.pow_mem (S.neg_mem (natCast_mem S l)) _))
    (by split_ifs; exacts [hS _ _, S.zero_mem]), ?_⟩
  refine (house_sum_le_sum_house _ _).trans ?_
  calc ∑ m ∈ Finset.range (N + 1), house ((((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m *
        (if m ≤ k then (G.coeff (m + i)).coeff (k - m) else 0))
      ≤ ∑ _m ∈ Finset.range (N + 1), (2 * ((l : ℝ) + 1)) ^ N * B := Finset.sum_le_sum fun m hm => ?_
    _ = (N + 1) * ((2 * (l + 1)) ^ N * B) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
  rw [Finset.mem_range] at hm
  by_cases w062960 : m ≤ k ∧ m + i ≤ N
  · simp only [w062960.1, ↓reduceIte]
    have h1 : (((m + i).choose i : ℕ) : ℝ) ≤ 2 ^ N := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) w062960.2)
    have h2 : (l : ℝ) ^ m ≤ ((l : ℝ) + 1) ^ N :=
      (pow_le_pow_left₀ w633280 (by linarith) m).trans (pow_le_pow_right₀ (by linarith) (by omega))
    calc house ((((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m * (G.coeff (m + i)).coeff (k - m))
        ≤ house ((((m + i).choose i : ℕ) : F) * (-(l : F)) ^ m) * house ((G.coeff (m + i)).coeff (k - m)) :=
          house_mul_le _ _
      _ ≤ ((((m + i).choose i : ℕ) : ℝ) * (l : ℝ) ^ m) * B := by
          refine mul_le_mul ((house_mul_le _ _).trans ?_) (hB _ _) (house_nonneg _) (by positivity)
          rw [w439130.D.w773364, ← hl]
          exact mul_le_mul_of_nonneg_left (house_pow _ _).le (Nat.cast_nonneg _)
      _ ≤ (2 ^ N * ((l : ℝ) + 1) ^ N) * B :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity) (by positivity)) hB0
      _ = (2 * ((l : ℝ) + 1)) ^ N * B := by rw [mul_pow]
  · have hz : (if m ≤ k then (G.coeff (m + i)).coeff (k - m) else 0) = 0 := by
      split_ifs with h
      · have h' := not_and.1 w062960 h
        rw [coeff_eq_zero_of_natDegree_lt (p := G) (n := m + i) (by omega), coeff_zero]
      · rfl
    rw [hz, mul_zero, h0]
    positivity

end w991617

end w439130.w660845.w517469.v827334
