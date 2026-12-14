import P.M37040
import P.M80113

noncomputable section
namespace w439130.w660845.v827334
open Polynomial

section Shift
variable {K : Type} [Field K]

def shift (r : K) : K[X] →+* K[X] := (taylorEquiv r).toRingEquiv.toRingHom

theorem w921992 (r : K) (p : K[X]) : shift r p = taylor r p := rfl

theorem w782016 (r : K) : Function.Injective (shift r) := fun _ _ h => taylor_injective r h

theorem w985553 (r : K) (p : K[X]) : (shift r p).natDegree = p.natDegree := natDegree_taylor p r

theorem w753198 (r : K) (G : K[X][X]) : w439130.D.v409239 (G.map (shift r)) = (w439130.D.v409239 G).map (shift r) := by
  ext1 i
  rw [w439130.D.w385417, coeff_map, coeff_map, w439130.D.w385417, w921992, w921992, taylor_apply, taylor_apply,
    derivative_comp]
  simp

theorem w891720 {a N l : ℕ} {G : K[X][X]} (hD : v999155 a N l G) (r : K) : v999155 a N l (G.map (shift r)) := by
  have hinj := w782016 r
  have w295639 := hD.shape.monic
  have e1 : w225675 (G.map (shift r)) (derivative (G.map (shift r))) = shift r (w225675 G (derivative G)) := by
    rw [derivative_map]
    exact (w439130.D.w662468 (shift r) w295639 _).symm
  have e2 : w225675 (G.map (shift r)) ((l : K[X][X]) * derivative (G.map (shift r)) - w439130.D.v409239 (G.map (shift r))) =
      shift r (w225675 G ((l : K[X][X]) * derivative G - w439130.D.v409239 G)) := by
    have e := (w439130.D.w662468 (shift r) w295639 ((l : K[X][X]) * derivative G - w439130.D.v409239 G)).symm
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_natCast, ← derivative_map, ← w753198] at e
    exact e
  have w266882 : ∀ x : K[X], (taylorEquiv r).symm (shift r x) = x := fun x => (taylorEquiv r).symm_apply_apply x
  have w416158 : ∀ h : K[X], ((taylorEquiv r).symm h).natDegree = h.natDegree := fun h => by
    rw [taylorEquiv_symm]
    exact natDegree_taylor h (-r)
  refine ⟨hD.a1, hD.N2, ⟨w295639.map _, ?_, fun i => ?_⟩, ?_, fun h h1 h2 => ?_⟩
  · rw [natDegree_map_eq_of_injective hinj, hD.shape.deg]
  · rw [coeff_map, w985553]
    exact hD.shape.wt i
  · rw [e1]
    exact fun h0 => hD.ne (hinj (h0.trans (map_zero _).symm))
  · rw [e1] at h1 ⊢
    rw [e2] at h2
    have w456038 := map_dvd (taylorEquiv r).symm h1
    have w475049 := map_dvd (taylorEquiv r).symm h2
    rw [w266882] at w456038 w475049
    have := hD.R _ w456038 w475049
    rw [w416158] at this
    rw [w985553]
    exact this

theorem w046641 {G : K[X][X]} (hG : Irreducible G) (r : K) : Irreducible (G.map (shift r)) :=
  (MulEquiv.irreducible_iff (f := (mapEquiv (taylorEquiv r).toRingEquiv).toMulEquiv)).2 hG

end Shift

section w816080
variable {R : Type} [CommRing R]

def w934171 (G : R[X]) {k : R} (hk : IsUnit k) : AdjoinRoot (G.scaleRoots k) ≃ₐ[R] AdjoinRoot G :=
  AlgEquiv.ofAlgHom
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (AdjoinRoot.of G k * AdjoinRoot.root G) (by
      have h := scaleRoots_eval₂_mul (p := G) (AdjoinRoot.of G) (AdjoinRoot.root G) k
      rw [AdjoinRoot.eval₂_root, mul_zero] at h
      exact h))
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId R _)
      (AdjoinRoot.of (G.scaleRoots k) (↑hk.unit⁻¹ : R) * AdjoinRoot.root (G.scaleRoots k)) (by
      have h := scaleRoots_eval₂_mul (p := G.scaleRoots k) (AdjoinRoot.of (G.scaleRoots k))
        (AdjoinRoot.root (G.scaleRoots k)) (↑hk.unit⁻¹ : R)
      rw [← scaleRoots_mul, hk.mul_val_inv, scaleRoots_one, AdjoinRoot.eval₂_root, mul_zero] at h
      exact h))
    (AdjoinRoot.algHom_ext (by
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      erw [AdjoinRoot.liftAlgHom_root, map_mul, AdjoinRoot.liftAlgHom_of, AdjoinRoot.liftAlgHom_root]
      rw [Algebra.ofId_apply, ← mul_assoc, AdjoinRoot.algebraMap_eq, ← map_mul, hk.val_inv_mul, map_one, one_mul]))
    (AdjoinRoot.algHom_ext (by
      simp only [AlgHom.comp_apply, AlgHom.id_apply]
      erw [AdjoinRoot.liftAlgHom_root, map_mul, AdjoinRoot.liftAlgHom_of, AdjoinRoot.liftAlgHom_root]
      rw [Algebra.ofId_apply, ← mul_assoc, AdjoinRoot.algebraMap_eq, ← map_mul, hk.mul_val_inv, map_one, one_mul]))

theorem w465019 (G H : R[X]) {k : R} (hk : IsUnit k) :
    Algebra.norm R (AdjoinRoot.mk (G.scaleRoots k) H) = Algebra.norm R (AdjoinRoot.mk G (H.comp (C k * X))) := by
  rw [← Algebra.norm_eq_of_algEquiv (w934171 G hk)]
  congr 1
  rw [w934171, AlgEquiv.ofAlgHom_apply]
  erw [AdjoinRoot.liftAlgHom_mk]
  rw [← AdjoinRoot.aeval_eq, aeval_comp]
  simp only [map_mul, aeval_C, aeval_X, AdjoinRoot.algebraMap_eq]
  rfl

theorem w779344 (G H : R[X]) (u : R) :
    Algebra.norm R (AdjoinRoot.mk G (C u * H)) =
      Algebra.norm R (AdjoinRoot.of G u) * Algebra.norm R (AdjoinRoot.mk G H) := by
  rw [map_mul, AdjoinRoot.mk_C, map_mul]

theorem w529443 {G : R[X]} {N : ℕ} (hG : G.natDegree = N) (k : R) :
    (derivative (G.scaleRoots k)).comp (C k * X) = C (k ^ (N - 1)) * derivative G := by
  ext n
  rw [comp_C_mul_X_coeff, coeff_derivative, coeff_scaleRoots, coeff_C_mul, coeff_derivative, hG]
  by_cases hn : n + 1 ≤ N
  · have e : N - (n + 1) + n = N - 1 := by omega
    rw [← e, pow_add]
    ring
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < n + 1)]
    ring

theorem w100677 (G : R[X]) {u : R} (hu : IsUnit u) : IsUnit (Algebra.norm R (AdjoinRoot.of G u)) :=
  (hu.map (AdjoinRoot.of G)).map (Algebra.norm R)

theorem w273691 [IsDomain R] {p : R[X]} (hp : IsUnit p) (r : R) : IsUnit (p.scaleRoots r) := by
  obtain ⟨u, -, rfl⟩ := Polynomial.isUnit_iff.1 hp
  rw [scaleRoots_C]
  exact hp

theorem w655675 [IsDomain R] {G : R[X]} (hG : Irreducible G) {k : R} (hk : IsUnit k) :
    Irreducible (G.scaleRoots k) := by
  have back : ∀ p : R[X], (p.scaleRoots k).scaleRoots (↑hk.unit⁻¹ : R) = p := fun p => by
    rw [← scaleRoots_mul, hk.mul_val_inv, scaleRoots_one]
  have fwd : ∀ p : R[X], (p.scaleRoots (↑hk.unit⁻¹ : R)).scaleRoots k = p := fun p => by
    rw [← scaleRoots_mul, hk.val_inv_mul, scaleRoots_one]
  refine ⟨fun h => hG.not_isUnit ?_, fun a b hab => ?_⟩
  · have h' := w273691 h (↑hk.unit⁻¹ : R)
    rwa [back] at h'
  · have e : G = a.scaleRoots (↑hk.unit⁻¹ : R) * b.scaleRoots (↑hk.unit⁻¹ : R) := by
      rw [← mul_scaleRoots_of_noZeroDivisors, ← hab, back]
    rcases hG.isUnit_or_isUnit e with h | h
    · have h' := w273691 h k
      rw [fwd] at h'
      exact Or.inl h'
    · have h' := w273691 h k
      rw [fwd] at h'
      exact Or.inr h'

end w816080

section w444176
variable {K : Type} [Field K]

theorem w292761 {G : K[X][X]} {N : ℕ} (hG : G.natDegree = N) (c : K) :
    (w439130.D.v409239 (G.scaleRoots (C c))).comp (C (C c) * X) = C (C c ^ N) * w439130.D.v409239 G := by
  ext1 n
  rw [comp_C_mul_X_coeff, w439130.D.w385417, coeff_scaleRoots, coeff_C_mul, w439130.D.w385417, hG]
  by_cases hn : n ≤ N
  · simp only [← C_pow, derivative_mul, derivative_C, mul_zero, add_zero]
    rw [mul_assoc, ← C_mul, ← pow_add, Nat.sub_add_cancel hn]
    ring
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < n)]
    simp

theorem w933258 {a N l c : ℕ} {G : K[X][X]} (hD : v999155 a N l G) (hc : (c : K) ≠ 0) :
    v999155 a N (c * l) (G.scaleRoots (C (c : K))) := by
  have w295639 := hD.shape.monic
  have w795580 := hD.shape.deg
  have hN : 1 ≤ N := by have := hD.N2; omega
  have hk : IsUnit (C (c : K)) := Polynomial.isUnit_C.2 (Ne.isUnit hc)
  set G' := G.scaleRoots (C (c : K)) with hG'
  have e1 : w225675 G' (derivative G') =
      Algebra.norm K[X] (AdjoinRoot.of G (C (c : K) ^ (N - 1))) * w225675 G (derivative G) := by
    show Algebra.norm K[X] _ = _
    rw [w465019 G _ hk, w529443 w795580, w779344]
    rfl
  have w302935 : ((c * l : ℕ) : K[X][X]) = C (C (c : K)) * (l : K[X][X]) := by
    rw [Nat.cast_mul]
    simp
  have e2 : w225675 G' (((c * l : ℕ) : K[X][X]) * derivative G' - w439130.D.v409239 G') =
      Algebra.norm K[X] (AdjoinRoot.of G (C (c : K) ^ N)) * w225675 G ((l : K[X][X]) * derivative G - w439130.D.v409239 G) := by
    show Algebra.norm K[X] _ = _
    rw [w465019 G _ hk, sub_comp, mul_comp, w529443 w795580, w292761 w795580,
      w302935]
    have hp : C (C (c : K) ^ N) = C (C (c : K)) * C (C (c : K) ^ (N - 1)) := by
      rw [← C_mul, ← pow_succ', Nat.sub_add_cancel hN]
    have w724196 : (C (C (c : K)) * (l : K[X][X])).comp (C (C (c : K)) * X) * (C (C (c : K) ^ (N - 1)) * derivative G) -
        C (C (c : K) ^ N) * w439130.D.v409239 G = C (C (c : K) ^ N) * ((l : K[X][X]) * derivative G - w439130.D.v409239 G) := by
      rw [mul_comp, C_comp, natCast_comp, hp]
      ring
    rw [w724196, w779344]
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

end w444176

section w991617

theorem w589723 {K : Type} [Field K] (S : Subring K) {g : K[X]} {r : K} (hr : r ∈ S)
    (hg : ∀ m, g.coeff m ∈ S) (k : ℕ) : (taylor r g).coeff k ∈ S := by
  rw [taylor_coeff, eval_eq_sum, Polynomial.sum_def]
  refine S.sum_mem fun n _ => S.mul_mem ?_ (S.pow_mem hr _)
  rw [hasseDeriv_coeff]
  exact S.mul_mem (natCast_mem S _) (hg _)

open NumberField in
theorem w764378 {F : Type} [Field F] [NumberField F] {g : F[X]} {n : ℕ} (hg : g.natDegree ≤ n)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ m, house (g.coeff m) ≤ B) (j k : ℕ) :
    house ((taylor (-(j : F)) g).coeff k) ≤ (n + 1) * ((2 * (j + 1)) ^ n * B) := by
  have hlt : (hasseDeriv k g).natDegree < n + 1 :=
    Nat.lt_succ_of_le ((natDegree_hasseDeriv_le g k).trans ((Nat.sub_le _ _).trans hg))
  rw [taylor_coeff, eval_eq_sum_range' hlt]
  refine (house_sum_le_sum_house _ _).trans ?_
  have hj : house (-(j : F)) = j := by
    rw [show -(j : F) = ((-(j : ℤ) : ℤ) : F) by push_cast; ring, house_intCast]
    simp
  have w627974 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  calc ∑ m ∈ Finset.range (n + 1), house ((hasseDeriv k g).coeff m * (-(j : F)) ^ m)
      ≤ ∑ _m ∈ Finset.range (n + 1), (2 * ((j : ℝ) + 1)) ^ n * B := Finset.sum_le_sum fun m hm => ?_
    _ = (n + 1) * ((2 * (j + 1)) ^ n * B) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
  rw [Finset.mem_range] at hm
  rw [hasseDeriv_coeff]
  by_cases w062960 : m + k ≤ n
  · have h1 : (((m + k).choose k : ℕ) : ℝ) ≤ 2 ^ n := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) w062960)
    have h2 : (j : ℝ) ^ m ≤ ((j : ℝ) + 1) ^ n :=
      (pow_le_pow_left₀ w627974 (by linarith) m).trans (pow_le_pow_right₀ (by linarith) (by omega))
    calc house (((m + k).choose k : F) * g.coeff (m + k) * (-(j : F)) ^ m)
        ≤ house (((m + k).choose k : F) * g.coeff (m + k)) * house ((-(j : F)) ^ m) := house_mul_le _ _
      _ ≤ (((m + k).choose k : ℕ) : ℝ) * house (g.coeff (m + k)) * (j : ℝ) ^ m := by
          rw [house_nat_mul, ← hj]
          exact mul_le_mul_of_nonneg_left (house_pow_le _ _) (mul_nonneg (Nat.cast_nonneg _) (house_nonneg _))
      _ ≤ 2 ^ n * B * ((j : ℝ) + 1) ^ n :=
          mul_le_mul (mul_le_mul h1 (hB _) (house_nonneg _) (by positivity)) h2 (by positivity)
            (mul_nonneg (by positivity) hB0)
      _ = (2 * ((j : ℝ) + 1)) ^ n * B := by rw [mul_pow]; ring
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < m + k), mul_zero, zero_mul]
    rw [show house (0 : F) = 0 by simpa using house_intCast (K := F) 0]
    exact mul_nonneg (by positivity) hB0

end w991617

end w439130.w660845.v827334
