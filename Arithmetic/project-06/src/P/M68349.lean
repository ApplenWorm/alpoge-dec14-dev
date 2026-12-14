import P.M53904
import P.M44118
import Q.M97701

open MvPolynomial
noncomputable section
namespace w439130.w286904
open w357961.w560388.w846893

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem w593379 [CharP S p] {N : WittVector p S} (hN : N.coeff 0 = 0)
    (k : ℕ) : ∃ y, N ^ k = WittVector.verschiebung^[k] y := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    have hV : N = WittVector.verschiebung^[1] (N.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact hN
    have h := WittVector.iterate_verschiebung_mul y (N.shift 1) k 1
    rw [← hV, ← hy, ← pow_succ] at h
    exact ⟨_, h⟩

private theorem w493170 [CharP S p] (n : ℕ) (y d : WittVector p S) :
    WittVector.truncate n (WittVector.verschiebung^[n] y * d) = 0 := by
  rw [WittVector.iterate_verschiebung_mul_left, ← map_zero (WittVector.truncate n)]
  exact w711854.w763967.2 fun j hj => by
    rw [WittVector.iterate_verschiebung_coeff_eq_zero _ hj, WittVector.zero_coeff]

private theorem w437906 [CharP S p] (u : WittVector p S) (e m : ℕ) :
    ∃ c, WittVector.truncate (m + 1) (WittVector.teichmuller p (u.coeff 0) ^ (e + m)) =
      WittVector.truncate (m + 1) (u ^ e * c) := by
  have hN : (WittVector.teichmuller p (u.coeff 0) - u).coeff 0 = 0 := by
    have h := WittVector.add_coeff_zero u (WittVector.teichmuller p (u.coeff 0) - u)
    rw [add_sub_cancel, WittVector.teichmuller_coeff_zero] at h
    linear_combination -h
  obtain ⟨y, hy⟩ := w593379 hN (m + 1)
  have hmem : (u + (WittVector.teichmuller p (u.coeff 0) - u)) ^ (e + m) ∈
      Ideal.span {u ^ e, (WittVector.teichmuller p (u.coeff 0) - u) ^ (m + 1)} :=
    Ideal.add_pow_mem_of_pow_mem_of_le (m := e) (n := m + 1) _ (Ideal.subset_span (by simp))
      (Ideal.subset_span (by simp)) (by omega)
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hmem
  refine ⟨c, ?_⟩
  rw [add_sub_cancel] at hcd
  rw [← hcd, map_add, hy, mul_comm d, w493170, add_zero, mul_comm c]

private theorem w152753 {S' : Type} [CommRing S'] (f : S →+* S') {n : ℕ} {a b : WittVector p S}
    (h : WittVector.truncate n a = WittVector.truncate n b) :
    WittVector.truncate n (WittVector.map f a) = WittVector.truncate n (WittVector.map f b) :=
  w711854.w763967.2 fun j hj => by
    rw [WittVector.map_coeff, WittVector.map_coeff, w711854.w763967.1 h j hj]

end Witt

section w816080
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {S : Type} [CommRing S] [Algebra K S]

private theorem w142380 {ι : Type} {dep : ι → ℕ} (a : S) (J : v174850 dep) :
    ev K dep (fun l => WittVector.teichmuller p (C a) * w317477 p dep S l) (monomial J 1) =
      monomial J (a ^ J.sum fun v k => p ^ v.1.2 * k) := by
  have h : ∀ v : v973332 dep, (WittVector.teichmuller p (C a) * w317477 p dep S v.1.1).coeff v.1.2 =
      C a ^ p ^ v.1.2 * X v := fun v => by
    rw [w548559.w704070, w711854.w995281]
  rw [ev, aeval_monomial, map_one, one_mul, monomial_eq]
  simp only [h, mul_pow, ← pow_mul, Finsupp.prod_mul, map_pow]
  congr 1
  rw [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]

private theorem w435705 {n : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p K)) (t : WittVector p S)
    (z : Fin n → WittVector p S) : w548559.v089970 B (fun i => t * z i) = fun i => t * w548559.v089970 B z i := by
  funext i
  simp only [w548559.v089970, Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end w816080

private theorem w334201 (p m : ℕ) (J : v174850 (w158898 2 (m + 1))) :
    (J.sum fun v k => p ^ v.1.2 * k) = w731930 p J 0 + w731930 p J 1 := by
  rw [w731930, w731930, Finsupp.weight_apply, Finsupp.weight_apply, ← Finsupp.sum_add]
  refine Finsupp.sum_congr fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  fin_cases l <;> simp [mul_comm]

section Subst
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

private theorem w253398 (B B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) (hB : B' * B = 1) (e : ℕ) :
    ∃ φ : v129527 K (w158898 3 (m + 1)) →ₐ[K] v129527 (v129527 K (w158898 3 (m + 1))) (w158898 2 (m + 1)),
      φ (X (v514491 m)) = C (X (v514491 m)) ∧ ∀ Q : v129527 K (w158898 2 (m + 1)),
        φ (ev K _ (w548559.v089970 B' (w213036 p K m e)) Q) =
          ev K _ (w300491.map (IsScalarTower.toAlgHom K (v129527 K (w158898 3 (m + 1)))
              (v129527 (v129527 K (w158898 3 (m + 1))) (w158898 2 (m + 1))) : _ →+* _) (w548559.v089970 B' (w213036 p K m e)) +
            fun l => WittVector.teichmuller p
                (C (X (v514491 m) ^ (e + m)) : v129527 (v129527 K (w158898 3 (m + 1))) (w158898 2 (m + 1))) *
              w317477 p (w158898 2 (m + 1)) (v129527 K (w158898 3 (m + 1))) l) Q := by
  obtain ⟨c, hc⟩ := w437906 (w317477 p (w158898 3 (m + 1)) K 1) e m
  have hu : (w317477 p (w158898 3 (m + 1)) K 1).coeff 0 = X (v514491 m) := w711854.w995281 (v514491 m)
  rw [hu] at hc
  set w929975 := IsScalarTower.toAlgHom K (v129527 K (w158898 3 (m + 1))) (v129527 (v129527 K (w158898 3 (m + 1))) (w158898 2 (m + 1)))
    with w970366
  set ε := w317477 p (w158898 2 (m + 1)) (v129527 K (w158898 3 (m + 1))) with hε
  set t := WittVector.teichmuller p (C (X (v514491 m) ^ (e + m)) : v129527 (v129527 K (w158898 3 (m + 1))) (w158898 2 (m + 1)))
    with ht
  have htc : WittVector.truncate (m + 1) t =
      WittVector.truncate (m + 1) (WittVector.map (w929975 : v129527 K (w158898 3 (m + 1)) →+* v129527 (v129527 K (w158898 3 (m + 1))) (w158898 2 (m + 1))) (w317477 p _ K 1) ^ e *
        WittVector.map (w929975 : v129527 K (w158898 3 (m + 1)) →+* v129527 (v129527 K (w158898 3 (m + 1))) (w158898 2 (m + 1))) c) := by
    have h := w152753 (w929975 : v129527 K (w158898 3 (m + 1)) →+* v129527 (v129527 K (w158898 3 (m + 1))) (w158898 2 (m + 1))) hc
    simp only [map_mul, map_pow, WittVector.map_teichmuller] at h
    rw [map_mul, map_pow, ← h, ht]
    simp [w970366, algebraMap_eq]
  set z : w300491 p (Fin 3) (v129527 (v129527 K (w158898 3 (m + 1))) (w158898 2 (m + 1))) :=
    ![WittVector.map (w929975 : v129527 K (w158898 3 (m + 1)) →+* v129527 (v129527 K (w158898 3 (m + 1))) (w158898 2 (m + 1))) (w317477 p _ K 0) + t * w548559.v089970 B ε 1,
      WittVector.map (w929975 : v129527 K (w158898 3 (m + 1)) →+* v129527 (v129527 K (w158898 3 (m + 1))) (w158898 2 (m + 1))) (w317477 p _ K 1),
      WittVector.map (w929975 : v129527 K (w158898 3 (m + 1)) →+* v129527 (v129527 K (w158898 3 (m + 1))) (w158898 2 (m + 1))) (w317477 p _ K 2) + WittVector.map (w929975 : v129527 K (w158898 3 (m + 1)) →+* v129527 (v129527 K (w158898 3 (m + 1))) (w158898 2 (m + 1))) c * w548559.v089970 B ε 0]
    with hz
  have hzu : ∀ l, WittVector.truncate (m + 1)
      (WittVector.map (ev K (w158898 3 (m + 1)) z : v129527 K (w158898 3 (m + 1)) →+* _) (w317477 p _ K l)) =
        WittVector.truncate (m + 1) (z l) := w920867 z
  refine ⟨ev K _ z, ?_, fun Q => ?_⟩
  · rw [w695311]
    show (z 1).coeff 0 = _
    rw [hz]
    simp [WittVector.map_coeff, hu, w970366]
  rw [w968919]
  refine DFunLike.congr_fun (w480998 fun l => ?_) Q
  show WittVector.truncate (m + 1) (WittVector.map _ (w548559.v089970 B' (w213036 p K m e) l)) =
    WittVector.truncate (m + 1) (WittVector.map _ (w548559.v089970 B' (w213036 p K m e) l) + t * ε l)
  have hη : t * ε l = w548559.v089970 B' (fun i => t * w548559.v089970 B ε i) l := by
    rw [w435705, w548559.w240270, hB, w548559.v834731]
  rw [w548559.v252849, w548559.v252849, hη, ← congrFun (w548559.w228837 B' _ _) l]
  refine w548559.w325968 B' (fun i => ?_) l
  fin_cases i
  · show WittVector.truncate (m + 1) (WittVector.map _ (w317477 p _ K 1 ^ e * w317477 p _ K 2)) =
      WittVector.truncate (m + 1) (WittVector.map _ (w317477 p _ K 1 ^ e * w317477 p _ K 2) + t * w548559.v089970 B ε 0)
    simp only [map_mul, map_pow, map_add, hzu, htc]
    rw [hz]
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val_zero,
      map_add, map_mul]
    ring
  · show WittVector.truncate (m + 1) (WittVector.map _ (w317477 p _ K 0)) =
      WittVector.truncate (m + 1) (WittVector.map _ (w317477 p _ K 0) + t * w548559.v089970 B ε 1)
    rw [hzu, hz]
    rfl

end Subst

theorem w312812 : w397761 := by
  intro p _ K _ _ m B B' e g P I hB hP
  obtain ⟨φ, w249483, hφ⟩ := w253398 (m := m) B B' hB e
  have hdvd := map_dvd φ hP
  rw [map_pow, w249483, hφ P, v393700 _ _ P subset_rfl, ← map_pow, C_dvd_iff_dvd_coeff] at hdvd
  have h := hdvd I
  simp only [← w968919, w142380, IsScalarTower.toAlgHom_apply, algebraMap_eq,
    C_mul_monomial, coeff_sum, coeff_monomial, Finset.sum_ite_eq'] at h
  split_ifs at h with hI
  · rwa [w334201, ← pow_mul, mul_comm] at h
  · rw [w258541, notMem_support_iff.1 hI, map_zero, mul_zero]
    exact dvd_zero _

end w439130.w286904
