import P.M09440
import P.M14500

open MvPolynomial
namespace w439130.w286904
open w357961.w560388.w846893

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem w593379 [CharP S p] {w : WittVector p S}
    (hw : w.coeff 0 = 0) (k : ℕ) : ∃ y, w ^ k = WittVector.verschiebung^[k] y := by
  induction k with
  | zero => exact ⟨1, by simp⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := ih
    have w299022 : w = WittVector.verschiebung^[1] (w.shift 1) :=
      WittVector.eq_iterate_verschiebung fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact hw
    have h := WittVector.iterate_verschiebung_mul y (w.shift 1) k 1
    rw [← w299022, ← hy, ← pow_succ] at h
    exact ⟨_, h⟩

private theorem w493170 (n : ℕ) (y d : WittVector p S) :
    WittVector.truncate n (WittVector.verschiebung^[n] y * d) = 0 :=
  RingHom.mem_ker.1 <| (WittVector.mem_ker_truncate n _).2 fun j hj => by
    rw [WittVector.iterate_verschiebung_mul_left,
      WittVector.iterate_verschiebung_coeff_eq_zero _ hj]

private theorem w437906 [CharP S p] (u : WittVector p S) (e m : ℕ) :
    ∃ c, WittVector.truncate (m + 1) (WittVector.teichmuller p (u.coeff 0) ^ (e + m)) =
      WittVector.truncate (m + 1) (u ^ e * c) := by
  have hw : (WittVector.teichmuller p (u.coeff 0) - u).coeff 0 = 0 := by
    have h := WittVector.add_coeff_zero u (WittVector.teichmuller p (u.coeff 0) - u)
    rw [add_sub_cancel, WittVector.teichmuller_coeff_zero] at h
    linear_combination -h
  obtain ⟨y, hy⟩ := w593379 hw (m + 1)
  have hmem : (u + (WittVector.teichmuller p (u.coeff 0) - u)) ^ (e + m) ∈
      Ideal.span {u ^ e, (WittVector.teichmuller p (u.coeff 0) - u) ^ (m + 1)} :=
    Ideal.add_pow_mem_of_pow_mem_of_le (m := e) (n := m + 1) _ (Ideal.subset_span (by simp))
      (Ideal.subset_span (by simp)) (by omega)
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hmem
  refine ⟨c, ?_⟩
  rw [add_sub_cancel] at hcd
  rw [← hcd, map_add, hy, mul_comm d, w493170, add_zero, mul_comm c]

private theorem w152753 {S' : Type} [CommRing S'] (f : S →+* S') {n : ℕ}
    {a b : WittVector p S} (h : WittVector.truncate n a = WittVector.truncate n b) :
    WittVector.truncate n (WittVector.map f a) = WittVector.truncate n (WittVector.map f b) :=
  w711854.w763967.2 fun j hj => by
    rw [WittVector.map_coeff, WittVector.map_coeff, w711854.w763967.1 h j hj]

end Witt

section w816080
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {S : Type} [CommRing S] [Algebra K S]

private theorem w142380 {ι : Type} {dep : ι → ℕ} (a : S) (J : v174850 dep) :
    ev K dep (fun l => WittVector.teichmuller p (C a) * w317477 p dep S l) (monomial J 1) =
      monomial J (a ^ w295993.wt p J) := by
  have h : ∀ v : v973332 dep, (WittVector.teichmuller p (C a) * w317477 p dep S v.1.1).coeff v.1.2 =
      C a ^ p ^ v.1.2 * X v := fun v => by
    rw [w548559.w704070, w711854.w995281]
  rw [ev, aeval_monomial, map_one, one_mul, monomial_eq]
  simp only [h, mul_pow, ← pow_mul, Finsupp.prod_mul, map_pow]
  congr 1
  rw [Finsupp.prod, w295993.wt, Finsupp.weight_apply, Finsupp.sum,
    Finset.prod_pow_eq_pow_sum]
  simp only [smul_eq_mul, mul_comm]

private theorem w888073 {n : ℕ} (B : Matrix (Fin n) (Fin n) (WittVector p K))
    (t : WittVector p S) (z : Fin n → WittVector p S) :
    w548559.v089970 B (fun i => t * z i) = fun i => t * w548559.v089970 B z i :=
  Matrix.mulVec_smul _ t z

end w816080

section Subst
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ}

private abbrev w482132 (K : Type) [Field K] (m : ℕ) : Type := v129527 K (w158898 3 (m + 1))

private abbrev w349216 (K : Type) [Field K] (m : ℕ) : Type :=
  v129527 (w482132 K m) (w158898 2 (m + 1))

private theorem w142662 (B B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
    (hB : B' * B = 1) (e : ℕ) :
    ∃ φ : w482132 K m →ₐ[K] w349216 K m,
      φ (X (v514491 m)) = C (X (v514491 m)) ∧ ∀ Q : v129527 K (w158898 2 (m + 1)),
        φ (ev K _ (w548559.v089970 B' (w213036 p K m e)) Q) =
          ev K _ (w300491.map (IsScalarTower.toAlgHom K (w482132 K m) (w349216 K m) : _ →+* _)
                (w548559.v089970 B' (w213036 p K m e)) +
            fun l => WittVector.teichmuller p (C (X (v514491 m) ^ (e + m)) : w349216 K m) *
              w317477 p (w158898 2 (m + 1)) (w482132 K m) l) Q := by
  obtain ⟨c, hc⟩ := w437906 (w317477 p (w158898 3 (m + 1)) K 1) e m
  have hu : (w317477 p (w158898 3 (m + 1)) K 1).coeff 0 = X (v514491 m) := w711854.w995281 (v514491 m)
  rw [hu] at hc
  set incl : w482132 K m →+* w349216 K m :=
    ↑(IsScalarTower.toAlgHom K (w482132 K m) (w349216 K m)) with hincl
  set ε := w317477 p (w158898 2 (m + 1)) (w482132 K m)
  set t := WittVector.teichmuller p (C (X (v514491 m) ^ (e + m)) : w349216 K m) with ht
  have w886106 : WittVector.truncate (m + 1) t = WittVector.truncate (m + 1)
      (WittVector.map incl (w317477 p _ K 1) ^ e * WittVector.map incl c) := by
    have h := w152753 incl hc
    simp only [map_mul, map_pow, WittVector.map_teichmuller] at h
    rw [map_mul, map_pow, ← h, ht]
    simp [hincl, algebraMap_eq]
  set z : w300491 p (Fin 3) (w349216 K m) :=
    ![WittVector.map incl (w317477 p _ K 0) + t * w548559.v089970 B ε 1,
      WittVector.map incl (w317477 p _ K 1),
      WittVector.map incl (w317477 p _ K 2) + WittVector.map incl c * w548559.v089970 B ε 0] with hz
  have w281594 : ∀ l, WittVector.truncate (m + 1)
      (WittVector.map (ev K (w158898 3 (m + 1)) z : w482132 K m →+* _) (w317477 p _ K l)) =
        WittVector.truncate (m + 1) (z l) := w920867 z
  refine ⟨ev K _ z, ?_, fun Q => ?_⟩
  · rw [w695311]
    simp [v514491, hz, WittVector.map_coeff, hu, hincl]
  rw [w968919]
  refine DFunLike.congr_fun (w480998 fun l => ?_) Q
  simp only [w300491.map, Pi.add_apply, w158898]
  have hshift : t * ε l = w548559.v089970 B' (fun i => t * w548559.v089970 B ε i) l := by
    rw [w888073, w548559.w240270, hB, w548559.v834731]
  rw [w548559.v252849, w548559.v252849, hshift, ← congrFun (w548559.w228837 B' _ _) l]
  refine w548559.w325968 B' (fun i => ?_) l
  fin_cases i
  · simp only [Fin.zero_eta, w213036, Matrix.cons_val_zero, map_mul, map_pow, map_add, w281594,
      w886106]
    rw [hz]
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.cons_val_zero, map_add, map_mul]
    ring
  · simp only [Fin.mk_one, w213036, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [w281594, hz]
    rfl

end Subst

theorem w312812 : w397761 := by
  intro p _ K _ _ m B B' e g P I hB hP
  obtain ⟨φ, w249483, hφ⟩ := w142662 (m := m) B B' hB e
  have hdvd := map_dvd φ hP
  rw [map_pow, w249483, hφ P, v393700 _ _ P subset_rfl, ← map_pow, C_dvd_iff_dvd_coeff] at hdvd
  have h := hdvd I
  simp only [← w968919, w142380, IsScalarTower.toAlgHom_apply, algebraMap_eq,
    C_mul_monomial, coeff_sum, coeff_monomial, Finset.sum_ite_eq'] at h
  split_ifs at h with hI
  · rwa [← w603836, ← pow_mul, mul_comm] at h
  · rw [w258541, notMem_support_iff.1 hI, map_zero, mul_zero]
    exact dvd_zero _

end w439130.w286904
