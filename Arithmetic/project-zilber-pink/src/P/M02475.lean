import P.M76023

set_option autoImplicit false
noncomputable section
namespace w581521.w209888.w119390
open Polynomial hiding funext
open Matrix hiding map
open Filter Topology UniqueFactorizationMonoid
variable {K : Type} [Field K]

theorem w368697 {ι α : Type} [Fintype ι] [DecidableEq ι] (v : ι → α → K) :
    (∀ f : ι → α, (of fun j i => v i (f j)).det = 0) ↔ ∃ c : ι → K, c ≠ 0 ∧ ∑ i, c i • v i = 0 := by
  refine ⟨fun h => by_contra fun n => ?_, fun ⟨c, c0, e⟩ f => exists_mulVec_eq_zero_iff.1 ⟨c, c0, funext fun j =>
    Eq.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _) ((Finset.sum_apply _ _ _).symm.trans (congrFun e (f j)))⟩⟩
  have := MultilinearMap.ext_of_span_eq_top (g := fun {_ : ι} => flip v) (φ := (detRowAlternating (n := ι) (R := K)).toMultilinearMap)
    (φ' := 0) (fun _ => span_flip_eq_top_iff_linearIndependent.2 (Fintype.linearIndependent_iff.2 fun c e =>
      congrFun (by_contra fun c0 => n ⟨c, c0, e⟩))) h
  exact one_ne_zero (det_one.symm.trans (DFunLike.congr_fun this (1 : Matrix ι ι K)))
theorem w867348 [CharZero K] [IsAlgClosed K] {p : K[X]} (p0 : p ≠ 0) (m : ℕ) : {t | p.IsRoot t}.ncard ≤ m ↔
    ∃ c : Fin (m + 1) → K, c ≠ 0 ∧ p ∣ ∑ i, c i • (X ^ (i : ℕ) * derivative p) := by
  classical
  have r : ∀ q : K[X], q ≠ 0 → {t | q.IsRoot t} = q.roots.toFinset := fun q q0 => Set.ext fun t =>
    (Multiset.mem_toFinset.trans (mem_roots q0)).symm
  simp only [← smul_mul_assoc, ← Finset.sum_mul, smul_eq_C_mul]
  refine ⟨fun h => ?_, fun ⟨c, c0, e⟩ => ?_⟩
  · have e := as_sum_range_C_mul_X_pow' (radical p) (Nat.lt_succ_of_le (le_trans (by
      rw [(IsAlgClosed.splits _).natDegree_eq_card_roots, ← Multiset.toFinset_card_of_nodup (nodup_roots
        (PerfectField.separable_iff_squarefree.2 squarefree_radical)), ← Set.ncard_coe_finset, ← r _ radical_ne_zero]
      exact Set.ncard_le_ncard (fun t a => IsRoot.dvd a radical_dvd_self) (r p p0 ▸ Finset.finite_toSet _)) h))
    rw [Finset.sum_range] at e
    refine ⟨fun i => (radical p).coeff i, fun z => radical_ne_zero (e.trans (Finset.sum_eq_zero fun i _ => by
      rw [congrFun z i, Pi.zero_apply, C_0, zero_mul])), ?_⟩
    rw [← e]
    exact (EuclideanDomain.radical_mul_divRadical (a := p)).symm.dvd.trans (mul_dvd_mul_left _ (divRadical_dvd_derivative p))
  have d : (∑ i, C (c i) * X ^ (i : ℕ)).natDegree ≤ m := natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_X_pow_le _ _).trans i.is_le
  have u0 : ∑ i, C (c i) * X ^ (i : ℕ) ≠ 0 := fun z => c0 (funext fun i => by
    simpa [coeff_X_pow, Fin.val_inj] using congrArg (coeff · i) z)
  generalize ∑ i, C (c i) * X ^ (i : ℕ) = u at *
  refine (Set.ncard_le_ncard (t := {t | u.IsRoot t}) (fun t a => ?_) (r u u0 ▸ Finset.finite_toSet _)).trans (by
    rw [r u u0, Set.ncard_coe_finset]; exact (Multiset.toFinset_card_le _).trans ((card_roots' u).trans d))
  have n := mul_ne_zero u0 (derivative_ne_zero.2 (natDegree_pos_of_eval₂_root p0 (RingHom.id K) a fun _ => id).ne')
  have b := rootMultiplicity_le_rootMultiplicity_of_dvd n e t
  rw [rootMultiplicity_mul n, derivative_rootMultiplicity_of_root a] at b
  have := (rootMultiplicity_pos p0).2 a
  exact (rootMultiplicity_pos u0).1 (by omega)
theorem w214344 : w289900 := fun n m => by
  obtain ⟨χ, e⟩ : ∃ χ, χ = (mvPolynomialX (Fin n) (Fin n) ℤ).charpoly := ⟨_, rfl⟩
  refine ⟨Set.range fun f : Fin (m + 1) → ℕ => (of fun j i : Fin (m + 1) =>
    ((X ^ (i : ℕ) * derivative χ) %ₘ χ).coeff (f j)).det, fun K _ _ _ g => ?_⟩
  have c : χ.map (MvPolynomial.eval₂Hom (algebraMap ℤ K) fun i => g i.1 i.2) = g.charpoly := by
    rw [e, ← charpoly_map, MvPolynomial.coe_eval₂Hom, mvPolynomialX_map_eval₂]
  rw [Set.forall_mem_range, show spectrum K g = {t | g.charpoly.IsRoot t} from Set.ext fun _ =>
    mem_spectrum_iff_isRoot_charpoly, w867348 g.charpoly_monic.ne_zero]
  refine Iff.trans (exists_congr fun a => and_congr_right fun _ => ?_) ((w368697 fun (i : Fin (m + 1)) k =>
    ((X ^ (i : ℕ) * derivative g.charpoly) %ₘ g.charpoly).coeff k).symm.trans (forall_congr' fun f => Eq.congr_left ?_))
  · rw [← modByMonic_eq_zero_iff_dvd g.charpoly_monic, ← modByMonicHom_apply, map_sum, Polynomial.ext_iff, funext_iff]
    simp only [_root_.map_smul, modByMonicHom_apply, finsetSum_coeff, coeff_smul, coeff_zero, Finset.sum_apply, Pi.smul_apply,
      Pi.zero_apply]
  · rw [MvPolynomial.aeval_eq_eval₂Hom, RingHom.map_det]
    refine congrArg det (Matrix.ext fun j i => ?_)
    rw [RingHom.mapMatrix_apply, map_apply, of_apply, of_apply, ← coeff_map, map_modByMonic _ (e ▸ charpoly_monic _),
      Polynomial.map_mul, Polynomial.map_pow, map_X, ← derivative_map, c]
theorem v510729 [CharZero K] {V : Type} [AddCommGroup V] [Module K V] {F : V → K} {T : Set V}
    (hF : ∀ x a, ∃ p : K[X], ∀ c, p.eval c = F (x + c • a)) (w744651 : 0 ∈ T) (T1 : ∀ a ∈ T, ∀ b ∈ T, a + b ∈ T)
    (w074002 : ∀ a ∈ T, F a = 0) {a : V} (ha : a ∈ Submodule.span K T) : F a = 0 := by
  have k : ∀ (c : K) x, (∀ b ∈ T, F (x + b) = 0) → ∀ b ∈ T, F (x + c • a + b) = 0 := by
    induction ha using Submodule.span_induction with
    | mem a ha =>
      intro c x u b v
      obtain ⟨p, e⟩ := hF (x + b) a
      have w : ∀ l : ℕ, b + (l : K) • a ∈ T := fun l => by
        induction l with
        | zero => rwa [Nat.cast_zero, zero_smul, add_zero]
        | succ l ih => rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc]; exact T1 _ ih _ ha
      rw [add_right_comm, ← e, eq_zero_of_infinite_isRoot p (Set.infinite_of_injective_forall_mem Nat.cast_injective fun l =>
        (e l).trans ((congrArg F (add_assoc _ _ _)).trans (u _ (w l)))), eval_zero]
    | zero => exact fun c x u => by simpa only [smul_zero, add_zero] using u
    | add a a' _ _ u v => exact fun c x w => by simpa only [smul_add, add_assoc] using v c _ (u c x w)
    | smul s a _ u => exact fun c x w => by simpa only [smul_smul] using u (c * s) x w
  simpa only [one_smul, zero_add, add_zero] using k 1 0 (by simpa only [zero_add] using w074002) 0 w744651
theorem w179531 {n : ℕ} (g : Matrix (Fin n) (Fin n) K) {t : K} (t0 : t ≠ 0) :
    (spectrum K (t⁻¹ • (g - 1))).ncard ≤ (spectrum K g).ncard := by
  refine Set.ncard_le_ncard_of_injOn (fun x => t * x + 1) (fun x c => ?_)
    (fun x _ y _ c => mul_left_cancel₀ t0 (add_right_cancel c)) g.finite_spectrum
  have := spectrum.subset_polynomial_aeval (t⁻¹ • (g - 1)) (t • X + 1) (Set.mem_image_of_mem _ c)
  simpa only [_root_.map_add, _root_.map_smul, aeval_X, _root_.map_one, smul_inv_smul₀ t0, sub_add_cancel, eval_add,
    eval_smul, eval_X, eval_one, smul_eq_mul] using this
theorem w399620 : w447129 := fun K _ _ _ n m 𝒮 t t0 t1 h a ha => by
  obtain ⟨𝒬, hQ⟩ := w214344 n m
  refine (hQ K a).2 fun Q q => ?_
  have w130284 : Continuous fun a : Matrix (Fin n) (Fin n) K => MvPolynomial.aeval (fun i : Fin n × Fin n => a i.1 i.2) Q := by
    simp only [MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
    exact (MvPolynomial.continuous_eval (MvPolynomial.map (algebraMap ℤ K) Q)).comp
      (continuous_pi fun i : Fin n × Fin n => (continuous_id (X := Matrix (Fin n) (Fin n) K)).matrix_elem i.1 i.2)
  refine v510729 (F := fun a : Matrix (Fin n) (Fin n) K => MvPolynomial.aeval (fun i : Fin n × Fin n => a i.1 i.2) Q)
    (fun x a => ⟨MvPolynomial.aeval (fun i : Fin n × Fin n => C (x i.1 i.2) + X * C (a i.1 i.2)) Q, fun c => ?_⟩)
    ?_ ?_ ?_ ha
  · refine (MvPolynomial.comp_aeval_apply _ (evalRingHom c).toIntAlgHom Q).trans ?_
    exact congrArg (fun v : Fin n × Fin n → K => MvPolynomial.aeval v Q) (funext fun i => by
      change eval c _ = _
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]; rfl)
  · exact ⟨fun _ => 1, fun _ => 𝒮.one_mem, by simp⟩
  · rintro a ⟨g, g1, g2⟩ b ⟨k, w456038, w475049⟩
    have := (g2.add w475049).add (t1.smul (g2.mul w475049))
    rw [zero_smul, add_zero] at this
    refine ⟨fun j => g j * k j, fun j => mul_mem (g1 j) (w456038 j), this.congr fun j => ?_⟩
    rw [smul_mul_assoc, smul_inv_smul₀ (t0 j), mul_smul_comm, ← smul_add, ← smul_add]
    exact congrArg _ (by noncomm_ring)
  · rintro a ⟨g, g1, g2⟩
    exact tendsto_nhds_unique ((w130284.tendsto a).comp g2) (tendsto_const_nhds.congr fun j =>
      ((hQ K _).1 ((w179531 _ (t0 j)).trans (h _ (g1 j))) Q q).symm)

end w581521.w209888.w119390
