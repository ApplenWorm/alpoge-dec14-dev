import P.M25555

set_option autoImplicit false
noncomputable section
namespace w399838.K.w536022
open MvPolynomial Matrix

def w236842 (h : ℕ → ℕ) (R : ℕ) : ℕ := ((v512875 h)^[2 * (R * (R * (3 * R + 3 * R * R)))] (R * (3 * R + 3 * R * R) + 2 * R + 1) + R) * (R + 1)
theorem w047718 {k σ : Type} [Field k] [Infinite k] [Fintype σ] [Nonempty σ] {D : MvPolynomial σ k} (h : D ≠ 0) :
    ∃ (τ : Type) (ψ : MvPolynomial σ k ≃+* Polynomial (MvPolynomial τ k)) (c : k), (ψ (C c * D)).Monic ∧
      (ψ (C c * D)).natDegree ≤ D.totalDegree := by
  classical
  let e := renameEquiv k (Equiv.optionSubtypeNe (Classical.arbitrary σ)).symm
  obtain ⟨ψ, c, hc⟩ := w381272 ((map_ne_zero_iff _ e.injective).2 h)
  rw [totalDegree_renameEquiv, show C c * e D = e (C c * D) by simp [e]] at hc
  exact ⟨_, (e.trans ψ).toRingEquiv, c, hc⟩
theorem w225675 {A S ι : Type} [CommRing A] [IsDomain A] [CommRing S] [IsDomain S] [Algebra A S] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι A S) {x : S} (h : x ≠ 0) :
    (Algebra.leftMulMatrix b x).det ≠ 0 ∧ x ∣ algebraMap A S (Algebra.leftMulMatrix b x).det := by
  refine ⟨Algebra.norm_eq_matrix_det b x ▸ (Algebra.norm_ne_zero_iff_of_basis b).2 h, ?_⟩
  obtain ⟨y, hy⟩ := b.equivFun.surjective ((Algebra.leftMulMatrix b x).adjugate *ᵥ b.repr 1)
  refine ⟨y, b.equivFun.injective (Eq.trans ?_ (Algebra.leftMulMatrix_mulVec_repr b x y))⟩
  rw [← b.equivFun_apply y, hy, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, Algebra.algebraMap_eq_smul_one, map_smul]
  rfl
theorem w790144 {k σ ι : Type} [Field k] [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (MvPolynomial σ k)} {g : ℕ}
    (h : ∀ i j, (M i j).totalDegree ≤ g) : M.det.totalDegree ≤ Fintype.card ι * g := by
  rw [det_apply']
  refine totalDegree_finsetSum_le fun τ _ => (totalDegree_mul _ _).trans ?_
  rw [← map_intCast (C : k →+* _), totalDegree_C, zero_add]
  exact (totalDegree_finset_prod _ _).trans (Finset.sum_le_card_nsmul _ _ g fun i _ => h _ _)
theorem w521833 {k σ S : Type} [Field k] [CharZero k] [Fintype σ] [Nonempty σ] {b R : ℕ} {h : ℕ → ℕ} (H : w220639 k b h) [CommRing S]
    [IsDomain S] [Algebra (MvPolynomial σ k) S] (pb : PowerBasis (MvPolynomial σ k) S) {q} (hq : minpoly (MvPolynomial σ k) pb.gen = q)
    (r1 : b ≤ R)    (r2 : Fintype.card σ ≤ R) (w080042 : q.natDegree ≤ R) (w773159 : ∀ i, (q.coeff i).totalDegree ≤ R) (P : S → Prop) (hP : ∀ s, P s ↔ IsIntegral S
      (algebraMap S (FractionRing S) s / algebraMap S _ (q.derivative.aeval pb.gen))) (s : S) (hs : P s) :
    s ∈ Submodule.span (MvPolynomial σ k) {s | P s ∧ ∀ i, (pb.basis.repr s i).totalDegree ≤ w236842 h R} := by
  classical
  have := Module.Free.of_basis pb.basis
  have := pb.finite
  have := IsNoetherianRing.of_finite (MvPolynomial σ k) S
  have w293545 : pb.dim ≤ R := by rwa [← pb.natDegree_minpoly, hq]
  obtain ⟨π, hπ⟩ : ∃ π : MvPolynomial (Option σ) k →+* S, ∀ p, π p = (optionEquivLeft k σ p).aeval pb.gen :=
    ⟨(Polynomial.aeval pb.gen).toRingHom.comp (optionEquivLeft k σ).toRingHom, fun _ => rfl⟩
  have w855738 : ∀ p, π ((optionEquivLeft k σ).symm p) = p.aeval pb.gen := fun p => by rw [hπ, AlgEquiv.apply_symm_apply]
  have w322294 : π (X none) = pb.gen := by rw [hπ, optionEquivLeft_X_none, Polynomial.aeval_X]
  have w269440 := minpoly.isIntegrallyClosed_dvd_iff pb.isIntegral_gen
  have h2 := (minpoly.natDegree_pos pb.isIntegral_gen).ne'
  rw [hq] at w269440 h2
  have w592866 : Function.Surjective π := fun s => (pb.exists_eq_aeval' s).elim fun p e => ⟨_, (w855738 p).trans e.symm⟩
  have w584763 : ∀ g p, p.totalDegree ≤ g → ∀ (j : Fin pb.dim) i, (pb.basis.repr (π p * pb.basis j) i).totalDegree ≤ g + R + (g + R) * R :=
    fun g p l j i => by
      rw [pb.basis_eq_pow, ← w322294, ← map_pow, ← map_mul, hπ]
      exact v040221 pb (by rwa [hq]) ((totalDegree_mul _ _).trans (add_le_add l ((totalDegree_X_pow _ _).le.trans (j.2.le.trans w293545)))) i
  have e1 := up (p := q.derivative) ((Polynomial.natDegree_derivative_le q).trans ((Nat.sub_le _ _).trans w080042)) fun i => by
    rw [Polynomial.coeff_derivative, ← Nat.cast_succ, ← map_natCast C]
    exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, add_zero] using w773159 _)
  have n0 : q.derivative.aeval pb.gen ≠ 0 := fun z => h2 (Polynomial.derivative_eq_zero.1
    (Polynomial.eq_zero_of_dvd_of_natDegree_lt ((w269440 _).1 z) (Polynomial.natDegree_derivative_lt h2)))
  have w438711 := w855738 q.derivative
  rw [← w438711] at hP n0
  generalize (optionEquivLeft k σ).symm q.derivative = e at e1 w438711 hP n0
  obtain ⟨w109557, D2⟩ := w225675 pb.basis n0
  have D1 := (w790144 (M := Algebra.leftMulMatrix pb.basis (π e)) (g := 3 * R + 3 * R * R) fun i j => by
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    exact (w584763 _ e e1 j i).trans (le_of_eq (by ring))).trans (Nat.mul_le_mul_right _ ((Fintype.card_fin _).le.trans w293545))
  generalize (Algebra.leftMulMatrix pb.basis (π e)).det = D at w109557 D1 D2
  obtain ⟨τ, ψ, c, w097175, hμ⟩ := w047718 w109557
  have w033410 : C c * D ≠ 0 := fun z => w097175.ne_zero (by rw [z, map_zero])
  obtain ⟨d, m, sq, d1, d2⟩ := exists_squarefree_dvd_pow_of_ne_zero w033410
  have r := w293067 pb ψ w097175 (hμ.trans D1) sq.isRadical d1 d2 sq.ne_zero (𝒟 := π e) (by rwa [hq]) (by rw [map_mul]; exact D2.mul_left _)
  rw [show algebraMap _ S d = π (rename some d) by rw [hπ, w138154, Polynomial.aeval_C]] at r
  have w485701 := (totalDegree_rename_le some d).trans ((totalDegree_le_of_dvd_of_isDomain d1 w033410).trans ((totalDegree_mul _ _).trans
    (add_le_add (totalDegree_C c).le D1)))
  have G := (w192689 π (g₀ := R * (3 * R + 3 * R * R) + 2 * R + 1) H w592866 (q := (optionEquivLeft k σ).symm q) (fun p => by
      rw [← map_dvd_iff (optionEquivLeft k σ), AlgEquiv.apply_symm_apply, hπ, w269440]) r (by have := up w080042 w773159; omega) (by omega) (by omega)
    (by rw [Fintype.card_option]; omega)).mono (Function.monotone_iterate_of_id_le (f := v512875 h) (fun g => Nat.le_add_left _ _)
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ w293545)) _)
  have w563259 : ∀ p, p ∈ v888293 π e (integralClosure S (FractionRing S)).toSubmodule ↔ P (π p) := fun p => by
    rw [hP, div_eq_mul_inv, ← Algebra.smul_def]; rfl
  obtain ⟨p, rfl⟩ := w592866 s
  rw [← mul_one (π p)]
  refine Submodule.span_induction (p := fun p _ => ∀ w, π p * w ∈ _) (fun p a w => ?_) (by simp)
    (fun _ _ _ _ a b w => by rw [map_add, add_mul]; exact add_mem (a w) (b w))
    (fun c p _ a w => by rw [smul_eq_mul, map_mul, mul_comm (π c), mul_assoc]; exact a _) (G ((w563259 p).2 hs)) 1
  rw [← pb.basis.sum_repr w, Finset.mul_sum]
  simp only [mul_smul_comm]
  refine sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨?_, fun i => (w584763 _ p a.2 j i).trans ((add_comm _ _).trans (mul_add_one _ R).symm).le⟩)
  obtain ⟨v, w573381⟩ := w592866 (pb.basis j)
  rw [← w573381, ← map_mul]
  exact (w563259 _).1 (Ideal.mul_mem_right _ _ a.1)

theorem w218306 {k σ L : Type} [Field k] [CharZero k] [Fintype σ] {b R : ℕ} {h : ℕ → ℕ} (H : w220639 k b h) [Field L]
    [Algebra (MvPolynomial σ k) L] (η : L) (q : Polynomial (MvPolynomial σ k)) (r1 : b ≤ R) (r2 : Fintype.card σ ≤ R)
    (i : Function.Injective (algebraMap (MvPolynomial σ k) L)) (m : q.Monic) (ir : Irreducible q) (w080042 : q.natDegree ≤ R)
    (w773159 : ∀ i, (q.coeff i).totalDegree ≤ R) (z : q.aeval η = 0) (g : Fin q.natDegree → MvPolynomial σ k)
    (hg : IsIntegral (MvPolynomial σ k) ((∑ i, g i • η ^ (i : ℕ)) / q.derivative.aeval η)) :
    g ∈ Submodule.span (MvPolynomial σ k) {g | IsIntegral (MvPolynomial σ k) ((∑ i : Fin q.natDegree, g i • η ^ (i : ℕ)) /
      q.derivative.aeval η) ∧ ∀ i, (g i).totalDegree ≤ w236842 h R} := by
  rcases isEmpty_or_nonempty σ with _ | _
  · exact Submodule.subset_span ⟨hg, fun i => by rw [eq_C_of_isEmpty (g i), totalDegree_C]; exact Nat.zero_le _⟩
  have := (faithfulSMul_iff_algebraMap_injective _ _).2 i
  have := AdjoinRoot.isDomain_of_prime ir.prime
  let pb := AdjoinRoot.powerBasis' m
  have := Module.Free.of_basis pb.basis
  have := pb.finite
  have hq : minpoly _ pb.gen = q := w246276 m ir (AdjoinRoot.aeval_eq q ▸ AdjoinRoot.mk_self)
  have z' := (congrArg (Polynomial.aeval η) hq).trans z
  let f := pb.lift η z'
  have w379032 : Function.Injective f := (injective_iff_map_eq_zero _).2 fun s e => by
    obtain ⟨p, rfl⟩ := pb.exists_eq_aeval' s
    rw [pb.lift_aeval, minpoly.isIntegrallyClosed_dvd_iff ⟨q, m, z⟩, w246276 m ir z] at e
    rwa [minpoly.isIntegrallyClosed_dvd_iff pb.isIntegral_gen, hq]
  let φ := IsFractionRing.liftAlgHom (K := FractionRing (AdjoinRoot q)) w379032
  have e : ∀ s, φ (algebraMap (AdjoinRoot q) _ s) = f s := fun s => IsFractionRing.lift_algebraMap (g := f.toRingHom) w379032 s
  have e1 : ∀ s, f s = ∑ i, pb.basis.equivFun s i • η ^ (i : ℕ) := fun s => by
    conv_lhs => rw [← pb.basis.sum_equivFun s]
    simp only [map_sum, map_smul, pb.basis_eq_pow, map_pow, f, pb.lift_gen]
  obtain ⟨s, rfl⟩ := pb.basis.equivFun.surjective g
  refine (Submodule.span_le (p := Submodule.comap pb.basis.equivFun.toLinearMap (Submodule.span _ {g | IsIntegral
    (MvPolynomial σ k) ((∑ i, g i • η ^ (i : Fin pb.dim).1) / q.derivative.aeval η) ∧ ∀ i, (g i).totalDegree ≤ w236842 h R}))).2 (fun s a => by
    exact Submodule.mem_comap.2 (Submodule.subset_span ⟨a.1, a.2⟩))
    (w521833 H pb hq r1 r2 w080042 w773159 (fun s => IsIntegral (MvPolynomial σ k) ((∑ i, pb.basis.equivFun s i • η ^ (i : ℕ)) /
      q.derivative.aeval η)) (fun s => ?_) s hg)
  rw [← e1, ← pb.lift_aeval η z', ← e, ← e, ← map_div₀, isIntegral_algHom_iff φ φ.toRingHom.injective]
  exact ⟨fun a => a.tower_top, isIntegral_trans _⟩

theorem w075445 (m x : ℕ) : 2 ^ x ≤ ack (m + 3) x ∧ 2 * x + 3 ≤ ack (m + 3) x := by
  refine ⟨le_trans ?_ (ack_mono_left x (Nat.le_add_left 3 m)), ack_two x ▸ ack_mono_left x (by omega : 2 ≤ m + 3)⟩
  show _ ≤ ack 3 x
  rw [ack_three, pow_add]
  have := Nat.one_le_two_pow (n := x)
  omega
theorem w249067 (m x : ℕ) : 2 * ((x + 1) * x) + 3 ≤ ack (m + 3) (ack (m + 3) x) := by
  refine le_trans ?_ ((w075445 m _).1.trans (ack_mono_right _ (w075445 m x).2))
  rw [pow_add, mul_comm 2 x, pow_mul]
  have := Nat.lt_two_pow_self (n := x)
  nlinarith
theorem v858917 (m n x : ℕ) : (ack m)^[n] x ≤ ack (m + 1) (x + n) := by
  induction n with
  | zero => exact (lt_ack_right _ _).le
  | succ n ih => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right _ ih
theorem w301140 {n x : ℕ} (h : n ≤ x) : (2 ^ ·)^[3 * n] x ≤ (ack 4)^[3] x := by
  exact ((ack_mono_right 3).le_iterate_of_le (fun y => (w075445 0 y).1) _ x).trans ((v858917 3 _ x).trans (ack_mono_right 4
    (le_trans (by omega) ((w075445 1 (2 * x + 3)).2.trans (ack_mono_right 4 (w075445 1 x).2)))))
theorem w118237 {h : ℕ → ℕ} {m c R : ℕ} (hh : ∀ x, h x ≤ (ack (m + 3))^[c] x) (hc : c ≤ R) : w236842 h R ≤ (ack (m + 4))^[7] R := by
  have id : ∀ m c x, x ≤ (ack m)^[c] x := fun m c => Function.id_le_iterate_of_id_le (fun n => (lt_ack_right m n).le) c
  have s : ∀ g, v512875 h g ≤ (ack (m + 3))^[c + 3 + 1] g := fun g => by
    have a : (2 * g + 1) ^ g ≤ 2 ^ ((g + 1) * g) := by
      rw [pow_mul, pow_succ]
      exact Nat.pow_le_pow_left (by have := Nat.lt_two_pow_self (n := g); omega) _
    have b : g < 2 ^ ((g + 1) * g) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left g g.succ_pos))
    have w : ((2 * g + 1) ^ g + 1) ^ 2 + 2 * g ≤ (ack (m + 3))^[3] g :=
      le_trans (by rw [pow_add, mul_comm 2 (_ * _), pow_mul 2 _ 2]; nlinarith [Nat.pow_le_pow_left a 2])
        ((w075445 m _).1.trans (ack_mono_right _ (w249067 m g)))
    have := (hh _).trans ((ack_mono_right _).iterate c w)
    rw [← Function.iterate_add_apply] at this
    rw [Function.iterate_succ_apply', v512875]
    exact le_trans (by have := id (m + 3) (c + 3) g; omega) (w075445 m ((ack (m + 3))^[c + 3] g)).2
  have w097175 := ack_mono_right (m + 4)
  have p : R * (3 * R + 3 * R * R) + 2 * R + 1 + (c + 3 + 1) * (2 * (R * (R * (3 * R + 3 * R * R)))) ≤ (ack (m + 4))^[4] R := by
    refine le_trans ?_ ((w075445 (m + 1) _).1.trans (w097175 ((w075445 (m + 1) _).2.trans (w097175 ((w075445 (m + 1) _).2.trans (w097175 (w075445 (m + 1) R).2))))))
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos (by omega : R * 5 + 7 ≤ _))
    rw [pow_add, pow_mul]
    have a := Nat.lt_two_pow_self (n := R)
    generalize 2 ^ R = y at a
    have b : R ≤ y := a.le
    have u : ∀ i ≤ 5, y ^ i ≤ y ^ 5 := fun i l => Nat.pow_le_pow_right (by omega) l
    calc _ ≤ y * (3 * y + 3 * y * y) + 2 * y + 1 + (y + 3 + 1) * (2 * (y * (y * (3 * y + 3 * y * y)))) := by gcongr; omega
      _ = y ^ 0 + 2 * y ^ 1 + 3 * y ^ 2 + 27 * y ^ 3 + 30 * y ^ 4 + 6 * y ^ 5 := by ring
      _ ≤ _ := by linarith [u 0 (by omega), u 1 (by omega), u 2 (by omega), u 3 (by omega), u 4 (by omega)]
  have G := (((ack_mono_right _).iterate _).le_iterate_of_le s _ _).trans
    ((congrFun (Function.iterate_mul _ _ _) _).ge.trans ((v858917 _ _ _).trans (w097175 p)))
  refine le_trans ?_ (w249067 (m + 1) (ack (m + 4) ((ack (m + 4))^[4] R)))
  have := (id (m + 4) 4 R).trans (lt_ack_right (m + 4) _).le
  rw [w236842]
  nlinarith [Nat.mul_le_mul (Nat.add_le_add G this) (Nat.succ_le_succ this)]

end w399838.K.w536022
