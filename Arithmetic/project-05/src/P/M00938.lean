module
public import P.M45519
public import P.M72775

@[expose] public section

noncomputable section
namespace w387988.w430892
open Polynomial w439130.V.w618655

namespace w480672

theorem w934611 {j : ℕ} (hj : j ≠ 0) (p : ℤ[X]) (k : ℕ) :
    (p * X ^ k) %ₘ (X ^ j - 1) = ∑ l ∈ Finset.range (p.natDegree + 1), C (p.coeff l) * X ^ ((l + k) % j) := by
  have hg : (X ^ j - 1 : ℤ[X]).Monic := by simpa using monic_X_pow_sub_C (1 : ℤ) hj
  rw [modByMonic_eq_of_dvd_sub hg (p₂ := ∑ l ∈ Finset.range (p.natDegree + 1), C (p.coeff l) * X ^ ((l + k) % j)),
    (modByMonic_eq_self_iff hg).2]
  · rw [show (X ^ j - 1 : ℤ[X]) = X ^ j - C 1 by rw [C_1], degree_X_pow_sub_C (Nat.pos_of_ne_zero hj),
      degree_lt_iff_coeff_zero]
    intro m hm
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [coeff_C_mul_X_pow, ite_eq_right]
    have := Nat.mod_lt (l + k) (Nat.pos_of_ne_zero hj)
    omega
  · rw [show p * X ^ k = ∑ l ∈ Finset.range (p.natDegree + 1), C (p.coeff l) * X ^ l * X ^ k by
      rw [← Finset.sum_mul, ← p.as_sum_range_C_mul_X_pow], ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun l _ => ?_
    rw [mul_assoc, ← pow_add, ← mul_sub]
    refine dvd_mul_of_dvd_right ?_ _
    rw [show (X : ℤ[X]) ^ (l + k) = X ^ ((l + k) % j) * (X ^ j) ^ ((l + k) / j) by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div], ← mul_sub_one]
    refine dvd_mul_of_dvd_right ?_ _
    simpa using sub_dvd_pow_sub_pow (X ^ j : ℤ[X]) 1 ((l + k) / j)

theorem w794790 {j c : ℕ} (hj : j ≠ 0) {p : ℤ[X]} (hp : w849874 c p) (k i : ℕ) :
    |((p * X ^ k) %ₘ (X ^ j - 1)).coeff i| ≤ (((c + 1) * c : ℕ) : ℤ) := by
  rw [w934611 hj, finsetSum_coeff]
  have w220495 : ∀ l ∈ Finset.range (p.natDegree + 1), |(C (p.coeff l) * X ^ ((l + k) % j)).coeff i| ≤ (c : ℤ) := by
    intro l _
    rw [coeff_C_mul_X_pow]
    split_ifs
    · rw [Int.abs_eq_natAbs]; exact_mod_cast hp.2 l
    · simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum w220495).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact_mod_cast Nat.mul_le_mul_right c (Nat.succ_le_succ hp.1)

theorem w241467 {Φ : ℤ[X]} (hΦ : w284851 Φ) {c j : ℕ} (hc : w849874 c Φ) (hj : j ≠ 0) :
    ∃ (a b : ℤ[X]) (R : ℤ), R ≠ 0 ∧ R.natAbs ≤ j.factorial * ((c + 1) * c) ^ j ∧
      a * Φ + b * (X ^ j - 1) = C R := by
  classical
  have hg : (X ^ j - 1 : ℤ[X]).Monic := by simpa using monic_X_pow_sub_C (1 : ℤ) hj
  let pb := AdjoinRoot.powerBasis' hg
  have hdim : pb.dim = j := by
    rw [AdjoinRoot.powerBasis'_dim, show (X ^ j - 1 : ℤ[X]) = X ^ j - C 1 by rw [C_1], natDegree_X_pow_sub_C]
  let L := Algebra.leftMulMatrix pb.basis (AdjoinRoot.mk (X ^ j - 1) Φ)
  have hch : aeval (AdjoinRoot.mk (X ^ j - 1) Φ) L.charpoly = 0 := by
    apply Algebra.leftMulMatrix_injective pb.basis
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    exact Matrix.aeval_self_charpoly L
  have w062960 : ∀ r : ℤ[X], aeval (AdjoinRoot.mk (X ^ j - 1) Φ) r = AdjoinRoot.mk (X ^ j - 1) (aeval Φ r) := by
    intro r
    rw [aeval_def, aeval_def, Polynomial.hom_eval₂]
    congr 1
  obtain ⟨b, hb⟩ : (X ^ j - 1 : ℤ[X]) ∣ Φ * aeval Φ L.charpoly.divX + C (L.charpoly.coeff 0) := by
    have h := hch
    rw [← X_mul_divX_add L.charpoly, map_add, map_mul, aeval_X, aeval_C, w062960, AdjoinRoot.algebraMap_eq] at h
    rw [← AdjoinRoot.mk_eq_zero, map_add, map_mul, AdjoinRoot.mk_C]
    exact h
  have w557112 : L.det ≠ 0 := by
    obtain ⟨a₀, b₀, R₀, hR₀, h₀⟩ := hΦ j hj
    have e := congrArg (AdjoinRoot.mk (X ^ j - 1)) h₀
    rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, AdjoinRoot.mk_C,
      ← AdjoinRoot.algebraMap_eq] at e
    have en := congrArg (Algebra.norm ℤ) e
    have hn : Algebra.norm ℤ (AdjoinRoot.mk (X ^ j - 1) Φ) = L.det := Algebra.norm_eq_matrix_det pb.basis _
    rw [map_mul, Algebra.norm_algebraMap_of_basis pb.basis, hn] at en
    intro h0
    rw [h0, mul_zero] at en
    exact pow_ne_zero _ hR₀ en.symm
  have w997474 := Matrix.det_eq_sign_charpoly_coeff L
  refine ⟨-aeval Φ L.charpoly.divX, b, L.charpoly.coeff 0, fun h0 => w557112 (by rw [w997474, h0, mul_zero]), ?_,
    by linear_combination -hb⟩
  have w023342 : ∀ i k, AbsoluteValue.abs (L i k) ≤ (((c + 1) * c : ℕ) : ℤ) := by
    intro i k
    change |Algebra.leftMulMatrix pb.basis (AdjoinRoot.mk (X ^ j - 1) Φ) i k| ≤ _
    rw [Algebra.leftMulMatrix_eq_repr_mul, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen, ← AdjoinRoot.mk_X]
    dsimp only
    rw [← map_pow, ← map_mul]
    change |((AdjoinRoot.powerBasisAux' hg).repr _ i)| ≤ _
    have hr := AdjoinRoot.powerBasisAux'_repr_apply_to_fun hg (AdjoinRoot.mk (X ^ j - 1) (Φ * X ^ (k : ℕ))) i
    rw [AdjoinRoot.modByMonicHom_mk] at hr
    erw [hr]
    exact w794790 hj hc _ _
  have hle := Matrix.det_le w023342
  have hcard : Fintype.card (Fin pb.dim) = j := by rw [Fintype.card_fin, hdim]
  rw [w997474, hcard, AbsoluteValue.abs_apply, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul] at hle
  rw [← Int.ofNat_le, Int.natCast_natAbs]
  push_cast at hle ⊢
  rwa [nsmul_eq_mul] at hle

section Conjugate
variable {W : Type} [AddCommGroup W] {e e' f : Module.End ℤ W}

theorem v332115 (h₁ : e' * e = 1) (h₂ : e * e' = 1) (n : ℕ) : (e' * f * e) ^ n = e' * f ^ n * e := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mul_one, h₁]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [mul_assoc]
    rw [← mul_assoc e e', h₂, one_mul]

theorem v938577 (h₁ : e' * e = 1) (h₂ : e * e' = 1) (p : ℤ[X]) :
    aeval (e' * f * e) p = e' * aeval f p * e := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, mul_add, add_mul]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, v332115 h₁ h₂]
    simp only [← mul_assoc]
    rw [Algebra.commutes a e']

end Conjugate

theorem w871804 {c : ℕ} {Φ : ℤ[X]} (hΦ : w849874 c Φ) : w849874 (2 * c + 1) (Φ * (X - C 1)) := by
  refine ⟨natDegree_mul_le.trans (by have := natDegree_X_sub_C_le (1 : ℤ); have := hΦ.1; omega), fun i => ?_⟩
  rw [mul_sub, mul_comm Φ, coeff_sub, mul_comm, C_1, mul_one]
  rcases i with _ | i
  · rw [coeff_mul_X_zero, zero_sub, Int.natAbs_neg]; have := hΦ.2 0; omega
  · rw [coeff_mul_X]
    have := Int.natAbs_sub_le (Φ.coeff i) (Φ.coeff (i + 1))
    have := hΦ.2 i; have := hΦ.2 (i + 1); omega

end w480672

open w480672 in
theorem w405235 : w480672 := by
  intro G G' w513829 w784561 w102958 S g θ hab Ω _ _ _ _ _ _ P o ξ T Ψ F w995398 hFg
  classical
  have hG : w767388 G := w513829.1
  obtain ⟨V, σ, Φ, hV, w366763, w001928, w194465, hΦ, hΦs, hrel⟩ := w784561 S g θ hab Ω P o ξ T Ψ F w995398 hFg
  have w378092 : ∀ {i x : ℕ}, i ≤ 99 → x ≤ G^[i] g → x ≤ G' g := fun hi hx =>
    hx.trans ((hG.w324033 hi le_rfl).trans ((hG.w519721 (n := 99)
      (by have := hG.w877084 99 g; omega)).trans (by simpa using w513829.2 g)))
  set c := G g
  have hc1 : c ≤ G^[1] g := le_rfl
  have w009678 : c ≤ G^[2] g := hG.up hc1 (by norm_num)
  have hg1 : g ≤ 2 * c + 1 := by have := hG.v269580 g; omega
  have hc3 : 2 * c + 1 ≤ G^[3] g := by
    have h3 : 3 * c ≤ G^[3] g := hG.v904578 (x := 3) (le_trans (by norm_num) (hG.w397981 g)) w009678
    have := hG.v269580 g
    omega
  set j := (G (2 * c + 1)).factorial
  have w387942 : j ≤ G^[5] g := hG.v435866 (hG.v073861 hc3)
  have h1 : 1 ≤ G^[1] g := by have := hG.v269580 g; change 1 ≤ G g; omega
  have hB : (c + 1) * c ≤ G^[5] g := hG.up (hG.v904578 (hG.v707039 hc1 h1) w009678) (by norm_num)
  · have hR := hG.v904578 (hG.v435866 w387942) (hG.up (hG.v049081 hB w387942) (by norm_num))
    have w120671 : Φ ≠ 0 := by
      rintro rfl
      obtain ⟨a, b, R, hR, h⟩ := hΦ 1 one_ne_zero
      have h1 := congrArg (Polynomial.eval 1) h
      have h2 : (0 : ℤ) = R := by simpa using h1
      exact hR h2.symm
    obtain ⟨a, b, R, w221876, w551013, hab'⟩ := w241467 hΦ hΦs (Nat.factorial_ne_zero (G (2 * c + 1)))
    refine ⟨V, R.natAbs, hV.mono (w378092 (i := 1) (by norm_num) hc1), w366763, Int.natAbs_ne_zero.2 w221876,
      w378092 (i := 7) (by norm_num) (w551013.trans hR), ?_⟩
    intro x w n hx hgen hn hfix τ w268580 w619818
    have hstab : ∀ ρ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V, ρ t = t) → ∀ h ∈ Ψ.H, S.v089970 ρ h ∈ Ψ.H :=
      fun ρ hρ h hh => ((Ψ.w295041 ρ fun t ht => hρ t (w366763 ht)) h).2.1 hh
    have w881007 : ∀ ρ ∈ F.fixingSubgroup, (∀ t ∈ V, ρ t = t) →
        Polynomial.aeval (S.v089970 σ) Φ (S.v089970 ρ x - x) ∈ Ψ.H := fun ρ w464901 w883543 =>
      hrel x w n hx (hgen.mono (w378092 (i := 1) (by norm_num) hc1)) hn hfix ρ w464901 w883543
    have hper : ∀ ρ ∈ F.fixingSubgroup, (∀ t ∈ V, ρ t = t) →
        (S.v089970 σ ^ j) (S.v089970 ρ x) - S.v089970 ρ x ∈ Ψ.H := by
      intro ρ w464901 w883543
      have w491418 : ∀ t ∈ V, ρ⁻¹ t = t := fun t ht => by
        rw [AlgEquiv.aut_inv]; exact ρ.symm_apply_eq.2 (w883543 t ht).symm
      have e₁ : S.v089970 ρ⁻¹ * S.v089970 ρ = 1 := by rw [← S.w963817, inv_mul_cancel, S.v834731]
      have e₂ : S.v089970 ρ * S.v089970 ρ⁻¹ = 1 := by rw [← S.w963817, mul_inv_cancel, S.v834731]
      have hE : ∀ z, S.v089970 ρ (S.v089970 ρ⁻¹ z) = z := fun z => by
        rw [← Module.End.mul_apply, e₂, Module.End.one_apply]
      have hconj : S.v089970 (ρ⁻¹ * σ * ρ) = S.v089970 ρ⁻¹ * S.v089970 σ * S.v089970 ρ := by rw [S.w963817, S.w963817]
      have hx₁ : Polynomial.aeval (S.v089970 (ρ⁻¹ * σ * ρ)) (Φ * (X - C 1)) x ∈ Ψ.H := by
        rw [hconj, v938577 e₁ e₂, Module.End.mul_apply, Module.End.mul_apply, map_mul, Module.End.mul_apply]
        refine hstab _ w491418 _ ?_
        have hd : Polynomial.aeval (S.v089970 σ) (X - C 1 : ℤ[X]) (S.v089970 ρ x) = (S.v089970 (σ * ρ) x - x) - (S.v089970 ρ x - x) := by
          rw [S.w963817]; simp
        rw [hd, map_sub]
        exact Ψ.H.sub_mem (w881007 _ (F.fixingSubgroup.mul_mem w001928 w464901) fun t ht => by
          rw [AlgEquiv.mul_apply, w883543 t ht, w194465 t ht]) (w881007 ρ w464901 w883543)
      have hd := w102958 S (2 * c + 1) θ (hab.1.mono hg1) Ω P o ξ T (Ψ.mono hg1) (ρ⁻¹ * σ * ρ) (Φ * (X - C 1)) x w
        (fun t ht => by
          have ht' := w366763 ht
          rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, w883543 t ht', w194465 t ht', w491418 t ht'])
        (mul_ne_zero w120671 (X_sub_C_ne_zero 1)) (w871804 hΦs) hx
        (hgen.mono (w378092 (i := 4) (by norm_num) (hG.v073861 hc3))) hx₁
      change (S.v089970 (ρ⁻¹ * σ * ρ) ^ j) x - x ∈ Ψ.H at hd
      rw [hconj, v332115 e₁ e₂] at hd
      have := hstab ρ w883543 _ hd
      rwa [map_sub, Module.End.mul_apply, Module.End.mul_apply, hE] at this
    have h₁ := hper τ w268580 w619818
    have h₀ := hper 1 (one_mem _) fun t _ => rfl
    rw [S.v834731, Module.End.one_apply] at h₀
    have h₂ : (S.v089970 σ ^ j) (S.v089970 τ x - x) - (S.v089970 τ x - x) ∈ Ψ.H := by
      rw [map_sub]
      convert Ψ.H.sub_mem h₁ h₀ using 1
      abel
    have w163894 := w374319.w630581 Ψ.H (hstab σ w194465) hab' (w881007 τ w268580 w619818) h₂
    have w083233 : ((R.natAbs : ℤ)) • (S.v089970 τ x - x) ∈ Ψ.H := by
      rcases Int.natAbs_eq R with h | h
      · rwa [← h]
      · rw [show (R.natAbs : ℤ) = -R by omega, neg_zsmul]
        exact Ψ.H.neg_mem w163894
    rwa [natCast_zsmul] at w083233

end w387988.w430892
