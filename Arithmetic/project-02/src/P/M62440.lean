import P.M83199

noncomputable section

open NumberField MvPolynomial Matrix
open scoped LaurentSeries

namespace w439130.w705092.w151119.w800487
open w541206 w541206.v476208

theorem w306198 {σ R S : Type} [CommRing R] [CommRing S] [Algebra R S] {G : MvPolynomial σ R}
    {n : ℕ} (hG : G.IsHomogeneous n) (r : S) (f : σ → S) :
    aeval (fun i => r * f i) G = r ^ n * aeval f G := by
  classical
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have w795580 : ∑ i ∈ s.support, s i = n := by
    have := hG.degree_eq_sum_deg_support hs
    simpa [Finsupp.degree] using this.symm
  rw [Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [w795580]
  ring

theorem w359670 {σ τ R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (f : σ → MvPolynomial τ R)
    (p : MvPolynomial σ R) : map φ (aeval f p) = aeval (fun i => map φ (f i)) (map φ p) := by
  rw [MvPolynomial.map_aeval, aeval_def, eval₂_map, coe_eval₂Hom]
  congr 1
  ext r : 1
  simp [algebraMap_eq]

theorem w319597 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ)
    (G : w042895 R) : v080867 Δ (map φ G) = φ (v080867 Δ G) := by
  simp only [v080867, coeff_map]
  exact (MvPolynomial.comp_aeval_apply (f := fun m => G.coeff m) φ.toIntAlgHom Δ).symm


def v942309 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : Subring F where
  carrier := {a | w a ≤ 1}
  mul_mem' {a b} ha hb := by
    change w a ≤ 1 at ha
    change w b ≤ 1 at hb
    change w (a * b) ≤ 1
    rw [map_mul]
    nlinarith [apply_nonneg w a, apply_nonneg w b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (w.add_le a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

section w877358
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)

theorem w584839 {a : F} : a ∈ v942309 w ↔ w a ≤ 1 := Iff.rfl

theorem w589387 {a : v942309 w} : IsUnit a ↔ w (a : F) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : w ((u : v942309 w) : F) ≤ 1 := (u : v942309 w).2
    have h2 : w (((u⁻¹ : (v942309 w)ˣ) : v942309 w) : F) ≤ 1 := ((u⁻¹ : (v942309 w)ˣ) : v942309 w).2
    have h3 : w ((u : v942309 w) : F) * w (((u⁻¹ : (v942309 w)ˣ) : v942309 w) : F) = 1 := by
      rw [← map_mul, ← Subring.coe_mul, Units.mul_inv]
      simp
    nlinarith [apply_nonneg w ((u : v942309 w) : F), apply_nonneg w (((u⁻¹ : (v942309 w)ˣ) : v942309 w) : F)]
  · intro h
    have ha : (a : F) ≠ 0 := fun h0 => by simp [h0] at h
    let b : v942309 w := ⟨(a : F)⁻¹, by
      show w (a : F)⁻¹ ≤ 1
      rw [map_inv₀, h]
      simp⟩
    have hab : a * b = 1 := Subtype.ext (by simp [b, ha])
    exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, rfl⟩

theorem w706399 : IsLocalRing (v942309 w) := IsLocalRing.of_nonunits_add fun a b ha hb => by
  simp only [mem_nonunits_iff, w589387] at ha hb ⊢
  have ha' : w (a : F) < 1 := lt_of_le_of_ne a.2 ha
  have hb' : w (b : F) < 1 := lt_of_le_of_ne b.2 hb
  have := (w.add_le a b).trans_lt (max_lt ha' hb')
  push_cast
  exact this.ne

theorem v586725 (n : ℕ) : w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (w.add_le _ _).trans (max_le ih (by simp))

end w877358

theorem w675030 {δ : ℕ} (hδ : 3 ≤ δ) : (δ + 2).factorial ∣ small (w236986 δ) := by
  unfold small
  apply Nat.factorial_dvd_factorial
  obtain ⟨k, rfl⟩ : ∃ k, δ = k + 3 := ⟨δ - 3, by omega⟩
  have h1 : k + 1 ≤ w236986 (k + 3) := by
    simp only [w236986, show k + 3 - 1 = k + 2 by omega, Nat.choose_two_right]
    apply (Nat.le_div_iff_mul_le (by norm_num)).2
    rw [show k + 2 - 1 = k + 1 by omega]
    nlinarith
  calc k + 3 + 2 ≤ 4 * w236986 (k + 3) + 2 := by omega
    _ ≤ (4 * w236986 (k + 3) + 2) ^ 4 := Nat.le_self_pow (by norm_num) _

theorem w872775 {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hΔ : w900539 δ Δ) {O : Type}
    [CommRing O] {G : w042895 O} (hG : G.IsHomogeneous δ) (hu : IsUnit (v080867 Δ G)) : w209013 G := by
  intro L _ ρ y _ w564680
  by_contra hy
  let ρ' : O →+* AlgebraicClosure L := (algebraMap L (AlgebraicClosure L)).comp ρ
  have hz : ∃ z ≠ (0 : Fin 3 → AlgebraicClosure L), w466165 (map ρ' G) z = 0 := by
    refine ⟨fun i => algebraMap L (AlgebraicClosure L) (y i), ?_, ?_⟩
    · intro h
      apply hy
      funext i
      have := congrFun h i
      simpa using this
    · funext i
      simp only [w466165, pderiv_map, aeval_def, eval₂_map, Pi.zero_apply]
      rw [show (algebraMap (AlgebraicClosure L) (AlgebraicClosure L)).comp ρ' =
        (algebraMap L (AlgebraicClosure L)).comp ρ from rfl]
      have := MvPolynomial.eval₂_comp_left (algebraMap L (AlgebraicClosure L)) ρ y (pderiv i G)
      rw [w564680 i, map_zero] at this
      exact this.symm
  have := (hΔ.2.2 (AlgebraicClosure L) (map ρ' G) (hG.map ρ')).2 hz
  rw [w319597] at this
  exact (hu.map ρ').ne_zero this

theorem w505549 {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ) (hΔ : w900539 δ Δ) {R : Type}
    [CommRing R] : v080867 Δ (0 : w042895 R) = 0 := by
  have h0 : Δ.coeff 0 = 0 := hΔ.1.coeff_eq_zero (by
    have : 0 < (δ - 1) ^ 2 := pow_pos (by omega) 2
    simp [Finsupp.degree]
    omega)
  have hc : (fun m => (0 : w042895 R).coeff m) = (0 : (Fin 3 →₀ ℕ) → R) := by
    funext m
    simp
  rw [v080867, hc, aeval_zero, constantCoeff_eq, h0,
    map_zero]

theorem w790828 (w134777 : w226772) (position : v612951) (w150752 : w947985) {δ : ℕ}
    (w482450 : ∀ {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] {G₀ : w042895 O} {X₀ : Fin 3 → O⸨X⸩},
      w747219 δ G₀ X₀ → ∃ D : w569116 O (w236986 δ), D.v225906 ∧ D.w184541 (fun _ : Unit => 1) ∧
        ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : O →+* R'), (D.map φ).ring = v110816 fun i => (X₀ i).map φ)
    {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ) (hΔ : w900539 δ Δ) {F : Type} [Field F]
    [NumberField F] {G : w042895 F} {x : Fin 3 → F} (hG : G.IsHomogeneous δ) (w387345 : w209013 G) (hx : eval x G = 0)
    (hx0 : x ≠ 0) {X : Fin 3 → F⸨X⸩} {ρ : F⸨X⸩} (hX : w863326 G x X ρ) (w : FinitePlace F) (a : F)
    (hw : w (small (w236986 δ)) = 1) (ha : ∀ m, w (a * G.coeff m) ≤ 1) (w772044 : w (v080867 Δ (C a * G)) = 1) :
    w060234 (w236986 δ) (v110816 X) w.1 := by
  classical
  have : IsLocalRing (v942309 w) := w706399 w
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul, w505549 hδ hΔ, map_zero] at w772044
    exact zero_ne_one w772044
  obtain ⟨G₁, hG₁⟩ : C a * G ∈ Set.range (MvPolynomial.map (v942309 w).subtype) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro b hb
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hb
    refine ⟨⟨_, ?_⟩, rfl⟩
    rw [w584839]
    change w ((C a * G).coeff m) ≤ 1
    rw [coeff_C_mul]
    exact ha m
  have w847192 : G₁.IsHomogeneous δ := by
    refine IsHomogeneous.of_map (f := (v942309 w).subtype) Subtype.val_injective ?_
    rw [show (MvPolynomial.map (v942309 w).subtype G₁) = C a * G from hG₁]
    simpa using hG.C_mul a
  have hu : IsUnit (v080867 Δ G₁) := by
    rw [w589387]
    have := w319597 (v942309 w).subtype Δ G₁
    rw [hG₁] at this
    rw [show ((v080867 Δ G₁ : v942309 w) : F) = (v942309 w).subtype (v080867 Δ G₁) from rfl, ← this, w772044]
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => w (x j)) Finset.univ_nonempty
  have hxi : x i ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx0
    intro h0
    have := hi j (Finset.mem_univ _)
    rw [h0, map_zero] at this
    exact hj (by simpa using le_antisymm this (apply_nonneg w _))
  have hpos : 0 < w (x i) := FinitePlace.pos_iff.2 hxi
  let x₁ : Fin 3 → v942309 w := fun j => ⟨(x i)⁻¹ * x j, by
    rw [w584839, map_mul, map_inv₀, inv_mul_le_iff₀ hpos, mul_one]
    exact hi j (Finset.mem_univ _)⟩
  have hx₁ : ∀ j, ((x₁ j : v942309 w) : F) = (x i)⁻¹ * x j := fun j => rfl
  have heval : eval x₁ G₁ = 0 := by
    apply Subtype.val_injective
    change (v942309 w).subtype (eval x₁ G₁) = 0
    rw [show eval x₁ G₁ = eval₂ (RingHom.id _) x₁ G₁ from rfl, hom_eval₂, RingHom.comp_id, ← eval_map, hG₁,
      eval_mul, eval_C]
    have := w306198 hG (x i)⁻¹ x
    have h2 : eval (fun j => (x i)⁻¹ * x j) G = 0 := by
      have h3 : eval x G = aeval x G := rfl
      change aeval (fun j => (x i)⁻¹ * x j) G = 0
      rw [this, ← h3, hx, mul_zero]
    rw [show (fun j => (v942309 w).subtype (x₁ j)) = fun j => (x i)⁻¹ * x j from rfl, h2, mul_zero]
  have hunit : IsUnit (x₁ i) := by
    rw [w589387, hx₁, inv_mul_cancel₀ hxi, map_one]
  have hfac : IsUnit (((δ + 2).factorial : ℕ) : v942309 w) := by
    rw [w589387]
    obtain ⟨k, hk⟩ := w675030 hδ
    rw [hk, Nat.cast_mul, map_mul] at hw
    have h1 := v586725 w (δ + 2).factorial
    have h2 := v586725 w k
    push_cast
    nlinarith [apply_nonneg w (((δ + 2).factorial : ℕ) : F), apply_nonneg w (k : F)]
  obtain ⟨M, c, X₁, w006910, w397547⟩ := position δ (v942309 w) G₁ x₁ w847192 (w872775 hΔ w847192 hu)
    heval ⟨i, hunit⟩ hfac
  obtain ⟨D, w675665, w296089, w378662⟩ := w482450 w397547
  obtain ⟨ρ₁, hb₁⟩ := w397547.2.2.2.2.2
  have hbF := ((w134777 δ (v942309 w) _ w397547.1).2 _ X₁ ρ₁ hb₁).2.1 F (v942309 w).subtype
  let M' : GL (Fin 3) F := Matrix.GeneralLinearGroup.map (v942309 w).subtype M
  have w557112 : ((x i) • M'.1).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hxi) (Matrix.GeneralLinearGroup.det_ne_zero M')
  let N : GL (Fin 3) F := Matrix.GeneralLinearGroup.mkOfDetNeZero ((x i) • M'.1) w557112
  have hc₂ : (c : F) * a * ((x i) ^ δ)⁻¹ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ha0) (inv_ne_zero (pow_ne_zero _ hxi))
    intro h0
    exact c.ne_zero (Subtype.val_injective h0)
  have w990265 : (fun k => MvPolynomial.map (v942309 w).subtype
      (((M : Matrix (Fin 3) (Fin 3) (v942309 w)).map C *ᵥ MvPolynomial.X) k)) =
      (M'.1.map C *ᵥ MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) F) := by
    funext k
    simp [M', mulVec, dotProduct]
  have hNX : (N.1.map C *ᵥ MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) F) =
      fun k => C (x i) * (M'.1.map C *ᵥ MvPolynomial.X) k := by
    funext k
    simp [N, Matrix.GeneralLinearGroup.mkOfDetNeZero, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have heq : MvPolynomial.map (v942309 w).subtype
      (C (c : v942309 w) * aeval ((M : Matrix (Fin 3) (Fin 3) (v942309 w)).map C *ᵥ MvPolynomial.X) G₁) =
      C ((Units.mk0 _ hc₂ : Fˣ) : F) * aeval (N.1.map C *ᵥ MvPolynomial.X) G := by
    rw [map_mul, map_C, w359670, w990265, hG₁, hNX, w306198 hG, map_mul, aeval_C,
      algebraMap_eq, Units.val_mk0]
    simp only [← mul_assoc, ← C_pow, ← C_mul]
    congr 2
    field_simp
    rfl
  obtain ⟨hreg, ρ', hb'⟩ := ((w134777 δ F _ (w397547.1.map (v942309 w).subtype)).2 _ _ _ hbF).2.2.2.1 N
    (Units.mk0 _ hc₂) G heq
  have w374197 : N.1 *ᵥ ((v942309 w).subtype ∘ ![0, 1, 0]) = x := by
    funext k
    have h1 := RingHom.map_mulVec (v942309 w).subtype (M : Matrix (Fin 3) (Fin 3) (v942309 w)) ![0, 1, 0] k
    rw [w006910] at h1
    have h2 : N.1 = (x i) • M'.1 := rfl
    rw [h2, smul_mulVec, Pi.smul_apply, smul_eq_mul]
    have h3 : M'.1 = (M : Matrix (Fin 3) (Fin 3) (v942309 w)).map (v942309 w).subtype := rfl
    rw [h3, ← h1]
    change x i * ((x i)⁻¹ * x k) = x k
    field_simp
  rw [w374197] at hb'
  have w564680 : w466165 G x ≠ 0 := by
    intro h
    apply hx0
    refine w387345 F (RingHom.id F) x hx fun k => ?_
    exact congrFun h k
  obtain ⟨μ, Φ, hΦ, w428092⟩ := ((w134777 δ F G hG).2 x X ρ hX).2.2.2.2 (Field.toIsField F) hx0 w564680 _ ρ' hb'
  have hg : 0 < w236986 δ := Nat.choose_pos (by omega)
  exact w150752 F (w236986 δ) (v110816 X) w (v942309 w) D μ Φ hg (fun _ => Iff.rfl) hw w675665 w296089 hΦ
    (w428092.trans (hreg.trans (w378662 F (v942309 w).subtype).symm))

end w439130.w705092.w151119.w800487
