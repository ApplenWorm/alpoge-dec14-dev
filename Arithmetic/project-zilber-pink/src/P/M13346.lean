import Mathlib
import P.M39599
import P.M46262

set_option autoImplicit false
noncomputable section
namespace w581521.w248003
open NumberField Module
open E (w870640 w722121)
open Cardinal

theorem w539734 {R K L : Type} [Field R] [Countable R] [Field K] [Field L] [Algebra R K]
    [IsAlgClosed K] [IsAlgClosed L] (hK : ℵ₀ < #K) (hKL : #K = #L) (f : R →+* L) :
    ∃ σ : K ≃+* L, ∀ x, σ (algebraMap R K x) = f x := by
  let _ : Algebra R L := f.toAlgebra
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).2 (algebraMap R K).injective
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).2 (algebraMap R L).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R L
  have h1 : #K = #s := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    Cardinal.mk_le_aleph0 hK
  have h2 : #L = #t := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
    Cardinal.mk_le_aleph0 (hKL ▸ hK)
  obtain ⟨e⟩ := Cardinal.eq.1 (h1.symm.trans (hKL.trans h2))
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let g : Algebra.adjoin R (Set.range ((↑) : s → K)) ≃ₐ[R] Algebra.adjoin R (Set.range ((↑) : t → L)) :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv R e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv K L g.toRingEquiv, fun x => ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap K L g.toRingEquiv (algebraMap R _ x)
  rw [← IsScalarTower.algebraMap_apply] at h
  rw [h]
  show algebraMap _ L (g (algebraMap R _ x)) = f x
  rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  rfl

theorem w510187 (k : w870640) [NumberField k] : Countable k :=
  (Module.finBasis ℚ k).equivFun.injective.countable

theorem w173847 (k : w870640) [NumberField k] : (w239167 k).index = finrank ℚ k := by
  have := w510187 k
  let F : w509195 → (k →ₐ[ℚ] ℂ) := fun σ => ((σ : ℂ →+* ℂ).toRatAlgHom).comp (IsScalarTower.toAlgHom ℚ k ℂ)
  have hF : ∀ a b : w509195, F a = F b ↔ a⁻¹ * b ∈ w239167 k := by
    intro a b
    show F a = F b ↔ a⁻¹ * b ∈ fixingSubgroup w509195 (k : Set ℂ)
    rw [mem_fixingSubgroup_iff]
    constructor
    · intro h y hy
      have h' : a y = b y := AlgHom.congr_fun h ⟨y, hy⟩
      show a.symm (b y) = y
      rw [← h', a.symm_apply_apply]
    · intro h
      ext y
      have h' : a.symm (b y) = y := h y y.2
      show a y = b y
      exact (congrArg a h').symm.trans (a.apply_symm_apply _)
  have hsurj : Function.Surjective F := by
    intro φ
    obtain ⟨σ, hσ⟩ := w539734 (R := k) (K := ℂ) (L := ℂ)
      (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum) rfl φ.toRingHom
    exact ⟨σ, AlgHom.ext fun y => hσ y⟩
  let e : w509195 ⧸ w239167 k ≃ (k →ₐ[ℚ] ℂ) :=
    Equiv.ofBijective (Quotient.lift F fun a b h => (hF a b).2 (QuotientGroup.leftRel_apply.1 h))
      ⟨fun x y => Quotient.inductionOn₂ x y fun a b h => QuotientGroup.eq.2 ((hF a b).1 h),
       fun φ => let ⟨σ, h⟩ := hsurj φ; ⟨QuotientGroup.mk σ, h⟩⟩
  rw [Subgroup.index, Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]

def w726764 : w509195 →* (ℂ ≃ₐ[ℚ] ℂ) where
  toFun σ := RingEquiv.toRatAlgEquiv σ
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

abbrev w149981 (k : w870640) : w870640 := IntermediateField.normalClosure ℚ k ℂ

instance w482585 (k : w870640) [FiniteDimensional ℚ k] : Normal ℚ (w149981 k) :=
  (Algebra.IsAlgebraic.isNormalClosure_normalClosure (F := ℚ) (K := k) (L := ℂ)
    fun _ => IsAlgClosed.splits _).normal

def w828394 (k : w870640) [FiniteDimensional ℚ k] : w509195 →* (w149981 k ≃ₐ[ℚ] w149981 k) :=
  (AlgEquiv.restrictNormalHom (w149981 k)).comp w726764

theorem w896295 (k : w870640) [FiniteDimensional ℚ k] (σ : w509195) (x : w149981 k) :
    ((w828394 k σ x : w149981 k) : ℂ) = σ x :=
  AlgEquiv.restrictNormalHom_apply (w149981 k) (w726764 σ) x

theorem w946206 (c₁ e : ℕ) : ∃ C : ℕ, 5 ≤ C ∧ ∀ A : ℝ, 2 ≤ A → ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ e ≤ A ^ C := by
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * c₁ + e + 3 := ⟨_, rfl⟩
  have h2 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  have h4 : (4 : ℕ) ^ t = 2 ^ t * 2 ^ t := by rw [← mul_pow]; norm_num
  have w209487 := Nat.mul_le_mul h2 h2
  have hC : (2 * t + 1) * c₁ + e ≤ 4 ^ t := by rw [h4]; nlinarith
  have w008945 : 64 ≤ 4 ^ t := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 3 ≤ t by omega))
  have h5 : 5 + 4 ^ t ≤ 2 ^ (2 * t + 1) := by
    have : 2 ^ (2 * t + 1) = 2 * 4 ^ t := by rw [pow_succ, pow_mul]; norm_num; ring
    omega
  refine ⟨4 ^ t, by omega, fun A hA => ?_⟩
  have hA1 : (1 : ℝ) ≤ A := by linarith
  calc ((5 + 4 ^ t : ℕ) : ℝ) ^ c₁ * A ^ e ≤ ((2 : ℝ) ^ (2 * t + 1)) ^ c₁ * A ^ e := by
        gcongr; exact_mod_cast h5
    _ ≤ (A ^ (2 * t + 1)) ^ c₁ * A ^ e := by gcongr
    _ = A ^ ((2 * t + 1) * c₁ + e) := by rw [← pow_mul, ← pow_add]
    _ ≤ A ^ (4 ^ t) := pow_le_pow_right₀ hA1 hC

theorem w744644 (k : w870640) [FiniteDimensional ℚ k] (N : Subgroup w509195) :
    ∃ L : w870640, ∀ x, x ∈ L ↔ x ∈ w149981 k ∧ ∀ σ ∈ N, σ x = x := by
  refine ⟨(IntermediateField.fixedField (N.map (w828394 k))).map (w149981 k).val, fun x => ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨y, hy, rfl⟩ := (IntermediateField.mem_map _).1 h
    rw [IntermediateField.mem_fixedField_iff] at hy
    exact ⟨y.2, fun σ hσ => (w896295 k σ y).symm.trans (congrArg Subtype.val (hy _ ⟨σ, hσ, rfl⟩))⟩
  · rintro ⟨hx, hfix⟩
    refine (IntermediateField.mem_map _).2 ⟨⟨x, hx⟩, ?_, rfl⟩
    rw [IntermediateField.mem_fixedField_iff]
    rintro f ⟨σ, hσ, rfl⟩
    exact Subtype.ext ((w896295 k σ _).trans (hfix σ hσ))

theorem w408332 (k : w870640) [FiniteDimensional ℚ k] (N : Subgroup w509195) (w844260 : w239167 k ≤ N) (ρ : w509195)
    (hρ : ∀ x ∈ w149981 k, (∀ σ ∈ N, σ x = x) → ρ x = x) : ρ ∈ N := by
  have h1 : w828394 k ρ ∈ IntermediateField.fixingSubgroup
      (IntermediateField.fixedField (N.map (w828394 k))) := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    apply Subtype.ext
    rw [w896295]
    exact hρ x x.2 fun σ hσ => (w896295 k σ x).symm.trans (congrArg Subtype.val (hx _ ⟨σ, hσ, rfl⟩))
  rw [IntermediateField.fixingSubgroup_fixedField] at h1
  obtain ⟨n, hn, w373120⟩ := Subgroup.mem_map.1 h1
  have h2 : n⁻¹ * ρ ∈ N := w844260 ((mem_fixingSubgroup_iff w509195).2 fun y hy => by
    have w167360 : y ∈ w149981 k := IntermediateField.le_normalClosure k hy
    have e1 := w896295 k n ⟨y, w167360⟩
    have e2 := w896295 k ρ ⟨y, w167360⟩
    rw [w373120] at e1
    show n.symm (ρ y) = y
    rw [← e2, e1, n.symm_apply_apply])
  simpa using N.mul_mem hn h2

theorem w683224 {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (H : Subgroup (E ≃ₐ[F] E)) : IsGalois (IntermediateField.fixedField H) E := by
  apply IsGalois.of_card_aut_eq_finrank
  rw [← Nat.card_congr (IntermediateField.fixingSubgroupEquiv (IntermediateField.fixedField H)).toEquiv,
    IntermediateField.fixingSubgroup_fixedField, IntermediateField.finrank_fixedField_eq_card]

def w279406 {F E : Type} [Field F] [Field E] [Algebra F E] (g : E ≃ₐ[F] E) :
    E ≃ₐ[IntermediateField.fixedField (Subgroup.zpowers g)] E :=
  AlgEquiv.ofRingEquiv (f := g.toRingEquiv) fun x => by
    have := x.2
    rw [IntermediateField.mem_fixedField_iff] at this
    exact this g (Subgroup.mem_zpowers g)

theorem w687448 {F E : Type} [Field F] [Field E] [Algebra F E] (g : E ≃ₐ[F] E) (x : E) :
    w279406 g x = g x := rfl

theorem w877674 (w618489 : w722121) (w662960 : w293723.w435401) (hD : _root_.w810138.w527224.w164138) (hR : _root_.w810138.w527224.w248785) : w108477 := by
  classical
  obtain ⟨c₁, hc₁⟩ := w618489
  obtain ⟨c₂, hc₂⟩ := hD
  obtain ⟨C, w522864, hCA⟩ := w946206 c₁ ((c₂ + 2) * c₁)
  refine ⟨C, fun N τ r 𝓑 hO hτ hr hU => ?_⟩
  obtain ⟨k, hkf, w844260⟩ := hO
  have w999132 : NumberField k := ⟨⟩
  obtain ⟨L, w544183⟩ := w744644 k N
  have w854536 : ∀ σ ∈ N, ∀ y ∈ L, σ y = y := fun σ hσ y hy => ((w544183 y).1 hy).2 σ hσ
  have w944725 : L ≤ w149981 k := fun y hy => ((w544183 y).1 hy).1
  have w620509 : FiniteDimensional ℚ L :=
    Module.Finite.of_injective (IntermediateField.inclusion w944725).toLinearMap
      fun a b h => (IntermediateField.inclusion w944725).toRingHom.injective h
  have w452441 : NumberField L := ⟨⟩
  have w188591 : N ≤ w239167 L := fun σ hσ => (mem_fixingSubgroup_iff w509195).2 fun y hy => w854536 σ hσ y hy
  have w595136 : N.index ≠ 0 := by
    intro h
    have := Subgroup.index_dvd_of_le w844260
    rw [w173847 k, h] at this
    exact (Module.finrank_pos (R := ℚ) (M := k)).ne' (Nat.eq_zero_of_zero_dvd this)
  have hidx : finrank ℚ L ≤ N.index := by
    have := Subgroup.index_dvd_of_le w188591
    rw [w173847 L] at this
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero w595136) this
  have w860516 : ∀ (σ : w509195) (x : ℂ), x ∈ w149981 k → σ x ∈ w149981 k := fun σ x hx =>
    (w896295 k σ ⟨x, hx⟩) ▸ (w828394 k σ ⟨x, hx⟩).2
  have w781119 : ∀ x ∈ L, τ⁻¹ x ∈ L := by
    intro x hx
    obtain ⟨w755455, hfix⟩ := (w544183 x).1 hx
    refine (w544183 _).2 ⟨w860516 _ _ w755455, fun σ hσ => ?_⟩
    have h1 : τ (σ (τ⁻¹ x)) = x := hfix _ (hτ σ hσ)
    calc σ (τ⁻¹ x) = τ⁻¹ (τ (σ (τ⁻¹ x))) := (τ.symm_apply_apply _).symm
      _ = τ⁻¹ x := by rw [h1]
  let w101846 : L →+* L :=
    { toFun := fun x => ⟨τ⁻¹ x, w781119 x x.2⟩
      map_one' := Subtype.ext (map_one (τ⁻¹ : w509195))
      map_mul' := fun x y => Subtype.ext (map_mul (τ⁻¹ : w509195) (x : ℂ) (y : ℂ))
      map_zero' := Subtype.ext (map_zero (τ⁻¹ : w509195))
      map_add' := fun x y => Subtype.ext (map_add (τ⁻¹ : w509195) (x : ℂ) (y : ℂ)) }
  let φ : L →ₐ[ℚ] L := w101846.toRatAlgHom
  let u : L ≃ₐ[ℚ] L := AlgEquiv.ofBijective φ (AlgHom.bijective φ)
  let σ₀ : L ≃ₐ[ℚ] L := u.symm
  have w645331 : ∀ y : L, ((σ₀ y : L) : ℂ) = τ y := by
    intro y
    have e1 : τ⁻¹ ((σ₀ y : L) : ℂ) = y := congrArg Subtype.val (u.apply_symm_apply y)
    calc ((σ₀ y : L) : ℂ) = τ (τ⁻¹ ((σ₀ y : L) : ℂ)) := (τ.apply_symm_apply _).symm
      _ = τ y := by rw [e1]
  let w871030 := IntermediateField.fixedField (Subgroup.zpowers σ₀)
  have w576402 : NumberField w871030 := ⟨⟩
  have w900837 : IsGalois w871030 L := w683224 _
  let σ : L ≃ₐ[w871030] L := w279406 σ₀
  set A : ℝ := (N.index : ℝ) + Real.log r + 𝓑.card + 2 with hA
  set X : ℝ := A ^ C with hX
  obtain ⟨w457693, w108668⟩ : ∃ s : Finset ℕ, s = 𝓑.filter (fun b : ℕ => 0 < b ∧ (b : ℝ) ≤ X) := ⟨_, rfl⟩
  have w037368 : ∀ b, b ∈ w457693 ↔ b ∈ 𝓑 ∧ 0 < b ∧ (b : ℝ) ≤ X := fun b => by rw [w108668, Finset.mem_filter]
  obtain ⟨r', hr'⟩ : ∃ m : ℕ, m = r * (discr L).natAbs * ∏ b ∈ w457693, b := ⟨_, rfl⟩
  have w579870 : 0 < (discr L).natAbs := Int.natAbs_pos.2 (discr_ne_zero L)
  have hP : 0 < ∏ b ∈ w457693, b := Finset.prod_pos fun b hb => ((w037368 b).1 hb).2.1
  have w424520 : (0 : ℕ) < r' := hr' ▸ Nat.mul_pos (Nat.mul_pos hr w579870) hP
  obtain ⟨p, Q, hp, hpr, hQ, hnorm, w613992, w700477⟩ := hc₁ w871030 L σ r' w424520
  have w792007 : (discr L).natAbs ∣ r' := ⟨r * ∏ b ∈ w457693, b, by rw [hr']; ring⟩
  have hpd : ¬ (p : ℤ) ∣ discr L := fun h => hpr ((Int.natCast_dvd.1 h).trans w792007)
  obtain ⟨v, w222260, w573381, -, -⟩ := w662960 w871030 L (algebraMap L ℂ) σ p Q hp hpd hQ hnorm w613992
  have hρ : τ⁻¹ * v.σ ∈ N := w408332 k N w844260 _ fun x w755455 hfix => by
    have hxL : x ∈ L := (w544183 x).2 ⟨w755455, hfix⟩
    have e' : v.σ x = τ x := (w573381 ⟨x, hxL⟩).trans (w645331 ⟨x, hxL⟩)
    change τ.symm (v.σ x) = x
    rw [e', τ.symm_apply_apply]
  have w092302 : ∀ ℓ ∈ (discr L).natAbs.primeFactors, ℓ ∈ r.primeFactors := by
    intro ℓ hℓ
    rw [Nat.mem_primeFactors] at hℓ ⊢
    obtain ⟨w363775, w798715, -⟩ := hℓ
    refine ⟨w363775, ?_, hr.ne'⟩
    by_contra hnd
    obtain ⟨O, σ', h0, hI, a, ha, w713276⟩ := hR L ℓ w363775 (Int.natCast_dvd.2 w798715)
    exact w713276 (w854536 σ' (hU ℓ O σ' w363775 hnd h0 hI) a ha)
  have hS : ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ ≤ Real.log r := by
    have w211003 : ∀ ℓ ∈ r.primeFactors, ℓ ≠ 0 := fun ℓ hℓ => (Nat.prime_of_mem_primeFactors hℓ).ne_zero
    calc _ ≤ ∑ ℓ ∈ r.primeFactors, Real.log ℓ :=
          Finset.sum_le_sum_of_subset_of_nonneg w092302 fun ℓ _ _ => Real.log_natCast_nonneg ℓ
      _ = Real.log ((∏ ℓ ∈ r.primeFactors, ℓ : ℕ) : ℝ) := by
          rw [Nat.cast_prod, Real.log_prod]
          intro ℓ hℓ
          exact Nat.cast_ne_zero.2 (w211003 ℓ hℓ)
      _ ≤ Real.log r := Real.log_le_log
          (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 w211003)))
          (Nat.cast_le.2 (Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r)))
  have hS0 : 0 ≤ ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ :=
    Finset.sum_nonneg fun ℓ _ => Real.log_natCast_nonneg ℓ
  have w661078 : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have w556428 : (0 : ℝ) ≤ N.index := Nat.cast_nonneg _
  have hcard0 : (0 : ℝ) ≤ 𝓑.card := Nat.cast_nonneg _
  have hA2 : 2 ≤ A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have w770371 : Real.log r ≤ A := by linarith
  have hcard : (𝓑.card : ℝ) ≤ A := by linarith
  have hnA : (finrank ℚ L : ℝ) ≤ A := by
    have : (finrank ℚ L : ℝ) ≤ N.index := by exact_mod_cast hidx
    linarith
  have w630611 : 0 ≤ Real.log A := Real.log_nonneg hA1
  have w826553 : Real.log A ≤ A := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have w760782 : Real.log |(discr L : ℝ)| ≤ A ^ (c₂ + 1) := by
    refine (hc₂ L).trans ?_
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hnA _) (hS.trans w770371) hS0 (by positivity)
  have w690953 : 0 ≤ Real.log |(discr L : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    exact_mod_cast this
  have w549531 : Real.log r' = Real.log r + Real.log |(discr L : ℝ)| + ∑ b ∈ w457693, Real.log b := by
    have e1 : ((r' : ℕ) : ℝ) = (r : ℝ) * |(discr L : ℝ)| * ∏ b ∈ w457693, (b : ℝ) := by
      rw [hr']; push_cast [Nat.cast_natAbs, Int.cast_abs]; ring
    have n1 : (r : ℝ) ≠ 0 := (Nat.cast_pos.2 hr).ne'
    have w570428 : |(discr L : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 (discr_ne_zero L))
    have w074350 : ∀ b ∈ w457693, (b : ℝ) ≠ 0 := fun b hb => Nat.cast_ne_zero.2 ((w037368 b).1 hb).2.1.ne'
    rw [e1, Real.log_mul (mul_ne_zero n1 w570428) (Finset.prod_ne_zero_iff.2 w074350), Real.log_mul n1 w570428,
      Real.log_prod w074350]
  have w662413 : ∑ b ∈ w457693, Real.log b ≤ 𝓑.card * (C * Real.log A) := by
    calc ∑ b ∈ w457693, Real.log b ≤ ∑ b ∈ w457693, Real.log X := Finset.sum_le_sum fun b hb =>
          Real.log_le_log (Nat.cast_pos.2 ((w037368 b).1 hb).2.1) ((w037368 b).1 hb).2.2
      _ = w457693.card * Real.log X := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 𝓑.card * (C * Real.log A) := by
          rw [hX, Real.log_pow]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast w108668 ▸ Finset.card_filter_le _ _)
            (mul_nonneg (Nat.cast_nonneg _) w630611)
  have w261986 : A ≤ A ^ (c₂ + 2) := by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have w320355 : A ^ (c₂ + 1) ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have w895885 : A ^ 2 ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have hSig : (𝓑.card : ℝ) * (C * Real.log A) ≤ C * A ^ (c₂ + 2) := by
    calc (𝓑.card : ℝ) * (C * Real.log A) ≤ A * (C * A) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left w826553 (Nat.cast_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) w630611) (by linarith)
      _ = C * A ^ 2 := by ring
      _ ≤ C * A ^ (c₂ + 2) := mul_le_mul_of_nonneg_left w895885 (Nat.cast_nonneg _)
  have w751357 : (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 ≤
      ((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2) := by
    rw [w549531]
    push_cast
    nlinarith
  have w664804 : 0 ≤ (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 := by
    have := Real.log_natCast_nonneg r'
    positivity
  have hpX : (p : ℝ) ≤ X := by
    calc (p : ℝ) ≤ ((finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2) ^ c₁ := w700477
      _ ≤ (((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2)) ^ c₁ := pow_le_pow_left₀ w664804 w751357 _
      _ = ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ ((c₂ + 2) * c₁) := by rw [mul_pow, ← pow_mul]
      _ ≤ A ^ C := hCA A hA2
  refine ⟨p, v, w222260, fun h => hpr (h.trans ⟨(discr L).natAbs * ∏ b ∈ w457693, b, by rw [hr']; ring⟩),
    fun hb => hpr ((Finset.dvd_prod_of_mem (fun b : ℕ => b) ((w037368 p).2 ⟨hb, hp.pos, hpX⟩)).trans
      ⟨r * (discr L).natAbs, by rw [hr']; ring⟩), hρ, hpX⟩

end w581521.w248003
