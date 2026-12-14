import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

namespace w794741

open MvPolynomial

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem v563462 {N : ℕ} {S : Type} [CommRing S] [Algebra L S] {G : MvPolynomial (Fin N) L} {e : ℕ}
    (hG : G.IsHomogeneous e) (c : S) (v : Fin N → S) :
    aeval (fun i => c * v i) G = c ^ e * aeval v G := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i, d i = e := by
    have := hG (mem_support_iff.mp hd)
    rw [← this]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
  ring

theorem w285407 {N : ℕ} (g : Fin N → L) (P : MvPolynomial (Fin N) L) :
    P - C (aeval g P) ∈
      Ideal.span (Set.range fun i => (X i - C (g i) : MvPolynomial (Fin N) L)) := by
  set I := Ideal.span (Set.range fun i => (X i - C (g i) : MvPolynomial (Fin N) L))
  rw [← Ideal.Quotient.eq]
  have h : Ideal.Quotient.mkₐ L I =
      (Ideal.Quotient.mkₐ L I).comp ((Algebra.ofId L _).comp (aeval g)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, aeval_X, Algebra.ofId_apply, Ideal.Quotient.mkₐ_eq_mk,
      MvPolynomial.algebraMap_eq]
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span ⟨i, rfl⟩
  have := DFunLike.congr_fun h P
  simpa [MvPolynomial.algebraMap_eq] using this

def w249760 (V : v827334 L K) (b : Fin (V.M + 1)) : MvPolynomial (Fin (V.M + 1)) L →ₐ[L] V.w667821 b :=
  aeval fun a => ⟨V.x a / V.x b, w752264 V b a⟩

theorem w825958 (V : v827334 L K) (b : Fin (V.M + 1)) (P : MvPolynomial (Fin (V.M + 1)) L) :
    (w249760 V b P : K) = aeval (fun a => V.x a / V.x b) P := by
  rw [← Subalgebra.val_apply, ← AlgHom.comp_apply, w249760, comp_aeval]
  rfl

theorem w934007 (V : v827334 L K) (b : Fin (V.M + 1)) (c : V.w667821 b) : ∃ P, w249760 V b P = c := by
  have h := c.2
  change (c : K) ∈ Algebra.adjoin L (Set.range fun i => V.x i / V.x b) at h
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨P, hP⟩ := h
  exact ⟨P, Subtype.ext (by rw [w825958]; exact hP)⟩

section ev

variable {V : v827334 L K} {b : Fin (V.M + 1)} {y : Fin (V.M + 1) → L}
  (hcp : ∀ P : MvPolynomial (Fin (V.M + 1)) L,
    aeval (fun a => V.x a / V.x b) P = 0 → aeval (fun a => y a / y b) P = 0)

variable (y) in
def w880267 (c : V.w667821 b) : L := aeval (fun a => y a / y b) (w934007 V b c).choose

include hcp in
theorem w417958 (P : MvPolynomial (Fin (V.M + 1)) L) :
    w880267 y (w249760 V b P) = aeval (fun a => y a / y b) P := by
  have hQ := (w934007 V b (w249760 V b P)).choose_spec
  have h := hcp ((w934007 V b (w249760 V b P)).choose - P) (by
    rw [map_sub, ← w825958, ← w825958, hQ, sub_self])
  rw [map_sub, sub_eq_zero] at h
  exact h

def w934739 : V.w667821 b →ₐ[L] L where
  toFun := w880267 y
  map_one' := by rw [← map_one (w249760 V b), w417958 hcp, map_one]
  map_mul' c d := by
    obtain ⟨P, rfl⟩ := w934007 V b c
    obtain ⟨Q, rfl⟩ := w934007 V b d
    rw [← map_mul, w417958 hcp, w417958 hcp, w417958 hcp, map_mul]
  map_zero' := by rw [← map_zero (w249760 V b), w417958 hcp, map_zero]
  map_add' c d := by
    obtain ⟨P, rfl⟩ := w934007 V b c
    obtain ⟨Q, rfl⟩ := w934007 V b d
    rw [← map_add, w417958 hcp, w417958 hcp, w417958 hcp, map_add]
  commutes' r := by
    rw [← AlgHom.commutes (w249760 V b) r, w417958 hcp, AlgHom.commutes]

theorem w378195 (P : MvPolynomial (Fin (V.M + 1)) L) :
    w934739 hcp (w249760 V b P) = aeval (fun a => y a / y b) P :=
  w417958 hcp P

def v385319 : PrimeSpectrum (V.w667821 b) := ⟨RingHom.ker (w934739 hcp), RingHom.ker_isPrime _⟩

theorem w202259 (c : V.w667821 b) : c ∈ (v385319 hcp).asIdeal ↔ w934739 hcp c = 0 := RingHom.mem_ker

end ev

section loc

variable {V : v827334 L K} {b : Fin (V.M + 1)} (q : PrimeSpectrum (V.w667821 b))

theorem w188066 : V.w667821 b ≤ v807956 q := fun _ h => w784135 q h

def w205371 : Algebra (V.w667821 b) (v807956 q) := (Subalgebra.inclusion (w188066 q)).toRingHom.toAlgebra

attribute [local instance] w205371

theorem w719260 : IsScalarTower L (V.w667821 b) (v807956 q) := IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem w438340 : IsLocalization q.asIdeal.primeCompl (v807956 q) := by
  refine (isLocalization_iff _ _).2 ⟨fun s => ?_, fun r => ?_, fun {a c} h => ?_⟩
  · exact isUnit_iff_exists_inv.2 ⟨⟨((s : V.w667821 b) : K)⁻¹, w085385 s.2⟩,
      Subtype.ext (mul_inv_cancel₀ (w475423 s.2))⟩
  · obtain ⟨s, hs, h⟩ := w918562.1 r.2
    exact ⟨(⟨_, h⟩, ⟨s, hs⟩), Subtype.ext (by
      change (r : K) * (s : K) = (s : K) * r
      ring)⟩
  · have h0 := congrArg (fun r : v807956 q => (r : K)) h
    have h' : a = c := Subtype.ext h0
    exact ⟨1, by rw [h']⟩

end loc

attribute [local instance] w205371

theorem v044035 (w833363 : w806029) (w190408 : w103460) (w095606 : w146929) : w554016 := by
  intro L K _ _ _ _ V n y hn hy hs
  obtain ⟨b, σ, hyb, hrel⟩ := hs
  have hcp : ∀ P : MvPolynomial (Fin (V.M + 1)) L,
      aeval (fun a => V.x a / V.x b) P = 0 → aeval (fun a => y a / y b) P = 0 :=
    fun P => w095606 L K V y b P hy hyb
  set f : Fin (V.M + 1) → K := fun a => V.x a / V.x b with hf
  set g : Fin (V.M + 1) → L := fun a => y a / y b with hg
  set q := v385319 hcp with hq
  have := w438340 q
  have := w719260 q
  have hU : ∀ s : q.asIdeal.primeCompl, IsUnit (w934739 hcp (s : V.w667821 b)) := fun s =>
    isUnit_iff_ne_zero.2 fun h => s.2 ((w202259 hcp _).2 h)
  let w969425 : v807956 q →ₐ[L] L := IsLocalization.liftAlgHom (M := q.asIdeal.primeCompl) hU
  have w642067 : ∀ c, w969425 (algebraMap (V.w667821 b) (v807956 q) c) = w934739 hcp c := fun c =>
    IsLocalization.lift_eq hU c
  have hmul : ∀ (r : v807956 q) (s c : V.w667821 b), (s : K) * r = c → w969425 r * w934739 hcp s = w934739 hcp c := by
    intro r s c h
    have h' : r * algebraMap _ (v807956 q) s = algebraMap _ _ c :=
      Subtype.ext (by change (r : K) * s = c; rw [mul_comm, h])
    rw [← w642067, ← w642067, ← map_mul, h']
  let w954466 : MvPolynomial (Fin (V.M + 1)) L →ₐ[L] v807956 q :=
    (IsScalarTower.toAlgHom L (V.w667821 b) (v807956 q)).comp (w249760 V b)
  have w040922 : ∀ P, (w954466 P : K) = aeval f P := fun P => w825958 V b P
  have w937839 : ∀ P, w969425 (w954466 P) = aeval g P := fun P => (w642067 _).trans (w378195 hcp P)
  have hunit : ∀ r : v807956 q, w969425 r ≠ 0 → IsUnit r := by
    intro r h
    obtain ⟨s, hs, hsr⟩ := w918562.1 r.2
    have hs' : w934739 hcp s ≠ 0 := fun h' => hs ((w202259 hcp _).2 h')
    have hc : w934739 hcp ⟨_, hsr⟩ ≠ 0 := by rw [← hmul r s ⟨_, hsr⟩ rfl]; exact mul_ne_zero h hs'
    have w173639 : (⟨_, hsr⟩ : V.w667821 b) ∉ q.asIdeal := fun h' => hc ((w202259 hcp _).1 h')
    have hr0 : (r : K) ≠ 0 := fun h' => w475423 w173639 (by simp [h'])
    refine isUnit_iff_exists_inv.2 ⟨⟨(r : K)⁻¹, w918562.2 ⟨⟨_, hsr⟩, w173639, ?_⟩⟩,
      Subtype.ext (mul_inv_cancel₀ hr0)⟩
    change (s : K) * r * (r : K)⁻¹ ∈ V.w667821 b
    rw [mul_inv_cancel_right₀ hr0]
    exact s.2
  let t : Fin n → v807956 q := fun j => w954466 (X (σ j) - C (g (σ j)))
  let z : Fin n → K := fun j => (t j : K)
  have w298841 : ∀ r : v807956 q, w969425 r = 0 ↔ r ∈ Ideal.span (Set.range t) := by
    intro r
    constructor
    · intro h0
      obtain ⟨s, hs, hsr⟩ := w918562.1 r.2
      obtain ⟨P, hP⟩ := w934007 V b ⟨_, hsr⟩
      have hPz : aeval g P = 0 := by
        have h1 := hmul r s ⟨_, hsr⟩ rfl
        rw [h0, zero_mul, ← hP, w378195] at h1
        exact h1.symm
      have w141082 := w285407 g P
      rw [hPz, map_zero, sub_zero] at w141082
      have h1 : w954466 P ∈ Ideal.span (Set.range t) := by
        have h2 := Ideal.mem_map_of_mem w954466 w141082
        rw [Ideal.map_span] at h2
        refine (Ideal.span_le.2 ?_) h2
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        obtain ⟨w785456, w190416, hsP, w881007⟩ := hrel i
        have hQ : w954466 (w785456 * (X i - C (y i / y b)) - ∑ j, w190416 j * (X (σ j) - C (y (σ j) / y b)))
            = 0 := Subtype.ext (by rw [w040922]; exact w881007)
        rw [map_sub, map_mul, map_sum, sub_eq_zero] at hQ
        simp only [map_mul] at hQ
        obtain ⟨w, hw⟩ := (hunit (w954466 w785456) (by rw [w937839]; exact hsP)).exists_left_inv
        have h3 : w954466 (X i - C (g i)) = w * ∑ j, w954466 (w190416 j) * t j := by
          rw [← hQ, ← mul_assoc, hw, one_mul]
        rw [SetLike.mem_coe, h3]
        exact Ideal.mul_mem_left _ _
          (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))
      have h2 : r * algebraMap _ (v807956 q) s = w954466 P := Subtype.ext (by
        rw [w040922, ← w825958, hP]
        change (r : K) * s = s * r
        ring)
      obtain ⟨w, hw⟩ := (IsLocalization.map_units (v807956 q)
        (⟨s, hs⟩ : q.asIdeal.primeCompl)).exists_right_inv
      have h3 : r = w954466 P * w := by rw [← h2, mul_assoc, hw, mul_one]
      rw [h3]
      exact Ideal.mul_mem_right _ _ h1
    · intro h
      have hle : Ideal.span (Set.range t) ≤ RingHom.ker w969425 := by
        refine Ideal.span_le.2 ?_
        rintro _ ⟨j, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        simp [t, w937839]
      exact hle h
  have w579418 : ∀ r : v807956 q, (r : K) ∈ v692533 V b q ↔ w969425 r = 0 := by
    intro r
    constructor
    · rintro ⟨s, a, hs, ha, h⟩
      have h1 := hmul r s a h
      rw [(w202259 hcp a).1 ha] at h1
      exact (mul_eq_zero.1 h1).resolve_right fun h' => hs ((w202259 hcp _).2 h')
    · intro h0
      obtain ⟨s, hs, hsr⟩ := w918562.1 r.2
      refine ⟨s, ⟨_, hsr⟩, hs, (w202259 hcp _).2 ?_, rfl⟩
      rw [← hmul r s ⟨_, hsr⟩ rfl, h0, zero_mul]
  have w477261 : v814383 (V.w461946 b q) z = v692533 V b q := by
    ext w
    constructor
    · rintro ⟨c, hc, rfl⟩
      let cr : Fin n → v807956 q := fun i => ⟨c i, w918562.2 (hc i)⟩
      have h1 : (∑ i, c i * z i) = ((∑ i, cr i * t i : v807956 q) : K) := by
        simp [cr, z]
      rw [h1, w579418]
      exact (w298841 _).2 (Ideal.mem_span_range_iff_exists_fun.2 ⟨cr, rfl⟩)
    · intro hw
      have w447218 : w ∈ v807956 q := w330633 q hw
      obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1
        ((w298841 ⟨w, w447218⟩).1 ((w579418 ⟨w, w447218⟩).1 hw))
      refine ⟨fun i => c i, fun i => (c i).2, ?_⟩
      have h1 := congrArg Subtype.val hc
      simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul] at h1
      exact h1.symm
  have hmax : q.asIdeal.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (w934739 hcp) fun a => ⟨algebraMap L _ a, by simp⟩
  obtain ⟨D, w637352, hpres⟩ := w833363 L K V n b q z hn hmax w477261
  let w927134 : Fin n → Derivation L (v807956 q) (v807956 q) := fun i => Derivation.mk'
    { toFun := fun r => ⟨D i r, w918562.2 (hpres q le_rfl i r (w918562.1 r.2))⟩
      map_add' := fun r s => Subtype.ext (by simp)
      map_smul' := fun c r => Subtype.ext (by simp) }
    (fun r s => Subtype.ext (by simp [Derivation.leibniz, smul_eq_mul]))
  have w378662 : ∀ a i, w927134 a (t i) = if a = i then 1 else 0 := by
    intro a i
    apply Subtype.ext
    change D a (z i) = ((if a = i then (1 : v807956 q) else 0 : v807956 q) : K)
    rw [w637352.1 a i]
    split_ifs <;> rfl
  have w298583 : IsNoetherianRing (V.w667821 b) := by
    classical
    exact isNoetherianRing_of_fg (R := L) ⟨Finset.univ.image f, by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; rfl⟩
  have : IsNoetherianRing (v807956 q) :=
    IsLocalization.isNoetherianRing q.asIdeal.primeCompl (v807956 q) w298583
  obtain ⟨-, hK⟩ := w190408 n L (v807956 q) w969425 t w927134 hunit w298841 w378662
  have : IsFractionRing (v807956 q) K := IsFractionRing.of_field (R := v807956 q) (K := K) fun w => by
    obtain ⟨a, s, ha, hs, -, rfl⟩ := w997823 V b w
    exact ⟨⟨a, w188066 q ha⟩, ⟨s, w188066 q hs⟩, rfl⟩
  obtain ⟨A, φ, w107972, w000881⟩ := hK K
  refine ⟨A, φ, w107972, fun G H e hG hH w471291 => ?_⟩
  have hxb : V.x b ≠ 0 := V.x_ne b
  have hX : V.x = fun a => V.x b * f a := funext fun a => (mul_div_cancel₀ _ hxb).symm
  have hY : y = fun a => y b * g a := funext fun a => (mul_div_cancel₀ _ hyb).symm
  have w860779 : aeval V.x G = V.x b ^ e * aeval f G := by
    conv_lhs => rw [hX]
    exact v563462 hG _ _
  have w708344 : aeval V.x H = V.x b ^ e * aeval f H := by
    conv_lhs => rw [hX]
    exact v563462 hH _ _
  have w312585 : aeval y G = y b ^ e * aeval g G := by
    conv_lhs => rw [hY]
    exact v563462 hG _ _
  have w471310 : aeval y H = y b ^ e * aeval g H := by
    conv_lhs => rw [hY]
    exact v563462 hH _ _
  have w783283 : aeval g H ≠ 0 := by
    rw [w471310] at w471291
    exact right_ne_zero_of_mul w471291
  obtain ⟨v, w573381⟩ := (hunit (w954466 H) (by rw [w937839]; exact w783283)).exists_right_inv
  have hv' : aeval f H * (v : K) = 1 := by
    rw [← w040922]
    exact congrArg Subtype.val w573381
  have hfH : aeval f H ≠ 0 := left_ne_zero_of_mul_eq_one hv'
  have w118537 : (v : K) = (aeval f H)⁻¹ := eq_inv_of_mul_eq_one_right hv'
  have hr : ((w954466 G * v : v807956 q) : K) = aeval V.x G / aeval V.x H := by
    rw [Subalgebra.coe_mul, w040922, w118537, w860779, w708344]
    field_simp [pow_ne_zero e hxb]
  have w765588 : w969425 (w954466 H) * w969425 v = 1 := by rw [← map_mul, w573381, map_one]
  rw [w937839] at w765588
  have w734985 : w969425 (w954466 G * v) = aeval y G / aeval y H := by
    rw [map_mul, w937839, eq_inv_of_mul_eq_one_right w765588, w312585, w471310]
    field_simp [pow_ne_zero e hyb]
  obtain ⟨h, hφ⟩ := w000881 (w954466 G * v)
  rw [← hr]
  exact ⟨h, hφ.trans w734985⟩

end w794741

theorem w794741 : w199860 := fun w833363 w190408 w095606 =>
  w794741.v044035 w833363 w190408 w095606

end w439130.w633140
