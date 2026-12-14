module
public import P.M89084

@[expose] public section

noncomputable section
namespace w439130.v648205.w308999
open Polynomial IntermediateField

namespace w535222

def w201111 {B : Type} [CommRing B] [Algebra ℚ B] (t u w : B) (s : w260135[X]) : B :=
  s.eval₂ (aevalAeval t u).toRingHom w

lemma w792326 {B C : Type} [CommRing B] [CommRing C] [Algebra ℚ B] [Algebra ℚ C]
    (φ : B →ₐ[ℚ] C) (x y : B) (p : w260135) : φ (aevalAeval x y p) = aevalAeval (φ x) (φ y) p := by
  have : φ.comp (aevalAeval x y) = aevalAeval (φ x) (φ y) :=
    (aevalAevalEquiv ℚ C).symm.injective (by simp)
  exact congr($this p)

lemma w906233 {B : Type} [CommRing B] [Algebra ℚ B] (x y : B) (p : w260135) :
    aevalAeval x y p = p.eval₂ (aeval x).toRingHom y := by
  have : aevalAeval x y = (eval₂RingHom (aeval x).toRingHom y).toRatAlgHom :=
    (aevalAevalEquiv ℚ B).symm.injective (by simp)
  exact congr($this p)

lemma w835703 (p : w260135) : aevalAeval (R := ℚ) (C X : w260135) X p = p := by
  have : aevalAeval (R := ℚ) (C X : w260135) X = AlgHom.id ℚ w260135 :=
    (aevalAevalEquiv ℚ w260135).symm.injective (by simp)
  exact congr($this p)

lemma w412058 {B C : Type} [CommRing B] [CommRing C] [Algebra ℚ B] [Algebra ℚ C]
    (φ : B →+* C) (t u w : B) (s : w260135[X]) : φ (w201111 t u w s) = w201111 (φ t) (φ u) (φ w) s := by
  unfold w201111
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext fun p => w792326 φ.toRatAlgHom t u p

lemma w729564 {B : Type} [CommRing B] [Algebra ℚ B] (S : Subalgebra ℚ B) {x y : B}
    (hx : x ∈ S) (hy : y ∈ S) (p : w260135) : aevalAeval x y p ∈ S := by
  have := w792326 S.val ⟨x, hx⟩ ⟨y, hy⟩ p
  simp only [Subalgebra.coe_val] at this
  exact this ▸ (aevalAeval (⟨x, hx⟩ : S) ⟨y, hy⟩ p).2

lemma w397496 {B : Type} [CommRing B] [Algebra ℚ B] (S : Subalgebra ℚ B) {t u w : B}
    (ht : t ∈ S) (hu : u ∈ S) (hw : w ∈ S) (s : w260135[X]) : w201111 t u w s ∈ S := by
  have := w412058 S.val.toRingHom ⟨t, ht⟩ ⟨u, hu⟩ ⟨w, hw⟩ s
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val] at this
  exact this ▸ (w201111 (⟨t, ht⟩ : S) ⟨u, hu⟩ ⟨w, hw⟩ s).2

def w252928 (c : w260135) (s : w260135[X]) : w260135[X] := C c - C X * X * s

lemma w815341 {B : Type} [CommRing B] [Algebra ℚ B] (t u w : B) (c : w260135) (s : w260135[X]) :
    w201111 t u w (w252928 c s) = aevalAeval t u c - u * w * w201111 t u w s := by
  simp [w201111, w252928]

lemma w220577 (f A : w260135) (δ : w260135[X]) (hA : A ≠ 0)
    (hrel : w201111 (ι f) (ι A * (ι (C X * A))⁻¹) (ι (derivative f) * (ι (C X * A))⁻¹) δ = 0)
    {Ω : Type} [Field Ω] [CharZero Ω] (x ρ : Ω) (hx : x ≠ 0) (hα : aevalAeval x ρ A ≠ 0) :
    w201111 (aevalAeval x ρ f) (aevalAeval x ρ A * (x * aevalAeval x ρ A)⁻¹)
      (aevalAeval x ρ (derivative f) * (x * aevalAeval x ρ A)⁻¹) δ = 0 := by
  set m : w260135 := C X * A
  have hm0 : m ≠ 0 := mul_ne_zero (by simp) hA
  have w681542 : IsUnit (algebraMap w260135 E m) :=
    (map_ne_zero_iff _ (IsFractionRing.injective w260135 E)).mpr hm0 |>.isUnit
  have w460360 : IsUnit ((aevalAeval x ρ).toRingHom m) := by
    refine Ne.isUnit ?_
    change aevalAeval x ρ (C X * A) ≠ 0
    rw [map_mul, aevalAeval_X]
    exact mul_ne_zero hx hα
  let R := Localization.Away m
  let w508956 : R →+* E := IsLocalization.Away.lift m w681542
  let w506666 : R →+* Ω := IsLocalization.Away.lift m w460360
  let κ : R := IsLocalization.Away.invSelf m
  have hκ : κ * algebraMap w260135 R m = 1 := by
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf (S := R) m
  have hE : ∀ p, w508956 (algebraMap w260135 R p) = ι p := fun p => IsLocalization.lift_eq _ p
  have w976298 : ∀ p, w506666 (algebraMap w260135 R p) = aevalAeval x ρ p := fun p => IsLocalization.lift_eq _ p
  have w529410 : w508956 κ = (ι m)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hE, ← map_mul, hκ, map_one]
  have w400095 : w506666 κ = (aevalAeval x ρ m)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← w976298, ← map_mul, hκ, map_one]
  set r := w201111 (algebraMap w260135 R f) (algebraMap w260135 R A * κ)
    (algebraMap w260135 R (derivative f) * κ) δ
  have w139988 : w508956 r = 0 := by
    rw [w412058]
    simpa only [map_mul, hE, w529410] using hrel
  have w364325 : w506666 r = 0 := by
    obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (S := R) m r
    have h1 := congr(w508956 $hp)
    rw [map_mul, w139988, zero_mul, hE] at h1
    have hp0 : p = 0 := (map_eq_zero_iff _ (IsFractionRing.injective w260135 E)).mp h1.symm
    have h2 := congr(w506666 $hp)
    rw [map_mul, hp0, map_zero, map_zero, map_pow, w976298] at h2
    exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ w460360.ne_zero)
  rw [w412058] at w364325
  simpa only [map_mul, w976298, w400095, m, aevalAeval_X] using w364325

lemma w071884 {Ω : Type} [Field Ω] [CharZero Ω] (O : ValuationSubring Ω)
    (hQ : ∀ q : ℚ, (q : Ω) ∈ O) {q : ℚ} (hq : q ≠ 0) : O.valuation (q : Ω) = 1 := by
  have h1 := (O.valuation_le_one_iff _).mpr (hQ q)
  have h2 := (O.valuation_le_one_iff _).mpr (hQ q⁻¹)
  have w713276 : O.valuation (q : Ω) ≠ 0 := by simpa using hq
  rw [Rat.cast_inv, map_inv₀] at h2
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr w713276)).mp h2)

lemma w017503 {f : w260135} (hf : f.Monic) (hd : 1 ≤ f.natDegree) (a : ℚ) :
    (f - C (C a)).Monic ∧ (f - C (C a)).natDegree = f.natDegree := by
  refine ⟨hf.sub_of_left ?_, natDegree_sub_C⟩
  calc degree (C (C a)) ≤ 0 := degree_C_le
    _ < degree f := by
      rw [degree_eq_natDegree hf.ne_zero]
      exact_mod_cast hd

theorem w801557 (f A c : w260135) (s : w260135[X]) (hf : f.Monic) (hd : 1 ≤ f.natDegree)
    (hA : A ≠ 0) (hrel : aevalAeval (ι f) (ι (C X))⁻¹ c = (ι (C X))⁻¹ *
      (ι (derivative f) / (ι (C X) * ι A)) *
        w201111 (ι f) (ι (C X))⁻¹ (ι (derivative f) / (ι (C X) * ι A)) s)
    (a : ℚ) (ha : (c.coeff 0).eval a ≠ 0) : v570895 (f - C (C a)) (A %ₘ (f - C (C a))) := by
  obtain ⟨hG, w779249⟩ := w017503 hf hd a
  refine ⟨natDegree_modByMonic_lt _ hG (fun h => by
    have := congr_arg natDegree h
    rw [natDegree_one, w779249] at this
    omega), ?_⟩
  intro Ω _ _ O x ρ hQ w538510 w432456
  have w741467 : aevalAeval x ρ f = algebraMap ℚ Ω a := by
    rw [map_sub, aevalAeval_C, aeval_C, sub_eq_zero] at w432456
    exact w432456
  have w245098 : aevalAeval x ρ (A %ₘ (f - C (C a))) = aevalAeval x ρ A := by
    rw [modByMonic_eq_sub_mul_div A (f - C (C a)), map_sub, map_mul, w432456, zero_mul, sub_zero]
  have w197245 : derivative (f - C (C a)) = derivative f := by simp
  rw [w245098, w197245]
  set α := aevalAeval x ρ A with w283081
  set d := aevalAeval x ρ (derivative f) with w257869
  have hx0 : x ≠ 0 := fun h => w538510 (h ▸ O.zero_mem)
  by_cases w579870 : d = 0
  · simp [w579870]
  by_cases hα0 : α = 0
  · simp [hα0]
  by_contra hW
  push Not at hW
  have w479516 : ι A ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective w260135 E)).mpr hA
  have w559358 : ι (C X) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective w260135 E)).mpr (by simp)
  have w826590 : w201111 (ι f) (ι A * (ι (C X * A))⁻¹) (ι (derivative f) * (ι (C X * A))⁻¹)
      (w252928 c s) = 0 := by
    have e1 : ι A * (ι (C X * A))⁻¹ = (ι (C X))⁻¹ := by
      simp only [ι, map_mul] at w479516 w559358 ⊢
      field_simp
    have e2 : ι (derivative f) * (ι (C X * A))⁻¹ = ι (derivative f) / (ι (C X) * ι A) := by
      simp only [ι, map_mul, div_eq_mul_inv]
    rw [e1, e2, w815341, hrel, sub_self]
  have w167635 := w220577 f A (w252928 c s) hA w826590 x ρ hx0 hα0
  have w694113 : α * (x * α)⁻¹ = x⁻¹ := by field_simp
  have w033666 : d * (x * α)⁻¹ = (x * α / d)⁻¹ := by field_simp
  rw [← w283081, ← w257869, w694113, w033666, w741467, w815341, sub_eq_zero] at w167635
  set W := x * α / d
  set v := O.valuation
  let w729691 : Subalgebra ℚ Ω := { O.toSubring with algebraMap_mem' := fun q => by simpa using hQ q }
  have hvx : 1 < v x := not_le.mp fun h => w538510 ((O.valuation_le_one_iff x).mp h)
  have hvu : v x⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hvx
  have hvw : v W⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ hW
  have hmem : ∀ z : Ω, v z ≤ 1 → z ∈ w729691 := fun z hz => (O.valuation_le_one_iff z).mp hz
  have hs : v (w201111 (algebraMap ℚ Ω a) x⁻¹ W⁻¹ s) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr
      (w397496 w729691 (w729691.algebraMap_mem a) (hmem _ hvu.le) (hmem _ hvw) s)
  have hR : v (x⁻¹ * W⁻¹ * w201111 (algebraMap ℚ Ω a) x⁻¹ W⁻¹ s) < 1 := by
    rw [map_mul, map_mul, mul_assoc]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (mul_le_one' hvw hs)) hvu
  have hc : aevalAeval (algebraMap ℚ Ω a) x⁻¹ c = x⁻¹ * aevalAeval (algebraMap ℚ Ω a) x⁻¹ c.divX +
      (((c.coeff 0).eval a : ℚ) : Ω) := by
    conv_lhs => rw [← X_mul_divX_add c]
    rw [map_add, map_mul, aevalAeval_Y, aevalAeval_C, aeval_algebraMap_apply_eq_algebraMap_eval]
    congr 1
  have hL : v (aevalAeval (algebraMap ℚ Ω a) x⁻¹ c) = 1 := by
    rw [hc, Valuation.map_add_eq_of_lt_right, w071884 O hQ ha]
    rw [w071884 O hQ ha, map_mul]
    have := (O.valuation_le_one_iff _).mpr
      (w729564 w729691 (w729691.algebraMap_mem a) (hmem _ hvu.le) c.divX)
    exact lt_of_le_of_lt (mul_le_of_le_one_right' this) hvu
  rw [w167635] at hL
  exact (hR.trans_eq hL.symm).false

def w187654 (t u w : E) : Subring E where
  carrier := {e | ∃ c : w260135, c.coeff 0 ≠ 0 ∧ ∃ s : w260135[X], e * aevalAeval t u c = w201111 t u w s}
  mul_mem' := by
    rintro e₁ e₂ ⟨c₁, h₁, s₁, hs₁⟩ ⟨c₂, h₂, s₂, hs₂⟩
    refine ⟨c₁ * c₂, by rw [mul_coeff_zero]; exact mul_ne_zero h₁ h₂, s₁ * s₂, ?_⟩
    simp only [map_mul, w201111, eval₂_mul] at hs₁ hs₂ ⊢
    linear_combination (e₂ * aevalAeval t u c₂) * hs₁ + eval₂ (aevalAeval t u).toRingHom w s₁ * hs₂
  one_mem' := ⟨1, by simp, 1, by simp [w201111]⟩
  add_mem' := by
    rintro e₁ e₂ ⟨c₁, h₁, s₁, hs₁⟩ ⟨c₂, h₂, s₂, hs₂⟩
    refine ⟨c₁ * c₂, by rw [mul_coeff_zero]; exact mul_ne_zero h₁ h₂, s₁ * C c₂ + s₂ * C c₁, ?_⟩
    simp only [map_mul, w201111, eval₂_mul, eval₂_add, eval₂_C] at hs₁ hs₂ ⊢
    linear_combination aevalAeval t u c₂ * hs₁ + aevalAeval t u c₁ * hs₂
  zero_mem' := ⟨1, by simp, 0, by simp [w201111]⟩
  neg_mem' := by
    rintro e ⟨c, h, s, hs⟩
    exact ⟨c, h, -s, by simp only [w201111, eval₂_neg] at hs ⊢; linear_combination -hs⟩

lemma w961917 (t u w : E) (s : w260135[X]) : w201111 t u w s ∈ w187654 t u w :=
  ⟨1, by simp, s, by simp⟩

lemma w430008 (t u w : E) {c : w260135} (hc : c.coeff 0 ≠ 0) (h : aevalAeval t u c ≠ 0) :
    (aevalAeval t u c)⁻¹ ∈ w187654 t u w :=
  ⟨c, hc, 1, by rw [w201111, eval₂_one]; exact inv_mul_cancel₀ h⟩

lemma w483462 (t u w : E) {e : E} (he : e ∈ ℚ⟮t⟯) : e ∈ w187654 t u w := by
  obtain ⟨r, q, rfl⟩ := (mem_adjoin_simple_iff ℚ e).mp he
  have hr : aeval t r ∈ w187654 t u w := by
    simpa [w201111] using w961917 t u w (C (C r))
  by_cases hq : aeval t q = 0
  · simp [hq]
  have w190203 : (C q : w260135).coeff 0 ≠ 0 := by
    rw [coeff_C_zero]
    rintro rfl
    simp at hq
  have := w430008 t u w w190203 (by simpa using hq)
  rw [aevalAeval_C] at this
  rw [div_eq_mul_inv]
  exact Subring.mul_mem _ hr this

lemma w831575 (g : w260135) : ι g = aevalAeval (ι (C X)) (ι X) g := by
  have := w792326 (algebraMap w260135 E).toRatAlgHom (C X) X g
  rw [w835703] at this
  exact this

lemma w015999 (f A : w260135) (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    IsAlgebraic (aevalAeval (R := ℚ) (ι f) (ι (C X))).range
      (ι (C X) * ι A / ι (derivative f)) := by
  set D := (aevalAeval (R := ℚ) (ι f) (ι (C X))).range
  have hxD : ι (C X) ∈ D := ⟨X, aevalAeval_Y _ _⟩
  have w250137 : ι f ∈ D := ⟨C X, aevalAeval_X _ _⟩
  let κ : ℚ[X] →+* D := (aeval (⟨ι (C X), hxD⟩ : D)).toRingHom
  have hκ : (algebraMap D E).comp κ = (aeval (ι (C X))).toRingHom := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · simp [κ]
    · simp [κ]
  have hy : IsIntegral D (ι X) := by
    refine ⟨f.map κ - C ⟨ι f, w250137⟩, (hf.map κ).sub_of_left ?_, ?_⟩
    · rw [hf.degree_map κ, degree_eq_natDegree hf.ne_zero]
      exact degree_C_le.trans_lt (by exact_mod_cast hd)
    · rw [eval₂_sub, eval₂_map, hκ, eval₂_C, ← w906233, ← w831575]
      exact sub_eq_zero.mpr rfl
  have hint : ∀ g : w260135, IsIntegral D (ι g) := fun g => by
    rw [w831575]
    exact w729564 ((integralClosure D E).restrictScalars ℚ)
      (isIntegral_algebraMap (x := (⟨ι (C X), hxD⟩ : D))) hy g
  have e : ι (C X) * ι A / ι (derivative f) = ι (C X * A) * (ι (derivative f))⁻¹ := by
    simp only [ι, map_mul, div_eq_mul_inv]
  rw [e]
  exact (hint _).isAlgebraic.mul (IsAlgebraic.inv_iff.mpr (hint _).isAlgebraic)

lemma w237097 (f A : w260135) (hf : f.Monic) (hd : 1 ≤ f.natDegree) (w : E) (V : ValuationSubring E)
    (hB : ∀ e ∈ w187654 (ι f) (ι (C X))⁻¹ w, e ∈ V) (hu : V.valuation (ι (C X))⁻¹ = 1) :
    ι (C X) * ι A / ι (derivative f) ∈ V := by
  set x₁ := ι (C X)
  set t := ι f
  set z := x₁ * ι A / ι (derivative f)
  have hx₁ : x₁ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective w260135 E)).mpr (by simp)
  have hvx : V.valuation x₁ = 1 := by
    rw [map_inv₀, inv_eq_one] at hu
    exact hu
  let w772680 : Subalgebra ℚ E := { V.toSubring with algebraMap_mem' := fun q => hB _ (by
    simpa [w201111] using w961917 t x₁⁻¹ w (C (C (C q)))) }
  have hxV : x₁ ∈ w772680 := (V.valuation_le_one_iff _).mp hvx.le
  have htV : t ∈ w772680 := hB _ (by simpa [w201111] using w961917 t x₁⁻¹ w (C (C X)))
  set D := (aevalAeval (R := ℚ) t x₁).range
  have w149565 : ∀ r : D, (r : E) ∈ V := by
    rintro ⟨_, g, rfl⟩
    exact w729564 w772680 htV hxV g
  obtain ⟨r, hr0, hint⟩ := (w015999 f A hf hd).exists_integral_multiple
  let φ : D →+* V := (algebraMap D E).codRestrict V.toSubring w149565
  have hint' : IsIntegral V (r • z) :=
    IsIntegral.map_of_comp_eq φ (RingHom.id E) (RingHom.ext fun _ => rfl) hint
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
  have w505982 : V.valuation ((r : E) * z) ≤ 1 := by
    have e : (r : E) * z = algebraMap V E y := by rw [hy]; rfl
    rw [e]
    exact V.valuation_le_one y
  obtain ⟨g, hg⟩ := r.2
  replace hg : aevalAeval t x₁ g = r := hg
  have w342705 : (r : E) ≠ 0 := fun h => hr0 (Subtype.ext h)
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact w342705 (by rw [← hg, map_zero])
  set N := g.natDegree
  have hc0 : (reflect N g).coeff 0 ≠ 0 := by
    rw [coeff_reflect, revAt_le (Nat.zero_le N), Nat.sub_zero]
    exact leadingCoeff_ne_zero.mpr hg0
  have hcx : aevalAeval t x₁⁻¹ (reflect N g) * x₁ ^ N = r := by
    let _ := invertibleOfNonzero hx₁
    rw [← hg, w906233, w906233, ← invOf_eq_inv]
    exact eval₂_reflect_mul_pow _ _ _ _ le_rfl
  have hc : aevalAeval t x₁⁻¹ (reflect N g) ≠ 0 := fun h => w342705 (by rw [← hcx, h, zero_mul])
  have hvc : V.valuation (aevalAeval t x₁⁻¹ (reflect N g)) = 1 := by
    have hm := w961917 t x₁⁻¹ w (C (reflect N g))
    simp only [w201111, eval₂_C] at hm
    have h1 := (V.valuation_le_one_iff _).mpr (hB _ hm)
    have h2 := (V.valuation_le_one_iff _).mpr (hB _ (w430008 t x₁⁻¹ w hc0 hc))
    have w713276 : V.valuation (aevalAeval t x₁⁻¹ (reflect N g)) ≠ 0 := by simpa using hc
    rw [map_inv₀] at h2
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr w713276)).mp h2)
  have w012822 : V.valuation (r : E) = 1 := by
    rw [← hcx, map_mul, map_pow, hvc, hvx, one_pow, one_mul]
  rw [map_mul, w012822, one_mul] at w505982
  exact (V.valuation_le_one_iff _).mp w505982

theorem w424925 (f A : w260135) (hf : f.Monic) (hd : 1 ≤ f.natDegree) (hA : A ≠ 0)
    (hG : w580133 f A) : ∃ c : w260135, c.coeff 0 ≠ 0 ∧ ∃ s : w260135[X],
      aevalAeval (ι f) (ι (C X))⁻¹ c = (ι (C X))⁻¹ * (ι (derivative f) / (ι (C X) * ι A)) *
        w201111 (ι f) (ι (C X))⁻¹ (ι (derivative f) / (ι (C X) * ι A)) s := by
  set x₁ := ι (C X)
  set t := ι f
  set u := x₁⁻¹
  set w := ι (derivative f) / (x₁ * ι A)
  set B := w187654 t u w
  have hx₁ : x₁ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective w260135 E)).mpr (by simp)
  have w479516 : ι A ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective w260135 E)).mpr hA
  have hfy : ι (derivative f) ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective w260135 E)).mpr fun h => ?_
    have := derivative_eq_zero.mp h
    omega
  have hzw : x₁ * ι A / ι (derivative f) * w = 1 := by
    simp only [w]
    field_simp
  have huB : u ∈ B := by simpa [w201111] using w961917 t u w (C X)
  have hwB : w ∈ B := by simpa [w201111] using w961917 t u w X
  by_contra hno
  push Not at hno
  let I : Ideal B := Ideal.span {⟨u * w, B.mul_mem huB hwB⟩}
  have hI : I ≠ ⊤ := by
    intro h
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp (h ▸ Submodule.mem_top : (1 : B) ∈ I)
    obtain ⟨c, hc0, s, hs⟩ := e.2
    apply hno c hc0 s
    have w681963 : (e : E) * (u * w) = 1 := congr_arg Subtype.val he
    calc aevalAeval t u c = (e * (u * w)) * aevalAeval t u c := by rw [w681963, one_mul]
      _ = u * w * (e * aevalAeval t u c) := by ring
      _ = u * w * w201111 t u w s := by rw [hs]
  obtain ⟨V, w648258, w247376⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hB : ∀ e ∈ B, e ∈ V := fun e he => w648258 he
  have huw : V.valuation (u * w) < 1 :=
    (V.mem_nonunits_iff).mp (w247376 ⟨_, Ideal.subset_span rfl, rfl⟩)
  have hvu := (V.valuation_le_one_iff u).mpr (hB _ huB)
  have hvw := (V.valuation_le_one_iff w).mpr (hB _ hwB)
  rcases lt_or_eq_of_le hvu with hlt | heq
  · have hat : w900403 f V := by
      refine ⟨fun c hc => hB c (w483462 t u w hc), fun hx => ?_⟩
      have h1 := (V.valuation_le_one_iff x₁).mpr hx
      have : V.valuation (x₁ * u) < 1 := by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) hlt
      rw [mul_inv_cancel₀ hx₁, map_one] at this
      exact lt_irrefl _ this
    have hz := hG V hat
    have : V.valuation (x₁ * ι A / ι (derivative f) * w) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hvw) hz
    rw [hzw, map_one] at this
    exact lt_irrefl _ this
  · rw [map_mul, heq, one_mul] at huw
    have hzV := (V.valuation_le_one_iff _).mpr (w237097 f A hf hd w V hB heq)
    have : V.valuation (x₁ * ι A / ι (derivative f) * w) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hzV) huw
    rw [hzw, map_one] at this
    exact lt_irrefl _ this

end w535222

theorem w809924 : w535222 := by
  intro f A hf hd hG
  by_cases hA : A = 0
  · refine Set.Finite.subset Set.finite_empty fun a ha => ha ?_
    obtain ⟨hG', w779249⟩ := w535222.w017503 hf hd a
    refine ⟨?_, fun Ω _ _ O x ρ _ _ _ => ?_⟩
    · rw [hA, zero_modByMonic, natDegree_zero, w779249]
      omega
    · simp [hA]
  obtain ⟨c, hc0, s, hrel⟩ := w535222.w424925 f A hf hd hA hG
  exact (finite_setOfPred_isRoot hc0).subset fun a ha =>
    by_contra fun w432456 => ha (w535222.w801557 f A c s hf hd hA hrel a w432456)

end w439130.v648205.w308999
