import Mathlib
import P.M44476
import P.M62630
import P.M13901

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.L.w799779

open Polynomial IntermediateField

noncomputable section

section Val

variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]

theorem w446046 {l : E} (hl : Transcendental F l) : l ≠ 0 := by
  rintro rfl; exact hl isAlgebraic_zero

theorem w883205 {l : E} (hl : Transcendental F l) : l ≠ 1 := by
  rintro rfl; exact hl isAlgebraic_one

theorem v013988 {w : AddValuation E (WithTop ℤ)} {x : E} (hx : x ≠ 0) : ∃ z : ℤ, w x = z := by
  obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 (fun h => hx ((AddValuation.top_iff w).1 h))
  exact ⟨z, hz.symm⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
open IsDedekindDomain in
theorem w610274 {l : E} (hl : Transcendental F l) (hK : FiniteDimensional F⟮l⟯ E) :
    ∃ (w : AddValuation E (WithTop ℤ)) (π : E), w733392.G.w932045 (κ := F) l w π ∧ 0 < w l := by
  classical
  let A := Algebra.adjoin F {l}
  have hsurj : Function.Surjective
      (aeval (⟨l, Algebra.self_mem_adjoin_singleton F l⟩ : A) : F[X] →ₐ[F] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin F {l} := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  haveI : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  haveI : IsDedekindDomain (integralClosure A E) := integralClosure.isDedekindDomain A F⟮l⟯ E
  haveI : IsFractionRing (integralClosure A E) E :=
    integralClosure.isFractionRing_of_finite_extension F⟮l⟯ E
  have w308160 : l ≠ 0 := w446046 hl
  let w053395 : A := ⟨l, Algebra.self_mem_adjoin_singleton F l⟩
  let w635617 : integralClosure A E := ⟨l, isIntegral_algebraMap (R := A) (x := w053395)⟩
  have w247376 : ¬ IsUnit w635617 := by
    rintro ⟨u, hu⟩
    have hmul : ((u⁻¹ : (integralClosure A E)ˣ) : integralClosure A E) * w635617 = 1 := by
      rw [← hu]; exact u.inv_mul
    have hmulE : (((u⁻¹ : (integralClosure A E)ˣ) : integralClosure A E) : E) * l = 1 :=
      congrArg Subtype.val hmul
    have w878273 : (((u⁻¹ : (integralClosure A E)ˣ) : integralClosure A E) : E) = l⁻¹ :=
      eq_inv_of_mul_eq_one_left hmulE
    have w896111 : IsIntegral A (l⁻¹) := w878273 ▸ (((u⁻¹ : (integralClosure A E)ˣ) :
      integralClosure A E)).2
    let y : F⟮l⟯ := (AdjoinSimple.gen F l)⁻¹
    have w716559 : (IsScalarTower.toAlgHom A F⟮l⟯ E) y = l⁻¹ := by
      simp [y, AdjoinSimple.coe_gen]
    have hyI : IsIntegral A y :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom A F⟮l⟯ E)
        (algebraMap F⟮l⟯ E).injective).1 (w716559 ▸ w896111)
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hyI
    have w931121 : (a : E) = l⁻¹ := by
      rw [← w716559, ← ha]; rfl
    have w645884 : (a : E) ∈ Algebra.adjoin F {l} := a.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at w645884
    obtain ⟨p, hp⟩ := w645884
    have h1 : l ^ 1 * aeval l p = aeval l⁻¹ (Polynomial.C (1 : F)) := by
      rw [pow_one, show (aeval l) p = (a : E) from hp, w931121, mul_inv_cancel₀ w308160]; simp
    have hp0 := w733392.M.w668414.w200661 hl w308160 Nat.one_pos p _ h1
    rw [hp0, map_zero, mul_zero] at h1
    simp at h1
  obtain ⟨P, w044968, w464893⟩ := Ideal.exists_le_maximal (Ideal.span {w635617})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  have w581129 : w635617 ∈ P := w464893 (Ideal.mem_span_singleton_self w635617)
  let v : HeightOneSpectrum (integralClosure A E) := ⟨P, w044968.isPrime, fun h => by
    rw [h, Ideal.mem_bot] at w581129
    exact w308160 (congrArg Subtype.val w581129)⟩
  have w010422 : ∀ a : A, v.valuation E (a : E) ≤ 1 := fun a =>
    v.valuation_le_one (K := E) (⟨(a : E), isIntegral_algebraMap (R := A) (x := a)⟩ :
      integralClosure A E)
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer E
  have w013595 : v.valuation E l < 1 := (v.valuation_lt_one_iff_mem (K := E) w635617).2 w581129
  have w010279 : v.valuation E l ≠ 0 := by
    rw [Ne, map_eq_zero]; exact w308160
  refine ⟨w733392.M.w668414.v624098 (v.valuation E), π, ⟨fun c hc => ?_, ?_, ?_⟩, ?_⟩
  · have h1 := w010422 (algebraMap F A c)
    have h2 := w010422 (algebraMap F A c⁻¹)
    simp only [Subalgebra.coe_algebraMap] at h1 h2
    have hm : v.valuation E (algebraMap F E c) * v.valuation E (algebraMap F E c⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    have : v.valuation E (algebraMap F E c) = 1 :=
      le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)
    rw [w733392.M.w668414.w904696, w733392.M.w668414.w925347, this]; simp
  · rw [w733392.M.w668414.w568328]
    exact w010422 w053395
  · rw [w733392.M.w668414.w904696, w733392.M.w668414.w925347, hπ]; simp
  · rw [w733392.M.w668414.w904696, w733392.M.w668414.w925347, if_neg w010279]
    have : (v.valuation E l).log < 0 := (WithZero.log_lt_iff_lt_exp w010279).2 (by simpa using w013595)
    exact_mod_cast (by omega : (0 : ℤ) < -(v.valuation E l).log)

variable {l : E} {w : AddValuation E (WithTop ℤ)} {w837908 : E}

theorem w269079 (hw : w733392.G.w932045 (κ := F) l w w837908) {wl : ℕ} (hwl : w l = ((wl : ℤ) : WithTop ℤ))
    (w955185 : 0 < wl) (p : F[X]) (hp : p ≠ 0) :
    ∃ k ≤ p.natDegree, w (aeval l p) = (((k * wl : ℕ) : ℤ) : WithTop ℤ) := by
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  simp only [map_zero, sub_zero] at hq hnd
  have w190203 : q.coeff 0 ≠ 0 := fun h => hnd (X_dvd_iff.2 h)
  have w076740 : q ≠ 0 := fun h => w190203 (by simp [h])
  set k := rootMultiplicity 0 p
  have hwq : w (aeval l q) = 0 := by
    have e1 : aeval l q = algebraMap F E (q.coeff 0) + l * aeval l q.divX := by
      nth_rewrite 1 [← X_mul_divX_add q]
      rw [map_add, map_mul, aeval_X, aeval_C]; ring
    rw [e1, AddValuation.map_add_eq_of_lt_left, hw.1 _ w190203]
    rw [hw.1 _ w190203, AddValuation.map_mul, hwl]
    have h2 := w733392.G.w530636.w946165 w l hw.1 hw.2.1 q.divX
    have h3 : (0 : WithTop ℤ) < ((wl : ℤ) : WithTop ℤ) := by exact_mod_cast w955185
    exact lt_of_lt_of_le h3 (le_add_of_nonneg_right h2)
  refine ⟨k, ?_, ?_⟩
  · have := congrArg natDegree hq
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) w076740, natDegree_X_pow] at this
    omega
  · rw [hq, map_mul, map_pow, aeval_X, AddValuation.map_mul, AddValuation.map_pow, hwq, add_zero,
      hwl, ← WithTop.coe_nsmul]
    norm_cast

theorem w399067 (hw : w733392.G.w932045 (κ := F) l w w837908) {wl : ℕ} (hwl : w l = ((wl : ℤ) : WithTop ℤ))
    (w955185 : 0 < wl) (c : E) (hc : c ∈ F⟮l⟯) (hc0 : c ≠ 0) :
    ∃ z : ℤ, w c = ((z * wl : ℤ) : WithTop ℤ) := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff F c).1 hc
  have hs : aeval l s ≠ 0 := fun h => hc0 (by rw [h, div_zero])
  have hr : aeval l r ≠ 0 := fun h => hc0 (by rw [h, zero_div])
  have hr0 : r ≠ 0 := fun h => hr (by rw [h, map_zero])
  have hs0 : s ≠ 0 := fun h => hs (by rw [h, map_zero])
  obtain ⟨a, -, ha⟩ := w269079 hw hwl w955185 r hr0
  obtain ⟨b, -, hb⟩ := w269079 hw hwl w955185 s hs0
  refine ⟨(a : ℤ) - b, ?_⟩
  rw [AddValuation.map_div, ha, hb, ← WithTop.LinearOrderedAddCommGroup.coe_sub]
  congr 1
  push_cast; ring

theorem w018170 (hw : w733392.G.w932045 (κ := F) l w w837908) {wl : ℕ}
    (hwl : w l = ((wl : ℤ) : WithTop ℤ)) (w955185 : 0 < wl) (K0 : IntermediateField F⟮l⟯ E) :
    ∃ e : ℕ, 0 < e ∧ (∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w x = (((e : ℤ) * k : ℤ) : WithTop ℤ)) ∧
      ∃ π ∈ K0, π ≠ 0 ∧ w π = ((e : ℤ) : WithTop ℤ) := by
  classical
  have w308160 : l ≠ 0 := fun h => by
    rw [h, AddValuation.map_zero] at hwl; exact WithTop.top_ne_coe hwl
  have w194647 : l ∈ K0 := by
    have := K0.algebraMap_mem (AdjoinSimple.gen F l)
    simpa [AdjoinSimple.coe_gen] using this
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ x ∈ K0, x ≠ 0 ∧ w x = ((n : ℤ) : WithTop ℤ) :=
    ⟨wl, w955185, l, w194647, w308160, hwl⟩
  obtain ⟨he0, π, w485110, w452736, hπ⟩ := Nat.find_spec hex
  set e := Nat.find hex with he
  refine ⟨e, he0, ?_, π, w485110, w452736, hπ⟩
  intro x hx hx0
  obtain ⟨w646542, hm⟩ := v013988 (w := w) hx0
  set q := w646542 / (e : ℤ)
  set r := w646542 % (e : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast he0.ne')
  have hr1 : r < e := Int.emod_lt_of_pos _ (by exact_mod_cast he0)
  have hqr : w646542 = e * q + r := (Int.mul_ediv_add_emod w646542 e).symm
  set a := q.toNat
  set b := (-q).toNat
  have hab : q = a - b := (Int.toNat_sub_toNat_neg q).symm
  set x' := x * π ^ b * (π ^ a)⁻¹
  have w528709 : x' ∈ K0 := K0.mul_mem (K0.mul_mem hx (pow_mem w485110 b)) (K0.inv_mem (pow_mem w485110 a))
  have w235660 : x' ≠ 0 := mul_ne_zero (mul_ne_zero hx0 (pow_ne_zero _ w452736)) (inv_ne_zero (pow_ne_zero _ w452736))
  have hwx' : w x' = ((r : ℤ) : WithTop ℤ) := by
    simp only [x', AddValuation.map_mul, AddValuation.map_inv, AddValuation.map_pow, hm, hπ,
      ← WithTop.coe_nsmul, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
    congr 1
    simp only [nsmul_eq_mul]
    rw [hqr, hab]; ring
  by_contra w713276
  apply w713276
  refine ⟨q, ?_⟩
  have w967578 : r = 0 := by
    by_contra hr
    have hrp : 0 < r.toNat := by omega
    have := Nat.find_min hex (show r.toNat < e by omega)
    exact this ⟨hrp, x', w528709, w235660, by rw [hwx', Int.toNat_of_nonneg hr0]⟩
  rw [hm, hqr, w967578, add_zero]

theorem w032563 (hw : w733392.G.w932045 (κ := F) l w w837908) {wl : ℕ}
    (hwl : w l = ((wl : ℤ) : WithTop ℤ)) (w955185 : 0 < wl) (K0 : IntermediateField F⟮l⟯ E)
    [FiniteDimensional F⟮l⟯ K0] (e : ℕ) (he0 : 0 < e)
    (w107972 : ∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w x = (((e : ℤ) * k : ℤ) : WithTop ℤ))
    (π : E) (w485110 : π ∈ K0) (w452736 : π ≠ 0) (hπ : w π = ((e : ℤ) : WithTop ℤ)) :
    wl ≤ e * Module.finrank F⟮l⟯ K0 := by
  classical
  have w194647 : l ∈ K0 := by
    have := K0.algebraMap_mem (AdjoinSimple.gen F l)
    simpa [AdjoinSimple.coe_gen] using this
  have w308160 : l ≠ 0 := fun h => by
    rw [h, AddValuation.map_zero] at hwl; exact WithTop.top_ne_coe hwl
  obtain ⟨kl, w794563⟩ := w107972 l w194647 w308160
  rw [hwl] at w794563
  have w500811 : (wl : ℤ) = e * kl := WithTop.coe_inj.1 w794563
  set k := wl / e
  have hwk : wl = e * k := by
    have : (e : ℤ) ∣ wl := ⟨kl, w500811⟩
    exact (Nat.mul_div_cancel' (Int.natCast_dvd_natCast.1 this)).symm
  let w912943 : K0 := ⟨π, w485110⟩
  have hli : LinearIndependent F⟮l⟯ (fun j : Fin k => w912943 ^ (j : ℕ)) := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    by_contra hgi
    let t : Fin k → E := fun j => algebraMap F⟮l⟯ E (g j) * π ^ (j : ℕ)
    have w828175 : ∑ j ∈ s, t j = 0 := by
      have := congrArg (fun z : K0 => (z : E)) hsum
      simpa [t, Algebra.smul_def] using this
    have hvt : ∀ j, g j ≠ 0 → ∃ z : ℤ, w (t j) = ((e * (k * z + j) : ℤ) : WithTop ℤ) := by
      intro j hj
      have w090448 : algebraMap F⟮l⟯ E (g j) ≠ 0 := by simpa using hj
      obtain ⟨z, hz⟩ := w399067 hw hwl w955185 _ (by simp) w090448
      refine ⟨z, ?_⟩
      simp only [t, AddValuation.map_mul, AddValuation.map_pow, hz, hπ, ← WithTop.coe_nsmul,
        ← WithTop.coe_add]
      congr 1
      rw [nsmul_eq_mul, hwk]; push_cast; ring
    let s' := s.filter (fun j => g j ≠ 0)
    have hs' : s'.Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hgi⟩⟩
    obtain ⟨w271445, hj0, w159613⟩ := s'.exists_min_image (fun j => w (t j)) hs'
    have w536027 := (Finset.mem_filter.1 hj0).1
    have w390450 := (Finset.mem_filter.1 hj0).2
    obtain ⟨z0, w333658⟩ := hvt w271445 w390450
    have htop : w (t w271445) ≠ ⊤ := by rw [w333658]; exact WithTop.coe_ne_top
    have key : w (∑ j ∈ s, t j) = w (t w271445) := by
      rw [← Finset.add_sum_erase s t w536027]
      apply AddValuation.map_add_eq_of_lt_left
      refine AddValuation.map_lt_sum w htop fun j hj => ?_
      have hjs := Finset.mem_of_mem_erase hj
      have w717114 := Finset.ne_of_mem_erase hj
      by_cases w163131 : g j = 0
      · have : t j = 0 := by simp [t, w163131]
        rw [this, AddValuation.map_zero]; exact lt_top_iff_ne_top.2 htop
      · have hle := w159613 j (Finset.mem_filter.2 ⟨hjs, w163131⟩)
        refine lt_of_le_of_ne hle fun heq => w717114 ?_
        obtain ⟨w617143, w922698⟩ := hvt j w163131
        rw [w333658, w922698, WithTop.coe_inj] at heq
        have h2 : (k : ℤ) * z0 + w271445 = k * w617143 + j :=
          mul_left_cancel₀ (by exact_mod_cast he0.ne') heq
        have w408835 : ((w271445 : ℕ) : ℤ) < k := by exact_mod_cast w271445.2
        have hjk : ((j : ℕ) : ℤ) < k := by exact_mod_cast j.2
        have m1 : ((k : ℤ) * z0 + w271445) % k = w271445 := by
          rw [add_comm, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by positivity) w408835
        have w066881 : ((k : ℤ) * w617143 + j) % k = j := by
          rw [add_comm, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by positivity) hjk
        rw [h2, w066881] at m1
        exact Fin.ext (by exact_mod_cast m1)
    rw [w828175, AddValuation.map_zero] at key
    exact htop key.symm
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  rw [hwk]
  exact Nat.mul_le_mul_left e this


theorem w566315 {l x : E}
    (hx : ∀ V : ValuationSubring E, (∀ c : F, algebraMap F E c ∈ V) → l ∈ V → x ∈ V) :
    IsIntegral (Algebra.adjoin F {l}) x := by
  have h := iInf_valuationSubring_superset (K := E) (s := Set.range (algebraMap F E) ∪ {l})
  have hmem : x ∈ (⨅ V : {V : ValuationSubring E //
      Set.range (algebraMap F E) ∪ {l} ⊆ V.toSubring}, V.1.toSubring) := by
    rw [Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact hx V (fun c => hV (Or.inl ⟨c, rfl⟩)) (hV (Or.inr rfl))
  rw [h, ← Algebra.adjoin_eq_ring_closure] at hmem
  exact hmem

theorem w079482 {l : E} (hl : Transcendental F l) (n : ℕ) (p q : F[X])
    (h : l⁻¹ ^ n * aeval l p = aeval l⁻¹ q) : p.natDegree ≤ n := by
  have w308160 := w446046 hl
  by_cases hp : p = 0
  · simp [hp]
  set d := q.natDegree
  letI : Invertible l⁻¹ := invertibleOfNonzero (inv_ne_zero w308160)
  have hr := eval₂_reflect_mul_pow (algebraMap F E) l⁻¹ d q le_rfl
  rw [invOf_eq_inv, inv_inv] at hr
  have hr' : aeval l (q.reflect d) = l ^ d * aeval l⁻¹ q := by
    rw [aeval_def, aeval_def, ← hr, mul_comm (l ^ d), mul_assoc, ← mul_pow, inv_mul_cancel₀ w308160,
      one_pow, mul_one]
  have key : aeval l (X ^ d * p) = aeval l (X ^ n * q.reflect d) := by
    rw [map_mul, map_mul, map_pow, map_pow, aeval_X, hr', ← h,
      show l ^ n * (l ^ d * (l⁻¹ ^ n * aeval l p)) = (l ^ n * l⁻¹ ^ n) * (l ^ d * aeval l p) by ring,
      ← mul_pow, mul_inv_cancel₀ w308160, one_pow, one_mul]
  have hinj := (transcendental_iff_injective.1 hl) key
  have h1 := congrArg natDegree hinj
  rw [natDegree_X_pow_mul d hp] at h1
  have h2 : (X ^ n * q.reflect d).natDegree ≤ n + d := by
    refine (natDegree_mul_le).trans (add_le_add (natDegree_X_pow_le n) ?_)
    have := natDegree_reflect_le (N := d) (p := q); simpa [d] using this
  omega

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem w390921 (s : E) : IsPrincipalIdealRing (Algebra.adjoin F {s}) := by
  have hsurj : Function.Surjective
      (aeval (⟨s, Algebra.self_mem_adjoin_singleton F s⟩ : Algebra.adjoin F {s}) :
        F[X] →ₐ[F] Algebra.adjoin F {s}) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin F {s} := ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  exact IsPrincipalIdealRing.of_surjective _ hsurj

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem w241109 {s : E} (z : E) (hint : IsIntegral (Algebra.adjoin F {s}) z) (i : ℕ) :
    ∃ p : F[X], (((minpoly F⟮s⟯ z).coeff i : F⟮s⟯) : E) = aeval s p := by
  haveI := w390921 (F := F) s
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' F⟮s⟯ hint, coeff_map]
  set c := (minpoly (Algebra.adjoin F {s}) z).coeff i
  have hc : (c : E) ∈ (aeval s : F[X] →ₐ[F] E).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact c.2
  obtain ⟨p, hp⟩ := hc
  exact ⟨p, by rw [show (aeval s) p = (c : E) from hp]; rfl⟩

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem w159508 (hl : Transcendental F l) (hw : w733392.G.w932045 (κ := F) l w w837908) {wl : ℕ}
    (hwl : w l = ((wl : ℤ) : WithTop ℤ)) (w955185 : 0 < wl) (γ : E) (w528902 : γ ≠ 0)
    (hint : IsIntegral (Algebra.adjoin F {l}) γ)
    (hint' : IsIntegral (Algebra.adjoin F {l⁻¹}) (l⁻¹ ^ 2 * γ))
    (a : ℕ) (w569662 : w γ = (((a * wl : ℕ) : ℤ) : WithTop ℤ)) :
    a ≤ 2 * (minpoly F⟮l⟯ γ).natDegree := by
  classical
  have w308160 := w446046 hl
  haveI := w390921 (F := F) l
  set μ := minpoly F⟮l⟯ γ
  have w215050 : IsIntegral F⟮l⟯ γ := hint.tower_top
  have hc0 : μ.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero w215050 w528902
  obtain ⟨p0, hp0⟩ := w241109 γ hint 0
  have w756334 : 0 ≤ w γ := by rw [w569662]; exact_mod_cast Nat.zero_le _
  have w112245 : w γ ≤ w ((μ.coeff 0 : F⟮l⟯) : E) := by
    have w000881 := minpoly.aeval F⟮l⟯ γ
    rw [aeval_eq_sum_range, Finset.sum_range_succ'] at w000881
    have e1 : ((μ.coeff 0 : F⟮l⟯) : E) =
        -∑ i ∈ Finset.range μ.natDegree, μ.coeff (i + 1) • γ ^ (i + 1) := by
      rw [eq_neg_iff_add_eq_zero, add_comm, ← w000881]
      simp [Algebra.smul_def, μ]
    rw [e1, AddValuation.map_neg]
    apply AddValuation.map_le_sum
    intro i _
    rw [Algebra.smul_def, AddValuation.map_mul, AddValuation.map_pow]
    obtain ⟨pi, hpi⟩ := w241109 γ hint (i + 1)
    have h1 : 0 ≤ w (algebraMap F⟮l⟯ E (μ.coeff (i + 1))) := by
      rw [show algebraMap F⟮l⟯ E (μ.coeff (i + 1)) = ((μ.coeff (i + 1) : F⟮l⟯) : E) from rfl, hpi]
      exact w733392.G.w530636.w946165 w l hw.1 hw.2.1 pi
    rw [succ_nsmul]
    exact le_add_of_nonneg_of_le h1 (le_add_of_nonneg_left (nsmul_nonneg w756334 i))
  set g : F⟮l⟯ := (AdjoinSimple.gen F l)⁻¹ ^ 2
  have hg0 : g ≠ 0 := pow_ne_zero _ (inv_ne_zero (fun h => w308160 (by
    have := congrArg (fun z : F⟮l⟯ => (z : E)) h; simpa [AdjoinSimple.coe_gen] using this)))
  have w387345 : g • γ = l⁻¹ ^ 2 * γ := by
    simp [g, Algebra.smul_def, AdjoinSimple.coe_gen]
  have hμ' : minpoly F⟮l⟯ (g • γ) = μ.scaleRoots g := IsIntegrallyClosed.minpoly_smul hg0 w215050
  have w810129 : F⟮l⁻¹⟯ = F⟮l⟯ := le_antisymm
    (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self F l)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self F l⁻¹)))
  have w592256 : ∀ (w459039 w367924 : IntermediateField F E), w459039 = w367924 → ∀ z : E,
      (((minpoly w459039 z).coeff 0 : w459039) : E) = (((minpoly w367924 z).coeff 0 : w367924) : E) := by
    rintro w459039 w367924 rfl z; rfl
  obtain ⟨q0, w190203⟩ := w241109 (l⁻¹ ^ 2 * γ) hint' 0
  have hrel : l⁻¹ ^ (2 * μ.natDegree) * aeval l p0 = aeval l⁻¹ q0 := by
    rw [← w190203, w592256 _ _ w810129, ← w387345, hμ', coeff_scaleRoots, Nat.sub_zero, IntermediateField.coe_mul,
      hp0, IntermediateField.coe_pow]
    simp only [g, IntermediateField.coe_pow, IntermediateField.coe_inv, AdjoinSimple.coe_gen]
    ring
  have w795580 := w079482 hl _ p0 q0 hrel
  have w155754 : p0 ≠ 0 := by
    rintro rfl
    apply hc0
    have : ((μ.coeff 0 : F⟮l⟯) : E) = 0 := by rw [hp0, map_zero]
    exact_mod_cast this
  obtain ⟨k, hk, hwk⟩ := w269079 hw hwl w955185 p0 w155754
  rw [hp0, hwk, w569662] at w112245
  have h3 : a * wl ≤ k * wl := by exact_mod_cast w112245
  have := Nat.le_of_mul_le_mul_right h3 w955185
  omega

end Val

end

end w733392.L.w799779
