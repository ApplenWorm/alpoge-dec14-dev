module
public import P.M51566
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Mathlib.Data.Finsupp.PWO
import Mathlib.RingTheory.Localization.Away.Basic

noncomputable section

namespace w439130.w611278

open MvPolynomial MonomialOrder

variable {σ : Type*}

private def w715333 {R J : Type*} [CommSemiring R] (d : J → σ →₀ ℕ)
    (r : MvPolynomial σ R) : Prop :=
  ∀ c j, d j ≤ c → r.coeff c = 0

private lemma w715333.v121055 {R J : Type*} [CommRing R] {d : J → σ →₀ ℕ}
    {a b : MvPolynomial σ R} (ha : w715333 d a) (hb : w715333 d b) :
    w715333 d (a - b) := fun c j h => by simp [ha c j h, hb c j h]

private lemma w715333.add {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {a b : MvPolynomial σ R} (ha : w715333 d a) (hb : w715333 d b) :
    w715333 d (a + b) := fun c j h => by simp [ha c j h, hb c j h]

private lemma w715333.smul {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {a : MvPolynomial σ R} (ha : w715333 d a) (c : R) :
    w715333 d (c • a) := fun e j h => by simp [ha e j h]

private lemma w715333.map {R S J : Type*} [CommSemiring R] [CommSemiring S]
    {d : J → σ →₀ ℕ} {a : MvPolynomial σ R} (ha : w715333 d a) (φ : R →+* S) :
    w715333 d (MvPolynomial.map φ a) := fun e j h => by simp [coeff_map, ha e j h]

private lemma w622525 {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {n : σ →₀ ℕ} (hn : ∀ j, ¬ d j ≤ n) (c : R) : w715333 d (monomial n c) := by
  classical
  intro e j h
  rw [coeff_monomial, ite_eq_right_iff]
  rintro rfl
  exact absurd h (hn j)

private lemma w715333.v240674 {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {a : MvPolynomial σ R} (ha : w715333 d a) {c : σ →₀ ℕ} (hc : c ∈ a.support) (j : J) :
    ¬ d j ≤ c := fun h => (mem_support_iff.1 hc) (ha c j h)

private lemma w073711 {R J : Type*} [CommRing R] [Fintype J]
    (m : MonomialOrder σ) {g : J → MvPolynomial σ R} (hg : ∀ j, IsUnit (m.leadingCoeff (g j)))
    (f : MvPolynomial σ R) :
    ∃ q : J → MvPolynomial σ R, ∃ r, f = ∑ j, q j * g j + r ∧
      (∀ j, m.degree (g j * q j) ≼[m] m.degree f) ∧
        w715333 (fun j => m.degree (g j)) r := by
  classical
  obtain ⟨q, r, hf, hq, hr⟩ := m.div hg f
  refine ⟨fun j => q j, r, ?_, hq, fun c j h => ?_⟩
  · rw [hf, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp [smul_eq_mul]
  · by_contra hc
    exact hr c (mem_support_iff.2 hc) j h

private lemma w307678 {R K J κ : Type*} [CommRing R] [Field K] [Finite J]
    (φ : R →+* K) (m : MonomialOrder σ) (G : κ → MvPolynomial σ R)
    (g : J → MvPolynomial σ R) (hg : ∀ j, IsUnit (m.leadingCoeff (g j)))
    (w249795 : ∀ j, g j ∈ Ideal.span (Set.range G))
    (hR : ∀ v ∈ Ideal.span (Set.range G), w715333 (fun j => m.degree (g j)) v → v = 0)
    {r : MvPolynomial σ K} (hr : r ∈ Ideal.span (Set.range fun k => map φ (G k)))
    (w418967 : w715333 (fun j => m.degree (g j)) r) : r = 0 := by
  classical
  have := Fintype.ofFinite J
  set d : J → σ →₀ ℕ := fun j => m.degree (g j) with hd
  have w157548 : ∀ n : σ →₀ ℕ, ∃ s : MvPolynomial σ R,
      monomial n 1 - s ∈ Ideal.span (Set.range G) ∧ w715333 d s := by
    intro n
    obtain ⟨q, s, hf, -, hs⟩ := w073711 m hg (monomial n (1 : R))
    refine ⟨s, ?_, hs⟩
    rw [hf, add_sub_cancel_right]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (w249795 j)
  choose s w939158 w048101 using w157548
  have w607501 : ∀ n, (∀ j, ¬ d j ≤ n) → s n = monomial n 1 := by
    intro n hn
    have h0 := hR _ (w939158 n) ((w622525 hn 1).v121055 (w048101 n))
    exact (sub_eq_zero.1 h0).symm
  let T : MvPolynomial σ R →ₗ[R] MvPolynomial σ R := (basisMonomials σ R).constr R s
  let π : MvPolynomial σ K →ₗ[K] MvPolynomial σ K :=
    (basisMonomials σ K).constr K fun n => map φ (s n)
  have hT : ∀ n c, T (monomial n c) = c • s n := by
    intro n c
    have : monomial n c = c • (basisMonomials σ R n) := by
      simp [coe_basisMonomials, smul_monomial]
    rw [this, map_smul, Module.Basis.constr_basis]
  have hπ : ∀ n c, π (monomial n c) = c • map φ (s n) := by
    intro n c
    have : monomial n c = c • (basisMonomials σ K n) := by
      simp [coe_basisMonomials, smul_monomial]
    rw [this, map_smul, Module.Basis.constr_basis]
  have w651083 : ∀ v, π (map φ v) = map φ (T v) := by
    intro v
    induction v using MvPolynomial.induction_on' with
    | monomial n c => rw [map_monomial, hπ, hT, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  have w928557 : ∀ v, w715333 d (T v) := by
    intro v
    induction v using MvPolynomial.induction_on' with
    | monomial n c => rw [hT]; exact (w048101 n).smul c
    | add a b ha hb => rw [map_add]; exact ha.add hb
  have w894881 : ∀ v, v - T v ∈ Ideal.span (Set.range G) := by
    intro v
    induction v using MvPolynomial.induction_on' with
    | monomial n c =>
      have : monomial n c - T (monomial n c) = C c * (monomial n 1 - s n) := by
        rw [hT, mul_sub, C_mul_monomial, mul_one, smul_eq_C_mul]
      rw [this]
      exact Ideal.mul_mem_left _ _ (w939158 n)
    | add a b ha hb =>
      have : a + b - T (a + b) = (a - T a) + (b - T b) := by rw [map_add]; ring
      rw [this]
      exact Ideal.add_mem _ ha hb
  have w404670 : ∀ v ∈ Ideal.span (Set.range G), T v = 0 := by
    intro v w573381
    refine hR _ ?_ (w928557 v)
    have := Ideal.sub_mem _ w573381 (w894881 v)
    rwa [sub_sub_cancel] at this
  have w545044 : ∀ k a, π (a * map φ (G k)) = 0 := by
    intro k a
    induction a using MvPolynomial.induction_on' with
    | monomial n c =>
      have : monomial n c * map φ (G k) = c • map φ (monomial n 1 * G k) := by
        rw [map_mul, map_monomial, map_one, smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one]
      rw [this, map_smul, w651083,
        w404670 _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)), map_zero, smul_zero]
    | add a b ha hb => rw [add_mul, map_add, ha, hb, add_zero]
  have w315615 : ∀ x ∈ Ideal.span (Set.range fun k => map φ (G k)), ∀ a, π (a * x) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact w545044 k
    | zero => intro a; simp
    | add x y _ _ hx hy => intro a; rw [mul_add, map_add, hx, hy, add_zero]
    | smul b x _ hx => intro a; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  have w916011 : π r = r := by
    conv_rhs => rw [r.as_sum]
    conv_lhs => rw [r.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hπ, w607501 n (w418967.v240674 hn), map_monomial, map_one, smul_monomial, smul_eq_mul, mul_one]
  rw [← w916011, ← one_mul r, w315615 r hr]

private lemma w563118 {R S : Type*} [CommSemiring R] [CommSemiring S] (m : MonomialOrder σ)
    (φ : R →+* S) {f : MvPolynomial σ R} (hf : φ (m.leadingCoeff f) ≠ 0) :
    m.degree (map φ f) = m.degree f := by
  apply m.toSyn.injective
  apply le_antisymm
  · exact m.degree_le_iff.2 fun c hc => m.le_degree (support_map_subset _ _ hc)
  · exact m.le_degree (by rwa [mem_support_iff, coeff_map])

private lemma w539947 {R S : Type*} [CommSemiring R] [CommSemiring S]
    (m : MonomialOrder σ) (φ : R →+* S) {f : MvPolynomial σ R} (hf : φ (m.leadingCoeff f) ≠ 0) :
    m.leadingCoeff (map φ f) = φ (m.leadingCoeff f) := by
  rw [MonomialOrder.leadingCoeff, w563118 m φ hf, coeff_map, MonomialOrder.leadingCoeff]

private lemma w204381 {F : Type*} [Field F] [Finite σ] (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ F)) :
    ∃ (s : Finset (σ →₀ ℕ)) (g : s → MvPolynomial σ F), (∀ j, g j ∈ I) ∧
      (∀ j, m.leadingCoeff (g j) = 1) ∧
      ∀ v ∈ I, v ≠ 0 → ∃ j, m.degree (g j) ≤ m.degree v := by
  classical
  set S : Set (σ →₀ ℕ) := {d | ∃ v ∈ I, v ≠ 0 ∧ m.degree v = d} with hS
  set M : Set (σ →₀ ℕ) := {d | d ∈ S ∧ ∀ e ∈ S, e ≤ d → e = d} with hM
  have hanti : IsAntichain (· ≤ ·) M := fun a ha b hb hab hle => hab (hb.2 a ha.1 hle)
  have hfin : M.Finite := WellQuasiOrderedLE.finite_of_isAntichain hanti
  have w159613 : ∀ d ∈ S, ∃ e ∈ M, e ≤ d := by
    intro d hd
    obtain ⟨e, ⟨w944894, hed⟩, w159613⟩ :=
      wellFounded_lt.has_min {e | e ∈ S ∧ e ≤ d} ⟨d, hd, le_rfl⟩
    refine ⟨e, ⟨w944894, fun x hx hxe => ?_⟩, hed⟩
    by_contra w713276
    exact w159613 x ⟨hx, hxe.trans hed⟩ (lt_of_le_of_ne hxe w713276)
  have w573381 : ∀ d : hfin.toFinset, ∃ v ∈ I, v ≠ 0 ∧ m.degree v = d := fun d =>
    ((hfin.mem_toFinset.1 d.2).1)
  choose v w421000 w961853 w624778 using w573381
  have hlc : ∀ d, m.leadingCoeff (v d) ≠ 0 := fun d => m.leadingCoeff_ne_zero_iff.2 (w961853 d)
  have w795580 : ∀ d, m.degree (C (m.leadingCoeff (v d))⁻¹ * v d) = m.degree (v d) := by
    intro d
    rw [m.degree_mul (by simpa using hlc d) (w961853 d), m.degree_C, zero_add]
  refine ⟨hfin.toFinset, fun d => C (m.leadingCoeff (v d))⁻¹ * v d,
    fun d => I.mul_mem_left _ (w421000 d), fun d => ?_, fun w hw hw0 => ?_⟩
  · rw [m.leadingCoeff_mul, MonomialOrder.leadingCoeff, m.degree_C, coeff_zero_C,
      inv_mul_cancel₀ (hlc d)]
  · obtain ⟨e, w526117, w865760⟩ := w159613 _ ⟨w, hw, hw0, rfl⟩
    refine ⟨⟨e, hfin.mem_toFinset.2 w526117⟩, ?_⟩
    rw [w795580, w624778]
    exact w865760

private lemma w297582 {D : ℕ} {q : ℚ} (h : q.den ∣ D) :
    (((D / q.den : ℕ) : ℤ) : ℚ) * q.num = D * q := by
  have hq : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [Int.cast_natCast, Nat.cast_div h hq]
  nth_rewrite 3 [← Rat.num_div_den q]
  field_simp

private lemma w387302 {J κ : Type*} [Finite J] [Finite κ]
    (b : J → κ → MvPolynomial σ ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ B : J → κ → MvPolynomial σ ℤ,
      ∀ j k, map (Int.castRingHom ℚ) (B j k) = C (D : ℚ) * b j k := by
  classical
  have := Fintype.ofFinite J
  have := Fintype.ofFinite κ
  set s : Finset ℚ := Finset.univ.biUnion fun j => Finset.univ.biUnion fun k =>
    (b j k).support.image (b j k).coeff with hs
  refine ⟨∏ q ∈ s, q.den, Finset.prod_pos fun q _ => q.den_pos, fun j k =>
    ∑ n ∈ (b j k).support, monomial n
      ((((∏ q ∈ s, q.den) / ((b j k).coeff n).den : ℕ) : ℤ) * ((b j k).coeff n).num),
    fun j k => ?_⟩
  conv_rhs => rw [(b j k).as_sum, Finset.mul_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [map_monomial, C_mul_monomial, eq_intCast, Int.cast_mul]
  congr 1
  apply w297582
  apply Finset.dvd_prod_of_mem
  simp only [hs, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
  exact ⟨j, k, n, hn, rfl⟩

private lemma w955726 {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (f : MvPolynomial σ R) : (map φ f).totalDegree ≤ f.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

private lemma w150992 [LinearOrder σ] [WellFoundedGT σ] [Finite σ] {κ : Type*}
    [Fintype κ] (G : κ → MvPolynomial σ ℤ) : ∃ C p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ (K : Type) [Field K] [CharP K p] (f : MvPolynomial σ K),
      f ∈ Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i)) →
      ∃ c : κ → MvPolynomial σ K, (∀ i, (c i).totalDegree ≤ f.totalDegree + C) ∧
        f = ∑ i, c i * map (Int.castRingHom K) (G i) := by
  classical
  set m : MonomialOrder σ := MonomialOrder.degLex
  set w872068 : κ → MvPolynomial σ ℚ := fun k => map (Int.castRingHom ℚ) (G k) with w202065
  obtain ⟨s, g, w249795, hg1, w839725⟩ := w204381 m (Ideal.span (Set.range w872068))
  have hb : ∀ j, ∃ b : κ → MvPolynomial σ ℚ, ∑ k, b k * w872068 k = g j := fun j =>
    Ideal.mem_span_range_iff_exists_fun.1 (w249795 j)
  choose b hb using hb
  obtain ⟨D, hD, B, hB⟩ := w387302 b
  set R := Localization.Away (D : ℤ)
  have w655617 : IsUnit ((Int.castRingHom ℚ) (D : ℤ)) := by
    simpa using (Nat.cast_ne_zero.2 hD.ne' : (D : ℚ) ≠ 0)
  set ψ : R →+* ℚ := IsLocalization.Away.lift (D : ℤ) w655617 with hψ
  have w363611 : ψ.comp (algebraMap ℤ R) = Int.castRingHom ℚ := RingHom.ext_int _ _
  have w680781 : Function.Injective ψ := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (D : ℤ))]
    intro x y
    have hinj : Function.Injective (algebraMap ℤ R) :=
      IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors
        (show (D : ℤ) ≠ 0 by exact_mod_cast hD.ne'))
    rw [hinj.eq_iff, hψ, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
    simp
  set u : R := IsLocalization.Away.invSelf (D : ℤ)
  have w421116 : ψ u * D = 1 := by
    have := congrArg ψ (IsLocalization.Away.mul_invSelf (S := R) (D : ℤ))
    rw [map_mul, map_one, hψ, IsLocalization.Away.lift_eq] at this
    simpa [mul_comm] using this
  set w595790 : s → κ → MvPolynomial σ R := fun j k => C u * map (algebraMap ℤ R) (B j k) with w457901
  set w476069 : κ → MvPolynomial σ R := fun k => map (algebraMap ℤ R) (G k) with w967377
  set w011638 : s → MvPolynomial σ R := fun j => ∑ k, w595790 j k * w476069 k with w939040
  have w022619 : ∀ j k, map ψ (w595790 j k) = b j k := by
    intro j k
    rw [w457901, map_mul, map_C, map_map, w363611, hB, ← mul_assoc, ← C_mul, w421116, C_1, one_mul]
  have w688798 : ∀ k, map ψ (w476069 k) = w872068 k := fun k => by rw [w967377, w202065, map_map, w363611]
  have w994228 : ∀ j, map ψ (w011638 j) = g j := by
    intro j
    rw [w939040, ← hb j, map_sum]
    simp only [map_mul, w022619, w688798]
  have w325725 : ∀ j, ψ (m.leadingCoeff (w011638 j)) = 1 := by
    intro j
    have w713276 : w011638 j ≠ 0 := by
      intro hz
      have := hg1 j
      rw [← w994228 j, hz, map_zero, m.leadingCoeff_zero] at this
      exact zero_ne_one this
    have h0 : ψ (m.leadingCoeff (w011638 j)) ≠ 0 := by
      rw [← map_zero ψ]
      exact fun h => (m.leadingCoeff_ne_zero_iff.2 w713276) (w680781 h)
    have h := hg1 j
    rw [← w994228 j, w539947 m ψ h0] at h
    exact h
  have w842912 : ∀ j, m.degree (g j) = m.degree (w011638 j) := fun j => by
    rw [← w994228 j, w563118 m ψ (by rw [w325725 j]; exact one_ne_zero)]
  have w251248 : ∀ j, m.leadingCoeff (w011638 j) = 1 := fun j => w680781 (by rw [w325725 j, map_one])
  have hR : ∀ v ∈ Ideal.span (Set.range w476069), w715333 (fun j => m.degree (w011638 j)) v → v = 0 := by
    intro v w573381 w418967
    have w734758 : map ψ v ∈ Ideal.span (Set.range w872068) := by
      have hle : Ideal.span (Set.range w476069) ≤
          (Ideal.span (Set.range w872068)).comap (MvPolynomial.map ψ) := by
        rw [Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        simp only [SetLike.mem_coe, Ideal.mem_comap]
        rw [w688798]
        exact Ideal.subset_span ⟨k, rfl⟩
      exact hle w573381
    by_contra w961853
    have w934044 : map ψ v ≠ 0 := fun h => w961853 (map_injective ψ w680781 (by rw [h, map_zero]))
    obtain ⟨j, hj⟩ := w839725 _ w734758 w934044
    have w532387 := w418967.map ψ (m.degree (map ψ v)) j
      (show m.degree (w011638 j) ≤ _ by rw [← w842912]; exact hj)
    exact (m.degree_mem_support_iff _).2 w934044 |> mem_support_iff.1 <| w532387
  refine ⟨Finset.univ.sup fun w648164 : s × κ => (w595790 w648164.1 w648164.2).totalDegree, D,
    fun p _ hp K _ _ f hf => ?_⟩
  have w730030 : IsUnit ((Int.castRingHom K) (D : ℤ)) := by
    rw [eq_intCast, Int.cast_natCast, isUnit_iff_ne_zero]
    intro h0
    rw [CharP.cast_eq_zero_iff K p] at h0
    exact absurd (Nat.le_of_dvd hD h0) (not_le.2 hp)
  set φ : R →+* K := IsLocalization.Away.lift (D : ℤ) w730030 with hφ
  have hφc : φ.comp (algebraMap ℤ R) = Int.castRingHom K := RingHom.ext_int _ _
  have w976200 : ∀ k, map φ (w476069 k) = map (Int.castRingHom K) (G k) := fun k => by
    rw [w967377, map_map, hφc]
  have w149176 : ∀ j, φ (m.leadingCoeff (w011638 j)) = 1 := fun j => by rw [w251248, map_one]
  have w187450 : ∀ j, m.degree (map φ (w011638 j)) = m.degree (w011638 j) := fun j =>
    w563118 m φ (by rw [w149176]; exact one_ne_zero)
  have w963282 : ∀ j, m.leadingCoeff (map φ (w011638 j)) = 1 := fun j => by
    rw [w539947 m φ (by rw [w149176]; exact one_ne_zero), w149176]
  obtain ⟨q, r, w862696, w577688, w526369⟩ :=
    w073711 m (g := fun j => map φ (w011638 j))
      (fun j => by rw [w963282]; exact isUnit_one) f
  have hIK : Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i)) =
      Ideal.span (Set.range fun k => map φ (w476069 k)) := by
    simp only [w976200]
  have w333139 : ∀ j, map φ (w011638 j) = ∑ k, map φ (w595790 j k) * map (Int.castRingHom K) (G k) := by
    intro j
    rw [w939040, map_sum]
    simp only [map_mul, w976200]
  have w927623 : ∀ j,
      map φ (w011638 j) ∈ Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i)) := by
    intro j
    rw [w333139]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  have hr0 : r = 0 := by
    apply w307678 φ m w476069 w011638 (fun j => by rw [w251248]; exact isUnit_one)
      (fun j => Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩))
      hR
    · rw [← hIK]
      have hr : r = f - ∑ j, q j * map φ (w011638 j) := by rw [w862696]; ring
      rw [hr]
      exact Ideal.sub_mem _ hf (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (w927623 j))
    · intro c j h
      exact w526369 c j (show m.degree (map φ (w011638 j)) ≤ c by rw [w187450]; exact h)
  refine ⟨fun k => ∑ j, q j * map φ (w595790 j k), fun k => ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
    · by_cases w190203 : q j = 0
      · simp [w190203]
      have hg0 : map φ (w011638 j) ≠ 0 := by
        intro h0
        have := w963282 j
        rw [h0, m.leadingCoeff_zero] at this
        exact zero_ne_one this
      have h1 := degLex_totalDegree_monotone (w577688 j)
      rw [totalDegree_mul_of_isDomain hg0 w190203] at h1
      omega
    · exact (w955726 φ _).trans
        (Finset.le_sup (f := fun w648164 : s × κ => (w595790 w648164.1 w648164.2).totalDegree) (Finset.mem_univ (j, k)))
  · rw [w862696, hr0, add_zero]
    simp only [Finset.sum_mul, w333139, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

public theorem w720321 : w842663 := by
  intro ι κ _ _ G
  obtain ⟨_, _⟩ := exists_wellFoundedGT ι
  exact w150992 G

end w439130.w611278
