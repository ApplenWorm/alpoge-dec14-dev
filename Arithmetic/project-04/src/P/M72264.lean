import Mathlib
set_option autoImplicit false

noncomputable section
namespace w258468.w008528.w670450
open MvPolynomial
open scoped Polynomial
variable {k ι S : Type} [Field k] [CommRing S] [Algebra k S]

theorem top (p q : ι → S) {f : MvPolynomial ι k} {δ : ℕ} (h : f.totalDegree ≤ δ) :
    (aeval (fun i => Polynomial.C (p i) + Polynomial.C (q i) * Polynomial.X) f).natDegree ≤ δ ∧
      (aeval (fun i => Polynomial.C (p i) + Polynomial.C (q i) * Polynomial.X) f).coeff δ = aeval q (homogeneousComponent δ f) := by
  classical
  obtain ⟨L, hL⟩ : ∃ L : ι → S[X], L = fun i => Polynomial.C (p i) + Polynomial.C (q i) * Polynomial.X := ⟨_, rfl⟩
  have l1 : ∀ i, (L i).natDegree ≤ 1 := fun i => by
    rw [congrFun hL i, add_comm]
    exact Polynomial.natDegree_linear_le
  have w079641 : ∀ i, (L i).coeff 1 = q i := fun i => by simp [hL, Polynomial.coeff_C]
  have mon : ∀ (e : ι → ℕ) (s : Finset ι), (∏ i ∈ s, L i ^ e i).natDegree ≤ ∑ i ∈ s, e i ∧ (∏ i ∈ s, L i ^ e i).coeff (∑ i ∈ s, e i) = ∏ i ∈ s, q i ^ e i :=
    fun e s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s n ih =>
      have a := Polynomial.natDegree_pow_le_of_le (e i) (l1 i)
      have b := Polynomial.coeff_pow_of_natDegree_le (m := e i) (l1 i)
      rw [mul_one] at a b
      rw [Finset.prod_insert n, Finset.prod_insert n, Finset.sum_insert n]
      exact ⟨Polynomial.natDegree_mul_le_of_le a ih.1, by rw [Polynomial.coeff_mul_add_eq_of_natDegree_le a ih.1, b, w079641, ih.2]⟩
  have dg : ∀ β ∈ f.support, ∑ i ∈ β.support, β i ≤ δ := fun β m => (le_totalDegree m).trans h
  rw [← hL, aeval_def, eval₂_eq]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun β m => (Polynomial.natDegree_C_mul_le _ _).trans ((mon β _).1.trans (dg β m)), ?_⟩
  rw [Polynomial.finset_sum_coeff, homogeneousComponent_apply, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun β m => (Polynomial.coeff_C_mul _).trans ?_
  split_ifs with e
  · rw [aeval_monomial, ← show ∑ i ∈ β.support, β i = δ from e, (mon β _).2]
    rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((mon β _).1.trans_lt ((dg β m).lt_of_ne e)), mul_zero]

theorem w290733 {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (T : Set R[X]) {f : R[X]} (m : f ∈ Ideal.span T) (w097175 : f.Monic)
    (h : ∀ g, (∀ x ∈ T, g ∣ x) → IsUnit g) : ∃ d ≠ 0, Polynomial.C d ∈ Ideal.span T := by
  have inj := IsFractionRing.injective R (FractionRing R)
  obtain ⟨φ, hφ⟩ : ∃ φ : R[X] →+* (FractionRing R)[X], ∀ x, φ x = x.map (algebraMap _ _) := ⟨Polynomial.mapRingHom _, fun _ => rfl⟩
  have den : ∀ b, ∃ d ≠ (0 : R), ∃ x, φ x = φ (Polynomial.C d) * b := fun b => by
    induction b using Polynomial.induction_on' with
    | add a b u v =>
      obtain ⟨d, d0, x, u⟩ := u
      obtain ⟨e, e0, y, v⟩ := v
      exact ⟨d * e, mul_ne_zero d0 e0, Polynomial.C e * x + Polynomial.C d * y, by simp only [map_add, map_mul, u, v]; ring⟩
    | monomial n a =>
      obtain ⟨x, y, w253539, rfl⟩ := IsFractionRing.div_surjective (A := R) a
      have w223984 := nonZeroDivisors.ne_zero w253539
      exact ⟨y, w223984, Polynomial.monomial n x, by
        rw [hφ, hφ, Polynomial.map_C, Polynomial.C_mul_monomial, Polynomial.map_monomial, mul_div_cancel₀ _ ((map_ne_zero_iff _ inj).2 w223984)]⟩
  have key : ∀ b ∈ Ideal.span (φ '' T), ∃ d ≠ (0 : R), ∃ x ∈ Ideal.span T, φ x = φ (Polynomial.C d) * b := fun b m => by
    induction m using Submodule.span_induction with
    | mem b m => exact m.elim fun x u => ⟨1, one_ne_zero, x, Ideal.subset_span u.1, by simp [u.2]⟩
    | zero => exact ⟨1, one_ne_zero, 0, zero_mem _, by simp⟩
    | add a b _ _ u v =>
      obtain ⟨d, d0, x, p, u⟩ := u
      obtain ⟨e, e0, y, q, v⟩ := v
      exact ⟨d * e, mul_ne_zero d0 e0, Polynomial.C e * x + Polynomial.C d * y, add_mem (Ideal.mul_mem_left _ _ p) (Ideal.mul_mem_left _ _ q),
        by simp only [map_add, map_mul, u, v]; ring⟩
    | smul a b _ v =>
      obtain ⟨d, d0, x, u⟩ := den a
      obtain ⟨e, e0, y, q, v⟩ := v
      exact ⟨d * e, mul_ne_zero d0 e0, x * y, Ideal.mul_mem_left _ _ q, by simp only [map_mul, u, v, smul_eq_mul]; ring⟩
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (Ideal.span (φ '' T))).principal
  have w269440 : ∀ x ∈ Ideal.span T, g ∣ x.map (algebraMap _ _) := fun x m => Ideal.mem_span_singleton.1
    (hg.le (hφ x ▸ (Ideal.map_span φ T).le (Ideal.mem_map_of_mem φ m)))
  have w586492 : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 (ne_zero_of_dvd_ne_zero (w097175.map _).ne_zero (w269440 f m))
  obtain ⟨g', e⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd _ w097175 (w269440 f m)
  have m' : g'.Monic := Polynomial.monic_of_injective inj (by
    have := congrArg Polynomial.leadingCoeff e
    rwa [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, mul_eq_right₀ w586492] at this)
  have u : IsUnit g := e ▸ ((h g' fun x n => (Polynomial.map_dvd_map _ inj m').1 ((Dvd.intro _ e).trans (w269440 x (Ideal.subset_span n)))).map
    (Polynomial.mapRingHom _)).mul (Polynomial.isUnit_C.2 w586492.isUnit)
  obtain ⟨d, d0, x, p, v⟩ := key 1 (hg.ge (Ideal.mem_span_singleton.2 u.dvd))
  rw [mul_one, hφ, hφ] at v
  exact ⟨d, d0, Polynomial.map_injective _ inj v ▸ p⟩

theorem w388209 {A : Type} (s : Finset A) (r : A → k[X]) {δ : ℕ} (h : ∀ a, (r a).natDegree ≤ δ) {a₀ : A} (m : a₀ ∈ s) (n : (r a₀).coeff δ ≠ 0)
    (o : 1 ∈ Ideal.span (r '' s)) : ∃ B : A → k[X], (∀ a, (B a).natDegree ≤ δ) ∧ ∑ a ∈ s, B a * r a = 1 := by
  classical
  obtain ⟨B, e⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' _).1 o
  have w085608 : r a₀ ≠ 0 := fun z => n (by simp [z])
  have w457948 : ∀ a, (B a % r a₀).natDegree ≤ δ := fun a => (Polynomial.natDegree_le_natDegree (Polynomial.degree_mod_lt _ w085608).le).trans (h a₀)
  obtain ⟨Q, hQ⟩ : ∃ Q, ∑ a ∈ s, B a % r a₀ * r a + Q * r a₀ = 1 := ⟨∑ a ∈ s, B a / r a₀ * r a, by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← e]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_rhs => rw [← EuclideanDomain.mod_add_div (B a) (r a₀), smul_eq_mul]
    ring⟩
  have q : Q.natDegree ≤ δ := by
    by_cases z : Q = 0
    · simp [z]
    have u : (Q * r a₀).natDegree ≤ δ + δ := by
      rw [eq_sub_of_add_eq' hQ]
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ =>
        Polynomial.natDegree_mul_le_of_le (w457948 a) (h a)))
    have v := Polynomial.le_natDegree_of_ne_zero n
    rw [Polynomial.natDegree_mul z w085608] at u
    omega
  refine ⟨fun a => B a % r a₀ + if a = a₀ then Q else 0, fun a => (Polynomial.natDegree_add_le _ _).trans (max_le (w457948 a) ?_), ?_⟩
  · split_ifs
    exacts [q, by simp]
  · simpa only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', m, if_true] using hQ

def v156606 (q : ι → k) : MvPolynomial ι k →ₐ[k] (MvPolynomial ι k)[X] := aeval fun i => Polynomial.C (X i) + Polynomial.C (C (q i)) * Polynomial.X

def w603763 (q : ι → k) : (MvPolynomial ι k)[X] →+* (MvPolynomial ι k)[X] := Polynomial.eval₂RingHom (v156606 q).toRingHom Polynomial.X
theorem w645182 (q : ι → k) (a : MvPolynomial ι k) : w603763 q (Polynomial.C a) = v156606 q a := Polynomial.eval₂_C _ _
theorem w679965 (q : ι → k) : w603763 q Polynomial.X = Polynomial.X := Polynomial.eval₂_X _ _

theorem v037707 (q : ι → k) (x : MvPolynomial ι k) : w603763 (-q) (v156606 q x) = Polynomial.C x := by
  induction x using MvPolynomial.induction_on with
  | C a => simp [v156606, w645182]
  | add a b u v => simp only [map_add, u, v]
  | mul_X a i u =>
    rw [map_mul, map_mul, map_mul, u]
    simp [v156606, w645182, w679965]

theorem w073250 (q : ι → k) {T : Set (MvPolynomial ι k)} {f : MvPolynomial ι k} (m : f ∈ T) (w085608 : f ≠ 0) (h : ∀ g, (∀ x ∈ T, g ∣ x) → IsUnit g)
    (g : (MvPolynomial ι k)[X]) (w269440 : ∀ x ∈ v156606 q '' T, g ∣ x) : IsUnit g := by
  have d : ∀ x ∈ T, w603763 (-q) g ∣ Polynomial.C x := fun x n => v037707 q x ▸ map_dvd _ (w269440 _ ⟨x, n, rfl⟩)
  have e := Polynomial.eq_C_of_natDegree_le_zero ((Polynomial.natDegree_le_of_dvd (d f m) (Polynomial.C_ne_zero.2 w085608)).trans_eq (Polynomial.natDegree_C f))
  have u := h _ fun x n => ((Polynomial.C_dvd_iff_dvd_coeff _ _).1 (e.symm.dvd.trans (d x n)) 0).trans Polynomial.coeff_C_zero.dvd
  have i : (w603763 (- -q)).comp (w603763 (-q)) = RingHom.id _ := Polynomial.ringHom_ext
    (fun a => by rw [RingHom.comp_apply, w645182, v037707, RingHom.id_apply]) (by rw [RingHom.comp_apply, w679965, w679965, RingHom.id_apply])
  have v := (Polynomial.isUnit_C.2 u).map (w603763 (- -q))
  rwa [← e, ← RingHom.comp_apply, i] at v

theorem spec (p q : ι → k) (x : MvPolynomial ι k) : Polynomial.mapRingHom (eval p) (v156606 q x) =
    aeval (fun i => Polynomial.C (p i) + Polynomial.C (q i) * Polynomial.X) x := by
  induction x using MvPolynomial.induction_on with
  | C a => simp [v156606]
  | add a b u v => simp only [map_add, u, v]
  | mul_X a i u =>
    rw [map_mul, map_mul, map_mul, u]
    simp [v156606]

theorem v749107 [Infinite k] {f : MvPolynomial ι k} (h : f ≠ 0) : ∃ x, eval x f ≠ 0 :=
  not_forall.1 fun z => h (MvPolynomial.funext fun x => (z x).trans (map_zero _).symm)

theorem v532100 [Infinite k] {T : Set (MvPolynomial ι k)} {f : MvPolynomial ι k} (m : f ∈ T) (w085608 : f ≠ 0) (h : ∀ g, (∀ x ∈ T, g ∣ x) → IsUnit g) :
    ∃ p q : ι → k, (aeval (fun i => Polynomial.C (p i) + Polynomial.C (q i) * Polynomial.X) f).coeff f.totalDegree ≠ 0 ∧
      1 ∈ Ideal.span ((aeval fun i => Polynomial.C (p i) + Polynomial.C (q i) * Polynomial.X) '' T) := by
  obtain ⟨β, b, e⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.2 w085608) fun s => s.sum fun _ e => e
  obtain ⟨q, hq⟩ := v749107 (f := homogeneousComponent f.totalDegree f) fun z => mem_support_iff.1 b (by
    have := congrArg (·.coeff β) z
    rwa [coeff_homogeneousComponent, if_pos (show β.degree = f.totalDegree from e.symm)] at this)
  obtain ⟨t1, t2⟩ := top (S := MvPolynomial ι k) X (fun i => C (q i)) (le_refl f.totalDegree)
  have w823203 : (v156606 q f).coeff f.totalDegree = C (eval q (homogeneousComponent f.totalDegree f)) :=
    t2.trans (comp_aeval_apply q (Algebra.ofId k (MvPolynomial ι k)) _).symm
  obtain ⟨d, d0, hd⟩ := w290733 (v156606 q '' T) (Ideal.mul_mem_left _ (Polynomial.C (C (eval q (homogeneousComponent f.totalDegree f))⁻¹))
    (Ideal.subset_span ⟨f, m, rfl⟩)) (Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ ((Polynomial.natDegree_C_mul_le _ _).trans t1)
      (by rw [Polynomial.coeff_C_mul, w823203, ← map_mul, inv_mul_cancel₀ hq, map_one])) (w073250 q m w085608 h)
  obtain ⟨p, hp⟩ := v749107 d0
  refine ⟨p, q, (top p q le_rfl).2.trans_ne hq, ?_⟩
  have u := Ideal.mem_map_of_mem (Polynomial.mapRingHom (eval p)) hd
  rw [Ideal.map_span, Set.image_image, funext (spec p q), Polynomial.coe_mapRingHom, Polynomial.map_C] at u
  exact (Ideal.eq_top_iff_one _).1 (Ideal.eq_top_of_isUnit_mem _ u (Polynomial.isUnit_C.2 hp.isUnit))

theorem v791575 (p q : ι → k) {g h : MvPolynomial ι k} {δ : ℕ} (d : (g * h).totalDegree ≤ δ)
    (n : (aeval (fun i => Polynomial.C (p i) + Polynomial.C (q i) * Polynomial.X) (g * h)).coeff δ ≠ 0)
    (u : aeval (fun i => Polynomial.C (p i) + Polynomial.C (q i) * Polynomial.X) g ∣ 1) : IsUnit g := by
  have z : g * h ≠ 0 := fun z => n (by simp [z])
  have a := Polynomial.le_natDegree_of_ne_zero n
  rw [map_mul] at a
  have b := a.trans (Polynomial.natDegree_mul_le_of_le (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one u)).le (top p q (le_refl h.totalDegree)).1)
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)] at d
  have e := totalDegree_eq_zero_iff_eq_C.1 (show g.totalDegree = 0 by omega)
  exact e ▸ (Ne.isUnit fun c => left_ne_zero_of_mul z (by rw [e, c, map_zero])).map C

end w258468.w008528.w670450
