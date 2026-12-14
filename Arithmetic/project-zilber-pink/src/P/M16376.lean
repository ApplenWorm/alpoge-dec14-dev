import P.M03678

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w873567.G
open MvPolynomial Finset IsLocalRing

theorem w402793 {E : Type} [Field E] [CharZero E] (D : Derivation ℤ E E) : ∃ T : ℕ → E →+ E, T 0 = .id E ∧
    (∀ m f, m.factorial * T m f = D^[m] f) ∧ ∀ m f g, T m (f * g) = ∑ p ∈ HasAntidiagonal.antidiagonal m, T p.1 f * T p.2 g := by
  obtain ⟨T, t0, t1⟩ : ∃ T : ℕ → E →+ E, T 0 = .id E ∧ ∀ m f, D (T m f) = (m + 1 : ℕ) * T (m + 1) f :=
    ⟨fun m => m.rec (.id E) fun m t => (AddMonoidHom.mulLeft ((m + 1 : ℕ) : E)⁻¹).comp (D.toLinearMap.toAddMonoidHom.comp t), rfl,
      fun m f => (mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 m.succ_ne_zero) _).symm⟩
  refine ⟨T, t0, fun m f => ?_, fun m f g => ?_⟩ <;> induction m with
  | zero => simp [t0]
  | succ m ih => ?_
  · rw [Function.iterate_succ_apply', ← ih, Derivation.leibniz, D.map_natCast, t1, Nat.factorial_succ]; simp; ring
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 m.succ_ne_zero : ((m + 1 : ℕ) : E) ≠ 0) ?_
  rw [← t1, ih, map_sum, mul_sum, sum_congr rfl fun p (h : p ∈ HasAntidiagonal.antidiagonal (m + 1)) => show _ =
    p.1 * T p.1 f * T p.2 g + T p.1 f * (p.2 * T p.2 g) by rw [← mem_antidiagonal.1 h, Nat.cast_add]; ring, sum_add_distrib,
    Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ']
  simp only [Derivation.leibniz, t1, smul_eq_mul, sum_add_distrib, Nat.cast_zero, zero_mul, mul_zero, zero_add]
  exact (add_comm _ _).trans (congrArg (· + _) (sum_congr rfl fun _ _ => mul_comm _ _))
theorem w395860 {σ E : Type} [Fintype σ] [DecidableEq σ] [Field E] (D : σ → Derivation ℤ E E) (B : Set E) (c : E)
    (cm : ∀ i j u, D i (D j u) = D j (D i u)) (hc : ∀ i, D i c = 0)
    (h : ∀ i m, ∀ f ∈ B, ∃ b ∈ B, m.factorial * b = c ^ (2 * m) * (D i)^[m] f) {f : E} (hf : f ∈ B) (l : List σ) :
    ∃ b ∈ B, v761038 l * b = c ^ (2 * l.length) * l.foldr (D ·) f := by
  have k : ∀ i (a : E) m u, D i a = 0 → (D i)^[m] (a * u) = a * (D i)^[m] u := fun i a m u z => by
    induction m with
    | zero => rfl
    | succ m ih => simp [Function.iterate_succ_apply', ih, z]
  haveI : LeftCommutative fun i => (D i : E → E) := ⟨cm⟩
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  subst hn
  cases hl : l with
  | nil => exact ⟨f, hf, by simp [v761038]⟩
  | cons i t =>
    rw [← hl]
    have p := List.filter_append_perm (· == i) l
    rw [List.filter_beq] at p
    have le := p.length_eq
    rw [List.length_append, List.length_replicate] at le
    obtain ⟨b, w747348, w583709⟩ := ih _ (by have : 0 < l.count i := by simp [hl]
                                             omega) (l.filter (!· == i)) rfl
    obtain ⟨a, a1, a2⟩ := h i (l.count i) b w747348
    have r : ∀ m u, (List.replicate m i).foldr (D ·) u = (D i)^[m] u := fun m u => by
      induction m with
      | zero => rfl
      | succ m ih => rw [List.replicate_succ, List.foldr_cons, ih, Function.iterate_succ_apply']
    have e : v761038 l = v761038 (l.filter (!· == i)) * (l.count i).factorial := by
      rw [v761038, v761038, Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i,
        List.count_eq_zero_of_not_mem (l := l.filter _) (by simp), Nat.factorial_zero, one_mul, mul_comm]
      exact congrArg (· * _) (prod_congr rfl fun j hj => by rw [List.count_filter (by simpa using hj)])
    refine ⟨a, a1, ?_⟩
    rw [← p.foldr_eq, List.foldr_append, r, e, Nat.cast_mul, mul_assoc, a2, mul_left_comm, ← k _ _ _ _ (by simp), w583709,
      k _ _ _ _ (by simp [Derivation.leibniz_pow, hc]), ← le]
    ring
variable {k σ F : Type} [Field k] (V : ValuationSubring k)
theorem v447657 [CharZero k] [Algebra.IsAlgebraic ℤ k] {π a : V} (u : ¬ IsUnit π) (a0 : a ≠ 0) : ∃ n, a ∣ π ^ n := by
  have al : ∀ a : V, IsAlgebraic ℤ a := fun a => (isAlgebraic_algebraMap_iff (A := k) Subtype.val_injective).1
    (Algebra.IsAlgebraic.isAlgebraic _)
  obtain rfl | w837908 := eq_or_ne π 0
  · exact ⟨1, by simp⟩
  obtain ⟨q, hq⟩ := CharP.exists (ResidueField V)
  have un : ∀ n : ℤ, IsUnit (n : V) ↔ ¬ (q : ℤ) ∣ n := fun n => by
    rw [← residue_ne_zero_iff_isUnit, map_intCast, Ne, CharP.intCast_eq_zero_iff _ q]
  haveI : Fact q.Prime := ⟨(CharP.char_is_prime_or_zero (ResidueField V) q).resolve_right fun z => by
    obtain ⟨m, m0, d⟩ := (al π).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero w837908)
    exact u (isUnit_of_dvd_unit d ((un m).2 (by simpa [z] using m0)))⟩
  have w837989 : Prime (q : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  obtain ⟨m, m0, d⟩ := (al a).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero a0)
  obtain ⟨n, m', m1, rfl⟩ := WfDvdMonoid.max_power_factor m0 w837989.irreducible
  obtain ⟨f, w085608, hf⟩ := al π
  obtain ⟨e, f, f1, rfl⟩ := WfDvdMonoid.max_power_factor w085608 (Polynomial.prime_C_iff.2 w837989).irreducible
  have z : ∀ g : Polynomial ℤ, g.map (Int.castRingHom (ZMod q)) = 0 ↔ Polynomial.C (q : ℤ) ∣ g := fun g => by
    simp [Polynomial.C_dvd_iff_dvd_coeff, Polynomial.ext_iff, ZMod.intCast_zmod_eq_zero_iff_dvd, -map_natCast, -eq_intCast]
  obtain ⟨i, g, g1, g2⟩ := WfDvdMonoid.max_power_factor (mt (z f).1 f1) Polynomial.irreducible_X
  obtain ⟨g, rfl⟩ := Polynomial.map_surjective _ (ZMod.ringHom_surjective (Int.castRingHom (ZMod q))) g
  have d1 := _root_.map_dvd (Polynomial.aeval π) ((z (Polynomial.X ^ i * g - f)).1 (by simp [g2]))
  have c : (q : V) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero
  rw [map_mul, map_pow, Polynomial.aeval_C, mul_eq_zero_iff_left (pow_ne_zero _ (by simpa using c))] at hf
  have w884060 : IsUnit (Polynomial.aeval π g) := by
    rw [← g.X_mul_divX_add, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, ← residue_ne_zero_iff_isUnit, map_add, map_mul,
      (residue_eq_zero_iff _).2 u, zero_mul, zero_add, residue_ne_zero_iff_isUnit]
    exact (un _).2 fun d => g1 (Polynomial.X_dvd_iff.2 ((Polynomial.coeff_map _ _).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 d)))
  rw [map_sub, hf, sub_zero, map_mul, w884060.dvd_mul_right, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at d1
  rw [map_mul, IsUnit.dvd_mul_right (show IsUnit (algebraMap ℤ V m') from (un _).2 m1), map_pow] at d
  exact ⟨i * n, d.trans (pow_mul π i n ▸ pow_dvd_pow_of_dvd d1 n)⟩
theorem norm {p : MvPolynomial σ k} (h : p ≠ 0) : ∃ c ≠ 0, ∃ q, map (residue V) q ≠ 0 ∧ p = C c * map V.subtype q := by
  obtain ⟨μ, m1, w066881⟩ := p.support.exists_max_image (fun μ => V.valuation (p.coeff μ)) (support_nonempty.2 h)
  have c0 := mem_support_iff.1 m1
  obtain ⟨q, hq⟩ : C (p.coeff μ)⁻¹ * p ∈ Set.range (map V.subtype) := mem_range_map_iff_coeffs_subset.2 fun a ha => by
    obtain ⟨α, a1, rfl⟩ := mem_coeffs_iff.1 ha
    rw [mem_support_iff, coeff_C_mul] at a1
    exact ⟨⟨(p.coeff μ)⁻¹ * p.coeff α, (V.valuation_le_one_iff _).1 (by
      rw [map_mul, map_inv₀]
      exact inv_mul_le_one_of_le₀ (w066881 α (mem_support_iff.2 (right_ne_zero_of_mul a1))) zero_le)⟩, (coeff_C_mul _ _ _).symm⟩
  refine ⟨_, c0, q, fun z => ?_, by rw [hq, ← mul_assoc, ← C_mul, mul_inv_cancel₀ c0, C_1, one_mul]⟩
  have : q.coeff μ = 1 := Subtype.ext ((coeff_map V.subtype q μ).symm.trans (by rw [hq, coeff_C_mul, inv_mul_cancel₀ c0]; rfl))
  exact one_ne_zero ((map_one (residue V)).symm.trans (this ▸ (coeff_map _ q μ).symm.trans (congrArg (·.coeff μ) z)))
variable [Field F] [Algebra (MvPolynomial σ k) F] [IsFractionRing (MvPolynomial σ k) F]
local notation "ι" => algebraMap (MvPolynomial σ k) F
theorem w290733 : ∃ A : ValuationSubring F, (∀ p, ι p ∈ A ↔ ∀ μ, p.coeff μ ∈ V) ∧ ∀ a ∈ A, a ≠ 0 → ∃ (c : V) (p q : _),
    a * ι (map V.subtype q) = ι (C c.1) * ι (map V.subtype p) ∧ ∀ r ∈ [p, q], ∃ b ∈ A, b * ι (map V.subtype r) = 1 := by
  have inj := IsFractionRing.injective (MvPolynomial σ k) F
  obtain ⟨g, hg⟩ : ∃ g : MvPolynomial σ V →+* F, ∀ q, ι (map V.subtype q) = g q := ⟨(ι).comp (map V.subtype), fun _ => rfl⟩
  have gi : Function.Injective g := funext hg ▸ inj.comp (map_injective _ Subtype.val_injective)
  have gc : ∀ c : V, ι (C c.1) = g (C c) := fun c => by rw [← hg, map_C]; rfl
  have w586492 : ∀ q, map (residue V) q ≠ 0 → g q ≠ 0 := fun q h => (map_ne_zero_iff _ gi).2 fun z => h (by rw [z, map_zero])
  let S : Subring F :=
    { carrier := {a | ∃ p q, map (residue V) q ≠ 0 ∧ a * g q = g p}
      one_mem' := ⟨1, 1, by simp, by simp⟩
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      mul_mem' := fun ⟨p, q, a, b⟩ ⟨p', q', a', b'⟩ => ⟨p * p', q * q', by simp [a, a'], by rw [map_mul, map_mul, ← b, ← b']; ring⟩
      add_mem' := fun ⟨p, q, a, b⟩ ⟨p', q', a', b'⟩ => ⟨p * q' + p' * q, q * q', by simp [a, a'], by
        simp only [map_mul, map_add, ← b, ← b']; ring⟩
      neg_mem' := fun ⟨p, q, a, b⟩ => ⟨-p, q, a, by rw [map_neg, ← b, neg_mul]⟩ }
  have dec : ∀ a ≠ 0, ∃ c ≠ 0, ∃ p q, map (residue V) p ≠ 0 ∧ map (residue V) q ≠ 0 ∧ a * g q = ι (C c) * g p := fun a a0 => by
    obtain ⟨p, q, q0, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ k) a
    obtain ⟨c, c0, p, p1, rfl⟩ := norm V (p := p) fun z => a0 (by simp [z])
    obtain ⟨c', c1, q, w087246, rfl⟩ := norm V (nonZeroDivisors.ne_zero q0)
    refine ⟨c / c', div_ne_zero c0 c1, p, q, p1, w087246, ?_⟩
    rw [map_mul, map_mul, hg, hg, show ι (C (c / c')) = _ from map_div₀ ((ι).comp C) c c', mul_div_mul_comm, mul_assoc,
      div_mul_cancel₀ _ (w586492 q w087246)]; rfl
  have w136914 : ∀ c ≠ 0, ι (C c⁻¹) * ι (C c) = 1 := fun c c0 => by rw [← map_mul, ← C_mul, inv_mul_cancel₀ c0, C_1, map_one]
  have back : ∀ c p, map (residue V) p ≠ 0 → ι (C c) * g p ∈ S → c ∈ V := fun c p h ⟨p', q, a, b⟩ => by_contra fun n => by
    have c0 : c ≠ 0 := fun z => n (z ▸ zero_mem V)
    have e : p * q = C ⟨c⁻¹, (V.mem_or_inv_mem c).resolve_left n⟩ * p' := gi (by
      rw [map_mul, map_mul, ← b, ← gc, ← mul_assoc, ← mul_assoc, w136914 c c0, one_mul])
    refine mul_ne_zero h a ?_
    rw [← map_mul, e, map_mul, map_C, (residue_eq_zero_iff _).2, C_0, zero_mul]
    exact fun u => u.exists_right_inv.elim fun d hd => n (((inv_mul_eq_one₀ c0).1 (congrArg Subtype.val hd)).symm ▸ d.2)
  refine ⟨.ofSubring S fun a => ?_, fun p => ⟨fun h μ => ?_, fun h => ?_⟩, fun a h a0 => ?_⟩
  · obtain rfl | a0 := eq_or_ne a 0
    · exact .inl (zero_mem S)
    obtain ⟨c, c0, p, q, p1, w087246, e⟩ := dec a a0
    exact (V.mem_or_inv_mem c).imp (fun h => ⟨C ⟨c, h⟩ * p, q, w087246, by rw [e, map_mul, ← gc]⟩) fun h => ⟨C ⟨_, h⟩ * q, p, p1, by
      rw [map_mul, ← gc, inv_mul_eq_iff_eq_mul₀ a0, mul_left_comm, e, ← mul_assoc, w136914 c c0, one_mul]⟩
  · obtain rfl | p0 := eq_or_ne p 0
    · exact zero_mem V
    obtain ⟨c, -, q, w087246, rfl⟩ := norm V p0
    rw [coeff_C_mul, coeff_map]
    exact mul_mem (back c q w087246 (by rwa [map_mul, hg] at h)) (q.coeff μ).2
  · obtain ⟨q, rfl⟩ : p ∈ Set.range (map V.subtype) := mem_range_map_iff_coeffs_subset.2 fun a ha => by
      obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 ha
      exact ⟨⟨_, h α⟩, rfl⟩
    exact ⟨q, 1, by simp, by rw [hg, map_one, mul_one]⟩
  obtain ⟨c, -, p, q, p1, w087246, e⟩ := dec a a0
  have u : ∀ r, map (residue V) r ≠ 0 → ∃ b ∈ S, b * ι (map V.subtype r) = 1 := fun r h =>
    ⟨(g r)⁻¹, ⟨1, r, h, by rw [map_one, inv_mul_cancel₀ (w586492 r h)]⟩, by rw [hg, inv_mul_cancel₀ (w586492 r h)]⟩
  exact ⟨⟨c, back c p p1 (e ▸ S.mul_mem h ⟨q, 1, by simp, by simp⟩)⟩, p, q, by rwa [hg, hg],
    List.forall_mem_cons.2 ⟨u p p1, List.forall_mem_singleton.2 (u q w087246)⟩⟩
variable {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] [CharZero k] [Algebra.IsAlgebraic ℤ k]
  [Fintype σ] [DecidableEq σ] {j : MvPolynomial σ k →+* E} {D : σ → Derivation ℤ E E}
theorem v122109 (w401429 : w192501) (hj : ∀ p, j p = algebraMap F E (ι p)) (hD : ∀ i p, D i (j p) = j (pderiv i p)) {π : k} (w553975 : π ∈ V)
    (w358770 : π⁻¹ ∉ V) : ∃ A : ValuationSubring F, (∀ p, ι p ∈ A ↔ ∀ μ, p.coeff μ ∈ V) ∧ ∀ i m, ∀ f ∈ integralClosure A E,
      ∃ b ∈ integralClosure A E, m.factorial * b = (Module.finrank F E * j (C π) ^ 3) ^ (2 * m) * (D i)^[m] f := by
  haveI : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial σ k) F)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  obtain ⟨A, a1, a2⟩ := w290733 (F := F) (σ := σ) V
  refine ⟨A, a1, fun i m f hf => ?_⟩
  have w837908 : π ≠ 0 := fun z => w358770 (by simp [z])
  have w929975 : ∀ c, ι (C c) ∈ A ↔ c ∈ V := fun c => (a1 _).trans ⟨fun h => by simpa using h 0, fun h μ => by
    rw [coeff_C]; split_ifs; exacts [h, zero_mem V]⟩
  have w129223 : ∀ q, ι (map V.subtype q) ∈ A := fun q => (a1 _).2 fun μ => coeff_map V.subtype q μ ▸ (q.coeff μ).2
  have w453553 : ∀ a ∈ A, algebraMap F E a ∈ integralClosure A E := fun a h => (integralClosure A E).algebraMap_mem ⟨a, h⟩
  obtain ⟨T, t0, t1, t2⟩ := w402793 (D i)
  have lin : ∀ q : MvPolynomial σ V, pderiv i (pderiv i q) = 0 → ∀ m, T m (j (map V.subtype q)) ∈ integralClosure A E :=
    fun q z m => match m with
    | 0 => by rw [t0, hj]; exact w453553 _ (w129223 q)
    | 1 => by
      have := t1 1 (j (map V.subtype q))
      rw [Nat.factorial_one, Nat.cast_one, one_mul, Function.iterate_one, hD, pderiv_map] at this
      rw [this, hj]; exact w453553 _ (w129223 _)
    | m + 2 => by
      have := t1 (m + 2) (j (map V.subtype q))
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hD, hD, pderiv_map, pderiv_map, z, map_zero, map_zero,
        Function.iterate_fixed (map_zero _), mul_eq_zero_iff_left (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))] at this
      rw [this]; exact zero_mem _
  have w455305 : ∀ (q : MvPolynomial σ V) m, T m (j (map V.subtype q)) ∈ integralClosure A E := fun q => by
    induction q using MvPolynomial.induction_on with
    | C c => exact lin _ (by simp)
    | add p q hp hq => exact fun m => by simpa only [map_add] using add_mem (hp m) (hq m)
    | mul_X p l hp =>
      intro m
      rw [map_mul, map_mul, t2]
      exact sum_mem fun _ _ => mul_mem (hp _) (lin _ (by rw [pderiv_X, Pi.single_apply]; split_ifs <;> simp) _)
  refine ⟨_, w401429 F E A ⟨_, (w929975 π).2 w553975⟩ T (fun u => u.exists_right_inv.elim fun b e => w358770 ((w929975 _).1 ?_)) (fun a a0 => ?_)
    (fun z => (_root_.map_ne_zero ((ι).comp C)).2 w837908 (congrArg Subtype.val z)) t0 t2 (fun m a => ?_) m f hf,
    by rw [mul_left_comm, t1, hj]⟩
  · exact ((eq_inv_of_mul_eq_one_right (congrArg Subtype.val e)).trans (map_inv₀ ((ι).comp C) π).symm : _ = ι (C π⁻¹)) ▸ b.2
  · have n : a.1 ≠ 0 := fun z => a0 (Subtype.ext z)
    obtain ⟨c, p, q, e, u⟩ := a2 a a.2 n
    obtain ⟨b, w747348, w583709⟩ := u p (by simp)
    obtain ⟨b', -, w462446⟩ := u q (by simp)
    obtain ⟨N, w, hw⟩ := v447657 V (π := ⟨π, w553975⟩) (a := c) (fun u => u.exists_right_inv.elim fun b e => w358770
      ((eq_inv_of_mul_eq_one_right (congrArg Subtype.val e) : b.1 = π⁻¹) ▸ b.2)) fun z =>
        mul_ne_zero n (right_ne_zero_of_mul_eq_one w462446) (by simp [e, z])
    refine ⟨N, ⟨_, mul_mem (mul_mem (w129223 q) w747348) ((w929975 w).2 w.2)⟩, Subtype.ext ?_⟩
    change ι (C π) ^ N = a * (_ * _ * _)
    rw [← map_pow, ← map_pow, show π ^ N = c * w from congrArg Subtype.val hw, map_mul, map_mul]
    linear_combination (-b * ι (C w.1)) * e - ι (C c.1) * ι (C w.1) * w583709
  obtain z | n := eq_or_ne a.1 0
  · rw [z, map_zero, map_zero]; exact isIntegral_zero
  obtain ⟨c, p, q, e, u⟩ := a2 a a.2 n
  obtain ⟨b, w747348, w583709⟩ := u q (by simp)
  replace e : algebraMap F E a * j (map V.subtype q) = j (map V.subtype (C c * p)) := by
    rw [hj, hj, ← map_mul, e, map_mul (MvPolynomial.map _), map_C, map_mul (ι)]; rfl
  replace w583709 : j (map V.subtype q) * algebraMap F E b = 1 := by rw [hj, ← map_mul, mul_comm, w583709, map_one]
  change _ ∈ integralClosure A E
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  cases m with
  | zero => rw [t0]; exact w453553 _ a.2
  | succ m =>
    have := w455305 (C c * p) (m + 1)
    rw [← e, t2, Nat.sum_antidiagonal_succ', add_mem_cancel_right (sum_mem fun r h => mul_mem
      (ih _ (Nat.lt_succ_of_le (Nat.le.intro (mem_antidiagonal.1 h)))) (w455305 q _)), t0] at this
    simpa [mul_assoc, w583709] using mul_mem this (w453553 b w747348)
theorem v044035 (w401429 : w192501) [IsAlgClosed k] {Z : Type} [CommRing Z] (i₀ : Z →+* k) (w512847 : ∀ c, IsIntegral ℤ c ↔ c ∈ Set.range i₀)
    (hj : ∀ p, j p = algebraMap F E (ι p)) (hD : ∀ i p, D i (j p) = j (pderiv i p)) (f y : E) (l : List σ) (p : MvPolynomial σ Z)
    (hf : (j.comp (map i₀)).IsIntegralElem f)
    (e : v761038 l * y = j (map i₀ p) * Module.finrank F E ^ (2 * l.length) * l.foldr (D ·) f) (hy : j.IsIntegralElem y) :
    (j.comp (map i₀)).IsIntegralElem y := by
  haveI : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial σ k) F)
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  letI := j.toAlgebra
  haveI : IsScalarTower (MvPolynomial σ k) F E := .of_algebraMap_eq hj
  haveI : FaithfulSMul (MvPolynomial σ k) E := .trans _ F _
  have cm : ∀ i i' u, D i (D i' u) = D i' (D i u) := fun i i' u => by
    obtain ⟨P, p0, p1⟩ := (IsFractionRing.isAlgebraic_iff (MvPolynomial σ k) F E).2 (IsAlgebraic.of_finite F u)
    refine sub_eq_zero.1 (A.v584265 j (FaithfulSMul.algebraMap_injective _ E) ⁅D i, D i'⁆ (fun a => ?_) P p0 p1)
    rw [Derivation.commutator_apply, hD, hD, hD, hD, ← map_sub, ← Derivation.commutator_apply, derivation_ext (D₂ := 0)
      (D₁ := ⁅pderiv i, pderiv i'⁆) fun l => by simp [Derivation.commutator_apply, Pi.single_apply, apply_ite (pderiv _)]]
    exact map_zero j
  obtain ⟨Q, w087246, -, w105579⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts (f := map i₀) _).2
    fun t => mem_range_map_iff_coeffs_subset.2 fun c hc => (w512847 c).1 (by_contra fun n => by
      obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 hc
      obtain ⟨V, v1, v2⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure ℤ k).toSubring) n
      obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (((minpoly (MvPolynomial σ k) y).coeff t).coeff μ)⁻¹
        (3 * (2 * l.length) * ((minpoly F y).natDegree - t)).succ_pos
      have w358770 : π⁻¹ ∉ V := fun h => v2 (by rw [← inv_eq_iff_eq_inv.2 hπ, ← inv_pow]; exact pow_mem h _)
      have w837908 : π ≠ 0 := fun z => w358770 (by simp [z])
      obtain ⟨A, a1, a2⟩ := v122109 V w401429 hj hD ((V.mem_or_inv_mem π).resolve_right w358770) w358770
      have w470140 : ∀ p, ι (map i₀ p) ∈ A := fun p => (a1 _).2 fun μ => coeff_map i₀ p μ ▸ v1 ((w512847 _).2 ⟨_, rfl⟩)
      obtain ⟨b, w747348, w583709⟩ := w395860 D (integralClosure A E) _ cm (fun i => by simp [Derivation.leibniz_pow, hD]) a2 (f := f)
        (hf.elim fun P h => ⟨P.map (((ι).comp (map i₀)).codRestrict A w470140), h.1.map _, by
          rw [Polynomial.eval₂_map, ← h.2]; congr 1; exact RingHom.ext fun a => (hj _).symm⟩) l
      have w674330 : IsIntegral A (ι (C π) ^ (3 * (2 * l.length)) • y) := by
        convert (isIntegral_algebraMap (x := (⟨_, w470140 p⟩ : A))).mul w747348 using 1
        refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _) : (v761038 l : E) ≠ 0) ?_
        rw [Algebra.smul_def, map_pow, ← hj, mul_left_comm, e, mul_left_comm (v761038 l : E), w583709,
          show algebraMap A E ⟨_, w470140 p⟩ = _ from (hj _).symm]
        ring
      have := congrArg (·.coeff t) ((IsIntegrallyClosed.minpoly_smul (pow_ne_zero _ (show ι (C π) ≠ 0 from
        (_root_.map_ne_zero ((ι).comp C)).2 w837908)) (IsIntegral.of_finite F y)).symm.trans
        (minpoly.isIntegrallyClosed_eq_field_fractions' F w674330))
      simp only [Polynomial.coeff_scaleRoots, Polynomial.coeff_map] at this
      rw [← pow_mul, congrArg (·.coeff t) (minpoly.isIntegrallyClosed_eq_field_fractions' F hy), Polynomial.coeff_map, ← map_pow,
        ← map_pow, ← map_mul, mul_comm] at this
      have := (a1 _).1 (by rw [this]; exact Subtype.property _) μ
      rw [coeff_C_mul, ← inv_eq_iff_eq_inv.2 hπ, pow_succ', mul_inv_rev, mul_inv_cancel_left₀ (pow_ne_zero _ w837908)] at this
      exact w358770 this)) (minpoly.monic hy)
  exact ⟨Q, w105579, by rw [← Polynomial.eval₂_map, w087246]; exact minpoly.aeval _ y⟩

theorem w571549 : w962709 := fun w401429 σ F E _ _ _ _ a b _ _ _ j i₀ D hj hi hD => by
  haveI : IsAlgClosed w810138.F.w340002 := (algebraicClosure.isAlgClosure ℚ ℂ).1
  letI : Algebra (MvPolynomial σ w810138.F.w340002) F := a
  haveI : IsFractionRing (MvPolynomial σ w810138.F.w340002) F := b
  haveI : Algebra.IsAlgebraic ℤ w810138.F.w340002 := inferInstanceAs (Algebra.IsAlgebraic ℤ v005914)
  exact v044035 (k := w810138.F.w340002) w401429 i₀ (fun c => (isIntegral_algHom_iff w810138.F.w340002.subtype.toIntAlgHom Subtype.val_injective).symm.trans
    ⟨fun h => ⟨⟨c, h⟩, Subtype.ext (hi _)⟩, fun ⟨z, h⟩ => h ▸ (show IsIntegral ℤ (i₀ z : ℂ) from hi z ▸ z.2)⟩) hj hD

end w581521.w873567.G
