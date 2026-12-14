import P.M93073

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
namespace w581521.w245920.v413950
open MvPolynomial Function Set

theorem v108557 {S : Type} [CommRing S] {A B : Subring S} (le : A ≤ B) (h : Sˣ) (m : h.1 ∈ A) (m' : h⁻¹.1 ∈ B)
    (key : ∀ s ∈ B, ∃ n, s * h.1 ^ n ∈ A) (e : B.subtype.Etale) : A.subtype.Etale := by
  letI : Algebra A B := (Subring.inclusion le).toAlgebra
  haveI : IsLocalization.Away (⟨h.1, m⟩ : A) B := IsLocalization.Away.mk _
    (IsUnit.of_mul_eq_one ⟨h⁻¹.1, m'⟩ (Subtype.ext h.mul_inv))
    (fun s => (key s s.2).imp fun n a => ⟨⟨_, a⟩, Subtype.ext (by simp [RingHom.algebraMap_toAlgebra])⟩)
    fun a b e => ⟨0, by rw [Subring.inclusion_injective le e]⟩
  haveI := Algebra.Etale.of_isLocalizationAway (A := B) (⟨h.1, m⟩ : A)
  haveI : Algebra.Etale B S := e
  haveI : IsScalarTower A B S := .of_algebraMap_eq fun _ => rfl
  exact Algebra.Etale.comp A B S
theorem w533269 {σ S : Type} [CommRing S] {x : σ → S} (e : ∃ h : Sˣ, h.1 ∈ Subring.closure (range x) ∧
    (Subring.closure (insert h⁻¹.1 (range x))).subtype.Etale) : (Subring.closure (range x)).subtype.Etale := by
  obtain ⟨h, m, e⟩ := e
  refine v108557 (Subring.closure_mono (subset_insert _ _)) h m (Subring.subset_closure (mem_insert _ _)) (fun s hs => ?_) e
  induction hs using Subring.closure_induction with
  | mem s hs =>
    rcases hs with rfl | hs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simpa using Subring.subset_closure hs⟩
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨0, by simp⟩
  | add s t _ _ a b =>
    obtain ⟨n, a⟩ := a; obtain ⟨k, b⟩ := b
    exact ⟨n + k, by convert add_mem (mul_mem a (pow_mem m k)) (mul_mem b (pow_mem m n)) using 1; ring⟩
  | neg s _ a => exact a.imp fun n a => by simpa using a
  | mul s t _ _ a b =>
    obtain ⟨n, a⟩ := a; obtain ⟨k, b⟩ := b
    exact ⟨n + k, by convert mul_mem a b using 1; ring⟩
theorem w993818 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {f : R →+* S} {g : S →+* T} (a : f.Etale) (b : g.Etale) :
    (g.comp f).Etale := by
  algebraize [f, g, g.comp f]
  exact Algebra.Etale.comp R S T
theorem w420786 {σ S S' : Type} [CommRing S] [CommRing S'] {x : σ → S} (η : S →+* S')
    (e : (Subring.closure (range x)).subtype.Etale) (e' : (Subring.closure (range fun j => η (x j))).subtype.Etale)
    (k : ∀ P : MvPolynomial σ ℤ, η (aeval x P) = 0 → aeval x P = 0) : η.Etale := by
  set A := Subring.closure (range x)
  have m : A.map η = Subring.closure (range fun j => η (x j)) := by rw [RingHom.map_closure, ← range_comp]; rfl
  rw [← m] at e'
  have le : A ≤ (aeval (R := ℤ) x).toRingHom.range := Subring.closure_le.2 (range_subset_iff.2 fun j => ⟨X j, by simp⟩)
  let ρ : A →+* A.map η := (η.comp A.subtype).codRestrict _ fun a => ⟨a, a.2, rfl⟩
  have b : Bijective ρ := ⟨(injective_iff_map_eq_zero _).2 fun a h => by
    obtain ⟨P, hP⟩ := le a.2
    exact Subtype.ext (hP.symm.trans (k P ((congrArg η hP).trans (congrArg Subtype.val h)))),
    fun ⟨_, a, h, rfl⟩ => ⟨⟨a, h⟩, rfl⟩⟩
  have c := w993818 (RingHom.Etale.of_bijective b) e'
  haveI : Algebra.Etale A S := e
  letI := η.toAlgebra
  letI := (η.comp A.subtype).toAlgebra
  haveI : Algebra.Etale A S' := c
  haveI : IsScalarTower A S S' := .of_algebraMap_eq fun _ => rfl
  exact Algebra.Etale.of_restrictScalars A S S'
theorem w307637 {S S' k : Type} [CommRing S] [IsDomain S] [CommRing S'] [IsDomain S'] [Field k] [IsAlgClosed k] {η : S →+* S'}
    (e : η.Etale) (ψ : S →+* k) (i : Injective ψ) : ∃ ψ' : S' →+* k, ψ'.comp η = ψ ∧ Injective ψ' := by
  algebraize [η, ψ]
  haveI := v784864 S S'
  haveI : FaithfulSMul S k := (faithfulSMul_iff_algebraMap_injective _ _).2 i
  let g : S' →ₐ[S] k := IsAlgClosed.lift
  have : g.toRingHom.comp η = ψ := g.comp_algebraMap
  exact ⟨g.toRingHom, this, w034530 e _ (this ▸ i)⟩
variable {p m : ℕ} [hp : Fact p.Prime]
theorem w785716 {S : Type} [CommRing S] [Algebra (ZMod p) S] {f : MvPolynomial (Fin m) (ZMod p) →+* S} (h : f.Etale) :
    Algebra.FiniteType (ZMod p) S := by
  algebraize [f]
  haveI : IsScalarTower (ZMod p) (MvPolynomial (Fin m) (ZMod p)) S := .of_algebraMap_eq' (Subsingleton.elim _ _)
  exact .trans (inferInstance : Algebra.FiniteType (ZMod p) (MvPolynomial (Fin m) (ZMod p))) inferInstance
theorem w083519 {S : Type} [CommRing S] {f : MvPolynomial (Fin m) (ZMod p) →+* S} (h : f.Etale) : ∃ (n : ℕ) (g : Fin n → S),
    ∀ (k : Type) [CommRing k] (ψ ψ' : S →+* k), (∀ i, ψ (g i) = ψ' (g i)) → ψ = ψ' := by
  letI := (f.comp C).toAlgebra
  obtain ⟨n, φ, s⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (w785716 h)
  refine ⟨n, fun i => φ (X i), fun k _ ψ ψ' e => RingHom.ext fun a => ?_⟩
  obtain ⟨a, rfl⟩ := s a
  exact DFunLike.congr_fun (ringHom_ext' (f := ψ.comp φ.toRingHom) (g := ψ'.comp φ.toRingHom) (Subsingleton.elim _ _) e) a
theorem w766462 {S S' k' : Type} [CommRing S] [CommRing S'] [Field k'] {f : MvPolynomial (Fin m) (ZMod p) →+* S} (h : f.Etale)
    {f' : MvPolynomial (Fin m) (ZMod p) →+* S'} (h' : f'.Etale) (ψ : S →+* k') (ψ' : S' →+* k') (k : Type) [Field k] [IsAlgClosed k]
    [CharP k p] : ∃ (χ : S →+* k) (χ' : S' →+* k), ∀ a a' b, ψ a = ψ a' * ψ' b → χ a = χ a' * χ' b := by
  letI := (f.comp C).toAlgebra
  letI := (f'.comp C).toAlgebra
  letI := (ψ.comp (f.comp C)).toAlgebra
  letI := ZMod.algebra k p
  haveI := w785716 h
  haveI := w785716 h'
  let α : S →ₐ[ZMod p] k' := ⟨ψ, fun _ => rfl⟩
  let β : S' →ₐ[ZMod p] k' := ⟨ψ', fun a => DFunLike.congr_fun (Subsingleton.elim (ψ'.comp (algebraMap _ _)) (algebraMap _ _)) a⟩
  let γ := Algebra.TensorProduct.productMap α β
  haveI : Algebra.FiniteType (ZMod p) (TensorProduct (ZMod p) S S') := .trans (w785716 h) inferInstance
  obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top γ)
  letI := Ideal.Quotient.field M
  haveI : Module.Finite (ZMod p) (TensorProduct (ZMod p) S S' ⧸ M) := finite_of_finite_type_of_isJacobsonRing _ _
  let g : (TensorProduct (ZMod p) S S' ⧸ M) →ₐ[ZMod p] k := IsAlgClosed.lift
  let G := g.toRingHom.comp (Ideal.Quotient.mk M)
  refine ⟨G.comp Algebra.TensorProduct.includeLeftRingHom, G.comp Algebra.TensorProduct.includeRight.toRingHom, fun a a' b e => ?_⟩
  rw [RingHom.comp_apply, RingHom.comp_apply (hnp := G), RingHom.comp_apply (hnp := G), ← map_mul]
  refine congrArg g (Ideal.Quotient.eq.2 (le ?_))
  simpa [γ, α, β, RingHom.mem_ker, sub_eq_zero] using e
theorem v387518 {B : Type} [CommRing B] {z : B} : IsAdicComplete (Ideal.span {z}) B ↔ (∀ x, (∀ n, z ^ n ∣ x - 0) → x = 0) ∧
    ∀ f : ℕ → B, (∀ {m n}, m ≤ n → z ^ m ∣ f m - f n) → ∃ L, ∀ n, z ^ n ∣ f n - L := by
  refine .trans (b := IsHausdorff (Ideal.span {z}) B ∧ IsPrecomplete (Ideal.span {z}) B) ⟨fun h => ⟨h.1, h.2⟩, fun h => { h.1, h.2 with }⟩ ?_
  simp only [isHausdorff_iff, isPrecomplete_iff, SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
theorem v236714 {R : Type} [CommRing R] {z : R} (c : IsAdicComplete (Ideal.span {z}) R) {r : R} (n : r ≠ 0) :
    ∃ k r', r = z ^ k * r' ∧ ¬ z ∣ r' := by_contra fun h => n ((v387518.1 c).1 r fun k => by
  rw [sub_zero]
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨r', e⟩ := ih
    rw [e, pow_succ]
    exact mul_dvd_mul_left _ (by_contra fun d => h ⟨k, r', e, d⟩))
theorem w415405 : Uncountable ℤ_[p] := not_countable_iff.1 fun _ => by
  obtain ⟨a, b, c⟩ := ((countable_range fun a : ℤ_[p] => (a : ℚ_[p])).dense_compl ℚ_[p]).exists_mem_open
    (Metric.isOpen_ball (x := 0) (ε := 1)) ⟨0, by simp⟩
  exact b ⟨⟨a, (mem_ball_zero_iff.1 c).le⟩, rfl⟩
theorem w341665 {W R ι : Type} [CommRing W] [IsDomain W] [CharZero W] [IsLocalRing W] [CommRing R] [Countable ι]
    (w382937 : IsLocalRing.maximalIdeal W = Ideal.span {(p : W)}) (c : IsAdicComplete (Ideal.span {(p : W)}) W) (j : ℤ_[p] → W)
    (w842588 : Injective j) (w229224 : IsAdicComplete (Ideal.span {(p : R)}) R) (F : R →+* PowerSeries W)
    (hF : ∀ f, (p : PowerSeries W) ∣ F f → (p : R) ∣ f) (r : ι → R) : ∃ ξ : R →+* W, ∀ i, ξ (r i) = 0 → r i = 0 := by
  have p0 : (p : W) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  have w : ∀ i, ∃ P : Polynomial W, P ≠ 0 ∧ (r i ≠ 0 → ∃ u, IsUnit u ∧ F (r i) = P * u) := fun i => by
    by_cases n : r i = 0
    · exact ⟨1, one_ne_zero, fun h => absurd n h⟩
    obtain ⟨k, r', e, d⟩ := v236714 w229224 n
    haveI : IsAdicComplete (IsLocalRing.maximalIdeal W) W := by rw [w382937]; exact c
    obtain ⟨P, u, h⟩ := PowerSeries.exists_isWeierstrassFactorization (g := F r') fun z => d (hF _ (by
      choose a ha using fun k => Ideal.mem_span_singleton.1 (w382937 ▸ (IsLocalRing.residue_eq_zero_iff _).1
        ((PowerSeries.coeff_map _ k _).symm.trans (congrArg _ z)))
      exact ⟨.mk a, PowerSeries.ext fun k => by rw [← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ha]⟩))
    refine ⟨Polynomial.C ((p : W) ^ k) * P, mul_ne_zero (by simp [hp.out.ne_zero]) h.isDistinguishedAt.monic.ne_zero,
      fun _ => ⟨u, h.isUnit, ?_⟩⟩
    rw [e, map_mul, h.eq_mul, Polynomial.coe_mul, Polynomial.coe_C, mul_assoc]; simp
  choose P P0 hP using w
  haveI := w415405 (p := p)
  obtain ⟨a, ha⟩ := not_forall.1 fun l : ∀ a, ∃ i, (P i).IsRoot (p * j a) => not_countable_univ (((countable_iUnion fun i =>
    (Polynomial.finite_setOf_isRoot (P0 i)).countable).preimage_of_injOn ((mul_right_injective₀ p0).comp w842588).injOn).mono
      fun a _ => mem_preimage.2 (mem_iUnion.2 (l a)))
  have d : (Polynomial.X - Polynomial.C (p * j a)).IsDistinguishedAt (Ideal.span {(p : W)}) := ⟨⟨fun {n} h => by
    rw [Polynomial.natDegree_X_sub_C, Nat.lt_one_iff] at h
    simp [h, Ideal.mem_span_singleton]⟩, Polynomial.monic_X_sub_C _⟩
  let ev := (d.algEquivQuotient.symm.trans (Polynomial.quotientSpanXSubCAlgEquiv _)).toRingEquiv.toRingHom.comp (Ideal.Quotient.mk _)
  have e : ∀ Q : Polynomial W, ev Q = Q.eval (p * j a) := fun Q => by
    rw [← Polynomial.quotientSpanXSubCAlgEquiv_mk]
    refine congrArg (Polynomial.quotientSpanXSubCAlgEquiv _) (d.algEquivQuotient.symm_apply_eq.2 ?_)
    simp
  refine ⟨ev.comp F, fun i z => by_contra fun n => ?_⟩
  obtain ⟨u, hu, q⟩ := hP i n
  rw [RingHom.comp_apply, q, map_mul, (hu.map ev).mul_left_eq_zero, e] at z
  exact ha ⟨i, z⟩
theorem w780765 (aut : ∀ L : Subfield ℂ, Countable L → ∀ ι : L →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ y : L, σ y = ι y) {R κ : Type} [CommRing R]
    [Countable κ] (r : κ → R) (a b : R →+* ℂ) (ha : ∀ P : MvPolynomial κ ℤ, a (aeval r P) = 0 → aeval r P = 0) (hb : Injective b) :
    ∃ τ : ℂ ≃+* ℂ, ∀ i, τ (a (r i)) = b (r i) := by
  let A := (aeval (R := ℤ) r).toRingHom.range
  haveI : Countable A := (countable_range _).to_subtype
  have ia : Injective (a.comp A.subtype) := (injective_iff_map_eq_zero _).2 fun ⟨_, P, rfl⟩ h => Subtype.ext (ha P h)
  have ib : Injective (b.comp A.subtype) := hb.comp Subtype.val_injective
  haveI := ia.isDomain
  let K := FractionRing A
  haveI : Countable K := Surjective.countable (f := fun x : A × A => algebraMap A K x.1 / algebraMap A K x.2) fun z => by
    obtain ⟨x, y, -, e⟩ := IsFractionRing.div_surjective (A := A) z
    exact ⟨(x, y), e⟩
  let a' : K →+* ℂ := IsFractionRing.lift ia
  let e := RingEquiv.ofBijective _ a'.rangeRestrictField_bijective
  obtain ⟨τ, h⟩ := aut a'.fieldRange (countable_range a').to_subtype ((IsFractionRing.lift ib).comp e.symm.toRingHom)
  refine ⟨τ, fun i => ?_⟩
  have := h (e (algebraMap A K ⟨r i, X i, by simp⟩))
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e.symm_apply_apply, IsFractionRing.lift_algebraMap] at this
  simpa [e, a'] using this
theorem w807671 {R : Type} [CommRing R] (c : IsAdicComplete (Ideal.span {(p : R)}) R) (α : ℤ_[p]) :
    ∃ r : R, ∀ n, (p : R) ^ n ∣ α.appr n - r := (v387518.1 c).2 _ fun {m n} h => by
  have := Nat.cast_dvd_cast (α := R) (α.dvd_appr_sub_appr m n h)
  rwa [Nat.cast_sub (α.appr_mono h), Nat.cast_pow, dvd_sub_comm] at this
theorem w220534 {R W : Type} [CommRing R] [CommRing W] (c : IsAdicComplete (Ideal.span {(p : W)}) W) (j : ℤ_[p] →+* W) {α : ℤ_[p]} {r : R}
    (h : ∀ n, (p : R) ^ n ∣ α.appr n - r) (x : R →+* W) : x r = j α := by
  refine sub_eq_zero.1 ((v387518.1 c).1 _ fun n => ?_)
  have a := map_dvd x (h n)
  have b := map_dvd j (Ideal.mem_span_singleton.1 (α.appr_spec n))
  simp only [map_pow, map_natCast, map_sub] at a b
  convert (a.add b).neg_right using 1; ring
theorem v745273 {R W : Type} [CommRing R] [CommRing W] (c : IsAdicComplete (Ideal.span {(p : W)}) W) (F : W ≃+* W)
    (hF : ∀ a, (p : W) ∣ F a - a ^ p) (φ : R →+* R) (hφ : ∀ f, (p : R) ∣ φ f - f ^ p) (ν : AbsoluteValue ℂ ℝ) (σ : ℂ ≃+* ℂ)
    (hσ : ∀ a, ν (σ a) = ν a) (a : (R →+* W) → ℂ) (x₀ : R →+* W)
    (h1 : ∀ x : R →+* W, (∀ f, (p : W) ∣ x f - x₀ f) → σ (a ((F.symm.toRingHom.comp x).comp φ)) = a x)
    (h2 : ∀ x : R →+* W, ∀ η : ℝ, 0 < η → ∃ N, ∀ x' : R →+* W, (∀ f, (p : W) ^ N ∣ x' f - x f) → ν (a x' - a x) < η) :
    (∀ x : R →+* W, (∀ f, (p : W) ∣ x f - x₀ f) → a x = a x₀) ∧ σ (a x₀) = a x₀ := by
  let T : (R →+* W) → R →+* W := fun x => (F.symm.toRingHom.comp x).comp φ
  have w419095 : ∀ n b, (p : W) ^ n ∣ F b → (p : W) ^ n ∣ b := fun n b h => by simpa using map_dvd F.symm h
  have t0 : ∀ x f, (p : W) ^ 1 ∣ T x f - x f := fun x f => w419095 _ _ (by
    have := map_dvd x (hφ f)
    simp only [map_pow, map_natCast, map_sub] at this
    convert this.sub (hF (x f)) using 1 <;> simp [T])
  have t1 : ∀ n (x x' : R →+* W), (∀ f, (p : W) ^ (n + 1) ∣ x f - x' f) → ∀ f, (p : W) ^ (n + 2) ∣ T x f - T x' f := fun n x x' h f =>
    w419095 _ _ (by
      obtain ⟨g, e⟩ := hφ f
      have a := mul_dvd_mul (dvd_geom_sum₂_self ((dvd_pow_self _ n.succ_ne_zero).trans (h f))) (h f)
      rw [Commute.geom_sum₂_mul (Commute.all _ _)] at a
      convert a.add (mul_dvd_mul_left (p : W) (h g)) using 1
      · ring
      · simp [T, eq_add_of_sub_eq e]; ring)
  have t2 : ∀ n (x x' : R →+* W), (∀ f, (p : W) ^ 1 ∣ x f - x' f) → ∀ f, (p : W) ^ (n + 1) ∣ T^[n] x f - T^[n] x' f := fun n x x' h => by
    induction n with
    | zero => exact h
    | succ n ih => simp only [iterate_succ_apply']; exact t1 n _ _ ih
  have w823203 : ∀ (x : R →+* W) f {m n}, m ≤ n → (p : W) ^ (m + 1) ∣ T^[m] x f - T^[n] x f := fun x f m n h => by
    induction h with
    | refl => simp
    | @step n h ih =>
      convert ih.sub ((pow_dvd_pow _ (Nat.succ_le_succ h)).trans (t2 n _ _ (t0 x) f)) using 1
      rw [iterate_succ_apply]; ring
  choose L hL using fun f => (v387518.1 c).2 (fun n => T^[n] x₀ f) fun h => (pow_dvd_pow _ (Nat.le_succ _)).trans (w823203 x₀ f h)
  have z : ∀ {a b : W}, (∀ n, (p : W) ^ n ∣ a - b) → a = b := fun h => sub_eq_zero.1 ((v387518.1 c).1 _ (by simpa using h))
  let l : R →+* W := ⟨⟨⟨L, (z fun n => by simpa using hL 1 n).symm⟩, fun f g => z fun n => by
    convert (((hL f n).mul_right (T^[n] x₀ g)).add ((hL g n).mul_left (L f))).sub (hL (f * g) n) using 1
    simp; ring⟩, (z fun n => by simpa using hL 0 n).symm, fun f g => z fun n => by
    convert ((hL f n).add (hL g n)).sub (hL (f + g) n) using 1
    simp; ring⟩
  have key : ∀ x : R →+* W, (∀ f, (p : W) ∣ x f - x₀ f) → a x = a x₀ := fun x h => by
    have m : ∀ n (x : R →+* W), (∀ f, (p : W) ∣ x f - x₀ f) → ∀ f, (p : W) ∣ T^[n] x f - x₀ f := fun n x h f => by
      convert (h f).sub ((pow_one (p : W)).symm.dvd.trans (w823203 x f n.zero_le)) using 1
      simp
    have e : ∀ n, ν (a x - a x₀) = ν (a (T^[n] x) - a (T^[n] x₀)) := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [ih, ← h1 _ (m n x h), ← h1 _ (m n x₀ (by simp)), ← map_sub, hσ, iterate_succ_apply', iterate_succ_apply']
    rw [← sub_eq_zero, ← ν.eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun η h0 => ?_) (ν.nonneg _)
    obtain ⟨N, hN⟩ := h2 l _ (half_pos h0)
    have b := hN (T^[N] x₀) fun f => hL f N
    have b' := hN (T^[N] x) fun f => by
      convert ((pow_dvd_pow _ (Nat.le_succ _)).trans (t2 N x x₀ (by simpa using h) f)).add (hL f N) using 1
      exact (sub_add_sub_cancel _ _ _).symm
    have t := ν.sub_le (a (T^[N] x)) (a l) (a (T^[N] x₀))
    rw [ν.map_sub (a l)] at t
    rw [e N]; linarith
  exact ⟨key, (congrArg σ (key (T x₀) (by simpa using t0 x₀)).symm).trans (h1 x₀ (by simp))⟩

end w581521.w245920.v413950
