import P.M63615

set_option autoImplicit false
noncomputable section
namespace w581521.v974137.T
open Finset
variable {Ω : Type} [Field Ω] (w : ValuationSubring Ω)

theorem v807956 (A : Subring Ω) (l : ∀ a ∈ A, a ∈ w) {t : Ω} (ht : t ∈ w) (n : ℕ) (a : ℕ → Ω) (ha : ∀ i, a i ∈ A)
    (e : ∑ i ∈ range n, a i * t ^ i = 0) (u : ∃ i < n, w.valuation (a i) = 1) :
    ∃ s ∈ Subring.closure (insert t (A : Set Ω)), w.valuation s = 1 ∧ IsIntegral A s ∧ IsIntegral A (s * t) := by
  classical
  obtain ⟨j, hj, w382937⟩ := exists_max_image ((range n).filter fun i => w.valuation (a i) = 1) id
    (u.imp fun i h => mem_filter.2 ⟨mem_range.2 h.1, h.2⟩)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 (mem_filter.1 hj).1)
  have k : ∀ S : Subring Ω, t ∈ S → (∀ b ∈ A, b ∈ S) → ∑ i ∈ range (m + 1), a (j + i) * t ^ i ∈ S := fun S p q =>
    sum_mem fun i _ => mul_mem (q _ (ha _)) (pow_mem p _)
  have o : ∀ O : ValuationSubring Ω, (∀ b : A, algebraMap A Ω b ∈ O) → ∑ i ∈ range (m + 1), a (j + i) * t ^ i ∈ O ∧
      (∑ i ∈ range (m + 1), a (j + i) * t ^ i) * t ∈ O := fun O q => by
    by_cases p : t ∈ O
    · exact ⟨k O.toSubring p fun b h => q ⟨b, h⟩, mul_mem (k O.toSubring p fun b h => q ⟨b, h⟩) p⟩
    have t0 : t ≠ 0 := fun z => p (z ▸ O.zero_mem)
    have i := (O.mem_or_inv_mem t).resolve_left p
    have : (∑ i ∈ range (m + 1), a (j + i) * t ^ i) * t = -∑ i ∈ range j, a i * t⁻¹ ^ (j - 1 - i) := by
      refine mul_right_cancel₀ (pow_ne_zero j t0) ?_
      rw [add_assoc, sum_range_add, add_eq_zero_iff_eq_neg'] at e
      have e2 : (∑ i ∈ range (m + 1), a (j + i) * t ^ i) * t ^ j = -∑ i ∈ range j, a i * t ^ i := by
        rw [← e, sum_mul]; exact sum_congr rfl fun i _ => by ring
      rw [mul_right_comm, e2, neg_mul, neg_mul, sum_mul, sum_mul]
      refine congrArg _ (sum_congr rfl fun i h => ?_)
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 h)
      rw [show i + r + 1 - 1 - i = r by omega, inv_pow, pow_succ, pow_add]; field_simp
    have b := this ▸ O.neg_mem _ (sum_mem fun r _ => mul_mem (q ⟨_, ha r⟩) (pow_mem i _))
    exact ⟨by simpa [t0] using mul_mem b i, b⟩
  refine ⟨_, k _ (Subring.subset_closure (.inl rfl)) fun b h => Subring.subset_closure (.inr h), ?_,
    w566315 fun O q => (o O q).1, w566315 fun O q => (o O q).2⟩
  rw [sum_range_succ', add_comm, pow_zero, mul_one, add_zero, Valuation.map_add_eq_of_lt_left, (mem_filter.1 hj).2]
  rw [(mem_filter.1 hj).2]
  refine Valuation.map_sum_lt _ one_ne_zero fun i h => ?_
  rw [map_mul]
  refine mul_lt_one_of_nonneg_of_lt_one_left zero_le (lt_of_le_of_ne ((w.valuation_le_one_iff _).2 (l _ (ha _))) fun z => ?_)
    ((w.valuation_le_one_iff _).2 (pow_mem ht _))
  have := w382937 _ (mem_filter.2 ⟨mem_range.2 (by have := mem_range.1 h; omega), z⟩)
  simp at this
theorem w922021 {n : ℕ} (a : ℕ → Ω) (e : ∑ i ∈ range n, a i = 0) (u : ∃ i < n, a i ≠ 0) :
    ∃ i j, i < j ∧ a i ≠ 0 ∧ w.valuation (a i) = w.valuation (a j) := by
  obtain ⟨i₀, h₀, z⟩ := u
  obtain ⟨j, hj, w382937⟩ := exists_max_image (range n) (fun i => w.valuation (a i)) ⟨_, mem_range.2 h₀⟩
  have z' : w.valuation (a j) ≠ 0 := fun q => z ((map_eq_zero _).1 (le_zero_iff.1 (q ▸ w382937 _ (mem_range.2 h₀))))
  by_contra! c
  refine z' ((Valuation.map_sum_eq_of_lt _ hj fun i h => ?_).symm.trans (by rw [e, map_zero]))
  rw [mem_sdiff, mem_singleton] at h
  refine lt_of_le_of_ne (w382937 i h.1) fun q => ?_
  rcases lt_or_gt_of_ne h.2 with l | l
  · exact c i j l ((map_ne_zero _).1 (q ▸ z')) q
  · exact c j i l ((map_ne_zero _).1 z') q.symm
omit w in
theorem w831289 {S S' : Type} [CommRing S] [CommRing S'] {f : S →+* S'} (h : f.Etale) (W : Subring Ω) (e : S' →+* W)
    (d : Derivation ℤ Ω Ω) (b : ∀ a, d (e (f a)) ∈ W) (x : S') : d (e x) ∈ W := by
  letI := f.toAlgebra
  haveI : Algebra.Etale S S' := RingHom.etale_algebraMap.1 h
  let N := (1 : Submodule W Ω)
  have mem : ∀ y, N.mkQ y = 0 ↔ y ∈ W := fun y => (Submodule.Quotient.mk_eq_zero N).trans
    (Submodule.mem_one.trans ⟨fun ⟨a, q⟩ => q ▸ a.2, fun q => ⟨⟨y, q⟩, rfl⟩⟩)
  letI : Module S' (Ω ⧸ N) := Module.compHom _ e
  letI : Module S (Ω ⧸ N) := Module.compHom _ (e.comp f)
  haveI : IsScalarTower S S' (Ω ⧸ N) := ⟨fun a x y => (congrArg (· • y) (e.map_mul (f a) x)).trans (mul_smul _ _ y)⟩
  have lb : ∀ x y, N.mkQ (d (e (x * y))) = x • N.mkQ (d (e y)) + y • N.mkQ (d (e x)) := fun x y => by
    rw [map_mul, Subring.coe_mul, d.leibniz, map_add]; rfl
  let D : Derivation S S' (Ω ⧸ N) := .mk' ⟨⟨fun x => N.mkQ (d (e x)), fun x y => by simp only [map_add, Subring.coe_add]⟩,
    fun a x => (lb (f a) x).trans (by rw [(mem _).2 (b a), smul_zero, add_zero]; rfl)⟩ lb
  refine (mem _).1 ((D.liftKaehlerDifferential_comp_D x).symm.trans ?_)
  rw [Subsingleton.elim (KaehlerDifferential.D S S' x) 0, map_zero]

omit w in
theorem v903378 {R : Type} [CommRing R] (f : R →+* Ω) (V : ValuationSubring Ω) (h : ∀ a, f a ∈ V) :
    ∃ P : Ideal R, P.IsPrime ∧ ∀ a, a ∈ P ↔ V.valuation (f a) < 1 :=
  ⟨(IsLocalRing.maximalIdeal V).comap (f.codRestrict V h), Ideal.comap_isPrime _ _, fun a =>
    V.valuation_lt_one_iff ⟨f a, h a⟩⟩
omit w in
theorem v485645 {R : Type} [CommRing R] {f : R →+* Ω} (inj : Function.Injective f) (q : Ideal R) [q.IsPrime] :
    ∃ w : ValuationSubring Ω, ∀ b, f b ∈ w ∧ (w.valuation (f b) < 1 ↔ b ∈ q) := by
  have u : ∀ y : q.primeCompl, IsUnit (f y) := fun y => Ne.isUnit ((map_ne_zero_iff f inj).2 fun z => y.2 (z ▸ q.zero_mem))
  obtain ⟨w, h, l⟩ := IsLocalRing.exists_factor_valuationRing (IsLocalization.lift (S := Localization.AtPrime q) u)
  refine ⟨w, fun b => ?_⟩
  rw [← IsLocalization.lift_eq (S := Localization.AtPrime q) u, ← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q) q]
  exact ⟨h _, (w.valuation_lt_one_iff ⟨_, h _⟩).symm.trans (not_congr ⟨l.map_nonunit _, fun a => a.map (RingHom.codRestrict _ w.toSubring h)⟩)⟩
theorem w626910 {x : Ω} (h : x ∈ w) : w.valuation x = 1 ↔ ¬ w.valuation x < 1 :=
  ⟨fun e => e.not_lt, fun e => ((w.valuation_le_one_iff x).2 h).eq_of_not_lt e⟩
theorem inv_mem' {x : Ω} (h : ¬ w.valuation x < 1) : x⁻¹ ∈ w := by
  rw [← w.valuation_le_one_iff, map_inv₀]; exact inv_le_one_of_one_le₀ (not_lt.1 h)
theorem v599491 {x : Ω} : w.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ w := by
  rw [← w.valuation_le_one_iff, map_inv₀, not_le, one_lt_inv_iff₀, ← map_eq_zero w.valuation, zero_lt_iff]
  exact ⟨fun h => (em _).imp_right fun z => ⟨z, h⟩, fun h => h.elim (fun z => z ▸ zero_lt_one) And.right⟩

theorem w308652 {E : Type} [Field E] (f : E →+* Ω) (a : E) : (w.comap f).valuation a < 1 ↔ w.valuation (f a) < 1 := by
  rw [v599491, v599491, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]
omit w in
theorem w568820 {R : Type} [CommRing R] (S : Subring R) {P : Polynomial R} (m : P.Monic) (h : ∀ n, P.coeff n ∈ S) {f : R}
    (e : P.eval f = 0) : IsIntegral S f := by
  obtain ⟨Q, rfl, -, q⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts (f := S.subtype) P).2
    fun n => ⟨⟨_, h n⟩, rfl⟩) m
  exact ⟨Q, q, (Polynomial.eval_map _ _).symm.trans e⟩
theorem w870250 [CharZero Ω] {p : ℕ} (hp : p.Prime) (lt : w.valuation p < 1) {c : Ω} (h : IsAlgebraic ℚ c) :
    ∃ n : ℕ, (p : Ω) ^ n * c ∈ w := by
  obtain ⟨d, d0, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ Ω).2 h).exists_integral_multiple
  obtain ⟨n, e, ne, q⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 d0) p hp.ne_one
  have u : ¬ w.valuation (e : Ω) < 1 := fun z => by
    obtain ⟨P, i, k⟩ := v903378 (Int.castRingHom Ω) w fun a => by simp
    obtain ⟨a, b, s⟩ := Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 ne)
    exact i.ne_top ((Ideal.eq_top_iff_one P).2 (s ▸ P.add_mem (P.mul_mem_left _ ((k _).2 (by simpa using lt)))
      (P.mul_mem_left _ ((k _).2 (by simpa using z)))))
  have := mul_mem (inv_mem' w u) (w090660 (i.smul d.sign) w fun a => by simp)
  rw [smul_smul, Int.sign_mul_self_eq_natAbs, q, zsmul_eq_mul] at this
  refine ⟨n, ?_⟩
  convert this using 1
  have : (e : Ω) ≠ 0 := fun z => u (by simp [z])
  push_cast; field_simp

end w581521.v974137.T
