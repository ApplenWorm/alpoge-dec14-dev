import Mathlib

noncomputable section
namespace w439130.w611278.v651840
open MvPolynomial TensorProduct Algebra nonZeroDivisors

variable {O B T σ : Type} [CommRing O] [CommRing B] [CommRing T]

theorem v737671 {f : B →+* T} (hf : f.Flat) {I J : Ideal B} {c : B} (w513829 : ∀ r, r * c ∈ I → r ∈ J) {t : T}
    (h : t * f c ∈ I.map f) : t ∈ J.map f := by
  algebraize [f]
  have z : ∀ (I : Ideal B) (r : B), t ⊗ₜ[B] Ideal.Quotient.mk I r = 0 ↔ t * f r ∈ I.map f := fun I r => by
    rw [← (tensorQuotEquivQuotSMul T I).map_eq_zero_iff, tensorQuotEquivQuotSMul_tmul_mk, Submodule.Quotient.mk_eq_zero,
      Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Algebra.smul_def, mul_comm]
    rfl
  let g := LinearMap.toSpanSingleton B B c
  have := (z (Submodule.comap g I) 1).1 (Module.Flat.lTensor_preserves_injective_linearMap (M := T)
    (Submodule.mapQ _ I g le_rfl) ((injective_iff_map_eq_zero _).2 (by
      rintro ⟨x⟩ h
      exact (Submodule.Quotient.mk_eq_zero _).2 ((Submodule.Quotient.mk_eq_zero I).1 h)))
    (((z I (1 * c)).2 (by rwa [one_mul])).trans (map_zero _).symm))
  rw [map_one, mul_one] at this
  exact Ideal.map_mono w513829 this

theorem v675756 {f : MvPolynomial σ B →+* T} (hf : f.Flat) (η : Ideal B) [h : η.IsPrime] {s : B} (hs : s ∉ η)
    (k : ℕ) {t : T}
    (m : t * f (C s) ∈ (idealOfVars σ B).map f ^ k ⊔ η.map (f.comp C)) :
    t ∈ (idealOfVars σ B).map f ^ k ⊔ η.map (f.comp C) := by
  have e : idealOfVars σ B ^ k ⊔ η.map C = (idealOfVars σ (B ⧸ η) ^ k).comap (map (Ideal.Quotient.mk η)) := by
    rw [show idealOfVars σ (B ⧸ η) = (idealOfVars σ B).map (map (Ideal.Quotient.mk η)) by
      simp [Ideal.map_span, ← Set.range_comp, Function.comp_def], ← Ideal.map_pow, Ideal.comap_map_of_surjective
      (map (Ideal.Quotient.mk η)) (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective),
          ← RingHom.ker_eq_comap_bot,
      ker_map, Ideal.mk_ker]
  rw [← Ideal.map_pow, ← Ideal.map_map, ← Ideal.map_sup, e] at m ⊢
  refine v737671 hf (fun p q => ?_) m
  simp only [Ideal.mem_comap, mem_pow_idealOfVars_iff', coeff_map, mul_comm p, coeff_C_mul,
    Ideal.Quotient.eq_zero_iff_mem] at q ⊢
  exact fun d l => (h.mem_or_mem (q d l)).resolve_left hs

theorem w435246 {π s : T} (hπ : ∀ x, x * π = 0 → x = 0) (hs : ∀ x, π ∣ x * s → π ∣ x) (n : ℕ) (x : T)
    (h : π ^ n ∣ x * s) : π ^ n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    obtain ⟨y, rfl⟩ := hs x ((dvd_pow_self π n.succ_ne_zero).trans h)
    obtain ⟨d, e⟩ := h
    rw [pow_succ']
    exact mul_dvd_mul_left π (ih y ⟨d, sub_eq_zero.1 (hπ _ (by linear_combination e))⟩)

theorem w611919 [IsDomain B] [IsDomain T] [IsLocalRing T] [IsNoetherianRing T] {f : MvPolynomial σ B →+* T}
    (hf : f.Flat) (top : (idealOfVars σ B).map f ≠ ⊤) {η : Ideal B} [hη : η.IsPrime] {π s : B} (π₀ : π ≠ 0) (hs : s ∉ η)
    (e : η.map (f.comp C) = .span {f (C π)}) {a b u v : T} {n : ℕ} (b₀ : b ≠ 0) (hu : b ∣ u * a) (w573381 : b ∣ v * a)
    (u₁ : f (C π) ^ n - u ∈ (idealOfVars σ B).map f) (v₁ : f (C s) - v ∈ (idealOfVars σ B).map f) : b ∣ a := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← Submodule.mem_bot T,
    ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing _ top, Submodule.mem_iInf]
  intro k
  have r₁ := fun t => v675756 hf ⊥ (t := t) π₀ k
  have r₂ := fun t => v675756 hf η (t := t) (mt (hη.mem_of_pow_mem k) hs) k
  rw [e, map_pow, map_pow] at r₂
  generalize (idealOfVars σ B).map f = I, f (C π) = π, f (C s) = s at *
  have d : ∀ {u w}, b ∣ u * a → b ∣ (w ^ k - (w - u) ^ k) * a := fun {u w} h =>
    h.trans (mul_dvd_mul_right (by simpa using sub_dvd_pow_sub_pow w (w - u) k) a)
  obtain ⟨c, hc⟩ := d (w := π ^ n) hu
  obtain ⟨c', hc'⟩ := d (w := s) w573381
  let q := Ideal.Quotient.mk (I ^ k)
  have z : ∀ {x}, x ∈ I → q x ^ k = 0 := fun h => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow h k)
  have r : ∀ x, x * q π = 0 → x = 0 := Ideal.Quotient.mk_surjective.forall.2 fun t => by
    simpa [← Ideal.Quotient.eq_zero_iff_mem] using r₁ t
  have m : ∀ t, q π ∣ q t ↔ t ∈ I ^ k ⊔ .span {π} := fun t => by
    rw [← Ideal.mem_span_singleton, ← Set.image_singleton, ← Ideal.map_span, Ideal.mem_quotient_iff_mem_sup, sup_comm]
  obtain ⟨y, hy⟩ := w435246 (s := q (s ^ k)) r (Ideal.Quotient.mk_surjective.forall.2 fun t h =>
    (m t).2 (r₂ t ((m _).1 h))) (n * k) (q c) ⟨q c', by
      simpa only [map_mul, map_sub q (_ ^ k), map_pow, z u₁, z v₁, sub_zero, pow_mul] using congrArg q
          (mul_left_cancel₀ b₀
        (show b * (c * (s ^ k - (s - v) ^ k)) = b * (((π ^ n) ^ k - (π ^ n - u) ^ k) * c') by
          rw [← mul_assoc, ← hc, mul_left_comm b, ← hc']; ring))⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  have := congrArg q hc
  rw [map_mul, map_mul, map_sub, map_pow q (_ - _), z u₁, sub_zero, ← pow_mul, map_pow, hy, mul_left_comm (q b)] at this
  rw [show Ideal.Quotient.mk (.span {b}) a = (a - b * y) • 1 from Ideal.Quotient.eq.2 (by
    simpa using Ideal.mem_span_singleton.2 (dvd_mul_right b y))]
  exact Submodule.smul_mem_smul (Ideal.Quotient.eq.1 ((mul_cancel_left_mem_nonZeroDivisors
    (pow_mem (mem_nonZeroDivisors_iff_right.2 r) _)).1 this)) trivial

theorem v290977 (F : Type) [Field F] [Algebra F T] [Etale F T] (b : T) : ∃ c, c * b * b = b := by
  have := FormallyUnramified.finite_of_free F T
  have := IsArtinianRing.of_finite F T
  have := FormallyUnramified.isReduced_of_field F T
  have := IsArtinianRing.isSemisimpleRing_of_isReduced T
  obtain ⟨e, he, hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (.span {b})
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hI.ge (Ideal.mem_span_singleton_self _))
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 (hI.le (Ideal.mem_span_singleton_self _))
  exact ⟨c, by rw [hc, ← hd, mul_left_comm, he.eq]⟩

theorem w454996 [Algebra B T] (inj : Function.Injective (algebraMap B T))
    (int : ∀ e : T, IsIntegral B e → ∃ t, algebraMap B T t = e) {a b : B} (h : a * b = 0) {c : T}
    (hc : c * algebraMap B T b * algebraMap B T b = algebraMap B T b) : ∃ e, e * a = 0 ∧ (1 - e) * b = 0 := by
  obtain ⟨t, e⟩ := int (c * algebraMap B _ b) ⟨_, Polynomial.Monic.mul Polynomial.monic_X
      (Polynomial.monic_X_sub_C 1), by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, map_one]
    linear_combination c * hc⟩
  exact ⟨t, inj (by rw [map_mul, e, mul_assoc, ← map_mul, mul_comm b, h, map_zero, mul_zero]),
    inj (by rw [map_mul, map_sub, map_one, e, sub_mul, hc, one_mul, sub_self, map_zero])⟩

section
variable (P F : Type) [CommRing P] [IsIntegrallyClosed P] [Algebra P B] [Etale P B] [Field F] [Algebra P F]
  [IsFractionRing P F]
theorem v688444 {e : B ⊗[P] F} (m : IsIntegral B e) : ∃ t, algebraMap B _ t = e := by
  obtain ⟨y, hy⟩ := (toIntegralClosure_bijective_of_smooth (R := P) (S := B) (B := F)).2 ⟨e, m⟩
  have s : Function.Surjective (algebraMap P (integralClosure P F)) := fun x => by
    obtain ⟨r, h⟩ := (IsIntegrallyClosed.isIntegral_iff (R := P) (K := F) (x := x)).1 x.2
    exact ⟨r, Subtype.ext h⟩
  obtain ⟨t, ht⟩ := Algebra.TensorProduct.includeLeft_surjective B B s y
  rw [← show algebraMap B _ t = y from ht, AlgHom.commutes] at hy
  exact ⟨t, Subtype.ext_iff.1 hy⟩
include P F in
theorem w907747 {a b : B} (h : a * b = 0) : ∃ e, e * a = 0 ∧ (1 - e) * b = 0 := by
  obtain ⟨c, hc⟩ := v290977 F (1 ⊗ₜ b : F ⊗[P] B)
  replace hc := congrArg (Algebra.TensorProduct.comm P F B) hc
  rw [map_mul, map_mul] at hc
  exact w454996 (Algebra.TensorProduct.includeLeft_injective (S := B) (IsFractionRing.injective P F))
    (fun _ => v688444 P F) h hc
end

variable (O) [IsDomain O] [IsIntegrallyClosed O] [Algebra O B] [IsStandardSmooth O B]
include O
theorem split {a b : B} (h : a * b = 0) : ∃ e, e * a = 0 ∧ (1 - e) * b = 0 := by
  obtain ⟨n, g, -, hg⟩ := ((RingHom.isStandardSmooth_algebraMap (R := O) (S := B)).2 ‹_›).exists_etale_mvPolynomial
  have : IsIntegrallyClosed (MvPolynomial (Fin n) O) := by
    clear hg g
    induction n with
    | zero => exact .of_equiv (isEmptyAlgEquiv O (Fin 0)).symm.toRingEquiv
    | succ n => exact .of_equiv (finSuccEquiv O n).symm.toRingEquiv
  algebraize [g]
  exact w907747 (MvPolynomial (Fin n) O) (FractionRing (MvPolynomial (Fin n) O)) h

theorem w126859 (q : Ideal B) [hq : q.IsPrime] : IsDomain (Localization.AtPrime q) := by
  refine @NoZeroDivisors.to_isDomain _ _ _ ⟨fun {x y} h => ?_⟩
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl x
  obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl y
  simp only [← IsLocalization.mk'_mul, IsLocalization.mk'_eq_zero_iff] at h ⊢
  obtain ⟨m, h⟩ := h
  obtain ⟨e, p, r⟩ := split O ((mul_assoc _ _ _).trans h)
  exact (em' (e ∈ q)).imp (fun z => ⟨⟨e, z⟩ * m, (mul_assoc _ _ _).trans p⟩) fun z =>
    ⟨⟨_, fun w => hq.one_notMem (by simpa using add_mem w z)⟩, r⟩

end w439130.w611278.v651840
