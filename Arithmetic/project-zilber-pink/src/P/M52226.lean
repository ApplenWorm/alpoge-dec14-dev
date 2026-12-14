import P.M94783
import P.M86903

set_option autoImplicit false
noncomputable section
namespace w581521.w248003.B
open NumberField Module E.w628956 Polynomial
open E (w870640)
variable {l : ℕ} [hl : Fact l.Prime]
theorem v163401 {R : Type} [CommRing R] (Q : Ideal R) [Q.IsPrime] (h : (l : R) ∈ Q) {a : R} (e : a - a ^ l ∈ Q) : ∃ r : ℤ, a - r ∈ Q := by
  simp only [← Ideal.algebraMap_residueField_eq_zero, map_sub, map_pow, map_natCast, map_intCast, sub_eq_zero] at *
  have := (CharP.charP_iff_prime_eq_zero hl.out).2 h
  exact ((mem_bot_iff_intCast l _).1 ((Subfield.mem_bot_iff_pow_eq_self _ l).2 e.symm)).imp fun _ => Eq.symm
theorem v599491 {Ω K : Type} [NormedField Ω] [IsUltrametricDist Ω] [Field K] (f : K →+* Ω) {Q : Ideal (𝓞 K)}
    (h : ∀ a : 𝓞 K, ‖f a‖ < 1 ↔ a ∈ Q) {z : K} {a s : 𝓞 K} (n : s ∉ Q) :
    (z * s = a → (‖f z‖ < 1 ↔ a ∈ Q)) ∧ (z * a = s → ¬ ‖f z‖ < 1) := by
  have i : ∀ a : 𝓞 K, ‖f a‖ ≤ 1 := fun a => w265827 (map_isIntegral_int f a.isIntegral_coe)
  have o : ‖f s‖ = 1 := (i s).antisymm (not_lt.1 (mt (h s).1 n))
  exact ⟨fun e => by rw [← h, ← e, map_mul, norm_mul, o, mul_one], fun e c => by
    rw [← e, map_mul, norm_mul] at o; exact (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) c (i a)).ne o⟩
theorem v602423 {K : Type} [Field K] [NumberField K] (ν : AbsoluteValue K ℝ) (w173738 : IsNonarchimedean ν) (h : ν l < 1) :
    ∃ ι : K →+* PadicAlgCl l, ∀ z, ‖ι z‖ < 1 ↔ ν z < 1 := by
  let := ν.toNormedField
  have : IsUltrametricDist K := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm w173738
  have i : ∀ a, ‖algebraMap (𝓞 K) K a‖ ≤ 1 := fun a => w265827 a.isIntegral_coe
  have m : (l : 𝓞 K) ∈ v269580 _ i := show ν _ < 1 by rwa [map_natCast]
  have o : v269580 _ i ≠ ⊥ := fun e => Nat.cast_ne_zero.2 hl.out.ne_zero (e.le m)
  obtain ⟨ι, e⟩ := w513030 (Ω := PadicAlgCl l) hl.out (by simpa using (w268076 l l).2 dvd_rfl) ((w676215 _ i).isMaximal o) m
  refine ⟨ι, fun z => ?_⟩
  obtain ⟨a, s, c⟩ := IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq ⟨_, w676215 _ i, o⟩ z
  have p := v599491 ι.toRingHom e (z := z) (a := a) s.2
  have q := v599491 (.id K) (fun _ => Iff.rfl) (z := z) (a := a) s.2
  exact c.elim (fun c => (p.1 c).trans (q.1 c).symm) fun c => iff_of_false (p.2 c) (q.2 c)
theorem w034496 {m : ℕ} (o : 0 < m) {x y : PadicAlgCl l} (a : x ^ m = l) (b : y ^ m = l) : ∃ g : Gal(PadicAlgCl l/ℚ_[l]), g x = y := by
  have w097175 := monic_X_pow_sub_C (l : ℤ_[l]) o.ne'
  have p := (Ideal.span_singleton_prime PadicInt.prime_p.ne_zero).2 (PadicInt.prime_p (p := l))
  have i := (w097175.irreducible_iff_irreducible_map_fraction_map (K := ℚ_[l])).1 ((w097175.isEisensteinAt_of_mem_of_notMem p.ne_top (fun {n} h => by
    rw [natDegree_X_pow_sub_C] at h
    rw [coeff_sub, coeff_X_pow, ite_eq_right h.ne, zero_sub, coeff_C]
    split_ifs <;> simp [Ideal.mem_span_singleton_self]) (by
    rw [coeff_sub, coeff_X_pow, ite_eq_right o.ne, zero_sub, coeff_C_zero, neg_mem_iff, Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_two]
    exact fun d => PadicInt.prime_p.not_unit (PadicInt.prime_p.squarefree _ d))).irreducible p w097175.isPrimitive (by rwa [natDegree_X_pow_sub_C]))
  have t : ∀ x : PadicAlgCl l, x ^ m = l → _ = minpoly ℚ_[l] x := fun x a => minpoly.eq_of_irreducible_of_monic i (by simp [a]) (w097175.map _)
  exact IsConjRoot.exists_algEquiv ((t y b).symm.trans (t x a))
theorem w953442 : w978735 := fun l hl w F _ => by
  obtain ⟨F', _, f1, f2⟩ : ∃ (F' : w870640) (_ : FiniteDimensional ℚ F'), F ≤ F' ∧ ∀ z ∈ F, w.σ z ∈ F' :=
    have := (F.equivMap w.σ.toRingHom.toRatAlgHom).toLinearEquiv.finiteDimensional
    ⟨F ⊔ F.map w.σ.toRingHom.toRatAlgHom, inferInstance, le_sup_left, fun z m => le_sup_right (a := F) ⟨z, m, rfl⟩⟩
  have : NumberField F' := ⟨⟩
  have := w428260 F'
  obtain ⟨ι, e⟩ := v602423 (l := l) (w.ν.comp (algebraMap F' ℂ).injective) (fun a b => w.w173738 a.1 b.1) (show w.ν (algebraMap F' ℂ l) < 1 by
    rw [map_natCast, w.hp.2]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hl.out.one_lt))
  obtain ⟨j, h⟩ := w277788 (K := ℂ) (Cardinal.aleph0_lt_continuum.trans_eq Cardinal.mk_complex.symm)
    ((w332316 l).elim fun j => Cardinal.mk_congr j.toEquiv) ι
  replace e : ∀ z ∈ F', ‖j z‖ < 1 ↔ w.ν z < 1 := fun z m => by rw [show j z = _ from h ⟨z, m⟩]; exact e _
  refine ⟨w608183.w119390.v132842 j, (w608183.w119390.v132842 j).w391106 w.σ F inferInstance fun z m => (e _ (f2 z m)).trans (by rw [(w.fr z).1]; exact (e z (f1 m)).symm),
    fun s d => ⟨fun z m => (w608183.w119390.v132842 j).fix z fun τ c => j.injective (AlgHom.congr_fun (w352259
      (ι := ((τ.trans j).toRingHom.comp (algebraMap F ℂ)).toRatAlgHom) (ι' := (j.toRingHom.comp (algebraMap F ℂ)).toRatAlgHom)
      (fun a => ?_) (mt (w268076 l _).1 d)) ⟨z, m⟩), fun m u ζ _ o a b => ?_⟩⟩
  · let f := j.toRingHom.comp (algebraMap (𝓞 F) ℂ)
    have i : ∀ a, ‖f a‖ ≤ 1 := fun a => w265827 (map_isIntegral_int f (Algebra.IsIntegral.isIntegral a))
    have := w676215 f i
    obtain ⟨r, t : ‖j _‖ < 1⟩ := v163401 (l := l) (v269580 f i) (show ‖f _‖ < 1 by simpa using (w268076 l l).2 dvd_rfl) (a := a)
      ((e _ (f1 (a - a ^ l).1.2)).2 (by
        have := (w.fr a.1.1).2 (w608183.w119390.w635405 ⟨w.ν, w.w173738⟩ (map_isIntegral_int (algebraMap F ℂ) a.isIntegral_coe))
        rwa [show w.σ a.1.1 = a.1.1 from (mem_fixingSubgroup_iff w509195).1 s _ a.1.2] at this))
    have t' : ‖j (τ _)‖ < 1 := ((w608183.w119390.v132842 j).iso τ c _).trans_lt t
    simp only [map_sub, map_intCast] at t t'
    exact w881442 t' t
  · obtain ⟨g, f⟩ := w034496 (x := j u) (y := j (ζ * u)) o (by rw [← map_pow, a, map_natCast])
      (by rw [← map_pow, mul_pow, a, b, one_mul, map_natCast])
    exact ⟨j.trans (g.toRingEquiv.trans j.symm), fun a => congrArg j.symm ((congrArg g (j.apply_symm_apply _)).trans (g.commutes a)),
      j.symm_apply_eq.2 f⟩
end w581521.w248003.B
