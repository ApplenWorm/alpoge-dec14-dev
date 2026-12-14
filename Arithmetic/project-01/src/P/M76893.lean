import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M11823
import P.M52004
import P.M50399
import P.M12672
import P.M01399

namespace w123946.w663529

open Complex w242173 w242173.K w217432 Polynomial Matrix

theorem w409110 {q : ℕ} [Fact q.Prime] {R : Subring w340002} {F : Type} [Field F] [Algebra (ZMod q) F]
    (ρ : R →+* F) (x : R) : IsAlgebraic (ZMod q) (ρ x) := by
  obtain ⟨p, p0, hp⟩ : IsAlgebraic ℤ (x : w340002) :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ w340002).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic _)
  have h1 : aeval (x : w340002) p.primPart = 0 := by
    rw [p.eq_C_content_mul_primPart, map_mul, aeval_C, mul_eq_zero] at hp
    refine hp.resolve_left ?_
    simpa [content_eq_zero_iff] using p0
  have h2 : aeval x p.primPart = 0 := Subtype.val_injective
    ((aeval_algHom_apply R.subtype.toIntAlgHom x _).symm.trans h1)
  refine ⟨p.primPart.map (algebraMap ℤ (ZMod q)), fun k => ?_, ?_⟩
  · have := p.isPrimitive_primPart (q : ℤ) ((C_dvd_iff_dvd_coeff _ _).2 fun i => by
      have := congrArg (coeff · i) k
      simp only [coeff_map, eq_intCast, coeff_zero] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 this)
    exact (Nat.prime_iff_prime_int.1 Fact.out).not_isUnit this
  · have := aeval_algHom_apply ρ.toIntAlgHom x p.primPart
    rw [h2, map_zero] at this
    rw [aeval_map_algebraMap]
    exact this

theorem w032077 {q : ℕ} [Fact q.Prime] {F : Type} [Field F] [Algebra (ZMod q) F]
    (e : w048350 →+* F) {y : F} (w761905 : IsIntegral (ZMod q) y) : ∃ x, e x = y := by
  obtain ⟨p, h1, -, h2⟩ := lifts_and_natDegree_eq_and_monic
    ((mem_lifts (f := Int.castRingHom (ZMod q)) _).2
      (map_surjective _ (ZMod.ringHom_surjective _) _)) (minpoly.monic w761905)
  have sp : (p.map (Int.castRingHom w048350)).Splits := by
    refine Splits.of_splits_map_of_injective (i := algebraMap w048350 w340002) Subtype.val_injective
      (IsAlgClosed.splits _) fun a ha => ⟨⟨a, p, h2, ?_⟩, rfl⟩
    have := (mem_roots'.1 ha).2
    rwa [Polynomial.map_map, IsRoot, eval_map, RingHom.ext_int (RingHom.comp _ _)
      (algebraMap ℤ w340002)] at this
  have w022064 : ((p.map (Int.castRingHom w048350)).map e).IsRoot y := by
    have := minpoly.aeval (ZMod q) y
    rw [← h1, aeval_def, eval₂_map] at this
    rwa [Polynomial.map_map, IsRoot, eval_map, RingHom.ext_int (RingHom.comp _ _)
      ((algebraMap (ZMod q) F).comp (Int.castRingHom _))]
  have ne := ((h2.map (Int.castRingHom w048350)).map e).ne_zero
  rw [← mem_roots ne, sp.roots_map_of_ne_zero ne, Multiset.mem_map] at w022064
  exact w022064.imp fun _ h => h.2

theorem v485645 {q : ℕ} [Fact q.Prime] (ε : w340002 →+* PadicAlgCl q) : ∃ (R : Subring w340002) (F : Type)
    (_ : Field F) (_ : IsAlgClosed F) (_ : CharP F q) (ρ : R →+* F) (e : w048350 →+* F),
    (∀ x, x ∈ R ↔ ‖ε x‖ ≤ 1) ∧ (∀ x : R, ρ x = 0 ↔ ‖ε x‖ < 1) ∧ Function.Surjective e := by
  obtain ⟨R, F, _, _, _, ρ, hR, hρ⟩ := w609128.v485645 ε
  let _ : Algebra (ZMod q) F := ZMod.algebra F q
  let F' := algebraicClosure (ZMod q) F
  have : IsAlgClosed F' := IsAlgClosure.isAlgClosed (ZMod q)
  have : CharP F' q := charP_of_injective_algebraMap (algebraMap (ZMod q) F').injective q
  let ρ' : R →+* F' := ρ.codRestrict F' fun x => mem_algebraicClosure_iff.2 (w409110 ρ x)
  let e₀ : w048350 →+* R := (algebraMap w048350 w340002).codRestrict R fun x =>
    (hR _).2 (w711555.w951591 (map_isIntegral_int ε x.2))
  exact ⟨R, F', inferInstance, inferInstance, inferInstance, ρ', ρ'.comp e₀, hR,
    fun x => Subtype.ext_iff.trans (hρ x), fun y =>
      w032077 (q := q) _ (Algebra.IsIntegral.isIntegral y)⟩

section
variable {n : Type}

variable [Fintype n]

end

variable {σ : RingAut ℂ} {M : ℕ}
end w123946.w663529
