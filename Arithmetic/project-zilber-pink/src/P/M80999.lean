import P.M12435
import P.M02392
import P.M76441
import P.M82651
import P.M12715
import P.M41425
import P.M70241

set_option autoImplicit false
noncomputable section
namespace w581521.w367924
open Matrix Complex Module Polynomial NumberField w581521.L w581521.E.w344946 w581521.w926680.w682902
open W (v699051 w137743)
variable {D : w063846}

theorem w397363 (s : v699051 D) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K) (ρ : K →+* w427199 D.n ℚ),
    Set.range ρ = w137743 D ∧ finrank ℚ K ≤ D.n ∧ (discr K).natAbs ≤ (w825663 D.L ℤ).det.natAbs ^ finrank ℚ K ∧ (w825663 D.L ℤ).det ≠ 0 ∧
      ∀ b, IsIntegral ℤ b → ∃ A : w427199 D.n ℤ, A.map (Int.cast : ℤ → ℚ) = ρ ((w825663 D.L ℤ).det • b) := by
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 s.1).nonempty
  have f : IsField (v325187 D.L ℚ) := ⟨exists_pair_ne _, fun x y => Subtype.ext (w155052 D.mem x.2 y.2), fun {a} h =>
    let ⟨b, m, e⟩ := w847524 s a.2 fun z => h (Subtype.ext z)
    ⟨⟨b, m⟩, Subtype.ext e⟩⟩
  have e : w137743 D = v325187 D.L ℚ := Set.ext fun _ => w327887.symm
  obtain ⟨K, _, ρ, h⟩ : ∃ (K : Type) (_ : Field K) (ρ : K →+* w427199 D.n ℚ), ∀ ω, ω ∈ v325187 D.L ℚ ↔ ∃ x, ρ x = ω :=
    ⟨v325187 D.L ℚ, f.toField, (v325187 D.L ℚ).val.toRingHom, fun ω => ⟨fun h => ⟨⟨ω, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩⟩
  have : CharZero K := ρ.charZero
  have : FiniteDimensional ℚ K := Module.Finite.of_injective ρ.toRatAlgHom.toLinearMap ρ.injective
  have : NumberField K := {}
  have m : ∀ x, ρ x ∈ v325187 D.L ℚ := fun x => (h _).2 ⟨x, rfl⟩
  let z : w427199 D.n ℤ →+* w427199 D.n ℚ := (Int.castRingHom ℚ).mapMatrix
  have w174531 : ∀ A, IsIntegral ℤ (z A) := fun A => (Matrix.isIntegral A).map z.toIntAlgHom
  have w776711 : z (w825663 D.L ℤ) = w825663 D.L ℚ := Matrix.ext fun _ _ => rfl
  have d0 : (w825663 D.L ℤ).det ≠ 0 := fun q => w084195 (R := ℚ) D.mem (by rw [← w776711, ← RingHom.map_det, q, map_zero])
  have k : ∀ ξ : K, (∀ t, IsIntegral ℤ t → ∃ z : ℤ, Algebra.trace ℚ K (ξ * t) = z) → ∃ A, z A = ρ ((w825663 D.L ℤ).det • ξ) := fun ξ a => by
    have : ∀ i j, ∃ u : ℤ, (w825663 D.L ℚ * ρ ξ) i j = u := fun i j => by
      have c : ∀ i, ad D.L ℚ (Pi.single i 1) = z (D.L.c i) := fun i => by simp [ad, Pi.single_apply, z]
      obtain ⟨t, t1, t2⟩ := w851313 ρ (w174531 (D.L.c i * D.L.c j)) fun x => by
        rw [map_mul, ← c, ← c, ← mul_assoc, w327887.1 (m x), mul_assoc, w327887.1 (m x), mul_assoc]
      refine (a t t1).imp fun u hu => Eq.trans ?_ ((t2 ξ).trans hu)
      rw [map_mul, ← c, ← c, ← mul_assoc, w327887.1 (m ξ), mul_assoc, ← w112261 (m ξ), ← w891079, mulVec_mulVec]
      simp
    choose u hu using this
    refine ⟨(w825663 D.L ℤ).adjugate * of u, ?_⟩
    rw [map_mul, show z (of u) = z (w825663 D.L ℤ) * ρ ξ from Matrix.ext fun i j => (hu i j).symm, ← mul_assoc, ← map_mul, adjugate_mul,
      map_zsmul, map_one, map_zsmul, smul_mul_assoc, one_mul]
  have w269440 := Int.natAbs_le_of_dvd_ne_zero (w875185 _ fun ξ a => (k ξ a).elim fun A q =>
    (isIntegral_algHom_iff ρ.toIntAlgHom ρ.injective).1 (q ▸ w174531 A :)) (pow_ne_zero _ d0)
  rw [Int.natAbs_pow] at w269440
  refine ⟨K, inferInstance, inferInstance, ⟨fun w => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun x => ?_))⟩,
    ρ, e ▸ Set.ext fun ω => (h ω).symm, ?_, w269440, d0, fun b i => k b fun t a => (IsIntegrallyClosed.isIntegral_iff.1
      (Algebra.isIntegral_trace (i.mul a))).imp fun _ => Eq.symm⟩
  · have h1 : aeval x (ρ x).charpoly = 0 := ρ.injective (((aeval_algHom_apply ρ.toRatAlgHom x _).symm.trans
      (aeval_self_charpoly _)).trans (map_zero ρ).symm)
    have h2 : aeval (w.embedding x) (ρ x).charpoly = 0 := (aeval_algHom_apply w.embedding.toRatAlgHom x _).trans (by rw [h1, map_zero])
    rw [aeval_def, eval₂_eq_eval_map, ← charpoly_map, eval_charpoly,
      show (ρ x).map (algebraMap ℚ ℂ) = (w343542 (ρ x)).map ofReal from Matrix.ext fun _ _ => (ofReal_ratCast _).symm] at h2
    obtain ⟨r, e⟩ := w460782 (w396750 D.mem) (w211112 (w413334 (m x))) h2
    rw [ComplexEmbedding.conjugate_coe_eq, e, conj_ofReal]
  · exact (LinearMap.finrank_le_finrank_of_injective (f := (mulVecBilin ℚ ℚ).flip (1 : w295602 D.n ℚ) ∘ₗ ρ.toRatAlgHom.toLinearMap)
      ((injective_iff_map_eq_zero _).2 fun _ q => w744206 (ρ := ρ) q one_ne_zero)).trans_eq (finrank_fin_fun ℚ)
open w234091.w674209 in
theorem w489657 {M : ℕ} {γ : w473129 D.n} (d : 3 ∣ M) (h : γ ∈ D.w499190 M) : ∀ ω ∈ w137743 D, ω * w926680.w277309 γ = w926680.w277309 γ * ω := fun ω w => by
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : Fin D.n × Fin D.n => ω p.1 p.2
  choose u hu using hq
  let f : w427199 D.n ℤ →+* w427199 D.n ℚ := (Int.castRingHom ℚ).mapMatrix
  obtain ⟨z, hz⟩ : ∃ z, f z = q.1 • ω := ⟨of fun i j => u (i, j), Matrix.ext fun i j => hu (i, j)⟩
  have c : ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z := fun x => Matrix.map_injective (Int.cast_injective (α := ℚ)) (show f _ = f _ by
    rw [map_mul, map_mul, hz, smul_mul_assoc, mul_smul_comm, show f (ad D.L ℤ x) = ad D.L ℚ _ from w367924.w600122 (c := D.L.c) _ x, w])
  obtain ⟨a, b⟩ := ((w229411 D M).1 γ).1 h
  have k : ∀ z, w290879 (fun _ => γ.1) z (γ.1 * z * γ⁻¹.1) := fun z N _ => by rw [← map_mul, ← map_mul, mul_assoc _ _ γ.1, γ.inv_mul, mul_one]
  have := w902996 w234091.w207706 (w396750 D.mem) (u' := fun _ => γ⁻¹.1) (fun _ _ _ _ => w234091.w608540) (fun _ _ => γ.mul_inv ▸ w234091.w608540) (w234091.w825642 d b)
    {z | ∀ x, z * ad D.L ℤ x = ad D.L ℤ x * z} (fun z c => ⟨w180654 (w204346 c) _, _, fun x => by
      rw [mul_assoc, L.w954675.v308409 a.1 γ.mul_inv x, ← mul_assoc, mul_assoc _ z, c, ← mul_assoc, a.1, mulVec_mulVec, γ.mul_inv, one_mulVec,
        mul_assoc _ _ z, mul_assoc], k z⟩) z c _ (k z)
  have : z * γ.1 = γ.1 * z := by conv_lhs => rw [← this, mul_assoc, γ.inv_mul, mul_one]
  have := congrArg f this
  rw [map_mul, map_mul, hz, ← Int.cast_smul_eq_zsmul ℚ, smul_mul_assoc, mul_smul_comm] at this
  exact (smul_right_inj (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero q))).1 this

end w581521.w367924
