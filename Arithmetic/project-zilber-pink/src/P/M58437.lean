import P.M89253
import P.M89270
import P.M44838
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w367924
open Matrix Module NumberField w581521.L w581521.E.w344946
open W (v699051 w137743)
open w692049 (w277309)
theorem w012382 : w926680.w536955 := fun n => ⟨(1 + (2 * (n * n) + 2) * (n * n)) * 2, fun D X hn s hX => by
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 s.1).nonempty
  have f : IsField (v325187 D.L ℚ) := ⟨exists_pair_ne _, fun x y => Subtype.ext (w155052 D.mem x.2 y.2), fun {a} h =>
    let ⟨b, m, e⟩ := w847524 s a.2 fun z => h (Subtype.ext z)
    ⟨⟨b, m⟩, Subtype.ext e⟩⟩
  have e : w137743 D = v325187 D.L ℚ := Set.ext fun _ => w327887.symm
  refine ⟨by rwa [e, Algebra.adjoin_eq], ?_⟩
  obtain ⟨K, _, ρ, h⟩ : ∃ (K : Type) (_ : Field K) (ρ : K →+* w427199 D.n ℚ), ∀ ω, ω ∈ v325187 D.L ℚ ↔ ∃ x, ρ x = ω :=
    ⟨v325187 D.L ℚ, f.toField, (v325187 D.L ℚ).val.toRingHom, fun ω => ⟨fun h => ⟨⟨ω, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.2⟩⟩
  have : CharZero K := ρ.charZero
  have : FiniteDimensional ℚ K := Module.Finite.of_injective ρ.toRatAlgHom.toLinearMap ρ.injective
  have : NumberField K := {}
  have m : ∀ x, ρ x ∈ v325187 D.L ℚ := fun x => (h _).2 ⟨x, rfl⟩
  have rk : finrank ℚ K ≤ n * n := (LinearMap.finrank_le_finrank_of_injective (f := ρ.toRatAlgHom.toLinearMap) ρ.injective).trans
    (by rw [finrank_matrix]; simpa using Nat.mul_le_mul hn hn)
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
  obtain ⟨b, hb⟩ := w608183.w119390.small K
  choose A hA using fun i => k (b i) fun t a => (IsIntegrallyClosed.isIntegral_iff.1
    (Algebra.isIntegral_trace ((hb i).1.mul a))).imp fun _ => Eq.symm
  refine ⟨Set.range A, e ▸ Set.Subset.antisymm ((Submodule.span_le (p := (v325187 D.L ℚ).toSubmodule)).2 ?_) fun ω q => ?_, ?_⟩
  · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact (congrArg (· ∈ v325187 D.L ℚ) (hA i)).mpr (m _)
  · obtain ⟨x, rfl⟩ := (h ω).1 q
    rw [← b.sum_repr x, map_sum]
    refine sum_mem (S := Submodule.span ℚ (w277309 '' Set.range A)) fun i _ => ?_
    rw [map_rat_smul]
    refine Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ ((Int.cast_ne_zero (α := ℚ)).2 d0)).1 ?_)
    rw [Int.cast_smul_eq_zsmul, ← map_zsmul, ← hA]
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, rfl⟩
  rintro _ ⟨i, rfl⟩ y hy v
  have r : (A i).map (Int.cast : ℤ → ℝ) = (ρ ((w825663 D.L ℤ).det • b i)).map (algebraMap ℚ ℝ) := by rw [← hA]; ext; simp [z]
  have c : (A i).map (Int.cast : ℤ → ℝ) ∈ v325187 D.L ℝ := r ▸ w413334 (m _)
  obtain ⟨P, P', d, u, q, w⟩ := w450089 (Q := D.w569409 y) (T := (A i).map Int.cast) (connectedComponentIn_subset _ _ hy).2 (by
    generalize (A i).map (Int.cast : ℤ → ℝ) = T at c
    have k : Tᵀ * w825663 D.L ℝ = w825663 D.L ℝ * T := w307637 fun u v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, w650234 c]
    have c' := (Commute.one_right T).add_right ((Commute.pow_right (w327887.1 c y) 2).smul_right (2 : ℝ))
    rw [w063846.w569409, mul_neg, neg_mul, ← mul_assoc, k, mul_assoc, mul_assoc, c'.eq])
  rw [w926680.w770535, w926680.w770535, q, w, pow_mul]
  refine w213170 u (fun j => ?_) v
  obtain ⟨φ, hφ⟩ := w623419 ρ _ u (by rw [← r, w, mul_assoc, mul_eq_one_comm.1 u, mul_one]) j
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hφ, map_zsmul, zsmul_eq_mul, norm_mul, Complex.norm_intCast, ← Int.cast_abs,
    ← Nat.cast_natAbs]
  exact (mul_le_mul_of_nonneg_left ((hb i).2 φ) (Nat.cast_nonneg _)).trans (by
    exact_mod_cast v764192 rk (by rw [Int.abs_eq_natAbs] at hX; exact_mod_cast hX) w269440)⟩
end w581521.w367924
