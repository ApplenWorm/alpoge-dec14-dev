import P.M03519
import P.M53612
import P.M69088

set_option autoImplicit false
noncomputable section
namespace w581521.w323815
open Matrix Polynomial w581521.w380013 w581521.w380013.K w581521.w380013.H Complex
open w933418 (w940399 v159054 v083616 v921748)
variable {D : w063846} {c : w295602 D.n ℝ} {𝔱 : w508236 D.n} {δ : w427199 D.n ℚ}

theorem w029846 (T : Finset ℂ) (h : ∀ t ∈ T, IsAlgebraic ℚ t) : ∃ N : ℕ, 0 < N ∧ ∀ p (v : v921748 p), p.Prime → ¬ p ∣ N → ∀ t ∈ T, t ∈ v.V := by
  choose! y w253539 i using fun t m => ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (h t m)).exists_integral_multiple
  refine ⟨∏ t ∈ T, (y t).natAbs, Finset.prod_pos fun t m => Int.natAbs_pos.2 (w253539 t m), fun p v hp n t m => ?_⟩
  obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 fun d =>
    n ((Int.natCast_dvd.1 d).trans (Finset.dvd_prod_of_mem _ m))
  obtain ⟨z, q⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((i t m).tower_top (A := v.V))
  obtain ⟨w, u⟩ := ((IsLocalRing.isUnit_or_isUnit_of_add_one (a := (a : v.V) * p) (b := b * y t) (by
    exact_mod_cast e)).resolve_left fun u => (v.V.valuation_lt_one_iff _).2 v.lt (isUnit_of_mul_isUnit_right u)).exists_left_inv
  rw [← one_mul t, show (1 : ℂ) = w * (b * y t) from (congrArg Subtype.val u).symm, mul_assoc, mul_assoc, ← zsmul_eq_mul t, ← q]
  exact mul_mem w.2 (mul_mem (intCast_mem _ b) z.2)
theorem w828527 (h : c ∈ w398963 𝔱) (f : ∀ a ∈ 𝔱, δ *ᵥ a = a) : v159054 δ c = c := (Submodule.span_le (p := LinearMap.eqLocus (mulVecLin _) .id)).2
  (Set.forall_mem_image.2 fun a m => funext fun i => ((Rat.castHom ℝ).map_mulVec δ a i).symm.trans (congrArg _ (congrFun (f a m) i))) h
theorem w021575 {s : w933418.v088177} {E z μ a} (X : c ∈ D.X) (f : w933418.Frame s c E) (e : D.w046811 c *ᵥ z = μ • z) (n : (E *ᵥ z) a ≠ 0) :
    ∃ k : ℤ, I * μ = k ∧ 1 ≤ k + (s.w a : ℕ) := by
  have z0 : z ≠ 0 := fun q => n (by rw [q, mulVec_zero]; rfl)
  have e2 : D.w046811 c ^ 2 *ᵥ z = (μ * μ) • z := by rw [sq, ← mulVec_mulVec, e, mulVec_smul, e, smul_smul]
  have w694113 := congrArg (· *ᵥ z) (show D.w046811 c ^ 3 = -D.w046811 c from L.w178239 (connectedComponentIn_subset _ _ X))
  simp only [pow_succ' _ 2, ← mulVec_mulVec, e2, mulVec_smul, neg_mulVec, e, smul_smul, ← neg_smul] at w694113
  have r : ∀ P : w427199 D.n ℂ, E a ⬝ᵥ P *ᵥ z = E a ᵥ* P ⬝ᵥ z := fun P => dotProduct_mulVec _ _ _
  have w := (s.w a).2
  obtain h | h | h : μ = 0 ∨ μ = I ∨ μ = -I := by
    simp only [← sub_eq_zero (b := I), ← add_eq_zero_iff_eq_neg, ← mul_eq_zero]
    linear_combination smul_left_injective ℂ z0 w694113 - μ * I_mul_I
  · refine ⟨0, by simp [h], by_contra fun l => n ?_⟩
    have := r (D.pm c)
    rw [(f.2.2.2.2 a).2 (Fin.ext (by simp only [Fin.val_zero]; omega)), w063846.pm, smul_mulVec, sub_mulVec, smul_mulVec, e, e2, h] at this
    exact this.symm.trans (by simp)
  · refine ⟨-1, by simp [h], by_contra fun l => n ?_⟩
    have := r (D.v132842 c)
    rw [(f.2.2.2.2 a).1 (fun q => by rw [q] at l; exact l (by decide)), w063846.v132842, neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, e, e2, h,
      smul_smul, I_mul_I, ← add_smul, smul_smul, ← neg_smul, zero_dotProduct] at this
    norm_num at this
    exact this
  · exact ⟨1, by simp [h], by omega⟩
theorem w502884 (sep : w851932.w973852) (w109143 : w851932.w851079) : w836032 := fun D c 𝔱 b => by
  classical
  obtain ⟨δ₀, ⟨⟨h1, h2, h3⟩, -, s, -⟩, t, P, hP⟩ := sep D 𝔱 c ⟨b.1, fun a => (b.2.1 a).trans (forall₂_congr fun a' _ => by
    rw [L.w605519, neg_eq_zero])⟩
  have f₀ := w828527 b.1.2.2 h3
  have w766565 := b.1.1
  have i := mul_nonsing_inv _ h2.isUnit
  have h4 := (w109143 D c b.1.1 δ₀⁻¹ (L.w954675.v308409 h1.1 i) (isUnit_nonsing_inv_det _ h2.isUnit).ne_zero (w828527 b.1.2.2 fun a m => by
    rw [← h3 a m, mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec, h3 a m])).1.2.2
  obtain ⟨d₁, A₁, p1, -, a1⟩ := w876982 (p := 2) ∅ one_pos (α := δ₀) nofun
  obtain ⟨d₂, A₂, p2, -, a2⟩ := w876982 (p := 2) ∅ one_pos (α := δ₀⁻¹) nofun
  have al : ∀ b ∈ w025910 δ₀, IsAlgebraic ℚ b := fun b m => ⟨_, w251442 _, w509458.1 m⟩
  obtain ⟨N, w314287, hN⟩ := w029846 (w025910 δ₀ ∪ Finset.image₂ (fun x y => (x - y)⁻¹) (w025910 δ₀) (w025910 δ₀)) (Finset.forall_mem_union.2 ⟨al,
    Finset.forall_mem_image₂.2 fun x m y m' => ((al x m).sub (al y m')).inv⟩)
  have z : ∀ (k d : ℕ) A (α : w427199 D.n ℚ), (d : ℚ) • α = ((1 : ℕ) : ℚ) • w692049.w277309 A → ∃ A, w692049.w277309 A = ((k * d : ℕ) : ℚ) • α := fun k d A α e =>
    ⟨k • A, by rw [Nat.cast_mul, mul_smul, e]; ext; simp [w692049.w277309, -nsmul_eq_mul]⟩
  refine ⟨N * d₂ * d₁, δ₀, w991203.2 ⟨by positivity, i, h1, h4, z _ _ _ _ a1, mul_right_comm N d₁ d₂ ▸ z _ _ _ _ a2⟩, f₀,
    fun p v m δ hp n ⟨⟨j, u⟩, w780697, _, w991243⟩ => ⟨w828527 b.1.2.2 w780697, fun σ E k f q => ?_⟩⟩
  obtain ⟨hS, hD⟩ := Finset.forall_mem_union.1 (hN p v hp fun d => n ((d.mul_right _).mul_right _))
  obtain ⟨Q, rfl⟩ := t δ ⟨u.2.1, (isUnit_det_of_right_inverse (w518282 u)).ne_zero, w780697⟩
  have cm : ∀ t ∈ v.V, C t ∈ (mapRingHom v.V.subtype).range := fun t m => ⟨C ⟨t, m⟩, map_C _⟩
  have : ∀ r : ℂ → ℂ, ∃ R : v.V[X], R.map v.V.subtype = Lagrange.interpolate (w025910 δ₀) id fun b => if r b ∈ v.V then r b else 0 :=
    fun r => show _ ∈ (mapRingHom v.V.subtype).range from Lagrange.interpolate_apply (w025910 δ₀) id _ ▸ sum_mem fun x m =>
      mul_mem (cm _ (by split_ifs <;> simp [*])) (prod_mem fun y m' => have := Finset.mem_of_mem_erase m'
        mul_mem (cm _ (Finset.forall_mem_image₂.1 hD x m y this)) (sub_mem ⟨X, map_X _⟩ (cm _ (hS y this))))
  choose R hR using fun w : Fin 3 => this fun b => p * aeval b Q / p ^ (2 - w : ℕ)
  have it : ∀ R : v.V[X], v.V.subtype.mapMatrix (aeval k R) * E = E * aeval (v083616 δ₀) (R.map v.V.subtype) := fun R => by
    induction R using Polynomial.induction_on with
    | C a => ext; simp [algebraMap_eq_diagonal, diagonal_map, mul_comm]
    | add _ _ a a' => simp only [map_add, Polynomial.map_add, Matrix.add_mul, Matrix.mul_add, a, a']
    | monomial j a h =>
      rw [pow_succ', mul_left_comm, map_mul, map_mul, Polynomial.map_mul, map_mul (aeval (v083616 δ₀)), Matrix.mul_assoc, h, map_X, aeval_X, aeval_X,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, q]
      rfl
  refine ⟨of fun a a' => aeval k (R (σ.w a)) a a', show (p : ℂ) • (E * v083616 _) = v.V.subtype.mapMatrix (_ * _) * E from mulVec_injective
    (funext ((w084669 s).ext (f := mulVecLin _) (f' := mulVecLin _) fun b m z e => funext fun a => ?_))⟩
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have e1 : v083616 (aeval δ₀ Q) *ᵥ z = _ := w087108 e Q
  have e2 := congrFun (congrArg (· *ᵥ z) (it (R (σ.w a)))) a
  simp only [← mulVec_mulVec, w047870 (A := v083616 δ₀) e, hR, coe_aeval_eq_eval, mulVec_smul, Pi.smul_apply, smul_eq_mul,
    show eval b _ = _ from Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) m] at e2
  rw [mulVecLin_apply, mulVecLin_apply, smul_mulVec, ← mulVec_mulVec, e1, mulVec_smul, map_mul,
    RingHom.mapMatrix_apply, diagonal_map (map_zero _)]
  erw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal]
  refine Eq.trans ?_ (congrArg (_ * ·) e2).symm
  by_cases n : (E *ᵥ z) a = 0
  · simp [n]
  obtain ⟨κ, w456038, w475049⟩ := w021575 w766565 f (hP ▸ w047870 (A := v083616 δ₀) e P) n
  have := w991243 z κ _ (fun q => n (by rw [q, mulVec_zero]; rfl)) (by
    rw [L.w758509, smul_mulVec, ← w456038, mul_smul, ← w047870 (A := v083616 δ₀) e P, ← hP]; rfl) e1
  have v0 := (Valuation.pos_iff v.V.valuation).2 p0
  have w := (σ.w a).2
  rw [if_pos ((v.V.valuation_le_one_iff _).1 (by
    rw [map_div₀, map_mul, map_pow, this, ← zpow_one_add₀ v0.ne', ← zpow_natCast, ← zpow_sub₀ v0.ne']
    exact zpow_le_one₀ v0 v.lt.le (by omega)))]
  simp only [Pi.smul_apply, smul_eq_mul, map_pow, map_natCast]
  field_simp

end w581521.w323815
