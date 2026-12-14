import Mathlib
import P.M96860

set_option autoImplicit false
noncomputable section
namespace w581521.w851932
open Matrix Polynomial w063846
open w692049 (w793557 w277309 Eqv v080436 w269440)

theorem w385656 {R : Set ℂ} {P : ℚ[X]} (h : w068089 R P) (T : ℕ) : w068089 R (P ^ T) := fun a m =>
  ⟨by rw [map_pow]; exact pow_ne_zero _ (h a m).1, fun b w841755 w048111 => by
    rw [map_pow, map_pow, map_pow, (h a m).2 b w841755 w048111, mul_pow]⟩

theorem w534114 {A : Type} [Ring A] [Algebra ℚ A] {a y : A} (h : Commute a y) (P : ℚ[X]) :
    Commute a (aeval y P) := by
  refine Polynomial.induction_on P (fun c => ?_) (fun P Q hP hQ => ?_) (fun k c _ => ?_)
  · rw [aeval_C]; exact (Algebra.commutes c a).symm
  · rw [map_add]; exact hP.add_right hQ
  · rw [map_mul, map_pow, aeval_C, aeval_X]; exact (show Commute a (algebraMap ℚ A c) from (Algebra.commutes c a).symm).mul_right (h.pow_right _)

theorem w695908 {m : ℕ} {F : Type} [Field F] [Algebra ℚ F] (M : w427199 m ℚ) (P : ℚ[X]) :
    (aeval M P).map (Rat.cast : ℚ → F) = aeval (M.map (Rat.cast : ℚ → F)) P := by
  have h : ∀ N : w427199 m ℚ, N.map (Rat.cast : ℚ → F) = (Algebra.ofId ℚ F).mapMatrix N := fun N => by
    ext i j; exact (eq_ratCast (algebraMap ℚ F) (N i j)).symm
  rw [h, h, aeval_algHom_apply]

theorem w199345 {m : ℕ} {F : Type} [Field F] [CharZero F] (M : w427199 m ℚ) (k : ℕ) :
    (M ^ k).map (Rat.cast : ℚ → F) = (M.map (Rat.cast : ℚ → F)) ^ k := map_pow (Rat.castHom F).mapMatrix M k

theorem w721987 {m : ℕ} {F : Type} [Field F] [Algebra ℚ F] (G : w427199 m F) (P : ℚ[X]) (f w929975 T : ℕ)
    (hB : aeval (G ^ f) P ^ f = (G ^ f) ^ w929975) (hd : IsUnit (aeval (G ^ f) P).det)
    (hT : ∀ ζ : w427199 m F, ζ ^ f = 1 → ζ ^ T = 1) : aeval (G ^ f) P ^ T = G ^ (w929975 * T) := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).2 hd
  have c1 : Commute (G ^ w929975) (u : w427199 m F) := by
    rw [hu]; exact (w534114 ((Commute.refl G).pow_right f) P).pow_left w929975
  have c2 := c1.units_inv_right
  have inv : ∀ k : ℕ, (u : w427199 m F) ^ k * (↑u⁻¹ : w427199 m F) ^ k = 1 := fun k => by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one]
  have inv' : ∀ k : ℕ, (↑u⁻¹ : w427199 m F) ^ k * (u : w427199 m F) ^ k = 1 := fun k => by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one]
  have z := hT (G ^ w929975 * ↑u⁻¹) (by rw [c2.mul_pow, ← pow_mul, mul_comm w929975 f, pow_mul, ← hB, ← hu, inv])
  rw [c2.mul_pow] at z
  rw [← hu, pow_mul]
  calc (u : w427199 m F) ^ T = 1 * (u : w427199 m F) ^ T := (one_mul _).symm
    _ = (G ^ w929975) ^ T * (↑u⁻¹ : w427199 m F) ^ T * (u : w427199 m F) ^ T := by rw [z]
    _ = (G ^ w929975) ^ T := by rw [mul_assoc, inv', mul_one]

theorem w387548 : w533332 := by
  intro w332982 w243998 w560527 D r₀ w575353
  obtain ⟨w929975, w373165, hA⟩ := w243998 D.n
  have hT : ∀ q : Nat.Primes, ∃ c, 0 < c ∧ ∀ (ζ : w427199 D.n ℚ_[q.1]) (e : ℕ), 0 < e → ζ ^ e = 1 → ζ ^ c = 1 :=
    fun q => w560527 D.n q.1
  choose w908345 w064973 w251034 using hT
  let T := ∏ q ∈ Finset.range (r₀ + 1), (if h : q.Prime then w908345 ⟨q, h⟩ else 1)
  have w744651 : 0 < T := Finset.prod_pos fun q _ => by
    by_cases h : q.Prime
    · rw [dif_pos h]; exact w064973 _
    · rw [dif_neg h]; exact one_pos
  have w842519 : ∀ q : Nat.Primes, q.1 ∣ r₀ → w908345 q ∣ T := fun q hq => by
    have := Finset.dvd_prod_of_mem (fun q => if h : q.Prime then w908345 ⟨q, h⟩ else 1)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd w575353 hq)))
    rwa [dif_pos q.2] at this
  refine ⟨w929975 * T, mul_pos w373165 w744651, fun p _ x 𝔱 δ' g f w085608 w382937 it _ _ hg => ?_⟩
  have e : ∀ a, w343542 δ' *ᵥ w729349 a = w729349 (δ' *ᵥ a) := fun a =>
    funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) δ' a i).symm
  have fx : w343542 δ' *ᵥ x = x := by
    have : Submodule.span ℝ (w729349 '' (𝔱 : Set (w295602 D.n ℚ))) ≤ LinearMap.eqLocus (w343542 δ').mulVecLin LinearMap.id :=
      Submodule.span_le.2 (by
        rintro _ ⟨a, ha, rfl⟩
        exact LinearMap.mem_eqLocus.2 ((e a).trans (congrArg w729349 (it.2.2 a ha))))
    exact LinearMap.mem_eqLocus.1 (this w382937.1.2.2)
  obtain ⟨-, sep, -, hP⟩ := w332982 D x w382937.1.1 δ' it.1.1 it.2.1 fx
  have hp : p.Prime := Fact.out
  have ev : ∀ q : {q : Nat.Primes // q.1 ≠ p},
      ((Pi.evalRingHom (fun q : {q : Nat.Primes // q.1 ≠ p} => ℚ_[q.1.1]) q).mapMatrix g) ^ f =
        δ'.map (Rat.cast : ℚ → ℚ_[q.1.1]) := fun q =>
    (map_pow (Pi.evalRingHom (fun q : {q : Nat.Primes // q.1 ≠ p} => ℚ_[q.1.1]) q).mapMatrix g f).symm.trans
      (congrArg (fun m => m.map (· q)) hg)
  obtain ⟨P, hPe, w022361⟩ := hA δ' f p w085608 hp.pos sep it.2.1 fun l _ hl =>
    ⟨_, ev ⟨⟨l, Fact.out⟩, fun h => hl ⟨1, ((mul_one l).trans h).symm⟩⟩⟩
  have d1 : (aeval δ' P).det ≠ 0 := fun h => it.2.1 ((pow_eq_zero_iff w373165.ne').1
    (by rw [← det_pow, ← hPe, det_pow, h, zero_pow w085608.ne']))
  obtain ⟨iso, fix⟩ := hP (P ^ T) (w385656 w022361 T)
  rw [map_pow] at iso fix
  refine ⟨aeval δ' P ^ T, ⟨iso.2.2, ?_, fun a ha => fix a (it.2.2 a ha)⟩, ?_, fun q hq => ?_⟩
  · rw [det_pow]; exact pow_ne_zero _ d1
  · rw [← pow_mul, mul_comm T f, pow_mul, hPe, ← pow_mul]
  obtain ⟨G, hG, w568790⟩ : ∃ G : w427199 D.n ℚ_[q.1.1], G ^ f = δ'.map (Rat.cast : ℚ → ℚ_[q.1.1]) ∧
      ∀ k, (g ^ k).map (· q) = G ^ k :=
    ⟨_, ev q, fun k => map_pow (Pi.evalRingHom (fun q : {q : Nat.Primes // q.1 ≠ p} => ℚ_[q.1.1]) q).mapMatrix g k⟩
  have hB : (aeval δ' P).map (Rat.cast : ℚ → ℚ_[q.1.1]) = aeval (G ^ f) P := by
    rw [w695908, ← hG]
  have hBf : aeval (G ^ f) P ^ f = (G ^ f) ^ w929975 := by
    rw [← hB, hG]
    exact (w199345 _ _).symm.trans ((congrArg (fun M => M.map (Rat.cast : ℚ → ℚ_[q.1.1])) hPe).trans (w199345 _ _))
  have hd : IsUnit (aeval (G ^ f) P).det := isUnit_iff_ne_zero.2 fun h => d1 (by
    rw [← hB] at h
    exact (map_eq_zero (Rat.castHom ℚ_[q.1.1])).1 (((Rat.castHom ℚ_[q.1.1]).map_det _).trans h))
  show (aeval δ' P ^ T).map (Rat.cast : ℚ → ℚ_[q.1.1]) = (g ^ (w929975 * T)).map (· q)
  rw [w568790, w199345, hB]
  exact w721987 G P f w929975 T hBf hd fun ζ h => by
    obtain ⟨s, hs⟩ := w842519 q.1 hq
    rw [hs, pow_mul, w251034 q.1 ζ f w085608 h, one_pow]

end w581521.w851932
