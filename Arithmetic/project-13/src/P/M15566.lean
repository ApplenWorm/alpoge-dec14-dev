import P.M21912

open scoped BigOperators ENNReal
noncomputable section
namespace w439130.w906888.v602443.w461137
open w357961 NumberField w439130.w906888 w439130.w906888.w682013 Matrix

private theorem w537122 (R : Type) [CommRing R] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : w837720 R (s * t) = w837720 R s * w837720 R t :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem w697077 (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] :
    w837720 R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem w981968 {F : Type} [Field F] {ι κ : Type} (t : Matrix κ ι ℤ) :
    v341367 (w837720 (𝓞 F) t) = w837720 F t := by
  ext k i
  simp [v341367, w837720]

variable {A₀ : v746865} {F : Type} [Field F] [NumberField F]

private theorem w827549 (B : w585747 A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ)
    (S : B.M.Sub ι) : 0 ≤ B.v918804 t S :=
  tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem w348801 (B : w585747 A₀ F) {ι κ : Type} [Fintype ι] [Fintype κ]
    (ℓ : Nat.Primes)
    (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : (B.w199037 ℓ S).map t ≤ B.w199037 ℓ (S.map (w837720 F t)) :=
  calc (B.w199037 ℓ S).map t = B.op ℓ (w837720 (𝓞 F) t) (B.w199037 ℓ S) := (B.w687794 ℓ t _).symm
    _ ≤ B.w199037 ℓ (S.map (v341367 (w837720 (𝓞 F) t))) := B.w432884 ℓ _ S
    _ = B.w199037 ℓ (S.map (w837720 F t)) := by rw [w981968]

private theorem w720447 (B : w585747 A₀ F) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ℓ : Nat.Primes)
    {u v : Matrix ι ι ℤ} (hvu : v * u = 1) (huv : u * v = 1) (S : B.M.Sub ι) :
    B.w199037 ℓ (S.map (w837720 F u)) ≤ (B.w199037 ℓ S).map u := by
  have h := w348801 B ℓ v (S.map (w837720 F u))
  rw [v747052.Sub.v708928, ← w537122, hvu, w697077, v747052.Sub.v117787] at h
  calc B.w199037 ℓ (S.map (w837720 F u)) = ((B.w199037 ℓ (S.map (w837720 F u))).map v).map u := by
        rw [v747052.Sub.v708928, huv, v747052.Sub.v117787]
    _ ≤ (B.w199037 ℓ S).map u := v747052.Sub.v146988 u h

private def w381272 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℤ := fromBlocks 1 1 0 1

private def w028712 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℤ := fromBlocks 1 (-1) 0 1

private theorem w078449 : w028712 * w381272 = 1 := by
  simp [w381272, w028712, fromBlocks_multiply]

private theorem w971720 : w381272 * w028712 = 1 := by
  simp [w381272, w028712, fromBlocks_multiply]

private theorem w119159 : w179921 Unit Unit * w381272 = fromCols 1 1 := by
  ext k (i | i) <;> simp [w381272, mul_apply, w179921]

private theorem w795139 (R : Type) [CommRing R] : w837720 R w381272 = fromBlocks 1 1 0 1 := by
  ext (k | k) (i | i) <;> simp [w381272, w837720]

private theorem w351798 (R : Type) [CommRing R] :
    w837720 R (fromCols (1 : Matrix Unit Unit ℤ) 1) =
        (fromCols 1 1 : Matrix Unit (Unit ⊕ Unit) R) := by
  ext i (j | j) <;> simp [w837720]

private theorem w657160 {R : Type} [CommRing R] {W : Type} [AddCommGroup W] [Module R W]
    (x : Unit → W) :
    v089970 W (w837720 R (w788089 Unit Unit)) x = Sum.elim (0 : Unit → W) x := by
  ext (i | k) <;> simp [w830422, w788089, w837720]

private theorem w936415 (B : w585747 A₀ F) (S S' : B.M.Sub Unit) :
    ((S.w530411 S').map (w837720 F w381272)).map (w837720 F (w179921 Unit Unit)) = S ⊔ S' := by
  rw [v747052.Sub.v708928, ← w537122, w119159, w351798, v747052.Sub.w182493,
      v747052.Sub.v117787,
    v747052.Sub.v117787]

private theorem w407138 (B : w585747 A₀ F) (S S' : B.M.Sub Unit) :
    ((S.w530411 S').map (w837720 F w381272)).v663963 (w837720 F (w788089 Unit Unit)) = S ⊓ S' :=
        v747052.Sub.w998530 fun y => by
  simp only [v747052.Sub.v205885, v747052.Sub.v501117, v747052.Sub.v695908, v747052.Sub.w509559, w657160,
      w795139,
    w458368, v834731, w237600, zero_add]
  constructor
  · rintro ⟨x, ⟨h, h'⟩, e⟩
    have e₁ : ((fun i => x (.inl i)) + fun i => x (.inr i)) = 0 :=
        funext fun i => congrFun e (.inl i)
    obtain rfl : (fun i => x (.inr i)) = y := funext fun i => congrFun e (.inr i)
    exact ⟨eq_neg_of_add_eq_zero_right e₁ ▸ S.1.neg_mem h, h'⟩
  · rintro ⟨h, h'⟩
    refine ⟨Sum.elim (-y) y, ⟨S.1.neg_mem h, h'⟩, ?_⟩
    ext (i | i) <;> simp

private theorem w184431 (B : w585747 A₀ F) (ℓ : Nat.Primes) (S S' : B.M.Sub Unit)
    (h : B.w546686 ℓ (w179921 Unit Unit) ((S.w530411 S').map (w837720 F w381272)) ≠ ∞) :
    B.w640768 ℓ S S' ≤ (B.w546686 ℓ (w179921 Unit Unit) ((S.w530411 S').map (w837720 F w381272))).toReal := by
  have hle : (B.w199037 ℓ ((S.w530411 S').map (w837720 F w381272))).map (w179921 Unit Unit) ≤
      B.w199037 ℓ S ⊔ B.w199037 ℓ S' :=
    calc (B.w199037 ℓ ((S.w530411 S').map (w837720 F w381272))).map (w179921 Unit Unit)
        ≤ ((B.w199037 ℓ (S.w530411 S')).map w381272).map (w179921 Unit Unit) :=
          v747052.Sub.v146988 _ (w720447 B ℓ w078449 w971720 _)
      _ = B.w199037 ℓ S ⊔ B.w199037 ℓ S' := by
          rw [v747052.Sub.v708928, w119159, B.w789482, v747052.Sub.w182493, v747052.Sub.v117787,
              v747052.Sub.v117787]
  unfold w585747.w546686 at h ⊢
  rw [w936415] at h ⊢
  exact ENNReal.toReal_mono h (w924590.w895721 _ _ hle)

private theorem w656627 (B : w585747 A₀ F) (S S' : B.M.Sub Unit)
    (h : B.w752167 (w179921 Unit Unit) ((S.w530411 S').map (w837720 F w381272)) ≠ ∞) :
    B.v759745 S S' ≤ B.v918804 (w179921 Unit Unit) ((S.w530411 S').map (w837720 F w381272)) := by
  have fin : ∀ ℓ : Nat.Primes, B.w546686 ℓ (w179921 Unit Unit)
      ((S.w530411 S').map (w837720 F w381272)) ≠ ∞ := by
    intro ℓ htop
    have hℓ : ENNReal.ofReal (Real.log ℓ) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))).ne'
    exact ENNReal.ne_top_of_tsum_ne_top h ℓ (by rw [htop, ENNReal.mul_top hℓ])
  have hsum : Summable fun ℓ : Nat.Primes =>
      Real.log ℓ * (B.w546686 ℓ (w179921 Unit Unit) ((S.w530411 S').map (w837720 F w381272))).toReal := by
    have := ENNReal.summable_toReal h
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] using this
  have hle : ∀ ℓ : Nat.Primes, Real.log ℓ * B.w640768 ℓ S S' ≤
      Real.log ℓ * (B.w546686 ℓ (w179921 Unit Unit) ((S.w530411 S').map (w837720 F w381272))).toReal :=
          fun ℓ =>
    mul_le_mul_of_nonneg_left (w184431 B ℓ S S' (fin ℓ)) (Real.log_natCast_nonneg _)
  have w201631 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * B.w640768 ℓ S S' := fun ℓ =>
    mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  exact Summable.tsum_le_tsum hle (hsum.of_nonneg_of_le w201631 hle) hsum

private theorem w122232 : v232916 w381272 ≤ 1 :=
  Finset.sup_le fun p _ => by rcases p with ⟨k | k, i | i⟩ <;> simp [w381272]

private theorem w337238 : w522081 w381272 ≤
    Real.log (1 + (2 : ℕ)) + Real.log (1 + (1 : ℕ)) := by
  have e : w381272 = fromRows (fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (fromCols (0 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ)) := rfl
  have h₁ := w748890.w126189 (g := fromCols (1 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (n := 2) fun k =>
    ⟨{.inl k, .inr k}, Finset.card_le_two, by rintro (i | i) <;> simp⟩
  have h₂ := w748890.w126189 (g := fromCols (0 : Matrix Unit Unit ℤ) (1 : Matrix Unit Unit ℤ))
      (n := 1) fun k =>
    ⟨{.inr k}, (Finset.card_singleton _).le, by rintro (i | i) <;> simp⟩
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at h₁ h₂
  rw [e, w748890.w798173]
  exact_mod_cast add_le_add h₁ h₂

theorem w540713 : w230433 := by
  intro A S S' hS hS'
  have hX : A.B.v968609 (S.w530411 S') := v747052.v968609.w530411 hS hS'
  have w711106 : A.B.v968609 ((S.w530411 S').map (w837720 A.F w381272)) := v747052.v968609.map _ hX
  have inj : Function.Injective w381272.mulVec := fun x y e => by
    have := congrArg w028712.mulVec e
    simpa [mulVec_mulVec, w078449] using this
  have w102701 := A.dg.w373349 w381272 _ hX inj
  have w469651 := A.dg.cut _ w711106
  rw [w936415, w407138] at w469651
  rw [A.dg.w530411 _ _ hS hS'] at w102701
  have w240723 := w827549 A.B w381272 (S.w530411 S')
  have w500391 := w656627 A.B S S' (A.dg.summable (w179921 Unit Unit) _ w711106)
  have hnorm : Real.log (v232916 w381272) ≤ 0 :=
    Real.log_nonpos (Nat.cast_nonneg _) (by exact_mod_cast w122232)
  have hlg := mul_nonpos_of_nonneg_of_nonpos (w322504.w847496 (S.w530411 S')) hnorm
  have hrows := w337238
  have w280941 : Real.log (1 + (2 : ℕ)) ≤ 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have w460442 : Real.log (1 + (1 : ℕ)) = Real.log 2 := by norm_num
  have w565046 := Real.log_two_lt_d9
  simp only [Fintype.card_sum, Fintype.card_unit] at w469651
  simp only [v166225.v957260]
  push_cast at w469651
  linarith

end w439130.w906888.v602443.w461137
