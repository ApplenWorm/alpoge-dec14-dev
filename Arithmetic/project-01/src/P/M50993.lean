import P.M58408
import P.M55384

noncomputable section
namespace w439130.w906888
open w357961 NumberField Module v896959

variable {A : v746865} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : w493996 A.tow058570 𝔽 ω) {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι)

theorem w925491 {a : 𝓞 𝔽} (ha : a ≠ 0) : v746865.w373349 (w404150 ω ι a) (E.st.e ι S) = E.st.e ι S := by
  have ha' : (a : 𝔽) ≠ 0 := by exact_mod_cast ha
  rw [v746865.w373349, w308732 ω E.b E.b_eq (ι := ι), ← E.st.map, v747052.Sub.w583701 (IsUnit.mk0 _ ha'),
    v747052.Sub.v117787]

private theorem w329492 {a : 𝓞 𝔽} (ha : a ≠ 0) :
    v747052.Sub.v663963 (w837720 ℚ (w404150 ω ι a)) (⊥ : A.M.Sub (ι × Fin (finrank ℚ 𝔽))) = ⊥ := by
  obtain ⟨b, hb⟩ : a ∣ ((Algebra.norm ℤ a : ℤ) : 𝓞 𝔽) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 𝔽) a
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have hN : ((Algebra.norm ℤ a : ℤ) : ℚ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.2 ha
  have hinv : w837720 ℚ (w404150 ω ι b) * w837720 ℚ (w404150 ω ι a) =
      ((Algebra.norm ℤ a : ℤ) : ℚ) • (1 : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℚ) := by
    have hm : w837720 ℚ (w404150 ω ι b * w404150 ω ι a) =
        w837720 ℚ (w404150 ω ι b) * w837720 ℚ (w404150 ω ι a) := Matrix.map_mul (f := Int.castRingHom ℚ)
    rw [← hm, ← w580484, mul_comm, ← hb, w207995]
    ext i j
    simp only [w837720, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  refine le_bot_iff.1 ?_
  calc v747052.Sub.v663963 (w837720 ℚ (w404150 ω ι a)) (⊥ : A.M.Sub (ι × Fin (finrank ℚ 𝔽)))
      ≤ v747052.Sub.v663963 (w837720 ℚ (w404150 ω ι a)) (v747052.Sub.v663963 (w837720 ℚ (w404150 ω ι b)) ⊥) :=
        v747052.Sub.v698166 _ bot_le
    _ = ⊥ := by
        rw [v747052.Sub.v915491, hinv, v747052.Sub.w956577 (IsUnit.mk0 _ hN), v747052.Sub.w814341]

theorem w058238 (ℓ : Nat.Primes) {a b : 𝓞 𝔽} (ha : a ≠ 0) (hb : b ≠ 0) :
    A.w546686 ℓ (w404150 ω ι (a * b)) (E.st.e ι S) =
      A.w546686 ℓ (w404150 ω ι a) (E.st.e ι S) + A.w546686 ℓ (w404150 ω ι b) (E.st.e ι S) := by
  have h := v746865.w084943 ℓ (w404150 ω ι a) (w404150 ω ι b) (E.st.e ι S)
  rw [w925491 E S hb, v746865.v569334, w329492 ha, inf_bot_eq, v746865.w422231,
    (A.pl ℓ).T.w644840 bot_le, add_zero, ← w580484] at h
  exact h

theorem w458846 (ℓ : Nat.Primes) {q : ℤ} (hq : q ≠ 0) :
    A.w546686 ℓ (w404150 ω ι (q : 𝓞 𝔽)) (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ q * (finrank ℚ 𝔽 * w322504.w553964 S)) := by
  have h1 : w837720 ℚ (1 : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ) = 1 := by
    ext i j
    simp [w837720, Matrix.one_apply]
  rw [w207995, v746865.w374005 ℓ hq, v746865.w299091 ℓ (Matrix.one_mul 1), zero_add, v746865.w373349, h1,
    v747052.Sub.v117787, E.st.w553964, Fintype.card_fin]

theorem w497228 (hS : A.v968609 (E.st.e ι S)) (ℓ : Nat.Primes) (a : 𝓞 𝔽) :
    A.w546686 ℓ (w404150 ω ι a) (E.st.e ι S) ≠ ⊤ := by
  obtain ⟨d⟩ := w378748 A
  exact v746865.w892656 ℓ (d.summable _ _ hS)

theorem w443765 (char : w958682) (hS : A.v968609 (E.st.e ι S)) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    A.v918804 (w404150 ω ι a) (E.st.e ι S) = finrank ℚ 𝔽 * w322504.w553964 S * w370835 a := by
  obtain ⟨d⟩ := w378748 A
  have hlg : w322504.w553964 (E.st.e ι S) = finrank ℚ 𝔽 * w322504.w553964 S := by rw [E.st.w553964, Fintype.card_fin]
  obtain ⟨C₁, hC₁⟩ := w286182 ω (ι := ι)
  set κ := ι × Fin (finrank ℚ 𝔽)
  set C : ℝ := w322504.w553964 (E.st.e ι S) * C₁ + Fintype.card κ * Real.log (1 + Fintype.card κ)
  rw [← hlg]
  refine char 𝔽 (fun x => A.v918804 (w404150 ω ι x) (E.st.e ι S)) (w322504.w553964 (E.st.e ι S)) C (w322504.w847496 _) ?_ ?_ ?_ a ha
  · intro x y hx hy
    simp only [v746865.v918804]
    rw [← (v746865.w337974 (d.summable _ _ hS)).tsum_add (v746865.w337974 (d.summable _ _ hS))]
    refine tsum_congr fun p => ?_
    rw [v746865.w868590, v746865.w868590, v746865.w868590, w058238 E S p hx hy,
      ENNReal.toReal_add (w497228 E S hS p x) (w497228 E S hS p y), mul_add]
  · intro x hx
    refine ⟨tsum_nonneg fun p => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg, ?_⟩
    have w102701 := d.w373349 (w404150 ω ι x) (E.st.e ι S) hS (w475155 ω hx)
    rw [w925491 E S hx] at w102701
    have h1 := hC₁ x hx
    have h2 := w126189 (w404150 ω ι x)
    have h3 : w322504.w553964 (E.st.e ι S) * Real.log (v232916 (w404150 ω ι x)) ≤ w322504.w553964 (E.st.e ι S) * (w168457 x + C₁) :=
      mul_le_mul_of_nonneg_left h1 (w322504.w847496 _)
    simp only [C]
    nlinarith
  · intro q hq
    have h1 : w837720 ℚ (1 : Matrix κ κ ℤ) = 1 := by
      ext i j
      simp [w837720, Matrix.one_apply]
    have h0 : A.w752167 (1 : Matrix κ κ ℤ) (E.st.e ι S) = 0 := by
      simp [v746865.w752167, v746865.w299091 _ (Matrix.one_mul (1 : Matrix κ κ ℤ))]
    have w094685 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
    show A.v918804 (w404150 ω ι (q : 𝓞 𝔽)) (E.st.e ι S) = _
    rw [v746865.w604224 (d.summable _ _ hS), w207995, v746865.w525198 hq, h0, zero_add, v746865.w373349, h1,
      v747052.Sub.v117787, ENNReal.toReal_ofReal (mul_nonneg (w322504.w847496 _) (Real.log_nonneg w094685)), v023688,
      max_eq_right w094685]

end w439130.w906888
