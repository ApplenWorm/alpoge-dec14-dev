import P.M18618
import P.M84837

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013
open w357961 w357961.w075803 w903466 NumberField v896959

private theorem w484670 (hF : w246908) {F : Type} [Field F] [NumberField F]
    (s : 𝓞 F) {N : ℤ} {H : ℕ} (hN : |N| ≤ H) : w168457 (s - (N : 𝓞 F)) ≤ w168457 s + H + 1 := by
  obtain ⟨-, -, -, -, hneg, -, hint, -⟩ := hF (N : 𝓞 F) s
  obtain ⟨-, -, -, w081924, -⟩ := hF s (-(N : 𝓞 F))
  have w751008 : |(N : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hN
  have w354342 : (H : ℝ) ≤ Real.exp H := by linarith [Real.add_one_le_exp (H : ℝ)]
  have hN' := hint N H (Nat.cast_nonneg H) (w751008.trans w354342)
  rw [sub_eq_add_neg]
  linarith

private theorem w528489 {p H : ℕ} {a b : ℤ} (hp : 2 * H < p) (ha : |a| ≤ H)
    (hb : |b| ≤ H) (e : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hd : (p : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨w747348, w583709⟩ := abs_le.1 hb
  have hlt : |b - a| < (p : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
  exact (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm

theorem w627145 : w307327 := by
  intro hM hF A n S k R H N z C s X T hs hH hX hT
  have L := hM S
  obtain ⟨f, g, hfg, hg, w418967⟩ := S.w727006.w482450.red C
  have w942730 : (0 : ℝ) ≤ 2 * (k * R) := by positivity
  have hg' : w212787 g (2 * (k * R) * X) :=
    ⟨hg.1, fun t => (hg.2 t).trans (mul_le_mul_of_nonneg_left hX w942730)⟩
  have m1 := L.w298296 hfg hg' S.w890138
  have w463900 : ∀ v, w370835 (s - (N v : A.v129527)) ≤ T := fun v =>
    (hF (s - (N v : A.v129527)) 0).2.1.trans ((w484670 hF s (C.le v)).trans hT)
  have w066881 := L.all Finset.univ (2 * T) (fun v P => IsUnit (P.2 (s - (N v : A.v129527))))
    fun v _ => L.unit _ T (sub_ne_zero.2 (hs v)) (w463900 v)
  have w894543 : S.w953472 0 fun P : A.w682678 => Function.Injective fun v => (N v : ZMod P.1) :=
    L.of_forall fun P hP v w e =>
      C.inj (w528489 (hH.trans_le (S.hP P hP).1) (C.le v) (C.le w) e)
  refine L.mono (L.and (L.and w894543 w066881) m1) ?_ ?_
  · simp only [Finset.card_univ, Fintype.card_fin]
    exact le_of_eq (by ring)
  · rintro P hP ⟨⟨hinj, hunit⟩, hfP⟩
    have hu : ∀ v, IsUnit (P.2 s - (N v : v608917 P.1)) := fun v => by
      simpa only [map_sub, map_intCast] using hunit v (Finset.mem_univ v)
    refine ⟨hinj, hu, Real.le_sqrt_of_sq_le ?_⟩
    calc _ ≤ 4 * (k * R) * f P := w418967 P s (hH.trans_le (S.hP P hP).1) hu
      _ ≤ 4 * (k * R) * S.η := mul_le_mul_of_nonneg_left hfP (by positivity)

end w439130.w906888.w682013
