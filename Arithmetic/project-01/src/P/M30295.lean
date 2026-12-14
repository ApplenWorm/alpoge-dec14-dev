import P.M45289
import P.M37412

set_option autoImplicit false
noncomputable section
namespace w675311.E
open MvPolynomial NumberField Module
open w341306 (v489348 v074912)
open w341306.w618655 (w236842)

theorem w210856 : v119115 → w990209 → w552825 → w491795 → w929838 → w738540 → w136643 → w777514 := by
  rintro o e cm ⟨w915132, w824431, h4⟩ ⟨G₂, w475049, h2⟩ ⟨G₃, w303567, h3⟩ ⟨G₁, w456038, h1⟩
  have w841755 := o.w547636
  obtain ⟨g₁, w353047, w097175, le⟩ := cm G₁ w456038
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.w382273 _ _).2 a b).1
  have w122443 : Computable fun σ => w915132 σ + g₁ σ + G₃ σ + G₂ σ + σ + 2 := ad (ad (ad (ad (ad w824431 w353047) w303567) w475049) Computable.id) (Computable.const 2)
  refine ⟨G₁, w456038, _, ((e.w382273 _ _).2 w122443 w122443).2.1, ?_⟩
  intro σ s N n d a b K _ _ F hσ ha hF hb M H hM H1 hG ge
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hX := one_le_mul_of_one_le_of_one_le a1 a2
  have hH := one_le_mul_of_one_le_of_one_le hX H1
  have w079641 : |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H :=
    (le_mul_of_one_le_left (abs_nonneg _) a1).trans (le_mul_of_one_le_right (zero_le_one.trans hX) H1)
  obtain ⟨g, hg⟩ := h2 σ s N n d a b K F hσ ha hF M H hM H1 hG ge
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X at w079641 hH hg ⊢
  have B := fun c c' k => e.w848280 c c' _ (finrank ℚ K) k X X r1 hH
  have w747348 : ∀ c, 1 ≤ w236842 c (finrank ℚ K) X := fun c => hH.trans (B c 0 0).1
  have w277002 : ∀ c, 0 ≤ w236842 c (finrank ℚ K) X := fun c => zero_le_one.trans (w747348 c)
  have w221899 : ∀ c c', c ≤ c' → w236842 c (finrank ℚ K) X ≤ w236842 c' (finrank ℚ K) X := fun c c' l => (B c c' 0).2.2.1 l le_rfl le_rfl
  have w910061 := fun c c' => ((B c c' 1).2.2.2.2.2.2.1 (one_mul _).ge).1
  obtain ⟨D, w109557, w957154, io⟩ := h3 σ s N n d a b K F hσ ha hF hb M g _ (w747348 _) hG hg
  obtain ⟨γ, t, t0, t1, w229493, hγ⟩ := h1 N N le_rfl K M D g w109557 io
  refine ⟨g * γ, t, t0, t1, w229493, fun α => ?_⟩
  have hF' := (((o.w149801 s N n d a b K F).1 hF).1 g).1
  replace w957154 := w957154.trans (w910061 _ _)
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast w109557
  have w166225 := (mul_le_mul w957154 (w079641.trans (B 0 0 0).1) (abs_nonneg _) (w277002 _)).trans (B _ 0 0).2.2.2.1
  have w285968 := ((e.w848280 (G₁ N) (g₁ σ) _ _ 0 _ _ r1 (one_le_mul_of_one_le_of_one_le D1 a2)).2.2.1 ((le N).trans (w097175 (by omega))) le_rfl w166225).trans (w910061 _ _)
  have q := (h4 σ s N n d a b K _ hσ ha hF' _ (w747348 _)).1 ((D : K) • γ.val) (fun α => w102184.mono (hg α) (w221899 _ _ (by omega))) (fun i j => w102184.mono (hγ i j) w285968) α
  replace q := w102184.mono q ((mul_le_mul (B 0 0 _).2.1 (B _ 0 _).2.2.2.2.1 (pow_nonneg (w277002 _) _) (w277002 _)).trans (B _ _ 0).2.2.2.1)
  rw [((w841755 s N K _).2.2.2.1 d hF'.w248965).2.1, (w841755 s N K F).2.1, coeff_C_mul, ← Nat.cast_pow, ← Units.val_mul] at q
  have n1 : (s + 1) * d ≤ (σ + 1) * σ := Nat.mul_le_mul (by omega) (by omega)
  have w570428 : ∀ A, 2 * A + 4 + (σ + 1) * σ ≤ (A + σ + 2) * (A + σ + 2) := fun A => by nlinarith [Nat.zero_le (A * A), Nat.zero_le (A * σ)]
  have w074350 := w570428 (w915132 σ + g₁ σ + G₃ σ + G₂ σ)
  refine ⟨⟨_, pow_pos w109557 _, ?_, q.1⟩, fun ι => le_trans ?_ ((q.2 ι).trans (w221899 _ _ (le_trans (by omega) w074350)))⟩
  · rw [Nat.cast_pow]
    exact (pow_le_pow_left₀ D.cast_nonneg w957154 _).trans ((B _ 0 _).2.2.2.2.1.trans (w221899 _ _ (le_trans (by omega) w074350)))
  · rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
    exact le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 (pow_pos w109557 _))

end w675311.E
