import P.M68012

set_option autoImplicit false
noncomputable section
namespace w810138.w292825
open Matrix Complex w810138.w047994
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open w810138.w527224 Filter Topology
open w810138.w468798 (v017302)

theorem w958366 (a b : ℂ) : ex (a + b) = ex a * ex b := by rw [ex, ex, ex, mul_add, exp_add]
theorem w908886 {x : ℚ} (h : ex x = 1) : ∃ n : ℤ, x = n := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  rw [mul_comm] at hn
  exact ⟨n, by exact_mod_cast mul_right_cancel₀ two_pi_I_ne_zero hn⟩
theorem w967314 {f : ℂ → ℂ} {ρ w : ℚ} {T : ℕ} (h : w383030 f ρ) (e : ∀ u ∈ v017302, f u = ex w * f (u + T)) :
    ∃ n : ℤ, ρ * T + w = n := by
  obtain ⟨c, c0, hc⟩ := h
  have : (comap im atTop).NeBot := atTop_neBot.comap_of_surj im_surjective
  have t : Tendsto (fun u : ℂ => u + T) (comap im atTop) (comap im atTop) :=
    tendsto_comap_iff.2 (tendsto_comap.congr fun u => by simp)
  have := tendsto_nhds_unique (((hc.comp t).const_mul (ex (ρ * T + w : ℚ))).congr' (by
    filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (0 : ℝ))] with u hu
    have a := w714227 (ρ * u)
    have b := w714227 (ρ * T)
    rw [e u hu, Function.comp, mul_add]
    push_cast
    rw [w958366, w958366]
    field_simp)) hc
  exact w908886 ((mul_eq_right₀ c0).1 this)
theorem v969489 {l : ℕ} (lp : l.Prime) (w079641 : ¬ l ∣ 2) {X : v460876 g ℤ} (s : w385141 l (Xᵀ * J (Fin g) ℤ + J (Fin g) ℤ * X))
    (h : ∀ a, (l : ℤ) ∣ v657442 (X *ᵥ a) a) : w385141 l X := by
  have w169351 : ∀ a b, (l : ℤ) ∣ v657442 (X *ᵥ a) b - v657442 (X *ᵥ b) a := fun a b => by
    have : v657442 (X *ᵥ a) b - v657442 (X *ᵥ b) a = a ⬝ᵥ (Xᵀ * J (Fin g) ℤ + J (Fin g) ℤ * X) *ᵥ b := by
      rw [w557246.w640286 a, sub_neg_eq_add, v657442, v657442, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec a Xᵀ, vecMul_transpose]
    rw [this]
    exact Finset.dvd_sum (s := Finset.univ) fun i _ =>
      (Finset.dvd_sum (s := Finset.univ) fun j _ => (s i j).mul_right (b j)).mul_left (a i)
  intro i j
  have := w557246.w720466 (l := l) (d := X *ᵥ Pi.single j 1) (fun n => by
    have k := dvd_add (dvd_sub (dvd_sub (h (Pi.single j 1 + n)) (h n)) (h (Pi.single j 1))) (w169351 (Pi.single j 1) n)
    rw [w557246.w640286, dvd_neg]
    refine ((Nat.prime_iff_prime_int.1 lp).dvd_or_dvd (a := 2) ?_).resolve_left fun e => w079641 (by exact_mod_cast e)
    convert k using 1
    simp only [mulVec_add, w557246.w549792, w557246.w142327]
    ring) i
  simpa using this

theorem w938250 (ac : w550012) (sys : w777587) : w753270 := by
  intro g M lv c₀ τ z R e l s₀ N s lp lt e0 hR w905775 sq sk hu az w225860 h
  obtain ⟨𝒯, ⟨M0, ⟨q, hq⟩, -⟩, -⟩ := lv.2.1
  have w702372 := lp.pos
  have w234606 : ¬ l ∣ M := fun e => by have := Nat.le_of_dvd M0 e; omega
  have w079641 : ¬ l ∣ 2 := fun e => w234606 (e.trans ⟨2 * q, by omega⟩)
  have w652651 := Nat.prime_iff_prime_int.1 lp
  obtain ⟨-, κ, hκ⟩ := ac g M lv c₀ R hR w905775
  obtain ⟨m, hm⟩ := w967314 (w := 0) az fun u a => by rw [(hu u a).2.2.2, ← Int.cast_zero, Rat.cast_intCast, w158689, one_mul]
  obtain ⟨ν, hν⟩ : ∃ ν, R.1 = 1 + ν := ⟨R.1 - 1, by abel⟩
  rw [hν, add_sub_cancel_left] at sq sk ⊢
  have up : ∀ n : ℕ, ∀ u ∈ v017302, u + n ∈ v017302 := fun n u a => by
    change 0 < (u + n).im
    rw [add_im, natCast_im, add_zero]; exact a
  have it : ∀ (n : ℕ) x, ∀ u ∈ v017302, v482476 l c₀ (τ u) x =
      (ex (1 / (8 * M ^ 2)) ^ κ) ^ n * v482476 l c₀ (τ (u + (n * e : ℕ))) (x + (n : ℤ) • ν *ᵥ x) := fun n x u a => by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨w747348, w583709, w462446, -⟩ := hu _ (up (n * e) u a)
      rw [ih, ((hκ _ w747348 w583709).2.2 l w702372).1, ← w462446, ← mul_assoc, ← pow_succ, hν]
      congr 2
      · congr 1; push_cast; ring
      · rw [add_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec, sq, zero_mulVec]
        push_cast; module
  have w617143 : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    exact_mod_cast (w922891 (show 0 < 8 * M ^ 2 by positivity)).pow_eq_one
  refine ⟨-2 * m, v969489 lp w079641 (fun i j => ?_) fun a => ?_⟩
  · rw [show (s • ν - (-2 * m) • N)ᵀ * J (Fin g) ℤ + J (Fin g) ℤ * (s • ν - (-2 * m) • N) =
      s • (νᵀ * J (Fin g) ℤ + J (Fin g) ℤ * ν) + (2 * m) • (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) by
        simp only [transpose_sub, transpose_smul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]; module,
      show νᵀ * J (Fin g) ℤ + J (Fin g) ℤ * ν = 0 from sk, smul_zero, zero_add]
    exact (w225860 i j).mul_left _
  obtain ⟨η, D, k, ρ, w109557, w518576, e1, b, t, ht, e2⟩ := h a
  generalize hx : (4 : ℤ) • a + (2 * l : ℤ) • η = x at w518576
  have l1 : (l : ℂ) ≠ 0 := by exact_mod_cast w702372.ne'
  obtain ⟨c, hc⟩ := w967314 (w := (4 * q ^ 2 * v657442 (ν *ᵥ x) x : ℤ) / l) (T := 8 * M ^ 2 * l * e) w518576 fun u a => by
    obtain ⟨w747348, w583709, -⟩ := hu _ (up (8 * M ^ 2 * l * e) u a)
    rw [it (8 * M ^ 2 * l) x u a, pow_right_comm, pow_mul, w617143, one_pow, one_pow, one_mul,
      show ((8 * M ^ 2 * l : ℕ) : ℤ) • ν *ᵥ x = (4 * (2 * l) : ℤ) • ((M : ℤ) ^ 2) • ν *ᵥ x by push_cast; module,
      w557246.w911126 (w113747 sys w702372 w747348 w583709).1, w557246.w404260, w977481]
    congr 2
    rw [hq]; push_cast; field_simp; ring
  have w694113 : 8 * M ^ 2 * m * l ^ 2 * k = D * (l * c - 4 * q ^ 2 * v657442 (ν *ᵥ x) x) := by
    have l1 : (l : ℚ) ≠ 0 := by positivity
    field_simp at hc
    rw [← Int.cast_inj (α := ℚ)]
    push_cast at hc ⊢
    linear_combination D * hc - 8 * M ^ 2 * l ^ 2 * e * e1 - 8 * M ^ 2 * l ^ 2 * k * hm
  have w033666 : t * s * (l * c - 4 * q ^ 2 * v657442 (ν *ᵥ x) x) = 8 * M ^ 2 * m * (t * v657442 (N *ᵥ a) a + l * b) :=
    mul_left_cancel₀ (show (D : ℤ) ≠ 0 by positivity) (by linear_combination 8 * M ^ 2 * m * e2 - t * s * w694113)
  have w574061 : (l : ℤ) ∣ t * ((2 * M) ^ 2 * v657442 ((s • ν - (-2 * m) • N) *ᵥ a) a) := by
    refine ⟨t * s * c - 8 * M ^ 2 * m * b - t * s * 4 * q ^ 2 *
      (8 * v657442 (ν *ᵥ a) η + 8 * v657442 (ν *ᵥ η) a + 4 * l * v657442 (ν *ᵥ η) η), ?_⟩
    rw [← hx] at w033666
    simp only [sub_mulVec, smul_mulVec, mulVec_add, mulVec_smul, w557246.w549792, w557246.w142327, w557246.w404260, w557246.w732171,
      w557246.w196417, hq] at w033666 ⊢
    push_cast at w033666 ⊢
    linear_combination -w033666
  exact (w652651.dvd_or_dvd ((w652651.dvd_or_dvd w574061).resolve_left ht)).resolve_left fun d =>
    lp.not_dvd_mul w079641 w234606 (by exact_mod_cast w652651.dvd_of_dvd_pow d)

end w810138.w292825
