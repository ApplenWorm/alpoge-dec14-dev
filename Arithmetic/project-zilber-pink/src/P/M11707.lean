import P.M77963
import P.M93026
import P.M05898

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.w276988.w419496
open w581521 Matrix Complex Filter K w581521.L w581521.Z.w384949
open w964983 (w379299)
variable {D : w063846} {a : D.w498032} {R b : ℕ}

instance w488112 {s : Sc} {i j k l : ℕ} {α : Type} [v405338 ℝ α] [w219439 s a.m k] [w219439 s D.n j] [∀ x y, w219439 s (a.N x y).natAbs l] {f : α → Fin a.m → ℂ}
    [h : w299855 ℝ s f i] : v921748 ℝ s (fun p => a.w366591 (f p)) (max (max i j) (max k l) + 4) :=
  have := h.p; have : w219439 s (v811181 ℝ α) i := ⟨h.p.c⟩
  (inferInstance : v921748 ℝ s (fun p => ∑ j, f p j • fun i => (a.N j i : ℂ)) _).up'
theorem w206267 (a : D.w498032) : a.m ≤ D.n := by simpa using a.ind.fintype_card_le_finrank

set_option maxHeartbeats 1000000 in
theorem w608327 (cn : w964983.w731612) (w541791 : w964983.w383603) (h : w224615 D R) (l : A 300 R ≤ b) (c : w276988.w779472 R a) : w915899 R b a := by
  have B := h.1
  have := v783589.w175094.w975141 B
  have : w387423 (w975141 B) D 0 := ⟨h⟩
  have : w219439 (w975141 B) a.m 0 := ⟨(w206267 a).trans h.2.1.1⟩
  have : ∀ x y, w219439 (w975141 B) (a.N x y).natAbs 0 := fun x y => .v146156 (c.N x y)
  obtain ⟨ρ, w288486, e⟩ := c.K
  have : w219439 (w975141 B) ρ 0 := ⟨w288486⟩
  have mk : ∀ x, x ∈ a.K ↔ x ∈ D.X ∧ ‖x‖ ≤ ρ := fun x => by rw [e]; rfl
  obtain ⟨π, p0, p1, -, w042049, w182631⟩ := c.w779923
  have : ∀ i, K.w779472 ℚ (w975141 B) (π i) 0 := fun i => .v728589 (p0 i)
  have w588463 : 1 ≤ R := le_trans (by decide) B
  have lb : ∀ j ≤ 299, A 1 (A j R) ≤ b := fun j q => (w693945.w400815.trans_le (w693945.w743159 (by omega))).trans l
  have sq : ∀ {α : w427199 D.n ℚ}, w436018 ℚ ((w975141 B).v836415 20) α → w599178 b α := fun q => w999189 (fun i j => q (i, j, ())) ((w693945.w743159 (by decide)).trans l)
  have iso := w182631 R (Nat.cast_pos.2 w588463)
  have w456038 := top a p1 w042049 R
  have sα : K.w779472 ℚ (w975141 B) (∑ i : Fin 5, (R : ℚ) ^ (2 - (i.val : ℤ)) • π i) 20 := ⟨by
    rw [Finset.sum_congr rfl fun (i : Fin 5) _ => show (R : ℚ) ^ (2 - (i.val : ℤ)) • π i = ((R : ℚ) ^ 2 * (R : ℚ)⁻¹ ^ i.val) • π i by
      rw [zpow_sub₀ (Nat.cast_pos.2 w588463).ne', zpow_natCast, div_eq_mul_inv, inv_pow, zpow_ofNat]]
    exact v015092 _ 20⟩
  generalize (∑ i : Fin 5, (R : ℚ) ^ (2 - (i.val : ℤ)) • π i) = α at iso w456038 sα
  have H : ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.w062698 (a.w366591 fun j => I * t j) x y → ‖y‖ ≤ b * (1 + ‖t‖) ∧
      ‖w343542 α *ᵥ y‖ ≤ b + ‖y‖ / R ∧ ∀ g, w379299 D g → (∀ j, ∃ i, 1 ≤ |(g *ᵥ fun i => (a.N j i : ℝ)) i|) →
        ‖t‖ ≤ b * (1 + ‖g *ᵥ y‖) ∧ ‖y‖ ≤ b * (1 + ‖g *ᵥ y‖) := by
    refine w765904 (w693945.w641148 B) (S := fun u => ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.w062698 (a.w366591 fun j => I * t j) x y →
      ‖y‖ ≤ u * (1 + ‖t‖) ∧ ‖w343542 α *ᵥ y‖ ≤ u + ‖y‖ / R ∧ ∀ g, w379299 D g → (∀ j, ∃ i, 1 ≤ |(g *ᵥ fun i => (a.N j i : ℝ)) i|) →
        ‖t‖ ≤ u * (1 + ‖g *ᵥ y‖) ∧ ‖y‖ ≤ u * (1 + ‖g *ᵥ y‖)) (by simp only [mk]; exact w402775 (w975141 B) 150) ?_ (lb 150 (by decide))
    obtain ⟨U, w647341, hU⟩ := w741118 a
    obtain ⟨V, w844658, hV⟩ := w210497 cn a
    obtain ⟨W, hW⟩ := w219048 a (by positivity) w456038
    filter_upwards [eventually_ge_atTop U, eventually_ge_atTop V, eventually_ge_atTop W, eventually_ge_atTop (U * V)]
      with u l1 w079641 w166225 w285968 x hx t t0 y q
    have r1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 w588463
    refine ⟨(hU _ (le_add_of_nonneg_right (norm_nonneg t)) t (fun j => ⟨t0 j, le_add_of_nonneg_of_le zero_le_one
      ((le_abs_self _).trans (norm_le_pi_norm t j))⟩) x hx y q).trans (by gcongr), (hW x hx t t0 y q).trans (add_le_add w166225 ?_),
      fun g r i => ?_⟩
    · rw [inv_mul_eq_div, Rat.cast_natCast]
      exact div_le_div_of_nonneg_left (norm_nonneg y) (by linarith) (by nlinarith)
    have v := hV x (a.w115587.2 hx) t t0 y q g r i
    exact ⟨((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (Real.norm_of_nonneg (t0 j)).trans_le (v j)).trans (by gcongr),
      (hU _ (one_le_mul_of_one_le_of_one_le w844658 (le_add_of_nonneg_right (norm_nonneg _))) t (fun j => ⟨t0 j, v j⟩) x hx y q).trans
        ((mul_assoc _ _ _).ge.trans (by gcongr))⟩
  have G := fun γ (g : w323984 D.L D.y₀ γ) x hx t t0 y q => (H x hx t t0 y q).2.2 _ (w020875 g) fun j => w103532 γ⁻¹ (a.ind.ne_zero j)
  refine ⟨fun x hx z w617143 => ?_, fun x hx t t0 y q => ⟨(H x hx t t0 y q).1, ?_⟩, fun y _ γ g ⟨t, t0, x, hx, q⟩ => ?_,
    ⟨α, ⟨iso, sq sα.al⟩, fun y ⟨t, t0, x, hx, q⟩ => (H x hx t t0 y q).2.1⟩, fun ν s => ?_⟩
  · have E := w765904 (w693945.w641148 B) (S := fun u => ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ u * (z j).im) → ∃ y, D.w062698 (a.w366591 z) x y)
      (by simp only [mk]; exact w402775 (w975141 B) 150) (by
        obtain ⟨η, w512593, O, -, o, k, -⟩ := w541791 D 1 a a.K one_pos a.w115587.1 a.w115587.2
        filter_upwards [eventually_gt_atTop η⁻¹] with u l x hx z w617143
        refine k x (a.w115587.2 hx) (o ⟨x, hx, rfl⟩) z fun j => lt_of_mul_lt_mul_left (lt_of_lt_of_le ?_ (w617143 j)) ((inv_pos.2 w512593).trans l).le
        linarith [(inv_lt_iff_one_lt_mul₀ w512593).1 l]) (b := (w975141 B).v836415 151) w693945.w400815.le
    have w020316 : ∀ j, -1 ≤ ((w975141 B).v836415 151 : ℝ) * (z j).im := fun j => le_trans (by
      rw [mul_neg, mul_one_div, neg_le_neg_iff]
      exact div_le_one_of_le₀ (Nat.cast_le.2 ((w693945.w743159 (by decide)).trans l)) b.cast_nonneg)
        (mul_le_mul_of_nonneg_left (w617143 j) (Nat.cast_nonneg _))
    obtain ⟨y, q⟩ := E x hx z w020316
    exact ⟨y, q, w258362 (w693945.w641148 B) (S := fun p => ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ ((w975141 B).v836415 151 : ℝ) * (z j).im) → ‖z‖ ≤ p.1 →
      ∀ y, D.w062698 (a.w366591 z) x y → ‖y‖ ≤ p.2 ∧ ‖D.w825404 (D.e2 (a.w366591 z)) x‖ ≤ p.2 ∧ 1 ≤ p.2 * ‖D.w825404 (D.e2 (a.w366591 z)) x‖)
      (by simp only [mk]; exact w946645 (w975141 B) 200) (v159054 cn a E) (fun t t' u _ l k x hx z w617143 w020316 => k x hx z w617143 (w020316.trans l))
      (lb 200 (by decide)) (norm_nonneg z) le_rfl x hx z w020316 le_rfl y q⟩
  · simpa only [one_mulVec] using ((H x hx t t0 y q).2.2 1 ⟨⟨by simp, by simp⟩, fun y q => by rwa [one_mulVec]⟩ fun j => by
      have := w103532 1 (a.ind.ne_zero j)
      rwa [show w656176 ℝ (1 : w473129 D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one] at this).1
  · simpa only [v089970, mulVec_mulVec, (w619373 γ).2, one_mulVec] using (G γ g x hx t t0 _ q).2
  · have : K.w779472 ℚ (w975141 B) ν 0 := ⟨fun y => s y.1⟩
    exact ⟨_, ⟨(v156606 a ν rfl).1, sq (v015092 _ 20)⟩, (v156606 a ν rfl).2⟩

theorem v990159 (cn : w964983.w731612) (w541791 : w964983.w383603) {F : ℕ → ℕ} (g : w265480 F) : w240050 (w733626 F) :=
  fun _ R _ h l _ c => w608327 cn w541791 h ((w349825 g (by decide) R).trans l) c

end w399838.w276988.w419496
