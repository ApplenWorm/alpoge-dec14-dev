import P.M54428

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.w276988.w854751
open w581521 w581521.L w581521.N.w931005 Matrix K
open w810138 (w163463)
variable {D : w063846} {R : ℕ} (s : w224615 D R) {w : w295602 D.n ℝ} {G : w427199 D.n ℤ}
include s
theorem small {P : w473129 D.n} (p : w421579 R P) {J : Set (Fin D.n)} {𝔮 : Submodule ℝ (w295602 D.n ℝ)} (q : ∀ x, x ∈ 𝔮 ↔ ∀ i ∈ J, (w656176 ℝ P⁻¹ *ᵥ x) i = 0)
    (o : N.A.v364617 𝔮 w) {V : w508236 D.n} (e : w398963 V = N.A.ev w 2) : ∃ G, w467740 (A 47 R) G (N.A.ev w 2) := by
  have := v783589.w175094.w975141 s.1
  have : w387423 (w975141 s.1) D 0 := ⟨s⟩
  have : ∀ i j, w219439 (w975141 s.1) (P⁻¹.1 i j).natAbs 0 := fun i j => .v146156 (p i j).2
  obtain ⟨π, a, b, c⟩ := w314679 V
  have b' : ∀ x, w343542 π *ᵥ x ∈ N.A.ev w 2 := fun x => e ▸ w990276.2 fun φ => w717446 φ π x ▸ b _
  have c' : ∀ x ∈ N.A.ev w 2, w343542 π *ᵥ x = x := fun x m => (w934931 (W := LinearMap.eqLocus (w343542 π).mulVecLin .id)).2
    (fun x m => (w506176 π x).trans (congrArg w729349 (c x m))) (e.ge m)
  have d : w580425 (A 40 R) (w071842 (w656176 ℝ P⁻¹) J) := by
    unfold w071842 w485707
    exact w402775 (w975141 s.1) 40
  have h := ((w577477 (w693945.w641148 s.1) (o097893 (w975141 s.1) _ 40) d (x := w343542 π) ⟨w, ⟨(q w).1 o.1, fun z m v u => N.A.w484307.1
    (o.2.1 z ((q z).2 m) v (N.A.w484307.2 u)), by rintro v _ _ _ _ rfl rfl rfl rfl; exact o.2.2 v⟩, (transpose_map ..).symm.trans (congrArg w343542 a),
    fun x => N.A.w484307.1 (b' x), fun x m => c' x (N.A.w484307.2 m)⟩).2 (w701379 _ _)).1
  replace h := fun i j => (v783589.w085240 _ _ (K.P.w174985 (Rat.castHom ℂ) (v343061 (h (i, j, ()))))).2.2.2.2.2.2 _ rfl
  have k : (A 45 R).factorial * A 45 R ≤ A 47 R := o097893 (w975141 s.1) (((w975141 s.1).v836415 45).factorial * (w975141 s.1).v836415 45) 47
  rw [w693945.w400815] at h
  generalize A 45 R = r at h k
  choose f hf using fun i j => Nat.dvd_factorial (π i j).den_pos (h i j).1
  have z : w163463 (of fun i j => f i j * (π i j).num) = (r.factorial : ℝ) • w343542 π := Matrix.ext fun i j => by
    simp only [w163463, w343542, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul, hf i j, Rat.cast_def]
    push_cast
    field_simp
  have w575353 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.factorial_ne_zero
  refine ⟨of fun i j => f i j * (π i j).num, fun i j => ?_, fun x => ⟨fun m => ⟨(r.factorial : ℝ)⁻¹ • x, by
    rw [z, smul_mulVec, mulVec_smul, c' x m, smul_inv_smul₀ w575353]⟩, ?_⟩⟩
  · rw [of_apply, abs_mul, Nat.abs_cast]
    exact (mul_le_mul (Nat.cast_le.2 (Nat.le_of_dvd r.factorial_pos (Dvd.intro_left _ (hf i j).symm))) (h i j).2 (abs_nonneg _)
      (Nat.cast_nonneg _)).trans (by exact_mod_cast k)
  · rintro ⟨v, rfl⟩
    rw [z, smul_mulVec]
    exact Submodule.smul_mem _ _ (b' v)

open Complex Filter Topology
theorem w085386 : w580425 (A 99 R) fun p : ℝ × w295602 D.n ℝ => w161820 D p.1 p.2 := by
  have := v783589.w175094.w975141 s.1
  have : w387423 (w975141 s.1) D 0 := ⟨s⟩
  unfold w161820
  exact w946645 (w975141 s.1) 99
theorem w091435 : w580425 (A 120 R) (v071449 D R) := fun w a w' a' e ⟨m, G, i, h⟩ => ⟨m, G, i, by
  have := v783589.w175094.w975141 s.1
  have : w387423 (w975141 s.1) D 0 := ⟨s⟩
  have : w219439 (w975141 s.1) m 0 := ⟨i.1.trans s.2.1.1⟩
  have : ∀ j, K.w779472 ℝ (w975141 s.1) (w163463 (G j)) 1 := fun j =>
    have : ∀ x y, w219439 (w975141 s.1) (G j x y).natAbs 0 := fun x y => .v146156 ((i.2.choose_spec.2.2 j).choose_spec.2.1 x y)
    .w303928
  have : w219439 (w975141 s.1) (A 99 R) 99 := ⟨le_rfl⟩
  have := (w673381.v376620 (s := w975141 s.1) (w085386 s)).comp₂ (S := fun _ => w161820 D)
  have : w580425 (A 120 R) (w284578 G) := by
    unfold w284578
    exact w946645 (w975141 s.1) 120
  exact this w a w' a' e h⟩
theorem v738330 {P : w473129 D.n} (p : w421579 R P) {c : ℝ} (c0 : 0 < c) : ∀ᶠ ρ in atTop, ∀ y, D.v035323 P c y → v071449 D (A 47 R) (ρ, y) := by
  obtain ⟨𝒞, -, fin, h⟩ := w964983.B.w304660 {y | D.v035323 P c y} Set.univ (fun ρ : ℝ => {y | v071449 D (A 47 R) (ρ, y)}) fun 𝒰 hS => by
    obtain ⟨J, 𝔮, m, w, S, C, B, a1, a2, a3, w560602, w531508, w142267, a7⟩ := w027065 P c0 𝒰 hS
    choose G hG using fun o => small s p a1 (w560602 o).1 (w560602 o).2.2.choose_spec
    choose σ hσ using fun j => ((hG (some j)).2 _).1 (w531508 j).1
    choose ε ε0 hε using fun j => Metric.eventually_nhds_iff.1 ((Continuous.tendsto' (f := (w163463 (G (some j))).mulVec)
      (w163463 _).mulVecLin.continuous_of_finiteDimensional _ _ (hσ j)).eventually (w531508 j).2)
    obtain ⟨ρ, r1, r2⟩ := ((eventually_ge_atTop B).and (eventually_all.2 fun j => (eventually_ge_atTop ‖σ j‖).and
      (eventually_gt_atTop (ε j)⁻¹))).exists
    refine ⟨ρ, trivial, a7.mono fun y ⟨x, m, l, t, t0, tr⟩ => ⟨_, fun j => G (some j), ⟨a2, _, a3, ⟨_, hG _⟩, fun j => ⟨_, (w560602 _).2.1, hG _⟩⟩,
      x, σ, t, ⟨m, l.trans r1⟩, fun j => ⟨t0 j, fun i => (norm_le_pi_norm (σ j) i).trans (r2 j).1⟩, by simpa only [hσ] using tr,
      fun τ v k x m => (w142267 _ (fun j => w163463 (G (some j.1)) *ᵥ v j) τ (fun j => hε _ ((dist_pi_lt_iff (ε0 _)).2 fun i => ?_) (((hG _).2 _).2 ⟨_, rfl⟩)) (fun j => (k j).1) x m).imp
        fun _ q => ⟨q.1, q.2.trans r1⟩⟩⟩
    have a := (k j).2 i
    have b := (inv_pos.2 (ε0 j.1)).trans (r2 _).2
    rw [abs_mul, abs_of_pos b, ← le_div_iff₀' b, one_div] at a
    exact a.trans_lt ((inv_lt_comm₀ (ε0 _) b).1 (r2 _).2)
  obtain ⟨B, hB⟩ := fin.bddAbove
  exact (eventually_ge_atTop B).mono fun ρ l y r =>
    let ⟨_, a, m, G, i, k⟩ := h y r; ⟨m, G, i, k.up ((hB a).trans l)⟩
end w399838.w276988.w854751
