module

public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M71756
public import P.M16091
public import P.M05341
public import P.M18009
public import P.M69813
public import P.M59365

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w594127.w951242

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 w920300.v477383 w920300.w648824

variable {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' Q : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)]

def w875880 {w : w883580.w178017} {sc : w816080} {Q : ℕ} [NeZero Q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.w514595 sc Q a) (c : ℝ≥0) (hc : c ≤ 1) : w.w514595 sc Q (c • a) where
  Y X := c • J.Y X
  eqv := (w889322.smul c J.tow223076.tow889322).eqv
  mean := (w889322.smul c J.tow223076.tow889322).mean
  fix := (w889322.smul c J.tow223076.tow889322).fix
  approx X hX := w.w933880 (J.approx X hX) hc (by linarith [sc.w487912, sc.w935568])
  names X hX := by
    have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
    refine v052466.w953472.mono sc.ω (J.names X hX) le_rfl fun P _ hP E hE => ?_
    rw [v746865.w817772]
    show dist (c • w.A.w420401 P (J.Y X)) (w.v439092 P sc.n (fun m μ => c * a m μ) E) ≤ sc.e
    rw [w.w501392 P J.w321324 c hE.1, w903466.v039638]
    exact (mul_le_of_le_one_left dist_nonneg hc').trans (hP E hE)
  w321324 := J.w321324.smul c
  le_one m μ := (mul_le_of_le_one_left (by positivity) hc).trans (J.le_one m μ)
  supp m μ h := J.supp m μ fun h0 => h (by rw [Pi.smul_apply, Pi.smul_apply, h0, _root_.smul_zero])
  hat := J.hat
  w221366 := J.w221366

theorem w347452 (c : ℝ≥0) {Γ : σ → Type} [∀ α, Fintype (Γ α)] (F : ∀ α, w889322 w (Γ α))
    (X : w131897 → ∀ α, Γ α) : (w889322.smul c (w889322.v361912 F)).Y X = (w889322.v361912 fun α => w889322.smul c (F α)).Y X := by
  show c • w381257 Finset.univ (fun α => (F α).Y fun o => X o α) =
    w381257 Finset.univ (fun α => c • (F α).Y fun o => X o α)
  unfold w381257
  induction (Finset.univ : Finset σ).toList with
  | nil => exact w903466.v171606 c
  | cons α l ih => rw [List.map_cons, List.map_cons, List.foldr_cons, List.foldr_cons, w903466.w658576, ih]

theorem w347968 (e : ℝ) (he : 0 ≤ e) :
    Real.sqrt (∑ _α : σ, e ^ 2) = e * Real.sqrt (Fintype.card σ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he,
    mul_comm]

theorem w473942 (hT : w841544 sc) : 3 * v670591 sc 2 + v670591 sc 3 ≤ v670591 sc 4 := by
  have w404670 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w404670
  have w337249 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have h23 : v670591 sc 2 ≤ v670591 sc 3 := by
    unfold v670591
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have w791868 : (2 : ℝ) ^ 81 ≤ sc.T := le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 81)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) w404670
  have h4 : (4 : ℝ) ≤ sc.T ^ ((2 : ℝ) / 81) := by
    have w033666 : ((2 : ℝ) ^ 81) ^ ((2 : ℝ) / 81) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← w033666]
    exact Real.rpow_le_rpow (by positivity) w791868 (by norm_num)
  have hsplit : v670591 sc 3 = v670591 sc 4 * (sc.T ^ ((2 : ℝ) / 81))⁻¹ := by
    unfold v670591
    rw [← Real.rpow_neg w337249.le, ← Real.rpow_add w337249]
    norm_num
  have w347378 : (0 : ℝ) < v670591 sc 4 := by unfold v670591; positivity
  have hinv : (sc.T ^ ((2 : ℝ) / 81))⁻¹ ≤ 1 / 4 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) h4
  have h3 : v670591 sc 3 ≤ v670591 sc 4 / 4 := by
    rw [hsplit]
    calc v670591 sc 4 * (sc.T ^ ((2 : ℝ) / 81))⁻¹ ≤ v670591 sc 4 * (1 / 4) :=
          mul_le_mul_of_nonneg_left hinv w347378.le
      _ = v670591 sc 4 / 4 := by ring
  linarith

theorem w380149 {a : σ → ℕ → ℝ → ℝ≥0} (hT : w841544 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (ζ : ∀ α, w551197 w sc (q α) (a α)) (ζ' : ∀ α, w551197 w sc (q' α) (a α)) (hζ : ∀ α, w464626 (ζ α))
    (hζ' : ∀ α, w464626 (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (w869645 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : ∀ α, w.w514595 sc (Q α) (a α))
    (w370980 : ∀ α, w.w514595 sc (q α) (a α)) (w928305 : ∀ α, w.w514595 sc (q' α) (a α)) :
    w623087 (w581646 (1 / 2) q' (v477383.add (w889322.w780036 (1 / 2)) (w889322.smul (1 / 2) (w889322.v361912 fun α => (ζ α).tow889322))))
      (w889322.box (w889322.w780036 (1 / 2)) (w889322.smul (1 / 2) (w889322.v361912 fun α => (ζ' α).tow889322)))
      (v670591 sc 4 * √(Fintype.card σ)) := by
  have w404670 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w404670
  have w337249 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have w216720 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ w857782
  have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
  have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hc1 : (1 / 2 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe, hc, NNReal.coe_one]; norm_num
  have w553280 : (3 / 4 : ℝ≥0) ≤ 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_one, NNReal.coe_div]; norm_num
  have w251034 : (sc.T)⁻¹ ≤ ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [hc]
    have h2 : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) w404670
    calc (sc.T)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
      _ = 1 / 2 := by norm_num
  have w341115 : ∀ α, (3 / 4 : ℝ≥0) • a α = (1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α) := fun α => by
    funext m μ
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [← NNReal.coe_inj]
    push_cast
    ring
  have w656033 : ∀ α, w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • a α) := fun α => w875880 (_J α) _ hc1
  have w500202 : ∀ α, w.w514595 sc (Q α) ((1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α)) := fun α =>
    w341115 α ▸ w875880 (_J α) _ w553280
  have w853513 : ∀ α, w.w514595 sc (q α) ((1 / 2 : ℝ≥0) • a α) := fun α => w875880 (w370980 α) _ hc1
  have w525202 : ∀ α, w.w514595 sc (q α) ((1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α)) := fun α =>
    w341115 α ▸ w875880 (w370980 α) _ w553280
  have w447779 : ∀ α, w.w514595 sc (q' α) ((1 / 2 : ℝ≥0) • a α) := fun α => w875880 (w928305 α) _ hc1
  have w823145 : ∀ α, w.w514595 sc (q' α) ((1 / 2 : ℝ≥0) • (a α + (1 / 2 : ℝ≥0) • a α)) := fun α =>
    w341115 α ▸ w875880 (w928305 α) _ w553280
  have w071167 : ∀ α, (q α : ℝ) ≤ Q α := fun α =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) w957931) (hQ α)
  have w402867 : ∀ α, (q' α : ℝ) ≤ q α := fun α =>
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) w216720) (hq α)
  have hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α =>
    le_trans (Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos _)) (w071167 α)) (w869645 α)
  have w226118 : ∀ α, Real.log (q' α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α =>
    le_trans (Real.log_le_log (Nat.cast_pos.mpr (NeZero.pos _)) (w402867 α)) (hlq α)
  have w694074 : ∀ α, (q' α : ℝ) * sc.T ^ 10 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (w402867 α) (by positivity)) (hQ α)
  choose w848322 _ w413642 using fun α => w985539 hT (hlq α) (w853513 α)
  choose w754439 _ w903506 using fun α => w985539 hT (hlq α) (w525202 α)
  choose w053572 _ w287014 using fun α => w985539 hT (w226118 α) (w447779 α)
  choose w447571 _ w950316 using fun α => w985539 hT (w226118 α) (w823145 α)
  have hA := fun α => w276882 (1 / 2) (hQ α) (w869645 α) hT (_J α) (w656033 α) (w500202 α) (w903506 α) (hζ α) (w413642 α)
  have hA' := fun α => w276882 (1 / 2) (w694074 α) (w869645 α) hT (_J α) (w656033 α) (w500202 α) (w950316 α) (hζ' α) (w287014 α)
  have w138878 : 0 ≤ v670591 sc 2 := by unfold v670591; positivity
  set E2 := (1 + ((1 / 2 : ℝ≥0) : ℝ)) * v670591 sc 2 with w238992
  have w539727 : 0 ≤ E2 := by rw [w238992, hc]; positivity
  have w388687 : w623087 (w889322.v361912 fun α => w889322.smul (1 / 2) (ζ α).tow889322) (w889322.v361912 fun α => (w848322 α).tow889322)
      (E2 * √(Fintype.card σ)) := by
    have h := v477383.w623087.v361912 (e := fun _ => E2) hA
    beta_reduce at h
    rwa [w347968 E2 w539727] at h
  have w841410 : w623087 (w889322.v361912 fun α => w889322.smul (1 / 2) (ζ' α).tow889322) (w889322.v361912 fun α => (w053572 α).tow889322)
      (E2 * √(Fintype.card σ)) := by
    have h := v477383.w623087.v361912 (e := fun _ => E2) hA'
    beta_reduce at h
    rwa [w347968 E2 w539727] at h
  have hB := w059850 (q := q) (q' := q') (Q := Q) (a := fun α => (1 / 2 : ℝ≥0) • a α)
    (θ := 1 / 2) w251034 hc1 hT hσ w848322 w053572 w413642 w287014 hq hQ w869645 w656033
  have w752278 : w623087 (v477383.add (w889322.w780036 (1 / 2)) (w889322.smul (1 / 2) (w889322.v361912 fun α => (ζ α).tow889322)))
      (w062687 (1 / 2) id (w889322.v361912 fun α => (w848322 α).tow889322)) (E2 * √(Fintype.card σ)) := by
    intro X hX
    have e1 : (v477383.add (w889322.w780036 (1 / 2)) (w889322.smul (1 / 2) (w889322.v361912 fun α => (ζ α).tow889322))).Y X =
        (1 / 2 : ℝ≥0) • w851296 w.A.tow058570 X ⊞₂ (w889322.smul (1 / 2) (w889322.v361912 fun α => (ζ α).tow889322)).Y X := rfl
    have e2 : (w062687 (1 / 2) id (w889322.v361912 fun α => (w848322 α).tow889322)).Y X =
        (w889322.v361912 fun α => (w848322 α).tow889322).Y X ⊞₂ (1 / 2 : ℝ≥0) • w851296 w.A.tow058570 X := rfl
    rw [e1, e2, w661912 ((w889322.v361912 fun α => (w848322 α).tow889322).Y X)]
    refine le_trans (w933315 _ _ _ _) ?_
    rw [dist_self, zero_add, w347452]
    exact w388687 X hX
  intro V hV
  have hV2 : w369767 fun o => (V o).2 := w949131 (E := fun o => (V o).1) (E' := fun o => (V o).2) hV
  have h1 := w648824.w623087.w581646 (q' := q') (1 / 2) w752278 V hV
  have h2 := hB V hV
  have h3 : dist ((w889322.box (w889322.w780036 (1 / 2)) (w889322.v361912 fun α => (w053572 α).tow889322)).Y V)
      ((w889322.box (w889322.w780036 (1 / 2)) (w889322.smul (1 / 2) (w889322.v361912 fun α => (ζ' α).tow889322))).Y V) ≤
        E2 * √(Fintype.card σ) := by
    have w694113 : ∀ (y : w889322 w (∀ α, ZMod (q' α))),
        (w889322.box (w889322.w780036 (1 / 2)) y).Y V =
          (w889322.w780036 (1 / 2) : w889322 w (∀ α, ZMod (q α))).Y (fun o => (V o).1) ⊞₂ y.Y (fun o => (V o).2) :=
      fun _ => rfl
    rw [w694113, w694113]
    refine le_trans (w933315 _ _ _ _) ?_
    rw [dist_self, zero_add, w347452, dist_comm]
    exact w841410 _ hV2
  have hs := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  have hE := w473942 hT
  calc _ ≤ _ := dist_triangle4 _ _ _ _
    _ ≤ E2 * √(Fintype.card σ) + v670591 sc 3 * √(Fintype.card σ) + E2 * √(Fintype.card σ) := by
      gcongr
    _ = (3 * v670591 sc 2 + v670591 sc 3) * √(Fintype.card σ) := by rw [w238992, hc]; ring
    _ ≤ v670591 sc 4 * √(Fintype.card σ) := mul_le_mul_of_nonneg_right hE hs

end w920300.v599355.w594127.w951242
