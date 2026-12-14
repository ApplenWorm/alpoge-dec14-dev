import P.M73029
import P.M44586
import P.M75857

namespace w595962

open w242173.K w242173.K.w561525 Height Module Matrix w123946

variable {g N : ℕ} {L : Type} [Field L] [NumberField L] {o : w867674 g N L} {η : ℝ}

theorem w446921 {α β δ : Type} [Fintype α] [Fintype β] [Fintype δ] [Nonempty δ] (i : L →+* ℂ)
    {X : α → L} {Y : β → L} (hY : Y ≠ 0) {c : ℂ} (c₀ : c ≠ 0)
    (h : ∀ a, ∃ (u : δ → ℂ) (t : δ → β), (∀ d, IsOfFinOrder (u d)) ∧ c * i (X a) = ∑ d, u d * i (Y (t d))) :
    logHeight X ≤ logHeight Y + Fintype.card δ * finrank ℚ L := by
  rcases eq_or_ne X 0 with rfl | hX
  · rw [logHeight_zero]
    positivity
  choose u t hu h using h
  obtain ⟨K, _, _, j, f, -, z, hf, -, hz⟩ := w214666 i i (x := Function.uncurry u) fun ⟨a, d⟩ => by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (hu a d)
    exact .of_pow n₀ (e ▸ isAlgebraic_one)
  have k := w917142 (θ := fun b => f (Y b)) (n := 1)
    (fun e => hY (funext fun b => (map_eq_zero f).1 (congrFun e b))) (u := fun a d => z (a, d))
    (fun a d => (Function.Injective.isOfFinOrder_iff (f := j.toMonoidHom) j.injective).1 (hz _ ▸ hu a d :
      IsOfFinOrder (j (z (a, d))))) (s := fun a d _ => t a d) fun _ => rfl
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hX
  obtain ⟨c, rfl⟩ : ∃ b, j b = c := ⟨(∑ d, z (a, d) * f (Y (t a d))) / f (X a), by
    rw [map_div₀, hf, div_eq_iff ((map_ne_zero i).2 ha), h]
    simp [hz, hf]⟩
  rw [show (fun a => ∑ d, z (a, d) * ∏ _ : Fin 1, f (Y (t a d))) = c • fun a => f (X a) from
    funext fun a => j.injective (by simpa [hz, hf] using (h a).symm),
    logHeight_smul_eq_logHeight _ ((map_ne_zero j).1 c₀), Nat.cast_one, one_mul] at k
  have d₀ : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have d₁ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  rw [← div_le_div_iff_of_pos_right d₁, add_div, mul_div_cancel_right₀ _ d₁.ne', ← w823596.w384056.w276655 f, ← w823596.w384056.w276655 f,
    div_le_iff₀ d₀, add_mul, div_mul_cancel₀ _ d₀.ne']
  linarith

section
variable {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem w937697 (h : w421579 Ω) : ∃ c : w529675 (Fin g) 2 → ℚ, ∀ x, 2 ^ g * w385834 Ω x ^ 4 =
    ∑ b, ex (c b) * (v159054 1 (v749107 b) (w385834 Ω) (x + x) * w385834 Ω (v749107 b) ^ 3) := by
  obtain ⟨c, hc⟩ : ∃ c : w529675 (Fin g) 2 → ℚ, ∀ a : Fin 4 → w811617 (Fin g),
      ((2 : ℕ) : ℂ) ^ Fintype.card (Fin g) * ∏ i, w385834 Ω (v382633 (a i - ((2 : ℕ) : ℚ)⁻¹ • ∑ j, a j)) =
        ∑ b, ex (c b + w419095 (w837989 b) (∑ j, a j) : ℚ) * ∏ i, w385834 Ω (v382633 (a i + w837989 b)) := (w603196 h two_ne_zero).w833144
  have dense : DenseRange (v382633 : w811617 (Fin g) → V (Fin g)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast).prodMap (DenseRange.piMap fun _ => Rat.denseRange_cast)
  refine ⟨c, fun x => dense.induction_on x (isClosed_eq ?_ (continuous_finsetSum _ fun b _ => ?_)) fun y => ?_⟩
  · exact (h.w499379.v887515.pow 4).const_mul _
  · exact (((h.w499379.v159054 h _).v887515.comp (continuous_id.add continuous_id)).mul_const _).const_mul _
  have e := hc ![y + y, 0, 0, 0]
  have w755921 : (2 : ℚ)⁻¹ • (y + y) = y := by rw [← two_smul ℚ, inv_smul_smul₀ two_ne_zero]
  have even : w385834 Ω (v382633 (-y)) = w385834 Ω (v382633 y) := (w603196 h two_ne_zero).even _
  have real (b : w529675 (Fin g) 2) : v382633 (w837989 b) = v749107 b := by ext <;> simp [v382633, w837989, v749107]
  have sum (b : w529675 (Fin g) 2) : v382633 (y + y + w837989 b) = v382633 y + v382633 y + v749107 b := by ext <;> simp [v382633, w837989, v749107]
  have form (b : w529675 (Fin g) 2) : ((w419095 (w837989 b) (y + y) : ℚ) : ℂ) = sym (v749107 b) (v382633 y + v382633 y) := by
    simp [w419095, sym, v382633, w837989, v749107, dotProduct]
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, cons_val, add_zero, w755921, add_sub_cancel_right, zero_sub, even,
    zero_add, real, sum, Fintype.card_fin, Rat.cast_add, form, w958366, Nat.cast_ofNat] at e
  refine (Eq.trans (by ring) e).trans (Finset.sum_congr rfl fun d _ => ?_)
  simp only [v159054, Complex.ofReal_one, one_mul]
  ring

theorem w519711 (h : w421579 Ω) (N₀ : N ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (u : ℂ) (r : w529675 (Fin g) N), IsOfFinOrder u ∧ ∀ a, v159054 1 (v422919 N l) (w385834 Ω) a = u * v779970 N Ω a r := by
  have := NeZero.mk N₀
  obtain ⟨r, hr⟩ := v040221 (m := N) l
  obtain ⟨q, hq⟩ := hr 0
  rw [show up (0 : w529675 (Fin g) N) = 0 from rfl, zero_add, zero_add] at hq
  have e : v422919 N l = v749107 r + w502884 q := by
    rw [v422919, hq, w240570, w586524, smul_add, Int.cast_natCast, inv_smul_smul₀ (NeZero.ne _), ← w971033]
  refine ⟨ex ((-1 : ℤ) * sym (w502884 q) (v749107 r)) * ex ((q.1 ⬝ᵥ q.2 : ℤ) : ℚ), r,
    (w621923 (w103710 q) (w221882 r) _).mul (w784501 _), fun a => ?_⟩
  have k := congrFun (w883849 1 (v749107 r) (w502884 q) (w385834 Ω)) a
  rw [h.w518426, w006831, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← w158689] at k
  rw [w791820 h, e, Rat.cast_intCast, mul_assoc, k, ← mul_assoc, ← w958366]
  simp [w287139]

theorem w672466 (h : w421579 Ω) (N₀ : N ≠ 0) (hN : Even N) (a : V (Fin g)) (r : w529675 (Fin g) N) :
    ∃ (u : w529675 (Fin g) 2 → ℂ) (t : _ → w529675 (Fin g) N × w529675 (Fin g) N), (∀ d, IsOfFinOrder (u d)) ∧
      2 ^ g * v779970 N Ω a r ^ 4 = ∑ d, u d * (v779970 N Ω (2 • a) (t d).1 * v779970 N Ω 0 (t d).2 ^ 3) := by
  obtain ⟨c, hc⟩ := w937697 h
  obtain ⟨j, hj⟩ := even_iff_two_dvd.1 hN
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ N₀))
  have w755921 (b : w529675 (Fin g) 2) : v422919 N ((j : ℤ) • up b) = v749107 b := by
    rw [v422919, w971033, w586524, smul_smul, hj]
    congr 1
    push_cast
    field_simp
  have sum (b : w529675 (Fin g) 2) : v422919 N (up r + up r + (j : ℤ) • up b) = v749107 r + v749107 r + v749107 b := by
    rw [← w755921, v422919, v422919, w240570, w240570, smul_add, smul_add, ← w971033]
  choose u s hu k using fun b : w529675 (Fin g) 2 => w519711 h N₀ (up r + up r + (j : ℤ) • up b)
  choose u' t hu' k' using fun b : w529675 (Fin g) 2 => w519711 h N₀ ((j : ℤ) • up b)
  refine ⟨fun d => ex (c d) * ex ((2 : ℤ) * sym (v749107 d) (v749107 r)) * u d * u' d ^ 3, fun d => (s d, t d), fun d =>
    (((w784501 _).mul (w621923 (w221882 d) (w221882 r) 2)).mul (hu d)).mul (hu' d).pow, ?_⟩
  rw [w791820 h, v159054, mul_pow, mul_left_comm, hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have e₁ := k d (2 • a)
  have e₂ := k' d 0
  simp only [sum, w755921, v159054, w313575, zero_add, Complex.ofReal_zero, mul_zero, w287139, one_mul,
    Complex.ofReal_one] at e₁ e₂
  have phase : ex (sym (v749107 r) a) ^ 4 * ex (sym (v749107 d) (a + v749107 r + (a + v749107 r))) =
      ex ((2 : ℤ) * sym (v749107 d) (v749107 r)) * ex (sym (v749107 r + v749107 r + v749107 d) (2 • a)) := by
    rw [← zpow_natCast, ← w368857, ← w958366, ← w958366, two_smul]
    simp only [w728276, w668331]
    push_cast
    ring_nf
  rw [v159054, Complex.ofReal_one, one_mul, one_mul, e₂,
    show a + v749107 r + (a + v749107 r) + v749107 d = 2 • a + (v749107 r + v749107 r + v749107 d) by rw [two_smul]; abel]
  linear_combination ex (c d) * (u' d * v779970 N Ω 0 (t d)) ^ 3 *
    (w385834 Ω (2 • a + (v749107 r + v749107 r + v749107 d)) * phase + ex ((2 : ℤ) * sym (v749107 d) (v749107 r)) * e₁)

end

theorem w816176 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) (N₀ : N ≠ 0) (hN : Even N) {i : L →+* ℂ}
    {a : V (Fin g)} {x x' w : w529675 (Fin g) N → L} (hx : v760179 i x (v779970 N Ω a))
    (hx' : v760179 i x' (v779970 N Ω (2 • a))) (hw : v760179 i w (v779970 N Ω 0)) :
    4 * logHeight x ≤ logHeight x' + 3 * logHeight w + 4 ^ g * finrank ℚ L := by
  have ne : ∀ {y : w529675 (Fin g) N → L} {b}, v760179 i y (v779970 N Ω b) → ∃ r, y r ≠ 0 := fun ⟨κ, _, e⟩ =>
    Function.ne_iff.1 fun z => w971493 h hN N₀ _ (e.trans (by ext; simp [z]))
  obtain ⟨r, hr⟩ := ne hx'
  obtain ⟨r', hr'⟩ := ne hw
  obtain ⟨κ, w568087, e⟩ := hx
  obtain ⟨μ, μ₀, e'⟩ := hx'
  obtain ⟨ν, w366876, e''⟩ := hw
  have k := w446921 (δ := w529675 (Fin g) 2) i (X := x ^ 4) (Y := fun p : _ × _ => x' p.1 * (w ^ 3) p.2)
    (Function.ne_iff.2 ⟨(r, r'), mul_ne_zero hr (pow_ne_zero 3 hr')⟩) (c := 2 ^ g * κ ^ 4 / (μ * ν ^ 3))
    (div_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ w568087)) (mul_ne_zero μ₀ (pow_ne_zero _ w366876)))
    fun b => by
      obtain ⟨u, t, hu, k⟩ := w672466 h N₀ hN a b
      refine ⟨u, t, hu, ?_⟩
      rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero μ₀ (pow_ne_zero _ w366876)), Finset.sum_mul]
      simp only [e, e', e'', Pi.smul_apply, Function.comp_apply, smul_eq_mul] at k
      simp only [Pi.pow_apply, map_mul, map_pow]
      exact (Eq.trans (by ring) k).trans (Finset.sum_congr rfl fun d _ => by ring)
  rw [logHeight_fun_mul_eq (Function.ne_iff.2 ⟨r, hr⟩) (Function.ne_iff.2 ⟨r', pow_ne_zero 3 hr'⟩), logHeight_pow,
    logHeight_pow] at k
  simpa [← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num] using k

theorem w867674.w914227.v479103 (h : o.w914227 η) : 0 ≤ η := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨j, k, j₀⟩ := ((h ε hε).and (Filter.eventually_gt_atTop 0)).exists
  exact nonneg_of_mul_nonneg_left ((logHeight_nonneg _).trans k) (by positivity)

theorem w867674.w914227.w019347 (h : o.w914227 η) (N₀ : N ≠ 0) (hN : Even N) (j : ℕ) :
    logHeight (o.y j) ≤ η * j ^ 2 + logHeight (o.y 0) + 4 ^ g * finrank ℚ L := by
  have c₀ : (0 : ℝ) ≤ 4 ^ g * finrank ℚ L := by positivity
  rcases j.eq_zero_or_pos with rfl | j₀
  · simp
  have step (n : ℕ) := w816176 o.w499241 N₀ hN (o.w799957 n) (mul_smul 2 n o.a ▸ o.w799957 (2 * n))
    (zero_smul ℕ o.a ▸ o.w799957 0)
  generalize (4 : ℝ) ^ g * finrank ℚ L = c at *
  have iterate (i : ℕ) : 4 ^ i * (logHeight (o.y j) - logHeight (o.y 0) - c) ≤
      logHeight (o.y (2 ^ i * j)) - logHeight (o.y 0) - c := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      linarith [step (2 ^ i * j)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have j₁ : (0 : ℝ) < j ^ 2 := by positivity
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (h (ε / j ^ 2) (by positivity))
  have k := hn (2 ^ n * j) (n.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ j₀))
  rw [Nat.cast_mul, mul_pow, Nat.cast_pow, ← pow_mul, mul_comm n 2, pow_mul, mul_left_comm, add_mul,
    div_mul_cancel₀ _ j₁.ne', show ((2 : ℕ) : ℝ) ^ 2 = 4 by norm_num] at k
  have := le_of_mul_le_mul_left ((iterate n).trans (by linarith [logHeight_nonneg (o.y 0)] : _ ≤ 4 ^ n * (η * j ^ 2 + ε)))
    (by positivity)
  linarith

end w595962
