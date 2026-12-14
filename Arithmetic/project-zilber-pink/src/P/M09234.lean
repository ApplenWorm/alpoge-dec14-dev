import P.M52891
import P.M15912
import P.M06135

set_option autoImplicit false

noncomputable section
namespace w184017
open NumberField Module

def v670591 (G : ℕ → ℕ) : w974679.One.w075764 := fun n F _ _ =>
  ((G n * (3 * (G n).factorial) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| + finrank ℚ F * finrank ℚ F)

theorem v728261 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

section
open w439130 w439130.V w439130.V.w618655 w439130.w906888 w439130.w906888.w487073

theorem w719616 (B : ℕ) (F : Type) [Field F] [NumberField F] : finrank ℚ F * v088870 B F ≤
    ((B * (3 * B.factorial) : ℕ) : ℝ) * (Real.log |(discr F : ℝ)| + finrank ℚ F * finrank ℚ F) := by
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have d0 : (0 : ℝ) < finrank ℚ F := by linarith
  have f1 : (1 : ℝ) ≤ B.factorial := Nat.one_le_cast.2 B.factorial_pos
  have h0 := Real.pow_div_factorial_le_exp _ (add_nonneg zero_le_one (Real.log_nonneg d1)) B
  rw [div_le_iff₀ (by linarith), Real.exp_add, Real.exp_log d0] at h0
  have h1 := mul_le_mul_of_nonneg_right (h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]) d0.le) (by linarith))) d0.le
  have h2 := mul_le_mul_of_nonneg_right f1 (v728261 F)
  have h3 : finrank ℚ F * w836812 F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ d0.ne'
  rw [v088870, mul_left_comm, Nat.cast_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  push_cast
  linarith [v728261 F]

theorem w829321 {G : ℕ → ℕ} (h : w451509.w299671 G) : w974679.One.w791347 G (v670591 G) :=
  fun n σ ν B _ _ _ _ _ _ β ρ h1 h2 F _ _ x v w456038 w475049 w303567 w824431 => (h n σ ν B β ρ h1 h2 F x v ⟨w456038, w475049, w303567, w824431⟩).imp_right
    fun e => e.trans (add_le_add le_rfl (w719616 _ F))

end

open w810138 w810138.N w228282 w228282.w642562

def w468242 (G : ℕ → ℕ) (g M : ℕ) : ℕ :=
  v160903 G g * (w277889.w023460 (w595962.w211005 g M (4 * (g + 1).factorial)) + 1) +
    ∑ n ∈ Finset.range (v160903 G g), G n * (3 * (G n).factorial)

open w595962 in
theorem w222033 {G : ℕ → ℕ} (h : w974679.One.w791347 G (v670591 G)) {g M : ℕ} (M0 : M ≠ 0) (hM : w421336 G g ∣ M)
    (k : w870640) [NumberField k] (z : w644027 g M k) :
    Height.logHeight z.y / finrank ℚ k ≤ w468242 G g M * (w909225 k + finrank ℚ k) := by
  have w314287 : w493923 g ≠ 0 := by unfold w493923; positivity
  have w677466 : 4 ∣ w493923 g := Dvd.dvd.mul_right (pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)) _
  have w702372 := v728261 k
  have d1 : (1 : ℝ) ≤ finrank ℚ k := Nat.one_le_cast.2 finrank_pos
  have := w064146 h w602587 w692273 w111656
    (w375055 w602587 w692273 w111656) (even_iff_two_dvd.2 (dvd_trans (by norm_num) w677466))
    ((w561484 g).w751606 w814561 w503005 w314287) M0 hM
    ((w561484 g).w973394 w814561 w503005 w359012 w412323 w048753 (by positivity) M0 w677466
      ((dvd_mul_right _ _).trans hM)) k (fun m => by unfold v670591; positivity) z
  rw [div_le_iff₀ (by linarith), mul_assoc, add_mul, w909225, div_mul_cancel₀ _ (by linarith), w468242, Nat.cast_add, add_mul,
    Nat.cast_sum, Finset.sum_mul]
  refine this.trans (add_le_add ?_ le_rfl)
  rw [← v160903]
  push_cast
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

def w774990 (g M C : ℕ) : Prop := ∀ τ ∈ w499241 g, ∀ (k : w870640) [NumberField k] (y : w529675 g M × w529675 g M → k),
  w642562.w882505 M ∈ k → (∀ c, (y c : ℂ) = w814753 M τ c.1 / w814753 M τ c.2) → ht y ≤ C * (w909225 k + finrank ℚ k)

open w810138.w052580 w439130.w611278 Complex in
theorem w651117 (h0 : v019152) {g M C : ℕ} (hM : 0 < M) (h : ∀ (k : w870640) [NumberField k] (z : w595962.w644027 g M k),
    Height.logHeight z.y / finrank ℚ k ≤ C * (w909225 k + finrank ℚ k)) : w774990 g M (Fintype.card (w529675 g M) ^ 2 * C) := by
  haveI : NeZero M := ⟨hM.ne'⟩
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  intro τ hτ k _ Y hζ hY
  have w702372 : 0 ≤ w909225 k := div_nonneg (v728261 k) (Nat.cast_nonneg _)
  rw [Nat.cast_mul, Nat.cast_pow]
  by_cases n0 : w814753 M τ = 0
  · have : Y = 0 := _root_.funext fun c => Subtype.ext (by simp [hY, n0])
    rw [this, ht]
    simp only [Pi.zero_apply, Height.logHeight₁_zero, Finset.sum_const_zero, zero_div]
    positivity
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 n0
  have hc₀ : w814753 M τ c₀ ≠ 0 := hc₀
  let y : w529675 g M → k := fun c => Y (c, c₀)
  choose n hn using fun i => w252177 (M := M) hτ.1 i
  let ζ : k := ⟨_, hζ⟩
  have hζ1 : ζ ^ (8 * M ^ 2) = 1 := by
    refine Subtype.ext ?_
    show ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1
    rw [← zpow_natCast, ← w228187]
    refine Eq.trans ?_ (w158689 1)
    congr 1
    push_cast; field_simp
  have hb := h k ⟨τ, algebraMap k ℂ, fun c => y (v157470.symm c) / ζ ^ n (v157470.symm c), hτ, ⟨ζ ^ 4, by
      show ex (1 / (8 * M ^ 2)) ^ 4 = _
      rw [ex, w242173.K.ex, ← exp_nat_mul]
      congr 1
      push_cast; field_simp; ring⟩, w814753 M τ c₀, hc₀, _root_.funext fun c => by
      obtain ⟨i, rfl⟩ := v157470.surjective c
      have h1 : algebraMap k ℂ (y i) = w814753 M τ i / w814753 M τ c₀ := hY (i, c₀)
      have h2 : algebraMap k ℂ ζ = ex (1 / (8 * M ^ 2)) := rfl
      have h3 := w714227 (1 / (8 * M ^ 2))
      simp only [Pi.smul_apply, Function.comp_apply, Equiv.symm_apply_apply, map_div₀, map_pow, h1, h2,
        smul_eq_mul]
      rw [hn i]
      generalize ex (1 / (8 * M ^ 2)) = w at h3 ⊢
      field_simp⟩
  have he : Height.logHeight (fun c : w935068 g M => y (v157470.symm c) / ζ ^ n (v157470.symm c)) =
      Height.logHeight y := by
    rw [← Height.logHeight_comp_equiv (v157470 (g := g) (M := M)).symm y]
    refine w595962.w637250 fun v c => ?_
    have w573381 : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (by positivity : 8 * M ^ 2 ≠ 0)).1
      (by rw [← map_pow, hζ1, map_one])
    rw [map_div₀, map_pow, w573381, one_pow, div_one]
    rfl
  have e : w958879 (w814753 M τ) = Height.logHeight y / Module.finrank ℚ k := ((h0.1 _ _).1 _ ⟨k, inferInstance, y, _, hc₀,
    fun c => by simpa [hc₀] using (hY (c₀, c₀)).symm.trans (congrArg Subtype.val (congrFun c c₀)),
    fun i => by rw [show (y i : ℂ) = _ from hY (i, c₀), mul_div_cancel₀ _ hc₀],
    (div_mul_cancel₀ _ (Nat.cast_pos.2 Module.finrank_pos).ne').symm⟩).1
  rw [mul_assoc]
  refine ((h0.1 _ _).2.2.2 k Y n0 hY).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [e, ← he]
  exact hb

theorem w774990.mono {g M C C' : ℕ} (h : w774990 g M C) (l : C ≤ C') : w774990 g M C' := fun τ hτ k _ y h1 h2 =>
  (h τ hτ k y h1 h2).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l)
    (add_nonneg (div_nonneg (v728261 k) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))

open w299695 w299695.G in
theorem w447589 {c R g M : ℕ} {G : ℕ → ℕ} (h : w534253 c G) (hR : w524132 R) (hg : g ≤ R) (hM : M ≤ R) (hc : c ≤ E 1 R) :
    Fintype.card (w529675 g M) ^ 2 * w468242 G g M ≤ E 7 R := by
  have h0 := w587554 h hR hg hc
  have h1 : ∑ n ∈ Finset.range (v160903 G g), G n * (3 * (G n).factorial) ≤ E 6 R := up (v791119 (k := 4) hR (Le.v078602
    (Le.v570375 (by rw [Finset.card_range]; exact up h0)) fun n hn => by
      have := h.up hR ((Finset.mem_range.1 hn).le.trans h0) (up hc)
      repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775))
  have h2 : v160903 G g * (w277889.w023460 (w595962.w211005 g M (4 * (g + 1).factorial)) + 1) ≤ E 6 R :=
    (Nat.le_add_right _ _).trans (w813017 h hR hg hM hc).1
  have h3 := w718892 6 hg
  have h4 := w718892 6 hM
  refine v791119 (k := 6) hR ?_
  rw [w468242, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum, Fintype.card_fin]
  repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775

open w299695 w299695.G in
theorem w241435 (h0 : v019152) {R g M : ℕ} (hR : w524132 R) (hg : g ≤ R) (hM : 0 < M) (hR' : M ≤ R) (hd : w421336 w606751.size g ∣ M) :
    w774990 g M (E 7 R) :=
  (w651117 h0 hM (w222033 (w829321 w606751.w590043) hM.ne' hd)).mono (w447589 w503045 hR hg hR' (v764192 hR))

end w184017
