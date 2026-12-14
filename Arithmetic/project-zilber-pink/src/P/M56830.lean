module

public import P.M60457
public import P.M84051
import P.M11041

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803

open w903466
namespace v232698
variable {R : w913560} (S : v232698 R)
abbrev v286093 := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F
def w623087 (w w' : S.v286093) : Prop := (fun p => dist (w p) (w' p)) =o[R.w113581] fun p => (S.lam p.1 : ℝ)
variable {S} {x z : S.X} {w w' w'' : S.v286093}

private theorem w395318 (c : ℝ) : (fun _ => c) =o[R.w113581] fun p => (S.lam p.1 : ℝ) := by
  exact isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp
    ((w352097.w838450 S).comp R.w150986)))
private theorem w892854 {e : ℕ × Nat.Primes → ℝ} (he : e =o[R.w113581] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.w113581, dist (w p) (w' p) ≤ e p) : S.w623087 w w' := by
  refine (IsBigO.of_bound' (h.mono fun p hp => ?_)).trans_isLittleO he
  rw [Real.norm_of_nonneg dist_nonneg]
  exact hp.trans (Real.le_norm_self _)
private theorem w020925 {a b e : ℕ × Nat.Primes → ℝ} {c : ℝ}
    (he : e =o[R.w113581] fun p => (S.lam p.1 : ℝ))
    (h : ∀ p, |a p - b p| ≤ e p) (ha : Tendsto (fun p => a p / S.lam p.1) R.w113581 (𝓝 c)) :
    Tendsto (fun p => b p / S.lam p.1) R.w113581 (𝓝 c) := by
  have hd : (fun p => a p - b p) =o[R.w113581] fun p => (S.lam p.1 : ℝ) :=
    (IsBigO.of_bound' (.of_forall fun p => (h p).trans (Real.le_norm_self _))).trans_isLittleO he
  simpa [sub_div] using ha.sub hd.tendsto_div_nhds_zero
theorem w623087.symm (h : S.w623087 w w') : S.w623087 w' w := by
  unfold w623087 at *
  simpa only [dist_comm] using h
theorem w623087.trans (h : S.w623087 w w') (h' : S.w623087 w' w'') : S.w623087 w w'' := by
  exact w892854 (IsLittleO.add h h') (.of_forall fun p => dist_triangle _ _ _)
theorem w120280 (h : ∀ᶠ p in R.w113581, w p = w' p) : S.w623087 w w' := by
  exact w892854 (w395318 0) (h.mono fun p hp => by simp [hp])
theorem w667377 {y} (h : S.v208099 y x.1) : S.v035323 x fun p => S.A.w420401 p.2 (y p.1) := by
  exact ⟨y, h, (w395318 0).congr_left fun p => (dist_self _).symm⟩
theorem v035323.w305471 (h : S.v035323 x w) (h' : S.v035323 x w') : S.w623087 w w' := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y₀, h₀, hn'⟩ := h'
  have lim : Tendsto (fun i => dist (y i) (y₀ i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [dist_self] using v208099.w844922 hy h₀
  refine w623087.trans (w623087.symm (w := fun p => S.A.w420401 p.2 (y p.1)) hn) (w623087.trans (w892854
    ((w352097.w118561 S lim).comp_tendsto R.w150986) (.of_forall fun p => ?_)) hn')
  simpa using (v746865.w586893 p.2).dist_le_mul (y p.1) (y₀ p.1)
theorem v035323.congr (h : S.v035323 x w) (e : S.w623087 w w') : S.v035323 x w' := by
  obtain ⟨y, hy, hn⟩ := h
  exact ⟨y, hy, w623087.trans (w := fun p => S.A.w420401 p.2 (y p.1)) hn e⟩
theorem w068444 {y y' : ℕ → S.A.M.F} {ρ : ℕ → ℕ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.w152852 (y i) ∧ S.A.w152852 (y' i) ∧ w904492.w327685 (y i) (ρ i) ∧
      w904492.w327685 (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3) :
    ∀ᶠ p in R.w113581, S.A.v345744 p.2 (y p.1) (y' p.1) ≤ 1 / R.J p.1 ^ 2 ∧
      dist (S.A.w420401 p.2 (y p.1 ⊞₂ y' p.1))
        (S.A.w420401 p.2 (y p.1) ⊞₂ S.A.w420401 p.2 (y' p.1)) ≤ 1 := by
  have hc := S.hA.nonneg
  have w124682 := (w913560.w508728 (R := R)).eventually_ge_atTop (8 + 2 * S.c₀)
  refine ((R.w077154 _ (.of_forall fun i P => v746865.w643934 P (y i) (y' i))
    ((h.and w124682).mono fun i ⟨⟨w971534, w197121, hy, hy', h1, hρ, hD, hD'⟩, w513829⟩ s => ?_)).and
    (R.w150986.eventually (h.and w124682))).mono
      fun p ⟨hp, ⟨w971534, w197121, hy, hy', _, hρ, _⟩, w513829⟩ => ⟨hp, ?_⟩
  · have box := S.hA.box _ _ 1 _ one_pos (by exact_mod_cast h1) w971534 w197121 (w438137.2 hy)
      (w438137.2 hy')
    have := (S.d.w729384 one_pos w971534 w197121 (w438137.2 hy)
      (w438137.2 hy')).sum_le_tsum s fun P _ =>
        mul_nonneg (Real.log_natCast_nonneg _) (v746865.w643934 P _ _)
    have := mul_le_mul_of_nonneg_left (Real.log_le_self (x := 2 * ρ i / 1) (by positivity))
      (mul_nonneg hc (Nat.cast_nonneg (ρ i)))
    have h3 := pow_nonneg (by linarith : 0 ≤ R.J i) 3
    simp only [v622112.w354763] at box
    beta_reduce
    simp only [mul_comm (S.A.v345744 _ _ _)]
    linarith [S.d.w285291 (w971534.box w197121), mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Nat.cast_nonneg _) hρ 2) hc, mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith :
      1 ≤ R.J i) (by norm_num : 2 ≤ 3)) hc, mul_le_mul_of_nonneg_right w513829 h3]
  · refine (sq_le_one_iff₀ dist_nonneg).1 ((S.d.w462413 one_pos w971534 w197121 (w438137.2 hy)
      (w438137.2 hy') p.2).1.trans ?_)
    have hcol := v746865.w643934 p.2 (y p.1) (y' p.1)
    beta_reduce at hp
    rw [le_div_iff₀ (by nlinarith)] at hp
    nlinarith [mul_nonneg hcol (by linarith : 0 ≤ R.J p.1)]
private theorem w929108 {f : ℕ → ℝ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have w513829 := w913560.w508728 (R := R)
  filter_upwards [hC,
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp w513829).eventually_ge_atTop C,
    w513829.eventually_gt_atTop 0] with i hi hb h0
  have h1 := Real.rpow_nonneg h0.le (1 / 10 : ℝ)
  have e : R.J i ^ (9 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) = R.J i := by
    rw [← Real.rpow_add h0]; norm_num
  replace hb : C ≤ R.J i ^ (9 / 10 : ℝ) := hb
  rw [Real.norm_of_nonneg h1] at hi
  linarith [Real.le_norm_self (f i), mul_le_mul_of_nonneg_right hb h1]
private theorem w668408.v050269 {y} (h : S.w668408 y) :
    ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y i) ≤ R.J i ^ 3 := by
  obtain ⟨C, hC⟩ := h.height.bound
  filter_upwards [hC, w929108 ((w352097.w503979 S).const_mul_left (max C 1)),
    w352097.w388164 R] with i hi hl w513829
  have hm := (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_right C 1)).trans hl
  have w632629 : 0 ≤ R.J i := by linarith
  rw [norm_mul, norm_pow, Real.norm_natCast, Real.norm_of_nonneg w632629] at hi
  have h0 : (0 : ℝ) ≤ S.lam i := Nat.cast_nonneg _
  nlinarith [(Real.le_norm_self (S.d.D (y i))).trans hi, le_max_left C 1, mul_nonneg h0 w632629,
    mul_nonneg (mul_nonneg h0 h0) w632629, sq_nonneg (R.J i)]
theorem v035323.box (h : S.v035323 x w) (h' : S.v035323 z w') : S.v035323 (x ⊞ z) fun p => w p ⊞₂ w' p := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y', hy', hn'⟩ := h'
  obtain ⟨ρ, w501155, hρ⟩ := hy.1.range
  obtain ⟨ρ', w980239, w694965⟩ := hy'.1.range
  have of_le : ∀ {u : S.A.M.F} {r r' : ℕ}, w904492.w327685 u r → r ≤ r' → w904492.w327685 u r' :=
    fun {u r r'} hu hr => ⟨hu.1, top_unique (hu.2.1 ▸ u.anti (by simpa using hr)),
      le_bot_iff.1 (hu.2.2 ▸ u.anti (by simpa using hr))⟩
  refine ⟨_, (v208099.box hy hy').1, w892854 ((w395318 1).add (hn.add hn'))
    ((w068444 (ρ := fun i => ρ i + ρ' i + 1) ?_).mono fun p hp =>
      (dist_triangle _ _ _).trans (add_le_add hp.2 (w903466.w933315 _ _ _ _)))⟩
  filter_upwards [w929108 ((hρ.add w694965).add (w352097.w952201 R 1)),
    w668408.v050269 hy.1, w668408.v050269 hy'.1] with i hi hD hD'
  exact ⟨hy.1.fin i, hy'.1.fin i, of_le (w501155 i) (by omega), of_le (w980239 i) (by omega), by omega,
    by push_cast; linarith, hD, hD'⟩
theorem v035323.smul (h : S.v035323 x w) (t : ℝ≥0) : S.v035323 (t • x) fun p => t • w p := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y', hy', -, w305471, -⟩ := v208099.smul hy t
  exact ⟨y', hy', w892854 ((w395318 2).add (hn.const_mul_left t)) (.of_forall fun p =>
    (dist_triangle _ (S.A.w420401 p.2 (t • y p.1)) _).trans (add_le_add
      (((v746865.w586893 p.2).dist_le_mul _ _).trans (by simpa using w305471 p.1))
      (le_of_eq (by rw [v746865.w817772, w903466.v039638]))))⟩
theorem v035323.v481252 (h : S.v035323 x w) (g : w675311) : S.v035323 (g • x) fun p => g p.1 • w p := by
  obtain ⟨y, hy, hn⟩ := h
  refine ⟨_, (v208099.v481252 hy g).1, hn.congr_left fun p => ?_⟩
  simp only [w058570.v050755, v746865.w925127]
  exact (((S.A.res p.2).w342734 (g p.1)).dist_eq _ _).symm
theorem w156057 : S.v035323 0 fun _ => 0 := by
  have h0 : ∀ P, S.A.w420401 P 0 = 0 := fun P => w560912.w200962 _ _ _
  exact ⟨fun _ => 0, w647756, (w395318 0).congr_left fun p => by simp [h0]⟩
private theorem w659298 {y} (h : S.v208099 y x.1) :
    Tendsto (fun p => w903466.w225675 (S.A.w420401 p.2 (y p.1)) / S.lam p.1) R.w113581 (𝓝 (w225675 x)) :=
  ((v208099.w795797 h).1.comp R.w150986).congr fun p => by
    simp only [Function.comp_apply, v746865.w466093]
private theorem v208099.w852351 {y y'} (h : S.v208099 y x.1) (h' : S.v208099 y' z.1) :
    Tendsto (fun p =>
    dist (S.A.w420401 p.2 (y p.1)) (S.A.w420401 p.2 (y' p.1)) / S.lam p.1) R.w113581 (𝓝 (dist x z)) := by
  obtain ⟨w, hw, hn⟩ := v035323.box (w667377 h) (w667377 h')
  have lim := ((((w659298 h).pow 2).const_mul 2).add (((w659298 h').pow 2).const_mul 2)).sub
    ((w020925 hn (fun p => by unfold w903466.w225675; exact abs_dist_sub_le _ _ _) (w659298 hw)
    (b := fun p => w903466.w225675 (S.A.w420401 p.2 (y p.1) ⊞₂ S.A.w420401 p.2 (y' p.1)))).pow 2) |>.sqrt
  rw [show 2 * w225675 x ^ 2 + 2 * w225675 z ^ 2 - w225675 (x ⊞ z) ^ 2 = dist x z ^ 2 by
    rw [w593988.w803044, w593988.w803044, w593988.w803044, w593988.w666272, w593988.w375710]; ring,
    Real.sqrt_sq dist_nonneg] at lim
  refine lim.congr fun p => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (Nat.cast_nonneg (S.lam p.1)))]
  simp only [div_pow, w903466.v758105, w903466.w909958]
  ring_nf
theorem v035323.w844922 (h : S.v035323 x w) (h' : S.v035323 z w') :
    Tendsto (fun p => dist (w p) (w' p) / S.lam p.1) R.w113581 (𝓝 (dist x z)) := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y', hy', hn'⟩ := h'
  refine w020925 (hn.add hn') (fun p => ?_) (v208099.w852351 hy hy')
  beta_reduce
  rw [← Real.dist_eq]
  exact dist_dist_dist_le _ _ _ _
theorem v035323.w795797 (h : S.v035323 x w) :
    Tendsto (fun p => w903466.w225675 (w p) / S.lam p.1) R.w113581 (𝓝 (w225675 x)) := by
  obtain ⟨y, hy, hn⟩ := h
  refine w020925 hn (fun p => ?_) (w659298 hy)
  beta_reduce
  exact abs_dist_sub_le _ _ _
theorem v035323.w826453 (h : S.v035323 x w) (h' : S.v035323 z w') :
    Tendsto (fun p => w903466.w530770 (w p) (w' p) / (S.lam p.1 : ℝ) ^ 2) R.w113581 (𝓝 (w530770 x z)) := by
  have lim := ((h.w795797.pow 2).add (h'.w795797.pow 2)).sub
    ((h.w844922 h').pow 2) |>.div_const 2
  rw [← w593988.w360990] at lim
  refine lim.congr fun p => ?_
  simp only [w903466.w530770, div_pow]
  ring
theorem v035323.v633342 (h : S.v035323 x w) (h' : S.v035323 z w) : x = z := by
  have lim := h.w844922 h'
  simp only [dist_self, zero_div] at lim
  exact dist_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds lim).symm
end v232698

end w357961.w075803
