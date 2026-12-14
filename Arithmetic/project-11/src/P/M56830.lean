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

private theorem w454704 : Tendsto (fun p => (S.lam p.1 : ℝ)) R.w113581 atTop := (w352097.w838450 S).comp R.w150986
private theorem w395318 (c : ℝ) : (fun _ => c) =o[R.w113581] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp w454704))
private theorem w892854 {e : ℕ × Nat.Primes → ℝ} (he : e =o[R.w113581] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.w113581, dist (w p) (w' p) ≤ e p) : S.w623087 w w' :=
  IsBigO.trans_isLittleO (.of_bound' (h.mono fun _ hp =>
    (Real.norm_of_nonneg dist_nonneg).trans_le (hp.trans (le_abs_self _)))) he
private theorem w020925 {a b e : ℕ × Nat.Primes → ℝ} {c : ℝ} (he : e =o[R.w113581] fun p => (S.lam p.1 : ℝ))
    (h : ∀ p, |a p - b p| ≤ e p) (ha : Tendsto (fun p => a p / S.lam p.1) R.w113581 (𝓝 c)) :
    Tendsto (fun p => b p / S.lam p.1) R.w113581 (𝓝 c) := by
  refine ha.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) he.tendsto_div_nhds_zero)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (h p) (Nat.cast_nonneg _)

theorem w623087.symm (h : S.w623087 w w') : S.w623087 w' w := IsLittleO.congr_left h fun _ => dist_comm _ _
theorem w623087.trans (h : S.w623087 w w') (h' : S.w623087 w' w'') : S.w623087 w w'' :=
  w892854 (IsLittleO.add h h') (.of_forall fun _ => dist_triangle _ _ _)
theorem w120280 (h : ∀ᶠ p in R.w113581, w p = w' p) : S.w623087 w w' :=
  w892854 (isLittleO_zero _ _) (h.mono fun _ hp => (dist_eq_zero.2 hp).le)
theorem w667377 {y} (h : S.v208099 y x.1) : S.v035323 x fun p => S.A.w420401 p.2 (y p.1) :=
  ⟨y, h, w120280 (.of_forall fun _ => rfl)⟩
private theorem v035323.w989491 {y} (h : S.v035323 x w) (hy : S.v208099 y x.1) : S.w623087 (fun p => S.A.w420401 p.2 (y p.1)) w := by
  obtain ⟨y', hy', e⟩ := h
  have close := w352097.w118561 S (dist_self x.1 ▸ v208099.w844922 hy hy')
  refine w623087.trans (w892854 (close.comp_tendsto R.w150986) (.of_forall fun p => ?_)) e
  simpa using (v746865.w586893 p.2).dist_le_mul (y p.1) (y' p.1)
theorem v035323.w305471 (h : S.v035323 x w) (h' : S.v035323 x w') : S.w623087 w w' :=
  (h.w989491 (S.w851747 x)).symm.trans (h'.w989491 (S.w851747 x))
theorem v035323.congr (h : S.v035323 x w) (e : S.w623087 w w') : S.v035323 x w' :=
  h.imp fun _ hy => ⟨hy.1, w623087.trans hy.2 e⟩

private theorem w445333 {y y' : S.A.M.F} {ρ : ℕ} (w971534 : S.A.w152852 y) (w197121 : S.A.w152852 y') (hy : w904492.w327685 y ρ)
    (hy' : w904492.w327685 y' ρ) (hρ : 1 ≤ ρ) (s : Finset Nat.Primes) :
    ∑ P ∈ s, S.A.v345744 P y y' * Real.log P ≤ S.d.D y + S.d.D y' + 2 * S.c₀ * (ρ : ℝ) ^ 2 := by
  have one : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have w484530 := w438137.2 hy
  have w880654 := w438137.2 hy'
  have box := S.hA.box y y' 1 ρ one_pos one w971534 w197121 w484530 w880654
  have part := (S.d.w729384 one_pos w971534 w197121 w484530 w880654).sum_le_tsum s fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (v746865.w643934 ℓ y y')
  have log : Real.log (2 * ρ) ≤ 2 * ρ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have w194281 := mul_le_mul_of_nonneg_left log (mul_nonneg S.hA.nonneg (by linarith : (0 : ℝ) ≤ ρ))
  simp only [v622112.w354763, div_one] at box
  simp only [mul_comm _ (Real.log _)]
  linarith [S.d.w285291 (w971534.box w197121)]
theorem w068444 {y y' : ℕ → S.A.M.F} {ρ : ℕ → ℕ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.w152852 (y i) ∧ S.A.w152852 (y' i) ∧ w904492.w327685 (y i) (ρ i) ∧ w904492.w327685 (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3) :
    ∀ᶠ p in R.w113581, S.A.v345744 p.2 (y p.1) (y' p.1) ≤ 1 / R.J p.1 ^ 2 ∧
      dist (S.A.w420401 p.2 (y p.1 ⊞₂ y' p.1)) (S.A.w420401 p.2 (y p.1) ⊞₂ S.A.w420401 p.2 (y' p.1)) ≤ 1 := by
  have top := R.w513829.mono_left R.hU
  have small := R.w077154 (fun i P => S.A.v345744 P (y i) (y' i))
    (.of_forall fun i P => v746865.w643934 P _ _) (by
      filter_upwards [h, top.eventually_ge_atTop 1, top.eventually_ge_atTop (2 + 2 * S.c₀)]
        with i ⟨w971534, w197121, hy, hy', one, range, hD, hD'⟩ h₁ h₂ s
      have sq : (ρ i : ℝ) ^ 2 ≤ R.J i ^ 3 :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) range 2).trans (pow_le_pow_right₀ h₁ (by norm_num))
      calc _ ≤ _ := w445333 w971534 w197121 hy hy' one s
        _ ≤ (2 + 2 * S.c₀) * R.J i ^ 3 := by linarith [mul_le_mul_of_nonneg_left sq S.hA.nonneg]
        _ ≤ R.J i * R.J i ^ 3 := by gcongr
        _ = R.J i ^ 4 := by ring)
  filter_upwards [small, R.w150986.eventually h, R.w150986.eventually (top.eventually_ge_atTop 8)]
    with p hp ⟨w971534, w197121, hy, hy', _, range, _⟩ w641148
  refine ⟨hp, (sq_le_one_iff₀ dist_nonneg).1 ?_⟩
  calc _ ≤ _ := (S.d.w462413 one_pos w971534 w197121 (w438137.2 hy) (w438137.2 hy') p.2).1
    _ ≤ R.J p.1 * R.J p.1 * (1 / R.J p.1 ^ 2) := by
      gcongr
      exact v746865.w643934 _ _ _
    _ = 1 := by field_simp

private theorem w929108 {f : ℕ → ℝ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have top := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp (R.w513829.mono_left R.hU)
  filter_upwards [hC, top.eventually_ge_atTop C, w352097.w388164 R] with i hi w641148 one
  have pos : 0 ≤ R.J i ^ (1 / 10 : ℝ) := by positivity
  calc f i ≤ C * R.J i ^ (1 / 10 : ℝ) := (le_abs_self _).trans (Real.norm_of_nonneg pos ▸ hi)
    _ ≤ R.J i ^ (1 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right w641148 pos
    _ ≤ R.J i ^ (1 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le one (by norm_num)
    _ = R.J i := Real.rpow_one _
private theorem w668408.v050269 {y} (h : S.w668408 y) : ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y i) ≤ R.J i ^ 3 := by
  obtain ⟨C, hC⟩ := h.height.bound
  filter_upwards [hC, w929108 (w352097.w503979 S), w929108 ((w352097.w503979 S).const_mul_left C),
    w352097.w388164 R] with i hi h₁ h₂ one
  calc S.d.D (y i) ≤ C * S.lam i * (S.lam i * R.J i) := by
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i)] at hi
        exact (le_abs_self _).trans (hi.trans_eq (by ring))
    _ ≤ R.J i * (R.J i * R.J i) := mul_le_mul h₂ (by gcongr) (by positivity) (by positivity)
    _ = R.J i ^ 3 := by ring
private theorem w668408.w447613 {y y'} (h : S.w668408 y) (h' : S.w668408 y') : ∃ ρ : ℕ → ℕ,
    ∀ᶠ i in (R.U : Filter ℕ), S.A.w152852 (y i) ∧ S.A.w152852 (y' i) ∧ w904492.w327685 (y i) (ρ i) ∧ w904492.w327685 (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3 := by
  obtain ⟨ρ, w501155, hρ⟩ := h.range
  obtain ⟨ρ', w980239, w694965⟩ := h'.range
  refine ⟨fun i => ρ i + ρ' i + 1, ?_⟩
  filter_upwards [w929108 ((hρ.add w694965).add (w352097.w952201 R 1)), h.v050269, h'.v050269] with i hi hD hD'
  exact ⟨h.fin i, h'.fin i, (w501155 i).mono (by omega), (w980239 i).mono (by omega), by omega, by exact_mod_cast hi,
    hD, hD'⟩

theorem v035323.box (h : S.v035323 x w) (h' : S.v035323 z w') : S.v035323 (x ⊞ z) fun p => w p ⊞₂ w' p := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  obtain ⟨ρ, hρ⟩ := w668408.w447613 hy.1 hy'.1
  refine ⟨_, (v208099.box hy hy').1, w892854 ((w395318 1).add (e.add e')) ?_⟩
  exact (w068444 hρ).mono fun p hp => (dist_triangle _ _ _).trans (add_le_add hp.2 (w933315 _ _ _ _))
theorem v035323.smul (h : S.v035323 x w) (t : ℝ≥0) : S.v035323 (t • x) fun p => t • w p := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', -, close, -⟩ := v208099.smul hy t
  refine ⟨y', hy', w892854 ((w395318 2).add (e.const_mul_left t)) (.of_forall fun p => ?_)⟩
  have short := (v746865.w586893 p.2).dist_le_mul (y' p.1) (t • y p.1)
  rw [NNReal.coe_one, one_mul, v746865.w817772] at short
  exact (dist_triangle _ _ _).trans (add_le_add (short.trans (close p.1)) (w903466.v039638 t _ _).le)
theorem v035323.v481252 (h : S.v035323 x w) (g : w675311) : S.v035323 (g • x) fun p => g p.1 • w p := by
  obtain ⟨y, hy, e⟩ := h
  refine ⟨_, (v208099.v481252 hy g).1, e.congr_left fun p => ?_⟩
  rw [w058570.v050755, v746865.w925127]
  exact (((S.A.res p.2).w342734 (g p.1)).dist_eq _ _).symm
theorem w156057 : S.v035323 0 fun _ => 0 :=
  (w667377 (x := 0) w647756).congr (w120280 (.of_forall fun p =>
    w196176.1 ((v746865.w466093 p.2 0).trans w986523)))

private theorem v208099.w555880 {y y'} (h : S.v208099 y x.1) (h' : S.v208099 y' z.1) : Tendsto (fun p =>
    w903466.w530770 (S.A.w420401 p.2 (y p.1)) (S.A.w420401 p.2 (y' p.1)) / (S.lam p.1 : ℝ) ^ 2) R.w113581 (𝓝 (w530770 x z)) := by
  obtain ⟨ρ, hρ⟩ := w668408.w447613 h.1 h'.1
  have low := (v208099.w826453 h h').comp R.w150986
  have top := (tendsto_pow_atTop two_ne_zero).comp (w454704 (S := S))
  have high := low.add (tendsto_const_nhds (x := 4).div_atTop top)
  rw [add_zero] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
    (.of_forall fun p => div_le_div_of_nonneg_right (v746865.w191662 p.2 _ _) (sq_nonneg _)) ?_
  filter_upwards [w068444 hρ, R.w150986.eventually hρ, R.w150986.eventually (w352097.w388164 R)]
    with p hp ⟨w971534, w197121, hy, hy', _, range, _⟩ one
  have gp := (S.d.w462413 one_pos w971534 w197121 (w438137.2 hy) (w438137.2 hy') p.2).2
  have small : ρ p.1 * S.A.v345744 p.2 (y p.1) (y' p.1) ≤ 1 :=
    calc _ ≤ R.J p.1 ^ 2 * (1 / R.J p.1 ^ 2) :=
          mul_le_mul (range.trans (le_self_pow₀ one two_ne_zero)) hp.1 (v746865.w643934 _ _ _) (sq_nonneg _)
      _ = 1 := by field_simp
  simp only [Function.comp_apply, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
private theorem v208099.w940938 {y} (h : S.v208099 y x.1) :
    Tendsto (fun p => w903466.w225675 (S.A.w420401 p.2 (y p.1)) / S.lam p.1) R.w113581 (𝓝 (w225675 x)) :=
  ((v208099.w795797 h).1.comp R.w150986).congr fun p => by rw [v746865.w466093]; rfl
private theorem v208099.w852351 {y y'} (h : S.v208099 y x.1) (h' : S.v208099 y' z.1) : Tendsto (fun p =>
    dist (S.A.w420401 p.2 (y p.1)) (S.A.w420401 p.2 (y' p.1)) / S.lam p.1) R.w113581 (𝓝 (dist x z)) := by
  have sq := (((h.w940938.pow 2).add (h'.w940938.pow 2)).sub
    ((h.w555880 h').const_mul 2)).sqrt
  rw [w593988.w803044, w593988.w803044, ← w593988.w375710, Real.sqrt_sq dist_nonneg] at sq
  refine sq.congr fun p => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (Nat.cast_nonneg _)), div_pow (dist _ _), v758105]
  congr 1
  ring

theorem v035323.w844922 (h : S.v035323 x w) (h' : S.v035323 z w') :
    Tendsto (fun p => dist (w p) (w' p) / S.lam p.1) R.w113581 (𝓝 (dist x z)) := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨y', hy', e'⟩ := h'
  exact w020925 (e.add e') (fun p => dist_dist_dist_le _ _ _ _) (v208099.w852351 hy hy')
theorem v035323.w795797 (h : S.v035323 x w) : Tendsto (fun p => w903466.w225675 (w p) / S.lam p.1) R.w113581 (𝓝 (w225675 x)) :=
  h.w844922 w156057
theorem v035323.w826453 (h : S.v035323 x w) (h' : S.v035323 z w') :
    Tendsto (fun p => w903466.w530770 (w p) (w' p) / (S.lam p.1 : ℝ) ^ 2) R.w113581 (𝓝 (w530770 x z)) := by
  rw [w593988.w360990]
  refine ((((h.w795797.pow 2).add (h'.w795797.pow 2)).sub ((h.w844922 h').pow 2)).div_const 2).congr
    fun p => ?_
  rw [w903466.w530770]
  ring
theorem v035323.v633342 (h : S.v035323 x w) (h' : S.v035323 z w) : x = z :=
  dist_eq_zero.1 (tendsto_nhds_unique (h.w844922 h') (by simp))
end v232698

end w357961.w075803
