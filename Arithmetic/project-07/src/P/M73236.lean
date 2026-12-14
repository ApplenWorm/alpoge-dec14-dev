module

public import P.M27851
public import P.M56830

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803
open w903466

namespace w913560
variable (R : w913560)
def v594492 (i : ℕ) : ℝ := R.J i ^ (1 / 20 : ℝ)
def w687699 (i : ℕ) : ℕ := ⌈R.v594492 i ^ 3⌉₊
theorem w661113 (c : ℝ) : ∀ᶠ i in (R.U : Filter ℕ), c ≤ R.v594492 i :=
  ((tendsto_rpow_atTop (by norm_num)).comp w508728).eventually_ge_atTop c
theorem w938157 : ∀ᶠ i in (R.U : Filter ℕ), R.J i = R.v594492 i ^ 20 ∧ R.J i ^ (1 / 10 : ℝ) = R.v594492 i ^ 2 := by
  filter_upwards [w508728.eventually_ge_atTop 0] with i h
  constructor
  · rw [v594492, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
  · rw [v594492, ← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num
theorem w793483 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.w687699 i ∧ R.v594492 i ^ 3 ≤ R.w687699 i ∧ (R.w687699 i : ℝ) ≤ 2 * R.v594492 i ^ 3 := by
  filter_upwards [R.w661113 1] with i h
  have h₁ : 1 ≤ R.v594492 i ^ 3 := one_le_pow₀ h
  exact ⟨Nat.one_le_ceil_iff.2 (by linarith), Nat.le_ceil _,
    (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)⟩
end w913560

theorem w551011 {c t : ℝ} {a b : ℕ} (hc : c ≤ t) (ht : 1 ≤ t) (hab : a < b) : c * t ^ a ≤ t ^ b :=
  calc c * t ^ a ≤ t * t ^ a := by gcongr
    _ = t ^ (a + 1) := by ring
    _ ≤ t ^ b := pow_le_pow_right₀ ht hab

theorem w245866 {A : v746865} {d : v622112 A} {C t : ℝ} (hC : 0 ≤ C) {y : Fin 3 → A.M.F} {ρ : ℕ} (ht : 13 ≤ t)
    (w039145 : 5 * C ≤ t) (hρ : (ρ : ℝ) ≤ 4 * t ^ 3) (hD : ∀ v, d.D (y v) ≤ t ^ 24) : w367527 d C y ρ ≤ t ^ 60 := by
  have t1 : 1 ≤ t := by linarith
  have r : (3 * ρ + 1 : ℝ) ≤ t ^ 4 := by
    have := w551011 ht t1 (by norm_num : 3 < 4)
    linarith [one_le_pow₀ (n := 3) t1]
  have w553964 : Real.log (2 * (3 * ρ + 1)) ≤ 2 * t ^ 4 :=
    (Real.log_le_self (by positivity)).trans (by linarith)
  have w473521 : 0 ≤ Real.log (2 * (3 * ρ + 1)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ρ])
  have inner : ∑ v, d.D (y v) + (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ 5 * t ^ 24 := by
    have : (3 * ρ + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ (t ^ 4) ^ 2 * (2 * t ^ 4) := by gcongr
    have := pow_le_pow_right₀ t1 (by norm_num : 12 ≤ 24)
    rw [Fin.sum_univ_three]
    linarith [hD 0, hD 1, hD 2]
  calc w367527 d C y ρ ≤ C * (3 * ρ + 1) ^ 2 * (5 * t ^ 24) := mul_le_mul_of_nonneg_left inner (by positivity)
    _ ≤ C * (t ^ 4) ^ 2 * (5 * t ^ 24) := by gcongr
    _ = 5 * C * t ^ 32 := by ring
    _ ≤ t ^ 60 := w551011 w039145 t1 (by norm_num)

namespace v232698
variable {R : w913560} (S : v232698 R)
theorem w790758 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (R.J i) ≤ S.lam i ∧ (S.lam i : ℝ) ≤ R.v594492 i :=
  (S.w571296.and S.w084376).filter_mono R.hU
theorem w035727 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp S.w838450).mono_left R.hU

def w143539 (k : ℕ) (y : ℕ → S.A.M.F) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), S.A.w152852 (y i) ∧ w904492.w327685 (y i) (k * R.w687699 i) ∧ S.d.D (y i) ≤ R.v594492 i ^ (22 + k)
variable {S} {y z : ℕ → S.A.M.F}

theorem w566324 (h : S.w668408 y) : S.w143539 1 y := by
  obtain ⟨ρ, hρ, hO⟩ := h.range
  obtain ⟨c, hc⟩ := hO.bound
  obtain ⟨c', hc'⟩ := h.height.bound
  filter_upwards [hc, hc', R.w661113 c, R.w661113 (max c' 0), R.w661113 1, R.w938157, R.w793483, S.w790758] with
    i hc hc' w525304 w956788 t1 ⟨e₁, e₂⟩ ⟨_, r, _⟩ ⟨_, hl⟩
  refine ⟨h.fin i, (hρ i).mono ?_, ?_⟩
  · rw [e₂, Real.norm_natCast, Real.norm_of_nonneg (by positivity)] at hc
    have := hc.trans ((w551011 w525304 t1 (by norm_num)).trans r)
    rw [one_mul]
    exact_mod_cast this
  · rw [e₁, Real.norm_of_nonneg (r := _ * _) (by positivity)] at hc'
    calc S.d.D (y i) ≤ c' * (S.lam i ^ 2 * R.v594492 i ^ 20) := (le_abs_self _).trans hc'
      _ ≤ max c' 0 * (R.v594492 i ^ 2 * R.v594492 i ^ 20) := by gcongr; exact le_max_left _ _
      _ = max c' 0 * R.v594492 i ^ 22 := by ring
      _ ≤ _ := w551011 w956788 t1 (by norm_num)

theorem w143539.box (h : S.w143539 1 y) (h' : S.w143539 1 z) : S.w143539 2 fun i => y i ⊞₂ z i := by
  filter_upwards [h, h', R.w661113 (2 + 8 * S.c₀), R.w661113 1, R.w793483] with i ⟨f, r, hD⟩ ⟨f', r', hD'⟩ w525304 t1
    ⟨r₁, _, r₂⟩
  rw [one_mul] at r r'
  refine ⟨f.box f', two_mul (R.w687699 i) ▸ r.box r', ?_⟩
  have box := S.d.w659418 (v746865.v001272.triv S.A) S.hA.box one_pos (by exact_mod_cast r₁) f f'
    (w438137.2 r) (w438137.2 r')
  simp only [v622112.w115126, div_one] at box
  have c0 := S.hA.nonneg
  have w553964 : Real.log (2 * R.w687699 i) ≤ 4 * R.v594492 i ^ 3 := (Real.log_le_self (by positivity)).trans (by linarith)
  calc S.d.D (y i ⊞₂ z i) ≤ R.v594492 i ^ 23 + R.v594492 i ^ 23 + S.c₀ * (2 * R.v594492 i ^ 3) * (4 * R.v594492 i ^ 3) := by
        refine box.trans (add_le_add (add_le_add hD hD') ?_)
        refine (mul_le_mul_of_nonneg_left w553964 (by positivity)).trans ?_
        gcongr
    _ = 2 * R.v594492 i ^ 23 + 8 * S.c₀ * R.v594492 i ^ 6 := by ring
    _ ≤ 2 * R.v594492 i ^ 23 + 8 * S.c₀ * R.v594492 i ^ 23 := by gcongr; norm_num
    _ = (2 + 8 * S.c₀) * R.v594492 i ^ 23 := by ring
    _ ≤ _ := w551011 w525304 t1 (by norm_num)

theorem w876949 (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.w152852 (y i) ∧ w904492.w327685 (y i) (3 * R.w687699 i) ∧
      S.d.D (y i) ≤ R.v594492 i ^ 60)
    (h' : ∀ᶠ i in (R.U : Filter ℕ), S.A.w152852 (z i) ∧ w904492.w327685 (z i) (3 * R.w687699 i) ∧ S.d.D (z i) ≤ R.v594492 i ^ 60) :
    ∀ᶠ p in R.w113581, dist (S.A.w420401 p.2 (y p.1 ⊞₂ z p.1)) (S.A.w420401 p.2 (y p.1) ⊞₂ S.A.w420401 p.2 (z p.1)) ≤ 1 := by
  refine (w068444 (ρ := fun i => 3 * R.w687699 i) ?_).mono fun p hp => hp.2
  filter_upwards [h, h', R.w661113 6, R.w938157, R.w793483] with i ⟨f, r, hD⟩ ⟨f', r', hD'⟩ w673434 ⟨e, _⟩ ⟨r₁, _, r₂⟩
  have e' : R.J i ^ 3 = R.v594492 i ^ 60 := by rw [e]; ring
  refine ⟨f, f', r, r', by omega, ?_, e' ▸ hD, e' ▸ hD'⟩
  have := w551011 w673434 (by linarith) (by norm_num : 3 < 20)
  push_cast
  linarith

theorem w143539.v925712 (h : S.w143539 1 y) : ∀ᶠ i in (R.U : Filter ℕ), S.A.w152852 (y i) ∧ w904492.w327685 (y i) (3 * R.w687699 i) ∧
    S.d.D (y i) ≤ R.v594492 i ^ 60 := by
  filter_upwards [h, R.w661113 1] with i ⟨f, r, hD⟩ t1
  exact ⟨f, r.mono (by omega), hD.trans (pow_le_pow_right₀ t1 (by norm_num))⟩

theorem w142713 {k : ℕ} (hk : k ≤ 2) {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.w143539 k (y v)) :
    (∀ᶠ i in (R.U : Filter ℕ), S.A.w152852 (w634286 S.A (y · i)) ∧ w904492.w327685 (w634286 S.A (y · i)) (3 * (k * R.w687699 i)) ∧
      S.d.D (w634286 S.A (y · i)) ≤ R.v594492 i ^ 60) ∧
    ∀ᶠ p in R.w113581, dist (S.A.w420401 p.2 (w634286 S.A (y · p.1))) (w958327 S.A p.2 fun v => S.A.w420401 p.2 (y v p.1)) ≤ 1 := by
  have range : ∀ᶠ i in (R.U : Filter ℕ), ((k * R.w687699 i : ℕ) : ℝ) ≤ 4 * R.v594492 i ^ 3 := by
    filter_upwards [R.w793483] with i ⟨_, _, r⟩
    have : (k : ℝ) * R.w687699 i ≤ 2 * R.w687699 i := by gcongr; exact_mod_cast hk
    push_cast
    linarith
  have β : ∀ᶠ i in (R.U : Filter ℕ), w367527 S.d S.c₀ (y · i) (k * R.w687699 i) ≤ R.v594492 i ^ 60 := by
    filter_upwards [eventually_all.2 h, range, R.w661113 13, R.w661113 (5 * S.c₀)] with i h r t₁ t₂
    exact w245866 S.hA.nonneg t₁ t₂ r fun v => (h v).2.2.trans (pow_le_pow_right₀ (by linarith) (by omega))
  have node := (eventually_all.2 h).mono fun i h => w871479 S.hA (fun v => (h v).1) fun v => (h v).2.1
  refine ⟨?_, ?_⟩
  · filter_upwards [node, β] with i h β using ⟨h.1, h.2.1, h.2.2.1.trans β⟩
  obtain ⟨err, w032394⟩ := (node.mono fun i h => h.2.2.2).choice
  have small := R.w077154 err (w032394.mono fun i h => h.1) (by
    filter_upwards [w032394, β, R.w661113 1, R.w938157] with i h β t1 ⟨e, _⟩ s
    rw [e, ← pow_mul]
    exact (h.2.1 s).trans (β.trans (pow_le_pow_right₀ t1 (by norm_num))))
  filter_upwards [small, R.w150986.eventually (w032394.and (range.and ((R.w661113 48).and R.w938157)))] with
    p hp ⟨h, r, t, e, _⟩
  have w504903 : 0 < R.v594492 p.1 := by linarith
  refine pow_le_one_iff_of_nonneg dist_nonneg two_ne_zero |>.1 ((h.2.2 p.2).trans ?_)
  calc 12 * ((k * R.w687699 p.1 : ℕ) : ℝ) * err p.1 p.2 ≤ 12 * (4 * R.v594492 p.1 ^ 3) * (1 / R.J p.1 ^ 2) := by
        gcongr; exact h.1 _
    _ = 48 * R.v594492 p.1 ^ 3 / R.v594492 p.1 ^ 40 := by rw [e]; ring
    _ ≤ 1 := (div_le_one (by positivity)).2 (w551011 t (by linarith) (by norm_num))

variable (S) in
theorem w096962 (c : ℝ) : (fun _ => c) =o[R.w113581] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp (S.w035727.comp R.w150986)))
theorem w790515 {w w' : S.v286093} (h : ∀ᶠ p in R.w113581, dist (w p) (w' p) ≤ 1) : S.w623087 w w' :=
  (IsBigO.of_bound 1 (h.mono fun p hp => by simpa using hp)).trans_isLittleO (S.w096962 1)

theorem w176003 (y : Fin 3 → S.A.M.F) : S.w881442 (y 0) (y 1) (y 2) = w634286 S.A y := by
  rw [w881442]
  congr
  funext v
  fin_cases v <;> rfl
end v232698

end w357961.w075803
