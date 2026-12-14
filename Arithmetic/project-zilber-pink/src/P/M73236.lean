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
  ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
    (R.w513829.mono_left R.hU)).eventually_ge_atTop c
theorem w938157 : ∀ᶠ i in (R.U : Filter ℕ), R.J i = R.v594492 i ^ 20 ∧ R.J i ^ (1 / 10 : ℝ) = R.v594492 i ^ 2 := by
  filter_upwards [(R.w513829.mono_left R.hU).eventually_ge_atTop 1] with i h
  have h0 : 0 ≤ R.J i := by linarith
  constructor <;> rw [v594492, ← Real.rpow_natCast, ← Real.rpow_mul h0] <;> norm_num
theorem w793483 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.w687699 i ∧ R.v594492 i ^ 3 ≤ R.w687699 i ∧ (R.w687699 i : ℝ) ≤ 2 * R.v594492 i ^ 3 := by
  filter_upwards [R.w661113 1] with i h
  have h3 : 1 ≤ R.v594492 i ^ 3 := one_le_pow₀ h
  simp only [w687699]
  refine ⟨Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by linarith)).ne', Nat.le_ceil _, ?_⟩
  linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ R.v594492 i ^ 3)]
end w913560

theorem w551011 {c t : ℝ} {a b : ℕ} (hc : c ≤ t) (ht : 1 ≤ t) (hab : a < b) : c * t ^ a ≤ t ^ b :=
  calc c * t ^ a ≤ t * t ^ a := mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith) a)
    _ = t ^ (a + 1) := by ring
    _ ≤ t ^ b := pow_le_pow_right₀ ht hab

theorem w245866 {A : v746865} {d : v622112 A} {C t : ℝ} (hC : 0 ≤ C) {y : Fin 3 → A.M.F} {ρ : ℕ} (ht : 13 ≤ t)
    (w039145 : 5 * C ≤ t) (hρ : (ρ : ℝ) ≤ 4 * t ^ 3) (hD : ∀ v, d.D (y v) ≤ t ^ 24) : w367527 d C y ρ ≤ t ^ 60 := by
  have t1 : (1 : ℝ) ≤ t := by linarith
  have w553964 : Real.log (2 * (3 * ρ + 1)) ≤ 2 * (3 * ρ + 1) :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have w563522 : ∑ v, d.D (y v) ≤ 3 * t ^ 24 := by
    simpa using Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hD v
  have w748634 : (13 : ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) ht 4
  have e : (3 * (ρ : ℝ) + 1) ^ 2 * Real.log (2 * (3 * ρ + 1)) ≤ t ^ 24 :=
    calc _ ≤ 2 * (3 * (ρ : ℝ) + 1) ^ 3 := by
          nlinarith [mul_le_mul_of_nonneg_left w553964 (sq_nonneg (3 * (ρ : ℝ) + 1))]
      _ ≤ 2 * (13 * t ^ 3) ^ 3 := by gcongr; linarith [one_le_pow₀ (n := 3) t1]
      _ ≤ t ^ 4 * t ^ 9 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 9]
      _ ≤ t ^ 24 := by rw [← pow_add]; exact pow_le_pow_right₀ t1 (by norm_num)
  have t2 : (169 : ℝ) ≤ t ^ 2 := by nlinarith
  unfold w367527
  calc _ ≤ C * (3 * (ρ : ℝ) + 1) ^ 2 * (4 * t ^ 24) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ (t / 5) * (13 * t ^ 3) ^ 2 * (4 * t ^ 24) := by
      gcongr <;> linarith [one_le_pow₀ (n := 3) t1]
    _ = 676 / 5 * t ^ 31 := by ring
    _ ≤ t ^ 2 * t ^ 31 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 31]
    _ ≤ t ^ 60 := by rw [← pow_add]; exact pow_le_pow_right₀ t1 (by norm_num)

namespace v232698
variable {R : w913560} (S : v232698 R)
theorem w790758 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (R.J i) ≤ S.lam i ∧ (S.lam i : ℝ) ≤ R.v594492 i := by
  filter_upwards [R.hU S.w571296, R.hU S.w084376] with i h h'
  exact ⟨h, h'⟩
theorem w035727 : Tendsto (fun i => (S.lam i : ℝ)) (R.U : Filter ℕ) atTop :=
  tendsto_natCast_atTop_atTop.comp (S.w838450.mono_left R.hU)

def w143539 (k : ℕ) (y : ℕ → S.A.M.F) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), S.A.w152852 (y i) ∧ w904492.w327685 (y i) (k * R.w687699 i) ∧ S.d.D (y i) ≤ R.v594492 i ^ (22 + k)
variable {S} {y z : ℕ → S.A.M.F}

theorem w566324 (h : S.w668408 y) : S.w143539 1 y := by
  obtain ⟨ρ, w501155, hρ⟩ := h.range
  obtain ⟨c, -, hc⟩ := hρ.exists_pos
  obtain ⟨c', c0, hc'⟩ := h.height.exists_pos
  filter_upwards [hc.bound, hc'.bound, R.w938157, R.w793483, S.w790758, R.w661113 1, R.w661113 c,
    R.w661113 c'] with i hi hi' ⟨w513829, hJ'⟩ ⟨_, w080042, _⟩ ⟨_, hl⟩ t1 w525304 w956788
  refine ⟨h.fin i, (w501155 i).mono ?_, ?_⟩
  · rw [Real.norm_natCast, hJ', Real.norm_of_nonneg (by positivity)] at hi
    have : (ρ i : ℝ) ≤ R.w687699 i := hi.trans ((w551011 w525304 t1 (by norm_num : 2 < 3)).trans w080042)
    have : ρ i ≤ R.w687699 i := by exact_mod_cast this
    omega
  · rw [w513829, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (S.lam i : ℝ) ^ 2 * R.v594492 i ^ 20)] at hi'
    calc S.d.D (y i) ≤ c' * ((S.lam i : ℝ) ^ 2 * R.v594492 i ^ 20) := (le_abs_self _).trans hi'
      _ ≤ c' * (R.v594492 i ^ 2 * R.v594492 i ^ 20) := mul_le_mul_of_nonneg_left (by gcongr) c0.le
      _ = c' * R.v594492 i ^ 22 := by ring
      _ ≤ R.v594492 i ^ (22 + 1) := w551011 w956788 t1 (by norm_num)

theorem w143539.box (h : S.w143539 1 y) (h' : S.w143539 1 z) : S.w143539 2 fun i => y i ⊞₂ z i := by
  filter_upwards [h, h', R.w793483, R.w661113 3, R.w661113 (8 * S.c₀)]
    with i ⟨w971534, ly, w738747⟩ ⟨w001209, w652651, w833574⟩ ⟨r1, _, r2⟩ w823203 w525304
  rw [one_mul] at ly w652651
  have t1 : (1 : ℝ) ≤ R.v594492 i := by linarith
  have w047157 : (1 : ℝ) ≤ R.w687699 i := by exact_mod_cast r1
  have c0 := S.hA.nonneg
  refine ⟨w971534.box w001209, by rw [two_mul]; exact ly.box w652651, ?_⟩
  have main := S.d.w659418 (v746865.v001272.triv _) S.hA.box one_pos w047157 w971534 w001209 (w438137.2 ly)
    (w438137.2 w652651)
  simp only [v622112.w115126, div_one] at main
  have w553964 := mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 * R.w687699 i)).trans
      (sub_le_self _ one_pos.le))
    (mul_nonneg c0 (by linarith : (0 : ℝ) ≤ R.w687699 i))
  have sq : (R.w687699 i : ℝ) ^ 2 ≤ 4 * R.v594492 i ^ 6 := by nlinarith
  calc _ ≤ R.v594492 i ^ (22 + 1) + R.v594492 i ^ (22 + 1) + S.c₀ * R.w687699 i * (2 * R.w687699 i) := by linarith
    _ = 2 * R.v594492 i ^ 23 + 2 * S.c₀ * (R.w687699 i : ℝ) ^ 2 := by ring
    _ ≤ 2 * R.v594492 i ^ 23 + 8 * S.c₀ * R.v594492 i ^ 6 := by nlinarith
    _ ≤ 2 * R.v594492 i ^ 23 + R.v594492 i ^ 23 := by gcongr; exact w551011 w525304 t1 (by norm_num)
    _ ≤ R.v594492 i * R.v594492 i ^ 23 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ R.v594492 i)   23]
    _ = R.v594492 i ^ (22 + 2) := by ring

theorem w876949 (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.w152852 (y i) ∧ w904492.w327685 (y i) (3 * R.w687699 i) ∧
      S.d.D (y i) ≤ R.v594492 i ^ 60)
    (h' : ∀ᶠ i in (R.U : Filter ℕ), S.A.w152852 (z i) ∧ w904492.w327685 (z i) (3 * R.w687699 i) ∧ S.d.D (z i) ≤ R.v594492 i ^ 60) :
    ∀ᶠ p in R.w113581, dist (S.A.w420401 p.2 (y p.1 ⊞₂ z p.1)) (S.A.w420401 p.2 (y p.1) ⊞₂ S.A.w420401 p.2 (z p.1)) ≤ 1 := by
  refine (w068444 (ρ := fun i => 3 * R.w687699 i) ?_).mono fun _ hp => hp.2
  filter_upwards [h, h', R.w938157, R.w793483, R.w661113 6]
    with i ⟨w971534, ly, w738747⟩ ⟨w001209, w652651, w833574⟩ ⟨w513829, _⟩ ⟨r1, _, r2⟩ w673434
  have t1 : (1 : ℝ) ≤ R.v594492 i := by linarith
  have w710860 : R.J i ^ 3 = R.v594492 i ^ 60 := by rw [w513829, ← pow_mul]
  refine ⟨w971534, w001209, ly, w652651, by omega, ?_, w710860 ▸ w738747, w710860 ▸ w833574⟩
  push_cast
  calc 3 * (R.w687699 i : ℝ) ≤ 6 * R.v594492 i ^ 3 := by linarith
    _ ≤ R.v594492 i ^ 4 := w551011 w673434 t1 (by norm_num)
    _ ≤ R.v594492 i ^ 20 := pow_le_pow_right₀ t1 (by norm_num)
    _ = R.J i := w513829.symm

theorem w143539.v925712 (h : S.w143539 1 y) : ∀ᶠ i in (R.U : Filter ℕ), S.A.w152852 (y i) ∧ w904492.w327685 (y i) (3 * R.w687699 i) ∧
    S.d.D (y i) ≤ R.v594492 i ^ 60 := by
  filter_upwards [h, R.w661113 1] with i ⟨f, l, hD⟩ t1
  exact ⟨f, l.mono (by omega), hD.trans (pow_le_pow_right₀ t1 (by norm_num))⟩

theorem w142713 {k : ℕ} (hk : k ≤ 2) {y : Fin 3 → ℕ → S.A.M.F} (h : ∀ v, S.w143539 k (y v)) :
    (∀ᶠ i in (R.U : Filter ℕ), S.A.w152852 (w634286 S.A (y · i)) ∧ w904492.w327685 (w634286 S.A (y · i)) (3 * (k * R.w687699 i)) ∧
      S.d.D (w634286 S.A (y · i)) ≤ R.v594492 i ^ 60) ∧
    ∀ᶠ p in R.w113581, dist (S.A.w420401 p.2 (w634286 S.A (y · p.1))) (w958327 S.A p.2 fun v => S.A.w420401 p.2 (y v p.1)) ≤ 1 := by
  have key : ∀ i, ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      ((∀ v, S.A.w152852 (y v i) ∧ w904492.w327685 (y v i) (k * R.w687699 i)) →
      (∀ s : Finset Nat.Primes,
        ∑ P ∈ s, err P * Real.log P ≤ w367527 S.d S.c₀ (y · i) (k * R.w687699 i)) ∧
      ∀ P, dist (S.A.w420401 P (w634286 S.A (y · i))) (w958327 S.A P fun v => S.A.w420401 P (y v i)) ^ 2 ≤
        12 * ((k * R.w687699 i : ℕ) : ℝ) * err P) := fun i => by
    by_cases hg : ∀ v, S.A.w152852 (y v i) ∧ w904492.w327685 (y v i) (k * R.w687699 i)
    · obtain ⟨-, -, -, err, e0, w410163, w644468⟩ := w871479 S.hA (fun v => (hg v).1) fun v => (hg v).2
      exact ⟨err, e0, fun _ => ⟨w410163, w644468⟩⟩
    · exact ⟨0, fun _ => le_rfl, fun h => absurd h hg⟩
  choose err e0 he using key
  have good : ∀ᶠ i in (R.U : Filter ℕ), (∀ v, S.A.w152852 (y v i) ∧ w904492.w327685 (y v i) (k * R.w687699 i)) ∧
      w367527 S.d S.c₀ (y · i) (k * R.w687699 i) ≤ R.v594492 i ^ 60 ∧
      12 * ((k * R.w687699 i : ℕ) : ℝ) ≤ R.v594492 i ^ 40 ∧
      R.J i = R.v594492 i ^ 20 ∧ 1 ≤ R.v594492 i := by
    filter_upwards [Filter.eventually_all.2 h, R.w793483, R.w938157, R.w661113 13,
      R.w661113 (5 * S.c₀), R.w661113 48] with i w573381 ⟨_, _, r2⟩ ⟨w513829, _⟩ w117642 w525304 w260655
    have t1 : (1 : ℝ) ≤ R.v594492 i := by linarith
    have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    have w353073 : ((k * R.w687699 i : ℕ) : ℝ) ≤ 4 * R.v594492 i ^ 3 := by
      push_cast
      nlinarith [(Nat.cast_nonneg (R.w687699 i) : (0 : ℝ) ≤ _), (Nat.cast_nonneg k : (0 : ℝ) ≤ _)]
    refine ⟨fun v => ⟨(w573381 v).1, (w573381 v).2.1⟩, w245866 S.hA.nonneg w117642 w525304 w353073 fun v =>
      (w573381 v).2.2.trans (pow_le_pow_right₀ t1 (by omega)), ?_, w513829, t1⟩
    calc 12 * ((k * R.w687699 i : ℕ) : ℝ) ≤ 48 * R.v594492 i ^ 3 := by linarith
      _ ≤ R.v594492 i ^ 4 := w551011 w260655 t1 (by norm_num)
      _ ≤ R.v594492 i ^ 40 := pow_le_pow_right₀ t1 (by norm_num)
  refine ⟨good.mono fun i ⟨hg, hb, _⟩ => ?_, ?_⟩
  · obtain ⟨f, l, hD, -⟩ := w871479 S.hA (fun v => (hg v).1) fun v => (hg v).2
    exact ⟨f, l, hD.trans hb⟩
  have small := R.w077154 err (.of_forall fun i P => e0 i P) (by
    filter_upwards [good] with i ⟨hg, hb, _, w513829, t1⟩ s
    calc _ ≤ _ := (he i hg).1 s
      _ ≤ R.v594492 i ^ 60 := hb
      _ ≤ R.v594492 i ^ 80 := pow_le_pow_right₀ t1 (by norm_num)
      _ = R.J i ^ 4 := by rw [w513829, ← pow_mul])
  filter_upwards [small, R.w150986.eventually good] with p hp ⟨hg, _, h12, w513829, t1⟩
  have w185802 : R.v594492 p.1 ≠ 0 := by positivity
  refine (sq_le_one_iff₀ dist_nonneg).1 (((he p.1 hg).2 p.2).trans ?_)
  calc 12 * ((k * R.w687699 p.1 : ℕ) : ℝ) * err p.1 p.2 ≤ R.v594492 p.1 ^ 40 * (1 / R.J p.1 ^ 2) :=
        mul_le_mul h12 hp (e0 _ _) (by positivity)
    _ = 1 := by rw [w513829, ← pow_mul]; field_simp

variable (S) in
theorem w096962 (c : ℝ) : (fun _ => c) =o[R.w113581] fun p => (S.lam p.1 : ℝ) :=
  isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp (S.w035727.comp R.w150986)))
theorem w790515 {w w' : S.v286093} (h : ∀ᶠ p in R.w113581, dist (w p) (w' p) ≤ 1) : S.w623087 w w' :=
  (IsBigO.of_bound 1 (h.mono fun p hp => by
    rw [one_mul, norm_one, Real.norm_of_nonneg dist_nonneg]
    exact hp)).trans_isLittleO (w096962 S 1)

theorem w176003 (y : Fin 3 → S.A.M.F) : S.w881442 (y 0) (y 1) (y 2) = w634286 S.A y := by
  have e : ![y 0, y 1, y 2] = y := by ext v; fin_cases v <;> rfl
  unfold v232698.w881442
  rw [e]
end v232698

end w357961.w075803
