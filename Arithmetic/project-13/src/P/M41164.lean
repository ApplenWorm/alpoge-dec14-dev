import P.M89658
import P.M96186
import P.M11882
import P.M55885
import P.M40766

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 v767560
open w439130.w906888.w682013.w597945 NumberField v896959

namespace w638772
section Pair
variable {A : v166225} {P : A.w682678} {K : ℕ} {N : Fin (K + 2) → ℤ} {t : v608917 P.1}
  {u y z : Fin (K + 2) → (A.v163401 P).M.F}
  {x z' : (A.v163401 P).M.F} {e : ℝ} (hd : ∀ v, dist (y v) (z v) ≤ e)
  (hu : ∀ v, dist (u v) (v467792 v • y v) ≤ 2)
  (hx : dist x (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) u (w356867 t)) ≤ 1)
include hd hu hx

theorem w800610 {b : ℝ} (inj : Function.Injective fun v => (N v : ZMod P.1))
    (exact : dist (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) (fun v => v467792 v • z v) (w356867 t))
      ((∑ v : Fin (K + 2), v467792 v) • z') ≤ b) :
    dist x ((∑ v : Fin (K + 2), v467792 v) • z') ≤ (2 + K / 2) * e + (1 + 2 * (K + 2) + b) := by
  have w994276 := (w603710 (A.v163401 P).mass P.1 (N := fun v => w910115 (N v : ZMod P.1))
      (w353126.w001125.comp inj) u
    (fun v => v467792 v • z v) (w356867 t)).1
  have sum : ∑ v, dist (u v) (v467792 v • z v) ≤ (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (v467792 v : ℝ) * e + 2) fun v _ =>
        ?_).trans_eq ?_
    · have w881442 := dist_triangle (u v) (v467792 v • y v) (v467792 v • z v)
      rw [w903466.v039638] at w881442
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (v467792 v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, w887932]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (w994276.trans sum)) exact).trans_eq
      (by ring))

theorem w698669 (w755921 : w312431) {r ρ μ : ℝ} (w575353 : 0 < r) (he : 2 * e ≤ r)
    (hy : ∀ v, w225675 (y v) = ρ)
    (hz : ∀ v, w225675 (z v) = r) (hr : w225675 z' = r) (mean : z'.v463997 = 0)
    (w482450 : ∑ v, r * (r - dist (u v) (z v)) - μ ≤
        w530770 (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) u (w356867 t)) z') :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - μ ≤ w225675 x.w219048 * r := by
  have hm : w357961.v296260 ((A.v163401 P).M.Sub Unit) = 1 := (A.v163401 P).mass
  have w351979 := w274152 w755921 w575353 he hz hy hd hu
  have w305471 := w000746 z' (v568159 P.1 (fun v => w910115 (N v : ZMod P.1)) u (w356867 t)) x
  have cs := (abs_le.1 (w248048 x.w219048 z'.w219048)).2
  have c₂ := mul_le_mul_of_nonneg_left ((w560912.w257955 hm _).trans_eq hr) (w603083 x.w219048)
  rw [w560912.w401340 hm, mean, mul_zero, sub_zero, w044525] at cs
  rw [hr, dist_comm, w044525] at w305471
  linarith [mul_le_mul_of_nonneg_left hx w575353.le]
end Pair

variable {A : v166225}
theorem w767305 (P : A.w682678) (y : A.M.F) : A.w420401 P y.w219048 = (A.w420401 P y).w219048 := by
  rw [w560912.w219048, w560912.w219048, v166225.w194888, v166225.w997375]

theorem w182498 (P : A.w682678) {y y' : A.M.F} {z z' : (A.v163401 P).M.F} {e : ℝ}
    (h : dist (A.w420401 P y) z ≤ e)
    (h' : dist (A.w420401 P y') z' ≤ e) (mean : z.v463997 = 0) : w530770 y.w219048 y'.w219048 ≤
        w530770 z' z + (w225675 y.w219048 + w225675 z') * e := by
  have hm : w357961.v296260 ((A.v163401 P).M.Sub Unit) = 1 := (A.v163401 P).mass
  have red := v166225.w191662 P y.w219048 y'.w219048
  have a := w000746 (A.w420401 P y.w219048) (A.w420401 P y'.w219048) z'.w219048
  have b := w000746 z'.w219048 (A.w420401 P y.w219048) z.w219048
  rw [v166225.w466093, w044525 _ z'.w219048] at a
  rw [w560912.w401340 hm z' z, mean, mul_zero, sub_zero] at b
  have a' := mul_le_mul_of_nonneg_left ((w560912.w473092 hm _ _).trans h') (w603083 y.w219048)
  have b' := mul_le_mul (w560912.w257955 hm z') ((w560912.w473092 hm _ _).trans h) dist_nonneg
      (w603083 z')
  rw [← w767305] at a' b'
  linarith

theorem w302418 {y : A.M.F} {ρ : ℕ} (fin : A.w152852 y) (w501155 : w904492.w327685 y ρ) (hρ : 4 ≤ ρ)
    {K : ℕ} (v : Fin (K + 2)) :
    ∃ y', A.v011500 ρ (v467792 v * A.D y) y' ∧ dist y' (v467792 v • y) ≤ 2 := by
  unfold v467792
  split_ifs
  · exact ⟨y, ⟨fin, w501155, by simp⟩, by simp⟩
  · obtain ⟨y', f, l, d, w305471⟩ := A.w665973 fin w501155.w694196 2⁻¹
    refine ⟨y', ⟨f, l.mono (Nat.succ_le_of_lt
        (Nat.lt_of_le_of_lt (Nat.ceil_le.2 ?_) (Nat.sub_one_lt (n := ρ) (by omega)))),
      d⟩, w305471⟩
    have : (4 : ℝ) ≤ ρ := by exact_mod_cast hρ
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith

theorem w027893 {q a b : ℝ} (hq : 1 < q) (hab : a ≤ b) (hb : 1 ≤ b) :
    ∃ m : ℕ, 0 < m ∧ 2 * a ≤ q ^ m ∧ q ^ m ≤ 2 * (q * b) := by
  obtain ⟨m, lo, hi⟩ := exists_nat_pow_near (show 1 ≤ 2 * b by linarith) hq
  refine ⟨m + 1, m.succ_pos, by linarith, ?_⟩
  rw [pow_succ]
  linarith [mul_le_mul_of_nonneg_right lo (zero_le_one.trans hq.le)]

theorem w877747 {k p : ℕ} (h : k < p) : Function.Injective fun v : Fin k =>
    ((-(((v : ℕ) : ℤ) + 1) : ℤ) : ZMod p) :=
  fun v v' e => by
  have dvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have h₁ := v.2
  have h₂ := v'.2
  have := Int.eq_zero_of_abs_lt_dvd dvd (abs_lt.2 ⟨by omega, by omega⟩)
  exact Fin.ext (by omega)

theorem w403986 {s : A.v129527} {Q : ℕ} {N : ℤ} (hQ : 0 < Q) (hN : N ≠ 0) (h : 2 * house (s : A.F) ≤ Q) :
    s ≠ N * Q := by
  rintro rfl
  have e : (((N : A.v129527) * (Q : A.v129527) : A.v129527) : A.F) = ((N * Q : ℤ) : A.F) := by push_cast; rfl
  rw [e, house_intCast] at h
  have h' : 2 * |N * Q| ≤ Q := by exact_mod_cast h
  rw [abs_mul, Nat.abs_cast] at h'
  nlinarith [Int.one_le_abs hN]
end w638772

end w439130.w906888.w682013.v992012

end

end

namespace w439130.w906888.w682013.v992012

variable {A : v166225} {n : ℕ} (L : w140411 A n)

private theorem w578852 (hU : L.v502187) : 0 ≤ L.x :=
  le_trans (Nat.cast_nonneg _) hU.size.2.2.2

private theorem w010460 (hU : L.v502187) : 0 ≤ L.J := by
  have hx := w578852 L hU
  have hH := hU.size.2.2.1
  have hpos : (0 : ℝ) ≤ (L.U : ℝ) ^ 36 := by positivity
  have := mul_nonneg hpos (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem w051056 (hU : L.v502187) : 3 * L.x ≤ L.J := by
  have hx := w578852 L hU
  have hH := hU.size.2.2.1
  have w715732 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.w883062.1
  have h3 : (3 : ℝ) ≤ (L.U : ℝ) ^ 36 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have := mul_le_mul_of_nonneg_right h3 (by linarith : (0 : ℝ) ≤ L.H + L.x)
  linarith [hU.size.1]

private theorem w348533 (hU : L.v502187) : 0 ≤ L.κ₁ := by
  have h := hU.lam.2.1
  have h3 : 0 ≤ (L.S.lam : ℝ) ^ 2 / 3 := by positivity
  have : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
  unfold w140411.κ₁
  linarith

private theorem w942303 (hU : L.v502187) : 0 ≤ L.w630835 := by
  have := w010460 L hU
  unfold w140411.w630835
  positivity

private theorem v327209 (hB : w777329) (hU : L.v502187) {z : ℝ} {a : Unit × Fin n → NNReal}
    {D D' : ℝ} {c c' : ℕ} (hD : D ≤ D') (hc : c ≤ c')
    (h : L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.v129527)) a D c) :
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.v129527)) a D' c' := by
  have hh : 0 ≤ L.h := by
    have := w010460 L hU
    unfold w140411.h
    positivity
  have hcast : (c : ℝ) * L.h ≤ (c' : ℝ) * L.h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hh
  exact (((hB L hU).2 _ _).2 _ _ _ h).1 D' c' (by linarith) hc

private theorem w550964 (P : A.w682678) : w999350 P fun _ _ : Unit => (1 : A.v129527) := by
  unfold w999350 w012146
  rw [linearIndependent_unique_iff]
  intro h
  have := congrFun h ()
  simp at this

private theorem w099981 (K a b a' : ℕ) (hK : 5 ≤ K) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a + b ≤ a') :
    K * a - 5 + (K * b - 5) + 5 ≤ K * a' - 5 := by
  have h1 : K * a + K * b ≤ K * a' := by rw [← mul_add]; exact Nat.mul_le_mul_left _ h
  have h2 : 5 ≤ K * b := le_trans hK (Nat.le_mul_of_pos_right _ hb)
  have h3 : 5 ≤ K * a := le_trans hK (Nat.le_mul_of_pos_right _ ha)
  omega

private theorem v106699 (p j : ℕ) :
    (p + 1) ^ (j + 1) + (p + 1) ^ j ≤ (p + 1 + 1) ^ (j + 1) := by
  have : (p + 1) ^ j ≤ (p + 1 + 1) ^ j := Nat.pow_le_pow_left (by omega) _
  calc (p + 1) ^ (j + 1) + (p + 1) ^ j = (p + 1 + 1) * (p + 1) ^ j := by ring
    _ ≤ (p + 1 + 1) * (p + 1 + 1) ^ j := Nat.mul_le_mul_left _ this
    _ = (p + 1 + 1) ^ (j + 1) := by ring

private theorem v708517 (p : ℕ) (j : Fin n) :
    6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * n * (p + 1) ^ n := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hj : (p + 1) ^ ((j : ℕ) + 1) ≤ (p + 1) ^ n := Nat.pow_le_pow_right (by omega) j.isLt
  calc 6 * (p + 1) ^ ((j : ℕ) + 1) - 5 ≤ 6 * (p + 1) ^ ((j : ℕ) + 1) := Nat.sub_le _ _
    _ ≤ 6 * (p + 1) ^ n := Nat.mul_le_mul_left _ hj
    _ ≤ 6 * (n * (p + 1) ^ n) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hn)
    _ = 6 * n * (p + 1) ^ n := by ring

private theorem w217144 (hB : w777329) (hD : w783373) (hU : L.v502187) (hN : 2 ≤ L.N)
    (p : ℕ) : 6 * n * (p + 1) ^ n ≤ L.U → ∀ (z : ℝ) (j : Fin n), 2 ^ p * (10 * L.x) ≤ z →
    z ≤ 2 * L.J → (∀ z' ∈ w140411.w926195 L.x p z, L.Base z') →
    L.Lift (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.v129527)) (Pi.single ((), j) 1)
      (((j : ℕ) + 1) * L.κ₁ * z) (6 * (p + 1) ^ ((j : ℕ) + 1) - 5) := by
  have hx := w578852 L hU
  have hκ := w348533 L hU
  induction p with
  | zero =>
    intro _ z j hz _ w681908
    have hz' : 10 * L.x ≤ z := by simpa using hz
    have hmem : z ∈ w140411.w926195 L.x 0 z := by simp [w140411.w926195]
    have hb := (hB L hU).1 z (by linarith) (w681908 z hmem) j
    rw [show 6 * (0 + 1) ^ ((j : ℕ) + 1) - 5 = 1 by simp]
    exact v327209 L hB hU (mul_nonneg (mul_nonneg (by positivity) hκ) (by linarith)) le_rfl hb
  | succ p ih =>
    intro hp z j hz hzJ w681908
    have hp' : 6 * n * (p + 1) ^ n ≤ L.U :=
      le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hp
    have w480935 := w051056 L hU
    have w462571 : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
    have hq : 10 * L.x ≤ 2 ^ p * (10 * L.x) := le_mul_of_one_le_left (by linarith) w462571
    have hz2 : 2 ^ p * (10 * L.x) ≤ z / 2 := by rw [pow_succ] at hz; linarith
    have hm : ((w140411.v490912 z : ℕ) : ℝ) ≤ Real.exp (z / 2) :=
      Nat.floor_le (Real.exp_pos _).le
    have w463900 : Real.log (w140411.v490912 z) ≤ z / 2 := by
      rcases Nat.eq_zero_or_pos (w140411.v490912 z) with h | h
      · rw [h, Nat.cast_zero, Real.log_zero]; linarith
      · calc Real.log (w140411.v490912 z) ≤ Real.log (Real.exp (z / 2)) :=
            Real.log_le_log (by exact_mod_cast h) hm
          _ = z / 2 := Real.log_exp _
    have w823810 : 0 ≤ Real.log (w140411.v490912 z) := Real.log_natCast_nonneg _
    have ih₁ := ih hp' (z / 2 + 3 * L.x) j (by linarith) (by linarith) fun z' hz' =>
      w681908 z' (by simp only [w140411.w926195, Finset.mem_union]; exact Or.inl hz')
    have ih₂ : ∀ i : Fin n, (i : ℕ) + 1 = j →
        L.Lift (fun _ : Unit => z - Real.log (w140411.v490912 z)) (fun _ _ : Unit => (1 : A.v129527))
          (Pi.single ((), i) 1) (((i : ℕ) + 1) * L.κ₁ * (z - Real.log (w140411.v490912 z)))
          (6 * (p + 1) ^ (j : ℕ) - 5) := by
      intro i hi
      have := ih hp' (z - Real.log (w140411.v490912 z)) i (by linarith) (by linarith)
        fun z' hz' =>
          w681908 z' (by simp only [w140411.w926195, Finset.mem_union]; exact Or.inr hz')
      rwa [hi] at this
    have w424931 := w099981 6 _ _ _ (by omega)
      (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)) (v106699 p j)
    have hUc := le_trans (v708517 (p + 1) j) hp
    have hd := hD L hU z j _ _ hN (by linarith) hzJ (le_trans w424931 hUc) ih₁ ih₂
    exact v327209 L hB hU le_rfl w424931 hd

private theorem w983647 : w308158 (n := n) (fun _ : Unit => (0 : ℕ)) = 0 := by
  funext q
  simp [w308158]

private theorem w539259 (k : ℕ) (hk : k < n) :
    w308158 (n := n) (fun _ : Unit => k + 1) = Pi.single ((), (⟨k, hk⟩ : Fin n)) 1 := by
  funext q
  rcases q with ⟨u, i⟩
  simp [w308158, Pi.single_apply, Fin.ext_iff]

theorem w007232 : w925772 := by
  intro hB hD A n L hU p z hN hp hz hzJ w681908 j hj
  have hx := w578852 L hU
  have w513829 := w010460 L hU
  have w333658 : 0 ≤ z := le_trans (by positivity) hz
  have w351366 := w942303 L hU
  unfold w140411.w564828
  rcases Nat.eq_zero_or_pos j with rfl | w569242
  · rw [w983647]
    have h0 := ((hB L hU).2 (fun _ : Unit => z) (fun _ _ : Unit => (1 : A.v129527))).1
      fun P => w550964 P
    refine v327209 L hB hU ?_ (Nat.zero_le _) h0
    push_cast
    have : (0 : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.w630835 := by positivity
    push_cast at this
    linarith
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have hk : k < n := by omega
    rw [w539259 k hk]
    have h := w217144 L hB hD hU hN p hp z ⟨k, hk⟩ hz hzJ w681908
    refine v327209 L hB hU ?_ (v708517 p ⟨k, hk⟩) h
    have w999132 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
    have w177481 : 2 * n ≤ 6 * n * (p + 1) ^ n :=
      calc 2 * n ≤ 6 * n * 1 := by omega
        _ ≤ 6 * n * (p + 1) ^ n := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
    have hC : (2 * n : ℝ) ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) := by exact_mod_cast w177481
    have key : ((k : ℝ) + 1) * z ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J :=
      calc ((k : ℝ) + 1) * z ≤ n * (2 * L.J) := mul_le_mul w999132 hzJ w333658 (Nat.cast_nonneg _)
        _ = (2 * n) * L.J := by ring
        _ ≤ ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J := mul_le_mul_of_nonneg_right hC w513829
    have hl : 0 ≤ (L.S.lam : ℝ) ^ 2 / L.U := by positivity
    have w415429 := mul_le_mul_of_nonneg_right key hl
    have e1 : (((⟨k, hk⟩ : Fin n) : ℕ) + 1 : ℝ) * L.κ₁ * z =
        L.S.κ * (((k + 1 : ℕ) : ℝ) * z) + ((k : ℝ) + 1) * z * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold w140411.κ₁
      push_cast
      ring
    have e2 : ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.w630835 =
        ((6 * n * (p + 1) ^ n : ℕ) : ℝ) * L.J * ((L.S.lam : ℝ) ^ 2 / L.U) := by
      unfold w140411.w630835
      ring
    rw [e1, e2]
    linarith

end w439130.w906888.w682013.v992012

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466

namespace w357589

variable {A : v166225} {n : ℕ}

theorem w988138 (U : A.M.Sub Unit) : w904492.w327685 (w560912.v777704 U : A.M.F) 1 := by
  refine ⟨fun a => ?_, w560912.w810909 U (by norm_num),
    w560912.w768250 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [w560912.w340612, h₀, h₁]

theorem w437912 (N : ℕ) (y : A.M.F) : A.D ((N : ℝ≥0) • y) = N * A.D y := by
  have e := A.w179796 (N : ℝ≥0) 0 y
  rw [w560912.w352774] at e
  rw [e, NNReal.coe_natCast]

theorem w225110 (g : w354531) (y : A.M.F) : w225675 (A.tow058570.v481252 g y).w219048 = w225675 y.w219048 := by
  have e : (A.tow058570.v481252 g y).w219048 = A.tow058570.v481252 g y.w219048 := by
    rw [w560912.w219048, A.tow058570.w882102]; rfl
  rw [e, w903466.w225675, w903466.w225675, ← (A.tow058570.w342734 g).dist_eq y.w219048 0,
    A.tow058570.w396783]

end w357589

namespace v479324.w306008
variable {A : v166225} {n : ℕ} {K : v479324 A n} (h : K.w306008)
include h

private theorem w460367 : K.S.w894435 ≤ K.D₀ :=
  h.w894435.trans ((div_le_self h.w705503.le (h.v523752 60)).trans h.low.2.2.1)

private theorem w177340 {c : ℕ} {y : A.M.F} (hy : K.w143539 c y) (hc : c ≤ K.Q ^ 200) :
    K.S.w135607 y := by
  obtain ⟨w971534, hI, hD⟩ := hy
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 200 := by exact_mod_cast hc
  have w288486 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.w886673
  refine ⟨w971534, hI.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1), hD.trans ?_⟩
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.w578368.le
    _ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.w654653 200).le w288486) h.w578368.le
    _ ≤ K.S.w806956 := h.low.2.1

private theorem w089178 {y : A.M.F} (hy : K.w698470 y) : K.S.w135607 y := by
  obtain ⟨w971534, hI, hD⟩ := hy
  have w873201 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have q : K.Q ^ 10 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.w118401; omega) (by norm_num)
  refine ⟨w971534, hI.mono ((Nat.mul_le_mul_right _ q).trans h.low.1), hD.trans ?_⟩
  calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.v321964 (by norm_num)) w873201)
          h.w578368.le
    _ ≤ K.S.w806956 := h.low.2.1

private theorem w614136 (transfer : v518328) : w328699 K := by
  have w109557 := h.w578368
  have w873201 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have w288486 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.w886673
  have w894435 := h.w460367
  refine ⟨fun c y hy hc => h.w177340 hy hc, ?mid, fun y hy => h.w089178 hy, ?mono, ?mv, ?box,
    ?smul, ?w456294, ?step, ?ind, ?zero⟩
  case mid =>
    intro c y hy hc
    obtain ⟨w971534, hI, hD⟩ := hy
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 10 := by exact_mod_cast hc
    refine ⟨w971534, hI.mono (Nat.mul_le_mul_right _ hc), hD.trans ?_⟩
    calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.D₀ := mul_le_mul_of_nonneg_right hc' w109557.le
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.w654653 10).le w288486) w109557.le
  case mono =>
    intro c c' y hy hcc
    obtain ⟨w971534, hI, hD⟩ := hy
    exact ⟨w971534, hI.mono (Nat.mul_le_mul_right _ hcc),
      hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) w109557.le)⟩
  case mv =>
    intro g y w971534
    have hD : A.D (g • y) = A.D y := A.w316874 g w971534
    refine ⟨hD, w357589.w225110 g y, fun c hy => ?_, fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨-, hI, w215061⟩ := hy
      exact ⟨w971534.v481252 g, w352097.w028290 hI g, hD ▸ w215061⟩
    · obtain ⟨-, hI, w215061⟩ := hy
      exact ⟨w971534.v481252 g, w352097.w028290 hI g, hD ▸ w215061⟩
    · obtain ⟨-, hI, w215061⟩ := hy
      exact ⟨w971534.v481252 g, w352097.w028290 hI g, hD ▸ w215061⟩
  case box =>
    intro c c' y y' hy hy' hcc
    have q : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.w118401; omega) (by norm_num)
    have hc : c ≤ K.Q ^ 200 := by omega
    have hc' : c' ≤ K.Q ^ 200 := by omega
    have hB := (transfer K.S y y' (h.w177340 hy hc) (h.w177340 hy' hc')).1
    obtain ⟨w971534, hI, hD⟩ := hy
    obtain ⟨w197121, hI', hD'⟩ := hy'
    refine ⟨w971534.box w197121, (hI.box hI').mono ?_, ?_⟩
    · rw [← add_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    push_cast
    linarith
  case smul =>
    intro N c y hy
    obtain ⟨w971534, hI, hD⟩ := hy
    refine ⟨w971534.smul _, by rw [mul_assoc]; exact hI.smul N, ?_⟩
    rw [w357589.w437912, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)
  case w456294 =>
    intro y hy
    obtain ⟨w971534, hI, hD⟩ := hy
    refine ⟨w971534.smul _, (hI.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
    rw [Nat.cast_one, one_mul, w357589.w437912]
    exact (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans h.nodes.2.2.1
  case step =>
    intro c y l hy
    obtain ⟨w971534, hI, hD⟩ := hy
    exact ⟨w971534.2 l, (K.S.w727006.box.step y _ l w971534 hI).trans hD⟩
  case ind =>
    intro N T x hT w795580 hN hx
    have w328808 := h.w177340 hx (h.w078410 200)
    obtain ⟨fx, w930499, w252782⟩ := hx
    have w338389 : A.w152852 ((N : ℝ≥0) • w560912.v777704 T) := (v166225.w152852.v777704 hT).smul _
    have w593586 : w904492.w327685 ((N : ℝ≥0) • w560912.v777704 T : A.M.F) (N * 1) :=
      (w357589.w988138 T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have w098008 : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.w654653 9).le w109557.le
    have w575570 : A.D ((N : ℝ≥0) • w560912.v777704 T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [w357589.w437912, A.w086212]
      calc (N : ℝ) * -A.v957260 T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) :=
            mul_le_mul_of_nonneg_left w795580 (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' w098008
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have w776937 : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.v321964 (by norm_num)) w873201) w109557.le
    have w586426 : 2 ≤ K.Q ^ 10 :=
      le_trans (by norm_num) (h.w695891 (i := 0) (j := 10) (by norm_num))
    have w744544 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    have w344452 : K.w698470 ((N : ℝ≥0) • w560912.v777704 T) :=
      ⟨w338389, w593586.mono (by rw [mul_one]; exact hN.trans w744544), w575570.trans w776937⟩
    refine ⟨w344452, ?_⟩
    have hB := (transfer K.S x _ w328808 (h.w089178 w344452)).1
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ w586426
    refine ⟨fx.box w338389, (w930499.box w593586).mono (by omega), ?_⟩
    have w047994 : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
      le_mul_of_one_le_left w109557.le (one_le_mul_of_one_le_of_one_le (h.v523752 9) w288486)
    have w822706 : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
      have e := h.w189020 (i := 9) (j := 10) (by norm_num)
      calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
        _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e w873201) w109557.le
    rw [Nat.cast_one, one_mul] at w252782
    linarith
  case zero =>
    refine ⟨v166225.w152852.v665726, by rw [zero_mul]; exact w904492.w327685.v665726, ?_⟩
    rw [A.w379477, Nat.cast_zero, zero_mul]

end v479324.w306008

theorem w665506 : w931036 := fun transfer _ _ _ h => h.w614136 transfer

end w439130.w906888.w682013.v992012

end

end
