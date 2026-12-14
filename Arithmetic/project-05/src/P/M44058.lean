module
public import P.M30832

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w265864
open w903466 w080701 w904492

section Cone
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X]

omit [v767560 X] in
theorem w636099 {u w : X} (h : w225675 u ^ 2 ≤ w225675 w ^ 2) (h' : w225675 w ^ 2 ≤ w530770 u w) : u = w :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [v758105 u w]) (sq_nonneg _)))

theorem w557439 {x y : X} {r : ℝ} (hx : w225675 x ^ 2 ≤ r) (hy : w225675 y ^ 2 ≤ r) (h : r ≤ w225675 (v767560.mid x y) ^ 2) :
    x = y := by
  have cn := v767560.w283495 x y 0
  simp only [dist_comm (0 : X)] at cn
  change w225675 _ ^ 2 ≤ (w225675 x ^ 2 + w225675 y ^ 2) / 2 - _ at cn
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

theorem w433465 {x y : X} {r : ℝ} (hx : w225675 x ^ 2 ≤ r) (hy : w225675 y ^ 2 ≤ r) :
    w225675 (v767560.mid x y) ^ 2 ≤ r := by
  have cn := v767560.w283495 x y 0
  simp only [dist_comm (0 : X)] at cn
  change w225675 _ ^ 2 ≤ (w225675 x ^ 2 + w225675 y ^ 2) / 2 - _ at cn
  linarith [sq_nonneg (dist x y)]

theorem w839061 {z x y : X} {r : ℝ} (hx : r ≤ w530770 z x) (hy : r ≤ w530770 z y) : r ≤ w530770 z (v767560.mid x y) := by
  rw [w275544, w659468]
  push_cast
  linarith [w828581 z x y]

theorem w031620 {t u y : X} {δ : ℝ} (h : w225675 t ^ 2 ≤ w530770 t u) (w305471 : dist t y ≤ δ) :
    w225675 y ^ 2 - 3 * w225675 u * δ - δ ^ 2 ≤ w530770 u y := by
  have t0 := w603083 t
  have u0 := w603083 u
  have δ0 : 0 ≤ δ := dist_nonneg.trans w305471
  have short : w225675 t ≤ w225675 u := by
    have := h.trans ((le_abs_self _).trans (w248048 t u))
    rcases t0.eq_or_lt with e | pos
    · exact e ▸ u0
    · exact le_of_mul_le_mul_left (by rwa [← pow_two]) pos
  have w881442 : w225675 y ≤ w225675 t + δ := (dist_triangle_left y 0 t).trans (by rw [add_comm]; exact add_le_add le_rfl w305471)
  have sq := pow_le_pow_left₀ (w603083 y) w881442 2
  have w994276 := (w000746 u t y).trans (mul_le_mul_of_nonneg_left w305471 u0)
  rw [w044525 u t] at w994276
  nlinarith [mul_le_mul_of_nonneg_right short δ0]

omit [v767560 X] in
theorem w618728 {u w : X} (C : ℝ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ w', dist w' w ≤ C * t ∧ (1 - C * t) * w225675 w' ^ 2 ≤ w530770 u w') :
    w225675 w ^ 2 ≤ w530770 u w := by
  have small : ∀ n : ℕ, (1 : ℝ) / (n + 1) ≤ 1 := fun n => (div_le_one (by positivity)).2 (by simp)
  choose w' w305471 le using fun n : ℕ => h (1 / (n + 1)) (by positivity) (small n)
  have zero : Tendsto (fun n : ℕ => C * (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  have lim : Tendsto w' atTop (𝓝 w) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) w305471 zero)
  have left := (zero.const_sub 1).mul ((lim.dist (tendsto_const_nhds (x := (0 : X)))).pow 2)
  rw [sub_zero, one_mul] at left
  exact le_of_tendsto_of_tendsto' left
    ((w491093.tendsto (u, w)).comp (tendsto_const_nhds.prodMk_nhds lim)) le
end Cone

section w569116
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
  [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
include hab hac hbc

theorem w193189 {z : OnePoint K → M.F} (w224517 : w560912.w880964 (z a) (z c)) (s : OnePoint K) :
    w225675 (w926984 p {a, b, c} z s) ≤ w225675 (z b) := by
  have zero : w926984 p {a, b, c} (Function.update z b 0) s = 0 := by
    rw [w144377 p _ _ (N := {a, c}) (by simp [Finset.insert_subset_iff]), w357515 p _ _ hac,
      Function.update_of_ne hab, Function.update_of_ne hbc.symm, w224517]
    intro v w573381 hv'
    obtain rfl : v = b := by simpa [not_or.1 (show ¬(v = a ∨ v = c) by simpa using hv')] using w573381
    exact Function.update_self ..
  have w994276 := w228926 p {a, b, c} z (Function.update z b 0) s
  rw [zero, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, Function.update_of_ne hab,
    Function.update_of_ne hbc.symm, Function.update_self, dist_self, dist_self, zero_add, add_zero] at w994276
  exact w994276

theorem w791524 {z z' : OnePoint K → M.F} {V V' : M.F} (hV : w560912.w880964 V V') (w224517 : w560912.w880964 (z a) (z c))
    (hk : ∀ v ∈ ({a, b, c} : Finset (OnePoint K)), w560912.w746031 V V' (z v)) (ha : z' a = z a) (hb : z' b = z b)
    (hc : z' c = z c ⊞₂ V) : w225675 (v090231 p {a, b, c} z') ≤ w225675 (V ⊞₂ z b) := by
  have sum : ∀ f : OnePoint K → ℝ, ∑ v ∈ {a, b, c}, f v = f a + (f b + f c) := fun f => by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
  have keep : w926984 p {a, b, c} z' a = w926984 p {a, b, c} z a ⊞₂ V := by
    have := w406516 p {a, b, c} z a hV hk fun v => if v = c then 1 else 0
    rw [Finset.sum_ite_eq', ite_eq_left (by simp), one_smul] at this
    rw [← this]
    refine w771558 p _ _ _ _ fun v w573381 => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at w573381
    rcases w573381 with rfl | rfl | rfl <;> simp [*]
  have up := hV.w572674 (w926984 p {a, b, c} z a)
  have pos := w269580 p {a, b, c} z a V'
  have w488808 := (hV.w584887 _).1 (hk a (by simp))
  have w091031 := (hV.w584887 _).1 (hk b (by simp))
  have w484959 := (hV.w584887 _).1 (hk c (by simp))
  have w076362 := w224517.w572674 V
  have short := pow_le_pow_left₀ (w603083 _) (w193189 p hab hac hbc w224517 a) 2
  rw [sum] at pos
  rw [w044525 V, w044525 V] at w076362
  refine (sq_le_sq₀ (w603083 _) (w603083 _)).1 ?_
  rw [w722065 p _ _ a, keep, w909958, w909958, w044525 V]
  linarith

omit hab hac hbc [DecidableEq (OnePoint K)] in
theorem w418864 {N : Finset (OnePoint K)} {z r z' : OnePoint K → M.F} (e : ∀ v ∈ N, z' v = z v ⊞₂ r v)
    (pos : ∀ v ∈ N, ∀ s, 0 ≤ w530770 (r v) (w926984 p N z s)) : w225675 (v090231 p N z) ^ 2 ≤ w530770 (v090231 p N z) (v090231 p N z') := by
  have H := w518792 p N z
  refine H.eq.ge.trans (le_trans ?_ ((w518792 p N z').le _ H.fin))
  refine sub_le_sub_right (Finset.sum_le_sum fun v w573381 => ?_) _
  have w433116 : 0 ≤ w530770 (w628217.w220534 _ (r v)) (v090231 p N z) :=
    ge_of_tendsto' (w628217.w784594 _ _) fun s => by rw [w628217.w714518, w865830]; exact pos v w573381 s
  rw [e v w573381]
  linarith [w628217.w935685 (v090231 p N z) v (z v) (r v)]
end w569116

section w739280
variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} (a b c : M.F)

theorem v612273 : ((0 : w702044 p) : OnePoint (w702044 p)) ≠ ((1 : w702044 p) : OnePoint (w702044 p)) :=
  fun e => _root_.zero_ne_one (OnePoint.coe_injective e)
theorem w307307 : w741632 a b c ((0 : w702044 p) : OnePoint (w702044 p)) = a := ite_eq_left rfl
theorem w436195 : w741632 a b c ((1 : w702044 p) : OnePoint (w702044 p)) = b := by
  rw [w741632, ite_eq_right v612273.symm, ite_eq_left rfl]
theorem w044821 : w741632 a b c OnePoint.infty = c := by
  rw [w741632, ite_eq_right (OnePoint.infty_ne_coe _), ite_eq_right (OnePoint.infty_ne_coe _)]
variable {a b c}
theorem w419159 {P : M.F → Prop} (ha : P a) (hb : P b) (hc : P c) (v : OnePoint (w702044 p)) : P (w741632 a b c v) := by
  unfold w741632
  split_ifs <;> assumption
theorem w941009 (a' b' c' : M.F) (v : OnePoint (w702044 p)) :
    w741632 (a ⊞₂ a') (b ⊞₂ b') (c ⊞₂ c') v = w741632 a b c v ⊞₂ w741632 a' b' c' v := by
  unfold w741632
  split_ifs <;> rfl

variable {V V' : M.F} (hV : w560912.w880964 V V') (w488808 : w560912.w746031 V V' a) (w091031 : w560912.w746031 V V' b) (w484959 : w560912.w746031 V V' c)
include hV w488808 w091031 w484959
theorem w431690 (w224517 : w560912.w880964 a c) : w225675 (v090231 p (w592841 p) (w741632 a b (c ⊞₂ V))) ≤ w225675 (V ⊞₂ b) := by
  classical
  have := w791524 p v612273 (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _) (z := w741632 a b c)
    (z' := w741632 a b (c ⊞₂ V)) hV (by rwa [w307307, w044821]) (fun v _ => w419159 w488808 w091031 w484959 v)
    (by rw [w307307, w307307]) (by rw [w436195, w436195]) (by rw [w044821, w044821])
  rw [w436195] at this
  convert this
  ext v
  simp [w592841]
theorem w617113 (w224517 : w560912.w880964 b c) : w225675 (v090231 p (w592841 p) (w741632 a b (c ⊞₂ V))) ≤ w225675 (V ⊞₂ a) := by
  classical
  have := w791524 p v612273.symm (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _) (z := w741632 a b c)
    (z' := w741632 a b (c ⊞₂ V)) hV (by rwa [w436195, w044821]) (fun v _ => w419159 w488808 w091031 w484959 v)
    (by rw [w436195, w436195]) (by rw [w307307, w307307]) (by rw [w044821, w044821])
  rw [w307307] at this
  convert this
  ext v
  simp [w592841, or_left_comm]
end w739280

theorem w448632 {p : ℕ} [Fact p.Prime] {W : w630197 p} {Γ : Type} {Z : w131897 → Γ} {N : Finset (OnePoint (w702044 p))}
    {z : OnePoint (w702044 p) → W.M.F} (hz : ∀ v ∈ N, v050344 Z (z v)) (s) : v050344 Z (w926984 p N z s) := fun g hg =>
  (w761758 p _ _ _ (W.act.hom g) (W.w610832 g Unit)).symm.trans (w771558 p _ _ _ _ fun v w573381 => hz v w573381 g hg)

end w357961.w560388.w265864
