module
public import P.M47776

namespace w357961.w534253
end w357961.w534253
open w357961.w534253
@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w560388.w265864
open _root_.w357961
open w903466 w080701 w904492

section Cone
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X]

omit [v767560 X] in
theorem w636099 {u w : X} (h : w225675 u ^ 2 ≤ w225675 w ^ 2) (h' : w225675 w ^ 2 ≤ w530770 u w) :
    u = w := by
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := u) (y := w), v758105 u w])

theorem w557439 {x y : X} {r : ℝ} (hx : w225675 x ^ 2 ≤ r) (hy : w225675 y ^ 2 ≤ r)
    (h : r ≤ w225675 (v767560.mid x y) ^ 2) : x = y := by
  have cn := v767560.w283495 x y 0
  simp only [dist_comm (0 : X), w225675] at *
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := x) (y := y)])

theorem w433465 {x y : X} {r : ℝ} (hx : w225675 x ^ 2 ≤ r) (hy : w225675 y ^ 2 ≤ r) :
    w225675 (v767560.mid x y) ^ 2 ≤ r := by
  have cn := v767560.w283495 x y 0
  simp only [dist_comm (0 : X)] at cn
  simp only [w225675] at hx hy ⊢
  nlinarith [sq_nonneg (dist x y)]

theorem w839061 {z x y : X} {r : ℝ} (hx : r ≤ w530770 z x) (hy : r ≤ w530770 z y) :
    r ≤ w530770 z (v767560.mid x y) := by
  have := w135531 z x y (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [v767560.mid]
  linarith

theorem w031620 {t u y : X} {δ : ℝ} (h : w225675 t ^ 2 ≤ w530770 t u) (w305471 : dist t y ≤ δ) :
    w225675 y ^ 2 - 3 * w225675 u * δ - δ ^ 2 ≤ w530770 u y := by
  have hδ : 0 ≤ δ := dist_nonneg.trans w305471
  have w753228 : w225675 t ≤ w225675 u := by
    nlinarith [abs_le.1 (w248048 t u), w603083 t, w603083 u]
  have hy : w225675 y ≤ w225675 t + δ := by unfold w225675; linarith [dist_triangle y t 0, dist_comm y t]
  rw [w044525] at h
  nlinarith [w000746 u t y, mul_le_mul_of_nonneg_left w305471 (w603083 u), w603083 y]

omit [v767560 X] in
theorem w618728 {u w : X} (C : ℝ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ w', dist w' w ≤ C * t ∧ (1 - C * t) * w225675 w' ^ 2 ≤ w530770 u w') :
    w225675 w ^ 2 ≤ w530770 u w := by
  choose! w' w305471 bound using h
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ 1 := eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds one_pos))
  have lin : Tendsto (fun t : ℝ => C * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).const_mul C
  have conv : Tendsto w' (𝓝[>] 0) (𝓝 w) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero' (.of_forall fun _ => dist_nonneg) (small.mono fun t ht => w305471 t ht.1 ht.2) lin
  have ci : Continuous fun x : X => w530770 u x :=
    w491093.comp (continuous_const.prodMk continuous_id)
  have cn : Continuous fun x : X => w225675 x := continuous_id.dist continuous_const
  refine le_of_tendsto_of_tendsto ?_ ((ci.tendsto w).comp conv)
    (small.mono fun t ht => bound t ht.1 ht.2)
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub lin).mul
    ((cn.tendsto w).comp conv |>.pow 2)

end Cone

section w569116
variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p] [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
  (hbc : b ≠ c)
include hab hac hbc

theorem w193189 {z : OnePoint K → M.F} (w224517 : w560912.w880964 (z a) (z c)) (s : OnePoint K) :
    w225675 (w926984 p {a, b, c} z s) ≤ w225675 (z b) := by
  set z₀ := Function.update z b 0
  have zero : w926984 p {a, b, c} z₀ s = 0 := by
    rw [w144377 p z₀ s (N := {a, c}) (by intro v; simp; tauto) fun v w573381 hn => by
      obtain rfl : v = b := by simp at w573381 hn; tauto
      simp [z₀], w357515 p z₀ s hac, show z₀ a = z a from Function.update_of_ne hab _ _,
      show z₀ c = z c from Function.update_of_ne hbc.symm _ _]
    exact w224517
  simpa [hab, hac, hbc, z₀, w225675, hbc.symm, zero] using w228926 p {a, b, c} z z₀ s

theorem w791524 {z z' : OnePoint K → M.F} {V V' : M.F} (hV : w560912.w880964 V V')
    (w224517 : w560912.w880964 (z a) (z c))
    (hk : ∀ v ∈ ({a, b, c} : Finset (OnePoint K)), w560912.w746031 V V' (z v)) (ha : z' a = z a)
    (hb : z' b = z b) (hc : z' c = z c ⊞₂ V) : w225675 (v090231 p {a, b, c} z') ≤ w225675 (V ⊞₂ z b) := by
  set N : Finset (OnePoint K) := {a, b, c}
  set h := w926984 p N z a
  have shift : w926984 p N z' a = h ⊞₂ V := by
    have e := w406516 p N z a hV hk (Pi.single c 1)
    simp [N] at e
    rw [← e]
    refine w771558 p N z' _ a fun v w573381 => ?_
    simp only [N, Finset.mem_insert, Finset.mem_singleton] at w573381
    rcases w573381 with rfl | rfl | rfl <;> simp [*]
  have sum := w269580 p N z a V'
  have w076362 := w828581 V (z a) (z c)
  rw [show z a ⊞₂ z c = 0 from w224517, show w530770 V (0 : M.F) = 0 by simp [w530770, w225675]] at w076362
  simp [N, hab, hac, hbc] at sum
  have prod : w530770 h V ≤ w530770 (z b) V := by
    linarith [(hV.w584887 _).1 (hk a (by simp [N])), (hV.w584887 _).1 (hk b (by simp [N])),
      (hV.w584887 _).1 (hk c (by simp [N])), w044525 V (z a),
      w044525 V (z c), w677269 hV h]
  rw [w722065 p N z' a, shift]
  refine (pow_le_pow_iff_left₀ (w603083 _) (w603083 _) two_ne_zero).1 ?_
  rw [w909958, w909958, w044525 V (z b)]
  nlinarith [w603083 h, w193189 p hab hac hbc w224517 a]

omit hab hac hbc [DecidableEq (OnePoint K)] in
theorem w418864 {N : Finset (OnePoint K)} {z r z' : OnePoint K → M.F}
    (e : ∀ v ∈ N, z' v = z v ⊞₂ r v) (pos : ∀ v ∈ N, ∀ s, 0 ≤ w530770 (r v) (w926984 p N z s)) :
    w225675 (v090231 p N z) ^ 2 ≤ w530770 (v090231 p N z) (v090231 p N z') := by
  have H := w518792 p N z
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  have w317256 : ∀ v ∈ N, 0 ≤ w530770 (w628217.w220534 _ (r v)) (v090231 p N z) := fun v w573381 =>
    ge_of_tendsto' (w628217.w784594 _ _) fun s => by
      rw [w628217.w714518, w865830]; exact pos v w573381 s
  have step : ∀ v ∈ N, w628217.v748064 v (z v) (v090231 p N z) ≤ w628217.v748064 v (z' v) (v090231 p N z) := fun v w573381 => by
    rw [e v w573381]; linarith [w628217.w935685 (v090231 p N z) v (z v) (r v), w317256 v w573381]
  have deg : w628217.w943908 N z (v090231 p N z) ≤ w628217.w943908 N z' (v090231 p N z) := by
    unfold w628217.w943908; linarith [Finset.sum_le_sum step]
  linarith [H.eq, (w518792 p N z').le _ H.fin]

end w569116

section w739280
variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)} (a b c : M.F)

theorem v612273 : ((0 : w702044 p) : OnePoint (w702044 p)) ≠ ((1 : w702044 p) : OnePoint (w702044 p)) :=
  fun h => _root_.zero_ne_one (OnePoint.coe_injective h)

theorem w307307 : w741632 a b c ((0 : w702044 p) : OnePoint (w702044 p)) = a := by
  simp [w741632]

theorem w436195 : w741632 a b c ((1 : w702044 p) : OnePoint (w702044 p)) = b := by
  simp [w741632]

theorem w044821 : w741632 a b c OnePoint.infty = c := by
  simp [w741632]

variable {a b c}
theorem w419159 {P : M.F → Prop} (ha : P a) (hb : P b) (hc : P c) (v : OnePoint (w702044 p)) :
    P (w741632 a b c v) := by
  unfold w741632; split_ifs <;> assumption

theorem w941009 (a' b' c' : M.F) (v : OnePoint (w702044 p)) :
    w741632 (a ⊞₂ a') (b ⊞₂ b') (c ⊞₂ c') v = w741632 a b c v ⊞₂ w741632 a' b' c' v := by
  unfold w741632; split_ifs <;> rfl

variable {V V' : M.F} (hV : w560912.w880964 V V') (w488808 : w560912.w746031 V V' a) (w091031 : w560912.w746031 V V' b)
  (w484959 : w560912.w746031 V V' c)
include hV w488808 w091031 w484959

theorem w431690 (w224517 : w560912.w880964 a c) :
    w225675 (v090231 p (w592841 p) (w741632 a b (c ⊞₂ V))) ≤ w225675 (V ⊞₂ b) := by
  classical
  have := w791524 p v612273 (OnePoint.infty_ne_coe _).symm (OnePoint.infty_ne_coe _).symm
    (z := w741632 a b c) (z' := w741632 a b (c ⊞₂ V)) hV (by rwa [w307307, w044821])
    (fun v _ => w419159 w488808 w091031 w484959 v) (by simp [w741632]) (by simp [w741632]) (by simp [w741632])
  rw [w436195] at this
  convert this using 4
  unfold w592841; rfl

theorem w617113 (w224517 : w560912.w880964 b c) :
    w225675 (v090231 p (w592841 p) (w741632 a b (c ⊞₂ V))) ≤ w225675 (V ⊞₂ a) := by
  classical
  have := w791524 p v612273.symm (OnePoint.infty_ne_coe _).symm (OnePoint.infty_ne_coe _).symm
    (z := w741632 a b c) (z' := w741632 a b (c ⊞₂ V)) hV (by rwa [w436195, w044821])
    (fun v _ => w419159 w488808 w091031 w484959 v) (by simp [w741632]) (by simp [w741632]) (by simp [w741632])
  rw [w307307, Finset.insert_comm] at this
  convert this using 4
  unfold w592841; rfl

end w739280

theorem w448632 {p : ℕ} [Fact p.Prime] {W : w630197 p} {Γ : Type} {Z : w131897 → Γ}
    {N : Finset (OnePoint (w702044 p))} {z : OnePoint (w702044 p) → W.M.F} (hz : ∀ v ∈ N, v050344 Z (z v))
    (s) : v050344 Z (w926984 p N z s) := fun g hg =>
  (w761758 p N z s (W.act.hom g) (W.w610832 g Unit)).symm.trans
    (w771558 p N _ _ s fun v w573381 => hz v w573381 g hg)

end w357961.w534253.w357961.w560388.w265864
