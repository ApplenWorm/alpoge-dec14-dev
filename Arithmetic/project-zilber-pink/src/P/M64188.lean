module

public import P.M68977
import P.M60024
import P.M69968

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803

namespace w678855
variable {R : w913560} (W : w678855 R)
private theorem w163749 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) : 0 ≤ 𝔭.depth R := w233979.2.1.w457222.2
theorem w522736 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (z x : W.X) : 0 ≤ W.v811181 𝔭 z x := by
  unfold v811181
  linarith [W.w908617 𝔭 z x w233979, w593988.w044525 z x]
theorem w254240 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (g : w675311) (z x : W.X) :
    W.v811181 𝔭 (g • z) (g • x) = W.v811181 𝔭 z x := by
  simp only [v811181, W.w628312 𝔭 g x w233979, W.w588041 𝔭 g z _ w233979, W.w446982]
private theorem w196622 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (p) : W.w427330 𝔭 0 p = 0 := by
  simpa [w593988.zero_smul'] using W.w110835 𝔭 0 0 p w233979
theorem w091637 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (x : W.X) (p q) :
    W.w427330 𝔭 x p - W.w427330 𝔭 x q ≤ w225675 x * dist p q := by
  have h := W.w200129 𝔭 x 0 p q w233979
  rw [w196622 W w233979, w196622 W w233979] at h
  simpa using h
theorem w581154 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (x y : W.X) (p) :
    W.w427330 𝔭 x p - W.w427330 𝔭 y p ≤ dist x y * dist p (W.ν 𝔭 0) := by
  have h := W.w200129 𝔭 x y p (W.ν 𝔭 0) w233979
  rw [W.w462505 𝔭 x w233979, W.w462505 𝔭 y w233979] at h
  linarith
theorem w139259 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) :
    Continuous fun q : W.X × W.B 𝔭 => W.w427330 𝔭 q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun q₀ => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (g := fun q : W.X × W.B 𝔭 =>
    dist q.1 q₀.1 * dist q.2 (W.ν 𝔭 0) + w225675 q₀.1 * dist q.2 q₀.2) (fun q => ?_) ?_
  · have a := w581154 W w233979 q₀.1 q.1 q.2
    have b := w091637 W w233979 q₀.1 q₀.2 q.2
    rw [dist_comm q₀.1] at a
    rw [dist_comm q₀.2] at b
    rw [Real.dist_eq, abs_sub_le_iff]
    constructor <;> linarith [w581154 W w233979 q.1 q₀.1 q.2, w091637 W w233979 q₀.1 q.2 q₀.2]
  · exact (by fun_prop : Continuous fun q : W.X × W.B 𝔭 =>
      dist q.1 q₀.1 * dist q.2 (W.ν 𝔭 0) + w225675 q₀.1 * dist q.2 q₀.2).tendsto' q₀ 0 (by simp)
private theorem w933305 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (x z : W.X) :
    W.w427330 𝔭 x (W.ν 𝔭 z) ≤ w225675 x * w225675 z := by
  have h := w091637 W w233979 x (W.ν 𝔭 z) (W.ν 𝔭 0)
  rwa [W.w462505 𝔭 x w233979, sub_zero, W.w791263 𝔭 z w233979] at h
theorem w352727 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (t : ℝ≥0) (x : W.X) :
    W.w427330 𝔭 x (W.ν 𝔭 (t • x)) = t * w225675 x ^ 2 := by
  have up := w933305 W w233979 x (t • x)
  have lo := W.w908617 𝔭 x (t • x) w233979
  rw [w593988.w889675] at up
  rw [w593988.w760490, ← w593988.w803044] at lo
  exact le_antisymm (up.trans_eq (by ring)) lo
theorem w221981 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) {x z : W.X} (hn : w225675 x = w225675 z)
    (h : w225675 z ^ 2 ≤ W.w427330 𝔭 x (W.ν 𝔭 z)) : W.ν 𝔭 x = W.ν 𝔭 z := by
  have key := W.w534185 𝔭 x (W.ν 𝔭 z) w233979
  rw [W.w791263 𝔭 z w233979, hn] at key
  have d0 : dist (W.ν 𝔭 z) (W.ν 𝔭 x) ≤ 0 := by
    nlinarith [dist_nonneg (x := W.ν 𝔭 z) (y := W.ν 𝔭 x)]
  exact (dist_le_zero.1 d0).symm
private theorem w191559 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (x z : W.X) (t ς : ℝ≥0) :
    ς * W.v811181 𝔭 z (t • x) - ς ^ 2 * (t * w225675 z ^ 2 / 2) ≤ W.w427330 𝔭 x (W.ν 𝔭 (t • x)) +
      W.w427330 𝔭 (ς • z) (W.ν 𝔭 (t • x)) - W.w427330 𝔭 (x ⊞ ς • z) (W.ν 𝔭 (t • x)) := by
  have hu : w225675 (x ⊞ ς • z) ^ 2 = w225675 x ^ 2 + (ς : ℝ) ^ 2 * w225675 z ^ 2 + 2 * ς * w530770 x z := by
    simp only [w593988.w803044, w593988.w666272, w593988.w335579, w593988.w760490]
    ring
  have hb := w933305 W w233979 (x ⊞ ς • z) (t • x)
  rw [w593988.w889675] at hb
  rw [v811181, w593988.w335579, w352727 W w233979, W.w110835 𝔭 ς z _ w233979]
  nlinarith [mul_nonneg (NNReal.coe_nonneg t) (sq_nonneg (w225675 (x ⊞ ς • z) - w225675 x))]
theorem w299766 {ι : Type} [Fintype ι] (𝔭 : ι → v921748) (w233979 : ∀ a, (𝔭 a).v364617 R)
    (hd : Pairwise fun a a' => (𝔭 a).w712102 R (𝔭 a')) (x z : W.X) (d : ℝ)
    (h : ∀ᶠ ς : ℝ≥0 in 𝓝[>] 0, W.D x + W.D (ς • z) - W.D (x ⊞ ς • z) ≤ ς * d)
    (t : ι → ℝ≥0) :
    ∑ a, (𝔭 a).depth R * W.v811181 (𝔭 a) z (t a • x) ≤ d := by
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ a, (𝔭 a).depth R * ((t a : ℝ) * w225675 z ^ 2 / 2) := ⟨_, rfl⟩
  have lim : Tendsto (fun ς : ℝ≥0 => d + (ς : ℝ) * C) (𝓝[>] 0) (𝓝 d) := by
    have hc := (by fun_prop : Continuous fun ς : ℝ≥0 => d + (ς : ℝ) * C).tendsto 0
    simpa using hc.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [h, self_mem_nhdsWithin] with ς w772462 hpos
  have w842435 : (0 : ℝ) < ς := NNReal.coe_pos.2 hpos
  have hcol := W.col 𝔭 (fun a => W.ν (𝔭 a) (t a • x)) x (ς • z) w233979 hd
  beta_reduce at hcol
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (w191559 W (w233979 a) x z (t a) ς) (w163749 (w233979 a))
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← hC,
    mul_left_comm _ (ς : ℝ), mul_left_comm _ ((ς : ℝ) ^ 2), ← Finset.mul_sum] at hsum
  refine le_of_mul_le_mul_left ?_ w842435
  nlinarith
theorem w662604 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) {S : Set W.X} (h : W.v599355 𝔭 S) {x y : W.X}
    (hx : x ∈ S) (hy : y ∈ S) : dist (W.ν 𝔭 x) (W.ν 𝔭 y) = dist x y := by
  simp only [v599355, v811181, sub_eq_zero] at h
  have sq : dist x y ^ 2 ≤ dist x y * dist (W.ν 𝔭 x) (W.ν 𝔭 y) := by
    linarith [W.w200129 𝔭 x y (W.ν 𝔭 x) (W.ν 𝔭 y) w233979, w593988.w375710 x y, w593988.w044525 x y,
      h x hx x hx, h x hx y hy, h y hy x hx, h y hy y hy]
  refine le_antisymm (W.w623901 𝔭 x y w233979) ?_
  nlinarith [dist_nonneg (x := x) (y := y), dist_nonneg (x := W.ν 𝔭 x) (y := W.ν 𝔭 y),
    W.w623901 𝔭 x y w233979]
theorem w856413 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) {S : Set W.X} (h : W.v599355 𝔭 S) {x y : W.X}
    (hx : x ∈ S) (hy : y ∈ S) (hm : (1 / 2 : ℝ≥0) • (x ⊞ y) ∈ S) :
    W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)) = v767560.mid (W.ν 𝔭 x) (W.ν 𝔭 y) := by
  have g := v767560.w773463 (W.ν 𝔭 x) (W.ν 𝔭 y) (W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)))
    (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [w662604 W w233979 h hm hx, w662604 W w233979 h hm hy,
    w662604 W w233979 h hx hy] at g
  have c1 := w593988.v990159 x x y
  have c2 := w593988.v990159 y x y
  rw [dist_self, dist_comm x ((1 / 2 : ℝ≥0) • (x ⊞ y))] at c1
  rw [dist_self, dist_comm y x, dist_comm y ((1 / 2 : ℝ≥0) • (x ⊞ y))] at c2
  apply dist_le_zero.1
  show dist _ (v767560.w281695 (W.ν 𝔭 x) (W.ν 𝔭 y) (1 / 2)) ≤ 0
  nlinarith [dist_nonneg (x := W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)))
    (y := v767560.w281695 (W.ν 𝔭 x) (W.ν 𝔭 y) (1 / 2))]
theorem w649063 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (hd : 0 < 𝔭.depth R) {S : Set W.X}
    (h : ∀ x ∈ S, ∀ z ∈ S, ∀ t : ℝ≥0, W.D (x ⊞ t • z) = W.D x + W.D (t • z)) :
    W.v599355 𝔭 S := by
  intro x hx z hz
  have hs := w299766 W (fun _ : Unit => 𝔭) (fun _ => w233979)
    (fun a b hab => (hab (Subsingleton.elim a b)).elim) x z 0
    (Eventually.of_forall fun ς => by rw [h x hx z hz ς]; simp) (fun _ => 1)
  simp only [Finset.univ_unique, Finset.sum_singleton, one_smul] at hs
  refine le_antisymm ?_ (w522736 W w233979 z x)
  nlinarith
private theorem w765212 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) {S : Set W.X} (h : W.v599355 𝔭 S) {ι : Type}
    [Fintype ι] {Γ : ι → ι → ℝ} (c : w420173 W.X ι Γ) (hc : Set.range c.comb ⊆ S)
    (a b : ι → ℝ≥0) :
    W.ν 𝔭 (c.comb ((1 / 2 : ℝ≥0) • (a + b))) =
      v767560.mid (W.ν 𝔭 (c.comb a)) (W.ν 𝔭 (c.comb b)) := by
  have hm : c.comb ((1 / 2 : ℝ≥0) • (a + b)) = (1 / 2 : ℝ≥0) • (c.comb a ⊞ c.comb b) := by
    rw [c.w872667, c.w952185]
  rw [hm]
  exact w856413 W w233979 h (hc ⟨a, rfl⟩) (hc ⟨b, rfl⟩) (hm ▸ hc ⟨_, rfl⟩)
theorem w350596 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (y : Fin m → W.X) (S S' : Set W.X), W.v599355 𝔭 S ∧ W.v599355 𝔭 S' ∧
      (∀ l, w225675 (y l) ≤ N) ∧ Pairwise (fun l l' => w530770 (y l) (y l') = 0) ∧
      (∃ (Γ Γ' : Option (Fin m) → Option (Fin m) → ℝ) (c : w420173 W.X _ Γ)
        (c' : w420173 W.X _ Γ'),
        Set.range c.comb ⊆ S ∧ Set.range c'.comb ⊆ S' ∧ c.comb (Pi.single none 1) = x ∧
        c'.comb (Pi.single none 1) = x' ∧
        ∀ l, c.comb (Pi.single (some l) 1) = y l ∧ c'.comb (Pi.single (some l) 1) = y l) ∧
      ∀ l, dist (W.ν 𝔭 (x ⊞ y l)) (W.ν 𝔭 (x' ⊞ y l)) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  have key : ∀ j : ℕ, dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e + 2 * √((1 / 2) ^ j * N ^ 2) := by
    intro j
    obtain ⟨y, S, S', hS, hS', hN, w118788, ⟨Γ, Γ', c, c', hc, hc', hx, hx', hy⟩, w337904⟩ :=
      h (2 ^ j)
    have w850081 := w376541.w402552 (f := fun a => W.ν 𝔭 (c.comb a))
      (f' := fun a => W.ν 𝔭 (c'.comb a)) (w765212 W w233979 hS c hc) (w765212 W w233979 hS' c' hc')
      j (fun l => Pi.single none 1 + Pi.single (some l) 1)
      (fun l => Pi.single none 1 + Pi.single (some l) 1) fun l => by
        rw [c.w952185, c'.w952185, hx, hx', (hy l).1, (hy l).2]
        exact w337904 l
    have box {Γ₀} (c₀ : w420173 W.X _ Γ₀)
        (e₀ : ∀ l, c₀.comb (Pi.single (some l) 1) = y l) :=
      w376541.w880192 c₀ j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
        (fun l => by rw [e₀ l]; exact hN l)
        fun k l w794563 => by beta_reduce; rw [e₀, e₀]; exact w118788 w794563
    have d1 := box c fun l => (hy l).1
    have d2 := box c' fun l => (hy l).2
    beta_reduce at w850081 d1 d2
    rw [hx] at d1
    rw [hx'] at d2
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add ((W.w623901 𝔭 _ _ w233979).trans d1)
      w850081) ((dist_comm _ _).trans_le ((W.w623901 𝔭 _ _ w233979).trans d2))).trans_eq (by ring))
  have lim : Tendsto (fun j : ℕ => e + 2 * √((1 / 2 : ℝ) ^ j * N ^ 2)) atTop
      (𝓝 (e + 2 * √(0 * N ^ 2))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _).sqrt))
  simp only [zero_mul, Real.sqrt_zero, mul_zero, add_zero] at lim
  exact ge_of_tendsto' lim key
theorem w171854 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (x' x'' ω : W.X) (h : w530770 x' ω ≤ w530770 x'' ω) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') * w225675 ω +
      4 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ^ 2 + 8 * W.v811181 𝔭 ω x' := by
  have hb (y : W.X) : w530770 y ω + w225675 ω ^ 2 ≤ W.w427330 𝔭 ω (W.ν 𝔭 (y ⊞ ω)) := by
    have := w593988.w445646 ω y ω
    rw [w593988.w044525 ω y, ← w593988.w803044] at this
    exact this.trans (W.w908617 𝔭 ω _ w233979)
  have cc := W.w144505 𝔭 ω w233979 (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (1 / 2)
    ⟨by norm_num, by norm_num⟩
  have lp := w091637 W w233979 ω (v767560.w281695 (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (1 / 2)) (W.ν 𝔭 x')
  have cn := v767560.w773463 (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (W.ν 𝔭 x') (t := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  have e1 : dist (W.ν 𝔭 x') (W.ν 𝔭 (x' ⊞ ω)) ≤ w225675 ω :=
    (W.w623901 𝔭 _ _ w233979).trans (w593988.w919409 x' ω)
  have e2 : dist (W.ν 𝔭 x') (W.ν 𝔭 (x'' ⊞ ω)) ≤ dist (W.ν 𝔭 x') (W.ν 𝔭 x'') + w225675 ω := by
    linarith [dist_triangle (W.ν 𝔭 x') (W.ν 𝔭 x'') (W.ν 𝔭 (x'' ⊞ ω)),
      (W.w623901 𝔭 _ _ w233979).trans (w593988.w919409 x'' ω)]
  set m := v767560.w281695 (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) (1 / 2)
  rw [dist_comm m] at lp
  unfold v811181
  linarith [hb x', hb x'', sq_nonneg (w225675 ω - dist (W.ν 𝔭 x') m),
    pow_le_pow_left₀ dist_nonneg e1 2, pow_le_pow_left₀ dist_nonneg e2 2,
    mul_nonneg (dist_nonneg (x := W.ν 𝔭 x') (y := W.ν 𝔭 x'')) (dist_nonneg (x := ω) (y := 0)),
    sq_nonneg (dist (W.ν 𝔭 x') (W.ν 𝔭 x''))]
end w678855

end w357961.w075803
