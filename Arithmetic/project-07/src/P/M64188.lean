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
  rw [v811181, w593988.w044525]
  exact sub_nonneg.2 (W.w908617 𝔭 z x w233979)
theorem w254240 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (g : w675311) (z x : W.X) : W.v811181 𝔭 (g • z) (g • x) = W.v811181 𝔭 z x := by
  rw [v811181, v811181, W.w628312 𝔭 g x w233979, W.w588041 𝔭 g z _ w233979, W.w446982]
private theorem w196622 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (p) : W.w427330 𝔭 0 p = 0 := by
  rw [← w593988.zero_smul' (0 : W.X), W.w110835 𝔭 0 0 p w233979, NNReal.coe_zero, zero_mul]
theorem w091637 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (x : W.X) (p q) : W.w427330 𝔭 x p - W.w427330 𝔭 x q ≤ w225675 x * dist p q := by
  simpa only [W.w196622 w233979, sub_zero] using W.w200129 𝔭 x 0 p q w233979
theorem w581154 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (x y : W.X) (p) :
    W.w427330 𝔭 x p - W.w427330 𝔭 y p ≤ dist x y * dist p (W.ν 𝔭 0) := by
  simpa only [W.w462505 𝔭 _ w233979, sub_zero] using W.w200129 𝔭 x y p (W.ν 𝔭 0) w233979
theorem w139259 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) : Continuous fun q : W.X × W.B 𝔭 => W.w427330 𝔭 q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (g := fun q => dist q.1 p.1 * dist q.2 (W.ν 𝔭 0) + w225675 p.1 * dist q.2 p.2)
    (fun _ => dist_nonneg) (fun q => ?_) ?_
  · have h₁ := W.w581154 w233979 q.1 p.1 q.2
    have h₂ := W.w581154 w233979 p.1 q.1 q.2
    have h₃ := W.w091637 w233979 p.1 q.2 p.2
    have h₄ := W.w091637 w233979 p.1 p.2 q.2
    rw [dist_comm p.1 q.1] at h₂
    rw [dist_comm p.2 q.2] at h₄
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  · exact (by fun_prop : Continuous fun q : W.X × W.B 𝔭 =>
      dist q.1 p.1 * dist q.2 (W.ν 𝔭 0) + w225675 p.1 * dist q.2 p.2).tendsto' p 0 (by simp)
private theorem w933305 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (x z : W.X) : W.w427330 𝔭 x (W.ν 𝔭 z) ≤ w225675 x * w225675 z := by
  simpa only [W.w462505 𝔭 x w233979, sub_zero, W.w791263 𝔭 z w233979] using W.w091637 w233979 x (W.ν 𝔭 z) (W.ν 𝔭 0)
theorem w352727 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (t : ℝ≥0) (x : W.X) : W.w427330 𝔭 x (W.ν 𝔭 (t • x)) = t * w225675 x ^ 2 := by
  refine le_antisymm ((W.w933305 w233979 x _).trans_eq ?_) (le_of_eq_of_le ?_ (W.w908617 𝔭 x _ w233979))
  · rw [w593988.w889675]
    ring
  · rw [w593988.w760490, w593988.w803044]
theorem w221981 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) {x z : W.X} (hn : w225675 x = w225675 z)
    (h : w225675 z ^ 2 ≤ W.w427330 𝔭 x (W.ν 𝔭 z)) : W.ν 𝔭 x = W.ν 𝔭 z := by
  have hd := W.w534185 𝔭 x (W.ν 𝔭 z) w233979
  rw [W.w791263 𝔭 z w233979, hn] at hd
  have zero : dist (W.ν 𝔭 z) (W.ν 𝔭 x) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 zero)).symm
private theorem w191559 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (x z : W.X) (t ς : ℝ≥0) :
    ς * W.v811181 𝔭 z (t • x) - ς ^ 2 * (t * w225675 z ^ 2 / 2) ≤ W.w427330 𝔭 x (W.ν 𝔭 (t • x)) +
      W.w427330 𝔭 (ς • z) (W.ν 𝔭 (t • x)) - W.w427330 𝔭 (x ⊞ ς • z) (W.ν 𝔭 (t • x)) := by
  have upper := W.w933305 w233979 (x ⊞ ς • z) (t • x)
  have box : w225675 (x ⊞ ς • z) ^ 2 = w225675 x ^ 2 + ς ^ 2 * w225675 z ^ 2 + 2 * (ς * w530770 x z) := by
    rw [w593988.w803044, w593988.w666272, ← w593988.w803044, ← w593988.w803044, w593988.w889675, w593988.w760490,
      mul_pow]
  have mean : w225675 (x ⊞ ς • z) * w225675 x ≤ w225675 x ^ 2 + ς * w530770 x z + ς ^ 2 * w225675 z ^ 2 / 2 := by
    nlinarith [sq_nonneg (w225675 (x ⊞ ς • z) - w225675 x)]
  have mean' := mul_le_mul_of_nonneg_left mean t.coe_nonneg
  rw [w593988.w889675] at upper
  rw [W.w352727 w233979, W.w110835 𝔭 ς z _ w233979, v811181, w593988.w335579]
  linarith
theorem w299766 {ι : Type} [Fintype ι] (𝔭 : ι → v921748) (w233979 : ∀ a, (𝔭 a).v364617 R)
    (hd : Pairwise fun a a' => (𝔭 a).w712102 R (𝔭 a')) (x z : W.X) (d : ℝ)
    (h : ∀ᶠ ς : ℝ≥0 in 𝓝[>] 0, W.D x + W.D (ς • z) - W.D (x ⊞ ς • z) ≤ ς * d) (t : ι → ℝ≥0) :
    ∑ a, (𝔭 a).depth R * W.v811181 (𝔭 a) z (t a • x) ≤ d := by
  set C : ℝ := ∑ a, (𝔭 a).depth R * (t a * w225675 z ^ 2 / 2) with hC
  have lim : Tendsto (fun ς : ℝ≥0 => d + ς * C) (𝓝[>] 0) (𝓝 d) :=
    ((by fun_prop : Continuous fun ς : ℝ≥0 => d + ς * C).tendsto' 0 d (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [h, self_mem_nhdsWithin] with ς w772462 pos
  have col := W.col 𝔭 (fun a => W.ν (𝔭 a) (t a • x)) x (ς • z) w233979 hd
  have w038678 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (W.w191559 (w233979 a) x z (t a) ς) (w163749 (w233979 a))
  have left : ∑ a, (𝔭 a).depth R * (ς * W.v811181 (𝔭 a) z (t a • x) - ς ^ 2 * (t a * w225675 z ^ 2 / 2)) =
      ς * ∑ a, (𝔭 a).depth R * W.v811181 (𝔭 a) z (t a • x) - ς ^ 2 * C := by
    rw [hC, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [left] at w038678
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at w038678
  exact le_of_mul_le_mul_left (by linarith) (NNReal.coe_pos.2 pos)
theorem w662604 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) {S : Set W.X} (h : W.v599355 𝔭 S) {x y : W.X} (hx : x ∈ S) (hy : y ∈ S) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 y) = dist x y := by
  have h1 := W.w200129 𝔭 x y (W.ν 𝔭 x) (W.ν 𝔭 y) w233979
  have hxx := h x hx x hx
  have hxy := h x hx y hy
  have hyx := h y hy x hx
  have w315725 := h y hy y hy
  unfold v811181 at hxx hxy hyx w315725
  have hd := w593988.w375710 x y
  have hc := w593988.w044525 x y
  refine le_antisymm (W.w623901 𝔭 x y w233979) ?_
  rcases (dist_nonneg : 0 ≤ dist x y).eq_or_lt with h0 | h0
  · rw [← h0]; exact dist_nonneg
  · exact le_of_mul_le_mul_left (by nlinarith) h0
theorem w856413 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) {S : Set W.X} (h : W.v599355 𝔭 S) {x y : W.X} (hx : x ∈ S) (hy : y ∈ S)
    (hm : (1 / 2 : ℝ≥0) • (x ⊞ y) ∈ S) :
    W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)) = v767560.mid (W.ν 𝔭 x) (W.ν 𝔭 y) := by
  have left := w593988.v990159 x x y
  have right := w593988.v990159 y x y
  rw [dist_self] at left
  rw [dist_self, dist_comm y x, dist_comm y] at right
  refine v767560.w626702 (by norm_num) ?_ ?_
  · rw [W.w662604 w233979 h hx hm, W.w662604 w233979 h hx hy]
    exact le_of_sq_le_sq (by linarith) (by positivity)
  · rw [W.w662604 w233979 h hm hy, W.w662604 w233979 h hx hy]
    exact le_of_sq_le_sq (by linarith) (by positivity)
theorem w649063 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (hd : 0 < 𝔭.depth R) {S : Set W.X}
    (h : ∀ x ∈ S, ∀ z ∈ S, ∀ t : ℝ≥0, W.D (x ⊞ t • z) = W.D x + W.D (t • z)) : W.v599355 𝔭 S := by
  intro x hx z hz
  have bound := W.w299766 (fun _ : Unit => 𝔭) (fun _ => w233979) Subsingleton.pairwise x z 0
    (Eventually.of_forall fun ς => by rw [h x hx z hz ς, sub_self, mul_zero]) fun _ => 1
  rw [Fintype.sum_unique, one_smul] at bound
  exact le_antisymm (nonpos_of_mul_nonpos_right bound hd) (W.w522736 w233979 z x)
private theorem w765212 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) {S : Set W.X} (h : W.v599355 𝔭 S) {ι : Type} [Fintype ι]
    {Γ : ι → ι → ℝ} (c : w420173 W.X ι Γ) (hc : Set.range c.comb ⊆ S) (a b : ι → ℝ≥0) :
    W.ν 𝔭 (c.comb ((1 / 2 : ℝ≥0) • (a + b))) = v767560.mid (W.ν 𝔭 (c.comb a)) (W.ν 𝔭 (c.comb b)) := by
  have eq : c.comb ((1 / 2 : ℝ≥0) • (a + b)) = (1 / 2 : ℝ≥0) • (c.comb a ⊞ c.comb b) := by
    rw [c.w872667, c.w952185]
  rw [eq]
  exact W.w856413 w233979 h (hc ⟨a, rfl⟩) (hc ⟨b, rfl⟩) (hc ⟨_, eq⟩)
theorem w350596 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (y : Fin m → W.X) (S S' : Set W.X), W.v599355 𝔭 S ∧ W.v599355 𝔭 S' ∧
      (∀ l, w225675 (y l) ≤ N) ∧ Pairwise (fun l l' => w530770 (y l) (y l') = 0) ∧
      (∃ (Γ Γ' : Option (Fin m) → Option (Fin m) → ℝ) (c : w420173 W.X _ Γ) (c' : w420173 W.X _ Γ'),
        Set.range c.comb ⊆ S ∧ Set.range c'.comb ⊆ S' ∧ c.comb (Pi.single none 1) = x ∧
        c'.comb (Pi.single none 1) = x' ∧
        ∀ l, c.comb (Pi.single (some l) 1) = y l ∧ c'.comb (Pi.single (some l) 1) = y l) ∧
      ∀ l, dist (W.ν 𝔭 (x ⊞ y l)) (W.ν 𝔭 (x' ⊞ y l)) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  have small : Tendsto (fun j : ℕ => √((1 / 2) ^ j * N ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_mul, Real.sqrt_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_const (N ^ 2)).sqrt
  have lim := (small.add_const e).add small
  rw [zero_add, add_zero] at lim
  refine ge_of_tendsto' lim fun j => ?_
  obtain ⟨y, S, S', hS, hS', hN, w775305, ⟨Γ, Γ', c, c', hc, hc', rfl, rfl, hy⟩, he⟩ := h (2 ^ j)
  have w305471 := w376541.w880192 c j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
    (by simpa only [(hy _).1] using hN) (by simpa only [(hy _).1] using w775305)
  have w040689 := w376541.w880192 c' j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
    (by simpa only [(hy _).2] using hN) (by simpa only [(hy _).2] using w775305)
  have w453110 := w376541.w402552 (f := fun a => W.ν 𝔭 (c.comb a)) (f' := fun a => W.ν 𝔭 (c'.comb a)) (e := e)
    (W.w765212 w233979 hS c hc) (W.w765212 w233979 hS' c' hc') j
    (fun l => Pi.single none 1 + Pi.single (some l) 1) (fun l => Pi.single none 1 + Pi.single (some l) 1)
    (by simpa only [c.w952185, c'.w952185, (hy _).1, (hy _).2] using he)
  refine (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add ((W.w623901 𝔭 _ _ w233979).trans w305471) w453110) ?_)
  rw [dist_comm]
  exact (W.w623901 𝔭 _ _ w233979).trans w040689
theorem w171854 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (x' x'' ω : W.X) (h : w530770 x' ω ≤ w530770 x'' ω) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') * w225675 ω +
      4 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ^ 2 + 8 * W.v811181 𝔭 ω x' := by
  set p := W.ν 𝔭 x' with hp
  set q' := W.ν 𝔭 (x' ⊞ ω) with hq'
  set q'' := W.ν 𝔭 (x'' ⊞ ω) with hq''
  set δ := dist p (W.ν 𝔭 x'') with hδ
  have δ0 : 0 ≤ δ := dist_nonneg
  have w040689 : dist p q' ≤ w225675 ω + δ := by
    linarith [W.w623901 𝔭 x' (x' ⊞ ω) w233979, w593988.w919409 x' ω]
  have w186188 : dist p q'' ≤ w225675 ω + δ := by
    linarith [W.w623901 𝔭 x'' (x'' ⊞ ω) w233979, w593988.w919409 x'' ω, dist_triangle p (W.ν 𝔭 x'') q'']
  have low : ∀ x, w530770 x ω + w225675 ω ^ 2 ≤ W.w427330 𝔭 ω (W.ν 𝔭 (x ⊞ ω)) := fun x => by
    rw [w593988.w803044, w593988.w044525]
    exact (w593988.w445646 ω x ω).trans (W.w908617 𝔭 ω _ w233979)
  have w468326 : w530770 x' ω + w225675 ω ^ 2 ≤ W.w427330 𝔭 ω (v767560.mid q' q'') := by
    refine le_trans ?_ (W.w144505 𝔭 ω w233979 q' q'' (1 / 2) (by norm_num))
    linarith [low x', low x'']
  have w278090 : w225675 ω ^ 2 - dist p (v767560.mid q' q'') ^ 2 ≤ 2 * W.v811181 𝔭 ω x' := by
    have w994276 := W.w091637 w233979 ω (v767560.mid q' q'') p
    rw [dist_comm _ p] at w994276
    rw [v811181, ← hp]
    nlinarith [sq_nonneg (w225675 ω - dist p (v767560.mid q' q''))]
  have cn := v767560.w283495 q' q'' p
  have sq' := pow_le_pow_left₀ dist_nonneg w040689 2
  have w317190 := pow_le_pow_left₀ dist_nonneg w186188 2
  linarith

end w678855

end w357961.w075803
