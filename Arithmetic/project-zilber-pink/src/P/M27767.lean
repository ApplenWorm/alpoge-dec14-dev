module

public import P.M04735

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 v767560

variable {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏)

def w316019 (u x : w560912 𝔏) : ℝ := v.b u (v.v885041 x) - w530770 u x

theorem w738729 {x : w560912 𝔏} (hx : x.v463997 = 0) : x.w219048 = x := by
  unfold w560912.w219048
  rw [hx, neg_zero, w560912.w352774]

theorem w992500 {u x : w560912 𝔏} (hu : u.v463997 = 0) (hx : x.v463997 = 0) : 0 ≤ w316019 v u x := by
  have h := (v.w429547 u x).1
  rw [w738729 hu, w738729 hx] at h
  unfold w316019
  linarith

theorem w157526 {y y' : w560912 𝔏} (hy : y.v463997 = 0) (hy' : y'.v463997 = 0) {n : v.T.tow738040.X}
    (hn : v.w907786 n = 0) : |v.b y n - v.b y' n| ≤ dist y y' * dist n v887503.o := by
  have h := (v.w453492 y y').2.2.2.2 n v887503.o hn v.w464316
  rw [v.w206923, v.w206923, sub_zero, sub_zero, w738729 hy, w738729 hy'] at h
  exact h

theorem w091262 {y : w560912 𝔏} (hy : y.v463997 = 0) {n n' : v.T.tow738040.X} (hn : v.w907786 n = 0)
    (hn' : v.w907786 n' = 0) : |v.b y n - v.b y n'| ≤ w225675 y * dist n n' := by
  have h0 : ∀ m, v.b ((0 : ℝ≥0) • y) m = 0 := fun m => by
    have := v.w110835 (0 : ℝ≥0) 0 y m
    rw [w560912.w352774] at this
    rw [this, NNReal.coe_zero, zero_mul]
  have hz : ((0 : ℝ≥0) • y).v463997 = 0 := by rw [w903466.v720974, w560912.w745794]
  have h := (v.w453492 y ((0 : ℝ≥0) • y)).2.2.2.2 n n' hn hn'
  rw [h0, h0, sub_zero, sub_zero, w738729 hy, w738729 hz, w903466.v720974] at h
  simpa [w903466.w225675] using h

theorem w476720 {y y' x x' : w560912 𝔏} (hy : y.v463997 = 0) (hy' : y'.v463997 = 0) (hx : x.v463997 = 0)
    (hx' : x'.v463997 = 0) :
    |v.b y (v.v885041 x) - v.b y' (v.v885041 x')| ≤ w225675 y * dist x x' + dist y y' * w225675 x' := by
  have hl := v.w453492 x x'
  have h1 := w091262 v hy (hl.2.1) ((v.w453492 x' x).2.1) (n := v.v885041 x) (n' := v.v885041 x')
  have h2 := w157526 v hy hy' ((v.w453492 x' x).2.1) (n := v.v885041 x')
  rw [v.w128974, w738729 hx'] at h2
  have hd : dist (v.v885041 x) (v.v885041 x') ≤ dist x x' := by
    have := hl.1
    rwa [w738729 hx, w738729 hx'] at this
  have hy0 := w903466.w603083 y
  calc |v.b y (v.v885041 x) - v.b y' (v.v885041 x')|
      ≤ |v.b y (v.v885041 x) - v.b y (v.v885041 x')| + |v.b y (v.v885041 x') - v.b y' (v.v885041 x')| := abs_sub_le _ _ _
    _ ≤ w225675 y * dist (v.v885041 x) (v.v885041 x') + dist y y' * w225675 x' := add_le_add h1 h2
    _ ≤ w225675 y * dist x x' + dist y y' * w225675 x' := by gcongr

theorem w775584 {x : w560912 𝔏} (hx : x.v463997 = 0) : v.b x (v.v885041 x) = w225675 x ^ 2 := by
  have h1 := (v.w429547 x x).1
  have h2 := v.w459121 x (v.v885041 x)
  rw [v.w128974, w738729 hx] at h2
  rw [w738729 hx, w903466.w206583] at h1
  have h3 := (abs_le.mp h2).2
  nlinarith

theorem v959090 {x x' : w560912 𝔏} (hx : x.v463997 = 0) (hx' : x'.v463997 = 0) :
    dist x x' ^ 2 - 2 * (w316019 v x' x + w316019 v x x') ≤ dist (v.v885041 x) (v.v885041 x') ^ 2 := by
  have hl := (v.w453492 x x').2.2.2.2 (v.v885041 x) (v.v885041 x') (v.w453492 x x).2.1
    (v.w453492 x' x').2.1
  rw [w738729 hx, w738729 hx', w775584 v hx, w775584 v hx'] at hl
  have hD := w903466.v758105 x x'
  have hc := w903466.w044525 x x'
  have e1 := w992500 v hx' hx
  have e2 := w992500 v hx hx'
  unfold w316019 at e1 e2 ⊢
  have h := (abs_le.mp hl).2
  have w143865 := dist_nonneg (x := v.v885041 x) (y := v.v885041 x')
  have w579870 := dist_nonneg (x := x) (y := x')
  nlinarith [sq_nonneg (dist x x' - dist (v.v885041 x) (v.v885041 x'))]

end w883580
