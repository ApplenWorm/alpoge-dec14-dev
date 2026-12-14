module

public import P.M10674

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w903466
variable {X : Type*} [MetricSpace X] [w903466 X] [v767560 X] {n n' x y z : X}
theorem w098175 (h : n ⊞₂ n' = 0) : w225675 n' = w225675 n ∧ w530770 n n' = -w225675 n ^ 2 ∧ dist n n' = 2 * w225675 n := by
  have h₁ : w225675 n' = w225675 n := by rw [← w809199 n n', h, w225675]
  have h₂ : w530770 n n' = -w225675 n ^ 2 := by
    have := w909958 n n'
    rw [h, h₁, w986523] at this
    linarith
  refine ⟨h₁, h₂, ?_⟩
  rw [← pow_left_inj₀ dist_nonneg (mul_nonneg zero_le_two (w603083 n)) two_ne_zero, v758105, h₁, h₂]
  ring
theorem w097547 (h : w225675 n' = w225675 n) (h' : w530770 n n' ≤ -w225675 n ^ 2) : n ⊞₂ n' = 0 := by
  have h₁ : w225675 (n ⊞₂ n') ^ 2 ≤ 0 := by rw [w909958, h]; linarith
  exact w196176.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h₁ (sq_nonneg _)))
theorem w586972 (h : n ⊞₂ n' = 0) (a : ℝ≥0) : a • n ⊞₂ a • n' = 0 := by rw [← w658576, h, v171606]
theorem w677269 (h : n ⊞₂ n' = 0) (z : X) : w530770 z n + w530770 z n' ≤ 0 := by simpa [h] using w828581 z n n'
theorem w478944.symm (h : w478944 n n' z) : w478944 n' n z := (add_comm _ _).trans h
theorem w858241 (n n' : X) : w478944 n n' 0 := by simp [w478944]
theorem w216329 (h : n ⊞₂ n' = 0) : w478944 n n' n := by simp [w478944, w206583, (w098175 h).2.1]
theorem w478944.smul (hz : w478944 n n' z) (a : ℝ≥0) : w478944 n n' (a • z) := by
  rw [w478944, w126598, w126598, ← mul_add, hz, mul_zero]
theorem w478944.v391426 (hz : w478944 n n' z) (a : ℝ≥0) : w478944 (a • n) (a • n') z := by
  rw [w478944, w659468, w659468, ← mul_add, hz, mul_zero]
theorem w478944.box (h : n ⊞₂ n' = 0) (hx : w478944 n n' x) (hy : w478944 n n' y) : w478944 n n' (x ⊞₂ y) := by
  have h₁ := w828581 n x y
  have h₂ := w828581 n' x y
  rw [w044525 n, w044525 n, w044525 n] at h₁
  rw [w044525 n', w044525 n', w044525 n'] at h₂
  exact le_antisymm (w677269 h _) (by linarith [hx.ge, hy.ge])
theorem w064423 (n n' : X) : IsClosed {z | w478944 n n' z} :=
  isClosed_eq ((w491093.comp (.prodMk_left n)).add (w491093.comp (.prodMk_left n'))) continuous_const
theorem w076971 (h : n ⊞₂ n' = 0) : v767560.w248633 {z | w478944 n n' z} :=
  ⟨w064423 n n', w051577 (fun a _ hx => w478944.smul hx a) fun _ hx _ hy => w478944.box h hx hy, 0, w858241 n n'⟩
theorem w478944.w772878 (h : n ⊞₂ n' = 0) (hx : w478944 n n' x) (hy : w478944 n n' y) :
    w530770 n (x ⊞₂ y) = w530770 n x + w530770 n y := by
  have h₁ := w828581 n' x y
  have h₂ := w677269 h (x ⊞₂ y)
  rw [w044525 n', w044525 n', w044525 n'] at h₁
  refine le_antisymm ?_ (w828581 n x y)
  rw [w044525 n, w044525 n, w044525 n]
  linarith [hx.ge, hy.ge]
theorem w478944.v193183 (h : n ⊞₂ n' = 0) (hx : w478944 n n' x) : x ⊞₂ n ⊞₂ n' = x := by
  obtain ⟨hn, hi, -⟩ := w098175 h
  have h₁ : w225675 (x ⊞₂ n ⊞₂ n') ^ 2 = w225675 x ^ 2 := by
    rw [w909958, w909958, w044525 _ n', w478944.w772878 ((w661912 n' n).trans h) hx.symm (w216329 h).symm,
      w044525 n', w044525 n', hn, hi]
    linarith [hx.ge, hx.le]
  have h₂ := w828581 x (x ⊞₂ n) n'
  have h₃ := w828581 x x n
  have h₄ : dist x (x ⊞₂ n ⊞₂ n') ^ 2 ≤ 0 := by
    rw [w206583] at h₃
    rw [v758105, h₁]
    linarith [hx.ge]
  exact (eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h₄ (sq_nonneg _)))).symm
theorem w478944.w828581 (h : n ⊞₂ n' = 0) (hx : w478944 n n' x) (hz : w478944 n n' z) :
    w530770 z (x ⊞₂ n) = w530770 z x + w530770 z n := by
  have h₁ := w903466.w828581 z (x ⊞₂ n) n'
  rw [hx.v193183 h] at h₁
  exact le_antisymm (by linarith [hz.ge]) (w903466.w828581 z x n)
theorem w478944.w933315 (h : n ⊞₂ n' = 0) (hx : w478944 n n' x) (hy : w478944 n n' y) :
    dist (x ⊞₂ n) (y ⊞₂ n) = dist x y := by
  have h₁ := w903466.w933315 x n y n
  have h₂ := w903466.w933315 (x ⊞₂ n) n' (y ⊞₂ n) n'
  rw [hx.v193183 h, hy.v193183 h] at h₂
  rw [dist_self, add_zero] at h₁ h₂
  exact le_antisymm h₁ h₂
theorem w478944.v084743 (h : n ⊞₂ n' = 0) (hx : w478944 n n' x) (hy : w478944 n n' y) : x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) := by
  have hn : w225675 (x ⊞₂ y ⊞₂ n) ^ 2 = w225675 (x ⊞₂ (y ⊞₂ n)) ^ 2 := by
    rw [w909958, w909958, w909958, w909958, w044525 _ n, hx.w772878 h hy, hy.w828581 h hx,
      w044525 n, w044525 n]
    ring
  refine w966426 (le_of_sq_le_sq hn.le (w603083 _)) ?_
  have h₁ := w903466.w828581 (x ⊞₂ y ⊞₂ n) y n
  have h₂ : ∀ z, w530770 z x + w530770 z y + w530770 z n ≤ w530770 (x ⊞₂ y ⊞₂ n) z := fun z => by
    rw [w044525 _ z]
    linarith [w903466.w828581 z (x ⊞₂ y) n, w903466.w828581 z x y]
  have hx' := h₂ x
  have hy' := h₂ y
  have hn' := h₂ n
  rw [w206583] at hx' hy' hn'
  rw [w044525 y x] at hy'
  rw [w044525 n x, w044525 n y] at hn'
  rw [w909958, w909958, hy.w828581 h hx]
  linarith
theorem w478944.w920465 (h : n ⊞₂ n' = 0) (hx : w478944 n n' x) (a b : ℝ≥0) :
    x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n ∧ x ⊞₂ (a + b) • n ⊞₂ b • n' = x ⊞₂ a • n := by
  have ha := (w216329 h).smul a
  have h₁ : x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n := by
    rw [(hx.v391426 b).v084743 (w586972 h b) (ha.v391426 b), w224828]
  exact ⟨h₁, by rw [← h₁, ((hx.box h ha).v391426 b).v193183 (w586972 h b)]⟩
theorem w710409 {m m' : X} (h : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (h₁ : w478944 n n' m) (h₂ : w478944 n n' m') :
    (m ⊞₂ n) ⊞₂ (m' ⊞₂ n') = 0 ∧ ∀ z, w478944 n n' z → w478944 m m' z → w478944 (m ⊞₂ n) (m' ⊞₂ n') z := by
  have h' : n' ⊞₂ n = 0 := (w661912 n' n).trans h
  obtain ⟨hn, hi, -⟩ := w098175 h
  obtain ⟨hn', hi', -⟩ := w098175 hm
  have h₃ : w530770 m n + w530770 m' n = 0 := by
    rw [w044525 m, w044525 m', ← h₁.w772878 h h₂, hm, w087532]
  have e₁ : w530770 m n + w530770 m n' = 0 := h₁
  have e₂ : w530770 m' n + w530770 m' n' = 0 := h₂
  have hsq : w225675 (m' ⊞₂ n') ^ 2 = w225675 (m ⊞₂ n) ^ 2 := by
    rw [w909958, w909958, hn, hn']
    linarith
  refine ⟨w097547 ((pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).1 hsq) (le_of_eq ?_),
    fun z hz hz' => ?_⟩
  · rw [h₂.symm.w828581 h' (h₁.box h (w216329 h)).symm, w044525 _ m', w044525 _ n', h₁.w828581 h h₂,
      h₁.symm.w772878 h' (w216329 h).symm, w909958, w044525 m' m, w044525 n' m, w044525 n' n, hi, hi']
    linarith
  · rw [w478944, h₁.w828581 h hz, h₂.symm.w828581 h' hz.symm]
    linarith [hz.ge, hz.le, hz'.ge, hz'.le]
end w903466

end w357961
