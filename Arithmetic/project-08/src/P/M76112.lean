module

public import P.M48617
import P.M36795
import P.M63145

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w502244
open w903466 w894829
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {n : ℕ} {η l : ℝ}

theorem w602665 (x y : w583508 W n) {α : ℝ} (hα : 0 ≤ α) (E : w131897 → ZMod (p ^ n)) :
    w213991 α (x E) (y E) = w392675 x y α.toNNReal E := by
  lift α to ℝ≥0 using hα
  rw [w213991, w392675, Real.toNNReal_coe]
  rfl
theorem w231015 (x y : w583508 W n) : w392675 x y 1 = y := funext fun E => by simp [w392675]

theorem w149267 {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) : ∃ E' : w131897 → ZMod (p ^ n), w369767 (v908891 E E') :=
  let ⟨E', u, ind⟩ := w264918 (ZMod (p ^ n)) hE.1
  ⟨E', w250976.2 ⟨hE, u, ind.symm⟩⟩

variable [W.IsDense] {D : v873289 W}
theorem w714165 (D : v873289 W) (hp : 3 ≤ p) : w523772 (0 : W.M.F) := by
  obtain ⟨E, -, -, hE, -⟩ := w945056 (Empty → ZMod p) ∅
  simpa [w381257] using D.w997410 hp (E := fun α ω => E ω α) hE (fun _ => 0) fun α => α.elim

theorem w821170 {x y : w583508 W n} (hx : w762319 x) (hy : Eqv y) {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂))
    (s : ℤ) : w225675 (x (v642264 E₁ E₂ s) ⊞₂ y E₂) ^ 2 = w225675 (x E₁) ^ 2 + w225675 (y E₂) ^ 2 := by
  obtain ⟨u₁, w188269, ind⟩ := w250976.1 (w926828 hE s)
  rw [w909958, w145035 ind (hx.w252960 _ u₁) (hx.eqv.v062926 u₁) (hy.v062926 w188269),
    w973782 hx.eqv u₁ (w250976.1 hE).1, mul_zero, add_zero]

variable (T : v501792 D n η l) {j : ℕ}

theorem w446288 (hp : 3 ≤ p) (hj : j ≤ n) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) : w523772 (T.G j E) := by
  obtain _ | j := j
  · exact T.w006941 E ▸ w714165 D hp
  · obtain ⟨E', w745764⟩ := w149267 hE
    exact w231015 (T.G j) (T.G (j + 1)) ▸ (T.w997410 j hj 1 le_rfl E E' w745764).1

variable (hj : j < n)
include hj

omit [W.IsDense] in
theorem w793428 (h : w478944 p η l) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) :
    w523772 (w213991 α (T.G j E) (T.G (j + 1) E)) ∧ w225675 (w213991 α (T.G j E) (T.G (j + 1) E)) ^ 2 ≤ (j + 1) * v489123 η ∧
      dist (w213991 α (T.G j E) (T.G (j + 1) E)) (T.G (j + 1) E) ^ 2 = (1 - α) ^ 2 * v489123 η := by
  have le : α.toNNReal ≤ 1 := Real.toNNReal_le_one.2 hα.2
  have w₀ : 0 ≤ v489123 η := by linarith [h.w433810.1, h.w512593]
  obtain ⟨E', w745764⟩ := w149267 hE
  have self := T.w798648 j hj _ le _ le E hE
  have top := T.w798648 j hj _ le 1 le_rfl E hE
  rw [w206583, Real.coe_toNNReal _ hα.1] at self
  rw [w231015, Real.coe_toNNReal _ hα.1, NNReal.coe_one] at top
  rw [w602665 _ _ hα.1, v758105, self, top, (T.w308441 (j + 1) hj E hE).2]
  refine ⟨(T.w997410 j hj _ le E E' w745764).1, mul_le_mul_of_nonneg_right ?_ w₀, ?_⟩
  · nlinarith [hα.1, hα.2]
  · push_cast
    ring

variable {E₁ E₂ : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E₁ E₂))
include hE

omit [W.IsDense] in
theorem w968432 (hp : 7 ≤ p) {r : w583508 W n} (hr : r = T.f j ∨ r = T.G (j + 1)) :
    let x := fun v : Fin 3 => l.toNNReal • r (v642264 E₁ E₂ (w074350 v)) ⊞₂ l.toNNReal • T.G j E₂
    let u := w512847 p (fun v => (w074350 v : ℤ)) x 6
    w521195 u ∧ v036057 W (w938979 η l) u = T.q j (v642264 E₁ E₂ 6) ⊞₂ w999028 η l • T.G j E₂ ∧
    ∀ {Δ : Type} (Z : w131897 → Δ) (y : Fin 3 → W.M.F), Indep (v908891 E₁ E₂) Z → (∀ v, v050344 Z (y v)) →
      w512847 p (fun v => (w074350 v : ℤ)) (fun v => x v ⊞₂ y v) 6 = u ⊞₂ w512847 p (fun v => (w074350 v : ℤ)) y 6 := by
  intro x u
  have shift : w229237 r (T.G j) := by
    rcases hr with rfl | rfl
    exacts [T.w167717 j hj, T.w284158 j hj]
  have label : ∀ v, w501155 (w583508.mul l.toNNReal r) (w583508.mul l.toNNReal (T.G j)) E₁ E₂ (v272779 p (w074350 v)) = x v := fun v =>
    (shift.smul l.toNNReal).w372104 hE _
  have w042391 : v272779 p 6 = (6 : ZMod p) := by simp [v272779]
  obtain ⟨split, w252960, cut⟩ := T.w816474 j hj r hr E₁ E₂ hE
  have hu := w024930 label 6
  refine ⟨?_, ?_, fun Z y w512847 hy => ?_⟩
  · rwa [← w161903, ← w042391, ← hu] at w252960
  · rwa [← w161903, ← w042391, ← hu, w229237.w372104 (T.w865438 j hj) hE] at cut
  · have ext := (w224038 (w595728 hp)).extend_apply y fun _ => 0
    rw [w024930 (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label v) (ext v), w024930 ext]
    refine (split Z _ _ _ w512847 fun v w573381 => ?_).trans (congrArg (· ⊞₂ _) hu.symm)
    obtain ⟨i, rfl⟩ : ∃ i, v272779 p (w074350 i) = v := by simpa [v259673] using w573381
    exact (ext i).symm ▸ hy i

variable {k : ℕ} {c : Fin k → ℤ} (hk : 3 ≤ k) (hc : Function.Injective fun i => (c i : ZMod p))
include hk hc

theorem w903478 (h : w478944 p η l) {α : ℝ} (hα : 2 * Real.exp (v489123 η) / k ≤ α) (hα₁ : α ≤ 1) (s : ℤ) :
    let x := fun v : Fin k =>
      w170394 η l • (w213991 α (T.G j (v642264 E₁ E₂ (c v))) (T.G (j + 1) (v642264 E₁ E₂ (c v))) ⊞₂ T.G j E₂)
    (∀ v, (k * w225675 (x v)) ^ 2 - w225675 (w512847 p c x s) ^ 2 ≤ 2 * k * lo η l * (v579514 η l - lo η l)) ∧
    dist (((k : ℝ≥0) * w170394 η l)⁻¹ • w512847 p c x s)
      (w213991 (α - 1 / k) (T.G j (v642264 E₁ E₂ s)) (T.G (j + 1) (v642264 E₁ E₂ s)) ⊞₂
        w213991 (1 / k) (T.G j E₂) (T.G (j + 1) E₂)) ≤ η * √(2 * v489123 η) / k := by
  intro x
  have k₃ : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have k₀ : (0 : ℝ) < k := by linarith
  have w838590 : 0 ≤ lo η l := mul_nonneg (by linarith [h.w079641]) (by linarith [h.w173977])
  have w234484 : lo η l ≤ v579514 η l := by rw [lo, v579514]; nlinarith [h.w512593, h.w079641]
  have inv : 1 / k ≤ α := by
    refine le_trans (div_le_div_of_nonneg_right ?_ k₀.le) hα
    linarith [Real.one_le_exp (show 0 ≤ v489123 η by linarith [h.w433810.1, h.w512593])]
  have inv₀ : (0 : ℝ) ≤ 1 / k := by positivity
  lift α to ℝ≥0 using inv₀.trans inv
  have le : α ≤ 1 := by exact_mod_cast hα₁
  have coe_inv : (1 / k : ℝ) = ((k : ℝ≥0)⁻¹ : ℝ≥0) := by simp
  have inv' : (k : ℝ≥0)⁻¹ ≤ α := by rwa [coe_inv, NNReal.coe_le_coe] at inv
  obtain ⟨w228972, -, -⟩ := T.w214300 j hj α le
  have low := T.w907751 j hj.le
  have label : ∀ t, w501155 (w392675 (T.G j) (T.G (j + 1)) α) (T.G j) E₁ E₂ (v272779 p t) =
      w392675 (T.G j) (T.G (j + 1)) α (v642264 E₁ E₂ t) ⊞₂ T.G j E₂ := w229237.w372104 (T.w776977 j hj α le) hE
  have hx : ∀ v, x v = w170394 η l • (w392675 (T.G j) (T.G (j + 1)) α (v642264 E₁ E₂ (c v)) ⊞₂ T.G j E₂) := fun v => by
    simp only [x, w602665 _ _ α.coe_nonneg, Real.toNNReal_coe]
  obtain ⟨norm, -, w305471⟩ := T.w387517 j hj α le (v259673 p c) E₁ E₂ (v272779 p s) hE
    (by rw [w612760 hc, mul_comm (k : ℝ)]; exact (div_le_iff₀ k₀).1 hα)
  rw [← w024930 (z := x) fun v => by rw [hx, label]; rfl, w612760 hc] at norm w305471
  refine ⟨fun v => ?_, ?_⟩
  · have w118672 : w225675 (x v) ^ 2 = w225675 ((lo η l).toNNReal •
        w501155 (w392675 (T.G j) (T.G (j + 1)) α) (T.G j) E₁ E₂ (v272779 p s)) ^ 2 := by
      rw [hx, label, w889675, w889675, mul_pow, mul_pow, w821170 w228972 low.eqv hE, w821170 w228972 low.eqv hE, w170394]
    have w938749 : 0 ≤ 2 * k * lo η l * (v579514 η l - lo η l) := by have := sub_nonneg.2 w234484; positivity
    rw [mul_pow, w118672, norm]
    nlinarith [mul_le_mul_of_nonneg_left hα₁ w938749, pow_le_pow_left₀ w838590 w234484 2]
  · obtain ⟨w407820, -, -⟩ := T.w214300 j hj (α - (k : ℝ≥0)⁻¹) (tsub_le_self.trans le)
    obtain ⟨w706445, -, above⟩ := T.w214300 j hj (k : ℝ≥0)⁻¹ (inv'.trans le)
    have shift := w229237.trans (T.w776977 j hj _ (tsub_le_self.trans le)) w407820.eqv low w706445.eqv above
    rw [shift.w372104 hE] at w305471
    rwa [coe_inv, ← NNReal.coe_sub inv', w602665 _ _ (NNReal.coe_nonneg _), w602665 _ _ (NNReal.coe_nonneg _),
      Real.toNNReal_coe, Real.toNNReal_coe]

omit [W.IsDense] in
theorem w924127 (s : ℤ) : dist (w512847 p c (fun v => T.q j (v642264 E₁ E₂ (c v)) ⊞₂ w999028 η l • T.G j E₂) s)
    ((k : ℝ≥0) • (T.q j (v642264 E₁ E₂ s) ⊞₂ w999028 η l • T.G j E₂)) ≤ 7 * l * √(v489123 η) := by
  have label := w229237.w372104 (y := w583508.mul (w452652 η l) (T.G j)) (T.w865438 j hj) hE
  have w305471 := T.w184381 j hj (v259673 p c) E₁ E₂ (v272779 p s) hE ((w612760 hc).symm ▸ hk)
  dsimp only at w305471
  rwa [← w024930 fun v => label (c v), w612760 hc, label] at w305471

end w357961.w080701.w502244
