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
  rw [w213991, w392675, NNReal.sub_def, NNReal.coe_one, Real.coe_toNNReal _ hα]

theorem w231015 (x y : w583508 W n) : w392675 x y 1 = y := funext fun E => by simp [w392675]

theorem w149267 {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) :
    ∃ E' : w131897 → ZMod (p ^ n), w369767 (v908891 E E') := by
  obtain ⟨E', w745764, hind⟩ := w264918 (ZMod (p ^ n)) hE.1
  exact ⟨E', w250976.2 ⟨hE, w745764, hind.symm⟩⟩

variable [W.IsDense] {D : v873289 W}

theorem w714165 (D : v873289 W) (hp : 3 ≤ p) : w523772 (0 : W.M.F) := by
  simpa using D.w997410 hp
    (w750216 (Fact.out : p.Prime).two_le (σ := Empty) Function.Embedding.ofIsEmpty) 0 (·.elim)

theorem w821170 {x y : w583508 W n} (hx : w762319 x) (hy : Eqv y) {E₁ E₂ : w131897 → ZMod (p ^ n)}
    (hE : w369767 (v908891 E₁ E₂)) (s : ℤ) :
    w225675 (x (v642264 E₁ E₂ s) ⊞₂ y E₂) ^ 2 = w225675 (x E₁) ^ 2 + w225675 (y E₂) ^ 2 := by
  obtain ⟨hL, h₂, hind⟩ := w250976.1 (w926828 hE s)
  have key := (w986775 hind (hx.w252960 _ hL) (fun q _ => (w468558 q).le)
    (by simpa using hx.w252960 _ hL) (hx.eqv.v062926 hL) (w140289 _).1.zero (hy.v062926 h₂)
    (w140289 _).1.zero).1
  have e := w973782 hx.eqv hL (w250976.1 hE).1
  simp only [w360789, w225675] at key e ⊢; rw [key, e]

variable (T : v501792 D n η l) {j : ℕ}

theorem w446288 (hp : 3 ≤ p) (hj : j ≤ n) {E : w131897 → ZMod (p ^ n)} (hE : w369767 E) :
    w523772 (T.G j E) := by
  obtain ⟨E', w745764⟩ := w149267 hE
  rcases hj.lt_or_eq with h | rfl
  · simpa [w392675] using (T.w997410 j h 0 zero_le_one E E' w745764).1
  · cases j with
    | zero => rw [T.w006941]; exact w714165 D hp
    | succ m => simpa [w231015] using (T.w997410 m m.lt_succ_self 1 le_rfl E E' w745764).1

variable (hj : j < n)
include hj

omit [W.IsDense] in
theorem w793428 (h : w478944 p η l) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {E : w131897 → ZMod (p ^ n)}
    (hE : w369767 E) : w523772 (w213991 α (T.G j E) (T.G (j + 1) E)) ∧
      w225675 (w213991 α (T.G j E) (T.G (j + 1) E)) ^ 2 ≤ (j + 1) * v489123 η ∧
      dist (w213991 α (T.G j E) (T.G (j + 1) E)) (T.G (j + 1) E) ^ 2 = (1 - α) ^ 2 * v489123 η := by
  have ha := Real.toNNReal_le_one.2 hα.2
  have m := T.w798648 j hj _ ha _ ha E hE
  have m1 := T.w798648 j hj _ ha 1 le_rfl E hE
  have o := T.w798648 j hj 1 le_rfl 1 le_rfl E hE
  rw [w231015] at m1 o
  rw [w602665 _ _ hα.1, v758105, ← w206583, ← w206583, m, m1, o, Real.coe_toNNReal _ hα.1]
  refine ⟨(T.w997410 j hj _ ha E _ (w149267 hE).choose_spec).1, ?_, by push_cast; ring⟩
  have w579066 : 0 ≤ v489123 η := by linarith [h.w433810.1, h.w512593]
  nlinarith [mul_nonneg (mul_nonneg hα.1 (sub_nonneg.2 hα.2)) w579066, mul_nonneg (sub_nonneg.2 hα.2) w579066]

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
  have w042391 : v272779 p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [v272779]
  have w519805 : w229237 r (T.G j) := by
    rcases hr with rfl | rfl; exacts [T.w167717 j hj, T.w284158 j hj]
  have w067297 := (w519805.smul l.toNNReal).w372104 hE
  have hu : u = v812354 p (w070878 p) (w501155 (w583508.mul l.toNNReal r) (w583508.mul l.toNNReal (T.G j)) E₁ E₂)
      (6 : ZMod p) := by rw [← w042391, ← w161903]; exact w024930 (fun i => w067297 _) 6
  obtain ⟨split, w252960, w469651⟩ := T.w816474 j hj r hr E₁ E₂ hE
  have w438161 := (show w229237 (T.q j) (w583508.mul (w452652 η l) (T.G j)) from T.w865438 j hj).w372104 hE 6
  rw [w042391] at w438161
  refine ⟨hu ▸ w252960, by rw [hu]; exact w469651.trans w438161, fun {Δ} Z y w512847 hy => ?_⟩
  have inj := w224038 (w595728 (p := p) hp)
  let w := Function.extend (fun i => v272779 p (w074350 i : ℤ)) y 0
  have fix : ∀ t ∈ w070878 p, v050344 Z (w t) := fun t _ => by
    classical
    simp only [w, Function.extend_def]
    split_ifs
    exacts [hy _, (w140289 Z).1.zero]
  rw [w024930 (w := fun t => w501155 (w583508.mul l.toNNReal r) (w583508.mul l.toNNReal (T.G j)) E₁ E₂ t ⊞₂ w t)
      (fun i => congrArg₂ (· ⊞₂ ·) (w067297 _) (inj.extend_apply y 0 i)),
    w024930 (w := w) (fun i => inj.extend_apply y 0 i), w161903, w042391, split Z w _ _ w512847 fix, hu]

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
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have w724054 : 1 / (k : ℝ) ≤ α :=
    (div_le_div_of_nonneg_right (by linarith [Real.add_one_le_exp (v489123 η), h.w433810.1, h.w512593])
      kpos.le).trans hα
  have α0 : 0 ≤ α := (one_div_pos.2 kpos).le.trans w724054
  have w947933 := Real.coe_toNNReal _ α0
  have ha := Real.toNNReal_le_one.2 hα₁
  have card := w612760 hc
  obtain ⟨n1, -, d1⟩ := T.w387517 j hj _ ha (v259673 p c) E₁ E₂ (v272779 p s) hE
    (by rw [card, w947933]; exact (div_le_iff₀' kpos).1 hα)
  have sh : w229237 (w392675 (T.G j) (T.G (j + 1)) α.toNNReal) (T.G j) := T.w776977 j hj _ ha
  have w139685 : ∀ i, w170394 η l • w501155 (w392675 (T.G j) (T.G (j + 1)) α.toNNReal) (T.G j) E₁ E₂ (v272779 p (c i)) =
      x i := fun i => by rw [sh.w372104 hE, ← w602665 _ _ α0]
  have m1 := (T.w214300 j hj _ ha).1
  have w789393 := T.w907751 j hj.le
  rw [w024930
    (w := fun t => w170394 η l • w501155 (w392675 (T.G j) (T.G (j + 1)) α.toNNReal) (T.G j) E₁ E₂ t) w139685]
  rw [card] at n1 d1
  refine ⟨fun v => ?_, ?_⟩
  · dsimp only at n1; simp only [w170394] at *
    rw [n1, ← w139685 v, w889675, w889675, mul_pow, mul_pow, mul_pow, sh.w372104 hE, sh.w372104 hE,
      w821170 m1 w789393.eqv hE, w821170 m1 w789393.eqv hE, w947933]
    have b : 0 ≤ lo η l ∧ lo η l ≤ v579514 η l := by
      unfold lo v579514; constructor <;> nlinarith [h.v596482, h.w512593, h.w173977]
    have : 0 ≤ lo η l * (v579514 η l - lo η l) := mul_nonneg b.1 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hα₁ (mul_nonneg kpos.le this)]
  · have sub : α.toNNReal - (k : ℝ≥0)⁻¹ = (α - 1 / k).toNNReal := by
      rw [NNReal.sub_def, NNReal.coe_inv, NNReal.coe_natCast, w947933, one_div]
    have inv : (k : ℝ≥0)⁻¹ = (1 / (k : ℝ)).toNNReal := by
      rw [one_div, ← NNReal.coe_natCast, ← NNReal.coe_inv, Real.toNNReal_coe]
    have hsub : α.toNNReal - (k : ℝ≥0)⁻¹ ≤ 1 := tsub_le_self.trans ha
    have w066881 := T.w214300 j hj (k : ℝ≥0)⁻¹
      (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ k by omega)))
    have w796779 := w229237.trans (fun L L' => T.w776977 j hj _ hsub L L')
      (T.w214300 j hj _ hsub).1.eqv w789393 w066881.1.eqv w066881.2.2
    rwa [w796779.w372104 hE, sub, inv, ← w602665 _ _ (sub_nonneg.2 w724054),
      ← w602665 _ _ (by positivity)] at d1

omit [W.IsDense] in
theorem w924127 (s : ℤ) :
    dist (w512847 p c (fun v => T.q j (v642264 E₁ E₂ (c v)) ⊞₂ w999028 η l • T.G j E₂) s)
      ((k : ℝ≥0) • (T.q j (v642264 E₁ E₂ s) ⊞₂ w999028 η l • T.G j E₂)) ≤ 7 * l * √(v489123 η) := by
  have sh : w229237 (T.q j) (w583508.mul (w452652 η l) (T.G j)) := T.w865438 j hj
  have card := w612760 hc
  have key := T.w184381 j hj (v259673 p c) E₁ E₂ (v272779 p s) hE (by rw [card]; exact hk)
  dsimp only at key
  rw [card, sh.w372104 hE] at key
  rwa [w024930 (w := w501155 (T.q j) (w583508.mul (w452652 η l) (T.G j)) E₁ E₂)
    (z := fun v => T.q j (v642264 E₁ E₂ (c v)) ⊞₂ w999028 η l • T.G j E₂) (fun i => sh.w372104 hE (c i)) s]

end w357961.w080701.w502244
