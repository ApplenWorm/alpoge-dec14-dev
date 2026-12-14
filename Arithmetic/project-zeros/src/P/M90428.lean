module

public import P.M08298
public import P.M59365
public import P.M13521
public import P.M10674
public import P.M77540
public import P.M44795

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w348364

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017}

namespace w363532

theorem w868239 (g : w328301) (x y : w.A.M.F) : dist (g • x) (g • y) = dist x y := by
  have hn : ∀ z : w.A.M.F, w225675 (g • z) ^ 2 = w225675 z ^ 2 := fun z => by
    rw [← w206583, ← w206583, w446982]
  have hsq : dist (g • x) (g • y) ^ 2 = dist x y ^ 2 := by
    rw [w903466.v758105, w903466.v758105, hn, hn, w446982]
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg] at h

theorem w483534 {Γ : Type} [Fintype Γ] (y y' : w889322 w Γ) (X X' : w131897 → Γ) (hX : w369767 X) (hX' : w369767 X') :
    dist (y.Y X) (y'.Y X) = dist (y.Y X') (y'.Y X') := by
  obtain ⟨g, hg⟩ := w565168.w515402 hX hX'
  rw [← hg, ← y.eqv g X hX, ← y'.eqv g X hX, w868239]

theorem w547256 {Γ : Type} [Fintype Γ] {y y' : w889322 w Γ} (h : y.Y = y'.Y) : y = y' := by
  cases y
  cases y'
  cases h
  rfl

theorem w361324 (x : w.A.M.F) : (2 : ℝ≥0) • ((1 / 2 : ℝ≥0) • x) = x := by
  rw [smul_smul]
  norm_num

end w363532

open w363532 in
theorem w993161 {Θ Φ : Type} [Fintype Θ] [Fintype Φ] {y₁ y₂ w206125 y₂' : w889322 w (Θ × Φ)} {ε s : ℝ}
    (hε : 0 ≤ ε) (hs : 0 ≤ s) (h₁ : w623087 (v815277 1 Prod.fst Prod.snd y₁) w206125 ε)
    (h₂ : w623087 (v815277 1 Prod.fst Prod.snd y₂) y₂' ε) {Y : w131897 → Θ × Φ} (hY : w369767 Y)
    (hd : dist (y₁.Y Y) (y₂.Y Y) ^ 2 ≤ dist (w206125.Y Y) (y₂'.Y Y) ^ 2 + s) :
    dist ((v815277 2 Prod.fst Prod.snd (add y₁ y₂)).Y Y) ((add w206125 y₂').Y Y) ^ 2 ≤
      s + 4 * ε * √(dist (w206125.Y Y) (y₂'.Y Y) ^ 2 + s) + 4 * ε ^ 2 := by
  set D := dist (y₁.Y Y) (y₂.Y Y) with hD
  set D' := dist (w206125.Y Y) (y₂'.Y Y) with hD'
  set m : w889322 w (Θ × Φ) := (add y₁ y₂).smul (1 / 2) with hm
  have hmid : ∀ X : w131897 → Θ × Φ, m.Y X = w357961.v767560.mid (y₁.Y X) (y₂.Y X) := fun X => by
    rw [w903466.w275544]
    rfl
  have w059340 : w623087 m y₁ (D / 2) := fun X hX => by
    rw [hmid, dist_comm]
    unfold w357961.v767560.mid
    rw [w357961.v767560.w372068.w525881 _ _ w357961.v767560.w372068.w325004, w483534 y₁ y₂ X Y hX hY]
    first | (rw [← hD]; linarith) | linarith
  have w620950 : w623087 m y₂ (D / 2) := fun X hX => by
    rw [hmid]
    unfold w357961.v767560.mid
    rw [w357961.v767560.w372068.w038080 _ _ w357961.v767560.w372068.w325004, w483534 y₁ y₂ X Y hX hY]
    first | (rw [← hD]; linarith) | linarith
  set p := (v815277 1 Prod.fst Prod.snd m).Y Y with hp
  have ha : dist p (w206125.Y Y) ≤ D / 2 + ε :=
    (dist_triangle _ _ _).trans (add_le_add (w623087.v815277 1 Prod.fst Prod.snd w059340 Y hY) (h₁ Y hY))
  have hb : dist p (y₂'.Y Y) ≤ D / 2 + ε :=
    (dist_triangle _ _ _).trans (add_le_add (w623087.v815277 1 Prod.fst Prod.snd w620950 Y hY) (h₂ Y hY))
  have w621878 := w357961.v767560.w372068.w283495 (w206125.Y Y) (y₂'.Y Y) p
  have hD0 : 0 ≤ D := dist_nonneg
  have hDs : D ≤ √(D' ^ 2 + s) := Real.le_sqrt_of_sq_le hd
  have w887369 : m.smul 2 = add y₁ y₂ := w547256 (funext fun X => w361324 _)
  have hleft : (v815277 2 Prod.fst Prod.snd (add y₁ y₂)).Y Y = (2 : ℝ≥0) • p := by
    rw [← w887369, hp, ← w592160 1 2 (by norm_num) Prod.fst Prod.snd m Y hY, mul_one]
  have hright : (add w206125 y₂').Y Y = (2 : ℝ≥0) • w357961.v767560.mid (w206125.Y Y) (y₂'.Y Y) := by
    rw [w903466.w275544, w361324]
    rfl
  rw [hleft, hright, w903466.v039638]
  have ha0 : 0 ≤ dist p (w206125.Y Y) := dist_nonneg
  have w055743 : 0 ≤ dist p (y₂'.Y Y) := dist_nonneg
  have hsa : dist p (w206125.Y Y) ^ 2 ≤ (D / 2 + ε) ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have w718680 : dist p (y₂'.Y Y) ^ 2 ≤ (D / 2 + ε) ^ 2 := pow_le_pow_left₀ w055743 hb 2
  have w282549 : ε * D ≤ ε * √(D' ^ 2 + s) := mul_le_mul_of_nonneg_left hDs hε
  push_cast
  nlinarith [w621878, hsa, w718680, hd, w282549]

end w920300.w648824.w348364
