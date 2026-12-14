module
public import P.M18644
public import P.M05742

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} {r n : ℕ}

structure w311222 (S : w911996 D) (n : ℕ) (σ : w228079 r) (Z : w131897 → Fin (r + 1) → ZMod (p ^ n)) {J : Type}
    (y : J → w228079 r) (δ : ℝ) where
  η : w250134 p W.M
  w361703 : η.w106031
  w243205 : ∀ s : OnePoint (w702044 p), v050344 Z (η.v892529 s)
  w390840 : ∀ v : v617641, dist (η.v892529 (v343061 (K := w702044 p) p (v.v500975 p))) (w497057 S n σ Z v) ≤ δ
  pos : ∀ u : W.M.F, w406324 u → 0 ≤ w530770 (w628217.w220534 _ u) η
  neg : ∀ B : w036615, -w790473 p n σ - δ ≤ w530770 (w628217.w220534 _ (B.v480196 W)) η
  w350803 : η.v201174 ≤ w852782 p n σ + δ
  gen : ∀ j, w518834 p (y j) → ∀ v : v617641, w362081 p n (y j) σ - δ ≤ w530770 (w628217.w220534 _ (w497057 S n (y j) Z v)) η
  con : ∀ j, (∀ (i : Fin r) (l : ℕ), ∀ μ ∈ v383305 p, (∃ i' l', σ i' l' μ ≠ 0) →
      y j i.castSucc l μ ≤ y j i.succ l μ + μ.toNNReal) →
    ∀ v : v617641, (v = none → w518834 p (y j)) →
      w183652 p n (y j) σ - δ ≤ w628217.v748064 (v343061 (K := w702044 p) p (v.v500975 p)) (w497057 S n (y j) Z v) η

variable (S : w911996 D) {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)} {σ : w228079 r}

def w311222.v243971 {J J' : Type} {y : J → w228079 r} {y' : J' → w228079 r} (f : J → J') (hf : ∀ j, y' (f j) = y j)
    {δ δ' : ℝ} (w168781 : δ' ≤ δ) (c : w311222 S n σ Z y' δ') : w311222 S n σ Z y δ where
  η := c.η
  w361703 := c.w361703
  w243205 := c.w243205
  w390840 v := (c.w390840 v).trans w168781
  pos := c.pos
  neg B := le_trans (by linarith) (c.neg B)
  w350803 := c.w350803.trans (by linarith)
  gen j hj v := by
    have h := c.gen (f j) (by rw [hf]; exact hj) v
    rw [hf] at h
    linarith
  con j hj v w573381 := by
    have h := c.con (f j) (by rw [hf]; exact hj) v (by rw [hf]; exact w573381)
    rw [hf] at h
    linarith

end w920300.w047857
