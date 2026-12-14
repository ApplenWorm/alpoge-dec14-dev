module

public import P.M04764
import P.M36795

@[expose] public section

open scoped NNReal
noncomputable section
namespace w357961.w560388.v362312
open w903466 w080701 w894829
variable {K : Type} [Field K] {W : w058570 K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

def w694462 (Γ : Type) [AddCommGroup Γ] : Γ × Γ ≃+ Γ × Γ where
  toFun c := (c.2, c.1 + c.2)
  invFun c := (c.2 - c.1, c.1)
  left_inv c := by simp
  right_inv c := by simp
  map_add' a b := Prod.ext rfl (add_add_add_comm _ _ _ _)

omit [AddCommGroup Γ] in
theorem w238697 {x : (w131897 → Γ) → W.M.F} (hx : w762319 x) (c : ℝ≥0) : w762319 fun E => c • x E :=
  ⟨hx.eqv.smul c, fun E hE => (hx.w252960 E hE).smul c⟩

variable [W.IsDense] {x y : (w131897 → Γ) → W.M.F}
theorem w454546 (hx : w762319 x) (hy : w762319 y) (c : ℝ≥0) (hx' : w762319 (v551651 W c x)) (hy' : w762319 (v551651 W c y))
    {E E' V V' : w131897 → Γ} (h : w369767 (v908891 (v908891 E E') (v908891 V V'))) :
    w831599 (v908891 E V) ((x E' ⊞₂ c • w851296 W fun ω => E ω + E' ω) ⊞₂ (y V' ⊞₂ c • w851296 W fun ω => V ω + V' ω)) =
      v551651 W c x E ⊞₂ v551651 W c y V := by
  obtain ⟨u, u', ind⟩ := w250976.1 h
  have hF : w762319 fun E : w131897 → Γ => c • w851296 W E := w238697 w236607 c
  have fix : ∀ {z : (w131897 → Γ) → W.M.F} {A A' : w131897 → Γ}, Eqv z → w369767 (v908891 A A') →
      v050344 (v908891 A A') (z A' ⊞₂ c • w851296 W fun ω => A ω + A' ω) := fun hz hA =>
    ((w455288 hz hF.eqv).comp (w546029 (w694462 Γ).toEquiv)).v062926 hA
  have w305471 := w137064 ind (w918754 E E') (w918754 V V') (fix hx.eqv u) (fix hy.eqv u')
    (w797064 hx hF (u.w153800 id).swap) (w295944 hx.eqv c u ▸ hx'.w252960 E u.v206528)
  rw [← w295944 hx.eqv c u, ← w295944 hy.eqv c u', (w999140 _).1 (hy'.w252960 V u'.v206528), w986523, mul_zero] at w305471
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm w305471 (sq_nonneg _)))

theorem w088751 (hx : w762319 x) (hy : w762319 y) (c : ℝ≥0) (hx' : w762319 (v551651 W c x)) (hy' : w762319 (v551651 W c y))
    (h : Le x y) : Le (v551651 W c x) (v551651 W c y) := fun E V hE => by
  obtain ⟨B, hB, ind⟩ := w264918 (Γ × Γ) hE.1
  have all : w369767 (v908891 (v908891 E fun ω => (B ω).1) (v908891 V fun ω => (B ω).2)) :=
    w782082 (w250976.2 ⟨hE, (hB :), ind.symm⟩ : w369767 (v908891 (v908891 E V) B))
  have w043798 : w369767 (v908891 (v908891 (fun ω => E ω + V ω) fun ω => (B ω).1 + (B ω).2) (v908891 V fun ω => (B ω).2)) :=
    all.w153800 id
  have hF : w762319 fun E : w131897 → Γ => c • w851296 W E := w238697 w236607 c
  rw [← w454546 hx hy c hx' hy' all, ← w454546 hx hy c hx' hy' w043798, w232667]
  have fixed := w250391 (w694462 Γ) (w117118 hx hF hy.eqv hF.eqv h (w291415.smul c)) _ _ all
  exact congrArg (w831599 (v908891 E V)) fixed

end w357961.w560388.v362312
