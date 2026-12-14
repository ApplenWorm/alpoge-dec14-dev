module
public import P.M64247
public import P.M45986
import P.M59348

@[expose] public section

open Polynomial hiding map_map
open scoped BigOperators
noncomputable section
namespace w357961
namespace w904492
namespace w327440
open v747052.Sub w322504 w042289
variable {K : Type} [Field K] {M : w322504.{0} K}

variable {U : ℕ → M.Sub Unit}

def v347674 (U : ℕ → M.Sub Unit) : w889322 M := fun e => w264436 fun j : Fin e => U j

theorem w645845 (hU : Monotone U) {e e' : ℕ} {T : Matrix (Fin e') (Fin e) K}
    (hT : ∀ (i : Fin e') (j : Fin e), (i : ℕ) < j → T i j = 0) : (v347674 U e).map T ≤ v347674 U e' := by
  rintro _ ⟨x, hx, rfl⟩
  refine (w380618 _ _).2 fun i => ?_
  rw [show (fun _ : Unit => v089970 M.W T x i) = ∑ j, T i j • fun _ : Unit => x j by funext; simp [v089970]]
  refine Submodule.sum_mem _ fun j _ => (lt_or_ge (i : ℕ) j).elim (fun h => by simp [hT i j h]) fun h => ?_
  exact Submodule.smul_mem _ _ (hU h ((w380618 _ x).1 hx j))

theorem w432581 (hU : Monotone U) (q e : ℕ) : (v347674 U e).map (trunc K q e) ≤ v347674 U q := 
  w645845 hU fun _ _ h => by simp [trunc, h.ne]

theorem w604967 (hU : Monotone U) : (v347674 U).v813164 := fun _ _ _ =>
  w645845 hU fun i j h => by simp [w271316, h.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem w690701 (hU : Monotone U) (α : K) {β : K} (hβ : β ≠ 0) (e : ℕ) :
    (v347674 U (e + 1)).v663963 (w271316 α β e) = v347674 U e := by
  refine le_antisymm (fun x hx => ?_) (w122697.1 (w604967 hU α β e))
  refine (w499495 (T := .of fun i j : Fin e => w271316 α β e i.castSucc j) (fun _ _ h => hU h)
    (fun i j h => by simp [w271316, Fin.val_ne_of_ne h.ne, show (i : ℕ) ≠ j + 1 by omega])
      fun i => by simp [w271316, hβ]).le <| (w380618 _ _).2 fun i => (w380618 _ _).1 hx i.castSucc

theorem w635084 (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    v347674 U e = (v347674 U q).v663963 (trunc K q e) := by
  refine le_antisymm (w122697.1 (w432581 hU q e)) fun x hx => (w380618 _ _).2 fun j => ?_
  by_cases h : (j : ℕ) < q
  · simpa [w830422, trunc, Fin.val_inj] using (w380618 _ _).1 hx ⟨j, h⟩
  · simp [top_le_iff.1 (hq ▸ hU (not_lt.1 h))]

private theorem w347062 {n : ℕ} {F : Matrix (Fin n) (Fin n) K} (hF : IsUnit F.det) (A : M.Sub (Fin n)) :
    A.map F = A.v663963 F⁻¹ := w922803 (F.mul_nonsing_inv hF) (F.nonsing_inv_mul hF) A

variable {g : Matrix (Fin 2) (Fin 2) K}

def v272779 (g : Matrix (Fin 2) (Fin 2) K) (U : ℕ → M.Sub Unit) : w889322 M := fun e => (v347674 U e).map (w741098 g e)

theorem w664210 (hg : g.det ≠ 0) (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    v272779 g U e = (v347674 U q).v663963 (w194193 g q e) := by
  dsimp only [v272779]
  rw [w347062 (isUnit_iff_ne_zero.2 (w879700 hg e)), w635084 hU hq e, v915491]; rfl

theorem w516821 (hg : g.det ≠ 0) (α β : K) (e : ℕ) : w271316 α β e * w741098 g e = w741098 g (e + 1) *
    w271316 ((α * g 1 1 - β * g 1 0) / g.det) ((g 0 0 * β - g 0 1 * α) / g.det) e := by
  set a := (α * g 1 1 - β * g 1 0) / g.det
  set b := (g 0 0 * β - g 0 1 * α) / g.det
  have hL : C α * X + C β = w881701 g 0 * C a + w881701 g 1 * C b := by
    obtain ⟨h1, h2⟩ : a * g 0 0 + b * g 1 0 = α ∧ a * g 0 1 + b * g 1 1 = β := by
      constructor <;> (simp only [a, b]; field_simp; rw [Matrix.det_fin_two]; ring)
    rw [← h1, ← h2]
    simp only [w881701, map_add, map_mul]
    ring
  ext i j
  rw [w132857, show w741098 g e = w270753 _ e from rfl, w884667 _ (w710165 g)]
  have hm (k : Fin (e + 1)) : w271316 a b e k j = (if k = j.succ then a else 0) + if k = j.castSucc then b else 0 := by
    simp [w271316, Fin.ext_iff]
  simp only [Matrix.mul_apply, hm, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, w270753, w741098]
  rw [← coeff_mul_C, ← coeff_mul_C, ← coeff_add, Fin.val_succ, Fin.val_castSucc,
    show e + 1 - 1 - (j + 1 : ℕ) = e - 1 - j by omega, show e + 1 - 1 - (j : ℕ) = e - 1 - j + 1 by omega, hL]
  ring_nf

theorem w862293 (hg : g.det ≠ 0) (hU : Monotone U) : (v272779 g U).v813164 := fun α β e => by
  rw [v272779, v272779, v708928, w516821 hg, ← v708928]
  exact v146988 _ (w604967 hU _ _ e)

theorem w074371 (hg : g.det ≠ 0) (hU : Monotone U) {α β : K} (h : g 0 0 * β - g 0 1 * α ≠ 0) (e : ℕ) :
    (v272779 g U (e + 1)).v663963 (w271316 α β e) = v272779 g U e := by
  have hu := fun n => isUnit_iff_ne_zero.2 (w879700 hg n)
  dsimp only [v272779]
  rw [w347062 (hu _), w347062 (hu _), v915491,
    ← Matrix.mul_nonsing_inv_cancel_right _ (w271316 α β e) (hu e), w516821 hg, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul_cancel_left _ _ (hu _), ← v915491, w690701 hU _ (div_ne_zero h hg)]

end w327440
end w904492
end w357961
