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
  have sum : (fun _ : Unit => v089970 M.W T x i) = ∑ j, T i j • fun _ : Unit => x j := by
    funext u
    simp [w830422]
  rw [sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rcases lt_or_ge (i : ℕ) j with h | h
  · rw [hT i j h, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (hU h ((w380618 _ x).1 hx j))

theorem w432581 (hU : Monotone U) (q e : ℕ) : (v347674 U e).map (trunc K q e) ≤ v347674 U q :=
  w645845 hU fun _ _ h => ite_eq_right h.ne

theorem w604967 (hU : Monotone U) : (v347674 U).v813164 := fun α β e =>
  w645845 hU fun i j h => by simp [w271316, h.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem w690701 (hU : Monotone U) (α : K) {β : K} (hβ : β ≠ 0) (e : ℕ) :
    (v347674 U (e + 1)).v663963 (w271316 α β e) = v347674 U e := by
  refine le_antisymm ?_ (w122697.1 (w604967 hU α β e))
  refine (v698166 _ (w122697.1 (w432581 hU e (e + 1)))).trans_eq ?_
  have entry : ∀ i j : Fin e, (trunc K e (e + 1) * w271316 α β e) i j =
      (if (i : ℕ) = j + 1 then α else 0) + if (i : ℕ) = j then β else 0 := fun i j => by
    simp [w267981, trunc]
  rw [v915491]
  refine w499495 (fun _ _ h => hU h) (fun i j h => ?_) fun i => by simpa [entry] using hβ
  have h' : (i : ℕ) < j := h
  simp [entry, h'.ne, show (i : ℕ) ≠ j + 1 by omega]

theorem w635084 (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    v347674 U e = (v347674 U q).v663963 (trunc K q e) := by
  refine le_antisymm (w122697.1 (w432581 hU q e)) fun x hx => (w380618 _ x).2 fun j => ?_
  rcases lt_or_ge (j : ℕ) q with h | h
  · have coeff : v089970 M.W (trunc K q e) x ⟨j, h⟩ = x j := by simp [w830422, trunc, Fin.val_inj]
    simpa only [coeff] using (w380618 _ _).1 (v205885.1 hx)      ⟨j, h⟩
  · exact hU h (hq.ge (v900321 _))

variable {g : Matrix (Fin 2) (Fin 2) K}

def v272779 (g : Matrix (Fin 2) (Fin 2) K) (U : ℕ → M.Sub Unit) : w889322 M := fun e => (v347674 U e).map (w741098 g e)

theorem w664210 (hg : g.det ≠ 0) (hU : Monotone U) {q : ℕ} (hq : U q = ⊤) (e : ℕ) :
    v272779 g U e = (v347674 U q).v663963 (w194193 g q e) := by
  have unit := (w879700 hg e).isUnit
  rw [v272779, w922803 (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit),
    w635084 hU hq e, v915491, w194193]

theorem w516821 (hg : g.det ≠ 0) (α β : K) (e : ℕ) : w271316 α β e * w741098 g e = w741098 g (e + 1) *
    w271316 ((α * g 1 1 - β * g 1 0) / g.det) ((g 0 0 * β - g 0 1 * α) / g.det) e := by
  rw [w151658.w972376]
  congr 2 <;> field_simp <;> rw [Matrix.det_fin_two] <;> ring

theorem w862293 (hg : g.det ≠ 0) (hU : Monotone U) : (v272779 g U).v813164 := fun α β e => by
  rw [v272779, v272779, v708928, w516821 hg, ← v708928]
  exact v146988 _ (w604967 hU _ _ e)

theorem w074371 (hg : g.det ≠ 0) (hU : Monotone U) {α β : K} (h : g 0 0 * β - g 0 1 * α ≠ 0) (e : ℕ) :
    (v272779 g U (e + 1)).v663963 (w271316 α β e) = v272779 g U e := by
  rw [← w428160 (w879700 hg e) (v663963 _ _), v915491, w516821 hg, ← v915491, v272779,
    w239749 (w879700 hg _), w690701 hU _ (div_ne_zero h hg), v272779]

end w327440
end w904492
end w357961
