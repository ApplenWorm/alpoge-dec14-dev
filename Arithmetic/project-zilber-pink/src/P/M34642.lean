module

public import P.M04517

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace w357961.w080701.Top
open w903466
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : w322504.{0} K} {a : w696799 (w921064 p) M}
  {Q : w960669 a}
def v764731 (Q : w960669 a) (B : w467740 p) : M.F := haveI : Nonempty M.F := ⟨0⟩; Classical.epsilon (w745122 Q B)

variable {B B' C : w467740 p} {ξ : M.F} {d : v954643 p}
theorem w597222 (Q : w960669 a) (B : w467740 p) [FiniteDimensional (ZMod p) B] : w745122 Q B (v764731 Q B) :=
  Classical.epsilon_spec (w225766 Q B)

variable (hQ : Q.w518530)
include hQ
theorem w898202 : v764731 Q ⊥ = 0 := (w597222 Q ⊥).v633342 hQ .bot
theorem w868092 [FiniteDimensional (ZMod p) B] (hd : d ∉ B) :
    v764731 Q (v532100 d ⊔ B) = Q.F d ⊞₂ v764731 Q B := by
  exact (w597222 Q _).v633342 hQ ((w597222 Q B).step hd)
theorem w556676 (hd : d ≠ 0) : v764731 Q (v532100 d) = Q.F d := by
  simpa [w898202 hQ] using w868092 hQ (B := ⊥) (by simpa using hd)
theorem w089555 (g : w921064 p) (B : w467740 p) [FiniteDimensional (ZMod p) B] :
    a.w392085 g (v764731 Q B) = v764731 Q (B.map g.1.toLinearMap) := by
  exact ((w597222 Q B).map g).v633342 hQ (w597222 Q _)
theorem w316553 (B : w467740 p) [FiniteDimensional (ZMod p) B] :
    w225675 (v764731 Q B) ^ 2 = v728589 Q * finrank (ZMod p) B := (w597222 Q B).w803044 hQ
theorem w862543 [FiniteDimensional (ZMod p) B] (le : C ≤ B) {t : ℝ}
    (ht : ∀ u ∈ B, u ≠ 0 → t ≤ w530770 ξ (Q.F u)) :
    w530770 ξ (v764731 Q C) - t * finrank (ZMod p) C ≤ w530770 ξ (v764731 Q B) - t * finrank (ZMod p) B := by
  refine w123433 (P := fun D => w530770 ξ (v764731 Q C) - t * finrank (ZMod p) C ≤
    w530770 ξ (v764731 Q D) - t * finrank (ZMod p) D) le le_rfl fun D d w183586 w187344 w577489 ih => ?_
  have := Submodule.finiteDimensional_of_le w183586
  rw [w868092 hQ w577489, w452498 w577489]
  linarith [w828581 ξ (Q.F d) (v764731 Q D), ht d w187344 (w475423 w577489)]
theorem w237552 [FiniteDimensional (ZMod p) B] (le : C ≤ B) :
    w530770 (v764731 Q C) (v764731 Q B) = v728589 Q * finrank (ZMod p) C := by
  have := Submodule.finiteDimensional_of_le le
  have lines := (w597222 Q B).w836883 hQ
  have up := w862543 hQ le lines
  rw [w206583, w316553 hQ, sub_self] at up
  linarith [(w597222 Q C).w713211 fun u hu u0 => lines u (le hu) u0, w044525 (v764731 Q C) (v764731 Q B)]
theorem w834650 [FiniteDimensional (ZMod p) B] [FiniteDimensional (ZMod p) B'] (le : C ≤ B)
    (le' : C ≤ B') : v728589 Q * finrank (ZMod p) C ≤ w530770 (v764731 Q B) (v764731 Q B') := by
  have h := w862543 hQ le' (ξ := v764731 Q B) (t := 0) fun u _ u0 =>
    (w044525 _ _).trans_ge ((w597222 Q B).w792217 u0)
  linarith [w237552 hQ le, w044525 (v764731 Q C) (v764731 Q B)]
theorem w748800 {n n' : M.F} (h : w560912.w880964 n n') (hk : ∀ i, w560912.w746031 n n' (Q.F (e p i)))
    (s : Finset ℕ) : w560912.w746031 n n' (v764731 Q (v724479 p s)) := by
  induction s using Finset.induction_on with
  | empty => rw [w871330, w898202 hQ]; exact (h.w584887 _).2 (w858241 _ _)
  | insert i s hi ih =>
    rw [w586309, w868092 hQ (w272597.not.2 hi)]
    exact (h.w584887 _).2 (w478944.box h ((h.w584887 _).1 (hk i)) ((h.w584887 _).1 ih))
omit hQ in
theorem w406434 {G : v287062 a} (h : Q.w743117 G) (i : ℕ) : G.w628572 0 (Q.F (e p i)) := by
  obtain hi | hi := lt_or_ge i 2
  · interval_cases i; exacts [h.1, h.2]
  let g := w825630 p 1 i
  have ⟨e0, s0⟩ : g.1 (e p 0) = e p 0 ∧ w246182 g (w864331 p 0) = w864331 p 0 := by
    simp [g, w825630, Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega : 0 ≠ i)]
  rw [w246182] at s0
  have e1 : g.1 (e p 1) = e p i := by simp [g, w825630]
  change w560912.w746031 (G.F (e p 0)) (G.H (w864331 p 0)) _
  rw [← e0, ← s0, ← e1, ← G.w062493 g _ (v107074 0), ← G.w985462 g _ (w689043 0),
    ← Q.w062493 g _ (v107074 1)]
  exact (w391645 _ _).2 h.2

end w357961.w080701.Top
