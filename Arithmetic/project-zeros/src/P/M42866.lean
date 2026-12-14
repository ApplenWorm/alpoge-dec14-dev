module

public import P.M14356
public import P.M67846
public import P.M69196
public import P.M77035
public import P.M79987
public import P.M20949

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w958371

variable {E : w541013 L} (F : E.w958371)

open Classical in
def w819744 : w263970 L := fun τ' j => if j < E.w646443 ∧ E.w889942 (τ', j) = (τ', j) ∧ (τ', j) ≠ F.V then F.r else 0

def w826070 : w263970 L := w637528 F.τ F.i F.f + w637528 F.V.1 F.V.2 F.r

theorem w934726 : F.s = E.v500975 F.w826070 := rfl

def w397086 (i : Option (Fin F.M)) : ℕ := i.elim F.q fun _ => F.q₁

instance w225741 (i : Option (Fin F.M)) : NeZero (F.w397086 i) := by
  cases i with
  | none => exact F.hq
  | some _ => exact F.hq₁

def w110366 : ∀ i : Option (Fin F.M), w131897 → w778835 E.w.D (F.w397086 i)
  | none => F.X
  | some k => F.w220291 k

end w958371

theorem w641658 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371,
    (∀ a ∈ [F.y, F.s, F.w456816, F.v116123, F.c], ∀ q ∈ [F.q, F.q₁, E.top], E.w323743 F.m a q) ∧
      (∀ q ∈ [F.q, F.q₁, E.top], E.v886155 F.m (2 * F.r) q) ∧ F.q * E.Υ ≤ E.top ∧ F.q₁ * E.Υ ≤ E.top :=
  w268495.w893547.w123737

theorem w122085 {E : w541013 L} {m : ℕ} {a : w354910 L} (h : w354910.w662836 E.g m a) {t : ℝ≥0} (ht : t ≤ 1) :
    w354910.w662836 E.g m (t • a) :=
  w268495.w893547.w436784 h ht

theorem w180326 {E : w541013 L} (F : E.w958371) :
    w369767 F.X ∧ E.w295295 F.w220291 ∧ (∀ k, w369767 (E.w947723 F.X (F.w220291 k))) ∧ E.w295295 F.w110366 :=
  w268495.w996023.w618386 F

theorem w349815 {E : w541013 L} (F : E.w958371) :
    (∀ τ j μ, F.y τ j μ ≤ F.s τ j μ) ∧ (∀ τ j μ, F.w456816 τ j μ ≤ F.s τ j μ) ∧ F.v116123 = F.w456816 + F.c :=
  w268495.w147311.order F

theorem w269304 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371,
    (∀ τ j μ, F.c τ j μ ≤ E.v500975 F.w819744 τ j μ) ∧ E.w431501 F.w826070 F.w819744 ∧
      (∀ V, E.w454603 F.w826070 V ≤ 2 * F.r) ∧ (∀ V, E.w454603 F.w819744 V ≤ 2 * F.r) ∧
      ((E.v333875 F.w826070 + E.v333875 F.w819744 : ℕ) : ℝ) ≤ E.Z ^ 3 ∧ (∀ τ j, F.w826070 τ j ≤ F.m) ∧
      ∀ τ j, F.w819744 τ j ≤ F.m :=
  w268495.w006843.v776834

theorem w669632 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, ∀ j, w225675 (F.w292559 j) = F.v990159 :=
  w268495.w996023.w642351

theorem w222355 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 → E.v970510 (F.w351293 w) ∧ (F.w351293 w).v463997 = 0 ∧ w225675 (F.w351293 w) ≤ E.Z ^ (κ + 1) :=
  w268495.w772410.w364621

theorem w230596 (hH : v690086.w416668 L) : ∀ k' : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371,
    E.w328791 F.m (2 * F.r) (E.Z ^ k')⁻¹ F.c ∧ E.w328791 F.m (2 * F.r) (E.Z ^ k')⁻¹ F.y :=
  w268495.w006843.v377247 hH

end w920300.w541013

end
