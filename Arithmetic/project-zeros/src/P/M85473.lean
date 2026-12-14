module

public import P.M95856
public import P.M79399
public import P.M09036

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w951336 {D : Type} [Fintype D] [DecidableEq D] {q q₁ : ℕ} [NeZero q] [NeZero q₁]
    (X : w131897 → w778835 D q) (hX : w369767 X) (M : ℕ) :
    ∃ w220291 : Fin M → w131897 → w778835 D q₁, w369767 fun ω => (X ω, fun k => w220291 k ω) := by
  obtain ⟨E, hE, hind⟩ := w357961.w080701.w264918 (Fin M → w778835 D q₁) hX.1
  exact ⟨fun k ω => E ω k, w357961.w080701.w250976.2 ⟨hX, hE, hind.symm⟩⟩

open Classical

variable (E : w541013 L)

instance w928893 : Nonempty E.S.X := ⟨E.S.v885041 0⟩

def w306712 (u : E.w.W.M.F) : E.S.X := E.S.v885041 (E.A • u)

structure w958371 where
  m : ℕ
  r : ℕ
  q : ℕ
  [hq : NeZero q]
  q₁ : ℕ
  [hq₁ : NeZero q₁]
  M : ℕ
  σ : ℕ → ℝ
  τ : L ≃ₐ[ℚ] L
  i : ℕ
  f : ℕ
  X : w131897 → w778835 E.w.D q
  w220291 : Fin M → w131897 → w778835 E.w.D q₁
  q₁_eq : q₁ = q / E.Υ
  w392930 : 1 ≤ M
  w562341 : 1 ≤ m
  r_le : r ≤ m
  w032480 : (m : ℝ) ≤ E.Z
  m_le_n : m ≤ E.sc.n
  w208730 : Antitone σ
  w364546 : ∀ j, σ j ≤ E.A
  w871329 : ∀ j, r ≤ j → σ j = 0
  w500236 : ∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)
  w638398 : ∀ j, σ j - σ (j + 1) ≤ E.w368455 (E.w646443 - E.m₁)
  w431157 : i + E.m₁ < E.w646443
  w079639 : f ≤ r
  adm : w668408 E.w E.sc m q
  side : E.w450967 m (2 * r) q
  w213170 : (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2)
  w405995 : w369767 fun ω => (X ω, fun k => w220291 k ω)

namespace w958371

attribute [instance] w958371.hq w958371.hq₁

variable {E} (F : E.w958371)

def V : (L ≃ₐ[ℚ] L) × ℕ := E.w889942 (F.τ, F.i)

def y : w354910 L := E.v500975 (w637528 F.τ F.i F.f)

def s : w354910 L := E.v500975 (w637528 F.τ F.i F.f + w637528 F.V.1 F.V.2 F.r)

def w456816 : w354910 L := E.w740982 (E.w807316 F.σ F.r F.V)

def v116123 : w354910 L := E.w740982 (E.w409180 (fun _ => F.σ) F.r)

def c : w354910 L :=
  E.w740982 fun τ' j k => if (τ', j) = F.V then 0 else E.w409180 (fun _ => F.σ) F.r τ' j k

def w362432 : E.w.W.M.F := E.ℛ.w293067 F.y F.q F.X

def w660904 : E.w.W.M.F := w381257 Finset.univ fun k => E.ℛ.w293067 F.y F.q₁ (F.w220291 k)

def Y : E.w.W.M.F := F.w362432 ⊞₂ F.w660904

def p : E.w.W.M.F := E.ℛ.w293067 F.w456816 F.q F.X ⊞₂ w381257 Finset.univ fun k => E.ℛ.w293067 F.s F.q₁ (F.w220291 k)

def w292559 (k : Fin F.M) : E.w.W.M.F := E.ℛ.w293067 F.c F.q (E.w947723 F.X (F.w220291 k))

def C : E.w.W.M.F := w381257 Finset.univ F.w292559

def w145145 : E.w.W.M.F := (F.M : ℝ≥0)⁻¹ • F.C

def v990159 : ℝ := w225675 (E.ℛ.w293067 F.c F.q F.X)

def w136254 : ℝ := F.v990159 ^ 2 * (1 - (F.M : ℝ)⁻¹)

def w890725 (k : Fin F.M) : E.S.X := E.w306712 (F.p ⊞₂ F.w292559 k)

def x' : E.S.X := E.w306712 (F.p ⊞₂ F.w145145)

def w199037 : E.S.X := v349236.w443555.v463997 Finset.univ F.w890725

end w958371

end w920300.w541013

end
