import P.M74285

open scoped NNReal
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466

namespace w340348

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {Q : ℕ} {Δ : Type}

theorem w881351 {Z : w131897 → Δ} {x : Δ → ZMod Q} {a : W.M.F} (l : ℝ≥0) (w512847 : Loc Z) (ha : v050344 Z a)
    {V : w131897 → ℤ} (hV : Loc V) {g : w328301} (hg : w205776 g Z = Z) :
    g • w936722 Z x a l V = w936722 Z x a l (w205776 g V) := by
  have loc : Loc (v156606 (x ∘ Z) V) := (w512847.v908891 hV).w966344 fun ω ω' h => by
    simp only [v908891, v156606, Function.comp, Prod.mk.injEq] at h ⊢
    rw [h.1, h.2]
  rw [w936722, w936722, w622988, w497732, ha g hg, smul_comm, w700113 g loc]
  have move : w205776 g (v156606 (x ∘ Z) V) = v156606 (x ∘ w205776 g Z) (w205776 g V) := rfl
  rw [move, hg]

end w340348

open w340348 in
theorem w261461 : w340348 := by
  intro p _ _ W _ j Q _ Δ l J m Z x a hs
  obtain ⟨E₀, h₀, i₀⟩ := w264918 (ZMod (p ^ j)) hs.loc
  have w179931 : v050344 E₀ (w936722 Z x a l (w136914 E₀)) :=
    (w348128 (w136914 E₀) _).mono fun ω ω' h => by simp only [w136914, h]
  obtain ⟨eqv, -⟩ := w621449 h₀ w179931
  refine ⟨w963006 E₀ (w936722 Z x a l (w136914 E₀)), eqv, fun E hE w680519 => ?_⟩
  obtain ⟨g, hg⟩ := conj' (i₀.1.v908891 i₀.2.1) (w680519.1.v908891 w680519.2.1)
    (w063112.w083852 i₀ w680519 (w063112.w664926 h₀ hE) fun _ => rfl)
  have w269027 : w205776 g E₀ = E := congrArg (Prod.fst ∘ ·) hg
  have w180953 : w205776 g Z = Z := congrArg (Prod.snd ∘ ·) hg
  rw [← w269027, w470654 w179931, w881351 l hs.loc hs.fix (i₀.1.w966344 fun ω ω' h => by simp only [w136914, h]) w180953]
  rfl

end w439130.E.w999802
