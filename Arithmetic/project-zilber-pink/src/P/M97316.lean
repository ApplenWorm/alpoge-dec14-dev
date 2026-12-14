module
public import P.M04735
public import P.M12605

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w080701.w063112

theorem w815632 {q₀ q' : ℕ} [NeZero q₀] [NeZero q'] {X : w131897 → ZMod q₀} {Y : w131897 → ZMod q'}
    (h : w369767 (v908891 X Y)) (v : ℤ) :
    ∃ g : w328301, w205776 g X = v156606 X (fun o => -v * w136914 Y o) ∧ w205776 g Y = Y := by
  obtain ⟨hX, -, hXY⟩ := w250976.1 h
  obtain ⟨g, hg, w101366⟩ := w707265 hX hXY fun y => Equiv.addRight (((-v * ((y.val : ℕ) : ℤ) : ℤ) : ZMod q₀))
  refine ⟨g, ?_, w101366⟩
  rw [hg]
  funext o
  simp [v156606, w136914]

end w883580
