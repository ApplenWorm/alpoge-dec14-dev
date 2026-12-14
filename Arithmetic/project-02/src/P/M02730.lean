import P.M27470
import P.M52945

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

theorem w318546 : w274551 := by
  intro sh w845128 co rem ch cm n X _ U V J hU h
  obtain ⟨hV, -, hc⟩ := ch n X U V J hU h
  have w559697 : ∀ B, U.w026923 B → V.w026923 B := fun B ⟨r, W, hW, hB⟩ =>
    ⟨r, W, fun i => h.2.2.2.1 _ (hW i), fun x hx => hB x (w376503 h hx)⟩
  refine ⟨hV, w559697, fun φ hφ => Submodule.span_mono w559697 hφ, fun X' _ π d hπ => ?_⟩
  obtain ⟨hπ', -, -, hm⟩ := hc X' π d hπ
  have r := w905724.w797888 sh co ch cm hU h hπ
  exact ⟨hπ', fun f hf => r.w499379 hf, hm, r.w948958, fun φ hφ => ⟨fun f hf => r.w513243 sh rem hφ hf,
    fun f hf => r.w884202 sh rem hφ hf, r.w967198 sh w845128 rem hφ, r.w070853 sh w845128 rem hφ⟩⟩

end w439130.w705092.v776857
