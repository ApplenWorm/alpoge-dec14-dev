module
public import P.M59638
public import P.M27767
public import P.M88747
public import P.M68071
public import P.M62551

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L}

theorem w950391.w745794 {u : h.W.M.F} (hu : w950391 h u) : u.v463997 = 0 := by
  obtain ⟨x, hx, rfl⟩ := hu
  exact (h.W.w292090 hx).1

theorem w950391.w252960 {u : h.W.M.F} (hu : w950391 h u) : w521195 u := by
  obtain ⟨x, hx, rfl⟩ := hu
  exact w090610 hx

theorem w950391.smul {u : h.W.M.F} (hu : w950391 h u) (t : ℝ≥0) : w950391 h (t • u) := by
  obtain ⟨x, hx, rfl⟩ := hu
  by_cases ht : t = 0
  · subst ht
    refine ⟨w142571.v665726, ⟨∅, w142571.w413883⟩, ?_⟩
    rw [w903466.v720974]
    exact h.W.w646749
  · refine ⟨x.v563462 t, ?_, h.W.scale t x ht hx⟩
    obtain ⟨I, w930499⟩ := hx
    exact ⟨I, w930499.v563462 (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht))⟩

theorem w690848 {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) : w950391 h (w851296 h.W Z) := by
  exact ⟨_, w437213 w512847, rfl⟩

theorem w242078 (B : w036615) : w950391 h (B.v480196 h.W) := by
  have hg : w663204 B.g.1 := B.g.2
  exact ⟨(w142571.w747705 ⊤ B.I).move B.g.1, (w497121 B.I).move hg, (h.W.w692932 B.g (w497121 B.I)).symm⟩

theorem w950391.v939934 (hI : w595660 h) (p : v921748 L) {u u' : h.W.M.F} (hu : w950391 h u) (hu' : w950391 h u') :
    dist ((h.v485645 p).v885041 u) ((h.v485645 p).v885041 u') = dist u u' := by
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨x', hx', rfl⟩ := hu'
  rw [hI p x x' hx hx', w738729 (h.W.w292090 hx).1, w738729 (h.W.w292090 hx').1]

theorem w950391.w362735 (hI : w595660 h) (p : v921748 L) {u u' : h.W.M.F} (hu : w950391 h u)
    (hu' : w950391 h u') (t : ℝ≥0) :
    dist ((h.v485645 p).v885041 (t • u)) ((h.v485645 p).v885041 (t • u')) = t * dist u u' := by
  rw [(hu.smul t).v939934 hI p (hu'.smul t), w903466.v039638]

end w883580.Field.v690086
