module

public import P.M82434
public import P.M27767
public import P.M88747
public import P.M68071

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w357961.w080701

variable {A : v746865}

theorem w950391.w745794 {u : A.M.F} (h : w950391 A u) : u.v463997 = 0 := by
  obtain ⟨x, hx, rfl⟩ := h
  exact (A.tow058570.w292090 hx).1

theorem w950391.smul {u : A.M.F} (h : w950391 A u) (t : ℝ≥0) : w950391 A (t • u) := by
  obtain ⟨x, hx, rfl⟩ := h
  by_cases ht : t = 0
  · subst ht
    refine ⟨w142571.v665726, ⟨∅, w142571.w413883⟩, ?_⟩
    rw [w903466.v720974]
    exact A.tow058570.w646749
  · refine ⟨x.v563462 t, ?_, A.tow058570.scale t x ht hx⟩
    obtain ⟨I, w930499⟩ := hx
    exact ⟨I, w930499.v563462 (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht))⟩

theorem w690848 {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) : w950391 A (w851296 A.tow058570 Z) := by
  exact ⟨_, w437213 w512847, rfl⟩

theorem w242078 (B : w036615) : w950391 A (B.v480196 A.tow058570) := by
  have hg : w663204 B.g.1 := B.g.2
  exact ⟨(w142571.w747705 ⊤ B.I).move B.g.1, (w497121 B.I).move hg, (A.tow058570.w692932 B.g (w497121 B.I)).symm⟩

theorem w950391.v939934 (hI : w595660 A) (ℓ : Nat.Primes) {u u' : A.M.F} (h : w950391 A u) (h' : w950391 A u') :
    dist ((A.pl ℓ).v885041 u) ((A.pl ℓ).v885041 u') = dist u u' := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨x', hx', rfl⟩ := h'
  rw [hI ℓ x x' hx hx', w738729 (A.tow058570.w292090 hx).1, w738729 (A.tow058570.w292090 hx').1]

theorem w950391.w362735 (hI : w595660 A) (ℓ : Nat.Primes) {u u' : A.M.F} (h : w950391 A u)
    (h' : w950391 A u') (t : ℝ≥0) :
    dist ((A.pl ℓ).v885041 (t • u)) ((A.pl ℓ).v885041 (t • u')) = t * dist u u' := by
  rw [(h.smul t).v939934 hI ℓ (h'.smul t), w903466.v039638]

end w883580
