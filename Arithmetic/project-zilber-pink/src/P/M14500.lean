module
public import P.M36453

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w711854
open MvPolynomial

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

def v538665 (l : ι) (i : ℕ) (h : i < dep l) : v973332 dep := ⟨(l, i), h⟩

theorem w376960 {u v : v973332 dep} (h₁ : u.1.1 = v.1.1) (h₂ : u.1.2 = v.1.2) : u = v := by
  obtain ⟨⟨a, i⟩, _⟩ := u; obtain ⟨⟨b, j⟩, _⟩ := v
  obtain rfl : a = b := h₁; obtain rfl : i = j := h₂; rfl

theorem w181528 {l : ι} {i : ℕ} (h : i < dep l) :
    (w317477 p dep K l).coeff i = X (v538665 l i h) := by
  unfold w317477; exact dite_eq_left h

theorem w995281 (v : v973332 dep) : (w317477 p dep K v.1.1).coeff v.1.2 = X v := by
  unfold w317477; exact dite_eq_left v.2

variable [Fact p.Prime]

theorem w252844 (v : v973332 dep) :
    w073250 p dep K (X v) =
      (WittVector.map (C : v129527 K dep →+* v129527 (v129527 K dep) dep) (w317477 p dep K v.1.1) +
        w317477 p dep (v129527 K dep) v.1.1).coeff v.1.2 := by
  simp [w073250, ev, w300491.map]

theorem w763967 {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  simp only [TruncatedWittVector.ext_iff, WittVector.coeff_truncate, Fin.forall_iff]

end w357961.w560388.w846893.w711854
