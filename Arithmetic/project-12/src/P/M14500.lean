module
public import P.M36453

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w711854
open MvPolynomial

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

def v538665 (l : ι) (i : ℕ) (h : i < dep l) : v973332 dep := ⟨(l, i), h⟩

theorem w376960 {u v : v973332 dep} (h₁ : u.1.1 = v.1.1) (h₂ : u.1.2 = v.1.2) : u = v :=
  Subtype.ext (Prod.ext h₁ h₂)

theorem w181528 {l : ι} {i : ℕ} (h : i < dep l) : (w317477 p dep K l).coeff i = X (v538665 l i h) := by
  simp only [w317477, WittVector.coeff_mk, h, dite_true]
  rfl

theorem w995281 (v : v973332 dep) : (w317477 p dep K v.1.1).coeff v.1.2 = X v :=
  w181528 v.2

variable [Fact p.Prime]

theorem w252844 (v : v973332 dep) :
    w073250 p dep K (X v) =
      (WittVector.map (C : v129527 K dep →+* v129527 (v129527 K dep) dep) (w317477 p dep K v.1.1) +
        w317477 p dep (v129527 K dep) v.1.1).coeff v.1.2 :=
  aeval_X _ _

theorem w763967 {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2

end w357961.w560388.w846893.w711854
