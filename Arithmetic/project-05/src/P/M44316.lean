import P.M30620

namespace w595962

open Matrix Complex w439130.w611278 MvPolynomial

variable {g : ℕ}

abbrev w312489 (g : ℕ) : Type := Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)

abbrev w057356 (g M : ℕ) : Type := w935068 g M ⊕ w935068 g M

abbrev w414299 (g : ℕ) : Type := (Bool ⊕ Fin g) ⊕ w574215 g

noncomputable def w457676 (M : ℕ) (P : w312489 g) : w057356 g M → ℂ :=
  Sum.elim (w667951 M P.1) (w304546 M P.1 P.2)

noncomputable def w899672 (M : ℕ) (P : w312489 g) (r : w057356 g M) : w414299 g → ℂ
  | .inl (.inl e) => if e = r.isRight then w457676 M P r else 0
  | .inl (.inr j) =>
    deriv (fun t : ℂ => w457676 M (P.1, P.2 + Pi.single j t) r) 0 / (2 * Real.pi * I)
  | .inr p =>
    deriv (fun t : ℂ => w457676 M (P.1 + t • w629181 p, P.2) r) 0 / (2 * Real.pi * I)

noncomputable def w867325 (M : ℕ) (f : Option (Fin g) →
    w935068 g M) (P : w312489 g) : ℂ :=
  (of fun s t : Option (Fin g) => w899672 M P (.inr (f s)) (.inl (t.elim (.inl true) .inr))).det

end w595962
