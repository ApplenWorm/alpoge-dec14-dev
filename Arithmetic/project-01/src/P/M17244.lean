import P.M96112

namespace w595962

open Matrix Complex w439130.w611278 MvPolynomial

def w135217 {D ι : Type} (H : Set D) (x : D → ι → ℂ) (f : D → ℂ) : Prop :=
  ∃ q : Polynomial (MvPolynomial ι ℚ), q.Monic ∧ ∀ d ∈ H, q.eval₂ (aeval (x d)).toRingHom (f d) = 0

variable {g : ℕ}

abbrev w312489 (g : ℕ) : Type := Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ)

abbrev w057356 (g M : ℕ) : Type := w935068 g M ⊕ w935068 g M

abbrev w414299 (g : ℕ) : Type := (Bool ⊕ Fin g) ⊕ w574215 g

noncomputable def w457676 (M : ℕ) (P : w312489 g) : w057356 g M → ℂ :=
  Sum.elim (w667951 M P.1) (w304546 M P.1 P.2)

noncomputable def w899672 (M : ℕ) (P : w312489 g) (r : w057356 g M) : w414299 g → ℂ
  | .inl (.inl e) => if e = r.isRight then w457676 M P r else 0
  | .inl (.inr j) => deriv (fun t : ℂ => w457676 M (P.1, P.2 + Pi.single j t) r) 0 / (2 * Real.pi * I)
  | .inr p => deriv (fun t : ℂ => w457676 M (P.1 + t • w629181 p, P.2) r) 0 / (2 * Real.pi * I)

noncomputable def w705281 (M : ℕ) (f : w414299 g → w057356 g M) (P : w312489 g) : ℂ :=
  (of fun s => w899672 M P (f s)).det

noncomputable def w867325 (M : ℕ) (f : Option (Fin g) → w935068 g M) (P : w312489 g) : ℂ :=
  (of fun s t : Option (Fin g) => w899672 M P (.inr (f s)) (.inl (t.elim (.inl true) .inr))).det

def w479332 (M k m : ℕ) (F : w312489 g → ℂ) : Prop :=
  w135217 {d : w312489 g × ℂˣ × ℂˣ | w137641 d.1.1}
    (fun d r => (if r.isRight then d.2.2 else d.2.1 : ℂˣ) * w457676 M d.1 r) fun d => d.2.1 ^ k * d.2.2 ^ m * F d.1

def w705232 (g M : ℕ) : Prop :=
  (∀ f : w414299 g → w057356 g M, w479332 M
    ((Finset.univ.filter fun i => ¬ (f i).isRight).card + 2 * (g + 2)) (Finset.univ.filter fun i => (f i).isRight).card
      (w705281 M f)) ∧
    (∀ f, w479332 M 2 (g + 1) (w867325 (g := g) M f)) ∧
    ∀ f : Frame g M, w135217 {d : Matrix (Fin g) (Fin g) ℂ × ℂˣ | w137641 d.1}
      (fun d b => d.2 * w667951 M d.1 b) fun d => d.2 ^ w277345 g * w593078 M d.1 f

def w465867 : Prop := ∀ g : ℕ, ∃ N : ℕ, 0 < N ∧ ∀ M : ℕ, 0 < M → N ∣ M → w705232 g M

end w595962
