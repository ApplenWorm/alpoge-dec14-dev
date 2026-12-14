module

public import P.M69642
public import P.M28661
public import P.M88585

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 w080701

def w211527 {A : v746865} {k : ℕ} (E : v746865.w494126 A k) (v : Fin k) (a : ℤ) (e : ℕ) : A.M.Sub (Fin e) :=
  v747052.Sub.map (w904492.w741098 (E.g v) e) (w904492.w264436 fun i : Fin e => (E.z v).step ((a : ℝ) - (i : ℝ)))

def w868010 {A : v746865} {k : ℕ} (E : v746865.w494126 A k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : A.M.Sub (Fin e) :=
  ⨅ v, w211527 E v (n * s v) e

structure w827872 {A : v746865} {k : ℕ} (E : v746865.w494126 A k) (s : Fin k → ℕ) (W : ℤ → A.M.Sub Unit) : Prop where
  anti : Antitone W
  word : ∀ j, A.v968609 (W j)
  pos : ∀ v, 1 ≤ s v
  le : ∀ v (j : ℤ), W (j + 1) ≤ (E.z v).step ((j : ℝ) * s v)
  ge : ∀ v (j : ℤ), (E.z v).step ((j : ℝ) * s v) ≤ W (j - 1)

end w883580
