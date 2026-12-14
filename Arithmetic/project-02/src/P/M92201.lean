import P.M47063

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 w357961.w560388.w846893 MvPolynomial NumberField v896959

abbrev w203952 (ι : Type) (s : ℕ) : Type := ι ⊕ Fin s ⊕ Fin s

abbrev w464163 (κ : Type) (s : ℕ) : Type := κ ⊕ Fin s

variable {R : Type} [CommRing R] {ι κ : Type} {s : ℕ}

def w751433 (z : ι → R) (U V : Fin s → R) : w203952 ι s → R := Sum.elim z (Sum.elim U V)

def w170455 (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) : w464163 κ s → MvPolynomial (w203952 ι s) R :=
  Sum.elim (fun i => rename Sum.inl (ρ i))
    fun j => C (m j) * X (Sum.inl (u j)) - X (Sum.inr (Sum.inl j)) * X (Sum.inr (Sum.inr j))

def w903972 (u : ℕ → ι) (s : ℕ) : ℕ → w203952 ι s := fun j =>
  if h : j < s then Sum.inr (Sum.inl ⟨j, h⟩) else Sum.inl (u j)

def w418742 (τ : ι → ℝ) : w203952 ι s → ℝ := Sum.elim (fun l => τ l / 2) fun _ => 1 / 4

def w368313 (k : ℕ) : ℕ := 8 * k ^ 2

def w281795 (F : Type) [Field F] [NumberField F] : ℝ :=
  2 * (Module.finrank ℚ F : ℝ) ^ 2 * Real.exp (w836812 F)

def w961176 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ) : Prop :=
  ∀ w : InfinitePlace F, w281795 F * c ≤ w (x : F) ∧ w (x : F) ≤ 3 * w281795 F * c

def w385978 (K : Type) [CommRing K] (n : ℕ) {ι ι' : Type} (f : ι → ι') :
    v129527 K (fun _ : ι => n) →ₐ[K] v129527 K (fun _ : ι' => n) :=
  rename fun v : v973332 (fun _ : ι => n) => (⟨(f v.1.1, v.1.2), v.2⟩ : v973332 (fun _ : ι' => n))

end w439130.w906888.w735106.v105787
