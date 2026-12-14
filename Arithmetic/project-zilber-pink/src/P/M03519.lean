import P.M61594
import P.M65086
import P.M96860

set_option autoImplicit false
noncomputable section
namespace w581521.w323815
open Matrix w581521.w933418

def w189009 (Q : ∀ (_ : ℕ) {m : ℕ} {R : Type} [CommRing R], (Fin m → Derivation ℤ R R) → Prop) : Prop :=
  ∀ (p m : ℕ) (R : Type) [CommRing R] (t : Fin m → R) (d : Fin m → Derivation ℤ R R), p.Prime → w568236.w682062 p t →
    (∀ i j, d i (t j) = if i = j then 1 else 0) → Q p d
def w691218 : Prop := w189009 fun p m R _ d => ∀ t : Fin m → R, IsUnit (of fun i j => d i (t j)).det → w568236.w862183 p t ∧
  ∀ (V : Type) [CommRing V] [IsLocalRing V] (x x' : R →+* V), IsHausdorff (Ideal.span {(p : V)}) V →
    (∀ f, ¬ IsUnit (x' f - x f)) → (∀ j, x' (t j) = x (t j)) → x' = x
def w804930 : Prop := w189009 fun p m R _ d => ∀ (r : ℕ) (f : Fin r → R) (h : (R ⧸ Ideal.span {(p : R)})ˣ),
  h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) →
  (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale →
    ∃ J : Fin m → Fin r, ¬ (p : R) ∣ (of fun i j => d i (f (J j))).det
def w976962 : Prop := w476069.v783589 fun H c _ => ∀ (R k k' : Type) [CommRing R] [IsDomain R] [Field k] [Field k'] (x : R →+* k) (x' : R →+* k')
  (g : w427199 _ R), IsUnit (c.factorial : R) → Lie.v298013 H.L g → g.map x ∈ w476069.G H ⊤ ⊤ → g.map x' ∈ w476069.G H ⊤ ⊤

def w934137 (D : w063846) (α : w427199 D.n ℚ) : Prop := ∀ a, (∀ y ∈ D.X, w234091.w776185 D y a) → α *ᵥ a = a
def w837439 : Prop := ∀ (D : w063846) (_ : D.v410370), (∀ γ ∈ D.w499190 3, w934137 D (w277309 γ.1)) ∧ ∀ s y E d d' α β, Frame s y E → w940399 D D d α → w940399 D D d' β →
  w934137 D α → w934137 D β → E * v083616 α = E * v083616 β → α = β
def w508836 : Prop := ∀ (D : w063846) (C : D.v410370) p (v : v921748 p) α, ∀ y ∈ D.X, ∀ γ ∈ D.w499190 3, w933418.w196953 v C α (v089970 γ y) → w933418.w196953 v C (α * w277309 γ.1) y
def w943397 : Prop := ∀ (D : w063846) (C : D.v410370) p (v : v921748 p) r m c 𝔱 δ σ u, p.Prime → 3 < p → v265048 v C r m c 𝔱 δ → w940399 D D p δ → v.w612089 σ →
  v159054 δ c = c → C.w180751 σ c c u → w934137 D δ ∧ ∀ d α, Nat.Coprime d p → w940399 D D d α → ∃ α' β u', w940399 D D d α' ∧ C.w180751 σ (v159054 α c) (v159054 α' c) u' ∧
    w502244 u u' α α' ∧ β * α = α' * δ ∧ β ∈ w572068.v549765 D p 3 δ ∧ w934137 D β
def w836032 : Prop := ∀ D c 𝔱, w524132 D c 𝔱 → ∃ (d : ℕ) (δ₀ : w427199 D.n ℚ), w940399 D D d δ₀ ∧ v159054 δ₀ c = c ∧ ∀ p (v : v921748 p) m δ, p.Prime → ¬ p ∣ d →
  v261831 v 𝔱 m (Complex.I • v337716 c) δ → v159054 δ c = c ∧ ∀ (s : v088177) E (k : w427199 s.N v.V), Frame s c E → E * v083616 δ₀ = k.map (↑) * E →
    ∃ g : w427199 s.N v.V, (p : ℂ) • (E * v083616 δ) = (diagonal (fun a => (p : v.V) ^ (2 - s.w a : ℕ)) * g).map (↑) * E
def w715576 : Prop := ∀ (D : w063846) (C : D.v410370) p (v : v921748 p) r m c σ, w403576 v → v.w612089 σ → σ (C.ζ 3) = C.ζ 3 → v527894 v C r m c ⊤ →
  ∀ k h, h.IsHomogeneous k → (∃ y, w265173 v C h y) → ∃ (k' : ℕ) (h' : MvPolynomial _ ℤ), h'.IsHomogeneous k' ∧
    (∃ y, w265173 v C (h'.map (Int.castRingHom _)) y) ∧ ∀ y, w265173 v C (h'.map (Int.castRingHom _)) y → w265173 v C h y
def w226838 : Prop := ∀ (D : w063846) (s : v088177) l (H : w692049.w555103 s.N l) (p j : ℕ) β y E, s.L = H.L → w476069.Std H → p.Prime → 3 < p →
  w940399 D D (p ^ j) β → Eqv p 3 β 1 → Frame s y E → ∃ g ∈ w476069.G H ⊤ (⊤ : Subring ℂ), E * v083616 β = g * E
def w206303 : Prop := w568236.w820100 → w568236.w745613 → w568236.w880304 → w568236.w809085 → w568236.w283504 → v169275.w256031 → w243304.w363655 → w691218 → w804930 → w976962 → w837439 → w508836 → w943397 →
  w836032 → w715576 → w226838 → ∀ S, w464112.w364640 S

end w581521.w323815
