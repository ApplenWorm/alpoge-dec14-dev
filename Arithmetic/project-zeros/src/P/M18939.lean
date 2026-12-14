module

public import P.M62443

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

def w614980 (ℓ : ℕ) (m : ℤ) (T : (∀ v, X v) → ℚ) : Prop :=
  ∀ x, padicNorm ℓ (T x) ≤ (ℓ : ℚ) ^ (-m)

def w031738 (F : v412880 P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ (J : ℕ) (t : Fin J → (∀ v, X v) → ℚ) (m : Fin J → ℤ),
    (∀ j, t j ≠ 0 ∧ w614980 ℓ (m j) (t j)) ∧
    T = ∑ j, t j ∧ r = G * Real.log (∑ j, Real.exp ((F.val (w156992 (t j) y) - m j) / G))}

def v510590 (F : v412880 P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ n : ℕ, 0 < n ∧ r = w031738 F ℓ G (w857491 n T) y / n}

structure v955943 (V : Type) where
  m : ℕ
  S : Fin m → Finset V
  n : Fin m → ℕ

def v955943.w401430 (z : v955943 V) : (V → ∀ i, Fin (z.n i + 1)) → ℚ :=
  w127807 (X := fun i _ => Fin (z.n i + 1)) fun i => w472680 (z.S i)

def w816101 (F : v412880 P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ z : v955943 V, r = v510590 F ℓ G (w595371 T z.w401430) y - F.val (w156992 z.w401430 y)}

def w733139 (F : v412880 P) (ℓ : ℕ) (G : ℝ) (y : V → P) : Prop :=
  ∀ z : v955943 V, F.val (w156992 z.w401430 y) ≤ v510590 F ℓ G z.w401430 y

theorem v955943.w989443 (z : v955943 V) : z.w401430 ≠ 0 :=
  w388647 fun _ => w842208 _

theorem v955943.v950772 (z : v955943 V) : Integral z.w401430 :=
  Integral.w127807 fun _ => w376850 _

end w357961.v174784
