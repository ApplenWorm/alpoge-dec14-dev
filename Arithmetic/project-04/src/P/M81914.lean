module
public import P.M19136
public import P.M92482
public import P.M69065
public import P.M21537
public import P.M65254

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix Complex

variable {g : ℕ}

open w439130.w056416

abbrev w660187 (g : ℕ) : Type := w285482 (w722280 g)

instance : Algebra ℂ (w660187 g) := w285482.v850816 ℂ (w722280 g)

instance : IsScalarTower ℂ (w722280 g) (w660187 g) := IsScalarTower.of_algebraMap_eq fun _ => rfl

instance : CharZero (w660187 g) := charZero_of_injective_algebraMap (algebraMap ℂ (w660187 g)).injective

def w837711 (g : ℕ) : w034115 g →ₐ[ℂ] w660187 g :=
  (IsScalarTower.toAlgHom ℂ (w722280 g) (w660187 g)).comp (w874333 g)

theorem w116852 : Function.Injective (w837711 g) :=
  (IsFractionRing.injective (w722280 g) (w660187 g)).comp w083756

def w415910 (g : ℕ) : FractionRing (w034115 g) →+* w660187 g :=
  IsFractionRing.lift (g := (w837711 g).toRingHom) w116852

def w907575 (M : ℕ) (c : w935068 g M) : w660187 g :=
  algebraMap (w722280 g) (w660187 g) (w456002 M c)

theorem w558969 (M : ℕ) (c : w935068 g M) : w907575 M c ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (w855218 M c)

def w895158 (j : Fin g) : Derivation ℂ (w660187 g) (w660187 g) :=
  (w618649 (nonZeroDivisors (w722280 g)) (w658798 j)).choose

@[simp]
theorem w831180 (j : Fin g) (F : w722280 g) :
    w895158 j (algebraMap (w722280 g) (w660187 g) F) =
      algebraMap (w722280 g) (w660187 g) (w658798 j F) :=
  (w618649 (nonZeroDivisors (w722280 g)) (w658798 j)).choose_spec F

def w024281 (M : ℕ) (e : w935068 g M) (j : Fin g) : w660187 g :=
  w837711 g (w969531 g * w616038 {j} M e)

def w375369 (g c : ℕ) : w660187 g := c * w837711 g (w969531 g ^ 2)

structure w613031 (g M c : ℕ) (B : Type) [CommRing B] [Algebra B (w660187 g)] where
  injective : Function.Injective (algebraMap B (w660187 g))
  mem_range : ∀ b : B, algebraMap B (w660187 g) b ∈ (w415910 g).range
  w217001 : IsUnit (2 : B)
  root : B
  w023219 : algebraMap B (w660187 g) root = algebraMap ℂ (w660187 g) (w794249 M)
  null : w935068 g M → B
  w332612 : ∀ a, algebraMap B (w660187 g) (null a) = w837711 g (w252331 M a)
  minor : (Fin g → w935068 g M) → B
  w171474 : ∀ E, algebraMap B (w660187 g) (minor E) = c * w837711 g (w829896 M E)
  w161953 : Ideal.span (Set.range minor) = ⊤
  w741979 : ∀ s, Ideal.span (null '' {a | w319653 a s}) = ⊤

end w439130.w611278
