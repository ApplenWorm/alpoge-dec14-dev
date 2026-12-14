import P.M95527

section

open scoped BigOperators
noncomputable section
namespace w439130.w000119
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.v896959 IsDedekindDomain
open w357961.w560388.w574028 (ex)

section Target
variable {F : Type} [Field F] [NumberField F]

def w009707 {R : Type} [CommRing R] (G : MvPolynomial (Fin 2) R) (a b : R) : R := eval ![a, b] G

def w708932 (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
      (_ : v.intValuation (w009707 G a b) < max (v.intValuation a) (v.intValuation b) ^ q),
    Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ F

end Target

abbrev w667447 (r : ℕ) : Type := Fin 9 ⊕ Fin (r ^ 2 + 1)

namespace w667447
variable {r : ℕ}
abbrev w136368 : w667447 r := .inl 0
abbrev v198511 : w667447 r := .inl 1
abbrev beta : w667447 r := .inl 2
abbrev v537254 : w667447 r := .inl 3
abbrev w073645 : w667447 r := .inl 7
abbrev w214677 : w667447 r := .inl 8
end w667447

def v258190 (s l m : ℕ) : ℕ := 2 * w355979 m * (l + s)
def w798814 (s l m : ℕ) : ℕ := w355979 m * (l - (2 * s + 1))
def w507319 (r s l m : ℕ) : ℕ := w355979 m * ((r - 1) * l - (s + 1) * r)
def w839360 (s l m : ℕ) : ℕ := (m + 1) * v258190 s l m
def w182598 (q m : ℕ) : ℕ := 4 * q * (m + 1)
def w701306 (q s l m : ℕ) : ℕ := w182598 q m * w798814 s l m
def w649541 (q s l m κ : ℕ) : ℕ := w701306 q s l m + κ + 1
def w318563 (d q s l m κ : ℕ) : ℕ → ℕ
  | 0 => w798814 s l m
  | j + 1 => (8 * d) ^ (j + 1) * w649541 q s l m κ
def w191924 (q r : ℕ) (τ : w667447 r → ℝ) : ℝ :=
  max (τ w667447.w136368) (max (τ w667447.v198511) ((r * τ w667447.beta + τ w667447.v537254) / q))
def w911179 (d q r s l m κ : ℕ) (τ : w667447 r → ℝ) : ℕ → ℝ
  | 0 => d * ((w701306 q s l m + v258190 s l m) * w191924 q r τ - w507319 r s l m * τ w667447.beta)
  | j + 1 => (d * (w701306 q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1),
               (w318563 d q s l m κ (i + 1) : ℝ)) *
      w191924 q r τ
def w336478 (d q r s l m κ : ℕ) : ℕ :=
  100 * d * q * r ^ 4 * (w182598 q m + w839360 s l m + w701306 q s l m + w318563 d q s l m κ (d + 1))

section w838412
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

def w699512 (θ : WittVector p K) (e : ℕ) : w300491 p (Fin 2) (v129527 K (w158898 3 (m + 1))) :=
  ![w317477 p (w158898 3 (m + 1)) K 0,
    WittVector.map (C : K →+* v129527 K (w158898 3 (m + 1))) θ * w317477 p (w158898 3 (m + 1)) K 0 +
      w317477 p (w158898 3 (m + 1)) K 1 ^ e * w317477 p (w158898 3 (m + 1)) K 2]

def w579027 (θ : WittVector p K) (e : ℕ) (g : ℝ) : Submodule K (v129527 K (w158898 2 (m + 1))) :=
  ⨅ I : v174850 (w158898 2 (m + 1)), (w755000 p K m (g - (e + m + 1) * v957260 p 1 I)).comap
    ((ev K _ (w699512 p K m θ e)).toLinearMap ∘ₗ D p K I)

def w922033 {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ) :
    Submodule K (v129527 K (w158898 2 (m + 1))) :=
  w271546 p _ K 1 (2 * (T * (l + s))) ⊓
    ⨅ (v : Fin q) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r),
        w579027 p K m (θ v) e (T * ((e - 1) * l - s * e))

def w895243 {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s δ : ℝ) :
    Submodule K (v129527 K (w158898 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ w922033 p K m θ r l T s, ∃ A ∈ w271546 p _ K 1 δ, x = P * A}

end w838412

def w149250 (q s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p]
      (θ : Fin q → WittVector p K) (r : ℕ),
    Function.Injective (fun v => (θ v).coeff 0) → r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      w199037 p _ K h ∈ w895243 p K m θ r l (8 * (m + 1) ^ 2 : ℕ) s δ

def w316428 (q s : ℕ) (w187845 kf : ℕ → ℕ) : Prop := ∀ l, w149250 q s l (w187845 l) (kf l)

end w439130.w000119
