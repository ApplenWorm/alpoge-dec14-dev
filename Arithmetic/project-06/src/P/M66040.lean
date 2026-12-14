module
public import P.M95527

@[expose] public section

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

def w706379 (d q : ℕ) (δ A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 2) (𝓞 F), G.IsHomogeneous q → Squarefree (map (algebraMap (𝓞 F) F) G) →
    ∀ B : ℝ, (∀ i, w168457 (G.coeff i) ≤ B) → ∀ a b : 𝓞 F, b ≠ 0 → w009707 G a b ≠ 0 →
      A * (w627752 F + B) ≤ w351061.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * w351061.ht ((a : F) / b) ≤ w708932 q G a b

abbrev w667447 (r : ℕ) : Type := Fin 9 ⊕ Fin (r ^ 2 + 1)

namespace w667447
variable {r : ℕ}
abbrev w136368 : w667447 r := .inl 0
abbrev v198511 : w667447 r := .inl 1
abbrev beta : w667447 r := .inl 2
abbrev v537254 : w667447 r := .inl 3
abbrev zeta : w667447 r := .inl 4
abbrev w433116 : w667447 r := .inl 5
abbrev lead : w667447 r := .inl 6
abbrev w073645 : w667447 r := .inl 7
abbrev w214677 : w667447 r := .inl 8
abbrev v804236 (j : Fin (r ^ 2 + 1)) : w667447 r := .inr j
end w667447

section Relations
variable (R : Type) [CommRing R] (r : ℕ)

def w011551 (G : MvPolynomial (Fin 2) R) : MvPolynomial (w667447 r) R := aeval ![X w667447.w136368, X w667447.v198511] G

def w737894 : MvPolynomial (w667447 r) R := ∏ j, X (w667447.v804236 j) ^ ex r j

def w314870 : MvPolynomial (w667447 r) R := ∏ j, X (w667447.v804236 j) ^ (ex r j - 1)

def v748800 (K' : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) : Fin 5 → MvPolynomial (w667447 r) R :=
  ![C s₀ ^ r * w011551 R r G - X w667447.beta ^ r * X w667447.v537254,
    C n₀ * w011551 R r G - w737894 R r * X w667447.w433116,
    X w667447.zeta * X w667447.beta - C s₀,
    X w667447.lead - X w667447.w136368 ^ K' * w314870 R r,
    X w667447.w073645 * X w667447.w136368 + X w667447.w214677 * X w667447.v198511 - C M]

end Relations

def v485645 (r : ℕ) : ℕ → w667447 r
  | 0 => w667447.lead
  | _ + 1 => w667447.w136368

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
  | j + 1 => (d * (w701306 q s l m + κ) + (d - 1) * ∑ i ∈ Finset.range (j + 1), (w318563 d q s l m κ (i + 1) : ℝ)) *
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

def w922033 {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ) : Submodule K (v129527 K (w158898 2 (m + 1))) :=
  w271546 p _ K 1 (2 * (T * (l + s))) ⊓
    ⨅ (v : Fin q) (e : ℕ) (_ : 1 ≤ e) (_ : e ≤ r), w579027 p K m (θ v) e (T * ((e - 1) * l - s * e))

def w895243 {q : ℕ} (θ : Fin q → WittVector p K) (r : ℕ) (l T s δ : ℝ) : Submodule K (v129527 K (w158898 2 (m + 1))) :=
  Submodule.span K {x | ∃ P ∈ w922033 p K m θ r l T s, ∃ A ∈ w271546 p _ K 1 δ, x = P * A}

end w838412

def w149250 (q s l m κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] [CharP K p] (θ : Fin q → WittVector p K) (r : ℕ),
    Function.Injective (fun v => (θ v).coeff 0) → r < p → κ < p →
    ∃ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      w199037 p _ K h ∈ w895243 p K m θ r l (8 * (m + 1) ^ 2 : ℕ) s δ

def w316428 (q s : ℕ) (w187845 kf : ℕ → ℕ) : Prop := ∀ l, w149250 q s l (w187845 l) (kf l)

section w836271
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

abbrev w025609 : w667447 r × Fin d → ℕ := fun _ => m + 1

def w247660 (ρ : Fin d → Fin 5 → MvPolynomial (w667447 r) (WittVector p K)) :
    w300491 p (Fin 5 × Fin d) (v129527 K (w025609 d r m)) :=
  fun x => eval₂ (WittVector.map (C : K →+* v129527 K (w025609 d r m))) (fun y => w317477 p (w025609 d r m) K (y, x.2)) (ρ x.2 x.1)

def w839517 (k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (w667447 r) (WittVector p K)) (τ : w667447 r → ℝ)
    (γ : ℕ → ℝ) (g : ℕ → ℕ) : ℕ → Submodule K (v129527 K (w025609 d r m)) :=
  null (κ := Fin 5 × Fin d) (φ := Unit) p K (m + 1) k (w247660 p K d r m ρ) (fun x => τ x.1) γ
    fun j _ => (∏ i, w199037 p (w025609 d r m) K (X (v485645 r j, i))) ^ g j

end w836271

structure w541013 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d q : ℕ) where
  lead : Fin d → WittVector p K
  root : Fin d → Fin q → WittVector p K
  w417306 : Fin d → Fin 3 → WittVector p K
  w952275 : ∀ i, IsUnit (lead i)
  w618876 : ∀ i, Function.Injective fun v => (root i v).coeff 0
  w528475 : ∀ i c, IsUnit (w417306 i c)

def w541013.v489398 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d q : ℕ} (L : w541013 p K d q) (i : Fin d) :
    MvPolynomial (Fin 2) (WittVector p K) :=
  C (L.lead i) * ∏ v, (X 1 - C (L.root i v) * X 0)

def w541013.v064536 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d q : ℕ} (L : w541013 p K d q) (r K' : ℕ)
    (i : Fin d) : Fin 5 → MvPolynomial (w667447 r) (WittVector p K) :=
  v748800 (WittVector p K) r K' (L.v489398 i) (L.w417306 i 0) (L.w417306 i 1) (L.w417306 i 2)

end w439130.w000119
