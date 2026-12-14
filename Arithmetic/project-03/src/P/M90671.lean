module
public import P.M03981
public import P.M13879

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w357961 w357961.w560388.w846893

section w988133

variable (𝒞 : Cone) (d₀ d' : ℕ)

abbrev w804793 := Unit ⊕ Fin d₀ ⊕ Fin d' ⊕ Fin d' ⊕ (𝒞.θ × Fin d₀) ⊕ (𝒞.η × Fin d') ⊕ Fin d' ⊕
  (𝒞.Φ × Fin d')

abbrev w697648 := Unit ⊕ Fin d' ⊕ Fin d' ⊕ Fin d₀

abbrev w121505 := (Bool × w804793 𝒞 d₀ d') ⊕ w697648 d₀ d' ⊕ Fin 6

end w988133

namespace w121505

variable {𝒞 : Cone} {d₀ d' : ℕ}

def den (c : Bool) : w121505 𝒞 d₀ d' := Sum.inl (c, Sum.inl ())
def w754674 (c : Bool) (k : Fin d₀) : w121505 𝒞 d₀ d' := Sum.inl (c, Sum.inr (Sum.inl k))
def w572915 (c : Bool) (k : Fin d') : w121505 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inl k)))
def w155841 (c : Bool) (k : Fin d') : w121505 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inl k))))
def w581720 (c : Bool) (a : 𝒞.θ) (k : Fin d₀) : w121505 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (a, k))))))
def w744859 (c : Bool) (j : 𝒞.η) (k : Fin d') : w121505 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, k)))))))
def w727109 (c : Bool) (k : Fin d') : w121505 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))))
def w723223 (c : Bool) (f : 𝒞.Φ) (k : Fin d') : w121505 𝒞 d₀ d' :=
  Sum.inl (c, Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (f, k))))))))
def w197796 : w121505 𝒞 d₀ d' := Sum.inr (Sum.inl (Sum.inl ()))
def w023420 (k : Fin d') : w121505 𝒞 d₀ d' := Sum.inr (Sum.inl (Sum.inr (Sum.inl k)))
def w650091 (k : Fin d') : w121505 𝒞 d₀ d' :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inl k))))
def w753380 (k : Fin d₀) : w121505 𝒞 d₀ d' :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr (Sum.inr k))))
def v485645 (i : Fin 6) : w121505 𝒞 d₀ d' := Sum.inr (Sum.inr i)

def w761997 (c : Bool) : w121505 𝒞 d₀ d' → Prop
  | Sum.inl (c', Sum.inr _) => c' = c
  | _ => False

def v232321 (c : Bool) : w121505 𝒞 d₀ d' → Prop
  | Sum.inl (c', _) => c' = c
  | _ => False

def w376566 : w121505 𝒞 d₀ d' → Prop
  | Sum.inr (Sum.inl (Sum.inr _)) => True
  | _ => False

instance (c : Bool) : DecidablePred (w761997 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) := by
  intro t; rcases t with ⟨c', _ | _⟩ | _ <;> simp [w761997] <;> infer_instance
instance (c : Bool) : DecidablePred (v232321 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c) := by
  intro t; rcases t with ⟨c', _⟩ | _ <;> simp [v232321] <;> infer_instance
instance : DecidablePred (w376566 (𝒞 := 𝒞) (d₀ := d₀) (d' := d')) := by
  intro t; rcases t with _ | (_ | _) | _ <;> simp [w376566] <;> infer_instance

end w121505

section w073423

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

def w986185 (m : ι →₀ ℕ) : ℕ := m.sum fun i k => if T i then k else 0

def w506967 (n : ι) (E : MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  ∑ m ∈ E.support, monomial (m + Finsupp.single n (E.support.sup (w986185 T) -
    w986185 T m)) (E.coeff m)

def w784842 (n : ι) (D : ℕ) (E : MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  ∑ m ∈ E.support, monomial (m + Finsupp.single n (D - w986185 T m)) (E.coeff m)

end w073423

section System

variable (𝒞 : Cone) (d₀ d' : ℕ)

open w121505

abbrev w433030 := MvPolynomial (w121505 𝒞 d₀ d') ℤ

def Cone.w526785 : Finset (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :=
  Classical.choose (IsNoetherian.noetherian 𝒞.I)

variable {𝒞 d₀ d'}

def w335294 (c : Bool) : Polynomial (w433030 𝒞 d₀ d') :=
  Polynomial.X ^ d₀ + ∑ k : Fin d₀, Polynomial.C (X (w754674 c k)) * Polynomial.X ^ (k : ℕ)

def w026991 (c : Bool) : Polynomial (w433030 𝒞 d₀ d') :=
  Polynomial.X ^ d' + ∑ k : Fin d', Polynomial.C (X (w572915 c k)) * Polynomial.X ^ (k : ℕ)

def w591450 (v : Fin d' → w433030 𝒞 d₀ d') : Polynomial (w433030 𝒞 d₀ d') :=
  ∑ k : Fin d', Polynomial.C (v k) * Polynomial.X ^ (k : ℕ)

def w114471 (c : Bool) : Polynomial (w433030 𝒞 d₀ d') :=
  w591450 fun k => X (w155841 c k)

def w130527 (c : Bool) (v : Fin d₀ → w433030 𝒞 d₀ d') : Polynomial (w433030 𝒞 d₀ d') :=
  ∑ k : Fin d₀, Polynomial.C (v k) * w114471 c ^ (k : ℕ)

def w650741 (c : Bool) : 𝒞.θ ⊕ 𝒞.η → Polynomial (w433030 𝒞 d₀ d') :=
  Sum.elim (fun a => w130527 c fun k => X (w581720 c a k))
    fun j => w591450 fun k => X (w744859 c j k)

def w132028 (c : Bool) : Polynomial (w433030 𝒞 d₀ d') :=
  w591450 fun k => X (w727109 c k)

def w252135 (c : Bool) (f : 𝒞.Φ) : Polynomial (w433030 𝒞 d₀ d') :=
  w591450 fun k => X (w723223 c f k)

def w037892 : Polynomial (w433030 𝒞 d₀ d') := w591450 fun k => X (w023420 k)

def w836129 : Polynomial (w433030 𝒞 d₀ d') := w591450 fun k => X (w650091 k)

def w357239 : Polynomial (w433030 𝒞 d₀ d') := w130527 true fun k => X (w753380 k)

def w208096 (c : Bool) (h : Polynomial (w433030 𝒞 d₀ d')) : Fin d' → w433030 𝒞 d₀ d' :=
  w167703 (w026991 c) d' h

def w146543 (E : w433030 𝒞 d₀ d') : w433030 𝒞 d₀ d' :=
  w506967 (w761997 true) (den true)
    (w506967 (w761997 false) (den false) (w506967 w376566 w197796 E))

variable (𝒞 d₀ d')

abbrev v102691 := Fin d' ⊕ ({G // G ∈ 𝒞.w526785} × Fin d') ⊕ Fin d'

abbrev w156223 := Fin d' ⊕ Fin d' ⊕ ((𝒞.θ ⊕ 𝒞.η) × Fin d')

abbrev w189180 := (Bool × v102691 𝒞 d') ⊕ w156223 𝒞 d' ⊕ Fin 3

variable {𝒞 d₀ d'}

def w026056 (g : ℕ) (c : Bool) : v102691 𝒞 d' → w433030 𝒞 d₀ d'
  | Sum.inl k => w208096 c ((w335294 c).comp (w114471 c)) k
  | Sum.inr (Sum.inl (G, k)) => w208096 c (aeval (w650741 c) G.1) k
  | Sum.inr (Sum.inr k) => w208096 c
      (∑ f, w252135 c f * aeval (w650741 c) (𝒞.W f) ^ g - w132028 c ^ g) k

def w897279 : w156223 𝒞 d' → w433030 𝒞 d₀ d'
  | Sum.inl k => w208096 true ((w026991 false).comp w037892) k
  | Sum.inr (Sum.inl k) => w208096 true (w836129.comp w037892 - Polynomial.X) k
  | Sum.inr (Sum.inr (v, k)) => w208096 true
      ((w650741 false v).comp w037892 - w357239 ^ 𝒞.v668546 v * w650741 true v) k

def w897317 (g a : ℕ) (c : Bool) : w433030 𝒞 d₀ d' :=
  w880696 (w026991 c) d'
    (((Polynomial.derivative (w335294 c)).comp (w114471 c) * w132028 c) ^ (g * a))

def w316890 : w433030 𝒞 d₀ d' := w880696 (w026991 true) d' w357239

def w546809 (g e a : ℕ) : ℤ := a * ((e : ℤ) - g * 𝒞.k₁) + 1

def w554088 {ι : Type} (T : ι → Prop) [DecidablePred T] (E : MvPolynomial ι ℤ) : ℕ :=
  E.support.sup (w986185 T)

def w533594 (E E' : w433030 𝒞 d₀ d') : w433030 𝒞 d₀ d' :=
  w784842 w376566 w197796
    (max (w554088 w376566 E) (w554088 w376566 E'))
    (w784842 (w761997 false) (den false)
      (max (w554088 (w761997 false) E) (w554088 (w761997 false) E'))
      (w784842 (w761997 true) (den true)
        (max (w554088 (w761997 true) E) (w554088 (w761997 true) E'))
        E))

def w199404 (g e a a' : ℕ) : w433030 𝒞 d₀ d' :=
  X (den true) ^ a' * w897317 g a true * w316890 ^ (-(w546809 (𝒞 := 𝒞) g e a)).toNat

def w035197 (g e a a' : ℕ) : w433030 𝒞 d₀ d' :=
  X (den false) ^ a' * w897317 g a false * w316890 ^ (w546809 (𝒞 := 𝒞) g e a).toNat

def w332275 (g e a a' : ℕ) : Fin 3 → w433030 𝒞 d₀ d'
  | 0 => X (v485645 0) * w533594 (w035197 g e a a') (w199404 g e a a') -
      X (v485645 1) * w533594 (w199404 g e a a') (w035197 g e a a')
  | 1 => X (v485645 0) - X (v485645 2) * X (v485645 3)
  | 2 => X (v485645 4) * X (v485645 1) + X (v485645 5) * X (v485645 2) - 1

def w198722 (g e a a' : ℕ) : w189180 𝒞 d' → w433030 𝒞 d₀ d'
  | Sum.inl (c, i) => w146543 (w026056 g c i)
  | Sum.inr (Sum.inl i) => w146543 (w897279 i)
  | Sum.inr (Sum.inr i) => w332275 g e a a' i

def w641284 (a₀ : 𝒞.θ) (α : 𝒞.A) : w433030 𝒞 d₀ d' :=
  X (den true) * X (den false) * X w197796 *
    (∏ c : Bool, w146543 (w880696 (w026991 c) d' (Polynomial.derivative (w026991 c))) *
      w146543 (w880696 (w026991 c) d' ((Polynomial.derivative (w335294 c)).comp
        (w114471 c))) *
      w146543 (w880696 (w026991 c) d' (w132028 c))) *
    w146543 (w880696 (w026991 true) d' (w650741 true (Sum.inl a₀))) *
    w146543 (w880696 (w026991 true) d' (aeval (w650741 true) (𝒞.Δ α))) *
    w146543 w316890

end System

section w741843

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

open w121505

def w923613 (x : w300491 p (w121505 𝒞 d₀ d') S) (t : w121505 𝒞 d₀ d') : WittVector p S :=
  if w761997 true t then x t * Ring.inverse (x (den true))
  else if w761997 false t then x t * Ring.inverse (x (den false))
  else if w376566 t then x t * Ring.inverse (x w197796) else x t

def w335304 (x : w300491 p (w121505 𝒞 d₀ d') S) : w433030 𝒞 d₀ d' →+* WittVector p S :=
  eval₂Hom (Int.castRingHom _) (w923613 x)

def w322904 (c : Bool) (x : w300491 p (w121505 𝒞 d₀ d') S) (ρ : WittVector p S) :
    w300491 p (𝒞.θ ⊕ 𝒞.η) S :=
  fun v => ((w650741 c v).map (w335304 x)).eval ρ

variable [Algebra (w080701.w702044 p) S]

def w521261 (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool) (P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth)
    (x : w300491 p (w121505 𝒞 d₀ d') S) (ρ : WittVector p S) : S :=
  (((Polynomial.derivative (w335294 c)).map (w335304 x)).eval
      (((w114471 c).map (w335304 x)).eval ρ)).coeff 0 ^ (p * g * a) *
    (∑ f, ((((w252135 c f).map (w335304 x)).eval ρ).coeff 0) ^ p *
      ev (w080701.w702044 p) 𝒞.depth (w322904 c x ρ) (P f)) ^ a *
    ((w322904 c x ρ (Sum.inl a₀)).coeff 0) ^ (p - a * b)

end w741843

section w836271

variable {𝒞 : Cone} {d₀ d' : ℕ}

open w121505

abbrev w651953 (𝒞 : Cone) (d₀ d' : ℕ) : w121505 𝒞 d₀ d' → ℕ := fun _ => 2

def Cone.w103428 (𝒞 : Cone) (p : ℕ) [Fact p.Prime] (g e b : ℕ)
    (P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth) : Prop :=
  (∀ f, (P f).IsWeightedHomogeneous (fun v => 𝒞.v668546 v.1.1 * p ^ v.1.2) (p * e + b) ∧
    (P f).totalDegree ≤ p * (e + 1) ∧ weightedTotalDegree (fun v => v.1.2) (P f) ≤ g) ∧
  ∀ (S : Type) [CommRing S] [Algebra (w080701.w702044 p) S] (y : w300491 p (𝒞.θ ⊕ 𝒞.η) S),
    𝒞.w884527 y →
    (∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (w080701.w702044 p) _ y (P f) =
      (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (w080701.w702044 p) _ y (P f')) ∧
    ∀ f (t : WittVector p S), t.coeff 0 = 1 →
      ev (w080701.w702044 p) _ (fun l => t ^ 𝒞.v668546 l * y l) (P f) = ev (w080701.w702044 p) _ y (P f)

def w972122 (p : ℕ) [Fact p.Prime] (g a b a' : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth) (R : v129527 (w080701.w702044 p) (w651953 𝒞 d₀ d')) :
    Prop :=
  R ∈ w271546 p _ _ 1 a' ∧ (∀ v ∈ R.vars, v232321 c v.1.1) ∧
  ∀ (S : Type) [Field S] [Algebra (w080701.w702044 p) S] (x : w300491 p (w121505 𝒞 d₀ d') S)
    (ρ : Fin d' → WittVector p S),
    (∀ i, aeval x (w146543 (w026056 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0) →
    IsUnit ((x (den c)).coeff 0) →
    (w026991 c).map (w335304 x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
    ev (w080701.w702044 p) _ x R =
      ((x (den c)).coeff 0) ^ (p * a') * ∏ σ, w521261 g a b a₀ c P x (ρ σ)

def w485488 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a : ℕ) (a₀ : 𝒞.θ), ∃ a' p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    a * b ≤ p → ∀ P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth, 𝒞.w103428 p g e b P →
      ∀ c : Bool, ∃ R, w972122 (d₀ := d₀) (d' := d') p g a b a' a₀ c P R

def w372153 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → a * b ≤ p →
    ∀ (P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth), 𝒞.w103428 p g e b P →
    ∀ R R' : v129527 (w080701.w702044 p) (w651953 𝒞 d₀ d'),
      w972122 p g a b a' a₀ true P R → w972122 p g a b a' a₀ false P R' →
      ∀ (S : Type) [Field S] [Algebra (w080701.w702044 p) S] (x : w300491 p (w121505 𝒞 d₀ d') S),
        (∀ i, aeval x (w198722 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
        IsUnit ((aeval x (w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        ev (w080701.w702044 p) _ x (w199037 p _ _ (X (v485645 1)) * R) =
          ev (w080701.w702044 p) _ x (w199037 p _ _ (X (v485645 0)) * R')

def w126689 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e b a a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → a * b ≤ p →
    ∀ (P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth), 𝒞.w103428 p g e b P →
    ∀ R : v129527 (w080701.w702044 p) (w651953 𝒞 d₀ d'), w972122 p g a b a' a₀ true P R →
    ∀ (x : w300491 p (w121505 𝒞 d₀ d') (w080701.w702044 p)) (ρ : Fin d' → WittVector p (w080701.w702044 p)),
      (∀ i, aeval x (w198722 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
      IsUnit ((aeval x (w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
      (w026991 true).map (w335304 x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
      (∀ σ, ∃ f, ev (w080701.w702044 p) _ (w322904 true x (ρ σ)) (P f) ≠ 0) →
      ev (w080701.w702044 p) _ x R ≠ 0

end w836271

section Splitting

open w121505

def w029791 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) (c : Bool) (p : ℕ) [Fact p.Prime] (S : Type)
    [Field S] [IsAlgClosed S] [Algebra (w080701.w702044 p) S] (x : w300491 p (w121505 𝒞 d₀ d') S),
    IsUnit ((aeval x (w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
    ∃ ρ : Fin d' → WittVector p S,
      (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (w335304 x) =
        ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) ∧
      Function.Injective (fun σ => (ρ σ).coeff 0) ∧
      ∀ h : Polynomial (WittVector p S),
        w880696 ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (w335304 x)) d' h =
          ∏ σ, h.eval (ρ σ)

def w062739 : Prop := w946053 → w029791

end Splitting

section w263952

open w121505 NumberField Height Module

def w402889 : Prop :=
  ∀ d : ℕ, ∃ C : ℝ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∀ θ : L, IntermediateField.adjoin ℚ {θ} = ⊤ →
      (∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ C * (logHeight ![(1 : L), θ] + 1)) ∧
      ∀ α : L, ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * θ ^ (k : ℕ) ∧
        ∀ k, logHeight ![(1 : ℚ), c k] ≤
          C * (logHeight ![(1 : L), θ] + logHeight ![(1 : L), α] + 1)

def w904445 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g : ℕ) (α : 𝒞.A) (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S]
    [Algebra (w080701.w702044 p) S] (x : w300491 p (w121505 𝒞 d₀ d') S) (ρ : WittVector p S),
    (∀ i, aeval x (w146543 (w026056 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g true i)) = 0) →
    IsUnit ((x (den true)).coeff 0) →
    IsUnit ((aeval x (w146543 (w880696 (w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (w650741 true) (𝒞.Δ α))))).coeff 0) →
    ((w026991 true).map (w335304 x)).eval ρ = 0 → 𝒞.w884527 (w322904 true x ρ)

def w270050 : Prop :=
  ∀ (𝒞 : Cone) (g e d : ℕ) (ε : ℝ), 0 < g → 0 < ε → ∃ a₁ : ℕ, ∀ a : ℕ, a₁ ≤ a →
    ∀ (d₀ d' a' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A), ∃ C : ℝ,
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'],
      finrank ℚ L = d₀ → finrank ℚ L' = d' → d' ≤ d →
      ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'), IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.w071940 t y) G = 0) → aeval (𝒞.w071940 t y) (𝒞.Δ α) ≠ 0 →
      t a₀ ≠ 0 →
      (e + ε) * (logHeight t / d₀) + g * (Real.log |(discr L : ℝ)| / d₀) + C <
        g * (logHeight (fun f => aeval (𝒞.w071940 t y) (𝒞.W f)) / d') →
      ∃ ζ : w121505 𝒞 d₀ d' → ℤ,
        (∀ i, eval ζ (w198722 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) ∧
        eval ζ (w641284 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) ≠ 0 ∧ 0 < ζ (v485645 2) ∧
        (∀ l, w439130.v023688 (ζ l) ≤ C * (logHeight t / d₀ + 1)) ∧
        (∀ l, v232321 true l → w439130.v023688 (ζ l) ≤ w439130.v023688 (ζ (den true)) + C) ∧
        a' * w439130.v023688 (ζ (den true)) + ε * a * (logHeight t / d₀) / 2 ≤
          Real.log ((ζ (v485645 2) : ℤ) : ℝ)

def w887805 : Prop :=
  w346606 → w676606 → w029791 → w485488 → w372153 →
    w126689 → w904445 → w270050 → w065085 →
    w486229 → w986477

end w263952

section w657155

open w121505

def w901655 : Prop :=
  ∀ (𝒞 : Cone) (d₀ d' g e a b : ℕ) (a₀ : 𝒞.θ) (c : Bool) (p : ℕ) [Fact p.Prime]
    (P : 𝒞.Φ → v129527 (w080701.w702044 p) 𝒞.depth), 𝒞.w103428 p g e b P →
    ∀ (S : Type) [Field S] [Algebra (w080701.w702044 p) S] (x : w300491 p (w121505 𝒞 d₀ d') S)
      (ρ ρ' : WittVector p S),
      (∀ i, aeval x (w146543 (w026056 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0) →
      IsUnit ((x (den c)).coeff 0) →
      ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (w335304 x)).eval ρ = 0 →
      ((w026991 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (w335304 x)).eval ρ' = 0 →
      ρ.coeff 0 = ρ'.coeff 0 →
      w521261 g a b a₀ c P x ρ = w521261 g a b a₀ c P x ρ'

def w293044 : Prop := w901655 → w029791 → w372153

def w826161 : Prop := w901655 → w485488

end w657155

end w439130.w611278
