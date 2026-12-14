import P.M38694

noncomputable section

namespace w439130.w618655

open MvPolynomial w902588 Module IntermediateField
open scoped Classical

def w843312 (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [w030724 k K], p k K

structure w794478 (k K : Type) [Field k] [Field K] [Algebra k K] : Prop where
  const (c : k) : w668302 k (algebraMap k K c) = 0
  add (f g : K) : w668302 k (f + g) ≤ w668302 k f + w668302 k g
  mul (f g : K) : w668302 k (f * g) ≤ w668302 k f + w668302 k g
  inv (f : K) : w668302 k f⁻¹ = w668302 k f
  rank (f : K) : (∀ c, f ≠ algebraMap k K c) → w668302 k f = finrank k⟮f⟯ K ∧ 0 < w668302 k f
  zeros (f : K) : f ≠ 0 → {P : w877358 k K | P.v494659 1 f}.Finite ∧ {P : w877358 k K | P.v494659 1 f}.ncard ≤ w668302 k f ∧
    {P : w877358 k K | ¬P.v494659 0 f}.Finite ∧ {P : w877358 k K | ¬P.v494659 0 f}.ncard ≤ w668302 k f
  ord (f : K) (P : w877358 k K) : (P.v121985 f).natAbs ≤ w668302 k f
  le (f : K) (e : ℕ) : w668302 k f ≤ e ↔ ∃ E : v211053 k K, 0 ≤ E ∧ E.v957260 ≤ e ∧ f ∈ w169090 k E
  list (f : K) (e : ℕ) : w668302 k f ≤ e ↔ ∃ Q : Fin e → w877358 k K, ∀ P, ∃ A : Finset (Fin e), (∀ i ∈ A, Q i = P) ∧
    P.v494659 (-A.card) f

def w300994 : Prop := w843312 w794478

structure w152631 (k K : Type) [Field k] [Field K] [Algebra k K] : Prop where
  w444202 (X : Frame k K) : {P | X.K P ≠ 0}.ncard ≤ 2 * w236986 k K + 4 * w668302 k X.x
  form (X : Frame k K) (w : ℕ) : ∀ φ ∈ X.R w 0, w668302 k φ ≤ w * (2 * w236986 k K + 2 * w668302 k X.x)
  w107538 (X : Frame k K) (f : K) : w668302 k (X.D f) ≤ 2 * w668302 k f + 2 * w236986 k K + 2 * w668302 k X.x
  single (P : w877358 k K) : ∃ f : K, w668302 k f ≤ w236986 k K + 1 ∧ ∀ Q : w877358 k K, Q.v494659 1 f ↔ Q = P
  param (P : w877358 k K) : ∃ u : K, w668302 k u ≤ 2 * w236986 k K + 1 ∧ P.v121985 u = 1
  mem (X : Frame k K) (w : ℕ) (φ : K) : φ ∈ X.R w 0 ↔ ∀ P : w877358 k K, ∃ u : K, P.v121985 u = 1 ∧ P.v494659 0 (φ / X.D u ^ w)
  rank (X : Frame k K) : finrank k (X.R 1 0) = w236986 k K
  ext (X Y : Frame k K) : X.x = Y.x → X = Y

def w050295 : Prop := w843312 w152631

def w711927 : Prop := w843312 fun k K _ _ _ => ∀ (z : Fin 2 → K) (G : MvPolynomial (Fin 2) k) (n : ℕ),
  adjoin k (Set.range z) = ⊤ → G ≠ 0 → G.totalDegree ≤ n → aeval z G = 0 →
    (∀ j, w668302 k (z j) ≤ n) ∧ w236986 k K ≤ n ^ 2 ∧ ∃ j, ∀ c, z j ≠ algebraMap k K c

structure w975403 : Prop where
  w069986 (p : MvPolynomial (Fin 2) ℂ) (D : ℕ) : (∀ j, p.degreeOf j ≤ D) → w455305 D (fun m => p.coeff
    (Finsupp.equivFunOnFinite.symm ![m.1, m.2])) = p
  deg (D : ℕ) (y) : (w455305 D y).totalDegree ≤ 2 * D
  null (C : w523303) (p : MvPolynomial (Fin 2) ℂ) : aeval C.z p = 0 ↔ ∀ a, C.w662836 a → eval a p = 0
  w403806 (C : w523303) (G : MvPolynomial (Fin 2) ℂ) : G ≠ 0 → aeval C.z G = 0 →
    ∃ G', Irreducible G' ∧ G' ∣ G ∧ aeval C.z G' = 0
  on (C : w523303) (G : MvPolynomial (Fin 2) ℂ) : Irreducible G → aeval C.z G = 0 → ∀ a, C.w662836 a ↔ eval a G = 0
  w482450 (G : MvPolynomial (Fin 2) ℂ) : Irreducible G → ∃ C : w523303, aeval C.z G = 0
  w780666 {Γ : w289150} {D : Γ.P → ℕ} {y a} : w733139 D → w431947 Γ (fun _ => ℕ × ℕ) y → w431947 Γ (fun _ => Fin 2) a →
    w537421 Γ fun π x => eval (a π x) (w455305 (D π) (y π x))
  w261645 {Γ : w289150} {D : Γ.P → ℕ} {y} : w733139 D → w431947 Γ (fun _ => ℕ × ℕ) y →
    v282432 Γ fun π x => Irreducible (w455305 (D π) (y π x)) ∧ (w455305 (D π) (y π x)).totalDegree ≤ D π

def v208099 : Prop := ∀ (C : w523303) (n : ℕ), C.w943908 n → (∀ D y, w668302 ℂ (C.v602622 D y) ≤ 4 * D * n) ∧
  ∀ (f : C.K) (D : ℕ), w668302 ℂ f + (n + 1) ^ 2 ≤ D → ∃ y, f = C.v602622 D y

def v425403 : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] [w030724 ℂ K] (u v : K) (D : ℕ), w668302 ℂ u < D →
  w668302 ℂ v < D → ((∃ P : w877358 ℂ K, P.v494659 1 u ∧ P.v494659 1 v) ↔ ∀ y, aeval ![u, v] (w455305 D y) = 0 → y (0, 0) = 0) ∧
    ∀ (X : Frame ℂ K) (ψ : K), X.x = u → (ψ = X.D v ↔ ∀ y, aeval ![u, v] (w455305 D y) = 0 →
      aeval ![u, v] (w455305 D fun m => if m.1 < D then (m.1 + 1) * y (m.1 + 1, m.2) else 0) +
        aeval ![u, v] (w455305 D fun m => if m.2 < D then (m.2 + 1) * y (m.1, m.2 + 1) else 0) * ψ = 0)

structure w505023 : Prop where
  el {Γ : w289150} {C} {D : Γ.P → ℕ} {y} : w628217 Γ C → w733139 D → w431947 Γ (fun _ => Bool × ℕ × ℕ) y →
    w490344 Γ C fun π x => (C π x).v602622 (D π) (y π x)
  eq {Γ C φ ψ} : w628217 Γ C → w490344 Γ C φ → w490344 Γ C ψ → v282432 Γ fun π x => φ π x = ψ π x
  const {Γ C a} : w628217 Γ C → w537421 Γ a → w490344 Γ C fun π x => algebraMap ℂ _ (a π x)
  gen {Γ : w289150} {C} (j : Γ.P → Fin 2) : w628217 Γ C → w490344 Γ C fun π x => (C π x).z (j π)
  add {Γ C φ ψ} : w628217 Γ C → w490344 Γ C φ → w490344 Γ C ψ → w490344 Γ C fun π x => φ π x + ψ π x
  mul {Γ C φ ψ} : w628217 Γ C → w490344 Γ C φ → w490344 Γ C ψ → w490344 Γ C fun π x => φ π x * ψ π x
  inv {Γ C φ} : w628217 Γ C → w490344 Γ C φ → w490344 Γ C fun π x => (φ π x)⁻¹
  graph {Γ : w289150} {C} {φ : ∀ π x, (C π x).K} {e : Γ.P → ℕ} : w628217 Γ C → w733139 e → (∀ π x, w668302 ℂ (φ π x) ≤ e π) →
    (∀ (Γ' : w289150) (ρ : Hom Γ' Γ) ψ, w490344 Γ' (ρ.v539520 C) ψ → v282432 Γ' fun π x => ψ π x = φ (ρ.par π) (ρ.pt x)) →
      w490344 Γ C φ
  ex {Γ : w289150} {C} {W : Γ.P → Type} {R : ∀ π x, (W π → (C π x).K) → Prop} (e : Γ.P → ℕ) : w628217 Γ C → w733139 e →
    (∀ π x f, R π x f → ∃ f', (∀ w, w668302 ℂ (f' w) ≤ e π) ∧ R π x f') → (∀ (Γ' : w289150) (ρ : Hom Γ' Γ) f,
      w765830 Γ' (ρ.v539520 C) (fun π => W (ρ.par π)) f → v282432 Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) →
        v282432 Γ fun π x => ∃ f, R π x f

structure w123192 : Prop extends w505023 where
  w252323 {Γ C} : w628217 Γ C → ∃ g : Γ.P → ℕ, w733139 g ∧ ∀ π x, w236986 ℂ (C π x).K ≤ g π
  zero {Γ C} : w628217 Γ C → w490344 Γ C fun _ _ => 0
  one {Γ C} : w628217 Γ C → w490344 Γ C fun _ _ => 1
  nat {Γ : w289150} {C} {n : Γ.P → ℕ} : w628217 Γ C → w733139 n → w490344 Γ C fun π _ => n π
  sub {Γ C φ ψ} : w628217 Γ C → w490344 Γ C φ → w490344 Γ C ψ → w490344 Γ C fun π x => φ π x - ψ π x
  div {Γ C φ ψ} : w628217 Γ C → w490344 Γ C φ → w490344 Γ C ψ → w490344 Γ C fun π x => φ π x / ψ π x
  smul {Γ C a φ} : w628217 Γ C → w537421 Γ a → w490344 Γ C φ → w490344 Γ C fun π x => a π x • φ π x
  pow {Γ : w289150} {C φ} {n : Γ.P → ℕ} : w628217 Γ C → w490344 Γ C φ → w733139 n → w490344 Γ C fun π x => φ π x ^ n π
  zpow {Γ : w289150} {C φ} {n : Γ.P → ℤ} : w628217 Γ C → w490344 Γ C φ → w733139 n → w490344 Γ C fun π x => φ π x ^ n π
  sum {Γ : w289150} {C} {J : Γ.P → Type} [∀ π, Fintype (J π)] {φ} : w628217 Γ C → w133511 J → w765830 Γ C J φ →
    w490344 Γ C fun π x => ∑ j, φ π x j
  prod {Γ : w289150} {C} {J : Γ.P → Type} [∀ π, Fintype (J π)] {φ} : w628217 Γ C → w133511 J → w765830 Γ C J φ →
    w490344 Γ C fun π x => ∏ j, φ π x j
  w455305 {Γ : w289150} {C φ ψ y} {D : Γ.P → ℕ} : w628217 Γ C → w733139 D → w490344 Γ C φ → w490344 Γ C ψ → w431947 Γ (fun _ => ℕ × ℕ) y →
    w490344 Γ C fun π x => aeval ![φ π x, ψ π x] (w455305 (D π) (y π x))
  w194671 {Γ : w289150} {C} {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) : w628217 Γ C → w733139 e →
    (∀ π x f, R π x f → ∃ f', w668302 ℂ f' ≤ e π ∧ R π x f') → (∀ (Γ' : w289150) (ρ : Hom Γ' Γ) f,
      w490344 Γ' (ρ.v539520 C) f → v282432 Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) → v282432 Γ fun π x => ∃ f, R π x f
  w846684 {Γ : w289150} {C} {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) : w628217 Γ C → w733139 e →
    (∀ π x, (∀ f, w668302 ℂ f ≤ e π → R π x f) → ∀ f, R π x f) → (∀ (Γ' : w289150) (ρ : Hom Γ' Γ) f,
      w490344 Γ' (ρ.v539520 C) f → v282432 Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) → v282432 Γ fun π x => ∀ f, R π x f
  w107538 {Γ : w289150} {C φ} {X : ∀ π x, Frame ℂ (C π x).K} : w628217 Γ C → (w490344 Γ C fun π x => (X π x).x) → w490344 Γ C φ →
    w490344 Γ C fun π x => (X π x).D (φ π x)
  w719448 {Γ : w289150} {C} {R : ∀ π x, Frame ℂ (C π x).K → Prop} (e : Γ.P → ℕ) : w628217 Γ C → w733139 e →
    (∀ π x X, R π x X → ∃ X', w668302 ℂ X'.x ≤ e π ∧ R π x X') → (∀ (Γ' : w289150) (ρ : Hom Γ' Γ)
      (X : ∀ π x, Frame ℂ (ρ.v539520 C π x).K), (w490344 Γ' (ρ.v539520 C) fun π x => (X π x).x) →
        v282432 Γ' fun π x => R (ρ.par π) (ρ.pt x) (X π x)) → v282432 Γ fun π x => ∃ X, R π x X
  indep {Γ : w289150} {C} {J : Γ.P → Type} {φ} : w628217 Γ C → w133511 J → w765830 Γ C J φ →
    v282432 Γ fun π x => LinearIndependent ℂ (φ π x)
  span {Γ : w289150} {C} {J : Γ.P → Type} {φ ψ} : w628217 Γ C → w133511 J → w765830 Γ C J φ → w490344 Γ C ψ →
    v282432 Γ fun π x => ψ π x ∈ Submodule.span ℂ (Set.range (φ π x))

structure w141098 : Prop where
  zero {Γ C Q φ} : w628217 Γ C → w507035 Γ C Q → w490344 Γ C φ → v282432 Γ fun π x => (Q π x).v494659 1 (φ π x)
  ex {Γ : w289150} {C} {W : Γ.P → Type} {R : ∀ π x, (W π → w877358 ℂ (C π x).K) → Prop} : w628217 Γ C → w133511 W →
    (∀ (Γ' : w289150) (ρ : Hom Γ' Γ) Q, w960550 Γ' (ρ.v539520 C) (fun π => W (ρ.par π)) Q →
      v282432 Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) → v282432 Γ fun π x => ∃ Q, R π x Q

structure w001901 : Prop extends w141098 where
  w194671 {Γ : w289150} {C} {R : ∀ π x, w877358 ℂ (C π x).K → Prop} : w628217 Γ C → (∀ (Γ' : w289150) (ρ : Hom Γ' Γ) Q,
    w507035 Γ' (ρ.v539520 C) Q → v282432 Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) → v282432 Γ fun π x => ∃ Q, R π x Q
  w846684 {Γ : w289150} {C} {R : ∀ π x, w877358 ℂ (C π x).K → Prop} : w628217 Γ C → (∀ (Γ' : w289150) (ρ : Hom Γ' Γ) Q,
    w507035 Γ' (ρ.v539520 C) Q → v282432 Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) → v282432 Γ fun π x => ∀ Q, R π x Q
  eq {Γ C Q Q'} : w628217 Γ C → w507035 Γ C Q → w507035 Γ C Q' → v282432 Γ fun π x => Q π x = Q' π x
  val {Γ C Q φ} : w628217 Γ C → w507035 Γ C Q → w490344 Γ C φ → w537421 Γ fun π x => (Q π x).val (φ π x)
  param {Γ C Q φ} : w628217 Γ C → w507035 Γ C Q → w490344 Γ C φ → v282432 Γ fun π x => (Q π x).v121985 (φ π x) = 1
  ge {Γ : w289150} {C Q φ} {n : Γ.P → ℤ} : w628217 Γ C → w733139 n → w507035 Γ C Q → w490344 Γ C φ →
    v282432 Γ fun π x => (Q π x).v494659 (n π) (φ π x)
  w487509 {Γ : w289150} {C φ} {e : Γ.P → ℕ} : w628217 Γ C → w733139 e → w490344 Γ C φ → v282432 Γ fun π x => w668302 ℂ (φ π x) ≤ e π
  w420304 {Γ : w289150} {C Q} {X : ∀ π x, Frame ℂ (C π x).K} : w628217 Γ C → (w490344 Γ C fun π x => (X π x).x) → w507035 Γ C Q →
    v282432 Γ fun π x => (X π x).K (Q π x) = 0
  form {Γ : w289150} {C φ} {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ} : w628217 Γ C → (w490344 Γ C fun π x => (X π x).x) →
    w733139 w → w490344 Γ C φ → v282432 Γ fun π x => φ π x ∈ (X π x).R (w π) 0
  w382262 {Γ : w289150} {C} {J : Γ.P → Type} {φ} {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ} : w628217 Γ C →
    (w490344 Γ C fun π x => (X π x).x) → w733139 w → w133511 J → w765830 Γ C J φ →
      v282432 Γ fun π x => Submodule.span ℂ (Set.range (φ π x)) = (X π x).R (w π) 0
  w236986 {Γ : w289150} {C} {g : Γ.P → ℕ} : w628217 Γ C → w733139 g → v282432 Γ fun π x => w236986 ℂ (C π x).K = g π
  w473002 {Γ : w289150} {C φ} {ψ : ∀ π x, w877358 ℂ (C π x).K → ℂ} : w628217 Γ C → w490344 Γ C φ → (∀ π x, φ π x ≠ 0) →
    (∀ (Γ' : w289150) (ρ : Hom Γ' Γ) Q, w507035 Γ' (ρ.v539520 C) Q → w537421 Γ' fun π x => ψ (ρ.par π) (ρ.pt x) (Q π x)) →
      w537421 Γ fun π x => ∑ᶠ (y : w877358 ℂ (C π x).K) (_ : y.v494659 1 (φ π x)), ψ π x y

def w077656 (Γ : w289150) (R : ∀ π, Γ.X π → w523303 → Prop) : Prop := ∀ (Γ' : w289150) (ρ : Hom Γ' Γ) C, w628217 Γ' C →
  v282432 Γ' fun π x => R (ρ.par π) (ρ.pt x) (C π x)

structure w397908 : Prop where
  ex {Γ : w289150} {R} {n : Γ.P → ℕ} : w733139 n → w077656 Γ R → v282432 Γ fun π x => ∃ C : w523303, C.w943908 (n π) ∧ R π x C
  list (G : MvPolynomial (Fin 2) ℂ) : G ≠ 0 → ∃ (m : ℕ) (T : Fin m → w523303), ∀ C : w523303, aeval C.z G = 0 →
    ∃ i, ∀ Γ R, w077656 Γ R → ∀ π x, R π x C ↔ R π x (T i)
  all {P : Type} [v074912 P] {n : P → ℕ} : w733139 n → ∃ (Γ : w289150) (ρ : Hom Γ (.v929462 P)) (C : _), w628217 Γ C ∧
    ∃ s : P → Γ.P, w733139 s ∧ (∀ π, ρ.par (s π) = π) ∧ ∀ π (C₀ : w523303), C₀.w943908 (n π) → ∃ x : Γ.X (s π), C _ x = C₀

def w946177 : Prop := w325526 → w300994
def w732313 : Prop := w325526 → w300994 → w050295
def w092461 : Prop := w325526 → w300994 → w711927
def w829942 : Prop := w325526 → w081967 → w285275 → w975403
def w102981 : Prop := w325526 → w300994 → w711927 → w975403 → v208099
def w809116 : Prop := w325526 → w300994 → w975403 → v425403
def w869616 : Prop := w081967 → w285275 → w300994 → w711927 → w975403 → v208099 → w505023
def w524359 : Prop := w325526 → w081967 → w285275 → w300994 → w050295 → w711927 → v425403 → w505023 → w123192
def w390727 : Prop := w325526 → w081967 → w285275 → w300994 → w050295 → v208099 → v425403 → w123192 → w141098
def w502872 : Prop := w325526 → w081967 → w285275 → w300994 → w050295 → w711927 → w123192 → w141098 → w001901
def w819972 : Prop := w081967 → w285275 → w975403 → w397908

end w439130.w618655
