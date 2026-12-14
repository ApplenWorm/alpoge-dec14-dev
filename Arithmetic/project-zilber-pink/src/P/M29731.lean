import P.M33622

set_option autoImplicit false
noncomputable section
namespace w581521.w556393
open Matrix MvPowerSeries w380013
open w692049 (w555103)
open Lie (v298013)
open Ideal (span)

section
variable (p : ℕ) {R S A W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing W]
abbrev w584435 (A : Type) [CommRing A] : Ideal A := span {(p : A)}
def w377851 (η : R →+* S) : Prop := ∃ f : R ⧸ w584435 p R →+* S ⧸ w584435 p S, f.Etale ∧ f.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp η
def w371044 (W : Type) [CommRing W] : Prop := p.Prime ∧ w590302 p W ∧ (w584435 p W).IsMaximal ∧
  ∀ f : Polynomial W, f.Monic → 0 < f.degree → ∃ a, (p : W) ∣ f.eval a
def w733712 (φ : R →+* R) (φ' : S →+* S) (i : R →+* S) : Prop :=
  w590302 p S ∧ (w584435 p S).IsMaximal ∧ Lift p φ' ∧ φ'.comp i = i.comp φ ∧ w377851 p i
structure w798693 (W : Type) [CommRing W] (m : ℕ) where
  S : Type
  [ring : CommRing S]
  j : W →+* S
  t : Fin m → S
  pad : w590302 p S
  w368920 : w377851 p (MvPolynomial.eval₂Hom j t)
attribute [instance] w798693.ring
variable {p} {m : ℕ} (U V : w798693 p W m)
def w954675 (π : U.S →+* V.S) : Prop := π.comp U.j = V.j ∧ ∀ i, π (U.t i) = V.t i
def w798693.w380327 : Set (U.S →+* W) := {z | z.comp U.j = RingHom.id W}
def w798693.w962158 (𝒪 : Set (U.S →+* W)) : Prop := ∀ f, (∀ z ∈ U.w380327, z ∈ 𝒪 → (p : W) ∣ z f) → (p : U.S) ∣ f
abbrev w798693.w806956 : Prop := (w584435 p U.S).IsPrime
def w798693.w213904 (z : U.S →+* W) (θ : U.S →+* w413510 m W) : Prop :=
  θ.comp U.j = C ∧ constantCoeff.comp θ = z ∧ ∀ i, θ (U.t i) = C (z (U.t i)) + X i
variable {U V}
def w353565 (π : U.S →+* V.S) (z : U.S →+* W) (s : Set V.S) : Prop := ∃ (B Q : Type) (_ : CommRing B) (_ : CommRing Q) (θ : U.S →+* B)
  (r : B →+* w413510 m W) (β : B →+* Q) (F : V.S →+* Q), U.w213904 z (r.comp θ) ∧ v795985 p β ∧ IsRegular (p : Q) ∧ F.comp π = β.comp θ ∧
    ∀ u ∈ s, F u ∈ β.range
end
def w480281 (Q : ∀ (p : ℕ) {W : Type} [CommRing W] {m : ℕ}, w798693 p W m → Prop) : Prop :=
  ∀ p (W : Type) [CommRing W] m (U : w798693 p W m), w371044 p W → Q p U
def w099915 (Q : ∀ (_ : ℕ) {R S : Type} [CommRing R] [CommRing S], (R →+* S) → ∀ (A : Type) [CommRing A], Prop) : Prop :=
  ∀ (p : ℕ) (R S A : Type) [CommRing R] [CommRing S] [CommRing A] (η : R →+* S), p.Prime → w590302 p S → w377851 p η → Q p η A

def w760503 : Prop := w099915 fun p R S _ _ η B _ => ∀ I : Ideal B, IsAdicComplete I B → (p : B) ∈ I → ∀ (x : R →+* B) (y : S →+* B ⧸ I),
  y.comp η = (Ideal.Quotient.mk I).comp x → ∃! y' : S →+* B, (Ideal.Quotient.mk I).comp y' = y ∧ y'.comp η = x
def w870515 : Prop := ∀ (p : ℕ) (A T : Type) [CommRing A] [CommRing T] (f : A ⧸ w584435 p A →+* T), IsRegular (p : A) → f.Etale →
  ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (q : B →+* T), w590302 p B ∧ Function.Surjective q ∧ RingHom.ker q = w584435 p B ∧
    q.comp i = f.comp (Ideal.Quotient.mk _)
def w748115 : Prop := w099915 fun p R S _ _ η A _ => ∀ x : R →+* A, IsRegular (p : A) → ∃ (B : Type) (_ : CommRing B) (i : A →+* B)
  (y : S →+* B), w590302 p B ∧ w377851 p i ∧ y.comp η = i.comp x ∧ ∀ (T : Type) [CommRing T] (u : A →+* T) (v : S →+* T),
    IsAdicComplete (w584435 p T) T → v.comp η = u.comp x → ∃! w : B →+* T, w.comp i = u ∧ w.comp y = v
def w015664 : Prop := ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S), f.Etale → ∃ (n : ℕ) (a b : Fin n → S), ∑ l, a l * b l = 1 ∧
  ∀ (T : Type) [CommRing T] (x y : S →+* T), x.comp f = y.comp f → ∀ s, (∑ l, x (a l) * y (b l)) * (x s - y s) = 0
def w842124 : Prop := w480281 fun p W _ m U => IsNoetherianRing U.S ∧ (w584435 p U.S).IsRadical ∧
  (∀ 𝔪 : Ideal U.S, 𝔪.IsMaximal → ∃ z ∈ U.w380327, 𝔪 = (w584435 p W).comap z) ∧ U.w962158 Set.univ ∧
  (∀ h, ∃ (V : w798693 p W m) (π : U.S →+* V.S), w954675 U V π ∧ IsUnit (π h) ∧ (∀ b, ∃ a k, (p : V.S) ∣ π h ^ k * b - π a) ∧
    (∀ a, (p : V.S) ∣ π a → ∃ k, (p : U.S) ∣ h ^ k * a) ∧
    ∀ (T : Type) [CommRing T] (u : U.S →+* T), IsAdicComplete (w584435 p T) T → IsUnit (u h) → ∃! w : V.S →+* T, w.comp π = u) ∧
  ∃ (n : ℕ) (ε : Fin n → U.S), CompleteOrthogonalIdempotents ε ∧ ∀ i, (span {(p : U.S), 1 - ε i}).IsPrime
def w914625 : Prop := w480281 fun p _ _ _ U => ∀ z ∈ U.w380327, (∃! θ, U.w213904 z θ) ∧ ∀ θ, U.w213904 z θ → ∀ r h,
  θ r ∈ span {(p : w413510 _ _), θ h} → ∃ s, IsUnit (z s) ∧ s * r ∈ span {(p : U.S), h}
def w258687 : Prop := w480281 fun p _ _ m U => (∀ V π, w954675 U V π → w377851 p π) ∧ ∃ d : Fin m → w927134 U.S,
  (∀ i, (∀ w, d i (U.j w) = 0) ∧ ∀ l, d i (U.t l) = if i = l then 1 else 0) ∧
  (∀ (T : Type) [CommRing T] (u : U.S →+* T) (δ : w927134 T), IsHausdorff (w584435 p T) T → ∀ f, δ (u f) = ∑ i, u (d i f) * δ (u (U.t i))) ∧
  ∀ τ : Fin m → U.S, IsUnit (of fun i l => d i (τ l)).det → w377851 p (MvPolynomial.eval₂Hom U.j τ)
def w703814 : Prop := w480281 fun p W _ _ U => (∀ 𝒪, U.w962158 𝒪 → ∀ (i : ℕ) f, (∀ z ∈ U.w380327, z ∈ 𝒪 → (p : W) ^ i ∣ z f) → (p : U.S) ^ i ∣ f) ∧
  ∀ V π, w954675 U V π → (∀ 𝒪, U.w962158 𝒪 → V.w962158 {z | z.comp π ∈ 𝒪}) ∧ (∀ 𝒪, V.w806956 → U.w962158 ((·.comp π) '' 𝒪) → V.w962158 𝒪) ∧
    (U.w806956 → Nontrivial V.S → v795985 p π ∧ ∃ h, ¬ (p : U.S) ∣ h ∧ ∀ z ∈ U.w380327, IsUnit (z h) → ∃ z' : V.S →+* W, z'.comp π = z) ∧
    ∀ (P : Ideal U.S) (Q : Ideal V.S), P.IsPrime → Q.IsPrime → (p : U.S) ∈ P → P ≤ Q.comap π →
      ∃ Q' ≤ Q, Q'.IsPrime ∧ Q'.comap π = P
def w485410 : Prop := w480281 fun p W _ m U => U.w806956 → ∀ P : Polynomial U.S, P ≠ 0 → ∃ (h : U.S) (V : w798693 p W m) (π : U.S →+* V.S) (y : V.S),
  ¬ (p : U.S) ∣ h ∧ w954675 U V π ∧ ∀ z ∈ U.w380327, IsUnit (z h) → ∀ θ u, U.w213904 z θ → P.eval₂ θ u = 0 →
    ∃ θ' : V.S →+* w413510 m W, θ'.comp π = θ ∧ θ' y = u
def w164138 : Prop := w480281 fun p W _ _ U => ∀ V π u, w954675 U V π → U.w806956 → Nontrivial V.S →
  ((∀ z ∈ V.w380327, ∀ z' : V.S →+* W, z.comp π = z'.comp π → (p : W) ∣ z u - z' u) → ∀ z ∈ U.w380327, w353565 π z {u} →
    ∃ s r, IsUnit (z s) ∧ (p : V.S) ∣ π s * u - π r) ∧
  ((∀ z ∈ V.w380327, ∀ z' : V.S →+* W, z.comp π = z'.comp π → z u = z' u) → (∀ z ∈ U.w380327, w353565 π z {u}) → u ∈ π.range)
def w214240 : Prop := w480281 fun p W _ m U => ∀ (κ O : Type) [CommRing O] (y : U.S →+* O) (w : κ → O) (𝒪 : Set ((Fin m → W) × (κ → W))) (i : ℕ),
  (w584435 p O).IsMaximal → (∀ f : MvPolynomial (Fin m ⊕ κ) W, (∀ o ∈ 𝒪, (p : W) ^ i ∣ MvPolynomial.eval (Sum.elim o.1 o.2) f) →
    (p : O) ^ i ∣ f.eval₂ (y.comp U.j) (Sum.elim (y ∘ U.t) w)) → ∀ F : MvPolynomial κ U.S,
      (∀ o ∈ 𝒪, ∀ z ∈ U.w380327, z ∘ U.t = o.1 → (p : W) ^ i ∣ F.eval₂ z o.2) → (p : O) ^ i ∣ F.eval₂ y w
def w494866 : Prop := (w099915 fun p R S _ _ η O _ => ∀ φ (x : R →+* O) (Q : Ideal S), w733712 p φ φ (RingHom.id O) → Q.IsPrime →
    Q.comap η = (w584435 p O).comap x → ∃ (T : Type) (_ : CommRing T) (ψ : T →+* T) (i : O →+* T) (y : S →+* T), w733712 p φ ψ i ∧
      y.comp η = i.comp x ∧ Q = (w584435 p T).comap y) ∧
  ∀ (p : ℕ) (O S : Type) [CommRing O] [CommRing S] φ ψ (i : O →+* S) u, p.Prime → w733712 p φ φ (RingHom.id O) → w733712 p φ ψ i →
    (∀ (T : Type) [CommRing T] χ (γ γ' : S →+* T), w733712 p ψ χ γ → w733712 p ψ χ γ' → γ.comp i = γ'.comp i → γ u = γ' u) → u ∈ i.range
abbrev w603763 (k : Type) [Field k] := algebraMap (PowerSeries k) (LaurentSeries k)
def w789242 : Prop := ∀ (k K : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra (LaurentSeries k) K]
  [FiniteDimensional (LaurentSeries k) K] [Algebra.IsSeparable (LaurentSeries k) K], ∃ ρ : K ≃+* LaurentSeries k,
    (∀ c, ρ (algebraMap _ K (w603763 k (.C c))) = w603763 k (.C c)) ∧
    ∀ u, ρ u ∈ (w603763 k).range ↔ ((algebraMap _ K).comp (w603763 k)).IsIntegralElem u
def w147922 : Prop := w407817 fun {p} e r _ => ∀ m (U V : w798693 p e.W m) π, w954675 U V π → U.w806956 → Nontrivial V.S → ∀ z ∈ U.w380327,
  ∃ (f : U.S →+* w413510 1 e.W) (F : V.S →+* r.O), f.comp U.j = C ∧ constantCoeff.comp f = z ∧ F.comp π = r.ι.comp f

section
variable (p : ℕ) {n l m : ℕ} (H : w555103 n l) (μ : Fin l → ℤ) {A R W : Type} [CommRing A] [CommRing R] [CommRing W] (σ : W →+* W)
def w060560 (g : w427199 n A) : Prop := v298013 H.L g ∧ ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ w476069.G H ⊤ (⊤ : Subring F)
abbrev w686899 (k : ℕ) : w427199 n A → w427199 n A → Prop := w476069.w095252 (span {(p : A) ^ k})
def w619142 : Set (w427199 n W) := {g | g ∈ w476069.G H (w476069.w095070 ⊤ μ) ⊤ ∧ g.map σ = g}
def w225860 (N : ℕ) (ν : Fin l → ℤ) (A : Type) [CommRing A] : w427199 n A := diagonal fun i => (p : A) ^ (2 * N - H.wt i ⬝ᵥ (ν + (N : ℤ) • μ)).toNat
def v885827 (N : ℕ) : Set (w427199 n W) := {x | ∃ ν, ∃ g ∈ w619142 H μ σ, (∀ i, |H.wt i ⬝ᵥ ν| ≤ N) ∧ x = w225860 p H μ N ν W * g}
def w609625 (π : w427199 n A) (i : Fin n) : Prop := π * π = π ∧ (∀ y, Commute π (ad H.L A y)) ∧ π *ᵥ Pi.single i 1 = Pi.single i 1
def w943703 (π : w427199 n A) (i : Fin n) (ν : Fin l → ℤ) : Prop := H.wt i ⬝ᵥ ν = 0 ∧ ∀ j, π *ᵥ Pi.single j 1 = 0 → H.wt j ⬝ᵥ ν = 0
def w565168 (k : ℕ) (G : w427199 n A) : Prop := ∃ u, w231902 H (w476069.w095070 ⊤ μ) u ∧ w686899 p k u 1 ∧ G = w237790 p H μ A * u
structure w387077 (k : ℕ) (a : w151962 n m R) (U : w798693 p W m) where
  x : R →+* U.S
  c : w151962 n m U.S
  e : w427199 n U.S
  w541791 : ∀ i, x (a.t i) = U.t i ∧ c.t i = U.t i
  ok : c.v364617 p H μ ⊤ ∧ c.φ.comp U.j = U.j.comp σ ∧ w565168 p H μ k c.G
  fr : w060560 H e ∧ w925180 H μ e ∧ (∀ d, w373940 H a c d x (RingHom.id _) e) ∧ ∃ G, w664428 p H a c.φ x G ∧ w697109 c.φ G c.G e
variable {p H μ σ} {k : ℕ} {a : w151962 n m R} {U J : w798693 p W m}
structure w763072 (I : w387077 p H μ σ k a J) (π : U.S →+* J.S) (x : R →+* U.S) : Prop where
  hm : w954675 U J π ∧ I.x = π.comp x ∧ π.Finite ∧ v795985 p π
  un : ∀ (A : Type) [CommRing A] φ (y : U.S →+* A) G G' ε, w590302 p A → Lift p φ → w664428 p H a φ (y.comp x) G → w060560 H ε → w925180 H μ ε →
    w565168 p H μ k G' → w697109 φ G G' ε → ∃! z : J.S →+* A, z.comp π = y ∧ w686899 p k (I.e.map z) ε
  tr : ∀ (A : Type) [CommRing A] (z z' : J.S →+* A), w590302 p A → (w584435 p A).IsPrime → z.comp π = z'.comp π →
    ∃ g ∈ w619142 H μ σ, w686899 p k (I.e.map z') (g.map (z.comp J.j) * I.e.map z)
def w387077.w209100 (I : w387077 p H μ σ k a U) (I' : w387077 p H μ σ k a J) (π : U.S →+* J.S) : Prop := w954675 U J π ∧ I'.x = π.comp I.x ∧
  I'.e = I.e.map π ∧ I'.c.φ.comp π = π.comp I.c.φ ∧ I'.c.G = I.c.G.map π ∧ ∀ i, I'.c.A i = π ∘ I.c.A i
end
def w599238 (Q : ∀ (p : ℕ) {n l m : ℕ} (_ : w555103 n l) (_ : Fin l → ℤ) {R W : Type} [CommRing R] [CommRing W], (W →+* W) → w151962 n m R →
    w798693 p W m → Prop) : Prop := w707926 fun p _ _ m H μ Λ _ _ a W _ => Λ = ⊤ → ∀ σ (U : w798693 p W m), w371044 p W → Lift p σ → Q p H μ σ a U
def w976962 : Prop := w280016 fun p _ _ H _ _ _ => ∀ (A : Type) [CommRing A] [IsDomain A] (g : w427199 _ A), (p : A) ∈ (⊥ : Ideal A).jacobson →
  v298013 H.L g → ∀ (F : Type) [Field F] (f : A →+* F), g.map f ∈ w476069.G H ⊤ (⊤ : Subring F) → w060560 H g
def w448447 : Prop := w280016 fun p _ _ H _ Λ _ => ∀ (A : Type) [CommRing A] (g : w427199 _ A) (k : ℕ), w590302 p A → 0 < k →
  w231902 H Λ (g.map (Ideal.Quotient.mk (span {(p : A) ^ k}))) → ∃ g', w231902 H Λ g' ∧ w686899 p k g' g
def w943314 : Prop := w599238 fun p _ _ _ H μ R _ _ _ σ a U => (∀ x : R →+* U.S, (∀ i, x (a.t i) = U.t i) → IsUnit (w644965 H μ (a.G.map x)) →
    ∃ I : w387077 p H μ σ 0 a U, I.x = x) ∧ ∀ k (I : w387077 p H μ σ k a U), (∀ V π, w954675 U V π → ∃ I', I.w209100 I' π) ∧
  ∀ (A : Type) [CommRing A] φ (z : U.S →+* A) G, w590302 p A → Lift p φ → w664428 p H a φ (z.comp I.x) G → (w925180 H μ G ↔ z.comp I.c.φ = φ.comp z)
def w838790 : Prop := w280016 fun p n _ H μ _ _ => ∀ (A : Type) [CommRing A] (φ : A →+* A) (u : w427199 n A) (k : ℕ), w590302 p A → Lift p φ →
  w231902 H (w476069.w095070 ⊤ μ) u → w060560 H u → ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : w427199 n B), w590302 p B ∧ w377851 p i ∧
    i.Finite ∧ (∀ P : Ideal A, P.IsPrime → (p : A) ∈ P → ∃ Q : Ideal B, Q.IsPrime ∧ Q.comap i = P) ∧ Lift p ψ ∧
    ψ.comp i = i.comp φ ∧ w231902 H (w476069.w095070 ⊤ μ) h ∧ w686899 p k (h.map ψ * u.map i) h ∧ ∀ (T : Type) [CommRing T] χ (y : A →+* T) ε,
      w590302 p T → Lift p χ → χ.comp y = y.comp φ → w231902 H (w476069.w095070 ⊤ μ) ε → w686899 p k (ε.map χ * u.map y) ε →
        ∃! z : B →+* T, z.comp i = y ∧ w686899 p k (h.map z) ε
def w505211 : Prop := w599238 fun p n _ m H μ _ W _ _ σ a U => ∀ (I₀ : w387077 p H μ σ 0 a U) k,
  (∀ u : w427199 n U.S, I₀.c.G = w237790 p H μ U.S * u → w060560 H u) →
  ∃ (J : w798693 p W m) (I : w387077 p H μ σ k a J) (π : U.S →+* J.S), w763072 I π I₀.x
def w355945 : Prop := w599238 fun p _ _ _ H μ _ _ _ _ σ a U => ∀ k (I : w387077 p H μ σ k a U) (A : Type) [CommRing A] φ (z : U.S →+* A) G, w590302 p A →
  Lift p φ → w664428 p H I.c φ z G → (∃ Z u, w135607 H μ ⊤ Z ∧ w231902 H (w476069.w095070 ⊤ μ) u ∧ w686899 p k u 1 ∧ G = w237790 p H μ A * ex H Z * u) ∧
    ∀ N, 4 * N < k → ∀ x ∈ v885827 p H μ σ N, ∃ G', w102026 p H μ ⊤ G' ∧ w697109 φ G G' (x.map (z.comp U.j))
def w515952 : Prop := w707926 fun p _ _ _ H μ _ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : w151962 _ m' R') Λ' (η : R' →+* R) Γ G',
  a'.v364617 p H μ Λ' → (∀ i, w373940 H a a' (a.d i) (RingHom.id R) η Γ) → w664428 p H a' a.φ η G' → w697109 a.φ a.G G' Γ → ∀ φ (z : R →+* A) G₁ G₂,
    w590302 p A → Lift p φ → w664428 p H a φ z G₁ → w664428 p H a' φ (z.comp η) G₂ → w697109 φ G₁ G₂ (Γ.map z)
def w854589 : Prop := w707926 fun p n _ _ H μ Λ R _ a A _ => Λ = ⊤ → ∀ (ι : Type) [Fintype ι] m' (R' : Type) [CommRing R'] (b : w151962 n m' R') (N : ℕ)
  (x : R' →+* MvPowerSeries ι A) (y : Bool → R →+* MvPowerSeries ι A) (Γ : Bool → w427199 n (MvPowerSeries ι A)) Γ', w590302 p A →
  Γ true * Γ' = (p : MvPowerSeries ι A) ^ N • 1 →
  (∀ s, w925180 H μ (Γ s) ∧ ∀ d : w927134 (MvPowerSeries ι A), (∀ c, d (C c) = 0) → w373940 H b a d x (y s) (Γ s)) →
  constantCoeff.comp (y true) = constantCoeff.comp (y false) → (Γ true).map constantCoeff = (Γ false).map constantCoeff →
    y true = y false ∧ Γ true = Γ false
def w829697 : Prop := w225957 fun {p} e _ => ∀ N, (∀ Γ : w427199 e.s.N e.W, w938593 p e.H (w476069.w095070 ⊤ e.μ) N Γ → w686899 p (2 * N + 1) (Γ.map e.w836620) Γ →
    ∃ x ∈ v885827 p e.H e.μ e.w836620 N, ∃ g, v298013 e.H.L g ∧ Γ * w237790 p e.H e.μ e.W ^ N = g * x) ∧
  ∃ s : Finset (w427199 e.s.N e.W), ↑s ⊆ v885827 p e.H e.μ e.w836620 N ∧ ∀ x ∈ v885827 p e.H e.μ e.w836620 N, ∃! x', x' ∈ s ∧
    ∃ g : w427199 e.s.N e.W, IsUnit g ∧ x = g * x'
def w836032 : Prop := w225957 fun {p} e _ => ∀ (O : Type) [CommRing O] (j : e.W →+* O) φ N Z u G' Γ, w733712 p φ φ (RingHom.id O) →
  w135607 e.H e.μ ⊤ Z → w231902 e.H (w476069.w095070 ⊤ e.μ) u → w686899 p (4 * N + 1) u 1 → IsUnit (w644965 e.H e.μ G') →
  Pair p e.H e.μ ⊤ φ N (w237790 p e.H e.μ O * ex e.H Z * u) G' Γ → ∃ x ∈ v885827 p e.H e.μ e.w836620 N, ∃ g, v298013 e.H.L g ∧
    w684781 φ (w237790 p e.H e.μ O * ex e.H Z * u) Γ N = g * x.map j
def w544176 : Prop := w407817 fun {p} e r _ => ∀ m (R R' : Type) [CommRing R] [CommRing R'] (a : w151962 _ m R) (a' : w151962 _ m R') (U V : w798693 p e.W m) N
  (I : w387077 p e.H e.μ e.w836620 (4 * N + 1) a U) (I' : w387077 p e.H e.μ e.w836620 (4 * N + 1) a V) π, ∀ x ∈ v885827 p e.H e.μ e.w836620 N,
  ∀ (y : R' →+* V.S) g G' (f : U.S →+* w413510 1 e.W) (F : V.S →+* r.O), a.v364617 p e.H e.μ ⊤ → a'.v364617 p e.H e.μ ⊤ → I.w209100 I' π →
    v298013 e.H.L g → w925180 e.H e.μ g → (∀ d, w373940 e.H I'.c a' d (RingHom.id _) y (g * x.map V.j)) → w664428 p e.H a' I'.c.φ y G' →
    w697109 I'.c.φ I'.c.G G' (g * x.map V.j) → f.comp U.j = C → F.comp π = r.ι.comp f → w419489 r.ρ (F.comp y) →
    (∀ i, IsAlgebraic r.ι.range (F (y (a'.t i)))) → (∀ i j, IsAlgebraic r.ι.range (F (g i j))) →
      w353565 π (constantCoeff.comp f) (Set.range y ∪ {u | ∃ i j, u = g i j})
def w107482 : Prop := w225957 fun {p} e _ => ∀ (k : ℕ) (S : Submonoid (w427199 e.s.N e.W)), ↑S ⊆ w619142 e.H e.μ e.w836620 →
  (∀ g ∈ w619142 e.H e.μ e.w836620, w686899 p k g 1 ∨ g ∈ w476069.T e.H ⊤ → g ∈ S) → (∀ i, e.H.wt i ≠ 0 → e.H.wt i ⬝ᵥ e.μ = 0 → ∃ h ∈ S, ∃ π,
    w609625 e.H π i ∧ (∀ ν (u : e.Wˣ), w943703 e.H π i ν → e.w836620 u = u → w686899 p 1 (h * e.H.w857491 ν u) (e.H.w857491 ν u * h)) ∧ ∃ (x : e.W) (v : _),
      IsUnit (x ^ (2 * (p - 1)) - 1) ∧ (∃ j, IsUnit (v j)) ∧ π *ᵥ v = v ∧ ∀ j, (p : e.W) ∣ (h *ᵥ v - x • v) j) → ↑S = w619142 e.H e.μ e.w836620
def w789400 : Prop := w280016 fun p _ _ H μ Λ _ => ∀ (W : Type) [CommRing W] (σ : W →+* W) m (c : w151962 _ m (w413510 m W)), w590302 p W → c.v364617 p H μ Λ →
  (∀ i, c.t i = X i ∧ constantCoeff (c.φ (X i)) = 0 ∧ ∀ w, c.d i (C w) = 0) → c.φ.comp C = C.comp σ → c.G = w237790 p H μ _ →
  (∀ i, w135607 H μ Λ (c.A i)) ∧ ∀ b, ∃! q, constantCoeff q = 1 ∧ c.φ q = q ^ p ∧ ∀ i, c.d i q = q * c.A i b

end w581521.w556393
