module
public import P.M32088
public import P.M25304
public import P.M34499

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669
open MvPolynomial v160468 Matrix w439130.v587466

structure w673210 (B E Θ : Type) (g : ℕ) where
  t : Θ → B
  D : (Fin g → E) → B
  R : Θ → E → E → Θ → B

variable {k E Θ : Type} [Field k] [Fintype E] [DecidableEq E] [Fintype Θ] {𝒮 : w192698 k}

structure w677178 {T : Type} [CommRing T] [Algebra k T] (M : v827334 𝒮 T) (Λ : w673210 𝒮.Base E Θ 𝒮.dim) where
  η : E → Fin 𝒮.dim → M.w270233
  det_eq : ∀ I, (Matrix.of fun i => η (I i)).det = algebraMap _ _ (Λ.D I)
  ℓ : Fin 𝒮.dim → 𝒮.w289150 → M.Lift
  sub_mem : ∀ b c c', M.w335355.red (ℓ b c) - M.w335355.red (ℓ b c') ∈ M.w335355.overlap c c'
  w122511 : ∀ f i, ∃ (v : Matrix (Fin 𝒮.dim) (Fin 𝒮.dim) M.w270233) (d : 𝒮.w289150 → Derivation ℤ M.Lift M.Lift),
    (∀ c b, d c (algebraMap _ _ b) = algebraMap _ _ ((M.w802952 f).part i b)) ∧
    (∀ c, ∀ z ∈ M.w335355.w360106 c, d c z ∈ M.w335355.w360106 c) ∧
    (∀ c z, d c z = d M.w335355.origin z - ∑ a, ∑ b, v a b • (ℓ b c * M.w335355.w452204 a z)) ∧
    ∀ a e e', 2 ^ 𝒮.dim * algebraMap _ _ (Λ.t a) ^ 2 * (η e ⬝ᵥ v *ᵥ η e') =
      ∑ c, algebraMap _ _ (Λ.R a e e' c) * (M.w802952 f).part i (algebraMap _ _ (Λ.t c))

structure w750797 (𝒜 : v420879 𝒮) (Λ : w673210 𝒮.Base E Θ 𝒮.dim) where
  gen : w677178 𝒜.gen Λ
  loc : ∀ a, w677178 (𝒜.loc a) Λ
  res : ∀ a e, (𝒜.res a).matrix *ᵥ (fun i => (𝒜.res a).w830426 ((𝒜.loc a).w335355.base ((loc a).η e i))) =
    fun i => 𝒜.gen.w335355.base (gen.η e i)
  w049599 : ∀ t e, (𝒜.w049599 t).matrix *ᵥ (fun i => (𝒜.w049599 t).w830426 (𝒜.gen.w335355.base (gen.η e i))) =
    fun i => (t : k) • 𝒜.gen.w335355.base (gen.η e i)

section Laws
variable (𝒜 : v420879 𝒮) (Λ : w673210 𝒮.Base E Θ 𝒮.dim) (p b : ℕ) {ℒ : Type} (P₀ : ℒ → 𝒮.Frame → E → 𝒮.Red)
  (P : ℒ → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red)

def w916944 : Prop := ∀ l f e, P₀ l f e ∈ 𝒮.grade (p * (𝒮.w552726 + 1) + b) ∧
  (∀ i, P l f e i ∈ 𝒮.grade (p * 𝒮.w552726 + b)) ∧ ∑ i, P l f e i * 𝒮.red (𝒮.frame f i) ^ p = 0

def w725442 : Prop := ∀ l f e I,
  𝒮.red (Λ.D I) ^ p * P₀ l f e = ∑ j, 𝒮.red (Λ.D (Function.update I j e)) ^ p * P₀ l f (I j) ∧
    ∀ i, 𝒮.red (Λ.D I) ^ p * P l f e i = ∑ j, 𝒮.red (Λ.D (Function.update I j e)) ^ p * P l f (I j) i

def w790241 : Prop := ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A), 𝒜.v665085 x →
  w221475 p (x.comp 𝒮.red) 1 δ → ∀ l f f' e,
    x (𝒮.red (𝒮.jacobian f')) ^ p * (x (P₀ l f e) + ∑ i, x (P l f e i) * δ (𝒮.frame f i)) =
      x (𝒮.red (𝒮.jacobian f)) ^ p * (x (P₀ l f' e) + ∑ i, x (P l f' e i) * δ (𝒮.frame f' i))

def w780992 : Prop := ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (v : 𝒮.Base →+ A), 𝒜.v665085 x →
  (∀ a b, v (a * b) = x (𝒮.red a) * v b + x (𝒮.red b) * v a) → ∀ a f I,
  IsUnit (x (𝒮.red (Λ.t a * 𝒮.jacobian f * Λ.D I))) → ∀ z : E → A,
  (∀ e', ∑ e, z e * ∑ c, x (𝒮.red (Λ.R a e e' c)) * v (Λ.t c) = 0) →
    ∀ l, ∑ e, ∑ i, z e ^ p * x (P l f e i) * v (𝒮.frame f i) ^ p = 0

def w009020 : Prop := ∀ (A : Type) [Field A] (x : 𝒮.Red →+* A) f I (ξ : 𝒮.Coord → A), 𝒜.v703907 x →
  x (𝒮.red (𝒮.jacobian f * Λ.D I)) ≠ 0 →
    LinearIndependent A fun j l => x (P₀ l f (I j)) + ∑ i, x (P l f (I j) i) * ξ i

def w291932 : Prop := w916944 p b P₀ P ∧ w725442 Λ p P₀ P ∧ w790241 𝒜 p P₀ P ∧ w780992 𝒜 Λ p P ∧ w009020 𝒜 Λ P₀ P
end Laws

def w664278 : Prop := ∀ (p : ℕ) [Fact p.Prime] (k E Θ : Type) [Field k] [CharP k p] [Infinite k] [Fintype E]
  [DecidableEq E] [Fintype Θ] (𝒮 : w192698 k) (𝒜 : v420879 𝒮) (Λ : w673210 𝒮.Base E Θ 𝒮.dim) (b : ℕ), p ≠ 2 →
  w750797 𝒜 Λ → 𝒮.rank * 𝒮.w044060 + (𝒮.rank + 1) * 𝒮.w341637 = b →
    ∃ (ℒ : Type) (P₀ : ℒ → _) (P : ℒ → _), w291932 𝒜 Λ p b P₀ P

def w339436 {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} (F : w558219 R K g) (ι : E → F.w400530)
    (Λ : w673210 R E Θ g) : Prop := F.w719261 = 1 ∧ (∀ I, Λ.D I = F.minor (ι ∘ I)) ∧
  ∀ f i, ∃ (v : Matrix (Fin g) (Fin g) K) (d : F.w069212 → Derivation ℤ K K),
    (∀ c j, d c (algebraMap R K (F.frame f j)) = if i = j then algebraMap R K (F.jacobian f) else 0) ∧
    (∀ o c a, d c (F.coord a / F.coord c) ∈ w667821 (v108557 K (F.den o)) F.coord c) ∧
    (∀ c z, d c z = d F.origin z - ∑ j, ∑ l, v j l *
      (F.deriv l (F.coord c / F.coord F.origin) / (F.coord c / F.coord F.origin) * F.deriv j z)) ∧
    (∀ o e e', F.w526046 e ⬝ᵥ v *ᵥ F.w526046 e' ∈ v108557 K (F.den o)) ∧
    ∀ a e e', 2 ^ g * algebraMap R K (Λ.t a) ^ 2 * (F.w526046 (ι e) ⬝ᵥ v *ᵥ F.w526046 (ι e')) =
      ∑ c, algebraMap R K (Λ.R a e e' c) * d F.origin (algebraMap R K (Λ.t c))

def w308576 : Prop := ∀ (R K E Θ : Type) [CommRing R] [IsNoetherianRing R] [Field K] [CharZero K]
  [Algebra R K] [Fintype Θ] (g : ℕ), 0 < g → ∀ (F : w558219 R K g) (ι : E → F.w400530) (Λ : w673210 R E Θ g)
  (k : Type) [Field k] (ρ : F.v760493 k), Nonempty F.Open → w339436 F ι Λ → ∃ 𝒜 : v420879 (F.w355885 ρ),
    Nonempty (w750797 𝒜 Λ) ∧ (∀ (A : Type) [CommRing A] (x : ρ.Red →+* A) i I,
      IsUnit (x (ρ.red (F.den i * F.minor I))) → ρ.red (F.minor I) ≠ 0 → 𝒜.v665085 x) ∧
    ∀ (A : Type) [Field A] (x : ρ.Red →+* A) i, x (ρ.red (F.den i)) ≠ 0 → 𝒜.v703907 x

def w303889.w223371 {𝒞 : Cone} {g g' : ℕ} (𝓗 : w303889 𝒞 g) (h : g = g') {B : Type} [CommRing B]
    (π : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →+* B) : w673210 B 𝓗.E 𝒞.θ g' :=
  ⟨fun a => π (X (.inl a)), fun I => π (𝓗.D (I ∘ Fin.cast h)), fun a e e' c => π (𝓗.R a e e' c)⟩

def w303889.w671328 {𝒞 : Cone} {g : ℕ} (𝓗 : w303889 𝒞 g) (b p₀ : ℕ) : Prop :=
  ∃ (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (q : Polynomial ℤ), root.IsWeightedHomogeneous 𝒞.v668546 0 ∧ q.Monic ∧
    Polynomial.aeval root q ∈ 𝒞.I ∧ ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    (∀ α, ∃ n : ℕ, ¬p ∣ n ∧ 𝒞.Δ α = n • 𝓗.U α) ∧ (q.map (Int.castRingHom (w357961.w080701.w702044 p))).Separable ∧
    ∀ ω : w357961.w080701.w702044 p, Polynomial.aeval ω q = 0 → ∃ (𝒮 : w192698 (w357961.w080701.w702044 p)) (𝒜 : v420879 𝒮)
      (π : 𝒞.w194004 (𝒞.w878996 root ω) 𝒜) (h : g = 𝒮.dim) (ℒ : Type) (P₀ : ℒ → _) (P : ℒ → _),
        𝒮.w552726 = 𝒞.k₁ ∧ w291932 𝒜 (𝓗.w223371 h π.toBase) p b P₀ P

def w881748 : Prop := ∀ (𝒞 : Cone) (g : ℕ) (𝓗 : w303889 𝒞 g) (b p₀ : ℕ), 𝓗.w671328 b p₀ → 𝓗.w636955 b p₀

end w439130.w611278.w960669
