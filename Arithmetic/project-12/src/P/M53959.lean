import P.M64407

noncomputable section
namespace w439130.w559789.w451509
open Classical MvPolynomial w439130.w469703 w439130.w057554 IntermediateField NumberField Height Module

section w771794
def v992012 (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g
def w015560 (e K : ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ a : Fin (n + 1) → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ v992012 (e g) H ∧ eval (Fin.init a) H = 0) ∨
      ∀ i, |(a i : ℝ)| ≤ K g * (w856042 (∏ j, a j).natAbs : ℝ) ^ (1 + 1 / (g + 1) : ℝ)
def w793295 (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → b * w808530 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (w856042 (b * w808530 f a b).natAbs : ℝ)
def v686540 (g : ℕ) (h : ℝ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ (∑ a ∈ P.support, |(P.coeff a : ℝ)|) ≤ Real.exp h
def v915932 {σ Ω : Type} [CommRing Ω] (I : Set (MvPolynomial σ ℤ)) (u : σ → Ω) : Prop :=
  ∀ f ∈ I, MvPolynomial.aeval u f = 0
def w769429 (n : ℕ) (J : ℝ) (F : Type) [Field F] [NumberField F] : Prop :=
  finrank ℚ F ≤ n ∧ Real.log |(discr F : ℝ)| ≤ J
def w830581 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (h : ℝ) (σ : Type) [Fintype σ] (I : Set (MvPolynomial σ ℤ)),
  Fintype.card σ ≤ g → 0 ≤ h → (∀ f ∈ I, v686540 g h f) → (∃ u : σ → AlgebraicClosure ℚ, v915932 I u) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : σ → F), w769429 (G g) (G g * (1 + h)) F ∧ v915932 I u ∧
      ∀ i, logHeight₁ (u i) ≤ G g * (1 + h)
end w771794

def v925712 (s : Fin 4 → ℤ) : ℕ :=
  ((∏ i, s i).natAbs.primeFactors.filter fun l : ℕ => ∃ i, (l : ℤ) ∣ s i ∧ ¬ (l : ℤ) ^ 7 ∣ s i).prod id
def v258725 (n : ℕ) : ℕ := 84 * (n ^ 2 + n + 1)
def w354734 (n : ℕ) : ℕ := (9 * n) ^ 7
def w123713 (n : ℕ) : ℕ := 2 ^ (5 * n + 5) ^ 2
def w771071 (G : ℕ → ℕ) (n : ℕ) : ℕ := G (w354734 n ^ 4) * (1 + w354734 n ^ 4)
def bound (k n : ℕ) (G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  (k + 2 + (Finset.range (6 * n ^ 2 + 1)).sup fun d => ρ d (w123713 n) (2 * v258725 n)) ^ (4 * v258725 n) * 2 ^ (w771071 G n + w354734 n) ^ 7
def v534810 (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ s : Fin 4 → ℤ, v774258 s → Finset.univ.gcd s = 1 →
  Odd (v925712 s) → ∀ i, (s i).natAbs ≤ bound (K 3) ((e 3 + 3) ^ 3) G ρ * v925712 s ^ (2 * v258725 ((e 3 + 3) ^ 3))

def w499505 (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ), (∀ i, Odd (c i)) →
  (∀ i, 7 ≤ k i) → v774258 (fun i => c i * x i ^ k i) → Finset.univ.gcd x = 1 → ∀ i, (x i ^ k i).natAbs ≤
    bound (K 3) ((e 3 + 3) ^ 3) G ρ * (∏ i, c i).natAbs ^ (2 * v258725 ((e 3 + 3) ^ 3) + 1)
def w531056 : Prop := ∀ e K G ρ, v534810 e K G ρ → w499505 e K G ρ

variable (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
def v957874 {R : Type} [CommRing R] (z x y : R) (i : Fin 4) : R := c i 0 * z + c i 1 * x + c i 2 * y
def top : Polynomial ℚ := aeval ![1, Polynomial.X] (homogeneousComponent Ψ.totalDegree Ψ)
structure Frame (s : Fin 4 → ℤ) (a b d : ℤ) : Prop where
  size : v992012 n Ψ ∧ ∀ i j, (c i j).natAbs ≤ 2 ^ n
  w403806 : Irreducible (map (Int.castRingHom ℚ) Ψ)
  inf : (top Ψ).natDegree = Ψ.totalDegree ∧ (top Ψ).Separable ∧ ∀ i, IsCoprime (top Ψ) (v957874 c 0 1 Polynomial.X i)
  sum : ∀ j, ∑ i, c i j = 0
  w069986 : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = v957874 c z x y
  point : v774258 s ∧ Finset.univ.gcd s = 1 ∧ s = v957874 c b a d ∧ b ≠ 0 ∧ aeval ![(a / b : ℚ), d / b] Ψ = 0
def v665085 : Prop := (f.map (Int.castRingHom ℚ)).Separable ∧ f.natDegree ≤ 6 * n ^ 2 ∧ (∀ i, |f.coeff i| ≤ w123713 n) ∧
  ∀ x y : AlgebraicClosure ℚ, aeval ![x, y] Ψ = 0 → (aeval ![x, y] (pderiv 1 Ψ) = 0 ∨ ∃ i, v957874 c 1 x y i = 0) →
    Polynomial.aeval x f = 0
def v296206 (a b d : ℤ) (L : Type) [Field L] [Algebra ℚ L] (x y : L) : Prop := w030724 ℚ L ∧ Transcendental ℚ x ∧
  ℚ⟮x, y⟯ = ⊤ ∧ aeval ![x, y] Ψ = 0 ∧ ∃ O ∈ v566686 ℚ L, ∃ E : Derivation ℚ L L, E x = 1 ∧ (∀ g ∈ O, E g ∈ O) ∧
    O.valuation (x - algebraMap ℚ L (a / b)) < 1 ∧ O.valuation (y - algebraMap ℚ L (d / b)) < 1
def v490912 (a : Fin 7) : ℕ := if a = 0 then 1 else (6 + (a : ℕ)) / a
def w133511 {L : Type} [Field L] [Algebra ℚ L] (x y : L) : Prop := ∃ (T : Finset (Valuation L Γ)) (dg : _ → ℕ)
  (cl : _ → Fin 4 × Fin 7), (∀ v, v ∈ T ↔ w877358 ℚ v ∧ (∃ t, w875373 (v t) = 1) ∧ v (Polynomial.aeval x f) < 1) ∧
  (∀ v ∈ T, ((cl v).2 = 0 ∨ w875373 (v (v957874 c 1 x y (cl v).1)) = (cl v).2) ∧ ∀ g : Fin (dg v + 1) → L, (∀ j, v (g j) ≤ 1) →
    ∃ q : Fin (dg v + 1) → ℚ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1) ∧
  ∑ v ∈ T, dg v * (84 / v490912 (cl v).2) + 168 * Ψ.totalDegree < 84 * Ψ.totalDegree * f.natDegree

section
variable (k : Type) [Field k] (Q : k → Prop)
def up : MvPolynomial (Fin 2) k := Polynomial.aeval (X 0) f
def v364617 (P : MvPolynomial (Fin 2) k) : Prop := P.totalDegree ≤ w354734 n ∧ ∀ m, Q (P.coeff m)
def w112121 (P : MvPolynomial (Fin 2) k) : Prop := v364617 n k Q P ∧ ∃ r : Fin n → Polynomial k,
  (∀ j, v364617 n k Q (Polynomial.aeval (X 0) (r j))) ∧ map (Int.castRingHom k) Ψ ∣
    P ^ n + ∑ j, Polynomial.aeval (X 0) (r j) * P ^ (j : ℕ) * (up f k ^ (2 * n ^ 2)) ^ (n - j)
def v692232 : Prop := ∃ (π g h A U : MvPolynomial (Fin 2) k) (r : Polynomial k)
    (E : Fin 4 → Fin 7 → Fin 7 → MvPolynomial (Fin 2) k),
  let F := up f k; let φ := F ^ (2 * n ^ 2); let Z := fun P => map (Int.castRingHom k) Ψ ∣ P
  (∀ P ∈ [π, g, h], w112121 n Ψ f k Q P) ∧ (∀ i a j, w112121 n Ψ f k Q (E i a j)) ∧ v364617 n k Q A ∧ v364617 n k Q U ∧
  A.totalDegree + 2 * v258725 n < v258725 n * f.natDegree ∧ r.Monic ∧ v364617 n k Q (Polynomial.aeval (X 0) r) ∧
  Z (U * A - Polynomial.aeval (X 0) r) ∧ Z (π ^ n - F * g * φ ^ (n - 1)) ∧ Z (∑ i, ∑ a, E i a 0 - φ - F * h) ∧
  ∀ i a, (a ≠ 0 → Z (E i a 0 * v957874 c 1 (X 0) (X 1) i * φ - π * E i a 1 - F * E i a 2 * φ) ∧
      Z (E i a 0 * π ^ (a : ℕ) - (v957874 c 1 (X 0) (X 1) i * E i a 3 + F ^ 7 * E i a 4) * φ ^ (a : ℕ))) ∧
    Z ((E i a 0 * A - F ^ v258725 n * E i a 6) * φ ^ (v258725 n / v490912 a) - π ^ (v258725 n / v490912 a) * E i a 5)
end

def w065918 : Prop := ∀ m k (H : MvPolynomial (Fin 3) ℤ) (s : Fin 4 → ℤ), H ≠ 0 → H.IsHomogeneous k → v992012 m H →
  eval (Fin.init s) H = 0 → v774258 s → Finset.univ.gcd s = 1 →
  ∃ Ψ c a b d, Frame ((m + 3) ^ 3) Ψ c s a b d
def v782116 : Prop := ∀ n Ψ c s a b d, Frame n Ψ c s a b d → ∃ f, v665085 n Ψ c f
def v374654 : Prop := ∀ n Ψ c f s a b d, Frame n Ψ c s a b d → v665085 n Ψ c f → w808530 f a b ≠ 0 →
  ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (x y : L), v296206 Ψ a b d L x y
def w822221 : Prop := ∀ n Ψ c s a b d (L : Type) [Field L] [Algebra ℚ L] (x y t z : L) (p : Polynomial ℚ),
  Frame n Ψ c s a b d → Odd (v925712 s) → v296206 Ψ a b d L x y → Squarefree p → p.natDegree = 3 → v645675 p t z →
  ¬ v804745 (v957874 c 1 x y) fun _ => {e | e = 0 ∨ 7 ≤ e}
def v028199 : Prop := ∀ n Ψ c f s a b d (L : Type) [Field L] [Algebra ℚ L] (x y : L), Frame n Ψ c s a b d →
  Odd (v925712 s) → v665085 n Ψ c f → v296206 Ψ a b d L x y → w133511 Ψ c f x y
def w806347 : Prop := ∀ n Ψ c f s a b d (L : Type) [Field L] [Algebra ℚ L] (x y : L), Frame n Ψ c s a b d →
  v665085 n Ψ c f → v296206 Ψ a b d L x y → w133511 Ψ c f x y → v692232 n Ψ c f ℚ fun _ => True
def v472481 : Prop := ∀ G n Ψ c f s a b d, w830581 G → Frame n Ψ c s a b d → v665085 n Ψ c f →
  (v692232 n Ψ c f ℚ fun _ => True) → ∃ (F : Type) (_ : Field F) (_ : NumberField F),
    w769429 (w771071 G n) (w771071 G n) F ∧ v692232 n Ψ c f F fun q => logHeight₁ q ≤ w771071 G n
def w777685 : Prop := ∀ n (J : ℕ) Ψ c f s a b d (F : Type) [Field F] [NumberField F] (g a' b' : ℤ),
  Frame n Ψ c s a b d → v665085 n Ψ c f → w769429 J J F → (v692232 n Ψ c f F fun q => logHeight₁ q ≤ J) →
  a = g * a' → b = g * b' → IsCoprime a' b' → w808530 f a' b' ≠ 0 →
  max a'.natAbs b'.natAbs ≤ 2 ^ (J + w354734 n) ^ 3 ∨
    w856042 (w808530 f a' b').natAbs ^ v258725 n * max a'.natAbs b'.natAbs ^ (2 * v258725 n + 1) ≤
      v925712 s ^ v258725 n * 2 ^ (J + w354734 n) ^ 6 * max a'.natAbs b'.natAbs ^ (v258725 n * f.natDegree)
def v687229 : Prop := ∀ n Ψ c s a b d (g a' b' : ℤ), Frame n Ψ c s a b d → a = g * a' → b = g * b' →
  ∀ i, (s i).natAbs ≤ 2 ^ (3 * n + 2) * max a'.natAbs b'.natAbs

def w349912 : Prop := w656702 → w068118 → w763275 → w822221
def w625959 : Prop := w216952 → w040873 → w822221 → v028199
def w893810 : Prop := ∀ e K G ρ, w015560 e K → w793295 ρ → w830581 G → w065918 → v782116 → v374654 →
  v028199 → w806347 → v472481 → w777685 → v687229 → v534810 e K G ρ

end w439130.w559789.w451509
