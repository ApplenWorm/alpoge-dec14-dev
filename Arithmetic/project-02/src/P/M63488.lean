import P.M33352

noncomputable section
namespace w439130.A
open w357961.w560388.w846893 MvPolynomial w439130.v896959

def w822858 : Prop := ∀ s l m κ d r : ℕ, 1 ≤ d → 2 ≤ r →
  r ^ 2 < w500368 d r s l m κ ∧ κ < w500368 d r s l m κ ∧ w932453 r s l m ≤ w500368 d r s l m κ

def w633485 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m k : ℕ) (j : Fin 7), 1 ≤ k →
  w199037 p (w049505 r m) (w357961.w080701.w702044 p) (map (Int.castRingHom _) (rel r j)) ∈ w635708 p (w357961.w080701.w702044 p) r m k

def w867010 : Prop := ∀ (p : ℕ) [Fact p.Prime] (d r m k : ℕ) (i : Fin d),
  (w635708 p (w357961.w080701.w702044 p) r m k).map (w126839 p (w357961.w080701.w702044 p) d r m i).toLinearMap ≤
      w402618 p (w357961.w080701.w702044 p) d r m k ∧
    (∀ f : MvPolynomial (v574918 r) (w357961.w080701.w702044 p), w126839 p _ d r m i (w199037 p (w049505 r m) _ f) =
      w199037 p (w225893 d r m) _ (rename (fun y => (y, i)) f)) ∧
    ∀ (τ : v574918 r → ℝ) (x : ℝ) (Q : v129527 (w357961.w080701.w702044 p) (w049505 r m)), Q ∈ w271546 p (w049505 r m) _ τ x →
      w126839 p _ d r m i Q ∈ w271546 p (w225893 d r m) _ (fun y => τ y.1) x

def w286607 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (P : v129527 (w357961.w080701.w702044 p) (w158898 2 (m + 1))),
  2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p →
  P ∈ w516496 p (w357961.w080701.w702044 p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ∃ w300491 : v129527 (w357961.w080701.w702044 p) (w049505 r m),
    ev (p := p) (w357961.w080701.w702044 p) (w158898 2 (m + 1)) (w472556 p (w357961.w080701.w702044 p) r m) P =
      (w569591 p _ r m v574918.v599770 * w569591 p _ r m v574918.v641011) ^ w191955 r s l m * w300491 ∧
    w300491 ∈ w271546 p (w049505 r m) _ (w502878 {v574918.v604374}) ((w355979 m * (l + s) : ℕ) : ℝ) ∧
    w300491 ∈ w271546 p (w049505 r m) _ (w502878 {v574918.w277002}) ((w355979 m * (l + s) : ℕ) : ℝ) ∧
    w300491 ∈ w271546 p (w049505 r m) _ (w502878 {v574918.v599770}) ((w355979 m * (l + 2 * s * r) : ℕ) : ℝ) ∧
    w300491 ∈ w271546 p (w049505 r m) _ (w502878 {v574918.v641011}) ((w355979 m * (l + 2 * s * r) : ℕ) : ℝ) ∧
    w300491 ∈ w271546 p (w049505 r m) _ (w502878 ({v574918.v604374, v574918.w277002, v574918.v599770, v574918.v641011}ᶜ)) 0

def w877826 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (P : v129527 (w357961.w080701.w702044 p) (w158898 2 (m + 1)))
  (w300491 : v129527 (w357961.w080701.w702044 p) (w049505 r m)), 2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p → w932453 r s l m ≤ k →
  P ∈ w516496 p (w357961.w080701.w702044 p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ev (p := p) (w357961.w080701.w702044 p) (w158898 2 (m + 1)) (w472556 p (w357961.w080701.w702044 p) r m) P =
      (w569591 p _ r m v574918.v599770 * w569591 p _ r m v574918.v641011) ^ w191955 r s l m * w300491 →
  w300491 ∈ (Submodule.span (w357961.w080701.w702044 p) {w569591 p _ r m v574918.v034202 ^ (w355979 m * (l - (2 * s + 1)))} ⊔
    w635708 p (w357961.w080701.w702044 p) r m k) * w271546 p (w049505 r m) _ 1 (w932453 r s l m)

def w996287 : Prop := w822858 → w633485 → w867010 → w286607 → w877826 →
  ∀ (s l m κ d r k : ℕ), 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → w500368 d r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p →
  ∀ (h : MvPolynomial (Fin 2) (w357961.w080701.w702044 p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
  w199037 p _ (w357961.w080701.w702044 p) h ∈ w693388 p (w357961.w080701.w702044 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
  ∀ τ : v574918 r → ℝ, (∀ x, 0 ≤ τ x) →
  w199037 p (w225893 d r m) _ (w249105 (w357961.w080701.w702044 p) d r h κ δ 0) ∈
    (w749925 p (w357961.w080701.w702044 p) d r m k τ (w868153 d r s l m κ τ) (v387176 d s l m κ) 1 ⊔
      w402618 p (w357961.w080701.w702044 p) d r m k) * w271546 p (w225893 d r m) _ 1 ((w500368 d r s l m κ / 2 : ℕ) : ℝ)

def w022056 : Prop := ∀ (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d),
  h ≠ 0 → h.IsHomogeneous δ →
  ∃ Q₁ Q₂ Q₃ Q₄ : MvPolynomial (v574918 r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
    Q₃.totalDegree ≤ 3 * G + δ ∧ Q₄.totalDegree ≤ 3 * G + δ ∧
    X (v574918.c, i) ^ δ * X (v574918.m, i) ^ G =
      w368838 K d r h i * Q₁ + X (v574918.c, i) ^ G * Q₂ + w889142 K d r 4 i * Q₃ + w889142 K d r 5 i * Q₄

def w200596 : Prop := w633485 → w867010 → w022056 →
  ∀ (s l m κ d r k : ℕ), 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → w500368 d r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p →
  ∀ (h : MvPolynomial (Fin 2) (w357961.w080701.w702044 p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ → ∀ j < d,
  w199037 p (w225893 d r m) _ (w249105 (w357961.w080701.w702044 p) d r h κ δ (j + 1)) ∈
    (Submodule.span (w357961.w080701.w702044 p) {(∏ i, w199037 p (w225893 d r m) _ (X (v574918.c, i))) ^ w354531 d κ (j + 1)} ⊔
      w402618 p (w357961.w080701.w702044 p) d r m k ⊔
      Submodule.span (w357961.w080701.w702044 p) {w199037 p (w225893 d r m) _ (w249105 (w357961.w080701.w702044 p) d r h κ δ j)}) *
    w271546 p (w225893 d r m) _ 1 ((w500368 d r s l m κ / 2 : ℕ) : ℝ)

def w892280 : Prop := ∀ (s l m κ d r : ℕ), 1 ≤ d → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime]
  (h : MvPolynomial (Fin 2) (w357961.w080701.w702044 p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
  ∀ τ : v574918 r → ℝ, (∀ x, 0 ≤ τ x) → ∀ j, 1 ≤ j → j ≤ d →
  w199037 p (w225893 d r m) _ (w249105 (w357961.w080701.w702044 p) d r h κ δ j) ∈ w271546 p (w225893 d r m) _ 1 (w500368 d r s l m κ : ℝ) ∧
  w199037 p (w225893 d r m) _ (w249105 (w357961.w080701.w702044 p) d r h κ δ j) ∈
    w271546 p (w225893 d r m) _ (fun x => τ x.1) (w868153 d r s l m κ τ j)

def w348443 : Prop := ∀ (p : ℕ) [Fact p.Prime] (d r m k w219224 : ℕ) (τ : v574918 r → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ)
  (F : ℕ → v129527 (w357961.w080701.w702044 p) (w225893 d r m)), 1 ≤ d → 2 * w219224 ≤ k →
  F 0 ∈ (w749925 p (w357961.w080701.w702044 p) d r m k τ γ g 1 ⊔ w402618 p (w357961.w080701.w702044 p) d r m k) *
    w271546 p (w225893 d r m) _ 1 (w219224 : ℝ) →
  (∀ j < d, F (j + 1) ∈ (Submodule.span (w357961.w080701.w702044 p) {(∏ i, w199037 p (w225893 d r m) _ (X (v574918.c, i))) ^ g (j + 1)} ⊔
      w402618 p (w357961.w080701.w702044 p) d r m k ⊔ Submodule.span (w357961.w080701.w702044 p) {F j}) * w271546 p (w225893 d r m) _ 1 (w219224 : ℝ)) →
  (∀ j, 1 ≤ j → j ≤ d → F j ∈ w271546 p (w225893 d r m) _ 1 (k : ℝ) ∧ F j ∈ w271546 p (w225893 d r m) _ (fun x => τ x.1) (γ j)) →
  F d ∈ w749925 p (w357961.w080701.w702044 p) d r m k τ γ g (d + 1)

def w676097 : Prop := ∀ (K : Type) [Field K] (d r κ δ : ℕ) (h : MvPolynomial (Fin 2) K),
  w249105 K d r h κ δ d = ∏ i, X (v574918.c, i) ^ w476057 d κ δ i * X (v574918.m, i) ^ w111033 d κ i

end w439130.A
