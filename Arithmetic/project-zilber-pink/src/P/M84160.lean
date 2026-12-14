import P.M99170
import P.M74154

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961 w357961.w075803 w357961.w560388 w357961.w560388.w779380 w357961.w560388.w846893 w439130.E.w497490
open w357961.w080701 (w702044 w630197)

section Algebra
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def v367619 (D : ℕ) (x : v973332 dep → v608917 p) (y : ι → v608917 p) : Prop :=
  ∀ β : v973332 dep, (WittVector.frobenius)^[D + β.1.2] (x β) = (WittVector.frobenius)^[dep β.1.1 - 1] (y β.1.1)

def w785776 (π : ∀ N : ℝ, v129527 (w702044 p) dep →ₗ[w702044 p] w461399 p dep (w702044 p) N) (e : v129527 (w702044 p) dep) (y : ι → v608917 p) : Prop :=
  MvPolynomial.constantCoeff e = 1 ∧ ∀ N : ℝ, N ≤ p → ∀ (T : Finset ι) (θ : ℝ),
    ((w582451 p dep (w702044 p) (w502878 T) θ).map (LinearMap.mulLeft (w702044 p) e)).map (π N) =
      w181772 p dep (w702044 p) N (w084218 dep (w702044 p) y (w502878 T) θ)

def w666214 {A : Type} [Ring A] [Algebra (w702044 p) A] (D : ℕ) (t : v174850 (w846893.w088082 dep) →₀ A)
    (ϱ : v129527 (w702044 p) dep →ₐ[w702044 p] A) (e : v129527 (w702044 p) dep) (x : v973332 dep → v608917 p) : Prop :=
  ∃ J ∈ w189907 p (w702044 p) t fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2),
    ϱ e - val t x * J ∈ w189907 p (w702044 p) t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)
end Algebra

def w214751 : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  ∃ π e, ∃ χ : (ι → v608917 p) → v129527 (w702044 p) dep, v411299 p dep (w702044 p) π e ∧ (∀ y, w785776 π (χ y) y) ∧
    ∀ (A : Type) [Ring A] [Algebra (w702044 p) A] (D : ℕ) (t : v174850 (w846893.w088082 dep) →₀ A), w710721 p (w702044 p) t →
      (∀ I (β : v973332 dep), p ^ (D + β.1.2 + 1) ≤ w731930 p I β → t I = 0) →
      ∃ ϱ ν, Lift p (w702044 p) D t e ϱ ν ∧ ∀ x y, v367619 D x y → w666214 D t ϱ (χ y) x

def w421389 : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : w322504.{0} (w702044 p)) (κ : ℝ) (X : w207321 p Ω j κ) (P : w478944), P.v364617 j κ → ∀ c : ℕ, ∀ᶠ D in atTop, ∀ u : w592318 X D c,
    ∃ m : v974137 X P D, ∀ (x : B → v608917 p) (T : Finset B) (Y : ℝ → Ω.Sub Unit), T.Nonempty →
      (∀ a, (X.Y 0 (w344779 T) 0 a).v945542 (u.U x).1 ≤ Y (a - c / (p : ℝ) ^ D)) →
      ∀ d (a : ℝ), a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - w779380.w726233 p j D d β) → (m.a.G.v121055 {d}).v945542 (w165243 m.a.T x) ≤ m.lift (Y a)

section w725681
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : w342987 dep)
structure w837462 (y : ι → v608917 S.p) (T : Finset ι) (Y : ℝ → S.Ω.Sub Unit) : Prop where
  len : ∀ a, w322504.w553964 (S.X.M S.P ⊓ Y a ⊔ S.X.v129527 S.P) = w322504.w553964 (S.X.M S.P ⊓ S.X.Y 0 (w344779 (v834982 dep T)) 0 a ⊔ S.X.v129527 S.P)
  move : ∃ (x : v973332 dep → v608917 S.p) (e : v129527 (w702044 S.p) dep), w785776 S.h.π e y ∧ w666214 S.w396367 S.m.a.T S.h.ϱ e x ∧
    ∀ d (a : ℝ), a ≤ ∑ β ∈ v834982 dep T, (S.P.A + S.P.Δ - 3 - w779380.w726233 S.p (w957165 dep) S.w396367 d β) →
      (S.m.a.G.v121055 {d}).v945542 (w165243 S.m.a.T x) ≤ S.m.lift (Y a)
def w496447 (Z : S.Ω.Sub Unit) (b : Submodule (w702044 S.p) (w461399 S.p dep (w702044 S.p) S.P.N)) : Prop :=
  (∃ y T Y θ, (v834982 dep T).Nonempty ∧ w837462 S y T Y ∧
    Z = S.X.M S.P ⊓ Y ((v834982 dep T).card * S.P.A - θ) ⊔ S.X.v129527 S.P ∧
    b = w181772 S.p dep (w702044 S.p) S.P.N (w084218 dep (w702044 S.p) y (w502878 T) θ)) ∨ S.Pair Z b
end w725681

def w754619 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  w681707 dep (w002476 (o097893 dep) C₀) 1 fun S C => ∀ t, S.v893965 t C₀ → ∀ y T Y θ, (v834982 dep T).Nonempty → w837462 S y T Y →
    w919496.v560712 (S.w626286 t (S.X.M S.P ⊓ Y ((v834982 dep T).card * S.P.A - θ) ⊔ S.X.v129527 S.P))
      (S.v804134 t (w181772 S.p dep (w702044 S.p) S.P.N (w084218 dep (w702044 S.p) y (w502878 T) θ))) ≤ C * S.P.ε * S.X.w702372 S.P

def w095010 : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  w681707 dep (w981723 (o097893 dep)) 1 fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : w689164 α),
    (x.v783589 fun a => w496447 S (Z a) (b a)) → (y.v783589 fun a => w496447 S (Z a) (b a)) →
    |w919496.rel (x.eval Z) (y.eval Z) - S.X.w702372 S.P * (w850890 (x.eval b) (y.eval b) /
      Module.finrank (w702044 S.p) (w461399 S.p dep (w702044 S.p) S.P.N))| ≤ C * (w756867 x + w756867 y) * S.P.ε * S.X.w702372 S.P

def w232123 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) (n : ℕ) (ζ : w745122 W n) (ξ : w672285 W n)
  (κ σ : ℝ) (l : ℝ≥0) {ι A A' : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  (dep : ι → ℕ) (Z : A → w131897 → ZMod (p ^ n)) (w : G.w536022 dep → A → v608917 p) (Z' : A' → w131897 → ZMod (p ^ n))
  (w' : G.w536022 dep → A' → v608917 p) (x : w689164 (G.v995607 dep (ι → v608917 p))), w565755 ζ ξ κ l → w369767 (fun ω α => Z α ω) →
    w012146 (Matrix.of w) → w369767 (fun ω α => Z' α ω) → w012146 (Matrix.of w') →
    w919496.val (x.eval (w130487 ξ Z w σ)) = w919496.val (x.eval (w130487 ξ Z' w' σ))

def w950152 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w630197 p) (n : ℕ) (ζ : w745122 W n) (ξ : w672285 W n)
  (κ : ℝ) (l : ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (E : G.w536022 dep → w131897 → ZMod (p ^ n))
  (s : Finset (ι → v608917 p)), p ≠ 2 → (∀ i, dep i ≤ n) → w565755 ζ ξ κ l → w369767 (fun ω α => E α ω) →
    ∃ (d : w704127 ζ κ (w957165 dep) E) (c : ℕ), ∀ᶠ D in atTop, ∃ u : w592318 d.w281695 D c, ∀ y ∈ s, ∀ x, v367619 D x y →
      ∀ (T : Finset (v973332 dep)) (a : ℝ), (d.w281695.Y 0 (w344779 T) 0 a).v945542 (u.U x).1 ≤
        w130487 ξ E (fun α => Pi.single α 1) 1
          ⟨fun i => (WittVector.frobenius)^[dep i - 1] (y i), w344779 T, 0, a - c / (p : ℝ) ^ D⟩

def w078176 : Prop := w978796 → w805905 → w069973 → w754619
def w537809 : Prop := w327390 → w754619 → w300378 → w649467 → w978796 → w821714 → w095010
def w337679 : Prop := w214751 → w421389 → w232123 → w950152 → w095010 →
  w680903 w780137

end w439130.w906888
