import P.M43991

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

set_option linter.unusedVariables false

def v073901 : Prop := ∀ (k : Type) [Field k] (β : Valuation k ℝ≥0) (L : ℕ) (Λ : Finset ℕ) (p : Polynomial k) (c e : k)
  (t : ℝ), β (L.factorial : k) = 1 → (∀ l ∈ Λ, l ≤ L) → p.natDegree < Λ.card → e ≠ 0 →
    (∀ l ∈ Λ, v115716 β (p.eval (c + l * e)) ≤ t) → w290733 (v115716 β) p c (β e) ≤ t

def v703907 : Prop := w501129 fun k K _ _ _ X _ b => ∀ w : ℕ, ∀ φ ∈ X.R w 0,
  (∀ w' : ℕ, ∀ ψ ∈ X.R w' 0, φ * ψ ∈ X.R (w + w' : ℕ) 0) ∧
  (∀ ψ ∈ X.R w 0, φ * X.D ψ - ψ * X.D φ ∈ X.R (2 * w + 1 : ℕ) 0) ∧
  (∀ y : w877358 k K, y.v494659 0 X.x → y.v494659 0 (φ * v809484 X b ^ w)) ∧
  ∀ y : w877358 k K, y.v494659 0 X.x → y.val X.x ∉ Set.range b → y.v494659 0 φ ∧ y.v494659 0 (X.D φ)

def w506448 : Prop := w501129 fun k K _ _ _ X _ b => ∀ (β : Valuation k ℝ≥0) (N w : ℕ), v957260 X ≤ N →
  β (N.factorial : k) = 1 → ∀ φ ∈ X.R w 0, (φ ≠ 0 → 0 < w482155 (v115716 β) X b w φ) ∧ ∀ y : w877358 k K, y.v494659 0 X.x →
    y.val X.x ∉ Set.range b → v115716 β (y.val φ) * (⨅ l, v115716 β (y.val X.x - b l)) ^ w ≤ w482155 (v115716 β) X b w φ

def w014970 : Prop := w501129 fun k K _ _ _ X s b => ∀ (β : Valuation k ℝ≥0) (L w : ℕ), 0 < w → w514595 X s w L →
  β (L.factorial : k) = 1 → ∀ φ ∈ X.R w 0, ∀ t : ℝ, 0 ≤ t →
    (∀ y ∈ w623496 X b L, v115716 β (y.val φ) * (⨅ l, v115716 β (y.val X.x - b l)) ^ w ≤ t) → w482155 (v115716 β) X b w φ ≤ t

def w694177 (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (_ : Frame k K) (s : ℕ) (_ : Fin s → k)
    (_ _ M : ℕ) (_ : Fin M → w877358 k K) (r : ℕ), (Fin r → K) → Prop) : Prop :=
  w501129 fun k K _ _ _ X s b => ∀ (L w M : ℕ) (Q : Fin M → w877358 k K) (r : ℕ) (f : Fin r → K), 0 < w →
    w514595 X s w L → Set.range Q = w623496 X b L → (∀ i, f i ∈ X.R w 0) → p k K X s b L w M Q r f

def v819083 : Prop := w694177 fun k K _ _ _ X s b L w M Q r f =>
  (LinearIndependent k f → LinearIndependent k (w479701 Q f)) ∧
  (∀ (r' : ℕ) (g : Matrix (Fin r') (Fin r) k), w479701 Q (fun i => ∑ j, g i j • f j) = g * w479701 Q f ∧
    w479701 Q (fun i => X.D (∑ j, g i j • f j)) = g * w479701 Q fun j => X.D (f j)) ∧
  ∀ v : AbsoluteValue k ℝ, (∀ j, ∃ c, c ≠ 0 ∧ wt v b (fun j => (Q j).val X.x) w j = v c) ∧
    (IsNonarchimedean v → v (L.factorial : k) = 1 → ∀ a,
      w482155 v X b w (∑ i, a i • f i) = w225675 v (w479701 Q f) (wt v b (fun j => (Q j).val X.x) w) a)

def v409689 : Prop := w501129 fun k K _ _ _ X _ b => ∀ L, ∃ (M : ℕ) (Q : Fin M → w877358 k K), Set.range Q = w623496 X b L

def v645707 : Prop := w694177 fun k K _ _ _ X s b L w M Q r f => v359387 X w f →
  (∃ (σ : Fin r → Fin M) (f' : Fin r → K), v359387 X w f' ∧ (w479701 Q f').submatrix id σ = 1) ∧
  ∀ (σ : Fin r → Fin M) (f' : Fin r → K), v359387 X w f' → (w479701 Q f').submatrix id σ = 1 →
    ((w479701 Q f).submatrix id σ).det ≠ 0 ∧ w479701 Q f = (w479701 Q f).submatrix id σ * w479701 Q f' ∧
      ∀ T : Subfield k, (∀ i j, w479701 Q f i j ∈ T) → ∀ i j, w479701 Q f' i j ∈ T

def w780933 (p : ∀ (S : v088177) (k K : Type) [Field k] [Field K] [Algebra k K], w194980 k K S → Prop) : Prop :=
  ∀ (S : v088177) (k K : Type) [Field k] [Field K] [Algebra k K] [w030724 k K] (D : w194980 k K S), D.w619450 → p S k K D

def v388836 : Prop := w780933 fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v → ∀ ν : Fin S.g,
  (∀ t, ∃ c, (D.v382616 ν).w676237 v ν t = v c) ∧ 0 < w085440 v ((D.v382616 ν).w722740 ν) ((D.v382616 ν).w676237 v ν) ∧
    ∀ η, η ∈ v737671 v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) ν ↔
      ∃ a, w225675 v ((D.v382616 ν).w722740 ν) ((D.v382616 ν).w676237 v ν) a ≤ 1 ∧ η = ∑ i, a i • D.G ν 2 i

def w216880 : Prop := w780933 fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v →
  v (S.L.factorial : k) = 1 → ∀ ν : Fin S.g, 0 ≤ (D.v382616 ν).delta v (wt v D.b D.v952775.ξ) ∧ 0 ≤ (D.v382616 ν).v384309 v ν ∧
    v692232 v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) ν D.u ((D.v382616 ν).delta v (wt v D.b D.v952775.ξ)) ((D.v382616 ν).v384309 v ν) ∧
    ∀ θ, 0 ≤ θ → v692232 v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) ν D.u 0 θ →
      (D.v382616 ν).delta v (wt v D.b D.v952775.ξ) = 0 ∧ (D.v382616 ν).v384309 v ν ≤ θ

def w312607 : Prop := ∀ (S : v088177) (K : Type) [Field K] (A : Subfield K) (z : v476208 K S) (ν : ℕ)
  (ω : v359570 K → ℕ → Fin S.M → ℝ), z.v251885 A → (∀ w j, v174850 A fun τ => ω τ w j) →
    w540363 A (fun τ => (z.map τ.φ).v384309 τ.v ν) ∧ w540363 A fun τ => (z.map τ.φ).delta τ.v (ω τ)

def w483365 : Prop := ∀ (K : Type) [Field K] (A : Subfield K),
  (∀ (s M w : ℕ) (b : Fin s → K) (ξ : Fin M → K), (∀ i, b i ∈ A) → (∀ j, ξ j ∈ A) → ∀ j,
    v174850 A fun τ => wt τ.v (fun i => τ.φ (b i)) (fun j => τ.φ (ξ j)) w j) ∧
  ∀ (S : v088177) (z : v037641 K S), z.v251885 A → w540363 A (fun τ => (z.map τ.φ).w353121 τ.v) ∧ w540363 A fun τ => (z.map τ.φ).w464261 τ.v

def v732650 : Prop := ∀ (k : Type) [Field k] (s r n' : ℕ) (p : Fin n' → MvPolynomial (Fin s) ℤ) (b : Fin s → k)
  (u : Fin r → Fin s → k), (w673959 p b u → ∀ d : Derivation ℤ k k, ∃ c : Fin r → k, ∀ i, d (b i) = ∑ a, c a * u a i) ∧
  ∀ (I k' : Type) [Field k'] (U : Filter I) (φ : I → k → k'), w722995 U (B := fun _ => k') φ →
    ∀ᶠ i in U, w673959 p (fun j => φ i (b j)) (fun a j => φ i (u a j)) ↔ w673959 p b u

def w578264 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), v696127 L t →
  ∃ d : Derivation ℤ Ω Ω, d t = 1 ∧ ∀ c, d (algebraMap L Ω c) = 0

def v262492 : Prop := w460624 fun L Ω F _ _ _ _ _ _ t C => ∀ (s N w M r : ℕ) (b : Fin s → Ω) (Q : Fin M → w877358 Ω F)
  (f : Fin r → F), v782116 C.X b → 0 < w → w514595 C.X s w N → Set.range Q = w623496 C.X b N → v359387 C.X w f →
  w092911 (C.ν w) (C.X.R w 0) → ∀ ψ : w267866 L t → ℝ,
    (∀ β, ψ β = Real.log (w085440 (w691979 β.1) (w479701 Q f) (wt (w691979 β.1) b (fun j => (Q j).val C.X.x) w))) →
      v114827 ψ ∧ v463997 ψ = -w180682 (C.ν w) (C.X.R w 0)

def w207321 : Prop := w780933 fun S Ω F _ _ _ D => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω) (n' : ℕ)
  (p : Fin n' → MvPolynomial (Fin S.s) ℤ), v696127 L t → w670288 S.g S.n₀ S.n₁ S.A → w673959 p D.b D.u →
    v114827 (fun β : w267866 L t => D.v952775.w353121 (w691979 β.1)) → 0 ≤ v463997 fun β : w267866 L t => D.v952775.w464261 (w691979 β.1)

def w515021 : Prop := w824612 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (S : v088177) (D : w194980 k₀ F₀ S), D.X = X₀ →
  D.w619450 → ∀ᶠ i in U, (D.push (X i) (φ i) (Φ i) (sp i)).w619450 ∧ (D.push (X i) (φ i) (Φ i) (sp i)).v952775 = D.v952775.map (φ i)

def v869863 {E : Type} [Field E] [NumberField E] [Algebra E w687479] (T : Ext E) (y : AbsoluteValue w687479 ℝ → ℝ) : Prop :=
  (Function.support fun v => y (T.fin v)).Finite

def v061018 : Prop := w769940 fun I U K _ φ κ _ a => ∀ (S : v088177) (F : Type) [Field F] [Algebra K F] [w030724 K F]
  (D : w194980 K F S) (n' : ℕ) (p : Fin n' → MvPolynomial (Fin S.s) ℤ) (A : Subfield K), D.w619450 →
  w670288 S.g S.n₀ S.n₁ S.A → w673959 p D.b D.u → D.v952775.v251885 A → ∀ ε > (0 : ℝ), ∃ (C : ℝ) (Z : Finset K), (Z : Set K) ⊆ A ∧
    ∀ᶠ i in U, v010040.w066914 fun E _ _ _ => ∀ T : Ext E, (∀ c ∈ Z, w231743 E (φ i c)) →
      v869863 T (fun v => (D.v952775.map (φ i)).w464261 v) ∧
        -(finrank ℚ E * (ε * ht (fun t => φ i (a t)) + C)) ≤ T.v333875 fun v => (D.v952775.map (φ i)).w464261 v

def v866444 : Prop := v010040.w066914 fun E _ _ _ => ∀ T : Ext E, (∀ v, IsNonarchimedean (T.fin v)) ∧
  (∀ y y', v869863 T y → v869863 T y' → v869863 T (fun v => y v + y' v) ∧ T.v333875 (fun v => y v + y' v) = T.v333875 y + T.v333875 y' ∧
    ∀ c : ℝ, (∀ v, y (T.inf v) ≤ y' (T.inf v) + c) → (∀ v, y (T.fin v) ≤ y' (T.fin v)) →
      T.v333875 y ≤ T.v333875 y' + finrank ℚ E * c) ∧
  (∀ y (c : ℝ), v869863 T y → v869863 T (fun v => c * y v) ∧ T.v333875 (fun v => c * y v) = c * T.v333875 y) ∧
  (∀ (ι : Type) [Fintype ι] (y : ι → AbsoluteValue w687479 ℝ → ℝ), (∀ i, v869863 T (y i)) →
    v869863 T (fun v => ∑ i, y i v) ∧ T.v333875 (fun v => ∑ i, y i v) = ∑ i, T.v333875 (y i)) ∧
  ∀ a, w231743 E a → v869863 T (fun v => Real.log (v a)) ∧ T.v333875 (fun v => Real.log (v a)) = 0

def v850939 : Prop := ∀ (κ : Type) [Fintype κ] (a : κ → w687479) (h : ℝ), (∀ t, ht ![a t] ≤ h) → ht a ≤ Fintype.card κ * h

def w022940 : Prop := ∀ N : ℕ, ∃ A : ℝ, 0 ≤ A ∧ v010040.w066914 fun E _ _ _ => ∀ (T : Ext E) (s : ℕ) (b : Fin s → w687479)
  (i j : Fin s) (l : ℕ) (ξ : w687479), s ≤ N → l ≤ N → (∀ i, w231743 E (b i)) → ξ = b i + l * (b j - b i) → ξ ∉ Set.range b →
    v869863 T (fun v => -Real.log (⨅ l, v (ξ - b l))) ∧
      T.v333875 (fun v => -Real.log (⨅ l, v (ξ - b l))) ≤ finrank ℚ E * (A * (ht b + 1))

structure w280338 {E K : Type} [Field E] [NumberField E] [Algebra E w687479] [Field K] [Algebra w687479 K] (T : Ext E)
    {S : v088177} (D : w194980 w687479 K S) (N : ℕ) (f : Fin (dim S.g S.m) → K) (y l : AbsoluteValue w687479 ℝ → ℝ) : Prop where
  fs : v869863 T y ∧ v869863 T l
  w907786 : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim S.g S.m) → w877358 w687479 K, (∀ j, (Q j).v494659 0 D.X.x) →
    Real.exp (l v) * w881399 v D.X D.b S.m f Q ≤ 1
  inf : ∀ v, (2 * S.g - 2) * v798554 (T.inf v) D.b D.u S.r ≤ y (T.inf v)
  fin : ∀ v, (2 * S.g - 2) * v798554 (T.fin v) D.b D.u S.r ≤ y (T.fin v) ∨ T.fin v (N.factorial : w687479) = 1 ∧
    ∃ (ν : Fin S.g) (θ : ℝ), 0 ≤ θ ∧ v692232 (T.fin v) D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) ν D.u 0 θ ∧ (2 * S.g - 2) *
      (θ + v798554 (T.fin v) D.b D.u S.r - v798554 (T.fin v) D.b D.u 1) + 3 * ν * v918804 (T.fin v) (D.q ν) ≤ y (T.fin v)

def w165880 : Prop := w694177 fun k K _ _ _ X s b L w M Q r f => ∀ v : AbsoluteValue k ℝ,
  w860467 v X b L w f = w085440 v (w479701 Q f) (wt v b (fun j => (Q j).val X.x) w)

def w418873 {K : Type} [Field K] [Algebra w687479 K] (X : Frame w687479 K) {s g : ℕ} (b : Fin s → w687479) (L : ℕ) (f : Fin g → K)
    (Z : Finset w687479) (V : ℝ) : Prop := v359387 X 1 f ∧ v010040.w066914 fun E _ _ _ => ∀ T : Ext E, (∀ a ∈ Z, w231743 E a) →
  v869863 T (fun v => -Real.log (w860467 v X b L 1 f)) ∧ T.v333875 (fun v => -Real.log (w860467 v X b L 1 f)) = finrank ℚ E * V

def v752461 : Prop := ∀ (K : Type) [Field K] [Algebra w687479 K] [w030724 w687479 K] (X : Frame w687479 K) (s g L : ℕ)
  (b : Fin s → w687479), v782116 X b → w514595 X s 1 L → (w236986 w687479 K = g → 2 ≤ g → ∃ f : Fin g → K, v359387 X 1 f) ∧
    ∀ f : Fin g → K, v359387 X 1 f → ∃ Z V, w418873 X b L f Z V

def w789777 : Prop := ∀ g L : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ (K : Type) [Field K] [Algebra w687479 K] [w030724 w687479 K]
  (X : Frame w687479 K) (s : ℕ) (b : Fin s → w687479) (V : ℝ), v782116 X b → w514595 X s 1 L → w303889 X b g L V →
    V ≤ A * (ht b + 1)

def w399436 : Prop := v010040.w066914 fun E _ _ _ => ∀ (T : Ext E) (S : v088177) (K : Type) [Field K] [Algebra w687479 K]
  [w030724 w687479 K] (D : w194980 w687479 K S) (N : ℕ) (f : Fin (dim S.g S.m) → K) (f₁ : Fin S.g → K) Z V y l, D.w619450 →
  S.L ≤ N → v359387 D.X S.m f → w418873 D.X D.b S.L₁ f₁ Z V → (∀ a ∈ Z, w231743 E a) → (∀ i j, w231743 E (w479701 D.Q' f i j)) →
  (∀ i j, w231743 E (w479701 D.Q₁ f₁ i j)) → w280338 T D N f y l → v869863 T (fun v => D.v952775.w464261 v) →
    T.v333875 (fun v => D.v952775.w464261 v) + T.v333875 l ≤ S.m * (S.m - 1) / 2 * T.v333875 y + finrank ℚ E * V

def v751885 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [w030724 k K] (z : Fin 2 → K),
  adjoin k (Set.range z) = ⊤ → ∃ (j : Fin 2) (l l' : ℕ) (X : Frame k K) (s : ℕ) (b : Fin s → k),
    X.x = l' + (z j - l)⁻¹ ∧ v782116 X b ∧ v307400 X b ∧ ∀ i, b i ≠ 0

def w727229 : Prop := w501129 fun k K _ _ _ X _ b => ∀ (z : Fin 2 → K) (J : ℕ × ℕ × ℕ) (w : ℕ),
  (J.1 : k) ∉ Set.range b → ∃ μ : K →ₗ[k] k, ∀ φ ∈ X.R w 0, μ φ = w664351 X z J φ

def w187659 : Prop := w501129 fun k K _ _ _ X _ b => ∀ (z : Fin 2 → K) (w : ℕ), adjoin k (Set.range z) = ⊤ →
  ∀ φ ∈ X.R w 0, (∀ J : ℕ × ℕ × ℕ, (J.1 : k) ∉ Set.range b → w664351 X z J φ = 0) → φ = 0

def v192357 : Prop := w501129 fun k K _ _ _ X _ b => ∀ (z : Fin 2 → K) (w r : ℕ) (f : Fin r → K), v359387 X w f →
  (adjoin k (Set.range z) = ⊤ → ∃ J : Fin r → ℕ × ℕ × ℕ, (∀ j, ((J j).1 : k) ∉ Set.range b) ∧
    (Matrix.of fun i j => w664351 X z (J j) (f i)).det ≠ 0) ∧
  ∀ J : Fin r → ℕ × ℕ × ℕ, (∀ j, ((J j).1 : k) ∉ Set.range b) → (Matrix.of fun i j => w664351 X z (J j) (f i)).det ≠ 0 →
    (∃ e : Fin r → K, v359387 X w e ∧ ∀ i j, w664351 X z (J j) (e i) = if i = j then 1 else 0) ∧
    (∀ f' : Fin r → K, v359387 X w f' → (Matrix.of fun i j => w664351 X z (J j) (f' i)).det ≠ 0) ∧
    ∀ φ ∈ X.R w 0, ∀ ψ ∈ X.R w 0, (∀ j, w664351 X z (J j) φ = w664351 X z (J j) ψ) → φ = ψ

def w836705 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [w030724 k K] (z : Fin 2 → K) (g n₀ n₁ : ℕ),
  adjoin k (Set.range z) = ⊤ → (Frame k K → w236986 k K = g) → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → ∃ (N L : ℕ) (X : Frame k K)
    (s : ℕ) (b : Fin s → k) (e : ∀ w, Fin (dim g w) → K), v307400 X b ∧ v414455 g n₀ n₁ N L z X b e

def v946474 : Prop := w824612 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ X₀ X sp => ∀ (g n₀ n₁ N L : ℕ) (z : Fin 2 → F₀) (s : ℕ)
  (b : Fin s → k₀) (e : ∀ w, Fin (dim g w) → F₀), v414455 g n₀ n₁ N L z X₀ b e →
    ∀ᶠ i in U, v414455 g n₀ n₁ N L (fun j => Φ i (z j)) (X i) (fun j => φ i (b j)) fun w j => Φ i (e w j)

def w938593 : Prop := w075385 fun I U k₀ F₀ k F _ _ _ _ _ _ φ Φ => ∀ (g n₀ n₁ N L : ℕ) (z : Fin 2 → F₀) (s : ℕ)
  (b : Fin s → k₀) (X : ∀ i, Frame k (F i)) (e : ∀ i w, Fin (dim g w) → F i),
  (∀ᶠ i in U, v414455 g n₀ n₁ N L (fun j => Φ i (z j)) (X i) (fun j => φ i (b j)) (e i)) →
    ∃ (X₀ : Frame k₀ F₀) (e₀ : ∀ w, Fin (dim g w) → F₀), v414455 g n₀ n₁ N L z X₀ b e₀ ∧
      ∀ᶠ i in U, (X i).x = Φ i X₀.x ∧ ∀ w ∈ v673867 n₀ n₁, ∀ j, e i w j = Φ i (e₀ w j)

def w147547 (n : ℕ) (p : ∀ (F K : Type) [Field F] [NumberField F] [Algebra F w687479] [Field K] [Algebra w687479 K],
    w209440 F K n → Prop) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Algebra F w687479] [Field K] [Algebra w687479 K]
  [w030724 w687479 K] (C : w209440 F K n), p F K C

def v801307 : Prop := ∀ n, w147547 n fun F K _ _ _ _ _ C => ∀ (g n₀ n₁ N L : ℕ) (X : Frame w687479 K) (s : ℕ)
  (b : Fin s → w687479) (e : ∀ w, Fin (dim g w) → K), v414455 g n₀ n₁ N L C.z X b e → v307400 X b →
    (∀ (γ : w687479 ≃ₐ[F] w687479) i, ∃ j, γ (b i) = b j) ∧ C.v542217 F X.x ∧ ∀ w ∈ v673867 n₀ n₁, ∀ j, C.v542217 F (e w j)

def w728443 : Prop := w769940 fun I U' k₀ _ φ κ _ a => ∀ (U : Ultrafilter I) (F₀ : Type) (K : I → Type) [Field F₀]
  [Algebra k₀ F₀] [∀ i, Field (K i)] [∀ i, Algebra w687479 (K i)] [w030724 k₀ F₀] [∀ i, w030724 w687479 (K i)]
  (Φ : ∀ i, F₀ → K i) (X₀ : Frame k₀ F₀) (X : ∀ i, Frame w687479 (K i)) (g n₀ n₁ N L : ℕ) (z : Fin 2 → F₀) (s : ℕ)
  (b : Fin s → k₀) (e : ∀ w, Fin (dim g w) → F₀), U' = U → w977758 U φ Φ → (∀ᶠ i in U, (X i).x = Φ i X₀.x) →
  v414455 g n₀ n₁ N L z X₀ b e → ∃ C : ℝ, ∀ᶠ i in U, v010040.w066914 fun F _ _ _ => (∀ t, w231743 F (φ i (a t))) →
    ∃ M : ℕ, M ≠ 0 ∧ Real.log M ≤ finrank ℚ F * (C * (ht (fun t => φ i (a t)) + 1)) ∧ ∀ v : AbsoluteValue w687479 ℝ,
      IsNonarchimedean v → v (L.factorial : w687479) = 1 → ∀ w ∈ v673867 n₀ n₁,
        w623087 v (X i) (fun j => φ i (b j)) w (fun j => Φ i (e w j)) (-Real.log (v M))

def w748991 : Prop := ∀ g n n₀ n₁ : ℕ, 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → ∃ (N : ℕ) (A : ℝ), 0 ≤ A ∧
  w147547 n fun F K _ _ _ _ _ C => w236986 w687479 K = g → ∃ (L : ℕ) (X : Frame w687479 K) (s : ℕ) (b : Fin s → w687479)
    (e : ∀ w, Fin (dim g w) → K), v414455 g n₀ n₁ N L C.z X b e ∧ v721114 C g n₀ n₁ N X b e A

def w772140 (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g _ _ _ s r _ _ _ : ℕ) (_ : Frame k K)
    (_ : Fin s → k) (_ : ∀ w, Fin (dim g w) → K), (Fin r → Fin s → k) → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [w030724 k K] (g n₀ n₁ m s r N L L' L₁ : ℕ) (z : Fin 2 → K)
    (X : Frame k K) (b : Fin s → k) (e : ∀ w, Fin (dim g w) → K) (u : Fin r → Fin s → k),
    v414455 g n₀ n₁ N L z X b e → 2 ≤ m → w514595 X s m L' → w514595 X s 1 L₁ → p k K g n₀ n₁ m s r L L' L₁ X b e u

def w806347 : Prop := w772140 fun k K _ _ _ g n₀ n₁ m s r L L' L₁ X b e u => ∀ (A : ℕ) (q : Fin g → k)
  (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k), (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ v673867 n₀ n₁, (c ν w).det ≠ 0) →
    ∃ M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁, w194980.w619450 (S := ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, L, L', L₁, σ, σ', σ₁⟩)
      ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩

def v743419 : Prop := w772140 fun k K _ _ _ g n₀ n₁ m s r L L' L₁ X b e u => ∀ (f' : Fin (dim g m) → K)
  (f₁' : Fin g → K), v359387 X m f' → v359387 X 1 f₁' → ∃ Z : Finset k, ∀ T : Subfield k, (∀ a ∈ Z, a ∈ T) →
    ∀ (A : ℕ) (q : Fin g → k) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k) M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁,
    (∀ ν, q ν ∈ T) → (∀ ν w i j, c ν w i j ∈ T) →
    ∀ D : w194980 k K ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, L, L', L₁, σ, σ', σ₁⟩,
      D = ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩ → D.w619450 →
        D.v952775.v251885 T ∧ (∀ i j, w479701 Q' f' i j ∈ T) ∧ ∀ i j, w479701 Q₁ f₁' i j ∈ T

def v419745 : Prop := ∀ (g n n₀ n₁ A N L₁ m s n' : ℕ) (A₀ ε : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ), 0 ≤ A₀ →
  w670288 g n₀ n₁ A → 2 ≤ m → 0 < ε → ∃ A₂ : ℝ, w147547 n fun F K _ _ _ _ _ C => ∀ (L : ℕ) (X : Frame w687479 K)
    (b : Fin s → w687479) (e : ∀ w, Fin (dim g w) → K) (r : ℕ) (u : Fin r → Fin s → w687479) (f₁ : Fin g → K) Z V,
      v414455 g n₀ n₁ N L C.z X b e → (N + 1) ^ 2 ≤ L₁ → w418873 X b L₁ f₁ Z V → ht b ≤ A₀ * (C.H + 1) → w678714 p b u →
        w076759 g n₀ n₁ N m X b e u ε (V + ε * (C.H + 1) + A₂)

def v043024 : Prop := w679644

def w872817 : Prop := w787180 → v073901
def w301770 : Prop := w325526 → w930170 → v703907
def w469793 : Prop := w325526 → Val.v602443 → v703907 → w506448
def w403869 : Prop := w325526 → Val.v602443 → w771053 → v073901 → v703907 → w014970
def w815939 : Prop := w325526 → w262639 → v703907 → w506448 → w014970 → v819083
def w578287 : Prop := w325526 → w930170 → v409689
def w661221 : Prop := w775258 → v819083 → v645707
def w134866 : Prop := w325526 → v425721.v602443 → v703907 → v819083 → v388836
def w496843 : Prop := w073076 → v425721.v602443 → v819083 → v388836 → w216880
def w192848 : Prop := v425721.v602443 → w312607
def w673983 : Prop := v425721.v602443 → w312607 → w483365
def w898240 : Prop := w775258 → v732650
def w390259 : Prop := w325526 → w578264
def w942697 : Prop := w900823 → w671344 → v425721.v602443 → v819083 → v262492
def w080416 : Prop := w032377 → w845019 → w073076 → w357098 → w101886 → w216880 → v732650 → w578264 → v262492 → w207321
def w853172 : Prop := v234420.v602443 → w515021
def w042531 : Prop := v425721.v602443 → v234420.v602443 → w483365 → v732650 → w207321 → w515021 → v061018
def w284510 : Prop := w262639 → v010040.w110534 → v866444
def w145673 : Prop := v010040.w110534 → v866444 → v850939
def w966277 : Prop := v010040.w110534 → v866444 → w022940
def w349948 : Prop := w325526 → w930170 → w775258 → w165880
def w631128 : Prop := v425721.v602443 → v234420.v602443 → v409689 → w483365 → w165880 → v752461
def w247326 : Prop := v010040.w110534 → w775258 → v819083 → v409689 → v866444 → w022940 → w165880 → v752461 → w789777
def w748844 : Prop := w775258 → v819083 → v645707 → w216880 → v866444 → w165880 → w399436
def w821645 : Prop := w325526 → w984841.w387482 → v751885
def w656640 : Prop := w325526 → w930170 → v703907 → w727229
def w700125 : Prop := w325526 → Val.v602443 → w771053 → v703907 → w187659
def w251847 : Prop := w775258 → w727229 → w187659 → v192357
def w166426 : Prop := v234420.v602443 → v751885 → v192357 → w836705
def w287023 : Prop := v234420.v602443 → v946474
def w046369 : Prop := w325526 → v234420.v602443 → v192357 → w938593
def w935471 : Prop := v234420.v602443 → v192357 → v946474 → v801307
def w152138 : Prop := v425721.v602443 → v234420.v602443 → v819083 → v409689 → w483365 → v946474 → w728443
def w627190 : Prop := v010040.w110534 → v425721.v602443 → v234420.v602443 → w836705 → v946474 → v801307 → w728443 → w748991
def w017910 : Prop := v234420.v602443 → v409689 → v645707 → w806347
def w404743 : Prop := w073076 → v234420.v602443 → v819083 → v409689 → v645707 → v743419
def w156613 : Prop := v010040.w110534 → v234420.v602443 → v732650 → w515021 → v061018 → v850939 → w399436 → w938593 → w806347 → v743419 →
  v419745
def w517584 : Prop := w179186 → v752461 → w748991 → v419745 → v043024
def w392510 : Prop := v010040.w110534 → w789777 → v043024 → v724242

end w439130.w893729.v999155
