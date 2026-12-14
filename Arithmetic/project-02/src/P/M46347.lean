import P.M97857
import P.M99564

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

set_option linter.unusedVariables false

variable {k K : Type} [Field k] [Field K] [Algebra k K] {S : v088177}

namespace v476208

variable (z : v476208 k S) (v : k → ℝ) (ν : ℕ) (m : ℕ → ℕ)

def v724479 (t : w941028 S) (j : Fin (dim S.g (2 * S.n₀ + S.n₁ + 1))) : k :=
  ((z.E.submatrix id S.σ).updateRow j fun l => z.w083519 ν l t).det / (z.E.submatrix id S.σ).det

def w654594 (j : ℕ) : w941028 S → ℝ := Sum.elim (fun _ => (v z.q ^ m j)⁻¹) (Sum.elim (fun _ => (v z.q)⁻¹) fun _ => 0)

def w717044 : ℝ := Real.log (max 1 (⨆ x : w941028 S × {j : Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)) // j.1 < ν},
  v (z.v724479 ν x.1 x.2) * z.w654594 v m x.2.1 x.1))

end v476208

namespace v037641

variable (z : v037641 k S) (J : ℕ) (v : k → ℝ)

def w150905 (x : Fin S.g × v190655 S.g J) : ℝ :=
  (2 * S.g - 2) * (max ((z.c x.1).v384309 v x.2.ν) (v798554 v z.b z.u 1 - x.2.α * v918804 v (z.c x.1).q) +
    v798554 v z.b z.u S.r - v798554 v z.b z.u 1) + 3 * x.2.z * v918804 v (z.c x.1).q +
      S.A * ((z.c x.1).delta v (wt v z.b z.ξ) + (z.c x.1).w717044 v x.2.ν x.2.m)

def w466720 : ℝ := min ((2 * S.g - 2) * v798554 v z.b z.u S.r) (⨅ x, z.w150905 J v x)

def w768158 : ℝ := S.m * (S.m - 1) / 2 * z.w466720 J v + z.w907786 v - z.w352048 v

end v037641

def w194980.gen (D : w194980 k K S) (ν : Fin S.g) (n : ℕ) : w941028 S → K :=
  Sum.elim (fun t => (D.G ν _ t.1 * D.X.D (D.G ν _ t.2.1) - D.G ν _ t.2.1 * D.X.D (D.G ν _ t.1)) * D.G ν _ t.2.2)
    (Sum.elim (fun t => if n ≤ t.1.1 then D.G ν _ t.1 * D.G ν _ t.2 else 0) fun t => D.q ν • D.G ν _ t)

namespace w386538

def w046834 {K : Type} [Field K] (A : Subfield K) (f : v359570 K → ℝ) : Prop := ∃ n : ℕ, n ≠ 0 ∧ w540363 A fun τ => n * f τ

def w670288 (g n₀ n₁ A : ℕ) : Prop := w000803 fun L Ω F _ _ _ _ _ X β s b => w236986 Ω F = g →
  ∀ (r J : ℕ) (κ : v190655 g J) (u : Fin r → Fin s → Ω) (ξ : Fin r → F →ₗ[Ω] Ω) (G : ∀ w, Fin (dim g w) → F) (q : Ω)
    (δ θ : ℝ), 0 ≤ δ → 0 ≤ θ → (∀ a, ∀ η ∈ X.R 2 0, ξ a η = v908891 X b (u a) η) →
    v692232 (fun a => β a) X b n₀ n₁ G q κ.ν u δ θ → w739545 (fun a => β a) X n₀ n₁ G q κ.ν κ.m δ →
      w290225 L X β ξ ((2 * g - 2) * (max θ (v798554 (fun a => β a) b u 1 - κ.α * v918804 (fun a => β a) q) +
        v798554 (fun a => β a) b u r - v798554 (fun a => β a) b u 1) + 3 * κ.z * v918804 (fun a => β a) q + A * δ)

def v388836 : Prop := w780933 fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v → ∀ (ν : Fin S.g) (n : ℕ),
  (∀ t, ∃ c, (D.v382616 ν).w676237 v n t = v c) ∧ 0 < w085440 v ((D.v382616 ν).w722740 n) ((D.v382616 ν).w676237 v n) ∧
    ∀ η, η ∈ v737671 v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) n ↔
      ∃ a, w225675 v ((D.v382616 ν).w722740 n) ((D.v382616 ν).w676237 v n) a ≤ 1 ∧ η = ∑ i, a i • D.G ν 2 i

def w216880 : Prop := w780933 fun S k K _ _ _ D => ∀ v : AbsoluteValue k ℝ, IsNonarchimedean v →
  v (S.L.factorial : k) = 1 → ∀ (ν : Fin S.g) (n : ℕ), 0 ≤ (D.v382616 ν).delta v (wt v D.b D.v952775.ξ) ∧
    0 ≤ (D.v382616 ν).v384309 v n ∧ (∀ δ, (D.v382616 ν).delta v (wt v D.b D.v952775.ξ) ≤ δ →
      v692232 v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) n D.u δ ((D.v382616 ν).v384309 v n)) ∧
    ∀ θ, 0 ≤ θ → v692232 v D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) n D.u 0 θ →
      (D.v382616 ν).delta v (wt v D.b D.v952775.ξ) = 0 ∧ (D.v382616 ν).v384309 v n ≤ θ

def w729556 : Prop := w780933 fun S k K _ _ _ D => ∀ (v : AbsoluteValue k ℝ) (ν : Fin S.g) (n : ℕ) (m : ℕ → ℕ),
  0 ≤ (D.v382616 ν).w717044 v n m ∧ ∀ δ, 0 ≤ δ → ((D.v382616 ν).w717044 v n m ≤ δ ↔ w739545 v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) n m δ)

def w868191 : Prop := ∀ (K : Type) [Field K] (A : Subfield K) (S : v088177) (z : v037641 K S) (J : ℕ), z.v251885 A →
  w046834 A (fun τ => (z.map τ.φ).w466720 J τ.v) ∧ w046834 A fun τ => (z.map τ.φ).w768158 J τ.v

def w207321 : Prop := w780933 fun S Ω F _ _ _ D => ∀ (L : Type) [Field L] [Algebra L Ω] (t : Ω) (J n' : ℕ)
  (p : Fin n' → MvPolynomial (Fin S.s) ℤ), v696127 L t → w670288 S.g S.n₀ S.n₁ S.A → w673959 p D.b D.u →
    v114827 (fun β : w267866 L t => D.v952775.w466720 J (w691979 β.1)) → 0 ≤ v463997 fun β : w267866 L t => D.v952775.w768158 J (w691979 β.1)

def v061018 : Prop := w769940 fun I U K _ φ κ _ a => ∀ (S : v088177) (F : Type) [Field F] [Algebra K F] [w030724 K F]
  (D : w194980 K F S) (J n' : ℕ) (p : Fin n' → MvPolynomial (Fin S.s) ℤ) (A : Subfield K), D.w619450 →
  w670288 S.g S.n₀ S.n₁ S.A → w673959 p D.b D.u → D.v952775.v251885 A → ∀ ε > (0 : ℝ), ∃ (C : ℝ) (Z : Finset K), (Z : Set K) ⊆ A ∧
    ∀ᶠ i in U, v010040.w066914 fun E _ _ _ => ∀ T : Ext E, (∀ c ∈ Z, w231743 E (φ i c)) →
      v869863 T (fun v => (D.v952775.map (φ i)).w768158 J v) ∧
        -(finrank ℚ E * (ε * ht (fun t => φ i (a t)) + C)) ≤ T.v333875 fun v => (D.v952775.map (φ i)).w768158 J v

structure w280338 {E K : Type} [Field E] [NumberField E] [Algebra E w687479] [Field K] [Algebra w687479 K] (T : Ext E)
    {S : v088177} (D : w194980 w687479 K S) (N J : ℕ) (f : Fin (dim S.g S.m) → K) (y l : AbsoluteValue w687479 ℝ → ℝ) : Prop where
  fs : v869863 T y ∧ v869863 T l
  w907786 : ∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin (dim S.g S.m) → w877358 w687479 K, (∀ j, (Q j).v494659 0 D.X.x) →
    Real.exp (l v) * w881399 v D.X D.b S.m f Q ≤ 1
  inf : ∀ v, (2 * S.g - 2) * v798554 (T.inf v) D.b D.u S.r ≤ y (T.inf v)
  fin : ∀ v, (2 * S.g - 2) * v798554 (T.fin v) D.b D.u S.r ≤ y (T.fin v) ∨ T.fin v (N.factorial : w687479) = 1 ∧
    ∃ ν : Fin S.g, w024438 (T.fin v) D.X D.b S.n₀ S.n₁ (D.G ν) (D.q ν) J D.u (y (T.fin v))

def w399436 : Prop := v010040.w066914 fun E _ _ _ => ∀ (T : Ext E) (S : v088177) (K : Type) [Field K] [Algebra w687479 K]
  [w030724 w687479 K] (D : w194980 w687479 K S) (N J : ℕ) (f : Fin (dim S.g S.m) → K) (f₁ : Fin S.g → K) Z V y l, D.w619450 →
  S.L ≤ N → v359387 D.X S.m f → w418873 D.X D.b S.L₁ f₁ Z V → (∀ a ∈ Z, w231743 E a) → (∀ i j, w231743 E (w479701 D.Q' f i j)) →
  (∀ i j, w231743 E (w479701 D.Q₁ f₁ i j)) → w280338 T D N J f y l → v869863 T (fun v => D.v952775.w768158 J v) →
    T.v333875 (fun v => D.v952775.w768158 J v) + T.v333875 l ≤ S.m * (S.m - 1) / 2 * T.v333875 y + finrank ℚ E * V

def v419745 : Prop := ∀ (g n n₀ n₁ A N L₁ J m s n' : ℕ) (A₀ ε : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ), 0 ≤ A₀ →
  w670288 g n₀ n₁ A → 2 ≤ m → 0 < ε → ∃ A₂ : ℝ, w147547 n fun F K _ _ _ _ _ C => ∀ (L : ℕ) (X : Frame w687479 K)
    (b : Fin s → w687479) (e : ∀ w, Fin (dim g w) → K) (r : ℕ) (u : Fin r → Fin s → w687479) (f₁ : Fin g → K) Z V,
      v414455 g n₀ n₁ N L C.z X b e → (N + 1) ^ 2 ≤ L₁ → w418873 X b L₁ f₁ Z V → ht b ≤ A₀ * (C.H + 1) → w678714 p b u →
        w972721 g n₀ n₁ N J m X b e u ε (V + ε * (C.H + 1) + A₂)

end w386538

end w439130.w893729.v999155
