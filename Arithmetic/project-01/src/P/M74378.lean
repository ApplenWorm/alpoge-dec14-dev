import P.M98204
import P.M04614
import P.M09621
import P.M22533
set_option autoImplicit false
noncomputable section
namespace w419881
open MvPolynomial Filter w848704 w957154.A w788649
abbrev w300491 (N : ℕ) := Fin (N + 1) → ℂ
abbrev w962288 (N M : ℕ) := Fin (N + 1) ⊕ Fin (M + 1) → ℂ
section w395860
variable {ι : Type} (b : ℕ)
def w779472 (U Z : Set (ι → ℂ)) : Prop := ∃ A : Fin b → v921748 ι, (∀ i, (A i).totalDegree ≤ b) ∧ Z = {x ∈ U | ∀ i, eval x (A i) = 0}
def w457291 (r : ℕ) (S : Set (ι → ℂ)) : Prop := ∀ π : Fin r → v921748 ι, (∀ i, (π i).totalDegree ≤ 1) →
  ∃ A : v921748 (Fin r), A ≠ 0 ∧ A.totalDegree ≤ b ∧ ∀ x ∈ S, eval (ev π x) A = 0
def w192580 (r : ℕ) (S : Set (ι → ℂ)) : Prop := ∃ (π : Fin r → v921748 ι) (B : v921748 (Fin r)), (∀ i, (π i).totalDegree ≤ 1) ∧ B ≠ 0 ∧ B.totalDegree ≤ b ∧
  ∀ t, eval t B ≠ 0 → ∃ x ∈ S, ev π x = t
def w346320 (Z : Set (ι → ℂ)) : Prop := ∃ r ≤ b, ∃ a ≤ b, w192580 b r Z ∧ w457291 a (r + 1) Z ∧
  ∀ A : v921748 ι, A.totalDegree ≤ a → (∀ x ∈ Z, eval x A = 0) ∨ w457291 b r {x ∈ Z | eval x A = 0}
variable {N M d : ℕ}
def w772616 (Y : Set (w300491 N)) : Prop := w779472 b {x | x ≠ 0} Y ∧ w346320 b Y ∧ ∀ x ∈ Y, ∀ c : ℂ, c ≠ 0 → c • x ∈ Y
def w144611 (Γ : Set (w962288 N M)) : Prop := w779472 b (w140197 ℂ N M) Γ ∧ w346320 b Γ ∧
  ∀ p ∈ Γ, ∀ s t : ℂ, s ≠ 0 → t ≠ 0 → Sum.elim (s • (p ∘ .inl)) (t • (p ∘ .inr)) ∈ Γ
def w464435 (θ : w201436 ℂ M d) (q : ℕ) (κ : ℂ) (R : Set (w962288 M M)) : Prop := κ ≠ 0 ∧ (∀ x : w300491 M, Sum.elim x (0 : w300491 M) ∈ R → x = 0) ∧
  ∀ x y, Sum.elim x y ∈ R → (∀ c : ℂ, Sum.elim (c • x) (c ^ q • y) ∈ R) ∧ Sum.elim (θ.v987712 x) (κ • θ.v987712 y) ∈ R
def w413656 (θ : w201436 ℂ M d) (S : Set (w300491 M)) : Prop := ∃ q ≤ b, ∃ κ R, ∃ g : v921748 (Fin (M + 1)), 2 ≤ q ∧ w779472 b Set.univ R ∧ w464435 θ q κ R ∧ g.totalDegree ≤ b ∧
  (∃ x ∈ S, eval x g ≠ 0) ∧ ∀ x ∈ S, eval x g ≠ 0 → ∃ y ∈ S, Sum.elim x y ∈ R
def w943200 (f : w201436 ℂ N d) (Y : Set (w300491 N)) : Prop := w772616 b Y ∧ ∃ n ≤ b, ∃ j ≤ b, ∃ M ≤ b, ∃ (θ : w201436 ℂ M (d ^ j)) (S : Set (w300491 M)) (Γ Z : Set (w962288 N M)) (g : v921748 _),
  1 ≤ j ∧ w772616 b S ∧ w413656 b θ S ∧ w144611 b Γ ∧ w144611 b Z ∧ Z ⊆ Γ ∧ (∀ p ∈ Γ, Sum.elim (f.v987712^[j] (p ∘ .inl)) (θ.v987712 (p ∘ .inr)) ∈ Γ) ∧
    (· ∘ Sum.inr) '' Z = S ∧ (· ∘ Sum.inl) '' Z = f.v987712^[n] '' Y ∧ g.totalDegree ≤ b ∧ (∃ p ∈ Z, eval p g ≠ 0) ∧
      ∀ p ∈ Γ, p ∘ .inr ∈ S → eval p g ≠ 0 → p ∈ Z
def w265173 (f : w201436 ℂ N d) (Z : Set (w300491 N)) : Prop := ∀ x ∈ Z, ∃ V, x ∈ V ∧ V ⊆ Z ∧ w943200 b f V
def w518530 [Fintype ι] (Λ : ℕ) (y : ι → ℂ) : Prop := ∃ e ≤ b, ∃ q ≤ b, ∃ a a' : (Fin e → ι) → ℤ, 0 < e ∧ v725453 a ≤ b ∧ 0 < q ∧ 3 ^ (Λ * e) * v725453 a' ≤ q ∧
  q * v580090 a (fun u => ∏ i, y (u i)) = v580090 a' (fun u => ∏ i, y (u i)) ∧ v580090 a (fun u => ∏ i, y (u i)) ≠ 0
def w434997 (f : w201436 ℂ N d) : Prop := N ≤ b ∧ ∃ m ≤ b, ∃ G : Fin (N + 1) → Fin (N + 1) → v921748 (Fin (N + 1)),
  (∀ i j, w024526 b (G i j) ∧ (G i j).IsHomogeneous m) ∧ ∀ x i, x i ^ (m + d) = ∑ j, eval x (G i j) * f.v987712 x j
def w105402 (f : w201436 ℂ N d) (Y Z : Set (w300491 N)) : Prop := v686540 b Z ∧ Z ⊆ Y ∧ w265173 b f Z ∧
  ∃ v ≤ b, w434997 v f ∧ ∀ x ∈ Y, x ∈ Z ∨ ∃ l ≤ b, w518530 b ((v + 2) ^ (v + 5) + 1) (f.v987712^[l] x)
def w335949 (g : v921748 ι) : Prop := (∀ m, IsAlgebraic ℚ (g.coeff m)) ∧ ∃ e, g.IsHomogeneous e
def v807956 (x : ι → ℂ) : Set (ι → ℂ) := {y | y ≠ 0 ∧ ∀ g, w335949 g → eval x g = 0 → eval y g = 0}
def w138673 (y : ι → ℂ) : Prop := ∀ i, IsAlgebraic ℚ (y i)
end w395860
def w139441 (k : ℕ) (P : ∀ {N d : ℕ}, w201436 ℂ N d → Set (w300491 N) → Prop) : Prop := ∀ N d (f : w201436 ℂ N d) Y, w658092 k f → v686540 k Y → P f Y
def w602770 : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (v921748 ι)) r, v973332 p r → ∀ x ∉ w142202 p, ∃ (π : Fin (r + 1) → v921748 ι) (A₀ : v921748 (Fin (r + 1))), (∀ i, (π i).totalDegree ≤ 1) ∧
  eval (ev π x) A₀ ≠ 0 ∧ ∀ A, bind₁ π A ∈ p ↔ A₀ ∣ A
def w585076 : Prop := ∀ (ι : Type) [Fintype ι] b (Z : Set (ι → ℂ)), w346320 b Z → Z.Nonempty ∧ ∀ A B : v921748 ι, (∀ x ∈ Z, eval x (A * B) = 0) →
  (∀ x ∈ Z, eval x A = 0) ∨ ∀ x ∈ Z, eval x B = 0
def w999032 : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (v921748 ι)) (Z : Set (ι → ℂ)), p.IsPrime → Z ⊆ w142202 p → Z ∈ gen p → ∀ᶠ b in atTop, w346320 b Z
def w361501 : Prop := ∀ N M, (∀ Y : Set (w300491 N), (∀ b, w772616 b Y → w667230 Y) ∧ (w667230 Y → ∀ᶠ b in atTop, w772616 b Y)) ∧
  (∀ Γ : Set (w962288 N M), (∀ b, w144611 b Γ → w052667 Γ) ∧ (w052667 Γ → ∀ᶠ b in atTop, w144611 b Γ)) ∧ ∀ R : Set (w962288 N M), v556251 Set.univ R → ∀ᶠ b in atTop, w779472 b Set.univ R
def w049739 : Prop := ∀ M d (θ : w201436 ℂ M d) q κ R, 2 ≤ d → 0 < q → v556251 Set.univ R → w464435 θ q κ R →
  (∀ A x y, x ≠ 0 → Sum.elim x y ∈ R → q * v674267 A (v990159 θ) x ≤ v674267 A (v990159 θ) y) ∧
    ∀ i, ∃ P : Polynomial (v921748 (Fin (M + 1))), P.Monic ∧ ∀ x y, Sum.elim x y ∈ R → P.eval₂ (eval y) (x i) = 0
def w467507 : Prop := ∀ A M d (θ : w201436 ℂ M d) S b, 2 ≤ d → w667230 S → w413656 b θ S → w581559 A θ S
def w755779 : Prop := ∀ N d (f : w201436 ℂ N d) Y b, 2 ≤ d → w943200 b f Y → w486858 f.w946676 Y
section hom
variable {M D : ℕ} {θ : w201436 ℂ M D} {B : Set (w300491 M)} (H : v178736 θ B) (l : ℕ) (c : w957154.V.V H →ₗ[ℂ] ℂ)
def v665522 (p : w957154.V.V H × w957154.V.U H) : w300491 M := Complex.exp (c p.1) • H.Φ ((l : ℂ) • p.1, (l : ℂ) ^ 2 • p.2)
def w064955 : Prop := ∀ z₀ ∈ w502884 H, ∀ (a : w957154.V.V H →ᵃ[ℂ] w957154.V.U H) (b : w957154.V.V H →ᵃ[ℂ] ℂ), w957154.V.v071449 H z₀ a b → ∃ χ : ℂ, ∀ z u,
  v665522 H l c (z + z₀, u + a z) = (χ * Complex.exp (l ^ 2 * b z)) • v665522 H l c (z, u)
def v773960 (κ : ℂ) : Prop := κ ≠ 0 ∧ ∀ p (t : ℂ), θ.v987712 (H.Φ p) = t • H.Φ (w957154.V.w119390 H p) → κ • θ.v987712 (v665522 H l c p) = t ^ l ^ 2 • v665522 H l c (w957154.V.w119390 H p)
def w654583 : Prop := ∃ m : ℕ, 0 < m ∧ ∀ z₀ ∈ w502884 H, ∀ (a : w957154.V.V H →ᵃ[ℂ] w957154.V.U H) (b : w957154.V.V H →ᵃ[ℂ] ℂ), w957154.V.v071449 H (m • z₀) a b → ∀ z u,
  v665522 H l c (z + m • z₀, u + a z) = Complex.exp (l ^ 2 * b z) • v665522 H l c (z, u)
def w842954 : Set (w962288 M M) := {w | ∃ p, ∃ t : ℂ, w = Sum.elim (t • H.Φ p) (t ^ l ^ 2 • v665522 H l c p)}
end hom
def w819929 : Prop := w301972 fun H => ∃ n > 0, ∀ k c, w064955 H (1 + n * k) c
def w867821 : Prop := w301972 fun H => ∀ l, ∃ c κ, v773960 H l c κ
def w907858 : Prop := w301972 fun H => ∀ l c κ, w064955 H l c → v773960 H l c κ → w654583 H l c
def w781981 : Prop := w301972 fun H => ∀ S p₀ L, w957154.V.v261831 H S p₀ L → ∃ n > 0, ∀ k c, ∀ v ∈ L, v665522 H (1 + n * k) c (p₀ + v) ∈ S
def w476770 : Prop := w301972 fun {M _ _ _} H => Std H → ∀ l c, 0 < l → w654583 H l c → ∀ x : w300491 M, Sum.elim x (0 : w300491 M) ∈ w957154.V.w430761 (w842954 H l c) → x = 0
def w514878 : Prop := w301972 fun {_ _ θ _} H => Std H → ∀ S, H.v502029 S → ∀ᶠ b in atTop, w413656 b θ S
def w915041 : Prop := ∀ N d (f : w201436 ℂ N d) Y, 2 ≤ d → w667230 Y → w486858 f.w946676 Y → ∀ᶠ b in atTop, w943200 b f Y
def w577366 : Prop := ∀ (A : w289605) (ι : Type) [Fintype ι] b Λ (y : ι → ℂ), w518530 b Λ y → Λ ≤ A.h y
def w245643 : Prop := ∀ N d (f : w201436 ℂ N d), 2 ≤ d → (∀ A b x, w434997 b f → x ≠ 0 → A.h x ≤ v674267 A (v990159 f) x + ((b + 2) ^ (b + 5) : ℕ)) ∧ ((∀ i, w335949 (f.F i)) → ∃ b, w434997 b f)
def w023956 : Prop := ∀ n, ∃ c : ℝ, ∀ A, w788649.v601406 A → ∀ (x : Fin n → ℂ) (Λ : ℕ), x ≠ 0 → (∃ b, w518530 b Λ x) ∨
  ∀ g, w335949 g → eval x g ≠ 0 → ∃ y ∈ v807956 x, w138673 y ∧ eval y g ≠ 0 ∧ A.h y ≤ c * (Λ + 1)
def w128885 : Prop := ∀ N (x : w300491 N), x ≠ 0 → w667230 (v807956 x) ∧ ∀ P : Set (w300491 N), (∀ y ∈ P, ∀ c : ℂ, c ≠ 0 → c • y ∈ P) →
  (∀ g, w335949 g → eval x g ≠ 0 → ∃ y ∈ P ∩ v807956 x, w138673 y ∧ eval y g ≠ 0) → w486858 P (v807956 x)
def w900949 : Prop := ∀ A N d (f : w201436 ℂ N d) (x : w300491 N) Λ, w788649.v601406 A → 2 ≤ d → (∀ i, w335949 (f.F i)) → x ≠ 0 → (∃ l b, w518530 b Λ (f.v987712^[l] x)) ∨ w581559 A f (v807956 x)
def w273120 : Prop := ∀ n (P : ℕ → (Fin n → ℂ) → Prop), (∀ x ≠ 0, ∃ g, w335949 g ∧ eval x g ≠ 0 ∧ ∀ᶠ b in atTop, ∀ y ∈ v807956 x, eval y g ≠ 0 → P b y) →
  ∀ᶠ b in atTop, ∀ x ≠ 0, P b x
def w936903 : Prop := (∀ N d (f : w201436 ℂ N d), 2 ≤ d → (∀ i, w335949 (f.F i)) → ∀ x ∈ f.w946676, ∃ y, ∃ c : ℂ, w138673 y ∧ x = c • y) ∧
  ∀ N (T : Set (w300491 N)), (∀ x ∈ T, (∀ c : ℂ, c ≠ 0 → c • x ∈ T) ∧ ∃ y, ∃ c : ℂ, w138673 y ∧ x = c • y) → ∀ᶠ b in atTop, v686540 b (w957154.V.w430761 T \ {0})
def w481192 : Prop := ∀ k, w139441 k fun f Y => ∀ᶠ b in atTop, ∃ Z, w105402 b f Y Z
def w224932 : Prop := ∀ N d (f : w201436 ℂ N d) (Y Z : Set (w300491 N)) b, 2 ≤ d → (w265173 b f Z → w486858 f.w946676 Z) ∧ (0 ∉ Y → w105402 b f Y Z → ∀ A, ∀ x ∈ Y, d ^ b * v674267 A (v990159 f) x < 1 → x ∈ Z)
def w766569 : Prop := (∀ k (P : ℕ → ∀ {N d : ℕ}, w201436 ℂ N d → Set (w300491 N) → Prop), (w139441 k fun f Y => ∀ᶠ b in atTop, P b f Y) → ∀ᶠ b in atTop, w139441 k (P b)) ∧
  ∀ N d (f : w201436 ℂ N d) (Z : Set (w300491 N)) k, 0 ∉ Z → w486858 f.w946676 Z → ∀ᶠ b in atTop, Z ⊆ v954721 k (Z ∩ w149864 f b)
def w979360 : Prop := ∀ L : w688233.v052512, L.G fun a _ => w139441 a.unpair.1 fun f Y => ∃ Z, w105402 a.unpair.2 f Y Z
def v511044 : Prop := ∀ L : w688233.v052512, L.G fun a _ => w139441 a.unpair.1 fun f Z => (∃ b ≤ a.unpair.1, w265173 b f Z) → Z ⊆ v954721 a.unpair.1 (Z ∩ w149864 f a.unpair.2)
def w965656 : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧ ∀ σ, σ ≤ G σ ∧ w139441 σ fun f Y => let Z := v954721 (G σ) (Y ∩ w149864 f (T σ))
  v686540 (G σ) Z ∧ Z ⊆ Y ∧ w486858 f.w946676 Z ∧ ∀ A, ∀ x ∈ Y, v674267 A (v990159 f) x < 1 / (G σ + 1) → x ∈ Z
def w466193 : Prop := v549765 → w140175 → w688233.w938007 → w979360 → v511044 → w481192 → w224932 → w766569 → w965656
def w262354 : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧ (∀ σ, σ ≤ G σ) ∧
  ∀ (σ N d : ℕ) (f : w201436 w687479 N d) (Y : Set (Fin (N + 1) → w687479)), w658092 σ f → v686540 σ Y →
    let Z := v954721 (G σ) (Y ∩ w149864 f (T σ))
    v686540 (G σ) Z ∧ Z ⊆ Y ∧ w486858 f.w946676 Z ∧ Y ∩ f.small (1 / (G σ + 1)) ⊆ Z
def w489497 : Prop := v549765 → w140175 → w936903 → w965656 → w262354
def w870192 : Prop := w262354 → v232118
theorem v044035 (h : w262354) : v690086 := by
  obtain ⟨G, T, a, b, -, c⟩ := h
  exact ⟨G, T, a, b, c⟩
end w419881
