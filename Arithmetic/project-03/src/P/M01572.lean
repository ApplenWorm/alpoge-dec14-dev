module
public import P.M16056
public import P.M52602

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111 Finset

section w210834
variable (G : ℕ → ℕ)

def w129748 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : v354052 F K)
  (P₀ : F[X][X]) (y : K) (g k : ℕ) (H₀ H : ℝ) (q : 𝓑.v185394 → v566686 F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (j : 𝓑.v185394 ↪ M), v686540 𝓑 P₀ y g H₀ → H₀ ≤ H → (∀ b, w712604 𝓑 y H (q b)) →
    w342859 𝓑 q → Nonempty 𝓑.v185394 → Fintype.card M ≤ g →
    ∃ (n : ℕ) (Φ : Fin n → K) (Λ : Finset K) (𝒰 : Finset P.L) (S : Finset F) (Ξ : M → Finset P.L)
      (h : M → P.L) (r N : ℕ) (B : Set (v566686 F K)),
      n + 𝒰.card ≤ G (g + k) ∧ (∀ f, v208099 F 𝓑.t y (G (g + k)) (G (g + k) * (1 + H)) (Φ f)) ∧
      Λ.card ≤ G g ∧ (∀ f ∈ Λ, (∃ f', Φ f' = f) ∧ v208099 F 𝓑.t y (G g) (G g * (1 + H)) f) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ w913216 (G (g + k)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
      (∀ i, ∀ u ∈ Ξ i, u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰 ∧ u ∈ P.v121055 {.inr i}) ∧
      (∀ i, h i ∈ 𝒰) ∧ 0 < r ∧
      0 < N ∧ N ≤ 2 ^ G (g + k) ∧ B.encard ≤ G g ∧
      ∀ (x : M → v566686 F K) (z : v294081 P.L F), (∀ i, x i ∉ B ∧ w712604 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        w112320 P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
        ∃ (c : 𝓑.v185394 → F) (m : 𝓑.v185394 → ℕ) (e : 𝓑.v185394 → 𝓑.v185394 → ℕ),
        (∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.v185394 * m a) ∧ ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
          (IsNonarchimedean w ∨ ∀ n : ℕ, (n : ℝ) ≤ w n) → (∀ i, 0 < μ i) →
          (∀ ν : ℝ, 1 ≤ ν → (∀ s ∈ S, w s ≤ ν) → (∀ i, ∀ f ∈ Λ, w (v080867 (x i) f) ≤ ν) → (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤
              max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) * μ i ^ r * ν ^ ((r : ℝ) / (k + 1))) ∧
            ((∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) → ∀ a i,
              w (c a * z.val (w495069 P j a i) ^ m a) ≤ max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) *
                ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1))))) ∧
          (IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) → w (N : F) = 1 →
            (∀ i a, w (z.val (v821038 P (.inr i) a)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤ μ i ^ r) ∧ ∀ a b, w (c a * z.val (w006719 P j a b) ^ m a) ≤
              ∏ b', μ (j b') ^ e a b')

end w210834

def w142624 : Prop := w777889 → w439130.w642147.Frame.v349236.w188921 → w648276 → w692618 → w661175 →
  w855826 → w389901 → w963766 → w759989 → w444302 → ∀ G G', Lift G G' → w592678 G →
    w431695 G → w108314 G → w392611 G → w698932 G → w462909 G → w129748 G'

def w207822 : Prop := w439130.w642147.Frame.v349236.w748709 →
  w439130.w642147.Frame.v349236.w188921 → w439130.w843312.w448691.w024890 → w439130.w843312.w448691.w989307 →
  w439130.w843312.w448691.w617917 → w439130.w843312.w448691.w538585 → w439130.w843312.w448691.w279819 → w919008 → w777889 → w700265 → w142624 →
    w848543 → w465812


section w864308
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : v354052 F K}

open Classical in
def w877423 (P : v499093 𝓑.D (𝓑.v185394 ⊕ Empty)) (z : v294081 P.L F) (D₀ D₁ : ℕ) :
    Finset (MvPolynomial 𝓑.v185394 F) :=
  ((Finset.range (Fintype.card 𝓑.v185394 + 1)) ×ˢ (Finset.Icc D₀ D₁)).image fun p =>
    w953457 z (w470916 P p.1 p.2) ^ (D₁.factorial ^ 2 / p.2 ^ 2)
end w864308

def w002382 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : v354052 F K) (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.v185394 → v566686 F K)
  (P : v499093 𝓑.D (𝓑.v185394 ⊕ Empty)) (z : v294081 P.L F), v686540 𝓑 P₀ y g H → (∀ j, w712604 𝓑 y H (q j)) →
    w342859 𝓑 q → w112320 P z (Sum.elim q Empty.elim) → 1 ≤ D₀ →
      w528823 ⊥ ((G (g + D₀)).factorial ^ 2) (w877423 P z D₀ (G (g + D₀)))

def w657876 : Prop := w855826 → ∀ G : ℕ → ℕ, w108314 G → w002382 G

def w816828 : Prop := w759989 → w444302 → ∀ (F M J A : Type) [Field F] [CharZero F]
  [Fintype J] (L : ℕ) (S : v100803 F M L) (wt : J → M → ℤ) (u : J → A → F) (H : MvPolynomial A F) (ρ : ℝ)
  (l n p : ℕ), (w578634 u H).support.card ≤ 2 ^ n →
    (∀ β, (w578634 u H).coeff β ∈ S.V (β.sum fun j k => k • wt j) ρ l) →
      ∀ β, (w578634 u (H ^ p)).coeff β ∈ S.V (β.sum fun j k => k • wt j) (p * ρ) (p * (l + n))

def w554170 : Prop := w189488 → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : v354052 F K) (q : 𝓑.v185394 → v566686 F K) (M : Type) [DecidableEq M] [Fintype M] (x : M → v566686 F K)
  (Γ : Finset K) (L : ℕ) (S : v100803 F M L) (w : AbsoluteValue F ℝ) (μ : M → ℝ) (ν θ : ℝ),
    (∀ i, 0 < μ i) → 1 ≤ ν → 1 ≤ θ → (∀ α ρ l a, a ∈ S.V α ρ l ↔ w a ≤ θ ^ l * (∏ i, μ i ^ α i) * ν ^ ρ) →
    (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) →
    (∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ w (v080867 (x i) f) ≤ ν ∧ ∀ m < L, 𝓑.D^[m] f ≠ 0 →
      v080867 (x i) (𝓑.D^[m] f) ≠ 0 ∧ w (v080867 (x i) (𝓑.D^[m + 1] f) / v080867 (x i) (𝓑.D^[m] f)) ≤ μ i) →
    (∀ i (c : F), (∃ l ≠ i, c = v080867 (x l) 𝓑.t) ∨ (∃ j, c = v080867 (q j) 𝓑.t) ∨
      (∃ e ≤ Fintype.card 𝓑.v185394, c = (e : ℕ)) → v080867 (x i) 𝓑.t ≠ c ∧ w (v080867 (x i) 𝓑.t - c)⁻¹ ≤ μ i) →
      w231818 𝓑 q x Γ S

def w177554 : Prop := ∀ (F : Type) [Field F] [CharZero F] (w : AbsoluteValue F ℝ) (L l : ℕ),
  (IsNonarchimedean w ∨ ∀ n : ℕ, (n : ℝ) ≤ w n) → ∃ θ : ℝ, 1 ≤ θ ∧ (IsNonarchimedean w ∨ 2 ≤ θ) ∧
    (∀ j : ℕ, j ≤ L → w (j : F)⁻¹ ≤ θ) ∧
      θ ^ l ≤ max 1 (w ((2 ^ l * L.factorial ^ l : ℕ) : F)) * max 1 (w ((2 ^ l * L.factorial ^ l : ℕ) : F)⁻¹)

def w458684 : Prop := w189488 → ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : v354052 F K) (y : K) (H : ℝ) (q : 𝓑.v185394 → v566686 F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (j : 𝓑.v185394 ↪ M) (x : M → v566686 F K) (z : v294081 P.L F),
    (∀ i, w712604 𝓑 y H (x i)) → w112320 P z (Sum.elim q x) →
    (Matrix.of fun b c => v080867 (x (j c)) (𝓑.s b)).det ≠ 0 →
      ∃ v : Basis 𝓑.v185394 F (𝓑.v185394 → F), (∀ b, v b = fun a => v080867 (x (j b)) (𝓑.s a)) ∧
        (∀ a b, w006719 P j a b ∈ z.A ∧ z.val (w006719 P j a b) = v.repr (Pi.single b 1) a) ∧
        ∀ a i, w495069 P j a i ∈ z.A ∧ z.val (w495069 P j a i) = v.repr (fun b => v080867 (x i) (𝓑.s b)) a

def w199634 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : v354052 F K) (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.v185394 → v566686 F K) (M : Type)
  [Fintype M] [DecidableEq M] (P : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (i : M), v686540 𝓑 P₀ y g H →
    (∀ j, w712604 𝓑 y H (q j)) → w342859 𝓑 q → Nonempty 𝓑.v185394 → 1 ≤ D₀ → ∃ e ≤ Fintype.card 𝓑.v185394, ∃ D, D₀ ≤ D ∧
      D ≤ G (g + D₀) ∧ MvPolynomial.aeval (fun a => v821038 P (.inr i) a) (w470916 P e D) ≠ 0

def w617825 : Prop := w189488 → w855826 → w661175 → w692618 → w871276 →
  w181281 → ∀ G : ℕ → ℕ, w108314 G → w199634 G

def w116829 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : v354052 F K) (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.v185394 → v566686 F K)
  (P : v499093 𝓑.D (𝓑.v185394 ⊕ Empty)) (z : v294081 P.L F), v686540 𝓑 P₀ y g H → (∀ j, w712604 𝓑 y H (q j)) →
    w342859 𝓑 q → w112320 P z (Sum.elim q Empty.elim) → Nonempty 𝓑.v185394 → 1 ≤ D₀ →
      ∃ e ≤ Fintype.card 𝓑.v185394, ∃ D, D₀ ≤ D ∧ D ≤ G (g + D₀) ∧
        MvPolynomial.aeval 𝓑.s (w953457 z (w470916 P e D)) ≠ 0

def w861429 : Prop := w189488 → w855826 → ∀ G : ℕ → ℕ, w108314 G →
  w116829 G

def w031455 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : v354052 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.v185394 → v566686 F K)
  (P : v499093 𝓑.D (𝓑.v185394 ⊕ Empty)) (z : v294081 P.L F), v686540 𝓑 P₀ y g H → (∀ j, w712604 𝓑 y H (q j)) →
    w342859 𝓑 q → w112320 P z (Sum.elim q Empty.elim) →
      ∃ S : Finset F, S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
        ∀ (w : AbsoluteValue F ℝ) (L : ℕ), IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) →
          w (L.factorial : F) = 1 → ∀ e ≤ Fintype.card 𝓑.v185394, ∀ (D : ℕ) β, 4 * D ≤ L →
            w ((w953457 z (w470916 P e D)).coeff β) ≤ 1

def w020448 : Prop := w189488 → w855826 → ∀ G G' : ℕ → ℕ, Lift G G' → w592678 G →
  w031455 G'

def w625030 : Prop := w189488 → w871276 → w181281 → w657876 →
  w816828 → w554170 → w177554 → w458684 → w617825 →
    w020448 → w142624

end w387988.w897473
