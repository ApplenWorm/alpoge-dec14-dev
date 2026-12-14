module
public import P.M09629
public import P.M55717
public import P.M20973
public import P.M80690

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111 Finset

open Classical in
def w919008 : Prop := w398081 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  w030724 k K → ∀ 𝓑 : v354052 k K, 𝓑.v374654 → ∀ (M : Type) [Fintype M] [DecidableEq M]
    (P : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (j : 𝓑.v185394 ↪ M) (o : M) (a₀ a₁ : 𝓑.v185394), o ∉ Set.range j → a₀ ≠ a₁ →
    ∀ (w106531 : M → Finset P.L) (w457383 w962642 : Finset K),
    (∀ i, ∀ u ∈ w106531 i, u ∈ P.v121055 (insert (.inr i) (Set.range Sum.inl)) ∧ P.pd (.inr i) u ≠ 0) →
    (∀ u ∈ w457383, 𝓑.D u ≠ 0) → (∀ u ∈ w962642, 𝓑.D u ≠ 0) → ∃ Ξ w264715 : M → Finset P.L,
      w971137 (P.pd ∘ Sum.inr) Ξ ∧ w971137 (P.pd ∘ Sum.inr) w264715 ∧
      (∀ i, w106531 i ∪ (w457383 ∪ w962642).map ⟨P.x (.inr i), (P.x (.inr i)).injective⟩ ⊆ Ξ i ∩ w264715 i) ∧
      (∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ w264715 i) ∧
      (∀ i ∉ insert o (Set.range j), v455516 P j o a₀ a₁ i ∈ Ξ i) ∧
      ∀ i, ∀ u ∈ Ξ i ∪ w264715 i, u ∈ w106531 i ∨ (∃ f ∈ w457383 ∪ w962642, u = P.x (.inr i) f) ∨
        (∃ l, l ≠ i ∧ u = P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ∨
          (i ∉ insert o (Set.range j) ∧ u = v455516 P j o a₀ a₁ i)

def w777889 : Prop := ∀ (F M : Type) [Field F] [CharZero F] [Fintype M] (L : ℕ) (w : AbsoluteValue F ℝ)
  (μ : M → ℝ) (ν θ : ℝ), (∀ i, 0 < μ i) → 1 ≤ ν → 1 ≤ θ → (IsNonarchimedean w ∨ 2 ≤ θ) →
    (∀ j : ℕ, j ≤ L → w (j : F)⁻¹ ≤ θ) →
      ∃ S : v100803 F M L, ∀ α ρ l a, a ∈ S.V α ρ l ↔ w a ≤ θ ^ l * (∏ i, μ i ^ α i) * ν ^ ρ

variable (G : ℕ → ℕ)

def w101586 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : v354052 F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H₀ H : ℝ) (q : 𝓑.v185394 → v566686 F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (j : 𝓑.v185394 ↪ M) (o : M) (a₀ a₁ : 𝓑.v185394), v686540 𝓑 P₀ y g H₀ → H₀ ≤ H →
    (∀ b, w712604 𝓑 y H (q b)) → w342859 𝓑 q → Fintype.card M ≤ g → o ∉ Set.range j → a₀ ≠ a₁ →
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L) (B : Set (v566686 F K)),
      n + 𝒰.card ≤ G g ∧ (∀ f, v208099 F 𝓑.t y (G g) (G g * (1 + H₀)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ w913216 (G g) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧ B.encard ≤ G g ∧
      ∀ (x : M → v566686 F K) (z : v294081 P.L F), (∀ i, x i ∉ B ∧ w712604 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        w112320 P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
          (Matrix.of fun b c => v080867 (x (j c)) (𝓑.s b)).det ≠ 0 ∧ (∀ a, z.val (w495069 P j a o) ≠ 0) ∧
          ∀ i ∉ insert o (Set.range j), z.val (w495069 P j a₀ i) ≠ 0 ∧ z.val (v739766 P j o a₀ a₁ i) ≠ 0 ∧
            ∀ i' ∉ insert o (Set.range j), i ≠ i' → z.val (v455516 P j o a₀ a₁ i) ≠ z.val (v455516 P j o a₀ a₁ i')

def w797687 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : v354052 F K)
  (P₀ : F[X][X]) (y : K) (g k : ℕ) (H₀ H : ℝ) (q : 𝓑.v185394 → v566686 F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (j : 𝓑.v185394 ↪ M), v686540 𝓑 P₀ y g H₀ → H₀ ≤ H → (∀ b, w712604 𝓑 y H (q b)) →
    w342859 𝓑 q → Fintype.card M ≤ g →
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L) (S : Finset F) (Ξ : M → Finset P.L) (c : 𝓑.v185394 → F)
      (h : M → P.L) (m : 𝓑.v185394 → ℕ) (e : 𝓑.v185394 → 𝓑.v185394 → ℕ) (r N : ℕ) (B : Set (v566686 F K)),
      n + 𝒰.card ≤ G (g + k) ∧ (∀ f, v208099 F 𝓑.t y (G (g + k)) (G (g + k) * (1 + H)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ w913216 (G (g + k)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
      (∀ i, ∀ u ∈ Ξ i, u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰 ∧ u ∈ P.v121055 {.inr i}) ∧
      (∀ a, c a ≠ 0 ∧ 0 < m a ∧ ∀ b, e a b ≤ 2 ^ Fintype.card 𝓑.v185394 * m a) ∧ (∀ i, h i ∈ 𝒰) ∧ 0 < r ∧
      0 < N ∧ N ≤ 2 ^ G (g + k) ∧ B.encard ≤ G g ∧
      ∀ (x : M → v566686 F K) (z : v294081 P.L F), (∀ i, x i ∉ B ∧ w712604 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        w112320 P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) → ∀ (w : AbsoluteValue F ℝ) (μ : M → ℝ),
          (∀ i, 0 < μ i) →
          (∀ ν : ℝ, 1 ≤ ν → (∀ s ∈ S, w s ≤ ν) → (∀ i, ∀ u ∈ Ξ i, w (z.val (P.pd (.inr i) u / u)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤
              max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) * μ i ^ r * ν ^ ((r : ℝ) / (k + 1))) ∧
            ((∀ i l, l ≠ i → w (z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t))⁻¹ ≤ μ i) → ∀ a i,
              w (c a * z.val (w495069 P j a i) ^ m a) ≤ max 1 (w (N : F)) * max 1 (w (N : F)⁻¹) *
                ((∏ b, μ (j b) ^ e a b) * μ i ^ m a * ν ^ ((m a : ℝ) / (k + 1))))) ∧
          (IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) → w (N : F) = 1 →
            (∀ i a, w (z.val (v821038 P (.inr i) a)) ≤ μ i) →
            (∀ i, w (z.val (h i)) ≤ μ i ^ r) ∧ ∀ a b, w (c a * z.val (w006719 P j a b) ^ m a) ≤
              ∏ b', μ (j b') ^ e a b')

def w632249 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : v354052 F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H₀ : ℝ), v686540 𝓑 P₀ y g H₀ → 2 ≤ w236986 F K →
    ∃ (w457383 : Finset K) (S₀ : Finset F) (B : Set (v566686 F K)), w457383.card + S₀.card ≤ G g ∧
      (∀ u ∈ w457383, 𝓑.D u ≠ 0 ∧ v208099 F 𝓑.t y (G g) (G g * (1 + H₀)) u) ∧ (∀ s ∈ S₀, s ≠ 0 ∧ ht s ≤ G g * (1 + H₀)) ∧
      B.encard ≤ G g ∧ ∀ (L : Type) [Field L] [Algebra F L] (D : Derivation F L L) (ι : K →ₐ[F] L)
        (z : v294081 L F) (O : v566686 F K) (S : Finset L) (E : ℝ), O ∉ B →
        (∀ f ∈ O.1, ι f ∈ z.A ∧ z.val (ι f) = v080867 O f) →
        (∀ s : F, algebraMap F L s ∈ z.A ∧ z.val (algebraMap F L s) = s) → (∀ f, D (ι f) = ι (𝓑.D f)) →
        (∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A) → (∀ u ∈ w457383, u ∈ O.1 ∧ 𝓑.D u ∈ O.1 ∧ v080867 O u ≠ 0) →
        (∀ s ∈ S₀, algebraMap F L s ∈ S) → 0 ≤ E →
        v721114 (fun _ : Unit => D) z S (fun _ => w457383.map ⟨ι, ι.injective⟩) E →
          ht (v080867 O 𝓑.t) + ht (v080867 O y) ≤ G g * (1 + H₀ + E)

def w700265 : Prop := w648276 → w450958 → w189488 → w963766 → w398081 →
  ∀ G G', Lift G G' → w592678 G → w101586 G'

def w654055 : Prop := w777889 → w439130.w642147.Frame.v349236.w188921 → w648276 → w692618 → w661175 →
  w855826 → w389901 → w963766 → w759989 → w444302 → ∀ G G', Lift G G' → w592678 G →
    w431695 G → w108314 G → w392611 G → w698932 G → w462909 G → w797687 G'

def w848543 : Prop := w648276 → w189488 → w389901 → ∀ G G', Lift G G' → w592678 G → w431695 G →
  w632249 G'

def w201103 : Prop := w439130.w642147.Frame.v349236.w748709 →
  w439130.w642147.Frame.v349236.w188921 → w439130.w843312.w448691.w024890 → w439130.w843312.w448691.w989307 →
  w439130.w843312.w448691.w617917 → w439130.w843312.w448691.w538585 → w439130.w843312.w448691.w279819 → w919008 → w777889 → w700265 → w654055 →
    w848543 → w465812

end w387988.w897473
