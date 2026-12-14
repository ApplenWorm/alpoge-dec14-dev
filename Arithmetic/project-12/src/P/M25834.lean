module
public import P.M78596
public import P.M32676
public import P.M43764
public import P.M48012

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111 Finset

section Defs
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

open Classical in
def v080867 (O : v566686 F K) (f : K) : F := if h : f ∈ O.1 then (O.2.2 f h).choose else 0

def v208099 (F : Type) [Field F] [NumberField F] [Algebra F K] (t y : K) (g : ℕ) (H : ℝ) (f : K) : Prop :=
  ∃ (A : F[X][X]) (B : F[X]), B ≠ 0 ∧ w027929 A g ∧ B.natDegree ≤ g ∧ (∀ i j, ht ((A.coeff i).coeff j) ≤ H) ∧
    (∀ j, ht (B.coeff j) ≤ H) ∧ aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y

structure v686540 (𝓑 : v354052 F K) (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ) : Prop where
  w482450 : w030724 F K
  model : w887255 P 𝓑.t y
  degree : w027929 P g
  height_le : v319926 P ≤ H
  smooth : 𝓑.v374654
  integral : ∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t}) f →
    ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l
  integral_inv : ∀ f : K, IsIntegral (Algebra.adjoin F {𝓑.t⁻¹}) f →
    ∃ c : Fin (𝓑.m + 1) → F[X], f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)
  card_le : Fintype.card 𝓑.v185394 ≤ g
  w119525 : ∀ l, 𝓑.d l ≤ g
  basis : ∀ l, v208099 F 𝓑.t y g H (𝓑.ω l) ∧ v208099 F 𝓑.t y g H (𝓑.dual l)
  table : ∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ H

def w712604 (𝓑 : v354052 F K) (y : K) (H : ℝ) (O : v566686 F K) : Prop := (∀ f ∈ O.1, 𝓑.D f ∈ O.1) ∧
  (Matrix.of fun l l' => 𝓑.table l l' 0).det.eval (v080867 O 𝓑.t) ≠ 0 ∧
  ∀ f, f = 𝓑.t ∨ f = y ∨ f ∈ Set.range 𝓑.ω ∨ f ∈ Set.range 𝓑.dual → f ∈ O.1 ∧ ht (v080867 O f) ≤ H

def w342859 (𝓑 : v354052 F K) (q : 𝓑.v185394 → v566686 F K) : Prop :=
  Function.Injective (fun j => v080867 (q j) 𝓑.t) ∧ (∀ j, ∀ e ≤ Fintype.card 𝓑.v185394, v080867 (q j) 𝓑.t ≠ (e : ℕ)) ∧
    (Matrix.of fun j b => v080867 (q j) (𝓑.s b)).det ≠ 0

structure w112320 {D : Derivation F K K} {ι : Type} [DecidableEq ι] (P : v499093 D ι) (z : v294081 P.L F)
    (O : ι → v566686 F K) : Prop where
  mem : ∀ i, ∀ f ∈ (O i).1, P.x i f ∈ z.A ∧ z.val (P.x i f) = v080867 (O i) f
  const : ∀ c : F, algebraMap F P.L c ∈ z.A ∧ z.val (algebraMap F P.L c) = c
  w050415 : ∀ i, ∀ a ∈ z.A, P.pd i a ∈ z.A
  inv : ∀ a ∈ z.A, z.val a ≠ 0 → a⁻¹ ∈ z.A

def w953457 {L A : Type} [Field L] (z : v294081 L F) (H : MvPolynomial A L) : MvPolynomial A F :=
  ∑ β ∈ H.support, MvPolynomial.monomial β (z.val (H.coeff β))

structure w231818 (𝓑 : v354052 F K) (q : 𝓑.v185394 → v566686 F K) {M : Type} [DecidableEq M] (x : M → v566686 F K)
    (Γ : Finset K) {L : ℕ} (S : v100803 F M L) : Prop where
  deriv : ∀ i, ∀ f ∈ Γ, f ∈ (x i).1 ∧ ∀ j : ℕ, j ≤ L → v080867 (x i) (𝓑.D^[j] f) ∈ S.V (Pi.single i (j : ℤ)) 1 0
  diff : ∀ i (c : F), (∃ l ≠ i, c = v080867 (x l) 𝓑.t) ∨ (∃ j, c = v080867 (q j) 𝓑.t) ∨
    (∃ e ≤ Fintype.card 𝓑.v185394, c = (e : ℕ)) → v080867 (x i) 𝓑.t ≠ c ∧ (v080867 (x i) 𝓑.t - c)⁻¹ ∈ S.V (Pi.single i 1) 0 0
end Defs

variable (G : ℕ → ℕ)

def w110500 (g : ℕ) : ℕ := 12 * g ^ 3

def w592678 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K)
  (D : Derivation F K K) (g : ℕ) (H : ℝ), w887255 P t y → D t = 1 → w027929 P g → v319926 P ≤ H →
    {O : v566686 F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)}.encard ≤ G g ∧
    ∀ a b, v208099 F t y g H a → v208099 F t y g H b →
      (∀ f, f = a + b ∨ f = a * b ∨ f = a⁻¹ ∨ f = D a → v208099 F t y (G g) (G g * (1 + H)) f) ∧
      (a ≠ 0 → {O : v566686 F K | v080867 O a = 0 ∨
        G g * (1 + H + ht (v080867 O t) + ht (v080867 O y)) < ht (v080867 O a)}.encard ≤ G g) ∧
      (D a ≠ 0 → {O : v566686 F K | G g * (1 + H + ht (v080867 O a)) < ht (v080867 O b)}.encard ≤ G g) ∧
      ∀ O : v566686 F K, t ∈ O.1 → ht (v080867 O a) ≤ G g * (1 + H + ht (v080867 O t))

def w409717 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P₀ : F[X][X]) (t₀ y₀ : K)
  (g : ℕ) (H : ℝ), w030724 F K → w887255 P₀ t₀ y₀ → w027929 P₀ g → v319926 P₀ ≤ H →
    ∃ (𝓑 : v354052 F K) (P : F[X][X]) (y : K), v686540 𝓑 P y (G g) (G g * (1 + H)) ∧
      v208099 F 𝓑.t y (G g) (G g * (1 + H)) t₀ ∧ v208099 F 𝓑.t y (G g) (G g * (1 + H)) y₀

def w431695 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : v354052 F K)
  (P : F[X][X]) (y : K) (g : ℕ) (H : ℝ), v686540 𝓑 P y g H → ∃ (Ξ : Finset K) (S : Finset F), Ξ.card + S.card ≤ G g ∧
    (∀ u ∈ Ξ, 𝓑.D u ≠ 0 ∧ v208099 F 𝓑.t y (G g) (G g * (1 + H)) u) ∧ (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G g * (1 + H)) ∧
    ∀ (O : v566686 F K) (H' : ℝ), w712604 𝓑 y H' O → (∀ u ∈ Ξ, v080867 O u ≠ 0) → ∀ w : AbsoluteValue F ℝ,
      (∀ ν : ℝ, 1 ≤ ν → (∀ c ∈ S, w c ≤ ν) → ∃ u ∈ Ξ, ∀ a,
        w326854 w (G g) (v080867 O (𝓑.s a)) (ν ^ G g * w (v080867 O (𝓑.D u / u)))) ∧
      (IsNonarchimedean w → (∀ c ∈ S, w c ≤ 1) → ∃ u ∈ Ξ, w (v080867 O u) = 1 ∧ ∀ a b,
        w (v080867 O (𝓑.s a)) ≤ w (v080867 O (𝓑.D u)) ∧
          w (v080867 O (𝓑.s a * 𝓑.D (𝓑.s b) - 𝓑.s b * 𝓑.D (𝓑.s a))) ≤ w (v080867 O (𝓑.D u)) ^ 3)

def w661175 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (D : Derivation F K K)
  (ι : Type) [Fintype ι] [DecidableEq ι] (P : v499093 D ι) (O : ι → v566686 F K), (∀ i, ∀ f ∈ (O i).1, D f ∈ (O i).1) →
    ∃ z, w112320 P z O

def w108314 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : v354052 F K)
  (P₀ : F[X][X]) (y : K) (g D₀ : ℕ) (H : ℝ) (q : 𝓑.v185394 → v566686 F K) (P : v499093 𝓑.D (𝓑.v185394 ⊕ Empty))
  (z : v294081 P.L F), v686540 𝓑 P₀ y g H → (∀ j, w712604 𝓑 y H (q j)) → w342859 𝓑 q → w112320 P z (Sum.elim q Empty.elim) →
    ∀ v : 𝓑.v185394 → AlgebraicClosure F, (∀ e ≤ Fintype.card 𝓑.v185394, ∀ D, D₀ ≤ D → D ≤ G (g + D₀) →
      MvPolynomial.aeval v (w953457 z (w470916 P e D)) = 0) → v = 0

def w392611 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : v354052 F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.v185394 → v566686 F K) (P : v499093 𝓑.D (𝓑.v185394 ⊕ Empty))
  (z : v294081 P.L F), v686540 𝓑 P₀ y g H → (∀ j, w712604 𝓑 y H (q j)) → w342859 𝓑 q → w112320 P z (Sum.elim q Empty.elim) →
    ∀ e ≤ Fintype.card 𝓑.v185394, ∀ D β, ht ((w953457 z (w470916 P e D)).coeff β) ≤ G (g + D) * (1 + H)

def w698932 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : v354052 F K)
  (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.v185394 → v566686 F K) (P : v499093 𝓑.D (𝓑.v185394 ⊕ Empty))
  (z : v294081 P.L F), v686540 𝓑 P₀ y g H → (∀ j, w712604 𝓑 y H (q j)) → w342859 𝓑 q → w112320 P z (Sum.elim q Empty.elim) →
    ∃ Γ : Finset K, Γ.card ≤ G g ∧ (∀ f ∈ Γ, v208099 F 𝓑.t y (G g) (G g * (1 + H)) f) ∧
      ∀ (M : Type) [Fintype M] [DecidableEq M] [Nonempty M] (x : M → v566686 F K) (k D L : ℕ) (S : v100803 F M L),
        Fintype.card M ≤ g → (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → G (g + k) ≤ D → 4 * D ≤ L → w231818 𝓑 q x Γ S →
          ∀ e ≤ Fintype.card 𝓑.v185394, ∀ β : M →₀ ℕ,
            (w578634 (fun i a => v080867 (x i) (𝓑.s a)) (w953457 z (w470916 P e D))).coeff β ∈
              S.V (fun i => β i) (D ^ 2 / (k + 1)) (G (g + D))

def w267643 : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), w302460 N Q err →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P₀ : F[X][X]) (t y : K) (D : Derivation F K K)
    (g g' : ℕ) (H : ℝ) (A M φ : Type) [Fintype A] [Fintype M] [Fintype φ] [DecidableEq A] [DecidableEq M]
    (P : v499093 D (A ⊕ M)) (q : A → v566686 F K) (Φ : φ → K) (𝒰 : Finset P.L) (S : Finset F) (T : Set (v566686 F K)),
    w887255 P₀ t y → D t = 1 → w027929 P₀ g → v319926 P₀ ≤ H → (∀ j, ∀ f ∈ (q j).1, D f ∈ (q j).1) →
    Fintype.card M + Fintype.card φ + 𝒰.card + S.card ≤ g → (∀ f, v208099 F t y g H (Φ f)) →
    (∀ u ∈ 𝒰, u ≠ 0 ∧ w913216 g (fun p : M × φ => P.x (.inr p.1) (Φ p.2)) u) → (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ H) →
    G g ≤ g' → Q g' (finrank ℚ F) → G (g + N g') < T.encard →
      ∃ (x : M → v566686 F K) (z : v294081 P.L F), (∀ i, x i ∈ T ∧ (∀ f, Φ f ∈ (x i).1) ∧ ∀ f ∈ (x i).1, D f ∈ (x i).1) ∧
        w112320 P z (Sum.elim q x) ∧ (∀ u ∈ 𝒰, z.val u ≠ 0) ∧ ∀ Ξ : M → Finset P.L, w971137 (P.pd ∘ Sum.inr) Ξ →
          (∀ i, ∀ u ∈ Ξ i, u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰) →
            v721114 (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) Ξ
              (G g * (1 + H + ∑ i, (ht (v080867 (x i) t) + ht (v080867 (x i) y))) / (g' + 1) +
                max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)))

def w486920 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : v354052 F K)
  (P₀ : F[X][X]) (y : K) (g k : ℕ) (H₀ H : ℝ) (q : 𝓑.v185394 → v566686 F K) (M : Type) [Fintype M] [DecidableEq M]
  (P : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (j : 𝓑.v185394 ↪ M) (o : M) (a₀ a₁ : 𝓑.v185394), v686540 𝓑 P₀ y g H₀ → H₀ ≤ H →
    (∀ b, w712604 𝓑 y H (q b)) → w342859 𝓑 q → Fintype.card M ≤ g → o ∉ Set.range j → a₀ ≠ a₁ →
    ∃ (n : ℕ) (Φ : Fin n → K) (𝒰 : Finset P.L) (S : Finset F) (Ξ w264715 : M → Finset P.L) (B : Set (v566686 F K)),
      n + 𝒰.card + S.card ≤ G (g + k) ∧ (∀ f, v208099 F 𝓑.t y (G (g + k)) (G (g + k) * (1 + H)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ w913216 (G (g + k)) (fun p : M × Fin n => P.x (.inr p.1) (Φ p.2)) u) ∧
      (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G (g + k) * (1 + H)) ∧ w971137 (P.pd ∘ Sum.inr) Ξ ∧ w971137 (P.pd ∘ Sum.inr) w264715 ∧
      (∀ i, ∀ u, u ∈ Ξ i ∨ u ∈ w264715 i → u ∈ 𝒰 ∧ P.pd (.inr i) u ∈ 𝒰) ∧ B.encard ≤ G g ∧
      ∀ (x : M → v566686 F K) (z : v294081 P.L F) (E : ℝ), 0 ≤ E → (∀ i, x i ∉ B ∧ w712604 𝓑 y H (x i) ∧ ∀ f, Φ f ∈ (x i).1) →
        w112320 P z (Sum.elim q x) → (∀ u ∈ 𝒰, z.val u ≠ 0) →
        v721114 (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) Ξ E →
        v721114 (P.pd ∘ Sum.inr) z (S.map ⟨algebraMap F P.L, (algebraMap F P.L).injective⟩) w264715 E →
          (∀ i, ht (v080867 (x i) 𝓑.t) ≤ G g * (1 + H₀ + E + H / (k + 1)) + G (g + k)) ∧
          (Matrix.of fun b c => v080867 (x (j c)) (𝓑.s b)).det ≠ 0 ∧ (∀ a, z.val (w495069 P j a o) ≠ 0) ∧
          ∀ i ∉ insert o (Set.range j), z.val (w495069 P j a₀ i) ≠ 0 ∧ z.val (v739766 P j o a₀ a₁ i) ≠ 0 ∧
            (∀ a, ht (z.val (v455516 P j o a₀ a i)) ≤ G g * (E + H / (k + 1)) + G (g + k)) ∧
            ∀ i' ∉ insert o (Set.range j), (i ≠ i' → z.val (v455516 P j o a₀ a₁ i) ≠ z.val (v455516 P j o a₀ a₁ i')) ∧
              ht (z.val (v739766 P j o a₀ a₁ i) / z.val (v739766 P j o a₀ a₁ i')) ≤ G g * (E + H / (k + 1)) + G (g + k)

def w054113 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : v354052 F K) (y : K)
  (H B : ℝ) (q : 𝓑.v185394 → v566686 F K) (M : Type) [Fintype M] [DecidableEq M] (P : v499093 𝓑.D (𝓑.v185394 ⊕ M))
  (j : 𝓑.v185394 ↪ M) (o : M) (a₀ a₁ : 𝓑.v185394) (x : M → v566686 F K) (z : v294081 P.L F), w030724 F K → 𝓑.v374654 →
    o ∉ Set.range j → w236986 F K + 2 * w110500 (w236986 F K) ^ 2 + 2 ≤ Fintype.card M → (∀ i, w712604 𝓑 y H (x i)) →
    w112320 P z (Sum.elim q x) → (Matrix.of fun b c => v080867 (x (j c)) (𝓑.s b)).det ≠ 0 →
    (∀ a, z.val (w495069 P j a o) ≠ 0) →
    (∀ i ∉ insert o (Set.range j), z.val (w495069 P j a₀ i) ≠ 0 ∧ z.val (v739766 P j o a₀ a₁ i) ≠ 0 ∧
      (∀ a, ht (z.val (v455516 P j o a₀ a i)) ≤ B) ∧ ∀ i' ∉ insert o (Set.range j),
        (i ≠ i' → z.val (v455516 P j o a₀ a₁ i) ≠ z.val (v455516 P j o a₀ a₁ i')) ∧
          ht (z.val (v739766 P j o a₀ a₁ i) / z.val (v739766 P j o a₀ a₁ i')) ≤ B) →
      ∃ (P' : F[X][X]) (t' y' : K), w887255 P' t' y' ∧ w027929 P' (w110500 (w236986 F K)) ∧
        v319926 P' ≤ G (w236986 F K) * (1 + B)

def w483801 : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), w302460 N Q err →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K) (g g' : ℕ), w030724 F K →
    2 ≤ w236986 F K → w887255 P t y → w027929 P g → G g ≤ g' → Q g' (finrank ℚ F) →
      {O : v566686 F K | G g * (1 + v319926 P + max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|))) <
        ht (v080867 O t) + ht (v080867 O y)}.encard ≤ G (g + N g')

def w011086 : Prop := ∀ (N : ℕ → ℕ) (Q : ℕ → ℕ → Prop) (err : ℕ → ℕ → ℝ → ℝ), w302460 N Q err →
  ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (P : F[X][X]) (t y : K) (g k g' : ℕ) (H E : ℝ)
    (T : Set (v566686 F K)), w030724 F K → 2 ≤ w236986 F K → w887255 P t y → w027929 P g → v319926 P ≤ H →
    (∀ O ∈ T, ht (v080867 O t) ≤ H) → G (g + k) ≤ g' → Q g' (finrank ℚ F) → G (g + k + N g') < T.encard →
    H / (k + 1) + G g * max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) + G (g + k) ≤ E →
      (∃ (P' : F[X][X]) (t' y' : K), w887255 P' t' y' ∧ w027929 P' (w110500 (w236986 F K)) ∧ v319926 P' ≤ E) ∧
        ∃ O ∈ T, ht (v080867 O t) + ht (v080867 O y) ≤ G g * v319926 P + E

end w387988.w897473
