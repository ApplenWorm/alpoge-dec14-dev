module
public import P.M09629

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111 Finset

section Table
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def w817329 (𝓑 : v354052 k K) (e : ℕ) (a b : Fin (𝓑.m + 1)) : K :=
  (∑ l, 𝓑.dual l * algebraMap k K ((𝓑.table l b a).eval (e : k))) / (algebraMap k K (e : k) - 𝓑.t)

end Table

section Defs
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

def w733991 (𝓑 : v354052 F K) (q : 𝓑.v185394 → v566686 F K) : Matrix 𝓑.v185394 𝓑.v185394 F :=
  (Matrix.of fun j b => v080867 (q j) (𝓑.s b))⁻¹

def w363733 (𝓑 : v354052 F K) (q : 𝓑.v185394 → v566686 F K) (j : 𝓑.v185394) : K :=
  ∑ a, algebraMap F K (w733991 𝓑 q a j) * 𝓑.s a

def w460427 (𝓑 : v354052 F K) (q : 𝓑.v185394 → v566686 F K) (j : 𝓑.v185394) : K :=
  (∑ l, algebraMap F K (v080867 (q j) (𝓑.dual l)) * 𝓑.ω l) / (𝓑.t - algebraMap F K (v080867 (q j) 𝓑.t))

def w678170 (𝓑 : v354052 F K) (q : 𝓑.v185394 → v566686 F K) (c : F) : Prop :=
  (∃ j f, (f = 𝓑.t ∨ (∃ l, f = 𝓑.ω l ∨ f = 𝓑.dual l) ∨ (∃ a, f = 𝓑.s a) ∨
      ∃ e ≤ Fintype.card 𝓑.v185394, ∃ a b, f = w817329 𝓑 e a b) ∧ c = v080867 (q j) f) ∨
    (∃ a j, c = w733991 𝓑 q a j) ∨
    ∃ e ≤ Fintype.card 𝓑.v185394, (∃ j, c = ((e : F) - v080867 (q j) 𝓑.t)⁻¹) ∨
      c = ∏ j, ((e : F) - v080867 (q j) 𝓑.t) ∨ c = (∏ j, ((e : F) - v080867 (q j) 𝓑.t))⁻¹

def w315256 (𝓑 : v354052 F K) (q : 𝓑.v185394 → v566686 F K) (Γ : Finset K) : Prop :=
  𝓑.t ∈ Γ ∧ (∀ l, 𝓑.ω l ∈ Γ ∧ 𝓑.dual l ∈ Γ) ∧ (∀ a, 𝓑.s a ∈ Γ) ∧
    (∀ j, w363733 𝓑 q j ∈ Γ ∧ w460427 𝓑 q j ∈ Γ) ∧
    (∀ e ≤ Fintype.card 𝓑.v185394, ∀ a b, w817329 𝓑 e a b ∈ Γ) ∧
    ∀ c, w678170 𝓑 q c → algebraMap F K c ∈ Γ

end Defs

def w483823 : Prop := ∀ (L F M : Type) [Field L] [CharZero L] [Field F] [CharZero F] (N : ℕ)
  (S : v100803 F M N) (z : v294081 L F), (∀ j : ℕ, j ≤ N → (j : L)⁻¹ ∈ z.A ∧ z.val (j : L)⁻¹ = (j : F)⁻¹) →
    ∃ S' : v100803 L M N, ∀ α ρ l a, a ∈ S'.V α ρ l ↔ a ∈ z.A ∧ z.val a ∈ S.V α ρ l

def w181281 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : v354052 F K) (q : 𝓑.v185394 → v566686 F K) (M : Type) [Fintype M] [DecidableEq M] (x : M → v566686 F K)
  (P : v499093 𝓑.D (𝓑.v185394 ⊕ Empty)) (z : v294081 P.L F) (P' : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (z' : v294081 P'.L F),
    w871276 → (∀ j, ∀ f ∈ (q j).1, 𝓑.D f ∈ (q j).1) → w342859 𝓑 q → (∀ j b, 𝓑.s b ∈ (q j).1) →
      (∀ i a, 𝓑.s a ∈ (x i).1) →
      w112320 P z (Sum.elim q Empty.elim) → w112320 P' z' (Sum.elim q x) → ∀ (e D : ℕ) (β : M →₀ ℕ),
        (w578634 (fun i => v821038 P' (.inr i)) (w470916 P' e D)).coeff β ∈ z'.A ∧
          z'.val ((w578634 (fun i => v821038 P' (.inr i)) (w470916 P' e D)).coeff β) =
            (w578634 (fun i a => v080867 (x i) (𝓑.s a)) (w953457 z (w470916 P e D))).coeff β

def w641621 : Prop := ∀ G : ℕ → ℕ, w767388 G → ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : v354052 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.v185394 → v566686 F K),
    v686540 𝓑 P₀ y g H → (∀ j, w712604 𝓑 y H (q j)) → w342859 𝓑 q → ∃ Γ : Finset K, Γ.card ≤ G g ∧
      (∀ f ∈ Γ, v208099 F 𝓑.t y (G (G g)) (G (G g) * (1 + H)) f) ∧ w315256 𝓑 q Γ ∧ 𝓑.m ≤ G g

def w690959 : Prop := w189488 → w759989 → ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : v354052 F K) (y : K) (H : ℝ) (q : 𝓑.v185394 → v566686 F K) (Γ : Finset K) (M : Type) [Fintype M]
  [DecidableEq M] (x : M → v566686 F K) (L : ℕ) (S : v100803 F M L) (P : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (z : v294081 P.L F)
  (Y : v938478 P) (𝒪 : w262670 Y), (∀ j, w712604 𝓑 y H (q j)) → w342859 𝓑 q → w315256 𝓑 q Γ →
    (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → w112320 P z (Sum.elim q x) → w231818 𝓑 q x Γ S →
      ∀ (l : M) (n : ℕ) (i : M) (j : ℕ), n + j + 1 ≤ L → 𝒪.coeff (.inr i) j (Y.w178487 l n i) ∈ z.A ∧
        z.val (𝒪.coeff (.inr i) j (Y.w178487 l n i)) ∈
          S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 6 (16 * (𝓑.m + Fintype.card 𝓑.v185394 + n + j + 4))

def w859793 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : v354052 k K)
  (ι : Type) [DecidableEq ι] (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι)) (Y : v938478 P) (e : ℕ),
    ∃ Φ : w233111 Y e, ∀ p a b, Φ.v915987 (Y.kernel p) a b = P.x p (w817329 𝓑 e a b)

def w372175 : Prop := w189488 → w759989 → ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : v354052 F K) (y : K) (H : ℝ) (q : 𝓑.v185394 → v566686 F K) (Γ : Finset K) (M : Type) [Fintype M]
  [DecidableEq M] (x : M → v566686 F K) (L : ℕ) (S : v100803 F M L) (P : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (z : v294081 P.L F)
  (Y : v938478 P) (e : ℕ) (Φ : w233111 Y e), (∀ j, w712604 𝓑 y H (q j)) → w342859 𝓑 q → w315256 𝓑 q Γ →
    (∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) → w112320 P z (Sum.elim q x) → w231818 𝓑 q x Γ S →
    e ≤ Fintype.card 𝓑.v185394 → (∀ p a b, Φ.v915987 (Y.kernel p) a b = P.x p (w817329 𝓑 e a b)) →
      ∀ (l : M) (n : ℕ) a b, n + 1 ≤ L → Φ.v915987 (Y.v798554 l n) a b ∈ z.A ∧
        z.val (Φ.v915987 (Y.v798554 l n) a b) ∈ S.V (Pi.single l (n + 1 : ℤ)) 6 (16 * (𝓑.m + Fintype.card 𝓑.v185394 + n + 4))

def w197987 : Prop := ∀ G : ℕ → ℕ, w767388 G → w686181 G → w015956 → w759989 → w444302 →
  w281135 → w158153 → w855826 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (𝓑 : v354052 k K) (M : Type) [Fintype M] [DecidableEq M] (P : v499093 𝓑.D (𝓑.v185394 ⊕ M)) (Y : v938478 P)
  (𝒪 : w262670 Y) (e : ℕ) (Φ : w233111 Y e) (Φ₀ : w233111 Y 0) (c k' D L : ℕ) (S : v100803 P.L M L),
    G^[2] (Fintype.card M + 𝓑.m + k') ≤ D → 4 * D ≤ L →
    (∀ (l : M) (n : ℕ) (i : M) (j : ℕ), n + j + 1 ≤ L → 𝒪.coeff (.inr i) j (Y.w178487 l n i) ∈
      S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 6 (c + 16 * (n + j))) →
    (∀ (l : M) (n : ℕ) a b, n + 1 ≤ L → Φ.v915987 (Y.v798554 l n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n) ∧
      Φ₀.v915987 (Y.v798554 l n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 6 (c + 16 * n)) →
    (∀ i, (P.x (.inr i) 𝓑.t - (e : P.L))⁻¹ ∈ S.V (Pi.single i 1) 0 0 ∧
      (P.x (.inr i) 𝓑.t)⁻¹ ∈ S.V (Pi.single i 1) 0 0) →
    v597120 P e / v597120 P 0 ∈ S.V 0 2 c → v597120 P 0 / v597120 P e ∈ S.V 0 2 c → ∀ β : M →₀ ℕ,
      (w578634 (fun i => v821038 P (.inr i)) (w470916 P e D)).coeff β ∈
        S.V (fun i => β i) ((D : ℝ) ^ 2 / (k' + 1)) (G^[3] (c + Fintype.card M + 𝓑.m + D))

def w940009 : Prop := w189488 → w483823 → w181281 → w641621 →
  w690959 → w859793 → w372175 → w197987 → w048035

end w387988.w897473
