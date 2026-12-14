module
public import P.M32430

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial w439130.V w439130.V.w618655 w351061

def w703796 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : v354052 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (O : v566686 F K),
    v686540 𝓑 P₀ y g H → w712604 𝓑 y H O → ∀ v : Fin (𝓑.m + 1) → F,
      (∀ l l', v l * v080867 O (𝓑.ω l') + v080867 O (𝓑.ω l) * v l' =
        ∑ a, (𝓑.table l l' a).eval (v080867 O 𝓑.t) * v a) → v = 0

def w264616 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : v354052 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (O : v566686 F K),
    v686540 𝓑 P₀ y g H → w712604 𝓑 y H O → ∀ l (k : ℕ),
      ht (v080867 O (𝓑.D^[k] (𝓑.ω l)) / k.factorial) ≤ G (g + k) * (1 + H)

def w515382 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : v354052 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ)
  (q : 𝓑.v185394 → v566686 F K) (P : v499093 𝓑.D (𝓑.v185394 ⊕ Empty)) (z : v294081 P.L F),
    v686540 𝓑 P₀ y g H → (∀ j, w712604 𝓑 y H (q j)) → w342859 𝓑 q →
    w112320 P z (Sum.elim q Empty.elim) → ∀ e ≤ Fintype.card 𝓑.v185394, ∀ w : List 𝓑.v185394,
      w.foldr (fun a f => v239065 P a f) (v597120 P e / v597120 P 0) ∈ z.A ∧
        ht (z.val (w.foldr (fun a f => v239065 P a f) (v597120 P e / v597120 P 0))) ≤
          G (g + w.length) * (1 + H)

def w792057 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : v354052 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ)
  (q : 𝓑.v185394 → v566686 F K) (P : v499093 𝓑.D (𝓑.v185394 ⊕ Empty)) (z : v294081 P.L F),
    v686540 𝓑 P₀ y g H → (∀ j, w712604 𝓑 y H (q j)) → w342859 𝓑 q →
    w112320 P z (Sum.elim q Empty.elim) → ∀ e ≤ Fintype.card 𝓑.v185394, ∀ m : ℕ,
      (∀ β, (w593185 P (v597120 P e / v597120 P 0) m).coeff β ∈ z.A ∧
        ht (z.val ((w593185 P (v597120 P e / v597120 P 0) m).coeff β)) ≤ G (g + m) * (1 + H)) ∧
      (w593185 P (v597120 P e / v597120 P 0) m).support.card ≤ (m + 1) ^ g

def w503808 : Prop := w189488 → w703796

def w698128 : Prop :=
  w189488 → w703796 → ∀ G : ℕ → ℕ, w767388 G → w264616 (G^[3])

def w614470 : Prop :=
  w189488 → ∀ G : ℕ → ℕ, w767388 G → w264616 G → w655569 (G^[3])

def w931787 : Prop :=
  w189488 → ∀ G : ℕ → ℕ, w767388 G → w655569 G → w515382 (G^[3])

def w138797 : Prop :=
  ∀ G : ℕ → ℕ, w767388 G → w515382 G → w792057 (G^[3])

def w344143 : Prop :=
  w189488 → ∀ G : ℕ → ℕ, w767388 G → w792057 G → w392611 (G^[3])

def w034182 : Prop :=
  w503808 → w698128 → w614470 → w382787

def w793107 : Prop :=
  w931787 → w138797 → w344143 → w696252

end w387988.w897473
