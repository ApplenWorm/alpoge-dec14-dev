module
public import P.M01572
public import P.M39585

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial w439130.V w439130.V.w618655 w351061

def w180009 (G : ℕ → ℕ) : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K]
  [Algebra F K] (𝓑 : v354052 F K) (P₀ : F[X][X]) (y : K) (g : ℕ) (H : ℝ) (q : 𝓑.v185394 → v566686 F K),
    v686540 𝓑 P₀ y g H → (∀ j, w712604 𝓑 y H (q j)) → w342859 𝓑 q →
      ∃ S : Finset F, S.card ≤ G g ∧ (∀ s ∈ S, s ≠ 0 ∧ ht s ≤ G g * (1 + H)) ∧
        ∀ w : AbsoluteValue F ℝ, IsNonarchimedean w → (∀ s ∈ S, w s ≤ 1) →
          (∀ j b (k : ℕ), w (v080867 (q j) (𝓑.D^[k] (𝓑.s b))) ≤ 1) ∧ (∀ j, w (v080867 (q j) 𝓑.t) ≤ 1) ∧
          (∀ j, ∀ e ≤ Fintype.card 𝓑.v185394, w (((e : ℕ) : F) - v080867 (q j) 𝓑.t)⁻¹ ≤ 1) ∧
          w ((Matrix.of fun j b => v080867 (q j) (𝓑.s b)).det)⁻¹ ≤ 1

def w935818 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
  (𝓑 : v354052 F K) (y : K) (H : ℝ) (q : 𝓑.v185394 → v566686 F K) (P : v499093 𝓑.D (𝓑.v185394 ⊕ Empty))
  (z : v294081 P.L F) (w : AbsoluteValue F ℝ) (L : ℕ), (∀ j, w712604 𝓑 y H (q j)) → w342859 𝓑 q →
    w112320 P z (Sum.elim q Empty.elim) → IsNonarchimedean w → w (L.factorial : F) = 1 →
    (∀ j b (k : ℕ), w (v080867 (q j) (𝓑.D^[k] (𝓑.s b))) ≤ 1) → (∀ j, w (v080867 (q j) 𝓑.t) ≤ 1) →
    (∀ j, ∀ e ≤ Fintype.card 𝓑.v185394, w (((e : ℕ) : F) - v080867 (q j) 𝓑.t)⁻¹ ≤ 1) →
    w ((Matrix.of fun j b => v080867 (q j) (𝓑.s b)).det)⁻¹ ≤ 1 →
      ∀ e ≤ Fintype.card 𝓑.v185394, ∀ (D : ℕ) β, 4 * D ≤ L →
        w ((w953457 z (w470916 P e D)).coeff β) ≤ 1

def w616546 : Prop :=
  w189488 → w703796 → ∀ G G' : ℕ → ℕ, Lift G G' → w592678 G → w180009 G'

def w059205 : Prop :=
  w503808 → w616546 → w935818 → w020448

end w387988.w897473
