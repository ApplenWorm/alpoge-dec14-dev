module
public import P.M08549

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field.w083008
open w357961 w357961.w080701

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : w865716 b c)

def lam : w131897 → 𝓞 L := fun ω => ∑ k ∈ Finset.range G.n, (G.s : 𝓞 L) ^ k * w136914 b (G.X k ω)

def top (j : ℕ) : w131897 → w778835 D (G.M 0) := fun ω =>
  w909024 b (G.M 0) (lam G ω + G.v641011 * w136914 b (G.w007812 j ω) + (G.S : 𝓞 L) * w136914 b (G.w065886 j ω))

end w883580.Field.w083008
