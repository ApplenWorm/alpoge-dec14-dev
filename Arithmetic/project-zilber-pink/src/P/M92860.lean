module
public import P.M77306

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field.w865716.w667124
open w357961 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : w865716 b c)

def v498322 (k : ℕ) : Fin k ⊕ Fin (G.n - k) → ℕ := Sum.elim (fun a => a) (fun j => k + 1 + j)

abbrev w502714 (k : ℕ) : Type := (a : {i : Fin G.n // (i : ℕ) < k}) → w778835 D (G.w990750 a.1)

abbrev w884313 (k : ℕ) : Type :=
  ((a : {i : Fin G.n // k < (i : ℕ)}) → w778835 D (G.w990750 a.1)) × w778835 D G.B₀ × w778835 D G.w005243

def low (k : ℕ) (ω : w131897) : w502714 G k := fun a => G.X a.1 ω

def high (k : ℕ) (ω : w131897) : w884313 G k := (fun a => G.X a.1 ω, G.Z ω, G.R ω)

def w456020 (k : ℕ) : Fin k ⊕ Fin (G.n - k) → ℕ := Sum.elim (fun a => G.w990750 a) (fun j => G.M (k + 1 + j))

instance w500640 (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : NeZero (w456020 G k γ) := by
  rcases γ with a | j
  · exact G.w463032 _
  · exact G.w978705 _

def w038799 (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : w131897 → w778835 D (w456020 G k γ) :=
  fun ω => w909024 b (w456020 G k γ) (G.w299127 k (v498322 G k γ) ω)

def w786284 (k : ℕ) : Fin k ⊕ Fin (G.n - k) → ℕ :=
  Sum.elim (fun a => G.w990750 a) (fun j => if k + 1 + (j : ℕ) < G.n then G.w990750 (k + 1 + j) else G.w005243)

instance w651325 (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : NeZero (w786284 G k γ) := by
  rcases γ with a | j
  · exact G.w463032 _
  · simp only [w786284, Sum.elim_inr]
    split_ifs
    · exact G.w463032 _
    · exact G.w792689

def w947571 (c₀ : ℤ) (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : w131897 → w778835 D (w786284 G k γ) :=
  fun ω => w909024 b (w786284 G k γ) (G.w143513 c₀ k (v498322 G k γ) ω)

end w883580.Field.w865716.w667124
