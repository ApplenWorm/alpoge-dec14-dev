module
public import P.M06759
public import P.M31532
public import P.M52273
public import P.M45037
public import P.M04957
public import P.M45971
public import P.M47972

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {w255117 : κ → ℕ} [∀ α, NeZero (w255117 α)] {w875734 : ℕ} [NeZero w875734]

namespace w656129
variable (D : w656129 w c c₁ k κ w255117 w875734)

def N₀ : ℕ := ∏ Q ∈ D.Qs, (Q : ℕ)

def M (α : κ) : ℕ := D.N₀ * D.u α

def Ω (α : κ) : ℕ := w.m0 * D.M α

def P₂ : Finset (v921748 L) := w247074 D.Qs

open Classical in
def w392112 (α : κ) (p : v921748 L) : ℝ := if p ∈ D.Ps then D.s α p else if p ∈ D.P₂ then D.a₂ else 0

open Classical in
def w037696 (p : v921748 L) : ℝ := if p ∈ D.Ps then D.w282358 p else if p ∈ D.P₂ then D.a₂ else 0

open Classical in
def w663594 (p : v921748 L) : Ideal (𝓞 L) :=
  if p ∈ D.Ps then RingHom.ker p.1.ι * Ideal.span {((w.m0 : ℕ) : 𝓞 L)}
  else Ideal.span {((w.m0 * D.N₀ : ℕ) : 𝓞 L)}

abbrev w130799 (α : κ) : Type := (w.D → ZMod (D.v₁ * D.v' α)) × w778835 w.D w.m0

def w027634 (X : κ × Fin D.N → w131897 → w778835 w.D w875734) (i : κ × Fin D.N) : w131897 → 𝓞 L :=
  w.w623945 1 fun o => w645413 w.m0 (D.M i.1) (X i o)

def w170613 (X : κ × Fin D.N → w131897 → w778835 w.D w875734) (i : κ × Fin D.N) (o : w131897) : D.w130799 i.1 :=
  w521362 w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o)

def w586213 (X : κ × Fin D.N → w131897 → w778835 w.D w875734) (p : v921748 L) (i : κ × Fin D.N) (o : w131897) :
    w637941 p.1.P × D.w130799 i.1 :=
  (p.1.ι (D.w027634 X i o), D.w170613 X i o)

def w488433 (X : κ × Fin D.N → w131897 → w778835 w.D w875734) (i : κ × Fin D.N) (o : w131897) : w778835 w.D D.N₀ × D.w130799 i.1 :=
  (w909024 (w.v072991 1) D.N₀ (D.w027634 X i o), D.w170613 X i o)

def w335949 (X : κ × Fin D.N → w131897 → w778835 w.D w875734) : w.W.M.F := w851296 w.W fun o i => D.w488433 X i o

open Classical in
def w637167 (X : κ × Fin D.N → w131897 → w778835 w.D w875734) (p : v921748 L) : w.W.M.F :=
  if p ∈ D.Ps then w392675 w.W (D.w586213 X p) (fun i => (D.s i.1 p).toNNReal) else D.a₂.toNNReal • D.w335949 X

open Classical in
def ν (X : κ × Fin D.N → w131897 → w778835 w.D w875734) : w.v001272 := w584145 (D.Ps ∪ D.P₂) (D.w637167 X)

end w656129
end w883580.Field.v690086
