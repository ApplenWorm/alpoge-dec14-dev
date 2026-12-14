import P.M47063
import P.M89925

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v285448
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w949381
open w357961.w560388 (w689164 w850890)

section w674746
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
  (y : V → ι → v608917 p)

def w801477 : w667447 ι V → Submodule (w080701.w702044 p) (w722469 p dep (w080701.w702044 p) N)
  | .t z T θ => (w084218 dep _ (y z) (w502878 T) (θ * N)).comap (w722469 p dep (w080701.w702044 p) N).subtype
  | .c ω γ => (w240864 p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap (w722469 p dep (w080701.w702044 p) N).subtype

def w938566 : w689164 (w667447 ι V) → Submodule (w080701.w702044 p) (w722469 p dep (w080701.w702044 p) N)
  | .atom a => w801477 p dep N y a
  | .sup x x' => w938566 x ⊓ w938566 x'
  | .inf x x' => w938566 x ⊔ w938566 x'

def w953118 (x x' : w689164 (w667447 ι V)) : ℝ :=
  ((Module.finrank (w080701.w702044 p) (w938566 p dep N y x') : ℝ) -
    Module.finrank (w080701.w702044 p) (w938566 p dep N y x ⊓ w938566 p dep N y x' : Submodule _ _)) /
    Module.finrank (w080701.w702044 p) (w461399 p dep (w080701.w702044 p) N)

def w612697 (w : w689164 (w667447 ι V)) (Q : v129527 (w080701.w702044 p) dep) : Prop :=
  ∃ h : Q ∈ w722469 p dep (w080701.w702044 p) N, (⟨Q, h⟩ : w722469 p dep (w080701.w702044 p) N) ∈ w938566 p dep N y w
end w674746

def w345619 (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ) (ρ : κ → MvPolynomial ι (v608917 p)) :
    w300491 p κ (v129527 (w080701.w702044 p) fun _ : ι => n) :=
  fun c => eval₂ (WittVector.map C) (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ c)

section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ} {p : ℕ} [Fact p.Prime]

open Classical in
def w704587 (n : ℕ) (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι) :
    w996845 ι s (w067630 ι n s k) → w534253 ι κ Unit s → v608917 p
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => z (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : v608917 p)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : v608917 p)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : v608917 p)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : v608917 p) else 0
    | .inr (.inr (.inr (.inr _))) => 0

def w197712 (n : ℕ) (z : ι → v608917 p) (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι)
    (v : w996845 ι s (w067630 ι n s k)) : w534253 ι κ Unit s → v608917 p :=
  w300491.v254319 (fun l => n - w198376 ι κ Unit n s l) (w704587 (s := s) (k := k) n z ρ pl v)
end values

section w686176
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ}

open Classical in
def w825281 (n : ℕ) (y : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (pl : ℕ → ι) :
    w996845 ι s (w067630 ι n s k) → w534253 ι κ Unit s → 𝓞 F
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => y (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : 𝓞 F)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : 𝓞 F)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : 𝓞 F)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : 𝓞 F) else 0
    | .inr (.inr (.inr (.inr _))) => 0

open Classical in
def w180196 (n : ℕ) (e : ι → ℕ) (pl : ℕ → ι) : w996845 ι s (w067630 ι n s k) → w534253 ι κ Unit s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => e (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end w686176

end w439130.w906888.v285448
