import P.M35199
import P.M56484
import P.M71008
import P.M52671
import P.M58801

section

noncomputable section
namespace w403962.v823908
open scoped NNReal BigOperators
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

section w283887
def w929299 (k : ℕ) : ℝ := 1 / (12 * (k : ℝ) ^ 2)

def w871036 (k : ℕ) : ℝ := (k : ℝ) ^ 2 + k

def w749975 (k s j : ℕ) : ℝ := if j = 0 then 0 else 1 / (4 * w871036 k) *
    (w929299 k / (k : ℝ) ^ 2) ^ (s - j)

def w004386 (k s : ℕ) : ℝ := w749975 k s 1 * w929299 k / (20 * (k : ℝ) ^ 2)

def w936705 (k s j : ℕ) : ℝ := (1 + 2 * ((s - j : ℕ) : ℝ)) * w004386 k s

def w273444 (k s j : ℕ) : ℝ := w004386 k s + w871036 k * ∑ i ∈ Finset.Ioc j s, w749975 k s i

def w001238 (k s j : ℕ) (N : ℝ) : ℕ := ⌊w749975 k s j * N⌋₊

def w477834 (k s j G : ℕ) : ℝ := G *
    (w749975 k s j - 2 * w749975 k s (j - 1) - 4 * w004386 k s) - 4 * w004386 k s

def w770292 (k s j G : ℕ) : ℝ := max 0 (w477834 k s j G)

def w051713 (k s j : ℕ) (γ' : ℝ) : ℝ := w749975 k s j * γ' + w936705 k s j + w004386 k s

def w310640 (k s : ℕ) : ℕ := ⌈(k : ℝ) / w004386 k s⌉₊

def w892680 (d n k s : ℕ) : ℕ := w439130.w949381.w424983 d n (w310640 k s)

def w204082 (k s j : ℕ) : ℝ :=
    ((k : ℝ) ^ 2 / (3 * w929299 k) + 2) ^ (j + 1) / (w749975 k s 1 * w929299 k)

end w283887
def w300870 (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := w892680 (Fintype.card ι) n k s

abbrev w988133 (ι κ φ : Type) (s : ℕ) : Type := ι ⊕ κ ⊕ (Fin s × φ) ⊕ (Fin s × ι) ⊕ Unit

noncomputable instance (priority := high) w608255 (ι κ φ : Type) (s : ℕ) :
    DecidableEq (w988133 ι κ φ s) := Classical.decEq _

abbrev v819083 (ι : Type) (s B : ℕ) : Type := Unit ⊕ Fin s ⊕ (Fin s × (ι → Fin (B + 1)))

section w834666
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
def w651953 : w988133 ι κ φ s → ℕ
  | .inr (.inr (.inl _)) => 1
  | _ => n

variable {ι κ φ s k}
variable (κ)
open Classical in
def w692926 (i : Fin s) : Finset (w988133 ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inr (.inr (.inl (j, _)))) => j ≤ i
    | _ => True

open Classical in
def w962057 : Finset (w988133 ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inl _) => True
    | .inr (.inr (.inr (.inr _))) => True
    | _ => False

open Classical in
def w140159 (i : Fin s) : w689164 (w439130.w667447 (w988133 ι κ φ s) (v819083 ι s (w300870 ι n s k))) :=
  .v350108 (.atom (.t (.inr (.inr (i, fun _ => 0))) (w692926 κ i) (2 * w004386 k s)))
    ((Finset.univ : Finset (ι → Fin (w300870 ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, g))) (w692926 κ i) (2 * w004386 k s)))

def w534803 : w689164 (w439130.w667447 (w988133 ι κ φ s) (v819083 ι s (w300870 ι n s k))) :=
    .atom (.t (.inl ()) (w962057 κ) (w004386 k s))

end w834666
section w479701
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
open Classical in
def w193424 (n : ℕ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    v819083 ι s (w300870 ι n s k) → w988133 ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => eval z (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => (g m : ℤ)
    | .inr (.inl c) => eval (fun m => (g m : ℤ)) (ρ c)
    | .inr (.inr (.inl (j, f))) => eval (fun m => (g m : ℤ)) (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then (g m : ℤ) else 0
    | .inr (.inr (.inr (.inr _))) => 0

def w809312 (n : ℕ) (v : v973332 (fun _ : ι => n)) : v973332 (w651953 ι κ φ n s) :=
    ⟨(.inl v.1.1, v.1.2), v.2⟩

def w928214 (p : ℕ) [Fact p.Prime] (n : ℕ) :
    v129527 (w080701.w702044 p) (fun _ : ι => n) →ₐ[w080701.w702044 p] v129527 (w080701.w702044 p)
    (w651953 ι κ φ n s) :=
  rename (w809312 (κ := κ) (φ := φ) (s := s) n)

end w479701
end w403962.v823908
