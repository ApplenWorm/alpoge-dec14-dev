import P.M35199

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

section w283887
def w164545 (k : ℕ) : ℝ := 1 / (12 * (k : ℝ) ^ 2)
def w443216 (k : ℕ) : ℝ := (k : ℝ) ^ 2 + k
def w591178 (k s j : ℕ) : ℝ := if j = 0 then 0 else 1 / (4 * w443216 k) * (w164545 k / (k : ℝ) ^ 2) ^ (s - j)
def w864701 (k s : ℕ) : ℝ := w591178 k s 1 * w164545 k / (20 * (k : ℝ) ^ 2)
def w762717 (k s j : ℕ) : ℝ := (1 + 2 * ((s - j : ℕ) : ℝ)) * w864701 k s
def w197929 (k s j : ℕ) : ℝ := w864701 k s + w443216 k * ∑ i ∈ Finset.Ioc j s, w591178 k s i
def w922812 (k s j : ℕ) (N : ℝ) : ℕ := ⌊w591178 k s j * N⌋₊
def w153652 (k s j G : ℕ) : ℝ := G * (w591178 k s j - 2 * w591178 k s (j - 1) - 4 * w864701 k s) - 4 * w864701 k s
def w136913 (k s j G : ℕ) : ℝ := max 0 (w153652 k s j G)
def w148637 (k s j : ℕ) (γ' : ℝ) : ℝ := w591178 k s j * γ' + w762717 k s j + w864701 k s
def w285131 (k s : ℕ) : ℕ := ⌈(k : ℝ) / w864701 k s⌉₊
def w889255 (d n k s : ℕ) : ℕ := w424983 d n (w285131 k s)
def w769371 (k s j : ℕ) : ℝ := ((k : ℝ) ^ 2 / (3 * w164545 k) + 2) ^ (j + 1) / (w591178 k s 1 * w164545 k)
end w283887

def w067630 (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := w889255 (Fintype.card ι) n k s

abbrev w534253 (ι κ φ : Type) (s : ℕ) : Type := ι ⊕ κ ⊕ (Fin s × φ) ⊕ (Fin s × ι) ⊕ Unit
noncomputable instance (priority := high) w711318 (ι κ φ : Type) (s : ℕ) : DecidableEq (w534253 ι κ φ s) := Classical.decEq _

abbrev w996845 (ι : Type) (s B : ℕ) : Type := Unit ⊕ Fin s ⊕ (Fin s × (ι → Fin (B + 1)))

abbrev v167553 (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (w468242 k)) × (Fin s → Fin (k * k * w468242 k + 1)) × (Fin s → φ → Fin (k + 1)) × (Fin s → φ → Bool)

section w834666
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

def w198376 : w534253 ι κ φ s → ℕ
  | .inr (.inr (.inl _)) => 1
  | _ => n

variable {ι κ φ s k}
def w754010 (x : v167553 ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) / (w468242 k : ℝ≥0)
def w029735 (x : v167553 ι φ s k) : w534253 ι κ φ s → ℝ≥0
  | .inl l => w754010 x l
  | .inr (.inr (.inr (.inl (_, l)))) => w754010 x l
  | _ => 1
def w528054 (x : v167553 ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (w468242 k : ℝ)

variable (κ)
open Classical in
def w591434 (i : Fin s) : Finset (w534253 ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inr (.inr (.inl (j, _)))) => j ≤ i
    | _ => True
open Classical in
def w708541 : Finset (w534253 ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inl _) => True
    | .inr (.inr (.inr (.inr _))) => True
    | _ => False
variable {κ}

variable (κ)
def w922546 (i : Fin s) : w689164 (w667447 (w534253 ι κ φ s) (w996845 ι s (w067630 ι n s k))) := .atom (.t (.inr (.inl i)) (w591434 κ i) (w864701 k s))
open Classical in
def w915440 (i : Fin s) : w689164 (w667447 (w534253 ι κ φ s) (w996845 ι s (w067630 ι n s k))) :=
  .v350108 (.atom (.t (.inr (.inr (i, fun _ => 0))) (w591434 κ i) (2 * w864701 k s)))
    ((Finset.univ : Finset (ι → Fin (w067630 ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, g))) (w591434 κ i) (2 * w864701 k s)))
def w493302 : w689164 (w667447 (w534253 ι κ φ s) (w996845 ι s (w067630 ι n s k))) := .atom (.t (.inl ()) (w708541 κ) (w864701 k s))

open Classical in
def w980071 (x : v167553 ι φ s k) (i : Fin s) : w534253 ι κ φ s → ℝ≥0 := fun l => if l ∈ w591434 κ i then w029735 x l else 0

open Classical in
def w774508 (x : v167553 ι φ s k) (i : Fin s) (Pre : w689164 (w667447 (w534253 ι κ φ s) (w996845 ι s (w067630 ι n s k)))) :
    v922959 (w534253 ι κ φ s) (w996845 ι s (w067630 ι n s k)) where
  z := .inr (.inl i)
  T := w591434 κ i
  θ := w864701 k s
  ω := w980071 κ x i
  γ := w148637 k s (i + 1) (w528054 x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := w136913 k s (i + 1) (x.2.2.1 i f), P := Pre ⊓ w915440 κ n i ⊓ w493302 κ n }

def w489150 (x : v167553 ι φ s k) : ℕ → w689164 (w667447 (w534253 ι κ φ s) (w996845 ι s (w067630 ι n s k)))
  | 0 => w493302 κ n
  | j + 1 => if h : j < s then w489150 x j ⊓ (w774508 κ n x ⟨j, h⟩ (w489150 x j)).K (.inl ()) else w489150 x j

def w120647 (x : v167553 ι φ s k) (i : Fin s) : w689164 (w667447 (w534253 ι κ φ s) (w996845 ι s (w067630 ι n s k))) :=
  (w774508 κ n x i (w489150 κ n x i)).K (.inl ())

variable (ι φ s k)
open Classical in
def w834666 (x : v167553 ι φ s k) : w673368 where
  ι := w534253 ι κ φ s
  V := w996845 ι s (w067630 ι n s k)
  fin := inferInstance
  dec := w711318 ι κ φ s
  k := w468242 k
  n := n
  dep := w198376 ι κ φ n s
  τ := w029735 x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => w774508 κ n x i (w489150 κ n x i)

open Classical in
def w186908 : List w673368 := (Finset.univ : Finset (v167553 ι φ s k)).toList.map (w834666 ι κ φ n s k)
end w834666

section w479701
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
open Classical in
def w491099 (n : ℕ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    w996845 ι s (w067630 ι n s k) → w534253 ι κ φ s → ℤ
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

def w482171 (n : ℕ) (v : v973332 (fun _ : ι => n)) : v973332 (w198376 ι κ φ n s) := ⟨(.inl v.1.1, v.1.2), v.2⟩
def v602423 (p : ℕ) [Fact p.Prime] (n : ℕ) : v129527 (w080701.w702044 p) (fun _ : ι => n) →ₐ[w080701.w702044 p] v129527 (w080701.w702044 p) (w198376 ι κ φ n s) :=
  rename (w482171 (κ := κ) (φ := φ) (s := s) n)
end w479701

end w439130.w949381
