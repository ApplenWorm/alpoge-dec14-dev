import P.M72764

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.w391179
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

class v074912 where
  sz : ℕ → ℕ
  w641148 : ∀ k, 100 * k ^ 3 + 24 ≤ sz k
  w623496 : ℕ → ℕ → ℕ → ℕ
  w521024 : ∀ d n M, w623496 d n M ≤ w424983 d n M

variable [v074912]

abbrev v167553 (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (v074912.sz k)) × (Fin s → Fin (k * k * v074912.sz k + 1)) × (Fin s → φ → Fin (k + 1)) ×
      (Fin s → φ → Bool)

def v992182 (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := v074912.w623496 (Fintype.card ι) n (w285131 k s)
def w904038 {ι : Type} [Fintype ι] {n s k : ℕ} (g : ι → Fin (v992182 ι n s k + 1)) (m : ι) :
    Fin (w067630 ι n s k + 1) :=
  (g m).castLE (Nat.succ_le_succ (v074912.w521024 _ _ _))

section w834666
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

structure w885911 : Prop where
  le : s ≤ k
  pos : 0 < w864701 k s
  count : w769371 k s s / v074912.sz k < (w864701 k s / 2) ^ Fintype.card (v973332 (w198376 ι κ φ n s))
  theta : 3 ≤ w864701 k s * v074912.sz k
  w623496 : v992182 ι n s k < v074912.sz k
  log : (k + 1 : ℝ) * Real.log ((w889255 (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤
      w164545 k / k * v074912.sz k
  w395860 : (k + 2) ^ s * ((1 + (v992182 ι n s k + 1) ^ Fintype.card ι) + 4) ≤ v074912.sz k

variable {ι κ φ s k}
def w754010 (x : v167553 ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) / (v074912.sz k : ℝ≥0)
def w029735 (x : v167553 ι φ s k) : w534253 ι κ φ s → ℝ≥0
  | .inl l => w754010 x l
  | .inr (.inr (.inr (.inl (_, l)))) => w754010 x l
  | _ => 1
def w528054 (x : v167553 ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (v074912.sz k : ℝ)

variable (κ)
open Classical in
def w915440 (i : Fin s) : w689164 (w667447 (w534253 ι κ φ s) (w996845 ι s (w067630 ι n s k))) :=
  .v350108 (.atom (.t (.inr (.inr (i, fun _ => 0))) (w591434 κ i) (2 * w864701 k s)))
    ((Finset.univ : Finset (ι → Fin (v992182 ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, w904038 g))) (w591434 κ i) (2 * w864701 k s)))

open Classical in
def w980071 (x : v167553 ι φ s k) (i : Fin s) : w534253 ι κ φ s → ℝ≥0 :=
  fun l => if l ∈ w591434 κ i then w029735 x l else 0

open Classical in
def w774508 (x : v167553 ι φ s k) (i : Fin s) (Pre : w689164 (w667447 (w534253 ι κ φ s) (w996845 ι s (w067630 ι n s k)))) :
    v922959 (w534253 ι κ φ s) (w996845 ι s (w067630 ι n s k)) where
  z := .inr (.inl i)
  T := w591434 κ i
  θ := w864701 k s
  ω := w980071 κ x i
  γ := w148637 k s (i + 1) (w528054 x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := w136913 k s (i + 1) (x.2.2.1 i f), P :=
        Pre ⊓ w915440 κ n i ⊓ w493302 κ n }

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
  k := v074912.sz k
  n := n
  dep := w198376 ι κ φ n s
  τ := w029735 x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => w774508 κ n x i (w489150 κ n x i)
end w834666

end w439130.w949381.w391179
