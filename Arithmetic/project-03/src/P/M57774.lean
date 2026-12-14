import P.M36938
import P.M03790
import P.M10557
import P.M38132

noncomputable section
namespace w439130.w611278.w960669
open MvPolynomial w439130.V.w618655 NumberField Height Module Fintype w595962 w277889
open scoped Nat

variable {g M : ℕ}

structure w789361 (s : v697191 g M) (Ω W : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    Prop where
  det : A.det ^ 4 = κ ^ 8
  null : w667951 M Ω = κ • s.null W
  gradient : ∀ e j, w970752 {j} M Ω 0 e = κ * s.phase e * ∑ i, w970752 {i} M W 0 (s.map e) * A i j
  harmonic : ∀ c P, v259780 Ω c P = κ ^ 2 * s.phase c.1 * s.phase c.2 *
    v259780 W (s.map c.1, s.map c.2) (aeval (fun j => ∑ i, X i * C (A i j)) P)

def w502200 : Prop := ∀ g M, 0 < M → 4 ∣ M → ∀ T : v818345 (Fin g), ∃ (s : v697191 g M)
  (π : Equiv.Perm (w246527 g M)), (∀ e, (π e).1 = s.map e.1) ∧
    ∀ Ω W κ, w137641 Ω → w137641 W → T.w643928 Ω W κ → ∃ A, w789361 s Ω W κ A

def w915145 : Prop := ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : w935068 g M × w935068 g M),
  w137641 τ → IsLinearMap ℂ (v259780 τ c) ∧ ∀ (ι : Type) [DecidableEq ι] (s : Finset ι) (l : ι → Fin g),
    v259780 τ c (∏ i ∈ s, X (l i)) = ∑ t ∈ s.powerset, Complex.I ^ (s \ t).card *
      (w970752 (t.val.map l) M τ 0 c.1 * w970752 ((s \ t).val.map l) M τ 0 c.2)

section Vector
variable (M) {δ : Type} (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ)

def w574132 (k : ℕ) : Prop := ∀ T : v818345 (Fin g), ∃ (s : v697191 g M) (π : Equiv.Perm δ) (ζ : δ → ℂ),
  (∀ j, ζ j ^ (4 * M ^ 2) = 1) ∧ ∀ Ω W κ, w137641 Ω → w137641 W → T.w643928 Ω W κ →
    w667951 M Ω = κ • s.null W ∧ ∀ j, Φ Ω j ^ 4 = κ ^ (4 * k) * (ζ j * Φ W (π j)) ^ 4

structure w301791 [Fintype δ] (n A : ℕ) : Prop where
  pos : 0 < n
  card_le : card δ ≤ A
  w148789 : ∀ j, w787938 {ξ | w137641 (v348260 M ξ)} A fun ξ => n * Φ (v348260 M ξ) j
  norm_le : ∀ Ω, w137641 Ω → w034953 (1 / (4 * (g + 1)! : ℕ)) Ω → ∀ j, ‖n * Φ Ω j‖ ≤ A

def w949130 (r : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ Ω, v354052 Ω → ∃ j, c * Real.exp (-(r * w595962.w090844 Ω)) ≤ ‖Φ Ω j‖
end Vector

def w668625 (P : ∀ (g _ _ _ _ : ℕ) (δ : Type) [Fintype δ], (Matrix (Fin g) (Fin g) ℂ → δ → ℂ) → Prop) : Prop :=
  ∀ (g M k n A : ℕ) (δ : Type) [Fintype δ] (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ), w493923 g ≤ M → 4 ∣ M → 0 < k →
    w574132 M Φ k → w301791 M Φ n A → P g M k n A δ Φ

def w536392 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (E : Fin g → w246527 g M) : ℂ :=
  w652013 M τ (Subtype.val ∘ E)

variable (G : ℕ → ℕ)

def w138391 : Prop := w668625 fun g M k n A δ _ Φ => ∃ (S : Type) (_ : Fintype S)
  (X : w056197 (Sym2 (Fin g)) (w935068 g M) Unit δ S (4 * k) 0), X.v686540 (G (g + M + A)) ∧
    (∀ χ, w134742 χ → X.w155511 χ (Real.pi / (32 * (g + 1)!))) ∧ (∀ r, w949130 Φ r → X.w885911 (4 * r)) ∧
    (∀ s ξ, X.fibre s ξ = 1) ∧ X.denominator = 0 ∧ ∃ s, ∀ Ω, w137641 Ω → ∃ ξ ∈ X.domain,
      X.base s ξ = w667951 M Ω ∧ X.form s ξ = fun j => (n * Φ Ω j) ^ 4

def w499319 : Prop := w668625 fun g M k _ A δ _ Φ => ∀ τ, w137641 τ → ∀ (L : Type) [Field L] [NumberField L]
  (i : L →+* ℂ) (y : w935068 g M → L), w046480 i (w667951 M τ) y →
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ) (w : δ → L'),
      i'.comp (algebraMap L L') = i ∧ w046480 i' (Φ τ) w ∧
        w274347 L w ≤ (k + 1) * logHeight y + G (g + M + k + A) * finrank ℚ L

def w985856 : Prop := w668625 fun g M k _ A δ _ Φ => ∀ (e : ℕ) (r : ℝ), w949130 Φ r →
  4 ^ g * (e + 1) * (4 * r) < Real.pi / (32 * (g + 1)!) → ∀ τ, w137641 τ → Φ τ ≠ 0 ∧ ∀ (L : Type) [Field L]
    [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L) (w : δ → L), w046480 i (w667951 M τ) y →
      w046480 i (Φ τ) w →
        (k - 1 / (e + 1 : ℝ)) * logHeight y ≤ logHeight w + G (g + M + k + A + e) * finrank ℚ L

def w024381 : Prop := ∀ g M, 0 < M → 4 ∣ M → w574132 M (w536392 (g := g) M) (g + 2) ∧
  ∀ s D, w574132 M (fun τ => w205698 (g := g) (M := M) (s := s) (D := D) τ) (D * (g + 1) + 2 * s)

def w274859 : Prop := ∀ g M, 0 < M → w301791 M (w536392 (g := g) M) (M ^ g) (G (g + M)) ∧
  ∀ s D, w301791 M (fun τ => w205698 (g := g) (M := M) (s := s) (D := D) τ) (M ^ (g * D)) (G (g + M + s + D))

def w993074 (N : ℕ → ℕ) : Prop := ∀ g M, N g ≤ M → 4 ∣ M → w949130 (w536392 (g := g) M) (N g / M ^ 2)

def w037900 (M₁ : ℕ → ℕ → ℕ) (N : ℕ → ℕ) (g n : ℕ) : ℕ :=
  M₁ g n * (4 * (w493923 g + 128 * 4 ^ g * (n + 1) * (g + 1)! * N g))

def w423253 : Prop := ∀ G G', Lift G G' → w138391 G'
def w634403 : Prop := ∀ G G', Lift G G' → w138391 G → w499319 G'
def w843218 : Prop := ∀ G G', Lift G G' → w138391 G → w985856 G'
def w902133 : Prop := w502200 → w915145 → w024381
def w375718 : Prop := w915145 → ∀ G G', Lift G G' → w274859 G'
def w580204 : Prop := w423253 → w634403 → w843218 → w024381 →
  (∀ G G', Lift G G' → w274859 G') → ∀ M₁ N, w077684 M₁ → w993074 N →
    v429426 (w037900 M₁ N)

end w439130.w611278.w960669
