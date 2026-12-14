import P.M07527
import P.M32220
import P.M79455

noncomputable section

namespace w439130.w902588.v581810

open Module
open scoped NNReal Classical

section w569116
variable {k F : Type} [Field k] [Field F] [Algebra k F] (X : Frame k F) {r : ℕ}

def v325187 (n : ℤ) (z : F) (P : w877358 k F) (i : ℤ) (q : F) : k := P.v010477 z i (q / X.D z ^ n)

def v056009 (n : ℤ) (a : Derivation ℤ F F) (q : F) : F := a q + n * X.D (a X.x) * q

def v048733 (f : F) : Derivation ℤ F F := f • X.D.restrictScalars ℤ

def w071360 (a : Derivation ℤ F F) (D : Finset (w877358 k F)) (z : w877358 k F → F) (N : ℕ) : Prop :=
  (∀ P ∈ D, P.v121985 (z P) = 1 ∧ P.v494659 (1 - N) (a (z P))) ∧ ∀ P ∉ D, P.v494659 0 (a P.v901826)

def v383891 (n : ℤ) (P : w877358 k F) (z : F) (e : ℕ → F) : Prop :=
  ∀ j : ℕ, e j ∈ X.R n (Finsupp.single P ((j : ℤ) + 1)) ∧ ∀ i, v325187 X n z P (w571971 i) (e j) = if i = j then 1 else 0

def w638679 (n : ℤ) (a : Derivation ℤ F F) (D : Finset (w877358 k F)) (z : w877358 k F → F) (N : ℕ)
    (e : w877358 k F → ℕ → F) (q : Fin r → F) (τ : k) : Prop :=
  w725249 (fun P => v325187 X n (z P) P) (v056009 X n a) n (fun P => P.v010477 (z P) 1 (a (z P))) D N e q τ

def v753664 (n : ℤ) (a : Derivation ℤ F F) (D : Finset (w877358 k F)) (z : w877358 k F → F) (N : ℕ) (q : Fin r → F)
    (τ : k) : Prop := ∃ e, (∀ P ∈ D, v383891 X n P (z P) (e P)) ∧ w638679 X n a D z N e q τ

end w569116

section w984841
variable {L ι : Type} [Field L] (S : w753444 L) {r : ℕ}

def w713079 (n : ℤ) (f q : ∀ i, S.K i) : ∀ i, S.K i := fun i => v056009 (S.X i) n (v048733 (S.X i) (f i)) (q i)

def w366237 (n : ℤ) (z : ∀ β : S.w931005, S.K β.1) (β : S.w931005) (i : ℤ) (q : ∀ i, S.K i) : L :=
  v325187 (S.X β.1) n (z β) β.2 i (q β.1)

def w919816 (f : ∀ i, S.K i) (z : ∀ β : S.w931005, S.K β.1) (β : S.w931005) : L := β.2.v010477 (z β) 1 (f β.1 * (S.X β.1).D (z β))

def w539031 (π : ι → S.w931005) (D : Finset ι) : Prop :=
  Set.InjOn π D ∧ (∀ x ∈ D, π x ∉ S.v259673) ∧ ∀ i, ∃ x ∈ D, (π x).1 = i

def w039066 (f : ∀ i, S.K i) (π : ι → S.w931005) (D : Finset ι) (z : ∀ β : S.w931005, S.K β.1) (N : ℕ) : Prop :=
  ∀ β : S.w931005, β.2.v121985 (z β) = 1 ∧
    β.2.v494659 (if β ∈ D.image π then 1 - N else if β ∈ S.v259673 then 1 else 0) (f β.1 * (S.X β.1).D (z β))

def w682837 (n : ℤ) (β : S.w931005) (z : ∀ β : S.w931005, S.K β.1) (e : ℕ → ∀ i, S.K i) : Prop :=
  ∀ j : ℕ, e j ∈ S.w380327 n (Pi.single β.1 (Finsupp.single β.2 ((j : ℤ) + 1))) ∧
    ∀ i, w366237 S n z β (w571971 i) (e j) = if i = j then 1 else 0

def w496460 (n : ℤ) (f : ∀ i, S.K i) (π : ι → S.w931005) (D : Finset ι) (z : ∀ β : S.w931005, S.K β.1) (N : ℕ)
    (e : ι → ℕ → ∀ i, S.K i) (q : Fin r → ∀ i, S.K i) (τ : L) : Prop :=
  w725249 (fun x => w366237 S n z (π x)) (w713079 S n f) n (fun x => w919816 S f z (π x)) D N e q τ

end w984841

section Model
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : w753444 L} (M : w289150 Ω F S)

def w481399 (x : w877358 Ω F) : F := M.par (M.sp x) - algebraMap Ω F (x.val (M.par (M.sp x)))

def w840902 (β : S.w931005) : S.K β.1 := M.red β.1 (M.par β)

def w947302 (a : Derivation ℤ F F) (i : S.ι) : S.K i := M.red i (a (M.z i))

def w800083 (β : S.w931005) (c : Ω) : Prop := M.par β * M.par (S.w224517 β) = algebraMap Ω F c

def w980634 (b : Valuation Ω ℝ≥0) (d : Derivation ℤ Ω Ω) : Prop := ∀ c, b (d c) ≤ b c

variable (L) in
def Flat (b : Valuation Ω ℝ≥0) (d : Derivation ℤ Ω Ω) : Prop := ∀ c : L, b (d (algebraMap L Ω c)) < 1

structure Integral (b : Valuation Ω ℝ≥0) (d : Derivation ℤ Ω Ω) (a : Derivation ℤ F F) (D : Finset (w877358 Ω F))
    (N : ℕ) : Prop where
  log : w980634 b d
  lift : w076961 d a
  marks : w539031 S M.sp D
  w045661 : w071360 a D (w481399 M) N
  size : ∀ i, M.v i (a (M.z i)) ≤ 1

def w623087 (b : Valuation Ω ℝ≥0) (c : Ω) (l : L) : Prop := b (c - algebraMap L Ω l) < 1

def w673117 {t : Ω} (b : w267866 L t) (τ : Ω) (ρ : ℚ) : Prop := (w553964 (b.1 t) = -1 → b.1 (-t * τ - ρ) < 1) ∧
  ∀ c : L, w553964 (b.1 (t - algebraMap L Ω c)) = 1 → b.1 ((t - algebraMap L Ω c) * τ - ρ) < 1

end Model

def w843312 (p : ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F], Frame k F → Prop) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [w030724 k F] (X : Frame k F), p k F X

end w439130.w902588.v581810
