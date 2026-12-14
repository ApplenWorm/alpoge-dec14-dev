module

public import P.M59365
public import P.M87152
public import P.M61679
public import P.M70615
public import P.M74684

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

namespace v477383

section Points

variable {k : ℕ}

def w480057 {ν : Fin k → ℤ} (hν : Function.Injective ν) (y : Fin k → w.A.M.F) (R : ℕ)
    (hy : ∀ v, w904492.w327685 (y v) R) : w904492.v999155 w.A.M k :=
  w348812 (fun v => w004295 (ν v)) (fun v => w734484 (ν v)) (w318072 hν) y R hy

theorem w259364 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (w167635 : w318935 ν pt) {A : w131897 → Γ} {X : w131897 → Δ} (w611673 : w369767 (v908891 A X))
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, w904492.w327685 (y v) R) (hy' : ∀ v, w904492.w327685 (y' v) R')
    (hs : ∀ v, w904492.w327685 (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, v050344 A (y v)) (hX : ∀ v, v050344 X (y' v)) :
    dist ((w480057 hν (fun v => y v ⊞₂ y' v) (R + R') hs).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)))
        ((w480057 hν y R hy).v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
          (w480057 hν y' R' hy').v565840.v892529 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k :=
  w121671.w249740 hν w167635 w611673 hy hy' hs hA hX

end Points

section w700416

variable {Γ : Type} [Fintype Γ] {k : ℕ}

theorem w914079 {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (w167635 : w318935 ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (y : w889322 w Γ) {o : ℝ} (hR : w790130 y (R / t) o) :
    w623087 (w482450 hν pt t R fun _ => y) y (2 * o + 22 / t) :=
  w121671.w587091 hν w167635 hk ht y hR

theorem w046047 {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (w167635 : w318935 ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (w181890 : R ≤ R') (z : Fin k → w889322 w Γ) {o : ℝ}
    (hz : ∀ v, w790130 (z v) (R / t) o) : w623087 (w482450 hν pt t R z) (w482450 hν pt t R' z) (4 * o + 4 / t) :=
  w121671.w218889 hν w167635 hk ht w181890 z hz

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)]

theorem w253849 {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (w167635 : w318935 ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (w181890 : Fintype.card σ * R' ≤ R)
    (z : Fin k → ∀ α, w889322 w (Γ' α)) {o : ℝ} (hz : ∀ v α, w790130 (z v α) (R' / t) o) :
    w623087 (w482450 hν pt t R fun v => w889322.v361912 (z v)) (w889322.v361912 fun α => w482450 hν pt t R' fun v => z v α)
      ((2 * o + 22 / t) * Fintype.card σ) :=
  w121671.w724895 hν w167635 hk ht w181890 z hz

end w700416

end v477383

end w920300
