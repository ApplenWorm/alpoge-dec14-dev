module

public import P.M44948
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M22305
public import P.M96269
public import P.M28661
public import P.M39365

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755
open w920300.w296662 w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {D : v873289 W}

structure w206922 (S : w911996 D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) where
  Ω : w322504.{0} (w702044 p)
  X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))
  φ : Ω.tov747052.Hom W.M.tov747052
  hφ : w322504.w289513 φ
  val : ∀ N, w480725 N → w169362 hφ (X.ζ N) = S.w966821 (w868153 U) lam (Function.Embedding.refl ℕ) N
  Λ : w199645 X

def w585325 (A : Type) [Fintype A] : A ↪ ℕ :=
  (Fintype.equivFin A).toEmbedding.trans ⟨fun k => k.val + 1, fun _ _ h => Fin.ext (Nat.succ_injective h)⟩

def w102906 {A : Type} [Fintype A] (r : A → v608917 p) : w844553 p := ∑ k, Finsupp.single (w585325 A k) (r k)

open Classical in
def v735729 {A : Type} [Fintype A] (m : ℕ) (Z : A → w131897 → ZMod (p ^ (m + 1))) : w354531 :=
  if h : ∃ g : w354531, ∀ k, w205776 g (w357546 (Function.Embedding.refl ℕ) (v663444 (w585325 A k) : w617383 p m)) = Z k then h.choose else 1

def w575309 {S : w911996 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : w206922 S U lam m) : w672285 W (m + 1) :=
  fun {_ _} _ _ Z w a => v735729 m Z • w080701.w381257 Finset.univ fun α => w080701.w381257 Finset.univ fun j : Fin (m + 1) =>
    a (α, j) • w169362 R.hφ (R.Λ.line (w102906 (w α)) ((j : ℕ) + 1))

def w481503 {S : w911996 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : w206922 S U lam m) (h : w354531) (a : ℕ) : w816164 W.M :=
  w816164.map (R.hφ.comp (W.w610832 h)) (R.X.w110838 a)

end w920300.w296662.w565755
