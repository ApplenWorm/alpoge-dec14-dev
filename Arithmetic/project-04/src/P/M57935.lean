import P.M69038
import P.M24717

set_option autoImplicit false
noncomputable section
namespace w803620
open IntermediateField GT w955610 Set
def w860388 : Prop := w988133 fun k Ω L _ _ _ _ _ _ => ∀ (S τ κ : Type) [Field S] [Algebra k S] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
  (t : τ → Ω) (y : κ → L) i (O : ValuationSubring L) (φ : O →+* S) (s : {j // j ≠ i} → S), v021549 k L →
  IsTranscendenceBasis k t → w220459 k O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl i) → Function.Surjective φ → IsLocalHom φ →
  (∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) → (∀ j, ∃ h, φ ⟨algebraMap Ω L (t j.1), h⟩ = s j) →
  w909576 (adjoin k (range s)) S → w909576 Ω L
def w748625 : Prop := w866873 → w456900 → w825979 → w976268 → w860388
def w135438 : Prop := w456900 → w860388 → v850837
def w558999 (p : ∀ (k : Type) [Field k], Prop) : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], p k
def w128749 : Prop := w558999 fun k _ => ∀ (L ι ν μ : Type) [Field L] [Algebra k L] [Fintype ι] [Fintype ν] [Fintype μ] (c : ι → L) (ξ : ν → L) (e : μ → ν), ∃ s ∉ w001567 k c,
  ∀ (c' : ι → k) (L' : Type) [Field L'] [Algebra k L'] (w005195 : ν → L'), s ∉ w001567 k c' → w001567 k (Sum.elim c ξ) ≤ w001567 k (Sum.elim (algebraMap _ L' ∘ c') w005195) →
    (∀ x : ν → k, w001567 k (Sum.elim c ξ) ≤ w001567 k (Sum.elim c' x) → w001567 k w005195 ≤ w001567 k x) → w909576 k (adjoin k (range (w005195 ∘ e))) →
    w909576 (adjoin k (range c)) (adjoin (adjoin k (range c)) (range (ξ ∘ e)))
def w635813 : Prop := w988133 fun Ω F L _ _ _ _ _ _ => ∀ [CharZero Ω], IsAlgClosed F → w703009 ℚ Ω → ∀ U : Submodule Ω F, U.FG → ∀ (ν : Type) [Fintype ν] (ξ : ν → L),
  adjoin F (range ξ) = ⊤ → (∀ P ∉ w001567 F ξ, ∃ x : ν → F, (∀ i, x i ∈ U) ∧ w001567 F ξ ≤ w001567 F x ∧ P ∉ w001567 F x) → ∀ W : IntermediateField F L, w909576 F W → W = ⊥
def w612619 : Prop := w456900 → w635813 → w128749 → v893965.v419420
def w090075 : Prop := w558999 fun k _ => ∀ N δ, ∃ B : ℕ, ∀ X : Set (Fin N → k), v893965.v468098 δ X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, w848704.w508020 X Z ∧ v893965.v468098 B Z
def w681986 : Prop := w090075 → v893965.v419420 → v893965.v748001
def w618805 : Prop := v893965.v748001 → v893965.v028199
def w140887 : Prop := (v893965.v419420 → v419420) ∧ (v893965.v748001 → v748001) ∧ (v893965.v028199 → v028199)
def w901695 : Prop := w846000 → w456900 → w825979 → w357598 → w811516 → w870198 → w128749 → w090075 → v893965.v310521
theorem w056387 (g : w664009 ∧ w444992) (w102785 : w866873) (sub : w456900) (w807418 : w825979) (l : w976268) (w265582 : w748625) (w007888 : w135438) (w002935 : w860388 → w128749) (w551448 : w635813) (w304660 : w612619)
    (comp : w090075) (w511153 : w681986) (w361913 : w618805) (q : w140887) (hyp : w001650) (w556193 : GT.v173904) : v690086 ∧ v893965.v690086 :=
  have k := w265582 w102785 sub w807418 l
  have u := w304660 sub w551448 (w002935 k)
  have c := w511153 comp u
  ⟨⟨⟨g.1, g.2, w007888 sub k⟩, q.1 u, q.2.1 c, q.2.2 (w361913 c), hyp w556193 sub (q.2.2 (w361913 c))⟩, u, c, w361913 c⟩
end w803620
