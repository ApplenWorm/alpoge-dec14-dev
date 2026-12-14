import P.M75648

set_option autoImplicit false
noncomputable section
namespace w299695
open w920401

abbrev w929030 (ι : Type) := (ι → ℝ) → ℂ
section
variable {I : Type} [Fintype I] [DecidableEq I]
def w476770 (L : List (w523590 I)) (D : ℕ) (f : w929030 I) : Prop :=
  (fun x => (f x).re) ∈ W L ^ D ∧ (fun x => (f x).im) ∈ W L ^ D
def Ext {ν : Type} (L : List (w523590 I)) (F : ν → w929030 I) (L' : List (w523590 I)) : Prop :=
  ∀ f ∈ L', f ∈ L ∨ ∃ a, f = (fun x => (F a x).re) ∨ f = fun x => (F a x).im
def w073250 {κ : Type} {n : ℕ} (e : Fin n × I ↪ κ) (L : List (w523590 I)) : List (w523590 κ) :=
  (List.finRange n).flatMap fun i => L.map (pull fun j => e (i, j))
def w548221 (L : List (w523590 I)) (c b : ℕ) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (n : ℕ) (e : Fin n × I ↪ κ) (S : ℕ) (H : κ → w523590 κ) (P : Finset (κ → ℝ)),
    b ≤ S → Fintype.card κ ≤ S → n ≤ S → (∀ i, H i ∈ W (w073250 e L) ^ S) →
    (∀ p ∈ P, (∀ i, H i p = 0) ∧ w799124 H p) → P.card ≤ w731930 c S
def w818587 (f : w929030 I) : Prop := ∀ k : ℕ, ContDiff ℝ k f
def w485600 (j : I) (f : w929030 I) : w929030 I := fun x => fderiv ℝ f x (Pi.single j 1)
end

def w275897 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L : List (w523590 I)) (b : ℕ), 16 ≤ b → L.length ≤ b →
  v887503 b L → w548221 L 4 b
def w243231 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L L' : List (w523590 I)) (c b : ℕ) (ν : Type) [Fintype ν]
  (φ : ν → w929030 I) (q : ν → ℕ → w929030 I), 16 ≤ b → w548221 L c b → (∀ f ∈ L, w943200 f) → Fintype.card ν ≤ b → (∀ a, w818587 (φ a)) →
  (∀ a k, w476770 L b (q a k)) → (∀ a x, ∑ k ∈ Finset.range (b + 1), q a k x * φ a x ^ k = 0) →
  (∀ a, Dense {x | ∑ k ∈ Finset.range b, (k + 1) * q a (k + 1) x * φ a x ^ k ≠ 0}) → Ext L φ L' → w548221 L' (c + 1) b
def w013658 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L L' : List (w523590 I)) (c b : ℕ) (r μ : Type) [Fintype r]
  [DecidableEq r] [Fintype μ] (G G' : (I → ℝ) → Matrix r r ℂ) (Ω : I → (I → ℝ) → Matrix r r ℂ) (ψ : μ → w523590 I),
  16 ≤ b → 2 ≤ c → w548221 L c b → w451596 b L → Fintype.card r ≤ b → Fintype.card μ ≤ b →
  (∀ a a', w818587 fun x => G x a a') → (∀ j a a', w476770 L b fun x => Ω j x a a') →
  (∀ j x a a', w485600 j (fun y => G y a a') x = (G x * Ω j x) a a') →
  (∀ x, G x * G' x = 1 ∧ ∀ a a', ‖G x a a'‖ ≤ b ∧ ‖G' x a a'‖ ≤ b) →
  (∀ l, ψ l ∈ W L ^ b ∧ ∀ x, |ψ l x| ≤ b) →
  (∀ x ξ a a', ‖fderiv ℝ (fun y => G y a a') x ξ‖ ≤ b * ∑ l, |fderiv ℝ (ψ l) x ξ|) →
  Ext L (fun (p : r × r) x => G x p.1 p.2) L' → w548221 L' (c + 4) b
def w447711 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L : List (w523590 I)) (c b : ℕ), 16 ≤ b → 2 ≤ c → w451596 b L →
  w548221 L c b → ∃ K : w263970 c, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : I ↪ κ) (S : ℕ), b ≤ S → Fintype.card κ ≤ S →
    K.ok S (L.map (pull e))
def w844193 : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (L : List (w523590 I)) (D D' : ℕ) (f f' : w929030 I),
  (∀ z : ℂ, w476770 L D fun _ => z) ∧ (∀ u ∈ W L ^ D, w476770 L D fun x => (u x : ℂ)) ∧
  (w476770 L D f → (D ≤ D' → w476770 L D' f) ∧ (w476770 L D f' → w476770 L D (f + f')) ∧ (w476770 L D' f' → w476770 L (D + D') (f * f')) ∧
    (fun x => ‖f x‖ ^ 2) ∈ W L ^ (2 * D) ∧ (∀ L', (∀ u ∈ L, u ∈ L') → w476770 L' D f) ∧
    ∀ α, w451596 α L → w818587 f ∧ ∀ j, w476770 L (D + α) (w485600 j f)) ∧
  (∀ (ν : Type) (F : ν → w929030 I) (P : MvPolynomial ν ℂ), (∀ a, w476770 L D (F a)) → P.totalDegree ≤ D' →
    w476770 L (D' * D) fun x => MvPolynomial.eval (fun a => F a x) P) ∧
  ∀ (ν : Type) [Fintype ν] (F : ν → w929030 I), ∃ L', Ext L F L' ∧ (∀ u ∈ L, u ∈ L') ∧ (∀ a, w476770 L' 1 (F a)) ∧
    (w451596 D L → (∀ a, w818587 (F a) ∧ ∀ j, w476770 L' D (w485600 j (F a))) → w451596 D L')

end w299695
