import Mathlib
import P.M59315

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w920401

open Filter Topology Set

noncomputable section

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def w269440 (v : ι → w523590 ι) (f : w523590 ι) : w523590 ι := ∑ j, v j * v592540 j f
def w943200 (f : w523590 ι) : Prop := ∀ k : ℕ, ContDiff ℝ k f
def w062698 (v : ι → w523590 ι) (s : w523590 ι) (γ : ℝ → ι → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, s (γ t) ≠ 0 ∧ HasDerivAt γ (fun j => v j (γ t) / s (γ t)) t
def w451596 (α : ℕ) (L : List (w523590 ι)) : Prop := ∀ φ ∈ L, w943200 φ ∧ ∀ j, v592540 j φ ∈ W L ^ α
end
def pull {ι κ : Type} (e : ι → κ) (f : w523590 ι) : w523590 κ := fun x => f (x ∘ e)

structure w263970 (c : ℕ) where
  ok : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ℕ → List (w523590 ι) → Prop
  two : 2 ≤ c
  out : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {S : ℕ} {L : List (w523590 ι)}, ok S L →
    16 ≤ S ∧ Fintype.card ι ≤ S ∧ w451596 S L ∧ (∀ S', S ≤ S' → ok S' L) ∧
    ok (ι := Option (ι ⊕ ι)) (2 * S + 1) (L.map (pull (some ∘ .inl)) ++ L.map (pull (some ∘ .inr))) ∧
    ∀ (H : ι → w523590 ι) (P : Finset (ι → ℝ)), (∀ i, H i ∈ W L ^ S) → (∀ p ∈ P, (∀ i, H i p = 0) ∧ w799124 H p) →
      P.card ≤ w731930 c S

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def w911996 {c : ℕ} (K : w263970 c) {A : Type} (S : ℕ) (L : List (w523590 ι)) (H : ι → w523590 ι) (w478944 : Finset ι) (pt : A → ι → ℝ) (P : Finset A) : Prop :=
  K.ok S L ∧ (∀ i, H i ∈ W L ^ S) ∧ ∀ a ∈ P, (∀ i, i ∉ w478944 → H i (pt a) = 0) ∧ w799124 H (pt a)
def w488775 {A μ : Type} [Fintype μ] (S : ℕ) (L : List (w523590 ι)) (F : μ → w523590 ι) (pt : A → ι → ℝ) (P : Finset A) : Prop :=
  Fintype.card μ ≤ S ∧ (∀ l, F l ∈ W L ^ S) ∧ ∀ a ∈ P, ∀ l, |F l (pt a)| < 1
end
def v932501 {A : Type} (K : ℝ) (P P' : Finset A) : Prop := P' ⊆ P ∧ (P.card : ℝ) ≤ K * P'.card
def w554120 {A μ : Type} (r : ℕ) (ε : ℝ) (y : A → μ → ℝ) (P : Finset A) : Prop :=
  ∃ V : Submodule ℝ (μ → ℝ), Module.finrank ℝ V ≤ r ∧ ∀ a ∈ P, ∃ v ∈ V, ∀ l, |y a l - v l| ≤ ε

def w655437 : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : List (w523590 ι)) (α D : ℕ),
    (∀ D', D ≤ D' → W L ^ D ≤ W L ^ D') ∧ (∀ L', W L ^ D ≤ W (L ++ L') ^ D ∧ W L' ^ D ≤ W (L ++ L') ^ D) ∧
    (∀ (κ : Type) (e : ι → κ), ∀ f ∈ W L ^ D, pull e f ∈ W (L.map (pull e)) ^ D) ∧
    (∀ φ, ∀ f ∈ W (φ :: L) ^ D, ∃ f' ∈ W (L.map (pull some)) ^ D, ∀ x, f x = f' fun o => o.elim (φ x) x) ∧
    (∀ G : MvPolynomial ι ℝ, G.totalDegree ≤ D → (fun x => MvPolynomial.eval x G) ∈ W L ^ D) ∧
    (∀ (v : ι → w523590 ι) (f : w523590 ι) x, w269440 v f x = fderiv ℝ f x fun j => v j x) ∧
    (v887503 α L → w451596 α L ∧ (∀ α', α ≤ α' → v887503 α' L) ∧ (∀ L', v887503 α L' → v887503 α (L ++ L')) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : ι → κ), v887503 α (L.map (pull e))) ∧
    (w451596 α L → (∀ f ∈ W L ^ D, w943200 f ∧ ∀ j, v592540 j f ∈ W L ^ (D + α)) ∧
      ∀ (H : ι → w523590 ι) (a : ι), (∀ i, i ≠ a → H i ∈ W L ^ D) → ∃ v : ι → w523590 ι,
        (∀ j, v j ∈ W L ^ (Fintype.card ι * (D + α))) ∧ (∀ i, i ≠ a → w269440 v (H i) = 0) ∧
        ∀ f x, (w799124 (Function.update H a f) x ↔ w269440 v f x ≠ 0))) ∧
  (∀ (A B : Type) (P : Finset A) (Q : Finset B) (r : A → B → Prop), (∀ a ∈ P, ∃ b ∈ Q, r a b) → P.Nonempty →
    ∃ b ∈ Q, ∃ P', v932501 Q.card P P' ∧ ∀ a ∈ P', r a b) ∧
  ∀ a b x y : ℕ, w731930 a (w731930 b x) = w731930 (a + b) x ∧ (a ≤ b → x ≤ y → w731930 a x ≤ w731930 b y) ∧ (16 ≤ x → x ^ 4 ≤ 2 ^ x)

def w196070 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → w523590 ι), (∀ j, w943200 (v j)) →
    (∀ (s : w523590 ι) (γ γ' : ℝ → ι → ℝ) (a b : ℝ), w943200 s → w062698 v s γ a b → w062698 v s γ' a b → γ b = γ' b → a ≤ b → γ a = γ' a) ∧
    ∀ (κ : Type) [Fintype κ] (h : κ → w523590 ι) (f : w523590 ι) (P : Finset (ι → ℝ)), (∀ k, w943200 (h k)) → w943200 f →
      Bornology.IsBounded {x | ∀ k, 0 < h k x} → (∀ x, (∀ k, 0 < h k x) → w269440 v f x ≠ 0) → (∀ p ∈ P, ∀ k, 0 < h k p) →
      ∃ η, 0 < η ∧ ∀ p ∈ P, ∃ (γ : ℝ → ι → ℝ) (a b : ℝ), a < 0 ∧ 0 < b ∧ γ 0 = p ∧ w062698 v (w269440 v f) γ a b ∧
        (∀ t ∈ Ioo a b, ∀ k, η < h k (γ t)) ∧ ∀ t, t = a ∨ t = b → ∃ k, h k (γ t) = η ∧ w269440 v (h k) (γ t) ≠ 0

def w976467 (N q D B : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : List (w523590 ι)) (H : ι → w523590 ι) (P : Finset (ι → ℝ)),
    Fintype.card ι = N → L.length = q → v887503 D L → (∀ i, H i ∈ W L ^ D) →
      (∀ p ∈ P, (∀ i, H i p = 0) ∧ w799124 H p) → P.card ≤ B
def w584708 : Prop := ∀ N D : ℕ, w976467 N 0 D ((2 * (N + 1) * (D + 1)) ^ ((N + 1) * N))
def w428756 : Prop := ∀ N q D B : ℕ, w976467 (N + 1) q (4 * (N + 2) * (D + 1)) B → w976467 N (q + 1) D (6 * (N + 1) * B)

def w879881 : Prop :=
  ∀ (κ : ℕ) (φ : ℕ → ℝ → ℝ) (lam : ℝ), 0 < lam → lam ≤ 1 → (∀ i, ∀ t ∈ Ioo (-lam) lam, HasDerivAt (φ i) (φ (i + 1) t) t) →
    (∀ t ∈ Ioo (-lam) lam, |φ 0 t| ≤ 1) →
    ((∀ t ∈ Ioo (-lam) lam, -1 ≤ φ (κ + 2) t) ∨ ∀ t ∈ Ioo (-lam) lam, φ (κ + 2) t ≤ 1) → ∀ t, |t| ≤ lam / 2 →
      (∀ i ≤ κ + 1, |φ i t| * lam ^ i ≤ 2 ^ ((κ + 5) ^ 2)) ∧
      |φ 0 0 - ∑ i ∈ Finset.range (κ + 1), φ i t * (-t) ^ i / i.factorial| ≤ 2 ^ ((κ + 5) ^ 2) * (|t| / lam) ^ (κ + 1)

def w710748 : Prop :=
  ∀ (c : ℕ) (K : w263970 c) (ι A μ : Type) [Fintype ι] [DecidableEq ι] [Fintype μ] (S κ : ℕ) (ρ : ℝ) (L : List (w523590 ι)) (H : ι → w523590 ι)
    (w478944 : Finset ι) (F : μ → w523590 ι) (pt : A → ι → ℝ) (P : Finset A), w911996 K S L H w478944 pt P → w488775 S L F pt P →
    w478944.Nonempty → κ < S → 0 < ρ → ρ ≤ 1 / 2 → P.Nonempty →
    ∃ (L' : List (w523590 (Option (ι ⊕ ι)))) (H' : Option (ι ⊕ ι) → w523590 (Option (ι ⊕ ι))) (w439577 : Finset (Option (ι ⊕ ι)))
      (F' : Fin (κ + 1) × μ → w523590 (Option (ι ⊕ ι))) (w189535 : A → Option (ι ⊕ ι) → ℝ) (P' : Finset A),
      v932501 (w731930 2 S / ρ ^ 2) P P' ∧ w911996 K (2 ^ S) L' H' w439577 w189535 P' ∧ w488775 (2 ^ S) L' F' w189535 P' ∧ w439577.card + 1 = w478944.card ∧
      ∀ a ∈ P', ∃ b : Fin (κ + 1) → ℝ, ∑ i, |b i| ≤ w731930 2 S ∧
        ∀ l, |F l (pt a) - ∑ i, b i * F' (i, l) (w189535 a)| ≤ w731930 2 S * ρ ^ (κ + 1)

def w394847 : Prop :=
  ∀ (c : ℕ) (K : w263970 c) (m : ℕ) (ι A μ : Type) [Fintype ι] [DecidableEq ι] [Fintype μ] (S κ : ℕ) (ρ : ℝ) (L : List (w523590 ι)) (H : ι → w523590 ι)
    (w478944 : Finset ι) (F : μ → w523590 ι) (pt : A → ι → ℝ) (P : Finset A), w911996 K S L H w478944 pt P → w488775 S L F pt P →
    w478944.card = m → κ < S → 0 < ρ → ρ ≤ 1 / 2 → ∃ P', v932501 (w731930 (m + c) S ^ (m + 1) / ρ ^ (2 * m)) P P' ∧
      w554120 ((κ + 1) ^ m) ((2 * w731930 (m + c) S) ^ m * ρ ^ (κ + 1)) (fun a l => F l (pt a)) P'

def w222084 : Prop :=
  ∀ (A μ : Type) [Fintype μ] (r : ℕ) (ε U : ℝ) (y : A → μ → ℝ) (w : μ → ℝ) (P : Finset A), w554120 r ε y P →
    2 * r ≤ Fintype.card μ → 0 < Fintype.card μ → (∀ l, 1 ≤ w l ∧ w l ≤ U) →
    (∀ a ∈ P, ∀ l, |y a l| ≤ 1 ∧ ∃ k : ℤ, y a l * w l = k) → ε * (4 * Fintype.card μ * U) ^ 2 < 1 →
      ∃ c : μ → ℝ, c ≠ 0 ∧ ∀ a ∈ P, ∑ l, c l * y a l = 0

def w672629 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (g : w523590 ι) (w478944 : Finset ι) (P : Finset (ι → ℝ)) (δ : ℝ), w943200 g →
    (∀ x, 0 ≤ g x) → 0 < δ → (∀ p ∈ P, g p = 0 ∧ ∀ᶠ x in 𝓝 p, g x = 0 → (∀ i ∈ w478944, x i = p i) → x = p) →
      ∃ (c : ι → ℝ) (pt : (ι → ℝ) → ι → ℝ), ∀ p ∈ P, dist (pt p) p < δ ∧ (∀ i, i ∉ w478944 → v592540 i g (pt p) = c i) ∧
        w799124 (fun i x => if i ∈ w478944 then x i else v592540 i g x - c i) (pt p)

def w511861 {ι : Type} (D : ℕ) (J : Finset ι) (P : Finset (ι → ℝ)) : Prop :=
  ∃ G : MvPolynomial ι ℝ, G ≠ 0 ∧ G.totalDegree ≤ D ∧ (∀ i ∈ G.vars, i ∈ J) ∧ ∀ p ∈ P, MvPolynomial.eval p G = 0

def w001650 : Prop :=
  ∀ (c : ℕ) (K : w263970 c) (ι : Type) [Fintype ι] [DecidableEq ι] (S e : ℕ) (L : List (w523590 ι)) (g : w523590 ι) (w478944 : Finset ι) (l : ι) (T : ℝ)
    (P : Finset (ι → ℝ)), K.ok S L → g ∈ W L ^ S → (∀ x, 0 ≤ g x) → 1 ≤ T → l ∉ w478944 → 1 ≤ e →
    (2 * e) ^ (w478944.card + 1) ^ 2 ≤ S →
    (∀ p ∈ P, g p = 0 ∧ (∀ᶠ x in 𝓝 p, g x = 0 → (∀ i ∈ w478944, x i = p i) → x = p) ∧
      ∀ i ∈ insert l w478944, |p i| ≤ T ∧ ∃ k : ℤ, p i = k) →
      ∃ P', v932501 (w731930 (w478944.card + c + 3) S * T ^ (8 * (w478944.card + 1 : ℝ) ^ 2 / e)) P P' ∧
        w511861 ((2 * e) ^ (w478944.card + 1)) (insert l w478944) P'

def w642421 : Prop :=
  ∀ (c : ℕ) (K : w263970 c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (w523590 ι)) (g : w523590 ι) (Λ : Finset ι) (T : ℝ)
    (P : Finset (ι → ℝ)), K.ok S L → g ∈ W L ^ S → 1 ≤ T →
    (∀ p ∈ P, g p = 0 ∧ v463352 g Λ p ∧ ∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k) →
      (P.card : ℝ) ≤ w731930 (Λ.card + c + 9) S * T ^ (1 / (S : ℝ))

structure w772755 : Prop where
  alg : w655437
  exit : w196070
  w388209 : w655437 → w584708
  w052761 : w655437 → w196070 → w428756
  w202795 : w655437 → w584708 → w428756 → w763517
  lan : w879881
  step : w655437 → w196070 → w879881 → w710748
  w628094 : w655437 → w710748 → w394847
  det : w222084
  reg : w672629
  hyp : w655437 → w394847 → w222084 → w672629 → w001650
  w504053 : w655437 → w672629 → w001650 → w642421
  w361913 : w655437 → w763517 → w642421 → w008321

theorem w846923 (l : w772755) : w763517 ∧ w008321 ∧ w642421 :=
  have k := l.w202795 l.alg (l.w388209 l.alg) (l.w052761 l.alg l.exit)
  have c := l.w504053 l.alg l.reg (l.hyp l.alg (l.w628094 l.alg (l.step l.alg l.exit l.lan)) l.det l.reg)
  ⟨k, l.w361913 l.alg k c, c⟩

end

end w920401
