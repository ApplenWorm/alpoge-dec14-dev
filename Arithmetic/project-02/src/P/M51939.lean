import P.M79422
import P.M94682
import P.M64888
import P.M89388
import P.M91915

noncomputable section

set_option linter.unusedVariables false

namespace w439130.w618655

open Module w902588 IntermediateField w848704 w893729 w893729.v999155 w893729.v234420
open w893729.v425721 (w085440 v887172 w955998)
open scoped Classical

structure w013036 : Prop where
  defs : w081967
  w780666 : w285275
  w900921 : w975250
  w668302 : w300994
  form : w050295
  w284285 : w711927
  w455305 : w975403
  fn : w123192
  pl : w001901
  cur : w397908
  alg : w983855
  mon : w080159
  trop : w690320
  height : w573153
  clear : v462320
  transfer : v518328

structure v119115 : Prop where
  w537204 : w032377
  w265628 : w845019
  val : Val.v602443
  place : v010040.w110534
  term : v425721.v602443
  w946033 : v234420.v602443

instance : v074912 v088177 := ⟨fun S => S.g + S.n₀ + S.n₁ + S.A + S.m + S.s + S.r + S.M + S.M' + S.M₁ + S.L + S.L' + S.L₁⟩

section
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def v827334 {n : ℕ} (a : Fin (n + 1) × Fin (n + 1) → k) (z : Fin 2 → K) : Prop :=
  a ≠ 0 ∧ ∑ t, a t • (z 0 ^ (t.1 : ℕ) * z 1 ^ (t.2 : ℕ)) = 0

def w850173 (N : ℕ) (X : Frame k K) {s : ℕ} (b : Fin s → k) : Prop :=
  ∀ i, (∃ n ≤ N, b i = (n : ℕ)) ∨ ∃ y : w877358 k K, y.v494659 0 X.x ∧ X.K y ≠ 0 ∧ y.val X.x = b i

end

abbrev w710469 (g n₀ n₁ : ℕ) : Type := Σ w : v673867 n₀ n₁, Fin (dim g w)

structure w544233 (Γ : w289150) (C : ∀ π, Γ.X π → w523303) (X : ∀ π x, Frame ℂ (C π x).K) (s : Γ.P → ℕ)
    (b : ∀ π, Γ.X π → Fin (s π) → ℂ) : Prop where
  cur : w628217 Γ C
  x : w490344 Γ C fun π x => (X π x).x
  card : w733139 s
  w715738 : w431947 Γ (fun π => Fin (s π)) b

structure w243578 : Prop where
  model {Γ : w289150} {C} {n : Γ.P → ℕ} {a} : w628217 Γ C → w733139 n → w431947 Γ (fun π => Fin (n π + 1) × Fin (n π + 1)) a →
    v282432 Γ fun π x => v827334 (a π x) (C π x).z
  branch {Γ C X s b} : w544233 Γ C X s b → v282432 Γ fun π x => v782116 (X π x) (b π x)
  exact {Γ : w289150} {C X s b} {N : Γ.P → ℕ} : w544233 Γ C X s b → w733139 N → v282432 Γ fun π x => w850173 (N π) (X π x) (b π x)
  w623496 {Γ : w289150} {C X s b} {L M : Γ.P → ℕ} {Q} : w544233 Γ C X s b → w733139 L → w733139 M →
    w960550 Γ C (fun π => Fin (M π)) Q → v282432 Γ fun π x => Set.range (Q π x) = w623496 (X π x) (b π x) (L π)
  w253013 {Γ : w289150} {C X s b} {w L : Γ.P → ℕ} : w544233 Γ C X s b → w733139 L →
    v282432 Γ fun π x => w514595 (X π x) (s π) (w π) (L π)
  basis {Γ : w289150} {C X s b} {w r : Γ.P → ℕ} {f} : w544233 Γ C X s b → w733139 w → w733139 r →
    w765830 Γ C (fun π => Fin (r π)) f → v282432 Γ fun π x => v359387 (X π x) (w π) (f π x)
  pair {Γ : w289150} {C X s b u φ} : w544233 Γ C X s b → w431947 Γ (fun π => Fin (s π)) u → w490344 Γ C φ →
    (∀ π x, v782116 (X π x) (b π x) ∧ φ π x ∈ (X π x).R 2 0) → w537421 Γ fun π x => v908891 (X π x) (b π x) (u π x) (φ π x)
  fixed {Γ : w289150} {C X s b} {g n₀ n₁ N : Γ.P → ℕ} {e : ∀ π x w, Fin (dim (g π) w) → (C π x).K} :
    w544233 Γ C X s b → w733139 g → w733139 n₀ → w733139 n₁ → w733139 N →
    (w765830 Γ C (fun π => w710469 (g π) (n₀ π) (n₁ π)) fun π x j => e π x j.1 j.2) →
      v282432 Γ fun π x => v414455 (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z (X π x) (b π x) (e π x)
  w862677 {Γ : w289150} {C} {s g n₀ n₁ N : Γ.P → ℕ} {b : ∀ π, Γ.X π → Fin (s π) → ℂ}
    {R : ∀ π x, Frame ℂ (C π x).K → (w710469 (g π) (n₀ π) (n₁ π) → (C π x).K) → Prop} : w628217 Γ C → w733139 s →
    w431947 Γ (fun π => Fin (s π)) b → w733139 g → w733139 n₀ → w733139 n₁ → w733139 N → (∀ (Γ' : w289150) (ρ : Hom Γ' Γ)
      (X : ∀ π x, Frame ℂ (ρ.v539520 C π x).K) (e : ∀ π x w, Fin (dim (g (ρ.par π)) w) → (ρ.v539520 C π x).K),
      (w490344 Γ' (ρ.v539520 C) fun π x => (X π x).x) → (w765830 Γ' (ρ.v539520 C)
        (fun π => w710469 (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π))) fun π x j => e π x j.1 j.2) →
      (∀ π x, v414455 (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π)) (N (ρ.par π)) (N (ρ.par π)) (ρ.v539520 C π x).z (X π x)
        (b _ (ρ.pt x)) (e π x)) → v282432 Γ' fun π x => R _ (ρ.pt x) (X π x) fun j => e π x j.1 j.2) →
      v282432 Γ fun π x => ∃ X e, v414455 (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z X (b π x) e ∧
        R π x X fun j => e j.1 j.2
  w277042 {Γ : w289150} {s r n' a : Γ.P → ℕ} {b} {u : ∀ π, Γ.X π → Fin (r π) → Fin (s π) → ℂ}
    (p : ∀ π, Fin (n' π) → MvPolynomial (Fin (s π)) ℤ) : w733139 s → w733139 r → w733139 n' → w733139 a →
    (∀ π j, w467944 (p π j) ≤ a π) → w431947 Γ (fun π => Fin (s π)) b →
    (w431947 Γ (fun π => Fin (r π) × Fin (s π)) fun π x j => u π x j.1 j.2) → v282432 Γ fun π x => w673959 (p π) (b π x) (u π x)

def v722125 : Prop := w843312 fun k K _ _ _ => ∀ (z : Fin 2 → K) (g n₀ n₁ N s : ℕ),
  {X : Frame k K | ∃ (j : Fin 2) (l l' : ℕ), X.x = l' + (z j - l)⁻¹}.Countable ∧ ∀ X : Frame k K,
    {b : Fin s → k | w850173 N X b}.Countable ∧ ∀ b : Fin s → k, {f : w710469 g n₀ n₁ → K |
      ∃ e, v414455 g n₀ n₁ N N z X b e ∧ f = fun j => e j.1 j.2}.Countable

def w982969 : Prop := ∃ c : ℕ × ℕ × ℕ → ℕ, w733139 c ∧ ∀ (K : Type) [Field K] [Algebra w687479 K] [w030724 w687479 K]
  (z : Fin 2 → K) (G : MvPolynomial (Fin 2) w687479) (g n n₀ n₁ N : ℕ), w285463.w486150 n z G → w236986 w687479 K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → c (n, n₀, n₁) ≤ N → ∃ (X : Frame w687479 K) (s : ℕ) (b : Fin s → w687479)
    (e : ∀ w, Fin (dim g w) → K), w850173 N X b ∧ v414455 g n₀ n₁ N N z X b e

def w862621 : Prop := Val.w501129 fun k K _ _ _ X s b => ∀ L, ∃ M ≤ s * s * (L + 1) * v957260 X,
  ∃ Q : Fin M → w877358 k K, Set.range Q = w623496 X b L

def Lift : Prop := ∀ (K : Type) [Field K] [Algebra w687479 K] [w030724 w687479 K] (z : Fin 2 → K) (X : Frame w687479 K),
  adjoin w687479 (Set.range z) = ⊤ → ∃ (σ : w687479 →+* ℂ) (C : w523303) (j : K →+* C.K) (X' : Frame ℂ C.K)
    (sp : w877358 w687479 K → w877358 ℂ C.K), C.z = j ∘ z ∧ X'.x = j X.x ∧
    w977758 (pure () : Ultrafilter Unit) (F := fun _ => C.K) (fun _ => σ) (fun _ => j) ∧
    w238469 (pure () : Ultrafilter Unit) (F := fun _ => C.K) (fun _ => σ) (fun _ => j) (fun _ => sp) ∧
    (∀ (n : ℕ) (a : Fin (n + 1) × Fin (n + 1) → w687479), v827334 a z → v827334 (σ ∘ a) C.z ∧ C.w943908 (2 * n)) ∧
    ∀ (N s : ℕ) (b : Fin s → w687479), w850173 N X b → w850173 N X' (σ ∘ b)

def w450891 : Prop := ∀ (P : Type) [v074912 P] (V J : P → Type) (r : P → ℕ)
  (A : ∀ π (τ : v359570 (V π)), Matrix (Fin (r π)) (J π) τ.k) (ω : ∀ π, v359570 (V π) → J π → ℝ), w733139 r → w133511 J →
  (w551632 (fun π => Fin (r π) × J π) fun _ _ ρ j => w851393 (fun π => V (ρ π)) fun π τ => A (ρ π) τ (j π).1 (j π).2) →
  (w551632 J fun _ _ ρ j => v174850 (fun π => V (ρ π)) fun π τ => ω (ρ π) τ (j π)) →
    (v174850 V fun π τ => w085440 τ.v (A π τ) (ω π τ)) ∧ (v174850 V fun π τ => v887172 τ.v (A π τ) (ω π τ)) ∧
      ∀ p : ∀ π (τ : v359570 (V π)), Fin (r π) → τ.k, w577411 V (fun π => Fin (r π)) p →
        v174850 V fun π τ => w955998 τ.v (A π τ) (ω π τ) (p π τ)

def w256873 : Prop := ∀ (P : Type) [v074912 P] (V : P → Type) (s M w : P → ℕ) (b : ∀ π, Fin (s π) → V π)
  (ξ : ∀ π, Fin (M π) → V π) (j : ∀ π, Fin (M π)), w733139 s → w733139 w →
    v174850 V fun π τ => wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) (w π) (j π)

def w020773 : Prop := ∀ (P : Type) [v074912 P] (V : P → Type) (S : P → v088177) (z : ∀ π, v037641 (V π) (S π)) (J : P → ℕ),
  w733139 S → w733139 J → w540363 V fun π τ => ((z π).map τ.φ).w768158 (J π) τ.v

def w966721 : Prop := ∀ (P : Type) [v074912 P] (V : P → Type) (g s M : P → ℕ)
  (z : ∀ π, w135607.v193216.w189047 (V π) (g π) (s π) (M π)), w733139 g → w733139 s → w733139 M →
    (w540363 V fun π τ => ((z π).map τ.φ).w273849 τ.v) ∧ (w540363 V fun π τ => ((z π).map τ.φ).w468718 τ.v) ∧
      w540363 V fun π τ => ((z π).map τ.φ).v498322 τ.v

def w698761 : Prop := v119115 → w013036 → w243578
def w008567 : Prop := v119115 → w013036 → v722125
def w627205 : Prop := v119115 → w013036 → w243578 → Lift → w982969
def w044327 : Prop := v119115 → w013036 → w862621
def w506178 : Prop := v119115 → Lift
def w670420 : Prop := w983855 → w080159 → w450891 ∧ w256873
def w360975 : Prop := w983855 → w080159 → w690320 → w450891 → w256873 → w020773
def w419465 : Prop := w983855 → w080159 → w690320 → w450891 → w256873 → w966721
def w070198 : Prop := v119115 → w013036 → w243578 → v722125 → w982969 → w862621 → Lift → w450891 → w256873 → v999155.w079368
def w713101 : Prop := v119115 → w013036 → w350093 → w273711 → w243578 → v722125 → w862621 → Lift → w020773 →
  v999155.w386538.w752228
def w803676 : Prop := v119115 → w013036 → w671344 → w135607.w791292 → w135607.w208598 → w135607.v185394 → w243578 → v722125 → w862621 → Lift →
  w966721 → v999155.w079368 → w135607.w111760

end w439130.w618655
