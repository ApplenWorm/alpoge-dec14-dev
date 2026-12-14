module

public import P.M85615
public import P.M84116
import P.M08878
import P.M59913

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {B Z W V Z' W' V' A M P : Type} {X X' : V → Type}

namespace w889322

theorem w786106 [Fintype B] [DecidableEq B] [Fintype Z] (T : w889322 B Z W V X) (m ν : ℕ)
    (u : Fin m → B → (Fin ν → Z) → Fin ν → W) (θ : Fin m → B → (Fin ν → Z) → ℚ)
    (hθ : ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x : ∀ v, Fin (m * ν) → X v,
      (T.w857491 (m * ν)).v038025 u' θ' x =
        ∏ s, (T.w857491 ν).v038025 (u s) (θ s) fun v i => x v (finProdFinEquiv (s, i)) :=
  w918413.w786106 T m ν u θ hθ

end w889322

def v746049 (node : A → B) (pos : A → v297605) (b : B) : Set v297605 := pos '' {a | node a = b}

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)]
  [Fintype A] [DecidableEq A] [Fintype M] {G : ℝ}

namespace w838692
variable (ψ : w838692 P B G)

theorem v479103 (T : w889322 B Z W V X) (y : V → P) : 0 ≤ ψ.val T y :=
  w918413.v479103 ψ T y
theorem pow (T : w889322 B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.w857491 n) y = n * ψ.val T y :=
  w918413.pow ψ T y n
theorem w178956 (T : w889322 B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (w889322.w842520 B (T.v038025 u θ)) y ≤ ψ.val T y :=
  w918413.w178956 ψ T y u θ
theorem w957943 (hG : 0 < G) : ∃ F : v412880 P, ψ.w024565 F id id :=
  w918413.w957943 ψ hG
set_option linter.unusedVariables false in
theorem w818447 (hG : 0 < G) {T : w889322 B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (w801339 : B → Finset M) (hM : ∀ b, (w801339 b).Nonempty) :
    ψ.val (T.v829320 node w801339) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (w801339 b).card :=
  w918413.w818447 ψ h0 y node pos w801339 hM
theorem w922868 {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos :=
  w918413.w922868 ψ b pos f
theorem w563412 {F : v412880 P} (hF : ψ.w024565 F id id) (b : B) (pos : A → P) : F.g pos ≤ ψ.I b pos :=
  w918413.w563412 ψ hF b pos
theorem w053943 (hG : 0 < G) {F : v412880 P} (hF : ψ.w024565 F id id) [Nonempty A] (b : B)
    (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) :=
  w918413.w053943 ψ hG hF b pos q
set_option linter.unusedVariables false in
theorem w573331 (hG : 0 < G) {F : v412880 P} (hF : ψ.w024565 F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) :=
  w918413.w573331 ψ hF b pos pos'

theorem w645728 {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → w838692 P B G) :
    ∃ ψ : w838692 P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : w889322 B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) :=
  w918413.w645728 hG 𝒰 Ψ
end w838692

section ext
variable {Q P₀ : Type} (F : v412880 Q) (ι : P₀ → Q) (w736210 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g (ι ∘ y) ≤ G)
include w736210 hG

theorem w421789 [Nonempty V] {T : w889322 B Z W V X} (h0 : T ≠ 0) (y : V → P₀) (node : A → B)
    (pos : A → P₀)
    (s : ℝ) (r : B → ℝ) (h : ∀ n : ℕ, w952187 F (T.w857491 n) (ι ∘ y) node (ι ∘ pos) (n * s) r) :
    ∃ ψ : w838692 P₀ B G, ψ.w024565 F ι id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b :=
  w918413.w421789 w736210 (F := F.v663963 ι) hG h0 y node pos s r fun n M _ w801339 u θ w713276 => by
    rw [v412880.w772218, Sum.comp_elim]; exact h n M w801339 u θ w713276

theorem w758484 {J : Type} [Fintype J] (p₀ : P₀) {T : w889322 B Z W V X} (h0 : T ≠ 0)
    (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → w320931 y φ → w699384 y φ ((T.w857491 n).v038025 u θ) ≠ 0 →
      F.val (w156992 (w699384 y φ ((T.w857491 n).v038025 u θ)) fun v => ι ((y v).elim id fun _ => p₀)) ≤
        n * s) :
    ∃ ψ : w838692 (P₀ ⊕ J) B G, ψ.w024565 F ι Sum.inl ∧ ψ.val T y ≤ s :=
  w918413.w758484 w736210 (F := F.v663963 ι) hG p₀ h0 y s h
end ext

end w357961.v174784
