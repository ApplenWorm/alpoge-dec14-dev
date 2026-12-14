module

public import P.M90576
public import P.M77331
import P.M99573
import P.M27107

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] [Infinite K] {Λ : w143928 K} {M : w322504.{0} K}

namespace w775528
theorem w479404 (j : ℕ) (s : OnePoint K) (c : v174840 M) : ∃ F : w775528 Λ M →o M.Sub Unit, (∀ x, val (F x) = val x) ∧
    F ⊤ = ⊤ ∧ ∀ i 𝔟 h, F (gen Λ (j + i) 𝔟 h) = 𝔟.w467236 (w004295 (Λ.v485831 (j + i) s)) (c.smul (Λ.q ^ i)) :=
  (w904143.w944553 j s c).imp fun _ h => ⟨h.val, h.top, h.gen⟩
def w639134 (j : ℕ) (s : OnePoint K) (c : v174840 M) : w775528 Λ M →o M.Sub Unit := (w479404 j s c).choose
theorem w907956 (j : ℕ) (s : OnePoint K) (c : v174840 M) (x : w775528 Λ M) : val (w639134 j s c x) = val x :=
  (w479404 j s c).choose_spec.1 x
theorem w246610 (j : ℕ) (s : OnePoint K) (c : v174840 M) : w639134 j s c (⊤ : w775528 Λ M) = ⊤ :=
  (w479404 j s c).choose_spec.2.1
theorem w283177 (j : ℕ) (s : OnePoint K) (c : v174840 M) (i : ℕ) (𝔟 : w657597 M) (h : 𝔟.w015542) :
    w639134 j s c (gen Λ (j + i) 𝔟 h) = 𝔟.w467236 (w004295 (Λ.v485831 (j + i) s)) (c.smul (Λ.q ^ i)) :=
  (w479404 j s c).choose_spec.2.2 i 𝔟 h
private theorem w138163 (j : ℕ) (s : OnePoint K) (c : v174840 M) : w904143.w746866 j s c (w639134 (Λ := Λ) j s c) :=
  ⟨w907956 j s c, w283177 j s c⟩
end w775528

namespace w628217
def w467236 (ξ : w628217 Λ M) (j : ℕ) (s : OnePoint K) (c : v174840 M) : M.F :=
  w560912.v470658 (w775528.w639134 j s c) (w775528.w907956 j s c) (w775528.w246610 j s c) ξ
variable (ξ η : w628217 Λ M) (j : ℕ) (s : OnePoint K) (c : v174840 M)
theorem w393389 : (ξ.w467236 j s c).v008408 = ξ.v008408 := w560912.w311355 _ _ _ ξ
theorem w628347 : w225675 (ξ.w467236 j s c) = w225675 ξ := (w560912.w023146 _ _ _ ξ ξ).2
theorem w049548 : w530770 ξ η ≤ w530770 (ξ.w467236 j s c) (η.w467236 j s c) := (w560912.w023146 _ _ _ ξ η).1
theorem w316965 : dist (ξ.w467236 j s c) (η.w467236 j s c) ≤ dist ξ η := by
  simpa [w467236] using (w560912.w670827 _ (w775528.w907956 j s c) (w775528.w246610 j s c)).dist_le_mul ξ η
theorem w784212 (a : ℝ≥0) : w467236 (a • ξ) j s c = a • ξ.w467236 j s c := w560912.w903514 _ _ _ a ξ
theorem w946087 (y : M.F) : (w220534 Λ y).w467236 j s c = c.w954380.w392085 y :=
  w560912.ext (funext fun _ => (w775528.w138163 j s c).w220534 _)
theorem w112733 : w560912.w746031 c.z c.z' (ξ.w467236 j s c) := fun _ => (w775528.w138163 j s c).w990904 _
theorem w829192 (hz : c.z = 0) : ξ.w467236 j s c = ξ.v892529 s := w560912.ext (funext fun _ => (w775528.w138163 j s c).v665726 hz _)
theorem w964635 : ξ.w467236 (j + 1) s (c.smul Λ.q) = ξ.w467236 j s c :=
  w560912.ext (funext fun _ => (w775528.w138163 _ s _).v633342 (w775528.w138163 j s c).v639272 _)
theorem w535311 (c' : v174840 M) (m : ℤ) (hz : c'.z = c.z.v933416 m) (hz' : c'.z' = c.z'.v933416 (-m)) :
    ξ.w467236 j s c' = ξ.w467236 j s c :=
  w560912.ext (funext fun _ => (w775528.w138163 j s c').v633342 ((w775528.w138163 j s c).congr m hz hz') _)
theorem _root_.w357961.w904492.w569116.w821609 (b : w569116 M) :
    (b.w034975 Λ j).w467236 j s c = b.w467236 (w004295 (Λ.v485831 j s)) (by rw [w554659]; exact one_ne_zero) c :=
  w560912.ext (funext fun a => (w775528.w138163 j s c).w993953 (b.step a) (b.deg a))
theorem w624657 [DecidableEq K] (γ : GL (Fin 2) K) : (ξ.w091073 γ).w467236 j s c = ξ.w467236 j (γ • s) c :=
  w560912.ext (funext fun _ => (w775528.w138163 j _ c).w091073 γ (w775528.w138163 j s c) rfl _)
theorem w443395 {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) (c' : v174840 N)
    (hz : c'.z = w322504.w842033 φ hφ c.z) (hz' : c'.z' = w322504.w842033 φ hφ c.z') :
    (ξ.hom φ hφ).w467236 j s c' = w322504.w842033 φ hφ (ξ.w467236 j s c) :=
  w560912.ext (funext fun _ => (w775528.w138163 j s c).hom φ hφ (w775528.w138163 j s c') hz hz' _)
theorem w845308 (y : M.F) : v748064 s y ξ - v748064 s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    w530770 (c.w954380.w392085 y ⊞₂ (Λ.Q j)⁻¹ • c.z') (ξ.w467236 j s c) := (w775528.w138163 j s c).w253446 y ξ
theorem w822391 (c' : v174840 M) {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, v149832 A B (c.z.step a) ∧ v149832 A B (c.z'.step a) ∧ v149832 A B (c'.z.step a) ∧
      v149832 A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (a : ℝ) :
    w919496.v560712 ((ξ.w467236 j s c).step a) ((ξ.w467236 j s c').step a) ≤ 4 * w322504.w553964 B :=
  (w775528.w138163 j s c).w615554 (w775528.w138163 j s c') hAB hs he _
theorem w869116 {n n' : M.F} (hn : w560912.w880964 n n') (hξ : ∀ t, w560912.w746031 n n' (ξ.v892529 t))
    (hz : w560912.w746031 n n' c.z) (hz' : w560912.w746031 n n' c.z') : w560912.w746031 n n' (ξ.w467236 j s c) :=
  fun a => (w775528.w138163 j s c).w329587 hn hz hz' fun t => hξ t a
end w628217
end w904492
end w357961
