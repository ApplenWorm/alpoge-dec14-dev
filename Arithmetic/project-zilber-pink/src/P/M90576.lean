module
public import P.M75561
import P.M31160
import P.M28212
import P.M36112

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

def v149832 (A B S : M.Sub Unit) : Prop := S = (S ⊓ A) ⊔ (S ⊓ B)

namespace w657597
set_option linter.unusedSectionVars false
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : w657597 M) (c : v174840 M)
include hg
theorem w304464 : w322504.w553964 (𝔟.w467236 g c) = 𝔟.v857391 := w122954.w304464 hg 𝔟 c
omit hg in
theorem w866856 {𝔟 w359321 : w657597 M} (h : 𝔟 ≤ w359321) : 𝔟.w467236 g c ≤ w359321.w467236 g c :=
  w122954.w866856 h g c
theorem w450087 (S : M.Sub Unit) : (const S).w467236 g c = c.w888118 Unit S :=
  w122954.w450087 hg c S
theorem w112733 : w560912.w911999 c.z c.z' (𝔟.w467236 g c) := w122954.w112733 𝔟 g c
theorem w380531 (j : ℕ) (hj : j ≤ 2 * c.R) :
    (𝔟.w467236 g c ⊓ c.z.step (c.R - j)) ⊔ c.z.step (c.R - j + 1) = 𝔟.v382616 g c.z c.R j := by
  have h := w122954.w380531 𝔟 g c ⟨j, by omega⟩
  simp only [w122954.v512875, Int.cast_sub, Int.cast_add, Int.cast_natCast,
    Int.cast_one] at h
  exact h
theorem w535311 {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (c' : v174840 M)
    (m : ℤ) (hz : c'.z = c.z.v933416 m) (hz' : c'.z' = c.z'.v933416 (-m)) :
    𝔟.w467236 g' c' = 𝔟.w467236 g c :=
  (w122954.w406379 hg hg' h 𝔟 c').trans (w122954.w832619 hz hz' hg 𝔟)
theorem w829192 (hz : c.z = 0) : 𝔟.w467236 g c = 𝔟.v892529 (w110438 g) :=
  w122954.w829192 hg 𝔟 hz
theorem w624657 (γ : GL (Fin 2) K) : (𝔟.w091073 γ).w467236 (g * γ) c = 𝔟.w467236 g c := by
  simp only [w657597.w467236, w657597.v382616, w847364]
theorem w443395 {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) (c' : v174840 N)
    (hz : c'.z = w322504.w842033 φ hφ c.z) (hz' : c'.z' = w322504.w842033 φ hφ c.z') :
    (𝔟.hom φ).w467236 g c' = φ.app Unit (𝔟.w467236 g c) :=
  w122954.w443395 φ hg 𝔟 c hφ c' hz hz'
omit hg in
theorem w586146 (Λ : w143928 K) (s : OnePoint K) :
    (𝔟.pull Λ).w467236 (w004295 s) (c.smul Λ.q) = 𝔟.w467236 (w004295 (Λ.up 1 s)) c :=
  w122954.w586146 𝔟 c Λ s
theorem w845308 (y : M.F) :
    𝔟.v748064 g y - 𝔟.v748064 g c.z ≤ w530770 (w560912.v777704 (𝔟.w467236 g c)) (c.w954380.w392085 y ⊞₂ c.z') :=
  w122954.w845308 hg 𝔟 c y
theorem w822391 (c' : v174840 M) {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, v149832 A B (c.z.step a) ∧ v149832 A B (c.z'.step a) ∧ v149832 A B (c'.z.step a) ∧
      v149832 A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    w919496.v560712 (𝔟.w467236 g c) (𝔟.w467236 g c') ≤ 4 * w322504.w553964 B := by
  refine w122954.w822391 hg 𝔟 c c' hAB (fun a S hS => ?_) he
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hs a
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl
  exacts [h₁, h₂, h₃, h₄]
end w657597

theorem w569116.w560443 (b : w569116 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : v174840 M) :
    w023178 fun a => (b.step a).w467236 g c :=
  b.w566989 (fun 𝔟 => 𝔟.w467236 g c) (fun _ _ h => w122954.w866856 h g c)
    ((w122954.w450087 hg c ⊤).trans (c.w601996 Unit))
    ((w122954.w450087 hg c ⊥).trans (c.w044499 Unit))
def w569116.w467236 (b : w569116 M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (c : v174840 M) : M.F :=
  (b.w560443 hg c).w392085
end w904492
end w357961
