module

public import P.M09897
public import P.M23618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w830403
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M} {X G : v287062 a} {ε : ℝ} (Φ : v996760 X ε)

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem w869068 {i : ℕ} {z : M.F} (h : w316019 (G.f i) (G.h i) z ≤ 0) : G.w628572 i z :=
  (w646004 G i).w943628 (neg_nonpos.1 h)
theorem w582171 {g : w921064 p} {j : v954643 p} (hg : g.1 (e p 0) = j) : a.w392085 (w121142 p w383107 g) Φ.H₀ = Φ.H j := by
  rw [Φ.w985462 _ _ (v107074 0), hg]
theorem w473198 {z : M.F} (hz : ∀ g, a.w392085 (w121142 p w383107 g) z = z) {j : v954643 p} (hj : j ≠ 0) :
    w530770 (Φ.H j) z = w530770 Φ.H₀ z := by
  obtain ⟨g, hg⟩ := w484661 hj
  rw [← w582171 Φ hg, ← w909138 a (w121142 p w383107 g) Φ.H₀ z, hz]
theorem w944535 {j : v954643 p} (hj : j ≠ 0) : w225675 (Φ.H j) = w225675 Φ.H₀ := by
  obtain ⟨g, hg⟩ := w484661 hj
  rw [← w582171 Φ hg, w750800]
theorem w897099 {j : v954643 p} (hj : j ≠ 0) : w530770 (Φ.H j) Φ.b = w225675 Φ.b ^ 2 :=
  (w473198 Φ Φ.w881367 hj).trans (Φ.w800454.w434175 0)
theorem w855237 {z z' : M.F} (hz : ∀ g, a.w392085 (w121142 p w383107 g) z = z) (hz' : ∀ g, a.w392085 (w121142 p w383107 g) z' = z')
    (le : w530770 Φ.b z + w530770 Φ.b z' ≤ 0) (h : w530770 Φ.H₀ z + w530770 Φ.H₀ z' = 0) : w530770 Φ.b z = w530770 Φ.H₀ z := by
  have h₁ : w530770 Φ.H₀ z ≤ w530770 Φ.b z :=
    Φ.w800454.w609809 (Eventually.of_forall fun n => (w473198 Φ hz (v107074 n)).ge)
  have h₂ : w530770 Φ.H₀ z' ≤ w530770 Φ.b z' :=
    Φ.w800454.w609809 (Eventually.of_forall fun n => (w473198 Φ hz' (v107074 n)).ge)
  linarith
theorem w551979 : Φ.b.v463997 = Φ.H₀.v463997 := by
  have h : ∀ n, (Φ.H (e p n)).v463997 = Φ.H₀.v463997 := fun n => by
    obtain ⟨g, hg⟩ := w484661 (v107074 (p := p) n)
    rw [← w582171 Φ hg, w289779]
  have key : ∀ c : ℝ, c * Φ.H₀.v463997 ≤ c * Φ.b.v463997 := fun c => by
    rw [← w560912.w120078 c Φ.b, w044525]
    exact Φ.w800454.w609809 (Eventually.of_forall fun n => by rw [w044525, w560912.w120078, h n])
  linarith [key 1, key (-1)]

theorem w267773 (h : G.w628572 0 Φ.H₀) {j : v954643 p} (hj : j ≠ 0) : G.w628572 0 (Φ.H j) := by
  obtain ⟨g, hg⟩ := w484661 hj
  have := w471909 a (w121142 p w383107 g) h
  rwa [w746815, w898615, w582171 Φ hg] at this
theorem w651671 (h : G.w628572 0 Φ.H₀) : G.w628572 0 Φ.b :=
  Φ.w800454.w672785 (w651856 (w646004 G 0)) (Eventually.of_forall fun n => w267773 Φ h (v107074 n))
theorem w369939 (h : G.w628572 0 Φ.H₀) : w530770 Φ.b (G.f 0) = w530770 Φ.H₀ (G.f 0) :=
  w855237 Φ (w746815 G) (w898615 G) ((w646004 G 0).w572674 _) ((w646004 G 0).v477196 h)

section w518530
variable (h : G.w628572 2 Φ.H₀)
include h
theorem w080160 {j v : v954643 p} {ψ : w042895 p} (hj : j ≠ 0) (hψ : w736061 p ψ) (h0 : ψ j = 0) (w573381 : ψ v ≠ 0) :
    w560912.w746031 (G.F (w166090 w383107 v)) (G.H (w946462 w383107 ψ)) (Φ.H j) ∧ w530770 (Φ.H j) (G.H (w946462 w383107 ψ)) = w530770 Φ.H₀ (G.h 2) := by
  obtain ⟨g, hg₀, hg₁, hg₂⟩ := w414685 (v := (ψ v)⁻¹ • v) hj hψ h0 (by simp [w573381])
  have h₁ := w471909 a (w121142 p w383107 g) h
  have h₂ := w909138 a (w121142 p w383107 g) Φ.H₀ (G.h 2)
  rw [w884327 G g 1, hg₂, w582171 Φ hg₀] at h₁ h₂
  rw [w567197 G g 1, hg₁, w436029 G w573381] at h₁
  exact ⟨h₁, h₂⟩
theorem w784241 : w530770 Φ.H₀ (G.h 2) = 0 := by
  have key := fun i : ℕ => w080160 Φ h (v := e p (i + 1)) (v107074 0) (w689043 (i + 1)) (by simp)
    (by simp)
  simp only [w331788, w404810] at key
  exact w652843 G (w383107.trans w383107) (fun i => (key i).1) fun i => (key i).2
theorem w101820 {j v : v954643 p} {ψ : w042895 p} (hj : j ≠ 0) (hψ : w736061 p ψ) (h0 : ψ j = 0) (w573381 : ψ v ≠ 0) :
    w560912.w746031 (G.F (w166090 w383107 v)) (G.H (w946462 w383107 ψ)) (Φ.H j) ∧ w530770 (Φ.H j) (G.H (w946462 w383107 ψ)) = 0 :=
  (w080160 Φ h hj hψ h0 w573381).imp_right fun h₁ => h₁.trans (w784241 Φ h)
theorem w404898 {v : v954643 p} {ψ : w042895 p} (hψ : w736061 p ψ) (w573381 : ψ v ≠ 0) :
    w560912.w746031 (G.F (w166090 w383107 v)) (G.H (w946462 w383107 ψ)) Φ.b := by
  refine Φ.w800454.w672785 (w651856 (w793727 G hψ w573381)) ?_
  filter_upwards [hψ.2] with n hn
  exact (w101820 Φ h (v107074 n) hψ hn w573381).1
theorem w481646 (i : ℕ) : G.w628572 (i + 1) Φ.b := by
  simpa using w404898 Φ h (v := e p i) (w689043 i) (by simp)
theorem w240968 {v : v954643 p} {ψ : w042895 p} (hψ : w736061 p ψ) (w573381 : ψ v ≠ 0) :
    w530770 Φ.b (G.F (w166090 w383107 v)) = 0 ∧ w530770 Φ.b (G.H (w946462 w383107 ψ)) = 0 := by
  have move : ∀ {v : v954643 p} {ψ : w042895 p}, w736061 p ψ → ψ v ≠ 0 → w530770 Φ.b (G.H (w946462 w383107 ψ)) = w530770 Φ.b (G.h 1) :=
    fun {v ψ} hψ w573381 => by
      obtain ⟨g, -, hg⟩ := w631220 (v := (ψ v)⁻¹ • v) hψ (by simp [w573381])
      rw [← w909138 a (w121142 p w383107 g) Φ.b (G.h 1), Φ.w881367, w884327 G g 0, hg]
  have h₁ : w530770 Φ.b (G.h 1) = 0 := w652843 G w383107 (w481646 Φ h) fun i => by
    simpa using move (v := e p i) (w689043 i) (by simp)
  have h₂ := (w793727 G hψ w573381).w860340 (w404898 Φ h hψ w573381)
  rw [move hψ w573381, h₁] at h₂ ⊢
  exact ⟨neg_eq_zero.1 h₂.symm, rfl⟩
theorem w652624 (i : ℕ) : w530770 Φ.b (G.f (i + 1)) = 0 ∧ w530770 Φ.b (G.h (i + 1)) = 0 := by
  simpa using w240968 Φ h (v := e p i) (w689043 i) (by simp)
end w518530

end w357961.w080701.w830403
