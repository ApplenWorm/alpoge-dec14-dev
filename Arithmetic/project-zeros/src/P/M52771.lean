module
public import P.M74204

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
namespace w398523
variable {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ} (D : v999155 M k) (Λ : w143928 K)
variable {nd : Fin k → OnePoint K}

theorem w084924 {v : Fin k} {s : OnePoint K} (h : D.v957874 v (v749107 s) = 0) : ∃ c : K, D.g v 0 = c • w004295 s 0 :=
  by
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨D.g v 0 1, funext fun i => ?_⟩
    simp [v999155.v957874, v749107] at h
    fin_cases i <;> simp [w004295, h]
  | coe a =>
    refine ⟨D.g v 0 0, funext fun i => ?_⟩
    simp [v999155.v957874, v749107] at h
    fin_cases i <;> simp [w004295]
    linear_combination h

theorem w535660 (hg : ∀ v, D.v957874 v (v749107 (nd v)) = 0) : Function.Injective nd := by
  intro v w hvw
  by_contra w713276
  obtain ⟨c, hc⟩ := w084924 D (hg v)
  obtain ⟨c', hc'⟩ := w084924 D (hg w)
  apply D.w560302 w713276
  rw [hc, hc', hvw]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem w461347 (s : OnePoint K) (a : Fin 2) : w004295 (Λ.up 1 s) 0 a = Λ.φ (w004295 s 0 a) := by
  induction s using OnePoint.rec <;> fin_cases a <;> simp [w143928.up, w004295]

def w215214 (inj : Function.Injective nd) (f : ℕ) : v999155 M k :=
  w480057 ((w594712 Λ f).comp inj) (fun v => Λ.Q f • D.z v) (fun v => Λ.q ^ f * D.R v)
    fun v => (D.int v).smul (Λ.q ^ f)

variable [Infinite K] (inj : Function.Injective nd) (hg : ∀ v, D.v957874 v (v749107 (nd v)) = 0)

include hg in
theorem w816994 (f : ℕ) (s : OnePoint K) :
    (w215214 D Λ inj f).v565840.v892529 (v749107 (Λ.v485831 f s)) = Λ.Q f • D.v565840.v892529 (v749107 s) := by
  induction f generalizing s with
  | zero =>
    have e := w519466 (w215214 D Λ inj 0) D (Function.Embedding.refl _) 0
      (fun v => by simpa [w215214, w480057] using w084924 D (hg v))
      (fun v => by simp [w215214, w480057, w639906]) (fun w hw => (hw ⟨w, rfl⟩).elim) (v749107 s) 1 one_ne_zero
    simp only [one_smul, Pi.zero_apply, Finset.sum_const_zero, Int.cast_zero, w560912.w352774] at e
    simp [e, w639906]
  | succ f ih =>
    rw [w248917 Λ (w215214 D Λ inj f) (w215214 D Λ inj (f + 1))
      (fun v a => by simp [w215214, w480057, ← w461347, w143928.w887152])
      (fun v => by simp [w215214, w480057, w920938, mul_smul]) _ (w420380 _),
      ← w143928.w919103, w143928.w887152, ih, w920938, mul_smul]

include hg in
theorem w107585 (f : ℕ) : (w215214 D Λ inj f).v565840.w034975 Λ f = Λ.Q f • D.v565840.w034975 Λ 0 :=
  w628217.w028829 _ _ fun s => by
  rw [w569116.w209835, w816994 D Λ inj hg, w628217.w407761, w569116.w209835, w143928.v833934]

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F} (hN : v409689 N nd) (hz : ∀ v, D.z v = z (nd v))
include hN hz

theorem w375383 (f : ℕ) (c : w569116 M) : w208090 Λ N z f c = (w215214 D Λ hN.inj f).w943908 c / Λ.Q f := by
  rw [w208090, v999155.w943908, hN.v017624, sub_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [w569116.w221622, ← hz]
  congr 1
  exact w569116.w588048 ((w215214 D Λ hN.inj f).det v) c ((w215214 D Λ hN.inj f).int v)

include hg

theorem w581806 (f : ℕ) (c : w569116 M) : w208090 Λ N z f c ≤ w530770 (c.w034975 Λ f) (D.v565840.w034975 Λ 0) := by
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.w955518 f
  rw [w375383 D Λ hN hz, div_le_iff₀ hQ]
  calc _ ≤ c.w545985 (w215214 D Λ hN.inj f).v565840 := v999155.w242273 _ c
    _ = _ := by
      rw [← w569116.w034041 c _ f (Λ := Λ), w107585 D Λ hN.inj hg, w659468, mul_comm]

theorem w655702 {ξ : w628217 Λ M} (h : ξ.w106031) : w628217.w943908 N z ξ ≤ w530770 ξ (D.v565840.w034975 Λ 0) := by
  obtain ⟨f, c, low, hc, w800715, hle⟩ := w082419 N z h
  have hcont : Continuous fun x : w628217 Λ M => w530770 x (D.v565840.w034975 Λ 0) :=
    w491093.comp (continuous_id.prodMk continuous_const)
  exact le_of_tendsto_of_tendsto' w800715 ((hcont.tendsto ξ).comp hc)
    fun n => (hle n).trans (w581806 D Λ hg hN hz _ _)

theorem w491445 : w225675 (D.v565840.w034975 Λ 0) ^ 2 ≤ w628217.w943908 N z (D.v565840.w034975 Λ 0) := by
  have h0 := w107585 D Λ hN.inj hg 0
  rw [w639906, one_smul] at h0
  have e := w067192 N z 0 (w215214 D Λ hN.inj 0).v565840 (Λ := Λ)
  rw [w375383 D Λ hN hz, w639906, NNReal.coe_one, div_one, v999155.w264937,
    ← w569116.w034041 _ _ 0 (Λ := Λ), h0, w206583] at e
  exact e

end w398523
end w904492
end w357961
