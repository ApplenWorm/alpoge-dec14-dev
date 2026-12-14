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

theorem w084924 {v : Fin k} {s : OnePoint K} (h : D.v957874 v (v749107 s) = 0) : ∃ c : K, D.g v 0 = c • w004295 s 0 := by
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨D.g v 0 1, funext fun j => ?_⟩
    fin_cases j
    · simpa [v999155.v957874, v749107, w004295] using h
    · simp [w004295]
  | coe a =>
    refine ⟨D.g v 0 0, funext fun j => ?_⟩
    fin_cases j
    · simp [w004295]
    · simpa [v999155.v957874, v749107, w004295, eq_neg_iff_add_eq_zero, add_comm] using h

theorem w535660 (hg : ∀ v, D.v957874 v (v749107 (nd v)) = 0) : Function.Injective nd := fun v w e => by
  by_contra ne
  obtain ⟨c, hc⟩ := w084924 D (hg v)
  obtain ⟨c', hc'⟩ := w084924 D (hg w)
  refine D.w560302 ne ?_
  rw [hc, hc', e]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem w461347 (s : OnePoint K) (a : Fin 2) : w004295 (Λ.up 1 s) 0 a = Λ.φ (w004295 s 0 a) := by
  induction s using OnePoint.rec <;> fin_cases a <;> simp [w004295, w143928.up]

def w215214 (inj : Function.Injective nd) (f : ℕ) : v999155 M k :=
  w480057 ((w594712 Λ f).comp inj) (fun v => Λ.Q f • D.z v) (fun v => Λ.q ^ f * D.R v)
    fun v => (D.int v).smul (Λ.q ^ f)

variable [Infinite K] (inj : Function.Injective nd) (hg : ∀ v, D.v957874 v (v749107 (nd v)) = 0)

include hg in
theorem w816994 (f : ℕ) (s : OnePoint K) :
    (w215214 D Λ inj f).v565840.v892529 (v749107 (Λ.v485831 f s)) = Λ.Q f • D.v565840.v892529 (v749107 s) := by
  induction f with
  | zero =>
    have := w519466 (w215214 D Λ inj 0) D (Function.Embedding.refl _) 0
      (fun v => by simpa [w215214, w480057] using w084924 D (hg v))
      (fun v => by simp [w215214, w480057, w639906]) (fun w hw => absurd ⟨w, rfl⟩ hw) (v749107 s) 1 one_ne_zero
    simpa [w639906] using this.symm
  | succ f ih =>
    rw [w248917 Λ (w215214 D Λ inj f) (w215214 D Λ inj (f + 1))
      (fun v a => (congrArg (w004295 · 0 a) (Λ.w887152 f (nd v)).symm).trans (w461347 Λ _ a))
      (fun v => (congrArg (· • D.z v) (w920938 Λ f)).trans (mul_smul _ _ _)) _ (w420380 _),
      ← Λ.w919103, Λ.w887152, ih, w920938, mul_smul]

include hg in
theorem w107585 (f : ℕ) : (w215214 D Λ inj f).v565840.w034975 Λ f = Λ.Q f • D.v565840.w034975 Λ 0 :=
  w628217.w028829 _ _ fun s => by
    rw [w569116.w209835, w816994 D Λ inj hg, w628217.w407761, w569116.w209835, Λ.v833934]

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F} (hN : v409689 N nd) (hz : ∀ v, D.z v = z (nd v))
include hN hz

theorem w375383 (f : ℕ) (c : w569116 M) : w208090 Λ N z f c = (w215214 D Λ hN.inj f).w943908 c / Λ.Q f := by
  rw [w208090, hN.v017624, v999155.w943908, sub_div, Finset.sum_div]
  refine congrArg (· - _) (Finset.sum_congr rfl fun v _ => ?_)
  rw [w569116.w221622, ← hz, ← c.w588048 ((w215214 D Λ hN.inj f).det v) ((w215214 D Λ hN.inj f).int v)]
  rfl

include hg

theorem w581806 (f : ℕ) (c : w569116 M) : w208090 Λ N z f c ≤ w530770 (c.w034975 Λ f) (D.v565840.w034975 Λ 0) := by
  rw [w375383 D Λ hN hz, div_le_iff₀' (NNReal.coe_pos.2 (Λ.w955518 f)), ← w659468,
    ← w107585 D Λ hN.inj hg, w569116.w034041]
  exact v999155.w242273 _ c

theorem w655702 {ξ : w628217 Λ M} (h : ξ.w106031) : w628217.w943908 N z ξ ≤ w530770 ξ (D.v565840.w034975 Λ 0) := by
  obtain ⟨f, c, low, lim, w800715, le⟩ := w082419 N z h
  exact le_of_tendsto_of_tendsto' w800715 ((w491093.tendsto (ξ, _)).comp (lim.prodMk_nhds tendsto_const_nhds))
    fun n => (le n).trans (w581806 D Λ hg hN hz _ _)

theorem w491445 : w225675 (D.v565840.w034975 Λ 0) ^ 2 ≤ w628217.w943908 N z (D.v565840.w034975 Λ 0) := by
  have e : D.v565840.w034975 Λ 0 = (w215214 D Λ hN.inj 0).v565840.w034975 Λ 0 := by
    rw [w107585 D Λ hN.inj hg, w639906, one_smul]
  rw [e, ← w206583, w569116.w034041, ← v999155.w264937]
  simpa [w375383 D Λ hN hz, w639906] using w067192 (Λ := Λ) N z 0 (w215214 D Λ hN.inj 0).v565840

end w398523
end w904492
end w357961
