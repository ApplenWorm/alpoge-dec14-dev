import Mathlib
import P.M34023
import P.M55798
import P.M73298
import P.M29894
import P.M11879

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w510821.B

open Filter Topology MvPolynomial
open w211692.Z (w964983 w091487)

noncomputable section

def w563421 (f : w964983) (s : w091487) : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (f : w091487 → ℂ) s / 12

def w700302 {n : ℕ} (z : Fin n → w964983) (o : Option (Fin n)) (s : w091487) : ℂ :=
  o.elim ((s : ℝ) : ℂ) fun b => w563421 (z b) s

theorem w330723 {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : 0 < M.det) {w : ℂ} (hw : 0 < w.im) :
    (M 1 0 : ℂ) * w + M 1 1 ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  simp at h1
  rcases h1 with h1 | h1
  · rw [h1] at h
    simp at h
    rw [Matrix.det_fin_two, h, h1] at hM
    simp at hM
  · exact hw.ne' h1

theorem w164030 {N : ℕ} {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im)
    (h : w099071.w528275 N (w211692.w478872 a) (w211692.w478872 b)) : ∃ M : Matrix (Fin 2) (Fin 2) ℤ, w099071.w626052 M b a := by
  have hN := w099071.J.w451247.w743800 h
  obtain ⟨τ, τ', hτ', h1, h2⟩ := h
  obtain ⟨α, hα⟩ := w099071.J.w851056 τ ⟨a, ha⟩ (h1.symm.trans (dif_pos ha))
  obtain ⟨β, hβ⟩ := w099071.J.w851056 τ' ⟨b, hb⟩ (h2.symm.trans (dif_pos hb))
  have m1 : w099071.w626052 ((β⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) b τ' := by
    have := w099071.J.w451247.w471481 β τ'
    rwa [← hβ] at this
  have w066881 : w099071.w626052 (w211692.Z.w968616.w902532 (w099071.J.v201174 N)) τ' τ :=
    w211692.Z.w968616.w119120 (by rw [hτ']; exact w099071.J.w451247.w409873 N hN τ)
  have w894543 : w099071.w626052 (α : Matrix (Fin 2) (Fin 2) ℤ) τ a := by
    have := w099071.J.w451247.w160003 α τ
    rwa [← hα] at this
  exact ⟨_, w099071.J.w451247.w343321 (w099071.J.w451247.w343321 m1 w066881) w894543⟩

theorem w678167 {N : ℕ} (z w : w964983) (hz : ∀ s, 0 < ((z : w091487 → ℂ) s).im) (hw : ∀ s, 0 < ((w : w091487 → ℂ) s).im)
    (h : ∀ s, w099071.w528275 N (w211692.w478872 ((z : w091487 → ℂ) s)) (w211692.w478872 ((w : w091487 → ℂ) s))) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ, ∀ s, w099071.w626052 M ((w : w091487 → ℂ) s) ((z : w091487 → ℂ) s) := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  obtain ⟨M, -, hM⟩ := w211692.Z.w968616.w913018 w211692.Z.w968616.w365402
    (Set.countable_univ (α := Matrix (Fin 2) (Fin 2) ℤ))
    (fun M => {s | w099071.w626052 M ((w : w091487 → ℂ) s) ((z : w091487 → ℂ) s)}) (fun s _ => by
      obtain ⟨M, hM⟩ := w164030 (hz s) (hw s) (h s)
      exact Set.mem_biUnion (Set.mem_univ M) hM)
  exact ⟨M, w211692.Z.w968616.w957685 w211692.Z.w878467.w313742 w.2 z.2 M _ hM fun s hs => hs⟩

theorem w842236 (hΦ : w364640) {n : ℕ} (k : IntermediateField ℚ ℂ) (i a : Fin n) (N : ℕ) (hN : 0 < N) :
    ∃ G : MvPolynomial (Fin n) k, ∀ y : Fin n → ℂ, aeval y G = 0 ↔ w099071.w528275 N (y i) (y a) := by
  obtain ⟨Φ, -, w763155⟩ := hΦ N hN
  refine ⟨rename ![i, a] (Φ.map (algebraMap ℚ k)), fun y => ?_⟩
  have e : y ∘ ![i, a] = ![y i, y a] := by funext j; fin_cases j <;> rfl
  rw [aeval_rename, MvPolynomial.aeval_map_algebraMap, e, w763155]

theorem w582961 (hΦ : w364640) {n : ℕ} (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n))
    (hP : v010796 k x J T1 I) :
    ∃ z : Fin n → w964983, (∀ i s, 0 < ((z i : w091487 → ℂ) s).im) ∧
      (∀ i, (fun s => w211692.w478872 ((z i : w091487 → ℂ) s)) ∈ w964983) ∧
      (∀ G : MvPolynomial (Fin n) k,
        (∀ s, aeval (fun i => w211692.w478872 ((z i : w091487 → ℂ) s)) G = 0) ↔ aeval x G = 0) ∧
      (∀ i, (∃ c, ∀ s, (z i : w091487 → ℂ) s = c) ↔ i ∈ J) ∧
      ∀ i, i ∉ J → ∃ (o : Option (Fin n)) (c0 c1 c2 w915672 : ℂ), (∀ b, o = some b → b ∈ T1 \ I) ∧
        ∀ s, c2 * w700302 z o s + w915672 ≠ 0 ∧ w563421 (z i) s * (c2 * w700302 z o s + w915672) = c0 * w700302 z o s + c1 := by
  obtain ⟨z, w588651, hj, hrel, w718637, hcst⟩ := w855285 k x J T1 I hP
  refine ⟨z, w588651, hj, hrel, hcst, fun i hi => ?_⟩
  obtain ⟨a, w404379, N, hN⟩ := hP.w562150 i hi
  obtain ⟨G, hG⟩ := w842236 hΦ k i a N (w099071.J.w451247.w743800 hN)
  obtain ⟨M, hM⟩ := w678167 (z i) (z a) (w588651 i) (w588651 a) fun s => (hG _).1 ((hrel G).2 ((hG x).2 hN) s)
  have hd : ∀ s, (M 1 0 : ℂ) * (z a : w091487 → ℂ) s + M 1 1 ≠ 0 := fun s => w330723 (hM s).1 (w588651 a s)
  by_cases haI : a ∈ I
  · obtain ⟨u, v, huv⟩ := w718637 a haI
    refine ⟨none, 2 * Real.pi * Complex.I / 12 * M 0 0 * v, 2 * Real.pi * Complex.I / 12 * (M 0 0 * u + M 0 1),
      M 1 0 * v, M 1 0 * u + M 1 1, fun b hb => absurd hb (by simp), fun s => ?_⟩
    have e : (M 1 0 : ℂ) * v * w700302 z none s + (M 1 0 * u + M 1 1) = M 1 0 * (z a : w091487 → ℂ) s + M 1 1 := by
      rw [huv]; simp only [w700302, Option.elim_none]; ring
    refine ⟨by rw [e]; exact hd s, ?_⟩
    rw [e]
    have h2 := (hM s).2
    simp only [w700302, Option.elim_none, w563421]
    rw [huv] at h2 ⊢
    linear_combination (-(2 * (Real.pi : ℂ) * Complex.I / 12)) * h2
  · have hκ : (2 * (Real.pi : ℂ) * Complex.I / 12) ≠ 0 := by simp [Real.pi_ne_zero]
    refine ⟨some a, M 0 0, 2 * Real.pi * Complex.I / 12 * M 0 1, M 1 0 / (2 * Real.pi * Complex.I / 12), M 1 1,
      fun b hb => by cases hb; exact Finset.mem_sdiff.2 ⟨w404379, haI⟩, fun s => ?_⟩
    have e : (M 1 0 : ℂ) / (2 * Real.pi * Complex.I / 12) * w700302 z (some a) s + M 1 1 =
        M 1 0 * (z a : w091487 → ℂ) s + M 1 1 := by
      simp only [w700302, Option.elim_some, w563421]
      rw [show 2 * (Real.pi : ℂ) * Complex.I * (z a : w091487 → ℂ) s / 12 =
        2 * Real.pi * Complex.I / 12 * (z a : w091487 → ℂ) s by ring, ← mul_assoc, div_mul_cancel₀ _ hκ]
    refine ⟨by rw [e]; exact hd s, ?_⟩
    rw [e]
    have h2 := (hM s).2
    simp only [w700302, Option.elim_some, w563421]
    linear_combination (-(2 * (Real.pi : ℂ) * Complex.I / 12)) * h2

end

end w510821.B
