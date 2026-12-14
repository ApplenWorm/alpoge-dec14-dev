module

public import P.M90874
public import P.M53687

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w502244.w767491.w788166

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.v307400

theorem w637316 {L : Type*} [w694147 L] {y : w560912 L} {r R : ℝ} (hy : w032032 y r) (t : ℝ≥0)
    (hR : (t : ℝ) * r ≤ R) : (t • y).v804745 R := by
  have hw : y.v804745 r := by
    refine ⟨fun a ha => ?_, hy.2⟩
    exact top_unique (hy.1 ▸ y.anti ha)
  have hs := hw.smul t
  refine ⟨fun a ha => hs.low a (le_trans ha (neg_le_neg hR)), fun a ha => hs.high a (lt_of_le_of_lt hR ha)⟩

theorem w390172 {K : Type} [Field K] {M : w322504.{0} K} (hM : v296260 (M.Sub Unit) = 1)
    {x v : M.F} {R : ℕ} (w573381 : v.v804745 (R : ℝ)) {ε : ℝ} (hxv : dist x v ≤ ε) :
    dist (w904492.w381057 R x) x ≤ 1 + 2 * ε := by
  have hc : w560912.v311397 (R : ℝ≥0) v = v := w560912.v804745.w630759 (R := (R : ℝ≥0)) (by simpa using w573381)
  have hlip : dist (w560912.v311397 (R : ℝ≥0) x) v ≤ dist x v := by
    have := (w560912.w743507 (L := M.Sub Unit) (R : ℝ≥0)).dist_le_mul x v
    rw [hc, NNReal.coe_one, one_mul] at this
    exact this
  have w764905 : dist (w560912.v311397 (R : ℝ≥0) x) (w904492.w381057 R x) ≤ 1 := by
    have := w560912.w756577 (L := M.Sub Unit) (θ := 0) one_pos (w560912.v311397 (R : ℝ≥0) x)
    rw [hM, Real.sqrt_one, mul_one] at this
    simpa [w904492.w381057] using this
  calc dist (w904492.w381057 R x) x ≤ dist (w904492.w381057 R x) (w560912.v311397 (R : ℝ≥0) x) + dist (w560912.v311397 (R : ℝ≥0) x) x :=
        dist_triangle _ _ _
    _ ≤ 1 + (dist (w560912.v311397 (R : ℝ≥0) x) v + dist v x) := by
        rw [dist_comm]; exact add_le_add w764905 (dist_triangle _ _ _)
    _ ≤ 1 + 2 * ε := by rw [dist_comm v x]; linarith

theorem w887366 {T s : ℝ} (hT : 100 ≤ T) (hs : 0 ≤ s) : 2 * (s * (T ^ 3)⁻¹) ≤ s / T ^ 2 := by
  have w404670 : 0 < T := by linarith
  rw [div_eq_mul_inv, ← mul_assoc, mul_comm 2 s, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hs
  rw [show T ^ 3 = T ^ 2 * T by ring, mul_inv, ← mul_assoc]
  have h2 : 0 < (T ^ 2)⁻¹ := by positivity
  have h1 : 2 * T⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one w404670]; linarith
  nlinarith

theorem w151319 (hS : w416668) (c₁ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519),
    w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → (∀ u, (|ν u| : ℝ) ≤ H) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (Z : w131897 → Box N), w369767 Z →
      ∃ D : w904492.v999155 w.A.M k, (∀ u, D.g u = w320320 (ν u)) ∧ (∀ u, D.R u = R) ∧
        ∀ u, dist (D.z u) (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z) ≤
          1 + 2 * ((σ' : ℝ) * (sc.T ^ c₁)⁻¹) := by
  obtain ⟨c₀, hc₀⟩ := w614479 hS c₁
  refine ⟨c₀, fun c hc w sc g hR hG Pl w776805 σ _ _ _ _ _ e st m l L q₀ N Q _ _ H w181343 J k ν hν hH σ' _ R hR₁ _ Z w512847 => ?_⟩
  have hz : ∀ u, dist (w904492.w381057 R (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z))
      (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z) ≤ 1 + 2 * ((σ' : ℝ) * (sc.T ^ c₁)⁻¹) := by
    intro u
    obtain ⟨y, hy, hdy⟩ := (hc₀ c hc w sc g hR hG e st m l L q₀ N Q H w181343 J (ν u) (hH u)).2.2.2.1 Z w512847
    refine w390172 w.A.mass (v := σ' • y) (w637316 hy.range σ' ?_) ?_
    · have : (0 : ℝ) ≤ 2 := by norm_num
      linarith
    · rw [w903466.v039638, dist_comm]
      exact mul_le_mul_of_nonneg_left hdy σ'.coe_nonneg
  refine ⟨{ g := fun u => w320320 (ν u)
            det := fun u => by simp [w320320, Matrix.det_fin_two]
            w560302 := fun u v huv => by
              have : (ν u : ℚ) ≠ ν v := by exact_mod_cast hν.ne huv
              simpa [w320320, eq_comm] using this
            z := fun u => w904492.w381057 R (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z)
            R := fun _ => R
            int := fun u => w904492.w179018 R _ }, fun _ => rfl, fun _ => rfl, hz⟩

end w920300.w502244.w767491.w788166

namespace w920300.w502244.w767491

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.v307400

theorem w513833 (hS : w416668) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519),
    w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → (∀ u, (|ν u| : ℝ) ≤ H) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (Z : w131897 → Box N), w369767 Z →
      ∃ D : w904492.v999155 w.A.M k, (∀ u, D.g u = w320320 (ν u)) ∧ (∀ u, D.R u = R) ∧
        ∀ u, dist (D.z u) (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z) ≤ 2 + σ' / sc.T ^ 2 := by
  obtain ⟨c₀, hc₀⟩ := w788166.w151319 hS 3
  refine ⟨c₀, fun c hc w sc g hR hG Pl w776805 σ _ _ _ _ _ e st m l L q₀ N Q _ _ H w181343 J k ν hν hH σ' h1 R hR₁ hR₂ Z w512847
    => ?_⟩
  obtain ⟨D, hg, w542852, hd⟩ := hc₀ c hc w sc g hR hG e st m l L q₀ N Q H w181343 J ν hν hH σ' h1 R hR₁ hR₂ Z w512847
  have w036682 := w788166.w887366 sc.w487912 σ'.coe_nonneg
  exact ⟨D, hg, w542852, fun u => (hd u).trans (by linarith)⟩

end w920300.w502244.w767491
