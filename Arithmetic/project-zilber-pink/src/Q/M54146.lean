module
public import Q.M18194
public import Q.M11001
public import Q.M07981
public import Q.M36501

@[expose] public section

noncomputable section
namespace w548559
open MvPolynomial
open scoped Polynomial ENNReal

namespace w711835

theorem w806549 {σ k : Type*} [CommRing k] [DecidableEq σ] (y : σ)
    {P : MvPolynomial σ k} {a : σ →₀ ℕ} (ha : a ∈ P.support) : a y ≤ (w456816 y P).natDegree := by
  refine Polynomial.le_natDegree_of_ne_zero fun h => mem_support_iff.mp ha ?_
  have h1 := w488382 y P (a y) (a.erase y)
  rw [h] at h1
  simpa [Finsupp.erase_add_single] using h1.symm
theorem w449574 {σ k : Type*} [CommRing k] [Nontrivial k] [DecidableEq σ] {rk : σ → ℕ}
    (hrk : Function.Injective rk) {l : ℕ} {y : σ} (hy : rk y = l)
    {τ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k} (hτ : w279396 rk τ)
    {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) :
    w456816 y (τ P) = Polynomial.taylor (τ (X y) - X y)
      ((w456816 y P).map (τ : MvPolynomial σ k →+* MvPolynomial σ k)) := by
  have hr : τ (X y) - X y ∈ supported k {v | rk v < l} := hy ▸ hτ y
  have w352298 : y ∉ {v | rk v < l} := by simp [hy]
  rw [supported_eq_adjoin_X] at hP
  induction hP using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨v, w573381, rfl⟩ := hx
    by_cases hvy : v = y
    · subst hvy
      rw [w509853, Polynomial.map_X, Polynomial.taylor_X]
      conv_lhs => rw [← add_sub_cancel (X v) (τ (X v))]
      rw [map_add, w509853, w751960 w352298 hr]
    · have w013595 : rk v < l :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp w573381) fun h => hvy (hrk (h.trans hy.symm))
      have w509497 : τ (X v) ∈ supported k {u | rk u < l} := by
        have h1 : X v ∈ supported k {u | rk u < l} := X_mem_supported.mpr w013595
        have h2 : τ (X v) - X v ∈ supported k {u | rk u < l} :=
          supported_mono (fun u (hu : rk u < rk v) => hu.trans w013595) (hτ v)
        simpa only [add_sub_cancel] using add_mem h1 h2
      rw [w751960 w352298 w509497, w385059 hvy, Polynomial.map_C, Polynomial.taylor_C]
      rfl
  | algebraMap a => simp [algebraMap_eq, w465130]
  | add x z _ _ hx hz => simp only [map_add, Polynomial.map_add, hx, hz]
  | mul x z _ _ hx hz => simp only [map_mul, Polynomial.map_mul, hx, hz, Polynomial.taylor_mul]
end w711835

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

theorem elim (hw : ∀ v, 0 < w v) (hrk : Function.Injective rk) {P Q : MvPolynomial σ k}
    {N s M l : ℕ} (hP : P ≠ 0) (hPQ : IsRelPrime P Q)
    (hPl : P ∈ supported k {v | rk v < l + 1}) (hQl : Q ∈ supported k {v | rk v < l + 1})
    (hPN : w821299 w N P) (w314142 : w821299 w N Q) (hs : 0 < s) (hM : N ≤ M * s) :
    ∃ (R : MvPolynomial σ k) (N' s' : ℕ), R ≠ 0 ∧ R ∈ supported k {v | rk v < l} ∧ w821299 w N' R ∧
      0 < s' ∧ N' ≤ 8 * (M + 1) ^ 2 * s' ∧
      ∀ τ, w279396 rk τ → w423888 w s (τ P) → w423888 w s (τ Q) → w423888 w s' (τ R) := by
  classical
  have hM' : M ≤ 8 * (M + 1) ^ 2 := by nlinarith
  by_cases hl : P ∈ supported k {v | rk v < l}
  · exact ⟨P, N, s, hP, hl, hPN, hs, hM.trans (Nat.mul_le_mul_right s hM'), fun _ _ h _ => h⟩
  obtain ⟨y, hy⟩ : ∃ y, rk y = l := by
    by_contra h
    push_neg at h
    exact hl (supported_mono (fun v (w573381 : rk v < l + 1) =>
      (lt_of_le_of_ne (Nat.lt_succ_iff.mp w573381) (h v) : rk v < l)) hPl)
  have hm : 0 < (w711835.w456816 y P).natDegree := by
    refine Nat.pos_of_ne_zero fun h0 => hl ?_
    rw [mem_supported] at hPl ⊢
    intro v w573381
    obtain ⟨a, ha, hav⟩ := (mem_vars v).1 w573381
    refine lt_of_le_of_ne (Nat.lt_succ_iff.mp (hPl w573381)) fun w013595 => ?_
    have h1 := w711835.w806549 y ha
    rw [h0, ← hrk (w013595.trans hy.symm)] at h1
    exact Finsupp.mem_support_iff.mp hav (Nat.le_zero.mp h1)
  have hR : Polynomial.resultant (w711835.w456816 y P) (w711835.w456816 y Q) ≠ 0 := by
    have e : Polynomial.resultant (w711835.w456816 y P) (w711835.w456816 y Q) =
        rename Subtype.val (Polynomial.resultant (w711835.w679729 (k := k) y P) (w711835.w679729 y Q)) := by
      simp only [w711835.w144387]
      rw [w711835.w601609 y P, w711835.w601609 y Q, Polynomial.resultant_map_map]
      rfl
    have hfg : IsRelPrime (w711835.w679729 (k := k) y P) (w711835.w679729 y Q) := fun d hdP w049608 => by
      have h1 := map_dvd (w711835.w679729 (k := k) y).symm hdP
      have h2 := map_dvd (w711835.w679729 (k := k) y).symm w049608
      simp only [AlgEquiv.symm_apply_apply] at h1 h2
      simpa using (hPQ h1 h2).map (w711835.w679729 (k := k) y)
    have hf : w711835.w679729 (k := k) y P ≠ 0 := fun h => hP ((w711835.w679729 y).injective (by simp [h]))
    rw [e]
    exact fun h => w711835.w462185 hf hfg
      (rename_injective _ Subtype.val_injective (h.trans (map_zero _).symm))
  have w633439 : ((w711835.w456816 y P).natDegree + (w711835.w456816 y Q).natDegree) * w y ≤ 2 * N := by
    have h1 := w711835.w873809 (y := y) hPN
    have h2 := w711835.w873809 (y := y) w314142
    rw [add_mul]
    linarith
  obtain ⟨hs', hN'⟩ := w711835.w780040 (by omega) (hw y) hs hM w633439
  refine ⟨_, _, _, hR, w711835.w610613 (supported k {v | rk v < l}).toSubring
    (w711835.w283897 hrk hy hPl) (w711835.w283897 hrk hy hQl) _ _,
    w711835.w439877 (fun i => (w711835.w590293 hPN i).mono (Nat.sub_le _ _))
      (fun i => (w711835.w590293 w314142 i).mono (Nat.sub_le _ _)) _ _, hs', hN', ?_⟩
  intro τ hτ w493388 w979665
  have e : τ (Polynomial.resultant (w711835.w456816 y P) (w711835.w456816 y Q)) = Polynomial.resultant
      (w711835.w456816 y (τ P)) (w711835.w456816 y (τ Q)) (w711835.w456816 y P).natDegree (w711835.w456816 y Q).natDegree := by
    rw [w711835.w449574 hrk hy hτ hPl, w711835.w449574 hrk hy hτ hQl,
      w711835.w644223 _ _ _ Polynomial.natDegree_map_le Polynomial.natDegree_map_le,
      Polynomial.resultant_map_map]
    rfl
  rw [e]
  exact w711835.w748020 (fun i => w711835.w393009 w493388 i) (fun i => w711835.w393009 w979665 i) _ _
end w548559
