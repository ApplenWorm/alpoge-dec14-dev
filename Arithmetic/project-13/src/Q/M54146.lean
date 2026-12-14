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
  apply Polynomial.le_natDegree_of_ne_zero
  rw [MvPolynomial.ne_zero_iff]
  refine ⟨a - Finsupp.single y (a y), ?_⟩
  rw [w488382, if_pos (by simp)]
  have : a - Finsupp.single y (a y) + Finsupp.single y (a y) = a :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr le_rfl)
  rw [this]; exact mem_support_iff.mp ha

theorem w449574 {σ k : Type*} [CommRing k] [Nontrivial k] [DecidableEq σ] {rk : σ → ℕ}
    (hrk : Function.Injective rk) {l : ℕ} {y : σ} (hy : rk y = l)
    {τ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k} (hτ : w279396 rk τ)
    {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) :
    w456816 y (τ P) = Polynomial.taylor (τ (X y) - X y)
      ((w456816 y P).map (τ : MvPolynomial σ k →+* MvPolynomial σ k)) := by
  set c := τ (X y) - X y with hc
  have hcs : c ∈ supported k {v | rk v < l} := by have := hτ y; rwa [hy] at this
  have w286368 : y ∉ {v | rk v < l} := by simp [hy]
  have w533035 : ∀ a, τ (C a) = C a := fun a => by rw [← MvPolynomial.algebraMap_eq]; exact τ.commutes a
  rw [supported_eq_range_rename] at hP
  obtain ⟨P', rfl⟩ := hP
  have : ((w456816 y).comp (τ : MvPolynomial σ k →+* MvPolynomial σ k)).comp
      (rename ((↑) : {v | rk v < l + 1} → σ)).toRingHom =
      (((Polynomial.taylorAlgHom c).toRingHom).comp
        ((Polynomial.mapRingHom (τ : MvPolynomial σ k →+* MvPolynomial σ k)).comp (w456816 y))).comp
      (rename ((↑) : {v | rk v < l + 1} → σ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [w533035, w465130]
    · intro u
      by_cases huy : (u : σ) = y
      · have w727940 : τ (X y) = X y + c := by rw [hc]; ring
        simp [huy, w727940, w509853, w751960    w286368 hcs]
      · have hul : rk (u : σ) < l := by
          have h1 : rk (u : σ) < l + 1 := u.2
          have h2 : rk (u : σ) ≠ l := fun h => huy (hrk (h.trans hy.symm))
          omega
        have w210116 : τ (X (u : σ)) ∈ supported k {v | rk v < l} := by
          have h1 := hτ (u : σ)
          have h2 : X (u : σ) ∈ supported k {v | rk v < l} := X_mem_supported.mpr hul
          have h3 : τ (X (u : σ)) - X (u : σ) ∈ supported k {v | rk v < l} :=
            supported_mono (fun v (w573381 : rk v < rk (u : σ)) => (lt_trans w573381 hul : rk v < l)) h1
          simpa using add_mem h3 h2
        simp [w385059 huy, w751960 w286368 w210116]
  have := congrArg (fun f => f P') this
  simpa using this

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
  have w693735 : P ∈ supported k {v | rk v < l} →
      ∃ (R : MvPolynomial σ k) (N' s' : ℕ), R ≠ 0 ∧ R ∈ supported k {v | rk v < l} ∧
        w821299 w N' R ∧ 0 < s' ∧ N' ≤ 8 * (M + 1) ^ 2 * s' ∧
        ∀ τ, w279396 rk τ → w423888 w s (τ P) → w423888 w s (τ Q) → w423888 w s' (τ R) := by
    intro h
    refine ⟨P, N, s, hP, h, hPN, hs, ?_, fun τ _ h1 _ => h1⟩
    calc N ≤ M * s := hM
      _ ≤ 8 * (M + 1) ^ 2 * s := Nat.mul_le_mul_right _ (by nlinarith)
  by_cases hy : ∃ y, rk y = l
  swap
  · push Not at hy
    apply w693735
    refine supported_mono ?_ hPl
    intro v w573381
    simp only [Set.mem_ofPred_eq] at w573381 ⊢
    have := hy v; omega
  obtain ⟨y, hy⟩ := hy
  by_cases hδ1 : (w711835.w456816 y P).natDegree = 0
  · apply w693735
    rw [mem_supported] at hPl ⊢
    intro u hu
    have hu' := hu
    rw [Finset.mem_coe, mem_vars_iff_mem_support] at hu'
    obtain ⟨a, ha, hua⟩ := hu'
    have h1 : rk u < l + 1 := hPl hu
    have h2 : u ≠ y := by
      rintro rfl
      have := w711835.w806549 u ha
      rw [hδ1] at this
      exact (Finsupp.mem_support_iff.mp hua) (by omega)
    have h3 : rk u ≠ l := fun h => h2 (hrk (h.trans hy.symm))
    show rk u < l
    omega
  have hdP := w711835.w873809 (y := y) hPN
  have w049608 := w711835.w873809 (y := y) w314142
  set F := w711835.w456816 y P with hF
  set G := w711835.w456816 y Q with hG
  have hsum := w711835.w780040 (δ := F.natDegree + G.natDegree) (W := w y) (M := M) (N := N)
    (by omega) (hw y) hs hM
    (by rw [Nat.add_mul]; omega)
  refine ⟨Polynomial.resultant F G F.natDegree G.natDegree, (F.natDegree + G.natDegree) * N,
    ∑ i ∈ Finset.range (F.natDegree + G.natDegree), (s - i * w y), ?_, ?_, ?_, hsum.1, hsum.2, ?_⟩
  ·
    have hrel : IsRelPrime (w711835.w679729 (k := k) y P) (w711835.w679729 y Q) := by
      intro d h1 h2
      have hu := hPQ (by simpa using map_dvd (w711835.w679729 y).symm h1)
        (by simpa using map_dvd (w711835.w679729 y).symm h2)
      simpa using hu.map (w711835.w679729 y)
    have hP' : w711835.w679729 (k := k) y P ≠ 0 :=
      fun h => hP ((w711835.w679729 y).injective (h.trans (map_zero _).symm))
    have w713276 := w711835.w462185 hP' hrel
    have w924505 : Polynomial.resultant F G F.natDegree G.natDegree =
        rename (Subtype.val : {u // u ≠ y} → σ) (Polynomial.resultant (w711835.w679729 y P) (w711835.w679729 y Q)) := by
      rw [hF, hG, w711835.w144387, w711835.w144387, w711835.w601609, w711835.w601609,
        Polynomial.resultant_map_map]
      rfl
    rw [w924505]
    intro h0
    apply w713276
    exact rename_injective _ Subtype.val_injective (h0.trans (map_zero _).symm)
  ·
    exact w711835.w610613 (supported k {v | rk v < l}).toSubring
      (fun i => w711835.w283897 hrk hy hPl i) (fun i => w711835.w283897 hrk hy hQl i) _ _
  ·
    exact w711835.w439877 (fun i => (w711835.w590293 hPN i).mono (Nat.sub_le _ _))
      (fun i => (w711835.w590293 w314142 i).mono (Nat.sub_le _ _)) _ _
  ·
    intro τ hτ w493388 w979665
    have e1 : τ (Polynomial.resultant F G F.natDegree G.natDegree) =
        Polynomial.resultant (w711835.w456816 y (τ P)) (w711835.w456816 y (τ Q)) F.natDegree G.natDegree := by
      rw [w711835.w449574 hrk hy hτ hPl, w711835.w449574 hrk hy hτ hQl, w711835.w644223 _ _ _
        (Polynomial.natDegree_map_le) (Polynomial.natDegree_map_le), Polynomial.resultant_map_map]
      rfl
    rw [e1]
    exact w711835.w748020 (fun i => w711835.w393009 w493388 i) (fun i => w711835.w393009 w979665 i) _ _

end w548559
