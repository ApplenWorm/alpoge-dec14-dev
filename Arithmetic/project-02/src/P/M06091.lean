import P.M76733
import P.M32220

noncomputable section

namespace w439130.w902588.v819083

open Module IntermediateField

theorem w990904 {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F] (hC : w325526)
    (P : w877358 k F) (a : Derivation ℤ F F) (b : Derivation ℤ k k)
    (hab : ∀ c, a (algebraMap k F c) = algebraMap k F (b c)) (hz : a P.v901826 ∈ P.R) {u : F}
    (hu : u ∈ P.R) : a u ∈ P.R :=
  (hC.w078483 k F P P.v901826 a b (P.w768506 hC.w477299) hab).1.2 hz u hu

theorem w452464 : w822579 := by
  intro w537204 k F _ _ _ _ X hV
  have hC := w537204.w482450
  have w254772 := w537204.pairing
  have hM := hC.w633397
  have hK0 := hC.w041664
  have hR := hC.w130204
  have hP := hC.w477299
  have w512847 := hC.w907986
  have hI := hC.w335429
  have hE := hC.w348956
  have hO := hC.w302471
  have w458523 := hC.w381394
  have hnc : ∀ c : k, X.x ≠ algebraMap k F c := by
    intro c h
    have := X.hD
    rw [h, Derivation.map_algebraMap] at this
    exact zero_ne_one this
  have hx0 : X.x ≠ 0 := fun h => hnc 0 (by rw [h, map_zero])
  have w592256 : Transcendental k X.x := by
    intro halg
    have : IsAlgClosed k := w030724.w026728 (F := F)
    have : FiniteDimensional k k⟮X.x⟯ := adjoin.finiteDimensional halg.isIntegral
    obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := k⟮X.x⟯)).2
      ⟨X.x, mem_adjoin_simple_self k X.x⟩
    exact hnc c (congrArg Subtype.val hc).symm
  let L : v211053 k F := Finsupp.mapRange (fun m : ℤ => max 0 (-m)) (by simp) (v964276 k X.x)
  have hLP : ∀ P : w877358 k F, L P = max 0 (-P.v121985 X.x) := by
    intro P
    simp only [L, Finsupp.mapRange_apply, v432712 w512847 hx0 P]
  have hu : ∀ P : w877358 k F, ∃ u : F, u ∈ P.R ∧ X.D u ≠ 0 ∧
      P.v121985 (X.D u) = 2 * max 0 (-P.v121985 X.x) ∧ ∀ a : Derivation ℤ F F, a X.x = 0 → a u = 0 := by
    intro P
    by_cases w112245 : P.v494659 0 X.x
    · refine ⟨X.x, (hR k F P _).2 w112245, by rw [X.hD]; exact one_ne_zero, ?_, fun a ha => ha⟩
      have h0 := (P.w428718 hx0).1 w112245
      rw [X.hD, P.v976526 hM, max_eq_left (by omega : -P.v121985 X.x ≤ 0)]
      ring
    · have hlt : P.v121985 X.x < 0 := by
        by_contra h
        exact w112245 (Or.inr (by omega))
      refine ⟨X.x⁻¹, (hR k F P _).2 (Or.inr (by rw [P.w926864 hM hx0]; omega)), ?_, ?_, ?_⟩
      · rw [Derivation.leibniz_inv, X.hD, smul_eq_mul, mul_one, neg_ne_zero]
        exact pow_ne_zero _ (inv_ne_zero hx0)
      · rw [Derivation.leibniz_inv, X.hD, smul_eq_mul, mul_one, P.v755959 hM,
          P.v182947 hM (inv_ne_zero hx0), P.w926864 hM hx0,
          max_eq_right (by omega : (0 : ℤ) ≤ -P.v121985 X.x)]
        push_cast
        ring
      · intro a ha
        rw [Derivation.leibniz_inv, ha, smul_zero]
  have hKL : ∀ P : w877358 k F, 0 ≤ X.K P + 2 * max 0 (-P.v121985 X.x) := by
    intro P
    obtain ⟨u, w020529, w575570, w258079, -⟩ := hu P
    have w922698 := P.w768506 hP
    obtain ⟨hDz, hKP⟩ := Frame.w992032 hK0 hE hO w458523 X P w922698
    let a' : Derivation ℤ F F := ((X.D P.v901826)⁻¹ • X.D).restrictScalars ℤ
    have ha' : ∀ f, a' f = (X.D P.v901826)⁻¹ * X.D f := fun f => rfl
    have hk : a' P.v901826 ∈ P.R := by
      rw [ha', inv_mul_cancel₀ hDz]
      exact P.R.one_mem
    have hab : ∀ c, a' (algebraMap k F c) = algebraMap k F ((0 : Derivation ℤ k k) c) := by
      intro c
      rw [ha', Derivation.map_algebraMap, mul_zero, Derivation.zero_apply, map_zero]
    have h1 := w990904 hC P a' 0 hab hk w020529
    rw [hR k F P] at h1
    have w713276 : a' u ≠ 0 := by rw [ha']; exact mul_ne_zero (inv_ne_zero hDz) w575570
    have h2 := (P.w428718 w713276).1 h1
    rw [ha', hM k F P _ _ (inv_ne_zero hDz) w575570, P.w926864 hM hDz, w258079] at h2
    rw [hKP]
    linarith
  have hq : ∀ h ∈ w169090 k (X.K - (2 : ℤ) • L), h ∈ X.R 2 0 := by
    intro h hh
    rw [hI k F] at hh
    show h ∈ w169090 k ((2 : ℤ) • X.K + 0)
    rw [hI k F]
    intro P
    have h1 := hh P
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hLP] at h1
    simp only [add_zero, Finsupp.smul_apply, smul_eq_mul]
    exact P.w826404 (by linarith [hKL P]) h1
  have w220495 : ∀ (d : Derivation ℤ k k) (a₀ : Derivation ℤ F F), w076961 d a₀ → a₀ X.x = 0 →
      ∀ h ∈ w169090 k (X.K - (2 : ℤ) • L), ∀ P : w877358 k F,
        X.v163401 P (h * a₀ P.v901826 / X.D P.v901826) = 0 := by
    intro d a₀ hl ha0 h hh P
    obtain ⟨u, w020529, w575570, w258079, hau⟩ := hu P
    have w922698 := P.w768506 hP
    obtain ⟨hDz, hKP⟩ := Frame.w992032 hK0 hE hO w458523 X P w922698
    let b₀ : Derivation ℤ F F := a₀ - ((a₀ P.v901826 * (X.D P.v901826)⁻¹) • X.D).restrictScalars ℤ
    have hb₀ : ∀ f, b₀ f = a₀ f - a₀ P.v901826 * (X.D P.v901826)⁻¹ * X.D f := fun f => rfl
    have hbz : b₀ P.v901826 ∈ P.R := by
      rw [hb₀, mul_assoc, inv_mul_cancel₀ hDz, mul_one, sub_self]
      exact P.R.zero_mem
    have hbc : ∀ c, b₀ (algebraMap k F c) = algebraMap k F (d c) := by
      intro c
      rw [hb₀, Derivation.map_algebraMap, mul_zero, sub_zero]
      exact hl c
    have hbu := w990904 hC P b₀ d hbc hbz w020529
    rw [hb₀, hau a₀ ha0, zero_sub] at hbu
    have hs : P.v494659 0 (a₀ P.v901826 * (X.D P.v901826)⁻¹ * X.D u) := by
      have h1 := P.R.neg_mem _ hbu
      rw [neg_neg] at h1
      exact (hR k F P _).1 h1
    apply hC.w921809 k F X P
    have hh' := (hI k F _ h).1 hh P
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hLP] at hh'
    have hfac : P.v494659 0 (h / (X.D u * X.D P.v901826)) := by
      by_cases h0 : h = 0
      · exact Or.inl (by simp [h0])
      · refine Or.inr ?_
        rw [P.w620740 hM h0 (mul_ne_zero w575570 hDz), hM k F P _ _ w575570 hDz, w258079]
        have h3 := (P.w428718 h0).1 hh'
        linarith
    have heq : h * a₀ P.v901826 / X.D P.v901826 =
        (h / (X.D u * X.D P.v901826)) * (a₀ P.v901826 * (X.D P.v901826)⁻¹ * X.D u) * X.D P.v901826 := by
      field_simp
    rw [heq, hKP, neg_neg]
    have h4 := P.w058150 hM (P.w058150 hM hfac hs) ((P.w428718 hDz).2 le_rfl)
    simpa using h4
  have hbot : ∀ h ∈ w169090 k (X.K - (2 : ℤ) • L), h = 0 := by
    intro h hh
    have hqm := hq h hh
    refine hV h hqm ?_
    intro d a hla
    obtain ⟨hlift, θ, hθ, -⟩ := w254772 k F X
    obtain ⟨a₀, ⟨w308160, ha0⟩, -⟩ := hlift d 0
    have e1 : w076561 X a h = θ d ⟨h, hqm⟩ := hθ d a hla ⟨h, hqm⟩
    have e0 : w076561 X a₀ h = θ d ⟨h, hqm⟩ := hθ d a₀ w308160 ⟨h, hqm⟩
    rw [e1, ← e0]
    unfold w076561
    rw [finsum_congr (fun P => w220495 d a₀ w308160 ha0 h hh P)]
    exact finsum_zero
  have w998595 : finrank k (w169090 k (X.K - (2 : ℤ) • L)) = 0 := by
    have h1 : w169090 k (X.K - (2 : ℤ) • L) = ⊥ := (Submodule.eq_bot_iff _).2 hbot
    rw [h1, finrank_bot]
  have w181890 := hC.w263489 k F X ((2 : ℤ) • L)
  have w244574 : L.v957260 = (finrank k⟮X.x⟯ F : ℤ) := by
    rw [← (hC.w438562 k F X.x hnc).2]
    unfold v211053.v957260 v211053.w438562
    rw [Finsupp.sum_mapRange_index (fun _ => rfl)]
  rw [w998595, v211053.w276862, w244574] at w181890
  have := hC.w581873 k F ((2 : ℤ) • L)
  have hmem : ∀ i : Fin 3, X.x ^ (i : ℕ) ∈ w169090 k ((2 : ℤ) • L) := by
    intro i
    rw [hI k F]
    intro P
    refine Or.inr ?_
    rw [P.v182947 hM hx0]
    simp only [Finsupp.smul_apply, smul_eq_mul, hLP]
    have hi : ((i : ℕ) : ℤ) ≤ 2 := by have := i.isLt; omega
    have w802658 : (0 : ℤ) ≤ ((i : ℕ) : ℤ) := by positivity
    rcases le_or_gt 0 (P.v121985 X.x) with h | h
    · rw [max_eq_left (by omega : -P.v121985 X.x ≤ 0)]
      nlinarith
    · rw [max_eq_right (by omega : (0 : ℤ) ≤ -P.v121985 X.x)]
      nlinarith
  have hli : LinearIndependent k (fun i : Fin 3 => X.x ^ (i : ℕ)) := by
    have h1 := (Polynomial.basisMonomials k).linearIndependent.map' (Polynomial.aeval X.x).toLinearMap
      (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 w592256))
    have h2 := h1.comp (fun i : Fin 3 => (i : ℕ)) Fin.val_injective
    convert h2 using 1
    funext i
    simp [Polynomial.coe_basisMonomials]
  let v : Fin 3 → w169090 k ((2 : ℤ) • L) := fun i => ⟨X.x ^ (i : ℕ), hmem i⟩
  have w573381 : LinearIndependent k v := LinearIndependent.of_comp (w169090 k ((2 : ℤ) • L)).subtype hli
  have h3 := w573381.fintype_card_le_finrank
  simp only [Fintype.card_fin] at h3
  push_cast at w181890
  omega

end w439130.w902588.v819083
