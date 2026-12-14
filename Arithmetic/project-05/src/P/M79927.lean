module
public import P.M62941
public import P.M52888

@[expose] public section

noncomputable section

namespace w387988.w206840

open NumberField Polynomial w351061 w439130.V.w618655 w533159

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem w052833 [DecidableEq F] {n : ℕ} {P : F[X]} (hP : P ≠ 0)
    {v : Fin n → F} (w573381 : Function.Injective v) :
    (Finset.univ.filter fun i ↦ P.eval (v i) = 0).card ≤ P.natDegree := by
  rw [← Finset.card_image_of_injective _ w573381]
  refine card_le_degree_of_subset_roots fun x hx ↦ ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_def.2 hx)
  exact (mem_roots hP).2 (Finset.mem_filter.1 hi).2

omit [NumberField F] in
private theorem w106268 {P : F[X]} (hP : P ≠ 0)
    (w795580 : P.natDegree ≤ 10) {v : Fin 20 → F} (w573381 : Function.Injective v) :
    ∃ e : Fin 3 ↪ Fin 20, ∀ k, P.eval (v (e k)) ≠ 0 := by
  classical
  have w579418 := w052833 hP w573381
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 20))) fun i ↦ P.eval (v i) = 0
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have w324516 : 3 ≤ (Finset.univ.filter fun i ↦ ¬P.eval (v i) = 0).card := by omega
  obtain ⟨t, w082701, hcard⟩ := Finset.exists_subset_card_eq w324516
  refine ⟨(t.orderEmbOfFin hcard).toEmbedding, fun k ↦ ?_⟩
  exact (Finset.mem_filter.1 (w082701 (t.orderEmbOfFin_mem hcard k))).2

private theorem w566735 (w432456 : w133961) {P : F[X]} (hP : P ≠ 0)
    (w795580 : P.natDegree ≤ 10) {b : ℕ} (hb : w499515 b P) {w : F} (hw : P.eval w = 0) :
    ht w ≤ (2 * (10 + 1) * b + 1 : ℕ) := by
  have h := w432456 F F P 10 b w hP w795580 hb.2 (by rw [coe_aeval_eq_eval]; exact hw)
  exact_mod_cast h

omit [NumberField F] in
private theorem w292875 {A B : F[X]} (hA : A.natDegree ≤ 1)
    (hB : B.natDegree ≤ 1) (z w : F) :
    w826430 A B z w = w689432 (A.coeff 1) (A.coeff 0) (B.coeff 1) (B.coeff 0) z w := by
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hA, eq_X_add_C_of_natDegree_le_one hB]
  simp only [w826430, w689432, eval_add, eval_mul, eval_C, eval_X]
  ring

private theorem w716011 {G : ℕ → ℕ} (h : w767388 G) (g : ℕ) :
    G^[2] g ≤ G^[5] g ∧ G^[4] g ≤ G^[5] g ∧ 2 * (10 + 1) * G^[3] g + 1 ≤ G^[5] g := by
  have h₃ : 1000 ≤ G^[3] g := h.up (h.w397981 g) (by norm_num)
  have h₄ : 2 * (10 + 1) * G^[3] g ≤ G^[4] g := h.v904578 (by omega) le_rfl
  have h₁ : 1 ≤ G^[4] g := h.up (show 1 ≤ G^[3] g by omega) (by norm_num)
  exact ⟨h.w324033 (by norm_num) le_rfl, h.w324033 (by norm_num) le_rfl, h.v707039 h₄ h₁⟩

theorem w857198 : w749800 := by
  classical
  intro G G' hG w432456 hint w459568 hquot w157548 w473490 g F _ _ τ T p hF hT hp hpT hpg
  have w839725 : g ≤ G g := (hG.1.v269580 g).le
  have w633919 : G g ≤ G (G g) := (hG.1.v269580 _).le
  obtain ⟨hN₂, w563458, w271105⟩ := w716011 hG.1 g
  have w546120 : ∀ i, ht (τ (p i)) ≤ g := fun i ↦ by rw [w552640 F τ]; exact hpg i
  have w634432 : Function.Injective fun i ↦ τ (p i) := τ.injective.comp hp
  obtain ⟨A, B, hAB, w057948, w259668, w914168, w287275, hL⟩ := hint g F p (fun i ↦ τ (p i)) hpg w546120
  have hA : A ≠ 0 := by
    rintro rfl
    have hB := hAB.resolve_left (not_not.2 rfl)
    have h := w052833 hB w634432
    rw [Finset.filter_true_of_mem fun i _ ↦ by simpa [w826430] using hL i,
      Finset.card_univ, Fintype.card_fin] at h
    omega
  obtain ⟨A', B', hAD, hBD, hunit⟩ := extract_gcd A B
  have w866059 : (gcd A B).Monic := by
    rw [← normalize_gcd]
    exact monic_normalize fun h ↦ hA ((gcd_eq_zero_iff A B).1 h).1
  have hcop : IsCoprime A' B' := (gcd_isUnit_iff_isRelPrime.1 hunit).isCoprime
  generalize gcd A B = D at hAD hBD w866059
  subst hAD hBD
  obtain ⟨hD0, w317664⟩ := mul_ne_zero_iff.1 hA
  have w416158 : D.natDegree + A'.natDegree ≤ 10 := by rw [← natDegree_mul hD0 w317664]; exact w057948
  have w826361 : w499515 (G^[2] g) D := w157548 (G g) F _ D hA w914168 w866059 (dvd_mul_right D A')
  have w060001 : w499515 (G^[3] g) A' := w473490 (G^[2] g) F D A' hD0 w826361 (w914168.mono w633919)
  have w756590 : w499515 (G^[3] g) B' := w473490 (G^[2] g) F D B' hD0 w826361 (w287275.mono w633919)
  have hfac : ∀ z w, w826430 (D * A') (D * B') z w = D.eval w * w826430 A' B' z w := by
    intro z w
    simp only [w826430, eval_mul]
    ring
  have hcast : ((G^[5] g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hG.le le_rfl (by norm_num)
  have hoff : ∀ z ∈ T, w826430 (D * A') (D * B') z (τ z) ≠ 0 → ht z ≤ G^[5] g := by
    intro z hz w917961
    refine (w459568 (G g) F τ T p _ _ (hF.mono w839725) hT hp hpT
      (fun i ↦ (hpg i).trans (by exact_mod_cast w839725)) w057948 w259668 w914168 w287275 hL z hz w917961).trans ?_
    exact_mod_cast hN₂
  have w980258 : ∀ {P : F[X]} (z : F), P ≠ 0 → P.natDegree ≤ 10 → w499515 (G^[3] g) P →
      P.eval (τ z) = 0 → ht z ≤ G^[5] g := by
    intro P z hP w795580 hPb hz
    rw [← w552640 F τ z]
    exact (w566735 w432456 hP w795580 hPb hz).trans (by exact_mod_cast w271105)
  have w661747 : w499515 (G^[3] g) D := w826361.mono (hG.1.v269580 _).le
  by_cases w795580 : A'.natDegree ≤ 1 ∧ B'.natDegree ≤ 1
  · right
    refine ⟨A'.coeff 1, A'.coeff 0, B'.coeff 1, B'.coeff 0, ?_, ?_, fun z hz hc ↦ ?_⟩
    · by_contra h
      simp only [ne_eq, not_or, not_not] at h
      apply w317664
      rw [eq_X_add_C_of_natDegree_le_one w795580.1, h.1, h.2.1]
      simp
    · obtain ⟨e, he⟩ := w106268 hD0 (by omega) w634432
      refine ⟨e, fun k ↦ ?_⟩
      have h := hL (e k)
      rw [hfac, w292875 w795580.1 w795580.2] at h
      exact (mul_eq_zero.1 h).resolve_left (he k)
    · refine le_trans ?_ hcast
      by_cases w917961 : w826430 (D * A') (D * B') z (τ z) = 0
      · rw [hfac, w292875 w795580.1 w795580.2] at w917961
        exact w980258 z hD0 (by omega) w661747 ((mul_eq_zero.1 w917961).resolve_right hc)
      · exact hoff z hz w917961
  · left
    intro z hz
    refine le_trans ?_ hcast
    by_cases w917961 : w826430 (D * A') (D * B') z (τ z) = 0
    swap
    · exact hoff z hz w917961
    rw [hfac] at w917961
    by_cases hDz : D.eval (τ z) = 0
    · exact w980258 z hD0 (by omega) w661747 hDz
    by_cases w279884 : A'.eval (τ z) = 0
    · exact w980258 z w317664 (by omega) w060001 w279884
    have hL' := (mul_eq_zero.1 w917961).resolve_left hDz
    have hq := hquot (G^[3] g) F A' B' w060001 w756590 hcop (τ z) w279884
    have w904699 : B'.eval (τ z) / A'.eval (τ z) = -z := by
      rw [div_eq_iff w279884]
      simp only [w826430] at hL'
      linear_combination hL'
    rw [w904699, w120988, w552640 F τ] at hq
    have h2 : 2 ≤ max A'.natDegree B'.natDegree :=
      (not_and_or.1 w795580).elim (fun h ↦ le_max_of_le_left (by omega))
        fun h ↦ le_max_of_le_right (by omega)
    have h2' : (2 : ℝ) * ht z ≤ (max A'.natDegree B'.natDegree : ℕ) * ht z :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (w552000 z)
    have h4 : ((G (G^[3] g) : ℕ) : ℝ) ≤ G^[5] g := by exact_mod_cast w563458
    linarith

end w387988.w206840
