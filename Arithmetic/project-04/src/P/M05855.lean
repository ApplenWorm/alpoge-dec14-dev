module
public import P.M50496

@[expose] public section

namespace w387988.w875162.w947916

open NumberField WeierstrassCurve
open scoped Classical

namespace w436340

lemma w431561 {F : Type} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F} (e : W₁ = W₂) {x y : F}
    (h : W₁.Nonsingular x y) (m : ℕ) (hm : m • (.some x y h : W₁.Point) = 0) :
    ∃ h' : W₂.Nonsingular x y, m • (.some x y h' : W₂.Point) = 0 := by
  subst e
  exact ⟨h, hm⟩

lemma w961025 {K : Type} [Field K] (σ : K →+* ℂ) (c₄ c₆ x y : K)
    (h : (w923474 c₄ c₆).toAffine.Nonsingular x y) (m : ℕ)
    (hm : m • (.some x y h : (w923474 c₄ c₆).toAffine.Point) = 0) :
    ∃ h' : (w923474 (σ c₄) (σ c₆)).toAffine.Nonsingular (σ x) (σ y),
      m • (.some (σ x) (σ y) h' : (w923474 (σ c₄) (σ c₆)).toAffine.Point) = 0 := by
  let _ : Algebra K ℂ := σ.toAlgebra
  have e₁ : (w923474 c₄ c₆).toAffine = (w923474 c₄ c₆).toAffine.baseChange K := by
    simp [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange, Algebra.algebraMap_self]
  have e₂ : (w923474 c₄ c₆).toAffine.baseChange ℂ = (w923474 (σ c₄) (σ c₆)).toAffine := by
    ext <;> simp [WeierstrassCurve.Affine.baseChange, WeierstrassCurve.baseChange, w923474,
      RingHom.algebraMap_toAlgebra, map_ofNat]
  obtain ⟨h₁, hm₁⟩ := w431561 e₁ h m hm
  have w428092 := congrArg (WeierstrassCurve.Affine.Point.map (Algebra.ofId K ℂ)) hm₁
  rw [map_nsmul, WeierstrassCurve.Affine.Point.map_some, map_zero] at w428092
  exact w431561 e₂ _ m w428092

lemma w697611 {K : Type} [Field K] {c₄ c₆ x y : K} (h : (w923474 c₄ c₆).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 - 27 * c₄ * x - 54 * c₆ := by
  have := (WeierstrassCurve.Affine.equation_iff x y).1 h.1
  simp only [w923474] at this
  linear_combination this

lemma w167655 {M : IntermediateField ℚ v864631} (Λ : PeriodPair) (c₄ c₆ : M)
    (hΔ : Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 = 6 ^ 12) (h₄ : ((c₄ : v864631) : ℂ) = Λ.g₂ / 108)
    (h₆ : ((c₆ : v864631) : ℂ) = Λ.g₃ / 216) : c₄ ^ 3 - c₆ ^ 2 = 1728 := by
  let φ : M →+* ℂ := ((algebraicClosure ℚ ℂ).val.comp M.val).toRingHom
  have w571617 : φ c₄ = Λ.g₂ / 108 := h₄
  have w208378 : φ c₆ = Λ.g₃ / 216 := h₆
  apply φ.injective
  rw [map_sub, map_pow, map_pow, map_ofNat, w571617, w208378]
  linear_combination hΔ / 108 ^ 3

lemma w330660 {X Y C₄ C₆ m : ℝ} (w966046 : 0 ≤ X) (w597482 : 0 ≤ Y) (w538917 : 0 ≤ C₄) (w664067 : 0 ≤ C₆)
    (hm : 1 ≤ m) (hX : X ≤ 10 ^ 9 * m ^ 2 * max 1 C₄) (hY : Y ^ 2 ≤ X ^ 3 + 27 * C₄ * X + 54 * C₆)
    (w911673 : C₆ ^ 2 ≤ C₄ ^ 3 + 1728) :
    X ≤ 10 ^ 16 * m ^ 3 * max 1 C₄ ^ 2 ∧ 2 * Y ≤ 10 ^ 16 * m ^ 3 * max 1 C₄ ^ 2 := by
  set K := max 1 C₄ with w423438
  have hK : 1 ≤ K := le_max_left _ _
  have hCK : C₄ ≤ K := le_max_right _ _
  have hK2 : K ≤ K ^ 2 := by nlinarith
  have w053404 : K ^ 2 ≤ K ^ 3 := by nlinarith
  have w156710 : K ^ 3 ≤ K ^ 4 := by nlinarith
  have w304552 : m ≤ m ^ 2 := by nlinarith
  have w078760 : m ^ 2 ≤ m ^ 3 := by nlinarith
  have w829658 : m ^ 3 ≤ m ^ 6 := by nlinarith [pow_le_pow_right₀ hm (show 3 ≤ 6 by norm_num)]
  have hm1 : 1 ≤ m ^ 2 := by nlinarith
  have w551557 : C₆ ≤ 42 * K ^ 2 := by
    refine (pow_le_pow_iff_left₀ w664067 (by positivity) two_ne_zero).1 ?_
    have : C₄ ^ 3 ≤ K ^ 3 := pow_le_pow_left₀ w538917 hCK 3
    nlinarith
  have w555566 : X ^ 3 ≤ (10 ^ 9 * m ^ 2 * K) ^ 3 := pow_le_pow_left₀ w966046 hX 3
  have hKX : C₄ * X ≤ K * (10 ^ 9 * m ^ 2 * K) := mul_le_mul hCK hX w966046 (by linarith)
  refine ⟨?_, ?_⟩
  · have : 10 ^ 9 * m ^ 2 * K ≤ 10 ^ 16 * m ^ 3 * K ^ 2 := by
      have := mul_le_mul w078760 hK2 (by linarith) (by positivity)
      nlinarith
    linarith
  · refine (pow_le_pow_iff_left₀ (by linarith) (by positivity) two_ne_zero).1 ?_
    have e1 : (10 ^ 9 * m ^ 2 * K) ^ 3 ≤ 10 ^ 27 * (m ^ 6 * K ^ 4) := by
      have : (10 ^ 9 * m ^ 2 * K) ^ 3 = 10 ^ 27 * (m ^ 6 * K ^ 3) := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left w156710 (show (0:ℝ) ≤ m ^ 6 by positivity)
      nlinarith
    have e2 : K * (10 ^ 9 * m ^ 2 * K) ≤ 10 ^ 9 * (m ^ 6 * K ^ 4) := by
      have w492433 : m ^ 2 ≤ m ^ 6 := le_trans w078760 w829658
      have w777271 : K ^ 2 ≤ K ^ 4 := le_trans w053404 w156710
      have := mul_le_mul w492433 w777271 (by positivity) (by positivity)
      nlinarith
    have w694113 : K ^ 2 ≤ m ^ 6 * K ^ 4 := by
      have w306891 : 1 ≤ m ^ 6 := le_trans hm1 (le_trans w078760 w829658)
      have w777271 : K ^ 2 ≤ K ^ 4 := le_trans w053404 w156710
      have := mul_le_mul w306891 w777271 (by positivity) (by positivity)
      nlinarith
    have hpos : 0 ≤ m ^ 6 * K ^ 4 := by positivity
    have : (10 ^ 16 * m ^ 3 * K ^ 2) ^ 2 = 10 ^ 32 * (m ^ 6 * K ^ 4) := by ring
    rw [this]
    nlinarith

lemma w985936 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (w573381 : IsNonarchimedean v) (n : ℕ) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (w573381 _ _).trans (max_le ih (by simp))

lemma w817094 {K : Type} [Field K] (v : AbsoluteValue K ℝ) (w573381 : IsNonarchimedean v) (a b : K) :
    v (a - b) ≤ max (v a) (v b) := by
  rw [sub_eq_add_neg, ← AbsoluteValue.map_neg v b]
  exact w573381 _ _

lemma w465678 {K : Type} [Field K] [CharZero K] (v : AbsoluteValue K ℝ) (w573381 : IsNonarchimedean v)
    {c₄ c₆ x y : K} {m : ℕ} (hm : 1 ≤ m) (hc : c₄ ^ 3 - c₆ ^ 2 = 1728)
    (heq : y ^ 2 = x ^ 3 - 27 * c₄ * x - 54 * c₆) (hx : v ((m : K) ^ 2 * x) ≤ max 1 (v c₄)) :
    v x ≤ (v (m : K))⁻¹ ^ 3 * max 1 (v c₄) ^ 2 ∧
      v (2 * y) ≤ (v (m : K))⁻¹ ^ 3 * max 1 (v c₄) ^ 2 := by
  set K₀ := max 1 (v c₄) with hK₀
  have hK : 1 ≤ K₀ := le_max_left _ _
  have w982931 : v c₄ ≤ K₀ := le_max_right _ _
  have w155656 : 0 < v (m : K) := v.pos (Nat.cast_ne_zero.2 (by omega))
  have hm1 : v (m : K) ≤ 1 := w985936 v w573381 m
  set u := (v (m : K))⁻¹ with hu
  have hu1 : 1 ≤ u := one_le_inv₀ w155656 |>.2 hm1
  have hx2 : v x ≤ u ^ 2 * K₀ := by
    rw [map_mul, map_pow] at hx
    have : v x = u ^ 2 * (v (m : K) ^ 2 * v x) := by
      rw [hu]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have w966046 : 0 ≤ v x := v.nonneg _
  have hK2 : K₀ ≤ K₀ ^ 2 := by nlinarith
  have w776496 : K₀ ^ 3 ≤ K₀ ^ 4 := by nlinarith [pow_pos (by linarith : (0:ℝ) < K₀) 3]
  have w359406 : u ^ 2 ≤ u ^ 6 := pow_le_pow_right₀ hu1 (by norm_num)
  have w904397 : 1 ≤ u ^ 6 := one_le_pow₀ hu1
  have hu3 : 1 ≤ u ^ 3 := one_le_pow₀ hu1
  have w298944 : u ^ 2 ≤ u ^ 3 := pow_le_pow_right₀ hu1 (by norm_num)
  have w833170 : v c₆ ≤ K₀ ^ 2 := by
    have e : c₆ ^ 2 = c₄ ^ 3 - ((1728 : ℕ) : K) := by push_cast; linear_combination -hc
    have h1 : v c₆ ^ 2 ≤ K₀ ^ 3 := by
      rw [← map_pow, e]
      refine (w817094 v w573381 _ _).trans (max_le ?_ ((w985936 v w573381 _).trans (one_le_pow₀ hK)))
      rw [map_pow]
      exact pow_le_pow_left₀ (v.nonneg _) w982931 3
    refine (pow_le_pow_iff_left₀ (v.nonneg _) (by positivity) two_ne_zero).1 ?_
    nlinarith
  have hy : v y ≤ u ^ 3 * K₀ ^ 2 := by
    refine (pow_le_pow_iff_left₀ (v.nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [← map_pow, heq]
    have w666177 : v (54 * c₆) ≤ K₀ ^ 2 := by
      rw [map_mul]
      have := w985936 v w573381 54
      push_cast at this
      nlinarith [v.nonneg c₆, v.nonneg (54 : K)]
    have w353514 : v (27 * c₄ * x) ≤ K₀ * (u ^ 2 * K₀) := by
      rw [map_mul, map_mul]
      have := w985936 v w573381 27
      push_cast at this
      have h1 : v 27 * v c₄ ≤ K₀ := by nlinarith [v.nonneg c₄, v.nonneg (27 : K)]
      exact mul_le_mul h1 hx2 w966046 (by linarith)
    have hx3 : v (x ^ 3) ≤ (u ^ 2 * K₀) ^ 3 := by
      rw [map_pow]; exact pow_le_pow_left₀ w966046 hx2 3
    have w329307 : K₀ ^ 2 ≤ K₀ ^ 4 := pow_le_pow_right₀ hK (by norm_num)
    rw [show (u ^ 3 * K₀ ^ 2) ^ 2 = u ^ 6 * K₀ ^ 4 by ring]
    refine (w817094 v w573381 _ _).trans (max_le ((w817094 v w573381 _ _).trans (max_le ?_ ?_)) ?_)
    · refine hx3.trans ?_
      rw [show (u ^ 2 * K₀) ^ 3 = u ^ 6 * K₀ ^ 3 by ring]
      exact mul_le_mul_of_nonneg_left w776496 (by positivity)
    · refine w353514.trans ?_
      rw [show K₀ * (u ^ 2 * K₀) = u ^ 2 * K₀ ^ 2 by ring]
      exact mul_le_mul w359406 w329307 (by positivity) (by positivity)
    · refine w666177.trans ?_
      simpa using mul_le_mul w904397 w329307 (by positivity) (by positivity)
  refine ⟨hx2.trans ?_, ?_⟩
  · exact mul_le_mul w298944 hK2 (by linarith) (by positivity)
  · rw [map_mul]
    have := w985936 v w573381 2
    push_cast at this
    nlinarith [v.nonneg y, v.nonneg (2 : K)]

end w436340

open w436340 in
theorem w061386 : w436340 := by
  intro w758293 w690640 w807069 p _ L _ j Λ A hp hG
  obtain ⟨M, hM, c₄, c₆, w944725, hc₄, w857313, w557215⟩ := w758293 p L j Λ A hp hG
  have hc : c₄ ^ 3 - c₆ ^ 2 = 1728 := w167655 Λ c₄ c₆ hG.1 hc₄ w857313
  choose! X Y hP hX hY hT using w557215
  let φ : M →+* ℂ := ((algebraicClosure ℚ ℂ).val.comp M.val).toRingHom
  have hφ : ∀ t : M, ((t : v864631) : ℂ) = φ t := fun _ => rfl
  have hm : 1 ≤ 2 * p := by omega
  have w833170 : c₆ ^ 2 = c₄ ^ 3 - 1728 := by linear_combination -hc
  set S := Finset.univ.filter
    (fun q : (Fin 2 → ZMod 2) × (Fin 2 → ZMod p) => w734033 Λ q.1 q.2 ∉ Λ.lattice) with hS
  have w903681 : ∀ h a, w734033 Λ h a ∉ Λ.lattice → (h, a) ∈ S := fun h a hn => by simp [hS, hn]
  refine ⟨M, hM, c₄, insert (54 * c₄) (insert 0 (S.image (fun q => X q.1 q.2) ∪
    S.image (fun q => 2 * Y q.1 q.2))), w944725, hc₄, ?_, ?_, ?_⟩
  · rintro w (rfl | ⟨h, a, hw | hw⟩)
    · refine ⟨54 * c₄, by simp, ?_⟩
      rw [hφ, map_mul, map_ofNat, ← hφ, hc₄]
      ring
    · by_cases hn : w734033 Λ h a ∈ Λ.lattice
      · refine ⟨0, by simp, ?_⟩
        rw [hw]
        simpa using (Λ.weierstrassP_coe ⟨_, hn⟩).symm
      · refine ⟨X h a, ?_, by rw [hw]; exact hX h a hn⟩
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨(h, a), w903681 h a hn, rfl⟩)))
    · by_cases hn : w734033 Λ h a ∈ Λ.lattice
      · refine ⟨0, by simp, ?_⟩
        rw [hw]
        simpa using (Λ.derivWeierstrassP_coe ⟨_, hn⟩).symm
      · refine ⟨2 * Y h a, ?_, ?_⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨(h, a), w903681 h a hn, rfl⟩)))
        · rw [hw, hφ, map_mul, map_ofNat, ← hφ, hY h a hn]
          ring
  · intro b hb v
    rw [← InfinitePlace.norm_embedding_eq v b, ← InfinitePlace.norm_embedding_eq v c₄]
    set σ := v.embedding
    have hm1 : (1 : ℝ) ≤ 2 * p := by
      have : (3 : ℝ) ≤ p := by exact_mod_cast hp
      linarith
    have w911673 : ‖σ c₆‖ ^ 2 ≤ ‖σ c₄‖ ^ 3 + 1728 := by
      rw [← norm_pow, ← map_pow, w833170, map_sub, map_pow, map_ofNat]
      refine (norm_sub_le _ _).trans ?_
      simp
    have key : ∀ h a, w734033 Λ h a ∉ Λ.lattice →
        ‖σ (X h a)‖ ≤ 10 ^ 16 * (2 * p) ^ 3 * max 1 ‖σ c₄‖ ^ 2 ∧
          ‖σ (2 * Y h a)‖ ≤ 10 ^ 16 * (2 * p) ^ 3 * max 1 ‖σ c₄‖ ^ 2 := by
      intro h a hn
      obtain ⟨h', ht'⟩ := w961025 σ c₄ c₆ _ _ (hP h a hn) (2 * p) (by convert hT h a hn)
      have hdisc : σ c₄ ^ 3 - σ c₆ ^ 2 = 1728 := by
        rw [← map_pow, ← map_pow, ← map_sub, hc, map_ofNat]
      have hx := w807069 (σ c₄) (σ c₆) (σ (X h a)) (σ (Y h a)) (2 * p) h' hdisc hm ht'
      push_cast at hx
      have heq := congrArg σ (w697611 (hP h a hn))
      have w099323 : ‖σ (Y h a)‖ ^ 2 ≤ ‖σ (X h a)‖ ^ 3 + 27 * ‖σ c₄‖ * ‖σ (X h a)‖ + 54 * ‖σ c₆‖ := by
        rw [← norm_pow, ← map_pow, heq, map_sub, map_sub, map_mul, map_mul, map_mul, map_pow,
          map_ofNat, map_ofNat]
        refine (norm_sub_le _ _).trans ?_
        refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
        simp [norm_pow]
      obtain ⟨r₁, r₂⟩ := w330660 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (norm_nonneg _) hm1 hx w099323 w911673
      refine ⟨r₁, ?_⟩
      rw [map_mul, map_ofNat, norm_mul]
      simpa using r₂
    have hK : 1 ≤ max 1 ‖σ c₄‖ := le_max_left _ _
    have hB : max 1 ‖σ c₄‖ ≤ max 1 ‖σ c₄‖ ^ 2 := by nlinarith
    have hp3 : (1 : ℝ) ≤ (2 * p) ^ 3 := one_le_pow₀ hm1
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hb
    rcases hb with rfl | rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · rw [map_mul, map_ofNat, norm_mul]
      have : ‖σ c₄‖ ≤ max 1 ‖σ c₄‖ := le_max_right _ _
      have : max 1 ‖σ c₄‖ ^ 2 ≤ (2 * p) ^ 3 * max 1 ‖σ c₄‖ ^ 2 := by nlinarith
      norm_num
      nlinarith
    · simp only [map_zero, norm_zero]
      positivity
    · exact (key q.1 q.2 (Finset.mem_filter.1 hq).2).1
    · exact (key q.1 q.2 (Finset.mem_filter.1 hq).2).2
  · intro b hb v
    have w573381 : IsNonarchimedean v.val := fun x y => FinitePlace.add_le v x y
    have key : ∀ h a, w734033 Λ h a ∉ Λ.lattice →
        v (X h a) ≤ (v ((2 * p : ℕ) : M))⁻¹ ^ 3 * max 1 (v c₄) ^ 2 ∧
          v (2 * Y h a) ≤ (v ((2 * p : ℕ) : M))⁻¹ ^ 3 * max 1 (v c₄) ^ 2 := by
      intro h a hn
      have hx := w690640 M v.val c₄ c₆ (X h a) (Y h a) (2 * p) (hP h a hn) w573381 hc hm (by convert hT h a hn)
      exact w465678 v.val w573381 hm hc (w697611 (hP h a hn)) hx
    have hK : 1 ≤ max 1 (v c₄) := le_max_left _ _
    have hu : 1 ≤ (v ((2 * p : ℕ) : M))⁻¹ ^ 3 := by
      refine one_le_pow₀ (one_le_inv₀ (v.pos_iff.2 (Nat.cast_ne_zero.2 (by omega))) |>.2 ?_)
      exact w985936 v.val w573381 _
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hb
    rcases hb with rfl | rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have w666177 : v (54 : M) ≤ 1 := by exact_mod_cast w985936 v.val w573381 54
      rw [map_mul]
      have : v c₄ ≤ max 1 (v c₄) := le_max_right _ _
      have h0 : 0 ≤ v c₄ := apply_nonneg   v c₄
      have : max 1 (v c₄) ≤ max 1 (v c₄)   ^ 2 := by nlinarith
      nlinarith [apply_nonneg v (54 : M)]
    · rw [map_zero]
      positivity
    · exact (key q.1 q.2 (Finset.mem_filter.1 hq).2).1
    · exact (key q.1 q.2 (Finset.mem_filter.1 hq).2).2

end w387988.w875162.w947916
