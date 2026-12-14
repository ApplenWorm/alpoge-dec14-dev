import P.M29179

noncomputable section

namespace w439130.w165290

open Classical w439130.w469703 w439130.w057554 w439130.w559789
open Equiv

namespace w624849

theorem w982526 {a b : Γ} (hb : b ≠ 0) (h : w553964 a < w553964 b) : a < b := by
  by_cases ha : a = 0
  · subst ha; exact zero_lt_iff.2 hb
  · obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
    obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
    unfold w553964 at h
    simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
    rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
    exact Prod.Lex.lt_iff.2 (Or.inl h)

theorem w566661 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : w553964 a = w553964 b) (h2 : w875373 a = w875373 b) :
    a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold w553964 at h1
  unfold w875373 at h2
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at h1 h2
  have h : ofLex (Multiplicative.toAdd x) = ofLex (Multiplicative.toAdd y) := Prod.ext h1 h2
  exact congrArg _ (Multiplicative.toAdd.injective (ofLex.injective h))

theorem w351658 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 p K F D) (g : F) (h : ∀ d, 0 ≤ w875373 (S.w d g)) (d : S.Dir) : w875373 (S.w d g) = 0 := by
  have hsum := S.sum g
  rw [finsum_eq_sum_of_support_subset_of_finite _ (s := {d | w875373 (S.w d g) ≠ 0})
    (fun x hx => hx) (S.fin g)] at hsum
  by_contra hd
  exact hd ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h i)).1 hsum d (by simpa using hd))

theorem w934988 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 p K F D) (d : S.Dir) {g e : F} (hg : g ≠ 0) (h : w553964 (S.w579066 e) < w553964 (S.w579066 g)) :
    S.w d (g + e) = S.w d g := by
  apply Valuation.map_eq_of_sub_lt
  rw [add_sub_cancel_left]
  apply w982526 ((Valuation.ne_zero_iff _).2 hg)
  rw [S.size, S.size]
  exact h

theorem w783618 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w859662 w (w023256 u) = w023256 (w859662 w u) := by
  funext i
  by_cases h1 : w (u 1) < w (u 0) <;> by_cases h3 : w (u 3) < w (u 2) <;>
    fin_cases i <;> simp [w859662, w023256, h1, h3, Equiv.swap_apply_def]

theorem w094607 : w553964 (1 : Γ) = 0 := by
  have h : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h]; unfold w553964
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem w291038 : w875373 (1 : Γ) = 0 := by
  have h : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h]; unfold w875373
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem w425041 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : w875373 a = w875373 b) (h : a < b) :
    w553964 a < w553964 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold w553964
  unfold w875373 at h1
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at h1 ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact h
  · exact absurd h1 (ne_of_lt h)

theorem w109515 {a : Γ} (ha : a ≠ 0) (ho : w875373 a = 0) (h : a < 1) : w553964 a < 0 := by
  have h' := w425041 ha one_ne_zero (by rw [ho, w291038]) h
  rwa [w094607] at h'

theorem w887355 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hm : ¬ w492574 u S) :
    ∃ i, S.w579066 (u i) = n746359 S.w579066 u ∧ ∀ d, n746359 (S.w d) u = S.w d (u i) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.w579066 (u i))
  have hi' : S.w579066 (u i) = n746359 S.w579066 u := hi.symm
  refine ⟨i, hi', fun d => le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.le_sup (f :=
    fun i => S.w d (u i)) (Finset.mem_univ i))⟩
  have hui : S.w579066 (u i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hu i)
  by_cases hj : S.w579066 (u j) = n746359 S.w579066 u
  · simp only [w492574, not_exists, not_and, not_forall, not_not] at hm
    obtain ⟨c, hc⟩ := hm i j hi'
    set q := u j / u i with hq
    have w094685 : S.w579066 q = 1 := by
      rw [hq, map_div₀, hj, ← hi', div_self hui]
    have hc1 : S.w579066 (algebraMap K F c) = 1 := by
      rw [← w094685]; apply Valuation.map_eq_of_sub_lt
      rw [Valuation.map_sub_swap, w094685]; exact hc
    have hdc : S.w d (algebraMap K F c) = 1 := by
      apply w566661 _ one_ne_zero
      · rw [S.size, hc1]
      · rw [S.const, w291038]
      · intro h0
        have := S.size d (algebraMap K F c)
        rw [h0, hc1, w094607] at this
        rw [(Valuation.zero_iff _).1 h0, map_zero] at hc1
        exact zero_ne_one hc1
    have w877104 : S.w d q = 1 := by
      rw [← hdc]
      by_cases hqc : q - algebraMap K F c = 0
      · rw [sub_eq_zero.1 hqc]
      · apply Valuation.map_eq_of_sub_lt
        rw [Valuation.map_sub_swap]
        apply w982526 (by rw [hdc]; exact one_ne_zero)
        rw [S.size, S.size, hc1, w094607]
        have h0 := w425041 ((Valuation.ne_zero_iff _).2 hqc) one_ne_zero
          (by rw [S.w342915, w291038]) hc
        rw [Valuation.map_sub_swap]
        rwa [w094607] at h0
    have : u j = q * u i := by rw [hq, div_mul_cancel₀ _ (hu i)]
    rw [this, map_mul, w877104, one_mul]
  · have hlt : S.w579066 (u j) < S.w579066 (u i) := by
      rw [hi']; exact lt_of_le_of_ne (Finset.le_sup (f := fun i => S.w579066 (u i))
        (Finset.mem_univ j)) hj
    apply le_of_lt
    apply w982526 ((Valuation.ne_zero_iff _).2 (hu i))
    rw [S.size, S.size]
    exact w425041 ((Valuation.ne_zero_iff _).2 (hu j)) hui (by rw [S.w342915, S.w342915]) hlt

theorem w686263 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : w553964 a = w553964 b) (h : a ≤ b) :
    w875373 b ≤ w875373 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold w553964 at h1
  unfold w875373
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h1 ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact absurd h1 (ne_of_lt h)
  · exact neg_le_neg h

theorem w965760 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) {G : F} (hG : G ≠ 0)
    (h : ∀ d, S.w d G ≤ S.w579066 G) (d : S.Dir) : S.w d G = S.w579066 G := by
  have w713276 : ∀ d, S.w d G ≠ 0 := fun d => (Valuation.ne_zero_iff _).2 hG
  have h0 : S.w579066 G ≠ 0 := (Valuation.ne_zero_iff _).2 hG
  have w088828 : ∀ d, 0 ≤ w875373 (S.w d G) := fun d => by
    have := w686263 (w713276 d) h0 (S.size d G) (h d)
    rwa [S.w342915] at this
  exact w566661 (w713276 d) h0 (S.size d G) (by rw [w351658 S G w088828 d, S.w342915])

theorem w707312 {F : Type} [Field F] (w : Valuation F Γ) (a b : Fin 4 → F)
    (h : ∀ i, ∃ j, a i = b j) : n746359 w a ≤ n746359 w b := by
  unfold n746359
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨j, hj⟩ := h i
  rw [hj]
  exact Finset.le_sup (f := fun j => w (b j)) (Finset.mem_univ j)

theorem w823028 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ τ : Perm (Fin 4)) : n746359 w (u ∘ σ ∘ τ) = n746359 w u := by
  apply le_antisymm
  · exact w707312 w _ _ fun i => ⟨σ (τ i), rfl⟩
  · exact w707312 w _ _ fun i => ⟨τ.symm (σ.symm i), by simp⟩

theorem w509598 {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (hb : b ∈ [u, w023256 u]) :
    n746359 w (w859662 w b) = n746359 w u := by
  have hs : n746359 w (w859662 w b) = n746359 w b := w823028 w b _ _
  rw [hs]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · rfl
  · apply le_antisymm
    · apply w707312
      intro i
      fin_cases i <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
    · apply w707312
      intro i
      fin_cases i <;>
        first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩

theorem w071693 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hm : ¬ w492574 u S) {i j : Fin 4}
    (hi : S.w579066 (u i) = n746359 S.w579066 u) (hj : S.w579066 (u j) = n746359 S.w579066 u) (d : S.Dir) :
    S.w d (u j) = S.w d (u i) := by
  have hui : S.w579066 (u i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hu i)
  simp only [w492574, not_exists, not_and, not_forall, not_not] at hm
  obtain ⟨c, hc⟩ := hm i j hi
  set q := u j / u i with hq
  have w094685 : S.w579066 q = 1 := by
    rw [hq, map_div₀, hj, ← hi, div_self hui]
  have hc1 : S.w579066 (algebraMap K F c) = 1 := by
    rw [← w094685]; apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, w094685]; exact hc
  have hdc : S.w d (algebraMap K F c) = 1 := by
    apply w566661 _ one_ne_zero
    · rw [S.size, hc1]
    · rw [S.const, w291038]
    · intro h0
      have := S.size d (algebraMap K F c)
      rw [h0, hc1, w094607] at this
      rw [(Valuation.zero_iff _).1 h0, map_zero] at hc1
      exact zero_ne_one hc1
  have w877104 : S.w d q = 1 := by
    rw [← hdc]
    by_cases hqc : q - algebraMap K F c = 0
    · rw [sub_eq_zero.1 hqc]
    · apply Valuation.map_eq_of_sub_lt
      rw [Valuation.map_sub_swap]
      apply w982526 (by rw [hdc]; exact one_ne_zero)
      rw [S.size, S.size, hc1, w094607]
      have h0 := w425041 ((Valuation.ne_zero_iff _).2 hqc) one_ne_zero
        (by rw [S.w342915, w291038]) hc
      rw [Valuation.map_sub_swap]
      rwa [w094607] at h0
  have : u j = q * u i := by rw [hq, div_mul_cancel₀ _ (hu i)]
  rw [this, map_mul, w877104, one_mul]

theorem w953985 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (d : S.Dir) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : S.w579066 x < S.w579066 y) : S.w d x < S.w d y := by
  apply w982526 ((Valuation.ne_zero_iff _).2 hy)
  rw [S.size, S.size]
  exact w425041 ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)
    (by rw [S.w342915, S.w342915]) h

theorem w222842 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {N : Γ}
    (hxy : w (x + y) < N) (h : w y = N ∨ w x = N) :
    w x = N ∧ w y = N := by
  by_contra w713276
  have hd : w x ≠ w y := by
    intro heq
    rcases h with h | h
    · exact w713276 ⟨heq.trans h, h⟩
    · exact w713276 ⟨h, heq.symm.trans h⟩
  have hm := (Valuation.map_add_of_distinct_val _ hd) ▸ hxy
  rcases h with h | h
  · exact (lt_of_le_of_lt (le_max_right _ _) hm).ne h
  · exact (lt_of_le_of_lt (le_max_left _ _) hm).ne h

theorem w368585 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (S : v895175 2 K F D) {L Θ : Γ}
    (hN : w582286 u S L Θ) (w512847 : w526652 u S Θ) (hY : w749538 u S Θ) (hM : ¬ w492574 u S) {b : Fin 4 → F}
    (hb : b ∈ [u, w023256 u]) (hmax : w680947 D S.w579066 S.δ0 b = w580876 D S.w579066 S.δ0 u) (d : S.Dir)
        (h3 : S.w579066 (w859662 S.w579066 b 3) = n746359 S.w579066 u) :
    w859662 (S.w d) b = w859662 S.w579066 b ∨ (S.w579066 (w859662 S.w579066 b 0) = S.w579066 (w859662 S.w579066 b 1) ∧
      S.w d (w859662 S.w579066 b 1) < S.w d (w859662 S.w579066 b 0) ∧
      w859662 (S.w d) b = w859662 S.w579066 b ∘ (Equiv.swap (0 : Fin 4) 1 : Perm (Fin 4))) := by
  have hnb : ∀ k, b k ≠ 0 := by
    intro k
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne k
    · rw [List.mem_singleton.1 h]; fin_cases k <;> simp [w023256, hu.ne]
  have w254759 : S.w579066 (u 0 + u 1) < n746359 S.w579066 u := hN.2.2.2.2.2.1.2.1
  have w977972 : S.w579066 (b 3) = n746359 S.w579066 u ∨ S.w579066 (b 2) = n746359 S.w579066 u := by
    unfold w859662 at h3
    by_cases h1 : S.w579066 (b 1) < S.w579066 (b 0) <;> by_cases h2 : S.w579066 (b 3) < S.w579066 (b 2) <;>
      simp [h1, h2, Equiv.swap_apply_def] at h3 <;> tauto
  have key : S.w579066 (b 2) = S.w579066 (b 3) ∧ S.w d (b 2) = S.w d (b 3) := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h] at w977972 ⊢
      have hsum : u 2 + u 3 = -(u 0 + u 1) := by
        have := hu.eq
        rw [Fin.sum_univ_four] at this
        linear_combination this
      obtain ⟨h2, h3⟩ := w222842 S.w579066
        (by rw [hsum, Valuation.map_neg]; exact w254759) w977972
      exact ⟨h2.trans h3.symm, (w071693 S u hu.ne hM h2 h3 d).symm⟩
    · rw [List.mem_singleton.1 h] at w977972 ⊢
      have w249260 : S.w579066 (u 1) = n746359 S.w579066 u ∨ S.w579066 (u 0) = n746359 S.w579066 u := w977972
      obtain ⟨h0, h1⟩ := w222842 S.w579066 w254759 w249260
      exact ⟨h0.trans h1.symm, (w071693 S u hu.ne hM h0 h1 d).symm⟩
  have w009678 : ¬ S.w579066 (b 3) < S.w579066 (b 2) := by rw [key.1]; exact lt_irrefl _
  have w469865 : ¬ S.w d (b 3) < S.w d (b 2) := by rw [key.2]; exact lt_irrefl _
  by_cases hA : S.w579066 (b 1) < S.w579066 (b 0)
  · left
    unfold w859662
    simp only [hA, w953985 S d (hnb 1) (hnb 0) hA, w009678, w469865, ↓reduceIte]
  · by_cases hB : S.w579066 (b 0) < S.w579066 (b 1)
    · left
      unfold w859662
      simp only [hA, lt_asymm (w953985 S d (hnb 0) (hnb 1) hB), w009678, w469865, ↓reduceIte]
    · have w039105 : S.w579066 (b 0) = S.w579066 (b 1) := le_antisymm (not_lt.1 hA) (not_lt.1 hB)
      by_cases w143579 : S.w d (b 1) < S.w d (b 0)
      · right
        unfold w859662
        simp only [hA, w143579, w009678, w469865, ↓reduceIte, Equiv.Perm.coe_one, Function.comp_id,
          Function.comp_apply, id, and_true]
        exact w039105
      · left
        unfold w859662
        simp only [hA, w143579, w009678, w469865, ↓reduceIte]

theorem w943752 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 p K F D) (d : S.Dir) (x Y w279962 : F) (hx : x ≠ 0) (w597482 : w279962 ≠ 0)
    (h : w553964 (S.w579066 (Y - w279962)) < w553964 (S.w579066 w279962)) : S.w d (x * Y ^ 4) = S.w d (x * w279962 ^ 4) := by
  by_cases h0 : Y - w279962 = 0
  · rw [sub_eq_zero.1 h0]
  have w704824 : S.w579066 w279962 ≠ 0 := (Valuation.ne_zero_iff _).2 w597482
  have hlt : S.w579066 (Y - w279962) < S.w579066 w279962 := w982526 w704824 h
  have hY : S.w579066 Y = S.w579066 w279962 := Valuation.map_eq_of_sub_lt _ hlt
  have w227398 : S.w579066 (Y ^ 3 + Y ^ 2 * w279962 + Y * w279962 ^ 2 + w279962 ^ 3) ≤ S.w579066 w279962 ^ 3 := by
    refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_ <;>
      simp only [map_mul, map_pow, hY] <;>
      first
        | exact le_rfl
        | exact le_of_eq (pow_succ _ 2).symm
        | exact le_of_eq (pow_succ' _ 2).symm
  have he : x * Y ^ 4 =
      x * w279962 ^ 4 + x * ((Y - w279962) * (Y ^ 3 + Y ^ 2 * w279962 + Y * w279962 ^ 2 + w279962 ^ 3)) := by
    ring
  rw [he]
  have hg : x * w279962 ^ 4 ≠ 0 := mul_ne_zero hx (pow_ne_zero 4 w597482)
  by_cases he0 : x * ((Y - w279962) * (Y ^ 3 + Y ^ 2 * w279962 + Y * w279962 ^ 2 + w279962 ^ 3)) = 0
  · rw [he0, add_zero]
  apply w934988 S d hg
  apply w425041 ((Valuation.ne_zero_iff _).2 he0) ((Valuation.ne_zero_iff _).2 hg)
    (by rw [S.w342915, S.w342915])
  rw [map_mul, map_mul, map_mul, map_pow]
  have hx0 : 0 < S.w579066 x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  apply mul_lt_mul_of_pos_left _ hx0
  calc S.w579066 (Y - w279962) * S.w579066 (Y ^ 3 + Y ^ 2 * w279962 + Y * w279962 ^ 2 + w279962 ^ 3)
        ≤ S.w579066 (Y - w279962) * S.w579066 w279962 ^ 3 := by gcongr
    _ < S.w579066 w279962 * S.w579066 w279962 ^ 3 := mul_lt_mul_of_pos_right hlt (pow_pos (zero_lt_iff.2 w704824) 3)
    _ = S.w579066 w279962 ^ 4 := (pow_succ' _ 3).symm


theorem w040944 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a * b) = w553964 a + w553964 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold w553964
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem w091159 {a : Γ} (ha : a ≠ 0) : w553964 a⁻¹ = -w553964 a := by
  have h := w040944 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, w094607] at h
  linarith

theorem w102664 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a / b) = w553964 a - w553964 b := by
  rw [div_eq_mul_inv, w040944 ha (inv_ne_zero hb), w091159 hb]
  ring

theorem w436109 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w553964 (a ^ n) = n * w553964 a := by
  induction n with
  | zero => simp [w094607]
  | succ n ih =>
    rw [pow_succ, w040944 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem w179371 {a b : Γ} (ha : w875373 a = 0) (hb : w875373 b = 0) : w875373 (a * b) = 0 := by
  by_cases h0 : a = 0
  · rw [h0, zero_mul]; exact ha ▸ h0 ▸ rfl
  by_cases h1 : b = 0
  · rw [h1, mul_zero]; exact hb ▸ h1 ▸ rfl
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 h0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 h1
  rw [← WithZero.coe_mul]
  unfold w875373 at ha hb ⊢
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at ha hb ⊢
  show -((ofLex (Multiplicative.toAdd x)).2 + (ofLex (Multiplicative.toAdd y)).2) = 0
  linarith

theorem w474919 {a : Γ} (ha : w875373 a = 0) : w875373 a⁻¹ = 0 := by
  by_cases h0 : a = 0
  · rw [h0, inv_zero]; exact ha ▸ h0 ▸ rfl
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 h0
  rw [← WithZero.coe_inv]
  unfold w875373 at ha ⊢
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at ha ⊢
  show -(-(ofLex (Multiplicative.toAdd x)).2) = 0
  linarith

theorem w608955 {a b : Γ} (ha : w875373 a = 0) (hb : w875373 b = 0) : w875373 (a / b) = 0 := by
  rw [div_eq_mul_inv]; exact w179371 ha (w474919 hb)

theorem w415659 {a : Γ} (ha : w875373 a = 0) (n : ℕ) : w875373 (a ^ n) = 0 := by
  induction n with
  | zero => simpa using w291038
  | succ n ih => rw [pow_succ]; exact w179371 ih ha

theorem w113966 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (w459547 : w875373 a = 0) (w994911 : w875373 b = 0) :
    a ≤ b ↔ w553964 a ≤ w553964 b := by
  constructor
  · intro h
    rcases eq_or_lt_of_le h with h | h
    · rw [h]
    · exact le_of_lt (w425041 ha hb (w459547.trans w994911.symm) h)
  · intro h
    by_contra h'
    have := w425041 hb ha (w994911.trans w459547.symm) (not_le.1 h')
    linarith

theorem w649954 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (w459547 : w875373 a = 0) (w994911 : w875373 b = 0) :
    a < b ↔ w553964 a < w553964 b := by
  rw [← not_le, ← not_le, w113966 hb ha w994911 w459547]

theorem w096677 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w930011 δ0 : F → F) (φ c : F) (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0)
    (hl : lam D a ≠ 0) (h2 : (2 : F) ≠ 0) :
    w281531 D w930011 a c - w281531 D δ0 a c =
      (w930011 (w563421 D a) - δ0 (w563421 D a) - φ * D (w563421 D a)) -
      (w930011 (a 1 / a 3) - δ0 (a 1 / a 3) - φ * D (a 1 / a 3)) / (a 1 / a 3) *
        (D (w563421 D a) / lam D a) +
      c * w563421 D a * ((w930011 (a 0 / a 1) - δ0 (a 0 / a 1) - φ * D (a 0 / a 1)) / (a 0 / a 1) -
        (w930011 (a 1 / a 3) - δ0 (a 1 / a 3) - φ * D (a 1 / a 3)) / (a 1 / a 3) * w563421 D a) := by
  have hg : a 0 / a 1 ≠ 0 := div_ne_zero h0 h1
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero h1 h3
  have hT : D (a 0 / a 1) = w563421 D a * lam D a * (a 0 / a 1) := by
    unfold w563421; rw [div_mul_cancel₀ _ hl]; unfold v407895; field_simp
  have hL : D (a 1 / a 3) = lam D a * (a 1 / a 3) := by
    unfold lam v407895; field_simp
  unfold w281531 w721339 w403562 symbol
  rw [hT, hL]
  generalize D (w563421 D a) = X at *
  generalize w563421 D a = T at *
  generalize lam D a = l at *
  generalize a 0 / a 1 = g at *
  generalize a 1 / a 3 = h at *
  field_simp
  ring

theorem w339171 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (w930011 δ0 : F → F) (φ c : F) (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0)
    (h3 : a 3 ≠ 0) (h2 : (2 : F) ≠ 0) (he : ∀ g, w (w930011 g - δ0 g - φ * D g) ≤ w 2 * w g)
    (hc : w c ≤ 1) (ht : w (w563421 D a) ≤ 1) :
    w (w281531 D w930011 a c - w281531 D δ0 a c) ≤ w 2 * max (w (w563421 D a)) (w (D (w563421 D a) / lam D a)) := by
  by_cases hl : lam D a = 0
  · have hT : w563421 D a = 0 := by unfold w563421; rw [hl, div_zero]
    have hd : w281531 D w930011 a c - w281531 D δ0 a c = w930011 0 - δ0 0 - φ * D 0 := by
      unfold w281531; rw [hT, hl]; simp
    rw [hd]
    refine le_trans (he 0) ?_
    rw [map_zero, mul_zero]
    exact zero_le
  rw [w096677 D w930011 δ0 φ c a h0 h1 h3 hl h2]
  have hE : ∀ g, g ≠ 0 → w ((w930011 g - δ0 g - φ * D g) / g) ≤ w 2 := by
    intro g hg
    have hw : w g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    rw [map_div₀, div_eq_mul_inv]
    calc w (w930011 g - δ0 g - φ * D g) * (w g)⁻¹ ≤ w 2 * w g * (w g)⁻¹ :=
          mul_le_mul' (he g) le_rfl
      _ = w 2 := mul_inv_cancel_right₀ hw _
  have w515585 := hE _ (div_ne_zero h1 h3)
  have w109029 := hE _ (div_ne_zero h0 h1)
  set M := max (w (w563421 D a)) (w (D (w563421 D a) / lam D a)) with hM
  have w171548 : w (w563421 D a) ≤ M := le_max_left _ _
  have w187120 : w (D (w563421 D a) / lam D a) ≤ M := le_max_right _ _
  apply Valuation.map_add_le
  · apply Valuation.map_sub_le
    · exact le_trans (he _) (mul_le_mul' le_rfl w171548)
    · rw [map_mul]; exact mul_le_mul' w515585 w187120
  · have w660186 : w ((w930011 (a 0 / a 1) - δ0 (a 0 / a 1) - φ * D (a 0 / a 1)) / (a 0 / a 1) -
        (w930011 (a 1 / a 3) - δ0 (a 1 / a 3) - φ * D (a 1 / a 3)) / (a 1 / a 3) * w563421 D a) ≤ w 2 := by
      apply Valuation.map_sub_le _ w109029
      rw [map_mul]
      calc _ ≤ w 2 * 1 := mul_le_mul' w515585 ht
        _ = w 2 := mul_one _
    rw [map_mul, map_mul]
    calc w c * w (w563421 D a) * _ ≤ 1 * M * w 2 := mul_le_mul' (mul_le_mul' hc w171548) w660186
      _ = w 2 * M := by rw [one_mul, mul_comm]

theorem w958588 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (w859662 w b 0) ≤ w (w859662 w b 1) := by
  unfold w859662
  split_ifs with h1 h2 <;> simp [Equiv.swap_apply_def] <;>
    first | exact le_of_lt h1 | exact not_lt.1 h1

theorem w704402 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w859662 w b 2 + w859662 w b 3 = b 2 + b 3 := by
  unfold w859662
  split_ifs <;> simp [Equiv.swap_apply_def] <;> ring

theorem w706432 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (S : v895175 2 K F D) {L Θ : Γ}
    (hN : w582286 u S L Θ) (w512847 : w526652 u S Θ) (hY : w749538 u S Θ) (hM : ¬ w492574 u S) {b : Fin 4 → F}
    (hb : b ∈ [u, w023256 u]) (hmax : w680947 D S.w579066 S.δ0 b = w580876 D S.w579066 S.δ0 u) (d : S.Dir)
        (h3 : S.w579066 (w859662 S.w579066 b 3) = n746359 S.w579066 u) (hz : w476996 D S.w579066 u = w574720 D S.w579066 (w859662 S.w579066 b))
    (ht : S.w579066 (w563421 D (w859662 S.w579066 b)) ≤ 1) (c : F) (hc : c = 0 ∨ c = 1 / 7) (w713276 : w281531 D (S.δ d)
        (w859662 S.w579066 b) c ≠ w281531 D S.δ0 (w859662 S.w579066 b) c) :
    w553964 (S.w579066 (w281531 D (S.δ d) (w859662 S.w579066 b) c - w281531 D S.δ0 (w859662 S.w579066 b) c)) <
      w553964 (S.w579066 (w281531 D S.δ0 (w859662 S.w579066 b)
               (if S.w579066 (w859662 S.w579066 b 0) < S.w579066 (w859662 S.w579066 b 1) then 1 / 7 else 0))) := by
  have hb' : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [w023256, hu.ne]
  have hbs : S.w579066 (b 2 + b 3) = S.w579066 (u 0 + u 1) := by
    rcases List.mem_cons.1 hb with h | h
    · have h4 := hu.eq
      rw [Fin.sum_univ_four] at h4
      have : u 2 + u 3 = -(u 0 + u 1) := by linear_combination h4
      rw [h, this, Valuation.map_neg]
    · rw [List.mem_singleton.1 h]; simp [w023256]
  have w066416 := w704402 S.w579066 b
  have w254759 := w958588 S.w579066 b
  have w631487 : n746359 S.w579066 (w859662 S.w579066 b) = S.w579066 (w859662 S.w579066 b 3) := (w509598 S.w579066 u b hb).trans h3.symm
  obtain ⟨-, w387345, w119855, w775326⟩ := hN.2.2.2.2.2.1
  have w177808 : w960669 D S.w579066 S.δ0 (w859662 S.w579066 b) Θ := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact w119855
    · rw [List.mem_singleton.1 h, w783618]; exact w775326
  have w107008 : S.w579066 2 ^ 4 * Θ ^ 2 ≤ w822701 D S.w579066 S.δ0 (w859662 S.w579066 b) := by
    have := hY.1; rw [← hmax] at this; exact this
  have w718250 : w574720 D S.w579066 (w859662 S.w579066 b) ≤ S.w579066 2 ^ 4 * Θ ^ 2 := by rw [← hz]; exact w512847.1
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have w503105 : S.w579066 2 < 1 := by have := S.small; simpa using this
  have w279899 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hθ := hN.2.2.1
  have w003906 := hN.2.2.2.1
  have w258792 := hN.2.2.2.2.1
  set a := w859662 S.w579066 b with w112074
  have ha : ∀ i, a i ≠ 0 := fun i => hb' _
  obtain ⟨-, -, hc3, -, -⟩ := w177808 w631487.symm
  have h13 : S.w579066 (a 1) ≤ S.w579066 (a 3) := by
    rw [← w631487]; exact Finset.le_sup (f := fun i => S.w579066 (a i)) (Finset.mem_univ 1)
  have w485272 : S.w579066 (a 2) = S.w579066 (a 3) := by
    have hs : S.w579066 (a 2 + a 3) < S.w579066 (a 3) := by rw [w066416, hbs, h3]; exact w387345
    have he : a 2 = (a 2 + a 3) - a 3 := by ring
    conv_lhs => rw [he]
    exact Valuation.map_sub_eq_of_lt_right _ hs
  have w008549 : S.w579066 (3 : F) = 1 := by
    rw [show (3 : F) = 1 + 2 by norm_num]; exact Valuation.map_one_add_of_lt _ w503105
  have w485613 : S.w579066 (7 : F) = 1 := by
    rw [show (7 : F) = 1 + 2 * 3 by norm_num]
    apply Valuation.map_one_add_of_lt
    rw [map_mul, w008549, mul_one]; exact w503105
  have w351557 : S.w579066 c ≤ 1 := by
    rcases hc with h | h <;> rw [h]
    · simp
    · rw [map_div₀, map_one, w485613, div_one]
  have he : ∀ g, S.w579066 (S.δ d g - S.δ0 g - φ * D g) ≤ S.w579066 2 * S.w579066 g := hφ
  have hB := w339171 D S.w579066 (S.δ d) S.δ0 φ c a (ha 0) (ha 1) (ha 3) w279899 he w351557 ht
  set c' : F := if S.w579066 (a 0) < S.w579066 (a 1) then 1 / 7 else 1 with hc'
  have w036250 : S.w579066 c' ≤ 1 := by
    rw [hc']; split_ifs
    · rw [map_div₀, map_one, w485613, div_one]
    · rw [map_one]
  have hQ : S.w579066 (D (w563421 D a) / lam D a) ≤ max (S.w579066 (v930430 D a c')) (S.w579066 (w563421 D a)) := by
    have hq : D (w563421 D a) / lam D a = v930430 D a c' - w563421 D a - c' * w563421 D a ^ 2 := by unfold v930430; ring
    rw [hq]
    apply Valuation.map_sub_le _ (Valuation.map_sub_le _ (le_max_left _ _) (le_max_right _ _))
    rw [map_mul, map_pow, pow_two]
    calc S.w579066 c' * (S.w579066 (w563421 D a) * S.w579066 (w563421 D a)) ≤ 1 * (S.w579066 (w563421 D a) * 1) :=
          mul_le_mul' w036250 (mul_le_mul' le_rfl ht)
      _ = S.w579066 (w563421 D a) := by rw [one_mul, mul_one]
      _ ≤ _ := le_max_right _ _

  set c0 : F := if S.w579066 (a 0) < S.w579066 (a 1) then 1 / 7 else 0 with hc0
  have w587859 : S.w579066 2 ^ 4 * Θ ^ 2 ≤
      S.w579066 (a 0) * S.w579066 (a 1) * S.w579066 (w281531 D S.δ0 a c0) ^ 4 / S.w579066 (a 3) ^ 2 := by
    have := w107008; unfold w822701 at this; rw [w631487, map_mul, map_mul, map_pow] at this; exact this
  have w421213 : S.w579066 2 ≠ 0 := (Valuation.ne_zero_iff _).2 w279899
  have hwa : ∀ i, S.w579066 (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (ha i)
  have w437627 : w281531 D S.δ0 a c0 ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_pow (by norm_num), mul_zero, zero_div] at w587859
    exact mul_ne_zero (pow_ne_zero _ w421213) (pow_ne_zero _ hθ) (le_antisymm w587859 zero_le)
  have hwy : S.w579066 (w281531 D S.δ0 a c0) ≠ 0 := (Valuation.ne_zero_iff _).2 w437627
  have w290384 := (w113966 (by simp [w421213, hθ]) (by simp [hwa, hwy])
    (w179371 (w415659 (S.w342915 _) _) (w415659 w003906 _))
    (w608955 (w179371 (w179371 (S.w342915 _) (S.w342915 _))
      (w415659 (S.w342915 _) _)) (w415659 (S.w342915 _) _))).1 w587859
  rw [w040944 (pow_ne_zero _ w421213) (pow_ne_zero _ hθ), w436109 w421213,
    w436109 hθ, w102664 (by simp [hwa, hwy]) (pow_ne_zero _ (hwa 3)),
    w040944 (by simp [hwa]) (pow_ne_zero _ hwy), w040944 (hwa 0) (hwa 1),
    w436109 hwy, w436109 (hwa 3)] at w290384
  have w342257 : w553964 (S.w579066 2) < 0 := by
    have := (w649954 w421213 one_ne_zero (S.w342915 _) w291038).1 w503105
    rwa [w094607] at this
  have w373074 : w553964 Θ < 0 := w109515 hθ w003906 w258792
  have w940575 : w553964 (S.w579066 (a 0)) ≤ w553964 (S.w579066 (a 1)) :=
    (w113966 (hwa 0) (hwa 1) (S.w342915 _) (S.w342915 _)).1 w254759
  have w344880 : w553964 (S.w579066 (a 1)) ≤ w553964 (S.w579066 (a 3)) :=
    (w113966 (hwa 1) (hwa 3) (S.w342915 _) (S.w342915 _)).1 h13
  have hK2 : S.w579066 2 * S.w579066 (v930430 D a c') < S.w579066 (w281531 D S.δ0 a c0) := by
    by_cases w333658 : v930430 D a c' = 0
    · rw [w333658, map_zero, mul_zero]; exact zero_lt_iff.2 hwy
    have hwz : S.w579066 (v930430 D a c') ≠ 0 := (Valuation.ne_zero_iff _).2 w333658
    have hZ' : S.w579066 (a 0) * S.w579066 (a 1) * S.w579066 (a 3) * S.w579066 (v930430 D a c') ^ 4 / S.w579066 (a 3) ^ 3 ≤
        S.w579066 2 ^ 4 * Θ ^ 2 := by
      have := w718250; unfold w574720 at this
      rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, w485272] at this
      exact this
    have w631137 := (w113966 (by simp [hwa, hwz])
      (mul_ne_zero (pow_ne_zero _ w421213) (pow_ne_zero _ hθ))
      (w608955 (w179371 (w179371 (w179371 (S.w342915 _)
        (S.w342915 _)) (S.w342915 _)) (w415659 (S.w342915 _) _)) (w415659 (S.w342915 _) _))
      (w179371 (w415659 (S.w342915 _) _)
        (w415659 w003906 _))).1 hZ'
    rw [w102664 (by simp [hwa, hwz]) (pow_ne_zero _ (hwa 3)),
      w040944 (by simp [hwa]) (pow_ne_zero _ hwz),
      w040944 (by simp [hwa]) (hwa 3), w040944 (hwa 0) (hwa 1),
      w436109 hwz, w436109 (hwa 3),
      w040944 (pow_ne_zero _ w421213) (pow_ne_zero _ hθ),
      w436109 w421213, w436109 hθ] at w631137
    rw [w649954 (mul_ne_zero w421213 hwz) hwy (w179371 (S.w342915 _) (S.w342915 _))
      (S.w342915 _), w040944 w421213 hwz]
    push_cast at w290384 w631137
    nlinarith
  have hK1 : S.w579066 2 * S.w579066 (w563421 D a) < S.w579066 (w281531 D S.δ0 a c0) := by
    by_cases w846707 : w563421 D a = 0
    · rw [w846707, map_zero, mul_zero]; exact zero_lt_iff.2 hwy
    have hwt : S.w579066 (w563421 D a) ≠ 0 := (Valuation.ne_zero_iff _).2 w846707
    have w404670 : w553964 (S.w579066 (w563421 D a)) ≤ 0 := by
      have := (w113966 hwt one_ne_zero (S.w342915 _) w291038).1 ht
      rwa [w094607] at this
    rw [map_mul, map_div₀, map_pow, map_div₀] at hc3
    have hL : w553964 (S.w579066 (a 0) / S.w579066 (a 1) * S.w579066 (w563421 D a) ^ 7) =
        w553964 (S.w579066 (a 0)) - w553964 (S.w579066 (a 1)) + 7 * w553964 (S.w579066 (w563421 D a)) := by
      rw [w040944 (div_ne_zero (hwa 0) (hwa 1)) (pow_ne_zero _ hwt),
        w102664 (hwa 0) (hwa 1), w436109 hwt]
      push_cast; ring
    have w563586 : w875373 (S.w579066 (a 0) / S.w579066 (a 1) * S.w579066 (w563421 D a) ^ 7) = 0 :=
      w179371 (w608955 (S.w342915 _) (S.w342915 _)) (w415659 (S.w342915 _) _)
    have w607361 : S.w579066 (a 0) / S.w579066 (a 1) * S.w579066 (w563421 D a) ^ 7 ≠ 0 :=
      mul_ne_zero (div_ne_zero (hwa 0) (hwa 1)) (pow_ne_zero _ hwt)
    have w869464 : w553964 (S.w579066 (a 0)) - w553964 (S.w579066 (a 1)) + 7 * w553964 (S.w579066 (w563421 D a)) ≤
        7 * w553964 (S.w579066 2) + 4 * w553964 Θ - 3 * (w553964 (S.w579066 (a 1)) - w553964 (S.w579066 (a 3))) ∨
        w553964 (S.w579066 (a 0)) - w553964 (S.w579066 (a 1)) + 7 * w553964 (S.w579066 (w563421 D a)) ≤ 7 * w553964 Θ := by
      rcases le_max_iff.1 hc3 with h | h
      · left
        have hx : S.w579066 (a 1) / S.w579066 (a 3) ≠ 0 := div_ne_zero (hwa 1) (hwa 3)
        have hr : S.w579066 2 ^ 7 * Θ ^ 4 / (S.w579066 (a 1) / S.w579066 (a 3)) ^ 3 ≠ 0 :=
          div_ne_zero (mul_ne_zero (pow_ne_zero _ w421213) (pow_ne_zero _ hθ)) (pow_ne_zero _ hx)
        have hg := (w113966 w607361 hr w563586 (w608955 (w179371
          (w415659 (S.w342915 _) _) (w415659 w003906 _))
          (w415659 (w608955 (S.w342915 _) (S.w342915 _)) _))).1 h
        rw [hL, w102664 (mul_ne_zero (pow_ne_zero _ w421213) (pow_ne_zero _ hθ))
          (pow_ne_zero _ hx), w040944 (pow_ne_zero _ w421213) (pow_ne_zero _ hθ),
          w436109 w421213, w436109 hθ, w436109 hx,
          w102664 (hwa 1) (hwa 3)] at hg
        push_cast at hg
        linarith
      · right
        have hg := (w113966 w607361 (pow_ne_zero _ hθ) w563586 (w415659 w003906 _)).1 h
        rw [hL, w436109 hθ] at hg
        push_cast at hg
        linarith
    rw [w649954 (mul_ne_zero w421213 hwt) hwy (w179371 (S.w342915 _) (S.w342915 _))
      (S.w342915 _), w040944 w421213 hwt]
    push_cast at w290384
    rcases w869464 with h | h <;> nlinarith
  have hlt : ∀ x, x ≤ max (S.w579066 (v930430 D a c')) (S.w579066 (w563421 D a)) →
      S.w579066 2 * x < S.w579066 (w281531 D S.δ0 a c0) := fun x hx => by
    rcases le_max_iff.1 hx with h | h
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) hK2
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl h) hK1
  have hdiff := lt_of_le_of_lt hB (hlt _ (max_le (le_max_right _ _) hQ))
  exact w425041 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 w713276)) hwy
    (by rw [S.w342915, S.w342915]) hdiff

theorem w054177 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) {b : Fin 4 → F} (hb : b ∈ [u, w023256 u]) :
    ∀ j, b j ≠ 0 := by
  rcases List.mem_cons.1 hb with h | h
  · rw [h]; exact hu.ne
  · rw [List.mem_singleton.1 h]
    intro j
    fin_cases j <;> simp [w023256, hu.ne]

theorem w646127 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (S : v895175 2 K F D) {L Θ : Γ}
    (hN : w582286 u S L Θ) (w512847 : w526652 u S Θ) (hY : w749538 u S Θ) (hM : ¬ w492574 u S) {b : Fin 4 → F}
    (hb : b ∈ [u, w023256 u]) (hmax : w680947 D S.w579066 S.δ0 b = w580876 D S.w579066 S.δ0 u) (d : S.Dir)
        (h3 : S.w579066 (w859662 S.w579066 b 3) = n746359 S.w579066 u) (hz : w476996 D S.w579066 u = w574720 D S.w579066 (w859662 S.w579066 b))
    (hs : w859662 (S.w d) b = w859662 S.w579066 b)
        (hc : (S.w d (w859662 S.w579066 b 0) < S.w d (w859662 S.w579066 b 1) ↔ S.w579066 (w859662 S.w579066 b 0) < S.w579066 (w859662 S.w579066 b
        1)))
    (ht : S.w579066 (w563421 D (w859662 S.w579066 b)) ≤ 1) :
    S.w d (w859662 (S.w d) b 0 * w859662 (S.w d) b 1 * w281531 D (S.δ d) (w859662 (S.w d) b)
      (if S.w d (w859662 (S.w d) b 0) < S.w d (w859662 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (w859662 S.w579066 b 0 * w859662 S.w579066 b 1 * w281531 D S.δ0 (w859662 S.w579066 b)
      (if S.w579066 (w859662 S.w579066 b 0) < S.w579066 (w859662 S.w579066 b 1) then 1 / 7 else 0) ^ 4) := by
  have hB : ∀ j, w859662 S.w579066 b j ≠ 0 := fun j => by unfold w859662; exact w054177 hu hb _
  rw [hs]
  have hif : (if S.w d (w859662 S.w579066 b 0) < S.w d (w859662 S.w579066 b 1) then (1 / 7 : F) else 0) =
      (if S.w579066 (w859662 S.w579066 b 0) < S.w579066 (w859662 S.w579066 b 1) then (1 / 7 : F) else 0) := by
    exact if_congr hc rfl rfl
  rw [hif]
  have hc' : (if S.w579066 (w859662 S.w579066 b 0) < S.w579066 (w859662 S.w579066 b 1) then (1 / 7 : F) else 0) = 0 ∨
      (if S.w579066 (w859662 S.w579066 b 0) < S.w579066 (w859662 S.w579066 b 1) then (1 / 7 : F) else 0) = 1 / 7 := by
    split_ifs <;> simp
  by_cases w183632 : w281531 D (S.δ d) (w859662 S.w579066 b)
      (if S.w579066 (w859662 S.w579066 b 0) < S.w579066 (w859662 S.w579066 b 1) then (1 / 7 : F) else 0) =
      w281531 D S.δ0 (w859662 S.w579066 b) (if S.w579066 (w859662 S.w579066 b 0) < S.w579066 (w859662 S.w579066 b 1) then (1 / 7 : F) else 0)
  · rw [w183632]
  have hD := w706432 hu S hN w512847 hY hM hb hmax d h3 hz ht _ hc' w183632
  have w279899 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have w597482 : w281531 D S.δ0 (w859662 S.w579066 b)
      (if S.w579066 (w859662 S.w579066 b 0) < S.w579066 (w859662 S.w579066 b 1) then (1 / 7 : F) else 0) ≠ 0 := by
    intro h0
    have h1 := hY.1
    rw [← hmax] at h1
    unfold w680947 w822701 at h1
    rw [h0] at h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, map_zero,
      zero_div] at h1
    have h2 : S.w579066 2 ^ 4 * Θ ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 w279899)) (pow_ne_zero _ hN.2.2.1)
    exact h2 (le_antisymm h1 zero_le)
  exact w943752 S d _ _ _ (mul_ne_zero (hB 0) (hB 1)) w597482 hD

theorem w334379 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a * b) = w553964 a + w553964 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold w553964
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem w808273 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w553964 (a ^ n) = n * w553964 a := by
  induction n with
  | zero => simp [w094607]
  | succ n ih =>
    rw [pow_succ, w334379 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

theorem w069649 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a / b) = w553964 a - w553964 b := by
  have h := w334379 (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at h
  linarith

theorem w849247 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : w553964 a ≤ w553964 b := by
  by_contra h'
  exact absurd h (not_le.2 (w982526 ha (not_le.1 h')))

theorem w091050 {F : Type} [Field F] (w : Valuation F Γ) {u b : Fin 4 → F}
    (hu : ∀ i, u i ≠ 0) (hb : b ∈ [u, w023256 u]) (i : Fin 4) : w859662 w b i ≠ 0 := by
  have hb' : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [w023256, hu]
  unfold w859662
  simp only [Function.comp_apply]
  exact hb' _

theorem w497621 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (w859662 w b 0) ≤ w (w859662 w b 1) := by
  unfold w859662
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h3 : w (b 3) < w (b 2) <;>
    simp [h1, h3, Equiv.swap_apply_def]
  all_goals first | exact le_of_lt h1 | exact not_lt.1 h1

theorem w536195 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) : w 7 = 1 := by
  have h3 : w 3 = 1 := by
    have h : (3 : F) = 1 + 2 := by norm_num
    rw [h]; exact Valuation.map_one_add_of_lt w h2
  have w911673 : w 6 < 1 := by
    have h : (6 : F) = 2 * 3 := by norm_num
    rw [h, map_mul, h3, mul_one]; exact h2
  have h : (7 : F) = 1 + 6 := by norm_num
  rw [h]; exact Valuation.map_one_add_of_lt w w911673


theorem w574309 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (S : v895175 2 K F D) {L Θ : Γ}
    (hN : w582286 u S L Θ) (w512847 : w526652 u S Θ) (hY : w749538 u S Θ) (hM : ¬ w492574 u S) {b : Fin 4 → F}
    (hb : b ∈ [u, w023256 u]) (hmax : w680947 D S.w579066 S.δ0 b = w580876 D S.w579066 S.δ0 u) (d : S.Dir)
        (h3 : S.w579066 (w859662 S.w579066 b 3) = n746359 S.w579066 u) (hz : w476996 D S.w579066 u = w574720 D S.w579066 (w859662 S.w579066 b))
    (hs : w859662 (S.w d) b = w859662 S.w579066 b)
        (hc : ¬ (S.w d (w859662 S.w579066 b 0) < S.w d (w859662 S.w579066 b 1) ↔ S.w579066 (w859662 S.w579066 b 0) < S.w579066 (w859662 S.w579066
        b 1))) :
    S.w d (w859662 (S.w d) b 0 * w859662 (S.w d) b 1 * w281531 D (S.δ d) (w859662 (S.w d) b)
      (if S.w d (w859662 (S.w d) b 0) < S.w d (w859662 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (w859662 S.w579066 b 0 * w859662 S.w579066 b 1 * w281531 D S.δ0 (w859662 S.w579066 b)
      (if S.w579066 (w859662 S.w579066 b 0) < S.w579066 (w859662 S.w579066 b 1) then 1 / 7 else 0) ^ 4) := by
  have w713276 : ∀ i, w859662 S.w579066 b i ≠ 0 := w091050 S.w579066 hu.ne hb
  have w573381 : ∀ i, S.w579066 (w859662 S.w579066 b i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (w713276 i)
  have w635673 := w497621 S.w579066 b
  have w039105 : S.w579066 (w859662 S.w579066 b 0) = S.w579066 (w859662 S.w579066 b 1) := by
    by_contra h
    have hlt := lt_of_le_of_ne w635673 h
    have w378363 : S.w d (w859662 S.w579066 b 0) < S.w d (w859662 S.w579066 b 1) := by
      apply w982526 ((Valuation.ne_zero_iff _).2 (w713276 1))
      rw [S.size, S.size]
      exact w425041 (w573381 0) (w573381 1) (by rw [S.w342915, S.w342915]) hlt
    exact hc ⟨fun _ => hlt, fun _ => w378363⟩
  have w143865 : ¬ S.w579066 (w859662 S.w579066 b 0) < S.w579066 (w859662 S.w579066 b 1) := by rw [w039105]; exact lt_irrefl _
  have w378363 : S.w d (w859662 S.w579066 b 0) < S.w d (w859662 S.w579066 b 1) := by
    by_contra h
    exact hc ⟨fun h' => absurd h' h, fun h' => absurd h' w143865⟩
  rw [hs, ite_eq_left w378363, ite_eq_right w143865]
  have hnA : n746359 S.w579066 (w859662 S.w579066 b) = n746359 S.w579066 u := w509598 S.w579066 u b hb
  have w677075 : S.w579066 (w859662 S.w579066 b 3) = n746359 S.w579066 (w859662 S.w579066 b) := by rw [hnA]; exact h3
  have w177808 : w960669 D S.w579066 S.δ0 (w859662 S.w579066 b) Θ := by
    have w313416 := hN.2.2.2.2.2.1
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact w313416.2.2.1
    · rw [List.mem_singleton.1 h, w783618]; exact w313416.2.2.2
  obtain ⟨hc1, -, hc3, w148024, -⟩ := w177808 w677075
  have w500833 : S.w579066 2 ^ 4 * Θ ^ 2 ≤
      S.w579066 (w859662 S.w579066 b 0 * w859662 S.w579066 b 1 * w281531 D S.δ0 (w859662 S.w579066 b) 0 ^ 4) /
        n746359 S.w579066 (w859662 S.w579066 b) ^ 2 := by
    have h := hY.1
    rw [← hmax] at h
    unfold w680947 w822701 at h
    rwa [ite_eq_right w143865] at h
  have h2 : S.w579066 2 < 1 := by
    have h := S.small
    simpa using h
  have w279899 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have w739633 : S.w579066 2 ≠ 0 := (Valuation.ne_zero_iff _).2 w279899
  have hΘ : Θ ≠ 0 := hN.2.2.1
  have h7 : S.w579066 7 = 1 := w536195 S.w579066 h2
  have w597482 : w281531 D S.δ0 (w859662 S.w579066 b) 0 ≠ 0 := by
    intro h0
    have w918091 : S.w579066 (w859662 S.w579066 b 0 * w859662 S.w579066 b 1 * w281531 D S.δ0 (w859662 S.w579066 b) 0 ^ 4) /
        n746359 S.w579066 (w859662 S.w579066 b) ^ 2 = 0 := by
      rw [h0, zero_pow (by norm_num), mul_zero, map_zero, zero_div]
    rw [w918091] at w500833
    exact mul_ne_zero (pow_ne_zero _ w739633) (pow_ne_zero _ hΘ) (le_antisymm w500833 zero_le)
  have w279063 : S.w579066 (w281531 D S.δ0 (w859662 S.w579066 b) 0) ≠ 0 := (Valuation.ne_zero_iff _).2 w597482
  have hr1 : S.w579066 (w859662 S.w579066 b 0 / w859662 S.w579066 b 1) = 1 := by rw [map_div₀, w039105, div_self (w573381 1)]
  have hx0 : S.w579066 (w859662 S.w579066 b 1 / w859662 S.w579066 b 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (div_ne_zero (w713276 1) (w713276 3))
  have w735945 : w553964 (S.w579066 2) < 0 := by
    have h := w425041 w739633 one_ne_zero (by rw [S.w342915, w291038]) h2
    rwa [w094607] at h
  have w083298 : w553964 Θ < 0 := w109515 hΘ hN.2.2.2.1 hN.2.2.2.2.1
  have w169761 : w553964 Θ ≤ w553964 (S.w579066 (w859662 S.w579066 b 1 / w859662 S.w579066 b 3)) := w849247 hΘ hc1
  have w164232 : w553964 (S.w579066 (w859662 S.w579066 b 1 / w859662 S.w579066 b 3)) =
      w553964 (S.w579066 (w859662 S.w579066 b 1)) - w553964 (S.w579066 (w859662 S.w579066 b 3)) := by
    rw [map_div₀, w069649 (w573381 1) (w573381 3)]
  have w502810 : w553964 (S.w579066 (w859662 S.w579066 b 1)) ≤ w553964 (S.w579066 (w859662 S.w579066 b 3)) := by
    apply w849247 (w573381 1)
    rw [w677075]
    exact Finset.le_sup (f := fun i => S.w579066 (w859662 S.w579066 b i)) (Finset.mem_univ 1)
  have w538616 : w553964 (S.w579066 (w859662 S.w579066 b 0)) = w553964 (S.w579066 (w859662 S.w579066 b 1)) := by rw [w039105]
  have w829584 : 4 * w553964 (S.w579066 2) + 2 * w553964 Θ ≤ w553964 (S.w579066 (w859662 S.w579066 b 0)) + w553964 (S.w579066 (w859662 S.w579066 b 1)) +
      4 * w553964 (S.w579066 (w281531 D S.δ0 (w859662 S.w579066 b) 0)) - 2 * w553964 (S.w579066 (w859662 S.w579066 b 3)) := by
    rw [← w677075, map_mul, map_mul, map_pow] at w500833
    have L := w849247 (mul_ne_zero (pow_ne_zero 4 w739633) (pow_ne_zero 2 hΘ)) w500833
    rw [w334379 (pow_ne_zero 4 w739633) (pow_ne_zero 2 hΘ), w808273 w739633,
      w808273 hΘ, w069649 (mul_ne_zero (mul_ne_zero (w573381 0) (w573381 1))
      (pow_ne_zero 4 w279063)) (pow_ne_zero 2 (w573381 3)), w334379 (mul_ne_zero (w573381 0) (w573381 1))
      (pow_ne_zero 4 w279063), w334379 (w573381 0) (w573381 1), w808273 w279063,
      w808273 (w573381 3)] at L
    push_cast at L
    linarith
  rw [map_mul, hr1, one_mul, map_pow] at hc3
  rw [map_mul, map_pow, hr1, one_pow, one_mul, map_pow] at w148024
  have Lt : w563421 D (w859662 S.w579066 b) ≠ 0 →
      2 * w553964 (S.w579066 (w563421 D (w859662 S.w579066 b))) + w553964 (S.w579066 (w859662 S.w579066 b 1 / w859662 S.w579066 b 3)) < w553964 Θ ∧
      w553964 (S.w579066 (w563421 D (w859662 S.w579066 b))) < 0 := by
    intro hT
    have hT' : S.w579066 (w563421 D (w859662 S.w579066 b)) ≠ 0 := (Valuation.ne_zero_iff _).2 hT
    rcases le_max_iff.1 hc3 with h | h
    · have L := w849247 (pow_ne_zero 7 hT') h
      rw [w808273 hT', w069649 (mul_ne_zero (pow_ne_zero _ w739633)
        (pow_ne_zero _ hΘ)) (pow_ne_zero _ hx0), w334379 (pow_ne_zero _ w739633)
        (pow_ne_zero _ hΘ), w808273 w739633, w808273 hΘ,
        w808273 hx0] at L
      push_cast at L
      constructor <;> linarith
    · have L := w849247 (pow_ne_zero 7 hT') h
      rw [w808273 hT', w808273 hΘ] at L
      push_cast at L
      constructor <;> linarith
  have ht : S.w579066 (w563421 D (w859662 S.w579066 b)) ≤ 1 := by
    by_cases hT : w563421 D (w859662 S.w579066 b) = 0
    · rw [hT, map_zero]; exact zero_le
    apply le_of_lt
    apply w982526 one_ne_zero
    rw [w094607]
    exact (Lt hT).2
  have hX2 : S.w579066 (w281531 D S.δ0 (w859662 S.w579066 b) (1 / 7) - w281531 D S.δ0 (w859662 S.w579066 b) 0) <
      S.w579066 (w281531 D S.δ0 (w859662 S.w579066 b) 0) := by
    have he : w281531 D S.δ0 (w859662 S.w579066 b) (1 / 7) - w281531 D S.δ0 (w859662 S.w579066 b) 0 =
        2 / 7 * (w563421 D (w859662 S.w579066 b) * w721339 D S.δ0 (w859662 S.w579066 b)) := by
      unfold w281531; ring
    rw [he]
    by_cases hT : w563421 D (w859662 S.w579066 b) = 0
    · rw [hT, zero_mul, mul_zero, map_zero]; exact zero_lt_iff.2 w279063
    by_cases w513829 : w721339 D S.δ0 (w859662 S.w579066 b) = 0
    · rw [w513829, mul_zero, mul_zero, map_zero]; exact zero_lt_iff.2 w279063
    have hT' : S.w579066 (w563421 D (w859662 S.w579066 b)) ≠ 0 := (Valuation.ne_zero_iff _).2 hT
    have hJ' : S.w579066 (w721339 D S.δ0 (w859662 S.w579066 b)) ≠ 0 := (Valuation.ne_zero_iff _).2 w513829
    have w387013 : w553964 (S.w579066 (w721339 D S.δ0 (w859662 S.w579066 b))) ≤ 0 := by
      rcases le_max_iff.1 w148024 with h | h
      · have L := w849247 (pow_ne_zero 14 hJ') h
        rw [w808273 hJ', w808273 w739633] at L
        push_cast at L
        linarith
      · have L := w849247 (pow_ne_zero 14 hJ') h
        rw [w808273 hJ', w094607] at L
        push_cast at L
        linarith
    have w581040 := (Lt hT).1
    apply w982526 w279063
    rw [map_mul, map_div₀, h7, div_one, map_mul, w334379 w739633 (mul_ne_zero hT' hJ'),
      w334379 hT' hJ']
    linarith
  have hD := fun w183632 => w706432 hu S hN w512847 hY hM hb hmax d h3 hz ht (1 / 7) (Or.inr rfl) w183632
  rw [ite_eq_right w143865] at hD
  have hX1 : S.w579066 (w281531 D (S.δ d) (w859662 S.w579066 b) (1 / 7) - w281531 D S.δ0 (w859662 S.w579066 b) (1 / 7)) <
      S.w579066 (w281531 D S.δ0 (w859662 S.w579066 b) 0) := by
    by_cases w183632 : w281531 D (S.δ d) (w859662 S.w579066 b) (1 / 7) = w281531 D S.δ0 (w859662 S.w579066 b) (1 / 7)
    · rw [w183632, sub_self, map_zero]; exact zero_lt_iff.2 w279063
    · exact w982526 w279063 (hD w183632)
  by_cases w294601 : w281531 D (S.δ d) (w859662 S.w579066 b) (1 / 7) - w281531 D S.δ0 (w859662 S.w579066 b) 0 = 0
  · rw [sub_eq_zero.1 w294601]
  have hsum : w281531 D (S.δ d) (w859662 S.w579066 b) (1 / 7) - w281531 D S.δ0 (w859662 S.w579066 b) 0 =
      (w281531 D (S.δ d) (w859662 S.w579066 b) (1 / 7) - w281531 D S.δ0 (w859662 S.w579066 b) (1 / 7)) +
      (w281531 D S.δ0 (w859662 S.w579066 b) (1 / 7) - w281531 D S.δ0 (w859662 S.w579066 b) 0) := by ring
  have hlt : S.w579066 (w281531 D (S.δ d) (w859662 S.w579066 b) (1 / 7) - w281531 D S.δ0 (w859662 S.w579066 b) 0) <
      S.w579066 (w281531 D S.δ0 (w859662 S.w579066 b) 0) := by
    rw [hsum]
    exact Valuation.map_add_lt _ hX1 hX2
  exact w943752 S d _ _ _ (mul_ne_zero (w713276 0) (w713276 1)) w597482
    (w425041 ((Valuation.ne_zero_iff _).2 w294601) w279063 (by rw [S.w342915, S.w342915]) hlt)

theorem w842774 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a * b) = w553964 a + w553964 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold w553964
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem w723002 {a : Γ} (ha : a ≠ 0) : w553964 a⁻¹ = -w553964 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [← WithZero.coe_inv]
  unfold w553964
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem w126419 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a / b) = w553964 a - w553964 b := by
  rw [div_eq_mul_inv, w842774 ha (inv_ne_zero hb), w723002 hb, sub_eq_add_neg]

theorem w870162 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w553964 (a ^ n) = n * w553964 a := by
  induction n with
  | zero => simp [w094607]
  | succ n ih =>
    rw [pow_succ, w842774 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem w128827 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : w553964 a ≤ w553964 b := by
  have hb : b ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.2 ha) h).ne'
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  unfold w553964
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | ⟨h, -⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem w902642 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) (hl : lam D a ≠ 0)
    (ht : 1 + w563421 D a ≠ 0) :
    lam D (a ∘ swap (0 : Fin 4) 1) = lam D a * (1 + w563421 D a) ∧
    w563421 D (a ∘ swap (0 : Fin 4) 1) = -w563421 D a / (1 + w563421 D a) ∧
    D (w563421 D (a ∘ swap (0 : Fin 4) 1)) = -D (w563421 D a) / (1 + w563421 D a) ^ 2 := by
  have w706330 : D (a 1 / a 3) = lam D a * (a 1 / a 3) := by
    simp only [lam, v407895]; field_simp
  have w105040 : D (a 0 / a 1) = w563421 D a * lam D a * (a 0 / a 1) := by
    simp only [w563421, v407895]; field_simp
  have e1 : (a ∘ swap (0 : Fin 4) 1) 1 / (a ∘ swap (0 : Fin 4) 1) 3 = a 0 / a 1 * (a 1 / a 3) := by
    simp [swap_apply_of_ne_of_ne]; field_simp
  have e0 : (a ∘ swap (0 : Fin 4) 1) 0 / (a ∘ swap (0 : Fin 4) 1) 1 = (a 0 / a 1)⁻¹ := by
    simp
  have hl' : lam D (a ∘ swap (0 : Fin 4) 1) = lam D a * (1 + w563421 D a) := by
    rw [show lam D (a ∘ swap (0 : Fin 4) 1) = D ((a ∘ swap (0 : Fin 4) 1) 1 /
      (a ∘ swap (0 : Fin 4) 1) 3) / ((a ∘ swap (0 : Fin 4) 1) 1 / (a ∘ swap (0 : Fin 4) 1) 3)
      from rfl, e1, Derivation.leibniz, smul_eq_mul, smul_eq_mul, w706330, w105040]
    field_simp
  have ht' : w563421 D (a ∘ swap (0 : Fin 4) 1) = -w563421 D a / (1 + w563421 D a) := by
    rw [show w563421 D (a ∘ swap (0 : Fin 4) 1) = D ((a ∘ swap (0 : Fin 4) 1) 0 /
      (a ∘ swap (0 : Fin 4) 1) 1) / ((a ∘ swap (0 : Fin 4) 1) 0 / (a ∘ swap (0 : Fin 4) 1) 1) /
      lam D (a ∘ swap (0 : Fin 4) 1) from rfl, e0, hl', Derivation.leibniz_inv, smul_eq_mul, w105040]
    field_simp
  refine ⟨hl', ht', ?_⟩
  rw [ht', neg_div, map_neg, Derivation.leibniz_div, map_add, Derivation.map_one_eq_zero,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem w696426 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hε : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (c : Fin 4 → F) (h0 : c 0 ≠ 0)
    (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) (hl : lam D c ≠ 0) (h2 : (2 : F) ≠ 0) (k : F) (hk : w k ≤ 1)
    (ht : w (w563421 D c) ≤ 1) :
    w (w281531 D δ' c k - w281531 D δ c k) ≤ w 2 * max (w (w563421 D c)) (w (D (w563421 D c) / lam D c)) := by
  obtain ⟨e, he, hb⟩ : ∃ e : F → F, (∀ y, δ' y = δ y + φ * D y + e y) ∧
      ∀ y, w (e y) ≤ w 2 * w y :=
    ⟨fun y => δ' y - δ y - φ * D y, fun y => by ring, hε⟩
  have w706330 : D (c 1 / c 3) = lam D c * (c 1 / c 3) := by
    simp only [lam, v407895]; field_simp
  have w105040 : D (c 0 / c 1) = w563421 D c * lam D c * (c 0 / c 1) := by
    simp only [w563421, v407895]; field_simp
  have hg : c 0 / c 1 ≠ 0 := div_ne_zero h0 h1
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have key : w281531 D δ' c k - w281531 D δ c k = e (w563421 D c) - e (c 1 / c 3) / (c 1 / c 3) *
      (D (w563421 D c) / lam D c) + k * w563421 D c * (e (c 0 / c 1) / (c 0 / c 1) -
      e (c 1 / c 3) / (c 1 / c 3) * w563421 D c) := by
    simp only [w281531, w721339, w403562, symbol, he, w706330, w105040]
    field_simp
    ring
  rw [key]
  have w956954 : w (e (c 1 / c 3) / (c 1 / c 3)) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hh))]; exact hb _
  have w774495 : w (e (c 0 / c 1) / (c 0 / c 1)) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hg))]; exact hb _
  have hT : w 2 * w (w563421 D c) ≤ w 2 * max (w (w563421 D c)) (w (D (w563421 D c) / lam D c)) :=
    mul_le_mul' le_rfl (le_max_left _ _)
  apply Valuation.map_add_le
  · apply Valuation.map_sub_le
    · exact (hb _).trans hT
    · rw [map_mul]; exact mul_le_mul' w956954 (le_max_right _ _)
  · rw [map_mul, map_mul]
    have hs : w (e (c 0 / c 1) / (c 0 / c 1) - e (c 1 / c 3) / (c 1 / c 3) * w563421 D c) ≤ w 2 :=
      Valuation.map_sub_le _ w774495 (by
        rw [map_mul]; exact (mul_le_mul' w956954 ht).trans (le_of_eq (mul_one _)))
    calc w k * w (w563421 D c) * w (e (c 0 / c 1) / (c 0 / c 1) - e (c 1 / c 3) / (c 1 / c 3) * w563421 D c)
        ≤ 1 * w (w563421 D c) * w 2 := mul_le_mul' (mul_le_mul' hk le_rfl) hs
      _ = w 2 * w (w563421 D c) := by rw [one_mul, mul_comm]
      _ ≤ _ := hT

theorem w750843 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ) (a : Fin 4 → F) (h0 : a 0 ≠ 0)
    (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) (hl : lam D a ≠ 0) (h2 : (2 : F) ≠ 0) (w503105 : w 2 < 1)
    (w036058 : w 7 = 1) (hT : w (w563421 D a) < 1) (w513829 : w (w721339 D δ a) ≤ 1) :
    w (w281531 D δ (a ∘ swap (0 : Fin 4) 1) (1 / 7) + w281531 D δ a 0) ≤
      max (w (w281531 D δ a 0) * w (w563421 D a)) (w 2 * max (w (w563421 D a)) (w (D (w563421 D a) / lam D a))) := by
  have hX1 : w (1 + w563421 D a) = 1 := Valuation.map_one_add_of_lt _ hT
  have w966046 : 1 + w563421 D a ≠ 0 := by intro h; rw [h, map_zero] at hX1; exact zero_ne_one hX1
  obtain ⟨hl', ht', hD'⟩ := w902642 D a h0 h1 h3 hl w966046
  have h7 : (7 : F) ≠ 0 := by intro h; rw [h, map_zero] at w036058; exact zero_ne_one w036058
  have hg : a 0 / a 1 ≠ 0 := div_ne_zero h0 h1
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero h1 h3
  have w706330 : D (a 1 / a 3) = lam D a * (a 1 / a 3) := by simp only [lam, v407895]; field_simp
  have w105040 : D (a 0 / a 1) = w563421 D a * lam D a * (a 0 / a 1) := by
    simp only [w563421, v407895]; field_simp
  have w081924 := hδ.add
  have hmul := hδ.mul
  simp only [Nat.cast_ofNat] at w081924 hmul
  have w522544 : δ 0 = 0 := by
    have h' := w081924 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h'
    have h'' : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff _).1 (le_antisymm h' zero_le)
    linear_combination -h''
  have hδ1 : w (δ 1) ≤ w 2 := by
    have h' := hmul 1 1
    simp only [mul_one, one_mul, map_one] at h'
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h'
  obtain ⟨e1, he1, hb1⟩ : ∃ e1, δ (-w563421 D a / (1 + w563421 D a)) =
      e1 - δ (w563421 D a) / (1 + w563421 D a) ^ 2 ∧ w e1 ≤ w 2 * w (w563421 D a) := by
    have hwy : w (-w563421 D a / (1 + w563421 D a)) = w (w563421 D a) := by
      rw [map_div₀, Valuation.map_neg, hX1, div_one]
    have w793224 : -w563421 D a / (1 + w563421 D a) * (1 + w563421 D a) = -w563421 D a := by field_simp
    have m1 := hmul (-w563421 D a / (1 + w563421 D a)) (1 + w563421 D a)
    have a1 := w081924 (w563421 D a) (-w563421 D a)
    have a2 := w081924 1 (w563421 D a)
    rw [w793224, hwy, hX1, mul_one] at m1
    rw [add_neg_cancel, w522544, Valuation.map_neg, max_self] at a1
    rw [map_one, max_eq_left hT.le, mul_one] at a2
    refine ⟨δ (-w563421 D a / (1 + w563421 D a)) + δ (w563421 D a) / (1 + w563421 D a) ^ 2, by ring, ?_⟩
    generalize δ (-w563421 D a / (1 + w563421 D a)) = w738747 at m1 ⊢
    generalize δ (-w563421 D a) = w293545 at m1 a1 ⊢
    generalize δ (1 + w563421 D a) = w518352 at m1 a2 ⊢
    generalize δ (w563421 D a) = dX at a1 a2 ⊢
    generalize δ 1 = d1 at a2 hδ1 ⊢
    have key : w738747 + dX / (1 + w563421 D a) ^ 2 = -((0 - dX - w293545) + -w563421 D a / (1 + w563421 D a) * d1 +
        -w563421 D a / (1 + w563421 D a) * (w518352 - d1 - dX) + (w293545 - -w563421 D a / (1 + w563421 D a) * w518352 -
        (1 + w563421 D a) * w738747)) / (1 + w563421 D a) := by
      field_simp; ring
    rw [key, map_div₀, hX1, div_one, Valuation.map_neg]
    have hB : w 2 * w (w563421 D a) = w (w563421 D a) * w 2 := mul_comm _ _
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    · exact a1
    · rw [map_mul, hwy, hB]; exact mul_le_mul' le_rfl hδ1
    · rw [map_mul, hwy, hB]; exact mul_le_mul' le_rfl a2
    · exact m1
  obtain ⟨e2, w441559, hb2⟩ : ∃ e2, δ (a 0 / a 1 * (a 1 / a 3)) = (e2 + δ (a 0 / a 1) / (a 0 / a 1) +
      δ (a 1 / a 3) / (a 1 / a 3)) * (a 0 / a 1 * (a 1 / a 3)) ∧ w e2 ≤ w 2 := by
    have m := hmul (a 0 / a 1) (a 1 / a 3)
    refine ⟨(δ (a 0 / a 1 * (a 1 / a 3)) - a 0 / a 1 * δ (a 1 / a 3) -
      a 1 / a 3 * δ (a 0 / a 1)) / (a 0 / a 1 * (a 1 / a 3)), by field_simp; ring, ?_⟩
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (mul_ne_zero hg hh))),
      map_mul, mul_comm (w 2)]
    exact m.trans (le_of_eq (mul_comm _ _))
  obtain ⟨w694113, w166399, w924906⟩ : ∃ w694113, δ (a 0 / a 1)⁻¹ = (w694113 - δ (a 0 / a 1) / (a 0 / a 1)) *
      (a 0 / a 1)⁻¹ ∧ w w694113 ≤ w 2 := by
    have m := hmul (a 0 / a 1) (a 0 / a 1)⁻¹
    rw [mul_inv_cancel₀ hg, map_inv₀, mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 hg),
      mul_one] at m
    refine ⟨δ 1 - (δ 1 - a 0 / a 1 * δ (a 0 / a 1)⁻¹ - (a 0 / a 1)⁻¹ * δ (a 0 / a 1)),
      by field_simp; ring, ?_⟩
    exact Valuation.map_sub_le _ hδ1 m
  have w791086 : (a ∘ swap (0 : Fin 4) 1) 1 / (a ∘ swap (0 : Fin 4) 1) 3 =
      a 0 / a 1 * (a 1 / a 3) := by
    simp [swap_apply_of_ne_of_ne]; field_simp
  have w235375 : (a ∘ swap (0 : Fin 4) 1) 0 / (a ∘ swap (0 : Fin 4) 1) 1 = (a 0 / a 1)⁻¹ := by simp
  have hyc : w281531 D δ (a ∘ swap (0 : Fin 4) 1) (1 / 7) = δ (w563421 D (a ∘ swap (0 : Fin 4) 1)) -
      δ (a 0 / a 1 * (a 1 / a 3)) / (a 0 / a 1 * (a 1 / a 3)) * D (w563421 D (a ∘ swap (0 : Fin 4) 1)) /
      lam D (a ∘ swap (0 : Fin 4) 1) + 1 / 7 * w563421 D (a ∘ swap (0 : Fin 4) 1) * 2 *
      (symbol D δ (a 0 / a 1)⁻¹ (a 0 / a 1 * (a 1 / a 3)) / 2 /
        lam D (a ∘ swap (0 : Fin 4) 1)) := by
    simp only [w281531, w721339, w403562]; rw [w791086, w235375]
  have key : w281531 D δ (a ∘ swap (0 : Fin 4) 1) (1 / 7) + w281531 D δ a 0 =
      w281531 D δ a 0 * (w563421 D a * (2 + w563421 D a) / (1 + w563421 D a) ^ 2) +
      2 * w721339 D δ a * (D (w563421 D a) / lam D a / (1 + w563421 D a) + w563421 D a / 7) / (1 + w563421 D a) ^ 2 +
      (e1 + e2 * (D (w563421 D a) / lam D a) / (1 + w563421 D a) ^ 3 +
        1 / 7 * (-w563421 D a / (1 + w563421 D a)) * (w694113 + e2 * w563421 D a / (1 + w563421 D a))) := by
    rw [hyc]
    simp only [symbol]
    rw [hD', ht', hl', he1, w441559, w166399, Derivation.leibniz, Derivation.leibniz_inv]
    simp only [smul_eq_mul]
    rw [w706330, w105040]
    simp only [w281531, w721339, w403562, symbol, w706330, w105040]
    field_simp
    ring
  rw [key]
  have hw1 : ∀ n : ℕ, w ((1 + w563421 D a) ^ n) = 1 := fun n => by rw [map_pow, hX1, one_pow]
  have hB : w 2 * w (w563421 D a) ≤ w 2 * max (w (w563421 D a)) (w (D (w563421 D a) / lam D a)) :=
    mul_le_mul' le_rfl (le_max_left _ _)
  have w898619 : w 2 * w (D (w563421 D a) / lam D a) ≤
      w 2 * max (w (w563421 D a)) (w (D (w563421 D a) / lam D a)) :=
    mul_le_mul' le_rfl (le_max_right _ _)
  have w299581 : w (1 / 7 : F) = 1 := by rw [map_div₀, map_one, w036058, div_one]
  have w660390 : w (-w563421 D a / (1 + w563421 D a)) = w (w563421 D a) := by
    rw [map_div₀, Valuation.map_neg, hX1, div_one]
  apply Valuation.map_add_le
  apply Valuation.map_add_le
  · apply le_max_of_le_left
    rw [map_mul, map_div₀, map_mul, hw1, div_one]
    exact mul_le_mul' le_rfl (mul_le_of_le_one_right' (Valuation.map_add_le _ w503105.le hT.le))
  · apply le_max_of_le_right
    rw [map_div₀, hw1, div_one, map_mul, map_mul]
    have hs : w (D (w563421 D a) / lam D a / (1 + w563421 D a) + w563421 D a / 7) ≤
        max (w (w563421 D a)) (w (D (w563421 D a) / lam D a)) := by
      apply Valuation.map_add_le
      · rw [map_div₀, hX1, div_one]; exact le_max_right _ _
      · rw [map_div₀, w036058, div_one]; exact le_max_left _ _
    exact (mul_le_mul' (mul_le_mul' le_rfl w513829) hs).trans (le_of_eq (by rw [mul_one]))
  · apply le_max_of_le_right
    apply Valuation.map_add_le
    apply Valuation.map_add_le
    · exact hb1.trans hB
    · rw [map_div₀, hw1, div_one, map_mul]; exact (mul_le_mul' hb2 le_rfl).trans w898619
    · rw [map_mul, map_mul, w299581, one_mul, w660390]
      have hs : w (w694113 + e2 * w563421 D a / (1 + w563421 D a)) ≤ w 2 := Valuation.map_add_le _ w924906 (by
        rw [map_div₀, hX1, div_one, map_mul]
        exact (mul_le_mul' hb2 hT.le).trans (le_of_eq (mul_one _)))
      exact ((mul_le_mul' le_rfl hs).trans (le_of_eq (mul_comm _ _))).trans hB

theorem w026808 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (S : v895175 2 K F D) {L Θ : Γ}
    (hN : w582286 u S L Θ) (w512847 : w526652 u S Θ) (hY : w749538 u S Θ) (hM : ¬ w492574 u S) {b : Fin 4 → F}
    (hb : b ∈ [u, w023256 u]) (hmax : w680947 D S.w579066 S.δ0 b = w580876 D S.w579066 S.δ0 u) (d : S.Dir)
        (h3 : S.w579066 (w859662 S.w579066 b 3) = n746359 S.w579066 u) (hz : w476996 D S.w579066 u = w574720 D S.w579066 (w859662 S.w579066 b))
    (w039105 : S.w579066 (w859662 S.w579066 b 0) = S.w579066 (w859662 S.w579066 b 1))
    (hlt : S.w d (w859662 S.w579066 b 1) < S.w d (w859662 S.w579066 b 0))
    (hs : w859662 (S.w d) b = w859662 S.w579066 b ∘ (Equiv.swap (0 : Fin 4) 1 : Perm (Fin 4))) :
    S.w d (w859662 (S.w d) b 0 * w859662 (S.w d) b 1 * w281531 D (S.δ d) (w859662 (S.w d) b)
      (if S.w d (w859662 (S.w d) b 0) < S.w d (w859662 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (w859662 S.w579066 b 0 * w859662 S.w579066 b 1 * w281531 D S.δ0 (w859662 S.w579066 b)
      (if S.w579066 (w859662 S.w579066 b 0) < S.w579066 (w859662 S.w579066 b 1) then 1 / 7 else 0) ^ 4) := by
  generalize ha : w859662 S.w579066 b = a at hs w039105 hlt h3 hz ⊢
  have hnt : ¬ S.w579066 (a 0) < S.w579066 (a 1) := by rw [w039105]; exact lt_irrefl _
  rw [hs]
  simp only [Function.comp_apply, swap_apply_left, swap_apply_right]
  rw [if_pos hlt, if_neg hnt]
  have w872332 : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [w023256, hu.ne]
  have han : ∀ i, a i ≠ 0 := by
    intro i; rw [← ha]; simp only [w859662, Function.comp_apply]; exact w872332 _
  have hwn : ∀ x : F, x ≠ 0 → S.w579066 x ≠ 0 := fun x hx => (Valuation.ne_zero_iff _).2 hx
  have hnA : n746359 S.w579066 a = S.w579066 (a 3) := by
    have h' := w509598 S.w579066 u b hb
    rw [ha] at h'
    exact h'.trans h3.symm
  have w689217 : ∀ i, S.w579066 (a i) ≤ S.w579066 (a 3) := fun i => by
    rw [← hnA]; exact Finset.le_sup (f := fun i => S.w579066 (a i)) (Finset.mem_univ i)
  have w313416 := hN.2.2.2.2.2.1
  have w177808 : w960669 D S.w579066 S.δ0 a Θ := by
    rcases List.mem_cons.1 hb with h | h
    · rw [← ha, h]; exact w313416.2.2.1
    · rw [← ha, List.mem_singleton.1 h, w783618]; exact w313416.2.2.2
  obtain ⟨w119855, -, w050718, w504689, -⟩ := w177808 hnA.symm
  have hr : S.w579066 (a 0 / a 1) = 1 := by rw [map_div₀, w039105, div_self (hwn _ (han 1))]
  have w503105 : S.w579066 2 < 1 := by simpa using S.small
  have w279899 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have w830231 := hwn 2 w279899
  have w562518 : S.w579066 8 = S.w579066 2 ^ 3 := by rw [← map_pow]; norm_num
  have w036058 : S.w579066 7 = 1 := by
    rw [show (7 : F) = -1 + 8 by norm_num, Valuation.map_add_eq_of_lt_left, Valuation.map_neg,
      map_one]
    rw [Valuation.map_neg, map_one, w562518]; exact pow_lt_one' w503105 (by norm_num)
  have w513829 : S.w579066 (w721339 D S.δ0 a) ≤ 1 := by
    rw [map_mul, map_pow, hr, one_pow, one_mul, map_pow,
      max_eq_right (pow_le_one' w503105.le 7)] at w504689
    exact (pow_le_one_iff (by norm_num)).1 w504689
  rw [map_mul, hr, one_mul, map_pow] at w050718
  have w107008 : S.w579066 2 ^ 4 * Θ ^ 2 ≤ S.w579066 (a 0 * a 1 * w281531 D S.δ0 a 0 ^ 4) / S.w579066 (a 3) ^ 2 := by
    have h' := hY.1
    rw [← hmax] at h'
    simp only [w680947, w822701] at h'
    rw [ha] at h'
    rwa [if_neg hnt, hnA] at h'
  have w718250 : S.w579066 (a 0 * a 1 * a 3 * v930430 D a 1 ^ 4 / a 2 ^ 3) ≤ S.w579066 2 ^ 4 * Θ ^ 2 := by
    have h' := w512847.1
    rw [hz] at h'
    simp only [w574720] at h'
    rwa [if_neg hnt] at h'
  have hΘ := hN.2.2.1
  have w155282 := hN.2.2.2.2.1
  have w597482 : w281531 D S.δ0 a 0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero, map_zero, zero_div] at w107008
    exact mul_ne_zero (pow_ne_zero _ w830231) (pow_ne_zero _ hΘ) (le_antisymm w107008 zero_le)
  have w522544 : S.δ0 0 = 0 := by
    have h' := S.w121116.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h'
    have h'' : S.δ0 0 - S.δ0 0 - S.δ0 0 = 0 :=
      (Valuation.zero_iff _).1 (le_antisymm h' zero_le)
    linear_combination -h''
  have hl : lam D a ≠ 0 := by
    intro h0
    apply w597482
    simp only [w281531, w563421, h0, div_zero, map_zero, zero_mul, mul_zero, add_zero, sub_zero, w522544]
  have w079641 : w553964 (S.w579066 2) < 0 := by
    have h' := w425041 w830231 one_ne_zero (by rw [S.w342915, w291038]) w503105
    rwa [w094607] at h'
  have w438462 : w553964 Θ < 0 := w109515 hΘ hN.2.2.2.1 w155282
  have w852908 : w553964 Θ ≤ w553964 (S.w579066 (a 1)) - w553964 (S.w579066 (a 3)) := by
    have h' := w128827 hΘ w119855
    rwa [map_div₀, w126419 (hwn _ (han 1)) (hwn _ (han 3))] at h'
  have w888256 : w553964 (S.w579066 (a 1)) ≤ w553964 (S.w579066 (a 3)) := w128827 (hwn _ (han 1)) (w689217 1)
  have l23 : w553964 (S.w579066 (a 2)) ≤ w553964 (S.w579066 (a 3)) := w128827 (hwn _ (han 2)) (w689217 2)
  have w329244 : w553964 (S.w579066 (a 0)) = w553964 (S.w579066 (a 1)) := by rw [w039105]
  have w369714 : 4 * w553964 (S.w579066 2) + 2 * w553964 Θ ≤ w553964 (S.w579066 (a 0)) + w553964 (S.w579066 (a 1)) +
      4 * w553964 (S.w579066 (w281531 D S.δ0 a 0)) - 2 * w553964 (S.w579066 (a 3)) := by
    have h' := w128827 (mul_ne_zero (pow_ne_zero _ w830231) (pow_ne_zero _ hΘ)) w107008
    simp (disch := simp [w830231, hΘ, han, w597482, Valuation.zero_iff, w279899]) only [map_mul,
      map_pow, w842774, w126419, w870162] at h'
    push_cast at h'; linarith
  have w864910 : w563421 D a ≠ 0 → (7 * w553964 (S.w579066 (w563421 D a)) ≤ 7 * w553964 (S.w579066 2) + 4 * w553964 Θ -
      3 * (w553964 (S.w579066 (a 1)) - w553964 (S.w579066 (a 3))) ∨ 7 * w553964 (S.w579066 (w563421 D a)) ≤ 7 * w553964 Θ) := by
    intro w404670
    rcases le_total (S.w579066 2 ^ 7 * Θ ^ 4 / S.w579066 (a 1 / a 3) ^ 3) (Θ ^ 7) with h | h
    · rw [max_eq_right h] at w050718
      right
      have h' := w128827 (pow_ne_zero _ (hwn _ w404670)) w050718
      rw [w870162 (hwn _ w404670), w870162 hΘ] at h'
      push_cast at h'; linarith
    · rw [max_eq_left h] at w050718
      left
      have h' := w128827 (pow_ne_zero _ (hwn _ w404670)) w050718
      simp (disch := simp [w830231, hΘ, han, w404670, Valuation.zero_iff, w279899]) only [map_div₀,
        w842774, w126419, w870162] at h'
      push_cast at h'; linarith
  have w294159 : S.w579066 (w563421 D a) < 1 := by
    by_cases w404670 : w563421 D a = 0
    · rw [w404670, map_zero]; exact zero_lt_one
    · apply w982526 one_ne_zero
      rw [w094607]
      rcases w864910 w404670 with h | h <;> linarith
  have hTY : S.w579066 2 * S.w579066 (w563421 D a) < S.w579066 (w281531 D S.δ0 a 0) := by
    by_cases w404670 : w563421 D a = 0
    · rw [w404670, map_zero, mul_zero]; exact zero_lt_iff.2 (hwn _ w597482)
    · apply w982526 (hwn _ w597482)
      rw [w842774 w830231 (hwn _ w404670)]
      rcases w864910 w404670 with h | h <;> linarith
  have w655231 : S.w579066 2 * S.w579066 (v930430 D a 1) < S.w579066 (w281531 D S.δ0 a 0) := by
    by_cases w019127 : v930430 D a 1 = 0
    · rw [w019127, map_zero, mul_zero]; exact zero_lt_iff.2 (hwn _ w597482)
    · apply w982526 (hwn _ w597482)
      rw [w842774 w830231 (hwn _ w019127)]
      have h' := w128827 (hwn _ (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (han 0) (han 1)) (han 3)) (pow_ne_zero _ w019127)) (pow_ne_zero _ (han 2)))) w718250
      simp (disch := simp [w830231, hΘ, han, w019127, Valuation.zero_iff, w279899]) only [map_mul, map_div₀,
        map_pow, w842774, w126419, w870162] at h'
      push_cast at h'; linarith
  have hQ : S.w579066 (D (w563421 D a) / lam D a) ≤ max (S.w579066 (v930430 D a 1)) (S.w579066 (w563421 D a)) := by
    have e : D (w563421 D a) / lam D a = v930430 D a 1 - w563421 D a - w563421 D a ^ 2 := by simp only [v930430]; ring
    rw [e]
    apply Valuation.map_sub_le
    apply Valuation.map_sub_le
    · exact le_max_left _ _
    · exact le_max_right _ _
    · rw [map_pow, pow_two]
      exact (mul_le_of_le_one_right' w294159.le).trans (le_max_right _ _)
  have w166854 : S.w579066 2 * max (S.w579066 (w563421 D a)) (S.w579066 (D (w563421 D a) / lam D a)) <
      S.w579066 (w281531 D S.δ0 a 0) := by
    rcases le_total (S.w579066 (w563421 D a)) (S.w579066 (D (w563421 D a) / lam D a)) with h | h
    · rw [max_eq_right h]
      refine lt_of_le_of_lt (mul_le_mul' le_rfl hQ) ?_
      rcases le_total (S.w579066 (v930430 D a 1)) (S.w579066 (w563421 D a)) with h' | h'
      · rw [max_eq_right h']; exact hTY
      · rw [max_eq_left h']; exact w655231
    · rw [max_eq_left h]; exact hTY
  have w492727 : S.w579066 (w281531 D S.δ0 a 0) * S.w579066 (w563421 D a) < S.w579066 (w281531 D S.δ0 a 0) :=
    mul_lt_of_lt_one_right (zero_lt_iff.2 (hwn _ w597482)) w294159
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have hX1 : S.w579066 (1 + w563421 D a) = 1 := Valuation.map_one_add_of_lt _ w294159
  have w966046 : 1 + w563421 D a ≠ 0 := by intro h; rw [h, map_zero] at hX1; exact zero_ne_one hX1
  obtain ⟨hl', ht', hD'⟩ := w902642 D a (han 0) (han 1) (han 3) hl w966046
  have hT'' : S.w579066 (w563421 D (a ∘ swap (0 : Fin 4) 1)) = S.w579066 (w563421 D a) := by
    rw [ht', map_div₀, Valuation.map_neg, hX1, div_one]
  have w293485 : S.w579066 (D (w563421 D (a ∘ swap (0 : Fin 4) 1)) / lam D (a ∘ swap (0 : Fin 4) 1)) =
      S.w579066 (D (w563421 D a) / lam D a) := by
    rw [hD', hl', map_div₀, map_div₀, map_mul, map_div₀, Valuation.map_neg, map_pow, hX1, one_pow,
      div_one, mul_one]
  have hc := w696426 S.w579066 S.δ0 (S.δ d) φ hφ (a ∘ swap (0 : Fin 4) 1) (by simpa using han 1)
    (by simpa using han 0) (by simpa [swap_apply_of_ne_of_ne] using han 3)
    (by rw [hl']; exact mul_ne_zero hl w966046) w279899 (1 / 7) (by rw [map_div₀, map_one, w036058, div_one])
    (by rw [hT'']; exact w294159.le)
  rw [hT'', w293485] at hc
  have hm := w750843 D S.w579066 S.δ0 S.w121116 a (han 0) (han 1) (han 3) hl w279899 w503105 w036058 w294159 w513829
  have hsum : S.w579066 (w281531 D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) + w281531 D S.δ0 a 0) <
      S.w579066 (w281531 D S.δ0 a 0) := by
    rw [show w281531 D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) + w281531 D S.δ0 a 0 =
      (w281531 D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) - w281531 D S.δ0 (a ∘ swap (0 : Fin 4) 1) (1 / 7)) +
      (w281531 D S.δ0 (a ∘ swap (0 : Fin 4) 1) (1 / 7) + w281531 D S.δ0 a 0) by ring]
    exact Valuation.map_add_lt _ (lt_of_le_of_lt hc w166854) (lt_of_le_of_lt hm (max_lt w492727 w166854))
  rw [mul_comm (a 1) (a 0)]
  by_cases hE : w281531 D (S.δ d) (a ∘ swap (0 : Fin 4) 1) (1 / 7) + w281531 D S.δ0 a 0 = 0
  · rw [eq_neg_of_add_eq_zero_left hE]; congr 1; ring
  · rw [w943752 S d (a 0 * a 1) _ (-w281531 D S.δ0 a 0) (mul_ne_zero (han 0) (han 1))
      (neg_ne_zero.2 w597482) ?_]
    · congr 1; ring
    · rw [sub_neg_eq_add, Valuation.map_neg]
      exact w425041 ((Valuation.ne_zero_iff _).2 hE) (hwn _ w597482) (by rw [S.w342915, S.w342915]) hsum

theorem w047824 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a * b) = w553964 a + w553964 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  unfold w553964
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem w726017 {a : Γ} (ha : a ≠ 0) : w553964 a⁻¹ = -w553964 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [← WithZero.coe_inv]
  unfold w553964
  simp only [WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rfl

theorem w692242 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a / b) = w553964 a - w553964 b := by
  rw [div_eq_mul_inv, w047824 ha (inv_ne_zero hb), w726017 hb, sub_eq_add_neg]

theorem w201819 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w553964 (a ^ n) = n * w553964 a := by
  induction n with
  | zero => simp [w094607]
  | succ n ih =>
    rw [pow_succ, w047824 (pow_ne_zero _ ha) ha, ih]
    push_cast; ring

theorem w858413 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : w553964 a ≤ w553964 b := by
  by_contra h'
  exact absurd h (not_le.2 (w982526 ha (lt_of_not_ge h')))

theorem w085773 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w930011 δ0 : F → F) (φ : F) (u : Fin 4 → F) (h2 : (2 : F) ≠ 0) (hg : u 0 / u 1 ≠ 0)
    (hh : u 1 / u 3 ≠ 0) (hl : lam D u ≠ 0) :
    w281531 D w930011 u (1 / 7) - w281531 D δ0 u (1 / 7) =
      (w930011 (w563421 D u) - δ0 (w563421 D u) - φ * D (w563421 D u)) -
      (w930011 (u 1 / u 3) - δ0 (u 1 / u 3) - φ * D (u 1 / u 3)) / (u 1 / u 3) *
        (v930430 D u (1 / 7) - w563421 D u) +
      1 / 7 * w563421 D u * ((w930011 (u 0 / u 1) - δ0 (u 0 / u 1) - φ * D (u 0 / u 1)) / (u 0 / u 1)) := by
  have w706330 : D (u 1 / u 3) = lam D u * (u 1 / u 3) := by
    rw [show lam D u = D (u 1 / u 3) / (u 1 / u 3) from rfl, div_mul_cancel₀ _ hh]
  have w105040 : D (u 0 / u 1) = w563421 D u * lam D u * (u 0 / u 1) := by
    rw [show w563421 D u = D (u 0 / u 1) / (u 0 / u 1) / lam D u from rfl, div_mul_cancel₀ _ hl,
      div_mul_cancel₀ _ hg]
  simp only [w281531, v930430, w721339, w403562, symbol]
  rw [w706330, w105040]
  generalize u 0 / u 1 = g at *
  generalize u 1 / u 3 = h at *
  field_simp
  ring

theorem w824399 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (S : v895175 2 K F D) {L Θ : Γ}
    (hN : w582286 u S L Θ) (w512847 : w526652 u S Θ) (hY : w749538 u S Θ) (hM : ¬ w492574 u S) {b : Fin 4 → F}
    (hb : b ∈ [u, w023256 u]) (hmax : w680947 D S.w579066 S.δ0 b = w580876 D S.w579066 S.δ0 u) (d : S.Dir)
        (h3 : S.w579066 (w859662 S.w579066 b 3) = n746359 S.w579066 u) (hz : w476996 D S.w579066 u = w574720 D S.w579066 (w859662 S.w579066 b))
    (hs : w859662 (S.w d) b = w859662 S.w579066 b)
        (hc : (S.w d (w859662 S.w579066 b 0) < S.w d (w859662 S.w579066 b 1) ↔ S.w579066 (w859662 S.w579066 b 0) < S.w579066 (w859662 S.w579066 b
        1)))
    (ht : ¬ S.w579066 (w563421 D (w859662 S.w579066 b)) ≤ 1) :
    S.w d (w859662 (S.w d) b 0 * w859662 (S.w d) b 1 * w281531 D (S.δ d) (w859662 (S.w d) b)
      (if S.w d (w859662 (S.w d) b 0) < S.w d (w859662 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (w859662 S.w579066 b 0 * w859662 S.w579066 b 1 * w281531 D S.δ0 (w859662 S.w579066 b)
      (if S.w579066 (w859662 S.w579066 b 0) < S.w579066 (w859662 S.w579066 b 1) then 1 / 7 else 0) ^ 4) := by
  set c := w859662 S.w579066 b with w839225
  have w279899 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have w156631 : ∀ i, b i ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu.ne
    · rw [List.mem_singleton.1 h]; intro i; fin_cases i <;> simp [w023256, hu.ne]
  have w076920 : ∀ i, c i ≠ 0 := fun i => by
    simp only [w839225, w859662, Function.comp]; exact w156631 _
  have hw : ∀ i, S.w579066 (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (w076920 i)
  have hnA : n746359 S.w579066 c = S.w579066 (c 3) := by
    have hA := w509598 S.w579066 u b hb
    rw [← w839225] at hA
    rw [hA, h3]
  have w689217 : ∀ i, S.w579066 (c i) ≤ S.w579066 (c 3) := fun i => by
    rw [← hnA]; exact Finset.le_sup (f := fun i => S.w579066 (c i)) (Finset.mem_univ i)
  have w177808 : w960669 D S.w579066 S.δ0 c Θ := by
    have w313416 := hN.2.2.2.2.2.1
    rcases List.mem_cons.1 hb with h | h
    · rw [w839225, h]; exact w313416.2.2.1
    · rw [w839225, List.mem_singleton.1 h, w783618]; exact w313416.2.2.2
  obtain ⟨hx, -, h7, -⟩ := w177808 hnA.symm
  have w376289 : S.w579066 (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).2 w279899
  have w387345 : S.w579066 (2 : F) < 1 := by
    have h := S.small
    simpa only [Nat.cast_ofNat] using h
  have hL2 : w553964 (S.w579066 2) < 0 := by
    have h := w425041 w376289 one_ne_zero (by rw [S.w342915, w291038]) w387345
    rwa [w094607] at h
  have w423507 : Θ ≠ 0 := hN.2.2.1
  have w638520 : w553964 Θ < 0 := w109515 w423507 hN.2.2.2.1 hN.2.2.2.2.1
  set t := w563421 D c with w709570
  have w242314 : 1 < S.w579066 t := lt_of_not_ge ht
  have htne : t ≠ 0 := by
    intro h0; rw [h0, map_zero] at w242314; exact absurd w242314 (not_lt.2 zero_le)
  have w895881 : S.w579066 t ≠ 0 := (Valuation.ne_zero_iff _).2 htne
  have hat : 0 < w553964 (S.w579066 t) := by
    have h := w425041 one_ne_zero w895881 (by rw [S.w342915, w291038]) w242314
    rwa [w094607] at h
  have hl : lam D c ≠ 0 := by
    intro h0; apply htne; rw [w709570, w563421, h0, div_zero]
  have hxl : w553964 Θ ≤ w553964 (S.w579066 (c 1)) - w553964 (S.w579066 (c 3)) := by
    have h := w858413 w423507 hx
    rwa [map_div₀, w692242 (hw 1) (hw 3)] at h
  have h13 : w553964 (S.w579066 (c 1)) ≤ w553964 (S.w579066 (c 3)) := w858413 (hw 1) (w689217 1)
  have h23 : w553964 (S.w579066 (c 2)) ≤ w553964 (S.w579066 (c 3)) := w858413 (hw 2) (w689217 2)
  have hq : S.w579066 (c 1) / S.w579066 (c 3) ≠ 0 := div_ne_zero (hw 1) (hw 3)
  have w382981 : w553964 (S.w579066 (c 0)) - w553964 (S.w579066 (c 1)) + 7 * w553964 (S.w579066 t) ≤
        7 * w553964 (S.w579066 2) + 4 * w553964 Θ - 3 * (w553964 (S.w579066 (c 1)) - w553964 (S.w579066 (c 3))) ∨
      w553964 (S.w579066 (c 0)) - w553964 (S.w579066 (c 1)) + 7 * w553964 (S.w579066 t) ≤ 7 * w553964 Θ := by
    have w308160 : S.w579066 (c 0 / c 1 * t ^ 7) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero (div_ne_zero (w076920 0) (w076920 1)) (pow_ne_zero _ htne))
    have hL : w553964 (S.w579066 (c 0 / c 1 * t ^ 7)) =
        w553964 (S.w579066 (c 0)) - w553964 (S.w579066 (c 1)) + 7 * w553964 (S.w579066 t) := by
      rw [map_mul, map_div₀, map_pow,
        w047824 (div_ne_zero (hw 0) (hw 1)) (pow_ne_zero _ w895881),
        w692242 (hw 0) (hw 1), w201819 w895881]
      push_cast; ring
    rcases le_max_iff.1 h7 with h | h
    · left
      have h' := w858413 w308160 h
      rw [hL, map_div₀, w692242 (mul_ne_zero (pow_ne_zero _ w376289) (pow_ne_zero _ w423507))
        (pow_ne_zero _ hq), w047824 (pow_ne_zero _ w376289) (pow_ne_zero _ w423507),
        w201819 w376289, w201819 w423507, w201819 hq,
        w692242 (hw 1) (hw 3)] at h'
      push_cast at h'; linarith
    · right
      have h' := w858413 w308160 h
      rw [hL, w201819 w423507] at h'
      push_cast at h'; linarith
  have w598901 : S.w579066 (c 0) < S.w579066 (c 1) :=
    w982526 (hw 1) (by rcases w382981 with h | h <;> linarith)
  have w722820 := hY.1
  rw [← hmax] at w722820
  simp only [w680947, w822701, ← w839225] at w722820
  rw [if_pos w598901, hnA] at w722820
  set w253539 := w281531 D S.δ0 c (1 / 7) with w084853
  have hy0 : w253539 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num), mul_zero, map_zero, zero_div] at w722820
    exact (mul_ne_zero (pow_ne_zero _ w376289) (pow_ne_zero _ w423507)) (le_antisymm w722820 zero_le)
  have w671029 : S.w579066 w253539 ≠ 0 := (Valuation.ne_zero_iff _).2 hy0
  have w107008 : 4 * w553964 (S.w579066 2) + 2 * w553964 Θ ≤ w553964 (S.w579066 (c 0)) + w553964 (S.w579066 (c 1)) + 4 * w553964 (S.w579066 w253539) -
      2 * w553964 (S.w579066 (c 3)) := by
    have w713276 : S.w579066 2 ^ 4 * Θ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ w376289) (pow_ne_zero _ w423507)
    have h' := w858413 w713276 w722820
    rw [map_mul, map_mul, map_pow,
      w692242 (mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (pow_ne_zero _ w671029))
        (pow_ne_zero _ (hw 3)),
      w047824 (mul_ne_zero (hw 0) (hw 1)) (pow_ne_zero _ w671029),
      w047824 (hw 0) (hw 1), w201819 w671029, w201819 (hw 3),
      w047824 (pow_ne_zero _ w376289) (pow_ne_zero _ w423507), w201819 w376289,
      w201819 w423507] at h'
    push_cast at h'; linarith
  have w081952 := w512847.1
  rw [hz] at w081952
  simp only [w574720] at w081952
  rw [if_pos w598901] at w081952
  set z := v930430 D c (1 / 7) with w080598
  have w376869 : S.w579066 (8 : F) = S.w579066 2 ^ 3 := by
    rw [← map_pow]; norm_num
  have w718250 : z ≠ 0 → w553964 (S.w579066 (c 0)) + w553964 (S.w579066 (c 1)) + w553964 (S.w579066 (c 3)) + 4 * w553964 (S.w579066 z) -
      3 * w553964 (S.w579066 (c 2)) ≤ 4 * w553964 (S.w579066 2) + 2 * w553964 Θ := by
    intro w333658
    have hzw : S.w579066 z ≠ 0 := (Valuation.ne_zero_iff _).2 w333658
    have w713276 : S.w579066 (c 0 * c 1 * c 3 * z ^ 4 / c 2 ^ 3) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (w076920 0)
        (w076920 1)) (w076920 3)) (pow_ne_zero _ w333658)) (pow_ne_zero _ (w076920 2)))
    have h' := w858413 w713276 w081952
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow,
      w692242 (mul_ne_zero (mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (hw 3))
        (pow_ne_zero _ hzw)) (pow_ne_zero _ (hw 2)),
      w047824 (mul_ne_zero (mul_ne_zero (hw 0) (hw 1)) (hw 3)) (pow_ne_zero _ hzw),
      w047824 (mul_ne_zero (hw 0) (hw 1)) (hw 3), w047824 (hw 0) (hw 1),
      w201819 hzw, w201819 (hw 2),
      w047824 (pow_ne_zero _ w376289) (pow_ne_zero _ w423507),
      w201819 w376289, w201819 w423507] at h'
    push_cast at h'; linarith
  have hA : S.w579066 2 * S.w579066 t < S.w579066 w253539 := by
    apply w982526 w671029
    rw [w047824 w376289 w895881]
    rcases w382981 with h | h <;> linarith
  have hB : S.w579066 2 * S.w579066 z < S.w579066 w253539 := by
    by_cases w333658 : z = 0
    · rw [w333658, map_zero, mul_zero]; exact lt_of_le_of_ne zero_le (Ne.symm w671029)
    · have hzw : S.w579066 z ≠ 0 := (Valuation.ne_zero_iff _).2 w333658
      apply w982526 w671029
      rw [w047824 w376289 hzw]
      have := w718250 w333658
      linarith
  have w967500 : S.w579066 2 * max (S.w579066 t) (S.w579066 z) < S.w579066 w253539 := by
    rcases max_choice (S.w579066 t) (S.w579066 z) with h | h <;> rw [h]
    · exact hA
    · exact hB
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ g, S.w579066 (S.δ d g - S.δ0 g - φ * D g) ≤ S.w579066 2 * S.w579066 g := by
    intro g; have h := hφ g; simpa only [Nat.cast_ofNat] using h
  have hquot : ∀ g, g ≠ 0 → S.w579066 ((S.δ d g - S.δ0 g - φ * D g) / g) ≤ S.w579066 2 := by
    intro g hg
    have w731111 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    rw [map_div₀, div_eq_mul_inv]
    calc S.w579066 (S.δ d g - S.δ0 g - φ * D g) * (S.w579066 g)⁻¹
        ≤ S.w579066 2 * S.w579066 g * (S.w579066 g)⁻¹ := mul_le_mul' (hφ' g) le_rfl
      _ = S.w579066 2 := mul_inv_cancel_right₀ w731111 _
  have w911200 : S.w579066 (1 / 7 : F) = 1 := by
    have w746569 : (7 : F) = 8 + (-1) := by norm_num
    have w067659 : S.w579066 (-1 : F) = 1 := by rw [Valuation.map_neg, map_one]
    have w121118 : S.w579066 (7 : F) = 1 := by
      rw [w746569, Valuation.map_add_eq_of_lt_right, w067659]
      rw [w067659, w376869]
      exact pow_lt_one₀ zero_le w387345 (by norm_num)
    rw [map_div₀, map_one, w121118, div_one]
  have hg0 : c 0 / c 1 ≠ 0 := div_ne_zero (w076920 0) (w076920 1)
  have w767044 : c 1 / c 3 ≠ 0 := div_ne_zero (w076920 1) (w076920 3)
  have hbound : S.w579066 (w281531 D (S.δ d) c (1 / 7) - w253539) ≤ S.w579066 2 * max (S.w579066 t) (S.w579066 z) := by
    rw [w084853, w085773 D (S.δ d) S.δ0 φ c w279899 hg0 w767044 hl, ← w709570, ← w080598]
    have w857782 : S.w579066 (S.δ d t - S.δ0 t - φ * D t) ≤ S.w579066 2 * max (S.w579066 t) (S.w579066 z) :=
      (hφ' t).trans (mul_le_mul' le_rfl (le_max_left _ _))
    have w944431 : S.w579066 ((S.δ d (c 1 / c 3) - S.δ0 (c 1 / c 3) - φ * D (c 1 / c 3)) / (c 1 / c 3) *
        (z - t)) ≤ S.w579066 2 * max (S.w579066 t) (S.w579066 z) := by
      rw [map_mul, max_comm]
      exact mul_le_mul' (hquot _ w767044) (Valuation.map_sub _ _ _)
    have w828013 : S.w579066 (1 / 7 * t * ((S.δ d (c 0 / c 1) - S.δ0 (c 0 / c 1) - φ * D (c 0 / c 1)) /
        (c 0 / c 1))) ≤ S.w579066 2 * max (S.w579066 t) (S.w579066 z) := by
      rw [map_mul, map_mul, w911200, one_mul, mul_comm]
      exact mul_le_mul' (hquot _ hg0) (le_max_left _ _)
    exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
      (max_le w857782 w944431)) w828013)
  rw [hs, if_pos (hc.2 w598901), if_pos w598901]
  by_cases hE : w281531 D (S.δ d) c (1 / 7) - w253539 = 0
  · rw [sub_eq_zero.1 hE]
  · have w950536 : S.w579066 (w281531 D (S.δ d) c (1 / 7) - w253539) ≠ 0 := (Valuation.ne_zero_iff _).2 hE
    have key : w553964 (S.w579066 (w281531 D (S.δ d) c (1 / 7) - w253539)) < w553964 (S.w579066 w253539) :=
      w425041 w950536 w671029 (by rw [S.w342915, S.w342915]) (hbound.trans_lt w967500)
    have hd := w934988 S d hy0 key
    rw [add_sub_cancel] at hd
    rw [← w084853]
    simp only [map_mul, map_pow, hd]

theorem w753197 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b : F) (hb : b ≠ 0) : D (a / b) = (D a * b - a * D b) / b ^ 2 := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem w465399 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ((w859662 w v 0 = v 0 ∧ w859662 w v 1 = v 1) ∨ (w859662 w v 0 = v 1 ∧ w859662 w v 1 = v 0)) ∧
    ((w859662 w v 2 = v 2 ∧ w859662 w v 3 = v 3) ∨ (w859662 w v 2 = v 3 ∧ w859662 w v 3 = v 2)) := by
  unfold w859662
  split_ifs <;> simp [Equiv.swap_apply_def]

theorem w791357 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (h0 : v 0 ≠ 0) (h1 : v 1 ≠ 0) (h3 : v 3 ≠ 0) (hl : D (v 1 / v 3) ≠ 0) :
    v 0 * v 1 * v 3 * lam D v ^ 3 * v930430 D v 1 =
      -(v 0 * (D (v 1) * D (D (v 3)) - D (D (v 1)) * D (v 3))
        - v 1 * (D (v 0) * D (D (v 3)) - D (D (v 0)) * D (v 3))
        + v 3 * (D (v 0) * D (D (v 1)) - D (D (v 0)) * D (v 1))) := by
  have hq : D (v 1) * v 3 - v 1 * D (v 3) ≠ 0 := by
    intro h; apply hl; rw [w753197 D _ _ h3, h, zero_div]
  have w605702 : lam D v = (D (v 1) * v 3 - v 1 * D (v 3)) / (v 1 * v 3) := by
    unfold lam v407895; rw [w753197 D _ _ h3]; field_simp
  have hM : v 0 * (D (v 1) * v 3 - v 1 * D (v 3)) ≠ 0 := mul_ne_zero h0 hq
  have htA : w563421 D v = (D (v 0) * v 1 - v 0 * D (v 1)) * v 3 /
      (v 0 * (D (v 1) * v 3 - v 1 * D (v 3))) := by
    unfold w563421; rw [w605702]; unfold v407895; rw [w753197 D _ _ h1]; field_simp
  have w534124 : D (w563421 D v) = (D ((D (v 0) * v 1 - v 0 * D (v 1)) * v 3) *
      (v 0 * (D (v 1) * v 3 - v 1 * D (v 3))) - (D (v 0) * v 1 - v 0 * D (v 1)) * v 3 *
      D (v 0 * (D (v 1) * v 3 - v 1 * D (v 3)))) / (v 0 * (D (v 1) * v 3 - v 1 * D (v 3))) ^ 2 := by
    rw [htA, w753197 D _ _ hM]
  have hq' : v 3 * D (v 1) - v 1 * D (v 3) ≠ 0 := by
    intro h; apply hq; linear_combination h
  unfold v930430
  rw [w534124, htA, w605702]
  simp only [Derivation.leibniz, map_sub, smul_eq_mul]
  field_simp [hq']
  ring

theorem w577943 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Fin 4 → F) (hs : v 0 + v 1 + v 2 + v 3 = 0) (w713276 : ∀ i, v i ≠ 0)
    (hl : D (v 1 / v 3) ≠ 0) :
    v 0 * v 1 * v 3 * v930430 D v 1 ^ 4 / v 2 ^ 3 =
      w023256 v 0 * w023256 v 1 * w023256 v 3 * v930430 D (w023256 v) 1 ^ 4 / w023256 v 2 ^ 3 := by
  have a0 : w023256 v 0 = v 2 := rfl
  have a1 : w023256 v 1 = v 3 := rfl
  have a2 : w023256 v 2 = v 0 := rfl
  have a3 : w023256 v 3 = v 1 := rfl
  have hq : D (v 1) * v 3 - v 1 * D (v 3) ≠ 0 := by
    intro h; apply hl; rw [w753197 D _ _ (w713276 3), h, zero_div]
  have hl' : D (w023256 v 1 / w023256 v 3) ≠ 0 := by
    rw [a1, a3, w753197 D _ _ (w713276 1)]
    refine div_ne_zero ?_ (pow_ne_zero _ (w713276 1))
    intro h; apply hq; linear_combination -h
  have w605702 : lam D v ≠ 0 := by
    unfold lam v407895; exact div_ne_zero hl (div_ne_zero (w713276 1) (w713276 3))
  have w078144 : lam D (w023256 v) = -lam D v := by
    unfold lam v407895
    rw [a1, a3, w753197 D _ _ (w713276 1), w753197 D _ _ (w713276 3)]
    field_simp
    ring
  have e1 := w791357 D v (w713276 0) (w713276 1) (w713276 3) hl
  have e2 := w791357 D (w023256 v) (w713276 2) (w713276 3) (w713276 1) hl'
  rw [a0, a1, a3] at e2
  have w291978 : v 2 = -(v 0 + v 1 + v 3) := by linear_combination hs
  have w750152 : D (v 2) = -(D (v 0) + D (v 1) + D (v 3)) := by
    rw [w291978]; simp only [map_neg, map_add]
  have w113475 : D (D (v 2)) = -(D (D (v 0)) + D (D (v 1)) + D (D (v 3))) := by
    rw [w750152]; simp only [map_neg, map_add]
  rw [w113475, w750152] at e2
  have w922698 : v930430 D v 1 = -(v 0 * (D (v 1) * D (D (v 3)) - D (D (v 1)) * D (v 3))
        - v 1 * (D (v 0) * D (D (v 3)) - D (D (v 0)) * D (v 3))
        + v 3 * (D (v 0) * D (D (v 1)) - D (D (v 0)) * D (v 1))) /
      (v 0 * v 1 * v 3 * lam D v ^ 3) := by
    rw [← e1]; field_simp [w713276 0, w713276 1, w713276 3, w605702]
  have hz2 : v930430 D (w023256 v) 1 = -(v 2 * (D (v 3) * D (D (v 1)) - D (D (v 3)) * D (v 1))
        - v 3 * (-(D (v 0) + D (v 1) + D (v 3)) * D (D (v 1))
          - -(D (D (v 0)) + D (D (v 1)) + D (D (v 3))) * D (v 1))
        + v 1 * (-(D (v 0) + D (v 1) + D (v 3)) * D (D (v 3))
          - -(D (D (v 0)) + D (D (v 1)) + D (D (v 3))) * D (v 3))) /
      (v 2 * v 3 * v 1 * lam D (w023256 v) ^ 3) := by
    rw [← e2, w078144]; field_simp [w713276 2, w713276 1, w713276 3, w605702]
  rw [w922698, hz2, a0, a1, a2, a3, w078144]
  rw [w291978]
  have h2' : -(v 0 + v 1 + v 3) ≠ 0 := w291978 ▸ w713276 2
  field_simp [w713276 0, w713276 1, w713276 3, w605702, h2']
  ring

theorem w844391 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (S : v895175 2 K F D) {L Θ : Γ}
    (hN : w582286 u S L Θ) (w512847 : w526652 u S Θ) (hY : w749538 u S Θ) (hM : ¬ w492574 u S) {b : Fin 4 → F}
    (hb : b ∈ [u, w023256 u]) (hmax : w680947 D S.w579066 S.δ0 b = w580876 D S.w579066 S.δ0 u) (d : S.Dir)
        (h3 : S.w579066 (w859662 S.w579066 b 3) = n746359 S.w579066 u)
    (hz : ¬ w476996 D S.w579066 u = w574720 D S.w579066 (w859662 S.w579066 b)) :
    S.w d (w859662 (S.w d) b 0 * w859662 (S.w d) b 1 * w281531 D (S.δ d) (w859662 (S.w d) b)
      (if S.w d (w859662 (S.w d) b 0) < S.w d (w859662 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (w859662 S.w579066 b 0 * w859662 S.w579066 b 1 * w281531 D S.δ0 (w859662 S.w579066 b)
      (if S.w579066 (w859662 S.w579066 b 0) < S.w579066 (w859662 S.w579066 b 1) then 1 / 7 else 0) ^ 4) := by
  exfalso
  have hO := hN.2.2.2.2.2.1
  have w713276 := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have h := hu.eq; simpa [Fin.sum_univ_four] using h
  have w865380 : S.w579066 (b 2 + b 3) < n746359 S.w579066 u := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h, show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
      exact hO.2.1
    · rw [List.mem_singleton.1 h]; exact hO.2.1
  have w039105 : S.w579066 (b 2) = S.w579066 (b 3) := by
    by_contra h23
    have w081924 := Valuation.map_add_of_distinct_val S.w579066 h23
    rw [w081924] at w865380
    rcases (w465399 S.w579066 b).2 with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at h3 <;> rw [← h3] at w865380
    · exact absurd (le_max_right _ _) (not_le.2 w865380)
    · exact absurd (le_max_left _ _) (not_le.2 w865380)
  rcases List.mem_cons.1 hb with hbu | hbu
  · subst hbu
    unfold w476996 at hz
    rw [ite_eq_left_of_eq_true _ _ (eq_true w039105)] at hz
    exact hz rfl
  · rw [List.mem_singleton.1 hbu] at hz w039105
    have w254759 : S.w579066 (u 0) = S.w579066 (u 1) := w039105
    unfold w476996 at hz
    rw [w783618] at hz
    split_ifs at hz with h23
    · apply hz
      set s := w859662 S.w579066 u with w039754
      have w066416 := w465399 S.w579066 u
      rw [← w039754] at w066416
      have hs0 : ¬ S.w579066 (s 0) < S.w579066 (s 1) := by
        rcases w066416.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1, w254759] <;> exact lt_irrefl _
      have w344415 : ¬ S.w579066 (w023256 s 0) < S.w579066 (w023256 s 1) := by
        show ¬ S.w579066 (s 2) < S.w579066 (s 3)
        rcases w066416.2 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1, h23] <;> exact lt_irrefl _
      have hss : s 0 + s 1 + s 2 + s 3 = 0 := by
        rcases w066416.1 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases w066416.2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
          rw [h0, h1, h2, h3] <;> linear_combination hsum
      have hsn : ∀ i, s i ≠ 0 := by
        intro i
        rw [w039754]
        simp only [w859662, Function.comp_apply]
        exact w713276 _
      have hl : D (s 1 / s 3) ≠ 0 := by
        intro h0
        have w333658 : lam D s = 0 := by unfold lam v407895; rw [h0, zero_div]
        apply hN.1
        rw [← hO.1, ← w039754, w333658, map_zero]
      unfold w574720
      rw [ite_eq_right_of_eq_false _ _ (eq_false hs0), ite_eq_right_of_eq_false _ _ (eq_false w344415)]
      exact congrArg S.w579066 (w577943 D s hss hsn hl)
    · exact hz rfl

theorem w532358 {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (hu : ∑ i, u i = 0) (hb : b ∈ [u, w023256 u]) : ∑ i, w859662 w b i = 0 := by
  have w055743 : b 0 + b 1 + b 2 + b 3 = 0 := by
    rw [Fin.sum_univ_four] at hu
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact hu
    · rw [List.mem_singleton.1 h]; simp only [w023256]
      simp; linear_combination hu
  unfold w859662
  rw [Fin.sum_univ_four]
  split_ifs <;> simp [Equiv.swap_apply_def] <;> linear_combination w055743

theorem w910518 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (w859662 w b 0) ≤ w (w859662 w b 1) ∧ w (w859662 w b 2) ≤ w (w859662 w b 3) := by
  unfold w859662
  split_ifs with h1 h2 h2 <;> simp [Equiv.swap_apply_def] <;> refine ⟨?_, ?_⟩ <;>
    first | exact le_of_lt h1 | exact not_lt.1 h1 | exact le_of_lt h2 | exact not_lt.1 h2

theorem w148262 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (i : Fin 4) :
    w (a i) ≤ n746359 w a :=
  Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)

theorem w003442 {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (hu : ∑ i, u i = 0) (hb : b ∈ [u, w023256 u]) (h3 : ¬ w (w859662 w b 3) = n746359 w u) :
    w (w859662 w b 0) = n746359 w u ∧ w (w859662 w b 1) = n746359 w u ∧ w (w859662 w b 2) < n746359 w u ∧
      w (w859662 w b 3) < n746359 w u := by
  set s := w859662 w b with hs
  have hA : n746359 w s = n746359 w u := w509598 w u b hb
  have hle : ∀ i, w (s i) ≤ n746359 w u := fun i => hA ▸ w148262 w s i
  obtain ⟨w254759, h23⟩ := w910518 w b
  rw [← hs] at w254759 h23
  have w333871 : w (s 3) < n746359 w u := lt_of_le_of_ne (hle 3) h3
  have w501449 : w (s 2) < n746359 w u := lt_of_le_of_lt h23 w333871
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (s i))
  have hi' : w (s i) = n746359 w u := by rw [← hA]; exact hi.symm
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by
    have := w532358 w u b hu hb
    rwa [Fin.sum_univ_four] at this
  have h1 : w (s 1) = n746359 w u := by
    fin_cases i
    · exact le_antisymm (hle 1) (hi' ▸ w254759)
    · exact hi'
    · exact absurd hi' (ne_of_lt w501449)
    · exact absurd hi' (ne_of_lt w333871)
  have h0 : w (s 0) = n746359 w u := by
    by_contra h0
    have w918091 : w (s 0) < n746359 w u := lt_of_le_of_ne (hle 0) h0
    have he : s 1 = -(s 0 + s 2 + s 3) := by linear_combination hsum
    have : w (s 1) < n746359 w u := by
      rw [he, Valuation.map_neg]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt w918091 w501449)) w333871)
    exact ne_of_lt this h1
  exact ⟨h0, h1, w501449, w333871⟩

theorem w082720 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (u b : Fin 4 → F) (hu : ∑ i, u i = 0) (hb : b ∈ [u, w023256 u])
    (w713276 : ∀ i, u i ≠ 0) (h3 : ¬ S.w579066 (w859662 S.w579066 b 3) = n746359 S.w579066 u) (d : S.Dir) :
    S.w d (w859662 S.w579066 b 0) = S.w d (w859662 S.w579066 b 1) := by
  set s := w859662 S.w579066 b with hs
  obtain ⟨h0, h1, h2, w977972⟩ := w003442 S.w579066 u b hu hb h3
  rw [← hs] at h0 h1 h2 w977972
  have hsum : s 0 + s 1 + s 2 + s 3 = 0 := by
    have := w532358 S.w579066 u b hu hb
    rwa [Fin.sum_univ_four] at this
  have hnA : n746359 S.w579066 u ≠ 0 := by
    intro h
    have := w148262 S.w579066 u 0
    rw [h] at this
    exact w713276 0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  have hs1 : s 1 ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact hnA h1.symm
  have hlt : S.w579066 (-(s 2 + s 3)) < S.w579066 (-s 1) := by
    rw [Valuation.map_neg, Valuation.map_neg, h1]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h2 w977972)
  have he : s 0 = -s 1 + -(s 2 + s 3) := by linear_combination hsum
  rw [he]
  by_cases hz : -(s 2 + s 3) = 0
  · rw [hz, add_zero, Valuation.map_neg]
  · rw [w934988 S d (neg_ne_zero.2 hs1)
      (w425041 ((Valuation.ne_zero_iff _).2 hz) ((Valuation.ne_zero_iff _).2
        (neg_ne_zero.2 hs1)) (by rw [S.w342915, S.w342915]) hlt), Valuation.map_neg]

theorem w593607 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (u b : Fin 4 → F) (hu : ∑ i, u i = 0) (hb : b ∈ [u, w023256 u])
    (w713276 : ∀ i, u i ≠ 0) (h3 : ¬ S.w579066 (w859662 S.w579066 b 3) = n746359 S.w579066 u) (d : S.Dir) :
    w859662 (S.w d) b 0 = w859662 S.w579066 b 0 ∧ w859662 (S.w d) b 1 = w859662 S.w579066 b 1 ∧
      ¬ S.w d (w859662 (S.w d) b 0) < S.w d (w859662 (S.w d) b 1) ∧
      ¬ S.w579066 (w859662 S.w579066 b 0) < S.w579066 (w859662 S.w579066 b 1) := by
  obtain ⟨h0, h1, -, -⟩ := w003442 S.w579066 u b hu hb h3
  have ht := w082720 S u b hu hb w713276 h3 d
  have hb01 : S.w579066 (b 0) = S.w579066 (b 1) := by
    unfold w859662 at h0 h1
    split_ifs at h0 h1 <;> simp [Equiv.swap_apply_def] at h0 h1 <;> rw [h0, h1]
  have w700477 : S.w d (b 0) = S.w d (b 1) := by
    unfold w859662 at ht
    have hn : ¬ S.w579066 (b 1) < S.w579066 (b 0) := by rw [hb01]; exact lt_irrefl _
    simp only [hn, ite_false] at ht
    split_ifs at ht <;> simpa [Equiv.swap_apply_def] using ht
  have w143865 : ¬ S.w579066 (b 1) < S.w579066 (b 0) := by rw [hb01]; exact lt_irrefl _
  have hnd : ¬ S.w d (b 1) < S.w d (b 0) := by rw [w700477]; exact lt_irrefl _
  unfold w859662
  simp only [w143865, hnd, ite_false]
  split_ifs <;> simp [Equiv.swap_apply_def, hb01, w700477]

theorem w017049 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (hs : s 0 + s 1 + s 2 + s 3 = 0) (w713276 : ∀ i, s i ≠ 0)
    (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0) :
    s 0 * s 1 * s 3 * lam D s ^ 3 * v930430 D s 1 =
      s 2 * s 3 * s 1 * lam D (w023256 s) ^ 3 * v930430 D (w023256 s) 1 := by
  have h0 : s 0 = -(s 1 + s 2 + s 3) := by linear_combination hs
  have hD0 : D (s 0) = -(D (s 1) + D (s 2) + D (s 3)) := by
    rw [h0, map_neg, map_add, map_add]
  have w435727 : D (D (s 0)) = -(D (D (s 1)) + D (D (s 2)) + D (D (s 3))) := by
    rw [hD0, map_neg, map_add, map_add]
  have hs0 := w713276 0
  have hs1 := w713276 1
  have w344415 := w713276 2
  have w874173 := w713276 3
  have hl' : s 1 * D (s 3) - s 3 * D (s 1) ≠ 0 := by
    intro h; apply hl; linear_combination -h
  simp only [v930430, w563421, lam, v407895, w023256, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    Derivation.leibniz_div, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_inv,
    smul_eq_mul, map_sub, nsmul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  field_simp
  rw [w435727, hD0, h0]
  ring

theorem w299746 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (s : Fin 4 → F) (h1 : s 1 ≠ 0) (h3 : s 3 ≠ 0) (hl : lam D s ≠ 0) :
    w281531 D δ' s 0 - w281531 D δ s 0 = (δ' (w563421 D s) - δ (w563421 D s) - φ * D (w563421 D s)) -
      (δ' (s 1 / s 3) - δ (s 1 / s 3) - φ * D (s 1 / s 3)) / (s 1 / s 3) * D (w563421 D s) /
        lam D s := by
  have hL : lam D s = D (s 1 / s 3) / (s 1 / s 3) := rfl
  have hh : s 1 / s 3 ≠ 0 := div_ne_zero h1 h3
  have hD : D (s 1 / s 3) ≠ 0 := by
    intro h; apply hl; rw [hL, h, zero_div]
  simp only [w281531, zero_mul, add_zero]
  rw [hL]
  field_simp
  ring

theorem w601689 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (s : Fin 4 → F) (h1 : s 1 ≠ 0) (h3 : s 3 ≠ 0)
    (hl : lam D s ≠ 0) :
    S.w579066 (w281531 D (S.δ d) s 0 - w281531 D S.δ0 s 0) ≤
      S.w579066 2 * max (S.w579066 (w563421 D s)) (S.w579066 (D (w563421 D s) / lam D s)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  rw [w299746 D S.δ0 (S.δ d) φ s h1 h3 hl]
  have hh : s 1 / s 3 ≠ 0 := div_ne_zero h1 h3
  have e1 := hφ (w563421 D s)
  have e2 := hφ (s 1 / s 3)
  have h2 : S.w579066 ((S.δ d (s 1 / s 3) - S.δ0 (s 1 / s 3) - φ * D (s 1 / s 3)) / (s 1 / s 3) *
      D (w563421 D s) / lam D s) ≤ S.w579066 2 * S.w579066 (D (w563421 D s) / lam D s) := by
    rw [mul_div_assoc, map_mul, map_div₀ _ _ (s 1 / s 3)]
    have hw : S.w579066 (s 1 / s 3) ≠ 0 := (Valuation.ne_zero_iff _).2 hh
    have : S.w579066 (S.δ d (s 1 / s 3) - S.δ0 (s 1 / s 3) - φ * D (s 1 / s 3)) / S.w579066 (s 1 / s 3)
        ≤ S.w579066 2 := by
      rw [div_le_iff₀ (zero_lt_iff.2 hw)]
      have : ((2 : ℕ) : F) = 2 := by norm_num
      simpa [this] using e2
    exact mul_le_mul_left this _
  have w860464 : S.w579066 (S.δ d (w563421 D s) - S.δ0 (w563421 D s) - φ * D (w563421 D s)) ≤ S.w579066 2 * S.w579066 (w563421 D s) := by
    have : ((2 : ℕ) : F) = 2 := by norm_num
    simpa [this] using e1
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · exact le_trans w860464 (mul_le_mul_right (le_max_left _ _) _)
  · exact le_trans h2 (mul_le_mul_right (le_max_right _ _) _)

theorem w516606 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (hs : s 0 + s 1 + s 2 + s 3 = 0) (w713276 : ∀ i, s i ≠ 0)
    (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0) :
    s 0 * w563421 D s = s 2 * w563421 D (w023256 s) + (s 2 + s 3) := by
  have h0 : s 0 = -(s 1 + s 2 + s 3) := by linear_combination hs
  have hD0 : D (s 0) = -(D (s 1) + D (s 2) + D (s 3)) := by
    rw [h0, map_neg, map_add, map_add]
  have hs0 : s 1 + s 2 + s 3 ≠ 0 := by
    intro h; apply w713276 0; rw [h0, h, neg_zero]
  have hs1 := w713276 1
  have w344415 := w713276 2
  have w874173 := w713276 3
  simp only [w563421, lam, v407895, w023256, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Derivation.leibniz_div,
    smul_eq_mul]
  rw [hD0, h0]
  generalize s 1 = a at *
  generalize s 2 = b at *
  generalize s 3 = c at *
  generalize D a = A at *
  generalize D b = B at *
  generalize D c = C at *
  have hl' : a * C - c * A ≠ 0 := by intro h; apply hl; linear_combination -h
  field_simp
  ring

theorem w749077 {F : Type} [Field F] (w : Valuation F Γ) (s : Fin 4 → F) :
    n746359 w (w023256 s) = n746359 w s := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp only [w023256] <;> exact w148262 w s _
  · refine Finset.sup_le fun i _ => ?_
    have h := w148262 w (w023256 s)
    fin_cases i
    · simpa [w023256] using h 2
    · simpa [w023256] using h 3
    · simpa [w023256] using h 0
    · simpa [w023256] using h 1

theorem w498069 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (Θ : Γ) (hs : s 0 + s 1 + s 2 + s 3 = 0)
    (w713276 : ∀ i, s i ≠ 0) (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0)
    (h0 : w (s 0) = n746359 w s) (h1 : w (s 1) = n746359 w s) (h23 : w (s 2) ≤ w (s 3))
    (h3 : w (s 3) ≤ w (s 1)) (hH : w960669 D w δ (w023256 s) Θ) :
    w (w563421 D s) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := by
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (w713276 i)
  obtain ⟨-, hY, hT, -, -⟩ := hH (by rw [w749077]; exact h1)
  have hY' : w ((s 2 + s 3) / s 1) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) := hY
  have hT' : w (s 2 / s 3) * w (w563421 D (w023256 s)) ^ 7 ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (s 3 / s 1) ^ 3) (Θ ^ 7) := by
    rw [← map_pow, ← map_mul]; exact hT
  clear hY hT
  set X := w (s 3 / s 1) with w660390
  set R := w (s 2 / s 3) with w528665
  set T := w (w563421 D (w023256 s)) with w416322
  set Y := w ((s 2 + s 3) / s 1) with w948063
  set M := max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) with hM
  have w966046 : X ≠ 0 := by rw [w660390, map_div₀]; exact div_ne_zero (hw 3) (hw 1)
  have hX1 : X ≤ 1 := by
    rw [w660390, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 1))]; exact h3
  have hR1 : R ≤ 1 := by
    rw [w528665, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 3))]; exact h23
  have w759487 := w516606 D s hs w713276 hl
  have e : w563421 D s = s 2 / s 3 * (s 3 / s 1) * w563421 D (w023256 s) * (s 1 / s 0) +
      (s 2 + s 3) / s 1 * (s 1 / s 0) := by
    have := w713276 0; have := w713276 1; have := w713276 3
    field_simp
    linear_combination w759487
  have w754179 : w (s 1 / s 0) = 1 := by rw [map_div₀, h0, h1, div_self (h1 ▸ hw 1)]
  have hle : w (w563421 D s) ≤ max (R * X * T) Y := by
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le_max (le_of_eq ?_) (le_of_eq ?_)) <;>
      simp only [map_mul, w754179, mul_one] <;> rfl
  have hP : (R * X * T) ^ 7 ≤ M := by
    have e2 : (R * X * T) ^ 7 = R ^ 6 * (X ^ 7 * (R * T ^ 7)) := by
      rw [mul_pow, mul_pow, pow_succ R 6]
      rw [mul_assoc, mul_assoc, mul_left_comm (X ^ 7), ← mul_assoc R]
    rw [e2]
    refine le_trans (mul_le_of_le_one_left' (pow_le_one' hR1 6)) ?_
    rcases le_max_iff.1 hT' with h | h
    · refine le_trans (mul_le_mul_right h _) ?_
      have w694113 : X ^ 7 * (w 2 ^ 7 * Θ ^ 4 / X ^ 3) = w 2 ^ 7 * Θ ^ 4 * X ^ 4 := by
        rw [show X ^ 7 = X ^ 4 * X ^ 3 by rw [← pow_add], mul_comm, mul_comm (X ^ 4),
          ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 3 w966046)]
      rw [w694113]
      exact le_trans (mul_le_of_le_one_right' (pow_le_one' hX1 4)) (le_max_left _ _)
    · refine le_trans (mul_le_mul_right h _) ?_
      exact le_trans (mul_le_of_le_one_left' (pow_le_one' hX1 7)) (le_max_right _ _)
  calc w (w563421 D s) ^ 7 ≤ (max (R * X * T) Y) ^ 7 := pow_le_pow_left' hle 7
    _ ≤ M := by
      rcases le_total (R * X * T) Y with h | h
      · rw [max_eq_right h]; exact hY'
      · rw [max_eq_left h]; exact hP

theorem w821943 {a m Θ : Γ} (h : a ^ 7 ≤ m) (hm : m ^ 4 < Θ ^ 14) : a ^ 4 < Θ ^ 2 := by
  apply lt_of_pow_lt_pow_left₀ 7 zero_le
  rw [← pow_mul, ← pow_mul]
  calc a ^ (4 * 7) = (a ^ 7) ^ 4 := by rw [← pow_mul, mul_comm]
    _ ≤ m ^ 4 := pow_le_pow_left' h 4
    _ < Θ ^ (2 * 7) := hm

theorem w802642 {c x : Γ} (hc : c < 1) (hx : x ≠ 0) : c * x < x := by
  have h := mul_lt_mul_of_pos_right hc (zero_lt_iff.2 hx)
  rwa [one_mul] at h

theorem w297111 {t Θ : Γ} (hΘ : Θ ≠ 0) (w650868 : Θ < 1) (ht : t < 1) :
    (max (t ^ 7 * Θ ^ 4) (Θ ^ 7)) ^ 4 < Θ ^ 14 := by
  have w428469 : Θ ^ 14 ≠ 0 := pow_ne_zero _ hΘ
  rcases le_total (t ^ 7 * Θ ^ 4) (Θ ^ 7) with h | h
  · rw [max_eq_right h, ← pow_mul, show 7 * 4 = 14 + 14 by norm_num, pow_add]
    exact w802642 (pow_lt_one₀ zero_le w650868 (by norm_num)) w428469
  · rw [max_eq_left h, mul_pow, ← pow_mul, ← pow_mul,
      show 4 * 4 = 2 + 14 by norm_num, pow_add, ← mul_assoc]
    apply w802642 _ w428469
    have h1 : t ^ (7 * 4) < 1 := pow_lt_one₀ zero_le ht (by norm_num)
    have h2 : Θ ^ 2 ≤ 1 := pow_le_one₀ zero_le (le_of_lt w650868)
    calc t ^ (7 * 4) * Θ ^ 2 ≤ t ^ (7 * 4) := mul_le_of_le_one_right' h2
      _ < 1 := h1

theorem w894716 {t Θ : Γ} (hΘ : Θ ≠ 0) (w650868 : Θ < 1) (ht : t < 1) :
    (max (t ^ 14 * Θ ^ 8) (Θ ^ 14)) ^ 4 < Θ ^ 14 := by
  have w428469 : Θ ^ 14 ≠ 0 := pow_ne_zero _ hΘ
  rcases le_total (t ^ 14 * Θ ^ 8) (Θ ^ 14) with h | h
  · rw [max_eq_right h, ← pow_mul, show 14 * 4 = 42 + 14 by norm_num, pow_add]
    exact w802642 (pow_lt_one₀ zero_le w650868 (by norm_num)) w428469
  · rw [max_eq_left h, mul_pow, ← pow_mul, ← pow_mul,
      show 8 * 4 = 18 + 14 by norm_num, pow_add, ← mul_assoc]
    apply w802642 _ w428469
    have h1 : t ^ (14 * 4) < 1 := pow_lt_one₀ zero_le ht (by norm_num)
    have h2 : Θ ^ 18 ≤ 1 := pow_le_one₀ zero_le (le_of_lt w650868)
    calc t ^ (14 * 4) * Θ ^ 18 ≤ t ^ (14 * 4) := mul_le_of_le_one_right' h2
      _ < 1 := h1

theorem w361131 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (h1 : s 1 ≠ 0) (h3 : s 3 ≠ 0) : lam D (w023256 s) = -lam D s := by
  have w350689 : w023256 s 1 = s 3 := rfl
  have w773225 : w023256 s 3 = s 1 := rfl
  simp only [lam, v407895]
  rw [w350689, w773225]
  simp only [Derivation.leibniz_div, smul_eq_mul]
  generalize s 1 = a at *
  generalize s 3 = c at *
  generalize D a = A
  generalize D c = C
  field_simp
  ring

theorem w122033 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) : w 7 = 1 := by
  have w376869 : w 8 < w (-1) := by
    rw [Valuation.map_neg, map_one, show (8 : F) = 2 ^ 3 by norm_num, map_pow]
    exact pow_lt_one₀ zero_le h2 (by norm_num)
  have := Valuation.map_add_eq_of_lt_left w w376869
  rwa [show (-1 + 8 : F) = 7 by norm_num, Valuation.map_neg, map_one] at this

theorem w474809 {R X Z Θ t : Γ} (hR1 : R ≤ 1) (hX1 : X ≤ 1)
    (hz : R * X ^ 2 * Z ^ 4 ≤ t ^ 4 * Θ ^ 2) (ht : t < 1) (hΘ : Θ ≠ 0) :
    (R * X * Z) ^ 4 < Θ ^ 2 := by
  calc (R * X * Z) ^ 4 = R ^ 3 * X ^ 2 * (R * X ^ 2 * Z ^ 4) := by
        rw [mul_pow, mul_pow, pow_succ R 3, show X ^ 4 = X ^ 2 * X ^ 2 by rw [← pow_add]]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ ≤ R * X ^ 2 * Z ^ 4 := mul_le_of_le_one_left'
        (mul_le_one' (pow_le_one' hR1 3) (pow_le_one' hX1 2))
    _ ≤ t ^ 4 * Θ ^ 2 := hz
    _ < Θ ^ 2 := w802642 (pow_lt_one₀ zero_le ht (by norm_num)) (pow_ne_zero _ hΘ)

theorem w020717 {R X T Θ t : Γ} (hR1 : R ≤ 1) (hX1 : X ≤ 1) (w966046 : X ≠ 0)
    (hT : R * T ^ 7 ≤ max (t ^ 7 * Θ ^ 4 / X ^ 3) (Θ ^ 7)) (ht : t < 1) (hΘ : Θ ≠ 0)
    (w650868 : Θ < 1) : (R * X * T ^ 2) ^ 4 < Θ ^ 2 := by
  refine w821943 ?_ (w894716 hΘ w650868 ht)
  calc (R * X * T ^ 2) ^ 7 = R ^ 5 * (X ^ 7 * (R * T ^ 7) ^ 2) := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_pow, ← pow_mul,
          show R ^ 7 = R ^ 5 * R ^ 2 by rw [← pow_add]]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ ≤ X ^ 7 * (R * T ^ 7) ^ 2 := mul_le_of_le_one_left' (pow_le_one' hR1 5)
    _ ≤ max (t ^ 14 * Θ ^ 8) (Θ ^ 14) := by
        rcases le_max_iff.1 hT with h | h
        · refine le_trans (mul_le_mul_right (pow_le_pow_left' h 2) _) ?_
          have w033666 : X ^ 7 * (t ^ 7 * Θ ^ 4 / X ^ 3) ^ 2 = X * (t ^ 14 * Θ ^ 8) := by
            rw [div_pow, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul,
              show X ^ 7 = X * X ^ (3 * 2) by rw [← pow_succ'], mul_assoc,
              mul_div_cancel₀ _ (pow_ne_zero _ w966046)]
          rw [w033666]
          exact le_trans (mul_le_of_le_one_left' hX1) (le_max_left _ _)
        · refine le_trans (mul_le_mul_right (pow_le_pow_left' h 2) _) ?_
          rw [← pow_mul]
          exact le_trans (mul_le_of_le_one_left' (pow_le_one' hX1 7)) (le_max_right _ _)

theorem w180093 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (Θ : Γ) (hs : s 0 + s 1 + s 2 + s 3 = 0)
    (w713276 : ∀ i, s i ≠ 0) (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0)
    (h0 : w (s 0) = n746359 w s) (h1 : w (s 1) = n746359 w s) (h23 : w (s 2) ≤ w (s 3))
    (h3 : w (s 3) ≤ w (s 1)) (hH : w960669 D w δ (w023256 s) Θ) (hΘ : Θ ≠ 0) (w650868 : Θ < 1)
    (h2 : w 2 < 1) (hz : w574720 D w (w023256 s) ≤ w 2 ^ 4 * Θ ^ 2) :
    w (v930430 D s 1) ^ 4 < Θ ^ 2 := by
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (w713276 i)
  have hs0 := w713276 0
  have hs1 := w713276 1
  have w344415 := w713276 2
  have w874173 := w713276 3
  obtain ⟨-, -, hT, -, -⟩ := hH (by rw [w749077]; exact h1)
  have hT' : w (s 2 / s 3) * w (w563421 D (w023256 s)) ^ 7 ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (s 3 / s 1) ^ 3) (Θ ^ 7) := by
    rw [← map_pow, ← map_mul]; exact hT
  clear hT
  set c : F := if w (s 2) < w (s 3) then 1 / 7 else 1 with hc
  have hz' : w (s 2 / s 3) * w (s 3 / s 1) ^ 2 * w (v930430 D (w023256 s) c) ^ 4 ≤ w 2 ^ 4 * Θ ^ 2 := by
    have e : s 2 * s 3 * s 1 * v930430 D (w023256 s) c ^ 4 / s 0 ^ 3 =
        s 2 / s 3 * (s 3 / s 1) ^ 2 * v930430 D (w023256 s) c ^ 4 * (s 1 / s 0) ^ 3 := by
      field_simp
    have w754179 : w (s 1 / s 0) = 1 := by rw [map_div₀, h0, h1, div_self (h1 ▸ hw 1)]
    have hz2 : w574720 D w (w023256 s) = w (s 2 * s 3 * s 1 * v930430 D (w023256 s) c ^ 4 / s 0 ^ 3) := rfl
    rw [hz2, e, map_mul, map_pow w (s 1 / s 0), w754179, one_pow, mul_one, map_mul, map_mul,
      map_pow, map_pow] at hz
    exact hz
  have w308160 : lam D s ≠ 0 := by
    intro w918091
    apply hl
    have : D (s 1 / s 3) = 0 := by
      have h' : D (s 1 / s 3) / (s 1 / s 3) = 0 := w918091
      rcases div_eq_zero_iff.1 h' with h'' | h''
      · exact h''
      · exact absurd h'' (div_ne_zero hs1 w874173)
    rw [Derivation.leibniz_div, smul_eq_mul] at this
    rcases mul_eq_zero.1 this with h'' | h''
    · exact absurd h'' (pow_ne_zero _ (inv_ne_zero w874173))
    · simpa [smul_eq_mul] using h''
  have hwr := w017049 D s hs w713276 hl
  rw [w361131 D s hs1 w874173] at hwr
  have e2 : v930430 D (w023256 s) 1 = v930430 D (w023256 s) c + (1 - c) * w563421 D (w023256 s) ^ 2 := by
    simp only [v930430]; ring
  have hk : s 0 * v930430 D s 1 + s 2 * v930430 D (w023256 s) 1 = 0 := by
    have w532320 : (s 1 * s 3 * lam D s ^ 3) * (s 0 * v930430 D s 1 + s 2 * v930430 D (w023256 s) 1) = 0 := by
      linear_combination hwr
    rcases mul_eq_zero.1 w532320 with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero hs1 w874173) (pow_ne_zero _ w308160))
    · exact h
  have w694113 : v930430 D s 1 = -(s 2 / s 3 * (s 3 / s 1) * (s 1 / s 0)) *
      (v930430 D (w023256 s) c + (1 - c) * w563421 D (w023256 s) ^ 2) := by
    rw [← e2, show s 2 / s 3 * (s 3 / s 1) * (s 1 / s 0) = s 2 / s 0 by field_simp]
    field_simp
    linear_combination hk
  have w754179 : w (s 1 / s 0) = 1 := by rw [map_div₀, h0, h1, div_self (h1 ▸ hw 1)]
  set X := w (s 3 / s 1) with w660390
  set R := w (s 2 / s 3) with w528665
  set T := w (w563421 D (w023256 s)) with w416322
  set Z := w (v930430 D (w023256 s) c) with w675658
  have w966046 : X ≠ 0 := by rw [w660390, map_div₀]; exact div_ne_zero (hw 3) (hw 1)
  have hX1 : X ≤ 1 := by
    rw [w660390, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 1))]; exact h3
  have hR1 : R ≤ 1 := by
    rw [w528665, map_div₀, div_le_one₀ (zero_lt_iff.2 (hw 3))]; exact h23
  have hc1 : w (1 - c) ≤ 1 := by
    rw [hc]
    split_ifs
    · have h7 := w122033 w h2
      have w382981 : (7 : F) ≠ 0 := by
        intro h; rw [h, map_zero] at h7; exact zero_ne_one h7
      refine le_trans (Valuation.map_sub _ _ _) (max_le (le_of_eq (map_one w)) (le_of_eq ?_))
      rw [map_div₀, map_one, h7, div_one]
    · rw [sub_self, map_zero]; exact zero_le
  have hle : w (v930430 D s 1) ≤ max (R * X * Z) (R * X * T ^ 2) := by
    rw [w694113, map_mul, Valuation.map_neg, map_mul, map_mul, w754179, mul_one]
    refine le_trans (mul_le_mul_right (Valuation.map_add _ _ _) _) ?_
    rcases le_total (w (v930430 D (w023256 s) c)) (w ((1 - c) * w563421 D (w023256 s) ^ 2)) with h | h
    · rw [max_eq_right h]
      refine le_trans ?_ (le_max_right _ _)
      rw [map_mul, map_pow]
      exact mul_le_mul_right (mul_le_of_le_one_left' hc1) _
    · rw [max_eq_left h]; exact le_max_left _ _
  have w562518 : w 8 < 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_lt_one₀ zero_le h2 (by norm_num)
  have hA : (R * X * Z) ^ 4 < Θ ^ 2 := w474809 hR1 hX1 hz' h2 hΘ
  have hB : (R * X * T ^ 2) ^ 4 < Θ ^ 2 := w020717 hR1 hX1 w966046 hT' h2 hΘ w650868
  calc w (v930430 D s 1) ^ 4 ≤ (max (R * X * Z) (R * X * T ^ 2)) ^ 4 := pow_le_pow_left' hle 4
    _ < Θ ^ 2 := by
      rcases le_total (R * X * Z) (R * X * T ^ 2) with h | h
      · rw [max_eq_right h]; exact hB
      · rw [max_eq_left h]; exact hA

theorem w501353 {F : Type} [Field F] (w : Valuation F Γ) (u b : Fin 4 → F)
    (w713276 : ∀ i, u i ≠ 0) (hb : b ∈ [u, w023256 u]) (i : Fin 4) : w859662 w b i ≠ 0 := by
  have hb' : ∀ j, b j ≠ 0 := by
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact w713276
    · rw [List.mem_singleton.1 h]; intro j; fin_cases j <;> exact w713276 _
  unfold w859662
  exact hb' _

theorem w068483 {F : Type} (s : Fin 4 → F) : w023256 (w023256 s) = s := by
  funext i; fin_cases i <;> rfl

theorem w246282 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (hl : lam D s ≠ 0) : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0 := by
  intro h; apply hl
  simp only [lam, v407895, Derivation.leibniz_div, smul_eq_mul, h, mul_zero, zero_div]

theorem w362121 {a b c : Γ} (ha : a ^ 4 < c) (hb : b ^ 4 < c) : (max a b) ^ 4 < c := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

theorem w737155 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (Θ : Γ) (w713276 : ∀ i, s i ≠ 0)
    (h0 : w (s 0) = n746359 w s) (h1 : w (s 1) = n746359 w s) (h23 : w (s 2) ≤ w (s 3))
    (h3 : w (s 3) ≤ w (s 1)) (h2 : w 2 < 1) (hΘ : Θ ≠ 0) (hz : w574720 D w s ≤ w 2 ^ 4 * Θ ^ 2) :
    w (v930430 D s 1) ^ 4 < Θ ^ 2 := by
  have hs0 := w713276 0
  have hs1 := w713276 1
  have w344415 := w713276 2
  have w874173 := w713276 3
  have hc : ¬ w (s 0) < w (s 1) := by rw [h0, h1]; exact lt_irrefl _
  have hz2 : w574720 D w s = w (s 0 * s 1 * s 3 * v930430 D s 1 ^ 4 / s 2 ^ 3) := by
    simp only [w574720, hc, ite_false]
  have e : v930430 D s 1 ^ 4 = s 0 * s 1 * s 3 * v930430 D s 1 ^ 4 / s 2 ^ 3 *
      (s 2 ^ 3 / (s 0 * s 1 * s 3)) := by
    field_simp
  have w739633 : w (s 2) ≤ w (s 0) := by rw [h0, ← h1]; exact le_trans h23 h3
  have h21 : w (s 2) ≤ w (s 1) := le_trans h23 h3
  have hq : w (s 2 ^ 3 / (s 0 * s 1 * s 3)) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2
      (mul_ne_zero (mul_ne_zero hs0 hs1) w874173))), map_pow, map_mul, map_mul]
    calc w (s 2) ^ 3 = w (s 2) * w (s 2) * w (s 2) := by rw [pow_succ, pow_two]
      _ ≤ w (s 0) * w (s 1) * w (s 3) := mul_le_mul' (mul_le_mul' w739633 h21) h23
  have w562518 : w 8 < 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_lt_one₀ zero_le h2 (by norm_num)
  calc w (v930430 D s 1) ^ 4 = w (v930430 D s 1 ^ 4) := (map_pow _ _ _).symm
    _ = w (s 0 * s 1 * s 3 * v930430 D s 1 ^ 4 / s 2 ^ 3) * w (s 2 ^ 3 / (s 0 * s 1 * s 3)) := by
        conv_lhs => rw [e]
        rw [map_mul]
    _ ≤ w (s 0 * s 1 * s 3 * v930430 D s 1 ^ 4 / s 2 ^ 3) := mul_le_of_le_one_right' hq
    _ ≤ w 2 ^ 4 * Θ ^ 2 := by rw [← hz2]; exact hz
    _ < Θ ^ 2 := w802642 (pow_lt_one₀ zero_le h2 (by norm_num)) (pow_ne_zero _ hΘ)

theorem w317698 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u)
    (S : v895175 2 K F D) {L Θ : Γ} (hN : w582286 u S L Θ) (w512847 : w526652 u S Θ) (hY : w749538 u S Θ)
    {b : Fin 4 → F} (hb : b ∈ [u, w023256 u]) (hmax : w680947 D S.w579066 S.δ0 b = w580876 D S.w579066 S.δ0 u)
    (d : S.Dir) (h3 : ¬ S.w579066 (w859662 S.w579066 b 3) = n746359 S.w579066 u) (hs : w859662 (S.w d) b = w859662 S.w579066 b) :
    S.w d (w859662 (S.w d) b 0 * w859662 (S.w d) b 1 * w281531 D (S.δ d) (w859662 (S.w d) b)
      (if S.w d (w859662 (S.w d) b 0) < S.w d (w859662 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (w859662 S.w579066 b 0 * w859662 S.w579066 b 1 * w281531 D S.δ0 (w859662 S.w579066 b)
      (if S.w579066 (w859662 S.w579066 b 0) < S.w579066 (w859662 S.w579066 b 1) then 1 / 7 else 0) ^ 4) := by
  have hsum : ∑ i, u i = 0 := hu.eq
  obtain ⟨-, -, hcd, hc0⟩ := w593607 S u b hsum hb hu.ne h3 d
  simp only [hcd, hc0, ite_false]
  rw [hs]
  have hsne : ∀ i, w859662 S.w579066 b i ≠ 0 := w501353 S.w579066 u b hu.ne hb
  have w122819 : w859662 S.w579066 b 0 + w859662 S.w579066 b 1 + w859662 S.w579066 b 2 + w859662 S.w579066 b 3 = 0 := by
    have := w532358 S.w579066 u b hsum hb; rwa [Fin.sum_univ_four] at this
  obtain ⟨t0, t1, -, w823203⟩ := w003442 S.w579066 u b hsum hb h3
  have hA : n746359 S.w579066 (w859662 S.w579066 b) = n746359 S.w579066 u := w509598 S.w579066 u b hb
  obtain ⟨-, h23⟩ := w910518 S.w579066 b
  have w391890 : u ∈ [u, w023256 u] := by simp
  have w627908 : w960669 D S.w579066 S.δ0 (w023256 (w859662 S.w579066 b)) Θ ∧ lam D (w859662 S.w579066 b) ≠ 0 ∧
      (w476996 D S.w579066 u = w574720 D S.w579066 (w859662 S.w579066 b) ∨
        w476996 D S.w579066 u = w574720 D S.w579066 (w023256 (w859662 S.w579066 b))) := by
    obtain ⟨w262360, -, -, -, -, ⟨w605702, -, w119855, w775326⟩, -⟩ := hN
    have w308160 : lam D (w859662 S.w579066 u) ≠ 0 := by
      intro h0; rw [h0, map_zero] at w605702; exact w262360 w605702.symm
    have w899080 : w476996 D S.w579066 u = w574720 D S.w579066 (w859662 S.w579066 u) ∨
        w476996 D S.w579066 u = w574720 D S.w579066 (w023256 (w859662 S.w579066 u)) := by
      unfold w476996; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact ⟨w775326, w308160, w899080⟩
    · rw [List.mem_singleton.1 h, w783618, w068483,
        w361131 D _ (w501353 S.w579066 u u hu.ne w391890 1)
          (w501353 S.w579066 u u hu.ne w391890 3)]
      exact ⟨w119855, neg_ne_zero.2 w308160, w899080.symm⟩
  set s := w859662 S.w579066 b with w361782
  have w918091 : S.w579066 (s 0) = n746359 S.w579066 s := by rw [hA]; exact t0
  have w860464 : S.w579066 (s 1) = n746359 S.w579066 s := by rw [hA]; exact t1
  have h31 : S.w579066 (s 3) ≤ S.w579066 (s 1) := by rw [t1]; exact le_of_lt w823203
  obtain ⟨-, -, w423507, -, w155282, -, -⟩ := hN
  have w279899 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have w503105 : S.w579066 2 < 1 := by
    have := S.small; rwa [Nat.cast_ofNat] at this
  have w650868 : Θ < 1 := w155282
  have hl := w246282 D s w627908.2.1
  have htA : S.w579066 (w563421 D s) ^ 4 < Θ ^ 2 := w821943
    (w498069 D S.w579066 S.δ0 s Θ w122819 hsne hl w918091 w860464 h23 h31 w627908.1)
    (w297111 w423507 w650868 w503105)
  have w100591 : S.w579066 (v930430 D s 1) ^ 4 < Θ ^ 2 := by
    rcases w627908.2.2 with h | h
    · exact w737155 D S.w579066 s Θ hsne w918091 w860464 h23 h31 w503105 w423507 (by rw [← h]; exact w512847.1)
    · exact w180093 D S.w579066 S.δ0 s Θ w122819 hsne hl w918091 w860464 h23 h31 w627908.1 w423507 w650868 w503105
        (by rw [← h]; exact w512847.1)
  have w817560 : S.w579066 (w563421 D s) ≤ 1 := le_of_lt (lt_of_pow_lt_pow_left₀ 4 zero_le
    (by rw [one_pow]; exact lt_trans htA (pow_lt_one₀ zero_le w650868 (by norm_num))))
  have w121947 : D (w563421 D s) / lam D s = v930430 D s 1 - w563421 D s - w563421 D s ^ 2 := by simp only [v930430]; ring
  have w378312 : S.w579066 (D (w563421 D s) / lam D s) ^ 4 < Θ ^ 2 := by
    rw [w121947]
    have hsq : S.w579066 (w563421 D s ^ 2) ≤ S.w579066 (w563421 D s) := by
      rw [map_pow, pow_two]; exact mul_le_of_le_one_left' w817560
    have hle : S.w579066 (v930430 D s 1 - w563421 D s - w563421 D s ^ 2) ≤ max (S.w579066 (v930430 D s 1)) (S.w579066 (w563421 D s)) :=
      le_trans (Valuation.map_sub _ _ _) (max_le (Valuation.map_sub _ _ _)
        (le_trans hsq (le_max_right _ _)))
    exact lt_of_le_of_lt (pow_le_pow_left' hle 4) (w362121 w100591 htA)
  have hM : (max (S.w579066 (w563421 D s)) (S.w579066 (D (w563421 D s) / lam D s))) ^ 4 < Θ ^ 2 :=
    w362121 htA w378312
  have hnA : n746359 S.w579066 s ≠ 0 := by
    rw [← w918091]; exact (Valuation.ne_zero_iff _).2 (hsne 0)
  have hyc : S.w579066 2 ^ 4 * Θ ^ 2 ≤ S.w579066 (w281531 D S.δ0 s 0) ^ 4 := by
    have h1 := hY.1
    rw [← hmax] at h1
    have e : w680947 D S.w579066 S.δ0 b = S.w579066 (w281531 D S.δ0 s 0) ^ 4 := by
      show S.w579066 (s 0 * s 1 * w281531 D S.δ0 s (if S.w579066 (s 0) < S.w579066 (s 1) then 1 / 7 else 0) ^ 4) /
        n746359 S.w579066 s ^ 2 = _
      simp only [hc0, ite_false]
      rw [map_mul, map_mul, map_pow, w918091, w860464, ← pow_two,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hnA)]
    rwa [e] at h1
  have w919761 : S.w579066 2 ≠ 0 := (Valuation.ne_zero_iff _).2 w279899
  have hlt : S.w579066 2 * max (S.w579066 (w563421 D s)) (S.w579066 (D (w563421 D s) / lam D s)) <
      S.w579066 (w281531 D S.δ0 s 0) := by
    apply lt_of_pow_lt_pow_left₀ 4 zero_le
    rw [mul_pow]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hM (zero_lt_iff.2 (pow_ne_zero 4 w919761))) hyc
  have w399197 := w601689 S d s (hsne 1) (hsne 3) w627908.2.1
  have w437627 : w281531 D S.δ0 s 0 ≠ 0 := by
    intro h; rw [h, map_zero] at hlt; exact not_lt_of_ge zero_le hlt
  have hx : s 0 * s 1 ≠ 0 := mul_ne_zero (hsne 0) (hsne 1)
  by_cases w441784 : w281531 D (S.δ d) s 0 - w281531 D S.δ0 s 0 = 0
  · rw [sub_eq_zero.1 w441784]
  · exact w943752 S d (s 0 * s 1) (w281531 D (S.δ d) s 0) (w281531 D S.δ0 s 0) hx w437627
      (w425041 ((Valuation.ne_zero_iff _).2 w441784) ((Valuation.ne_zero_iff _).2 w437627)
        (by rw [S.w342915, S.w342915]) (lt_of_le_of_lt w399197 hlt))

theorem w729308 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w859662 w b 2 = (if w (b 3) < w (b 2) then b 3 else b 2) ∧
      w859662 w b 3 = (if w (b 3) < w (b 2) then b 2 else b 3) := by
  unfold w859662; split_ifs <;> simp [Equiv.swap_apply_def]

theorem w155926 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (b : Fin 4 → F) (w713276 : ∀ i, b i ≠ 0) (d : S.Dir)
    (h0 : w859662 (S.w d) b 0 = w859662 S.w579066 b 0) (h1 : w859662 (S.w d) b 1 = w859662 S.w579066 b 1)
    (hs : w859662 (S.w d) b ≠ w859662 S.w579066 b) :
    S.w579066 (w859662 S.w579066 b 2) = S.w579066 (w859662 S.w579066 b 3) ∧
      S.w d (w859662 S.w579066 b 3) < S.w d (w859662 S.w579066 b 2) ∧
      w859662 (S.w d) b = w859662 S.w579066 b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4)) := by
  have hlt : ∀ {i j : Fin 4}, S.w579066 (b i) < S.w579066 (b j) → S.w d (b i) < S.w d (b j) := by
    intro i j h
    apply w982526 ((Valuation.ne_zero_iff _).2 (w713276 j))
    rw [S.size, S.size]
    exact w425041 ((Valuation.ne_zero_iff _).2 (w713276 i)) ((Valuation.ne_zero_iff _).2 (w713276 j))
      (by rw [S.w342915, S.w342915]) h
  obtain ⟨d2, d3⟩ := w729308 (S.w d) b
  obtain ⟨c2, w915672⟩ := w729308 S.w579066 b
  have key : ¬ S.w579066 (b 3) < S.w579066 (b 2) ∧ S.w d (b 3) < S.w d (b 2) := by
    by_contra hc
    apply hs
    have w417024 : w859662 (S.w d) b 2 = w859662 S.w579066 b 2 ∧ w859662 (S.w d) b 3 = w859662 S.w579066 b 3 := by
      rw [d2, d3, c2, w915672]
      by_cases hc0 : S.w579066 (b 3) < S.w579066 (b 2)
      · simp [hc0, hlt hc0]
      · have hcd : ¬ S.w d (b 3) < S.w d (b 2) := fun h => hc ⟨hc0, h⟩
        simp [hc0, hcd]
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact w417024.1
    · exact w417024.2
  obtain ⟨hc0, hcd⟩ := key
  have w039105 : S.w579066 (b 2) = S.w579066 (b 3) := by
    rcases lt_or_eq_of_le (not_lt.1 hc0) with h | h
    · exact absurd (hlt h) (not_lt.2 (le_of_lt hcd))
    · exact h
  rw [c2, w915672]
  simp only [hc0, ite_false]
  refine ⟨w039105, hcd, ?_⟩
  funext i
  fin_cases i
  · simpa [Equiv.swap_apply_def] using h0
  · simpa [Equiv.swap_apply_def] using h1
  · simp [d2, w915672, hc0, hcd]
  · simp [d3, c2, hc0, hcd]

theorem w505628 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u)
    (S : v895175 2 K F D) {L Θ : Γ} (hN : w582286 u S L Θ) (w512847 : w526652 u S Θ) (hY : w749538 u S Θ)
    {b : Fin 4 → F} (hb : b ∈ [u, w023256 u]) (hmax : w680947 D S.w579066 S.δ0 b = w580876 D S.w579066 S.δ0 u)
    (h3 : ¬ S.w579066 (w859662 S.w579066 b 3) = n746359 S.w579066 u) :
    w960669 D S.w579066 S.δ0 (w023256 (w859662 S.w579066 b)) Θ ∧ lam D (w859662 S.w579066 b) ≠ 0 ∧
      (w476996 D S.w579066 u = w574720 D S.w579066 (w859662 S.w579066 b) ∨ w476996 D S.w579066 u = w574720 D S.w579066 (w023256 (w859662 S.w579066 b))) ∧
      S.w579066 (w563421 D (w859662 S.w579066 b)) ^ 4 < Θ ^ 2 ∧
      S.w579066 (D (w563421 D (w859662 S.w579066 b)) / lam D (w859662 S.w579066 b)) ^ 4 < Θ ^ 2 ∧
      S.w579066 2 ^ 4 * Θ ^ 2 ≤ S.w579066 (w281531 D S.δ0 (w859662 S.w579066 b) 0) ^ 4 := by
  have hsum : ∑ i, u i = 0 := hu.eq
  have hsne : ∀ i, w859662 S.w579066 b i ≠ 0 := w501353 S.w579066 u b hu.ne hb
  have w122819 : w859662 S.w579066 b 0 + w859662 S.w579066 b 1 + w859662 S.w579066 b 2 + w859662 S.w579066 b 3 = 0 := by
    have := w532358 S.w579066 u b hsum hb; rwa [Fin.sum_univ_four] at this
  obtain ⟨t0, t1, -, w823203⟩ := w003442 S.w579066 u b hsum hb h3
  have hc0 : ¬ S.w579066 (w859662 S.w579066 b 0) < S.w579066 (w859662 S.w579066 b 1) := by rw [t0, t1]; exact lt_irrefl _
  have hA : n746359 S.w579066 (w859662 S.w579066 b) = n746359 S.w579066 u := w509598 S.w579066 u b hb
  obtain ⟨-, h23⟩ := w910518 S.w579066 b
  have w391890 : u ∈ [u, w023256 u] := by simp
  have w627908 : w960669 D S.w579066 S.δ0 (w023256 (w859662 S.w579066 b)) Θ ∧ lam D (w859662 S.w579066 b) ≠ 0 ∧
      (w476996 D S.w579066 u = w574720 D S.w579066 (w859662 S.w579066 b) ∨
        w476996 D S.w579066 u = w574720 D S.w579066 (w023256 (w859662 S.w579066 b))) := by
    obtain ⟨w262360, -, -, -, -, ⟨w605702, -, w119855, w775326⟩, -⟩ := hN
    have w308160 : lam D (w859662 S.w579066 u) ≠ 0 := by
      intro h0; rw [h0, map_zero] at w605702; exact w262360 w605702.symm
    have w899080 : w476996 D S.w579066 u = w574720 D S.w579066 (w859662 S.w579066 u) ∨
        w476996 D S.w579066 u = w574720 D S.w579066 (w023256 (w859662 S.w579066 u)) := by
      unfold w476996; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact ⟨w775326, w308160, w899080⟩
    · rw [List.mem_singleton.1 h, w783618, w068483,
        w361131 D _ (w501353 S.w579066 u u hu.ne w391890 1)
          (w501353 S.w579066 u u hu.ne w391890 3)]
      exact ⟨w119855, neg_ne_zero.2 w308160, w899080.symm⟩
  refine ⟨w627908.1, w627908.2.1, w627908.2.2, ?_⟩
  set s := w859662 S.w579066 b with w361782
  have w918091 : S.w579066 (s 0) = n746359 S.w579066 s := by rw [hA]; exact t0
  have w860464 : S.w579066 (s 1) = n746359 S.w579066 s := by rw [hA]; exact t1
  have h31 : S.w579066 (s 3) ≤ S.w579066 (s 1) := by rw [t1]; exact le_of_lt w823203
  obtain ⟨-, -, w423507, -, w155282, -, -⟩ := hN
  have w503105 : S.w579066 2 < 1 := by
    have := S.small; rwa [Nat.cast_ofNat] at this
  have w650868 : Θ < 1 := w155282
  have hl := w246282 D s w627908.2.1
  have htA : S.w579066 (w563421 D s) ^ 4 < Θ ^ 2 := w821943
    (w498069 D S.w579066 S.δ0 s Θ w122819 hsne hl w918091 w860464 h23 h31 w627908.1)
    (w297111 w423507 w650868 w503105)
  have w100591 : S.w579066 (v930430 D s 1) ^ 4 < Θ ^ 2 := by
    rcases w627908.2.2 with h | h
    · exact w737155 D S.w579066 s Θ hsne w918091 w860464 h23 h31 w503105 w423507 (by rw [← h]; exact w512847.1)
    · exact w180093 D S.w579066 S.δ0 s Θ w122819 hsne hl w918091 w860464 h23 h31 w627908.1 w423507 w650868 w503105
        (by rw [← h]; exact w512847.1)
  have w817560 : S.w579066 (w563421 D s) ≤ 1 := le_of_lt (lt_of_pow_lt_pow_left₀ 4 zero_le
    (by rw [one_pow]; exact lt_trans htA (pow_lt_one₀ zero_le w650868 (by norm_num))))
  have w121947 : D (w563421 D s) / lam D s = v930430 D s 1 - w563421 D s - w563421 D s ^ 2 := by simp only [v930430]; ring
  have w378312 : S.w579066 (D (w563421 D s) / lam D s) ^ 4 < Θ ^ 2 := by
    rw [w121947]
    have hsq : S.w579066 (w563421 D s ^ 2) ≤ S.w579066 (w563421 D s) := by
      rw [map_pow, pow_two]; exact mul_le_of_le_one_left' w817560
    have hle : S.w579066 (v930430 D s 1 - w563421 D s - w563421 D s ^ 2) ≤ max (S.w579066 (v930430 D s 1)) (S.w579066 (w563421 D s)) :=
      le_trans (Valuation.map_sub _ _ _) (max_le (Valuation.map_sub _ _ _)
        (le_trans hsq (le_max_right _ _)))
    exact lt_of_le_of_lt (pow_le_pow_left' hle 4) (w362121 w100591 htA)
  have hnA : n746359 S.w579066 s ≠ 0 := by
    rw [← w918091]; exact (Valuation.ne_zero_iff _).2 (hsne 0)
  have hyc : S.w579066 2 ^ 4 * Θ ^ 2 ≤ S.w579066 (w281531 D S.δ0 s 0) ^ 4 := by
    have h1 := hY.1
    rw [← hmax] at h1
    have e : w680947 D S.w579066 S.δ0 b = S.w579066 (w281531 D S.δ0 s 0) ^ 4 := by
      show S.w579066 (s 0 * s 1 * w281531 D S.δ0 s (if S.w579066 (s 0) < S.w579066 (s 1) then 1 / 7 else 0) ^ 4) /
        n746359 S.w579066 s ^ 2 = _
      simp only [hc0, ite_false]
      rw [map_mul, map_mul, map_pow, w918091, w860464, ← pow_two,
        mul_div_cancel_left₀ _ (pow_ne_zero 2 hnA)]
    rwa [e] at h1
  exact ⟨htA, w378312, hyc⟩

namespace w615768

theorem w029357 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (s : Fin 4 → F) (Θ : Γ) (w713276 : ∀ i, s i ≠ 0)
    (h1 : w (s 1) = n746359 w s) (h23 : w (s 2) = w (s 3)) (w081924 : w (s 2 + s 3) = w (s 3))
    (hH : w960669 D w δ (w023256 s) Θ) (w650868 : Θ < 1) (h2 : w 2 < 1) :
    w (s 3 / s 1) = Θ ∧ w (w563421 D (w023256 s)) < 1 ∧ w (w721339 D δ (w023256 s)) ≤ 1 := by
  have hw : ∀ i, w (s i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (w713276 i)
  obtain ⟨-, -, hT, w513829, hE⟩ := hH (by rw [w749077]; exact h1)
  have hc : ¬ w (w023256 s 0 + w023256 s 1) < w (w023256 s 1) := by
    change ¬ w (s 2 + s 3) < w (s 3)
    rw [w081924]; exact lt_irrefl _
  rw [if_neg hc] at hE
  change w (s 3 / s 1) = Θ at hE
  have hT' : w (s 2 / s 3) * w (w563421 D (w023256 s)) ^ 7 ≤
      max (w 2 ^ 7 * Θ ^ 4 / w (s 3 / s 1) ^ 3) (Θ ^ 7) := by
    rw [← map_pow, ← map_mul]; exact hT
  have hJ' : w ((s 2 / s 3) ^ 2 * w721339 D δ (w023256 s) ^ 14) ≤ max (w 2 ^ 7) (w (s 2 / s 3) ^ 2) :=
    w513829
  clear hT w513829
  have hR : w (s 2 / s 3) = 1 := by rw [map_div₀, h23, div_self (hw 3)]
  have w423507 : Θ ≠ 0 := by
    rw [← hE, map_div₀]; exact div_ne_zero (hw 3) (hw 1)
  have w353514 : w 2 ^ 7 < 1 := pow_lt_one₀ zero_le' h2 (by norm_num)
  refine ⟨hE, ?_, ?_⟩
  · rw [hR, one_mul, hE] at hT'
    have e : w 2 ^ 7 * Θ ^ 4 / Θ ^ 3 = w 2 ^ 7 * Θ := by
      rw [mul_div_assoc, pow_succ Θ 3, mul_div_cancel_left₀ _ (pow_ne_zero 3 w423507)]
    rw [e] at hT'
    have hm : max (w 2 ^ 7 * Θ) (Θ ^ 7) < 1 := by
      refine max_lt ?_ (pow_lt_one₀ zero_le' w650868 (by norm_num))
      calc w 2 ^ 7 * Θ ≤ w 2 ^ 7 * 1 := mul_le_mul' le_rfl w650868.le
        _ = w 2 ^ 7 := mul_one _
        _ < 1 := w353514
    by_contra h
    push_neg at h
    exact absurd (lt_of_le_of_lt hT' hm) (not_lt.2 (one_le_pow₀ h))
  · rw [map_mul, map_pow, map_pow, hR, one_pow, one_mul, max_eq_right w353514.le] at hJ'
    by_contra h
    push_neg at h
    exact absurd hJ' (not_le.2 (one_lt_pow₀ h (by norm_num)))

theorem w483912 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (w039105 : S.w579066 g = S.w579066 h) (hlt : S.w d h < S.w d g) : S.w579066 (g + h) = S.w579066 h := by
  by_contra w713276
  have hle : S.w579066 (g + h) ≤ S.w579066 h := by
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_of_eq w039105) le_rfl)
  have w262220 : S.w579066 (g + h) < S.w579066 (-h) := by
    rw [Valuation.map_neg]; exact lt_of_le_of_ne hle w713276
  have he : g = -h + (g + h) := by ring
  by_cases hz : g + h = 0
  · have hg' : g = -h := by linear_combination hz
    rw [hg', Valuation.map_neg] at hlt
    exact lt_irrefl _ hlt
  · rw [he, w934988 S d (neg_ne_zero.2 hh)
      (w425041 ((Valuation.ne_zero_iff _).2 hz) ((Valuation.ne_zero_iff _).2
        (neg_ne_zero.2 hh)) (by rw [S.w342915, S.w342915]) w262220), Valuation.map_neg] at hlt
    exact lt_irrefl _ hlt

theorem w989119 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (s : Fin 4 → F) (Θ : Γ) (hs : s 0 + s 1 + s 2 + s 3 = 0)
    (w713276 : ∀ i, s i ≠ 0) (hl : s 3 * D (s 1) - s 1 * D (s 3) ≠ 0)
    (w254759 : w (s 0) = w (s 1)) (h23 : w (s 2) = w (s 3)) (hx : w (s 3 / s 1) = Θ)
    (h2 : w 2 < 1)
    (hz : w574720 D w s ≤ w 2 ^ 4 * Θ ^ 2 ∨ w574720 D w (w023256 s) ≤ w 2 ^ 4 * Θ ^ 2) :
    w (v930430 D (w023256 s) 1) ≤ 1 := by
  have hs0 := w713276 0
  have hs1 := w713276 1
  have w344415 := w713276 2
  have w874173 := w713276 3
  have w308160 : lam D s ≠ 0 := by
    intro w918091
    apply hl
    have : D (s 1 / s 3) = 0 := by
      have h' : D (s 1 / s 3) / (s 1 / s 3) = 0 := w918091
      rcases div_eq_zero_iff.1 h' with h'' | h''
      · exact h''
      · exact absurd h'' (div_ne_zero hs1 w874173)
    rw [Derivation.leibniz_div, smul_eq_mul] at this
    rcases mul_eq_zero.1 this with h'' | h''
    · exact absurd h'' (pow_ne_zero _ (inv_ne_zero w874173))
    · simpa [smul_eq_mul] using h''
  have hwr := w017049 D s hs w713276 hl
  rw [w361131 D s hs1 w874173] at hwr
  have hk : s 0 * v930430 D s 1 + s 2 * v930430 D (w023256 s) 1 = 0 := by
    have w532320 : (s 1 * s 3 * lam D s ^ 3) * (s 0 * v930430 D s 1 + s 2 * v930430 D (w023256 s) 1) = 0 := by
      linear_combination hwr
    rcases mul_eq_zero.1 w532320 with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero hs1 w874173) (pow_ne_zero _ w308160))
    · exact h
  set e := v930430 D (w023256 s) 1 with he
  have hzs : v930430 D s 1 = -(s 2 * e) / s 0 := by
    field_simp; linear_combination hk
  have hc : ¬ w (s 0) < w (s 1) := by rw [w254759]; exact lt_irrefl _
  have hca : ¬ w (w023256 s 0) < w (w023256 s 1) := by
    show ¬ w (s 2) < w (s 3); rw [h23]; exact lt_irrefl _
  have hA : w574720 D w (w023256 s) = w (s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3) := by
    unfold w574720; simp only [hca, ite_false]; rfl
  have hS : w574720 D w s = w (s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3) := by
    unfold w574720; simp only [hc, ite_false]; rw [hzs]; congr 1; field_simp
  have hE : s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3 =
      s 2 / s 3 * (s 3 / s 1) ^ 2 * (s 1 / s 0) ^ 3 * e ^ 4 := by
    field_simp
  have w754179 : w (s 1 / s 0) = 1 := by
    rw [map_div₀, w254759, div_self ((Valuation.ne_zero_iff _).2 hs1)]
  have h32 : w (s 2 / s 3) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff _).2 w874173)]
  have w573381 : w (s 2 * s 3 * s 1 * e ^ 4 / s 0 ^ 3) = Θ ^ 2 * w e ^ 4 := by
    rw [hE, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hx, w754179, h32, one_pow,
      one_mul, mul_one]
  have hΘ : Θ ≠ 0 := by rw [← hx]; exact (Valuation.ne_zero_iff _).2 (div_ne_zero w874173 hs1)
  have hb : Θ ^ 2 * w e ^ 4 ≤ Θ ^ 2 * w 2 ^ 4 := by
    rw [mul_comm (Θ ^ 2) (w 2 ^ 4), ← w573381]
    rcases hz with h | h
    · rwa [hS] at h
    · rwa [hA] at h
  have h4 : w e ^ 4 ≤ w 2 ^ 4 := by
    have := mul_le_mul_left hb (Θ ^ 2)⁻¹
    rwa [mul_comm (Θ ^ 2) (w e ^ 4), mul_comm (Θ ^ 2) (w 2 ^ 4), mul_assoc, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hΘ), mul_one, mul_one] at this
  have h1 : w e ≤ w 2 := le_of_pow_le_pow_left₀ (by norm_num) zero_le h4
  exact h1.trans h2.le

theorem w614428 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u b : Fin 4 → F) (Θ : Γ) (hb : b ∈ [u, w023256 u])
    (w713276 : ∀ i, w859662 w b i ≠ 0) (hmax : w680947 D w δ b = w580876 D w δ u)
    (w254759 : w (w859662 w b 0) = w (w859662 w b 1)) (h23 : w (w859662 w b 2) = w (w859662 w b 3))
    (hx : w (w859662 w b 3 / w859662 w b 1) = Θ) :
    Θ ^ 2 * w (w281531 D δ (w023256 (w859662 w b)) 0) ^ 4 ≤ w (w281531 D δ (w859662 w b) 0) ^ 4 := by
  have hab : w680947 D w δ (w023256 b) ≤ w680947 D w δ b := by
    rw [hmax]
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact le_max_right _ _
    · rw [List.mem_singleton.1 h, w068483]; exact le_max_left _ _
  set s := w859662 w b with hs
  have hc0 : ¬ w (s 0) < w (s 1) := by rw [w254759]; exact lt_irrefl _
  have w009678 : ¬ w (s 2) < w (s 3) := by rw [h23]; exact lt_irrefl _
  have e1 : w680947 D w δ b = w (s 0 * s 1 * w281531 D δ s 0 ^ 4) / n746359 w s ^ 2 := by
    show w (s 0 * s 1 * w281531 D δ s (if w (s 0) < w (s 1) then 1 / 7 else 0) ^ 4) / n746359 w s ^ 2 = _
    simp only [hc0, ite_false]
  have e2 : w680947 D w δ (w023256 b) = w (s 2 * s 3 * w281531 D δ (w023256 s) 0 ^ 4) / n746359 w s ^ 2 := by
    show w822701 D w δ (w859662 w (w023256 b)) = _
    rw [w783618, ← hs, ← w749077 w s]
    show w (s 2 * s 3 * w281531 D δ (w023256 s) (if w (s 2) < w (s 3) then 1 / 7 else 0) ^ 4) /
      n746359 w (w023256 s) ^ 2 = _
    simp only [w009678, ite_false]
  have hnA : n746359 w s ^ 2 ≠ 0 := by
    apply pow_ne_zero
    intro h0
    have h := w148262 w s 0
    rw [h0] at h
    exact (Valuation.ne_zero_iff _).2 (w713276 0) (le_antisymm h zero_le)
  rw [e1, e2] at hab
  have hab' : w (s 2 * s 3 * w281531 D δ (w023256 s) 0 ^ 4) ≤ w (s 0 * s 1 * w281531 D δ s 0 ^ 4) := by
    have := mul_le_mul_left hab (n746359 w s ^ 2)
    rwa [div_mul_cancel₀ _ hnA, div_mul_cancel₀ _ hnA] at this
  have h3 : w (s 3) = Θ * w (s 1) := by
    rw [← hx, map_div₀, div_mul_cancel₀ _ ((Valuation.ne_zero_iff _).2 (w713276 1))]
  have w721737 : w (s 0) * w (s 1) ≠ 0 :=
    mul_ne_zero ((Valuation.ne_zero_iff _).2 (w713276 0)) ((Valuation.ne_zero_iff _).2 (w713276 1))
  simp only [map_mul, map_pow] at hab'
  rw [h23, h3, ← w254759] at hab'
  have key : (w (s 0) * w (s 0)) * (Θ ^ 2 * w (w281531 D δ (w023256 s) 0) ^ 4) ≤
      (w (s 0) * w (s 0)) * w (w281531 D δ s 0) ^ 4 := by
    calc (w (s 0) * w (s 0)) * (Θ ^ 2 * w (w281531 D δ (w023256 s) 0) ^ 4)
        = Θ * w (s 0) * (Θ * w (s 0)) * w (w281531 D δ (w023256 s) 0) ^ 4 := by
          rw [pow_two]; ac_rfl
      _ ≤ w (s 0) * w (s 0) * w (w281531 D δ s 0) ^ 4 := hab'
  rw [w254759] at w721737 key
  have := mul_le_mul_right key (w (s 1) * w (s 1))⁻¹
  rwa [inv_mul_cancel_left₀ w721737, inv_mul_cancel_left₀ w721737] at this

theorem w171779 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (w713276 : ∀ i, s i ≠ 0) (hl : lam D s ≠ 0)
    (k : F) (hk : k * (1 + w563421 D (w023256 s)) = 1) :
    lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) = lam D s * (1 + w563421 D (w023256 s)) ∧
    w563421 D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) = k * w563421 D s ∧
    D (w563421 D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4)))) / lam D (s ∘ (Equiv.swap (2 : Fin 4) 3
        : Perm (Fin 4))) =
      k ^ 2 * (D (w563421 D s) / lam D s) - k ^ 3 * w563421 D s * (D (w563421 D (w023256 s)) / lam D s) := by
  have e0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
  have e1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
  have w694113 : (Equiv.swap (2 : Fin 4) 3) 3 = 2 := by decide
  have hom : ∀ a b : F, a ≠ 0 → b ≠ 0 → v407895 D (a / b) = D a / a - D b / b := by
    intro a b ha hb
    unfold v407895
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have h0 := w713276 0
  have h1 := w713276 1
  have h2 := w713276 2
  have h3 := w713276 3
  have hL : lam D s = D (s 1) / s 1 - D (s 3) / s 3 := hom _ _ h1 h3
  have hL' : lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) =
      D (s 1) / s 1 - D (s 2) / s 2 := by
    unfold lam
    simp only [Function.comp_apply, e1, w694113]
    exact hom _ _ h1 h2
  have w364312 : lam D (w023256 s) = -lam D s := by
    unfold lam
    show v407895 D (s 3 / s 1) = -v407895 D (s 1 / s 3)
    rw [hom _ _ h3 h1, hom _ _ h1 h3]
    ring
  have hT : w563421 D (w023256 s) * lam D s = -(D (s 2) / s 2 - D (s 3) / s 3) := by
    unfold w563421
    rw [w364312]
    show v407895 D (s 2 / s 3) / -lam D s * lam D s = _
    rw [hom _ _ h2 h3]
    field_simp
  have w078144 : lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) =
      lam D s * (1 + w563421 D (w023256 s)) := by
    rw [mul_add, mul_one, mul_comm (lam D s), hT, hL', hL]
    ring
  have hu : 1 + w563421 D (w023256 s) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hk
    exact zero_ne_one hk
  have w629873 : k = (1 + w563421 D (w023256 s))⁻¹ := eq_inv_of_mul_eq_one_left hk
  have w348573 : w563421 D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) = k * w563421 D s := by
    have : w563421 D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) =
        v407895 D (s 0 / s 1) / lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) := by
      unfold w563421
      simp only [Function.comp_apply, e0, e1]
    rw [this, w078144, w629873]
    unfold w563421
    field_simp
  have w732115 : D k = -(k ^ 2 * D (w563421 D (w023256 s))) := by
    have h := congrArg D hk
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, map_add, Derivation.map_one_eq_zero,
      zero_add, smul_eq_mul, smul_eq_mul] at h
    have : D k = -(k * D (w563421 D (w023256 s))) * k := by
      calc D k = D k * (k * (1 + w563421 D (w023256 s))) := by rw [hk, mul_one]
        _ = -(k * D (w563421 D (w023256 s))) * k := by linear_combination k * h
    rw [this]
    ring
  refine ⟨w078144, w348573, ?_⟩
  rw [w348573, w078144, Derivation.leibniz, smul_eq_mul, smul_eq_mul, w732115]
  set T := w563421 D (w023256 s)
  have hk' : k * (1 + T) = 1 := hk
  field_simp
  linear_combination (D (w563421 D s) * k ^ 2 - k ^ 3 * w563421 D s * D T - k * (1 + k) * D (w563421 D s) +
    k ^ 2 * (1 + k) * w563421 D s * D T) * hk'

theorem w744411 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (s : Fin 4 → F) (w713276 : ∀ i, s i ≠ 0) : lam D (w023256 s) = -lam D s := by
  have h1 := w713276 1
  have h3 := w713276 3
  show D (s 3 / s 1) / (s 3 / s 1) = -(D (s 1 / s 3) / (s 1 / s 3))
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem w885802 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (s : Fin 4 → F) (w713276 : ∀ i, s i ≠ 0) (hl : lam D s ≠ 0) (h2 : (2 : F) ≠ 0)
    (k : F) (hk : k * (1 + w563421 D (w023256 s)) = 1) :
    w281531 D δ (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 =
      k * w281531 D δ s 0 - k ^ 2 * w563421 D s * w281531 D δ (w023256 s) 0 +
      k ^ 2 * (2 * w721339 D δ (w023256 s)) *
        (D (w563421 D s) / lam D s - k * w563421 D s * (D (w563421 D (w023256 s)) / lam D s)) +
      (w563421 D s * (δ k + k ^ 2 * δ (w563421 D (w023256 s))) +
        (δ (k * w563421 D s) - k * δ (w563421 D s) - w563421 D s * δ k) -
        (δ (s 1 / s 2) / (s 1 / s 2) - δ (s 1 / s 3) / (s 1 / s 3) + δ (s 2 / s 3) / (s 2 / s 3)) *
          (k ^ 2 * (D (w563421 D s) / lam D s) - k ^ 3 * w563421 D s * (D (w563421 D (w023256 s)) / lam D s)) +
        (δ (s 3 / s 1) / (s 3 / s 1) + δ (s 1 / s 3) / (s 1 / s 3)) *
          (k ^ 2 * w563421 D s * (D (w563421 D (w023256 s)) / lam D s) + w563421 D (w023256 s) *
            (k ^ 2 * (D (w563421 D s) / lam D s) - k ^ 3 * w563421 D s * (D (w563421 D (w023256 s)) / lam D s))))
                := by
  have h0 := w713276 0
  have h1 := w713276 1
  have h2' := w713276 2
  have h3 := w713276 3
  obtain ⟨-, w348573, hP⟩ := w171779 D s w713276 hl k hk
  have e1 : (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 1 = s 1 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  have w694113 : (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 3 = s 2 := by
    simp [Equiv.swap_apply_right]
  have w364312 : lam D (w023256 s) = -lam D s := w744411 D s w713276
  have w336712 : lam D (w023256 s) ≠ 0 := by rw [w364312]; exact neg_ne_zero.2 hl
  have hh : D (s 3 / s 1) = s 3 / s 1 * lam D (w023256 s) := by
    rw [show lam D (w023256 s) = D (s 3 / s 1) / (s 3 / s 1) from rfl]
    field_simp
  have hT : D (s 2 / s 3) = s 2 / s 3 * (w563421 D (w023256 s) * lam D (w023256 s)) := by
    rw [show w563421 D (w023256 s) = D (s 2 / s 3) / (s 2 / s 3) / lam D (w023256 s) from rfl]
    field_simp
  have hj : 2 * w721339 D δ (w023256 s) = δ (s 2 / s 3) / (s 2 / s 3) -
      δ (s 3 / s 1) / (s 3 / s 1) * w563421 D (w023256 s) := by
    rw [show w721339 D δ (w023256 s) = (δ (s 2 / s 3) * D (s 3 / s 1) - δ (s 3 / s 1) * D (s 2 / s 3)) /
      (s 2 / s 3 * (s 3 / s 1)) / 2 / lam D (w023256 s) from rfl, hT, hh]
    field_simp
  have w352298 : w281531 D δ (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 =
      δ (k * w563421 D s) - δ (s 1 / s 2) / (s 1 / s 2) *
        (k ^ 2 * (D (w563421 D s) / lam D s) - k ^ 3 * w563421 D s * (D (w563421 D (w023256 s)) / lam D s)) := by
    simp only [w281531, zero_mul, add_zero]
    rw [mul_div_assoc, hP, w348573, e1, w694113]
  have hya : w281531 D δ (w023256 s) 0 = δ (w563421 D (w023256 s)) -
      δ (s 3 / s 1) / (s 3 / s 1) * D (w563421 D (w023256 s)) / lam D (w023256 s) := by
    simp only [w281531, zero_mul, add_zero]
    rfl
  have w336925 : w281531 D δ s 0 = δ (w563421 D s) -
      δ (s 1 / s 3) / (s 1 / s 3) * D (w563421 D s) / lam D s := by
    simp only [w281531, zero_mul, add_zero]
  rw [w352298, hya, hj, w336925, w364312]
  linear_combination (-(δ (s 1 / s 3) / (s 1 / s 3)) *
    (k * (D (w563421 D s) / lam D s) - k ^ 2 * w563421 D s * (D (w563421 D (w023256 s)) / lam D s))) * hk

theorem w652911 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ g⁻¹ / g⁻¹ + δ g / g) ≤ w 2 ∧ w (δ (g / h) / (g / h) - δ g / g + δ h / h) ≤ w 2 := by
  have hm := hδ.mul
  have h2 : w ((2 : ℕ) : F) = w 2 := by rw [Nat.cast_ofNat]
  have hinv : ∀ x : F, x ≠ 0 → w (δ x⁻¹ / x⁻¹ + δ x / x) ≤ w 2 := by
    intro x hx
    have h1 := hm 1 1
    have h3 := hm x x⁻¹
    simp only [h2, mul_one, one_mul, map_one] at h1
    rw [h2, ← map_mul, mul_inv_cancel₀ hx, map_one, mul_one] at h3
    have e1 : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rw [e1, Valuation.map_neg] at h1
    have e : δ x⁻¹ / x⁻¹ + δ x / x = δ 1 - (δ 1 - x * δ x⁻¹ - x⁻¹ * δ x) := by
      rw [div_inv_eq_mul, div_eq_mul_inv]; ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le h1 h3)
  refine ⟨hinv g hg, ?_⟩
  have h4 := hm g h⁻¹
  rw [h2, ← map_mul, ← div_eq_mul_inv] at h4
  have hgh : g / h ≠ 0 := div_ne_zero hg hh
  have hw : w (g / h) ≠ 0 := (Valuation.ne_zero_iff w).2 hgh
  have h5 : w ((δ (g / h) - g * δ h⁻¹ - h⁻¹ * δ g) * (g / h)⁻¹) ≤ w 2 := by
    rw [map_mul, map_inv₀]
    calc _ ≤ w 2 * w (g / h) * (w (g / h))⁻¹ := by gcongr
      _ = w 2 := by rw [mul_assoc, mul_inv_cancel₀ hw, mul_one]
  have e : δ (g / h) / (g / h) - δ g / g + δ h / h =
      (δ (g / h) - g * δ h⁻¹ - h⁻¹ * δ g) * (g / h)⁻¹ + (δ h⁻¹ / h⁻¹ + δ h / h) := by
    generalize δ (g / h) = a
    generalize δ h⁻¹ = b
    generalize δ g = c
    generalize δ h = d
    field_simp
    ring
  rw [e]
  exact le_trans (Valuation.map_add _ _ _) (max_le h5 (hinv h hh))

theorem w693494 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ)
    {T k : F} (hT : w T < 1) (hk : k * (1 + T) = 1) : w (δ k + k ^ 2 * δ T) ≤ w 2 := by
  have w957186 : w ((2 : ℕ) : F) = w 2 := by norm_num
  have w952356 : w (1 + T) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_one]), Valuation.map_one]
  have hwk : w k = 1 := by
    have := congrArg w hk
    rwa [Valuation.map_mul, w952356, mul_one, Valuation.map_one] at this
  have w400209 : w (δ 1 - k * δ (1 + T) - (1 + T) * δ k) ≤ w 2 := by
    have := hδ.mul k (1 + T)
    rwa [hk, hwk, w952356, mul_one, mul_one, w957186] at this
  have w238992 : w (δ (1 + T) - δ 1 - δ T) ≤ w 2 := by
    have := hδ.add 1 T
    rwa [Valuation.map_one, max_eq_left hT.le, mul_one, w957186] at this
  have w110546 : w (δ 1) ≤ w 2 := by
    have := hδ.mul 1 1
    rw [mul_one, Valuation.map_one, mul_one, mul_one, one_mul, w957186] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at this
  have key : δ k + k ^ 2 * δ T = k * δ 1 - k ^ 2 * δ 1 - k ^ 2 * (δ (1 + T) - δ 1 - δ T) -
      k * (δ 1 - k * δ (1 + T) - (1 + T) * δ k) := by
    linear_combination (-δ k) * hk
  rw [key]
  have w053627 : w (k ^ 2) = 1 := by rw [Valuation.map_pow, hwk, one_pow]
  refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
  · rw [Valuation.map_mul, hwk, one_mul]; exact w110546
  · rw [Valuation.map_mul, w053627, one_mul]; exact w110546
  · rw [Valuation.map_mul, w053627, one_mul]; exact w238992
  · rw [Valuation.map_mul, hwk, one_mul]; exact w400209

theorem w515525 {a b c e Θ : Γ} (ha : a ^ 4 < Θ ^ 2) (hb : b ^ 4 < Θ ^ 2)
    (he : e ≠ 0) (hc : e ^ 4 * Θ ^ 2 ≤ c ^ 4) : e * max a b < c := by
  apply lt_of_pow_lt_pow_left₀ 4 zero_le
  rw [mul_pow]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left (w362121 ha hb)
    (zero_lt_iff.2 (pow_ne_zero 4 he))) hc

theorem w961762 {F : Type} [Field F] (w : Valuation F Γ)
    (Y Y' w243389 k t T w192082 J w472213 q w926895 E2 w209888 w608183 : F) (Θ : Γ) (w739633 : w 2 ≠ 0)
    (hT : w T < 1) (hk : k * (1 + T) = 1) (w513829 : w J ≤ 1) (hq : w q ≤ 1)
    (ht : w t ^ 4 < Θ ^ 2) (hQ : w w472213 ^ 4 < Θ ^ 2)
    (hY : w 2 ^ 4 * Θ ^ 2 ≤ w Y ^ 4) (w817816 : Θ ^ 2 * w w192082 ^ 4 ≤ w Y ^ 4)
    (w400209 : w w926895 ≤ w 2) (w238992 : w E2 ≤ w 2 * (w k * w t)) (w303042 : w w209888 ≤ w 2)
    (w370334 : w w608183 ≤ w 2)
    (w399197 : w (Y' - w243389) ≤ w 2 * max (w (k * t)) (w (k ^ 2 * w472213 - k ^ 3 * t * q)))
    (hF : w243389 = k * Y - k ^ 2 * t * w192082 + k ^ 2 * (2 * J) * (w472213 - k * t * q) +
      (t * w926895 + E2 - w209888 * (k ^ 2 * w472213 - k ^ 3 * t * q) +
        w608183 * (k ^ 2 * t * q + T * (k ^ 2 * w472213 - k ^ 3 * t * q)))) :
    w (Y' - Y) < w Y := by
  have hB : w 2 * max (w t) (w w472213) < w Y := w515525 ht hQ w739633 hY
  have w597482 : w Y ≠ 0 := by
    intro h; rw [h] at hB; exact not_lt_of_ge zero_le hB
  have hwk : w k = 1 := by
    have h := congrArg w hk
    rwa [map_mul, Valuation.map_one_add_of_lt w hT, mul_one, map_one] at h
  have w266924 : w t ≤ max (w t) (w w472213) := le_max_left _ _
  have w187120 : w w472213 ≤ max (w t) (w w472213) := le_max_right _ _
  have w710418 : w (t * q) ≤ max (w t) (w w472213) := by
    rw [map_mul]; exact le_trans (mul_le_of_le_one_right' hq) w266924
  have hP : w (k ^ 2 * w472213 - k ^ 3 * t * q) ≤ max (w t) (w w472213) := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · rw [map_mul, map_pow, hwk, one_pow, one_mul]; exact w187120
    · rw [mul_assoc, map_mul, map_pow, hwk, one_pow, one_mul]; exact w710418
  have hP2 : w (w472213 - k * t * q) ≤ max (w t) (w w472213) := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le w187120 ?_)
    rw [mul_assoc, map_mul, hwk, one_mul]; exact w710418
  have hle : ∀ x : F, w x ≤ w 2 * max (w t) (w w472213) → w x < w Y :=
    fun x hx => lt_of_le_of_lt hx hB
  have e : Y' - Y = (Y' - w243389) + ((k - 1) * Y - k ^ 2 * t * w192082 +
      k ^ 2 * (2 * J) * (w472213 - k * t * q) + (t * w926895 + E2 - w209888 * (k ^ 2 * w472213 - k ^ 3 * t * q) +
        w608183 * (k ^ 2 * t * q + T * (k ^ 2 * w472213 - k ^ 3 * t * q)))) := by
    rw [hF]; ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_sub_lt _ ?_ ?_) ?_) (Valuation.map_add_lt _ (Valuation.map_sub_lt _
    (Valuation.map_add_lt _ ?_ ?_) ?_) ?_))
  · apply hle
    refine le_trans w399197 (mul_le_mul' le_rfl (max_le ?_ hP))
    rw [map_mul, hwk, one_mul]; exact w266924
  · have w578897 : k - 1 = -(k * T) := by linear_combination hk
    rw [w578897, map_mul, Valuation.map_neg, map_mul, hwk, one_mul]
    exact w802642 hT w597482
  · rw [map_mul, map_mul, map_pow, hwk, one_pow, one_mul]
    by_cases hya : w w192082 = 0
    · rw [hya, mul_zero]; exact zero_lt_iff.2 w597482
    · apply lt_of_pow_lt_pow_left₀ 4 zero_le
      rw [mul_pow]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right ht (zero_lt_iff.2 (pow_ne_zero 4 hya))) w817816
  · apply hle
    have e2 : w (k ^ 2 * (2 * J) * (w472213 - k * t * q)) = w 2 * w J * w (w472213 - k * t * q) := by
      rw [map_mul, map_mul, map_pow, hwk, one_pow, one_mul, map_mul]
    rw [e2]
    calc w 2 * w J * w (w472213 - k * t * q) ≤ w 2 * 1 * max (w t) (w w472213) :=
          mul_le_mul' (mul_le_mul' le_rfl w513829) hP2
      _ = w 2 * max (w t) (w w472213) := by rw [mul_one]
  · apply hle
    rw [map_mul]
    calc w t * w w926895 ≤ max (w t) (w w472213) * w 2 := mul_le_mul' w266924 w400209
      _ = w 2 * max (w t) (w w472213) := mul_comm _ _
  · apply hle
    rw [hwk, one_mul] at w238992
    exact le_trans w238992 (mul_le_mul' le_rfl w266924)
  · apply hle
    rw [map_mul]; exact mul_le_mul' w303042 hP
  · apply hle
    rw [map_mul]; refine mul_le_mul' w370334 ?_
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [mul_assoc, map_mul, map_pow, hwk, one_pow, one_mul]; exact w710418
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' (le_of_lt hT)) hP

theorem w128561 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (s : Fin 4 → F) (Θ : Γ) (w713276 : ∀ i, s i ≠ 0)
    (hl : lam D s ≠ 0) (h2 : (2 : F) ≠ 0) (hΘ : Θ ≠ 0)
    (hT : S.w579066 (w563421 D (w023256 s)) < 1) (w513829 : S.w579066 (w721339 D S.δ0 (w023256 s)) ≤ 1)
    (hZc : S.w579066 (v930430 D (w023256 s) 1) ≤ 1)
    (htA : S.w579066 (w563421 D s) ^ 4 < Θ ^ 2) (w378312 : S.w579066 (D (w563421 D s) / lam D s) ^ 4 < Θ ^ 2)
    (hY : S.w579066 2 ^ 4 * Θ ^ 2 ≤ S.w579066 (w281531 D S.δ0 s 0) ^ 4)
    (w817816 : Θ ^ 2 * S.w579066 (w281531 D S.δ0 (w023256 s) 0) ^ 4 ≤ S.w579066 (w281531 D S.δ0 s 0) ^ 4) :
    S.w579066 (w281531 D (S.δ d)
        (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 - w281531 D S.δ0 s 0) < S.w579066 (w281531 D S.δ0 s 0)
        := by
  have w739633 : S.w579066 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have w857782 : 1 + w563421 D (w023256 s) ≠ 0 := by
    intro h
    have h' := congrArg S.w579066 h
    rw [Valuation.map_one_add_of_lt _ hT, map_zero] at h'
    exact one_ne_zero h'
  have hk : (1 + w563421 D (w023256 s))⁻¹ * (1 + w563421 D (w023256 s)) = 1 := inv_mul_cancel₀ w857782
  obtain ⟨eL, w368920, w121947⟩ := w171779 D s w713276 hl _ hk
  have hF := w885802 D S.δ0 s w713276 hl h2 _ hk
  have hl' : lam D (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) ≠ 0 := by
    rw [eL]; exact mul_ne_zero hl w857782
  have w399197 := w601689 S d (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4)))
    (by simpa [Equiv.swap_apply_def] using w713276 1) (by simpa [Equiv.swap_apply_def] using w713276 2) hl'
  rw [w121947, w368920] at w399197
  have hq : S.w579066 (D (w563421 D (w023256 s)) / lam D s) ≤ 1 := by
    have e : D (w563421 D (w023256 s)) / lam D s =
        -(v930430 D (w023256 s) 1 - w563421 D (w023256 s) - 1 * w563421 D (w023256 s) ^ 2) := by
      simp only [v930430, w361131 D s (w713276 1) (w713276 3), div_neg]; ring
    rw [e, Valuation.map_neg]
    refine le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_sub _ _ _) (max_le hZc hT.le)) ?_)
    rw [one_mul, map_pow]; exact pow_le_one₀ zero_le hT.le
  have w400209 := w693494 S.w579066 S.δ0 S.w121116 hT hk
  have w238992 := S.w121116.mul (1 + w563421 D (w023256 s))⁻¹ (w563421 D s)
  rw [Nat.cast_ofNat] at w238992
  have h13 : s 1 / s 3 ≠ 0 := div_ne_zero (w713276 1) (w713276 3)
  have h23 : s 2 / s 3 ≠ 0 := div_ne_zero (w713276 2) (w713276 3)
  obtain ⟨w370334, -⟩ := w652911 S.w579066 S.δ0 S.w121116 h13 h23
  obtain ⟨-, w303042⟩ := w652911 S.w579066 S.δ0 S.w121116 h13 h23
  rw [inv_div] at w370334
  have w824796 : s 1 / s 3 / (s 2 / s 3) = s 1 / s 2 := by
    rw [div_div_div_cancel_right₀ (w713276 3)]
  rw [w824796] at w303042
  exact w961762 S.w579066 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Θ w739633 hT hk w513829 hq htA w378312 hY w817816
    w400209 w238992 w303042 w370334 w399197 hF

end w615768

theorem w056116 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u)
    (S : v895175 2 K F D) {L Θ : Γ} (hN : w582286 u S L Θ) (w512847 : w526652 u S Θ) (hY : w749538 u S Θ)
    {b : Fin 4 → F} (hb : b ∈ [u, w023256 u])
    (hmax : w680947 D S.w579066 S.δ0 b = w580876 D S.w579066 S.δ0 u) (d : S.Dir)
    (h3 : ¬ S.w579066 (w859662 S.w579066 b 3) = n746359 S.w579066 u)
    (w039105 : S.w579066 (w859662 S.w579066 b 2) = S.w579066 (w859662 S.w579066 b 3))
    (hlt : S.w d (w859662 S.w579066 b 3) < S.w d (w859662 S.w579066 b 2))
    (hs : w859662 (S.w d) b = w859662 S.w579066 b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) :
    S.w d (w859662 (S.w d) b 0 * w859662 (S.w d) b 1 * w281531 D (S.δ d) (w859662 (S.w d) b)
      (if S.w d (w859662 (S.w d) b 0) < S.w d (w859662 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (w859662 S.w579066 b 0 * w859662 S.w579066 b 1 * w281531 D S.δ0 (w859662 S.w579066 b)
      (if S.w579066 (w859662 S.w579066 b 0) < S.w579066 (w859662 S.w579066 b 1) then 1 / 7 else 0) ^ 4) := by
  have hsum : ∑ i, u i = 0 := hu.eq
  obtain ⟨-, -, hcd, hc0⟩ := w593607 S u b hsum hb hu.ne h3 d
  simp only [hcd, hc0, ite_false]
  rw [hs]
  obtain ⟨w627908, hl, w808970, htA, w378312, hyc⟩ := w505628 hu S hN w512847 hY hb hmax h3
  have hsne : ∀ i, w859662 S.w579066 b i ≠ 0 := w501353 S.w579066 u b hu.ne hb
  have w122819 : w859662 S.w579066 b 0 + w859662 S.w579066 b 1 + w859662 S.w579066 b 2 + w859662 S.w579066 b 3 = 0 := by
    have := w532358 S.w579066 u b hsum hb; rwa [Fin.sum_univ_four] at this
  obtain ⟨t0, t1, -, -⟩ := w003442 S.w579066 u b hsum hb h3
  have w817816 := w615768.w614428 D S.w579066 S.δ0 u b Θ hb hsne hmax (by rw [t0, t1]) w039105
  have hA : n746359 S.w579066 (w859662 S.w579066 b) = n746359 S.w579066 u := w509598 S.w579066 u b hb
  have e0 : (w859662 S.w579066 b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 = w859662 S.w579066 b 0 := by simp
      [Equiv.swap_apply_def]
  have e1 : (w859662 S.w579066 b ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 1 = w859662 S.w579066 b 1 := by simp
      [Equiv.swap_apply_def]
  rw [e0, e1]
  set s := w859662 S.w579066 b with w361782
  have w860464 : S.w579066 (s 1) = n746359 S.w579066 s := by rw [hA]; exact t1
  have w081924 : S.w579066 (s 2 + s 3) = S.w579066 (s 3) :=
    w615768.w483912 S d (hsne 2) (hsne 3) w039105 hlt
  obtain ⟨-, -, w423507, -, w155282, -, -⟩ := hN
  have w279899 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have w503105 : S.w579066 2 < 1 := by
    have := S.small; rwa [Nat.cast_ofNat] at this
  have w650868 : Θ < 1 := w155282
  obtain ⟨hx, hT, w513829⟩ := w615768.w029357 D S.w579066 S.δ0 s Θ hsne w860464 w039105 w081924 w627908 w650868 w503105
  have hZc : S.w579066 (v930430 D (w023256 s) 1) ≤ 1 :=
    w615768.w989119 D S.w579066 s Θ w122819 hsne (w246282 D s hl) (by rw [t0, t1]) w039105 hx
      w503105 (by
        rcases w808970 with h | h
        · left; rw [← h]; exact w512847.1
        · right; rw [← h]; exact w512847.1)
  have hlt' := w615768.w128561 S d s Θ hsne hl w279899 w423507 hT w513829 hZc htA w378312 hyc (w817816 hx)
  have w437627 : w281531 D S.δ0 s 0 ≠ 0 := by
    intro h; rw [h, map_zero] at hlt'; exact not_lt_of_ge zero_le hlt'
  have hx' : s 0 * s 1 ≠ 0 := mul_ne_zero (hsne 0) (hsne 1)
  by_cases w441784 : w281531 D (S.δ d) (s ∘ (Equiv.swap (2 : Fin 4) 3 : Perm (Fin 4))) 0 - w281531 D S.δ0 s 0 = 0
  · rw [sub_eq_zero.1 w441784]
  · exact w943752 S d (s 0 * s 1) _ _ hx' w437627
      (w425041 ((Valuation.ne_zero_iff _).2 w441784) ((Valuation.ne_zero_iff _).2 w437627)
        (by rw [S.w342915, S.w342915]) hlt')

theorem w622093 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (S : v895175 2 K F D) {L Θ : Γ}
    (hN : w582286 u S L Θ) (w512847 : w526652 u S Θ) (hY : w749538 u S Θ) (hM : ¬ w492574 u S) {b : Fin 4 → F}
    (hb : b ∈ [u, w023256 u]) (hmax : w680947 D S.w579066 S.δ0 b = w580876 D S.w579066 S.δ0 u) (d : S.Dir)
    (h3 : ¬ S.w579066 (w859662 S.w579066 b 3) = n746359 S.w579066 u) :
    S.w d (w859662 (S.w d) b 0 * w859662 (S.w d) b 1 * w281531 D (S.δ d) (w859662 (S.w d) b)
      (if S.w d (w859662 (S.w d) b 0) < S.w d (w859662 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (w859662 S.w579066 b 0 * w859662 S.w579066 b 1 * w281531 D S.δ0 (w859662 S.w579066 b)
      (if S.w579066 (w859662 S.w579066 b 0) < S.w579066 (w859662 S.w579066 b 1) then 1 / 7 else 0) ^ 4) := by
  by_cases hs : w859662 (S.w d) b = w859662 S.w579066 b
  · exact w317698 hu S hN w512847 hY hb hmax d h3 hs
  · obtain ⟨h0, h1, -, -⟩ := w593607 S u b hu.eq hb hu.ne h3 d
    have w156631 : ∀ i, b i ≠ 0 := by
      rcases List.mem_cons.1 hb with h | h
      · rw [h]; exact hu.ne
      · rw [List.mem_singleton.1 h]; intro j; fin_cases j <;> exact hu.ne _
    obtain ⟨w039105, hlt, w221939⟩ := w155926 S b w156631 d h0 h1 hs
    exact w056116 hu S hN w512847 hY hb hmax d h3 w039105 hlt w221939

end w624849

theorem w624849 : w940889 := by
  intro K F _ _ _ _ _ D u hu S L Θ hN w512847 hY hM b hb hmax
  obtain ⟨i, w802658, w759487⟩ := w624849.w887355 S u hu.ne hM
  have w936043 : ∀ d : S.Dir, S.w d (w859662 (S.w d) b 0 * w859662 (S.w d) b 1 * w281531 D (S.δ d) (w859662 (S.w d) b)
      (if S.w d (w859662 (S.w d) b 0) < S.w d (w859662 (S.w d) b 1) then 1 / 7 else 0) ^ 4) =
    S.w d (w859662 S.w579066 b 0 * w859662 S.w579066 b 1 * w281531 D S.δ0 (w859662 S.w579066 b)
      (if S.w579066 (w859662 S.w579066 b 0) < S.w579066 (w859662 S.w579066 b 1) then 1 / 7 else 0) ^ 4) := by
    intro d
    by_cases h3 : S.w579066 (w859662 S.w579066 b 3) = n746359 S.w579066 u
    · by_cases hz : w476996 D S.w579066 u = w574720 D S.w579066 (w859662 S.w579066 b)
      · rcases w624849.w368585 hu S hN w512847 hY hM hb hmax d h3 with hs | ⟨w039105, hlt, hs⟩
        · by_cases hc : (S.w d (w859662 S.w579066 b 0) < S.w d (w859662 S.w579066 b 1) ↔ S.w579066 (w859662 S.w579066 b 0) < S.w579066
            (w859662 S.w579066 b 1))
          · by_cases ht : S.w579066 (w563421 D (w859662 S.w579066 b)) ≤ 1
            · exact w624849.w646127 hu S hN w512847 hY hM hb hmax d h3 hz hs hc ht
            · exact w624849.w824399 hu S hN w512847 hY hM hb hmax d h3 hz hs hc ht
          · exact w624849.w574309 hu S hN w512847 hY hM hb hmax d h3 hz hs hc
        · exact w624849.w026808 hu S hN w512847 hY hM hb hmax d h3 hz w039105 hlt hs
      · exact w624849.w844391 hu S hN w512847 hY hM hb hmax d h3 hz
    · exact w624849.w622093 hu S hN w512847 hY hM hb hmax d h3
  set w465394 := w859662 S.w579066 b 0 * w859662 S.w579066 b 1 * w281531 D S.δ0 (w859662 S.w579066 b)
    (if S.w579066 (w859662 S.w579066 b 0) < S.w579066 (w859662 S.w579066 b 1) then 1 / 7 else 0) ^ 4 with w076856
  have hya : ∀ d, w680947 D (S.w d) (S.δ d) b = S.w d (w465394 / u i ^ 2) := by
    intro d
    rw [map_div₀, map_pow, ← w759487 d, ← w624849.w509598 (S.w d) u b hb, ← w936043 d]
    rfl
  have w938781 : w680947 D S.w579066 S.δ0 b = S.w579066 (w465394 / u i ^ 2) := by
    rw [map_div₀, map_pow, w802658, ← w624849.w509598 S.w579066 u b hb]
    rfl
  have w279899 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have hG : w465394 / u i ^ 2 ≠ 0 := by
    intro h0
    have h1 : S.w579066 2 ^ 4 * Θ ^ 2 ≤ S.w579066 (w465394 / u i ^ 2) := by rw [← w938781, hmax]; exact hY.1
    have h2 : S.w579066 2 ^ 4 * Θ ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 w279899)) (pow_ne_zero _ hN.2.2.1)
    rw [h0, map_zero] at h1
    exact h2 (le_antisymm h1 zero_le)
  have hle : ∀ d, S.w d (w465394 / u i ^ 2) ≤ S.w579066 (w465394 / u i ^ 2) := by
    intro d
    rw [← hya d, ← w938781, hmax]
    refine le_trans ?_ (hY.2 d)
    unfold w580876
    rcases List.mem_cons.1 hb with h | h
    · rw [h]; exact le_max_left _ _
    · rw [List.mem_singleton.1 h]; exact le_max_right _ _
  intro d
  rw [hya d, w624849.w965760 S hG hle d, ← w938781, hmax]

end w439130.w165290
