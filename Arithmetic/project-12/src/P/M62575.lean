import P.M29179

noncomputable section

namespace w439130.w165290

open Classical w439130.w469703 w439130.w057554 w439130.w559789
open Equiv

namespace w389668

theorem w214285 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : w553964 γ = w553964 γ') (ho : w875373 γ = w875373 γ') :
    γ = γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

theorem w686263 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : w553964 γ = w553964 γ') (hle : γ ≤ γ') :
    w875373 γ' ≤ w875373 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe] at hle
  have := Prod.Lex.le_iff.mp (Multiplicative.toAdd_le.mpr hle)
  rcases this with h1 | ⟨_, h2⟩
  · exact absurd hl (ne_of_lt h1)
  · exact neg_le_neg h2

theorem flat {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 p K F D) (g : F) (hg : g ≠ 0) (hle : ∀ d, S.w d g ≤ S.w579066 g) :
    ∀ d, S.w d g = S.w579066 g := by
  have h0 : ∀ d, 0 ≤ w875373 (S.w d g) := fun d => by
    have := w686263 ((S.w d).ne_zero_iff.mpr hg) (S.w579066.ne_zero_iff.mpr hg) (S.size d g) (hle d)
    rw [S.w342915] at this
    exact this
  have hz : ∀ d, w875373 (S.w d g) = 0 := by
    intro d
    have hs := S.sum g
    have hfin := S.fin g
    rw [finsum_eq_sum _ hfin] at hs
    by_contra w713276
    have hmem : d ∈ hfin.toFinset := by simpa using w713276
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h0 i)).mp hs d hmem
    exact w713276 this
  intro d
  exact w214285 ((S.w d).ne_zero_iff.mpr hg) (S.w579066.ne_zero_iff.mpr hg) (S.size d g)
    (by rw [hz, S.w342915])

theorem w115317 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : w553964 γ = w553964 γ') (hlt : γ < γ') :
    w875373 γ' < w875373 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_lt_coe] at hlt
  have := Prod.Lex.lt_iff.mp (Multiplicative.toAdd_lt.mpr hlt)
  rcases this with h1 | ⟨_, h2⟩
  · exact absurd hl (ne_of_lt h1)
  · exact neg_lt_neg h2

theorem w341389 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (g : F) (hg1 : S.w579066 g ≤ 1)
    (hc : ∀ c : K, ¬ S.w579066 (g - algebraMap K F c) < 1) :
    (∃ d, w875373 (S.w d g) < 0) ∧ ∃ d, 0 < w875373 (S.w d g) := by
  have hg : g ≠ 0 := by
    rintro rfl
    exact hc 0 (by simp)
  have w937357 : ∃ d, w875373 (S.w d g) < 0 := by
    by_contra hno
    push Not at hno
    have hreg : ∀ d, S.w d g ≤ 1 := by
      intro d
      by_contra hgt
      push Not at hgt
      have := w115317 (S.w579066.ne_zero_iff.mpr hg) ((S.w d).ne_zero_iff.mpr hg)
        (S.size d g).symm (lt_of_le_of_lt hg1 hgt)
      rw [S.w342915] at this
      exact absurd (hno d) (not_le.mpr this)
    obtain ⟨c, hc'⟩ := S.regular g hreg
    exact hc c hc'
  refine ⟨w937357, ?_⟩
  obtain ⟨d0, w579870⟩ := w937357
  by_contra hno
  push Not at hno
  have hs := S.sum g
  have hfin := S.fin g
  rw [finsum_eq_sum _ hfin] at hs
  have hmem : d0 ∈ hfin.toFinset := by simpa using w579870.ne
  have := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hno i)).mp hs d0 hmem
  exact w579870.ne this

theorem w251392 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (hb : b ≠ 0)
    (h : w a < w b) : w (a / b) < 1 := by
  rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb))]
  exact h

theorem w713560 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    {a b : F} (h : w (a + b) < w a) : w (b / a - algebraMap K F (-1)) < 1 := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt_zero h
  have e : b / a - algebraMap K F (-1) = (a + b) / a := by
    rw [map_neg, map_one]
    field_simp
    ring
  rw [e]
  exact w251392 w ha h

theorem w433769 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    {a b : F} (ha : a ≠ 0) (h : w b < w a) : w (b / a - algebraMap K F 0) < 1 := by
  rw [map_zero, sub_zero]
  exact w251392 w ha h

theorem w336939 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    {a : F} (ha : a ≠ 0) : w (a / a - algebraMap K F 1) < 1 := by
  rw [map_one, div_self ha, sub_self, map_zero]
  exact zero_lt_one

theorem w834745 {F : Type} [Field F] (w : Valuation F Γ) {a b A B : F} (ha : w a ≤ 1)
    (hb : w b = 1) (hA : w (a - A) < 1) (hB : w (b - B) < 1) : w (a / b - A / B) < 1 := by
  have hB1 : w B = 1 := by
    have h := Valuation.map_sub_eq_of_lt_left w (x := b) (y := b - B) (by rw [hb]; exact hB)
    rwa [sub_sub_cancel, hb] at h
  have hA1 : w A ≤ 1 := by
    have h := Valuation.map_sub w a (a - A)
    rw [sub_sub_cancel] at h
    exact h.trans (max_le ha hA.le)
  have w055743 : b ≠ 0 := by
    rw [← w.ne_zero_iff, hb]
    exact one_ne_zero
  have hB0 : B ≠ 0 := by
    rw [← w.ne_zero_iff, hB1]
    exact one_ne_zero
  have e : a / b - A / B = (B * (a - A) - A * (b - B)) / (b * B) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, hb, hB1, mul_one, div_one]
  apply Valuation.map_sub_lt
  · rw [map_mul, hB1, one_mul]
    exact hA
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hA1) hB

theorem w115243 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (S : v895175 2 K F D) {L Θ : Γ}
    (hN : w582286 u S L Θ) (w512847 : w526652 u S Θ) (hT : w749538 u S Θ) (hM : w492574 u S) :
    S.w579066 (u 1 / u 3) = 1 ∧ (∀ c : K, ¬ S.w579066 ((u 1 / u 3) - algebraMap K F c) < 1) ∧
    ∀ d, (S.w d (u 1) < S.w d (u 3) ↔ S.w d (u 1 / u 3) < 1) ∧ (S.w d (u 3) < S.w d (u 1) ↔ 1 < S.w
      d (u 1 / u 3)) := by
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have h := hu.eq
    rw [Fin.sum_univ_four] at h
    exact h
  have hle : ∀ i, S.w579066 (u i) ≤ n746359 S.w579066 u := fun i =>
    Finset.le_sup (f := fun i => S.w579066 (u i)) (Finset.mem_univ i)
  have w254759 : S.w579066 (u 0 + u 1) < n746359 S.w579066 u := hN.2.2.2.2.2.1.2.1
  have h23 : S.w579066 (u 2 + u 3) < n746359 S.w579066 u := by
    have e : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
    rw [e, Valuation.map_neg]
    exact w254759
  have w754179 : S.w579066 (u 1 + u 0) < n746359 S.w579066 u := by rw [add_comm]; exact w254759
  have h32 : S.w579066 (u 3 + u 2) < n746359 S.w579066 u := by rw [add_comm]; exact h23
  have pair : ∀ a b : F, S.w579066 (a + b) < n746359 S.w579066 u → S.w579066 a = n746359 S.w579066 u → S.w579066 b = n746359 S.w579066 u := by
    intro a b hab ha
    have h := Valuation.map_sub_eq_of_lt_right S.w579066 (x := a + b) (y := a) (by rw [ha]; exact hab)
    rwa [add_sub_cancel_left, ha] at h
  have h13 : S.w579066 (u 1) = S.w579066 (u 3) := by
    by_contra w271364
    have H : (S.w579066 (u 0) < n746359 S.w579066 u ∧ S.w579066 (u 1) < n746359 S.w579066 u) ∨
        (S.w579066 (u 2) < n746359 S.w579066 u ∧ S.w579066 (u 3) < n746359 S.w579066 u) := by
      rcases (hle 1).lt_or_eq with h1 | h1
      · left
        refine ⟨?_, h1⟩
        rcases (hle 0).lt_or_eq with h0 | h0
        · exact h0
        · exact absurd (pair _ _ w254759 h0) h1.ne
      · rcases (hle 3).lt_or_eq with h3 | h3
        · right
          refine ⟨?_, h3⟩
          rcases (hle 2).lt_or_eq with h2 | h2
          · exact h2
          · exact absurd (pair _ _ h23 h2) h3.ne
        · exact absurd (h1.trans h3.symm) w271364
    obtain ⟨i, j, hi, hj⟩ := hM
    obtain ⟨c, hc⟩ : ∃ c : K, S.w579066 (u j / u i - algebraMap K F c) < 1 := by
      rcases H with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> fin_cases i <;> fin_cases j <;>
      first
        | exact absurd hi (ne_of_lt ha)
        | exact absurd hi (ne_of_lt hb)
        | exact ⟨1, w336939 S.w579066 (hu.ne _)⟩
        | exact ⟨-1, w713560 S.w579066 (lt_of_lt_of_eq w254759 hi.symm)⟩
        | exact ⟨-1, w713560 S.w579066 (lt_of_lt_of_eq w754179 hi.symm)⟩
        | exact ⟨-1, w713560 S.w579066 (lt_of_lt_of_eq h23 hi.symm)⟩
        | exact ⟨-1, w713560 S.w579066 (lt_of_lt_of_eq h32 hi.symm)⟩
        | exact ⟨0, w433769 S.w579066 (hu.ne _) (lt_of_lt_of_eq ha hi.symm)⟩
        | exact ⟨0, w433769 S.w579066 (hu.ne _) (lt_of_lt_of_eq hb hi.symm)⟩
    exact hj c hc
  have hpos : ∀ i, S.w579066 (u i) ≠ 0 := fun i => (S.w579066.ne_zero_iff).mpr (hu.ne i)
  have h1 : S.w579066 (u 1 / u 3) = 1 := by
    rw [map_div₀, h13, div_self (hpos 3)]
  have w091250 : S.w579066 (u 3) = n746359 S.w579066 u := by
    rcases (hle 3).lt_or_eq with h3 | h3
    · exfalso
      have w860464 : S.w579066 (u 1) < n746359 S.w579066 u := h13 ▸ h3
      have h0 : S.w579066 (u 0) < n746359 S.w579066 u := by
        rcases (hle 0).lt_or_eq with h0 | h0
        · exact h0
        · exact absurd (pair _ _ w254759 h0) w860464.ne
      have h2 : S.w579066 (u 2) < n746359 S.w579066 u := by
        rcases (hle 2).lt_or_eq with h2 | h2
        · exact h2
        · exact absurd (pair _ _ h23 h2) h3.ne
      obtain ⟨k, -, hk⟩ :=
        Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.w579066 (u i))
      have hk' : n746359 S.w579066 u = S.w579066 (u k) := hk
      fin_cases k
      · exact absurd hk' (ne_of_gt h0)
      · exact absurd hk' (ne_of_gt w860464)
      · exact absurd hk' (ne_of_gt h2)
      · exact absurd hk' (ne_of_gt h3)
    · exact h3
  have w128625 : 0 < n746359 S.w579066 u := by
    rw [← w091250]
    exact zero_lt_iff.mpr (hpos 3)
  refine ⟨h1, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, j, hi, hj⟩ := hM
    have e0 : S.w579066 (u 0 / u 3 - algebraMap K F (-c)) < 1 := by
      have e : u 0 / u 3 - algebraMap K F (-c) =
          (u 0 + u 1) / u 3 - (u 1 / u 3 - algebraMap K F c) := by
        rw [map_neg]
        ring
      rw [e]
      exact Valuation.map_sub_lt S.w579066
        (w251392 S.w579066 (hu.ne 3) (lt_of_lt_of_eq w254759 w091250.symm)) hc
    have e2 : S.w579066 (u 2 / u 3 - algebraMap K F (-1)) < 1 :=
      w713560 S.w579066 (lt_of_lt_of_eq h32 w091250.symm)
    have w694113 : S.w579066 (u 3 / u 3 - algebraMap K F 1) < 1 := w336939 S.w579066 (hu.ne 3)
    have hk : ∀ k, ∃ e : K, S.w579066 (u k / u 3 - algebraMap K F e) < 1 := by
      intro k
      fin_cases k
      exacts [⟨-c, e0⟩, ⟨c, hc⟩, ⟨-1, e2⟩, ⟨1, w694113⟩]
    obtain ⟨w070244, w429416⟩ := hk i
    obtain ⟨w626790, w977828⟩ := hk j
    have ha : S.w579066 (u j / u 3) ≤ 1 := by
      rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr (hpos 3)), w091250]
      exact hle j
    have hb : S.w579066 (u i / u 3) = 1 := by
      rw [map_div₀, hi, w091250, div_self w128625.ne']
    have hq := w834745 S.w579066 ha hb w977828 w429416
    apply hj (w626790 / w070244)
    have e : u j / u i = u j / u 3 / (u i / u 3) := by
      have := hu.ne 3
      have := hu.ne i
      field_simp
    rw [e, map_div₀]
    exact hq
  · intro d
    have hp : 0 < S.w d (u 3) := zero_lt_iff.mpr (((S.w d).ne_zero_iff).mpr (hu.ne 3))
    rw [map_div₀, div_lt_one₀ hp, one_lt_div₀ hp]
    exact ⟨Iff.rfl, Iff.rfl⟩

theorem w112051 {γ γ' : Γ} (h : γ ≠ 0) (h0 : w875373 γ = 0) (hl : w553964 γ' = w553964 γ)
    (hlt : γ < 1) : γ' < 1 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rcases eq_or_ne γ' 0 with rfl | h'
  · exact WithZero.zero_lt_coe 1
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hl h0
  rw [← WithZero.coe_one, WithZero.coe_lt_coe] at hlt ⊢
  have ha := Prod.Lex.lt_iff.mp (Multiplicative.toAdd_lt.mpr hlt)
  apply Multiplicative.toAdd_lt.mp
  apply Prod.Lex.lt_iff.mpr
  simp only [toAdd_one] at ha ⊢
  left
  rcases ha with h1 | ⟨h1, h2⟩
  · rw [hl]; exact h1
  · exfalso
    rw [h0] at h2
    exact lt_irrefl _ h2

theorem w520538 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} (hb : b ≠ 0)
    (h : w ((a + b) / b) < 1) : w a = w b := by
  have hb' : (0 : Γ) < w b := zero_lt_iff.mpr ((w.ne_zero_iff).mpr hb)
  rw [Valuation.map_div, div_lt_one₀ hb'] at h
  have e : a = (a + b) + -b := by ring
  rw [e, Valuation.map_add_eq_of_lt_right w (by rwa [Valuation.map_neg]), Valuation.map_neg]

theorem w539590 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (w254759 : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) : w859662 w u = u := by
  simp [w859662, w254759, h23]

theorem w573837 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (w254759 : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) : n746359 w u = max (w (u 1)) (w (u 3)) := by
  simp only [n746359]
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by rfl]
  simp [Finset.sup_insert, w254759, h23]

theorem w154357 (a b Y m : Γ) (hb : b ≠ 0) (hm : m ≠ 0) :
    a * a * Y ^ 4 / (b * m) ^ 2 * (a / b) ^ 2 * m ^ 2 = (a / b * Y) ^ 4 := by
  field_simp

theorem w333801 (b Y m : Γ) (hb : b ≠ 0) (hm : m ≠ 0) :
    b * b * Y ^ 4 / (b * m) ^ 2 * m ^ 2 = Y ^ 4 := by
  field_simp

theorem w461930 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (h3 : u 3 ≠ 0)
    (w254759 : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) :
    w680947 D w δ u * w (u 1 / u 3) ^ 2 * max 1 (w (u 1 / u 3)) ^ 2 =
        w (-(u 1 / u 3 * w281531 D δ u 0)) ^ 4 ∧
      w680947 D w δ (w023256 u) * max 1 (w (u 1 / u 3)) ^ 2 = w (w281531 D δ (w023256 u) 0) ^ 4 := by
  have hb : w (u 3) ≠ 0 := w.ne_zero_iff.mpr h3
  have hb' : (0 : Γ) < w (u 3) := zero_lt_iff.mpr hb
  have hn : n746359 w u = w (u 3) * max 1 (w (u 1 / u 3)) := by
    rw [w573837 w u w254759 h23, Valuation.map_div]
    rcases le_total (w (u 1)) (w (u 3)) with h | h
    · rw [max_eq_right h, max_eq_left ((div_le_one₀ hb').mpr h), mul_one]
    · rw [max_eq_left h, max_eq_right ((one_le_div₀ hb').mpr h)]
      field_simp
  have hna : n746359 w (w023256 u) = n746359 w u := by
    rw [w573837 w u w254759 h23,
      w573837 w (w023256 u) (by simpa [w023256] using h23) (by simpa [w023256] using w254759)]
    simp [w023256, max_comm]
  have hs' : w859662 w (w023256 u) = w023256 u :=
    w539590 w (w023256 u) (by simpa [w023256] using h23) (by simpa [w023256] using w254759)
  have hc : ¬ w (w023256 u 0) < w (w023256 u 1) := by simp [w023256, h23]
  have ha0 : w023256 u 0 = u 2 := rfl
  have w350689 : w023256 u 1 = u 3 := rfl
  generalize w424745 : max 1 (w (u 1 / u 3)) = m at hn
  have hm : m ≠ 0 := by
    rw [← w424745]
    exact (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  refine ⟨?_, ?_⟩
  · simp only [w680947, w822701, w539590 w u w254759 h23, w254759, lt_irrefl, ite_false, hn]
    simp only [Valuation.map_mul, Valuation.map_pow, Valuation.map_neg, Valuation.map_div, w254759]
    exact w154357 _ _ _ _ hb hm
  · simp only [w680947, w822701, hs', hc, ite_false, hna, hn]
    rw [ha0, w350689]
    simp only [Valuation.map_mul, Valuation.map_pow, h23]
    exact w333801 _ _ _ hb hm

theorem w697005 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (S : v895175 2 K F D) {L Θ : Γ}
    (hN : w582286 u S L Θ) (w512847 : w526652 u S Θ) (hT : w749538 u S Θ) (hM : w492574 u S) :
    w680947 D S.w579066 S.δ0 u = S.w579066 (-(u 1 / u 3 * w281531 D S.δ0 u 0)) ^ 4 ∧ w680947 D S.w579066 S.δ0 (w023256 u) = S.w579066
      (w281531 D S.δ0 (w023256 u) 0) ^ 4 ∧
    ∀ d, w680947 D (S.w d) (S.δ d) u * S.w d (u 1 / u 3) ^ 2 * max 1 (S.w d (u 1 / u 3)) ^ 2 = S.w d (-(u
      1 / u 3 * w281531 D (S.δ d) u 0)) ^ 4 ∧
      w680947 D (S.w d) (S.δ d) (w023256 u) * max 1 (S.w d (u 1 / u 3)) ^ 2 = S.w d (w281531 D (S.δ d) (w023256
        u) 0) ^ 4 := by
  have hA := (w115243 hu S hN w512847 hT hM).1
  have w713276 := hu.ne
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have w922609 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination h4
  have hoff : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hlt : S.w579066 (u 0 + u 1) < n746359 S.w579066 u := hN.2.2.2.2.2.1.2.1
  have h13 : S.w579066 (u 1) = S.w579066 (u 3) := by
    rw [Valuation.map_div, div_eq_one_iff_eq (S.w579066.ne_zero_iff.mpr (w713276 3))] at hA
    exact hA
  have hc0 : S.w579066 (u 0 + u 1) < S.w579066 (u 1) := by
    by_contra hc
    rw [not_lt] at hc
    have w239942 : S.w579066 (u 1) < n746359 S.w579066 u := lt_of_le_of_lt hc hlt
    have w586492 : S.w579066 (u 0) < n746359 S.w579066 u := by
      have e : u 0 = (u 0 + u 1) - u 1 := by ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub S.w579066 _ _) (max_lt hlt w239942)
    have g2 : S.w579066 (u 2) < n746359 S.w579066 u := by
      have e : u 2 = -(u 0 + u 1) - u 3 := by linear_combination h4
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub S.w579066 _ _)
        (max_lt (by rwa [Valuation.map_neg]) (h13 ▸ w239942))
    have w731638 : S.w579066 (u 3) < n746359 S.w579066 u := h13 ▸ w239942
    have w264725 : ∀ i, S.w579066 (u i) < n746359 S.w579066 u := by
      intro i
      fin_cases i
      · exact w586492
      · exact w239942
      · exact g2
      · exact w731638
    exact lt_irrefl _ ((Finset.sup_lt_iff (lt_of_le_of_lt bot_le hlt)).mpr fun i _ => w264725 i)
  have w697155 : S.w579066 ((u 0 + u 1) / u 1) < 1 := by
    rw [Valuation.map_div, div_lt_one₀ (zero_lt_iff.mpr (S.w579066.ne_zero_iff.mpr (w713276 1)))]
    exact hc0
  have w730691 : S.w579066 ((u 2 + u 3) / u 3) < 1 := by
    rw [w922609, Valuation.map_div, Valuation.map_neg,
      div_lt_one₀ (zero_lt_iff.mpr (S.w579066.ne_zero_iff.mpr (w713276 3))), ← h13]
    exact hc0
  have hd : ∀ d, S.w d ((u 0 + u 1) / u 1) < 1 ∧ S.w d ((u 2 + u 3) / u 3) < 1 := fun d =>
    ⟨w112051 (S.w579066.ne_zero_iff.mpr (div_ne_zero hoff (w713276 1))) (S.w342915 _)
        (S.size d _) w697155,
      w112051 (S.w579066.ne_zero_iff.mpr (div_ne_zero (hu.off 2 3 (by decide)) (w713276 3)))
        (S.w342915 _) (S.size d _) w730691⟩
  have e0 := w461930 (D := D) S.w579066 S.δ0 u (w713276 3) (w520538 S.w579066 (w713276 1) w697155)
    (w520538 S.w579066 (w713276 3) w730691)
  rw [hA] at e0
  refine ⟨?_, ?_, fun d => w461930 (D := D) (S.w d) (S.δ d) u (w713276 3)
    (w520538 _ (w713276 1) (hd d).1) (w520538 _ (w713276 3) (hd d).2)⟩
  · simpa using e0.1
  · simpa using e0.2

theorem w498377 {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y z : F}
    (hy : w y ^ 2 < Θ) (hz : w z ^ 2 < Θ) : w (y + z) ^ 2 < Θ := by
  refine lt_of_le_of_lt (pow_le_pow_left₀ zero_le (w.map_add y z) 2) ?_
  rcases max_choice (w y) (w z) with h | h <;> rw [h] <;> assumption

theorem w350049 {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y z : F}
    (hy : w y ^ 2 < Θ) (hz : w z ^ 2 < Θ) : w (y - z) ^ 2 < Θ := by
  rw [sub_eq_add_neg]
  exact w498377 w hy (by rwa [Valuation.map_neg])

theorem w966031 {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y z : F}
    (hy : w y ^ 2 < Θ) (hz : w z ≤ 1) : w (y * z) ^ 2 < Θ := by
  rw [map_mul]
  exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le (mul_le_of_le_one_right zero_le hz) 2) hy

theorem w846194 {F : Type} [Field F] (w : Valuation F Γ) {Θ : Γ} {y : F}
    (hy : w y ^ 2 < Θ) (hΘ : Θ < 1) : w y < 1 :=
  (pow_lt_one_iff_of_nonneg zero_le two_ne_zero).mp (hy.trans hΘ)

theorem w043576 {x Θ t : Γ} (w423507 : Θ ≠ 0) (w650868 : Θ < 1) (ht : t < 1)
    (hx : x ^ 7 ≤ max (t ^ 7 * Θ ^ 4) (Θ ^ 7)) : x ^ 2 < Θ := by
  have hpos : 0 < Θ := zero_lt_iff.mpr w423507
  by_contra hc
  push Not at hc
  have h1 : Θ ^ 7 ≤ max (t ^ 7 * Θ ^ 4) (Θ ^ 7) ^ 2 := by
    calc Θ ^ 7 ≤ (x ^ 2) ^ 7 := pow_le_pow_left₀ zero_le hc 7
      _ = (x ^ 7) ^ 2 := by rw [← pow_mul, ← pow_mul]
      _ ≤ _ := pow_le_pow_left₀ zero_le hx 2
  rcases max_choice (t ^ 7 * Θ ^ 4) (Θ ^ 7) with h | h <;> rw [h] at h1
  · have w855265 : t ^ 14 * Θ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right zero_le w650868.le) (pow_lt_one₀ zero_le ht (by norm_num))
    have e : (t ^ 7 * Θ ^ 4) ^ 2 = (t ^ 14 * Θ) * Θ ^ 7 := by
      rw [mul_assoc, ← pow_succ', mul_pow, ← pow_mul, ← pow_mul]
    rw [e] at h1
    exact absurd h1 (not_le.mpr (mul_lt_of_lt_one_left (pow_pos hpos 7) w855265))
  · rw [← pow_mul] at h1
    exact absurd h1 (not_le.mpr (pow_lt_pow_right_of_lt_one₀ hpos w650868 (by norm_num)))

theorem w875050 {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} {a c : F}
    (hc : w c ≤ N) (hs : w (a + c) < N) : w a = N → w c = N := by
  intro h
  by_contra hc'
  have hlt : w c < w a := h ▸ lt_of_le_of_ne hc hc'
  rw [w.map_add_eq_of_lt_left hlt, h] at hs
  exact lt_irrefl _ hs

theorem w557566 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b x : F) (hx : x ≠ 0) (w252782 : D x ≠ 0) (hbx : b - x ≠ 0) :
    D b / (D x / x) = b + D ((b - x) / x) / ((b - x) / x) / (D x / x) * (b - x) := by
  rw [Derivation.leibniz_div, map_sub, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem w631010 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b x t : F) (hx : x ≠ 0) (w252782 : D x ≠ 0) (hβ : D b / (D x / x) = b + t * (b - x)) :
    D (D b / (D x / x)) / (D x / x) =
      D b / (D x / x) + D t / (D x / x) * (b - x) + t * (D b / (D x / x) - x) := by
  have e : D (D b / (D x / x)) = D (b + t * (b - x)) := by rw [hβ]
  rw [e, map_add, Derivation.leibniz, map_sub, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem w156054 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (S : v895175 2 K F D) {L Θ : Γ}
    (hN : w582286 u S L Θ) (w512847 : w526652 u S Θ) (hT : w749538 u S Θ) (hM : w492574 u S) :
    S.w579066 ((u 0 + u 1) / u 3) ^ 2 < Θ ∧ S.w579066 (w563421 D u) ^ 2 < Θ ∧ S.w579066 (D ((u 0 + u 1) / u 3) / lam D
      u) ^ 2 < Θ ∧
    S.w579066 (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u) ^ 2 < Θ := by
  obtain ⟨hx1, -, -⟩ := w115243 hu S hN w512847 hT hM
  unfold w582286 at hN
  obtain ⟨w262360, -, w423507, -, w155282, w313416, -⟩ := hN
  unfold w559789.One at w313416
  obtain ⟨hL, hlt, hH, -⟩ := w313416
  have w713276 := hu.ne
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have w650868 : Θ < 1 := w155282
  have hpos : 0 < Θ := zero_lt_iff.mpr w423507
  have hle : ∀ i, S.w579066 (u i) ≤ n746359 S.w579066 u := fun i =>
    Finset.le_sup (f := fun i => S.w579066 (u i)) (Finset.mem_univ i)
  have h23 : S.w579066 (u 2 + u 3) < n746359 S.w579066 u := by
    have hs := hu.eq
    rw [Fin.sum_univ_four] at hs
    have : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hs
    rw [this, Valuation.map_neg]
    exact hlt
  have w499652 : S.w579066 (u 1) = S.w579066 (u 3) := by
    rw [map_div₀] at hx1
    exact (div_eq_one_iff_eq ((S.w579066.ne_zero_iff).mpr (w713276 3))).mp hx1
  have w456038 : S.w579066 (u 1) = n746359 S.w579066 u := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w579066 (u i))
    have hk' : S.w579066 (u k) = n746359 S.w579066 u := hk.symm
    fin_cases k
    · exact w875050 S.w579066 (hle 1) hlt hk'
    · exact hk'
    · exact w499652.trans (w875050 S.w579066 (hle 3) h23 hk')
    · exact w499652.trans hk'
  have w450000 : S.w579066 (u 0) = n746359 S.w579066 u :=
    w875050 S.w579066 (hle 0) (by rwa [add_comm]) w456038
  have w303567 : S.w579066 (u 3) = n746359 S.w579066 u := w499652.symm.trans w456038
  have w475049 : S.w579066 (u 2) = n746359 S.w579066 u :=
    w875050 S.w579066 (hle 2) (by rwa [add_comm]) w303567
  have w595136 : n746359 S.w579066 u ≠ 0 := w456038 ▸ (S.w579066.ne_zero_iff).mpr (w713276 1)
  have w066416 : w859662 S.w579066 u = u := by
    unfold w859662
    simp [w450000, w456038, w475049, w303567]
  rw [w066416] at hL hH
  unfold w960669 at hH
  obtain ⟨-, w616095, w400511, -, -⟩ := hH w303567
  have hb : S.w579066 ((u 0 + u 1) / u 3) ^ 2 < Θ := w043576 w423507 w650868 h2 w616095
  have w704676 : S.w579066 (u 0 / u 1) = 1 := by rw [map_div₀, w450000, w456038, div_self w595136]
  have htA : S.w579066 (w563421 D u) ^ 2 < Θ := by
    rw [map_mul, w704676, one_mul, map_pow, hx1, one_pow, div_one] at w400511
    exact w043576 w423507 w650868 h2 w400511
  have w605702 : lam D u = D (u 1 / u 3) / (u 1 / u 3) := rfl
  have w966046 : u 1 / u 3 ≠ 0 := div_ne_zero (w713276 1) (w713276 3)
  have w740422 : lam D u ≠ 0 := fun h => w262360 (by rw [← hL, h, map_zero])
  have hDX : D (u 1 / u 3) ≠ 0 := by
    intro h
    apply w740422
    rw [w605702, h, zero_div]
  have hb1 : S.w579066 ((u 0 + u 1) / u 3) < 1 := w846194 S.w579066 hb w650868
  have w817560 : S.w579066 (w563421 D u) < 1 := w846194 S.w579066 htA w650868
  have hbx : (u 0 + u 1) / u 3 - u 1 / u 3 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, hx1] at hb1
    exact lt_irrefl _ hb1
  have w364809 : S.w579066 ((u 0 + u 1) / u 3 - u 1 / u 3) ≤ 1 :=
    (S.w579066.map_sub _ _).trans (max_le hb1.le hx1.le)
  have hq : u 0 / u 1 = ((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3) := by
    field_simp [w713276 1, w713276 3]
    ring
  have w117037 : w563421 D u = D (((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3)) /
      (((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3)) / (D (u 1 / u 3) / (u 1 / u 3)) := by
    unfold w563421 v407895 lam v407895
    rw [hq]
  have w326949 : D ((u 0 + u 1) / u 3) / (D (u 1 / u 3) / (u 1 / u 3)) =
      (u 0 + u 1) / u 3 + w563421 D u * ((u 0 + u 1) / u 3 - u 1 / u 3) := by
    rw [w117037]
    exact w557566 D _ _ w966046 hDX hbx
  have hβ : S.w579066 (D ((u 0 + u 1) / u 3) / (D (u 1 / u 3) / (u 1 / u 3))) ^ 2 < Θ := by
    rw [w326949]
    exact w498377 S.w579066 hb (w966031 S.w579066 htA w364809)
  have w195375 : S.w579066 (D ((u 0 + u 1) / u 3) / (D (u 1 / u 3) / (u 1 / u 3)) - u 1 / u 3) ≤ 1 :=
    (S.w579066.map_sub _ _).trans (max_le (w846194 S.w579066 hβ w650868).le hx1.le)
  have w100591 : S.w579066 (v930430 D u 1) ^ 2 < Θ := by
    have hz := w512847.1
    unfold w476996 at hz
    rw [if_pos (w475049.trans w303567.symm), w066416] at hz
    unfold w574720 at hz
    rw [if_neg (by rw [w450000, w456038]; exact lt_irrefl _)] at hz
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, w450000, w456038, w475049, w303567, mul_comm,
      mul_div_assoc, ← pow_three', div_self (pow_ne_zero 3 w595136), mul_one] at hz
    have hsq : (S.w579066 (v930430 D u 1) ^ 2) ^ 2 ≤ (S.w579066 2 ^ 2 * Θ) ^ 2 := by
      rw [← pow_mul, mul_pow, ← pow_mul]
      exact hz
    have := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hsq
    exact lt_of_le_of_lt this (mul_lt_of_lt_one_left hpos (pow_lt_one₀ zero_le h2 two_ne_zero))
  have w421434 : D (w563421 D u) / (D (u 1 / u 3) / (u 1 / u 3)) = v930430 D u 1 - w563421 D u - w563421 D u ^ 2 := by
    unfold v930430
    rw [w605702]
    ring
  have w534124 : S.w579066 (D (w563421 D u) / (D (u 1 / u 3) / (u 1 / u 3))) ^ 2 < Θ := by
    rw [w421434, pow_two (w563421 D u)]
    exact w350049 S.w579066 (w350049 S.w579066 w100591 htA) (w966031 S.w579066 htA w817560.le)
  rw [w605702]
  refine ⟨hb, htA, hβ, ?_⟩
  rw [w631010 D _ _ _ w966046 hDX w326949]
  exact w498377 S.w579066 (w498377 S.w579066 hβ (w966031 S.w579066 w534124 w364809))
    (w966031 S.w579066 htA w195375)

theorem w521723 {w187560 t m Θ Y : Γ} (w503105 : w187560 ≠ 0) (ht : t ≤ w187560 * m) (hm : m ^ 2 < Θ)
    (hY : w187560 ^ 4 * Θ ^ 2 ≤ Y) : t ^ 4 < Y := by
  calc t ^ 4 ≤ (w187560 * m) ^ 4 := pow_le_pow_left₀ zero_le ht 4
    _ = w187560 ^ 4 * (m ^ 2) ^ 2 := by rw [mul_pow, ← pow_mul]
    _ < w187560 ^ 4 * Θ ^ 2 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hm zero_le two_ne_zero)
          (pow_pos (zero_lt_iff.mpr w503105) 4)
    _ ≤ Y := hY

theorem w269719 {a c Θ : Γ} (ha : a ^ 2 < Θ) (hc : c ^ 2 < Θ) : max a c ^ 2 < Θ := by
  rcases le_total a c with h | h
  · rw [max_eq_right h]; exact hc
  · rw [max_eq_left h]; exact ha

theorem w833897 {a Θ : Γ} (ha : a ^ 2 < Θ) (hΘ : Θ < 1) : a < 1 := by
  by_contra hc
  push Not at hc
  exact absurd (lt_of_le_of_lt (one_le_pow₀ hc) (ha.trans hΘ)) (lt_irrefl _)

theorem w639074 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b l β : F) (hx : x ≠ 0) (hbx : b - x ≠ 0) (hl : l ≠ 0) (w252782 : D x = l * x)
    (w826361 : D b = l * β) : v407895 D ((b - x) / x) / l = (β - b) / (b - x) := by
  simp only [v407895, Derivation.leibniz_div, smul_eq_mul, map_sub, w252782, w826361]
  field_simp
  ring

theorem w966807 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b l β y : F) (hbx : b - x ≠ 0) (hl : l ≠ 0) (w252782 : D x = l * x) (w826361 : D b = l * β)
    (w509188 : D β = l * y) :
    D ((β - b) / (b - x)) / l = ((y - β) * (b - x) - (β - b) * (β - x)) / (b - x) ^ 2 := by
  simp only [Derivation.leibniz_div, smul_eq_mul, map_sub, w252782, w826361, w509188]
  field_simp

theorem w115388 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (S : v895175 2 K F D) {L Θ : Γ}
    (hN : w582286 u S L Θ) (w512847 : w526652 u S Θ) (hT : w749538 u S Θ) (hM : w492574 u S) :
    ∀ d, S.w579066 ((-(u 1 / u 3 * w281531 D (S.δ d) u 0)) - (-(u 1 / u 3 * w281531 D S.δ0 u 0))) ^ 4 < w580876 D S.w579066
      S.δ0 u ∧
    S.w579066 ((2 * (u 1 * w793085 D (S.δ d) u / lam D u)) - (2 * (u 1 * w793085 D S.δ0 u / lam D u))) ^ 4 < w580876 D
      S.w579066 S.δ0 u := by
  intro d
  have w713276 := hu.ne
  have h1 : u 1 ≠ 0 := w713276 1
  have h3 : u 3 ≠ 0 := w713276 3
  have w254759 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have w279899 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  obtain ⟨hx1, -, -⟩ := w115243 hu S hN w512847 hT hM
  obtain ⟨hb, htA, hβ, hy⟩ := w156054 hu S hN w512847 hT hM
  obtain ⟨φ, hφ⟩ := S.compat d
  have he : ∀ g, S.w579066 (S.δ d g - S.δ0 g - φ * D g) ≤ S.w579066 2 * S.w579066 g := by
    intro g
    have := hφ g
    simpa using this
  have w503105 : S.w579066 (2 : F) ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact w279899
  have w387345 : S.w579066 (2 : F) < 1 := by
    have := S.small
    simpa using this
  have w650868 : Θ < 1 := hN.2.2.2.2.1
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero (w713276 1) (w713276 3)
  have w252782 : D (u 1 / u 3) = lam D u * (u 1 / u 3) := by
    rw [lam, v407895, div_mul_cancel₀ _ hx0]
  have w304552 : max (max (S.w579066 ((u 0 + u 1) / u 3)) (S.w579066 (w563421 D u)))
      (max (S.w579066 (D ((u 0 + u 1) / u 3) / lam D u))
        (S.w579066 (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u))) ^ 2 < Θ :=
    w269719 (w269719 hb htA) (w269719 hβ hy)
  set m := max (max (S.w579066 ((u 0 + u 1) / u 3)) (S.w579066 (w563421 D u)))
      (max (S.w579066 (D ((u 0 + u 1) / u 3) / lam D u))
        (S.w579066 (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u))) with hm
  have w367314 : S.w579066 ((u 0 + u 1) / u 3) ≤ m := le_max_of_le_left (le_max_left _ _)
  have htm : S.w579066 (w563421 D u) ≤ m := le_max_of_le_left (le_max_right _ _)
  have w116073 : S.w579066 (D ((u 0 + u 1) / u 3) / lam D u) ≤ m := le_max_of_le_right (le_max_left _ _)
  have w895458 : S.w579066 (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u) ≤ m :=
    le_max_of_le_right (le_max_right _ _)
  have hb1 := w833897 hb w650868
  have w195375 := w833897 hβ w650868
  have hTm : S.w579066 (D (w563421 D u) / lam D u) ≤ m := by
    rcases eq_or_ne (lam D u) 0 with hl | hl
    · simp [hl]
    have hbx : S.w579066 ((u 0 + u 1) / u 3 - u 1 / u 3) = 1 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by rw [hx1]; exact hb1)]
      exact hx1
    have w823970 : (u 0 + u 1) / u 3 - u 1 / u 3 ≠ 0 := by
      intro h
      rw [h, map_zero] at hbx
      exact zero_ne_one hbx
    have w826361 : D ((u 0 + u 1) / u 3) = lam D u * (D ((u 0 + u 1) / u 3) / lam D u) := by
      rw [mul_div_assoc']
      exact (mul_div_cancel_left₀ _ hl).symm
    have w509188 : D (D ((u 0 + u 1) / u 3) / lam D u) =
        lam D u * (D (D ((u 0 + u 1) / u 3) / lam D u) / lam D u) := by
      field_simp
    have hq : u 0 / u 1 = ((u 0 + u 1) / u 3 - u 1 / u 3) / (u 1 / u 3) := by
      field_simp
      ring
    have w348573 : w563421 D u = (D ((u 0 + u 1) / u 3) / lam D u - (u 0 + u 1) / u 3) /
        ((u 0 + u 1) / u 3 - u 1 / u 3) := by
      rw [w563421, hq]
      exact w639074 D _ _ _ _ hx0 w823970 hl w252782 w826361
    rw [w348573, w966807 D _ _ _ _ _ w823970 hl w252782 w826361 w509188, map_div₀, map_pow, hbx, one_pow,
      div_one]
    apply Valuation.map_sub_le
    · rw [map_mul, hbx, mul_one]
      exact Valuation.map_sub_le _ w895458 w116073
    · rw [map_mul, ← mul_one m]
      exact mul_le_mul' (Valuation.map_sub_le _ w116073 w367314)
        (Valuation.map_sub_le _ w195375.le hx1.le)
  have hK : φ * D (w563421 D u) = φ * D (u 1 / u 3) / (u 1 / u 3) * (D (w563421 D u) / lam D u) := by
    rcases eq_or_ne (lam D u) 0 with hl | hl
    · simp [w563421, hl]
    · rw [w252782]
      field_simp
  refine ⟨w521723 w503105 ?_ w304552 hT.1, w521723 w503105 ?_ w304552 hT.1⟩
  · have w759487 : (-(u 1 / u 3 * w281531 D (S.δ d) u 0)) - (-(u 1 / u 3 * w281531 D S.δ0 u 0)) =
        -(u 1 / u 3) * ((S.δ d (w563421 D u) - S.δ0 (w563421 D u) - φ * D (w563421 D u)) -
          (S.δ d (u 1 / u 3) - S.δ0 (u 1 / u 3) - φ * D (u 1 / u 3)) / (u 1 / u 3) *
            (D (w563421 D u) / lam D u)) := by
      simp only [w281531, zero_mul, add_zero]
      linear_combination (-(u 1 / u 3)) * hK
    rw [w759487, map_mul, Valuation.map_neg, hx1, one_mul]
    apply Valuation.map_sub_le
    · exact (he _).trans (mul_le_mul' le_rfl htm)
    · rw [map_mul, map_div₀, hx1, div_one]
      exact mul_le_mul' ((he _).trans (by rw [hx1, mul_one])) hTm
  · rcases eq_or_ne (lam D u) 0 with hl | hl
    · simp [hl]
    have w759487 : (2 * (u 1 * w793085 D (S.δ d) u / lam D u)) - (2 * (u 1 * w793085 D S.δ0 u / lam D u)) =
        (S.δ d (u 1 / u 3) - S.δ0 (u 1 / u 3) - φ * D (u 1 / u 3)) / (u 1 / u 3) *
          (D ((u 0 + u 1) / u 3) / lam D u) -
        (S.δ d ((u 0 + u 1) / u 3) - S.δ0 ((u 0 + u 1) / u 3) - φ * D ((u 0 + u 1) / u 3)) := by
      simp only [w793085, w403562, symbol]
      rw [w252782]
      field_simp
      ring
    rw [w759487]
    apply Valuation.map_sub_le
    · rw [map_mul, map_div₀, hx1, div_one]
      exact mul_le_mul' ((he _).trans (by rw [hx1, mul_one])) w116073
    · exact (he _).trans (mul_le_mul' le_rfl w367314)

theorem w041829 {a b : Γ} (h : a ^ 2 < b) : a ^ 4 < b ^ 2 := by
  have h' : (a ^ 2) ^ 2 < b ^ 2 := pow_lt_pow_left₀ h zero_le two_ne_zero
  rwa [← pow_mul] at h'

theorem w307336 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (h1 : u 1 ≠ 0) (h3 : u 3 ≠ 0) : lam D (w023256 u) = -lam D u := by
  have he : (w023256 u) 1 / (w023256 u) 3 = (u 1 / u 3)⁻¹ := by
    simp [w023256, inv_div]
  simp only [lam, v407895, he, Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem w491080 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (hb : 1 + (u 0 + u 1) / u 3 ≠ 0) :
    w563421 D (w023256 u) = -(D ((u 0 + u 1) / u 3) / lam D u) / (1 + (u 0 + u 1) / u 3) := by
  have h3 := hu.ne 3
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : (w023256 u) 0 / (w023256 u) 1 = -(1 + (u 0 + u 1) / u 3) := by
    simp only [w023256]
    simp
    field_simp
    linear_combination hs
  rw [w563421, h23, w307336 (hu.ne 1) h3]
  have hb' : -(1 + (u 0 + u 1) / u 3) ≠ 0 := neg_ne_zero.mpr hb
  simp only [v407895, map_neg, map_add, Derivation.map_one_eq_zero, zero_add]
  by_cases hl : lam D u = 0
  · simp [hl]
  · field_simp

theorem w962905 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (S : v895175 2 K F D) {L Θ : Γ}
    (hN : w582286 u S L Θ) (w512847 : w526652 u S Θ) (hT : w749538 u S Θ) (hM : w492574 u S) :
    ∀ d, S.w579066 ((w281531 D (S.δ d) (w023256 u) 0) - (w281531 D S.δ0 (w023256 u) 0)) ^ 4 < w580876 D S.w579066 S.δ0 u := by
  intro d
  obtain ⟨w073020, -, w630171, w647467⟩ := w156054 hu S hN w512847 hT hM
  obtain ⟨-, -, w423507, -, w155282, -⟩ := hN
  have w315725 := hT.1
  obtain ⟨φ, hφ⟩ := S.compat d
  have h1 := hu.ne 1
  have h3 := hu.ne 3
  have hφ' : ∀ g, S.w579066 (S.δ d g - S.δ0 g - φ * D g) ≤ S.w579066 2 * S.w579066 g := by
    intro g
    simpa using hφ g
  have w558977 : S.w579066 2 ≤ 1 := by
    have := S.w579066.map_add 1 1
    rwa [one_add_one_eq_two, S.w579066.map_one, max_self] at this
  have w739633 : S.w579066 2 ≠ 0 := by
    rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
    exact two_ne_zero
  have w650868 : Θ ≤ 1 := w155282.le
  have w242314 : ∀ a : Γ, a ^ 2 < Θ → a < 1 := by
    intro a ha
    by_contra hc
    push Not at hc
    exact absurd (ha.trans_le w650868) (not_lt.mpr (one_le_pow₀ hc))
  have hb1 : S.w579066 (1 + (u 0 + u 1) / u 3) = 1 := Valuation.map_one_add_of_lt _ (w242314 _ w073020)
  have w055743 : 1 + (u 0 + u 1) / u 3 ≠ 0 := fun h => by
    rw [h, map_zero] at hb1
    exact zero_ne_one hb1
  have w371273 := w491080 (K := K) (D := D) hu w055743
  have w605702 := w307336 (K := K) (D := D) h1 h3
  set w128421 := (u 0 + u 1) / u 3 with w917417
  set β := D w128421 / lam D u with hβ
  set γ := D β / lam D u with hγ
  set w144969 := w563421 D (w023256 u) with w213920
  set x' := (w023256 u) 1 / (w023256 u) 3 with hx'
  have w235660 : x' ≠ 0 := by simp [x', w023256, h1, h3]
  set w424811 := lam D (w023256 u) with w083024
  set E := D w144969 / w424811 with hE
  have w606282 : E = γ / (1 + w128421) - β ^ 2 / (1 + w128421) ^ 2 := by
    rw [hE, w371273, w605702]
    by_cases hl : lam D u = 0
    · simp [hβ, hγ, hl]
    · have w826361 : D w128421 = β * lam D u := by rw [hβ]; field_simp
      have w509188 : D β = γ * lam D u := by rw     [hγ]; field_simp
      rw [Derivation.leibniz_div, map_neg,          map_add, Derivation.map_one_eq_zero, zero_add, w826361, w509188]
      simp only [smul_eq_mul]
      field_simp
      ring
  have key : D w144969 = w424811 * E := by
    by_cases hl : w424811 = 0
    · have : w144969 = 0 := by
        simp only [w144969, w563421]
        rw [show lam D (w023256 u) = 0 from hl, div_zero]
      rw [this, D.map_zero, hl, zero_mul]
    · rw [hE]
      field_simp
  have hyc : w281531 D (S.δ d) (w023256 u) 0 - w281531 D S.δ0 (w023256 u) 0 =
      (S.δ d w144969 - S.δ0 w144969 - φ * D w144969) - (S.δ d x' - S.δ0 x' - φ * D x') / x' * E +
        φ * (D w144969 - D x' / x' * E) := by
    show (S.δ d w144969 - S.δ d x' / x' * D w144969 / w424811 + 0 * w144969 * 2 * w721339 D (S.δ d) (w023256 u)) -
      (S.δ0 w144969 - S.δ0 x' / x' * D w144969 / w424811 + 0 * w144969 * 2 * w721339 D S.δ0 (w023256 u)) = _
    rw [hE]
    ring
  have hz : D w144969 - D x' / x' * E = 0 := sub_eq_zero.mpr key
  rw [hyc, hz, mul_zero, add_zero]
  set M := max (S.w579066 β) (max (S.w579066 γ) (S.w579066 β ^ 2)) with w357003
  have w505753 : S.w579066 w144969 = S.w579066 β := by
    rw [w371273, map_div₀, Valuation.map_neg, hb1, div_one]
  have w105981 : S.w579066 E ≤ max (S.w579066 γ) (S.w579066 β ^ 2) := by
    rw [w606282]
    refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_div₀, hb1, div_one]
    · rw [map_div₀, map_pow, map_pow, hb1, one_pow, div_one]
  have w441559 : S.w579066 ((S.δ d x' - S.δ0 x' - φ * D x') / x') ≤ S.w579066 2 := by
    have hx0 : S.w579066 x' ≠ 0 := (Valuation.ne_zero_iff _).mpr w235660
    rw [map_div₀]
    calc S.w579066 (S.δ d x' - S.δ0 x' - φ * D x') / S.w579066 x' ≤ S.w579066 2 * S.w579066 x' / S.w579066 x' := by
          gcongr <;> first | exact hφ' x' | exact zero_le
      _ = S.w579066 2 := by field_simp
  have hdiff : S.w579066 ((S.δ d w144969 - S.δ0 w144969 - φ * D w144969) -
      (S.δ d x' - S.δ0 x' - φ * D x') / x' * E) ≤ S.w579066 2 * M := by
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · refine (hφ' w144969).trans ?_
      rw [w505753]
      gcongr
      exact le_max_left _ _
    · rw [map_mul]
      calc _ ≤ S.w579066 2 * S.w579066 E := by gcongr
        _ ≤ S.w579066 2 * M := by
          gcongr
          exact w105981.trans (le_max_right     _ _)
  have hM2 : M ^ 2 < Θ := by
    have w195375 : S.w579066 β ^ 2 ≤ 1 := (w630171.trans_le w650868).le
    have w960517 : (S.w579066 β ^ 2) ^ 2 < Θ :=
      lt_of_le_of_lt (pow_le_of_le_one zero_le w195375 two_ne_zero) w630171
    rcases max_choice (S.w579066 β) (max (S.w579066 γ) (S.w579066 β ^ 2)) with h | h <;> rw [w357003, h]
    · exact w630171
    · rcases max_choice (S.w579066 γ) (S.w579066 β ^ 2) with h' | h' <;> rw [h']
      · exact w647467
      · exact w960517
  calc _ ≤ (S.w579066 2 * M) ^ 4 := pow_le_pow_left₀ zero_le hdiff 4
    _ = S.w579066 2 ^ 4 * M ^ 4 := mul_pow _ _ _
    _ < S.w579066 2 ^ 4 * Θ ^ 2 :=
        mul_lt_mul_of_pos_left (w041829 hM2) (pow_pos (zero_lt_iff.mpr w739633) 4)
    _ ≤ _ := w315725

theorem w948412 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : w553964 γ < w553964 γ') :
    γ < γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe]
  exact Multiplicative.toAdd_lt.mp (Prod.Lex.lt_iff.mpr (Or.inl hl))

theorem w786176 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : w875373 γ = w875373 γ')
    (hlt : γ < γ') : w553964 γ < w553964 γ' := by
  rcases lt_trichotomy (w553964 γ) (w553964 γ') with hl | hl | hl
  · exact hl
  · exact absurd (w214285 h h' hl ho) hlt.ne
  · exact absurd (w948412 h' h hl) (not_lt.mpr hlt.le)

theorem w022208 {F : Type} [Field F] (w : Valuation F Γ) {u : Fin 4 → F}
    (heq : ∑ i, u i = 0) (w254759 : w (u 0 + u 1) < w (u 1)) (h13 : w (u 1) ≤ w (u 3)) :
    w859662 w u = u ∧ w (u 3) = n746359 w u := by
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by
    rw [Fin.sum_univ_four] at heq
    linear_combination heq
  have w803544 : w (u 2 + u 3) = w (u 0 + u 1) := by rw [h23, Valuation.map_neg]
  have w754179 : ¬ w (u 1) < w (u 0) := by
    intro h
    have := w.map_add_eq_of_lt_left h
    rw [this] at w254759
    exact absurd (w254759.trans h) (lt_irrefl _)
  have h32 : ¬ w (u 3) < w (u 2) := by
    intro h
    have := w.map_add_eq_of_lt_left h
    rw [this] at w803544
    rw [w803544] at h
    exact absurd ((h.trans w254759).trans_le h13) (lt_irrefl _)
  have h2' : ¬ w (u 2) < w (u 3) := by
    intro h
    have := w.map_add_eq_of_lt_right h
    rw [this] at w803544
    rw [← w803544] at w254759
    exact absurd (w254759.trans_le h13) (lt_irrefl _)
  refine ⟨?_, ?_⟩
  · funext i
    simp [w859662, w754179, h32]
  · refine le_antisymm (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)) ?_
    refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact (not_lt.mp w754179).trans h13
    · exact h13
    · exact not_lt.mp h32
    · exact le_rfl

theorem w153380 {F : Type} [Field F] (w : Valuation F Γ) {u : Fin 4 → F}
    (heq : ∑ i, u i = 0) (h13 : w (u 1) = w (u 3)) (hlt : w (u 0 + u 1) < n746359 w u) :
    w (u 0 + u 1) < w (u 1) := by
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by
    rw [Fin.sum_univ_four] at heq
    linear_combination heq
  have w803544 : w (u 2 + u 3) = w (u 0 + u 1) := by rw [h23, Valuation.map_neg]
  have hle : w (u 1) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 1)
  rcases hle.lt_or_eq with h1 | h1
  · exfalso
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    change n746359 w u = w (u i) at hi
    fin_cases i
    · simp only [Fin.zero_eta] at hi
      rw [hi] at h1 hlt
      rw [w.map_add_eq_of_lt_left h1] at hlt
      exact lt_irrefl _ hlt
    · simp only [Fin.mk_one] at hi
      rw [hi] at h1
      exact lt_irrefl _ h1
    · simp only [Fin.reduceFinMk] at hi
      rw [hi, h13] at h1
      rw [hi, ← w803544, w.map_add_eq_of_lt_left h1] at hlt
      exact lt_irrefl _ hlt
    · simp only [Fin.reduceFinMk] at hi
      rw [hi, h13] at h1
      exact lt_irrefl _ h1
  · rw [h1]
    exact hlt

theorem w658995 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (S : v895175 2 K F D) {L Θ : Γ}
    (hN : w582286 u S L Θ) (w512847 : w526652 u S Θ) (hT : w749538 u S Θ) (hM : w492574 u S) :
    S.w579066 (2 * (u 1 * w793085 D S.δ0 u / lam D u)) ^ 4 ≤ w580876 D S.w579066 S.δ0 u ∧ ∀ d, S.w d (u 1 / u 3) < 1 →
    S.w d (2 * (u 1 * w793085 D (S.δ d) u / lam D u)) ^ 2 = S.w579066 (2 * (u 1 * w793085 D S.δ0 u / lam D u)) ^
      2 * S.w d (u 1 / u 3) := by
  have w376289 : S.w579066 2 ≠ 0 := by
    rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
    exact two_ne_zero
  have hx1 : S.w579066 (u 1 / u 3) = 1 := (w115243 hu S hN w512847 hT hM).1
  have w628253 : S.w579066 (u 3) ≠ 0 := (S.w579066.ne_zero_iff).mpr (hu.ne 3)
  have h13 : S.w579066 (u 1) = S.w579066 (u 3) := by
    rw [map_div₀] at hx1
    exact (div_eq_one_iff_eq w628253).mp hx1
  obtain ⟨-, w262220, w152520, -⟩ := hN.2.2.2.2.2.1
  have w254759 : S.w579066 (u 0 + u 1) < S.w579066 (u 1) := w153380 S.w579066 hu.eq h13 w262220
  obtain ⟨w896709, w143865⟩ := w022208 S.w579066 hu.eq w254759 h13.le
  rw [w896709] at w152520
  have w632629 := (w152520 w143865).2.2.2.2
  simp only [w254759, ↓reduceIte, hx1, mul_one] at w632629
  refine ⟨?_, ?_⟩
  · rw [map_mul, mul_pow, show S.w579066 (u 1 * w793085 D S.δ0 u / lam D u) ^ 4 =
      (S.w579066 (u 1 * w793085 D S.δ0 u / lam D u) ^ 2) ^ 2 by rw [← pow_mul], w632629]
    exact hT.1
  · intro d hd
    have w756929 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
    have hlg : w553964 (S.w579066 (u 0 + u 1)) < w553964 (S.w579066 (u 1)) :=
      w786176 ((S.w579066.ne_zero_iff).mpr w756929) ((S.w579066.ne_zero_iff).mpr (hu.ne 1))
        (by rw [S.w342915, S.w342915]) w254759
    have w649788 : S.w d (u 0 + u 1) < S.w d (u 1) := by
      apply w948412 ((S.w d).ne_zero_iff.mpr w756929) ((S.w d).ne_zero_iff.mpr (hu.ne 1))
      rw [S.size, S.size]
      exact hlg
    have w369804 : S.w d (u 3) ≠ 0 := ((S.w d).ne_zero_iff).mpr (hu.ne 3)
    have w935951 : S.w d (u 1) ≤ S.w d (u 3) := by
      rw [map_div₀] at hd
      have := (div_lt_one₀ (zero_lt_iff.mpr w369804)).mp hd
      exact this.le
    obtain ⟨-, -, w830699, -⟩ := hN.2.2.2.2.2.2 d
    obtain ⟨w284539, hnd⟩ := w022208 (S.w d) hu.eq w649788 w935951
    rw [w284539] at w830699
    have w485398 := (w830699 hnd).2.2.2.2
    simp only [w649788, ↓reduceIte] at w485398
    have w682118 : S.w d 2 = S.w579066 2 := by
      have w084101 : S.w d 2 ≠ 0 := by
        rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
        exact two_ne_zero
      refine w214285 w084101 w376289 (S.size d 2) ?_
      rw [S.w342915, ← map_ofNat (algebraMap K F) 2]
      exact S.const d 2
    rw [map_mul, map_mul, mul_pow, mul_pow, w485398, w632629, w682118]
    exact (mul_assoc _ _ _).symm

theorem w575824 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 p K F D) (g h : F) (hle : ∀ d, w875373 (S.w d h) ≤ 2 * w875373 (S.w d g)) :
    ∀ d, w875373 (S.w d h) = 2 * w875373 (S.w d g) := by
  intro d
  classical
  set T : Finset S.Dir := ((S.fin g).union (S.fin h)).toFinset with hT
  have hg : ∑ᶠ e, w875373 (S.w e g) = ∑ e ∈ T, w875373 (S.w e g) := by
    apply finsum_eq_sum_of_support_subset
    intro e he
    simp only [hT, Set.Finite.coe_toFinset]
    exact Or.inl he
  have hh : ∑ᶠ e, w875373 (S.w e h) = ∑ e ∈ T, w875373 (S.w e h) := by
    apply finsum_eq_sum_of_support_subset
    intro e he
    simp only [hT, Set.Finite.coe_toFinset]
    exact Or.inr he
  have hs : ∑ e ∈ T, (2 * w875373 (S.w e g) - w875373 (S.w e h)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hg, ← hh, S.sum g, S.sum h]
    simp
  have hnn : ∀ e, 0 ≤ 2 * w875373 (S.w e g) - w875373 (S.w e h) := fun e => by linarith [hle e]
  by_contra w713276
  have hmem : d ∈ T := by
    simp only [hT, Set.Finite.mem_toFinset, Set.mem_union]
    by_contra hc
    apply w713276
    simp only [not_or, Set.mem_ofPred_eq, not_not] at hc
    rw [hc.1, hc.2]
    simp
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hs d hmem
  omega

theorem w084855 {F : Type} [Field F] (w : Valuation F Γ) {C : Γ} {a b : F}
    (ha : w a ^ 2 < C) (hb : w b ^ 2 < C) : w (a + b) ^ 2 < C := by
  rcases le_total (w a) (w b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le ((w.map_add a b).trans (max_le h le_rfl)) 2) hb
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le ((w.map_add a b).trans (max_le le_rfl h)) 2) ha

theorem w072429 {F : Type} [Field F] (w : Valuation F Γ) {C : Γ} {a b : F}
    (ha : w a ^ 2 < C) (hb : w b ^ 2 < C) : w (a - b) ^ 2 < C := by
  rw [sub_eq_add_neg]
  exact w084855 w ha (by rwa [Valuation.map_neg])

theorem w979868 {F : Type} [Field F] (w : Valuation F Γ) {e : F} {c m Θ : Γ} (hc : c ≠ 0)
    (he : w e ≤ c * m) (hm : m ^ 2 < Θ) : w e ^ 2 < c ^ 2 * Θ := by
  calc w e ^ 2 ≤ (c * m) ^ 2 := pow_le_pow_left₀ zero_le he 2
    _ = c ^ 2 * m ^ 2 := mul_pow _ _ _
    _ < c ^ 2 * Θ := mul_lt_mul_of_pos_left hm (pow_pos (zero_lt_iff.mpr hc) 2)

theorem w903557 {a b Θ : Γ} (ha : a ^ 2 < Θ) (hb : b ^ 2 < Θ) : max a b ^ 2 < Θ := by
  rcases le_total a b with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem w988418 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : v090508 2 w δ) : δ 0 = 0 := by
  have h1 := h.add 0 0
  rw [add_zero, map_zero, max_self, mul_zero] at h1
  have h2 := (Valuation.zero_iff w).mp (le_antisymm h1 zero_le)
  linear_combination -h2

theorem w257985 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (h : v090508 2 w δ) (g : F) : w (δ (-g) + δ g) ≤ w 2 * w g := by
  have h1 := h.add g (-g)
  rw [add_neg_cancel, w988418 h, Valuation.map_neg, max_self, Nat.cast_ofNat] at h1
  have h2 : δ (-g) + δ g = -(0 - δ g - δ (-g)) := by ring
  rwa [h2, Valuation.map_neg]

theorem w952735 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x g h : F) :
    (δ (g + h) - δ x * D (g + h) / D x) - (δ g - δ x * D g / D x) - (δ h - δ x * D h / D x) =
      δ (g + h) - δ g - δ h := by
  rw [map_add]; ring

theorem w384096 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x g : F) :
    (δ (-g) - δ x * D (-g) / D x) + (δ g - δ x * D g / D x) = δ (-g) + δ g := by
  rw [map_neg]; ring

theorem w887176 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x g h : F) :
    (δ (g * h) - δ x * D (g * h) / D x) - g * (δ h - δ x * D h / D x) -
      h * (δ g - δ x * D g / D x) = δ (g * h) - g * δ h - h * δ g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

theorem w340555 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (S : v895175 2 K F D) {L Θ : Γ}
    (hN : w582286 u S L Θ) (w512847 : w526652 u S Θ) (hT : w749538 u S Θ) (hM : w492574 u S) :
    S.w579066 ((-(u 1 / u 3 * w281531 D S.δ0 u 0)) - (u 1 / u 3) * ((S.δ0 (D ((u 0 + u 1) / u 3) / lam D u) -
      S.δ0 (u 1 / u 3) * D (D ((u 0 + u 1) / u 3) / lam D u) / D (u 1 / u 3)) - (S.δ0 ((u 0 + u 1) /
      u 3) - S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3))) / ((u 1 / u 3) - ((u 0 + u
      1) / u 3))) ^ 4 < w580876 D S.w579066 S.δ0 u := by
  obtain ⟨hx1, -, -⟩ := w115243 hu S hN w512847 hT hM
  obtain ⟨hb, htA, hβ, -⟩ := w156054 hu S hN w512847 hT hM
  have hTop := hT.1
  obtain ⟨-, -, w423507, -, w155282, w313416, -⟩ := hN
  obtain ⟨-, hlt, w177808, -⟩ := w313416
  have w713276 := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have w466624 : S.w579066 (u 3) ≠ 0 := (S.w579066.ne_zero_iff).mpr (w713276 3)
  have w628280 : S.w579066 (u 1) = S.w579066 (u 3) := by
    have h := hx1; rwa [map_div₀, div_eq_one_iff_eq w466624] at h
  have hle : ∀ i, S.w579066 (u i) ≤ n746359 S.w579066 u := fun i =>
    Finset.le_sup (f := fun i => S.w579066 (u i)) (Finset.mem_univ i)
  have hM1 : S.w579066 (u 1) = n746359 S.w579066 u := by
    refine le_antisymm (hle 1) (not_lt.mp fun h => ?_)
    have h3 : S.w579066 (u 3) < n746359 S.w579066 u := by rw [← w628280]; exact h
    have h23 : S.w579066 (u 2 + u 3) < n746359 S.w579066 u := by
      have e : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
      rw [e, Valuation.map_neg]; exact hlt
    have h0 : S.w579066 (u 0) < n746359 S.w579066 u := by
      have e : u 0 = (u 0 + u 1) - u 1 := by ring
      rw [e]; exact S.w579066.map_sub_lt hlt h
    have h2 : S.w579066 (u 2) < n746359 S.w579066 u := by
      have e : u 2 = (u 2 + u 3) - u 3 := by ring
      rw [e]; exact S.w579066.map_sub_lt h23 h3
    have key : ∀ j, S.w579066 (u j) < n746359 S.w579066 u := by
      intro j; fin_cases j
      exacts [h0, h, h2, h3]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w579066 (u i))
    exact (key i).ne hi.symm
  have w650860 : S.w579066 (u 3) = n746359 S.w579066 u := w628280.symm.trans hM1
  have w242314 : S.w579066 (u 0 + u 1) < S.w579066 (u 1) := hlt.trans_eq hM1.symm
  have w066416 : w859662 S.w579066 u = u := by
    have n1 : ¬ S.w579066 (u 1) < S.w579066 (u 0) := not_lt.mpr ((hle 0).trans hM1.ge)
    have w570428 : ¬ S.w579066 (u 3) < S.w579066 (u 2) := not_lt.mpr ((hle 2).trans w650860.ge)
    unfold w859662; simp only [n1, w570428, ↓reduceIte]; rfl
  rw [w066416] at w177808
  have w513829 := (w177808 w650860).2.2.2.2
  simp only [w242314, ↓reduceIte] at w513829
  rw [hx1, mul_one] at w513829
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero (w713276 1) (w713276 3)
  have w055743 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have w183632 := w713276 0
  have hne1 := w713276 1
  have w350953 := w713276 3
  have w252782 : D (u 1 / u 3) ≠ 0 := by
    intro h0
    have hl : lam D u = 0 := by simp only [lam, v407895, h0, zero_div]
    rw [hl, div_zero, map_zero, zero_pow two_ne_zero] at w513829
    exact w423507 w513829.symm
  have w279899 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (map_ne_zero _).mpr two_ne_zero
  have w009678 : S.w579066 2 ≠ 0 := (S.w579066.ne_zero_iff).mpr w279899
  have w701954 : S.w579066 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have w285842 : u 1 * w793085 D S.δ0 u / lam D u = -(S.δ0 ((u 0 + u 1) / u 3) -
      S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3)) / 2 := by
    simp only [w793085, w403562, symbol, lam, v407895]
    field_simp
    ring
  have w225140 : S.w579066 (S.δ0 ((u 0 + u 1) / u 3) -
      S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3)) ^ 2 = S.w579066 2 ^ 2 * Θ := by
    rw [w285842, map_div₀, Valuation.map_neg, div_pow, div_eq_iff (pow_ne_zero 2 w009678)] at w513829
    rw [w513829, mul_comm]
  have w668350 : w563421 D u * ((u 0 + u 1) / u 3 - u 1 / u 3) =
      D ((u 0 + u 1) / u 3) / lam D u - (u 0 + u 1) / u 3 := by
    have hy : u 0 / u 1 * (u 1 / u 3) = (u 0 + u 1) / u 3 - u 1 / u 3 := by
      field_simp; ring
    have w215061 := congrArg D hy
    rw [Derivation.leibniz, map_sub, smul_eq_mul, smul_eq_mul] at w215061
    have hY : D (u 0 / u 1) = (D ((u 0 + u 1) / u 3) - D (u 1 / u 3) -
        u 0 / u 1 * D (u 1 / u 3)) / (u 1 / u 3) := by
      rw [eq_div_iff hx0]; linear_combination w215061
    simp only [w563421, lam, v407895]
    rw [hY]
    field_simp
    ring
  have hyc : w281531 D S.δ0 u 0 = S.δ0 (w563421 D u) - S.δ0 (u 1 / u 3) * D (w563421 D u) / D (u 1 / u 3) := by
    simp only [w281531, zero_mul, add_zero]
    rw [show lam D u = D (u 1 / u 3) / (u 1 / u 3) from rfl]
    field_simp
  rw [hyc]
  have w650868 : Θ < 1 := w155282
  have w896916 : ∀ γ : Γ, γ ^ 2 < Θ → γ < 1 := fun γ h =>
    lt_of_pow_lt_pow_left₀ 2 zero_le (by rw [one_pow]; exact h.trans w650868)
  set x := u 1 / u 3 with hxd
  set b := (u 0 + u 1) / u 3 with w700477
  set t := w563421 D u with htd
  set β := D b / lam D u with w675720
  obtain ⟨N, hN⟩ : ∃ N : F → F, N = fun h => S.δ0 h - S.δ0 x * D h / D x := ⟨_, rfl⟩
  have w240417 : ∀ h, S.δ0 h - S.δ0 x * D h / D x = N h := fun h => by rw [hN]
  rw [w240417 t, w240417 β, w240417 b]
  rw [w240417 b] at w225140
  have hb1 : S.w579066 b < 1 := w896916 _ hb
  have w197785 : S.w579066 (x - b) = 1 := by rw [S.w579066.map_sub_eq_of_lt_left (hb1.trans_eq hx1.symm), hx1]
  have w606157 : S.w579066 (b - x) = 1 := by rw [S.w579066.map_sub_swap, w197785]
  have w881113 : x - b ≠ 0 := (S.w579066.ne_zero_iff).mp (by rw [w197785]; exact one_ne_zero)
  have w193222 : S.w579066 (-x) = 1 := by rw [Valuation.map_neg, hx1]
  have w374197 : N x = 0 := by rw [hN]; simp only; rw [mul_div_assoc, div_self w252782, mul_one, sub_self]
  have w081924 : ∀ g h, S.w579066 (S.δ0 (g + h) - S.δ0 g - S.δ0 h) ≤ S.w579066 2 * max (S.w579066 g) (S.w579066 h) :=
    fun g h => by have := S.w121116.add g h; rwa [Nat.cast_ofNat] at this
  have hmul : ∀ g h, S.w579066 (S.δ0 (g * h) - g * S.δ0 h - h * S.δ0 g) ≤
      S.w579066 2 * (S.w579066 g * S.w579066 h) :=
    fun g h => by have := S.w121116.mul g h; rwa [Nat.cast_ofNat] at this
  have hneg := w257985 S.w121116
  have w926895 : S.w579066 (N (t * (b - x)) - t * N (b - x) - (b - x) * N t) ^ 2 < S.w579066 2 ^ 2 * Θ := by
    have e : N (t * (b - x)) - t * N (b - x) - (b - x) * N t =
        S.δ0 (t * (b - x)) - t * S.δ0 (b - x) - (b - x) * S.δ0 t := by
      rw [hN]; exact w887176 D S.δ0 x t (b - x)
    rw [e]
    refine w979868 S.w579066 w009678 ?_ htA
    have := hmul t (b - x); rwa [w606157, mul_one] at this
  have E2 : S.w579066 (N (β + -b) - N β - N (-b)) ^ 2 < S.w579066 2 ^ 2 * Θ := by
    have e : N (β + -b) - N β - N (-b) = S.δ0 (β + -b) - S.δ0 β - S.δ0 (-b) := by
      rw [hN]; exact w952735 D S.δ0 x β (-b)
    rw [e]
    refine w979868 S.w579066 w009678 (w081924 β (-b)) (w903557 hβ ?_)
    rwa [Valuation.map_neg]
  have w209888 : S.w579066 (N (-b) + N b) ^ 2 < S.w579066 2 ^ 2 * Θ := by
    have e : N (-b) + N b = S.δ0 (-b) + S.δ0 b := by
      rw [hN]; exact w384096 D S.δ0 x b
    rw [e]
    exact w979868 S.w579066 w009678 (hneg b) hb
  have w608183 : S.w579066 (t * (N (b + -x) - N b - N (-x))) ^ 2 < S.w579066 2 ^ 2 * Θ := by
    have e : N (b + -x) - N b - N (-x) = S.δ0 (b + -x) - S.δ0 b - S.δ0 (-x) := by
      rw [hN]; exact w952735 D S.δ0 x b (-x)
    rw [e]
    refine w979868 S.w579066 w009678 ?_ htA
    have h1 := w081924 b (-x)
    rw [w193222, max_eq_right hb1.le, mul_one] at h1
    rw [map_mul, mul_comm (S.w579066 2)]
    exact mul_le_mul' le_rfl h1
  have w248003 : S.w579066 (t * (N (-x) + N x)) ^ 2 < S.w579066 2 ^ 2 * Θ := by
    have e : N (-x) + N x = S.δ0 (-x) + S.δ0 x := by
      rw [hN]; exact w384096 D S.δ0 x x
    rw [e]
    refine w979868 S.w579066 w009678 ?_ htA
    have h1 := hneg x
    rw [hx1, mul_one] at h1
    rw [map_mul, mul_comm (S.w579066 2)]
    exact mul_le_mul' le_rfl h1
  have E6 : S.w579066 (t * N b) ^ 2 < S.w579066 2 ^ 2 * Θ := by
    rw [map_mul, mul_pow, w225140]
    refine mul_lt_of_lt_one_left ?_ (htA.trans w650868)
    exact zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero 2 w009678) w423507)
  have h1 : N (t * (b - x)) = N (β + -b) := by rw [w668350, sub_eq_add_neg]
  have h2 : N (b - x) = N (b + -x) := by rw [sub_eq_add_neg]
  have w842482 : (b - x) * N t - (N β - N b) =
      (N (β + -b) - N β - N (-b)) + (N (-b) + N b) - t * N b - t * (N (-x) + N x) -
        t * (N (b + -x) - N b - N (-x)) - (N (t * (b - x)) - t * N (b - x) - (b - x) * N t) := by
    linear_combination h1 - t * h2 + t * w374197
  have hR : S.w579066 ((b - x) * N t - (N β - N b)) ^ 2 < S.w579066 2 ^ 2 * Θ := by
    rw [w842482]
    exact w072429 _ (w072429 _ (w072429 _ (w072429 _
      (w084855 _ E2 w209888) E6) w248003) w608183) w926895
  have hgoal : -(x * N t) - x * (N β - N b) / (x - b) =
      x / (x - b) * ((b - x) * N t - (N β - N b)) := by
    field_simp; ring
  rw [hgoal, map_mul, map_div₀, hx1, w197785, div_one, one_mul]
  calc S.w579066 ((b - x) * N t - (N β - N b)) ^ 4
        = (S.w579066 ((b - x) * N t - (N β - N b)) ^ 2) ^ 2 := by rw [← pow_mul]
    _ < (S.w579066 2 ^ 2 * Θ) ^ 2 := pow_lt_pow_left₀ hR zero_le two_ne_zero
    _ = S.w579066 2 ^ 4 * Θ ^ 2 := by rw [mul_pow, ← pow_mul]
    _ ≤ w580876 D S.w579066 S.δ0 u := hTop

theorem w847044 {F : Type} [Field F] (w : Valuation F Γ) {a c : F} {T : Γ}
    (ha : w a ^ 2 < T) (hc : w c ^ 2 < T) : w (a + c) ^ 2 < T := by
  refine lt_of_le_of_lt (pow_le_pow_left₀ zero_le (w.map_add a c) 2) ?_
  rcases max_choice (w a) (w c) with h | h <;> rw [h] <;> assumption

theorem w365586 {F : Type} [Field F] (w : Valuation F Γ) {a : F} {e s Θ : Γ}
    (he : e ≠ 0) (ha : w a ≤ e * s) (hs : s ^ 2 < Θ) : w a ^ 2 < e ^ 2 * Θ := by
  calc w a ^ 2 ≤ (e * s) ^ 2 := pow_le_pow_left₀ zero_le ha 2
    _ = e ^ 2 * s ^ 2 := mul_pow e s 2
    _ < e ^ 2 * Θ := mul_lt_mul_of_pos_left hs (zero_lt_iff.mpr (pow_ne_zero 2 he))

theorem w695460 {F : Type} [Field F] (w : Valuation F Γ) {A B C : F} {e : Γ}
    (h : w (A - B - C) ≤ e) (hA : w A ≤ e) (hB : w B ≤ e) : w C ≤ e := by
  have : C = A - B - (A - B - C) := by ring
  rw [this]
  exact w.map_sub_le (w.map_sub_le hA hB) h

theorem w870447 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : v090508 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
  exact (Valuation.zero_iff w).mp (le_antisymm h zero_le)

theorem w641772 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : v090508 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [one_mul]; ring
  rw [e, Valuation.map_neg, map_one, mul_one, mul_one] at h
  simpa using h

theorem w861239 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hap : v090508 2 w δ) (x : F) (N : F → F)
    (hN : ∀ a, N a = δ a - δ x * D a / D x) (a c : F) :
    w (N (a * c) - a * N c - c * N a) ≤ w 2 * (w a * w c) := by
  have e : N (a * c) - a * N c - c * N a = δ (a * c) - a * δ c - c * δ a := by
    simp only [hN, Derivation.leibniz, smul_eq_mul]; ring
  rw [e]
  simpa using hap.mul a c

theorem w888062 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hap : v090508 2 w δ) (x : F) (N : F → F)
    (hN : ∀ a, N a = δ a - δ x * D a / D x) (a c : F) :
    w (N (a + c) - N a - N c) ≤ w 2 * max (w a) (w c) := by
  have e : N (a + c) - N a - N c = δ (a + c) - δ a - δ c := by
    simp only [hN, map_add]; ring
  rw [e]
  simpa using hap.add a c

theorem w005621 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x b : F) (hx : x ≠ 0) (w252782 : D x ≠ 0) (hb : 1 + b ≠ 0) :
    v407895 D (-(1 + b)) / v407895 D x⁻¹ = -(D b / v407895 D x) / (1 + b) := by
  have hb' : -(1 + b) ≠ 0 := neg_ne_zero.mpr hb
  simp only [v407895, map_neg, map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv,
    smul_eq_mul]
  field_simp

theorem w213741 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x t j : F) (hx : x ≠ 0) (w252782 : D x ≠ 0) :
    δ t - δ x⁻¹ / x⁻¹ * D t / v407895 D x⁻¹ + 0 * t * 2 * j =
      (δ t - δ x * D t / D x) + (δ x / x + x * δ x⁻¹) * (D t / v407895 D x) := by
  simp only [v407895, Derivation.leibniz_inv, smul_eq_mul, zero_mul, add_zero]
  field_simp
  ring

theorem w354833 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (β h l : F) (hh : h ≠ 0) (hl : l ≠ 0) (hD : D h = β * l) :
    D (-β / h) / l = -(D β / l) / h + β ^ 2 / h ^ 2 := by
  rw [Derivation.leibniz_div, map_neg, hD]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem w958383 {F : Type} [Field F] (w : Valuation F Γ) {T : Γ}
    (w408590 nb w596741 w902915 n1 w107317 w144969 h E dt : F) (hh : h ≠ 0) (hw : w h = 1)
    (h1 : w (w596741 - w144969 * w902915 - h * w408590) ^ 2 < T) (h2 : w (nb + w596741) ^ 2 < T)
    (h3 : w (w144969 * (w902915 - n1 - w107317)) ^ 2 < T) (h4 : w (w144969 * n1) ^ 2 < T)
    (h5 : w (w144969 * w107317) ^ 2 < T) (w911673 : w (E * dt) ^ 2 < T) :
    w (w408590 + E * dt + nb / h) ^ 2 < T := by
  have e : w408590 + E * dt + nb / h = -(w596741 - w144969 * w902915 - h * w408590) / h + (nb + w596741) / h +
      -(w144969 * (w902915 - n1 - w107317)) / h + -(w144969 * n1) / h + -(w144969 * w107317) / h + E * dt := by
    field_simp
    ring
  have hd : ∀ a : F, w (-a / h) = w a := fun a => by
    rw [Valuation.map_div, Valuation.map_neg, hw, div_one]
  have hd' : ∀ a : F, w (a / h) = w a := fun a => by
    rw [Valuation.map_div, hw, div_one]
  rw [e]
  refine w847044 w (w847044 w (w847044 w
    (w847044 w (w847044 w ?_ ?_) ?_) ?_) ?_) w911673
  · rwa [hd]
  · rwa [hd']
  · rwa [hd]
  · rwa [hd]
  · rwa [hd]

theorem w329187 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (S : v895175 2 K F D) {L Θ : Γ}
    (hN : w582286 u S L Θ) (w512847 : w526652 u S Θ) (hT : w749538 u S Θ) (hM : w492574 u S) :
    S.w579066 ((w281531 D S.δ0 (w023256 u) 0) + (S.δ0 (D ((u 0 + u 1) / u 3) / lam D u) - S.δ0 (u 1 / u 3) * D
      (D ((u 0 + u 1) / u 3) / lam D u) / D (u 1 / u 3)) / (1 + ((u 0 + u 1) / u 3))) ^ 4 < w580876 D
      S.w579066 S.δ0 u := by
  obtain ⟨hx1, -, -⟩ := w115243 hu S hN w512847 hT hM
  obtain ⟨hb2, -, w117257, w361702⟩ := w156054 hu S hN w512847 hT hM
  have w315725 := hT.1
  obtain ⟨w262360, -, w423507, -, w155282, w313416, -⟩ := hN
  have ap := S.w121116
  have w387345 : S.w579066 2 < 1 := by simpa using S.small
  have w919761 : S.w579066 2 ≠ 0 := by
    rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
    exact two_ne_zero
  have w650868 : Θ ≤ 1 := w155282.le
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h3 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have w466624 : S.w579066 (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr h3
  have hw1 : S.w579066 (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr h1
  have hb1 : S.w579066 ((u 0 + u 1) / u 3) < 1 := by
    by_contra hc
    push Not at hc
    exact absurd (lt_of_lt_of_le hb2 w650868) (not_lt.mpr (one_le_pow₀ hc))
  have w508232 : S.w579066 (u 1) = S.w579066 (u 3) := by
    have e := hx1
    rw [Valuation.map_div, div_eq_one_iff_eq w466624] at e
    exact e
  have w377671 : S.w579066 (u 0 + u 1) < S.w579066 (u 3) := by
    have e : u 0 + u 1 = (u 0 + u 1) / u 3 * u 3 := (div_mul_cancel₀ _ h3).symm
    rw [e, Valuation.map_mul]
    calc _ < 1 * S.w579066 (u 3) := mul_lt_mul_of_pos_right hb1 (zero_lt_iff.mpr w466624)
      _ = _ := one_mul _
  have hw0 : S.w579066 (u 0) = S.w579066 (u 1) := by
    have e : u 0 = -u 1 + (u 0 + u 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, w508232]; exact w377671),
      Valuation.map_neg]
  have w503105 : S.w579066 (u 2) = S.w579066 (u 3) := by
    have e : u 2 = -u 3 + -(u 0 + u 1) := by linear_combination hsum
    rw [e, Valuation.map_add_eq_of_lt_left _
      (by rw [Valuation.map_neg, Valuation.map_neg]; exact w377671), Valuation.map_neg]
  have hnA : n746359 S.w579066 u = S.w579066 (u 3) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · exact (hw0.trans w508232).le
      · exact w508232.le
      · exact w503105.le
      · exact le_rfl
    · exact Finset.le_sup (f := fun i => S.w579066 (u i)) (Finset.mem_univ 3)
  have w066416 : w859662 S.w579066 u = u := by
    have c1 : ¬ S.w579066 (u 1) < S.w579066 (u 0) := by rw [hw0]; exact lt_irrefl _
    have c2 : ¬ S.w579066 (u 3) < S.w579066 (u 2) := by rw [w503105]; exact lt_irrefl _
    simp only [w859662, if_neg c1, if_neg c2, Equiv.Perm.coe_one, Function.comp_id]
  obtain ⟨hL, -, w177808, -⟩ := w313416
  rw [w066416] at hL w177808
  have w605702 : lam D u ≠ 0 := fun h => w262360 (by rw [← hL, h, map_zero])
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero h1 h3
  have w252782 : D (u 1 / u 3) ≠ 0 := fun h => w605702 (by simp only [lam, v407895, h, zero_div])
  have h4 := (w177808 (by rw [hnA])).2.2.2.1
  have w732843 : S.w579066 (u 0 / u 1) = 1 := by rw [Valuation.map_div, hw0, div_self hw1]
  rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, w732843, one_pow, one_mul,
    max_eq_right (pow_le_one₀ zero_le w387345.le)] at h4
  have w257781 : S.w579066 (w721339 D S.δ0 u) ≤ 1 := by
    by_contra hc
    push Not at hc
    exact absurd h4 (not_le.mpr (one_lt_pow₀ hc (by norm_num)))
  obtain ⟨N, hN⟩ : ∃ N : F → F, ∀ a, N a = S.δ0 a - S.δ0 (u 1 / u 3) * D a / D (u 1 / u 3) :=
    ⟨_, fun a => rfl⟩
  have w739633 : (2 : F) ≠ 0 := fun h => w919761 (by rw [h, map_zero])
  have hg0 : u 0 / u 1 ≠ 0 := div_ne_zero h0 h1
  have w762611 : N (u 0 / u 1) = 2 * (u 0 / u 1) * w721339 D S.δ0 u := by
    rw [hN]
    simp only [w721339, w403562, symbol, lam, v407895]
    field_simp
  have w308586 : S.w579066 (N (u 0 / u 1)) ≤ S.w579066 2 := by
    rw [w762611, Valuation.map_mul, Valuation.map_mul, w732843, mul_one]
    exact mul_le_of_le_one_right' w257781
  have hN1 : N 1 = S.δ0 1 := by rw [hN, Derivation.map_one_eq_zero]; simp
  have w181183 : S.w579066 (N 1) ≤ S.w579066 2 := hN1 ▸ w641772 ap
  have w595136 : N 0 = 0 := by rw [hN, w870447 ap, map_zero]; simp
  have w374197 : N (u 1 / u 3) = 0 := by rw [hN, mul_div_assoc, div_self w252782, mul_one, sub_self]
  have hX : u 1 / u 3 * (u 3 / u 1) = 1 := by field_simp
  have w167091 : S.w579066 (u 3 / u 1) = 1 := by rw [Valuation.map_div, w508232, div_self w466624]
  have w128033 : S.w579066 (N (u 3 / u 1)) ≤ S.w579066 2 := by
    have hm := w861239 D ap (u 1 / u 3) N hN (u 1 / u 3) (u 3 / u 1)
    rw [hX, w374197, mul_zero, sub_zero, hx1, w167091, mul_one, mul_one] at hm
    have e : u 1 / u 3 * N (u 3 / u 1) = N 1 - (N 1 - u 1 / u 3 * N (u 3 / u 1)) := by ring
    have := S.w579066.map_sub_le w181183 hm
    rw [← e, Valuation.map_mul, hx1, one_mul] at this
    exact this
  have hI0 : u 0 / u 1 + 1 = (u 0 + u 1) / u 3 * (u 3 / u 1) := by field_simp
  have w019906 : S.w579066 (N ((u 0 + u 1) / u 3 * (u 3 / u 1))) ≤ S.w579066 2 := by
    have ha := w888062 D ap (u 1 / u 3) N hN (u 0 / u 1) 1
    rw [w732843, map_one, max_self, mul_one, hI0] at ha
    have e : N ((u 0 + u 1) / u 3 * (u 3 / u 1)) = (N ((u 0 + u 1) / u 3 * (u 3 / u 1)) -
        N (u 0 / u 1) - N 1) + N (u 0 / u 1) + N 1 := by ring
    rw [e]
    exact S.w579066.map_add_le (S.w579066.map_add_le ha w308586) w181183
  have w658139 : S.w579066 (N ((u 0 + u 1) / u 3)) ≤ S.w579066 2 := by
    have hm := w861239 D ap (u 1 / u 3) N hN ((u 0 + u 1) / u 3) (u 3 / u 1)
    rw [w167091, mul_one] at hm
    have hB : S.w579066 ((u 0 + u 1) / u 3 * N (u 3 / u 1)) ≤ S.w579066 2 := by
      rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left' hb1.le).trans w128033
    have := w695460 S.w579066 (hm.trans (mul_le_of_le_one_right' hb1.le)) w019906 hB
    rwa [Valuation.map_mul, w167091, one_mul] at this
  have w235128 : u 3 / u 1 = (u 1 / u 3)⁻¹ := (inv_div _ _).symm
  have w291673 : S.w579066 (1 + (u 0 + u 1) / u 3) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have w055743 : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    intro h
    rw [h, map_zero] at w291673
    exact zero_ne_one w291673
  have w298944 : u 2 / u 3 = -(1 + (u 0 + u 1) / u 3) := by
    rw [show u 2 = -(u 0 + u 1 + u 3) by linear_combination hsum]
    field_simp
    ring
  have w371273 : w563421 D (w023256 u) = -(D ((u 0 + u 1) / u 3) / lam D u) / (1 + (u 0 + u 1) / u 3) := by
    have := w005621 D (u 1 / u 3) ((u 0 + u 1) / u 3) hx0 w252782 w055743
    rw [← w298944, ← w235128] at this
    exact this
  have hg : w281531 D S.δ0 (w023256 u) 0 = N (w563421 D (w023256 u)) +
      (S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) *
        (D (w563421 D (w023256 u)) / lam D u) := by
    have := w213741 D S.δ0 (u 1 / u 3) (w563421 D (w023256 u)) (w721339 D S.δ0 (w023256 u)) hx0 w252782
    rw [← w235128, ← hN] at this
    exact this
  have hE : S.w579066 (S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) ≤ S.w579066 2 := by
    have hm := ap.mul (u 1 / u 3) (u 3 / u 1)
    rw [hX, hx1, w167091, mul_one, mul_one] at hm
    have e : S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1) = S.δ0 1 -
        (S.δ0 1 - u 1 / u 3 * S.δ0 (u 3 / u 1) - u 3 / u 1 * S.δ0 (u 1 / u 3)) := by
      rw [w235128]
      field_simp
      ring
    rw [e]
    exact S.w579066.map_sub_le (w641772 ap) (by simpa using hm)
  rw [← hN, hg, w371273]
  set b := (u 0 + u 1) / u 3 with w700477
  set β := D b / lam D u with w675720
  set h := 1 + b with w061861
  have w869157 : S.w579066 (-β / h) = S.w579066 β := by rw [Valuation.map_div, Valuation.map_neg, w291673, div_one]
  have w402878 : -β / h * h = -β := div_mul_cancel₀ _ w055743
  have hdt := w354833 D β h (lam D u) w055743 w605702
    (by rw [w061861, map_add, Derivation.map_one_eq_zero, zero_add, w675720, div_mul_cancel₀ _ w605702])
  have w195375 : S.w579066 β ^ 2 ≤ 1 := w117257.le.trans w650868
  have w450765 : S.w579066 (D (-β / h) / lam D u) ^ 2 < Θ := by
    rw [hdt]
    refine w847044 S.w579066 ?_ ?_
    · rwa [Valuation.map_div, Valuation.map_neg, w291673, div_one]
    · rw [Valuation.map_div, Valuation.map_pow, Valuation.map_pow, w291673, one_pow, div_one]
      exact lt_of_le_of_lt (by rw [sq (S.w579066 β ^ 2)]; exact mul_le_of_le_one_right' w195375) w117257
  have w456038 : S.w579066 (N (-β) - -β / h * N h - h * N (-β / h)) ^ 2 < S.w579066 2 ^ 2 * Θ := by
    have hm := w861239 D ap (u 1 / u 3) N hN (-β / h) h
    rw [w402878, w869157, w291673, mul_one] at hm
    exact w365586 S.w579066 w919761 hm w117257
  have w475049 : S.w579066 (N β + N (-β)) ^ 2 < S.w579066 2 ^ 2 * Θ := by
    have ha := w888062 D ap (u 1 / u 3) N hN β (-β)
    rw [add_neg_cancel, w595136, Valuation.map_neg, max_self] at ha
    have e : N β + N (-β) = -(0 - N β - N (-β)) := by ring
    rw [e, Valuation.map_neg]
    exact w365586 S.w579066 w919761 ha w117257
  have w303567 : S.w579066 (-β / h * (N h - N 1 - N b)) ^ 2 < S.w579066 2 ^ 2 * Θ := by
    have ha := w888062 D ap (u 1 / u 3) N hN 1 b
    rw [map_one, max_eq_left hb1.le, mul_one] at ha
    refine w365586 S.w579066 w919761 ?_ w117257
    rw [Valuation.map_mul, w869157, mul_comm]
    exact mul_le_mul_of_nonneg_right ha zero_le
  have w824431 : S.w579066 (-β / h * N 1) ^ 2 < S.w579066 2 ^ 2 * Θ := by
    refine w365586 S.w579066 w919761 ?_ w117257
    rw [Valuation.map_mul, w869157, mul_comm]
    exact mul_le_mul_of_nonneg_right w181183 zero_le
  have w353047 : S.w579066 (-β / h * N b) ^ 2 < S.w579066 2 ^ 2 * Θ := by
    refine w365586 S.w579066 w919761 ?_ w117257
    rw [Valuation.map_mul, w869157, mul_comm]
    exact mul_le_mul_of_nonneg_right w658139 zero_le
  have w629055 : S.w579066 ((S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) *
      (D (-β / h) / lam D u)) ^ 2 < S.w579066 2 ^ 2 * Θ := by
    refine w365586 S.w579066 w919761 ?_ w450765
    rw [Valuation.map_mul]
    exact mul_le_mul_of_nonneg_right hE zero_le
  have key := w958383 S.w579066 (N (-β / h)) (N β) (N (-β)) (N h) (N 1) (N b) (-β / h) h
    (S.δ0 (u 1 / u 3) / (u 1 / u 3) + u 1 / u 3 * S.δ0 (u 3 / u 1)) (D (-β / h) / lam D u)
    w055743 w291673 w456038 w475049 w303567 w824431 w353047 w629055
  refine lt_of_lt_of_le ?_ w315725
  have w033666 : ∀ a : Γ, a ^ 4 = (a ^ 2) ^ 2 := fun a => by rw [← pow_mul]
  rw [w033666, w033666, ← mul_pow]
  exact pow_lt_pow_left₀ key zero_le two_ne_zero

theorem w354977 {F : Type} [Field F] (u0 u1 w991243 w503473 w375397 w218667 w381785 : F) (h1 : u1 ≠ 0)
    (h3 : w991243 ≠ 0) (hs : u0 + u1 ≠ 0) (hD : w218667 ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * (u1 * ((u0 + u1) * ((w503473 * w381785 - w375397 * w218667) / (u1 / w991243 * ((u0 + u1) / w991243)) / 2) / (u1 * w991243))
      / (w218667 / (u1 / w991243))) = -(w375397 - w503473 * w381785 / w218667) := by
  field_simp
  ring

theorem w788090 {F : Type} [Field F] (w : Valuation F Γ) (a c : F) (Y : Γ)
    (ha : w a ^ 4 ≤ Y) (hc : w c ^ 4 ≤ Y) : w (a + c) ^ 4 ≤ Y := by
  rcases le_total (w a) (w c) with h | h
  · exact (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le h le_rfl)) 4).trans hc
  · exact (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le le_rfl h)) 4).trans ha

theorem w955286 {F : Type} [Field F] (w : Valuation F Γ) (a c : F) (Y : Γ)
    (ha : w a ^ 4 < Y) (hc : w c ^ 4 < Y) : w (a + c) ^ 4 < Y := by
  rcases le_total (w a) (w c) with h | h
  · exact lt_of_le_of_lt
      (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le h le_rfl)) 4) hc
  · exact lt_of_le_of_lt
      (pow_le_pow_left₀ zero_le ((w.map_add a c).trans (max_le le_rfl h)) 4) ha

theorem w703086 {F : Type} [Field F] (w : Valuation F Γ) (x b w219439 w616651 f g J : F) (Y : Γ)
    (hY : Y ≠ 0) (hx : w x = 1) (hb : w b < 1) (w513829 : J = -w219439) (hf : w f ^ 4 ≤ Y)
    (hJY : w J ^ 4 ≤ Y) (hG : w (f - x * (w616651 - w219439) / (x - b)) ^ 4 < Y)
    (hH : w (g + w616651 / (1 + b)) ^ 4 < Y) : w (f + g - J) ^ 4 < Y := by
  have hxb : w (x - b) = 1 := by rw [w.map_sub_eq_of_lt_left (by rw [hx]; exact hb), hx]
  have h1b : w (1 + b) = 1 := by
    rw [w.map_add_eq_of_lt_left (by rw [w.map_one]; exact hb), w.map_one]
  have w881113 : x - b ≠ 0 := by
    intro h
    rw [h, w.map_zero] at hxb
    exact zero_ne_one hxb
  have w629270 : 1 + b ≠ 0 := by
    intro h
    rw [h, w.map_zero] at h1b
    exact zero_ne_one h1b
  have hE : w (w616651 - w219439) = w (x * (w616651 - w219439) / (x - b)) := by
    rw [map_div₀, map_mul, hx, hxb, one_mul, div_one]
  have w370334 : w (w616651 - w219439) ^ 4 ≤ Y := by
    rw [hE]
    have : x * (w616651 - w219439) / (x - b) = f + -(f - x * (w616651 - w219439) / (x - b)) := by ring
    rw [this]
    exact w788090 w _ _ Y hf (by rw [w.map_neg]; exact hG.le)
  have w285842 : w w219439 ^ 4 ≤ Y := by
    rw [w513829, w.map_neg] at hJY
    exact hJY
  have w205049 : w w616651 ^ 4 ≤ Y := by
    have : w616651 = (w616651 - w219439) + w219439 := by ring
    rw [this]
    exact w788090 w _ _ Y w370334 w285842
  have w604278 : w b ^ 4 < 1 := pow_lt_one₀ zero_le hb (by norm_num)
  have w853981 : 0 < Y := zero_lt_iff.mpr hY
  have w740289 : ∀ m : F, w m ^ 4 ≤ Y → (w b * w m) ^ 4 < Y := fun m hm => by
    rw [mul_pow]
    calc w b ^ 4 * w m ^ 4 ≤ w b ^ 4 * Y := mul_le_mul_right hm _
      _ < Y := mul_lt_of_lt_one_left w853981 w604278
  have hR : w (b * (w616651 - w219439) / (x - b) + w616651 * b / (1 + b)) ^ 4 < Y := by
    apply w955286
    · rw [map_div₀, map_mul, hxb, div_one]
      exact w740289 _ w370334
    · rw [map_div₀, map_mul, h1b, div_one, mul_comm]
      exact w740289 _ w205049
  have key : f + g - J = (f - x * (w616651 - w219439) / (x - b)) + (g + w616651 / (1 + b)) +
      (b * (w616651 - w219439) / (x - b) + w616651 * b / (1 + b)) := by
    rw [w513829]
    field_simp
    ring
  rw [key]
  exact w955286 w _ _ Y (w955286 w _ _ Y hG hH) hR

theorem w733193 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (S : v895175 2 K F D) {L Θ : Γ}
    (hN : w582286 u S L Θ) (w512847 : w526652 u S Θ) (hT : w749538 u S Θ) (hM : w492574 u S) :
    S.w579066 ((-(u 1 / u 3 * w281531 D S.δ0 u 0)) + (w281531 D S.δ0 (w023256 u) 0) - (2 * (u 1 * w793085 D S.δ0 u / lam
      D u))) ^ 4 < w580876 D S.w579066 S.δ0 u := by
  have hu1 := hu.ne 1
  have hu3 := hu.ne 3
  have hs : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  obtain ⟨hx1, -, -⟩ := w115243 hu S hN w512847 hT hM
  have hC := (w156054 hu S hN w512847 hT hM).1
  have w503105 : S.w579066 2 < 1 := by simpa using S.small
  have hb1 : S.w579066 ((u 0 + u 1) / u 3) < 1 := by
    by_contra h
    push Not at h
    have := one_le_pow_of_one_le' h 2
    exact absurd (lt_of_lt_of_le hC hN.2.2.2.2.1.le) (not_lt.mpr this)
  have w466624 : S.w579066 (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr hu3
  have h13 : S.w579066 (u 1) = S.w579066 (u 3) := by
    rw [map_div₀] at hx1
    exact (div_eq_one_iff_eq w466624).mp hx1
  have hlt : S.w579066 (u 0 + u 1) < S.w579066 (u 3) := by
    have : u 0 + u 1 = (u 0 + u 1) / u 3 * u 3 := by field_simp
    rw [this, map_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr w466624) hb1
  have w254759 : S.w579066 (u 0) = S.w579066 (u 1) := by
    have : u 0 = -u 1 + (u 0 + u 1) := by ring
    rw [this, S.w579066.map_add_eq_of_lt_left (by rw [S.w579066.map_neg, h13]; exact hlt), S.w579066.map_neg]
  have h23 : S.w579066 (u 2) = S.w579066 (u 3) := by
    have he := hu.eq
    rw [Fin.sum_univ_four] at he
    have : u 2 = -u 3 + -(u 0 + u 1) := by linear_combination he
    rw [this, S.w579066.map_add_eq_of_lt_left (by rw [S.w579066.map_neg, S.w579066.map_neg]; exact hlt),
      S.w579066.map_neg]
  have w066416 : w859662 S.w579066 u = u := by simp [w859662, w254759, h23]
  have w252782 : D (u 1 / u 3) ≠ 0 := by
    intro h0
    have hL := (hN.2.2.2.2.2.1).1
    rw [w066416, show lam D u = 0 by simp [lam, v407895, h0], map_zero] at hL
    exact hN.1 hL.symm
  have w513829 : 2 * (u 1 * w793085 D S.δ0 u / lam D u) = -(S.δ0 ((u 0 + u 1) / u 3) -
      S.δ0 (u 1 / u 3) * D ((u 0 + u 1) / u 3) / D (u 1 / u 3)) := by
    have w279899 : (2 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2, Ne, map_eq_zero]
      exact two_ne_zero
    simp only [w793085, w403562, symbol, lam, v407895]
    exact w354977 _ _ _ _ _ _ _ hu1 hu3 hs w252782 w279899
  have hB := (w697005 hu S hN w512847 hT hM).1
  have hF := (w658995 hu S hN w512847 hT hM).1
  have hf : S.w579066 (-(u 1 / u 3 * w281531 D S.δ0 u 0)) ^ 4 ≤ w580876 D S.w579066 S.δ0 u := by
    rw [← hB]
    unfold w580876
    exact le_max_left _ _
  have w315725 : w580876 D S.w579066 S.δ0 u ≠ 0 := by
    have h2 : S.w579066 2 ≠ 0 := by
      rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
      exact two_ne_zero
    have hpos : (0 : Γ) < S.w579066 2 ^ 4 * Θ ^ 2 :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hN.2.2.1))
    exact (lt_of_lt_of_le hpos hT.1).ne'
  exact w703086 S.w579066 (u 1 / u 3) ((u 0 + u 1) / u 3) _ _ _ _ _ _ w315725 hx1 hb1 w513829 hf hF
    (w340555 hu S hN w512847 hT hM) (w329187 hu S hN w512847 hT hM)

theorem w056918 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    w553964 (γ * γ') = w553964 γ + w553964 γ' ∧ w875373 (γ * γ') = w875373 γ + w875373 γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add, Prod.snd_add, neg_add]
  simp

theorem w385440 : w553964 (1 : Γ) = 0 ∧ w875373 (1 : Γ) = 0 := by
  have e : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [e]
  refine ⟨?_, ?_⟩ <;> simp [w553964, w875373] <;> rfl

theorem w219127 {γ : Γ} (h : γ ≠ 0) (n : ℕ) :
    w553964 (γ ^ n) = n * w553964 γ ∧ w875373 (γ ^ n) = n * w875373 γ := by
  induction n with
  | zero => simpa using w385440
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := w056918 (pow_ne_zero n h) h
    rw [h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem w811432 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ w553964 γ < w553964 γ' ∨ (w553964 γ = w553964 γ' ∧ w875373 γ' < w875373 γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_lt_coe,
    neg_lt_neg_iff]
  rw [← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]

theorem w138833 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) {g h : F} (hg : g ≠ 0) (hlt : S.w579066 h < S.w579066 g)
    (d : S.Dir) : S.w d h < S.w d g := by
  by_cases hh : h = 0
  · rw [hh, map_zero]
    exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hg)
  rw [w811432 (S.w579066.ne_zero_iff.mpr hh) (S.w579066.ne_zero_iff.mpr hg), S.w342915, S.w342915] at hlt
  rw [w811432 ((S.w d).ne_zero_iff.mpr hh) ((S.w d).ne_zero_iff.mpr hg), S.size,
    S.size]
  rcases hlt with hlt | ⟨_, hlt⟩
  · exact Or.inl hlt
  · exact absurd hlt (lt_irrefl 0)

theorem w883851 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 p K F D) (x w085608 w586492 w847787 : F) (fd w113447 : S.Dir → F) (a b : S.Dir → Γ) (a0 w277002 : Γ)
    (hx1 : S.w579066 x = 1) (hxc : ∀ c : K, ¬ S.w579066 (x - algebraMap K F c) < 1)
    (ha0 : a0 = S.w579066 w085608 ^ 4) (w055743 : w277002 = S.w579066 w586492 ^ 4) (hM : max a0 w277002 ≠ 0)
    (hab : ∀ d, a d * S.w d x ^ 2 * max 1 (S.w d x) ^ 2 = S.w d (fd d) ^ 4 ∧
      b d * max 1 (S.w d x) ^ 2 = S.w d (w113447 d) ^ 4)
    (htop : ∀ d, max (a d) (b d) ≤ max a0 w277002)
    (w337904 : ∀ d, S.w579066 (fd d - w085608) ^ 4 < max a0 w277002 ∧ S.w579066 (w113447 d - w586492) ^ 4 < max a0 w277002)
    (hR : S.w579066 (w085608 + w586492 - w847787) ^ 4 < max a0 w277002)
    (w513829 : S.w579066 w847787 ^ 4 < max a0 w277002) :
    ∃ d, (S.w d x < 1 ∧ a d = max a0 w277002) ∨ (1 < S.w d x ∧ b d = max a0 w277002) := by
  set M := max a0 w277002 with w357003
  have w431311 : ∀ γ γ' : Γ, γ ^ 4 < γ' ^ 4 ↔ γ < γ' := fun γ γ' =>
    pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)
  have hsum : S.w579066 (w085608 + w586492) ^ 4 < M := by
    have hle : S.w579066 (w085608 + w586492) ≤ max (S.w579066 (w085608 + w586492 - w847787)) (S.w579066 w847787) := by
      have := S.w579066.map_add (w085608 + w586492 - w847787) w847787
      rwa [sub_add_cancel] at this
    rcases le_total (S.w579066 (w085608 + w586492 - w847787)) (S.w579066 w847787) with h | h
    · rw [max_eq_right h] at hle
      exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le hle 4) w513829
    · rw [max_eq_left h] at hle
      exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le hle 4) hR
  have hfg : S.w579066 w085608 = S.w579066 w586492 := by
    by_contra w713276
    rcases lt_or_gt_of_ne w713276 with h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h] at hsum
      have e : M = S.w579066 w586492 ^ 4 := by
        rw [w357003, ha0, w055743]
        exact max_eq_right (pow_le_pow_left₀ zero_le h.le 4)
      rw [e] at hsum
      exact lt_irrefl _ hsum
    · rw [Valuation.map_add_eq_of_lt_left _ h] at hsum
      have e : M = S.w579066 w085608 ^ 4 := by
        rw [w357003, ha0, w055743]
        exact max_eq_left (pow_le_pow_left₀ zero_le h.le 4)
      rw [e] at hsum
      exact lt_irrefl _ hsum
  have hMf : M = S.w579066 w085608 ^ 4 := by rw [w357003, ha0, w055743, hfg, max_self]
  have hMg : M = S.w579066 w586492 ^ 4 := by rw [hMf, hfg]
  have w029106 : w085608 ≠ 0 := by
    rintro rfl
    apply hM
    rw [hMf]
    simp
  have hg0 : w586492 ≠ 0 := by
    rintro rfl
    apply hM
    rw [hMg]
    simp
  have w288221 : x ≠ 0 := by
    rintro rfl
    simp at hx1
  have w713845 : ∀ d, w553964 (S.w d x) = 0 := fun d => by rw [S.size, hx1, w385440.1]
  have hfd : ∀ d, S.w d (fd d) = S.w d w085608 := fun d => by
    have h0 : S.w579066 (fd d - w085608) < S.w579066 w085608 := (w431311 _ _).mp (by rw [← hMf]; exact (w337904 d).1)
    have := Valuation.map_add_eq_of_lt_right (S.w d) (w138833 S w029106 h0 d)
    rwa [sub_add_cancel] at this
  have hgf : ∀ d, S.w d w586492 = S.w d w085608 := fun d => by
    have h0 : S.w579066 (w085608 + w586492) < S.w579066 w085608 := (w431311 _ _).mp (by rw [← hMf]; exact hsum)
    have h1 : S.w d (w085608 + w586492) < S.w d (-w085608) := by
      rw [Valuation.map_neg]
      exact w138833 S w029106 h0 d
    have := Valuation.map_add_eq_of_lt_right (S.w d) h1
    have e : w085608 + w586492 + -w085608 = w586492 := by ring
    rwa [e, Valuation.map_neg] at this
  have hgd : ∀ d, S.w d (w113447 d) = S.w d w085608 := fun d => by
    have h0 : S.w579066 (w113447 d - w586492) < S.w579066 w586492 := (w431311 _ _).mp (by rw [← hMg]; exact (w337904 d).2)
    have := Valuation.map_add_eq_of_lt_right (S.w d) (w138833 S hg0 h0 d)
    rwa [sub_add_cancel, hgf] at this
  have hF : ∀ d, S.w d w085608 ≠ 0 := fun d => (S.w d).ne_zero_iff.mpr w029106
  have w442889 : w553964 M = 4 * w553964 (S.w579066 w085608) ∧ w875373 M = 0 := by
    have e := w219127 (S.w579066.ne_zero_iff.mpr w029106) 4
    rw [hMf, e.1, e.2, S.w342915]
    norm_num
  have key : ∀ d, a d ≠ 0 ∧ w553964 (a d) = w553964 M ∧
      (S.w d x ≤ 1 → w875373 (a d) + 2 * w875373 (S.w d x) = 4 * w875373 (S.w d w085608)) ∧
      w875373 (S.w d x) ≤ 2 * w875373 (S.w d w085608) := by
    intro d
    obtain ⟨ha, hb⟩ := hab d
    rw [hfd] at ha
    rw [hgd] at hb
    have hX := (S.w d).ne_zero_iff.mpr w288221
    have w978027 : max 1 (S.w d x) ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    have w437290 : a d ≠ 0 := by
      intro h
      have := pow_ne_zero 4 (hF d)
      rw [← ha, h] at this
      simp at this
    have w700477 : b d ≠ 0 := by
      intro h
      have := pow_ne_zero 4 (hF d)
      rw [← hb, h] at this
      simp at this
    have e1 := w056918 (mul_ne_zero w437290 (pow_ne_zero 2 hX)) (pow_ne_zero 2 w978027)
    have e2 := w056918 w437290 (pow_ne_zero 2 hX)
    have w694113 := w219127 hX 2
    have w033666 := w219127 w978027 2
    have w574061 := w219127 (hF d) 4
    have w727708 := w056918 w700477 (pow_ne_zero 2 w978027)
    have la := congrArg w553964 ha
    have w974190 := congrArg w875373 ha
    have lb := congrArg w553964 hb
    have w557745 := congrArg w875373 hb
    rw [e1.1, e2.1, w694113.1, w033666.1, w574061.1] at la
    rw [e1.2, e2.2, w694113.2, w033666.2, w574061.2] at w974190
    rw [w727708.1, w033666.1, w574061.1] at lb
    rw [w727708.2, w033666.2, w574061.2] at w557745
    have hlm : w553964 (max 1 (S.w d x)) = 0 := by
      rcases le_total 1 (S.w d x) with h | h
      · rw [max_eq_right h, w713845]
      · rw [max_eq_left h, w385440.1]
    rw [hlm, w713845, S.size] at la
    rw [hlm, S.size] at lb
    have hla : w553964 (a d) = w553964 M := by
      rw [w442889.1]
      push_cast at la
      linarith
    have hlb : w553964 (b d) = w553964 M := by
      rw [w442889.1]
      push_cast at lb
      linarith
    have w459547 : 0 ≤ w875373 (a d) := by
      have := w686263 w437290 hM hla (le_trans (le_max_left _ _) (htop d))
      rwa [w442889.2] at this
    have w994911 : 0 ≤ w875373 (b d) := by
      have := w686263 w700477 hM hlb (le_trans (le_max_right _ _) (htop d))
      rwa [w442889.2] at this
    push_cast at w974190 w557745
    refine ⟨w437290, hla, fun h => ?_, ?_⟩
    · rw [max_eq_left h, w385440.2] at w974190
      linarith
    · rcases le_total (S.w d x) 1 with h | h
      · rw [max_eq_left h, w385440.2] at w974190
        linarith
      · rw [max_eq_right h] at w557745
        linarith
  have heq := w575824 S w085608 x (fun d => (key d).2.2.2)
  obtain ⟨d, hd⟩ := (w341389 S x hx1.le hxc).2
  have hX := (S.w d).ne_zero_iff.mpr w288221
  have hlt : S.w d x < 1 := by
    rw [w811432 hX one_ne_zero, w713845, w385440.1, w385440.2]
    exact Or.inr ⟨rfl, hd⟩
  refine ⟨d, Or.inl ⟨hlt, ?_⟩⟩
  have h1 := (key d).2.2.1 hlt.le
  have h2 := heq d
  have w088828 : w875373 (a d) = 0 := by linarith
  exact w214285 (key d).1 hM (key d).2.1 (by rw [w088828, w442889.2])

theorem w030958 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hle : γ ≤ γ') :
    w553964 γ ≤ w553964 γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe] at hle
  rcases Prod.Lex.le_iff.mp (Multiplicative.toAdd_le.mpr hle) with h1 | ⟨h2, _⟩
  · exact h1.le
  · exact h2.le

theorem w296087 {γ γ' : Γ} (h' : γ' ≠ 0) (hl : w553964 γ < w553964 γ') : γ < γ' := by
  by_cases h : γ = 0
  · rw [h]; exact zero_lt_iff.mpr h'
  by_contra hc
  exact absurd (w030958 h' h (not_lt.mp hc)) (not_le.mpr hl)

theorem w738724 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) {g h : F} (hlt : S.w579066 g < S.w579066 h)
    (d : S.Dir) : S.w d g < S.w d h := by
  have w767044 : S.w579066 h ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  have hh : h ≠ 0 := S.w579066.ne_zero_iff.mp w767044
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr ((S.w d).ne_zero_iff.mpr hh)
  have hg0 : S.w579066 g ≠ 0 := S.w579066.ne_zero_iff.mpr hg
  have hl : w553964 (S.w579066 g) < w553964 (S.w579066 h) := by
    rcases lt_or_eq_of_le (w030958 hg0 w767044 hlt.le) with h1 | h1
    · exact h1
    · exact absurd (w214285 hg0 w767044 h1 (by rw [S.w342915, S.w342915])) hlt.ne
  apply w296087 ((S.w d).ne_zero_iff.mpr hh)
  rw [S.size, S.size]
  exact hl

theorem w024816 {γ γ' : Γ} (h : γ ^ 4 < γ' ^ 4) : γ < γ' :=
  lt_of_pow_lt_pow_left₀ 4 zero_le h

theorem w695313 (γ : Γ) : γ ^ 4 = (γ ^ 2) ^ 2 := by
  rw [← pow_mul]

theorem w819303 {F : Type} [Field F] (v : Valuation F Γ) {a b : F} {M : Γ}
    (ha : v a ^ 4 < M) (hb : v b ^ 4 < M) : v (a + b) ^ 4 < M := by
  rcases le_total (v a) (v b) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le (v.map_add_le h le_rfl) 4) hb
  · exact lt_of_le_of_lt (pow_le_pow_left₀ zero_le (v.map_add_le le_rfl h) 4) ha

theorem w375936 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 p K F D) (x w085608 w586492 w847787 : F) (fd w113447 : S.Dir → F) (a b : S.Dir → Γ) (a0 w277002 : Γ)
    (hx1 : S.w579066 x = 1) (hxc : ∀ c : K, ¬ S.w579066 (x - algebraMap K F c) < 1)
    (ha0 : a0 = S.w579066 w085608 ^ 4) (w055743 : w277002 = S.w579066 w586492 ^ 4) (hM : max a0 w277002 ≠ 0)
    (hab : ∀ d, a d * S.w d x ^ 2 * max 1 (S.w d x) ^ 2 = S.w d (fd d) ^ 4 ∧
      b d * max 1 (S.w d x) ^ 2 = S.w d (w113447 d) ^ 4)
    (htop : ∀ d, max (a d) (b d) ≤ max a0 w277002)
    (w337904 : ∀ d, S.w579066 (fd d - w085608) ^ 4 < max a0 w277002 ∧ S.w579066 (w113447 d - w586492) ^ 4 < max a0 w277002)
    (hR : S.w579066 (w085608 + w586492 - w847787) ^ 4 < max a0 w277002)
    (w504786 : S.Dir → F) (w513829 : S.w579066 w847787 ^ 4 = max a0 w277002)
    (w485398 : ∀ d, S.w d x < 1 → S.w d (w504786 d) ^ 2 = S.w579066 w847787 ^ 2 * S.w d x)
    (w883290 : ∀ d, S.w579066 (w504786 d - w847787) ^ 4 < max a0 w277002) :
    ∃ d, (S.w d x < 1 ∧ a d = max a0 w277002) ∨ (1 < S.w d x ∧ b d = max a0 w277002) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx1
    exact zero_ne_one hx1
  have w254963 : ∀ d, S.w d x ≠ 0 := fun d => (S.w d).ne_zero_iff.mpr hx0
  have w229398 : ∀ d, S.w579066 (w504786 d) = S.w579066 w847787 := by
    intro d
    have h1 : S.w579066 (w504786 d - w847787) < S.w579066 w847787 := w024816 (by rw [w513829]; exact w883290 d)
    have h2 := S.w579066.map_add_eq_of_lt_left h1
    rwa [show w847787 + (w504786 d - w847787) = w504786 d by ring] at h2
  have hJx : ∀ d, S.w d x < 1 → S.w d (w504786 d) ^ 4 = max a0 w277002 * S.w d x ^ 2 := by
    intro d hd
    rw [w695313, w485398 d hd, mul_pow, ← w695313, w513829]
  have w740289 : ∀ d e, S.w579066 e ^ 4 < max a0 w277002 → S.w d e < S.w d (w504786 d) := by
    intro d e he
    apply w738724 S _ d
    rw [w229398 d]
    exact w024816 (by rw [w513829]; exact he)
  obtain ⟨⟨dp, w350140⟩, ⟨w833574, w441784⟩⟩ := w341389 S x hx1.le hxc
  have hxz : S.w w833574 x < 1 := by
    by_contra hc
    have h1 := w686263 (S.w579066.ne_zero_iff.mpr hx0) (w254963 w833574) (S.size w833574 x).symm
      (by rw [hx1]; exact not_lt.mp hc)
    rw [S.w342915] at h1
    omega
  have hxp : 1 < S.w dp x := by
    by_contra hc
    have h1 := w686263 (w254963 dp) (S.w579066.ne_zero_iff.mpr hx0) (S.size dp x)
      (by rw [hx1]; exact not_lt.mp hc)
    rw [S.w342915] at h1
    omega
  rcases eq_or_lt_of_le (le_max_right a0 w277002) with w774095 | w774095
  ·
    have w998494 : S.w579066 w586492 ^ 4 = max a0 w277002 := by rw [← w055743]; exact w774095
    have hg0 : S.w579066 w586492 ≠ 0 := by
      intro h
      rw [h, zero_pow (by norm_num)] at w998494
      exact hM w998494.symm
    have w229887 : w586492 ≠ 0 := S.w579066.ne_zero_iff.mp hg0
    have hgd : ∀ d, S.w d (w113447 d) = S.w d w586492 := by
      intro d
      have h1 : S.w579066 (w113447 d - w586492) < S.w579066 w586492 := w024816 (by rw [w998494]; exact (w337904 d).2)
      have h2 := (S.w d).map_add_eq_of_lt_left (w738724 S h1 d)
      rwa [show w586492 + (w113447 d - w586492) = w113447 d by ring] at h2
    have hP : ∀ d, S.w d w586492 ^ 4 ≤ max a0 w277002 * S.w d x ^ 2 := by
      intro d
      rcases lt_or_ge (S.w d x) 1 with hxd | hxd
      · have hfd : S.w d (fd d) ≤ S.w d (w504786 d) := by
          apply le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) zero_le
          rw [← (hab d).1, max_eq_left hxd.le, one_pow, mul_one, hJx d hxd]
          exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (htop d)) zero_le
        have hE : S.w579066 (fd d + w113447 d - w504786 d) ^ 4 < max a0 w277002 := by
          have e : fd d + w113447 d - w504786 d =
              (fd d - w085608) + ((w113447 d - w586492) + ((w085608 + w586492 - w847787) + -(w504786 d - w847787))) := by ring
          rw [e]
          exact w819303 _ (w337904 d).1 (w819303 _ (w337904 d).2
            (w819303 _ hR (by rw [Valuation.map_neg]; exact w883290 d)))
        have w053551 : S.w d (w113447 d) ≤ S.w d (w504786 d) := by
          have e : w113447 d = (w504786 d - fd d) + (fd d + w113447 d - w504786 d) := by ring
          rw [e]
          exact (S.w d).map_add_le ((S.w d).map_sub_le le_rfl hfd) (w740289 d _ hE).le
        rw [← hgd d, ← hJx d hxd]
        exact pow_le_pow_left₀ zero_le w053551 4
      · have h2 := (hab d).2
        rw [max_eq_right hxd, hgd d] at h2
        rw [← h2]
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (htop d)) zero_le
    by_contra hno
    have w700477 : b dp ≠ max a0 w277002 := fun h => hno ⟨dp, Or.inr ⟨hxp, h⟩⟩
    have hbd' : b dp < max a0 w277002 := lt_of_le_of_ne ((le_max_right _ _).trans (htop dp)) w700477
    have hstrict : S.w dp w586492 ^ 4 < max a0 w277002 * S.w dp x ^ 2 := by
      have h2 := (hab dp).2
      rw [max_eq_right hxp.le, hgd dp] at h2
      rw [← h2]
      exact mul_lt_mul_of_pos_right hbd' (zero_lt_iff.mpr (pow_ne_zero 2 (w254963 dp)))
    have hy : w586492 ^ 2 / x ≠ 0 := div_ne_zero (pow_ne_zero 2 w229887) hx0
    have hconv : ∀ d, S.w d (w586492 ^ 2 / x) ≤ S.w579066 (w586492 ^ 2 / x) := by
      intro d
      rw [Valuation.map_div, Valuation.map_div, Valuation.map_pow, Valuation.map_pow, hx1,
        div_one, div_le_iff₀ (zero_lt_iff.mpr (w254963 d))]
      apply le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) zero_le
      rw [← w695313, mul_pow, ← w695313, w998494]
      exact hP d
    have w947021 := flat S _ hy hconv
    have hlt : S.w dp (w586492 ^ 2 / x) < S.w579066 (w586492 ^ 2 / x) := by
      rw [Valuation.map_div, Valuation.map_div, Valuation.map_pow, Valuation.map_pow, hx1,
        div_one, div_lt_iff₀ (zero_lt_iff.mpr (w254963 dp))]
      apply lt_of_pow_lt_pow_left₀ 2 zero_le
      rw [← w695313, mul_pow, ← w695313, w998494]
      exact hstrict
    exact absurd (w947021 dp) hlt.ne
  ·
    refine ⟨w833574, Or.inl ⟨hxz, ?_⟩⟩
    have hg : S.w579066 (-w586492) ^ 4 < max a0 w277002 := by rw [Valuation.map_neg, ← w055743]; exact w774095
    have hE : S.w579066 (fd w833574 - w504786 w833574) ^ 4 < max a0 w277002 := by
      have e : fd w833574 - w504786 w833574 = (fd w833574 - w085608) + ((w085608 + w586492 - w847787) + (-w586492 + -(w504786 w833574 - w847787))) := by
        ring
      rw [e]
      exact w819303 _ (w337904 w833574).1 (w819303 _ hR (w819303 _ hg
        (by rw [Valuation.map_neg]; exact w883290 w833574)))
    have hf : S.w w833574 (fd w833574) = S.w w833574 (w504786 w833574) := by
      have h1 := (S.w w833574).map_add_eq_of_lt_left (w740289 w833574 _ hE)
      rwa [show w504786 w833574 + (fd w833574 - w504786 w833574) = fd w833574 by ring] at h1
    have h2 := (hab w833574).1
    rw [max_eq_left hxz.le, one_pow, mul_one, hf, hJx w833574 hxz] at h2
    exact mul_right_cancel₀ (pow_ne_zero 2 (w254963 w833574)) h2

end w389668

theorem w389668 : w574294 := by
  intro K F _ _ _ _ _ D u hu S L Θ hN w512847 hT hM
  obtain ⟨hx1, hxc, hdir⟩ := w389668.w115243 hu S hN w512847 hT hM
  obtain ⟨ha0, w055743, hab⟩ := w389668.w697005 hu S hN w512847 hT hM
  have hDf := w389668.w115388 hu S hN w512847 hT hM
  have w105040 := w389668.w962905 hu S hN w512847 hT hM
  obtain ⟨w815212, w485398⟩ := w389668.w658995 hu S hN w512847 hT hM
  have hR := w389668.w733193 hu S hN w512847 hT hM
  have w315725 : w580876 D S.w579066 S.δ0 u ≠ 0 := by
    have h2 : S.w579066 2 ≠ 0 := by
      rw [Ne, Valuation.zero_iff, ← map_ofNat (algebraMap K F) 2, map_eq_zero]
      exact two_ne_zero
    have hpos : (0 : Γ) < S.w579066 2 ^ 4 * Θ ^ 2 :=
      zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hN.2.2.1))
    exact (lt_of_lt_of_le hpos hT.1).ne'
  have key : ∃ d, (S.w d (u 1 / u 3) < 1 ∧ w680947 D (S.w d) (S.δ d) u = w580876 D S.w579066 S.δ0 u) ∨
      (1 < S.w d (u 1 / u 3) ∧ w680947 D (S.w d) (S.δ d) (w023256 u) = w580876 D S.w579066 S.δ0 u) := by
    rcases lt_or_eq_of_le w815212 with hlt | heq
    · exact w389668.w883851 S (u 1 / u 3) _ _ _ (fun d => -(u 1 / u 3 * w281531 D (S.δ d) u 0))
        (fun d => w281531 D (S.δ d) (w023256 u) 0) (fun d => w680947 D (S.w d) (S.δ d) u)
        (fun d => w680947 D (S.w d) (S.δ d) (w023256 u)) _ _ hx1 hxc ha0 w055743 w315725 hab (fun d => hT.2 d)
        (fun d => ⟨(hDf d).1, w105040 d⟩) hR hlt
    · exact w389668.w375936 S (u 1 / u 3) _ _ _ (fun d => -(u 1 / u 3 * w281531 D (S.δ d) u 0))
        (fun d => w281531 D (S.δ d) (w023256 u) 0) (fun d => w680947 D (S.w d) (S.δ d) u)
        (fun d => w680947 D (S.w d) (S.δ d) (w023256 u)) _ _ hx1 hxc ha0 w055743 w315725 hab (fun d => hT.2 d)
        (fun d => ⟨(hDf d).1, w105040 d⟩) hR (fun d => 2 * (u 1 * w793085 D (S.δ d) u / lam D u)) heq w485398
        (fun d => (hDf d).2)
  obtain ⟨d, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩ := key
  · exact ⟨u, by simp, d, (hdir d).1.mpr hx, hy⟩
  · refine ⟨w023256 u, by simp, d, ?_, hy⟩
    simpa [w023256] using (hdir d).2.mpr hx

end w439130.w165290
