import P.M60413

noncomputable section

namespace w439130.w559789

open w439130.w469703 w439130.w057554 Polynomial Equiv
open Classical

namespace w104608

def mk (x : ℝ) (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem v935861 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem w857264 (x : ℝ) (k : ℤ) : w553964 (mk x k) = x := by
  simp [w553964, mk]

theorem w318744 (x : ℝ) (k : ℤ) : w875373 (mk x k) = -k := by
  simp [w875373, mk]

theorem w177997 (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = mk x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [mk]⟩

theorem w557184 (x y : ℝ) (k j : ℤ) :
    mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk; rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]; exact Prod.Lex.toLex_le_toLex

theorem v433296 : (1 : Γ) = mk 0 0 := rfl

theorem w453810 : w553964 (1 : Γ) = 0 := by rw [v433296, w857264]

theorem w309752 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a * b) = w553964 a + w553964 b := by
  obtain ⟨x, k, rfl⟩ := w177997 a ha
  obtain ⟨y, j, rfl⟩ := w177997 b hb
  rw [v935861]; simp only [w857264]

theorem w814998 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w553964 (a ^ n) = n * w553964 a := by
  induction n with
  | zero => simp [w453810]
  | succ n ih => rw [pow_succ, w309752 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem w693358 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : w553964 a ≤ w553964 b := by
  obtain ⟨x, k, rfl⟩ := w177997 a ha
  obtain ⟨y, j, rfl⟩ := w177997 b hb
  rw [w557184] at h; simp only [w857264]
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem w686263 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) (hl : w553964 a = w553964 b) :
    w875373 b ≤ w875373 a := by
  obtain ⟨x, k, rfl⟩ := w177997 a ha
  obtain ⟨y, j, rfl⟩ := w177997 b hb
  rw [w557184] at h; simp only [w857264, w318744] at hl ⊢
  rcases h with h | ⟨-, h⟩
  · exact absurd hl h.ne
  · omega

theorem w982526 {a b : Γ} (hb : b ≠ 0) (h : w553964 a < w553964 b) : a < b := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_iff.mpr hb
  obtain ⟨x, k, rfl⟩ := w177997 a ha
  obtain ⟨y, j, rfl⟩ := w177997 b hb
  simp only [w857264] at h
  refine not_le.mp fun h' => ?_
  rw [w557184] at h'
  rcases h' with h' | ⟨h', -⟩ <;> linarith

theorem w805300 {a : Γ} (ha : a ≠ 0) (h : a < 1) (w088828 : w875373 a = 0) : w553964 a < 0 := by
  obtain ⟨x, k, rfl⟩ := w177997 a ha
  simp only [w857264]; simp only [w318744] at w088828
  have hk : k = 0 := by omega
  subst hk
  rw [v433296] at h
  have h2 : ¬ mk 0 0 ≤ mk x 0 := not_le.mpr h
  rw [w557184] at h2
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact hx
  · exact absurd (Or.inr ⟨rfl, le_refl _⟩) h2
  · exact absurd (Or.inl hx) h2

theorem w274894 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w897359 D u) (σ : Perm (Fin 4)) : w897359 D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  w727026 := by
    obtain ⟨i, j, h⟩ := hu.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w841164 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) : S.w579066 2 < 1 ∧ w553964 (S.w579066 2) < 0 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have w713276 : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have h0 : S.w579066 2 < 1 := by exact_mod_cast S.small
  exact ⟨h0, w805300 ((Valuation.ne_zero_iff _).mpr w713276) h0 (S.w342915 2)⟩

theorem w280035 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  apply w982526 one_ne_zero
  rw [S.size, w453810]; exact (w841164 S).2

theorem v231779 (x : ℝ) (k : ℤ) (n : ℕ) : mk x k ^ n = mk (n * x) (n * k) := by
  induction n with
  | zero => simp [v433296]
  | succ n ih => rw [pow_succ, ih, v935861]; congr 1 <;> push_cast <;> ring

theorem w650837 (a : Γ) (n : ℕ) : w875373 (a ^ n) = n * w875373 a := by
  rcases eq_or_ne a 0 with rfl | ha
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, v433296, w318744]; simp [w875373]
    · rw [zero_pow hn.ne']; simp [w875373]
  obtain ⟨x, k, rfl⟩ := w177997 a ha
  rw [v231779, w318744, w318744]; ring

theorem w033940 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (S : v895175 2 K F D) (X : F) (w221876 : w492462 D S.w579066 S.δ0 u ≠ 0)
    (w966046 : S.w579066 X = w492462 D S.w579066 S.δ0 u)
    (hcont : ∀ d, w553964 (w492462 D (S.w d) (S.δ d) u) = w553964 (w492462 D S.w579066 S.δ0 u))
    (hdom : ∀ d, S.w d X ≤ w492462 D (S.w d) (S.δ d) u) :
    Sub u S ∧ (Flat u S → ∀ d, w875373 (S.w d X) = 0) := by
  have hX : X ≠ 0 := by rintro rfl; rw [map_zero] at w966046; exact w221876 w966046.symm
  have w660390 : ∀ d, S.w d X ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hX
  have w721173 : ∀ d, v739766 u S d ≤ w875373 (S.w d X) := by
    intro d
    have w528665 : w492462 D (S.w d) (S.δ d) u ≠ 0 := fun h => w660390 d (le_zero_iff.mp (h ▸ hdom d))
    exact w686263 (w660390 d) w528665 (hdom d) (by rw [S.size, w966046, hcont])
  refine ⟨⟨fun d => w875373 (S.w d X), S.fin X, w721173, (S.sum X).le⟩, fun hfl d => ?_⟩
  have hnn : ∀ d, 0 ≤ w875373 (S.w d X) := fun d => (hfl d) ▸ w721173 d
  by_contra w713276
  have hs := S.sum X
  rw [finsum_eq_sum _ (S.fin X)] at hs
  have hm : d ∈ (S.fin X).toFinset := by simpa using w713276
  exact w713276 ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hs d hm)

theorem w179395 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {p : ℕ} (S : v895175 p K F D) (d : S.Dir) (g h : F) (hgh : S.w579066 g < S.w579066 h) :
    S.w d g < S.w d h := by
  rcases eq_or_ne h 0 with rfl | hh
  · rw [map_zero] at hgh; exact absurd hgh (not_lt_zero (a := S.w579066 g))
  have w061861 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rcases eq_or_ne g 0 with rfl | hg
  · rw [map_zero]; exact zero_lt_iff.mpr w061861
  have hg0 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have w767044 : S.w579066 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hlt : w553964 (S.w579066 g) < w553964 (S.w579066 h) := by
    obtain ⟨x, k, hx⟩ := w177997 _ hg0
    obtain ⟨y, j, hy⟩ := w177997 _ w767044
    have hk := S.w342915 g
    have hj := S.w342915 h
    rw [hx, w318744] at hk
    rw [hy, w318744] at hj
    rw [hx, hy] at hgh
    rw [hx, hy, w857264, w857264]
    by_contra hc
    rw [not_lt] at hc
    refine not_le.mpr hgh ((w557184 y x j k).mpr ?_)
    rcases hc.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩
  apply w982526 w061861
  rw [S.size, S.size]; exact hlt

theorem w022457 {a b c : Γ} (hc : c ≠ 0) (h : a < b) : a / c < b / c := by
  refine not_le.mp fun h' => (not_le.mpr h) ?_
  have h2 := mul_le_mul_left h' c
  rwa [div_mul_cancel₀ _ hc, div_mul_cancel₀ _ hc] at h2

theorem w218549 {a b c : Γ} (h : a / c < b / c) : a < b := by
  refine not_le.mp fun h' => (not_le.mpr h) ?_
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left h' c⁻¹

theorem w528391 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w897359 D u) (w : Valuation F Γ) :
    n746359 w u ≠ 0 := by
  intro h0
  have h1 : w (u 0) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  rw [h0] at h1
  exact (Valuation.ne_zero_iff w).mpr (hu.ne 0) (le_zero_iff.mp h1)

theorem w002339 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (hF0 : w702175 S.w579066 S.δ0 q0)
    (hF : ∀ d, w702175 (S.w d) (S.δ d) (q d))
    (hnn : o153732 D S.w579066 u < f670928 D S.w579066 u) :
    ∀ d, w492462 D (S.w d) (S.δ d) u = w450672 D (S.w d) (S.δ d) u ∧ o153732 D (S.w d) u < f670928 D (S.w d) u ∧
      (w623087 D S.w579066 u → w623087 D (S.w d) u) := by
  intro d
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c : Fin 4 × Fin 4 => w439130.w559789.pp D S.w579066 u c.1 c.2)
  have w371983 : w439130.w559789.f670928 D S.w579066 u = w439130.w559789.pp D S.w579066 u c.1 c.2 := hc
  have w399197 : ∀ i j, w439130.w559789.pp D S.w579066 u i j < w439130.w559789.pp D S.w579066 u c.1 c.2 →
      w439130.w559789.pp D (S.w d) u i j < w439130.w559789.f670928 D (S.w d) u := by
    intro i j h
    unfold w439130.w559789.pp at h
    have h1 := w179395 S d _ _ (w218549 h)
    have h2 : w439130.w559789.pp D (S.w d) u c.1 c.2 ≤ w439130.w559789.f670928 D (S.w d) u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ c)
    refine lt_of_lt_of_le ?_ h2
    unfold w439130.w559789.pp
    exact w022457 (pow_ne_zero _ (w528391 hu _)) h1
  have w922959 : w439130.w559789.o153732 D (S.w d) u < w439130.w559789.f670928 D (S.w d) u := by
    have h0 := hnn
    unfold w439130.w559789.o153732 at h0 ⊢
    rw [w371983, max_lt_iff] at h0
    exact max_lt (w399197 0 1 h0.1) (w399197 2 3 h0.2)
  refine ⟨(hL.2.1 K F D u hu (S.w d) (S.δ d) (q d) (w280035 S d) (S.ap d) (hF d)).2.2 w922959,
    w922959, fun hN => ⟨w922959, w179395 S d _ _ hN.2.1, w179395 S d _ _ hN.2.2⟩⟩

theorem w567984 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (hF0 : w702175 S.w579066 S.δ0 q0)
    (hF : ∀ d, w702175 (S.w d) (S.δ d) (q d))
    (w800715 : w135607 D S.w579066 S.δ0 q0 u) (hnn : o153732 D S.w579066 u < f670928 D S.w579066 u) (hN : ¬ w623087 D S.w579066 u) :
    max (S.w579066 (u 0)) (S.w579066 (u 1)) < n746359 S.w579066 u ∨ max (S.w579066 (u 2)) (S.w579066 (u 3)) < n746359 S.w579066 u := by
  have hT := hL.2.2.2.2.2 K F D u hu S.w579066 S.δ0 q0 (w841164 S).1 S.w121116 hF0 w800715 hnn
  have w890153 : v081207 S.w579066 u < 1 := (hT.2.1 hN).1
  have hA : 0 < n746359 S.w579066 u := by
    have h0 : 0 < S.w579066 (u 0) := zero_lt_iff.mpr ((Valuation.ne_zero_iff S.w579066).mpr (hu.ne 0))
    exact lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => S.w579066 (u i)) (Finset.mem_univ 0))
  unfold v081207 at w890153
  rw [div_lt_one₀ hA] at w890153
  exact min_lt_iff.mp w890153

theorem w228876 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := by
  apply inv_eq_of_mul_eq_one_right
  rw [v935861, v433296]; congr 1 <;> ring

theorem w392403 {a b : Γ} (ha : w875373 a = 0) (hb : w875373 b = 0) : w875373 (a * b) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [w875373]
  rcases eq_or_ne b 0 with rfl | w055743
  · simp [w875373]
  obtain ⟨x, k, rfl⟩ := w177997 a ha0
  obtain ⟨y, j, rfl⟩ := w177997 b w055743
  rw [w318744] at ha hb; rw [v935861, w318744]; omega

theorem w266298 {a : Γ} (ha : w875373 a = 0) : w875373 a⁻¹ = 0 := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [w875373]
  obtain ⟨x, k, rfl⟩ := w177997 a ha0
  rw [w318744] at ha; rw [w228876, w318744]; omega

theorem w862679 {a b : Γ} (ha : w875373 a = 0) (hb : w875373 b = 0) : w875373 (a / b) = 0 := by
  rw [div_eq_mul_inv]; exact w392403 ha (w266298 hb)

theorem w763886 {a : Γ} (ha : w875373 a = 0) (n : ℕ) : w875373 (a ^ n) = 0 := by
  rw [w650837, ha, mul_zero]

theorem w439971 {a b : Γ} (ha : w875373 a = 0) (hb : w875373 b = 0) : w875373 (max a b) = 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem w630909 {a b : Γ} (ha : w875373 a = 0) (hb : w875373 b = 0) : w875373 (min a b) = 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem w296888 {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i ∈ s, w875373 (f i) = 0) :
    w875373 (s.sup f) = 0 := by
  refine Finset.sup_induction (p := fun a => w875373 a = 0) ?_ ?_ hf
  · show w875373 ⊥ = 0
    rw [show (⊥ : Γ) = 0 from le_antisymm bot_le zero_le]; simp [w875373]
  · intro a ha b hb
    rcases le_total a b with h | h
    · rw [sup_eq_right.mpr h]; exact hb
    · rw [sup_eq_left.mpr h]; exact ha

theorem w291324 {a : Γ} (ha : a ≠ 0) : w553964 a⁻¹ = -w553964 a := by
  obtain ⟨x, k, rfl⟩ := w177997 a ha
  rw [w228876, w857264, w857264]

theorem w093418 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a / b) = w553964 a - w553964 b := by
  rw [div_eq_mul_inv, w309752 ha (inv_ne_zero hb), w291324 hb]; ring

theorem w318107 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : w875373 a = w875373 b)
    (h : a < b) : w553964 a < w553964 b := by
  obtain ⟨x, k, rfl⟩ := w177997 a ha
  obtain ⟨y, j, rfl⟩ := w177997 b hb
  rw [w318744, w318744] at ho; simp only [w857264]
  have hkj : k = j := by omega
  subst hkj
  by_contra hc; replace hc := not_lt.mp hc
  refine absurd h (not_lt.mpr ((w557184 _ _ _ _).mpr ?_))
  rcases hc.lt_or_eq with h' | h'
  · exact Or.inl h'
  · exact Or.inr ⟨h', le_refl _⟩

theorem w701841 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ)
    (hN : w623087 D w u) :
    w (u 0) = w (u 1) ∧ w (u 2) = w (u 3) ∧ (n746359 w u = w (u 1) ∨ n746359 w u = w (u 3)) ∧
      w (u 1) ≤ n746359 w u ∧ w (u 3) ≤ n746359 w u ∧ v081207 w u = w (u 1) * w (u 3) / n746359 w u ^ 2 := by
  have h1 := hN.2.1
  have h3 := hN.2.2
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have e0 : w (u 0) = w (u 1) := by
    have : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right _ h1]
  have e2 : w (u 2) = w (u 3) := by
    have : u 2 = -(u 0 + u 1) - u 3 := by linear_combination hs
    rw [this, Valuation.map_sub_eq_of_lt_right _ (by rwa [Valuation.map_neg])]
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hA : n746359 w u = w (u 1) ∨ n746359 w u = w (u 3) := by
    unfold n746359; rw [hk]; fin_cases k
    · exact Or.inl e0
    · exact Or.inl rfl
    · exact Or.inr e2
    · exact Or.inr rfl
  refine ⟨e0, e2, hA, hle 1, hle 3, ?_⟩
  have w687945 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have w754179 : w (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 1)
  have l1 := hle 1
  have w166225 := hle 3
  unfold v081207; rw [e0, e2, max_self, max_self]
  rcases hA with hA | hA <;> rw [hA, pow_two] <;> rw [hA] at l1 w166225
  · rw [min_eq_right w166225, mul_comm (w (u 1)) (w (u 3)), mul_div_mul_right _ _ w754179]
  · rw [min_eq_left l1, mul_div_mul_right _ _ w687945]

theorem w679650 {F : Type} [Field F] (u : Fin 4 → F) (w : Valuation F Γ) :
    w (u 1) * w (u 3) / n746359 w u ^ 2 ≤ v081207 w u := by
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  rcases eq_or_ne (n746359 w u) 0 with h0 | h0
  · rw [h0]; simp
  have hp : 0 < n746359 w u := zero_lt_iff.mpr h0
  unfold v081207
  rw [pow_two, ← div_mul_div_comm]
  have h1 : w (u 1) / n746359 w u ≤ 1 := (div_le_one₀ hp).mpr (hle 1)
  have h3 : w (u 3) / n746359 w u ≤ 1 := (div_le_one₀ hp).mpr (hle 3)
  rcases le_total (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) with h | h
  · rw [min_eq_left h]
    calc w (u 1) / n746359 w u * (w (u 3) / n746359 w u) ≤ w (u 1) / n746359 w u := mul_le_of_le_one_right' h3
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) zero_le
  · rw [min_eq_right h]
    calc w (u 1) / n746359 w u * (w (u 3) / n746359 w u) ≤ w (u 3) / n746359 w u := mul_le_of_le_one_left' h1
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) zero_le

theorem w879585 {a b c n : Γ} (hn : n ≠ 0) :
    (a / n ^ 2 * (b / n ^ 2)) ^ 6 * (c * n ^ 3) ^ 8 = (a * b) ^ 6 * c ^ 8 := by
  have h : (n ^ 2 * n ^ 2) ^ 6 = n ^ 24 := by rw [← pow_add, ← pow_mul]
  have h' : (n ^ 3) ^ 8 = n ^ 24 := by rw [← pow_mul]
  rw [div_mul_div_comm, div_pow, h, mul_pow c, h', div_mul_eq_mul_div, ← mul_assoc,
    mul_div_assoc, div_self (pow_ne_zero _ hn), mul_one]

theorem w832328 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) (δ δ' : F → F)
    (φ : F) (h2 : (2 : F) ≠ 0) (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) :
    w (w793085 D δ' u - w793085 D δ u) ≤ max (w ((u 0 + u 1) / (u 1 * u 3) * v407895 D (u 1 / u 3)))
      (w ((u 0 + u 1) / (u 1 * u 3) * v407895 D ((u 0 + u 1) / u 3))) := by
  obtain ⟨g, hgd⟩ : ∃ g, g = u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨h, w061861⟩ : ∃ h, h = (u 0 + u 1) / u 3 := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = (u 0 + u 1) / (u 1 * u 3) := ⟨_, rfl⟩
  have hg : g ≠ 0 := hgd ▸ div_ne_zero (hu.ne 1) (hu.ne 3)
  have hh : h ≠ 0 := w061861 ▸ div_ne_zero (hu.off 0 1 (by decide)) (hu.ne 3)
  have e1 : ∀ δ₁ : F → F, w793085 D δ₁ u = c * ((δ₁ g * D h - δ₁ h * D g) / (g * h) / 2) := by
    intro δ₁; simp only [w793085, w403562, symbol]; rw [← hgd, ← w061861, hcd]; ring
  have key : w793085 D δ' u - w793085 D δ u =
      c * ((δ' g - δ g - φ * D g) / (2 * g)) * v407895 D h -
        c * ((δ' h - δ h - φ * D h) / (2 * h)) * v407895 D g := by
    rw [e1, e1]; unfold v407895; field_simp; ring
  have hq : ∀ z, z ≠ 0 → w ((δ' z - δ z - φ * D z) / (2 * z)) ≤ 1 := by
    intro z hz
    rw [Valuation.map_div, Valuation.map_mul]
    exact (div_le_one₀ (zero_lt_iff.mpr (mul_ne_zero ((Valuation.ne_zero_iff _).mpr h2)
      ((Valuation.ne_zero_iff _).mpr hz)))).mpr (hc z)
  rw [key, ← hgd, ← w061861, ← hcd]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [mul_comm c, mul_assoc, Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hq g hg)).trans (le_max_right _ _)
  · rw [mul_comm c, mul_assoc, Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hq h hh)).trans (le_max_left _ _)

theorem w732640 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) (δ : F → F)
    (w088828 : ∀ g, w875373 (w g) = 0) (hN : w623087 D w u)
    (hT : (v081207 w u * f670928 D w u) ^ 6 * w541482 D w δ u ^ 8 ≠ 0)
    (hjs : w541482 D w δ u < v081207 w u * f670928 D w u)
    (hR : (f670928 D w u * o153732 D w u) ^ 7 < (v081207 w u * f670928 D w u) ^ 6 * w541482 D w δ u ^ 8)
    (w038255 : ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / v081207 w u ^ 5) ^ 7 <
      (v081207 w u * f670928 D w u) ^ 6 * w541482 D w δ u ^ 8) :
    w ((u 0 + u 1) / (u 1 * u 3) * v407895 D (u 1 / u 3)) < w (w793085 D δ u) ∧
      w ((u 0 + u 1) / (u 1 * u 3) * v407895 D ((u 0 + u 1) / u 3)) < w (w793085 D δ u) := by
  obtain ⟨e0, e2, hA, w576147, w536535, w890153⟩ := w701841 u hu w hN
  have hb1 := hN.2.1
  have w924906 := hN.2.2
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have nz : ∀ g : F, g ≠ 0 → w g ≠ 0 := fun g hg => (Valuation.ne_zero_iff _).mpr hg
  have hx := nz _ (hu.ne 1)
  have hy := nz _ (hu.ne 3)
  have hb := nz _ (hu.off 0 1 (by decide))
  have w990699 : n746359 w u ≠ 0 := by rcases hA with h | h <;> rw [h] <;> assumption
  have w052568 : v081207 w u * f670928 D w u ≠ 0 := ne_zero_pow (by norm_num) (left_ne_zero_of_mul hT)
  have w863007 : v081207 w u ≠ 0 := left_ne_zero_of_mul w052568
  have w371983 : f670928 D w u ≠ 0 := right_ne_zero_of_mul w052568
  have w800745 : w541482 D w δ u ≠ 0 := ne_zero_pow (by norm_num) (right_ne_zero_of_mul hT)
  have w901503 : w541482 D w δ u = w ((∏ i, u i) * w793085 D δ u ^ 7) * n746359 w u ^ 3 := by
    simp only [w439130.w559789.w541482, hN, ↓reduceIte]
  have w513829 : w (w793085 D δ u) ≠ 0 := by
    intro h0; apply w800745; rw [w901503, map_mul, map_pow, h0]; simp
  have w728137 : w (∏ i, u i) = w (u 1) ^ 2 * w (u 3) ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, e0, e2, pow_two, pow_two]; ac_rfl
  have w241212 : w553964 (v081207 w u) = w553964 (w (u 1)) + w553964 (w (u 3)) - 2 * w553964 (n746359 w u) := by
    rw [w890153, w093418 (mul_ne_zero hx hy) (pow_ne_zero _ w990699), w309752 hx hy,
      w814998 w990699]; push_cast; ring
  have w858624 : w553964 (w541482 D w δ u) = 2 * w553964 (w (u 1)) + 2 * w553964 (w (u 3)) +
      7 * w553964 (w (w793085 D δ u)) + 3 * w553964 (n746359 w u) := by
    rw [w901503, map_mul, w728137, map_pow,
      w309752 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)) (pow_ne_zero _ w513829))
        (pow_ne_zero _ w990699),
      w309752 (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy)) (pow_ne_zero _ w513829),
      w309752 (pow_ne_zero _ hx) (pow_ne_zero _ hy), w814998 hx, w814998 hy, w814998 w513829, w814998 w990699]
    push_cast; ring
  have w864910 : w553964 ((v081207 w u * f670928 D w u) ^ 6 * w541482 D w δ u ^ 8) =
      6 * w553964 (v081207 w u) + 6 * w553964 (f670928 D w u) + 8 * w553964 (w541482 D w δ u) := by
    rw [w309752 (pow_ne_zero _ w052568) (pow_ne_zero _ w800745), w814998 w052568, w814998 w800745,
      w309752 w863007 w371983]; push_cast; ring
  have w614402 : w553964 (w541482 D w δ u) ≤ w553964 (v081207 w u) + w553964 (f670928 D w u) := by
    rw [← w309752 w863007 w371983]; exact w693358 w800745 w052568 hjs.le
  have w062400 : w553964 (w (u 0 + u 1)) < w553964 (w (u 1)) :=
    w318107 hb hx (by rw [w088828, w088828]) hb1
  have w313659 : w553964 (w (u 0 + u 1)) < w553964 (w (u 3)) :=
    w318107 hb hy (by rw [w088828, w088828]) w924906
  have w403622 : w553964 (n746359 w u) = w553964 (w (u 1)) ∨ w553964 (n746359 w u) = w553964 (w (u 3)) := by
    rcases hA with h | h <;> rw [h] <;> simp
  have w655171 : w553964 (w (u 1)) ≤ w553964 (n746359 w u) := w693358 hx w990699 w576147
  have w383396 : w553964 (w (u 3)) ≤ w553964 (n746359 w u) := w693358 hy w990699 w536535
  have w881154 : w ((u 0 + u 1) / (u 1 * u 3) * v407895 D (u 1 / u 3)) < w (w793085 D δ u) := by
    by_contra hc; replace hc := not_lt.mp hc
    have ho : w (v407895 D (u 1 / u 3)) ≠ 0 := by
      intro h0; apply w513829; rw [map_mul, h0, mul_zero] at hc; exact le_zero_iff.mp hc
    have hpp : pp D w u 1 3 ≤ f670928 D w u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3))
    have w289198 : w (u 1 * u 3 * v407895 D (u 1 / u 3) ^ 7) ≠ 0 := by
      rw [map_mul, map_mul, map_pow]
      exact mul_ne_zero (mul_ne_zero hx hy) (pow_ne_zero _ ho)
    have w532263 : w553964 (pp D w u 1 3) = w553964 (w (u 1)) + w553964 (w (u 3)) +
        7 * w553964 (w (v407895 D (u 1 / u 3))) - 2 * w553964 (n746359 w u) := by
      unfold pp
      rw [w093418 w289198 (pow_ne_zero _ w990699), map_mul, map_mul, map_pow,
        w309752 (mul_ne_zero hx hy) (pow_ne_zero _ ho), w309752 hx hy, w814998 ho, w814998 w990699]
      push_cast; ring
    have l1 := w693358 (by unfold pp; exact div_ne_zero w289198 (pow_ne_zero _ w990699)) w371983 hpp
    have hM : w ((u 0 + u 1) / (u 1 * u 3) * v407895 D (u 1 / u 3)) ≠ 0 := by
      rw [map_mul, Valuation.map_div, map_mul]
      exact mul_ne_zero (div_ne_zero hb (mul_ne_zero hx hy)) ho
    have w234606 : w553964 (w ((u 0 + u 1) / (u 1 * u 3) * v407895 D (u 1 / u 3))) =
        w553964 (w (u 0 + u 1)) - w553964 (w (u 1)) - w553964 (w (u 3)) + w553964 (w (v407895 D (u 1 / u 3))) := by
      rw [map_mul, Valuation.map_div, map_mul, w309752 (div_ne_zero hb (mul_ne_zero hx hy)) ho,
        w093418 hb (mul_ne_zero hx hy), w309752 hx hy]; ring
    have w079641 := w693358 w513829 hM hc
    have w846707 : (w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / v081207 w u ^ 5 ≠ 0 :=
      div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero hb w990699)) (pow_ne_zero _ w371983))
        (pow_ne_zero _ w863007)
    have w891295 : w553964 (((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / v081207 w u ^ 5) ^ 7) =
        7 * (7 * (w553964 (w (u 0 + u 1)) - w553964 (n746359 w u)) + 2 * w553964 (f670928 D w u) - 5 * w553964 (v081207 w u)) := by
      rw [w814998 w846707, w093418 (mul_ne_zero (pow_ne_zero _ (div_ne_zero hb w990699))
        (pow_ne_zero _ w371983)) (pow_ne_zero _ w863007),
        w309752 (pow_ne_zero _ (div_ne_zero hb w990699)) (pow_ne_zero _ w371983),
        w814998 (div_ne_zero hb w990699), w814998 w371983, w814998 w863007, w093418 hb w990699]
      push_cast; ring
    have hlt : (v081207 w u * f670928 D w u) ^ 6 * w541482 D w δ u ^ 8 <
        ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / v081207 w u ^ 5) ^ 7 := by
      apply w982526 (pow_ne_zero _ w846707)
      rw [w864910, w891295, w858624, w241212]
      rw [w241212] at w614402
      rcases w403622 with h | h <;> linarith
    exact absurd w038255 (not_lt.mpr hlt.le)
  refine ⟨w881154, ?_⟩
  by_contra hc; replace hc := not_lt.mp hc
  have h3 := hu.ne 3
  have h1 := hu.ne 1
  have w254759 := hu.off 0 1 (by decide)
  have w706330 : D ((u 0 + u 1) / u 3) = -D (u 2 / u 3) := by
    rw [show (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 by field_simp; linear_combination hs]
    rw [map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have w439442 : D ((u 0 + u 1) / u 3) =
      D (u 1 / u 3) * (u 0 / u 1 + 1) + u 1 / u 3 * D (u 0 / u 1) := by
    rw [show (u 0 + u 1) / u 3 = u 1 / u 3 * (u 0 / u 1 + 1) by field_simp]
    rw [Derivation.leibniz, map_add, Derivation.map_one_eq_zero, add_zero, smul_eq_mul,
      smul_eq_mul]; ring
  have w745021 : (u 0 + u 1) / (u 1 * u 3) * v407895 D ((u 0 + u 1) / u 3) = -(D (u 2 / u 3) / u 1) := by
    unfold v407895; rw [w706330]; field_simp
  have w914469 : (u 0 + u 1) / (u 1 * u 3) * v407895 D ((u 0 + u 1) / u 3) =
      (u 0 + u 1) / (u 1 * u 3) * v407895 D (u 1 / u 3) + D (u 0 / u 1) / u 3 := by
    unfold v407895; rw [w439442]; field_simp
  have hM3 : w ((u 0 + u 1) / (u 1 * u 3) * v407895 D ((u 0 + u 1) / u 3)) ≤
      w (D (u 0 / u 1) / u 3) := by
    have hle := Valuation.map_add w ((u 0 + u 1) / (u 1 * u 3) * v407895 D (u 1 / u 3))
      (D (u 0 / u 1) / u 3)
    rw [← w914469] at hle
    rcases max_choice (w ((u 0 + u 1) / (u 1 * u 3) * v407895 D (u 1 / u 3)))
      (w (D (u 0 / u 1) / u 3)) with h | h
    · rw [h] at hle; exact absurd (lt_of_lt_of_le w881154 (hc.trans hle)) (lt_irrefl _)
    · rwa [h] at hle
  have hc3 := hc.trans hM3
  rw [w745021, Valuation.map_neg, Valuation.map_div] at hc
  rw [Valuation.map_div] at hc3
  have w306270 : w (D (u 2 / u 3)) ≠ 0 := by
    intro h0; apply w513829; rw [h0, zero_div] at hc; exact le_zero_iff.mp hc
  have w682478 : w (D (u 0 / u 1)) ≠ 0 := by
    intro h0; apply w513829; rw [h0, zero_div] at hc3; exact le_zero_iff.mp hc3
  have w191182 : w (v407895 D (u 0 / u 1)) = w (D (u 0 / u 1)) := by
    unfold v407895; rw [Valuation.map_div, Valuation.map_div, e0, div_self hx, div_one]
  have w419661 : w (v407895 D (u 2 / u 3)) = w (D (u 2 / u 3)) := by
    unfold v407895; rw [Valuation.map_div, Valuation.map_div, e2, div_self hy, div_one]
  have w627721 : w (u 0 * u 1 * v407895 D (u 0 / u 1) ^ 7) = w (u 1) ^ 2 * w (D (u 0 / u 1)) ^ 7 := by
    rw [map_mul, map_mul, map_pow, w191182, e0, pow_two]
  have w131753 : w (u 2 * u 3 * v407895 D (u 2 / u 3) ^ 7) = w (u 3) ^ 2 * w (D (u 2 / u 3)) ^ 7 := by
    rw [map_mul, map_mul, map_pow, w419661, e2, pow_two]
  have w248954 : pp D w u 0 1 = w (u 1) ^ 2 * w (D (u 0 / u 1)) ^ 7 / n746359 w u ^ 2 := by
    unfold pp; rw [w627721]
  have w959590 : pp D w u 2 3 = w (u 3) ^ 2 * w (D (u 2 / u 3)) ^ 7 / n746359 w u ^ 2 := by
    unfold pp; rw [w131753]
  have w482504 : pp D w u 0 1 ≠ 0 := by
    rw [w248954]; exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ w682478))
      (pow_ne_zero _ w990699)
  have w272470 : pp D w u 2 3 ≠ 0 := by
    rw [w959590]; exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ w306270))
      (pow_ne_zero _ w990699)
  have w094428 : w553964 (pp D w u 0 1) =
      2 * w553964 (w (u 1)) + 7 * w553964 (w (D (u 0 / u 1))) - 2 * w553964 (n746359 w u) := by
    rw [w248954, w093418 (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ w682478))
      (pow_ne_zero _ w990699), w309752 (pow_ne_zero _ hx) (pow_ne_zero _ w682478), w814998 hx,
      w814998 w682478, w814998 w990699]; push_cast; ring
  have w265544 : w553964 (pp D w u 2 3) =
      2 * w553964 (w (u 3)) + 7 * w553964 (w (D (u 2 / u 3))) - 2 * w553964 (n746359 w u) := by
    rw [w959590, w093418 (mul_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ w306270))
      (pow_ne_zero _ w990699), w309752 (pow_ne_zero _ hy) (pow_ne_zero _ w306270), w814998 hy,
      w814998 w306270, w814998 w990699]; push_cast; ring
  have w020070 : pp D w u 0 1 ≤ o153732 D w u := le_max_left _ _
  have w247512 : pp D w u 2 3 ≤ o153732 D w u := le_max_right _ _
  have w187728 : o153732 D w u ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr w482504) w020070)
  have w521803 := w693358 w482504 w187728 w020070
  have w183382 := w693358 w272470 w187728 w247512
  have lc := w693358 w513829 (div_ne_zero w306270 hx) hc
  have w250052 := w693358 w513829 (div_ne_zero w682478 hy) hc3
  rw [w093418 w306270 hx] at lc
  rw [w093418 w682478 hy] at w250052
  have w221876 : f670928 D w u * o153732 D w u ≠ 0 := mul_ne_zero w371983 w187728
  have lR : w553964 ((f670928 D w u * o153732 D w u) ^ 7) = 7 * (w553964 (f670928 D w u) + w553964 (o153732 D w u)) := by
    rw [w814998 w221876, w309752 w371983 w187728]; push_cast; ring
  have w914858 : w875373 (n746359 w u) = 0 := w296888 _ _ (fun i _ => w088828 _)
  have w393296 : ∀ i j, w875373 (pp D w u i j) = 0 := fun i j =>
    w862679 (w088828 _) (w763886 w914858 2)
  have w666567 : w875373 (f670928 D w u) = 0 := w296888 _ _ (fun c _ => w393296 c.1 c.2)
  have w301971 : w875373 (o153732 D w u) = 0 := w439971 (w393296 0 1) (w393296 2 3)
  have w890458 : w875373 (v081207 w u) = 0 := w862679 (w630909
    (w439971 (w088828 _) (w088828 _)) (w439971 (w088828 _) (w088828 _))) w914858
  have w559543 : w875373 (w541482 D w δ u) = 0 := by
    rw [w901503]; exact w392403 (w088828 _) (w763886 w914858 3)
  have hlt := w318107 (pow_ne_zero _ w221876) hT
    (by rw [w763886 (w392403 w666567 w301971),
      w392403 (w763886 (w392403 w890458 w666567) 6)
        (w763886 w559543 8)]) hR
  rw [lR, w864910] at hlt
  rw [w241212] at w614402
  have w815473 : w553964 (w (u 1)) + w553964 (w (u 3)) - 2 * w553964 (n746359 w u) ≤ 0 := by linarith
  have hjn : w553964 (w541482 D w δ u) ≤ w553964 (o153732 D w u) := by
    rw [w858624]; rcases w403622 with h | h <;> linarith
  rw [w241212] at hlt
  nlinarith

theorem w690740 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (hF0 : w702175 S.w579066 S.δ0 q0)
    (hF : ∀ d, w702175 (S.w d) (S.δ d) (q d))
    (w800715 : w135607 D S.w579066 S.δ0 q0 u) (hnn : o153732 D S.w579066 u < f670928 D S.w579066 u) (hN : w623087 D S.w579066 u) :
    ∃ X : F, S.w579066 X = w492462 D S.w579066 S.δ0 u ∧ ∀ d, S.w d X ≤ w492462 D (S.w d) (S.δ d) u := by
  have w694981 : S.w579066 2 < 1 := (w841164 S).1
  obtain ⟨w181890, hjs, hR, w038255⟩ :=
    (hL.2.2.2.2.2 K F D u hu S.w579066 S.δ0 q0 w694981 S.w121116 hF0 w800715 hnn).2.2 hN
  have w221876 : w492462 D S.w579066 S.δ0 u ≠ 0 := (hL.2.1 K F D u hu S.w579066 S.δ0 q0 w694981 S.w121116 hF0).1
  rw [w181890] at w221876 hR w038255
  obtain ⟨hs1, w344415⟩ := w732640 u hu S.w579066 S.δ0 S.w342915 hN w221876 hjs hR w038255
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D S.w579066 u c.1 c.2)
  have hep : f670928 D S.w579066 u = pp D S.w579066 u c.1 c.2 := hc
  have w990699 : ∀ w : Valuation F Γ, n746359 w u ≠ 0 := fun w h0 =>
    (Valuation.ne_zero_iff w).mpr (hu.ne 0)
      (le_zero_iff.mp (h0 ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)))
  refine ⟨(u 1 * u 3 * (u c.1 * u c.2 * v407895 D (u c.1 / u c.2) ^ 7)) ^ 6 *
    ((∏ i, u i) * w793085 D S.δ0 u ^ 7) ^ 8, ?_, fun d => ?_⟩
  · rw [w181890]
    obtain ⟨-, -, -, -, -, w890153⟩ := w701841 u hu S.w579066 hN
    have w901503 : w541482 D S.w579066 S.δ0 u =
        S.w579066 ((∏ i, u i) * w793085 D S.δ0 u ^ 7) * n746359 S.w579066 u ^ 3 := by
      simp only [w439130.w559789.w541482, hN, ↓reduceIte]
    rw [w890153, hep, w901503]
    unfold pp
    rw [w879585 (w990699 _)]
    simp only [map_mul, map_pow]
  · obtain ⟨φ, hφ⟩ := S.compat d
    have h2 : (2 : F) ≠ 0 := by
      rw [show (2 : F) = algebraMap K F 2 from (map_ofNat (algebraMap K F) 2).symm]
      exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
    have w767336 := w832328 u hu S.w579066 S.δ0 (S.δ d) φ h2
      (fun g => by have := hφ g; rwa [Nat.cast_ofNat] at this)
    have w262220 : S.w579066 (w793085 D (S.δ d) u - w793085 D S.δ0 u) < S.w579066 (w793085 D S.δ0 u) :=
      lt_of_le_of_lt w767336 (max_lt hs1 w344415)
    have w632629 : S.w579066 (w793085 D S.δ0 u) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le w262220)
    have w304672 : S.w d (w793085 D S.δ0 u) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((Valuation.ne_zero_iff _).mp w632629)
    have w378363 : S.w d (w793085 D (S.δ d) u - w793085 D S.δ0 u) < S.w d (w793085 D S.δ0 u) := by
      rcases eq_or_ne (w793085 D (S.δ d) u - w793085 D S.δ0 u) 0 with h | h
      · rw [h, map_zero]; exact zero_lt_iff.mpr w304672
      apply w982526 w304672
      rw [S.size, S.size]
      exact w318107 ((Valuation.ne_zero_iff _).mpr h) w632629
        (by rw [S.w342915, S.w342915]) w262220
    have w602171 : S.w d (w793085 D (S.δ d) u) = S.w d (w793085 D S.δ0 u) := by
      have : w793085 D (S.δ d) u = w793085 D S.δ0 u + (w793085 D (S.δ d) u - w793085 D S.δ0 u) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left _ w378363]
    obtain ⟨w528665, -, w070265⟩ := w002339 hL u hu S q0 q hB hF0 hF hnn d
    have w901503 : w541482 D (S.w d) (S.δ d) u =
        S.w d ((∏ i, u i) * w793085 D (S.δ d) u ^ 7) * n746359 (S.w d) u ^ 3 := by
      simp only [w439130.w559789.w541482, w070265 hN, ↓reduceIte]
    rw [w528665]
    refine le_trans ?_ (le_max_of_le_right (le_max_left _ _))
    rw [w901503]
    calc S.w d ((u 1 * u 3 * (u c.1 * u c.2 * v407895 D (u c.1 / u c.2) ^ 7)) ^ 6 *
          ((∏ i, u i) * w793085 D S.δ0 u ^ 7) ^ 8)
        = (S.w d (u 1) * S.w d (u 3) / n746359 (S.w d) u ^ 2 * pp D (S.w d) u c.1 c.2) ^ 6 *
          (S.w d ((∏ i, u i) * w793085 D (S.δ d) u ^ 7) * n746359 (S.w d) u ^ 3) ^ 8 := by
          unfold pp
          rw [w879585 (w990699 _)]
          simp only [map_mul, map_pow, w602171]
      _ ≤ (v081207 (S.w d) u * f670928 D (S.w d) u) ^ 6 *
          (S.w d ((∏ i, u i) * w793085 D (S.δ d) u ^ 7) * n746359 (S.w d) u ^ 3) ^ 8 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (w679650 u (S.w d))
            (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
              (Finset.mem_univ c))) 6) le_rfl

theorem w247044 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : v895175 p K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.w579066 (algebraMap K F c) := by
  rcases eq_or_ne (algebraMap K F c) 0 with h | h
  · rw [h, map_zero, map_zero]
  obtain ⟨x, k, hx⟩ := w177997 _ ((Valuation.ne_zero_iff (S.w d)).mpr h)
  obtain ⟨y, j, hy⟩ := w177997 _ ((Valuation.ne_zero_iff S.w579066).mpr h)
  have h1 := S.const d c
  have h2 := S.w342915 (algebraMap K F c)
  have h3 := S.size d (algebraMap K F c)
  rw [hx, w318744] at h1
  rw [hy, w318744] at h2
  rw [hx, hy, w857264, w857264] at h3
  rw [hx, hy, h3]
  congr 1
  omega

theorem w997357 {F : Type} [Field F] (v : Valuation F Γ) (u : Fin 4 → F)
    (hs : ∑ i, u i = 0) (h0 : v (u 0) < n746359 v u) (h1 : v (u 1) < n746359 v u) :
    v (u 3) = n746359 v u ∧ v (u 2) = n746359 v u ∧ v (u 0 + u 1) < n746359 v u := by
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by
    rw [Fin.sum_univ_four] at hs; linear_combination hs
  have hm : v (u 0 + u 1) < n746359 v u := lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h0 h1)
  have hm' : v (u 2 + u 3) < n746359 v u := by rw [h23, Valuation.map_neg]; exact hm
  have hle : ∀ i, v (u i) ≤ n746359 v u := fun i =>
    Finset.le_sup (f := fun i => v (u i)) (Finset.mem_univ i)
  have h3 : v (u 3) = n746359 v u := by
    by_contra h3
    have w977972 : v (u 3) < n746359 v u := lt_of_le_of_ne (hle 3) h3
    have h2' : v (u 2) < n746359 v u := by
      have e : u 2 = (u 2 + u 3) - u 3 := by ring
      rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hm' w977972)
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (u i))
    have hlt : v (u k) < n746359 v u := by
      fin_cases k
      exacts [h0, h1, h2', w977972]
    exact hlt.ne hk.symm
  refine ⟨h3, ?_, hm⟩
  have e : u 2 = -u 3 + (u 2 + u 3) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, h3]; exact hm'),
    Valuation.map_neg, h3]

theorem w873975 {F : Type} [Field F] (v : Valuation F Γ) (u : Fin 4 → F)
    (h3 : v (u 3) = n746359 v u) (w254759 : max (v (u 0)) (v (u 1)) < n746359 v u) :
    v081207 v u = max (v (u 0)) (v (u 1)) / n746359 v u := by
  unfold v081207
  rw [min_eq_left (w254759.le.trans ((le_of_eq h3.symm).trans (le_max_right _ _)))]

theorem w374253 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (u : Fin 4 → F) (hu : w897359 D u) (i j : Fin 4)
    (h3 : v (u 3) = n746359 v u) (w254759 : max (v (u 0)) (v (u 1)) < n746359 v u)
    (hs : v (u 0 + u 1) = max (v (u 0)) (v (u 1))) :
    v (((u 0 + u 1) * (u i * u j * v407895 D (u i / u j) ^ 7)) ^ 14 / u 3 ^ 42) =
      (v081207 v u * pp D v u i j) ^ 14 ∧
    ((v (u 0 + u 1) / n746359 v u) ^ 7 * f670928 D v u ^ 2 / v081207 v u ^ 5) ^ 7 =
      (v081207 v u * f670928 D v u) ^ 14 := by
  have w890153 : v081207 v u = v (u 0 + u 1) / n746359 v u := by rw [w873975 v u h3 w254759, hs]
  have hN : n746359 v u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have ha : v (u 0 + u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.off 0 1 (by decide))
  have hx : v (u 0 + u 1) / n746359 v u ≠ 0 := div_ne_zero ha hN
  constructor
  · rw [map_div₀, map_pow, map_pow, map_mul, h3, w890153]
    unfold pp
    rw [div_mul_div_comm, div_pow]
    have h42 : (n746359 v u * n746359 v u ^ 2) ^ 14 = n746359 v u ^ 42 := by
      rw [← pow_succ', ← pow_mul]
    rw [h42]
  · rw [w890153]
    have h7 : (v (u 0 + u 1) / n746359 v u) ^ 7 =
        (v (u 0 + u 1) / n746359 v u) ^ 2 * (v (u 0 + u 1) / n746359 v u) ^ 5 := pow_add _ 2 5
    rw [h7, mul_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hx), ← mul_pow, ← pow_mul]

theorem w919082 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {p : ℕ} (S : v895175 p K F D) (d : S.Dir) (u : Fin 4 → F)
    (hu1 : u 1 ≠ 0) (c : K) (hc : S.w579066 (u 0 / u 1 - algebraMap K F c) < 1)
    (w254759 : S.w579066 (u 0) = S.w579066 (u 1)) (w112245 : S.w579066 (u 1) ≤ S.w579066 (u 0 + u 1)) :
    S.w d (u 0 + u 1) = max (S.w d (u 0)) (S.w d (u 1)) := by
  obtain ⟨a, ha⟩ : ∃ a, a = algebraMap K F c := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = u 0 - a * u 1 := ⟨_, rfl⟩
  have w350689 : a + 1 = algebraMap K F (c + 1) := by rw [ha, map_add, map_one]
  have hp0 : 0 < S.w579066 (u 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu1)
  have he0 : S.w579066 e < S.w579066 (u 1) := by
    have h : e = (u 0 / u 1 - a) * u 1 := by rw [he, sub_mul, div_mul_cancel₀ _ hu1]
    rw [h, map_mul, ha]; exact mul_lt_of_lt_one_left hp0 hc
  have hed : S.w d e < S.w d (u 1) := w179395 S d _ _ he0
  have ha0 : S.w579066 a = 1 := by
    have h1 : a * u 1 = u 0 - e := by rw [he]; ring
    have h2 : S.w579066 (a * u 1) = S.w579066 (u 1) := by
      rw [h1, Valuation.map_sub_eq_of_lt_left _ (he0.trans_eq w254759.symm), w254759]
    rw [map_mul] at h2
    exact mul_right_cancel₀ hp0.ne' (h2.trans (one_mul _).symm)
  have w055743 : 1 ≤ S.w579066 (a + 1) := by
    have h1 : (a + 1) * u 1 = (u 0 + u 1) - e := by rw [he]; ring
    have h2 : S.w579066 ((a + 1) * u 1) = S.w579066 (u 0 + u 1) := by
      rw [h1, Valuation.map_sub_eq_of_lt_left _ (he0.trans_le w112245)]
    rw [map_mul] at h2
    rw [← mul_le_mul_iff_left₀ hp0, one_mul, h2]; exact w112245
  have w437290 : S.w d a = 1 := by rw [ha, w247044 S d c, ← ha, ha0]
  have w700477 : 1 ≤ S.w d (a + 1) := by rw [w350689, w247044 S d, ← w350689]; exact w055743
  have w682478 : S.w d (u 0) = S.w d (u 1) := by
    have h1 : u 0 = a * u 1 + e := by rw [he]; ring
    rw [h1, Valuation.map_add_eq_of_lt_left _ (by rw [map_mul, w437290, one_mul]; exact hed),
      map_mul, w437290, one_mul]
  have hsum : S.w d (u 0 + u 1) = S.w d ((a + 1) * u 1) := by
    have h1 : u 0 + u 1 = (a + 1) * u 1 + e := by rw [he]; ring
    rw [h1, Valuation.map_add_eq_of_lt_left _ (by
      rw [map_mul]; exact hed.trans_le ((one_mul _).symm.le.trans (mul_le_mul_left w700477 _)))]
  apply le_antisymm (Valuation.map_add _ _ _)
  rw [w682478, max_self, hsum, map_mul]
  exact (one_mul _).symm.le.trans (mul_le_mul_left w700477 _)

theorem w160030 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (hF0 : w702175 S.w579066 S.δ0 q0)
    (hF : ∀ d, w702175 (S.w d) (S.δ d) (q d))
    (w800715 : w135607 D S.w579066 S.δ0 q0 u) (hnn : o153732 D S.w579066 u < f670928 D S.w579066 u) (hN : ¬ w623087 D S.w579066 u)
    (h12 : max (S.w579066 (u 0)) (S.w579066 (u 1)) < n746359 S.w579066 u)
    (hnb : ¬ (S.w579066 (u 0) = S.w579066 (u 1) ∧ S.w579066 (u 0) < n746359 S.w579066 u ∧
      ∀ c : K, ¬ S.w579066 (u 0 / u 1 - algebraMap K F c) < 1)) :
    ∃ X : F, S.w579066 X = w492462 D S.w579066 S.δ0 u ∧ ∀ d, S.w d X ≤ w492462 D (S.w d) (S.δ d) u := by
  have w372906 : S.w579066 (u 0) < n746359 S.w579066 u := lt_of_le_of_lt (le_max_left _ _) h12
  have w576147 : S.w579066 (u 1) < n746359 S.w579066 u := lt_of_le_of_lt (le_max_right _ _) h12
  obtain ⟨h3, -, hm0⟩ := w997357 S.w579066 u hu.eq w372906 w576147
  have w214862 : S.w579066 (u 0) < S.w579066 (u 3) := w372906.trans_eq h3.symm
  have h13 : S.w579066 (u 1) < S.w579066 (u 3) := w576147.trans_eq h3.symm
  have w112245 : S.w579066 (u 1) ≤ S.w579066 (u 0 + u 1) :=
    not_lt.mp fun h => hN ⟨hnn, h, hm0.trans_eq h3.symm⟩
  have hs0 : S.w579066 (u 0 + u 1) = max (S.w579066 (u 0)) (S.w579066 (u 1)) := by
    rcases lt_or_ge (S.w579066 (u 1)) (S.w579066 (u 0)) with h | h
    · rw [Valuation.map_add_eq_of_lt_left _ h, max_eq_left h.le]
    · rw [max_eq_right h]
      exact le_antisymm ((Valuation.map_add _ _ _).trans (max_eq_right h).le) w112245
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D S.w579066 u c.1 c.2)
  have hep : f670928 D S.w579066 u = pp D S.w579066 u c.1 c.2 := hc
  have hT := (hL.2.2.2.2.2 K F D u hu S.w579066 S.δ0 q0 (w841164 S).1 S.w121116 hF0 w800715 hnn).2.1 hN
  obtain ⟨w961853, -⟩ := w374253 D S.w579066 u hu c.1 c.2 h3 h12 hs0
  refine ⟨((u 0 + u 1) * (u c.1 * u c.2 * v407895 D (u c.1 / u c.2) ^ 7)) ^ 14 / u 3 ^ 42,
    ?_, fun d => ?_⟩
  · rw [w961853, hT.2, hep]
  have w689217 : S.w d (u 3) ≤ n746359 (S.w d) u :=
    Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have w579870 := w179395 S d _ _ w214862
  have w110546 := w179395 S d _ _ h13
  obtain ⟨w658379, -, -⟩ :=
    w997357 (S.w d) u hu.eq (w579870.trans_le w689217) (w110546.trans_le w689217)
  have w402735 : max (S.w d (u 0)) (S.w d (u 1)) < n746359 (S.w d) u := (max_lt w579870 w110546).trans_eq w658379
  have w361782 : S.w d (u 0 + u 1) = max (S.w d (u 0)) (S.w d (u 1)) := by
    rcases lt_trichotomy (S.w579066 (u 0)) (S.w579066 (u 1)) with h | h | h
    · have h' := w179395 S d _ _ h
      rw [Valuation.map_add_eq_of_lt_right _ h', max_eq_right h'.le]
    · obtain ⟨c0, hc0⟩ : ∃ c : K, S.w579066 (u 0 / u 1 - algebraMap K F c) < 1 := by
        by_contra w713276
        push Not at w713276
        exact hnb ⟨h, w372906, fun c => not_lt.mpr (w713276 c)⟩
      exact w919082 S d u (hu.ne 1) c0 hc0 h w112245
    · have h' := w179395 S d _ _ h
      rw [Valuation.map_add_eq_of_lt_left _ h', max_eq_left h'.le]
  obtain ⟨w624778, w038255⟩ := w374253 D (S.w d) u hu c.1 c.2 w658379 w402735 w361782
  obtain ⟨w528665, -, -⟩ := w002339 hL u hu S q0 q hB hF0 hF hnn d
  have hpp : pp D (S.w d) u c.1 c.2 ≤ f670928 D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ c)
  rw [w624778, w528665]
  unfold w439130.w559789.w450672
  refine le_max_of_le_left (le_max_of_le_right (le_of_le_of_eq ?_ w038255.symm))
  exact pow_le_pow_left' (mul_le_mul_right hpp _) 14

theorem w911323 {ι : Type} [Fintype ι] (f : ι → Γ) (σ : Perm ι) :
    Finset.univ.sup (f ∘ σ) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := f ∘ σ) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem w791929 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u :=
  w911323 (fun i => w (u i)) σ

theorem w218097 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [w791929]; rfl

theorem w810113 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : f670928 D w (u ∘ σ) = f670928 D w u := by
  unfold f670928
  simp only [w218097]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using h

theorem w308930 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) :
    o153732 D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = o153732 D w u := by
  unfold o153732
  rw [w218097, w218097]
  have s0 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have s1 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have s2 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 2 = 0 := by decide
  have w624511 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  rw [s0, s1, s2, w624511]
  exact max_comm _ _

theorem w315036 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) :
    w623087 D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) ↔ w623087 D w u := by
  have hs : u 2 + u 3 = -(u 0 + u 1) := by
    have h := hu.eq
    simp only [Fin.sum_univ_four] at h
    linear_combination h
  have s0 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have s1 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have w624511 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  unfold w623087
  rw [w308930, w810113]
  simp only [Function.comp_apply, s0, s1, w624511]
  rw [hs, Valuation.map_neg]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨a, c, b⟩
  · rintro ⟨a, b, c⟩; exact ⟨a, c, b⟩

theorem w660605 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D)
    (q0 : F → F) (hF0 : w702175 S.w579066 S.δ0 q0) :
    (w135607 D S.w579066 S.δ0 q0 u → w135607 D S.w579066 S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)))) ∧
    ∀ w : Valuation F Γ, n746359 w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = n746359 w u ∧
      o153732 D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = o153732 D w u ∧ f670928 D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = f670928 D w u ∧
      (w623087 D w (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) ↔ w623087 D w u) := by
  refine ⟨fun w800715 => ?_, fun w => ⟨w791929 w u _, w308930 D w u,
    w810113 D w u _, w315036 u hu w⟩⟩
  have hR : w492462 D S.w579066 S.δ0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) = w492462 D S.w579066 S.δ0 u :=
    (hL.2.1 K F D u hu S.w579066 S.δ0 q0 (w841164 S).1 S.w121116 hF0).2.1 _
  unfold w135607 at w800715 ⊢
  intro τ E hE
  have hc : (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) ∘ ⇑τ = u ∘ ⇑((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) * τ) := by
    rw [Equiv.Perm.coe_mul]; rfl
  rw [hc] at hE ⊢
  rw [hR]
  exact w800715 _ E hE

theorem w756699 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    v407895 D (g / h) = v407895 D g - v407895 D h := by
  have e := D.leibniz (g / h) h
  rw [div_mul_cancel₀ g hh] at e
  simp only [smul_eq_mul] at e
  unfold v407895
  rw [e]
  field_simp
  ring

theorem w269431 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (hF0 : w702175 S.w579066 S.δ0 q0)
    (hF : ∀ d, w702175 (S.w d) (S.δ d) (q d))
    (w800715 : w135607 D S.w579066 S.δ0 q0 u) (hnn : o153732 D S.w579066 u < f670928 D S.w579066 u)
    (w254759 : S.w579066 (u 0) = S.w579066 (u 1)) (w372906 : S.w579066 (u 0) < n746359 S.w579066 u)
    (hres : ∀ c : K, ¬ S.w579066 (u 0 / u 1 - algebraMap K F c) < 1) :
    ¬ w623087 D S.w579066 u ∧ S.w579066 (u 3) = n746359 S.w579066 u ∧ S.w579066 (u 2) = n746359 S.w579066 u ∧
      S.w579066 (v407895 D (u 0 / u 1)) < S.w579066 (v407895 D (u 1 / u 3)) ∧ f670928 D S.w579066 u = pp D S.w579066 u 1 3 ∧
      S.w579066 ((v407895 D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2) ^ 14) = w492462 D S.w579066 S.δ0 u := by
  have w713276 := hu.ne
  have h2 : S.w579066 2 < 1 := (w841164 S).1
  obtain ⟨w857782, w944431, -⟩ := hL.2.2.2.2.2 K F D u hu S.w579066 S.δ0 q0 h2 S.w121116 hF0 w800715 hnn
  have w703883 : S.w579066 (u 0 + u 1) = S.w579066 (u 1) := by
    have hc := hres (-1)
    rw [map_neg, map_one, sub_neg_eq_add] at hc
    have e : u 0 / u 1 + 1 = (u 0 + u 1) / u 1 := by field_simp [w713276 1]
    rw [e, map_div₀] at hc
    refine le_antisymm ((S.w579066.map_add _ _).trans (by rw [w254759, max_self])) (not_lt.mp fun h => hc ?_)
    have h1 : S.w579066 (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (w713276 1)
    calc S.w579066 (u 0 + u 1) / S.w579066 (u 1) < S.w579066 (u 1) / S.w579066 (u 1) :=
          div_lt_div_of_pos_right h (zero_lt_iff.mpr h1)
      _ = 1 := div_self h1
  have hN : ¬ w623087 D S.w579066 u := fun h => (lt_irrefl _ (w703883 ▸ h.2.1))
  obtain ⟨w815473, w181890⟩ := w944431 hN
  obtain ⟨i0, -, w802658⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.w579066 (u i))
  have w576147 : S.w579066 (u 1) < n746359 S.w579066 u := w254759 ▸ w372906
  have h23 : S.w579066 (u 2 + u 3) < n746359 S.w579066 u := by
    have e : u 2 + u 3 = -(u 0 + u 1) := by
      have := hu.eq; simp only [Fin.sum_univ_four] at this; linear_combination this
    rw [e, Valuation.map_neg, w703883]; exact w576147
  have w631487 : (Finset.univ.sup fun i => S.w579066 (u i)) = n746359 S.w579066 u := rfl
  rw [w631487] at w802658
  have w298944 : S.w579066 (u 2) = n746359 S.w579066 u ∧ S.w579066 (u 3) = n746359 S.w579066 u := by
    fin_cases i0 <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at w802658
    · exact absurd w802658 (ne_of_gt w372906)
    · exact absurd w802658 (ne_of_gt w576147)
    · refine ⟨w802658.symm, ?_⟩
      have e : u 3 = -u 2 + (u 2 + u 3) := by ring
      rw [e, S.w579066.map_add_eq_of_lt_left (by rw [Valuation.map_neg, ← w802658]; exact h23),
        Valuation.map_neg, ← w802658]
    · refine ⟨?_, w802658.symm⟩
      have e : u 2 = -u 3 + (u 2 + u 3) := by ring
      rw [e, S.w579066.map_add_eq_of_lt_left (by rw [Valuation.map_neg, ← w802658]; exact h23),
        Valuation.map_neg, ← w802658]
  obtain ⟨hu2, hu3⟩ := w298944
  have w595136 : n746359 S.w579066 u ≠ 0 := by rw [← hu3]; exact (Valuation.ne_zero_iff _).mpr (w713276 3)
  have w890153 : v081207 S.w579066 u = S.w579066 (u 1) / n746359 S.w579066 u := by
    unfold v081207; rw [w254759, max_self, hu2, hu3, max_self, min_eq_left w576147.le]
  have hom : ∀ i j, v407895 D (u i / u j) = v407895 D (u i) - v407895 D (u j) := fun i j =>
    w756699 D (w713276 i) (w713276 j)
  have hpp : ∀ i j, pp D S.w579066 u i j =
      S.w579066 (u i) * S.w579066 (u j) * S.w579066 (v407895 D (u i) - v407895 D (u j)) ^ 7 / n746359 S.w579066 u ^ 2 := by
    intro i j; unfold pp; rw [hom, map_mul, map_mul, map_pow]
  set x := S.w579066 (v407895 D (u 0) - v407895 D (u 1)) with hx
  set y := S.w579066 (v407895 D (u 2) - v407895 D (u 3)) with hy
  set m := S.w579066 (v407895 D (u 1) - v407895 D (u 3)) with hm
  set Q := max m (max x y) with hQ
  have w643367 : ∀ i, S.w579066 (v407895 D (u i) - v407895 D (u 3)) ≤ Q := by
    intro i
    fin_cases i
    · have e : v407895 D (u 0) - v407895 D (u 3) = (v407895 D (u 0) - v407895 D (u 1)) + (v407895 D (u 1) - v407895 D (u 3)) := by
        ring
      simp only [Fin.zero_eta, Fin.isValue]
      rw [e]
      exact S.w579066.map_add_le ((le_max_left x y).trans (le_max_right _ _)) (le_max_left _ _)
    · exact le_max_left _ _
    · exact (le_max_right x y).trans (le_max_right _ _)
    · simp only [Fin.reduceFinMk, Fin.isValue, sub_self, map_zero]; exact zero_le
  have w516063 : ∀ i j, S.w579066 (v407895 D (u i) - v407895 D (u j)) ≤ Q := by
    intro i j
    have e : v407895 D (u i) - v407895 D (u j) =
        (v407895 D (u i) - v407895 D (u 3)) - (v407895 D (u j) - v407895 D (u 3)) := by ring
    rw [e]; exact S.w579066.map_sub_le (w643367 i) (w643367 j)
  have w168253 : ∀ i j, S.w579066 (u i) * S.w579066 (u j) = S.w579066 (u 1) * n746359 S.w579066 u →
      pp D S.w579066 u i j = v081207 S.w579066 u * S.w579066 (v407895 D (u i) - v407895 D (u j)) ^ 7 := by
    intro i j h
    rw [hpp, h, w890153, mul_div_right_comm, sq, mul_div_mul_right _ _ w595136]
  have hdiag : ∀ i, pp D S.w579066 u i i = 0 := by
    intro i; rw [hpp, sub_self, map_zero, zero_pow (by norm_num), mul_zero, zero_div]
  have hswap : ∀ i j, pp D S.w579066 u i j = pp D S.w579066 u j i := by
    intro i j; rw [hpp, hpp, S.w579066.map_sub_swap, mul_comm (S.w579066 (u i))]
  have hb01 : pp D S.w579066 u 0 1 ≤ max (o153732 D S.w579066 u) (v081207 S.w579066 u * Q ^ 7) :=
    le_max_of_le_left (le_max_left _ _)
  have w865380 : pp D S.w579066 u 2 3 ≤ max (o153732 D S.w579066 u) (v081207 S.w579066 u * Q ^ 7) :=
    le_max_of_le_left (le_max_right _ _)
  have hbc : ∀ i j, S.w579066 (u i) * S.w579066 (u j) = S.w579066 (u 1) * n746359 S.w579066 u →
      pp D S.w579066 u i j ≤ max (o153732 D S.w579066 u) (v081207 S.w579066 u * Q ^ 7) := by
    intro i j h
    rw [w168253 i j h]
    exact le_max_of_le_right (mul_le_mul_right (pow_le_pow_left₀ zero_le (w516063 i j) 7) _)
  have hbound : ∀ i j, pp D S.w579066 u i j ≤ max (o153732 D S.w579066 u) (v081207 S.w579066 u * Q ^ 7) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    all_goals first
      | (rw [hdiag]; exact zero_le)
      | exact hb01
      | exact w865380
      | (rw [hswap]; exact hb01)
      | (rw [hswap]; exact w865380)
      | exact hbc _ _ (by simp only [w254759, hu2, hu3, mul_comm])
  have w972744 : f670928 D S.w579066 u ≤ v081207 S.w579066 u * Q ^ 7 := by
    have h' : f670928 D S.w579066 u ≤ max (o153732 D S.w579066 u) (v081207 S.w579066 u * Q ^ 7) :=
      Finset.sup_le (s := Finset.univ) (f := fun c : Fin 4 × Fin 4 => pp D S.w579066 u c.1 c.2)
        (fun c _ => hbound c.1 c.2)
    rcases le_max_iff.mp h' with h'' | h''
    · exact absurd h'' (not_le.mpr hnn)
    · exact h''
  have w353900 : v081207 S.w579066 u ^ 2 ≤ 1 := by rw [sq]; exact mul_le_one' w815473.le w815473.le
  have w982738 : x ^ 7 < f670928 D S.w579066 u := by
    by_contra h; rw [not_lt] at h
    have w628208 : pp D S.w579066 u 0 1 = v081207 S.w579066 u ^ 2 * x ^ 7 := by
      rw [hx, hpp, w254759, w890153, div_pow, ← sq, mul_div_right_comm]
    have : v081207 S.w579066 u ^ 2 * f670928 D S.w579066 u ≤ o153732 D S.w579066 u :=
      (mul_le_mul_right h _).trans (w628208 ▸ le_max_left _ _)
    exact absurd w857782 (not_lt.mpr this)
  have w466528 : y ^ 7 < f670928 D S.w579066 u := by
    have w603448 : pp D S.w579066 u 2 3 = y ^ 7 := by
      rw [hy, hpp, hu2, hu3, ← sq, mul_div_right_comm, div_self (pow_ne_zero 2 w595136), one_mul]
    calc y ^ 7 = pp D S.w579066 u 2 3 := w603448.symm
      _ ≤ o153732 D S.w579066 u := le_max_right _ _
      _ < v081207 S.w579066 u ^ 2 * f670928 D S.w579066 u := w857782
      _ ≤ f670928 D S.w579066 u := mul_le_of_le_one_left' w353900
  have w800295 : v081207 S.w579066 u * Q ^ 7 ≤ Q ^ 7 := mul_le_of_le_one_left' w815473.le
  have w447802 : max x y < m := by
    by_contra h; rw [not_lt] at h
    have hQ' : Q ≤ max x y := max_le h le_rfl
    rcases le_max_iff.mp hQ' with h' | h'
    · exact absurd (w972744.trans (w800295.trans (pow_le_pow_left₀ zero_le h' 7))) (not_le.mpr w982738)
    · exact absurd (w972744.trans (w800295.trans (pow_le_pow_left₀ zero_le h' 7))) (not_le.mpr w466528)
  have w544475 : Q = m := max_eq_left w447802.le
  have w922401 : pp D S.w579066 u 1 3 = v081207 S.w579066 u * m ^ 7 := w168253 1 3 (by rw [hu3])
  have hep : f670928 D S.w579066 u = pp D S.w579066 u 1 3 := by
    refine le_antisymm ?_ ?_
    · rw [w922401, ← w544475]; exact w972744
    · exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.w579066 u c.1 c.2)
        (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
  refine ⟨hN, hu3, hu2, ?_, hep, ?_⟩
  · rw [hom, hom, ← hx, ← hm]; exact (le_max_left x y).trans_lt w447802
  · rw [w181890, hep, w922401, map_pow, map_mul, map_pow, map_pow, map_div₀, w703883, hu3, ← w890153, hom,
      ← hm]
    congr 1
    rw [sq]
    ac_rfl

theorem w640049 (A m o : Γ) (hA : A ≠ 0) :
    m * A * o ^ 7 / A ^ 2 = m / A * o ^ 7 := by
  rw [div_eq_iff (pow_ne_zero 2 hA), eq_comm]
  have h : m / A * o ^ 7 * A ^ 2 = m * A * o ^ 7 * (A⁻¹ * A) := by
    rw [div_eq_mul_inv, pow_two]; ac_rfl
  rw [h, inv_mul_cancel₀ hA, mul_one]

theorem w207193 (o r : Γ) : (o ^ 7 * r ^ 2) ^ 2 * r ^ 5 = (r * o ^ 7) ^ 2 * r ^ 7 := by
  simp only [pow_succ, pow_zero, one_mul]
  ac_rfl

theorem w563595 (o r e c : Γ) (hc : c ≠ 0) (he : r * o ^ 7 ≤ e) (w652731 : c ≤ r) :
    (o ^ 7 * r ^ 2) ^ 14 ≤ (r ^ 7 * e ^ 2 / c ^ 5) ^ 7 := by
  have h : (o ^ 7 * r ^ 2) ^ 2 ≤ r ^ 7 * e ^ 2 / c ^ 5 := by
    rw [le_div_iff₀ (pow_pos (zero_lt_iff.mpr hc) 5)]
    calc (o ^ 7 * r ^ 2) ^ 2 * c ^ 5 ≤ (o ^ 7 * r ^ 2) ^ 2 * r ^ 5 :=
          mul_le_mul_right (pow_le_pow_left' w652731 5) _
      _ = (r * o ^ 7) ^ 2 * r ^ 7 := w207193 o r
      _ ≤ e ^ 2 * r ^ 7 := mul_le_mul_left (pow_le_pow_left' he 2) _
      _ = r ^ 7 * e ^ 2 := mul_comm _ _
  calc (o ^ 7 * r ^ 2) ^ 14 = ((o ^ 7 * r ^ 2) ^ 2) ^ 7 := by rw [← pow_mul]
    _ ≤ (r ^ 7 * e ^ 2 / c ^ 5) ^ 7 := pow_le_pow_left' h 7

theorem w376456 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    v407895 D (a / c) = v407895 D (a / b) + v407895 D (b / c) := by
  have hab : a / c = a / b * (b / c) := by field_simp
  have h1 : a / b ≠ 0 := div_ne_zero ha hb
  have h2 : b / c ≠ 0 := div_ne_zero hb hc
  unfold v407895
  rw [hab, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring


theorem w451615 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (hF0 : w702175 S.w579066 S.δ0 q0)
    (hF : ∀ d, w702175 (S.w d) (S.δ d) (q d))
    (w800715 : w135607 D S.w579066 S.δ0 q0 u) (hnn : o153732 D S.w579066 u < f670928 D S.w579066 u)
    (w254759 : S.w579066 (u 0) = S.w579066 (u 1)) (w372906 : S.w579066 (u 0) < n746359 S.w579066 u)
    (hres : ∀ c : K, ¬ S.w579066 (u 0 / u 1 - algebraMap K F c) < 1) (d : S.Dir) (hd : ¬ S.w d (u 0 + u 1) < S.w d (u 1)) :
    S.w d ((v407895 D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2) ^ 14) ≤ w492462 D (S.w d) (S.δ d) u := by
  obtain ⟨-, h3, h2, hom, -, -⟩ :=
    w269431 hL u hu S q0 q hB hF0 hF w800715 hnn w254759 w372906 hres
  rw [(w002339 hL u hu S q0 q hB hF0 hF hnn d).1]
  have w713276 := hu.ne
  have hs0 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have w214862 : S.w d (u 0) < S.w d (u 3) := w179395 S d _ _ (by rw [h3]; exact w372906)
  have h13 : S.w d (u 1) < S.w d (u 3) :=
    w179395 S d _ _ (by rw [h3, ← w254759]; exact w372906)
  have w574193 : S.w d (u 0) < S.w d (u 2) := w179395 S d _ _ (by rw [h2]; exact w372906)
  have h12 : S.w d (u 1) < S.w d (u 2) :=
    w179395 S d _ _ (by rw [h2, ← w254759]; exact w372906)
  have w630804 : S.w d (u 0 + u 1) = max (S.w d (u 0)) (S.w d (u 1)) := by
    rcases lt_trichotomy (S.w d (u 0)) (S.w d (u 1)) with h | h | h
    · rw [(S.w d).map_add_eq_of_lt_right h, max_eq_right h.le]
    · exact le_antisymm ((S.w d).map_add _ _) (by rw [max_eq_right h.le]; exact not_lt.mp hd)
    · rw [(S.w d).map_add_eq_of_lt_left h, max_eq_left h.le]
  have w874173 : S.w d (u 0 + u 1) < S.w d (u 3) := by rw [w630804]; exact max_lt w214862 h13
  have w344415 : S.w d (u 0 + u 1) < S.w d (u 2) := by rw [w630804]; exact max_lt w574193 h12
  have h23 : S.w d (u 2) = S.w d (u 3) := by
    have he : u 2 + u 3 = -(u 0 + u 1) := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      linear_combination this
    by_contra h23
    rcases lt_or_gt_of_ne h23 with h | h
    · have h' := (S.w d).map_add_eq_of_lt_right h
      rw [he, Valuation.map_neg] at h'
      exact w874173.ne h'
    · have h' := (S.w d).map_add_eq_of_lt_left h
      rw [he, Valuation.map_neg] at h'
      exact w344415.ne h'
  have hA : n746359 (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · exact w214862.le
      · exact h13.le
      · exact h23.le
      · exact le_rfl
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hu3 : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (w713276 3)
  have w427840 : S.w d (v407895 D (u 0 / u 3)) = S.w d (v407895 D (u 1 / u 3)) := by
    rw [w376456 D (u 0) (u 1) (u 3) (w713276 0) (w713276 1) (w713276 3)]
    exact (S.w d).map_add_eq_of_lt_right (w179395 S d _ _ hom)
  have hpp : ∃ i, S.w d (u i) = S.w d (u 0 + u 1) ∧
      S.w d (v407895 D (u i / u 3)) = S.w d (v407895 D (u 1 / u 3)) := by
    rcases le_or_gt (S.w d (u 0)) (S.w d (u 1)) with h | h
    · exact ⟨1, by rw [w630804, max_eq_right h], rfl⟩
    · exact ⟨0, by rw [w630804, max_eq_left h.le], w427840⟩
  have hep : S.w d (u 0 + u 1) / S.w d (u 3) * S.w d (v407895 D (u 1 / u 3)) ^ 7 ≤
      f670928 D (S.w d) u := by
    obtain ⟨i, hi1, w264240⟩ := hpp
    have hle : pp D (S.w d) u i 3 ≤ f670928 D (S.w d) u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ (i, 3))
    refine le_of_eq_of_le ?_ hle
    rw [← w640049 _ _ _ hu3]
    simp only [pp, map_mul, map_pow, hi1, w264240, hA]
  have hpos : 0 < min (max (S.w d (u 0)) (S.w d (u 1))) (max (S.w d (u 2)) (S.w d (u 3))) :=
    lt_min (lt_of_le_of_lt' (le_max_right _ _)
        (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (w713276 1))))
      (lt_of_le_of_lt' (le_max_right _ _) (zero_lt_iff.mpr hu3))
  have w863007 : v081207 (S.w d) u ≠ 0 := by
    unfold v081207
    rw [hA]
    exact div_ne_zero hpos.ne' hu3
  have w890153 : v081207 (S.w d) u ≤ S.w d (u 0 + u 1) / S.w d (u 3) := by
    unfold v081207
    rw [hA, ← w630804]
    exact (div_le_div_iff_of_pos_right (zero_lt_iff.mpr hu3)).mpr (min_le_left _ _)
  rw [w439130.w559789.w450672]
  refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
  simp only [map_pow, map_mul, map_div₀]
  rw [hA]
  exact w563595 _ _ _ _ w863007 hep w890153

theorem w698101 {a b c : Γ} (hc : c ≠ 0) (h : a < b) : c * a < c * b := by
  by_contra hh
  push Not at hh
  have := mul_le_mul_right hh c⁻¹
  rw [inv_mul_cancel_left₀ hc, inv_mul_cancel_left₀ hc] at this
  exact absurd this (not_le.mpr h)

theorem w263415 {a b c : Γ} (h : a * c < b * c) : a < b := by
  by_contra hh
  push Not at hh
  exact absurd (mul_le_mul_left hh c) (not_le.mpr h)

theorem w057806 {a b : Γ} (h : a < b) : a ^ 2 < b ^ 2 := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rw [pow_two, pow_two]
  exact lt_of_le_of_lt (mul_le_mul_left h.le a) (w698101 hb h)

theorem w688515 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) :=
  inv_eq_of_mul_eq_one_right (by rw [v935861, v433296]; congr 1 <;> ring)

theorem w639903 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a < b) (w088828 : w875373 a = w875373 b) :
    w553964 a < w553964 b := by
  obtain ⟨x, k, rfl⟩ := w177997 a ha
  obtain ⟨y, j, rfl⟩ := w177997 b hb
  simp only [w318744, neg_inj] at w088828
  subst w088828
  simp only [w857264]
  by_contra hc
  push Not at hc
  exact absurd ((w557184 y x k k).mpr (hc.lt_or_eq.imp id fun e => ⟨e, le_rfl⟩)) (not_le.mpr h)

theorem w484665 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (x y : F) : v489398 D δ q x y = v489398 D δ q y x := by
  simp only [v489398, w403562, symbol]; ring

theorem w062683 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : v407895 D (-x) = v407895 D x := by
  simp only [v407895, map_neg, neg_div_neg_eq]

theorem w733277 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v407895 D (x * y) = v407895 D x + v407895 D y := by
  simp only [v407895, Derivation.leibniz, smul_eq_mul]; field_simp; ring

theorem w314436 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w403562 D δ x y = δ x / (2 * x) * v407895 D y - δ y / (2 * y) * v407895 D x := by
  simp only [w403562, symbol, v407895]; field_simp

theorem w760317 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (ha : v090508 2 w δ) :
    δ 0 = 0 := by
  have := ha.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
  exact (Valuation.zero_iff _).mp (le_antisymm this zero_le)

theorem w788087 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (ha : v090508 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have := ha.mul 1 1
  simp only [mul_one, one_mul, map_one] at this
  rwa [sub_self, zero_sub, Valuation.map_neg] at this

theorem w429717 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : v090508 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 := w760317 ha
  have h1 := w788087 ha
  have := ha.add 1 (-1)
  rw [add_neg_cancel, h0, map_one, Valuation.map_neg, map_one, max_self, mul_one] at this
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le _ (by rwa [Valuation.map_neg]) h1

theorem w995474 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : v090508 2 w δ) (h : F) (hh : w h ≤ 1) : w (δ (1 + h) - δ h) ≤ w 2 := by
  have := ha.add 1 h
  rw [map_one, max_eq_left hh, mul_one] at this
  have e : δ (1 + h) - δ h = (δ (1 + h) - δ 1 - δ h) + δ 1 := by ring
  rw [e]
  exact Valuation.map_add_le _ this (w788087 ha)

theorem w221748 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (2 * (x * y)) - δ x / (2 * x) - δ y / (2 * y)) ≤ 1 := by
  have e : δ (x * y) / (2 * (x * y)) - δ x / (2 * x) - δ y / (2 * y) =
      (δ (x * y) - x * δ y - y * δ x) / (2 * (x * y)) := by field_simp; ring
  have hd : w (2 * (x * y)) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (mul_ne_zero h2 (mul_ne_zero hx hy))
  rw [e, map_div₀, div_le_one₀ (zero_lt_iff.mpr hd), map_mul, map_mul]
  exact ha.mul x y

theorem w801497 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ q : F → F) (hap : v090508 2 w δ) (hq : w702175 w δ q)
    (w769049 : ∀ x y z : F, x ≠ 0 → y ≠ 0 → z ≠ 0 →
      w (v489398 D δ q (x * z) y - v489398 D δ q x y - v489398 D δ q z y) ≤
        w 2 * max (size D w δ x y) (size D w δ z y) ^ 2 ∧
      w (v489398 D δ q (-1) y - v407895 D y ^ 2) ≤ w 2 * w (v407895 D y) ^ 2 ∧
      w (v489398 D δ q y y - v407895 D y ^ 2) ≤ w 2 * w (v407895 D y) ^ 2 ∧ (w y ≤ 1 → w (1 + y) = 1 →
        w ((1 + y) ^ 2 * v489398 D δ q x (1 + y) - y ^ 2 * v489398 D δ q x y -
          y * v407895 D x * (v407895 D y - v407895 D x)) ≤
          w 2 * max (w (w403562 D δ x (1 + y))) (w (v407895 D x)) * w (v407895 D x)))
    (U h : F) (hU : U ≠ 0) (hh : h ≠ 0) (h2 : (2 : F) ≠ 0) (w420040 : w h < 1)
    (w234943 : w (1 + h) = 1) (hla : v407895 D U ≠ 0) (h2h : w 2 < w h)
    (hD1 : w (D h) * w (v407895 D U) < w h * w (v407895 D U) ^ 2)
    (w750152 : w (D h) ^ 2 < w h * w (v407895 D U) ^ 2)
    (hneg : w h * w (w403562 D δ U (h * -U)) ^ 2 < w (v407895 D U) ^ 2) :
    w (v489398 D δ q (-U) (U * (1 + h))) = w h * w (v407895 D U) ^ 2 := by
  have w291673 : w h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have w947027 : w (v407895 D U) ≠ 0 := (Valuation.ne_zero_iff _).mpr hla
  have w718718 : (1 + h) ≠ 0 := by
    intro e; rw [e, map_zero] at w234943; exact zero_ne_one w234943
  have w446949 : -U ≠ 0 := neg_ne_zero.mpr hU
  have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have w885396 : w h ≤ 1 := w420040.le
  have w503105 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have w667311 : w h * w (v407895 D U) ^ 2 ≤ w (v407895 D U) ^ 2 := mul_le_of_le_one_left' w885396
  have w785565 : w (D h) ≤ w (v407895 D U) :=
    (lt_of_pow_lt_pow_left' 2 (w750152.trans_le w667311)).le
  have w126279 : w 2 * w (v407895 D U) ^ 2 < w h * w (v407895 D U) ^ 2 := by
    have := w698101 (pow_ne_zero 2 w947027) h2h
    rwa [mul_comm _ (w 2), mul_comm _ (w h)] at this
  have w502788 : w h ^ 2 * w (v407895 D U) ^ 2 < w h * w (v407895 D U) ^ 2 := by
    have := w698101 (mul_ne_zero w291673 (pow_ne_zero 2 w947027)) w420040
    rw [mul_one] at this
    calc w h ^ 2 * w (v407895 D U) ^ 2 = w h * w (v407895 D U) ^ 2 * w h := by rw [pow_two (w h)]; ac_rfl
      _ < _ := this
  have hj : w (h * w403562 D δ U (h * -U)) < w (v407895 D U) := by
    apply lt_of_pow_lt_pow_left' 2
    rw [map_mul, mul_pow]
    calc w h ^ 2 * w (w403562 D δ U (h * -U)) ^ 2 = w h * (w h * w (w403562 D δ U (h * -U)) ^ 2) := by
          rw [pow_two (w h)]; ac_rfl
      _ ≤ w h * w (w403562 D δ U (h * -U)) ^ 2 := mul_le_of_le_one_left' w885396
      _ < _ := hneg
  have w350689 : w (δ (-1) / (2 * -1)) ≤ 1 := by
    rw [map_div₀,
      div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (mul_ne_zero h2 hm1))),
      map_mul, Valuation.map_neg, map_one, mul_one]
    exact w429717 hap
  have eA := w221748 hap h2 hm1 hU
  rw [neg_one_mul] at eA
  have eB := w221748 hap h2 hh w446949
  obtain ⟨c1, hc1⟩ : ∃ c : F, c = δ (-1) / (2 * -1) +
      (δ (-U) / (2 * -U) - δ (-1) / (2 * -1) - δ U / (2 * U)) := ⟨_, rfl⟩
  obtain ⟨c2, w009678⟩ : ∃ c : F, c = c1 +
      (δ (h * -U) / (2 * (h * -U)) - δ h / (2 * h) - δ (-U) / (2 * -U)) := ⟨_, rfl⟩
  have w792323 : w c1 ≤ 1 := by rw [hc1]; exact Valuation.map_add_le _ w350689 eA
  have w679432 : w c2 ≤ 1 := by rw [w009678]; exact Valuation.map_add_le _ w792323 eB
  have w038366 : h * w403562 D δ (-U) h - h * w403562 D δ U (h * -U) = c1 * D h + h * c2 * v407895 D U := by
    rw [w009678, hc1, w314436 D δ h2 w446949 hh, w314436 D δ h2 hU (mul_ne_zero hh w446949),
      w733277 D hh w446949, w062683]
    simp only [v407895]
    field_simp
    ring
  have hM : w (h * w403562 D δ (-U) h - h * w403562 D δ U (h * -U)) ≤ max (w (D h)) (w h * w (v407895 D U)) := by
    rw [w038366]
    apply Valuation.map_add_le
    · rw [map_mul]; exact (mul_le_of_le_one_left' w792323).trans (le_max_left _ _)
    · rw [map_mul, map_mul]
      refine le_trans ?_ (le_max_right _ _)
      calc w h * w c2 * w (v407895 D U) = w c2 * (w h * w (v407895 D U)) := by ac_rfl
        _ ≤ w h * w (v407895 D U) := mul_le_of_le_one_left' w679432
  have w138088 : max (w (D h)) (w h * w (v407895 D U)) ≤ w (v407895 D U) :=
    max_le w785565 (mul_le_of_le_one_left' w885396)
  have hM2 : max (w (D h)) (w h * w (v407895 D U)) ^ 2 < w h * w (v407895 D U) ^ 2 := by
    rcases le_total (w (D h)) (w h * w (v407895 D U)) with hc | hc
    · rw [max_eq_right hc, mul_pow]; exact w502788
    · rw [max_eq_left hc]; exact w750152
  have hT : w (h * w403562 D δ (-U) h) ≤ w (v407895 D U) := by
    have e : h * w403562 D δ (-U) h =
        (h * w403562 D δ (-U) h - h * w403562 D δ U (h * -U)) + h * w403562 D δ U (h * -U) := by ring
    rw [e]; exact Valuation.map_add_le _ (hM.trans w138088) hj.le
  have w944431 : w ((h * w403562 D δ (-U) h) ^ 2) < w h * w (v407895 D U) ^ 2 := by
    have e : (h * w403562 D δ (-U) h) ^ 2 = (h * w403562 D δ U (h * -U)) ^ 2 +
        (2 * (h * w403562 D δ U (h * -U)) * (h * w403562 D δ (-U) h - h * w403562 D δ U (h * -U)) +
          (h * w403562 D δ (-U) h - h * w403562 D δ U (h * -U)) ^ 2) := by ring
    rw [e]
    apply Valuation.map_add_lt
    · rw [Valuation.map_pow, Valuation.map_mul, mul_pow]
      have := w698101 w291673 hneg
      calc w h ^ 2 * w (w403562 D δ U (h * -U)) ^ 2 = w h * (w h * w (w403562 D δ U (h * -U)) ^ 2) := by
            rw [pow_two (w h)]; ac_rfl
        _ < _ := this
    · apply Valuation.map_add_lt
      · rw [Valuation.map_mul w (2 * (h * w403562 D δ U (h * -U))),
          Valuation.map_mul w 2 (h * w403562 D δ U (h * -U))]
        refine lt_of_le_of_lt ?_ w126279
        rw [mul_assoc, pow_two]
        exact mul_le_mul_right (mul_le_mul' hj.le (hM.trans w138088)) _
      · rw [Valuation.map_pow]; exact lt_of_le_of_lt (pow_le_pow_left' hM 2) hM2
  have w683407 : (1 + h) * w403562 D δ (-U) (1 + h) - h * w403562 D δ (-U) h =
      -((δ (1 + h) - δ h) / 2) * v407895 D U := by
    rw [w314436 D δ h2 w446949 w718718, w314436 D δ h2 w446949 hh, w062683]
    simp only [v407895, map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp
    ring
  have hJ1 : w (w403562 D δ (-U) (1 + h)) ≤ w (v407895 D U) := by
    have hd : w ((1 + h) * w403562 D δ (-U) (1 + h) - h * w403562 D δ (-U) h) ≤ w (v407895 D U) := by
      rw [w683407, map_mul, Valuation.map_neg, map_div₀]
      refine mul_le_of_le_one_left' ?_
      rw [div_le_one₀ (zero_lt_iff.mpr w503105)]
      exact w995474 hap h w885396
    have e : (1 + h) * w403562 D δ (-U) (1 + h) =
        ((1 + h) * w403562 D δ (-U) (1 + h) - h * w403562 D δ (-U) h) + h * w403562 D δ (-U) h := by ring
    have := Valuation.map_add_le w hd hT
    rwa [← e, map_mul, w234943, one_mul] at this
  have w112085 : w (w403562 D δ U (-U)) ≤ w (v407895 D U) := by
    have e : w403562 D δ U (-U) = -(c1 * v407895 D U) := by
      rw [hc1, w314436 D δ h2 hU w446949, w062683]; ring
    rw [e, Valuation.map_neg, map_mul]; exact mul_le_of_le_one_left' w792323
  have hom1 : v407895 D (-1 : F) = 0 := by simp [v407895]
  have w531709 : w (w403562 D δ (-1) U) ≤ w (v407895 D U) := by
    rw [w314436 D δ h2 hm1 hU, hom1, mul_zero, sub_zero, map_mul]
    exact mul_le_of_le_one_left' w350689
  have w380577 : w403562 D δ U U = 0 := by simp [w403562, symbol]
  have w485398 : w (w403562 D δ (1 + h) (-U)) ≤ w (v407895 D U) := by
    have e : w403562 D δ (1 + h) (-U) = -w403562 D δ (-U) (1 + h) := by simp only [w403562, symbol]; ring
    rw [e, Valuation.map_neg]; exact hJ1
  have w142655 : w (v407895 D (1 + h)) ≤ w (v407895 D U) := by
    rw [v407895, map_div₀, w234943, div_one, map_add, Derivation.map_one_eq_zero, zero_add]; exact w785565
  have hs1 : max (size D w δ U (-U)) (size D w δ (1 + h) (-U)) ≤ w (v407895 D U) := by
    simp only [size, w062683]
    exact max_le (max_le w112085 (max_le le_rfl le_rfl)) (max_le w485398 (max_le w142655 le_rfl))
  have w344415 : max (size D w δ (-1) U) (size D w δ U U) ≤ w (v407895 D U) := by
    simp only [size, hom1, w380577, map_zero]
    exact max_le (max_le w531709 (max_le zero_le le_rfl)) (max_le zero_le (max_le le_rfl le_rfl))
  have hsq : ∀ m : Γ, m ≤ w (v407895 D U) → w 2 * m ^ 2 < w h * w (v407895 D U) ^ 2 := fun m hm =>
    lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left' hm 2) _) w126279
  have w907947 := (w769049 U (-U) (1 + h) hU w446949 w718718).1
  have w127170 := (w769049 (-1) U U hm1 hU hU).1
  have L2 := (w769049 1 U 1 one_ne_zero hU one_ne_zero).2.1
  have w556393 := (w769049 1 U 1 one_ne_zero hU one_ne_zero).2.2.1
  have w129794 := (w769049 (-U) h 1 w446949 hh one_ne_zero).2.2.2 w885396 w234943
  rw [w062683] at w129794
  have w417174 : (1 + h) ^ 2 * v489398 D δ q (-U) (U * (1 + h)) + h * v407895 D U ^ 2 =
      (h * w403562 D δ (-U) h) ^ 2 + ((1 + h) ^ 2 *
        ((v489398 D δ q (U * (1 + h)) (-U) - v489398 D δ q U (-U) - v489398 D δ q (1 + h) (-U)) +
          (v489398 D δ q (-1 * U) U - v489398 D δ q (-1) U - v489398 D δ q U U) +
          (v489398 D δ q (-1) U - v407895 D U ^ 2) + (v489398 D δ q U U - v407895 D U ^ 2) + 2 * v407895 D U ^ 2) +
        ((1 + h) ^ 2 * v489398 D δ q (-U) (1 + h) - h ^ 2 * v489398 D δ q (-U) h -
          h * v407895 D U * (v407895 D h - v407895 D U)) +
        q (-U) / (-U) ^ 2 * D h ^ 2 + q h * v407895 D U ^ 2 + h * v407895 D U * D h + v407895 D U * D h) := by
    have w032096 : v489398 D δ q (U * (1 + h)) (-U) = v489398 D δ q (-U) (U * (1 + h)) :=
      w484665 D δ q _ _
    have w246440 : v489398 D δ q U (-U) = v489398 D δ q (-1 * U) U := by
      rw [neg_one_mul]; exact w484665 D δ q _ _
    have cc : v489398 D δ q (1 + h) (-U) = v489398 D δ q (-U) (1 + h) :=
      w484665 D δ q _ _
    have cF : v489398 D δ q (-U) h = w403562 D δ (-U) h ^ 2 + q (-U) / (-U) ^ 2 * v407895 D h ^ 2 +
        q h / h ^ 2 * v407895 D U ^ 2 + v407895 D U * v407895 D h := by
      rw [v489398, w062683]
    rw [w032096, w246440, cc, cF]
    simp only [v407895]
    field_simp
    ring
  have hR : w ((1 + h) ^ 2 *
        ((v489398 D δ q (U * (1 + h)) (-U) - v489398 D δ q U (-U) - v489398 D δ q (1 + h) (-U)) +
          (v489398 D δ q (-1 * U) U - v489398 D δ q (-1) U - v489398 D δ q U U) +
          (v489398 D δ q (-1) U - v407895 D U ^ 2) + (v489398 D δ q U U - v407895 D U ^ 2) + 2 * v407895 D U ^ 2) +
        ((1 + h) ^ 2 * v489398 D δ q (-U) (1 + h) - h ^ 2 * v489398 D δ q (-U) h -
          h * v407895 D U * (v407895 D h - v407895 D U)) +
        q (-U) / (-U) ^ 2 * D h ^ 2 + q h * v407895 D U ^ 2 + h * v407895 D U * D h + v407895 D U * D h) <
      w h * w (v407895 D U) ^ 2 := by
    have hb := hsq (w (v407895 D U)) le_rfl
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
      (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_) ?_) ?_
    · rw [map_mul, Valuation.map_pow, w234943, one_pow, one_mul]
      refine lt_of_le_of_lt ?_ hb
      refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
        (Valuation.map_add_le _ ?_ ?_) ?_) ?_) ?_
      · exact w907947.trans (mul_le_mul_right (pow_le_pow_left' hs1 2) _)
      · exact w127170.trans (mul_le_mul_right (pow_le_pow_left' w344415 2) _)
      · exact L2
      · exact w556393
      · rw [map_mul, Valuation.map_pow]
    · refine lt_of_le_of_lt (w129794.trans ?_) hb
      rw [mul_assoc, pow_two]
      exact mul_le_mul_right (mul_le_mul_left (max_le hJ1 le_rfl) _) _
    · simp only [map_mul, map_div₀, Valuation.map_pow]
      refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) w750152
      rw [div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 2 ((Valuation.ne_zero_iff _).mpr w446949)))]
      exact hq.bound (-U)
    · rw [map_mul, Valuation.map_pow]
      refine lt_of_le_of_lt (mul_le_mul_left (hq.bound h) _) ?_
      exact w502788
    · rw [map_mul, map_mul]
      refine lt_of_le_of_lt ?_ hD1
      rw [mul_comm (w (D h))]
      exact mul_le_mul_left (mul_le_of_le_one_left' w885396) _
    · rw [map_mul, mul_comm (w (v407895 D U))]; exact hD1
  have hlead : w ((1 + h) ^ 2 * v489398 D δ q (-U) (U * (1 + h))) = w h * w (v407895 D U) ^ 2 := by
    have e : (1 + h) ^ 2 * v489398 D δ q (-U) (U * (1 + h)) = -(h * v407895 D U ^ 2) +
        ((h * w403562 D δ (-U) h) ^ 2 + ((1 + h) ^ 2 *
        ((v489398 D δ q (U * (1 + h)) (-U) - v489398 D δ q U (-U) - v489398 D δ q (1 + h) (-U)) +
          (v489398 D δ q (-1 * U) U - v489398 D δ q (-1) U - v489398 D δ q U U) +
          (v489398 D δ q (-1) U - v407895 D U ^ 2) + (v489398 D δ q U U - v407895 D U ^ 2) + 2 * v407895 D U ^ 2) +
        ((1 + h) ^ 2 * v489398 D δ q (-U) (1 + h) - h ^ 2 * v489398 D δ q (-U) h -
          h * v407895 D U * (v407895 D h - v407895 D U)) +
        q (-U) / (-U) ^ 2 * D h ^ 2 + q h * v407895 D U ^ 2 + h * v407895 D U * D h + v407895 D U * D h)) := by
      linear_combination w417174
    have w815067 : w (-(h * v407895 D U ^ 2)) = w h * w (v407895 D U) ^ 2 := by
      rw [Valuation.map_neg, map_mul, Valuation.map_pow]
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [w815067]; exact Valuation.map_add_lt _ w944431 hR),
      w815067]
  rwa [map_mul, Valuation.map_pow, w234943, one_pow, one_mul] at hlead

theorem w348987 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (hF0 : w702175 S.w579066 S.δ0 q0)
    (hF : ∀ d, w702175 (S.w d) (S.δ d) (q d))
    (w800715 : w135607 D S.w579066 S.δ0 q0 u) (hnn : o153732 D S.w579066 u < f670928 D S.w579066 u)
    (w254759 : S.w579066 (u 0) = S.w579066 (u 1)) (w372906 : S.w579066 (u 0) < n746359 S.w579066 u)
    (hres : ∀ c : K, ¬ S.w579066 (u 0 / u 1 - algebraMap K F c) < 1) (d : S.Dir) (hd : S.w d (u 0 + u 1) < S.w d (u 1)) :
    S.w d (u 1) * S.w d (v407895 D (u 1 / u 3)) ^ 2 ≤
      S.w d (u 0 + u 1) * S.w d (w403562 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 := by
  obtain ⟨-, w536535, w402470, w901758, -, hXR⟩ :=
    w269431 hL u hu S q0 q hB hF0 hF w800715 hnn w254759 w372906 hres
  have w713276 := hu.ne
  have hAlg := hL.1
  have w752010 := w713276 0
  have w826580 := w713276 1
  have w532648 := w713276 3
  have hw0 : ∀ i, S.w579066 (u i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (w713276 i)
  have hb01 : S.w579066 (u 0 + u 1) = S.w579066 (u 1) := by
    have h1 : S.w579066 (u 0 / u 1) = 1 := by rw [map_div₀, w254759, div_self (hw0 1)]
    have hc := hres (-1)
    rw [map_neg, map_one, sub_neg_eq_add] at hc
    have hle : S.w579066 (u 0 / u 1 + 1) ≤ 1 := Valuation.map_add_le _ h1.le (by rw [map_one])
    have heq : S.w579066 (u 0 / u 1 + 1) = 1 := le_antisymm hle (not_lt.mp hc)
    have e : u 0 + u 1 = (u 0 / u 1 + 1) * u 1 := by
      rw [add_mul, div_mul_cancel₀ _ (w713276 1), one_mul]
    rw [e, map_mul, heq, one_mul]
  have w833967 : S.w579066 (u 1) < S.w579066 (u 2) := by rw [← w254759, w402470]; exact w372906
  have w715515 : S.w579066 (u 0) < S.w579066 (u 2) := by rw [w402470]; exact w372906
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq; rw [Fin.sum_univ_four] at this; linear_combination this
  have w300052 : S.w579066 (v407895 D (u 1 / u 3)) ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le w901758)
  have hla : v407895 D (u 1 / u 3) ≠ 0 := fun e => w300052 (by rw [e, map_zero])
  have w063764 : n746359 S.w579066 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) = n746359 S.w579066 u := by
    unfold n746359
    apply le_antisymm
    · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => S.w579066 (u i)) (Finset.mem_univ _)
    · refine Finset.sup_le fun i _ => ?_
      have := Finset.le_sup (f := fun i => S.w579066 ((u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) i))
        (Finset.mem_univ ((Equiv.swap (0 : Fin 4) 2) i))
      simpa using this
  have w266835 : w293445 D S.w579066 S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2))
      (v674267 D S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) / (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) 0) := by
    refine Or.inr ⟨fun i w451192 => ?_, Or.inl ⟨?_, rfl⟩⟩
    · obtain ⟨-, hN1, hN2⟩ := w451192
      fin_cases i
      · change S.w579066 (u 2 + u 1) < S.w579066 (u 1) at hN1
        rw [Valuation.map_add_eq_of_lt_left _ w833967] at hN1
        exact absurd hN1 (not_lt.mpr w833967.le)
      · change S.w579066 (u 2 + u 0) < S.w579066 (u 0) at hN1
        rw [Valuation.map_add_eq_of_lt_left _ w715515] at hN1
        exact absurd hN1 (not_lt.mpr w715515.le)
      · change S.w579066 (u 2 + u 3) < S.w579066 (u 1) at hN2
        rw [hsum, Valuation.map_neg, hb01] at hN2
        exact lt_irrefl _ hN2
    · show S.w579066 (u 2) = _
      rw [w063764]; exact w402470
  have w290804 := w800715 (Equiv.swap (0 : Fin 4) 2) _ w266835
  have w005399 : v674267 D S.δ0 q0 (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) =
      v489398 D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3) := rfl
  have w733208 : (u ∘ ⇑(Equiv.swap (0 : Fin 4) 2)) 0 = u 2 := rfl
  rw [← hXR, v885041, w005399, w733208] at w290804
  simp only [Function.comp_apply] at w290804
  rw [Equiv.prod_comp (Equiv.swap (0 : Fin 4) 2) u, Fin.prod_univ_four] at w290804
  simp only [map_pow, map_mul, map_div₀, w254759, hb01, w536535, w402470] at w290804
  have w152520 : S.w579066 (v489398 D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3)) < S.w579066 (v407895 D (u 1 / u 3)) ^ 2 := by
    by_contra hc
    push Not at hc
    have hnA : n746359 S.w579066 u ≠ 0 := by rw [← w402470]; exact hw0 2
    have w613953 : S.w579066 (v489398 D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3)) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (pow_ne_zero 2 w300052)) hc)
    obtain ⟨xa, w488808, w986238⟩ := w177997 _ (hw0 1)
    obtain ⟨w698452, w091031, w779527⟩ := w177997 _ hnA
    obtain ⟨xl, kl, el⟩ := w177997 _ w300052
    obtain ⟨xH, w093005, w239445⟩ := w177997 _ w613953
    rw [w986238, w779527, el, w239445] at w290804
    rw [el, w239445] at hc
    simp only [div_eq_mul_inv, w688515, v935861, v231779] at w290804 hc
    rw [← not_le, w557184] at w290804
    rw [w557184] at hc
    apply w290804
    push_cast at hc ⊢
    rcases hc with hc | ⟨hc1, w009678⟩
    · left; linarith
    · right; exact ⟨by linarith, by linarith⟩
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (w713276 1)) (w713276 3)
  have hV : -u 0 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (w713276 0)) (w713276 3)
  have hn := div_ne_zero (w713276 0) (w713276 1)
  have w862544 : v407895 D (-u 1 / u 3) = v407895 D (u 1 / u 3) := by rw [neg_div, w062683]
  have w619027 : v407895 D (-u 0 / u 3) = v407895 D (u 1 / u 3) + v407895 D (u 0 / u 1) := by
    have e : -u 0 / u 3 = -u 1 / u 3 * (u 0 / u 1) := by
      field_simp
      try ring
    rw [e, w733277 D hg hn, w862544]
  have w703700 : S.w579066 (v407895 D (-u 0 / u 3)) ≤ S.w579066 (v407895 D (u 1 / u 3)) := by
    rw [w619027]; exact Valuation.map_add_le _ le_rfl w901758.le
  have w190203 : ∀ x : F, x ≠ 0 → S.w579066 (q0 x / x ^ 2) ≤ 1 := fun x hx => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (pow_ne_zero 2 hx))),
      Valuation.map_pow]
    exact hF0.bound x
  have w771486 : S.w579066 (w403562 D S.δ0 (-u 1 / u 3) (-u 0 / u 3)) ≤ S.w579066 (v407895 D (u 1 / u 3)) := by
    by_contra hc
    push Not at hc
    have w220781 : S.w579066 (q0 (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * v407895 D (-u 0 / u 3) ^ 2 +
        q0 (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * v407895 D (-u 1 / u 3) ^ 2 +
        v407895 D (-u 1 / u 3) * v407895 D (-u 0 / u 3)) ≤ S.w579066 (v407895 D (u 1 / u 3)) ^ 2 := by
      refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
      · rw [map_mul, Valuation.map_pow]
        exact (mul_le_of_le_one_left' (w190203 _ hg)).trans (pow_le_pow_left' w703700 2)
      · rw [map_mul, Valuation.map_pow, w862544]
        exact mul_le_of_le_one_left' (w190203 _ hV)
      · rw [map_mul, w862544, pow_two]
        exact mul_le_mul_right w703700 _
    have hsq := w057806 hc
    have e : v489398 D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3) =
        w403562 D S.δ0 (-u 1 / u 3) (-u 0 / u 3) ^ 2 +
        (q0 (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * v407895 D (-u 0 / u 3) ^ 2 +
        q0 (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * v407895 D (-u 1 / u 3) ^ 2 +
        v407895 D (-u 1 / u 3) * v407895 D (-u 0 / u 3)) := by rw [v489398]; ring
    rw [e, Valuation.map_add_eq_of_lt_left _
      (by rw [Valuation.map_pow]; exact lt_of_le_of_lt w220781 hsq), Valuation.map_pow] at w152520
    exact absurd w152520 (not_lt.mpr hsq.le)
  have w062544 := hAlg.2.2.2 K F D u hu S q0 q hB hF0 hF d (-u 1 / u 3) (-u 0 / u 3) hg hV
  have w240261 : size D S.w579066 S.δ0 (-u 1 / u 3) (-u 0 / u 3) ≤ S.w579066 (v407895 D (u 1 / u 3)) := by
    unfold size; rw [w862544]; exact max_le w771486 (max_le le_rfl w703700)
  have w597482 : S.w579066 (v489398 D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3)) <
      S.w579066 (v407895 D (u 1 / u 3)) ^ 2 := by
    have e : v489398 D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3) =
        (v489398 D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3) -
          v489398 D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3)) +
        v489398 D S.δ0 q0 (-u 1 / u 3) (-u 0 / u 3) := by ring
    rw [e]
    refine Valuation.map_add_lt _ (lt_of_le_of_lt w062544 ?_) w152520
    refine lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left' w240261 2) _) ?_
    have := w698101 (pow_ne_zero 2 w300052) (w841164 S).1
    rwa [mul_one, mul_comm] at this
  obtain ⟨h, hh⟩ : ∃ h : F, h = -(u 0 + u 1) / u 1 := ⟨_, rfl⟩
  have w798896 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have w767044 : h ≠ 0 := by rw [hh]; exact div_ne_zero (neg_ne_zero.mpr w798896) (w713276 1)
  have w382363 : h * u 1 = -(u 0 + u 1) := by rw [hh, div_mul_cancel₀ _ (w713276 1)]
  have w655779 : S.w d (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (w713276 1)
  have w291673 : S.w d h * S.w d (u 1) = S.w d (u 0 + u 1) := by
    rw [← map_mul, w382363, Valuation.map_neg]
  have w420040 : S.w d h < 1 := w263415 (by rw [w291673, one_mul]; exact hd)
  have hu0 : S.w d (u 0) = S.w d (u 1) := by
    have e : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [e]; exact Valuation.map_sub_eq_of_lt_right _ hd
  have w234943 : S.w d (1 + h) = 1 := by
    have e : (1 + h) * u 1 = -u 0 := by rw [add_mul, one_mul, w382363]; ring
    have := congrArg (S.w d) e
    rw [map_mul, Valuation.map_neg, hu0] at this
    exact mul_right_cancel₀ w655779 (this.trans (one_mul _).symm)
  have w103909 : w553964 (S.w d h) = 0 := by
    rw [S.size]
    have : S.w579066 h = 1 := by
      rw [hh, map_div₀, Valuation.map_neg, hb01, div_self (hw0 1)]
    rw [this, w453810]
  have w279899 : (2 : F) ≠ 0 := by
    intro e; have := (w841164 S).2; rw [e, map_zero] at this; simp [w553964] at this
  have h2h : S.w d 2 < S.w d h := by
    apply w982526 ((Valuation.ne_zero_iff _).mpr w767044)
    rw [w103909, S.size]; exact (w841164 S).2
  have w706330 : D h = -(v407895 D (u 0 / u 1) * (u 0 / u 1)) := by
    have e : h = -1 - u 0 / u 1 := by
      rw [hh]; field_simp
      try ring
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, v407895, div_mul_cancel₀ _ hn]; ring
  have hwq : S.w d (u 0 / u 1) = 1 := by rw [map_div₀, hu0, div_self w655779]
  have w669210 : S.w d (D h) = S.w d (v407895 D (u 0 / u 1)) := by
    rw [w706330, Valuation.map_neg, map_mul, hwq, mul_one]
  have w557973 : S.w d (v407895 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hla
  have w180427 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr w767044
  have hnl : v407895 D (u 0 / u 1) ≠ 0 →
      w553964 (S.w d (v407895 D (u 0 / u 1))) < w553964 (S.w d (v407895 D (u 1 / u 3))) := by
    intro w143865
    rw [S.size, S.size]
    exact w639903 ((Valuation.ne_zero_iff _).mpr w143865) w300052 w901758
      (by rw [S.w342915, S.w342915])
  have hD1 : S.w d (D h) * S.w d (v407895 D (u 1 / u 3)) <
      S.w d h * S.w d (v407895 D (u 1 / u 3)) ^ 2 := by
    rw [w669210]
    by_cases w143865 : v407895 D (u 0 / u 1) = 0
    · rw [w143865, map_zero, zero_mul]
      exact zero_lt_iff.mpr (mul_ne_zero w180427 (pow_ne_zero 2 w557973))
    · apply w982526 (mul_ne_zero w180427 (pow_ne_zero 2 w557973))
      rw [w309752 ((Valuation.ne_zero_iff _).mpr w143865) w557973, w309752 w180427 (pow_ne_zero 2 w557973),
        w814998 w557973, w103909]
      have := hnl w143865; push_cast; linarith
  have w750152 : S.w d (D h) ^ 2 < S.w d h * S.w d (v407895 D (u 1 / u 3)) ^ 2 := by
    rw [w669210]
    by_cases w143865 : v407895 D (u 0 / u 1) = 0
    · rw [w143865, map_zero, zero_pow two_ne_zero]
      exact zero_lt_iff.mpr (mul_ne_zero w180427 (pow_ne_zero 2 w557973))
    · apply w982526 (mul_ne_zero w180427 (pow_ne_zero 2 w557973))
      rw [w814998 ((Valuation.ne_zero_iff _).mpr w143865), w309752 w180427 (pow_ne_zero 2 w557973),
        w814998 w557973, w103909]
      have := hnl w143865; push_cast; linarith
  by_contra hgoal
  push Not at hgoal
  have eB : (u 0 + u 1) / u 3 = h * -(u 1 / u 3) := by
    rw [hh]; field_simp
    try ring
  rw [eB] at hgoal
  have hneg : S.w d h * S.w d (w403562 D (S.δ d) (u 1 / u 3) (h * -(u 1 / u 3))) ^ 2 <
      S.w d (v407895 D (u 1 / u 3)) ^ 2 := by
    apply w263415 (c := S.w d (u 1))
    calc S.w d h * S.w d (w403562 D (S.δ d) (u 1 / u 3) (h * -(u 1 / u 3))) ^ 2 * S.w d (u 1)
        = S.w d (u 0 + u 1) * S.w d (w403562 D (S.δ d) (u 1 / u 3) (h * -(u 1 / u 3))) ^ 2 := by
          rw [← w291673]; ac_rfl
      _ < _ := hgoal
      _ = _ := mul_comm _ _
  have w359813 := w801497 (D := D) (S.w d) (S.δ d) (q d) (S.ap d) (hF d)
    (hAlg.2.1 K F D u hu (S.w d) (S.δ d) (q d) (w280035 S d) (S.ap d) (hF d))
    (u 1 / u 3) h (div_ne_zero (w713276 1) (w713276 3)) w767044 w279899 w420040 w234943 hla h2h hD1 w750152 hneg
  have eg : -(u 1 / u 3) = -u 1 / u 3 := (neg_div _ _).symm
  have w951878 : u 1 / u 3 * (1 + h) = -u 0 / u 3 := by
    rw [hh]; field_simp
    try ring
  rw [eg, w951878] at w359813
  have w569949 : S.w d h * S.w d (v407895 D (u 1 / u 3)) ^ 2 ≠ 0 := mul_ne_zero w180427 (pow_ne_zero 2 w557973)
  have hY : v489398 D (S.δ d) (q d) (-u 1 / u 3) (-u 0 / u 3) ≠ 0 := by
    intro e; rw [e, map_zero] at w359813; exact w569949 w359813.symm
  have hlt := w639903 ((Valuation.ne_zero_iff _).mpr hY) (pow_ne_zero 2 w300052) w597482
    (by rw [← Valuation.map_pow, S.w342915, S.w342915])
  have w106592 := congrArg w553964 w359813
  rw [w309752 w180427 (pow_ne_zero 2 w557973), w103909, zero_add, S.size, ← Valuation.map_pow, S.size,
    Valuation.map_pow] at w106592
  linarith

theorem w643412 (x y : ℝ) (k j : ℤ) : mk x k / mk y j = mk (x - y) (k - j) := by
  unfold mk; rw [← WithZero.coe_div, ← ofAdd_sub]; rfl

theorem w978060 (a N O b J s e j : Γ) (ha : a ≠ 0) (hN : N ≠ 0) (hb : b ≠ 0)
    (w036682 : a * O ^ 2 ≤ b * J ^ 2) (hs : s = a / N) (he : a * N * O ^ 7 / N ^ 2 ≤ e)
    (hj : j = a * a * N * N * (b * J / (a * N)) ^ 7 * N ^ 3) :
    (O ^ 7 * (b / N) ^ 2) ^ 14 ≤ (s * e) ^ 6 * j ^ 8 := by
  rcases eq_or_ne O 0 with rfl | hO
  · simp
  have w513829 : J ≠ 0 := by
    rintro rfl
    have h0 : a * O ^ 2 = 0 := le_antisymm (by simpa using w036682) zero_le
    rcases mul_eq_zero.mp h0 with h | h
    · exact ha h
    · exact hO ((pow_eq_zero_iff (by norm_num)).mp h)
  calc (O ^ 7 * (b / N) ^ 2) ^ 14 ≤ (s * (a * N * O ^ 7 / N ^ 2)) ^ 6 * j ^ 8 := by
        subst hs hj
        obtain ⟨xa, w488808, rfl⟩ := w177997 a ha
        obtain ⟨w763874, w749756, rfl⟩ := w177997 N hN
        obtain ⟨w726451, w450805, rfl⟩ := w177997 O hO
        obtain ⟨w698452, w091031, rfl⟩ := w177997 b hb
        obtain ⟨w955980, w176867, rfl⟩ := w177997 J w513829
        simp only [v935861, w643412, v231779] at w036682 ⊢
        rw [w557184] at w036682 ⊢
        push_cast at w036682 ⊢
        rcases w036682 with h | ⟨h1, h2⟩
        · left; linarith
        · right; exact ⟨by linarith, by linarith⟩
    _ ≤ (s * e) ^ 6 * j ^ 8 := mul_le_mul' (pow_le_pow_left' (mul_le_mul' le_rfl he) 6) le_rfl

theorem w109991 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (hF0 : w702175 S.w579066 S.δ0 q0)
    (hF : ∀ d, w702175 (S.w d) (S.δ d) (q d))
    (w800715 : w135607 D S.w579066 S.δ0 q0 u) (hnn : o153732 D S.w579066 u < f670928 D S.w579066 u)
    (w254759 : S.w579066 (u 0) = S.w579066 (u 1)) (w372906 : S.w579066 (u 0) < n746359 S.w579066 u)
    (hres : ∀ c : K, ¬ S.w579066 (u 0 / u 1 - algebraMap K F c) < 1) (d : S.Dir) (hd : S.w d (u 0 + u 1) < S.w d (u 1))
    (w036682 : S.w d (u 1) * S.w d (v407895 D (u 1 / u 3)) ^ 2 ≤
      S.w d (u 0 + u 1) * S.w d (w403562 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) :
    S.w d ((v407895 D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2) ^ 14) ≤ w492462 D (S.w d) (S.δ d) u := by
  obtain ⟨w181890, w922959, -⟩ := w002339 hL u hu S q0 q hB hF0 hF hnn d
  obtain ⟨-, h3, -, -, -, -⟩ := w269431 hL u hu S q0 q hB hF0 hF w800715 hnn w254759 w372906 hres
  have w935951 : S.w d (u 1) < S.w d (u 3) :=
    w179395 S d _ _ (by rw [← w254759, h3]; exact w372906)
  have w649788 : S.w d (u 0) = S.w d (u 1) := by
    rcases lt_trichotomy (S.w d (u 0)) (S.w d (u 1)) with h | h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h] at hd; exact absurd hd (lt_irrefl _)
    · exact h
    · rw [Valuation.map_add_eq_of_lt_left _ h] at hd; exact absurd (hd.trans h) (lt_irrefl _)
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have h := hu.eq; rw [Fin.sum_univ_four] at h; linear_combination h
  have w738506 : S.w d (u 2) = S.w d (u 3) := by
    have hlt : S.w d (u 2 + u 3) < S.w d (u 3) := by
      rw [hsum, Valuation.map_neg]; exact hd.trans w935951
    rcases lt_trichotomy (S.w d (u 2)) (S.w d (u 3)) with h | h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h] at hlt; exact absurd hlt (lt_irrefl _)
    · exact h
    · rw [Valuation.map_add_eq_of_lt_left _ h] at hlt; exact absurd (hlt.trans h) (lt_irrefl _)
  have hnA : n746359 (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · unfold n746359; apply Finset.sup_le; intro i _
      fin_cases i <;> simp [w649788, w738506, w935951.le]
    · unfold n746359; exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have w890153 : v081207 (S.w d) u = S.w d (u 1) / S.w d (u 3) := by
    unfold v081207; rw [hnA, w649788, w738506, max_self, max_self, min_eq_left w935951.le]
  have hep : pp D (S.w d) u 1 3 ≤ f670928 D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (1, 3))
  have hpp : S.w d (u 1) * S.w d (u 3) * S.w d (v407895 D (u 1 / u 3)) ^ 7 / S.w d (u 3) ^ 2 ≤
      f670928 D (S.w d) u := by
    refine le_trans (le_of_eq ?_) hep
    unfold pp; rw [hnA]; simp only [map_mul, map_pow]
  have w993545 : w623087 D (S.w d) u := ⟨w922959, hd, hd.trans w935951⟩
  have hjs : w541482 D (S.w d) (S.δ d) u = S.w d (u 1) * S.w d (u 1) * S.w d (u 3) * S.w d (u 3) *
      (S.w d (u 0 + u 1) * S.w d (w403562 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) /
        (S.w d (u 1) * S.w d (u 3))) ^ 7 * S.w d (u 3) ^ 3 := by
    unfold w541482; rw [ite_cond_eq_true _ _ (eq_true w993545), w793085, Fin.prod_univ_four, hnA]
    simp only [map_mul, map_div₀, map_pow, w649788, w738506]
  have ha : S.w d (u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 1)
  have hN : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hb : S.w d (u 0 + u 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.off 0 1 (by decide))
  rw [w181890]; unfold w450672
  refine le_trans ?_ (le_max_of_le_right (le_max_left _ _))
  simp only [map_pow, map_mul, map_div₀]
  exact w978060 (S.w d (u 1)) (S.w d (u 3)) (S.w d (v407895 D (u 1 / u 3)))
    (S.w d (u 0 + u 1)) (S.w d (w403562 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3))) _ _ _
    ha hN hb w036682 w890153 hpp hjs

end w104608

theorem w104608 : w815293 := by
  intro hL K F _ _ _ _ _ D u hu S q0 q hB hF0 hF w800715 hnn
  have w607907 := hL.2.1
  have h0 : S.w579066 2 < 1 := (w104608.w841164 S).1
  have hS0 := w607907 K F D u hu S.w579066 S.δ0 q0 h0 S.w121116 hF0
  have hcont : ∀ d, w553964 (w492462 D (S.w d) (S.δ d) u) = w553964 (w492462 D S.w579066 S.δ0 u) :=
    hL.2.2.1 K F D u hu S q0 q hB hF0 hF
  have hfin : (∃ X : F, S.w579066 X = w492462 D S.w579066 S.δ0 u ∧ ∀ d, S.w d X ≤ w492462 D (S.w d) (S.δ d) u) →
      Sub u S := by
    rintro ⟨X, w966046, w660390⟩
    exact (w104608.w033940 u S X hS0.1 w966046 hcont w660390).1
  have w959524 : ∀ v : Fin 4 → F, w897359 D v → w135607 D S.w579066 S.δ0 q0 v → o153732 D S.w579066 v < f670928 D S.w579066 v →
      S.w579066 (v 0) = S.w579066 (v 1) → S.w579066 (v 0) < n746359 S.w579066 v →
      (∀ c : K, ¬ S.w579066 (v 0 / v 1 - algebraMap K F c) < 1) →
      S.w579066 ((v407895 D (v 1 / v 3) ^ 7 * ((v 0 + v 1) / v 3) ^ 2) ^ 14) = w492462 D S.w579066 S.δ0 v ∧
      ∀ d, S.w d ((v407895 D (v 1 / v 3) ^ 7 * ((v 0 + v 1) / v 3) ^ 2) ^ 14) ≤
        w492462 D (S.w d) (S.δ d) v := by
    intro v w573381 hlv w867565 w254759 w372906 hres
    refine ⟨(w104608.w269431 hL v w573381 S q0 q hB hF0 hF hlv w867565 w254759 w372906 hres).2.2.2.2.2,
      fun d => ?_⟩
    by_cases hd : S.w d (v 0 + v 1) < S.w d (v 1)
    · exact w104608.w109991 hL v w573381 S q0 q hB hF0 hF hlv w867565 w254759 w372906 hres d hd
        (w104608.w348987 hL v w573381 S q0 q hB hF0 hF hlv w867565 w254759 w372906 hres d hd)
    · exact w104608.w451615 hL v w573381 S q0 q hB hF0 hF hlv w867565 w254759 w372906 hres d hd
  have w689599 : ∀ v : Fin 4 → F, w897359 D v → w135607 D S.w579066 S.δ0 q0 v → o153732 D S.w579066 v < f670928 D S.w579066 v →
      ¬ w623087 D S.w579066 v → max (S.w579066 (v 0)) (S.w579066 (v 1)) < n746359 S.w579066 v →
      ∃ X : F, S.w579066 X = w492462 D S.w579066 S.δ0 v ∧ ∀ d, S.w d X ≤ w492462 D (S.w d) (S.δ d) v := by
    intro v w573381 hlv w867565 hN h12
    by_cases hb : S.w579066 (v 0) = S.w579066 (v 1) ∧ S.w579066 (v 0) < n746359 S.w579066 v ∧
        ∀ c : K, ¬ S.w579066 (v 0 / v 1 - algebraMap K F c) < 1
    · exact ⟨_, w959524 v w573381 hlv w867565 hb.1 hb.2.1 hb.2.2⟩
    · exact w104608.w160030 hL v w573381 S q0 q hB hF0 hF hlv w867565 hN h12 hb
  refine ⟨?_, fun hfl w254759 w372906 hres d => ?_⟩
  · by_cases hN : w623087 D S.w579066 u
    · exact hfin (w104608.w690740 hL u hu S q0 q hB hF0 hF w800715 hnn hN)
    rcases w104608.w567984 hL u hu S q0 q hB hF0 hF w800715 hnn hN with h12 | w341115
    · exact hfin (w689599 u hu w800715 hnn hN h12)
    obtain ⟨w355694, w440177⟩ := w104608.w660605 hL u hu S q0 hF0
    have w859935 := w104608.w274894 hu (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))
    have s0 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
    have s1 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
    obtain ⟨hnA, hnn', hep, hNe⟩ := w440177 S.w579066
    obtain ⟨X, w966046, w660390⟩ := w689599 _ w859935 (w355694 w800715) (by rw [hnn', hep]; exact hnn)
      (by rw [hNe]; exact hN) (by simp only [Function.comp_apply, s0, s1, hnA]; exact w341115)
    refine hfin ⟨X, ?_, fun d => ?_⟩
    · rw [w966046]; exact hS0.2.1 _
    · have hd := (w607907 K F D u hu (S.w d) (S.δ d) (q d) (w104608.w280035 S d) (S.ap d)
        (hF d)).2.1 (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))
      rw [← hd]; exact w660390 d
  · obtain ⟨w966046, w660390⟩ := w959524 u hu w800715 hnn w254759 w372906 hres
    have h := (w104608.w033940 u S _ hS0.1 w966046 hcont w660390).2 hfl d
    rw [map_pow, w104608.w650837] at h
    push_cast at h
    omega

end w439130.w559789
