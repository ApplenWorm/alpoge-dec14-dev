import P.M60787

noncomputable section

namespace w439130.w376741

open Classical w439130.w469703 w439130.w057554 IntermediateField


namespace w999448

def w936138 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (c : Fin 4 → F) : F :=
  (c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3)) ^ 2 * (c 0 + c 1) ^ 2 / c 3 ^ 6

theorem w395550 {γ γ' : Γ} (h0 : γ ≠ 0) (h1 : γ' ≠ 0) (hl : w553964 γ = w553964 γ')
    (hle : γ ≤ γ') : w875373 γ' ≤ w875373 γ := by
  unfold w553964 at hl
  unfold w875373
  rw [dif_neg h0] at hl ⊢
  rw [dif_neg h1] at hl ⊢
  have h := (WithZero.unzero_le_unzero h0 h1).2 hle
  have h' : Multiplicative.toAdd (WithZero.unzero h0) ≤
      Multiplicative.toAdd (WithZero.unzero h1) := Multiplicative.toAdd_le.2 h
  rcases Prod.Lex.le_iff.1 h' with h2 | ⟨_, h2⟩
  · exact absurd hl (ne_of_lt h2)
  · linarith

theorem w947639 {γ γ' : Γ} (h0 : γ ≠ 0) (h1 : γ' ≠ 0) (hl : w553964 γ = w553964 γ')
    (ho : w875373 γ = w875373 γ') : γ = γ' := by
  unfold w553964 at hl
  unfold w875373 at ho
  rw [dif_neg h0, dif_neg h1] at hl ho
  rw [← WithZero.coe_unzero h0, ← WithZero.coe_unzero h1]
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by linarith)

theorem w062829 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (g : F) (h : ∀ d, S.w d g ≤ S.w579066 g) : ∀ d, S.w d g = S.w579066 g := by
  intro d
  by_cases hg : g = 0
  · subst hg
    simp
  have hn : ∀ e, S.w e g ≠ 0 := fun e => (Valuation.ne_zero_iff _).2 hg
  have w143865 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hpos : ∀ e, 0 ≤ w875373 (S.w e g) := by
    intro e
    have := w395550 (hn e) w143865 (S.size e g) (h e)
    rw [S.w342915 g] at this
    exact this
  have hfin : Function.HasFiniteSupport fun e => w875373 (S.w e g) := S.fin g
  have w579418 : w875373 (S.w d g) = 0 := by
    have h1 := single_le_finsum d hfin hpos
    rw [S.sum g] at h1
    exact le_antisymm h1 (hpos d)
  exact w947639 (hn d) w143865 (S.size d g) (by rw [w579418, S.w342915 g])

theorem w835995 {γ : Γ} (h : w553964 γ < 0) : γ < 1 := by
  have h0 : γ ≠ 0 := by
    rintro rfl
    simp [w553964] at h
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : w553964 (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 := by
    simp [w553964, h0]
  rw [hl] at h
  rw [WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff]
  left
  simpa using h

theorem w808019 {γ : Γ} (h0 : γ ≠ 0) (w088828 : w875373 γ = 0) (h : γ < 1) : w553964 γ < 0 := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl : w553964 (m : Γ) = (ofLex (Multiplicative.toAdd m)).1 := by
    simp [w553964, h0]
  have ho : (ofLex (Multiplicative.toAdd m)).2 = 0 := by
    have e : w875373 (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
      simp [w875373, h0]
    rw [e] at w088828
    exact neg_eq_zero.mp w088828
  rw [hl]
  rw [WithZero.coe_lt_one, ← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨-, h⟩
  · simpa using h
  · simp [ho] at h

theorem w275047 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) {x y : F} (h : S.w579066 x < S.w579066 y) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  have hy0 : 0 < S.w579066 y := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  have w590547 : 0 < S.w d y := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy)
  by_cases hx : x = 0
  · simpa [hx] using w590547
  have hg : S.w579066 (x / y) < 1 := by
    rw [Valuation.map_div]
    exact (div_lt_one₀ hy0).mpr h
  have hg0 : S.w579066 (x / y) ≠ 0 := (Valuation.ne_zero_iff _).mpr (div_ne_zero hx hy)
  have hlg := w808019 hg0 (S.w342915 _) hg
  rw [← S.size d] at hlg
  have hd := w835995 hlg
  rw [Valuation.map_div] at hd
  exact (div_lt_one₀ w590547).mp hd

theorem w436348 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold n746359
  refine le_antisymm (Finset.sup_le fun k _ => ?_) ?_
  · fin_cases k <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)

theorem w498860 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (hem : e721402 S.w579066 c < 1) :
    e721402 (S.w d) c < 1 ∧ e721402 (S.w d) (w023256 c) = 1 := by
  have w595136 : 0 < n746359 S.w579066 c := by
    rw [w436348]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc 0)))
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have w254759 : max (S.w579066 (c 0)) (S.w579066 (c 1)) < max (S.w579066 (c 2)) (S.w579066 (c 3)) := by
    have h : max (S.w579066 (c 0)) (S.w579066 (c 1)) < n746359 S.w579066 c := (div_lt_one₀ w595136).mp hem
    rw [w436348] at h
    by_contra h'
    rw [max_eq_left (not_lt.mp h')] at h
    exact lt_irrefl _ h
  obtain ⟨j, hj, w061180⟩ : ∃ j, S.w579066 (c j) = max (S.w579066 (c 2)) (S.w579066 (c 3)) ∧
      ∀ v : Valuation F Γ, v (c j) ≤ max (v (c 2)) (v (c 3)) := by
    rcases le_total (S.w579066 (c 2)) (S.w579066 (c 3)) with h | h
    · exact ⟨3, (max_eq_right h).symm, fun v => le_max_right _ _⟩
    · exact ⟨2, (max_eq_left h).symm, fun v => le_max_left _ _⟩
  have w579870 := w275047 S d (x := c 0) (y := c j)
    (by rw [hj]; exact lt_of_le_of_lt (le_max_left _ _) w254759)
  have w110546 := w275047 S d (x := c 1) (y := c j)
    (by rw [hj]; exact lt_of_le_of_lt (le_max_right _ _) w254759)
  have hlt : max (S.w d (c 0)) (S.w d (c 1)) < max (S.w d (c 2)) (S.w d (c 3)) :=
    lt_of_lt_of_le (max_lt w579870 w110546) (w061180 _)
  have w070265 : n746359 (S.w d) c = max (S.w d (c 2)) (S.w d (c 3)) := by
    rw [w436348, max_eq_right hlt.le]
  have hpos : 0 < max (S.w d (c 2)) (S.w d (c 3)) := lt_of_le_of_lt zero_le hlt
  constructor
  · unfold e721402
    rw [w070265]
    exact (div_lt_one₀ hpos).mpr hlt
  · have w532917 : n746359 (S.w d) (w023256 c) = n746359 (S.w d) c := by
      rw [w436348, w436348 (S.w d) c, max_comm]
      simp [w023256]
    unfold e721402
    rw [w532917, w070265]
    simp only [w023256]
    exact div_self hpos.ne'


theorem w950157 (hC : Choice) (hT : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (ha : w897359 D a) (i : Fin 3) (s : Bool)
    (hs : w022940 D S.w579066 S.δ0 (v992182 s (w002935 (algebraMap K F z) i a))) (d : S.Dir) :
    S.w d 2 < 1 ∧ ∃ s', w022940 D (S.w d) (S.δ d) (v992182 s' (w002935 (algebraMap K F z) i a)) ∧
      w486531 D (S.w d) (S.δ d) a (algebraMap K F z) =
        w211410 D (S.w d) (S.δ d) (v992182 s' (w002935 (algebraMap K F z) i a)) ∧
      v676901 D (S.w d) (S.δ d) a (algebraMap K F z) =
        w359541 D (S.w d) (S.δ d) (v992182 s' (w002935 (algebraMap K F z) i a)) ∧
      (e721402 S.w579066 (v992182 s (w002935 (algebraMap K F z) i a)) < 1 → s' = s) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw0 : S.w579066 2 < 1 := by simpa using S.small
  have hw : S.w d 2 < 1 := by
    have h := w275047 S d (x := 2) (y := 1) (by simpa using S.small)
    simpa using h
  obtain ⟨s', hs'⟩ := ((hT K F D S a z 1 hz ha).2 d).2.2 i ⟨s, hs⟩
  obtain ⟨hxi, w841737, -⟩ :=
    (hC K F D (S.w d) (S.δ d) a (algebraMap K F z) hw (S.ap d) hζ ha (i, s')).2 hs'
  refine ⟨hw, s', hs', hxi, w841737, fun hem => ?_⟩
  by_contra w713276
  have hacc : ∀ b : Fin 4 → F, w023256 (w023256 b) = b := by
    intro b
    funext j
    fin_cases j <;> rfl
  have w077111 : v992182 s' (w002935 (algebraMap K F z) i a) =
      w023256 (v992182 s (w002935 (algebraMap K F z) i a)) := by
    cases s <;> cases s' <;> simp [v992182, hacc] at w713276 ⊢
  have w050337 := (hC K F D S.w579066 S.δ0 a (algebraMap K F z) hw0 S.w121116 hζ ha (i, s)).1
  obtain ⟨hlt, heq⟩ := w498860 S d (v992182 s (w002935 (algebraMap K F z) i a)) w050337.ne hem
  have hR : w022940 D (S.w d) (S.δ d) (w023256 (v992182 s (w002935 (algebraMap K F z) i a))) := by
    rw [← w077111]; exact hs'
  unfold w022940 at hR
  split_ifs at hR with h
  · rw [heq] at h
    exact lt_irrefl _ h
  · rw [hacc] at hR
    rw [hR.1] at hlt
    exact lt_irrefl _ hlt

theorem w974709 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    w553964 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  unfold w553964; simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]

theorem w492395 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    w875373 (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  unfold w875373; simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]

theorem w155225 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : w553964 x < w553964 y) : x < y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [w974709, w974709] at h
  rw [WithZero.coe_lt_coe]
  show Multiplicative.toAdd u < Multiplicative.toAdd v
  exact Prod.Lex.lt_iff.2 (Or.inl h)

theorem w059834 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : w553964 x ≤ w553964 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [w974709, w974709]
  rw [WithZero.coe_le_coe] at h
  change Multiplicative.toAdd u ≤ Multiplicative.toAdd v at h
  rcases Prod.Lex.le_iff.1 h with h' | h'
  · exact h'.le
  · exact h'.1.le

theorem w319682 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : w875373 x = w875373 y) (h : x < y) :
    w553964 x < w553964 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [w974709, w974709]
  rw [w492395, w492395, neg_inj] at ho
  rw [WithZero.coe_lt_coe] at h
  change Multiplicative.toAdd u < Multiplicative.toAdd v at h
  rcases Prod.Lex.lt_iff.1 h with h' | h'
  · exact h'
  · exact absurd h'.2 (by rw [ho]; exact lt_irrefl _)

theorem w038147 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w553964 (x * y) = w553964 x + w553964 y := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, w974709, w974709, w974709,
    toAdd_mul, ofLex_add, Prod.fst_add]

theorem w709037 {x : Γ} (hx : x ≠ 0) (n : ℕ) : w553964 (x ^ n) = n * w553964 x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← WithZero.coe_one, w974709]
    rfl
  | succ n ih =>
    rw [pow_succ, w038147 (pow_ne_zero n hx) hx, ih]
    push_cast; ring

theorem w496890 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w553964 (max x y) = max (w553964 x) (w553964 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (w059834 hx hy h)]
  · rw [max_eq_left h, max_eq_left (w059834 hy hx h)]

theorem w725286 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w553964 (min x y) = min (w553964 x) (w553964 y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (w059834 hx hy h)]
  · rw [min_eq_right h, min_eq_right (w059834 hy hx h)]

theorem w937241 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, b j ≠ 0) :
    0 < min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) :=
  lt_min (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w).2 (hb 0))) (le_max_left _ _))
    (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w).2 (hb 2))) (le_max_left _ _))

theorem w494971 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, b j ≠ 0) :
    o097893 w b < v081207 w b ^ 8 ↔
      w (v641011 b) < min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) ^ 8 := by
  have hA : 0 < n746359 w b :=
    lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero w).2 (hb 0)))
      (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
  unfold o097893 v081207
  rw [div_pow]
  exact div_lt_div_iff_of_pos_right (pow_pos hA 8)

theorem w697573 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, b j ≠ 0) :
    w553964 (min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3)))) =
      min (max (w553964 (w (b 0))) (w553964 (w (b 1)))) (max (w553964 (w (b 2))) (w553964 (w (b 3)))) := by
  have h : ∀ j, w (b j) ≠ 0 := fun j => (map_ne_zero w).2 (hb j)
  rw [w725286, w496890 (h 0) (h 1), w496890 (h 2) (h 3)]
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 0)) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (h 2)) (le_max_left _ _))

theorem w233228 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (b : Fin 4 → F) (hb : ∀ j, b j ≠ 0) (h : o097893 S.w579066 b < v081207 S.w579066 b ^ 8)
    (d : S.Dir) : o097893 (S.w d) b < v081207 (S.w d) b ^ 8 := by
  have hM : ∀ w : Valuation F Γ,
      min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) ^ 8 ≠ 0 :=
    fun w => pow_ne_zero 8 (ne_of_gt (w937241 w b hb))
  rw [w494971 _ b hb] at h ⊢
  by_cases hbe : v641011 b = 0
  · rw [hbe, map_zero]
    exact zero_lt_iff.2 (hM _)
  have h0 : S.w579066 (v641011 b) ≠ 0 := (map_ne_zero _).2 hbe
  have hd : S.w d (v641011 b) ≠ 0 := (map_ne_zero _).2 hbe
  obtain ⟨i, hi⟩ : ∃ i, min (max (S.w579066 (b 0)) (S.w579066 (b 1))) (max (S.w579066 (b 2)) (S.w579066 (b 3))) =
      S.w579066 (b i) := by
    rcases max_choice (S.w579066 (b 0)) (S.w579066 (b 1)) with h1 | h1 <;>
    rcases max_choice (S.w579066 (b 2)) (S.w579066 (b 3)) with h2 | h2 <;>
    rcases min_choice (max (S.w579066 (b 0)) (S.w579066 (b 1))) (max (S.w579066 (b 2)) (S.w579066 (b 3))) with
      h3 | h3 <;> rw [h3] <;>
    first | exact ⟨0, h1⟩ | exact ⟨1, h1⟩ | exact ⟨2, h2⟩ | exact ⟨3, h2⟩
  have ho : w875373 (S.w579066 (v641011 b)) =
      w875373 (min (max (S.w579066 (b 0)) (S.w579066 (b 1))) (max (S.w579066 (b 2)) (S.w579066 (b 3))) ^ 8) := by
    rw [hi, ← map_pow, S.w342915, S.w342915]
  have w646646 : ∀ w : Valuation F Γ,
      min (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) ≠ 0 :=
    fun w => ne_of_gt (w937241 w b hb)
  have hl := w319682 h0 (hM _) ho h
  apply w155225 hd (hM _)
  rw [w709037 (w646646 _), w697573 _ b hb] at hl ⊢
  simp only [S.size]
  exact hl

theorem w138892 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : w553964 γ < w553964 γ') :
    γ < γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [w553964, w553964, dif_neg h, dif_neg h', WithZero.unzero_coe, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl hl

theorem w338270 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : w875373 γ = w875373 γ')
    (hlt : γ < γ') : w553964 γ < w553964 γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [w875373, w875373, dif_neg h, dif_neg h', WithZero.unzero_coe, WithZero.unzero_coe] at ho
  rw [w553964, w553964, dif_neg h, dif_neg h', WithZero.unzero_coe, WithZero.unzero_coe]
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at hlt
  rcases hlt with hlt | ⟨-, hlt⟩
  · exact hlt
  · exact absurd (neg_injective ho) hlt.ne

theorem w007904 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : S.w579066 x < S.w579066 y) (d : S.Dir) : S.w d x < S.w d y := by
  apply w138892 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy)
  rw [S.size, S.size]
  exact w338270 (S.w579066.ne_zero_iff.mpr hx) (S.w579066.ne_zero_iff.mpr hy)
    ((S.w342915 x).trans (S.w342915 y).symm) h

theorem w493017 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : v (c 0) < max (v (c 2)) (v (c 3)))
    (h1 : v (c 1) < max (v (c 2)) (v (c 3))) : v (c 2) = v (c 3) := by
  have key : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
  have hb : v (c 2 ^ 8 - c 3 ^ 8) < max (v (c 2)) (v (c 3)) ^ 8 := by
    rw [key]
    calc v (c 0 ^ 8 - c 1 ^ 8) ≤ max (v (c 0 ^ 8)) (v (c 1 ^ 8)) := v.map_sub _ _
      _ < _ := by
        rw [v.map_pow, v.map_pow]
        exact max_lt (pow_lt_pow_left₀ h0 zero_le' (by norm_num))
          (pow_lt_pow_left₀ h1 zero_le' (by norm_num))
  rcases lt_trichotomy (v (c 2)) (v (c 3)) with h | h | h
  · exfalso
    have w376869 : v (c 2 ^ 8) < v (c 3 ^ 8) := by
      rw [v.map_pow, v.map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [v.map_sub_eq_of_lt_right w376869, v.map_pow, max_eq_right h.le] at hb
    exact lt_irrefl _ hb
  · exact h
  · exfalso
    have w376869 : v (c 3 ^ 8) < v (c 2 ^ 8) := by
      rw [v.map_pow, v.map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [v.map_sub_eq_of_lt_left w376869, v.map_pow, max_eq_left h.le] at hb
    exact lt_irrefl _ hb

theorem w929863 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : e721402 S.w579066 c < 1) (d : S.Dir) :
    S.w d (c 3) = n746359 (S.w d) c ∧ S.w d (c 2) = S.w d (c 3) := by
  have hx : ∀ j, S.w579066 (c j) ≠ 0 := fun j => S.w579066.ne_zero_iff.mpr (hc j)
  have hnA : 0 < n746359 S.w579066 c := lt_of_lt_of_le (zero_lt_iff.mpr (hx 3))
    (Finset.le_sup (f := fun i => S.w579066 (c i)) (Finset.mem_univ 3))
  have hm : max (S.w579066 (c 0)) (S.w579066 (c 1)) < n746359 S.w579066 c := by
    have h := hem
    rw [e721402] at h
    exact lt_of_not_ge fun h' => (not_le.mpr h) ((one_le_div₀ hnA).mpr h')
  have hsup : n746359 S.w579066 c ≤
      max (max (S.w579066 (c 0)) (S.w579066 (c 1))) (max (S.w579066 (c 2)) (S.w579066 (c 3))) := by
    unfold n746359
    apply Finset.sup_le
    intro j _
    fin_cases j <;> simp
  have h23 : max (S.w579066 (c 0)) (S.w579066 (c 1)) < max (S.w579066 (c 2)) (S.w579066 (c 3)) := by
    have h := lt_of_lt_of_le hm hsup
    rcases le_total (max (S.w579066 (c 0)) (S.w579066 (c 1))) (max (S.w579066 (c 2)) (S.w579066 (c 3))) with h' | h'
    · rwa [max_eq_right h'] at h
    · rw [max_eq_left h'] at h
      exact absurd h (lt_irrefl _)
  have e0 := w493017 S.w579066 c heq (lt_of_le_of_lt (le_max_left _ _) h23)
    (lt_of_le_of_lt (le_max_right _ _) h23)
  rw [e0, max_self] at h23
  have w702372 : S.w d (c 0) < S.w d (c 3) :=
    w007904 S (hc 0) (hc 3) (lt_of_le_of_lt (le_max_left _ _) h23) d
  have l1 : S.w d (c 1) < S.w d (c 3) :=
    w007904 S (hc 1) (hc 3) (lt_of_le_of_lt (le_max_right _ _) h23) d
  have e := w493017 (S.w d) c heq (lt_of_lt_of_le w702372 (le_max_right _ _))
    (lt_of_lt_of_le l1 (le_max_right _ _))
  refine ⟨le_antisymm (Finset.le_sup (f := fun i => S.w d (c i)) (Finset.mem_univ 3)) ?_, e⟩
  apply Finset.sup_le
  intro j _
  fin_cases j
  · exact w702372.le
  · exact l1.le
  · exact e.le
  · exact le_rfl

theorem w119943 {γ : Γ} (h : γ ≠ 0) : ∃ u : Multiplicative (ℝ ×ₗ ℤ), γ = u := by
  obtain ⟨u, hu⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨u, hu.symm⟩

theorem w870823 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    w553964 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  unfold w553964
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem w662318 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    w875373 (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  unfold w875373
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem w357939 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    w553964 (γ * γ') = w553964 γ + w553964 γ' := by
  obtain ⟨u, rfl⟩ := w119943 h
  obtain ⟨v, rfl⟩ := w119943 h'
  rw [← WithZero.coe_mul, w870823, w870823, w870823,
    toAdd_mul, ofLex_add, Prod.fst_add]

theorem w022135 {γ : Γ} (h : γ ≠ 0) : w553964 γ⁻¹ = -w553964 γ := by
  obtain ⟨u, rfl⟩ := w119943 h
  rw [← WithZero.coe_inv, w870823, w870823, toAdd_inv, ofLex_neg,
    Prod.fst_neg]

theorem w046243 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    w553964 (γ / γ') = w553964 γ - w553964 γ' := by
  rw [div_eq_mul_inv, w357939 h (inv_ne_zero h'), w022135 h',
    sub_eq_add_neg]

theorem w489997 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : w553964 (γ ^ n) = n * w553964 γ := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rw [← WithZero.coe_one, w870823]
    rfl
  | succ n ih =>
    rw [pow_succ, w357939 (pow_ne_zero n h) h, ih]
    push_cast
    ring

theorem w490155 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : γ ≤ γ') :
    w553964 γ ≤ w553964 γ' := by
  obtain ⟨u, rfl⟩ := w119943 h
  obtain ⟨v, rfl⟩ := w119943 h'
  rw [w870823, w870823]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at hl
  rcases hl with hl | hl
  · exact hl.le
  · exact hl.1.le

theorem w475718 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : w553964 γ < w553964 γ') :
    γ < γ' := by
  obtain ⟨u, rfl⟩ := w119943 h
  obtain ⟨v, rfl⟩ := w119943 h'
  rw [w870823, w870823] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl hl

theorem w163076 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : w875373 γ = w875373 γ')
    (hl : γ < γ') : w553964 γ < w553964 γ' := by
  obtain ⟨u, rfl⟩ := w119943 h
  obtain ⟨v, rfl⟩ := w119943 h'
  rw [w870823, w870823]
  rw [w662318, w662318, neg_inj] at ho
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at hl
  rcases hl with hl | hl
  · exact hl
  · exact absurd ho (ne_of_lt hl.2)

theorem w879319 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    w553964 (max γ γ') = max (w553964 γ) (w553964 γ') := by
  rcases le_total γ γ' with hl | hl
  · rw [max_eq_right hl, max_eq_right (w490155 h h' hl)]
  · rw [max_eq_left hl, max_eq_left (w490155 h' h hl)]

theorem w032056 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    w553964 (min γ γ') = min (w553964 γ) (w553964 γ') := by
  rcases le_total γ γ' with hl | hl
  · rw [min_eq_left hl, min_eq_left (w490155 h h' hl)]
  · rw [min_eq_right hl, min_eq_right (w490155 h' h hl)]

theorem w718251 : w553964 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, w870823]
  rfl

theorem w968595 : w875373 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, w662318]
  rfl

theorem w969885 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    w875373 (γ * γ') = w875373 γ + w875373 γ' := by
  obtain ⟨u, rfl⟩ := w119943 h
  obtain ⟨v, rfl⟩ := w119943 h'
  rw [← WithZero.coe_mul, w662318, w662318, w662318,
    toAdd_mul, ofLex_add, Prod.snd_add, neg_add]

theorem w336106 {γ : Γ} (h : γ ≠ 0) : w875373 γ⁻¹ = -w875373 γ := by
  obtain ⟨u, rfl⟩ := w119943 h
  rw [← WithZero.coe_inv, w662318, w662318, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem w970210 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : w875373 γ = 0)
    (ho' : w875373 γ' = 0) : w875373 (γ / γ') = 0 := by
  rw [div_eq_mul_inv, w969885 h (inv_ne_zero h'), w336106 h', ho, ho']
  rfl

theorem w216830 {γ : Γ} (h : γ ≠ 0) (ho : w875373 γ = 0) (n : ℕ) : w875373 (γ ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero, w968595]
  | succ n ih => rw [pow_succ, w969885 (pow_ne_zero n h) h, ih, ho]; rfl

theorem w318996 {γ γ' : Γ} (ho : w875373 γ = 0) (ho' : w875373 γ' = 0) :
    w875373 (max γ γ') = 0 := by
  rcases max_choice γ γ' with h | h <;> rw [h] <;> assumption

theorem w334354 {γ γ' : Γ} (ho : w875373 γ = 0) (ho' : w875373 γ' = 0) :
    w875373 (min γ γ') = 0 := by
  rcases min_choice γ γ' with h | h <;> rw [h] <;> assumption

theorem w297702 {γ γ' : Γ} (h : γ ≠ 0) : max γ γ' ≠ 0 := by
  intro h'
  have := le_max_left γ γ'
  rw [h'] at this
  exact h (le_antisymm this zero_le)

theorem w552445 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) : min γ γ' ≠ 0 := by
  rcases min_choice γ γ' with e | e <;> rw [e] <;> assumption

theorem w318029 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : w553964 (w (x * y)) = w553964 (w x) + w553964 (w y) := by
  rw [map_mul, w357939 ((Valuation.ne_zero_iff w).2 hx)
    ((Valuation.ne_zero_iff w).2 hy)]

theorem w370740 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : w553964 (w (x / y)) = w553964 (w x) - w553964 (w y) := by
  rw [map_div₀, w046243 ((Valuation.ne_zero_iff w).2 hx)
    ((Valuation.ne_zero_iff w).2 hy)]

theorem w927676 {F : Type} [Field F] (w : Valuation F Γ) {x : F} (hx : x ≠ 0)
    (n : ℕ) : w553964 (w (x ^ n)) = n * w553964 (w x) := by
  rw [map_pow, w489997 ((Valuation.ne_zero_iff w).2 hx)]

theorem w242088 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold n746359
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp only [Finset.sup_insert, Finset.sup_singleton]
  rw [max_assoc]
  try rfl

theorem w577991 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w (w023256 c) = n746359 w c := by
  rw [w242088, w242088]
  exact max_comm _ _

theorem w919196 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : D (x ^ 8) = 8 * x ^ 7 * D x := by
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  simp only [Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
  try ring

theorem w600167 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  unfold lam v132842
  field_simp
  try ring

theorem w358468 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0)
    (hbe : c 0 ^ 8 - c 1 ^ 8 ≠ 0) :
    D (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8) =
      2 ^ 3 * (c 0 ^ 7 * v132842 D c 1 0 / (c 1 * v641011 c)) + 2 ^ 3 * (v132842 D c 3 1 / (c 1 * c 3)) := by
  unfold v641011
  rw [Derivation.leibniz_div, map_sub, w919196, w919196,
    w919196]
  simp only [smul_eq_mul]
  unfold v132842
  field_simp
  try ring

theorem w695634 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h3 : c 3 ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hbe : v641011 c ≠ 0) :
    D (v641011 c / c 3 ^ 8) / (v641011 c / c 3 ^ 8) = 2 ^ 3 * c 2 ^ 7 * v132842 D c 3 2 / (c 3 * v641011 c) := by
  have e : v641011 c = c 2 ^ 8 - c 3 ^ 8 := by unfold v641011; linear_combination heq
  rw [e] at hbe ⊢
  rw [Derivation.leibniz_div, map_sub, w919196, w919196]
  simp only [smul_eq_mul]
  unfold v132842
  field_simp
  try ring

theorem w995047 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ' g h - symbol D δ g h =
      (δ' g - δ g - φ * D g) / g * (D h / h) - (δ' h - δ h - φ * D h) / h * (D g / g) := by
  unfold symbol
  field_simp
  try ring

theorem w331099 {F : Type} [Field F] (w : Valuation F Γ) (P ex x Z : F) (hx : x ≠ 0)
    (he : w ex ≤ w 2 * w x) : w (P * (ex / x * Z)) ≤ w (P * 2 * Z) := by
  have hx' : w x ≠ 0 := (Valuation.ne_zero_iff w).2 hx
  have h1 : w ex / w x ≤ w 2 := by
    calc w ex / w x ≤ w 2 * w x / w x := by
          rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' he le_rfl
      _ = w 2 := by rw [mul_div_assoc, div_self hx', mul_one]
  rw [map_mul, map_mul, map_div₀, map_mul, map_mul]
  calc w P * (w ex / w x * w Z) ≤ w P * (w 2 * w Z) :=
        mul_le_mul' le_rfl (mul_le_mul' h1 le_rfl)
    _ = w P * w 2 * w Z := by rw [mul_assoc]

theorem w061384 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (w088828 : ∀ g, w875373 (w g) = 0) (h2 : (2 : F) ≠ 0) (w503105 : w 2 < 1) (hc : ∀ j, c j ≠ 0)
    (hbe : v641011 c ≠ 0) (hp : v132842 D c 0 1 ≠ 0) (hp' : v132842 D c 2 3 ≠ 0) (hX : X ≠ 0)
    (hR : w022940 D w δ c) (hz : w211410 D w δ c = X ^ 2) (hI : o097893 w c < v081207 w c ^ 8) :
    ∃ E : Γ, E ≠ 0 ∧ (∀ i j, w (v132842 D c i j) ≤ E) ∧
      max (w553964 (w (v132842 D c 0 1))) (w553964 (w (v132842 D c 2 3))) + w553964 E - 4 * w553964 (n746359 w c) ≤ w553964 X ∧
      2 * w553964 E + w553964 (w (v641011 c)) - 6 * w553964 (n746359 w c) -
        6 * min (max (w553964 (w (c 0))) (w553964 (w (c 1)))) (max (w553964 (w (c 2))) (w553964 (w (c 3)))) <
        w553964 X ∧
      w553964 (w (v641011 c)) <
        8 * min (max (w553964 (w (c 0))) (w553964 (w (c 1)))) (max (w553964 (w (c 2))) (w553964 (w (c 3)))) := by
  have w573381 : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => (Valuation.ne_zero_iff w).2 hx
  obtain ⟨E, hE⟩ : ∃ E, E = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2) :=
    ⟨_, rfl⟩
  have w525367 : ∀ i j, w (v132842 D c i j) ≤ E := fun i j => by
    rw [hE]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have w076856 : E ≠ 0 := by
    intro h
    have := w525367 0 1
    rw [h] at this
    exact w573381 hp (le_antisymm this zero_le)
  have w646646 : max (w (c 0)) (w (c 1)) ≠ 0 := w297702 (w573381 (hc 0))
  have w595136 : max (w (c 2)) (w (c 3)) ≠ 0 := w297702 (w573381 (hc 2))
  have w579740 : w553964 (max (w (c 0)) (w (c 1))) = max (w553964 (w (c 0))) (w553964 (w (c 1))) :=
    w879319 (w573381 (hc 0)) (w573381 (hc 1))
  have w537313 : w553964 (max (w (c 2)) (w (c 3))) = max (w553964 (w (c 2))) (w553964 (w (c 3))) :=
    w879319 (w573381 (hc 2)) (w573381 (hc 3))
  have w008207 : w875373 (max (w (c 0)) (w (c 1))) = 0 := w318996 (w088828 _) (w088828 _)
  have w194282 : w875373 (max (w (c 2)) (w (c 3))) = 0 := w318996 (w088828 _) (w088828 _)
  have hT : n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) :=
    w242088 w c
  have w404670 : n746359 w c ≠ 0 := by rw [hT]; exact w297702 w646646
  have w132871 : w875373 (n746359 w c) = 0 := by rw [hT]; exact w318996 w008207 w194282
  have w215423 : w553964 (n746359 w c) = max (max (w553964 (w (c 0))) (w553964 (w (c 1))))
      (max (w553964 (w (c 2))) (w553964 (w (c 3)))) := by
    rw [hT, w879319 w646646 w595136, w579740, w537313]
  have w371983 : f670928 D w c ≠ 0 := by
    unfold f670928; rw [← hE]; exact div_ne_zero w076856 (pow_ne_zero _ w404670)
  have hep : w553964 (f670928 D w c) = w553964 E - 2 * w553964 (n746359 w c) := by
    unfold f670928
    rw [← hE, w046243 w076856 (pow_ne_zero _ w404670), w489997 w404670]
    push_cast; ring
  have w187728 : o153732 D w c ≠ 0 := by
    unfold o153732; exact div_ne_zero (w297702 (w573381 hp)) (pow_ne_zero _ w404670)
  have hnn : w553964 (o153732 D w c) =
      max (w553964 (w (v132842 D c 0 1))) (w553964 (w (v132842 D c 2 3))) - 2 * w553964 (n746359 w c) := by
    unfold o153732
    rw [w046243 (w297702 (w573381 hp)) (pow_ne_zero _ w404670),
      w879319 (w573381 hp) (w573381 hp'), w489997 w404670]
    push_cast; ring
  have w942893 : o097893 w c ≠ 0 := by unfold o097893; exact div_ne_zero (w573381 hbe) (pow_ne_zero _ w404670)
  have hnb : w553964 (o097893 w c) = w553964 (w (v641011 c)) - 8 * w553964 (n746359 w c) := by
    unfold o097893
    rw [w046243 (w573381 hbe) (pow_ne_zero _ w404670), w489997 w404670]
    push_cast; ring
  have w545597 : w875373 (o097893 w c) = 0 := by
    unfold o097893
    exact w970210 (w573381 hbe) (pow_ne_zero _ w404670) (w088828 _)
      (w216830 w404670 w132871 _)
  have w863007 : v081207 w c ≠ 0 := by
    unfold v081207; exact div_ne_zero (w552445 w646646 w595136) w404670
  have w030176 : w875373 (v081207 w c) = 0 := by
    unfold v081207
    exact w970210 (w552445 w646646 w595136) w404670
      (w334354 w008207 w194282) w132871
  have w890153 : w553964 (v081207 w c) = min (max (w553964 (w (c 0))) (w553964 (w (c 1))))
      (max (w553964 (w (c 2))) (w553964 (w (c 3)))) - w553964 (n746359 w c) := by
    unfold v081207
    rw [w046243 (w552445 w646646 w595136) w404670,
      w032056 w646646 w595136, w579740, w537313]
  have w304012 : e721402 w c ≠ 0 := by unfold e721402; exact div_ne_zero w646646 w404670
  have w995944 : w875373 (e721402 w c) = 0 := by unfold e721402; exact w970210 w646646 w404670 w008207 w132871
  have w842741 : w553964 (e721402 w c) = max (w553964 (w (c 0))) (w553964 (w (c 1))) - w553964 (n746359 w c) := by
    unfold e721402; rw [w046243 w646646 w404670, w579740]
  have hem : w553964 (e721402 w c) = w553964 (v081207 w c) := by
    unfold w022940 at hR
    split_ifs at hR with h
    · have h1 := w163076 w304012 one_ne_zero (by rw [w995944, w968595]) h
      rw [w718251, w842741, w215423] at h1
      rw [w842741, w890153, w215423]
      rcases le_total (max (w553964 (w (c 0))) (w553964 (w (c 1))))
        (max (w553964 (w (c 2))) (w553964 (w (c 3)))) with hh | hh
      · rw [min_eq_left hh]
      · rw [max_eq_left hh] at h1; linarith
    · have h1 : 1 ≤ e721402 w c := not_lt.1 h
      have w860464 := w490155 one_ne_zero w304012 h1
      rw [w718251, w842741, w215423] at w860464
      have w284325 : e721402 w (w023256 c) = max (w (c 2)) (w (c 3)) / n746359 w c := by
        unfold e721402; rw [w577991]; rfl
      have h3 := congrArg w553964 (hR.1)
      rw [w284325, w718251, w046243 w595136 w404670, w537313, w215423] at h3
      rw [w842741, w890153, w215423]
      have hAB : max (w553964 (w (c 0))) (w553964 (w (c 1))) ≤ max (w553964 (w (c 2))) (w553964 (w (c 3))) := by
        have := le_max_left (max (w553964 (w (c 0))) (w553964 (w (c 1))))
          (max (w553964 (w (c 2))) (w553964 (w (c 3))))
        linarith
      rw [min_eq_left hAB]
  have w966046 : X ^ 2 ≠ 0 := pow_ne_zero _ hX
  have w399561 : (o153732 D w c * f670928 D w c) ^ 2 ≤ X ^ 2 := by
    rw [← hz]; unfold w211410; exact le_max_of_le_left (le_max_left _ _)
  have w400025 : p531163 D w c ≤ X ^ 2 := by
    rw [← hz]; unfold w211410; exact le_max_of_le_left (le_max_right _ _)
  have w674330 := w490155 (pow_ne_zero 2 (mul_ne_zero w187728 w371983)) w966046 w399561
  rw [w489997 (mul_ne_zero w187728 w371983), w489997 hX,
    w357939 w187728 w371983, hnn, hep] at w674330
  have w336380 : w 4 ≠ 0 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num]; exact w573381 (pow_ne_zero _ h2)
  have w887761 : w553964 (w 2) < 0 := by
    have := w163076 (w573381 h2) one_ne_zero (by rw [w088828, w968595]) w503105
    rwa [w718251] at this
  have w463538 : w553964 (w 4) = 2 * w553964 (w 2) := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, w927676 w h2]; push_cast; ring
  have w190203 : w 4 * e721402 w c ^ 8 ≠ 0 := mul_ne_zero w336380 (pow_ne_zero _ w304012)
  have hI' := w163076 w942893 (pow_ne_zero 8 w863007)
    (by rw [w545597, w216830 w863007 w030176]) hI
  rw [w489997 w863007] at hI'
  push_cast at hI'
  have w978027 : w553964 (max (o097893 w c) (w 4 * e721402 w c ^ 8)) < 8 * w553964 (v081207 w c) := by
    rw [w879319 w942893 w190203, w357939 w336380 (pow_ne_zero _ w304012),
      w489997 w304012, hem, w463538]
    push_cast
    exact max_lt hI' (by linarith)
  have hp0 : p531163 D w c ≠ 0 := by
    unfold p531163
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ w371983) (pow_ne_zero _ w942893))
      (mul_ne_zero (pow_ne_zero _ w304012) (w297702 w942893))
  have w399631 := w490155 hp0 w966046 w400025
  unfold p531163 at w399631
  rw [w046243 (mul_ne_zero (pow_ne_zero _ w371983) (pow_ne_zero _ w942893))
      (mul_ne_zero (pow_ne_zero _ w304012) (w297702 w942893)),
    w357939 (pow_ne_zero _ w371983) (pow_ne_zero _ w942893),
    w357939 (pow_ne_zero _ w304012) (w297702 w942893),
    w489997 w371983, w489997 w942893, w489997 w304012,
    w489997 hX, hem, hep, hnb] at w399631
  rw [w890153] at w978027 hI'
  rw [w890153] at w399631
  rw [hnb] at hI'
  push_cast at w674330 w399631
  refine ⟨E, w076856, w525367, by linarith, by linarith, by linarith⟩

theorem w859020 (hR : v667774) (hC : Choice) (hT : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : w897359 D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = w002935 (algebraMap K F z) i a) (w491845 : v359527 D S.w579066 S.δ0 b X)
    (hI : o097893 S.w579066 b < v081207 S.w579066 b ^ 8) (d : S.Dir) :
    S.w d (w163276 D (S.δ d) b - w163276 D S.δ0 b) < X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w503105 : S.w579066 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have w871936 : w897359 D b := by
    rw [hb]; exact (hC K F D S.w579066 S.δ0 a (algebraMap K F z) w503105 S.w121116 hz' ha (i, false)).1
  obtain ⟨heq, w713276, hoff, w155384⟩ := w871936
  have hbe : v641011 b ≠ 0 := sub_ne_zero.mpr hoff.1
  have h2 : (2 : F) ≠ 0 := by
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
    exact two_ne_zero
  have hX : X ≠ 0 := htop.1.1
  have w911548 : w875373 X = 0 := htop.1.2.1
  have w573381 : ∀ {x : F}, x ≠ 0 → S.w579066 x ≠ 0 := fun hx => (Valuation.ne_zero_iff _).2 hx
  have w088828 := S.w342915
  have w887761 : w553964 (S.w579066 2) < 0 := by
    have := w163076 (w573381 h2) one_ne_zero (by rw [w088828, w968595]) w503105
    rwa [w718251] at this
  have w900903 : ∃ E : Γ, E ≠ 0 ∧ S.w579066 (v132842 D b 3 1) ≤ E ∧
      max (w553964 (S.w579066 (v132842 D b 0 1))) (w553964 (S.w579066 (v132842 D b 2 3))) + w553964 E - 4 * w553964 (n746359 S.w579066 b) ≤
        w553964 X ∧
      2 * w553964 E + w553964 (S.w579066 (v641011 b)) - 6 * w553964 (n746359 S.w579066 b) -
        6 * min (max (w553964 (S.w579066 (b 0))) (w553964 (S.w579066 (b 1))))
          (max (w553964 (S.w579066 (b 2))) (w553964 (S.w579066 (b 3)))) < w553964 X ∧
      w553964 (S.w579066 (v641011 b)) < 8 * min (max (w553964 (S.w579066 (b 0))) (w553964 (S.w579066 (b 1))))
               (max (w553964 (S.w579066 (b 2))) (w553964 (S.w579066 (b 3)))) := by
    obtain ⟨s, hRs, w796781, -⟩ := w491845.1
    cases s
    · obtain ⟨E, w076856, w525367, c1, c2, w915672⟩ := w061384 D S.w579066 S.δ0 b X w088828 h2 w503105 w713276 hbe
        (w155384 0 1 (by decide)) (w155384 2 3 (by decide)) hX hRs w796781 hI
      exact ⟨E, w076856, w525367 3 1, c1, c2, w915672⟩
    · have w466746 : v641011 (w023256 b) = v641011 b := by
        show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
        linear_combination (-1 : F) * heq
      have w058799 : o097893 S.w579066 (w023256 b) = o097893 S.w579066 b := by
        unfold o097893; rw [w466746, w577991]
      have w696494 : v081207 S.w579066 (w023256 b) = v081207 S.w579066 b := by
        unfold v081207; rw [w577991, min_comm]; rfl
      obtain ⟨E, w076856, w525367, c1, c2, w915672⟩ := w061384 D S.w579066 S.δ0 (w023256 b) X w088828 h2
        w503105 (fun j => by fin_cases j <;> exact w713276 _) (w466746 ▸ hbe)
        (w155384 2 3 (by decide)) (w155384 0 1 (by decide)) hX hRs w796781
        (by rw [w058799, w696494]; exact hI)
      have e1 : max (w553964 (S.w579066 (v132842 D (w023256 b) 0 1))) (w553964 (S.w579066 (v132842 D (w023256 b) 2 3))) =
          max (w553964 (S.w579066 (v132842 D b 0 1))) (w553964 (S.w579066 (v132842 D b 2 3))) := max_comm _ _
      have e2 : min (max (w553964 (S.w579066 (w023256 b 0))) (w553964 (S.w579066 (w023256 b 1))))
          (max (w553964 (S.w579066 (w023256 b 2))) (w553964 (S.w579066 (w023256 b 3)))) =
          min (max (w553964 (S.w579066 (b 0))) (w553964 (S.w579066 (b 1))))
            (max (w553964 (S.w579066 (b 2))) (w553964 (S.w579066 (b 3)))) := min_comm _ _
      rw [e1, w577991] at c1
      rw [e2, w577991, w466746] at c2
      rw [e2, w466746] at w915672
      exact ⟨E, w076856, w525367 1 3, c1, c2, w915672⟩
  obtain ⟨E, w076856, w377708, c1, c2, w915672⟩ := w900903
  have w484460 : w553964 (S.w579066 (b 0)) = w553964 (S.w579066 (b 1)) := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · have hw : S.w579066 (b 0 ^ 8) < S.w579066 (b 1 ^ 8) :=
        w475718 (w573381 (pow_ne_zero _ (w713276 0))) (w573381 (pow_ne_zero _ (w713276 1)))
          (by rw [w927676 _ (w713276 0), w927676 _ (w713276 1)]; push_cast
              linarith)
      have e := congrArg w553964 (Valuation.map_sub_eq_of_lt_right S.w579066 hw)
      rw [w927676 _ (w713276 1)] at e
      push_cast at e
      have hm := min_le_left (max (w553964 (S.w579066 (b 0))) (w553964 (S.w579066 (b 1))))
        (max (w553964 (S.w579066 (b 2))) (w553964 (S.w579066 (b 3))))
      have w978027 := max_eq_right hlt.le
      have : w553964 (S.w579066 (v641011 b)) = 8 * w553964 (S.w579066 (b 1)) := e
      linarith
    · have hw : S.w579066 (b 1 ^ 8) < S.w579066 (b 0 ^ 8) :=
        w475718 (w573381 (pow_ne_zero _ (w713276 1))) (w573381 (pow_ne_zero _ (w713276 0)))
          (by rw [w927676 _ (w713276 0), w927676 _ (w713276 1)]; push_cast
              linarith)
      have e := congrArg w553964 (Valuation.map_sub_eq_of_lt_left S.w579066 hw)
      rw [w927676 _ (w713276 0)] at e
      push_cast at e
      have hm := min_le_left (max (w553964 (S.w579066 (b 0))) (w553964 (S.w579066 (b 1))))
        (max (w553964 (S.w579066 (b 2))) (w553964 (S.w579066 (b 3))))
      have w978027 := max_eq_left hlt.le
      have : w553964 (S.w579066 (v641011 b)) = 8 * w553964 (S.w579066 (b 0)) := e
      linarith
  have w772833 : v641011 b = b 2 ^ 8 - b 3 ^ 8 := by unfold v641011; linear_combination heq
  have w590875 : w553964 (S.w579066 (b 2)) = w553964 (S.w579066 (b 3)) := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hlt
    · have hw : S.w579066 (b 2 ^ 8) < S.w579066 (b 3 ^ 8) :=
        w475718 (w573381 (pow_ne_zero _ (w713276 2))) (w573381 (pow_ne_zero _ (w713276 3)))
          (by rw [w927676 _ (w713276 2), w927676 _ (w713276 3)]; push_cast
              linarith)
      have e := congrArg w553964 (Valuation.map_sub_eq_of_lt_right S.w579066 hw)
      rw [w927676 _ (w713276 3), ← w772833] at e
      push_cast at e
      have hm := min_le_right (max (w553964 (S.w579066 (b 0))) (w553964 (S.w579066 (b 1))))
        (max (w553964 (S.w579066 (b 2))) (w553964 (S.w579066 (b 3))))
      have w978027 := max_eq_right hlt.le
      linarith
    · have hw : S.w579066 (b 3 ^ 8) < S.w579066 (b 2 ^ 8) :=
        w475718 (w573381 (pow_ne_zero _ (w713276 3))) (w573381 (pow_ne_zero _ (w713276 2)))
          (by rw [w927676 _ (w713276 2), w927676 _ (w713276 3)]; push_cast
              linarith)
      have e := congrArg w553964 (Valuation.map_sub_eq_of_lt_left S.w579066 hw)
      rw [w927676 _ (w713276 2), ← w772833] at e
      push_cast at e
      have hm := min_le_right (max (w553964 (S.w579066 (b 0))) (w553964 (S.w579066 (b 1))))
        (max (w553964 (S.w579066 (b 2))) (w553964 (S.w579066 (b 3))))
      have w978027 := max_eq_left hlt.le
      linarith
  have hτ : w553964 (n746359 S.w579066 b) = max (w553964 (S.w579066 (b 1))) (w553964 (S.w579066 (b 3))) := by
    rw [w242088, w879319 (w297702 (w573381 (w713276 0)))
      (w297702 (w573381 (w713276 2))), w879319 (w573381 (w713276 0)) (w573381 (w713276 1)),
      w879319 (w573381 (w713276 2)) (w573381 (w713276 3)), w484460, w590875, max_self, max_self]
  rw [w484460, w590875, max_self, max_self] at c2
  rw [hτ] at c1 c2
  have hmm := min_add_max (w553964 (S.w579066 (b 1))) (w553964 (S.w579066 (b 3)))
  have hε : w553964 (S.w579066 (v132842 D b 3 1)) ≤ w553964 E :=
    w490155 (w573381 (w155384 3 1 (by decide))) w076856 w377708
  have w237631 : w553964 (S.w579066 (v132842 D b 2 3)) = w553964 (S.w579066 (v132842 D b 3 2)) := by
    rw [show v132842 D b 2 3 = -v132842 D b 3 2 by unfold v132842; ring, Valuation.map_neg]
  have w460302 : w553964 (S.w579066 (v132842 D b 1 0)) = w553964 (S.w579066 (v132842 D b 0 1)) := by
    rw [show v132842 D b 1 0 = -v132842 D b 0 1 by unfold v132842; ring, Valuation.map_neg]
  have w740422 : lam D b ≠ 0 := by
    unfold lam; exact div_ne_zero (w155384 3 1 (by decide)) (mul_ne_zero (w713276 1) (w713276 3))
  have w605702 : w553964 (S.w579066 (lam D b)) =
      w553964 (S.w579066 (v132842 D b 3 1)) - w553964 (S.w579066 (b 1)) - w553964 (S.w579066 (b 3)) := by
    unfold lam
    rw [w370740 _ (w155384 3 1 (by decide)) (mul_ne_zero (w713276 1) (w713276 3)),
      w318029 _ (w713276 1) (w713276 3)]
    ring
  have hm1 := le_max_left (w553964 (S.w579066 (v132842 D b 0 1))) (w553964 (S.w579066 (v132842 D b 2 3)))
  have w304552 := le_max_right (w553964 (S.w579066 (v132842 D b 0 1))) (w553964 (S.w579066 (v132842 D b 2 3)))
  have w055743 := w713276 0
  have hb1 := w713276 1
  have hb2 := w713276 2
  have w924906 := w713276 3
  have w401539 := w155384 3 1 (by decide)
  have w311477 := w155384 3 2 (by decide)
  have w094543 := w155384 1 0 (by decide)
  obtain ⟨φ, hφ⟩ := S.compat d
  have he : ∀ x, S.w579066 (S.δ d x - S.δ0 x - φ * D x) ≤ S.w579066 2 * S.w579066 x := fun x => by
    have := hφ x; rwa [Nat.cast_ofNat] at this
  have hg : v641011 b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ w924906)
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero hb1 w924906
  have hdiff : w163276 D (S.δ d) b - w163276 D S.δ0 b =
      v641011 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
        ((S.δ d (v641011 b / b 3 ^ 8) - S.δ0 (v641011 b / b 3 ^ 8) - φ * D (v641011 b / b 3 ^ 8)) /
          (v641011 b / b 3 ^ 8) * (D (b 1 / b 3) / (b 1 / b 3))) -
      v641011 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
        ((S.δ d (b 1 / b 3) - S.δ0 (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
          (D (v641011 b / b 3 ^ 8) / (v641011 b / b 3 ^ 8))) := by
    have e : w163276 D (S.δ d) b - w163276 D S.δ0 b = v641011 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
        (symbol D (S.δ d) (v641011 b / b 3 ^ 8) (b 1 / b 3) -
          symbol D S.δ0 (v641011 b / b 3 ^ 8) (b 1 / b 3)) := by
      unfold w163276; ring
    rw [e, w995047 D S.δ0 (S.δ d) φ _ _ hg hh, mul_sub]
  have w137697 : S.w579066 (w163276 D (S.δ d) b - w163276 D S.δ0 b) < X := by
    rw [hdiff]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (w331099 _ _ _ _ _ hg (he _)) ?_
      rw [w600167 D b hb1 w924906]
      apply w475718 (w573381 (by simp [hbe, w740422, h2, hb1, w924906])) hX
      simp (disch := simp [hbe, w740422, h2, hb1, w924906]) only [w318029,
        w370740, w927676]
      push_cast
      linarith
    · rcases le_total (w553964 (S.w579066 (b 3))) (w553964 (S.w579066 (b 1))) with hle | hle
      · have w124616 := max_eq_left hle
        rw [max_eq_left hle] at c1 c2
        rw [w695634 D b w924906 heq hbe]
        refine lt_of_le_of_lt (w331099 _ _ _ _ _ hh (he _)) ?_
        apply w475718 (w573381 (by simp [hbe, w740422, h2, hb1, w924906, hb2, w311477])) hX
        simp (disch := simp [hbe, w740422, h2, hb1, w924906, hb2, w311477]) only [w318029,
          w370740, w927676]
        push_cast
        linarith
      · have w124616 := max_eq_right hle
        rw [max_eq_right hle] at c1 c2
        rw [w358468 D b hb1 w924906 hbe, mul_add, mul_add]
        refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
        · refine lt_of_le_of_lt (w331099 _ _ _ _ _ hh (he _)) ?_
          apply w475718 (w573381 (by simp [hbe, w740422, h2, hb1, w924906, w055743, w094543])) hX
          simp (disch := simp [hbe, w740422, h2, hb1, w924906, w055743, w094543]) only
            [w318029, w370740, w927676]
          push_cast
          linarith
        · refine lt_of_le_of_lt (w331099 _ _ _ _ _ hh (he _)) ?_
          apply w475718 (w573381 (by simp [hbe, w740422, h2, hb1, w924906, w401539])) hX
          simp (disch := simp [hbe, w740422, h2, hb1, w924906, w401539]) only
            [w318029, w370740, w927676]
          push_cast
          linarith
  by_cases w579870 : w163276 D (S.δ d) b - w163276 D S.δ0 b = 0
  · rw [w579870, map_zero]; exact zero_lt_iff.2 hX
  · apply w475718 ((Valuation.ne_zero_iff _).2 w579870) hX
    rw [S.size]
    exact w163076 (w573381 w579870) hX (by rw [w088828, w911548]) w137697

theorem w360742 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    w553964 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  unfold w553964
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem w013436 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    w875373 (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  unfold w875373
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]

theorem w643372 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w553964 (x * y) = w553964 x + w553964 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, w360742, w360742, w360742, toAdd_mul,
    ofLex_add, Prod.fst_add]

theorem w137199 {x : Γ} (hx : x ≠ 0) : w553964 x⁻¹ = -w553964 x := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  rw [← WithZero.coe_inv, w360742, w360742, toAdd_inv, ofLex_neg,
    Prod.fst_neg]

theorem w495885 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w553964 (x / y) = w553964 x - w553964 y := by
  rw [div_eq_mul_inv, w643372 hx (inv_ne_zero hy), w137199 hy]; ring

theorem w721391 {x : Γ} (hx : x ≠ 0) (n : ℕ) : w553964 (x ^ n) = n * w553964 x := by
  induction n with
  | zero =>
    have : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    rw [pow_zero, this, w360742]; simp
  | succ n ih =>
    rw [pow_succ, w643372 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

theorem w217203 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : w553964 x ≤ w553964 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [w360742, w360742]
  have h' := Multiplicative.toAdd_le.2 (WithZero.coe_le_coe.1 h)
  rcases Prod.Lex.le_iff.1 h' with h2 | ⟨h2, _⟩
  · exact h2.le
  · exact h2.le

theorem w355489 {x y : Γ} (hy : y ≠ 0) (h : w553964 x < w553964 y) : x < y := by
  by_cases hx : x = 0
  · rw [hx]; exact zero_lt_iff.2 hy
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [w360742, w360742] at h
  exact WithZero.coe_lt_coe.2 (Multiplicative.toAdd_lt.1 (Prod.Lex.lt_iff.2 (Or.inl h)))

theorem w897743 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : w875373 x = w875373 y) (h : x < y) :
    w553964 x < w553964 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [w360742, w360742]
  rw [w013436, w013436] at ho
  have h' := Multiplicative.toAdd_lt.2 (WithZero.coe_lt_coe.1 h)
  rcases Prod.Lex.lt_iff.1 h' with h2 | ⟨_, h2⟩
  · exact h2
  · omega

theorem w454861 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ap : v090508 2 w δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h = (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp; ring
  have hw : 0 < w (g * h) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 (mul_ne_zero hg hh)
  rw [e, map_div₀, div_le_iff₀ hw, map_mul]
  exact ap.mul g h

theorem w861948 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ap : v090508 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := ap.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -(δ 1) := by rw [mul_one]; ring
  rw [e, Valuation.map_neg, map_one, mul_one, mul_one] at h
  exact h

theorem w294853 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ap : v090508 2 w δ) {h : F} (hh : h ≠ 0) (n : ℕ) :
    w (δ (h ^ n) / h ^ n - n * (δ h / h)) ≤ w 2 := by
  induction n with
  | zero => simpa using w861948 ap
  | succ n ih =>
    have e : δ (h ^ (n + 1)) / h ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ h / h) =
        (δ (h ^ n * h) / (h ^ n * h) - δ (h ^ n) / h ^ n - δ h / h) +
          (δ (h ^ n) / h ^ n - n * (δ h / h)) := by
      rw [pow_succ]; push_cast; ring
    rw [e]
    exact Valuation.map_add_le _ (w454861 ap (pow_ne_zero _ hh) hh) ih

theorem w062440 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g1 h1 h2 : F} (hg : g1 ≠ 0) (w709795 : h1 ≠ 0) (h2n : h2 ≠ 0) (hm : h2 * h1 = 1) :
    symbol D δ (g1 * h2 ^ 8) h2 + symbol D δ g1 h1 =
      D h1 / h1 * (δ g1 / g1 - δ (g1 * h2 ^ 8) / (g1 * h2 ^ 8) + 8 * (δ h2 / h2)) -
        D g1 / g1 * (δ h1 / h1 + δ h2 / h2) := by
  have e1 : D h2 = -h2 ^ 2 * D h1 := by
    rw [Derivation.leibniz_of_mul_eq_one D hm, smul_eq_mul]
  have e2 : D (g1 * h2 ^ 8) = g1 * (8 * h2 ^ 7 * D h2) + h2 ^ 8 * D g1 := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]; push_cast; ring
  have w310858 : h1 = 1 / h2 := by field_simp; linear_combination hm
  unfold symbol
  rw [e2, e1]
  subst w310858
  field_simp
  ring

theorem w334790 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : v090508 2 w δ) (b : Fin 4 → F) (hb : ∀ j, b j ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hbe : v641011 b ≠ 0) (htwo : (2 : F) ≠ 0) :
    w (w163276 D δ (w023256 b) - w163276 D δ b) ≤
      max (w (v641011 b * lam D b * (D (b 1 / b 3) / (b 1 / b 3)) / (b 1 ^ 4 * b 3 ^ 4)))
        (w (v641011 b * lam D b * (D (v641011 b / b 3 ^ 8) / (v641011 b / b 3 ^ 8)) / (b 1 ^ 4 * b 3 ^ 4))) := by
  have w747348 := hb 1
  have w462446 := hb 3
  have w484731 : v641011 (w023256 b) = v641011 b := by
    show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
    linear_combination (-1 : F) * heq
  have w128505 : lam D (w023256 b) = -lam D b := by
    show (b 1 * D (b 3) - b 3 * D (b 1)) / (b 3 * b 1) =
      -((b 3 * D (b 1) - b 1 * D (b 3)) / (b 1 * b 3))
    field_simp; ring
  have hg1 : v641011 b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ w462446)
  have w709795 : b 1 / b 3 ≠ 0 := div_ne_zero w747348 w462446
  have h2n : b 3 / b 1 ≠ 0 := div_ne_zero w462446 w747348
  have hm : b 3 / b 1 * (b 1 / b 3) = 1 := by field_simp
  have hg2 : v641011 b / b 1 ^ 8 = v641011 b / b 3 ^ 8 * (b 3 / b 1) ^ 8 := by field_simp
  have eA : w163276 D δ (w023256 b) = v641011 b * (-lam D b) *
      symbol D δ (v641011 b / b 3 ^ 8 * (b 3 / b 1) ^ 8) (b 3 / b 1) / (2 * b 3 ^ 4 * b 1 ^ 4) := by
    show v641011 (w023256 b) * lam D (w023256 b) * symbol D δ (v641011 (w023256 b) / b 1 ^ 8) (b 3 / b 1) /
      (2 * b 3 ^ 4 * b 1 ^ 4) = _
    rw [w484731, w128505, hg2]
  have eB : w163276 D δ b = v641011 b * lam D b * symbol D δ (v641011 b / b 3 ^ 8) (b 1 / b 3) /
      (2 * b 1 ^ 4 * b 3 ^ 4) := rfl
  have key : w163276 D δ (w023256 b) - w163276 D δ b = -(v641011 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4)) *
      (symbol D δ (v641011 b / b 3 ^ 8 * (b 3 / b 1) ^ 8) (b 3 / b 1) +
        symbol D δ (v641011 b / b 3 ^ 8) (b 1 / b 3)) := by
    rw [eA, eB]; ring
  rw [key, w062440 D δ hg1 w709795 h2n hm]
  set g1 := v641011 b / b 3 ^ 8
  set h1 := b 1 / b 3
  set h2 := b 3 / b 1
  set e1 := δ h1 / h1 + δ h2 / h2
  set e2 := δ g1 / g1 - δ (g1 * h2 ^ 8) / (g1 * h2 ^ 8) + 8 * (δ h2 / h2)
  set T1 := v641011 b * lam D b * (D h1 / h1) / (b 1 ^ 4 * b 3 ^ 4)
  set w074002 := v641011 b * lam D b * (D g1 / g1) / (b 1 ^ 4 * b 3 ^ 4)
  have he1 : w e1 ≤ w 2 := by
    have e : e1 = -(δ (h2 * h1) / (h2 * h1) - δ h2 / h2 - δ h1 / h1) + δ 1 := by
      rw [hm]; simp only [div_one, e1]; ring
    rw [e]
    exact Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact w454861 ap h2n w709795)
      (w861948 ap)
  have w441559 : w e2 ≤ w 2 := by
    have e : e2 = -(δ (g1 * h2 ^ 8) / (g1 * h2 ^ 8) - δ g1 / g1 - δ (h2 ^ 8) / h2 ^ 8) +
        -(δ (h2 ^ 8) / h2 ^ 8 - ((8 : ℕ) : F) * (δ h2 / h2)) := by
      simp only [e2]; push_cast; ring
    rw [e]
    exact Valuation.map_add_le _
      (by rw [Valuation.map_neg]; exact w454861 ap hg1 (pow_ne_zero _ h2n))
      (by rw [Valuation.map_neg]; exact w294853 ap h2n 8)
  have w503105 : w 2 ≠ 0 := (Valuation.ne_zero_iff _).2 htwo
  have e : -(v641011 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4)) * (D h1 / h1 * e2 - D g1 / g1 * e1) =
      -(T1 * (e2 / 2) - w074002 * (e1 / 2)) := by
    simp only [T1, w074002]; field_simp
  have hq : ∀ e : F, w e ≤ w 2 → w (e / 2) ≤ 1 := by
    intro e he
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 w503105), one_mul]; exact he
  rw [e, Valuation.map_neg]
  refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul]; exact mul_le_of_le_one_right' (hq _ w441559)
  · rw [map_mul]; exact mul_le_of_le_one_right' (hq _ he1)

theorem w275539 {F : Type} [Field F] (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : v641011 (w023256 b) = v641011 b := by
  show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
  linear_combination (-1 : F) * heq

theorem w544359 : w553964 (1 : Γ) = 0 := by
  have : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [this, w360742]; simp

theorem w040560 {F : Type} [Field F] (w : Valuation F Γ) {g h : F} (hg : g ≠ 0)
    (hh : h ≠ 0) : w553964 (w (g * h)) = w553964 (w g) + w553964 (w h) := by
  rw [map_mul]
  exact w643372 ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)

theorem w734075 {F : Type} [Field F] (w : Valuation F Γ) {g h : F} (hg : g ≠ 0)
    (hh : h ≠ 0) : w553964 (w (g / h)) = w553964 (w g) - w553964 (w h) := by
  rw [map_div₀]
  exact w495885 ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)

theorem w785501 {F : Type} [Field F] (w : Valuation F Γ) {g : F} (hg : g ≠ 0)
    (n : ℕ) : w553964 (w (g ^ n)) = n * w553964 (w g) := by
  rw [map_pow]
  exact w721391 ((Valuation.ne_zero_iff _).2 hg) n

theorem w799397 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold n746359
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from by decide]
  simp [Finset.sup_insert, max_assoc]

theorem w504264 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hlt : S.w579066 g < S.w579066 h) : S.w d g < S.w d h :=
  w355489 ((Valuation.ne_zero_iff _).2 hh) (by
    rw [S.size, S.size]
    exact w897743 ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)
      (by rw [S.w342915, S.w342915]) hlt)

theorem w795658 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : c 0 ≠ 0) :
    (max (w (c 0)) (w (c 1)) < max (w (c 2)) (w (c 3)) → e721402 w c < 1) ∧
    (max (w (c 2)) (w (c 3)) ≤ max (w (c 0)) (w (c 1)) → e721402 w c = 1) := by
  have h0 : max (w (c 0)) (w (c 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc)) (le_max_left _ _))
  unfold e721402
  rw [w799397]
  constructor
  · intro h
    rw [max_eq_right h.le, div_lt_one₀ (lt_of_le_of_lt zero_le h)]
    exact h
  · intro h
    rw [max_eq_left h, div_self h0]

theorem w307566 (hR : v667774) (hC : Choice) (hT : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : w897359 D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = w002935 (algebraMap K F z) i a) (w491845 : v359527 D S.w579066 S.δ0 b X)
    (hI : o097893 S.w579066 b < v081207 S.w579066 b ^ 8) (d : S.Dir) (hd : w022940 D (S.w d) (S.δ d) (w023256 b)) :
    S.w d (w163276 D (S.δ d) (w023256 b) - w163276 D (S.δ d) b) < X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w050337 : w897359 D b := by
    have h := (hC K F D S.w579066 S.δ0 a (algebraMap K F z) S.small S.w121116 hz' ha (i, false)).1
    rw [hb]; simpa [v157470, v992182] using h
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have htwo : (2 : F) ≠ 0 := two_ne_zero
  have w872332 := w050337.ne
  have heq := w050337.eq
  have hbe : v641011 b ≠ 0 := sub_ne_zero.2 w050337.off.1
  have w966046 : X ≠ 0 := htop.1.1
  have w713276 : ∀ {v : Valuation F Γ} {g : F}, g ≠ 0 → v g ≠ 0 :=
    fun h => (Valuation.ne_zero_iff _).2 h
  have w917417 : w023256 (w023256 b) = b := by funext j; fin_cases j <;> rfl
  by_cases hem : e721402 S.w579066 b < 1
  · exfalso
    have h1 : max (S.w579066 (b 0)) (S.w579066 (b 1)) < max (S.w579066 (b 2)) (S.w579066 (b 3)) := by
      by_contra hc
      rw [(w795658 S.w579066 b (w872332 0)).2 (not_lt.1 hc)] at hem
      exact lt_irrefl _ hem
    have w110546 : max (S.w d (b 0)) (S.w d (b 1)) < max (S.w d (b 2)) (S.w d (b 3)) := by
      rcases le_total (S.w579066 (b 2)) (S.w579066 (b 3)) with h23 | h23
      · rw [max_eq_right h23] at h1
        exact lt_of_lt_of_le (max_lt
          (w504264 S d (w872332 0) (w872332 3) (lt_of_le_of_lt (le_max_left _ _) h1))
          (w504264 S d (w872332 1) (w872332 3) (lt_of_le_of_lt (le_max_right _ _) h1)))
          (le_max_right _ _)
      · rw [max_eq_left h23] at h1
        exact lt_of_lt_of_le (max_lt
          (w504264 S d (w872332 0) (w872332 2) (lt_of_le_of_lt (le_max_left _ _) h1))
          (w504264 S d (w872332 1) (w872332 2) (lt_of_le_of_lt (le_max_right _ _) h1)))
          (le_max_left _ _)
    have hA : e721402 (S.w d) (w023256 b) = 1 := (w795658 (S.w d) (w023256 b) (w872332 2)).2 w110546.le
    have hB : e721402 (S.w d) b < 1 := (w795658 (S.w d) b (w872332 0)).1 w110546
    unfold w022940 at hd
    rw [if_neg (by rw [hA]; exact lt_irrefl 1), w917417] at hd
    rw [hd.1] at hB
    exact lt_irrefl _ hB

  have w513451 : ∀ {γ : Γ}, γ ≠ 0 → γ ^ 2 ≤ X ^ 2 → w553964 γ ≤ w553964 X := by
    intro γ hγ h
    have h' := w217203 (pow_ne_zero 2 hγ) (pow_ne_zero 2 w966046) h
    rw [w721391 hγ, w721391 w966046] at h'
    push_cast at h'; linarith
  have w960424 : max (S.w579066 (b 2)) (S.w579066 (b 3)) ≤ max (S.w579066 (b 0)) (S.w579066 (b 1)) := by
    by_contra hc; exact hem ((w795658 S.w579066 b (w872332 0)).1 (not_le.1 hc))
  have hnA : n746359 S.w579066 b = max (S.w579066 (b 0)) (S.w579066 (b 1)) := by
    rw [w799397, max_eq_left w960424]
  have w413429 : 0 < max (S.w579066 (b 0)) (S.w579066 (b 1)) :=
    lt_of_lt_of_le (zero_lt_iff.2 (w713276 (w872332 0))) (le_max_left _ _)
  have w169171 : S.w579066 (v641011 b) < max (S.w579066 (b 2)) (S.w579066 (b 3)) ^ 8 := by
    have h := hI
    unfold o097893 v081207 at h
    rw [hnA, min_eq_right w960424, div_pow, div_lt_div_iff_of_pos_right (pow_pos w413429 8)] at h
    exact h
  have w772833 : v641011 b = b 2 ^ 8 - b 3 ^ 8 := by unfold v641011; linear_combination heq
  have h23 : S.w579066 (b 2) = S.w579066 (b 3) := by
    rcases lt_trichotomy (S.w579066 (b 2)) (S.w579066 (b 3)) with h | h | h
    · exfalso
      have e : S.w579066 (v641011 b) = S.w579066 (b 3) ^ 8 := by
        rw [w772833, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_right h.le] at w169171; exact lt_irrefl _ w169171
    · exact h
    · exfalso
      have e : S.w579066 (v641011 b) = S.w579066 (b 2) ^ 8 := by
        rw [w772833, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_left h.le] at w169171; exact lt_irrefl _ w169171
  have w254759 : S.w579066 (b 0) = S.w579066 (b 1) := by
    have w112245 : max (S.w579066 (b 2)) (S.w579066 (b 3)) ^ 8 ≤ max (S.w579066 (b 0)) (S.w579066 (b 1)) ^ 8 :=
      pow_le_pow_left₀ zero_le w960424 8
    rcases lt_trichotomy (S.w579066 (b 0)) (S.w579066 (b 1)) with h | h | h
    · exfalso
      have e : S.w579066 (v641011 b) = S.w579066 (b 1) ^ 8 := by
        unfold v641011
        rw [Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_right h.le, ← e] at w112245; exact lt_irrefl _ (lt_of_lt_of_le w169171 w112245)
    · exact h
    · exfalso
      have e : S.w579066 (v641011 b) = S.w579066 (b 0) ^ 8 := by
        unfold v641011
        rw [Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_left h.le, ← e] at w112245; exact lt_irrefl _ (lt_of_lt_of_le w169171 w112245)
  rw [w254759, max_self] at hnA w960424
  rw [h23, max_self] at w960424 w169171
  have w747130 : v132842 D b 3 1 ≠ 0 := w050337.w727026 3 1 (by decide)
  have w172231 : v132842 D b 2 3 ≠ 0 := w050337.w727026 2 3 (by decide)
  have w168525 : v132842 D b 3 2 ≠ 0 := w050337.w727026 3 2 (by decide)
  have hm : w553964 (S.w579066 (b 3)) ≤ w553964 (S.w579066 (b 1)) :=
    w217203 (w713276 (w872332 3)) (w713276 (w872332 1)) w960424
  have hβ : w553964 (S.w579066 (v641011 b)) < 8 * w553964 (S.w579066 (b 3)) := by
    rw [← map_pow] at w169171
    have h := w897743 (w713276 hbe) (w713276 (pow_ne_zero 8 (w872332 3)))
      (by rw [S.w342915, S.w342915]) w169171
    rw [w785501 _ (w872332 3)] at h
    push_cast at h; exact h
  have w740289 : ∀ n : ℕ, n ≠ 0 → w553964 (S.w579066 (2 ^ n)) < 0 := by
    intro n hn
    have h : S.w579066 (2 ^ n) < S.w579066 1 := by
      rw [map_pow, map_one]; exact pow_lt_one₀ zero_le S.small hn
    have h' := w897743 (w713276 (pow_ne_zero n htwo)) (w713276 one_ne_zero)
      (by rw [S.w342915, S.w342915]) h
    rwa [map_one, w544359] at h'
  have w285968 : w553964 (S.w579066 4) < 0 := by have := w740289 2 (by norm_num); norm_num at this; exact this
  have w412565 : w553964 (S.w579066 8) < 0 := by have := w740289 3 (by norm_num); norm_num at this; exact this

  obtain ⟨s, hs, hz2, -⟩ := w491845.1
  have hN : S.w579066 (b 1) ≠ 0 := w713276 (w872332 1)
  have hM : S.w579066 (b 3) ≠ 0 := w713276 (w872332 3)
  have w910240 : n746359 S.w579066 (v992182 s b) = S.w579066 (b 1) ∧
      e721402 S.w579066 (v992182 s b) = S.w579066 (b 3) / S.w579066 (b 1) ∧
      o097893 S.w579066 (v992182 s b) = S.w579066 (v641011 b) / S.w579066 (b 1) ^ 8 ∧
      S.w579066 (v132842 D b 3 1) ≤
        Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D (v992182 s b) q.1 q.2)) ∧
      S.w579066 (v132842 D b 2 3) ≤ max (S.w579066 (v132842 D (v992182 s b) 0 1)) (S.w579066 (v132842 D (v992182 s b) 2 3)) := by
    cases s
    · rw [show v992182 false b = b from rfl] at hs ⊢
      have hMN : S.w579066 (b 3) = S.w579066 (b 1) := by
        unfold w022940 at hs
        rw [if_neg hem] at hs
        have h := hs.1
        unfold e721402 at h
        rw [w799397] at h
        change max (S.w579066 (b 2)) (S.w579066 (b 3)) / max (max (S.w579066 (b 2)) (S.w579066 (b 3)))
          (max (S.w579066 (b 0)) (S.w579066 (b 1))) = 1 at h
        rw [h23, w254759, max_self, max_self, max_eq_right w960424] at h
        exact (div_eq_one_iff_eq hN).1 h
      refine ⟨hnA, ?_, ?_, Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D b q.1 q.2))
        (Finset.mem_univ (3, 1)), le_max_right _ _⟩
      · unfold e721402; rw [hnA, w254759, max_self, hMN]
      · unfold o097893; rw [hnA]
    · rw [show v992182 true b = w023256 b from rfl] at hs ⊢
      have hA : n746359 S.w579066 (w023256 b) = S.w579066 (b 1) := by
        rw [w799397]
        change max (max (S.w579066 (b 2)) (S.w579066 (b 3))) (max (S.w579066 (b 0)) (S.w579066 (b 1))) = _
        rw [h23, w254759, max_self, max_self, max_eq_right w960424]
      refine ⟨hA, ?_, ?_,
        Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D (w023256 b) q.1 q.2))
        (Finset.mem_univ (1, 3)), le_max_left _ _⟩
      · unfold e721402; rw [hA]
        change max (S.w579066 (b 2)) (S.w579066 (b 3)) / _ = _
        rw [h23, max_self]
      · unfold o097893; rw [hA, w275539 b heq]
  obtain ⟨w970366, w418381, w259903, w718579, w462086⟩ := w910240
  set c := v992182 s b
  set w200917 := Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D c q.1 q.2))
  set w768082 := max (S.w579066 (v132842 D c 0 1)) (S.w579066 (v132842 D c 2 3))
  have w556098 : w200917 ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (w713276 w747130)) w718579)
  have hNN : w768082 ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (w713276 w172231)) w462086)
  have hep : f670928 D S.w579066 c = w200917 / S.w579066 (b 1) ^ 2 := by unfold f670928; rw [w970366]
  have hnn : o153732 D S.w579066 c = w768082 / S.w579066 (b 1) ^ 2 := by unfold o153732; rw [w970366]
  have w699852 : w553964 (S.w579066 (v132842 D b 3 1)) ≤ w553964 w200917 := w217203 (w713276 w747130) w556098 w718579
  have w335857 : w553964 (S.w579066 (v132842 D b 2 3)) ≤ w553964 w768082 := w217203 (w713276 w172231) hNN w462086
  have w371983 : f670928 D S.w579066 c ≠ 0 := by rw [hep]; exact div_ne_zero w556098 (pow_ne_zero _ hN)
  have w187728 : o153732 D S.w579066 c ≠ 0 := by rw [hnn]; exact div_ne_zero hNN (pow_ne_zero _ hN)
  have w942893 : o097893 S.w579066 c ≠ 0 := by rw [w259903]; exact div_ne_zero (w713276 hbe) (pow_ne_zero _ hN)
  have w304012 : e721402 S.w579066 c ≠ 0 := by rw [w418381]; exact div_ne_zero hM hN
  have w481435 : w553964 (f670928 D S.w579066 c) = w553964 w200917 - 2 * w553964 (S.w579066 (b 1)) := by
    rw [hep, w495885 w556098 (pow_ne_zero _ hN), w721391 hN]; push_cast; ring
  have w507682 : w553964 (o153732 D S.w579066 c) = w553964 w768082 - 2 * w553964 (S.w579066 (b 1)) := by
    rw [hnn, w495885 hNN (pow_ne_zero _ hN), w721391 hN]; push_cast; ring
  have w340156 : w553964 (o097893 S.w579066 c) = w553964 (S.w579066 (v641011 b)) - 8 * w553964 (S.w579066 (b 1)) := by
    rw [w259903, w495885 (w713276 hbe) (pow_ne_zero _ hN), w721391 hN]
    push_cast; ring
  have lem : w553964 (e721402 S.w579066 c) = w553964 (S.w579066 (b 3)) - w553964 (S.w579066 (b 1)) := by
    rw [w418381, w495885 hM hN]
  have w731517 : max (o097893 S.w579066 c) (S.w579066 4 * e721402 S.w579066 c ^ 8) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 w942893) (le_max_left _ _))
  have w159482 : w553964 (max (o097893 S.w579066 c) (S.w579066 4 * e721402 S.w579066 c ^ 8)) <
      8 * (w553964 (S.w579066 (b 3)) - w553964 (S.w579066 (b 1))) := by
    rcases max_choice (o097893 S.w579066 c) (S.w579066 4 * e721402 S.w579066 c ^ 8) with h | h <;> rw [h]
    · rw [w340156]; linarith
    · have h4 : S.w579066 4 ≠ 0 := w713276 (by norm_num)
      rw [w643372 h4 (pow_ne_zero _ w304012), w721391 w304012, lem]
      push_cast; linarith
  have hpos : p531163 D S.w579066 c ≤ X ^ 2 := by
    rw [← hz2]; unfold w211410; exact le_max_of_le_left (le_max_right _ _)
  have w239541 : (o153732 D S.w579066 c * f670928 D S.w579066 c) ^ 2 ≤ X ^ 2 := by
    rw [← hz2]; unfold w211410; exact le_max_of_le_left (le_max_left _ _)
  have hp1 : f670928 D S.w579066 c ^ 4 * o097893 S.w579066 c ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ w371983) (pow_ne_zero _ w942893)
  have hp2 : e721402 S.w579066 c ^ 4 * max (o097893 S.w579066 c) (S.w579066 4 * e721402 S.w579066 c ^ 8) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ w304012) w731517
  have w000584 : w553964 (p531163 D S.w579066 c) ≤ 2 * w553964 X := by
    have hp0 : p531163 D S.w579066 c ≠ 0 := by unfold p531163; exact div_ne_zero hp1 hp2
    have h := w217203 hp0 (pow_ne_zero 2 w966046) hpos
    rw [w721391 w966046] at h; push_cast at h; exact h
  have w255814 : w553964 (p531163 D S.w579066 c) = 4 * w553964 (f670928 D S.w579066 c) + 2 * w553964 (o097893 S.w579066 c) -
      (4 * w553964 (e721402 S.w579066 c) + w553964 (max (o097893 S.w579066 c) (S.w579066 4 * e721402 S.w579066 c ^ 8))) := by
    unfold p531163
    rw [w495885 hp1 hp2,
      w643372 (pow_ne_zero _ w371983) (pow_ne_zero _ w942893),
      w643372 (pow_ne_zero _ w304012) w731517, w721391 w371983,
      w721391 w942893, w721391 w304012]
    push_cast; ring
  have w049668 : w553964 (o153732 D S.w579066 c) + w553964 (f670928 D S.w579066 c) ≤ w553964 X := by
    have h := w513451 (mul_ne_zero w187728 w371983) w239541
    rwa [w643372 w187728 w371983] at h
  have w997023 : v641011 b * lam D b * (D (b 1 / b 3) / (b 1 / b 3)) / (b 1 ^ 4 * b 3 ^ 4) =
      v641011 b * v132842 D b 3 1 ^ 2 / (b 1 ^ 6 * b 3 ^ 6) := by
    have w747348 := w872332 1
    have w462446 := w872332 3
    rw [Derivation.leibniz_div]
    unfold lam v132842
    simp only [smul_eq_mul]
    field_simp
  have w099221 : v641011 b * lam D b * (D (v641011 b / b 3 ^ 8) / (v641011 b / b 3 ^ 8)) / (b 1 ^ 4 * b 3 ^ 4) =
      8 * v132842 D b 3 1 * b 2 ^ 7 * v132842 D b 3 2 / (b 1 ^ 5 * b 3 ^ 6) := by
    have w747348 := w872332 1
    have w583709 := w872332 2
    have w462446 := w872332 3
    have w729057 : b 2 ^ 8 - b 3 ^ 8 ≠ 0 := w772833 ▸ hbe
    rw [w772833, Derivation.leibniz_div, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
    unfold lam v132842
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have w104586 : w553964 (S.w579066 (v641011 b * v132842 D b 3 1 ^ 2 / (b 1 ^ 6 * b 3 ^ 6))) = w553964 (S.w579066 (v641011 b)) +
      2 * w553964 (S.w579066 (v132842 D b 3 1)) - (6 * w553964 (S.w579066 (b 1)) + 6 * w553964 (S.w579066 (b 3))) := by
    rw [w734075 _ (mul_ne_zero hbe (pow_ne_zero _ w747130))
        (mul_ne_zero (pow_ne_zero _ (w872332 1)) (pow_ne_zero _ (w872332 3))),
      w040560 _ hbe (pow_ne_zero _ w747130),
      w040560 _ (pow_ne_zero _ (w872332 1)) (pow_ne_zero _ (w872332 3)),
      w785501 _ w747130, w785501 _ (w872332 1), w785501 _ (w872332 3)]
    push_cast; ring
  have w376869 : (8 : F) ≠ 0 := by norm_num
  have w947017 : w553964 (S.w579066 (8 * v132842 D b 3 1 * b 2 ^ 7 * v132842 D b 3 2 / (b 1 ^ 5 * b 3 ^ 6))) =
      w553964 (S.w579066 8) + w553964 (S.w579066 (v132842 D b 3 1)) + 7 * w553964 (S.w579066 (b 2)) + w553964 (S.w579066 (v132842 D b 3 2)) -
        (5 * w553964 (S.w579066 (b 1)) + 6 * w553964 (S.w579066 (b 3))) := by
    rw [w734075 _
        (mul_ne_zero (mul_ne_zero (mul_ne_zero w376869 w747130) (pow_ne_zero _ (w872332 2))) w168525)
        (mul_ne_zero (pow_ne_zero _ (w872332 1)) (pow_ne_zero _ (w872332 3))),
      w040560 _ (mul_ne_zero (mul_ne_zero w376869 w747130) (pow_ne_zero _ (w872332 2))) w168525,
      w040560 _ (mul_ne_zero w376869 w747130) (pow_ne_zero _ (w872332 2)),
      w040560 _ w376869 w747130,
      w040560 _ (pow_ne_zero _ (w872332 1)) (pow_ne_zero _ (w872332 3)),
      w785501 _ (w872332 2), w785501 _ (w872332 1), w785501 _ (w872332 3)]
    push_cast; ring
  have w590875 : w553964 (S.w579066 (v132842 D b 3 2)) = w553964 (S.w579066 (v132842 D b 2 3)) := by
    rw [show v132842 D b 3 2 = -(v132842 D b 2 3) by unfold v132842; ring, Valuation.map_neg]
  refine lt_of_le_of_lt (w334790 D (S.ap d) b w872332 heq hbe htwo) (max_lt ?_ ?_)
  · refine w355489 w966046 ?_
    rw [S.size, w997023, w104586]
    rw [w255814, w481435, w340156, lem] at w000584
    linarith
  · refine w355489 w966046 ?_
    rw [S.size, w099221, w947017, h23, w590875]
    rw [w507682, w481435] at w049668
    linarith

theorem w020205 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  have : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  simp only [n746359, this, Finset.sup_insert, Finset.sup_singleton]
  exact (max_assoc _ _ _).symm

theorem w345710 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    o097893 w (w023256 c) = o097893 w c ∧ v081207 w (w023256 c) = v081207 w c := by
  have hA : n746359 w (w023256 c) = n746359 w c := by
    rw [w020205, w020205]
    simp only [w023256, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    exact max_comm _ _
  have hbe : v641011 (w023256 c) = v641011 c := by
    simp only [v641011, w023256, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -heq
  refine ⟨by rw [o097893, o097893, hA, hbe], ?_⟩
  rw [v081207, v081207, hA]
  simp only [w023256, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [min_comm]

theorem w342783 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (h : w022940 D w δ c) :
    v081207 w c = e721402 w c := by
  have hA := w020205 w c
  have h0 : n746359 w c ≠ 0 := by
    intro h0
    have h1 : w (c 0) ≤ n746359 w c := by rw [hA]; exact le_max_of_le_left (le_max_left _ _)
    rw [h0] at h1
    exact hc 0 ((Valuation.zero_iff w).1 (le_antisymm h1 zero_le))
  suffices hle : max (w (c 0)) (w (c 1)) ≤ max (w (c 2)) (w (c 3)) by
    rw [v081207, e721402, min_eq_left hle]
  unfold w022940 at h
  split_ifs at h with hem
  · by_contra hlt
    push_neg at hlt
    have e1 : n746359 w c = max (w (c 0)) (w (c 1)) := by rw [hA, max_eq_left hlt.le]
    have : e721402 w c = 1 := by rw [e721402, ← e1, div_self h0]
    exact absurd hem (by rw [this]; exact lt_irrefl _)
  · have h1 := h.1
    have hA' : n746359 w (w023256 c) = n746359 w c := by
      rw [w020205, hA]
      simp only [w023256, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      exact max_comm _ _
    rw [e721402, hA'] at h1
    simp only [w023256, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    rw [div_eq_one_iff_eq h0] at h1
    rw [h1, hA]
    exact le_max_left _ _

theorem w692174 {F : Type} [Field F] (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (s : Bool) :
    ∀ j, v992182 s c j ≠ 0 := by
  intro j
  cases s
  · simpa [v992182] using hc j
  · fin_cases j <;> simp [v992182, w023256, hc]

theorem w641265 (hR : v667774) (hC : Choice) (hT : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : w897359 D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = w002935 (algebraMap K F z) i a) (w491845 : v359527 D S.w579066 S.δ0 b X)
    (hI : o097893 S.w579066 b < v081207 S.w579066 b ^ 8) :
    ∀ d, w486531 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 ∧ S.w d (w163276 D (S.δ d) b) = X := by
  subst hb
  set b := w002935 (algebraMap K F z) i a with w860044
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w050337 : w897359 D b := by
    have := (hC K F D S.w579066 S.δ0 a (algebraMap K F z) (by simpa using S.small) S.w121116 hz' ha
      (i, false)).1
    simpa [v157470, v992182] using this
  have w167001 := w491845
  obtain ⟨⟨s, hs, -, -⟩, w574403⟩ := w491845
  have h0 : S.w579066 (w163276 D S.δ0 b) = X := w574403.resolve_left (ne_of_lt hI)
  have step : ∀ d, ∃ s', w022940 D (S.w d) (S.δ d) (v992182 s' b) ∧
      w486531 D (S.w d) (S.δ d) a (algebraMap K F z) = w211410 D (S.w d) (S.δ d) (v992182 s' b) ∧
      S.w d (w163276 D (S.δ d) (v992182 s' b)) ^ 2 ≤ w211410 D (S.w d) (S.δ d) (v992182 s' b) ∧
      (s' = true → S.w d (w163276 D (S.δ d) (w023256 b) - w163276 D (S.δ d) b) < X) := by
    intro d
    obtain ⟨-, s', hs', hxi, -, -⟩ := w950157 hC hT S a z hz ha i s hs d
    refine ⟨s', hs', hxi, ?_, ?_⟩
    · have w890153 := w342783 D (S.w d) (S.δ d) _ (w692174 b w050337.ne s') hs'
      have hC' := w233228 S b w050337.ne hI d
      have hns : o097893 (S.w d) (v992182 s' b) = o097893 (S.w d) b ∧
          v081207 (S.w d) (v992182 s' b) = v081207 (S.w d) b := by
        cases s'
        · simp [v992182]
        · simpa [v992182] using w345710 (S.w d) b w050337.eq
      have hlt : o097893 (S.w d) (v992182 s' b) < e721402 (S.w d) (v992182 s' b) ^ 8 := by
        rw [← w890153, hns.1, hns.2]; exact hC'
      unfold w211410
      rw [if_pos hlt]
      exact le_max_right _ _
    · intro ht
      subst ht
      exact w307566 hR hC hT S a z X hz ha htop i b rfl w167001 hI d
        (by simpa [v992182] using hs')
  have hle : ∀ d, S.w d (w163276 D S.δ0 b) ≤ S.w579066 (w163276 D S.δ0 b) := by
    intro d
    rw [h0]
    obtain ⟨s', -, hxi, hsq, hF⟩ := step d
    have w663348 : w211410 D (S.w d) (S.δ d) (v992182 s' b) ≤ X ^ 2 := by
      rw [← hxi]; exact htop.1.2.2.2 d
    have hX : S.w d (w163276 D (S.δ d) (v992182 s' b)) ≤ X :=
      (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 (hsq.trans w663348)
    have w817308 : S.w d (w163276 D (S.δ d) b) ≤ X := by
      cases s'
      · simpa [v992182] using hX
      · have e := hF rfl
        have hX' : S.w d (w163276 D (S.δ d) (w023256 b)) ≤ X := by simpa [v992182] using hX
        have : w163276 D (S.δ d) b =
            w163276 D (S.δ d) (w023256 b) - (w163276 D (S.δ d) (w023256 b) - w163276 D (S.δ d) b) := by ring
        rw [this]
        exact Valuation.map_sub_le _ hX' e.le
    have hE := w859020 hR hC hT S a z X hz ha htop i b rfl w167001 hI d
    have : w163276 D S.δ0 b = w163276 D (S.δ d) b - (w163276 D (S.δ d) b - w163276 D S.δ0 b) := by ring
    rw [this]
    exact Valuation.map_sub_le _ w817308 hE.le
  have w264725 := w062829 S (w163276 D S.δ0 b) hle
  intro d
  have w579870 : S.w d (w163276 D S.δ0 b) = X := (w264725 d).trans h0
  have hE := w859020 hR hC hT S a z X hz ha htop i b rfl w167001 hI d
  have hb' : S.w d (w163276 D (S.δ d) b) = X := by
    have : w163276 D (S.δ d) b = (w163276 D (S.δ d) b - w163276 D S.δ0 b) + w163276 D S.δ0 b := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [w579870]; exact hE)]
    exact w579870
  refine ⟨?_, hb'⟩
  obtain ⟨s', -, hxi, hsq, hF⟩ := step d
  have hc' : S.w d (w163276 D (S.δ d) (v992182 s' b)) = X := by
    cases s'
    · simpa [v992182] using hb'
    · have e := hF rfl
      have : w163276 D (S.δ d) (w023256 b) =
          (w163276 D (S.δ d) (w023256 b) - w163276 D (S.δ d) b) + w163276 D (S.δ d) b := by ring
      simp only [v992182, if_true]
      rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [hb']; exact e)]
      exact hb'
  apply le_antisymm (htop.1.2.2.2 d)
  rw [hxi, ← hc']
  exact hsq

theorem w540763 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    n746359 w x = max (max (w (x 0)) (w (x 1))) (max (w (x 2)) (w (x 3))) := by
  simp [n746359, Fin.univ_succ, Finset.sup_insert, max_assoc]

theorem w722157 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    n746359 w (w023256 x) = n746359 w x := by
  rw [w540763, w540763]
  simp [w023256]
  exact max_comm _ _

theorem w082180 {F : Type} (x : Fin 4 → F) : w023256 (w023256 x) = x := by
  funext i; fin_cases i <;> rfl

theorem w465540 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (y : Fin 4 → F) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D (w023256 y) q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D y q.1 q.2) := by
  have hy : ∀ i : Fin 4, w023256 y i = y (i + 2) := by
    intro i; fin_cases i <;> rfl
  refine Finset.sup_le fun q _ => ?_
  refine Finset.le_sup_of_le (Finset.mem_univ (q.1 + 2, q.2 + 2)) (le_of_eq ?_)
  simp only [v132842, hy]

theorem w406907 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (x : Fin 4 → F) :
    f670928 D w (w023256 x) = f670928 D w x := by
  unfold f670928
  rw [w722157]
  congr 1
  refine le_antisymm (w465540 D w x) ?_
  have h := w465540 D w (w023256 x)
  rwa [w082180] at h

theorem w969760 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (x : Fin 4 → F) :
    o153732 D w (w023256 x) = o153732 D w x := by
  unfold o153732
  rw [w722157]
  simp [v132842, w023256, max_comm]

theorem w622610 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    v081207 w (w023256 x) = v081207 w x := by
  unfold v081207
  rw [w722157]
  simp [w023256, min_comm]

theorem w610597 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F)
    (heq : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) : o097893 w (w023256 x) = o097893 w x := by
  unfold o097893
  rw [w722157]
  congr 2
  simp only [v641011, w023256]
  simp
  linear_combination -heq

theorem w408086 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (N M Q B : Γ)
    (h2 : w (a 2) = N) (h3 : w (a 3) = N) (hN : N ≠ 0) (h0 : w (a 0) ≤ M)
    (hbe : w (v641011 a) ≤ M ^ 8) (h13 : w (v132842 D a 1 3) ≤ Q) (hB : N * w (w409785 D δ a) ≤ B) :
    w (v132842 D a 1 3) * N ^ 9 * w (v132842 D a 0 1) ≤
      max (B * N ^ 13) (max (M ^ 7 * w (m768693 D δ a 2) ^ 2) (M ^ 9 * Q ^ 2)) := by
  have w158765 : a 2 ≠ 0 := by
    intro h; rw [h, map_zero] at h2; exact hN h2.symm
  have key : v132842 D a 1 3 * (a 2 ^ 8 * a 3 * v132842 D a 0 1) =
      w409785 D δ a * a 2 ^ 14 - (a 0 ^ 7 * m768693 D δ a 2 ^ 2 + v641011 a * a 0 * v132842 D a 1 3 ^ 2) := by
    unfold w409785; field_simp; ring
  have e1 : w (v132842 D a 1 3 * (a 2 ^ 8 * a 3 * v132842 D a 0 1)) =
      w (v132842 D a 1 3) * N ^ 9 * w (v132842 D a 0 1) := by
    simp only [map_mul, map_pow, h2, h3]
    simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  rw [← e1, key]
  refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ ?_)
  · rw [map_mul, map_pow, h2]
    calc w (w409785 D δ a) * N ^ 14 = N * w (w409785 D δ a) * N ^ 13 := by
           simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
      _ ≤ B * N ^ 13 := mul_le_mul_of_nonneg_right hB zero_le
  · refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul, map_pow, map_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le h0 7) zero_le
    · rw [map_mul, map_mul, map_pow]
      calc w (v641011 a) * w (a 0) * w (v132842 D a 1 3) ^ 2 ≤ M ^ 8 * M * Q ^ 2 :=
            mul_le_mul' (mul_le_mul' hbe h0) (pow_le_pow_left₀ zero_le h13 2)
        _ = M ^ 9 * Q ^ 2 := by simp only [pow_succ, pow_zero, one_mul]

theorem w078646 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (N B : Γ)
    (h0 : w (a 0) = N) (hN : N ≠ 0) (hB : N * w (w104755 D δ a) ≤ B) :
    w (m768693 D δ a 0) ^ 2 ≤ max (B * N ^ 6)
      (w (a 1) * w (a 2) * w (v132842 D a 1 3) * w (v132842 D a 2 3)) := by
  have ha0 : a 0 ≠ 0 := by
    intro h; rw [h, map_zero] at h0; exact hN h0.symm
  have key : m768693 D δ a 0 ^ 2 = w104755 D δ a * a 0 ^ 7 - a 1 * a 2 * v132842 D a 1 3 * v132842 D a 2 3 := by
    unfold w104755; field_simp; ring
  rw [← map_pow, key]
  refine (Valuation.map_sub _ _ _).trans (max_le_max ?_ (le_of_eq (by simp only [map_mul])))
  rw [map_mul, map_pow, h0]
  calc w (w104755 D δ a) * N ^ 7 = N * w (w104755 D δ a) * N ^ 6 := by
         simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ B * N ^ 6 := mul_le_mul_of_nonneg_right hB zero_le

theorem w808324 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) :
    c 2 * v132842 D c 0 3 = c 0 * v132842 D c 2 3 + c 3 * v132842 D c 0 2 := by
  simp only [v132842]; ring

theorem w758504 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) :
    c 3 * v132842 D c 1 2 = c 2 * v132842 D c 1 3 - c 1 * v132842 D c 2 3 := by
  simp only [v132842]; ring

theorem w249778 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (w376869 : (8 : F) ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
  have hD := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  apply mul_left_cancel₀ w376869
  push_cast at hD
  linear_combination hD

theorem w762533 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (w376869 : (8 : F) ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 2 ^ 7 * c 1 * v132842 D c 2 3 = c 0 ^ 7 * c 3 * v132842 D c 0 1 + v641011 c * v132842 D c 1 3 := by
  have hD := w249778 D c w376869 heq
  simp only [v132842, v641011]
  linear_combination (-(c 1 * D (c 3))) * heq + (c 1 * c 3) * hD

theorem w012711 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (w376869 : (8 : F) ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 3 ^ 7 * c 0 * v132842 D c 3 2 = c 1 ^ 7 * c 2 * v132842 D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * v132842 D c 0 2 := by
  have hD := w249778 D c w376869 heq
  simp only [v132842]
  linear_combination (c 0 * D (c 2)) * heq - (c 0 * c 2) * hD

theorem w850462 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    n746359 w (w021641 1 x) = n746359 w x := by
  rw [w540763, w540763]
  simp only [w021641]
  simp
  rw [max_comm (w (x 1)), max_comm (w (x 3))]

theorem w434542 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F) :
    n746359 w (w021641 3 x) = n746359 w x := by
  rw [w540763, w540763]
  simp only [w021641]
  simp
  rw [max_comm (max (w (x 3)) _), max_comm (w (x 1)), max_comm (w (x 3))]

theorem w758779 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x : Fin 4 → F) :
    m768693 D δ (w021641 1 x) 2 ^ 2 = m768693 D δ (w021641 3 x) 0 ^ 2 := by
  simp only [m768693, v015178, w021641, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem w325651 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (h0 : w (a 0) ≠ n746359 w a) (h2 : w (a 2) = n746359 w a) :
    w743370 D w δ a = n746359 w a * w (w409785 D δ a) := by
  simp [w743370, h0, h2]

theorem w277763 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (h0 : w (a 0) = n746359 w a) :
    w743370 D w δ a = n746359 w a * w (w104755 D δ a) := by
  simp [w743370, h0]

theorem w464951 (N M Q q X : Γ) (w221135 : M < N) (w931902 : 0 < M) (w437185 : 0 < X)
    (w128625 : 0 < N) (hqb : N ^ 7 * M * q ≤ M ^ 8 * Q) (hY : (M * Q) ^ 2 ≤ X * N ^ 6) :
    q * Q < X * N ^ 4 := by
  rw [← not_le]
  intro hcon
  have h1 : N ^ 5 * (M * X * N ^ 6) ≤ M ^ 5 * (M * X * N ^ 6) := calc
    N ^ 5 * (M * X * N ^ 6) = N ^ 7 * M * (X * N ^ 4) := by
        simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ N ^ 7 * M * (q * Q) := mul_le_mul_of_nonneg_left hcon zero_le
    _ = (N ^ 7 * M * q) * Q := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ (M ^ 8 * Q) * Q := mul_le_mul_of_nonneg_right hqb zero_le
    _ = M ^ 6 * (M * Q) ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ M ^ 6 * (X * N ^ 6) := mul_le_mul_of_nonneg_left hY zero_le
    _ = M ^ 5 * (M * X * N ^ 6) := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  have h2 := le_of_mul_le_mul_right h1 (mul_pos (mul_pos w931902 w437185) (pow_pos w128625 6))
  exact absurd h2 (not_le.2 (pow_lt_pow_left₀ w221135 zero_le (by norm_num)))

theorem w453713 (N M Q p X m : Γ) (w221135 : M < N) (w437185 : 0 < X) (w128625 : 0 < N)
    (hm : m ≤ (M * Q) ^ 2) (hY : (M * Q) ^ 2 ≤ X * N ^ 6) :
    X * N ^ 13 ≤ Q * N ^ 9 * p → M ^ 7 * m < Q * N ^ 9 * p := by
  intro hL
  calc M ^ 7 * m ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul_of_nonneg_left (hm.trans hY) zero_le
    _ < N ^ 7 * (X * N ^ 6) :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ w221135 zero_le (by norm_num))
        (mul_pos w437185 (pow_pos w128625 6))
    _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ Q * N ^ 9 * p := hL

theorem w159732 (N M Q p X t m : Γ) (w221135 : M < N) (w437185 : 0 < X) (w128625 : 0 < N)
    (w332728 : 0 < Q) (w518570 : 0 < p) (ht : t < 1) (hm : m ≤ max (t * X * N ^ 6) (N * M * Q * p)) :
    X * N ^ 13 ≤ Q * N ^ 9 * p → M ^ 7 * m < Q * N ^ 9 * p := by
  intro hL
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm zero_le) ?_
  rcases max_choice (t * X * N ^ 6) (N * M * Q * p) with e | e <;> rw [e]
  · calc M ^ 7 * (t * X * N ^ 6) ≤ N ^ 7 * (t * X * N ^ 6) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le w221135.le 7) zero_le
      _ = t * (X * N ^ 13) := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
      _ < X * N ^ 13 := mul_lt_of_lt_one_left (mul_pos w437185 (pow_pos w128625 13)) ht
      _ ≤ Q * N ^ 9 * p := hL
  · calc M ^ 7 * (N * M * Q * p) = M ^ 8 * (N * Q * p) := by
           simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
      _ < N ^ 8 * (N * Q * p) :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ w221135 zero_le (by norm_num))
          (mul_pos (mul_pos w128625 w332728) w518570)
      _ = Q * N ^ 9 * p := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl

theorem w901748 (N M Q p X t a m : Γ) (w221135 : M < N) (w128625 : 0 < N)
    (w437185 : 0 < X) (ht : t < 1) (hY : (M * Q) ^ 2 ≤ X * N ^ 6) (hQa : Q ≤ a)
    (hC : a * N ^ 9 * p ≤ max (t * X * N ^ 13) (max (M ^ 7 * m) (M ^ 9 * Q ^ 2)))
    (hm : X * N ^ 13 ≤ Q * N ^ 9 * p → M ^ 7 * m < Q * N ^ 9 * p) :
    p * Q < X * N ^ 4 := by
  rw [← not_le]
  intro hcon
  have hL : X * N ^ 13 ≤ Q * N ^ 9 * p := calc
    X * N ^ 13 = (X * N ^ 4) * N ^ 9 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ (p * Q) * N ^ 9 := mul_le_mul_of_nonneg_right hcon zero_le
    _ = Q * N ^ 9 * p := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  have w944431 : t * X * N ^ 13 < X * N ^ 13 := by
    rw [mul_assoc]; exact mul_lt_of_lt_one_left (mul_pos w437185 (pow_pos w128625 13)) ht
  have w828013 : M ^ 9 * Q ^ 2 < X * N ^ 13 := calc
    M ^ 9 * Q ^ 2 = M ^ 7 * (M * Q) ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    _ ≤ M ^ 7 * (X * N ^ 6) := mul_le_mul_of_nonneg_left hY zero_le
    _ < N ^ 7 * (X * N ^ 6) :=
      mul_lt_mul_of_pos_right (pow_lt_pow_left₀ w221135 zero_le (by norm_num))
        (mul_pos w437185 (pow_pos w128625 6))
    _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
  have hL' : Q * N ^ 9 * p ≤ a * N ^ 9 * p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQa zero_le) zero_le
  exact lt_irrefl _ (lt_of_le_of_lt (hL'.trans hC)
    (max_lt (w944431.trans_le hL) (max_lt (hm hL) (w828013.trans_le hL))))

theorem w955919 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ) (w128625 : 0 < N)
    (hc0 : w (c 0) ≤ N) (hc1 : w (c 1) ≤ N) (w009678 : w (c 2) = N) (hc3 : w (c 3) = N)
    (w254759 : w (v132842 D c 0 1) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2))
    (h23 : w (v132842 D c 2 3) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2)) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2)) ≤ w (v132842 D c 0 2) ∨
      (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2)) ≤ w (v132842 D c 1 3) := by
  generalize hQ : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2)) = Q at w254759 h23 ⊢
  have w332728 : 0 < Q := lt_of_le_of_lt zero_le w254759
  rcases le_or_gt Q (w (v132842 D c 0 2)) with w574193 | w574193
  · exact Or.inl w574193
  rcases le_or_gt Q (w (v132842 D c 1 3)) with h13 | h13
  · exact Or.inr h13
  exfalso
  have hsym : ∀ i j, w (v132842 D c j i) = w (v132842 D c i j) := fun i j => by
    rw [show v132842 D c j i = -v132842 D c i j by simp only [v132842]; ring, Valuation.map_neg]
  have hdiag : ∀ i, w (v132842 D c i i) < Q := fun i => by
    rw [show v132842 D c i i = 0 by simp only [v132842]; ring, map_zero]; exact w332728
  have w214862 : w (v132842 D c 0 3) < Q := by
    have e := congrArg w (w808324 D c)
    rw [map_mul, w009678] at e
    have h : N * w (v132842 D c 0 3) < N * Q := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc w (c 0) * w (v132842 D c 2 3) ≤ N * w (v132842 D c 2 3) :=
              mul_le_mul_of_nonneg_right hc0 zero_le
          _ < N * Q := mul_lt_mul_of_pos_left h23 w128625
      · rw [map_mul, hc3]; exact mul_lt_mul_of_pos_left w574193 w128625
    exact lt_of_mul_lt_mul_left h zero_le
  have h12 : w (v132842 D c 1 2) < Q := by
    have e := congrArg w (w758504 D c)
    rw [map_mul, hc3] at e
    have h : N * w (v132842 D c 1 2) < N * Q := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, w009678]; exact mul_lt_mul_of_pos_left h13 w128625
      · rw [map_mul]
        calc w (c 1) * w (v132842 D c 2 3) ≤ N * w (v132842 D c 2 3) :=
              mul_le_mul_of_nonneg_right hc1 zero_le
          _ < N * Q := mul_lt_mul_of_pos_left h23 w128625
    exact lt_of_mul_lt_mul_left h zero_le
  have w264725 : ∀ r ∈ (Finset.univ : Finset (Fin 4 × Fin 4)), w (v132842 D c r.1 r.2) < Q := by
    rintro ⟨i, j⟩ -
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hdiag _
      | assumption
      | (rw [hsym]; assumption)
  have hlt := (Finset.sup_lt_iff (lt_of_le_of_lt bot_le w332728)).2 w264725
  rw [hQ] at hlt
  exact lt_irrefl Q hlt

theorem w036977 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (w376869 : (8 : F) ≠ 0) (hc : ∀ j, c j ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (w495259 : v132842 D c 0 1 ≠ 0) (hw : w 2 < 1) (hX : X ≠ 0) (w062432 : w022940 D w δ c)
    (hz2 : w211410 D w δ c = X ^ 2) (w830813 : w359541 D w δ c ≤ w 2 * X)
    (w890153 : v081207 w c ^ 8 ≤ o097893 w c) :
    o153732 D w c * f670928 D w c < X := by
  have w573381 : ∀ j, 0 < w (c j) := fun j => zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hc j))
  have hNe := w540763 w c
  have w406249 := w722157 w c
  have w667482 := w850462 w c
  have w641968 := w434542 w c
  set N := n746359 w c with hN
  set M := max (w (c 0)) (w (c 1)) with hM
  set M' := max (w (c 2)) (w (c 3)) with hM'
  set Q := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2) with hQ
  set p := w (v132842 D c 0 1) with hp
  set q := w (v132842 D c 2 3) with hq
  have w437185 : 0 < X := zero_lt_iff.2 hX
  have hMN : M ≤ N := hNe ▸ le_max_left _ _
  have w934228 : M' ≤ N := hNe ▸ le_max_right _ _
  have w931902 : 0 < M := lt_of_lt_of_le (w573381 0) (le_max_left _ _)
  have w128625 : 0 < N := lt_of_lt_of_le w931902 hMN
  have w518570 : 0 < p := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 w495259)
  have hle : ∀ i j, w (v132842 D c i j) ≤ Q := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hpQ : p ≤ Q := hle 0 1
  have w332728 : 0 < Q := lt_of_lt_of_le w518570 hpQ
  have w948180 : e721402 w c = M / N := rfl
  have w718477 : f670928 D w c = Q / N ^ 2 := rfl
  have w934910 : e721402 w c * f670928 D w c = M * Q / N ^ 3 := by
    rw [w948180, w718477, div_mul_div_comm, ← pow_succ']
  by_cases hem : e721402 w c < 1
  swap
  · exfalso
    unfold w022940 at w062432
    simp only [hem, ↓reduceIte] at w062432
    obtain ⟨hA, hnb, -, -⟩ := w062432
    have h1 : M = N := by
      refine le_antisymm hMN (not_lt.1 fun h => hem ?_)
      rw [w948180]; exact (div_lt_one₀ w128625).2 h
    have h2 : M' = N := by
      have e : e721402 w (w023256 c) = M' / N := by
        unfold e721402; rw [w406249]; simp [w023256, hM']
      rw [e, div_eq_one_iff_eq w128625.ne'] at hA
      exact hA
    have w815473 : v081207 w c = 1 := by
      have e : v081207 w c = min M M' / N := rfl
      rw [e, h1, h2, min_self]; exact div_self w128625.ne'
    rw [w815473, one_pow] at w890153
    exact absurd hnb (not_lt.2 w890153)
  have w221135 : M < N := (div_lt_one₀ w128625).1 (w948180 ▸ hem)
  have w306385 := w062432
  unfold w022940 at w306385
  simp only [hem, ↓reduceIte] at w306385
  obtain ⟨hpn, hmn⟩ := w306385
  have hR1 : p * N < M * Q := by
    have h : p / N ^ 2 < M * Q / N ^ 3 := w934910 ▸ hpn
    rw [div_lt_div_iff₀ (pow_pos w128625 2) (pow_pos w128625 3)] at h
    have e2 : p * N ^ 3 = p * N * N ^ 2 := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    rw [e2] at h
    exact lt_of_mul_lt_mul_right h zero_le
  have w043364 : w (m768693 D δ c 2) < M * Q := by
    have h : w (m768693 D δ c 2) / N ^ 3 < M * Q / N ^ 3 := w934910 ▸ hmn
    rw [div_lt_div_iff₀ (pow_pos w128625 3) (pow_pos w128625 3)] at h
    exact lt_of_mul_lt_mul_right h zero_le
  have w453078 : M' = N := by
    refine le_antisymm w934228 (not_lt.1 fun h => ?_)
    have h3 := max_lt w221135 h
    rw [← hNe] at h3
    exact lt_irrefl _ h3
  have w567844 : w (v641011 c) ≤ M ^ 8 := by
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_) <;> rw [map_pow]
    · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 8
    · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 8
  have w308936 : M ^ 8 ≤ w (v641011 c) := by
    have e : v081207 w c = M / N := by
      have e' : v081207 w c = min M M' / N := rfl
      rw [e', w453078, min_eq_left hMN]
    rw [e, div_pow] at w890153
    have h := (div_le_div_iff₀ (pow_pos w128625 8) (pow_pos w128625 8)).1 w890153
    exact le_of_mul_le_mul_right h (pow_pos w128625 8)
  have w155652 : w (v641011 c) = M ^ 8 := le_antisymm w567844 w308936
  have w026128 : v641011 c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold v641011; linear_combination heq
  have h23 : w (c 2) = w (c 3) := by
    by_contra w713276
    have hlt : w (v641011 c) < N ^ 8 := w155652 ▸ pow_lt_pow_left₀ w221135 zero_le (by norm_num)
    rcases lt_or_gt_of_ne w713276 with h | h
    · have hm : M' = w (c 3) := max_eq_right h.le
      have e : w (v641011 c) = w (c 3 ^ 8) := by
        rw [w026128]
        exact Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num))
      rw [e, map_pow, ← hm, w453078] at hlt
      exact lt_irrefl _ hlt
    · have hm : M' = w (c 2) := max_eq_left h.le
      have e : w (v641011 c) = w (c 2 ^ 8) := by
        rw [w026128]
        exact Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num))
      rw [e, map_pow, ← hm, w453078] at hlt
      exact lt_irrefl _ hlt
  have w009678 : w (c 2) = N := by
    rw [← w453078, hM', h23, max_self]
  have hc3 : w (c 3) = N := h23 ▸ w009678
  have hc0 : w (c 0) ≤ M := le_max_left _ _
  have hc1 : w (c 1) ≤ M := le_max_right _ _
  have w336380 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact mul_le_one' hw.le hw.le
  have w914855 : e721402 w c ≠ 0 := by
    rw [w948180]; exact div_ne_zero w931902.ne' w128625.ne'
  have hnb : o097893 w c = e721402 w c ^ 8 := by
    have e : o097893 w c = w (v641011 c) / N ^ 8 := rfl
    rw [e, w155652, w948180, div_pow]
  have w056908 : p531163 D w c = (e721402 w c * f670928 D w c) ^ 4 := by
    unfold p531163
    rw [hnb, max_eq_left (mul_le_of_le_one_left zero_le w336380)]
    field_simp
  have hY : (M * Q) ^ 2 ≤ X * N ^ 6 := by
    have h1 : p531163 D w c ≤ X ^ 2 := hz2 ▸ le_max_of_le_left (le_max_right _ _)
    rw [w056908, w934910] at h1
    have h2 : ((M * Q / N ^ 3) ^ 2) ^ 2 ≤ X ^ 2 := by rw [← pow_mul]; exact h1
    have h3 := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (2 : ℕ) ≠ 0)).1 h2
    rw [div_pow, div_le_iff₀ (pow_pos (pow_pos w128625 3) 2), ← pow_mul] at h3
    exact h3
  have hgoal : o153732 D w c * f670928 D w c = max p q * Q / N ^ 4 := by
    have e : o153732 D w c = max p q / N ^ 2 := rfl
    rw [e, w718477, div_mul_div_comm, ← pow_add]
  have hqb : N ^ 7 * M * q ≤ M ^ 8 * Q := by
    have w740289 : M ^ 7 * N * p < M ^ 8 * Q := by
      calc M ^ 7 * N * p = M ^ 7 * (p * N) := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
        _ < M ^ 7 * (M * Q) := mul_lt_mul_of_pos_left hR1 (pow_pos w931902 7)
        _ = M ^ 8 * Q := by simp only [pow_succ, pow_zero, one_mul] ; ac_rfl
    rcases le_total (w (c 0)) (w (c 1)) with w254759 | w254759
    · have hm : M = w (c 1) := max_eq_right w254759
      have e := congrArg w (w762533 D c w376869 heq)
      rw [map_mul, map_mul, map_pow, w009678, ← hm] at e
      rw [e]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_mul, map_pow, hc3]
        calc w (c 0) ^ 7 * N * p ≤ M ^ 7 * N * p :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ zero_le hc0 7) zero_le) zero_le
          _ ≤ M ^ 8 * Q := w740289.le
      · rw [map_mul]; exact mul_le_mul' w567844 (hle 1 3)
    · have hm : M = w (c 0) := max_eq_left w254759
      have e := congrArg w (w012711 D c w376869 heq)
      have w732993 : w (v132842 D c 3 2) = q := by
        rw [hq, show v132842 D c 3 2 = -v132842 D c 2 3 by simp only [v132842]; ring, Valuation.map_neg]
      rw [map_mul, map_mul, map_pow, hc3, ← hm, w732993] at e
      rw [e]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · have w173049 : w (v132842 D c 1 0) = p := by
          rw [hp, show v132842 D c 1 0 = -v132842 D c 0 1 by simp only [v132842]; ring, Valuation.map_neg]
        rw [map_mul, map_mul, map_pow, w009678, w173049]
        calc w (c 1) ^ 7 * N * p ≤ M ^ 7 * N * p :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ zero_le hc1 7) zero_le) zero_le
          _ ≤ M ^ 8 * Q := w740289.le
      · rw [map_mul]
        refine mul_le_mul' ?_ (hle 0 2)
        rw [Valuation.map_sub_swap]; exact w567844

  rw [hgoal, div_lt_iff₀ (pow_pos w128625 4)]
  unfold w359541 at w830813
  split_ifs at w830813 with w740289
  · have h := lt_of_le_of_lt w830813 (mul_lt_of_lt_one_left w437185 hw)
    rw [hgoal, div_lt_iff₀ (pow_pos w128625 4)] at h
    exact h
  have w595813 : ∀ k, w743370 D w δ (w021641 k c) ≤ w 2 * X := fun k =>
    le_trans (Finset.le_sup (f := fun k => w743370 D w δ (w021641 k c)) (Finset.mem_univ k)) w830813
  have w050660 : w (c 0) ≠ N := (lt_of_le_of_lt hc0 w221135).ne
  have w348648 : w (c 1) ≠ N := (lt_of_le_of_lt hc1 w221135).ne
  have hB0 : N * w (w409785 D δ c) ≤ w 2 * X := by
    have h := w595813 0
    rw [show w021641 0 c = c from rfl, w325651 D w δ c w050660 w009678] at h
    exact h
  have hB1 : N * w (w409785 D δ (w021641 1 c)) ≤ w 2 * X := by
    have h := w595813 1
    rw [w325651 D w δ (w021641 1 c) (w667482 ▸ w348648) (w667482 ▸ hc3), w667482] at h
    exact h
  have w789047 : N * w (w104755 D δ (w021641 3 c)) ≤ w 2 * X := by
    have h := w595813 3
    rw [w277763 D w δ (w021641 3 c) (w641968 ▸ hc3), w641968] at h
    exact h
  have w819175 := w408086 D w δ c N M Q (w 2 * X) w009678 hc3 w128625.ne' hc0 w567844
    (hle 1 3) hB0
  have w821773 := w408086 D w δ (w021641 1 c) N M Q (w 2 * X) hc3 w009678 w128625.ne' hc1
    (by show w (c 1 ^ 8 - c 0 ^ 8) ≤ M ^ 8; rw [Valuation.map_sub_swap]; exact w567844)
    (hle 0 2) hB1
  have w234689 := w078646 D w δ (w021641 3 c) N (w 2 * X) hc3 w128625.ne' w789047
  have hp1 : w (v132842 D (w021641 1 c) 0 1) = p := by
    rw [hp, show v132842 D (w021641 1 c) 0 1 = -v132842 D c 0 1 by simp only [v132842, w021641]; simp,
      Valuation.map_neg]
  have h13 : w (v132842 D (w021641 1 c) 1 3) = w (v132842 D c 0 2) := rfl
  rw [hp1, h13, ← map_pow, w758779, map_pow] at w821773
  have w078760 : w (m768693 D δ (w021641 3 c) 0) ^ 2 ≤ max (w 2 * X * N ^ 6) (N * M * Q * p) := by
    refine w234689.trans (max_le_max le_rfl ?_)
    have e1 : w (w021641 3 c 1) = N := w009678
    have w694113 : w (v132842 D (w021641 3 c) 2 3) = p := by
      rw [hp, show v132842 D (w021641 3 c) 2 3 = -v132842 D c 0 1 by simp only [v132842, w021641]; simp,
        Valuation.map_neg]
    have w033666 : w (v132842 D (w021641 3 c) 1 3) ≤ Q := by
      rw [show v132842 D (w021641 3 c) 1 3 = -v132842 D c 0 2 by simp only [v132842, w021641]; simp,
        Valuation.map_neg]
      exact hle 0 2
    rw [e1, w694113]
    exact mul_le_mul_of_nonneg_right (mul_le_mul' (mul_le_mul_of_nonneg_left hc1 zero_le) w033666)
      zero_le

  have w497520 : p < Q := by
    have h : N * p < N * Q := by
      calc N * p = p * N := mul_comm _ _
        _ < M * Q := hR1
        _ ≤ N * Q := mul_le_mul_of_nonneg_right hMN zero_le
    exact lt_of_mul_lt_mul_left h zero_le
  have w071167 : q < Q := by
    have h : N ^ 7 * M * q < N ^ 7 * M * Q := by
      calc N ^ 7 * M * q ≤ M ^ 8 * Q := hqb
        _ = M ^ 7 * (M * Q) := by rw [pow_succ, mul_assoc]
        _ < N ^ 7 * (M * Q) :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ w221135 zero_le (by norm_num))
            (mul_pos w931902 w332728)
        _ = N ^ 7 * M * Q := (mul_assoc _ _ _).symm
    exact lt_of_mul_lt_mul_left h zero_le
  have w235015 := w955919 D w c N w128625 (hc0.trans hMN) (hc1.trans hMN) w009678 hc3
    w497520 w071167
  have w424050 := w464951 N M Q q X w221135 w931902 w437185 w128625 hqb hY
  have w038182 : p * Q < X * N ^ 4 := by
    rcases w235015 with w574193 | h13
    · exact w901748 N M Q p X (w 2) _ _ w221135 w128625 w437185 hw hY w574193 w821773
        (w159732 N M Q p X (w 2) _ w221135 w437185 w128625 w332728 w518570 hw w078760)
    · exact w901748 N M Q p X (w 2) _ _ w221135 w128625 w437185 hw hY h13 w819175
        (w453713 N M Q p X _ w221135 w437185 w128625
          (pow_le_pow_left₀ zero_le w043364.le 2) hY)
  rcases max_choice p q with e | e <;> rw [e]
  · exact w038182
  · exact w424050

theorem w789334 (hR : v667774) (hC : Choice) (hT : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : w897359 D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = w002935 (algebraMap K F z) i a) (w491845 : v359527 D S.w579066 S.δ0 b X)
    (w743437 : v081207 S.w579066 b ^ 8 ≤ o097893 S.w579066 b) :
    o153732 D S.w579066 b * f670928 D S.w579066 b < X := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w376869 : (8 : F) ≠ 0 := by
    have e : (8 : F) = algebraMap K F 8 := (map_ofNat (algebraMap K F) 8).symm
    rw [e]; exact (map_ne_zero _).2 (by norm_num)
  have w740289 : S.w579066 2 < 1 := by simpa using S.small
  have hX : X ≠ 0 := htop.1.1
  obtain ⟨⟨s, hs, hz2, w830813⟩, -⟩ := w491845
  have w754092 : w897359 D b := by
    have h := (hC K F D S.w579066 S.δ0 a (algebraMap K F z) w740289 S.w121116 hζ ha (i, false)).1
    rw [hb]; exact h
  cases s
  · exact w036977 D S.w579066 S.δ0 b X w376869 w754092.ne w754092.eq
      (w754092.w727026 0 1 (by decide)) w740289 hX hs hz2 w830813 w743437
  · have w596868 : w897359 D (w023256 b) := by
      have h := (hC K F D S.w579066 S.δ0 a (algebraMap K F z) w740289 S.w121116 hζ ha (i, true)).1
      rw [hb]; exact h
    have key := w036977 D S.w579066 S.δ0 (w023256 b) X w376869 w596868.ne w596868.eq
      (w596868.w727026 0 1 (by decide)) w740289 hX hs hz2 w830813
      (by rw [w622610, w610597 _ _ w754092.eq]; exact w743437)
    rwa [w969760, w406907] at key

theorem w870707 {F : Type} (b : Fin 4 → F) (i : Fin 4) :
    w023256 b i = b (i + 2) := by
  fin_cases i <;> rfl

theorem w144946 (i : Fin 4) : i + 2 + 2 = i := by
  fin_cases i <;> rfl

theorem w594937 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    n746359 w (w023256 b) = n746359 w b := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    show w (w023256 b i) ≤ _
    rw [w870707]
    exact Finset.le_sup (f := fun j => w (b j)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    show w (b i) ≤ _
    calc w (b i) = w (w023256 b (i + 2)) := by
          rw [w870707, w144946]
      _ ≤ _ := Finset.le_sup (f := fun j => w (w023256 b j)) (Finset.mem_univ _)

theorem w962480 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (i j : Fin 4) :
    v132842 D (w023256 b) i j = v132842 D b (i + 2) (j + 2) := by
  simp only [v132842, w870707]

theorem w385400 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    f670928 D w (w023256 b) = f670928 D w b := by
  unfold f670928
  rw [w594937]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    show w (v132842 D (w023256 b) q.1 q.2) ≤ _
    rw [w962480]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · refine Finset.sup_le fun q _ => ?_
    show w (v132842 D b q.1 q.2) ≤ _
    calc w (v132842 D b q.1 q.2) = w (v132842 D (w023256 b) (q.1 + 2) (q.2 + 2)) := by
          rw [w962480, w144946, w144946]
      _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D (w023256 b) q.1 q.2))
          (Finset.mem_univ (q.1 + 2, q.2 + 2))

theorem w735672 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    o153732 D w (w023256 b) = o153732 D w b := by
  unfold o153732
  rw [w594937, w962480, w962480, max_comm]
  rfl

theorem w837756 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    v081207 w (w023256 b) = v081207 w b := by
  unfold v081207
  rw [w594937, min_comm]
  rfl

theorem w161305 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : o097893 w (w023256 b) = o097893 w b := by
  unfold o097893
  rw [w594937]
  congr 2
  show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
  linear_combination (-1 : F) * heq
theorem w365427 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hc : ∀ j, c j ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hw : w 2 < 1)
    (w743437 : v081207 w c ^ 8 ≤ o097893 w c) (hG : o153732 D w c * f670928 D w c < X) (hs : w022940 D w δ c)
    (hz2 : w211410 D w δ c = X ^ 2) : w (w936138 D c) = X := by
  have hle : ∀ j, w (c j) ≤ n746359 w c := fun j =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  have hpos : ∀ j, 0 < w (c j) := fun j => (Valuation.pos_iff w).2 (hc j)
  have w595136 : 0 < n746359 w c := lt_of_lt_of_le (hpos 0) (hle 0)
  have hm0 : 0 < max (w (c 0)) (w (c 1)) := lt_of_lt_of_le (hpos 0) (le_max_left _ _)
  have hmN : max (w (c 0)) (w (c 1)) ≤ n746359 w c := max_le (hle 0) (hle 1)
  have w127206 : n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
    apply le_antisymm
    · refine Finset.sup_le fun j _ => ?_
      show w (c j) ≤ _
      fin_cases j <;> simp
    · exact max_le hmN (max_le (hle 2) (hle 3))
  have hem : e721402 w c < 1 := by
    by_contra hcon
    unfold w022940 at hs
    rw [if_neg hcon] at hs
    obtain ⟨h1, h2, -, -⟩ := hs
    have w651144 : max (w (c 0)) (w (c 1)) = n746359 w c :=
      le_antisymm hmN (not_lt.1 fun h => hcon ((div_lt_one₀ w595136).2 h))
    have h23 : max (w (c 2)) (w (c 3)) = n746359 w c := by
      have : e721402 w (w023256 c) = max (w (c 2)) (w (c 3)) / n746359 w c := by
        unfold e721402; rw [w594937]; rfl
      rw [this, div_eq_one_iff_eq w595136.ne'] at h1
      exact h1
    have w815473 : v081207 w c = 1 := by
      unfold v081207; rw [w651144, h23, min_self, div_self w595136.ne']
    rw [w815473, one_pow] at w743437
    exact absurd (lt_of_le_of_lt w743437 h2) (lt_irrefl _)
  have w930122 : max (w (c 0)) (w (c 1)) < n746359 w c := (div_lt_one₀ w595136).1 hem
  have h23 : max (w (c 2)) (w (c 3)) = n746359 w c := by
    rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with h | h
    · rw [w127206, max_eq_right h]
    · exfalso; rw [w127206, max_eq_left h] at w930122; exact lt_irrefl _ w930122
  have w890153 : v081207 w c = e721402 w c := by
    unfold v081207 e721402; rw [h23, min_eq_left hmN]
  have w304012 : e721402 w c ≠ 0 := div_ne_zero hm0.ne' w595136.ne'
  have hmem : max (w (c 0)) (w (c 1)) = e721402 w c * n746359 w c :=
    (div_mul_cancel₀ _ w595136.ne').symm
  have w570318 : w (v641011 c) ≤ max (w (c 0)) (w (c 1)) ^ 8 := by
    unfold v641011
    refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_) <;> rw [Valuation.map_pow]
    · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 8
    · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 8
  have hnb : o097893 w c = e721402 w c ^ 8 := by
    apply le_antisymm
    · unfold o097893 e721402
      rw [div_pow, div_le_iff₀ (pow_pos w595136 8), div_mul_cancel₀ _ (pow_ne_zero 8 w595136.ne')]
      exact w570318
    · rw [← w890153]; exact w743437
  have hbe : w (v641011 c) = max (w (c 0)) (w (c 1)) ^ 8 := by
    have := hnb
    unfold o097893 e721402 at this
    rw [div_pow, div_left_inj' (pow_ne_zero 8 w595136.ne')] at this
    exact this
  have hc3 : w (c 3) = n746359 w c := by
    by_contra h3
    have w977972 : w (c 3) < n746359 w c := lt_of_le_of_ne (hle 3) h3
    have h2 : w (c 2) = n746359 w c := by
      rcases le_total (w (c 2)) (w (c 3)) with h | h
      · rw [max_eq_right h] at h23; exact absurd h23 h3
      · rw [max_eq_left h] at h23; exact h23
    have hdiff : v641011 c = c 2 ^ 8 - c 3 ^ 8 := by unfold v641011; linear_combination heq
    have w573381 : w (c 2 ^ 8 - c 3 ^ 8) = n746359 w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_left, Valuation.map_pow, h2]
      rw [Valuation.map_pow, Valuation.map_pow, h2]
      exact pow_lt_pow_left₀ w977972 zero_le (by norm_num)
    rw [← hdiff, hbe] at w573381
    exact absurd w573381 (pow_lt_pow_left₀ w930122 zero_le (by norm_num)).ne
  have hsum : w (c 0 + c 1) = max (w (c 0)) (w (c 1)) := by
    have hfac : v641011 c =
        (c 0 + c 1) * ((c 0 - c 1) * ((c 0 ^ 2 + c 1 ^ 2) * (c 0 ^ 4 + c 1 ^ 4))) := by
      unfold v641011; ring
    have w344415 : w (c 0 ^ 2 + c 1 ^ 2) ≤ max (w (c 0)) (w (c 1)) ^ 2 := by
      refine le_trans (Valuation.map_add w _ _) (max_le ?_ ?_) <;> rw [Valuation.map_pow]
      · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 2
      · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 2
    have w122819 : w (c 0 ^ 4 + c 1 ^ 4) ≤ max (w (c 0)) (w (c 1)) ^ 4 := by
      refine le_trans (Valuation.map_add w _ _) (max_le ?_ ?_) <;> rw [Valuation.map_pow]
      · exact pow_le_pow_left₀ zero_le (le_max_left _ _) 4
      · exact pow_le_pow_left₀ zero_le (le_max_right _ _) 4
    have w220781 : w ((c 0 - c 1) * ((c 0 ^ 2 + c 1 ^ 2) * (c 0 ^ 4 + c 1 ^ 4))) ≤
        max (w (c 0)) (w (c 1)) ^ 7 := by
      rw [Valuation.map_mul, Valuation.map_mul]
      calc _ ≤ max (w (c 0)) (w (c 1)) *
            (max (w (c 0)) (w (c 1)) ^ 2 * max (w (c 0)) (w (c 1)) ^ 4) :=
            mul_le_mul' (Valuation.map_sub w _ _) (mul_le_mul' w344415 w122819)
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    refine le_antisymm (Valuation.map_add w _ _) (not_lt.1 fun hlt => ?_)
    have w150494 : w (v641011 c) < max (w (c 0)) (w (c 1)) ^ 8 := by
      rw [hfac, Valuation.map_mul]
      calc _ ≤ w (c 0 + c 1) * max (w (c 0)) (w (c 1)) ^ 7 := mul_le_mul' le_rfl w220781
        _ < max (w (c 0)) (w (c 1)) * max (w (c 0)) (w (c 1)) ^ 7 :=
            mul_lt_mul_of_pos_right hlt (pow_pos hm0 7)
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    exact absurd hbe w150494.ne
  have w336380 : w 4 ≤ 1 := by
    have h4 : (4 : F) = 2 * 2 := by norm_num
    rw [h4, Valuation.map_mul]; exact mul_le_one' hw.le hw.le
  have w056908 : p531163 D w c = (f670928 D w c * e721402 w c) ^ 4 := by
    unfold p531163
    rw [hnb, max_eq_left (mul_le_of_le_one_left' w336380),
      div_eq_iff (mul_ne_zero (pow_ne_zero _ w304012) (pow_ne_zero _ w304012))]
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have w699649 : w211410 D w δ c = max ((o153732 D w c * f670928 D w c) ^ 2) ((f670928 D w c * e721402 w c) ^ 4) := by
    unfold w211410
    rw [if_neg (by rw [hnb]; exact lt_irrefl _), w056908, max_eq_left zero_le]
  have hX : X = (f670928 D w c * e721402 w c) ^ 2 := by
    have hlt : (o153732 D w c * f670928 D w c) ^ 2 < X ^ 2 := pow_lt_pow_left₀ hG zero_le two_ne_zero
    rw [hz2] at w699649
    have h4 : X ^ 2 = ((f670928 D w c * e721402 w c) ^ 2) ^ 2 := by
      rcases le_total ((o153732 D w c * f670928 D w c) ^ 2) ((f670928 D w c * e721402 w c) ^ 4) with h | h
      · calc X ^ 2 = _ := w699649
          _ = (f670928 D w c * e721402 w c) ^ 4 := max_eq_right h
          _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · rw [max_eq_left h] at w699649; exact absurd w699649 hlt.ne'
    rcases lt_trichotomy X ((f670928 D w c * e721402 w c) ^ 2) with h | h | h
    · exact absurd h4 (pow_lt_pow_left₀ h zero_le two_ne_zero).ne
    · exact h
    · exact absurd h4 (pow_lt_pow_left₀ h zero_le two_ne_zero).ne'
  have w076856 : 0 < f670928 D w c := by
    by_contra h
    have h0 : f670928 D w c = 0 := le_antisymm (not_lt.1 h) zero_le
    rw [h0, zero_mul, zero_pow two_ne_zero] at hX
    rw [hX] at hG
    exact not_lt.2 zero_le hG
  have hnn : o153732 D w c < f670928 D w c * e721402 w c ^ 2 := by
    refine lt_of_mul_lt_mul_right (a := f670928 D w c) ?_ zero_le
    calc o153732 D w c * f670928 D w c < X := hG
      _ = f670928 D w c * e721402 w c ^ 2 * f670928 D w c := by
        rw [hX]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hP : ∀ i j, w (v132842 D c i j) ≤ f670928 D w c * n746359 w c ^ 2 := by
    intro i j
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 w595136.ne')]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hswap : ∀ i j, w (v132842 D c j i) = w (v132842 D c i j) := by
    intro i j; unfold v132842; exact Valuation.map_sub_swap w _ _
  have w094430 : 0 < f670928 D w c * n746359 w c ^ 2 := mul_pos w076856 (pow_pos w595136 2)
  have w489504 := hs
  unfold w022940 at w489504
  rw [if_pos hem] at w489504
  have w378294 : w (v132842 D c 0 1) < e721402 w c * f670928 D w c * n746359 w c ^ 2 :=
    (div_lt_iff₀ (pow_pos w595136 2)).1 w489504.1
  have w081496 : w (v132842 D c 0 1) < f670928 D w c * n746359 w c ^ 2 :=
    lt_of_lt_of_le w378294 (mul_le_mul' (mul_le_of_le_one_left' hem.le) le_rfl)
  have w172231 : w (v132842 D c 2 3) < f670928 D w c * n746359 w c ^ 2 := by
    calc w (v132842 D c 2 3) ≤ max (w (v132842 D c 0 1)) (w (v132842 D c 2 3)) := le_max_right _ _
      _ = o153732 D w c * n746359 w c ^ 2 := (div_mul_cancel₀ _ (pow_ne_zero 2 w595136.ne')).symm
      _ < f670928 D w c * n746359 w c ^ 2 := mul_lt_mul_of_pos_right
          (lt_of_lt_of_le hnn (mul_le_of_le_one_right' (pow_le_one' hem.le 2))) (pow_pos w595136 2)
  have hQ : max (w (v132842 D c 3 0)) (w (v132842 D c 3 1)) = f670928 D w c * n746359 w c ^ 2 := by
    refine le_antisymm (max_le (hP 3 0) (hP 3 1)) (not_lt.1 fun hlt => ?_)
    have w687945 := lt_of_le_of_lt (le_max_left _ _) hlt
    have h31 := lt_of_le_of_lt (le_max_right _ _) hlt
    have w186242 : ∀ k, w (v132842 D c 3 k) < f670928 D w c * n746359 w c ^ 2 →
        w (v132842 D c 2 k) < f670928 D w c * n746359 w c ^ 2 := by
      intro k hk
      have w759487 : c 3 * v132842 D c 2 k = c 2 * v132842 D c 3 k + c k * v132842 D c 2 3 := by unfold v132842; ring
      refine lt_of_mul_lt_mul_left (a := n746359 w c) ?_ zero_le
      calc n746359 w c * w (v132842 D c 2 k) = w (c 3 * v132842 D c 2 k) := by rw [Valuation.map_mul, hc3]
        _ = w (c 2 * v132842 D c 3 k + c k * v132842 D c 2 3) := by rw [w759487]
        _ ≤ max (w (c 2 * v132842 D c 3 k)) (w (c k * v132842 D c 2 3)) :=      Valuation.map_add w _ _
        _ < n746359 w c * (f670928 D w c * n746359 w c ^ 2) := by
          rw [Valuation.map_mul, Valuation.map_mul]
          refine max_lt ?_ ?_
          · calc w (c 2) * w (v132842 D c 3 k) ≤ n746359 w c * w (v132842 D c 3 k) := mul_le_mul' (hle 2) le_rfl
              _ < _ := mul_lt_mul_of_pos_left hk w595136
          · calc w (c k) * w (v132842 D c 2 3) ≤ n746359 w c * w (v132842 D c 2 3) := mul_le_mul' (hle k) le_rfl
              _ < _ := mul_lt_mul_of_pos_left w172231 w595136
    have hii : ∀ i, w (v132842 D c i i) < f670928 D w c * n746359 w c ^ 2 := fun i => by
      unfold v132842; rw [sub_self, Valuation.map_zero]; exact w094430
    have w739633 := w186242 0 w687945
    have h21 := w186242 1 h31
    have w574193 : w (v132842 D c 0 2) < f670928 D w c * n746359 w c ^ 2 := by rw [hswap]; exact w739633
    have h12 : w (v132842 D c 1 2) < f670928 D w c * n746359 w c ^ 2 := by rw [hswap]; exact h21
    have w214862 : w (v132842 D c 0 3) < f670928 D w c * n746359 w c ^ 2 := by rw [hswap]; exact w687945
    have h13 : w (v132842 D c 1 3) < f670928 D w c * n746359 w c ^ 2 := by rw [hswap]; exact h31
    have w754179 : w (v132842 D c 1 0) < f670928 D w c * n746359 w c ^ 2 := by rw [hswap]; exact w081496
    have h32 : w (v132842 D c 3 2) < f670928 D w c * n746359 w c ^ 2 := by rw [hswap]; exact w172231
    have w264725 : ∀ i j, w (v132842 D c i j) < f670928 D w c * n746359 w c ^ 2 := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        first
          | exact hii _ | exact w081496 | exact w574193 | exact w214862 | exact w754179 | exact h12
          | exact h13 | exact w739633 | exact h21 | exact w172231 | exact w687945 | exact h31
          | exact h32
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2))
    have hsup : f670928 D w c * n746359 w c ^ 2 = w (v132842 D c q.1 q.2) := by
      rw [← hq]; unfold f670928; exact div_mul_cancel₀ _ (pow_ne_zero 2 w595136.ne')
    exact lt_irrefl _ (hsup ▸ w264725 q.1 q.2)
  have he : v132842 D c 3 0 * c 1 - v132842 D c 3 1 * c 0 = c 3 * v132842 D c 1 0 := by unfold v132842; ring
  have w000881 : w (c 3 * v132842 D c 1 0) < max (w (c 0)) (w (c 1)) * (f670928 D w c * n746359 w c ^ 2) := by
    rw [Valuation.map_mul, hc3, hswap, hmem]
    calc n746359 w c * w (v132842 D c 0 1) < n746359 w c * (e721402 w c * f670928 D w c * n746359 w c ^ 2) :=
          mul_lt_mul_of_pos_left w378294 w595136
      _ = e721402 w c * n746359 w c * (f670928 D w c * n746359 w c ^ 2) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have w036682 : w (v132842 D c 3 0 + v132842 D c 3 1) = f670928 D w c * n746359 w c ^ 2 := by
    rcases le_total (w (c 1)) (w (c 0)) with w254759 | w254759
    · rw [max_eq_left w254759] at w000881 hsum
      have hu : w (v132842 D c 3 0) = f670928 D w c * n746359 w c ^ 2 := by
        by_contra hu
        have hu' := lt_of_le_of_ne (hP 3 0) hu
        have w573381 : w (v132842 D c 3 1) = f670928 D w c * n746359 w c ^ 2 := by
          rcases le_total (w (v132842 D c 3 0)) (w (v132842 D c 3 1)) with h | h
          · rw [max_eq_right h] at hQ; exact hQ
          · rw [max_eq_left h] at hQ; exact absurd hQ hu
        have h1 : w (v132842 D c 3 0 * c 1) = w (v132842 D c 3 1) * w (c 0) := by
          rw [show v132842 D c 3 0 * c 1 = v132842 D c 3 1 * c 0 + c 3 * v132842 D c 1 0 by rw [← he]; ring]
          rw [Valuation.map_add_eq_of_lt_left, Valuation.map_mul]
          simp only [Valuation.map_mul] at w000881 ⊢; rw [w573381]; exact w000881.trans_eq (mul_comm _ _)
        have h2 : w (v132842 D c 3 0 * c 1) < w (v132842 D c 3 1) * w (c 0) := by
          rw [Valuation.map_mul, w573381]
          calc w (v132842 D c 3 0) * w (c 1) ≤ w (v132842 D c 3 0) * w (c 0) := mul_le_mul' le_rfl w254759
            _ < f670928 D w c * n746359 w c ^ 2 * w (c 0) := mul_lt_mul_of_pos_right hu' (hpos 0)
        exact absurd h1 h2.ne
      have h3 : (v132842 D c 3 0 + v132842 D c 3 1) * c 0 = v132842 D c 3 0 * (c 0 + c 1) - c 3 * v132842 D c 1 0 := by
        rw [← he]; ring
      have h4 : w ((v132842 D c 3 0 + v132842 D c 3 1) * c 0) = f670928 D w c * n746359 w c ^ 2 * w (c 0) := by
        rw [h3, Valuation.map_sub_eq_of_lt_left, Valuation.map_mul, hu, hsum]
        simp only [Valuation.map_mul] at w000881 ⊢; rw [hu, hsum]
        exact w000881.trans_eq (mul_comm _ _)
      rw [Valuation.map_mul] at h4
      exact mul_right_cancel₀ (hpos 0).ne' h4
    · rw [max_eq_right w254759] at w000881 hsum
      have w573381 : w (v132842 D c 3 1) = f670928 D w c * n746359 w c ^ 2 := by
        by_contra w573381
        have hv' := lt_of_le_of_ne (hP 3 1) w573381
        have hu : w (v132842 D c 3 0) = f670928 D w c * n746359 w c ^ 2 := by
          rcases le_total (w (v132842 D c 3 0)) (w (v132842 D c 3 1)) with h | h
          · rw [max_eq_right h] at hQ; exact absurd hQ w573381
          · rw [max_eq_left h] at hQ; exact hQ
        have h1 : w (v132842 D c 3 0 * c 1) = f670928 D w c * n746359 w c ^ 2 * w (c 1) := by
          rw [Valuation.map_mul, hu]
        have h2 : w (v132842 D c 3 0 * c 1) < f670928 D w c * n746359 w c ^ 2 * w (c 1) := by
          rw [show v132842 D c 3 0 * c 1 = v132842 D c 3 1 * c 0 + c 3 * v132842 D c 1 0 by rw [← he]; ring]
          refine lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt ?_ ?_)
          · rw [Valuation.map_mul]
            calc w (v132842 D c 3 1) * w (c 0) ≤ w (v132842 D c 3 1) * w (c 1) := mul_le_mul' le_rfl w254759
              _ < f670928 D w c * n746359 w c ^ 2 * w (c 1) := mul_lt_mul_of_pos_right hv' (hpos 1)
          · exact w000881.trans_eq (mul_comm _ _)
        exact absurd h1 h2.ne
      have h3 : (v132842 D c 3 0 + v132842 D c 3 1) * c 1 = v132842 D c 3 1 * (c 0 + c 1) + c 3 * v132842 D c 1 0 := by
        rw [← he]; ring
      have h4 : w ((v132842 D c 3 0 + v132842 D c 3 1) * c 1) = f670928 D w c * n746359 w c ^ 2 * w (c 1) := by
        rw [h3, Valuation.map_add_eq_of_lt_left, Valuation.map_mul, w573381, hsum]
        simp only [Valuation.map_mul] at w000881 ⊢; rw [w573381, hsum]
        exact w000881.trans_eq (mul_comm _ _)
      rw [Valuation.map_mul] at h4
      exact mul_right_cancel₀ (hpos 1).ne' h4
  have htop : w936138 D c = (v132842 D c 3 0 + v132842 D c 3 1) ^ 2 * (c 0 + c 1) ^ 2 / c 3 ^ 6 := by
    unfold w936138 v132842; rw [map_add]; ring
  rw [htop, Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
    Valuation.map_pow, w036682, hsum, hc3, hX, hmem, div_eq_iff (pow_ne_zero 6 w595136.ne')]
  simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem w253988 (hR : v667774) (hC : Choice) (hT : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : w897359 D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = w002935 (algebraMap K F z) i a) (w491845 : v359527 D S.w579066 S.δ0 b X)
    (w743437 : v081207 S.w579066 b ^ 8 ≤ o097893 S.w579066 b) (hG : o153732 D S.w579066 b * f670928 D S.w579066 b < X) (s : Bool)
    (hs : w022940 D S.w579066 S.δ0 (v992182 s b)) (hz2 : w211410 D S.w579066 S.δ0 (v992182 s b) = X ^ 2) :
    S.w579066 (w936138 D (v992182 s b)) = X := by
  have w503105 : S.w579066 2 < 1 := by simpa using S.small
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w132298 := (hC K F D S.w579066 S.δ0 a (algebraMap K F z) w503105 S.w121116 hz' ha (i, s)).1
  have w110028 := (hC K F D S.w579066 S.δ0 a (algebraMap K F z) w503105 S.w121116 hz' ha (i, false)).1
  subst hb
  refine w365427 D S.w579066 S.δ0 (v992182 s (w002935 (algebraMap K F z) i a)) X w132298.ne
    w132298.eq w503105 ?_ ?_ hs hz2
  · cases s
    · exact w743437
    · show v081207 S.w579066 (w023256 _) ^ 8 ≤ o097893 S.w579066 (w023256 _)
      rw [w837756,
        w161305 _ (w002935 (algebraMap K F z) i a) w110028.eq]
      exact w743437
  · cases s
    · exact hG
    · show o153732 D S.w579066 (w023256 _) * f670928 D S.w579066 (w023256 _) < X
      rw [w735672, w385400]
      exact hG

theorem w641247 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (hw : w 2 < 1)
    (h3 : w (c 3) = n746359 w c) (hnb : o097893 w c = e721402 w c ^ 8) :
    w (w936138 D c) ^ 2 ≤ p531163 D w c := by
  have w595136 : n746359 w c ≠ 0 := by rw [← h3]; exact (map_ne_zero w).2 (hc 3)
  have hc0 : w (c 0) ≠ 0 := (map_ne_zero w).2 (hc 0)
  have w336380 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact mul_le_one' hw.le hw.le
  have w304012 : e721402 w c ≠ 0 := by
    rw [e721402]
    exact div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hc0) (le_max_left _ _))) w595136
  have hpos : p531163 D w c = f670928 D w c ^ 4 * e721402 w c ^ 4 := by
    rw [p531163, hnb, max_eq_left (mul_le_of_le_one_left' w336380)]
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 4 w304012) (pow_ne_zero 8 w304012))]
    simp only [← pow_mul, mul_assoc, ← pow_add]
  have hS : w (c 0 + c 1) ≤ e721402 w c * n746359 w c := by
    rw [e721402, div_mul_cancel₀ _ w595136]; exact Valuation.map_add w _ _
  have hP : w (c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3)) ≤ f670928 D w c * n746359 w c ^ 2 := by
    have e : c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3) = v132842 D c 3 0 + v132842 D c 3 1 := by
      simp only [v132842, map_add]; ring
    rw [e, f670928, div_mul_cancel₀ _ (pow_ne_zero 2 w595136)]
    refine (Valuation.map_add w _ _).trans (max_le ?_ ?_)
    · exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2))
        (Finset.mem_univ (3, 0))
    · exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2))
        (Finset.mem_univ (3, 1))
  have hT : w (w936138 D c) ≤ f670928 D w c ^ 2 * e721402 w c ^ 2 := by
    rw [w936138, map_div₀, map_mul, map_pow, map_pow, map_pow, h3,
      div_le_iff₀ (pow_pos (zero_lt_iff.2 w595136) 6)]
    calc w (c 3 * D (c 0 + c 1) - (c 0 + c 1) * D (c 3)) ^ 2 * w (c 0 + c 1) ^ 2
        ≤ (f670928 D w c * n746359 w c ^ 2) ^ 2 * (e721402 w c * n746359 w c) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' hP 2) (pow_le_pow_left' hS 2)
      _ = f670928 D w c ^ 2 * e721402 w c ^ 2 * n746359 w c ^ 6 := by
          simp only [mul_pow, ← pow_mul, mul_assoc]
          rw [mul_left_comm (n746359 w c ^ (2 * 2)), ← pow_add]
  rw [hpos]
  calc w (w936138 D c) ^ 2 ≤ (f670928 D w c ^ 2 * e721402 w c ^ 2) ^ 2 := pow_le_pow_left' hT 2
    _ = f670928 D w c ^ 4 * e721402 w c ^ 4 := by simp only [mul_pow, ← pow_mul]

theorem w031248 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : w553964 x = w553964 y)
    (ho : w875373 x = w875373 y) : x = y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [w553964, w875373, WithZero.coe_ne_zero, ↓reduceDIte,
    WithZero.unzero_coe]
    at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by omega)

theorem w922594 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) : S.w d 2 = S.w579066 2 ∧ S.w579066 2 < 1 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have w713276 : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  have hs := S.small
  push_cast at hs
  refine ⟨w031248 ((Valuation.ne_zero_iff _).mpr w713276)
    ((Valuation.ne_zero_iff _).mpr w713276) (S.size d 2) ?_, hs⟩
  rw [S.w342915, h2]; exact S.const d 2

theorem w350851 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = w (c 0) ⊔ (w (c 1) ⊔ (w (c 2) ⊔ w (c 3))) := by
  rw [n746359, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp only [Finset.sup_insert, Finset.sup_singleton]

theorem w974894 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    n746359 w (w023256 c) = n746359 w c ∧ o097893 w (w023256 c) = o097893 w c ∧ v081207 w (w023256 c) = v081207 w c := by
  have hA : n746359 w (w023256 c) = n746359 w c := by
    rw [w350851, w350851]
    simp only [w023256, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ac_rfl
  refine ⟨hA, ?_, ?_⟩
  · have hbe : v641011 (w023256 c) = v641011 c := by
      simp only [v641011, w023256, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -heq
    rw [o097893, o097893, hA, hbe]
  · rw [v081207, v081207, hA]
    simp only [w023256, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three, min_comm]

theorem w141061 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (s : Bool) :
    o097893 w (v992182 s c) = o097893 w c ∧ v081207 w (v992182 s c) = v081207 w c := by
  cases s
  · simp [v992182]
  · simp only [v992182, ↓reduceIte]
    exact (w974894 w c heq).2

theorem w058247 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (w713276 : ∀ j, b j ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (w743437 : v081207 w b ^ 8 ≤ o097893 w b) (s : Bool)
    (hs : w022940 D w δ (v992182 s b)) : e721402 w (v992182 s b) < 1 := by
  have w361782 := w141061 w b heq s
  have hne' : ∀ j, v992182 s b j ≠ 0 := by
    intro j; cases s
    · simpa [v992182] using w713276 j
    · fin_cases j <;> simp [v992182, w023256, w713276]
  have hpos : 0 < n746359 w (v992182 s b) := by
    rw [w350851]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hne' 0))) le_sup_left
  unfold w022940 at hs
  split_ifs at hs with h
  · exact h
  · exfalso
    obtain ⟨h1, h2, -, -⟩ := hs
    have hA := (w974894 w (v992182 s b) (by
      cases s
      · simpa [v992182] using heq
      · simp only [v992182, ↓reduceIte, w023256, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        linear_combination -heq)).1
    rw [not_lt, e721402, le_div_iff₀ hpos, one_mul] at h
    rw [e721402, hA, div_eq_one_iff_eq hpos.ne'] at h1
    simp only [w023256, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    have w890153 : 1 ≤ v081207 w (v992182 s b) := by
      rw [v081207, le_div_iff₀ hpos, one_mul]
      exact le_min h h1.ge
    rw [w361782.1, w361782.2] at *
    have := one_le_pow₀ (n := 8) w890153
    exact absurd (lt_of_lt_of_le h2 (this.trans w743437)) (lt_irrefl _)

theorem w550063 (hC : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (ha : w897359 D a) (i : Fin 3) :
    w897359 D (w002935 (algebraMap K F z) i a) := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hs := S.small
  push_cast at hs
  have := (hC K F D S.w579066 S.δ0 a (algebraMap K F z) hs S.w121116 hz' ha (i, false)).1
  simpa [v157470, v992182] using this

theorem w897796 (hC : Choice) (hT : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : w897359 D a) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = w002935 (algebraMap K F z) i a) (w743437 : v081207 S.w579066 b ^ 8 ≤ o097893 S.w579066 b) (s : Bool)
    (hs : w022940 D S.w579066 S.δ0 (v992182 s b)) (d : S.Dir) :
    e721402 S.w579066 (v992182 s b) < 1 ∧ w022940 D (S.w d) (S.δ d) (v992182 s b) := by
  subst hb
  have w050337 := w550063 hC S a z hz ha i
  have hem := w058247 D S.w579066 S.δ0 _ w050337.ne w050337.eq w743437 s hs
  obtain ⟨-, s', hs', -, -, himp⟩ := w950157 hC hT S a z hz ha i s hs d
  obtain rfl := himp hem
  exact ⟨hem, hs'⟩

theorem w256418 (hC : Choice) (hT : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : w897359 D a)
    (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = w002935 (algebraMap K F z) i a) (w743437 : v081207 S.w579066 b ^ 8 ≤ o097893 S.w579066 b) (s : Bool)
    (hs : w022940 D S.w579066 S.δ0 (v992182 s b)) (d : S.Dir) (w551031 : o097893 (S.w d) b < v081207 (S.w d) b ^ 8) :
    w211410 D (S.w d) (S.δ d) (v992182 s b) ≤ X ^ 2 ∧ o097893 (S.w d) (v992182 s b) < e721402 (S.w d) (v992182 s b) ^ 8 ∧
      S.w d (w163276 D (S.δ d) (v992182 s b)) ≤ X := by
  have w062432 := (w897796 hC hT S a z hz ha i b hb w743437 s hs d).2
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w050337 := w550063 hC S a z hz ha i
  rw [← hb] at w050337
  have hch := (hC K F D (S.w d) (S.δ d) a (algebraMap K F z) ((w922594 S d).1 ▸
    (w922594 S d).2) (S.ap d) hz' ha (i, s)).2
  have w374706 : v157470 a (algebraMap K F z) (i, s) = v992182 s b := by simp [v157470, hb]
  rw [w374706] at hch
  have hz2 : w211410 D (S.w d) (S.δ d) (v992182 s b) ≤ X ^ 2 := (hch w062432).1 ▸ htop.1.2.2.2 d
  have w361782 := w141061 (S.w d) b w050337.eq s
  have hlt : o097893 (S.w d) (v992182 s b) < e721402 (S.w d) (v992182 s b) ^ 8 := by
    rw [w361782.1]
    refine lt_of_lt_of_le w551031 ?_
    rw [← w361782.2]
    refine pow_le_pow_left₀ zero_le ?_ 8
    rw [v081207, e721402]
    exact div_le_div_of_nonneg_right (min_le_left _ _) zero_le
  refine ⟨hz2, hlt, ?_⟩
  have w112245 : S.w d (w163276 D (S.δ d) (v992182 s b)) ^ 2 ≤ w211410 D (S.w d) (S.δ d) (v992182 s b) := by
    rw [w211410, ite_eq_left hlt]
    exact le_max_right _ _
  exact le_of_pow_le_pow_left₀ two_ne_zero zero_le (w112245.trans hz2)

theorem w906544 {x y : Γ} (hy : y ≠ 0) (h : x = 0 ∨ w553964 x < w553964 y) : x < y := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact zero_lt_iff.mpr hy
  rcases h with h | h
  · exact absurd h hx
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [w553964, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, ← toLex_ofLex (Multiplicative.toAdd x),
    ← toLex_ofLex (Multiplicative.toAdd y), Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

theorem w198149 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : w553964 x ≤ w553964 y := by
  by_contra hc
  exact absurd h (not_le.mpr (w906544 hx (Or.inr (not_le.mp hc))))

theorem w771443 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w553964 (x * y) = w553964 x + w553964 y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [w553964, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem w876845 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w875373 (x * y) = w875373 x + w875373 y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [w875373, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem w434452 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h1 : c 1 ≠ 0) (w503105 : w 2 < 1)
    (h : w (c 0 ^ 8 - c 1 ^ 8) < max (w (c 0)) (w (c 1)) ^ 8) :
    w (c 0) = w (c 1) ∧ w (c 0 / c 1 - 1) < 1 := by
  have heq : w (c 0) = w (c 1) := by
    by_contra w713276
    rcases lt_or_gt_of_ne w713276 with hl | hl
    · have : w (c 0 ^ 8) < w (c 1 ^ 8) := by
        rw [w.map_pow, w.map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
      rw [w.map_sub_eq_of_lt_right this, w.map_pow, max_eq_right hl.le] at h
      exact lt_irrefl _ h
    · have : w (c 1 ^ 8) < w (c 0 ^ 8) := by
        rw [w.map_pow, w.map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
      rw [w.map_sub_eq_of_lt_left this, w.map_pow, max_eq_left hl.le] at h
      exact lt_irrefl _ h
  refine ⟨heq, ?_⟩
  have hc1 : 0 < w (c 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h1)
  set A := c 0 / c 1 with w948971
  have hA : w A = 1 := by rw [w948971, w.map_div, heq, div_self hc1.ne']
  have w808654 : w (A ^ 8 - 1) < 1 := by
    have : A ^ 8 - 1 = (c 0 ^ 8 - c 1 ^ 8) / c 1 ^ 8 := by
      rw [w948971]; field_simp
    rw [this, w.map_div, w.map_pow, div_lt_one₀ (pow_pos hc1 8)]
    rwa [heq, max_self] at h
  by_contra hn
  have hu : w (A - 1) = 1 :=
    le_antisymm (w.map_sub_le hA.le w.map_one.le) (not_lt.mp hn)
  have step : ∀ x : F, w x = 1 → w (x + 2) = 1 := fun x hx => by
    rw [w.map_add_eq_of_lt_left (hx ▸ w503105)]; exact hx
  have e1 : w (A + 1) = 1 := by
    have := step _ hu; rwa [show A - 1 + 2 = A + 1 by ring] at this
  have e2 : w (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, w.map_mul, hu, e1, one_mul]
  have w694113 : w (A ^ 4 - 1) = 1 := by
    have := step _ e2
    rw [show A ^ 2 - 1 + 2 = A ^ 2 + 1 by ring] at this
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, w.map_mul, e2, this, one_mul]
  have w033666 : w (A ^ 8 - 1) = 1 := by
    have := step _ w694113
    rw [show A ^ 4 - 1 + 2 = A ^ 4 + 1 by ring] at this
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, w.map_mul, w694113, this, one_mul]
  exact absurd w808654 (by rw [w033666]; exact lt_irrefl _)

theorem w578999 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h0 : c 0 ≠ 0) (hem : e721402 w c < 1) (w743437 : v081207 w c ^ 8 ≤ o097893 w c) :
    o097893 w c = e721402 w c ^ 8 ∧ v081207 w c = e721402 w c := by
  have hpos : 0 < n746359 w c := by
    rw [w350851]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h0)) le_sup_left
  have hm : max (w (c 0)) (w (c 1)) < n746359 w c := by rwa [e721402, div_lt_one₀ hpos] at hem
  have h23 : max (w (c 2)) (w (c 3)) = n746359 w c := by
    have e := w350851 w c
    rw [← sup_assoc] at e
    rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with hl | hl
    · rw [e]; exact (sup_eq_right.mpr hl).symm
    · exfalso; rw [e, sup_eq_left.mpr hl] at hm; exact lt_irrefl _ hm
  have w890153 : v081207 w c = e721402 w c := by rw [v081207, e721402, h23, min_eq_left hm.le]
  refine ⟨le_antisymm ?_ (w890153 ▸ w743437), w890153⟩
  rw [o097893, e721402, div_pow]
  refine div_le_div_of_nonneg_right ?_ zero_le
  refine (w.map_sub _ _).trans ?_
  rw [w.map_pow, w.map_pow]
  exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
    (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)

theorem w617903 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (w336380 : w 4 ≤ 1) (h0 : c 0 ≠ 0)
    (hnb : o097893 w c = e721402 w c ^ 8) (hG : o153732 D w c * f670928 D w c < X)
    (hz2 : w211410 D w δ c = X ^ 2) : X = f670928 D w c ^ 2 * e721402 w c ^ 2 := by
  have hpos : 0 < n746359 w c := by
    rw [w350851]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h0)) le_sup_left
  have w304012 : e721402 w c ≠ 0 := by
    rw [e721402]
    refine div_ne_zero ?_ hpos.ne'
    exact ((lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h0))
      (le_max_left _ _))).ne'
  have w978027 : max (o097893 w c) (w 4 * e721402 w c ^ 8) = e721402 w c ^ 8 := by
    rw [hnb]; exact max_eq_left (mul_le_of_le_one_left zero_le w336380)
  have hp : p531163 D w c = (f670928 D w c ^ 2 * e721402 w c ^ 2) ^ 2 := by
    rw [p531163, w978027, hnb]
    field_simp
  have hz : w211410 D w δ c = max ((o153732 D w c * f670928 D w c) ^ 2) (p531163 D w c) := by
    rw [w211410, ite_eq_right_iff.mpr (fun h => absurd h (by rw [hnb]; exact lt_irrefl _))]
    exact max_eq_left zero_le
  rw [hz] at hz2
  have hlt : (o153732 D w c * f670928 D w c) ^ 2 < X ^ 2 := pow_lt_pow_left₀ hG zero_le two_ne_zero
  rcases le_total ((o153732 D w c * f670928 D w c) ^ 2) (p531163 D w c) with hl | hl
  · rw [max_eq_right hl, hp] at hz2
    exact (le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le hz2.le)
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le hz2.ge)).symm
  · rw [max_eq_left hl] at hz2
    exact absurd hz2 hlt.ne

theorem w809180 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (s : Bool) :
    o153732 D w (v992182 s c) = o153732 D w c ∧ f670928 D w (v992182 s c) = f670928 D w c := by
  cases s
  · simp [v992182]
  simp only [v992182, ↓reduceIte]
  have hA := (w974894 w c heq).1
  have hτ : ∀ i, w023256 c i = c (![2, 3, 0, 1] i) := by
    intro i; fin_cases i <;> rfl
  have hτ' : ∀ i, c i = w023256 c (![2, 3, 0, 1] i) := by
    intro i; fin_cases i <;> rfl
  refine ⟨?_, ?_⟩
  · rw [o153732, o153732, hA]
    simp only [v132842, w023256, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [max_comm]
  · rw [f670928, f670928, hA]
    congr 1
    apply le_antisymm
    · refine Finset.sup_le fun q _ => ?_
      have : v132842 D (w023256 c) q.1 q.2 = v132842 D c (![2, 3, 0, 1] q.1) (![2, 3, 0, 1] q.2) := by
        simp only [v132842, hτ]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2))
        (Finset.mem_univ (![2, 3, 0, 1] q.1, ![2, 3, 0, 1] q.2))
    · refine Finset.sup_le fun q _ => ?_
      have : v132842 D c q.1 q.2 = v132842 D (w023256 c) (![2, 3, 0, 1] q.1) (![2, 3, 0, 1] q.2) := by
        simp only [v132842]; rw [hτ' q.1, hτ' q.2]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D (w023256 c) q.1 q.2))
        (Finset.mem_univ (![2, 3, 0, 1] q.1, ![2, 3, 0, 1] q.2))

theorem w212364 (hC : Choice) (hT : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (ha : w897359 D a)
    (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = w002935 (algebraMap K F z) i a) (w743437 : v081207 S.w579066 b ^ 8 ≤ o097893 S.w579066 b)
    (hG : o153732 D S.w579066 b * f670928 D S.w579066 b < X) (s : Bool) (hs : w022940 D S.w579066 S.δ0 (v992182 s b))
    (hz2 : w211410 D S.w579066 S.δ0 (v992182 s b) = X ^ 2) (d : S.Dir)
    (w551031 : o097893 (S.w d) b < v081207 (S.w d) b ^ 8) :
    (∀ j, v992182 s b j ≠ 0) ∧ e721402 S.w579066 (v992182 s b) < 1 ∧ o097893 S.w579066 (v992182 s b) = e721402 S.w579066 (v992182 s b) ^ 8 ∧
      X = f670928 D S.w579066 (v992182 s b) ^ 2 * e721402 S.w579066 (v992182 s b) ^ 2 ∧
      w022940 D (S.w d) (S.δ d) (v992182 s b) ∧ w211410 D (S.w d) (S.δ d) (v992182 s b) ≤ X ^ 2 ∧
      S.w d (w163276 D (S.δ d) (v992182 s b)) ≤ X ∧
      S.w d (v992182 s b 0) = S.w d (v992182 s b 1) ∧
      S.w d (v992182 s b 0 / v992182 s b 1 - 1) < 1 := by
  have w050337 := w550063 hC S a z hz ha i
  rw [← hb] at w050337
  have w713276 : ∀ j, v992182 s b j ≠ 0 := by
    intro j; cases s
    · simpa [v992182] using w050337.ne j
    · fin_cases j <;> simp [v992182, w023256, w050337.ne]
  obtain ⟨hem, w062432⟩ := w897796 hC hT S a z hz ha i b hb w743437 s hs d
  have w361782 := w141061 S.w579066 b w050337.eq s
  have hne' := w809180 D S.w579066 b w050337.eq s
  have w005810 : v081207 S.w579066 (v992182 s b) ^ 8 ≤ o097893 S.w579066 (v992182 s b) := by rwa [w361782.1, w361782.2]
  have hnb := (w578999 S.w579066 (v992182 s b) (w713276 0) hem w005810).1
  have w503105 := S.small
  push_cast at w503105
  have w336380 : S.w579066 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, S.w579066.map_mul]
    exact mul_le_one' w503105.le w503105.le
  have hX := w617903 D S.w579066 S.δ0 (v992182 s b) X w336380 (w713276 0) hnb
    (by rwa [hne'.1, hne'.2]) hz2
  obtain ⟨w484180, hlt, w357600⟩ :=
    w256418 hC hT S a z X hz ha htop i b hb w743437 s hs d w551031
  have hpos : 0 < n746359 (S.w d) (v992182 s b) := by
    rw [w350851]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (w713276 0))) le_sup_left
  have hlt' : S.w d (v992182 s b 0 ^ 8 - v992182 s b 1 ^ 8) <
      max (S.w d (v992182 s b 0)) (S.w d (v992182 s b 1)) ^ 8 := by
    rw [o097893, e721402, div_pow, div_lt_div_iff_of_pos_right (pow_pos hpos 8)] at hlt
    exact hlt
  have w539215 : S.w d 2 < 1 := (w922594 S d).1 ▸ w503105
  obtain ⟨w254759, hA⟩ := w434452 (S.w d) (v992182 s b) (w713276 1) w539215 hlt'
  exact ⟨w713276, hem, hnb, hX, w062432, w484180, w357600, w254759, hA⟩

theorem w496735 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) (h : F) (n : ℕ) :
    w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) ≤ w 2 * w h ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul h (h ^ (n + 1))
    push_cast at hm
    have key : δ (h ^ (n + 1 + 1)) - (((n + 1 : ℕ) : F) + 1) * h ^ (n + 1) * δ h =
        (δ (h * h ^ (n + 1)) - h * δ (h ^ (n + 1)) - h ^ (n + 1) * δ h) +
          h * (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) := by
      rw [← pow_succ']
      push_cast
      ring
    rw [key]
    apply Valuation.map_add_le
    · exact hm.trans_eq (by rw [map_pow, pow_succ' (w h) (n + 1)])
    · rw [map_mul]
      calc w h * w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h)
          ≤ w h * (w 2 * w h ^ (n + 1)) := by gcongr
        _ = w 2 * w h ^ (n + 1 + 1) := by rw [pow_succ' (w h) (n + 1)]; exact mul_left_comm _ _ _

theorem w535248 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) (h u : F) :
    w (δ (h ^ 8 * u) - h ^ 8 * δ u - 8 * h ^ 7 * u * δ h) ≤ w 2 * (w h ^ 8 * w u) := by
  have w376869 : w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w 2 * w h ^ 8 := by
    have := w496735 w δ hap h 7
    norm_num at this
    exact this
  have hm := hap.mul (h ^ 8) u
  push_cast at hm
  have key : δ (h ^ 8 * u) - h ^ 8 * δ u - 8 * h ^ 7 * u * δ h =
      (δ (h ^ 8 * u) - h ^ 8 * δ u - u * δ (h ^ 8)) + u * (δ (h ^ 8) - 8 * h ^ 7 * δ h) := by
    ring
  rw [key]
  apply Valuation.map_add_le
  · exact hm.trans_eq (by rw [map_pow])
  · rw [map_mul]
    calc w u * w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w u * (w 2 * w h ^ 8) := by gcongr
      _ = w 2 * (w h ^ 8 * w u) := by rw [mul_left_comm, mul_comm (w u)]

theorem w215835 {F : Type} [Field F] (h A w117276 dA sh w975141 w592866 E : F) (hh : h ≠ 0)
    (hu : A ^ 8 - 1 ≠ 0) (h2 : (2 : F) ≠ 0) :
    h ^ 4 * (A ^ 8 - 1) * (w117276 / h) *
        (((E + h ^ 8 * w592866 + 8 * h ^ 7 * (A ^ 8 - 1) * sh) * w117276 -
          sh * (8 * h ^ 7 * (A ^ 8 - 1) * w117276 + h ^ 8 * (8 * A ^ 7 * dA))) /
          (h ^ 8 * (A ^ 8 - 1) * h)) / 2 -
      h ^ 4 * (w117276 / h) ^ 2 * (A ^ 4 - 1) -
      h ^ 4 * (w117276 / h) * A ^ 8 * 4 * ((w975141 * w117276 - sh * dA) / (A * h)) =
      h ^ 4 * (w117276 / h) ^ 2 * ((w592866 / 2 - 4 * A ^ 7 * w975141 - (A ^ 4 - 1)) + E / (2 * h ^ 8)) := by
  field_simp
  ring

theorem w409450 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : v090508 2 w δ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (hbe : v641011 c ≠ 0)
    (hA : w (c 0 / c 1 - 1) < 1) :
    w (w163276 D δ c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1) -
        (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      w ((c 1 / c 3) ^ 4 * lam D c ^ 2) *
        max (w (2 * ((c 0 / c 1) ^ 2 - 1))) (max (w 4) (w ((c 0 / c 1) ^ 8 - 1))) := by
  have h2 : (2 : F) ≠ 0 := by
    intro h0
    apply two_ne_zero (α := K)
    apply (algebraMap K F).injective
    rw [map_ofNat, map_zero]
    exact h0
  have hc0 := hc 0
  have hc1 := hc 1
  have hc3 := hc 3
  have hrel := (hR K F w δ hw hap).2 (c 0 / c 1) hA
  have hKA := w535248 w δ hap (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1)
  have w767044 : c 1 / c 3 ≠ 0 := div_ne_zero (hc 1) (hc 3)
  have hu0 : (c 0 / c 1) ^ 8 - 1 ≠ 0 := by
    intro h0
    apply hbe
    have h1 : c 0 ^ 8 = c 1 ^ 8 := by
      have := h0
      rw [div_pow, sub_eq_zero, div_eq_one_iff_eq (pow_ne_zero _ (hc 1))] at this
      exact this
    simp [v641011, h1]
  have w155652 : v641011 c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    simp only [v641011]
    field_simp
  have hla : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
    simp only [lam, v132842, Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have w575570 : D ((c 0 / c 1) ^ 8 - 1) = 8 * (c 0 / c 1) ^ 7 * D (c 0 / c 1) := by
    rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have w105040 : D ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) =
      8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * D (c 1 / c 3) +
        (c 1 / c 3) ^ 8 * (8 * (c 0 / c 1) ^ 7 * D (c 0 / c 1)) := by
    rw [Derivation.leibniz, w575570, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    push_cast
    ring
  have w357600 : w163276 D δ c = (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) * lam D c *
      symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3) / 2 := by
    rw [w163276, ← w155652]
    generalize symbol D δ (v641011 c / c 3 ^ 8) (c 1 / c 3) = S
    generalize lam D c = L
    simp only [v641011]
    field_simp
  have hsym : δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) =
      (δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) - (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) -
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3)) +
      (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) +
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3) := by ring
  have key := w215835 (c 1 / c 3) (c 0 / c 1) (D (c 1 / c 3)) (D (c 0 / c 1))
    (δ (c 1 / c 3)) (δ (c 0 / c 1)) (δ ((c 0 / c 1) ^ 8 - 1))
    (δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) - (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) -
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3)) w767044 hu0 h2
  rw [← hsym, ← w105040, ← hla] at key
  rw [w357600]
  simp only [symbol] at key ⊢
  rw [key, Valuation.map_mul]
  gcongr
  apply Valuation.map_add_le _ hrel
  rw [Valuation.map_div, Valuation.map_mul, Valuation.map_pow]
  have hpos : 0 < w 2 * w (c 1 / c 3) ^ 8 := by
    apply mul_pos
    · exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h2)
    · exact pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr w767044)) 8
  rw [div_le_iff₀ hpos]
  calc _ ≤ w 2 * (w (c 1 / c 3) ^ 8 * w ((c 0 / c 1) ^ 8 - 1)) := hKA
    _ = w ((c 0 / c 1) ^ 8 - 1) * (w 2 * w (c 1 / c 3) ^ 8) := by ac_rfl
    _ ≤ _ := by
      gcongr
      exact le_max_of_le_right (le_max_right _ _)

theorem w006753 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hy : y ≠ 0) : D (x / y) = (y * D x - x * D y) / y ^ 2 := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem w705113 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    v015178 D c (δ ∘ c) 2 = δ (c 0) * (c 1 * D (c 3) - c 3 * D (c 1)) +
      δ (c 1) * (c 3 * D (c 0) - c 0 * D (c 3)) + δ (c 3) * (c 0 * D (c 1) - c 1 * D (c 0)) := by
  have h0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have h1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have h2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  simp only [v015178, Matrix.det_fin_three, Matrix.of_apply, h0, h1, h2, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

theorem w144004 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    4 * symbol D δ (c 0 / c 1) (c 1 / c 3) + m768693 D δ c 2 / (c 0 * c 1 * c 3) =
      4 * ((δ (c 1 / c 3 * c 3) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 0 / c 1) / (c 0 / c 1)) -
        (δ (c 0 / c 1 * c 1) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) / c 0 *
          (D (c 1 / c 3) / (c 1 / c 3))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  rw [div_mul_cancel₀ _ h1, div_mul_cancel₀ _ h3, m768693, w705113, symbol,
    w006753 D _ _ h1, w006753 D _ _ h3]
  field_simp
  ring

theorem w812851 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3) + m768693 D δ c 2 / (c 0 * c 1 * c 3)) ≤
      w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  have pos : ∀ j, 0 < w (c j) := fun j => zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc j))
  have e1 := hap.mul (c 0 / c 1) (c 1)
  have e2 := hap.mul (c 1 / c 3) (c 3)
  rw [← map_mul, div_mul_cancel₀ _ h1] at e1
  rw [← map_mul, div_mul_cancel₀ _ h3] at e2
  rw [w144004 D δ c hc, map_mul]
  have w078352 : w 8 = w 4 * w 2 := by rw [← map_mul]; norm_num
  rw [w078352, mul_assoc]
  refine mul_le_mul' le_rfl ?_
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, map_div₀]
    have : w (δ (c 1 / c 3 * c 3) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / w (c 1) ≤ w 2 :=
      (div_le_iff₀ (pos 1)).mpr (by rw [div_mul_cancel₀ _ h3]; exact e2)
    exact mul_le_mul' this (le_max_right _ _)
  · rw [map_mul, map_div₀]
    have : w (δ (c 0 / c 1 * c 1) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) / w (c 0) ≤ w 2 :=
      (div_le_iff₀ (pos 0)).mpr (by rw [div_mul_cancel₀ _ h1]; exact e1)
    exact mul_le_mul' this (le_max_left _ _)

theorem w362651 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (hφ : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g)
    (A h : F) (hA : A ≠ 0) (hh : h ≠ 0) :
    w (symbol D δ' A h - symbol D δ A h) ≤ w 2 * max (w (D h / h)) (w (D A / A)) := by
  have w056385 : w A ≠ 0 := (Valuation.ne_zero_iff w).mpr hA
  have w291673 : w h ≠ 0 := (Valuation.ne_zero_iff w).mpr hh
  have key : symbol D δ' A h - symbol D δ A h =
      (δ' A - δ A - φ * D A) / A * (D h / h) - (δ' h - δ h - φ * D h) / h * (D A / A) := by
    simp only [symbol]
    field_simp
    ring
  have w703266 : w ((δ' A - δ A - φ * D A) / A) ≤ w 2 := by
    rw [map_div₀, div_eq_mul_inv]
    calc w (δ' A - δ A - φ * D A) * (w A)⁻¹ ≤ w 2 * w A * (w A)⁻¹ :=
          mul_le_mul_left (hφ A) _
      _ = w 2 := by rw [mul_inv_cancel_right₀ w056385]
  have w845982 : w ((δ' h - δ h - φ * D h) / h) ≤ w 2 := by
    rw [map_div₀, div_eq_mul_inv]
    calc w (δ' h - δ h - φ * D h) * (w h)⁻¹ ≤ w 2 * w h * (w h)⁻¹ :=
          mul_le_mul_left (hφ h) _
      _ = w 2 := by rw [mul_inv_cancel_right₀ w291673]
  rw [key]
  apply Valuation.map_sub_le
  · rw [map_mul]
    exact le_trans (mul_le_mul_left w703266 _) (mul_le_mul_right (le_max_left _ _) _)
  · rw [map_mul]
    exact le_trans (mul_le_mul_left w845982 _) (mul_le_mul_right (le_max_right _ _) _)

theorem w943054 {F : Type} [Field F] (w : Valuation F Γ) (x y z : F) (N : Γ)
    (hx : w x < N) (hy : w y < N) (hz : w z < N) : w (x ^ 8 + y ^ 8 - z ^ 8) < N ^ 8 := by
  have p : ∀ t : F, w t < N → w (t ^ 8) < N ^ 8 := fun t ht => by
    rw [w.map_pow]; exact pow_lt_pow_left₀ ht zero_le (by norm_num)
  exact lt_of_le_of_lt (w.map_sub _ _)
    (max_lt (lt_of_le_of_lt (w.map_add _ _) (max_lt (p x hx) (p y hy))) (p z hz))

theorem w768562 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ j, c j ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : e721402 w c < 1) :
    w (c 3) = n746359 w c ∧ w (c 2) = n746359 w c := by
  have hpos : 0 < n746359 w c := by
    rw [w350851]
    exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hc 0))) le_sup_left
  have hm : max (w (c 0)) (w (c 1)) < n746359 w c := by rwa [e721402, div_lt_one₀ hpos] at hem
  have h0 : w (c 0) < n746359 w c := lt_of_le_of_lt (le_max_left _ _) hm
  have h1 : w (c 1) < n746359 w c := lt_of_le_of_lt (le_max_right _ _) hm
  have hle : ∀ j, w (c j) ≤ n746359 w c := fun j =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  have h23 : max (w (c 2)) (w (c 3)) = n746359 w c := by
    have e := w350851 w c
    rw [← sup_assoc] at e
    rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with hl | hl
    · rw [e]; exact (sup_eq_right.mpr hl).symm
    · exfalso; rw [e, sup_eq_left.mpr hl] at hm; exact lt_irrefl _ hm
  have h3 : w (c 3) = n746359 w c := by
    by_contra w713276
    have w144314 : w (c 3) < n746359 w c := lt_of_le_of_ne (hle 3) w713276
    have h2 : w (c 2) = n746359 w c := by
      rcases le_total (w (c 2)) (w (c 3)) with hl | hl
      · rw [max_eq_right hl] at h23; exact absurd h23 w713276
      · rwa [max_eq_left hl] at h23
    have e : c 2 ^ 8 = c 0 ^ 8 + c 3 ^ 8 - c 1 ^ 8 := by linear_combination -heq
    have := w943054 w (c 0) (c 3) (c 1) _ h0 w144314 h1
    rw [← e, w.map_pow, h2] at this
    exact lt_irrefl _ this
  refine ⟨h3, ?_⟩
  by_contra w713276
  have w126279 : w (c 2) < n746359 w c := lt_of_le_of_ne (hle 2) w713276
  have e : c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8 - c 0 ^ 8 := by linear_combination heq
  have := w943054 w (c 1) (c 2) (c 0) _ h1 w126279 h0
  rw [← e, w.map_pow, h3] at this
  exact lt_irrefl _ this

theorem w005283 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : e721402 w c < 1) (w254759 : w (c 0) = w (c 1))
    (hpn : w153357 D w c < e721402 w c * f670928 D w c) (hnn : o153732 D w c < f670928 D w c * e721402 w c ^ 2) :
    w (c 3) = n746359 w c ∧ w (c 2) = n746359 w c ∧ w (v132842 D c 1 3) = f670928 D w c * n746359 w c ^ 2 := by
  obtain ⟨h3, h2⟩ := w768562 w c hc heq hem
  refine ⟨h3, h2, ?_⟩
  have hpos : 0 < n746359 w c := by
    rw [← h3]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hc 3))
  have hM : 0 < w (c 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hc 1))
  obtain ⟨P, hP⟩ : ∃ P, Finset.univ.sup (fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2)) = P :=
    ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, n746359 w c = N := ⟨_, rfl⟩
  have hn2 : N ^ 2 ≠ 0 := pow_ne_zero 2 (hN ▸ hpos.ne')
  have w128328 : e721402 w c * N = w (c 1) := by
    rw [e721402, w254759, max_self, hN, div_mul_cancel₀ _ (hN ▸ hpos.ne')]
  have w628508 : w153357 D w c * N ^ 2 = w (v132842 D c 0 1) := by rw [w153357, hN, div_mul_cancel₀ _ hn2]
  have hnn' : o153732 D w c * N ^ 2 = max (w (v132842 D c 0 1)) (w (v132842 D c 2 3)) := by
    rw [o153732, hN, div_mul_cancel₀ _ hn2]
  have w358315 : f670928 D w c * N ^ 2 = P := by rw [f670928, hP, hN, div_mul_cancel₀ _ hn2]
  rw [hN, w358315]
  rw [hN] at hpos h3 h2
  have hle : w (v132842 D c 1 3) ≤ P :=
    hP ▸ Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2)) (Finset.mem_univ (1, 3))
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have w094430 : 0 < P := lt_of_le_of_lt zero_le hlt
  have hMN : w (c 1) ≤ N := by
    rw [← w128328]; exact mul_le_of_le_one_left zero_le hem.le
  have hQ : o153732 D w c * N ^ 2 < P := by
    rw [← w358315]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hnn (pow_pos hpos 2)) ?_
    refine mul_le_mul_of_nonneg_right ?_ zero_le
    exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hem.le)
  have w416749 : w (v132842 D c 0 1) < P := lt_of_le_of_lt (hnn' ▸ le_max_left _ _) hQ
  have w184759 : w (v132842 D c 2 3) < P := lt_of_le_of_lt (hnn' ▸ le_max_right _ _) hQ
  have w449804 : w (c 1) * w (v132842 D c 2 3) < N * P :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN zero_le) (mul_lt_mul_of_pos_left w184759 hpos)
  have w743126 : w (v132842 D c 0 3) < P := by
    have e : c 1 * v132842 D c 0 3 = c 3 * v132842 D c 0 1 + c 0 * v132842 D c 1 3 := by simp only [v132842]; ring
    have h := w.map_add (c 3 * v132842 D c 0 1) (c 0 * v132842 D c 1 3)
    rw [← e, w.map_mul, w.map_mul, w.map_mul, h3, w254759] at h
    have w456038 : N * w (v132842 D c 0 1) < w (c 1) * P := by
      rw [← w628508, ← w128328, ← w358315]
      have := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hpn (pow_pos hpos 2)) hpos
      refine lt_of_lt_of_eq this ?_
      ac_rfl
    have w475049 : w (c 1) * w (v132842 D c 1 3) < w (c 1) * P := mul_lt_mul_of_pos_left hlt hM
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt h (max_lt w456038 w475049)) zero_le
  have w928704 : w (v132842 D c 1 2) < P := by
    have e : c 3 * v132842 D c 1 2 = c 2 * v132842 D c 1 3 - c 1 * v132842 D c 2 3 := by simp only [v132842]; ring
    have h := w.map_sub (c 2 * v132842 D c 1 3) (c 1 * v132842 D c 2 3)
    rw [← e, w.map_mul, w.map_mul, w.map_mul, h3, h2] at h
    exact lt_of_mul_lt_mul_left
      (lt_of_le_of_lt h (max_lt (mul_lt_mul_of_pos_left hlt hpos) w449804)) zero_le
  have w891427 : w (v132842 D c 0 2) < P := by
    have e : c 3 * v132842 D c 0 2 = c 2 * v132842 D c 0 3 - c 0 * v132842 D c 2 3 := by simp only [v132842]; ring
    have h := w.map_sub (c 2 * v132842 D c 0 3) (c 0 * v132842 D c 2 3)
    rw [← e, w.map_mul, w.map_mul, w.map_mul, h3, h2, w254759] at h
    exact lt_of_mul_lt_mul_left
      (lt_of_le_of_lt h (max_lt (mul_lt_mul_of_pos_left w743126 hpos) w449804)) zero_le
  have hd : ∀ i, w (v132842 D c i i) < P := fun i => by
    simp only [v132842, sub_self, map_zero]; exact w094430
  have hs : ∀ i j, w (v132842 D c i j) < P → w (v132842 D c j i) < P := fun i j h => by
    rwa [show v132842 D c j i = -v132842 D c i j by simp only [v132842]; ring, w.map_neg]
  have w264725 : ∀ i j : Fin 4, w (v132842 D c i j) < P := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hd _ | exact w416749 | exact w891427 | exact w743126 | exact w928704 | exact hlt | exact w184759
      | exact hs 0 1 w416749 | exact hs 0 2 w891427 | exact hs 0 3 w743126 | exact hs 1 2 w928704
      | exact hs 1 3 hlt | exact hs 2 3 w184759
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2))
  rw [hP] at hq
  exact lt_irrefl P (hq ▸ w264725 q.1 q.2)

theorem w749054 {F : Type} [Field F] (h u la A w231127 w810981 w822413 w137515 E : F)
    (hh : h ≠ 0) (hu : u ≠ 0) (h2 : (2 : F) ≠ 0) :
    h ^ 4 * u / 2 * (-la) * ((w810981 * (-h⁻¹ ^ 2 * (la * h)) - w137515 * (8 * A ^ 7 * w231127)) / (u * h⁻¹)) -
        h ^ 4 * u / 2 * la * (((E + h ^ 8 * w810981 + 8 * h ^ 7 * u * w822413) * (la * h) -
          w822413 * (h ^ 8 * (8 * A ^ 7 * w231127) + 8 * h ^ 7 * u * (la * h))) / (h ^ 8 * u * h)) =
      h ^ 4 * la * A ^ 7 * w231127 * (4 * (h * w137515 + h⁻¹ * w822413)) -
        h ^ 4 * la ^ 2 * u * (E / (2 * h ^ 8 * u)) := by
  field_simp
  ring

theorem w603331 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) (h : F) (hh : h ≠ 0) :
    w (h * δ h⁻¹ + h⁻¹ * δ h) ≤ w 2 := by
  have m1 := hap.mul h h⁻¹
  have m0 := hap.mul 1 1
  have hu : w h * w h⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hh, map_one]
  rw [hu, mul_one, mul_inv_cancel₀ hh] at m1
  simp only [one_mul, mul_one, map_one] at m0
  simp only [Nat.cast_ofNat] at m0 m1
  have h1 : w (δ 1) ≤ w 2 := by
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at m0
  rw [show h * δ h⁻¹ + h⁻¹ * δ h = δ 1 - (δ 1 - h * δ h⁻¹ - h⁻¹ * δ h) by ring]
  exact (Valuation.map_sub w _ _).trans (max_le h1 m1)

theorem w930426 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    w (w163276 D δ (w023256 c) - w163276 D δ c) ≤
      max (w ((c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 8 - 1)))
        (w 8 * w ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1))) := by
  by_cases h2 : (2 : F) = 0
  · have h0 : ∀ b, w163276 D δ b = 0 := fun b => by simp [w163276, h2]
    rw [h0, h0, sub_self, map_zero]
    exact zero_le
  have hc0 := hc 0
  have hc1 := hc 1
  have hc3 := hc 3
  have w484731 : v641011 (w023256 c) = v641011 c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination -heq
  have w128505 : lam D (w023256 c) = -lam D c := by
    show (c 1 * D (c 3) - c 3 * D (c 1)) / (c 3 * c 1) =
      -((c 3 * D (c 1) - c 1 * D (c 3)) / (c 1 * c 3))
    ring
  by_cases hu : ((c 0 / c 1) ^ 8 - 1) = 0
  · have hbe : v641011 c = 0 := by
      have e : v641011 c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
        rw [v641011]
        field_simp
      rw [e, hu, mul_zero]
    have h0 : ∀ b, v641011 b = 0 → w163276 D δ b = 0 := fun b hb => by simp [w163276, hb]
    rw [h0 _ (w484731 ▸ hbe), h0 _ hbe, sub_self, map_zero]
    exact zero_le
  have w767044 : (c 1 / c 3) ≠ 0 := div_ne_zero hc1 hc3
  have hbe : v641011 c / (2 * c 1 ^ 4 * c 3 ^ 4) = (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) / 2 := by
    rw [v641011]
    field_simp
    try ring
  have w491674 : v641011 c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    rw [v641011]
    field_simp
    try ring
  have w174047 : v641011 c / c 1 ^ 8 = ((c 0 / c 1) ^ 8 - 1) := by
    rw [v641011]
    field_simp
  have e1 : w163276 D δ c = (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) / 2 * lam D c *
      symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3) := by
    rw [w163276, w491674, ← hbe]
    ring
  have e2 : w163276 D δ (w023256 c) =
      (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) / 2 * (-lam D c) *
        symbol D δ ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3)⁻¹ := by
    rw [w163276, w484731, w128505]
    show v641011 c * -lam D c * symbol D δ (v641011 c / c 1 ^ 8) (c 3 / c 1) / (2 * c 3 ^ 4 * c 1 ^ 4) = _
    rw [w174047, show c 3 / c 1 = (c 1 / c 3)⁻¹ by rw [inv_div], ← hbe]
    ring
  have w706330 : D (c 1 / c 3) = lam D c * (c 1 / c 3) := by
    rw [Derivation.leibniz_div]
    simp only [lam, v132842, smul_eq_mul]
    field_simp
    try ring
  have w210017 : D ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) =
      (c 1 / c 3) ^ 8 * D ((c 0 / c 1) ^ 8 - 1) +
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * D (c 1 / c 3) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
    ring
  have w575570 : D ((c 0 / c 1) ^ 8 - 1) = 8 * (c 0 / c 1) ^ 7 * D (c 0 / c 1) := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, show 8 - 1 = 7 from rfl]
    ring
  have hKA := w535248 w δ hap (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1)
  obtain ⟨E, w730890⟩ : ∃ E, E = δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) -
      (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) -
      8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3) := ⟨_, rfl⟩
  rw [← w730890] at hKA
  have hδ : δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) = E +
      (c 1 / c 3) ^ 8 * δ ((c 0 / c 1) ^ 8 - 1) +
        8 * (c 1 / c 3) ^ 7 * ((c 0 / c 1) ^ 8 - 1) * δ (c 1 / c 3) := by
    rw [w730890]
    ring
  have key := w749054 (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1) (lam D c) (c 0 / c 1)
    (D (c 0 / c 1)) (δ ((c 0 / c 1) ^ 8 - 1)) (δ (c 1 / c 3))
    (δ (c 1 / c 3)⁻¹) E w767044 hu h2
  have hdiff : w163276 D δ (w023256 c) - w163276 D δ c =
      (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1) *
          (4 * ((c 1 / c 3) * δ (c 1 / c 3)⁻¹ + (c 1 / c 3)⁻¹ * δ (c 1 / c 3))) -
        (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 8 - 1) *
          (E / (2 * (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1))) := by
    rw [e1, e2, ← key]
    simp only [symbol, Derivation.leibniz_inv, w210017, w575570, w706330, hδ, smul_eq_mul]
    try ring
  have hy := w603331 w δ hap (c 1 / c 3) w767044
  have hE : w (E / (2 * (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1))) ≤ 1 := by
    have w512847 : w (2 * (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) ≠ 0 :=
      (Valuation.ne_zero_iff w).mpr (mul_ne_zero (mul_ne_zero h2 (pow_ne_zero 8 w767044)) hu)
    rw [map_div₀, div_le_one₀ (zero_lt_iff.mpr w512847)]
    simpa [map_mul, map_pow, mul_assoc] using hKA
  rw [hdiff, max_comm]
  refine (Valuation.map_sub w _ _).trans (max_le_max ?_ ?_)
  · have h4 : w (4 * ((c 1 / c 3) * δ (c 1 / c 3)⁻¹ + (c 1 / c 3)⁻¹ * δ (c 1 / c 3))) ≤ w 8 := by
      rw [map_mul, show (8 : F) = 4 * 2 by norm_num, map_mul]
      exact mul_le_mul_right hy _
    rw [map_mul, mul_comm (w ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1)))]
    exact mul_le_mul_left h4 _
  · rw [map_mul]
    calc _ ≤ w ((c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 8 - 1)) * 1 := mul_le_mul_right hE _
      _ = _ := mul_one _

theorem w858771 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (w966046 : X ≠ 0)
    (hem : e721402 S.w579066 c < 1) (hnb : o097893 S.w579066 c = e721402 S.w579066 c ^ 8)
    (hX : X = f670928 D S.w579066 c ^ 2 * e721402 S.w579066 c ^ 2) (w062432 : w022940 D S.w579066 S.δ0 c)
    (hG : o153732 D S.w579066 c * f670928 D S.w579066 c < X) (d : S.Dir) (w254759 : S.w d (c 0) = S.w d (c 1)) :
    S.w579066 (c 0) = S.w579066 (c 1) ∧ S.w579066 (c 3) = n746359 S.w579066 c ∧ S.w579066 (c 0 / c 1) = 1 ∧
      S.w579066 (c 0 / c 1 - 1) = 1 ∧ S.w579066 ((c 1 / c 3) ^ 4 * lam D c ^ 2) = X ∧
      S.w579066 (D (c 0 / c 1)) < S.w579066 (lam D c) ∧
      S.w579066 (m768693 D S.δ0 c 2 / (c 0 * c 1 * c 3)) < S.w579066 (lam D c) := by
  have w183632 : ∀ j, S.w579066 (c j) ≠ 0 := fun j => (Valuation.ne_zero_iff _).mpr (hc j)
  have w791923 : S.w579066 (c 0) = S.w579066 (c 1) := by
    refine w031248 (w183632 0) (w183632 1) ?_ ?_
    · rw [← S.size d (c 0), ← S.size d (c 1), w254759]
    · rw [S.w342915, S.w342915]
  have hr : w153357 D S.w579066 c < e721402 S.w579066 c * f670928 D S.w579066 c ∧
      w544947 D S.w579066 S.δ0 c 2 < e721402 S.w579066 c * f670928 D S.w579066 c := by
    have h := w062432
    unfold w022940 at h
    simpa only [hem, ↓reduceIte] using h
  have hnn : o153732 D S.w579066 c < f670928 D S.w579066 c * e721402 S.w579066 c ^ 2 := by
    by_contra hle
    rw [not_lt] at hle
    have h1 := mul_le_mul_left hle (f670928 D S.w579066 c)
    have e : f670928 D S.w579066 c ^ 2 * e721402 S.w579066 c ^ 2 = f670928 D S.w579066 c * e721402 S.w579066 c ^ 2 * f670928 D S.w579066 c := by
      rw [sq]; ac_rfl
    rw [hX, e] at hG
    exact absurd (lt_of_lt_of_le hG h1) (lt_irrefl _)
  obtain ⟨h3, -, w618899⟩ := w005283 D S.w579066 c hc heq hem w791923 hr.1 hnn
  have hN : n746359 S.w579066 c ≠ 0 := h3 ▸ w183632 3
  have hM : S.w579066 (c 1) ≠ 0 := w183632 1
  have w859066 : e721402 S.w579066 c = S.w579066 (c 1) / n746359 S.w579066 c := by rw [e721402, w791923, max_self]
  have hA1 : S.w579066 (c 0 / c 1) = 1 := by rw [map_div₀, w791923, div_self hM]
  have hbe : S.w579066 (v641011 c) = S.w579066 (c 1) ^ 8 := by
    have h := hnb
    rw [o097893, w859066, div_pow] at h
    exact (div_left_inj' (pow_ne_zero 8 hN)).mp h
  have w808654 : S.w579066 ((c 0 / c 1) ^ 8 - 1) = 1 := by
    have e : (c 0 / c 1) ^ 8 - 1 = v641011 c / c 1 ^ 8 := by
      simp only [v641011]
      field_simp [hc 1]
    rw [e, map_div₀, hbe, map_pow, div_self (pow_ne_zero 8 hM)]
  have w285211 : S.w579066 (c 0 / c 1 - 1) = 1 := by
    set A := c 0 / c 1 with w948971
    have hle : S.w579066 (A - 1) ≤ 1 :=
      (S.w579066.map_sub _ _).trans (by rw [hA1, map_one, max_self])
    refine le_antisymm hle (not_lt.mp fun hlt => ?_)
    have hk : ∀ k : ℕ, S.w579066 (A ^ k + 1) ≤ 1 := fun k =>
      (S.w579066.map_add _ _).trans (by rw [map_pow, hA1, one_pow, map_one, max_self])
    have hQ : S.w579066 ((A ^ 1 + 1) * (A ^ 2 + 1) * (A ^ 4 + 1)) ≤ 1 := by
      rw [map_mul, map_mul]
      exact mul_le_one' (mul_le_one' (hk 1) (hk 2)) (hk 4)
    have e : A ^ 8 - 1 = (A - 1) * ((A ^ 1 + 1) * (A ^ 2 + 1) * (A ^ 4 + 1)) := by ring
    have w376869 : S.w579066 (A ^ 8 - 1) < 1 := by
      rw [e, map_mul]
      have h2 := mul_le_mul_right hQ (S.w579066 (A - 1))
      rw [mul_one] at h2
      exact lt_of_le_of_lt h2 hlt
    rw [w808654] at w376869
    exact lt_irrefl _ w376869
  have w747130 : S.w579066 (v132842 D c 3 1) = f670928 D S.w579066 c * n746359 S.w579066 c ^ 2 := by
    rw [show v132842 D c 3 1 = -v132842 D c 1 3 by simp only [v132842]; ring, Valuation.map_neg, w618899]
  have hla : S.w579066 (lam D c) =
      f670928 D S.w579066 c * n746359 S.w579066 c ^ 2 / (S.w579066 (c 1) * n746359 S.w579066 c) := by
    rw [lam, map_div₀, map_mul, w747130, h3]
  have hD : D (c 0 / c 1) = -v132842 D c 0 1 / c 1 ^ 2 := by
    rw [Derivation.leibniz_div]
    simp only [v132842, smul_eq_mul]
    field_simp [hc 1]
    ring
  refine ⟨w791923, h3, hA1, w285211, ?_, ?_, ?_⟩
  · rw [map_mul, map_pow, map_pow, map_div₀, hla, h3, hX, w859066]
    field_simp
  · have e1 : S.w579066 (v132842 D c 0 1) = w153357 D S.w579066 c * n746359 S.w579066 c ^ 2 := by
      rw [w153357, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    have hpos : 0 < n746359 S.w579066 c ^ 2 / S.w579066 (c 1) ^ 2 :=
      zero_lt_iff.mpr (div_ne_zero (pow_ne_zero 2 hN) (pow_ne_zero 2 hM))
    rw [hD, map_div₀, Valuation.map_neg, map_pow, e1, hla]
    calc w153357 D S.w579066 c * n746359 S.w579066 c ^ 2 / S.w579066 (c 1) ^ 2
        = w153357 D S.w579066 c * (n746359 S.w579066 c ^ 2 / S.w579066 (c 1) ^ 2) := mul_div_assoc _ _ _
      _ < e721402 S.w579066 c * f670928 D S.w579066 c * (n746359 S.w579066 c ^ 2 / S.w579066 (c 1) ^ 2) :=
          mul_lt_mul_of_pos_right hr.1 hpos
      _ = _ := by
          rw [w859066]
          field_simp
  · have e1 : S.w579066 (m768693 D S.δ0 c 2) = w544947 D S.w579066 S.δ0 c 2 * n746359 S.w579066 c ^ 3 := by
      rw [w544947, div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
    have hpos : 0 < n746359 S.w579066 c ^ 3 / (S.w579066 (c 1) * S.w579066 (c 1) * n746359 S.w579066 c) :=
      zero_lt_iff.mpr (div_ne_zero (pow_ne_zero 3 hN) (mul_ne_zero (mul_ne_zero hM hM) hN))
    rw [map_div₀, map_mul, map_mul, e1, w791923, h3, hla]
    calc w544947 D S.w579066 S.δ0 c 2 * n746359 S.w579066 c ^ 3 / (S.w579066 (c 1) * S.w579066 (c 1) * n746359 S.w579066 c)
        = w544947 D S.w579066 S.δ0 c 2 *
            (n746359 S.w579066 c ^ 3 / (S.w579066 (c 1) * S.w579066 (c 1) * n746359 S.w579066 c)) := mul_div_assoc _ _ _
      _ < e721402 S.w579066 c * f670928 D S.w579066 c *
            (n746359 S.w579066 c ^ 3 / (S.w579066 (c 1) * S.w579066 (c 1) * n746359 S.w579066 c)) :=
          mul_lt_mul_of_pos_right hr.2 hpos
      _ = _ := by
          rw [w859066]
          field_simp

theorem w069438 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
  have h1 := hc 1
  have h3 := hc 3
  rw [lam, v132842, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem w638883 {x y : Γ} (hx : x ≠ 0) (ho : w875373 x = w875373 y) (h : x < y) :
    w553964 x < w553964 y := by
  have hy : y ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  rcases lt_trichotomy (w553964 x) (w553964 y) with h1 | h1 | h1
  · exact h1
  · exact absurd (w031248 hx hy h1 ho) h.ne
  · exact absurd h (not_lt.mpr (w906544 (x := y) (y := x) hx (Or.inr h1)).le)

theorem w766208 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) (d : S.Dir)
    (w300052 : lam D c ≠ 0) (hA1 : S.w579066 (c 0 / c 1) = 1)
    (hDA : S.w579066 (D (c 0 / c 1)) < S.w579066 (lam D c))
    (hmi : S.w579066 (m768693 D S.δ0 c 2 / (c 0 * c 1 * c 3)) < S.w579066 (lam D c)) :
    S.w579066 (4 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) < S.w579066 (lam D c) := by
  have w503105 : S.w579066 2 < 1 := (w922594 S d).2
  have w336380 : S.w579066 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, S.w579066.map_mul]
    exact mul_le_one' w503105.le w503105.le
  have w562518 : S.w579066 8 = S.w579066 4 * S.w579066 2 := by
    rw [← S.w579066.map_mul]; norm_num
  have w427904 : S.w579066 8 < 1 := by
    rw [w562518]; exact lt_of_le_of_lt (mul_le_mul_left w336380 _) (by rw [one_mul]; exact w503105)
  have w451795 : S.w579066 (lam D c) ≠ 0 := (Valuation.ne_zero_iff _).mpr w300052
  have w346887 : c 0 / c 1 ≠ 0 := div_ne_zero (hc 0) (hc 1)
  have w613789 : c 1 / c 3 ≠ 0 := div_ne_zero (hc 1) (hc 3)
  have hmax : max (S.w579066 (D (c 1 / c 3) / (c 1 / c 3))) (S.w579066 (D (c 0 / c 1) / (c 0 / c 1))) =
      S.w579066 (lam D c) := by
    rw [w069438 D c hc, S.w579066.map_div (D (c 0 / c 1)), hA1, div_one]
    exact max_eq_left hDA.le
  have w740289 : S.w579066 8 * S.w579066 (lam D c) < S.w579066 (lam D c) := by
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr w451795) w427904
  have hKC := w812851 D S.w579066 S.δ0 S.w121116 c hc
  rw [hmax] at hKC
  obtain ⟨φ, hφ⟩ := S.compat d
  have w416683 := w362651 D S.w579066 S.δ0 (S.δ d) φ
    (by intro g; have := hφ g; push_cast at this; exact this) (c 0 / c 1) (c 1 / c 3) w346887 w613789
  rw [hmax] at w416683
  have hsplit : 4 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) =
      (4 * symbol D S.δ0 (c 0 / c 1) (c 1 / c 3) + m768693 D S.δ0 c 2 / (c 0 * c 1 * c 3)) -
        m768693 D S.δ0 c 2 / (c 0 * c 1 * c 3) +
        4 * (symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
          symbol D S.δ0 (c 0 / c 1) (c 1 / c 3)) := by
    ring
  have h3 : S.w579066 (4 * (symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
      symbol D S.δ0 (c 0 / c 1) (c 1 / c 3))) ≤ S.w579066 8 * S.w579066 (lam D c) := by
    rw [S.w579066.map_mul, w562518, mul_assoc]
    exact mul_le_mul_right w416683 _
  rw [hsplit]
  refine lt_of_le_of_lt (S.w579066.map_add _ _) (max_lt ?_ (h3.trans_lt w740289))
  exact lt_of_le_of_lt (S.w579066.map_sub _ _) (max_lt (hKC.trans_lt w740289) hmi)


theorem w149096 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (w966046 : X ≠ 0) (w911548 : w875373 X = 0)
    (hem : e721402 S.w579066 c < 1) (hnb : o097893 S.w579066 c = e721402 S.w579066 c ^ 8)
    (hX : X = f670928 D S.w579066 c ^ 2 * e721402 S.w579066 c ^ 2) (w062432 : w022940 D S.w579066 S.δ0 c)
    (hG : o153732 D S.w579066 c * f670928 D S.w579066 c < X) (d : S.Dir) (w254759 : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
      symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) < X := by
  obtain ⟨-, -, hA1, -, hX', hDA, hmi⟩ :=
    w858771 S c X hc heq w966046 hem hnb hX w062432 hG d w254759
  have w300052 : lam D c ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, mul_zero, map_zero] at hX'
    exact w966046 hX'.symm
  have w359813 := w766208 S c hc d w300052 hA1 hDA hmi
  have hB : S.w579066 ((c 1 / c 3) ^ 4 * lam D c) ≠ 0 := (Valuation.ne_zero_iff _).mpr
    (mul_ne_zero (pow_ne_zero _ (div_ne_zero (hc 1) (hc 3))) w300052)
  have w076856 : S.w579066 ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
      symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) < X := by
    have w217862 : S.w579066 ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
        symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) = S.w579066 ((c 1 / c 3) ^ 4 * lam D c) *
          S.w579066 (4 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) := by
      simp only [S.w579066.map_mul, S.w579066.map_pow, hA1, one_pow, mul_one]
      ac_rfl
    have hXs : X = S.w579066 ((c 1 / c 3) ^ 4 * lam D c) * S.w579066 (lam D c) := by
      rw [← hX', ← S.w579066.map_mul]; ring_nf
    rw [w217862, hXs]
    exact mul_lt_mul_of_pos_left w359813 (zero_lt_iff.mpr hB)
  rcases eq_or_ne ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
      symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) 0 with h0 | h0
  · rw [h0, map_zero]; exact zero_lt_iff.mpr w966046
  have w713276 := (Valuation.ne_zero_iff S.w579066).mpr h0
  have hlg := w638883 w713276 (by rw [S.w342915, w911548]) w076856
  rw [← S.size d] at hlg
  exact w906544 w966046 (Or.inr hlg)

theorem w862174 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hc : ∀ j, c j ≠ 0) :
    w936138 D c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1) =
      (c 1 / c 3) ^ 4 * (2 * (lam D c ^ 2 * ((c 0 / c 1 + 1) *
          (2 * (c 0 / c 1) ^ 2 + c 0 / c 1 + 1))) +
        2 * (lam D c * (c 0 / c 1 + 1) ^ 3 * D (c 0 / c 1)) +
        (c 0 / c 1 + 1) ^ 2 * D (c 0 / c 1) ^ 2) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  rw [Derivation.leibniz_div]
  simp only [w936138, lam, v132842, map_add, smul_eq_mul]
  field_simp
  ring

theorem w257014 {x X : Γ} (hx : x ≠ 0) (w966046 : X ≠ 0) (ho : w875373 x = w875373 X)
    (h : x < X) : w553964 x < w553964 X := by
  rcases lt_trichotomy (w553964 x) (w553964 X) with hl | hl | hl
  · exact hl
  · exact absurd (w031248 hx w966046 hl ho) h.ne
  · exact absurd (w906544 hx (Or.inr hl)) (not_lt.mpr h.le)


theorem w517672 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (w966046 : X ≠ 0) (w911548 : w875373 X = 0)
    (hem : e721402 S.w579066 c < 1) (hnb : o097893 S.w579066 c = e721402 S.w579066 c ^ 8)
    (hX : X = f670928 D S.w579066 c ^ 2 * e721402 S.w579066 c ^ 2) (w062432 : w022940 D S.w579066 S.δ0 c)
    (hG : o153732 D S.w579066 c * f670928 D S.w579066 c < X) (d : S.Dir) (w254759 : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d (w936138 D c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1)) < X ∧
      S.w d (w936138 D c) = S.w d ((c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1)) := by
  have key := w862174 D c hc
  obtain ⟨-, -, hA1, w106705, hX', hDA, -⟩ :=
    w858771 S c X hc heq w966046 hem hnb hX w062432 hG d w254759
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero (hc 1) (hc 3)
  set A := c 0 / c 1 with w948971
  set h := c 1 / c 3 with w730680
  set la := lam D c with w618638
  have w503105 : S.w579066 2 < 1 := (w922594 S d).2
  have step : ∀ x : F, S.w579066 x = 1 → S.w579066 (x + 2) = 1 := fun x hx => by
    rw [S.w579066.map_add_eq_of_lt_left (hx ▸ w503105)]; exact hx
  have e1 : S.w579066 (A + 1) = 1 := by
    have := step _ w106705; rwa [show A - 1 + 2 = A + 1 by ring] at this
  have e2 : S.w579066 (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, S.w579066.map_mul, w106705, e1, one_mul]
  have w694113 : S.w579066 (A ^ 4 - 1) = 1 := by
    have := step _ e2
    rw [show A ^ 2 - 1 + 2 = A ^ 2 + 1 by ring] at this
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, S.w579066.map_mul, e2, this, one_mul]
  have w646646 : S.w579066 (h ^ 4 * la ^ 2 * (A ^ 4 - 1)) = X := by
    rw [S.w579066.map_mul, hX', w694113, mul_one]
  have hu : 0 < S.w579066 la := lt_of_le_of_lt zero_le hDA
  have hH : 0 < S.w579066 (h ^ 4) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (pow_ne_zero 4 hh))
  have hA2 : S.w579066 (2 * A ^ 2 + A + 1) ≤ 1 := by
    refine (S.w579066.map_add _ _).trans (max_le ((S.w579066.map_add _ _).trans (max_le ?_ ?_))
      S.w579066.map_one.le)
    · rw [S.w579066.map_mul, S.w579066.map_pow, hA1, one_pow, mul_one]; exact w503105.le
    · exact hA1.le
  have hu2 : S.w579066 2 * S.w579066 la ^ 2 < S.w579066 la ^ 2 := mul_lt_of_lt_one_left (pow_pos hu 2) w503105
  have hS : S.w579066 (2 * (la ^ 2 * ((A + 1) * (2 * A ^ 2 + A + 1))) +
      2 * (la * (A + 1) ^ 3 * D A) + (A + 1) ^ 2 * D A ^ 2) < S.w579066 la ^ 2 := by
    refine S.w579066.map_add_lt (S.w579066.map_add_lt ?_ ?_) ?_
    · rw [S.w579066.map_mul, S.w579066.map_mul, S.w579066.map_pow, S.w579066.map_mul, e1, one_mul]
      exact lt_of_le_of_lt (mul_le_mul_right (mul_le_of_le_one_right' hA2) _) hu2
    · rw [S.w579066.map_mul, S.w579066.map_mul, S.w579066.map_mul, S.w579066.map_pow, e1, one_pow, mul_one]
      refine lt_of_le_of_lt (mul_le_mul_right (mul_le_mul_right hDA.le _) _) ?_
      rw [← pow_two]; exact hu2
    · rw [S.w579066.map_mul, S.w579066.map_pow, S.w579066.map_pow, e1, one_pow, one_mul]
      exact pow_lt_pow_left₀ hDA zero_le (by norm_num)
  have he0 : S.w579066 (w936138 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1)) < X := by
    rw [key, ← hX', S.w579066.map_mul, S.w579066.map_mul (h ^ 4)]
    exact mul_lt_mul_of_pos_left (hS.trans_eq (S.w579066.map_pow la 2).symm) hH
  have w966373 : h ^ 4 * la ^ 2 * (A ^ 4 - 1) ≠ 0 := fun h0 => w966046 (by rw [← w646646, h0, map_zero])
  have w859370 : w936138 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1) = 0 ∨
      w553964 (S.w d (w936138 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1))) < w553964 X := by
    by_cases he : w936138 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1) = 0
    · exact Or.inl he
    right
    rw [S.size]
    exact w257014 ((Valuation.ne_zero_iff _).mpr he) w966046 (by rw [S.w342915, w911548]) he0
  have w242314 : S.w d (w936138 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1)) < X := by
    apply w906544 w966046
    rcases w859370 with he | he
    · left; rw [he, map_zero]
    · exact Or.inr he
  refine ⟨w242314, ?_⟩
  have w501449 : S.w d (w936138 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1)) <
      S.w d (h ^ 4 * la ^ 2 * (A ^ 4 - 1)) := by
    apply w906544 ((Valuation.ne_zero_iff _).mpr w966373)
    rcases w859370 with he | he
    · left; rw [he, map_zero]
    · right; rw [S.size d (h ^ 4 * la ^ 2 * (A ^ 4 - 1)), w646646]; exact he
  rw [show w936138 D c = h ^ 4 * la ^ 2 * (A ^ 4 - 1) + (w936138 D c - h ^ 4 * la ^ 2 * (A ^ 4 - 1))
    by ring]
  exact (S.w d).map_add_eq_of_lt_left w501449

theorem w557460 {x : Γ} (hx : x ≠ 0) (ho : w875373 x = 0) (h1 : x < 1) :
    w553964 x < 0 := by
  have w239942 : w553964 (1 : Γ) = 0 := by
    have := w771443 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at this; linarith
  have w122121 : w875373 (1 : Γ) = 0 := by
    have := w876845 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at this; omega
  have hle := w198149 hx h1.le
  rw [w239942] at hle
  rcases hle.lt_or_eq with h | h
  · exact h
  · exact absurd (w031248 hx one_ne_zero (by rw [h, w239942]) (by rw [ho, w122121]))
      h1.ne

theorem w769210 : w553964 (1 : Γ) = 0 := by
  have := w771443 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
  rw [one_mul] at this; linarith

theorem w454318 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (w966046 : X ≠ 0) (w911548 : w875373 X = 0)
    (hem : e721402 S.w579066 c < 1) (hnb : o097893 S.w579066 c = e721402 S.w579066 c ^ 8)
    (hX : X = f670928 D S.w579066 c ^ 2 * e721402 S.w579066 c ^ 2) (w062432 : w022940 D S.w579066 S.δ0 c)
    (hG : o153732 D S.w579066 c * f670928 D S.w579066 c < X) (d : S.Dir) (w254759 : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d ((c 1 / c 3) ^ 4 * lam D c ^ 2) *
        max (S.w d (2 * ((c 0 / c 1) ^ 2 - 1)))
          (max (S.w d 4) (S.w d ((c 0 / c 1) ^ 8 - 1))) <
      max X (S.w d (w936138 D c)) := by
  obtain ⟨-, -, -, hA1, hP, -, -⟩ :=
    w858771 S c X hc heq w966046 hem hnb hX w062432 hG d w254759
  have hI := (w517672 S c X hc heq w966046 w911548 hem hnb hX w062432 hG d w254759 hA).2
  obtain ⟨w682118, w739633⟩ := w922594 S d
  set A := c 0 / c 1 with w948971
  set Q := (c 1 / c 3) ^ 4 * lam D c ^ 2 with hQ
  have hne2 : S.w579066 (2 : F) ≠ 0 := by
    intro h; rw [h] at w739633
    have w279899 : (2 : F) ≠ 0 := by
      have : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
      rw [this]; exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
    exact w279899 ((Valuation.zero_iff _).mp h)
  have w079205 : w553964 (S.w579066 2) < 0 := w557460 hne2 (S.w342915 2) w739633
  have w469865 : S.w d (2 : F) ≠ 0 := by rw [w682118]; exact hne2
  have w081924 : ∀ g : F, S.w d g ≠ 0 → w553964 (S.w d g) = 0 → S.w d (g + 2) = S.w d g := by
    intro g hg hl
    apply Valuation.map_add_eq_of_lt_left
    exact w906544 hg (Or.inr (by rw [w682118, hl]; exact w079205))
  have hu0 : S.w d (A - 1) ≠ 0 := by
    intro h
    have : A - 1 = 0 := (Valuation.zero_iff _).mp h
    rw [this, map_zero] at hA1; exact zero_ne_one hA1
  have hul : w553964 (S.w d (A - 1)) = 0 := by
    rw [S.size d, hA1]; exact w769210
  set u := S.w d (A - 1) with hu
  have w453164 : S.w d (A + 1) = u := by
    rw [show A + 1 = (A - 1) + 2 by ring]; exact w081924 _ hu0 hul
  have w437720 : S.w d (A ^ 2 - 1) = u ^ 2 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, map_mul, w453164, sq]
  have w814052 : u ^ 2 ≠ 0 := pow_ne_zero _ hu0
  have w140366 : w553964 (u ^ 2) = 0 := by
    rw [sq, w771443 hu0 hu0, hul]; simp
  have w965064 : S.w d (A ^ 2 + 1) = u ^ 2 := by
    rw [show A ^ 2 + 1 = (A ^ 2 - 1) + 2 by ring, w081924 _ (by rw [w437720]; exact w814052)
      (by rw [w437720]; exact w140366), w437720]
  have w010489 : S.w d (A ^ 4 - 1) = u ^ 2 * u ^ 2 := by
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, map_mul, w437720, w965064]
  set v := S.w d (A ^ 4 - 1) with w573381
  have w961853 : v ≠ 0 := by rw [w010489]; exact mul_ne_zero w814052 w814052
  have w013595 : w553964 v = 0 := by rw [w010489, w771443 w814052 w814052, w140366]; simp
  have hv1 : v < 1 := by
    rw [w010489]
    have hu1 : u < 1 := hA
    have w426069 : u ^ 2 < 1 := pow_lt_one₀ zero_le hu1 two_ne_zero
    calc u ^ 2 * u ^ 2 ≤ 1 * u ^ 2 := mul_le_mul_of_nonneg_right w426069.le zero_le
      _ = u ^ 2 := one_mul _
      _ < 1 := w426069
  have w622153 : S.w d (A ^ 4 + 1) = v := by
    rw [show A ^ 4 + 1 = (A ^ 4 - 1) + 2 by ring]; exact w081924 _ w961853 w013595
  have w808654 : S.w d (A ^ 8 - 1) = v * v := by
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, map_mul, w622153]
  have w307765 : Q ≠ 0 := by
    intro h; rw [h, map_zero] at hP; exact w966046 hP.symm
  have w513159 : S.w d Q ≠ 0 := (Valuation.ne_zero_iff _).mpr w307765
  have hPl : w553964 (S.w d Q) = w553964 X := by rw [S.size d, hP]
  have hT : S.w d (w936138 D c) = S.w d Q * v := by rw [hI, map_mul]
  have h1 : S.w d Q * S.w d (2 * (A ^ 2 - 1)) < max X (S.w d (w936138 D c)) := by
    refine lt_max_of_lt_left (w906544 w966046 (Or.inr ?_))
    rw [map_mul (S.w d) 2 (A ^ 2 - 1), w437720, w771443 w513159 (mul_ne_zero w469865 w814052),
      w771443 w469865 w814052, hPl, w140366, w682118]
    linarith
  have h2 : S.w d Q * S.w d 4 < max X (S.w d (w936138 D c)) := by
    refine lt_max_of_lt_left (w906544 w966046 (Or.inr ?_))
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul (S.w d) 2 2,
      w771443 w513159 (mul_ne_zero w469865 w469865), w771443 w469865 w469865, hPl, w682118]
    linarith
  have h3 : S.w d Q * S.w d (A ^ 8 - 1) < max X (S.w d (w936138 D c)) := by
    refine lt_max_of_lt_right ?_
    rw [hT, w808654]
    have w920957 : v * v < v := by
      calc v * v < 1 * v := mul_lt_mul_of_pos_right hv1 (zero_lt_iff.mpr w961853)
        _ = v := one_mul _
    exact mul_lt_mul_of_pos_left w920957 (zero_lt_iff.mpr w513159)
  rcases max_choice (S.w d (2 * (A ^ 2 - 1))) (max (S.w d 4) (S.w d (A ^ 8 - 1))) with h | h <;>
    rw [h]
  · exact h1
  · rcases max_choice (S.w d 4) (S.w d (A ^ 8 - 1)) with h' | h' <;> rw [h']
    · exact h2
    · exact h3

theorem w736513 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (c : Fin 4 → F) (X : Γ) (w966046 : X ≠ 0)
    (hA1 : S.w579066 (c 0 / c 1) = 1) (hX' : S.w579066 ((c 1 / c 3) ^ 4 * lam D c ^ 2) = X)
    (hDA : S.w579066 (D (c 0 / c 1)) < S.w579066 (lam D c)) (d : S.Dir) :
    S.w d 8 * S.w d ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1)) < X := by
  set g := (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 7 * D (c 0 / c 1) with hg
  rcases eq_or_ne g 0 with h0 | h0
  · rw [h0, (S.w d).map_zero, mul_zero]; exact zero_lt_iff.mpr w966046
  have w376869 : (8 : F) ≠ 0 := by
    rw [show (8 : F) = algebraMap K F 8 from (map_ofNat (algebraMap K F) 8).symm]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr (by norm_num)
  have h2 : (2 : F) ≠ 0 := by
    rw [show (2 : F) = algebraMap K F 2 from (map_ofNat (algebraMap K F) 2).symm]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  have w562518 : S.w d 8 ≠ 0 := (Valuation.ne_zero_iff _).mpr w376869
  have w316762 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have w371075 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
  have w416526 : S.w579066 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hw01 : S.w579066 1 ≠ 0 := by rw [S.w579066.map_one]; exact one_ne_zero
  have hs := S.small
  push_cast at hs
  have w239942 : w553964 (S.w579066 1) = 0 := by
    have e := w771443 hw01 hw01
    rw [← S.w579066.map_mul, one_mul] at e
    linarith
  have w667311 : w553964 (S.w579066 2) < w553964 (S.w579066 1) := by
    rcases (w198149 w416526 (hs.le.trans_eq S.w579066.map_one.symm)).lt_or_eq with h | h
    · exact h
    · exfalso
      have e := w031248 w416526 hw01 h (by rw [S.w342915, S.w342915])
      rw [S.w579066.map_one] at e
      exact hs.ne e
  have w754594 : w553964 (S.w579066 8) = 3 * w553964 (S.w579066 2) := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num, S.w579066.map_mul, S.w579066.map_mul,
      w771443 (mul_ne_zero w416526 w416526) w416526, w771443 w416526 w416526]
    ring
  have w711106 : S.w579066 g ≤ X := by
    rw [← hX', hg]
    simp only [map_mul, map_pow, hA1, one_pow, mul_one]
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_right hDA.le _
  have hlg : w553964 (S.w579066 g) ≤ w553964 X := w198149 w371075 w711106
  refine w906544 w966046 (Or.inr ?_)
  rw [w771443 w562518 w316762, S.size, S.size, w754594]
  linarith

theorem w692913 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (c : Fin 4 → F) (X : Γ) (hc : ∀ j, c j ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (w966046 : X ≠ 0) (w911548 : w875373 X = 0)
    (hem : e721402 S.w579066 c < 1) (hnb : o097893 S.w579066 c = e721402 S.w579066 c ^ 8)
    (hX : X = f670928 D S.w579066 c ^ 2 * e721402 S.w579066 c ^ 2) (w062432 : w022940 D S.w579066 S.δ0 c)
    (hG : o153732 D S.w579066 c * f670928 D S.w579066 c < X) (d : S.Dir) (w254759 : S.w d (c 0) = S.w d (c 1))
    (hA : S.w d (c 0 / c 1 - 1) < 1) :
    S.w d (w163276 D (S.δ d) (w023256 c) - w163276 D (S.δ d) c) < max X (S.w d (w936138 D c)) := by
  obtain ⟨-, -, hA1, -, hX', hDA, -⟩ :=
    w858771 S c X hc heq w966046 hem hnb hX w062432 hG d w254759
  have w513829 := w454318 S c X hc heq w966046 w911548 hem hnb hX w062432 hG d w254759 hA
  refine lt_of_le_of_lt (w930426 D (S.w d) (S.δ d) (S.ap d) c hc heq) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt ?_ w513829
    rw [(S.w d).map_mul]
    exact mul_le_mul_right ((le_max_right _ _).trans (le_max_right _ _)) _
  · exact lt_of_lt_of_le (w736513 S c X w966046 hA1 hX' hDA d) (le_max_left _ _)

theorem w717284 (hR : v667774) (hC : Choice) (hT : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : w897359 D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = w002935 (algebraMap K F z) i a) (w491845 : v359527 D S.w579066 S.δ0 b X)
    (w743437 : v081207 S.w579066 b ^ 8 ≤ o097893 S.w579066 b) (hG : o153732 D S.w579066 b * f670928 D S.w579066 b < X) (s : Bool)
    (hs : w022940 D S.w579066 S.δ0 (v992182 s b)) (hz2 : w211410 D S.w579066 S.δ0 (v992182 s b) = X ^ 2) (d : S.Dir)
    (w551031 : o097893 (S.w d) b < v081207 (S.w d) b ^ 8) :
    S.w d (w936138 D (v992182 s b)) ≤ X ∧ (S.w d (w936138 D (v992182 s b)) = X →
      S.w d (w163276 D (S.δ d) b) = X ∧ S.w d (w163276 D (S.δ d) (v992182 s b)) = X) := by
  obtain ⟨w713276, hem, hnb, hX, -, -, w357600, w254759, hA⟩ :=
    w212364 hC hT S a z X hz ha htop i b hb w743437 hG s hs hz2 d w551031
  have w050337 := w550063 hC S a z hz ha i
  rw [← hb] at w050337
  have w774998 : v992182 s b 0 ^ 8 + v992182 s b 3 ^ 8 = v992182 s b 1 ^ 8 + v992182 s b 2 ^ 8 := by
    cases s
    · simpa [v992182] using w050337.eq
    · simp only [v992182, ↓reduceIte, w023256, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      linear_combination -w050337.eq
  have w568790 : o153732 D S.w579066 (v992182 s b) * f670928 D S.w579066 (v992182 s b) < X := by
    rw [(w809180 D S.w579066 b w050337.eq s).1, (w809180 D S.w579066 b w050337.eq s).2]
    exact hG
  have w966046 : X ≠ 0 := htop.1.1
  have w911548 : w875373 X = 0 := htop.1.2.1
  have hbc : b = v992182 s b ∨ b = w023256 (v992182 s b) := by
    cases s
    · left; simp [v992182]
    · right; funext j; fin_cases j <;> rfl
  generalize v992182 s b = c at w713276 hem hnb hX w357600 w254759 hA w774998 w568790 hs hbc ⊢
  have hbe : v641011 c ≠ 0 := by
    intro h0
    have hpos : 0 < n746359 S.w579066 c := by
      rw [w350851]
      exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (w713276 0))) le_sup_left
    have w304012 : e721402 S.w579066 c ≠ 0 := by
      rw [e721402]
      refine div_ne_zero ?_ hpos.ne'
      exact (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (w713276 0)))
        (le_max_left _ _)).ne'
    rw [o097893, h0, map_zero, zero_div] at hnb
    exact w304012 (pow_eq_zero_iff (n := 8) (by norm_num) |>.mp hnb.symm)
  have two := w922594 S d
  have w503105 : S.w d 2 < 1 := two.1 ▸ two.2
  have w044747 := w409450 hR D (S.w d) (S.δ d) w503105 (S.ap d) c w713276 hbe hA
  have w093005 := w149096 S c X w713276 w774998 w966046 w911548 hem hnb hX hs w568790 d w254759 hA
  have w182341 := w517672 S c X w713276 w774998 w966046 w911548 hem hnb hX hs w568790 d w254759 hA
  have w176867 := w454318 S c X w713276 w774998 w966046 w911548 hem hnb hX hs w568790 d w254759 hA
  have kK := w692913 S c X w713276 w774998 w966046 w911548 hem hnb hX hs w568790 d w254759 hA
  have hle : X ≤ max X (S.w d (w936138 D c)) := le_max_left _ _
  have key : S.w d (w163276 D (S.δ d) c - w936138 D c) < max X (S.w d (w936138 D c)) := by
    have e : w163276 D (S.δ d) c - w936138 D c =
        (w163276 D (S.δ d) c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1) -
          (c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
            symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) +
        ((c 1 / c 3) ^ 4 * lam D c * (c 0 / c 1) ^ 8 * 4 *
            symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) +
        -(w936138 D c - (c 1 / c 3) ^ 4 * lam D c ^ 2 * ((c 0 / c 1) ^ 4 - 1)) := by ring
    rw [e]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (lt_of_le_of_lt w044747 w176867)
      (lt_of_lt_of_le w093005 hle)) ?_
    rw [Valuation.map_neg]
    exact lt_of_lt_of_le w182341.1 hle
  have hsplit : ∀ y : F, y = w936138 D c + (y - w936138 D c) := fun y => by ring
  have w018205 : S.w d (w936138 D c) ≤ X := by
    by_contra hgt
    rw [not_le] at hgt
    rw [max_eq_right hgt.le] at key
    have : S.w d (w163276 D (S.δ d) c) = S.w d (w936138 D c) := by
      rw [hsplit (w163276 D (S.δ d) c)]
      exact Valuation.map_add_eq_of_lt_left _ key
    exact absurd (this ▸ w357600) (not_le.mpr hgt)
  refine ⟨w018205, fun hT => ?_⟩
  rw [hT, max_self] at key kK
  have hc : S.w d (w163276 D (S.δ d) c) = X := by
    rw [hsplit (w163276 D (S.δ d) c), Valuation.map_add_eq_of_lt_left _ (hT ▸ key), hT]
  refine ⟨?_, hc⟩
  rcases hbc with rfl | rfl
  · exact hc
  · have e : w163276 D (S.δ d) (w023256 c) =
        w163276 D (S.δ d) c + (w163276 D (S.δ d) (w023256 c) - w163276 D (S.δ d) c) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (hc ▸ kK), hc]

theorem w274392 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold n746359
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp [Finset.sup_insert, Finset.sup_singleton, max_assoc]

theorem w690492 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w (w023256 c) = n746359 w c := by
  rw [w274392, w274392]
  simp [w023256, max_comm]

theorem w186507 (n : Γ) : Monotone fun x : Γ => x / n := by
  intro x y h
  simp only [div_eq_mul_inv]
  exact mul_le_mul_left h _

theorem w605198 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    v081207 w c = min (e721402 w c) (e721402 w (w023256 c)) := by
  unfold v081207 e721402
  rw [w690492]
  exact (w186507 (n746359 w c)).map_min

theorem w970686 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) : o097893 w c ≤ v081207 w c ^ 8 := by
  have w527694 : ∀ x y : Γ, max (x ^ 8) (y ^ 8) = max x y ^ 8 := fun x y =>
    ((pow_left_mono 8).map_max).symm
  have h1 : w (v641011 c) ≤ max (w (c 0)) (w (c 1)) ^ 8 := by
    unfold v641011
    calc w (c 0 ^ 8 - c 1 ^ 8) ≤ max (w (c 0 ^ 8)) (w (c 1 ^ 8)) := Valuation.map_sub _ _ _
      _ = _ := by rw [map_pow, map_pow, w527694]
  have h2 : w (v641011 c) ≤ max (w (c 2)) (w (c 3)) ^ 8 := by
    have hb : v641011 c = c 2 ^ 8 - c 3 ^ 8 := by unfold v641011; linear_combination heq
    rw [hb]
    calc w (c 2 ^ 8 - c 3 ^ 8) ≤ max (w (c 2 ^ 8)) (w (c 3 ^ 8)) := Valuation.map_sub _ _ _
      _ = _ := by rw [map_pow, map_pow, w527694]
  have h3 : w (v641011 c) ≤ min (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) ^ 8 := by
    rw [(pow_left_mono 8).map_min]
    exact le_min h1 h2
  unfold o097893 v081207
  rw [div_pow]
  exact w186507 _ h3

theorem w889201 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (s : Bool) :
    o097893 w (v992182 s b) = o097893 w b ∧ v081207 w (v992182 s b) = v081207 w b := by
  cases s
  · exact ⟨rfl, rfl⟩
  · have hbe : v641011 (w023256 b) = v641011 b := by
      simp only [v641011, w023256]
      simp
      linear_combination -heq
    refine ⟨?_, ?_⟩
    · simp only [v992182, ite_true]
      unfold o097893
      rw [hbe, w690492]
    · simp only [v992182, ite_true]
      rw [w605198, w605198 w b, min_comm]
      unfold e721402
      rw [w690492, w690492]
      simp [w023256]

theorem w128713 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (hr : w022940 D w δ c) (h : v081207 w c ^ 8 ≤ o097893 w c) : e721402 w c < 1 := by
  by_contra w112245
  unfold w022940 at hr
  rw [if_neg w112245] at hr
  obtain ⟨hac, hnb, -⟩ := hr
  have w890153 : v081207 w c = 1 := by
    rw [w605198, hac]
    exact min_eq_right (not_lt.1 w112245)
  rw [w890153, one_pow] at h
  exact absurd (lt_of_le_of_lt h hnb) (lt_irrefl _)

theorem w276313 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h3 : w (c 3) = n746359 w c) : v081207 w c = e721402 w c := by
  unfold v081207 e721402
  congr 1
  apply min_eq_left
  calc max (w (c 0)) (w (c 1)) ≤ n746359 w c := by rw [w274392]; exact le_max_left _ _
    _ = w (c 3) := h3.symm
    _ ≤ _ := le_max_right _ _

theorem w219649 (hR : v667774) (hC : Choice) (hT : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (ha : w897359 D a) (htop : Top S a (algebraMap K F z) X) (i : Fin 3) (b : Fin 4 → F)
    (hb : b = w002935 (algebraMap K F z) i a) (w491845 : v359527 D S.w579066 S.δ0 b X)
    (w743437 : v081207 S.w579066 b ^ 8 ≤ o097893 S.w579066 b) :
    ∀ d, w486531 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 ∧
      (o097893 (S.w d) b = v081207 (S.w d) b ^ 8 ∨ S.w d (w163276 D (S.δ d) b) = X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  obtain ⟨s, hs, hz2, -⟩ := w491845.1
  have hG := w789334 hR hC hT S a z X hz ha htop i b hb w491845 w743437
  have hI := w253988 hR hC hT S a z X hz ha htop i b hb w491845 w743437 hG s hs hz2
  have w754092 : w897359 D b := by
    have := (hC K F D S.w579066 S.δ0 a (algebraMap K F z) h2 S.w121116 hζ ha (i, false)).1
    rw [hb]; exact this
  have w467482 : w897359 D (v992182 s b) := by
    have := (hC K F D S.w579066 S.δ0 a (algebraMap K F z) h2 S.w121116 hζ ha (i, s)).1
    rw [hb]; exact this
  have w910240 := fun w => w889201 w b w754092.eq s
  have w304012 : e721402 S.w579066 (v992182 s b) < 1 :=
    w128713 D S.w579066 S.δ0 _ hs (by rw [(w910240 _).1, (w910240 _).2]; exact w743437)
  have hdir : ∀ d, S.w d 2 < 1 ∧
      w486531 D (S.w d) (S.δ d) a (algebraMap K F z) = w211410 D (S.w d) (S.δ d) (v992182 s b) ∧
      S.w d (v992182 s b 3) = n746359 (S.w d) (v992182 s b) ∧ v081207 (S.w d) b = e721402 (S.w d) (v992182 s b) := by
    intro d
    have hsB : w022940 D S.w579066 S.δ0 (v992182 s (w002935 (algebraMap K F z) i a)) := by rw [← hb]; exact hs
    obtain ⟨hw, s', -, hxi, -, hss⟩ := w950157 hC hT S a z hz ha i s hsB d
    rw [← hb] at hxi hss
    rw [hss w304012] at hxi
    obtain ⟨h3, -⟩ := w929863 S (v992182 s b) w467482.ne w467482.eq w304012 d
    refine ⟨hw, hxi, h3, ?_⟩
    rw [← (w910240 _).2]
    exact w276313 _ _ h3
  have hbound : ∀ d, w486531 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ X ^ 2 := htop.1.2.2.2
  have w869464 : ∀ d, ¬ o097893 (S.w d) b < v081207 (S.w d) b ^ 8 → o097893 (S.w d) b = v081207 (S.w d) b ^ 8 ∧
      S.w d (w936138 D (v992182 s b)) ^ 2 ≤ w486531 D (S.w d) (S.δ d) a (algebraMap K F z) := by
    intro d h
    have he : o097893 (S.w d) b = v081207 (S.w d) b ^ 8 :=
      le_antisymm (w970686 _ b w754092.eq) (not_lt.1 h)
    obtain ⟨hw, hxi, h3, w890153⟩ := hdir d
    refine ⟨he, ?_⟩
    rw [hxi]
    calc S.w d (w936138 D (v992182 s b)) ^ 2 ≤ p531163 D (S.w d) (v992182 s b) :=
          w641247 D (S.w d) _ w467482.ne hw h3 (by rw [(w910240 _).1, he, w890153])
      _ ≤ w211410 D (S.w d) (S.δ d) (v992182 s b) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hA := w062829 S (w936138 D (v992182 s b)) (fun d => by
    rw [hI]
    by_cases h : o097893 (S.w d) b < v081207 (S.w d) b ^ 8
    · exact (w717284 hR hC hT S a z X hz ha htop i b hb w491845 w743437 hG s hs hz2 d h).1
    · exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1
        ((w869464 d h).2.trans (hbound d)))
  rw [hI] at hA
  intro d
  by_cases h : o097893 (S.w d) b < v081207 (S.w d) b ^ 8
  · obtain ⟨-, hK⟩ := w717284 hR hC hT S a z X hz ha htop i b hb w491845 w743437 hG s hs hz2 d h
    obtain ⟨he1, w441559⟩ := hK (hA d)
    refine ⟨le_antisymm (hbound d) ?_, Or.inr he1⟩
    obtain ⟨-, hxi, -, w890153⟩ := hdir d
    rw [hxi]
    have hlt : o097893 (S.w d) (v992182 s b) < e721402 (S.w d) (v992182 s b) ^ 8 := by
      rw [(w910240 _).1, ← w890153]; exact h
    unfold w211410
    rw [if_pos hlt, w441559]
    exact le_max_right _ _
  · obtain ⟨he, hle⟩ := w869464 d h
    exact ⟨le_antisymm (hbound d) (by rw [← hA d]; exact hle), Or.inl he⟩

end w999448

theorem w999448 : v930451 w391842 := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz ha htop i w491845
  refine ⟨htop.1.1, htop.1.2.1, w491845, fun d => ?_⟩
  obtain ⟨s, hs, -, -⟩ := w491845.1
  obtain ⟨-, s', hs', hxi, w841737, -⟩ := w999448.w950157 hC hT S a z hz ha i s hs d
  have key : w486531 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 ∧
      (o097893 (S.w d) (w002935 (algebraMap K F z) i a) = v081207 (S.w d) (w002935 (algebraMap K F z) i a) ^ 8 ∨
        S.w d (w163276 D (S.δ d) (w002935 (algebraMap K F z) i a)) = X) := by
    rcases lt_or_ge (o097893 S.w579066 (w002935 (algebraMap K F z) i a)) (v081207 S.w579066 (w002935 (algebraMap K F z) i a) ^ 8)
      with h | h
    · have g := w999448.w641265 hR hC hT S a z X hz ha htop i _ rfl w491845 h d
      exact ⟨g.1, Or.inr g.2⟩
    · exact w999448.w219649 hR hC hT S a z X hz ha htop i _ rfl w491845 h d
  refine ⟨⟨s', hs', ?_, ?_⟩, key.2⟩
  · rw [← hxi]; exact key.1
  · rw [← w841737]; exact htop.2.2.2 d

end w439130.w376741
