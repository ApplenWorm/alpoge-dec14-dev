import P.M60787

noncomputable section

namespace w439130.w376741

open Classical w439130.w469703 w439130.w057554 IntermediateField

namespace w151927


theorem w425041 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (w088828 : w875373 x = w875373 y) (h : x < y) : w553964 x < w553964 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at w088828 ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt] at h
  have h2 : (ofLex (Multiplicative.toAdd x')).2 = (ofLex (Multiplicative.toAdd y')).2 := by omega
  rcases Prod.Lex.lt_iff.mp h with h | ⟨_, h⟩
  · exact h
  · exact absurd h2 (ne_of_lt h)

theorem w982526 {x y : Γ} (hy : y ≠ 0) (h : w553964 x < w553964 y) (hx : x ≠ 0) : x < y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem w101069 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) {x y : F} (h : S.w579066 x < S.w579066 y) (d : S.Dir) : S.w d x < S.w d y := by
  have hy0 : S.w579066 y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  have hy : y ≠ 0 := fun h' => hy0 (by simp [h'])
  have hdy : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  by_cases hx : x = 0
  · subst hx; simpa using zero_lt_iff.mpr hdy
  have hx0 : S.w579066 x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hl := w425041 hx0 hy0 (by rw [S.w342915, S.w342915]) h
  rw [← S.size d x, ← S.size d y] at hl
  exact w982526 hdy hl ((Valuation.ne_zero_iff _).mpr hx)

theorem w105734 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (a : Fin 4 → F) (e : S.Dir → Γ) (g : F) (k : ℕ)
    (hd : ∀ d, ∃ H, S.w d H * n746359 (S.w d) a ^ k ≤ e d ∧ S.w579066 (g - H) < S.w579066 g) :
    ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤ e d := by
  intro d
  obtain ⟨H, hH, hc⟩ := hd d
  have h1 := w101069 S hc d
  have h2 : S.w d g ≤ max (S.w d H) (S.w d (g - H)) := by
    simpa using Valuation.map_add (S.w d) H (g - H)
  rcases le_max_iff.mp h2 with h | h
  · exact le_trans (mul_le_mul_left h _) hH
  · exact absurd h (not_le.mpr h1)

theorem w407803 {b : Fin 4 → Γ} : Finset.univ.sup b = max (max (b 0) (b 1)) (max (b 2) (b 3)) := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by fin_cases i <;> simp
  · exact max_le (max_le (Finset.le_sup (Finset.mem_univ 0)) (Finset.le_sup (Finset.mem_univ 1)))
      (max_le (Finset.le_sup (Finset.mem_univ 2)) (Finset.le_sup (Finset.mem_univ 3)))

theorem w899511 {F : Type} [Field F] (v : Valuation F Γ) {ζ : F} (hζ : ζ ^ 8 = -1) : v ζ = 1 := by
  have h : v ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v ζ) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 (by norm_num)))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 (by norm_num)))

theorem w581031 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    n746359 v (w021641 k c) = n746359 v c := by
  fin_cases k <;> simp [w021641, w023256, n746359, w407803, max_comm, max_left_comm]

theorem w573578 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) {ζ : F} (hζ : v ζ = 1)
    (q : Fin 3 × Bool) : n746359 v (v157470 a ζ q) = n746359 v a := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> simp [v157470, v992182, w002935, w023256, n746359, w407803, hζ, max_comm, max_left_comm]

def w601086 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ)
    (δ : F → F) (c : Fin 4 → F) : F :=
  if v (c 0) = n746359 v c then w104755 D δ c else if v (c 2) = n746359 v c then w409785 D δ c
  else w409785 D δ ![c 0, c 2, c 1, c 3]

theorem w417431 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) : w743370 D v δ c = n746359 v c * v (w601086 D v δ c) := by
  unfold w743370 w601086; split_ifs <;> rfl

theorem w939787 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) : ∃ k, w130820 D v δ c = w743370 D v δ (w021641 k c) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => w743370 D v δ (w021641 k c))
  exact ⟨k, hk⟩


theorem w303001 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : w553964 x = w553964 y) (h : x ≤ y) :
    w875373 y ≤ w875373 x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨_, h⟩
  · exact absurd hl (ne_of_lt h)
  · omega

theorem w102875 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : w553964 x = w553964 y)
    (ho : w875373 x = w875373 y) : x = y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have h : x' = y' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    exact Prod.ext hl (by omega)
  rw [h]

theorem w323542 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) (j : Fin 4) :
    v (a j) ≤ n746359 v a :=
  Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ j)

theorem w323993 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (e : S.Dir → Γ) (E : Γ) (g : F)
    (k : ℕ) (hk : 0 < k) (w530810 : E < S.w579066 g * n746359 S.w579066 a ^ k)
    (hle : ∀ d, e d ≤ S.w579066 g * n746359 S.w579066 a ^ k)
    (w365541 : ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤ max (e d) E)
    (i : Fin 4) (hi : S.w579066 (a i) = n746359 S.w579066 a) (d : S.Dir) :
    S.w d (a i) = n746359 (S.w d) a ∧ e d = S.w579066 g * n746359 S.w579066 a ^ k := by
  have w595136 : S.w579066 g * n746359 S.w579066 a ^ k ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le w530810)
  have hg : g ≠ 0 := by
    rintro rfl
    exact w595136 (by simp)
  have hgi : g * a i ^ k ≠ 0 := mul_ne_zero hg (pow_ne_zero _ (ha i))
  have hw0 : S.w579066 (g * a i ^ k) = S.w579066 g * n746359 S.w579066 a ^ k := by rw [map_mul, map_pow, hi]
  have w082346 : w875373 (S.w579066 g * n746359 S.w579066 a ^ k) = 0 := by rw [← hw0]; exact S.w342915 _
  have hM : ∀ d, S.w d (g * a i ^ k) ≤ S.w d g * n746359 (S.w d) a ^ k := by
    intro d
    rw [map_mul, map_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (w323542 _ a i) k) zero_le
  have hP : ∀ d, S.w d (g * a i ^ k) ≤ S.w579066 g * n746359 S.w579066 a ^ k := fun d =>
    le_trans (hM d) (le_trans (w365541 d) (max_le (hle d) w530810.le))
  have hpos : ∀ d, 0 ≤ w875373 (S.w d (g * a i ^ k)) := by
    intro d
    have h := w303001 ((Valuation.ne_zero_iff _).mpr hgi) w595136
      (by rw [S.size, hw0]) (hP d)
    rwa [w082346] at h
  have w579418 : ∀ d, w875373 (S.w d (g * a i ^ k)) = 0 := by
    have hs := S.sum (g * a i ^ k)
    have hf := S.fin (g * a i ^ k)
    intro d
    by_contra w713276
    rw [finsum_eq_sum _ hf] at hs
    have hmem : d ∈ hf.toFinset := by simpa using w713276
    exact w713276 ((Finset.sum_eq_zero_iff_of_nonneg (fun d _ => hpos d)).mp hs d hmem)
  have hPN : S.w d (g * a i ^ k) = S.w579066 g * n746359 S.w579066 a ^ k :=
    w102875 ((Valuation.ne_zero_iff _).mpr hgi) w595136 (by rw [S.size, hw0])
      (by rw [w579418, w082346])
  have hMN : S.w d g * n746359 (S.w d) a ^ k = S.w579066 g * n746359 S.w579066 a ^ k :=
    le_antisymm (le_trans (w365541 d) (max_le (hle d) w530810.le)) (hPN ▸ hM d)
  refine ⟨?_, ?_⟩
  · apply le_antisymm (w323542 _ a i)
    have hgd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    have h2 : S.w d g * S.w d (a i) ^ k = S.w d g * n746359 (S.w d) a ^ k := by
      rw [← map_pow, ← map_mul, hPN, hMN]
    exact le_of_pow_le_pow_left₀ (Nat.pos_iff_ne_zero.mp hk) zero_le
      (mul_left_cancel₀ hgd h2).symm.le
  · apply le_antisymm (hle d)
    have h3 := w365541 d
    rw [hMN] at h3
    rcases le_max_iff.mp h3 with h | h
    · exact h
    · exact absurd h (not_le.mpr w530810)

theorem w146522 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (e : S.Dir → Γ) (E : Γ) (g : F)
    (k : ℕ) (hk : 0 < k) (hE : w875373 E = 0) (w530810 : E < S.w579066 g * n746359 S.w579066 a ^ k)
    (hle : ∀ d, e d ≤ S.w579066 g * n746359 S.w579066 a ^ k)
    (w365541 : ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤ max (e d) E) :
    ¬ w492574 S a ∧ ∀ d, e d = S.w579066 g * n746359 S.w579066 a ^ k := by
  refine ⟨?_, fun d => ?_⟩
  · rintro ⟨i, j, hi, hj⟩
    obtain ⟨c, hc⟩ := S.regular (a j / a i) (fun d => by
      rw [map_div₀, (w323993 S a ha e E g k hk w530810 hle w365541 i hi d).1]
      exact div_le_one_of_le₀ (w323542 _ a j) zero_le)
    exact hj c hc
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w579066 (a i))
    exact (w323993 S a ha e E g k hk w530810 hle w365541 i hi.symm d).2

theorem w014788 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (a : Fin 4 → F) (k : Fin 4) :
    m768693 D δ' a k - m768693 D δ a k = 4 * (
      (δ' (a (k.succAbove 0)) - δ (a (k.succAbove 0)) - φ * D (a (k.succAbove 0))) *
        v132842 D a (k.succAbove 1) (k.succAbove 2) -
      (δ' (a (k.succAbove 1)) - δ (a (k.succAbove 1)) - φ * D (a (k.succAbove 1))) *
        v132842 D a (k.succAbove 0) (k.succAbove 2) +
      (δ' (a (k.succAbove 2)) - δ (a (k.succAbove 2)) - φ * D (a (k.succAbove 2))) *
        v132842 D a (k.succAbove 0) (k.succAbove 1)) := by
  simp only [m768693, v015178, v132842, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Fin.succ_zero_eq_one]
  ring

theorem w578707 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    v (v132842 D a i j) ≤ f670928 D v a * n746359 v a ^ 2 := by
  by_cases h0 : n746359 v a = 0
  · have ha : ∀ l, a l = 0 := fun l => by
      have : v (a l) ≤ n746359 v a := Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ l)
      rw [h0] at this
      exact (Valuation.zero_iff v).mp (le_antisymm this zero_le)
    simp [v132842, ha]
  · rw [f670928, div_mul_cancel₀ _ (pow_ne_zero _ h0)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (v132842 D a q.1 q.2))
      (Finset.mem_univ (i, j))

theorem w719008 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (a : Fin 4 → F)
    (h : ∀ i, v (δ' (a i) - δ (a i) - φ * D (a i)) ≤ v 2 * v (a i)) (i j l : Fin 4) :
    v ((δ' (a i) - δ (a i) - φ * D (a i)) * v132842 D a j l) ≤ v 2 * (f670928 D v a * n746359 v a ^ 3) := by
  rw [Valuation.map_mul]
  have hi : v (a i) ≤ n746359 v a := Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ i)
  calc v (δ' (a i) - δ (a i) - φ * D (a i)) * v (v132842 D a j l)
      ≤ (v 2 * n746359 v a) * (f670928 D v a * n746359 v a ^ 2) :=
        mul_le_mul' (le_trans (h i) (mul_le_mul_right hi _)) (w578707 D v a j l)
    _ = v 2 * (f670928 D v a * n746359 v a ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem w110778 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (a : Fin 4 → F)
    (h : ∀ i, v (δ' (a i) - δ (a i) - φ * D (a i)) ≤ v 2 * v (a i)) (k : Fin 4) :
    v (m768693 D δ' a k - m768693 D δ a k) ≤ v 8 * (f670928 D v a * n746359 v a ^ 3) := by
  rw [w014788 D δ δ' φ a k, Valuation.map_mul]
  have w376869 : v 8 = v 4 * v 2 := by rw [← Valuation.map_mul]; norm_num
  rw [w376869, mul_assoc (v 4)]
  refine mul_le_mul_right (α := Γ) ?_ _
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (w719008 D v δ δ' φ a h _ _ _))
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;>
    exact w719008 D v δ δ' φ a h _ _ _

theorem w727686 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (v : Valuation F Γ) {a : Fin 4 → F} (hs : w897359 D a) (j : Fin 4)
    (h : ∀ i, i ≠ j → v (a i) < n746359 v a) : False := by
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => v (a i))
  have hN : n746359 v a = v (a k) := hk
  have hkj : k = j := by
    by_contra w713276
    exact lt_irrefl _ (hN ▸ h k w713276)
  subst hkj
  have hp : ∀ i, i ≠ k → v (a i ^ 8) < v (a k ^ 8) := fun i hi => by
    rw [map_pow, map_pow, ← hN]
    exact pow_lt_pow_left₀ (h i hi) zero_le (by norm_num)
  have he := hs.eq
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 3 ^ 8 := by linear_combination he
    have := v.map_sub_lt (v.map_add_lt (hp 1 (by decide)) (hp 2 (by decide))) (hp 3 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 2 ^ 8 := by linear_combination -he
    have := v.map_sub_lt (v.map_add_lt (hp 0 (by decide)) (hp 3 (by decide))) (hp 2 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 - a 1 ^ 8 := by linear_combination -he
    have := v.map_sub_lt (v.map_add_lt (hp 0 (by decide)) (hp 3 (by decide))) (hp 1 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination he
    have := v.map_sub_lt (v.map_add_lt (hp 1 (by decide)) (hp 2 (by decide))) (hp 0 (by decide))
    rw [← e] at this
    exact lt_irrefl _ this

theorem w425706 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : v ζ = 1) (hN : 0 < n746359 v a) (q : Fin 3 × Bool) (hq : e721402 v (v157470 a ζ q) < 1) :
    v (v157470 a ζ q 0) < n746359 v a ∧ v (v157470 a ζ q 1) < n746359 v a := by
  unfold e721402 at hq
  rw [w573578 v a hζ q, div_lt_one₀ hN, max_lt_iff] at hq
  exact hq

theorem w866151 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hs : w897359 D a)
    (q q' : Fin 3 × Bool) (hq : e721402 v (v157470 a ζ q) < 1) (hq' : e721402 v (v157470 a ζ q') < 1) : q = q' := by
  have hz := w899511 v hζ
  have hN : 0 < n746359 v a :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (hs.ne 0)))
    (Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ 0))
  have h := w425706 v a hz hN q hq
  have h' := w425706 v a hz hN q' hq'
  have key := w727686 v hs
  obtain ⟨i, s⟩ := q
  obtain ⟨i', s'⟩ := q'
  fin_cases i <;> cases s <;> fin_cases i' <;> cases s' <;>
    simp [v157470, v992182, w002935, w023256, map_mul, hz] at h h' ⊢ <;>
    obtain ⟨h0, h1⟩ := h <;> obtain ⟨h2, h3⟩ := h' <;>
    first
    | (refine (key 0 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)
    | (refine (key 1 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)
    | (refine (key 2 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)
    | (refine (key 3 ?_).elim; intro i hi
       fin_cases i <;> first | exact absurd rfl hi | assumption)

theorem w924468 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K F).injective

theorem w301090 {F : Type} [Field F] (v : Valuation F Γ) (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact le_trans (Valuation.map_add _ _ _) (max_le ih (le_of_eq (map_one v)))

theorem w783441 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    a 2 ^ 7 * a 1 * v132842 D a 2 3 - a 0 ^ 7 * a 3 * v132842 D a 0 1 = v641011 a * v132842 D a 1 3 := by
  have := w924468 (K := K) (F := F)
  have hD := congrArg D h
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  have hD' : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    have w376869 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ w376869
    norm_num at hD
    linear_combination hD
  simp only [v132842, v641011]
  linear_combination (-(a 1) * D (a 3)) * h + (a 1 * a 3) * hD'

theorem w997047 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1) (x : F)
    (hx : v (x ^ 8 - 1) < 1) : v (x - 1) < 1 := by
  by_contra hy
  rw [not_lt] at hy
  have hpos : (0 : Γ) < v (x - 1) := lt_of_lt_of_le zero_lt_one hy
  have hk : ∀ (n k : ℕ), k ≤ 7 → v ((n : F) * (x - 1) ^ k) ≤ v (x - 1) ^ 7 := by
    intro n k hk
    rw [Valuation.map_mul, map_pow]
    calc v (n : F) * v (x - 1) ^ k ≤ 1 * v (x - 1) ^ k :=
          mul_le_mul_left (w301090 v n) _
      _ = v (x - 1) ^ k := one_mul _
      _ ≤ v (x - 1) ^ 7 := pow_le_pow_right₀ hy hk
  have hP : v ((4 : ℕ) * (x - 1) ^ 7 + (14 : ℕ) * (x - 1) ^ 6 + (28 : ℕ) * (x - 1) ^ 5 +
      (35 : ℕ) * (x - 1) ^ 4 + (28 : ℕ) * (x - 1) ^ 3 + (14 : ℕ) * (x - 1) ^ 2 +
      (4 : ℕ) * (x - 1) ^ 1) ≤ v (x - 1) ^ 7 := by
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hk _ _ (by norm_num)))
    exact hk _ _ (by norm_num)
  have he : (x - 1) ^ 8 = (x ^ 8 - 1) - 2 * ((4 : ℕ) * (x - 1) ^ 7 + (14 : ℕ) * (x - 1) ^ 6 +
      (28 : ℕ) * (x - 1) ^ 5 + (35 : ℕ) * (x - 1) ^ 4 + (28 : ℕ) * (x - 1) ^ 3 +
      (14 : ℕ) * (x - 1) ^ 2 + (4 : ℕ) * (x - 1) ^ 1) := by
    push_cast; ring
  have h7 : v (x - 1) ^ 7 ≤ v (x - 1) ^ 8 := pow_le_pow_right₀ hy (by norm_num)
  have h1 : 1 ≤ v (x - 1) ^ 8 := one_le_pow₀ hy
  have hlt : v ((x - 1) ^ 8) < v (x - 1) ^ 8 := by
    rw [he]
    refine Valuation.map_sub_lt _ (lt_of_lt_of_le hx h1) ?_
    rw [Valuation.map_mul]
    calc v 2 * _ ≤ v 2 * v (x - 1) ^ 7 := mul_le_mul_right hP _
      _ < 1 * v (x - 1) ^ 7 := by
          apply mul_lt_mul_of_pos_right h2 (pow_pos hpos 7)
      _ = v (x - 1) ^ 7 := one_mul _
      _ ≤ v (x - 1) ^ 8 := h7
  rw [map_pow] at hlt
  exact lt_irrefl _ hlt

theorem w619116 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    n746359 v (w023256 c) = n746359 v c := by
  simpa [w021641] using w581031 v c 2

theorem w149335 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (c : Fin 4 → F) :
    o153732 D v (w023256 c) = o153732 D v c := by
  simp only [o153732, w619116]
  rw [max_comm]
  rfl

theorem w017130 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (c : Fin 4 → F) :
    f670928 D v (w023256 c) = f670928 D v c := by
  have h : ∀ i j, v132842 D (w023256 c) i j = v132842 D c (i + 2) (j + 2) := by
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  have h4 : ∀ i : Fin 4, i + 2 + 2 = i := by decide
  simp only [f670928, w619116]
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro q _
    rw [h]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (v132842 D c q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · apply Finset.sup_le
    intro q _
    have e : v132842 D c q.1 q.2 = v132842 D (w023256 c) (q.1 + 2) (q.2 + 2) := by rw [h, h4, h4]
    rw [e]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (v132842 D (w023256 c) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))

theorem w077617 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : w553964 x = w553964 y)
    (ho : w875373 x = w875373 y) : x = y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  have h : ofLex (Multiplicative.toAdd x') = ofLex (Multiplicative.toAdd y') :=
    Prod.ext hl (by omega)
  rw [ofLex_inj] at h
  rw [Multiplicative.toAdd.injective h]

theorem w380287 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) : S.w d 2 = S.w579066 2 := by
  have := w924468 (K := K) (F := F)
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  apply w077617 ((Valuation.ne_zero_iff _).mpr h2)
    ((Valuation.ne_zero_iff _).mpr h2) (S.size d 2)
  rw [S.w342915, e, S.const]

theorem w193226 {F : Type} [Field F] (v : Valuation F Γ) (s : Bool) (c : Fin 4 → F) :
    n746359 v (v992182 s c) = n746359 v c := by
  cases s <;> simp [v992182, w619116]

theorem w910607 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (s : Bool) (c : Fin 4 → F) :
    o153732 D v (v992182 s c) = o153732 D v c := by
  cases s <;> simp [v992182, w149335]

theorem w088400 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (s : Bool) (c : Fin 4 → F) :
    f670928 D v (v992182 s c) = f670928 D v c := by
  cases s <;> simp [v992182, w017130]

theorem w819513 (hC : Choice) (hT : v108580) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (q : Fin 3 × Bool)
    (hq : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q)) (d : S.Dir) :
    ∃ s, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (q.1, s)) ∧
      v676901 D (S.w d) (S.δ d) a (algebraMap K F z) =
        w359541 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (q.1, s)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨s, hs'⟩ := ((hT K F D S a z X hz hs).2 d).2.2 q.1 ⟨q.2, hq⟩
  have h2 : S.w d 2 < 1 := by rw [w380287]; exact S.small
  exact ⟨s, hs', ((hC K F D (S.w d) (S.δ d) a _ h2 (S.ap d) hζ hs (q.1, s)).2 hs').2.1⟩

theorem w897296 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (c : Fin 4 → F) (j : Fin 4)
    (hj : v (c j) = n746359 v c) (p : F) (hp : p = v132842 D c 0 1 ∨ p = v132842 D c 2 3) (i i' : Fin 4) :
    v (p * v132842 D c i i' / c j ^ 6) * n746359 v c ^ 2 ≤ o153732 D v c * f670928 D v c := by
  by_cases h0 : n746359 v c = 0
  · rw [h0]; simp
  have hp1 : v p ≤ max (v (v132842 D c 0 1)) (v (v132842 D c 2 3)) := by
    rcases hp with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hp2 : v (v132842 D c i i') ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => v (v132842 D c q.1 q.2) :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (v132842 D c q.1 q.2)) (Finset.mem_univ (i, i'))
  have e1 : v (p * v132842 D c i i' / c j ^ 6) * n746359 v c ^ 2 =
      v p * v (v132842 D c i i') / (n746359 v c ^ 2 * n746359 v c ^ 2) := by
    rw [Valuation.map_div, Valuation.map_mul, map_pow, hj, div_mul_eq_mul_div,
      div_eq_div_iff (pow_ne_zero _ h0) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h0))]
    simp only [mul_assoc, ← pow_add, Nat.reduceAdd]
  rw [e1, o153732, f670928, div_mul_div_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul' hp1 hp2) zero_le'

theorem w356392 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (c : Fin 4 → F) (hc : w897359 D c) (hem : e721402 S.w579066 c < 1) :
    S.w579066 (c 3) = n746359 S.w579066 c ∧ ∀ d, S.w d (c 3) = n746359 (S.w d) c := by
  have hn : ∀ v : Valuation F Γ,
      n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => w407803
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have hpos : (0 : Γ) < n746359 S.w579066 c := by
    rw [hn]
    exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc3)
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have w254759 : max (S.w579066 (c 0)) (S.w579066 (c 1)) < n746359 S.w579066 c := (div_lt_one₀ hpos).mp hem
  have hbe : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hc.eq
  have w411695 : S.w579066 (c 2 ^ 8 - c 3 ^ 8) < n746359 S.w579066 c ^ 8 := by
    rw [hbe]
    refine Valuation.map_sub_lt _ ?_ ?_ <;> rw [map_pow] <;>
      refine pow_lt_pow_left₀ (lt_of_le_of_lt ?_ w254759) zero_le' (by norm_num)
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hm : max (S.w579066 (c 2)) (S.w579066 (c 3)) = n746359 S.w579066 c := by
    have e := hn S.w579066
    rcases le_total (max (S.w579066 (c 0)) (S.w579066 (c 1))) (max (S.w579066 (c 2)) (S.w579066 (c 3))) with h | h
    · rw [e, max_eq_right h]
    · rw [e, max_eq_left h] at w254759
      exact absurd w254759 (lt_irrefl _)
  have h23 : S.w579066 (c 2) = S.w579066 (c 3) := by
    by_contra w713276
    rcases lt_or_gt_of_ne w713276 with h | h
    · have e : S.w579066 (c 2 ^ 8 - c 3 ^ 8) = S.w579066 (c 3) ^ 8 := by
        rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow]
      have w694113 : S.w579066 (c 3) = n746359 S.w579066 c := by rw [← hm, max_eq_right (le_of_lt h)]
      rw [e, w694113] at w411695
      exact lt_irrefl _ w411695
    · have e : S.w579066 (c 2 ^ 8 - c 3 ^ 8) = S.w579066 (c 2) ^ 8 := by
        rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow]
      have e2 : S.w579066 (c 2) = n746359 S.w579066 c := by rw [← hm, max_eq_left (le_of_lt h)]
      rw [e, e2] at w411695
      exact lt_irrefl _ w411695
  have h3 : S.w579066 (c 3) = n746359 S.w579066 c := by rw [← hm, h23, max_self]
  have w677075 : (0 : Γ) < S.w579066 (c 3) := (Valuation.pos_iff _).mpr hc3
  have w418287 : S.w579066 ((c 2 / c 3) ^ 8 - 1) < 1 := by
    have e : (c 2 / c 3) ^ 8 - 1 = (c 2 ^ 8 - c 3 ^ 8) / c 3 ^ 8 := by field_simp
    rw [e, Valuation.map_div, map_pow, div_lt_one₀ (pow_pos w677075 8), h3]
    exact w411695
  have w752278 := w997047 S.w579066 S.small (c 2 / c 3) w418287
  have hlt : S.w579066 (c 2 - c 3) < S.w579066 (c 3) := by
    have e : c 2 - c 3 = c 3 * (c 2 / c 3 - 1) := by field_simp
    rw [e, Valuation.map_mul]
    calc S.w579066 (c 3) * S.w579066 (c 2 / c 3 - 1) < S.w579066 (c 3) * 1 :=
          mul_lt_mul_of_pos_left w752278 w677075
      _ = S.w579066 (c 3) := mul_one _
  refine ⟨h3, fun d => ?_⟩
  have w417024 : S.w d (c 2) = S.w d (c 3) := Valuation.map_eq_of_sub_lt _ (w101069 S hlt d)
  have h0d : S.w d (c 0) < S.w d (c 3) :=
    w101069 S (lt_of_le_of_lt (le_max_left _ _) (w254759.trans_eq h3.symm)) d
  have w477685 : S.w d (c 1) < S.w d (c 3) :=
    w101069 S (lt_of_le_of_lt (le_max_right _ _) (w254759.trans_eq h3.symm)) d
  rw [hn, w417024, max_self, max_eq_right (max_le h0d.le w477685.le)]

theorem w165444 (hC : Choice) (hT : v108580) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (q : Fin 3 × Bool)
    (hq : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w841737 : v676901 D S.w579066 S.δ0 a (algebraMap K F z) =
      o153732 D S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q))
    (g : F) (hg0 : S.w579066 g * n746359 S.w579066 (v157470 a (algebraMap K F z) q) ^ 2 =
      o153732 D S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q))
    (hgd : ∀ d, S.w d g * n746359 (S.w d) (v157470 a (algebraMap K F z) q) ^ 2 ≤
      o153732 D (S.w d) (v157470 a (algebraMap K F z) q) * f670928 D (S.w d) (v157470 a (algebraMap K F z) q))
    (hnd : ∀ d s, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (q.1, s)) →
      ¬ w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (q.1, s)) ≤
        (S.w d 2 * (e721402 (S.w d) (v157470 a (algebraMap K F z) (q.1, s)) *
          f670928 D (S.w d) (v157470 a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2 →
      o153732 D (S.w d) (v157470 a (algebraMap K F z) q) * f670928 D (S.w d) (v157470 a (algebraMap K F z) q) ≤
        max (w130820 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (q.1, s))) (S.w579066 2 * X)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.w579066 g * n746359 S.w579066 a ^ k = v676901 D S.w579066 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤
        max (v676901 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.w579066 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hA : ∀ v : Valuation F Γ, n746359 v a = n746359 v (v157470 a (algebraMap K F z) q) :=
    fun v => (w573578 v a (w899511 v hζ) q).symm
  refine ⟨g, 2, by norm_num, by rw [w841737, hA, hg0], fun d => ?_⟩
  rw [hA]
  obtain ⟨s, w528665, w890221⟩ := w819513 hC hT K F D S a z X hz hs q hq d
  have hb := hgd d
  rw [w890221, w359541]
  split_ifs with w845670
  · have hnn : o153732 D (S.w d) (v157470 a (algebraMap K F z) (q.1, s)) *
        f670928 D (S.w d) (v157470 a (algebraMap K F z) (q.1, s)) =
        o153732 D (S.w d) (v157470 a (algebraMap K F z) q) * f670928 D (S.w d) (v157470 a (algebraMap K F z) q) := by
      have e : v157470 a (algebraMap K F z) (q.1, s) = v992182 s (w002935 (algebraMap K F z) q.1 a) := rfl
      have e' : v157470 a (algebraMap K F z) q = v992182 q.2 (w002935 (algebraMap K F z) q.1 a) := rfl
      rw [e, e', w910607, w088400, w910607, w088400]
    rw [hnn]
    exact le_trans hb (le_max_left _ _)
  · exact le_trans hb (hnd d s w528665 w845670)

theorem w836039 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (c : Fin 4 → F) (hc : w897359 D c) (j : Fin 4)
    (hj0 : S.w579066 (c j) = n746359 S.w579066 c) (w080892 : ∀ d, S.w d (c j) = n746359 (S.w d) c) :
    ∃ g : F, S.w579066 g * n746359 S.w579066 c ^ 2 = o153732 D S.w579066 c * f670928 D S.w579066 c ∧
      ∀ d, S.w d g * n746359 (S.w d) c ^ 2 ≤ o153732 D (S.w d) c * f670928 D (S.w d) c := by
  obtain ⟨p, hp, w710571⟩ : ∃ p, (p = v132842 D c 0 1 ∨ p = v132842 D c 2 3) ∧
      S.w579066 p = max (S.w579066 (v132842 D c 0 1)) (S.w579066 (v132842 D c 2 3)) := by
    rcases le_total (S.w579066 (v132842 D c 0 1)) (S.w579066 (v132842 D c 2 3)) with h | h
    · exact ⟨_, Or.inr rfl, (max_eq_right h).symm⟩
    · exact ⟨_, Or.inl rfl, (max_eq_left h).symm⟩
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D c q.1 q.2))
  refine ⟨p * v132842 D c r.1 r.2 / c j ^ 6, ?_,
    fun d => w897296 D (S.w d) c j (w080892 d) p hp r.1 r.2⟩
  have h0 : n746359 S.w579066 c ≠ 0 := by
    rw [← hj0]; exact (Valuation.ne_zero_iff _).mpr (hc.ne j)
  rw [o153732, f670928, hr, ← w710571, Valuation.map_div, Valuation.map_mul, map_pow, hj0,
    div_mul_div_comm, div_mul_eq_mul_div,
    div_eq_div_iff (pow_ne_zero _ h0) (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h0))]
  simp only [mul_assoc, ← pow_add, Nat.reduceAdd]

theorem w701827 {F : Type} [Field F] (v : Valuation F Γ) (x : F)
    (hx : v (x - 1) < 1) (n : ℕ) : v (x ^ n - 1) < 1 := by
  have h1 : v x = 1 := by
    have := Valuation.map_eq_of_sub_lt v (x := (1 : F)) (y := x) (by rwa [map_one])
    rwa [map_one] at this
  rw [← geom_sum_mul, Valuation.map_mul]
  have hs : v (∑ i ∈ Finset.range n, x ^ i) ≤ 1 :=
    Valuation.map_sum_le v fun i _ => by rw [map_pow, h1, one_pow]
  calc v (∑ i ∈ Finset.range n, x ^ i) * v (x - 1) ≤ 1 * v (x - 1) := mul_le_mul_left hs _
    _ < 1 := by rw [one_mul]; exact hx

theorem w475517 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (hy : y ≠ 0)
    (h : v (x / y - 1) < 1) : v (x - y) < v y := by
  have w573381 : (0 : Γ) < v y := (Valuation.pos_iff _).mpr hy
  have e : x - y = y * (x / y - 1) := by field_simp
  rw [e, Valuation.map_mul]
  calc v y * v (x / y - 1) < v y * 1 := mul_lt_mul_of_pos_left h w573381
    _ = v y := mul_one _

theorem w952706 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1) (x y : F)
    (N : Γ) (hy0 : y ≠ 0) (hm : max (v x) (v y) = N) (hb : v (x ^ 8 - y ^ 8) < N ^ 8) :
    v x = N ∧ v y = N ∧ v (x / y - 1) < 1 := by
  have hxy : v x = v y := by
    by_contra w713276
    rcases lt_or_gt_of_ne w713276 with h | h
    · rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow,
        ← hm, max_eq_right h.le] at hb
      exact lt_irrefl _ hb
    · rw [Valuation.map_sub_eq_of_lt_left _ (by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)), map_pow,
        ← hm, max_eq_left h.le] at hb
      exact lt_irrefl _ hb
  have w328037 : v y = N := by rw [← hm, hxy, max_self]
  refine ⟨hxy.trans w328037, w328037, w997047 v h2 _ ?_⟩
  have w573381 : (0 : Γ) < v y := (Valuation.pos_iff _).mpr hy0
  have e : (x / y) ^ 8 - 1 = (x ^ 8 - y ^ 8) / y ^ 8 := by field_simp
  rw [e, Valuation.map_div, map_pow, div_lt_one₀ (pow_pos w573381 8), w328037]
  exact hb

theorem w996254 {F : Type} [Field F] (v : Valuation F Γ) (x y u P : F) (N m : Γ)
    (hx : v x = N) (hy : v y = N) (hy0 : y ≠ 0) (hP : v P ≤ m) (hm : 0 < m) (hN : 0 < N)
    (hq : v (u / y - 1) < 1) : v (x * P * (u ^ 7 - y ^ 7)) < m * N ^ 8 := by
  have e : u ^ 7 - y ^ 7 = y ^ 7 * ((u / y) ^ 7 - 1) := by field_simp
  have hr := w701827 v _ hq 7
  rw [e, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, hx, hy]
  calc N * v P * (N ^ 7 * v ((u / y) ^ 7 - 1)) ≤ N * m * (N ^ 7 * v ((u / y) ^ 7 - 1)) :=
        mul_le_mul_left (mul_le_mul_right hP N) _
    _ < N * m * (N ^ 7 * 1) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hr (pow_pos hN 7)) (mul_pos hN hm)
    _ = m * N ^ 8 := by rw [mul_one, mul_comm N m, mul_assoc, ← pow_succ']

theorem w405177 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hem : e721402 w c = 1)
    (hE : 0 < f670928 D w c) (h2 : 0 < w 2)
    (hX : w211410 D w δ c ≤ X ^ 2) (w619423 : w 2 * X < o153732 D w c * f670928 D w c)
    (w845670 : w211410 D w δ c ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2) :
    o097893 w c * f670928 D w c < o153732 D w c := by
  have hpos : p531163 D w c ≤ w211410 D w δ c := by
    unfold w211410; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  rw [hem, one_mul] at w845670
  simp only [p531163, hem, one_pow, one_mul, mul_one] at hpos
  rcases le_or_gt (o097893 w c) (w 4) with hb | hb
  · have w560937 : 0 < w 4 := by rw [h4]; exact pow_pos h2 2
    rw [max_eq_right hb, div_le_iff₀ w560937] at hpos
    have h1 : f670928 D w c ^ 4 * o097893 w c ^ 2 < (o153732 D w c * f670928 D w c) ^ 2 := by
      calc f670928 D w c ^ 4 * o097893 w c ^ 2 ≤ w211410 D w δ c * w 4 := hpos
        _ ≤ X ^ 2 * w 4 := mul_le_mul_left hX _
        _ = (w 2 * X) ^ 2 := by   rw [h4, mul_pow, mul_comm]
        _ < (o153732 D w c * f670928 D w c) ^ 2 := pow_lt_pow_left₀ w619423 zero_le' (by norm_num)
    have e1 : f670928 D w c ^ 4 * o097893 w c ^ 2 = (o097893 w c * f670928 D w c) ^ 2 * f670928 D w c ^ 2 := by
      rw [mul_pow, mul_assoc,     ← pow_add, mul_comm]
    rw [e1, mul_pow (o153732 D w c)] at h1
    exact lt_of_pow_lt_pow_left₀  2 zero_le' (lt_of_mul_lt_mul_right h1 zero_le')
  · exfalso
    have w055743 : 0 < o097893 w c := lt_of_le_of_lt zero_le' hb
    rw [max_eq_left hb.le, div_le_iff₀ w055743] at hpos
    have : f670928 D w c ^ 4 * o097893 w c ^ 2 < f670928 D w c ^ 4 * o097893 w c ^ 2 := by
      calc f670928 D w c ^ 4 * o097893 w c ^ 2 ≤ w211410 D w δ c * o097893 w c := hpos
        _ ≤ (w 2 * f670928 D w c ^ 2) ^ 2 * o097893 w c := mul_le_mul_left w845670 _
        _ = w 4 * f670928 D w c ^ 4 * o097893 w c := by rw [mul_pow, h4, ← pow_mul]
        _ < o097893 w c * f670928 D w c ^ 4 * o097893 w c := by
            refine mul_lt_mul_of_pos_right ?_ w055743
            exact mul_lt_mul_of_pos_right hb (pow_pos hE 4)
        _ = f670928 D w c ^ 4 * o097893 w c ^ 2 := by rw [mul_comm (o097893 w c), mul_assoc, ← pow_two]
    exact lt_irrefl _ this

theorem w388497 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (c : Fin 4 → F) (hc : w897359 D c)
    (hem : e721402 S.w579066 c = 1) (w128328 : e721402 S.w579066 (w023256 c) = 1) (hnb : o097893 S.w579066 c < 1)
    (hlt : o097893 S.w579066 c * f670928 D S.w579066 c < o153732 D S.w579066 c) :
    ∃ g : F, S.w579066 g * n746359 S.w579066 c ^ 2 = o153732 D S.w579066 c * f670928 D S.w579066 c ∧
      ∀ d, S.w d g * n746359 (S.w d) c ^ 2 ≤ o153732 D (S.w d) c * f670928 D (S.w d) c := by
  obtain ⟨N, hN⟩ : ∃ N, n746359 S.w579066 c = N := ⟨_, rfl⟩
  have hn : ∀ v : Valuation F Γ,
      n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => w407803
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have w595136 : N ≠ 0 := by
    rw [← hN, hn]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  have w291740 : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm w595136)
  rw [e721402, hN] at hem
  rw [e721402, w619116, hN] at w128328
  have e0 : w023256 c 0 = c 2 := rfl
  have e1 : w023256 c 1 = c 3 := rfl
  rw [e0, e1] at w128328
  rw [o097893, hN] at hnb
  have w912459 : max (S.w579066 (c 0)) (S.w579066 (c 1)) = N := (div_eq_one_iff_eq w595136).mp hem
  have w676891 : max (S.w579066 (c 2)) (S.w579066 (c 3)) = N := (div_eq_one_iff_eq w595136).mp w128328
  have hbe : S.w579066 (v641011 c) < N ^ 8 := (div_lt_one₀ (pow_pos w291740 8)).mp hnb
  have w729057 : c 2 ^ 8 - c 3 ^ 8 = v641011 c := by
    simp only [v641011]; linear_combination (-1 : F) * hc.eq
  obtain ⟨-, w425033, w550909⟩ := w952706 S.w579066 S.small (c 0) (c 1) N hc1 w912459 hbe
  obtain ⟨-, w091250, w054849⟩ :=
    w952706 S.w579066 S.small (c 2) (c 3) N hc3 w676891 (by rw [w729057]; exact hbe)
  have w298922 : 0 < S.w579066 (v132842 D c 0 1) := (Valuation.pos_iff _).mpr (hc.w727026 0 1 (by decide))
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D c q.1 q.2))
  have hsup : ∀ i j, S.w579066 (v132842 D c i j) ≤ S.w579066 (v132842 D c r.1 r.2) := fun i j => by
    rw [← hr]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hP : 0 < S.w579066 (v132842 D c r.1 r.2) := lt_of_lt_of_le w298922 (hsup 0 1)
  obtain ⟨m, w358442⟩ : ∃ m, max (S.w579066 (v132842 D c 0 1)) (S.w579066 (v132842 D c 2 3)) = m := ⟨_, rfl⟩
  have w384432 : S.w579066 (v132842 D c 0 1) ≤ m := w358442 ▸ le_max_left _ _
  have w663212 : S.w579066 (v132842 D c 2 3) ≤ m := w358442 ▸ le_max_right _ _
  have hm : 0 < m := lt_of_lt_of_le w298922 w384432
  have w036682 : S.w579066 (v641011 c) * S.w579066 (v132842 D c r.1 r.2) < m * N ^ 8 := by
    rw [o097893, f670928, o153732, hN, hr, w358442, div_mul_div_comm, div_lt_div_iff₀ (mul_pos (pow_pos w291740 8)
      (pow_pos w291740 2)) (pow_pos w291740 2), ← mul_assoc] at hlt
    exact lt_of_mul_lt_mul_right hlt zero_le'
  have t1 : S.w579066 (v641011 c * v132842 D c 1 3) < m * N ^ 8 := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul_right (hsup 1 3) _) w036682
  have t2 := w996254 S.w579066 (c 1) (c 3) (c 2) (v132842 D c 2 3) N m w425033 w091250 hc3 w663212 hm w291740 w054849
  have w823203 := w996254 S.w579066 (c 3) (c 1) (c 0) (v132842 D c 0 1) N m w091250 w425033 hc1 w384432 hm w291740 w550909
  have w759487 : c 1 * c 3 * (c 3 ^ 6 * v132842 D c 2 3 - c 1 ^ 6 * v132842 D c 0 1) =
      v641011 c * v132842 D c 1 3 - c 1 * v132842 D c 2 3 * (c 2 ^ 7 - c 3 ^ 7) +
        c 3 * v132842 D c 0 1 * (c 0 ^ 7 - c 1 ^ 7) := by
    linear_combination w783441 D c hc.eq
  have hdiff : S.w579066 (c 3 ^ 6 * v132842 D c 2 3 - c 1 ^ 6 * v132842 D c 0 1) < m * N ^ 6 := by
    have h := Valuation.map_add_lt S.w579066 (Valuation.map_sub_lt S.w579066 t1 t2) w823203
    rw [← w759487, Valuation.map_mul, Valuation.map_mul, w425033, w091250] at h
    have e : m * N ^ 8 = m * N ^ 6 * (N * N) := by rw [mul_assoc, ← pow_two, ← pow_add]
    rw [e, mul_comm (N * N)] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have w573381 : S.w579066 (v132842 D c 0 1) = m ∧ S.w579066 (v132842 D c 2 3) = m := by
    rcases lt_trichotomy (S.w579066 (v132842 D c 0 1)) (S.w579066 (v132842 D c 2 3)) with h | h | h
    · exfalso
      have w734498 : S.w579066 (v132842 D c 2 3) = m := by rw [← w358442, max_eq_right h.le]
      have w501449 : S.w579066 (c 1 ^ 6 * v132842 D c 0 1) < S.w579066 (c 3 ^ 6 * v132842 D c 2 3) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, w425033, w091250]
        exact mul_lt_mul_of_pos_left h (pow_pos w291740 6)
      rw [Valuation.map_sub_eq_of_lt_left _ w501449, Valuation.map_mul, map_pow, w091250, w734498,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
    · have w978027 : max (S.w579066 (v132842 D c 0 1)) (S.w579066 (v132842 D c 2 3)) = S.w579066 (v132842 D c 0 1) := by
        rw [h, max_self]
      exact ⟨by rw [← w358442, w978027], by rw [← h, ← w358442, w978027]⟩
    · exfalso
      have w904513 : S.w579066 (v132842 D c 0 1) = m := by rw [← w358442, max_eq_left h.le]
      have w501449 : S.w579066 (c 3 ^ 6 * v132842 D c 2 3) < S.w579066 (c 1 ^ 6 * v132842 D c 0 1) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, w425033, w091250]
        exact mul_lt_mul_of_pos_left h (pow_pos w291740 6)
      rw [Valuation.map_sub_eq_of_lt_right _ w501449, Valuation.map_mul, map_pow, w425033, w904513,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
  have hg : S.w579066 (v132842 D c 0 1 * v132842 D c r.1 r.2 / c 3 ^ 6) =
      m * S.w579066 (v132842 D c r.1 r.2) / N ^ 6 := by
    rw [Valuation.map_div, Valuation.map_mul, map_pow, w091250, w573381.1]
  have hgg : S.w579066 (v132842 D c 0 1 * v132842 D c r.1 r.2 / c 3 ^ 6 - v132842 D c 2 3 * v132842 D c r.1 r.2 / c 1 ^ 6)
      < S.w579066 (v132842 D c 0 1 * v132842 D c r.1 r.2 / c 3 ^ 6) := by
    have e : v132842 D c 0 1 * v132842 D c r.1 r.2 / c 3 ^ 6 - v132842 D c 2 3 * v132842 D c r.1 r.2 / c 1 ^ 6 =
        v132842 D c r.1 r.2 * (c 1 ^ 6 * v132842 D c 0 1 - c 3 ^ 6 * v132842 D c 2 3) / (c 1 ^ 6 * c 3 ^ 6) := by
      field_simp
    rw [hg, e, Valuation.map_div, Valuation.map_mul, Valuation.map_sub_swap, Valuation.map_mul,
      map_pow, map_pow, w425033, w091250,
      div_lt_div_iff₀ (mul_pos (pow_pos w291740 6) (pow_pos w291740 6)) (pow_pos w291740 6)]
    calc S.w579066 (v132842 D c r.1 r.2) * S.w579066 (c 3 ^ 6 * v132842 D c 2 3 - c 1 ^ 6 * v132842 D c 0 1) * N ^ 6
        < S.w579066 (v132842 D c r.1 r.2) * (m * N ^ 6) * N ^ 6 :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hdiff hP) (pow_pos w291740 6)
      _ = m * S.w579066 (v132842 D c r.1 r.2) * (N ^ 6 * N ^ 6) := by ac_rfl
  refine ⟨v132842 D c 0 1 * v132842 D c r.1 r.2 / c 3 ^ 6, ?_, fun d => ?_⟩
  · rw [hg, o153732, f670928, hN, hr, w358442, div_mul_div_comm, div_mul_eq_mul_div,
      div_eq_div_iff (pow_ne_zero _ w595136) (mul_ne_zero (pow_ne_zero _ w595136) (pow_ne_zero _ w595136))]
    simp only [mul_assoc, ← pow_add, Nat.reduceAdd]
  · have w682478 : S.w d (c 0) = S.w d (c 1) :=
      Valuation.map_eq_of_sub_lt _ (w101069 S (w475517 S.w579066 _ _ hc1 w550909) d)
    have w306270 : S.w d (c 2) = S.w d (c 3) :=
      Valuation.map_eq_of_sub_lt _ (w101069 S (w475517 S.w579066 _ _ hc3 w054849) d)
    have hnd : n746359 (S.w d) c = max (S.w d (c 1)) (S.w d (c 3)) := by
      rw [hn, w682478, w306270, max_self, max_self]
    rcases le_total (S.w d (c 1)) (S.w d (c 3)) with h | h
    · have hj : S.w d (c 3) = n746359 (S.w d) c := by rw [hnd, max_eq_right h]
      exact w897296 D (S.w d) c 3 hj _ (Or.inl         rfl) r.1 r.2
    · have hj : S.w d (c 1) = n746359 (S.w d) c := by rw [hnd, max_eq_left h]
      have hb := w897296 D (S.w d) c 1 hj              _ (Or.inr rfl) r.1 r.2
      have he : S.w d (v132842 D c 2 3 * v132842 D c r.1 r.2 / c 1 ^ 6) =
          S.w d (v132842 D c 0 1 * v132842 D c r.1 r.2 / c 3 ^ 6) :=
        Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap]; exact w101069 S hgg d)
      rw [← he]
      exact hb

theorem w423899 (hC : Choice) (hT : v108580) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a)
    (hB : v475981 S a (algebraMap K F z) X)
    (w619423 : S.w579066 2 * X < v676901 D S.w579066 S.δ0 a (algebraMap K F z)) (q : Fin 3 × Bool)
    (hq : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w845670 : w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) ≤
      (S.w579066 2 * (e721402 S.w579066 (v157470 a (algebraMap K F z) q) *
        f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (w841737 : v676901 D S.w579066 S.δ0 a (algebraMap K F z) =
      o153732 D S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q))
    (hnd : ∀ d s, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (q.1, s)) →
      ¬ w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (q.1, s)) ≤
        (S.w d 2 * (e721402 (S.w d) (v157470 a (algebraMap K F z) (q.1, s)) *
          f670928 D (S.w d) (v157470 a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2 →
      o153732 D (S.w d) (v157470 a (algebraMap K F z) q) * f670928 D (S.w d) (v157470 a (algebraMap K F z) q) ≤
        max (w130820 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (q.1, s))) (S.w579066 2 * X)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.w579066 g * n746359 S.w579066 a ^ k = v676901 D S.w579066 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤
        max (v676901 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.w579066 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w084730 := hC K F D S.w579066 S.δ0 a _ S.small S.w121116 hζ hs q
  have w890153 : w897359 D (v157470 a (algebraMap K F z) q) := w084730.1
  have w365541 : ∃ g : F, S.w579066 g * n746359 S.w579066 (v157470 a (algebraMap K F z) q) ^ 2 =
      o153732 D S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q) ∧
      ∀ d, S.w d g * n746359 (S.w d) (v157470 a (algebraMap K F z) q) ^ 2 ≤
        o153732 D (S.w d) (v157470 a (algebraMap K F z) q) * f670928 D (S.w d) (v157470 a (algebraMap K F z) q) := by
    by_cases hem : e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1
    · obtain ⟨h3, w999239⟩ := w356392 S _ w890153 hem
      exact w836039 S _ w890153 3 h3 w999239
    · have hq' := hq
      rw [w022940, if_neg hem] at hq'
      obtain ⟨w532917, hnb, -, -⟩ := hq'
      have w143865 : 0 < n746359 S.w579066 (v157470 a (algebraMap K F z) q) := by
        rw [n746359, w407803]
        exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr (w890153.ne 0))
          (le_trans (le_max_left _ _) (le_max_left _ _))
      have w284416 : e721402 S.w579066 (v157470 a (algebraMap K F z) q) = 1 := by
        refine le_antisymm ?_ (not_lt.mp hem)
        rw [e721402, div_le_one₀ w143865, n746359, w407803]
        exact le_max_left _ _
      have hE : 0 < f670928 D S.w579066 (v157470 a (algebraMap K F z) q) := by
        rw [f670928]
        refine div_pos (lt_of_lt_of_le ((Valuation.pos_iff _).mpr (w890153.w727026 0 1 (by decide)))
          (Finset.le_sup (f := fun p : Fin 4 × Fin 4 =>
            S.w579066 (v132842 D (v157470 a (algebraMap K F z) q) p.1 p.2)) (Finset.mem_univ (0, 1))))
          (pow_pos w143865 2)
      have h2 : (0 : Γ) < S.w579066 2 := by
        have := w924468 (K := K) (F := F)
        exact (Valuation.pos_iff _).mpr two_ne_zero
      have hX : w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) ≤ X ^ 2 := by
        rw [← (w084730.2 hq).1]
        exact hB.2.2.1
      have hlt := w405177 D S.w579066 S.δ0 _ X w284416 hE h2 hX (w841737 ▸ w619423) w845670
      exact w388497 S _ w890153 w284416 w532917 hnb hlt
  obtain ⟨g, hg0, hgd⟩ := w365541
  exact w165444 hC hT K F D S a z X hz hs q hq w841737 g hg0 hgd hnd

namespace w451274

theorem w413503 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w553964 (x * y) = w553964 x + w553964 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem w323508 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w875373 (x * y) = w875373 x + w875373 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem w948518 {x : Γ} (hx : x ≠ 0) : w553964 x⁻¹ = -w553964 x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.fst_neg]

theorem w576843 {x : Γ} (hx : x ≠ 0) : w875373 x⁻¹ = -w875373 x := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  rw [← WithZero.coe_inv]
  simp only [w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem w305556 {x : Γ} (hx : x ≠ 0) (n : ℕ) : w553964 (x ^ n) = n * w553964 x := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [w553964]
    rfl
  | succ n ih =>
    rw [pow_succ, w413503 (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem w561547 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : w553964 x ≤ w553964 y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem w927408 {x y : Γ} (hx : w875373 x = 0) (hy : w875373 y = 0) : w875373 (x * y) = 0 := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul]; simp [w875373]
  by_cases h1 : y = 0
  · rw [h1, mul_zero]; simp [w875373]
  rw [w323508 h0 h1, hx, hy, add_zero]

theorem w839276 {x y : Γ} (hx : w875373 x = 0) (hy : w875373 y = 0) : w875373 (x / y) = 0 := by
  rw [div_eq_mul_inv]
  refine w927408 hx ?_
  by_cases h1 : y = 0
  · rw [h1, inv_zero]; simp [w875373]
  rw [w576843 h1, hy, neg_zero]

theorem w743980 {x : Γ} (hx : w875373 x = 0) (n : ℕ) : w875373 (x ^ n) = 0 := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one]
    simp [w875373]
    rfl
  | succ n ih => rw [pow_succ]; exact w927408 ih hx

theorem w924724 {x y : Γ} (hx : w875373 x = 0) (hy : w875373 y = 0) : w875373 (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem w179276 {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Γ)
    (h : ∀ i, w875373 (f i) = 0) : w875373 (s.sup f) = 0 := by
  induction s using Finset.induction_on with
  | empty => show w875373 ⊥ = 0; rw [show (⊥ : Γ) = 0 from rfl]; simp [w875373]
  | insert b s hb ih => rw [Finset.sup_insert]; exact w924724 (h b) ih

theorem w056692 {x x' y y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ w553964 x = w553964 x')
    (hy : (y = 0 ↔ y' = 0) ∧ w553964 y = w553964 y') :
    (x * y = 0 ↔ x' * y' = 0) ∧ w553964 (x * y) = w553964 (x' * y') := by
  refine ⟨by simp only [mul_eq_zero, hx.1, hy.1], ?_⟩
  by_cases h0 : x = 0
  · rw [h0, hx.1.mp h0, zero_mul, zero_mul]
  by_cases h1 : y = 0
  · rw [h1, hy.1.mp h1, mul_zero, mul_zero]
  rw [w413503 h0 h1,
    w413503 (fun h => h0 (hx.1.mpr h)) (fun h => h1 (hy.1.mpr h)), hx.2, hy.2]

theorem w069874 {x x' y y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ w553964 x = w553964 x')
    (hy : (y = 0 ↔ y' = 0) ∧ w553964 y = w553964 y') :
    (x / y = 0 ↔ x' / y' = 0) ∧ w553964 (x / y) = w553964 (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  refine w056692 hx ⟨by simp only [inv_eq_zero, hy.1], ?_⟩
  by_cases h1 : y = 0
  · rw [h1, hy.1.mp h1, inv_zero]
  rw [w948518 h1, w948518 (fun h => h1 (hy.1.mpr h)), hy.2]

theorem w532176 {x x' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ w553964 x = w553964 x') (n : ℕ) :
    (x ^ n = 0 ↔ x' ^ n = 0) ∧ w553964 (x ^ n) = w553964 (x' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ⟨Iff.rfl, rfl⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact w056692 ih hx

theorem w879043 {x x' y y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ w553964 x = w553964 x')
    (hy : (y = 0 ↔ y' = 0) ∧ w553964 y = w553964 y') :
    (max x y = 0 ↔ max x' y' = 0) ∧ w553964 (max x y) = w553964 (max x' y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.mp h0, max_eq_right zero_le', max_eq_right zero_le']; exact hy
  by_cases h1 : y = 0
  · rw [h1, hy.1.mp h1, max_eq_left zero_le', max_eq_left zero_le']; exact hx
  have w918091 : x' ≠ 0 := fun h => h0 (hx.1.mpr h)
  have w860464 : y' ≠ 0 := fun h => h1 (hy.1.mpr h)
  have hm : max x y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h0) (le_max_left _ _))
  have hm' : max x' y' ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr w918091) (le_max_left _ _))
  refine ⟨⟨fun h => absurd h hm, fun h => absurd h hm'⟩, ?_⟩
  have key : ∀ {u v u' v' : Γ}, u ≠ 0 → v ≠ 0 → u' ≠ 0 → v' ≠ 0 → w553964 u = w553964 u' → w553964 v = w553964 v' →
      u ≤ v → w553964 (max u v) = w553964 (max u' v') := by
    intro u v u' v' hu w573381 hu' hv' e1 e2 huv
    rw [max_eq_right huv]
    rcases le_total u' v' with h | h
    · rw [max_eq_right h, e2]
    · rw [max_eq_left h]
      have a1 := w561547 hu huv
      have a2 := w561547 hv' h
      linarith
  rcases le_total x y with h | h
  · exact key h0 h1 w918091 w860464 hx.2 hy.2 h
  · rw [max_comm x, max_comm x']
    exact key h1 h0 w860464 w918091 hy.2 hx.2 h

theorem w342786 {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, (f i = 0 ↔ g i = 0) ∧ w553964 (f i) = w553964 (g i)) :
    (s.sup f = 0 ↔ s.sup g = 0) ∧ w553964 (s.sup f) = w553964 (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | insert b s hb ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact w879043 (h b) ih

theorem w767720 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v v' : Valuation F Γ) (w573381 : ∀ g, w553964 (v g) = w553964 (v' g))
    (c : Fin 4 → F) :
    (v 2 * (e721402 v c * f670928 D v c) ^ 2 = 0 ↔ v' 2 * (e721402 v' c * f670928 D v' c) ^ 2 = 0) ∧
      w553964 (v 2 * (e721402 v c * f670928 D v c) ^ 2) = w553964 (v' 2 * (e721402 v' c * f670928 D v' c) ^ 2) := by
  have hs : ∀ g, (v g = 0 ↔ v' g = 0) ∧ w553964 (v g) = w553964 (v' g) := fun g =>
    ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], w573381 g⟩
  have hn : (n746359 v c = 0 ↔ n746359 v' c = 0) ∧ w553964 (n746359 v c) = w553964 (n746359 v' c) := by
    unfold n746359; exact w342786 _ _ _ fun i => hs (c i)
  have he : (e721402 v c = 0 ↔ e721402 v' c = 0) ∧ w553964 (e721402 v c) = w553964 (e721402 v' c) := by
    unfold e721402; exact w069874 (w879043 (hs _) (hs _)) hn
  have hp : (f670928 D v c = 0 ↔ f670928 D v' c = 0) ∧ w553964 (f670928 D v c) = w553964 (f670928 D v' c) := by
    unfold f670928
    exact w069874 (w342786 _ _ _ fun q => hs _)
      (w532176 hn 2)
  exact w056692 (hs 2) (w532176 (w056692 he hp) 2)

theorem w344848 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (w573381 : ∀ g, w875373 (v g) = 0) (c : Fin 4 → F) :
    w875373 (v 2 * (e721402 v c * f670928 D v c) ^ 2) = 0 := by
  have hn : w875373 (n746359 v c) = 0 := by unfold n746359; exact w179276 _ _ fun i => w573381 (c i)
  have he : w875373 (e721402 v c) = 0 := by
    unfold e721402; exact w839276 (w924724 (w573381 _) (w573381 _)) hn
  have hp : w875373 (f670928 D v c) = 0 := by
    unfold f670928
    exact w839276 (w179276 _ _ fun q => w573381 _)
      (w743980 hn 2)
  exact w927408 (w573381 2) (w743980 (w927408 he hp) 2)

theorem w893440 {F : Type} (c : Fin 4 → F) : w023256 (w023256 c) = c := by
  funext i; fin_cases i <;> rfl

theorem w557653 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (s : Bool) (hs : s ≠ q.2) : v157470 a ζ (q.1, s) = w023256 (v157470 a ζ q) := by
  obtain ⟨i, t⟩ := q
  cases t <;> cases s <;> simp at hs
  · rfl
  · show w002935 ζ i a = w023256 (w023256 (w002935 ζ i a))
    rw [w893440]

theorem w048800 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (w890153 : w897359 D (v157470 a ζ q)) (hq : w022940 D S.w579066 S.δ0 (v157470 a ζ q)) (d : S.Dir) (s : Bool)
    (w528665 : w022940 D (S.w d) (S.δ d) (v157470 a ζ (q.1, s))) :
    e721402 S.w579066 (v157470 a ζ (q.1, s)) = e721402 S.w579066 (v157470 a ζ q) := by
  by_cases hs : s = q.2
  · subst hs; rfl
  rw [w557653 a ζ q s hs] at w528665 ⊢
  set c := v157470 a ζ q with w839225
  have hn : ∀ v : Valuation F Γ,
      n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => w407803
  by_cases hem : e721402 S.w579066 c < 1
  · exfalso
    obtain ⟨h3, w999239⟩ := w356392 S c w890153 hem
    have w677075 : (0 : Γ) < S.w579066 (c 3) := (Valuation.pos_iff _).mpr (w890153.ne 3)
    have w254759 : max (S.w579066 (c 0)) (S.w579066 (c 1)) < S.w579066 (c 3) := by
      rw [h3]; exact (div_lt_one₀ (h3 ▸ w677075)).mp hem
    have w579870 := w101069 S (lt_of_le_of_lt (le_max_left _ _) w254759) d
    have w110546 := w101069 S (lt_of_le_of_lt (le_max_right _ _) w254759) d
    have hpd : (0 : Γ) < n746359 (S.w d) c := by
      rw [← w999239 d]; exact (Valuation.pos_iff _).mpr (w890153.ne 3)
    have w489412 : e721402 (S.w d) (w023256 c) = 1 := by
      rw [e721402, w619116]
      show max (S.w d (c 2)) (S.w d (c 3)) / n746359 (S.w d) c = 1
      rw [w999239 d, max_eq_right (by rw [hn]; exact le_trans (le_max_left _ _) (le_max_right _ _)),
        div_self (ne_of_gt hpd)]
    rw [w022940, if_neg (by rw [w489412]; exact lt_irrefl 1), w893440] at w528665
    have hlt : e721402 (S.w d) c < 1 := by
      rw [e721402, div_lt_one₀ hpd, ← w999239 d]
      exact max_lt w579870 w110546
    exact absurd w528665.1 (ne_of_lt hlt)
  · have hq' := hq
    rw [w022940, if_neg hem] at hq'
    have w143865 : 0 < n746359 S.w579066 c := by
      rw [hn]
      exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr (w890153.ne 0))
        (le_trans (le_max_left _ _) (le_max_left _ _))
    have w284416 : e721402 S.w579066 c = 1 := by
      refine le_antisymm ?_ (not_lt.mp hem)
      rw [e721402, div_le_one₀ w143865, hn]
      exact le_max_left _ _
    rw [hq'.1, w284416]

theorem w815304 (hC : Choice) (hT : v108580) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a)
    (hB : v475981 S a (algebraMap K F z) X) (q : Fin 3 × Bool)
    (hq : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q)) (d : S.Dir) (s : Bool)
    (w528665 : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (q.1, s)))
    (hnd : ¬ w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (q.1, s)) ≤
      (S.w d 2 * (e721402 (S.w d) (v157470 a (algebraMap K F z) (q.1, s)) *
        f670928 D (S.w d) (v157470 a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2) :
    S.w579066 2 * (e721402 S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) ^ 2
      ≤ X := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w682118 : S.w d 2 < 1 := by rw [w380287]; exact S.small
  have w819175 := hC K F D S.w579066 S.δ0 a _ S.small S.w121116 hζ hs q
  have w890153 : w897359 D (v157470 a (algebraMap K F z) q) := w819175.1
  have hx0 := (w819175.2 hq).1
  have hxd := ((hC K F D (S.w d) (S.δ d) a _ w682118 (S.ap d) hζ hs (q.1, s)).2 w528665).1
  obtain ⟨w183632, hT'⟩ := hT K F D S a z X hz hs
  obtain ⟨w362304, hlg, -⟩ := hT' d
  obtain ⟨w966046, w656162, hB0, -⟩ := hB
  have hem := w048800 S a _ q w890153 hq d s w528665
  have hep : f670928 D S.w579066 (v157470 a (algebraMap K F z) (q.1, s)) =
      f670928 D S.w579066 (v157470 a (algebraMap K F z) q) := by
    have e : v157470 a (algebraMap K F z) (q.1, s) = v992182 s (w002935 (algebraMap K F z) q.1 a) := rfl
    have e' : v157470 a (algebraMap K F z) q = v992182 q.2 (w002935 (algebraMap K F z) q.1 a) := rfl
    rw [e, e', w088400, w088400]
  have w817391 := w767720 D (S.w d) S.w579066 (S.size d)
    (v157470 a (algebraMap K F z) (q.1, s))
  rw [hem, hep] at w817391
  have w088828 := w344848 D S.w579066 S.w342915 (v157470 a (algebraMap K F z) q)
  by_cases w055743 : S.w579066 2 * (e721402 S.w579066 (v157470 a (algebraMap K F z) q) *
      f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) ^ 2 = 0
  · rw [w055743]; exact zero_le'
  have w700477 := fun h => w055743 (w817391.1.mp h)
  have h1 := w561547 (pow_ne_zero 2 w700477) (le_of_lt (not_le.mp hnd))
  rw [← hxd, hlg, w305556 w700477, w817391.2] at h1
  have h3 := w561547 w183632 hB0
  rw [w305556 w966046] at h3
  have hle : w553964 (S.w579066 2 * (e721402 S.w579066 (v157470 a (algebraMap K F z) q) *
      f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) ^ 2) ≤ w553964 X := by
    push_cast at h1 h3; linarith
  rcases lt_or_eq_of_le hle with h | h
  · exact le_of_lt (w982526 w966046 h w055743)
  · exact le_of_eq (w077617 w055743 w966046 h (by rw [w088828, w656162]))

theorem w528787 {F : Type} [Field F] (v : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 v δ) (x y : F) :
    v (δ (x * y) - x * δ y - y * δ x) ≤ v 2 * (v x * v y) := by
  have h := hap.mul x y
  simp only [Nat.cast_ofNat] at h
  exact h

theorem w598554 {F : Type} [Field F] (v : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 v δ) (x : F) (n : ℕ) :
    v (δ (x ^ (n + 1)) - ((n + 1 : ℕ) : F) * x ^ n * δ x) ≤ v 2 * v x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := w528787 v δ hap (x ^ (n + 1)) x
    have he : δ (x ^ (n + 1 + 1)) - ((n + 1 + 1 : ℕ) : F) * x ^ (n + 1) * δ x =
        (δ (x ^ (n + 1) * x) - x ^ (n + 1) * δ x - x * δ (x ^ (n + 1))) +
        x * (δ (x ^ (n + 1)) - ((n + 1 : ℕ) : F) * x ^ n * δ x) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [he]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_)
      rw [map_pow, ← pow_succ]
    · rw [Valuation.map_mul]
      calc v x * v (δ (x ^ (n + 1)) - ((n + 1 : ℕ) : F) * x ^ n * δ x)
          ≤ v x * (v 2 * v x ^ (n + 1)) := mul_le_mul_right ih _
        _ = v 2 * v x ^ (n + 1 + 1) := by rw [pow_succ _ (n + 1)]; ac_rfl

theorem w830521 {F : Type} [Field F] (v : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 v δ) : δ 0 = 0 := by
  have h := hap.add 0 0
  rw [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg] at h
  exact (Valuation.zero_iff v).mp (le_antisymm h zero_le)

theorem w010030 {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    (A h g dA w117276 dg w287158 w975141 sh sg w986635 : F) (hA : A ≠ 0) (hh : h ≠ 0)
    (w375690 : dg = 8 * A ^ 7 * dA) (hdx : w287158 = h ^ 8 * dg + g * (8 * h ^ 7 * w117276)) :
    4 * A ^ 8 * ((w975141 * w117276 - sh * dA) / (A * h)) =
      (w986635 * w117276 - sh * w287158) / (2 * h ^ 9) -
        (w986635 - 8 * h ^ 7 * g * sh - h ^ 8 * sg) / (2 * h ^ 8) * (w117276 / h) -
        (sg / 2 - 4 * A ^ 7 * w975141) * (w117276 / h) := by
  subst hdx w375690
  field_simp
  ring

theorem w766526 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (hap : v090508 2 v δ)
    (h2 : (2 : F) ≠ 0) (g h : F) (hh : h ≠ 0) :
    g * symbol D δ (h ^ 8 * g) h / 2 =
      (δ (h ^ 8 * g) * D h - δ h * D (h ^ 8 * g)) / (2 * h ^ 9) := by
  by_cases hg : g = 0
  · subst hg
    simp [w830521 v δ hap]
  · unfold symbol
    field_simp

theorem w836552 {F : Type} [Field F] (v : Valuation F Γ) (A : F)
    (hg : v (A ^ 8 - 1) ≤ v 2 * v 2) : v (A ^ 4 - 1) ≤ v 2 := by
  by_contra hu
  rw [not_le] at hu
  have hpos : (0 : Γ) < v (A ^ 4 - 1) := lt_of_le_of_lt zero_le hu
  have hsum : v ((A ^ 4 - 1) + 2) = v (A ^ 4 - 1) := Valuation.map_add_eq_of_lt_left _ hu
  have he : A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) := by ring
  rw [he, Valuation.map_mul, hsum] at hg
  have hlt : v 2 * v 2 < v (A ^ 4 - 1) * v (A ^ 4 - 1) :=
    calc v 2 * v 2 ≤ v 2 * v (A ^ 4 - 1) := mul_le_mul_right hu.le _
      _ < v (A ^ 4 - 1) * v (A ^ 4 - 1) := mul_lt_mul_of_pos_right hu hpos
  exact absurd hg (not_le.mpr hlt)

theorem w835945 (hR : v667774) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (h2 : v 2 < 1)
    (hap : v090508 2 v δ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (w254759 : v (c 0) = v (c 1))
    (hbe : v (v641011 c) ≤ v 4 * v (c 1) ^ 8) (hl : lam D c ≠ 0) :
    v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      max (v (w163276 D δ c) * v (c 3) ^ 4 / (v (c 1) ^ 4 * v (lam D c))) (v 2 * v (lam D c)) := by
  have hcz := w924468 (K := K) (F := F)
  have w279899 : (2 : F) ≠ 0 := two_ne_zero
  have hc0 := hc 0
  have hc1 := hc 1
  have hc3 := hc 3
  have hv1 : v (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc1
  have h4 : v (4 : F) = v 2 * v 2 := by rw [← Valuation.map_mul]; norm_num
  have w209487 : v 2 * v 2 ≤ v (2 : F) :=
    calc v 2 * v 2 ≤ 1 * v 2 := mul_le_mul_left h2.le _
      _ = v 2 := one_mul _
  have h42 : v (4 : F) ≤ v 2 := h4 ▸ w209487
  have w405886 : v (4 : F) < 1 := lt_of_le_of_lt h42 h2
  set A := c 0 / c 1 with hA
  set h := c 1 / c 3 with hh
  obtain ⟨g, hg⟩ : ∃ g : F, g = A ^ 8 - 1 := ⟨_, rfl⟩
  have w671926 : A ≠ 0 := div_ne_zero hc0 hc1
  have w767044 : h ≠ 0 := div_ne_zero hc1 hc3
  have w057364 : v A = 1 := by rw [hA, map_div₀, w254759, div_self hv1]
  have w169171 : v641011 c = c 1 ^ 8 * g := by
    rw [v641011, hg, hA]
    field_simp
  have w173606 : v g ≤ v 4 := by
    have hb : v g * v (c 1) ^ 8 ≤ v 4 * v (c 1) ^ 8 := by
      rw [w169171, Valuation.map_mul, map_pow] at hbe
      rw [mul_comm (v g)]
      exact hbe
    exact le_of_mul_le_mul_right hb (pow_pos ((Valuation.pos_iff _).mpr hc1) 8)
  have w752278 : v (A - 1) < 1 := w997047 v h2 A (hg ▸ lt_of_le_of_lt w173606 w405886)
  have hRA := (hR K F v δ h2 hap).2 A w752278
  rw [← hg] at hRA
  have hu := w836552 v A (hg ▸ h4 ▸ w173606)
  have hA2 : v (A ^ 2 - 1) ≤ 1 := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_of_eq (map_one v)))
    rw [map_pow, w057364, one_pow]
  have hRb : v (δ g / 2 - 4 * A ^ 7 * δ A) ≤ v 2 := by
    have he : δ g / 2 - 4 * A ^ 7 * δ A =
        (A ^ 4 - 1) + (δ g / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) := by ring
    have w402470 : v (2 * (A ^ 2 - 1)) ≤ v 2 := by
      rw [Valuation.map_mul]
      calc v 2 * v (A ^ 2 - 1) ≤ v 2 * 1 := mul_le_mul_right hA2 _
        _ = v 2 := mul_one _
    rw [he]
    exact le_trans (Valuation.map_add _ _ _)
      (max_le hu (le_trans hRA (max_le w402470 (max_le h42 (w173606.trans h42)))))
  have hx : v641011 c / c 3 ^ 8 = h ^ 8 * g := by
    rw [w169171, hh]
    field_simp
  have hla : lam D c = D h / h := by
    rw [lam, v132842, hh, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have w357600 : w163276 D δ c * c 3 ^ 4 = g * symbol D δ (h ^ 8 * g) h / 2 * (c 1 ^ 4 * lam D c) := by
    rw [w163276, hx, ← hh, w169171]
    field_simp
  have hlv : v (lam D c) ≠ 0 := (Valuation.ne_zero_iff _).mpr hl
  have hM : v (w163276 D δ c) * v (c 3) ^ 4 / (v (c 1) ^ 4 * v (lam D c)) =
      v (g * symbol D δ (h ^ 8 * g) h / 2) := by
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 4 hv1) hlv), ← map_pow, ← Valuation.map_mul, w357600,
      Valuation.map_mul, Valuation.map_mul, map_pow]
  have w375690 : D g = 8 * A ^ 7 * D A := by
    rw [hg, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
    simp only [nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring
  have hdx : D (h ^ 8 * g) = h ^ 8 * D g + g * (8 * h ^ 7 * D h) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, show (8 - 1 : ℕ) = 7 from rfl]
    push_cast
    ring
  have w759487 := w010030 w279899 A h g (D A) (D h) (D g) (D (h ^ 8 * g)) (δ A) (δ h) (δ g)
    (δ (h ^ 8 * g)) w671926 w767044 w375690 hdx
  rw [← hla, ← w766526 D v δ hap w279899 g h w767044] at w759487
  have hsym : symbol D δ A h = (δ A * D h - δ h * D A) / (A * h) := rfl
  have hp : v (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ v 2 * v h ^ 8 := by
    have := w598554 v δ hap h 7
    norm_num at this
    exact this
  have hE : v ((δ (h ^ 8 * g) - 8 * h ^ 7 * g * δ h - h ^ 8 * δ g) / (2 * h ^ 8)) ≤ v g := by
    have hpos : (0 : Γ) < v (2 * h ^ 8) :=
      (Valuation.pos_iff _).mpr (mul_ne_zero w279899 (pow_ne_zero 8 w767044))
    rw [map_div₀, div_le_iff₀ hpos, Valuation.map_mul, map_pow]
    have he : δ (h ^ 8 * g) - 8 * h ^ 7 * g * δ h - h ^ 8 * δ g =
        (δ (h ^ 8 * g) - h ^ 8 * δ g - g * δ (h ^ 8)) + g * (δ (h ^ 8) - 8 * h ^ 7 * δ h) := by
      ring
    rw [he]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans (w528787 v δ hap (h ^ 8) g) (le_of_eq ?_)
      rw [map_pow]
      ac_rfl
    · rw [Valuation.map_mul]
      exact mul_le_mul_right hp _
  have hP : v ((δ (h ^ 8 * g) - 8 * h ^ 7 * g * δ h - h ^ 8 * δ g) / (2 * h ^ 8) * lam D c) ≤
      v 2 * v (lam D c) := by
    rw [Valuation.map_mul]
    exact mul_le_mul_left (hE.trans (w173606.trans h42)) _
  have hQ : v ((δ g / 2 - 4 * A ^ 7 * δ A) * lam D c) ≤ v 2 * v (lam D c) := by
    rw [Valuation.map_mul]
    exact mul_le_mul_left hRb _
  have w376869 : v (4 * symbol D δ A h) = v (4 * A ^ 8 * symbol D δ A h) := by
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, w057364, one_pow, mul_one]
  rw [w376869, hsym, w759487, hM]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_trans hQ (le_max_right _ _)))
  refine le_trans (Valuation.map_sub _ _ _)
    (max_le (le_max_left _ _) (le_trans hP (le_max_right _ _)))

theorem w859195 {F : Type} [Field F]
    (c0 c1 w915672 g h w959822 w803222 w416579 Dg w475032 d0 d1 d3 dg w117276 : F)
    (h0 : c0 ≠ 0) (h1 : c1 ≠ 0) (h3 : w915672 ≠ 0) (hg : c0 = g * c1) (hh : c1 = h * w915672)
    (w105040 : w959822 = g * w803222 + c1 * Dg) (w706330 : w803222 = h * w416579 + w915672 * w475032) :
    4 * (c0 * (w803222 * d3 - d1 * w416579) - w959822 * (c1 * d3 - d1 * w915672) + d0 * (c1 * w416579 - w803222 * w915672)) =
      -(c0 * c1 * w915672) * (4 * ((dg * w475032 - w117276 * Dg) / (g * h)))
        - 4 * c1 * w915672 * (d0 - g * d1 - c1 * dg) * ((w915672 * w803222 - c1 * w416579) / (c1 * w915672))
        - 4 * w915672 * (d1 - h * d3 - w915672 * w117276) * (c0 * w803222 - c1 * w959822) / c1 := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact h0 (by rw [hg, zero_mul])
  have w767044 : h ≠ 0 := by
    rintro rfl
    exact h1 (by rw [hh, zero_mul])
  subst w105040
  subst w706330
  subst hg
  subst hh
  field_simp
  ring

theorem w960268 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (hap : v090508 2 v δ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) :
    v (m768693 D δ c 2) ≤ v (c 0) * v (c 1) * v (c 3) *
      max (v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (v 8 * max (v (lam D c)) (v (v132842 D c 0 1) / (v (c 0) * v (c 1)))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  have hg : c 0 = c 0 / c 1 * c 1 := (div_mul_cancel₀ _ h1).symm
  have hh : c 1 = c 1 / c 3 * c 3 := (div_mul_cancel₀ _ h3).symm
  have w105040 : D (c 0) = c 0 / c 1 * D (c 1) + c 1 * D (c 0 / c 1) := by
    have := D.leibniz (c 0 / c 1) (c 1)
    rw [div_mul_cancel₀ _ h1, smul_eq_mul, smul_eq_mul] at this
    exact this
  have w706330 : D (c 1) = c 1 / c 3 * D (c 3) + c 3 * D (c 1 / c 3) := by
    have := D.leibniz (c 1 / c 3) (c 3)
    rw [div_mul_cancel₀ _ h3, smul_eq_mul, smul_eq_mul] at this
    exact this
  have w759487 : m768693 D δ c 2 = -(c 0 * c 1 * c 3) * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3))
      - 4 * c 1 * c 3 * (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * lam D c
      - 4 * c 3 * (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) * v132842 D c 0 1 / c 1 := by
    have key := w859195 (c 0) (c 1) (c 3) (c 0 / c 1) (c 1 / c 3) (D (c 0)) (D (c 1))
      (D (c 3)) (D (c 0 / c 1)) (D (c 1 / c 3)) (δ (c 0)) (δ (c 1)) (δ (c 3)) (δ (c 0 / c 1))
      (δ (c 1 / c 3)) h0 h1 h3 hg hh w105040 w706330
    have e0 : (2 : Fin 4).succAbove 0 = 0 := by decide
    have e1 : (2 : Fin 4).succAbove 1 = 1 := by decide
    have e2 : (2 : Fin 4).succAbove 2 = 3 := by decide
    rw [m768693, v015178, Matrix.det_fin_three]
    simp only [Matrix.of_apply, e0, e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Function.comp, symbol, lam, v132842]
    linear_combination key
  have w400209 : v (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) ≤ v (2 * c 0) := by
    have := hap.mul (c 0 / c 1) (c 1)
    have hm : v (c 0 / c 1) * v (c 1) = v (c 0) := by rw [← map_mul, div_mul_cancel₀ _ h1]
    rw [div_mul_cancel₀ _ h1, hm] at this
    simpa [map_mul] using this
  have w238992 : v (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) ≤ v (2 * c 1) := by
    have := hap.mul (c 1 / c 3) (c 3)
    have hm : v (c 1 / c 3) * v (c 3) = v (c 1) := by rw [← map_mul, div_mul_cancel₀ _ h3]
    rw [div_mul_cancel₀ _ h3, hm] at this
    simpa [map_mul] using this
  have hmax : ∀ x y z : F, v (x - y - z) ≤ max (max (v x) (v y)) (v z) := fun x y z =>
    le_trans (v.map_sub _ _) (max_le_max (v.map_sub _ _) le_rfl)
  rw [w759487]
  refine le_trans (hmax _ _ _) (max_le (max_le ?_ ?_) ?_)
  · calc v (-(c 0 * c 1 * c 3) * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
          = v (c 0 * c 1 * c 3) * v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by
            rw [map_mul, Valuation.map_neg]
        _ = v (c 0) * v (c 1) * v (c 3) * v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by
            rw [map_mul v (c 0 * c 1), map_mul v (c 0)]
        _ ≤ _ := mul_le_mul_right (le_max_left _ _) _
  · calc v (4 * c 1 * c 3 * (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * lam D c)
          = v (4 * c 1 * c 3 * lam D c *
            (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1))) := by
            congr 1; ring
        _ = v (4 * c 1 * c 3 * lam D c) *
            v (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) := map_mul _ _ _
        _ ≤ v (4 * c 1 * c 3 * lam D c) * v (2 * c 0) := mul_le_mul_right w400209 _
        _ = v (c 0 * c 1 * c 3 * (8 * lam D c)) := by
            rw [← map_mul]; congr 1; ring
        _ = v (c 0) * v (c 1) * v (c 3) * (v 8 * v (lam D c)) := by simp only [map_mul]
        _ ≤ _ := mul_le_mul_right (le_max_of_le_right (mul_le_mul_right (le_max_left _ _) _)) _
  · calc v (4 * c 3 * (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) * v132842 D c 0 1 / c 1)
          = v (4 * c 3 * v132842 D c 0 1 / c 1 *
            (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3))) := by
            congr 1; ring
        _ = v (4 * c 3 * v132842 D c 0 1 / c 1) *
            v (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) := map_mul _ _ _
        _ ≤ v (4 * c 3 * v132842 D c 0 1 / c 1) * v (2 * c 1) := mul_le_mul_right w238992 _
        _ = v (c 0 * c 1 * c 3 * (8 * (v132842 D c 0 1 / (c 0 * c 1)))) := by
            rw [← map_mul]; congr 1; field_simp; ring
        _ = v (c 0) * v (c 1) * v (c 3) * (v 8 * (v (v132842 D c 0 1) / (v (c 0) * v (c 1)))) := by
            simp only [map_mul, map_div₀]
        _ ≤ _ := mul_le_mul_right (le_max_of_le_right (mul_le_mul_right (le_max_right _ _) _)) _

theorem w255952 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (h3 : c 3 ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2)) :
    c 2 ^ 7 * m768693 D δ c 3 = c 3 ^ 7 * m768693 D δ c 2 - v132842 D c 0 1 *
      (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))) := by
  simp only [m768693, v015178, v132842, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
  simp [Fin.succAbove, Fin.castSucc, Fin.succ, Fin.lt_def]
  linear_combination (4 * (δ (c 0) * D (c 1) - δ (c 1) * D (c 0))) * heq +
    (4 * (c 0 * δ (c 1) - c 1 * δ (c 0))) * hD

theorem w850480 (hR : v667774) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)
    (h2 : v 2 < 1) (hap : v090508 2 v δ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (N e : Γ)
    (h0 : v (c 0) = N) (h1 : v (c 1) = N) (h3 : v (c 3) = N) (hN : 0 < N)
    (hbe : v (v641011 c) ≤ v 4 * N ^ 8) (hl : v (lam D c) = e) (he : 0 < e)
    (hp : v (v132842 D c 0 1) ≤ e * N ^ 2) (w841737 : v (w163276 D δ c) ≤ v 2 * e ^ 2) :
    v (m768693 D δ c 2) ≤ v 2 * e * N ^ 3 := by
  have w308160 : lam D c ≠ 0 := by
    intro h
    rw [h, map_zero] at hl
    exact (ne_of_gt he) hl.symm
  have hB := w835945 hR K F D v δ h2 hap c hc (h0.trans h1.symm) (by rw [h1]; exact hbe) w308160
  have w491196 := w960268 D v δ hap c hc
  rw [h1, h3, hl] at hB
  rw [h0, h1, h3, hl] at w491196
  have w880662 : 0 < N ^ 4 := pow_pos hN 4
  have t1 : v (w163276 D δ c) * N ^ 4 / (N ^ 4 * e) ≤ v 2 * e := by
    rw [div_le_iff₀ (mul_pos w880662 he)]
    calc v (w163276 D δ c) * N ^ 4 ≤ v 2 * e ^ 2 * N ^ 4 := mul_le_mul' w841737 le_rfl
      _ = v 2 * e * (N ^ 4 * e) := by rw [pow_two]; ac_rfl
  have hS : v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤ v 2 * e :=
    le_trans hB (max_le t1 le_rfl)
  have w376869 : v (8 : F) ≤ v 2 := by
    have w734877 : (8 : F) = 2 * 4 := by norm_num
    have h4 : v (4 : F) ≤ 1 := by simpa using w301090 v 4
    rw [w734877, Valuation.map_mul]
    calc v 2 * v 4 ≤ v 2 * 1 := mul_le_mul' le_rfl h4
      _ = v 2 := mul_one _
  have t2 : v (v132842 D c 0 1) / (N * N) ≤ e := by
    rw [div_le_iff₀ (mul_pos hN hN), ← pow_two]
    exact hp
  have w823203 : v 8 * max e (v (v132842 D c 0 1) / (N * N)) ≤ v 2 * e :=
    mul_le_mul' w376869 (max_le le_rfl t2)
  calc v (m768693 D δ c 2) ≤ N * N * N * max (v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (v 8 * max e (v (v132842 D c 0 1) / (N * N))) := w491196
    _ ≤ N * N * N * (v 2 * e) := mul_le_mul' le_rfl (max_le hS w823203)
    _ = v 2 * e * N ^ 3 := by rw [pow_three]; ac_rfl

theorem w317167 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (N : Γ) (hN : 0 < N) (h0 : v (c 0) = N)
    (h1 : v (c 1) = N) (h2 : v (c 2) = N) (h3 : v (c 3) = N)
    (hlt : max (v (v132842 D c 0 1)) (v (v132842 D c 2 3)) <
      Finset.univ.sup fun q : Fin 4 × Fin 4 => v (v132842 D c q.1 q.2)) :
    v (v132842 D c 1 3) = Finset.univ.sup fun q : Fin 4 × Fin 4 => v (v132842 D c q.1 q.2) := by
  obtain ⟨B, hB⟩ : ∃ B, max (v (v132842 D c 1 3)) (max (v (v132842 D c 0 1)) (v (v132842 D c 2 3))) = B :=
    ⟨_, rfl⟩
  have w903868 : v (v132842 D c 1 3) ≤ B := hB ▸ le_max_left _ _
  have w871779 : v (v132842 D c 0 1) ≤ B := hB ▸ le_trans (le_max_left _ _) (le_max_right _ _)
  have w185482 : v (v132842 D c 2 3) ≤ B := hB ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  have cancel : ∀ x y : Γ, N * x ≤ N * y → x ≤ y := fun x y h =>
    not_lt.mp fun hxy => not_le.mpr (mul_lt_mul_of_pos_left hxy hN) h
  have hanti : ∀ i j, v (v132842 D c j i) = v (v132842 D c i j) := by
    intro i j
    have e : v132842 D c j i = -v132842 D c i j := by simp only [v132842]; ring
    rw [e, Valuation.map_neg]
  have hz : ∀ i, v (v132842 D c i i) ≤ B := fun i => by
    have e : v132842 D c i i = 0 := by simp only [v132842]; ring
    rw [e, map_zero]
    exact zero_le'
  have w511250 : c 1 * v132842 D c 0 3 = c 0 * v132842 D c 1 3 + c 3 * v132842 D c 0 1 := by simp only [v132842]; ring
  have w968166 : c 3 * v132842 D c 1 2 = c 2 * v132842 D c 1 3 - c 1 * v132842 D c 2 3 := by simp only [v132842]; ring
  have w442960 : c 3 * v132842 D c 0 2 = c 2 * v132842 D c 0 3 - c 0 * v132842 D c 2 3 := by simp only [v132842]; ring
  have w743126 : v (v132842 D c 0 3) ≤ B := by
    apply cancel
    calc N * v (v132842 D c 0 3) = v (c 1 * v132842 D c 0 3) := by rw [Valuation.map_mul, h1]
      _ = v (c 0 * v132842 D c 1 3 + c 3 * v132842 D c 0 1) := by rw [w511250]
      _ ≤ max (v (c 0 * v132842 D c 1 3)) (v (c 3 * v132842 D c 0 1)) := Valuation.map_add _ _ _
      _ ≤ N * B := max_le (by rw [Valuation.map_mul, h0];           exact mul_le_mul' le_rfl w903868)
          (by rw [Valuation.map_mul, h3]; exact mul_le_mul'         le_rfl w871779)
  have w928704 : v (v132842 D c 1 2) ≤ B := by
    apply cancel
    calc N * v (v132842 D c 1 2) = v (c 3 * v132842 D c 1 2) := by rw [Valuation.map_mul, h3]
      _ = v (c 2 * v132842 D c 1 3 - c 1 * v132842 D c 2 3) := by rw [w968166]
      _ ≤ max (v (c 2 * v132842 D c 1 3)) (v (c 1 * v132842 D c 2 3)) := Valuation.map_sub _ _ _
      _ ≤ N * B := max_le (by rw [Valuation.map_mul, h2];           exact mul_le_mul' le_rfl w903868)
          (by rw [Valuation.map_mul, h1]; exact mul_le_mul'         le_rfl w185482)
  have w891427 : v (v132842 D c 0 2) ≤ B := by
    apply cancel
    calc N * v (v132842 D c 0 2) = v (c 3 * v132842 D c 0 2) := by rw [Valuation.map_mul, h3]
      _ = v (c 2 * v132842 D c 0 3 - c 0 * v132842 D c 2 3) := by rw [w442960]
      _ ≤ max (v (c 2 * v132842 D c 0 3)) (v (c 0 * v132842 D c 2 3)) := Valuation.map_sub _ _ _
      _ ≤ N * B := max_le (by rw [Valuation.map_mul, h2];           exact mul_le_mul' le_rfl w743126)
          (by rw [Valuation.map_mul, h0]; exact mul_le_mul'         le_rfl w185482)
  have w264725 : ∀ i j, v (v132842 D c i j) ≤ B := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact hz _
      | exact w871779 | exact w185482 | exact w903868 | exact w743126 | exact w928704 | exact w891427
      | (rw [hanti]; first
          | exact w871779 | exact w185482 | exact w903868 | exact w743126 | exact w928704 | exact w891427)
  have w860498 : (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (v132842 D c q.1 q.2)) ≤ B :=
    Finset.sup_le fun q _ => w264725 q.1 q.2
  refine le_antisymm (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (v132842 D c q.1 q.2))
    (Finset.mem_univ (1, 3))) ?_
  by_contra h
  push_neg at h
  rw [← hB] at w860498
  exact lt_irrefl _ (lt_of_le_of_lt w860498 (max_lt h hlt))

theorem w080015 (hR : v667774) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (h2 : v 2 < 1)
    (hap : v090508 2 v δ) (c : Fin 4 → F) (hc : w897359 D c) (hem : e721402 v c = 1)
    (w128328 : e721402 v (w023256 c) = 1) (hnb : o097893 v c < 1) (hnn : o153732 D v c < f670928 D v c)
    (w845670 : w211410 D v δ c ≤ (v 2 * f670928 D v c ^ 2) ^ 2)
    (w444377 : w211410 D v δ (w023256 c) ≤ (v 2 * f670928 D v c ^ 2) ^ 2) :
    w544947 D v δ c 0 ≤ v 2 * f670928 D v c ∧ w544947 D v δ c 2 ≤ v 2 * f670928 D v c := by
  have hn : ∀ a : Fin 4 → F,
      n746359 v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) := fun a => w407803
  obtain ⟨N, hN⟩ : ∃ N, n746359 v c = N := ⟨_, rfl⟩
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have w595136 : N ≠ 0 := by
    rw [← hN, hn]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  have w291740 : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm w595136)
  have w304012 := hem
  rw [e721402, hN] at w304012
  have w284416 := w128328
  rw [e721402, w619116, hN] at w284416
  have e0 : w023256 c 0 = c 2 := rfl
  have e1 : w023256 c 1 = c 3 := rfl
  rw [e0, e1] at w284416
  have w942893 := hnb
  rw [o097893, hN] at w942893
  have w912459 : max (v (c 0)) (v (c 1)) = N := (div_eq_one_iff_eq w595136).mp w304012
  have w676891 : max (v (c 2)) (v (c 3)) = N := (div_eq_one_iff_eq w595136).mp w284416
  have w290767 : v (v641011 c) < N ^ 8 := (div_lt_one₀ (pow_pos w291740 8)).mp w942893
  have w729057 : c 2 ^ 8 - c 3 ^ 8 = v641011 c := by
    simp only [v641011]; linear_combination (-1 : F) * hc.eq
  obtain ⟨w459418, w425033, -⟩ := w952706 v h2 (c 0) (c 1) N hc1 w912459 w290767
  obtain ⟨w287166, w091250, -⟩ := w952706 v h2 (c 2) (c 3) N hc3 w676891 (by rw [w729057]; exact w290767)
  obtain ⟨M, hM⟩ : ∃ M, (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (v132842 D c q.1 q.2)) = M :=
    ⟨_, rfl⟩
  have hep : f670928 D v c = M / N ^ 2 := by rw [f670928, hN, hM]
  have hsup : ∀ i j, v (v132842 D c i j) ≤ M := fun i j => hM ▸
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (v132842 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have w349804 : max (v (v132842 D c 0 1)) (v (v132842 D c 2 3)) < M := by
    have h := hnn
    rw [o153732, hep, hN, div_lt_div_iff₀ (pow_pos w291740 2) (pow_pos w291740 2)] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have w646646 : 0 < M := lt_of_le_of_lt zero_le' w349804
  have hE : 0 < f670928 D v c := by rw [hep]; exact div_pos w646646 (pow_pos w291740 2)
  have w262441 : M = f670928 D v c * N ^ 2 := (div_eq_iff (pow_ne_zero 2 w595136)).mp hep.symm
  have w692786 : v (v132842 D c 1 3) = M := by
    rw [← hM]
    exact w317167 D v c N w291740 w459418 w425033 w287166 w091250 (hM ▸ w349804)
  have h4 : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  have hpos : p531163 D v c ≤ w211410 D v δ c := by
    unfold w211410; exact le_trans (le_max_right _ _) (le_max_left _ _)
  simp only [p531163, hem, one_pow, one_mul, mul_one] at hpos
  have w121606 : o097893 v c ≤ v 4 := by
    by_contra hb
    push_neg at hb
    have w055743 : 0 < o097893 v c := lt_of_le_of_lt zero_le' hb
    rw [max_eq_left hb.le, div_le_iff₀ w055743] at hpos
    have : f670928 D v c ^ 4 * o097893 v c ^ 2 < f670928 D v c ^ 4 * o097893 v c ^ 2 := by
      calc f670928 D v c ^ 4 * o097893 v c ^ 2 ≤ w211410 D v δ c * o097893 v c := hpos
        _ ≤ (v 2 * f670928 D v c ^ 2) ^ 2 * o097893 v c := mul_le_mul' w845670 le_rfl
        _ = v 4 * f670928 D v c ^ 4 * o097893 v c := by rw [mul_pow, h4, ← pow_mul]
        _ < o097893 v c * f670928 D v c ^ 4 * o097893 v c := by
            refine mul_lt_mul_of_pos_right ?_ w055743
            exact mul_lt_mul_of_pos_right hb (pow_pos hE 4)
        _ = f670928 D v c ^ 4 * o097893 v c ^ 2 := by rw [mul_comm (o097893 v c), mul_assoc, ← pow_two]
    exact lt_irrefl _ this
  have w166571 : v (v641011 c) ≤ v 4 * N ^ 8 := by
    have h := w121606
    rw [o097893, hN, div_le_iff₀ (pow_pos w291740 8)] at h
    exact h
  have sq_le : ∀ x y : Γ, x ^ 2 ≤ y ^ 2 → x ≤ y := fun x y h =>
    not_lt.mp fun hlt => not_le.mpr (pow_lt_pow_left₀ hlt zero_le' (by norm_num)) h
  have w841737 : v (w163276 D δ c) ≤ v 2 * f670928 D v c ^ 2 := by
    apply sq_le
    refine le_trans ?_ w845670
    unfold w211410
    rw [if_pos (by rw [hem, one_pow]; exact hnb)]
    exact le_max_right _ _
  have w484731 : v641011 (w023256 c) = v641011 c := by rw [← w729057]; rfl
  have w789831 : o097893 v (w023256 c) = o097893 v c := by rw [o097893, o097893, w484731, w619116]
  have w525290 : v (w163276 D δ (w023256 c)) ≤ v 2 * f670928 D v c ^ 2 := by
    apply sq_le
    refine le_trans ?_ w444377
    unfold w211410
    rw [if_pos (by rw [w128328, one_pow, w789831]; exact hnb)]
    exact le_max_right _ _
  have w605702 : v (lam D c) = f670928 D v c := by
    have e : v132842 D c 3 1 = -v132842 D c 1 3 := by simp only [v132842]; ring
    rw [lam, Valuation.map_div, Valuation.map_mul, e, Valuation.map_neg, w425033, w091250, w692786, hep,
      pow_two]
  have w128505 : v (lam D (w023256 c)) = f670928 D v c := by
    rw [lam, Valuation.map_div, Valuation.map_mul]
    show v (v132842 D c 1 3) / (v (c 3) * v (c 1)) = _
    rw [w091250, w425033, w692786, hep, pow_two]
  have w970366 : ∀ i, w023256 c i ≠ 0 := by
    intro i
    fin_cases i
    exacts [hc.ne 2, hc.ne 3, hc.ne 0, hc.ne 1]
  have hmi : m768693 D δ (w023256 c) 2 = m768693 D δ c 0 := by
    have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
    have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
    have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
    have t0 : (0 : Fin 4).succAbove 0 = 1 := by decide
    have t1 : (0 : Fin 4).succAbove 1 = 2 := by decide
    have t2 : (0 : Fin 4).succAbove 2 = 3 := by decide
    simp only [m768693, v015178, Matrix.det_fin_three, Matrix.of_apply, s0, s1, s2, t0, t1, t2,
      Function.comp_apply]
    have a0 : w023256 c 0 = c 2 := rfl
    have a1 : w023256 c 1 = c 3 := rfl
    have a3 : w023256 c 3 = c 1 := rfl
    simp only [a0, a1, a3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    ring
  have w066881 := w850480 hR K F D v δ h2 hap c hc.ne N (f670928 D v c) w459418 w425033 w091250 w291740 w166571
    w605702 hE (le_trans (le_max_left _ _) (le_of_lt (w262441 ▸ w349804))) w841737
  have m0 := w850480 hR K F D v δ h2 hap (w023256 c) w970366 N (f670928 D v c) w287166 w091250 w425033 w291740
    (by rw [w484731]; exact w166571) w128505 hE
    (le_trans (le_max_right _ _) (le_of_lt (w262441 ▸ w349804))) w525290
  rw [hmi] at m0
  constructor
  · rw [w544947, hN, div_le_iff₀ (pow_pos w291740 3)]
    exact m0
  · rw [w544947, hN, div_le_iff₀ (pow_pos w291740 3)]
    exact w066881

theorem w336148 {x y z : Γ} (hz : 0 < z) (h : z * x ≤ z * y) : x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  exact absurd h (not_le.mpr (mul_lt_mul_of_pos_left hxy hz))

theorem w738805 {x y : Γ} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  exact absurd h (not_le.mpr (pow_lt_pow_left₀ hxy zero_le' (by norm_num)))

theorem w951155 {F : Type} [Field F] (v : Valuation F Γ) (x u : F) (U : Γ)
    (hu : v u ≤ U) (h : v (x * (x + 2 * u)) ≤ (v 2 * U) ^ 2) : v x ≤ v 2 * U := by
  by_contra hx
  rw [not_le] at hx
  have h2u : v (2 * u) < v x := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hu) hx
  rw [Valuation.map_mul, Valuation.map_add_eq_of_lt_left _ h2u, ← pow_two] at h
  exact absurd h (not_le.mpr (pow_lt_pow_left₀ hx zero_le' (by norm_num)))

theorem w277200 {x y z : Γ} (hz : 0 < z) (h : x * z ≤ y * z) : x ≤ y := by
  by_contra hxy
  rw [not_le] at hxy
  exact absurd h (not_le.mpr (mul_lt_mul_of_pos_right hxy hz))

theorem w488123 (hR : v667774) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)
    (h2 : v 2 < 1) (hap : v090508 2 v δ) (c : Fin 4 → F) (hc : w897359 D c) (hem : e721402 v c < 1)
    (hpn : w153357 D v c < e721402 v c * f670928 D v c)
    (w845670 : w211410 D v δ c ≤ (v 2 * (e721402 v c * f670928 D v c) ^ 2) ^ 2)
    (w619423 : v 4 * (e721402 v c * f670928 D v c) ^ 2 < o153732 D v c * f670928 D v c)
    (h13 : v (v132842 D c 1 3) = f670928 D v c * n746359 v c ^ 2) :
    o097893 v c ≤ v 4 * e721402 v c ^ 8 ∧ v (v132842 D c 2 3) < v (v132842 D c 0 1) ∧
      w544947 D v δ c 2 ≤ v 2 * (e721402 v c * f670928 D v c) ∧
      w544947 D v δ c 3 ≤ v 2 * (e721402 v c * f670928 D v c) := by
  have := w924468 (K := K) (F := F)
  have hn : n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := w407803
  have w056908 : p531163 D v c ≤ w211410 D v δ c := by
    unfold w211410; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have w731915 : o097893 v c < e721402 v c ^ 8 → v (w163276 D δ c) ^ 2 ≤ w211410 D v δ c := by
    intro h; unfold w211410; rw [if_pos h]; exact le_max_right _ _
  obtain ⟨N, hN⟩ : ∃ N, n746359 v c = N := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, max (v (c 0)) (v (c 1)) = m := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e721402 v c = e := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, f670928 D v c = E := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, v (v132842 D c 0 1) = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, v (v132842 D c 2 3) = b := ⟨_, rfl⟩
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have hmp : 0 < m := by
    rw [← hm]; exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1) (le_max_right _ _)
  have w651144 : m ≤ N := by rw [← hm, ← hN, hn]; exact le_max_left _ _
  have w291740 : 0 < N := lt_of_lt_of_le hmp w651144
  have hmN : m < N := by
    rw [e721402, hm, hN] at hem; exact (div_lt_one₀ w291740).mp hem
  have w835561 : m = e * N := by rw [← he, e721402, hm, hN, div_mul_cancel₀ _ (ne_of_gt w291740)]
  have hep : 0 < e := by rw [← he, e721402, hm, hN]; exact div_pos hmp w291740
  have w291978 : (0 : Γ) < v 2 := (Valuation.pos_iff _).mpr two_ne_zero
  have h4 : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  have w376869 : v 8 = v 2 ^ 3 := by rw [← map_pow]; norm_num
  have w455072 : v 4 < 1 := by
    rw [h4, pow_two]
    calc v 2 * v 2 < 1 * v 2 := mul_lt_mul_of_pos_right h2 w291978
      _ = v 2 := one_mul _
      _ < 1 := h2
  have ha0 : 0 < a := by rw [← ha]; exact (Valuation.pos_iff _).mpr (hc.w727026 0 1 (by decide))
  have w055743 : 0 < b := by rw [← hb]; exact (Valuation.pos_iff _).mpr (hc.w727026 2 3 (by decide))
  have w263271 : v (v132842 D c 1 3) = E * N ^ 2 := by rw [h13, hE, hN]
  have w655835 : 0 < E := by
    have h := (Valuation.pos_iff v).mpr (hc.w727026 1 3 (by decide))
    rw [w263271] at h
    exact lt_of_le_of_ne zero_le' (fun h0 => by rw [← h0, zero_mul] at h; exact lt_irrefl _ h)
  rw [he, hE] at hpn w845670 w619423
  rw [he] at w731915
  rw [he, hE]
  have hB1 : o097893 v c ≤ v 4 * e ^ 8 := by
    by_contra hlt
    rw [not_le] at hlt
    have w021028 : 0 < o097893 v c := lt_of_le_of_lt zero_le' hlt
    have h := w056908.trans w845670
    rw [p531163, he, hE, max_eq_left hlt.le, div_le_iff₀ (mul_pos (pow_pos hep 4) w021028)] at h
    have e1 : (v 2 * (e * E) ^ 2) ^ 2 * (e ^ 4 * o097893 v c) =
        E ^ 4 * o097893 v c * (v 4 * e ^ 8) := by
      rw [h4, show e ^ 8 = e ^ 4 * e ^ 4 from pow_add e 4 4]
      simp only [mul_pow, ← pow_mul, Nat.reduceMul, mul_comm, mul_assoc, mul_left_comm]
    rw [e1] at h
    have h' : E ^ 4 * o097893 v c * o097893 v c ≤ E ^ 4 * o097893 v c * (v 4 * e ^ 8) :=
      calc E ^ 4 * o097893 v c * o097893 v c = E ^ 4 * o097893 v c ^ 2 := by rw [mul_assoc, ← pow_two]
        _ ≤ _ := h
    exact absurd h' (not_le.mpr (mul_lt_mul_of_pos_left hlt (mul_pos (pow_pos w655835 4) w021028)))

  have w499691 : o097893 v c < e ^ 8 :=
    lt_of_le_of_lt hB1 (by
      calc v 4 * e ^ 8 < 1 * e ^ 8 := mul_lt_mul_of_pos_right w455072 (pow_pos hep 8)
        _ = e ^ 8 := one_mul _)
  have hbe : v (v641011 c) ≤ v 4 * m ^ 8 := by
    have h := hB1
    rw [o097893, hN, div_le_iff₀ (pow_pos w291740 8)] at h
    rw [w835561, mul_pow, ← mul_assoc]; exact h
  have w290767 : v (v641011 c) < m ^ 8 :=
    lt_of_le_of_lt hbe (by
      calc v 4 * m ^ 8 < 1 * m ^ 8 := mul_lt_mul_of_pos_right w455072 (pow_pos hmp 8)
        _ = m ^ 8 := one_mul _)
  have w729057 : c 2 ^ 8 - c 3 ^ 8 = v641011 c := by
    simp only [v641011]; linear_combination (-1 : F) * hc.eq
  obtain ⟨w202410, w400513, -⟩ := w952706 v h2 (c 0) (c 1) m hc1 hm w290767
  have w900788 : max (v (c 2)) (v (c 3)) = N := by
    rcases le_total m (max (v (c 2)) (v (c 3))) with h | h
    · rw [← hN, hn, hm, max_eq_right h]
    · exfalso; rw [← hN, hn, hm, max_eq_left h] at hmN; exact lt_irrefl _ hmN
  obtain ⟨w287166, w091250, -⟩ := w952706 v h2 (c 2) (c 3) N hc3 w900788 (by
    rw [w729057]; exact w290767.trans (pow_lt_pow_left₀ hmN zero_le' (by norm_num)))
  have w529567 : v 4 * m ^ 2 * E < max a b := by
    rw [o153732, hN, ha, hb, div_mul_eq_mul_div, lt_div_iff₀ (pow_pos w291740 2)] at w619423
    have e1 : v 4 * (e * E) ^ 2 * N ^ 2 = v 4 * m ^ 2 * E * E := by
      rw [w835561]; simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
    rw [e1] at w619423
    exact lt_of_mul_lt_mul_right w619423 zero_le'
  have hsum : c 2 ^ 7 * c 1 * v132842 D c 2 3 =
      c 0 ^ 7 * c 3 * v132842 D c 0 1 + v641011 c * v132842 D c 1 3 := by
    linear_combination w783441 D c hc.eq
  have w107972 : N ^ 7 * m * b ≤ max (m ^ 7 * N * a) (v (v641011 c) * (E * N ^ 2)) := by
    have h := Valuation.map_add v (c 0 ^ 7 * c 3 * v132842 D c 0 1) (v641011 c * v132842 D c 1 3)
    rw [← hsum] at h
    simpa only [Valuation.map_mul, map_pow, w287166, w400513, w202410, w091250, w263271, ha, hb] using h
  have hab : b < a := by
    by_contra hba
    rw [not_lt] at hba
    rw [max_eq_right hba] at w529567
    rcases le_max_iff.mp w107972 with h | h
    · have h1 : m ^ 7 * N * a ≤ m ^ 7 * N * b := mul_le_mul' le_rfl hba
      have h3 : m ^ 7 * N * b < N ^ 7 * m * b := by
        have e1 : m ^ 7 * N * b = m ^ 6 * (m * N * b) := by
          rw [show m ^ 7 = m ^ 6 * m from pow_succ m 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        have e2 : N ^ 7 * m * b = N ^ 6 * (m * N * b) := by
          rw [show N ^ 7 = N ^ 6 * N from pow_succ N 6]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        rw [e1, e2]
        exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hmN zero_le' (by norm_num))
          (mul_pos (mul_pos hmp w291740) w055743)
      exact lt_irrefl _ (lt_of_le_of_lt (h.trans h1) h3)
    · have h1 : v (v641011 c) * (E * N ^ 2) ≤ v 4 * m ^ 8 * (E * N ^ 2) := mul_le_mul' hbe le_rfl
      have e1 : v 4 * m ^ 8 * (E * N ^ 2) = v 4 * m ^ 2 * E * (m ^ 5 * (m * N ^ 2)) := by
        rw [show m ^ 8 = m ^ 2 * m ^ 6 from pow_add m 2 6,
          show m ^ 6 = m ^ 5 * m from pow_succ m 5]; simp only [mul_comm, mul_assoc, mul_left_comm]
      have e2 : N ^ 7 * m * b = b * (N ^ 5 * (m * N ^ 2)) := by
        rw [show N ^ 7 = N ^ 5 * N ^ 2 from pow_add N 5 2]
        simp only [mul_comm, mul_assoc, mul_left_comm]
      have h3 : v 4 * m ^ 2 * E * (m ^ 5 * (m * N ^ 2)) < b * (N ^ 5 * (m * N ^ 2)) :=
        calc v 4 * m ^ 2 * E * (m ^ 5 * (m * N ^ 2)) < b * (m ^ 5 * (m * N ^ 2)) :=
              mul_lt_mul_of_pos_right w529567
                (mul_pos (pow_pos hmp 5) (mul_pos hmp (pow_pos w291740 2)))
          _ ≤ b * (N ^ 5 * (m * N ^ 2)) :=
              mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left₀ zero_le' hmN.le 5) le_rfl)
      rw [← e1, ← e2] at h3
      exact lt_irrefl _ (lt_of_le_of_lt (h.trans h1) h3)

  have w262360 : lam D c ≠ 0 := by
    simp only [lam]; exact div_ne_zero (hc.w727026 3 1 (by decide)) (mul_ne_zero hc1 hc3)
  have h31 : v (v132842 D c 3 1) = E * N ^ 2 := by
    have e : v132842 D c 3 1 = -v132842 D c 1 3 := by simp only [v132842]; ring
    rw [e, Valuation.map_neg, w263271]
  obtain ⟨L, hL⟩ : ∃ L, v (lam D c) = L := ⟨_, rfl⟩
  have hLp : 0 < L := by rw [← hL]; exact (Valuation.pos_iff _).mpr w262360
  have w169742 : m * L = E * N := by
    have h : L * (m * N) = E * N ^ 2 := by
      rw [← hL, lam, Valuation.map_div, Valuation.map_mul, h31, w400513, w091250,
        div_mul_cancel₀ _ (mul_ne_zero (ne_of_gt hmp) (ne_of_gt w291740))]
    apply mul_right_cancel₀ (ne_of_gt w291740)
    calc m * L * N = L * (m * N) := by simp only [mul_comm, mul_assoc, mul_left_comm]
      _ = E * N ^ 2 := h
      _ = E * N * N := by rw [pow_two, mul_assoc]
  have w357600 : v (w163276 D δ c) ≤ v 2 * (e * E) ^ 2 :=
    w738805 ((w731915 w499691).trans w845670)
  have w533472 : v (w163276 D δ c) * N ^ 2 ≤ v 2 * m ^ 2 * E ^ 2 :=
    calc v (w163276 D δ c) * N ^ 2 ≤ v 2 * (e * E) ^ 2 * N ^ 2 := mul_le_mul' w357600 le_rfl
      _ = v 2 * m ^ 2 * E ^ 2 := by
        rw [w835561]; simp only [mul_pow, mul_comm, mul_assoc, mul_left_comm]
  have hB := w835945 hR K F D v δ h2 hap c hc.ne (w202410.trans w400513.symm)
    (by rw [w400513]; exact hbe) w262360
  obtain ⟨w005260, w224482⟩ : ∃ w005260, v (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) = w005260 := ⟨_, rfl⟩
  rw [w091250, w400513, hL, w224482] at hB
  have w351207 : m * w005260 ≤ v 2 * E * N := by
    rcases le_max_iff.mp hB with h | h
    · have h' : m * w005260 * (m ^ 4 * L) ≤ v 2 * E * N * (m ^ 4 * L) :=
        calc m * w005260 * (m ^ 4 * L)
            ≤ m * (v (w163276 D δ c) * N ^ 4 / (m ^ 4 * L)) * (m ^ 4 * L) :=
              mul_le_mul' (mul_le_mul' le_rfl h) le_rfl
          _ = m * (v (w163276 D δ c) * N ^ 4) := by
              rw [mul_assoc m, div_mul_cancel₀ _ (ne_of_gt (mul_pos (pow_pos hmp 4) hLp))]
          _ = (m * N ^ 2) * (v (w163276 D δ c) * N ^ 2) := by
              rw [show N ^ 4 = N ^ 2 * N ^ 2 from pow_add N 2 2]
              simp only [mul_comm, mul_assoc, mul_left_comm]
          _ ≤ (m * N ^ 2) * (v 2 * m ^ 2 * E ^ 2) := mul_le_mul' le_rfl w533472
          _ = v 2 * E * N * (m ^ 3 * (E * N)) := by
              rw [show m ^ 3 = m ^ 2 * m from pow_succ m 2, pow_two E, pow_two N]
              simp only [mul_comm, mul_assoc, mul_left_comm]
          _ = v 2 * E * N * (m ^ 4 * L) := by
              rw [← w169742, show m ^ 4 = m ^ 3 * m from pow_succ m 3]
              simp only [mul_comm, mul_assoc, mul_left_comm]
      exact w277200 (mul_pos (pow_pos hmp 4) hLp) h'
    · calc m * w005260 ≤ m * (v 2 * L) := mul_le_mul' le_rfl h
        _ = v 2 * (m * L) := by simp only [mul_comm, mul_assoc, mul_left_comm]
        _ = v 2 * E * N := by rw [w169742, mul_assoc]
  have hpa : a < m * E * N := by
    rw [w153357, hN, ha, div_lt_iff₀ (pow_pos w291740 2)] at hpn
    calc a < e * E * N ^ 2 := hpn
      _ = m * E * N := by rw [w835561, pow_two]; simp only [mul_comm, mul_assoc, mul_left_comm]
  have hC := w960268 D v δ hap c hc.ne
  rw [w202410, w400513, w091250, w224482, hL, ha] at hC
  have w258718 : v 8 ≤ v 2 := by
    rw [w376869, pow_succ]
    calc v 2 ^ 2 * v 2 ≤ 1 * v 2 := mul_le_mul' (by rw [← h4]; exact w455072.le) le_rfl
      _ = v 2 := one_mul _
  have hmM : m * max w005260 (v 8 * max L (a / (m * m))) ≤ v 2 * E * N := by
    rcases max_choice w005260 (v 8 * max L (a / (m * m))) with h | h <;> rw [h]
    · exact w351207
    · rcases max_choice L (a / (m * m)) with h' | h' <;> rw [h']
      · calc m * (v 8 * L) ≤ m * (v 2 * L) := mul_le_mul' le_rfl (mul_le_mul' w258718 le_rfl)
          _ = v 2 * (m * L) := by simp only [mul_comm, mul_assoc, mul_left_comm]
          _ = v 2 * E * N := by rw [w169742, mul_assoc]
      · have h'' : m * (v 8 * (a / (m * m))) * m ≤ v 2 * E * N * m :=
          calc m * (v 8 * (a / (m * m))) * m ≤ m * (v 2 * (a / (m * m))) * m :=
                mul_le_mul' (mul_le_mul' le_rfl (mul_le_mul' w258718 le_rfl)) le_rfl
            _ = v 2 * (a / (m * m) * (m * m)) := by simp only [mul_comm, mul_assoc, mul_left_comm]
            _ = v 2 * a := by rw [div_mul_cancel₀ _ (ne_of_gt (mul_pos hmp hmp))]
            _ ≤ v 2 * (m * E * N) := mul_le_mul' le_rfl hpa.le
            _ = v 2 * E * N * m := by simp only [mul_comm, mul_assoc, mul_left_comm]
        exact w277200 hmp h''
  have w944431 : v (m768693 D δ c 2) ≤ v 2 * m * E * N ^ 2 :=
    calc v (m768693 D δ c 2) ≤ m * m * N * max w005260 (v 8 * max L (a / (m * m))) := hC
      _ = (m * N) * (m * max w005260 (v 8 * max L (a / (m * m)))) := by
        simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ (m * N) * (v 2 * E * N) := mul_le_mul' le_rfl hmM
      _ = v 2 * m * E * N ^ 2 := by rw [pow_two]; simp only [mul_comm, mul_assoc, mul_left_comm]
  have hconv : ∀ x : F, v x ≤ v 2 * m * E * N ^ 2 → v x / N ^ 3 ≤ v 2 * (e * E) := by
    intro x hx
    rw [div_le_iff₀ (pow_pos w291740 3)]
    calc v x ≤ v 2 * m * E * N ^ 2 := hx
      _ = v 2 * (e * E) * N ^ 3 := by
        rw [w835561, show N ^ 3 = N ^ 2 * N from pow_succ N 2]
        simp only [mul_comm, mul_assoc, mul_left_comm]

  have hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    have w739702 := congrArg D hc.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at w739702
    have w820765 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ w820765
    norm_num at w739702
    linear_combination w739702
  have w759487 := w255952 D δ c hc3 hc.eq hD
  generalize hQ : 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
    c 2 ^ 7 * δ (c 2)) = Q at w759487
  have hrel := (hR K F v δ h2 hap).1 c hc.eq
  rw [hQ, hN] at hrel
  have w501123 : v (c 0 ^ 4 - c 1 ^ 4) ≤ v 2 * N ^ 4 := by
    apply w951155 v _ (c 1 ^ 4) (N ^ 4)
    · rw [map_pow, w400513]; exact pow_le_pow_left₀ zero_le' w651144 4
    · have e : (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 1 ^ 4 + 2 * c 1 ^ 4) = v641011 c := by
        simp only [v641011]; ring
      rw [e, mul_pow, show (N ^ 4) ^ 2 = N ^ 8 from (pow_mul N 4 2).symm, ← h4]
      exact hbe.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le' w651144 8))
  have w159705 : v (c 3 ^ 4 - c 2 ^ 4) ≤ v 2 * N ^ 4 := by
    apply w951155 v _ (c 2 ^ 4) (N ^ 4)
    · exact le_of_eq (by rw [map_pow, w287166])
    · have e : (c 3 ^ 4 - c 2 ^ 4) * (c 3 ^ 4 - c 2 ^ 4 + 2 * c 2 ^ 4) = -v641011 c := by
        simp only [v641011]; linear_combination hc.eq
      rw [e, Valuation.map_neg, mul_pow, show (N ^ 4) ^ 2 = N ^ 8 from (pow_mul N 4 2).symm,
        ← h4]
      exact hbe.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le' w651144 8))
  have w908112 : v (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ v 2 * N ^ 4 := by
    have e : c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4 =
        (c 0 ^ 4 - c 1 ^ 4) + (c 3 ^ 4 - c 2 ^ 4) := by ring
    rw [e]; exact (Valuation.map_add _ _ _).trans (max_le w501123 w159705)
  have hq : v ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) ≤ v 2 * N ^ 8 := by
    rw [Valuation.map_div, map_pow, div_le_iff₀ w291978]
    calc v (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 ≤ (v 2 * N ^ 4) ^ 2 :=
          pow_le_pow_left₀ zero_le' w908112 2
      _ = v 2 * N ^ 8 * v 2 := by
          rw [mul_pow, show (N ^ 4) ^ 2 = N ^ 8 from (pow_mul N 4 2).symm, pow_two]
          simp only [mul_comm, mul_assoc, mul_left_comm]
  have w715335 : v Q ≤ v 2 * N ^ 8 := by
    have e : Q = (Q + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) -
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 := by ring
    rw [e]; exact (Valuation.map_sub _ _ _).trans (max_le hrel hq)
  have h7 : N ^ 7 * v (m768693 D δ c 3) ≤ N ^ 7 * (v 2 * m * E * N ^ 2) := by
    have h := Valuation.map_sub v (c 3 ^ 7 * m768693 D δ c 2) (v132842 D c 0 1 * Q)
    rw [← w759487, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, map_pow,
      w287166, w091250, ha] at h
    refine h.trans (max_le (mul_le_mul' le_rfl w944431) ?_)
    calc a * v Q ≤ (m * E * N) * (v 2 * N ^ 8) := mul_le_mul' hpa.le w715335
      _ = N ^ 7 * (v 2 * m * E * N ^ 2) := by
        rw [show N ^ 8 = N ^ 7 * N from pow_succ N 7, pow_two]
        simp only [mul_comm, mul_assoc, mul_left_comm]
  have w977972 : v (m768693 D δ c 3) ≤ v 2 * m * E * N ^ 2 := w336148 (pow_pos w291740 7) h7
  refine ⟨hB1, by rw [ha, hb]; exact hab, ?_, ?_⟩
  · rw [w544947, hN]; exact hconv _ w944431
  · rw [w544947, hN]; exact hconv _ w977972

theorem w573007 (hR : v667774) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (h2 : v 2 < 1)
    (hap : v090508 2 v δ) (c : Fin 4 → F) (hc : w897359 D c) (hem : e721402 v c < 1)
    (hpn : w153357 D v c < e721402 v c * f670928 D v c)
    (w845670 : w211410 D v δ c ≤ (v 2 * (e721402 v c * f670928 D v c) ^ 2) ^ 2)
    (w619423 : v 4 * (e721402 v c * f670928 D v c) ^ 2 < o153732 D v c * f670928 D v c)
    (h13 : v (v132842 D c 1 3) = f670928 D v c * n746359 v c ^ 2) :
    o097893 v c ≤ v 4 * e721402 v c ^ 8 ∧ v (v132842 D c 2 3) < v (v132842 D c 0 1) ∧
      w544947 D v δ c 2 ≤ v 2 * (e721402 v c * f670928 D v c) ∧ w544947 D v δ c 3 ≤ v 2 * (e721402 v c * f670928 D v c) :=
  w488123 hR K F D v δ h2 hap c hc hem hpn w845670 w619423 h13

theorem w063059 {F : Type} [Field F] (v : Valuation F Γ) {x y z A B C : F}
    (h : x * A = y * B + z * C) (hlt : v (z * C) < v (x * A)) (hxy : v x = v y) (hx : x ≠ 0) :
    v B = v A := by
  have e : v (y * B) = v (x * A) := by
    have e1 : y * B = x * A + -(z * C) := by linear_combination -h
    rw [e1, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg])]
  rw [Valuation.map_mul, Valuation.map_mul, ← hxy] at e
  exact mul_left_cancel₀ ((Valuation.ne_zero_iff _).mpr hx) e

theorem w867194 {F : Type} [Field F] (v : Valuation F Γ) {x y z A B C : F} {n : Γ}
    (h : x * A = y * B + z * C) (hx : v x = n) (hy : v y = n) (hz : v z = n) (hn : 0 < n) :
    v A ≤ max (v B) (v C) := by
  have e := congrArg v h
  rw [Valuation.map_mul, hx] at e
  rw [← mul_le_mul_iff_right₀ hn, e, ← max_mul_mul_left]
  calc v (y * B + z * C) ≤ max (v (y * B)) (v (z * C)) := Valuation.map_add _ _ _
    _ = max (n * v B) (n * v C) := by rw [Valuation.map_mul, Valuation.map_mul, hy, hz]

theorem w666101 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) {T M A B : F} (h : T = A + M + B) (hA : S.w579066 A < S.w579066 M)
    (hB : S.w579066 B < S.w579066 M) (d : S.Dir) : S.w d T = S.w d M := by
  apply Valuation.map_eq_of_sub_lt
  apply w101069 S _ d
  rw [show T - M = A + B by rw [h]; ring]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hA hB)

theorem w771587 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) : m768693 D δ (w023256 c) 2 = m768693 D δ c 0 := by
  unfold m768693 v015178
  congr 1
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp [w023256, Fin.succAbove, Fin.lt_def]
  ring

theorem w979320 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (B : Γ) (w254759 : v (v132842 D c 0 1) ≤ B)
    (w574193 : v (v132842 D c 0 2) ≤ B) (w214862 : v (v132842 D c 0 3) ≤ B) (h12 : v (v132842 D c 1 2) ≤ B)
    (h13 : v (v132842 D c 1 3) ≤ B) (h23 : v (v132842 D c 2 3) ≤ B) (i j : Fin 4) :
    v (v132842 D c i j) ≤ B := by
  have hsym : ∀ i j, v (v132842 D c i j) ≤ B → v (v132842 D c j i) ≤ B := fun i j h => by
    rw [show v132842 D c j i = -v132842 D c i j by simp only [v132842]; ring, Valuation.map_neg]; exact h
  have hdiag : ∀ i, v (v132842 D c i i) ≤ B := fun i => by simp [v132842]
  fin_cases i <;> fin_cases j
  all_goals first
    | exact hdiag _
    | exact w254759 | exact w574193 | exact w214862 | exact h12 | exact h13 | exact h23
    | exact hsym _ _ w254759 | exact hsym _ _ w574193 | exact hsym _ _ w214862
    | exact hsym _ _ h12 | exact hsym _ _ h13 | exact hsym _ _ h23

theorem w055759 {F : Type} [Field F] (v : Valuation F Γ) {x y P Q : F} (hx : x ≠ 0)
    (hyx : v y ≤ v x) (h : v (y ^ 6 * Q) = v (x ^ 6 * P)) : v P ≤ v Q := by
  by_contra hlt
  rw [not_le] at hlt
  have hx0 : 0 < v x := (Valuation.pos_iff _).mpr hx
  rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow] at h
  have : v y ^ 6 * v Q < v x ^ 6 * v P :=
    lt_of_le_of_lt (mul_le_mul_left (pow_le_pow_left₀ zero_le' hyx 6) _)
      (mul_lt_mul_of_pos_left hlt (pow_pos hx0 6))
  exact absurd h (ne_of_lt this)

theorem w628306 {μ t E n N : Γ} (hμ : μ ≤ t * E * N ^ 3)
    (w619423 : t ^ 2 * E ^ 2 < n * E) (hN : 0 < N) :
    N ^ 7 * μ ^ 2 < E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
  calc N ^ 7 * μ ^ 2 ≤ N ^ 7 * (t * E * N ^ 3) ^ 2 :=
        mul_le_mul_right (pow_le_pow_left₀ zero_le' hμ 2) _
    _ = t ^ 2 * E ^ 2 * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ < n * E * N ^ 13 := mul_lt_mul_of_pos_right w619423 (pow_pos hN 13)
    _ = E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem w915461 {μ t E n N : Γ} (hμ : μ ≤ t * E * N ^ 3)
    (w619423 : t ^ 2 * E ^ 2 < n * E) (hN : 0 < N) :
    μ ^ 2 < N * N * (E * N ^ 2) * (n * N ^ 2) := by
  calc μ ^ 2 ≤ (t * E * N ^ 3) ^ 2 := pow_le_pow_left₀ zero_le' hμ 2
    _ = t ^ 2 * E ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ < n * E * N ^ 6 := mul_lt_mul_of_pos_right w619423 (pow_pos hN 6)
    _ = N * N * (E * N ^ 2) * (n * N ^ 2) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem w224200 {b E n N : Γ} (hlt : b * E < n) (hE : 0 < E) (hN : 0 < N) :
    E * N ^ 2 * (b * N ^ 8 * N * (E * N ^ 2)) < E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
  calc E * N ^ 2 * (b * N ^ 8 * N * (E * N ^ 2)) = b * E * (E * N ^ 13) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ < n * (E * N ^ 13) := mul_lt_mul_of_pos_right hlt (mul_pos hE (pow_pos hN 13))
    _ = E * N ^ 2 * (N ^ 8 * N * (n * N ^ 2)) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem w441671 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (c : Fin 4 → F) (hc : w897359 D c)
    (hem : e721402 S.w579066 c = 1) (w128328 : e721402 S.w579066 (w023256 c) = 1) (hnb : o097893 S.w579066 c < 1)
    (hnn : o153732 D S.w579066 c < f670928 D S.w579066 c) (hlt : o097893 S.w579066 c * f670928 D S.w579066 c < o153732 D S.w579066 c)
    (hmi : w544947 D S.w579066 S.δ0 c 0 ≤ S.w579066 2 * f670928 D S.w579066 c ∧ w544947 D S.w579066 S.δ0 c 2 ≤ S.w579066 2 * f670928 D S.w579066 c)
    (w619423 : S.w579066 4 * f670928 D S.w579066 c ^ 2 < o153732 D S.w579066 c * f670928 D S.w579066 c) (d : S.Dir) :
    o153732 D (S.w d) c * f670928 D (S.w d) c ≤ w130820 D (S.w d) (S.δ d) c := by
  have hn : ∀ v : Valuation F Γ,
      n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := fun v => w407803
  have hc0 : c 0 ≠ 0 := hc.ne 0
  have hc1 : c 1 ≠ 0 := hc.ne 1
  have w009678 : c 2 ≠ 0 := hc.ne 2
  have hc3 : c 3 ≠ 0 := hc.ne 3
  have hneg : ∀ (v : Valuation F Γ) (i j : Fin 4), v (v132842 D c j i) = v (v132842 D c i j) := by
    intro v i j
    rw [show v132842 D c j i = -v132842 D c i j by simp only [v132842]; ring, Valuation.map_neg]
  obtain ⟨N, hN⟩ : ∃ N, n746359 S.w579066 c = N := ⟨_, rfl⟩
  have w595136 : N ≠ 0 := by
    rw [← hN, hn]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _)))
  have w291740 : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm w595136)
  have w912459 : max (S.w579066 (c 0)) (S.w579066 (c 1)) = N := by
    have h := hem
    rw [e721402, hN] at h
    exact (div_eq_one_iff_eq w595136).mp h
  have w676891 : max (S.w579066 (c 2)) (S.w579066 (c 3)) = N := by
    have h := w128328
    rw [e721402, w619116, hN] at h
    exact (div_eq_one_iff_eq w595136).mp h
  have hbe : S.w579066 (v641011 c) < N ^ 8 := by
    have h := hnb
    rw [o097893, hN] at h
    exact (div_lt_one₀ (pow_pos w291740 8)).mp h
  have w729057 : c 2 ^ 8 - c 3 ^ 8 = v641011 c := by
    simp only [v641011]; linear_combination (-1 : F) * hc.eq
  obtain ⟨w459418, w425033, w550909⟩ := w952706 S.w579066 S.small (c 0) (c 1) N hc1 w912459 hbe
  obtain ⟨w287166, w091250, w054849⟩ :=
    w952706 S.w579066 S.small (c 2) (c 3) N hc3 w676891 (by rw [w729057]; exact hbe)
  have w298922 : 0 < S.w579066 (v132842 D c 0 1) := (Valuation.pos_iff _).mpr (hc.w727026 0 1 (by decide))
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D c q.1 q.2))
  have hsup : ∀ i j, S.w579066 (v132842 D c i j) ≤ S.w579066 (v132842 D c r.1 r.2) := fun i j => by
    rw [← hr]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D c q.1 q.2))
      (Finset.mem_univ (i, j))
  obtain ⟨m, w358442⟩ : ∃ m, max (S.w579066 (v132842 D c 0 1)) (S.w579066 (v132842 D c 2 3)) = m := ⟨_, rfl⟩
  have w384432 : S.w579066 (v132842 D c 0 1) ≤ m := w358442 ▸ le_max_left _ _
  have w663212 : S.w579066 (v132842 D c 2 3) ≤ m := w358442 ▸ le_max_right _ _
  have hm : 0 < m := lt_of_lt_of_le w298922 w384432
  have w036682 : S.w579066 (v641011 c) * S.w579066 (v132842 D c r.1 r.2) < m * N ^ 8 := by
    have h := hlt
    rw [o097893, f670928, o153732, hN, hr, w358442, div_mul_div_comm, div_lt_div_iff₀ (mul_pos (pow_pos w291740 8)
      (pow_pos w291740 2)) (pow_pos w291740 2), ← mul_assoc] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have t1 : S.w579066 (v641011 c * v132842 D c 1 3) < m * N ^ 8 := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul_right (hsup 1 3) _) w036682
  have t2 := w996254 S.w579066 (c 1) (c 3) (c 2) (v132842 D c 2 3) N m w425033 w091250 hc3 w663212 hm w291740 w054849
  have w823203 := w996254 S.w579066 (c 3) (c 1) (c 0) (v132842 D c 0 1) N m w091250 w425033 hc1 w384432 hm w291740 w550909
  have w759487 : c 1 * c 3 * (c 3 ^ 6 * v132842 D c 2 3 - c 1 ^ 6 * v132842 D c 0 1) =
      v641011 c * v132842 D c 1 3 - c 1 * v132842 D c 2 3 * (c 2 ^ 7 - c 3 ^ 7) +
        c 3 * v132842 D c 0 1 * (c 0 ^ 7 - c 1 ^ 7) := by
    linear_combination w783441 D c hc.eq
  have hdiff : S.w579066 (c 3 ^ 6 * v132842 D c 2 3 - c 1 ^ 6 * v132842 D c 0 1) < m * N ^ 6 := by
    have h := Valuation.map_add_lt S.w579066 (Valuation.map_sub_lt S.w579066 t1 t2) w823203
    rw [← w759487, Valuation.map_mul, Valuation.map_mul, w425033, w091250] at h
    have e : m * N ^ 8 = m * N ^ 6 * (N * N) := by rw [mul_assoc, ← pow_two, ← pow_add]
    rw [e, mul_comm (N * N)] at h
    exact lt_of_mul_lt_mul_right h zero_le'
  have w573381 : S.w579066 (v132842 D c 0 1) = m ∧ S.w579066 (v132842 D c 2 3) = m := by
    rcases lt_trichotomy (S.w579066 (v132842 D c 0 1)) (S.w579066 (v132842 D c 2 3)) with h | h | h
    · exfalso
      have w734498 : S.w579066 (v132842 D c 2 3) = m := by rw [← w358442, max_eq_right h.le]
      have w501449 : S.w579066 (c 1 ^ 6 * v132842 D c 0 1) < S.w579066 (c 3 ^ 6 * v132842 D c 2 3) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, w425033, w091250]
        exact mul_lt_mul_of_pos_left h (pow_pos w291740 6)
      rw [Valuation.map_sub_eq_of_lt_left _ w501449, Valuation.map_mul, map_pow, w091250, w734498,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
    · have w978027 : max (S.w579066 (v132842 D c 0 1)) (S.w579066 (v132842 D c 2 3)) = S.w579066 (v132842 D c 0 1) := by
        rw [h, max_self]
      exact ⟨by rw [← w358442, w978027], by rw [← h, ← w358442, w978027]⟩
    · exfalso
      have w904513 : S.w579066 (v132842 D c 0 1) = m := by rw [← w358442, max_eq_left h.le]
      have w501449 : S.w579066 (c 3 ^ 6 * v132842 D c 2 3) < S.w579066 (c 1 ^ 6 * v132842 D c 0 1) := by
        rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, w425033, w091250]
        exact mul_lt_mul_of_pos_left h (pow_pos w291740 6)
      rw [Valuation.map_sub_eq_of_lt_right _ w501449, Valuation.map_mul, map_pow, w425033, w904513,
        mul_comm] at hdiff
      exact lt_irrefl _ hdiff
  have hep : S.w579066 (v132842 D c r.1 r.2) = f670928 D S.w579066 c * N ^ 2 := by
    rw [f670928, hN, hr, div_mul_cancel₀ _ (pow_ne_zero 2 w595136)]
  have w785542 : m = o153732 D S.w579066 c * N ^ 2 := by
    rw [o153732, hN, w358442, div_mul_cancel₀ _ (pow_ne_zero 2 w595136)]
  have w536917 : S.w579066 (v641011 c) = o097893 S.w579066 c * N ^ 8 := by
    rw [o097893, hN, div_mul_cancel₀ _ (pow_ne_zero 8 w595136)]
  have w780938 : m < S.w579066 (v132842 D c r.1 r.2) := by
    rw [w785542, hep]; exact mul_lt_mul_of_pos_right hnn (pow_pos w291740 2)
  have w076856 : 0 < f670928 D S.w579066 c := lt_of_le_of_lt zero_le' hnn
  have w588463 : c 1 * v132842 D c 0 3 = c 0 * v132842 D c 1 3 + c 3 * v132842 D c 0 1 := by simp only [v132842]; ring
  have w678882 : c 3 * v132842 D c 1 2 = c 2 * v132842 D c 1 3 + c 1 * v132842 D c 3 2 := by simp only [v132842]; ring
  have w355143 : c 1 * v132842 D c 0 2 = c 0 * v132842 D c 1 2 + c 2 * v132842 D c 0 1 := by simp only [v132842]; ring
  have w268760 : c 0 * v132842 D c 1 3 = c 1 * v132842 D c 0 3 + c 3 * v132842 D c 1 0 := by simp only [v132842]; ring
  have w602901 : c 2 * v132842 D c 1 3 = c 3 * v132842 D c 1 2 + c 1 * v132842 D c 2 3 := by simp only [v132842]; ring
  have w835537 : c 0 * v132842 D c 1 2 = c 1 * v132842 D c 0 2 + c 2 * v132842 D c 1 0 := by simp only [v132842]; ring
  have w743126 : S.w579066 (v132842 D c 0 3) ≤ max (S.w579066 (v132842 D c 1 3)) m := by
    refine le_trans (w867194 S.w579066 w588463 w425033 w459418 w091250 w291740) ?_
    exact max_le_max le_rfl w384432
  have w928704 : S.w579066 (v132842 D c 1 2) ≤ max (S.w579066 (v132842 D c 1 3)) m := by
    refine le_trans (w867194 S.w579066 w678882 w091250 w287166 w425033 w291740) ?_
    rw [hneg S.w579066 2 3]
    exact max_le_max le_rfl w663212
  have w891427 : S.w579066 (v132842 D c 0 2) ≤ max (S.w579066 (v132842 D c 1 3)) m := by
    refine le_trans (w867194 S.w579066 w355143 w425033 w459418 w287166 w291740) ?_
    exact max_le w928704 (le_trans w384432 (le_max_right _ _))
  have w264725 := w979320 D S.w579066 c (max (S.w579066 (v132842 D c 1 3)) m)
    (le_trans w384432 (le_max_right _ _)) w891427 w743126 w928704 (le_max_left _ _)
    (le_trans w663212 (le_max_right _ _))
  have w631490 : S.w579066 (v132842 D c 1 3) = f670928 D S.w579066 c * N ^ 2 := by
    rw [← hep]
    refine le_antisymm (hsup 1 3) ?_
    rcases le_max_iff.mp (w264725 r.1 r.2) with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt h w780938) (lt_irrefl _)
  rw [hep] at w780938
  have w501449 : S.w579066 (c 1 * v132842 D c 2 3) < S.w579066 (c 2 * v132842 D c 1 3) := by
    rw [Valuation.map_mul, Valuation.map_mul, w425033, w287166, w573381.2, w631490]
    exact mul_lt_mul_of_pos_left w780938 w291740
  have w576500 : S.w579066 (v132842 D c 1 2) = f670928 D S.w579066 c * N ^ 2 :=
    (w063059 S.w579066 w602901 w501449 (w287166.trans w091250.symm) w009678).trans w631490
  have w682478 : S.w d (c 0) = S.w d (c 1) :=
    Valuation.map_eq_of_sub_lt _ (w101069 S (w475517 S.w579066 _ _ hc1 w550909) d)
  have w306270 : S.w d (c 2) = S.w d (c 3) :=
    Valuation.map_eq_of_sub_lt _ (w101069 S (w475517 S.w579066 _ _ hc3 w054849) d)
  have w242314 : S.w579066 (c 3 * v132842 D c 1 0) < S.w579066 (c 0 * v132842 D c 1 3) := by
    rw [Valuation.map_mul, Valuation.map_mul, w091250, w459418, hneg S.w579066 0 1, w573381.1, w631490]
    exact mul_lt_mul_of_pos_left w780938 w291740
  have w333871 : S.w579066 (c 2 * v132842 D c 1 0) < S.w579066 (c 0 * v132842 D c 1 2) := by
    rw [Valuation.map_mul, Valuation.map_mul, w287166, w459418, hneg S.w579066 0 1, w573381.1, w576500]
    exact mul_lt_mul_of_pos_left w780938 w291740
  have w617186 : S.w d (v132842 D c 0 3) = S.w d (v132842 D c 1 3) :=
    w063059 (S.w d) w268760 (w101069 S w242314 d) w682478 hc0
  have w352185 : S.w d (v132842 D c 1 2) = S.w d (v132842 D c 1 3) :=
    w063059 (S.w d) w602901 (w101069 S w501449 d) w306270 w009678
  have w553892 : S.w d (v132842 D c 0 2) = S.w d (v132842 D c 1 2) :=
    w063059 (S.w d) w835537 (w101069 S w333871 d) w682478 hc0
  have w362640 : S.w d (v132842 D c 0 1) < S.w d (v132842 D c 1 3) :=
    w101069 S (by rw [w573381.1, w631490]; exact w780938) d
  have w709151 : S.w d (v132842 D c 2 3) < S.w d (v132842 D c 1 3) :=
    w101069 S (by rw [w573381.2, w631490]; exact w780938) d
  have w758374 : (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (v132842 D c q.1 q.2)) =
      S.w d (v132842 D c 1 3) := by
    refine le_antisymm (Finset.sup_le fun q _ => ?_)
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (v132842 D c q.1 q.2))
        (Finset.mem_univ (1, 3)))
    exact w979320 D (S.w d) c _ w362640.le (w553892.trans w352185).le w617186.le w352185.le le_rfl
      w709151.le q.1 q.2
  have w098522 : 0 < n746359 (S.w d) c := by
    rw [hn]
    exact lt_of_lt_of_le ((Valuation.pos_iff _).mpr hc1)
      (le_trans (le_max_right _ _) (le_max_left _ _))
  have w973578 : f670928 D (S.w d) c * n746359 (S.w d) c ^ 2 = S.w d (v132842 D c 1 3) := by
    rw [f670928, w758374, div_mul_cancel₀ _ (pow_ne_zero 2 w098522.ne')]
  have w922959 : o153732 D (S.w d) c * n746359 (S.w d) c ^ 2 =
      max (S.w d (v132842 D c 0 1)) (S.w d (v132842 D c 2 3)) := by
    rw [o153732, div_mul_cancel₀ _ (pow_ne_zero 2 w098522.ne')]
  have w426862 : S.w d (c 3 ^ 6 * v132842 D c 2 3) = S.w d (c 1 ^ 6 * v132842 D c 0 1) :=
    Valuation.map_eq_of_sub_lt _ (w101069 S (by
      rw [Valuation.map_mul, map_pow, w425033, w573381.1, mul_comm (N ^ 6) m]; exact hdiff) d)
  obtain ⟨φ, hφ⟩ := S.compat d
  have w864785 : S.w579066 4 ≤ 1 := by simpa using w301090 S.w579066 4
  have w376869 : S.w579066 8 ≤ S.w579066 2 := by
    rw [show (8 : F) = 2 * 4 by norm_num, Valuation.map_mul]
    calc S.w579066 2 * S.w579066 4 ≤ S.w579066 2 * 1 := mul_le_mul_right w864785 _
      _ = S.w579066 2 := mul_one _
  have w952903 : ∀ k, w544947 D S.w579066 S.δ0 c k ≤ S.w579066 2 * f670928 D S.w579066 c →
      S.w579066 (m768693 D (S.δ d) c k) ≤ S.w579066 2 * f670928 D S.w579066 c * N ^ 3 := by
    intro k hk
    rw [w544947, hN, div_le_iff₀ (pow_pos w291740 3)] at hk
    have hB := w110778 D S.w579066 S.δ0 (S.δ d) φ c (fun i => hφ (c i)) k
    rw [hN] at hB
    have e : m768693 D (S.δ d) c k = m768693 D S.δ0 c k + (m768693 D (S.δ d) c k - m768693 D S.δ0 c k) := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le hk ?_)
    calc _ ≤ S.w579066 8 * (f670928 D S.w579066 c * N ^ 3) := hB
      _ ≤ S.w579066 2 * (f670928 D S.w579066 c * N ^ 3) := mul_le_mul_left w376869 _
      _ = S.w579066 2 * f670928 D S.w579066 c * N ^ 3 := (mul_assoc _ _ _).symm
  have w365311 := w952903 0 hmi.1
  have w887350 := w952903 2 hmi.2
  have h4 : S.w579066 4 = S.w579066 2 ^ 2 := by rw [← map_pow]; norm_num
  have w529567 : S.w579066 2 ^ 2 * f670928 D S.w579066 c ^ 2 < o153732 D S.w579066 c * f670928 D S.w579066 c := by
    rw [← h4]; exact w619423
  have hlast : S.w579066 (v132842 D c 1 3) * (S.w579066 (v641011 c) * N * S.w579066 (v132842 D c 1 3)) <
      S.w579066 (v132842 D c 1 3) * (N ^ 8 * N * m) := by
    rw [w631490, w536917, w785542]
    exact w224200 hlt w076856 w291740
  obtain ⟨w982008, w070265⟩ : ∃ w982008, n746359 (S.w d) c = w982008 := ⟨_, rfl⟩
  rw [w070265] at w098522 w973578 w922959
  have w309750 : ∀ k, w743370 D (S.w d) (S.δ d) (w021641 k c) ≤ w130820 D (S.w d) (S.δ d) c := fun k =>
    Finset.le_sup (f := fun k => w743370 D (S.w d) (S.δ d) (w021641 k c)) (Finset.mem_univ k)
  rcases lt_trichotomy (S.w d (c 1)) (S.w d (c 3)) with h | h | h
  ·
    have w360284 : S.w d (c 3) = w982008 := by
      rw [← w070265, hn, w682478, w306270, max_self, max_self, max_eq_right h.le]
    have w759487 : w409785 D (S.δ d) c * c 2 ^ 14 = c 0 ^ 7 * m768693 D (S.δ d) c 2 ^ 2 +
        v132842 D c 1 3 * (c 2 ^ 8 * c 3 * v132842 D c 0 1) + v132842 D c 1 3 * (v641011 c * c 0 * v132842 D c 1 3) := by
      rw [w409785, div_mul_cancel₀ _ (pow_ne_zero 14 w009678)]; ring
    have hA : S.w579066 (c 0 ^ 7 * m768693 D (S.δ d) c 2 ^ 2) <
        S.w579066 (v132842 D c 1 3 * (c 2 ^ 8 * c 3 * v132842 D c 0 1)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [w459418, w287166, w091250, w631490, w573381.1, w785542]
      exact w628306 w887350 w529567 w291740
    have hB : S.w579066 (v132842 D c 1 3 * (v641011 c * c 0 * v132842 D c 1 3)) <
        S.w579066 (v132842 D c 1 3 * (c 2 ^ 8 * c 3 * v132842 D c 0 1)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [w459418, w287166, w091250, w573381.1]
      exact hlast
    have hT := w666101 S w759487 hA hB d
    have w286148 : S.w d (v132842 D c 2 3) ≤ S.w d (v132842 D c 0 1) :=
      w055759 (S.w d) hc3 h.le w426862.symm
    have w247376 : w743370 D (S.w d) (S.δ d) (w021641 0 c) = w982008 * S.w d (w409785 D (S.δ d) c) := by
      have hk : w021641 0 c = c := rfl
      have w918091 : ¬ S.w d (c 0) = n746359 (S.w d) c := by
        rw [w070265, ← w360284, w682478]; exact ne_of_lt h
      have h2' : S.w d (c 2) = n746359 (S.w d) c := by rw [w070265, ← w360284, w306270]
      rw [hk, w743370, if_neg w918091, if_pos h2', w070265]
    refine le_trans ?_ (w309750 0)
    rw [w247376, ← mul_le_mul_iff_left₀ (pow_pos w098522 13)]
    calc o153732 D (S.w d) c * f670928 D (S.w d) c * w982008 ^ 13
        = (o153732 D (S.w d) c * w982008 ^ 2) * (f670928 D (S.w d) c * w982008 ^ 2) * w982008 ^ 9 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = max (S.w d (v132842 D c 0 1)) (S.w d (v132842 D c 2 3)) * S.w d (v132842 D c 1 3) * w982008 ^ 9 := by
          rw [w922959, w973578]
      _ ≤ S.w d (v132842 D c 0 1) * S.w d (v132842 D c 1 3) * w982008 ^ 9 :=
          mul_le_mul_left (mul_le_mul_left (max_le le_rfl w286148) _) _
      _ = S.w d (v132842 D c 1 3 * (c 2 ^ 8 * c 3 * v132842 D c 0 1)) := by
          simp only [Valuation.map_mul, map_pow]
          rw [w306270, w360284]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = S.w d (w409785 D (S.δ d) c * c 2 ^ 14) := hT.symm
      _ = w982008 * S.w d (w409785 D (S.δ d) c) * w982008 ^ 13 := by
          simp only [Valuation.map_mul, map_pow]
          rw [w306270, w360284]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  ·
    have hN1 : S.w d (c 1) = w982008 := by
      rw [← w070265, hn, w682478, w306270, max_self, max_self, h, max_self]
    have w759487 : w104755 D (S.δ d) c * c 0 ^ 7 = m768693 D (S.δ d) c 0 ^ 2 +
        c 1 * c 2 * v132842 D c 1 3 * v132842 D c 2 3 + 0 := by
      rw [w104755, div_mul_cancel₀ _ (pow_ne_zero 7 hc0)]; ring
    have hA : S.w579066 (m768693 D (S.δ d) c 0 ^ 2) < S.w579066 (c 1 * c 2 * v132842 D c 1 3 * v132842 D c 2 3) := by
      simp only [Valuation.map_mul, map_pow]
      rw [w425033, w287166, w631490, w573381.2, w785542]
      exact w915461 w365311 w529567 w291740
    have hB : S.w579066 (0 : F) < S.w579066 (c 1 * c 2 * v132842 D c 1 3 * v132842 D c 2 3) := by
      rw [Valuation.map_zero]; exact lt_of_le_of_lt zero_le' hA
    have hT := w666101 S w759487 hA hB d
    have w286148 : S.w d (v132842 D c 0 1) ≤ S.w d (v132842 D c 2 3) :=
      w055759 (S.w d) hc1 h.ge w426862
    have w247376 : w743370 D (S.w d) (S.δ d) (w021641 0 c) = w982008 * S.w d (w104755 D (S.δ d) c) := by
      have hk : w021641 0 c = c := rfl
      have w918091 : S.w d (c 0) = n746359 (S.w d) c := by rw [w070265, ← hN1, w682478]
      rw [hk, w743370, if_pos w918091, w070265]
    refine le_trans ?_ (w309750 0)
    rw [w247376, ← mul_le_mul_iff_left₀ (pow_pos w098522 6)]
    calc o153732 D (S.w d) c * f670928 D (S.w d) c * w982008 ^ 6
        = (o153732 D (S.w d) c * w982008 ^ 2) * (f670928 D (S.w d) c * w982008 ^ 2) * w982008 ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = max (S.w d (v132842 D c 0 1)) (S.w d (v132842 D c 2 3)) * S.w d (v132842 D c 1 3) * w982008 ^ 2 := by
          rw [w922959, w973578]
      _ ≤ S.w d (v132842 D c 2 3) * S.w d (v132842 D c 1 3) * w982008 ^ 2 :=
          mul_le_mul_left (mul_le_mul_left (max_le w286148 le_rfl) _) _
      _ = S.w d (c 1 * c 2 * v132842 D c 1 3 * v132842 D c 2 3) := by
          simp only [Valuation.map_mul]
          rw [w306270, ← h, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = S.w d (w104755 D (S.δ d) c * c 0 ^ 7) := hT.symm
      _ = w982008 * S.w d (w104755 D (S.δ d) c) * w982008 ^ 6 := by
          simp only [Valuation.map_mul, map_pow]
          rw [w682478, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  ·
    have hN1 : S.w d (c 1) = w982008 := by
      rw [← w070265, hn, w682478, w306270, max_self, max_self, max_eq_left h.le]
    have w759487 : w409785 D (S.δ d) (w023256 c) * c 0 ^ 14 = c 2 ^ 7 * m768693 D (S.δ d) c 0 ^ 2 +
        v132842 D c 3 1 * (c 0 ^ 8 * c 1 * v132842 D c 2 3) + v132842 D c 3 1 * (v641011 c * c 2 * v132842 D c 3 1) := by
      have e : w409785 D (S.δ d) (w023256 c) = (c 2 ^ 7 * m768693 D (S.δ d) c 0 ^ 2 + v132842 D c 3 1 *
          (c 0 ^ 8 * c 1 * v132842 D c 2 3 + v641011 c * c 2 * v132842 D c 3 1)) / c 0 ^ 14 := by
        rw [w409785, w771587, ← w729057]; rfl
      rw [e, div_mul_cancel₀ _ (pow_ne_zero 14 hc0)]; ring
    have hA : S.w579066 (c 2 ^ 7 * m768693 D (S.δ d) c 0 ^ 2) <
        S.w579066 (v132842 D c 3 1 * (c 0 ^ 8 * c 1 * v132842 D c 2 3)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [hneg S.w579066 1 3, w459418, w425033, w287166, w631490, w573381.2, w785542]
      exact w628306 w365311 w529567 w291740
    have hB : S.w579066 (v132842 D c 3 1 * (v641011 c * c 2 * v132842 D c 3 1)) <
        S.w579066 (v132842 D c 3 1 * (c 0 ^ 8 * c 1 * v132842 D c 2 3)) := by
      simp only [Valuation.map_mul, map_pow]
      rw [hneg S.w579066 1 3, w459418, w425033, w287166, w573381.2]
      exact hlast
    have hT := w666101 S w759487 hA hB d
    have w286148 : S.w d (v132842 D c 0 1) ≤ S.w d (v132842 D c 2 3) :=
      w055759 (S.w d) hc1 h.le w426862
    have w247376 : w743370 D (S.w d) (S.δ d) (w021641 2 c) = w982008 * S.w d (w409785 D (S.δ d) (w023256 c)) := by
      have hk : w021641 2 c = w023256 c := rfl
      have w918091 : ¬ S.w d (w023256 c 0) = n746359 (S.w d) (w023256 c) := by
        rw [w619116, w070265, ← hN1]
        show ¬ S.w d (c 2) = S.w d (c 1)
        rw [w306270]; exact ne_of_lt h
      have h2' : S.w d (w023256 c 2) = n746359 (S.w d) (w023256 c) := by
        rw [w619116, w070265, ← hN1]
        exact w682478
      rw [hk, w743370, if_neg w918091, if_pos h2', w619116, w070265]
    refine le_trans ?_ (w309750 2)
    rw [w247376, ← mul_le_mul_iff_left₀ (pow_pos w098522 13)]
    calc o153732 D (S.w d) c * f670928 D (S.w d) c * w982008 ^ 13
        = (o153732 D (S.w d) c * w982008 ^ 2) * (f670928 D (S.w d) c * w982008 ^ 2) * w982008 ^ 9 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = max (S.w d (v132842 D c 0 1)) (S.w d (v132842 D c 2 3)) * S.w d (v132842 D c 1 3) * w982008 ^ 9 := by
          rw [w922959, w973578]
      _ ≤ S.w d (v132842 D c 2 3) * S.w d (v132842 D c 1 3) * w982008 ^ 9 :=
          mul_le_mul_left (mul_le_mul_left (max_le w286148 le_rfl) _) _
      _ = S.w d (v132842 D c 3 1 * (c 0 ^ 8 * c 1 * v132842 D c 2 3)) := by
          simp only [Valuation.map_mul, map_pow]
          rw [hneg (S.w d) 1 3, w682478, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = S.w d (w409785 D (S.δ d) (w023256 c) * c 0 ^ 14) := hT.symm
      _ = w982008 * S.w d (w409785 D (S.δ d) (w023256 c)) * w982008 ^ 13 := by
          simp only [Valuation.map_mul, map_pow]
          rw [w682478, hN1]
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem w137055 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) :
    c 3 * (v132842 D c 0 3 - v132842 D c 0 2) = c 0 * v132842 D c 2 3 - (c 2 - c 3) * v132842 D c 0 3 ∧
      c 3 * (v132842 D c 1 2 - v132842 D c 1 3) = (c 2 - c 3) * v132842 D c 1 3 - c 1 * v132842 D c 2 3 := by
  constructor <;> simp only [v132842] <;> ring

theorem w373493 {x y N M : Γ} (hx : x < N) (hy : y ≤ M) (hM : 0 < M) :
    x * y < N * M :=
  lt_of_le_of_lt (mul_le_mul' le_rfl hy) (mul_lt_mul_of_pos_right hx hM)

theorem w477049 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (N M : Γ) (h3 : v (c 3) = N) (h0 : v (c 0) < N)
    (h1 : v (c 1) < N) (h23 : v (c 2 - c 3) < N) (hM : ∀ i j, v (v132842 D c i j) ≤ M)
    (w254759 : v (v132842 D c 0 1) < M) (w237631 : v (v132842 D c 2 3) < M) (i j : Fin 4)
    (hij : v (v132842 D c i j) = M) : v (v132842 D c 0 2) = M ∨ v (v132842 D c 1 3) = M := by
  have hMp : 0 < M := lt_of_le_of_lt zero_le' w254759
  have hsym : ∀ i j, v (v132842 D c j i) = v (v132842 D c i j) := fun i j => by
    rw [show v132842 D c j i = -v132842 D c i j by simp only [v132842]; ring, Valuation.map_neg]
  have hdiag : ∀ i, v132842 D c i i = 0 := fun i => by simp only [v132842]; ring
  obtain ⟨r1, r2⟩ := w137055 D c
  have hlt : ∀ x y : F, v (c 3 * (x - y)) < N * M → v (x - y) < M := fun x y h => by
    rw [Valuation.map_mul, h3] at h; exact lt_of_mul_lt_mul_left h zero_le'
  have w973938 : v (v132842 D c 0 3 - v132842 D c 0 2) < M := hlt _ _ (by
    rw [r1]
    exact Valuation.map_sub_lt _
      (by rw [Valuation.map_mul]; exact w373493 h0 w237631.le hMp)
      (by rw [Valuation.map_mul]; exact w373493 h23 (hM 0 3) hMp))
  have w824796 : v (v132842 D c 1 2 - v132842 D c 1 3) < M := hlt _ _ (by
    rw [r2]
    exact Valuation.map_sub_lt _
      (by rw [Valuation.map_mul]; exact w373493 h23 (hM 1 3) hMp)
      (by rw [Valuation.map_mul]; exact w373493 h1 w237631.le hMp))
  have w177847 : v (v132842 D c 0 3) = M → v (v132842 D c 0 2) = M := fun h => by
    rw [← h]; exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, h]; exact w973938)
  have w903376 : v (v132842 D c 1 2) = M → v (v132842 D c 1 3) = M := fun h => by
    rw [← h]; exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, h]; exact w824796)
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij
  all_goals first
    | exact Or.inl hij | exact Or.inr hij
    | exact Or.inl (by rw [← hsym]; exact hij) | exact Or.inr (by rw [← hsym]; exact hij)
    | exact Or.inl (w177847 hij) | exact Or.inr (w903376 hij)
    | exact Or.inl (w177847 (by rw [← hsym]; exact hij))
    | exact Or.inr (w903376 (by rw [← hsym]; exact hij))
    | (exfalso; rw [hdiag, map_zero] at hij; exact absurd hij (ne_of_lt hMp))
    | (exfalso; exact absurd hij (ne_of_lt w254759)) | (exfalso; exact absurd hij (ne_of_lt w237631))
    | (exfalso; rw [hsym] at hij; exact absurd hij (ne_of_lt w254759))
    | (exfalso; rw [hsym] at hij; exact absurd hij (ne_of_lt w237631))

theorem w676660 {t e E n : Γ} (ht : t ≤ 1) (he : e ≤ 1)
    (w619423 : t ^ 2 * (e * E) ^ 2 < n * E) : e ^ 7 * max (t * (e * E)) (t ^ 3 * E) ^ 2 < E * n := by
  rw [mul_comm E n]
  refine lt_of_le_of_lt ?_ w619423
  rcases le_total (t * (e * E)) (t ^ 3 * E) with h | h
  · rw [max_eq_right h]
    have e1 : e ^ 7 * (t ^ 3 * E) ^ 2 = (e ^ 5 * t ^ 4) * (t ^ 2 * (e * E) ^ 2) := by
      simp only [mul_pow, ← pow_mul]
      rw [show e ^ 7 = e ^ 5 * e ^ 2 by rw [← pow_add],
        show t ^ (3 * 2) = t ^ 4 * t ^ 2 by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [e1]
    exact mul_le_of_le_one_left zero_le' (mul_le_one' (pow_le_one' he 5) (pow_le_one' ht 4))
  · rw [max_eq_left h, mul_pow, ← mul_assoc, mul_comm (e ^ 7)]
    rw [show t ^ 2 * e ^ 7 * (e * E) ^ 2 = e ^ 7 * (t ^ 2 * (e * E) ^ 2) by
      simp only [mul_comm, mul_left_comm, mul_assoc]]
    exact mul_le_of_le_one_left zero_le' (pow_le_one' he 7)

theorem w382088 {t e E n : Γ} (he : e ≤ 1) (w619423 : t ^ 2 * (e * E) ^ 2 < n * E) :
    t ^ 2 * e ^ 8 * E < n := by
  have h1 : t ^ 2 * e ^ 2 * E < n := by
    have e1 : t ^ 2 * (e * E) ^ 2 = t ^ 2 * e ^ 2 * E * E := by
      rw [mul_pow, sq E]; simp only [mul_comm, mul_left_comm, mul_assoc]
    rw [e1] at w619423
    exact lt_of_mul_lt_mul_right w619423 zero_le'
  refine lt_of_le_of_lt ?_ h1
  refine mul_le_mul' (mul_le_mul' le_rfl ?_) le_rfl
  exact pow_le_pow_right_of_le_one' he (by norm_num)

theorem w317410 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (δ : F → F) (c : Fin 4 → F) (d : S.Dir) (N e E n : Γ) (hN : 0 < N)
    (hE : 0 < E) (he : e ≤ 1) (h0 : S.w579066 (c 0) ≤ e * N) (h2 : S.w579066 (c 2) = N)
    (h3 : S.w579066 (c 3) = N)
    (hmi : S.w579066 (m768693 D δ c 2) ≤ max (S.w579066 2 * (e * E)) (S.w579066 2 ^ 3 * E) * N ^ 3)
    (hP : S.w579066 (v132842 D c 1 3) = E * N ^ 2) (hQ : S.w579066 (v132842 D c 0 1) = n * N ^ 2)
    (hB : S.w579066 (v641011 c) ≤ S.w579066 2 ^ 2 * e ^ 8 * N ^ 8)
    (w619423 : S.w579066 2 ^ 2 * (e * E) ^ 2 < n * E) :
    S.w d (w409785 D δ c) =
      S.w d (v132842 D c 1 3 * (c 2 ^ 8 * c 3 * v132842 D c 0 1)) / S.w d (c 2) ^ 14 := by
  have ht : S.w579066 2 ≤ 1 := S.small.le
  have hnum : w409785 D δ c = (c 0 ^ 7 * m768693 D δ c 2 ^ 2 + (v132842 D c 1 3 * (c 2 ^ 8 * c 3 * v132842 D c 0 1) +
      v132842 D c 1 3 * (v641011 c * c 0 * v132842 D c 1 3))) / c 2 ^ 14 := by
    simp only [w409785]; ring
  have hY : S.w579066 (v132842 D c 1 3 * (c 2 ^ 8 * c 3 * v132842 D c 0 1)) = E * N ^ 2 * (N ^ 11 * n) := by
    simp only [Valuation.map_mul, map_pow, hP, h2, h3, hQ]
    rw [show N ^ 11 = N ^ 8 * N * N ^ 2 by rw [← pow_succ, ← pow_add]]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have w530810 : 0 < E * N ^ 2 := mul_pos hE (pow_pos hN 2)
  have hX : S.w579066 (c 0 ^ 7 * m768693 D δ c 2 ^ 2) <
      S.w579066 (v132842 D c 1 3 * (c 2 ^ 8 * c 3 * v132842 D c 0 1)) := by
    rw [hY, Valuation.map_mul, map_pow, map_pow]
    have e1 : (e * N) ^ 7 * (max (S.w579066 2 * (e * E)) (S.w579066 2 ^ 3 * E) * N ^ 3) ^ 2 =
        e ^ 7 * max (S.w579066 2 * (e * E)) (S.w579066 2 ^ 3 * E) ^ 2 * N ^ 13 := by
      rw [mul_pow, mul_pow, ← pow_mul, show N ^ 13 = N ^ 7 * N ^ (3 * 2) by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    have e2 : E * N ^ 2 * (N ^ 11 * n) = E * n * N ^ 13 := by
      rw [show N ^ 13 = N ^ 2 * N ^ 11 by rw [← pow_add]]
      simp only [mul_comm, mul_left_comm, mul_assoc]
    calc S.w579066 (c 0) ^ 7 * S.w579066 (m768693 D δ c 2) ^ 2
        ≤ (e * N) ^ 7 * (max (S.w579066 2 * (e * E)) (S.w579066 2 ^ 3 * E) * N ^ 3) ^ 2 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le' h0 7) (pow_le_pow_left₀ zero_le' hmi 2)
      _ < E * N ^ 2 * (N ^ 11 * n) := by
          rw [e1, e2]
          exact mul_lt_mul_of_pos_right (w676660 ht he w619423) (pow_pos hN 13)
  have w512847 : S.w579066 (v132842 D c 1 3 * (v641011 c * c 0 * v132842 D c 1 3)) <
      S.w579066 (v132842 D c 1 3 * (c 2 ^ 8 * c 3 * v132842 D c 0 1)) := by
    rw [hY, Valuation.map_mul, hP]
    refine mul_lt_mul_of_pos_left ?_ w530810
    rw [Valuation.map_mul, Valuation.map_mul, hP]
    have hx0 : S.w579066 (c 0) ≤ N := le_trans h0 (mul_le_of_le_one_left zero_le' he)
    calc S.w579066 (v641011 c) * S.w579066 (c 0) * (E * N ^ 2) ≤ S.w579066 (v641011 c) * (N * (E * N ^ 2)) := by
          rw [mul_assoc]; exact mul_le_mul' le_rfl (mul_le_mul' hx0 le_rfl)
      _ ≤ S.w579066 2 ^ 2 * e ^ 8 * N ^ 8 * (N * (E * N ^ 2)) :=
          mul_le_mul' hB le_rfl
      _ = S.w579066 2 ^ 2 * e ^ 8 * E * N ^ 11 := by
          rw [show N ^ 11 = N ^ 8 * N * N ^ 2 by rw [← pow_succ, ← pow_add]]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ < N ^ 11 * n := by
          rw [mul_comm (N ^ 11)]
          exact mul_lt_mul_of_pos_right (w382088 he w619423) (pow_pos hN 11)
  have w660390 := w101069 S hX d
  have w675658 := w101069 S w512847 d
  have w079372 := Valuation.map_add_eq_of_lt_left (S.w d) w675658
  rw [hnum, Valuation.map_div, map_pow, Valuation.map_add_eq_of_lt_right _ (by rw [w079372]; exact w660390),
    w079372]

theorem w225158 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : m768693 D δ (w021641 1 c) 2 = -m768693 D δ c 3 := by
  simp [m768693, v015178, Matrix.det_fin_three, w021641, Fin.succAbove]
  ring

theorem w375287 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (c : Fin 4 → F) (hc : w897359 D c) (k : Fin 4) (d : S.Dir) (x : Γ)
    (h : w544947 D S.w579066 S.δ0 c k ≤ S.w579066 2 * x) :
    S.w579066 (m768693 D (S.δ d) c k) ≤
      max (S.w579066 2 * x) (S.w579066 2 ^ 3 * f670928 D S.w579066 c) * n746359 S.w579066 c ^ 3 := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hB := w110778 D S.w579066 S.δ0 (S.δ d) φ c (fun i => hφ (c i)) k
  have hN : 0 < n746359 S.w579066 c := lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hc.ne 0))
    (Finset.le_sup (f := fun i => S.w579066 (c i)) (Finset.mem_univ 0))
  have w376869 : S.w579066 8 = S.w579066 2 ^ 3 := by rw [← map_pow]; norm_num
  have h0 : S.w579066 (m768693 D S.δ0 c k) ≤ S.w579066 2 * x * n746359 S.w579066 c ^ 3 := by
    rw [w544947, div_le_iff₀ (pow_pos hN 3)] at h; exact h
  rw [w376869, ← mul_assoc] at hB
  have e : m768693 D (S.δ d) c k = m768693 D S.δ0 c k + (m768693 D (S.δ d) c k - m768693 D S.δ0 c k) := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · exact le_trans h0 (mul_le_mul' (le_max_left _ _) le_rfl)
  · exact le_trans hB (mul_le_mul' (le_max_right _ _) le_rfl)

theorem w530417 (N M p : Γ) (hN : N ≠ 0) :
    p / N ^ 2 * (M / N ^ 2) = N * (M * (N ^ 8 * N * p) / N ^ 14) := by
  rw [div_mul_div_comm, mul_div_assoc', div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hN)
    (pow_ne_zero _ hN)) (pow_ne_zero _ hN)]
  rw [show N ^ 14 = N * (N ^ 8 * N) * (N ^ 2 * N ^ 2) by
    rw [← pow_succ, ← pow_succ', ← pow_add, ← pow_add]]
  simp only [mul_comm, mul_left_comm, mul_assoc]

theorem w876981 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (c : Fin 4 → F) (hc : w897359 D c)
    (hem : e721402 S.w579066 c < 1) (hpn : w153357 D S.w579066 c < e721402 S.w579066 c * f670928 D S.w579066 c)
    (hnb : o097893 S.w579066 c ≤ S.w579066 4 * e721402 S.w579066 c ^ 8) (h23 : S.w579066 (v132842 D c 2 3) < S.w579066 (v132842 D c 0 1))
    (hmi : w544947 D S.w579066 S.δ0 c 2 ≤ S.w579066 2 * (e721402 S.w579066 c * f670928 D S.w579066 c) ∧
      w544947 D S.w579066 S.δ0 c 3 ≤ S.w579066 2 * (e721402 S.w579066 c * f670928 D S.w579066 c))
    (w619423 : S.w579066 4 * (e721402 S.w579066 c * f670928 D S.w579066 c) ^ 2 < o153732 D S.w579066 c * f670928 D S.w579066 c) (d : S.Dir) :
    o153732 D (S.w d) c * f670928 D (S.w d) c ≤ w130820 D (S.w d) (S.δ d) c := by
  have w689533 := hc.ne 3
  obtain ⟨h3, w999239⟩ := w356392 S c hc hem
  obtain ⟨N, hN⟩ : ∃ N, n746359 S.w579066 c = N := ⟨_, rfl⟩
  have w595136 : N ≠ 0 := by rw [← hN, ← h3]; exact (Valuation.ne_zero_iff _).mpr w689533
  have w291740 : 0 < N := lt_of_le_of_ne zero_le' (Ne.symm w595136)
  rw [hN] at h3
  obtain ⟨e, he⟩ : ∃ e, e721402 S.w579066 c = e := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, f670928 D S.w579066 c = E := ⟨_, rfl⟩
  have w293259 : max (S.w579066 (c 0)) (S.w579066 (c 1)) = e * N := by
    rw [← he, e721402, hN, div_mul_cancel₀ _ w595136]
  rw [he, hE] at hpn hmi w619423
  rw [he] at hnb hem
  have h0 : S.w579066 (c 0) ≤ e * N := w293259 ▸ le_max_left _ _
  have h1 : S.w579066 (c 1) ≤ e * N := w293259 ▸ le_max_right _ _
  have heN : e * N < N := mul_lt_of_lt_one_left w291740 hem
  have w729057 : c 2 ^ 8 - c 3 ^ 8 = v641011 c := by simp only [v641011]; linear_combination (-1 : F) * hc.eq
  have h4 : S.w579066 4 = S.w579066 2 ^ 2 := by rw [← map_pow]; norm_num
  have hB : S.w579066 (v641011 c) ≤ S.w579066 2 ^ 2 * e ^ 8 * N ^ 8 := by
    rw [o097893, hN, div_le_iff₀ (pow_pos w291740 8), h4] at hnb; exact hnb
  have hB1 : S.w579066 (v641011 c) < N ^ 8 := lt_of_le_of_lt hB (mul_lt_of_lt_one_left (pow_pos w291740 8)
      (lt_of_le_of_lt (mul_le_of_le_one_right zero_le' (pow_le_one' hem.le 8))
        (pow_lt_one₀ zero_le' S.small (by norm_num))))
  have w400025 : S.w579066 (c 2) ≤ N := by
    rw [← hN]; exact Finset.le_sup (f := fun i => S.w579066 (c i)) (Finset.mem_univ 2)
  obtain ⟨h2, -, w054849⟩ := w952706 S.w579066 S.small (c 2) (c 3) N w689533
    (by rw [h3, max_eq_right w400025]) (by rw [w729057]; exact hB1)
  have hsub : S.w579066 (c 2 - c 3) < S.w579066 (c 3) := w475517 S.w579066 _ _ w689533 w054849
  obtain ⟨r, -, hr⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D c q.1 q.2))
  have w646646 : S.w579066 (v132842 D c r.1 r.2) = E * N ^ 2 := by
    rw [← hE, f670928, hr, hN, div_mul_cancel₀ _ (pow_ne_zero 2 w595136)]
  have w443210 : ∀ i j, S.w579066 (v132842 D c i j) ≤ E * N ^ 2 := fun i j => by
    rw [← w646646]
    exact (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D c q.1 q.2))
      (Finset.mem_univ (i, j))).trans_eq hr
  obtain ⟨n, hn⟩ : ∃ n, w153357 D S.w579066 c = n := ⟨_, rfl⟩
  have hQ : S.w579066 (v132842 D c 0 1) = n * N ^ 2 := by
    rw [← hn, w153357, hN, div_mul_cancel₀ _ (pow_ne_zero 2 w595136)]
  have hnn : o153732 D S.w579066 c = n := by rw [o153732, max_eq_left h23.le, ← hn, w153357]
  rw [hnn, h4] at w619423
  rw [hn] at hpn
  have w655835 : 0 < E := by
    have hpos := lt_of_lt_of_le ((Valuation.pos_iff _).mpr (hc.w727026 0 1 (by decide))) (w443210 0 1)
    refine lt_of_le_of_ne zero_le' fun h => ?_
    rw [← h, zero_mul] at hpos
    exact lt_irrefl _ hpos
  have w298922 : S.w579066 (v132842 D c 0 1) < S.w579066 (v132842 D c r.1 r.2) := by
    rw [hQ, w646646]
    exact mul_lt_mul_of_pos_right (lt_of_lt_of_le hpn (mul_le_of_le_one_left zero_le' hem.le))
      (pow_pos w291740 2)
  have w579870 : S.w d (c 0) < n746359 (S.w d) c := by
    rw [← w999239 d]; exact w101069 S (by rw [h3]; exact lt_of_le_of_lt h0 heN) d
  have w110546 : S.w d (c 1) < n746359 (S.w d) c := by
    rw [← w999239 d]; exact w101069 S (by rw [h3]; exact lt_of_le_of_lt h1 heN) d
  have w469865 : S.w d (c 2) = n746359 (S.w d) c := by
    rw [← w999239 d]; exact Valuation.map_eq_of_sub_lt _ (w101069 S hsub d)
  have w485261 : S.w d (c 2 - c 3) < n746359 (S.w d) c := by rw [← w999239 d]; exact w101069 S hsub d
  obtain ⟨w293067, -, hrd⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.w d (v132842 D c q.1 q.2))
  have w758374 : ∀ i j, S.w d (v132842 D c i j) ≤ S.w d (v132842 D c w293067.1 w293067.2) := fun i j =>
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (v132842 D c q.1 q.2))
      (Finset.mem_univ (i, j))).trans_eq hrd
  have w682478 : S.w d (v132842 D c 0 1) < S.w d (v132842 D c w293067.1 w293067.2) :=
    lt_of_lt_of_le (w101069 S w298922 d) (w758374 _ _)
  have w709151 : S.w d (v132842 D c 2 3) < S.w d (v132842 D c 0 1) := w101069 S h23 d
  have w394419 := w477049 D (S.w d) c _ _ (w999239 d) w579870 w110546 w485261 w758374 w682478
    (w709151.trans w682478) w293067.1 w293067.2 rfl
  have w491845 : ∀ i j, S.w d (v132842 D c i j) = S.w d (v132842 D c w293067.1 w293067.2) →
      S.w579066 (v132842 D c i j) = E * N ^ 2 := by
    intro i j h
    refine le_antisymm (w443210 i j) (not_lt.mp fun hlt => ?_)
    rw [← w646646] at hlt
    have := lt_of_lt_of_le (w101069 S hlt d) (w758374 _ _)
    rw [h] at this
    exact lt_irrefl _ this
  have w098522 : n746359 (S.w d) c ≠ 0 := by
    rw [← w999239 d]; exact (Valuation.ne_zero_iff _).mpr w689533
  have w356344 : ∀ k, w544947 D S.w579066 S.δ0 c k ≤ S.w579066 2 * (e * E) →
      S.w579066 (m768693 D (S.δ d) c k) ≤ max (S.w579066 2 * (e * E)) (S.w579066 2 ^ 3 * E) * N ^ 3 := by
    intro k hk
    have := w375287 S c hc k d _ hk
    rwa [hE, hN] at this
  rw [o153732, max_eq_left w709151.le, f670928, hrd]
  rcases w394419 with w069339 | w692786
  · have hk : w743370 D (S.w d) (S.δ d) (w021641 1 c) ≤ w130820 D (S.w d) (S.δ d) c :=
      Finset.le_sup (f := fun k => w743370 D (S.w d) (S.δ d) (w021641 k c)) (Finset.mem_univ 1)
    refine le_trans (le_of_eq ?_) hk
    rw [w417431, w601086, w581031]
    split_ifs with ha hb
    · exact absurd (show S.w d (c 1) = n746359 (S.w d) c from ha) (ne_of_lt w110546)
    · have hm : S.w579066 (m768693 D (S.δ d) (w021641 1 c) 2) ≤
          max (S.w579066 2 * (e * E)) (S.w579066 2 ^ 3 * E) * N ^ 3 := by
        rw [w225158, Valuation.map_neg]; exact w356344 3 hmi.2
      have hQ' : S.w579066 (v132842 D (w021641 1 c) 0 1) = n * N ^ 2 := by
        show S.w579066 (v132842 D c 1 0) = _
        rw [← hQ, show v132842 D c 1 0 = -v132842 D c 0 1 by simp only [v132842]; ring, Valuation.map_neg]
      have hB' : S.w579066 (v641011 (w021641 1 c)) ≤ S.w579066 2 ^ 2 * e ^ 8 * N ^ 8 := by
        show S.w579066 (c 1 ^ 8 - c 0 ^ 8) ≤ _
        rw [show c 1 ^ 8 - c 0 ^ 8 = -v641011 c by simp only [v641011]; ring, Valuation.map_neg]
        exact hB
      rw [w317410 S (S.δ d) (w021641 1 c) d N e E n w291740 w655835 hem.le h1 h3 h2 hm
        (w491845 0 2 w069339) hQ' hB' w619423]
      have w188036 : S.w d (v132842 D (w021641 1 c) 1 3) = S.w d (v132842 D c w293067.1 w293067.2) := w069339
      have w137746 : S.w d (v132842 D (w021641 1 c) 0 1) = S.w d (v132842 D c 0 1) := by
        show S.w d (v132842 D c 1 0) = _
        rw [show v132842 D c 1 0 = -v132842 D c 0 1 by simp only [v132842]; ring, Valuation.map_neg]
      have e2 : S.w d (w021641 1 c 2) = n746359 (S.w d) c := w999239 d
      have w694113 : S.w d (w021641 1 c 3) = n746359 (S.w d) c := w469865
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, w188036, w137746, e2, w694113]
      exact w530417 _ _ _ w098522
    · exact absurd (show S.w d (c 3) = n746359 (S.w d) c from w999239 d) hb
  · have hk : w743370 D (S.w d) (S.δ d) (w021641 0 c) ≤ w130820 D (S.w d) (S.δ d) c :=
      Finset.le_sup (f := fun k => w743370 D (S.w d) (S.δ d) (w021641 k c)) (Finset.mem_univ 0)
    have w532320 : w743370 D (S.w d) (S.δ d) c ≤ w130820 D (S.w d) (S.δ d) c := hk
    refine le_trans (le_of_eq ?_) w532320
    rw [w417431, w601086]
    split_ifs with ha hb
    · exact absurd ha (ne_of_lt w579870)
    · rw [w317410 S (S.δ d) c d N e E n w291740 w655835 hem.le h0 h2 h3 (w356344 2 hmi.1)
        (w491845 1 3 w692786) hQ hB w619423]
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, w692786, w469865, w999239 d]
      exact w530417 _ _ _ w098522

theorem w672531 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (i j k : Fin 4) :
    c i * v132842 D c j k - c j * v132842 D c i k + c k * v132842 D c i j = 0 := by
  simp only [v132842]; ring

theorem w646544 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Valuation F Γ) (c : Fin 4 → F) (i j : Fin 4) :
    u (v132842 D c j i) = u (v132842 D c i j) := by
  rw [show v132842 D c j i = -v132842 D c i j by simp only [v132842]; ring, Valuation.map_neg]

theorem w368074 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (i : Fin 4) : v132842 D c i i = 0 := by
  simp only [v132842]; ring

theorem w262784 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Valuation F Γ) (c : Fin 4 → F) (X : Γ)
    (w254759 : u (v132842 D c 0 1) ≤ X) (h12 : u (v132842 D c 1 2) ≤ X) (h13 : u (v132842 D c 1 3) ≤ X)
    (h23 : u (v132842 D c 2 3) ≤ X) (w574193 : u (v132842 D c 0 2) ≤ X) (w214862 : u (v132842 D c 0 3) ≤ X) :
    ∀ q : Fin 4 × Fin 4, u (v132842 D c q.1 q.2) ≤ X := by
  have w221939 : ∀ i j, u (v132842 D c j i) = u (v132842 D c i j) := w646544 D u c
  have hd : ∀ i, u (v132842 D c i i) ≤ X := fun i => by rw [w368074]; simp
  rintro ⟨i, j⟩
  fin_cases i <;> fin_cases j
  all_goals first
    | exact hd _
    | exact w254759 | exact w574193 | exact w214862 | exact h12 | exact h13 | exact h23
    | exact (w221939 0 1).trans_le w254759 | exact (w221939 0 2).trans_le w574193
    | exact (w221939 0 3).trans_le w214862 | exact (w221939 1 2).trans_le h12
    | exact (w221939 1 3).trans_le h13 | exact (w221939 2 3).trans_le h23

theorem w254767 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hm : 0 < e721402 w c) (hE : 0 < f670928 D w c)
    (w845670 : w211410 D w δ c ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2) :
    o097893 w c ≤ w 4 * e721402 w c ^ 8 := by
  have hpos : p531163 D w c ≤ w211410 D w δ c := by
    unfold w211410; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  by_contra hb
  rw [not_le] at hb
  have w055743 : 0 < o097893 w c := lt_of_le_of_lt zero_le' hb
  simp only [p531163] at hpos
  rw [max_eq_left hb.le] at hpos
  have key : f670928 D w c ^ 4 * o097893 w c ^ 2 ≤
      (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2 * (e721402 w c ^ 4 * o097893 w c) := by
    rw [← div_le_iff₀ (mul_pos (pow_pos hm 4) w055743)]
    exact le_trans hpos w845670
  have : f670928 D w c ^ 4 * o097893 w c ^ 2 < f670928 D w c ^ 4 * o097893 w c ^ 2 := by
    calc f670928 D w c ^ 4 * o097893 w c ^ 2
        ≤ (w 2 * (e721402 w c * f670928 D w c) ^ 2) ^ 2 * (e721402 w c ^ 4 * o097893 w c) := key
      _ = (w 4 * e721402 w c ^ 8) * f670928 D w c ^ 4 * o097893 w c := by
          rw [h4]; simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
      _ < o097893 w c * f670928 D w c ^ 4 * o097893 w c := by
          refine mul_lt_mul_of_pos_right ?_ w055743
          exact mul_lt_mul_of_pos_right hb (pow_pos hE 4)
      _ = f670928 D w c ^ 4 * o097893 w c ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  exact lt_irrefl _ this

theorem w418317 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    w409785 D δ (w021641 1 c) = (-(v132842 D c 0 2 * (c 3 ^ 8 * c 2 * v132842 D c 0 1)) +
      (c 1 ^ 7 * m768693 D δ c 3 ^ 2 - v132842 D c 0 2 * (v641011 c * c 1 * v132842 D c 0 2))) / c 3 ^ 14 := by
  have hmi : m768693 D δ (w021641 1 c) 2 = -m768693 D δ c 3 := by
    simp only [m768693, v015178, Matrix.det_fin_three, Matrix.of_apply, w021641, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    ring
  rw [w409785, hmi]
  simp only [w021641, v641011, v132842]
  simp
  ring

theorem w106008 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    w104755 D δ (w021641 3 c) = (m768693 D δ c 3 ^ 2 + c 2 * c 1 * v132842 D c 0 2 * v132842 D c 0 1) / c 3 ^ 7 := by
  have hmi : m768693 D δ (w021641 3 c) 0 = -m768693 D δ c 3 := by
    simp only [m768693, v015178, Matrix.det_fin_three, Matrix.of_apply, w021641, Function.comp_apply]
    simp [Fin.succAbove, Fin.lt_def]
    ring
  rw [w104755, hmi]
  simp only [w021641, v132842]
  simp
  ring

theorem w944124 (hR : v667774) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (c : Fin 4 → F) (hc : w897359 D c)
    (hem : e721402 S.w579066 c < 1) (hq : w022940 D S.w579066 S.δ0 c)
    (w845670 : w211410 D S.w579066 S.δ0 c ≤ (S.w579066 2 * (e721402 S.w579066 c * f670928 D S.w579066 c) ^ 2) ^ 2)
    (w619423 : S.w579066 4 * (e721402 S.w579066 c * f670928 D S.w579066 c) ^ 2 < o153732 D S.w579066 c * f670928 D S.w579066 c)
    (h13 : S.w579066 (v132842 D c 1 3) < f670928 D S.w579066 c * n746359 S.w579066 c ^ 2) (d : S.Dir)
    (w528665 : w022940 D (S.w d) (S.δ d) c)
    (hd : ¬ w211410 D (S.w d) (S.δ d) c ≤ (S.w d 2 * (e721402 (S.w d) c * f670928 D (S.w d) c) ^ 2) ^ 2) :
    o153732 D (S.w d) c * f670928 D (S.w d) c ≤ w130820 D (S.w d) (S.δ d) c := by
  have := w924468 (K := K) (F := F)
  have w713276 : ∀ i, c i ≠ 0 := hc.ne
  have hpos : ∀ (u : Valuation F Γ) {x : F}, x ≠ 0 → 0 < u x :=
    fun u x hx => (Valuation.pos_iff _).mpr hx
  obtain ⟨h3, w658379⟩ := w356392 S c hc hem
  have h2 : S.w579066 2 < 1 := S.small
  obtain ⟨N, hN⟩ : ∃ N, n746359 S.w579066 c = N := ⟨_, rfl⟩
  rw [hN] at h3
  have w291740 : 0 < N := h3 ▸ hpos _ (w713276 3)
  have w595136 : N ≠ 0 := w291740.ne'
  have hle : ∀ i, S.w579066 (c i) ≤ N := fun i =>
    hN ▸ Finset.le_sup (f := fun i => S.w579066 (c i)) (Finset.mem_univ i)
  obtain ⟨μ, hμ⟩ : ∃ μ, max (S.w579066 (c 0)) (S.w579066 (c 1)) = μ := ⟨_, rfl⟩
  have w057628 : e721402 S.w579066 c = μ / N := by rw [e721402, hN, hμ]
  have w889844 : μ < N := by have h := hem; rwa [w057628, div_lt_one₀ w291740] at h
  have hμp : 0 < μ := hμ ▸ lt_of_lt_of_le (hpos _ (w713276 0)) (le_max_left _ _)
  obtain ⟨E, hE⟩ : ∃ E, (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D c q.1 q.2)) = E :=
    ⟨_, rfl⟩
  have w822471 : f670928 D S.w579066 c = E / N ^ 2 := by rw [f670928, hN, hE]
  have w283635 : ∀ i j, S.w579066 (v132842 D c i j) ≤ E := fun i j => hE ▸
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D c q.1 q.2)) (Finset.mem_univ (i, j))
  have w655835 : 0 < E := lt_of_lt_of_le (hpos _ (hc.w727026 0 2 (by decide))) (w283635 0 2)
  have hN2 : 0 < N ^ 2 := pow_pos w291740 2
  have hbe : S.w579066 (v641011 c) ≤ S.w579066 4 * μ ^ 8 := by
    have h := w254767 D S.w579066 S.δ0 c (by rw [w057628]; exact div_pos hμp w291740)
      (by rw [w822471]; exact div_pos w655835 hN2) w845670
    rw [o097893, hN, w057628] at h
    field_simp at h

    exact h
  have h4 : S.w579066 4 < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, Valuation.map_mul]
    calc S.w579066 2 * S.w579066 2 ≤ S.w579066 2 * 1 := mul_le_mul' le_rfl h2.le
      _ = S.w579066 2 := mul_one _
      _ < 1 := h2
  have w336380 : 0 < S.w579066 4 := hpos _ (by norm_num)
  have w169171 : S.w579066 (v641011 c) < μ ^ 8 := lt_of_le_of_lt hbe (by
    calc S.w579066 4 * μ ^ 8 < 1 * μ ^ 8 := mul_lt_mul_of_pos_right h4 (pow_pos hμp 8)
      _ = μ ^ 8 := one_mul _)
  obtain ⟨w334027, w521642, -⟩ := w952706 S.w579066 h2 (c 0) (c 1) μ (w713276 1) hμ w169171
  have w026128 : c 2 ^ 8 - c 3 ^ 8 = v641011 c := by
    simp only [v641011]; linear_combination (-1 : F) * hc.eq
  have w117899 : S.w579066 (v641011 c) < N ^ 8 := lt_trans w169171 (pow_lt_pow_left₀ w889844 zero_le (by norm_num))
  have w676891 : max (S.w579066 (c 2)) (S.w579066 (c 3)) = N := by rw [h3]; exact max_eq_right (hle 2)
  obtain ⟨w287166, -, -⟩ :=
    w952706 S.w579066 h2 (c 2) (c 3) N (w713276 3) w676891 (by rw [w026128]; exact w117899)
  have w489504 := hq
  rw [w022940, if_pos hem] at w489504
  have w540419 : S.w579066 (v132842 D c 0 1) < E := by
    have h := lt_of_lt_of_le w489504.1
      (le_of_le_of_eq (mul_le_mul' hem.le le_rfl) (one_mul (f670928 D S.w579066 c)))
    rw [w153357, hN, w822471] at h
    field_simp at h
    exact h
  have w899519 : S.w579066 (v132842 D c 1 3) < E := by
    rw [w822471, hN, div_mul_cancel₀ _ hN2.ne'] at h13; exact h13
  have w529567 : S.w579066 4 * μ ^ 2 * E <
      max (S.w579066 (v132842 D c 0 1)) (S.w579066 (v132842 D c 2 3)) * N ^ 2 := by
    have h := w619423
    rw [w057628, w822471, o153732, hN] at h
    field_simp at h

    rwa [mul_comm (N ^ 2)] at h
  have w298922 : 0 < S.w579066 (v132842 D c 0 1) := hpos _ (hc.w727026 0 1 (by decide))
  have hI2 := w783441 D c hc.eq
  have h23 : S.w579066 (v132842 D c 2 3) < S.w579066 (v132842 D c 0 1) := by
    by_contra w112245
    rw [not_lt] at w112245
    rw [max_eq_right w112245] at w529567
    have w237631 : 0 < S.w579066 (v132842 D c 2 3) := lt_of_lt_of_le w298922 w112245
    have hL : S.w579066 (c 2 ^ 7 * c 1 * v132842 D c 2 3) = N ^ 7 * μ * S.w579066 (v132842 D c 2 3) := by
      rw [Valuation.map_mul, Valuation.map_mul, map_pow, w287166, w521642]
    have hA : S.w579066 (c 0 ^ 7 * c 3 * v132842 D c 0 1) < N ^ 7 * μ * S.w579066 (v132842 D c 2 3) := by
      rw [Valuation.map_mul, Valuation.map_mul, map_pow, w334027, h3]
      calc μ ^ 7 * N * S.w579066 (v132842 D c 0 1) ≤ μ ^ 7 * N * S.w579066 (v132842 D c 2 3) := mul_le_mul' le_rfl w112245
        _ < N ^ 7 * μ * S.w579066 (v132842 D c 2 3) := by
          apply mul_lt_mul_of_pos_right _ w237631
          calc μ ^ 7 * N = μ ^ 6 * (μ * N) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
            _ < N ^ 6 * (μ * N) := mul_lt_mul_of_pos_right
                (pow_lt_pow_left₀ w889844 zero_le (by norm_num)) (mul_pos hμp w291740)
            _ = N ^ 7 * μ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hB : S.w579066 (v641011 c * v132842 D c 1 3) ≤ S.w579066 4 * μ ^ 8 * E := by
      rw [Valuation.map_mul]; exact mul_le_mul' hbe (w283635 1 3)
    have hsum : c 2 ^ 7 * c 1 * v132842 D c 2 3 = c 0 ^ 7 * c 3 * v132842 D c 0 1 + v641011 c * v132842 D c 1 3 := by
      linear_combination hI2
    have hL2 : N ^ 7 * μ * S.w579066 (v132842 D c 2 3) ≤ S.w579066 4 * μ ^ 8 * E := by
      have h := Valuation.map_add S.w579066 (c 0 ^ 7 * c 3 * v132842 D c 0 1) (v641011 c * v132842 D c 1 3)
      rw [← hsum, hL] at h
      rcases le_max_iff.mp h with h | h
      · exact absurd h (not_le.mpr hA)
      · exact le_trans h hB
    have hX : S.w579066 4 * μ ^ 2 * E * (N ^ 5 * μ) < S.w579066 4 * μ ^ 2 * E * μ ^ 6 := by
      calc S.w579066 4 * μ ^ 2 * E * (N ^ 5 * μ) < S.w579066 (v132842 D c 2 3) * N ^ 2 * (N ^ 5 * μ) :=
            mul_lt_mul_of_pos_right w529567 (mul_pos (pow_pos w291740 5) hμp)
        _ = N ^ 7 * μ * S.w579066 (v132842 D c 2 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ S.w579066 4 * μ ^ 8 * E := hL2
        _ = S.w579066 4 * μ ^ 2 * E * μ ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hY : μ ^ 6 < N ^ 5 * μ := by
      calc μ ^ 6 = μ ^ 5 * μ := pow_succ _ _
        _ < N ^ 5 * μ := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ w889844 zero_le (by norm_num)) hμp
    exact absurd (lt_of_mul_lt_mul_left hX zero_le) (not_lt.mpr hY.le)
  rw [max_eq_left h23.le] at w529567
  have w816033 : S.w579066 (v132842 D c 2 3) < E := h23.trans w540419
  have w719032 : S.w579066 (v132842 D c 1 2) < E := by
    have e : c 3 * v132842 D c 1 2 = c 2 * v132842 D c 1 3 - c 1 * v132842 D c 2 3 := by
      linear_combination w672531 D c 1 2 3
    have h : S.w579066 (c 3 * v132842 D c 1 2) < N * E := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [Valuation.map_mul, w287166]; exact mul_lt_mul_of_pos_left w899519 w291740
      · rw [Valuation.map_mul, w521642]
        calc μ * S.w579066 (v132842 D c 2 3) ≤ N * S.w579066 (v132842 D c 2 3) := mul_le_mul' w889844.le le_rfl
          _ < N * E := mul_lt_mul_of_pos_left w816033 w291740
    rw [Valuation.map_mul, h3] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have w923769 : S.w579066 (c 2 * v132842 D c 0 3 - c 3 * v132842 D c 0 2) < N * E := by
    have e : c 2 * v132842 D c 0 3 - c 3 * v132842 D c 0 2 = c 0 * v132842 D c 2 3 := by
      linear_combination -(w672531 D c 0 2 3)
    rw [e, Valuation.map_mul, w334027]
    calc μ * S.w579066 (v132842 D c 2 3) ≤ N * S.w579066 (v132842 D c 2 3) := mul_le_mul' w889844.le le_rfl
      _ < N * E := mul_lt_mul_of_pos_left w816033 w291740
  have w610344 : S.w579066 (v132842 D c 0 2) = E := by
    rcases (w283635 0 3).lt_or_eq with w978360 | w904125
    · rcases (w283635 0 2).lt_or_eq with w605722 | w747384
      · exfalso
        obtain ⟨X, hX⟩ : ∃ X, max (max (S.w579066 (v132842 D c 0 1)) (S.w579066 (v132842 D c 1 2)))
            (max (S.w579066 (v132842 D c 1 3)) (max (S.w579066 (v132842 D c 2 3))
              (max (S.w579066 (v132842 D c 0 2)) (S.w579066 (v132842 D c 0 3))))) = X := ⟨_, rfl⟩
        have hXE : X < E := hX ▸ max_lt (max_lt w540419 w719032)
          (max_lt w899519 (max_lt w816033 (max_lt w605722 w978360)))
        have hs : E ≤ X := hE ▸ Finset.sup_le fun q _ => w262784 D S.w579066 c X
          (hX ▸ le_max_of_le_left (le_max_left _ _)) (hX ▸ le_max_of_le_left (le_max_right _ _))
          (hX ▸ le_max_of_le_right (le_max_left _ _))
          (hX ▸ le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
          (hX ▸ le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
          (hX ▸ le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))) q
        exact lt_irrefl _ (lt_of_le_of_lt hs hXE)
      · exact w747384
    · have h1 : S.w579066 (c 2 * v132842 D c 0 3) = N * E := by rw [Valuation.map_mul, w287166, w904125]
      have h2' := Valuation.map_eq_of_sub_lt S.w579066 (x :=     c 2 * v132842 D c 0 3) (y := c 3 * v132842 D c 0 2)
        (by rw [h1, ← Valuation.map_neg, neg_sub]; exact         w923769)
      rw [Valuation.map_mul, h3, h1] at h2'
      exact mul_left_cancel₀ w595136 h2'

  have w469865 : S.w d 2 < 1 := by rw [w380287]; exact S.small
  obtain ⟨w982008, w070265⟩ : ∃ w982008, n746359 (S.w d) c = w982008 := ⟨_, rfl⟩
  have w047397 : S.w d (c 3) = w982008 := (w658379 d).trans w070265
  have w583704 : 0 < w982008 := w047397 ▸ hpos _ (w713276 3)
  have w202375 : ∀ i, S.w d (c i) ≤ w982008 := fun i =>
    w070265 ▸ Finset.le_sup (f := fun i => S.w d (c i)) (Finset.mem_univ i)
  have w578439 : S.w d (c 2 ^ 8 - c 3 ^ 8) < w982008 ^ 8 := by
    rw [← w047397, ← map_pow]
    apply w101069 S _ d
    rw [w026128, map_pow, h3]; exact w117899
  obtain ⟨w682118, -, -⟩ := w952706 (S.w d) w469865 (c 2) (c 3) w982008 (w713276 3)
    (by rw [w047397]; exact max_eq_right (w202375 2)) w578439
  have w477685 : S.w d (c 1) < w982008 := by
    rw [← w047397]; apply w101069 S _ d; rw [w521642, h3]; exact w889844
  have w682478 : S.w d (v132842 D c 0 1) < S.w d (v132842 D c 0 2) := w101069 S (w540419.trans_eq w610344.symm) d
  have w352185 : S.w d (v132842 D c 1 2) < S.w d (v132842 D c 0 2) := w101069 S (w719032.trans_eq w610344.symm) d
  have w347549 : S.w d (v132842 D c 1 3) < S.w d (v132842 D c 0 2) := w101069 S (w899519.trans_eq w610344.symm) d
  have w306270 : S.w d (v132842 D c 2 3) < S.w d (v132842 D c 0 2) := w101069 S (w816033.trans_eq w610344.symm) d
  have w617186 : S.w d (v132842 D c 0 3) = S.w d (v132842 D c 0 2) := by
    have hlt : S.w d (c 2 * v132842 D c 0 3 - c 3 * v132842 D c 0 2) < S.w d (c 3 * v132842 D c 0 2) := by
      apply w101069 S _ d
      rw [Valuation.map_mul, h3, w610344]; exact w923769
    have h := Valuation.map_eq_of_sub_lt (S.w d) hlt
    rw [Valuation.map_mul, Valuation.map_mul, w682118, w047397] at h
    exact mul_left_cancel₀ w583704.ne' h
  have w973578 : f670928 D (S.w d) c ≤ S.w d (v132842 D c 0 2) / w982008 ^ 2 := by
    rw [f670928, w070265]
    exact div_le_div_of_nonneg_right (Finset.sup_le fun q _ => w262784 D (S.w d) c _
      w682478.le w352185.le w347549.le w306270.le le_rfl w617186.le q) zero_le
  have w922959 : o153732 D (S.w d) c = S.w d (v132842 D c 0 1) / w982008 ^ 2 := by
    rw [o153732, w070265, max_eq_left (w101069 S h23 d).le]
  have hLHS : o153732 D (S.w d) c * f670928 D (S.w d) c ≤
      S.w d (v132842 D c 0 1) / w982008 ^ 2 * (S.w d (v132842 D c 0 2) / w982008 ^ 2) := by
    rw [w922959]; exact mul_le_mul' le_rfl w973578
  have w595813 : ∀ k, w743370 D (S.w d) (S.δ d) (w021641 k c) ≤ w130820 D (S.w d) (S.δ d) c := fun k =>
    Finset.le_sup (f := fun k => w743370 D (S.w d) (S.δ d) (w021641 k c)) (Finset.mem_univ k)
  have w578897 : w743370 D (S.w d) (S.δ d) (w021641 1 c) = w982008 * S.w d (w409785 D (S.δ d) (w021641 1 c)) := by
    rw [w417431, w581031, w070265, w601086, w581031, w070265,
      if_neg (show ¬ S.w d (w021641 1 c 0) = w982008 from w477685.ne),
      if_pos (show S.w d (w021641 1 c 2) = w982008 from w047397)]
  have w809222 : w743370 D (S.w d) (S.δ d) (w021641 3 c) = w982008 * S.w d (w104755 D (S.δ d) (w021641 3 c)) := by
    rw [w417431, w581031, w070265, w601086, w581031, w070265,
      if_pos (show S.w d (w021641 3 c 0) = w982008 from w047397)]

  obtain ⟨m, hm⟩ : ∃ m, m768693 D (S.δ d) c 3 = m := ⟨_, rfl⟩
  have w646646 : S.w579066 (-(v132842 D c 0 2 * (c 3 ^ 8 * c 2 * v132842 D c 0 1))) =
      E * (N ^ 8 * N * S.w579066 (v132842 D c 0 1)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, h3,
      w287166, w610344]
  have w588167 : S.w d (-(v132842 D c 0 2 * (c 3 ^ 8 * c 2 * v132842 D c 0 1))) =
      S.w d (v132842 D c 0 2) * (w982008 ^ 8 * w982008 * S.w d (v132842 D c 0 1)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, w047397,
      w682118]
  by_cases w869464 : S.w579066 (c 1 ^ 7 * m ^ 2) < S.w579066 (-(v132842 D c 0 2 * (c 3 ^ 8 * c 2 * v132842 D c 0 1)))
  ·
    have w238992 : S.w579066 (v132842 D c 0 2 * (v641011 c * c 1 * v132842 D c 0 2)) <
        S.w579066 (-(v132842 D c 0 2 * (c 3 ^ 8 * c 2 * v132842 D c 0 1))) := by
      rw [w646646, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, w610344, w521642]
      apply mul_lt_mul_of_pos_left _ w655835
      calc S.w579066 (v641011 c) * μ * E ≤ S.w579066 4 * μ ^ 8 * μ * E :=
            mul_le_mul' (mul_le_mul' hbe le_rfl) le_rfl
        _ = S.w579066 4 * μ ^ 2 * E * μ ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ < S.w579066 (v132842 D c 0 1) * N ^ 2 * μ ^ 7 := mul_lt_mul_of_pos_right w529567 (pow_pos hμp 7)
        _ ≤ S.w579066 (v132842 D c 0 1) * N ^ 2 * N ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le w889844.le 7)
        _ = N ^ 8 * N * S.w579066 (v132842 D c 0 1) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have w221876 : S.w579066 (c 1 ^ 7 * m ^ 2 - v132842 D c 0 2 * (v641011 c * c 1 * v132842 D c 0 2)) <
        S.w579066 (-(v132842 D c 0 2 * (c 3 ^ 8 * c 2 * v132842 D c 0 1))) :=
      lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt w869464 w238992)
    have w833932 := w101069 S w221876 d
    have hnum := Valuation.map_eq_of_sub_lt (S.w d)
      (x := -(v132842 D c 0 2 * (c 3 ^ 8 * c 2 * v132842 D c 0 1)))
      (y := -(v132842 D c 0 2 * (c 3 ^ 8 * c 2 * v132842 D c 0 1)) +
        (c 1 ^ 7 * m ^ 2 - v132842 D c 0 2 * (v641011 c * c 1 * v132842 D c 0 2)))
      (by rwa [add_sub_cancel_left])
    have hk := w595813 1
    rw [w578897, w418317, hm, Valuation.map_div, hnum, w588167, map_pow, w047397] at hk
    refine le_trans hLHS (le_of_eq_of_le ?_ hk)
    field_simp

  ·
    rw [not_lt, w646646, Valuation.map_mul, map_pow, map_pow, w521642] at w869464
    have hp0 : 0 < N ^ 2 * (E * S.w579066 (v132842 D c 0 1)) := mul_pos hN2 (mul_pos w655835 w298922)
    have hmi : N ^ 2 * (E * S.w579066 (v132842 D c 0 1)) < S.w579066 m ^ 2 := by
      by_contra h
      rw [not_lt] at h
      have : E * (N ^ 8 * N * S.w579066 (v132842 D c 0 1)) < E * (N ^ 8 * N * S.w579066 (v132842 D c 0 1)) := by
        calc E * (N ^ 8 * N * S.w579066 (v132842 D c 0 1)) ≤ μ ^ 7 * S.w579066 m ^ 2 := w869464
          _ ≤ μ ^ 7 * (N ^ 2 * (E * S.w579066 (v132842 D c 0 1))) := mul_le_mul' le_rfl h
          _ < N ^ 7 * (N ^ 2 * (E * S.w579066 (v132842 D c 0 1))) :=
              mul_lt_mul_of_pos_right (pow_lt_pow_left₀ w889844 zero_le (by norm_num)) hp0
          _ = E * (N ^ 8 * N * S.w579066 (v132842 D c 0 1)) := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      exact lt_irrefl _ this
    have h1 : S.w579066 (c 3 ^ 2 * (v132842 D c 0 2 * v132842 D c 0 1)) < S.w579066 (m ^ 2) := by
      rw [Valuation.map_mul, Valuation.map_mul, map_pow, map_pow, h3, w610344]; exact hmi
    have w957186 : S.w579066 (c 2 * c 1 * v132842 D c 0 2 * v132842 D c 0 1) < S.w579066 (m ^ 2) := by
      rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, map_pow, w287166, w521642, w610344]
      refine lt_trans ?_ hmi
      calc N * μ * E * S.w579066 (v132842 D c 0 1) = (μ * N) * (E * S.w579066 (v132842 D c 0 1)) := by ac_rfl
        _ < (N * N) * (E * S.w579066 (v132842 D c 0 1)) :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right w889844 w291740) (mul_pos w655835 w298922)
        _ = N ^ 2 * (E * S.w579066 (v132842 D c 0 1)) := by rw [pow_two]
    have hnum := Valuation.map_eq_of_sub_lt (S.w d) (x := m ^ 2)
      (y := m ^ 2 + c 2 * c 1 * v132842 D c 0 2 * v132842 D c 0 1)
      (by rw [add_sub_cancel_left]; exact w101069 S w957186 d)
    have hk := w595813 3
    rw [w809222, w106008, hm, Valuation.map_div, hnum, map_pow (S.w d) (c 3), w047397] at hk
    refine le_trans hLHS (le_trans ?_ hk)
    calc S.w d (v132842 D c 0 1) / w982008 ^ 2 * (S.w d (v132842 D c 0 2) / w982008 ^ 2) =
        w982008 * (S.w d (c 3 ^ 2 * (v132842 D c 0 2 * v132842 D c 0 1)) / w982008 ^ 7) := by
          rw [Valuation.map_mul, Valuation.map_mul, map_pow, w047397]
          field_simp
      _ ≤ w982008 * (S.w d (m ^ 2) / w982008 ^ 7) :=
          mul_le_mul' le_rfl (div_le_div_of_nonneg_right (w101069 S h1 d).le zero_le)

theorem w054586 {F : Type} (x : Fin 4 → F) : w023256 (w023256 x) = x := by
  funext i; fin_cases i <;> rfl

theorem w631031 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    v157470 a ζ (q.1, !q.2) = w023256 (v157470 a ζ q) := by
  obtain ⟨i, b⟩ := q
  cases b <;> simp [v157470, v992182, w054586]

theorem w089253 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (s : Bool) : v157470 a ζ (q.1, s) = v157470 a ζ q ∨ v157470 a ζ (q.1, s) = w023256 (v157470 a ζ q) := by
  by_cases h : s = q.2
  · left; rw [h]
  · right
    have e : s = !q.2 := by cases s <;> cases hq : q.2 <;> simp_all
    rw [e, w631031]

theorem w023322 (f : Fin 4 → Γ) :
    (Finset.univ.sup fun k => f (k + 2)) = Finset.univ.sup f := by
  rw [w407803, w407803]
  exact max_comm _ _

theorem w565456 {F : Type} (x : Fin 4 → F) (k : Fin 4) :
    w021641 k (w023256 x) = w021641 (k + 2) x := by
  fin_cases k <;> funext i <;> fin_cases i <;> rfl

theorem w038849 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (x : Fin 4 → F) :
    w130820 D v δ (w023256 x) = w130820 D v δ x := by
  unfold w130820
  simp only [w565456]
  exact w023322 (fun k => w743370 D v δ (w021641 k x))

theorem w470271 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x : Fin 4 → F) (k : Fin 4) :
    m768693 D δ (w023256 x) k = m768693 D δ x (k + 2) := by
  unfold m768693
  congr 1
  fin_cases k <;>
    simp [v015178, Matrix.det_fin_three, w023256, Fin.succAbove, Fin.lt_def] <;> ring

theorem w895479 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (x : Fin 4 → F) :
    w874362 D w δ (w023256 x) = w874362 D w δ x := by
  have e : w544947 D w δ (w023256 x) = fun k => w544947 D w δ x (k + 2) := by
    funext k
    simp only [w544947, w470271, w619116]
  rw [w874362, w874362, e, w023322]

theorem w883750 {F : Type} [Field F] (w : Valuation F Γ) (x : Fin 4 → F)
    (heq : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) : o097893 w (w023256 x) = o097893 w x := by
  have e : v641011 (w023256 x) = v641011 x := by
    simp only [v641011, w023256, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (-1 : F) * heq
  rw [o097893, o097893, e, w619116]

theorem w605460 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    e721402 v c ≤ 1 := by
  rcases eq_or_ne (n746359 v c) 0 with h | h
  · rw [e721402, h, div_zero]; exact zero_le'
  · rw [e721402, div_le_one₀ (lt_of_le_of_ne zero_le' (Ne.symm h)), n746359, w407803]
    exact le_max_left _ _

theorem w918871 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hem : ¬ e721402 w c < 1) (hR : w022940 D w δ c) :
    w022940 D w δ (w023256 c) := by
  rw [w022940, if_neg hem] at hR
  obtain ⟨w532917, hnb, hnn, hjm⟩ := hR
  have w284416 : e721402 w c = 1 := le_antisymm (w605460 w c) (not_lt.mp hem)
  have hna : ¬ e721402 w (w023256 c) < 1 := by rw [w532917]; exact lt_irrefl 1
  rw [w022940, if_neg hna, w054586, w883750 w c heq,
    w149335, w017130, w895479]
  exact ⟨w284416, hnb, hnn, hjm⟩

theorem w605404 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (c : Fin 4 → F) (hc : w897359 D c)
    (hem : e721402 S.w579066 c < 1) (d : S.Dir) : ¬ w022940 D (S.w d) (S.δ d) (w023256 c) := by
  obtain ⟨h3, w999239⟩ := w356392 S c hc hem
  have w143865 : (0 : Γ) < n746359 S.w579066 c := by rw [← h3]; exact (Valuation.pos_iff _).mpr (hc.ne 3)
  have w254759 : max (S.w579066 (c 0)) (S.w579066 (c 1)) < S.w579066 (c 3) := by
    rw [h3]; exact (div_lt_one₀ w143865).mp hem
  have w579870 := w101069 S (lt_of_le_of_lt (le_max_left _ _) w254759) d
  have w110546 := w101069 S (lt_of_le_of_lt (le_max_right _ _) w254759) d
  have hnd : (0 : Γ) < n746359 (S.w d) c := by
    rw [← w999239 d]; exact (Valuation.pos_iff _).mpr (hc.ne 3)
  have w131353 : e721402 (S.w d) c < 1 := by
    rw [e721402, div_lt_one₀ hnd, ← w999239 d]; exact max_lt w579870 w110546
  have w270581 : ¬ e721402 (S.w d) (w023256 c) < 1 := by
    intro h
    rw [e721402, w619116, div_lt_one₀ hnd, ← w999239 d] at h
    exact absurd h (not_lt.mpr (le_max_right (S.w d (c 2)) (S.w d (c 3))))
  intro hR
  rw [w022940, if_neg w270581, w054586] at hR
  rw [hR.1] at w131353
  exact lt_irrefl _ w131353

theorem w848138 (hR : v667774) (hC : Choice) (hT : v108580) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a)
    (hB : v475981 S a (algebraMap K F z) X)
    (w619423 : S.w579066 2 * X < v676901 D S.w579066 S.δ0 a (algebraMap K F z)) (q : Fin 3 × Bool)
    (hq : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w845670 : w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) ≤
      (S.w579066 2 * (e721402 S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (w841737 : v676901 D S.w579066 S.δ0 a (algebraMap K F z) = o153732 D S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) :
    ∀ d s, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (q.1, s)) →
      ¬ w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (q.1, s)) ≤
        (S.w d 2 * (e721402 (S.w d) (v157470 a (algebraMap K F z) (q.1, s)) * f670928 D (S.w d) (v157470 a (algebraMap K F z) (q.1, s))) ^ 2) ^ 2 →
      o153732 D (S.w d) (v157470 a (algebraMap K F z) q) * f670928 D (S.w d) (v157470 a (algebraMap K F z) q) ≤
        max (w130820 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (q.1, s))) (S.w579066 2 * X) := by
  intro d s w528665 w881266
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w084730 := hC K F D S.w579066 S.δ0 a _ S.small S.w121116 hζ hs q
  have w890153 : w897359 D (v157470 a (algebraMap K F z) q) := w084730.1
  have hA := w815304 hC hT K F D S a z X hz hs hB q hq d s w528665 w881266
  have w910240 := w089253 a (algebraMap K F z) q s
  have w595813 : w130820 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (q.1, s)) =
      w130820 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) := by
    rcases w910240 with h | h
    · rw [h]
    · rw [h, w038849]
  rw [w595813]
  refine le_trans ?_ (le_max_left _ _)
  set c := v157470 a (algebraMap K F z) q with w839225
  have h4 : S.w579066 4 = S.w579066 2 ^ 2 := by rw [← map_pow]; norm_num
  have w108523 : S.w579066 4 * (e721402 S.w579066 c * f670928 D S.w579066 c) ^ 2 < o153732 D S.w579066 c * f670928 D S.w579066 c := by
    rw [← w841737, h4, pow_two, mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_right hA _) w619423
  have w143865 : n746359 S.w579066 c ≠ 0 := by
    rw [n746359, w407803]
    exact ne_of_gt (lt_of_lt_of_le ((Valuation.pos_iff _).mpr (w890153.ne 0))
      (le_trans (le_max_left _ _) (le_max_left _ _)))
  by_cases hem : e721402 S.w579066 c < 1
  · have hq' := hq
    rw [w022940, if_pos hem] at hq'
    obtain ⟨hpn, -⟩ := hq'
    have hsq : v157470 a (algebraMap K F z) (q.1, s) = c := by
      rcases w910240 with h | h
      · exact h
      · exact absurd (h ▸ w528665) (w605404 S c w890153 hem d)
    rw [hsq] at w528665 w881266
    have w692786 : S.w579066 (v132842 D c 1 3) ≤ f670928 D S.w579066 c * n746359 S.w579066 c ^ 2 := by
      rw [f670928, div_mul_cancel₀ _ (pow_ne_zero 2 w143865)]
      exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.w579066 (v132842 D c p.1 p.2))
        (Finset.mem_univ (1, 3))
    rcases eq_or_lt_of_le w692786 with h13 | h13
    · obtain ⟨hnb, h23, w226290, w722614⟩ :=
        w573007 hR K F D S.w579066 S.δ0 S.small S.w121116 c w890153 hem hpn w845670 w108523 h13
      exact w876981 S c w890153 hem hpn hnb h23 ⟨w226290, w722614⟩ w108523 d
    · exact w944124 hR K F D S c w890153 hem hq w845670 w108523 h13 d w528665 w881266
  · have hq' := hq
    rw [w022940, if_neg hem] at hq'
    obtain ⟨w532917, hnb, hnn, -⟩ := hq'
    have w284416 : e721402 S.w579066 c = 1 := le_antisymm (w605460 _ _) (not_lt.mp hem)
    have w533920 : w022940 D S.w579066 S.δ0 (w023256 c) := w918871 D S.w579066 S.δ0 c w890153.eq hem hq
    have w423175 : v157470 a (algebraMap K F z) (q.1, !q.2) = w023256 c := w631031 _ _ q
    have w259150 : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) (q.1, !q.2)) := by rw [w423175]; exact w533920
    have hz2 := ((hC K F D S.w579066 S.δ0 a _ S.small S.w121116 hζ hs (q.1, !q.2)).2 w259150).1
    have w922698 := (w084730.2 hq).1
    have w808970 : w211410 D S.w579066 S.δ0 (w023256 c) = w211410 D S.w579066 S.δ0 c := by
      rw [← w423175, ← hz2, w922698]
    have w856364 : w211410 D S.w579066 S.δ0 c ≤ (S.w579066 2 * f670928 D S.w579066 c ^ 2) ^ 2 := by
      rw [w284416, one_mul] at w845670; exact w845670
    have hmi := w080015 hR K F D S.w579066 S.δ0 S.small S.w121116 c w890153 w284416 w532917 hnb hnn w856364
      (by rw [w808970]; exact w856364)
    have hE : 0 < f670928 D S.w579066 c := by
      rw [f670928]
      refine div_pos (lt_of_lt_of_le ((Valuation.pos_iff _).mpr (w890153.w727026 0 1 (by decide)))
        (Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.w579066 (v132842 D c p.1 p.2))
          (Finset.mem_univ (0, 1)))) (pow_pos (zero_lt_iff.mpr w143865) 2)
    have h2 : (0 : Γ) < S.w579066 2 := by
      have := w924468 (K := K) (F := F)
      exact (Valuation.pos_iff _).mpr two_ne_zero
    have hX : w211410 D S.w579066 S.δ0 c ≤ X ^ 2 := by
      rw [← w922698]; exact hB.2.2.1
    have hlt := w405177 D S.w579066 S.δ0 c X w284416 hE h2 hX (w841737 ▸ w619423) w845670
    rw [w284416, one_mul] at w108523
    exact w441671 S c w890153 w284416 w532917 hnb hnn hlt hmi w108523 d

end w451274

theorem w926954 (hR : v667774) (hC : Choice) (hT : v108580) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : w897359 D a) (hB : v475981 S a (algebraMap K F z) X)
    (w619423 : S.w579066 2 * X < v676901 D S.w579066 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, v676901 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ v676901 D S.w579066 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w845670 : w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) ≤
      (S.w579066 2 * (e721402 S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (w841737 : v676901 D S.w579066 S.δ0 a (algebraMap K F z) = o153732 D S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.w579066 g * n746359 S.w579066 a ^ k = v676901 D S.w579066 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤ max (v676901 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.w579066 2 * X) := by
  exact w423899 hC hT K F D S a z X hz hs hB w619423 q hq w845670 w841737
    (w451274.w848138 hR hC hT K F D S a z X hz hs hB w619423 q hq w845670 w841737)

def w353709 : (ℝ ×ₗ ℤ) →+ (ℝ ×ₗ ℤ) where
  toFun x := toLex ((ofLex x).1, 0)
  map_zero' := rfl
  map_add' x y := by
    apply (toLex : ℝ × ℤ ≃ _).symm.injective
    simp

def w857272 : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative w353709)

theorem w100487 : Monotone w857272 := by
  intro x y h
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe x =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe y =>
      simp only [w857272, WithZero.map'_coe, WithZero.coe_le_coe] at h ⊢
      rw [← Multiplicative.toAdd_le] at h ⊢
      show toLex ((ofLex (Multiplicative.toAdd x)).1, (0:ℤ)) ≤
        toLex ((ofLex (Multiplicative.toAdd y)).1, 0)
      rcases Prod.Lex.le_iff.mp h with h | ⟨h, _⟩
      · exact Prod.Lex.le_iff.mpr (Or.inl h)
      · exact Prod.Lex.le_iff.mpr (Or.inr ⟨h, le_rfl⟩)

theorem w756568 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    w857272 (x : Γ) = ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1,
      (0:ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl

theorem w108062 {x : Γ} (h : w875373 x = 0) : w857272 x = x := by
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe x =>
    rw [w756568]
    simp only [w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h
    have e : (ofLex (Multiplicative.toAdd x)) = ((ofLex (Multiplicative.toAdd x)).1, 0) :=
      Prod.ext rfl h
    exact congrArg (fun p => ((Multiplicative.ofAdd (toLex p) : Multiplicative (ℝ ×ₗ ℤ)) : Γ))
      e.symm

theorem w910192 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : w553964 x = w553964 y) :
    w857272 x = w857272 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [w756568, w756568, h]

theorem w846865 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (g : F) : w857272 (S.w d g) = w857272 (S.w579066 g) := by
  by_cases hg : g = 0
  · simp [hg]
  · exact w910192 ((Valuation.ne_zero_iff _).mpr hg)
      ((Valuation.ne_zero_iff _).mpr hg) (S.size d g)

theorem w503903 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) : S.w579066.map w857272 w100487 = S.w579066 :=
  Valuation.ext fun g => by rw [Valuation.map_apply]; exact w108062 (S.w342915 g)

theorem w598491 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) : (S.w d).map w857272 w100487 = S.w579066 :=
  Valuation.ext fun g => by
    rw [Valuation.map_apply, w846865]; exact w108062 (S.w342915 g)

theorem w077554 {F : Type} [Field F] (v : Valuation F Γ) (g : F) :
    w857272 (v g) = v.map w857272 w100487 g := rfl

theorem w135259 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F) :
    w857272 (n746359 v x) = n746359 (v.map w857272 w100487) x := by
  unfold n746359
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ w100487 rfl]
  rfl

theorem w291742 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F) :
    w857272 (e721402 v x) = e721402 (v.map w857272 w100487) x := by
  unfold e721402
  rw [map_div₀, w100487.map_max, w135259]
  rfl

theorem w191383 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F) :
    w857272 (o097893 v x) = o097893 (v.map w857272 w100487) x := by
  unfold o097893
  rw [map_div₀, map_pow, w135259]
  rfl

theorem w973693 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (x : Fin 4 → F) :
    w857272 (f670928 D v x) = f670928 D (v.map w857272 w100487) x := by
  unfold f670928
  rw [map_div₀, map_pow, w135259,
    Finset.apply_sup_eq_sup_comp_of_linearOrder _ w100487 rfl]
  rfl

theorem w548396 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (x : Fin 4 → F) :
    w857272 (o153732 D v x) = o153732 D (v.map w857272 w100487) x := by
  unfold o153732
  rw [map_div₀, map_pow, w100487.map_max, w135259]
  rfl

theorem w834198 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (x : Fin 4 → F)
    (w573381 : v.map w857272 w100487 = v) :
    w857272 (w211410 D v δ x) = w211410 D v δ x := by
  unfold w211410 p531163
  rw [w100487.map_max, w100487.map_max, apply_ite w857272, map_zero]
  simp only [map_pow, map_mul, map_div₀, w100487.map_max, w548396,
    w191383, w973693, w291742, w077554, w573381]

theorem w735573 {F : Type} (x : Fin 4 → F) : w023256 (w023256 x) = x := by
  funext i; fin_cases i <;> rfl

theorem w424403 {F : Type} (x : Fin 4 → F) : w023256 x = x ∘ ![2, 3, 0, 1] := by
  funext i; fin_cases i <;> rfl

theorem w958471 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (y : Fin 4 → F) :
    (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (v132842 D (w023256 y) q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => v (v132842 D y q.1 q.2) := by
  refine Finset.sup_le fun p _ => ?_
  rw [w424403]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (v132842 D y q.1 q.2))
    (Finset.mem_univ (![2, 3, 0, 1] p.1, ![2, 3, 0, 1] p.2))

theorem w562142 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (x : Fin 4 → F) : f670928 D v (w023256 x) = f670928 D v x := by
  have hA : n746359 v (w023256 x) = n746359 v x := w581031 v x 2
  unfold f670928
  rw [hA]
  congr 1
  apply le_antisymm (w958471 D v x)
  have h := w958471 D v (w023256 x)
  rwa [w735573] at h

theorem w650962 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F) (x : Fin 4 → F) :
    w130820 D v δ (w023256 x) = w130820 D v δ x := by
  have h0 : w021641 0 (w023256 x) = w021641 2 x := rfl
  have h1 : w021641 1 (w023256 x) = w021641 3 x := by funext i; fin_cases i <;> rfl
  have h2 : w021641 2 (w023256 x) = w021641 0 x := w735573 x
  have h3 : w021641 3 (w023256 x) = w021641 1 x := by funext i; fin_cases i <;> rfl
  unfold w130820
  simp only [w407803, h0, h1, h2, h3]
  exact max_comm _ _

theorem w872508 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (w713276 : ∀ i, x i ≠ 0) : 0 < n746359 v x :=
  lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (w713276 0)))
    (Finset.le_sup (f := fun i => v (x i)) (Finset.mem_univ 0))

theorem w110367 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (w713276 : ∀ i, x i ≠ 0) : e721402 v x ≤ 1 := by
  unfold e721402
  rw [div_le_one₀ (w872508 v x w713276)]
  exact max_le (Finset.le_sup (f := fun i => v (x i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => v (x i)) (Finset.mem_univ 1))

theorem w283329 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (w713276 : ∀ i, x i ≠ 0) (h1 : e721402 v x < 1) (h2 : e721402 v (w023256 x) < 1) : False := by
  have hpos := w872508 v x w713276
  have hA : n746359 v (w023256 x) = n746359 v x := w581031 v x 2
  unfold e721402 at h1 h2
  rw [div_lt_one₀ hpos] at h1
  rw [hA, div_lt_one₀ hpos] at h2
  have h4 : n746359 v x = max (max (v (x 0)) (v (x 1))) (max (v (x 2)) (v (x 3))) := w407803
  have h2' : max (v (x 2)) (v (x 3)) < n746359 v x := h2
  have h5 := max_lt h1 h2'
  rw [← h4] at h5
  exact lt_irrefl _ h5

theorem w464803 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (s : Bool) : v157470 a ζ (q.1, s) = v157470 a ζ q ∨ v157470 a ζ (q.1, s) = w023256 (v157470 a ζ q) := by
  obtain ⟨i, t⟩ := q
  cases s <;> cases t <;> simp [v157470, v992182, w735573]

theorem w770641 (hC : Choice) (hT : v108580) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (hs : w897359 D a) (q : Fin 3 × Bool)
    (hq : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w845670 : ¬ w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) ≤
      (S.w579066 2 * (e721402 S.w579066 (v157470 a (algebraMap K F z) q) *
        f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) ^ 2) ^ 2) (d : S.Dir) :
    v676901 D (S.w d) (S.δ d) a (algebraMap K F z) =
      w130820 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w682118 : S.w d 2 < 1 := by
    by_contra h
    have h' := w100487 (not_lt.mp h)
    rw [map_one, w846865, w108062 (S.w342915 2)] at h'
    exact absurd S.small (not_lt.mpr h')
  obtain ⟨w890153, w819175⟩ := hC K F D S.w579066 S.δ0 a _ S.small S.w121116 hζ hs q
  obtain ⟨w165330, -, -⟩ := w819175 hq
  obtain ⟨hx0, w416322⟩ := hT K F D S a z 1 hz hs
  obtain ⟨hxd, hlg, w887369⟩ := w416322 d
  obtain ⟨s', hs'⟩ := w887369 q.1 ⟨q.2, hq⟩
  obtain ⟨-, w742565⟩ := hC K F D (S.w d) (S.δ d) a _ w682118 (S.ap d) hζ hs (q.1, s')
  obtain ⟨w232885, w704346, -⟩ := w742565 hs'
  have w910240 := w464803 a (algebraMap K F z) q s'
  set c := v157470 a (algebraMap K F z) q with hc
  set c' := v157470 a (algebraMap K F z) (q.1, s') with hc'
  have hem : e721402 S.w579066 c' = e721402 S.w579066 c ∧ f670928 D S.w579066 c' = f670928 D S.w579066 c := by
    rcases w910240 with h | h
    · rw [h]; exact ⟨rfl, rfl⟩
    · refine ⟨?_, by rw [h, w562142]⟩
      have hA : ¬ e721402 S.w579066 c < 1 := by
        intro hlt
        have w225579 : e721402 (S.w d) c < 1 := by
          by_contra w112245
          have h' := w100487 (not_lt.mp w112245)
          rw [map_one, w291742, w598491] at h'
          exact absurd hlt (not_lt.mpr h')
        have hna : ¬ e721402 (S.w d) (w023256 c) < 1 := w283329 (S.w d) c w890153.ne w225579
        rw [h] at hs'
        unfold w022940 at hs'
        rw [if_neg hna, w735573] at hs'
        exact absurd hs'.1 (ne_of_lt w225579)
      have hq' := hq
      unfold w022940 at hq'
      rw [if_neg hA] at hq'
      rw [h, hq'.1]
      exact (le_antisymm (w110367 S.w579066 c w890153.ne) (not_lt.mp hA)).symm
  have hnd : ¬ w211410 D (S.w d) (S.δ d) c' ≤
      (S.w d 2 * (e721402 (S.w d) c' * f670928 D (S.w d) c') ^ 2) ^ 2 := by
    intro hle
    have hm := w100487 hle
    rw [← w232885, w910192 hxd hx0 hlg, w165330,
      w834198 D S.w579066 S.δ0 c (w503903 S)] at hm
    simp only [map_pow, map_mul, w291742, w973693, w077554,
      w598491, hem.1, hem.2] at hm
    exact w845670 hm
  rw [w704346, w359541, if_neg hnd]
  rcases w910240 with h | h
  · rw [h]
  · rw [h, w650962]

theorem w229580 (hC : Choice) (hT : v108580) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (q : Fin 3 × Bool)
    (hq : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w845670 : ¬ w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) ≤
      (S.w579066 2 * (e721402 S.w579066 (v157470 a (algebraMap K F z) q) *
        f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (w841737 : v676901 D S.w579066 S.δ0 a (algebraMap K F z) = w130820 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w752278 : ∀ w450000 : Fin 4, w130820 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) =
      w743370 D S.w579066 S.δ0 (w021641 w450000 (v157470 a (algebraMap K F z) q)) → ∀ d,
      S.w579066 (w601086 D S.w579066 S.δ0 (w021641 w450000 (v157470 a (algebraMap K F z) q)) -
        w601086 D (S.w d) (S.δ d) (w021641 w450000 (v157470 a (algebraMap K F z) q))) <
      S.w579066 (w601086 D S.w579066 S.δ0 (w021641 w450000 (v157470 a (algebraMap K F z) q)))) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.w579066 g * n746359 S.w579066 a ^ k = v676901 D S.w579066 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤
        max (v676901 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.w579066 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨w450000, w532320⟩ := w939787 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q)
  refine ⟨w601086 D S.w579066 S.δ0 (w021641 w450000 (v157470 a (algebraMap K F z) q)), 1, one_pos, ?_, ?_⟩
  · rw [pow_one, w841737, w532320, w417431, w581031, w573578 S.w579066 a (w899511 S.w579066 hζ)]
    exact mul_comm _ _
  · refine w105734 S a (fun d => max (v676901 D (S.w d) (S.δ d) a (algebraMap K F z))
      (S.w579066 2 * X)) _ 1 fun d => ?_
    refine ⟨w601086 D (S.w d) (S.δ d) (w021641 w450000 (v157470 a (algebraMap K F z) q)), ?_, w752278 w450000 w532320 d⟩
    have h1 := w417431 D (S.w d) (S.δ d) (w021641 w450000 (v157470 a (algebraMap K F z) q))
    rw [w581031, w573578 (S.w d) a (w899511 (S.w d) hζ)] at h1
    rw [pow_one, mul_comm (S.w d _), ← h1, w770641 hC hT K F D S a z hz hs q hq w845670 d]
    exact le_trans (Finset.le_sup (f := fun k => w743370 D (S.w d) (S.δ d)
      (w021641 k (v157470 a (algebraMap K F z) q))) (Finset.mem_univ w450000)) (le_max_left _ _)

theorem w591721 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (b : Fin 4 → F) (d : S.Dir)
    (w751357 : S.w579066 (w601086 D S.w579066 S.δ0 b - w601086 D (S.w d) S.δ0 b) < S.w579066 (w601086 D S.w579066 S.δ0 b))
    (hdl : S.w579066 (w601086 D (S.w d) S.δ0 b - w601086 D (S.w d) (S.δ d) b) <
      S.w579066 (w601086 D S.w579066 S.δ0 b)) :
    S.w579066 (w601086 D S.w579066 S.δ0 b - w601086 D (S.w d) (S.δ d) b) < S.w579066 (w601086 D S.w579066 S.δ0 b) := by
  have h := Valuation.map_add S.w579066 (w601086 D S.w579066 S.δ0 b - w601086 D (S.w d) S.δ0 b)
    (w601086 D (S.w d) S.δ0 b - w601086 D (S.w d) (S.δ d) b)
  rw [sub_add_sub_cancel] at h
  exact lt_of_le_of_lt h (max_lt w751357 hdl)

def w519297 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : F :=
  v132842 D b 1 3 ^ 2 * (16 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) ^ 2 - v641011 b * (b 0 ^ 8 - b 2 ^ 8)) / (b 0 ^ 7 * b 2 ^ 14) -
    8 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) * m768693 D δ b 2 * v132842 D b 1 3 / b 2 ^ 14

namespace w648205

theorem w626647 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    w104755 D δ b - w409785 D δ b = w519297 D δ b := by
  have h0 := hb 0
  have h2 := hb 2
  have w466091 : (0 : Fin 4).succAbove 0 = 1 := rfl
  have w272534 : (0 : Fin 4).succAbove 1 = 2 := rfl
  have w021384 : (0 : Fin 4).succAbove 2 = 3 := rfl
  have w918712 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have w874635 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have w393410 : (2 : Fin 4).succAbove 2 = 3 := rfl
  rw [← sub_eq_zero]
  have hk : w104755 D δ b - w409785 D δ b - w519297 D δ b =
      ((
        32 * b 0 ^ 8 * b 1 * D (b 1) * δ (b 3) ^ 2
        - 32 * b 0 ^ 8 * b 1 * D (b 3) * δ (b 1) * δ (b 3)
        + 16 * b 0 ^ 8 * b 3 * D (b 3) * δ (b 1) ^ 2
        - 16 * b 0 ^ 7 * b 1 ^ 2 * D (b 0) * δ (b 3) ^ 2
        + 32 * b 0 ^ 7 * b 1 * b 3 * D (b 0) * δ (b 1) * δ (b 3)
        - 16 * b 0 ^ 7 * b 3 ^ 2 * D (b 0) * δ (b 1) ^ 2 - 16 * b 1 ^ 9 * D (b 1) * δ (b 3) ^ 2
        + 32 * b 1 ^ 9 * D (b 3) * δ (b 1) * δ (b 3)
        - 32 * b 1 ^ 8 * b 3 * D (b 1) * δ (b 1) * δ (b 3)
        - 16 * b 1 ^ 8 * b 3 * D (b 3) * δ (b 1) ^ 2
        + 16 * b 1 ^ 7 * b 3 ^ 2 * D (b 1) * δ (b 1) ^ 2 + b 1 ^ 2 * b 2 ^ 8 * b 3 * D (b 3)
        - 16 * b 1 ^ 2 * b 2 ^ 7 * D (b 2) * δ (b 3) ^ 2
        + 32 * b 1 ^ 2 * b 2 ^ 7 * D (b 3) * δ (b 2) * δ (b 3)
        - 16 * b 1 ^ 2 * b 3 ^ 7 * D (b 3) * δ (b 3) ^ 2 - b 1 * b 2 ^ 8 * b 3 ^ 2 * D (b 1)
        - 32 * b 1 * b 2 ^ 7 * b 3 * D (b 1) * δ (b 2) * δ (b 3)
        + 32 * b 1 * b 2 ^ 7 * b 3 * D (b 2) * δ (b 1) * δ (b 3)
        - 32 * b 1 * b 2 ^ 7 * b 3 * D (b 3) * δ (b 1) * δ (b 2)
        + 32 * b 1 * b 3 ^ 8 * D (b 1) * δ (b 3) ^ 2
        - 32 * b 2 ^ 8 * b 3 * D (b 1) * δ (b 1) * δ (b 3)
        + 16 * b 2 ^ 8 * b 3 * D (b 3) * δ (b 1) ^ 2
        + 32 * b 2 ^ 7 * b 3 ^ 2 * D (b 1) * δ (b 1) * δ (b 2)
        - 16 * b 2 ^ 7 * b 3 ^ 2 * D (b 2) * δ (b 1) ^ 2
        ) * ((b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3)) -
          (b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))) + (
        -16 * b 0 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        + 32 * b 0 ^ 8 * D (b 1) * D (b 3) * δ (b 1) * δ (b 3)
        - 16 * b 0 ^ 8 * D (b 3) ^ 2 * δ (b 1) ^ 2
        - 32 * b 0 ^ 7 * b 3 * D (b 0) * D (b 1) * δ (b 1) * δ (b 3)
        + 16 * b 0 ^ 7 * b 3 * D (b 0) * D (b 3) * δ (b 1) ^ 2
        + 16 * b 1 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        - 32 * b 1 ^ 8 * D (b 1) * D (b 3) * δ (b 1) * δ (b 3)
        + 16 * b 1 ^ 8 * D (b 3) ^ 2 * δ (b 1) ^ 2
        + 32 * b 1 ^ 7 * b 3 * D (b 1) ^ 2 * δ (b 1) * δ (b 3)
        - 16 * b 1 ^ 7 * b 3 * D (b 1) * D (b 3) * δ (b 1) ^ 2 - b 1 ^ 2 * b 2 ^ 8 * D (b 3) ^ 2
        + b 1 * b 2 ^ 8 * b 3 * D (b 1) * D (b 3)
        + 32 * b 1 * b 2 ^ 7 * D (b 1) * D (b 2) * δ (b 3) ^ 2
        - 32 * b 1 * b 2 ^ 7 * D (b 1) * D (b 3) * δ (b 2) * δ (b 3)
        - 32 * b 1 * b 2 ^ 7 * D (b 2) * D (b 3) * δ (b 1) * δ (b 3)
        + 32 * b 1 * b 2 ^ 7 * D (b 3) ^ 2 * δ (b 1) * δ (b 2)
        - 16 * b 2 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        + 32 * b 2 ^ 8 * D (b 1) * D (b 3) * δ (b 1) * δ (b 3)
        - 16 * b 2 ^ 8 * D (b 3) ^ 2 * δ (b 1) ^ 2
        + 32 * b 2 ^ 7 * b 3 * D (b 1) ^ 2 * δ (b 2) * δ (b 3)
        - 32 * b 2 ^ 7 * b 3 * D (b 1) * D (b 3) * δ (b 1) * δ (b 2)
        + 16 * b 2 ^ 7 * b 3 * D (b 2) * D (b 3) * δ (b 1) ^ 2
        - 16 * b 3 ^ 8 * D (b 1) ^ 2 * δ (b 3) ^ 2
        ) * ((b 0 ^ 8 + b 3 ^ 8) - (b 1 ^ 8 + b 2 ^ 8))) / (b 0 ^ 7 * b 2 ^ 14) := by
    simp only [w104755, w409785, w519297, m768693, v015178, v132842, v641011, Matrix.det_fin_three,
      Matrix.of_apply, Function.comp_apply, w466091, w272534, w021384, w918712, w874635, w393410, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring
  rw [hk, sub_eq_zero.mpr hD, sub_eq_zero.mpr heq]
  simp

theorem w276833 {F : Type} [Field F] (h2 : (2 : F) ≠ 0) (w579066 w247127 w187560 w850106 : F)
    (heq : w579066 ^ 2 + w850106 ^ 2 = w247127 ^ 2 + w187560 ^ 2) :
    (w579066 + w850106 - w247127 - w187560) ^ 2 / 2 = (w579066 - w247127) * (w579066 - w187560) + (w579066 + w850106 - w247127 - w187560) * w850106 ∧
      ((w579066 + w850106 - w247127 - w187560) ^ 2 / 2) ^ 2 - (w579066 ^ 2 - w247127 ^ 2) * (w579066 ^ 2 - w187560 ^ 2) =
        2 * ((w579066 + w850106 - w247127 - w187560) ^ 2 / 2 * w850106 ^ 2 + (w579066 - w247127) * (w579066 - w187560) *
          ((w579066 + w850106 - w247127 - w187560) * w850106 + w579066 * ((w579066 - w247127) + (w579066 - w187560)))) -
          4 * (w579066 ^ 2 * ((w579066 - w247127) * (w579066 - w187560))) := by
  have hsq : (w579066 + w850106 - w247127 - w187560) ^ 2 =
      2 * ((w579066 - w247127) * (w579066 - w187560) + (w579066 + w850106 - w247127 - w187560) * w850106) := by
    linear_combination (-1 : F) * heq
  have h1 : (w579066 + w850106 - w247127 - w187560) ^ 2 / 2 = (w579066 - w247127) * (w579066 - w187560) + (w579066 + w850106 - w247127 - w187560) * w850106 := by
    rw [hsq, mul_div_cancel_left₀ _ h2]
  refine ⟨h1, ?_⟩
  rw [h1]
  linear_combination (-(w850106 ^ 2)) * heq

theorem w884881 {F : Type} [Field F] (v : Valuation F Γ) (h2 : (2 : F) ≠ 0)
    (w579066 w247127 w187560 w850106 : F) (Q : Γ) (h3 : v w850106 = Q)
    (heq : w579066 ^ 2 + w850106 ^ 2 = w247127 ^ 2 + w187560 ^ 2) :
    v ((w579066 + w850106 - w247127 - w187560) ^ 2 / 2) ≤ max (v ((w579066 - w247127) * (w579066 - w187560))) (v 2 * Q ^ 2) := by
  have w759487 := (w276833 h2 w579066 w247127 w187560 w850106 heq).1
  have hy2 : v ((w579066 + w850106 - w247127 - w187560) ^ 2 / 2) * v 2 = v (w579066 + w850106 - w247127 - w187560) ^ 2 := by
    rw [← map_mul, ← map_pow, div_mul_cancel₀ _ h2]
  rcases le_or_gt (v ((w579066 + w850106 - w247127 - w187560) ^ 2 / 2)) (v ((w579066 - w247127) * (w579066 - w187560))) with hc | hc
  · exact le_max_of_le_left hc
  · apply le_max_of_le_right
    have hle : v ((w579066 + w850106 - w247127 - w187560) ^ 2 / 2) ≤ v (w579066 + w850106 - w247127 - w187560) * Q := by
      have h := v.map_add ((w579066 - w247127) * (w579066 - w187560)) ((w579066 + w850106 - w247127 - w187560) * w850106)
      rw [← w759487, map_mul (v) (w579066 + w850106 - w247127 - w187560) w850106, h3] at h
      rcases le_max_iff.mp h with h | h
      · exact absurd h (not_le.mpr hc)
      · exact h
    have w000881 : v (w579066 + w850106 - w247127 - w187560) ≤ v 2 * Q := by
      rcases eq_or_ne (v (w579066 + w850106 - w247127 - w187560)) 0 with w340674 | w340674
      · rw [w340674]; exact zero_le
      · apply le_of_mul_le_mul_left _ (zero_lt_iff.mpr w340674)
        calc v (w579066 + w850106 - w247127 - w187560) * v (w579066 + w850106 - w247127 - w187560) = v (w579066 + w850106 - w247127 - w187560) ^ 2 :=
              (sq _).symm
          _ = v ((w579066 + w850106 - w247127 - w187560) ^ 2 / 2) * v 2 := hy2.symm
          _ ≤ v (w579066 + w850106 - w247127 - w187560) * Q * v 2 := mul_le_mul' hle le_rfl
          _ = v (w579066 + w850106 - w247127 - w187560) * (v 2 * Q) := by ac_rfl
    calc v ((w579066 + w850106 - w247127 - w187560) ^ 2 / 2) ≤ v (w579066 + w850106 - w247127 - w187560) * Q := hle
      _ ≤ v 2 * Q * Q := mul_le_mul' w000881 le_rfl
      _ = v 2 * Q ^ 2 := by rw [sq, mul_assoc]

theorem w939417 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (M : Γ)
    (h1 : v (x + y) ≤ M) (h2 : v y ≤ M) : v x ≤ M := by
  have h := v.map_sub_le h1 h2
  rwa [add_sub_cancel_right] at h

theorem w685566 {F : Type} [Field F] (v : Valuation F Γ) (g y e w579066 w850106 P R : F)
    (N M : Γ) (w038255 : v 2 ≤ 1) (w931366 : v (P * R) ≤ M) (w266924 : v 2 * N ^ 8 ≤ M)
    (hg : v g ≤ v 2 * N ^ 8) (hy : v y ≤ M) (he : v e ≤ N ^ 4) (hw0 : v w579066 = N ^ 4)
    (w466624 : v w850106 = N ^ 4) (hs : v (P + R) ≤ N ^ 4) :
    v (g ^ 2 - 2 * y * g + (2 * (y * w850106 ^ 2 + P * R * (e * w850106 + w579066 * (P + R))) -
      4 * (w579066 ^ 2 * (P * R)))) ≤ v 2 * (M * N ^ 8) := by
  have w393059 : (N ^ 4) ^ 2 = N ^ 8 := by rw [← pow_mul]
  have w660186 : v (e * w850106 + w579066 * (P + R)) ≤ N ^ 8 := by
    rw [← w393059, sq]
    refine v.map_add_le ?_ ?_
    · rw [map_mul, w466624]; exact mul_le_mul' he le_rfl
    · rw [map_mul, hw0]; exact mul_le_mul' le_rfl hs
  have hS : v (y * w850106 ^ 2 + P * R * (e * w850106 + w579066 * (P + R))) ≤ M * N ^ 8 := by
    refine v.map_add_le ?_ ?_
    · rw [map_mul, map_pow, w466624, w393059]; exact mul_le_mul' hy le_rfl
    · rw [map_mul (v) (P * R)]; exact mul_le_mul' w931366 w660186
  have h4 : v (4 : F) ≤ v 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    calc v 2 * v 2 ≤ v 2 * 1 := mul_le_mul' le_rfl w038255
      _ = v 2 := mul_one _
  refine v.map_add_le (v.map_sub_le ?_ ?_) (v.map_sub_le ?_ ?_)
  · rw [map_pow, sq]
    calc v g * v g ≤ (v 2 * N ^ 8) * M := mul_le_mul' hg (hg.trans w266924)
      _ = v 2 * (M * N ^ 8) := by ac_rfl
  · rw [map_mul, map_mul]
    calc v 2 * v y * v g ≤ v 2 * M * (v 2 * N ^ 8) := mul_le_mul' (mul_le_mul' le_rfl hy) hg
      _ ≤ 1 * M * (v 2 * N ^ 8) := mul_le_mul' (mul_le_mul' w038255 le_rfl) le_rfl
      _ = v 2 * (M * N ^ 8) := by rw [one_mul]; ac_rfl
  · rw [map_mul]; exact mul_le_mul' le_rfl hS
  · rw [map_mul, map_mul (v) (w579066 ^ 2), map_pow, hw0, w393059]
    calc v 4 * (N ^ 8 * v (P * R)) ≤ v 2 * (N ^ 8 * M) := mul_le_mul' h4 (mul_le_mul' le_rfl w931366)
      _ = v 2 * (M * N ^ 8) := by ac_rfl

theorem w407642 {F : Type} [Field F] (v : Valuation F Γ) (p X H m c0 c2 w238084 : F)
    (N E M : Γ) (hN : 0 < N) (hc0 : v c0 = N) (w009678 : v c2 = N) (hp : v p ≤ E * N ^ 2)
    (hm : v m ≤ E * N ^ 3) (hM : M ≤ max (v w238084 / N ^ 8) (v 2) * N ^ 8)
    (hX : v X ≤ v 2 * (M * N ^ 8)) (hH : v (4 * H) ≤ M) :
    N * v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14) - 8 * H * m * p / c2 ^ 14) ≤
      v 2 * E ^ 2 * max (v w238084 / N ^ 8) (v 2) := by
  have hA : N ^ 9 * v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14)) ≤ v 2 * E ^ 2 * M := by
    simp only [map_div₀, map_mul, map_pow, hc0, w009678]
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos (pow_pos hN 7) (pow_pos hN 14))]
    calc N ^ 9 * (v p ^ 2 * v X) = N ^ 9 * (v p * v p * v X) := by rw [sq]
      _ ≤ N ^ 9 * (E * N ^ 2 * (E * N ^ 2) * (v 2 * (M * N ^ 8))) :=
          mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' hp hp) hX)
      _ = v 2 * E ^ 2 * M * (N ^ 7 * N ^ 14) := by
          rw [sq E, show N ^ 7 * N ^ 14 = N ^ 9 * (N ^ 2 * (N ^ 2 * N ^ 8)) by
            simp only [← pow_add]]
          ac_rfl
  have w376869 : v (8 : F) * v H = v 2 * v (4 * H) := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul, map_mul (v) 4 H, mul_assoc]
  have hB : N ^ 9 * v (8 * H * m * p / c2 ^ 14) ≤ v 2 * E ^ 2 * M := by
    simp only [map_div₀, map_mul, map_pow, w009678]
    rw [← mul_div_assoc, div_le_iff₀ (pow_pos hN 14), w376869]
    calc N ^ 9 * (v 2 * v (4 * H) * v m * v p) ≤ N ^ 9 * (v 2 * M * (E * N ^ 3) * (E * N ^ 2)) :=
          mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hH) hm) hp)
      _ = v 2 * E ^ 2 * M * N ^ 14 := by
          rw [show N ^ 14 = N ^ 9 * (N ^ 3 * N ^ 2) by rw [← pow_add, ← pow_add], sq E]
          ac_rfl
  have hR : v 2 * E ^ 2 * M ≤ v 2 * E ^ 2 * max (v w238084 / N ^ 8) (v 2) * N ^ 8 := by
    rw [mul_assoc (v 2 * E ^ 2)]
    exact mul_le_mul' le_rfl hM
  have w393059 : 0 < N ^ 8 := pow_pos hN 8
  have key : N ^ 9 * v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14) - 8 * H * m * p / c2 ^ 14) ≤
      v 2 * E ^ 2 * M := by
    refine (mul_le_mul' le_rfl (Valuation.map_sub _ _ _)).trans ?_
    rcases le_total (v (p ^ 2 * X / (c0 ^ 7 * c2 ^ 14))) (v (8 * H * m * p / c2 ^ 14)) with h | h
    · rw [max_eq_right h]; exact hB
    · rw [max_eq_left h]; exact hA
  apply le_of_mul_le_mul_left _ w393059
  rw [← mul_assoc, ← pow_succ, mul_comm (N ^ 8)]
  exact key.trans hR


theorem w347487 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h2 : (2 : F) ≠ 0) (hb : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (w264725 : ∀ i, v (b i) = n746359 v b)
    (hrel : v (4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2)) + (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ v 2 * n746359 v b ^ 8)
    (hjm : w874362 D v δ b ≤ f670928 D v b) :
    n746359 v b * v (w519297 D δ b) ≤
      v 2 * f670928 D v b ^ 2 * max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / n746359 v b ^ 8) (v 2) := by
  have w595136 : 0 < n746359 v b := by
    rw [← w264725 0]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (hb 0))
  have w038255 : v (2 : F) ≤ 1 := by
    have h := v.map_add (1 : F) 1
    rwa [one_add_one_eq_two, map_one, max_self] at h
  have hw : ∀ i, v (b i ^ 4) = n746359 v b ^ 4 := fun i => by rw [map_pow, w264725]
  have w733524 : (b 0 ^ 4) ^ 2 + (b 3 ^ 4) ^ 2 = (b 1 ^ 4) ^ 2 + (b 2 ^ 4) ^ 2 := by
    simp only [← pow_mul]; exact heq
  have w393059 : (n746359 v b ^ 4) ^ 2 = n746359 v b ^ 8 := by rw [← pow_mul]
  have hy := w884881 v h2 _ _ _ _ _ (hw 3) w733524
  rw [w393059] at hy
  have w759487 := (w276833 h2 _ _ _ _ w733524).2
  have w806057 : v (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ≤ n746359 v b ^ 4 :=
    v.map_sub_le (v.map_sub_le (v.map_add_le (hw 0).le (hw 3).le) (hw 1).le) (hw 2).le
  have hs : v ((b 0 ^ 4 - b 1 ^ 4) + (b 0 ^ 4 - b 2 ^ 4)) ≤ n746359 v b ^ 4 :=
    v.map_add_le (v.map_sub_le (hw 0).le (hw 1).le) (v.map_sub_le (hw 0).le (hw 2).le)
  have w618899 : v (v132842 D b 1 3) ≤ f670928 D v b * n746359 v b ^ 2 := by
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 w595136.ne')]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (v132842 D b q.1 q.2))
      (Finset.mem_univ (1, 3))
  have hmi : v (m768693 D δ b 2) ≤ f670928 D v b * n746359 v b ^ 3 := by
    have h := (Finset.le_sup (f := w544947 D v δ b) (Finset.mem_univ 2)).trans hjm
    unfold w544947 at h
    rwa [div_le_iff₀ (pow_pos w595136 3)] at h
  have hbe : v641011 b * (b 0 ^ 8 - b 2 ^ 8) =
      ((b 0 ^ 4) ^ 2 - (b 1 ^ 4) ^ 2) * ((b 0 ^ 4) ^ 2 - (b 2 ^ 4) ^ 2) := by
    unfold v641011; ring
  have hsplit : ∀ H y X : F,
      16 * H ^ 2 - X = (4 * H + y) ^ 2 - 2 * y * (4 * H + y) + (y ^ 2 - X) :=
    fun H y X => by ring
  have hH := w939417 v _ _ _ (hrel.trans (le_max_right _ _)) hy
  have hM : max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4))) (v 2 * n746359 v b ^ 8) ≤
      max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / n746359 v b ^ 8) (v 2) * n746359 v b ^ 8 := by
    refine max_le ?_ (mul_le_mul' (le_max_right _ _) le_rfl)
    rw [← div_le_iff₀ (pow_pos w595136 8)]
    exact le_max_left _ _
  rw [w519297, hbe, hsplit _ ((b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2), w759487]
  exact w407642 v _ _ _ _ _ _ _ _ _ _ w595136 (w264725 0) (w264725 2) w618899 hmi hM
    (w685566 v _ _ _ _ _ _ _ _ _ w038255 (le_max_left _ _) (le_max_right _ _) hrel hy w806057
      (hw 0) (hw 3) hs) hH

theorem w033684 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (M E : Γ)
    (hM : M ≠ 0) (hy : v y = M) :
    (E * max (v (x - y) / M) (v 2)) ^ 2 ≤
      max (E ^ 2 * (v (x ^ 2 - y ^ 2) / M ^ 2) ^ 2 / max (v (x ^ 2 - y ^ 2) / M ^ 2) (v 4))
        ((v 2 * E) ^ 2) := by
  by_cases hp : v (x - y) / M ≤ v 2
  · rw [max_eq_right hp, mul_comm E]
    exact le_max_right _ _
  · rw [not_le] at hp
    have hp0 : v (x - y) / M ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hp)
    have hxy : v (x - y) = v (x - y) / M * M := by rw [div_mul_cancel₀ _ hM]
    have w869344 : v (2 * y) < v (x - y) := by
      rw [map_mul, hy, hxy]
      exact mul_lt_mul_of_pos_right hp (zero_lt_iff.mpr hM)
    have hsum : v (x + y) = v (x - y) := by
      have e : x + y = (x - y) + 2 * y := by ring
      rw [e]
      exact Valuation.map_add_eq_of_lt_left v w869344
    have hsq : v (x ^ 2 - y ^ 2) / M ^ 2 = (v (x - y) / M) ^ 2 := by
      have e : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
      rw [e, map_mul, hsum, ← pow_two, div_pow]
    have w085552 : v 4 ≤ (v (x - y) / M) ^ 2 := by
      rw [show (4 : F) = 2 ^ 2 by norm_num, map_pow]
      exact pow_le_pow_left' hp.le 2
    rw [hsq, max_eq_left w085552, max_eq_left hp.le, mul_div_assoc, sq ((v (x - y) / M) ^ 2),
      mul_div_cancel_right₀ _ (pow_ne_zero 2 hp0), mul_pow]
    exact le_max_left _ _

theorem w699176 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (w264725 : ∀ i, v (c i) = n746359 v c) :
    (f670928 D v c ^ 2 * max (v (c 0 ^ 4 - c 1 ^ 4) / n746359 v c ^ 4) (v 2)) ^ 2 ≤
             max (p531163 D v c) ((v 2 * f670928 D v c ^ 2) ^ 2) ∧
      (f670928 D v c ^ 2 * max (v (c 2 ^ 4 - c 3 ^ 4) / n746359 v c ^ 4) (v 2)) ^ 2 ≤
        max (p531163 D v c) ((v 2 * f670928 D v c ^ 2) ^ 2) := by
  have hN : n746359 v c ≠ 0 := by
    rw [← w264725 0]
    exact (Valuation.ne_zero_iff v).mpr (hc 0)
  have hem : e721402 v c = 1 := by
    unfold e721402
    rw [w264725 0, w264725 1, max_self, div_self hN]
  have hpos : p531163 D v c = (f670928 D v c ^ 2) ^ 2 * (v (v641011 c) / (n746359 v c ^ 4) ^ 2) ^ 2 /
      max (v (v641011 c) / (n746359 v c ^ 4) ^ 2) (v 4) := by
    unfold p531163 o097893
    rw [hem, ← pow_mul, ← pow_mul]
    simp only [one_pow, one_mul, mul_one]
  have hx : ∀ i, v (c i ^ 4) = n746359 v c ^ 4 := fun i => by rw [map_pow, w264725]
  have e1 : (c 0 ^ 4) ^ 2 - (c 1 ^ 4) ^ 2 = v641011 c := by
    unfold v641011
    ring
  have e2 : (c 2 ^ 4) ^ 2 - (c 3 ^ 4) ^ 2 = v641011 c := by
    unfold v641011
    linear_combination -heq
  rw [hpos]
  constructor
  · have h := w033684 v (c 0 ^ 4) (c 1 ^ 4) (n746359 v c ^ 4) (f670928 D v c ^ 2)
      (pow_ne_zero 4 hN) (hx 1)
    rwa [e1] at h
  · have h := w033684 v (c 2 ^ 4) (c 3 ^ 4) (n746359 v c ^ 4) (f670928 D v c ^ 2)
      (pow_ne_zero 4 hN) (hx 3)
    rwa [e2] at h

theorem w864361 {ι : Type} [Fintype ι] (f : ι → Γ) (σ : Equiv.Perm ι) :
    (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem w255320 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (k : Fin 4) : v (v015178 D (a ∘ σ) (c ∘ σ) k) = v (v015178 D a c (σ k)) := by
  have w713276 : ∀ i : Fin 3, σ (k.succAbove i) ≠ σ k := fun i h =>
    Fin.succAbove_ne k i (σ.injective h)
  choose τ hτ using fun i => Fin.exists_succAbove_eq (w713276 i)
  have hinj : Function.Injective τ := by
    intro i j h
    have h' := congrArg (σ k).succAbove h
    rw [hτ, hτ] at h'
    exact Fin.succAbove_right_injective (σ.injective h')
  let w808676 : Equiv.Perm (Fin 3) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj)
  have hm : (Matrix.of fun (i j : Fin 3) => ![(a ∘ σ) (k.succAbove i),
        D ((a ∘ σ) (k.succAbove i)), (c ∘ σ) (k.succAbove i)] j) =
      (Matrix.of fun (i j : Fin 3) => ![a ((σ k).succAbove i), D (a ((σ k).succAbove i)),
        c ((σ k).succAbove i)] j).submatrix w808676 id := by
    ext i j
    simp [w808676, hτ]
  unfold v015178
  rw [hm, Matrix.det_permute, map_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign w808676) with h | h <;> simp [h]

theorem w567800 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    n746359 v (b ∘ σ) = n746359 v b ∧ f670928 D v (b ∘ σ) = f670928 D v b ∧ w874362 D v δ (b ∘ σ) = w874362 D v δ b := by
  have hA : n746359 v (b ∘ σ) = n746359 v b := w864361 (fun i => v (b i)) σ
  refine ⟨hA, ?_, ?_⟩
  · unfold f670928
    rw [hA]
    congr 1
    exact w864361 (fun q : Fin 4 × Fin 4 => v (v132842 D b q.1 q.2)) (σ.prodCongr σ)
  · have h : ∀ k, w544947 D v δ (b ∘ σ) k = w544947 D v δ b (σ k) := by
      intro k
      simp only [w544947, hA]
      congr 1
      show v (4 * v015178 D (b ∘ σ) ((δ ∘ b) ∘ σ) k) = v (4 * v015178 D b (δ ∘ b) (σ k))
      rw [map_mul, map_mul, w255320]
    unfold w874362
    rw [show w544947 D v δ (b ∘ σ) = fun k => w544947 D v δ b (σ k) from funext h]
    exact w864361 _ σ

theorem w698726 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (v x) (v y) = N) (hs : v (x ^ 8 - y ^ 8) < N ^ 8) : v x = N ∧ v y = N := by
  have key : ∀ x y : F, max (v x) (v y) = N → v (x ^ 8 - y ^ 8) < N ^ 8 → v x = N := by
    intro x y hm hs
    by_contra w713276
    have hlt : v x < N := lt_of_le_of_ne (hm ▸ le_max_left _ _) w713276
    have w328037 : v y = N := by
      rcases max_choice (v x) (v y) with h | h
      · rw [h] at hm; exact absurd hm (ne_of_lt hlt)
      · rw [h] at hm; exact hm
    have w376869 : v (x ^ 8) < v (y ^ 8) := by
      rw [map_pow, map_pow, w328037]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right v w376869, map_pow, w328037] at hs
    exact lt_irrefl _ hs
  refine ⟨key x y hm hs, key y x (by rw [max_comm]; exact hm) ?_⟩
  rw [Valuation.map_sub_swap]; exact hs

theorem w649500 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h1 : e721402 v c = 1)
    (h2 : e721402 v (w023256 c) = 1) (hnb : o097893 v c < 1) : ∀ i, v (c i) = n746359 v c := by
  have hpos := w872508 v c hc
  have hA : n746359 v (w023256 c) = n746359 v c := w581031 v c 2
  unfold e721402 at h1 h2
  unfold o097893 v641011 at hnb
  rw [div_eq_one_iff_eq hpos.ne'] at h1
  rw [hA, div_eq_one_iff_eq hpos.ne'] at h2
  change max (v (c 2)) (v (c 3)) = n746359 v c at h2
  rw [div_lt_one₀ (pow_pos hpos 8)] at hnb
  have hb : c 0 ^ 8 - c 1 ^ 8 = c 2 ^ 8 - c 3 ^ 8 := by linear_combination heq
  obtain ⟨e0, e1⟩ := w698726 v (c 0) (c 1) _ h1 hnb
  obtain ⟨e2, w694113⟩ := w698726 v (c 2) (c 3) _ h2 (hb ▸ hnb)
  intro i; fin_cases i
  · exact e0
  · exact e1
  · exact e2
  · exact w694113

theorem w532814 {F : Type} (c : Fin 4 → F) (k : Fin 4) :
    ∃ σ : Equiv.Perm (Fin 4), w021641 k c = c ∘ σ := by
  fin_cases k
  · exact ⟨1, rfl⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by funext i; fin_cases i <;> rfl⟩

theorem w314291 {F : Type} [Field F] (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (k : Fin 4) :
    w021641 k c 0 ^ 8 + w021641 k c 3 ^ 8 = w021641 k c 1 ^ 8 + w021641 k c 2 ^ 8 := by
  fin_cases k
  · exact heq
  · change c 1 ^ 8 + c 2 ^ 8 = c 0 ^ 8 + c 3 ^ 8; exact heq.symm
  · change c 2 ^ 8 + c 1 ^ 8 = c 3 ^ 8 + c 0 ^ 8; linear_combination -heq
  · change c 3 ^ 8 + c 0 ^ 8 = c 2 ^ 8 + c 1 ^ 8; linear_combination heq

theorem w449859 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) (k : Fin 4) :
    v (w021641 k c 0 ^ 4 - w021641 k c 1 ^ 4) = v (c 0 ^ 4 - c 1 ^ 4) ∨
      v (w021641 k c 0 ^ 4 - w021641 k c 1 ^ 4) = v (c 2 ^ 4 - c 3 ^ 4) := by
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inl (Valuation.map_sub_swap v (c 1 ^ 4) (c 0 ^ 4))
  · exact Or.inr rfl
  · exact Or.inr (Valuation.map_sub_swap v (c 3 ^ 4) (c 2 ^ 4))

theorem w714159 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hc : ∀ i, c i ≠ 0) (w264725 : ∀ i, v (c i) = n746359 v c) (hjm : w874362 D v δ c < f670928 D v c) :
    (∀ i, (c ∘ σ) i ≠ 0) ∧ (∀ i, v ((c ∘ σ) i) = n746359 v (c ∘ σ)) ∧
      w874362 D v δ (c ∘ σ) ≤ f670928 D v (c ∘ σ) ∧ n746359 v (c ∘ σ) = n746359 v c ∧ f670928 D v (c ∘ σ) = f670928 D v c := by
  obtain ⟨h1, h2, h3⟩ := w567800 D v δ c σ
  exact ⟨fun i => hc (σ i), fun i => by rw [h1]; exact w264725 (σ i), by rw [h3, h2]; exact hjm.le,
    h1, h2⟩

theorem w279634 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : w104755 D δ ![b 0, b 2, b 1, b 3] = w104755 D δ b := by
  simp [w104755, m768693, v015178, v132842, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem w211395 {F : Type} [Field F] (v : Valuation F Γ) (b c : Fin 4 → F)
    (N E Y : Γ) (hN : 0 < N) (w055743 : v (b 0) = N) (hb2 : v (b 2) = N)
    (hP : v (b 0 ^ 4 - b 1 ^ 4) = v (c 0 ^ 4 - c 1 ^ 4) ∨
      v (b 0 ^ 4 - b 1 ^ 4) = v (c 2 ^ 4 - c 3 ^ 4))
    (w821773 : (E ^ 2 * max (v (c 0 ^ 4 - c 1 ^ 4) / N ^ 4) (v 2)) ^ 2 ≤ Y ^ 2)
    (w221389 : (E ^ 2 * max (v (c 2 ^ 4 - c 3 ^ 4) / N ^ 4) (v 2)) ^ 2 ≤ Y ^ 2) :
    E ^ 2 * max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / N ^ 8) (v 2) ≤ Y := by
  have hR : v (b 0 ^ 4 - b 2 ^ 4) ≤ N ^ 4 :=
    (Valuation.map_sub v _ _).trans (by rw [map_pow, map_pow, w055743, hb2, max_self])
  have w762077 : v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / N ^ 8 ≤
      v (b 0 ^ 4 - b 1 ^ 4) / N ^ 4 := by
    rw [map_mul, show N ^ 8 = N ^ 4 * N ^ 4 by rw [← pow_add], mul_div_mul_comm]
    exact mul_le_of_le_one_right' ((div_le_one₀ (pow_pos hN 4)).mpr hR)
  have hsq : (E ^ 2 * max (v (b 0 ^ 4 - b 1 ^ 4) / N ^ 4) (v 2)) ^ 2 ≤ Y ^ 2 := by
    rcases hP with h | h
    · rw [h]; exact w821773
    · rw [h]; exact w221389
  have hle : E ^ 2 * max (v (b 0 ^ 4 - b 1 ^ 4) / N ^ 4) (v 2) ≤ Y := by
    by_contra hlt
    exact absurd hsq (not_le.mpr (pow_lt_pow_left₀ (not_le.mp hlt) zero_le (by norm_num)))
  exact le_trans (mul_le_mul_right (max_le (le_max_of_le_left w762077) (le_max_right _ _)) _) hle

theorem w497011 (hR : v667774) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)
    (w254570 : v 2 < 1) (hap : v090508 2 v δ) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (w264725 : ∀ i, v (b i) = n746359 v b)
    (hjm : w874362 D v δ b ≤ f670928 D v b) (Y : Γ)
    (hY : f670928 D v b ^ 2 * max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / n746359 v b ^ 8) (v 2) ≤ Y)
    (w619423 : v 2 * Y < n746359 v b * v (w104755 D δ b)) :
    v (w104755 D δ b - w409785 D δ b) < v (w104755 D δ b) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
    have w376869 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ w376869
    norm_num at h
    linear_combination h
  have hrel := (hR K F v δ w254570 hap).1 b heq
  have hA := w626647 D δ b hb heq hD
  have hB := w347487 D v δ b h2 hb heq w264725 hrel hjm
  rw [hA]
  by_contra w112245
  have h1 : n746359 v b * v (w104755 D δ b) ≤ n746359 v b * v (w519297 D δ b) :=
    mul_le_mul_right (not_lt.mp w112245) _
  have h3 : v 2 * f670928 D v b ^ 2 *
      max (v ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4)) / n746359 v b ^ 8) (v 2) ≤ v 2 * Y := by
    rw [mul_assoc]; exact mul_le_mul_right hY _
  exact lt_irrefl _ (lt_of_lt_of_le w619423 (h1.trans (hB.trans h3)))

theorem w710702 (hR : v667774) (hC : Choice) (hT : v108580) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (hB : v475981 S a (algebraMap K F z) X)
    (w619423 : S.w579066 2 * X < v676901 D S.w579066 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, v676901 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ v676901 D S.w579066 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w845670 : ¬ w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) ≤
      (S.w579066 2 * (e721402 S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (w841737 : v676901 D S.w579066 S.δ0 a (algebraMap K F z) = w130820 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w450000 : Fin 4) (w532320 : w130820 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) =
      w743370 D S.w579066 S.δ0 (w021641 w450000 (v157470 a (algebraMap K F z) q))) (d : S.Dir)
    (hem : ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) :
    S.w579066 (w601086 D S.w579066 S.δ0 (w021641 w450000 (v157470 a (algebraMap K F z) q)) - w601086 D (S.w d) S.δ0 (w021641 w450000 (v157470 a (algebraMap K F z) q))) <
      S.w579066 (w601086 D S.w579066 S.δ0 (w021641 w450000 (v157470 a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨w890153, w819175⟩ := hC K F D S.w579066 S.δ0 a _ S.small S.w121116 hζ hs q
  obtain ⟨hxi, -, -⟩ := w819175 hq
  set c := v157470 a (algebraMap K F z) q with hc
  have w284416 : e721402 S.w579066 c = 1 := le_antisymm (w110367 S.w579066 c w890153.ne) (not_lt.mp hem)
  have hq' := hq
  unfold w022940 at hq'
  rw [if_neg hem] at hq'
  obtain ⟨w532917, hnb, -, hjm⟩ := hq'
  have w264725 := w649500 S.w579066 c w890153.ne w890153.eq w284416 w532917 hnb
  have hN := w872508 S.w579066 c w890153.ne
  have w699649 : w211410 D S.w579066 S.δ0 c ≤ X ^ 2 := by rw [← hxi]; exact hB.2.2.1
  have w056908 : p531163 D S.w579066 c ≤ X ^ 2 :=
    le_trans (by unfold w211410; exact le_max_of_le_left (le_max_right _ _)) w699649
  have w350140 : (S.w579066 2 * f670928 D S.w579066 c ^ 2) ^ 2 ≤ X ^ 2 := by
    have h := not_le.mp w845670
    rw [w284416, one_mul] at h
    exact h.le.trans w699649
  obtain ⟨w821773, w221389⟩ := w699176 D S.w579066 c w890153.ne w890153.eq w264725
  have w902090 := w821773.trans (max_le w056908 w350140)
  have w633129 := w221389.trans (max_le w056908 w350140)
  have w721508 := w314291 c w890153.eq w450000
  have hPb := w449859 S.w579066 c w450000
  obtain ⟨σ, hσ⟩ := w532814 c w450000
  generalize w860044 : w021641 w450000 c = b at w532320 w721508 hPb hσ ⊢
  subst hσ
  obtain ⟨hb, hball, w507482, w369194, w536220⟩ := w714159 D S.w579066 S.δ0 c σ w890153.ne w264725 hjm
  have w597482 := w211395 S.w579066 (c ∘ σ) c (n746359 S.w579066 c) (f670928 D S.w579066 c) X hN
    ((hball 0).trans w369194) ((hball 2).trans w369194) hPb w902090 w633129
  have hY := w597482
  rw [← w369194, ← w536220] at hY
  have hF0 : w601086 D S.w579066 S.δ0 (c ∘ σ) = w104755 D S.δ0 (c ∘ σ) := by
    unfold w601086; rw [if_pos (hball 0)]
  have w529567 : S.w579066 2 * X < n746359 S.w579066 (c ∘ σ) * S.w579066 (w104755 D S.δ0 (c ∘ σ)) := by
    rw [← hF0, ← w417431, ← w532320, ← w841737]; exact w619423
  have w036682 := w497011 hR K F D S.w579066 S.δ0 S.small S.w121116 (c ∘ σ) hb w721508 hball w507482 X
    hY w529567
  rw [hF0]
  unfold w601086
  split_ifs with h1 h2
  · rw [sub_self, map_zero]
    exact zero_lt_iff.mpr fun h0 => by rw [h0, mul_zero] at w529567; exact not_lt_zero' w529567
  · exact w036682
  · have hb' : (![(c ∘ σ) 0, (c ∘ σ) 2, (c ∘ σ) 1, (c ∘ σ) 3] : Fin 4 → F) =
        c ∘ ⇑((Equiv.swap 1 2).trans σ) := by
      funext i; fin_cases i <;> rfl
    obtain ⟨hb2, w009856, w009986, w031414, w198897⟩ :=
      w714159 D S.w579066 S.δ0 c ((Equiv.swap 1 2).trans σ) w890153.ne w264725 hjm
    rw [← w279634 D S.δ0 (c ∘ σ), hb']
    refine w497011 hR K F D S.w579066 S.δ0 S.small S.w121116 _ hb2 ?_ w009856 w009986 X ?_ ?_
    · rw [← hb']
      change (c ∘ σ) 0 ^ 8 + (c ∘ σ) 3 ^ 8 = (c ∘ σ) 2 ^ 8 + (c ∘ σ) 1 ^ 8
      rw [w721508, add_comm]
    · rw [w198897, w031414, ← hb']
      change f670928 D S.w579066 c ^ 2 * max (S.w579066 (((c ∘ σ) 0 ^ 4 - (c ∘ σ) 2 ^ 4) *
        ((c ∘ σ) 0 ^ 4 - (c ∘ σ) 1 ^ 4)) / n746359 S.w579066 c ^ 8) (S.w579066 2) ≤ X
      rw [mul_comm ((c ∘ σ) 0 ^ 4 - (c ∘ σ) 2 ^ 4)]
      exact w597482
    · rw [w031414, ← w369194, ← hb', w279634]
      exact w529567

theorem w177559 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h : max (v (c 0)) (v (c 1)) < max (v (c 2)) (v (c 3))) : v (c 2) = v (c 3) := by
  have hd : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
  have hs : v (c 0 ^ 8 - c 1 ^ 8) < max (v (c 2)) (v (c 3)) ^ 8 := by
    refine Valuation.map_sub_lt v ?_ ?_
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) h) zero_le (by norm_num)
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) h) zero_le (by norm_num)
  rcases lt_trichotomy (v (c 2)) (v (c 3)) with hlt | he | hgt
  · have w376869 : v (c 2 ^ 8) < v (c 3 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    have w573381 := Valuation.map_sub_eq_of_lt_right v w376869
    rw [hd, map_pow] at w573381
    rw [max_eq_right (le_of_lt hlt), ← w573381] at hs
    exact absurd hs (lt_irrefl _)
  · exact he
  · have w376869 : v (c 3 ^ 8) < v (c 2 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hgt zero_le (by norm_num)
    have w573381 := Valuation.map_sub_eq_of_lt_left v w376869
    rw [hd, map_pow] at w573381
    rw [max_eq_left (le_of_lt hgt), ← w573381] at hs
    exact absurd hs (lt_irrefl _)

theorem w761537 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h : max (v (c 0)) (v (c 1)) < max (v (c 2)) (v (c 3))) :
    v (c 0) < n746359 v c ∧ v (c 1) < n746359 v c ∧ v (c 2) = n746359 v c ∧ v (c 3) = n746359 v c := by
  have h23 := w177559 v c heq h
  have h4 : n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := w407803
  rw [max_eq_right (le_of_lt h), ← h23, max_self] at h4
  rw [← h23, max_self] at h
  refine ⟨?_, ?_, h4.symm, by rw [← h23, h4]⟩
  · rw [h4]; exact lt_of_le_of_lt (le_max_left _ _) h
  · rw [h4]; exact lt_of_le_of_lt (le_max_right _ _) h

theorem w261561 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v v' : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (w573381 : v (c 0) < n746359 v c ∧ v (c 1) < n746359 v c ∧ v (c 2) = n746359 v c ∧ v (c 3) = n746359 v c)
    (hv' : v' (c 0) < n746359 v' c ∧ v' (c 1) < n746359 v' c ∧ v' (c 2) = n746359 v' c ∧ v' (c 3) = n746359 v' c)
    (k : Fin 4) : w601086 D v' δ (w021641 k c) = w601086 D v δ (w021641 k c) := by
  obtain ⟨h0, h1, h2, h3⟩ := w573381
  obtain ⟨w918091, w860464, h2', w977972⟩ := hv'
  unfold w601086
  rw [w581031, w581031]
  fin_cases k <;>
    simp [w021641, w023256, h2, h3, h2', w977972, ne_of_lt h0, ne_of_lt h1, ne_of_lt w918091, ne_of_lt w860464]

theorem w354929 (hR : v667774) (hC : Choice) (hT : v108580) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (hB : v475981 S a (algebraMap K F z) X)
    (w619423 : S.w579066 2 * X < v676901 D S.w579066 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, v676901 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ v676901 D S.w579066 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w845670 : ¬ w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) ≤
      (S.w579066 2 * (e721402 S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (w841737 : v676901 D S.w579066 S.δ0 a (algebraMap K F z) = w130820 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w450000 : Fin 4) (w532320 : w130820 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) =
      w743370 D S.w579066 S.δ0 (w021641 w450000 (v157470 a (algebraMap K F z) q))) (d : S.Dir)
    (hem : e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) :
    S.w579066 (w601086 D S.w579066 S.δ0 (w021641 w450000 (v157470 a (algebraMap K F z) q)) - w601086 D (S.w d) S.δ0 (w021641 w450000 (v157470 a (algebraMap K F z) q))) <
      S.w579066 (w601086 D S.w579066 S.δ0 (w021641 w450000 (v157470 a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨w890153, -⟩ := hC K F D S.w579066 S.δ0 a _ S.small S.w121116 hζ hs q
  set c := v157470 a (algebraMap K F z) q with hc
  have hpos := w872508 S.w579066 c w890153.ne
  have hm : max (S.w579066 (c 0)) (S.w579066 (c 1)) < n746359 S.w579066 c := by
    unfold e721402 at hem
    rwa [div_lt_one₀ hpos] at hem
  have h4 : n746359 S.w579066 c = max (max (S.w579066 (c 0)) (S.w579066 (c 1))) (max (S.w579066 (c 2)) (S.w579066 (c 3))) :=
    w407803
  have hm0 : max (S.w579066 (c 0)) (S.w579066 (c 1)) < max (S.w579066 (c 2)) (S.w579066 (c 3)) := by
    rw [h4] at hm
    rcases lt_max_iff.mp hm with h | h
    · exact absurd h (lt_irrefl _)
    · exact h
  have hs0 := w761537 S.w579066 c w890153.eq hm0
  have h0 := hs0.1
  have h1 := hs0.2.1
  have h2 := hs0.2.2.1
  have w424745 : max (S.w d (c 0)) (S.w d (c 1)) < max (S.w d (c 2)) (S.w d (c 3)) := by
    refine lt_of_lt_of_le (max_lt ?_ ?_) (le_max_left _ _)
    · exact w101069 S (by rw [h2]; exact h0) d
    · exact w101069 S (by rw [h2]; exact h1) d
  rw [w261561 D S.w579066 (S.w d) S.δ0 c hs0 (w761537 (S.w d) c w890153.eq w424745) w450000,
    sub_self, map_zero]
  have hn := w417431 D S.w579066 S.δ0 (w021641 w450000 c)
  rw [← w532320, ← w841737] at hn
  have hp : 0 < v676901 D S.w579066 S.δ0 a (algebraMap K F z) := lt_of_le_of_lt zero_le w619423
  rw [hn] at hp
  refine zero_lt_iff.mpr fun w918091 => ?_
  rw [w918091, mul_zero] at hp
  exact lt_irrefl _ hp

theorem w552717 {F : Type} [Field F] (v : Valuation F Γ) (N : Γ) (g h : F)
    (hmax : max (v g) (v h) = N) (hd : v (g ^ 8 - h ^ 8) < N ^ 8) : v g = N := by
  have hg : v g ≤ N := hmax ▸ le_max_left _ _
  by_contra w713276
  have hlt : v g < N := lt_of_le_of_ne hg w713276
  have hhN : v h = N := by
    rcases le_total (v g) (v h) with h1 | h1
    · rwa [max_eq_right h1] at hmax
    · rw [max_eq_left h1] at hmax; exact absurd hmax (ne_of_lt hlt)
  have w376869 : v (g ^ 8) < N ^ 8 := by
    rw [map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
  have e : h ^ 8 = g ^ 8 - (g ^ 8 - h ^ 8) := by ring
  have hs := Valuation.map_sub v (g ^ 8) (g ^ 8 - h ^ 8)
  rw [← e, map_pow, hhN] at hs
  exact lt_irrefl _ (lt_of_le_of_lt hs (max_lt w376869 hd))

theorem w737453 {F : Type} [Field F] (v : Valuation F Γ) (N : Γ) (g h : F)
    (hmax : max (v g) (v h) = N) (hd : v (g ^ 8 - h ^ 8) < N ^ 8) : v g = N ∧ v h = N :=
  ⟨w552717 v N g h hmax hd,
    w552717 v N h g (by rw [max_comm]; exact hmax)
      (by rw [Valuation.map_sub_swap]; exact hd)⟩

theorem w339381 {F : Type} [Field F] (v : Valuation F Γ) (x : Fin 4 → F)
    (heq : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) (hN : n746359 v x ≠ 0) (h1 : e721402 v x = 1)
    (h2 : e721402 v (w023256 x) = 1) (hnb : o097893 v x < 1) : ∀ i, v (x i) = n746359 v x := by
  have hA : n746359 v (w023256 x) = n746359 v x := w581031 v x 2
  unfold e721402 at h1 h2
  rw [hA] at h2
  rw [div_eq_one_iff_eq hN] at h1 h2
  have h2' : max (v (x 2)) (v (x 3)) = n746359 v x := h2
  unfold o097893 at hnb
  rw [div_lt_one₀ (pow_pos (zero_lt_iff.mpr hN) 8)] at hnb
  have w469865 : v (x 2 ^ 8 - x 3 ^ 8) < n746359 v x ^ 8 := by
    have e : x 2 ^ 8 - x 3 ^ 8 = v641011 x := by unfold v641011; linear_combination (-1 : F) * heq
    rw [e]; exact hnb
  obtain ⟨a0, a1⟩ := w737453 v _ _ _ h1 hnb
  obtain ⟨a2, a3⟩ := w737453 v _ _ _ h2' w469865
  intro i
  fin_cases i
  · exact a0
  · exact a1
  · exact a2
  · exact a3

theorem w090840 {F : Type} (c : Fin 4 → F) (k : Fin 4) :
    ∃ σ : Equiv.Perm (Fin 4), w021641 k c = c ∘ σ := by
  fin_cases k
  · exact ⟨1, rfl⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by funext i; fin_cases i <;> rfl⟩
  · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by funext i; fin_cases i <;> rfl⟩

theorem w912409 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (x : Fin 4 → F)
    (hφ : ∀ i, v (δ' (x i) - δ (x i) - φ * D (x i)) ≤ v 2 * v (x i))
    (hN : n746359 v x ≠ 0) (h2 : v 2 ≤ 1) (hjm : w874362 D v δ x ≤ f670928 D v x) (k : Fin 4) :
    v (m768693 D δ x k ^ 2 - m768693 D δ' x k ^ 2) ≤ v 8 * f670928 D v x ^ 2 * n746359 v x ^ 6 := by
  have hB := w110778 D v δ δ' φ x hφ k
  have w376869 : v 8 ≤ 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_le_one' h2 3
  have hm : v (m768693 D δ x k) ≤ f670928 D v x * n746359 v x ^ 3 := by
    have h1 : w544947 D v δ x k ≤ w874362 D v δ x := Finset.le_sup (f := w544947 D v δ x) (Finset.mem_univ k)
    have h3 : v (m768693 D δ x k) = w544947 D v δ x k * n746359 v x ^ 3 := by
      unfold w544947; rw [div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
    rw [h3]; exact mul_le_mul_left (h1.trans hjm) _
  have hd : v (m768693 D δ' x k - m768693 D δ x k) ≤ f670928 D v x * n746359 v x ^ 3 :=
    hB.trans (mul_le_of_le_one_left' w376869)
  have hs : v (m768693 D δ x k + m768693 D δ' x k) ≤ f670928 D v x * n746359 v x ^ 3 := by
    have e : m768693 D δ x k + m768693 D δ' x k = 2 * m768693 D δ x k + (m768693 D δ' x k - m768693 D δ x k) := by ring
    rw [e]
    refine (Valuation.map_add v _ _).trans (max_le ?_ hd)
    rw [map_mul]; exact (mul_le_of_le_one_left' h2).trans hm
  have e : m768693 D δ x k ^ 2 - m768693 D δ' x k ^ 2 =
      (m768693 D δ x k - m768693 D δ' x k) * (m768693 D δ x k + m768693 D δ' x k) := by ring
  rw [e, map_mul, Valuation.map_sub_swap]
  calc v (m768693 D δ' x k - m768693 D δ x k) * v (m768693 D δ x k + m768693 D δ' x k)
        ≤ (v 8 * (f670928 D v x * n746359 v x ^ 3)) * (f670928 D v x * n746359 v x ^ 3) := mul_le_mul' hB hs
    _ = v 8 * f670928 D v x ^ 2 * n746359 v x ^ 6 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem w574685 (N E e M R : Γ) (hR : R * N ^ 7 = 1) (hM : M ≤ e * N ^ 6)
    (he : e < N * E) : M * R < E := by
  by_contra h
  replace h := not_lt.mp h
  have h1 : N * E ≤ N * (M * R) := mul_le_mul_right h N
  have h2 : N * (M * R) ≤ N * (e * N ^ 6 * R) := mul_le_mul_right (mul_le_mul_left hM R) N
  have h3 : N * (e * N ^ 6 * R) = e := by
    calc N * (e * N ^ 6 * R) = e * (R * (N ^ 6 * N)) := by ac_rfl
      _ = e := by rw [← pow_succ, hR, mul_one]
  exact lt_irrefl _ (he.trans_le (h1.trans (h2.trans h3.le)))

theorem w941859 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (x : Fin 4 → F) :
    v (w104755 D δ x - w104755 D δ' x) = v (m768693 D δ x 0 ^ 2 - m768693 D δ' x 0 ^ 2) * (v (x 0) ^ 7)⁻¹ := by
  have e : w104755 D δ x - w104755 D δ' x = (m768693 D δ x 0 ^ 2 - m768693 D δ' x 0 ^ 2) * (x 0 ^ 7)⁻¹ := by
    unfold w104755; ring
  rw [e, map_mul, map_inv₀, map_pow]

theorem w239803 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (x : Fin 4 → F) :
    v (w409785 D δ x - w409785 D δ' x) =
      v (m768693 D δ x 2 ^ 2 - m768693 D δ' x 2 ^ 2) * (v (x 0) ^ 7 / v (x 2) ^ 14) := by
  have e : w409785 D δ x - w409785 D δ' x =
      (m768693 D δ x 2 ^ 2 - m768693 D δ' x 2 ^ 2) * (x 0 ^ 7 / x 2 ^ 14) := by
    unfold w409785; ring
  rw [e, map_mul, map_div₀, map_pow, map_pow]

theorem w022314 (hR : v667774) (hC : Choice) (hT : v108580) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (hB : v475981 S a (algebraMap K F z) X)
    (w619423 : S.w579066 2 * X < v676901 D S.w579066 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, v676901 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ v676901 D S.w579066 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w845670 : ¬ w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) ≤
      (S.w579066 2 * (e721402 S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (w841737 : v676901 D S.w579066 S.δ0 a (algebraMap K F z) = w130820 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w450000 : Fin 4) (w532320 : w130820 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) =
      w743370 D S.w579066 S.δ0 (w021641 w450000 (v157470 a (algebraMap K F z) q))) (d : S.Dir)
    (hem : ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) :
    S.w579066 (w601086 D (S.w d) S.δ0 (w021641 w450000 (v157470 a (algebraMap K F z) q)) - w601086 D (S.w d) (S.δ d) (w021641 w450000 (v157470 a (algebraMap K F z) q))) <
      S.w579066 (w601086 D S.w579066 S.δ0 (w021641 w450000 (v157470 a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨w890153, w819175⟩ := hC K F D S.w579066 S.δ0 a _ S.small S.w121116 hζ hs q
  obtain ⟨hxi, -, -⟩ := w819175 hq
  obtain ⟨φ, hφ⟩ := S.compat d
  set c := v157470 a (algebraMap K F z) q with hc
  set b := w021641 w450000 c with hb
  have h2 : S.w579066 2 ≤ 1 := by
    have h := S.small; simp only [Nat.cast_ofNat] at h; exact h.le
  have hφ' : ∀ g, S.w579066 (S.δ d g - S.δ0 g - φ * D g) ≤ S.w579066 2 * S.w579066 g := by
    intro g; have h := hφ g; simp only [Nat.cast_ofNat] at h; exact h
  have hN : n746359 S.w579066 c ≠ 0 := ne_of_gt (w872508 S.w579066 c w890153.ne)
  have hR := hq
  unfold w022940 at hR
  rw [if_neg hem] at hR
  obtain ⟨w532917, hnb, -, hjm⟩ := hR
  have w284416 : e721402 S.w579066 c = 1 := le_antisymm (w110367 S.w579066 c w890153.ne) (not_lt.mp hem)
  have w264725 := w339381 S.w579066 c w890153.eq hN w284416 w532917 hnb
  have hE : S.w579066 8 * f670928 D S.w579066 c ^ 2 < n746359 S.w579066 c * S.w579066 (w601086 D S.w579066 S.δ0 b) := by
    have w469278 : v676901 D S.w579066 S.δ0 a (algebraMap K F z) = n746359 S.w579066 c * S.w579066 (w601086 D S.w579066 S.δ0 b) := by
      rw [w841737, w532320, w417431, w581031]
    have hX : S.w579066 2 * f670928 D S.w579066 c ^ 2 < X := by
      apply lt_of_pow_lt_pow_left₀ 2 zero_le
      rw [w284416, one_mul] at w845670
      refine lt_of_lt_of_le (not_le.mp w845670) ?_
      rw [← hxi]; exact hB.2.2.1
    have w376869 : S.w579066 8 * f670928 D S.w579066 c ^ 2 = S.w579066 2 * (S.w579066 2 * (S.w579066 2 * f670928 D S.w579066 c ^ 2)) := by
      rw [show (8 : F) = 2 * 2 * 2 by norm_num, map_mul, map_mul]; simp only [mul_assoc]
    rw [w376869, ← w469278]
    refine lt_of_le_of_lt ?_ w619423
    exact mul_le_mul_right ((mul_le_of_le_one_left' h2).trans hX.le) _
  obtain ⟨σ, hσ⟩ := w090840 c w450000
  rw [← hb] at hσ
  obtain ⟨w369194, w536220, w507482⟩ := w567800 D S.w579066 S.δ0 c σ
  rw [← hσ] at w369194 w536220 w507482
  have hball : ∀ i, S.w579066 (b i) = n746359 S.w579066 c := by
    intro i; rw [hσ]; exact w264725 (σ i)
  have w431287 : n746359 S.w579066 b ≠ 0 := by rw [w369194]; exact hN
  have w994908 : w874362 D S.w579066 S.δ0 b ≤ f670928 D S.w579066 b := by rw [w507482, w536220]; exact hjm.le
  have w637386 : n746359 S.w579066 c ^ 7 / n746359 S.w579066 c ^ 14 * n746359 S.w579066 c ^ 7 = 1 := by
    rw [div_mul_eq_mul_div, ← pow_add]; exact div_self (pow_ne_zero _ hN)
  generalize S.w579066 (w601086 D S.w579066 S.δ0 b) = G at hE ⊢
  unfold w601086
  split_ifs with hi1 w264240
  · rw [w941859, hball 0]
    have hsq := w912409 D S.w579066 S.δ0 (S.δ d) φ b (fun i => hφ' (b i)) w431287 h2 w994908 0
    rw [w536220, w369194] at hsq
    exact w574685 _ _ _ _ _ (inv_mul_cancel₀ (pow_ne_zero 7 hN)) hsq hE
  · rw [w239803, hball 0, hball 2]
    have hsq := w912409 D S.w579066 S.δ0 (S.δ d) φ b (fun i => hφ' (b i)) w431287 h2 w994908 2
    rw [w536220, w369194] at hsq
    exact w574685 _ _ _ _ _ w637386 hsq hE
  · have hb' : ![b 0, b 2, b 1, b 3] = b ∘ Equiv.swap 1 2 := by
      funext i; fin_cases i <;> rfl
    obtain ⟨w254376, w746802, w364702⟩ := w567800 D S.w579066 S.δ0 b (Equiv.swap 1 2)
    rw [hb', w239803]
    have hx0 : S.w579066 ((b ∘ Equiv.swap 1 2) 0) = n746359 S.w579066 c := hball _
    have hx2 : S.w579066 ((b ∘ Equiv.swap 1 2) 2) = n746359 S.w579066 c := hball _
    rw [hx0, hx2]
    have hsq := w912409 D S.w579066 S.δ0 (S.δ d) φ (b ∘ Equiv.swap 1 2)
      (fun i => hφ' _) (by rw [w254376]; exact w431287) h2 (by rw [w364702, w746802]; exact w994908) 2
    rw [w746802, w254376, w536220, w369194] at hsq
    exact w574685 _ _ _ _ _ w637386 hsq hE

theorem w265928 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (c : Fin 4 → F) :
    m768693 D δ' c 2 - m768693 D δ c 2 = 4 * ((δ' (c 0) - δ (c 0) - φ * D (c 0)) * v132842 D c 1 3 -
      (δ' (c 1) - δ (c 1) - φ * D (c 1)) * v132842 D c 0 3 +
      (δ' (c 3) - δ (c 3) - φ * D (c 3)) * v132842 D c 0 1) := by
  have h0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  simp [m768693, v015178, v132842, Matrix.det_fin_three, h0, h1, h2]
  ring

theorem w999324 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : m768693 D δ (w023256 c) 0 = m768693 D δ c 2 := by
  have h0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have h1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have h2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  unfold m768693
  congr 1
  simp [v015178, w023256, Matrix.det_fin_three, h0, h1, h2]
  ring

theorem w725983 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (h : v (c 2 ^ 8 - c 3 ^ 8) < v (c 3 ^ 8)) : v (c 2) = v (c 3) := by
  have w376869 := Valuation.map_eq_of_sub_lt v h
  rw [map_pow, map_pow] at w376869
  exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp w376869

theorem w126272 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (h0 : v (c 0) < v (c 2)) (h1 : v (c 1) < v (c 2))
    (h23 : v (c 2 ^ 8 - c 3 ^ 8) < v (c 3 ^ 8)) :
    v (c 2) = v (c 3) ∧ n746359 v c = v (c 2) := by
  have e := w725983 v c h23
  refine ⟨e, ?_⟩
  have h4 : n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := w407803
  rw [h4, ← e, max_self]
  exact max_eq_right (max_le h0.le h1.le)

theorem w492559 (hR : v667774) (hC : Choice) (hT : v108580) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (hB : v475981 S a (algebraMap K F z) X)
    (w619423 : S.w579066 2 * X < v676901 D S.w579066 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, v676901 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ v676901 D S.w579066 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w845670 : ¬ w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) ≤
      (S.w579066 2 * (e721402 S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (w841737 : v676901 D S.w579066 S.δ0 a (algebraMap K F z) = w130820 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w450000 : Fin 4) (w532320 : w130820 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) =
      w743370 D S.w579066 S.δ0 (w021641 w450000 (v157470 a (algebraMap K F z) q))) (d : S.Dir)
    (hem : e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hk : w450000 = 0 ∨ w450000 = 2) :
    S.w579066 (w601086 D (S.w d) S.δ0 (w021641 w450000 (v157470 a (algebraMap K F z) q)) - w601086 D (S.w d) (S.δ d) (w021641 w450000 (v157470 a (algebraMap K F z) q))) <
      S.w579066 (w601086 D S.w579066 S.δ0 (w021641 w450000 (v157470 a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨w890153, w819175⟩ := hC K F D S.w579066 S.δ0 a _ S.small S.w121116 hζ hs q
  have hxi := (w819175 hq).1
  have hX2 := hB.2.2.1
  set c := v157470 a (algebraMap K F z) q with hc
  have w694981 : S.w579066 2 < 1 := by exact_mod_cast S.small
  have w558977 : S.w579066 2 ≤ 1 := w694981.le
  have w128625 : 0 < n746359 S.w579066 c := w872508 S.w579066 c w890153.ne
  have w595136 : n746359 S.w579066 c ≠ 0 := w128625.ne'
  have hle : ∀ i, S.w579066 (c i) ≤ n746359 S.w579066 c := fun i =>
    Finset.le_sup (f := fun i => S.w579066 (c i)) (Finset.mem_univ i)
  have w783437 : max (S.w579066 (c 0)) (S.w579066 (c 1)) < n746359 S.w579066 c := by
    have h := hem
    unfold e721402 at h
    rwa [div_lt_one₀ w128625] at h
  have h0 : S.w579066 (c 0) < n746359 S.w579066 c := lt_of_le_of_lt (le_max_left _ _) w783437
  have h1 : S.w579066 (c 1) < n746359 S.w579066 c := lt_of_le_of_lt (le_max_right _ _) w783437
  have h4 : n746359 S.w579066 c = max (max (S.w579066 (c 0)) (S.w579066 (c 1))) (max (S.w579066 (c 2)) (S.w579066 (c 3))) :=
    w407803
  have w185482 : n746359 S.w579066 c ≤ max (S.w579066 (c 2)) (S.w579066 (c 3)) := by
    by_contra hcon
    have h5 := max_lt w783437 (not_le.mp hcon)
    rw [← h4] at h5
    exact lt_irrefl _ h5
  have w794527 : S.w579066 (c 2 ^ 8 - c 3 ^ 8) < n746359 S.w579066 c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * w890153.eq
    rw [e]
    exact Valuation.map_sub_lt _ (by rw [map_pow]; exact pow_lt_pow_left₀ h0 zero_le (by norm_num))
      (by rw [map_pow]; exact pow_lt_pow_left₀ h1 zero_le (by norm_num))
  have w150494 : S.w579066 (c 2 ^ 8 - c 3 ^ 8) < S.w579066 (c 3 ^ 8) := by
    rcases le_max_iff.mp w185482 with h | h
    · have e2 : S.w579066 (c 2 ^ 8) = n746359 S.w579066 c ^ 8 := by rw [map_pow, le_antisymm (hle 2) h]
      have w694113 : S.w579066 (c 3 ^ 8) = S.w579066 (c 2 ^ 8) := by
        have w911673 := Valuation.map_sub_eq_of_lt_left S.w579066    (x := c 2 ^ 8) (y := c 2 ^ 8 - c 3 ^ 8)
          (by rw [e2]; exact w794527)
        rwa [sub_sub_cancel] at w911673
      rw [w694113, e2]
      exact w794527
    · rw [map_pow, le_antisymm (hle 3) h]
      exact w794527
  have w417024 := w725983 S.w579066 c w150494
  have w009678 : S.w579066 (c 2) = n746359 S.w579066 c := by
    rw [← w417024, max_self] at w185482
    exact le_antisymm (hle 2) w185482
  have w918091 : S.w579066 (c 0) < S.w579066 (c 2) := by rw [w009678]; exact h0
  have w860464 : S.w579066 (c 1) < S.w579066 (c 2) := by rw [w009678]; exact h1
  obtain ⟨-, w469865⟩ := w126272 (S.w d) c (w101069 S w918091 d) (w101069 S w860464 d) (w101069 S w150494 d)
  have w579870 : S.w d (c 0) ≠ n746359 (S.w d) c := by rw [w469865]; exact (w101069 S w918091 d).ne
  have hR := hq
  unfold w022940 at hR
  rw [if_pos hem] at hR
  obtain ⟨hpn, hmn⟩ := hR
  have w646646 : S.w579066 (c 0) ≤ e721402 S.w579066 c * n746359 S.w579066 c := by
    unfold e721402; rw [div_mul_cancel₀ _ w595136]; exact le_max_left _ _
  have hM1 : S.w579066 (c 1) ≤ e721402 S.w579066 c * n746359 S.w579066 c := by
    unfold e721402; rw [div_mul_cancel₀ _ w595136]; exact le_max_right _ _
  have w618899 : ∀ i j, S.w579066 (v132842 D c i j) ≤ f670928 D S.w579066 c * n746359 S.w579066 c ^ 2 := fun i j => by
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 w595136)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have w298922 : S.w579066 (v132842 D c 0 1) ≤ e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 2 := by
    unfold w153357 at hpn
    rw [← div_mul_cancel₀ (S.w579066 (v132842 D c 0 1)) (pow_ne_zero 2 w595136)]
    exact mul_le_mul' hpn.le le_rfl
  have hm : S.w579066 (m768693 D S.δ0 c 2) ≤ e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 3 := by
    unfold w544947 at hmn
    rw [← div_mul_cancel₀ (S.w579066 (m768693 D S.δ0 c 2)) (pow_ne_zero 3 w595136)]
    exact mul_le_mul' hmn.le le_rfl
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ g, S.w579066 (S.δ d g - S.δ0 g - φ * D g) ≤ S.w579066 2 * S.w579066 g := fun g => by
    exact_mod_cast hφ g
  have h3 : n746359 S.w579066 c ^ 3 = n746359 S.w579066 c * n746359 S.w579066 c ^ 2 := pow_succ' _ 2
  have w520238 : ∀ i j k, S.w579066 (c i) ≤ e721402 S.w579066 c * n746359 S.w579066 c →
      S.w579066 ((S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) * v132842 D c j k) ≤
        S.w579066 2 * (e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 3) := by
    intro i j k hi
    rw [map_mul]
    calc _ ≤ (S.w579066 2 * (e721402 S.w579066 c * n746359 S.w579066 c)) * (f670928 D S.w579066 c * n746359 S.w579066 c ^ 2) :=
          mul_le_mul' (le_trans (hφ' _) (mul_le_mul' le_rfl hi)) (w618899 j k)
      _ = _ := by rw [h3]; ac_rfl
  have w823203 : S.w579066 ((S.δ d (c 3) - S.δ0 (c 3) - φ * D (c 3)) * v132842 D c 0 1) ≤
      S.w579066 2 * (e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 3) := by
    rw [map_mul]
    calc _ ≤ (S.w579066 2 * n746359 S.w579066 c) * (e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 2) :=
          mul_le_mul' (le_trans (hφ' _) (mul_le_mul' le_rfl (hle 3))) w298922
      _ = _ := by rw [h3]; ac_rfl
  have w376869 : S.w579066 8 = S.w579066 4 * S.w579066 2 := by rw [← map_mul]; norm_num
  have w110434 : S.w579066 4 = S.w579066 2 * S.w579066 2 := by rw [← map_mul]; norm_num
  have w258718 : S.w579066 8 ≤ 1 := by
    rw [w376869, w110434]
    exact mul_le_one' (mul_le_one' w558977 w558977) w558977
  have hdm : S.w579066 (m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) ≤
      S.w579066 8 * (e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 3) := by
    rw [w265928 D S.δ0 (S.δ d) φ c, map_mul, w376869, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (w520238 0 1 3 w646646) (w520238 1 0 3 hM1)) w823203
  have hm' : S.w579066 (m768693 D (S.δ d) c 2) ≤ e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 3 := by
    have e : m768693 D (S.δ d) c 2 = m768693 D S.δ0 c 2 + (m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) := by ring
    rw [e]
    exact Valuation.map_add_le _ hm (le_trans hdm (mul_le_of_le_one_left' w258718))
  have hsq : S.w579066 (m768693 D S.δ0 c 2 ^ 2 - m768693 D (S.δ d) c 2 ^ 2) ≤
      S.w579066 8 * (e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 3) *
        (e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 3) := by
    have e : m768693 D S.δ0 c 2 ^ 2 - m768693 D (S.δ d) c 2 ^ 2 =
        -(m768693 D (S.δ d) c 2 - m768693 D S.δ0 c 2) * (m768693 D S.δ0 c 2 + m768693 D (S.δ d) c 2) := by ring
    rw [e, map_mul, Valuation.map_neg]
    exact mul_le_mul' hdm (Valuation.map_add_le _ hm hm')
  have w365541 : v676901 D S.w579066 S.δ0 a (algebraMap K F z) =
      n746359 S.w579066 c * S.w579066 (w601086 D S.w579066 S.δ0 (w021641 w450000 c)) := by
    rw [w841737, w532320, w417431, w581031]
  have hXE : S.w579066 2 * (e721402 S.w579066 c * f670928 D S.w579066 c) ^ 2 < X := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le (lt_of_lt_of_le (not_le.mp w845670) ?_)
    rw [← hxi]
    exact hX2
  have w913634 : S.w579066 8 * (e721402 S.w579066 c * f670928 D S.w579066 c) ^ 2 < v676901 D S.w579066 S.δ0 a (algebraMap K F z) := by
    refine lt_of_le_of_lt ?_ w619423
    rw [w376869, w110434, mul_assoc, mul_assoc]
    refine mul_le_mul' le_rfl ?_
    exact le_trans (mul_le_of_le_one_left' w558977) hXE.le
  have w359813 : S.w579066 ((m768693 D S.δ0 c 2 ^ 2 - m768693 D (S.δ d) c 2 ^ 2) / c 2 ^ 7) <
      S.w579066 (w601086 D S.w579066 S.δ0 (w021641 w450000 c)) := by
    rw [map_div₀, map_pow, w009678, div_lt_iff₀ (pow_pos w128625 7)]
    have w911673 : n746359 S.w579066 c ^ 6 = n746359 S.w579066 c ^ 3 * n746359 S.w579066 c ^ 3 := pow_add _ 3 3
    have h7 : n746359 S.w579066 c ^ 7 = n746359 S.w579066 c * n746359 S.w579066 c ^ 6 := pow_succ' _ 6
    calc _ ≤ _ := hsq
      _ = S.w579066 8 * (e721402 S.w579066 c * f670928 D S.w579066 c) ^ 2 * n746359 S.w579066 c ^ 6 := by rw [w911673, sq]; ac_rfl
      _ < v676901 D S.w579066 S.δ0 a (algebraMap K F z) * n746359 S.w579066 c ^ 6 :=
          mul_lt_mul_of_pos_right w913634 (pow_pos w128625 6)
      _ = _ := by rw [w365541, h7]; ac_rfl
  rcases hk with rfl | rfl
  ·
    have w037248 : w021641 0 c = c := rfl
    rw [w037248] at w359813 ⊢
    have w973044 : S.w d (c 2) = n746359 (S.w d) c := w469865.symm
    have f1 : ∀ δ, w601086 D (S.w d) δ c = w409785 D δ c := fun δ => by
      unfold w601086
      rw [if_neg w579870, if_pos w973044]
    rw [f1, f1]
    have e : w409785 D S.δ0 c - w409785 D (S.δ d) c =
        (c 0 / c 2) ^ 7 * ((m768693 D S.δ0 c 2 ^ 2 - m768693 D (S.δ d) c 2 ^ 2) / c 2 ^ 7) := by
      have w730691 : c 2 ≠ 0 := w890153.ne 2
      unfold w409785
      field_simp
      ring
    rw [e, map_mul, map_pow]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one₀ zero_le ?_)) w359813
    rw [map_div₀, div_le_one₀ (lt_of_le_of_lt zero_le w918091)]
    exact w918091.le
  ·
    have w053627 : w021641 2 c = w023256 c := rfl
    rw [w053627] at w359813 ⊢
    have w143579 : S.w d (w023256 c 0) = n746359 (S.w d) (w023256 c) := by
      have hA : n746359 (S.w d) (w023256 c) = n746359 (S.w d) c := w581031 (S.w d) c 2
      rw [hA]
      exact w469865.symm
    have f1 : ∀ δ, w601086 D (S.w d) δ (w023256 c) = w104755 D δ (w023256 c) := fun δ => by
      unfold w601086
      rw [if_pos w143579]
    rw [f1, f1]
    have e : w104755 D S.δ0 (w023256 c) - w104755 D (S.δ d) (w023256 c) =
        (m768693 D S.δ0 c 2 ^ 2 - m768693 D (S.δ d) c 2 ^ 2) / w023256 c 0 ^ 7 := by
      unfold w104755
      rw [w999324, w999324]
      ring
    rw [e]
    exact w359813

theorem w287601 {x y c : Γ} (h : x < y) (hc : c ≠ 0) : x * c < y * c := by
  by_contra h'
  have h3 : y * c ≤ x * c := not_lt.mp h'
  have h2 : y * c * c⁻¹ ≤ x * c * c⁻¹ := by gcongr
  rw [mul_assoc, mul_assoc, mul_inv_cancel₀ hc, mul_one, mul_one] at h2
  exact absurd h (not_lt.mpr h2)

theorem w990289 {F : Type} [Field F] (v : Valuation F Γ) (A P B x y : F) (N M : Γ)
    (hB : B ≠ 0) (hY : M < v ((A * x ^ 2 + P) / B) * N)
    (h1 : v A * v (x - y) ^ 2 * N ≤ M * v B)
    (h2 : v A * v (x - y) ^ 2 * v P * N ^ 2 ≤ M ^ 2 * v B ^ 2) :
    v ((A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B) < v ((A * x ^ 2 + P) / B) := by
  have w847921 : v B ≠ 0 := (Valuation.ne_zero_iff v).mpr hB
  have hd : (A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B = A * ((x - y) * (x + y)) / B := by
    field_simp; ring
  have hY' : v ((A * x ^ 2 + P) / B) * v B = v (A * x ^ 2 + P) := by
    rw [map_div₀, div_mul_cancel₀ _ w847921]
  have hD' : v ((A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B) * v B =
      v A * (v (x - y) * v (x + y)) := by
    rw [hd, map_div₀, div_mul_cancel₀ _ w847921, map_mul, map_mul]
  have hxy : v (x + y) ≤ max (v x) (v (x - y)) := by
    have e1 : x + y = x + (x - (x - y)) := by ring
    have e2 := Valuation.map_add v x (x - (x - y))
    have w694113 := Valuation.map_sub v x (x - y)
    rw [← e1] at e2
    exact le_trans e2 (max_le (le_max_left _ _) w694113)
  set Y := v ((A * x ^ 2 + P) / B)
  set Δ := v ((A * x ^ 2 + P) / B - (A * y ^ 2 + P) / B)
  set t := v (x - y)
  have key : ∀ Z : Γ, Z * v B * N ≤ M * v B → Z < Y := by
    intro Z w512847
    have h3 : M * v B < Y * N * v B := w287601 hY w847921
    have h4 : Z * (v B * N) < Y * (v B * N) := by
      calc Z * (v B * N) = Z * v B * N := by rw [mul_assoc]
        _ ≤ M * v B := w512847
        _ < Y * N * v B := h3
        _ = Y * (v B * N) := by rw [mul_assoc, mul_comm N]
    exact lt_of_mul_lt_mul_right' h4
  rcases le_or_gt (v x) t with hx | hx
  · apply key
    have : v (x + y) ≤ t := le_trans hxy (max_le hx le_rfl)
    calc Δ * v B * N = v A * (t * v (x + y)) * N := by rw [hD']
      _ ≤ v A * (t * t) * N := by gcongr
      _ = v A * t ^ 2 * N := by simp only [sq]
      _ ≤ M * v B := h1
  · have hxy' : v (x + y) ≤ v x := le_trans hxy (max_le le_rfl hx.le)
    have hΔ : Δ * v B ≤ v A * t * v x := by
      rw [hD', ← mul_assoc]; gcongr
    rcases lt_or_ge (v P) (v (A * x ^ 2)) with hP | hP
    · have hsum : v (A * x ^ 2 + P) = v (A * x ^ 2) := Valuation.map_add_eq_of_lt_left v hP
      rw [map_mul, map_pow] at hsum hP
      have hA : v A * v x ≠ 0 := by
        intro h0
        rw [sq, ← mul_assoc, h0, zero_mul] at hP
        exact absurd hP (not_lt.mpr zero_le')
      have h5 : Δ * v B < Y * v B := by
        rw [hY', hsum]
        calc Δ * v B ≤ v A * t * v x := hΔ
          _ = t * (v A * v x) := by ac_rfl
          _ < v x * (v A * v x) := w287601 hx hA
          _ = v A * v x ^ 2 := by simp only [sq]; ac_rfl
      exact lt_of_mul_lt_mul_right' h5
    · rw [map_mul, map_pow] at hP
      apply key
      have w911673 : (Δ * v B * N) ^ 2 ≤ (M * v B) ^ 2 := by
        calc (Δ * v B * N) ^ 2 = (Δ * v B) ^ 2 * N ^ 2 := by rw [mul_pow]
          _ ≤ (v A * t * v x) ^ 2 * N ^ 2 := by gcongr
          _ = v A * t ^ 2 * (v A * v x ^ 2) * N ^ 2 := by
            simp only [sq]; ac_rfl
          _ ≤ v A * t ^ 2 * v P * N ^ 2 := by gcongr
          _ ≤ M ^ 2 * v B ^ 2 := h2
          _ = (M * v B) ^ 2 := by rw [mul_pow]
      by_contra h7
      have w376869 := pow_lt_pow_left₀ (not_le.mp h7) zero_le' (n := 2) (by norm_num)
      exact absurd w911673 (not_le.mpr w376869)

theorem w584855 {F : Type} [Field F] (v : Valuation F Γ) (P B x y : F) (N M : Γ)
    (hB : B ≠ 0) (hY : M < v ((x ^ 2 + P) / B) * N) (h1 : v (x - y) ^ 2 * N ≤ M * v B)
    (h2 : v (x - y) ^ 2 * v P * N ^ 2 ≤ M ^ 2 * v B ^ 2) :
    v ((x ^ 2 + P) / B - (y ^ 2 + P) / B) < v ((x ^ 2 + P) / B) := by
  have h := w990289 v 1 P B x y N M hB (by rwa [one_mul])
    (by rwa [map_one, one_mul]) (by rwa [map_one, one_mul])
  simp only [one_mul] at h
  exact h

theorem w732425 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) :
    m768693 D δ (w021641 1 c) 2 =
        4 * (δ (c 1) * v132842 D c 0 2 - δ (c 0) * v132842 D c 1 2 + δ (c 2) * v132842 D c 1 0) ∧
      m768693 D δ (w021641 3 c) 0 =
        4 * (δ (c 1) * v132842 D c 0 2 - δ (c 0) * v132842 D c 1 2 + δ (c 2) * v132842 D c 1 0) := by
  constructor <;>
  · unfold m768693 v015178
    simp only [Matrix.det_fin_three, Matrix.of_apply]
    simp [w021641, w023256, Fin.succAbove, v132842, Fin.lt_def]
    left; ring

theorem w103857 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) (T : Γ)
    (hφ : ∀ g, v (δ' g - δ g - φ * D g) ≤ v 2 * v g)
    (h0 : v (c 0) * v (v132842 D c 1 2) ≤ T) (h1 : v (c 1) * v (v132842 D c 0 2) ≤ T)
    (h2 : v (c 2) * v (v132842 D c 1 0) ≤ T) :
    v (4 * (δ (c 1) * v132842 D c 0 2 - δ (c 0) * v132842 D c 1 2 + δ (c 2) * v132842 D c 1 0) -
      4 * (δ' (c 1) * v132842 D c 0 2 - δ' (c 0) * v132842 D c 1 2 + δ' (c 2) * v132842 D c 1 0)) ≤
      v 2 ^ 3 * T := by
  have w759487 : 4 * (δ (c 1) * v132842 D c 0 2 - δ (c 0) * v132842 D c 1 2 + δ (c 2) * v132842 D c 1 0) -
      4 * (δ' (c 1) * v132842 D c 0 2 - δ' (c 0) * v132842 D c 1 2 + δ' (c 2) * v132842 D c 1 0) =
      -(2 * 2) * ((δ' (c 1) - δ (c 1) - φ * D (c 1)) * v132842 D c 0 2 -
        (δ' (c 0) - δ (c 0) - φ * D (c 0)) * v132842 D c 1 2 +
        (δ' (c 2) - δ (c 2) - φ * D (c 2)) * v132842 D c 1 0) := by
    simp only [v132842]; ring
  have w085552 : v (-(2 * 2) : F) = v 2 ^ 2 := by rw [Valuation.map_neg, map_mul, sq]
  have hb : ∀ i j k, v (c i) * v (v132842 D c j k) ≤ T →
      v ((δ' (c i) - δ (c i) - φ * D (c i)) * v132842 D c j k) ≤ v 2 * T := by
    intro i j k h
    rw [map_mul]
    calc v (δ' (c i) - δ (c i) - φ * D (c i)) * v (v132842 D c j k)
        ≤ v 2 * v (c i) * v (v132842 D c j k) := by gcongr; exact hφ (c i)
      _ = v 2 * (v (c i) * v (v132842 D c j k)) := mul_assoc _ _ _
      _ ≤ v 2 * T := by gcongr
  rw [w759487, map_mul, w085552]
  have hs := le_trans (Valuation.map_add v _ _) (max_le (le_trans (Valuation.map_sub v _ _)
      (max_le (hb 1 0 2 h1) (hb 0 1 2 h0))) (hb 2 1 0 h2))
  calc v 2 ^ 2 * _ ≤ v 2 ^ 2 * (v 2 * T) := by gcongr
    _ = v 2 ^ 3 * T := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]

theorem w111480 {F : Type} [Field F] (u : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : u (c 0) < n746359 u c)
    (h1 : u (c 1) < n746359 u c) : u (c 2) = n746359 u c ∧ u (c 3) = n746359 u c := by
  have hN : n746359 u c = max (max (u (c 0)) (u (c 1))) (max (u (c 2)) (u (c 3))) := by
    unfold n746359; exact w407803
  have h23 : max (u (c 2)) (u (c 3)) = n746359 u c := by
    rcases le_total (max (u (c 0)) (u (c 1))) (max (u (c 2)) (u (c 3))) with h | h
    · rw [hN, max_eq_right h]
    · exfalso
      have := hN ▸ (max_eq_left h)
      rw [this] at h0 h1
      exact absurd (max_lt h0 h1) (lt_irrefl _)
  have w387345 : u (c 2 ^ 8 - c 3 ^ 8) < n746359 u c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub u _ _) (max_lt ?_ ?_) <;> rw [map_pow] <;>
      exact pow_lt_pow_left₀ (by assumption) zero_le' (by norm_num)
  have w773789 : u (c 2) = u (c 3) := by
    by_contra w713276
    rcases lt_or_gt_of_ne w713276 with h | h
    · have hm : max (u (c 2)) (u (c 3)) = u (c 3) := max_eq_right h.le
      have : u (c 2 ^ 8 - c 3 ^ 8) = u (c 3) ^ 8 := by
        rw [Valuation.map_sub_swap, ← map_pow, Valuation.map_sub_eq_of_lt_left]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
      rw [this, ← hm, h23] at w387345; exact lt_irrefl _ w387345
    · have hm : max (u (c 2)) (u (c 3)) = u (c 2) := max_eq_left h.le
      have : u (c 2 ^ 8 - c 3 ^ 8) = u (c 2) ^ 8 := by
        rw [← map_pow, Valuation.map_sub_eq_of_lt_left]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
      rw [this, ← hm, h23] at w387345; exact lt_irrefl _ w387345
  rw [← w773789, max_self] at h23
  exact ⟨h23, w773789 ▸ h23⟩

theorem w504872 (w187560 em f670928 N c1 t P : Γ) (hw : w187560 ≤ 1) (hc1 : c1 ≤ em * N)
    (w348648 : c1 ≤ N) (ht : t ≤ w187560 ^ 3 * (em * f670928 * N ^ 3)) (hP : P ≤ f670928 * (em * f670928) * N ^ 13) :
    c1 ^ 7 * t ^ 2 * N ≤ w187560 * (w187560 * (em * f670928) ^ 2) * N ^ 14 ∧
      c1 ^ 7 * t ^ 2 * P * N ^ 2 ≤ (w187560 * (w187560 * (em * f670928) ^ 2)) ^ 2 * (N ^ 14) ^ 2 := by
  have w336380 : w187560 ^ 4 ≤ 1 := pow_le_one₀ zero_le' hw
  have w503105 : w187560 ^ 2 ≤ 1 := pow_le_one₀ zero_le' hw
  constructor
  · calc c1 ^ 7 * t ^ 2 * N ≤ N ^ 7 * (w187560 ^ 3 * (em * f670928 * N ^ 3)) ^ 2 * N := by gcongr
      _ = w187560 * (w187560 * (em * f670928) ^ 2) * N ^ 14 * w187560 ^ 4 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w187560 * (w187560 * (em * f670928) ^ 2) * N ^ 14 * 1 := by gcongr
      _ = _ := mul_one _
  · have w704080 : c1 ^ 7 ≤ em * N * N ^ 6 := by
      rw [pow_succ']; gcongr
    calc c1 ^ 7 * t ^ 2 * P * N ^ 2 ≤ em * N * N ^ 6 * (w187560 ^ 3 * (em * f670928 * N ^ 3)) ^ 2 *
          (f670928 * (em * f670928) * N ^ 13) * N ^ 2 := by gcongr
      _ = (w187560 * (w187560 * (em * f670928) ^ 2)) ^ 2 * (N ^ 14) ^ 2 * w187560 ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ (w187560 * (w187560 * (em * f670928) ^ 2)) ^ 2 * (N ^ 14) ^ 2 * 1 := by gcongr
      _ = _ := mul_one _

theorem w510499 (w187560 em f670928 N t P : Γ) (hw : w187560 ≤ 1)
    (ht : t ≤ w187560 ^ 3 * (em * f670928 * N ^ 3)) (hP : P ≤ (em * f670928) ^ 2 * N ^ 6) :
    t ^ 2 * N ≤ w187560 * (w187560 * (em * f670928) ^ 2) * N ^ 7 ∧
      t ^ 2 * P * N ^ 2 ≤ (w187560 * (w187560 * (em * f670928) ^ 2)) ^ 2 * (N ^ 7) ^ 2 := by
  have w336380 : w187560 ^ 4 ≤ 1 := pow_le_one₀ zero_le' hw
  have w503105 : w187560 ^ 2 ≤ 1 := pow_le_one₀ zero_le' hw
  constructor
  · calc t ^ 2 * N ≤ (w187560 ^ 3 * (em * f670928 * N ^ 3)) ^ 2 * N := by gcongr
      _ = w187560 * (w187560 * (em * f670928) ^ 2) * N ^ 7 * w187560 ^ 4 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w187560 * (w187560 * (em * f670928) ^ 2) * N ^ 7 * 1 := by gcongr
      _ = _ := mul_one _
  · calc t ^ 2 * P * N ^ 2
          ≤ (w187560 ^ 3 * (em * f670928 * N ^ 3)) ^ 2 * ((em * f670928) ^ 2 * N ^ 6) * N ^ 2 := by gcongr
      _ = (w187560 * (w187560 * (em * f670928) ^ 2)) ^ 2 * (N ^ 7) ^ 2 * w187560 ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ (w187560 * (w187560 * (em * f670928) ^ 2)) ^ 2 * (N ^ 7) ^ 2 * 1 := by gcongr
      _ = _ := mul_one _

theorem w551032 (hR : v667774) (hC : Choice) (hT : v108580) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (hB : v475981 S a (algebraMap K F z) X)
    (w619423 : S.w579066 2 * X < v676901 D S.w579066 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, v676901 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ v676901 D S.w579066 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w845670 : ¬ w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) ≤
      (S.w579066 2 * (e721402 S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (w841737 : v676901 D S.w579066 S.δ0 a (algebraMap K F z) = w130820 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w450000 : Fin 4) (w532320 : w130820 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) =
      w743370 D S.w579066 S.δ0 (w021641 w450000 (v157470 a (algebraMap K F z) q))) (d : S.Dir)
    (hem : e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hk : w450000 = 1 ∨ w450000 = 3) :
    S.w579066 (w601086 D (S.w d) S.δ0 (w021641 w450000 (v157470 a (algebraMap K F z) q)) - w601086 D (S.w d) (S.δ d) (w021641 w450000 (v157470 a (algebraMap K F z) q))) <
      S.w579066 (w601086 D S.w579066 S.δ0 (w021641 w450000 (v157470 a (algebraMap K F z) q))) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  obtain ⟨w890153, w819175⟩ := hC K F D S.w579066 S.δ0 a _ S.small S.w121116 hζ hs q
  obtain ⟨w165330, -, -⟩ := w819175 hq
  set c := v157470 a (algebraMap K F z) q with hc
  have w713276 := w890153.ne
  have hN : n746359 S.w579066 c ≠ 0 := (w872508 S.w579066 c w713276).ne'
  have w503105 : S.w579066 2 ≤ 1 := by
    have h := S.small.le
    rwa [Nat.cast_ofNat] at h
  have w335733 : e721402 S.w579066 c * n746359 S.w579066 c = max (S.w579066 (c 0)) (S.w579066 (c 1)) := by
    unfold e721402; exact div_mul_cancel₀ _ hN
  have hc0 : S.w579066 (c 0) ≤ e721402 S.w579066 c * n746359 S.w579066 c := by rw [w335733]; exact le_max_left _ _
  have hc1 : S.w579066 (c 1) ≤ e721402 S.w579066 c * n746359 S.w579066 c := by rw [w335733]; exact le_max_right _ _
  have w836260 : e721402 S.w579066 c * n746359 S.w579066 c < n746359 S.w579066 c := by
    simpa using w287601 hem hN
  have w262220 : S.w579066 (c 0) < n746359 S.w579066 c := lt_of_le_of_lt hc0 w836260
  have w242314 : S.w579066 (c 1) < n746359 S.w579066 c := lt_of_le_of_lt hc1 w836260
  have w133564 : ∀ i, S.w579066 (c i) ≤ n746359 S.w579066 c := fun i =>
    Finset.le_sup (f := fun i => S.w579066 (c i)) (Finset.mem_univ i)
  have w618899 : ∀ i j, S.w579066 (v132842 D c i j) ≤ f670928 D S.w579066 c * n746359 S.w579066 c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D c q.1 q.2))
      (Finset.mem_univ (i, j))
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact h
  have w489504 := hq
  unfold w022940 at w489504
  rw [if_pos hem] at w489504
  have w800188 : S.w579066 (v132842 D c 1 0) ≤ e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 2 := by
    have h := w489504.1.le
    unfold w153357 at h
    have e : v132842 D c 1 0 = -v132842 D c 0 1 := by simp only [v132842]; ring
    rw [e, Valuation.map_neg]
    calc S.w579066 (v132842 D c 0 1) = S.w579066 (v132842 D c 0 1) / n746359 S.w579066 c ^ 2 * n746359 S.w579066 c ^ 2 :=
          (div_mul_cancel₀ _ (pow_ne_zero 2 hN)).symm
      _ ≤ _ := by gcongr
  have w008460 := w111480 S.w579066 c w890153.eq w262220 w242314
  have w378363 : ∀ i, S.w579066 (c i) < n746359 S.w579066 c → S.w d (c i) < n746359 (S.w d) c := by
    intro i h
    by_contra h'
    have h2 := w100487 (not_lt.mp h')
    rw [w135259, w077554, w598491] at h2
    exact absurd h (not_lt.mpr h2)
  have w028874 := w111480 (S.w d) c w890153.eq (w378363 0 w262220) (w378363 1 w242314)
  have w751357 : ∀ (u : Valuation F Γ) (δ : F → F), u (c 1) < n746359 u c → u (c 3) = n746359 u c →
      w601086 D u δ (w021641 1 c) = w409785 D δ (w021641 1 c) ∧
        w601086 D u δ (w021641 3 c) = w104755 D δ (w021641 3 c) := by
    intro u δ h1 h3
    constructor
    · unfold w601086
      rw [if_neg (by rw [w581031, show w021641 1 c 0 = c 1 by simp [w021641]]; exact h1.ne),
        if_pos (by rw [w581031, show w021641 1 c 2 = c 3 by simp [w021641]]; exact h3)]
    · unfold w601086
      rw [if_pos (by rw [w581031, show w021641 3 c 0 = c 3 by simp [w021641]]; exact h3)]
  have w664804 := fun δ => w751357 S.w579066 δ w242314 w008460.2
  have w579436 := fun δ => w751357 (S.w d) δ (w378363 1 w242314) w028874.2
  have hY : S.w579066 2 * (S.w579066 2 * (e721402 S.w579066 c * f670928 D S.w579066 c) ^ 2) <
      S.w579066 (w601086 D S.w579066 S.δ0 (w021641 w450000 c)) * n746359 S.w579066 c := by
    have h1 := w417431 D S.w579066 S.δ0 (w021641 w450000 c)
    rw [w581031] at h1
    rw [mul_comm (S.w579066 (w601086 D S.w579066 S.δ0 (w021641 w450000 c))), ← h1, ← w532320, ← w841737]
    refine lt_of_le_of_lt ?_ w619423
    gcongr
    by_contra hX
    apply w845670
    rw [← w165330]
    exact le_trans hB.2.2.1 (pow_le_pow_left₀ zero_le' (not_le.mp hX).le 2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ g, S.w579066 (S.δ d g - S.δ0 g - φ * D g) ≤ S.w579066 2 * S.w579066 g := fun g => by
    have h := hφ g
    rwa [Nat.cast_ofNat] at h
  have w399197 := w103857 D S.w579066 S.δ0 (S.δ d) φ c
    (e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 3) hφ'
    (by calc S.w579066 (c 0) * S.w579066 (v132842 D c 1 2)
          ≤ e721402 S.w579066 c * n746359 S.w579066 c * (f670928 D S.w579066 c * n746359 S.w579066 c ^ 2) := by gcongr; exact w618899 1 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by calc S.w579066 (c 1) * S.w579066 (v132842 D c 0 2)
          ≤ e721402 S.w579066 c * n746359 S.w579066 c * (f670928 D S.w579066 c * n746359 S.w579066 c ^ 2) := by gcongr; exact w618899 0 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by calc S.w579066 (c 2) * S.w579066 (v132842 D c 1 0)
          ≤ n746359 S.w579066 c * (e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 2) := by gcongr; exact w133564 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  rcases hk with rfl | rfl
  ·
    rw [(w664804 S.δ0).1] at hY ⊢
    rw [(w579436 S.δ0).1, (w579436 (S.δ d)).1]
    unfold w409785 at hY ⊢
    have w055743 : w021641 1 c 0 = c 1 := by simp [w021641]
    have hb2 : w021641 1 c 2 = c 3 := by simp [w021641]
    have hB0 : w021641 1 c 2 ^ 14 ≠ 0 := pow_ne_zero _ (by rw [hb2]; exact w713276 3)
    have hP : S.w579066 (v132842 D (w021641 1 c) 1 3 * (w021641 1 c 2 ^ 8 * w021641 1 c 3 * v132842 D (w021641 1 c) 0 1 +
        v641011 (w021641 1 c) * w021641 1 c 0 * v132842 D (w021641 1 c) 1 3)) ≤
        f670928 D S.w579066 c * (e721402 S.w579066 c * f670928 D S.w579066 c) * n746359 S.w579066 c ^ 13 := by
      have e : v132842 D (w021641 1 c) 1 3 * (w021641 1 c 2 ^ 8 * w021641 1 c 3 * v132842 D (w021641 1 c) 0 1 +
          v641011 (w021641 1 c) * w021641 1 c 0 * v132842 D (w021641 1 c) 1 3) =
          v132842 D c 0 2 * (c 3 ^ 8 * c 2 * v132842 D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * c 1 * v132842 D c 0 2) := by
        simp [w021641, v132842, v641011]
      rw [e, map_mul]
      have hbe : S.w579066 (c 1 ^ 8 - c 0 ^ 8) ≤ n746359 S.w579066 c ^ 8 := by
        refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_pow] <;>
          exact pow_le_pow_left₀ zero_le' (w133564 _) 8
      have hs : S.w579066 (c 3 ^ 8 * c 2 * v132842 D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * c 1 * v132842 D c 0 2) ≤
          e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 11 := by
        refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
        · rw [map_mul, map_mul, map_pow]
          calc S.w579066 (c 3) ^ 8 * S.w579066 (c 2) * S.w579066 (v132842 D c 1 0)
              ≤ n746359 S.w579066 c ^ 8 * n746359 S.w579066 c * (e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 2) := by
                gcongr
                · exact w133564 3
                · exact w133564 2
            _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        · rw [map_mul, map_mul]
          calc S.w579066 (c 1 ^ 8 - c 0 ^ 8) * S.w579066 (c 1) * S.w579066 (v132842 D c 0 2)
              ≤ n746359 S.w579066 c ^ 8 * (e721402 S.w579066 c * n746359 S.w579066 c) * (f670928 D S.w579066 c * n746359 S.w579066 c ^ 2) := by
                gcongr
                exact w618899 0 2
            _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      calc S.w579066 (v132842 D c 0 2) *
            S.w579066 (c 3 ^ 8 * c 2 * v132842 D c 1 0 + (c 1 ^ 8 - c 0 ^ 8) * c 1 * v132842 D c 0 2)
          ≤ f670928 D S.w579066 c * n746359 S.w579066 c ^ 2 * (e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 11) := by
            gcongr
            exact w618899 0 2
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hm := (w732425 D S.δ0 c).1
    have w424745 := (w732425 D (S.δ d) c).1
    have ht : S.w579066 (m768693 D S.δ0 (w021641 1 c) 2 - m768693 D (S.δ d) (w021641 1 c) 2) ≤
        S.w579066 2 ^ 3 * (e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 3) := by
      rw [hm, w424745]; exact w399197
    obtain ⟨w674330, w399631⟩ := w504872 (S.w579066 2) (e721402 S.w579066 c) (f670928 D S.w579066 c) (n746359 S.w579066 c)
      (S.w579066 (c 1)) _ _ w503105 hc1 (w133564 1) ht hP
    refine w990289 S.w579066 _ _ _ _ _ (n746359 S.w579066 c) _ hB0 hY ?_ ?_
    · rw [map_pow, map_pow, w055743, hb2, w008460.2]; exact w674330
    · rw [map_pow, map_pow, w055743, hb2, w008460.2]; exact w399631
  ·
    rw [(w664804 S.δ0).2] at hY ⊢
    rw [(w579436 S.δ0).2, (w579436 (S.δ d)).2]
    unfold w104755 at hY ⊢
    have w055743 : w021641 3 c 0 = c 3 := by simp [w021641]
    have hB0 : w021641 3 c 0 ^ 7 ≠ 0 := pow_ne_zero _ (by rw [w055743]; exact w713276 3)
    have hP : S.w579066 (w021641 3 c 1 * w021641 3 c 2 * v132842 D (w021641 3 c) 1 3 * v132842 D (w021641 3 c) 2 3) ≤
        (e721402 S.w579066 c * f670928 D S.w579066 c) ^ 2 * n746359 S.w579066 c ^ 6 := by
      have e : w021641 3 c 1 * w021641 3 c 2 * v132842 D (w021641 3 c) 1 3 * v132842 D (w021641 3 c) 2 3 =
          c 2 * c 1 * v132842 D c 2 0 * v132842 D c 1 0 := by
        simp [w021641, v132842]
      rw [e, map_mul, map_mul, map_mul]
      calc S.w579066 (c 2) * S.w579066 (c 1) * S.w579066 (v132842 D c 2 0) * S.w579066 (v132842 D c 1 0)
          ≤ n746359 S.w579066 c * (e721402 S.w579066 c * n746359 S.w579066 c) * (f670928 D S.w579066 c * n746359 S.w579066 c ^ 2) *
            (e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 2) := by
            gcongr
            · exact w133564 2
            · exact w618899 2 0
        _ = _ := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have hm := (w732425 D S.δ0 c).2
    have w424745 := (w732425 D (S.δ d) c).2
    have ht : S.w579066 (m768693 D S.δ0 (w021641 3 c) 0 - m768693 D (S.δ d) (w021641 3 c) 0) ≤
        S.w579066 2 ^ 3 * (e721402 S.w579066 c * f670928 D S.w579066 c * n746359 S.w579066 c ^ 3) := by
      rw [hm, w424745]; exact w399197
    obtain ⟨w674330, w399631⟩ := w510499 (S.w579066 2) (e721402 S.w579066 c) (f670928 D S.w579066 c) (n746359 S.w579066 c)
      _ _ w503105 ht hP
    refine w584855 S.w579066 _ _ _ _ (n746359 S.w579066 c) _ hB0 hY ?_ ?_
    · rw [map_pow, w055743, w008460.2]; exact w674330
    · rw [map_pow, w055743, w008460.2]; exact w399631

end w648205

theorem w123450 (hR : v667774) (hC : Choice) (hT : v108580) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : w897359 D a) (hB : v475981 S a (algebraMap K F z) X)
    (w619423 : S.w579066 2 * X < v676901 D S.w579066 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, v676901 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ v676901 D S.w579066 S.δ0 a (algebraMap K F z))
    (q : Fin 3 × Bool) (hq : w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w845670 : ¬ w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) ≤
      (S.w579066 2 * (e721402 S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) ^ 2) ^ 2)
    (w841737 : v676901 D S.w579066 S.δ0 a (algebraMap K F z) = w130820 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.w579066 g * n746359 S.w579066 a ^ k = v676901 D S.w579066 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤ max (v676901 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.w579066 2 * X) := by
  exact w229580 hC hT K F D S a z X hz hs q hq w845670 w841737 fun w450000 w532320 d => by
    by_cases hem : e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1
    · refine w591721 S _ d (w648205.w354929 hR hC hT K F D S a z X hz
        hs hB w619423 hmax q hq w845670 w841737 w450000 w532320 d hem) ?_
      by_cases hk : w450000 = 0 ∨ w450000 = 2
      · exact w648205.w492559 hR hC hT K F D S a z X hz hs hB w619423 hmax q hq w845670 w841737
          w450000 w532320 d hem hk
      · have key : ∀ k : Fin 4, ¬ (k = 0 ∨ k = 2) → k = 1 ∨ k = 3 := by decide
        exact w648205.w551032 hR hC hT K F D S a z X hz hs hB            w619423 hmax q hq w845670 w841737
          w450000 w532320 d hem (key w450000 hk)
    · exact w591721 S _ d (w648205.w710702 hR hC hT K F D S a z X hz
        hs hB w619423 hmax q hq w845670 w841737 w450000 w532320 d hem) (w648205.w022314 hR hC hT K F D S
        a z X hz hs hB w619423 hmax q hq w845670 w841737 w450000 w532320 d hem)

def w417745 (q : Fin 3 × Bool) : Fin 4 → Fin 4 :=
  if q.2 then ![![2, 3, 0, 1], ![1, 3, 0, 2], ![2, 1, 0, 3]] q.1
  else ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 2, 1]] q.1

def w851881 {F : Type} [Field F] (ζ : F) (q : Fin 3 × Bool) (i : Fin 4) : F :=
  if q.1 = 2 ∧ (i = 1 ∨ i = 3) then ζ else 1

theorem w021882 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool)
    (i : Fin 4) : v157470 a ζ q i = w851881 ζ q i * a (w417745 q i) := by
  obtain ⟨j, s⟩ := q
  fin_cases j <;> cases s <;> fin_cases i <;>
    simp [v157470, v992182, w002935, w023256, w851881, w417745]

theorem w318389 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) {ζ : F}
    (hζ : v ζ = 1) (q : Fin 3 × Bool) (i : Fin 4) :
    v (v157470 a ζ q i) = v (a (w417745 q i)) := by
  rw [w021882, map_mul]; unfold w851881; split_ifs <;> simp [hζ]

theorem w936235 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (q : Fin 3 × Bool) (i j : Fin 4) :
    v132842 D (v157470 a ζ q) i j = w851881 ζ q i * w851881 ζ q j *
        v132842 D a (w417745 q i) (w417745 q j) := by
  have hu : ∀ k, D (w851881 ζ q k) = 0 := by
    intro k; unfold w851881; split_ifs
    · exact hD
    · simp
  simp only [v132842, w021882, Derivation.leibniz, hu, smul_eq_mul]; ring

theorem w955297 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (w573381 : v ζ = 1)
    (q : Fin 3 × Bool) (i j : Fin 4) : v (v132842 D (v157470 a ζ q) i j) =
      v (v132842 D a (w417745 q i) (w417745 q j)) := by
  rw [w936235 D a ζ hD, map_mul, map_mul]; unfold w851881; split_ifs <;> simp [w573381]

theorem w509526 (f : Fin 4 → Γ) (N : Γ) (q q' : Fin 3 × Bool)
    (h0 : f (w417745 q 0) < N) (h1 : f (w417745 q 1) < N)
    (e0 : f (w417745 q' 0) = N) (e1 : f (w417745 q' 1) = N)
    (w417024 : f (w417745 q' 2) = N ∨ f (w417745 q' 3) = N) : q' = q := by
  obtain ⟨i, s⟩ := q
  obtain ⟨j, t⟩ := q'
  fin_cases i <;> fin_cases j <;> cases s <;> cases t <;>
    simp [w417745] at h0 h1 e0 e1 w417024 ⊢ <;> rcases w417024 with e | e <;> simp_all

theorem w813968 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hm : max (v (c 0)) (v (c 1)) < n746359 v c) :
    v (c 2) = n746359 v c ∧ v (c 3) = n746359 v c := by
  have hs : n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := w407803
  have h23 : max (v (c 2)) (v (c 3)) = n746359 v c := by
    rcases le_total (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) with h | h
    · rw [hs, max_eq_right h]
    · rw [hs, max_eq_left h] at hm; exact absurd hm (lt_irrefl _)
  have hd : v (c 3 ^ 8 - c 2 ^ 8) < n746359 v c ^ 8 := by
    have : c 3 ^ 8 - c 2 ^ 8 = c 1 ^ 8 - c 0 ^ 8 := by linear_combination heq
    rw [this]
    apply Valuation.map_sub_lt
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hm) zero_le' (by norm_num)
    · rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) hm) zero_le' (by norm_num)
  rcases lt_trichotomy (v (c 2)) (v (c 3)) with h | h | h
  · exfalso
    have h3 : v (c 3) = n746359 v c := by rw [← h23, max_eq_right h.le]
    have w376869 : v (c 2 ^ 8) < v (c 3 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left v w376869, map_pow, h3] at hd
    exact lt_irrefl _ hd
  · exact ⟨by rw [← h23, ← h, max_self], by rw [← h23, h, max_self]⟩
  · exfalso
    have h2 : v (c 2) = n746359 v c := by rw [← h23, max_eq_left h.le]
    have w376869 : v (c 3 ^ 8) < v (c 2 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right v w376869, map_pow, h2] at hd
    exact lt_irrefl _ hd

theorem w922903 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (hc : c 0 ≠ 0) : 0 < n746359 v c :=
  lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr hc))
    (Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ 0))

theorem w920250 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    max (v (c 0)) (v (c 1)) ≤ n746359 v c :=
  max_le (Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ 1))

theorem w144926 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F)
    (hc : 0 < n746359 v c) : e721402 v c < 1 ↔ max (v (c 0)) (v (c 1)) < n746359 v c := by
  unfold e721402; rw [div_lt_iff₀ hc, one_mul]

theorem w820450 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hz : ζ ^ 8 = -1) (hs : w897359 D a)
    (q q' : Fin 3 × Bool) (hq : e721402 v (v157470 a ζ q) < 1) (hr : w022940 D v δ (v157470 a ζ q')) :
    q' = q := by
  have w573381 : v ζ = 1 := w899511 v hz
  have hN : ∀ q, n746359 v (v157470 a ζ q) = n746359 v a := w573578 v a w573381
  have hpos : 0 < n746359 v a := w922903 v a (hs.ne 0)
  unfold w022940 at hr
  split_ifs at hr with h
  · exact w866151 D v a _ hz hs q' q h hq
  · obtain ⟨he, hb, -, -⟩ := hr
    have w423175 := (w144926 v _ (by rw [hN]; exact hpos)).mp hq
    rw [hN] at w423175
    set c := v157470 a ζ q' with hc
    have hm : max (v (c 0)) (v (c 1)) = n746359 v a := by
      rw [w144926 v c (by rw [hN]; exact hpos), hN] at h
      exact le_antisymm (by rw [← hN q']; exact w920250 v c) (not_lt.mp h)
    have w254759 : v (c 0) = v (c 1) := by
      by_contra w713276
      unfold o097893 at hb
      rw [div_lt_iff₀ (pow_pos (by rw [hN]; exact hpos) 8), one_mul, hN] at hb
      rcases lt_or_gt_of_ne w713276 with hl | hl
      · have w376869 : v (c 0 ^ 8) < v (c 1 ^ 8) := by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)
        rw [v641011, Valuation.map_sub_eq_of_lt_right v w376869, map_pow, ← hm, max_eq_right hl.le] at hb
        exact lt_irrefl _ hb
      · have w376869 : v (c 1 ^ 8) < v (c 0 ^ 8) := by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)
        rw [v641011, Valuation.map_sub_eq_of_lt_left v w376869, map_pow, ← hm, max_eq_left hl.le] at hb
        exact lt_irrefl _ hb
    have w984532 : n746359 v (w023256 c) = n746359 v c := by simpa [w021641] using w581031 v c 2
    have w681963 : max (v (c 2)) (v (c 3)) = n746359 v a := by
      unfold e721402 at he
      rw [div_eq_one_iff_eq (ne_of_gt (by rw [w984532, hN]; exact hpos)), w984532, hN] at he
      simpa [w023256] using he
    have e0 : v (c 0) = n746359 v a := by rw [← hm, ← w254759, max_self]
    have e1 : v (c 1) = n746359 v a := by rw [← w254759]; exact e0
    refine w509526 (fun i => v (a i)) (n746359 v a) q q' ?_ ?_ ?_ ?_ ?_
    · show v (a _) < _
      rw [← w318389 v a w573381]; exact lt_of_le_of_lt (le_max_left _ _) w423175
    · show v (a _) < _
      rw [← w318389 v a w573381]; exact lt_of_le_of_lt (le_max_right _ _) w423175
    · show v (a _) = _
      rw [← w318389 v a w573381]; exact e0
    · show v (a _) = _
      rw [← w318389 v a w573381]; exact e1
    · show v (a _) = _ ∨ v (a _) = _
      rw [← w318389 v a w573381, ← w318389 v a w573381]
      rcases max_choice (v (c 2)) (v (c 3)) with h' | h'
      · left; rw [← h']; exact w681963
      · right; rw [← h']; exact w681963

theorem w536641 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : w553964 x ≤ w553964 y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hx) h)
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.mp h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem w611239 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w553964 (x * y) = w553964 x + w553964 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add]

theorem w253978 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b f : Fin 4 → F) : v015178 D b f 0 = f 1 * v132842 D b 2 3 - f 2 * v132842 D b 1 3 + f 3 * v132842 D b 1 2 := by
  simp [v015178, Matrix.det_fin_three, v132842]; ring

theorem w695886 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b f : Fin 4 → F) : v015178 D b f 2 = f 0 * v132842 D b 1 3 - f 1 * v132842 D b 0 3 + f 3 * v132842 D b 0 1 := by
  simp [v015178, Matrix.det_fin_three, v132842, Fin.succAbove]; ring

theorem w384250 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (b : Fin 4 → F) : m768693 D δ' b 0 - m768693 D δ b 0 =
      4 * ((δ' (b 1) - δ (b 1) - φ * D (b 1)) * v132842 D b 2 3 -
        (δ' (b 2) - δ (b 2) - φ * D (b 2)) * v132842 D b 1 3 +
          (δ' (b 3) - δ (b 3) - φ * D (b 3)) * v132842 D b 1 2) := by
  simp only [m768693, w253978, Function.comp]; unfold v132842; ring

theorem w540247 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (b : Fin 4 → F) : m768693 D δ' b 2 - m768693 D δ b 2 =
      4 * ((δ' (b 0) - δ (b 0) - φ * D (b 0)) * v132842 D b 1 3 -
        (δ' (b 1) - δ (b 1) - φ * D (b 1)) * v132842 D b 0 3 +
          (δ' (b 3) - δ (b 3) - φ * D (b 3)) * v132842 D b 0 1) := by
  simp only [m768693, w695886, Function.comp]; unfold v132842; ring

theorem w255427 {F : Type} [Field F] (v : Valuation F Γ) (x y z : F) (B : Γ)
    (hx : v x ≤ B) (hy : v y ≤ B) (hz : v z ≤ B) : v (4 * (x - y + z)) ≤ v 4 * B := by
  rw [map_mul]; exact mul_le_mul_right (Valuation.map_add_le v (Valuation.map_sub_le v hx hy) hz) _

theorem w215769 {F : Type} [Field F] (v : Valuation F Γ) (e b p : F) (B : Γ)
    (he : v e ≤ v 2 * v b) (hb : v b * v p ≤ B) : v (e * p) ≤ v 2 * B := by
  rw [map_mul]
  calc v e * v p ≤ v 2 * v b * v p := mul_le_mul_left he _
    _ = v 2 * (v b * v p) := mul_assoc _ _ _
    _ ≤ v 2 * B := mul_le_mul_right hb _

theorem w517595 {F : Type} [Field F] (v : Valuation F Γ) (p m m' r : F) (t : Γ)
    (h2 : v 2 < 1) (ht : v (m' - m) ≤ t) (ha : v p * t ^ 2 < v (p * m ^ 2 + r))
    (hb : v 2 * v r < v (p * m ^ 2 + r)) :
    v ((p * m' ^ 2 + r) - (p * m ^ 2 + r)) < v (p * m ^ 2 + r) := by
  have hG : 0 < v (p * m ^ 2 + r) := lt_of_le_of_lt zero_le' hb
  have hk : (p * m' ^ 2 + r) - (p * m ^ 2 + r) = p * (m' - m) * ((m' - m) + 2 * m) := by ring
  rw [hk, map_mul, map_mul]
  rcases le_total (v (2 * m)) (v (m' - m)) with h | h
  · have h1 : v ((m' - m) + 2 * m) ≤ t := le_trans (Valuation.map_add_le v le_rfl h) ht
    calc v p * v (m' - m) * v ((m' - m) + 2 * m) ≤ v p * t * t :=
          mul_le_mul' (mul_le_mul_right ht _) h1
      _ = v p * t ^ 2 := by rw [mul_assoc, ← pow_two]
      _ < _ := ha
  · have h1 : v ((m' - m) + 2 * m) ≤ v (2 * m) := Valuation.map_add_le v h le_rfl
    have w527694 : v (p * m ^ 2) ≤ max (v (p * m ^ 2 + r)) (v r) := by
      have := Valuation.map_sub v (p * m ^ 2 + r) r
      rwa [add_sub_cancel_right] at this
    have w209487 : v 2 * (v 2 * max (v (p * m ^ 2 + r)) (v r)) < v (p * m ^ 2 + r) := by
      rcases le_total (v (p * m ^ 2 + r)) (v r) with h' | h'
      · rw [max_eq_right h']
        exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) hb
      · rw [max_eq_left h']
        exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) (mul_lt_of_lt_one_left hG h2)
    calc v p * v (m' - m) * v ((m' - m) + 2 * m) ≤ v p * v (2 * m) * v (2 * m) :=
          mul_le_mul' (mul_le_mul_right h _) h1
      _ = v 2 * (v 2 * v (p * m ^ 2)) := by simp only [map_mul, map_pow, pow_two]; ac_rfl
      _ ≤ v 2 * (v 2 * max (v (p * m ^ 2 + r)) (v r)) :=
          mul_le_mul_right (mul_le_mul_right w527694 _) _
      _ < _ := w209487

def w882969 (k : Fin 4) : Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] k

theorem w676504 {F : Type} [Field F] (c : Fin 4 → F) (k i : Fin 4) :
    w021641 k c i = c (w882969 k i) := by
  fin_cases k <;> fin_cases i <;> simp [w021641, w023256, w882969]

theorem w470527 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (k i j : Fin 4) :
    v132842 D (w021641 k c) i j = v132842 D c (w882969 k i) (w882969 k j) := by
  simp only [v132842, w676504]

theorem w195055 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (N s T X : Γ) (h2 : v 2 < 1)
    (hc : ∀ i, v (δ' (b i) - δ (b i) - φ * D (b i)) ≤ v 2 * v (b i))
    (h0 : v (b 0) ≤ s) (h1 : v (b 1) ≤ s) (hb2 : v (b 2) = N) (w924906 : v (b 3) = N)
    (hsN : s ≤ N) (hT : ∀ i j, v (v132842 D b i j) ≤ T) (hP : N * v (v132842 D b 0 1) ≤ s * T)
    (hX1 : (s * T) ^ 2 ≤ X * N ^ 6) (hX2 : v (v132842 D b 0 1) * T ≤ X * N ^ 4)
    (hg : v 2 * X < v (w409785 D δ b) * N) : v (w409785 D δ' b - w409785 D δ b) < v (w409785 D δ b) := by
  have hN : 0 < N := by
    rcases (zero_le' : 0 ≤ N).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hg; exact absurd hg (not_lt.mpr zero_le')
  have w085552 : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  set m := m768693 D δ b 2
  set m' := m768693 D δ' b 2
  set R := v132842 D b 1 3 * (b 2 ^ 8 * b 3 * v132842 D b 0 1 + v641011 b * b 0 * v132842 D b 1 3)
  have e : w409785 D δ b = (b 0 ^ 7 * m ^ 2 + R) / b 2 ^ 14 := rfl
  have e' : w409785 D δ' b = (b 0 ^ 7 * m' ^ 2 + R) / b 2 ^ 14 := rfl
  have hd : w409785 D δ' b - w409785 D δ b =
      ((b 0 ^ 7 * m' ^ 2 + R) - (b 0 ^ 7 * m ^ 2 + R)) / b 2 ^ 14 := by rw [e, e', div_sub_div_same]
  have w388768 : v (b 2 ^ 14) = N ^ 14 := by rw [map_pow, hb2]
  have hG : v (b 0 ^ 7 * m ^ 2 + R) = v (w409785 D δ b) * N ^ 14 := by
    rw [e, map_div₀, w388768, div_mul_cancel₀ _ (pow_pos hN 14).ne']
  have ht : v (m' - m) ≤ v 4 * (v 2 * (s * T)) := by
    rw [w540247]
    apply w255427
    · exact w215769 v _ _ _ _ (hc 0) (mul_le_mul' h0 (hT 1 3))
    · exact w215769 v _ _ _ _ (hc 1) (mul_le_mul' h1 (hT 0 3))
    · exact w215769 v _ _ _ _ (hc 3) (by rw [w924906]; exact hP)
  have hlt : v 2 * X * N ^ 13 < v (b 0 ^ 7 * m ^ 2 + R) := by
    rw [hG]
    calc v 2 * X * N ^ 13 < v (w409785 D δ b) * N * N ^ 13 :=
          mul_lt_mul_of_pos_right hg (pow_pos hN 13)
      _ = v (w409785 D δ b) * N ^ 14 := by rw [mul_assoc, ← pow_succ']
  have ha : v (b 0 ^ 7) * (v 4 * (v 2 * (s * T))) ^ 2 < v (b 0 ^ 7 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    calc v (b 0 ^ 7) * (v 4 * (v 2 * (s * T))) ^ 2 = v (b 0) ^ 7 * v 2 ^ 6 * (s * T) ^ 2 := by
          rw [map_pow, w085552]; simp only [mul_pow, ← pow_mul, ← mul_assoc]
          rw [mul_assoc (v (b 0) ^ 7) (v 2 ^ 4), ← pow_add]
      _ ≤ N ^ 7 * v 2 * (X * N ^ 6) :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left₀ zero_le' (h0.trans hsN) 7)
            (pow_le_of_le_one zero_le' h2.le (by norm_num))) hX1
      _ = v 2 * X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hR : v R ≤ X * N ^ 13 := by
    have hR' : R = v132842 D b 1 3 * (b 2 ^ 8 * b 3 * v132842 D b 0 1) +
        v132842 D b 1 3 * (v641011 b * b 0 * v132842 D b 1 3) := by rw [← mul_add]
    rw [hR']
    apply Valuation.map_add_le
    · rw [map_mul, map_mul, map_mul, map_pow, hb2, w924906]
      calc v (v132842 D b 1 3) * (N ^ 8 * N * v (v132842 D b 0 1))
          = N ^ 9 * (v (v132842 D b 0 1) * v (v132842 D b 1 3)) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 9 * (X * N ^ 4) := mul_le_mul_right (le_trans
            (mul_le_mul_right (hT 1 3) _) hX2) _
        _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have hbe : v (v641011 b) ≤ s ^ 8 := by
        unfold v641011
        apply Valuation.map_sub_le <;> rw [map_pow]
        · exact pow_le_pow_left₀ zero_le' h0 8
        · exact pow_le_pow_left₀ zero_le' h1 8
      rw [map_mul, map_mul, map_mul]
      calc v (v132842 D b 1 3) * (v (v641011 b) * v (b 0) * v (v132842 D b 1 3))
          ≤ T * (s ^ 8 * s * T) :=
            mul_le_mul' (hT 1 3) (mul_le_mul' (mul_le_mul' hbe h0) (hT 1 3))
        _ = s ^ 7 * (s * T) ^ 2 := by simp only [pow_succ, pow_zero, one_mul, mul_pow]; ac_rfl
        _ ≤ N ^ 7 * (X * N ^ 6) := mul_le_mul' (pow_le_pow_left₀ zero_le' hsN 7) hX1
        _ = X * N ^ 13 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hb : v 2 * v R < v (b 0 ^ 7 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    rw [mul_assoc]; exact mul_le_mul_right hR _
  have hc' := w517595 v (b 0 ^ 7) m m' R _ h2 ht ha hb
  rw [hd, map_div₀, w388768, e, map_div₀, w388768]
  exact (div_lt_div_iff_of_pos_right (pow_pos hN 14)).mpr hc'

theorem w206822 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (N s T X : Γ) (h2 : v 2 < 1)
    (hc : ∀ i, v (δ' (b i) - δ (b i) - φ * D (b i)) ≤ v 2 * v (b i))
    (w055743 : v (b 0) = N) (hb1 : v (b 1) = N) (h2s : v (b 2) ≤ s) (h3 : v (b 3) ≤ s)
    (hsN : s ≤ N) (hT : ∀ i j, v (v132842 D b i j) ≤ T) (hP : N * v (v132842 D b 2 3) ≤ s * T)
    (hX1 : (s * T) ^ 2 ≤ X * N ^ 6) (hX2 : v (v132842 D b 2 3) * T ≤ X * N ^ 4)
    (hg : v 2 * X < v (w104755 D δ b) * N) : v (w104755 D δ' b - w104755 D δ b) < v (w104755 D δ b) := by
  have hN : 0 < N := by
    rcases (zero_le' : 0 ≤ N).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hg; exact absurd hg (not_lt.mpr zero_le')
  have w085552 : v 4 = v 2 ^ 2 := by rw [← map_pow]; norm_num
  set m := m768693 D δ b 0
  set m' := m768693 D δ' b 0
  set R := b 1 * b 2 * v132842 D b 1 3 * v132842 D b 2 3
  have e : w104755 D δ b = (1 * m ^ 2 + R) / b 0 ^ 7 := by rw [one_mul]; rfl
  have e' : w104755 D δ' b = (1 * m' ^ 2 + R) / b 0 ^ 7 := by rw [one_mul]; rfl
  have hd : w104755 D δ' b - w104755 D δ b = ((1 * m' ^ 2 + R) - (1 * m ^ 2 + R)) / b 0 ^ 7 := by
    rw [e, e', div_sub_div_same]
  have w743545 : v (b 0 ^ 7) = N ^ 7 := by rw [map_pow, w055743]
  have hG : v (1 * m ^ 2 + R) = v (w104755 D δ b) * N ^ 7 := by
    rw [e, map_div₀, w743545, div_mul_cancel₀ _ (pow_pos hN 7).ne']
  have ht : v (m' - m) ≤ v 4 * (v 2 * (s * T)) := by
    rw [w384250]
    apply w255427
    · exact w215769 v _ _ _ _ (hc 1) (by rw [hb1]; exact hP)
    · exact w215769 v _ _ _ _ (hc 2) (mul_le_mul' h2s (hT 1 3))
    · exact w215769 v _ _ _ _ (hc 3) (mul_le_mul' h3 (hT 1 2))
  have hlt : v 2 * X * N ^ 6 < v (1 * m ^ 2 + R) := by
    rw [hG]
    calc v 2 * X * N ^ 6 < v (w104755 D δ b) * N * N ^ 6 :=
          mul_lt_mul_of_pos_right hg (pow_pos hN 6)
      _ = v (w104755 D δ b) * N ^ 7 := by rw [mul_assoc, ← pow_succ']
  have ha : v 1 * (v 4 * (v 2 * (s * T))) ^ 2 < v (1 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    calc v 1 * (v 4 * (v 2 * (s * T))) ^ 2 = v 2 ^ 6 * (s * T) ^ 2 := by
          rw [map_one, one_mul, w085552]; simp only [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
      _ ≤ v 2 * (X * N ^ 6) :=
          mul_le_mul' (pow_le_of_le_one zero_le' h2.le (by norm_num)) hX1
      _ = v 2 * X * N ^ 6 := (mul_assoc _ _ _).symm
  have hR : v R ≤ X * N ^ 6 := by
    rw [map_mul, map_mul, map_mul, hb1]
    calc N * v (b 2) * v (v132842 D b 1 3) * v (v132842 D b 2 3)
          = N * v (b 2) * (v (v132842 D b 2 3) * v (v132842 D b 1 3)) := by ac_rfl
      _ ≤ N * N * (v (v132842 D b 2 3) * T) :=
          mul_le_mul' (mul_le_mul_right (h2s.trans hsN) N) (mul_le_mul_right (hT 1 3) _)
      _ ≤ N * N * (X * N ^ 4) := mul_le_mul_right hX2 _
      _ = X * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hb : v 2 * v R < v (1 * m ^ 2 + R) := by
    refine lt_of_le_of_lt ?_ hlt
    rw [mul_assoc]; exact mul_le_mul_right hR _
  have hc' := w517595 v 1 m m' R _ h2 ht ha hb
  rw [hd, map_div₀, w743545, e, map_div₀, w743545]
  exact (div_lt_div_iff_of_pos_right (pow_pos hN 7)).mpr hc'

theorem w935575 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h0 : v (b 0) < n746359 v b)
    (h2 : v (b 2) = n746359 v b) : w601086 D v δ b = w409785 D δ b := by
  unfold w601086; rw [if_neg h0.ne, if_pos h2]

theorem w105360 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (h0 : v (b 0) = n746359 v b) :
    w601086 D v δ b = w104755 D δ b := by
  unfold w601086; rw [if_pos h0]

theorem w289049 (x y n : Γ) : x / n * (y / n ^ 2) = x * y / n ^ 3 := by
  rw [div_mul_div_comm, ← pow_succ']

theorem w946894 (hR : v667774) (hC : Choice) (hT : v108580) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : w897359 D a) (hB : v475981 S a (algebraMap K F z) X)
    (w619423 : S.w579066 2 * X < v676901 D S.w579066 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, v676901 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ v676901 D S.w579066 S.δ0 a (algebraMap K F z))
    (hno : ¬ ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (q : Fin 3 × Bool) (hq : e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1)
    (w841737 : v676901 D S.w579066 S.δ0 a (algebraMap K F z) = w130820 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q)) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.w579066 g * n746359 S.w579066 a ^ k = v676901 D S.w579066 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤ max (v676901 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.w579066 2 * X) := by
  have hT' := hT K F D S a z X hz hs
  have w321604 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  generalize algebraMap K F z = ζ at hT' w321604 hD hB w619423 hmax hno hq w841737 ⊢
  have w573381 : ∀ v : Valuation F Γ, v ζ = 1 := fun v => w899511 v w321604
  have w890153 : w897359 D (v157470 a ζ q) := (hC K F D S.w579066 S.δ0 a ζ S.small S.w121116 w321604 hs q).1
  have hN : ∀ v : Valuation F Γ, n746359 v (v157470 a ζ q) = n746359 v a := fun v => w573578 v a (w573381 v) q
  have w624311 : ∀ (v : Valuation F Γ) k, n746359 v (w021641 k (v157470 a ζ q)) = n746359 v a :=
    fun v k => by rw [w581031, hN]
  have hpos : ∀ v : Valuation F Γ, 0 < n746359 v a := fun v => w922903 v a (hs.ne 0)
  have w387345 : ∀ v : Valuation F Γ, e721402 v (v157470 a ζ q) < 1 →
      max (v (v157470 a ζ q 0)) (v (v157470 a ζ q 1)) < n746359 v a ∧ v (v157470 a ζ q 2) = n746359 v a ∧
        v (v157470 a ζ q 3) = n746359 v a := by
    intro v h
    have h1 := (w144926 v _ (by rw [hN]; exact hpos v)).mp h
    rw [hN] at h1
    obtain ⟨e2, w694113⟩ := w813968 v _ w890153.eq (by rw [hN]; exact h1)
    rw [hN] at e2 w694113
    exact ⟨h1, e2, w694113⟩
  obtain ⟨hm0, w373713, w870177⟩ := w387345 S.w579066 hq
  have w146431 : ∀ d, e721402 (S.w d) (v157470 a ζ q) < 1 := by
    intro d
    rw [w144926 _ _ (by rw [hN]; exact hpos _), hN]
    have u : S.w d (v157470 a ζ q 2) ≤ n746359 (S.w d) a := by
      rw [← hN (S.w d)]
      exact Finset.le_sup (f := fun i => S.w d (v157470 a ζ q i)) (Finset.mem_univ 2)
    have w702372 : S.w579066 (v157470 a ζ q 0) < S.w579066 (v157470 a ζ q 2) := by
      rw [w373713]; exact lt_of_le_of_lt (le_max_left _ _) hm0
    have l1 : S.w579066 (v157470 a ζ q 1) < S.w579066 (v157470 a ζ q 2) := by
      rw [w373713]; exact lt_of_le_of_lt (le_max_right _ _) hm0
    exact max_lt ((w101069 S w702372 d).trans_le u) ((w101069 S l1 d).trans_le u)
  set c := v157470 a ζ q with w839225
  set N := n746359 S.w579066 a with w902749
  set s := max (S.w579066 (c 0)) (S.w579066 (c 1)) with w039754
  set T := Finset.univ.sup fun p : Fin 4 × Fin 4 => S.w579066 (v132842 D c p.1 p.2) with w954161
  set w255866 := Finset.univ.sup fun p : Fin 4 × Fin 4 => S.w579066 (v132842 D a p.1 p.2) with w710671
  have w291740 : 0 < N := hpos S.w579066
  have hsN : s ≤ N := hm0.le
  have w236722 : ∀ i j, S.w579066 (v132842 D c i j) ≤ T := fun i j =>
    Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.w579066 (v132842 D c p.1 p.2)) (Finset.mem_univ (i, j))
  have w678460 : T ≤ w255866 := Finset.sup_le fun p _ => by
    show S.w579066 (v132842 D c p.1 p.2) ≤ w255866
    rw [w839225, w955297 D S.w579066 a ζ hD (w573381 _)]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.w579066 (v132842 D a p.1 p.2))
      (Finset.mem_univ (w417745 q p.1, w417745 q p.2))
  have hP : N * S.w579066 (v132842 D c 0 1) ≤ s * T := by
    have w759487 : c 2 * v132842 D c 0 1 = c 0 * v132842 D c 2 1 - c 1 * v132842 D c 2 0 := by unfold v132842; ring
    have h := congrArg S.w579066 w759487
    rw [map_mul, w373713] at h
    rw [h]
    apply Valuation.map_sub_le <;> rw [map_mul]
    · exact mul_le_mul' (le_max_left _ _) (w236722 2 1)
    · exact mul_le_mul' (le_max_right _ _) (w236722 2 0)
  have w272506 : S.w579066 (v132842 D c 1 0) = S.w579066 (v132842 D c 0 1) := by
    rw [show v132842 D c 1 0 = -v132842 D c 0 1 by unfold v132842; ring, Valuation.map_neg]
  have hex : ∃ q', e721402 S.w579066 (v157470 a ζ q') < 1 := ⟨q, hq⟩
  have hx0 : w486531 D S.w579066 S.δ0 a ζ =
      max (w153357 D S.w579066 c * f670928 D S.w579066 a) (w544947 D S.w579066 S.δ0 c 2 ^ 2) ^ 2 := by
    rw [w486531, dif_neg hno, dif_pos hex, w866151 D S.w579066 a ζ w321604 hs _ q hex.choose_spec hq]
  have w978027 : max (w153357 D S.w579066 c * f670928 D S.w579066 a) (w544947 D S.w579066 S.δ0 c 2 ^ 2) ≤ X := by
    have h := hB.2.2.1; rw [hx0] at h
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le' (h.trans_eq (by rfl))
  have w574403 : e721402 S.w579066 c * f670928 D S.w579066 c ≤ w153357 D S.w579066 c ∨
      e721402 S.w579066 c * f670928 D S.w579066 c ≤ w544947 D S.w579066 S.δ0 c 2 := by
    by_contra h
    simp only [not_or, not_le] at h
    exact hno ⟨q, by unfold w022940; rw [if_pos hq]; exact h⟩
  have hem : e721402 S.w579066 c = s / N := by unfold e721402; rw [hN]
  have w813682 : f670928 D S.w579066 c = T / N ^ 2 := by unfold f670928; rw [hN]
  have w178584 : f670928 D S.w579066 a = w255866 / N ^ 2 := rfl
  have hpn : w153357 D S.w579066 c = S.w579066 (v132842 D c 0 1) / N ^ 2 := by unfold w153357; rw [hN]
  have hmn : w544947 D S.w579066 S.δ0 c 2 = S.w579066 (m768693 D S.δ0 c 2) / N ^ 3 := by unfold w544947; rw [hN]
  have hu : (e721402 S.w579066 c * f670928 D S.w579066 c) ^ 2 ≤
      max (w153357 D S.w579066 c * f670928 D S.w579066 a) (w544947 D S.w579066 S.δ0 c 2 ^ 2) := by
    have w897077 : f670928 D S.w579066 c ≤ f670928 D S.w579066 a := by
      rw [w813682, w178584]; exact (div_le_div_iff_of_pos_right (pow_pos w291740 2)).mpr w678460
    have w284416 : e721402 S.w579066 c * f670928 D S.w579066 c ≤ f670928 D S.w579066 a :=
      le_trans (mul_le_of_le_one_left' hq.le) w897077
    rcases w574403 with h | h
    · exact le_trans (by rw [pow_two]; exact mul_le_mul' h w284416) (le_max_left _ _)
    · exact le_trans (pow_le_pow_left₀ zero_le' h 2) (le_max_right _ _)
  have hX2 : S.w579066 (v132842 D c 0 1) * T ≤ X * N ^ 4 := by
    have h := (le_max_left _ _).trans w978027
    rw [hpn, w178584, div_mul_div_comm, ← pow_add, div_le_iff₀ (pow_pos w291740 _)] at h
    exact (mul_le_mul_right w678460 _).trans h
  have hX1 : (s * T) ^ 2 ≤ X * N ^ 6 := by
    rw [hem, w813682, hpn, hmn, w289049] at w574403
    rcases w574403 with h | h
    · have h' : s * T ≤ S.w579066 (v132842 D c 0 1) * N := by
        rw [← mul_div_mul_right (S.w579066 (v132842 D c 0 1)) (N ^ 2) w291740.ne', ← pow_succ] at h
        exact (div_le_div_iff_of_pos_right (pow_pos w291740 3)).mp h
      calc (s * T) ^ 2 = (s * T) * (s * T) := pow_two _
        _ ≤ (S.w579066 (v132842 D c 0 1) * N) * (N * T) := mul_le_mul' h' (mul_le_mul_left hsN T)
        _ = N ^ 2 * (S.w579066 (v132842 D c 0 1) * T) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ N ^ 2 * (X * N ^ 4) := mul_le_mul_right hX2 _
        _ = X * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have h' : s * T ≤ S.w579066 (m768693 D S.δ0 c 2) :=
        (div_le_div_iff_of_pos_right (pow_pos w291740 3)).mp h
      have w304552 := (le_max_right _ _).trans w978027
      rw [hmn, div_pow, ← pow_mul, div_le_iff₀ (pow_pos w291740 _)] at w304552
      exact (pow_le_pow_left₀ zero_le' h' 2).trans w304552
  have w068834 : w875373 1 = 0 := by have h := S.w342915 1; rwa [map_one] at h
  have w239942 : w553964 1 = 0 := by
    have h := w611239 (x := 1) (y := 1) one_ne_zero one_ne_zero
    rw [mul_one] at h; linarith
  have w794817 : (4 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 4]; exact (map_ne_zero _).mpr (by norm_num)
  have w336380 : S.w579066 4 = S.w579066 2 ^ 2 := by rw [← map_pow]; norm_num
  have w040100 : w553964 (S.w579066 4) < 0 := by
    have h4 : S.w579066 4 < 1 := by rw [w336380]; exact pow_lt_one₀ zero_le' S.small two_ne_zero
    have w773097 : S.w579066 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr w794817
    have h := w425041 w773097 one_ne_zero (by rw [S.w342915, w068834]) h4
    rw [w239942] at h; exact h
  have w890221 : ∀ d, w130820 D (S.w d) (S.δ d) c ≤ v676901 D (S.w d) (S.δ d) a ζ := by
    intro d
    obtain ⟨w424745, w320434, w248368⟩ := w387345 (S.w d) (w146431 d)
    unfold v676901
    split_ifs with h1 h2
    · have w094685 : h1.choose = q :=
        w820450 D (S.w d) (S.δ d) a ζ w321604 hs q _ (w146431 d) h1.choose_spec
      rw [w094685]
      unfold w359541
      split_ifs with w845670
      · exfalso
        obtain ⟨-, w416322⟩ := hT'
        obtain ⟨w063117, hlg, -⟩ := w416322 d
        have hxd : w486531 D (S.w d) (S.δ d) a ζ = w211410 D (S.w d) (S.δ d) c := by
          rw [w486531, dif_pos h1, w094685]
        obtain ⟨i, w678269, hi⟩ : ∃ i : Fin 4, (i = 0 ∨ i = 1) ∧
            max (S.w d (c 0)) (S.w d (c 1)) = S.w d (c i) := by
          rcases max_choice (S.w d (c 0)) (S.w d (c 1)) with h | h
          · exact ⟨0, Or.inl rfl, h⟩
          · exact ⟨1, Or.inr rfl, h⟩
        obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun p : Fin 4 × Fin 4 => S.w d (v132842 D c p.1 p.2))
        have w396641 : v132842 D c p.1 p.2 ≠ 0 := by
          intro h0
          have w254759 : S.w d (v132842 D c 0 1) ≤ S.w d (v132842 D c p.1 p.2) := by
            rw [← hp]
            exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => S.w d (v132842 D c p.1 p.2))
              (Finset.mem_univ (0, 1))
          rw [h0, map_zero] at w254759
          exact w890153.w727026 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm w254759 zero_le'))
        obtain ⟨y, hy⟩ : ∃ y, y = c i * v132842 D c p.1 p.2 / c 2 ^ 3 := ⟨_, rfl⟩
        have hy0 : y ≠ 0 := by
          rw [hy]; exact div_ne_zero (mul_ne_zero (w890153.ne i) w396641) (pow_ne_zero _ (w890153.ne 2))
        have w590547 : S.w d y = e721402 (S.w d) c * f670928 D (S.w d) c := by
          unfold e721402 f670928
          rw [hN, ← w320434, hi, hp, w289049, hy, map_div₀, map_mul, map_pow]
        have w802658 : S.w579066 (c i) ≤ s := by
          rcases w678269 with rfl | rfl
          · exact le_max_left _ _
          · exact le_max_right _ _
        have w538627 : S.w579066 y ≤ e721402 S.w579066 c * f670928 D S.w579066 c := by
          rw [hem, w813682, w289049, hy, map_div₀, map_mul, map_pow, w373713]
          exact (div_le_div_iff_of_pos_right (pow_pos w291740 3)).mpr (mul_le_mul' w802658 (w236722 _ _))
        have hA : w486531 D (S.w d) (S.δ d) a ζ ≤ S.w d (4 * y ^ 4) := by
          rw [hxd, map_mul, map_pow, w590547, show (4 : F) = 2 ^ 2 by norm_num, map_pow]
          refine w845670.trans (le_of_eq ?_)
          rw [mul_pow, ← pow_mul]
        have hB0 : S.w579066 (y ^ 4) ≤ w486531 D S.w579066 S.δ0 a ζ := by
          rw [hx0, map_pow]
          calc S.w579066 y ^ 4 ≤ (e721402 S.w579066 c * f670928 D S.w579066 c) ^ 4 := pow_le_pow_left₀ zero_le' w538627 4
            _ = ((e721402 S.w579066 c * f670928 D S.w579066 c) ^ 2) ^ 2 := by rw [← pow_mul]
            _ ≤ _ := pow_le_pow_left₀ zero_le' hu 2
        have w159705 : S.w579066 (y ^ 4) ≠ 0 := (Valuation.ne_zero_iff _).mpr (pow_ne_zero _ hy0)
        have e1 := w536641 w063117 hA
        rw [S.size, map_mul, w611239 ((Valuation.ne_zero_iff _).mpr w794817) w159705] at e1
        have e2 := w536641 w159705 hB0
        linarith
      · exact le_rfl
    · rw [w866151 D (S.w d) a ζ w321604 hs _ q h2.choose_spec (w146431 d)]
    · exact absurd ⟨q, w146431 d⟩ h2
  obtain ⟨w450000, w532320⟩ := w939787 D S.w579066 S.δ0 c
  have hE : S.w579066 (w601086 D S.w579066 S.δ0 (w021641 w450000 c)) * N = v676901 D S.w579066 S.δ0 a ζ := by
    rw [w841737, w532320, w417431, w624311, mul_comm]
  refine ⟨w601086 D S.w579066 S.δ0 (w021641 w450000 c), 1, one_pos, by rw [pow_one]; exact hE, ?_⟩
  refine w105734 S a (fun d => max (v676901 D (S.w d) (S.δ d) a ζ) (S.w579066 2 * X)) _ 1 fun d => ?_
  refine ⟨w601086 D (S.w d) (S.δ d) (w021641 w450000 c), ?_, ?_⟩
  · calc S.w d (w601086 D (S.w d) (S.δ d) (w021641 w450000 c)) * n746359 (S.w d) a ^ 1
        = w743370 D (S.w d) (S.δ d) (w021641 w450000 c) := by rw [w417431, w624311, pow_one, mul_comm]
      _ ≤ w130820 D (S.w d) (S.δ d) c :=
          Finset.le_sup (f := fun k => w743370 D (S.w d) (S.δ d) (w021641 k c)) (Finset.mem_univ w450000)
      _ ≤ v676901 D (S.w d) (S.δ d) a ζ := w890221 d
      _ ≤ _ := le_max_left _ _
  obtain ⟨φ, hφ⟩ := S.compat d
  obtain ⟨w424745, w320434, w248368⟩ := w387345 (S.w d) (w146431 d)
  have hg : S.w579066 2 * X < S.w579066 (w601086 D S.w579066 S.δ0 (w021641 w450000 c)) * N := hE ▸ w619423
  have w789912 : ∀ k i j, S.w579066 (v132842 D (w021641 k c) i j) ≤ T := fun k i j => by
    rw [w470527]; exact w236722 _ _
  have hc0 : ∀ v : Valuation F Γ, max (v (c 0)) (v (c 1)) < n746359 v a → v (c 0) < n746359 v a :=
    fun v h => lt_of_le_of_lt (le_max_left _ _) h
  have hc1 : ∀ v : Valuation F Γ, max (v (c 0)) (v (c 1)) < n746359 v a → v (c 1) < n746359 v a :=
    fun v h => lt_of_le_of_lt (le_max_right _ _) h
  rw [Valuation.map_sub_swap]
  have hk : w450000 = 0 ∨ w450000 = 1 ∨ w450000 = 2 ∨ w450000 = 3 := by fin_cases w450000 <;> simp
  rcases hk with rfl | rfl | rfl | rfl
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 0) < n746359 v a → v (c 2) = n746359 v a →
        w601086 D v δ (w021641 0 c) = w409785 D δ (w021641 0 c) := fun v δ h0 h2 =>
      w935575 D v δ _ (by rw [w624311]; exact h0) (by rw [w624311]; exact h2)
    rw [e0 S.w579066 S.δ0 (hc0 _ hm0) w373713] at hg ⊢
    rw [e0 (S.w d) (S.δ d) (hc0 _ w424745) w320434]
    exact w195055 D S.w579066 S.δ0 (S.δ d) φ (w021641 0 c) N s T X S.small (fun i => hφ _)
      (by show S.w579066 (c 0) ≤ s; exact le_max_left _ _)
      (by show S.w579066 (c 1) ≤ s; exact le_max_right _ _)
      (by show S.w579066 (c 2) = N; exact w373713) (by show S.w579066 (c 3) = N; exact w870177) hsN (w789912 0)
      (by show N * S.w579066 (v132842 D c 0 1) ≤ s * T; exact hP) hX1
      (by show S.w579066 (v132842 D c 0 1) * T ≤ X * N ^ 4; exact hX2) hg
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 1) < n746359 v a → v (c 3) = n746359 v a →
        w601086 D v δ (w021641 1 c) = w409785 D δ (w021641 1 c) := fun v δ h0 h2 =>
      w935575 D v δ _ (by rw [w624311]; exact h0) (by rw [w624311]; exact h2)
    rw [e0 S.w579066 S.δ0 (hc1 _ hm0) w870177] at hg ⊢
    rw [e0 (S.w d) (S.δ d) (hc1 _ w424745) w248368]
    exact w195055 D S.w579066 S.δ0 (S.δ d) φ (w021641 1 c) N s T X S.small (fun i => hφ _)
      (by show S.w579066 (c 1) ≤ s; exact le_max_right _ _)
      (by show S.w579066 (c 0) ≤ s; exact le_max_left _ _)
      (by show S.w579066 (c 3) = N; exact w870177) (by show S.w579066 (c 2) = N; exact w373713) hsN (w789912 1)
      (by show N * S.w579066 (v132842 D c 1 0) ≤ s * T; rw [w272506]; exact hP) hX1
      (by show S.w579066 (v132842 D c 1 0) * T ≤ X * N ^ 4; rw [w272506]; exact hX2) hg
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 2) = n746359 v a →
        w601086 D v δ (w021641 2 c) = w104755 D δ (w021641 2 c) := fun v δ h0 =>
      w105360 D v δ _ (by rw [w624311]; exact h0)
    rw [e0 S.w579066 S.δ0 w373713] at hg ⊢
    rw [e0 (S.w d) (S.δ d) w320434]
    exact w206822 D S.w579066 S.δ0 (S.δ d) φ (w021641 2 c) N s T X S.small (fun i => hφ _)
      (by show S.w579066 (c 2) = N; exact w373713) (by show S.w579066 (c 3) = N; exact w870177)
      (by show S.w579066 (c 0) ≤ s; exact le_max_left _ _)
      (by show S.w579066 (c 1) ≤ s; exact le_max_right _ _) hsN (w789912 2)
      (by show N * S.w579066 (v132842 D c 0 1) ≤ s * T; exact hP) hX1
      (by show S.w579066 (v132842 D c 0 1) * T ≤ X * N ^ 4; exact hX2) hg
  · have e0 : ∀ (v : Valuation F Γ) (δ : F → F), v (c 3) = n746359 v a →
        w601086 D v δ (w021641 3 c) = w104755 D δ (w021641 3 c) := fun v δ h0 =>
      w105360 D v δ _ (by rw [w624311]; exact h0)
    rw [e0 S.w579066 S.δ0 w870177] at hg ⊢
    rw [e0 (S.w d) (S.δ d) w248368]
    exact w206822 D S.w579066 S.δ0 (S.δ d) φ (w021641 3 c) N s T X S.small (fun i => hφ _)
      (by show S.w579066 (c 3) = N; exact w870177) (by show S.w579066 (c 2) = N; exact w373713)
      (by show S.w579066 (c 1) ≤ s; exact le_max_right _ _)
      (by show S.w579066 (c 0) ≤ s; exact le_max_left _ _) hsN (w789912 3)
      (by show N * S.w579066 (v132842 D c 1 0) ≤ s * T; rw [w272506]; exact hP) hX1
      (by show S.w579066 (v132842 D c 1 0) * T ≤ X * N ^ 4; rw [w272506]; exact hX2) hg

theorem w782913 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    8 * (b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2)) = 0 := by
  have h := congrArg D hE
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  push_cast at h
  linear_combination h

def w782006 {F : Type} [Field F] (δ : F → F) (b : Fin 4 → F) : F :=
  4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) - b 2 ^ 7 * δ (b 2))

def w648489 {F : Type} [Field F] (b : Fin 4 → F) : F := b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4

def w689999 {F : Type} [Field F] (b : Fin 4 → F) : F :=
  (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) + w648489 b * b 3 ^ 4

def w810956 {F : Type} [Field F] (b : Fin 4 → F) : F :=
  (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * w648489 b * b 3 ^ 4 + w689999 b * b 3 ^ 8 -
    (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * ((b 0 ^ 4 - b 1 ^ 4) * b 2 ^ 4 +
      (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4) -
    2 * (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4 * b 2 ^ 4

theorem w583554 {F : Type} [Field F] (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w648489 b ^ 2 = 2 * w689999 b := by
  unfold w689999 w648489
  linear_combination (-1 : F) * hE

theorem w788356 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h0 : b 0 ≠ 0)
    (h2 : b 2 ≠ 0) (w376869 : (8 : F) ≠ 0) :
    w104755 D δ b - w409785 D δ b = (v132842 D b 1 3 ^ 2 * (w782006 δ b ^ 2 - v641011 b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * w782006 δ b * m768693 D δ b 2 * v132842 D b 1 3) / (b 0 ^ 7 * b 2 ^ 14) := by
  have hD := w782913 D b hE
  have w238992 : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) = 0 := by
    rcases mul_eq_zero.mp hD with h | h
    · exact absurd h w376869
    · exact h
  have hI2 : b 0 ^ 7 * m768693 D δ b 2 + b 2 ^ 7 * m768693 D δ b 0 = w782006 δ b * v132842 D b 1 3 := by
    simp only [m768693, v015178, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, v132842,
      w782006]
    simp [Fin.succAbove, Fin.lt_def]
    linear_combination (4 * (D (b 1) * δ (b 3) - D (b 3) * δ (b 1))) * hE -
      (4 * (b 1 * δ (b 3) - b 3 * δ (b 1))) * w238992
  have hP : b 1 * b 2 ^ 7 * v132842 D b 2 3 - b 0 ^ 7 * b 3 * v132842 D b 0 1 = v641011 b * v132842 D b 1 3 := by
    simp only [v132842, v641011]
    linear_combination (-(b 1 * D (b 3))) * hE + (b 1 * b 3) * w238992
  have hA : w104755 D δ b * b 0 ^ 7 = m768693 D δ b 0 ^ 2 + b 1 * b 2 * v132842 D b 1 3 * v132842 D b 2 3 :=
    div_mul_cancel₀ _ (pow_ne_zero _ h0)
  have hB : w409785 D δ b * b 2 ^ 14 = b 0 ^ 7 * m768693 D δ b 2 ^ 2 +
      v132842 D b 1 3 * (b 2 ^ 8 * b 3 * v132842 D b 0 1 + v641011 b * b 0 * v132842 D b 1 3) :=
    div_mul_cancel₀ _ (pow_ne_zero _ h2)
  rw [eq_div_iff (by positivity)]
  linear_combination b 2 ^ 14 * hA - b 0 ^ 7 * hB + ((b 2 ^ 7 * m768693 D δ b 0 +
    w782006 δ b * v132842 D b 1 3 - b 0 ^ 7 * m768693 D δ b 2) * hI2 + v132842 D b 1 3 * b 2 ^ 8 * hP)

theorem w253481 {F : Type} [Field F] (δ : F → F) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w782006 δ b ^ 2 - v641011 b * (b 0 ^ 8 - b 2 ^ 8) =
      (w782006 δ b + w689999 b) ^ 2 -
        2 * (w782006 δ b + w689999 b) * w689999 b +
        2 * w810956 b := by
  have h := w583554 b hE
  unfold w810956 v641011
  unfold w689999 at h ⊢
  linear_combination (b 3 ^ 8) * h

theorem w936126 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) :
    w (b i) ≤ n746359 w b :=
  Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)

theorem w479245 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {n : Γ} {i j : ℕ}
    (hx : w x ≤ n ^ i) (hy : w y ≤ n ^ j) : w (x * y) ≤ n ^ (i + j) := by
  rw [map_mul, pow_add]; exact mul_le_mul' hx hy

theorem w571342 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4)
    (k : ℕ) : w (b i ^ k) ≤ n746359 w b ^ k := by
  rw [map_pow]; exact pow_le_pow_left' (w936126 w b i) k

theorem w410758 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (hn : n746359 w b ≠ 0) (i j : Fin 4) :
    w (v132842 D b i j) ≤ f670928 D w b * n746359 w b ^ 2 := by
  unfold f670928
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) (Finset.mem_univ (i, j))

theorem w222127 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hn : n746359 w b ≠ 0) (k : Fin 4) :
    w (m768693 D δ b k) ≤ w874362 D w δ b * n746359 w b ^ 3 := by
  have h : w544947 D w δ b k ≤ w874362 D w δ b := Finset.le_sup (f := w544947 D w δ b) (Finset.mem_univ k)
  unfold w544947 at h
  calc w (m768693 D δ b k) = w (m768693 D δ b k) / n746359 w b ^ 3 * n746359 w b ^ 3 :=
        (div_mul_cancel₀ _ (pow_ne_zero _ hn)).symm
    _ ≤ w874362 D w δ b * n746359 w b ^ 3 := mul_le_mul' h le_rfl

theorem w912109 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (i j : Fin 4) :
    w (b i ^ 4 - b j ^ 4) ≤ n746359 w b ^ 4 :=
  Valuation.map_sub_le _ (w571342 w b i 4) (w571342 w b j 4)

theorem w195488 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (w648489 b) ≤ n746359 w b ^ 4 :=
  Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ (w571342 w b 0 4)
    (w571342 w b 3 4)) (w571342 w b 1 4)) (w571342 w b 2 4)

theorem w169439 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (w689999 b) ≤ n746359 w b ^ 8 :=
  Valuation.map_add_le _ (w479245 w (w912109 w b 0 1) (w912109 w b 0 2))
    (w479245 w (w195488 w b) (w571342 w b 3 4))

theorem w631227 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (h2 : w 2 ≤ 1) :
    w (w810956 b) ≤ n746359 w b ^ 16 := by
  have hPR := w479245 w (w912109 w b 0 1) (w912109 w b 0 2)
  unfold w810956
  refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · exact w479245 w (w479245 w hPR (w195488 w b)) (w571342 w b 3 4)
  · exact w479245 w (w169439 w b) (w571342 w b 3 8)
  · exact w479245 w hPR (Valuation.map_add_le _
      (w479245 w (w912109 w b 0 1) (w571342 w b 2 4))
      (w479245 w (w912109 w b 0 2) (w571342 w b 1 4)))
  · have h := w479245 w (w479245 w hPR (w571342 w b 1 4))
      (w571342 w b 2 4)
    have e : 2 * (b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4 * b 2 ^ 4 =
        2 * ((b 0 ^ 4 - b 1 ^ 4) * (b 0 ^ 4 - b 2 ^ 4) * b 1 ^ 4 * b 2 ^ 4) := by ring
    rw [e, map_mul]
    calc _ ≤ 1 * n746359 w b ^ (4 + 4 + 4 + 4) := mul_le_mul' h2 h
      _ = n746359 w b ^ 16 := by rw [one_mul]

theorem w969332 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] (m : ℕ)
    (hm : m ≠ 0) : (m : F) ≠ 0 := by
  have h : algebraMap K F (m : K) ≠ 0 := (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hm)
  simpa using h

theorem w691674 (hR : v667774) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : v090508 2 w δ)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w (w782006 δ b + w689999 b) ≤ w 2 * n746359 w b ^ 8 := by
  have h := (hR K F w δ hw hap).1 b hE
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast w969332 (K := K) (F := F) 2 (by norm_num)
  have hY : w689999 b = w648489 b ^ 2 / 2 := by
    rw [w583554 b hE]; field_simp
  rw [hY]
  exact h

theorem w067286 (hR : v667774) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : v090508 2 w δ)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w (w782006 δ b) ≤ n746359 w b ^ 8 := by
  have h := w691674 hR K w δ hw hap b hE
  have e : w782006 δ b = (w782006 δ b + w689999 b) - w689999 b := by ring
  rw [e]
  exact Valuation.map_sub_le _ (le_trans h (mul_le_of_le_one_left' hw.le)) (w169439 w b)

theorem w124821 (hR : v667774) (K : Type) {F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : v090508 2 w δ)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w (w782006 δ b ^ 2 - v641011 b * (b 0 ^ 8 - b 2 ^ 8)) ≤ w 2 * n746359 w b ^ 16 := by
  have he := w691674 hR K w δ hw hap b hE
  have hY := w169439 w b
  have w512847 := w631227 w b hw.le
  have h1 : w 2 ≤ 1 := hw.le
  rw [w253481 δ b hE]
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
  · rw [map_pow]
    calc w (w782006 δ b + w689999 b) ^ 2 ≤ (w 2 * n746359 w b ^ 8) ^ 2 := pow_le_pow_left' he 2
      _ = w 2 * (w 2 * n746359 w b ^ 16) := by rw [mul_pow, ← pow_mul, sq, mul_assoc]
      _ ≤ w 2 * n746359 w b ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h1)
  · rw [map_mul, map_mul]
    calc w 2 * w (w782006 δ b + w689999 b) * w (w689999 b)
        ≤ w 2 * (w 2 * n746359 w b ^ 8) * n746359 w b ^ 8 := mul_le_mul' (mul_le_mul' le_rfl he) hY
      _ = w 2 * (w 2 * n746359 w b ^ 16) := by rw [mul_assoc, mul_assoc, ← pow_add]
      _ ≤ w 2 * n746359 w b ^ 16 := mul_le_mul' le_rfl (mul_le_of_le_one_left' h1)
  · rw [map_mul]; exact mul_le_mul' le_rfl w512847

theorem w554836 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : v090508 2 w δ) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hn : n746359 w b ≠ 0) (h0 : w (b 0) = n746359 w b)
    (h2 : w (b 2) = n746359 w b) :
    w (w104755 D δ b - w409785 D δ b) * n746359 w b ≤ w 2 * max (f670928 D w b) (w874362 D w δ b) ^ 2 := by
  set n := n746359 w b with w955801
  set T := max (f670928 D w b) (w874362 D w δ b)
  have w055743 : b 0 ≠ 0 := fun h => hn (by rw [← h0, h, map_zero])
  have hb2 : b 2 ≠ 0 := fun h => hn (by rw [← h2, h, map_zero])
  have w376869 : (8 : F) ≠ 0 := by exact_mod_cast w969332 (K := K) (F := F) 8 (by norm_num)
  have hp := w410758 D w b hn 1 3
  have hm := w222127 D w δ b hn 2
  have hH := w067286 hR K w δ hw hap b hE
  have het := w124821 hR K w δ hw hap b hE
  have hep : f670928 D w b ≤ T := le_max_left _ _
  have hjm : w874362 D w δ b ≤ T := le_max_right _ _
  have hnum : w (v132842 D b 1 3 ^ 2 * (w782006 δ b ^ 2 - v641011 b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * w782006 δ b * m768693 D δ b 2 * v132842 D b 1 3) ≤ w 2 * T ^ 2 * n ^ 20 := by
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul, map_pow]
      calc w (v132842 D b 1 3) ^ 2 * w (w782006 δ b ^ 2 - v641011 b * (b 0 ^ 8 - b 2 ^ 8))
          ≤ (T * n ^ 2) ^ 2 * (w 2 * n ^ 16) :=
            mul_le_mul' (pow_le_pow_left' (le_trans hp (mul_le_mul' hep le_rfl)) 2) het
        _ = w 2 * T ^ 2 * n ^ 20 := by
          rw [mul_pow, ← pow_mul, show n ^ 20 = n ^ (2 * 2) * n ^ 16 by rw [← pow_add]]
          simp only [mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul, map_mul, map_mul, map_mul, map_pow, h0]
      calc w 2 * n ^ 7 * w (w782006 δ b) * w (m768693 D δ b 2) * w (v132842 D b 1 3)
          ≤ w 2 * n ^ 7 * n ^ 8 * (T * n ^ 3) * (T * n ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hH) (le_trans hm (mul_le_mul' hjm le_rfl)))
              (le_trans hp (mul_le_mul' hep le_rfl))
        _ = w 2 * T ^ 2 * n ^ 20 := by
          rw [show n ^ 20 = n ^ 7 * n ^ 8 * n ^ 3 * n ^ 2 by simp only [← pow_add]]
          simp only [sq, mul_comm, mul_left_comm, mul_assoc]
  rw [w788356 D δ b hE w055743 hb2 w376869, map_div₀, map_mul, map_pow, map_pow, h0, h2] at *
  have w504513 : n ^ 20 ≠ 0 := pow_ne_zero _ hn
  have key : w (v132842 D b 1 3 ^ 2 * (w782006 δ b ^ 2 - v641011 b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * w782006 δ b * m768693 D δ b 2 * v132842 D b 1 3) / (n ^ 7 * n ^ 14) * n =
      w (v132842 D b 1 3 ^ 2 * (w782006 δ b ^ 2 - v641011 b * (b 0 ^ 8 - b 2 ^ 8)) -
      2 * b 0 ^ 7 * w782006 δ b * m768693 D δ b 2 * v132842 D b 1 3) / n ^ 20 := by
    rw [show n ^ 7 * n ^ 14 = n ^ 20 * n by rw [← pow_add, ← pow_succ], div_mul_eq_mul_div,
      mul_div_mul_right _ _ hn]
  rw [key, div_le_iff₀ (zero_lt_iff.mpr w504513)]
  exact hnum

theorem w673630 {F : Type} [Field F] (w : Valuation F Γ) (hw : w 2 ≤ 1) : w 8 ≤ w 2 := by
  have e : (8 : F) = 2 * 2 * 2 := by norm_num
  rw [e, map_mul, map_mul]
  exact mul_le_of_le_one_left' (mul_le_one' hw hw)

theorem w998649 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (hw : w 2 ≤ 1) (hn : n746359 w b ≠ 0)
    (h : ∀ i, w (δ' (b i) - δ (b i) - φ * D (b i)) ≤ w 2 * w (b i)) (k : Fin 4) :
    w (m768693 D δ' b k ^ 2 - m768693 D δ b k ^ 2) ≤
      w 8 * max (f670928 D w b) (w874362 D w δ b) ^ 2 * n746359 w b ^ 6 := by
  set n := n746359 w b
  set T := max (f670928 D w b) (w874362 D w δ b)
  have w376869 : w 8 ≤ 1 := le_trans (w673630 w hw) hw
  have hd := w110778 D w δ δ' φ b h k
  have hd' : w (m768693 D δ' b k - m768693 D δ b k) ≤ w 8 * (T * n ^ 3) :=
    le_trans hd (mul_le_mul' le_rfl (mul_le_mul' (le_max_left _ _) le_rfl))
  have hm : w (m768693 D δ b k) ≤ T * n ^ 3 :=
    le_trans (w222127 D w δ b hn k) (mul_le_mul' (le_max_right _ _) le_rfl)
  have hs : w (m768693 D δ' b k + m768693 D δ b k) ≤ T * n ^ 3 := by
    have e : m768693 D δ' b k + m768693 D δ b k = (m768693 D δ' b k - m768693 D δ b k) + 2 * m768693 D δ b k := by ring
    rw [e]
    refine Valuation.map_add_le _ (le_trans hd' (mul_le_of_le_one_left' w376869)) ?_
    rw [map_mul]; exact le_trans (mul_le_of_le_one_left' hw) hm
  have e : m768693 D δ' b k ^ 2 - m768693 D δ b k ^ 2 =
      (m768693 D δ' b k - m768693 D δ b k) * (m768693 D δ' b k + m768693 D δ b k) := by ring
  rw [e, map_mul]
  calc _ ≤ w 8 * (T * n ^ 3) * (T * n ^ 3) := mul_le_mul' hd' hs
    _ = w 8 * T ^ 2 * n ^ 6 := by
      rw [show n ^ 6 = n ^ 3 * n ^ 3 by rw [← pow_add]]
      simp only [sq, mul_comm, mul_left_comm, mul_assoc]

theorem w029039 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (hw : w 2 ≤ 1) (hn : n746359 w b ≠ 0)
    (h : ∀ i, w (δ' (b i) - δ (b i) - φ * D (b i)) ≤ w 2 * w (b i)) (h0 : w (b 0) = n746359 w b) :
    w (w104755 D δ' b - w104755 D δ b) * n746359 w b ≤ w 8 * max (f670928 D w b) (w874362 D w δ b) ^ 2 := by
  have hs := w998649 D w δ δ' φ b hw hn h 0
  have e : w104755 D δ' b - w104755 D δ b = (m768693 D δ' b 0 ^ 2 - m768693 D δ b 0 ^ 2) / b 0 ^ 7 := by
    unfold w104755; rw [div_sub_div_same]; congr 1; ring
  rw [e, map_div₀, map_pow, h0, div_mul_eq_mul_div,
    show n746359 w b ^ 7 = n746359 w b ^ 6 * n746359 w b by rw [← pow_succ], mul_div_mul_right _ _ hn,
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact hs

theorem w153805 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (hw : w 2 ≤ 1) (hn : n746359 w b ≠ 0)
    (h : ∀ i, w (δ' (b i) - δ (b i) - φ * D (b i)) ≤ w 2 * w (b i)) (h2 : w (b 2) = n746359 w b) :
    w (w409785 D δ' b - w409785 D δ b) * n746359 w b ≤ w 8 * max (f670928 D w b) (w874362 D w δ b) ^ 2 := by
  have hs := w998649 D w δ δ' φ b hw hn h 2
  have e : w409785 D δ' b - w409785 D δ b = b 0 ^ 7 * (m768693 D δ' b 2 ^ 2 - m768693 D δ b 2 ^ 2) / b 2 ^ 14 := by
    unfold w409785; rw [div_sub_div_same]; congr 1; ring
  have hb := w571342 w b 0 7
  rw [e, map_div₀, map_mul, map_pow w (b 2), h2, div_mul_eq_mul_div,
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  calc w (b 0 ^ 7) * w (m768693 D δ' b 2 ^ 2 - m768693 D δ b 2 ^ 2) * n746359 w b
      ≤ n746359 w b ^ 7 * (w 8 * max (f670928 D w b) (w874362 D w δ b) ^ 2 * n746359 w b ^ 6) * n746359 w b :=
        mul_le_mul' (mul_le_mul' hb hs) le_rfl
    _ = w 8 * max (f670928 D w b) (w874362 D w δ b) ^ 2 * n746359 w b ^ 14 := by
      rw [show n746359 w b ^ 14 = n746359 w b ^ 7 * n746359 w b ^ 6 * n746359 w b by rw [← pow_add, ← pow_succ]]
      simp only [mul_comm, mul_left_comm, mul_assoc]

def w956833 {F : Type} (b : Fin 4 → F) : Fin 4 → F := ![b 0, b 2, b 1, b 3]

theorem w965090 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : w104755 D δ (w956833 b) = w104755 D δ b := by
  simp only [w104755, m768693, v015178, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, v132842,
    w956833]
  simp [Fin.succAbove, Fin.lt_def]
  ring

theorem w730168 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : m768693 D δ (w956833 b) 2 = m768693 D δ b 1 := by
  simp only [m768693, v015178, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, w956833]
  simp [Fin.succAbove, Fin.lt_def]

theorem w295050 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (w376869 : (8 : F) ≠ 0) :
    b 1 ^ 7 * v132842 D b 1 3 + b 2 ^ 7 * v132842 D b 2 3 = b 0 ^ 7 * v132842 D b 0 3 := by
  have hD := w782913 D b hE
  have w238992 : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) = 0 := by
    rcases mul_eq_zero.mp hD with h | h
    · exact absurd h w376869
    · exact h
  simp only [v132842]
  linear_combination (-(D (b 3))) * hE + (b 3) * w238992

theorem w049945 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h0 : b 0 ≠ 0)
    (h1 : b 1 ≠ 0) (h2 : b 2 ≠ 0) (w376869 : (8 : F) ≠ 0) :
    w409785 D δ (w956833 b) - w409785 D δ b =
      (w782006 δ b ^ 2 - v641011 b * (b 0 ^ 8 - b 2 ^ 8)) * v132842 D b 0 3 *
        (v132842 D b 1 3 * b 1 ^ 7 - v132842 D b 2 3 * b 2 ^ 7) / (b 1 ^ 14 * b 2 ^ 14) -
      2 * w782006 δ b *
        (m768693 D δ b 2 * v132842 D b 1 3 / b 2 ^ 14 - m768693 D δ b 1 * v132842 D b 2 3 / b 1 ^ 14) := by
  have w745764 : w956833 b 0 ^ 8 + w956833 b 3 ^ 8 =
      w956833 b 1 ^ 8 + w956833 b 2 ^ 8 := by
    simp only [w956833]; simp; linear_combination hE
  have w456038 := w788356 D δ b hE h0 h2 w376869
  have w475049 := w788356 D δ (w956833 b) w745764 (by simpa [w956833] using h0)
    (by simpa [w956833] using h1) w376869
  rw [w965090, w730168] at w475049
  have hH : w782006 δ (w956833 b) = w782006 δ b := by
    unfold w782006 w956833
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  have w618899 : v132842 D (w956833 b) 1 3 = v132842 D b 2 3 := by simp [v132842, w956833]
  have hbe : v641011 (w956833 b) = b 0 ^ 8 - b 2 ^ 8 := by simp [v641011, w956833]
  have hb : w956833 b 0 = b 0 ∧ w956833 b 2 = b 1 := by simp [w956833]
  rw [hH, w618899, hbe, hb.1, hb.2] at w475049
  have w169846 := w295050 D b hE w376869
  have key : w409785 D δ (w956833 b) - w409785 D δ b =
      (w104755 D δ b - w409785 D δ b) - (w104755 D δ b - w409785 D δ (w956833 b)) := by ring
  rw [key, w456038, w475049, ← sub_eq_zero]
  have e : (v132842 D b 1 3 ^ 2 * (w782006 δ b ^ 2 - v641011 b * (b 0 ^ 8 - b 2 ^ 8)) -
        2 * b 0 ^ 7 * w782006 δ b * m768693 D δ b 2 * v132842 D b 1 3) / (b 0 ^ 7 * b 2 ^ 14) -
      (v132842 D b 2 3 ^ 2 * (w782006 δ b ^ 2 - (b 0 ^ 8 - b 2 ^ 8) * (b 0 ^ 8 - b 1 ^ 8)) -
        2 * b 0 ^ 7 * w782006 δ b * m768693 D δ b 1 * v132842 D b 2 3) / (b 0 ^ 7 * b 1 ^ 14) -
      ((w782006 δ b ^ 2 - v641011 b * (b 0 ^ 8 - b 2 ^ 8)) * v132842 D b 0 3 *
        (v132842 D b 1 3 * b 1 ^ 7 - v132842 D b 2 3 * b 2 ^ 7) / (b 1 ^ 14 * b 2 ^ 14) -
      2 * w782006 δ b * (m768693 D δ b 2 * v132842 D b 1 3 / b 2 ^ 14 -
        m768693 D δ b 1 * v132842 D b 2 3 / b 1 ^ 14)) =
      (w782006 δ b ^ 2 - v641011 b * (b 0 ^ 8 - b 2 ^ 8)) *
        (v132842 D b 1 3 * b 1 ^ 7 - v132842 D b 2 3 * b 2 ^ 7) *
        (b 1 ^ 7 * v132842 D b 1 3 + b 2 ^ 7 * v132842 D b 2 3 - b 0 ^ 7 * v132842 D b 0 3) /
        (b 0 ^ 7 * b 1 ^ 14 * b 2 ^ 14) := by
    unfold v641011
    field_simp
    ring
  rw [e, w169846, sub_self, mul_zero, zero_div]

theorem w514828 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {n c : Γ} {j k : ℕ}
    (hn : n ≠ 0) (hy : w y = n ^ (j + k)) (hx : w x ≤ c * n ^ j) : w (x / y) * n ^ k ≤ c := by
  rw [map_div₀, hy, pow_add, div_mul_eq_mul_div, mul_div_mul_right _ _ (pow_ne_zero _ hn),
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact hx

theorem w327073 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {n c : Γ}
    (hx : w x * n ≤ c) (hy : w y * n ≤ c) : w (x - y) * n ≤ c := by
  rcases le_max_iff.mp (Valuation.map_sub w x y) with h | h
  · exact le_trans (mul_le_mul' h le_rfl) hx
  · exact le_trans (mul_le_mul' h le_rfl) hy

theorem w036556 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : v090508 2 w δ) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hn : n746359 w b ≠ 0) (h0 : b 0 ≠ 0)
    (h1 : w (b 1) = n746359 w b) (h2 : w (b 2) = n746359 w b) :
    w (w409785 D δ (w956833 b) - w409785 D δ b) * n746359 w b ≤
      w 2 * max (f670928 D w b) (w874362 D w δ b) ^ 2 := by
  set n := n746359 w b with w955801
  set T := max (f670928 D w b) (w874362 D w δ b)
  have hb1 : b 1 ≠ 0 := fun h => hn (by rw [← h1, h, map_zero])
  have hb2 : b 2 ≠ 0 := fun h => hn (by rw [← h2, h, map_zero])
  have w376869 : (8 : F) ≠ 0 := by exact_mod_cast w969332 (K := K) (F := F) 8 (by norm_num)
  have w618899 : ∀ i j, w (v132842 D b i j) ≤ T * n ^ 2 := fun i j =>
    le_trans (w410758 D w b hn i j) (mul_le_mul' (le_max_left _ _) le_rfl)
  have hmi : ∀ k, w (m768693 D δ b k) ≤ T * n ^ 3 := fun k =>
    le_trans (w222127 D w δ b hn k) (mul_le_mul' (le_max_right _ _) le_rfl)
  have hH := w067286 hR K w δ hw hap b hE
  have het := w124821 hR K w δ hw hap b hE
  rw [w049945 D δ b hE h0 hb1 hb2 w376869]
  refine w327073 w ?_ ?_
  · have e1 : w (b 1 ^ 14 * b 2 ^ 14) = n ^ (27 + 1) := by
      rw [map_mul, map_pow, map_pow, h1, h2, ← pow_add]
    have hx : w ((w782006 δ b ^ 2 - v641011 b * (b 0 ^ 8 - b 2 ^ 8)) * v132842 D b 0 3 *
        (v132842 D b 1 3 * b 1 ^ 7 - v132842 D b 2 3 * b 2 ^ 7)) ≤ w 2 * T ^ 2 * n ^ 27 := by
      have hd : w (v132842 D b 1 3 * b 1 ^ 7 - v132842 D b 2 3 * b 2 ^ 7) ≤ T * n ^ 9 := by
        refine Valuation.map_sub_le _ ?_ ?_
        · rw [map_mul, map_pow, h1, show n ^ 9 = n ^ 2 * n ^ 7 by rw [← pow_add], ← mul_assoc]
          exact mul_le_mul' (w618899 1 3) le_rfl
        · rw [map_mul, map_pow, h2, show n ^ 9 = n ^ 2 * n ^ 7 by rw [← pow_add], ← mul_assoc]
          exact mul_le_mul' (w618899 2 3) le_rfl
      rw [map_mul, map_mul]
      calc _ ≤ w 2 * n ^ 16 * (T * n ^ 2) * (T * n ^ 9) :=
            mul_le_mul' (mul_le_mul' het (w618899 0 3)) hd
        _ = w 2 * T ^ 2 * n ^ 27 := by
          rw [show n ^ 27 = n ^ 16 * n ^ 2 * n ^ 9 by simp only [← pow_add]]
          simp only [sq, mul_comm, mul_left_comm, mul_assoc]
    simpa using w514828 w (k := 1) hn e1 hx
  · have w087246 : w (m768693 D δ b 2 * v132842 D b 1 3 / b 2 ^ 14) * n ^ 9 ≤ T ^ 2 := by
      refine w514828 w (j := 5) hn (by rw [map_pow, h2]) ?_
      rw [map_mul, show n ^ 5 = n ^ 3 * n ^ 2 by rw [← pow_add]]
      calc _ ≤ T * n ^ 3 * (T * n ^ 2) := mul_le_mul' (hmi 2) (w618899 1 3)
        _ = T ^ 2 * (n ^ 3 * n ^ 2) := by simp only [sq, mul_comm, mul_left_comm, mul_assoc]
    have w105579 : w (m768693 D δ b 1 * v132842 D b 2 3 / b 1 ^ 14) * n ^ 9 ≤ T ^ 2 := by
      refine w514828 w (j := 5) hn (by rw [map_pow, h1]) ?_
      rw [map_mul, show n ^ 5 = n ^ 3 * n ^ 2 by rw [← pow_add]]
      calc _ ≤ T * n ^ 3 * (T * n ^ 2) := mul_le_mul' (hmi 1) (w618899 2 3)
        _ = T ^ 2 * (n ^ 3 * n ^ 2) := by simp only [sq, mul_comm, mul_left_comm, mul_assoc]
    have q : w (m768693 D δ b 2 * v132842 D b 1 3 / b 2 ^ 14 - m768693 D δ b 1 * v132842 D b 2 3 / b 1 ^ 14) * n ^ 9
        ≤ T ^ 2 := w327073 w w087246 w105579
    rw [map_mul, map_mul]
    calc w 2 * w (w782006 δ b) *
          w (m768693 D δ b 2 * v132842 D b 1 3 / b 2 ^ 14 - m768693 D δ b 1 * v132842 D b 2 3 / b 1 ^ 14) * n
        ≤ w 2 * n ^ 8 *
          w (m768693 D δ b 2 * v132842 D b 1 3 / b 2 ^ 14 - m768693 D δ b 1 * v132842 D b 2 3 / b 1 ^ 14) * n :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hH) le_rfl) le_rfl
      _ = w 2 * (w (m768693 D δ b 2 * v132842 D b 1 3 / b 2 ^ 14 - m768693 D δ b 1 * v132842 D b 2 3 / b 1 ^ 14) *
          n ^ 9) := by
          rw [show n ^ 9 = n ^ 8 * n by rw [← pow_succ]]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w 2 * T ^ 2 := mul_le_mul' le_rfl q

theorem w720094 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (b : Fin 4 → F) (d : S.Dir) (i : Fin 4)
    (h : S.w d (b i) = n746359 (S.w d) b) : S.w579066 (b i) = n746359 S.w579066 b := by
  refine le_antisymm (w936126 _ b i) (Finset.sup_le fun j _ => ?_)
  by_contra hlt
  have h' := w101069 S (not_le.mp hlt) d
  rw [h] at h'
  exact absurd (w936126 (S.w d) b j) (not_le.mpr h')

theorem w610831 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (a : Fin 4 → F) (ζ : F) (X : Γ) (hB : v475981 S a ζ X)
    (hno : ¬ ∃ q, w022940 D S.w579066 S.δ0 (v157470 a ζ q)) (w337259 : ¬ ∃ q, e721402 S.w579066 (v157470 a ζ q) < 1) :
    max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) ^ 2 ≤ X := by
  have h := hB.2.2.1
  rw [w486531, dif_neg hno, dif_neg w337259] at h
  rw [show max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) ^ 4 =
    (max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) ^ 2) ^ 2 by rw [← pow_mul]] at h
  exact (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).mp h

def w107055 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (u g : F) (n B : Γ) : Prop :=
  (w (c 0) = n746359 w c → w (w104755 D δ c - u * g) * n ≤ B) ∧
  (w (c 2) = n746359 w c → w (w409785 D δ c - u * g) * n ≤ B) ∧
  (w (c 1) = n746359 w c → w (w409785 D δ (w956833 c) - u * g) * n ≤ B)

theorem w616562 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w553964 (x * y) = w553964 x + w553964 y := by
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y', rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul]
  rfl

theorem w236443 {x : Γ} (hx : x ≠ 0) (n : ℕ) : w553964 (x ^ n) = n * w553964 x := by
  induction n with
  | zero =>
    have h := w616562 (one_ne_zero (α := Γ)) (one_ne_zero (α := Γ))
    rw [one_mul] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    linarith
  | succ n ih =>
    rw [pow_succ, w616562 (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem w753024 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w553964 (x / y) = w553964 x - w553964 y := by
  have h := w616562 (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h
  linarith

theorem w602343 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : w553964 x ≤ w553964 y := by
  by_contra hlt
  have hy : y ≠ 0 := fun h0 => hx (le_antisymm (h0 ▸ h) zero_le')
  exact absurd h (not_le.mpr (w982526 hx (not_le.mp hlt) hy))

theorem w186257 {K F ι : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} [Fintype ι] (S : v895175 2 K F D) (d : S.Dir) (g : ι → F) (i0 : ι)
    (h0 : g i0 ≠ 0) :
    w553964 (Finset.univ.sup fun i => S.w d (g i)) = w553964 (Finset.univ.sup fun i => S.w579066 (g i)) := by
  have key : ∀ v v' : Valuation F Γ, (∀ x, w553964 (v x) = w553964 (v' x)) →
      w553964 (Finset.univ.sup fun i => v (g i)) ≤ w553964 (Finset.univ.sup fun i => v' (g i)) := by
    intro v v' w573381
    have : Nonempty ι := ⟨i0⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (g i))
    have hi' : (Finset.univ.sup fun i => v (g i)) = v (g i) := hi
    rw [hi', w573381]
    by_cases hgi : g i = 0
    · exfalso
      have h1 : v (g i0) ≤ Finset.univ.sup fun i => v (g i) :=
        Finset.le_sup (f := fun i => v (g i)) (Finset.mem_univ i0)
      rw [hi', hgi, map_zero] at h1
      exact (Valuation.ne_zero_iff v).mpr h0 (le_antisymm h1 zero_le')
    · exact w602343 ((Valuation.ne_zero_iff v').mpr hgi)
        (Finset.le_sup (f := fun i => v' (g i)) (Finset.mem_univ i))
  exact le_antisymm (key _ _ (S.size d)) (key _ _ fun x => (S.size d x).symm)

theorem w844200 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ (σ : Fin 4 → Fin 4) (u : Fin 4 → F), (∀ i, u i = 1 ∨ u i = ζ) ∧
      v157470 a ζ q = fun i => u i * a (σ i) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [v157470, v992182, w002935, w023256]⟩
  · exact ⟨![2, 3, 0, 1], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [v157470, v992182, w002935, w023256]⟩
  · exact ⟨![0, 2, 1, 3], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [v157470, v992182, w002935, w023256]⟩
  · exact ⟨![1, 3, 0, 2], fun _ => 1, fun _ => Or.inl rfl,
      by funext j; fin_cases j <;> simp [v157470, v992182, w002935, w023256]⟩
  · exact ⟨![0, 3, 2, 1], ![1, ζ, 1, ζ], fun j => by fin_cases j <;> simp,
      by funext j; fin_cases j <;> simp [v157470, v992182, w002935, w023256]⟩
  · exact ⟨![2, 1, 0, 3], ![1, ζ, 1, ζ], fun j => by fin_cases j <;> simp,
      by funext j; fin_cases j <;> simp [v157470, v992182, w002935, w023256]⟩

theorem w825356 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (σ : Fin 4 → Fin 4) (u : Fin 4 → F) (hu : ∀ i, D (u i) = 0)
    (i j : Fin 4) :
    v132842 D (fun k => u k * a (σ k)) i j = u i * u j * v132842 D a (σ i) (σ j) := by
  simp only [v132842, Derivation.leibniz, hu, smul_eq_mul]
  ring

theorem w010383 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (q : Fin 3 × Bool) :
    f670928 D v (v157470 a (algebraMap K F z) q) ≤ f670928 D v a := by
  have w573381 : v (algebraMap K F z) = 1 := w899511 v (by rw [← map_pow, hz, map_neg, map_one])
  obtain ⟨σ, u, hu, hc⟩ := w844200 a (algebraMap K F z) q
  have hD : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h <;> rw [h] <;> simp
  have hvu : ∀ i, v (u i) = 1 := fun i => by
    rcases hu i with h | h <;> rw [h] <;> simp [w573381]
  unfold f670928
  rw [w573578 v a w573381 q, div_eq_mul_inv, div_eq_mul_inv]
  refine mul_le_mul' (Finset.sup_le fun p _ => ?_) le_rfl
  rw [hc, w825356 D a σ u hD p.1 p.2, map_mul, map_mul, hvu, hvu, one_mul, one_mul]
  exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => v (v132842 D a p.1 p.2))
    (Finset.mem_univ (σ p.1, σ p.2))

theorem w177053 (hT : v108580) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (hs : w897359 D a)
    (hno : ¬ ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w337259 : ¬ ∃ q, e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (d : S.Dir) (q : Fin 3 × Bool)
    (hx : w486531 D (S.w d) (S.δ d) a (algebraMap K F z) =
      w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q))
    (w845670 : w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) ≤
      (S.w d 2 * (e721402 (S.w d) (v157470 a (algebraMap K F z) q) *
        f670928 D (S.w d) (v157470 a (algebraMap K F z) q)) ^ 2) ^ 2) : False := by
  obtain ⟨w467789, hdir⟩ := hT K F D S a z 1 hz hs
  obtain ⟨w994962, hlg, -⟩ := hdir d
  have hx0 : w486531 D S.w579066 S.δ0 a (algebraMap K F z) =
      max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) ^ 4 := by
    unfold w486531; rw [dif_neg hno, dif_neg w337259]
  have w172530 : max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) ≠ 0 := by
    intro h0; apply w467789; rw [hx0, h0]; simp
  have w512847 : w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) ≠ 0 := hx ▸ w994962
  have hem : e721402 (S.w d) (v157470 a (algebraMap K F z) q) ≤ 1 := by
    unfold e721402
    by_cases hN : n746359 (S.w d) (v157470 a (algebraMap K F z) q) = 0
    · rw [hN, div_zero]; exact zero_le'
    · rw [div_le_iff₀ (zero_lt_iff.mpr hN), one_mul]
      exact max_le (w936126 _ _ 0) (w936126 _ _ 1)
  have hep := w010383 D (S.w d) a z hz q
  have hR : w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) ≤
      (S.w d 2 * f670928 D (S.w d) a ^ 2) ^ 2 := by
    refine le_trans w845670 ?_
    have h1 : e721402 (S.w d) (v157470 a (algebraMap K F z) q) * f670928 D (S.w d) (v157470 a (algebraMap K F z) q)
        ≤ f670928 D (S.w d) a := by
      calc _ ≤ 1 * f670928 D (S.w d) a := mul_le_mul' hem hep
        _ = _ := one_mul _
    exact pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' h1 2)) 2
  have w941112 : (S.w d 2 * f670928 D (S.w d) a ^ 2) ^ 2 ≠ 0 :=
    fun h0 => w512847 (le_antisymm (h0 ▸ hR) zero_le')
  have w539215 : S.w d 2 ≠ 0 := by intro h0; apply w941112; simp [h0]
  have w973578 : f670928 D (S.w d) a ≠ 0 := by intro h0; apply w941112; simp [h0]
  have l1 := w602343 w512847 hR
  rw [← hx, hlg, hx0, w236443 w172530,
    w236443 (mul_ne_zero w539215 (pow_ne_zero _ w973578)),
    w616562 w539215 (pow_ne_zero _ w973578), w236443 w973578] at l1
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast w969332 (K := K) (F := F) 2 (by norm_num)
  have hw0 : S.w579066 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have w068834 : w875373 (1 : Γ) = 0 := by simpa using S.w342915 1
  have w387345 : S.w579066 2 < 1 := by simpa using S.small
  have w815067 : w553964 (S.w579066 2) < w553964 1 :=
    w425041 hw0 one_ne_zero (by rw [S.w342915, w068834]) w387345
  have w239942 : w553964 (1 : Γ) = 0 := by
    have h := w616562 (one_ne_zero (α := Γ)) (one_ne_zero (α := Γ))
    rw [one_mul] at h; linarith
  have hN : ∀ v : Valuation F Γ, n746359 v a ≠ 0 := fun v h0 => by
    have h1 := w936126 v a 0
    rw [h0] at h1
    exact (Valuation.ne_zero_iff v).mpr (hs.ne 0) (le_antisymm h1 zero_le')
  have hP : ∀ v : Valuation F Γ,
      (Finset.univ.sup fun p : Fin 4 × Fin 4 => v (v132842 D a p.1 p.2)) ≠ 0 := fun v =>
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr
      (hs.w727026 0 1 (by decide))))
      (Finset.le_sup (f := fun p : Fin 4 × Fin 4 => v (v132842 D a p.1 p.2)) (Finset.mem_univ (0, 1))))
  have w788478 : w553964 (f670928 D (S.w d) a) = w553964 (f670928 D S.w579066 a) := by
    unfold f670928
    rw [w753024 (hP _) (pow_ne_zero _ (hN _)),
      w753024 (hP _) (pow_ne_zero _ (hN _)),
      w236443 (hN _), w236443 (hN _),
      w186257 S d (fun p : Fin 4 × Fin 4 => v132842 D a p.1 p.2) (0, 1)
        (hs.w727026 0 1 (by decide))]
    unfold n746359
    rw [w186257 S d a 0 (hs.ne 0)]
  have w371983 : w553964 (f670928 D S.w579066 a) ≤ w553964 (max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a)) :=
    w602343 (div_ne_zero (hP _) (pow_ne_zero _ (hN _))) (le_max_left _ _)
  rw [S.size d 2] at l1
  push_cast at l1
  linarith

theorem w826828 (hC : Choice) (hT : v108580) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (hs : w897359 D a)
    (hno : ¬ ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w337259 : ¬ ∃ q, e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (d : S.Dir) :
    ∃ q, v676901 D (S.w d) (S.δ d) a (algebraMap K F z) = w130820 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) := by
  have w321604 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  unfold v676901
  by_cases h : ∃ q, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q)
  · rw [dif_pos h]
    have hx : w486531 D (S.w d) (S.δ d) a (algebraMap K F z) =
        w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) h.choose) := by
      unfold w486531; rw [dif_pos h]
    unfold w359541
    split_ifs with w845670
    · exact (w177053 hT K F D S a z hz hs hno w337259 d h.choose hx w845670).elim
    · exact ⟨h.choose, rfl⟩
  · rw [dif_neg h]
    split_ifs with h2
    · exact ⟨h2.choose, rfl⟩
    · exact ⟨(0, false), by simp [v157470, v992182, w002935]⟩

theorem w126937 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h : ¬ e721402 w c < 1) : max (w (c 0)) (w (c 1)) = n746359 w c := by
  have hle : max (w (c 0)) (w (c 1)) ≤ n746359 w c :=
    max_le (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1))
  refine le_antisymm hle (not_lt.mp fun hlt => h ?_)
  have hN : 0 < n746359 w c := lt_of_le_of_lt zero_le' hlt
  unfold e721402
  exact (div_lt_iff₀ hN).mpr (by simpa using hlt)

theorem w364270 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (z : K) (hz : z ^ 8 = -1)
    (w337259 : ¬ ∃ q, e721402 w (v157470 a (algebraMap K F z) q) < 1) (i j : Fin 4) (hij : i ≠ j) :
    max (w (a i)) (w (a j)) = n746359 w a := by
  have hζ : w (algebraMap K F z) = 1 := w899511 w (by rw [← map_pow, hz, map_neg, map_one])
  have P : ∀ q, max (w (v157470 a (algebraMap K F z) q 0)) (w (v157470 a (algebraMap K F z) q 1)) =
      n746359 w a := fun q => by
    rw [← w573578 w a hζ q]
    exact w126937 w _ fun h => w337259 ⟨q, h⟩
  have w452241 := P (0, false)
  have w538416 := P (0, true)
  have w411656 := P (1, false)
  have w366992 := P (1, true)
  have w316888 := P (2, false)
  have w535564 := P (2, true)
  simp only [v157470, v992182, w002935, w023256, map_mul, hζ, one_mul, Bool.false_eq_true, ite_true, ite_false,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_three] at w452241 w538416 w411656 w366992 w316888 w535564
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
    first | assumption | rwa [max_comm]

theorem w201458 {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact Valuation.map_add_le _ ih (by rw [map_one])

theorem w209179 {F : Type} [Field F] (w : Valuation F Γ) {a x c : F} (ha : w a ≤ 1)
    (hx : w x ≤ 1) (hc : w c ≤ 1) : w (a * x + c) ≤ 1 :=
  Valuation.map_add_le _ (by rw [map_mul]; exact mul_le_one' ha hx) hc

theorem w114960 {F : Type} [Field F] (w : Valuation F Γ) (hw : w 2 < 1) {ζ : F}
    (hζ : ζ ^ 8 = -1) : w (ζ - 1) < 1 := by
  have h1 : w ζ = 1 := w899511 w hζ
  have hx : w (ζ - 1) ≤ 1 := Valuation.map_sub_le _ h1.le (by rw [map_one])
  have hn : ∀ n : ℕ, w ((OfNat.ofNat n : ℕ) : F) ≤ 1 := fun n => w201458 w _
  have w905775 : w (4 : F) ≤ 1 := by simpa using hn 4
  have w948014 : w (14 : F) ≤ 1 := by simpa using hn 14
  have w946015 : w (28 : F) ≤ 1 := by simpa using hn 28
  have w789891 : w (35 : F) ≤ 1 := by simpa using hn 35
  have c1 : w (1 : F) ≤ 1 := by rw [map_one]
  set x := ζ - 1 with hxd
  have hP : w (((((((4 * x + 14) * x + 28) * x + 35) * x + 28) * x + 14) * x + 4) * x + 1) ≤ 1 :=
    w209179 w (w209179 w (w209179 w (w209179 w
      (w209179 w (w209179 w (w209179 w w905775 hx w948014) hx w946015) hx w789891)
      hx w946015) hx w948014) hx w905775) hx c1
  have e : x ^ 8 =
      -2 * (((((((4 * x + 14) * x + 28) * x + 35) * x + 28) * x + 14) * x + 4) * x + 1) := by
    rw [hxd]; linear_combination hζ
  have w376869 : w x ^ 8 < 1 := by
    rw [← map_pow, e, map_mul, Valuation.map_neg]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hP) hw
  by_contra hc
  exact absurd w376869 (not_lt.mpr (one_le_pow₀ (not_lt.mp hc)))

theorem w275629 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) : w (δ (-2) + 2) ≤ w 2 * w 2 := by
  have w081924 := hap.add
  have hmul := hap.mul
  have hpr := hap.prime
  simp only [Nat.cast_ofNat] at w081924 hmul hpr
  have h0 : δ 0 = 0 := by
    have h := hmul 0 0
    simp only [mul_zero, zero_mul, map_zero, sub_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le')
  have w110546 : w (δ 1) ≤ w 2 := by
    have h := hmul 1 1
    rw [one_mul, show δ 1 - 1 * δ 1 - 1 * δ 1 = -δ 1 by ring, Valuation.map_neg, map_one,
      mul_one, mul_one] at h
    exact h
  have hdm : w (δ (-1)) ≤ w 2 := by
    have h := w081924 1 (-1)
    rw [show (1 : F) + -1 = 0 by ring, h0, Valuation.map_neg, map_one, max_self, mul_one] at h
    rw [show δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 by ring]
    exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact h) w110546
  have h3 := hmul (-1) 2
  rw [show (-1 : F) * 2 = -2 by ring, Valuation.map_neg, map_one, one_mul] at h3
  rw [show δ (-2) + 2 = (δ (-2) - -1 * δ 2 - 2 * δ (-1)) - (δ 2 - 2) + 2 * δ (-1) by ring]
  refine Valuation.map_add_le _ (Valuation.map_sub_le _ h3 hpr) ?_
  rw [map_mul]
  exact mul_le_mul_of_nonneg_left hdm zero_le'

theorem w683505 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : v090508 2 w δ) (z : K)
    (hz : z ^ 8 = -1) : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2 := by
  set ζ := algebraMap K F z with w052822
  have hζ : ζ ^ 8 = -1 := by rw [w052822, ← map_pow, hz, map_neg, map_one]
  have h1 : w ζ = 1 := w899511 w hζ
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast w969332 (K := K) (F := F) 2 (by norm_num)
  have w919761 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have w043364 := (hR K F w δ hw hap).2 ζ (w114960 w hw hζ)
  rw [show ζ ^ 8 - 1 = -2 by rw [hζ]; ring] at w043364
  have hsq : w (ζ ^ 2 - 1) ≤ 1 :=
    Valuation.map_sub_le _ (by rw [map_pow, h1, one_pow]) (by rw [map_one])
  have hrhs : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2 : F))) ≤ w 2 := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_of_le_one_right' hsq
    · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_of_le_one_left' hw.le
    · rw [Valuation.map_neg]
  have hE := w043364.trans hrhs
  have w117673 : w (δ (-2) / 2 + 1) ≤ w 2 := by
    have e : w (δ (-2) / 2 + 1) = w (δ (-2) + 2) / w 2 := by
      rw [← map_div₀]; congr 1; field_simp
    rw [e, div_le_iff₀ (zero_lt_iff.mpr w919761)]
    exact w275629 w δ hap
  have hmid : w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) ≤ w 2 := by
    rw [show 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
      (δ (-2) / 2 + 1) - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) by ring]
    exact Valuation.map_sub_le _ w117673 hE
  rw [show 4 * δ ζ - ζ ^ 5 = -ζ * (4 * ζ ^ 7 * δ ζ + ζ ^ 4) by
      linear_combination (4 * δ ζ) * hζ,
    map_mul, Valuation.map_neg, h1, one_mul]
  exact hmid

theorem w775955 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (x : F) : D (algebraMap K F z * x) = algebraMap K F z * D x := by
  rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

def w447770 {F : Type} [Field F] (δ : F → F) (ζ x : F) : F :=
  δ (ζ * x) - ζ * δ x - x * δ ζ

theorem w171367 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) (ζ : F) (w573381 : w ζ = 1) (x : F) :
    w (w447770 δ ζ x) ≤ w 2 * w x := by
  have h := hap.mul ζ x
  simp only [Nat.cast_ofNat, w573381, one_mul] at h
  exact h

def w536341 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (b : Fin 4 → F) : F :=
  -(4 * ζ * (w447770 δ ζ (b 3) * v132842 D b 1 2 + w447770 δ ζ (b 1) * v132842 D b 2 3))

def w083881 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (b : Fin 4 → F) : F :=
  4 * ζ * (w447770 δ ζ (b 1) * v132842 D b 0 3 - w447770 δ ζ (b 3) * v132842 D b 0 1)

theorem w735830 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F) :
    m768693 D δ (w002935 ζ 2 b) 0 = -(ζ ^ 2 * m768693 D δ b 0) - ζ * (4 * δ ζ) * (b 2 * v132842 D b 1 3) +
      w536341 D δ ζ b := by
  simp only [m768693, v015178, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, v132842,
    w536341, w447770, w002935]
  simp [Fin.succAbove, hD]
  ring

theorem w476256 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F) :
    m768693 D δ (w002935 ζ 2 b) 2 = -(ζ ^ 2 * m768693 D δ b 2) + ζ * (4 * δ ζ) * (b 0 * v132842 D b 1 3) +
      w083881 D δ ζ b := by
  simp only [m768693, v015178, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, v132842,
    w083881, w447770, w002935]
  simp [Fin.succAbove, Fin.lt_def, hD]
  ring

theorem w244892 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F)
    (h0 : b 0 ≠ 0) :
    w104755 D δ (w002935 ζ 2 b) - ζ ^ 4 * w104755 D δ b =
      (b 2 * v132842 D b 1 3 * (2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * m768693 D δ b 0 - 2 * m768693 D δ b 0 +
          ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 * (b 2 * v132842 D b 1 3) +
          2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5) * (b 2 * v132842 D b 1 3) - 2 * ζ ^ 4 * (b 1 * v132842 D b 2 3)) +
        2 * (-(ζ ^ 2 * m768693 D δ b 0) - ζ * (4 * δ ζ) * (b 2 * v132842 D b 1 3)) *
          w536341 D δ ζ b + w536341 D δ ζ b ^ 2) / b 0 ^ 7 := by
  have hM := w735830 D δ ζ hD b
  have hc : w104755 D δ (w002935 ζ 2 b) * b 0 ^ 7 = m768693 D δ (w002935 ζ 2 b) 0 ^ 2 +
      ζ ^ 4 * b 2 * b 3 * v132842 D b 1 3 * v132842 D b 1 2 := by
    have e : w104755 D δ (w002935 ζ 2 b) = (m768693 D δ (w002935 ζ 2 b) 0 ^ 2 +
        ζ ^ 4 * b 2 * b 3 * v132842 D b 1 3 * v132842 D b 1 2) / b 0 ^ 7 := by
      unfold w104755
      congr 1
      simp [w002935, v132842, hD]
      ring
    rw [e]
    exact div_mul_cancel₀ _ (pow_ne_zero _ h0)
  have hb : w104755 D δ b * b 0 ^ 7 = m768693 D δ b 0 ^ 2 + b 1 * b 2 * v132842 D b 1 3 * v132842 D b 2 3 :=
    div_mul_cancel₀ _ (pow_ne_zero _ h0)
  rw [hM] at hc
  rw [eq_div_iff (pow_ne_zero _ h0)]
  unfold w536341 v132842 at *
  linear_combination hc - ζ ^ 4 * hb + (b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) *
    (ζ ^ 4 * b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) + 2 * m768693 D δ b 0)) * hζ

theorem w549157 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h2 : b 2 ≠ 0) :
    w409785 D δ (w002935 ζ 2 b) - ζ ^ 4 * w409785 D δ b =
      (v132842 D b 1 3 * (2 * m768693 D δ b 2 * b 0 ^ 8 -
               2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * m768693 D δ b 2 * b 0 ^ 8 +
               (ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 + 2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5)) * (b 0 ^ 9 * v132842 D b 1 3) +
               2 * ζ ^ 4 * (v132842 D b 1 3 * b 0 * (b 3 ^ 8 - b 2 ^ 8)) -
               2 * ζ ^ 4 * (b 2 ^ 8 * b 3 * v132842 D b 0 1)) +
        b 0 ^ 7 * (2 * (-(ζ ^ 2 * m768693 D δ b 2) + ζ * (4 * δ ζ) * (b 0 * v132842 D b 1 3)) *
          w083881 D δ ζ b + w083881 D δ ζ b ^ 2)) / b 2 ^ 14 := by
  have hM := w476256 D δ ζ hD b
  have hc : w409785 D δ (w002935 ζ 2 b) * b 2 ^ 14 = b 0 ^ 7 * m768693 D δ (w002935 ζ 2 b) 2 ^ 2 +
      ζ ^ 2 * v132842 D b 3 1 * (b 2 ^ 8 * (ζ * b 1) * (ζ * v132842 D b 0 3) +
        (b 0 ^ 8 - (ζ * b 3) ^ 8) * b 0 * (ζ ^ 2 * v132842 D b 3 1)) := by
    have e : w409785 D δ (w002935 ζ 2 b) = (b 0 ^ 7 * m768693 D δ (w002935 ζ 2 b) 2 ^ 2 +
        ζ ^ 2 * v132842 D b 3 1 * (b 2 ^ 8 * (ζ * b 1) * (ζ * v132842 D b 0 3) +
          (b 0 ^ 8 - (ζ * b 3) ^ 8) * b 0 * (ζ ^ 2 * v132842 D b 3 1))) / b 2 ^ 14 := by
      unfold w409785
      congr 1
      simp [w002935, v132842, hD, v641011]
      ring
    rw [e]
    exact div_mul_cancel₀ _ (pow_ne_zero _ h2)
  have hb : w409785 D δ b * b 2 ^ 14 = b 0 ^ 7 * m768693 D δ b 2 ^ 2 +
      v132842 D b 1 3 * (b 2 ^ 8 * b 3 * v132842 D b 0 1 + v641011 b * b 0 * v132842 D b 1 3) :=
    div_mul_cancel₀ _ (pow_ne_zero _ h2)
  rw [hM] at hc
  rw [eq_div_iff (pow_ne_zero _ h2)]
  unfold w083881 v132842 v641011 at *
  linear_combination hc - ζ ^ 4 * hb + (b 0 * (b 1 * D (b 3) - b 3 * D (b 1)) *
    (ζ ^ 4 * b 0 ^ 8 * (b 1 * D (b 3) - b 3 * D (b 1)) - 2 * b 0 ^ 7 * m768693 D δ b 2 -
      ζ ^ 4 * b 3 ^ 8 * (b 1 * D (b 3) - b 3 * D (b 1)))) * hζ -
    (b 0 * ζ ^ 4 * (b 1 * D (b 3) - b 3 * D (b 1)) ^ 2) * hE

theorem w505066 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {p q : Γ}
    (hx : w x ≤ p) (hy : w y ≤ q) : w (x * y) ≤ p * q := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem w790309 {F : Type} [Field F] (w : Valuation F Γ) {N d : F} {n c : Γ} {k : ℕ}
    (hn : n ≠ 0) (hd : w d = n ^ (k + 1)) (hN : w N ≤ c * n ^ k) : w (N / d) * n ≤ c := by
  rw [map_div₀, hd, pow_succ, div_mul_eq_mul_div, mul_div_mul_right _ _ hn,
    div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact hN

theorem w740189 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : v090508 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hk : w (4 * δ ζ - ζ ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : n746359 w b ≠ 0) :
    (∀ k : ℕ, w (ζ ^ k) = 1) ∧ w ζ = 1 ∧ w (4 * δ ζ - ζ ^ 5) ≤ 1 ∧
      w ((4 * δ ζ - ζ ^ 5) ^ 2) ≤ w 2 ∧ w (4 * δ ζ) ≤ 1 ∧ w (4 : F) ≤ 1 ∧
      (∀ i j, w (v132842 D b i j) ≤ max (f670928 D w b) (w874362 D w δ b) * n746359 w b ^ 2) ∧
      (∀ k, w (m768693 D δ b k) ≤ max (f670928 D w b) (w874362 D w δ b) * n746359 w b ^ 3) ∧
      (∀ i j k, w (b i * v132842 D b j k) ≤ max (f670928 D w b) (w874362 D w δ b) * n746359 w b ^ 3) ∧
      ∀ i j k, w (w447770 δ ζ (b i) * v132842 D b j k) ≤
        w 2 * (max (f670928 D w b) (w874362 D w δ b) * n746359 w b ^ 3) := by
  have w573381 : w ζ = 1 := w899511 w hζ
  have hz : ∀ k : ℕ, w (ζ ^ k) = 1 := fun k => by rw [map_pow, w573381, one_pow]
  have h1 : w 2 ≤ 1 := hw.le
  have hs1 : w (4 * δ ζ - ζ ^ 5) ≤ 1 := hk.trans h1
  have w618899 : ∀ i j, w (v132842 D b i j) ≤ max (f670928 D w b) (w874362 D w δ b) * n746359 w b ^ 2 := fun i j =>
    (w410758 D w b hn i j).trans (mul_le_mul' (le_max_left _ _) le_rfl)
  refine ⟨hz, w573381, hs1, ?_, ?_, ?_, w618899, fun k =>
    (w222127 D w δ b hn k).trans (mul_le_mul' (le_max_right _ _) le_rfl), ?_, ?_⟩
  · rw [map_pow, sq]
    exact (mul_le_mul' hk hs1).trans (le_of_eq (mul_one _))
  · have e : 4 * δ ζ = (4 * δ ζ - ζ ^ 5) + ζ ^ 5 := by ring
    rw [e]; exact Valuation.map_add_le _ hs1 (hz 5).le
  · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h1 h1
  · intro i j k
    refine (w505066 w (w936126 w b i) (w618899 j k)).trans (le_of_eq ?_)
    simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
  · intro i j k
    refine (w505066 w ((w171367 w δ hap ζ w573381 (b i)).trans
      (mul_le_mul' le_rfl (w936126 w b i))) (w618899 j k)).trans (le_of_eq ?_)
    simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]

theorem w732892 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : v090508 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (hk : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (b : Fin 4 → F) (hn : n746359 w b ≠ 0) (h0 : w (b 0) = n746359 w b) :
    w (w104755 D δ (w002935 ζ 2 b) - ζ ^ 4 * w104755 D δ b) * n746359 w b ≤
      w 2 * max (f670928 D w b) (w874362 D w δ b) ^ 2 := by
  have w055743 : b 0 ≠ 0 := fun h => hn (by rw [← h0, h, map_zero])
  obtain ⟨hz, w573381, hs1, w344415, h4, w300638, -, hmi, w539633, hE⟩ :=
    w740189 D w δ hw hap ζ hζ hk b hn
  rw [w244892 D δ ζ hζ hD b w055743]
  set n := n746359 w b
  set T := max (f670928 D w b) (w874362 D w δ b)
  have h1 : w 2 ≤ 1 := hw.le
  have hR : w (w536341 D δ ζ b) ≤ w 2 * (T * n ^ 3) := by
    unfold w536341
    rw [Valuation.map_neg]
    exact (w505066 w (w505066 w w300638 w573381.le)
      (Valuation.map_add_le _ (hE 3 1 2) (hE 1 2 3))).trans (le_of_eq (by rw [mul_one, one_mul]))
  have hG : w (-(ζ ^ 2 * m768693 D δ b 0) - ζ * (4 * δ ζ) * (b 2 * v132842 D b 1 3)) ≤ T * n ^ 3 := by
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [Valuation.map_neg]
      exact (w505066 w (hz 2).le (hmi 0)).trans (le_of_eq (one_mul _))
    · exact (w505066 w (w505066 w w573381.le h4) (w539633 2 1 3)).trans
        (le_of_eq (by rw [mul_one, one_mul]))
  have hQ : w (2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * m768693 D δ b 0 - 2 * m768693 D δ b 0 +
      ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 * (b 2 * v132842 D b 1 3) +
      2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5) * (b 2 * v132842 D b 1 3) - 2 * ζ ^ 4 * (b 1 * v132842 D b 2 3)) ≤
      w 2 * (T * n ^ 3) := by
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
      (Valuation.map_sub_le _ ?_ ?_) ?_) ?_) ?_
    · exact (w505066 w (w505066 w (w505066 w le_rfl (hz 3).le) hs1)
        (hmi 0)).trans (le_of_eq (by rw [mul_one, mul_one]))
    · exact w505066 w le_rfl (hmi 0)
    · exact (w505066 w (w505066 w (hz 2).le w344415) (w539633 2 1 3)).trans
        (le_of_eq (by rw [one_mul]))
    · exact (w505066 w (w505066 w (w505066 w le_rfl (hz 7).le) hs1)
        (w539633 2 1 3)).trans (le_of_eq (by rw [mul_one, mul_one]))
    · exact (w505066 w (w505066 w le_rfl (hz 4).le) (w539633 1 2 3)).trans
        (le_of_eq (by rw [mul_one]))
  refine w790309 w (k := 6) hn (by rw [map_pow, h0]) ?_
  refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
  · exact (w505066 w (w539633 2 1 3) hQ).trans (le_of_eq (by
      simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]))
  · calc _ ≤ w 2 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) :=
          w505066 w (w505066 w le_rfl hG) hR
      _ ≤ 1 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) := mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
      _ = w 2 * T ^ 2 * n ^ 6 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  · rw [map_pow]
    calc _ ≤ (w 2 * (T * n ^ 3)) ^ 2 := pow_le_pow_left' hR 2
      _ ≤ (1 * (T * n ^ 3)) * (w 2 * (T * n ^ 3)) := by
          rw [sq]; exact mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
      _ = w 2 * T ^ 2 * n ^ 6 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]

theorem w408970 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : v090508 2 w δ) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : ∀ x, D (ζ * x) = ζ * D x) (hk : w (4 * δ ζ - ζ ^ 5) ≤ w 2)
    (b : Fin 4 → F) (w957510 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hn : n746359 w b ≠ 0)
    (h2 : w (b 2) = n746359 w b) :
    w (w409785 D δ (w002935 ζ 2 b) - ζ ^ 4 * w409785 D δ b) * n746359 w b ≤
      w 2 * max (f670928 D w b) (w874362 D w δ b) ^ 2 := by
  have hb2 : b 2 ≠ 0 := fun h => hn (by rw [← h2, h, map_zero])
  obtain ⟨hz, w573381, hs1, w344415, h4, w300638, w618899, hmi, w539633, hE⟩ :=
    w740189 D w δ hw hap ζ hζ hk b hn
  rw [w549157 D δ ζ hζ hD b w957510 hb2]
  have w683248 := w571342 w b
  have hle := w936126 w b
  set n := n746359 w b
  set T := max (f670928 D w b) (w874362 D w δ b)
  have h1 : w 2 ≤ 1 := hw.le
  have hR : w (w083881 D δ ζ b) ≤ w 2 * (T * n ^ 3) := by
    unfold w083881
    exact (w505066 w (w505066 w w300638 w573381.le)
      (Valuation.map_sub_le _ (hE 1 0 3) (hE 3 0 1))).trans (le_of_eq (by rw [mul_one, one_mul]))
  have hG : w (-(ζ ^ 2 * m768693 D δ b 2) + ζ * (4 * δ ζ) * (b 0 * v132842 D b 1 3)) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [Valuation.map_neg]
      exact (w505066 w (hz 2).le (hmi 2)).trans (le_of_eq (one_mul _))
    · exact (w505066 w (w505066 w w573381.le h4) (w539633 0 1 3)).trans
        (le_of_eq (by rw [mul_one, one_mul]))
  have w967377 : w (2 * (-(ζ ^ 2 * m768693 D δ b 2) + ζ * (4 * δ ζ) * (b 0 * v132842 D b 1 3)) *
      w083881 D δ ζ b + w083881 D δ ζ b ^ 2) ≤ w 2 * T ^ 2 * n ^ 6 := by
    refine Valuation.map_add_le _ ?_ ?_
    · calc _ ≤ w 2 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) :=
            w505066 w (w505066 w le_rfl hG) hR
        _ ≤ 1 * (T * n ^ 3) * (w 2 * (T * n ^ 3)) := mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
        _ = w 2 * T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
    · rw [map_pow]
      calc _ ≤ (w 2 * (T * n ^ 3)) ^ 2 := pow_le_pow_left' hR 2
        _ ≤ (1 * (T * n ^ 3)) * (w 2 * (T * n ^ 3)) := by
            rw [sq]; exact mul_le_mul' (mul_le_mul' h1 le_rfl) le_rfl
        _ = w 2 * T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  have w959454 : w (b 3 ^ 8 - b 2 ^ 8) ≤ n ^ 8 := Valuation.map_sub_le _ (w683248 3 8) (w683248 2 8)
  have hQ : w (2 * m768693 D δ b 2 * b 0 ^ 8 -
      2 * ζ ^ 3 * (4 * δ ζ - ζ ^ 5) * m768693 D δ b 2 * b 0 ^ 8 +
      (ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 + 2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5)) * (b 0 ^ 9 * v132842 D b 1 3) +
      2 * ζ ^ 4 * (v132842 D b 1 3 * b 0 * (b 3 ^ 8 - b 2 ^ 8)) -
      2 * ζ ^ 4 * (b 2 ^ 8 * b 3 * v132842 D b 0 1)) ≤ w 2 * (T * n ^ 11) := by
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
      (Valuation.map_sub_le _ ?_ ?_) ?_) ?_) ?_
    · exact (w505066 w (w505066 w le_rfl (hmi 2)) (w683248 0 8)).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]))
    · exact (w505066 w (w505066 w (w505066 w
        (w505066 w le_rfl (hz 3).le) hs1) (hmi 2)) (w683248 0 8)).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc,
          mul_left_comm]))
    · have hf : w (ζ ^ 2 * (4 * δ ζ - ζ ^ 5) ^ 2 + 2 * ζ ^ 7 * (4 * δ ζ - ζ ^ 5)) ≤ w 2 :=
        Valuation.map_add_le _ ((w505066 w (hz 2).le w344415).trans (le_of_eq (one_mul _)))
          ((w505066 w (w505066 w le_rfl (hz 7).le) hs1).trans
            (le_of_eq (by rw [mul_one, mul_one])))
      exact (w505066 w hf (w505066 w (w683248 0 9) (w618899 1 3))).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]))
    · exact (w505066 w (w505066 w le_rfl (hz 4).le) (w505066 w
        (w505066 w (w618899 1 3) (hle 0)) w959454)).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc,
          mul_left_comm]))
    · exact (w505066 w (w505066 w le_rfl (hz 4).le) (w505066 w
        (w505066 w (w683248 2 8) (hle 3)) (w618899 0 1))).trans
        (le_of_eq (by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc,
          mul_left_comm]))
  refine w790309 w (k := 13) hn (by rw [map_pow, h2]) ?_
  refine Valuation.map_add_le _ ?_ ?_
  · exact (w505066 w (w618899 1 3) hQ).trans (le_of_eq (by
      simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]))
  · exact (w505066 w (w683248 0 7) w967377).trans (le_of_eq (by
      rw [mul_comm (n ^ 7), mul_assoc (w 2 * T ^ 2), ← pow_add]))

theorem w875350 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : v090508 2 w δ) (z : K) (hz : z ^ 8 = -1)
    (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : n746359 w b ≠ 0) :
    (w (b 0) = n746359 w b → w (w104755 D δ (w002935 (algebraMap K F z) 2 b) - algebraMap K F z ^ 4 * w104755 D δ b) * n746359 w b ≤
      w 2 * max (f670928 D w b) (w874362 D w δ b) ^ 2) ∧
    (b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 → w (b 2) = n746359 w b →
      w (w409785 D δ (w002935 (algebraMap K F z) 2 b) - algebraMap K F z ^ 4 * w409785 D δ b) * n746359 w b ≤
        w 2 * max (f670928 D w b) (w874362 D w δ b) ^ 2) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  exact ⟨fun h0 => w732892 D w δ hw hap _ hζ (w775955 D z) hk b hn h0,
    fun hE h2 => w408970 D w δ hw hap _ hζ (w775955 D z) hk b hE hn h2⟩

theorem w295830 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (x : F) : D (algebraMap K F z * x) = algebraMap K F z * D x := by
  rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

theorem w795664 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (z : K) (b : Fin 4 → F) :
    m768693 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] 0 =
      -algebraMap K F z * m768693 D δ b 0 +
        algebraMap K F z ^ 5 * b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) +
        (b 2 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
          4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
            b 2 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1)) := by
  simp only [m768693, v015178, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
  simp [Fin.succAbove]
  ring

theorem w379200 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (z : K) (b : Fin 4 → F) :
    m768693 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] 2 =
      -algebraMap K F z *
          (m768693 D δ b 2 + algebraMap K F z ^ 4 * b 0 * (b 1 * D (b 3) - b 3 * D (b 1))) +
        -((b 0 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
          4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
            b 0 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1))) := by
  simp only [m768693, v015178, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply]
  simp [Fin.succAbove]
  ring

theorem w700811 {F : Type} [Field F] (z w747348 w583709 w462446 d1 d2 d3 m0 eps e : F)
    (hz : z ^ 8 = -1) :
    (-z * m0 + z ^ 5 * w583709 * (w747348 * d3 - w462446 * d1) + (w583709 * eps + 4 * e) * (w747348 * d3 - w462446 * d1)) ^ 2
    + w462446 * (z * w583709) * (w462446 * d1 - w747348 * d3) * (z * w583709 * d1 - w747348 * (z * d2)) =
      z ^ 7 * (z ^ 11 * (
        m0 ^ 2 + w747348 * w583709 * (w747348 * d3 - w462446 * d1) * (w583709 * d3 - w462446 * d2)) +
        2 * (z ^ 11 * (-(z ^ 4 * w583709 * (w747348 * d3 - w462446 * d1) * m0) - w747348 * w583709 * (w747348 * d3 -
        w462446 * d1) * (w583709 * d3 - w462446 * d2))) - z * (((w583709 * eps + 4 * e) * (w747348 * d3 -
        w462446 * d1)) * (2 * (-z * m0 + z ^ 5 * w583709 * (w747348 * d3 - w462446 * d1)) + (w583709 * eps +
        4 * e) * (w747348 * d3 - w462446 * d1)))) := by
  linear_combination (
    w747348 ^ 2*w583709 ^ 2*d3 ^ 2*eps ^ 2 + 2*w747348 ^ 2*w583709 ^ 2*d3 ^ 2*eps*z ^ 5 +
    w747348 ^ 2*w583709 ^ 2*d3 ^ 2*z ^ 10 - w747348 ^ 2*w583709*w462446*d2*d3*z ^ 10 + w747348 ^ 2*w583709*w462446*d2*d3*z ^ 2 +
    8*w747348 ^ 2*w583709*d3 ^ 2*e*eps + 8*w747348 ^ 2*w583709*d3 ^ 2*e*z ^ 5 + 16*w747348 ^ 2*d3 ^ 2*e ^ 2 -
    2*w747348*w583709 ^ 2*w462446*d1*d3*eps ^ 2 - 4*w747348*w583709 ^ 2*w462446*d1*d3*eps*z ^ 5 - w747348*w583709 ^ 2*w462446*d1*d3*z ^ 10 -
    w747348*w583709 ^ 2*w462446*d1*d3*z ^ 2 + w747348*w583709*w462446 ^ 2*d1*d2*z ^ 10 - w747348*w583709*w462446 ^ 2*d1*d2*z ^ 2 -
    16*w747348*w583709*w462446*d1*d3*e*eps - 16*w747348*w583709*w462446*d1*d3*e*z ^ 5 - 2*w747348*w583709*d3*eps*m0*z +
    2*w747348*w583709*d3*m0*z ^ 14 - 2*w747348*w583709*d3*m0*z ^ 6 - 32*w747348*w462446*d1*d3*e ^ 2 - 8*w747348*d3*e*m0*z +
    w583709 ^ 2*w462446 ^ 2*d1 ^ 2*eps ^ 2 + 2*w583709 ^ 2*w462446 ^ 2*d1 ^ 2*eps*z ^ 5 + w583709 ^ 2*w462446 ^ 2*d1 ^ 2*z ^ 2
    + 8*w583709*w462446 ^ 2*d1 ^ 2*e*eps + 8*w583709*w462446 ^ 2*d1 ^ 2*e*z ^ 5 + 2*w583709*w462446*d1*eps*m0*z -
    2*w583709*w462446*d1*m0*z ^ 14 + 2*w583709*w462446*d1*m0*z ^ 6 + 16*w462446 ^ 2*d1 ^ 2*e ^ 2 + 8*w462446*d1*e*m0*z -
    m0 ^ 2*z ^ 10 + m0 ^ 2*z ^ 2) * hz

theorem w451054 {F : Type} [Field F] (z w277002 w747348 w583709 w462446 d0 d1 d3 w066881 eps e : F)
    (hz : z ^ 8 = -1) (hE : w277002 ^ 8 + w462446 ^ 8 = w747348 ^ 8 + w583709 ^ 8) :
    (z * w277002) ^ 7 * (-z * (w066881 + z ^ 4 * w277002 * (w747348 * d3 - w462446 * d1)) + -((w277002 * eps +
    4 * e) * (w747348 * d3 - w462446 * d1))) ^ 2 + (w462446 * d1 - w747348 * d3) * ((z * w583709) ^ 8 * w747348 * (z * w277002 * d3
    - w462446 * (z * d0)) + ((z * w277002) ^ 8 - w462446 ^ 8) * (z * w277002) * (w462446 * d1 - w747348 * d3)) =
      z ^ 14 * (z ^ 11 * (
        w277002 ^ 7 * w066881 ^ 2 + (w747348 * d3 - w462446 * d1) * (w583709 ^ 8 * w462446 * (w277002 * d1 - w747348 * d0) + (w277002 ^ 8 -
        w747348 ^ 8) * w277002 * (w747348 * d3 - w462446 * d1))) +
        2 * (z ^ 11 * (z ^ 4 * w277002 ^ 8 * (w747348 * d3 - w462446 * d1) * w066881 - (w277002 ^ 8 -
        w747348 ^ 8) * w277002 * (w747348 * d3 - w462446 * d1) ^ 2 - w583709 ^ 8 * w462446 * (w277002 * d1 - w747348 * d0) * (w747348 * d3 -
        w462446 * d1))) - z * w277002 ^ 7 * (-((w277002 * eps + 4 * e) * (w747348 * d3 - w462446 * d1)) * (2 * (-z * (w066881
        + z ^ 4 * w277002 * (w747348 * d3 - w462446 * d1))) + -((w277002 * eps + 4 * e) * (w747348 * d3 - w462446 * d1))))) := by
  linear_combination (
    -z*(-w277002 ^ 9*w747348 ^ 2*d3 ^ 2*eps ^ 2*z ^ 6 - 2*w277002 ^ 9*w747348 ^ 2*d3 ^ 2*eps*z ^ 11 -
    w277002 ^ 9*w747348 ^ 2*d3 ^ 2*z ^ 16 - w277002 ^ 9*w747348 ^ 2*d3 ^ 2 + 2*w277002 ^ 9*w747348*w462446*d1*d3*eps ^ 2*z ^ 6 +
    4*w277002 ^ 9*w747348*w462446*d1*d3*eps*z ^ 11 + 2*w277002 ^ 9*w747348*w462446*d1*d3*z ^ 16 + 2*w277002 ^ 9*w747348*w462446*d1*d3 -
    w277002 ^ 9*w462446 ^ 2*d1 ^ 2*eps ^ 2*z ^ 6 - 2*w277002 ^ 9*w462446 ^ 2*d1 ^ 2*eps*z ^ 11 -
    w277002 ^ 9*w462446 ^ 2*d1 ^ 2*z ^ 16 - w277002 ^ 9*w462446 ^ 2*d1 ^ 2 - 8*w277002 ^ 8*w747348 ^ 2*d3 ^ 2*e*eps*z ^ 6 -
    8*w277002 ^ 8*w747348 ^ 2*d3 ^ 2*e*z ^ 11 + 16*w277002 ^ 8*w747348*w462446*d1*d3*e*eps*z ^ 6 +
    16*w277002 ^ 8*w747348*w462446*d1*d3*e*z ^ 11 - 2*w277002 ^ 8*w747348*d3*eps*w066881*z ^ 7 + 2*w277002 ^ 8*w747348*d3*w066881*z ^ 20 -
    2*w277002 ^ 8*w747348*d3*w066881*z ^ 12 - 8*w277002 ^ 8*w462446 ^ 2*d1 ^ 2*e*eps*z ^ 6 -
    8*w277002 ^ 8*w462446 ^ 2*d1 ^ 2*e*z ^ 11 + 2*w277002 ^ 8*w462446*d1*eps*w066881*z ^ 7 - 2*w277002 ^ 8*w462446*d1*w066881*z ^ 20 +
    2*w277002 ^ 8*w462446*d1*w066881*z ^ 12 - 16*w277002 ^ 7*w747348 ^ 2*d3 ^ 2*e ^ 2*z ^ 6 +
    32*w277002 ^ 7*w747348*w462446*d1*d3*e ^ 2*z ^ 6 - 8*w277002 ^ 7*w747348*d3*e*w066881*z ^ 7 -
    16*w277002 ^ 7*w462446 ^ 2*d1 ^ 2*e ^ 2*z ^ 6 + 8*w277002 ^ 7*w462446*d1*e*w066881*z ^ 7 + w277002 ^ 7*w066881 ^ 2*z ^ 16 -
    w277002 ^ 7*w066881 ^ 2*z ^ 8 + w277002*w747348 ^ 10*d3 ^ 2*z ^ 16 - w277002*w747348 ^ 10*d3 ^ 2*z ^ 8 + w277002*w747348 ^ 10*d3 ^ 2
    - 2*w277002*w747348 ^ 9*w462446*d1*d3*z ^ 16 + 2*w277002*w747348 ^ 9*w462446*d1*d3*z ^ 8 - 2*w277002*w747348 ^ 9*w462446*d1*d3 +
    w277002*w747348 ^ 8*w462446 ^ 2*d1 ^ 2*z ^ 16 - w277002*w747348 ^ 8*w462446 ^ 2*d1 ^ 2*z ^ 8 + w277002*w747348 ^ 8*w462446 ^ 2*d1 ^ 2 +
    w277002*w747348 ^ 2*w583709 ^ 8*d3 ^ 2 - w277002*w747348*w583709 ^ 8*w462446*d1*d3*z ^ 16 + w277002*w747348*w583709 ^ 8*w462446*d1*d3*z ^ 8 -
    2*w277002*w747348*w583709 ^ 8*w462446*d1*d3 + w277002*w583709 ^ 8*w462446 ^ 2*d1 ^ 2*z ^ 16 - w277002*w583709 ^ 8*w462446 ^ 2*d1 ^ 2*z ^ 8 +
    w277002*w583709 ^ 8*w462446 ^ 2*d1 ^ 2 + w747348 ^ 2*w583709 ^ 8*w462446*d0*d3*z ^ 16 - w747348 ^ 2*w583709 ^ 8*w462446*d0*d3*z ^ 8 -
    w747348*w583709 ^ 8*w462446 ^ 2*d0*d1*z ^ 16 + w747348*w583709 ^ 8*w462446 ^ 2*d0*d1*z ^ 8)) * hz +
    (-w277002*z*(w747348*d3 - w462446*d1) ^ 2) * hE

theorem w723357 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {A B : Γ}
    (hx : w x ≤ A) (hy : w y ≤ B) : w (x * y) ≤ A * B := by
  rw [map_mul]; exact mul_le_mul' hx hy

theorem w612047 {F : Type} [Field F] (w : Valuation F Γ) {z w747348 w583709 p q m0 eps e : F}
    {n T : Γ} (hz : w z = 1) (h1 : w w747348 ≤ n) (hb2 : w w583709 ≤ n) (hp : w p ≤ T * n ^ 2)
    (hq : w q ≤ T * n ^ 2) (hm : w m0 ≤ T * n ^ 3) (hε : w eps ≤ w 2) (he : w e ≤ w 2 * n)
    (h2 : w 2 ≤ 1) :
    w (
      2 * (z ^ 11 * (-(z ^ 4 * w583709 * p * m0) - w747348 * w583709 * p * q)) - z * (((w583709 * eps +
      4 * e) * p) * (2 * (-z * m0 + z ^ 5 * w583709 * p) + (w583709 * eps + 4 * e) * p))) ≤
      w 2 * T ^ 2 * n ^ 6 := by
  have w579332 : ∀ k : ℕ, w (z ^ k) = 1 := fun k => by rw [map_pow, hz, one_pow]
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2 h2
  have hr : w (w583709 * eps + 4 * e) ≤ w 2 * n := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, mul_comm (w 2)]; exact mul_le_mul' hb2 hε
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h4) he
  have hE : w ((w583709 * eps + 4 * e) * p) ≤ w 2 * T * n ^ 3 := by
    calc _ ≤ w 2 * n * (T * n ^ 2) := w723357 w hr hp
      _ = w 2 * T * n ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hM : w (-z * m0 + z ^ 5 * w583709 * p) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, Valuation.map_neg, hz, one_mul]; exact hm
    · rw [map_mul, map_mul, w579332, one_mul]
      calc _ ≤ n * (T * n ^ 2) := mul_le_mul' hb2 hp
        _ = T * n ^ 3 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hS : w (2 * (-z * m0 + z ^ 5 * w583709 * p) + (w583709 * eps + 4 * e) * p) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h2) hM
    · calc _ ≤ w 2 * T * n ^ 3 := hE
        _ ≤ T * n ^ 3 := by rw [mul_assoc]; exact mul_le_of_le_one_left' h2
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, mul_assoc (w 2)]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, w579332, one_mul]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [Valuation.map_neg, map_mul, map_mul, map_mul, w579332, one_mul]
      calc _ ≤ n * (T * n ^ 2) * (T * n ^ 3) := mul_le_mul' (mul_le_mul' hb2 hp) hm
        _ = T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul, map_mul, map_mul]
      calc _ ≤ n * n * (T * n ^ 2) * (T * n ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' h1 hb2) hp) hq
        _ = T ^ 2 * n ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  · rw [map_mul, hz, one_mul]
    calc _ ≤ w 2 * T * n ^ 3 * (T * n ^ 3) := w723357 w hE hS
      _ = w 2 * T ^ 2 * n ^ 6 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]

theorem w295105 {F : Type} [Field F] (w : Valuation F Γ)
    {z w277002 w747348 w583709 w462446 p r w066881 eps e : F} {n T : Γ} (hz : w z = 1) (h0 : w w277002 ≤ n) (h1 : w w747348 ≤ n)
    (hb2 : w w583709 ≤ n) (h3 : w w462446 ≤ n) (hp : w p ≤ T * n ^ 2) (hr : w r ≤ T * n ^ 2)
    (hm : w w066881 ≤ T * n ^ 3) (hε : w eps ≤ w 2) (he : w e ≤ w 2 * n) (h2 : w 2 ≤ 1) :
    w (
      2 * (z ^ 11 * (z ^ 4 * w277002 ^ 8 * p * w066881 - (w277002 ^ 8 - w747348 ^ 8) * w277002 * p ^ 2 -
      w583709 ^ 8 * w462446 * r * p)) - z * w277002 ^ 7 * (-((w277002 * eps + 4 * e) * p) * (2 * (-z * (w066881 +
      z ^ 4 * w277002 * p)) + -((w277002 * eps + 4 * e) * p)))) ≤
      w 2 * T ^ 2 * n ^ 13 := by
  have w579332 : ∀ k : ℕ, w (z ^ k) = 1 := fun k => by rw [map_pow, hz, one_pow]
  have w683248 : ∀ {x : F} (k : ℕ), w x ≤ n → w (x ^ k) ≤ n ^ k := fun k hx => by
    rw [map_pow]; exact pow_le_pow_left' hx k
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2 h2
  have w227885 : w (w277002 * eps + 4 * e) ≤ w 2 * n := by
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, mul_comm (w 2)]; exact mul_le_mul' h0 hε
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_left' h4) he
  have hE : w (-((w277002 * eps + 4 * e) * p)) ≤ w 2 * T * n ^ 3 := by
    rw [Valuation.map_neg]
    calc _ ≤ w 2 * n * (T * n ^ 2) := w723357 w w227885 hp
      _ = w 2 * T * n ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hM : w (2 * (-z * (w066881 + z ^ 4 * w277002 * p))) ≤ T * n ^ 3 := by
    rw [map_mul]
    refine le_trans (mul_le_of_le_one_left' h2) ?_
    rw [map_mul, Valuation.map_neg, hz, one_mul]
    refine Valuation.map_add_le _ hm ?_
    rw [map_mul, map_mul, w579332, one_mul]
    calc _ ≤ n * (T * n ^ 2) := mul_le_mul' h0 hp
      _ = T * n ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  have hS : w (2 * (-z * (w066881 + z ^ 4 * w277002 * p)) + -((w277002 * eps + 4 * e) * p)) ≤ T * n ^ 3 := by
    refine Valuation.map_add_le _ hM ?_
    calc _ ≤ w 2 * T * n ^ 3 := hE
      _ ≤ T * n ^ 3 := by rw [mul_assoc]; exact mul_le_of_le_one_left' h2
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, mul_assoc (w 2)]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, w579332, one_mul]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
    · rw [map_mul, map_mul, map_mul, w579332, one_mul]
      calc _ ≤ n ^ 8 * (T * n ^ 2) * (T * n ^ 3) := mul_le_mul' (mul_le_mul' (w683248 8 h0) hp) hm
        _ = T ^ 2 * n ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · have hbe : w (w277002 ^ 8 - w747348 ^ 8) ≤ n ^ 8 := Valuation.map_sub_le _ (w683248 8 h0) (w683248 8 h1)
      rw [map_mul, map_mul, map_pow w p]
      calc _ ≤ n ^ 8 * n * (T * n ^ 2) ^ 2 :=
            mul_le_mul' (mul_le_mul' hbe h0) (pow_le_pow_left' hp 2)
        _ = T ^ 2 * n ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
    · rw [map_mul, map_mul, map_mul]
      calc _ ≤ n ^ 8 * n * (T * n ^ 2) * (T * n ^ 2) :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (w683248 8 hb2) h3) hr) hp
        _ = T ^ 2 * n ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]
  · rw [map_mul, map_mul, hz, one_mul]
    calc _ ≤ n ^ 7 * (w 2 * T * n ^ 3 * (T * n ^ 3)) :=
          mul_le_mul' (w683248 7 h0) (w723357 w hE hS)
      _ = w 2 * T ^ 2 * n ^ 13 := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm, mul_assoc]

theorem w367529 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : v090508 2 w δ) (z : K) (hz : z ^ 8 = -1)
    (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : n746359 w b ≠ 0) :
    (w (b 0) = n746359 w b → w (w104755 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] - algebraMap K F z ^ 11 * w104755 D δ b) * n746359 w b ≤
      w 2 * max (f670928 D w b) (w874362 D w δ b) ^ 2) ∧
    (b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 → w (b 2) = n746359 w b →
      w (w409785 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] - algebraMap K F z ^ 11 * w409785 D δ b) * n746359 w b ≤
        w 2 * max (f670928 D w b) (w874362 D w δ b) ^ 2) := by
  have w714430 : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w525928 : w (algebraMap K F z) = 1 := w899511 w w714430
  have w333658 : algebraMap K F z ≠ 0 := by
    intro h; rw [h, map_zero] at w525928; exact zero_ne_one w525928
  have h2 : w 2 ≤ 1 := hw.le
  have hb : ∀ i, w (b i) ≤ n746359 w b := w936126 w b
  have hP : ∀ i j, w (v132842 D b i j) ≤ max (f670928 D w b) (w874362 D w δ b) * n746359 w b ^ 2 := fun i j =>
    le_trans (w410758 D w b hn i j) (mul_le_mul' (le_max_left _ _) le_rfl)
  have hM : ∀ k, w (m768693 D δ b k) ≤ max (f670928 D w b) (w874362 D w δ b) * n746359 w b ^ 3 := fun k =>
    le_trans (w222127 D w δ b hn k) (mul_le_mul' (le_max_right _ _) le_rfl)
  have he : ∀ i, w (δ (algebraMap K F z * b i) - algebraMap K F z * δ (b i) -
      b i * δ (algebraMap K F z)) ≤ w 2 * n746359 w b := by
    intro i
    have h := hap.mul (algebraMap K F z) (b i)
    simp only [Nat.cast_ofNat] at h
    rw [w525928, one_mul] at h
    exact le_trans h (mul_le_mul' le_rfl (hb i))
  constructor
  · intro h0
    have w055743 : b 0 ≠ 0 := by
      intro h; rw [h, map_zero] at h0; exact hn h0.symm
    have hA : w104755 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] *
        (algebraMap K F z * b 0) ^ 7 =
        (-(algebraMap K F z) * m768693 D δ b 0 + (algebraMap K F z) ^ 5 * b 2 * (b 1 * D (b 3) -
        b 3 * D (b 1)) + (b 2 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
        4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
        b 2 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1))) ^ 2 +
        b 3 * ((algebraMap K F z) * b 2) * (b 3 * D (b 1) -
        b 1 * D (b 3)) * ((algebraMap K F z) * b 2 * D (b 1) -
        b 1 * ((algebraMap K F z) * D (b 2))) := by
      simp only [w104755, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [div_mul_cancel₀ _ (pow_ne_zero 7 (mul_ne_zero w333658 w055743)), w795664]
      simp only [v132842, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, w295830]
    have hB : w104755 D δ b * b 0 ^ 7 =
        m768693 D δ b 0 ^ 2 + b 1 * b 2 * (b 1 * D (b 3) - b 3 * D (b 1)) *
          (b 2 * D (b 3) - b 3 * D (b 2)) := by
      unfold w104755 v132842; exact div_mul_cancel₀ _ (pow_ne_zero 7 w055743)
    have w759487 := w700811 (algebraMap K F z) (b 1) (b 2) (b 3) (D (b 1)) (D (b 2))
      (D (b 3)) (m768693 D δ b 0) (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5)
      (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) - b 2 * δ (algebraMap K F z)) w714430
    have hY : w104755 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] -
        algebraMap K F z ^ 11 * w104755 D δ b = (
        2 * ((algebraMap K F z) ^ 11 * (-((algebraMap K F z) ^ 4 * b 2 * v132842 D b 1 3 * m768693 D δ b 0)
        - b 1 * b 2 * v132842 D b 1 3 * v132842 D b 2 3)) -
        (algebraMap K F z) * (((b 2 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
        4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
        b 2 * δ (algebraMap K F z))) * v132842 D b 1 3) * (2 * (-(algebraMap K F z) * m768693 D δ b 0 +
        (algebraMap K F z) ^ 5 * b 2 * v132842 D b 1 3) + (b 2 * (4 * δ (algebraMap K F z) -
        algebraMap K F z ^ 5) + 4 * (δ (algebraMap K F z * b 2) - algebraMap K F z * δ (b 2) -
        b 2 * δ (algebraMap K F z))) * v132842 D b 1 3))) / b 0 ^ 7 := by
      rw [eq_div_iff (pow_ne_zero 7 w055743)]
      refine mul_left_cancel₀ (pow_ne_zero 7 w333658) ?_
      simp only [v132842]
      linear_combination hA + w759487 - algebraMap K F z ^ 18 * hB
    rw [hY]
    have w700477 := w612047 w w525928 (hb 1) (hb 2) (hP 1 3) (hP 2 3) (hM 0) hk (he 2) h2
    have e1 : w (b 0 ^ 7) = n746359 w b ^ (6 + 1) := by rw [map_pow, h0]
    simpa using w514828 w (k := 1) hn e1 w700477
  · intro hE h2b
    have hb2 : b 2 ≠ 0 := by
      intro h; rw [h, map_zero] at h2b; exact hn h2b.symm
    have hA : w409785 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] *
        (algebraMap K F z * b 2) ^ 14 =
        ((algebraMap K F z) * b 0) ^ 7 * (-(algebraMap K F z) * (m768693 D δ b 2 +
        (algebraMap K F z) ^ 4 * b 0 * (b 1 * D (b 3) - b 3 * D (b 1))) +
        -((b 0 * (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) +
        4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
        b 0 * δ (algebraMap K F z))) * (b 1 * D (b 3) - b 3 * D (b 1)))) ^ 2 + (b 3 * D (b 1) -
        b 1 * D (b 3)) * (((algebraMap K F z) * b 2) ^ 8 * b 1 * ((algebraMap K F z) * b 0 * D (b 3)
        - b 3 * ((algebraMap K F z) * D (b 0))) + (((algebraMap K F z) * b 0) ^ 8 -
        b 3 ^ 8) * ((algebraMap K F z) * b 0) * (b 3 * D (b 1) - b 1 * D (b 3))) := by
      simp only [w409785, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [div_mul_cancel₀ _ (pow_ne_zero 14 (mul_ne_zero w333658 hb2)), w379200]
      simp only [v132842, v641011, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, w295830]
    have hB : w409785 D δ b * b 2 ^ 14 =
        b 0 ^ 7 * m768693 D δ b 2 ^ 2 + (b 1 * D (b 3) - b 3 * D (b 1)) *
          (b 2 ^ 8 * b 3 * (b 0 * D (b 1) - b 1 * D (b 0)) +
            (b 0 ^ 8 - b 1 ^ 8) * b 0 * (b 1 * D (b 3) - b 3 * D (b 1))) := by
      unfold w409785 v132842 v641011; exact div_mul_cancel₀ _ (pow_ne_zero 14 hb2)
    have w759487 := w451054 (algebraMap K F z) (b 0) (b 1) (b 2) (b 3) (D (b 0)) (D (b 1))
      (D (b 3)) (m768693 D δ b 2) (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5)
      (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) - b 0 * δ (algebraMap K F z)) w714430 hE
    have hY : w409785 D δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] -
        algebraMap K F z ^ 11 * w409785 D δ b = (
        2 * ((algebraMap K F z) ^ 11 * ((algebraMap K F z) ^ 4 * b 0 ^ 8 * v132842 D b 1 3 * m768693 D δ b 2
        - (b 0 ^ 8 - b 1 ^ 8) * b 0 * v132842 D b 1 3 ^ 2 - b 2 ^ 8 * b 3 * v132842 D b 0 1 * v132842 D b 1 3))
        - (algebraMap K F z) * b 0 ^ 7 * (-((b 0 * (4 * δ (algebraMap K F z) -
        algebraMap K F z ^ 5) + 4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
        b 0 * δ (algebraMap K F z))) * v132842 D b 1 3) * (2 * (-(algebraMap K F z) * (m768693 D δ b 2 +
        (algebraMap K F z) ^ 4 * b 0 * v132842 D b 1 3)) + -((b 0 * (4 * δ (algebraMap K F z) -
        algebraMap K F z ^ 5) + 4 * (δ (algebraMap K F z * b 0) - algebraMap K F z * δ (b 0) -
        b 0 * δ (algebraMap K F z))) * v132842 D b 1 3)))) / b 2 ^ 14 := by
      rw [eq_div_iff (pow_ne_zero 14 hb2)]
      refine mul_left_cancel₀ (pow_ne_zero 14 w333658) ?_
      simp only [v132842]
      linear_combination hA + w759487 - algebraMap K F z ^ 25 * hB
    rw [hY]
    have w700477 := w295105 w w525928 (hb 0) (hb 1) (hb 2) (hb 3) (hP 1 3) (hP 0 1) (hM 2) hk
      (he 0) h2
    have e1 : w (b 2 ^ 14) = n746359 w b ^ (13 + 1) := by rw [map_pow, h2b]
    simpa using w514828 w (k := 1) hn e1 w700477

theorem w530019 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a y : Fin 4 → F) (k : Fin 4) :
    v015178 D a y k = y (k.succAbove 0) * v132842 D a (k.succAbove 1) (k.succAbove 2)
      - y (k.succAbove 1) * v132842 D a (k.succAbove 0) (k.succAbove 2)
      + y (k.succAbove 2) * v132842 D a (k.succAbove 0) (k.succAbove 1) := by
  simp only [v015178, v132842, Matrix.det_fin_three, Matrix.of_apply]
  simp
  ring

theorem w378983 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (h : x ^ 8 = -1) :
    w x = 1 := by
  have : w x ^ 8 = 1 := by rw [← map_pow, h, Valuation.map_neg, map_one]
  exact ((pow_eq_one_iff).mp this).resolve_right (by norm_num)

theorem w024025 {ι : Type} [Fintype ι] (f g : ι → Γ) (σ : Equiv.Perm ι)
    (h : ∀ i, f i = g (σ i)) : Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by rw [h i]; exact Finset.le_sup (f := g) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    have := h (σ.symm i)
    rw [Equiv.apply_symm_apply] at this
    rw [← this]
    exact Finset.le_sup (f := f) (Finset.mem_univ _)

theorem w183901 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1)
    (hap : v090508 2 w δ) (ζ : F) (hζ : w ζ = 1) (h4 : w (4 * δ ζ) ≤ 1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have e := hap.mul ζ x
  rw [show 4 * (δ (ζ * x) - ζ * δ x) = 4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) by
    ring]
  have w336380 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' hw.le hw.le
  apply Valuation.map_add_le
  · rw [map_mul, hζ, one_mul] at *
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (1 * w x) :=
          mul_le_mul' w336380 (e.trans (mul_le_mul_left hw.le _))
      _ = w x := by rw [one_mul, one_mul]
  · rw [map_mul]
    exact (mul_le_mul_right h4 _).trans (by rw [mul_one])

theorem w962788 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b c u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hu : ∀ i, w (u i) = 1) (hD : ∀ i x, D (u i * x) = u i * D x)
    (hc : ∀ i, c i = u i * b (σ i)) :
    n746359 w c = n746359 w b ∧ f670928 D w c = f670928 D w b ∧ ∀ i j, w (v132842 D c i j) = w (v132842 D b (σ i) (σ j)) := by
  have w618899 : ∀ i j, w (v132842 D c i j) = w (v132842 D b (σ i) (σ j)) := by
    intro i j
    have : v132842 D c i j = u i * u j * v132842 D b (σ i) (σ j) := by simp only [v132842, hc, hD]; ring
    rw [this, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hnA : n746359 w c = n746359 w b := by
    unfold n746359
    exact w024025 _ _ σ fun i => by rw [hc, map_mul, hu, one_mul]
  refine ⟨hnA, ?_, w618899⟩
  unfold f670928
  rw [hnA]
  congr 1
  exact w024025 _ _ (Equiv.prodCongr σ σ) fun q => w618899 q.1 q.2

theorem w907129 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b c u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) (hn : n746359 w b ≠ 0) (hu : ∀ i, w (u i) = 1)
    (hD : ∀ i x, D (u i * x) = u i * D x) (hc : ∀ i, c i = u i * b (σ i))
    (ht : ∀ i, w (4 * (δ (c i) - u i * δ (b (σ i)))) ≤ w (b (σ i)))
    (w036682 : ∀ k, ∃ (k' : Fin 4) (v : F), w v = 1 ∧
      v015178 D c (fun i => u i * δ (b (σ i))) k = v * v015178 D b (δ ∘ b) k') :
    w874362 D w δ c ≤ max (f670928 D w b) (w874362 D w δ b) := by
  obtain ⟨hnA, -, w618899⟩ := w962788 D w b c u σ hu hD hc
  have hN2 : n746359 w b ^ 2 ≠ 0 := pow_ne_zero _ hn
  have w360284 : n746359 w b ^ 3 ≠ 0 := pow_ne_zero _ hn
  have w186581 : ∀ i j, w (v132842 D c i j) ≤ f670928 D w b * n746359 w b ^ 2 := by
    intro i j
    rw [w618899, f670928, div_mul_cancel₀ _ hN2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
      (Finset.mem_univ (σ i, σ j))
  have w521748 : ∀ i, w (b i) ≤ n746359 w b := fun i =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have w705274 : ∀ k', w (m768693 D δ b k') ≤ w874362 D w δ b * n746359 w b ^ 3 := by
    intro k'
    have : w544947 D w δ b k' ≤ w874362 D w δ b := Finset.le_sup (f := w544947 D w δ b) (Finset.mem_univ k')
    calc w (m768693 D δ b k') = w544947 D w δ b k' * n746359 w b ^ 3 := by rw [w544947, div_mul_cancel₀ _ w360284]
      _ ≤ _ := mul_le_mul_left this _
  unfold w874362
  refine Finset.sup_le fun k _ => ?_
  rw [w544947, hnA]
  refine div_le_of_le_mul₀ zero_le zero_le ?_
  have hsplit : m768693 D δ c k = 4 * v015178 D c (fun i => u i * δ (b (σ i))) k +
      (4 * (δ (c (k.succAbove 0)) - u (k.succAbove 0) * δ (b (σ (k.succAbove 0))))
          * v132842 D c (k.succAbove 1) (k.succAbove 2)
        - 4 * (δ (c (k.succAbove 1)) - u (k.succAbove 1) * δ (b (σ (k.succAbove 1))))
          * v132842 D c (k.succAbove 0) (k.succAbove 2)
        + 4 * (δ (c (k.succAbove 2)) - u (k.succAbove 2) * δ (b (σ (k.succAbove 2))))
          * v132842 D c (k.succAbove 0) (k.succAbove 1)) := by
    simp only [m768693, w530019, Function.comp_apply]
    ring
  obtain ⟨k', v, w573381, hk'⟩ := w036682 k
  rw [hsplit]
  apply Valuation.map_add_le
  · rw [hk', show (4 : F) * (v * v015178 D b (δ ∘ b) k') = v * m768693 D δ b k' by rw [m768693]; ring,
      map_mul, w573381, one_mul]
    exact (w705274 k').trans (mul_le_mul_left (le_max_right _ _) _)
  · have w220495 : ∀ i j l, w (4 * (δ (c i) - u i * δ (b (σ i))) * v132842 D c j l) ≤
        max (f670928 D w b) (w874362 D w δ b) * n746359 w b ^ 3 := by
      intro i j l
      rw [map_mul]
      calc w (4 * (δ (c i) - u i * δ (b (σ i)))) * w (v132842 D c j l)
            ≤ n746359 w b * (f670928 D w b * n746359 w b ^ 2) := mul_le_mul' ((ht i).trans (w521748 _)) (w186581 j l)
        _ = f670928 D w b * n746359 w b ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (w220495 _ _ _) (w220495 _ _ _)) (w220495 _ _ _)

theorem w239007 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : v090508 2 w δ) (z : K) (hz : z ^ 8 = -1)
    (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2) (b : Fin 4 → F) (hn : n746359 w b ≠ 0) :
    f670928 D w (w002935 (algebraMap K F z) 2 b) = f670928 D w b ∧ w874362 D w δ (w002935 (algebraMap K F z) 2 b) ≤ max (f670928 D w b) (w874362 D w δ b) ∧
    f670928 D w ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] = f670928 D w b ∧ w874362 D w δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] ≤ max (f670928 D w b) (w874362 D w δ b) := by
  have w321604 : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ1 : w (algebraMap K F z) = 1 := w378983 w _ w321604
  have w339700 : ∀ x, D (algebraMap K F z * x) = algebraMap K F z * D x := by
    intro x
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have h4 : w (4 * δ (algebraMap K F z)) ≤ 1 := by
    rw [show 4 * δ (algebraMap K F z) = (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5)
      + algebraMap K F z ^ 5 by ring]
    apply Valuation.map_add_le
    · exact hk.trans hw.le
    · rw [map_pow, hζ1, one_pow]
  have w223204 := w183901 w δ hw hap _ hζ1 h4
  have hu1 : ∀ i, w (![1, algebraMap K F z, 1, algebraMap K F z] i) = 1 := by
    intro i; fin_cases i <;> simp [hζ1]
  have hu2 : ∀ i, w (![algebraMap K F z, 1, algebraMap K F z, 1] i) = 1 := by
    intro i; fin_cases i <;> simp [hζ1]
  have hD1 : ∀ i x, D (![1, algebraMap K F z, 1, algebraMap K F z] i * x) =
      ![1, algebraMap K F z, 1, algebraMap K F z] i * D x := by
    intro i x; fin_cases i <;> simp [w339700]
  have w750152 : ∀ i x, D (![algebraMap K F z, 1, algebraMap K F z, 1] i * x) =
      ![algebraMap K F z, 1, algebraMap K F z, 1] i * D x := by
    intro i x; fin_cases i <;> simp [w339700]
  have hc1 : ∀ i, w002935 (algebraMap K F z) 2 b i =
      ![1, algebraMap K F z, 1, algebraMap K F z] i * b (Equiv.swap 1 3 i) := by
    intro i; fin_cases i <;> simp [w002935, Equiv.swap_apply_of_ne_of_ne]
  have w009678 : ∀ i, ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] i =
      ![algebraMap K F z, 1, algebraMap K F z, 1] i * b (Equiv.swap 1 3 i) := by
    intro i; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
  have hsa : Fin.succAbove (1 : Fin 4) 0 = 0 ∧ Fin.succAbove (1 : Fin 4) 1 = 2 ∧
      Fin.succAbove (1 : Fin 4) 2 = 3 ∧ Fin.succAbove (2 : Fin 4) 0 = 0 ∧
      Fin.succAbove (2 : Fin 4) 1 = 1 ∧ Fin.succAbove (2 : Fin 4) 2 = 3 ∧
      Fin.succAbove (3 : Fin 4) 0 = 0 ∧ Fin.succAbove (3 : Fin 4) 1 = 1 ∧
      Fin.succAbove (3 : Fin 4) 2 = 2 := by decide
  obtain ⟨-, w972744, -⟩ := w962788 D w b _ _ _ hu1 hD1 hc1
  obtain ⟨-, w990078, -⟩ := w962788 D w b _ _ _ hu2 w750152 w009678
  refine ⟨w972744, ?_, w990078, ?_⟩
  · refine w907129 D w δ b _ _ _ hn hu1 hD1 hc1 ?_ ?_
    · intro i; rw [hc1]; fin_cases i <;> simp <;> simpa using w223204 _
    · intro k
      refine ⟨Equiv.swap 1 3 k, ?_⟩
      fin_cases k
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [w530019, v132842, w002935, w339700, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [w530019, v132842, w002935, w339700, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [w530019, v132842, w002935, w339700, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [w530019, v132842, w002935, w339700, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
  · refine w907129 D w δ b _ _ _ hn hu2 w750152 w009678 ?_ ?_
    · intro i; rw [w009678]; fin_cases i <;> simp <;> simpa using w223204 _
    · intro k
      refine ⟨Equiv.swap 1 3 k, ?_⟩
      fin_cases k
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [w530019, v132842,  w339700, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [w530019, v132842,  w339700, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z, by simp [hζ1], ?_⟩
        simp [w530019, v132842,  w339700, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring
      · refine ⟨-algebraMap K F z ^ 2, by simp [hζ1], ?_⟩
        simp [w530019, v132842,  w339700, Equiv.swap_apply_of_ne_of_ne, hsa]
        ring

theorem w114905 {α : Type} [Fintype α] (e : α ≃ α) (f : α → Γ) :
    Finset.univ.sup (fun x => f (e x)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun x _ => Finset.le_sup (f := f) (Finset.mem_univ (e x))
  · refine Finset.sup_le fun x _ => ?_
    have h := Finset.le_sup (f := fun x => f (e x)) (Finset.mem_univ (e.symm x))
    simpa using h

theorem w255360 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hb : ∀ i, b i = c (σ i)) (hm : ∀ k, w (m768693 D δ b k) = w (m768693 D δ c (σ k))) :
    n746359 w b = n746359 w c ∧ f670928 D w b = f670928 D w c ∧ w874362 D w δ b = w874362 D w δ c := by
  have hn : n746359 w b = n746359 w c := by
    unfold n746359
    simp only [hb]
    exact w114905 σ (fun i => w (c i))
  refine ⟨hn, ?_, ?_⟩
  · unfold f670928
    rw [hn]
    congr 1
    simp only [v132842, hb]
    exact w114905 (σ.prodCongr σ) (fun q => w (v132842 D c q.1 q.2))
  · unfold w874362 w544947
    simp only [hm, hn]
    exact w114905 σ (fun k => w (m768693 D δ c k) / n746359 w c ^ 3)

theorem w214419 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b c : Fin 4 → F) (k l : Fin 4)
    (h : v015178 D b (δ ∘ b) k = v015178 D c (δ ∘ c) l ∨ v015178 D b (δ ∘ b) k = -v015178 D c (δ ∘ c) l) :
    w (m768693 D δ b k) = w (m768693 D δ c l) := by
  rcases h with h | h <;> simp [m768693, h]

theorem w897647 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b c : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (hb : ∀ i, b i = c (σ i))
    (hm : ∀ k, v015178 D b (δ ∘ b) k = v015178 D c (δ ∘ c) (σ k) ∨
      v015178 D b (δ ∘ b) k = -v015178 D c (δ ∘ c) (σ k)) :
    n746359 w b = n746359 w c ∧ f670928 D w b = f670928 D w c ∧ w874362 D w δ b = w874362 D w δ c :=
  w255360 D w δ b c σ hb fun k => w214419 D w δ b c k (σ k) (hm k)

theorem w173100 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    (∀ k, n746359 w (w021641 k c) = n746359 w c ∧ f670928 D w (w021641 k c) = f670928 D w c ∧
      w874362 D w δ (w021641 k c) = w874362 D w δ c) ∧
    n746359 w (w956833 c) = n746359 w c ∧ f670928 D w (w956833 c) = f670928 D w c ∧
      w874362 D w δ (w956833 c) = w874362 D w δ c := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k
    · simp [w021641]
    · refine w897647 D w δ _ c ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
        (fun i => by fin_cases i <;> rfl) fun k => ?_
      fin_cases k <;>
        first
        | (left; simp [v015178, Matrix.det_fin_three, w021641, w023256, Fin.succAbove] <;> ring1)
        | (right; simp [v015178, Matrix.det_fin_three, w021641, w023256, Fin.succAbove] <;> ring1)
    · refine w897647 D w δ _ c ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
        (fun i => by fin_cases i <;> rfl) fun k => ?_
      fin_cases k <;>
        first
        | (left; simp [v015178, Matrix.det_fin_three, w021641, w023256, Fin.succAbove] <;> ring1)
        | (right; simp [minor, Matrix.det_fin_three, w021641, w023256, Fin.succAbove] <;> ring1)
    · refine w897647 D w δ _ c ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩
        (fun i => by fin_cases i <;> rfl) fun k => ?_
      fin_cases k <;>
        first
        | (left; simp [v015178, Matrix.det_fin_three, w021641, w023256, Fin.succAbove] <;> ring1)
        | (right; simp [v015178, Matrix.det_fin_three, w021641, w023256, Fin.succAbove] <;> ring1)
  · refine w897647 D w δ _ c ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
      (fun i => by fin_cases i <;> rfl) fun k => ?_
    fin_cases k <;>
      first
      | (left; simp [v015178, Matrix.det_fin_three, w956833, Fin.succAbove] <;> ring1)
      | (right; simp [v015178, Matrix.det_fin_three, w956833, Fin.succAbove] <;> ring1)

theorem w457995 {F : Type} (b : Fin 4 → F) : w956833 (w956833 b) = b := by
  funext i; fin_cases i <;> rfl

theorem w548835 {F : Type} [Field F] (b : Fin 4 → F)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    w956833 b 0 ^ 8 + w956833 b 3 ^ 8 =
      w956833 b 1 ^ 8 + w956833 b 2 ^ 8 := by
  simp only [w956833]; simp; linear_combination hE


theorem w309380 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1)
    (hap : v090508 2 w δ) (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hb : ∀ i, b i ≠ 0) (h3 : ∀ i j, i ≠ j → max (w (b i)) (w (b j)) = n746359 w b) :
    w107055 D w δ b 1 (w601086 D w δ b) (n746359 w b) (w 2 * max (f670928 D w b) (w874362 D w δ b) ^ 2) ∧
    w107055 D w δ (w956833 b) 1 (w601086 D w δ b) (n746359 w b) (w 2 * max (f670928 D w b) (w874362 D w δ b) ^ 2) := by
  obtain ⟨hnA, hep, hjm⟩ := (w173100 D w δ b).2
  have hn : n746359 w b ≠ 0 := by
    intro h
    have k := w936126 w b 0
    rw [h] at k
    exact hb 0 ((Valuation.zero_iff w).mp (le_antisymm k zero_le'))
  have w745764 := w548835 b hE
  have w292397 : w (b 0) = n746359 w b → w (b 2) = n746359 w b →
      w (w409785 D δ b - w104755 D δ b) * n746359 w b ≤ w 2 * max (f670928 D w b) (w874362 D w δ b) ^ 2 := by
    intro h0 h2
    rw [Valuation.map_sub_swap]
    exact w554836 hR D w δ hw hap b hE hn h0 h2
  have w933086 : w (b 0) = n746359 w b → w (b 1) = n746359 w b →
      w (w409785 D δ (w956833 b) - w104755 D δ b) * n746359 w b ≤
        w 2 * max (f670928 D w b) (w874362 D w δ b) ^ 2 := by
    intro h0 h1
    have k := w554836 hR D w δ hw hap (w956833 b) w745764 (by rwa [hnA])
      (by rw [hnA]; exact h0) (by rw [hnA]; exact h1)
    rw [hnA, hep, hjm, w965090, Valuation.map_sub_swap] at k
    exact k
  have w597768 : w (b 1) = n746359 w b → w (b 2) = n746359 w b →
      w (w409785 D δ (w956833 b) - w409785 D δ b) * n746359 w b ≤
        w 2 * max (f670928 D w b) (w874362 D w δ b) ^ 2 :=
    fun h1 h2 => w036556 hR D w δ hw hap b hE hn (hb 0) h1 h2
  have hF : ∀ x : F, w (x - x) * n746359 w b ≤ w 2 * max (f670928 D w b) (w874362 D w δ b) ^ 2 := by
    intro x; rw [sub_self, map_zero, zero_mul]; exact zero_le'
  unfold w107055 w601086
  rw [show (![b 0, b 2, b 1, b 3] : Fin 4 → F) = w956833 b from rfl, hnA,
    w965090, w457995]
  simp only [one_mul]
  by_cases h0 : w (b 0) = n746359 w b
  · rw [if_pos h0]
    exact ⟨⟨fun _ => hF _, fun h2 => w292397 h0 h2, fun h1 => w933086 h0 h1⟩,
      ⟨fun _ => hF _, fun h1 => w933086 h0 h1, fun h2 => w292397 h0 h2⟩⟩
  · rw [if_neg h0]
    by_cases h2 : w (b 2) = n746359 w b
    · rw [if_pos h2]
      exact ⟨⟨fun h => absurd h h0, fun _ => hF _, fun h1 => w597768 h1 h2⟩,
        ⟨fun h => absurd h h0, fun h1 => w597768 h1 h2, fun _ => hF _⟩⟩
    · rw [if_neg h2]
      exact ⟨⟨fun h => absurd h h0, fun h => absurd h h2, fun _ => hF _⟩,
        ⟨fun h => absurd h h0, fun _ => hF _, fun h => absurd h h2⟩⟩

theorem w905464 {F : Type} [Field F] (w : Valuation F Γ) {x y z u : F} {n c : Γ}
    (hu : w u = 1) (h1 : w (x - u * y) * n ≤ c) (h2 : w (y - z) * n ≤ c) :
    w (x - u * z) * n ≤ c := by
  have e : x - u * z = (x - u * y) - u * (z - y) := by ring
  rw [e]
  refine w327073 w h1 ?_
  rw [map_mul, hu, one_mul, Valuation.map_sub_swap]
  exact h2

theorem w556023 {F : Type} [Field F] (w : Valuation F Γ) {x y z u : F} {n c : Γ}
    (h1 : w (x - y) * n ≤ c) (h2 : w (y - u * z) * n ≤ c) : w (x - u * z) * n ≤ c := by
  have e : x - u * z = (x - y) - (u * z - y) := by ring
  rw [e]
  refine w327073 w h1 ?_
  rw [Valuation.map_sub_swap]
  exact h2

theorem w150967 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hw : w 2 < 1) (hap : v090508 2 w δ) (b c : Fin 4 → F) (u : F) (hu : w u = 1)
    (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hb : ∀ i, b i ≠ 0)
    (h3 : ∀ i j, i ≠ j → max (w (b i)) (w (b j)) = n746359 w b)
    (w131366 : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hc0 : c 0 ≠ 0) (hnc : n746359 w c = n746359 w b)
    (e0 : w (c 0) = w (b 0)) (e1 : w (c 1) = w (b 3)) (e2 : w (c 2) = w (b 2))
    (hT : max (f670928 D w c) (w874362 D w δ c) ≤ max (f670928 D w b) (w874362 D w δ b))
    (hA : w (b 0) = n746359 w b →
      w (w104755 D δ c - u * w104755 D δ b) * n746359 w b ≤ w 2 * max (f670928 D w b) (w874362 D w δ b) ^ 2)
    (hB : w (b 2) = n746359 w b →
      w (w409785 D δ c - u * w409785 D δ b) * n746359 w b ≤ w 2 * max (f670928 D w b) (w874362 D w δ b) ^ 2) :
    w107055 D w δ c u (w601086 D w δ b) (n746359 w b) (w 2 * max (f670928 D w b) (w874362 D w δ b) ^ 2) := by
  have hn : n746359 w b ≠ 0 := fun h =>
    hb 0 ((Valuation.zero_iff w).mp (le_antisymm (h ▸ w936126 w b 0) zero_le'))
  have w236722 : w 2 * max (f670928 D w c) (w874362 D w δ c) ^ 2 ≤ w 2 * max (f670928 D w b) (w874362 D w δ b) ^ 2 :=
    mul_le_mul' le_rfl (pow_le_pow_left' hT 2)
  obtain ⟨-, hsn, w671154, hsj⟩ := w173100 D w δ c
  have s0 : w956833 c 0 = c 0 := by simp [w956833]
  have s2 : w956833 c 2 = c 1 := by simp [w956833]
  have w845739 : w956833 c 0 ^ 8 + w956833 c 3 ^ 8 =
      w956833 c 1 ^ 8 + w956833 c 2 ^ 8 := by
    simp only [w956833, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination w131366
  refine ⟨fun h0 => ?_, fun h2 => ?_, fun h1 => ?_⟩
  · rw [hnc, e0] at h0
    have hF : w601086 D w δ b = w104755 D δ b := by unfold w601086; rw [if_pos h0]
    rw [hF]
    exact hA h0
  · rw [hnc, e2] at h2
    by_cases h0 : w (b 0) = n746359 w b
    · have hF : w601086 D w δ b = w104755 D δ b := by unfold w601086; rw [if_pos h0]
      rw [hF]
      refine w905464 w hu (hB h2) ?_
      rw [Valuation.map_sub_swap]
      exact w554836 hR D w δ hw hap b                  hE hn h0 h2
    · have hF : w601086 D w δ b = w409785 D δ b := by unfold w601086; rw [if_neg h0, if_pos h2]
      rw [hF]
      exact hB h2
  · rw [hnc, e1] at h1
    by_cases h0 : w (b 0) = n746359 w b
    · have hF : w601086 D w δ b = w104755 D δ b := by unfold w601086; rw [if_pos h0]
      rw [hF]
      have k := w554836 hR D w δ hw hap                (w956833 c) w845739
        (by rw [hsn, hnc]; exact hn) (by rw [s0,       hsn, hnc, e0]; exact h0)
        (by rw [s2, hsn, hnc, e1]; exact h1)
      rw [w965090, hsn, w671154, hsj, hnc]             at k
      refine w556023 w ?_ (hA h0)
      rw [Valuation.map_sub_swap]
      exact le_trans k w236722
    · have hx : ∀ i : Fin 4, i ≠ 0 → w (b i) = n746359 w b := fun i hi => by
        have h := h3 0 i (Ne.symm hi)
        rcases max_choice (w (b 0)) (w (b i)) with hm | hm
        · rw [hm] at h; exact absurd h h0
        · rw [hm] at h; exact h
      have h2 := hx 2 (by decide)
      have hF : w601086 D w δ b = w409785 D δ b := by unfold w601086; rw [if_neg h0, if_pos h2]
      rw [hF]
      have k := w036556 hR D w δ hw hap c w131366 (by rw [hnc]; exact hn) hc0
        (by rw [e1, hnc]; exact h1) (by rw [e2, hnc]; exact h2)
      rw [hnc] at k
      exact w556023 w (le_trans k w236722) (hB h2)

theorem w266724 (hR : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1)
    (hap : v090508 2 w δ) (z : K) (hz : z ^ 8 = -1) (hk : w (4 * δ (algebraMap K F z) - algebraMap K F z ^ 5) ≤ w 2)
    (b : Fin 4 → F) (hE : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hb : ∀ i, b i ≠ 0)
    (h3 : ∀ i j, i ≠ j → max (w (b i)) (w (b j)) = n746359 w b) :
    w107055 D w δ (w002935 (algebraMap K F z) 2 b) (algebraMap K F z ^ 4) (w601086 D w δ b) (n746359 w b)
      (w 2 * max (f670928 D w b) (w874362 D w δ b) ^ 2) ∧
    w107055 D w δ ![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1] (algebraMap K F z ^ 11) (w601086 D w δ b) (n746359 w b)
      (w 2 * max (f670928 D w b) (w874362 D w δ b) ^ 2) := by
  have hζ : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw1 := w899511 w hζ
  have w396909 : algebraMap K F z ≠ 0 := fun h => by rw [h, map_zero] at hw1; exact zero_ne_one hw1
  have hn : n746359 w b ≠ 0 := fun h =>
    hb 0 ((Valuation.zero_iff w).mp (le_antisymm (h ▸ w936126 w b 0) zero_le'))
  have w265392 : w (algebraMap K F z ^ 4) = 1 := by rw [map_pow, hw1, one_pow]
  have w063739 : w (algebraMap K F z ^ 11) = 1 := by rw [map_pow, hw1, one_pow]
  obtain ⟨hD1, w750152⟩ := w875350 D w δ hw hap z hz hk b hn
  obtain ⟨w400209, w238992⟩ := w367529 D w δ hw hap z hz hk b hn
  obtain ⟨w203289, w392273, w896231, w588374⟩ := w239007 D w δ hw hap z hz hk b hn
  refine ⟨w150967 hR D w δ hw hap b _ _ w265392 hE hb h3 ?_ ?_ ?_ ?_ ?_ ?_
      (by rw [w203289]; exact max_le (le_max_left _ _) w392273) hD1 (w750152 hE),
    w150967 hR D w δ hw hap b _ _ w063739 hE hb h3 ?_ ?_ ?_ ?_ ?_ ?_
      (by rw [w896231]; exact max_le (le_max_left _ _) w588374) w400209 (w238992 hE)⟩
  · simp only [w002935, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination hE + (b 1 ^ 8 - b 3 ^ 8) * hζ
  · simpa [w002935] using hb 0
  · simp [n746359, w407803, w002935, hw1, max_comm, max_left_comm]
  · simp [w002935]
  · simp [w002935, hw1]
  · simp [w002935]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination -hE + (b 0 ^ 8 - b 2 ^ 8) * hζ
  · simpa using mul_ne_zero w396909 (hb 0)
  · simp [n746359, w407803, hw1, max_comm, max_left_comm]
  · simp [hw1]
  · simp
  · simp [hw1]

theorem w702965 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hE : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (h0 : w (c 0) ≠ n746359 w c)
    (h2 : w (c 2) ≠ n746359 w c) : w (c 1) = n746359 w c := by
  by_contra h1
  have w702372 := lt_of_le_of_ne (w936126 w c 0) h0
  have l1 := lt_of_le_of_ne (w936126 w c 1) h1
  have w079641 := lt_of_le_of_ne (w936126 w c 2) h2
  have w166225 : ¬ w (c 3) < n746359 w c := fun w166225 => by
    have e : n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) :=
      w407803 (b := fun i => w (c i))
    have h : n746359 w c < n746359 w c := by
      calc n746359 w c = _ := e
        _ < n746359 w c := max_lt (max_lt w702372 l1) (max_lt w079641 w166225)
    exact lt_irrefl _ h
  have h3 := le_antisymm (w936126 w c 3) (not_lt.mp w166225)
  have hlt : w (c 3 ^ 8) < n746359 w c ^ 8 := by
    have w694113 : c 3 ^ 8 = (c 1 ^ 8 + c 2 ^ 8) - c 0 ^ 8 := by rw [← hE]; ring
    rw [w694113]
    refine Valuation.map_sub_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · rw [map_pow]; exact pow_lt_pow_left₀ l1 zero_le' (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ w079641 zero_le' (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ w702372 zero_le' (by norm_num)
  rw [map_pow, h3] at hlt
  exact lt_irrefl _ hlt

theorem w805716 {F : Type} [Field F] (w : Valuation F Γ) {u g X Y : F} {n B : Γ}
    (hu : w u = 1) (hY : w (Y - u * g) * n ≤ B) (hX : w (X - Y) * n ≤ B) :
    w (g - u⁻¹ * X) * n ≤ B := by
  have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu; exact zero_ne_one hu
  have e : g - u⁻¹ * X = u⁻¹ * ((u * g - Y) - (X - Y)) := by
    rw [show u * g - Y - (X - Y) = u * g - X by ring, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hu0, one_mul]
  rw [e, map_mul, map_inv₀, hu, inv_one, one_mul]
  exact w327073 w (by rwa [Valuation.map_sub_swap]) hX

theorem w715510 {F : Type} [Field F] (w : Valuation F Γ) (hw : w 2 ≤ 1) {s t : Γ}
    (h : s ≤ t) : w 8 * s ^ 2 ≤ w 2 * t ^ 2 :=
  mul_le_mul' (w673630 w hw) (pow_le_pow_left' h 2)

theorem w902327 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (a b c : Fin 4 → F) (u : F) (hu0 : S.w579066 u = 1) (hud : ∀ d, S.w d u = 1)
    (hE : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hc : ∀ i, c i ≠ 0)
    (w143865 : n746359 S.w579066 c = n746359 S.w579066 a) (hnd : ∀ d, n746359 (S.w d) c = n746359 (S.w d) a)
    (hT : max (f670928 D S.w579066 c) (w874362 D S.w579066 S.δ0 c) ≤ max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a))
    (hW : w107055 D S.w579066 S.δ0 c u (w601086 D S.w579066 S.δ0 b) (n746359 S.w579066 a)
      (S.w579066 2 * max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) ^ 2)) (d : S.Dir) :
    ∃ H : F, S.w d H * n746359 (S.w d) a = w743370 D (S.w d) (S.δ d) c ∧
      S.w579066 (w601086 D S.w579066 S.δ0 b - H) * n746359 S.w579066 a ≤ S.w579066 2 * max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) ^ 2 := by
  have hw : S.w579066 2 ≤ 1 := le_of_lt (by simpa using S.small)
  have hnc : n746359 S.w579066 c ≠ 0 := by
    intro h
    have h' := w936126 S.w579066 c 0
    rw [h] at h'
    exact hc 0 ((Valuation.zero_iff _).mp (le_antisymm h' zero_le'))
  obtain ⟨φ, hφ⟩ := S.compat d
  have hφ' : ∀ x : Fin 4 → F, ∀ i,
      S.w579066 (S.δ d (x i) - S.δ0 (x i) - φ * D (x i)) ≤ S.w579066 2 * S.w579066 (x i) := fun x i => by
    have h := hφ (x i)
    rwa [Nat.cast_ofNat] at h
  have w414016 := w715510 S.w579066 hw hT
  refine ⟨u⁻¹ * w601086 D (S.w d) (S.δ d) c, ?_, ?_⟩
  · rw [w417431, hnd d, map_mul, map_inv₀, hud d, inv_one, one_mul, mul_comm]
  obtain ⟨hA, hB, hC⟩ := hW
  by_cases h0 : S.w d (c 0) = n746359 (S.w d) c
  · have e : w601086 D (S.w d) (S.δ d) c = w104755 D (S.δ d) c := by unfold w601086; rw [if_pos h0]
    have m0 := w720094 S c d 0 h0
    rw [e]
    refine w805716 S.w579066 hu0 (hA m0) ?_
    have h := w029039 D S.w579066 S.δ0 (S.δ d) φ c hw hnc (hφ'        c) m0
    rw [w143865] at h
    exact le_trans h w414016
  by_cases h2 : S.w d (c 2) = n746359 (S.w d) c
  · have e : w601086 D (S.w d) (S.δ d) c = w409785 D (S.δ d) c := by
      unfold w601086; rw [if_neg h0, if_pos h2]
    have w066881 := w720094 S c d 2 h2
    rw [e]
    refine w805716 S.w579066 hu0 (hB w066881) ?_
    have h := w153805 D S.w579066 S.δ0 (S.δ d) φ c hw hnc (hφ' c) w066881
    rw [w143865] at h
    exact le_trans h w414016
  have h1 := w702965 (S.w d) c hE h0 h2
  have e : w601086 D (S.w d) (S.δ d) c = w409785 D (S.δ d) (w956833 c) := by
    unfold w601086; rw [if_neg h0, if_neg h2]; rfl
  have m1 := w720094 S c d 1 h1
  rw [e]
  refine w805716 S.w579066 hu0 (hC m1) ?_
  obtain ⟨-, w479849, w262024, w116115⟩ := w173100 D S.w579066 S.δ0 c
  have w782989 : n746359 S.w579066 (w956833 c) ≠ 0 := by rw [w479849]; exact hnc
  have w197437 : S.w579066 (w956833 c 2) = n746359 S.w579066 (w956833 c) := by rw [w479849]; exact m1
  have h := w153805 D S.w579066 S.δ0 (S.δ d) φ (w956833 c) hw w782989
    (hφ' (w956833 c)) w197437
  rw [w479849, w262024, w116115, w143865] at h
  exact le_trans h w414016

theorem w285501 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (s : Bool) (w450000 : Fin 4) :
    (∃ k, w021641 k (v157470 a ζ (0, s)) = w021641 w450000 a) ∧
    (∃ k, w021641 k (v157470 a ζ (1, s)) = w956833 (w021641 w450000 a)) ∧
    ∃ k, w021641 k (v157470 a ζ (2, s)) = w002935 ζ 2 (w021641 w450000 a) ∨
      w021641 k (v157470 a ζ (2, s)) = ![ζ * w021641 w450000 a 0, w021641 w450000 a 3, ζ * w021641 w450000 a 2, w021641 w450000 a 1] := by
  cases s <;> fin_cases w450000
  · refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, 0, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [w021641, v157470, v992182, w002935, w023256, w956833]
  · refine ⟨⟨1, ?_⟩, ⟨2, ?_⟩, 3, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [w021641, v157470, v992182, w002935, w023256, w956833]
  · refine ⟨⟨2, ?_⟩, ⟨1, ?_⟩, 2, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [w021641, v157470, v992182, w002935, w023256, w956833]
  · refine ⟨⟨3, ?_⟩, ⟨3, ?_⟩, 1, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [w021641, v157470, v992182, w002935, w023256, w956833]
  · refine ⟨⟨2, ?_⟩, ⟨2, ?_⟩, 2, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [w021641, v157470, v992182, w002935, w023256, w956833]
  · refine ⟨⟨3, ?_⟩, ⟨0, ?_⟩, 1, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [w021641, v157470, v992182, w002935, w023256, w956833]
  · refine ⟨⟨0, ?_⟩, ⟨3, ?_⟩, 0, Or.inl ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [w021641, v157470, v992182, w002935, w023256, w956833]
  · refine ⟨⟨1, ?_⟩, ⟨1, ?_⟩, 3, Or.inr ?_⟩ <;> funext i <;> fin_cases i <;>
      simp [w021641, v157470, v992182, w002935, w023256, w956833]

theorem w980169 {F : Type} (a : Fin 4 → F) (w450000 : Fin 4) :
    ∃ π : Fin 4 → Fin 4, Function.Injective π ∧ ∀ i, w021641 w450000 a i = a (π i) := by
  fin_cases w450000
  · exact ⟨![0, 1, 2, 3], by decide, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨![1, 0, 3, 2], by decide, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨![2, 3, 0, 1], by decide, fun i => by fin_cases i <;> rfl⟩
  · exact ⟨![3, 2, 1, 0], by decide, fun i => by fin_cases i <;> rfl⟩

theorem w512130 (hR : v667774) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (hs : w897359 D a)
    (h3 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (q : Fin 3 × Bool) (w450000 : Fin 4) :
    ∃ (c : Fin 4 → F) (m : ℕ), (∃ k, c = w021641 k (v157470 a (algebraMap K F z) q)) ∧
      c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8 ∧ (∀ i, c i ≠ 0) ∧
      (∀ v : Valuation F Γ, n746359 v c = n746359 v a) ∧
      max (f670928 D S.w579066 c) (w874362 D S.w579066 S.δ0 c) ≤ max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) ∧
      w107055 D S.w579066 S.δ0 c (algebraMap K F z ^ m) (w601086 D S.w579066 S.δ0 (w021641 w450000 a)) (n746359 S.w579066 a)
        (S.w579066 2 * max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) ^ 2) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w396909 : algebraMap K F z ≠ 0 := by
    intro h0; rw [h0] at hζ; norm_num at hζ
  have hw : S.w579066 2 < 1 := by simpa using S.small
  have hap : v090508 2 S.w579066 S.δ0 := S.w121116
  obtain ⟨π, hπi, hπ⟩ := w980169 a w450000
  set b := w021641 w450000 a with w860044
  have w639603 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 := by
    have := hs.eq
    fin_cases w450000 <;> simp [w860044, w021641, w023256] <;>
      first | linear_combination this | linear_combination -this
  have w055743 : ∀ i, b i ≠ 0 := fun i => by rw [hπ i]; exact hs.ne _
  have hG := w173100 D S.w579066 S.δ0 a
  obtain ⟨hnb, w758808, w246939⟩ := hG.1 w450000
  have w796630 : ∀ v : Valuation F Γ, n746359 v b = n746359 v a := fun v => w581031 v a w450000
  have w924906 : ∀ i j, i ≠ j → max (S.w579066 (b i)) (S.w579066 (b j)) = n746359 S.w579066 b := by
    intro i j hij
    rw [hπ i, hπ j, hnb]
    exact h3 _ _ (hπi.ne hij)
  have hn : n746359 S.w579066 b ≠ 0 := by
    intro h0
    have h1 : S.w579066 (b 0) ≤ n746359 S.w579066 b :=
      Finset.le_sup (f := fun i => S.w579066 (b i)) (Finset.mem_univ 0)
    rw [h0, le_zero_iff, Valuation.zero_iff] at h1
    exact w055743 0 h1
  have w789912 : max (f670928 D S.w579066 b) (w874362 D S.w579066 S.δ0 b) = max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) := by
    rw [w758808, w246939]
  obtain ⟨i, s⟩ := q
  obtain ⟨⟨w456038, w578897⟩, ⟨w475049, w053627⟩, ⟨w303567, w809222⟩⟩ := w285501 (algebraMap K F z) a s w450000
  fin_cases i
  ·
    have hH := (w309380 hR D S.w579066 S.δ0 hw hap b w639603 w055743 w924906).1
    refine ⟨b, 0, ⟨w456038, w578897.symm⟩, w639603, w055743, w796630, le_of_eq w789912, ?_⟩
    rw [pow_zero, ← hnb, ← w789912]
    exact hH
  ·
    have hH := (w309380 hR D S.w579066 S.δ0 hw hap b w639603 w055743 w924906).2
    have hG' := w173100 D S.w579066 S.δ0 b
    refine ⟨w956833 b, 0, ⟨w475049, w053627.symm⟩, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [w956833, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
      linear_combination w639603
    · intro i; fin_cases i <;> simp [w956833, w055743]
    · intro v; rw [(w173100 D v S.δ0 b).2.1, w796630]
    · rw [hG'.2.2.1, hG'.2.2.2, w789912]
    · rw [pow_zero, ← hnb, ← w789912]
      exact hH
  ·
    have hk := w683505 hR S.w579066 S.δ0 hw hap z hz
    have hI := w266724 hR D S.w579066 S.δ0 hw hap z hz hk b w639603 w055743 w924906
    have hF := w239007 D S.w579066 S.δ0 hw hap z hz hk b hn
    rcases w809222 with w809222 | w809222
    · refine ⟨w002935 (algebraMap K F z) 2 b, 4, ⟨w303567, w809222.symm⟩, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [w002935, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
        linear_combination (b 1 ^ 8 - b 3 ^ 8) * hζ + w639603
      · intro i; fin_cases i <;> simp [w002935, w055743, w396909]
      · intro v
        rw [← w796630 v]
        simp [w002935, n746359, w407803, w899511 v hζ, max_comm, max_left_comm]
      · rw [hF.1, ← w789912]; exact max_le (le_max_left _ _) hF.2.1
      · rw [← hnb, ← w789912]; exact hI.1
    · refine ⟨![algebraMap K F z * b 0, b 3, algebraMap K F z * b 2, b 1], 11, ⟨w303567, w809222.symm⟩,
        ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
        linear_combination (b 0 ^ 8 - b 2 ^ 8) * hζ - w639603
      · intro i; fin_cases i <;> simp [w055743, w396909]
      · intro v
        rw [← w796630 v]
        simp [n746359, w407803, w899511 v hζ, max_comm, max_left_comm]
      · rw [hF.2.2.1, ← w789912]; exact max_le (le_max_left _ _) hF.2.2.2
      · rw [← hnb, ← w789912]; exact hI.2

theorem w156213 (hR : v667774) (hC : Choice) (hT : v108580) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : w897359 D a) (hB : v475981 S a (algebraMap K F z) X)
    (w619423 : S.w579066 2 * X < v676901 D S.w579066 S.δ0 a (algebraMap K F z))
    (hmax : ∀ d, v676901 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ v676901 D S.w579066 S.δ0 a (algebraMap K F z))
    (hno : ¬ ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q))
    (w337259 : ¬ ∃ q, e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1)
    (w841737 : v676901 D S.w579066 S.δ0 a (algebraMap K F z) = w130820 D S.w579066 S.δ0 a) :
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.w579066 g * n746359 S.w579066 a ^ k = v676901 D S.w579066 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤ max (v676901 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.w579066 2 * X) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h3 := w364270 S.w579066 a hs.ne z hz w337259
  obtain ⟨w450000, w532320⟩ := w939787 D S.w579066 S.δ0 a
  have hg0 : S.w579066 (w601086 D S.w579066 S.δ0 (w021641 w450000 a)) * n746359 S.w579066 a = v676901 D S.w579066 S.δ0 a (algebraMap K F z) := by
    rw [w841737, w532320, w417431, w581031, mul_comm]
  refine ⟨w601086 D S.w579066 S.δ0 (w021641 w450000 a), 1, one_pos, by rw [pow_one]; exact hg0, ?_⟩
  have w018205 := w610831 S a _ X hB hno w337259
  refine w105734 S a (fun d => max (v676901 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.w579066 2 * X)) _ 1 ?_
  intro d
  obtain ⟨q, hq⟩ := w826828 hC hT K F D S a z hz hs hno w337259 d
  obtain ⟨c, m, ⟨k, rfl⟩, hE, hc, w867565, hT', hW⟩ := w512130 hR K F D S a z hz hs h3 q w450000
  have hu : ∀ v : Valuation F Γ, v (algebraMap K F z ^ m) = 1 := fun v => by
    rw [map_pow, w899511 v hζ, one_pow]
  obtain ⟨H, w119855, w775326⟩ := w902327 S a (w021641 w450000 a) _ _ (hu _) (fun _ => hu _) hE hc (w867565 _)
    (fun _ => w867565 _) hT' hW d
  refine ⟨H, ?_, ?_⟩
  · rw [pow_one, w119855, hq]
    refine le_trans ?_ (le_max_left _ _)
    unfold w130820
    exact Finset.le_sup (f := fun k => w743370 D (S.w d) (S.δ d) (w021641 k (v157470 a (algebraMap K F z) q)))
      (Finset.mem_univ k)
  · have h1 : S.w579066 (w601086 D S.w579066 S.δ0 (w021641 w450000 a) - H) * n746359 S.w579066 a <
        S.w579066 (w601086 D S.w579066 S.δ0 (w021641 w450000 a)) * n746359 S.w579066 a :=
      calc _ ≤ _ := w775326
        _ ≤ S.w579066 2 * X := mul_le_mul' le_rfl w018205
        _ < _ := by rw [hg0]; exact w619423
    exact lt_of_mul_lt_mul_right' h1

theorem v489398 : v667774 → Choice → v108580 → ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ),
    z ^ 8 = -1 → w897359 D a → v475981 S a (algebraMap K F z) X →
    S.w579066 2 * X < v676901 D S.w579066 S.δ0 a (algebraMap K F z) →
    (∀ d, v676901 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ v676901 D S.w579066 S.δ0 a (algebraMap K F z)) →
    ∃ (g : F) (k : ℕ), 0 < k ∧ S.w579066 g * n746359 S.w579066 a ^ k = v676901 D S.w579066 S.δ0 a (algebraMap K F z) ∧
      ∀ d, S.w d g * n746359 (S.w d) a ^ k ≤ max (v676901 D (S.w d) (S.δ d) a (algebraMap K F z)) (S.w579066 2 * X) := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz hs hB w619423 hmax
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  by_cases w221876 : ∃ q, w022940 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q)
  · obtain ⟨q, hq⟩ := w221876
    have w841737 := ((hC K F D S.w579066 S.δ0 a _ S.small S.w121116 hζ hs q).2 hq).2.1
    by_cases w845670 : w211410 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) q) ≤
      (S.w579066 2 * (e721402 S.w579066 (v157470 a (algebraMap K F z) q) * f670928 D S.w579066 (v157470 a (algebraMap K F z) q)) ^ 2) ^ 2
    · rw [w359541, if_pos w845670] at w841737
      exact w926954 hR hC hT K F D S a z X hz hs hB w619423 hmax q hq w845670 w841737
    · rw [w359541, if_neg w845670] at w841737
      exact w123450 hR hC hT K F D S a z X hz hs hB w619423 hmax q hq w845670 w841737
  · by_cases h2 : ∃ q, e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1
    · have w841737 : v676901 D S.w579066 S.δ0 a (algebraMap K F z) = w130820 D S.w579066 S.δ0 (v157470 a (algebraMap K F z) h2.choose) := by
        rw [v676901, dif_neg w221876, dif_pos h2]
      exact w946894 hR hC hT K F D S a z X hz hs hB w619423 hmax w221876 h2.choose h2.choose_spec w841737
    · have w841737 : v676901 D S.w579066 S.δ0 a (algebraMap K F z) = w130820 D S.w579066 S.δ0 a := by
        rw [v676901, dif_neg w221876, dif_neg h2]
      exact w156213 hR hC hT K F D S a z X hz hs hB w619423 hmax w221876 h2 w841737

end w151927

theorem w151927 : v930451 w801904 := by
  intro hR hC hT K F _ _ _ _ _ D S a z X hz hs hB w619423 hmax
  obtain ⟨g, k, hk, hg, hd⟩ := w151927.v489398 hR hC hT K F D S a z X hz hs hB w619423 hmax
  have w088828 : w875373 (S.w579066 2 * X) = 0 := by
    have h2 : w875373 (S.w579066 2) = 0 := S.w342915 2
    have hX : w875373 X = 0 := hB.2.1
    by_cases h : S.w579066 2 = 0
    · simp [h, w875373]
    · have hm : S.w579066 2 * X ≠ 0 := mul_ne_zero h hB.1
      unfold w875373 at h2 hX ⊢
      rw [dif_neg h] at h2
      rw [dif_neg hB.1] at hX
      rw [dif_neg hm]
      have : WithZero.unzero hm = WithZero.unzero h * WithZero.unzero hB.1 := by
        apply WithZero.coe_injective; simp
      rw [this, toAdd_mul]
      simp only [ofLex_add, Prod.snd_add, neg_add] at *
      omega
  rw [← hg] at w619423 hmax ⊢
  exact w151927.w146522 S a hs.ne _ _ g k hk w088828 w619423 hmax hd

end w439130.w376741
