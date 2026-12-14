import P.M60413

noncomputable section

namespace w439130.w559789

open w439130.w469703 w439130.w057554 Polynomial Equiv
open Classical

namespace w187349

theorem v171196 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ w553964 a < w553964 b ∨ (w553964 a = w553964 b ∧ w875373 b ≤ w875373 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_le_coe]
  rw [← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  (u : Fin 4 → F) (S : v895175 2 K F D)

theorem w033940 (g : F) (h : ∀ d, v739766 u S d ≤ w875373 (S.w d g)) : Sub u S :=
  ⟨fun d => w875373 (S.w d g), S.fin g, h, (S.sum g).le⟩

theorem w899637 (d : S.Dir) {a b : F} (h : S.w579066 a < S.w579066 b) : S.w d a < S.w d b := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp at h
  by_cases ha : a = 0
  · subst ha
    simpa [pos_iff_ne_zero] using hb
  have ha0 : S.w579066 a ≠ 0 := by simpa using ha
  have w055743 : S.w579066 b ≠ 0 := by simpa using hb
  have hlg : w553964 (S.w579066 a) < w553964 (S.w579066 b) := by
    have := (v171196 w055743 ha0).not.mp (not_le.mpr h)
    rw [S.w342915, S.w342915] at this
    simp only [le_refl, and_true, not_or, not_lt] at this
    exact lt_of_le_of_ne this.1 fun e => this.2 e.symm
  rw [← S.size d, ← S.size d] at hlg
  refine lt_of_not_ge fun hle => ?_
  rcases (v171196 (by simpa using hb) (by simpa using ha)).mp hle with h1 | ⟨h1, _⟩
  · exact absurd h1 (not_lt.mpr hlg.le)
  · exact absurd h1 hlg.ne'

theorem w161788 (d : S.Dir) (g : F) (hg : g ≠ 0)
    (hR : w492462 D (S.w d) (S.δ d) u ≠ 0) (hlg : w553964 (S.w d g) = w553964 (w492462 D (S.w d) (S.δ d) u))
    (hle : S.w d g ≤ w492462 D (S.w d) (S.δ d) u) : v739766 u S d ≤ w875373 (S.w d g) := by
  rcases (v171196 (by simpa using hg) hR).mp hle with h | ⟨_, h⟩
  · exact absurd hlg h.ne
  · exact h

theorem w280035 (d : S.Dir) : S.w d 2 < 1 := by
  have := w899637 S d (a := 2) (b := 1) (by simpa using S.small)
  simpa using this

theorem w122812 (hR : ∀ d, w492462 D (S.w d) (S.δ d) u ≠ 0)
    (hC : ∀ d, w553964 (w492462 D (S.w d) (S.δ d) u) = w553964 (w492462 D S.w579066 S.δ0 u))
    (g : F) (hg : g ≠ 0) (hg0 : w553964 (S.w579066 g) = w553964 (w492462 D S.w579066 S.δ0 u))
    (hle : ∀ d, S.w d g ≤ w492462 D (S.w d) (S.δ d) u) : Sub u S :=
  w033940 u S g fun d => w161788 u S d g hg (hR d) (by rw [S.size, hg0, hC]) (hle d)

end

theorem w802239 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (g : F) (h : ∀ d, 0 ≤ w875373 (S.w d g)) (d : S.Dir) : w875373 (S.w d g) = 0 := by
  have hs := S.sum g
  have hf : (Function.support fun d => w875373 (S.w d g)).Finite := S.fin g
  rw [finsum_eq_sum _ hf] at hs
  by_contra w713276
  have hd : d ∈ hf.toFinset := by simpa using w713276
  have h1 := Finset.single_le_sum (fun i _ => h i) hd
  have hpos : 0 < w875373 (S.w d g) := lt_of_le_of_ne (h d) (Ne.symm w713276)
  omega

def V {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (η : F) : Γ :=
  w η ^ 98 * (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 28 *
    max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) ^ 14

def w334975 {F : Type} [Field F] (u : Fin 4 → F) (η : F) (m : Fin 4) : F :=
  η ^ 98 * ((u 0 + u 1) * (u 0 + u 2) * (u 0 + u 3)) ^ 28 * (u 0 + u m) ^ 14

def v088177 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (η : F) : Prop :=
  (∀ k : Fin 4, k ≠ 0 → w (u 0 + u k) = n746359 w u) ∧
  (∀ k l : Fin 4, k ≠ l → w (u k) = n746359 w u → w (u l) = n746359 w u →
    w (v407895 D (u k / u l) - η * (u k + u l)) < w (η * (u k + u l))) ∧
  (∀ k l : Fin 4, k ≠ l → (w (u k) < n746359 w u ∨ w (u l) < n746359 w u) → pp D w u k l < f670928 D w u)

def v721114 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (q : S.Dir → F → F) (u : Fin 4 → F) (η : F) : Prop :=
  (∀ k, S.w579066 (u k) = n746359 S.w579066 u) → ∀ (σ : Perm (Fin 4)) (d : S.Dir),
    S.w579066 (v674267 D (S.δ d) (q d) (u ∘ σ)) < S.w579066 (η * u 0) ^ 2

theorem w011131 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : v090508 2 w δ) : w (δ 1) ≤ w 2 := by
  have := hA.mul 1 1
  simp only [mul_one, one_mul, map_one] at this
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at this

theorem w221473 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : v090508 2 w δ) : δ 0 = 0 := by
  have := hA.mul 0 0
  simp only [mul_zero, zero_mul, map_zero, sub_zero, le_zero_iff] at this
  exact (Valuation.zero_iff w).mp this

theorem w046819 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : v090508 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hA.add 1 (-1)
  simp only [add_neg_cancel, w221473 hA, Valuation.map_neg, map_one, max_self,
    mul_one] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans
    (max_le (by rwa [Valuation.map_neg]) (w011131 hA))

theorem w008712 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w403562 D δ g h = (δ g / g * v407895 D h - δ h / h * v407895 D g) / 2 := by
  unfold w403562 symbol v407895
  field_simp

theorem w079390 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : v407895 D (-g) = v407895 D g := by
  unfold v407895
  rw [map_neg, neg_div_neg_eq]

theorem w752262 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : v407895 D (g / h) = v407895 D g - v407895 D h := by
  unfold v407895
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem w690046 {F : Type} [Field F] {w : Valuation F Γ} (w739633 : w 2 ≠ 0) {e x : F}
    (he : w e ≤ w 2) : w (e / 2 * x) ≤ w x := by
  rw [map_mul, map_div₀]
  exact mul_le_of_le_one_left zero_le ((div_le_one₀ (zero_lt_iff.mpr w739633)).mpr he)

theorem w689922 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : v090508 2 w δ) {A : F} (w671926 : A ≠ 0) : w (δ (-A) / (-A) - δ A / A) ≤ w 2 := by
  have h := hA.mul (-1) A
  simp only [neg_one_mul, Valuation.map_neg, map_one, one_mul] at h
  have e : δ (-A) / (-A) - δ A / A =
      -((δ (-A) - -1 * δ A - A * δ (-1)) + A * δ (-1)) / A := by
    field_simp
    ring
  have hA' : w A ≠ 0 := (Valuation.ne_zero_iff w).mpr w671926
  rw [e, map_div₀, Valuation.map_neg, div_le_iff₀ (zero_lt_iff.mpr hA')]
  refine (Valuation.map_add _ _ _).trans (max_le (by simpa [mul_comm] using h) ?_)
  rw [map_mul, mul_comm (w 2)]
  exact mul_le_mul_of_nonneg_left (w046819 hA) zero_le

theorem w781557 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : v090508 2 w δ) {A B : F} (w671926 : A ≠ 0) (hB0 : B ≠ 0) :
    w (δ (B / A) / (B / A) - (δ B / B - δ A / A)) ≤ w 2 := by
  have h := hA.mul (B / A) A
  rw [div_mul_cancel₀ B w671926, map_div₀, div_mul_cancel₀ _ ((Valuation.ne_zero_iff w).mpr w671926)] at h
  have e : δ (B / A) / (B / A) - (δ B / B - δ A / A) =
      -(δ B - B / A * δ A - A * δ (B / A)) / B := by
    field_simp
    ring
  have hB' : w B ≠ 0 := (Valuation.ne_zero_iff w).mpr hB0
  rw [e, map_div₀, Valuation.map_neg, div_le_iff₀ (zero_lt_iff.mpr hB')]
  exact h

theorem w674579 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : v090508 2 w δ) {A : F} (w671926 : A ≠ 0) : w (δ (1 / A) / (1 / A) + δ A / A) ≤ w 2 := by
  have h := hA.mul (1 / A) A
  rw [div_mul_cancel₀ 1 w671926, map_div₀, map_one,
    div_mul_cancel₀ _ ((Valuation.ne_zero_iff w).mpr w671926), mul_one] at h
  have e : δ (1 / A) / (1 / A) + δ A / A = δ 1 - (δ 1 - 1 / A * δ A - A * δ (1 / A)) := by
    field_simp
    ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans (max_le (w011131 hA) h)


theorem w746550 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : v090508 2 w δ) (w739633 : w 2 ≠ 0)
    {A B : F} (w671926 : A ≠ 0) (hB0 : B ≠ 0) :
    w (w403562 D δ (-A) (-B) - w403562 D δ A B) ≤ max (w (v407895 D A)) (w (v407895 D B)) := by
  have e : w403562 D δ (-A) (-B) - w403562 D δ A B =
      (δ (-A) / (-A) - δ A / A) / 2 * v407895 D B - (δ (-B) / (-B) - δ B / B) / 2 * v407895 D A := by
    rw [w008712 D δ (neg_ne_zero.mpr w671926) (neg_ne_zero.mpr hB0),
      w008712 D δ w671926 hB0,
      w079390, w079390]
    ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · exact (w690046 w739633 (w689922 hA w671926)).trans (le_max_right _ _)
  · exact (w690046 w739633 (w689922 hA hB0)).trans (le_max_left _ _)

theorem w680209 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : w403562 D δ h g = -w403562 D δ g h := by
  unfold w403562 symbol
  rw [mul_comm h g]
  ring

theorem w941026 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : v090508 2 w δ) (w739633 : w 2 ≠ 0)
    {A B : F} (w671926 : A ≠ 0) (hB0 : B ≠ 0) :
    w (w403562 D δ (B / A) (1 / A) - w403562 D δ A B) ≤ max (w (v407895 D A)) (w (v407895 D B)) := by
  have hBA : B / A ≠ 0 := div_ne_zero hB0 w671926
  have w576147 : 1 / A ≠ 0 := one_div_ne_zero w671926
  have e : w403562 D δ (B / A) (1 / A) - w403562 D δ A B =
      -((δ (B / A) / (B / A) - (δ B / B - δ A / A)) / 2 * v407895 D A)
        - (δ (1 / A) / (1 / A) + δ A / A) / 2 * v407895 D B
        + (δ (1 / A) / (1 / A) + δ A / A) / 2 * v407895 D A := by
    rw [w008712 D δ hBA w576147, w008712 D δ w671926 hB0,
      w752262 D hB0 w671926, w752262 D one_ne_zero w671926]
    have : v407895 D 1 = 0 := by simp [v407895]
    rw [this]
    ring
  rw [e]
  have t1 := w690046 (x := v407895 D A) w739633 (w781557 hA w671926 hB0)
  have t2 := w690046 (x := v407895 D B) w739633 (w674579 hA w671926)
  have w823203 := w690046 (x := v407895 D A) w739633 (w674579 hA w671926)
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
    (max_le ?_ ?_)) ?_)
  · rw [Valuation.map_neg]
    exact t1.trans (le_max_left _ _)
  · exact t2.trans (le_max_right _ _)
  · exact w823203.trans (le_max_left _ _)

theorem w421708 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : v090508 2 w δ) (w739633 : w 2 ≠ 0)
    {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (w403562 D δ (b / a) (c / a) - w403562 D δ (a / c) (b / c)) ≤
      max (w (v407895 D (a / c))) (w (v407895 D (b / c))) := by
  have h := w941026 D hA w739633 (div_ne_zero ha hc) (div_ne_zero hb hc)
  have e1 : b / c / (a / c) = b / a := by field_simp
  have e2 : 1 / (a / c) = c / a := by field_simp
  rwa [e1, e2] at h

theorem w460946 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ q : F → F} (hA : v090508 2 w δ)
    (hF : w702175 w δ q) (w739633 : w 2 ≠ 0) {A B : F} (w671926 : A ≠ 0) (hB0 : B ≠ 0)
    (w122650 : w (v407895 D A) < w (w403562 D δ A B)) (w807075 : w (v407895 D B) < w (w403562 D δ A B)) :
    w (v489398 D δ q (-A) (-B)) = w (w403562 D δ A B) ^ 2 := by
  have hj : w (w403562 D δ (-A) (-B)) = w (w403562 D δ A B) := by
    have h := w746550 D hA w739633 w671926 hB0
    have hlt : w (w403562 D δ (-A) (-B) - w403562 D δ A B) < w (w403562 D δ A B) := h.trans_lt (max_lt w122650 w807075)
    have : w403562 D δ (-A) (-B) = w403562 D δ A B + (w403562 D δ (-A) (-B) - w403562 D δ A B) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ hlt]
  have hq : ∀ g : F, g ≠ 0 → w (q g / g ^ 2) ≤ 1 := by
    intro g hg
    rw [map_div₀, map_pow]
    exact (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 2 ((Valuation.ne_zero_iff w).mpr hg)))).mpr
      (hF.bound g)
  have w367541 : ∀ x : F, w x < w (w403562 D δ A B) → w x ^ 2 < w (w403562 D δ A B) ^ 2 := fun x hx =>
    pow_lt_pow_left₀ hx zero_le two_ne_zero
  unfold v489398
  rw [w079390, w079390, add_assoc, add_assoc,
    Valuation.map_add_eq_of_lt_left, map_pow, hj]
  rw [map_pow, hj]
  refine Valuation.map_add_lt _ ?_ (Valuation.map_add_lt _ ?_ ?_)
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left zero_le (hq _ (neg_ne_zero.mpr w671926))).trans_lt (w367541 _ w807075)
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left zero_le (hq _ (neg_ne_zero.mpr hB0))).trans_lt (w367541 _ w122650)
  · rw [map_mul, sq]
    exact mul_lt_mul'' w122650 w807075 zero_le zero_le

theorem w136269 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (g h : F) : w (w403562 D δ h g) = w (w403562 D δ g h) := by
  rw [w680209, Valuation.map_neg]

theorem w155018 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : v090508 2 w δ) (w739633 : w 2 ≠ 0)
    {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (w459547 : w (v407895 D (a / c)) < w (w403562 D δ (a / c) (b / c)))
    (w994911 : w (v407895 D (b / c)) < w (w403562 D δ (a / c) (b / c))) :
    w (w403562 D δ (b / a) (c / a)) = w (w403562 D δ (a / c) (b / c)) := by
  have hlt := (w421708 D hA w739633 ha hb hc).trans_lt (max_lt w459547 w994911)
  have : w403562 D δ (b / a) (c / a) =
      w403562 D δ (a / c) (b / c) + (w403562 D δ (b / a) (c / a) - w403562 D δ (a / c) (b / c)) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left _ hlt]

theorem w458085 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hA : v090508 2 w δ) (w739633 : w 2 ≠ 0)
    {u : Fin 4 → F} (w713276 : ∀ i, u i ≠ 0) {x y z : Fin 4} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hom : ∀ i j, i ≠ j → w (v407895 D (u i / u j)) < w (w403562 D δ (u x / u z) (u y / u z)))
    {x' y' z' : Fin 4} (hx' : x' = x ∨ x' = y ∨ x' = z) (hy' : y' = x ∨ y' = y ∨ y' = z)
    (hz' : z' = x ∨ z' = y ∨ z' = z) (h1 : x' ≠ y') (h2 : x' ≠ z') (h3 : y' ≠ z') :
    w (w403562 D δ (u x' / u z') (u y' / u z')) = w (w403562 D δ (u x / u z) (u y / u z)) := by
  have c1 : w (w403562 D δ (u y / u x) (u z / u x)) = w (w403562 D δ (u x / u z) (u y / u z)) :=
    w155018 D hA w739633 (w713276 x) (w713276 y) (w713276 z) (hom x z hxz) (hom y z hyz)
  have c2 : w (w403562 D δ (u z / u y) (u x / u y)) = w (w403562 D δ (u x / u z) (u y / u z)) :=
    (w155018 D hA w739633 (w713276 y) (w713276 z) (w713276 x) (by rw [c1]; exact hom y x hxy.symm)
      (by rw [c1]; exact hom z x hxz.symm)).trans c1
  have s0 : w (w403562 D δ (u y / u z) (u x / u z)) = w (w403562 D δ (u x / u z) (u y / u z)) :=
    w136269 D w δ _ _
  have s1 : w (w403562 D δ (u x / u y) (u z / u y)) = w (w403562 D δ (u x / u z) (u y / u z)) :=
    (w136269 D w δ _ _).trans c2
  have s2 : w (w403562 D δ (u z / u x) (u y / u x)) = w (w403562 D δ (u x / u z) (u y / u z)) :=
    (w136269 D w δ _ _).trans c1
  rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl <;>
    rcases hz' with rfl | rfl | rfl <;>
    first | rfl | exact s0 | exact c1 | exact c2 | exact s1 | exact s2 | contradiction

theorem w810784 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (w713276 : ∀ i, u i ≠ 0) (G : F)
    (h : f670928 D w u < w ((∏ i, u i) * G ^ 7) / n746359 w u ^ 4) :
    ∀ i j, i ≠ j → w (v407895 D (u i / u j)) < w G := by
  intro i j hij
  by_contra hle
  rw [not_lt] at hle
  have hn : 0 < n746359 w u := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (w713276 i)))
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i))
  have hpp : pp D w u i j ≤ f670928 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hP : w (∏ i, u i) ≤ w (u i) * w (u j) * n746359 w u ^ 2 := by
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    have := Finset.prod_le_pow_card ((Finset.univ.erase i).erase j) (fun i => w (u i)) (n746359 w u)
      (fun x _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ x))
    rwa [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at this
  have h1 : w ((∏ i, u i) * G ^ 7) / n746359 w u ^ 4 ≤
      w (u i) * w (u j) * n746359 w u ^ 2 * w (v407895 D (u i / u j)) ^ 7 / n746359 w u ^ 4 := by
    rw [map_mul, map_pow, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul' hP (pow_le_pow_left₀ zero_le hle 7)) zero_le
  have h2 : w (u i) * w (u j) * n746359 w u ^ 2 * w (v407895 D (u i / u j)) ^ 7 / n746359 w u ^ 4 =
      pp D w u i j := by
    have := hn.ne'
    unfold pp
    rw [map_mul, map_mul, map_pow]
    field_simp
  exact absurd (hpp.trans_lt (h.trans_le (h1.trans h2.le))) (lt_irrefl _)

theorem w289055 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    {f : Fin 4 → Fin 4} (hf : Function.Bijective f) : n746359 w (u ∘ f) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (f i))
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨i', rfl⟩ := hf.2 i
    exact Finset.le_sup (f := fun i => w ((u ∘ f) i)) (Finset.mem_univ i')

theorem w110595 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w897359 D u) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) : w897359 D (u ∘ f) where
  eq := by
    rw [← hu.eq]
    exact hf.sum_comp u
  ne := fun i => hu.ne (f i)
  off := fun i j hij => hu.off (f i) (f j) (hf.1.ne hij)
  w727026 := by
    obtain ⟨i, j, h⟩ := hu.w727026
    obtain ⟨i', rfl⟩ := hf.2 i
    obtain ⟨j', rfl⟩ := hf.2 j
    exact ⟨i', j', h⟩

theorem w427418 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) (a b : Fin 4) : pp D w (u ∘ f) a b = pp D w u (f a) (f b) := by
  unfold pp
  rw [w289055 w u hf]
  rfl

theorem w207317 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (w713276 : ∀ i, u i ≠ 0)
    (a b : Fin 4) : pp D w u a b = pp D w u b a := by
  unfold pp
  have e : v407895 D (u b / u a) = -v407895 D (u a / u b) := by
    rw [w752262 D (w713276 b) (w713276 a), w752262 D (w713276 a) (w713276 b)]
    ring
  rw [e, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u b)]

theorem w841393 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) : f670928 D w (u ∘ f) = f670928 D w u := by
  unfold f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w427418 D w u hf]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (f c.1, f c.2))
  · refine Finset.sup_le fun c _ => ?_
    obtain ⟨a, ha⟩ := hf.2 c.1
    obtain ⟨b, hb⟩ := hf.2 c.2
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ f) c.1 c.2)
      (Finset.mem_univ (a, b))
    refine le_trans (le_of_eq ?_) this
    show pp D w u c.1 c.2 = pp D w (u ∘ f) a b
    rw [w427418 D w u hf, ha, hb]

theorem w498841 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {f : Fin 4 → Fin 4}
    (hf : Function.Bijective f) :
    o153732 D w (u ∘ f) = max (pp D w u (f 0) (f 1)) (pp D w u (f 2) (f 3)) := by
  unfold o153732
  rw [w427418 D w u hf, w427418 D w u hf]

theorem w052914 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧ ((c = 2 ∧ d = 3) ∨ (c = 3 ∧ d = 2))) ∨
    (((a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) ∧ ((c = 0 ∧ d = 1) ∨ (c = 1 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) ∧ ((c = 1 ∧ d = 3) ∨ (c = 3 ∧ d = 1))) ∨
    (((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) ∧ ((c = 0 ∧ d = 2) ∨ (c = 2 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0)) ∧ ((c = 1 ∧ d = 2) ∨ (c = 2 ∧ d = 1))) ∨
    (((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) ∧ ((c = 0 ∧ d = 3) ∨ (c = 3 ∧ d = 0))) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

theorem w024964 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {u : Fin 4 → F} (w713276 : ∀ i, u i ≠ 0)
    (w512847 : ¬ w381277 D w u) (π : Perm (Fin 4)) : ¬ o153732 D w (u ∘ π) < f670928 D w u := by
  intro hlt
  have inj := π.injective
  have hj := w052914 (π 0) (π 1) (π 2) (π 3)
    (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide)) (inj.ne (by decide))
  rw [w498841 D w u π.bijective] at hlt
  have w855738 : ∀ a b x y : Fin 4, ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) →
      pp D w u a b = pp D w u x y := by
    rintro a b x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact w207317 D w w713276 _ _
  have t0 : o153732 D w (w694462 0 u) = max (pp D w u 0 1) (pp D w u 2 3) := by
    rw [show w694462 0 u = u ∘ swap (1 : Fin 4) 1 from rfl,
      w498841 D w u (swap (1 : Fin 4) 1).bijective]
    simp
  have t1 : o153732 D w (w694462 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
    rw [show w694462 1 u = u ∘ swap (1 : Fin 4) 2 from rfl,
      w498841 D w u (swap (1 : Fin 4) 2).bijective]
    simp [Equiv.swap_apply_of_ne_of_ne]
  have t2 : o153732 D w (w694462 2 u) = max (pp D w u 0 3) (pp D w u 1 2) := by
    rw [show w694462 2 u = u ∘ swap (1 : Fin 4) 3 from rfl,
      w498841 D w u (swap (1 : Fin 4) 3).bijective]
    simp [Equiv.swap_apply_of_ne_of_ne, w207317 D w w713276 2 1]
  apply w512847
  rcases hj with ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ | ⟨hab, hcd⟩ <;>
    rw [w855738 _ _ _ _ hab, w855738 _ _ _ _ hcd] at hlt
  · exact ⟨0, by rw [t0]; exact hlt⟩
  · exact ⟨0, by rw [t0, max_comm]; exact hlt⟩
  · exact ⟨1, by rw [t1]; exact hlt⟩
  · exact ⟨1, by rw [t1, max_comm]; exact hlt⟩
  · exact ⟨2, by rw [t2]; exact hlt⟩
  · exact ⟨2, by rw [t2, max_comm]; exact hlt⟩

theorem w538231 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} (hu : w897359 D u) (w : Valuation F Γ) (l : Fin 4)
    (hl : w (u l) = n746359 w u) : ∃ m, m ≠ l ∧ w (u m) = n746359 w u := by
  by_contra h
  push Not at h
  have hlt : ∀ m ∈ Finset.univ.erase l, w (u m) < n746359 w u := by
    intro m hm
    exact lt_of_le_of_ne (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ m))
      (h m (Finset.ne_of_mem_erase hm))
  have e : u l = -∑ i ∈ Finset.univ.erase l, u i := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ l)]
    exact hu.eq
  have h0 : n746359 w u ≠ 0 := by
    rw [← hl]
    exact (Valuation.ne_zero_iff w).mpr (hu.ne l)
  have := Valuation.map_sum_lt w h0 hlt
  rw [← Valuation.map_neg, ← e, hl] at this
  exact lt_irrefl _ this

theorem w640558 : ∀ k l m : Fin 4, ∃ x, x ≠ k ∧ x ≠ l ∧ x ≠ m := by
  decide

theorem w360760 (σ : Perm (Fin 4)) (y : Fin 4) (hy : y ≠ σ 0) :
    y = σ 1 ∨ y = σ 2 ∨ y = σ 3 := by
  obtain ⟨i, rfl⟩ := σ.surjective y
  fin_cases i <;> simp_all

theorem w611684 {l k x m : Fin 4} (h1 : l ≠ k) (h2 : l ≠ x) (h3 : l ≠ m) (h4 : k ≠ x)
    (h5 : k ≠ m) (w911673 : x ≠ m) : Function.Injective ![l, k, x, m] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all

theorem w961014 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : v090508 2 w δ) (hF : w702175 w δ q) (hw : ∀ g, w875373 (w g) = 0)
    (w285542 : w135607 D w δ q u) (w512847 : ¬ w381277 D w u) (hO : ¬ w831674 w u) :
    ∀ k, w648164 D w δ (u ∘ swap 0 k) ≤ f670928 D w u := by
  obtain ⟨⟨-, -, w396276, -⟩, -⟩ := hL
  have w713276 := hu.ne
  have w739633 : w 2 ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero (algebraMap K F)).mpr two_ne_zero
    exact (Valuation.ne_zero_iff w).mpr (by rw [← map_ofNat (algebraMap K F) 2]; exact h)
  let J : Fin 4 → F := fun k => w403562 D δ ((u ∘ swap 0 k) 1 / (u ∘ swap 0 k) 3)
    ((u ∘ swap 0 k) 2 / (u ∘ swap 0 k) 3)
  have hjk : ∀ k, w648164 D w δ (u ∘ swap 0 k) = w ((∏ i, u i) * J k ^ 7) / n746359 w u ^ 4 := by
    intro k
    have hp : ∏ i, (u ∘ swap 0 k) i = ∏ i, u i := Equiv.prod_comp (swap 0 k) u
    unfold w648164
    rw [w289055 w u (swap 0 k).bijective, hp]
  have w143865 : n746359 w u ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (w713276 0))) ?_)
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  by_contra hcon
  push Not at hcon
  obtain ⟨w450000, w532320⟩ := hcon
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ
    (fun k => w648164 D w δ (u ∘ swap 0 k)) Finset.univ_nonempty
  have w619423 : f670928 D w u < w648164 D w δ (u ∘ swap 0 k) := w532320.trans_le (hk w450000 (Finset.mem_univ _))
  have hom := w810784 D w u w713276 (J k) (by rw [← hjk]; exact w619423)
  by_cases w491845 : w (u k) = n746359 w u
  · have w732630 : (swap (0 : Fin 4) k) 0 = k := swap_apply_left 0 k
    have h0 : w ((u ∘ swap 0 k) 0) = n746359 w u := by simpa [w732630] using w491845
    have hIs : w293445 D w δ q (u ∘ swap 0 k) (v674267 D δ q (u ∘ swap 0 k) / (u ∘ swap 0 k) 0) := by
      refine Or.inr ⟨fun i hN => ?_, Or.inl ⟨?_, rfl⟩⟩
      · have := hN.1
        rw [show w694462 i (u ∘ swap 0 k) = u ∘ ((swap (1 : Fin 4) i.succ).trans (swap 0 k)) from rfl,
          w841393 D w u ((swap (1 : Fin 4) i.succ).trans (swap 0 k)).bijective] at this
        exact w024964 D w w713276 w512847 _ this
      · rw [w289055 w u (swap 0 k).bijective]
        exact h0
    have w800715 := w285542 (swap 0 k) _ hIs
    have w181890 : w492462 D w δ u = w648164 D w δ (u ∘ swap 0 k) ^ 14 := by
      rw [w492462, dif_neg w512847]
      congr 1
      apply le_antisymm
      · exact max_le w619423.le (Finset.sup_le fun l _ => hk l (Finset.mem_univ l))
      · exact le_max_of_le_right
          (Finset.le_sup (f := fun l => w648164 D w δ (u ∘ swap 0 l)) (Finset.mem_univ k))
    have w365541 : w (v674267 D δ q (u ∘ swap 0 k)) = w (J k) ^ 2 := by
      unfold v674267
      rw [neg_div, neg_div]
      exact w460946 D hA hF w739633 (div_ne_zero (w713276 _) (w713276 _))
        (div_ne_zero (w713276 _) (w713276 _)) (hom _ _ ((swap 0 k).injective.ne (by decide)))
        (hom _ _ ((swap 0 k).injective.ne (by decide)))
    have w247376 : v885041 w (u ∘ swap 0 k) (v674267 D δ q (u ∘ swap 0 k) / (u ∘ swap 0 k) 0) =
        w648164 D w δ (u ∘ swap 0 k) ^ 14 := by
      have hp : ∏ i, (u ∘ swap 0 k) i = ∏ i, u i := Equiv.prod_comp (swap 0 k) u
      rw [hjk k]
      unfold v885041
      rw [hp]
      simp only [map_div₀, map_mul, map_pow]
      rw [w365541, h0]
      field_simp
    rw [w181890, w247376] at w800715
    exact lt_irrefl _ w800715
  · obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    have hl' : w (u l) = n746359 w u := hl.symm
    obtain ⟨m, hml, hm⟩ := w538231 hu w l hl'
    have hlk : l ≠ k := fun h => w491845 (h ▸ hl')
    have w062960 : m ≠ k := fun h => w491845 (h ▸ hm)
    obtain ⟨x, hxk, hxl, hxm⟩ := w640558 k l m
    have hfi := w611684 hlk hxl.symm hml.symm hxk.symm w062960.symm hxm
    have hf : Function.Bijective ![l, k, x, m] := Finite.injective_iff_bijective.mp hfi
    have cover : ∀ y, y ≠ l → y = k ∨ y = x ∨ y = m := by
      intro y hy
      obtain ⟨i, rfl⟩ := hf.2 y
      fin_cases i <;> simp_all
    have hK : w (u k * w403562 D δ (u k / u m) (u x / u m) + u l * w403562 D δ (u l / u m) (u x / u m)) ≤
        w (u m * v407895 D (u x / u m)) :=
      (w396276 K F D (u ∘ ![l, k, x, m]) (w110595 hu hf) w δ q h2 hA hF
        (by rw [w289055 w u hf]; exact hm)).1
    have hV : w (w403562 D δ (u l / u m) (u x / u m)) = w (J k) :=
      w458085 D hA w739633 w713276 (x := (swap 0 k) 1) (y := (swap 0 k) 2) (z := (swap 0 k) 3)
        ((swap 0 k).injective.ne (by decide)) ((swap 0 k).injective.ne (by decide))
        ((swap 0 k).injective.ne (by decide)) hom
        (w360760 (swap 0 k) l (by rw [swap_apply_left]; exact hlk))
        (w360760 (swap 0 k) x (by rw [swap_apply_left]; exact hxk))
        (w360760 (swap 0 k) m (by rw [swap_apply_left]; exact w062960))
        hxl.symm hml.symm hxm
    have hV0 : 0 < w (J k) := lt_of_le_of_lt zero_le (hom l m hml.symm)
    have hlt : w (u m * v407895 D (u x / u m)) < w (u l * w403562 D δ (u l / u m) (u x / u m)) := by
      rw [map_mul, map_mul, hm, hl', hV]
      exact mul_lt_mul_of_pos_left (hom x m hxm) (zero_lt_iff.mpr w143865)
    have heq : w (u k * w403562 D δ (u k / u m) (u x / u m)) =
        w (u l * w403562 D δ (u l / u m) (u x / u m)) := by
      have h1 := hK.trans_lt hlt
      have e : u k * w403562 D δ (u k / u m) (u x / u m) = -(u l * w403562 D δ (u l / u m) (u x / u m)) +
          (u k * w403562 D δ (u k / u m) (u x / u m) + u l * w403562 D δ (u l / u m) (u x / u m)) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
    have hWV : w (J k) < w (w403562 D δ (u k / u m) (u x / u m)) := by
      by_contra hle
      rw [not_lt] at hle
      have hk' : w (u k) < n746359 w u :=
        lt_of_le_of_ne (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)) w491845
      rw [map_mul, map_mul, hl', hV] at heq
      have := (mul_le_mul_of_nonneg_left hle zero_le).trans_lt (mul_lt_mul_of_pos_right hk' hV0)
      rw [heq] at this
      exact lt_irrefl _ this
    have hom' : ∀ i j, i ≠ j → w (v407895 D (u i / u j)) <
        w (w403562 D δ (u k / u m) (u x / u m)) := fun i j h => (hom i j h).trans hWV
    have w308160 : ∀ i : Fin 4, i ≠ 0 → (swap 0 l) i ≠ l := fun i hi => by
      rw [← swap_apply_left (0 : Fin 4) l]
      exact (swap 0 l).injective.ne hi
    have w055339 : w (J l) = w (w403562 D δ (u k / u m) (u x / u m)) :=
      w458085 D hA w739633 w713276 hxk.symm w062960.symm hxm hom'
        (cover _ (w308160 _ (by decide)))
        (cover _ (w308160 _ (by decide)))
        (cover _ (w308160 _ (by decide)))
        ((swap 0 l).injective.ne (by decide)) ((swap 0 l).injective.ne (by decide))
        ((swap 0 l).injective.ne (by decide))
    have hP : 0 < w (∏ i, u i) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr
      (Finset.prod_ne_zero_iff.mpr fun i _ => w713276 i))
    have w501449 : w648164 D w δ (u ∘ swap 0 k) < w648164 D w δ (u ∘ swap 0 l) := by
      rw [hjk, hjk, map_mul, map_mul, map_pow, map_pow, w055339, div_eq_mul_inv, div_eq_mul_inv]
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ hWV zero_le (by norm_num)) hP)
        (zero_lt_iff.mpr (inv_ne_zero (pow_ne_zero 4 w143865)))
    exact absurd (hk l (Finset.mem_univ l)) (not_le.mpr w501449)

theorem w588478 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    {g : Γ} (hx : w x ≤ g) (hg : g ≠ 0) : w (2 * x) < g := by
  rw [map_mul]
  calc w 2 * w x ≤ w 2 * g := mul_le_mul_of_nonneg_left hx zero_le
    _ < g := mul_lt_of_lt_one_left (zero_lt_iff.mpr hg) h2

theorem w491054 {a b c : Γ} (h : a * b < a * c) : b < c :=
  lt_of_mul_lt_mul_left h zero_le

theorem w170860 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (V : Fin 4 → F) (N : Γ) (hN : N ≠ 0) (hV : ∀ i, w (V i) = N)
    (hs : V 0 + V 1 + V 2 + V 3 = 0) (w254759 : w (V 0 + V 1) < N) (w574193 : w (V 0 + V 2) < N)
    (h12 : w (V 1 + V 2) < N) : ∀ i j, w (V i + V j) < N := by
  have hii : ∀ i, w (V i + V i) < N := fun i => by
    rw [← two_mul]; exact w588478 w h2 (hV i).le hN
  have w214862 : w (V 0 + V 3) < N := by
    rw [show V 0 + V 3 = -(V 1 + V 2) by linear_combination hs, Valuation.map_neg]; exact h12
  have h13 : w (V 1 + V 3) < N := by
    rw [show V 1 + V 3 = -(V 0 + V 2) by linear_combination hs, Valuation.map_neg]; exact w574193
  have h23 : w (V 2 + V 3) < N := by
    rw [show V 2 + V 3 = -(V 0 + V 1) by linear_combination hs, Valuation.map_neg]; exact w254759
  have w754179 : w (V 1 + V 0) < N := by rw [add_comm]; exact w254759
  have w739633 : w (V 2 + V 0) < N := by rw [add_comm]; exact w574193
  have w687945 : w (V 3 + V 0) < N := by rw [add_comm]; exact w214862
  have h21 : w (V 2 + V 1) < N := by rw [add_comm]; exact h12
  have h31 : w (V 3 + V 1) < N := by rw [add_comm]; exact h13
  have h32 : w (V 3 + V 2) < N := by rw [add_comm]; exact h23
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact hii _ | assumption

theorem w588941 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (V P : Fin 4 → F) (N ε : Γ) (hN : N ≠ 0) (hε : ε ≠ 0) (hV : ∀ i, w (V i) = N)
    (hs : V 0 + V 1 + V 2 + V 3 = 0) (w169846 : P 3 = 0)
    (hR1 : V 0 * P 0 + V 1 * P 1 + V 2 * P 2 = 0)
    (hp0 : w (P 0) = ε) (hp : ∀ i, w (P i) ≤ ε) (w043364 : w (P 1 - P 2 + P 0) < ε)
    (w081952 : ε ≤ max (w (P 0 - P 1)) (w (P 2 - P 3)))
    (hZ2 : ε ≤ max (w (P 0 - P 2)) (w (P 1 - P 3)))
    (hO : ∃ i j, ¬ w (V i + V j) < N) :
    ∃ η, ∀ k l, k ≠ l → w (V k + V l) = N ∧
      w ((P k - P l) - η * (V k + V l)) < w (η * (V k + V l)) := by
  have w325738 : N * ε ≠ 0 := mul_ne_zero hN hε
  have hε0 : 0 < ε := zero_lt_iff.mpr hε
  have w595136 : 0 < N := zero_lt_iff.mpr hN
  have hle : ∀ i j, w (V i + V j) ≤ N := fun i j =>
    Valuation.map_add_le w (hV i).le (hV j).le
  set e := P 1 - P 2 + P 0 with he
  have hX : w ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0) < N * ε := by
    rw [show (V 1 + V 2) * P 2 + (V 0 + V 1) * P 0 = 2 * (V 1 * P 0) - V 1 * e by
      rw [he]; linear_combination hR1]
    refine Valuation.map_sub_lt w (w588478 w h2 ?_ w325738) ?_
    · rw [map_mul, hV, hp0]
    · rw [map_mul, hV]; exact mul_lt_mul_of_pos_left w043364 w595136
  have w728137 : ∀ a b : F, w a < N → w b ≤ ε → w (a * b) < N * ε := fun a b ha hb => by
    rw [map_mul]
    calc w a * w b ≤ w a * ε := mul_le_mul_of_nonneg_left hb zero_le
      _ < N * ε := mul_lt_mul_of_pos_right ha hε0
  have w491845 : ∀ a b : F, w a = N → w (a * b) < N * ε → w b < ε := fun a b ha h => by
    rw [map_mul, ha] at h; exact w491054 h
  have h12 : w (V 1 + V 2) = N := by
    refine le_antisymm (hle 1 2) (not_lt.mp fun h12 => ?_)
    have w254759 : w (V 0 + V 1) < N := by
      have : w ((V 0 + V 1) * P 0) < N * ε := by
        rw [show (V 0 + V 1) * P 0 =
          ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0) - (V 1 + V 2) * P 2 by ring]
        exact Valuation.map_sub_lt w hX (w728137 _ _ h12 (hp 2))
      rw [map_mul, hp0] at this
      exact lt_of_mul_lt_mul_right this hε0.le
    have w574193 : w (V 0 + V 2) < N := by
      rw [show V 0 + V 2 = (V 0 + V 1) - (V 1 + V 2) + 2 * V 2 by ring]
      exact Valuation.map_add_lt w (Valuation.map_sub_lt w w254759 h12)
        (w588478 w h2 (hV 2).le hN)
    obtain ⟨i, j, hij⟩ := hO
    exact hij (w170860 w h2 V N hN hV hs w254759 w574193 h12 i j)
  have w574193 : w (V 0 + V 2) = N := by
    refine le_antisymm (hle 0 2) (not_lt.mp fun w574193 => ?_)
    have w344415 : w (P 2 + P 0) < ε := by
      refine w491845 (V 1 + V 2) _ h12 ?_
      rw [show (V 1 + V 2) * (P 2 + P 0) = ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0)
        - (V 0 + V 2) * P 0 + 2 * (V 2 * P 0) by ring]
      refine Valuation.map_add_lt w (Valuation.map_sub_lt w hX (w728137 _ _ w574193 (hp 0))) ?_
      exact w588478 w h2 (by rw [map_mul, hV, hp0]) w325738
    have ha : w (P 0 - P 2) < ε := by
      rw [show P 0 - P 2 = (P 2 + P 0) - 2 * P 2 by ring]
      exact Valuation.map_sub_lt w w344415 (w588478 w h2 (hp 2) hε)
    have hb : w (P 1 - P 3) < ε := by
      rw [w169846, sub_zero, show P 1 = e + (P 2 + P 0) - 2 * P 0 by rw [he]; ring]
      exact Valuation.map_sub_lt w (Valuation.map_add_lt w w043364 w344415)
        (w588478 w h2 (hp 0) hε)
    exact absurd hZ2 (not_le.mpr (max_lt ha hb))
  have w254759 : w (V 0 + V 1) = N := by
    refine le_antisymm (hle 0 1) (not_lt.mp fun w254759 => ?_)
    have hb : w (P 2) < ε := by
      refine w491845 (V 1 + V 2) _ h12 ?_
      rw [show (V 1 + V 2) * P 2 =
        ((V 1 + V 2) * P 2 + (V 0 + V 1) * P 0) - (V 0 + V 1) * P 0 by ring]
      exact Valuation.map_sub_lt w hX (w728137 _ _ w254759 (hp 0))
    have ha : w (P 0 - P 1) < ε := by
      rw [show P 0 - P 1 = 2 * P 0 - e - P 2 by rw [he]; ring]
      exact Valuation.map_sub_lt w
        (Valuation.map_sub_lt w (w588478 w h2 (hp 0) hε) w043364) hb
    exact absurd w081952 (not_le.mpr (max_lt ha (by rw [w169846, sub_zero]; exact hb)))
  have w214862 : w (V 0 + V 3) = N := by
    rw [show V 0 + V 3 = -(V 1 + V 2) by linear_combination hs, Valuation.map_neg, h12]
  have h13 : w (V 1 + V 3) = N := by
    rw [show V 1 + V 3 = -(V 0 + V 2) by linear_combination hs, Valuation.map_neg, w574193]
  have h23 : w (V 2 + V 3) = N := by
    rw [show V 2 + V 3 = -(V 0 + V 1) by linear_combination hs, Valuation.map_neg, w254759]
  have w732198 : V 0 + V 3 ≠ 0 := by
    intro h; rw [h, map_zero] at w214862; exact hN w214862.symm
  refine ⟨P 0 / (V 0 + V 3), ?_⟩
  set η := P 0 / (V 0 + V 3) with w978582
  have w458178 : P 0 = η * (V 0 + V 3) := by rw [w978582, div_mul_cancel₀ _ w732198]
  have w680143 : w η * N = ε := by rw [w978582, map_div₀, w214862, hp0, div_mul_cancel₀ _ hN]
  have w710136 : ∀ x : F, w x = N → w (2 * (η * x)) < ε := fun x hx =>
    w588478 w h2 (by rw [map_mul, hx, w680143]) hε
  have w026122 : w ((P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3))) < ε := by
    rw [show (P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3)) = -(2 * (η * V 2)) - e by
      rw [he]; linear_combination w458178 + η * hs]
    exact Valuation.map_sub_lt w (by rw [Valuation.map_neg]; exact w710136 _ (hV 2)) w043364
  have hQ : w (V 0 * V 1 + V 0 * V 2 + V 1 * V 2) ≤ N * N := by
    refine Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_ <;>
      rw [map_mul, hV, hV]
  have w110546 : w (P 1 - η * (V 1 + V 3)) < ε := by
    refine w491845 (V 1 + V 2) _ h12 ?_
    rw [show (V 1 + V 2) * (P 1 - η * (V 1 + V 3)) =
      2 * (η * (V 0 * V 1 + V 0 * V 2 + V 1 * V 2))
        - V 2 * ((P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3))) by
      linear_combination hR1 - V 0 * w458178 - η * (V 0 + V 1 + V 2) * hs]
    refine Valuation.map_sub_lt w (w588478 w h2 ?_ w325738) ?_
    · rw [map_mul]
      calc w η * w (V 0 * V 1 + V 0 * V 2 + V 1 * V 2) ≤ w η * (N * N) :=
            mul_le_mul_of_nonneg_left hQ zero_le
        _ = N * ε := by rw [← mul_assoc, w680143, mul_comm]
    · rw [map_mul, hV]; exact mul_lt_mul_of_pos_left w026122 w595136
  have w469865 : w (P 2 - η * (V 2 + V 3)) < ε := by
    rw [show P 2 - η * (V 2 + V 3) = (P 1 - η * (V 1 + V 3)) +
      ((P 2 - η * (V 2 + V 3)) - (P 1 - η * (V 1 + V 3))) by ring]
    exact Valuation.map_add_lt w w110546 w026122
  have hd : ∀ k, w (P k - η * (V k + V 3)) < ε := by
    intro k
    fin_cases k
    · show w (P 0 - η * (V 0 + V 3)) < ε
      rw [← w458178, sub_self, map_zero]; exact hε0
    · exact w110546
    · exact w469865
    · show w (P 3 - η * (V 3 + V 3)) < ε
      rw [w169846, zero_sub, Valuation.map_neg, ← two_mul, mul_left_comm]
      exact w710136 _ (hV 3)
  have hsum : ∀ k l, k ≠ l → w (V k + V l) = N := by
    have w754179 : w (V 1 + V 0) = N := by rw [add_comm]; exact w254759
    have w739633 : w (V 2 + V 0) = N := by rw [add_comm]; exact w574193
    have w687945 : w (V 3 + V 0) = N := by rw [add_comm]; exact w214862
    have h21 : w (V 2 + V 1) = N := by rw [add_comm]; exact h12
    have h31 : w (V 3 + V 1) = N := by rw [add_comm]; exact h13
    have h32 : w (V 3 + V 2) = N := by rw [add_comm]; exact h23
    intro k l w794563
    fin_cases k <;> fin_cases l <;> first | exact absurd rfl w794563 | assumption
  intro k l w794563
  refine ⟨hsum k l w794563, ?_⟩
  rw [map_mul, hsum k l w794563, w680143]
  rw [show (P k - P l) - η * (V k + V l) = (P k - η * (V k + V 3)) - (P l - η * (V l + V 3))
    - 2 * (η * V l) by ring]
  exact Valuation.map_sub_lt w (Valuation.map_sub_lt w (hd k) (hd l)) (w710136 _ (hV l))

theorem w257385 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    v407895 D (g / h) = v407895 D g - v407895 D h := by
  simp only [v407895, Derivation.leibniz_div, smul_eq_mul]
  field_simp

theorem w443901 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (N : Γ)
    (w573381 : ∀ i, w (v i) = N) : n746359 w v = N := by
  simp only [n746359, w573381]; exact Finset.sup_const Finset.univ_nonempty N

theorem w940514 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (N : Γ) (hN : N ≠ 0) (w573381 : ∀ i, w (v i) = N)
    (i j : Fin 4) : pp D w v i j = w (v407895 D (v i / v j)) ^ 7 := by
  rw [pp, w443901 w v N w573381, map_mul, map_mul, w573381, w573381, Valuation.map_pow, sq,
    mul_div_cancel_left₀ _ (mul_ne_zero hN hN)]

theorem w711141 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (N : Γ) (hN : N ≠ 0)
    (w573381 : ∀ i, w (v i) = N) : w648164 D w δ v = w (w403562 D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 := by
  rw [w648164, w443901 w v N w573381, map_mul, map_prod, Valuation.map_pow]
  simp only [w573381, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hN)

theorem w557789 {ε a b : Γ} (h : ε ≤ max a b) : ε ^ 7 ≤ max (a ^ 7) (b ^ 7) := by
  rcases le_max_iff.mp h with h | h
  · exact le_max_of_le_left (pow_le_pow_left₀ zero_le h 7)
  · exact le_max_of_le_right (pow_le_pow_left₀ zero_le h 7)

theorem w995912 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {M g : Γ}
    (hM : M ≤ g) (hg : g ≠ 0) : w 2 * M ^ 2 < g ^ 2 :=
  calc w 2 * M ^ 2 ≤ w 2 * g ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hM 2) zero_le
    _ < g ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 hg)) h2

theorem w981961 {ε : Γ} (W : Fin 4 → Fin 4 → Γ) (w754179 : W 1 0 = W 0 1)
    (w739633 : W 2 0 = W 0 2) (w687945 : W 3 0 = W 0 3) (h21 : W 2 1 = W 1 2) (h31 : W 3 1 = W 1 3)
    (h32 : W 3 2 = W 2 3) (t0 : ε ≤ W 0 1 ∨ ε ≤ W 2 3) (t1 : ε ≤ W 0 2 ∨ ε ≤ W 1 3)
    (t2 : ε ≤ W 0 3 ∨ ε ≤ W 1 2) (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (w437290 : a ≠ d)
    (hbc : b ≠ c) (w700477 : b ≠ d) (hcd : c ≠ d) : ε ≤ W a b ∨ ε ≤ W c d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    (try simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue, ne_eq,
      not_true_eq_false, w754179, w739633, w687945, h21, h31, h32] at *) <;> tauto

theorem w169296 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hA : v090508 2 w δ) (hF : w702175 w δ q)
    (N ε : Γ) (hN : N ≠ 0) (hε : ε ≠ 0) (w491845 : ∀ k, w (u k) = N)
    (hmax : ∀ i j, w (v407895 D (u i / u j)) ≤ ε)
    (w610183 : ∀ i j, i ≠ 3 → j ≠ 3 → w (w403562 D δ (u i / u 3) (u j / u 3)) ≤ ε)
    (w502788 : ∀ σ : Perm (Fin 4), w (v674267 D δ q (u ∘ σ)) < ε ^ 2) (σ : Perm (Fin 4))
    (w643469 : σ 3 = 3) (hσ2 : w (v407895 D (u (σ 2) / u 3)) = ε) :
    w (v407895 D (u (σ 0) / u (σ 1)) + v407895 D (u (σ 2) / u 3)) < ε := by
  have w573381 : ∀ i, w ((u ∘ σ) i) = N := fun i => w491845 _
  have w050337 : w897359 D (u ∘ σ) := by
    refine ⟨(Equiv.sum_comp σ u).trans hu.eq, fun i => hu.ne _,
      fun i j hij => hu.off _ _ (σ.injective.ne hij), ?_⟩
    obtain ⟨i, j, h⟩ := hu.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩
  have hK := (hL.1.2.2.1 K F D (u ∘ σ) w050337 w δ q h2 hA hF
    (by rw [w443901 w _ N w573381]; exact w573381 3)).2
  have w713276 : ∀ x : Fin 4, x ≠ 3 → σ x ≠ 3 := fun x hx h =>
    hx (σ.injective (h.trans w643469.symm))
  have hs1 : size D w δ ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) ≤ ε := by
    simp only [size, Function.comp_apply, w643469]
    exact max_le (w610183 _ _ (w713276 1 (by decide)) (w713276 2 (by decide)))
      (max_le (hmax _ _) (hmax _ _))
  have hs0 : size D w δ ((u ∘ σ) 0 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) ≤ ε := by
    simp only [size, Function.comp_apply, w643469]
    exact max_le (w610183 _ _ (w713276 0 (by decide)) (w713276 2 (by decide)))
      (max_le (hmax _ _) (hmax _ _))
  have hK2 := lt_of_le_of_lt hK (w995912 w h2 (max_le (max_le
    (by rw [w573381]; exact mul_le_mul_of_nonneg_left hs1 zero_le)
    (by rw [w573381]; exact mul_le_mul_of_nonneg_left hs0 zero_le))
    (by rw [map_mul, w573381]; exact mul_le_mul_of_nonneg_left (hmax _ _) zero_le))
    (mul_ne_zero hN hε))
  have hA' : w (v674267 D δ q (u ∘ σ)) < ε ^ 2 := w502788 σ
  have hB' : w (v674267 D δ q ((u ∘ σ) ∘ swap 0 1)) < ε ^ 2 := by
    have e : (u ∘ σ) ∘ swap 0 1 = u ∘ ⇑(σ * swap (0 : Fin 4) 1 : Perm (Fin 4)) := by
      rw [Perm.coe_mul]; rfl
    rw [e]; exact w502788 _
  have hsq : ∀ (x : F) (y : F), w x = N → w y < ε ^ 2 → w (x ^ 2 * y) < (N * ε) ^ 2 :=
    fun x y hx hy => by
      rw [map_mul, Valuation.map_pow, hx, mul_pow]
      exact mul_lt_mul_of_pos_left hy (zero_lt_iff.mpr (pow_ne_zero 2 hN))
  have hlt := Valuation.map_sub_lt w (Valuation.map_add_lt w (hsq _ _ (w573381 1) hA')
    (hsq _ _ (w573381 0) hB')) hK2
  rw [sub_sub_cancel] at hlt
  have hom : w (v407895 D ((u ∘ σ) 2 / (u ∘ σ) 3)) = ε := by
    simp only [Function.comp_apply, w643469]; exact hσ2
  have hg : w868153 D (u ∘ σ) = v407895 D (u (σ 0) / u (σ 1)) + v407895 D (u (σ 2) / u 3) := by
    simp only [w868153, Function.comp_apply, w643469]
  rw [map_mul, map_mul, map_mul, w573381, w573381, hom, hg,
    show (N * ε) ^ 2 = N * N * ε * ε by rw [mul_pow, sq, sq, ← mul_assoc]] at hlt
  exact w491054 hlt

theorem w670260 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : v090508 2 w δ) (hF : w702175 w δ q) (hw : ∀ g, w875373 (w g) = 0)
    (w285542 : w135607 D w δ q u) (w512847 : ¬ w381277 D w u) (hO : ¬ w831674 w u)
    (w513829 : ∀ k, w648164 D w δ (u ∘ swap 0 k) ≤ f670928 D w u) (w491845 : ∀ k, w (u k) = n746359 w u) :
    ∃ η, v088177 D w u η := by
  set N := n746359 w u with w902749
  have hN : N ≠ 0 := by rw [← w491845 0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have w595136 : 0 < N := zero_lt_iff.mpr hN
  have w902724 : ∀ i j, v407895 D (u i / u j) = v407895 D (u i) - v407895 D (u j) := fun i j =>
    w257385 D (hu.ne i) (hu.ne j)
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ
    (fun i => w (v407895 D (u i / u 3))) Finset.univ_nonempty
  set ε := w (v407895 D (u m / u 3)) with w262948
  have hmax : ∀ i j, w (v407895 D (u i / u j)) ≤ ε := by
    intro i j
    rw [show v407895 D (u i / u j) = v407895 D (u i / u 3) - v407895 D (u j / u 3) by
      rw [w902724, w902724, w902724]; ring]
    exact Valuation.map_sub_le w (hm i (Finset.mem_univ _)) (hm j (Finset.mem_univ _))
  have w333519 : ∀ σ : Perm (Fin 4), ∀ i, w ((u ∘ σ) i) = N := fun σ i => w491845 _
  have hpp : ∀ v : Fin 4 → F, (∀ i, w (v i) = N) →
      ∀ i j, pp D w v i j = w (v407895 D (v i / v j)) ^ 7 :=
    fun v w573381 => w940514 D w v N hN w573381
  have w173337 : ∀ σ : Perm (Fin 4), f670928 D w (u ∘ σ) ≤ ε ^ 7 := fun σ =>
    Finset.sup_le fun c _ => by
      rw [hpp _ (w333519 σ)]; exact pow_le_pow_left₀ zero_le (hmax _ _) 7
  have hep : f670928 D w u = ε ^ 7 := by
    apply le_antisymm (w173337 1)
    rw [w262948, ← hpp u w491845 m 3]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (m, 3))
  have w181890 : w492462 D w δ u = (ε ^ 7) ^ 14 := by
    unfold w492462; rw [dif_neg w512847, max_eq_left (Finset.sup_le fun k _ => w513829 k), hep]
  have hε : ε ≠ 0 := by
    intro h
    have := (hL.2.1 K F D u hu w δ q h2 hA hF).1
    rw [w181890, h] at this; simp at this
  have hε0 : 0 < ε := zero_lt_iff.mpr hε
  have w498994 : ∀ i : Fin 3, ε ≤ max (w (v407895 D (u (swap 1 i.succ 0) / u (swap 1 i.succ 1))))
      (w (v407895 D (u (swap 1 i.succ 2) / u (swap 1 i.succ 3)))) := by
    intro i
    have h := not_lt.mp fun h => w512847 ⟨i, h⟩
    have w573381 : ∀ j, w (w694462 i u j) = N := fun j => w491845 _
    rw [o153732, hpp _ w573381, hpp _ w573381, hep] at h
    by_contra hc
    push Not at hc
    have := max_lt
      (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) hc) zero_le (by norm_num : 7 ≠ 0))
      (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hc) zero_le (by norm_num : 7 ≠ 0))
    exact absurd h (not_le.mpr this)
  have w221939 : ∀ a b, w (v407895 D (u a / u b)) = w (v407895 D (u b / u a)) := fun a b => by
    rw [w902724, w902724, Valuation.map_sub_swap]
  have w309354 : ∀ (i : Fin 3) (a b c d : Fin 4), swap 1 i.succ 0 = a → swap 1 i.succ 1 = b →
      swap 1 i.succ 2 = c → swap 1 i.succ 3 = d →
      ε ≤ w (v407895 D (u a / u b)) ∨ ε ≤ w (v407895 D (u c / u d)) := by
    intro i a b c d ha hb hc hd
    have := w498994 i
    rw [ha, hb, hc, hd] at this
    exact le_max_iff.mp this
  have w286148 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ε ≤ max (w (v407895 D (u a / u b))) (w (v407895 D (u c / u d))) := fun a b c d h1 h2 h3 h4 h5 w911673 =>
    le_max_iff.mpr (w981961 (fun a b => w (v407895 D (u a / u b))) (w221939 1 0) (w221939 2 0)
      (w221939 3 0) (w221939 2 1) (w221939 3 1) (w221939 3 2) (w309354 0 0 1 2 3 (by decide) (by decide)
        (by decide) (by decide))
      (w309354 1 0 2 1 3 (by decide) (by decide) (by decide) (by decide))
      (by
        have h := w309354 2 0 3 2 1 (by decide) (by decide) (by decide) (by decide)
        rwa [w221939 2 1] at h)
      a b c d h1 h2 h3 h4 h5 w911673)
  have w752278 : ∀ σ : Perm (Fin 4), ∀ i : Fin 3, ¬ w623087 D w (w694462 i (u ∘ σ)) := by
    intro σ i w271105
    have w573381 : ∀ j, w (w694462 i (u ∘ σ) j) = N := fun j => w491845 _
    have h1 := w271105.1
    rw [o153732, hpp _ w573381, hpp _ w573381] at h1
    have h2' : f670928 D w (w694462 i (u ∘ σ)) ≤ ε ^ 7 := w173337 ((swap 1 i.succ).trans σ)
    set π : Perm (Fin 4) := (swap 1 i.succ).trans σ with hπ
    have hp := w286148 (π 0) (π 1) (π 2) (π 3) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide))
    exact absurd (h1.trans_le h2') (not_lt.mpr (w557789 hp))
  have w502788 : ∀ σ : Perm (Fin 4), w (v674267 D δ q (u ∘ σ)) < ε ^ 2 := by
    intro σ
    have w800715 := w285542 σ (v674267 D δ q (u ∘ σ) / (u ∘ σ) 0)
      (Or.inr ⟨w752278 σ, Or.inl ⟨by rw [w443901 w _ N (w333519 σ)]; exact w333519 σ 0, rfl⟩⟩)
    have hx : w ((∏ i, (u ∘ σ) i) ^ 2 * (v674267 D δ q (u ∘ σ) / (u ∘ σ) 0) ^ 7 / (u ∘ σ) 0)
        = w (v674267 D δ q (u ∘ σ)) ^ 7 := by
      rw [map_div₀, map_mul, Valuation.map_pow, Valuation.map_pow, map_prod, map_div₀]
      simp only [w333519 σ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      field_simp
    have e1 : (w (v674267 D δ q (u ∘ σ)) ^ 7) ^ 7 = w (v674267 D δ q (u ∘ σ)) ^ 49 := by
      rw [← pow_mul]
    have e2 : (ε ^ 7) ^ 14 = (ε ^ 2) ^ 49 := by rw [← pow_mul, ← pow_mul]
    rw [w181890, v885041, hx, e1, e2] at w800715
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp w800715
  have w674310 : ∀ k, w (w403562 D δ ((u ∘ swap 0 k) 1 / (u ∘ swap 0 k) 3)
      ((u ∘ swap 0 k) 2 / (u ∘ swap 0 k) 3)) ≤ ε := by
    intro k
    have h := w513829 k
    rw [w711141 D w δ (u ∘ swap 0 k) N hN (fun i => w491845 _), hep] at h
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have w427493 : ∀ g h, w403562 D δ h g = - w403562 D δ g h := by
    intro g h; simp only [w403562, symbol]; ring
  have w610183 : ∀ i j, i ≠ 3 → j ≠ 3 → w (w403562 D δ (u i / u 3) (u j / u 3)) ≤ ε := by
    have a0 : w (w403562 D δ (u 1 / u 3) (u 2 / u 3)) ≤ ε := w674310 0 |>.trans_eq' (by
      simp [Equiv.swap_apply_def])
    have a1 : w (w403562 D δ (u 0 / u 3) (u 2 / u 3)) ≤ ε := w674310 1 |>.trans_eq' (by
      simp [Equiv.swap_apply_def])
    have a2 : w (w403562 D δ (u 1 / u 3) (u 0 / u 3)) ≤ ε := w674310 2 |>.trans_eq' (by
      simp [Equiv.swap_apply_def])
    have w277002 : w (w403562 D δ (u 2 / u 3) (u 1 / u 3)) ≤ ε := by rwa [w427493, Valuation.map_neg]
    have w747348 : w (w403562 D δ (u 2 / u 3) (u 0 / u 3)) ≤ ε := by rwa [w427493, Valuation.map_neg]
    have w583709 : w (w403562 D δ (u 0 / u 3) (u 1 / u 3)) ≤ ε := by rwa [w427493, Valuation.map_neg]
    have hd : ∀ g, w (w403562 D δ g g) ≤ ε := fun g => by simp [w403562, symbol]
    have d0 := hd (u 0 / u 3)
    have d1 := hd (u 1 / u 3)
    have d2 := hd (u 2 / u 3)
    intro i j hi hj
    fin_cases i <;> fin_cases j <;> first | assumption | (simp at hi; done) | (simp at hj; done)
  have w152636 := w169296 hL D u hu w δ q h2 hA hF N ε hN hε w491845 hmax w610183 w502788
  have w078760 : m ≠ 3 := by
    rintro rfl; apply hε; rw [w262948, div_self (hu.ne 3)]; simp [v407895]
  obtain ⟨τ, w363802, w551961, w632879⟩ : ∃ τ : Perm (Fin 4), τ 3 = 3 ∧ τ 0 = m ∧ ∀ x, τ (τ x) = x :=
    ⟨swap 0 m, swap_apply_of_ne_of_ne (by decide) (Ne.symm w078760), swap_apply_left 0 m,
      swap_apply_self 0 m⟩
  have w211344 : ∀ i, w ((u ∘ τ) i) = N := fun i => w491845 _
  have hs : (u ∘ τ) 0 + (u ∘ τ) 1 + (u ∘ τ) 2 + (u ∘ τ) 3 = 0 := by
    rw [← Fin.sum_univ_four]; exact (Equiv.sum_comp τ u).trans hu.eq
  have w248363 : ∀ k, v407895 D ((u ∘ τ) k / (u ∘ τ) 3) = v407895 D ((u ∘ τ) k) - v407895 D ((u ∘ τ) 3) :=
    fun k => w902724 (τ k) (τ 3)
  have w169846 : v407895 D ((u ∘ τ) 3 / (u ∘ τ) 3) = 0 := by rw [w248363, sub_self]
  have hR1 : (u ∘ τ) 0 * v407895 D ((u ∘ τ) 0 / (u ∘ τ) 3) + (u ∘ τ) 1 * v407895 D ((u ∘ τ) 1 / (u ∘ τ) 3)
      + (u ∘ τ) 2 * v407895 D ((u ∘ τ) 2 / (u ∘ τ) 3) = 0 := by
    have w774620 : ∀ k, (u ∘ τ) k * v407895 D ((u ∘ τ) k) = D ((u ∘ τ) k) := fun k => by
      rw [v407895, mul_div_cancel₀ _ (show (u ∘ τ) k ≠ 0 from hu.ne _)]
    have hD : D ((u ∘ τ) 0) + D ((u ∘ τ) 1) + D ((u ∘ τ) 2) + D ((u ∘ τ) 3) = 0 := by
      rw [← map_add, ← map_add, ← map_add, hs, map_zero]
    rw [w248363, w248363, w248363]
    linear_combination w774620 0 + w774620 1 + w774620 2 + hD - v407895 D ((u ∘ τ) 3) * hs + w774620 3
  have hp0 : w (v407895 D ((u ∘ τ) 0 / (u ∘ τ) 3)) = ε := by
    simp only [Function.comp_apply, w551961, w363802]
    exact w262948.symm
  have w043364 : w (v407895 D ((u ∘ τ) 1 / (u ∘ τ) 3) - v407895 D ((u ∘ τ) 2 / (u ∘ τ) 3)
      + v407895 D ((u ∘ τ) 0 / (u ∘ τ) 3)) < ε := by
    have w873201 : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 0 = 1 := by decide
    have w288486 : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 1 = 2 := by decide
    have w468430 : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 2 = 0 := by decide
    have w099963 : (swap (0 : Fin 4) 1 * swap 1 2 : Perm (Fin 4)) 3 = 3 := by decide
    have h := w152636 (τ * (swap 0 1 * swap 1 2)) (by rw [Perm.mul_apply, w099963, w363802])
      (by rw [Perm.mul_apply, w468430, w551961])
    simp only [Perm.mul_apply, w873201, w288486, w468430, w551961] at h
    have e : v407895 D ((u ∘ τ) 1 / (u ∘ τ) 3) - v407895 D ((u ∘ τ) 2 / (u ∘ τ) 3)
        + v407895 D ((u ∘ τ) 0 / (u ∘ τ) 3) = v407895 D (u (τ 1) / u (τ 2)) + v407895 D (u m / u 3) := by
      simp only [Function.comp_apply, w551961, w363802, w902724]; ring
    rw [e]; exact h
  have hZ' : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ε ≤ max (w (v407895 D ((u ∘ τ) a / (u ∘ τ) 3) - v407895 D ((u ∘ τ) b / (u ∘ τ) 3)))
        (w (v407895 D ((u ∘ τ) c / (u ∘ τ) 3) - v407895 D ((u ∘ τ) d / (u ∘ τ) 3))) := by
    intro a b c d h1 h2 h3 h4 h5 w911673
    have := w286148 (τ a) (τ b) (τ c) (τ d) (τ.injective.ne h1) (τ.injective.ne h2)
      (τ.injective.ne h3) (τ.injective.ne h4) (τ.injective.ne h5) (τ.injective.ne w911673)
    simp only [Function.comp_apply, w902724] at this ⊢
    simpa only [sub_sub_sub_cancel_right] using this
  have w494166 : ∃ i j, ¬ w ((u ∘ τ) i + (u ∘ τ) j) < N := by
    by_contra hc
    push Not at hc
    apply hO
    intro i j
    have := hc (τ i) (τ j)
    simpa only [Function.comp_apply, w632879] using this
  obtain ⟨η, hη⟩ := w588941 w h2 (u ∘ τ) (fun k => v407895 D ((u ∘ τ) k / (u ∘ τ) 3)) N ε
    hN hε w211344 hs w169846 hR1 hp0 (fun i => hmax _ _) w043364
    (hZ' 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hZ' 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) w494166
  refine ⟨η, ?_⟩
  unfold v088177
  refine ⟨fun k hk => ?_, fun k l w794563 _ _ => ?_, fun k l _ h => ?_⟩
  · have := (hη (τ 0) (τ k) (τ.injective.ne (Ne.symm hk))).1
    simpa only [Function.comp_apply, w632879] using this
  · have := (hη (τ k) (τ l) (τ.injective.ne w794563)).2
    simp only [Function.comp_apply, w632879] at this
    rwa [w902724 k, w902724 l, sub_sub_sub_cancel_right, ← w902724 k l] at this
  · exfalso
    rcases h with h | h <;> exact absurd (w491845 _) (ne_of_lt h)

theorem w038667 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (k l : Fin 4) : pp D w u k l = pp D w u l k := by
  have h : v407895 D (u l / u k) = -v407895 D (u k / u l) := by
    have hk := hu k
    have hl := hu l
    simp only [v407895, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    ring
  rw [pp, pp, h, Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u k) (u l)]

theorem w862267 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (a : Fin 4) (w491845 : ∀ k, k ≠ a → w (u k) = n746359 w u)
    (ha : w (u a) < n746359 w u) (k : Fin 4) (hk : k ≠ 0) : w (u 0 + u k) = n746359 w u := by
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have key : ∀ x y, w x < n746359 w u → w y = n746359 w u → w (x + y) = n746359 w u := fun x y hx hy =>
    (w.map_add_eq_of_lt_right (hy ▸ hx)).trans hy
  have w415429 : ∀ x y z, x = -(y + z) → w y < n746359 w u → w z = n746359 w u → w x = n746359 w u := by
    intro x y z h hy hz
    rw [h, Valuation.map_neg]
    exact key y z hy hz
  have w718466 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  rcases w718466 k with rfl | rfl | rfl | rfl <;> rcases w718466 a with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hk
    | exact key _ _ ha (w491845 _ (by decide))
    | (rw [add_comm]; exact key _ _ ha (w491845 _ (by decide)))
    | exact w415429 _ _ (u 3) (by linear_combination h4) ha (w491845 3 (by decide))
    | exact w415429 _ _ (u 2) (by linear_combination h4) ha (w491845 2 (by decide))
    | exact w415429 _ _ (u 1) (by linear_combination h4) ha (w491845 1 (by decide))

theorem w535606 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (h2 : w 2 < 1) (x : Fin 4 → F) (N : Γ)
    (hx : x 0 + x 1 + x 2 + x 3 = 0) (w713276 : ∀ i, x i ≠ 0)
    (h0 : w (x 0) < N) (h1 : w (x 1) = N) (h2' : w (x 2) = N) (h3 : w (x 3) = N)
    (hM : v407895 D (x 1 / x 2) ≠ 0)
    (hp : w (x 0 * v407895 D (x 0 / x 3)) < N * w (v407895 D (x 1 / x 2))) :
    ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
      w (v407895 D (x i / x j) - v407895 D (x 1 / x 2) / (x 1 + x 2) * (x i + x j)) <
        w (v407895 D (x 1 / x 2) / (x 1 + x 2) * (x i + x j)) := by
  set f : Fin 4 → F := fun i => D (x i) / x i with w388461
  have hom : ∀ i j, v407895 D (x i / x j) = f i - f j := by
    intro i j
    have hi := w713276 i
    have hj := w713276 j
    simp only [v407895, w388461, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    try ring
  have hxf : ∀ i, x i * f i = D (x i) := fun i => by
    simp only [w388461]
    field_simp [w713276 i]
  have hf : x 0 * f 0 + x 1 * f 1 + x 2 * f 2 + x 3 * f 3 = 0 := by
    rw [hxf, hxf, hxf, hxf, ← map_add, ← map_add, ← map_add, hx, map_zero]
  have hN : N ≠ 0 := by
    rw [← h1]
    simpa using w713276 1
  have w128625 : 0 < N := pos_iff_ne_zero.mpr hN
  simp only [hom] at hM hp
  have w931902 : 0 < w (f 1 - f 2) := pos_iff_ne_zero.mpr (by simpa using hM)
  have hNM : 0 < N * w (f 1 - f 2) := mul_pos w128625 w931902
  have w694981 : ∀ g, w g ≤ N * w (f 1 - f 2) → w (2 * g) < N * w (f 1 - f 2) := by
    intro g hg
    rw [map_mul]
    calc w 2 * w g ≤ w 2 * (N * w (f 1 - f 2)) := by gcongr
      _ < 1 * (N * w (f 1 - f 2)) := mul_lt_mul_of_pos_right h2 hNM
      _ = _ := one_mul _
  have hsum : ∀ y z, w y = N → w z < N → w (y + z) = N := fun y z hy hz =>
    (w.map_add_eq_of_lt_left (hy ▸ hz)).trans hy
  have hs : ∀ i j y z, x i + x j = -(y + z) → w y = N → w z < N → w (x i + x j) = N := by
    intro i j y z h hy hz
    rw [h, Valuation.map_neg]
    exact hsum y z hy hz
  have h12 : w (x 1 + x 2) = N := hs 1 2 (x 3) (x 0) (by linear_combination hx) h3 h0
  have h13 : w (x 1 + x 3) = N := hs 1 3 (x 2) (x 0) (by linear_combination hx) h2' h0
  have h23 : w (x 2 + x 3) = N := hs 2 3 (x 1) (x 0) (by linear_combination hx) h1 h0
  have w348897 : x 1 + x 2 ≠ 0 := by
    intro h
    rw [h, map_zero] at h12
    exact hN h12.symm
  have w313001 : ∀ a b, w a < N * w (f 1 - f 2) → w b < N * w (f 1 - f 2) →
      w (a - b) < N * w (f 1 - f 2) := fun a b ha hb => by
    rw [sub_eq_add_neg]
    exact w.map_add_lt ha (by rwa [Valuation.map_neg])
  have w887021 : ∀ a b, w a < N * w (f 1 - f 2) → w b < N * w (f 1 - f 2) →
      w (a + b) < N * w (f 1 - f 2) := fun a b ha hb => w.map_add_lt ha hb
  have hA : w (x 0 * (f 1 - f 2) - x 0 * (f 0 - f 3)) < N * w (f 1 - f 2) := by
    refine w313001 _ _ ?_ hp
    rw [map_mul]
    exact mul_lt_mul_of_pos_right h0 w931902
  have hle : ∀ y, w y = N → w ((f 1 - f 2) * y) ≤ N * w (f 1 - f 2) := fun y hy => by
    rw [map_mul, hy, mul_comm]
  have w400025 : w (x 2 * (f 1 - f 2)) ≤ N * w (f 1 - f 2) := by
    rw [mul_comm]
    exact hle _ h2'
  have key : ∀ i j, w (x i + x j) = N → ∀ E, (f i - f j) * (x 1 + x 2) -
      (f 1 - f 2) * (x i + x j) = E → w E < N * w (f 1 - f 2) →
      w (f i - f j - (f 1 - f 2) / (x 1 + x 2) * (x i + x j)) <
        w ((f 1 - f 2) / (x 1 + x 2) * (x i + x j)) := by
    intro i j hij E hE w076789
    have hT : f i - f j - (f 1 - f 2) / (x 1 + x 2) * (x i + x j) = E / (x 1 + x 2) := by
      rw [← hE]
      field_simp
    rw [hT, map_div₀, map_mul, map_div₀, h12, hij, div_mul_cancel₀ _ hN, div_lt_iff₀ w128625,
      mul_comm]
    exact w076789
  have hc : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  intro i j hi hj hij
  simp only [hom]
  rcases hc i with rfl | rfl | rfl | rfl <;> rcases hc j with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hi | exact absurd rfl hj | exact absurd rfl hij | skip
  ·
    refine key 1 2 h12 0 (by ring) ?_
    rw [map_zero]
    exact hNM
  ·
    refine key 1 3 h13 _ (by linear_combination hf + (-f 1 + f 2 - f 3) * hx)
      (w887021 _ _ hA (w694981 _ w400025))
  ·
    have e : x 2 + x 1 = x 1 + x 2 := add_comm _ _
    refine key 2 1 (e ▸ h12) (-(2 * ((f 1 - f 2) * (x 1 + x 2)))) (by ring) ?_
    rw [Valuation.map_neg]
    exact w694981 _ (hle _ h12)
  ·
    exact key 2 3 h23 _ (by linear_combination hf + (-f 1 + f 2 - f 3) * hx) hA
  ·
    have e : x 3 + x 1 = x 1 + x 3 := add_comm _ _
    refine key 3 1 (e ▸ h13)
      (-(x 0 * (f 1 - f 2) - x 0 * (f 0 - f 3) + 2 * (x 2 * (f 1 - f 2))) -
        2 * ((f 1 - f 2) * (x 1 + x 3)))
      (by linear_combination -hf + (f 1 - f 2 + f 3) * hx) ?_
    refine w313001 _ _ ?_ (w694981 _ (hle _ h13))
    rw [Valuation.map_neg]
    exact w887021 _ _ hA (w694981 _ w400025)
  ·
    have e : x 3 + x 2 = x 2 + x 3 := add_comm _ _
    refine key 3 2 (e ▸ h23)
      (-(x 0 * (f 1 - f 2) - x 0 * (f 0 - f 3)) - 2 * ((f 1 - f 2) * (x 2 + x 3)))
      (by linear_combination -hf + (f 1 - f 2 + f 3) * hx) ?_
    refine w313001 _ _ ?_ (w694981 _ (hle _ h23))
    rw [Valuation.map_neg]
    exact hA

theorem w334902 {s X N M : Γ} (hs : s < N) (h : s * X ^ 7 < N * M ^ 7) :
    s * X < N * M := by
  by_contra hc
  rw [not_lt] at hc
  have hN : 0 < N := lt_of_le_of_lt zero_le hs
  have h1 : (N * M) ^ 7 ≤ s ^ 6 * (s * X ^ 7) := by
    calc (N * M) ^ 7 ≤ (s * X) ^ 7 := pow_le_pow_left' hc 7
      _ = s ^ 6 * (s * X ^ 7) := by rw [mul_pow, pow_succ, mul_assoc]
  have h2 : s ^ 6 * (s * X ^ 7) ≤ N ^ 6 * (s * X ^ 7) :=
    mul_le_mul' (pow_le_pow_left' hs.le 6) le_rfl
  have h3 : N ^ 6 * (s * X ^ 7) < N ^ 6 * (N * M ^ 7) := mul_lt_mul_of_pos_left h (pow_pos hN 6)
  have h4 : N ^ 6 * (N * M ^ 7) = (N * M) ^ 7 := by rw [mul_pow, pow_succ N 6, mul_assoc]
  exact lt_irrefl _ (h4 ▸ h1.trans_lt (h2.trans_lt h3))

theorem w699026 : ∀ a b c d x : Fin 4, b ≠ a → c ≠ a → d ≠ a → b ≠ c → b ≠ d →
    c ≠ d → x = a ∨ x = b ∨ x = c ∨ x = d := by
  decide

theorem w961972 : ∀ a : Fin 4, ∃ b c : Fin 4, b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  decide

theorem w493551 : ∀ a b c : Fin 4, b ≠ a → c ≠ a → b ≠ c →
    ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  decide

theorem w223889 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (k : Fin 4) :
    pp D w u k k = 0 := by
  simp [pp, v407895, div_self (hu k)]

theorem w249310 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) (h2 : w 2 < 1) (a : Fin 4)
    (w491845 : ∀ k, k ≠ a → w (u k) = n746359 w u) (ha : w (u a) < n746359 w u)
    (hp : ∀ j, j ≠ a → pp D w u a j < f670928 D w u) :
    ∃ η, ∀ k l : Fin 4, k ≠ l → w (u k) = n746359 w u → w (u l) = n746359 w u →
      w (v407895 D (u k / u l) - η * (u k + u l)) < w (η * (u k + u l)) := by
  have w713276 := hu.ne
  have hN : n746359 w u ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le ha)
  have w128625 : 0 < n746359 w u := pos_iff_ne_zero.mpr hN
  have hsn : (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
      p.1 ≠ a ∧ p.2 ≠ a ∧ p.1 ≠ p.2).Nonempty := by
    obtain ⟨w277002, c0, h1, h2, h3⟩ := w961972 a
    exact ⟨(w277002, c0), by simp [h1, h2, h3]⟩
  obtain ⟨⟨b, c⟩, hbc, hmax⟩ := Finset.exists_max_image _
    (fun p : Fin 4 × Fin 4 => w (v407895 D (u p.1 / u p.2))) hsn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbc hmax
  obtain ⟨hba, hca, hbc⟩ := hbc
  obtain ⟨d, hda, hdb, hdc⟩ := w493551 a b c hba hca hbc
  have hep : 0 < f670928 D w u := by
    obtain ⟨i, j, hij⟩ := hu.w727026
    have w424390 : v407895 D (u i / u j) ≠ 0 := div_ne_zero hij (div_ne_zero (w713276 i) (w713276 j))
    have hpp : pp D w u i j ≠ 0 := by
      rw [pp]
      exact div_ne_zero ((w.ne_zero_iff).mpr
        (mul_ne_zero (mul_ne_zero (w713276 i) (w713276 j)) (pow_ne_zero 7 w424390))) (pow_ne_zero 2 hN)
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpp)
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j)))
  obtain ⟨⟨i, j⟩, -, hij⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have hij' : f670928 D w u = pp D w u i j := hij
  have hia : i ≠ a := by
    rintro rfl
    by_cases hj : j = i
    · subst hj
      rw [w223889 D w u w713276] at hij'
      exact hep.ne' hij'
    · exact (hp j hj).ne hij'.symm
  have w110581 : j ≠ a := by
    rintro rfl
    rw [w038667 D w u w713276] at hij'
    exact (hp i hia).ne hij'.symm
  have hii : i ≠ j := by
    rintro rfl
    rw [w223889 D w u w713276] at hij'
    exact hep.ne' hij'
  have hfp : ∀ k l, k ≠ a → l ≠ a → pp D w u k l = w (v407895 D (u k / u l)) ^ 7 := by
    intro k l hk hl
    rw [pp, map_mul, map_mul, map_pow, w491845 k hk, w491845 l hl, ← pow_two, mul_div_cancel_left₀ _
      (pow_ne_zero 2 hN)]
  have hle : f670928 D w u ≤ w (v407895 D (u b / u c)) ^ 7 := by
    rw [hij', hfp i j hia w110581]
    exact pow_le_pow_left' (hmax (i, j) ⟨hia, w110581, hii⟩) 7
  have hM : v407895 D (u b / u c) ≠ 0 := by
    intro h
    rw [h, map_zero, zero_pow (by norm_num)] at hle
    exact hep.ne' (le_antisymm hle zero_le)
  have hsum : u a + u b + u c + u d = 0 := by
    have hU : (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact w699026 a b c d x hba hca hda hbc hdb.symm hdc.symm
    have := hu.eq
    rw [hU, Finset.sum_insert (by simp [hba.symm, hca.symm, hda.symm]),
      Finset.sum_insert (by simp [hbc, hdb.symm]), Finset.sum_insert (by simp [hdc.symm]),
      Finset.sum_singleton] at this
    linear_combination this
  have hpd : w (u a * v407895 D (u a / u d)) < n746359 w u * w (v407895 D (u b / u c)) := by
    have h1 := (hp d hda).trans_le hle
    rw [pp, map_mul, map_mul, map_pow, w491845 d hda, div_lt_iff₀ (pow_pos w128625 2)] at h1
    rw [map_mul]
    refine w334902 ha ?_
    refine (mul_lt_mul_iff_of_pos_right w128625).mp ?_
    calc w (u a) * w (v407895 D (u a / u d)) ^ 7 * n746359 w u
        = w (u a) * n746359 w u * w (v407895 D (u a / u d)) ^ 7 := by
          ac_rfl
      _ < w (v407895 D (u b / u c)) ^ 7 * n746359 w u ^ 2 := h1
      _ = n746359 w u * w (v407895 D (u b / u c)) ^ 7 * n746359 w u := by
          rw [pow_two]
          ac_rfl
  have core := w535606 D w h2 ![u a, u b, u c, u d] (n746359 w u) hsum
    (fun i => by fin_cases i <;> simp [w713276]) ha (w491845 b hba) (w491845 c hca) (w491845 d hda)
    hM hpd
  refine ⟨v407895 D (u b / u c) / (u b + u c), fun k l w794563 hk hl => ?_⟩
  have hka : k ≠ a := fun h => (h ▸ ha).ne hk
  have hla : l ≠ a := fun h => (h ▸ ha).ne hl
  rcases w699026 a b c d k hba hca hda hbc hdb.symm hdc.symm with hk | hk | hk | hk <;>
    rcases w699026 a b c d l hba hca hda hbc hdb.symm hdc.symm with
      hl | hl | hl | hl <;>
    first
    | exact absurd hk hka
    | exact absurd hl hla
    | exact absurd (hk.trans hl.symm) w794563
    | (rw [hk, hl]; simpa using core 1 2 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 1 3 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 2 1 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 2 3 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 3 1 (by decide) (by decide) (by decide))
    | (rw [hk, hl]; simpa using core 3 2 (by decide) (by decide) (by decide))

theorem w183778 {s N Y Z : Γ} (hs : s < N) (w512847 : 0 < s * Z ^ 7)
    (h : N * Y ≤ s * Z) : N * Y ^ 7 < s * Z ^ 7 := by
  have hN : 0 < N := lt_of_le_of_lt zero_le hs
  have w911673 : s ^ 6 < N ^ 6 := (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mpr hs
  have h1 : N ^ 6 * (N * Y ^ 7) ≤ s ^ 6 * (s * Z ^ 7) := by
    calc N ^ 6 * (N * Y ^ 7) = (N * Y) ^ 7 := by rw [mul_pow, pow_succ N 6, mul_assoc]
      _ ≤ (s * Z) ^ 7 := pow_le_pow_left' h 7
      _ = s ^ 6 * (s * Z ^ 7) := by rw [mul_pow, pow_succ, mul_assoc]
  have h2 : s ^ 6 * (s * Z ^ 7) < N ^ 6 * (s * Z ^ 7) := mul_lt_mul_of_pos_right w911673 w512847
  exact lt_of_mul_lt_mul_left (h1.trans_lt h2) zero_le

theorem w167692 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (x : Fin 4 → F) (N E : Γ)
    (hx : x 0 + x 1 + x 2 + x 3 = 0) (w713276 : ∀ i, x i ≠ 0)
    (h0 : w (x 0) < N) (h1 : w (x 1) < N) (h2 : w (x 2) = N) (h3 : w (x 3) = N)
    (hE : 0 < E) (hle : ∀ i j, w (x i * x j * v407895 D (x i / x j) ^ 7) ≤ E * N ^ 2) :
    w (x 0 * x 1 * v407895 D (x 0 / x 1) ^ 7) < E * N ^ 2 ∧
      w (x 2 * x 3 * v407895 D (x 2 / x 3) ^ 7) < E * N ^ 2 := by
  set f : Fin 4 → F := fun i => D (x i) / x i with w388461
  have hom : ∀ i j, v407895 D (x i / x j) = f i - f j := by
    intro i j
    have hi := w713276 i
    have hj := w713276 j
    simp only [v407895, w388461, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    try ring
  have hxf : ∀ i, x i * f i = D (x i) := fun i => by
    simp only [w388461]
    field_simp [w713276 i]
  have hf : x 0 * f 0 + x 1 * f 1 + x 2 * f 2 + x 3 * f 3 = 0 := by
    rw [hxf, hxf, hxf, hxf, ← map_add, ← map_add, ← map_add, hx, map_zero]
  have hN : 0 < N := lt_of_le_of_lt zero_le h0
  have w530810 : 0 < E * N ^ 2 := mul_pos hE (pow_pos hN 2)
  have hrel : x 3 * (f 3 - f 2) = -(x 0 * (f 0 - f 2) + x 1 * (f 1 - f 2)) := by
    linear_combination hf - f 2 * hx
  have w167635 : ∀ t : Fin 4, w (x t * x 2 * v407895 D (x t / x 2) ^ 7) =
      w (x t) * N * w (f t - f 2) ^ 7 := fun t => by
    rw [hom, map_mul, map_mul, map_pow, h2]
  simp only [hom] at hle ⊢
  constructor
  ·
    have hsub : f 0 - f 1 = (f 0 - f 2) - (f 1 - f 2) := by ring
    have w978027 : w (f 0 - f 1) ≤ max (w (f 0 - f 2)) (w (f 1 - f 2)) := by
      rw [hsub, sub_eq_add_neg]
      refine (w.map_add _ _).trans ?_
      rw [Valuation.map_neg]
    have key : ∀ t s : Fin 4, w (x t) < N → w (x s) < N → w (x 0) * w (x 1) = w (x t) * w (x s) →
        w (f 0 - f 1) ≤ w (f t - f 2) →
        w (x 0 * x 1 * (f 0 - f 1) ^ 7) < E * N ^ 2 := by
      intro t s ht hs he hft
      rw [map_mul, map_mul, map_pow, he]
      by_cases hz : w (x t) * w (f t - f 2) ^ 7 = 0
      · have : w (f t - f 2) = 0 := by
          rcases mul_eq_zero.mp hz with h | h
          · exact absurd h (by simpa using w713276 t)
          · exact pow_eq_zero_iff (by norm_num) |>.mp h
        have w918091 : w (f 0 - f 1) = 0 := le_antisymm (hft.trans this.le) zero_le
        rw [w918091, zero_pow (by norm_num), mul_zero]
        exact w530810
      calc w (x t) * w (x s) * w (f 0 - f 1) ^ 7 ≤ w (x t) * w (x s) * w (f t - f 2) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hft 7)
        _ = w (x s) * (w (x t) * w (f t - f 2) ^ 7) := by ac_rfl
        _ < N * (w (x t) * w (f t - f 2) ^ 7) :=
            mul_lt_mul_of_pos_right hs (pos_iff_ne_zero.mpr hz)
        _ = w (x t) * N * w (f t - f 2) ^ 7 := by ac_rfl
        _ ≤ E * N ^ 2 := (w167635 t).symm.le.trans (hom t 2 ▸ hle t 2)
    rcases le_total (w (f 0 - f 2)) (w (f 1 - f 2)) with h | h
    · exact key 1 0 h1 h0 (mul_comm _ _) (w978027.trans (max_le h le_rfl))
    · exact key 0 1 h0 h1 rfl (w978027.trans (max_le le_rfl h))
  ·
    have w978027 : w (x 3 * (f 3 - f 2)) ≤
        max (w (x 0 * (f 0 - f 2))) (w (x 1 * (f 1 - f 2))) := by
      rw [hrel, Valuation.map_neg]
      exact w.map_add _ _
    have h23 : w (x 2 * x 3 * (f 2 - f 3) ^ 7) = N * (N * w (f 3 - f 2) ^ 7) := by
      rw [map_mul, map_mul, map_pow, h2, h3, ← Valuation.map_neg, neg_sub, mul_assoc]
    have key : ∀ t : Fin 4, w (x t) < N → w (x 3 * (f 3 - f 2)) ≤ w (x t * (f t - f 2)) →
        w (x 2 * x 3 * (f 2 - f 3) ^ 7) < E * N ^ 2 := by
      intro t ht hle'
      rw [map_mul, map_mul, h3] at hle'
      rw [h23]
      by_cases hz : w (x t) * w (f t - f 2) ^ 7 = 0
      · have hz' : w (x t) * w (f t - f 2) = 0 := by
          rcases mul_eq_zero.mp hz with h | h
          · rw [h, zero_mul]
          · rw [pow_eq_zero_iff (by norm_num) |>.mp h, mul_zero]
        have : w (f 3 - f 2) = 0 := by
          rw [hz'] at hle'
          rcases mul_eq_zero.mp (le_antisymm hle' zero_le) with h | h
          · exact absurd h hN.ne'
          · exact h
        rw [this, zero_pow (by norm_num), mul_zero, mul_zero]
        exact w530810
      have hs := w183778 ht (pos_iff_ne_zero.mpr hz) hle'
      calc N * (N * w (f 3 - f 2) ^ 7) < N * (w (x t) * w (f t - f 2) ^ 7) :=
            mul_lt_mul_of_pos_left hs hN
        _ = w (x t) * N * w (f t - f 2) ^ 7 := by ac_rfl
        _ ≤ E * N ^ 2 := (w167635 t).symm.le.trans (hom t 2 ▸ hle t 2)
    rcases le_total (w (x 0 * (f 0 - f 2))) (w (x 1 * (f 1 - f 2))) with h | h
    · exact key 1 h1 (w978027.trans (max_le h le_rfl))
    · exact key 0 h0 (w978027.trans (max_le le_rfl h))

theorem w588742 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun j => w (u j)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    simpa using Finset.le_sup (f := fun j => w ((u ∘ σ) j)) (Finset.mem_univ (σ.symm i))

theorem w180688 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 3) (x y : Fin 4) :
    pp D w (w694462 i u) x y = pp D w u (swap 1 i.succ x) (swap 1 i.succ y) := by
  unfold w694462
  rw [pp, w588742]
  rfl

theorem w085490 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) :
    0 < f670928 D w u := by
  have w713276 := hu.ne
  have hN : n746359 w u ≠ 0 := by
    intro h
    have := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    rw [show Finset.univ.sup (fun i => w (u i)) = n746359 w u from rfl, h] at this
    exact (w.ne_zero_iff.mpr (w713276 0)) (le_antisymm this zero_le)
  obtain ⟨i, j, hij⟩ := hu.w727026
  have w424390 : v407895 D (u i / u j) ≠ 0 := div_ne_zero hij (div_ne_zero (w713276 i) (w713276 j))
  have hpp : pp D w u i j ≠ 0 := by
    rw [pp]
    exact div_ne_zero ((w.ne_zero_iff).mpr
      (mul_ne_zero (mul_ne_zero (w713276 i) (w713276 j)) (pow_ne_zero 7 w424390))) (pow_ne_zero 2 hN)
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpp)
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j)))

theorem w322886 : ∀ a b : Fin 4, a ≠ b → ∃ c d : Fin 4, c ≠ a ∧ d ≠ a ∧ c ≠ b ∧
    d ≠ b ∧ c ≠ d := by
  decide

theorem w567757 : ∀ a b c d : Fin 4, b ≠ a → c ≠ a → d ≠ a → b ≠ c → b ≠ d →
    c ≠ d → ∃ i : Fin 3,
      (swap 1 i.succ 0 = a ∧ swap 1 i.succ 1 = b ∨ swap 1 i.succ 0 = b ∧ swap 1 i.succ 1 = a ∨
        swap 1 i.succ 0 = c ∧ swap 1 i.succ 1 = d ∨ swap 1 i.succ 0 = d ∧ swap 1 i.succ 1 = c) ∧
      (swap 1 i.succ 2 = a ∧ swap 1 i.succ 3 = b ∨ swap 1 i.succ 2 = b ∧ swap 1 i.succ 3 = a ∨
        swap 1 i.succ 2 = c ∧ swap 1 i.succ 3 = d ∨ swap 1 i.succ 2 = d ∧ swap 1 i.succ 3 = c) := by
  decide

theorem w813853 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) (w512847 : ¬ w381277 D w u) {a b : Fin 4}
    (hab : a ≠ b) (ha : w (u a) < n746359 w u) (hb : w (u b) < n746359 w u) : False := by
  have w713276 := hu.ne
  have w128625 : 0 < n746359 w u := lt_of_le_of_lt zero_le ha
  have hle : ∀ k, w (u k) ≤ n746359 w u := fun k =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  obtain ⟨c, d, hca, hda, hcb, hdb, hcd⟩ := w322886 a b hab
  have hsum : u a + u b + u c + u d = 0 := by
    have hU : (Finset.univ : Finset (Fin 4)) = {a, b, c, d} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact w699026 a b c d x hab.symm hca hda hcb.symm hdb.symm hcd
    have := hu.eq
    rw [hU, Finset.sum_insert (by simp [hab, hca.symm, hda.symm]),
      Finset.sum_insert (by simp [hcb.symm, hdb.symm]), Finset.sum_insert (by simp [hcd]),
      Finset.sum_singleton] at this
    linear_combination this
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hm' : n746359 w u = w (u m) := hm
  have w264725 : ¬ (w (u c) < n746359 w u ∧ w (u d) < n746359 w u) := by
    rintro ⟨hc, hd⟩
    rcases w699026 a b c d m hab.symm hca hda hcb.symm hdb.symm hcd with
      rfl | rfl | rfl | rfl
    · exact ha.ne hm'.symm
    · exact hb.ne hm'.symm
    · exact hc.ne hm'.symm
    · exact hd.ne hm'.symm
  have hc : w (u c) = n746359 w u := by
    refine le_antisymm (hle c) (not_lt.mp fun hc => w264725 ⟨hc, ?_⟩)
    have e : u d = -(u a + u b + u c) := by linear_combination hsum
    rw [e, Valuation.map_neg]
    exact w.map_add_lt (w.map_add_lt ha hb) hc
  have hd : w (u d) = n746359 w u := by
    refine le_antisymm (hle d) (not_lt.mp fun hd => w264725 ⟨?_, hd⟩)
    have e : u c = -(u a + u b + u d) := by linear_combination hsum
    rw [e, Valuation.map_neg]
    exact w.map_add_lt (w.map_add_lt ha hb) hd
  have hep := w085490 D u hu w
  have w458920 : ∀ p q : Fin 4, w (u p * u q * v407895 D (u p / u q) ^ 7) ≤ f670928 D w u * n746359 w u ^ 2 :=
    fun p q => (div_le_iff₀ (pow_pos w128625 2)).mp
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (p, q)))
  obtain ⟨hAB, hCD⟩ := w167692 D w (u ∘ ![a, b, c, d]) (n746359 w u) (f670928 D w u)
    (by simpa using hsum) (fun i => w713276 _) (by simpa using ha) (by simpa using hb)
    (by simpa using hc) (by simpa using hd) hep (fun i j => w458920 _ _)
  have hAB' : pp D w u a b < f670928 D w u := by
    rw [pp, div_lt_iff₀ (pow_pos w128625 2)]
    simpa using hAB
  have w290634 : pp D w u c d < f670928 D w u := by
    rw [pp, div_lt_iff₀ (pow_pos w128625 2)]
    simpa using hCD
  have hP : ∀ x y : Fin 4, (x = a ∧ y = b ∨ x = b ∧ y = a ∨ x = c ∧ y = d ∨ x = d ∧ y = c) →
      pp D w u x y < f670928 D w u := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hAB'
    · rw [w038667 D w u w713276]
      exact hAB'
    · exact w290634
    · rw [w038667 D w u w713276]
      exact w290634
  obtain ⟨i, w254759, h23⟩ := w567757 a b c d hab.symm hca hda hcb.symm hdb.symm hcd
  refine w512847 ⟨i, ?_⟩
  show max (pp D w (w694462 i u) 0 1) (pp D w (w694462 i u) 2 3) < f670928 D w u
  rw [w180688, w180688]
  exact max_lt (hP _ _ w254759) (hP _ _ h23)

theorem w387761 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (ρ : Perm (Fin 4)) (x y : Fin 4) :
    pp D w (u ∘ ρ) x y = pp D w u (ρ x) (ρ y) := by
  rw [pp, w588742]
  rfl

theorem w271395 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (ρ : Perm (Fin 4)) :
    f670928 D w (u ∘ ρ) = f670928 D w u := by
  unfold f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w387761]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (ρ c.1, ρ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ ρ) c.1 c.2)
      (Finset.mem_univ (ρ.symm c.1, ρ.symm c.2))
    simpa [w387761] using this

theorem w934227 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ)
    (w512847 : ¬ w381277 D w u) (ρ : Perm (Fin 4)) : ¬ o153732 D w (u ∘ ρ) < f670928 D w u := by
  intro h
  have w713276 := hu.ne
  have w254759 : pp D w u (ρ 0) (ρ 1) < f670928 D w u :=
    lt_of_le_of_lt (by rw [← w387761]; exact le_max_left _ _) h
  have h23 : pp D w u (ρ 2) (ρ 3) < f670928 D w u :=
    lt_of_le_of_lt (by rw [← w387761]; exact le_max_right _ _) h
  have hP : ∀ x y : Fin 4, (x = ρ 0 ∧ y = ρ 1 ∨ x = ρ 1 ∧ y = ρ 0 ∨ x = ρ 2 ∧ y = ρ 3 ∨
      x = ρ 3 ∧ y = ρ 2) → pp D w u x y < f670928 D w u := by
    rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact w254759
    · rw [w038667 D w u w713276]
      exact w254759
    · exact h23
    · rw [w038667 D w u w713276]
      exact h23
  have hinj : ∀ x y : Fin 4, x ≠ y → ρ x ≠ ρ y := fun x y h => ρ.injective.ne h
  obtain ⟨i, w791923, w733159⟩ := w567757 (ρ 0) (ρ 1) (ρ 2) (ρ 3) (hinj 1 0 (by decide))
    (hinj 2 0 (by decide)) (hinj 3 0 (by decide)) (hinj 1 2 (by decide)) (hinj 1 3 (by decide))
    (hinj 2 3 (by decide))
  refine w512847 ⟨i, ?_⟩
  show max (pp D w (w694462 i u) 0 1) (pp D w (w694462 i u) 2 3) < f670928 D w u
  rw [w180688, w180688]
  exact max_lt (hP _ _ w791923) (hP _ _ w733159)

theorem w167191 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (δ : F → F)
    (w512847 : ¬ w381277 D w u) (w513829 : ∀ k, w648164 D w δ (u ∘ swap 0 k) ≤ f670928 D w u) :
    w492462 D w δ u = f670928 D w u ^ 14 := by
  unfold w492462
  rw [dif_neg w512847, max_eq_left (Finset.sup_le fun k _ => w513829 k)]

theorem w122689 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) (δ q : F → F)
    (w285542 : w135607 D w δ q u) (w512847 : ¬ w381277 D w u) (w513829 : ∀ k, w648164 D w δ (u ∘ swap 0 k) ≤ f670928 D w u)
    (σ : Perm (Fin 4)) (hσ : w (u (σ 0)) = n746359 w u) :
    w ((∏ i, u i) ^ 2 * v674267 D δ q (u ∘ σ) ^ 7) < f670928 D w u ^ 2 * n746359 w u ^ 8 := by
  have w713276 := hu.ne
  have hN : 0 < n746359 w u := by
    rw [← hσ]
    exact pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr (w713276 _))
  have hIs : w293445 D w δ q (u ∘ σ) (v674267 D δ q (u ∘ σ) / (u ∘ σ) 0) := by
    refine Or.inr ⟨fun i hN' => ?_, Or.inl ⟨by rw [w588742]; exact hσ, rfl⟩⟩
    have h1 := hN'.1
    have e : w694462 i (u ∘ σ) = u ∘ ⇑(σ * swap 1 i.succ) := rfl
    rw [e, w271395] at h1
    exact w934227 D u hu w w512847 _ h1
  have hl := w285542 σ _ hIs
  rw [w167191 D u w δ w512847 w513829, v885041, show f670928 D w u ^ 14 = (f670928 D w u ^ 2) ^ 7 by
    rw [← pow_mul]] at hl
  have hl' := (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hl
  have w728137 : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
  rw [w728137] at hl'
  have hu0 : w ((u ∘ σ) 0) = n746359 w u := hσ
  have e2 : (∏ i, u i) ^ 2 * (v674267 D δ q (u ∘ σ) / (u ∘ σ) 0) ^ 7 / (u ∘ σ) 0 =
      (∏ i, u i) ^ 2 * v674267 D δ q (u ∘ σ) ^ 7 / (u ∘ σ) 0 ^ 8 := by
    have := w713276 (σ 0)
    simp only [Function.comp_apply]
    field_simp
  rw [e2, map_div₀, map_pow, hu0, div_lt_iff₀ (pow_pos hN 8)] at hl'
  exact hl'

def w586429 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (A B C : F) : F :=
  δ A / A * v407895 D B - δ B / B * v407895 D A + δ B / B * v407895 D C - δ C / C * v407895 D B +
    δ C / C * v407895 D A - δ A / A * v407895 D C

theorem w936398 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : v090508 2 w δ) (h2 : w 2 ≠ 0)
    {A B C : F} (w671926 : A ≠ 0) (hB0 : B ≠ 0) (w819175 : C ≠ 0) :
    w (w403562 D δ (A / C) (B / C) - w586429 D δ A B C / 2) ≤
      max (w (v407895 D (A / C))) (w (v407895 D (B / C))) := by
  have w739633 : (2 : F) ≠ 0 := fun h => h2 (by rw [h, map_zero])
  set w926895 := δ A - A / C * δ C - C * δ (A / C) with w521698
  set E2 := δ B - B / C * δ C - C * δ (B / C) with w923551
  have w400209 : w w926895 ≤ w 2 * w A := by
    have := hA.mul (A / C) C
    rw [div_mul_cancel₀ A w819175, map_div₀, div_mul_cancel₀ _ ((w.ne_zero_iff).mpr w819175)] at this
    simpa [w521698] using this
  have w238992 : w E2 ≤ w 2 * w B := by
    have := hA.mul (B / C) C
    rw [div_mul_cancel₀ B w819175, map_div₀, div_mul_cancel₀ _ ((w.ne_zero_iff).mpr w819175)] at this
    simpa [w923551] using this
  have w759487 : w403562 D δ (A / C) (B / C) - w586429 D δ A B C / 2 =
      (-(w926895 / A) * v407895 D (B / C) + E2 / B * v407895 D (A / C)) / 2 := by
    have w143579 : δ (A / C) = (δ A - A / C * δ C - w926895) / C := by
      rw [w521698]
      field_simp
      ring
    have w600512 : δ (B / C) = (δ B - B / C * δ C - E2) / C := by
      rw [w923551]
      field_simp
      ring
    simp only [w403562, symbol, w586429, v407895, Derivation.leibniz_div, smul_eq_mul, w143579, w600512]
    field_simp
    ring
  rw [w759487, map_div₀, div_le_iff₀ (pos_iff_ne_zero.mpr h2)]
  refine (w.map_add _ _).trans (max_le ?_ ?_)
  · rw [map_mul, Valuation.map_neg, map_div₀]
    calc w w926895 / w A * w (v407895 D (B / C)) ≤ w 2 * w (v407895 D (B / C)) := by
          gcongr
          rw [div_le_iff₀ (pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr w671926))]
          exact w400209
      _ ≤ max (w (v407895 D (A / C))) (w (v407895 D (B / C))) * w 2 := by
          rw [mul_comm]
          gcongr
          exact le_max_right _ _
  · rw [map_mul, map_div₀]
    calc w E2 / w B * w (v407895 D (A / C)) ≤ w 2 * w (v407895 D (A / C)) := by
          gcongr
          rw [div_le_iff₀ (pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr hB0))]
          exact w238992
      _ ≤ max (w (v407895 D (A / C))) (w (v407895 D (B / C))) * w 2 := by
          rw [mul_comm]
          gcongr
          exact le_max_left _ _

theorem w444195 : ∀ m p a j : Fin 4, p ≠ m → a ≠ m → j ≠ m → p ≠ a → p ≠ j →
    a ≠ j →
    (swap 0 m 1 = p ∧ swap 0 m 2 = a ∧ swap 0 m 3 = j) ∨
    (swap 0 m 1 = a ∧ swap 0 m 2 = j ∧ swap 0 m 3 = p) ∨
    (swap 0 m 1 = j ∧ swap 0 m 2 = p ∧ swap 0 m 3 = a) ∨
    (swap 0 m 1 = a ∧ swap 0 m 2 = p ∧ swap 0 m 3 = j) ∨
    (swap 0 m 1 = p ∧ swap 0 m 2 = j ∧ swap 0 m 3 = a) ∨
    (swap 0 m 1 = j ∧ swap 0 m 2 = a ∧ swap 0 m 3 = p) := by
  decide

theorem w710390 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : v090508 2 w δ) (h2 : w 2 ≠ 0)
    (u : Fin 4 → F) (w713276 : ∀ i, u i ≠ 0) (Ω : Γ) (w976298 : ∀ x y, w (v407895 D (u x / u y)) ≤ Ω)
    (m p a j : Fin 4) (w527694 : p ≠ m) (ham : a ≠ m) (hjm : j ≠ m) (hpa : p ≠ a) (hpj : p ≠ j)
    (haj : a ≠ j)
    (hjk : w (w403562 D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ≤ Ω) :
    w (w403562 D δ (u p / u j) (u a / u j)) ≤ Ω := by
  have w117673 : ∀ A B C : Fin 4, w (w403562 D δ (u A / u C) (u B / u C)) ≤ Ω →
      w (w586429 D δ (u A) (u B) (u C) / 2) ≤ Ω := by
    intro A B C hj
    have hn := w936398 D w δ hA h2 (w713276 A) (w713276 B) (w713276 C)
    have e : w586429 D δ (u A) (u B) (u C) / 2 = w403562 D δ (u A / u C) (u B / u C) -
        (w403562 D δ (u A / u C) (u B / u C) - w586429 D δ (u A) (u B) (u C) / 2) := by ring
    rw [e]
    refine (w.map_sub _ _).trans (max_le hj (hn.trans (max_le (w976298 _ _) (w976298 _ _))))
  have hw : ∀ x : F, w (-x / 2) = w (x / 2) := fun x => by rw [neg_div, Valuation.map_neg]
  have hΦ : w (w586429 D δ (u p) (u a) (u j) / 2) ≤ Ω := by
    rcases w444195 m p a j w527694 ham hjm hpa hpj haj with
      ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ | ⟨h1, h2', h3⟩ |
        ⟨h1, h2', h3⟩ <;>
      rw [h1, h2', h3] at hjk <;> have hh := w117673 _ _ _ hjk
    · exact hh
    · rwa [show w586429 D δ (u a) (u j) (u p) = w586429 D δ (u p) (u a) (u j) by
        unfold w586429; ring] at hh
    · rwa [show w586429 D δ (u j) (u p) (u a) = w586429 D δ (u p) (u a) (u j) by
        unfold w586429; ring] at hh
    · rwa [show w586429 D δ (u a) (u p) (u j) = -w586429 D δ (u p) (u a) (u j) by
        unfold w586429; ring, hw] at hh
    · rwa [show w586429 D δ (u p) (u j) (u a) = -w586429 D δ (u p) (u a) (u j) by
        unfold w586429; ring, hw] at hh
    · rwa [show w586429 D δ (u j) (u a) (u p) = -w586429 D δ (u p) (u a) (u j) by
        unfold w586429; ring, hw] at hh
  have hn := w936398 D w δ hA h2 (w713276 p) (w713276 a) (w713276 j)
  have e : w403562 D δ (u p / u j) (u a / u j) = w586429 D δ (u p) (u a) (u j) / 2 +
      (w403562 D δ (u p / u j) (u a / u j) - w586429 D δ (u p) (u a) (u j) / 2) := by ring
  rw [e]
  exact (w.map_add _ _).trans (max_le hΦ (hn.trans (max_le (w976298 _ _) (w976298 _ _))))

theorem w953208 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    v407895 D (h / g) = -v407895 D (g / h) := by
  simp only [v407895, Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

theorem w448196 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (σ : Perm (Fin 4)) :
    w897359 D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne _
  off i j h := hu.off _ _ (σ.injective.ne h)
  w727026 := by
    obtain ⟨i, j, h⟩ := hu.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w103162 : ∀ k l a j : Fin 4, k ≠ l → k ≠ a → k ≠ j → l ≠ a → l ≠ j → a ≠ j →
    ∀ x y : Fin 4, ![k, l, a, j] x = ![k, l, a, j] y → x = y := by
  intro k l a j h1 h2 h3 h4 h5 w911673 x y hxy
  fin_cases x <;> fin_cases y <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three] at hxy ⊢ <;>
    first | rfl | exact absurd hxy ‹_› | exact absurd hxy.symm ‹_›

theorem w498284 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (a : Fin 4)
    (w491845 : ∀ k, k ≠ a → w (u k) = n746359 w u) : w (∏ i, u i) = w (u a) * n746359 w u ^ 3 := by
  rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
  congr 1
  rw [Finset.prod_congr rfl fun k hk => w491845 k (Finset.ne_of_mem_erase hk), Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]

theorem w834246 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (N Ω : Γ)
    (h2 : w 2 < 1) (hN : 0 < N) (w976298 : 0 < Ω)
    (h0 : w (v 0) = N) (h1 : w (v 1) = N) (h3 : w (v 3) = N)
    (w703464 : w (v407895 D (v 2 / v 3)) = Ω) (w172052 : w (v407895 D (v 0 / v 1)) < Ω)
    (w878935 : w (v407895 D (v 1 / v 3)) ≤ Ω) (w711997 : w (v407895 D (v 0 / v 3)) ≤ Ω)
    (hj1 : w (w403562 D δ (v 1 / v 3) (v 2 / v 3)) ≤ Ω) (hj0 : w (w403562 D δ (v 0 / v 3) (v 2 / v 3)) ≤ Ω)
    (w420040 : w (v674267 D δ q v) < Ω ^ 2) (w767044 : w (v674267 D δ q (v ∘ swap 0 1)) < Ω ^ 2)
    (hK : w (v 1 ^ 2 * v674267 D δ q v + v 0 ^ 2 * v674267 D δ q (v ∘ swap 0 1) -
        v 0 * v 1 * v407895 D (v 2 / v 3) * w868153 D v) ≤
      w 2 * max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
        (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * v407895 D (v 2 / v 3))) ^ 2) :
    False := by
  have w152636 : w (w868153 D v) = Ω := by
    unfold w868153
    rw [w.map_add_eq_of_lt_right (w172052.trans_eq w703464.symm), w703464]
  have hP : w (v 0 * v 1 * v407895 D (v 2 / v 3) * w868153 D v) = (N * Ω) ^ 2 := by
    rw [map_mul, map_mul, map_mul, h0, h1, w703464, w152636, pow_two]
    ac_rfl
  have hX1 : w (v 1 ^ 2 * v674267 D δ q v) < (N * Ω) ^ 2 := by
    rw [map_mul, map_pow, h1, mul_pow]
    exact mul_lt_mul_of_pos_left w420040 (pow_pos hN 2)
  have w966046 : w (v 0 ^ 2 * v674267 D δ q (v ∘ swap 0 1)) < (N * Ω) ^ 2 := by
    rw [map_mul, map_pow, h0, mul_pow]
    exact mul_lt_mul_of_pos_left w767044 (pow_pos hN 2)
  have hLHS : w (v 1 ^ 2 * v674267 D δ q v + v 0 ^ 2 * v674267 D δ q (v ∘ swap 0 1) -
      v 0 * v 1 * v407895 D (v 2 / v 3) * w868153 D v) = (N * Ω) ^ 2 := by
    rw [Valuation.map_sub_eq_of_lt_right _ ((w.map_add_lt hX1 w966046).trans_eq hP.symm), hP]
  have hs1 : size D w δ (v 1 / v 3) (v 2 / v 3) ≤ Ω := max_le hj1 (max_le w878935 w703464.le)
  have hs0 : size D w δ (v 0 / v 3) (v 2 / v 3) ≤ Ω := max_le hj0 (max_le w711997 w703464.le)
  have hM : max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
      (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * v407895 D (v 2 / v 3))) ≤ N * Ω := by
    refine max_le (max_le ?_ ?_) ?_
    · rw [h1]
      exact mul_le_mul' le_rfl hs1
    · rw [h0]
      exact mul_le_mul' le_rfl hs0
    · rw [map_mul, h3, w703464]
  have hlt : w 2 * max (max (w (v 1) * size D w δ (v 1 / v 3) (v 2 / v 3))
      (w (v 0) * size D w δ (v 0 / v 3) (v 2 / v 3))) (w (v 3 * v407895 D (v 2 / v 3))) ^ 2 <
      (N * Ω) ^ 2 :=
    calc _ ≤ w 2 * (N * Ω) ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left' hM 2)
      _ < 1 * (N * Ω) ^ 2 := mul_lt_mul_of_pos_right h2 (pow_pos (mul_pos hN w976298) 2)
      _ = (N * Ω) ^ 2 := one_mul _
  rw [hLHS] at hK
  exact absurd hK (not_le.mpr hlt)

theorem w680157 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hA : v090508 2 w δ) (hF : w702175 w δ q)
    (w285542 : w135607 D w δ q u) (w512847 : ¬ w381277 D w u)
    (w513829 : ∀ k, w648164 D w δ (u ∘ swap 0 k) ≤ f670928 D w u) (a : Fin 4)
    (w491845 : ∀ k, k ≠ a → w (u k) = n746359 w u) (ha : w (u a) < n746359 w u) (j : Fin 4)
    (hj : j ≠ a) : pp D w u a j < f670928 D w u := by
  have w713276 := hu.ne
  have hN : 0 < n746359 w u := lt_of_le_of_lt zero_le ha
  have hep := w085490 D u hu w
  have hua : 0 < w (u a) := pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr (w713276 a))
  have w279899 : (2 : F) ≠ 0 := by
    have := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at this
  have w376289 : w 2 ≠ 0 := (w.ne_zero_iff).mpr w279899
  obtain ⟨w541482, hjs, w848892⟩ := (Finset.univ.filter fun i : Fin 4 => i ≠ a).exists_max_image
    (fun i => w (v407895 D (u a / u i))) ⟨j, by simp [hj]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hjs w848892
  have hmono : ∀ i, i ≠ a → pp D w u a i ≤ pp D w u a w541482 := by
    intro i hi
    rw [pp, pp, div_le_iff₀ (pow_pos hN 2), div_mul_cancel₀ _ (pow_ne_zero 2 hN.ne')]
    rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, w491845 i hi, w491845 w541482 hjs]
    exact mul_le_mul' le_rfl (pow_le_pow_left' (w848892 i hi) 7)
  refine lt_of_le_of_lt (hmono j hj) ?_
  by_contra hcon
  rw [not_lt] at hcon
  set Ω := w (v407895 D (u a / u w541482)) with w960449
  have hE : f670928 D w u * n746359 w u ≤ w (u a) * Ω ^ 7 := by
    have h1 := hcon
    rw [pp, le_div_iff₀ (pow_pos hN 2), map_mul, map_mul, map_pow, w491845 w541482 hjs] at h1
    refine le_of_mul_le_mul_right ?_ hN
    calc f670928 D w u * n746359 w u * n746359 w u = f670928 D w u * n746359 w u ^ 2 := by rw [pow_two, mul_assoc]
      _ ≤ w (u a) * n746359 w u * Ω ^ 7 := h1
      _ = w (u a) * Ω ^ 7 * n746359 w u := by ac_rfl
  have w461513 : 0 < Ω := by
    refine pos_iff_ne_zero.mpr fun h0 => ?_
    rw [h0, zero_pow (by norm_num), mul_zero] at hE
    exact (mul_pos hep hN).ne' (le_antisymm hE zero_le)
  have hfp : ∀ k l, k ≠ a → l ≠ a → pp D w u k l = w (v407895 D (u k / u l)) ^ 7 := by
    intro k l hk hl
    rw [pp, map_mul, map_mul, map_pow, w491845 k hk, w491845 l hl, ← pow_two,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN.ne')]
  have w030216 : ∀ k l, k ≠ a → l ≠ a → w (v407895 D (u k / u l)) < Ω := by
    intro k l hk hl
    have h1 : w (v407895 D (u k / u l)) ^ 7 * n746359 w u < Ω ^ 7 * n746359 w u := by
      calc w (v407895 D (u k / u l)) ^ 7 * n746359 w u ≤ f670928 D w u * n746359 w u := by
            rw [← hfp k l hk hl]
            exact mul_le_mul' (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
              (Finset.mem_univ (k, l))) le_rfl
        _ ≤ w (u a) * Ω ^ 7 := hE
        _ < n746359 w u * Ω ^ 7 := mul_lt_mul_of_pos_right ha (pow_pos w461513 7)
        _ = Ω ^ 7 * n746359 w u := mul_comm _ _
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp
      (lt_of_mul_lt_mul_right h1 zero_le)
  have w772968 : ∀ x y, w (v407895 D (u x / u y)) ≤ Ω := by
    intro x y
    by_cases hx : x = a
    · by_cases hy : y = a
      · rw [hx, hy]
        simp [v407895, div_self (w713276 a)]
      · rw [hx]
        exact w848892 y hy
    · by_cases hy : y = a
      · rw [hy, w953208 D (w713276 a) (w713276 x), Valuation.map_neg]
        exact w848892 x hx
      · exact (w030216 x y hx hy).le
  obtain ⟨k, l, hka, hla, hkj, hlj, w794563⟩ := w322886 a w541482 (Ne.symm hjs)
  have w728137 := w498284 w u a w491845
  have w805601 : ∀ m, m ≠ a →
      w (w403562 D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ≤ Ω := by
    intro m hm
    have h1 := w513829 m
    rw [w648164, w588742, div_le_iff₀ (pow_pos hN 4), map_mul, map_pow,
      show ∏ i, (u ∘ swap 0 m) i = ∏ i, u i from Equiv.prod_comp _ u, w728137] at h1
    have h2' : w (w403562 D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ^ 7 *
        (w (u a) * n746359 w u ^ 3) ≤ Ω ^ 7 * (w (u a) * n746359 w u ^ 3) := by
      calc _ = w (u a) * n746359 w u ^ 3 *
            w (w403562 D δ (u (swap 0 m 1) / u (swap 0 m 3)) (u (swap 0 m 2) / u (swap 0 m 3))) ^ 7 :=
            mul_comm _ _
        _ ≤ f670928 D w u * n746359 w u ^ 4 := h1
        _ = f670928 D w u * n746359 w u * n746359 w u ^ 3 := by rw [pow_succ' _ 3, mul_assoc]
        _ ≤ w (u a) * Ω ^ 7 * n746359 w u ^ 3 := mul_le_mul' hE le_rfl
        _ = Ω ^ 7 * (w (u a) * n746359 w u ^ 3) := by ac_rfl
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp
      (le_of_mul_le_mul_right h2' (mul_pos hua (pow_pos hN 3)))
  have hjl := w710390 D w δ hA w376289 u w713276 Ω w772968 k l a w541482 w794563.symm hka.symm
    hkj.symm hla hlj (Ne.symm hjs) (w805601 k hka)
  have hjk := w710390 D w δ hA w376289 u w713276 Ω w772968 l k a w541482 w794563 hla.symm
    hlj.symm hka hkj (Ne.symm hjs) (w805601 l hla)
  have w513270 : ∀ σ : Perm (Fin 4), w (u (σ 0)) = n746359 w u → w (v674267 D δ q (u ∘ σ)) < Ω ^ 2 := by
    intro σ hσ
    have h1 := w122689 D u hu w δ q w285542 w512847 w513829 σ hσ
    rw [map_mul, map_pow, map_pow, w728137] at h1
    have h3 : w (v674267 D δ q (u ∘ σ)) ^ 7 * (w (u a) * n746359 w u ^ 3) ^ 2 <
        (Ω ^ 2) ^ 7 * (w (u a) * n746359 w u ^ 3) ^ 2 := by
      calc _ = (w (u a) * n746359 w u ^ 3) ^ 2 * w (v674267 D δ q (u ∘ σ)) ^ 7 := mul_comm _ _
        _ < f670928 D w u ^ 2 * n746359 w u ^ 8 := h1
        _ = (f670928 D w u * n746359 w u ^ 4) ^ 2 := by rw [mul_pow, ← pow_mul]
        _ ≤ (w (u a) * Ω ^ 7 * n746359 w u ^ 3) ^ 2 := by
            refine pow_le_pow_left' ?_ 2
            calc f670928 D w u * n746359 w u ^ 4 = f670928 D w u * n746359 w u * n746359 w u ^ 3 := by
                  rw [pow_succ' _ 3, mul_assoc]
              _ ≤ w (u a) * Ω ^ 7 * n746359 w u ^ 3 := mul_le_mul' hE le_rfl
        _ = (Ω ^ 2) ^ 7 * (w (u a) * n746359 w u ^ 3) ^ 2 := by
            rw [pow_right_comm, ← mul_pow]
            congr 1
            ac_rfl
    exact (pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)).mp
      (lt_of_mul_lt_mul_right h3 zero_le)
  have hi1 := w103162 k l a w541482 w794563 hka hkj hla hlj (Ne.symm hjs)
  have w264240 := w103162 l k a w541482 w794563.symm hla hlj hka hkj (Ne.symm hjs)
  set σ1 := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hi1) with hσ1
  set σ2 := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp w264240) with hσ2
  have e0 : (u ∘ σ1) 0 = u k := rfl
  have e1 : (u ∘ σ1) 1 = u l := rfl
  have e2 : (u ∘ σ1) 2 = u a := rfl
  have w694113 : (u ∘ σ1) 3 = u w541482 := rfl
  have w196119 : (u ∘ σ1) ∘ swap 0 1 = u ∘ σ2 := by
    funext i
    fin_cases i <;> rfl
  have hK := (hL.1.2.2.1 K F D (u ∘ σ1) (w448196 D u hu σ1) w δ q h2 hA hF
    (by rw [w588742, w694113]; exact w491845 w541482 hjs)).2
  rw [w196119] at hK
  refine w834246 D w δ q (u ∘ σ1) (n746359 w u) Ω h2 hN w461513
    (by rw [e0]; exact w491845 k hka) (by rw [e1]; exact w491845 l hla) (by rw [w694113]; exact w491845 w541482 hjs)
    (by rw [e2, w694113]) (by rw [e0, e1]; exact w030216 k l hka hla) (by rw [e1, w694113]; exact w772968 _ _)
    (by rw [e0, w694113]; exact w772968 _ _) (by rw [e1, e2, w694113]; exact hjl)
    (by rw [e0, e2, w694113]; exact hjk) (w513270 σ1 (w491845 k hka)) ?_ hK
  rw [w196119]
  exact w513270 σ2 (w491845 l hla)

theorem w071515 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hA : v090508 2 w δ) (hF : w702175 w δ q) (hw : ∀ g, w875373 (w g) = 0)
    (w285542 : w135607 D w δ q u) (w512847 : ¬ w381277 D w u) (hO : ¬ w831674 w u)
    (w513829 : ∀ k, w648164 D w δ (u ∘ swap 0 k) ≤ f670928 D w u) (w740289 : ¬ ∀ k, w (u k) = n746359 w u) :
    ∃ η, v088177 D w u η := by
  have hle : ∀ k, w (u k) ≤ n746359 w u := fun k =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  obtain ⟨a, ha⟩ : ∃ a, w (u a) < n746359 w u := by
    by_contra h
    push Not at h
    exact w740289 fun k => le_antisymm (hle k) (h k)
  have w491845 : ∀ k, k ≠ a → w (u k) = n746359 w u := fun k hk =>
    le_antisymm (hle k) (not_lt.mp fun hk' => w813853 D u hu w w512847 hk hk' ha)
  have hp := w680157 hL D u hu w δ q h2 hA hF w285542 w512847 w513829 a w491845 ha
  obtain ⟨η, hη⟩ := w249310 D u hu w h2 a w491845 ha hp
  refine ⟨η, fun k hk => w862267 w u hu.eq a w491845 ha k hk, hη, ?_⟩
  intro k l w794563 w171090
  have hka : k = a ∨ l = a := by
    rcases w171090 with h | h
    · exact Or.inl (by_contra fun h' => h.ne (w491845 k h'))
    · exact Or.inr (by_contra fun h' => h.ne (w491845 l h'))
  rcases hka with rfl | rfl
  · exact hp l (Ne.symm w794563)
  · rw [w038667 D w u hu.ne]
    exact hp k w794563

theorem w146645 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : v090508 2 w δ) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have h := hA.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact (Valuation.zero_iff w).mp (le_antisymm h zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hA.mul 1 1
    simp only [mul_one, one_mul, sub_self, zero_sub, Valuation.map_neg, map_one,
      Nat.cast_ofNat] at h
    exact h
  refine ⟨h1, ?_⟩
  have h := hA.add 1 (-1)
  rw [add_neg_cancel, h0, Valuation.map_neg, map_one, max_self, mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) h1

theorem w197752 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : v090508 2 w δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  have hA' := hA.mul g h
  rw [Nat.cast_ofNat] at hA'
  have hpos : 0 < w (g * h) := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (mul_ne_zero hg hh))
  rw [e, map_div₀, div_le_iff₀ hpos, map_mul]
  exact hA'

theorem w412076 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hA : v090508 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    {m : Γ} (w978027 : w (v407895 D x) ≤ m) (w508645 : w (v407895 D y) ≤ m) :
    w (symbol D δ (-x) (-y) - symbol D δ x y) ≤ w 2 * m := by
  have e : symbol D δ (-x) (-y) - symbol D δ x y =
      (δ (-1 * x) / (-1 * x) - δ x / x) * v407895 D y -
        (δ (-1 * y) / (-1 * y) - δ y / y) * v407895 D x := by
    simp only [symbol, v407895, neg_one_mul, map_neg]
    field_simp
    ring
  have hl : ∀ z : F, z ≠ 0 → w (δ (-1 * z) / (-1 * z) - δ z / z) ≤ w 2 := by
    intro z hz
    have h1 := w197752 hA (neg_ne_zero.mpr one_ne_zero) hz
    have h2 : w (δ (-1) / (-1)) ≤ w 2 := by
      rw [div_neg, div_one, Valuation.map_neg]
      exact (w146645 hA).2
    have e2 : δ (-1 * z) / (-1 * z) - δ z / z =
        (δ (-1 * z) / (-1 * z) - δ (-1) / (-1) - δ z / z) + δ (-1) / (-1) := by ring
    rw [e2]
    exact Valuation.map_add_le w h1 h2
  rw [e]
  refine Valuation.map_sub_le w ?_ ?_
  · rw [map_mul]
    exact mul_le_mul' (hl x hx) w508645
  · rw [map_mul]
    exact mul_le_mul' (hl y hy) w978027

theorem w928067 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hA : v090508 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0)
    {m : Γ} (w978027 : w (v407895 D x) ≤ m) (w755468 : w (v407895 D (y / x)) ≤ m) :
    w (symbol D δ (y / x) (1 / x) - symbol D δ x y) ≤ w 2 * m := by
  have e : symbol D δ (y / x) (1 / x) - symbol D δ x y =
      -((δ (y / x) / (y / x) - (δ y / y - δ x / x)) * v407895 D x +
        (δ (1 / x) / (1 / x) + δ x / x) * v407895 D (y / x)) := by
    simp only [symbol, v407895, Derivation.leibniz_div, Derivation.map_one_eq_zero, smul_eq_mul]
    field_simp
    ring
  have ha : w (δ (y / x) / (y / x) - (δ y / y - δ x / x)) ≤ w 2 := by
    have h1 := w197752 hA (div_ne_zero hy hx) hx
    rw [div_mul_cancel₀ y hx] at h1
    have e1 : δ (y / x) / (y / x) - (δ y / y - δ x / x) =
        -(δ y / y - δ (y / x) / (y / x) - δ x / x) := by ring
    rw [e1, Valuation.map_neg]
    exact h1
  have hb : w (δ (1 / x) / (1 / x) + δ x / x) ≤ w 2 := by
    have h1 := w197752 hA (one_div_ne_zero hx) hx
    rw [one_div_mul_cancel hx] at h1
    have h2 : w (δ 1 / 1) ≤ w 2 := by
      rw [div_one]
      exact (w146645 hA).1
    have e1 : δ (1 / x) / (1 / x) + δ x / x =
        δ 1 / 1 - (δ 1 / 1 - δ (1 / x) / (1 / x) - δ x / x) := by
      ring
    rw [e1]
    exact Valuation.map_sub_le w h2 h1
  rw [e, Valuation.map_neg]
  refine Valuation.map_add_le w ?_ ?_
  · rw [map_mul]
    exact mul_le_mul' ha w978027
  · rw [map_mul]
    exact mul_le_mul' hb w755468

theorem w898463 {F : Type} [Field F] {w : Valuation F Γ} (h2 : (2 : F) ≠ 0) {a b : F}
    {m : Γ} (h : w (a - b) ≤ w 2 * m) : w (a / 2 - b / 2) ≤ m := by
  have hpos : 0 < w 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h2)
  rw [← sub_div, map_div₀, div_le_iff₀ hpos, mul_comm]
  exact h

theorem w365826 {P : Fin 4 → Fin 4 → Fin 4 → Prop}
    (hs : ∀ a b c, P a b c → P b a c)
    (hc : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → P a b c → P b c a)
    (h0 : P 1 2 3) (h1 : P 0 2 3) (h2 : P 1 0 3) (h3 : P 1 2 0) :
    ∀ a b c, a ≠ b → b ≠ c → a ≠ c → P a b c := by
  have w042391 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → P a b c →
      P b a c ∧ P b c a ∧ P c a b ∧ P a c b ∧ P c b a := by
    intro a b c hab hbc hac h
    have w456038 := hc a b c hab hbc hac h
    have w475049 := hc b c a hbc hac.symm hab.symm w456038
    exact ⟨hs a b c h, w456038, w475049, hs c a b w475049, hs b c a w456038⟩
  obtain ⟨a0, w277002, c0, d0, e0⟩ := w042391 1 2 3 (by decide) (by decide) (by decide) h0
  obtain ⟨a1, w747348, c1, d1, e1⟩ := w042391 0 2 3 (by decide) (by decide) (by decide) h1
  obtain ⟨a2, w583709, c2, d2, e2⟩ := w042391 1 0 3 (by decide) (by decide) (by decide) h2
  obtain ⟨a3, w462446, w915672, d3, w694113⟩ := w042391 1 2 0 (by decide) (by decide) (by decide) h3
  clear w042391 hs hc
  intro a b c hab hbc hac
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac | assumption

theorem w190315 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (hF0 : w702175 S.w579066 S.δ0 q0)
    (hF : ∀ d, w702175 (S.w d) (S.δ d) (q d)) (w285542 : w135607 D S.w579066 S.δ0 q0 u)
    (w512847 : ¬ w381277 D S.w579066 u) (η : F) (hS : v088177 D S.w579066 u η)
    (w513829 : ∀ k, w648164 D S.w579066 S.δ0 (u ∘ swap 0 k) ≤ f670928 D S.w579066 u) : v721114 D S q u η := by
  intro w491845 σ d
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have w279899 : (2 : F) ≠ 0 := two_ne_zero
  have w387345 : S.w579066 2 < 1 := by simpa using S.small
  obtain ⟨N, w070265⟩ : ∃ N, n746359 S.w579066 u = N := ⟨_, rfl⟩
  have hf : ∀ k, S.w579066 (u k) = N := fun k => (w491845 k).trans w070265
  have hN : N ≠ 0 := by
    rw [← hf 0]
    exact (Valuation.ne_zero_iff _).mpr (hu.ne 0)
  obtain ⟨m, w424745⟩ : ∃ m, S.w579066 η * N = m := ⟨_, rfl⟩
  have w033666 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have s1 : S.w579066 (u 0 + u 1) = N := (hS.1 1 (by decide)).trans w070265
  have s2 : S.w579066 (u 0 + u 2) = N := (hS.1 2 (by decide)).trans w070265
  have w624511 : S.w579066 (u 0 + u 3) = N := (hS.1 3 (by decide)).trans w070265
  have hsum : ∀ a c : Fin 4, a ≠ c → S.w579066 (u a + u c) = N := by
    have w287759 : S.w579066 (u 1 + u 0) = N := by rw [add_comm]; exact s1
    have w848999 : S.w579066 (u 2 + u 0) = N := by rw [add_comm]; exact s2
    have w209562 : S.w579066 (u 3 + u 0) = N := by rw [add_comm]; exact w624511
    have w885901 : S.w579066 (u 1 + u 2) = N := by
      rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination w033666, Valuation.map_neg]; exact w624511
    have w734712 : S.w579066 (u 1 + u 3) = N := by
      rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination w033666, Valuation.map_neg]; exact s2
    have w881285 : S.w579066 (u 2 + u 3) = N := by
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination w033666, Valuation.map_neg]; exact s1
    have w855275 : S.w579066 (u 2 + u 1) = N := by rw [add_comm]; exact w885901
    have w392777 : S.w579066 (u 3 + u 1) = N := by rw [add_comm]; exact w734712
    have f32 : S.w579066 (u 3 + u 2) = N := by rw [add_comm]; exact w881285
    intro a c hac
    fin_cases a <;> fin_cases c <;> first | exact absurd rfl hac | assumption
  have hom : ∀ a c : Fin 4, a ≠ c → S.w579066 (v407895 D (u a / u c)) = m := by
    intro a c hac
    have h := hS.2.1 a c hac (w491845 a) (w491845 c)
    rw [Valuation.map_eq_of_sub_lt _ h, map_mul, hsum a c hac, w424745]
  have hm : m ≠ 0 := by
    have h := hS.2.1 0 1 (by decide) (w491845 0) (w491845 1)
    have h' := (zero_le.trans_lt h).ne'
    rwa [map_mul, hsum 0 1 (by decide), w424745] at h'
  have hnA : ∀ f : Fin 4 → Fin 4, n746359 S.w579066 (u ∘ f) = N := fun f =>
    (Finset.sup_congr rfl (fun i _ => hf (f i))).trans (Finset.sup_const Finset.univ_nonempty N)
  have w728137 : ∀ f : Fin 4 → Fin 4, S.w579066 (∏ i, (u ∘ f) i) = N ^ 4 := by
    intro f
    rw [map_prod]
    exact (Finset.prod_congr rfl (fun i _ => hf (f i))).trans (by simp)
  have hpp : ∀ f : Fin 4 → Fin 4, Function.Injective f → ∀ i j : Fin 4, i ≠ j →
      pp D S.w579066 (u ∘ f) i j = m ^ 7 := by
    intro f hfi i j hij
    unfold pp
    rw [hnA f]
    simp only [Function.comp_apply]
    rw [map_mul, map_mul, map_pow, hom _ _ (hfi.ne hij), hf, hf, ← sq,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN)]
  have w289198 : ∀ f : Fin 4 → Fin 4, ∀ i, pp D S.w579066 (u ∘ f) i i = 0 := by
    intro f i
    simp [pp, v407895, div_self (hu.ne (f i))]
  have hep : ∀ f : Fin 4 → Fin 4, Function.Injective f → f670928 D S.w579066 (u ∘ f) = m ^ 7 := by
    intro f hfi
    unfold f670928
    apply le_antisymm
    · apply Finset.sup_le
      intro c _
      by_cases hc : c.1 = c.2
      · rw [hc, w289198]
        exact zero_le
      · rw [hpp f hfi _ _ hc]
    · rw [← hpp f hfi 0 1 (by decide)]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.w579066 (u ∘ f) c.1 c.2)
        (Finset.mem_univ (0, 1))
  have w371983 : f670928 D S.w579066 u = m ^ 7 := hep id Function.injective_id
  have w181890 : w492462 D S.w579066 S.δ0 u = m ^ 98 := by
    unfold w492462
    rw [dif_neg w512847, max_eq_left (Finset.sup_le fun k _ => w513829 k), w371983, ← pow_mul]
  have key : ∀ f : Fin 4 → Fin 4, Function.Injective f →
      ¬ o153732 D S.w579066 (u ∘ f) < f670928 D S.w579066 (u ∘ f) := by
    intro f hfi
    unfold o153732
    rw [hpp f hfi 0 1 (by decide), hpp f hfi 2 3 (by decide), max_self, hep f hfi]
    exact lt_irrefl _
  have hjk : ∀ k : Fin 4, S.w579066 (w403562 D S.δ0 ((u ∘ swap 0 k) 1 / (u ∘ swap 0 k) 3)
      ((u ∘ swap 0 k) 2 / (u ∘ swap 0 k) 3)) ≤ m := by
    intro k
    have h := w513829 k
    unfold w648164 at h
    rw [w371983, hnA, map_mul, w728137, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero 4 hN)] at h
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have P0 : S.w579066 (w403562 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ m := hjk 0
  have w047994 : S.w579066 (w403562 D S.δ0 (u 0 / u 3) (u 2 / u 3)) ≤ m := hjk 1
  have w260135 : S.w579066 (w403562 D S.δ0 (u 1 / u 3) (u 0 / u 3)) ≤ m := hjk 2
  have w645496 : S.w579066 (w403562 D S.δ0 (u 1 / u 0) (u 2 / u 0)) ≤ m := hjk 3
  have w221939 : ∀ a b c : Fin 4, S.w579066 (w403562 D S.δ0 (u a / u c) (u b / u c)) ≤ m →
      S.w579066 (w403562 D S.δ0 (u b / u c) (u a / u c)) ≤ m := by
    intro a b c h
    have e : w403562 D S.δ0 (u b / u c) (u a / u c) = -w403562 D S.δ0 (u a / u c) (u b / u c) := by
      simp only [w403562, symbol]
      ring
    rwa [e, Valuation.map_neg]
  have w924030 : ∀ a b c : Fin 4, a ≠ b → b ≠ c → a ≠ c →
      S.w579066 (w403562 D S.δ0 (u a / u c) (u b / u c)) ≤ m →
      S.w579066 (w403562 D S.δ0 (u b / u a) (u c / u a)) ≤ m := by
    intro a b c hab hbc hac h
    have hx : u a / u c ≠ 0 := div_ne_zero (hu.ne a) (hu.ne c)
    have hy : u b / u c ≠ 0 := div_ne_zero (hu.ne b) (hu.ne c)
    have e1 : u b / u a = (u b / u c) / (u a / u c) := by
      field_simp [hu.ne a, hu.ne c]
    have e2 : u c / u a = 1 / (u a / u c) := (one_div_div _ _).symm
    have hd := w898463 (w := S.w579066) w279899
      (w928067 D S.w121116 hx hy (hom a c hac).le (by rw [← e1]; exact (hom b a hab.symm).le))
    rw [e1, e2]
    have w694113 : w403562 D S.δ0 ((u b / u c) / (u a / u c)) (1 / (u a / u c)) =
        (w403562 D S.δ0 ((u b / u c) / (u a / u c)) (1 / (u a / u c)) -
          w403562 D S.δ0 (u a / u c) (u b / u c)) + w403562 D S.δ0 (u a / u c) (u b / u c) := by ring
    rw [w694113]
    exact Valuation.map_add_le _ hd h
  have hP := w365826
    (P := fun a b c => S.w579066 (w403562 D S.δ0 (u a / u c) (u b / u c)) ≤ m) w221939 w924030 P0 w047994 w260135 w645496
  have w573381 : ∀ i, (u ∘ σ) i ≠ 0 := fun i => hu.ne (σ i)
  have w800715 : S.w579066 (v674267 D S.δ0 q0 (u ∘ σ)) < m ^ 2 := by
    have hN' : ∀ i, ¬ w623087 D S.w579066 (w694462 i (u ∘ σ)) := fun i hN =>
      key (σ ∘ swap 1 i.succ) (σ.injective.comp (swap 1 i.succ).injective) hN.1
    have hIs : w293445 D S.w579066 S.δ0 q0 (u ∘ σ) (v674267 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) :=
      Or.inr ⟨hN', Or.inl ⟨(hf (σ 0)).trans (hnA σ).symm, rfl⟩⟩
    have h := w285542 σ _ hIs
    rw [w181890] at h
    unfold v885041 at h
    have e : (∏ i, (u ∘ σ) i) ^ 2 * (v674267 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) ^ 7 / (u ∘ σ) 0 =
        v674267 D S.δ0 q0 (u ∘ σ) ^ 7 * ((∏ i, (u ∘ σ) i) ^ 2 / (u ∘ σ) 0 ^ 8) := by
      field_simp [w573381 0]
    have w734877 : (N ^ 4) ^ 2 / N ^ 8 = 1 := by
      rw [← pow_mul]
      exact div_self (pow_ne_zero _ hN)
    rw [e, map_mul, map_pow, map_div₀, map_pow, map_pow, w728137] at h
    simp only [Function.comp_apply] at h
    rw [hf (σ 0), w734877, mul_one, ← pow_mul] at h
    have h' : S.w579066 (v674267 D S.δ0 q0 (u ∘ σ)) ^ 49 < (m ^ 2) ^ 49 := by
      rw [← pow_mul]
      exact h
    exact lt_of_pow_lt_pow_left' 49 h'
  have h13 : σ 1 ≠ σ 3 := σ.injective.ne (by decide)
  have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hx : (u ∘ σ) 1 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (w573381 1) (w573381 3)
  have hy : (u ∘ σ) 2 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (w573381 2) (w573381 3)
  have w224943 : S.w579066 (v407895 D ((u ∘ σ) 1 / (u ∘ σ) 3)) = m := hom _ _ h13
  have w529526 : S.w579066 (v407895 D ((u ∘ σ) 2 / (u ∘ σ) 3)) = m := hom _ _ h23
  have w137046 : ∀ z : F, v407895 D (-z) = v407895 D z := fun z => by simp [v407895, neg_div_neg_eq]
  have w537968 : S.w579066 (w403562 D S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3))) ≤ m := by
    have hd := w898463 (w := S.w579066) w279899 (w412076 D S.w121116 hx hy w224943.le w529526.le)
    have hb : S.w579066 (w403562 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3)) ≤ m :=
      hP (σ 1) (σ 2) (σ 3) h12 h23 h13
    have e : w403562 D S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) =
        (w403562 D S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) -
          w403562 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3)) +
          w403562 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) := by ring
    rw [e]
    exact Valuation.map_add_le _ hd hb
  have w240261 : size D S.w579066 S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) ≤ m := by
    unfold size
    rw [w137046, w137046]
    exact max_le w537968 (max_le w224943.le w529526.le)
  have hU := hL.1.2.2.2 K F D u hu S q0 q hB hF0 hF d _ _ (neg_ne_zero.mpr hx)
    (neg_ne_zero.mpr hy)
  have hdiff : S.w579066 (v674267 D (S.δ d) (q d) (u ∘ σ) - v674267 D S.δ0 q0 (u ∘ σ)) < m ^ 2 := by
    unfold v674267
    rw [neg_div, neg_div]
    refine lt_of_le_of_lt hU ?_
    calc S.w579066 2 * size D S.w579066 S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 2 / (u ∘ σ) 3)) ^ 2
        ≤ S.w579066 2 * m ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left' w240261 2)
      _ < m ^ 2 := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 hm)) w387345
  rw [map_mul, hf 0, w424745]
  have e : v674267 D (S.δ d) (q d) (u ∘ σ) =
      (v674267 D (S.δ d) (q d) (u ∘ σ) - v674267 D S.δ0 q0 (u ∘ σ)) + v674267 D S.δ0 q0 (u ∘ σ) := by ring
  rw [e]
  exact Valuation.map_add_lt _ hdiff w800715

theorem w717493 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) (δ : F → F) (η : F) (hS : v088177 D w u η)
    (w512847 : ¬ w381277 D w u) (w513829 : ∀ k, w648164 D w δ (u ∘ swap 0 k) ≤ f670928 D w u) (m : Fin 4)
    (hm : m ≠ 0) : w (w334975 u η m) = w492462 D w δ u := by
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : n746359 w u ≠ 0 := by
    intro h
    have := hle 0
    rw [h, le_zero_iff, Valuation.zero_iff] at this
    exact hu.ne 0 this
  have w286148 : ∀ k l : Fin 4, k ≠ l → w (u k + u l) = n746359 w u := by
    have h1 : w (u 0 + u 1) = n746359 w u := hS.1 1 (by decide)
    have h2 : w (u 0 + u 2) = n746359 w u := hS.1 2 (by decide)
    have h3 : w (u 0 + u 3) = n746359 w u := hS.1 3 (by decide)
    have h12 : w (u 1 + u 2) = n746359 w u := by
      rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination h4, Valuation.map_neg, h3]
    have h13 : w (u 1 + u 3) = n746359 w u := by
      rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination h4, Valuation.map_neg, h2]
    have h23 : w (u 2 + u 3) = n746359 w u := by
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination h4, Valuation.map_neg, h1]
    intro k l w794563
    fin_cases k <;> fin_cases l
    all_goals first
      | exact absurd rfl w794563
      | exact h1 | exact h2 | exact h3 | exact h12 | exact h13 | exact h23
      | (rw [add_comm]; first | exact h1 | exact h2 | exact h3 | exact h12 | exact h13 | exact h23)
  have hom : ∀ k l : Fin 4, k ≠ l → w (u k) = n746359 w u → w (u l) = n746359 w u →
      w (v407895 D (u k / u l)) = w η * n746359 w u := by
    intro k l w794563 hk hl
    rw [Valuation.map_eq_of_sub_lt w (hS.2.1 k l w794563 hk hl), Valuation.map_mul, w286148 k l w794563]
  have w992560 : ∀ k l : Fin 4, k ≠ l → w (u k) = n746359 w u → w (u l) = n746359 w u →
      pp D w u k l = (w η * n746359 w u) ^ 7 := by
    intro k l w794563 hk hl
    unfold pp
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hk, hl, hom k l w794563 hk hl, ← sq,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hN)]
  have w911035 : ∀ k, pp D w u k k = 0 := by
    intro k
    simp [pp, v407895, div_self (hu.ne k)]
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have hi' : n746359 w u = w (u i) := hi
  have w416554 : ∃ j, j ≠ i ∧ w (u j) = n746359 w u := by
    by_contra w713276
    push Not at w713276
    have hlt : ∀ j ∈ Finset.univ.erase i, w (u j) < n746359 w u := fun j hj =>
      lt_of_le_of_ne (hle j) (w713276 j (Finset.ne_of_mem_erase hj))
    have hs := Valuation.map_sum_lt w hN hlt
    have he : u i = -∑ j ∈ Finset.univ.erase i, u j := by
      rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact hu.eq
    have h' : w (u i) < n746359 w u := by
      rw [he, Valuation.map_neg]
      exact hs
    exact h'.ne hi'.symm
  have hX : f670928 D w u = (w η * n746359 w u) ^ 7 := by
    obtain ⟨j, hji, hj⟩ := w416554
    apply le_antisymm
    · obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      have hc' : f670928 D w u = pp D w u c.1 c.2 := hc
      by_cases h12 : c.1 = c.2
      · rw [hc', h12, w911035]
        exact zero_le
      by_cases hf : w (u c.1) = n746359 w u ∧ w (u c.2) = n746359 w u
      · rw [hc', w992560 _ _ h12 hf.1 hf.2]
      · have w387345 : w (u c.1) < n746359 w u ∨ w (u c.2) < n746359 w u := by
          by_contra h
          push Not at h
          exact hf ⟨le_antisymm (hle _) h.1, le_antisymm (hle _) h.2⟩
        exact absurd hc' (hS.2.2 _ _ h12 w387345).ne'
    · rw [← w992560 j i hji hj hi'.symm]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (j, i))
  have hR : w492462 D w δ u = f670928 D w u ^ 14 := by
    unfold w492462
    rw [dif_neg w512847, max_eq_left (Finset.sup_le fun k _ => w513829 k)]
  rw [hR, hX]
  simp only [w334975, Valuation.map_mul, Valuation.map_pow, w286148 0 1 (by decide),
    w286148 0 2 (by decide), w286148 0 3 (by decide), w286148 0 m hm.symm]
  simp only [← pow_mul, mul_pow, mul_assoc, ← pow_add]

theorem w415594 {k l m m' : Fin 4} (w794563 : k ≠ l) (w815056 : k ≠ m) (hkm' : k ≠ m')
    (hlm : l ≠ m) (w083024 : l ≠ m') (hmm' : m ≠ m') :
    (Finset.univ : Finset (Fin 4)) = {k, l, m, m'} := by
  symm
  apply Finset.eq_univ_of_card
  rw [Finset.card_insert_of_notMem (by simp [w794563, w815056, hkm']),
    Finset.card_insert_of_notMem (by simp [hlm, w083024]), Finset.card_pair hmm']
  rfl

theorem w006320 (k l : Fin 4) (h : k ≠ l) :
    ∃ m m' : Fin 4, k ≠ m ∧ k ≠ m' ∧ l ≠ m ∧ l ≠ m' ∧ m ≠ m' := by
  revert k l
  decide

theorem w271823 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (k l : Fin 4) (h : k ≠ l) :
    ∃ y : Fin 4, y ≠ 0 ∧ w (u k + u l) = w (u 0 + u y) := by
  rw [Fin.sum_univ_four] at hsum
  have e : ∀ a b c d : F, a + b = -(c + d) → w (a + b) = w (c + d) := fun a b c d h =>
    by rw [h, Valuation.map_neg]
  fin_cases k <;> fin_cases l <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] at h ⊢
  all_goals first
    | exact absurd rfl h
    | exact ⟨1, by decide, rfl⟩ | exact ⟨2, by decide, rfl⟩ | exact ⟨3, by decide, rfl⟩
    | (refine ⟨1, by decide, ?_⟩; rw [add_comm]; done)
    | (refine ⟨2, by decide, ?_⟩; rw [add_comm]; done)
    | (refine ⟨3, by decide, ?_⟩; rw [add_comm]; done)
    | (refine ⟨1, by decide, e _ _ _ _ ?_⟩; linear_combination hsum)
    | (refine ⟨2, by decide, e _ _ _ _ ?_⟩; linear_combination hsum)
    | (refine ⟨3, by decide, e _ _ _ _ ?_⟩; linear_combination hsum)

theorem w735730 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (w713276 : ∀ i, u i ≠ 0) :
    ∃ k l : Fin 4, k ≠ l ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧
      (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
      (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 *
        max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) * n746359 w u ^ 2 ≤
        w (u k) * w (u l) * w (u k + u l) ^ 7 := by
  set A := n746359 w u with hA
  set S := max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) with hS
  have hxA : ∀ i, w (u i) ≤ A := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hsA : ∀ y, w (u 0 + u y) ≤ A := fun y =>
    (Valuation.map_add w _ _).trans (max_le (hxA 0) (hxA y))
  have hSA : S ≤ A := max_le (hsA 1) (max_le (hsA 2) (hsA 3))
  have hs1 : w (u 0 + u 1) ≤ S := le_max_left _ _
  have w344415 : w (u 0 + u 2) ≤ S := (le_max_left _ _).trans (le_max_right _ _)
  have w874173 : w (u 0 + u 3) ≤ S := (le_max_right _ _).trans (le_max_right _ _)
  have w671926 : A ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (w713276 0))) (hxA 0))
  have w728137 : ∀ y : Fin 4, y ≠ 0 →
      w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3) ≤ w (u 0 + u y) * (A * A) := by
    intro y hy
    fin_cases y
    · exact absurd rfl hy
    · calc _ = w (u 0 + u 1) * (w (u 0 + u 2) * w (u 0 + u 3)) := mul_assoc _ _ _
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hsA 2) (hsA 3))
    · calc _ = w (u 0 + u 2) * (w (u 0 + u 1) * w (u 0 + u 3)) := by ac_rfl
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hsA 1) (hsA 3))
    · calc _ = w (u 0 + u 3) * (w (u 0 + u 1) * w (u 0 + u 2)) := by ac_rfl
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' (hsA 1) (hsA 2))
  have C1 : ∀ k l y : Fin 4, k ≠ l → w (u k) = A → y ≠ 0 → w (u 0 + u y) ≤ w (u l) →
      w (u k + u l) = A → ∃ k l : Fin 4, k ≠ l ∧
        (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
        (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 * S * A ^ 2 ≤
          w (u k) * w (u l) * w (u k + u l) ^ 7 := by
    intro k l y w794563 hk hy w352298 ht
    refine ⟨k, l, w794563, ⟨1, by decide, hk ▸ hsA 1⟩, ⟨y, hy, w352298⟩, ?_⟩
    rw [hk, ht]
    calc _ ≤ (w (u 0 + u y) * (A * A)) ^ 2 * A * A ^ 2 :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left' (w728137 y hy) 2) hSA) le_rfl
      _ = w (u 0 + u y) * w (u 0 + u y) * A ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ w (u l) * A * A ^ 7 := mul_le_mul' (mul_le_mul' w352298 (hsA y)) le_rfl
      _ = A * w (u l) * A ^ 7 := by rw [mul_comm (w (u l)) A]
  have w171972 : ∀ k l : Fin 4, k ≠ l → w (u k) = A → w (u l) = A → w (u k + u l) = S →
      ∃ k l : Fin 4, k ≠ l ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧
        (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
        (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 * S * A ^ 2 ≤
          w (u k) * w (u l) * w (u k + u l) ^ 7 := by
    intro k l w794563 hk hl ht
    refine ⟨k, l, w794563, ⟨1, by decide, hk ▸ hsA 1⟩, ⟨1, by decide, hl ▸ hsA 1⟩, ?_⟩
    rw [hk, hl, ht]
    have hP : w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3) ≤ S * S * S :=
      mul_le_mul' (mul_le_mul' hs1 w344415) w874173
    calc _ ≤ (S * S * S) ^ 2 * S * A ^ 2 :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left' hP 2) le_rfl) le_rfl
      _ = A * A * S ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have hk' : w (u k) = A := hk.symm
  have two : ∃ l, l ≠ k ∧ w (u l) = A := by
    by_contra hc
    push Not at hc
    have hlt : ∀ i ∈ Finset.univ.erase k, w (u i) < A := fun i hi =>
      lt_of_le_of_ne (hxA i) (hc i (Finset.ne_of_mem_erase hi))
    have := Valuation.map_sum_lt w w671926 hlt
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), hsum, zero_sub, Valuation.map_neg] at this
    exact absurd hk' this.ne
  obtain ⟨l, hlk, hl⟩ := two
  have w794563 : k ≠ l := hlk.symm
  obtain ⟨m, m', h1, h2, h3, h4, h5⟩ := w006320 k l w794563
  have hU := w415594 w794563 h1 h2 h3 h4 h5
  have w215016 : u k + u l + u m + u m' = 0 := by
    have hs := hsum
    rw [hU, Finset.sum_insert (by simp [w794563, h1, h2]), Finset.sum_insert (by simp [h3, h4]),
      Finset.sum_pair h5] at hs
    linear_combination hs
  by_cases ht : w (u k + u l) = A
  · exact C1 k l 1 w794563 hk' (by decide) (hl ▸ hsA 1) ht
  have w326185 : w (u k + u l) < A :=
    lt_of_le_of_ne ((Valuation.map_add w _ _).trans (max_le (hxA k) (hxA l))) ht
  have hmm : w (u m + u m') = w (u k + u l) := by
    rw [show u m + u m' = -(u k + u l) by linear_combination w215016, Valuation.map_neg]
  obtain ⟨y, hy, w336925⟩ := w271823 w u hsum k l w794563
  have R : ∀ a b : Fin 4, k ≠ a → l ≠ a → u k + u l + u a + u b = 0 →
      (Finset.univ : Finset (Fin 4)) = {k, l, a, b} → w (u k + u l) ≤ w (u a) →
      ∃ k l : Fin 4, k ≠ l ∧ (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u k)) ∧
        (∃ y, y ≠ 0 ∧ w (u 0 + u y) ≤ w (u l)) ∧
        (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 2 * S * A ^ 2 ≤
          w (u k) * w (u l) * w (u k + u l) ^ 7 := by
    intro a b hka hla hab w771119 w630299
    by_cases hxa : w (u a) = A
    · have hb : w (u b) = A := by
        rw [show u b = -((u k + u l) + u a) by linear_combination hab, Valuation.map_neg,
          Valuation.map_add_eq_of_lt_right w (by rw [hxa]; exact w326185), hxa]
      have w264725 : ∀ i, w (u i) = A := by
        intro i
        have hi : i ∈ ({k, l, a, b} : Finset (Fin 4)) := w771119 ▸ Finset.mem_univ i
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · exact hk'
        · exact hl
        · exact hxa
        · exact hb
      have hmax : ∃ y : Fin 4, y ≠ 0 ∧ w (u 0 + u y) = S := by
        rcases max_choice (w (u 0 + u 2)) (w (u 0 + u 3)) with h23 | h23 <;>
        rcases max_choice (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) with h | h
        · exact ⟨1, by decide, h.symm⟩
        · exact ⟨2, by decide, (h.trans h23).symm⟩
        · exact ⟨1, by decide, h.symm⟩
        · exact ⟨3, by decide, (h.trans h23).symm⟩
      obtain ⟨y', hy', w047883⟩ := hmax
      exact w171972 0 y' hy'.symm (w264725 0) (w264725 y') w047883
    · have w322756 : w (u a) < A := lt_of_le_of_ne (hxA a) hxa
      have w221902 : w (u k + u a) = A := by
        rw [Valuation.map_add_eq_of_lt_left w (by rw [hk']; exact w322756), hk']
      exact C1 k a y hka hk' hy (w336925 ▸ w630299) w221902
  rcases Valuation.map_add' w (u m) (u m') with h | h <;> rw [hmm] at h
  · exact R m m' h1 h3 w215016 hU h
  · exact R m' m h2 h4 (by linear_combination w215016) (by rw [hU, Finset.pair_comm]) h

theorem w151508 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D) (η : F) (hS : v088177 D S.w579066 u η)
    (d : S.Dir) : V (S.w d) u η ≤ f670928 D (S.w d) u ^ 14 := by
  obtain ⟨hS1, hS2, -⟩ := hS
  have hN : ∀ i, S.w579066 (u i) ≤ n746359 S.w579066 u := fun i =>
    Finset.le_sup (f := fun i => S.w579066 (u i)) (Finset.mem_univ i)
  have w491845 : ∀ i, (∃ y, y ≠ 0 ∧ S.w d (u 0 + u y) ≤ S.w d (u i)) →
      S.w579066 (u i) = n746359 S.w579066 u := by
    rintro i ⟨y, hy, h⟩
    refine le_antisymm (hN i) (not_lt.mp fun hlt => ?_)
    rw [← hS1 y hy] at hlt
    exact absurd (w899637 S d hlt) (not_lt.mpr h)
  obtain ⟨k, l, w794563, hk, hl, hP⟩ := w735730 (S.w d) u hu.eq hu.ne
  have hom : S.w d (v407895 D (u k / u l)) = S.w d η * S.w d (u k + u l) := by
    rw [← map_mul]
    exact Valuation.map_eq_of_sub_lt _ (w899637 S d (hS2 k l w794563 (w491845 k hk) (w491845 l hl)))
  have hpp : pp D (S.w d) u k l ≤ f670928 D (S.w d) u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (k, l))
  refine le_trans ?_ (pow_le_pow_left' hpp 14)
  have w671926 : (0 : Γ) < n746359 (S.w d) u ^ 2 := by
    refine pow_pos (lt_of_lt_of_le (zero_lt_iff.2 (((S.w d).ne_zero_iff).2 (hu.ne 0))) ?_) 2
    exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 0)
  have hV : V (S.w d) u η = (S.w d η ^ 7 * ((S.w d (u 0 + u 1) * S.w d (u 0 + u 2) *
      S.w d (u 0 + u 3)) ^ 2 * max (S.w d (u 0 + u 1))
        (max (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3))))) ^ 14 := by
    simp only [V, mul_pow, ← pow_mul, mul_assoc]
  rw [hV]
  apply pow_le_pow_left'
  unfold pp
  rw [map_mul, map_mul, map_pow, hom, le_div_iff₀ w671926]
  calc _ = S.w d η ^ 7 * ((S.w d (u 0 + u 1) * S.w d (u 0 + u 2) * S.w d (u 0 + u 3)) ^ 2 *
        max (S.w d (u 0 + u 1)) (max (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3))) *
          n746359 (S.w d) u ^ 2) := by ac_rfl
    _ ≤ S.w d η ^ 7 * (S.w d (u k) * S.w d (u l) * S.w d (u k + u l) ^ 7) :=
        mul_le_mul' le_rfl hP
    _ = _ := by rw [mul_pow]; ac_rfl

theorem w259779 {p q r : Γ} (h : q ≤ max r p) (hr : r < q) : q ≤ p := by
  rcases le_max_iff.mp h with h | h
  · exact absurd h (not_le.mpr hr)
  · exact h

theorem w444005 {F : Type} [Field F] (w : Valuation F Γ) (g h : F) :
    w g ≤ max (w (g + h)) (w h) := by
  have := w.map_sub (g + h) h
  rwa [add_sub_cancel_right] at this

theorem w754737 {F : Type} [Field F] (w : Valuation F Γ) (a b c : F) :
    w (a - b - c) ≤ max (w a) (max (w b) (w c)) := by
  calc w (a - b - c) ≤ max (w (a - b)) (w c) := w.map_sub _ _
    _ ≤ max (max (w a) (w b)) (w c) := max_le_max (w.map_sub _ _) le_rfl
    _ = max (w a) (max (w b) (w c)) := max_assoc _ _ _

theorem w982737 {N a e : Γ} (hN : N ≠ 0) (ha : a ≠ 0) (he : e ≠ 0) :
    N * a * (e * N) ^ 7 / N ^ 2 = e ^ 7 * N ^ 6 * a := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨a', rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_div, toAdd_pow]
  abel

theorem w225635 {N x e : Γ} (hN : N ≠ 0) (hx : x ≠ 0) (he : e ≠ 0) :
    e ^ 98 * (x * N * N) ^ 28 * N ^ 14 = (e ^ 14 * x ^ 4 * N ^ 10) ^ 7 := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_div, toAdd_pow]
  abel

theorem w670168 {N x e : Γ} (hN : N ≠ 0) (hx : x ≠ 0) (he : e ≠ 0) :
    (x / N) ^ 7 * (e ^ 7 * N ^ 6 * x) ^ 2 / (x / N) ^ 5 = e ^ 14 * x ^ 4 * N ^ 10 := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨x', rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp only [toAdd_mul, toAdd_div, toAdd_pow]
  abel

theorem w138635 {N z e : Γ} (hN : N ≠ 0) (hz : z ≠ 0) (he : e ≠ 0) :
    N * (e * z) ^ 7 = e ^ 7 * z * (N * z ^ 6) ∧ z * (e * N) ^ 7 = e ^ 7 * z * (N * N ^ 6) := by
  obtain ⟨N', rfl⟩ := WithZero.ne_zero_iff_exists.mp hN
  obtain ⟨z', rfl⟩ := WithZero.ne_zero_iff_exists.mp hz
  obtain ⟨e', rfl⟩ := WithZero.ne_zero_iff_exists.mp he
  simp only [← WithZero.coe_mul, ← WithZero.coe_div, ← WithZero.coe_pow]
  constructor <;> congr 1 <;> apply Multiplicative.toAdd.injective <;>
    simp only [toAdd_mul, toAdd_div, toAdd_pow] <;> abel

theorem w183027 {e N v v' : Γ} (hN : N ≠ 0) (h : v ≤ v') :
    (e * v) ^ 7 / N ^ 2 ≤ (e * v') ^ 7 / N ^ 2 :=
  div_le_div₀ zero_le (pow_le_pow_left' (mul_le_mul_right h e) 7)
    (pow_pos (pos_iff_ne_zero.mpr hN) 2) le_rfl

theorem w754450 {e N z p : Γ} (hN : N ≠ 0) (hz : z ≠ 0) (he : e ≠ 0) (w830813 : z ≤ N)
    (w042980 : z ≤ p) : N * N * ((e * z) ^ 7 / N ^ 2) ≤ N * p * ((e * N) ^ 7 / N ^ 2) := by
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_right
  have h1 : N * (e * z) ^ 7 ≤ z * (e * N) ^ 7 := by
    rw [(w138635 hN hz he).1, (w138635 hN hz he).2]
    exact mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' w830813 6) N) _
  calc N * ((e * z) ^ 7 / N ^ 2) = N * (e * z) ^ 7 / N ^ 2 := (mul_div_assoc _ _ _).symm
    _ ≤ z * (e * N) ^ 7 / N ^ 2 :=
      div_le_div₀ zero_le h1 (pow_pos (pos_iff_ne_zero.mpr hN) 2) le_rfl
    _ = z * ((e * N) ^ 7 / N ^ 2) := mul_div_assoc _ _ _
    _ ≤ p * ((e * N) ^ 7 / N ^ 2) := mul_le_mul_left w042980 _

theorem w057280 {a b c d x y z N : Γ} (ha : a ≤ N)
    (hex : a = N ∨ b = N ∨ c = N ∨ d = N)
    (t1 : a ≤ max x b) (w368369 : b ≤ max x a) (w740169 : c ≤ max y a)
    (w823203 : a ≤ max z d) (w673979 : d ≤ max z a) (w993545 : b ≤ x ∨ d ≤ x) :
    ¬ (x < N ∧ y < N ∧ z < N) := by
  rintro ⟨hx, hy, hz⟩
  have hA : a = N := by
    rcases hex with h | h | h | h
    · exact h
    · have := w259779 w368369 (by rw [h]; exact hx)
      rw [h] at this
      exact le_antisymm ha this
    · have := w259779 w740169 (by rw [h]; exact hy)
      rw [h] at this
      exact le_antisymm ha this
    · have := w259779 w673979 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm ha this
  subst hA
  have hB := w259779 t1 hx
  have hD := w259779 w823203 hz
  rcases w993545 with h | h
  · exact absurd (hB.trans h) (not_le.mpr hx)
  · exact absurd (hD.trans h) (not_le.mpr hx)

theorem w369189 {a b c d z N e : Γ} (hN : N ≠ 0) (he : e ≠ 0) (w333658 : z ≠ 0)
    (ha : a ≤ N) (hb : b ≤ N) (hc : c ≤ N) (hd : d ≤ N)
    (hex : a = N ∨ b = N ∨ c = N ∨ d = N) (hz : z < N)
    (t1 : a ≤ max z d) (t2 : d ≤ max z a) (w823203 : b ≤ max z c) (w748634 : c ≤ max z b)
    (w874698 : z ≤ max b c) (w673434 : z ≤ max a d) :
    a * c * ((e * N) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) ∧
    b * d * ((e * N) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) ∧
    a * d * ((e * z) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) ∧
    b * c * ((e * z) ^ 7 / N ^ 2) ≤ max (a * b) (c * d) * ((e * N) ^ 7 / N ^ 2) := by
  have hC := w183027 (e := e) hN hz.le
  have key : (a = N ∧ d = N) ∨ (b = N ∧ c = N) := by
    rcases hex with h | h | h | h
    · refine Or.inl ⟨h, ?_⟩
      have := w259779 t1 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm hd this
    · refine Or.inr ⟨h, ?_⟩
      have := w259779 w823203 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm hc this
    · refine Or.inr ⟨?_, h⟩
      have := w259779 w748634 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm hb this
    · refine Or.inl ⟨?_, h⟩
      have := w259779 t2 (by rw [h]; exact hz)
      rw [h] at this
      exact le_antisymm ha this
  rcases key with ⟨ha', hd'⟩ | ⟨hb', hc'⟩
  · rw [ha', hd'] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mul_comm N c]
      exact mul_le_mul_left (le_max_right _ _) _
    · rw [mul_comm b N]
      exact mul_le_mul_left (le_max_left _ _) _
    · rcases le_max_iff.mp w874698 with h | h
      · exact (w754450 hN w333658 he hz.le h).trans
          (mul_le_mul_left (le_max_left _ _) _)
      · refine (w754450 hN w333658 he hz.le h).trans ?_
        rw [mul_comm N c]
        exact mul_le_mul_left (le_max_right _ _) _
    · calc b * c * ((e * z) ^ 7 / N ^ 2) ≤ b * N * ((e * N) ^ 7 / N ^ 2) :=
            mul_le_mul' (mul_le_mul_right hc b) hC
        _ = N * b * ((e * N) ^ 7 / N ^ 2) := by rw [mul_comm b N]
        _ ≤ _ := mul_le_mul_left (le_max_left _ _) _
  · rw [hb', hc'] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact mul_le_mul_left (le_max_left _ _) _
    · exact mul_le_mul_left (le_max_right _ _) _
    · exact (mul_le_mul' (mul_le_mul_right hd a) hC).trans
        (mul_le_mul_left (le_max_left _ _) _)
    · rcases le_max_iff.mp w673434 with h | h
      · refine (w754450 hN w333658 he hz.le h).trans ?_
        rw [mul_comm N a]
        exact mul_le_mul_left (le_max_left _ _) _
      · exact (w754450 hN w333658 he hz.le h).trans
          (mul_le_mul_left (le_max_right _ _) _)

theorem w157746 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) {a b : F} (h : S.w d a ≤ S.w d b) : S.w579066 a ≤ S.w579066 b :=
  not_lt.mp fun h' => not_le.mpr (w899637 S d h') h

theorem w421779 {a b N : Γ} (ha : a ≤ N) (hb : b ≤ N) (hN : N ≠ 0)
    (h : a < N ∨ b < N) : a * b < N * N := by
  have hp : 0 < N := pos_iff_ne_zero.mpr hN
  rcases h with h | h
  · exact (mul_le_mul_right hb a).trans_lt (mul_lt_mul_of_pos_right h hp)
  · exact (mul_le_mul_left ha b).trans_lt (mul_lt_mul_of_pos_left h hp)

theorem w270376 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hsum : u 0 + u 1 + u 2 + u 3 = 0) (C : Γ → Γ) (M : Γ)
    (w254759 : w (u 0) * w (u 1) * C (w (u 0 + u 1)) ≤ M)
    (h23 : w (u 2) * w (u 3) * C (w (u 0 + u 1)) ≤ M)
    (w574193 : w (u 0) * w (u 2) * C (w (u 0 + u 2)) ≤ M)
    (h13 : w (u 1) * w (u 3) * C (w (u 0 + u 2)) ≤ M)
    (w214862 : w (u 0) * w (u 3) * C (w (u 0 + u 3)) ≤ M)
    (h12 : w (u 1) * w (u 2) * C (w (u 0 + u 3)) ≤ M) :
    ∀ k l, k ≠ l → w (u k) * w (u l) * C (w (u k + u l)) ≤ M := by
  have w417024 : w (u 2 + u 3) = w (u 0 + u 1) := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
  have w499652 : w (u 1 + u 3) = w (u 0 + u 2) := by
    rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination hsum, Valuation.map_neg]
  have w824796 : w (u 1 + u 2) = w (u 0 + u 3) := by
    rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination hsum, Valuation.map_neg]
  intro k l w794563
  fin_cases k <;> fin_cases l
  all_goals (try simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk] at w794563 ⊢)
  all_goals first
    | exact absurd rfl w794563
    | exact w254759
    | exact w574193
    | exact w214862
    | (rw [w824796]; exact h12)
    | (rw [w499652]; exact h13)
    | (rw [w417024]; exact h23)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _))]; exact w254759)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _))]; exact w574193)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _))]; exact w214862)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _)), w824796]; exact h12)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _)), w499652]; exact h13)
    | (rw [add_comm (u _) (u _), mul_comm (w (u _)) (w (u _)), w417024]; exact h23)

theorem w764533 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D) (η : F) (hS : v088177 D S.w579066 u η)
    (d : S.Dir) (hn : o153732 D (S.w d) u < f670928 D (S.w d) u) (hN : ¬ w623087 D (S.w d) u) :
    V (S.w d) u η ≤ w450672 D (S.w d) (S.δ d) u := by
  classical
  obtain ⟨hS1, hS2, w578794⟩ := hS
  by_cases hη : η = 0
  · have h0 : V (S.w d) u η = 0 := by simp [V, hη]
    rw [h0]
    exact zero_le
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have w713276 := hu.ne
  have w635673 : ∀ i, S.w579066 (u i) ≤ n746359 S.w579066 u := fun i =>
    Finset.le_sup (f := fun i => S.w579066 (u i)) (Finset.mem_univ i)
  have hle : ∀ i, S.w d (u i) ≤ n746359 (S.w d) u := fun i =>
    Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ i)
  obtain ⟨i0, -, w802658⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.w579066 (u i))
  obtain ⟨w271445, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.w d (u i))
  change n746359 S.w579066 u = S.w579066 (u i0) at w802658
  change n746359 (S.w d) u = S.w d (u w271445) at hj0
  have hex : S.w d (u 0) = n746359 (S.w d) u ∨ S.w d (u 1) = n746359 (S.w d) u ∨
      S.w d (u 2) = n746359 (S.w d) u ∨ S.w d (u 3) = n746359 (S.w d) u := by
    fin_cases w271445
    · exact Or.inl hj0.symm
    · exact Or.inr (Or.inl hj0.symm)
    · exact Or.inr (Or.inr (Or.inl hj0.symm))
    · exact Or.inr (Or.inr (Or.inr hj0.symm))
  have hw0 : ∀ g : F, g ≠ 0 → S.w d g ≠ 0 := fun g hg => (Valuation.ne_zero_iff _).mpr hg
  have hai : ∀ i, S.w d (u i) ≠ 0 := fun i => hw0 _ (w713276 i)
  have w052339 : n746359 (S.w d) u ≠ 0 := hj0 ▸ hai w271445
  have w945393 : n746359 S.w579066 u ≠ 0 := w802658 ▸ (Valuation.ne_zero_iff _).mpr (w713276 i0)
  have w128625 : 0 < n746359 (S.w d) u ^ 2 := pow_pos (pos_iff_ne_zero.mpr w052339) 2
  have w231105 : 0 < n746359 S.w579066 u ^ 2 := pow_pos (pos_iff_ne_zero.mpr w945393) 2
  have he : S.w d η ≠ 0 := hw0 _ hη
  have hX : ∀ k, k ≠ 0 → S.w d (u 0 + u k) ≠ 0 := fun k hk => hw0 _ (hu.off 0 k (Ne.symm hk))
  have w751768 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have w804893 : u 1 + u 3 = -(u 0 + u 2) := by linear_combination hsum
  have w391383 : u 1 + u 2 = -(u 0 + u 3) := by linear_combination hsum
  have w417024 : S.w d (u 2 + u 3) = S.w d (u 0 + u 1) := by rw [w751768, Valuation.map_neg]
  have w499652 : S.w d (u 1 + u 3) = S.w d (u 0 + u 2) := by rw [w804893, Valuation.map_neg]
  have w824796 : S.w d (u 1 + u 2) = S.w d (u 0 + u 3) := by rw [w391383, Valuation.map_neg]
  have w506225 : S.w579066 (u 0 + u 1) = n746359 S.w579066 u := hS1 1 (by decide)
  have w531290 : S.w579066 (u 0 + u 2) = n746359 S.w579066 u := hS1 2 (by decide)
  have w690897 : S.w579066 (u 0 + u 3) = n746359 S.w579066 u := hS1 3 (by decide)
  have w881285 : S.w579066 (u 2 + u 3) = n746359 S.w579066 u := by rw [w751768, Valuation.map_neg, w506225]
  have w734712 : S.w579066 (u 1 + u 3) = n746359 S.w579066 u := by rw [w804893, Valuation.map_neg, w531290]
  have w885901 : S.w579066 (u 1 + u 2) = n746359 S.w579066 u := by rw [w391383, Valuation.map_neg, w690897]
  have w011632 : ∀ (g : F) k, S.w579066 g = n746359 S.w579066 u → S.w d g ≤ S.w d (u k) →
      S.w579066 (u k) = n746359 S.w579066 u := fun g k hg h =>
    le_antisymm (w635673 k) (hg ▸ w157746 S d h)
  have w706533 : ∀ k, S.w d (u k) = n746359 (S.w d) u → S.w579066 (u k) = n746359 S.w579066 u := fun k h =>
    w011632 (u i0) k w802658.symm (h ▸ hle i0)
  have w998640 : ∀ (g : F) k, S.w579066 (g + u k) = n746359 S.w579066 u → S.w579066 g < n746359 S.w579066 u →
      S.w579066 (u k) = n746359 S.w579066 u := by
    intro g k hs hg
    have := S.w579066.map_add g (u k)
    rw [hs] at this
    exact le_antisymm (w635673 k) (w259779 this hg)
  have hpp : ∀ k l, k ≠ l → S.w579066 (u k) = n746359 S.w579066 u → S.w579066 (u l) = n746359 S.w579066 u →
      pp D (S.w d) u k l = S.w d (u k) * S.w d (u l) *
        ((S.w d η * S.w d (u k + u l)) ^ 7 / n746359 (S.w d) u ^ 2) := by
    intro k l w794563 hk hl
    have h := w899637 S d (hS2 k l w794563 hk hl)
    have hom : S.w d (v407895 D (u k / u l)) = S.w d η * S.w d (u k + u l) := by
      rw [Valuation.map_eq_of_sub_lt _ h, map_mul]
    simp only [pp, map_mul, map_pow, hom, mul_div_assoc]
  have w183617 : ∀ k l, pp D (S.w d) u k l ≤ f670928 D (S.w d) u := fun k l =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (k, l))
  obtain ⟨⟨w456038, l1⟩, -, hep⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
  change f670928 D (S.w d) u = pp D (S.w d) u w456038 l1 at hep
  have w933651 : w456038 ≠ l1 := by
    rintro rfl
    have h0 : pp D (S.w d) u w456038 w456038 = 0 := by
      simp [pp, v407895, div_self (w713276 w456038)]
    rw [hep, h0] at hn
    exact absurd hn (not_lt.mpr zero_le)
  have w514620 : S.w579066 (u w456038) = n746359 S.w579066 u ∧ S.w579066 (u l1) = n746359 S.w579066 u := by
    by_contra hc
    have hlt : S.w579066 (u w456038) < n746359 S.w579066 u ∨ S.w579066 (u l1) < n746359 S.w579066 u := by
      rcases not_and_or.mp hc with h | h
      · exact Or.inl (lt_of_le_of_ne (w635673 w456038) h)
      · exact Or.inr (lt_of_le_of_ne (w635673 l1) h)
    have h3 := w578794 w456038 l1 w933651 hlt
    obtain ⟨⟨w475049, w079641⟩, -, w371983⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun c : Fin 4 × Fin 4 => pp D S.w579066 u c.1 c.2)
    change f670928 D S.w579066 u = pp D S.w579066 u w475049 w079641 at w371983
    rw [w371983] at h3
    simp only [pp] at h3
    have h4 := w899637 S d ((div_lt_div_iff_of_pos_right w231105).mp h3)
    have h5 : pp D (S.w d) u w456038 l1 < pp D (S.w d) u w475049 w079641 := by
      simp only [pp]
      exact (div_lt_div_iff_of_pos_right w128625).mpr h4
    exact absurd (hep ▸ w183617 w475049 w079641) (not_le.mpr h5)
  have hNN : max (S.w d (u 0) * S.w d (u 1)) (S.w d (u 2) * S.w d (u 3)) *
      ((S.w d η * S.w d (u 0 + u 1)) ^ 7 / n746359 (S.w d) u ^ 2) ≤ o153732 D (S.w d) u := by
    unfold o153732
    by_cases hA : S.w579066 (u 0) = n746359 S.w579066 u ∧ S.w579066 (u 1) = n746359 S.w579066 u
    · by_cases hB : S.w579066 (u 2) = n746359 S.w579066 u ∧ S.w579066 (u 3) = n746359 S.w579066 u
      · rw [hpp 0 1 (by decide) hA.1 hA.2, hpp 2 3 (by decide) hB.1 hB.2, w417024]
        rcases le_total (S.w d (u 0) * S.w d (u 1)) (S.w d (u 2) * S.w d (u 3)) with h | h
        · rw [max_eq_right h]
          exact le_max_right _ _
        · rw [max_eq_left h]
          exact le_max_left _ _
      · have hlt : S.w579066 (u 2 * u 3) < S.w579066 (u 0 * u 1) := by
          rw [map_mul, map_mul, hA.1, hA.2]
          refine w421779 (w635673 2) (w635673 3) w945393 ?_
          rcases not_and_or.mp hB with h | h
          · exact Or.inl (lt_of_le_of_ne (w635673 2) h)
          · exact Or.inr (lt_of_le_of_ne (w635673 3) h)
        have h := w899637 S d hlt
        rw [map_mul, map_mul] at h
        rw [max_eq_left h.le, hpp 0 1 (by decide) hA.1 hA.2]
        exact le_max_left _ _
    · have hB : S.w579066 (u 2) = n746359 S.w579066 u ∧ S.w579066 (u 3) = n746359 S.w579066 u := by
        rcases not_and_or.mp hA with h | h
        · have h' := lt_of_le_of_ne (w635673 0) h
          exact ⟨w998640 _ 2 w531290 h', w998640 _ 3 w690897 h'⟩
        · have h' := lt_of_le_of_ne (w635673 1) h
          exact ⟨w998640 _ 2 w885901 h', w998640 _ 3 w734712 h'⟩
      have hlt : S.w579066 (u 0 * u 1) < S.w579066 (u 2 * u 3) := by
        rw [map_mul, map_mul, hB.1, hB.2]
        refine w421779 (w635673 0) (w635673 1) w945393 ?_
        rcases not_and_or.mp hA with h | h
        · exact Or.inl (lt_of_le_of_ne (w635673 0) h)
        · exact Or.inr (lt_of_le_of_ne (w635673 1) h)
      have h := w899637 S d hlt
      rw [map_mul, map_mul] at h
      rw [max_eq_right h.le, hpp 2 3 (by decide) hB.1 hB.2, w417024]
      exact le_max_right _ _
  have hcontra : ∀ M, (∀ k l, k ≠ l → S.w d (u k) * S.w d (u l) *
      ((S.w d η * S.w d (u k + u l)) ^ 7 / n746359 (S.w d) u ^ 2) ≤ M) →
      M ≤ o153732 D (S.w d) u → False := by
    intro M hM w509288
    have := hM w456038 l1 w933651
    rw [← hpp w456038 l1 w933651 w514620.1 w514620.2, ← hep] at this
    exact absurd (this.trans w509288) (not_le.mpr hn)
  have tr : ∀ k l, S.w d (u k) ≤ max (S.w d (u k + u l)) (S.w d (u l)) := fun k l =>
    w444005 _ _ _
  have w520238 := tr 0 1
  have t10 : S.w d (u 1) ≤ max (S.w d (u 0 + u 1)) (S.w d (u 0)) := by
    have := tr 1 0; rwa [add_comm (u 1) (u 0)] at this
  have w575055 := tr 0 2
  have w426652 : S.w d (u 2) ≤ max (S.w d (u 0 + u 2)) (S.w d (u 0)) := by
    have := tr 2 0; rwa [add_comm (u 2) (u 0)] at this
  have w955894 := tr 0 3
  have w719736 : S.w d (u 3) ≤ max (S.w d (u 0 + u 3)) (S.w d (u 0)) := by
    have := tr 3 0; rwa [add_comm (u 3) (u 0)] at this
  have w601984 : S.w d (u 2) ≤ max (S.w d (u 0 + u 1)) (S.w d (u 3)) := by
    have := tr 2 3; rwa [w417024] at this
  have w078096 : S.w d (u 3) ≤ max (S.w d (u 0 + u 1)) (S.w d (u 2)) := by
    have := tr 3 2; rwa [add_comm (u 3) (u 2), w417024] at this
  have w117642 : S.w d (u 1) ≤ max (S.w d (u 0 + u 2)) (S.w d (u 3)) := by
    have := tr 1 3; rwa [w499652] at this
  have w193015 : S.w d (u 3) ≤ max (S.w d (u 0 + u 2)) (S.w d (u 1)) := by
    have := tr 3 1; rwa [add_comm (u 3) (u 1), w499652] at this
  have w082367 : S.w d (u 1) ≤ max (S.w d (u 0 + u 3)) (S.w d (u 2)) := by
    have := tr 1 2; rwa [w824796] at this
  have w253606 : S.w d (u 2) ≤ max (S.w d (u 0 + u 3)) (S.w d (u 1)) := by
    have := tr 2 1; rwa [add_comm (u 2) (u 1), w824796] at this
  have w937686 : S.w d (u 0 + u 1) ≤ max (S.w d (u 2)) (S.w d (u 3)) := by
    rw [← w417024]; exact (S.w d).map_add _ _
  have w411834 : S.w d (u 0 + u 2) ≤ max (S.w d (u 1)) (S.w d (u 3)) := by
    rw [← w499652]; exact (S.w d).map_add _ _
  have w941553 : S.w d (u 0 + u 3) ≤ max (S.w d (u 1)) (S.w d (u 2)) := by
    rw [← w824796]; exact (S.w d).map_add _ _
  have w416749 : S.w d (u 0 + u 1) ≤ max (S.w d (u 0)) (S.w d (u 1)) := (S.w d).map_add _ _
  have w891427 : S.w d (u 0 + u 2) ≤ max (S.w d (u 0)) (S.w d (u 2)) := (S.w d).map_add _ _
  have w743126 : S.w d (u 0 + u 3) ≤ max (S.w d (u 0)) (S.w d (u 3)) := (S.w d).map_add _ _
  have w948457 : ∀ k, S.w d (u 0 + u k) ≤ n746359 (S.w d) u := fun k =>
    ((S.w d).map_add _ _).trans (max_le (hle 0) (hle k))
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have ht : ∀ k, k ≠ 0 → S.w d (2 * u 0) < S.w d (u 0 + u k) := by
    intro k hk
    apply w899637 S d
    rw [map_mul, hS1 k hk]
    exact (mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr
      ((Valuation.ne_zero_iff _).mpr (w713276 0))) h2).trans_le (w635673 0)
  have m1 : S.w d (u 0 + u 1) ≤
      max (S.w d (2 * u 0)) (max (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3))) := by
    rw [show u 0 + u 1 = 2 * u 0 - (u 0 + u 2) - (u 0 + u 3) by linear_combination hsum]
    exact w754737 _ _ _ _
  have w066881 : S.w d (u 0 + u 2) ≤
      max (S.w d (2 * u 0)) (max (S.w d (u 0 + u 1)) (S.w d (u 0 + u 3))) := by
    rw [show u 0 + u 2 = 2 * u 0 - (u 0 + u 1) - (u 0 + u 3) by linear_combination hsum]
    exact w754737 _ _ _ _
  have w894543 : S.w d (u 0 + u 3) ≤
      max (S.w d (2 * u 0)) (max (S.w d (u 0 + u 1)) (S.w d (u 0 + u 2))) := by
    rw [show u 0 + u 3 = 2 * u 0 - (u 0 + u 1) - (u 0 + u 2) by linear_combination hsum]
    exact w754737 _ _ _ _
  have w993545 : S.w d (u 1) ≤ S.w d (u 0 + u 1) ∨ S.w d (u 3) ≤ S.w d (u 0 + u 1) := by
    by_contra h
    simp only [not_or, not_le] at h
    exact hN ⟨hn, h.1, h.2⟩
  have hA1 := w057280 (hle 0) hex w520238 t10 w426652 w955894 w719736 w993545
  have w218010 : S.w d (u 0 + u 2) < n746359 (S.w d) u → S.w d (u 0 + u 1) = n746359 (S.w d) u →
      S.w d (u 0 + u 3) = n746359 (S.w d) u → False := by
    intro hz h1 h3
    have hex' : S.w d (u 0) = n746359 (S.w d) u ∨ S.w d (u 1) = n746359 (S.w d) u ∨
        S.w d (u 3) = n746359 (S.w d) u ∨ S.w d (u 2) = n746359 (S.w d) u := by
      rcases hex with h | h | h | h <;> simp [h]
    have w042391 := w369189 (e := S.w d η) w052339 he (hX 2 (by decide)) (hle 0) (hle 1)
      (hle 3) (hle 2) hex' hz w575055 w426652 w117642 w193015 w411834 w891427
    rw [mul_comm (S.w d (u 3)) (S.w d (u 2))] at w042391
    refine hcontra _ (w270376 (S.w d) u hsum
      (fun v => (S.w d η * v) ^ 7 / n746359 (S.w d) u ^ 2) _ ?_ ?_ w042391.2.2.1 w042391.2.2.2 ?_ ?_) ?_
    · simp only [h1]; exact mul_le_mul_left (le_max_left _ _) _
    · simp only [h1]; exact mul_le_mul_left (le_max_right _ _) _
    · simp only [h3]; exact w042391.1
    · simp only [h3]; exact w042391.2.1
    · rw [h1] at hNN; exact hNN
  have w936231 : S.w d (u 0 + u 3) < n746359 (S.w d) u → S.w d (u 0 + u 1) = n746359 (S.w d) u →
      S.w d (u 0 + u 2) = n746359 (S.w d) u → False := by
    intro hz h1 h2'
    have w042391 := w369189 (e := S.w d η) w052339 he (hX 3 (by decide)) (hle 0) (hle 1)
      (hle 2) (hle 3) hex hz w955894 w719736 w082367 w253606 w941553 w743126
    refine hcontra _ (w270376 (S.w d) u hsum
      (fun v => (S.w d η * v) ^ 7 / n746359 (S.w d) u ^ 2) _ ?_ ?_ ?_ ?_ w042391.2.2.1 w042391.2.2.2) ?_
    · simp only [h1]; exact mul_le_mul_left (le_max_left _ _) _
    · simp only [h1]; exact mul_le_mul_left (le_max_right _ _) _
    · simp only [h2']; exact w042391.1
    · simp only [h2']; exact w042391.2.1
    · rw [h1] at hNN; exact hNN
  have hX2 : S.w d (u 0 + u 2) = n746359 (S.w d) u := by
    by_contra w376289
    have w694981 := lt_of_le_of_ne (w948457 2) w376289
    have hX1 : S.w d (u 0 + u 1) = n746359 (S.w d) u := by
      by_contra w088573
      have w258666 := lt_of_le_of_ne (w948457 1) w088573
      have w278696 : S.w d (u 0 + u 3) < n746359 (S.w d) u := by
        refine lt_of_le_of_ne (w948457 3) fun h3 => ?_
        have := w894543.trans_lt (max_lt ((ht 1 (by decide)).trans w258666) (max_lt w258666 w694981))
        exact absurd h3 this.ne
      exact hA1 ⟨w258666, w694981, w278696⟩
    have w555566 : S.w d (u 0 + u 3) = n746359 (S.w d) u := by
      by_contra w628253
      have w278696 := lt_of_le_of_ne (w948457 3) w628253
      have := m1.trans_lt (max_lt ((ht 2 (by decide)).trans w694981) (max_lt w694981 w278696))
      exact absurd hX1 this.ne
    exact w218010 w694981 hX1 w555566
  have w555566 : S.w d (u 0 + u 3) = n746359 (S.w d) u := by
    by_contra w628253
    have w278696 := lt_of_le_of_ne (w948457 3) w628253
    have hX1 : S.w d (u 0 + u 1) = n746359 (S.w d) u := by
      by_contra w088573
      have w258666 := lt_of_le_of_ne (w948457 1) w088573
      have := w066881.trans_lt (max_lt ((ht 1 (by decide)).trans w258666) (max_lt w258666 w278696))
      exact absurd hX2 this.ne
    exact w936231 w278696 hX1 hX2
  have w221389 : min (max (S.w d (u 0)) (S.w d (u 1))) (max (S.w d (u 2)) (S.w d (u 3))) ≤
      S.w d (u 0 + u 1) := by
    rcases w993545 with h | h
    · exact min_le_of_left_le (max_le (w520238.trans (max_le le_rfl h)) h)
    · exact min_le_of_right_le (max_le (w601984.trans (max_le le_rfl h)) h)
  have w532112 : ∀ k l, k ≠ l → S.w579066 (u k) = n746359 S.w579066 u → S.w579066 (u l) = n746359 S.w579066 u →
      S.w d (u k + u l) = n746359 (S.w d) u → S.w d (u k) = n746359 (S.w d) u →
      S.w d (u 0 + u 1) ≤ S.w d (u l) →
      S.w d η ^ 7 * n746359 (S.w d) u ^ 6 * S.w d (u 0 + u 1) ≤ f670928 D (S.w d) u := by
    intro k l w794563 hk hl hs w844260 w168011
    calc S.w d η ^ 7 * n746359 (S.w d) u ^ 6 * S.w d (u 0 + u 1)
        ≤ S.w d η ^ 7 * n746359 (S.w d) u ^ 6 * S.w d (u l) := mul_le_mul_right w168011 _
      _ = S.w d (u k) * S.w d (u l) *
          ((S.w d η * S.w d (u k + u l)) ^ 7 / n746359 (S.w d) u ^ 2) := by
        rw [hs, w844260, ← mul_div_assoc]
        exact (w982737 w052339 (hai l) he).symm
      _ = pp D (S.w d) u k l := (hpp k l w794563 hk hl).symm
      _ ≤ f670928 D (S.w d) u := w183617 k l
  have w931234 : S.w d (u 1 + u 0) = S.w d (u 0 + u 1) := by rw [add_comm (u 1) (u 0)]
  have w638318 : S.w d (u 2 + u 0) = S.w d (u 0 + u 2) := by rw [add_comm (u 2) (u 0)]
  have w248974 : S.w d (u 3 + u 0) = S.w d (u 0 + u 3) := by rw [add_comm (u 3) (u 0)]
  have w240154 : S.w d (u 2 + u 1) = S.w d (u 0 + u 3) := by rw [add_comm (u 2) (u 1), w824796]
  have w572148 : S.w d (u 3 + u 1) = S.w d (u 0 + u 2) := by rw [add_comm (u 3) (u 1), w499652]
  have w234689 : S.w d η ^ 7 * n746359 (S.w d) u ^ 6 * S.w d (u 0 + u 1) ≤ f670928 D (S.w d) u := by
    rcases hex with h | h | h | h
    · rcases le_max_iff.mp w937686 with h' | h'
      · exact w532112 0 2 (by decide) (w706533 0 h) (w011632 _ 2 w506225 h') hX2 h h'
      · exact w532112 0 3 (by decide) (w706533 0 h) (w011632 _ 3 w506225 h') w555566 h h'
    · rcases le_max_iff.mp w937686 with h' | h'
      · exact w532112 1 2 (by decide) (w706533 1 h) (w011632 _ 2 w506225 h') (w824796.trans w555566) h h'
      · exact w532112 1 3 (by decide) (w706533 1 h) (w011632 _ 3 w506225 h') (w499652.trans hX2) h h'
    · rcases le_max_iff.mp w416749 with h' | h'
      · exact w532112 2 0 (by decide) (w706533 2 h) (w011632 _ 0 w506225 h') (w638318.trans hX2) h h'
      · exact w532112 2 1 (by decide) (w706533 2 h) (w011632 _ 1 w506225 h') (w240154.trans w555566) h h'
    · rcases le_max_iff.mp w416749 with h' | h'
      · exact w532112 3 0 (by decide) (w706533 3 h) (w011632 _ 0 w506225 h') (w248974.trans w555566) h h'
      · exact w532112 3 1 (by decide) (w706533 3 h) (w011632 _ 1 w506225 h') (w572148.trans hX2) h h'
  have w498688 := hX 1 (by decide)
  have w461840 : 0 < v081207 (S.w d) u := by
    unfold v081207
    refine div_pos (lt_min ?_ ?_) (pos_iff_ne_zero.mpr w052339)
    · exact (pos_iff_ne_zero.mpr (hai 0)).trans_le (le_max_left _ _)
    · exact (pos_iff_ne_zero.mpr (hai 2)).trans_le (le_max_left _ _)
  have w890153 : v081207 (S.w d) u ≤ S.w d (u 0 + u 1) / n746359 (S.w d) u := by
    unfold v081207
    exact div_le_div₀ zero_le w221389 (pos_iff_ne_zero.mpr w052339) le_rfl
  have hV : V (S.w d) u η =
      (S.w d η ^ 14 * S.w d (u 0 + u 1) ^ 4 * n746359 (S.w d) u ^ 10) ^ 7 := by
    unfold V
    rw [hX2, w555566, max_self, max_eq_right (w948457 1)]
    exact w225635 w052339 w498688 he
  have w512847 : S.w d η ^ 14 * S.w d (u 0 + u 1) ^ 4 * n746359 (S.w d) u ^ 10 ≤
      (S.w d (u 0 + u 1) / n746359 (S.w d) u) ^ 7 * f670928 D (S.w d) u ^ 2 / v081207 (S.w d) u ^ 5 := by
    rw [← w670168 w052339 w498688 he]
    exact div_le_div₀ zero_le (mul_le_mul_right (pow_le_pow_left' w234689 2) _)
      (pow_pos w461840 5) (pow_le_pow_left' w890153 5)
  unfold w450672
  refine le_max_of_le_left (le_max_of_le_right ?_)
  rw [hV]
  exact pow_le_pow_left' w512847 7

theorem w391815 {a b c : Γ} (hc : c ≠ 0) (h : a < b) : a * c < b * c :=
  lt_of_not_ge fun h' => h.not_ge (by simpa [mul_inv_cancel_right₀ hc] using mul_le_mul_left h' c⁻¹)

theorem w524862 {a b c d : Γ} (h1 : a < b) (h2 : c ≤ d) (hd : d ≠ 0) : a * c < b * d :=
  (mul_le_mul_right h2 a).trans_lt (w391815 hd h1)

theorem w800311 {a b c : Γ} (h : a * c < b * c) : a < b :=
  lt_of_not_ge fun h' => h.not_ge (mul_le_mul_left h' c)

theorem w468118 {a b c : Γ} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  simpa [mul_inv_cancel_right₀ hc] using congrArg (· * c⁻¹) h

theorem w102820 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) {a b : F} (h : S.w d a ≤ S.w d b) : S.w579066 a ≤ S.w579066 b := by
  by_cases ha : a = 0
  · simp [ha]
  have hb : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact ha ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have hlg : w553964 (S.w d a) ≤ w553964 (S.w d b) := by
    rcases (v171196 (by simpa using ha) (by simpa using hb)).mp h with h1 | ⟨h1, _⟩
    · exact h1.le
    · exact h1.le
  rw [S.size, S.size] at hlg
  rw [v171196 (by simpa using ha) (by simpa using hb), S.w342915, S.w342915]
  rcases hlg.lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, le_rfl⟩

theorem w096152 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w897359 D u) (w579066 W : Valuation F Γ)
    (hdn : ∀ a b, W a ≤ W b → w579066 a ≤ w579066 b) (η : F) (hS : v088177 D w579066 u η)
    (h1 : W (u 0 + u 1) < W (u 1)) (h3 : W (u 0 + u 1) < W (u 3)) :
    (∀ k, w579066 (u k) = n746359 w579066 u) ∧ W (u 0) = W (u 1) ∧ W (u 2) = W (u 3) := by
  have hle : ∀ k, w579066 (u k) ≤ n746359 w579066 u := fun k =>
    Finset.le_sup (f := fun i => w579066 (u i)) (Finset.mem_univ k)
  have hs1 : w579066 (u 0 + u 1) = n746359 w579066 u := hS.1 1 (by decide)
  have e0 : W (u 0) = W (u 1) := by
    have : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right _ h1]
  have e2 : W (u 2) = W (u 3) := by
    have hsum := hu.eq
    simp only [Fin.sum_univ_four] at hsum
    have : u 2 = -((u 0 + u 1) + u 3) := by linear_combination hsum
    rw [this, Valuation.map_neg, Valuation.map_add_eq_of_lt_right _ h3]
  have f1 : w579066 (u 1) = n746359 w579066 u := le_antisymm (hle 1) (by rw [← hs1]; exact hdn _ _ h1.le)
  have w207706 : w579066 (u 3) = n746359 w579066 u := le_antisymm (hle 3) (by rw [← hs1]; exact hdn _ _ h3.le)
  have w085608 : w579066 (u 0) = n746359 w579066 u := by
    rw [← f1]; exact le_antisymm (hdn _ _ e0.le) (hdn _ _ e0.ge)
  have f2 : w579066 (u 2) = n746359 w579066 u := by
    rw [← w207706]; exact le_antisymm (hdn _ _ e2.le) (hdn _ _ e2.ge)
  refine ⟨fun k => ?_, e0, e2⟩
  match k with
  | 0 => exact w085608
  | 1 => exact f1
  | 2 => exact f2
  | 3 => exact w207706

theorem w020440 {F : Type} [Field F] (v : Valuation F Γ) {x y : F} {L : Γ}
    (hx : v x < L) (hy : v y < L) : v (x - y) < L := by
  rw [sub_eq_add_neg]
  exact Valuation.map_add_lt _ hx (by rwa [Valuation.map_neg])

theorem w397777 {a c : Γ} (hc : c ≠ 0) (h : a ≤ c) : a / c ≤ 1 := by
  rw [div_eq_mul_inv]
  calc a * c⁻¹ ≤ c * c⁻¹ := mul_le_mul_left h _
    _ = 1 := mul_inv_cancel₀ hc

theorem w871833 {a b c : Γ} (hc : c ≠ 0) (h : a * c ≤ b * c) : a ≤ b :=
  le_of_not_gt fun h' => h.not_gt (w391815 hc h')

theorem w276703 {a b : Γ} (h : a < b) : a ^ 2 < b ^ 2 := by
  rw [sq, sq]
  exact w524862 h h.le (zero_le.trans_lt h).ne'

theorem w911042 {F : Type} [Field F] (w579066 W : Valuation F Γ) (a b : F) {L : Γ}
    (ha : w579066 a ≤ L) (hb : w579066 b ≤ L) : ∃ z, W z = max (W a) (W b) ∧ w579066 z ≤ L := by
  rcases le_total (W a) (W b) with h | h
  · exact ⟨b, (max_eq_right h).symm, hb⟩
  · exact ⟨a, (max_eq_left h).symm, ha⟩

theorem w549272 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : v407895 D (-x) = v407895 D x := by
  unfold v407895
  rw [map_neg, neg_div_neg_eq]

theorem w675441 {F : Type} [Field F] (w579066 : Valuation F Γ) (h2 : w579066 2 < 1) {a : F}
    {L : Γ} (hL : L ≠ 0) (ha : w579066 a ≤ w579066 2 * L) : w579066 a < L :=
  ha.trans_lt (by simpa using w391815 hL h2)

theorem w625953 {F : Type} [Field F] (W : Valuation F Γ) {X Y c P Q z : F}
    (hX : X * z = c * P) (hY : Y * z = c * Q) (hc : c ≠ 0) (h : W P < W Q) : W X < W Y := by
  refine w800311 (c := W z) ?_
  rw [← map_mul, ← map_mul, hX, hY, map_mul, map_mul, mul_comm (W c), mul_comm (W c)]
  exact w391815 (by simpa using hc) h

theorem w855934 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (W : Valuation F Γ) (η : F)
    (w713276 : ∀ k, u k ≠ 0) (hsum : u 0 + u 1 + u 2 + u 3 = 0)
    (hom : ∀ k l, k ≠ l → W (v407895 D (u k / u l)) = W η * W (u k + u l))
    (w573381 : ∀ k, W (u k) = W (u 1)) (h2u : W (2 * u 0) < W (u 0 + u 1))
    (hn : o153732 D W u < f670928 D W u) : W (u 0 + u 1) < W (u 1 + u 3) := by
  by_contra hc
  rw [not_lt] at hc
  have w874173 : W (u 0 + u 3) ≤ W (u 0 + u 1) := by
    have e : u 0 + u 3 = 2 * u 0 - (u 0 + u 1) + (u 1 + u 3) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans
      (max_le ((Valuation.map_sub _ _ _).trans (max_le h2u.le le_rfl)) hc)
  have w286148 : ∀ i j : Fin 4, i ≠ j → W (u i + u j) ≤ W (u 0 + u 1) := by
    intro i j hij
    match i, j with
    | 0, 0 => exact absurd rfl hij
    | 1, 1 => exact absurd rfl hij
    | 2, 2 => exact absurd rfl hij
    | 3, 3 => exact absurd rfl hij
    | 0, 1 => exact le_rfl
    | 1, 0 => rw [add_comm]
    | 2, 3 =>
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
    | 3, 2 =>
      rw [show u 3 + u 2 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
    | 0, 2 =>
      rw [show u 0 + u 2 = -(u 1 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact hc
    | 2, 0 =>
      rw [show u 2 + u 0 = -(u 1 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact hc
    | 1, 3 => exact hc
    | 3, 1 => rw [add_comm]; exact hc
    | 0, 3 => exact w874173
    | 3, 0 => rw [add_comm]; exact w874173
    | 1, 2 =>
      rw [show u 1 + u 2 = -(u 0 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact w874173
    | 2, 1 =>
      rw [show u 2 + u 1 = -(u 0 + u 3) by linear_combination hsum, Valuation.map_neg]
      exact w874173
  have w013222 : ∀ i j : Fin 4, W (v407895 D (u i / u j)) ≤ W η * W (u 0 + u 1) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [div_self (w713276 i)]
      simp [v407895]
    · rw [hom i j hij]
      exact mul_le_mul_right (w286148 i j hij) _
  have hpp : ∀ i j, pp D W u i j ≤ pp D W u 0 1 := by
    intro i j
    unfold pp
    rw [div_eq_mul_inv _ (n746359 W u ^ 2), div_eq_mul_inv _ (n746359 W u ^ 2)]
    refine mul_le_mul_left ?_ _
    rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow, w573381 i, w573381 j, w573381 0,
      hom 0 1 (by decide)]
    exact mul_le_mul_right (pow_le_pow_left' (w013222 i j) 7) _
  have hle : f670928 D W u ≤ o153732 D W u :=
    (Finset.sup_le fun c _ => hpp c.1 c.2).trans (le_max_left _ _)
  exact absurd hn (not_lt.mpr hle)

theorem w580326 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w897359 D u) (w579066 W : Valuation F Γ) (δ q : F → F) (η : F)
    (w974735 : ∀ a b, w579066 a < w579066 b → W a < W b) (hdn : ∀ a b, W a ≤ W b → w579066 a ≤ w579066 b)
    (h2 : w579066 2 < 1) (w739633 : (2 : F) ≠ 0) (hS : v088177 D w579066 u η)
    (w491845 : ∀ k, w579066 (u k) = n746359 w579066 u) (e0 : W (u 0) = W (u 1)) (e2 : W (u 2) = W (u 3))
    (hN : w623087 D W u) (hH : w579066 (v674267 D δ q u) < w579066 (η * u 0) ^ 2)
    (hA : v090508 2 W δ) (hq : ∀ g, W (q g) ≤ W g ^ 2)
    (w451795 : ∀ g h g' : F, g ≠ 0 → h ≠ 0 → g' ≠ 0 →
      W (v489398 D δ q (g * g') h - v489398 D δ q g h - v489398 D δ q g' h) ≤
        W 2 * max (size D W δ g h) (size D W δ g' h) ^ 2 ∧
      W (v489398 D δ q (-1) h - v407895 D h ^ 2) ≤ W 2 * W (v407895 D h) ^ 2 ∧
      W (v489398 D δ q h h - v407895 D h ^ 2) ≤ W 2 * W (v407895 D h) ^ 2 ∧ (W h ≤ 1 → W (1 + h) = 1 →
        W ((1 + h) ^ 2 * v489398 D δ q g (1 + h) - h ^ 2 * v489398 D δ q g h -
          h * v407895 D g * (v407895 D h - v407895 D g)) ≤
        W 2 * max (W (w403562 D δ g (1 + h))) (W (v407895 D g)) * W (v407895 D g))) :
    W (η ^ 2 * (u 0 + u 1)) * min (W (u 0 + u 2)) (W (u 0 + u 3)) ≤
      W (w793085 D δ u) ^ 2 * W (u 1 * u 3) := by
  have w713276 := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hs1 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hu0 := w713276 0
  have hu1 := w713276 1
  have hu2 := w713276 2
  have hu3 := w713276 3
  have w143865 : n746359 w579066 u ≠ 0 := by rw [← w491845 0]; simpa using hu0
  have w111874 : w579066 (u 0 + u 1) = n746359 w579066 u := hS.1 1 (by decide)
  have w946284 : w579066 (u 0 + u 2) = n746359 w579066 u := hS.1 2 (by decide)
  have w890304 : w579066 (u 1 + u 3) = n746359 w579066 u := by
    rw [show u 1 + u 3 = -(u 0 + u 2) by linear_combination hsum, Valuation.map_neg, w946284]
  have w939455 : w579066 (u 2 + u 3) = n746359 w579066 u := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg, w111874]
  have w800729 : ∀ k l, k ≠ l → w579066 (v407895 D (u k / u l) - η * (u k + u l)) < w579066 (η * (u k + u l)) :=
    fun k l w794563 => hS.2.1 k l w794563 (w491845 k) (w491845 l)
  have hη : η ≠ 0 := by
    intro h
    have := w800729 0 1 (by decide)
    rw [h, zero_mul, map_zero] at this
    exact absurd this (not_lt.mpr zero_le)
  have w841737 : w579066 η * n746359 w579066 u ≠ 0 := mul_ne_zero (by simpa using hη) w143865
  have hom : ∀ k l, k ≠ l → W (v407895 D (u k / u l)) = W η * W (u k + u l) := fun k l w794563 => by
    rw [← map_mul]; exact Valuation.map_eq_of_sub_lt _ (w974735 _ _ (w800729 k l w794563))
  have w424390 : ∀ k l, k ≠ l → w579066 (v407895 D (u k / u l)) = w579066 η * w579066 (u k + u l) := fun k l w794563 => by
    rw [← map_mul]; exact Valuation.map_eq_of_sub_lt _ (w800729 k l w794563)
  obtain ⟨U, hU⟩ : ∃ U, U = u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (u 0 + u 1) / u 3 := ⟨_, rfl⟩
  have w416294 : U ≠ 0 := by rw [hU]; exact div_ne_zero hu1 hu3
  have w055743 : b ≠ 0 := by rw [hb]; exact div_ne_zero hs1 hu3
  have hB : 1 + b = -u 2 / u 3 := by
    rw [hb]; field_simp; linear_combination hsum
  have hB0 : 1 + b ≠ 0 := by rw [hB]; exact div_ne_zero (neg_ne_zero.mpr hu2) hu3
  have w483185 : v407895 D (1 + b) = v407895 D (u 2 / u 3) := by rw [hB, neg_div, w549272]
  have w826361 : D b = -D (u 2 / u 3) := by
    have : b = -(u 2 / u 3) - 1 := by linear_combination hB
    rw [this, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have w559446 : v407895 D b = -(v407895 D (u 2 / u 3)) * u 2 / (u 0 + u 1) := by
    unfold v407895
    rw [w826361, hb]
    field_simp
    try ring
  have w499652 : w579066 (v407895 D U - η * (u 1 + u 3)) < w579066 η * n746359 w579066 u := by
    have := w800729 1 3 (by decide); rwa [map_mul, w890304, ← hU] at this
  have w417024 : w579066 (v407895 D (u 2 / u 3) - η * (u 2 + u 3)) < w579066 η * n746359 w579066 u := by
    have := w800729 2 3 (by decide); rwa [map_mul, w939455] at this
  have w416406 : v407895 D b - η * u 2 =
      -(v407895 D (u 2 / u 3) - η * (u 2 + u 3)) * u 2 / (u 0 + u 1) := by
    rw [w559446, show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum]
    field_simp
    ring
  have w779527 : w579066 (v407895 D b - η * u 2) < w579066 η * n746359 w579066 u := by
    rw [w416406, map_div₀, map_mul, Valuation.map_neg, w491845 2, w111874, mul_div_cancel_right₀ _ w143865]
    exact w417024
  have w168752 : w579066 (v407895 D b - v407895 D U - η * u 0) < w579066 η * n746359 w579066 u := by
    have e : v407895 D b - v407895 D U - η * u 0 =
        (v407895 D b - η * u 2) - (v407895 D U - η * (u 1 + u 3)) + 2 * (η * u 2) := by
      linear_combination (-η) * hsum
    rw [e]
    refine Valuation.map_add_lt _ (w020440 _ w779527 w499652) ?_
    apply w675441 w579066 h2 w841737
    rw [map_mul, map_mul, w491845 2]
  have w357042 : w579066 (v407895 D U) = w579066 η * n746359 w579066 u := by rw [hU, w424390 1 3 (by decide), w890304]
  have w094792 : w579066 (v407895 D (1 + b)) = w579066 η * n746359 w579066 u := by
    rw [w483185, w424390 2 3 (by decide), w939455]
  have w078001 : W (v407895 D U) = W η * W (u 1 + u 3) := by rw [hU]; exact hom 1 3 (by decide)
  have w785595 : W (v407895 D (1 + b)) = W η * W (u 0 + u 1) := by
    rw [w483185, hom 2 3 (by decide), show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum,
      Valuation.map_neg]
  have w393650 : W (v407895 D b) = W (η * u 3) := by
    have : W (v407895 D b) = W (η * u 2) :=
      Valuation.map_eq_of_sub_lt _ (w974735 _ _ (by rwa [map_mul, w491845 2]))
    rw [this, map_mul, map_mul, e2]
  have w564311 : W (v407895 D b - v407895 D U) = W (η * u 0) :=
    Valuation.map_eq_of_sub_lt _ (w974735 _ _ (by rwa [map_mul, w491845 0]))
  have w817237 : W (1 + b) = 1 := by
    rw [hB, map_div₀, Valuation.map_neg, e2, div_self (by simpa using hu3)]
  have w652863 : W b ≤ 1 := by
    rw [hb, map_div₀]; exact w397777 (by simpa using hu3) hN.2.2.le
  have w481964 : w579066 (1 + b) = 1 := by
    rw [hB, map_div₀, Valuation.map_neg, w491845 2, w491845 3, div_self w143865]
  have w372083 : w579066 b = 1 := by rw [hb, map_div₀, w111874, w491845 3, div_self w143865]
  have h2u : W (2 * u 0) < W (u 0 + u 1) :=
    w974735 _ _ (by rw [w111874]; exact w675441 w579066 h2 w143865 (by rw [map_mul, w491845 0]))
  have hK : W (u 0 + u 1) * W (u 3) < W (u 1 + u 3) * W (u 0) := by
    rw [e0]
    rcases lt_trichotomy (W (u 1)) (W (u 3)) with h | h | h
    · rw [Valuation.map_add_eq_of_lt_right _ h, mul_comm (W (u 3))]
      exact w391815 (by simpa using hu3) hN.2.1
    · have w573381 : ∀ k, W (u k) = W (u 1) := by
        intro k
        match k with
        | 0 => exact e0
        | 1 => rfl
        | 2 => rw [e2, h]
        | 3 => rw [h]
      have hz := w855934 D u W η w713276 hsum hom w573381 h2u hN.1
      rw [← h]
      exact w391815 (by simpa using hu1) hz
    · rw [Valuation.map_add_eq_of_lt_left _ h]
      exact w524862 hN.2.1 h.le (by simpa using hu1)
  have hK2 : W (u 0 + u 1) * W (u 1 + u 3) < W (u 3) * W (u 0) := by
    rw [e0]
    rcases le_total (W (u 1)) (W (u 3)) with h | h
    · have w000344 : W (u 1 + u 3) ≤ W (u 3) := (Valuation.map_add _ _ _).trans (max_le h le_rfl)
      rw [mul_comm (W (u 3))]
      exact w524862 hN.2.1 w000344 (by simpa using hu3)
    · have w038255 : W (u 1 + u 3) ≤ W (u 1) := (Valuation.map_add _ _ _).trans (max_le le_rfl h)
      exact w524862 hN.2.2 w038255 (by simpa using hu1)
  have w053404 : W (u 0 + u 1) < W (u 0) := by rw [e0]; exact hN.2.1
  obtain ⟨M', hM'⟩ : ∃ M', M' = b * (η * (u 1 + u 3)) * (η * u 0) := ⟨_, rfl⟩
  have w818382 : W (b * v407895 D U * (v407895 D b - v407895 D U)) = W M' := by
    rw [hM']; simp only [map_mul, w078001, w564311]
  have w204098 : w579066 M' = (w579066 η * n746359 w579066 u) ^ 2 := by
    rw [hM']; simp only [map_mul, w372083, w890304, w491845 0, one_mul, sq]
  have w964775 : M' * u 3 = η ^ 2 * (u 0 + u 1) * ((u 1 + u 3) * u 0) := by
    rw [hM', hb]; field_simp; try ring
  have w159814 : M' * u 3 ^ 2 = η ^ 2 * (u 0 + u 1) * (u 1 + u 3) * (u 3 * u 0) := by
    rw [hM', hb]; field_simp; try ring
  have w930250 : M' * u 3 = η ^ 2 * (u 0 + u 1) * (u 1 + u 3) * u 0 := by
    rw [w964775]; ring
  have hc1 : η ^ 2 * (u 0 + u 1) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hη) hs1
  have w009678 : η ^ 2 * (u 0 + u 1) * (u 1 + u 3) ≠ 0 := mul_ne_zero hc1 (hu.off 1 3 (by decide))
  have hqW : ∀ g, g ≠ 0 → W (q g / g ^ 2) ≤ 1 := fun g hg => by
    rw [map_div₀, map_pow]; exact w397777 (pow_ne_zero 2 (by simpa using hg)) (hq g)
  have hqd0 : ∀ g y, g ≠ 0 → w579066 (q g / g ^ 2 * y) ≤ w579066 y := fun g y hg => by
    rw [map_mul]
    have h1 : w579066 (q g) ≤ w579066 (g ^ 2) := hdn _ _ (by rw [map_pow]; exact hq g)
    have h3 : w579066 (q g / g ^ 2) ≤ 1 := by
      rw [map_div₀]; exact w397777 (by simpa using pow_ne_zero 2 hg) h1
    exact (mul_le_mul_left h3 _).trans_eq (one_mul _)
  have w074002 : W ((1 + b) ^ 2 * v407895 D (1 + b) ^ 2) < W M' := by
    have e : W ((1 + b) ^ 2 * v407895 D (1 + b) ^ 2) = W ((η * (u 0 + u 1)) ^ 2) := by
      simp only [map_mul, map_pow, w817237, w785595, one_pow, one_mul]
    rw [e]
    refine w625953 W (z := u 3) (P := (u 0 + u 1) * u 3) (Q := (u 1 + u 3) * u 0)
      (by ring) w964775 hc1 ?_
    rw [map_mul, map_mul]; exact hK
  have w811975 : W (b ^ 2 * (q U / U ^ 2 * v407895 D b ^ 2)) < W M' := by
    have e : W (b ^ 2 * (q U / U ^ 2 * v407895 D b ^ 2)) ≤ W (b ^ 2 * (η * u 3) ^ 2) := by
      rw [map_mul W (b ^ 2), map_mul W (q U / U ^ 2), map_pow W (v407895 D b), w393650,
        map_mul W (b ^ 2), map_pow W (η * u 3)]
      exact mul_le_mul_right ((mul_le_mul_left (hqW U w416294) _).trans_eq (one_mul _)) _
    refine e.trans_lt (w625953 W (z := u 3) (P := (u 0 + u 1) * u 3)
      (Q := (u 1 + u 3) * u 0) ?_ w964775 hc1 ?_)
    · rw [hb]; field_simp; try ring
    · rw [map_mul, map_mul]; exact hK
  have w424436 : W (b ^ 2 * (q b / b ^ 2 * v407895 D U ^ 2)) < W M' := by
    have e : W (b ^ 2 * (q b / b ^ 2 * v407895 D U ^ 2)) ≤ W (b ^ 2 * (η * (u 1 + u 3)) ^ 2) := by
      rw [map_mul W (b ^ 2), map_mul W (q b / b ^ 2), map_pow W (v407895 D U), w078001,
        map_mul W (b ^ 2), map_pow W (η * (u 1 + u 3)), map_mul W η]
      exact mul_le_mul_right ((mul_le_mul_left (hqW b w055743) _).trans_eq (one_mul _)) _
    refine e.trans_lt (w625953 W (z := u 3 ^ 2) (P := (u 0 + u 1) * (u 1 + u 3))
      (Q := u 3 * u 0) ?_ w159814 w009678 ?_)
    · rw [hb]; field_simp; try ring
    · rw [map_mul, map_mul]; exact hK2
  have w682172 : W (b ^ 2 * (v407895 D U * v407895 D b)) < W M' := by
    have e : W (b ^ 2 * (v407895 D U * v407895 D b)) = W (b ^ 2 * ((η * (u 1 + u 3)) * (η * u 3))) := by
      rw [map_mul W (b ^ 2), map_mul W (v407895 D U), w078001, w393650, ← map_mul W η (u 1 + u 3),
        ← map_mul W (η * (u 1 + u 3)) (η * u 3), ← map_mul W (b ^ 2)]
    rw [e]
    refine w625953 W (z := u 3) (P := u 0 + u 1) (Q := u 0) ?_ w930250 w009678 w053404
    rw [hb]; field_simp; try ring
  have w837062 : v674267 D δ q u = v489398 D δ q (-1 * U) (1 + b) := by
    unfold v674267; rw [hB, hU, neg_one_mul, neg_div, neg_div]
  obtain ⟨w926895, w521698⟩ : ∃ E, E = v489398 D δ q (-1 * U) (1 + b) - v489398 D δ q (-1) (1 + b) -
      v489398 D δ q U (1 + b) := ⟨_, rfl⟩
  obtain ⟨E2, w923551⟩ : ∃ E, E = v489398 D δ q (-1) (1 + b) - v407895 D (1 + b) ^ 2 := ⟨_, rfl⟩
  obtain ⟨w608183, w510014⟩ : ∃ E, E = (1 + b) ^ 2 * v489398 D δ q U (1 + b) - b ^ 2 * v489398 D δ q U b -
      b * v407895 D U * (v407895 D b - v407895 D U) := ⟨_, rfl⟩
  obtain ⟨c1, c2, -, -⟩ := w451795 (-1) (1 + b) U (by norm_num) hB0 w416294
  obtain ⟨-, -, -, w905775⟩ := w451795 U b U w416294 w055743 w416294
  have w004264 := w905775 w652863 w817237
  rw [← w521698] at c1
  rw [← w923551] at c2
  rw [← w510014] at w004264
  simp only [size] at c1
  have w522544 : δ 0 = 0 := by
    have := hA.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff _).mp (le_antisymm this zero_le)
  have hδ1 : W (δ 1) ≤ W 2 := by
    have := hA.mul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have w728815 : W (δ (-1)) ≤ W 2 := by
    have := hA.add 1 (-1)
    simp only [add_neg_cancel, w522544, map_one, Valuation.map_neg, max_self, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le (by rwa [Valuation.map_neg]) hδ1)
  have hjm : w403562 D δ (-1) (1 + b) * 2 = -δ (-1) * v407895 D (1 + b) := by
    unfold w403562 symbol v407895
    rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
    field_simp
    try ring
  have w762767 : W (w403562 D δ (-1) (1 + b)) ≤ W (v407895 D (1 + b)) := by
    refine w871833 (c := W 2) (by simpa using w739633) ?_
    rw [← map_mul, hjm, map_mul, Valuation.map_neg, mul_comm (W (v407895 D (1 + b)))]
    exact mul_le_mul_left w728815 _
  have w059553 : w579066 (v407895 D (-1)) = 0 := by simp [v407895]
  have w400209 : ∀ L', w579066 η * n746359 w579066 u ≤ L' → w579066 (w403562 D δ U (1 + b)) ≤ L' → w579066 w926895 ≤ w579066 2 * L' ^ 2 := by
    intro L' hL hj
    have w172686 : w579066 (v407895 D (1 + b)) ≤ L' := w094792.le.trans hL
    obtain ⟨w617143, w922698, w050641⟩ := w911042 w579066 W (v407895 D (-1)) (v407895 D (1 + b))
      (by rw [w059553]; exact zero_le) w172686
    obtain ⟨w020316, hz2, w382720⟩ := w911042 w579066 W (w403562 D δ (-1) (1 + b)) w617143
      ((hdn _ _ w762767).trans w172686) w050641
    obtain ⟨w209388, hz3, w280657⟩ := w911042 w579066 W (v407895 D U) (v407895 D (1 + b))
      (w357042.le.trans hL) w172686
    obtain ⟨w574720, w188328, w749645⟩ := w911042 w579066 W (w403562 D δ U (1 + b)) w209388 hj w280657
    obtain ⟨w251368, w083673, w167423⟩ := w911042 w579066 W w020316 w574720 w382720 w749645
    rw [← w922698, ← hz2, ← hz3, ← w188328, ← w083673] at c1
    have := hdn _ _ (c1.trans_eq (by rw [map_mul, map_pow]) : _ ≤ W (2 * w251368 ^ 2))
    rw [map_mul, map_pow] at this
    exact this.trans (mul_le_mul_right (pow_le_pow_left' w167423 2) _)
  have w238992 : w579066 E2 ≤ w579066 2 * (w579066 η * n746359 w579066 u) ^ 2 := by
    have := hdn _ _ (c2.trans_eq (by rw [map_mul, map_pow]) : _ ≤ W (2 * v407895 D (1 + b) ^ 2))
    rwa [map_mul, map_pow, w094792] at this
  have w370334 : ∀ L', w579066 η * n746359 w579066 u ≤ L' → w579066 (w403562 D δ U (1 + b)) ≤ L' →
      w579066 w608183 ≤ w579066 2 * L' * (w579066 η * n746359 w579066 u) := by
    intro L' hL hj
    obtain ⟨w640571, w007056, w102761⟩ := w911042 w579066 W (w403562 D δ U (1 + b)) (v407895 D U) hj
      (w357042.le.trans hL)
    rw [← w007056] at w004264
    have := hdn _ _ (w004264.trans_eq (by rw [map_mul, map_mul]) : _ ≤ W (2 * w640571 * v407895 D U))
    rw [map_mul, map_mul, w357042] at this
    exact this.trans (mul_le_mul_left (mul_le_mul_right w102761 _) _)
  have w152520 : w579066 (v674267 D δ q u) < (w579066 η * n746359 w579066 u) ^ 2 := by
    have := hH; rwa [map_mul, w491845 0] at this
  have w005394 : w579066 (w403562 D δ U (1 + b)) ≤ w579066 η * n746359 w579066 u := by
    by_contra hc
    rw [not_le] at hc
    have hj0 : w579066 (w403562 D δ U (1 + b)) ≠ 0 := (zero_le.trans_lt hc).ne'
    have hsq : (w579066 η * n746359 w579066 u) ^ 2 < w579066 (w403562 D δ U (1 + b)) ^ 2 := w276703 hc
    have e : w403562 D δ U (1 + b) ^ 2 = v674267 D δ q u - w926895 - v407895 D (1 + b) ^ 2 - E2 -
        (q U / U ^ 2 * v407895 D (1 + b) ^ 2 + q (1 + b) / (1 + b) ^ 2 * v407895 D U ^ 2 +
          v407895 D U * v407895 D (1 + b)) := by
      rw [w521698, w923551, w837062]; unfold v489398; ring
    have hlt : w579066 (w403562 D δ U (1 + b) ^ 2) < w579066 (w403562 D δ U (1 + b)) ^ 2 := by
      rw [e]
      refine w020440 _ (w020440 _ (w020440 _
        (w020440 _ (w152520.trans hsq) ?_) ?_) ?_) ?_
      · exact w675441 w579066 h2 (pow_ne_zero 2 hj0) (w400209 _ hc.le le_rfl)
      · rw [map_pow, w094792]; exact hsq
      · exact (w675441 w579066 h2 (pow_ne_zero 2 w841737) w238992).trans hsq
      · refine lt_of_le_of_lt ?_ hsq
        refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
        · exact (hqd0 _ _ w416294).trans (le_of_eq (by rw [map_pow, w094792]))
        · exact (hqd0 _ _ hB0).trans (le_of_eq (by rw [map_pow, w357042]))
        · exact le_of_eq (by rw [map_mul, w357042, w094792, sq])
    rw [map_pow] at hlt
    exact lt_irrefl _ hlt
  have w759487 : b ^ 2 * w403562 D δ U b ^ 2 = -(b * v407895 D U * (v407895 D b - v407895 D U)) +
      ((1 + b) ^ 2 * v674267 D δ q u - (1 + b) ^ 2 * w926895 - (1 + b) ^ 2 * v407895 D (1 + b) ^ 2 -
        (1 + b) ^ 2 * E2 - w608183 - b ^ 2 * (q U / U ^ 2 * v407895 D b ^ 2) -
        b ^ 2 * (q b / b ^ 2 * v407895 D U ^ 2) - b ^ 2 * (v407895 D U * v407895 D b)) := by
    rw [w521698, w923551, w510014, w837062]; unfold v489398; ring
  have w705332 : ∀ x, w579066 ((1 + b) ^ 2 * x) = w579066 x := fun x => by
    rw [map_mul, map_pow, w481964, one_pow, one_mul]
  have T1 : W ((1 + b) ^ 2 * v674267 D δ q u) < W M' :=
    w974735 _ _ (by rw [w705332, w204098]; exact w152520)
  have w276988 : W ((1 + b) ^ 2 * w926895) < W M' := by
    refine w974735 _ _ ?_
    rw [w705332, w204098]
    exact w675441 w579066 h2 (pow_ne_zero 2 w841737) (w400209 _ le_rfl w005394)
  have w561525 : W ((1 + b) ^ 2 * E2) < W M' :=
    w974735 _ _ (by rw [w705332, w204098]; exact w675441 w579066 h2 (pow_ne_zero 2 w841737) w238992)
  have T5 : W w608183 < W M' :=
    w974735 _ _ (by
      rw [w204098]
      exact w675441 w579066 h2 (pow_ne_zero 2 w841737)
        ((w370334 _ le_rfl w005394).trans_eq (by rw [mul_assoc, sq])))
  have hR := w020440 W (w020440 W (w020440 W
    (w020440 W (w020440 W (w020440 W
      (w020440 W T1 w276988) w074002) w561525) T5) w811975) w424436) w682172
  have w550566 : W (b ^ 2 * w403562 D δ U b ^ 2) = W M' := by
    rw [w759487, Valuation.map_add_eq_of_lt_left, Valuation.map_neg, w818382]
    rwa [Valuation.map_neg, w818382]
  have w257781 : w793085 D δ u = (u 0 + u 1) * w403562 D δ U b / (u 1 * u 3) := by
    unfold w793085; rw [← hU, ← hb]
  have e1 : w793085 D δ u ^ 2 * (u 1 * u 3) * u 1 = b ^ 2 * w403562 D δ U b ^ 2 * u 3 := by
    rw [w257781, hb]; field_simp; try ring
  have w376330 : M' * u 3 = η ^ 2 * (u 0 + u 1) * (u 0 + u 2) * -u 0 := by
    rw [w964775]; linear_combination (η ^ 2 * (u 0 + u 1) * u 0) * hsum
  have key : W (w793085 D δ u ^ 2 * (u 1 * u 3)) = W (η ^ 2 * (u 0 + u 1)) * W (u 0 + u 2) := by
    apply w468118 (c := W (u 1)) (by simpa using hu1)
    rw [← map_mul W (w793085 D δ u ^ 2 * (u 1 * u 3)) (u 1), e1,
      map_mul W (b ^ 2 * w403562 D δ U b ^ 2) (u 3), w550566, ← map_mul W M' (u 3), w376330,
      map_mul W (η ^ 2 * (u 0 + u 1) * (u 0 + u 2)) (-u 0),
      map_mul W (η ^ 2 * (u 0 + u 1)) (u 0 + u 2), Valuation.map_neg, e0]
  rw [← map_pow, ← map_mul W (w793085 D δ u ^ 2) (u 1 * u 3), key]
  exact mul_le_mul_right (min_le_left _ _) _

theorem w875696 (hL : Loc) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D)
    (q : S.Dir → F → F) (hF : ∀ d, w702175 (S.w d) (S.δ d) (q d)) (η : F)
    (hS : v088177 D S.w579066 u η) (w387345 : v721114 D S q u η) (d : S.Dir) (hN : w623087 D (S.w d) u) :
    S.w d (η ^ 2 * (u 0 + u 1)) * min (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3)) ≤
      S.w d (w793085 D (S.δ d) u) ^ 2 * S.w d (u 1 * u 3) := by
  have hdn : ∀ a b, S.w d a ≤ S.w d b → S.w579066 a ≤ S.w579066 b := fun a b h => w102820 S d h
  have w974735 : ∀ a b, S.w579066 a < S.w579066 b → S.w d a < S.w d b := fun a b h => w899637 S d h
  obtain ⟨w491845, e0, e2⟩ := w096152 D u hu S.w579066 (S.w d) hdn η hS hN.2.1 hN.2.2
  have w739633 : (2 : F) ≠ 0 := by
    have : (algebraMap K F) 2 ≠ 0 := (_root_.map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hH := w387345 w491845 1 d
  simp only [Equiv.Perm.coe_one, Function.comp_id] at hH
  exact w580326 D u hu S.w579066 (S.w d) (S.δ d) (q d) η w974735 hdn (by simpa using S.small)
    w739633 hS w491845 e0 e2 hN hH (S.ap d) (hF d).bound
    (hL.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) (w280035 S d) (S.ap d) (hF d))

theorem w972825 {G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (e x1 w862646 m M a1 a2 a3 b c A J P : G) (hmM : m + M = x1 + w862646) (hM1 : x1 ≤ M) (hM3 : w862646 ≤ M)
    (w406952 : M = x1 ∨ M = w862646) (hbc : b + c = a2 + a3) (w970366 : c ≤ A) (hA : A = a1 ∨ A = a2 ∨ A = a3)
    (hj : 2 • e + a1 + b ≤ 2 • J + (x1 + w862646))
    (w254759 : x1 + x1 + 7 • (e + a1) - 2 • M ≤ P) (h23 : w862646 + w862646 + 7 • (e + a1) - 2 • M ≤ P)
    (w574193 : x1 + w862646 + 7 • (e + a2) - 2 • M ≤ P) (w214862 : x1 + w862646 + 7 • (e + a3) - 2 • M ≤ P) :
    98 • e + 28 • (a1 + a2 + a3) + 14 • A ≤
      6 • (m - M + P) + 8 • (x1 + x1 + w862646 + w862646 + 7 • J + 3 • M) := by
  have hP : x1 + w862646 + 7 • (e + A) - 2 • M ≤ P := by
    rcases hA with rfl | rfl | rfl
    · rcases w406952 with rfl | rfl
      · refine le_trans ?_ w254759
        gcongr
      · refine le_trans ?_ h23
        gcongr
    · exact w574193
    · exact w214862
  rw [← sub_nonneg]
  have key : 6 • (m - M + P) + 8 • (x1 + x1 + w862646 + w862646 + 7 • J + 3 • M) -
      (98 • e + 28 • (a1 + a2 + a3) + 14 • A) =
      6 • (P - (x1 + w862646 + 7 • (e + A) - 2 • M)) + 28 • (2 • J + (x1 + w862646) - (2 • e + a1 + b)) +
        28 • (A - c) + 6 • (m + M - (x1 + w862646)) - 28 • (a2 + a3 - (b + c)) := by
    abel
  rw [key, hmM, hbc, sub_self, sub_self, smul_zero, smul_zero, add_zero, sub_zero]
  exact add_nonneg (add_nonneg (nsmul_nonneg (sub_nonneg.2 hP) _)
    (nsmul_nonneg (sub_nonneg.2 hj) _)) (nsmul_nonneg (sub_nonneg.2 w970366) _)

theorem w060073 {e : Γ} (he : e ≠ 0) :
    ∃ E : ℝ ×ₗ ℤ, e = ((Multiplicative.ofAdd E : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨E, h⟩ := WithZero.ne_zero_iff_exists.mp he
  exact ⟨Multiplicative.toAdd E, h.symm⟩

theorem w389190 (e x1 w862646 a1 a2 a3 J P : Γ) (he : e ≠ 0) (h1 : x1 ≠ 0) (h3 : w862646 ≠ 0)
    (w350689 : a1 ≠ 0) (w158765 : a2 ≠ 0) (w773225 : a3 ≠ 0)
    (hj : e ^ 2 * a1 * min a2 a3 ≤ J ^ 2 * (x1 * w862646))
    (w254759 : x1 * x1 * (e * a1) ^ 7 / max x1 w862646 ^ 2 ≤ P)
    (h23 : w862646 * w862646 * (e * a1) ^ 7 / max x1 w862646 ^ 2 ≤ P)
    (w574193 : x1 * w862646 * (e * a2) ^ 7 / max x1 w862646 ^ 2 ≤ P)
    (w214862 : x1 * w862646 * (e * a3) ^ 7 / max x1 w862646 ^ 2 ≤ P) :
    e ^ 98 * (a1 * a2 * a3) ^ 28 * max a1 (max a2 a3) ^ 14 ≤
      (min x1 w862646 / max x1 w862646 * P) ^ 6 * (x1 * x1 * w862646 * w862646 * J ^ 7 * max x1 w862646 ^ 3) ^ 8 := by
  have w055743 : min a2 a3 ≠ 0 := by rcases min_choice a2 a3 with h | h <;> rw [h] <;> assumption
  have hc0 : max a2 a3 ≠ 0 := by rcases max_choice a2 a3 with h | h <;> rw [h] <;> assumption
  have hm0 : min x1 w862646 ≠ 0 := by rcases min_choice x1 w862646 with h | h <;> rw [h] <;> assumption
  have w646646 : max x1 w862646 ≠ 0 := by rcases max_choice x1 w862646 with h | h <;> rw [h] <;> assumption
  have w671926 : max a1 (max a2 a3) ≠ 0 := by
    rcases max_choice a1 (max a2 a3) with h | h <;> rw [h] <;> assumption
  have w513829 : J ≠ 0 := by
    rintro rfl
    have : e ^ 2 * a1 * min a2 a3 = 0 := le_antisymm (by simpa using hj) zero_le
    simp [he, w350689, w055743] at this
  have hP : P ≠ 0 := by
    rintro rfl
    have : x1 * w862646 * (e * a2) ^ 7 / max x1 w862646 ^ 2 = 0 := le_antisymm w574193 zero_le
    simp [he, h1, h3, w158765, w646646] at this
  have hmM := min_mul_max x1 w862646
  have hM1 : x1 ≤ max x1 w862646 := le_max_left _ _
  have hM3 : w862646 ≤ max x1 w862646 := le_max_right _ _
  have w406952 := max_choice x1 w862646
  have hbc := min_mul_max a2 a3
  have w970366 : max a2 a3 ≤ max a1 (max a2 a3) := le_max_right _ _
  have hA : max a1 (max a2 a3) = a1 ∨ max a1 (max a2 a3) = a2 ∨ max a1 (max a2 a3) = a3 := by
    rcases max_choice a1 (max a2 a3) with h | h
    · exact Or.inl h
    · rw [h]
      rcases max_choice a2 a3 with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
  generalize max a1 (max a2 a3) = A at *
  generalize max a2 a3 = c at *
  generalize min a2 a3 = b at *
  generalize max x1 w862646 = M at *
  generalize min x1 w862646 = m at *
  obtain ⟨E, rfl⟩ := w060073 he
  obtain ⟨w778853, rfl⟩ := w060073 h1
  obtain ⟨w441309, rfl⟩ := w060073 h3
  obtain ⟨A1, rfl⟩ := w060073 w350689
  obtain ⟨A2, rfl⟩ := w060073 w158765
  obtain ⟨w800264, rfl⟩ := w060073 w773225
  obtain ⟨J', rfl⟩ := w060073 w513829
  obtain ⟨P', rfl⟩ := w060073 hP
  obtain ⟨m', rfl⟩ := w060073 hm0
  obtain ⟨M', rfl⟩ := w060073 w646646
  obtain ⟨b', rfl⟩ := w060073 w055743
  obtain ⟨c', rfl⟩ := w060073 hc0
  obtain ⟨A', rfl⟩ := w060073 w671926
  simp only [← WithZero.coe_mul, ← WithZero.coe_pow, ← WithZero.coe_div, ← ofAdd_add,
    ← ofAdd_nsmul, ← ofAdd_sub, WithZero.coe_le_coe, Multiplicative.ofAdd_le, WithZero.coe_inj,
    EmbeddingLike.apply_eq_iff_eq] at *
  exact w972825 E w778853 w441309 m' M' A1 A2 w800264 b' c' A' J' P' hmM hM1 hM3 w406952 hbc w970366 hA hj
    w254759 h23 w574193 w214862

theorem w492975 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D) (η : F) (hS : v088177 D S.w579066 u η)
    (d : S.Dir) (hN : w623087 D (S.w d) u)
    (hj : S.w d (η ^ 2 * (u 0 + u 1)) * min (S.w d (u 0 + u 2)) (S.w d (u 0 + u 3)) ≤
      S.w d (w793085 D (S.δ d) u) ^ 2 * S.w d (u 1 * u 3)) :
    V (S.w d) u η ≤ w450672 D (S.w d) (S.δ d) u := by
  obtain ⟨hnn, w213027, w302605⟩ := hN
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have hw0 : S.w d (u 0) = S.w d (u 1) := by
    have := Valuation.map_add_eq_of_lt_right (S.w d) (x := u 0 + u 1) (y := -u 1)
      (by rwa [Valuation.map_neg])
    rwa [add_neg_cancel_right, Valuation.map_neg] at this
  have w803544 : S.w d (u 2 + u 3) = S.w d (u 0 + u 1) := by rw [h23, Valuation.map_neg]
  have w503105 : S.w d (u 2) = S.w d (u 3) := by
    have := Valuation.map_add_eq_of_lt_right (S.w d) (x := u 2 + u 3) (y := -u 3)
      (by rw [Valuation.map_neg, w803544]; exact w302605)
    rwa [add_neg_cancel_right, Valuation.map_neg] at this
  have hlt : ∀ k, S.w d (u 0 + u 1) < S.w d (u k) := by
    intro k
    fin_cases k
    · simpa [hw0] using w213027
    · simpa using w213027
    · simpa [w503105] using w302605
    · simpa using w302605
  have w491845 : ∀ k, S.w579066 (u k) = n746359 S.w579066 u := by
    intro k
    refine le_antisymm (Finset.le_sup (f := fun i => S.w579066 (u i)) (Finset.mem_univ k)) ?_
    by_contra hc
    replace hc := lt_of_not_ge hc
    rw [← hS.1 1 (by decide)] at hc
    exact lt_asymm (hlt k) (w899637 S d hc)
  have hom : ∀ k l, k ≠ l → S.w d (v407895 D (u k / u l)) = S.w d η * S.w d (u k + u l) := by
    intro k l w794563
    have h := w899637 S d (hS.2.1 k l w794563 (w491845 k) (w491845 l))
    rw [Valuation.map_eq_of_sub_lt _ h, map_mul]
  have hpp : ∀ k l, k ≠ l → pp D (S.w d) u k l =
      S.w d (u k) * S.w d (u l) * (S.w d η * S.w d (u k + u l)) ^ 7 / n746359 (S.w d) u ^ 2 := by
    intro k l w794563
    simp only [pp, map_mul, map_pow, hom k l w794563]
  have hep : ∀ k l, pp D (S.w d) u k l ≤ f670928 D (S.w d) u := fun k l =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2) (Finset.mem_univ (k, l))
  have hnA : n746359 (S.w d) u = max (S.w d (u 1)) (S.w d (u 3)) := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [hw0, w503105]
    · exact max_le (Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3))
  have w890153 : v081207 (S.w d) u = min (S.w d (u 1)) (S.w d (u 3)) / n746359 (S.w d) u := by
    simp only [v081207, hw0, w503105, max_self]
  refine le_max_of_le_right (le_max_of_le_left ?_)
  simp only [w439130.w559789.w541482, show w623087 D (S.w d) u from ⟨hnn, w213027, w302605⟩, ↓reduceIte]
  by_cases he : S.w d η = 0
  · simp [V, he]
  have hx : ∀ k, S.w d (u k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).mpr (hu.ne k)
  have ha : ∀ k, k ≠ 0 → S.w d (u 0 + u k) ≠ 0 := fun k hk =>
    (Valuation.ne_zero_iff _).mpr (hu.off 0 k hk.symm)
  simp only [map_mul, map_pow] at hj
  have w254759 := hep 0 1
  rw [hpp 0 1 (by decide), hw0, hnA] at w254759
  have w733159 := hep 2 3
  rw [hpp 2 3 (by decide), w503105, w803544, hnA] at w733159
  have w574193 := hep 0 2
  rw [hpp 0 2 (by decide), hw0, w503105, hnA] at w574193
  have w214862 := hep 0 3
  rw [hpp 0 3 (by decide), hw0, hnA] at w214862
  rw [w890153, hnA, Fin.prod_univ_four]
  simp only [V, map_mul, map_pow]
  rw [hw0, w503105]
  exact w389190 _ _ _ _ _ _ _ _ he (hx 1) (hx 3) (ha 1 (by decide)) (ha 2 (by decide))
    (ha 3 (by decide)) hj w254759 w733159 w574193 w214862

theorem w458108 (i : Fin 3) : swap (1 : Fin 4) i.succ 0 = 0 :=
  swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm

theorem w624472 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun k _ =>
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ k))
  · refine Finset.sup_le fun k _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm k))
    simpa using this

theorem w592946 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (k l : Fin 4) :
    pp D w (u ∘ σ) k l = pp D w u (σ k) (σ l) := by
  unfold w439130.w559789.pp
  rw [w624472]
  rfl

theorem w505191 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    f670928 D w (u ∘ σ) = f670928 D w u := by
  unfold w439130.w559789.f670928
  simp only [w592946]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem w794678 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (η : F)
    (i : Fin 3) : V w (w694462 i u) η = V w u η := by
  fin_cases i
  · show V w (u ∘ swap 1 1) η = _
    rw [swap_self]
    rfl
  · show V w (u ∘ swap 1 2) η = _
    have e0 : swap (1 : Fin 4) 2 0 = 0 := by decide
    have e1 : swap (1 : Fin 4) 2 1 = 2 := by decide
    have e2 : swap (1 : Fin 4) 2 2 = 1 := by decide
    have w694113 : swap (1 : Fin 4) 2 3 = 3 := by decide
    simp only [V, Function.comp_apply, e0, e1, e2, w694113]
    rw [mul_comm (w (u 0 + u 2)) (w (u 0 + u 1)), max_left_comm]
  · show V w (u ∘ swap 1 3) η = _
    have e0 : swap (1 : Fin 4) 3 0 = 0 := by decide
    have e1 : swap (1 : Fin 4) 3 1 = 3 := by decide
    have e2 : swap (1 : Fin 4) 3 2 = 2 := by decide
    have w694113 : swap (1 : Fin 4) 3 3 = 1 := by decide
    simp only [V, Function.comp_apply, e0, e1, e2, w694113]
    have hp : w (u 0 + u 3) * w (u 0 + u 2) * w (u 0 + u 1) =
        w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3) := by
      rw [mul_comm (w (u 0 + u 3)) (w (u 0 + u 2)), mul_right_comm,
        mul_comm (w (u 0 + u 2)) (w (u 0 + u 1))]
    have hm : max (w (u 0 + u 3)) (max (w (u 0 + u 2)) (w (u 0 + u 1))) =
        max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
      rw [max_comm (w (u 0 + u 2)) (w (u 0 + u 1)), max_left_comm,
        max_comm (w (u 0 + u 3)) (w (u 0 + u 2))]
    rw [hp, hm]

theorem w507746 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (q : S.Dir → F → F) (u : Fin 4 → F) (η : F) (i : Fin 3)
    (hu : w897359 D u) (hS : v088177 D S.w579066 u η) (w387345 : v721114 D S q u η) :
    w897359 D (w694462 i u) ∧ v088177 D S.w579066 (w694462 i u) η ∧ v721114 D S q (w694462 i u) η ∧
      ∀ w : Valuation F Γ, f670928 D w (w694462 i u) = f670928 D w u ∧ V w (w694462 i u) η = V w u η := by
  obtain ⟨τ, hτ⟩ : ∃ τ : Perm (Fin 4), τ = swap 1 i.succ := ⟨_, rfl⟩
  have ht : w694462 i u = u ∘ τ := by rw [hτ]; rfl
  have h0 : τ 0 = 0 := by rw [hτ]; exact w458108 i
  have w632879 : ∀ k, τ (τ k) = k := fun k => by rw [hτ]; exact swap_apply_self _ _ _
  have w713276 : ∀ k, k ≠ 0 → τ k ≠ 0 := fun k hk e => hk (by rw [← w632879 k, e, h0])
  refine ⟨?_, ?_, ?_, fun w => ⟨?_, w794678 w u η i⟩⟩ <;> rw [ht]
  · refine ⟨(Equiv.sum_comp τ u).trans hu.eq, fun k => hu.ne _,
      fun k l w794563 => hu.off _ _ (τ.injective.ne w794563), ?_⟩
    obtain ⟨k, l, h⟩ := hu.w727026
    exact ⟨τ k, τ l, by simp only [Function.comp_apply, w632879]; exact h⟩
  · obtain ⟨h1, h2, h3⟩ := hS
    refine ⟨fun k hk => ?_, fun k l w794563 hk hl => ?_, fun k l w794563 h => ?_⟩
    · rw [w624472]
      show S.w579066 (u (τ 0) + u (τ k)) = _
      rw [h0]
      exact h1 _ (w713276 k hk)
    · rw [w624472] at hk hl
      exact h2 _ _ (τ.injective.ne w794563) hk hl
    · rw [w624472] at h
      rw [w592946, w505191]
      exact h3 _ _ (τ.injective.ne w794563) h
  · intro w491845 σ d
    have w167001 : ∀ k, S.w579066 (u k) = n746359 S.w579066 u := fun k => by
      have := w491845 (τ k)
      rwa [w624472, Function.comp_apply, w632879] at this
    have := w387345 w167001 (τ * σ) d
    rw [Perm.coe_mul] at this
    show S.w579066 (v674267 D (S.δ d) (q d) (u ∘ (τ ∘ σ))) < S.w579066 (η * u (τ 0)) ^ 2
    rw [h0]
    exact this
  · exact w505191 D w u τ

theorem w639815 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (η : F)
    (hsum : ∑ i, u i = 0) (hη : η ≠ 0) (hoff : ∀ i j, i ≠ j → u i + u j ≠ 0)
    (h : ∀ m : Fin 4, m ≠ 0 → w (w334975 u η m) = V w u η) :
    ∀ i j k l, i ≠ j → k ≠ l → w (u i + u j) = w (u k + u l) := by
  have hC : w η ^ 98 * (w (u 0 + u 1) * w (u 0 + u 2) * w (u 0 + u 3)) ^ 28 ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ ((map_ne_zero w).mpr hη)) (pow_ne_zero _ ?_)
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_ <;> refine (map_ne_zero w).mpr (hoff _ _ ?_) <;>
      decide
  have hM : ∀ m : Fin 4, m ≠ 0 →
      w (u 0 + u m) = max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
    intro m hm
    have e := h m hm
    simp only [w334975, V, map_mul, map_pow] at e
    have e2 := mul_left_cancel₀ hC e
    exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp e2
  have h1 := hM 1 (by decide)
  have h2 := hM 2 (by decide)
  have h3 := hM 3 (by decide)
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    simpa [Fin.sum_univ_four] using hsum
  have w824796 : u 1 + u 2 = -(u 0 + u 3) := by linear_combination hs
  have w499652 : u 1 + u 3 = -(u 0 + u 2) := by linear_combination hs
  have w417024 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hs
  have w264725 : ∀ i j : Fin 4, i ≠ j →
      w (u i + u j) = max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at * <;>
      first
      | exact h1 | exact h2 | exact h3
      | (rw [add_comm]; first | exact h1 | exact h2 | exact h3)
      | (rw [w824796, Valuation.map_neg]; exact h3)
      | (rw [w499652, Valuation.map_neg]; exact h2)
      | (rw [w417024, Valuation.map_neg]; exact h1)
      | (rw [add_comm, w824796, Valuation.map_neg]; exact h3)
      | (rw [add_comm, w499652, Valuation.map_neg]; exact h2)
      | (rw [add_comm, w417024, Valuation.map_neg]; exact h1)
  intro i j k l hij w794563
  rw [w264725 i j hij, w264725 k l w794563]

theorem w736516 {F : Type} [Field F] (w : Valuation F Γ) (a b c e : F)
    (hs : a + b + c + e = 0) (h1 : w (a + b) = w (a + c)) (h2 : w (c + e) = w (a + c))
    (hb : w b < w c) (he : w e < w a) : False := by
  have hac : w (a + c) = w (b + e) := by
    rw [← Valuation.map_neg w (a + c)]
    congr 1
    linear_combination -hs
  have hbe := w.map_add b e
  rcases le_or_gt (w c) (w a) with hca | hca
  · have hab : w (a + b) = w a := w.map_add_eq_of_lt_left (hb.trans_le hca)
    have h3 := hbe.trans_lt (max_lt (hb.trans_le hca) he)
    rw [← hac, ← h1, hab] at h3
    exact lt_irrefl _ h3
  · have hce : w (c + e) = w c := w.map_add_eq_of_lt_left (he.trans hca)
    have h3 := hbe.trans_lt (max_lt hb (he.trans hca))
    rw [← hac, ← h2, hce] at h3
    exact lt_irrefl _ h3

theorem w477042 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (S : v895175 2 K F D) (d : S.Dir) (x z : Fin 4)
    (hx : S.w579066 (u x) = n746359 S.w579066 u) (hz : S.w579066 (u z) ≠ n746359 S.w579066 u) :
    S.w d (u z) < S.w d (u x) := by
  have hle : S.w579066 (u z) ≤ n746359 S.w579066 u :=
    Finset.le_sup (f := fun i => S.w579066 (u i)) (Finset.mem_univ z)
  exact w899637 S d ((lt_of_le_of_ne hle hz).trans_eq hx.symm)

theorem w240370 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) :
    0 < n746359 w u ^ 2 := by
  have h0 : 0 < w (u 0) := pos_iff_ne_zero.mpr ((w.ne_zero_iff).mpr (hu.ne 0))
  have hle : w (u 0) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  exact pow_pos (h0.trans_le hle) 2

theorem w582516 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) (x : Fin 4) :
    pp D w u x x = 0 := by
  simp [pp, v407895, div_self (hu.ne x)]

theorem w640575 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (x y : Fin 4) :
    pp D w u x y = pp D w u y x := by
  unfold pp
  congr 1
  have hom : v407895 D (u y / u x) = -v407895 D (u x / u y) := by
    rw [← inv_div, v407895, v407895, Derivation.leibniz_inv, smul_eq_mul]
    by_cases ha : u x / u y = 0
    · simp [ha]
    · field_simp
  rw [hom, show u y * u x * (-v407895 D (u x / u y)) ^ 7 = -(u x * u y * v407895 D (u x / u y) ^ 7) by
    ring, Valuation.map_neg]

theorem w841508 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (σ : Perm (Fin 4))
    (a b : Fin 4) : pp D w (u ∘ σ) a b = pp D w u (σ a) (σ b) := by
  have hN : n746359 w (u ∘ σ) = n746359 w u := by
    unfold n746359
    apply le_antisymm <;> apply Finset.sup_le <;> intro i _
    · exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
    · simpa using Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
  simp only [pp, hN, Function.comp]

theorem w150378 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (S : v895175 2 K F D) (η : F)
    (hS : v088177 D S.w579066 u η) (d : S.Dir)
    (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l)) (x y : Fin 4)
    (hxy : x ≠ y) (hx : S.w579066 (u x) = n746359 S.w579066 u) (hy : S.w579066 (u y) = n746359 S.w579066 u) :
    pp D (S.w d) u x y =
      S.w d (u x * u y) * (S.w d η * S.w d (u 0 + u 1)) ^ 7 / n746359 (S.w d) u ^ 2 := by
  have h2 := w899637 S d (hS.2.1 x y hxy hx hy)
  have h3 : S.w d (v407895 D (u x / u y)) = S.w d (η * (u x + u y)) :=
    Valuation.map_eq_of_sub_lt _ h2
  unfold pp
  simp only [map_mul, map_pow, h3]
  rw [h x y 0 1 hxy (by decide)]

theorem w216982 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D) (η : F)
    (hS : v088177 D S.w579066 u η) (d : S.Dir)
    (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l))
    (x x' y y' : Fin 4) (h1 : x ≠ x') (h2 : x ≠ y) (h3 : x ≠ y') (h4 : x' ≠ y)
    (h5 : x' ≠ y') (w911673 : y ≠ y') (hs : u x + u x' + u y + u y' = 0)
    (hx : S.w579066 (u x) = n746359 S.w579066 u) (hy : S.w579066 (u y) = n746359 S.w579066 u) :
    pp D (S.w d) u x y ≤ pp D (S.w d) u x x' ∨ pp D (S.w d) u x y ≤ pp D (S.w d) u y y' := by
  by_contra hc
  push Not at hc
  obtain ⟨hc1, w009678⟩ := hc
  have key : ∀ a b c : Fin 4, a ≠ b → a ≠ c → S.w579066 (u a) = n746359 S.w579066 u →
      S.w579066 (u c) = n746359 S.w579066 u → pp D (S.w d) u a b < pp D (S.w d) u a c →
      S.w d (u b) < S.w d (u c) := by
    intro a b c hab hac ha hc hlt
    by_cases hb : S.w579066 (u b) = n746359 S.w579066 u
    · rw [w150378 u S η hS d h a b hab ha hb,
        w150378 u S η hS d h a c hac ha hc] at hlt
      have hm : S.w d (u a * u b) < S.w d (u a * u c) := lt_of_not_ge fun hle =>
        hlt.not_ge (by
          simp only [div_eq_mul_inv]
          exact mul_le_mul_left (mul_le_mul_left hle _) _)
      rw [map_mul, map_mul] at hm
      exact lt_of_not_ge fun hle => hm.not_ge (mul_le_mul_right hle _)
    · exact w477042 u S d c b hc hb
  have hb := key x x' y h1 h2 hx hy hc1
  have he := key y y' x w911673 h2.symm hy hx (by rw [w640575 D u _ y x]; exact w009678)
  exact w736516 (S.w d) (u x) (u x') (u y) (u y') hs (h x x' x y h1 h2)
    (h y y' x y w911673 h2) hb he

theorem w607782 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D) (η : F)
    (hS : v088177 D S.w579066 u η) (d : S.Dir)
    (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l))
    (k l m n : Fin 4) (w794563 : k ≠ l) (w815056 : k ≠ m) (w999132 : k ≠ n) (hlm : l ≠ m) (hln : l ≠ n)
    (hmn : m ≠ n) (hs : u k + u l + u m + u n = 0) (x y : Fin 4) (hxy : x ≠ y)
    (hx : S.w579066 (u x) = n746359 S.w579066 u) (hy : S.w579066 (u y) = n746359 S.w579066 u) :
    pp D (S.w d) u x y ≤ max (pp D (S.w d) u k l) (pp D (S.w d) u m n) := by
  have fin : ∀ a b, (k = a ∧ l = b ∨ l = a ∧ k = b ∨ m = a ∧ n = b ∨ n = a ∧ m = b) →
      pp D (S.w d) u a b ≤ max (pp D (S.w d) u k l) (pp D (S.w d) u m n) := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact le_max_left _ _
    · exact (w640575 D u _ _ _).le.trans (le_max_left _ _)
    · exact le_max_right _ _
    · exact (w640575 D u _ _ _).le.trans (le_max_right _ _)
  have cover : ∀ z : Fin 4, k = z ∨ l = z ∨ m = z ∨ n = z := by omega
  have cr := fun a a' b b' (h1 : a ≠ a') (h2 : a ≠ b) (h3 : a ≠ b') (h4 : a' ≠ b)
      (h5 : a' ≠ b') (w911673 : b ≠ b') (hs' : u a + u a' + u b + u b' = 0)
      (ha : S.w579066 (u a) = n746359 S.w579066 u) (hb : S.w579066 (u b) = n746359 S.w579066 u)
      (hp : k = a ∧ l = a' ∨ l = a ∧ k = a' ∨ m = a ∧ n = a' ∨ n = a ∧ m = a')
      (hq : k = b ∧ l = b' ∨ l = b ∧ k = b' ∨ m = b ∧ n = b' ∨ n = b ∧ m = b') =>
    (w216982 u hu S η hS d h a a' b b' h1 h2 h3 h4 h5 w911673 hs' ha hb).elim
      (fun H => H.trans (fin a a' hp)) (fun H => H.trans (fin b b' hq))
  rcases cover x with rfl | rfl | rfl | rfl <;> rcases cover y with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | (refine fin _ _ ?_; simp; done)
    | exact cr k l m n w794563 w815056 w999132 hlm hln hmn (by linear_combination hs) hx hy (by simp)
        (by simp)
    | exact cr k l n m w794563 w999132 w815056 hln hlm hmn.symm (by linear_combination hs) hx hy (by simp)
        (by simp)
    | exact cr l k m n w794563.symm hlm hln w815056 w999132 hmn (by linear_combination hs) hx hy (by simp)
        (by simp)
    | exact cr l k n m w794563.symm hln hlm w999132 w815056 hmn.symm (by linear_combination hs) hx hy
        (by simp) (by simp)
    | exact cr m n k l hmn w815056.symm hlm.symm w999132.symm hln.symm w794563 (by linear_combination hs)
        hx hy (by simp) (by simp)
    | exact cr m n l k hmn hlm.symm w815056.symm hln.symm w999132.symm w794563.symm
        (by linear_combination hs) hx hy (by simp) (by simp)
    | exact cr n m k l hmn.symm w999132.symm hln.symm w815056.symm hlm.symm w794563
        (by linear_combination hs) hx hy (by simp) (by simp)
    | exact cr n m l k hmn.symm hln.symm w999132.symm hlm.symm w815056.symm w794563.symm
        (by linear_combination hs) hx hy (by simp) (by simp)

theorem w793264 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D) (η : F)
    (hS : v088177 D S.w579066 u η) (d : S.Dir) (x y : Fin 4) (hxy : x ≠ y)
    (hn : ¬ (S.w579066 (u x) = n746359 S.w579066 u ∧ S.w579066 (u y) = n746359 S.w579066 u)) :
    ∃ x' y', x' ≠ y' ∧ S.w579066 (u x') = n746359 S.w579066 u ∧ S.w579066 (u y') = n746359 S.w579066 u ∧
      pp D (S.w d) u x y < pp D (S.w d) u x' y' := by
  have w840543 : ∀ z, S.w579066 (u z) ≠ n746359 S.w579066 u → S.w579066 (u z) < n746359 S.w579066 u := fun z hz =>
    lt_of_le_of_ne (Finset.le_sup (f := fun i => S.w579066 (u i)) (Finset.mem_univ z)) hz
  have h3 := hS.2.2 x y hxy (by
    rcases not_and_or.mp hn with h | h
    · exact Or.inl (w840543 x h)
    · exact Or.inr (w840543 y h))
  obtain ⟨⟨x', y'⟩, -, he⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => pp D S.w579066 u c.1 c.2)
  have w681963 : f670928 D S.w579066 u = pp D S.w579066 u x' y' := he
  have hlt : pp D S.w579066 u x y < pp D S.w579066 u x' y' := w681963 ▸ h3
  have w245253 : x' ≠ y' := by
    rintro rfl
    rw [w582516 D u hu] at hlt
    exact not_lt_zero hlt
  have hf : S.w579066 (u x') = n746359 S.w579066 u ∧ S.w579066 (u y') = n746359 S.w579066 u := by
    by_contra hn'
    have h4 := hS.2.2 x' y' w245253 (by
      rcases not_and_or.mp hn' with h | h
      · exact Or.inl (w840543 x' h)
      · exact Or.inr (w840543 y' h))
    exact lt_irrefl _ (h4.trans_eq w681963)
  refine ⟨x', y', w245253, hf.1, hf.2, ?_⟩
  unfold pp at hlt ⊢
  rw [div_lt_div_iff_of_pos_right (w240370 u hu _)] at hlt ⊢
  exact w899637 S d hlt

theorem w432565 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D) (η : F) (hS : v088177 D S.w579066 u η)
    (d : S.Dir) (h : ∀ i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l)) :
    ¬ w381277 D (S.w d) u := by
  intro hz
  obtain ⟨i, hi⟩ := hz
  refine hi.not_ge ?_
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  obtain ⟨k, l, m, n, w794563, w815056, w999132, hlm, hln, hmn, hs, hT⟩ : ∃ k l m n : Fin 4, k ≠ l ∧
      k ≠ m ∧ k ≠ n ∧ l ≠ m ∧ l ≠ n ∧ m ≠ n ∧ u k + u l + u m + u n = 0 ∧
      o153732 D (S.w d) (w694462 i u) = max (pp D (S.w d) u k l) (pp D (S.w d) u m n) := by
    fin_cases i
    · exact ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
        hsum, by simp [o153732, w694462, w841508]⟩
    · exact ⟨0, 2, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide,
        by linear_combination hsum, by simp [o153732, w694462, w841508, Equiv.swap_apply_def]⟩
    · exact ⟨0, 3, 2, 1, by decide, by decide, by decide, by decide, by decide, by decide,
        by linear_combination hsum, by simp [o153732, w694462, w841508, Equiv.swap_apply_def]⟩
  rw [hT]
  have w491845 := w607782 u hu S η hS d h k l m n w794563 w815056 w999132 hlm hln hmn hs
  unfold f670928
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨x, y⟩ := c
  by_cases hxy : x = y
  · subst hxy
    rw [w582516 D u hu]
    exact zero_le
  by_cases hf : S.w579066 (u x) = n746359 S.w579066 u ∧ S.w579066 (u y) = n746359 S.w579066 u
  · exact w491845 x y hxy hf.1 hf.2
  · obtain ⟨x', y', w245253, hx', hy', hlt⟩ := w793264 u hu S η hS d x y hxy hf
    exact hlt.le.trans (w491845 x' y' w245253 hx' hy')

end w187349

open w187349 in
theorem w187349 : w068199 := by
  intro hL K F _ _ _ _ _ D u w871936 S q0 q hB hF0 hF w285542 w512847 hO
  have w739633 : S.w579066 2 < 1 := by simpa using S.small
  have w513829 := w961014 hL D u w871936 S.w579066 S.δ0 q0 w739633 S.w121116 hF0 S.w342915 w285542 w512847 hO
  obtain ⟨η, hS⟩ : ∃ η, v088177 D S.w579066 u η := by
    by_cases w491845 : ∀ k, S.w579066 (u k) = n746359 S.w579066 u
    · exact w670260 hL D u w871936 S.w579066 S.δ0 q0 w739633 S.w121116 hF0 S.w342915 w285542 w512847 hO w513829 w491845
    · exact w071515 hL D u w871936 S.w579066 S.δ0 q0 w739633 S.w121116 hF0 S.w342915 w285542 w512847 hO w513829 w491845
  have w387345 := w190315 hL D u w871936 S q0 q hB hF0 hF w285542 w512847 η hS w513829
  have w107972 : ∀ m : Fin 4, m ≠ 0 → S.w579066 (w334975 u η m) = w492462 D S.w579066 S.δ0 u :=
    fun m hm => w717493 D u w871936 S.w579066 S.δ0 η hS w512847 w513829 m hm
  have w221876 : w492462 D S.w579066 S.δ0 u ≠ 0 := (hL.2.1 K F D u w871936 S.w579066 S.δ0 q0 w739633 S.w121116 hF0).1
  have hg0 : ∀ m : Fin 4, m ≠ 0 → w334975 u η m ≠ 0 := fun m hm h =>
    w221876 (by rw [← w107972 m hm, h, map_zero])
  have hη : η ≠ 0 := fun h => hg0 1 (by decide) (by simp [w334975, h])
  have hR : ∀ d, w492462 D (S.w d) (S.δ d) u ≠ 0 := fun d =>
    (hL.2.1 K F D u w871936 (S.w d) (S.δ d) (q d) (w280035 S d) (S.ap d) (hF d)).1
  have hC : ∀ d, w553964 (w492462 D (S.w d) (S.δ d) u) = w553964 (w492462 D S.w579066 S.δ0 u) :=
    hL.2.2.1 K F D u w871936 S q0 q hB hF0 hF
  have hgV : ∀ m : Fin 4, m ≠ 0 → ∀ w : Valuation F Γ, w (w334975 u η m) ≤ V w u η := by
    intro m hm w
    have hmax : w (u 0 + u m) ≤ max (w (u 0 + u 1)) (max (w (u 0 + u 2)) (w (u 0 + u 3))) := by
      fin_cases m
      · exact absurd rfl hm
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    simp only [w334975, V, map_mul, map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hmax 14)
  have hV : ∀ d, V (S.w d) u η ≤ w492462 D (S.w d) (S.δ d) u := by
    intro d
    by_cases hz : w381277 D (S.w d) u
    · obtain ⟨i, hi⟩ := hz
      obtain ⟨w545980, hS', w480449, hep⟩ := w507746 D S q u η i w871936 hS w387345
      have w973578 := (hep (S.w d)).1
      have hsym := hL.2.1 K F D u w871936 (S.w d) (S.δ d) (q d) (w280035 S d) (S.ap d) (hF d)
      have w592570 :=
        hL.2.1 K F D (w694462 i u) w545980 (S.w d) (S.δ d) (q d) (w280035 S d) (S.ap d) (hF d)
      have hn : o153732 D (S.w d) (w694462 i u) < f670928 D (S.w d) (w694462 i u) := by rw [w973578]; exact hi
      have w181890 : w492462 D (S.w d) (S.δ d) u = w450672 D (S.w d) (S.δ d) (w694462 i u) := by
        rw [← hsym.2.1 (Equiv.swap 1 i.succ)]
        exact w592570.2.2 hn
      rw [w181890, ← (hep (S.w d)).2]
      by_cases hN : w623087 D (S.w d) (w694462 i u)
      · exact w492975 (w694462 i u) w545980 S η hS' d hN
          (w875696 hL D (w694462 i u) w545980 S q hF η hS' w480449 d hN)
      · exact w764533 (w694462 i u) w545980 S η hS' d hn hN
    · refine (w151508 u w871936 S η hS d).trans ?_
      unfold w492462
      rw [dif_neg hz]
      exact pow_le_pow_left' (le_max_left _ _) 14
  have hle : ∀ m : Fin 4, m ≠ 0 → ∀ d, S.w d (w334975 u η m) ≤ w492462 D (S.w d) (S.δ d) u :=
    fun m hm d => (hgV m hm _).trans (hV d)
  have w784412 : ∀ m : Fin 4, m ≠ 0 → ∀ d, v739766 u S d ≤ w875373 (S.w d (w334975 u η m)) :=
    fun m hm d => w161788 u S d _ (hg0 m hm) (hR d) (by rw [S.size, w107972 m hm, hC])
      (hle m hm d)
  refine ⟨w033940 u S (w334975 u η 1) (w784412 1 (by decide)), fun w947021 => ?_⟩
  have w088828 : ∀ m : Fin 4, m ≠ 0 → ∀ d, w875373 (S.w d (w334975 u η m)) = 0 := by
    intro m hm
    refine w802239 S _ fun d => ?_
    have := w784412 m hm d
    rwa [w947021 d] at this
  have heqR : ∀ m : Fin 4, m ≠ 0 → ∀ d, S.w d (w334975 u η m) = w492462 D (S.w d) (S.δ d) u := by
    intro m hm d
    refine le_antisymm (hle m hm d) ?_
    rw [v171196 (hR d) (by simpa using hg0 m hm)]
    refine Or.inr ⟨by rw [S.size, w107972 m hm, hC], ?_⟩
    rw [w088828 m hm d]
    exact (w947021 d).ge
  have w341614 : ∀ d i j k l, i ≠ j → k ≠ l → S.w d (u i + u j) = S.w d (u k + u l) := fun d =>
    w639815 (S.w d) u η w871936.eq hη w871936.off fun m hm =>
      le_antisymm (hgV m hm _) ((hV d).trans (heqR m hm d).ge)
  exact ⟨fun d => w432565 u w871936 S η hS d (w341614 d), fun _ => w341614⟩

end w439130.w559789
