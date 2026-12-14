import P.M60787

noncomputable section

namespace w439130.w376741

open Classical w439130.w469703 w439130.w057554 IntermediateField

namespace w756910

def w829584 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) : F :=
  2 * (a 1 / a 3) ^ 4 * lam D a ^ 2

def v599770 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (a : Fin 4 → F) : F :=
  2 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a

def v833724 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) : F :=
  lam D a * (v132842 D a 0 1 / (a 0 * a 1)) * (a 0 / a 1) ^ 8 * (a 1 / a 3) ^ 4

def Q {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (a : Fin 4 → F) : F :=
  w829584 D a * (v599770 D δ a ^ 2 + v599770 D δ a) + v833724 D a / 2

theorem w576720 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    w553964 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [w553964]

theorem w574322 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    w875373 (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [w875373]

theorem w797571 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) (hl : w553964 x = w553964 y) (ho : w875373 x = w875373 y) :
    x = y := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd rfl hy
  | coe b =>
  rw [w576720, w576720] at hl
  rw [w574322, w574322, neg_inj] at ho
  have h : ofLex (Multiplicative.toAdd a) = ofLex (Multiplicative.toAdd b) := Prod.ext hl ho
  exact congrArg _ (Multiplicative.toAdd.injective (ofLex.injective h))

theorem w648746 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) :
    w553964 (x * y) = w553964 x + w553964 y ∧ w875373 (x * y) = w875373 x + w875373 y := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd rfl hy
  | coe b =>
  rw [← WithZero.coe_mul, w576720, w576720, w576720, w574322, w574322,
    w574322, toAdd_mul]
  exact ⟨rfl, neg_add _ _⟩

theorem w495549 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) :
    x < y ↔ w553964 x < w553964 y ∨ (w553964 x = w553964 y ∧ w875373 y < w875373 x) := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd rfl hy
  | coe b =>
  rw [WithZero.coe_lt_coe, w576720, w576720, w574322, w574322, neg_lt_neg_iff,
    ← Multiplicative.toAdd_lt]
  exact Prod.Lex.lt_iff

theorem w479905 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) :
    (∀ x y : Γ, x ≠ 0 → y ≠ 0 → w553964 (x * y) = w553964 x + w553964 y ∧ w875373 (x * y) = w875373 x + w875373 y) ∧
    (∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ w553964 x < w553964 y ∨ (w553964 x = w553964 y ∧ w875373 y < w875373 x))) ∧
    (∀ d g (Y : Γ), w875373 Y = 0 → (S.w579066 g < Y → S.w d g < Y) ∧ (Y < S.w579066 g → Y < S.w d g)) ∧
    (∀ g, g ≠ 0 → (∀ d, S.w d g ≤ S.w579066 g) →
      ∃ c : K, S.w579066 (algebraMap K F c) = S.w579066 g ∧ S.w579066 (g - algebraMap K F c) < S.w579066 g) ∧
    ∀ d g h, g ≠ 0 → h ≠ 0 → S.w579066 (symbol D (S.δ d) g h - symbol D S.δ0 g h) ≤
      S.w579066 2 * max (S.w579066 (D g / g)) (S.w579066 (D h / h)) := by
  refine ⟨w648746, w495549, ?_, ?_, ?_⟩
  · intro d g Y hY
    by_cases hg : g = 0
    · subst hg
      simp only [map_zero]
      exact ⟨id, fun h => absurd h (not_lt_zero)⟩
    have h0 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have hl := S.size d g
    have ho := S.w342915 g
    by_cases w597482 : Y = 0
    · subst w597482
      exact ⟨fun h => absurd h (not_lt_zero), fun _ => zero_lt_iff.2 hd⟩
    constructor
    · intro h
      rw [w495549 _ _ h0 w597482, ho, hY] at h
      rw [w495549 _ _ hd w597482, hl]
      rcases h with h | h
      · exact Or.inl h
      · exact absurd h.2 (lt_irrefl 0)
    · intro h
      rw [w495549 _ _ w597482 h0, ho, hY] at h
      rw [w495549 _ _ w597482 hd, hl]
      rcases h with h | h
      · exact Or.inl h
      · exact absurd h.2 (lt_irrefl 0)
  · intro g hg hle
    obtain ⟨c0, hc0⟩ := S.scale g
    have h0 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have w777082 : algebraMap K F c0 ≠ 0 := by
      intro h
      rw [h, map_zero] at hc0
      exact h0 hc0
    have w909977 : ∀ d, S.w d (algebraMap K F c0) = S.w579066 g := by
      intro d
      refine w797571 _ _ ((Valuation.ne_zero_iff _).2 w777082) h0 ?_ ?_
      · rw [S.size, hc0]
      · rw [S.const, S.w342915]
    have hreg : ∀ d, S.w d (g / algebraMap K F c0) ≤ 1 := by
      intro d
      rw [map_div₀, w909977]
      calc S.w d g / S.w579066 g ≤ S.w579066 g / S.w579066 g := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_left (hle d) _
        _ = 1 := div_self h0
    obtain ⟨c1, hc1⟩ := S.regular _ hreg
    have hq : S.w579066 (g / algebraMap K F c0) = 1 := by
      rw [map_div₀, ← hc0, div_self h0]
    have w945387 : S.w579066 (algebraMap K F c1) = 1 := by
      rw [← hq]
      refine Valuation.map_eq_of_sub_lt _ ?_
      rw [Valuation.map_sub_swap, hq]
      exact hc1
    refine ⟨c0 * c1, ?_, ?_⟩
    · rw [map_mul, map_mul, w945387, mul_one, hc0]
    · have he : g - algebraMap K F (c0 * c1) =
          algebraMap K F c0 * (g / algebraMap K F c0 - algebraMap K F c1) := by
        rw [map_mul]
        field_simp
      rw [he, map_mul, ← hc0]
      calc S.w579066 g * S.w579066 (g / algebraMap K F c0 - algebraMap K F c1) < S.w579066 g * 1 :=
            mul_lt_mul_of_pos_left hc1 (zero_lt_iff.2 h0)
        _ = S.w579066 g := mul_one _
  · intro d g h hg hh
    obtain ⟨φ, hφ⟩ := S.compat d
    have h2 : S.w579066 ((2 : ℕ) : F) = S.w579066 2 := by norm_num
    have key : symbol D (S.δ d) g h - symbol D S.δ0 g h =
        (S.δ d g - S.δ0 g - φ * D g) / g * (D h / h) -
          (S.δ d h - S.δ0 h - φ * D h) / h * (D g / g) := by
      unfold symbol
      field_simp
      ring
    have w236842 : ∀ x : F, x ≠ 0 → S.w579066 ((S.δ d x - S.δ0 x - φ * D x) / x) ≤ S.w579066 2 := by
      intro x hx
      have hx0 : S.w579066 x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
      rw [map_div₀, div_eq_mul_inv]
      calc S.w579066 (S.δ d x - S.δ0 x - φ * D x) * (S.w579066 x)⁻¹ ≤ S.w579066 2 * S.w579066 x * (S.w579066 x)⁻¹ := by
            refine mul_le_mul_left ?_ _
            rw [← h2]
            exact hφ x
        _ = S.w579066 2 := mul_inv_cancel_right₀ hx0 _
    rw [key]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_mul_left (w236842 g hg) _).trans (mul_le_mul_right (le_max_right _ _) _)
    · rw [map_mul]
      exact (mul_le_mul_left (w236842 h hh) _).trans (mul_le_mul_right (le_max_left _ _) _)

theorem w866529
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → w553964 (x * y) = w553964 x + w553964 y ∧ w875373 (x * y) = w875373 x + w875373 y)
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w553964 (x / y) = w553964 x - w553964 y ∧ w875373 (x / y) = w875373 x - w875373 y := by
  obtain ⟨h1, h2⟩ := hmul (x / y) y (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h1 h2
  constructor <;> linarith

theorem w658777
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → w553964 (x * y) = w553964 x + w553964 y ∧ w875373 (x * y) = w875373 x + w875373 y) :
    w553964 1 = 0 ∧ w875373 1 = 0 := by
  obtain ⟨h1, h2⟩ := hmul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h1 h2
  constructor <;> linarith

theorem w657619
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → w553964 (x * y) = w553964 x + w553964 y ∧ w875373 (x * y) = w875373 x + w875373 y)
    {x : Γ} (hx : x ≠ 0) (n : ℕ) : w553964 (x ^ n) = n * w553964 x ∧ w875373 (x ^ n) = n * w875373 x := by
  induction n with
  | zero => simpa using w658777 hmul
  | succ n ih =>
    obtain ⟨h1, h2⟩ := hmul (x ^ n) x (pow_ne_zero n hx) hx
    rw [pow_succ, h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem w010991
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ w553964 x < w553964 y ∨ (w553964 x = w553964 y ∧ w875373 y < w875373 x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : w553964 x < w553964 y) : x < y :=
  (hlt x y hx hy).2 (Or.inl h)

theorem w027497
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ w553964 x < w553964 y ∨ (w553964 x = w553964 y ∧ w875373 y < w875373 x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : w553964 x ≤ w553964 y := by
  by_contra h'
  exact absurd h (not_le.2 (w010991 hlt hy hx (not_le.mp h')))

theorem w330751
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ w553964 x < w553964 y ∨ (w553964 x = w553964 y ∧ w875373 y < w875373 x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (w088828 : w875373 x = w875373 y) (h : x < y) : w553964 x < w553964 y := by
  rcases (hlt x y hx hy).1 h with h' | ⟨-, h'⟩
  · exact h'
  · omega

theorem w084982
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ w553964 x < w553964 y ∨ (w553964 x = w553964 y ∧ w875373 y < w875373 x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : w553964 x = w553964 y) (ho : w875373 x = w875373 y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · rcases (hlt x y hx hy).1 h with h' | ⟨-, h'⟩
    · linarith
    · omega
  · exact h
  · rcases (hlt y x hy hx).1 h with h' | ⟨-, h'⟩
    · linarith
    · omega

theorem w554653
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ w553964 x < w553964 y ∨ (w553964 x = w553964 y ∧ w875373 y < w875373 x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w553964 (max x y) = max (w553964 x) (w553964 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (w027497 hlt hx hy h)]
  · rw [max_eq_left h, max_eq_left (w027497 hlt hy hx h)]

theorem w576700 {x y : Γ} (hx : w875373 x = 0) (hy : w875373 y = 0) : w875373 (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem w251260 (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (max (f 0) (f 1)) (max (f 2) (f 3)) := by
  have h : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [h]
  simp [Finset.sup_insert, max_assoc]

theorem w984529 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F)
    (ha : ∀ i, a i ≠ 0) (h : e721402 v a < 1) : v081207 v a = e721402 v a ∧ e721402 v (w023256 a) = 1 := by
  have w961853 : ∀ i, v (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (ha i)
  have hm : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → max x y ≠ 0 := fun x y hx hy => by
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have hnA : n746359 v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) :=
    w251260 fun i => v (a i)
  have h23 : max (v (a 2)) (v (a 3)) ≠ 0 := hm _ _ (w961853 2) (w961853 3)
  have w242314 : max (v (a 0)) (v (a 1)) < max (v (a 2)) (v (a 3)) := by
    by_contra hc
    have he : n746359 v a = max (v (a 0)) (v (a 1)) := by
      rw [hnA]; exact max_eq_left (not_lt.mp hc)
    have w254759 : max (v (a 0)) (v (a 1)) ≠ 0 := hm _ _ (w961853 0) (w961853 1)
    have h1 : e721402 v a = 1 := by unfold e721402; rw [he]; exact div_self w254759
    rw [h1] at h; exact lt_irrefl _ h
  constructor
  · unfold v081207 e721402; rw [min_eq_left (le_of_lt w242314)]
  · have w374197 : n746359 v (w023256 a) = max (max (v (a 2)) (v (a 3))) (max (v (a 0)) (v (a 1))) :=
      w251260 fun i => v (w023256 a i)
    unfold e721402
    rw [w374197, max_eq_left (le_of_lt w242314)]
    exact div_self h23

theorem w960062
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → w553964 (x * y) = w553964 x + w553964 y ∧ w875373 (x * y) = w875373 x + w875373 y)
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ w553964 x < w553964 y ∨ (w553964 x = w553964 y ∧ w875373 y < w875373 x)))
    {F : Type} [Field F] (v w579066 : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (hbe : v641011 a ≠ 0) (M N : ℝ) (hM : M = max (w553964 (w579066 (a 0))) (w553964 (w579066 (a 1))))
    (hN : N = max M (max (w553964 (w579066 (a 2))) (w553964 (w579066 (a 3)))))
    (w573381 : ∀ g, w553964 (v g) = w553964 (w579066 g)) :
    n746359 v a ≠ 0 ∧ w553964 (n746359 v a) = N ∧ e721402 v a ≠ 0 ∧ w553964 (e721402 v a) = M - N ∧ o097893 v a ≠ 0 ∧
      w553964 (o097893 v a) = w553964 (w579066 (v641011 a)) - 8 * N := by
  have w961853 : ∀ i, v (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (ha i)
  have hm : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → max x y ≠ 0 := fun x y hx hy => by
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have w254759 := hm _ _ (w961853 0) (w961853 1)
  have h23 := hm _ _ (w961853 2) (w961853 3)
  have hnA : n746359 v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) :=
    w251260 fun i => v (a i)
  have w143865 : n746359 v a ≠ 0 := by rw [hnA]; exact hm _ _ w254759 h23
  have w104236 : w553964 (max (v (a 0)) (v (a 1))) = M := by
    rw [w554653 hlt (w961853 0) (w961853 1), w573381, w573381, hM]
  have w160814 : w553964 (n746359 v a) = N := by
    rw [hnA, w554653 hlt w254759 h23, w104236, w554653 hlt (w961853 2) (w961853 3), w573381, w573381, hN]
  have w055743 : v (v641011 a) ≠ 0 := (Valuation.ne_zero_iff v).2 hbe
  have hp0 : n746359 v a ^ 8 ≠ 0 := pow_ne_zero 8 w143865
  refine ⟨w143865, w160814, div_ne_zero w254759 w143865, ?_, div_ne_zero w055743 hp0, ?_⟩
  · unfold e721402; rw [(w866529 hmul w254759 w143865).1, w104236, w160814]
  · unfold o097893; rw [(w866529 hmul w055743 hp0).1, w573381, (w657619 hmul w143865 8).1, w160814]; norm_num

theorem w398994
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → w553964 (x * y) = w553964 x + w553964 y ∧ w875373 (x * y) = w875373 x + w875373 y)
    {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (hbe : v641011 a ≠ 0) (h0 : ∀ g, w875373 (v g) = 0) : w875373 (e721402 v a) = 0 ∧ w875373 (o097893 v a) = 0 := by
  have w961853 : ∀ i, v (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (ha i)
  have hm : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → max x y ≠ 0 := fun x y hx hy => by
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have w254759 := hm _ _ (w961853 0) (w961853 1)
  have hnA : n746359 v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) :=
    w251260 fun i => v (a i)
  have w143865 : n746359 v a ≠ 0 := by rw [hnA]; exact hm _ _ w254759 (hm _ _ (w961853 2) (w961853 3))
  have w055743 : v (v641011 a) ≠ 0 := (Valuation.ne_zero_iff v).2 hbe
  have w725393 : w875373 (max (v (a 0)) (v (a 1))) = 0 := w576700 (h0 _) (h0 _)
  have w451134 : w875373 (n746359 v a) = 0 := by
    rw [hnA]; exact w576700 w725393 (w576700 (h0 _) (h0 _))
  constructor
  · unfold e721402; rw [(w866529 hmul w254759 w143865).2, w725393, w451134]; rfl
  · unfold o097893
    rw [(w866529 hmul w055743 (pow_ne_zero 8 w143865)).2, h0, (w657619 hmul w143865 8).2, w451134]; rfl

theorem w937082 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (ha : ∀ i, a i ≠ 0)
    (h : e721402 v a < 1) (hf : v359527 D v δ a X) (hnb : o097893 v a ≠ v081207 v a ^ 8) :
    w022940 D v δ a ∧ w211410 D v δ a = X ^ 2 ∧ w359541 D v δ a ≤ v 2 * X ∧ v (w163276 D δ a) = X := by
  obtain ⟨⟨s, hr, hz, w815141⟩, w574403⟩ := hf
  cases s with
  | true =>
    exfalso
    have hs : v992182 true a = w023256 a := by simp [v992182]
    have hnot : ¬ e721402 v (w023256 a) < 1 := by rw [(w984529 v a ha h).2]; exact lt_irrefl 1
    rw [hs] at hr
    simp only [w022940, hnot, ↓reduceIte] at hr
    have w824370 : w023256 (w023256 a) = a := by funext i; fin_cases i <;> rfl
    rw [w824370] at hr
    exact absurd hr.1 (ne_of_lt h)
  | false =>
    have hs : v992182 false a = a := by simp [v992182]
    rw [hs] at hr hz w815141
    exact ⟨hr, hz, w815141, w574403.resolve_left hnb⟩


theorem w497436 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (w050337 : w897359 D a) (w947021 : Flat S a X) (hst : w783729 S a L) (hem : e721402 S.w579066 a < 1)
    (w143865 : ¬ w623087 S.w579066 a) (hn : w623087 (S.w d0) a) :
    (∀ d, S.w d 2 < 1 ∧ e721402 (S.w d) a < 1 ∧ w022940 D (S.w d) (S.δ d) a ∧
      w211410 D (S.w d) (S.δ d) a = X ^ 2 ∧ w359541 D (S.w d) (S.δ d) a ≤ S.w d 2 * X ∧
      S.w d (w163276 D (S.δ d) a) = X) ∧
    S.w579066 (a 0) = S.w579066 (a 1) ∧ o097893 S.w579066 a = S.w579066 4 * e721402 S.w579066 a ^ 8 ∧ w022940 D S.w579066 S.δ0 a ∧
      w211410 D S.w579066 S.δ0 a = X ^ 2 ∧ w359541 D S.w579066 S.δ0 a ≤ S.w579066 2 * X ∧ S.w579066 (w163276 D S.δ0 a) = X := by
  obtain ⟨hmul, hlt, -⟩ := w479905 K F D S
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have ha := w050337.ne
  have hbe : v641011 a ≠ 0 := sub_ne_zero.mpr w050337.off.1
  obtain ⟨M, hM⟩ : ∃ M, M = max (w553964 (S.w579066 (a 0))) (w553964 (S.w579066 (a 1))) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = max M (max (w553964 (S.w579066 (a 2))) (w553964 (S.w579066 (a 3)))) := ⟨_, rfl⟩
  have w240261 := fun (v : Valuation F Γ) (w573381 : ∀ g, w553964 (v g) = w553964 (S.w579066 g)) =>
    w960062 hmul hlt v S.w579066 a ha hbe M N hM hN w573381
  obtain ⟨-, -, he0, w635673, w055743, w395729⟩ := w240261 S.w579066 fun _ => rfl
  obtain ⟨w423963, w994911⟩ := w398994 hmul S.w579066 a ha hbe S.w342915
  have w313712 := w658777 hmul
  have w387345 : S.w579066 2 < 1 := by simpa using S.small
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have h4 : (4 : F) ≠ 0 := by norm_num
  have w503105 : S.w579066 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hL2 : w553964 (S.w579066 2) < 0 := by
    have h := w330751 hlt w503105 one_ne_zero (by rw [S.w342915, w313712.2]) w387345
    rwa [w313712.1] at h
  have w229907 : w553964 (S.w579066 4) < 0 := by
    have w209487 : (4 : F) = 2 * 2 := by norm_num
    rw [w209487, map_mul, (hmul _ _ w503105 w503105).1]; linarith
  have hMN : M - N < 0 := by
    have h := w330751 hlt he0 one_ne_zero (by rw [w423963, w313712.2]) hem
    rwa [w635673, w313712.1] at h
  have w131353 : ∀ d, e721402 (S.w d) a < 1 := fun d => by
    obtain ⟨-, -, he, hle, -, -⟩ := w240261 (S.w d) (S.size d)
    exact w010991 hlt he one_ne_zero (by rw [hle, w313712.1]; exact hMN)
  have w700477 : ∀ v : Valuation F Γ, (∀ g, w553964 (v g) = w553964 (S.w579066 g)) → e721402 v a < 1 →
      v 4 * v081207 v a ^ 8 ≠ 0 ∧ w553964 (v 4 * v081207 v a ^ 8) = w553964 (S.w579066 4) + 8 * (M - N) := by
    intro v w573381 h
    obtain ⟨-, -, he, hle, -, -⟩ := w240261 v w573381
    have w560937 : v 4 ≠ 0 := (Valuation.ne_zero_iff _).2 h4
    rw [(w984529 v a ha h).1]
    refine ⟨mul_ne_zero w560937 (pow_ne_zero 8 he), ?_⟩
    rw [(hmul _ _ w560937 (pow_ne_zero 8 he)).1, (w657619 hmul he 8).1, hle, w573381]; norm_num
  have w036682 : w553964 (S.w579066 (v641011 a)) - 8 * N = w553964 (S.w579066 4) + 8 * (M - N) := by
    obtain ⟨w190203, w881253⟩ := w700477 S.w579066 (fun _ => rfl) hem
    obtain ⟨w146431, w107451⟩ := w700477 (S.w d0) (S.size d0) (w131353 d0)
    obtain ⟨-, -, -, -, w712295, w246034⟩ := w240261 (S.w d0) (S.size d0)
    have w160907 : ¬ o097893 S.w579066 a < S.w579066 4 * v081207 S.w579066 a ^ 8 := w143865
    have hn' : o097893 (S.w d0) a < S.w d0 4 * v081207 (S.w d0) a ^ 8 := hn
    have w674330 := w027497 hlt w190203 w055743 (not_lt.mp w160907)
    have w399631 := w027497 hlt w712295 w146431 (le_of_lt hn')
    rw [w881253, w395729] at w674330
    rw [w107451, w246034] at w399631
    linarith
  have hnb : ∀ v : Valuation F Γ, (∀ g, w553964 (v g) = w553964 (S.w579066 g)) → e721402 v a < 1 →
      o097893 v a ≠ v081207 v a ^ 8 := by
    intro v w573381 h heq
    obtain ⟨-, -, he, hle, -, hlb⟩ := w240261 v w573381
    rw [(w984529 v a ha h).1] at heq
    have hl := congrArg w553964 heq
    rw [hlb, (w657619 hmul he 8).1, hle] at hl
    push_cast at hl
    linarith
  have hc := w937082 D S.w579066 S.δ0 a X ha hem w947021.2.2.1 (hnb S.w579066 (fun _ => rfl) hem)
  have w653901 : o097893 S.w579066 a = S.w579066 4 * e721402 S.w579066 a ^ 8 := by
    obtain ⟨w190203, w881253⟩ := w700477 S.w579066 (fun _ => rfl) hem
    rw [(w984529 S.w579066 a ha hem).1] at w190203 w881253
    refine w084982 hlt w055743 w190203 (by rw [w395729, w881253]; linarith) ?_
    rw [w994911, (hmul _ _ ((Valuation.ne_zero_iff _).2 h4) (pow_ne_zero 8 he0)).2, S.w342915,
      (w657619 hmul he0 8).2, w423963]
    simp
  have w254759 : S.w579066 (a 0) = S.w579066 (a 1) := by
    have hx0 : S.w579066 (a 0) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha 0)
    have hx1 : S.w579066 (a 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha 1)
    have p0 := (w657619 hmul hx0 8).1
    have p1 := (w657619 hmul hx1 8).1
    by_contra w713276
    rcases lt_or_gt_of_ne w713276 with hl | hl
    · have hlg := w330751 hlt hx0 hx1 (by rw [S.w342915, S.w342915]) hl
      have w376869 : S.w579066 (a 0 ^ 8) < S.w579066 (a 1 ^ 8) := by
        rw [map_pow, map_pow]
        exact w010991 hlt (pow_ne_zero 8 hx0) (pow_ne_zero 8 hx1)
          (by rw [p0, p1]; push_cast; linarith)
      have hb : S.w579066 (v641011 a) = S.w579066 (a 1 ^ 8) := S.w579066.map_sub_eq_of_lt_right w376869
      rw [hb, map_pow, p1, hM, max_eq_right (le_of_lt hlg)] at w036682
      push_cast at w036682
      linarith
    · have hlg := w330751 hlt hx1 hx0 (by rw [S.w342915, S.w342915]) hl
      have w376869 : S.w579066 (a 1 ^ 8) < S.w579066 (a 0 ^ 8) := by
        rw [map_pow, map_pow]
        exact w010991 hlt (pow_ne_zero 8 hx1) (pow_ne_zero 8 hx0)
          (by rw [p0, p1]; push_cast; linarith)
      have hb : S.w579066 (v641011 a) = S.w579066 (a 0 ^ 8) := S.w579066.map_sub_eq_of_lt_left w376869
      rw [hb, map_pow, p0, hM, max_eq_left (le_of_lt hlg)] at w036682
      push_cast at w036682
      linarith
  refine ⟨fun d => ?_, w254759, w653901, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
  have w469865 : S.w d 2 < 1 := w010991 hlt ((Valuation.ne_zero_iff _).2 h2) one_ne_zero
    (by rw [S.size, w313712.1]; exact hL2)
  obtain ⟨r1, r2, w080042, w773159⟩ := w937082 D (S.w d) (S.δ d) a X ha (w131353 d) (w947021.2.2.2 d)
    (hnb _ (S.size d) (w131353 d))
  exact ⟨w469865, w131353 d, r1, r2, w080042, w773159⟩

theorem w761906 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : w553964 x ≤ w553964 y := by
  have hy : y ≠ 0 := by
    rintro rfl; exact hx (le_antisymm h zero_le)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [w553964, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  have h' : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := by
    exact_mod_cast h
  exact (Prod.Lex.le_iff'.mp h').1

theorem w968809 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w553964 (x * y) = w553964 x + w553964 y ∧ w875373 (x * y) = w875373 x + w875373 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [w553964, w875373, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul]
  constructor
  · rfl
  · show -((ofLex (Multiplicative.toAdd a)).2 + (ofLex (Multiplicative.toAdd b)).2) = _
    ring

theorem w389739 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : w553964 x = w553964 y) (ho : w875373 x = w875373 y) :
    x = y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [w553964, w875373, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

theorem w479264 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w553964 (x / y) = w553964 x - w553964 y ∧ w875373 (x / y) = w875373 x - w875373 y := by
  have hq : x / y ≠ 0 := div_ne_zero hx hy
  have h := w968809 hq hy
  rw [div_mul_cancel₀ x hy] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem w984565 {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    w553964 (x ^ n) = n * w553964 x ∧ w875373 (x ^ n) = n * w875373 x := by
  induction n with
  | zero =>
    have h := w968809 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  | succ n ih =>
    rw [pow_succ, (w968809 (pow_ne_zero n hx) hx).1,
      (w968809 (pow_ne_zero n hx) hx).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem w294336 {x y : Γ} (hx : w875373 x = 0) (hy : w875373 y = 0) : w875373 (x * y) = 0 := by
  by_cases h0 : x = 0
  · simpa [h0] using hx
  by_cases h1 : y = 0
  · simpa [h1] using hy
  rw [(w968809 h0 h1).2, hx, hy, add_zero]

theorem w282944 {x y : Γ} (hx : w875373 x = 0) (hy : w875373 y = 0) : w875373 (x / y) = 0 := by
  by_cases h0 : x = 0
  · simpa [h0] using hx
  by_cases h1 : y = 0
  · simp [h1, w875373]
  rw [(w479264 h0 h1).2, hx, hy, sub_zero]

theorem w876716 {x : Γ} (hx : w875373 x = 0) (n : ℕ) : w875373 (x ^ n) = 0 := by
  induction n with
  | zero =>
    by_cases h0 : (1 : Γ) = 0
    · exact absurd h0 one_ne_zero
    have h := (w968809 h0 h0).2
    rw [one_mul] at h
    simp only [pow_zero]; linarith
  | succ n ih => rw [pow_succ]; exact w294336 ih hx

theorem w532863 {ι : Type} (s : Finset ι) (hs : s.Nonempty) (f g : ι → Γ)
    (hz : ∀ i, f i = 0 ↔ g i = 0) (hl : ∀ i, w553964 (f i) = w553964 (g i)) :
    (s.sup f = 0 ↔ s.sup g = 0) ∧ w553964 (s.sup f) = w553964 (s.sup g) := by
  obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup s hs f
  obtain ⟨j, hj, w163131⟩ := Finset.exists_mem_eq_sup s hs g
  have hb : f j ≤ f i := hfi ▸ Finset.le_sup hj
  have ha : g i ≤ g j := w163131 ▸ Finset.le_sup hi
  rw [hfi, w163131]
  by_cases h0 : f i = 0
  · have w316654 : f j = 0 := le_antisymm (h0 ▸ hb) zero_le
    have w175895 : g j = 0 := (hz j).mp w316654
    simp [h0, w175895]
  · have hgi : g i ≠ 0 := fun h => h0 ((hz i).mpr h)
    have w175895 : g j ≠ 0 := fun h => hgi (le_antisymm (h ▸ ha) zero_le)
    have w316654 : f j ≠ 0 := fun h => w175895 ((hz j).mp h)
    refine ⟨⟨fun h => absurd h h0, fun h => absurd h w175895⟩, ?_⟩
    have h1 := w761906 w316654 hb
    have h2 := w761906 hgi ha
    rw [hl i] at h1 ⊢; rw [hl j] at h1
    linarith

theorem w303661 {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ w553964 x = w553964 x')
    (hy : (y = 0 ↔ y' = 0) ∧ w553964 y = w553964 y') :
    (max x y = 0 ↔ max x' y' = 0) ∧ w553964 (max x y) = w553964 (max x' y') := by
  have h := w532863 Finset.univ Finset.univ_nonempty (fun b : Bool => if b then x else y)
    (fun b => if b then x' else y') (by intro b; cases b <;> simp [hx.1, hy.1])
    (by intro b; cases b <;> simp [hx.2, hy.2])
  simpa [Fintype.univ_bool, max_comm] using h

theorem w988260 {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ w553964 x = w553964 x')
    (hy : (y = 0 ↔ y' = 0) ∧ w553964 y = w553964 y') :
    (x * y = 0 ↔ x' * y' = 0) ∧ w553964 (x * y) = w553964 (x' * y') := by
  refine ⟨by simp [mul_eq_zero, hx.1, hy.1], ?_⟩
  by_cases h0 : x = 0
  · have : x' = 0 := hx.1.mp h0
    simp [h0, this]
  by_cases h1 : y = 0
  · have : y' = 0 := hy.1.mp h1
    simp [h1, this]
  have w918091 : x' ≠ 0 := fun h => h0 (hx.1.mpr h)
  have w860464 : y' ≠ 0 := fun h => h1 (hy.1.mpr h)
  rw [(w968809 h0 h1).1, (w968809 w918091 w860464).1, hx.2, hy.2]

theorem w657184 {x x' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ w553964 x = w553964 x') (n : ℕ) :
    (x ^ n = 0 ↔ x' ^ n = 0) ∧ w553964 (x ^ n) = w553964 (x' ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => simpa only [pow_succ] using w988260 ih hx

theorem w433362 {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ w553964 x = w553964 x')
    (hy : (y = 0 ↔ y' = 0) ∧ w553964 y = w553964 y') :
    (x / y = 0 ↔ x' / y' = 0) ∧ w553964 (x / y) = w553964 (x' / y') := by
  refine ⟨by simp [div_eq_zero_iff, hx.1, hy.1], ?_⟩
  by_cases h0 : x = 0
  · have : x' = 0 := hx.1.mp h0
    simp [h0, this]
  by_cases h1 : y = 0
  · have : y' = 0 := hy.1.mp h1
    simp [h1, this]
  have w918091 : x' ≠ 0 := fun h => h0 (hx.1.mpr h)
  have w860464 : y' ≠ 0 := fun h => h1 (hy.1.mpr h)
  rw [(w479264 h0 h1).1, (w479264 w918091 w860464).1, hx.2, hy.2]

theorem w543465 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (w050337 : w897359 D a) (w947021 : Flat S a X) (hst : w783729 S a L) (hem : e721402 S.w579066 a < 1)
    (w143865 : ¬ w623087 S.w579066 a) (hn : w623087 (S.w d0) a)
    (hb : w211410 D (S.w d0) (S.δ d0) a ≤ (S.w d0 2 * (e721402 (S.w d0) a * f670928 D (S.w d0) a) ^ 2) ^ 2) :
    X = S.w579066 2 * e721402 S.w579066 a ^ 4 * L ^ 2 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, -, hnb, -, w333658, -, -⟩ := w497436 K F D S a X L d0 w050337 w947021 hst hem w143865 hn
  obtain ⟨-, -, -, w775185, -, -⟩ := hdir d0
  obtain ⟨hX, w911548, -⟩ := w947021
  have hw : ∀ g, (S.w d0 g = 0 ↔ S.w579066 g = 0) ∧ w553964 (S.w d0 g) = w553964 (S.w579066 g) :=
    fun g => ⟨by simp, S.size d0 g⟩
  have w194959 := w532863 Finset.univ Finset.univ_nonempty (fun i => S.w d0 (a i))
    (fun i => S.w579066 (a i)) (fun i => (hw _).1) (fun i => (hw _).2)
  have w873243 : (e721402 (S.w d0) a = 0 ↔ e721402 S.w579066 a = 0) ∧ w553964 (e721402 (S.w d0) a) = w553964 (e721402 S.w579066 a) :=
    w433362 (w303661 (hw _) (hw _)) w194959
  have w188411 : (f670928 D (S.w d0) a = 0 ↔ f670928 D S.w579066 a = 0) ∧ w553964 (f670928 D (S.w d0) a) = w553964 (f670928 D S.w579066 a) :=
    w433362 (w532863 Finset.univ Finset.univ_nonempty _ _ (fun q => (hw _).1)
      (fun q => (hw _).2)) (w657184 w194959 2)
  have w511750 := w988260 (hw 2) (w657184 (w988260 w873243 w188411) 2)
  have ha0 : S.w579066 (a 0) ≠ 0 := by simpa using w050337.ne 0
  have hnA : n746359 S.w579066 a ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ha0)
    (Finset.le_sup (f := fun i => S.w579066 (a i)) (Finset.mem_univ 0)))
  have hM : max (S.w579066 (a 0)) (S.w579066 (a 1)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ha0) (le_max_left _ _))
  have w304012 : e721402 S.w579066 a ≠ 0 := div_ne_zero hM hnA
  have w618899 : S.w579066 (v132842 D a 0 1) ≠ 0 := by simpa using w050337.w727026 0 1 (by decide)
  have w371983 : f670928 D S.w579066 a ≠ 0 := by
    refine div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr w618899) ?_)) (pow_ne_zero _ hnA)
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2))
      (Finset.mem_univ ((0 : Fin 4), (1 : Fin 4)))
  have hbe : S.w579066 (v641011 a) ≠ 0 := by
    simpa [v641011, sub_eq_zero] using w050337.off.1
  have w942893 : o097893 S.w579066 a ≠ 0 := div_ne_zero hbe (pow_ne_zero _ hnA)
  have h2 : S.w579066 2 ≠ 0 := by simp
  have w890153 : v081207 S.w579066 a = e721402 S.w579066 a := by
    have hlt : max (S.w579066 (a 0)) (S.w579066 (a 1)) < n746359 S.w579066 a :=
      (div_lt_one₀ (zero_lt_iff.mpr hnA)).mp hem
    unfold v081207 e721402
    rw [min_eq_left]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w579066 (a i))
    have hi' : n746359 S.w579066 a = S.w579066 (a i) := hi
    fin_cases i
    · exact absurd (hi' ▸ hlt) (not_lt.mpr (le_max_left _ _))
    · exact absurd (hi' ▸ hlt) (not_lt.mpr (le_max_right _ _))
    · exact le_trans hlt.le (hi'.le.trans (le_max_left _ _))
    · exact le_trans hlt.le (hi'.le.trans (le_max_right _ _))
  have hL : L = f670928 D S.w579066 a / e721402 S.w579066 a := by
    rw [← hst.1]; unfold v688224; rw [w890153]
  have w262360 : L ≠ 0 := hL ▸ div_ne_zero w371983 w304012
  have h4 : S.w579066 4 = S.w579066 2 * S.w579066 2 := by rw [← map_mul]; norm_num
  have w717807 : w553964 L = w553964 (f670928 D S.w579066 a) - w553964 (e721402 S.w579066 a) := hL ▸ (w479264 w371983 w304012).1
  have w127772 : w553964 (o097893 S.w579066 a) = 2 * w553964 (S.w579066 2) + 8 * w553964 (e721402 S.w579066 a) := by
    rw [hnb, h4, (w968809 (mul_ne_zero h2 h2) (pow_ne_zero _ w304012)).1,
      (w968809 h2 h2).1, (w984565 w304012 8).1]
    push_cast; ring
  have hpos : p531163 D S.w579066 a ≤ X ^ 2 := by
    rw [← w333658]; unfold w211410; exact le_max_of_le_left (le_max_right _ _)
  have w377836 : w553964 (p531163 D S.w579066 a) = 4 * w553964 (f670928 D S.w579066 a) + w553964 (o097893 S.w579066 a) -
      4 * w553964 (e721402 S.w579066 a) := by
    unfold p531163
    rw [← hnb, max_self,
      (w479264 (mul_ne_zero (pow_ne_zero _ w371983) (pow_ne_zero _ w942893))
        (mul_ne_zero (pow_ne_zero _ w304012) w942893)).1,
      (w968809 (pow_ne_zero _ w371983) (pow_ne_zero _ w942893)).1,
      (w968809 (pow_ne_zero _ w304012) w942893).1, (w984565 w371983 4).1,
      (w984565 w942893 2).1, (w984565 w304012 4).1]
    push_cast; ring
  have w696855 : p531163 D S.w579066 a ≠ 0 := by
    unfold p531163
    rw [← hnb, max_self]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ w371983) (pow_ne_zero _ w942893))
      (mul_ne_zero (pow_ne_zero _ w304012) w942893)
  have hlo := w761906 w696855 hpos
  rw [(w984565 hX 2).1, w377836, w127772] at hlo
  have w974735 := hb
  rw [w775185] at w974735
  have w547309 : S.w d0 2 * (e721402 (S.w d0) a * f670928 D (S.w d0) a) ^ 2 ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at w974735
    exact pow_ne_zero 2 hX (le_antisymm w974735 zero_le)
  have hhi := w761906 (pow_ne_zero _ hX) w974735
  rw [(w984565 hX 2).1, (w984565 w547309 2).1, w511750.2,
    (w968809 h2 (pow_ne_zero _ (mul_ne_zero w304012 w371983))).1,
    (w984565 (mul_ne_zero w304012 w371983) 2).1, (w968809 w304012 w371983).1] at hhi
  have w731835 : ∀ {ι : Type} (f : ι → F) (s : Finset ι), w875373 (s.sup fun i => S.w579066 (f i)) = 0 := by
    intro ι f s
    rcases s.eq_empty_or_nonempty with hs | hs
    · simp [hs, w875373]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup s hs (fun i => S.w579066 (f i))
    rw [hi]; exact S.w342915 _
  have w571733 : w875373 (e721402 S.w579066 a) = 0 := by
    unfold e721402
    refine w282944 ?_ (w731835 a Finset.univ)
    rcases max_choice (S.w579066 (a 0)) (S.w579066 (a 1)) with h | h <;> rw [h] <;> exact S.w342915 _
  have w553912 : w875373 (f670928 D S.w579066 a) = 0 := by
    unfold f670928
    exact w282944 (w731835 (fun q : Fin 4 × Fin 4 => v132842 D a q.1 q.2) Finset.univ)
      (w876716 (w731835 a Finset.univ) 2)
  have w563586 : w875373 L = 0 := hL ▸ w282944 w553912 w571733
  have w597482 : S.w579066 2 * e721402 S.w579066 a ^ 4 * L ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2 (pow_ne_zero _ w304012)) (pow_ne_zero _ w262360)
  have w108215 : w553964 (S.w579066 2 * e721402 S.w579066 a ^ 4 * L ^ 2) =
      w553964 (S.w579066 2) + 4 * w553964 (e721402 S.w579066 a) + 2 * w553964 L := by
    rw [(w968809 (mul_ne_zero h2 (pow_ne_zero _ w304012)) (pow_ne_zero _ w262360)).1,
      (w968809 h2 (pow_ne_zero _ w304012)).1, (w984565 w304012 4).1,
      (w984565 w262360 2).1]
    push_cast; ring
  have w937838 : w875373 (S.w579066 2 * e721402 S.w579066 a ^ 4 * L ^ 2) = 0 :=
    w294336 (w294336 (S.w342915 2) (w876716 w571733 4)) (w876716 w563586 2)
  refine w389739 hX w597482 ?_ (by rw [w911548, w937838])
  rw [w108215, w717807]
  push_cast at hlo hhi
  linarith

theorem w057957 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (h2 : w 2 < 1) (w050337 : w897359 D a)
    (hem : e721402 w a < 1) (w062432 : w022940 D w δ a) (hb : o097893 w a < w 2 * e721402 w a ^ 8) :
    w (a 0) = w (a 1) ∧ w (a 2) = n746359 w a ∧ w (a 3) = n746359 w a ∧ w (lam D a) * e721402 w a = f670928 D w a ∧
      w (v132842 D a 2 3) ≤ max (e721402 w a ^ 6 * w (v132842 D a 0 1)) (o097893 w a * w (lam D a) * n746359 w a ^ 2) := by
  unfold w022940 at w062432
  simp only [hem, ↓reduceIte] at w062432
  have w905096 := w062432.1
  clear w062432
  unfold e721402 o097893 at hb ⊢
  unfold e721402 at hem
  unfold w153357 e721402 f670928 at w905096
  unfold f670928
  set N := n746359 w a with w902749
  set T := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2) with w954161
  have w713276 := w050337.ne
  have hle : ∀ i, w (a i) ≤ N := fun i => Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have hpos : ∀ i, 0 < w (a i) := fun i => (Valuation.pos_iff w).2 (w713276 i)
  have w128625 : 0 < N := lt_of_lt_of_le (hpos 0) (hle 0)
  have w595136 : N ≠ 0 := w128625.ne'
  have w978027 : max (w (a 0)) (w (a 1)) < N := (div_lt_one₀ w128625).1 hem
  have hb' : w (v641011 a) < w 2 * max (w (a 0)) (w (a 1)) ^ 8 := by
    have h1 := (div_lt_iff₀ (pow_pos w128625 8)).1 hb
    have e : w 2 * (max (w (a 0)) (w (a 1)) / N) ^ 8 * N ^ 8 =
        w 2 * max (w (a 0)) (w (a 1)) ^ 8 := by
      field_simp
    rwa [e] at h1
  have hB : w (v641011 a) < max (w (a 0)) (w (a 1)) ^ 8 :=
    lt_of_lt_of_le hb' (mul_le_of_le_one_left zero_le h2.le)
  have w254759 : w (a 0) = w (a 1) := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · have e : w (v641011 a) = w (a 1) ^ 8 := by
        unfold v641011
        rw [Valuation.map_sub_eq_of_lt_right, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_right h.le] at hB
      exact lt_irrefl _ hB
    · have e : w (v641011 a) = w (a 0) ^ 8 := by
        unfold v641011
        rw [Valuation.map_sub_eq_of_lt_left, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_left h.le] at hB
      exact lt_irrefl _ hB
  have hM : max (w (a 0)) (w (a 1)) = w (a 0) := by rw [w254759, max_self]
  rw [hM] at hb' hB w978027 w905096 ⊢
  have heq : v641011 a = a 2 ^ 8 - a 3 ^ 8 := by
    unfold v641011
    linear_combination w050337.eq
  have hBN : w (v641011 a) < N ^ 8 := lt_trans hB (pow_lt_pow_left₀ w978027 zero_le (by norm_num))
  have h23 : w (a 2) = N ∧ w (a 3) = N := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (a i))
    have hi' : N = w (a i) := hi
    fin_cases i
    · change N = w (a 0) at hi'
      rw [hi'] at w978027
      exact absurd w978027 (lt_irrefl _)
    · change N = w (a 1) at hi'
      rw [hi', ← w254759] at w978027
      exact absurd w978027 (lt_irrefl _)
    · change N = w (a 2) at hi'
      refine ⟨hi'.symm, ?_⟩
      by_contra h
      have hlt : w (a 3) < w (a 2) := hi' ▸ lt_of_le_of_ne (hle 3) h
      have e : w (v641011 a) = w (a 2) ^ 8 := by
        rw [heq, Valuation.map_sub_eq_of_lt_left, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
      rw [e, ← hi'] at hBN
      exact lt_irrefl _ hBN
    · change N = w (a 3) at hi'
      refine ⟨?_, hi'.symm⟩
      by_contra h
      have hlt : w (a 2) < w (a 3) := hi' ▸ lt_of_le_of_ne (hle 2) h
      have e : w (v641011 a) = w (a 3) ^ 8 := by
        rw [heq, Valuation.map_sub_eq_of_lt_right, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
      rw [e, ← hi'] at hBN
      exact lt_irrefl _ hBN
  have w279899 : (2 : F) ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at hb'
    exact not_lt_zero hb'
  have w376869 : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 ^ 3 := by norm_num
    rw [this]
    exact pow_ne_zero 3 w279899
  have w579870 := congrArg D w050337.eq
  simp only [Derivation.leibniz_pow, map_add, smul_eq_mul, nsmul_eq_mul] at w579870
  have hd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    apply mul_left_cancel₀ w376869
    linear_combination w579870
  have hI : a 1 * a 2 ^ 7 * v132842 D a 2 3 = a 3 * a 0 ^ 7 * v132842 D a 0 1 - v641011 a * v132842 D a 3 1 := by
    unfold v132842 v641011
    linear_combination (a 1 * a 3) * hd - (a 1 * D (a 3)) * w050337.eq
  have hc : 0 < w (a 0) * N ^ 7 := mul_pos (hpos 0) (pow_pos w128625 7)
  have hw : w (v132842 D a 2 3) * (w (a 0) * N ^ 7) ≤
      max (N * w (a 0) ^ 7 * w (v132842 D a 0 1)) (w (v641011 a) * w (v132842 D a 3 1)) := by
    have h := Valuation.map_sub w (a 3 * a 0 ^ 7 * v132842 D a 0 1) (v641011 a * v132842 D a 3 1)
    rw [← hI] at h
    simp only [Valuation.map_mul, Valuation.map_pow, h23.1, h23.2, ← w254759] at h
    rw [mul_comm]
    exact h
  have w605702 : w (lam D a) = w (v132842 D a 3 1) / (w (a 0) * N) := by
    unfold lam
    rw [Valuation.map_div, Valuation.map_mul, ← w254759, h23.2]
  have w812651 : w (a 0) ≠ 0 := (hpos 0).ne'
  have h5 : w (v132842 D a 2 3) ≤ max ((w (a 0) / N) ^ 6 * w (v132842 D a 0 1))
      (w (v641011 a) / N ^ 8 * w (lam D a) * N ^ 2) := by
    have w417174 : (w (a 0) / N) ^ 6 * w (v132842 D a 0 1) * (w (a 0) * N ^ 7) =
        N * w (a 0) ^ 7 * w (v132842 D a 0 1) := by
      field_simp
    have w679729 : w (v641011 a) / N ^ 8 * w (lam D a) * N ^ 2 * (w (a 0) * N ^ 7) =
        w (v641011 a) * w (v132842 D a 3 1) := by
      rw [w605702]
      field_simp
    rcases le_max_iff.1 hw with h | h
    · apply le_max_of_le_left
      rw [← mul_le_mul_iff_of_pos_right hc, w417174]
      exact h
    · apply le_max_of_le_right
      rw [← mul_le_mul_iff_of_pos_right hc, w679729]
      exact h
  have w294953 : w (v132842 D a 3 1) ≤ T :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2)) (Finset.mem_univ (3, 1))
  have w298922 : w (v132842 D a 0 1) * N < w (a 0) * T := by
    have h := mul_lt_mul_of_pos_right w905096 (pow_pos w128625 3)
    have e1 : w (v132842 D a 0 1) / N ^ 2 * N ^ 3 = w (v132842 D a 0 1) * N := by
      field_simp
    have e2 : w (a 0) / N * (T / N ^ 2) * N ^ 3 = w (a 0) * T := by
      field_simp
    rwa [e1, e2] at h
  have w971312 : w (v132842 D a 3 1) = T := by
    refine le_antisymm w294953 ?_
    by_contra hlt
    rw [not_le] at hlt
    have w735590 : 0 < T := lt_of_le_of_lt zero_le hlt
    have hanti : ∀ i j, w (v132842 D a j i) = w (v132842 D a i j) := by
      intro i j
      rw [show v132842 D a j i = -v132842 D a i j by unfold v132842; ring, Valuation.map_neg]
    have hdiag : ∀ i, w (v132842 D a i i) = 0 := by
      intro i
      rw [show v132842 D a i i = 0 by unfold v132842; ring, map_zero]
    have w627721 : w (v132842 D a 0 1) < T := by
      have h : w (v132842 D a 0 1) * N < T * N := by
        refine lt_of_lt_of_le w298922 ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hle 0) zero_le
      exact (mul_lt_mul_iff_of_pos_right w128625).1 h
    have w793506 : w (v132842 D a 1 3) < T := by
      rw [hanti]
      exact hlt
    have hUc : w (a 0) ^ 8 * T ≤ T * (w (a 0) * N ^ 7) := by
      have e : w (a 0) ^ 8 = w (a 0) * w (a 0) ^ 7 := by rw [← pow_succ']
      rw [mul_comm, e]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (hle 0) 7) zero_le) zero_le
    have w131753 : w (v132842 D a 2 3) < T := by
      have w721042 : N * w (a 0) ^ 7 * w (v132842 D a 0 1) < w (a 0) ^ 8 * T := by
        calc N * w (a 0) ^ 7 * w (v132842 D a 0 1) = w (a 0) ^ 7 * (w (v132842 D a 0 1) * N) := by
              ac_rfl
          _ < w (a 0) ^ 7 * (w (a 0) * T) := mul_lt_mul_of_pos_left w298922 (pow_pos (hpos 0) 7)
          _ = w (a 0) ^ 8 * T := by rw [← mul_assoc, ← pow_succ]
      have h31 : 0 < w (v132842 D a 3 1) := (Valuation.pos_iff w).2 (w050337.w727026 3 1 (by decide))
      have w315701 : w (v641011 a) * w (v132842 D a 3 1) < w (a 0) ^ 8 * T :=
        mul_lt_mul hB w294953 h31 zero_le
      have h : w (v132842 D a 2 3) * (w (a 0) * N ^ 7) < T * (w (a 0) * N ^ 7) :=
        lt_of_le_of_lt hw (max_lt (lt_of_lt_of_le w721042 hUc) (lt_of_lt_of_le w315701 hUc))
      exact (mul_lt_mul_iff_of_pos_right hc).1 h
    have w236228 : w (v132842 D a 1 2) < T := by
      have rel : v132842 D a 1 2 * a 3 = -(v132842 D a 2 3 * a 1) - v132842 D a 3 1 * a 2 := by
        unfold v132842
        ring
      have h : w (v132842 D a 1 2) * N < T * N := by
        have e := congrArg w rel
        rw [Valuation.map_mul, h23.2] at e
        rw [e]
        apply Valuation.map_sub_lt
        · rw [Valuation.map_neg, Valuation.map_mul, ← w254759]
          exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos w131753 (hle 0) zero_le w128625
        · rw [Valuation.map_mul, h23.1]
          exact mul_lt_mul_of_pos_right hlt w128625
      exact (mul_lt_mul_iff_of_pos_right w128625).1 h
    have w165832 : w (v132842 D a 0 2) < T := by
      have rel : v132842 D a 0 2 * a 1 = v132842 D a 0 1 * a 2 + v132842 D a 1 2 * a 0 := by
        unfold v132842
        ring
      have h : w (v132842 D a 0 2) * w (a 0) < T * w (a 0) := by
        have e := congrArg w rel
        rw [Valuation.map_mul, ← w254759] at e
        rw [e]
        apply Valuation.map_add_lt
        · rw [Valuation.map_mul, h23.1, mul_comm T]
          exact w298922
        · rw [Valuation.map_mul]
          exact mul_lt_mul_of_pos_right w236228 (hpos 0)
      exact (mul_lt_mul_iff_of_pos_right (hpos 0)).1 h
    have w171049 : w (v132842 D a 0 3) < T := by
      have rel : v132842 D a 0 3 * a 1 = v132842 D a 0 1 * a 3 + v132842 D a 1 3 * a 0 := by
        unfold v132842
        ring
      have h : w (v132842 D a 0 3) * w (a 0) < T * w (a 0) := by
        have e := congrArg w rel
        rw [Valuation.map_mul, ← w254759] at e
        rw [e]
        apply Valuation.map_add_lt
        · rw [Valuation.map_mul, h23.2, mul_comm T]
          exact w298922
        · rw [Valuation.map_mul]
          exact mul_lt_mul_of_pos_right w793506 (hpos 0)
      exact (mul_lt_mul_iff_of_pos_right (hpos 0)).1 h
    have w264725 : ∀ q : Fin 4 × Fin 4, w (v132842 D a q.1 q.2) < T := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        first
        | exact w627721 | exact w165832 | exact w171049 | exact w236228 | exact w793506 | exact w131753 | exact hlt
        | (rw [hanti]; first | exact w627721 | exact w165832 | exact w171049 | exact w236228 | exact w131753)
        | (rw [hdiag]; exact w735590)
    have h : T < T :=
      (Finset.sup_lt_iff (s := Finset.univ) (lt_of_le_of_lt bot_le hlt)).2 (fun q _ => w264725 q)
    exact lt_irrefl T h
  refine ⟨w254759, h23.1, h23.2, ?_, h5⟩
  rw [w605702, w971312]
  field_simp

theorem w514621 (t em f670928 w153357 w544947 nb X r wl : Γ) (ht : t < 1) (hem : em < 1) (w304012 : em ≠ 0)
    (hep : f670928 ≠ 0) (hpn0 : w153357 ≠ 0) (w966046 : X ≠ 0) (hnb : nb < t ^ 2 * em ^ 8)
    (hpn : w153357 < em * f670928) (hX : t * (em * f670928) ^ 2 < X)
    (w400209 : f670928 * w153357 ≤ t * X ∨ f670928 * w153357 ≤ em ^ 7 * w544947 ^ 2 ∨ f670928 * w153357 ≤ nb * em * f670928 ^ 2)
    (w238992 : w544947 ^ 2 ≤ t * X ∨ w544947 ^ 2 ≤ em * f670928 * w153357)
    (hr : r ≤ em ^ 6 * w153357 ∨ r ≤ nb * wl) (hwl : wl * em = f670928) :
    w544947 * em * f670928 < X ∧ max w153357 r * f670928 < X := by
  have w982313 : 0 < X := zero_lt_iff.2 w966046
  have hemp : 0 < em := zero_lt_iff.2 w304012
  have w668137 : 0 < f670928 := zero_lt_iff.2 hep
  have w477127 : X * (t * (em * f670928) ^ 2) < X ^ 2 := by
    rw [pow_two X]; exact mul_lt_mul_of_pos_left hX w982313
  have g1 : w544947 * em * f670928 < X := by
    refine lt_of_not_ge fun h => ?_
    have hX2 : X ^ 2 ≤ w544947 ^ 2 * (em * f670928) ^ 2 := by
      calc X ^ 2 ≤ (w544947 * em * f670928) ^ 2 := pow_le_pow_left₀ zero_le h 2
        _ = w544947 ^ 2 * (em * f670928) ^ 2 := by simp only [pow_two]; ac_rfl
    rcases w238992 with h2 | h2
    · have : X ^ 2 ≤ X * (t * (em * f670928) ^ 2) :=
        calc X ^ 2 ≤ w544947 ^ 2 * (em * f670928) ^ 2 := hX2
          _ ≤ (t * X) * (em * f670928) ^ 2 := mul_le_mul' h2 le_rfl
          _ = X * (t * (em * f670928) ^ 2) := by ac_rfl
      exact lt_irrefl _ (lt_of_le_of_lt this w477127)
    rcases w400209 with h1 | h1 | h1
    · have : X ^ 2 ≤ X * (t * (em * f670928) ^ 2) :=
        calc X ^ 2 ≤ w544947 ^ 2 * (em * f670928) ^ 2 := hX2
          _ ≤ (em * f670928 * w153357) * (em * f670928) ^ 2 := mul_le_mul' h2 le_rfl
          _ = em * ((f670928 * w153357) * (em * f670928) ^ 2) := by ac_rfl
          _ ≤ 1 * ((t * X) * (em * f670928) ^ 2) := mul_le_mul' hem.le (mul_le_mul' h1 le_rfl)
          _ = X * (t * (em * f670928) ^ 2) := by rw [one_mul]; ac_rfl
      exact lt_irrefl _ (lt_of_le_of_lt this w477127)
    · have hpos : 0 < f670928 * w153357 := zero_lt_iff.2 (mul_ne_zero hep hpn0)
      have w376869 : em ^ 8 < 1 := pow_lt_one₀ zero_le hem (by norm_num)
      have : f670928 * w153357 < f670928 * w153357 :=
        calc f670928 * w153357 ≤ em ^ 7 * w544947 ^ 2 := h1
          _ ≤ em ^ 7 * (em * f670928 * w153357) := mul_le_mul' le_rfl h2
          _ = em ^ 8 * (f670928 * w153357) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ < 1 * (f670928 * w153357) := mul_lt_mul_of_pos_right w376869 hpos
          _ = f670928 * w153357 := one_mul _
      exact lt_irrefl _ this
    · have hp : w153357 ≤ nb * em * f670928 := by
        refine le_of_mul_le_mul_left ?_ w668137
        calc f670928 * w153357 ≤ nb * em * f670928 ^ 2 := h1
          _ = f670928 * (nb * em * f670928) := by simp only [pow_two]; ac_rfl
      have hY : 0 < (em * f670928) ^ 4 := pow_pos (mul_pos hemp w668137) 4
      have : X ^ 2 < X ^ 2 :=
        calc X ^ 2 ≤ w544947 ^ 2 * (em * f670928) ^ 2 := hX2
          _ ≤ (em * f670928 * w153357) * (em * f670928) ^ 2 := mul_le_mul' h2 le_rfl
          _ ≤ (em * f670928 * (nb * em * f670928)) * (em * f670928) ^ 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hp) le_rfl
          _ = nb * (em * f670928) ^ 4 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ < (t ^ 2 * em ^ 8) * (em * f670928) ^ 4 := mul_lt_mul_of_pos_right hnb hY
          _ ≤ (t ^ 2 * 1) * (em * f670928) ^ 4 :=
            mul_le_mul' (mul_le_mul' le_rfl (pow_le_one' hem.le 8)) le_rfl
          _ = (t * (em * f670928) ^ 2) ^ 2 := by simp only [pow_succ, pow_zero, one_mul, mul_one]; ac_rfl
          _ < X ^ 2 := pow_lt_pow_left₀ hX zero_le two_ne_zero
      exact lt_irrefl _ this
  have g2 : w153357 * f670928 < X := by
    refine lt_of_not_ge fun h => ?_
    rcases w400209 with h1 | h1 | h1
    · have : X < X :=
        calc X ≤ w153357 * f670928 := h
          _ = f670928 * w153357 := mul_comm _ _
          _ ≤ t * X := h1
          _ < 1 * X := mul_lt_mul_of_pos_right ht w982313
          _ = X := one_mul X
      exact lt_irrefl _ this
    · have hg : (w544947 * em * f670928) ^ 2 < X ^ 2 := pow_lt_pow_left₀ g1 zero_le two_ne_zero
      have h7 : 0 < em ^ 7 := pow_pos hemp 7
      have : X * (em * f670928) ^ 2 < X * (em * f670928) ^ 2 :=
        calc X * (em * f670928) ^ 2 ≤ (f670928 * w153357) * (em * f670928) ^ 2 :=
            mul_le_mul' (by rwa [mul_comm]) le_rfl
          _ ≤ (em ^ 7 * w544947 ^ 2) * (em * f670928) ^ 2 := mul_le_mul' h1 le_rfl
          _ = em ^ 7 * (w544947 * em * f670928) ^ 2 := by simp only [pow_two]; ac_rfl
          _ < em ^ 7 * X ^ 2 := mul_lt_mul_of_pos_left hg h7
          _ = X * (em ^ 7 * X) := by simp only [pow_two]; ac_rfl
          _ ≤ X * (em ^ 7 * (w153357 * f670928)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl h)
          _ ≤ X * (em ^ 7 * (em * f670928 * f670928)) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' hpn.le le_rfl))
          _ = X * ((em * f670928) ^ 2 * em ^ 6) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ X * ((em * f670928) ^ 2 * 1) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_one' hem.le 6))
          _ = X * (em * f670928) ^ 2 := by rw [mul_one]
      exact lt_irrefl _ this
    · have hq : 0 < em * f670928 ^ 2 := mul_pos hemp (pow_pos w668137 2)
      have : X < X :=
        calc X ≤ w153357 * f670928 := h
          _ = f670928 * w153357 := mul_comm _ _
          _ ≤ nb * em * f670928 ^ 2 := h1
          _ = nb * (em * f670928 ^ 2) := mul_assoc _ _ _
          _ < (t ^ 2 * em ^ 8) * (em * f670928 ^ 2) := mul_lt_mul_of_pos_right hnb hq
          _ = t * (em * f670928) ^ 2 * (t * em ^ 7) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ t * (em * f670928) ^ 2 * (1 * 1) :=
            mul_le_mul' le_rfl (mul_le_mul' ht.le (pow_le_one' hem.le 7))
          _ = t * (em * f670928) ^ 2 := by rw [mul_one, mul_one]
          _ < X := hX
      exact lt_irrefl _ this
  refine ⟨g1, ?_⟩
  rcases le_total w153357 r with hpr | hpr
  · rw [max_eq_right hpr]
    rcases hr with h3 | h3
    · calc r * f670928 ≤ (em ^ 6 * w153357) * f670928 := mul_le_mul' h3 le_rfl
        _ ≤ (1 * w153357) * f670928 := mul_le_mul' (mul_le_mul' (pow_le_one' hem.le 6) le_rfl) le_rfl
        _ = w153357 * f670928 := by rw [one_mul]
        _ < X := g2
    · refine lt_of_mul_lt_mul_left (a := em) ?_ zero_le
      calc em * (r * f670928) ≤ em * (nb * wl * f670928) := mul_le_mul' le_rfl (mul_le_mul' h3 le_rfl)
        _ = nb * f670928 * (wl * em) := by ac_rfl
        _ = nb * f670928 ^ 2 := by rw [hwl, pow_two, mul_assoc]
        _ < (t ^ 2 * em ^ 8) * f670928 ^ 2 := mul_lt_mul_of_pos_right hnb (pow_pos w668137 2)
        _ = em * (t * (em * f670928) ^ 2) * (t * em ^ 5) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ em * (t * (em * f670928) ^ 2) * (1 * 1) :=
            mul_le_mul' le_rfl (mul_le_mul' ht.le (pow_le_one' hem.le 5))
        _ = em * (t * (em * f670928) ^ 2) := by rw [mul_one, mul_one]
        _ < em * X := mul_lt_mul_of_pos_left hX hemp
  · rw [max_eq_left hpr]; exact g2

theorem w558904 (x w223984 y2 w501625 u v1 v2 v3 c : Γ) (hc : c ≠ 0) (h : u ≤ max v1 (max v2 v3))
    (hu : u = x * c) (h1 : v1 ≤ w223984 * c) (h2 : v2 = y2 * c) (h3 : v3 = w501625 * c) :
    x ≤ w223984 ∨ x ≤ y2 ∨ x ≤ w501625 := by
  have hcp : 0 < c := zero_lt_iff.2 hc
  rcases le_max_iff.1 h with h' | h'
  · exact Or.inl (le_of_mul_le_mul_right (hu ▸ h'.trans h1) hcp)
  rcases le_max_iff.1 h' with h'' | h''
  · exact Or.inr (Or.inl (le_of_mul_le_mul_right (hu ▸ h2 ▸ h'') hcp))
  · exact Or.inr (Or.inr (le_of_mul_le_mul_right (hu ▸ h3 ▸ h'') hcp))

theorem w634042 (x w223984 y2 u v1 v2 c : Γ) (hc : c ≠ 0) (h : u ≤ max v1 v2)
    (hu : u = x * c) (h1 : v1 ≤ w223984 * c) (h2 : v2 = y2 * c) : x ≤ w223984 ∨ x ≤ y2 := by
  have hcp : 0 < c := zero_lt_iff.2 hc
  rcases le_max_iff.1 h with h' | h'
  · exact Or.inl (le_of_mul_le_mul_right (hu ▸ h'.trans h1) hcp)
  · exact Or.inr (le_of_mul_le_mul_right (hu ▸ h2 ▸ h') hcp)

theorem w796787 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) : m768693 D δ (w023256 a) 0 = m768693 D δ a 2 := by
  unfold m768693
  congr 1
  simp [v015178, Matrix.det_fin_three, w023256, Fin.succAbove]
  ring

theorem w671620 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (h2 : w 2 < 1) (w050337 : w897359 D a)
    (hem : e721402 w a < 1) (w062432 : w022940 D w δ a) (hn : w623087 w a) (hX : X ≠ 0)
    (hz : w211410 D w δ a = X ^ 2) (w845670 : ¬ w211410 D w δ a ≤ (w 2 * (e721402 w a * f670928 D w a) ^ 2) ^ 2)
    (w595813 : w130820 D w δ a ≤ w 2 * X) :
    w544947 D w δ a 2 * e721402 w a * f670928 D w a < X ∧ o153732 D w a * f670928 D w a < X := by
  have hw0 : ∀ i, w (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (w050337.ne i)
  have hle : ∀ i, w (a i) ≤ n746359 w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have w595136 : n746359 w a ≠ 0 := by
    intro h
    have h0 := hle 0
    rw [h] at h0
    exact hw0 0 (le_antisymm h0 zero_le)
  have w291740 : 0 < n746359 w a := zero_lt_iff.2 w595136
  have hmax : max (w (a 0)) (w (a 1)) < n746359 w a := by
    have h := hem
    rw [e721402, div_lt_iff₀ w291740, one_mul] at h
    exact h
  have w890153 : v081207 w a = e721402 w a := by
    have h23 : max (w (a 0)) (w (a 1)) ≤ max (w (a 2)) (w (a 3)) := by
      by_contra hc
      have hc' := lt_of_not_ge hc
      have key : ∀ i, w (a i) ≤ max (w (a 0)) (w (a 1)) := by
        intro i
        fin_cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
        · exact (le_max_left _ _).trans hc'.le
        · exact (le_max_right _ _).trans hc'.le
      exact absurd (Finset.sup_le fun i _ => key i) (not_le.2 hmax)
    rw [v081207, e721402, min_eq_left h23]
  have w404545 : w (4 : F) = w 2 ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, pow_two]
  have hnb : o097893 w a < w 2 ^ 2 * e721402 w a ^ 8 := by
    have h := hn
    rw [w623087, w890153, w404545] at h
    exact h
  have hb : o097893 w a < w 2 * e721402 w a ^ 8 :=
    hnb.trans_le (mul_le_mul' (by rw [pow_two]; exact mul_le_of_le_one_right' h2.le) le_rfl)
  obtain ⟨w254759, w287166, w091250, w605702, h23⟩ := w057957 K F D w δ a h2 w050337 hem w062432 hb
  have hP : w (v132842 D a 0 1) = w153357 D w a * n746359 w a ^ 2 := by
    rw [w153357, div_mul_cancel₀ _ (pow_ne_zero 2 w595136)]
  have hM : w (m768693 D δ a 2) = w544947 D w δ a 2 * n746359 w a ^ 3 := by
    rw [w544947, div_mul_cancel₀ _ (pow_ne_zero 3 w595136)]
  have hB : w (v641011 a) = o097893 w a * n746359 w a ^ 8 := by
    rw [o097893, div_mul_cancel₀ _ (pow_ne_zero 8 w595136)]
  have hA : w (a 0) = e721402 w a * n746359 w a := by
    rw [e721402, ← w254759, max_self, div_mul_cancel₀ _ w595136]
  have hA1 : w (a 1) = e721402 w a * n746359 w a := w254759 ▸ hA
  have w304012 : e721402 w a ≠ 0 := by
    intro h
    have h' := hA
    rw [h, zero_mul] at h'
    exact hw0 0 h'
  have hQ : w (v132842 D a 3 1) = f670928 D w a * n746359 w a ^ 2 := by
    have w713276 : e721402 w a * n746359 w a * n746359 w a ≠ 0 := mul_ne_zero (mul_ne_zero w304012 w595136) w595136
    rw [← w605702, lam, map_div₀, map_mul, hA1, w091250]
    calc w (v132842 D a 3 1)
        = w (v132842 D a 3 1) / (e721402 w a * n746359 w a * n746359 w a) * (e721402 w a * n746359 w a * n746359 w a) :=
          (div_mul_cancel₀ _ w713276).symm
      _ = w (v132842 D a 3 1) / (e721402 w a * n746359 w a * n746359 w a) * e721402 w a * n746359 w a ^ 2 := by
          rw [pow_two]; ac_rfl
  have w371983 : f670928 D w a ≠ 0 := by
    intro h
    have h' := hQ
    rw [h, zero_mul] at h'
    exact (Valuation.ne_zero_iff w).2 (w050337.w727026 3 1 (by decide)) h'
  have hpn0 : w153357 D w a ≠ 0 := by
    intro h
    have h' := hP
    rw [h, zero_mul] at h'
    exact (Valuation.ne_zero_iff w).2 (w050337.w727026 0 1 (by decide)) h'
  have w306385 := w062432
  rw [w022940, if_pos hem] at w306385
  have w660390 : w 2 * (e721402 w a * f670928 D w a) ^ 2 < X := by
    rw [hz] at w845670
    exact lt_of_pow_lt_pow_left₀ 2 zero_le (lt_of_not_ge w845670)
  have w165745 : w (a 0) ≠ n746359 w a := fun h => (ne_of_lt hmax) (by rw [← w254759, max_self, h])
  have w118733 : w743370 D w δ a ≤ w 2 * X :=
    le_trans (Finset.le_sup (f := fun k => w743370 D w δ (w021641 k a)) (Finset.mem_univ 0)) w595813
  rw [w743370, if_neg w165745, if_pos w287166] at w118733
  have w823094 : w409785 D δ a * a 2 ^ 14 = a 0 ^ 7 * m768693 D δ a 2 ^ 2 +
      v132842 D a 1 3 * (a 2 ^ 8 * a 3 * v132842 D a 0 1 + v641011 a * a 0 * v132842 D a 1 3) := by
    rw [w409785, div_mul_cancel₀ _ (pow_ne_zero 14 (w050337.ne 2))]
  have w944431 : v132842 D a 1 3 * (a 2 ^ 8 * a 3 * v132842 D a 0 1) = w409785 D δ a * a 2 ^ 14 -
      (a 0 ^ 7 * m768693 D δ a 2 ^ 2 + v132842 D a 1 3 * (v641011 a * a 0 * v132842 D a 1 3)) := by
    rw [w823094]; ring
  have w692786 : w (v132842 D a 1 3) = w (v132842 D a 3 1) := by
    rw [show v132842 D a 1 3 = -v132842 D a 3 1 by simp only [v132842]; ring, Valuation.map_neg]
  have w422788 : w (v132842 D a 1 3 * (a 2 ^ 8 * a 3 * v132842 D a 0 1)) ≤ max (w (w409785 D δ a * a 2 ^ 14))
      (max (w (a 0 ^ 7 * m768693 D δ a 2 ^ 2)) (w (v132842 D a 1 3 * (v641011 a * a 0 * v132842 D a 1 3)))) := by
    rw [w944431]
    exact (Valuation.map_sub _ _ _).trans (max_le_max le_rfl (Valuation.map_add _ _ _))
  have w400209 := w558904 (f670928 D w a * w153357 D w a) (w 2 * X) (e721402 w a ^ 7 * w544947 D w δ a 2 ^ 2)
    (o097893 w a * e721402 w a * f670928 D w a ^ 2) _ _ _ _ (n746359 w a ^ 13) (pow_ne_zero 13 w595136) w422788
    (by simp only [map_mul, map_pow, w692786, hQ, w287166, w091250, hP]
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by
      calc w (w409785 D δ a * a 2 ^ 14) = n746359 w a * w (w409785 D δ a) * n746359 w a ^ 13 := by
            rw [map_mul, map_pow, w287166]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ w 2 * X * n746359 w a ^ 13 := mul_le_mul' w118733 le_rfl)
    (by simp only [map_mul, map_pow, hA, hM]
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by simp only [map_mul, w692786, hQ, hB, hA]
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have w984532 : n746359 w (w023256 a) = n746359 w a := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
    · fin_cases i
      · exact hle 2
      · exact hle 3
      · exact hle 0
      · exact hle 1
    · rw [← w287166]
      exact Finset.le_sup (f := fun i => w (w023256 a i)) (Finset.mem_univ 0)
  have w729528 : w743370 D w δ (w023256 a) ≤ w 2 * X :=
    le_trans (Finset.le_sup (f := fun k => w743370 D w δ (w021641 k a)) (Finset.mem_univ 2)) w595813
  rw [w743370, w984532, if_pos (show w (w023256 a 0) = n746359 w a from w287166)] at w729528
  have w085577 : w104755 D δ (w023256 a) * a 2 ^ 7 =
      m768693 D δ a 2 ^ 2 + a 3 * a 0 * v132842 D a 3 1 * v132842 D a 0 1 := by
    have w499652 : v132842 D (w023256 a) 1 3 = v132842 D a 3 1 := rfl
    have w417024 : v132842 D (w023256 a) 2 3 = v132842 D a 0 1 := rfl
    have e0 : w023256 a 0 = a 2 := rfl
    have e1 : w023256 a 1 = a 3 := rfl
    have e2 : w023256 a 2 = a 0 := rfl
    rw [w104755, w499652, w417024, e0, e1, e2, w796787, div_mul_cancel₀ _ (pow_ne_zero 7 (w050337.ne 2))]
  have w600564 : w (m768693 D δ a 2 ^ 2) ≤
      max (w (w104755 D δ (w023256 a) * a 2 ^ 7)) (w (a 3 * a 0 * v132842 D a 3 1 * v132842 D a 0 1)) := by
    rw [show m768693 D δ a 2 ^ 2 = w104755 D δ (w023256 a) * a 2 ^ 7 - a 3 * a 0 * v132842 D a 3 1 * v132842 D a 0 1
      by rw [w085577]; ring]
    exact Valuation.map_sub _ _ _
  have w238992 := w634042 (w544947 D w δ a 2 ^ 2) (w 2 * X) (e721402 w a * f670928 D w a * w153357 D w a) _ _ _
    (n746359 w a ^ 6) (pow_ne_zero 6 w595136) w600564
    (by simp only [map_pow, hM]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by
      calc w (w104755 D δ (w023256 a) * a 2 ^ 7) = n746359 w a * w (w104755 D δ (w023256 a)) * n746359 w a ^ 6 := by
            rw [map_mul, map_pow, w287166]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ w 2 * X * n746359 w a ^ 6 := mul_le_mul' w729528 le_rfl)
    (by simp only [map_mul, w091250, hA, hQ, hP]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have hr := w634042 (w (v132842 D a 2 3) / n746359 w a ^ 2) (e721402 w a ^ 6 * w153357 D w a)
    (o097893 w a * w (lam D a)) _ _ _ (n746359 w a ^ 2) (pow_ne_zero 2 w595136) h23
    (div_mul_cancel₀ _ (pow_ne_zero 2 w595136)).symm
    (by rw [hP, mul_assoc])
    rfl
  obtain ⟨g1, g2⟩ := w514621 (w 2) (e721402 w a) (f670928 D w a) (w153357 D w a) (w544947 D w δ a 2) (o097893 w a)
    X (w (v132842 D a 2 3) / n746359 w a ^ 2) (w (lam D a)) h2 hem w304012 w371983 hpn0 hX hnb w306385.1 w660390
    w400209 w238992 hr w605702
  refine ⟨g1, lt_of_le_of_lt (mul_le_mul' ?_ le_rfl) g2⟩
  rw [o153732]
  rcases le_total (w (v132842 D a 0 1)) (w (v132842 D a 2 3)) with h | h
  · rw [max_eq_right h]; exact le_max_right _ _
  · rw [max_eq_left h, w153357]; exact le_max_left _ _

theorem w824791 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (g : F) : w (δ (g ^ 2) - 2 * g * δ g) ≤ w 2 * w g ^ 2 := by
  have hm := hap.mul g g
  simp only [Nat.cast_ofNat] at hm
  have e : δ (g ^ 2) - 2 * g * δ g = δ (g * g) - g * δ g - g * δ g := by rw [sq]; ring
  rw [e, sq (w g)]
  exact hm

theorem w730456 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (h2 : w 2 < 1) (h : F) : w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w 2 * w h ^ 8 := by
  have t1 := w824791 w δ hap (h ^ 4)
  have t2 := w824791 w δ hap (h ^ 2)
  have w823203 := w824791 w δ hap h
  have e1 : (h ^ 4) ^ 2 = h ^ 8 := by ring
  have e2 : (h ^ 2) ^ 2 = h ^ 4 := by ring
  rw [e1] at t1
  rw [e2] at t2
  have e : δ (h ^ 8) - 8 * h ^ 7 * δ h = (δ (h ^ 8) - 2 * h ^ 4 * δ (h ^ 4)) +
      (2 * h ^ 4) * (δ (h ^ 4) - 2 * h ^ 2 * δ (h ^ 2)) +
      (4 * h ^ 6) * (δ (h ^ 2) - 2 * h * δ h) := by ring
  have w503105 : w 2 ≤ 1 := h2.le
  have w336380 : w (4 : F) = w 2 * w 2 := by
    rw [← map_mul]; norm_num
  rw [e]
  refine le_trans (w.map_add _ _) (max_le (le_trans (w.map_add _ _) (max_le ?_ ?_)) ?_)
  · calc _ ≤ _ := t1
      _ = w 2 * w h ^ 8 := by rw [map_pow, ← pow_mul]
  · rw [map_mul, map_mul, map_pow]
    calc w 2 * w h ^ 4 * w (δ (h ^ 4) - 2 * h ^ 2 * δ (h ^ 2))
        ≤ w 2 * w h ^ 4 * (w 2 * (w h ^ 2) ^ 2) := by
          rw [map_pow] at t2; exact mul_le_mul_right t2 _
      _ = w 2 * (w 2 * w h ^ 8) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ w 2 * (1 * w h ^ 8) := mul_le_mul_right (mul_le_mul_left w503105 _) _
      _ = w 2 * w h ^ 8 := by rw [one_mul]
  · rw [map_mul, map_mul, map_pow, w336380]
    calc w 2 * w 2 * w h ^ 6 * w (δ (h ^ 2) - 2 * h * δ h)
        ≤ w 2 * w 2 * w h ^ 6 * (w 2 * w h ^ 2) := mul_le_mul_right w823203 _
      _ = w 2 * ((w 2 * w 2) * w h ^ 8) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ w 2 * (1 * w h ^ 8) := by
          refine mul_le_mul_right (mul_le_mul_left ?_ _) _
          calc w 2 * w 2 ≤ 1 * 1 := mul_le_mul' w503105 w503105
            _ = 1 := one_mul 1
      _ = w 2 * w h ^ 8 := by rw [one_mul]

theorem w452962 {F : Type} [Field F] (A h G dA w117276 x y u v z : F) (hh : h ≠ 0)
    (hG : G ≠ 0) (w954294 : w117276 ≠ 0) (h2 : (2 : F) ≠ 0) :
    h ^ 4 * G / 2 * (w117276 / h) *
        ((u * w117276 - y * (8 * h ^ 7 * w117276 * G + h ^ 8 * (8 * A ^ 7 * dA))) / (h ^ 8 * G * h)) -
      h ^ 4 * (w117276 / h) ^ 2 * (A ^ 8 * (4 * ((x * w117276 - y * dA) / (A * h)) / (w117276 / h)) + A ^ 4 - 1) =
    h ^ 4 * (w117276 / h) ^ 2 * ((z / 2 - 4 * A ^ 7 * x - (A ^ 4 - 1)) +
      ((u - h ^ 8 * z - G * v) + G * (v - 8 * h ^ 7 * y)) / (2 * h ^ 8)) := by
  field_simp
  ring

theorem w167785 (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (h2 : w 2 < 1) (hap : v090508 2 w δ)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (w050337 : w897359 D a) (hA : w (a 0 / a 1 - 1) < 1) :
    w (w163276 D δ a - (a 1 / a 3) ^ 4 * lam D a ^ 2 *
        ((a 0 / a 1) ^ 8 * (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a) + (a 0 / a 1) ^ 4 - 1)) ≤
      w ((a 1 / a 3) ^ 4 * lam D a ^ 2) *
        max (w (2 * ((a 0 / a 1) ^ 2 - 1))) (max (w 4) (w ((a 0 / a 1) ^ 8 - 1))) := by
  obtain ⟨-, w713276, hoff, w495259⟩ := w050337
  have ha0 := w713276 0
  have w350689 := w713276 1
  have w773225 := w713276 3
  have w279899 : (2 : F) ≠ 0 := two_ne_zero
  have hR' := hR (a 0 / a 1) hA
  set A := a 0 / a 1 with w948971
  set h := a 1 / a 3 with w730680
  have hh : h ≠ 0 := div_ne_zero w350689 w773225
  have hG : A ^ 8 - 1 ≠ 0 := by
    rw [w948971, div_pow, sub_ne_zero, Ne, div_eq_one_iff_eq (pow_ne_zero _ w350689)]
    exact hoff.1
  have e1 : a 1 = h * a 3 := by rw [w730680]; field_simp
  have hD1 : D (a 1) = h * D (a 3) + a 3 * D h := by
    conv_lhs => rw [e1]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hl : lam D a = D h / h := by
    simp only [lam, v132842]
    rw [hD1, e1]
    field_simp
    ring
  have w308160 : lam D a ≠ 0 := by
    simp only [lam]
    exact div_ne_zero (w495259 3 1 (by decide)) (mul_ne_zero w350689 w773225)
  have w954294 : D h ≠ 0 := by
    intro h0
    rw [hl, h0, zero_div] at w308160
    exact w308160 rfl
  have hbe : v641011 a / a 3 ^ 8 = h ^ 8 * (A ^ 8 - 1) := by
    simp only [v641011, w948971, w730680]
    field_simp
  have w772833 : v641011 a / (2 * a 1 ^ 4 * a 3 ^ 4) = h ^ 4 * (A ^ 8 - 1) / 2 := by
    simp only [v641011, w948971, w730680]
    field_simp
  have w357600 : w163276 D δ a = v641011 a / (2 * a 1 ^ 4 * a 3 ^ 4) * lam D a *
      symbol D δ (h ^ 8 * (A ^ 8 - 1)) h := by
    simp only [w163276]
    rw [hbe]
    ring
  have w536993 : D (h ^ 8 * (A ^ 8 - 1)) =
      8 * h ^ 7 * D h * (A ^ 8 - 1) + h ^ 8 * (8 * A ^ 7 * D A) := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
      smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have key : w163276 D δ a - h ^ 4 * lam D a ^ 2 *
      (A ^ 8 * (4 * symbol D δ A h / lam D a) + A ^ 4 - 1) =
      h ^ 4 * lam D a ^ 2 * ((δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) +
        ((δ (h ^ 8 * (A ^ 8 - 1)) - h ^ 8 * δ (A ^ 8 - 1) - (A ^ 8 - 1) * δ (h ^ 8)) +
          (A ^ 8 - 1) * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) / (2 * h ^ 8)) := by
    rw [w357600, w772833, hl]
    simp only [symbol]
    rw [w536993]
    exact w452962 A h (A ^ 8 - 1) (D A) (D h) (δ A) (δ h) (δ (h ^ 8 * (A ^ 8 - 1)))
      (δ (h ^ 8)) (δ (A ^ 8 - 1)) hh hG w954294 w279899
  rw [key, map_mul (w) (h ^ 4 * lam D a ^ 2)]
  refine mul_le_mul_right ?_ _
  refine le_trans (w.map_add _ _) (max_le hR' ?_)
  have hP := hap.mul (h ^ 8) (A ^ 8 - 1)
  simp only [Nat.cast_ofNat] at hP
  have hQ := w730456 w δ hap h2 h
  have hN : w ((δ (h ^ 8 * (A ^ 8 - 1)) - h ^ 8 * δ (A ^ 8 - 1) - (A ^ 8 - 1) * δ (h ^ 8)) +
      (A ^ 8 - 1) * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) ≤ w (A ^ 8 - 1) * (w 2 * w (h ^ 8)) := by
    refine le_trans (w.map_add _ _) (max_le ?_ ?_)
    · calc _ ≤ _ := hP
        _ = w (A ^ 8 - 1) * (w 2 * w (h ^ 8)) := by
          simp only [mul_comm, mul_left_comm]
    · rw [map_mul, map_pow (w) h 8]
      exact mul_le_mul_right hQ _
  have hpos : (0 : Γ) < w (2 * h ^ 8) :=
    (Valuation.pos_iff w).2 (mul_ne_zero w279899 (pow_ne_zero _ hh))
  rw [map_div₀, div_le_iff₀ hpos]
  calc _ ≤ _ := hN
    _ = w (A ^ 8 - 1) * w (2 * h ^ 8) := by rw [map_mul (w) 2]
    _ ≤ max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1))) * w (2 * h ^ 8) :=
      mul_le_mul_left (le_max_of_le_right (le_max_right _ _)) _

theorem w542932 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x / y) / (x / y) - (δ x / x - δ y / y)) ≤ w 2 := by
  have hq : x / y ≠ 0 := div_ne_zero hx hy
  have h := hap.mul (x / y) y
  rw [div_mul_cancel₀ x hy] at h
  simp only [Nat.cast_ofNat] at h
  have he : δ (x / y) / (x / y) - (δ x / x - δ y / y) =
      -(δ x - x / y * δ y - y * δ (x / y)) * x⁻¹ := by
    field_simp
    ring
  have hwx : w x ≠ 0 := (Valuation.ne_zero_iff w).mpr hx
  rw [he, map_mul, Valuation.map_neg, map_inv₀]
  calc w (δ x - x / y * δ y - y * δ (x / y)) * (w x)⁻¹ ≤ w 2 * (w (x / y) * w y) * (w x)⁻¹ :=
        mul_le_mul_of_nonneg_right h zero_le
    _ = w 2 := by rw [← map_mul, div_mul_cancel₀ x hy, mul_assoc, mul_inv_cancel₀ hwx, mul_one]

theorem w412834 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) :
    m768693 D δ a 2 + 4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3) =
      4 * (a 0 * a 1 * a 3) * (D (a 0 / a 1) / (a 0 / a 1) *
        -(δ (a 1 / a 3) / (a 1 / a 3) - (δ (a 1) / a 1 - δ (a 3) / a 3)) +
        lam D a * (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1))) := by
  have e0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have e1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have e2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  simp only [m768693, v015178, symbol, lam, v132842, Matrix.det_fin_three, Matrix.of_apply, e0, e1, e2,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ,
    Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

theorem w173745 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (hap : v090508 2 w δ) (w050337 : w897359 D a) :
    w (m768693 D δ a 2 + 4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3)) ≤
      w 8 * (w (a 0 * a 1 * a 3) * max (w (D (a 0 / a 1) / (a 0 / a 1))) (w (lam D a))) := by
  have h0 := w050337.ne 0
  have h1 := w050337.ne 1
  have h3 := w050337.ne 3
  rw [w412834 D δ a h0 h1 h3]
  have hp := w542932 w δ hap (a 0) (a 1) h0 h1
  have hq := w542932 w δ hap (a 1) (a 3) h1 h3
  have w376869 : w 8 = w 4 * w 2 := by rw [← map_mul]; norm_num
  set U := D (a 0 / a 1) / (a 0 / a 1)
  set M := max (w U) (w (lam D a))
  have hS : w (U * -(δ (a 1 / a 3) / (a 1 / a 3) - (δ (a 1) / a 1 - δ (a 3) / a 3)) +
      lam D a * (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1))) ≤ w 2 * M := by
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, Valuation.map_neg]
      calc w U * w (δ (a 1 / a 3) / (a 1 / a 3) - (δ (a 1) / a 1 - δ (a 3) / a 3))
          ≤ w U * w 2 := mul_le_mul_of_nonneg_left hq zero_le
        _ = w 2 * w U := mul_comm _ _
        _ ≤ w 2 * M := mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le
    · rw [map_mul]
      calc w (lam D a) * w (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1))
          ≤ w (lam D a) * w 2 := mul_le_mul_of_nonneg_left hp zero_le
        _ = w 2 * w (lam D a) := mul_comm _ _
        _ ≤ w 2 * M := mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le
  rw [map_mul, map_mul]
  calc w 4 * w (a 0 * a 1 * a 3) * w (U * -(δ (a 1 / a 3) / (a 1 / a 3) -
        (δ (a 1) / a 1 - δ (a 3) / a 3)) +
        lam D a * (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1)))
      ≤ w 4 * w (a 0 * a 1 * a 3) * (w 2 * M) := mul_le_mul_of_nonneg_left hS zero_le
    _ = w 8 * (w (a 0 * a 1 * a 3) * M) := by rw [w376869]; ac_rfl

theorem w154729 (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (h2 : w 2 < 1) (hap : v090508 2 w δ)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (w050337 : w897359 D a) (hem : e721402 w a < 1) (w062432 : w022940 D w δ a) (hn : w623087 w a)
    (hz : w211410 D w δ a = X ^ 2) (w845670 : ¬ w211410 D w δ a ≤ (w 2 * (e721402 w a * f670928 D w a) ^ 2) ^ 2)
    (w125360 : o153732 D w a * f670928 D w a < X) :
    w544947 D w δ a 2 * e721402 w a * f670928 D w a = X := by
  have w713276 := w050337.ne
  have w573381 : ∀ x : F, x ≠ 0 → 0 < w x := fun x hx => zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx)
  have hn1 := w713276 1
  have hn3 := w713276 3
  have w143865 := w713276 0
  have w605702 : lam D a ≠ 0 :=
    div_ne_zero (w050337.w727026 3 1 (by decide)) (mul_ne_zero (w713276 1) (w713276 3))
  have hle : ∀ i, w (a i) ≤ n746359 w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have w595136 : 0 < n746359 w a := lt_of_lt_of_le (w573381 _ (w713276 0)) (hle 0)
  have hMN : max (w (a 0)) (w (a 1)) < n746359 w a := by
    have h := hem
    unfold e721402 at h
    rwa [div_lt_iff₀ w595136, one_mul] at h
  have w261438 : max (w (a 2)) (w (a 3)) = n746359 w a := by
    apply le_antisymm (max_le (hle 2) (hle 3))
    have h : n746359 w a ≤ max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
      apply Finset.sup_le
      intro i _
      fin_cases i <;> simp [le_max_iff]
    rcases le_or_gt (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h' | h'
    · exact h.trans (max_le h' le_rfl)
    · exact absurd (h.trans (max_le le_rfl h'.le)) (not_le.2 hMN)
  have w890153 : v081207 w a = e721402 w a := by
    unfold v081207 e721402
    rw [w261438, min_eq_left (le_of_lt hMN)]
  have w993545 : o097893 w a < w 4 * e721402 w a ^ 8 := by
    have h := hn
    unfold w623087 at h
    rwa [w890153] at h
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have h42 : w 4 ≤ w 2 := by rw [h4, sq]; exact mul_le_of_le_one_left zero_le h2.le
  have w405886 : w 4 < 1 := lt_of_le_of_lt h42 h2
  have w376869 : w 8 ≤ w 2 := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
    exact mul_le_of_le_one_right zero_le w405886.le
  have hb : o097893 w a < w 2 * e721402 w a ^ 8 :=
    lt_of_lt_of_le w993545 (mul_le_mul_of_nonneg_right h42 zero_le)
  obtain ⟨w254759, -, h3, hl, -⟩ := w057957 K F D w δ a h2 w050337 hem w062432 hb
  have hM : max (w (a 0)) (w (a 1)) = w (a 1) := by rw [w254759, max_self]
  have w128328 : e721402 w a = w (a 1 / a 3) := by unfold e721402; rw [hM, map_div₀, h3]
  have hP : f670928 D w a = w (lam D a * (a 1 / a 3)) := by rw [← hl, w128328, map_mul]
  have hr0 : 0 < w (a 1 / a 3) := w573381 _ (div_ne_zero hn1 hn3)
  have w304012 : 0 < e721402 w a := by rw [w128328]; exact hr0
  have w444377 : (w 2 * (e721402 w a * f670928 D w a) ^ 2) ^ 2 < X ^ 2 := by
    rw [← hz]; exact not_le.1 w845670
  have w348554 : w 2 * (e721402 w a * f670928 D w a) ^ 2 < X := lt_of_pow_lt_pow_left₀ 2 zero_le w444377
  have w499691 : o097893 w a < e721402 w a ^ 8 :=
    lt_of_lt_of_le w993545 (mul_le_of_le_one_left zero_le w405886.le)
  have w056908 : p531163 D w a < X ^ 2 := by
    refine lt_of_le_of_lt ?_ w444377
    unfold p531163
    rw [max_eq_right w993545.le, div_le_iff₀ (mul_pos (pow_pos w304012 4)
      (mul_pos (w573381 4 (by norm_num)) (pow_pos w304012 8)))]
    calc f670928 D w a ^ 4 * o097893 w a ^ 2 ≤ f670928 D w a ^ 4 * (w 4 * e721402 w a ^ 8) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le w993545.le 2) zero_le
      _ = _ := by
          rw [w128328, hP]
          simp only [← map_pow, ← map_mul]
          congr 1
          ring
  have w353706 : (o153732 D w a * f670928 D w a) ^ 2 < X ^ 2 := pow_lt_pow_left₀ w125360 zero_le two_ne_zero
  have w357600 : w (w163276 D δ a) = X := by
    have hz' := hz
    unfold w211410 at hz'
    simp only [w499691, ↓reduceIte] at hz'
    have hsq : w (w163276 D δ a) ^ 2 = X ^ 2 := by
      rcases lt_trichotomy (w (w163276 D δ a) ^ 2) (X ^ 2) with h | h | h
      · exact absurd hz' (ne_of_lt (max_lt (max_lt w353706 w056908) h))
      · exact h
      · exact absurd hz' (ne_of_gt (lt_of_lt_of_le h (le_max_right _ _)))
    exact le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le hsq.le)
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le hsq.ge)
  have hA1 : w (a 0 / a 1) = 1 := by
    rw [map_div₀, w254759, div_self ((Valuation.ne_zero_iff w).2 hn1)]
  have hG : w ((a 0 / a 1) ^ 8 - 1) < w 4 := by
    have he : (a 0 / a 1) ^ 8 - 1 = (v641011 a / a 3 ^ 8) / (a 1 / a 3) ^ 8 := by
      unfold v641011
      field_simp
    have hnb : o097893 w a = w (v641011 a / a 3 ^ 8) := by unfold o097893; rw [map_div₀, map_pow, h3]
    rw [he, map_div₀, map_pow, div_lt_iff₀ (pow_pos hr0 8)]
    rw [hnb, w128328] at w993545
    exact w993545
  have hsq : ∀ x : F, w 2 < w (x - 1) → w (x ^ 2 - 1) = w (x - 1) ^ 2 := by
    intro x hx
    rw [show x ^ 2 - 1 = (x - 1) * ((x - 1) + 2) by ring, map_mul,
      Valuation.map_add_eq_of_lt_left _ hx, sq]
  have w974735 : ∀ x : F, w (x ^ 2 - 1) < 1 → w (x - 1) < 1 := by
    intro x hx
    by_contra hc
    rw [not_lt] at hc
    rw [hsq x (lt_of_lt_of_le h2 hc)] at hx
    exact absurd hx (not_lt.2 (one_le_pow₀ hc))
  have hA : w (a 0 / a 1 - 1) < 1 := by
    apply w974735; apply w974735; apply w974735
    rw [show (((a 0 / a 1) ^ 2) ^ 2) ^ 2 = (a 0 / a 1) ^ 8 by ring]
    exact lt_trans hG w405886
  have w848249 : w ((a 0 / a 1) ^ 4 - 1) ≤ w 2 := by
    by_contra hc
    rw [not_le] at hc
    have h := hsq _ hc
    rw [show ((a 0 / a 1) ^ 4) ^ 2 = (a 0 / a 1) ^ 8 by ring] at h
    rw [h, h4] at hG
    exact absurd hG (not_lt.2 (pow_le_pow_left₀ zero_le hc.le 2))
  have hF := w167785 K F D w δ a h2 hap hR w050337 hA
  have hWl : w ((a 1 / a 3) ^ 4 * lam D a ^ 2) = (e721402 w a * f670928 D w a) ^ 2 := by
    rw [w128328, hP]
    simp only [← map_pow, ← map_mul]
    congr 1
    ring
  have hA2 : w ((a 0 / a 1) ^ 2 - 1) ≤ 1 := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_of_eq w.map_one))
    rw [map_pow, hA1, one_pow]
  have hE : max (w (2 * ((a 0 / a 1) ^ 2 - 1))) (max (w 4) (w ((a 0 / a 1) ^ 8 - 1))) ≤ w 2 := by
    refine max_le ?_ (max_le h42 (le_trans hG.le h42))
    rw [map_mul]
    exact mul_le_of_le_one_right zero_le hA2
  have w740289 : (e721402 w a * f670928 D w a) ^ 2 * w 2 < X := by rw [mul_comm]; exact w348554
  have hT : w ((a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
      (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a) + (a 0 / a 1) ^ 4 - 1)) = X := by
    rw [← w357600]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, w357600]
    refine lt_of_le_of_lt hF (lt_of_le_of_lt ?_ w740289)
    rw [hWl]
    exact mul_le_mul_of_nonneg_left hE zero_le
  have hU : w ((a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
      (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a))) = X := by
    rw [← hT]
    apply Valuation.map_eq_of_sub_lt
    rw [hT, show (a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
        (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a)) - (a 1 / a 3) ^ 4 * lam D a ^ 2 *
        ((a 0 / a 1) ^ 8 * (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a) +
        (a 0 / a 1) ^ 4 - 1) = -((a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 4 - 1)) by ring,
      Valuation.map_neg, map_mul, hWl]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left w848249 zero_le) w740289
  have w306385 := w062432
  unfold w022940 at w306385
  simp only [hem, ↓reduceIte] at w306385
  obtain ⟨hpn, -⟩ := w306385
  have w653112 : e721402 w a * f670928 D w a * n746359 w a ^ 2 = w (lam D a * (a 0 * a 1)) := by
    rw [map_mul w (lam D a), map_mul w (a 0), w254759, w128328, hP, ← h3]
    simp only [← map_pow, ← map_mul]
    congr 1
    field_simp
  have w618899 : w (v132842 D a 0 1) < w (lam D a * (a 0 * a 1)) := by
    unfold w153357 at hpn
    rw [div_lt_iff₀ (pow_pos w595136 2)] at hpn
    rw [← w653112]
    exact hpn
  have hDA : D (a 0 / a 1) / (a 0 / a 1) = -v132842 D a 0 1 / (a 0 * a 1) := by
    rw [Derivation.leibniz_div]
    simp only [v132842, smul_eq_mul]
    field_simp
    ring
  have w443941 : w (D (a 0 / a 1) / (a 0 / a 1)) ≤ w (lam D a) := by
    rw [hDA, map_div₀, Valuation.map_neg, div_le_iff₀ (w573381 _ (mul_ne_zero w143865 hn1)), ← map_mul]
    exact w618899.le
  have hG' := w173745 K F D w δ a hap w050337
  rw [max_eq_right w443941] at hG'
  have w019127 : 0 < w (lam D a * a 1 ^ 2 / a 3 ^ 5) :=
    w573381 _ (div_ne_zero (mul_ne_zero w605702 (pow_ne_zero _ hn1)) (pow_ne_zero _ hn3))
  have w301807 : (a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
      (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a)) =
      4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3) *
        (lam D a * a 1 ^ 2 / a 3 ^ 5) * (a 0 / a 1) ^ 7 := by
    field_simp
  rw [w301807, map_mul, map_pow, hA1, one_pow, mul_one, map_mul] at hU
  have w944724 : w (a 0 * a 1 * a 3) * w (lam D a) * w (lam D a * a 1 ^ 2 / a 3 ^ 5) =
      (e721402 w a * f670928 D w a) ^ 2 := by
    rw [map_mul w (a 0 * a 1), map_mul w (a 0), w254759, w128328, hP]
    simp only [← map_pow, ← map_mul]
    congr 1
    field_simp
  have w032394 : w 8 * (w (a 0 * a 1 * a 3) * w (lam D a)) <
      w (4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3)) := by
    rw [← mul_lt_mul_iff_of_pos_right w019127, hU, mul_assoc, w944724]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right w376869 zero_le) w348554
  have hmi : w (m768693 D δ a 2) = w (4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3)) := by
    rw [← Valuation.map_neg w (4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3))]
    apply Valuation.map_eq_of_sub_lt
    rw [sub_neg_eq_add, Valuation.map_neg]
    exact lt_of_le_of_lt hG' w032394
  have hgoal : w544947 D w δ a 2 * e721402 w a * f670928 D w a =
      w (m768693 D δ a 2) * w (lam D a * a 1 ^ 2 / a 3 ^ 5) := by
    unfold w544947
    rw [w128328, hP, ← h3]
    simp only [← map_pow, ← map_mul, ← map_div₀]
    congr 1
    field_simp
  rw [hgoal, hmi, hU]

theorem w615685 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hx : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  refine not_le.1 fun hc => ?_
  have e1 : w (x + 1) = w (x - 1) := by
    rw [show x + 1 = (x - 1) + 2 by ring]
    exact Valuation.map_add_eq_of_lt_left w (lt_of_lt_of_le h2 hc)
  have e2 : w ((x - 1) * (x + 1)) = w (x - 1) ^ 2 := by rw [map_mul, e1, sq]
  have w694113 : w ((x ^ 2 + 1) * ((x - 1) * (x + 1))) = w (x - 1) ^ 4 := by
    have : w (x ^ 2 + 1) = w (x - 1) ^ 2 := by
      rw [show x ^ 2 + 1 = (x - 1) * (x + 1) + 2 by ring, Valuation.map_add_eq_of_lt_left w
        (by rw [e2]; exact lt_of_lt_of_le h2 (one_le_pow₀ hc)), e2]
    rw [map_mul, this, e2, ← pow_add]
  have w033666 : w (x ^ 4 + 1) = w (x - 1) ^ 4 := by
    rw [show x ^ 4 + 1 = (x ^ 2 + 1) * ((x - 1) * (x + 1)) + 2 by ring,
      Valuation.map_add_eq_of_lt_left w (by rw [w694113]; exact lt_of_lt_of_le h2 (one_le_pow₀ hc)), w694113]
  have w574061 : x ^ 8 - 1 = (x ^ 4 + 1) * ((x ^ 2 + 1) * ((x - 1) * (x + 1))) := by ring
  rw [w574061, map_mul, w033666, w694113] at hx
  exact absurd hx (not_lt.2 (one_le_mul (one_le_pow₀ hc) (one_le_pow₀ hc)))

theorem w922996 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hx : w (x - 1) < 1) : w (x ^ 2 - 1) < 1 := by
  rw [show x ^ 2 - 1 = (x - 1) * ((x - 1) + 2) by ring, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (Valuation.map_add_lt w hx h2).le) hx

theorem w989589 {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} (h : x = y * z)
    (hy : y ≠ 0) (hz : w z < 1) : w x < w y := by
  rw [h, map_mul]
  exact mul_lt_of_lt_one_right (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy)) hz

theorem w583314 {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} (h : x = y * z)
    (hz : w z ≤ 1) : w x ≤ w y := by
  rw [h, map_mul]
  exact mul_le_of_le_one_right' hz

theorem w312351 {F : Type} [Field F] (w : Valuation F Γ) {y z : F} (hy : y ≠ 0)
    (h : w (y * z) ≤ w y) : w z ≤ 1 := by
  rw [map_mul] at h
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy))

theorem w183829 {F : Type} [Field F] (w : Valuation F Γ) {y z : F}
    (h : w (y * z) < w y) : w z < 1 := by
  rw [map_mul] at h
  exact lt_of_mul_lt_mul_left' (by rwa [mul_one])

theorem w658263 {F : Type} [Field F] (w : Valuation F Γ) (c : F) {x y : F}
    (h : w x ≤ w y) : w (c * x) ≤ w (c * y) := by
  simp only [map_mul]
  exact mul_le_mul' le_rfl h

theorem w779467 {F : Type} [Field F] (w : Valuation F Γ) (c : F) {x y : F}
    (h : w x ≤ w y) : w (c * (x * x)) ≤ w (c * (y * y)) := by
  simp only [map_mul]
  exact mul_le_mul' le_rfl (mul_le_mul' h h)

theorem w142368 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (w050337 : w897359 D a) (w947021 : Flat S a X) (hst : w783729 S a L) (hem : e721402 S.w579066 a < 1)
    (w143865 : ¬ w623087 S.w579066 a) (hn : w623087 (S.w d0) a) (w831082 : v667774) (h1 : X = S.w579066 2 * e721402 S.w579066 a ^ 4 * L ^ 2) (d : S.Dir)
    (hd : ¬ w211410 D (S.w d) (S.δ d) a ≤ (S.w d 2 * (e721402 (S.w d) a * f670928 D (S.w d) a) ^ 2) ^ 2) :
    S.w d (Q D S.δ0 a) ≤ X := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have ha0 : a 0 ≠ 0 := w050337.ne 0
  have w350689 : a 1 ≠ 0 := w050337.ne 1
  have w158765 : a 2 ≠ 0 := w050337.ne 2
  have w773225 : a 3 ≠ 0 := w050337.ne 3
  have w747130 : v132842 D a 3 1 ≠ 0 := w050337.w727026 3 1 (by decide)
  have w605702 : lam D a ≠ 0 := div_ne_zero w747130 (mul_ne_zero w350689 w773225)
  have hA : a 0 / a 1 ≠ 0 := div_ne_zero ha0 w350689
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero w350689 w773225
  have w364312 : w829584 D a ≠ 0 := by
    rw [w829584]; exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hh)) (pow_ne_zero _ w605702)
  have w573381 : ∀ (v : Valuation F Γ) {x : F}, x ≠ 0 → v x ≠ 0 := fun v x hx =>
    (Valuation.ne_zero_iff v).2 hx
  obtain ⟨hdir, -, w731351, w248331, w398580, w774753, w903265⟩ :=
    w497436 K F D S a X L d0 w050337 w947021 hst hem w143865 hn
  obtain ⟨w682118, w131353, w475099, w484180, w816998, w211625⟩ := hdir d
  obtain ⟨-, hcmp, w592256, -, hsym⟩ := w479905 K F D S
  have w739633 : S.w579066 2 < 1 := by simpa using S.small
  have w560937 : S.w579066 4 < S.w579066 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_lt_of_lt_one_right (zero_lt_iff.2 (w573381 _ two_ne_zero)) w739633
  have h4 : S.w579066 4 < 1 := w560937.trans w739633
  have w376869 : S.w579066 8 < 1 := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h4.le) w739633
  have w306891 : S.w579066 16 < 1 := by
    rw [show (16 : F) = 2 * 8 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' w376869.le) w739633
  have hnA : ∀ v : Valuation F Γ, v (a 0) ≤ n746359 v a := fun v =>
    Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ 0)
  have w246326 : ∀ v : Valuation F Γ, e721402 v a ≠ 0 := fun v => div_ne_zero
    (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (w573381 v ha0)) (le_max_left _ _)))
    (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (w573381 v ha0)) (hnA v)))
  have w055743 : o097893 S.w579066 a < S.w579066 2 * e721402 S.w579066 a ^ 8 := by
    rw [w731351]; exact mul_lt_mul_of_pos_right w560937 (zero_lt_iff.2 (pow_ne_zero _ (w246326 _)))
  obtain ⟨w763136, w540835, w748191, w335944, -⟩ := w057957 K F D S.w579066 S.δ0 a w739633 w050337 hem w248331 w055743
  have w057628 : ∀ v : Valuation F Γ, v (a 0) = v (a 1) → v (a 3) = n746359 v a →
      e721402 v a = v (a 1 / a 3) := by
    intro v w254759 h3; rw [e721402, w254759, max_self, ← h3, map_div₀]
  have w822471 : ∀ v : Valuation F Γ, v (a 0) = v (a 1) → v (a 3) = n746359 v a →
      v (lam D a) * e721402 v a = f670928 D v a → f670928 D v a = v (lam D a * (a 1 / a 3)) := by
    intro v w254759 h3 hl; rw [← hl, w057628 v w254759 h3, map_mul]
  have w179714 : ∀ v : Valuation F Γ, v (a 0) = v (a 1) → v (a 3) = n746359 v a →
      v (lam D a) * e721402 v a = f670928 D v a → v 2 * (e721402 v a * f670928 D v a) ^ 2 = v (w829584 D a) := by
    intro v w254759 h3 hl
    rw [w822471 v w254759 h3 hl, w057628 v w254759 h3]
    simp only [← map_pow, ← map_mul]
    congr 1; rw [w829584]; ring
  have w304012 := w057628 _ w763136 w748191
  have w371983 := w822471 _ w763136 w748191 w335944
  have w767044 : S.w579066 (a 1 / a 3) < 1 := by rw [← w304012]; exact hem
  have w863007 : v081207 S.w579066 a = e721402 S.w579066 a := by
    rw [v081207, e721402, w763136, max_self, w540835, w748191, max_self, min_eq_left (w763136.symm.le.trans (hnA _))]
  have hL : L = S.w579066 (lam D a) := by
    rw [← hst.1, v688224, w863007, w371983, w304012, ← map_div₀, mul_div_cancel_right₀ _ hh]
  have hX : X = S.w579066 (w829584 D a) := by
    rw [h1, w304012, hL, w829584]; simp only [map_mul, map_pow]
  have w671926 : S.w579066 (a 0 / a 1) = 1 := by rw [map_div₀, w763136, div_self (w573381 _ w350689)]
  have hu0 : S.w579066 ((a 0 / a 1) ^ 8 - 1) = S.w579066 4 := by
    have e : (a 0 / a 1) ^ 8 - 1 = v641011 a / a 3 ^ 8 / (a 1 / a 3) ^ 8 := by
      rw [v641011]; field_simp
    have h' := w731351
    rw [o097893, w304012, ← w748191] at h'
    simp only [← map_pow, ← map_div₀, ← map_mul] at h'
    rw [e, map_div₀ S.w579066 (v641011 a / a 3 ^ 8), h', map_mul, mul_div_assoc,
      div_self (w573381 _ (pow_ne_zero _ hh)), mul_one]
  have w747243 : S.w579066 (a 0 / a 1 - 1) < 1 := w615685 S.w579066 w739633 _ (by rw [hu0]; exact h4)
  have w301802 : S.w579066 ((a 0 / a 1) ^ 2 - 1) < 1 := w922996 S.w579066 w739633 _ w747243
  have w846707 : S.w579066 ((a 0 / a 1) ^ 4 - 1) ≤ S.w579066 2 := by
    refine not_lt.1 fun hc => ?_
    have e := Valuation.map_add_eq_of_lt_left S.w579066 hc
    have : S.w579066 ((a 0 / a 1) ^ 8 - 1) =
        S.w579066 ((a 0 / a 1) ^ 4 - 1) * S.w579066 ((a 0 / a 1) ^ 4 - 1) := by
      rw [show (a 0 / a 1) ^ 8 - 1 = ((a 0 / a 1) ^ 4 - 1) * ((a 0 / a 1) ^ 4 - 1 + 2) by ring,
        map_mul, e]
    rw [hu0, show (4 : F) = 2 * 2 by norm_num, map_mul] at this
    exact absurd this (ne_of_lt (lt_of_lt_of_le
      (mul_lt_mul_of_pos_right hc (zero_lt_iff.2 (w573381 _ two_ne_zero))) (mul_le_mul' le_rfl hc.le)))
  have w712088 : w211410 D S.w579066 S.δ0 a ≤ (S.w579066 2 * (e721402 S.w579066 a * f670928 D S.w579066 a) ^ 2) ^ 2 := by
    rw [w398580, w179714 _ w763136 w748191 w335944, ← hX]
  have w559266 : o153732 D S.w579066 a * f670928 D S.w579066 a ≤ S.w579066 2 * X := by
    have := w774753; simpa only [w359541, w712088, ↓reduceIte] using this
  have w187728 : S.w579066 (v132842 D a 0 1 / a 3 ^ 2) ≤ o153732 D S.w579066 a := by
    rw [o153732, ← w748191, map_div₀, map_pow, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (le_max_left _ _) le_rfl
  have w396641 : S.w579066 (v132842 D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3))) ≤ S.w579066 (2 * w829584 D a) := by
    rw [map_mul, map_mul S.w579066 2, ← w371983, ← hX]; exact (mul_le_mul' w187728 le_rfl).trans w559266
  have w225285 : S.w579066 (v132842 D a 0 1 / (a 0 * a 1)) ≤ S.w579066 (4 * lam D a * (a 1 / a 3)) := by
    have w240242 : 2 * w829584 D a ≠ 0 := mul_ne_zero two_ne_zero w364312
    have hz : S.w579066 (v132842 D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3)) / (2 * w829584 D a)) ≤ 1 :=
      w312351 S.w579066 w240242 (by rw [mul_div_cancel₀ _ w240242]; exact w396641)
    refine w583314 S.w579066
      (z := v132842 D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3)) / (2 * w829584 D a) * (a 1 / a 0)) ?_ ?_
    · rw [w829584]; field_simp; ring
    · rw [map_mul, map_div₀ S.w579066 (a 1), ← w763136, div_self (w573381 _ ha0), mul_one]; exact hz
  have w543942 : S.w579066 (v132842 D a 0 1 / (a 0 * a 1)) ≤ S.w579066 (lam D a) := by
    refine w225285.trans (w583314 S.w579066 (z := 4 * (a 1 / a 3)) (by ring) ?_)
    rw [map_mul]; exact mul_le_one' h4.le w767044.le
  have hDA : D (a 0 / a 1) / (a 0 / a 1) = -(v132842 D a 0 1 / (a 0 * a 1)) := by
    rw [Derivation.leibniz_div]; simp only [v132842, smul_eq_mul]; field_simp; ring
  have w706330 : D (a 1 / a 3) / (a 1 / a 3) = lam D a := by
    rw [Derivation.leibniz_div]; simp only [lam, v132842, smul_eq_mul]; field_simp
  have w549766 : S.w579066 (D (a 0 / a 1) / (a 0 / a 1)) ≤ S.w579066 (lam D a) := by
    rw [hDA, Valuation.map_neg]; exact w543942
  have w703341 : S.w579066 (v833724 D a / 2) < X := by
    rw [hX]
    have w713276 : 4 * lam D a * (a 1 / a 3) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) w605702) hh
    refine w989589 S.w579066 (z := v132842 D a 0 1 / (a 0 * a 1) / (4 * lam D a * (a 1 / a 3)) *
      (a 1 / a 3) * (a 0 / a 1) ^ 8) ?_ w364312 ?_
    · rw [v833724, w829584]; field_simp; ring
    · have hq : S.w579066 (v132842 D a 0 1 / (a 0 * a 1) / (4 * lam D a * (a 1 / a 3))) ≤ 1 :=
        w312351 S.w579066 w713276 (by rw [mul_div_cancel₀ _ w713276]; exact w225285)
      rw [map_mul, map_mul, map_pow, w671926, one_pow, mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hq) w767044
  have w221876 := (w831082 K F S.w579066 S.δ0 w739633 S.w121116).2
  have hF0 := w167785 K F D S.w579066 S.δ0 a w739633 S.w121116 w221876 w050337 w747243
  have w361782 := hsym d (a 0 / a 1) (a 1 / a 3) hA hh
  have hT : ∀ g, S.w579066 g < X → S.w d g < X := fun g hg => (w592256 d g X w947021.2.1).1 hg
  have w068834 : w875373 (1 : Γ) = 0 := by simpa using S.w342915 1
  have w857782 : ∀ g, S.w579066 g < 1 → S.w d g < 1 := fun g hg => (w592256 d g 1 w068834).1 hg
  have w603222 : S.w d (a 0 / a 1 - 1) < 1 := w857782 _ w747243
  have w057948 : S.w d (a 0 / a 1) = 1 := by
    have := Valuation.map_one_add_of_lt (S.w d) w603222; rwa [add_sub_cancel] at this
  have w539215 : S.w d 2 = S.w579066 2 := by
    have hl := S.size d 2
    have ho : w875373 (S.w d 2) = 0 := by have := S.const d 2; rwa [map_ofNat] at this
    have w116903 := S.w342915 2
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · rcases (hcmp _ _ (w573381 _ two_ne_zero) (w573381 _ two_ne_zero)).1 h with h' | ⟨-, h'⟩
      · rw [hl] at h'; exact lt_irrefl _ h'
      · rw [ho, w116903] at h'; exact lt_irrefl _ h'
    · rcases (hcmp _ _ (w573381 _ two_ne_zero) (w573381 _ two_ne_zero)).1 h with h' | ⟨-, h'⟩
      · rw [hl] at h'; exact lt_irrefl _ h'
      · rw [ho, w116903] at h'; exact lt_irrefl _ h'
  have hud : S.w d ((a 0 / a 1) ^ 8 - 1) < S.w d 2 := by
    rw [w539215]; exact (w592256 d _ (S.w579066 2) (S.w342915 2)).1 (by rw [hu0]; exact w560937)
  have w700477 : o097893 (S.w d) a < S.w d 2 * e721402 (S.w d) a ^ 8 := by
    have w713276 : n746359 (S.w d) a ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (w573381 _ ha0)) (hnA _))
    rw [o097893, e721402, div_pow, ← mul_div_assoc, div_eq_mul_inv, div_eq_mul_inv]
    refine mul_lt_mul_of_pos_right ?_ (zero_lt_iff.2 (inv_ne_zero (pow_ne_zero _ w713276)))
    rw [show v641011 a = a 1 ^ 8 * ((a 0 / a 1) ^ 8 - 1) by rw [v641011]; field_simp, map_mul, map_pow,
      mul_comm (S.w d 2)]
    calc S.w d (a 1) ^ 8 * S.w d ((a 0 / a 1) ^ 8 - 1) < S.w d (a 1) ^ 8 * S.w d 2 :=
          mul_lt_mul_of_pos_left hud (zero_lt_iff.2 (pow_ne_zero _ (w573381 _ w350689)))
      _ ≤ max (S.w d (a 0)) (S.w d (a 1)) ^ 8 * S.w d 2 :=
          mul_le_mul' (pow_le_pow_left' (le_max_right _ _) 8) le_rfl
  obtain ⟨w682478, w469865, w999239, w554202, -⟩ := w057957 K F D (S.w d) (S.δ d) a w682118 w050337 w131353 w475099 w700477
  have w296923 := w057628 _ w682478 w999239
  have w973578 := w822471 _ w682478 w999239 w554202
  have w656390 : S.w d (w829584 D a) < X := by
    have h := hd
    rw [w484180, w179714 _ w682478 w999239 w554202] at h
    exact lt_of_pow_lt_pow_left' 2 (not_le.1 h)
  have w528665 := (w831082 K F (S.w d) (S.δ d) w682118 (S.ap d)).2
  have w995398 := w167785 K F D (S.w d) (S.δ d) a w682118 (S.ap d) w528665 w050337 w603222
  have hG := w173745 K F D (S.w d) (S.δ d) a (S.ap d) w050337
  set s0 := symbol D S.δ0 (a 0 / a 1) (a 1 / a 3) with w593243
  set s := symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) with w039754
  set P := (a 1 / a 3) ^ 4 * lam D a ^ 2 with w799076
  have w046364 : w829584 D a = 2 * P := by rw [w829584, w799076]; ring
  have hX2 : S.w579066 P * S.w579066 2 = X := by rw [hX, w046364, map_mul S.w579066 2 P]; exact mul_comm _ _
  have w731517 : max (S.w579066 (2 * ((a 0 / a 1) ^ 2 - 1)))
      (max (S.w579066 4) (S.w579066 ((a 0 / a 1) ^ 8 - 1))) ≤ S.w579066 2 := by
    refine max_le ?_ (max_le w560937.le (by rw [hu0]; exact w560937.le))
    rw [map_mul]; exact mul_le_of_le_one_right' w301802.le
  have w801486 : S.w579066 (w163276 D S.δ0 a - P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a) +
      (a 0 / a 1) ^ 4 - 1)) ≤ X := by
    rw [← hX2]; exact hF0.trans (mul_le_mul' le_rfl w731517)
  have w982001 : S.w579066 (P * ((a 0 / a 1) ^ 4 - 1)) ≤ X := by
    rw [← hX2, map_mul]; exact mul_le_mul' le_rfl w846707
  have hs0 : S.w579066 (2 * s0) ≤ S.w579066 (lam D a) := by
    have hk : S.w579066 (P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a))) ≤ X := by
      rw [show P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a)) = w163276 D S.δ0 a -
        P * ((a 0 / a 1) ^ 4 - 1) - (w163276 D S.δ0 a - P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a) +
        (a 0 / a 1) ^ 4 - 1)) by ring]
      exact Valuation.map_sub_le _ (Valuation.map_sub_le _ w903265.le w982001) w801486
    have hu : S.w579066 ((a 0 / a 1) ^ 8 * (2 * s0 / lam D a)) ≤ 1 := by
      refine w312351 S.w579066 w364312 ?_
      rw [show w829584 D a * ((a 0 / a 1) ^ 8 * (2 * s0 / lam D a)) =
        P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a)) by rw [w046364]; ring, ← hX]
      exact hk
    refine w583314 S.w579066 (z := (a 0 / a 1) ^ 8 * (2 * s0 / lam D a) / (a 0 / a 1) ^ 8)
      (by field_simp) ?_
    rw [map_div₀, map_pow, w671926, one_pow, div_one]; exact hu
  have w994857 : S.w579066 (s - s0) ≤ S.w579066 (2 * lam D a) := by
    rw [w706330, max_eq_right w549766, ← map_mul] at w361782; exact w361782
  have hs : S.w579066 (2 * s) ≤ S.w579066 (lam D a) := by
    rw [show 2 * s = 2 * s0 + 2 * (s - s0) by ring]
    refine Valuation.map_add_le _ hs0 ?_
    refine (w583314 S.w579066 (z := 2) (by ring) w739633.le).trans (w994857.trans ?_)
    exact w583314 S.w579066 (z := 2) (by ring) w739633.le
  have w583829 : S.w579066 (2 * (s0 - s)) ≤ S.w579066 (4 * lam D a) := by
    rw [map_mul, Valuation.map_sub_swap, show (4 : F) * lam D a = 2 * (2 * lam D a) by ring,
      map_mul S.w579066 2 (2 * lam D a)]
    exact mul_le_mul' le_rfl w994857
  have w033714 : S.w579066 (2 * (s0 + s)) ≤ S.w579066 (lam D a) := by
    rw [mul_add]; exact Valuation.map_add_le _ hs0 hs
  have w003705 : S.w579066 (4 * lam D a) < S.w579066 (lam D a) :=
    w989589 S.w579066 (z := 4) (by ring) w605702 h4
  have w510697 : n746359 (S.w d) (w023256 a) = n746359 (S.w d) a := by
    unfold n746359
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 2)
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 3)
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 0)
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 1)
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact Finset.le_sup (f := fun i => S.w d (w023256 a i)) (Finset.mem_univ 2)
      · exact Finset.le_sup (f := fun i => S.w d (w023256 a i)) (Finset.mem_univ 3)
      · exact Finset.le_sup (f := fun i => S.w d (w023256 a i)) (Finset.mem_univ 0)
      · exact Finset.le_sup (f := fun i => S.w d (w023256 a i)) (Finset.mem_univ 1)
  have hmi : m768693 D (S.δ d) (w023256 a) 0 = m768693 D (S.δ d) a 2 := by
    unfold m768693; congr 1; simp [v015178, w023256, Matrix.det_fin_three, Fin.succAbove]; ring
  have w247376 : S.w d (a 2) * S.w d (w104755 D (S.δ d) (w023256 a)) ≤ S.w d 2 * X := by
    have w860464 : w743370 D (S.w d) (S.δ d) (w023256 a) ≤ w130820 D (S.w d) (S.δ d) a :=
      Finset.le_sup (f := fun k => w743370 D (S.w d) (S.δ d) (w021641 k a)) (Finset.mem_univ 2)
    have h2' : w130820 D (S.w d) (S.δ d) a ≤ S.w d 2 * X := by
      have := w816998; simpa only [w359541, hd, ↓reduceIte] using this
    have e : S.w d (w023256 a 0) = n746359 (S.w d) (w023256 a) := by rw [w510697]; exact w469865
    have w977972 : w743370 D (S.w d) (S.δ d) (w023256 a) =
        S.w d (a 2) * S.w d (w104755 D (S.δ d) (w023256 a)) := by
      rw [w743370, ite_cond_eq_true _ _ (eq_true e), w510697, ← w469865]
    rw [← w977972]; exact w860464.trans h2'
  have hE : S.w d ((m768693 D (S.δ d) a 2 ^ 2 + a 3 * a 0 * v132842 D a 3 1 * v132842 D a 0 1) /
      (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) ≤ X := by
    have e : 2 * ((m768693 D (S.δ d) a 2 ^ 2 + a 3 * a 0 * v132842 D a 3 1 * v132842 D a 0 1) /
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) =
        a 2 * w104755 D (S.δ d) (w023256 a) * (a 2 ^ 6 / (a 3 ^ 6 * (a 0 / a 1) ^ 2)) := by
      have w085577 : w104755 D (S.δ d) (w023256 a) =
          (m768693 D (S.δ d) a 2 ^ 2 + a 3 * a 0 * v132842 D a 3 1 * v132842 D a 0 1) / a 2 ^ 7 := by
        rw [w104755, hmi]; rfl
      rw [w085577]; field_simp
    have hu : S.w d (a 2 ^ 6 / (a 3 ^ 6 * (a 0 / a 1) ^ 2)) = 1 := by
      rw [map_div₀, map_mul, map_pow, map_pow, map_pow, w057948, w469865, ← w999239, one_pow, mul_one,
        div_self (pow_ne_zero _ (w573381 _ w773225))]
    have h' : S.w d 2 * S.w d ((m768693 D (S.δ d) a 2 ^ 2 + a 3 * a 0 * v132842 D a 3 1 * v132842 D a 0 1) /
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) ≤ S.w d 2 * X := by
      rw [← map_mul, e, map_mul, hu, mul_one, map_mul]; exact w247376
    exact le_of_mul_le_mul_left h' (zero_lt_iff.2 (w573381 _ two_ne_zero))
  have w475631 : S.w d (P * ((a 0 / a 1) ^ 4 - 1)) ≤ X := by
    rcases le_or_gt (S.w d ((a 0 / a 1) ^ 4 - 1)) (S.w d 2) with ht | ht
    · refine le_of_lt (lt_of_le_of_lt ?_ w656390)
      rw [w046364, map_mul (S.w d) 2 P, map_mul (S.w d) P, mul_comm (S.w d 2)]
      exact mul_le_mul' le_rfl ht
    · have htne : (a 0 / a 1) ^ 4 - 1 ≠ 0 := by
        intro h; rw [h, map_zero] at ht; exact absurd ht (not_lt.2 zero_le)
      have e := Valuation.map_add_eq_of_lt_left (S.w d) ht
      have hnb : o097893 (S.w d) a = S.w d ((a 1 / a 3) ^ 8 * ((a 0 / a 1) ^ 4 - 1) ^ 2) := by
        rw [o097893, ← w999239, show v641011 a = a 3 ^ 8 * ((a 1 / a 3) ^ 8 * (((a 0 / a 1) ^ 4 - 1) *
          ((a 0 / a 1) ^ 4 - 1 + 2))) by rw [v641011]; field_simp; ring, map_mul (S.w d) (a 3 ^ 8),
          map_pow (S.w d) (a 3) 8, mul_div_cancel_left₀ _ (pow_ne_zero _ (w573381 _ w773225))]
        simp only [map_mul, map_pow, e, sq]
      have hle : S.w d 4 * e721402 (S.w d) a ^ 8 ≤ o097893 (S.w d) a := by
        rw [hnb, w296923, show (4 : F) = 2 * 2 by norm_num]
        simp only [map_mul, map_pow, sq]
        rw [mul_comm (S.w d 2 * S.w d 2)]
        exact mul_le_mul' le_rfl (mul_le_mul' ht.le ht.le)
      have hpos : p531163 D (S.w d) a = S.w d (P * ((a 0 / a 1) ^ 4 - 1)) ^ 2 := by
        rw [p531163, max_eq_left hle, hnb, w973578, w296923]
        simp only [← map_pow, ← map_mul, ← map_div₀]
        congr 1; rw [w799076]; field_simp
      have hz : p531163 D (S.w d) a ≤ X ^ 2 := by
        rw [← w484180, w211410]; exact le_trans (le_max_right _ _) (le_max_left _ _)
      rw [hpos] at hz
      exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hz
  have w536837 : S.w d (w163276 D (S.δ d) a - P * ((a 0 / a 1) ^ 8 * (4 * s / lam D a) +
      (a 0 / a 1) ^ 4 - 1)) < X := by
    refine lt_of_le_of_lt w995398 ?_
    have w456038 : S.w d P * S.w d (2 * ((a 0 / a 1) ^ 2 - 1)) < X := by
      rw [← map_mul]; apply hT; rw [hX]
      exact w989589 S.w579066 (z := (a 0 / a 1) ^ 2 - 1) (by rw [w046364]; ring) w364312 w301802
    have w475049 : S.w d P * S.w d 4 < X := by
      rw [← map_mul]; apply hT; rw [hX]
      exact w989589 S.w579066 (z := 2) (by rw [w046364]; ring) w364312 w739633
    have w303567 : S.w d P * S.w d ((a 0 / a 1) ^ 8 - 1) < X := by
      rw [← map_mul]; apply hT; rw [hX]
      refine w989589 S.w579066 (z := ((a 0 / a 1) ^ 8 - 1) / 2) (by rw [w046364]; ring) w364312 ?_
      rw [map_div₀, hu0, show (4 : F) = 2 * 2 by norm_num, map_mul,
        mul_div_cancel_right₀ _ (w573381 _ two_ne_zero)]
      exact w739633
    rcases max_cases (S.w d (2 * ((a 0 / a 1) ^ 2 - 1)))
      (max (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1))) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact w456038
    · rcases max_cases (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1)) with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h']
      · exact w475049
      · exact w303567
  generalize hg : m768693 D (S.δ d) a 2 + 4 * (a 0 * a 1 * a 3) * s = g at hG
  have hc : 2 * a 3 ^ 6 * (a 0 / a 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ w773225)) (pow_ne_zero _ hA)
  have hq : S.w579066 (2 * s / lam D a) ≤ 1 :=
    w312351 S.w579066 w605702 (by rw [mul_div_cancel₀ _ w605702]; exact hs)
  have w840940 : S.w d ((g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) /
      (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) < X := by
    have key : ∀ z : F, S.w579066 z ≤ S.w579066 (lam D a) →
        S.w d g ≤ S.w d (8 * (a 0 * a 1 * a 3) * z) →
        S.w d ((g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) / (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) < X := by
      intro z hz w101753
      have w597482 : S.w579066 (8 * (a 0 * a 1 * a 3) * z) ≤ S.w579066 (8 * (a 0 * a 1 * a 3) * lam D a) :=
        w658263 S.w579066 (8 * (a 0 * a 1 * a 3)) hz
      rw [show (g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) / (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2) =
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)⁻¹ * (g * g) +
          -((2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)⁻¹ * (8 * (a 0 * a 1 * a 3) * s) * g) by ring]
      refine Valuation.map_add_lt _ ?_ ?_
      · refine lt_of_le_of_lt (w779467 (S.w d) _ w101753) (hT _ ?_)
        refine lt_of_le_of_lt (w779467 S.w579066 _ w597482) ?_
        rw [hX]
        exact w989589 S.w579066 (z := 16) (by rw [w829584]; field_simp; ring) w364312 w306891
      · rw [Valuation.map_neg]
        refine lt_of_le_of_lt (w658263 (S.w d) _ w101753) (hT _ ?_)
        refine lt_of_le_of_lt (w658263 S.w579066 _ w597482) ?_
        rw [hX]
        refine w989589 S.w579066 (z := 8 * (2 * s / lam D a)) (by rw [w829584]; field_simp; ring) w364312 ?_
        rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) w376869
    rcases le_total (S.w d (D (a 0 / a 1) / (a 0 / a 1))) (S.w d (lam D a)) with hm | hm
    · rw [max_eq_right hm] at hG
      exact key (lam D a) le_rfl (by simpa only [map_mul, mul_assoc] using hG)
    · rw [max_eq_left hm] at hG
      exact key _ w549766 (by simpa only [map_mul, mul_assoc] using hG)
  have w902941 : S.w579066 (8 * (a 1 / a 3) ^ 4 * (s0 ^ 2 - s ^ 2)) < X := by
    rw [hX]
    refine w989589 S.w579066 (z := 4 * (s0 ^ 2 - s ^ 2) / lam D a ^ 2)
      (by rw [w829584]; field_simp; ring) w364312 ?_
    refine w183829 S.w579066 (y := lam D a ^ 2) ?_
    rw [show lam D a ^ 2 * (4 * (s0 ^ 2 - s ^ 2) / lam D a ^ 2) =
      2 * (s0 - s) * (2 * (s0 + s)) by field_simp; ring]
    calc S.w579066 (2 * (s0 - s) * (2 * (s0 + s))) ≤ S.w579066 (4 * lam D a) * S.w579066 (lam D a) := by
          rw [map_mul]; exact mul_le_mul' w583829 w033714
      _ < S.w579066 (lam D a ^ 2) := by
          rw [← map_mul]
          exact w989589 S.w579066 (z := 4) (by ring) (pow_ne_zero _ w605702) h4
  have w944431 : S.w579066 (v833724 D a / 2 * (1 - 1 / (a 0 / a 1) ^ 8)) < X := by
    refine lt_of_le_of_lt (w583314 S.w579066 rfl ?_) w703341
    refine le_trans (Valuation.map_sub _ _ _) (max_le (by rw [map_one]) ?_)
    rw [map_div₀, map_one, map_pow, w671926, one_pow, div_one]
  have w828013 : S.w579066 (4 * (a 1 / a 3) ^ 4 * lam D a * (s0 - s)) < X := by
    rw [hX]
    refine w989589 S.w579066 (z := 2 * (s0 - s) / lam D a) (by rw [w829584]; field_simp; ring) w364312 ?_
    refine w183829 S.w579066 (y := lam D a) ?_
    rw [mul_div_cancel₀ _ w605702]
    exact lt_of_le_of_lt w583829 w003705
  have hM : S.w d ((w163276 D (S.δ d) a - P * ((a 0 / a 1) ^ 4 - 1) -
      (w163276 D (S.δ d) a - P * ((a 0 / a 1) ^ 8 * (4 * s / lam D a) + (a 0 / a 1) ^ 4 - 1))) /
      (a 0 / a 1) ^ 8) ≤ X := by
    rw [map_div₀, map_pow, w057948, one_pow, div_one]
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ w211625.le w475631) w536837.le
  have w618899 : v132842 D a 3 1 = lam D a * (a 1 * a 3) := by rw [lam]; field_simp
  have w137697 : Q D S.δ0 a =
      (m768693 D (S.δ d) a 2 ^ 2 + a 3 * a 0 * v132842 D a 3 1 * v132842 D a 0 1) /
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2) +
      8 * (a 1 / a 3) ^ 4 * (s0 ^ 2 - s ^ 2) + v833724 D a / 2 * (1 - 1 / (a 0 / a 1) ^ 8) -
      (g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) / (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2) +
      (w163276 D (S.δ d) a - P * ((a 0 / a 1) ^ 4 - 1) -
        (w163276 D (S.δ d) a - P * ((a 0 / a 1) ^ 8 * (4 * s / lam D a) + (a 0 / a 1) ^ 4 - 1))) /
        (a 0 / a 1) ^ 8 +
      4 * (a 1 / a 3) ^ 4 * lam D a * (s0 - s) := by
    rw [Q, v599770, ← w593243, v833724, w829584, ← hg, w618899, w799076]
    field_simp
    ring
  rw [w137697]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _
    (Valuation.map_add_le _ (Valuation.map_add_le _ hE (hT _ w902941).le) (hT _ w944431).le)
    w840940.le) hM) (hT _ w828013).le

theorem w772244 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (d : S.Dir) (x y : F) (h : S.w579066 x < S.w579066 y) : S.w d x < S.w d y := by
  obtain ⟨-, h2, -, -, -⟩ := w479905 K F D S
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt_zero' h
  by_cases hx : x = 0
  · subst hx
    rw [map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)
  have hx0 : S.w579066 x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hy0 : S.w579066 y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hxd : S.w d x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have w590547 : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hl : w553964 (S.w579066 x) < w553964 (S.w579066 y) := by
    rcases (h2 _ _ hx0 hy0).1 h with h' | ⟨-, h'⟩
    · exact h'
    · rw [S.w342915, S.w342915] at h'
      exact absurd h' (lt_irrefl _)
  exact (h2 _ _ hxd w590547).2 (Or.inl (by rw [S.size, S.size]; exact hl))

theorem w602124 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (d : S.Dir) (x y : F) (h : S.w d x ≤ S.w d y) : S.w579066 x ≤ S.w579066 y :=
  not_lt.1 fun h' => not_lt.2 h (w772244 K F D S d y x h')

theorem w883162 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (d : S.Dir) (g : F) (X : Γ) (hX : X ≠ 0) (w088828 : w875373 X = 0)
    (h : S.w d g = X) : S.w579066 g = X := by
  obtain ⟨-, h2, -, -, -⟩ := w479905 K F D S
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact hX h.symm
  have hg0 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hs := S.size d g
  rw [h] at hs
  rcases lt_trichotomy (S.w579066 g) X with hlt | heq | hgt
  · exfalso
    rcases (h2 _ _ hg0 hX).1 hlt with h' | ⟨-, h'⟩
    · rw [← hs] at h'
      exact lt_irrefl _ h'
    · rw [S.w342915, w088828] at h'
      exact lt_irrefl _ h'
  · exact heq
  · exfalso
    rcases (h2 _ _ hX hg0).1 hgt with h' | ⟨-, h'⟩
    · rw [← hs] at h'
      exact lt_irrefl _ h'
    · rw [S.w342915, w088828] at h'
      exact lt_irrefl _ h'

theorem w919795 {F : Type} [Field F] (w : Valuation F Γ) (y : F) (t : Γ) (h2 : w 2 < t)
    (h : w (y ^ 2 - 1) < t ^ 2) : w (y - 1) < t := by
  by_contra H
  push_neg at H
  have h1 : w 2 < w (y - 1) := lt_of_lt_of_le h2 H
  have h3 : w (y + 1) = w (y - 1) := by
    have e : y + 1 = (y - 1) + 2 := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ h1]
  have e2 : y ^ 2 - 1 = (y - 1) * (y + 1) := by ring
  rw [e2, map_mul, h3, ← pow_two] at h
  exact not_lt.2 (pow_le_pow_left₀ zero_le' H 2) h

theorem w584804 {F : Type} [Field F] (w : Valuation F Γ) (y : F) (t : Γ) (h2 : w 2 ≤ t)
    (h : w (y ^ 2 - 1) ≤ t ^ 2) : w (y - 1) ≤ t := by
  by_contra H
  push_neg at H
  have h1 : w 2 < w (y - 1) := lt_of_le_of_lt h2 H
  have h3 : w (y + 1) = w (y - 1) := by
    have e : y + 1 = (y - 1) + 2 := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ h1]
  have e2 : y ^ 2 - 1 = (y - 1) * (y + 1) := by ring
  rw [e2, map_mul, h3, ← pow_two] at h
  exact not_lt.2 h (pow_lt_pow_left₀ H zero_le' two_ne_zero)

theorem w028868 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : ∀ i, a i ≠ 0) : 0 < e721402 w a := by
  have h0 : 0 < w (a 0) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (ha 0))
  have hA : 0 < n746359 w a :=
    lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
  exact div_pos (lt_of_lt_of_le h0 (le_max_left _ _)) hA

theorem w966548 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (L : Γ) (h2 : w 2 < 1) (w050337 : w897359 D a)
    (hem : e721402 w a < 1) (w062432 : w022940 D w δ a) (hb : o097893 w a < w 2 * e721402 w a ^ 8)
    (w217862 : v688224 D w a = L) :
    w (a 0) = w (a 1) ∧ n746359 w a = w (a 3) ∧ e721402 w a = w (a 1 / a 3) ∧ w (lam D a) = L ∧
      f670928 D w a = L * w (a 1 / a 3) ∧ o097893 w a = w (v641011 a / a 3 ^ 8) := by
  obtain ⟨w254759, w402470, w536535, hl, -⟩ := w057957 K F D w δ a h2 w050337 hem w062432 hb
  have hle : max (w (a 0)) (w (a 1)) ≤ n746359 w a :=
    max_le (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 1))
  have h23 : max (w (a 2)) (w (a 3)) = n746359 w a := by rw [w402470, w536535, max_self]
  have w890153 : v081207 w a = e721402 w a := by
    rw [v081207, e721402, h23, min_eq_left hle]
  have w128328 : e721402 w a = w (a 1 / a 3) := by
    rw [e721402, w254759, max_self, ← w536535, map_div₀]
  have w713276 : e721402 w a ≠ 0 := (w028868 w a w050337.ne).ne'
  have hep : f670928 D w a = L * e721402 w a := by
    rw [v688224, w890153] at w217862
    rw [← w217862, div_mul_cancel₀ _ w713276]
  refine ⟨w254759, w536535.symm, w128328, ?_, by rw [hep, w128328], ?_⟩
  · rw [hep] at hl
    exact mul_right_cancel₀ w713276 hl
  · rw [o097893, ← w536535, map_div₀, map_pow]

theorem w621506 {F : Type} [Field F] (w : Valuation F Γ) (X : Γ) (w829584 N u v α A E : F)
    (w364312 : w w829584 = X) (hN : w N = X) (hX : X ≠ 0) (hA : w A = 1) (w808654 : w (A ^ 8 - 1) < 1)
    (h2 : w 2 < 1) (hα : w α ≤ 1) (hE : E = N - w829584 * (A ^ 8 * v + α)) (w669738 : w E < X)
    (huv : w (u - v) < 1) :
    w (w829584 * (u ^ 2 + u) - w829584 * (α ^ 2 + α) - N ^ 2 / w829584 - N) < X := by
  have w262360 : w829584 ≠ 0 := by
    intro h
    rw [h, map_zero] at w364312
    exact hX w364312.symm
  have w671926 : A ≠ 0 := by
    intro h
    rw [h, map_zero] at hA
    exact zero_ne_one hA
  have w982313 : 0 < X := zero_lt_iff.2 hX
  have w188591 : w (N / w829584) = 1 := by rw [map_div₀, hN, w364312, div_self hX]
  have hy1 : w (N / w829584 - α) ≤ 1 := Valuation.map_sub_le _ w188591.le hα
  have w974015 : w (E / w829584) < 1 := by rw [map_div₀, w364312, div_lt_one₀ w982313]; exact w669738
  have hvy : w (v - (N / w829584 - α)) < 1 := by
    have e : v - (N / w829584 - α) = ((N / w829584 - α) * (1 - A ^ 8) - E / w829584) / A ^ 8 := by
      rw [hE]; field_simp; try ring
    rw [e, map_div₀, map_pow, hA, one_pow, div_one]
    refine Valuation.map_sub_lt _ ?_ w974015
    rw [map_mul, Valuation.map_sub_swap _ 1 (A ^ 8)]
    exact (mul_le_mul_left hy1 _).trans_lt (by rw [one_mul]; exact w808654)
  have huy : w (u - (N / w829584 - α)) < 1 := by
    have e : u - (N / w829584 - α) = (u - v) + (v - (N / w829584 - α)) := by ring
    rw [e]
    exact Valuation.map_add_lt _ huv hvy
  have hu1 : w (u + (N / w829584 - α) + 1) ≤ 1 := by
    have e : u + (N / w829584 - α) + 1 = (u - (N / w829584 - α)) + 2 * (N / w829584 - α) + 1 := by ring
    rw [e]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ huy.le ?_) (by rw [map_one])
    rw [map_mul]
    exact mul_le_one' h2.le hy1
  have e : w829584 * (u ^ 2 + u) - w829584 * (α ^ 2 + α) - N ^ 2 / w829584 - N =
      w829584 * (u - (N / w829584 - α)) * (u + (N / w829584 - α) + 1) - 2 * α * (N + w829584) := by
    field_simp; try ring
  rw [e]
  refine Valuation.map_sub_lt _ ?_ ?_
  · rw [map_mul, map_mul, w364312]
    exact (mul_le_mul_right hu1 _).trans_lt
      (by rw [mul_one]; exact mul_lt_of_lt_one_right w982313 huy)
  · rw [map_mul, map_mul]
    have w371856 : w (N + w829584) ≤ X := Valuation.map_add_le _ hN.le w364312.le
    calc w 2 * w α * w (N + w829584) ≤ w 2 * 1 * X := mul_le_mul' (mul_le_mul_right hα _) w371856
      _ < X := by rw [mul_one]; exact mul_lt_of_lt_one_left w982313 h2

theorem w233282 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (w050337 : w897359 D a) (w947021 : Flat S a X) (hst : w783729 S a L) (hem : e721402 S.w579066 a < 1)
    (w143865 : ¬ w623087 S.w579066 a) (hn : w623087 (S.w d0) a) (w831082 : v667774) (h1 : X = S.w579066 2 * e721402 S.w579066 a ^ 4 * L ^ 2) (d : S.Dir)
    (hd : w211410 D (S.w d) (S.δ d) a ≤ (S.w d 2 * (e721402 (S.w d) a * f670928 D (S.w d) a) ^ 2) ^ 2) :
    S.w d (Q D S.δ0 a) ≤ X := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, -, hnbc, w126062, w908305, w679172, -⟩ :=
    w497436 K F D S a X L d0 w050337 w947021 hst hem w143865 hn
  obtain ⟨w682118, w131353, w475099, w484180, -, w211625⟩ := hdir d
  obtain ⟨w966046, w656162, -⟩ := w947021
  obtain ⟨w941567, w828002, -⟩ := hst
  have w982313 : 0 < X := zero_lt_iff.2 w966046
  have w739633 : S.w579066 2 < 1 := S.small
  have w713276 := w050337.ne
  have ha0 := w713276 0
  have w350689 := w713276 1
  have w773225 := w713276 3
  have w376289 : (2 : F) ≠ 0 := two_ne_zero
  have w605702 : lam D a ≠ 0 := div_ne_zero (w050337.w727026 3 1 (by decide)) (mul_ne_zero w350689 w773225)
  have w156631 : v641011 a / a 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.2 w050337.off.1) (pow_ne_zero _ w773225)
  have hpos : ∀ (v : Valuation F Γ) (x : F), x ≠ 0 → 0 < v x :=
    fun v x hx => zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  have w503105 : 0 < S.w579066 2 := hpos _ _ w376289
  have h4 : ∀ v : Valuation F Γ, v 4 = v 2 * v 2 := fun v => by
    rw [← map_mul]; norm_num
  have h42 : ∀ v : Valuation F Γ, v 2 < 1 → v 4 < v 2 := fun v w573381 => by
    rw [h4]
    exact mul_lt_of_lt_one_left (hpos _ _ w376289) w573381
  have hT : ∀ x y : F, S.w579066 x < S.w579066 y → S.w d x < S.w d y := w772244 K F D S d
  have w595136 : S.w579066 (w163276 D (S.δ d) a) = X := w883162 K F D S d _ X w966046 w656162 w211625
  have w018205 : ∀ x : F, S.w579066 x < X → S.w d x < X := fun x hx => by
    rw [← w211625]; exact hT _ _ (by rwa [w595136])
  have w055743 : o097893 S.w579066 a < S.w579066 2 * e721402 S.w579066 a ^ 8 := by
    rw [hnbc]
    exact mul_lt_mul_of_pos_right (h42 _ w739633) (pow_pos (w028868 _ a w713276) 8)
  obtain ⟨w704676, w442826, w304012, w308160, w371983, w942893⟩ :=
    w966548 K F D S.w579066 S.δ0 a L w739633 w050337 hem w126062 w055743 w941567
  have hA1 : S.w579066 (a 0 / a 1) = 1 := by
    rw [map_div₀, w704676, div_self ((Valuation.ne_zero_iff _).2 w350689)]
  have hLp : 0 < L := by rw [← w308160]; exact hpos _ _ w605702
  have hbe : S.w579066 (v641011 a / a 3 ^ 8) < S.w579066 (2 * (a 1 / a 3) ^ 8) := by
    rw [← w942893, hnbc, w304012, map_mul, map_pow]
    exact mul_lt_mul_of_pos_right (h42 _ w739633)
      (pow_pos (hpos _ _ (div_ne_zero w350689 w773225)) 8)
  have w700477 : o097893 (S.w d) a < S.w d 2 * e721402 (S.w d) a ^ 8 := by
    have w860464 := hT _ _ hbe
    have h3 : 0 < S.w d (a 3 ^ 8) := hpos _ _ (pow_ne_zero _ w773225)
    have e : 2 * (a 1 / a 3) ^ 8 = 2 * a 1 ^ 8 / a 3 ^ 8 := by ring
    rw [e, map_div₀, map_div₀, div_lt_div_iff_of_pos_right h3] at w860464
    have hA : 0 < n746359 (S.w d) a ^ 8 := pow_pos (lt_of_lt_of_le (hpos _ _ ha0)
      (Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 0))) 8
    calc o097893 (S.w d) a = S.w d (v641011 a) / n746359 (S.w d) a ^ 8 := rfl
      _ < S.w d (2 * a 1 ^ 8) / n746359 (S.w d) a ^ 8 := div_lt_div_of_pos_right w860464 hA
      _ = S.w d 2 * (S.w d (a 1) / n746359 (S.w d) a) ^ 8 := by
        rw [map_mul, map_pow, div_pow, mul_div_assoc]
      _ ≤ S.w d 2 * e721402 (S.w d) a ^ 8 := mul_le_mul_right (pow_le_pow_left₀ zero_le'
          (div_le_div_of_nonneg_right (le_max_right _ _) zero_le') 8) _
  obtain ⟨-, -, w296923, w760782, w973578, w168031⟩ :=
    w966548 K F D (S.w d) (S.δ d) a L w682118 w050337 w131353 w475099 w700477 (w828002 d)
  have w904253 : ∀ v : Valuation F Γ,
      v (w829584 D a) = v 2 * v (a 1 / a 3) ^ 4 * v (lam D a) ^ 2 := fun v => by
    rw [w829584, map_mul, map_mul, map_pow, map_pow]
  have hG : ∀ c e l : Γ, c * (e * (l * e)) ^ 2 = c * e ^ 4 * l ^ 2 := fun c e l => by
    simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
  have w336712 : S.w579066 (w829584 D a) = X := by
    rw [w904253, w308160, ← w304012, h1]
  have w656390 : X ≤ S.w d (w829584 D a) := by
    have e : S.w d 2 * (e721402 (S.w d) a * f670928 D (S.w d) a) ^ 2 = S.w d (w829584 D a) := by
      rw [w904253, w760782, w973578, w296923, hG]
    rw [w484180, e] at hd
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le' hd
  have w712341 : 0 < S.w d (w829584 D a) := w982313.trans_le w656390
  have w712088 : w211410 D S.w579066 S.δ0 a ≤ (S.w579066 2 * (e721402 S.w579066 a * f670928 D S.w579066 a) ^ 2) ^ 2 := by
    have e : S.w579066 2 * (e721402 S.w579066 a * f670928 D S.w579066 a) ^ 2 = S.w579066 (w829584 D a) := by
      rw [w904253, w308160, w371983, w304012, hG]
    rw [w908305, e, w336712]
  have hnn : o153732 D S.w579066 a * f670928 D S.w579066 a ≤ S.w579066 2 * X := by
    rw [w359541, if_pos w712088] at w679172
    exact w679172
  have hp : S.w579066 (v132842 D a 0 1 / a 3 ^ 2) ≤ o153732 D S.w579066 a := by
    rw [o153732, w442826, map_div₀, map_pow]
    exact div_le_div_of_nonneg_right (le_max_left _ _) zero_le'
  have w630299 : S.w579066 (v833724 D a / 2) < X := by
    have e : v833724 D a / 2 = v132842 D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3)) * (a 1 / a 3) *
        (a 0 / a 1) ^ 7 / 2 := by
      rw [v833724]; field_simp; try ring
    have e2 : S.w579066 (v833724 D a / 2) = S.w579066 (v132842 D a 0 1 / a 3 ^ 2) *
        (S.w579066 (lam D a) * S.w579066 (a 1 / a 3)) * S.w579066 (a 1 / a 3) * S.w579066 (a 0 / a 1) ^ 7 /
        S.w579066 2 := by
      rw [e]; simp only [map_mul, map_pow, map_div₀]
    rw [e2, hA1, one_pow, mul_one, w308160, div_lt_iff₀ w503105]
    have h5 : S.w579066 (v132842 D a 0 1 / a 3 ^ 2) * (L * S.w579066 (a 1 / a 3)) ≤ S.w579066 2 * X := by
      rw [← w371983]; exact (mul_le_mul_left hp _).trans hnn
    have w911673 : S.w579066 (a 1 / a 3) < 1 := by rw [← w304012]; exact hem
    calc S.w579066 (v132842 D a 0 1 / a 3 ^ 2) * (L * S.w579066 (a 1 / a 3)) * S.w579066 (a 1 / a 3)
        ≤ S.w579066 2 * X * S.w579066 (a 1 / a 3) := mul_le_mul_left h5 _
      _ < S.w579066 2 * X := mul_lt_of_lt_one_right (mul_pos w503105 w982313) w911673
      _ = X * S.w579066 2 := mul_comm _ _
  have w808654 : S.w579066 ((a 0 / a 1) ^ 8 - 1) = S.w579066 4 := by
    have e : (a 0 / a 1) ^ 8 - 1 = v641011 a / a 3 ^ 8 / (a 1 / a 3) ^ 8 := by
      rw [v641011]; field_simp
    rw [e, map_div₀, map_pow, ← w942893, hnbc, ← w304012,
      mul_div_cancel_right₀ _ (pow_ne_zero _ (w028868 _ a w713276).ne')]
  have w848249 : S.w579066 ((a 0 / a 1) ^ 4 - 1) ≤ S.w579066 2 := by
    refine w584804 _ ((a 0 / a 1) ^ 4) (S.w579066 2) le_rfl ?_
    rw [(by ring : ((a 0 / a 1) ^ 4) ^ 2 = (a 0 / a 1) ^ 8), w808654, h4, pow_two]
  have hA2 : S.w579066 ((a 0 / a 1) ^ 2 - 1) < 1 := by
    refine w919795 _ _ 1 w739633 ?_
    rw [one_pow, (by ring : ((a 0 / a 1) ^ 2) ^ 2 = (a 0 / a 1) ^ 4)]
    exact lt_of_le_of_lt w848249 w739633
  have w106705 : S.w579066 (a 0 / a 1 - 1) < 1 :=
    w919795 _ _ 1 w739633 (by rw [one_pow]; exact hA2)
  have w057948 : S.w d (a 0 / a 1 - 1) < 1 := by
    have := hT _ _ (by rwa [map_one] : S.w579066 (a 0 / a 1 - 1) < S.w579066 1)
    rwa [map_one] at this
  have hR := (w831082 K F (S.w d) (S.δ d) w682118 (S.ap d)).2
  have w995398 := w167785 K F D (S.w d) (S.δ d) a w682118 (S.ap d) hR w050337 w057948
  set E := w163276 D (S.δ d) a - (a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
    (4 * symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) / lam D a) + (a 0 / a 1) ^ 4 - 1) with w730890
  have w076856 : S.w579066 E < X := by
    have hm : ∀ m : F, S.w579066 m < S.w579066 2 →
        S.w d E ≤ S.w d ((a 1 / a 3) ^ 4 * lam D a ^ 2) * S.w d m → S.w579066 E < X := by
      intro m hm hle
      rw [← map_mul] at hle
      have h7 := w602124 K F D S d _ _ hle
      rw [map_mul] at h7
      refine h7.trans_lt ?_
      have hq : 0 < S.w579066 ((a 1 / a 3) ^ 4 * lam D a ^ 2) :=
        hpos _ _ (mul_ne_zero (pow_ne_zero _ (div_ne_zero w350689 w773225)) (pow_ne_zero _ w605702))
      calc S.w579066 ((a 1 / a 3) ^ 4 * lam D a ^ 2) * S.w579066 m
          < S.w579066 ((a 1 / a 3) ^ 4 * lam D a ^ 2) * S.w579066 2 := mul_lt_mul_of_pos_left hm hq
        _ = X := by rw [← w336712, w904253, map_mul, map_pow, map_pow]; ac_rfl
    rcases max_choice (S.w d (2 * ((a 0 / a 1) ^ 2 - 1)))
      (max (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1))) with hc | hc <;> rw [hc] at w995398
    · exact hm _ (by rw [map_mul]; exact mul_lt_of_lt_one_right w503105 hA2) w995398
    · rcases max_choice (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1)) with hc' | hc' <;>
        rw [hc'] at w995398
      · exact hm _ (h42 _ w739633) w995398
      · exact hm _ (by rw [w808654]; exact h42 _ w739633) w995398
  have w706330 : D (a 1 / a 3) / (a 1 / a 3) = lam D a := by
    rw [Derivation.leibniz_div]
    simp only [lam, v132842, smul_eq_mul]
    field_simp
    try ring
  have hDA : D (a 0 / a 1) / (a 0 / a 1) = -(v132842 D a 0 1 / (a 0 * a 1)) := by
    rw [Derivation.leibniz_div]
    simp only [v132842, smul_eq_mul]
    field_simp
    try ring
  have w306385 := w126062
  rw [w022940, if_pos hem] at w306385
  have hpn : S.w579066 (v132842 D a 0 1 / a 3 ^ 2) <
      S.w579066 (lam D a) * S.w579066 (a 1 / a 3 * (a 1 / a 3)) := by
    have e1 : w153357 D S.w579066 a = S.w579066 (v132842 D a 0 1 / a 3 ^ 2) := by
      rw [w153357, w442826, map_div₀, map_pow]
    have e2 : e721402 S.w579066 a * f670928 D S.w579066 a = S.w579066 (lam D a) * S.w579066 (a 1 / a 3 * (a 1 / a 3)) := by
      rw [w371983, w304012, ← w308160, map_mul]; ac_rfl
    rw [← e1, ← e2]; exact w306385.1
  have w943189 : S.w579066 (D (a 0 / a 1) / (a 0 / a 1)) < L := by
    have e : D (a 0 / a 1) / (a 0 / a 1) =
        -(v132842 D a 0 1 / a 3 ^ 2 / (a 1 / a 3 * (a 1 / a 3)) / (a 0 / a 1)) := by
      rw [hDA]; field_simp; try ring
    have w183322 : 0 < S.w579066 (a 1 / a 3 * (a 1 / a 3)) :=
      hpos _ _ (mul_ne_zero (div_ne_zero w350689 w773225) (div_ne_zero w350689 w773225))
    rw [e, Valuation.map_neg, map_div₀, hA1, div_one, map_div₀, div_lt_iff₀ w183322, ← w308160]
    exact hpn
  obtain ⟨-, -, -, -, w133273⟩ := w479905 K F D S
  have hsym := w133273 d (a 0 / a 1) (a 1 / a 3) (div_ne_zero ha0 w350689) (div_ne_zero w350689 w773225)
  rw [w706330, w308160] at hsym
  have w592570 : S.w579066 (symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) -
      symbol D S.δ0 (a 0 / a 1) (a 1 / a 3)) ≤ S.w579066 2 * L :=
    hsym.trans (mul_le_mul_right (max_le w943189.le le_rfl) _)
  have huv : S.w579066 (v599770 D S.δ0 a - v599770 D (S.δ d) a) < 1 := by
    have e : v599770 D S.δ0 a - v599770 D (S.δ d) a = 2 * (symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) -
        symbol D S.δ0 (a 0 / a 1) (a 1 / a 3)) / lam D a * (-1) := by
      simp only [v599770]; ring
    rw [e]
    simp only [map_mul, map_div₀, Valuation.map_neg, map_one, mul_one]
    rw [w308160, div_lt_one₀ hLp]
    calc S.w579066 2 * S.w579066 (symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) -
          symbol D S.δ0 (a 0 / a 1) (a 1 / a 3)) ≤ S.w579066 2 * (S.w579066 2 * L) :=
          mul_le_mul_right w592570 _
      _ < L := by
        rw [← mul_assoc]
        exact mul_lt_of_lt_one_left hLp (by rw [← h4]; exact (h42 _ w739633).trans w739633)
  have hα : S.w579066 (((a 0 / a 1) ^ 4 - 1) / 2) ≤ 1 := by
    rw [map_div₀, div_le_one₀ w503105]; exact w848249
  have w032394 := w621506 S.w579066 X (w829584 D a) (w163276 D (S.δ d) a) (v599770 D S.δ0 a) (v599770 D (S.δ d) a)
    (((a 0 / a 1) ^ 4 - 1) / 2) (a 0 / a 1) E w336712 w595136 w966046 hA1
    (by rw [w808654]; exact (h42 _ w739633).trans w739633) w739633 hα
    (by rw [w730890]; simp only [w829584, v599770]; ring) w076856 huv
  have w336896 : w129178 D a = lam D a ^ 2 * (v641011 a / a 3 ^ 8) / (2 * (a 1 / a 3) ^ 4) := by
    simp only [w129178]; field_simp; try ring
  have w494919 : S.w d (w129178 D a) ≤ X := by
    have hp2 : p531163 D (S.w d) a ≤ X ^ 2 := by
      rw [← w484180, w211410]; exact le_max_of_le_left (le_max_right _ _)
    rw [p531163, w973578, w168031, w296923, ← w760782] at hp2
    rcases max_choice (S.w d (v641011 a / a 3 ^ 8)) (S.w d 4 * S.w d (a 1 / a 3) ^ 8) with hc | hc <;>
      rw [hc] at hp2
    · have e1 : (S.w d (lam D a) * S.w d (a 1 / a 3)) ^ 4 * S.w d (v641011 a / a 3 ^ 8) ^ 2 /
          (S.w d (a 1 / a 3) ^ 4 * S.w d (v641011 a / a 3 ^ 8)) = S.w d ((lam D a * (a 1 / a 3)) ^ 4 *
          (v641011 a / a 3 ^ 8) ^ 2 / ((a 1 / a 3) ^ 4 * (v641011 a / a 3 ^ 8))) := by
        simp only [map_mul, map_pow, map_div₀]
      have e2 : (lam D a * (a 1 / a 3)) ^ 4 * (v641011 a / a 3 ^ 8) ^ 2 /
          ((a 1 / a 3) ^ 4 * (v641011 a / a 3 ^ 8)) = w129178 D a * w829584 D a := by
        rw [w336896, w829584]; field_simp; try ring
      rw [e1, e2, map_mul, pow_two] at hp2
      exact le_of_mul_le_mul_right (hp2.trans (mul_le_mul_right w656390 X)) w712341
    · have e1 : (S.w d (lam D a) * S.w d (a 1 / a 3)) ^ 4 * S.w d (v641011 a / a 3 ^ 8) ^ 2 /
          (S.w d (a 1 / a 3) ^ 4 * (S.w d 4 * S.w d (a 1 / a 3) ^ 8)) = S.w d ((lam D a *
          (a 1 / a 3)) ^ 4 * (v641011 a / a 3 ^ 8) ^ 2 / ((a 1 / a 3) ^ 4 * (4 * (a 1 / a 3) ^ 8))) := by
        simp only [map_mul, map_pow, map_div₀]
      have e2 : (lam D a * (a 1 / a 3)) ^ 4 * (v641011 a / a 3 ^ 8) ^ 2 /
          ((a 1 / a 3) ^ 4 * (4 * (a 1 / a 3) ^ 8)) = w129178 D a ^ 2 := by
        rw [w336896]; field_simp; try ring
      rw [e1, e2, map_pow] at hp2
      exact le_of_pow_le_pow_left₀ two_ne_zero zero_le' hp2
  have hNN : S.w d (w163276 D (S.δ d) a ^ 2 / w829584 D a) ≤ X := by
    rw [map_div₀, map_pow, w211625, div_le_iff₀ w712341, pow_two]
    exact mul_le_mul_right w656390 X
  have hQ : Q D S.δ0 a = (w829584 D a * (v599770 D S.δ0 a ^ 2 + v599770 D S.δ0 a) -
      w829584 D a * ((((a 0 / a 1) ^ 4 - 1) / 2) ^ 2 + ((a 0 / a 1) ^ 4 - 1) / 2) -
      w163276 D (S.δ d) a ^ 2 / w829584 D a - w163276 D (S.δ d) a) + w129178 D a +
      w163276 D (S.δ d) a ^ 2 / w829584 D a + w163276 D (S.δ d) a + v833724 D a / 2 := by
    have e : w129178 D a = w829584 D a * ((((a 0 / a 1) ^ 4 - 1) / 2) ^ 2 + ((a 0 / a 1) ^ 4 - 1) / 2) := by
      simp only [w129178, w829584, v641011]; field_simp; try ring
    rw [e, Q]; ring
  rw [hQ]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ (w018205 _ w032394).le w494919) hNN) w211625.le) (w018205 _ w630299).le

theorem w056101 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (t : F)
    (ht : w t ≤ 1) (hq : w (t ^ 2 + 2 * t) < 1) : w t < 1 := by
  by_contra h
  have h1 : w t = 1 := le_antisymm ht (not_lt.1 h)
  have hlt : w (2 * t) < w (t ^ 2) := by
    rw [map_mul, map_pow, h1, one_pow, mul_one]; exact h2
  rw [Valuation.map_add_eq_of_lt_left _ hlt, map_pow, h1, one_pow] at hq
  exact lt_irrefl _ hq

theorem w140499 {F : Type} [Field F] (w : Valuation F Γ) (t : F)
    (hq : w (t ^ 2 + 2 * t) ≤ w 4) : w t ≤ w 2 := by
  by_contra h
  rw [not_le] at h
  have h0 : 0 < w t := lt_of_le_of_lt zero_le h
  have hlt : w (2 * t) < w (t ^ 2) := by
    rw [map_mul, map_pow, sq]; exact mul_lt_mul_of_pos_right h h0
  rw [Valuation.map_add_eq_of_lt_left _ hlt, map_pow,
    show (4 : F) = 2 ^ 2 by norm_num, map_pow] at hq
  exact absurd hq (not_le.2 (pow_lt_pow_left₀ h zero_le two_ne_zero))

theorem w878657 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w A = 1) (w376869 : w (A ^ 8 - 1) ≤ w 4) :
    w (A ^ 4 - 1) ≤ w 2 ∧ w (A ^ 2 - 1) < 1 ∧ w (A - 1) < 1 := by
  have h4 : w (A ^ 4 - 1) ≤ w 2 :=
    w140499 w _ (by rw [show (A ^ 4 - 1) ^ 2 + 2 * (A ^ 4 - 1) = A ^ 8 - 1 by ring]; exact w376869)
  have hle : ∀ B : F, w B = 1 → w (B - 1) ≤ 1 := fun B hB =>
    (Valuation.map_sub _ _ _).trans (by rw [hB, map_one, max_self])
  have hA2 : w (A ^ 2 - 1) < 1 := w056101 w h2 _ (hle _ (by rw [map_pow, hA, one_pow]))
    (by rw [show (A ^ 2 - 1) ^ 2 + 2 * (A ^ 2 - 1) = A ^ 4 - 1 by ring]
        exact lt_of_le_of_lt h4 h2)
  exact ⟨h4, hA2, w056101 w h2 _ (hle _ hA)
    (by rw [show (A - 1) ^ 2 + 2 * (A - 1) = A ^ 2 - 1 by ring]; exact hA2)⟩

theorem w633150 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) (hb : v641011 a ≠ 0) :
    D (v641011 a / a 3 ^ 8) / (v641011 a / a 3 ^ 8) = 8 * lam D a -
      8 * (a 0 / a 1) ^ 8 * (v132842 D a 0 1 / (a 0 * a 1)) / ((a 0 / a 1) ^ 8 - 1) := by
  have hb' : a 0 ^ 8 - a 1 ^ 8 ≠ 0 := hb
  have hA : (a 0 / a 1) ^ 8 - 1 = (a 0 ^ 8 - a 1 ^ 8) / a 1 ^ 8 := by field_simp
  rw [hA, Derivation.leibniz_div]
  simp only [v641011, lam, v132842, map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem w736529 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) :
    w129178 D a = w829584 D a * ((((a 0 / a 1) ^ 4 - 1) / 2) ^ 2 + ((a 0 / a 1) ^ 4 - 1) / 2) := by
  unfold w129178 w829584 v641011; field_simp; ring

theorem w248407 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (w050337 : w897359 D a) (w947021 : Flat S a X) (hst : w783729 S a L) (hem : e721402 S.w579066 a < 1)
    (w143865 : ¬ w623087 S.w579066 a) (hn : w623087 (S.w d0) a) (w831082 : v667774) (h1 : X = S.w579066 2 * e721402 S.w579066 a ^ 4 * L ^ 2) :
    ∃ c c' : K, S.w579066 (algebraMap K F c) = X ∧
      S.w579066 (w129178 D a * w829584 D a - algebraMap K F c' * w829584 D a + algebraMap K F c ^ 2) < X ^ 2 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, w254759, hnb, w062432, hz2, w830813, hN⟩ :=
    w497436 K F D S a X L d0 w050337 w947021 hst hem w143865 hn
  obtain ⟨-, -, w427030, w848249, w133273⟩ := w479905 K F D S
  have w966046 : X ≠ 0 := w947021.1
  have w656162 : w875373 X = 0 := w947021.2.1
  have w437185 : (0 : Γ) < X := zero_lt_iff.2 w966046
  have ha := w050337.ne
  have ha0 := ha 0
  have w350689 := ha 1
  have w773225 := ha 3
  have hw0 : ∀ {g : F}, g ≠ 0 → S.w579066 g ≠ 0 := fun hg => (Valuation.ne_zero_iff _).2 hg
  have h2 : S.w579066 2 < 1 := S.small
  have w739633 : (0 : Γ) < S.w579066 2 := zero_lt_iff.2 (hw0 two_ne_zero)
  have h4 : S.w579066 4 = S.w579066 2 * S.w579066 2 := by rw [← map_mul]; norm_num
  have h42 : S.w579066 4 < S.w579066 2 := by rw [h4]; exact mul_lt_of_lt_one_left w739633 h2
  have w405886 : S.w579066 4 < 1 := h42.trans h2
  have w376869 : S.w579066 8 ≤ 1 := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
    exact mul_le_one' h2.le w405886.le
  have w635673 : S.w579066 (a 0) ≤ n746359 S.w579066 a :=
    Finset.le_sup (f := fun i => S.w579066 (a i)) (Finset.mem_univ 0)
  have w399561 : S.w579066 (a 1) ≤ n746359 S.w579066 a :=
    Finset.le_sup (f := fun i => S.w579066 (a i)) (Finset.mem_univ 1)
  have w442826 : n746359 S.w579066 a ≠ 0 := fun h => hw0 (ha 0) (le_antisymm (h ▸ w635673) zero_le)
  have w304012 : e721402 S.w579066 a ≠ 0 := by
    unfold e721402
    exact div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hw0 (ha 0)))
      (le_max_left _ _))) w442826
  have w958878 : o097893 S.w579066 a < S.w579066 2 * e721402 S.w579066 a ^ 8 := by
    rw [hnb]; exact mul_lt_mul_of_pos_right h42 (pow_pos (zero_lt_iff.2 w304012) 8)
  obtain ⟨-, h2n, w492195, w605702, -⟩ := w057957 K F D S.w579066 S.δ0 a h2 w050337 hem w062432 w958878
  have w859066 : e721402 S.w579066 a = S.w579066 (a 1 / a 3) := by
    unfold e721402; rw [w254759, max_self, ← w492195, map_div₀]
  have w890153 : v081207 S.w579066 a = e721402 S.w579066 a := by
    unfold v081207 e721402; rw [h2n, w492195, max_self, min_eq_left (max_le w635673 w399561)]
  have w740422 : lam D a ≠ 0 :=
    div_ne_zero (w050337.w727026 3 1 (by decide)) (mul_ne_zero (ha 1) (ha 3))
  have w308160 : S.w579066 (lam D a) ≠ 0 := hw0 w740422
  have hL : L = S.w579066 (lam D a) := by
    have := hst.1; unfold v688224 at this
    rw [w890153, ← w605702, mul_div_cancel_right₀ _ w304012] at this; exact this.symm
  have w222950 : X = S.w579066 (w829584 D a) := by
    rw [h1, w859066, hL]; unfold w829584; simp only [map_mul, map_pow]
  have w646646 : S.w579066 (a 1 / a 3) ≠ 0 := hw0 (div_ne_zero (ha 1) (ha 3))
  have hM1 : S.w579066 (a 1 / a 3) < 1 := w859066 ▸ hem
  have w712088 : w359541 D S.w579066 S.δ0 a = o153732 D S.w579066 a * f670928 D S.w579066 a := by
    have hc : w211410 D S.w579066 S.δ0 a ≤ (S.w579066 2 * (e721402 S.w579066 a * f670928 D S.w579066 a) ^ 2) ^ 2 := by
      rw [hz2, ← w605702, w859066, w222950]
      apply le_of_eq
      congr 1
      rw [show w829584 D a = 2 * (a 1 / a 3 * (lam D a * (a 1 / a 3))) ^ 2 by unfold w829584; ring]
      simp only [map_mul, map_pow]
    simp only [w359541, hc, ↓reduceIte]
  have hnn : o153732 D S.w579066 a * f670928 D S.w579066 a ≤ S.w579066 2 * X := w712088 ▸ w830813
  have w178805 : S.w579066 (a 0 / a 3) = S.w579066 (a 1 / a 3) := by rw [map_div₀, map_div₀, w254759]
  have hq : S.w579066 (v132842 D a 0 1 / (a 0 * a 1)) ≤ S.w579066 (4 * (a 1 / a 3) * lam D a) := by
    have hpn : S.w579066 (v132842 D a 0 1) / n746359 S.w579066 a ^ 2 ≤ o153732 D S.w579066 a := by
      unfold o153732; exact div_le_div_of_nonneg_right (le_max_left _ _) zero_le
    have h := (mul_le_mul_of_nonneg_right hpn zero_le).trans hnn
    have e1 : S.w579066 (v132842 D a 0 1) / n746359 S.w579066 a ^ 2 * f670928 D S.w579066 a =
        S.w579066 (v132842 D a 0 1 / (a 0 * a 1)) * S.w579066 (a 1 / a 3 * ((a 1 / a 3) ^ 2 * lam D a)) := by
      have w247127 := hw0 (ha 1)
      have w850106 := hw0 (ha 3)
      rw [← w492195, ← w605702, w859066]
      simp only [map_mul, map_div₀, map_pow, w254759]
      field_simp
    have e2 : S.w579066 2 * X =
        S.w579066 (4 * (a 1 / a 3) * lam D a) * S.w579066 (a 1 / a 3 * ((a 1 / a 3) ^ 2 * lam D a)) := by
      rw [w222950, ← map_mul, ← map_mul]
      exact congrArg S.w579066 (by unfold w829584; ring)
    rw [e1, e2] at h
    exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (hw0 (mul_ne_zero
      (div_ne_zero (ha 1) (ha 3)) (mul_ne_zero (pow_ne_zero 2 (div_ne_zero (ha 1) (ha 3)))
      w740422))))).1 h
  have hA1 : S.w579066 (a 0 / a 1) = 1 := by rw [map_div₀, w254759, div_self (hw0 (ha 1))]
  have w808654 : S.w579066 ((a 0 / a 1) ^ 8 - 1) = S.w579066 4 := by
    have e : (a 0 / a 1) ^ 8 - 1 = v641011 a / a 3 ^ 8 / (a 1 / a 3) ^ 8 := by
      unfold v641011; field_simp
    have w681972 : S.w579066 (v641011 a / a 3 ^ 8) = S.w579066 4 * S.w579066 (a 1 / a 3) ^ 8 := by
      rw [← w859066, ← hnb]; unfold o097893; rw [← w492195, map_div₀, map_pow]
    rw [e, map_div₀, w681972, map_pow, mul_div_cancel_right₀ _ (pow_ne_zero 8 w646646)]
  obtain ⟨w265392, w667624, w525784⟩ := w878657 S.w579066 h2 (a 0 / a 1) hA1 w808654.le
  have w347378 : (0 : Γ) < S.w579066 4 := zero_lt_iff.2 (hw0 (by norm_num : (4 : F) ≠ 0))
  have w546108 : (0 : Γ) < S.w579066 ((a 1 / a 3) ^ 4 * lam D a ^ 2) :=
    zero_lt_iff.2 (hw0 (mul_ne_zero (pow_ne_zero 4 (div_ne_zero w350689 w773225)) (pow_ne_zero 2 w740422)))
  have w535398 : S.w579066 (w829584 D a) = X := w222950.symm
  have w337551 : S.w579066 (w829584 D a) = S.w579066 2 * S.w579066 ((a 1 / a 3) ^ 4 * lam D a ^ 2) := by
    rw [← map_mul]; exact congrArg S.w579066 (by unfold w829584; ring)
  have hE := w167785 K F D S.w579066 S.δ0 a h2 S.w121116 (w831082 K F S.w579066 S.δ0 h2 S.w121116).2 w050337 w525784
  obtain ⟨R, w726349⟩ : ∃ R : F, R = (a 1 / a 3) ^ 4 * lam D a ^ 2 *
      ((a 0 / a 1) ^ 8 * (4 * symbol D S.δ0 (a 0 / a 1) (a 1 / a 3) / lam D a) +
        (a 0 / a 1) ^ 4 - 1) := ⟨_, rfl⟩
  rw [← w726349] at hE
  have w751008 : S.w579066 (w163276 D S.δ0 a - R) < X := by
    refine hE.trans_lt ?_
    rw [w222950, w337551, mul_comm (S.w579066 2)]
    refine mul_lt_mul_of_pos_left (max_lt ?_ (max_lt h42 (w808654 ▸ h42))) w546108
    rw [map_mul]; exact mul_lt_of_lt_one_right w739633 w667624
  have w068575 : R = w829584 D a * ((a 0 / a 1) ^ 8 * v599770 D S.δ0 a + ((a 0 / a 1) ^ 4 - 1) / 2) := by
    rw [w726349]; unfold w829584 v599770; field_simp; ring
  have hbe : v641011 a ≠ 0 := fun h => w050337.off.1 (sub_eq_zero.1 h)
  have hg0 : v641011 a / a 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero 8 w773225)
  have w767044 : a 1 / a 3 ≠ 0 := div_ne_zero w350689 w773225
  have w570767 : D (a 1 / a 3) / (a 1 / a 3) = lam D a := by
    unfold lam v132842; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have hq4 : S.w579066 (v132842 D a 0 1 / (a 0 * a 1)) ≤ S.w579066 4 * S.w579066 (lam D a) := by
    refine hq.trans ?_
    rw [map_mul, map_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right zero_le hM1.le) zero_le
  have hlg : S.w579066 (D (v641011 a / a 3 ^ 8) / (v641011 a / a 3 ^ 8)) ≤ S.w579066 (lam D a) := by
    rw [w633150 D a w350689 w773225 hbe]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_of_le_one_left zero_le w376869
    · rw [map_div₀, w808654, div_le_iff₀ w347378, map_mul, map_mul, map_pow, hA1, one_pow, mul_one]
      calc S.w579066 8 * S.w579066 (v132842 D a 0 1 / (a 0 * a 1)) ≤ 1 * (S.w579066 4 * S.w579066 (lam D a)) :=
            mul_le_mul' w376869 hq4
        _ = S.w579066 (lam D a) * S.w579066 4 := by rw [one_mul, mul_comm]
  have w070265 : ∀ d, S.w d (w163276 D S.δ0 a) ≤ S.w579066 (w163276 D S.δ0 a) := by
    intro d
    obtain ⟨-, -, -, -, -, w070265⟩ := hdir d
    have e : w163276 D S.δ0 a - w163276 D (S.δ d) a = v641011 a * lam D a / (a 1 ^ 4 * a 3 ^ 4) *
        ((symbol D S.δ0 (v641011 a / a 3 ^ 8) (a 1 / a 3) -
          symbol D (S.δ d) (v641011 a / a 3 ^ 8) (a 1 / a 3)) / 2) := by
      unfold w163276; ring
    have hs : S.w579066 ((symbol D S.δ0 (v641011 a / a 3 ^ 8) (a 1 / a 3) -
        symbol D (S.δ d) (v641011 a / a 3 ^ 8) (a 1 / a 3)) / 2) ≤ S.w579066 (lam D a) := by
      rw [map_div₀, div_le_iff₀ w739633, Valuation.map_sub_swap, mul_comm]
      exact (w133273 d _ _ hg0 w767044).trans (mul_le_mul_of_nonneg_left
        (max_le hlg (le_of_eq (congrArg S.w579066 w570767))) zero_le)
    have w164545 : v641011 a * lam D a / (a 1 ^ 4 * a 3 ^ 4) * lam D a =
        ((a 0 / a 1) ^ 8 - 1) * ((a 1 / a 3) ^ 4 * lam D a ^ 2) := by
      unfold v641011; field_simp
    have hdiff : S.w579066 (w163276 D S.δ0 a - w163276 D (S.δ d) a) < X := by
      rw [e, map_mul]
      calc _ ≤ S.w579066 (v641011 a * lam D a / (a 1 ^ 4 * a 3 ^ 4)) * S.w579066 (lam D a) :=
            mul_le_mul_of_nonneg_left hs zero_le
        _ = S.w579066 4 * S.w579066 ((a 1 / a 3) ^ 4 * lam D a ^ 2) := by
            rw [← map_mul, w164545, map_mul, w808654]
        _ < S.w579066 2 * S.w579066 ((a 1 / a 3) ^ 4 * lam D a ^ 2) := mul_lt_mul_of_pos_right h42 w546108
        _ = X := by rw [w222950, w337551]
    have h' := (w427030 d _ X w656162).1 hdiff
    rw [hN, ← sub_add_cancel (w163276 D S.δ0 a) (w163276 D (S.δ d) a)]
    exact Valuation.map_add_le _ h'.le w070265.le
  have w595136 : w163276 D S.δ0 a ≠ 0 := fun h => w966046 (by rw [← hN, h, map_zero])
  obtain ⟨k, hk, w624311⟩ := w848249 _ w595136 w070265
  rw [hN] at hk w624311
  have w308868 : ∀ d, S.w d (Q D S.δ0 a) ≤ X := fun d => by
    by_cases hd : w211410 D (S.w d) (S.δ d) a ≤
        (S.w d 2 * (e721402 (S.w d) a * f670928 D (S.w d) a) ^ 2) ^ 2
    · exact w233282 K F D S a X L d0 w050337 w947021 hst hem w143865 hn w831082 h1 d hd
    · exact w142368 K F D S a X L d0 w050337 w947021 hst hem w143865 hn w831082 h1 d hd
  obtain ⟨w729349, w173639⟩ : ∃ w729349 : K, S.w579066 (Q D S.δ0 a - algebraMap K F w729349) < X := by
    rcases lt_trichotomy (S.w579066 (Q D S.δ0 a)) X with hlt | heq | hgt
    · exact ⟨0, by rwa [map_zero, sub_zero]⟩
    · have w307765 : Q D S.δ0 a ≠ 0 := fun h => w966046 (by rw [← heq, h, map_zero])
      obtain ⟨c, -, hc⟩ := w848249 _ w307765 (fun d => (w308868 d).trans heq.ge)
      exact ⟨c, hc.trans_eq heq⟩
    · exact absurd (w308868 d0) (not_le.2 ((w427030 d0 _ X w656162).2 hgt))
  refine ⟨k, k - w729349, hk, ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : F, u = ((a 0 / a 1) ^ 4 - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : F, b = v599770 D S.δ0 a := ⟨_, rfl⟩
  have hu1 : S.w579066 u ≤ 1 := by rw [hu, map_div₀, div_le_one₀ w739633]; exact w265392
  have hR : S.w579066 R ≤ X := by
    rw [show R = w163276 D S.δ0 a - (w163276 D S.δ0 a - R) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hN.le w751008.le)
  have w836084 : S.w579066 (w829584 D a * b) ≤ X := by
    have e : w829584 D a * b * (a 0 / a 1) ^ 8 = R - w829584 D a * u := by rw [w068575, hu, hb]; ring
    have h := congrArg S.w579066 e
    rw [map_mul (S.w579066) (w829584 D a * b), map_pow, hA1, one_pow, mul_one] at h
    rw [h]
    refine (Valuation.map_sub _ _ _).trans (max_le hR ?_)
    rw [map_mul, w535398]; exact mul_le_of_le_one_right zero_le hu1
  have w297935 : S.w579066 (R - w829584 D a * (b + u)) < X := by
    rw [show R - w829584 D a * (b + u) = w829584 D a * b * ((a 0 / a 1) ^ 8 - 1) by rw [w068575, hu, hb]; ring,
      map_mul, w808654]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right w836084 zero_le) (mul_lt_of_lt_one_right w437185 w405886)
  have w245841 : S.w579066 (w829584 D a * (b + u) - algebraMap K F k) < X := by
    rw [show w829584 D a * (b + u) - algebraMap K F k = (w163276 D S.δ0 a - algebraMap K F k) -
      (w163276 D S.δ0 a - R) - (R - w829584 D a * (b + u)) by ring]
    exact Valuation.map_sub_lt _ (Valuation.map_sub_lt _ w624311 w751008) w297935
  have w882330 : S.w579066 (w829584 D a * (b + u) + algebraMap K F k) ≤ X := by
    rw [show w829584 D a * (b + u) + algebraMap K F k =
      (w829584 D a * (b + u) - algebraMap K F k) + 2 * algebraMap K F k by ring]
    refine Valuation.map_add_le _ w245841.le ?_
    rw [map_mul, hk]; exact mul_le_of_le_one_left zero_le h2.le
  have w630299 : S.w579066 (v833724 D a / 2) < X := by
    have w694113 : S.w579066 (v833724 D a) ≤ S.w579066 (2 * w829584 D a) * S.w579066 (a 1 / a 3) := by
      have e : S.w579066 (v833724 D a) = S.w579066 (lam D a) * S.w579066 (v132842 D a 0 1 / (a 0 * a 1)) *
          S.w579066 ((a 1 / a 3) ^ 4) := by
        unfold v833724; rw [map_mul, map_mul, map_mul, map_pow (S.w579066) (a 0 / a 1), hA1, one_pow,
          mul_one]
      have e' : S.w579066 (2 * w829584 D a) * S.w579066 (a 1 / a 3) = S.w579066 (lam D a) *
          S.w579066 (4 * (a 1 / a 3) * lam D a) * S.w579066 ((a 1 / a 3) ^ 4) := by
        rw [← map_mul, ← map_mul, ← map_mul]
        exact congrArg S.w579066 (by unfold w829584; ring)
      rw [e, e']
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq zero_le) zero_le
    have h : S.w579066 (v833724 D a / 2) * S.w579066 2 < X * S.w579066 2 := by
      rw [← map_mul, div_mul_cancel₀ _ two_ne_zero, w222950, mul_comm, ← map_mul]
      exact lt_of_le_of_lt w694113 (mul_lt_of_lt_one_right
        (zero_lt_iff.2 (hw0 (mul_ne_zero two_ne_zero (fun h => w966046 (by rw [w222950, h, map_zero])))))
        hM1)
    exact (mul_lt_mul_iff_of_pos_right w739633).1 h
  have w494919 := w736529 D a w350689 w773225
  rw [← hu] at w494919
  have hQ : Q D S.δ0 a = w829584 D a * (b ^ 2 + b) + v833724 D a / 2 := by rw [hb]; rfl
  rw [map_sub, show w129178 D a * w829584 D a - (algebraMap K F k - algebraMap K F w729349) * w829584 D a +
      algebraMap K F k ^ 2 =
      (w829584 D a * (b + u) - algebraMap K F k) * (w829584 D a * (b + u) + algebraMap K F k) +
        2 * algebraMap K F k ^ 2 + w829584 D a * (w829584 D a * (b + u) - algebraMap K F k) -
        w829584 D a * (Q D S.δ0 a - algebraMap K F w729349) + w829584 D a * (v833724 D a / 2) -
        2 * w829584 D a * (w829584 D a * b) * u by rw [w494919, hQ]; ring]
  have w477127 : (0 : Γ) < X * X := mul_pos w437185 w437185
  rw [sq X]
  refine Valuation.map_sub_lt _ (Valuation.map_add_lt _ (Valuation.map_sub_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_) ?_) ?_
  · rw [map_mul]; exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos w245841 w882330 zero_le w437185
  · rw [map_mul, map_pow, hk, sq]; exact mul_lt_of_lt_one_left w477127 h2
  · rw [map_mul, w535398]; exact mul_lt_mul_of_pos_left w245841 w437185
  · rw [map_mul, w535398]; exact mul_lt_mul_of_pos_left w173639 w437185
  · rw [map_mul, w535398]; exact mul_lt_mul_of_pos_left w630299 w437185
  · rw [map_mul, map_mul, map_mul, w535398]
    calc S.w579066 2 * X * S.w579066 (w829584 D a * b) * S.w579066 u ≤ S.w579066 2 * X * X * 1 :=
          mul_le_mul' (mul_le_mul_of_nonneg_left w836084 zero_le) hu1
      _ < X * X := by rw [mul_one, mul_assoc]; exact mul_lt_of_lt_one_left w477127 h2

theorem w436896 (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 →
      (x < y ↔ w553964 x < w553964 y ∨ (w553964 x = w553964 y ∧ w875373 y < w875373 x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : w553964 x = w553964 y) (ho : w875373 x = w875373 y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · rcases (hlt x y hx hy).1 h with h' | h'
    · exact absurd hl (ne_of_lt h')
    · exact absurd ho (ne_of_gt h'.2)
  · exact h
  · rcases (hlt y x hy hx).1 h with h' | h'
    · exact absurd hl.symm (ne_of_lt h')
    · exact absurd ho (ne_of_lt h'.2)

theorem w899501 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D)
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ w553964 x < w553964 y ∨ (w553964 x = w553964 y ∧ w875373 y < w875373 x)))
    (d : S.Dir) (c : K) : S.w d (algebraMap K F c) = S.w579066 (algebraMap K F c) := by
  by_cases hc : c = 0
  · simp [hc]
  have w713276 : algebraMap K F c ≠ 0 := (map_ne_zero _).2 hc
  exact w436896 hlt ((Valuation.ne_zero_iff _).2 w713276) ((Valuation.ne_zero_iff _).2 w713276)
    (S.size d _) (by rw [S.const d c, S.w342915])

theorem w848925 {x y : Γ} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = y ^ n) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hxy zero_le hn))
  · exact hxy
  · exact absurd h (ne_of_gt (pow_lt_pow_left₀ hxy zero_le hn))

theorem w491290 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (h : w (x ^ 8 - 1) < 1) :
    w x = 1 := by
  have h1 : w (x ^ 8 - 1) < w 1 := by rwa [Valuation.map_one]
  have w376869 : w (x ^ 8) = 1 := by
    rw [← sub_add_cancel (x ^ 8) 1, Valuation.map_add_eq_of_lt_right _ h1, Valuation.map_one]
  have w820765 : w x ^ 8 = 1 ^ 8 := by rw [one_pow, ← Valuation.map_pow, w376869]
  exact w848925 (by norm_num) w820765

theorem w503981 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (hxy : y - x = 2)
    (hp : w x * w y = w 2 ^ 2) : w x = w 2 ∧ w y = w 2 := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · exfalso
    have hy : w y = w 2 := by rw [← hxy, Valuation.map_sub_eq_of_lt_left _ h]
    have h1 : w x * w y < w y * w y := mul_lt_mul_of_pos_right h (lt_of_le_of_lt zero_le h)
    rw [hp, hy, ← sq] at h1
    exact lt_irrefl _ h1
  · rw [← h, ← sq] at hp
    have hx := w848925 two_ne_zero hp
    exact ⟨hx, h ▸ hx⟩
  · exfalso
    have hx : w x = w 2 := by rw [← hxy, Valuation.map_sub_eq_of_lt_right _ h]
    have h1 : w y * w x < w x * w x := mul_lt_mul_of_pos_right h (lt_of_le_of_lt zero_le h)
    rw [mul_comm, hp, hx, ← sq] at h1
    exact lt_irrefl _ h1

theorem w367912 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    n746359 w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  unfold n746359
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · simp only [max_le_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem w850643 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (w050337 : w897359 D a) (hem : e721402 w a < 1) :
    max (w (a 0)) (w (a 1)) < w (a 3) ∧ w (a 2) = w (a 3) ∧ n746359 w a = w (a 3) := by
  have hnA := w367912 w a
  have hpos : 0 < n746359 w a := by
    rw [hnA]
    exact lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (w050337.ne 0)))
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have hm : max (w (a 0)) (w (a 1)) < n746359 w a := by
    have e : max (w (a 0)) (w (a 1)) = e721402 w a * n746359 w a := by
      rw [e721402, div_mul_cancel₀ _ hpos.ne']
    rw [e]
    exact mul_lt_of_lt_one_left hpos hem
  have h23 : n746359 w a = max (w (a 2)) (w (a 3)) := by
    rcases le_total (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h
    · rw [hnA, max_eq_right h]
    · rw [hnA, max_eq_left h] at hm
      exact absurd hm (lt_irrefl _)
  rw [h23] at hm
  have hbe : w (a 2 ^ 8 - a 3 ^ 8) < max (w (a 2)) (w (a 3)) ^ 8 := by
    have e : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination (-1 : F) * w050337.eq
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_) <;> rw [Valuation.map_pow] <;>
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (by simp) hm) zero_le (by norm_num)
  rcases lt_trichotomy (w (a 2)) (w (a 3)) with h | h | h
  · exfalso
    have w376869 : w (a 2 ^ 8) < w (a 3 ^ 8) := by
      rw [Valuation.map_pow, Valuation.map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ w376869, Valuation.map_pow, max_eq_right h.le] at hbe
    exact lt_irrefl _ hbe
  · refine ⟨?_, h, ?_⟩
    · rw [h, max_self] at hm
      exact hm
    · rw [h23, h, max_self]
  · exfalso
    have w376869 : w (a 3 ^ 8) < w (a 2 ^ 8) := by
      rw [Valuation.map_pow, Valuation.map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ w376869, Valuation.map_pow, max_eq_left h.le] at hbe
    exact lt_irrefl _ hbe

theorem w544525 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (X : Γ) (hX : X ≠ 0) (w375411 : w875373 X = 0) (y M : F) (c : K)
    (hc : S.w579066 (algebraMap K F c) = X) (hy : S.w579066 y = X)
    (hs : ∀ d, S.w d (y * y + y * M + algebraMap K F c ^ 2) < X * X)
    (hp : ∃ d, X < S.w d M) : ∃ d, X < S.w d M ∧ X < S.w d y := by
  obtain ⟨-, hlt, hdir, hres, -⟩ := w479905 K F D S
  have w966046 : 0 < X := zero_lt_iff.2 hX
  have hcd : ∀ d, S.w d (algebraMap K F c ^ 2) = X * X := fun d => by
    rw [Valuation.map_pow, w899501 S hlt, hc, sq]
  by_contra hno
  push Not at hno
  have hle : ∀ d, S.w d y ≤ X := by
    intro d
    by_cases hpd : X < S.w d M
    · exact hno d hpd
    push Not at hpd
    by_contra hgt
    push Not at hgt
    have w315725 : X * X < S.w d (y * y) := by
      rw [Valuation.map_mul]
      exact lt_trans (mul_lt_mul_of_pos_right hgt w966046) (mul_lt_mul_of_pos_left hgt (w966046.trans hgt))
    have w167360 : S.w d (y * M) < S.w d (y * y) := by
      rw [Valuation.map_mul, Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpd zero_le)
        (mul_lt_mul_of_pos_left hgt (w966046.trans hgt))
    have h1 : S.w d (y * y + y * M) = S.w d (y * y) := Valuation.map_add_eq_of_lt_left _ w167360
    have w009678 : S.w d (algebraMap K F c ^ 2) < S.w d (y * y + y * M) := by
      rw [hcd, h1]
      exact w315725
    have h2 : S.w d (y * y + y * M + algebraMap K F c ^ 2) = S.w d (y * y) := by
      rw [Valuation.map_add_eq_of_lt_left _ w009678, h1]
    exact absurd (hs d) (not_lt.2 (by rw [h2]; exact w315725.le))
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hy
    exact hX hy.symm
  obtain ⟨k, hk, hyk⟩ := hres y hy0 (fun d => by rw [hy]; exact hle d)
  have w590547 : ∀ d, S.w d y = X := by
    intro d
    have h1 : S.w d (y - algebraMap K F k) < X := (hdir d _ X w375411).1 (by rw [← hy]; exact hyk)
    have h2 : S.w d (algebraMap K F k) = X := by rw [w899501 S hlt, hk, hy]
    have h3 : S.w d (y - algebraMap K F k) < S.w d (algebraMap K F k) := by
      rw [h2]
      exact h1
    rw [← sub_add_cancel y (algebraMap K F k), Valuation.map_add_eq_of_lt_right _ h3, h2]
  obtain ⟨d, hd⟩ := hp
  have w167360 : X * X < S.w d (y * M) := by
    rw [Valuation.map_mul, w590547 d]
    exact mul_lt_mul_of_pos_left hd w966046
  have w315725 : S.w d (y * y + algebraMap K F c ^ 2) ≤ X * X := by
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_of_eq ?_) (hcd d).le)
    rw [Valuation.map_mul, w590547 d]
  have w446516 : S.w d (y * y + y * M + algebraMap K F c ^ 2) = S.w d (y * M) := by
    have e : y * y + y * M + algebraMap K F c ^ 2 = y * M + (y * y + algebraMap K F c ^ 2) := by
      ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt w315725 w167360)]
  exact absurd (hs d) (not_lt.2 (by rw [w446516]; exact w167360.le))

theorem w979753 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (w050337 : w897359 D a) (w947021 : Flat S a X) (hst : w783729 S a L) (hem : e721402 S.w579066 a < 1)
    (w143865 : ¬ w623087 S.w579066 a) (hn : w623087 (S.w d0) a) (h1 : X = S.w579066 2 * e721402 S.w579066 a ^ 4 * L ^ 2)
    (hc : ∃ c c' : K, S.w579066 (algebraMap K F c) = X ∧
      S.w579066 (w129178 D a * w829584 D a - algebraMap K F c' * w829584 D a + algebraMap K F c ^ 2) < X ^ 2) :
    (∃ d, w430492 S a d ∧ S.w d (w129178 D a) = X) ∨
      (∃ d d', d ≠ d' ∧ w430492 S a d ∧ w430492 S a d') ∧ ∀ d, w875373 (o097893 (S.w d) a) = 0 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hmul, hlt, hdir, hres, -⟩ := w479905 K F D S
  obtain ⟨w259668, w254759, w942893, w486708, -⟩ := w497436 K F D S a X L d0 w050337 w947021 hst hem w143865 hn
  have hX : X ≠ 0 := w947021.1
  have w375411 : w875373 X = 0 := w947021.2.1
  have w966046 : 0 < X := zero_lt_iff.2 hX
  have w713276 : ∀ i, a i ≠ 0 := w050337.ne
  have w350689 : a 1 ≠ 0 := w713276 1
  have w773225 : a 3 ≠ 0 := w713276 3
  have w573381 : ∀ (w : Valuation F Γ) (g : F), g ≠ 0 → w g ≠ 0 :=
    fun w g hg => (Valuation.ne_zero_iff w).2 hg
  have hE : a 1 / a 3 ≠ 0 := div_ne_zero w350689 w773225
  have w701250 : ∀ w : Valuation F Γ, w (a 1 / a 3) ≠ 0 := fun w => w573381 w _ hE
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have w739633 : S.w579066 2 ≠ 0 := w573381 _ _ two_ne_zero
  have hcon : ∀ d (c : K), S.w d (algebraMap K F c) = S.w579066 (algebraMap K F c) :=
    w899501 S hlt
  have w009678 : ∀ d, S.w d 2 = S.w579066 2 := fun d => by
    have h := hcon d 2
    rwa [map_ofNat] at h
  have w148024 : ∀ d, S.w d 4 = S.w579066 4 := fun d => by
    have h := hcon d 4
    rwa [map_ofNat] at h
  have h4 : S.w579066 4 = S.w579066 2 ^ 2 := by rw [← Valuation.map_pow]; norm_num
  have w405886 : S.w579066 4 < 1 := by rw [h4]; exact pow_lt_one₀ zero_le h2 two_ne_zero
  have w560937 : S.w579066 4 ≠ 0 := w573381 _ _ (by norm_num)
  obtain ⟨A, hA⟩ : ∃ A : F, A = a 0 / a 1 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : F, G = A ^ 8 - 1 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : F, P = (A ^ 4 - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : F, Q = (A ^ 4 + 1) / 2 := ⟨_, rfl⟩
  have hbe : v641011 a = a 1 ^ 8 * G := by
    rw [hG, hA, v641011]
    field_simp
    try ring
  have hQP : Q = P + 1 := by rw [hQ, hP]; ring
  have hPQ : P * Q = G / 4 := by rw [hP, hQ, hG]; ring
  have w494919 : w129178 D a = w829584 D a * (G / 4) := by
    rw [w129178, w829584, hbe]
    field_simp
    try ring
  have w260054 : w129178 D a * w829584 D a = (a 1 / a 3) ^ 8 * G * lam D a ^ 4 := by
    rw [w494919, w829584]; ring
  have w259177 : w129178 D a * w829584 D a = P * w829584 D a * (Q * w829584 D a) := by
    rw [w494919, ← hPQ]; ring
  have w107972 : ∀ w : Valuation F Γ, e721402 w a < 1 → w (a 0) = w (a 1) →
      e721402 w a = w (a 1 / a 3) ∧ v081207 w a = w (a 1 / a 3) ∧
        o097893 w a = w (a 1 / a 3) ^ 8 * w G ∧ w (a 2) = w (a 3) := by
    intro w hw hw01
    obtain ⟨hm, h23, hnA⟩ := w850643 D w a w050337 hw
    refine ⟨?_, ?_, ?_, h23⟩
    · rw [e721402, hnA, hw01, max_self, Valuation.map_div]
    · rw [v081207, hnA, h23, max_self, min_eq_left hm.le, hw01, max_self, Valuation.map_div]
    · rw [o097893, hnA, hbe, Valuation.map_mul, Valuation.map_pow, Valuation.map_div, div_pow,
        mul_div_right_comm]
  have hw0 := w107972 S.w579066 hem w254759
  have w304012 : e721402 S.w579066 a ≠ 0 := by rw [hw0.1]; exact w701250 _
  have w736210 : S.w579066 G = S.w579066 4 := by
    have h := w942893
    rw [hw0.2.2.1, hw0.1] at h
    exact mul_left_cancel₀ (pow_ne_zero 8 (w701250 _)) (h.trans (mul_comm _ _))
  have hD := w057957 K F D S.w579066 S.δ0 a h2 w050337 hem w486708 (by
    rw [w942893, h4, sq, mul_assoc]
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 (mul_ne_zero w739633 (pow_ne_zero 8 w304012))) h2)
  have w740422 : S.w579066 (lam D a) = L := by
    have hs := hst.1
    rw [v688224, hw0.2.1, ← hw0.1, ← hD.2.2.2.1, mul_div_cancel_right₀ _ w304012] at hs
    exact hs
  have w336712 : S.w579066 (w829584 D a) = X := by
    rw [h1, w829584, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, w740422,
      ← hw0.1]
  have w247485 : w829584 D a ≠ 0 := fun h => hX (by rw [← w336712, h, Valuation.map_zero])
  have w262360 : L ≠ 0 := by
    rintro rfl
    apply hX
    rw [h1]
    simp
  have w229360 : ∀ d, S.w d (a 0) = S.w d (a 1) := by
    intro d
    have w417284 : S.w579066 G < 1 := by rw [w736210]; exact w405886
    have w779249 : S.w d (A ^ 8 - 1) < 1 := by
      rw [← hG]
      exact (hdir d G 1 (by simpa using S.w342915 1)).1 w417284
    have w057948 := w491290 (S.w d) A w779249
    rw [hA, Valuation.map_div, div_eq_one_iff_eq (w573381 _ _ w350689)] at w057948
    exact w057948
  have w721472 : ∀ d, e721402 (S.w d) a = S.w d (a 1 / a 3) ∧ v081207 (S.w d) a = S.w d (a 1 / a 3) ∧
      o097893 (S.w d) a = S.w d (a 1 / a 3) ^ 8 * S.w d G ∧ S.w d (a 2) = S.w d (a 3) :=
    fun d => w107972 (S.w d) (w259668 d).2.1 (w229360 d)
  have w078005 : ∀ d, S.w d (lam D a) = L := by
    intro d
    obtain ⟨κ, hκ⟩ := hst.2.2 w254759 hw0.2.2.2
    have w308160 : S.w579066 (lam D a) = S.w579066 (algebraMap K F κ) := by
      rw [← sub_add_cancel (lam D a) (algebraMap K F κ), Valuation.map_add_eq_of_lt_right _ hκ]
    have w110546 : S.w d (lam D a - algebraMap K F κ) < S.w d (algebraMap K F κ) := by
      rw [hcon]
      exact (hdir d _ _ (S.w342915 _)).1 hκ
    rw [← sub_add_cancel (lam D a) (algebraMap K F κ), Valuation.map_add_eq_of_lt_right _ w110546,
      hcon, ← w308160, w740422]
  have w656390 : ∀ d, S.w d (w829584 D a) = S.w579066 2 * S.w d (a 1 / a 3) ^ 4 * L ^ 2 := by
    intro d
    rw [w829584, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, w009678,
      w078005]
  have w858134 : X = S.w579066 2 * S.w579066 (a 1 / a 3) ^ 4 * L ^ 2 := by
    rw [← w336712, w829584, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      w740422]
  have w772245 : ∀ d, X < S.w d (w829584 D a) → S.w579066 (a 1 / a 3) < S.w d (a 1 / a 3) := by
    intro d hd
    by_contra hle
    push Not at hle
    have h' : S.w d (w829584 D a) ≤ X := by
      rw [w656390, w858134]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ zero_le hle 4) zero_le) zero_le
    exact absurd hd (not_lt.2 h')
  have w475928 : ∀ d, X < S.w d (w829584 D a) → w875373 (e721402 (S.w d) a) < 0 := by
    intro d hd
    have h := w772245 d hd
    rw [(w721472 d).1]
    rcases (hlt _ _ (w701250 _) (w701250 _)).1 h with h' | h'
    · rw [S.size] at h'
      exact absurd h' (lt_irrefl _)
    · rw [S.w342915] at h'
      exact h'.2
  obtain ⟨c, c', w562137, w621878⟩ := hc
  obtain ⟨w915899, w177481⟩ : ∃ w915899 : F, w915899 = w129178 D a * w829584 D a - algebraMap K F c' * w829584 D a +
      algebraMap K F c ^ 2 := ⟨_, rfl⟩
  rw [← w177481] at w621878
  have w227013 : w875373 (X ^ 2) = 0 := by simp [sq, (hmul X X hX hX).2, w375411]
  have w742565 : ∀ d, S.w d w915899 < X ^ 2 := fun d => (hdir d w915899 _ w227013).1 w621878
  have hcd : ∀ d, S.w d (algebraMap K F c ^ 2) = X ^ 2 := fun d => by
    rw [Valuation.map_pow, hcon, w562137]
  have w120882 : S.w579066 (algebraMap K F c ^ 2) = X ^ 2 := by rw [Valuation.map_pow, w562137]
  have w600958 : S.w579066 (w129178 D a * w829584 D a) = X ^ 2 := by
    rw [w494919, Valuation.map_mul, Valuation.map_mul, Valuation.map_div, w736210, div_self w560937,
      mul_one, w336712, sq]
  have w748760 : S.w579066 (algebraMap K F c') ≤ X := by
    by_contra hgt
    push Not at hgt
    have e1 : algebraMap K F c' * w829584 D a = w129178 D a * w829584 D a + algebraMap K F c ^ 2 - w915899 := by
      rw [w177481]; ring
    have e2 : X ^ 2 < S.w579066 (algebraMap K F c' * w829584 D a) := by
      rw [Valuation.map_mul, w336712, sq]
      exact mul_lt_mul_of_pos_right hgt w966046
    have w694113 : S.w579066 (w129178 D a * w829584 D a + algebraMap K F c ^ 2 - w915899) ≤ X ^ 2 :=
      le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
        (max_le w600958.le w120882.le)) w621878.le)
    rw [e1] at e2
    exact absurd e2 (not_lt.2 w694113)
  have w937357 : ∃ d, X < S.w d (w829584 D a) := by
    by_contra hno
    push Not at hno
    obtain ⟨ℓ, hℓ, w978920⟩ := hres (w829584 D a) w247485 (fun d => by rw [w336712]; exact hno d)
    rw [w336712] at hℓ w978920
    have w098522 : S.w d0 (a 1 / a 3) ^ 8 * S.w d0 G < S.w579066 4 * S.w d0 (a 1 / a 3) ^ 8 := by
      have h := hn
      unfold w623087 at h
      rwa [(w721472 d0).2.2.1, (w721472 d0).2.1, w148024] at h
    have w042445 : S.w d0 (G / 4) < 1 := by
      rw [Valuation.map_div, w148024]
      by_contra w112245
      push Not at w112245
      rw [le_div_iff₀ (zero_lt_iff.2 w560937), one_mul] at w112245
      exact absurd w098522 (not_lt.2 ((mul_comm _ _).trans_le
        (mul_le_mul_of_nonneg_left w112245 zero_le)))
    have w860464 : S.w d0 (w129178 D a * w829584 D a) < X ^ 2 := by
      rw [w494919, Valuation.map_mul, Valuation.map_mul, sq]
      calc S.w d0 (w829584 D a) * S.w d0 (G / 4) * S.w d0 (w829584 D a)
          ≤ X * S.w d0 (G / 4) * X := mul_le_mul' (mul_le_mul' (hno d0) le_rfl) (hno d0)
        _ < X * 1 * X := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left w042445 w966046) w966046
        _ = X * X := by rw [mul_one]
    have hT : S.w d0 (algebraMap K F c' * w829584 D a - algebraMap K F c ^ 2) < X ^ 2 := by
      have e : algebraMap K F c' * w829584 D a - algebraMap K F c ^ 2 = w129178 D a * w829584 D a - w915899 := by
        rw [w177481]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt w860464 (w742565 d0))
    have w831488 : S.w d0 (algebraMap K F c' * (w829584 D a - algebraMap K F ℓ)) < X ^ 2 := by
      rw [Valuation.map_mul, hcon, sq]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right w748760 zero_le)
        (mul_lt_mul_of_pos_left ((hdir d0 _ X w375411).1 w978920) w966046)
    have hm : S.w579066 (algebraMap K F (c' * ℓ - c ^ 2)) < X ^ 2 := by
      rw [← hcon d0]
      have e : algebraMap K F (c' * ℓ - c ^ 2) = (algebraMap K F c' * w829584 D a -
          algebraMap K F c ^ 2) - algebraMap K F c' * (w829584 D a - algebraMap K F ℓ) := by
        simp only [map_sub, map_mul, map_pow]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hT w831488)
    have w125182 : S.w579066 (algebraMap K F c' * (w829584 D a - algebraMap K F ℓ)) < X ^ 2 := by
      rw [Valuation.map_mul, sq]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right w748760 zero_le)
        (mul_lt_mul_of_pos_left w978920 w966046)
    have w362383 : S.w579066 (w129178 D a * w829584 D a) < X ^ 2 := by
      have e : w129178 D a * w829584 D a = algebraMap K F c' * (w829584 D a - algebraMap K F ℓ) +
          algebraMap K F (c' * ℓ - c ^ 2) + w915899 := by
        rw [w177481]; simp only [map_sub, map_mul, map_pow]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt w125182 hm)) w621878)
    rw [w600958] at w362383
    exact lt_irrefl _ w362383
  rcases eq_or_lt_of_le w748760 with hA' | hB'
  · left
    obtain ⟨d, hd⟩ := w937357
    have w873122 : S.w d (algebraMap K F c' * w829584 D a) = X * S.w d (w829584 D a) := by
      rw [Valuation.map_mul, hcon, hA']
    have w242314 : S.w d (algebraMap K F c ^ 2) < S.w d (algebraMap K F c' * w829584 D a) := by
      rw [hcd, w873122, sq]
      exact mul_lt_mul_of_pos_left hd w966046
    have w501449 : S.w d w915899 < S.w d (algebraMap K F c' * w829584 D a - algebraMap K F c ^ 2) := by
      rw [Valuation.map_sub_eq_of_lt_left _ w242314, w873122]
      exact lt_trans (w742565 d) (by rw [sq]; exact mul_lt_mul_of_pos_left hd w966046)
    have w308869 : S.w d (w129178 D a * w829584 D a) = X * S.w d (w829584 D a) := by
      have e : w129178 D a * w829584 D a = w915899 + (algebraMap K F c' * w829584 D a - algebraMap K F c ^ 2) := by
        rw [w177481]; ring
      rw [e, Valuation.map_add_eq_of_lt_right _ w501449, Valuation.map_sub_eq_of_lt_left _ w242314,
        w873122]
    have w785756 : S.w d (w829584 D a) ≠ 0 := ne_of_gt (w966046.trans hd)
    have w394561 : S.w d (w129178 D a) = X := by
      rw [Valuation.map_mul] at w308869
      exact mul_right_cancel₀ w785756 w308869
    refine ⟨d, ⟨?_, w475928 d hd⟩, w394561⟩
    unfold w623087
    rw [(w721472 d).2.2.1, (w721472 d).2.1, w148024]
    have hq : S.w d (G / 4) < 1 := by
      by_contra w112245
      push Not at w112245
      have h' := le_mul_of_one_le_right (zero_le : (0 : Γ) ≤ S.w d (w829584 D a)) w112245
      rw [← Valuation.map_mul, ← w494919, w394561] at h'
      exact absurd hd (not_lt.2 h')
    have w779249 : S.w d G < S.w579066 4 := by
      rw [← div_mul_cancel₀ G (show (4 : F) ≠ 0 by norm_num), Valuation.map_mul, w148024]
      exact mul_lt_of_lt_one_left (zero_lt_iff.2 w560937) hq
    rw [mul_comm (S.w579066 4)]
    exact mul_lt_mul_of_pos_left w779249 (zero_lt_iff.2 (pow_ne_zero 8 (w701250 _)))
  · right
    have w740289 : ∀ d, S.w d (algebraMap K F c' * w829584 D a) < X ^ 2 := by
      intro d
      by_cases hc0 : c' = 0
      · rw [hc0, map_zero, zero_mul, Valuation.map_zero]
        exact zero_lt_iff.2 (pow_ne_zero 2 hX)
      have hne' : S.w579066 (algebraMap K F c') ≠ 0 := w573381 _ _ ((map_ne_zero _).2 hc0)
      have w452776 : S.w d (w829584 D a) ≠ 0 := w573381 _ _ w247485
      have hlg : w553964 (S.w579066 (algebraMap K F c')) < w553964 X := by
        rcases (hlt _ _ hne' hX).1 hB' with h | h
        · exact h
        · rw [S.w342915, w375411] at h
          exact absurd h.2 (lt_irrefl _)
      rw [Valuation.map_mul, hcon, sq]
      refine (hlt _ _ (mul_ne_zero hne' w452776) (mul_ne_zero hX hX)).2 (Or.inl ?_)
      rw [(hmul _ _ hne' w452776).1, (hmul _ _ hX hX).1, S.size, w336712]
      linarith
    have hsB : ∀ d, S.w d (w129178 D a * w829584 D a + algebraMap K F c ^ 2) < X * X := by
      intro d
      have e : w129178 D a * w829584 D a + algebraMap K F c ^ 2 = w915899 + algebraMap K F c' * w829584 D a := by
        rw [w177481]; ring
      rw [e, ← sq]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (w742565 d) (w740289 d))
    have w165578 : ∀ d, S.w d (w129178 D a * w829584 D a) = X ^ 2 := by
      intro d
      have hs := hsB d
      rw [← sq] at hs
      rcases lt_trichotomy (S.w d (w129178 D a * w829584 D a)) (X ^ 2) with h | h | h
      · have h' : S.w d (w129178 D a * w829584 D a) < S.w d (algebraMap K F c ^ 2) := by
          rw [hcd]; exact h
        rw [Valuation.map_add_eq_of_lt_right _ h', hcd] at hs
        exact absurd hs (lt_irrefl _)
      · exact h
      · have h' : S.w d (algebraMap K F c ^ 2) < S.w d (w129178 D a * w829584 D a) := by
          rw [hcd]; exact h
        rw [Valuation.map_add_eq_of_lt_left _ h'] at hs
        exact absurd (hs.trans h) (lt_irrefl _)
    have w447074 : ∀ d, S.w d ((a 1 / a 3) ^ 8 * G) = S.w579066 ((a 1 / a 3) ^ 8 * G) := by
      intro d
      have e1 : S.w d (w129178 D a * w829584 D a) = S.w d ((a 1 / a 3) ^ 8 * G) * L ^ 4 := by
        rw [w260054, Valuation.map_mul _ ((a 1 / a 3) ^ 8 * G), Valuation.map_pow, w078005]
      have e0 : S.w579066 (w129178 D a * w829584 D a) = S.w579066 ((a 1 / a 3) ^ 8 * G) * L ^ 4 := by
        rw [w260054, Valuation.map_mul _ ((a 1 / a 3) ^ 8 * G), Valuation.map_pow, w740422]
      exact mul_right_cancel₀ (pow_ne_zero 4 w262360) (by rw [← e1, ← e0, w165578 d, w600958])
    have w168031 : ∀ d, o097893 (S.w d) a = S.w579066 ((a 1 / a 3) ^ 8 * G) := by
      intro d
      rw [(w721472 d).2.2.1, ← Valuation.map_pow (S.w d), ← Valuation.map_mul (S.w d), w447074]
    have w733388 : ∀ d, X < S.w d (w829584 D a) → w430492 S a d := by
      intro d hd
      refine ⟨?_, w475928 d hd⟩
      unfold w623087
      rw [w168031, Valuation.map_mul S.w579066, Valuation.map_pow S.w579066, w736210, (w721472 d).2.1, w148024,
        mul_comm (S.w579066 4)]
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (w772245 d hd) zero_le (by norm_num))
        (zero_lt_iff.2 w560937)
    have w508568 : S.w579066 P = 1 ∧ S.w579066 Q = 1 := by
      have hh := w503981 S.w579066 (A ^ 4 - 1) (A ^ 4 + 1) (by ring) (by
        rw [← Valuation.map_mul, ← h4, ← w736210, hG]
        congr 1
        ring)
      refine ⟨?_, ?_⟩
      · rw [hP, Valuation.map_div, hh.1, div_self w739633]
      · rw [hQ, Valuation.map_div, hh.2, div_self w739633]
    have w883883 : ∀ d, S.w d (P * w829584 D a * (P * w829584 D a) + P * w829584 D a * w829584 D a +
        algebraMap K F c ^ 2) < X * X := by
      intro d
      have e : P * w829584 D a * (P * w829584 D a) + P * w829584 D a * w829584 D a + algebraMap K F c ^ 2 =
          w129178 D a * w829584 D a + algebraMap K F c ^ 2 := by
        rw [w494919, ← hPQ, hQP]; ring
      rw [e]
      exact hsB d
    have w879846 : ∀ d, S.w d (Q * w829584 D a * (Q * w829584 D a) + Q * w829584 D a * -w829584 D a +
        algebraMap K F c ^ 2) < X * X := by
      intro d
      have e : Q * w829584 D a * (Q * w829584 D a) + Q * w829584 D a * -w829584 D a + algebraMap K F c ^ 2 =
          w129178 D a * w829584 D a + algebraMap K F c ^ 2 := by
        rw [w494919, ← hPQ, hQP]; ring
      rw [e]
      exact hsB d
    obtain ⟨d1, w949632, w018454⟩ := w544525 S X hX w375411 (P * w829584 D a) (w829584 D a) c w562137
      (by rw [Valuation.map_mul, w508568.1, one_mul, w336712]) w883883 w937357
    obtain ⟨d2, w530478, w563872⟩ := w544525 S X hX w375411 (Q * w829584 D a) (-w829584 D a) c w562137
      (by rw [Valuation.map_mul, w508568.2, one_mul, w336712]) w879846
      (by
        obtain ⟨d, hd⟩ := w937357
        exact ⟨d, by rw [Valuation.map_neg]; exact hd⟩)
    rw [Valuation.map_neg] at w530478
    refine ⟨⟨d1, d2, ?_, w733388 d1 w949632, w733388 d2 w530478⟩, fun d => by rw [w168031]; exact S.w342915 _⟩
    intro h
    subst h
    have h' : X * X < S.w d1 (w129178 D a * w829584 D a) := by
      rw [w259177, Valuation.map_mul]
      exact lt_trans (mul_lt_mul_of_pos_right w018454 w966046)
        (mul_lt_mul_of_pos_left w563872 (w966046.trans w018454))
    rw [w165578 d1, sq] at h'
    exact lt_irrefl _ h'

end w756910

theorem w535863 : v930451 w661615 := by
  intro w831082 _ _ K F _ _ _ _ _ D S a z X _ w050337 L d0 w947021 hst hem w143865 hn
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, -⟩ := w756910.w497436 K F D S a X L d0 w050337 w947021 hst hem w143865 hn
  obtain ⟨h2, w128328, w062432, hz2, w830813, -⟩ := hdir d0
  have hR := (w831082 K F (S.w d0) (S.δ d0) h2 (S.ap d0)).2
  have hb : w211410 D (S.w d0) (S.δ d0) a ≤
      (S.w d0 2 * (e721402 (S.w d0) a * f670928 D (S.w d0) a) ^ 2) ^ 2 := by
    by_contra w845670
    have w595813 : w130820 D (S.w d0) (S.δ d0) a ≤ S.w d0 2 * X := by
      simpa only [w359541, w845670, ↓reduceIte] using w830813
    obtain ⟨hlt, w125360⟩ := w756910.w671620 K F D (S.w d0) (S.δ d0) a X h2 w050337 w128328 w062432 hn w947021.1
      hz2 w845670 w595813
    exact (ne_of_lt hlt) (w756910.w154729 K F D (S.w d0) (S.δ d0) a X h2 (S.ap d0) hR w050337 w128328 w062432 hn
      hz2 w845670 w125360)
  have h1 := w756910.w543465 K F D S a X L d0 w050337 w947021 hst hem w143865 hn hb
  exact ⟨h1, w756910.w979753 K F D S a X L d0 w050337 w947021 hst hem w143865 hn h1
    (w756910.w248407 K F D S a X L d0 w050337 w947021 hst hem w143865 hn w831082 h1)⟩

end w439130.w376741
