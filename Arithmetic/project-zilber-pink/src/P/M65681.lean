import P.M66661
set_option autoImplicit false

noncomputable section
namespace w810138.w994896
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J₀ J' : Matrix ι ι ℝ} {Θ w223361 : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}
  {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ}

abbrev w662666 (ι ρ : Type) := ι ⊕ (ρ ⊕ ρ)
abbrev w654583 (ι ρ R : Type) := Matrix (w662666 ι ρ) (w662666 ι ρ) R
def w306342 {R : Type} [CommRing R] (ρ : Type) [DecidableEq ρ] (Ω : Matrix ι ι R) : w654583 ι ρ R :=
  fromBlocks Ω 0 0 (fromBlocks 0 (-1) 1 0)
def w101995 {R : Type} [CommRing R] (a : Matrix ι ι R) (b : Matrix ι ρ R) (q : Matrix ρ ι R) (k : R) (c : Matrix ρ ρ R) :
    w654583 ι ρ R := fromBlocks a (fromCols 0 b) (fromRows q 0) (fromBlocks (k • 1) c 0 1)
abbrev v230723 {ι ρ R : Type} (x : ι → R) (t n : ρ → R) : w662666 ι ρ → R := Sum.elim x (Sum.elim t n)
def w744042 (Ω : Matrix ι ι ℤ) (Θ : (ι → ℂ) → ℂ) (v : Matrix ι ρ ℂ) (s : Matrix ρ ρ ℂ) (y : w662666 ι ρ → ℂ) : ℂ :=
  L Ω (y ∘ .inl) Θ (v *ᵥ (-(y ∘ .inr ∘ .inr))) *
    ex ((-(y ∘ .inr ∘ .inr)) ⬝ᵥ (s *ᵥ (-(y ∘ .inr ∘ .inr)) + y ∘ .inr ∘ .inl) / 2)
omit [DecidableEq ρ] in
theorem w163024 (x : ι → ℂ) (t m : ρ → ℂ) :
    w744042 Ω Θ v s (v230723 x t (-m)) = L Ω x Θ (v *ᵥ m) * ex (m ⬝ᵥ (s *ᵥ m + t) / 2) := by
  have : -((v230723 x t (-m)) ∘ Sum.inr ∘ Sum.inr) = m := neg_neg m
  rw [w744042, this]; rfl
theorem w715681 {ι ρ : Type} (y : w662666 ι ρ → ℂ) : ∃ x t m, y = v230723 x t (-m) :=
  ⟨y ∘ .inl, y ∘ .inr ∘ .inl, -(y ∘ .inr ∘ .inr), by ext (i | i | i) <;> simp⟩
theorem w100585 {ι ρ : Type} {c : ℂ} {x : ι → ℂ} {t m : ρ → ℂ} :
    c • v230723 x t (-m) ∈ w091238 (w662666 ι ρ) ↔ c • x ∈ w091238 ι ∧ c • t ∈ w091238 ρ ∧ c • m ∈ w091238 ρ := by
  refine ⟨fun ⟨a, h⟩ => ⟨⟨a ∘ .inl, funext fun i => congrFun h (.inl i)⟩, ⟨a ∘ .inr ∘ .inl,
    funext fun i => congrFun h (.inr (.inl i))⟩, neg_mem_iff.1 ⟨a ∘ .inr ∘ .inr, funext fun i =>
      (congrFun h (.inr (.inr i))).trans (by simp)⟩⟩, fun ⟨⟨a, h⟩, ⟨b, h'⟩, h''⟩ => ?_⟩
  obtain ⟨d, h''⟩ := neg_mem h''
  refine ⟨v230723 a b d, ?_⟩
  ext (i | i | i)
  exacts [congrFun h i, congrFun h' i, (congrFun h'' i).trans (by simp)]
omit [DecidableEq ι] in
theorem w701553 {R : Type} [CommRing R] (a : Matrix ι ι R) (b : Matrix ι ρ R) (q : Matrix ρ ι R) (k : R)
    (c : Matrix ρ ρ R) (x : ι → R) (t m : ρ → R) :
    w101995 a b q k c *ᵥ v230723 x t (-m) = v230723 (a *ᵥ x - b *ᵥ m) (q *ᵥ x + k • t - c *ᵥ m) (-m) := by
  simp [w101995, fromBlocks_mulVec, smul_mulVec, mulVec_neg, sub_eq_add_neg, ← Sum.elim_add_add, add_assoc]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem w280617 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : Matrix ι ι R) (b : Matrix ι ρ R)
    (q : Matrix ρ ι R) (k : R) (c : Matrix ρ ρ R) :
    (w101995 a b q k c).map f = w101995 (a.map f) (b.map f) (q.map f) (f k) (c.map f) := by
  ext (i | i | i) (j | j | j) <;> simp [w101995, one_apply, apply_ite f]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem w611193 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : Matrix ι ι R) :
    (w306342 ρ a).map f = w306342 ρ (a.map f) := by
  ext (i | i | i) (j | j | j) <;> simp [w306342, one_apply, apply_ite f]
theorem w042895.w179563 (F : w042895 Ω) : w042895 (w306342 ρ Ω) :=
  ⟨by simp [w306342, fromBlocks_transpose, F.w313531, fromBlocks_neg], by
    rw [← fromBlocks_one, ← fromBlocks_one (l := ρ), fromBlocks_neg, fromBlocks_neg]
    simp [w306342, fromBlocks_multiply, F.sq]⟩
theorem w736357 (b : Matrix ι ρ ℂ) (a : Matrix ι ι ℂ) (m : ρ → ℂ) (x : ι → ℂ) :
    m ⬝ᵥ (bᵀ * w871141 Ω * a) *ᵥ x = v407895 Ω (b *ᵥ m) (a *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose, v407895]
theorem w155118 (F : w042895 Ω) (a : Matrix ι ι ℂ) (b : Matrix ι ρ ℂ) (k : ℂ) (c : Matrix ρ ρ ℂ) (x : ι → ℂ) (t m : ρ → ℂ) :
    w744042 Ω Θ v s (w101995 a b (-(bᵀ * w871141 Ω * a)) k c *ᵥ v230723 x t (-m)) = L Ω (a *ᵥ x) Θ ((v - b) *ᵥ m) *
      (ex ((m ⬝ᵥ (s - c) *ᵥ m + v407895 Ω (b *ᵥ m) (v *ᵥ m)) / 2) * ex (k * (m ⬝ᵥ t) / 2)) := by
  rw [w701553, w163024, v043278, v043278, sub_mulVec, sub_add_eq_add_sub, add_sub_assoc (v *ᵥ m), mul_right_comm, mul_right_comm _ (Θ _),
    ← w958366, ← w958366, ← w958366]
  congr 2
  have := F.v473848 (b *ᵥ m) (a *ᵥ x)
  simp only [neg_mulVec, dotProduct_add, dotProduct_sub, dotProduct_neg, w736357, dotProduct_smul, smul_eq_mul, sub_mulVec]
  simp only [v407895, mulVec_sub, sub_dotProduct, dotProduct_sub] at this ⊢
  linear_combination (-1 / 2) * this
def w230929 {R : Type} [CommRing R] (U : w654583 ι ρ R) : Prop := ∀ j, U (.inr (.inr j)) = Pi.single (.inr (.inr j)) 1
omit [Fintype ι] [Fintype ρ] in
theorem w248622 {R : Type} [CommRing R] (a : Matrix ι ι R) (b : Matrix ι ρ R) (q : Matrix ρ ι R) (k : R)
    (c : Matrix ρ ρ R) : w230929 (w101995 a b q k c) := fun j => by
  ext (i | i | i) <;> simp [w101995, one_apply, Pi.single_apply, eq_comm]
theorem w230929.v821038 {U : w654583 ι ρ ℤ} (h : w230929 U) (y : w662666 ι ρ → ℂ) (j : ρ) : (w871141 U *ᵥ y) (.inr (.inr j)) = y (.inr (.inr j)) := by
  simp [mulVec, dotProduct, w899086, h j, Pi.single_apply]
theorem w230929.mul {R : Type} [CommRing R] {U : w654583 ι ρ R} (h : w230929 U) (V : w654583 ι ρ R) (j : ρ) :
    (U * V) (.inr (.inr j)) = V (.inr (.inr j)) := by
  ext a; simp [mul_apply, h j, Pi.single_apply]
omit [Fintype ι] [Fintype ρ] in
theorem w230929.map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {U : w654583 ι ρ R} (h : w230929 U) : w230929 (U.map f) :=
  fun j => by ext a; simp [h j, Pi.single_apply, apply_ite f]
theorem w820622 (D : w194980 Ω χ J₀ Θ) {N : ℕ} {y w : w662666 ι ρ → ℂ} (hy : (N : ℂ) • y ∈ w091238 _) (hw : w ∈ w091238 _)
    (h0 : ∀ j, ((2 * N : ℂ) • w) (.inr (.inr j)) = 0) : w744042 Ω Θ v s (y + (2 * N : ℂ) • w) = w744042 Ω Θ v s y := by
  obtain ⟨x, t, m, rfl⟩ := w715681 y
  obtain ⟨x', t', m', rfl⟩ := w715681 w
  rw [← one_smul ℂ (v230723 _ _ _), w100585, one_smul, one_smul] at hw
  obtain ⟨a, -, c⟩ := w100585.1 hy
  obtain ⟨n, hn⟩ := w351397 1 c hw.2.1
  have : v230723 x t (-m) + (2 * N : ℂ) • v230723 x' t' (-m') = v230723 (x + (2 * N : ℂ) • x') (t + (2 * N : ℂ) • t') (-m) := by
    ext (i | i | i)
    exacts [rfl, rfl, by rw [Pi.add_apply, h0, add_zero]; rfl]
  rw [this, w163024, w163024, D.w315428 a hw.1]
  congr 1; refine w001669 n ?_
  simp only [v407895, map_one, one_mulVec, smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul] at hn ⊢
  linear_combination hn
theorem w723844 (D : w194980 Ω χ J₀ Θ) {N K : ℕ} {X Y : w654583 ι ρ ℤ} (hX : w230929 X) (hY : w230929 Y) (h : w217210 K X Y) (hd : 2 * N ^ 2 ∣ K)
    {y : w662666 ι ρ → ℂ} (hy : (N : ℂ) • y ∈ w091238 _) : w744042 Ω Θ v s (w871141 X *ᵥ y) = w744042 Ω Θ v s (w871141 Y *ᵥ y) := by
  obtain ⟨w, hw, e⟩ := h.w507286 hd hy
  rw [e, w820622 D (w866382 Y hy) hw fun j => ?_]
  have := congrFun e (.inr (.inr j))
  rwa [Pi.add_apply, hX.v821038, hY.v821038, left_eq_add] at this
def w603971 {ι ρ R : Type} (U : w654583 ι ρ R) : Matrix ι ρ R := U.submatrix .inl (.inr ∘ .inr)
def w184759 {ι ρ R : Type} (U : w654583 ι ρ R) : Matrix ρ ρ R := U.submatrix (.inr ∘ .inl) (.inr ∘ .inr)
omit [DecidableEq ι] in
theorem w907719 {R : Type} [CommRing R] (O a : Matrix ι ι R) (p b : Matrix ι ρ R) (q : Matrix ρ ι R) (t c : Matrix ρ ρ R)
    (k : R) : (fromBlocks a (fromCols p b) (fromRows q 0) (fromBlocks t c 0 1))ᵀ * w306342 ρ O *
      fromBlocks a (fromCols p b) (fromRows q 0) (fromBlocks t c 0 1) = k • w306342 ρ O ↔
    aᵀ * O * a = k • O ∧ (aᵀ * O * p = 0 ∧ aᵀ * O * b - qᵀ = 0) ∧ (pᵀ * O * a = 0 ∧ bᵀ * O * a + q = 0) ∧
      (pᵀ * O * p = 0 ∧ pᵀ * O * b - tᵀ = -(k • 1)) ∧ bᵀ * O * p + t = k • 1 ∧ bᵀ * O * b + (c - cᵀ) = 0 := by
  simp [← Matrix.ext_iff, w306342, mul_apply, one_apply, forall_and, sub_eq_add_neg, and_assoc, apply_ite (Neg.neg : R → R)]
  tauto
theorem w086941 {R : Type} [CommRing R] {O : Matrix ι ι R} (hO : O * O = -1) {U : w654583 ι ρ R} (h : w230929 U) {k k' : R}
    (hk : k' * k = 1) (e : Uᵀ * w306342 ρ O * U = k • w306342 ρ O) :
    U = w101995 U.toBlocks₁₁ (w603971 U) (-((w603971 U)ᵀ * O * U.toBlocks₁₁)) k (w184759 U) ∧
      U.toBlocks₁₁ᵀ * O * U.toBlocks₁₁ = k • O ∧ w184759 U - (w184759 U)ᵀ = -((w603971 U)ᵀ * O * w603971 U) := by
  have h1 : U = fromBlocks U.toBlocks₁₁ (fromCols (U.submatrix .inl (.inr ∘ .inl)) (w603971 U))
      (fromRows (U.submatrix (.inr ∘ .inl) .inl) 0) (fromBlocks (U.submatrix (.inr ∘ .inl) (.inr ∘ .inl)) (w184759 U) 0 1) := by
    ext (i | i | i) (j | j | j) <;> first | rfl | simp [h i, one_apply, Pi.single_apply, eq_comm]
  rw [h1, w907719] at e
  obtain ⟨e1, ⟨e2, -⟩, ⟨-, w694113⟩, -, w033666, w574061⟩ := e
  have w674330 : (U.toBlocks₁₁ * ((-k') • O)) * (U.toBlocks₁₁ᵀ * O) = 1 := mul_eq_one_comm.1 (by
    rw [← mul_assoc, e1, smul_mul_assoc, mul_smul_comm, hO, smul_smul]; simp [mul_comm k, hk])
  have p0 : U.submatrix .inl (.inr ∘ .inl) = 0 := by rw [← Matrix.one_mul (U.submatrix _ _), ← w674330, Matrix.mul_assoc, e2]; simp
  rw [p0, Matrix.mul_zero, zero_add] at w033666
  refine ⟨?_, e1, eq_neg_of_add_eq_zero_right w574061⟩
  rw [w101995, ← w033666, ← p0, ← eq_neg_of_add_eq_zero_right w694113]; exact h1
theorem w033760 {N K : ℕ} (hK : 0 < K) (hd : 2 * N ^ 2 ∣ K) {k : ℤ} (h : σ (ex (1 / K)) = ex (k / K)) {m t : ρ → ℂ}
    (hm : (N : ℂ) • m ∈ w091238 ρ) (ht : (N : ℂ) • t ∈ w091238 ρ) : σ (ex (m ⬝ᵥ t / 2)) = ex (k * (m ⬝ᵥ t) / 2) := by
  obtain ⟨n, hn⟩ := w351397 1 hm ht
  obtain ⟨c, hc⟩ := hd
  have h0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hc' : (K : ℂ) = 2 * N ^ 2 * c := by exact_mod_cast hc
  rw [w201544, w163786, v407895, map_one, one_mulVec] at hn
  have h1 : m ⬝ᵥ t / 2 = (n * c : ℤ) * (1 / K : ℂ) := by push_cast; field_simp; rw [hc', ← hn]; ring
  rw [mul_div_assoc, h1, w137244 h]; congr 1; ring
theorem w049467 {N : ℕ} (hN : 0 < N) {k k' : ℤ} (h : σ (ex (1 / N)) = ex (k / N))
    (h' : σ.symm (ex (1 / N)) = ex (k' / N)) : (k' : ZMod N) * k = 1 := by
  have := w137244 h k'
  rw [mul_one_div, ← h', RingEquiv.apply_symm_apply] at this
  have := w873483 hN (a := 1) (b := k' * k) (by push_cast; rw [this, mul_div_assoc])
  push_cast at this; exact this.symm
theorem w781283 {N N' : ℕ} (hN' : 0 < N') (hd : N ∣ N') {k : ℤ} (h : σ (ex (1 / N')) = ex (k / N')) :
    σ (ex (1 / N)) = ex (k / N) := by
  obtain ⟨e, rfl⟩ := hd
  have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_right hN').ne'
  have h2 : (e : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hN').ne'
  convert w137244 h e using 2
  · congr 1; push_cast; field_simp
  · push_cast; field_simp
theorem w862089 {a b : Type} {N : ℕ} {X Y : Matrix a b ℤ} :
    w028843 N X Y ↔ X.map (Int.castRingHom (ZMod N)) = Y.map (Int.castRingHom (ZMod N)) := by
  simp only [w028843, ← Matrix.ext_iff, map_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub,
    sub_eq_zero, eq_intCast]
theorem w256488 (N : ℕ) (X : Matrix ι ι ℤ) : w687699 N X = X.map (Int.castRingHom (ZMod N)) := rfl
theorem w201583 {a b c d R : Type} [Fintype b] [Fintype c] [CommRing R] (f : ℤ →+* R) (X : Matrix b a ℤ) (Y : Matrix b c ℤ)
    (Z : Matrix c d ℤ) : (-(Xᵀ * Y * Z)).map f = -((X.map f)ᵀ * Y.map f * Z.map f) := by
  ext; simp [mul_apply]
def w447294 (Ω a : Matrix ι ι ℤ) (b : Matrix ι ρ ℤ) (k : ℤ) (c : Matrix ρ ρ ℤ) : w654583 ι ρ ℤ := w101995 a b (-(bᵀ * Ω * a)) k c
theorem w032101 (a : Matrix ι ι ℤ) (b : Matrix ι ρ ℤ) (k : ℤ) (c : Matrix ρ ρ ℤ) :
    w871141 (w447294 Ω a b k c) = w101995 (w871141 a) (w646542 b) (-((w646542 b)ᵀ * w871141 Ω * w871141 a)) k (w646542 c) :=
  (w280617 (Int.castRingHom ℂ) _ _ _ _ _).trans (by rw [w201583]; rfl)
theorem w994509 (F : w042895 Ω) {N K : ℕ} (hK : 0 < K) (hd : 2 * N ^ 2 ∣ K) {k : ℤ} (h : σ (ex (1 / K)) = ex (k / K))
    {a : Matrix ι ι ℤ} {b : Matrix ι ρ ℤ} {c : Matrix ρ ρ ℤ} {x : ι → ℂ} {t m : ρ → ℂ} (hm : (N : ℂ) • m ∈ w091238 ρ)
    (ht : (N : ℂ) • t ∈ w091238 ρ) : σ (w744042 Ω Θ v s (v230723 x t (-m))) = κ * w744042 Ω w223361 v' s' (w871141 (w447294 Ω a b k c) *ᵥ v230723 x t (-m)) ↔
      σ (L Ω x Θ (v *ᵥ m)) = κ * ex ((m ⬝ᵥ (s' - w646542 c) *ᵥ m + v407895 Ω (w646542 b *ᵥ m) (v' *ᵥ m)) / 2) / σ (ex (m ⬝ᵥ s *ᵥ m / 2)) *
        L Ω (w871141 a *ᵥ x) w223361 ((v' - w646542 b) *ᵥ m) := by
  rw [w032101, w155118 F, w163024, dotProduct_add, add_div, w958366, map_mul, map_mul, w033760 hK hd h hm ht, ← mul_assoc,
    ← mul_assoc _ (ex _), ← mul_assoc κ, mul_left_inj' (w714227 _), div_mul_eq_mul_div,
    eq_div_iff ((map_ne_zero σ).2 (w714227 _)), mul_assoc κ, mul_comm (ex _)]

structure w902096 (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ w223361 : (ι → ℂ) → ℂ) (v v' : Matrix ι ρ ℂ) (s s' : Matrix ρ ρ ℂ)
    (U : ℕ → w654583 ι ρ ℤ) : Prop where
  am : w568688 (w306342 ρ Ω) σ (w744042 Ω Θ v s) (w744042 Ω w223361 v' s') U
  row : ∀ N, w230929 (U N)
variable {U : ℕ → w654583 ι ρ ℤ}
theorem w902096.w086941 (M : w902096 Ω σ Θ w223361 v v' s s' U) (F : w042895 Ω) {K : ℕ} (hK : 0 < K) : ∃ k : ℤ, σ (ex (1 / K)) = ex (k / K) ∧
    w217210 K (U K) (w447294 Ω (U K).toBlocks₁₁ (w603971 (U K)) k (w184759 (U K))) ∧ w217210 K ((U K).toBlocks₁₁ᵀ * Ω * (U K).toBlocks₁₁) (k • Ω) ∧
    w028843 K (w184759 (U K) - (w184759 (U K))ᵀ) (-((w603971 (U K))ᵀ * Ω * w603971 (U K))) := by
  obtain ⟨k, h1, h2⟩ := M.am.mul K hK
  obtain ⟨k', h3⟩ := w405044 σ.symm hK
  rw [w545402, map_mul, map_mul, w851513, w105036, w256488 K (w306342 _ _), w611193] at h2
  obtain ⟨a, b, c⟩ := w994896.w086941 (by rw [← w256488, ← map_mul, F.sq]; simp) ((M.row K).map _) (w049467 hK h1 h3) h2
  refine ⟨k, h1, w545402.2 ?_, w545402.2 ?_, w862089.2 ?_⟩
  · rw [w447294, w256488 K (w101995 _ _ _ _ _), w280617, w201583]; exact a
  · rw [map_mul, map_mul, w105036]; exact b
  · rw [w201583, Matrix.map_sub _ (map_sub _)]; exact c
theorem w902096.v858588 (M : w902096 Ω σ Θ w223361 v v' s s' U) (D' : w194980 Ω χ' J' w223361) (V : Val σ (w744042 Ω Θ v s) (w744042 Ω w223361 v' s') U κ) :
    Val σ Θ w223361 (fun N => (U N).toBlocks₁₁) κ ∧ w568688 Ω σ Θ w223361 (fun N => (U N).toBlocks₁₁) ∧
      w325772 Ω σ Θ w223361 (fun N => (U N).toBlocks₁₁) κ v v' s s' (fun N => w603971 (U N)) fun N => w184759 (U N) := by
  have z : ∀ c : ℂ, c • (0 : ρ → ℂ) ∈ w091238 ρ := fun c => by simpa using zero_mem (w091238 ρ)
  have a : ∀ N K : ℕ, 0 < K → 2 * N ^ 2 ∣ K → ∀ x m, (N : ℂ) • x ∈ w091238 ι → (N : ℂ) • m ∈ w091238 ρ → _ := fun N K hK hd x m hx hm =>
    (w994509 D'.form hK hd (M.w086941 D'.form hK).choose_spec.1 hm (z _)).1 ((V.2 N K hK hd _ (w100585.2 ⟨hx, z _, hm⟩)).trans
      (congrArg _ (w723844 D' (M.row K) (w248622 _ _ _ _ _) (M.w086941 D'.form hK).choose_spec.2.1 hd (w100585.2 ⟨hx, z _, hm⟩))))
  have b : Val σ Θ w223361 (fun N => (U N).toBlocks₁₁) κ := ⟨V.1, fun N K hK hd x hx => by
    simpa [v043278, w646786, w287139] using a N K hK hd x 0 hx (z _)⟩
  have c : ∀ N N', 0 < N' → N ∣ N' → w217210 N (U N).toBlocks₁₁ (U N').toBlocks₁₁ := fun N N' p q i j =>
    M.am.w555095 N N' p q (.inl i) (.inl j)
  exact ⟨b, ⟨c, fun K hK => let ⟨k, p, _, q, _⟩ := M.w086941 D'.form hK; ⟨k, p, q⟩, κ, b⟩, fun N K hK hd m hm x hx => by
    rw [a N K hK hd x m hx hm, D'.w242935 (c _ _ hK hd) dvd_rfl hx]⟩
theorem w285152 (h : w568688 Ω σ Θ w223361 u) (D' : w194980 Ω χ' J' w223361) (hκ : κ ≠ 0) {B : ℕ → Matrix ι ρ ℤ} {C : ℕ → Matrix ρ ρ ℤ}
    (w555095 : ∀ N N', 0 < N' → N ∣ N' → w028843 N (B N) (B N') ∧ w028843 N (C N) (C N'))
    (sk : ∀ N, 0 < N → w028843 N (C N - (C N)ᵀ) (-((B N)ᵀ * Ω * B N))) (l : w325772 Ω σ Θ w223361 u κ v v' s s' B C) :
    ∃ k : ℕ → ℤ, w902096 Ω σ Θ w223361 v v' s s' fun N => w447294 Ω (u N) (B N) (k N) (C N) := by
  choose! k h1 h2 using h.mul
  refine ⟨k, ⟨fun N N' a b => w545402.2 ?_, fun N hN => ⟨k N, h1 N hN, w545402.2 ?_⟩, κ, hκ, fun N K hK hd y hy => ?_⟩,
    fun N => w248622 _ _ _ _ _⟩
  · have hN := Nat.pos_of_dvd_of_pos b a
    have e := w873483 hN ((h1 N hN).symm.trans (w781283 a b (h1 N' a)))
    simp only [w447294, w256488, w280617, w201583, w862089.1 (w555095 N N' a b).1, w862089.1 (w555095 N N' a b).2,
      w862089.1 (h.w555095 N N' a b), eq_intCast, e]
  · have e1 := w545402.1 (h2 N hN)
    have e2 := w862089.1 (sk N hN)
    have w694113 : (w687699 N Ω)ᵀ = -w687699 N Ω := by rw [← w851513, D'.form.w313531, map_neg]
    rw [w201583, Matrix.map_sub _ (map_sub _), transpose_map] at e2
    rw [map_mul, map_mul, w851513, w105036] at e1 ⊢
    simp only [w256488] at e1 w694113
    simp only [w447294, w256488, w280617, w611193, w201583, eq_intCast]
    rw [w101995, w907719]
    generalize Int.castRingHom (ZMod N) = f at e1 e2 w694113 ⊢
    simp [e1, e2, w694113, ← Matrix.mul_assoc]
  · obtain ⟨x, t, m, rfl⟩ := w715681 y
    obtain ⟨a, b, c⟩ := w100585.1 hy
    have hN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hd; omega)
    exact (w994509 D'.form hK hd (h1 K hK) c b).2 ((l N K hK hd m c).at h D' hN dvd_rfl hK hd a)
theorem w902096.v308409 (M : w902096 Ω σ Θ w223361 v v' s s' U) (D' : w194980 Ω χ' J' w223361) :
    ∃ W, w902096 Ω σ.symm w223361 Θ v' v s' s W ∧ ∀ N, 0 < N → w687699 N (W N) * w687699 N (U N) = 1 ∧ w687699 N (U N) * w687699 N (W N) = 1 := by
  have F := D'.form.w179563 (ρ := ρ)
  have : ∀ N, ∃ w, w230929 w ∧ (0 < N → w687699 N (U N) * w687699 N w = 1) := fun N => by
    rcases N.eq_zero_or_pos with rfl | hN
    · exact ⟨_, M.row 0, by simp⟩
    obtain ⟨k, hk, hu⟩ := M.am.mul N hN
    obtain ⟨k', hk'⟩ := w405044 σ.symm hN
    rw [w545402, map_mul, map_mul, w851513, w105036] at hu
    have h1 : w687699 N (U N) * w687699 N ((-k') • (w306342 ρ Ω * ((U N)ᵀ * w306342 ρ Ω))) = 1 := mul_eq_one_comm.1 (by
      rw [w105036, map_mul, map_mul, w851513, smul_mul_assoc, mul_assoc, hu, mul_smul_comm, ← map_mul, F.sq, smul_smul]
      simp [w049467 hN hk hk'])
    generalize (-k') • (w306342 ρ Ω * ((U N)ᵀ * w306342 ρ Ω)) = w at h1
    refine ⟨Matrix.of (v230723 (fun i => w (.inl i)) (fun i => w (.inr (.inl i))) fun j => Pi.single (.inr (.inr j)) 1),
      fun j => rfl, fun _ => Eq.trans (congrArg _ ?_) h1⟩
    ext (i | i | i) a
    exacts [rfl, rfl, by
      rw [← ((M.row N).map _).mul (w687699 N w) i, ← w256488, h1]; simp [w594986, one_apply, Pi.single_apply, eq_comm]]
  choose w r hw using this
  have hw' := fun N hN => mul_eq_one_comm.1 (hw N hN)
  have cg : ∀ N, 0 < N → w217210 N (U N * w N) 1 := fun N hN => w545402.2 (by simpa using hw N hN)
  obtain ⟨κ, hκ, w573381⟩ := M.am.val
  refine ⟨w, ⟨⟨fun N N' hN' hd => ?_, fun N hN => ?_, σ.symm κ⁻¹, by simpa using hκ, fun N N' hN' hd y hy => ?_⟩, r⟩,
    fun N hN => ⟨hw' N hN, hw N hN⟩⟩
  · have h2 := w545402.1 ((cg N' hN').v873494 hd)
    rw [map_mul, map_one, ← w545402.1 (M.am.w555095 N N' hN' hd)] at h2
    rw [w545402, ← mul_one (w687699 N (w N)), ← h2, ← mul_assoc, hw' N (Nat.pos_of_dvd_of_pos hd hN'), one_mul]
  · obtain ⟨k, hk, hu⟩ := M.am.mul N hN
    obtain ⟨k', hk'⟩ := w405044 σ.symm hN
    refine ⟨k', hk', ?_⟩
    rw [w545402, map_mul, map_mul, w851513, w105036] at hu ⊢
    calc _ = (k' : ZMod N) • ((w687699 N (w N))ᵀ * ((k : ZMod N) • w687699 N (w306342 ρ Ω)) * w687699 N (w N)) := by
          rw [mul_smul_comm, smul_mul_assoc, smul_smul, w049467 hN hk hk', one_smul]
      _ = (k' : ZMod N) • ((w687699 N (U N) * w687699 N (w N))ᵀ * w687699 N (w306342 ρ Ω) * (w687699 N (U N) * w687699 N (w N))) := by
          rw [← hu, transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [hw N hN]; simp
  · have := w573381 N N' hN' hd _ (w866382 (w N') hy)
    rw [mulVec_mulVec, ← map_mul, w723844 D' (fun j => ((M.row N').mul _ j).trans (r N' j))
      (fun j => by ext; simp [one_apply, Pi.single_apply, eq_comm]) (cg N' hN') hd hy, map_one, one_mulVec] at this
    apply σ.injective
    rw [map_mul, this]; simp [hκ]
theorem w899849 (F : w042895 Ω) {γ : Matrix ι ι ℂ} (hγ : γᵀ * w871141 Ω * γ = w871141 Ω) (b : Matrix ι ρ ℂ) (c : Matrix ρ ρ ℂ)
    (y : w662666 ι ρ → ℂ) : w744042 Ω Θ (γ * v + b) (s + (c + (2 : ℂ)⁻¹ • ((γ * v)ᵀ * w871141 Ω * b - bᵀ * w871141 Ω * (γ * v))))
      (w101995 γ b (-(bᵀ * w871141 Ω * γ)) 1 (c - (2 : ℂ)⁻¹ • (bᵀ * w871141 Ω * b)) *ᵥ y) = w744042 Ω (fun y => Θ (γ *ᵥ y)) v s y := by
  obtain ⟨x, t, m, rfl⟩ := w715681 y
  have d : ∀ p q : Matrix ι ρ ℂ, m ⬝ᵥ (pᵀ * w871141 Ω * q) *ᵥ m = v407895 Ω (p *ᵥ m) (q *ᵥ m) := fun p q => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose, v407895]
  rw [w155118 F, w163024, w284096 hγ, add_sub_cancel_right, mulVec_mulVec, ← w958366]
  congr 2
  simp only [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, d, w830697, F.self,
    smul_eq_mul]
  linear_combination (1 / 4) * F.v473848 (b *ᵥ m) ((γ * v) *ᵥ m)

end w810138.w994896
