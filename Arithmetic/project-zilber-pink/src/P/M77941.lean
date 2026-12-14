import P.M02963

set_option autoImplicit false
noncomputable section
namespace w228282.w205746
open Matrix w810138

def w378386 {m n : Type} (Y k : ℕ) (M : Matrix m n ℚ) : Prop := ∀ i j, ∃ z : ℤ, |z| ≤ (Y + 2) ^ k ∧ (z : ℚ) = M i j
section
variable {l m n : Type} {Y a b : ℕ} {A B : Matrix m n ℚ}
theorem w378386.mono (h : w378386 Y a A) (hab : a ≤ b) : w378386 Y b A := fun i j =>
  (h i j).imp fun _ hz => ⟨hz.1.trans (pow_le_pow_right₀ (by omega) hab), hz.2⟩
theorem w378386.v665726 : w378386 Y a (0 : Matrix m n ℚ) := fun _ _ => ⟨0, abs_zero.trans_le (by positivity), rfl⟩
theorem w378386.v122109 [DecidableEq m] : w378386 Y 0 (1 : Matrix m m ℚ) := fun i j => by
  by_cases h : i = j
  · exact ⟨1, by simp, by rw [h, Matrix.one_apply_eq, Int.cast_one]⟩
  · exact ⟨0, by simp, by simp [h]⟩
theorem w378386.v480196 (h : w378386 Y a A) : w378386 Y a (-A) := fun i j => by
  obtain ⟨z, h1, h2⟩ := h i j
  exact ⟨-z, by rwa [abs_neg], by rw [Int.cast_neg, h2, Matrix.neg_apply]⟩
theorem w378386.v159054 (h : w378386 Y a A) : w378386 Y a Aᵀ := fun i j => h j i
theorem w378386.smul {z : ℤ} (hz : |z| ≤ (Y + 2) ^ a) (h : w378386 Y b A) : w378386 Y (a + b) ((z : ℚ) • A) := fun i j => by
  obtain ⟨y, h1, h2⟩ := h i j
  exact ⟨z * y, by rw [abs_mul, pow_add]; gcongr, by rw [Int.cast_mul, h2, Matrix.smul_apply, smul_eq_mul]⟩
theorem w378386.v078602 [Fintype l] {f : l → Matrix m n ℚ} (h : ∀ k, w378386 Y a (f k)) : w378386 Y (Fintype.card l + a) (∑ k, f k) := fun i j => by
  choose z h1 h2 using fun k => h k i j
  refine ⟨∑ k, z k, (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k _ => h1 k).trans ?_),
    by simp only [Int.cast_sum, h2, Matrix.sum_apply]⟩
  rw [nsmul_eq_mul, pow_add]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast (Nat.lt_pow_self (by omega : 1 < Y + 2)).le
theorem w378386.add (h : w378386 Y a A) (h' : w378386 Y a B) : w378386 Y (2 + a) (A + B) := by
  simpa using w378386.v078602 (f := ![A, B]) (Fin.forall_fin_two.2 ⟨h, h'⟩)
theorem w378386.mul [Fintype m] {A : Matrix l m ℚ} (h : w378386 Y a A) (h' : w378386 Y b B) : w378386 Y (Fintype.card m + (a + b)) (A * B) := by
  rw [show A * B = ∑ k, of fun i j => A i k * B k j by ext; simp [Matrix.mul_apply, Matrix.sum_apply]]
  refine w378386.v078602 fun k i j => ?_
  obtain ⟨z, h1, h2⟩ := h i k
  obtain ⟨y, h3, h4⟩ := h' k j
  exact ⟨z * y, by rw [abs_mul, pow_add]; gcongr, by rw [Int.cast_mul, h2, h4, of_apply]⟩
theorem w378386.J (g : ℕ) : w378386 Y 0 (J (Fin g) ℚ) := by
  rintro (i | i) (j | j)
  exacts [w378386.v665726 i j, w378386.v122109.v480196 i j, w378386.v122109 i j, w378386.v665726 i j]
theorem w378386.int {z : Matrix m n ℤ} (h : ∀ i j, |z i j| ≤ Y) : w378386 Y 1 (z.map Int.cast) := fun i j =>
  ⟨z i j, by have := h i j; rw [pow_one]; omega, rfl⟩
theorem w378386.w683382 {g r : ℕ} (d : ℚ) {x : v460876 g ℚ} {v : w228282.w772616 g r ℚ} {v' S c e} (h1 : w378386 Y a (d • x)) (h2 : w378386 Y a (d • v))
    (h3 : w378386 Y a (d • v')) (h4 : w378386 Y a (d • S)) (h5 : w378386 Y a (d • c)) (w911673 : w378386 Y a (d • e)) :
    w378386 Y a (d • w683382 x v v' S c e) := fun i j => by
  have h0 : ∃ z : ℤ, |z| ≤ (Y + 2) ^ a ∧ (z : ℚ) = d • (0 : ℚ) := ⟨0, abs_zero.trans_le (by positivity), by simp⟩
  show ∃ z : ℤ, _ ∧ _ = d • fromBlocks x (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 e) ((w694113 g r).symm i) ((w694113 g r).symm j)
  rcases (w694113 g r).symm i with i | i | i <;> rcases (w694113 g r).symm j with j | j | j
  exacts [h1 i j, h0, h2 i j, h3 i j, h5 i j, h4 i j, h0, h0, w911673 i j]
theorem w378386.v453658 {g r q q' : ℕ} {v : w228282.w772616 g r ℤ} {s : w599178 r ℤ} (h0 : 0 < q) (hq : q ≤ Y) (w918091 : 0 < q') (hq' : q' ≤ Y)
    (w573381 : ∀ i j, |v i j| ≤ Y) (hs : ∀ i j, |s i j| ≤ Y) :
    w378386 Y (2 * Fintype.card (w613553 g) + 7) ((2 * q * q * q' : ℚ) • v453658 1 (w733864 q v) (w733864 q' s)) := by
  have e : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have e' : (q' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w918091.ne'
  have s1 : ∀ {m n : Type} {a : ℕ} {A : Matrix m n ℚ} (x : ℕ), x ≤ Y + 2 → w378386 Y a A → w378386 Y (1 + a) ((x : ℚ) • A) :=
    fun x hx h => w378386.smul (z := x) (by rw [pow_one, Nat.abs_cast]; exact_mod_cast hx) h
  have s2 : ∀ (m : Type) [DecidableEq m], w378386 Y (2 * Fintype.card (w613553 g) + 7) ((2 * q * q * q' : ℚ) • (1 : Matrix m m ℚ)) :=
    fun m _ => by
      simpa only [mul_smul, Nat.cast_ofNat] using
        (s1 2 (by omega) (s1 q (by omega) (s1 q (by omega) (s1 q' (by omega) w378386.v122109)))).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)
  have w624511 : w378386 Y 4 ((2 * q * q * q' : ℚ) • w733864 q v) := by
    convert s1 2 (by omega) (s1 q (by omega) (s1 q' (by omega) (w378386.int w573381))) using 1
    simp only [w733864, smul_smul]
    congr 1
    push_cast
    field_simp
  refine w378386.w683382 _ (s2 _) (w624511.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)) ?_ ?_ (s2 _) (s2 _)
  · rw [Matrix.mul_one, smul_neg, ← Matrix.smul_mul, ← transpose_smul]
    exact (w624511.v159054.mul (w378386.J g)).v480196.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)
  · convert ((s1 2 (by omega) (s1 q (by omega) (s1 q (by omega) (w378386.int hs)))).mono
      (by omega : _ ≤ 2 * Fintype.card (w613553 g) + 5)).add
        ((s1 q' (by omega) (((w378386.int w573381).v159054.mul (w378386.J g)).mul (w378386.int w573381))).v480196.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)) using 1
    · omega
    · simp only [w733864, smul_sub, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sub_eq_add_neg]
      congr 2 <;> push_cast <;> field_simp
end

theorem w933688 {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {X : ℕ} (h : w591806 U X) :
    ∃ f : Fin (Module.finrank ℚ (Matrix m n ℚ)) → Matrix m n ℚ, (∀ i, f i ∈ U ∧ w378386 X 1 (f i)) ∧
      ∀ w ∈ U, ∃ x : _ → ℚ, ∑ i, x i • f i = w := by
  obtain ⟨f, h1, h2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ
    {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A}
  refine ⟨fun i => if h : i.1 < _ then f ⟨i, h⟩ else 0, fun i => ?_, fun w hw =>
    (Submodule.mem_span_range_iff_exists_fun ℚ).1 (Submodule.span_mono ?_ (h2.ge (h hw)))⟩
  · dsimp only
    split_ifs with hi
    · obtain ⟨h3, B, h4, h5⟩ := h1 ⟨i, hi⟩
      exact ⟨h3, h5 ▸ w378386.int h4⟩
    · exact ⟨U.zero_mem, w378386.v665726⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨⟨i, i.2.trans_le (Submodule.finrank_le _)⟩, dif_pos i.2⟩
theorem w173405 {V M : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup M] [Module ℚ M] (W : Submodule ℚ M) (f : V → M)
    (hf : ∀ x y (t : ℚ), f x + t • f y = f (x + t • y)) {s : Set V} (h : ∀ x ∈ s, f x ∈ W) :
    ∀ x ∈ Submodule.span ℚ s, f x ∈ W := fun x hx => by
  have h0 : f 0 = 0 := by simpa using hf 0 0 1
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => exact h0 ▸ W.zero_mem
  | add x y _ _ hx hy => simpa only [hf, one_smul ℚ y] using W.add_mem hx (W.smul_mem 1 hy)
  | smul t x _ hx =>
    have := hf 0 x t
    rw [h0, zero_add, zero_add] at this
    exact this ▸ W.smul_mem t hx
theorem w627509 (w811750 : w690693) (κ : Type) [Fintype κ] (k : ℕ) : ∃ c, ∀ (ε : Type) (X : ℕ) (A : Matrix ε κ ℚ), w378386 X k A →
    ∀ x, A *ᵥ x = 0 → x ∈ Submodule.span ℚ {y | A *ᵥ y = 0 ∧ ∀ i, ∃ z : ℤ, |z| ≤ (X + 2) ^ c ∧ (z : ℚ) = y i} := by
  obtain ⟨e, he⟩ := w811750 κ
  refine ⟨(k + 2) * e, fun ε X A hA x hx => ?_⟩
  choose B h1 h2 using hA
  refine Submodule.span_mono ?_ ((he ε ((X + 2) ^ k) B 0 fun i => ⟨abs_zero.trans_le (Int.natCast_nonneg _),
    fun j => by exact_mod_cast h1 i j⟩).1 x
    fun i => by simp only [h2]; exact congrFun hx i)
  rintro _ ⟨z, h3, h4, rfl⟩
  refine ⟨funext fun i => ?_, fun i => ⟨z i, (h3 i).trans ?_, rfl⟩⟩
  · simp only [mulVec, dotProduct, ← h2, Pi.zero_apply]
    exact_mod_cast h4 i
  · rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ e
    have h5 : (1 : ℤ) ≤ (X + 2) ^ k := one_le_pow₀ (by omega)
    have w911673 : (3 : ℤ) ≤ (X + 2) ^ 2 := by nlinarith [Int.natCast_nonneg X]
    push_cast
    rw [pow_add]
    nlinarith
def w190154 {g r m n : ℕ} (β : Fin m → v460876 g ℚ) (ω : Fin n → w228282.w772616 g r ℚ) :
    Matrix ((w613553 g × w613553 g) ⊕ Fin n × w613553 g × Fin r) (Fin m ⊕ Fin n × Fin n) ℚ :=
  fromBlocks (of fun p i => ((β i)ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * β i) p.1 p.2) 0 (of fun p i => (β i * ω p.1) p.2.1 p.2.2)
    (of fun p q => if p.1 = q.1 then -ω q.2 p.2.1 p.2.2 else 0)
theorem w899712 {g r m n : ℕ} (β : Fin m → v460876 g ℚ) (ω : Fin n → w228282.w772616 g r ℚ) (z) : w190154 β ω *ᵥ z = 0 ↔
    w238469 (∑ i, z (.inl i) • β i) ∧ ∀ j, ∑ l, z (.inr (j, l)) • ω l = (∑ i, z (.inl i) • β i) * ω j := by
  rw [funext_iff, Sum.forall, w238469, ← Matrix.ext_iff, Prod.forall, Prod.forall]
  refine and_congr (forall₂_congr fun p q => Eq.congr_left ?_) (forall_congr' fun j => ?_)
  · simp only [w190154, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂, of_apply,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, transpose_sum, transpose_smul, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, mul_comm (z _)]
  · rw [← Matrix.ext_iff, Prod.forall]
    refine forall₂_congr fun p q => ?_
    simp only [w190154, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply,
      Fintype.sum_prod_type_right, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, neg_mul,
      Finset.sum_neg_distrib, Pi.zero_apply, add_neg_eq_zero, Matrix.sum_mul, Matrix.smul_mul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, mul_comm (z _)]
    exact eq_comm
theorem w142772 (w811750 : w690693) (g r : ℕ) : ∃ c, ∀ (𝔩 : Submodule ℚ (v460876 g ℚ)) (U : Submodule ℚ (w228282.w772616 g r ℚ)) (X : ℕ),
    w591806 𝔩 X → w591806 U X → ∀ a ∈ 𝔩, w238469 a → (∀ w ∈ U, a * w ∈ U) →
      a ∈ Submodule.span ℚ {a | (a ∈ 𝔩 ∧ w238469 a ∧ ∀ w ∈ U, a * w ∈ U) ∧ w378386 X c a} := by
  obtain ⟨c, hc⟩ := w627509 w811750 (Fin (Module.finrank ℚ (v460876 g ℚ)) ⊕
    Fin (Module.finrank ℚ (w228282.w772616 g r ℚ)) × Fin (Module.finrank ℚ (w228282.w772616 g r ℚ))) (Fintype.card (w613553 g) + 3)
  refine ⟨Fintype.card (Fin (Module.finrank ℚ (v460876 g ℚ))) + (c + 1), fun 𝔩 U X h1 h2 a ha h3 h4 => ?_⟩
  obtain ⟨β, hβ, hβ'⟩ := w933688 h1
  obtain ⟨ω, hω, w399353⟩ := w933688 h2
  obtain ⟨x, rfl⟩ := hβ' a ha
  choose y hy using fun j => w399353 _ (h4 _ (hω j).1)
  have hA := w899712 β ω
  refine w173405 _ (fun z : _ ⊕ _ × _ → ℚ => ∑ i, z (.inl i) • β i) (fun z z' t => by
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc]) ?_
    (Sum.elim x fun q => y q.1 q.2) (hc _ X (w190154 β ω) ?_ _ ((hA _).2 ⟨h3, hy⟩))
  · rintro z ⟨h5, w911673⟩
    obtain ⟨h7, w376869⟩ := (hA z).1 h5
    refine Submodule.subset_span ⟨⟨𝔩.sum_mem fun i _ => 𝔩.smul_mem _ (hβ i).1, h7, fun w hw => ?_⟩, w378386.v078602 fun i => ?_⟩
    · obtain ⟨t, rfl⟩ := w399353 w hw
      rw [Matrix.mul_sum]
      refine U.sum_mem fun j _ => ?_
      rw [Matrix.mul_smul, ← w376869]
      exact U.smul_mem _ (U.sum_mem fun l _ => U.smul_mem _ (hω l).1)
    · obtain ⟨u, w004267, e⟩ := w911673 (.inl i)
      exact e ▸ w378386.smul w004267 (hβ i).2
  · rintro (p | p) (i | q)
    · exact (((hβ i).2.v159054.mul (w378386.J g)).add ((w378386.J g).mul (hβ i).2)).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega) p.1 p.2
    · exact w378386.v665726 p q
    · exact ((hβ i).2.mul (hω p.1).2).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega) p.2.1 p.2.2
    · change ∃ z : ℤ, _ ∧ _ = if p.1 = q.1 then -ω q.2 p.2.1 p.2.2 else 0
      split_ifs
      exacts [(hω _).2.v480196.mono (by omega) _ _, w378386.v665726 p q]

theorem w688334 {m n : Type} (q : ℕ) (z : Matrix m n ℤ) : w733864 q (-z) = -w733864 q z := by
  ext
  simp [w733864]

theorem w452596 (w811750 : w690693) (m1 : w819929) (w066881 : w867821) : w802464 := by
  intro g r
  obtain ⟨c, hc⟩ := w142772 w811750 g r
  refine ⟨Fintype.card (w613553 (g + r)) + (Fintype.card (w613553 (g + r)) + (2 * Fintype.card (w613553 g) + 7 + (Fintype.card (w613553 g) + c + 1)) +
    (2 * Fintype.card (w613553 g) + 7)), fun 𝔩 𝔢 U L X q q' v₀ s₀ 𝔥 h1 h2 h3 h4 h5 w911673 h7 w376869 w004267 w754179 _ h A hA => ?_⟩
  have g1 := w378386.v453658 h5 w911673 h7 w376869 w004267 w754179
  have g2 := w378386.v453658 (v := -v₀) (s := -s₀) h5 w911673 h7 w376869 (by simpa using w004267) (by simpa using w754179)
  have e1 : v453658 1 (w733864 q v₀) (w733864 q' s₀) * v453658 1 (w733864 q (-v₀)) (w733864 q' (-s₀)) = 1 := by
    rw [(((w066881 g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, ← ((w066881 g r).1 ℚ).2.1]
    simp [w688334, w601501]
  rw [inv_eq_right_inv e1] at h
  generalize v453658 1 (w733864 q v₀) (w733864 q' s₀) = G at *
  generalize v453658 1 (w733864 q (-v₀)) (w733864 q' (-s₀)) = G' at *
  have e2 : G' * G = 1 := mul_eq_one_comm.1 e1
  have d0 : (2 * q * q * q' : ℚ) ≠ 0 := by positivity
  generalize hW : Submodule.span ℚ (_ : Set (v460876 (g + r) ℚ)) = W
  clear h5 w911673 h7 w376869 w004267 w754179 w811750 w066881
  have lin : ∀ (t t' u : ℚ) a a' (v v' : w228282.w772616 g r ℚ) S S', G' * v602622 t a v S * G + u • (G' * v602622 t' a' v' S' * G) =
      G' * v602622 (t + u * t') (a + u • a') (v + u • v') (S + u • S') * G := fun t t' u a a' v v' S S' => by
    rw [← ((m1 g r).1 ℚ t t' u a a' v v' S S').1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  have base : ∀ (t : ℤ) (a : v460876 g ℚ), ∀ v ∈ U, ∀ S ∈ L, |t| ≤ 1 → (a ∈ 𝔩 ⊔ 𝔢 ∧ w238469 a ∧ ∀ w ∈ U, a * w ∈ U) → w378386 X c a → w378386 X 1 v →
      w378386 X 1 S → G' * v602622 (t : ℚ) a v S * G ∈ W := fun t a v w573381 S hS ht ha w747348 w583709 w462446 => by
    have w810668 : w378386 X (Fintype.card (w613553 g) + c + 1) ((1 : ℚ) • v602622 (t : ℚ) a v S) := by
      refine w378386.w683382 1 ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [one_smul]
      exacts [w747348.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), w583709.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), (w583709.v159054.mul (w378386.J g)).v480196.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), w462446.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega),
        by rw [neg_smul]; exact (w378386.smul (a := 0) ht w378386.v122109).v480196.mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega), (w378386.smul (a := 0) ht w378386.v122109).mono (by (try simp only [Fintype.card_sum, Fintype.card_fin]) <;> omega)]
    choose B w623347 w355749 using (g2.mul w810668).mul g1
    rw [one_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm] at w355749
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 ha.1
    rw [← W.smul_mem_iff d0, ← W.smul_mem_iff d0, ← hW]
    refine Submodule.subset_span ⟨Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ((h _).2
      ⟨t, _, v, w573381, S, hS, ?_, ha.2.1, ⟨x, hx, by rwa [add_sub_cancel_left]⟩, ha.2.2⟩)), of B,
      fun i j => by exact_mod_cast w623347 i j, Matrix.ext w355749⟩
    rw [← mul_assoc, ← mul_assoc, e1, one_mul, mul_assoc, e1, mul_one]
  have z0 : (0 : v460876 g ℚ) ∈ 𝔩 ⊔ 𝔢 ∧ w238469 (0 : v460876 g ℚ) ∧ ∀ w ∈ U, (0 : v460876 g ℚ) * w ∈ U :=
    ⟨zero_mem _, by simp [w238469], fun w _ => by simp⟩
  obtain ⟨t, a, v, w573381, S, hS, e, p1, ⟨b, hb, p2⟩, w042049⟩ := (h A).1 hA
  have w247127 := w173405 W (fun a => G' * v602622 0 a (0 : w228282.w772616 g r ℚ) 0 * G) (fun x y u => by simp [lin])
    (fun x hx => by simpa using base 0 x 0 U.zero_mem 0 L.zero_mem (by simp) hx.1 hx.2 w378386.v665726 w378386.v665726) a
    (hc (𝔩 ⊔ 𝔢) U X (sup_le (le_trans h1 (Submodule.span_mono fun x hx => And.intro (Submodule.mem_sup_left hx.1) hx.2))
      (le_trans h2 (Submodule.span_mono fun x hx => And.intro (Submodule.mem_sup_right hx.1) hx.2))) h3 a
      (Submodule.mem_sup.2 ⟨b, hb, _, p2, add_sub_cancel _ _⟩) p1 w042049)
  have w187560 := w173405 W (fun v => G' * v602622 0 0 v 0 * G) (fun x y u => by simp [lin]) (by
    rintro _ ⟨hx, B, hB, rfl⟩
    simpa using base 0 0 _ hx 0 L.zero_mem (by simp) z0 w378386.v665726 (w378386.int hB) w378386.v665726) v (h3 w573381)
  have w850106 := w173405 W (fun S => G' * v602622 0 0 (0 : w228282.w772616 g r ℚ) S * G) (fun x y u => by simp [lin]) (by
    rintro _ ⟨hx, B, hB, rfl⟩
    simpa using base 0 0 0 U.zero_mem _ hx (by simp) z0 w378386.v665726 w378386.v665726 (w378386.int hB)) S (h4 hS)
  have := W.add_mem (W.add_mem (W.add_mem w247127 (W.smul_mem 1 w187560)) (W.smul_mem 1 w850106))
    (W.smul_mem t (base 1 0 0 U.zero_mem 0 L.zero_mem (by simp) z0 w378386.v665726 w378386.v665726 w378386.v665726))
  simp only [lin] at this
  simp only [mul_zero, add_zero, zero_add, smul_zero, one_smul, Int.cast_one, mul_one, ← e] at this
  rwa [← mul_assoc, ← mul_assoc, e2, one_mul, mul_assoc, e2, mul_one] at this

end w228282.w205746
