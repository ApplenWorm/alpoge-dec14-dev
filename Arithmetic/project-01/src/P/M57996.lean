import P.M74127

set_option autoImplicit false
noncomputable section
namespace w230523.Z
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem v719382 {R : Type} [CommRing R] (Y : Matrix ι ι R) :
    ∑ q : ι × ι, Y q.1 q.2 • single q.1 q.2 (1 : R) = Y := by
  simp only [smul_single, smul_eq_mul, mul_one]
  rw [Fintype.sum_prod_type' fun i j => single i j (Y i j), ← matrix_eq_sum_single Y]

omit [DecidableEq ι] in
theorem w023601 (a b : Matrix ι ι ℤ) : (w277309 a * w277309 b).trace = ((a * b).trace : ℤ) := by
  simp [w277309, trace, mul_apply]

theorem w418647 {F : Type} [Field F] {S : Set (Matrix ι ι F)} {b} (h : ∀ a ∈ S, (b * a).trace = 0) {a}
    (ha : a ∈ Submodule.span F S) : (b * a).trace = 0 :=
  (Submodule.span_le (p := LinearMap.ker (traceLinearMap ι F F ∘ₗ LinearMap.mulLeft F b))).2 h ha

omit [DecidableEq ι] in
theorem v563462 (A : Matrix ι ι ℚ) : ∃ (m : ℤ) (B : Matrix ι ι ℤ), (m : ℚ) ≠ 0 ∧ w277309 B = (m : ℚ) • A := by
  obtain ⟨m, hm⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : ι × ι => A p.1 p.2
  choose c hc using hm
  exact ⟨m, of fun i j => c (i, j), Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero m.2),
    Matrix.ext fun i j => by simpa [w277309] using hc (i, j)⟩

def v054334 {κ : Type} (b : κ → Matrix ι ι ℤ) : Matrix ι ι ℤ →ₗ[ℤ] κ → ℤ :=
  LinearMap.pi fun i => traceLinearMap ι ℤ ℤ ∘ₗ LinearMap.mulLeft ℤ (b i)

def w954871 : Matrix ι ι ℤ →ₗ[ℤ] Matrix ι ι ℚ := (Int.castRingHom ℚ).mapMatrix.toAddMonoidHom.toIntLinearMap

theorem w035924 {κ : Type} [Fintype κ] {f g : κ → ℤ} {a b : ℝ} (hf : ∀ i, |(f i : ℝ)| ≤ a)
    (hg : ∀ i, |(g i : ℝ)| ≤ b) : |((∑ i, f i * g i : ℤ) : ℝ)| ≤ Fintype.card κ * (a * b) := by
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq (nsmul_eq_mul _ _))
  rw [abs_mul]
  exact mul_le_mul (hf i) (hg i) (abs_nonneg _) ((abs_nonneg _).trans (hf i))

theorem v376252 : ∃ c : ℕ, ∀ (r : ℕ) (b b' : Fin r → Matrix ι ι ℤ) (x : ℝ), r ≤ Fintype.card (ι × ι) → 2 ≤ x →
    (∀ k i j, |(b k i j : ℝ)| ≤ x) → (∀ k i j, |(b' k i j : ℝ)| ≤ x) →
    (∀ y, v054334 b (Fintype.linearCombination ℤ b' y) = 0 → y = 0) →
    ∃ (D : ℤ) (F : (Fin r → ℤ) →ₗ[ℤ] Fin r → ℤ), D ≠ 0 ∧ |(D : ℝ)| ≤ x ^ c ∧
      (∀ y, v054334 b (Fintype.linearCombination ℤ b' (F y)) = D • y) ∧ ∀ p q i j,
      |((D • single p q 1 - Fintype.linearCombination ℤ b' (F (v054334 b (single p q 1))) :
        Matrix ι ι ℤ) i j : ℝ)| ≤ x ^ c := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card (ι × ι) = m := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (m.factorial : ℝ) (one_lt_two (α := ℝ))
  refine ⟨k + (k + (k + 2) * m + 1) + 1, fun r b b' x hr hx hb hb' h => ?_⟩
  rw [hm] at hr
  have x1 := one_le_two.trans hx
  have w456038 := hk.le.trans (pow_le_pow_left₀ zero_le_two hx k)
  have w475049 := (Nat.cast_le.2 m.self_le_factorial).trans w456038
  let G : Matrix (Fin r) (Fin r) ℤ := of fun i j => (b i * b' j).trace
  have e : ∀ y, v054334 b (Fintype.linearCombination ℤ b' y) = G *ᵥ y := fun y => funext fun i => by
    rw [Fintype.linearCombination_apply, map_sum, Finset.sum_apply]
    exact sum_congr rfl fun j _ => by rw [map_smul, mul_comm]; rfl
  have tb : ∀ k' (w : Matrix ι ι ℤ), (∀ i j, |(w i j : ℝ)| ≤ x) → |((b k' * w).trace : ℝ)| ≤ x ^ (k + 2) :=
    fun k' w hw => by
      have := w035924 (fun p : ι × ι => hb k' p.1 p.2) fun p : ι × ι => hw p.2 p.1
      rw [Fintype.sum_prod_type, hm] at this
      exact this.trans (by rw [pow_add, sq]; gcongr)
  have w271599 : ∀ A : Matrix (Fin r) (Fin r) ℤ, (∀ i j, |(A i j : ℝ)| ≤ x ^ (k + 2)) →
      |(A.det : ℝ)| ≤ x ^ (k + (k + 2) * m) := fun A hA => by
    rw [Int.cast_det]
    refine (det_le (abv := AbsoluteValue.abs) hA).trans ?_
    rw [Fintype.card_fin, nsmul_eq_mul, pow_add _ k (_ * _), pow_mul]
    exact mul_le_mul ((Nat.cast_le.2 (Nat.factorial_le hr)).trans w456038)
      (pow_le_pow_right₀ (one_le_pow₀ x1) hr) (by positivity) (by positivity)
  have d1 := w271599 G fun i j => tb i _ (hb' j)
  refine ⟨G.det, cramer G, fun h0 => (exists_mulVec_eq_zero_iff.2 h0).elim fun y hy =>
    hy.1 (h y ((e y).trans hy.2)), d1.trans (pow_le_pow_right₀ x1 (by omega)),
    fun y => (e _).trans (mulVec_cramer G y), fun p q i j => ?_⟩
  have s1 : ∀ i j, |((single p q 1 : Matrix ι ι ℤ) i j : ℝ)| ≤ 1 := fun i j => by
    rw [single_apply]; split_ifs <;> simp
  have d2 := w035924 (fun l => w271599 (G.updateCol l (v054334 b (single p q 1))) fun i j => by
    rw [updateCol_apply]
    split_ifs
    exacts [tb i _ fun i j => (s1 i j).trans x1, tb i _ (hb' j)]) fun l => hb' l i j
  rw [Matrix.sub_apply, Int.cast_sub, Fintype.linearCombination_apply, Matrix.sum_apply, pow_succ]
  refine (abs_sub _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hx (by positivity)))
  rw [mul_two, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, abs_mul]
  refine add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (s1 i j)).trans
    (d1.trans (pow_le_pow_right₀ x1 (by omega)))) (d2.trans ?_)
  rw [pow_add _ k (_ + 1), pow_succ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 hr).trans w475049) (by positivity)

theorem w617143 : w970999 := fun ι _ _ => by
  obtain ⟨c, H⟩ := v376252 (ι := ι)
  refine ⟨c, fun U X hX h => ?_⟩
  obtain ⟨f, f1, f2, w207706⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ
    {x | x ∈ (U : Set (Matrix ι ι ℚ)) ∧ ∃ z : Matrix ι ι ℤ, x = w277309 z ∧ ∀ i j, (|z i j| : ℝ) ≤ X}
  choose m b e hb using f1
  rw [v721114, ← f2] at h
  have hr := w207706.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_matrix, Module.finrank_self, mul_one, ← Fintype.card_prod] at hr
  replace hb := fun k i j => (hb k i j).trans (le_add_of_nonneg_right zero_le_two)
  have w456038 : ∀ w, w277309 w ∈ w065835 (U : Set (Matrix ι ι ℚ)) ↔ v054334 b w = 0 := fun w =>
    have : ∀ i, (w277309 w * f i).trace = 0 ↔ v054334 b w i = 0 := fun i => by
      rw [e, w023601, Int.cast_eq_zero, trace_mul_comm]; rfl
    ⟨fun h => funext fun i => (this i).1 (h _ (m i)), fun h' y hy => w418647
      (Set.forall_mem_range.2 fun i => (this i).2 (congrFun h' i)) (h hy)⟩
  have w475049 : ∀ y, w277309 (Fintype.linearCombination ℤ b y) = ∑ i, (y i : ℚ) • f i := fun y => by
    change w954871 _ = _
    simp only [Fintype.linearCombination_apply, map_sum, map_smul, e, Int.cast_smul_eq_zsmul]
    rfl
  have w303567 : ∀ y, w277309 (Fintype.linearCombination ℤ b y) ∈ U := fun y =>
    w475049 y ▸ U.sum_mem fun i _ => U.smul_mem _ (m i)
  have w824431 : ∀ y, w277309 (Fintype.linearCombination ℤ b y) = 0 → y = 0 := fun y h => funext fun i =>
    Int.cast_eq_zero.1 (Fintype.linearIndependent_iff.1 w207706 _ ((w475049 y).symm.trans h) i)
  refine ⟨fun x hx => ?_, fun nd => ?_⟩
  · obtain ⟨D, F, w109557, -, h1, h2⟩ := H _ b (fun k => (b k)ᵀ) _ hr (le_add_of_nonneg_left hX) hb
      (fun k i j => hb k j i) fun y h => w824431 y (trace_conjTranspose_mul_self_eq_zero_iff.1 (by
        have := (w456038 _).2 h _ (w303567 y)
        rwa [show Fintype.linearCombination ℤ (fun k => (b k)ᵀ) y = (Fintype.linearCombination ℤ b y)ᵀ by
          simp only [Fintype.linearCombination_apply, transpose_sum, transpose_smul]] at this))
    obtain ⟨s, z, s0, e⟩ := v563462 x
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : Matrix ι ι ℤ →ₗ[ℤ] Matrix ι ι ℤ, ∀ w, Φ w =
        D • w - Fintype.linearCombination ℤ (fun k => (b k)ᵀ) (F (v054334 b w)) :=
      ⟨D • LinearMap.id - Fintype.linearCombination ℤ (fun k => (b k)ᵀ) ∘ₗ F ∘ₗ v054334 b, fun _ => rfl⟩
    have : w954871 (Φ z) = (D : ℚ) • (s : ℚ) • x := by
      rw [hΦ, (w456038 z).1 fun y hy => by rw [e, smul_mul_assoc, trace_smul, hx y hy, smul_zero], map_zero,
        map_zero, sub_zero, map_smul, ← e, Int.cast_smul_eq_zsmul]
      rfl
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ s0, ← Submodule.smul_mem_iff _
      (show (D : ℚ) ≠ 0 from Int.cast_ne_zero.2 w109557), ← this, ← v719382 z, map_sum, map_sum]
    refine sum_mem fun q _ => ?_
    rw [map_smul, map_smul]
    refine zsmul_mem (Submodule.subset_span ?_) _
    exact ⟨(w456038 (Φ _)).2 (by rw [hΦ, map_sub, h1, map_smul, sub_self]), Φ _, rfl, by
      rw [hΦ]; exact h2 q.1 q.2⟩
  · obtain ⟨D, F, w109557, h0, h1, -⟩ := H _ b b _ hr (le_add_of_nonneg_left hX) hb hb fun y h =>
      w824431 y (nd _ (w303567 y) ((w456038 _).2 h))
    refine ⟨D.natAbs, ⟨Int.natAbs_pos.2 w109557, fun A => ⟨_, w303567 (F (v054334 b (D.sign • A))), ?_⟩⟩, by
      rwa [Nat.cast_natAbs, Int.cast_abs]⟩
    have := (w456038 (D • D.sign • A - Fintype.linearCombination ℤ b (F (v054334 b (D.sign • A))))).2 (by
      rw [map_sub, h1, map_smul _ D, sub_self])
    change w954871 _ ∈ _ at this
    rwa [map_sub, smul_smul, Int.mul_sign_self, map_smul, ← Int.cast_smul_eq_zsmul ℚ,
      Int.cast_natCast] at this

theorem up {x y : ℝ} {a : ℕ} (hx : 2 ≤ x) (h0 : 0 ≤ y) (h : y ≤ x ^ a) (c : ℕ) :
    (y + 2) ^ c ≤ x ^ ((a + 2) * c) := by
  rw [pow_mul, pow_add]
  have := one_le_pow₀ (n := a) (one_le_two.trans hx)
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two hx 2) (zero_le_one.trans this)
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem w020316 (r : w588463) (z : w970999) : w749787 := fun ι _ _ => by
  obtain ⟨c, H⟩ := z ι
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Fintype.card ι * 2 : ℝ) (one_lt_two (α := ℝ))
  have w097175 : ∀ (U : Set (Matrix ι ι ℚ)) X Y, X ≤ Y → v721114 U X → v721114 U Y := fun U X Y h s x hx =>
    Submodule.span_mono (by
      rintro _ ⟨h1, z, h2, h3⟩; exact ⟨h1, z, h2, fun i j => (h3 i j).trans h⟩) (s hx)
  refine ⟨(k + (c + 1) + 2) * c, fun X hX => ?_⟩
  have w838305 : 2 ≤ X + 2 := le_add_of_nonneg_left hX
  have x1 := one_le_two.trans w838305
  have ker : ∀ (S : Set (Matrix ι ι ℤ)) (W : Set (Matrix ι ι ℚ)),
      (∀ z ∈ S, ∀ i j, |(z i j : ℝ)| ≤ (X + 2) ^ (k + (c + 1))) →
      (∀ x, x ∈ W ↔ ∀ z ∈ S, (x * w277309 z).trace = 0) → v721114 W ((X + 2) ^ ((k + (c + 1) + 2) * c)) :=
    fun S W h1 h2 => by
      convert w097175 _ _ _ (up w838305 (by positivity) le_rfl c) (H (Submodule.span ℚ (w277309 '' S)) _ (by positivity)
        (Submodule.span_mono (Set.forall_mem_image.2 fun z hz =>
          ⟨Submodule.subset_span ⟨z, hz, rfl⟩, z, rfl, h1 z hz⟩))).1 using 1
      exact Set.ext fun x => (h2 x).trans ⟨fun h y hy => w418647 (Set.forall_mem_image.2 h) hy,
        fun h z hz => h _ (Submodule.subset_span ⟨z, hz, rfl⟩)⟩
  have two : ∀ {s t : ℤ}, |(s : ℝ)| ≤ Fintype.card ι * ((X + 2) * (X + 2) ^ c) →
      |(t : ℝ)| ≤ Fintype.card ι * ((X + 2) ^ c * (X + 2)) → |((s - t : ℤ) : ℝ)| ≤ (X + 2) ^ (k + (c + 1)) :=
    fun h1 h2 => by
      rw [Int.cast_sub, pow_add, pow_succ]
      refine (abs_sub _ _).trans ((add_le_add h1 h2).trans (le_trans (le_of_eq (by ring))
        (mul_le_mul_of_nonneg_right (hk.le.trans (pow_le_pow_left₀ zero_le_two w838305 k)) (by positivity))))
  let gen := fun (U : Set (Matrix ι ι ℚ)) (Y : ℝ) =>
    {z : Matrix ι ι ℤ | w277309 z ∈ U ∧ ∀ i j, |(z i j : ℝ)| ≤ Y}
  have mem : ∀ U : Submodule ℚ (Matrix ι ι ℚ), v721114 (U : Set (Matrix ι ι ℚ)) X → ∀ x, x ∈ U ↔
      ∀ z ∈ gen (w065835 U) ((X + 2) ^ c), (x * w277309 z).trace = 0 := fun U s x =>
    ⟨fun h z hz => (trace_mul_comm _ _).trans (hz.1 x h), fun h => (r ι U).1.subset fun y hy => w418647 (by
      rintro _ ⟨h1, z, rfl, h2⟩; exact h z ⟨h1, h2⟩) ((H U X hX s).1 hy)⟩
  have w622489 : ∀ a b c d : Matrix ι ι ℤ, w277309 (a * b - c * d) = w277309 a * w277309 b - w277309 c * w277309 d := fun a b c d => by
    ext; simp [w277309, mul_apply]
  refine ⟨(w097175 · X), fun E hE => ker (Set.range fun p : ι × ι => single p.2 p.1 1 * E -
    single p.1 p.2 (-1) * Eᵀ) _ (Set.forall_mem_range.2 fun p i j => ?_) fun x => ?_, fun U U' s s' =>
    ⟨SetLike.coe_subset_coe.2 (sup_le (fun x hx => Submodule.span_mono (fun _ h => ?_) (s hx))
      fun x hx => Submodule.span_mono (fun _ h => ?_) (s' hx)),
    ker (gen (w065835 U) ((X + 2) ^ c) ∪ gen (w065835 U') ((X + 2) ^ c)) _ (fun z hz i j =>
      (hz.elim (·.2 i j) (·.2 i j)).trans (pow_le_pow_right₀ x1 (by omega))) fun x =>
      (and_congr (mem U s x) (mem U' s' x)).trans forall₂_or_left.symm,
    ker (Set.image2 (fun y z => y * z - z * y) (gen U X) (gen (w065835 U') ((X + 2) ^ c))) _
      (Set.forall_mem_image2.2 fun y hy z hz i j => ?_) fun x => ?_⟩⟩
  · have s1 : ∀ (p q : ι) (t : ℤ), |(t : ℝ)| ≤ 1 → ∀ i j, |((single p q t : Matrix ι ι ℤ) i j : ℝ)| ≤ 1 :=
      fun p q t h i j => by rw [single_apply]; split_ifs <;> simp [h]
    have s2 : ∀ i j, |(E i j : ℝ)| ≤ 1 := fun i j => by exact_mod_cast hE.2 i j
    exact two (w035924 (fun l => (s1 _ _ _ (by simp) i l).trans x1) fun l => (s2 l j).trans (one_le_pow₀ x1))
      (w035924 (fun l => (s1 _ _ _ (by simp) i l).trans (one_le_pow₀ x1)) fun l => (s2 j l).trans x1)
  · rw [Set.forall_mem_range, Prod.forall]
    refine Matrix.ext_iff.symm.trans (forall₂_congr fun i j => Eq.congr ?_ rfl)
    have w846178 : ∀ (i j : ι) (t : ℤ), w277309 (single i j t) = single i j (t : ℚ) := fun i j t =>
      Matrix.map_single i j t (Int.castRingHom ℚ)
    rw [w622489, w846178, w846178, trace_mul_comm, sub_mul, trace_sub, mul_assoc, mul_assoc, trace_single_mul,
      trace_single_mul, show w277309 Eᵀ * x = (xᵀ * w277309 E)ᵀ from (transpose_mul xᵀ _).symm, transpose_apply]
    simp [add_comm]
  · exact ⟨Submodule.mem_sup_left h.1, h.2⟩
  · exact ⟨Submodule.mem_sup_right h.1, h.2⟩
  · have := fun i j => (hy.2 i j).trans (le_add_of_nonneg_right zero_le_two)
    exact two (w035924 (this i) fun l => hz.2 l j) (w035924 (hz.2 i) fun l => this l j)
  · have : ∀ y z : Matrix ι ι ℤ, (x * w277309 (y * z - z * y)).trace = ((x * w277309 y - w277309 y * x) * w277309 z).trace :=
      fun y z => by
        rw [w622489, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc (w277309 y), trace_mul_comm (w277309 y), mul_assoc,
          mul_assoc]
    simp only [Set.forall_mem_image2, this, ← mem U' s']
    exact ⟨fun h y hy => h _ hy.1, fun h y hy => (Submodule.span_le (p := U'.comap (LinearMap.mulLeft ℚ x -
      LinearMap.mulRight ℚ x))).2 (by rintro _ ⟨h1, z, rfl, h2⟩; exact h z ⟨h1, h2⟩) (s hy)⟩

end w230523.Z
