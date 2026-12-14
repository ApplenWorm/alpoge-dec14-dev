import P.M04114

noncomputable section

namespace w439130.w376741

open w439130.w057554
open Classical w439130.w469703

namespace w793890

theorem w092260 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : w553964 γ = w553964 γ')
    (ho : w875373 γ = w875373 γ') : γ = γ' := by
  rw [← WithZero.coe_unzero h, ← WithZero.coe_unzero h']
  congr 1
  unfold w553964 at hl
  unfold w875373 at ho
  simp only [h, h', ↓reduceDIte] at hl ho
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (neg_inj.mp ho)

theorem w172757 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) : S.w d 2 = S.w579066 2 := by
  by_cases h2 : (2 : F) = 0
  · rw [h2, map_zero, map_zero]
  · apply w092260 ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
    · exact S.size d 2
    · rw [S.w342915]
      have h := S.const d 2
      rwa [map_ofNat] at h

theorem w293727 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) : w875373 (S.w d 2) = 0 := by
  rw [w172757, S.w342915]

theorem w038905 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (ζ : F) : (2 : F) ∈ w982453 D δ a ζ := by
  have h0 : 0 < (w083519 D δ a ζ).length := by simp [w083519]
  refine ⟨fun i => if i = ⟨0, h0⟩ then 1 else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs <;> simp
  · rw [Fintype.prod_eq_single ⟨0, h0⟩ (fun i hi => by simp [hi])]
    simp [w083519]

theorem w736815 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) (ζ : F) (B : Set F) (C : Complex 2 K F D B fun δ => w982453 D δ a ζ)
    {e e' : Σ x, (C.S x).Dir} (he : C.Edge e e') : (C.S e'.1).w579066 2 = (C.S e.1).w579066 2 := by
  obtain ⟨-, len, -, hg⟩ := C.edge e e' he
  obtain ⟨-, hlg, -⟩ := hg 2 (w038905 _ a ζ)
  rw [← w172757 (C.S e'.1) e'.2, ← w172757 (C.S e.1) e.2]
  by_cases h2 : (2 : F) = 0
  · rw [h2, map_zero, map_zero]
  · apply w092260 ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr h2)
    · rw [hlg, w293727, Int.cast_zero, mul_zero, sub_zero]
    · rw [w293727, w293727]

theorem w037713 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a : Fin 4 → F) (ζ : F) (B : Set F) (C : Complex 2 K F D B fun δ => w982453 D δ a ζ) (x : C.V) :
    (C.S x).w579066 2 = (C.S C.root).w579066 2 := by
  induction C.conn x with
  | refl => rfl
  | tail _ hyz ih =>
    obtain ⟨d, d', he⟩ := hyz
    rw [← ih]
    exact w736815 a ζ B C he

theorem w306353 (m : Multiplicative (ℝ ×ₗ ℤ)) :
    w875373 (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 := by
  simp [w875373]

theorem w211695 (x y : Γ) (hx : w875373 x = 0) (hy : w875373 y = 0) : w875373 (x * y) = 0 := by
  induction x using WithZero.recZeroCoe with
  | zero => simp [w875373]
  | coe m =>
    induction y using WithZero.recZeroCoe with
    | zero => simp [w875373]
    | coe n =>
      rw [← WithZero.coe_mul, w306353]
      rw [w306353] at hx hy
      simp only [toAdd_mul, ofLex_add, Prod.snd_add]
      omega

theorem w388688 (x : Γ) (hx : w875373 x = 0) : w875373 x⁻¹ = 0 := by
  induction x using WithZero.recZeroCoe with
  | zero => simp [w875373]
  | coe m =>
    rw [← WithZero.coe_inv, w306353]
    rw [w306353] at hx
    simp only [toAdd_inv, ofLex_neg, Prod.snd_neg]
    omega

theorem w119030 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ j, w875373 (w (b j)) = 0) : w875373 (e721402 w b) = 0 := by
  unfold e721402 n746359
  rw [div_eq_mul_inv]
  apply w211695
  · rcases max_choice (w (b 0)) (w (b 1)) with h | h <;> rw [h] <;> exact hb _
  · apply w388688
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (b i)
    rw [hi]
    exact hb i

theorem w882853 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (a : Fin 4 → F) (z : K) (hz : w875373 (w (algebraMap K F z)) = 0) (ha : ∀ j, w875373 (w (a j)) = 0)
    (q : Fin 3 × Bool) (j : Fin 4) : w875373 (w (v157470 a (algebraMap K F z) q j)) = 0 := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases j <;>
    simp [v157470, v992182, w002935, w023256, map_mul] <;>
    first | exact ha _ | exact w211695 _ _ hz (ha _)

theorem w684948 (hF : w825791) (hE : w883844) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => w982453 D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : w897359 D a)
    (hm : w103961 K a) (hB : v929462 D a ⊆ B) (x : C.V) (q : Fin 3 × Bool) (d : (C.S x).Dir)
    (hd : w875373 (e721402 ((C.S x).w d) (v157470 a (algebraMap K F z) q)) ≠ 0) :
    ∃ e', C.Edge ⟨x, d⟩ e' := by
  rcases C.kinds x d with h | h | ⟨n, hn, h⟩
  · exact h
  · exfalso
    apply hd
    have h0 := (hF K F D (C.S x) a z 0 hz ha d B hB h).2.2
    apply w119030
    apply w882853
    · exact (C.S x).const d z
    · intro j
      exact h0 (a j) ⟨j, j, Or.inl rfl⟩
  · exfalso
    apply hd
    exact ((hE K F D (C.S x) a z 0 hz ha hm d n hn h).2.2.2 q).1

theorem w066084 {F : Type} [Field F] (v : Valuation F Γ) (x : F) (hx : x ^ 8 = -1) :
    v x = 1 := by
  have h : v x ^ 8 = 1 := by rw [← map_pow, hx, Valuation.map_neg, map_one]
  exact (pow_eq_one_iff_of_nonneg zero_le (by norm_num)).mp h

theorem w715956 {F : Type} [Field F] (v : Valuation F Γ) (a b : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) (hb : ∀ k, v (b k) = v (a (π k))) : n746359 v b = n746359 v a := by
  unfold n746359
  rw [show (fun i => v (b i)) = (fun i => v (a i)) ∘ π from funext hb]
  conv_rhs => rw [← Finset.map_univ_equiv π, Finset.sup_map]
  rfl

theorem w268049 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (a b : Fin 4 → F) (π : Equiv.Perm (Fin 4)) (u : Fin 4 → K)
    (hu : ∀ k, S.w579066 (algebraMap K F (u k)) = 1) (hb : ∀ k, b k = algebraMap K F (u k) * a (π k))
    (w495259 : w492574 S a) : w492574 S b := by
  have w573381 : ∀ k, S.w579066 (b k) = S.w579066 (a (π k)) := fun k => by rw [hb, map_mul, hu, one_mul]
  have hu0 : ∀ k, algebraMap K F (u k) ≠ 0 := fun k h => by
    have := hu k
    rw [h, map_zero] at this
    exact zero_ne_one this
  obtain ⟨i, j, hi, hj⟩ := w495259
  refine ⟨π.symm i, π.symm j, ?_, ?_⟩
  · rw [w573381, Equiv.apply_symm_apply, hi, w715956 _ _ _ π w573381]
  intro c hc
  apply hj (c * u (π.symm i) / u (π.symm j))
  have key : a j / a i - algebraMap K F (c * u (π.symm i) / u (π.symm j)) =
      algebraMap K F (u (π.symm i) / u (π.symm j)) *
        (b (π.symm j) / b (π.symm i) - algebraMap K F c) := by
    rw [hb (π.symm j), hb (π.symm i), Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      mul_div_mul_comm]
    have h1 := hu0 (π.symm i)
    have h2 := hu0 (π.symm j)
    generalize a j / a i = r
    simp only [map_div₀, map_mul]
    field_simp
  rw [key, Valuation.map_mul, map_div₀, Valuation.map_div, hu, hu, div_one, one_mul]
  exact hc

theorem w629867 {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (ha : w897359 D a) (w495259 : w492574 S a)
    (k l : Fin 4) (w794563 : k ≠ l) : max (S.w579066 (a k)) (S.w579066 (a l)) = n746359 S.w579066 a := by
  set w := S.w579066 with hw
  have hle : ∀ m, w (a m) ≤ n746359 w a := fun m =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ m)
  have w595136 : n746359 w a ≠ 0 := by
    intro h
    have := hle 0
    rw [h, le_zero_iff, Valuation.zero_iff] at this
    exact ha.ne 0 this
  obtain ⟨i, j, hi, hj⟩ := w495259
  have hai : a i ≠ 0 := fun h => by rw [h, Valuation.map_zero] at hi; exact w595136 hi.symm
  have hwi : 0 < w (a i) := by rw [hi]; exact zero_lt_iff.mpr w595136
  have hj0 : w (a j) = n746359 w a := by
    by_contra h
    apply hj 0
    rw [map_zero, sub_zero, Valuation.map_div, div_lt_one₀ hwi, hi]
    exact lt_of_le_of_ne (hle j) h
  have hij : i ≠ j := by
    rintro rfl
    apply hj 1
    rw [div_self hai, map_one, sub_self, Valuation.map_zero]
    exact zero_lt_one
  by_contra w713276
  have hlt : max (w (a k)) (w (a l)) < n746359 w a := lt_of_le_of_ne (max_le (hle k) (hle l)) w713276
  have hk : w (a k) < n746359 w a := lt_of_le_of_lt (le_max_left _ _) hlt
  have hl : w (a l) < n746359 w a := lt_of_le_of_lt (le_max_right _ _) hlt
  have hki : k ≠ i := fun h => by rw [h, hi] at hk; exact lt_irrefl _ hk
  have hkj : k ≠ j := fun h => by rw [h, hj0] at hk; exact lt_irrefl _ hk
  have hli : l ≠ i := fun h => by rw [h, hi] at hl; exact lt_irrefl _ hl
  have hlj : l ≠ j := fun h => by rw [h, hj0] at hl; exact lt_irrefl _ hl
  have w220781 : ∀ m, m ≠ i → m ≠ j → w (a m) < n746359 w a := by
    intro m hmi w242643
    have h4 : ∀ i j k l m : Fin 4, k ≠ l → i ≠ j → k ≠ i → k ≠ j → l ≠ i → l ≠ j → m ≠ i →
        m ≠ j → m = k ∨ m = l := by decide
    have : m = k ∨ m = l := h4 i j k l m w794563 hij hki hkj hli hlj hmi w242643
    rcases this with rfl | rfl
    · exact hk
    · exact hl
  let s : Fin 4 → K := ![1, -1, -1, 1]
  have hss : ∀ m, s m * s m = 1 := by intro m; fin_cases m <;> simp [s]
  have w401429 : ∀ m, w (algebraMap K F (s m)) = 1 := by
    intro m; fin_cases m <;> simp [s]
  let f : Fin 4 → F := fun m => algebraMap K F (s m) * (a m / a i) ^ 8
  have hsum : ∑ m, f m = 0 := by
    have h0 : ∑ m, algebraMap K F (s m) * a m ^ 8 = 0 := by
      simp only [Fin.sum_univ_four, s]
      simp
      linear_combination ha.eq
    have : ∑ m, f m = (∑ m, algebraMap K F (s m) * a m ^ 8) / a i ^ 8 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [f]
      rw [div_pow, mul_div_assoc]
    rw [this, h0, zero_div]
  have w740289 : w (∑ m ∈ (Finset.univ.erase i).erase j, f m) < 1 := by
    apply Valuation.map_sum_lt _ one_ne_zero
    intro m hm
    have w242643 := Finset.ne_of_mem_erase hm
    have hmi := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm)
    simp only [f]
    rw [Valuation.map_mul, w401429, one_mul, Valuation.map_pow, Valuation.map_div]
    apply pow_lt_one₀ zero_le _ (by norm_num)
    rw [div_lt_one₀ hwi, hi]
    exact w220781 m hmi w242643
  have hsplit : f i + (f j + ∑ m ∈ (Finset.univ.erase i).erase j, f m) = 0 := by
    rw [Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    exact hsum
  set r := a j / a i with hr
  have hfi : f i = algebraMap K F (s i) := by simp only [f]; rw [div_self hai, one_pow, mul_one]
  have htop : w (r ^ 8 + algebraMap K F (s i * s j)) < 1 := by
    have e : r ^ 8 + algebraMap K F (s i * s j) =
        -(algebraMap K F (s j) * ∑ m ∈ (Finset.univ.erase i).erase j, f m) := by
      have hj2 : algebraMap K F (s j) * algebraMap K F (s j) = 1 := by
        rw [← map_mul, hss, map_one]
      rw [hfi] at hsplit
      simp only [f] at hsplit
      rw [map_mul]
      linear_combination (algebraMap K F (s j)) * hsplit - r ^ 8 * hj2
    rw [e, Valuation.map_neg, Valuation.map_mul, w401429, one_mul]
    exact w740289
  let P : Polynomial K := Polynomial.X ^ 8 + Polynomial.C (s i * s j)
  have hP : P.Monic := Polynomial.monic_X_pow_add_C _ (by norm_num)
  have hPs : P = (P.roots.map fun x => Polynomial.X - Polynomial.C x).prod :=
    (IsAlgClosed.splits P).eq_prod_roots_of_monic hP
  have w000881 : Polynomial.aeval r P = ((P.roots.map fun x => r - algebraMap K F x)).prod := by
    conv_lhs => rw [hPs]
    rw [map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun x _ => ?_
    simp
  have w699822 : Polynomial.aeval r P = r ^ 8 + algebraMap K F (s i * s j) := by simp [P]
  have w112245 : 1 ≤ w (Polynomial.aeval r P) := by
    rw [w000881, map_multiset_prod, Multiset.map_map]
    apply Multiset.one_le_prod_map
    intro x _
    exact not_lt.mp (hj x)
  rw [w699822] at w112245
  exact absurd htop (not_lt.mpr w112245)

theorem w312398 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : w897359 D a)
    (q : Fin 3 × Bool) (w495259 : w492574 S a) :
    w492574 S (v157470 a (algebraMap K F z) q) ∧ v081207 S.w579066 (v157470 a (algebraMap K F z) q) = 1 := by
  have hζ : S.w579066 (algebraMap K F z) = 1 :=
    w066084 _ _ (by rw [← map_pow, hz, map_neg, map_one])
  obtain ⟨π, u, hu, hb⟩ : ∃ (π : Equiv.Perm (Fin 4)) (u : Fin 4 → K),
      (∀ k, S.w579066 (algebraMap K F (u k)) = 1) ∧
        ∀ k, v157470 a (algebraMap K F z) q k = algebraMap K F (u k) * a (π k) := by
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨1, 1, fun k => by simp, fun k => by simp [v157470, v992182, w002935]⟩
    · exact ⟨⟨![2, 3, 0, 1], ![2, 3, 0, 1], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, 1, fun k => by simp,
        fun k => by fin_cases k <;> simp [v157470, v992182, w002935, w023256]⟩
    · exact ⟨⟨![0, 2, 1, 3], ![0, 2, 1, 3], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, 1, fun k => by simp,
        fun k => by fin_cases k <;> simp [v157470, v992182, w002935]⟩
    · exact ⟨⟨![1, 3, 0, 2], ![2, 0, 3, 1], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, 1, fun k => by simp,
        fun k => by fin_cases k <;> simp [v157470, v992182, w002935, w023256]⟩
    · exact ⟨⟨![0, 3, 2, 1], ![0, 3, 2, 1], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, ![1, z, 1, z], fun k => by fin_cases k <;> simp [hζ],
        fun k => by fin_cases k <;> simp [v157470, v992182, w002935]⟩
    · exact ⟨⟨![2, 1, 0, 3], ![2, 1, 0, 3], (by decide : ∀ x : Fin 4, _),
        (by decide : ∀ x : Fin 4, _)⟩, ![1, z, 1, z], fun k => by fin_cases k <;> simp [hζ],
        fun k => by fin_cases k <;> simp [v157470, v992182, w002935, w023256]⟩
  refine ⟨w268049 S a _ π u hu hb w495259, ?_⟩
  have w573381 : ∀ k, S.w579066 (v157470 a (algebraMap K F z) q k) = S.w579066 (a (π k)) := fun k => by
    rw [hb, map_mul, hu, one_mul]
  have hN : n746359 S.w579066 a ≠ 0 := by
    intro h
    have := Finset.le_sup (f := fun i => S.w579066 (a i)) (Finset.mem_univ 0)
    change S.w579066 (a 0) ≤ n746359 S.w579066 a at this
    rw [h, le_zero_iff, Valuation.zero_iff] at this
    exact ha.ne 0 this
  unfold v081207
  simp only [w573381]
  rw [w715956 _ _ _ π w573381,
    w629867 S a ha w495259 _ _ (π.injective.ne (by decide)),
    w629867 S a ha w495259 _ _ (π.injective.ne (by decide)), min_self, div_self hN]

theorem w147791 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    n746359 w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem w638174 {F : Type} [Field F] (w : Valuation F Γ) (g h : F) (M : Γ)
    (hM : max (w g) (w h) = M) (hlt : w (g ^ 8 - h ^ 8) < M ^ 8) : w g = w h := by
  by_contra w713276
  rcases lt_or_gt_of_ne w713276 with h1 | h1
  · have w376869 : w (g ^ 8) < w (h ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h1 zero_le (by norm_num)
    rw [w.map_sub_eq_of_lt_right w376869, map_pow, ← hM, max_eq_right h1.le] at hlt
    exact lt_irrefl _ hlt
  · have w376869 : w (h ^ 8) < w (g ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h1 zero_le (by norm_num)
    rw [w.map_sub_eq_of_lt_left w376869, map_pow, ← hM, max_eq_left h1.le] at hlt
    exact lt_irrefl _ hlt

theorem w053101 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (b : Fin 4 → F) (X L : Γ) (hb : w897359 D b) (hF : Flat S b X) (hS : w783729 S b L)
    (hem : e721402 S.w579066 b < 1) (hN : ¬ w623087 S.w579066 b) (hX : X = S.w579066 2 * e721402 S.w579066 b ^ 4 * L ^ 2) :
    S.w579066 (b 0) = S.w579066 (b 1) ∧ S.w579066 (b 2) = n746359 S.w579066 b ∧ S.w579066 (b 3) = n746359 S.w579066 b ∧
      S.w579066 (v132842 D b 0 1) ≤ S.w579066 4 * e721402 S.w579066 b ^ 2 * f670928 D S.w579066 b * n746359 S.w579066 b ^ 2 := by
  have hA := w147791 S.w579066 b
  have w713276 : ∀ i, S.w579066 (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hb.ne i)
  have w671926 : 0 < n746359 S.w579066 b :=
    lt_of_lt_of_le (zero_lt_iff.2 (w713276 0)) (by rw [hA]; exact le_max_of_le_left (le_max_left _ _))
  have w646646 : 0 < max (S.w579066 (b 0)) (S.w579066 (b 1)) :=
    lt_of_lt_of_le (zero_lt_iff.2 (w713276 0)) (le_max_left _ _)
  have w859066 : e721402 S.w579066 b = max (S.w579066 (b 0)) (S.w579066 (b 1)) / n746359 S.w579066 b := rfl
  have w091560 : max (S.w579066 (b 0)) (S.w579066 (b 1)) < n746359 S.w579066 b := by
    have h := hem
    rwa [w859066, div_lt_iff₀ w671926, one_mul] at h
  have w485272 : max (S.w579066 (b 2)) (S.w579066 (b 3)) = n746359 S.w579066 b := by
    rcases le_max_iff.1 (le_of_eq hA) with h | h
    · exact absurd h (not_le.2 w091560)
    · exact le_antisymm (by rw [hA]; exact le_max_right _ _) h
  have w890153 : v081207 S.w579066 b = e721402 S.w579066 b := by
    unfold v081207
    rw [w485272, min_eq_left w091560.le, w859066]
  have he0 : e721402 S.w579066 b ≠ 0 := div_ne_zero w646646.ne' w671926.ne'
  have w396641 : S.w579066 (v132842 D b 0 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (hb.w727026 0 1 (by decide))
  have w371983 : f670928 D S.w579066 b ≠ 0 := by
    unfold f670928
    refine div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 w396641) ?_)) (pow_ne_zero _ w671926.ne')
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D b q.1 q.2))
      (Finset.mem_univ (0, 1))
  have hp : f670928 D S.w579066 b = L * e721402 S.w579066 b := by
    have h := hS.1
    unfold v688224 at h
    rw [w890153] at h
    exact (div_eq_iff he0).1 h
  have hXe : X = S.w579066 2 * (e721402 S.w579066 b * f670928 D S.w579066 b) ^ 2 := by
    rw [hX, hp]
    simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  have h4 : S.w579066 4 = S.w579066 2 * S.w579066 2 := by
    rw [← map_mul]
    norm_num
  have w503105 : S.w579066 2 < 1 := by simpa using S.small
  obtain ⟨-, -, ⟨⟨s, w489504, hz2, w830813⟩, -⟩, -⟩ := hF
  cases s with
  | true =>
    exfalso
    have hac : w023256 (w023256 b) = b := by
      funext i
      fin_cases i <;> rfl
    have w504810 : e721402 S.w579066 (w023256 b) = 1 := by
      unfold e721402
      have w860182 : n746359 S.w579066 (w023256 b) = n746359 S.w579066 b := by
        rw [w147791, hA]
        simp [w023256, max_comm]
      rw [w860182]
      simp only [w023256]
      simp [w485272, w671926.ne']
    unfold v992182 w022940 at w489504
    simp only [ite_true, w504810, lt_irrefl, ite_false] at w489504
    rw [hac] at w489504
    exact absurd w489504.1 (ne_of_lt hem)
  | false =>
    have w718680 : v992182 false b = b := rfl
    rw [w718680] at w489504 hz2 w830813
    have hbe : S.w579066 (v641011 b) ≤ max (S.w579066 (b 0)) (S.w579066 (b 1)) ^ 8 := by
      unfold v641011
      refine Valuation.map_sub_le _ ?_ ?_ <;> rw [map_pow] <;>
        exact pow_le_pow_left₀ zero_le (by simp) 8
    have hQ : 0 < f670928 D S.w579066 b ^ 4 * e721402 S.w579066 b ^ 4 :=
      zero_lt_iff.2 (mul_ne_zero (pow_ne_zero _ w371983) (pow_ne_zero _ he0))
    have hnb : o097893 S.w579066 b ≠ e721402 S.w579066 b ^ 8 := by
      intro h
      have hmax : max (o097893 S.w579066 b) (S.w579066 4 * e721402 S.w579066 b ^ 8) = e721402 S.w579066 b ^ 8 := by
        rw [h]
        refine max_eq_left (mul_le_of_le_one_left zero_le ?_)
        rw [h4]
        exact mul_le_one' w503105.le w503105.le
      have hpos : p531163 D S.w579066 b = f670928 D S.w579066 b ^ 4 * e721402 S.w579066 b ^ 4 := by
        unfold p531163
        rw [hmax, h, div_eq_iff (mul_ne_zero (pow_ne_zero _ he0) (pow_ne_zero _ he0))]
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
      have hle : p531163 D S.w579066 b ≤ X ^ 2 := by
        rw [← hz2]
        unfold w211410
        exact le_max_of_le_left (le_max_right _ _)
      have hX2 : X ^ 2 = S.w579066 2 * (S.w579066 2 * (f670928 D S.w579066 b ^ 4 * e721402 S.w579066 b ^ 4)) := by
        rw [hXe]
        simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
      rw [hpos, hX2] at hle
      have h1 := mul_lt_of_lt_one_left hQ w503105
      have h2 := mul_le_of_le_one_left (zero_le (a := S.w579066 2 * (f670928 D S.w579066 b ^ 4 * e721402 S.w579066 b ^ 4)))
        w503105.le
      exact absurd (hle.trans h2) (not_le.2 h1)
    have hlt : S.w579066 (v641011 b) < max (S.w579066 (b 0)) (S.w579066 (b 1)) ^ 8 := by
      refine lt_of_le_of_ne hbe fun h => hnb ?_
      unfold o097893
      rw [h, w859066, div_pow]
    have w254759 : S.w579066 (b 0) = S.w579066 (b 1) := w638174 S.w579066 (b 0) (b 1) _ rfl hlt
    have w026128 : v641011 b = b 2 ^ 8 - b 3 ^ 8 := by
      unfold v641011
      linear_combination hb.eq
    have w820277 : S.w579066 (b 2 ^ 8 - b 3 ^ 8) < n746359 S.w579066 b ^ 8 := by
      rw [← w026128]
      exact hlt.trans (pow_lt_pow_left₀ w091560 zero_le (by norm_num))
    have h23 : S.w579066 (b 2) = S.w579066 (b 3) := w638174 S.w579066 (b 2) (b 3) _ w485272 w820277
    have h2 : S.w579066 (b 2) = n746359 S.w579066 b := by rw [← w485272, ← h23, max_self]
    refine ⟨w254759, h2, h23 ▸ h2, ?_⟩
    have w645042 : o153732 D S.w579066 b * f670928 D S.w579066 b ≤ S.w579066 2 * X := by
      unfold w359541 at w830813
      split_ifs at w830813 with hc
      · exact w830813
      · exact absurd (by rw [hz2, hXe]) hc
    have hnn : o153732 D S.w579066 b ≤ S.w579066 4 * e721402 S.w579066 b ^ 2 * f670928 D S.w579066 b := by
      refine le_of_mul_le_mul_right (w645042.trans (le_of_eq ?_)) (zero_lt_iff.2 w371983)
      rw [hXe, h4]
      simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
    have hA2 : 0 < n746359 S.w579066 b ^ 2 := pow_pos w671926 2
    have w618899 : S.w579066 (v132842 D b 0 1) ≤ o153732 D S.w579066 b * n746359 S.w579066 b ^ 2 := by
      rw [← div_le_iff₀ hA2]
      exact div_le_div_of_nonneg_right (le_max_left _ _) zero_le
    exact w618899.trans (mul_le_mul_of_nonneg_right hnn zero_le)

theorem w192029 {F : Type} [Field F] (w : Valuation F Γ) {c x y : F} {B : Γ}
    (hc : c ≠ 0) (hxy : c * x = y) (hy : w y ≤ w c * B) : w x ≤ B := by
  have hc0 : 0 < w c := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hc)
  rw [← hxy, map_mul] at hy
  exact (mul_le_mul_iff_right₀ hc0).1 hy

theorem w306114 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (8 : F) ≠ 0 := by
  have := (algebraMap K F).injective.ne (show (8 : K) ≠ 0 by norm_num)
  rwa [map_ofNat, map_zero] at this

theorem w890572 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : w897359 D b) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h := congrArg D hb.eq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  apply mul_left_cancel₀ (w306114 (K := K) (F := F))
  linear_combination h

theorem w302734 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : w897359 D b) (κ : K) :
    D (v641011 b / b 3 ^ 8) / (v641011 b / b 3 ^ 8) - algebraMap K F (8 * κ) =
      8 * (lam D b - algebraMap K F κ) - 8 * (b 0 ^ 7 * v132842 D b 0 1 / (b 1 * v641011 b)) := by
  have w713276 := hb.ne
  have hbe : v641011 b ≠ 0 := sub_ne_zero.2 hb.off.1
  have hD : D (v641011 b) = 8 * b 0 ^ 7 * D (b 0) - 8 * b 1 ^ 7 * D (b 1) := by
    simp only [v641011, map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have w453659 : D (b 3 ^ 8) = 8 * b 3 ^ 7 * D (b 3) := by
    simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have h0 := w713276 0
  have h1 := w713276 1
  have h3 := w713276 3
  rw [Derivation.leibniz_div, hD, w453659, map_mul, map_ofNat]
  simp only [smul_eq_mul, lam, v132842]
  field_simp
  unfold v641011
  ring

theorem w804267 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (b : Fin 4 → F) (L : Γ) (hb : w897359 D b) (hS : w783729 S b L) (hem : e721402 S.w579066 b < 1)
    (hN : ¬ w623087 S.w579066 b) (w254759 : S.w579066 (b 0) = S.w579066 (b 1)) (h2 : S.w579066 (b 2) = n746359 S.w579066 b)
    (h3 : S.w579066 (b 3) = n746359 S.w579066 b)
    (hp : S.w579066 (v132842 D b 0 1) ≤ S.w579066 4 * e721402 S.w579066 b ^ 2 * f670928 D S.w579066 b * n746359 S.w579066 b ^ 2) :
    ∃ κ : K, S.w579066 (lam D b - algebraMap K F κ) < S.w579066 (algebraMap K F κ) ∧
      S.w579066 (D (v641011 b / b 3 ^ 8) / (v641011 b / b 3 ^ 8) - algebraMap K F (8 * κ)) <
        S.w579066 (algebraMap K F (8 * κ)) := by
  obtain ⟨κ, hκ⟩ := hS.2.2 w254759 (h2.trans h3.symm)
  refine ⟨κ, hκ, ?_⟩
  have w713276 := hb.ne
  have hbe : v641011 b ≠ 0 := sub_ne_zero.2 hb.off.1
  have hpos : ∀ i, 0 < S.w579066 (b i) := fun i => zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (w713276 i))
  have hlk : S.w579066 (lam D b) = S.w579066 (algebraMap K F κ) := Valuation.map_eq_of_sub_lt _ hκ
  have w498617 : 0 < S.w579066 (algebraMap K F κ) := lt_of_le_of_lt zero_le hκ
  set w := S.w579066 with hw
  set N := n746359 w b with w902749
  set m := w (b 0) with w358442
  set E := f670928 D w b with w730890
  set T := max (w (lam D b)) E with w954161
  have w595136 : 0 < N := h2 ▸ hpos 2
  have hm0 : 0 < m := hpos 0
  have w747439 : e721402 w b = m / N := by
    unfold e721402
    rw [← w254759, max_self]
  have hmN : m < N := by
    have := hem
    rwa [w747439, div_lt_one₀ w595136] at this
  have w651144 : m ≤ N := hmN.le
  have w890153 : v081207 w b = m / N := by
    unfold v081207
    rw [← w254759, max_self, h2, h3, max_self, min_eq_left w651144]
  have hnb : w 4 * m ^ 8 ≤ w (v641011 b) := by
    simp only [w623087, o097893, not_lt] at hN
    rw [w890153, div_pow, le_div_iff₀ (pow_pos w595136 8), mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 8 w595136.ne')] at hN
    exact hN
  have w848036 : w (v132842 D b 0 1) ≤ w 4 * m ^ 2 * E := by
    refine hp.trans (le_of_eq ?_)
    rw [w747439, div_pow, div_eq_mul_inv]
    calc w 4 * (m ^ 2 * (N ^ 2)⁻¹) * E * N ^ 2 = w 4 * m ^ 2 * E * ((N ^ 2)⁻¹ * N ^ 2) := by
          ac_rfl
      _ = w 4 * m ^ 2 * E := by rw [inv_mul_cancel₀ (pow_ne_zero 2 w595136.ne'), mul_one]
  have w336380 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    exact mul_le_one' S.small.le S.small.le
  have w180663 : w (lam D b) ≤ T := le_max_left _ _
  have w460386 : E ≤ T := le_max_right _ _
  have w856279 : w (v641011 b) ≤ m ^ 8 := by
    unfold v641011
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_pow]
    · rw [map_pow, ← w254759]
  have w214119 : w (v132842 D b 0 1) ≤ m * N * T := by
    refine w848036.trans ?_
    calc w 4 * m ^ 2 * E ≤ 1 * (m * N) * T := by
          rw [sq]
          gcongr
      _ = m * N * T := by rw [one_mul]
  have w647713 : N * w (v132842 D b 0 1) ≤ m * (m * N * T) := by
    calc N * w (v132842 D b 0 1) ≤ N * (w 4 * m ^ 2 * E) := mul_le_mul_right w848036 _
      _ = w 4 * (m * (m * N * E)) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ 1 * (m * (m * N * T)) := by gcongr
      _ = m * (m * N * T) := one_mul _
  have w436671 : w (v132842 D b 3 1) ≤ m * N * T := by
    have e : v132842 D b 3 1 = lam D b * (b 1 * b 3) := by
      unfold lam
      field_simp [w713276 1, w713276 3]
    rw [e, map_mul, map_mul, ← w254759, h3]
    exact (mul_comm _ _).trans_le (mul_le_mul_right w180663 _)
  have w535843 : w (v132842 D b 3 0) ≤ m * N * T := by
    refine w192029 w (w713276 1)
      (show b 1 * v132842 D b 3 0 = b 0 * v132842 D b 3 1 - b 3 * v132842 D b 0 1 by unfold v132842; ring) ?_
    rw [← w254759]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul]
      exact mul_le_mul_right w436671 _
    · rw [map_mul, h3]
      exact w647713
  have w599817 : w (v132842 D b 2 3) ≤ m * N * T := by
    have hd := w890572 D b hb
    refine w192029 w (c := b 0 * b 1 * b 2 ^ 8)
      (by simp [w713276 0, w713276 1, w713276 2])
      (show b 0 * b 1 * b 2 ^ 8 * v132842 D b 2 3 =
        b 0 ^ 8 * b 2 * b 3 * v132842 D b 0 1 - v641011 b * b 0 * b 2 * v132842 D b 3 1 by
        unfold v132842 v641011
        linear_combination (b 0 * b 1 * b 2 * b 3) * hd - (b 0 * b 1 * b 2 * D (b 3)) * hb.eq) ?_
    have hc : w (b 0 * b 1 * b 2 ^ 8) = m * m * N ^ 8 := by
      rw [map_mul, map_mul, map_pow, ← w254759, h2]
    rw [hc]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul, map_mul, map_mul, map_pow, h2, h3]
      calc m ^ 8 * N * N * w (v132842 D b 0 1) ≤ m ^ 8 * N * N * (w 4 * m ^ 2 * E) :=
            mul_le_mul_right w848036 _
        _ = w 4 * ((m ^ 3 * N ^ 2 * E) * m ^ 7) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ 1 * ((m ^ 3 * N ^ 2 * T) * N ^ 7) := by gcongr
        _ = m * m * N ^ 8 * (m * N * T) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
    · rw [map_mul, map_mul, map_mul, h2]
      calc w (v641011 b) * m * N * w (v132842 D b 3 1) ≤ m ^ 8 * m * N * (m * N * T) := by gcongr
        _ = (m ^ 3 * N ^ 2 * T) * m ^ 7 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ (m ^ 3 * N ^ 2 * T) * N ^ 7 := by gcongr
        _ = m * m * N ^ 8 * (m * N * T) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
  have w070990 : w (v132842 D b 2 1) ≤ m * N * T := by
    refine w192029 w (w713276 3)
      (show b 3 * v132842 D b 2 1 = b 2 * v132842 D b 3 1 + b 1 * v132842 D b 2 3 by unfold v132842; ring) ?_
    rw [h3]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, h2]
      exact mul_le_mul_right w436671 _
    · rw [map_mul, ← w254759]
      exact mul_le_mul' w651144 w599817
  have w984297 : w (v132842 D b 2 0) ≤ m * N * T := by
    refine w192029 w (w713276 1)
      (show b 1 * v132842 D b 2 0 = b 0 * v132842 D b 2 1 - b 2 * v132842 D b 0 1 by unfold v132842; ring) ?_
    rw [← w254759]
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul]
      exact mul_le_mul_right w070990 _
    · rw [map_mul, h2]
      exact w647713
  have hsym : ∀ i j, w (v132842 D b i j) = w (v132842 D b j i) := by
    intro i j
    rw [show v132842 D b i j = -v132842 D b j i by unfold v132842; ring, Valuation.map_neg]
  have w264725 : ∀ i j, w (v132842 D b i j) ≤ m * N * T := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact w214119 | exact w436671 | exact w535843 | exact w599817 | exact w070990 | exact w984297
      | exact (hsym _ _).trans_le w214119 | exact (hsym _ _).trans_le w436671
      | exact (hsym _ _).trans_le w535843 | exact (hsym _ _).trans_le w599817
      | exact (hsym _ _).trans_le w070990 | exact (hsym _ _).trans_le w984297
      | simp [v132842]
  have w076789 : E < w (lam D b) := by
    have hs : E * N ^ 2 ≤ m * N * T := by
      rw [w730890]
      unfold f670928
      rw [div_mul_cancel₀ _ (pow_ne_zero 2 w595136.ne')]
      exact Finset.sup_le fun q _ => w264725 q.1 q.2
    by_contra hc
    push Not at hc
    have w076856 : 0 < E := lt_of_lt_of_le (hlk ▸ w498617) hc
    rw [w954161, max_eq_right hc] at hs
    have h' : (E * N) * N ≤ (E * N) * m := by
      calc (E * N) * N = E * N ^ 2 := by rw [sq, mul_assoc]
        _ ≤ m * N * E := hs
        _ = (E * N) * m := by ac_rfl
    exact absurd ((mul_le_mul_iff_right₀ (mul_pos w076856 w595136)).1 h') (not_le.2 hmN)
  have hX : w (b 0 ^ 7 * v132842 D b 0 1 / (b 1 * v641011 b)) ≤ E := by
    refine w192029 w (mul_ne_zero (w713276 1) hbe)
      (show b 1 * v641011 b * (b 0 ^ 7 * v132842 D b 0 1 / (b 1 * v641011 b)) = b 0 ^ 7 * v132842 D b 0 1 by
        field_simp [w713276 1, hbe]) ?_
    rw [map_mul, map_mul, map_pow, ← w254759]
    calc m ^ 7 * w (v132842 D b 0 1) ≤ m ^ 7 * (w 4 * m ^ 2 * E) := mul_le_mul_right w848036 _
      _ = m * (w 4 * m ^ 8) * E := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ m * w (v641011 b) * E := by gcongr
  have w562518 : 0 < w 8 := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (w306114 (K := K)))
  rw [w302734 D b hb κ, map_mul, map_ofNat]
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, map_mul]
    exact mul_lt_mul_of_pos_left hκ w562518
  · rw [map_mul, map_mul]
    exact mul_lt_mul_of_pos_left (hX.trans_lt (w076789.trans_eq hlk)) w562518

theorem w616784 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    w875373 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [w875373]

theorem w820740 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    w553964 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [w553964]

theorem w083406 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    w875373 (γ * γ') = w875373 γ + w875373 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul, w616784, w616784, w616784,
    toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem w619345 (γ : Γ) : w875373 γ⁻¹ = -w875373 γ := by
  rcases eq_or_ne γ 0 with rfl | h
  · simp [w875373]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [← WithZero.coe_inv, w616784, w616784, toAdd_inv, ofLex_neg,
    Prod.snd_neg]

theorem w439260 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    w875373 (γ / γ') = w875373 γ - w875373 γ' := by
  rw [div_eq_mul_inv, w083406 h (inv_ne_zero h'), w619345,
    sub_eq_add_neg]

theorem w744050 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : w875373 (γ ^ n) = n * w875373 γ := by
  induction n with
  | zero => rw [pow_zero, ← WithZero.coe_one, w616784]; simp
  | succ n ih =>
    rw [pow_succ, w083406 (pow_ne_zero _ h) h, ih]
    push_cast
    ring

theorem w218960 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : w553964 γ < w553964 γ') :
    γ < γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [w820740, w820740] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt]
  exact (Prod.Lex.toLex_lt_toLex (x := ofLex (Multiplicative.toAdd x))
    (y := ofLex (Multiplicative.toAdd y))).mpr (Or.inl hl)

theorem w581633 {γ γ' : Γ} (h : γ ≠ 0) (hlt : γ < γ') (ho : w875373 γ = w875373 γ') :
    w553964 γ < w553964 γ' := by
  have h' : γ' ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [w616784, w616784, neg_inj] at ho
  rw [w820740, w820740]
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt] at hlt
  rcases (Prod.Lex.toLex_lt_toLex (x := ofLex (Multiplicative.toAdd x))
    (y := ofLex (Multiplicative.toAdd y))).mp hlt with hlt | ⟨-, hlt⟩
  · exact hlt
  · exact absurd ho hlt.ne

theorem w084386 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) {g h : F} (hgh : S.w579066 g < S.w579066 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact not_lt_zero hgh
  have w291673 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  rcases eq_or_ne g 0 with rfl | hg
  · rw [map_zero]
    exact zero_lt_iff.mpr w291673
  have w316762 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  apply w218960 w316762 w291673
  rw [S.size, S.size]
  exact w581633 ((Valuation.ne_zero_iff _).mpr hg) hgh (by rw [S.w342915, S.w342915])


theorem w792576 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (b : Fin 4 → F) (X : Γ) (d : S.Dir) (κ : K) (hb : w897359 D b) (hX : w875373 X = 0)
    (hem : e721402 S.w579066 b < 1) (h23 : S.w579066 (b 2) = S.w579066 (b 3))
    (hl : S.w579066 (lam D b - algebraMap K F κ) < S.w579066 (algebraMap K F κ))
    (hg : S.w579066 (D (v641011 b / b 3 ^ 8) / (v641011 b / b 3 ^ 8) - algebraMap K F (8 * κ)) <
      S.w579066 (algebraMap K F (8 * κ)))
    (hres : v949032 S d) (hd : S.w d (w129178 D b) = X ∨ w875373 (o097893 (S.w d) b) = 0) : False := by
  have hcz : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have w713276 := hb.ne
  obtain ⟨c, -, hc⟩ := hres
  have w221876 : b 1 / b 3 ≠ 0 := div_ne_zero (w713276 1) (w713276 3)
  have w297025 : v641011 b ≠ 0 := sub_ne_zero.mpr hb.off.1
  have w736210 : v641011 b / b 3 ^ 8 ≠ 0 := div_ne_zero w297025 (pow_ne_zero _ (w713276 3))
  have w885669 : D (b 1 / b 3) / (b 1 / b 3) = lam D b := by
    simp only [lam, v132842, Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have hκ : S.w579066 (algebraMap K F κ) ≠ 0 := (lt_of_le_of_lt zero_le hl).ne'
  have w376869 : S.w579066 (algebraMap K F (8 * κ)) = S.w579066 4 * S.w579066 2 * S.w579066 (algebraMap K F κ) := by
    rw [map_mul, map_ofNat, show (8 : F) = 4 * 2 by norm_num, Valuation.map_mul,
      Valuation.map_mul]
  have h4 : S.w579066 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
  have w415797 : S.w579066 (algebraMap K F (8 * κ)) ≠ 0 := by
    rw [w376869]
    exact mul_ne_zero (mul_ne_zero h4 ((Valuation.ne_zero_iff _).mpr two_ne_zero)) hκ
  have hm := (hc (b 1 / b 3) w221876).2 κ (by rw [w885669]; exact hl)
  have hG := (hc (v641011 b / b 3 ^ 8) w736210).2 (8 * κ) hg
  rcases hd with hd | hd
  · have w760782 := w084386 S d hl
    have w605702 : S.w d (lam D b) = S.w d (algebraMap K F κ) := by
      have e := Valuation.map_add_eq_of_lt_left (S.w d) w760782
      rwa [add_sub_cancel] at e
    have w740422 : lam D b ≠ 0 := by
      intro h0
      rw [h0, zero_sub, Valuation.map_neg] at hl
      exact lt_irrefl _ hl
    have w687105 : w875373 (S.w d 2) = 0 := by
      have e := S.const d 2
      rwa [map_ofNat] at e
    have w494919 : w129178 D b = lam D b ^ 2 * (v641011 b / b 3 ^ 8) / (2 * (b 1 / b 3) ^ 4) := by
      have := w713276 1
      have := w713276 3
      unfold w129178
      field_simp
    have nz : ∀ g : F, g ≠ 0 → S.w d g ≠ 0 := fun g hg => (Valuation.ne_zero_iff _).mpr hg
    have w088828 : w875373 (S.w d (w129178 D b)) = 2 * w875373 (S.w d (lam D b)) + w875373 (S.w d (v641011 b / b 3 ^ 8)) -
        (w875373 (S.w d 2) + 4 * w875373 (S.w d (b 1 / b 3))) := by
      rw [w494919, map_div₀, map_mul, map_mul, map_pow, map_pow,
        w439260 (mul_ne_zero (pow_ne_zero _ (nz _ w740422)) (nz _ w736210))
          (mul_ne_zero (nz _ two_ne_zero) (pow_ne_zero _ (nz _ w221876))),
        w083406 (pow_ne_zero _ (nz _ w740422)) (nz _ w736210),
        w083406 (nz _ two_ne_zero) (pow_ne_zero _ (nz _ w221876)),
        w744050 (nz _ w740422), w744050 (nz _ w221876)]
      push_cast
      ring
    rw [hd, hX, w605702, S.const d κ, w687105] at w088828
    have w039175 : w875373 (S.w d (v641011 b / b 3 ^ 8)) = 4 * w875373 (S.w d (b 1 / b 3)) := by linarith
    rw [w039175, w376869] at hG
    push_cast at hG
    rw [mul_assoc, Valuation.map_mul, hm] at hG
    rw [mul_right_comm (S.w579066 4)] at hG
    have h2 : S.w579066 2 = 1 :=
      mul_left_cancel₀ (mul_ne_zero h4 hκ) (hG.symm.trans (mul_one _).symm)
    have hs := S.small
    rw [Nat.cast_ofNat, h2] at hs
    exact lt_irrefl _ hs
  · have hpos : 0 < n746359 S.w579066 b := lt_of_lt_of_le
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (w713276 3)))
      (Finset.le_sup (f := fun i => S.w579066 (b i)) (Finset.mem_univ 3))
    have w128328 : max (S.w579066 (b 0)) (S.w579066 (b 1)) < n746359 S.w579066 b := by
      have e := hem
      unfold e721402 at e
      rwa [div_lt_one₀ hpos] at e
    have w442826 : n746359 S.w579066 b = S.w579066 (b 3) := by
      obtain ⟨i, -, hi⟩ :=
        Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => S.w579066 (b i)
      have hi' : n746359 S.w579066 b = S.w579066 (b i) := hi
      fin_cases i
      · exact absurd hi' (ne_of_gt (lt_of_le_of_lt (le_max_left _ _) w128328))
      · exact absurd hi' (ne_of_gt (lt_of_le_of_lt (le_max_right _ _) w128328))
      · exact hi'.trans h23
      · exact hi'
    rw [w442826] at w128328
    have h0 : S.w579066 (b 0) < S.w579066 (b 3) := lt_of_le_of_lt (le_max_left _ _) w128328
    have h1 : S.w579066 (b 1) < S.w579066 (b 3) := lt_of_le_of_lt (le_max_right _ _) w128328
    have hbe : S.w579066 (v641011 b) < S.w579066 (b 3 ^ 8) := by
      unfold v641011
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h0 zero_le (by norm_num)
      · rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h1 zero_le (by norm_num)
    have w578439 := w084386 S d hbe
    have w682118 : S.w d (b 2) ≤ S.w d (b 3) := by
      have e : b 2 ^ 8 = b 3 ^ 8 + v641011 b := by
        unfold v641011
        linear_combination -hb.eq
      have w734877 : S.w d (b 2) ^ 8 = S.w d (b 3) ^ 8 := by
        rw [← map_pow, ← map_pow, e, Valuation.map_add_eq_of_lt_left _ w578439]
      by_contra hlt
      replace hlt := lt_of_not_ge hlt
      exact (pow_lt_pow_left₀ hlt zero_le (by norm_num : (8 : ℕ) ≠ 0)).ne' w734877
    have w365202 : n746359 (S.w d) b = S.w d (b 3) := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_)
        (Finset.le_sup (f := fun i => S.w d (b i)) (Finset.mem_univ 3))
      fin_cases i
      · exact (w084386 S d h0).le
      · exact (w084386 S d h1).le
      · exact w682118
      · exact le_rfl
    have hnb : o097893 (S.w d) b = S.w d (v641011 b / b 3 ^ 8) := by
      unfold o097893
      rw [w365202, map_div₀, map_pow]
    rw [hnb] at hd
    rw [hd, Int.cast_zero, zero_mul, map_zero] at hG
    exact w415797 hG.symm

theorem w611024 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ w553964 γ < w553964 γ' ∨ (w553964 γ = w553964 γ' ∧ w875373 γ' < w875373 γ) := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, WithZero.coe_lt_coe]
  rw [← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, by omega⟩

theorem w170798 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    w553964 (γ * γ') = w553964 γ + w553964 γ' ∧ w875373 (γ * γ') = w875373 γ + w875373 γ' := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul]
  constructor
  · rfl
  · show -((ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd u')).2) = _
    ring

theorem w572339 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (h1 : w553964 γ = w553964 γ')
    (h2 : w875373 γ = w875373 γ') : γ = γ' := by
  rcases lt_trichotomy γ γ' with h3 | h3 | h3
  · rcases (w611024 h h').mp h3 with h4 | ⟨-, h4⟩ <;> [linarith; omega]
  · exact h3
  · rcases (w611024 h' h).mp h3 with h4 | ⟨-, h4⟩ <;> [linarith; omega]

def w183324 : Γ →*₀ Γ :=
  WithZero.map'
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd (toLex (_, (0 : ℤ))) =
          Multiplicative.ofAdd (toLex (_ + _, 0 + 0))
        simp <;> rfl }

theorem w559771 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    w183324 (x : Γ) =
      ((Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ))) :
        Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem w245947 : Monotone w183324 := by
  intro γ γ' h
  rcases eq_or_ne γ 0 with rfl | h0
  · simp
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  obtain ⟨u', rfl⟩ := WithZero.ne_zero_iff_exists.mp (ne_bot_of_le_ne_bot h0 h)
  rw [w559771, w559771, WithZero.coe_le_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rw [← Multiplicative.toAdd_le, toAdd_ofAdd, toAdd_ofAdd, Prod.Lex.le_iff]
  simp only [ofLex_toLex]
  rcases h with h | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem w034277 (γ : Γ) :
    w553964 (w183324 γ) = w553964 γ ∧ w875373 (w183324 γ) = 0 := by
  rcases eq_or_ne γ 0 with rfl | h0
  · simp [w553964, w875373]
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  rw [w559771]
  simp [w553964, w875373]

theorem w316470 {γ : Γ} (h : γ ≠ 0) :
    (γ < w183324 γ ↔ 0 < w875373 γ) ∧ (w183324 γ < γ ↔ w875373 γ < 0) ∧
      (w183324 γ = γ ↔ w875373 γ = 0) := by
  have h' : w183324 γ ≠ 0 := by
    obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
    rw [w559771]; exact WithZero.coe_ne_zero
  obtain ⟨h1, h2⟩ := w034277 γ
  refine ⟨?_, ?_, ?_⟩
  · rw [w611024 h h', h1, h2]; constructor
    · rintro (h | ⟨-, h⟩) <;> [exact absurd h (lt_irrefl _); exact h]
    · intro h; exact Or.inr ⟨rfl, h⟩
  · rw [w611024 h' h, h1, h2]; constructor
    · rintro (h | ⟨-, h⟩) <;> [exact absurd h (lt_irrefl _); exact h]
    · intro h; exact Or.inr ⟨rfl, h⟩
  · constructor
    · intro e; rw [← e, h2]
    · intro e; exact w572339 h' h h1 (h2.trans e.symm)


theorem w324507 {γ : Γ} (h : γ ≠ 0) : w183324 γ ≠ 0 := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [w559771]; exact WithZero.coe_ne_zero

theorem w866115 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w183324 (n746359 w b) = n746359 (w.map w183324 w245947) b := by
  unfold n746359
  rw [Finset.comp_sup_eq_sup_comp_of_is_total _ w245947 (by simp)]
  rfl

theorem w935578 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w183324 (e721402 w b) = e721402 (w.map w183324 w245947) b ∧
    w183324 (v081207 w b) = v081207 (w.map w183324 w245947) b ∧
    w183324 (o097893 w b) = o097893 (w.map w183324 w245947) b := by
  refine ⟨?_, ?_, ?_⟩
  · unfold e721402
    rw [map_div₀, w866115, Monotone.map_max w245947]
    rfl
  · unfold v081207
    rw [map_div₀, w866115, Monotone.map_min w245947,
      Monotone.map_max w245947, Monotone.map_max w245947]
    rfl
  · unfold o097893
    rw [map_div₀, map_pow, w866115]
    rfl

theorem w464176 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) :
    S.w579066.map w183324 w245947 = S.w579066 ∧
      (S.w d).map w183324 w245947 = S.w579066 := by
  have h0 : ∀ g, w183324 (S.w579066 g) = S.w579066 g := by
    intro g
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    exact (w316470 ((Valuation.ne_zero_iff _).mpr hg)).2.2.mpr (S.w342915 g)
  refine ⟨Valuation.ext fun g => h0 g, Valuation.ext fun g => ?_⟩
  rw [Valuation.map_apply, ← h0 g]
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have ha := (Valuation.ne_zero_iff (S.w d)).mpr hg
  have hb := (Valuation.ne_zero_iff S.w579066).mpr hg
  exact w572339 (w324507 ha) (w324507 hb)
    (by rw [(w034277 _).1, (w034277 _).1, S.size])
    (by rw [(w034277 _).2, (w034277 _).2])

theorem w478060 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    e721402 w b ≤ 1 := by
  unfold e721402
  rcases eq_or_ne (n746359 w b) 0 with h | h
  · rw [h, div_zero]; exact zero_le_one
  rw [div_le_one₀ (zero_lt_iff.mpr h)]
  exact max_le (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))

theorem w715165 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (g : F) (X : Γ) (hX : X ≠ 0) (w088828 : w875373 X = 0) (d : S.Dir) (h : S.w d g = X) :
    S.w579066 g = X := by
  have hg : g ≠ 0 := by rintro rfl; simp at h; exact hX h.symm
  exact w572339 ((Valuation.ne_zero_iff _).mpr hg) hX (by rw [← h, S.size])
    (by rw [S.w342915, w088828])

theorem w414332 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (b : Fin 4 → F) (hb : ∀ k, b k ≠ 0) (h : w623087 S.w579066 b) (d : S.Dir) :
    w623087 (S.w d) b := by
  unfold w623087 at *
  by_contra hc
  have h1 := w245947 (not_lt.mp hc)
  rw [map_mul, map_pow, (w935578 _ _).2.1, (w935578 _ _).2.2,
    ← Valuation.map_apply w183324 w245947 (S.w d),
    (w464176 S d).2] at h1
  exact absurd h (not_lt.mpr h1)


theorem w273572 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    n746359 w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  unfold n746359
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp [Finset.sup_insert, max_assoc]

theorem w969989 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (h : v081207 w b = 1) : e721402 w b = 1 := by
  refine le_antisymm (w478060 w b) ?_
  rw [← h]
  unfold v081207 e721402
  rw [div_eq_mul_inv, div_eq_mul_inv]
  first | (gcongr; exact min_le_left _ _) | gcongr

theorem w616950 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : b 0 ≠ 0) (h1 : e721402 w b < 1) (h2 : e721402 w (w023256 b) < 1) : False := by
  have hN : n746359 w (w023256 b) = n746359 w b := by
    rw [w273572, w273572]
    simp only [w023256, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
    exact max_comm _ _
  unfold e721402 at h1 h2
  rw [hN] at h2
  have h : n746359 w b ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hb))
    (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))
  rw [div_lt_one₀ (zero_lt_iff.mpr h)] at h1 h2
  have h3 := w273572 w b
  simp only [w023256, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three] at h2
  rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h4 | h4
  · rw [h4] at h3; exact absurd h3 h1.ne'
  · rw [h4] at h3; exact absurd h3 h2.ne'

theorem w245701 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (b : Fin 4 → F) (d : S.Dir) (h1 : e721402 S.w579066 b = 1) (h : e721402 (S.w d) b < 1) :
    0 < w875373 (e721402 (S.w d) b) := by
  have hr : w183324 (e721402 (S.w d) b) = 1 := by
    rw [(w935578 _ _).1, (w464176 S d).2, h1]
  have h0 : e721402 (S.w d) b ≠ 0 := by
    intro h0; rw [h0, map_zero] at hr; exact zero_ne_one hr
  exact (w316470 h0).1.mp (hr ▸ h)

theorem w810620 (hI : v061018) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (z : K)
    (hz : z ^ 8 = -1) (i : Fin 3) (X L : Γ)
    (w050337 : ∀ s, w897359 D (v992182 s (w002935 (algebraMap K F z) i a)))
    (w875129 : ∀ s, Flat S (v992182 s (w002935 (algebraMap K F z) i a)) X ∧
      w783729 S (v992182 s (w002935 (algebraMap K F z) i a)) L)
    (hlt : X < S.w579066 2 * L ^ 2)
    (w495259 : ∀ s, w492574 S (v992182 s (w002935 (algebraMap K F z) i a)) ∧
      v081207 S.w579066 (v992182 s (w002935 (algebraMap K F z) i a)) = 1) :
    ∃ d1 d2 : S.Dir, d1 ≠ d2 ∧ 0 < w875373 (e721402 (S.w d1) (v992182 false (w002935 (algebraMap K F z) i a))) ∧
      0 < w875373 (e721402 (S.w d2) (v992182 true (w002935 (algebraMap K F z) i a))) ∧
      ∀ s, w623087 S.w579066 (v992182 s (w002935 (algebraMap K F z) i a)) := by
  have hIn := fun s => (hI K F D S _ z X hz (w050337 s) L (w875129 s).1 (w875129 s).2).2 hlt (w495259 s).2
  obtain ⟨-, ⟨d1, h1⟩, ⟨d2, h2⟩⟩ := (hIn false).2 (w495259 false).1
  have he : w023256 (v992182 false (w002935 (algebraMap K F z) i a)) =
      v992182 true (w002935 (algebraMap K F z) i a) := by simp [v992182]
  rw [he] at h2
  refine ⟨d1, d2, ?_, w245701 S _ d1 (w969989 _ _ (w495259 false).2) h1,
    w245701 S _ d2 (w969989 _ _ (w495259 true).2) h2, fun s => (hIn s).1⟩
  intro w223204
  rw [w223204] at h1
  rw [← he] at h2
  exact w616950 _ _ ((w050337 false).ne 0) h1 h2


theorem w046376 {F : Type} [Field F] (L : List F) {n : ℕ} (x : Fin n → F)
    (hx : ∀ j, x j ∈ L) (w713276 : ∀ j, x j ≠ 0) (k : Fin n → ℤ) (N : ℕ) (hN : ∑ j, |k j| ≤ N) :
    ∏ j, x j ^ k j ∈ w111896 N L := by
  choose idx hidx using fun j => List.mem_iff_get.mp (hx j)
  have key : ∀ (c : F) (s : Finset (Fin n)), (∀ j ∈ s, x j = c) →
      ∏ j ∈ s, x j ^ k j = c ^ ∑ j ∈ s, k j := by
    intro c s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      intro h
      have hjc := h j (Finset.mem_insert_self j s)
      rw [Finset.prod_insert hj, Finset.sum_insert hj,
        ih (fun j' hj' => h j' (Finset.mem_insert_of_mem hj')), hjc, zpow_add₀ (hjc ▸ w713276 j)]
  refine ⟨fun i => ∑ j with idx j = i, k j, fun i => ?_, ?_⟩
  · calc |∑ j with idx j = i, k j| ≤ ∑ j with idx j = i, |k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |k j| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => abs_nonneg _)
      _ ≤ N := hN
  · rw [← Finset.prod_fiberwise Finset.univ idx (fun j => x j ^ k j)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hc : ∀ j ∈ Finset.univ.filter (fun j => idx j = i), x j = L.get i := by
      intro j hj
      rw [← hidx j, (Finset.mem_filter.mp hj).2]
    exact key _ _ hc


theorem w192870 {F : Type} [Field F] (v : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) :
    v ζ = 1 := by
  have w376869 : v ζ ^ 8 = 1 := by rw [← Valuation.map_pow, hζ, Valuation.map_neg, Valuation.map_one]
  rcases lt_trichotomy (v ζ) 1 with h | h | h
  · exact absurd w376869 (pow_lt_one₀ zero_le h (by norm_num)).ne
  · exact h
  · exact absurd w376869 (one_lt_pow₀ h (by norm_num)).ne'

theorem w931208 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (w339700 : D ζ = 0)
    (ha : w897359 D a) (δ : F → F) (q : Fin 3 × Bool) (hq : w897359 D (v157470 a ζ q)) :
    ∃ g ∈ w982453 D δ a ζ, ∀ v : Valuation F Γ, v (w129178 D (v157470 a ζ q)) = v g := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have w573381 := fun v => w192870 v ζ hζ
  have w396909 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
  obtain ⟨m, n, p, r, c, c1, w915672, hmn, w618899, h1, h3, hc⟩ : ∃ (m n p r : Fin 4) (c c1 w915672 : F), m ≠ n ∧
      v132842 D (v157470 a ζ q) 3 1 = c * v132842 D a m n ∧ v157470 a ζ q 1 = c1 * a p ∧ v157470 a ζ q 3 = w915672 * a r ∧
      ∀ v : Valuation F Γ, v c = 1 ∧ v c1 = 1 ∧ v w915672 = 1 := by
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨3, 1, 1, 3, 1, 1, 1, by decide, by simp [v157470, v992182, w002935], by simp [v157470, v992182, w002935],
        by simp [v157470, v992182, w002935], fun v => by simp⟩
    · exact ⟨1, 3, 3, 1, 1, 1, 1, by decide, by simp [v157470, v992182, w002935, w023256, v132842],
        by simp [v157470, v992182, w002935, w023256], by simp [v157470, v992182, w002935, w023256], fun v => by simp⟩
    · exact ⟨3, 2, 2, 3, 1, 1, 1, by decide, by simp [v157470, v992182, w002935, v132842],
        by simp [v157470, v992182, w002935], by simp [v157470, v992182, w002935], fun v => by simp⟩
    · exact ⟨2, 3, 3, 2, 1, 1, 1, by decide, by simp [v157470, v992182, w002935, w023256, v132842],
        by simp [v157470, v992182, w002935, w023256], by simp [v157470, v992182, w002935, w023256], fun v => by simp⟩
    · refine ⟨1, 3, 3, 1, ζ ^ 2, ζ, ζ, by decide, ?_, by simp [v157470, v992182, w002935],
        by simp [v157470, v992182, w002935], fun v => by simp [w573381 v]⟩
      simp [v157470, v992182, w002935, v132842, Derivation.leibniz, w339700]
      ring
    · refine ⟨3, 1, 1, 3, ζ ^ 2, ζ, ζ, by decide, ?_, by simp [v157470, v992182, w002935, w023256],
        by simp [v157470, v992182, w002935, w023256], fun v => by simp [w573381 v]⟩
      simp [v157470, v992182, w002935, w023256, v132842, Derivation.leibniz, w339700]
      ring
  have hbe : v641011 (v157470 a ζ q) ≠ 0 := sub_ne_zero.mpr hq.off.1
  have hmem : ∀ j, ![2, a p, a r, v132842 D a m n, v641011 (v157470 a ζ q)] j ∈ w083519 D δ a ζ := by
    intro j
    fin_cases j
    · simp [w083519]
    · simp [w083519]
      fin_cases p <;> simp
    · simp [w083519]
      fin_cases r <;> simp
    · simp only [w083519, List.mem_cons, List.mem_append, List.mem_ofFn, List.mem_flatMap,
        List.mem_finRange, true_and]
      simp
    · obtain ⟨i, s⟩ := q
      simp [w083519]
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, if s then 2 else 0, Or.inl ?_⟩)))))
      cases s <;> simp [v157470, v992182, w021641]
  have w713276 : ∀ j, ![2, a p, a r, v132842 D a m n, v641011 (v157470 a ζ q)] j ≠ 0 := by
    intro j
    fin_cases j <;> simp [ha.ne, ha.w727026 m n hmn, hbe]
  refine ⟨∏ j, ![2, a p, a r, v132842 D a m n, v641011 (v157470 a ζ q)] j ^ ![(-1 : ℤ), -6, -6, 2, 1] j,
    w046376 _ _ hmem w713276 _ 200 (by simp [Fin.sum_univ_five]), fun v => ?_⟩
  obtain ⟨hc0, hc1, hc3⟩ := hc v
  have hn1 : c1 ≠ 0 := by rintro rfl; rw [map_zero] at hc1; exact zero_ne_one hc1
  have hn3 : w915672 ≠ 0 := by rintro rfl; rw [map_zero] at hc3; exact zero_ne_one hc3
  have w759487 : w129178 D (v157470 a ζ q) = c ^ 2 / (c1 ^ 6 * w915672 ^ 6) *
      ∏ j, ![2, a p, a r, v132842 D a m n, v641011 (v157470 a ζ q)] j ^ ![(-1 : ℤ), -6, -6, 2, 1] j := by
    unfold w129178 lam
    rw [w618899, h1, h3]
    have := ha.ne p
    have := ha.ne r
    simp [Fin.prod_univ_five, zpow_neg]
    field_simp
    try ring
  rw [w759487, map_mul, map_div₀, map_mul, map_pow, map_pow, map_pow, hc0, hc1, hc3]
  simp


theorem w295683 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hb : ∀ k, b k ≠ 0) : e721402 w b ≠ 0 := by
  unfold e721402
  have h0 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hb 0))
  have hm : max (w (b 0)) (w (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le h0 (le_max_left _ _))
  have hn : n746359 w b ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))
  exact div_ne_zero hm hn

theorem w529016 {K F : Type} [Field K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (w339700 : D ζ = 0) (ha : w897359 D a) (B : Set F) (C : Complex 2 K F D B fun δ => w982453 D δ a ζ)
    (X : Γ) (hX : X ≠ 0) (w088828 : w875373 X = 0) (q : Fin 3 × Bool) (hq : w897359 D (v157470 a ζ q)) {x y : C.V}
    {d : (C.S x).Dir} {d' : (C.S y).Dir} (he : C.Edge ⟨x, d⟩ ⟨y, d'⟩)
    (h : (C.S x).w d (w129178 D (v157470 a ζ q)) = X) : (C.S y).w d' (w129178 D (v157470 a ζ q)) = X := by
  obtain ⟨-, len, -, hE⟩ := C.edge _ _ he
  obtain ⟨g, hg, w573381⟩ := w931208 D a ζ hζ w339700 ha ((C.S x).δ d) q hq
  obtain ⟨ho, hl, -⟩ := hE g hg
  rw [w573381] at h ⊢
  have hg0 : g ≠ 0 := by rintro rfl; rw [map_zero] at h; exact hX h.symm
  have w278936 : w875373 ((C.S y).w d' g) = 0 := by rw [ho, h, w088828, neg_zero]
  exact w572339 ((Valuation.ne_zero_iff _).mpr hg0) hX (by rw [hl, h, w088828]; simp)
    (by rw [w278936, w088828])

theorem w486631 (hM : w156162) {K F : Type} [Field K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (ha : w897359 D a) (B : Set F) (C : Complex 2 K F D B fun δ => w982453 D δ a ζ) (X : Γ)
    (hX : X ≠ 0) (w088828 : w875373 X = 0) (w339700 : D ζ = 0) (q : Fin 3 × Bool) (hq : w897359 D (v157470 a ζ q))
    {x y : C.V}
    {d : (C.S x).Dir} {d' : (C.S y).Dir} (he : C.Edge ⟨x, d⟩ ⟨y, d'⟩) :
    w875373 (e721402 ((C.S y).w d') (v157470 a ζ q)) = -w875373 (e721402 ((C.S x).w d) (v157470 a ζ q)) ∧
      (0 < w875373 (e721402 ((C.S x).w d) (v157470 a ζ q)) →
        e721402 (C.S y).w579066 (v157470 a ζ q) < e721402 (C.S x).w579066 (v157470 a ζ q)) ∧
      (w875373 (e721402 ((C.S x).w d) (v157470 a ζ q)) < 0 →
        e721402 (C.S x).w579066 (v157470 a ζ q) < e721402 (C.S y).w579066 (v157470 a ζ q)) ∧
      (w623087 ((C.S x).w d) (v157470 a ζ q) → w623087 ((C.S y).w d') (v157470 a ζ q)) ∧
      ((C.S x).w d (w129178 D (v157470 a ζ q)) = X → (C.S y).w d' (w129178 D (v157470 a ζ q)) = X) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨-, len, hlen, hE⟩ := C.edge _ _ he
  have hT : ∀ g ∈ w982453 D ((C.S x).δ d) a ζ, ((C.S x).w d g ≤ 1 ↔ (C.S y).w d' g ≤ 1) :=
    fun g hg => (hE g hg).2.2
  obtain ⟨-, hq'⟩ := hM K F D ((C.S x).w d) ((C.S y).w d') ((C.S x).δ d) a ζ hζ ha hT
  obtain ⟨-, w271105, hf⟩ := hq' q
  obtain ⟨g, hg, h1, h2⟩ := hf _ (Set.mem_insert _ _)
  beta_reduce at h1 h2
  have w060250 : g ∈ w982453 D ((C.S x).δ d) a ζ := by
    obtain ⟨e, w681963, rfl⟩ := hg
    exact ⟨e, fun k => (w681963 k).trans (by norm_num), rfl⟩
  obtain ⟨ho, hl, -⟩ := hE g w060250
  have w040329 : e721402 (C.S x).w579066 (v157470 a ζ q) = w183324 (e721402 ((C.S x).w d) (v157470 a ζ q)) := by
    rw [(w935578 _ _).1, (w464176 _ d).2]
  have w093081 : e721402 (C.S y).w579066 (v157470 a ζ q) = w183324 (e721402 ((C.S y).w d') (v157470 a ζ q)) := by
    rw [(w935578 _ _).1, (w464176 _ d').2]
  have w733626 := w324507 (w295683 ((C.S x).w d) _ hq.ne)
  have ny := w324507 (w295683 ((C.S y).w d') _ hq.ne)
  have hlg : w553964 (w183324 (e721402 ((C.S y).w d') (v157470 a ζ q))) =
      w553964 (w183324 (e721402 ((C.S x).w d) (v157470 a ζ q))) -
        len * w875373 (e721402 ((C.S x).w d) (v157470 a ζ q)) := by
    rw [(w034277 _).1, (w034277 _).1, h1, h2, hl]
  refine ⟨by rw [h1, h2, ho], fun hp => ?_, fun hn => ?_, w271105.mp,
    w529016 D a ζ hζ w339700 ha B C X hX w088828 q hq he⟩
  · rw [w040329, w093081, w611024 ny w733626]
    left
    rw [hlg]
    have : (0 : ℝ) < len * w875373 (e721402 ((C.S x).w d) (v157470 a ζ q)) := mul_pos hlen (by exact_mod_cast hp)
    linarith
  · rw [w040329, w093081, w611024 w733626 ny]
    left
    rw [hlg]
    have : len * w875373 (e721402 ((C.S x).w d) (v157470 a ζ q)) < 0 :=
      mul_neg_of_pos_of_neg hlen (by exact_mod_cast hn)
    linarith


theorem w852837 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hb : ∀ k, b k ≠ 0) (h4 : w 4 ≤ 1)
    (hN : w623087 w b) (hem : e721402 w b < 1) : e721402 w b = w (b 0 / b 3) := by
  have h0 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hb 0))
  have hA := w273572 w b
  have hn : n746359 w b ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))
  have hlt : max (w (b 0)) (w (b 1)) < n746359 w b := by
    unfold e721402 at hem; rwa [div_lt_one₀ (zero_lt_iff.mpr hn)] at hem
  have h23 : n746359 w b = max (w (b 2)) (w (b 3)) := by
    rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h | h
    · rw [h] at hA; exact absurd hA hlt.ne'
    · rw [h] at hA; exact hA
  have w890153 : v081207 w b = e721402 w b := by
    unfold v081207 e721402; rw [min_eq_left (h23 ▸ hlt.le)]
  have hbe : w (v641011 b) < max (w (b 0)) (w (b 1)) ^ 8 := by
    unfold w623087 o097893 at hN
    rw [w890153] at hN; unfold e721402 at hN
    rw [div_lt_iff₀ (zero_lt_iff.mpr (pow_ne_zero 8 hn)), div_pow, mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero 8 hn)] at hN
    exact lt_of_lt_of_le hN (mul_le_of_le_one_left zero_le h4)
  have w254759 : w (b 0) = w (b 1) := by
    by_contra w713276
    rcases lt_or_gt_of_ne w713276 with h | h
    · have w376869 : w (b 0 ^ 8) < w (b 1 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      have := Valuation.map_sub_eq_of_lt_right w w376869
      unfold v641011 at hbe; rw [this, Valuation.map_pow, max_eq_right h.le] at hbe
      exact lt_irrefl _ hbe
    · have w376869 : w (b 1 ^ 8) < w (b 0 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      have := Valuation.map_sub_eq_of_lt_left w w376869
      unfold v641011 at hbe; rw [this, Valuation.map_pow, max_eq_left h.le] at hbe
      exact lt_irrefl _ hbe
  have w729057 : v641011 b = b 2 ^ 8 - b 3 ^ 8 := by unfold v641011; linear_combination heq
  have hm : max (w (b 0)) (w (b 1)) ^ 8 < n746359 w b ^ 8 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
  have w733159 : w (b 2) = w (b 3) := by
    by_contra w713276
    rw [w729057] at hbe
    rcases lt_or_gt_of_ne w713276 with h | h
    · have w376869 : w (b 2 ^ 8) < w (b 3 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_right w w376869, Valuation.map_pow] at hbe
      rw [h23, max_eq_right h.le] at hm
      exact lt_asymm hbe hm
    · have w376869 : w (b 3 ^ 8) < w (b 2 ^ 8) := by
        rw [Valuation.map_pow, Valuation.map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left w w376869, Valuation.map_pow] at hbe
      rw [h23, max_eq_left h.le] at hm
      exact lt_asymm hbe hm
  unfold e721402
  rw [h23, w254759, w733159, max_self, max_self, ← w254759, Valuation.map_div]

theorem w537613 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (b : Fin 4 → F) (hb : w897359 D b) (hN : w623087 S.w579066 b) (hem : e721402 S.w579066 b < 1)
    (d : S.Dir) (hd : w875373 (e721402 (S.w d) b) ≠ 0) :
    ∃ d', w875373 (e721402 (S.w d') b) * w875373 (e721402 (S.w d) b) < 0 := by
  have key : ∀ e, e721402 (S.w e) b = S.w e (b 0 / b 3) := by
    intro e
    have hN' := w414332 S b hb.ne hN e
    have hr : w183324 (e721402 (S.w e) b) = e721402 S.w579066 b := by
      rw [(w935578 _ _).1, (w464176 S e).2]
    have w128328 : e721402 (S.w e) b < 1 := by
      by_contra hc
      have := w245947 (not_lt.mp hc)
      rw [map_one, hr] at this
      exact absurd hem (not_lt.mpr this)
    have h2 : S.w e 2 < 1 := by
      by_contra hc
      have := w245947 (not_lt.mp hc)
      rw [map_one, ← Valuation.map_apply w183324 w245947 (S.w e),
        (w464176 S e).2] at this
      exact absurd (by simpa using S.small) (not_lt.mpr this)
    have h4 : S.w e 4 ≤ 1 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this, map_mul]; exact mul_le_one' h2.le h2.le
    exact w852837 (S.w e) b hb.eq hb.ne h4 hN' w128328
  have hs := S.sum (b 0 / b 3)
  have hf : Function.HasFiniteSupport fun e => w875373 (S.w e (b 0 / b 3)) := S.fin _
  simp only [key] at hd ⊢
  by_contra hc
  push Not at hc
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have w264725 : ∀ e, 0 ≤ -w875373 (S.w e (b 0 / b 3)) := fun e => by nlinarith [hc e]
    have hf' : Function.HasFiniteSupport fun e => -w875373 (S.w e (b 0   / b 3)) := by
      simpa [Function.HasFiniteSupport] using hf
    have := finsum_pos w264725 ⟨d, by linarith⟩ hf'
    rw [finsum_neg_distrib, hs] at this
    simp at this
  · have w264725 : ∀ e, 0 ≤ w875373 (S.w e (b 0 / b 3)) := fun e => by nlinarith [hc e]
    have := finsum_pos w264725 ⟨d, hpos⟩ hf
    rw [hs] at this
    exact lt_irrefl _ this


theorem w130665 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (b : Fin 4 → F) (hb : ∀ k, b k ≠ 0) (j : Fin 4) (hj : j = 0 ∨ j = 1)
    (hjm : S.w579066 (b j) = n746359 S.w579066 b)
    (hr : ∀ k, ∃ c : K, S.w579066 (b k / b j - algebraMap K F c) < 1) (e : S.Dir) :
    e721402 (S.w e) b = 1 := by
  have w712491 : ∀ g, w183324 (S.w e g) = S.w579066 g := fun g => by
    rw [← Valuation.map_apply w183324 w245947 (S.w e),
      (w464176 S e).2]
  have w862095 : S.w e (b j) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hb j)
  have hle : ∀ k, S.w e (b k) ≤ S.w e (b j) := by
    intro k
    obtain ⟨c, hc⟩ := hr k
    have hr' : S.w e (b k / b j - algebraMap K F c) < 1 := by
      by_contra h
      have := w245947 (not_lt.mp h)
      rw [map_one, w712491] at this
      exact absurd hc (not_lt.mpr this)
    have hkj : S.w579066 (b k / b j) ≤ 1 := by
      rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hb j))),
        hjm]
      exact Finset.le_sup (f := fun i => S.w579066 (b i)) (Finset.mem_univ k)
    have hc1 : S.w579066 (algebraMap K F c) ≤ 1 := by
      by_contra h
      have h' := lt_trans hc (not_le.mp h)
      have : b k / b j = algebraMap K F c + (b k / b j - algebraMap K F c) := by ring
      rw [this, Valuation.map_add_eq_of_lt_left _ h'] at hkj
      exact absurd hkj h
    have hce : S.w e (algebraMap K F c) ≤ 1 := by
      rcases eq_or_ne c 0 with rfl | hc0
      · simp
      have w713276 : S.w e (algebraMap K F c) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr hc0)
      rw [← (w316470 w713276).2.2.mpr (S.const e c), w712491]
      exact hc1
    have hq : S.w e (b k / b j) ≤ 1 := by
      have : b k / b j = algebraMap K F c + (b k / b j - algebraMap K F c) := by ring
      rw [this]
      exact le_trans (Valuation.map_add _ _ _) (max_le hce hr'.le)
    rwa [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr w862095)] at hq
  have hn : n746359 (S.w e) b = S.w e (b j) :=
    le_antisymm (Finset.sup_le fun k _ => hle k)
      (Finset.le_sup (f := fun i => S.w e (b i)) (Finset.mem_univ j))
  have hm : max (S.w e (b 0)) (S.w e (b 1)) = S.w e (b j) := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    rcases hj with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  unfold e721402
  rw [hm, hn, div_self w862095]

theorem w120495 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (a b : Fin 4 → F) (ha : ∀ k, a k ≠ 0) (w495259 : ¬ w492574 S a) (π : Fin 4 → Fin 4)
    (hπ : Function.Surjective π) (u : Fin 4 → K) (hu : ∀ k, S.w579066 (algebraMap K F (u k)) = 1)
    (hb : ∀ k, b k = algebraMap K F (u k) * a (π k)) (j : Fin 4) (hj : S.w579066 (b j) = n746359 S.w579066 b) :
    ∀ k, ∃ c : K, S.w579066 (b k / b j - algebraMap K F c) < 1 := by
  have hwb : ∀ k, S.w579066 (b k) = S.w579066 (a (π k)) := fun k => by rw [hb, map_mul, hu, one_mul]
  have hn : n746359 S.w579066 b = n746359 S.w579066 a := by
    unfold n746359
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.sup_le fun k _ => ?_)
    · rw [hwb]; exact Finset.le_sup (f := fun i => S.w579066 (a i)) (Finset.mem_univ _)
    · obtain ⟨k', rfl⟩ := hπ k
      rw [← hwb]; exact Finset.le_sup (f := fun i => S.w579066 (b i)) (Finset.mem_univ _)
  have hj' : S.w579066 (a (π j)) = n746359 S.w579066 a := by rw [← hwb, hj, hn]
  intro k
  unfold w492574 at w495259
  push Not at w495259
  obtain ⟨c, hc⟩ := w495259 (π j) (π k) hj'
  have w575102 : algebraMap K F (u j) ≠ 0 := by
    intro h; have := hu j; rw [h, map_zero] at this; exact zero_ne_one this
  have w369830 : u j ≠ 0 := fun h => w575102 (by rw [h, map_zero])
  refine ⟨u k / u j * c, ?_⟩
  have : b k / b j - algebraMap K F (u k / u j * c) =
      algebraMap K F (u k) / algebraMap K F (u j) * (a (π k) / a (π j) - algebraMap K F c) := by
    rw [hb, hb, map_mul, map_div₀]
    field_simp [ha (π j)]
  rw [this, map_mul, map_div₀, hu, hu, div_one, one_mul]
  exact hc

theorem w842475 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (ha : w897359 D a) (i : Fin 3)
    (s : Bool) (w495259 : ¬ w492574 S a) (h1 : e721402 S.w579066 (v992182 s (w002935 (algebraMap K F z) i a)) = 1)
    (d : S.Dir) : w875373 (e721402 (S.w d) (v992182 s (w002935 (algebraMap K F z) i a))) = 0 := by
  have w922698 : S.w579066 (algebraMap K F z) = 1 := by
    have w376869 : S.w579066 (algebraMap K F z) ^ 8 = 1 := by
      rw [← Valuation.map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg,
        Valuation.map_one]
    rcases lt_trichotomy (S.w579066 (algebraMap K F z)) 1 with h | h | h
    · exact absurd w376869 (pow_lt_one₀ zero_le h (by norm_num)).ne
    · exact h
    · exact absurd w376869 (one_lt_pow₀ h (by norm_num)).ne'
  set b := v992182 s (w002935 (algebraMap K F z) i a) with w860044
  have key : ∃ (π : Fin 4 → Fin 4) (u : Fin 4 → K), Function.Surjective π ∧
      (∀ k, S.w579066 (algebraMap K F (u k)) = 1) ∧ ∀ k, b k = algebraMap K F (u k) * a (π k) := by
    fin_cases i <;> cases s
    · exact ⟨![0, 1, 2, 3], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [w860044, v992182, w002935]⟩
    · exact ⟨![2, 3, 0, 1], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [w860044, v992182, w002935, w023256]⟩
    · exact ⟨![0, 2, 1, 3], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [w860044, v992182, w002935]⟩
    · exact ⟨![1, 3, 0, 2], ![1, 1, 1, 1], by decide, fun k => by fin_cases k <;> simp,
        fun k => by fin_cases k <;> simp [w860044, v992182, w002935, w023256]⟩
    · exact ⟨![0, 3, 2, 1], ![1, z, 1, z], by decide, fun k => by fin_cases k <;> simp [w922698],
        fun k => by fin_cases k <;> simp [w860044, v992182, w002935]⟩
    · exact ⟨![2, 1, 0, 3], ![1, z, 1, z], by decide, fun k => by fin_cases k <;> simp [w922698],
        fun k => by fin_cases k <;> simp [w860044, v992182, w002935, w023256]⟩
  obtain ⟨π, u, hπ, hu, hb⟩ := key
  have w156631 : ∀ k, b k ≠ 0 := by
    intro k h
    rw [hb] at h
    rcases mul_eq_zero.mp h with h | h
    · have := hu k; rw [h, map_zero] at this; exact zero_ne_one this
    · exact ha.ne _ h
  have hmax : ∃ j : Fin 4, (j = 0 ∨ j = 1) ∧ S.w579066 (b j) = n746359 S.w579066 b := by
    have hn : n746359 S.w579066 b ≠ 0 := ne_of_gt (lt_of_lt_of_le
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (w156631 0)))
      (Finset.le_sup (f := fun i => S.w579066 (b i)) (Finset.mem_univ 0)))
    have he : max (S.w579066 (b 0)) (S.w579066 (b 1)) = n746359 S.w579066 b := by
      unfold e721402 at h1; rwa [div_eq_one_iff_eq hn] at h1
    rcases max_choice (S.w579066 (b 0)) (S.w579066 (b 1)) with h | h
    · exact ⟨0, Or.inl rfl, h ▸ he⟩
    · exact ⟨1, Or.inr rfl, h ▸ he⟩
  obtain ⟨j, hj, hjm⟩ := hmax
  have hem := w130665 S b w156631 j hj hjm
    (w120495 S a b ha.ne w495259 π hπ u hu hb j hjm) d
  rw [hem]
  first | (simp [w875373]; rfl) | simp [w875373]

theorem w373018 {X c e e' L : Γ} (hX : X ≠ 0) (h : X = c * e ^ 4 * L ^ 2)
    (he : e < e') :
    X < c * e' ^ 4 * L ^ 2 := by
  have hc : c ≠ 0 := by rintro rfl; simp at h; exact hX h
  have hL : L ≠ 0 := by rintro rfl; simp at h; exact hX h
  rw [h]
  have h4 : e ^ 4 < e' ^ 4 := pow_lt_pow_left₀ he zero_le (by norm_num)
  have hc' : 0 < c := zero_lt_iff.mpr hc
  have hL' : 0 < L ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hL)
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h4 hc') hL'

theorem w194304 {X c e e' L : Γ} (h : X < c * e ^ 4 * L ^ 2) (he : e ≤ e') :
    X < c * e' ^ 4 * L ^ 2 := lt_of_lt_of_le h (by gcongr)

theorem w060305 {V : Type} [Finite V] {β : Type} [LinearOrder β] (f : V → β)
    (P : V → Prop) (h : ∀ x, (∀ y, f y < f x → P y) → P x) : ∀ x, P x := by
  have wf : WellFounded (fun y x : V => f y < f x) := by
    have : IsTrans V (fun y x : V => f y < f x) := ⟨fun _ _ _ h1 h2 => h1.trans h2⟩
    have : Std.Irrefl (fun y x : V => f y < f x) := ⟨fun _ h => lt_irrefl _ h⟩
    exact Finite.wellFounded_of_trans_of_irrefl _
  intro x
  exact wf.induction x h


theorem w132495 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {B : Set F} {T : (F → F) → Set F} (C : Complex 2 K F D B T) (H : Core C) (a : Fin 4 → F)
    (b : Bool → Fin 4 → F)
    (X L : Γ) (hX : X ≠ 0) (h2 : ∀ x y, (C.S x).w579066 2 = (C.S y).w579066 2)
    (w424931 : ∀ s x y (d : (C.S x).Dir) (d' : (C.S y).Dir), C.Edge ⟨x, d⟩ ⟨y, d'⟩ →
      w875373 (e721402 ((C.S y).w d') (b s)) = -w875373 (e721402 ((C.S x).w d) (b s)) ∧
      (0 < w875373 (e721402 ((C.S x).w d) (b s)) → e721402 (C.S y).w579066 (b s) < e721402 (C.S x).w579066 (b s)) ∧
      (w875373 (e721402 ((C.S x).w d) (b s)) < 0 → e721402 (C.S x).w579066 (b s) < e721402 (C.S y).w579066 (b s)) ∧
      (w623087 ((C.S x).w d) (b s) → w623087 ((C.S y).w d') (b s)) ∧
      ((C.S x).w d (w129178 D (b s)) = X → (C.S y).w d' (w129178 D (b s)) = X))
    (w764736 : ∀ s x (d : (C.S x).Dir), 0 < w875373 (e721402 ((C.S x).w d) (b s)) → ∃ e', C.Edge ⟨x, d⟩ e')
    (w107963 : ∀ s x (d : (C.S x).Dir), w623087 ((C.S x).w d) (b s) → w875373 (e721402 ((C.S x).w d) (b s)) < 0 →
      ∃ e', C.Edge ⟨x, d⟩ e')
    (w752278 : ∀ s x, w623087 (C.S x).w579066 (b s) → ∀ d, w623087 ((C.S x).w d) (b s))
    (w498994 : ∀ s x, w623087 (C.S x).w579066 (b s) → e721402 (C.S x).w579066 (b s) < 1 → ∀ d,
      w875373 (e721402 ((C.S x).w d) (b s)) ≠ 0 →
        ∃ d', w875373 (e721402 ((C.S x).w d') (b s)) * w875373 (e721402 ((C.S x).w d) (b s)) < 0)
    (w901543 : ∀ s x, ¬ w492574 (C.S x) a → e721402 (C.S x).w579066 (b s) = 1 →
      ∀ d, w875373 (e721402 ((C.S x).w d) (b s)) = 0)
    (hle : ∀ s x, e721402 (C.S x).w579066 (b s) ≤ 1)
    (w650225 : ∀ s x d0, e721402 (C.S x).w579066 (b s) < 1 → ¬ w623087 (C.S x).w579066 (b s) →
      w623087 ((C.S x).w d0) (b s) →
      X = (C.S x).w579066 2 * e721402 (C.S x).w579066 (b s) ^ 4 * L ^ 2 ∧
      ((∃ d, (w623087 ((C.S x).w d) (b s) ∧ w875373 (e721402 ((C.S x).w d) (b s)) < 0) ∧
          (C.S x).w d (w129178 D (b s)) = X) ∨
        ∃ d d', d ≠ d' ∧ (w623087 ((C.S x).w d) (b s) ∧ w875373 (e721402 ((C.S x).w d) (b s)) < 0) ∧
          (w623087 ((C.S x).w d') (b s) ∧ w875373 (e721402 ((C.S x).w d') (b s)) < 0)))
    (w071467 : ∀ s x, w623087 (C.S x).w579066 (b s) →
      (C.S x).w579066 (w129178 D (b s)) < X ∨ ∀ d, (C.S x).w d (w129178 D (b s)) = X)
    (w196670 : ∀ s x, w492574 (C.S x) a → (C.S x).w579066 (w129178 D (b s)) < X)
    (hw0 : ∀ s x d, (C.S x).w d (w129178 D (b s)) = X → (C.S x).w579066 (w129178 D (b s)) = X)
    (hsplit : ∀ x, w492574 (C.S x) a → ∃ d1 d2 : (C.S x).Dir, d1 ≠ d2 ∧
      0 < w875373 (e721402 ((C.S x).w d1) (b false)) ∧
      0 < w875373 (e721402 ((C.S x).w d2) (b true)) ∧ ∀ s, w623087 (C.S x).w579066 (b s))
    (w155384 : ∃ x, w492574 (C.S x) a) :
    ∃ x s, ∃ d0 : (C.S x).Dir, e721402 (C.S x).w579066 (b s) < 1 ∧ ¬ w623087 (C.S x).w579066 (b s) ∧
      w623087 ((C.S x).w d0) (b s) ∧ ∀ d, w430492 (C.S x) (b s) d → v949032 (C.S x) d := by
  have hfin : Finite C.V := C.finite
  have w494919 : ∀ s x, (∃ d, 0 < w875373 (e721402 ((C.S x).w d) (b s)) ∧ w623087 ((C.S x).w d) (b s) ∧
      (C.S x).w d (w129178 D (b s)) = X) →
      X < (C.S x).w579066 2 * e721402 (C.S x).w579066 (b s) ^ 4 * L ^ 2 → False := by
    intro s
    refine w060305 (fun x => OrderDual.toDual (e721402 (C.S x).w579066 (b s))) _ ?_
    rintro x IH ⟨d, hd, hN, w660390⟩ hlt
    have hw := hw0 s x d w660390
    rcases (hle s x).lt_or_eq with hem | hem
    · by_cases w595136 : w623087 (C.S x).w579066 (b s)
      · rcases w071467 s x w595136 with h | h
        · exact absurd hw h.ne
        · obtain ⟨d', hd'⟩ := w498994 s x w595136 hem d hd.ne'
          have hneg : w875373 (e721402 ((C.S x).w d') (b s)) < 0 := by
            by_contra hc; have := not_lt.mp hc; nlinarith
          obtain ⟨e', w681963⟩ := w107963 s x d' (w752278 s x w595136 d') hneg
          obtain ⟨w088828, -, w974735, hNe, hXe⟩ := w424931 s x e'.1 d' e'.2 w681963
          exact IH e'.1 (OrderDual.toDual_lt_toDual.mpr (w974735 hneg))
            ⟨e'.2, by rw [w088828]; omega, hNe (w752278 s x w595136 d'), hXe (h d')⟩
            (w194304 (h2 e'.1 x ▸ hlt) (w974735 hneg).le)
      · have := (w650225 s x d hem w595136 hN).1
        exact lt_irrefl _ (this ▸ hlt)
    · by_cases w495259 : w492574 (C.S x) a
      · exact absurd hw (w196670 s x w495259).ne
      · have := w901543 s x w495259 hem d
        omega
  have w641150 : ∀ s y, ¬ H.core y → e721402 (C.S y).w579066 (b s) < 1 → w875373 (e721402 ((C.S y).w (H.up y)) (b s)) < 0 →
      w623087 ((C.S y).w (H.up y)) (b s) → ∃ r, ¬ H.core r ∧ H.height r ≤ H.height y ∧
      e721402 (C.S r).w579066 (b s) < 1 ∧ ¬ w623087 (C.S r).w579066 (b s) ∧ ∃ d0, w623087 ((C.S r).w d0) (b s) := by
    intro s
    refine w060305 H.height _ ?_
    intro y IH hc hem hu w070485
    by_cases w595136 : w623087 (C.S y).w579066 (b s)
    · obtain ⟨d, hd⟩ := w498994 s y w595136 hem (H.up y) hu.ne
      have hpos : 0 < w875373 (e721402 ((C.S y).w d) (b s)) := by
        by_contra h; have := not_lt.mp h; nlinarith
      obtain ⟨e', w681963⟩ := w764736 s y d hpos
      rcases H.side _ _ w681963 with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨w924030, -⟩
      · obtain ⟨w088828, hdn, -, hNe, -⟩ := w424931 s y e'.1 d e'.2 w681963
        rw [hu'] at w088828 hNe
        obtain ⟨r, hr1, w367731, w347094⟩ := IH e'.1 hh hc' ((hdn hpos).trans hem) (by rw [w088828]; omega)
          (hNe (w752278 s y w595136 d))
        exact ⟨r, hr1, w367731.trans hh.le, w347094⟩
      · have w425502 : d = H.up y := hdu
        rw [w425502] at hpos; omega
      · exact absurd w924030 hc
    · exact ⟨y, hc, le_rfl, hem, w595136, _, w070485⟩
  have w375690 : ∀ s y, ¬ H.core y → 0 < w875373 (e721402 ((C.S y).w (H.up y)) (b s)) →
      w623087 ((C.S y).w (H.up y)) (b s) →
      X < (C.S y).w579066 2 * e721402 (C.S y).w579066 (b s) ^ 4 * L ^ 2 →
      ∃ m, ¬ H.core m ∧ H.height m ≤ H.height y ∧ w492574 (C.S m) a := by
    intro s
    refine w060305 H.height _ ?_
    intro y IH hc hu w070485 hlt
    rcases (hle s y).lt_or_eq with hem | hem
    · by_cases w595136 : w623087 (C.S y).w579066 (b s)
      · obtain ⟨d, hd⟩ := w498994 s y w595136 hem (H.up y) hu.ne'
        have hneg : w875373 (e721402 ((C.S y).w d) (b s)) < 0 := by
          by_contra h; have := not_lt.mp h; nlinarith
        obtain ⟨e', w681963⟩ := w107963 s y d (w752278 s y w595136 d) hneg
        rcases H.side _ _ w681963 with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨w924030, -⟩
        · obtain ⟨w088828, -, w974735, hNe, -⟩ := w424931 s y e'.1 d e'.2 w681963
          rw [hu'] at w088828 hNe
          obtain ⟨m, hm1, w304552, w078760⟩ := IH e'.1 hh hc' (by rw [w088828]; omega) (hNe (w752278 s y w595136 d))
            (w194304 (h2 e'.1 y ▸ hlt) (w974735 hneg).le)
          exact ⟨m, hm1, w304552.trans hh.le, w078760⟩
        · have w425502 : d = H.up y := hdu
          rw [w425502] at hneg; omega
        · exact absurd w924030 hc
      · have := (w650225 s y _ hem w595136 w070485).1
        exact absurd (this ▸ hlt) (lt_irrefl _)
    · by_cases w495259 : w492574 (C.S y) a
      · exact ⟨y, hc, le_rfl, w495259⟩
      · have := w901543 s y w495259 hem (H.up y)
        omega
  have w217826 : ∀ s r d0, e721402 (C.S r).w579066 (b s) < 1 → ¬ w623087 (C.S r).w579066 (b s) →
      w623087 ((C.S r).w d0) (b s) →
      X = (C.S r).w579066 2 * e721402 (C.S r).w579066 (b s) ^ 4 * L ^ 2 ∧
      ∃ d d', d ≠ d' ∧ (w623087 ((C.S r).w d) (b s) ∧ w875373 (e721402 ((C.S r).w d) (b s)) < 0) ∧
        (w623087 ((C.S r).w d') (b s) ∧ w875373 (e721402 ((C.S r).w d') (b s)) < 0) := by
    intro s r d0 hem w595136 hN
    obtain ⟨hXe, h | h⟩ := w650225 s r d0 hem w595136 hN
    · obtain ⟨d, ⟨w070265, hneg⟩, w660390⟩ := h
      obtain ⟨e', w681963⟩ := w107963 s r d w070265 hneg
      obtain ⟨w088828, -, w974735, hNe, w150969⟩ := w424931 s r e'.1 d e'.2 w681963
      exact (w494919 s e'.1 ⟨e'.2, by rw [w088828]; omega, hNe w070265, w150969 w660390⟩
        (h2 e'.1 r ▸ w373018 hX hXe (w974735 hneg))).elim
    · exact ⟨hXe, h⟩
  have w846333 : ∀ s r (d : (C.S r).Dir) (e' : Σ x, (C.S x).Dir),
      X = (C.S r).w579066 2 * e721402 (C.S r).w579066 (b s) ^ 4 * L ^ 2 → w623087 ((C.S r).w d) (b s) →
      w875373 (e721402 ((C.S r).w d) (b s)) < 0 → C.Edge ⟨r, d⟩ e' → ¬ H.core e'.1 → e'.2 = H.up e'.1 →
      ∃ m, ¬ H.core m ∧ H.height m ≤ H.height e'.1 ∧ w492574 (C.S m) a := by
    intro s r d e' hXe w070265 hneg w681963 hc' hu'
    obtain ⟨w088828, -, w974735, hNe, -⟩ := w424931 s r e'.1 d e'.2 w681963
    rw [hu'] at w088828 hNe
    exact w375690 s e'.1 hc' (by rw [w088828]; omega) (hNe w070265)
      (h2 e'.1 r ▸ w373018 hX hXe (w974735 hneg))
  have hrd : ∀ s r d0, ¬ H.core r → e721402 (C.S r).w579066 (b s) < 1 → ¬ w623087 (C.S r).w579066 (b s) →
      w623087 ((C.S r).w d0) (b s) → ∃ m, ¬ H.core m ∧ H.height m < H.height r ∧ w492574 (C.S m) a := by
    intro s r d0 hc hem w595136 hN
    obtain ⟨hXe, d, d', w223204, ⟨w070265, hd⟩, ⟨w313178, hd'⟩⟩ := w217826 s r d0 hem w595136 hN
    have key : ∀ w396367 : (C.S r).Dir, w396367 ≠ H.up r → w623087 ((C.S r).w w396367) (b s) →
        w875373 (e721402 ((C.S r).w w396367) (b s)) < 0 →
        ∃ m, ¬ H.core m ∧ H.height m < H.height r ∧ w492574 (C.S m) a := by
      intro w396367 w713276 w815254 hn
      obtain ⟨e', w681963⟩ := w107963 s r w396367 w815254 hn
      rcases H.side _ _ w681963 with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨w924030, -⟩
      · obtain ⟨m, hm1, w304552, w078760⟩ := w846333 s r w396367 e' hXe w815254 hn w681963 hc' hu'
        exact ⟨m, hm1, lt_of_le_of_lt w304552 hh, w078760⟩
      · exact absurd hdu w713276
      · exact absurd w924030 hc
    by_cases h : d = H.up r
    · exact key d' (fun h' => w223204 (h.trans h'.symm)) w313178 hd'
    · exact key d h w070265 hd
  have hno : ∀ x, ¬ H.core x → ¬ w492574 (C.S x) a := by
    refine w060305 H.height _ ?_
    intro x IH hc w495259
    obtain ⟨d1, d2, w223204, hp1, hp2, hN⟩ := hsplit x w495259
    have key : ∀ s (d : (C.S x).Dir), d ≠ H.up x → 0 < w875373 (e721402 ((C.S x).w d) (b s)) → False := by
      intro s d w713276 hpos
      obtain ⟨e', w681963⟩ := w764736 s x d hpos
      rcases H.side _ _ w681963 with ⟨hc', hu', hh⟩ | ⟨-, hdu⟩ | ⟨w924030, -⟩
      · obtain ⟨w088828, hdn, -, hNe, -⟩ := w424931 s x e'.1 d e'.2 w681963
        rw [hu'] at w088828 hNe
        obtain ⟨r, hr1, w367731, w347094, w807921, d0, w578864⟩ :=
          w641150 s e'.1 hc' (lt_of_lt_of_le (hdn hpos) (hle s x))
          (by rw [w088828]; omega) (hNe (w752278 s x (hN s) d))
        obtain ⟨m, hm1, w304552, w078760⟩ := hrd s r d0 hr1 w347094 w807921 w578864
        exact IH m ((lt_of_lt_of_le w304552 w367731).trans hh) hm1 w078760
      · exact w713276 hdu
      · exact hc w924030
    by_cases h : d1 = H.up x
    · exact key true d2 (fun h' => w223204 (h.trans h'.symm)) hp2
    · exact key false d1 h hp1
  have hrc : ∀ s r d0, e721402 (C.S r).w579066 (b s) < 1 → ¬ w623087 (C.S r).w579066 (b s) →
      w623087 ((C.S r).w d0) (b s) →
      H.core r := by
    intro s r d0 hem w595136 hN
    by_contra hc
    obtain ⟨m, hm1, -, w078760⟩ := hrd s r d0 hc hem w595136 hN
    exact hno m hm1 w078760
  have w596599 : ∀ s x (d : (C.S x).Dir), H.core x → 0 < w875373 (e721402 ((C.S x).w d) (b s)) →
      w623087 ((C.S x).w d) (b s) → e721402 (C.S x).w579066 (b s) ≤ 1 → ∃ y, H.core y ∧
      e721402 (C.S y).w579066 (b s) < e721402 (C.S x).w579066 (b s) ∧ ∃ d', w875373 (e721402 ((C.S y).w d') (b s)) < 0 ∧
      w623087 ((C.S y).w d') (b s) := by
    intro s x d hcx hpos w070265 w399561
    obtain ⟨e', w681963⟩ := w764736 s x d hpos
    obtain ⟨w088828, hdn, -, hNe, -⟩ := w424931 s x e'.1 d e'.2 w681963
    rcases H.side _ _ w681963 with ⟨hc', hu', hh⟩ | ⟨w873159, -⟩ | ⟨-, w924030, -⟩
    · rw [hu'] at w088828 hNe
      obtain ⟨r, hr1, -, w347094, w807921, d0, w578864⟩ := w641150 s e'.1 hc' (lt_of_lt_of_le (hdn hpos) w399561)
        (by rw [w088828]; omega) (hNe w070265)
      exact absurd (hrc s r d0 w347094 w807921 w578864) hr1
    · exact absurd hcx w873159
    · exact ⟨e'.1, w924030, hdn hpos, e'.2, by rw [w088828]; omega, hNe w070265⟩
  have hcf : ∀ s x, H.core x → e721402 (C.S x).w579066 (b s) < 1 → (∃ d', w875373 (e721402 ((C.S x).w d') (b s)) < 0 ∧
      w623087 ((C.S x).w d') (b s)) → ∃ y, ∃ d0 : (C.S y).Dir, e721402 (C.S y).w579066 (b s) < 1 ∧
      ¬ w623087 (C.S y).w579066 (b s) ∧ w623087 ((C.S y).w d0) (b s) ∧
      ∀ d, w430492 (C.S y) (b s) d → v949032 (C.S y) d := by
    intro s
    refine w060305 (fun x => e721402 (C.S x).w579066 (b s)) _ ?_
    rintro x IH hcx hem ⟨d', hd', w313178⟩
    by_cases w595136 : w623087 (C.S x).w579066 (b s)
    · obtain ⟨d, hd⟩ := w498994 s x w595136 hem d' hd'.ne
      have hpos : 0 < w875373 (e721402 ((C.S x).w d) (b s)) := by
        by_contra h; have := not_lt.mp h; nlinarith
      obtain ⟨y, w924030, hlt, hy⟩ := w596599 s x d hcx hpos (w752278 s x w595136 d) hem.le
      exact IH y hlt w924030 (hlt.trans hem) hy
    · refine ⟨x, d', hem, w595136, w313178, fun d hg => ?_⟩
      have hg' : w623087 ((C.S x).w d) (b s) ∧ w875373 (e721402 ((C.S x).w d) (b s)) < 0 := hg
      obtain ⟨hXe, -⟩ := w217826 s x d' hem w595136 w313178
      obtain ⟨e', w681963⟩ := w107963 s x d hg'.1 hg'.2
      rcases H.side _ _ w681963 with ⟨hc', hu', -⟩ | ⟨w873159, -⟩ | ⟨-, -, hres, -⟩
      · obtain ⟨m, hm1, -, w078760⟩ := w846333 s x d e' hXe hg'.1 hg'.2 w681963 hc' hu'
        exact absurd w078760 (hno m hm1)
      · exact absurd hcx w873159
      · exact hres
  obtain ⟨x0, hx0⟩ := w155384
  have hc0 : H.core x0 := by_contra fun h => hno x0 h hx0
  obtain ⟨d1, -, -, hp1, -, hN⟩ := hsplit x0 hx0
  obtain ⟨y, w924030, hlt, hy⟩ := w596599 false x0 d1 hc0 hp1 (w752278 false x0 (hN false) d1) (hle false x0)
  obtain ⟨r, hr⟩ := hcf false y w924030 (lt_of_lt_of_le hlt (hle false x0)) hy
  exact ⟨r, false, hr⟩

theorem w277110 (hC : Choice) (hF : w825791) (hE : w883844) (hM : w156162) (hL : w614347)
    (hI : v061018) (hS : v905648) (hR : w661615) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) (z : K) (B : Set F)
    (C : Complex 2 K F D B fun δ => w982453 D δ a (algebraMap K F z)) (hz : z ^ 8 = -1) (ha : w897359 D a)
    (hm : w103961 K a) (hB : v929462 D a ⊆ B) (H : Core C) (X L : Γ) (i : Fin 3)
    (w875129 : ∀ x s, Flat (C.S x) (v992182 s (w002935 (algebraMap K F z) i a)) X ∧
      w783729 (C.S x) (v992182 s (w002935 (algebraMap K F z) i a)) L)
    (hlt : ∀ x, X < (C.S x).w579066 2 * L ^ 2)
    (w107963 : ∀ x s (d : (C.S x).Dir), w430492 (C.S x) (v992182 s (w002935 (algebraMap K F z) i a)) d →
      ∃ e', C.Edge ⟨x, d⟩ e')
    (w495259 : ∀ x s, w492574 (C.S x) a → w492574 (C.S x) (v992182 s (w002935 (algebraMap K F z) i a)) ∧
      v081207 (C.S x).w579066 (v992182 s (w002935 (algebraMap K F z) i a)) = 1) :
    ∃ x s, ∃ d0 : (C.S x).Dir, e721402 (C.S x).w579066 (v992182 s (w002935 (algebraMap K F z) i a)) < 1 ∧
      ¬ w623087 (C.S x).w579066 (v992182 s (w002935 (algebraMap K F z) i a)) ∧
      w623087 ((C.S x).w d0) (v992182 s (w002935 (algebraMap K F z) i a)) ∧
      ∀ d, w430492 (C.S x) (v992182 s (w002935 (algebraMap K F z) i a)) d → v949032 (C.S x) d := by
  have w714430 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w050337 : ∀ s, w897359 D (v992182 s (w002935 (algebraMap K F z) i a)) := fun s =>
    ((hC K F D (C.S C.root).w579066 (C.S C.root).δ0 a (algebraMap K F z)
      (by simpa using (C.S C.root).small) (C.S C.root).w121116 w714430 ha) (i, s)).1
  have hX : X ≠ 0 := (w875129 C.root false).1.1
  have w088828 : w875373 X = 0 := (w875129 C.root false).1.2.1
  have hIn := fun x s => hI K F D (C.S x) _ z X hz (w050337 s) L (w875129 x s).1 (w875129 x s).2
  obtain ⟨w155384, -⟩ := hL K F D a z B C hz ha hm hB H
  refine w132495 C H a (fun s => v992182 s (w002935 (algebraMap K F z) i a)) X L hX
    (fun x y => (w037713 a _ B C x).trans (w037713 a _ B C y).symm)
    (fun s x y d d' he => w486631 hM D a _ w714430 ha B C X hX w088828
      (D.map_algebraMap z) (i, s) (w050337 s) he)
    (fun s x d hd => w684948 hF hE D a z B C hz ha hm hB x (i, s) d hd.ne')
    (fun s x d h1 h2 => w107963 x s d ⟨h1, h2⟩)
    (fun s x h d => w414332 (C.S x) _ (w050337 s).ne h d)
    (fun s x hN hem d hd => w537613 (C.S x) _ (w050337 s) hN hem d hd)
    (fun s x w495259 h1 d => w842475 (C.S x) a z hz ha i s w495259 h1 d)
    (fun s x => w478060 _ _) ?_
    (fun s x hN => (hIn x s).1 hN)
    (fun s x h => (((hIn x s).2 (hlt x) (w495259 x s h).2).2 (w495259 x s h).1).1)
    (fun s x d h => w715165 (C.S x) _ X hX w088828 d h)
    (fun x h => w810620 hI (C.S x) a z hz i X L w050337 (w875129 x) (hlt x)
      (fun s => w495259 x s h)) w155384
  intro s x d0 hem hN w595136
  obtain ⟨h1, h2 | ⟨h3, -⟩⟩ := hR K F D (C.S x) _ z X hz (w050337 s) L d0 (w875129 x s).1 (w875129 x s).2 hem
    hN w595136
  · exact ⟨h1, Or.inl h2⟩
  · exact ⟨h1, Or.inr h3⟩

end w793890

open w793890 in
theorem w802616 : w955844 := by
  intro hC hF hE hM hL hI hS hR K F _ _ _ _ _ D a z B C hz ha hm hB H X i L w875129 x
  have w714430 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w050337 : ∀ s, w897359 D (v992182 s (w002935 (algebraMap K F z) i a)) := fun s =>
    ((hC K F D (C.S C.root).w579066 (C.S C.root).δ0 a (algebraMap K F z)
      (by simpa using (C.S C.root).small) (C.S C.root).w121116 w714430 ha) (i, s)).1
  have w969440 : ∀ y s, Flat (C.S y) (v992182 s (w002935 (algebraMap K F z) i a)) X ∧
      w783729 (C.S y) (v992182 s (w002935 (algebraMap K F z) i a)) L := by
    intro y s
    cases s
    · simpa [v992182] using w875129 y
    · have h0 : w897359 D (w002935 (algebraMap K F z) i a) := by simpa [v992182] using w050337 false
      simpa [v992182] using hS K F D (C.S y) (w002935 (algebraMap K F z) i a) z X hz h0 L (w875129 y).1 (w875129 y).2
  by_contra hx
  have hlt : ∀ y, X < (C.S y).w579066 2 * L ^ 2 := by
    intro y
    rw [w037713 a _ B C y, ← w037713 a _ B C x]
    exact not_le.mp hx
  obtain ⟨y, s, d0, hem, hN, w595136, hres⟩ := w277110 hC hF hE hM hL hI hS hR D a z B C hz ha hm
    hB H X L i w969440 hlt (fun y s d hd => w684948 hF hE D a z B C hz ha hm hB y (i, s) d hd.2.ne)
    (fun y s w495259 => w312398 (C.S y) a z hz ha (i, s) w495259)
  obtain ⟨w636690, w751357⟩ := hR K F D (C.S y) _ z X hz (w050337 s) L d0 (w969440 y s).1 (w969440 y s).2 hem hN w595136
  obtain ⟨w254759, h2, h3, hp⟩ := w053101 (C.S y) _ X L (w050337 s) (w969440 y s).1 (w969440 y s).2 hem hN w636690
  obtain ⟨κ, hl, hg⟩ := w804267 (C.S y) _ L (w050337 s) (w969440 y s).2 hem hN w254759 h2 h3 hp
  have w088828 : w875373 X = 0 := (w969440 y s).1.2.1
  rcases w751357 with ⟨d, hgd, hd⟩ | ⟨⟨d, -, -, hgd, -⟩, hnb⟩
  · exact w792576 (C.S y) _ X d κ (w050337 s) w088828 hem (h2.trans h3.symm) hl hg (hres d hgd) (Or.inl hd)
  · exact w792576 (C.S y) _ X d κ (w050337 s) w088828 hem (h2.trans h3.symm) hl hg (hres d hgd)
      (Or.inr (hnb d))

end w439130.w376741
