import P.M60787

noncomputable section

namespace w439130.w376741

open Classical w439130.w469703 w439130.w057554 IntermediateField


namespace w814078


def mk (r : ℝ) (n : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem w968866 {x : Γ} (hx : x ≠ 0) : x = mk (w553964 x) (-w875373 x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [mk, w553964, w875373, hx, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem w177997 {x : Γ} (hx : x ≠ 0) : ∃ r n, x = mk r n := ⟨_, _, w968866 hx⟩

theorem w857264 (r : ℝ) (n : ℤ) : w553964 (mk r n) = r := by
  simp [w553964, mk]

theorem w318744 (r : ℝ) (n : ℤ) : w875373 (mk r n) = -n := by
  simp [w875373, mk]

theorem v179638 (r : ℝ) (n : ℤ) : mk r n ≠ 0 := WithZero.coe_ne_zero

theorem v568652 {r r' : ℝ} {n n' : ℤ} : mk r n ≤ mk r' n' ↔ r < r' ∨ (r = r' ∧ n ≤ n') := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex

theorem v104093 {r r' : ℝ} {n n' : ℤ} : mk r n < mk r' n' ↔ r < r' ∨ (r = r' ∧ n < n') := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  exact Prod.Lex.toLex_lt_toLex

theorem v935861 (r r' : ℝ) (n n' : ℤ) : mk r n * mk r' n' = mk (r + r') (n + n') := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem v769813 : (1 : Γ) = mk 0 0 := rfl

theorem w025034 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w553964 (x * y) = w553964 x + w553964 y ∧ w875373 (x * y) = w875373 x + w875373 y := by
  obtain ⟨r, n, rfl⟩ := w177997 hx
  obtain ⟨r', n', rfl⟩ := w177997 hy
  rw [v935861]
  refine ⟨by simp [w857264], ?_⟩
  simp only [w318744]
  ring

theorem w982526 {x y : Γ} (hy : y ≠ 0) (h : x = 0 ∨ w553964 x < w553964 y) : x < y := by
  rcases h with h | h
  · rw [h]; exact zero_lt_iff.mpr hy
  · by_cases hx : x = 0
    · rw [hx]; exact zero_lt_iff.mpr hy
    obtain ⟨r, n, rfl⟩ := w177997 hx
    obtain ⟨r', n', rfl⟩ := w177997 hy
    simp only [w857264] at h
    exact v104093.mpr (Or.inl h)

theorem v884831 {x : Γ} (hx : x ≠ 0) (h : w553964 x = 0) : x ≤ 1 ↔ 0 ≤ w875373 x := by
  obtain ⟨r, n, rfl⟩ := w177997 hx
  simp only [w857264] at h
  subst h
  rw [v769813, v568652, w318744]
  simp only [lt_irrefl, false_or, true_and]
  omega



structure v232698 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K) : Prop where
  w222408 : z ^ 8 = -1
  w333840 : w897359 D a
  w157221 : w103961 K a
  place : w877358 K u
  reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1
  del : ∀ g, u (δ g) ≤ u g
  w681197 : ∀ g ∈ w982453 D δ a (algebraMap K F z), w875373 (w g) = w875373 (u g) ∧ (w g ≤ 1 → u g ≤ 1)

def w289150 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (b : Fin 4 → F) : Prop :=
  ∃ i k, b = w021641 k (w002935 ζ i a)

def w342312 {F : Type} [Field F] (w u : Valuation F Γ) (g : F) : Prop :=
  w875373 (w g) = w875373 (u g) ∧ (u g ≤ 1 → 0 ≤ w875373 (w g))

theorem w647175 {F : Type} [Field F] (L : List F) (e : Fin L.length → ℤ)
    (h : ∏ i, L.get i ^ e i = 0) : ∃ i, L.get i = 0 ∧ e i ≠ 0 := by
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp h
  refine ⟨i, ?_, ?_⟩
  · by_contra w713276
    exact zpow_ne_zero _ w713276 hi
  · intro he
    rw [he, zpow_zero] at hi
    exact one_ne_zero hi

theorem w389370 {F : Type} [Field F] (L : List F) (i : Fin L.length) :
    ∏ j, L.get j ^ (Pi.single i (1 : ℤ) : Fin L.length → ℤ) j = L.get i := by
  rw [Fintype.prod_eq_single i (fun j hj => by simp [hj])]
  simp

theorem w851397 {F : Type} [Field F] (L : List F) :
    (∀ x ∈ L, x ∈ w111896 1 L) ∧ (1 : F) ∈ w111896 0 L ∧
    (∀ (N M : ℕ) (g h : F), g ∈ w111896 N L → h ∈ w111896 M L → g * h ∈ w111896 (N + M) L) ∧
    (∀ (N : ℕ) (g : F), g ∈ w111896 N L → g⁻¹ ∈ w111896 N L) ∧
    (∀ (N M : ℕ) (g : F), N ≤ M → g ∈ w111896 N L → g ∈ w111896 M L) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := List.get_of_mem hx
    refine ⟨Pi.single i 1, fun j => ?_, (w389370 L i).symm⟩
    by_cases hj : j = i <;> simp [hj]
  · exact ⟨0, fun i => by simp, by simp⟩
  · rintro N M g h ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
    by_cases h0 : (∏ i, L.get i ^ e i) * ∏ i, L.get i ^ f i = 0
    · rw [h0]
      have hex : ∃ i, L.get i = 0 ∧ (e i ≠ 0 ∨ f i ≠ 0) := by
        rcases mul_eq_zero.mp h0 with h1 | h1
        · obtain ⟨i, hi, w429416⟩ := w647175 L e h1
          exact ⟨i, hi, Or.inl w429416⟩
        · obtain ⟨i, hi, w429416⟩ := w647175 L f h1
          exact ⟨i, hi, Or.inr w429416⟩
      obtain ⟨i, hi, w429416⟩ := hex
      have h1 : (1 : ℤ) ≤ ((N + M : ℕ) : ℤ) := by
        have hN : (0 : ℤ) ≤ N := Nat.cast_nonneg N
        have hM : (0 : ℤ) ≤ M := Nat.cast_nonneg M
        push_cast
        rcases w429416 with w429416 | w429416
        · have := he i
          have := Int.one_le_abs w429416
          linarith
        · have := hf i
          have := Int.one_le_abs w429416
          linarith
      refine ⟨Pi.single i 1, fun j => le_trans ?_ h1, ?_⟩
      · by_cases hj : j = i <;> simp [hj]
      · rw [w389370, hi]
    · refine ⟨e + f, fun i => ?_, ?_⟩
      · calc |(e + f) i| ≤ |e i| + |f i| := abs_add_le _ _
          _ ≤ N + M := add_le_add (he i) (hf i)
          _ = ((N + M : ℕ) : ℤ) := by push_cast; ring
      · rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Pi.add_apply]
        by_cases hi : L.get i = 0
        · have he0 : e i = 0 := by
            by_contra w713276
            apply h0
            exact mul_eq_zero.mpr
              (Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_zpow _ w713276])))
          have w029106 : f i = 0 := by
            by_contra w713276
            apply h0
            exact mul_eq_zero.mpr
              (Or.inr (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, zero_zpow _ w713276])))
          rw [he0, w029106]
          simp
        · exact (zpow_add₀ hi _ _).symm
  · rintro N g ⟨e, he, rfl⟩
    refine ⟨-e, fun i => by simpa using he i, ?_⟩
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.neg_apply, zpow_neg]
  · rintro N M g hNM ⟨e, he, rfl⟩
    exact ⟨e, fun i => (he i).trans (by exact_mod_cast hNM), rfl⟩

theorem w378788 {F : Type} [Field F] (k : Fin 4) :
    ∃ π : Equiv.Perm (Fin 4), ∀ (x : Fin 4 → F) j, w021641 k x j = x (π j) := by
  fin_cases k
  · exact ⟨1, fun x j => by fin_cases j <;> simp [w021641]⟩
  · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, fun x j => by
      fin_cases j <;> simp [w021641, Equiv.swap_apply_def]⟩
  · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, fun x j => by
      fin_cases j <;> simp [w021641, w023256, Equiv.swap_apply_def]⟩
  · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, fun x j => by
      fin_cases j <;> simp [w021641, Equiv.swap_apply_def]⟩

theorem w160287 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3) :
    ∃ (σ : Equiv.Perm (Fin 4)) (e : Fin 4 → ℕ), ∀ j, w002935 ζ i a j = ζ ^ e j * a (σ j) := by
  fin_cases i
  · exact ⟨1, fun _ => 0, fun j => by fin_cases j <;> simp [w002935]⟩
  · exact ⟨Equiv.swap 1 2, fun _ => 0, fun j => by
      fin_cases j <;> simp [w002935, Equiv.swap_apply_def]⟩
  · exact ⟨Equiv.swap 1 3, ![0, 1, 0, 1], fun j => by
      fin_cases j <;> simp [w002935, Equiv.swap_apply_def]⟩

theorem w861616 {F : Type} [Field F] (k k' : Fin 4) (x : Fin 4 → F) :
    ∃ k'', w021641 k (w021641 k' x) = w021641 k'' x := by
  fin_cases k <;> fin_cases k' <;>
  first
  | (refine ⟨0, ?_⟩; funext j; fin_cases j <;> simp [w021641, w023256] <;> done)
  | (refine ⟨1, ?_⟩; funext j; fin_cases j <;> simp [w021641, w023256] <;> done)
  | (refine ⟨2, ?_⟩; funext j; fin_cases j <;> simp [w021641, w023256] <;> done)
  | (refine ⟨3, ?_⟩; funext j; fin_cases j <;> simp [w021641, w023256] <;> done)

theorem w540959 {F : Type} [Field F] (k : Fin 4) (x : Fin 4 → F)
    (h : x 0 ^ 8 + x 3 ^ 8 = x 1 ^ 8 + x 2 ^ 8) :
    w021641 k x 0 ^ 8 + w021641 k x 3 ^ 8 = w021641 k x 1 ^ 8 + w021641 k x 2 ^ 8 := by
  fin_cases k <;> simp [w021641, w023256] <;>
    first | linear_combination h | linear_combination -h

theorem w667830 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (hz : ζ ^ 8 = -1) (h : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    w002935 ζ i a 0 ^ 8 + w002935 ζ i a 3 ^ 8 = w002935 ζ i a 1 ^ 8 + w002935 ζ i a 2 ^ 8 := by
  fin_cases i <;> simp [w002935]
  · linear_combination h
  · linear_combination h
  · linear_combination h + (a 1 ^ 8 - a 3 ^ 8) * hz

theorem w560367 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) :
    w289150 a ζ a ∧ (∀ q, w289150 a ζ (v157470 a ζ q)) ∧ (∀ b k, w289150 a ζ b → w289150 a ζ (w021641 k b)) ∧
    (∀ b, w289150 a ζ b → ∃ (σ : Equiv.Perm (Fin 4)) (e : Fin 4 → ℕ), ∀ j, b j = ζ ^ e j * a (σ j)) ∧
    (ζ ^ 8 = -1 → a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 → ∀ b, w289150 a ζ b →
      b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) := by
  refine ⟨⟨0, 0, by funext j; fin_cases j <;> simp [w021641, w002935]⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, s⟩
    cases s
    · exact ⟨i, 0, by simp [v157470, v992182, w021641]⟩
    · exact ⟨i, 2, by simp [v157470, v992182, w021641]⟩
  · rintro b k ⟨i, k', rfl⟩
    obtain ⟨k'', h⟩ := w861616 k k' (w002935 ζ i a)
    exact ⟨i, k'', h⟩
  · rintro b ⟨i, k, rfl⟩
    obtain ⟨π, hπ⟩ := w378788 (F := F) k
    obtain ⟨σ, e, he⟩ := w160287 a ζ i
    exact ⟨σ * π, e ∘ π, fun j => by rw [hπ, he]; rfl⟩
  · rintro hz ha b ⟨i, k, rfl⟩
    exact w540959 k _ (w667830 a ζ i hz ha)

theorem w735144 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) :
    (2 : F) ∈ w083519 D δ a ζ ∧ (∀ j, a j ∈ w083519 D δ a ζ) ∧ (∀ p q, v132842 D a p q ∈ w083519 D δ a ζ) ∧
    ∀ b, w289150 a ζ b → v641011 b ∈ w083519 D δ a ζ ∧ w163276 D δ b ∈ w083519 D δ a ζ ∧
      w104755 D δ b ∈ w083519 D δ a ζ ∧ w409785 D δ b ∈ w083519 D δ a ζ ∧
      w409785 D δ ![b 0, b 2, b 1, b 3] ∈ w083519 D δ a ζ ∧ ∀ m, m768693 D δ b m ∈ w083519 D δ a ζ := by
  refine ⟨by simp [w083519], fun j => ?_, fun p q => ?_, fun b hb => ?_⟩
  · simp only [w083519, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_ofFn]
    exact Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
  · simp only [w083519, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_ofFn]
    exact Or.inl (Or.inr ⟨p, List.mem_finRange p, q, rfl⟩)
  · obtain ⟨i, k, rfl⟩ := hb
    simp only [w083519, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_ofFn]
    refine ⟨?_, ?_, ?_, ?_, ?_, fun m => ?_⟩ <;>
      exact Or.inr ⟨i, List.mem_finRange i, k, List.mem_finRange k, by simp⟩

theorem w042654 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (b : Fin 4 → F) (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) (i j : Fin 4)
    (hij : u (b j) ≤ u (b i)) : u (v132842 D b i j) ≤ u (b i) ^ 2 := by
  by_cases hi : b i = 0
  · have hj : b j = 0 := by
      rw [hi, Valuation.map_zero] at hij
      exact (Valuation.zero_iff u).mp (le_antisymm hij zero_le)
    simp [v132842, hi, hj]
  · obtain ⟨q, hq⟩ : ∃ q, b j = q * b i := ⟨b j / b i, (div_mul_cancel₀ _ hi).symm⟩
    have hui : u (b i) ≠ 0 := (Valuation.ne_zero_iff u).mpr hi
    have w094685 : u q ≤ 1 := by
      have h1 : u q * u (b i) ≤ u (b i) := by rw [← Valuation.map_mul, ← hq]; exact hij
      calc u q = u q * u (b i) * (u (b i))⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hui, mul_one]
        _ ≤ u (b i) * (u (b i))⁻¹ := mul_le_mul' h1 le_rfl
        _ = 1 := mul_inv_cancel₀ hui
    have w618899 : v132842 D b i j = b i ^ 2 * D q := by
      simp only [v132842, hq, Derivation.leibniz, smul_eq_mul]
      ring
    rw [w618899, Valuation.map_mul, Valuation.map_pow]
    calc u (b i) ^ 2 * u (D q) ≤ u (b i) ^ 2 * 1 := mul_le_mul' le_rfl (reg q w094685)
      _ = u (b i) ^ 2 := mul_one _

theorem w860438 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (b : Fin 4 → F) (μ : Γ) (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1)
    (hb : ∀ j, u (b j) ≤ μ) (i j : Fin 4) : u (v132842 D b i j) ≤ μ ^ 2 := by
  rcases le_total (u (b j)) (u (b i)) with h | h
  · exact (w042654 D u b reg i j h).trans (pow_le_pow_left' (hb i) 2)
  · have hs : v132842 D b i j = -v132842 D b j i := by simp only [v132842]; ring
    rw [hs, Valuation.map_neg]
    exact (w042654 D u b reg j i h).trans               (pow_le_pow_left' (hb j) 2)

theorem w766503 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b c : Fin 4 → F) (k : Fin 4) :
    v015178 D b c k = c (k.succAbove 2) * v132842 D b (k.succAbove 0) (k.succAbove 1)
      - c (k.succAbove 1) * v132842 D b (k.succAbove 0) (k.succAbove 2)
      + c (k.succAbove 0) * v132842 D b (k.succAbove 1) (k.succAbove 2) := by
  simp only [v015178, Matrix.det_fin_three, v132842, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem w179032 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (μ : Γ)
    (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) (del : ∀ g, u (δ g) ≤ u g) (hb : ∀ j, u (b j) ≤ μ) :
    (∀ i j, u (v132842 D b i j) ≤ μ ^ 2) ∧ (∀ k, u (v015178 D b (δ ∘ b) k) ≤ μ ^ 3) ∧
    u (v641011 b) ≤ μ ^ 8 := by
  have w618899 := w860438 D u b μ reg hb
  refine ⟨w618899, fun k => ?_, ?_⟩
  · have ht : ∀ r p q, u (δ (b r) * v132842 D b p q) ≤ μ ^ 3 := by
      intro r p q
      rw [Valuation.map_mul]
      calc u (δ (b r)) * u (v132842 D b p q) ≤ μ * μ ^ 2 :=
            mul_le_mul' ((del _).trans (hb r)) (w618899 p q)
        _ = μ ^ 3 := (pow_succ' μ 2).symm
    rw [w766503]
    simp only [Function.comp_apply]
    exact Valuation.map_add_le u (Valuation.map_sub_le u (ht _ _ _) (ht _ _ _)) (ht _ _ _)
  · simp only [v641011]
    refine Valuation.map_sub_le u ?_ ?_ <;> rw [Valuation.map_pow] <;>
      exact pow_le_pow_left' (hb _) 8

theorem w528184 {F : Type} [Field F] (u : Valuation F Γ) {x c n : F} (hc : c ≠ 0)
    (hx : x * c = n) (hn : u n ≤ u c) : u x ≤ 1 := by
  have hpos : 0 < u c := zero_lt_iff.mpr ((Valuation.ne_zero_iff u).mpr hc)
  refine le_of_mul_le_mul_right (a := u c) ?_ hpos
  rw [← Valuation.map_mul, hx, one_mul]
  exact hn

theorem w715517 {F : Type} [Field F] (u : Valuation F Γ) {x y : F} {s t : Γ}
    (hx : u x ≤ s) (hy : u y ≤ t) : u (x * y) ≤ s * t := by
  rw [Valuation.map_mul]
  exact mul_le_mul' hx hy

theorem w653592 {F : Type} [Field F] (u : Valuation F Γ) {x : F} {s : Γ}
    (hx : u x ≤ s) (n : ℕ) : u (x ^ n) ≤ s ^ n := by
  rw [Valuation.map_pow]
  exact pow_le_pow_left' hx n

theorem w044265 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (μ : Γ) (h2 : u 2 = 1)
    (hm : ∀ k, u (v015178 D b (δ ∘ b) k) ≤ μ ^ 3) (k : Fin 4) : u (m768693 D δ b k) ≤ μ ^ 3 := by
  have h4 : u 4 = 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, Valuation.map_mul, h2, one_mul]
  unfold m768693
  rw [Valuation.map_mul, h4, one_mul]
  exact hm k

theorem w955540 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (μ : Γ)
    (reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) (del : ∀ g, u (δ g) ≤ u g) (h2 : u 2 = 1)
    (hb : ∀ j, u (b j) ≤ μ) (w713276 : ∀ j, b j ≠ 0) :
    (u (b 0) = μ → u (w104755 D δ b * b 0) ≤ 1) ∧ (u (b 2) = μ → u (w409785 D δ b * b 2) ≤ 1) ∧
    ((∀ j, u (b j) = μ) → u (w163276 D δ b) ≤ 1) := by
  obtain ⟨w618899, w159613, hbe⟩ := w179032 D u δ b μ reg del hb
  have hmi := w044265 D u δ b μ h2 w159613
  have hb1 : ∀ j, u (b j) ≤ μ ^ 1 := fun j => (pow_one μ).symm ▸ hb j
  refine ⟨fun h0 => ?_, fun h0 => ?_, fun w264725 => ?_⟩
  · refine w528184 u (c := b 0 ^ 6) (pow_ne_zero _ (w713276 0)) (n := m768693 D δ b 0 ^ 2 +
      b 1 * b 2 * v132842 D b 1 3 * v132842 D b 2 3) ?_ ?_
    · have := w713276 0
      unfold w104755
      field_simp
    · rw [Valuation.map_pow, h0]
      refine Valuation.map_add_le u ?_ ?_
      · have := w653592 u (hmi 0) 2
        rwa [← pow_mul] at this
      · have := w715517 u (w715517 u (w715517 u (hb1 1) (hb1 2))
          (w618899 1 3)) (w618899 2 3)
        rwa [← pow_add, ← pow_add, ← pow_add] at this
  · refine w528184 u (c := b 2 ^ 13) (pow_ne_zero _ (w713276 2)) (n := b 0 ^ 7 *
      m768693 D δ b 2 ^ 2 + v132842 D b 1 3 * (b 2 ^ 8 * b 3 * v132842 D b 0 1 + v641011 b * b 0 * v132842 D b 1 3))
      ?_ ?_
    · have := w713276 2
      unfold w409785
      field_simp
    · rw [Valuation.map_pow, h0]
      refine Valuation.map_add_le u ?_ ?_
      · have w911673 := w653592 u (hmi 2) 2
        rw [← pow_mul] at w911673
        have := w715517 u (w653592 u (hb 0) 7) w911673
        rwa [← pow_add] at this
      · have hA := w715517 u (w715517 u (w653592 u (hb 2) 8) (hb1 3))
          (w618899 0 1)
        have hB := w715517 u (w715517 u hbe (hb1 0)) (w618899 1 3)
        rw [← pow_add, ← pow_add] at hA hB
        have := w715517 u (w618899 1 3) (Valuation.map_add_le u hA hB)
        rwa [← pow_add] at this
  · by_cases hz : v641011 b = 0
    · unfold w163276
      rw [hz, zero_mul, zero_mul, zero_div, Valuation.map_zero]
      exact zero_le
    have w739633 : (2 : F) ≠ 0 := by
      intro h
      rw [h, Valuation.map_zero] at h2
      exact zero_ne_one h2
    have hμ : μ ≠ 0 := by
      rw [← w264725 1]
      exact (Valuation.ne_zero_iff u).mpr (w713276 1)
    have w605702 : u (lam D b) ≤ 1 := by
      refine w528184 u (c := b 1 * b 3) (mul_ne_zero (w713276 1) (w713276 3)) (n := v132842 D b 3 1)
        ?_ ?_
      · have := w713276 1
        have := w713276 3
        unfold lam
        field_simp
      · rw [Valuation.map_mul, w264725 1, w264725 3, ← pow_two]
        exact w618899 3 1
    have hg : u (v641011 b / b 3 ^ 8) ≤ 1 := by
      refine w528184 u (c := b 3 ^ 8) (pow_ne_zero _ (w713276 3)) (n := v641011 b) ?_ ?_
      · have := w713276 3
        field_simp
      · rw [Valuation.map_pow, w264725 3]
        exact hbe
    have hh : u (b 1 / b 3) ≤ 1 := by
      rw [Valuation.map_div, w264725 1, w264725 3, div_self hμ]
    have hN : u (δ (v641011 b / b 3 ^ 8) * D (b 1 / b 3) - δ (b 1 / b 3) * D (v641011 b / b 3 ^ 8))
        ≤ 1 := by
      refine le_trans (Valuation.map_sub u _ _) (max_le ?_ ?_)
      · rw [Valuation.map_mul]
        exact mul_le_one' (le_trans (del _) hg) (reg _ hh)
      · rw [Valuation.map_mul]
        exact mul_le_one' (le_trans (del _) hh) (reg _ hg)
    refine w528184 u (c := 2 * b 1 ^ 5) (mul_ne_zero w739633 (pow_ne_zero _ (w713276 1)))
      (n := lam D b * (δ (v641011 b / b 3 ^ 8) * D (b 1 / b 3) -
        δ (b 1 / b 3) * D (v641011 b / b 3 ^ 8)) * b 3 ^ 5) ?_ ?_
    · have := w713276 1
      have := w713276 3
      unfold w163276 symbol
      generalize δ (v641011 b / b 3 ^ 8) * D (b 1 / b 3) - δ (b 1 / b 3) * D (v641011 b / b 3 ^ 8) = N
      field_simp
    · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
        Valuation.map_pow, h2, w264725 1, w264725 3, one_mul]
      calc u (lam D b) * u _ * μ ^ 5 ≤ 1 * 1 * μ ^ 5 :=
            mul_le_mul' (mul_le_mul' w605702 hN) le_rfl
        _ = μ ^ 5 := by rw [one_mul, one_mul]

theorem w370092 (r : ℝ) (n : ℤ) (k : ℕ) : mk r n ^ k = mk (k * r) (k * n) := by
  induction k with
  | zero => rw [pow_zero, v769813]; simp
  | succ k ih =>
    rw [pow_succ, ih, v935861]
    push_cast
    congr 1 <;> ring

theorem w185906 {x : Γ} (h : x ^ 8 = 1) : x = 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨r, n, rfl⟩ := w177997 hx
  rw [w370092, v769813] at h
  have h1 := congrArg w553964 h
  have h2 := congrArg w875373 h
  simp only [w857264, w318744] at h1 h2
  push_cast at h1 h2
  have hr : r = 0 := by linarith
  have hn : n = 0 := by omega
  rw [hr, hn, v769813]

theorem w287159 {F : Type} [Field F] (v : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) :
    v ζ = 1 := by
  apply w185906
  rw [← map_pow, hz, Valuation.map_neg, map_one]

theorem w993172 {F : Type} [Field F] (v : Valuation F Γ) {ζ : F} (hz : v ζ = 1)
    {a b : Fin 4 → F} {σ : Equiv.Perm (Fin 4)} {e : Fin 4 → ℕ}
    (he : ∀ j, b j = ζ ^ e j * a (σ j)) (j : Fin 4) : v (b j) = v (a (σ j)) := by
  rw [he, map_mul, map_pow, hz, one_pow, one_mul]

theorem w091346 {F : Type} [Field F] (v : Valuation F Γ) {a b : Fin 4 → F}
    (σ : Equiv.Perm (Fin 4)) (w573381 : ∀ j, v (b j) = v (a (σ j))) : n746359 v b = n746359 v a := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    rw [w573381]
    exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun j _ => ?_
    have := Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ (σ.symm j))
    simpa [w573381] using this

theorem w759183 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) {x y : F} (hx : x ∈ w083519 D δ a ζ)
    (hy : y ∈ w083519 D δ a ζ) : x / y ∈ w982453 D δ a ζ ∧ x * y ∈ w982453 D δ a ζ := by
  obtain ⟨h1, -, hmul, hinv, hmono⟩ := w851397 (w083519 D δ a ζ)
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact hmono 2 200 _ (by norm_num) (hmul 1 1 _ _ (h1 x hx) (hinv 1 _ (h1 y hy)))
  · exact hmono 2 200 _ (by norm_num) (hmul 1 1 _ _ (h1 x hx) (h1 y hy))

theorem w537825 {F : Type} [Field F] (v : Valuation F Γ) {x y : F} (hy : y ≠ 0) :
    v (x / y) ≤ 1 ↔ v x ≤ v y := by
  have hvy : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
  rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr hvy)]

theorem w245141 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : v232698 D w u δ a z) (b : Fin 4 → F) (hb : w289150 a (algebraMap K F z) b) :
    (∀ j, b j ≠ 0) ∧ b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 ∧ n746359 w b = n746359 w a ∧
    n746359 u b = n746359 u a ∧ n746359 u a ≠ 0 ∧ (∀ j j', w (b j) ≤ w (b j') → u (b j) ≤ u (b j')) ∧
    (∀ j j', j ≠ j' → max (u (b j)) (u (b j')) = n746359 u a) ∧ u 2 = 1 ∧ w875373 (w 4) = 0 ∧ w 4 ≠ 0 := by
  set ζ := algebraMap K F z with w629573
  have w714430 : ζ ^ 8 = -1 := by rw [w629573, ← map_pow, h.w222408, map_neg, map_one]
  obtain ⟨-, -, -, w063764, w340610⟩ := w560367 a ζ
  obtain ⟨σ, e, he⟩ := w063764 b hb
  have w396909 : ζ ≠ 0 := by
    intro h0
    rw [h0] at w714430
    norm_num at w714430
  have hw := w993172 w (w287159 w w714430) he
  have hu := w993172 u (w287159 u w714430) he
  obtain ⟨h2g, w535100, -, -⟩ := w735144 D δ a ζ
  have hK : ∀ c : K, c ≠ 0 → algebraMap K F c ≠ 0 := fun c hc =>
    (map_ne_zero_iff _ (algebraMap K F).injective).mpr hc
  have h4 : (4 : F) ≠ 0 := by
    have := hK 4 (by norm_num)
    rwa [map_ofNat] at this
  have w313712 : ∀ c : K, c ≠ 0 → u (algebraMap K F c) = 1 := by
    intro c hc
    have w713276 : u (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff u).mpr (hK c hc)
    rw [w968866 w713276, h.place.1, h.place.2 c, neg_zero, v769813]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [he j]
    exact mul_ne_zero (pow_ne_zero _ w396909) (h.w333840.ne _)
  · exact w340610 w714430 h.w333840.eq b hb
  · exact w091346 w σ hw
  · exact w091346 u σ hu
  · intro h0
    have hle : u (a 0) ≤ n746359 u a := Finset.le_sup (f := fun i => u (a i)) (Finset.mem_univ 0)
    rw [h0, le_zero_iff, Valuation.zero_iff] at hle
    exact h.w333840.ne 0 hle
  · intro j j' w610183
    rw [hw, hw] at w610183
    rw [hu, hu]
    have w713276 := h.w333840.ne (σ j')
    have hmem := (w759183 D δ a ζ (w535100 (σ j)) (w535100 (σ j'))).1
    have hs := (h.w681197 _ hmem).2 ((w537825 w w713276).mpr w610183)
    exact (w537825 u w713276).mp hs
  · intro j j' w610183
    rw [hu, hu]
    exact h.w157221 u h.place (σ j) (σ j') (σ.injective.ne w610183)
  · have := w313712 2 two_ne_zero
    rwa [map_ofNat] at this
  · have hmem : (4 : F) ∈ w982453 D δ a ζ := by
      rw [show (4 : F) = 2 * 2 by norm_num]
      exact (w759183 D δ a ζ h2g h2g).2
    rw [(h.w681197 4 hmem).1]
    have := w313712 4 (by norm_num)
    rw [map_ofNat] at this
    rw [this, v769813, w318744, neg_zero]
  · exact (Valuation.ne_zero_iff w).mpr h4

theorem w684518 {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    {z : K} (hz : z ^ 8 = -1) : v (algebraMap K F z) = 1 := by
  have w376869 : v (algebraMap K F z) ^ 8 = 1 := by
    rw [← map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg, Valuation.map_one]
  rcases lt_trichotomy (v (algebraMap K F z)) 1 with h | h | h
  · exact absurd w376869 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd w376869 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem w792771 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (n : ℕ) (x : F) : D (algebraMap K F z ^ n * x) = algebraMap K F z ^ n * D x := by
  rw [← map_pow, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
    smul_eq_mul]

theorem w655690 {F : Type} [Field F] (L : List F) (N : ℕ) (g : F)
    (hg : g ∈ w111896 N L) : ∀ k : ℕ, g ^ k ∈ w111896 (k * N) L
  | 0 => by simpa using (w851397 L).2.1
  | k + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (w851397 L).2.2.1 _ _ _ _ (w655690 L N g hg k) hg

theorem w145638 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w u : Valuation F Γ) (T : Set F) (hP : w877358 K u)
    (hs : ∀ g ∈ T, w875373 (w g) = w875373 (u g) ∧ (w g ≤ 1 → u g ≤ 1)) {g c : F} (hg : g ∈ T)
    (hw : w c = 1) (hu : u c = 1) : w342312 w u (g * c) := by
  simp only [w342312, map_mul, hw, hu, mul_one]
  refine ⟨(hs g hg).1, fun h1 => ?_⟩
  by_cases h0 : u g = 0
  · have : g = 0 := (Valuation.zero_iff u).mp h0
    rw [this, map_zero]
    simp [w875373]
  · rw [(hs g hg).1]
    exact (v884831 h0 (hP.1 g)).mp h1

theorem w150649 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : v232698 D w u δ a z) (b : Fin 4 → F) (hb : w289150 a (algebraMap K F z) b) :
    (∀ j j', w342312 w u (b j / b j')) ∧ (∀ p q j, w342312 w u (v132842 D b p q / b j ^ 2)) ∧
    (∀ j, w342312 w u (v641011 b / b j ^ 8)) ∧ (∀ m j, w342312 w u (m768693 D δ b m / b j ^ 3)) ∧
    (∀ j, w342312 w u (w104755 D δ b * b j)) ∧ (∀ j, w342312 w u (w409785 D δ b * b j)) ∧
    (∀ j, w342312 w u (w409785 D δ ![b 0, b 2, b 1, b 3] * b j)) ∧ w342312 w u (w163276 D δ b) := by
  set ζ := algebraMap K F z with hζ
  obtain ⟨σ, e, he⟩ := (w560367 a ζ).2.2.2.1 b hb
  have hC := w735144 D δ a ζ
  have hA := w851397 (w083519 D δ a ζ)
  have g1 : ∀ x, x ∈ w083519 D δ a ζ → x ∈ w111896 1 (w083519 D δ a ζ) := hA.1
  have fin : ∀ N g, N ≤ 200 → g ∈ w111896 N (w083519 D δ a ζ) → g ∈ w982453 D δ a ζ :=
    fun N g hN hg => hA.2.2.2.2 N 200 g hN hg
  have S : ∀ g c, g ∈ w982453 D δ a ζ → w c = 1 → u c = 1 → w342312 w u (g * c) :=
    fun g c hg hw hu => w145638 w u _ h.place h.w681197 hg hw hu
  have hr : ∀ v : Valuation F Γ, v ζ = 1 := fun v => w684518 v h.w222408
  have hDz : ∀ (n : ℕ) (x : F), D (ζ ^ n * x) = ζ ^ n * D x := fun n x => w792771 D z n x
  have mul := hA.2.2.1
  have inv := hA.2.2.2.1
  have w857491 := w655690 (w083519 D δ a ζ)
  have ga : ∀ j, a j ∈ w111896 1 (w083519 D δ a ζ) := fun j => g1 _ (hC.2.1 j)
  have hc := hC.2.2.2 b hb
  refine ⟨fun j j' => ?_, fun p q j => ?_, fun j => ?_, fun m j => ?_, fun j => ?_, fun j => ?_,
    fun j => ?_, ?_⟩
  · have : b j / b j' = (a (σ j) * (a (σ j'))⁻¹) * (ζ ^ e j * (ζ ^ e j')⁻¹) := by
      simp only [he]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (ga _) (inv _ _ (ga _))))
      (by simp [hr]) (by simp [hr])
  · have : v132842 D b p q / b j ^ 2 =
        (v132842 D a (σ p) (σ q) * (a (σ j) ^ 2)⁻¹) * (ζ ^ e p * ζ ^ e q * ((ζ ^ e j) ^ 2)⁻¹) := by
      simp only [v132842, he, hDz]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ (hC.2.2.1 _ _))
      (inv _ _ (w857491 1 _ (ga _) 2)))) (by simp [hr]) (by simp [hr])
  · have : v641011 b / b j ^ 8 = (v641011 b * (a (σ j) ^ 8)⁻¹) * ((ζ ^ e j) ^ 8)⁻¹ := by
      rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.1)
      (inv _ _ (w857491 1 _ (ga _) 8)))) (by simp [hr]) (by simp [hr])
  · have : m768693 D δ b m / b j ^ 3 = (m768693 D δ b m * (a (σ j) ^ 3)⁻¹) * ((ζ ^ e j) ^ 3)⁻¹ := by
      rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ (hc.2.2.2.2.2 m))
      (inv _ _ (w857491 1 _ (ga _) 3)))) (by simp [hr]) (by simp [hr])
  · have : w104755 D δ b * b j = (w104755 D δ b * a (σ j)) * ζ ^ e j := by rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.2.2.1)         (ga _)))
      (by simp [hr]) (by simp [hr])
  · have : w409785 D δ b * b j = (w409785 D δ b * a (σ j)) * ζ ^ e j := by rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.2.2.2.1)       (ga _)))
      (by simp [hr]) (by simp [hr])
  · have : w409785 D δ ![b 0, b 2, b 1, b 3] * b j =
        (w409785 D δ ![b 0, b 2, b 1, b 3] * a (σ j)) * ζ ^ e j := by rw [he j]; ring
    rw [this]
    exact S _ _ (fin _ _ (by norm_num) (mul _ _ _ _ (g1 _ hc.2.2.2.2.1) (ga _)))
      (by simp [hr]) (by simp [hr])
  · rw [← mul_one (w163276 D δ b)]
    exact S _ _ (fin _ _ (by norm_num) (g1 _ hc.2.1)) (by simp) (by simp)

theorem w640036 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : v232698 D w u δ a z) (b : Fin 4 → F) (hb : w289150 a (algebraMap K F z) b) :
    ∃ w450000, w (b w450000) = n746359 w b ∧ u (b w450000) = n746359 u a ∧ ∀ j, u (b j) ≤ n746359 u a := by
  obtain ⟨_, _, _, hu, _, w472461, _⟩ := w245141 D w u δ a z h b hb
  obtain ⟨w450000, -, w532320⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (b i))
  have hle : ∀ j, u (b j) ≤ n746359 u a := fun j => by
    rw [← hu]
    exact Finset.le_sup (f := fun i => u (b i)) (Finset.mem_univ j)
  refine ⟨w450000, w532320.symm, le_antisymm (hle w450000) ?_, hle⟩
  rw [← hu]
  show Finset.univ.sup (fun i => u (b i)) ≤ u (b w450000)
  refine Finset.sup_le fun j _ => w472461 j w450000 ?_
  exact le_of_le_of_eq (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)) w532320

theorem w252533 {F : Type} [Field F] (w u : Valuation F Γ) (b : Fin 4 → F) (μ : Γ)
    (w450000 : Fin 4) (n : ℕ) (g : F) (hw : w (b w450000) = n746359 w b) (hu : u (b w450000) = μ) (hμ : μ ≠ 0)
    (hg : u g ≤ μ ^ n) (hs : w342312 w u (g / b w450000 ^ n)) : 0 ≤ w875373 (w g / n746359 w b ^ n) := by
  rw [← hw, ← Valuation.map_pow, ← Valuation.map_div]
  refine hs.2 ?_
  rw [Valuation.map_div, Valuation.map_pow, hu]
  exact (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero n hμ))).mpr hg

theorem w611778 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : v232698 D w u δ a z) (b : Fin 4 → F) (hb : w289150 a (algebraMap K F z) b) :
    0 ≤ w875373 (f670928 D w b) ∧ w875373 (e721402 w b) = 0 ∧ e721402 w b ≠ 0 ∧ 0 ≤ w875373 (o153732 D w b) ∧
    0 ≤ w875373 (o097893 w b) ∧ 0 ≤ w875373 (w153357 D w b) := by
  obtain ⟨w713276, _, _, _, hμ, w472461, hmax, _⟩ := w245141 D w u δ a z h b hb
  obtain ⟨w775088, w618899, hbe, _⟩ := w150649 D w u δ a z h b hb
  obtain ⟨w450000, hw, hu, hle⟩ := w640036 D w u δ a z h b hb
  obtain ⟨w750152, -, w714929⟩ := w179032 D u δ b (n746359 u a) h.reg h.del hle
  have hP : ∀ p q, 0 ≤ w875373 (w (v132842 D b p q) / n746359 w b ^ 2) := fun p q =>
    w252533 w u b _ w450000 2 _ hw hu hμ (w750152 p q) (w618899 p q w450000)
  have hem : ∃ j, w (b j) = max (w (b 0)) (w (b 1)) ∧ u (b j) = n746359 u a := by
    rcases le_total (w (b 0)) (w (b 1)) with w254759 | w754179
    · refine ⟨1, (max_eq_right w254759).symm, ?_⟩
      have := hmax 0 1 (by decide)
      rwa [max_eq_right (w472461 0 1 w254759)] at this
    · refine ⟨0, (max_eq_left w754179).symm, ?_⟩
      have := hmax 0 1 (by decide)
      rwa [max_eq_left (w472461 1 0 w754179)] at this
  obtain ⟨j, hj, w575102⟩ := hem
  have w057628 : e721402 w b = w (b j / b w450000) := by
    show max (w (b 0)) (w (b 1)) / n746359 w b = _
    rw [Valuation.map_div, hw, hj]
  refine ⟨?_, ?_, ?_, ?_, w252533 w u b _ w450000 8 _ hw hu hμ w714929 (hbe w450000), hP 0 1⟩
  · obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
    show 0 ≤ w875373 ((Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) / n746359 w b ^ 2)
    rw [hq]
    exact hP q.1 q.2
  · rw [w057628, (w775088 j w450000).1, Valuation.map_div, w575102, hu, div_self hμ, v769813, w318744, neg_zero]
  · rw [w057628]
    exact (Valuation.ne_zero_iff w).mpr (div_ne_zero (w713276 j) (w713276 w450000))
  · show 0 ≤ w875373 (max (w (v132842 D b 0 1)) (w (v132842 D b 2 3)) / n746359 w b ^ 2)
    rcases max_choice (w (v132842 D b 0 1)) (w (v132842 D b 2 3)) with hm | hm <;> rw [hm]
    · exact hP 0 1
    · exact hP 2 3

theorem w023362 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    ∃ j, w (b j) = n746359 w b := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (b i))
  exact ⟨j, hj.symm⟩

theorem w073349 {F : Type} [Field F] (w u : Valuation F Γ) (b : Fin 4 → F)
    (hmono : ∀ j j', w (b j) ≤ w (b j') → u (b j) ≤ u (b j')) (w271445 : Fin 4)
    (hj0 : w (b w271445) = n746359 w b) : u (b w271445) = n746359 u b := by
  apply le_antisymm
  · exact Finset.le_sup (f := fun i => u (b i)) (Finset.mem_univ w271445)
  · refine Finset.sup_le fun j _ => hmono j w271445 ?_
    rw [hj0]
    exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem w845499 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (w340610 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h0 : w (b 0) ≠ n746359 w b)
    (h2 : w (b 2) ≠ n746359 w b) : w (b 1) = n746359 w b := by
  have hle : ∀ j, w (b j) ≤ n746359 w b := fun j =>
    Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)
  by_contra h1
  obtain ⟨w271445, hj0⟩ := w023362 w b
  have h3 : w (b 3) = n746359 w b := by
    fin_cases w271445
    exacts [absurd hj0 h0, absurd hj0 h1, absurd hj0 h2, hj0]
  have w702372 : w (b 0) < n746359 w b := lt_of_le_of_ne (hle 0) h0
  have l1 : w (b 1) < n746359 w b := lt_of_le_of_ne (hle 1) h1
  have w079641 : w (b 2) < n746359 w b := lt_of_le_of_ne (hle 2) h2
  have e1 : w (b 0 ^ 8 + b 3 ^ 8) = n746359 w b ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right, map_pow, h3]
    rw [map_pow, map_pow, h3]
    exact pow_lt_pow_left₀ w702372 zero_le (by norm_num)
  have e2 : w (b 1 ^ 8 + b 2 ^ 8) < n746359 w b ^ 8 := by
    apply Valuation.map_add_lt
    · rw [map_pow]; exact pow_lt_pow_left₀ l1 zero_le (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ w079641 zero_le (by norm_num)
  rw [w340610] at e1
  exact absurd e1 (ne_of_lt e2)

theorem w772789 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : v232698 D w u δ a z) (b : Fin 4 → F) (hb : w289150 a (algebraMap K F z) b) :
    (∀ k, 0 ≤ w875373 (w544947 D w δ b k)) ∧ 0 ≤ w875373 (w743370 D w δ b) := by
  obtain ⟨w713276, w340610, -, w247376, w948946, hmono, -, hu2, -, -⟩ := w245141 D w u δ a z h b hb
  obtain ⟨-, -, -, w317188, w091380, w297803, w517187, -⟩ := w150649 D w u δ a z h b hb
  have hbu : ∀ j, u (b j) ≤ n746359 u b := fun j =>
    Finset.le_sup (f := fun i => u (b i)) (Finset.mem_univ j)
  have hE := w955540 D u δ b (n746359 u b) h.reg h.del hu2 hbu w713276
  constructor
  · intro k
    obtain ⟨w271445, hj0⟩ := w023362 w b
    have w891142 := w073349 w u b hmono w271445 hj0
    have hD := (w179032 D u δ b (n746359 u b) h.reg h.del hbu).2.1 k
    have w265392 : u 4 = 1 := by
      have h4 : (4 : F) = 2 * 2 := by norm_num
      rw [h4, map_mul, hu2, one_mul]
    have hle : u (m768693 D δ b k / b w271445 ^ 3) ≤ 1 := by
      rw [map_div₀, map_pow, w891142, m768693, map_mul, w265392, one_mul]
      exact div_le_one_of_le₀ hD zero_le
    have hk := (w317188 k w271445).2 hle
    rw [map_div₀, map_pow, hj0] at hk
    exact hk
  · unfold w743370
    split_ifs with hA hB
    · have hk := (w091380 0).2 (hE.1 (w073349 w u b hmono 0 hA))
      rw [map_mul, hA, mul_comm] at hk
      exact hk
    · have hk := (w297803 2).2 (hE.2.1 (w073349 w u b hmono 2 hB))
      rw [map_mul, hB, mul_comm] at hk
      exact hk
    · have hw1 := w845499 w b w340610 hA hB
      have hb' : ∀ j, u (![b 0, b 2, b 1, b 3] j) ≤ n746359 u b := by
        intro j
        fin_cases j <;> simp [hbu]
      have hne' : ∀ j, ![b 0, b 2, b 1, b 3] j ≠ 0 := by
        intro j
        fin_cases j <;> simp [w713276]
      have w745764 := w955540 D u δ ![b 0, b 2, b 1, b 3] (n746359 u b) h.reg h.del hu2 hb' hne'
      have hu1 : u (b 1) = n746359 u b := w073349 w u b hmono 1 hw1
      have hle : u (w409785 D δ ![b 0, b 2, b 1, b 3] * b 1) ≤ 1 := w745764.2.1 hu1
      have hk := (w517187 1).2 hle
      rw [map_mul, hw1, mul_comm] at hk
      exact hk

theorem w550549 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) :
    n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => v (c i)) (Finset.mem_univ _)

theorem w780372 {F : Type} [Field F] (v : Valuation F Γ) (x y : F)
    (h : v (x ^ 8 - y ^ 8) < max (v x) (v y) ^ 8) : v x = v y := by
  by_contra w713276
  rcases lt_or_gt_of_ne w713276 with hlt | hlt
  · have w376869 : v (x ^ 8) < v (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ w376869, map_pow, max_eq_right hlt.le] at h
    exact lt_irrefl _ h
  · have w376869 : v (y ^ 8) < v (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ w376869, map_pow, max_eq_left hlt.le] at h
    exact lt_irrefl _ h

theorem w533211 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w u : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (z : K)
    (h : v232698 D w u δ a z) (b : Fin 4 → F) (hb : w289150 a (algebraMap K F z) b) :
    w022940 D w δ b → o097893 w b < e721402 w b ^ 8 → 0 ≤ w875373 (w (w163276 D δ b)) := by
  intro hR hnb
  obtain ⟨w713276, w340610, -, -, -, hmono, hmax, hu2, -, -⟩ := w245141 D w u δ a z h b hb
  have hw0 : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (w713276 0)
  have hN : n746359 w b ≠ 0 := by
    have hle : w (b 0) ≤ n746359 w b := by
      rw [w550549]; exact le_max_of_le_left (le_max_left _ _)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hw0) hle)
  have w595136 : 0 < n746359 w b ^ 8 := pow_pos (zero_lt_iff.mpr hN) 8
  have hbe : w (v641011 b) < max (w (b 0)) (w (b 1)) ^ 8 := by
    unfold o097893 e721402 at hnb
    rw [div_pow] at hnb
    exact (div_lt_div_iff_of_pos_right w595136).mp hnb
  have w254759 : w (b 0) = w (b 1) := w780372 w _ _ hbe
  have w128292 : max (w (b 2)) (w (b 3)) = n746359 w b := by
    unfold w022940 at hR
    split_ifs at hR with hem
    · unfold e721402 at hem
      rw [div_lt_one₀ (zero_lt_iff.mpr hN), w550549] at hem
      rw [w550549]
      have hP : max (w (b 0)) (w (b 1)) < max (w (b 2)) (w (b 3)) := by
        rcases lt_max_iff.mp hem with h' | h'
        · exact absurd h' (lt_irrefl _)
        · exact h'
      exact (max_eq_right hP.le).symm
    · have w532917 : n746359 w (w023256 b) = n746359 w b := by
        rw [w550549, w550549]
        simp only [w023256, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        exact max_comm _ _
      have hA := hR.1
      unfold e721402 at hA
      rw [w532917, div_eq_one_iff_eq hN] at hA
      simpa only [w023256, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hA
  have h23 : w (b 2) = w (b 3) := by
    apply w780372 w
    have w729057 : v641011 b = b 2 ^ 8 - b 3 ^ 8 := by unfold v641011; linear_combination w340610
    rw [← w729057, w128292]
    have hM : max (w (b 0)) (w (b 1)) ≤ n746359 w b := by rw [w550549]; exact le_max_left _ _
    exact lt_of_lt_of_le hbe (pow_le_pow_left₀ zero_le hM 8)
  have w132607 : u (b 0) = u (b 1) := le_antisymm (hmono 0 1 w254759.le) (hmono 1 0 w254759.ge)
  have w298944 : u (b 2) = u (b 3) := le_antisymm (hmono 2 3 h23.le) (hmono 3 2 h23.ge)
  have w704676 := hmax 0 1 (by decide)
  have w417024 := hmax 2 3 (by decide)
  rw [← w132607, max_self] at w704676
  rw [← w298944, max_self] at w417024
  have w264725 : ∀ j, u (b j) = n746359 u a := by
    intro j
    fin_cases j
    exacts [w704676, w132607 ▸ w704676, w417024, w298944 ▸ w417024]
  have hE := (w955540 D u δ b (n746359 u a) h.reg h.del hu2 (fun j => (w264725 j).le) w713276).2.2 w264725
  exact (w150649 D w u δ a z h b hb).2.2.2.2.2.2.2.2 hE

theorem w961650 : w875373 (0 : Γ) = 0 := by simp [w875373]

theorem w689878 : w875373 (1 : Γ) = 0 := by rw [v769813, w318744, neg_zero]

theorem w364828 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w875373 (x * y) = w875373 x + w875373 y :=
  (w025034 hx hy).2

theorem w279756 (x : Γ) : w875373 x⁻¹ = -w875373 x := by
  by_cases hx : x = 0
  · rw [hx, inv_zero, w961650, neg_zero]
  have h1 := w364828 hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, w689878] at h1
  omega

theorem w856039 (x : Γ) (n : ℕ) : w875373 (x ^ n) = n * w875373 x := by
  by_cases hx : x = 0
  · subst hx
    rcases n with _ | n
    · rw [pow_zero, w689878, w961650, mul_zero]
    · rw [zero_pow (Nat.succ_ne_zero n), w961650, mul_zero]
  induction n with
  | zero => rw [pow_zero, w689878]; simp
  | succ n ih =>
    rw [pow_succ, w364828 (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem w754259 {x y : Γ} (hx : 0 ≤ w875373 x) (hy : 0 ≤ w875373 y) : 0 ≤ w875373 (x * y) := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul, w961650]
  by_cases h1 : y = 0
  · rw [h1, mul_zero, w961650]
  rw [w364828 h0 h1]
  omega

theorem w265425 {x : Γ} (hx : 0 ≤ w875373 x) (n : ℕ) : 0 ≤ w875373 (x ^ n) := by
  rw [w856039]
  exact mul_nonneg (Int.natCast_nonneg n) hx

theorem w322226 {x y : Γ} (hx : 0 ≤ w875373 x) (hy : 0 ≤ w875373 y) : 0 ≤ w875373 (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem w994963 {ι : Type} (s : Finset ι) (f : ι → Γ) (hf : ∀ i, 0 ≤ w875373 (f i)) :
    0 ≤ w875373 (s.sup f) := by
  apply Finset.sup_induction (p := fun x : Γ => 0 ≤ w875373 x)
  · have hb : (⊥ : Γ) = 0 := le_antisymm bot_le zero_le
    show 0 ≤ w875373 ⊥
    rw [hb, w961650]
  · intro x hx y hy
    rcases le_total x y with h | h
    · rw [sup_of_le_right h]; exact hy
    · rw [sup_of_le_left h]; exact hx
  · intro i _
    exact hf i

theorem w739122 {e n m f : Γ} (he : 0 ≤ w875373 e) (hn : 0 ≤ w875373 n) (hm : w875373 m = 0)
    (hm0 : m ≠ 0) (hf : w875373 f = 0) (w029106 : f ≠ 0) :
    0 ≤ w875373 (e ^ 4 * n ^ 2 / (m ^ 4 * max n (f * m ^ 8))) := by
  by_cases he0 : e = 0
  · rw [he0, zero_pow (by norm_num), zero_mul, zero_div, w961650]
  by_cases w143865 : n = 0
  · rw [w143865, zero_pow (by norm_num), mul_zero, zero_div, w961650]
  have hc : w875373 (f * m ^ 8) = 0 := by
    rw [w364828 w029106 (pow_ne_zero _ hm0), w856039, hf, hm]
    simp
  have w646646 : max n (f * m ^ 8) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr w143865) (le_max_left _ _))
  have hM : w875373 (max n (f * m ^ 8)) = w875373 n ∨ w875373 (max n (f * m ^ 8)) = 0 := by
    rcases le_total n (f * m ^ 8) with h | h
    · right; rw [max_eq_right h, hc]
    · left; rw [max_eq_left h]
  rw [div_eq_mul_inv, w364828 (mul_ne_zero (pow_ne_zero _ he0) (pow_ne_zero _ w143865))
    (inv_ne_zero (mul_ne_zero (pow_ne_zero _ hm0) w646646)), w279756,
    w364828 (pow_ne_zero _ he0) (pow_ne_zero _ w143865),
    w364828 (pow_ne_zero _ hm0) w646646, w856039, w856039,
    w856039, hm]
  push_cast
  rcases hM with h | h <;> rw [h] <;> omega

theorem w905557 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (h4 : w875373 (w 4) = 0) (w110434 : w 4 ≠ 0)
    (hc : ∀ b, w289150 a ζ b → 0 ≤ w875373 (f670928 D w b) ∧ w875373 (e721402 w b) = 0 ∧ e721402 w b ≠ 0 ∧
      0 ≤ w875373 (o153732 D w b) ∧ 0 ≤ w875373 (o097893 w b) ∧ 0 ≤ w875373 (w153357 D w b) ∧ (∀ k, 0 ≤ w875373 (w544947 D w δ b k)) ∧
      0 ≤ w875373 (w743370 D w δ b) ∧ (w022940 D w δ b → o097893 w b < e721402 w b ^ 8 → 0 ≤ w875373 (w (w163276 D δ b)))) :
    0 ≤ w875373 (w486531 D w δ a ζ) ∧ 0 ≤ w875373 (v676901 D w δ a ζ) := by
  have hB := w560367 a ζ
  have hz2 : ∀ b, w289150 a ζ b → w022940 D w δ b → 0 ≤ w875373 (w211410 D w δ b) := by
    intro b hb hR
    obtain ⟨hep, hem, w304012, hnn, hnb, -, -, -, w357600⟩ := hc b hb
    unfold w211410
    refine w322226 (w322226 (w265425 (w754259 hnn hep) 2) ?_) ?_
    · unfold p531163
      exact w739122 hep hnb hem w304012 h4 w110434
    · split_ifs with hlt
      · exact w265425 (w357600 hR hlt) 2
      · rw [w961650]
  have w595813 : ∀ b, w289150 a ζ b → 0 ≤ w875373 (w130820 D w δ b) := by
    intro b hb
    unfold w130820
    exact w994963 _ _ fun k => (hc _ (hB.2.2.1 b k hb)).2.2.2.2.2.2.2.1
  obtain ⟨w178584, -, -, -, -, -, w219464, -, -⟩ := hc a hB.1
  refine ⟨?_, ?_⟩
  · unfold w486531
    split_ifs with h1 h2
    · exact hz2 _ (hB.2.1 _) h1.choose_spec
    · obtain ⟨-, -, -, -, -, hpn, hmn, -, -⟩ := hc _ (hB.2.1 h2.choose)
      exact w265425 (w322226 (w754259 hpn w178584)
        (w265425 (hmn 2) 2)) 2
    · exact w265425 (w322226 w178584 (w994963 _ _ w219464)) 4
  · unfold v676901
    split_ifs with h1 h2
    · unfold w359541
      split_ifs
      · obtain ⟨hep, -, -, hnn, -⟩ := hc _ (hB.2.1 h1.choose)
        exact w754259 hnn hep
      · exact w595813 _ (hB.2.1 _)
    · exact w595813 _ (hB.2.1 _)
    · exact w595813 _ hB.1

end w814078

theorem w814078 : w883844 := by
  intro K F _ _ _ _ _ D S a z X hz w050337 w779270 d n hn w234761
  obtain ⟨u, hlg, hcst, hD, w450383, w144707⟩ := w234761
  have reg : ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
    intro g hg
    by_cases w105040 : D g = 0
    · rw [w105040, map_zero]; exact zero_le
    have hg0 : g ≠ 0 := fun h0 => w105040 (by rw [h0, map_zero])
    have w046248 : u g ≠ 0 := (Valuation.ne_zero_iff u).mpr hg0
    have w913254 : u (D g) ≠ 0 := (Valuation.ne_zero_iff u).mpr w105040
    rw [w814078.v884831 w046248 (hlg g)] at hg
    rw [w814078.v884831 w913254 (hlg _)]
    exact le_trans hn ((hD g w105040).1 hg)
  have hS : w814078.v232698 D (S.w d) u (S.δ d) a z :=
    ⟨hz, w050337, w779270, ⟨hlg, hcst⟩, reg, w450383, w144707⟩
  have hB := w814078.w560367 a (algebraMap K F z)
  have hc : ∀ b, w814078.w289150 a (algebraMap K F z) b → _ := fun b hb =>
    let h1 := w814078.w611778 D (S.w d) u (S.δ d) a z hS b hb
    let h2 := w814078.w772789 D (S.w d) u (S.δ d) a z hS b hb
    let h3 := w814078.w533211 D (S.w d) u (S.δ d) a z hS b hb
    And.intro h1.1 (And.intro h1.2.1 (And.intro h1.2.2.1 (And.intro h1.2.2.2.1 (And.intro
      h1.2.2.2.2.1 (And.intro h1.2.2.2.2.2 (And.intro h2.1 (And.intro h2.2 h3)))))))
  have hF := w814078.w245141 D (S.w d) u (S.δ d) a z hS a hB.1
  obtain ⟨hx, he⟩ := w814078.w905557 D (S.w d) (S.δ d) a (algebraMap K F z)
    hF.2.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2 hc
  refine ⟨hx, he, (w814078.w611778 D (S.w d) u (S.δ d) a z hS a hB.1).1, fun q => ?_⟩
  have hq := w814078.w611778 D (S.w d) u (S.δ d) a z hS _ (hB.2.1 q)
  exact ⟨hq.2.1, hq.2.2.2.1, hq.2.2.2.2.1⟩

end w439130.w376741
