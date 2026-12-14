import P.M60787

noncomputable section

namespace w439130.w376741

open Classical w439130.w469703 w439130.w057554 IntermediateField

namespace w303923

theorem w114375 {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (w553964 γ, -w875373 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [w553964, w875373]

theorem v171196 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : w553964 γ = w553964 γ') :
    γ ≤ γ' ↔ w875373 γ' ≤ w875373 γ := by
  have e : γ ≤ γ' ↔ toLex (w553964 γ, -w875373 γ) ≤ toLex (w553964 γ', -w875373 γ') := by
    conv_lhs => rw [w114375 h, w114375 h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [e, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h1 | ⟨-, h2⟩)
    · exact absurd hl (ne_of_lt h1)
    · omega
  · intro h2
    exact Or.inr ⟨hl, by omega⟩

theorem w494901 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : w553964 γ = w553964 γ') (ho : w875373 γ = w875373 γ') :
    γ = γ' := by
  rw [w114375 h, w114375 h', hl, ho]

theorem w914346 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (g : F) (h : ∀ d, 0 ≤ w875373 (S.w d g)) (d : S.Dir) :
    w875373 (S.w d g) = 0 := by
  by_contra w713276
  have hp := finsum_pos h ⟨d, lt_of_le_of_ne (h d) (Ne.symm w713276)⟩ (S.fin g)
  rw [S.sum g] at hp
  exact lt_irrefl _ hp

theorem w876535 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (Y : Γ) (hY : Y ≠ 0) (w088828 : w875373 Y = 0)
    (f : S.Dir → Γ) (w029106 : ∀ d, f d ≠ 0) (hf : ∀ d, f d ≤ Y) (hlg : ∀ d, w553964 (f d) = w553964 Y)
    (g : F) (hg0 : g ≠ 0) (hgl : w553964 (S.w579066 g) = w553964 Y) (hg : ∀ d, S.w d g ≤ f d) (d : S.Dir) :
    f d = Y := by
  have hw0 : ∀ d, S.w d g ≠ 0 := fun d => by simpa using hg0
  have hwl : ∀ d, w553964 (S.w d g) = w553964 (f d) := fun d => by rw [S.size, hgl, hlg]
  have h1 : ∀ d, 0 ≤ w875373 (f d) := fun d => by
    have := (v171196 (w029106 d) hY (hlg d)).mp (hf d); omega
  have h2 : ∀ d, w875373 (f d) ≤ w875373 (S.w d g) := fun d => (v171196 (hw0 d) (w029106 d) (hwl d)).mp (hg d)
  have h3 := w914346 S g (fun d => le_trans (h1 d) (h2 d)) d
  exact w494901 (w029106 d) hY (hlg d) (by have := h1 d; have := h2 d; omega)

theorem w708520 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (a : Fin 4 → F) (ζ : F) (X : Γ) (ht : Top S a ζ X)
    (hR : ∀ d, ¬ ∃ q, w022940 D (S.w d) (S.δ d) (v157470 a ζ q))
    (hx : ∀ d, X ^ 2 ≤ w486531 D (S.w d) (S.δ d) a ζ) (d : S.Dir) :
    v426013 D (S.w d) (S.δ d) a ζ X :=
  ⟨hR d, le_antisymm (ht.1.2.2.2 d) (hx d), ht.2.2.2 d⟩


theorem w226359 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · have h := fun i => Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

theorem w339240 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hz : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one' h1 (by norm_num)))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow' h1 (by norm_num)))

theorem w187641 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (x : F) : D (algebraMap K F z * x) = algebraMap K F z * D x := by
  rw [Derivation.leibniz, Derivation.map_algebraMap]
  simp

theorem w751183 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ (σ τ : Fin 4 → Fin 4) (c : Fin 4 → F), (∀ i, σ (τ i) = i) ∧ (∀ i, c i = 1 ∨ c i = ζ) ∧
      ∀ i, v157470 a ζ q i = c i * a (σ i) := by
  rcases q with ⟨i, s⟩
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], ![0, 1, 2, 3], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [v157470, v992182, w002935]⟩
  · exact ⟨![2, 3, 0, 1], ![2, 3, 0, 1], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [v157470, v992182, w002935, w023256]⟩
  · exact ⟨![0, 2, 1, 3], ![0, 2, 1, 3], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [v157470, v992182, w002935]⟩
  · exact ⟨![1, 3, 0, 2], ![2, 0, 3, 1], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [v157470, v992182, w002935, w023256]⟩
  · exact ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [v157470, v992182, w002935]⟩
  · exact ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [v157470, v992182, w002935, w023256]⟩

theorem w994898 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (q : Fin 3 × Bool) : n746359 w (v157470 a ζ q) = n746359 w a := by
  obtain ⟨σ, τ, c, hστ, hc, hb⟩ := w751183 a ζ q
  have hw : ∀ i, w (v157470 a ζ q i) = w (a (σ i)) := fun i => by
    rw [hb, map_mul]
    rcases hc i with h | h <;> simp [h, hζ]
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      (hw i).trans_le (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _))
  · refine Finset.sup_le fun i _ => ?_
    rw [← hστ i, ← hw]
    exact Finset.le_sup (f := fun i => w (v157470 a ζ q i)) (Finset.mem_univ _)

theorem w646547 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hζ : w (algebraMap K F z) = 1)
    (q : Fin 3 × Bool) : f670928 D w (v157470 a (algebraMap K F z) q) = f670928 D w a := by
  obtain ⟨σ, τ, c, hστ, hc, hb⟩ := w751183 a (algebraMap K F z) q
  have hD : ∀ i, D (v157470 a (algebraMap K F z) q i) = c i * D (a (σ i)) := fun i => by
    rw [hb]
    rcases hc i with h | h
    · simp [h]
    · rw [h, w187641]
  have hw : ∀ i j, w (v132842 D (v157470 a (algebraMap K F z) q) i j) = w (v132842 D a (σ i) (σ j)) :=
    fun i j => by
    have e : v132842 D (v157470 a (algebraMap K F z) q) i j = c i * c j * v132842 D a (σ i) (σ j) := by
      unfold v132842
      rw [hD i, hD j, hb i, hb j]
      ring
    rw [e, map_mul, map_mul]
    rcases hc i with h | h <;> rcases hc j with h' | h' <;> simp [h, h', hζ]
  unfold f670928
  rw [w994898 w a _ hζ q]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun p _ => (hw p.1 p.2).trans_le
      (Finset.le_sup (f := fun p : Fin 4 × Fin 4 => w (v132842 D a p.1 p.2))
        (Finset.mem_univ (σ p.1, σ p.2)))
  · refine Finset.sup_le fun p _ => ?_
    have := Finset.le_sup
      (f := fun p : Fin 4 × Fin 4 => w (v132842 D (v157470 a (algebraMap K F z) q) p.1 p.2))
      (Finset.mem_univ (τ p.1, τ p.2))
    calc w (v132842 D a p.1 p.2) = w (v132842 D (v157470 a (algebraMap K F z) q) (τ p.1) (τ p.2)) := by
          rw [hw, hστ, hστ]
      _ ≤ _ := this

theorem w374973 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (i j : Fin 4) : v132842 D b j i = - v132842 D b i j := by
  unfold v132842; ring


theorem w071765 {F : Type} [Field F] (w : Valuation F Γ) (g A B : F) (G : Γ)
    (hg : w g ≤ G) (e : g = A + B) : w A ≤ max G (w B) := by
  have h : A = g - B := by rw [e]; ring
  rw [h]
  exact (Valuation.map_sub w g B).trans (max_le_max hg le_rfl)

theorem w001625 {F : Type} [Field F] (w : Valuation F Γ) (g A B C : F) (G : Γ)
    (hg : w g ≤ G) (e : g = A + B + C) : w B ≤ max G (max (w A) (w C)) := by
  have h : B = g - A - C := by rw [e]; ring
  rw [h]
  calc w (g - A - C) ≤ max (w (g - A)) (w C) := Valuation.map_sub w _ _
    _ ≤ max (max (w g) (w A)) (w C) := max_le_max (Valuation.map_sub w _ _) le_rfl
    _ ≤ max G (max (w A) (w C)) :=
      max_le (max_le (le_max_of_le_left hg) (le_max_of_le_right (le_max_left _ _)))
        (le_max_of_le_right (le_max_right _ _))

theorem w558158 {F : Type} [Field F] (w : Valuation F Γ) (x y z : F) (g : Γ)
    (hx : w x < g) (hy : w y < g) (hz : w z < g) : w (x + y - z) < g := by
  rw [sub_eq_add_neg]
  exact Valuation.map_add_lt w (Valuation.map_add_lt w hx hy) (by rwa [Valuation.map_neg])

theorem w885256 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (w376869 : (8 : F) ≠ 0) (μ n m : Γ) (h0 : w (b 0) ≤ μ) (h1 : w (b 1) ≤ μ) (hμ : μ < n)
    (h2 : w (b 2) = n) (h3 : w (b 3) = n) (w304552 : w (v132842 D b 0 2) ≤ m) (w078760 : w (v132842 D b 1 3) ≤ m)
    (i j : Fin 4) : w (v132842 D b i j) ≤ m := by
  have hn : 0 < n := lt_of_le_of_lt zero_le hμ
  have w610931 : 0 < n ^ 7 := pow_pos hn 7
  have w530423 : μ ^ 7 ≤ n ^ 7 := pow_le_pow_left' hμ.le 7
  have hS : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) = 0 := by
    have hd := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.reduceSub] at hd
    have w017203 : (8 : F) * (b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) -
        b 2 ^ 7 * D (b 2)) = 0 := by
      push_cast at hd
      linear_combination hd
    exact (mul_eq_zero.mp w017203).resolve_left w376869
  have w575353 : b 3 ^ 7 * v132842 D b 0 3 = b 1 ^ 7 * v132842 D b 0 1 + b 2 ^ 7 * v132842 D b 0 2 := by
    unfold v132842; linear_combination b 0 * hS - D (b 0) * heq
  have r1 : b 2 ^ 7 * v132842 D b 1 2 = b 0 ^ 7 * v132842 D b 1 0 + b 3 ^ 7 * v132842 D b 1 3 := by
    unfold v132842; linear_combination -(b 1) * hS + D (b 1) * heq
  have r2 : b 3 ^ 7 * v132842 D b 2 3 = b 1 ^ 7 * v132842 D b 2 1 - b 0 ^ 7 * v132842 D b 2 0 := by
    unfold v132842; linear_combination b 2 * hS - D (b 2) * heq
  have w794211 : b 2 * v132842 D b 0 1 = b 0 * v132842 D b 2 1 - b 1 * v132842 D b 2 0 := by
    unfold v132842; ring
  have hp : ∀ i j, w (v132842 D b j i) = w (v132842 D b i j) := fun i j => by
    rw [w374973, Valuation.map_neg]
  have hs : ∀ i j, w (v132842 D b i j) ≤ m → w (v132842 D b j i) ≤ m := fun i j h => by rw [hp]; exact h
  have e1 : n ^ 7 * w (v132842 D b 1 2) ≤ max (μ ^ 7 * w (v132842 D b 0 1)) (n ^ 7 * m) := by
    have h := congrArg w r1
    rw [map_mul, map_pow, h2] at h
    rw [h]
    refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul, map_pow, hp 0 1]; exact mul_le_mul_left (pow_le_pow_left' h0 7) _
    · rw [map_mul, map_pow, h3]; exact mul_le_mul_right w078760 _
  have e2 : n * w (v132842 D b 0 1) ≤ μ * max (w (v132842 D b 1 2)) m := by
    have h := congrArg w w794211
    rw [map_mul, h2] at h
    rw [h]
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [map_mul, map_mul, hp 1 2, hp 0 2, mul_max]
    exact max_le_max (mul_le_mul' h0 le_rfl) (mul_le_mul' h1 w304552)
  have w254759 : w (v132842 D b 0 1) ≤ m := by
    by_contra hc
    push Not at hc
    have h12 : w (v132842 D b 1 2) ≤ w (v132842 D b 0 1) := by
      have h : n ^ 7 * w (v132842 D b 1 2) ≤ n ^ 7 * w (v132842 D b 0 1) :=
        e1.trans (max_le (mul_le_mul_left w530423 _) (mul_le_mul_right hc.le _))
      exact le_of_mul_le_mul_left h w610931
    have hp0 : 0 < w (v132842 D b 0 1) := lt_of_le_of_lt zero_le hc
    have h : n * w (v132842 D b 0 1) ≤ μ * w (v132842 D b 0 1) :=
      e2.trans (mul_le_mul_right (max_le h12 hc.le) _)
    exact absurd h (not_le.mpr (mul_lt_mul_of_pos_right hμ hp0))
  have h12 : w (v132842 D b 1 2) ≤ m := by
    have h : n ^ 7 * w (v132842 D b 1 2) ≤ n ^ 7 * m :=
      e1.trans (max_le (mul_le_mul' w530423 w254759) le_rfl)
    exact le_of_mul_le_mul_left h w610931
  have w214862 : w (v132842 D b 0 3) ≤ m := by
    have h := congrArg w w575353
    rw [map_mul, map_pow, h3] at h
    have h' : n ^ 7 * w (v132842 D b 0 3) ≤ n ^ 7 * m := by
      rw [h]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_pow]; exact mul_le_mul' ((pow_le_pow_left' h1 7).trans w530423) w254759
      · rw [map_mul, map_pow, h2]; exact mul_le_mul_right w304552 _
    exact le_of_mul_le_mul_left h' w610931
  have h23 : w (v132842 D b 2 3) ≤ m := by
    have h := congrArg w r2
    rw [map_mul, map_pow, h3] at h
    have h' : n ^ 7 * w (v132842 D b 2 3) ≤ n ^ 7 * m := by
      rw [h]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_pow, hp 1 2]; exact mul_le_mul' ((pow_le_pow_left' h1 7).trans w530423) h12
      · rw [map_mul, map_pow, hp 0 2]; exact mul_le_mul' ((pow_le_pow_left' h0 7).trans w530423) w304552
    exact le_of_mul_le_mul_left h' w610931
  have hd : ∀ i, w (v132842 D b i i) ≤ m := fun i => by simp [v132842]
  fin_cases i <;> fin_cases j <;>
    first
    | exact hd _ | exact w254759 | exact h12 | exact w214862 | exact h23 | exact w304552 | exact w078760
    | exact hs _ _ w254759 | exact hs _ _ h12 | exact hs _ _ w214862 | exact hs _ _ h23
    | exact hs _ _ w304552 | exact hs _ _ w078760

theorem w047803 (t X M T p w066881 w894543 A B : Γ) (ht : t < 1) (hM : M < 1) (hX : X ≠ 0)
    (hx : max (p * T) (w066881 ^ 2) = X) (hR : ¬ (p < M * T ∧ w066881 < M * T))
    (h1 : w066881 ^ 2 ≤ max (t * X) (M * T * p)) (h2 : w894543 ^ 2 ≤ max (t * X) (M * T * p))
    (hA : A * p ≤ max (t * X) (max (M ^ 7 * w894543 ^ 2) (M ^ 9 * T ^ 2)))
    (hB : B * p ≤ max (t * X) (max (M ^ 7 * w066881 ^ 2) (M ^ 9 * T ^ 2)))
    (hT : T ≤ max A B) : False := by
  have w966046 : 0 < X := zero_lt_iff.mpr hX
  have htX : t * X < X := mul_lt_of_lt_one_left w966046 ht
  have hlt : ∀ (k : ℕ) (y : Γ), k ≠ 0 → y ≤ X → M ^ k * y < X := fun k y hk hy =>
    lt_of_le_of_lt (mul_le_mul_right hy _) (mul_lt_of_lt_one_left w966046 (pow_lt_one' hM hk))
  have hpT : p * T ≤ X := hx ▸ le_max_left _ _
  have w738071 : M * T * p < X := by
    have h := hlt 1 (p * T) one_ne_zero hpT
    rwa [pow_one, mul_comm p T, ← mul_assoc] at h
  have w304552 : w066881 ^ 2 < X := lt_of_le_of_lt h1 (max_lt htX w738071)
  have w078760 : w894543 ^ 2 < X := lt_of_le_of_lt h2 (max_lt htX w738071)
  have hXe : p * T = X := by
    rcases max_choice (p * T) (w066881 ^ 2) with h | h
    · rw [h] at hx; exact hx
    · rw [h] at hx; exact absurd hx (ne_of_lt w304552)
  have hc : M ^ 9 * T ^ 2 < X := by
    rcases not_and_or.mp hR with h | h <;> push Not at h
    · have e : M ^ 9 * T ^ 2 = M ^ 8 * (M * T * T) := by
        rw [mul_assoc M, ← sq, ← mul_assoc, ← pow_succ]
      rw [e]
      exact hlt 8 _ (by norm_num) (le_trans (mul_le_mul_left h T) hpT)
    · have e : M ^ 9 * T ^ 2 = M ^ 7 * (M * T) ^ 2 := by
        rw [mul_pow, ← mul_assoc, ← pow_add]
      rw [e]
      exact lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left' h 2) _)
        (hlt 7 _ (by norm_num) w304552.le)
  have w840784 : p * A < X := by
    rw [mul_comm]
    exact lt_of_le_of_lt hA (max_lt htX (max_lt (hlt 7 _ (by norm_num) w078760.le) hc))
  have w386718 : p * B < X := by
    rw [mul_comm]
    exact lt_of_le_of_lt hB (max_lt htX (max_lt (hlt 7 _ (by norm_num) w304552.le) hc))
  have h : p * T < X := by
    refine lt_of_le_of_lt (mul_le_mul_right hT p) ?_
    rw [mul_max]
    exact max_lt w840784 w386718
  exact absurd hXe (ne_of_lt h)

theorem w060756 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : m768693 D δ ![b 2, b 3, b 0, b 1] 0 = m768693 D δ b 2 := by
  simp only [m768693]
  congr 1
  simp only [v015178, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem w010181 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : m768693 D δ ![b 3, b 2, b 1, b 0] 0 = - m768693 D δ b 3 := by
  simp only [m768693, v015178, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem w409286 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : m768693 D δ ![b 1, b 0, b 3, b 2] 2 = - m768693 D δ b 3 := by
  simp only [m768693, v015178, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem w038488 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ)
    (hs : w897359 D b) (w376869 : (8 : F) ≠ 0) (ht : w 2 < 1) (hX : X ≠ 0) (hM : e721402 w b < 1)
    (hR : ¬ w022940 D w δ b) (hx : max (w153357 D w b * f670928 D w b) (w544947 D w δ b 2 ^ 2) = X)
    (hn : w130820 D w δ b ≤ w 2 * X) : False := by
  obtain ⟨heq, w713276, -, -⟩ := hs
  have hb : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (w713276 i)
  obtain ⟨n, hnA⟩ : ∃ n, n746359 w b = n := ⟨_, rfl⟩
  obtain ⟨μ, w517617⟩ : ∃ μ, max (w (b 0)) (w (b 1)) = μ := ⟨_, rfl⟩
  have h0 : w (b 0) ≤ μ := w517617 ▸ le_max_left _ _
  have h1 : w (b 1) ≤ μ := w517617 ▸ le_max_right _ _
  have w520164 := w226359 w b
  rw [hnA, w517617] at w520164
  have w055743 : w (b 0) ≤ n := w520164 ▸ le_max_of_le_left h0
  have w143865 : 0 < n := lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) w055743
  have hem : e721402 w b = μ / n := by unfold e721402; rw [hnA, w517617]
  have hμ : μ < n := by
    have h := hM
    rw [hem, div_lt_iff₀ w143865, one_mul] at h
    exact h
  have h23 : max (w (b 2)) (w (b 3)) = n := by
    rcases max_choice μ (max (w (b 2)) (w (b 3))) with h | h
    · rw [h] at w520164; exact absurd w520164 (ne_of_gt hμ)
    · rw [h] at w520164; exact w520164.symm
  have w150494 : ∀ i, w (b i) < n → w (b i ^ 8) < n ^ 8 := fun i h => by
    rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
  have h2n : w (b 2) = n := by
    by_contra hc
    have hl : w (b 2) < n := lt_of_le_of_ne (h23 ▸ le_max_left _ _) hc
    have h3 : w (b 3) = n := by
      rcases max_choice (w (b 2)) (w (b 3)) with h | h
      · rw [h] at h23; exact absurd h23 hc
      · rw [h] at h23; exact h23
    have e : b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8 := by linear_combination heq
    have h := congrArg w e
    rw [map_pow, h3] at h
    exact absurd h (ne_of_gt (w558158 w _ _ _ _ (w150494 1 (lt_of_le_of_lt h1 hμ))
      (w150494 2 hl) (w150494 0 (lt_of_le_of_lt h0 hμ))))
  have w492195 : w (b 3) = n := by
    by_contra hc
    have hl : w (b 3) < n := lt_of_le_of_ne (h23 ▸ le_max_right _ _) hc
    have e : b 2 ^ 8 = b 0 ^ 8 + b 3 ^ 8 - b 1 ^ 8 := by linear_combination -heq
    have h := congrArg w e
    rw [map_pow, h2n] at h
    exact absurd h (ne_of_gt (w558158 w _ _ _ _ (w150494 0 (lt_of_le_of_lt h0 hμ))
      (w150494 3 hl) (w150494 1 (lt_of_le_of_lt h1 hμ))))
  have w291978 : ∀ (x : F) (k : ℕ), w (x / b 2 ^ k) = w x / n ^ k := fun x k => by
    rw [Valuation.map_div, map_pow, h2n]
  have w677075 : ∀ (x : F) (k : ℕ), w (x / b 3 ^ k) = w x / n ^ k := fun x k => by
    rw [Valuation.map_div, map_pow, w492195]
  have w387345 : ∀ (x : Γ) (k : ℕ), x ≤ μ ^ k → x / n ^ k ≤ (μ / n) ^ k := fun x k h => by
    rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have w344415 : ∀ i, w (b i) ≤ μ → w (b i / b 2) ≤ μ / n := fun i h => by
    rw [Valuation.map_div, h2n, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have w874173 : ∀ i, w (b i) ≤ μ → w (b i / b 3) ≤ μ / n := fun i h => by
    rw [Valuation.map_div, w492195, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have w093071 : w (b 3 / b 2) = 1 := by rw [Valuation.map_div, h2n, w492195, div_self w143865.ne']
  have w820949 : w (b 2 / b 3) = 1 := by rw [Valuation.map_div, h2n, w492195, div_self w143865.ne']
  have hT : ∀ i j, w (v132842 D b i j) / n ^ 2 ≤ f670928 D w b := fun i j => by
    unfold f670928
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
      (Finset.mem_univ (i, j))) _
  have hp : w (v132842 D b 0 1) / n ^ 2 = w153357 D w b := by unfold w153357; rw [hnA]
  have hp' : w (v132842 D b 1 0) / n ^ 2 = w153357 D w b := by
    rw [w374973, Valuation.map_neg, hp]
  have w304552 : w (m768693 D δ b 2) / n ^ 3 = w544947 D w δ b 2 := by unfold w544947; rw [hnA]
  have w078760 : w (m768693 D δ b 3) / n ^ 3 = w544947 D w δ b 3 := by unfold w544947; rw [hnA]
  have hbe : ∀ x y : F, w x ≤ μ → w y ≤ μ → w (x ^ 8 - y ^ 8) / n ^ 8 ≤ (μ / n) ^ 8 :=
    fun x y hx hy => w387345 _ 8 ((Valuation.map_sub w _ _).trans
      (by rw [map_pow, map_pow]; exact max_le (pow_le_pow_left' hx 8) (pow_le_pow_left' hy 8)))
  unfold w130820 at hn
  have hk : ∀ k, w743370 D w δ (w021641 k b) ≤ w 2 * X := fun k =>
    le_trans (Finset.le_sup (f := fun k => w743370 D w δ (w021641 k b)) (Finset.mem_univ k)) hn
  have w021028 : ¬ w (b 0) = n := ne_of_lt (lt_of_le_of_lt h0 hμ)
  have w489760 : ¬ w (b 1) = n := ne_of_lt (lt_of_le_of_lt h1 hμ)
  have w441133 : μ ≤ n := hμ.le
  have w085608 : w (b 2 * w409785 D δ b) ≤ w 2 * X := by
    have h := hk 0
    rw [show w021641 0 b = b from rfl] at h
    unfold w743370 at h
    rw [hnA, ite_cond_eq_false _ _ (eq_false w021028), ite_cond_eq_true _ _ (eq_true h2n)]
      at h
    rwa [map_mul, h2n]
  have f1 : w (b 3 * w409785 D δ ![b 1, b 0, b 3, b 2]) ≤ w 2 * X := by
    have h := hk 1
    rw [show w021641 1 b = ![b 1, b 0, b 3, b 2] from rfl] at h
    have hA : n746359 w ![b 1, b 0, b 3, b 2] = n := by
      rw [w226359]
      show max (max (w (b 1)) (w (b 0))) (max (w (b 3)) (w (b 2))) = n
      rw [h2n, w492195, max_self, max_eq_right (max_le (h1.trans w441133) (h0.trans w441133))]
    unfold w743370 at h
    rw [hA,
      ite_cond_eq_false _ _ (eq_false (show ¬ w (![b 1, b 0, b 3, b 2] 0) = n from w489760)),
      ite_cond_eq_true _ _ (eq_true (show w (![b 1, b 0, b 3, b 2] 2) = n from w492195))] at h
    rwa [map_mul, w492195]
  have f2 : w (b 2 * w104755 D δ ![b 2, b 3, b 0, b 1]) ≤ w 2 * X := by
    have h := hk 2
    rw [show w021641 2 b = ![b 2, b 3, b 0, b 1] from rfl] at h
    have hA : n746359 w ![b 2, b 3, b 0, b 1] = n := by
      rw [w226359]
      show max (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) = n
      rw [h2n, w492195, max_self, max_eq_left (max_le (h0.trans w441133) (h1.trans w441133))]
    unfold w743370 at h
    rw [hA, ite_cond_eq_true _ _ (eq_true (show w (![b 2, b 3, b 0, b 1] 0) = n from h2n))]
      at h
    rwa [map_mul, h2n]
  have w207706 : w (b 3 * w104755 D δ ![b 3, b 2, b 1, b 0]) ≤ w 2 * X := by
    have h := hk 3
    rw [show w021641 3 b = ![b 3, b 2, b 1, b 0] from rfl] at h
    have hA : n746359 w ![b 3, b 2, b 1, b 0] = n := by
      rw [w226359]
      show max (max (w (b 3)) (w (b 2))) (max (w (b 1)) (w (b 0))) = n
      rw [h2n, w492195, max_self, max_eq_left (max_le (h1.trans w441133) (h0.trans w441133))]
    unfold w743370 at h
    rw [hA, ite_cond_eq_true _ _ (eq_true (show w (![b 3, b 2, b 1, b 0] 0) = n from w492195))]
      at h
    rwa [map_mul, w492195]
  have hb2 := w713276 2
  have w924906 := w713276 3
  have w648101 : b 2 * w409785 D δ b = (b 0 / b 2) ^ 7 * (m768693 D δ b 2 / b 2 ^ 3) ^ 2 +
      v132842 D b 1 3 / b 2 ^ 2 * (b 3 / b 2) * (v132842 D b 0 1 / b 2 ^ 2) +
      v641011 b / b 2 ^ 8 * (b 0 / b 2) * (v132842 D b 1 3 / b 2 ^ 2) ^ 2 := by
    unfold w409785; field_simp; ring
  have w774279 : b 3 * w409785 D δ ![b 1, b 0, b 3, b 2] =
      (b 1 / b 3) ^ 7 * (m768693 D δ ![b 1, b 0, b 3, b 2] 2 / b 3 ^ 3) ^ 2 +
      v132842 D b 0 2 / b 3 ^ 2 * (b 2 / b 3) * (v132842 D b 1 0 / b 3 ^ 2) +
      v641011 ![b 1, b 0, b 3, b 2] / b 3 ^ 8 * (b 1 / b 3) * (v132842 D b 0 2 / b 3 ^ 2) ^ 2 := by
    rw [show w409785 D δ ![b 1, b 0, b 3, b 2] = (b 1 ^ 7 * m768693 D δ ![b 1, b 0, b 3, b 2] 2 ^ 2 +
      v132842 D b 0 2 * (b 3 ^ 8 * b 2 * v132842 D b 1 0 + v641011 ![b 1, b 0, b 3, b 2] * b 1 * v132842 D b 0 2)) /
        b 3 ^ 14 from rfl]
    field_simp; ring
  have w932084 : b 2 * w104755 D δ ![b 2, b 3, b 0, b 1] = (m768693 D δ ![b 2, b 3, b 0, b 1] 0 / b 2 ^ 3) ^ 2 +
      b 3 / b 2 * (b 0 / b 2) * (v132842 D b 3 1 / b 2 ^ 2) * (v132842 D b 0 1 / b 2 ^ 2) := by
    rw [show w104755 D δ ![b 2, b 3, b 0, b 1] = (m768693 D δ ![b 2, b 3, b 0, b 1] 0 ^ 2 +
      b 3 * b 0 * v132842 D b 3 1 * v132842 D b 0 1) / b 2 ^ 7 from rfl]
    field_simp
  have w662666 : b 3 * w104755 D δ ![b 3, b 2, b 1, b 0] = (m768693 D δ ![b 3, b 2, b 1, b 0] 0 / b 3 ^ 3) ^ 2 +
      b 2 / b 3 * (b 1 / b 3) * (v132842 D b 2 0 / b 3 ^ 2) * (v132842 D b 1 0 / b 3 ^ 2) := by
    rw [show w104755 D δ ![b 3, b 2, b 1, b 0] = (m768693 D δ ![b 3, b 2, b 1, b 0] 0 ^ 2 +
      b 2 * b 1 * v132842 D b 2 0 * v132842 D b 1 0) / b 3 ^ 7 from rfl]
    field_simp
  have e2 : w544947 D w δ b 2 ^ 2 ≤ max (w 2 * X) (μ / n * f670928 D w b * w153357 D w b) := by
    have g := w071765 w _ _ _ _ f2 w932084
    rw [map_pow, w291978, w060756, w304552] at g
    refine g.trans (max_le_max le_rfl ?_)
    rw [map_mul, map_mul, map_mul, w093071, one_mul, w291978, w291978, hp]
    exact mul_le_mul_left (mul_le_mul' (w344415 0 h0) (hT 3 1)) _
  have w694113 : w544947 D w δ b 3 ^ 2 ≤ max (w 2 * X) (μ / n * f670928 D w b * w153357 D w b) := by
    have g := w071765 w _ _ _ _ w207706 w662666
    rw [map_pow, w677075, w010181, Valuation.map_neg, w078760] at g
    refine g.trans (max_le_max le_rfl ?_)
    rw [map_mul, map_mul, map_mul, w820949, one_mul, w677075, w677075, hp']
    exact mul_le_mul_left (mul_le_mul' (w874173 1 h1) (hT 2 0)) _
  have w784771 : ∀ x y z : Γ, x ≤ (μ / n) ^ 8 → y ≤ μ / n → z ≤ f670928 D w b →
      x * y * z ^ 2 ≤ (μ / n) ^ 9 * f670928 D w b ^ 2 := fun x y z hx hy hz => by
    rw [pow_succ (μ / n) 8]
    exact mul_le_mul' (mul_le_mul' hx hy) (pow_le_pow_left' hz 2)
  have eB : w (v132842 D b 1 3) / n ^ 2 * w153357 D w b ≤ max (w 2 * X)
      (max ((μ / n) ^ 7 * w544947 D w δ b 2 ^ 2) ((μ / n) ^ 9 * f670928 D w b ^ 2)) := by
    have g := w001625 w _ _ _ _ _ w085608 w648101
    rw [map_mul, map_mul, w093071, mul_one, w291978, w291978, hp] at g
    refine g.trans (max_le_max le_rfl (max_le_max ?_ ?_))
    · rw [map_mul, map_pow, map_pow, w291978, w304552]
      exact mul_le_mul_left (pow_le_pow_left' (w344415 0 h0) 7) _
    · rw [map_mul, map_mul, map_pow, w291978]
      exact w784771 _ _ _ (hbe _ _ h0 h1) (w344415 0 h0) (by rw [w291978]; exact hT 1 3)
  have eA : w (v132842 D b 0 2) / n ^ 2 * w153357 D w b ≤ max (w 2 * X)
      (max ((μ / n) ^ 7 * w544947 D w δ b 3 ^ 2) ((μ / n) ^ 9 * f670928 D w b ^ 2)) := by
    have g := w001625 w _ _ _ _ _ f1 w774279
    rw [map_mul, map_mul, w820949, mul_one, w677075, w677075, hp'] at g
    refine g.trans (max_le_max le_rfl (max_le_max ?_ ?_))
    · rw [map_mul, map_pow, map_pow, w677075, w409286, Valuation.map_neg, w078760]
      exact mul_le_mul_left (pow_le_pow_left' (w874173 1 h1) 7) _
    · rw [map_mul, map_mul, map_pow, w677075]
      exact w784771 _ _ _ (hbe _ _ h1 h0) (w874173 1 h1) (by rw [w677075]; exact hT 0 2)
  have hTm : f670928 D w b ≤ max (w (v132842 D b 0 2) / n ^ 2) (w (v132842 D b 1 3) / n ^ 2) := by
    unfold f670928
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, max_mul_mul_right]
    refine mul_le_mul_left (Finset.sup_le fun q _ => ?_) _
    exact w885256 D w b heq w376869 μ n _ h0 h1 hμ h2n w492195 (le_max_left _ _)
      (le_max_right _ _) q.1 q.2
  unfold w022940 at hR
  rw [ite_cond_eq_true _ _ (eq_true hM), hem] at hR
  rw [hem] at hM
  exact w047803 _ X (μ / n) (f670928 D w b) (w153357 D w b) (w544947 D w δ b 2) (w544947 D w δ b 3) _ _ ht
    hM hX hx hR e2 w694113 eA eB hTm

theorem w590056 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X) :
    ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1 := by
  intro q hq
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ : S.w579066 (algebraMap K F z) = 1 := w339240 _ _ hz'
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have w376869 : (8 : F) ≠ 0 := by
    have h : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at h
  have hex : ∃ q, e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1 := ⟨q, hq⟩
  obtain ⟨hnR, hxi, w841737⟩ := ho
  unfold w486531 at hxi
  unfold v676901 at w841737
  rw [dif_neg hnR, dif_pos hex] at hxi w841737
  rw [← w646547 D S.w579066 a z hζ hex.choose] at hxi
  have w050337 := (w436837 K F D S.w579066 S.δ0 a (algebraMap K F z) h2 S.w121116 hz' hs hex.choose).1
  exact w038488 D S.w579066 S.δ0 _ X w050337 w376869 h2 ht.1.1 hex.choose_spec
    (fun h => hnR ⟨_, h⟩) (pow_left_injective (n := 2) (by norm_num) hxi) w841737

theorem w842443 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b E : Fin 4 → F) (w686179 : E 0 * a 0 + E 1 * a 1 + E 2 * a 2 + E 3 * a 3 = 0)
    (w426862 : E 0 * D (a 0) + E 1 * D (a 1) + E 2 * D (a 2) + E 3 * D (a 3) = 0) (i j : Fin 4) :
    ∃ (s t : F) (k l : Fin 4), (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
      E i * v015178 D a b j = s * (E j * v015178 D a b i) +
        t * ((E 0 * b 0 + E 1 * b 1 + E 2 * b 2 + E 3 * b 3) * v132842 D a k l) := by
  fin_cases i <;> fin_cases j
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [v132842]⟩
  · refine ⟨-1, 1, 2, 3, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [v015178, v132842, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 2*D (a 3) + b 3*D (a 2)) * w686179 + (-a 2*b 3 + a 3*b 2) * w426862
  · refine ⟨1, 1, 1, 3, Or.inl rfl, Or.inl rfl, ?_⟩
    simp [v015178, v132842, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 3) + b 3*D (a 1)) * w686179 + (-a 1*b 3 + a 3*b 1) * w426862
  · refine ⟨-1, 1, 1, 2, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [v015178, v132842, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 2) + b 2*D (a 1)) * w686179 + (-a 1*b 2 + a 2*b 1) * w426862
  · refine ⟨-1, 1, 2, 3, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [v015178, v132842, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 2*D (a 3) + b 3*D (a 2)) * w686179 + (-a 2*b 3 + a 3*b 2) * w426862
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [v132842]⟩
  · refine ⟨-1, -1, 0, 3, Or.inr rfl, Or.inr rfl, ?_⟩
    simp [v015178, v132842, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 3) - b 3*D (a 0)) * w686179 + (a 0*b 3 - a 3*b 0) * w426862
  · refine ⟨1, -1, 0, 2, Or.inl rfl, Or.inr rfl, ?_⟩
    simp [v015178, v132842, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 2) - b 2*D (a 0)) * w686179 + (a 0*b 2 - a 2*b 0) * w426862
  · refine ⟨1, -1, 1, 3, Or.inl rfl, Or.inr rfl, ?_⟩
    simp [v015178, v132842, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 1*D (a 3) - b 3*D (a 1)) * w686179 + (a 1*b 3 - a 3*b 1) * w426862
  · refine ⟨-1, -1, 0, 3, Or.inr rfl, Or.inr rfl, ?_⟩
    simp [v015178, v132842, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 3) - b 3*D (a 0)) * w686179 + (a 0*b 3 - a 3*b 0) * w426862
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [v132842]⟩
  · refine ⟨-1, 1, 0, 1, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [v015178, v132842, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 1) + b 1*D (a 0)) * w686179 + (-a 0*b 1 + a 1*b 0) * w426862
  · refine ⟨-1, 1, 1, 2, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [v015178, v132842, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 2) + b 2*D (a 1)) * w686179 + (-a 1*b 2 + a 2*b 1) * w426862
  · refine ⟨1, 1, 0, 2, Or.inl rfl, Or.inl rfl, ?_⟩
    simp [v015178, v132842, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 2) + b 2*D (a 0)) * w686179 + (-a 0*b 2 + a 2*b 0) * w426862
  · refine ⟨-1, 1, 0, 1, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [v015178, v132842, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 1) + b 1*D (a 0)) * w686179 + (-a 0*b 1 + a 1*b 0) * w426862
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [v132842]⟩

theorem w365294 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    ∃ σ : Fin 4 → Fin 4, σ 0 = k ∧ (∀ i, σ (σ i) = i) ∧ w021641 k a = a ∘ σ ∧
      (m768693 D δ (w021641 k a) 0 = m768693 D δ a k ∨ m768693 D δ (w021641 k a) 0 = -m768693 D δ a k) := by
  fin_cases k
  · exact ⟨![0, 1, 2, 3], rfl, by decide, by funext i; fin_cases i <;> rfl,
      Or.inl (by simp [w021641])⟩
  · refine ⟨![1, 0, 3, 2], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inr ?_⟩
    simp only [m768693, v015178, w021641, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring
  · refine ⟨![2, 3, 0, 1], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inl ?_⟩
    simp only [m768693, v015178, w021641, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove, w023256]
    left
    ring
  · refine ⟨![3, 2, 1, 0], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inr ?_⟩
    simp only [m768693, v015178, w021641, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring

theorem w943599 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : ∀ i, σ (σ i) = i) : n746359 w (a ∘ σ) = n746359 w a := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((a ∘ σ) i)) (Finset.mem_univ (σ i))
    simpa [hσ] using h

theorem w137113 (N x : Γ) : N ^ 8 * (x * N ^ 2) = N ^ 7 * (x * N ^ 3) := by
  simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem w747515 (w831082 : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (a : Fin 4 → F) (h2 : w 2 < 1) (hap : v090508 2 w δ) (hs : w897359 D a)
    (hlt : f670928 D w a < w874362 D w δ a) : w874362 D w δ a ^ 2 ≤ w130820 D w δ a := by
  have hCF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hle : ∀ i, w (a i) ≤ n746359 w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have w595136 : n746359 w a ≠ 0 := by
    intro h0
    have h := hle 0
    rw [h0] at h
    exact hs.ne 0 ((map_eq_zero w).mp (le_antisymm h zero_le'))
  have w291740 : ∀ n : ℕ, 0 < n746359 w a ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero n w595136)
  obtain ⟨i0, -, w802658⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (a i))
  have w069362 : w (a i0) = n746359 w a := w802658.symm
  obtain ⟨w271445, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (w544947 D w δ a)
  have w853608 : w (m768693 D δ a w271445) = w874362 D w δ a * n746359 w a ^ 3 := by
    have h : w874362 D w δ a = w544947 D w δ a w271445 := hj0
    rw [h, w544947, div_mul_cancel₀ _ (pow_ne_zero 3 w595136)]
  have w618899 : ∀ k l, w (v132842 D a k l) ≤ f670928 D w a * n746359 w a ^ 2 := by
    intro k l
    rw [f670928, div_mul_cancel₀ _ (pow_ne_zero 2 w595136)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2)) (Finset.mem_univ (k, l))
  obtain ⟨E, hE⟩ : ∃ E : Fin 4 → F, E = ![a 0 ^ 7, -a 1 ^ 7, -a 2 ^ 7, a 3 ^ 7] := ⟨_, rfl⟩
  have e0 : E 0 = a 0 ^ 7 := by rw [hE]; rfl
  have e1 : E 1 = -a 1 ^ 7 := by rw [hE]; rfl
  have e2 : E 2 = -a 2 ^ 7 := by rw [hE]; rfl
  have w694113 : E 3 = a 3 ^ 7 := by rw [hE]; rfl
  have w105981 : ∀ i, w (E i) = w (a i) ^ 7 := by
    intro i; fin_cases i <;> simp [e0, e1, e2, w694113]
  have w686179 : E 0 * a 0 + E 1 * a 1 + E 2 * a 2 + E 3 * a 3 = 0 := by
    rw [e0, e1, e2, w694113]; linear_combination hs.eq
  have w426862 : E 0 * D (a 0) + E 1 * D (a 1) + E 2 * D (a 2) + E 3 * D (a 3) = 0 := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, Nat.reduceSub, nsmul_eq_mul, smul_eq_mul,
      Nat.cast_ofNat] at h
    rw [e0, e1, e2, w694113]
    have w376869 : (8 : F) * (a 0 ^ 7 * D (a 0) + -a 1 ^ 7 * D (a 1) + -a 2 ^ 7 * D (a 2) +
        a 3 ^ 7 * D (a 3)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp w376869 with h | h
    · norm_num at h
    · exact h
  obtain ⟨Y, hY⟩ : ∃ Y : F, Y = 4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) -
      a 2 ^ 7 * δ (a 2)) := ⟨_, rfl⟩
  have w336380 : ∀ i, w (a i ^ 4) ≤ n746359 w a ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hle i) 4
  have hQ : w ((a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) ≤ n746359 w a ^ 8 := by
    have w759487 : (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2 = (a 0 ^ 4 - a 1 ^ 4) *
        (a 0 ^ 4 - a 2 ^ 4) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) * a 3 ^ 4 := by
      rw [div_eq_iff two_ne_zero]; linear_combination (-1 : F) * hs.eq
    rw [w759487]
    have hP := w.map_sub_le (w336380 0) (w336380 1)
    have hR := w.map_sub_le (w336380 0) (w336380 2)
    have w943554 := w.map_sub_le (w.map_sub_le (w.map_add_le (w336380 0) (w336380 3)) (w336380 1)) (w336380 2)
    have w360717 : n746359 w a ^ 4 * n746359 w a ^ 4 = n746359 w a ^ 8 := by rw [← pow_add]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, ← w360717]; exact mul_le_mul' hP hR
    · rw [map_mul, ← w360717]; exact mul_le_mul' w943554 (w336380 3)
  have w651264 : w Y ≤ n746359 w a ^ 8 := by
    have w533920 := (w831082 K F w δ h2 hap).1 a hs.eq
    have hsplit : Y = (Y + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) -
        (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2 := by ring
    rw [hsplit]
    refine w.map_sub_le ?_ hQ
    rw [hY]
    exact le_trans w533920 (mul_le_of_le_one_left' h2.le)
  obtain ⟨s, t, k, l, hs1, w038255, w759487⟩ := w842443 D a (δ ∘ a) E w686179 w426862 i0 w271445
  have w799853 : E i0 * m768693 D δ a w271445 = s * (E w271445 * m768693 D δ a i0) + t * (Y * v132842 D a k l) := by
    simp only [m768693]
    rw [e0, e1, e2, w694113] at w759487
    simp only [Function.comp_apply] at w759487
    rw [hY]
    linear_combination 4 * w759487
  have w401429 : w s = 1 := by rcases hs1 with rfl | rfl <;> simp
  have htv : w t = 1 := by rcases w038255 with rfl | rfl <;> simp
  have hlhs : w (E i0 * m768693 D δ a w271445) = n746359 w a ^ 7 * (w874362 D w δ a * n746359 w a ^ 3) := by
    rw [map_mul, w105981, w069362, w853608]
  have w675273 : w (t * (Y * v132842 D a k l)) ≤ n746359 w a ^ 8 * (f670928 D w a * n746359 w a ^ 2) := by
    rw [map_mul, htv, one_mul, map_mul]; exact mul_le_mul' w651264 (w618899 k l)
  have hstrict : n746359 w a ^ 8 * (f670928 D w a * n746359 w a ^ 2) <
      n746359 w a ^ 7 * (w874362 D w δ a * n746359 w a ^ 3) := by
    rw [w137113]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hlt (w291740 3)) (w291740 7)
  have w036682 : w874362 D w δ a * n746359 w a ^ 3 ≤ w (m768693 D δ a i0) := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : w (s * (E w271445 * m768693 D δ a i0)) < n746359 w a ^ 7 * (w874362 D w δ a * n746359 w a ^ 3) := by
      rw [map_mul, w401429, one_mul, map_mul, w105981]
      calc w (a w271445) ^ 7 * w (m768693 D δ a i0) ≤ n746359 w a ^ 7 * w (m768693 D δ a i0) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left' (hle w271445) 7) zero_le'
        _ < n746359 w a ^ 7 * (w874362 D w δ a * n746359 w a ^ 3) := mul_lt_mul_of_pos_left hcon (w291740 7)
    have h2' := w.map_add (s * (E w271445 * m768693 D δ a i0)) (t * (Y * v132842 D a k l))
    rw [← w799853, hlhs] at h2'
    exact absurd h2' (not_le.mpr (max_lt h1 (lt_of_le_of_lt w675273 hstrict)))
  obtain ⟨σ, w732630, w466155, w794563, hmi⟩ := w365294 D δ a i0
  have hb : n746359 w (w021641 i0 a) = n746359 w a := by rw [w794563]; exact w943599 w a σ w466155
  have w055743 : w (w021641 i0 a 0) = n746359 w (w021641 i0 a) := by
    rw [hb, w794563, Function.comp_apply, w732630, w069362]
  have w456672 : w874362 D w δ a * n746359 w a ^ 3 ≤ w (m768693 D δ (w021641 i0 a) 0) := by
    rcases hmi with h | h <;> rw [h]
    · exact w036682
    · rw [Valuation.map_neg]; exact w036682
  have hbx : ∀ i, w (w021641 i0 a i) ≤ n746359 w a := fun i => by rw [w794563]; exact hle (σ i)
  have w149900 : ∀ x y, w (v132842 D (w021641 i0 a) x y) ≤ f670928 D w a * n746359 w a ^ 2 := fun x y => by
    rw [w794563]; exact w618899 (σ x) (σ y)
  have w740289 : w (w021641 i0 a 1 * w021641 i0 a 2 * v132842 D (w021641 i0 a) 1 3 * v132842 D (w021641 i0 a) 2 3) <
      w (m768693 D δ (w021641 i0 a) 0 ^ 2) := by
    rw [map_pow]
    calc w (w021641 i0 a 1 * w021641 i0 a 2 * v132842 D (w021641 i0 a) 1 3 * v132842 D (w021641 i0 a) 2 3)
        ≤ n746359 w a * n746359 w a * (f670928 D w a * n746359 w a ^ 2) * (f670928 D w a * n746359 w a ^ 2) := by
          simp only [map_mul]
          exact mul_le_mul' (mul_le_mul' (mul_le_mul' (hbx 1) (hbx 2)) (w149900 1 3)) (w149900 2 3)
      _ = (f670928 D w a * n746359 w a ^ 3) ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < (w874362 D w δ a * n746359 w a ^ 3) ^ 2 :=
          pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hlt (w291740 3)) zero_le' two_ne_zero
      _ ≤ w (m768693 D δ (w021641 i0 a) 0) ^ 2 := pow_le_pow_left' w456672 2
  have w247376 : w874362 D w δ a ^ 2 ≤ w743370 D w δ (w021641 i0 a) := by
    rw [w743370, if_pos w055743, hb, w104755, map_div₀, w.map_add_eq_of_lt_left w740289,
      map_pow (w) (w021641 i0 a 0),
      w055743, hb, ← mul_div_assoc, le_div_iff₀ (w291740 7)]
    calc w874362 D w δ a ^ 2 * n746359 w a ^ 7 = n746359 w a * (w874362 D w δ a * n746359 w a ^ 3) ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ n746359 w a * w (m768693 D δ (w021641 i0 a) 0 ^ 2) := by
          rw [map_pow]; exact mul_le_mul' le_rfl (pow_le_pow_left' w456672 2)
  exact le_trans w247376 (Finset.le_sup (f := fun k => w743370 D w δ (w021641 k a)) (Finset.mem_univ i0))

theorem w450781 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) :
    X ^ 2 = f670928 D S.w579066 a ^ 4 := by
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have hR := ho.1
  have hE : ¬ ∃ q, e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1 := fun ⟨q, hq⟩ => hA q hq
  have hxi : w486531 D S.w579066 S.δ0 a (algebraMap K F z) =
      max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) ^ 4 := by
    unfold w486531; rw [dif_neg hR, dif_neg hE]
  have w841737 : v676901 D S.w579066 S.δ0 a (algebraMap K F z) = w130820 D S.w579066 S.δ0 a := by
    unfold v676901; rw [dif_neg hR, dif_neg hE]
  have hX := ho.2.1
  rw [hxi] at hX
  rcases le_or_gt (w874362 D S.w579066 S.δ0 a) (f670928 D S.w579066 a) with hle | hlt
  · rw [max_eq_left hle] at hX; exact hX.symm
  · exfalso
    rw [max_eq_right hlt.le] at hX
    have hn := w747515 w831082 D S.w579066 S.δ0 a h2 S.w121116 hs hlt
    have hN := ho.2.2
    rw [w841737] at hN
    have hj0 : w874362 D S.w579066 S.δ0 a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hlt)
    have w966046 : X ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hX
      exact hj0 ((pow_eq_zero_iff (by norm_num : (4 : ℕ) ≠ 0)).mp hX)
    have w501449 : w874362 D S.w579066 S.δ0 a ^ 2 < X :=
      lt_of_le_of_lt (hn.trans hN) (mul_lt_of_lt_one_left (zero_lt_iff.mpr w966046) h2)
    have h4 := pow_lt_pow_left₀ w501449 zero_le' two_ne_zero
    rw [← hX, ← pow_mul] at h4
    exact lt_irrefl _ h4

theorem w458494 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : w553964 γ < w553964 γ') :
    γ < γ' := by
  rw [w114375 h, w114375 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem w034312 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : w875373 γ = w875373 γ')
    (hlt : γ < γ') : w553964 γ < w553964 γ' := by
  rcases lt_trichotomy (w553964 γ) (w553964 γ') with hl | hl | hl
  · exact hl
  · exact absurd (w494901 h h' hl ho) (ne_of_lt hlt)
  · exact absurd (w458494 h' h hl) (lt_asymm hlt)

theorem w902505 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (z : K) (hz : z ^ 8 = -1) : w (algebraMap K F z) = 1 := by
  have h1 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w376869 : w (algebraMap K F z) ^ 8 = 1 := by
    rw [← Valuation.map_pow, h1, Valuation.map_neg, Valuation.map_one]
  rcases lt_trichotomy (w (algebraMap K F z)) 1 with h | h | h
  · exact absurd w376869 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd w376869 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem w758997 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (a : Fin 4 → F) (hs : ∀ i, a i ≠ 0)
    (hO : ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a) (d : S.Dir) :
    ∃ N : Γ, N ≠ 0 ∧ ∀ i, S.w d (a i) = N := by
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.w579066 (a i))
  have hj' : n746359 S.w579066 a = S.w579066 (a j) := hj
  refine ⟨S.w d (a j), (Valuation.ne_zero_iff _).mpr (hs j), fun i => ?_⟩
  by_cases hij : a i - a j = 0
  · rw [sub_eq_zero.mp hij]
  have h0 : S.w579066 (a i - a j) ≠ 0 := (Valuation.ne_zero_iff _).mpr hij
  have w918091 : S.w579066 (a j) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs j)
  have h1 : S.w579066 (a i - a j) < S.w579066 (a j) := hj' ▸ hO i j
  have h2 : w553964 (S.w579066 (a i - a j)) < w553964 (S.w579066 (a j)) :=
    w034312 h0 w918091 (by rw [S.w342915, S.w342915]) h1
  have h3 : S.w d (a i - a j) < S.w d (a j) :=
    w458494 ((Valuation.ne_zero_iff _).mpr hij)
      ((Valuation.ne_zero_iff _).mpr (hs j)) (by rw [S.size, S.size]; exact h2)
  calc S.w d (a i) = S.w d ((a i - a j) + a j) := by rw [sub_add_cancel]
    _ = S.w d (a j) := Valuation.map_add_eq_of_lt_right _ h3

theorem w666371 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (hN : N ≠ 0) (hb : ∀ k, w (b k) = N) : e721402 w b = 1 := by
  have hA : n746359 w b = N := by
    unfold n746359
    simp only [hb]
    exact Finset.sup_const Finset.univ_nonempty N
  unfold e721402
  rw [hA, hb 0, hb 1, max_self]
  exact div_self hN

theorem w416675 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (N : Γ) (ha : ∀ k, w (a k) = N) (q : Fin 3 × Bool) (k : Fin 4) :
    w (v157470 a ζ q k) = N := by
  obtain ⟨i, s⟩ := q
  have hf : ∀ k, w (w002935 ζ i a k) = N := by
    intro k
    fin_cases i <;> fin_cases k <;> simp [w002935, ha, hζ]
  cases s <;> fin_cases k <;> simp [v157470, v992182, w023256, hf]

theorem w772683 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a) :
    ∀ d q, ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1 := by
  intro d q
  obtain ⟨N, hN, hw⟩ := w758997 S a hs.ne hO d
  rw [w666371 (S.w d) _ N hN
    (w416675 (S.w d) a _ (w902505 (S.w d) z hz) N hw q)]
  exact lt_irrefl 1

theorem w520723 {γ γ' : Γ} (h' : γ' ≠ 0) (hl : w553964 γ < w553964 γ') : γ < γ' := by
  by_cases h : γ = 0
  · rw [h]; exact zero_lt_iff.mpr h'
  rw [w114375 h, w114375 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem w674252 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : w875373 γ = w875373 γ')
    (hlt : γ < γ') : w553964 γ < w553964 γ' := by
  rcases lt_trichotomy (w553964 γ) (w553964 γ') with hl | hl | hl
  · exact hl
  · exact absurd (w494901 h h' hl ho) (ne_of_lt hlt)
  · exact absurd (w520723 h hl) (not_lt_of_gt hlt)

theorem w830041 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (a : Fin 4 → F) (hO : ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a) (d : S.Dir)
    (i : Fin 4) : S.w d (a i) = n746359 (S.w d) a := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.w579066 (a i))
  have hk' : n746359 S.w579066 a = S.w579066 (a k) := hk
  have hak : a k ≠ 0 := by
    intro h0
    have := hO k k
    rw [hk', h0] at this
    simp at this
  have hj : ∀ j, S.w d (a j) = S.w d (a k) := by
    intro j
    apply Valuation.map_eq_of_sub_lt
    by_cases hz : a j - a k = 0
    · rw [hz, map_zero]; exact zero_lt_iff.mpr (by simpa using hak)
    apply w520723 (by simpa using hak)
    rw [S.size, S.size]
    apply w674252 (by simpa using hz) (by simpa using hak)
      (by rw [S.w342915, S.w342915])
    rw [← hk']; exact hO j k
  have hs : n746359 (S.w d) a = S.w d (a k) := by
    unfold n746359
    simp only [hj]
    exact Finset.sup_const Finset.univ_nonempty _
  rw [hj i, hs]

theorem w824501 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (ζ : F) (X : Γ) (ht : Top S a ζ X)
    (hB : X ^ 2 = f670928 D S.w579066 a ^ 4) (hO : ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a)
    (hC : ∀ d q, ¬ e721402 (S.w d) (v157470 a ζ q) < 1)
    (hR : ∀ d q, ¬ w022940 D (S.w d) (S.δ d) (v157470 a ζ q)) (d : S.Dir) :
    X ^ 2 ≤ f670928 D (S.w d) a ^ 4 := by
  have w121756 : ∀ i, S.w579066 (a i) = n746359 S.w579066 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w579066 (a i))
    have hk' : n746359 S.w579066 a = S.w579066 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hle : ∀ d, f670928 D (S.w d) a ≤ f670928 D S.w579066 a := by
    intro d
    have h1 := ht.1.2.2.2 d
    unfold w486531 at h1
    rw [dif_neg (fun ⟨q, hq⟩ => hR d q hq), dif_neg (fun ⟨q, hq⟩ => hC d q hq), hB] at h1
    have h2 := le_trans (pow_le_pow_left' (le_max_left _ (w874362 D (S.w d) (S.δ d) a)) 4) h1
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h2
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2))
  set g := v132842 D a q.1 q.2 / (a q.1 * a q.2) with hg
  have w107972 : ∀ v : Valuation F Γ, (∀ i, v (a i) = n746359 v a) → v g ≤ f670928 D v a := by
    intro v w573381
    rw [hg, map_div₀, map_mul, w573381, w573381, ← pow_two, f670928, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (v132842 D a q.1 q.2))
      (Finset.mem_univ q)) _
  have hg0 : S.w579066 g = f670928 D S.w579066 a := by
    rw [hg, map_div₀, map_mul, w121756, w121756, ← pow_two, f670928]
    exact congrArg (· / n746359 S.w579066 a ^ 2) hq.symm
  have hY : f670928 D S.w579066 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have hgne : g ≠ 0 := by
    intro h0; apply hY; rw [← hg0, h0, map_zero]
  have w807260 : ∀ d, S.w d g ≠ 0 := fun d => by simpa using hgne
  have w088828 : ∀ d, 0 ≤ w875373 (S.w d g) := by
    intro d
    have h1 : S.w d g ≤ f670928 D S.w579066 a :=
      le_trans (w107972 (S.w d) (w830041 S a hO d)) (hle d)
    have h2 := (v171196 (w807260 d) hY (by rw [S.size, hg0])).mp h1
    rw [← hg0, S.w342915] at h2
    exact h2
  have heq : S.w d g = f670928 D S.w579066 a :=
    w494901 (w807260 d) hY (by rw [S.size, hg0]) (by rw [w914346 S g w088828 d, ← hg0, S.w342915])
  rw [hB]
  apply pow_le_pow_left'
  rw [← heq]
  exact w107972 (S.w d) (w830041 S a hO d)

theorem w019607 {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) (t : Γ)
    (h : ∀ i, v (c i) = t) : n746359 v c = t := by
  unfold n746359
  simp only [h]
  exact Finset.sup_const Finset.univ_nonempty _

theorem w376264 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (t : Γ) (hz : v (algebraMap K F z) = 1)
    (ht : ∀ i, v (a i) = t) (q : Fin 3 × Bool) :
    v (![v132842 D a 2 3, v132842 D a 1 3, v132842 D a 1 2] q.1) / t ^ 2 ≤ o153732 D v (v157470 a (algebraMap K F z) q) := by
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hc : ∀ i, v (v157470 a (algebraMap K F z) q i) = t := by
    obtain ⟨i, s⟩ := q
    intro k
    fin_cases i <;> cases s <;> fin_cases k <;>
      simp [v157470, v992182, w002935, w023256, map_mul, hz, ht]
  unfold o153732
  rw [w019607 v _ t hc, div_eq_mul_inv, div_eq_mul_inv]
  apply mul_le_mul_left
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;>
    simp [v157470, v992182, w002935, w023256, v132842, hD, Derivation.leibniz]
  all_goals
    have e : a 2 * (algebraMap K F z * D (a 1)) - algebraMap K F z * a 1 * D (a 2) =
        -algebraMap K F z * (a 1 * D (a 2) - a 2 * D (a 1)) := by ring
    rw [e, map_mul, Valuation.map_neg, hz, one_mul]
    simp

theorem w800475 (w436837 : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K)
    (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X)
    (hB : X ^ 2 = f670928 D S.w579066 a ^ 4) (d : S.Dir) (q : Fin 3 × Bool)
    (hem : ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1) (g : F)
    (hg : S.w d g = f670928 D S.w579066 a) (hgn : S.w d g ≤ o153732 D (S.w d) (v157470 a (algebraMap K F z) q)) :
    ¬ w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) := by
  intro hR
  have hR' := hR
  unfold w022940 at hR'
  rw [if_neg hem] at hR'
  obtain ⟨-, -, hnn, -⟩ := hR'
  have h2 : S.w d 2 < 1 := by
    by_cases w739633 : S.w d (2 : F) = 0
    · rw [w739633]; exact zero_lt_one
    have h0 : S.w579066 (2 : F) < 1 := by simpa using S.small
    have w376289 : (2 : F) ≠ 0 := fun h => w739633 (by rw [h, map_zero])
    apply w520723 one_ne_zero
    rw [S.size]
    have := w674252 (γ := S.w579066 (2 : F)) (γ' := S.w579066 1) (by simpa using w376289)
      (by simp) (by rw [S.w342915, S.w342915]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w430140 := (w436837 K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs q).2 hR
  have hb := ht.1.2.2.2 d
  rw [w430140.1, hB] at hb
  have hz2 : (o153732 D (S.w d) (v157470 a (algebraMap K F z) q) *
      f670928 D (S.w d) (v157470 a (algebraMap K F z) q)) ^ 2 ≤ w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) := by
    unfold w211410
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have w597482 : f670928 D S.w579066 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hY : f670928 D S.w579066 a ≤ o153732 D (S.w d) (v157470 a (algebraMap K F z) q) := hg ▸ hgn
  have hpos : 0 < o153732 D (S.w d) (v157470 a (algebraMap K F z) q) :=
    lt_of_lt_of_le (zero_lt_iff.mpr w597482) hY
  have hm : f670928 D S.w579066 a * f670928 D S.w579066 a <
      o153732 D (S.w d) (v157470 a (algebraMap K F z) q) * f670928 D (S.w d) (v157470 a (algebraMap K F z) q) :=
    lt_of_le_of_lt (mul_le_mul_left hY _)
      (mul_lt_mul_of_pos_left (lt_of_le_of_lt hY hnn) hpos)
  have w304552 := pow_lt_pow_left₀ hm zero_le two_ne_zero
  have e : (f670928 D S.w579066 a * f670928 D S.w579066 a) ^ 2 = f670928 D S.w579066 a ^ 4 := by
    rw [← sq, ← pow_mul]
  rw [e] at w304552
  exact absurd (lt_of_lt_of_le w304552 (le_trans hz2 hb)) (lt_irrefl _)

theorem w454449 {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (z : K) (hz : z ^ 8 = -1) : v (algebraMap K F z) = 1 := by
  have w376869 : v (algebraMap K F z) ^ 8 = 1 := by
    rw [← map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v (algebraMap K F z)) 1 with h | h | h
  · exact absurd w376869 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd w376869 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem w504886 (w436837 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a)
    (ht : Top S a (algebraMap K F z) X) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a)
    (hC : ∀ d q, ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1)
    (hL : ∀ d (f : Fin 3), S.w d (![v132842 D a 2 3 / (a 2 * a 3), v132842 D a 1 3 / (a 1 * a 3),
      v132842 D a 1 2 / (a 1 * a 2)] f) = f670928 D S.w579066 a) :
    ∀ d q, ¬ w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) := by
  intro d q
  have ht' := w830041 S a hO d
  have w112245 := w376264 D (S.w d) a z (n746359 (S.w d) a) (w454449 _ z hz) ht' q
  refine w800475 w436837 D S a z X hz hs ht hB d q (hC d q) _ (hL d q.1) ?_
  refine le_trans (le_of_eq ?_) w112245
  obtain ⟨i, s⟩ := q
  fin_cases i <;> simp [map_div₀, map_mul, ht', sq]

theorem w121426 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (g : F) (κ : K) (Y : Γ)
    (hκ : S.w579066 (algebraMap K F κ) = Y) (hg : S.w579066 (g - algebraMap K F κ) < Y) (d : S.Dir) :
    S.w d g = Y := by
  have hY : Y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hg)
  have hc0 : algebraMap K F κ ≠ 0 := fun h => hY (by rw [← hκ, h, map_zero])
  have w120882 : S.w d (algebraMap K F κ) ≠ 0 := by simpa using hc0
  have hcd : S.w d (algebraMap K F κ) = Y := by
    rw [← hκ]
    exact w494901 w120882 (by simpa using hc0) (S.size _ _) (by rw [S.const, S.w342915])
  rw [← hcd]
  apply Valuation.map_eq_of_sub_lt
  by_cases hz : g - algebraMap K F κ = 0
  · rw [hz, map_zero]; exact zero_lt_iff.mpr w120882
  apply w520723 w120882
  rw [S.size, S.size]
  exact w674252 (by simpa using hz) (by simpa using hc0) (by rw [S.w342915, S.w342915])
    (hκ ▸ hg)

namespace w539935

theorem w759947 {ι : Type} [Fintype ι] (e : ι ≃ ι) (f : ι → Γ) :
    (Finset.univ.sup fun i => f (e i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => f (e i)) (Finset.mem_univ (e.symm i))
    simpa using h

theorem w397789 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a c u : Fin 4 → F) (e : Fin 4 ≃ Fin 4)
    (hu : ∀ i, D (u i) = 0) (hw : ∀ i, w (u i) = 1) (hc : ∀ i, c i = u i * a (e i)) :
    n746359 w c = n746359 w a ∧ f670928 D w c = f670928 D w a := by
  have w573381 : ∀ i, w (c i) = w (a (e i)) := fun i => by rw [hc, map_mul, hw, one_mul]
  have hp : ∀ i j, w (v132842 D c i j) = w (v132842 D a (e i) (e j)) := by
    intro i j
    have h : v132842 D c i j = u i * u j * v132842 D a (e i) (e j) := by
      simp only [v132842, hc, Derivation.leibniz, hu, smul_zero, add_zero, smul_eq_mul]
      ring
    rw [h, map_mul, map_mul, hw, hw, one_mul, one_mul]
  have hn : n746359 w c = n746359 w a := by
    unfold n746359
    simp only [w573381]
    exact w759947 e (fun i => w (a i))
  refine ⟨hn, ?_⟩
  unfold f670928
  rw [hn]
  congr 1
  simp only [hp]
  exact w759947 (e.prodCongr e) (fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2))

theorem w846355 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : w (algebraMap K F z) = 1) (q : Fin 3 × Bool) :
    n746359 w (v157470 a (algebraMap K F z) q) = n746359 w a ∧ f670928 D w (v157470 a (algebraMap K F z) q) = f670928 D w a := by
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hu1 : ∀ i, D ((1 : Fin 4 → F) i) = 0 := fun i => by simp
  have hw1 : ∀ i, w ((1 : Fin 4 → F) i) = 1 := fun i => by simp
  have w769121 : ∀ i, D (![1, algebraMap K F z, 1, algebraMap K F z] i) = 0 := by
    intro i; fin_cases i <;> simp [hD]
  have hwz : ∀ i, w (![1, algebraMap K F z, 1, algebraMap K F z] i) = 1 := by
    intro i; fin_cases i <;> simp [hz]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact w397789 D w a _ 1 ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [v157470, v992182, w002935, w023256])
  · exact w397789 D w a _ 1 ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [v157470, v992182, w002935, w023256])
  · exact w397789 D w a _ 1 ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [v157470, v992182, w002935, w023256])
  · exact w397789 D w a _ 1 ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [v157470, v992182, w002935, w023256])
  · exact w397789 D w a _ _ ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩
      w769121 hwz (by intro k; fin_cases k <;> simp [v157470, v992182, w002935, w023256])
  · exact w397789 D w a _ _ ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩
      w769121 hwz (by intro k; fin_cases k <;> simp [v157470, v992182, w002935, w023256])

theorem w090419 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a) (hC : ∀ d q, ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1) :
    S.w579066 ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (v132842 D a 1 3 / (a 1 * a 3)) * (v132842 D a 2 3 / (a 2 * a 3))) < f670928 D S.w579066 a ^ 2 := by
  have w713276 := hs.ne
  have w121756 : ∀ i, S.w579066 (a i) = n746359 S.w579066 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w579066 (a i))
    have hk' : n746359 S.w579066 a = S.w579066 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hnA : n746359 S.w579066 a ≠ 0 := by rw [← w121756 0]; simpa using w713276 0
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have w948457 : X ≤ f670928 D S.w579066 a ^ 2 := by
    have h : X ^ 2 ≤ (f670928 D S.w579066 a ^ 2) ^ 2 := by rw [hB, ← pow_mul]
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have hY : f670928 D S.w579066 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have w594193 : 0 < f670928 D S.w579066 a ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hY)
  have w841737 : v676901 D S.w579066 S.δ0 a (algebraMap K F z) = w130820 D S.w579066 S.δ0 a := by
    unfold v676901
    rw [dif_neg ho.1, dif_neg (fun ⟨q, hq⟩ => hA q hq)]
  have w247376 : w743370 D S.w579066 S.δ0 a ≤ w130820 D S.w579066 S.δ0 a := by
    unfold w130820
    exact Finset.le_sup (f := fun k => w743370 D S.w579066 S.δ0 (w021641 k a)) (Finset.mem_univ 0)
  have w164252 : w743370 D S.w579066 S.δ0 a = n746359 S.w579066 a * S.w579066 (w104755 D S.δ0 a) := by
    unfold w743370; rw [if_pos (w121756 0)]
  have w857782 : S.w579066 (w104755 D S.δ0 a * a 0) < f670928 D S.w579066 a ^ 2 := by
    rw [map_mul, w121756 0, mul_comm, ← w164252]
    calc w743370 D S.w579066 S.δ0 a ≤ v676901 D S.w579066 S.δ0 a (algebraMap K F z) := w841737 ▸ w247376
      _ ≤ S.w579066 2 * X := ht.2.2.1
      _ ≤ S.w579066 2 * f670928 D S.w579066 a ^ 2 := mul_le_mul' le_rfl w948457
      _ < f670928 D S.w579066 a ^ 2 := mul_lt_of_lt_one_left w594193 h2
  have w618899 : ∀ i j, S.w579066 (v132842 D a i j / (a i * a j)) ≤ f670928 D S.w579066 a := by
    intro i j
    rw [map_div₀, map_mul, w121756, w121756, ← pow_two, f670928, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2))
      (Finset.mem_univ (i, j))) le_rfl
  have hu : ∀ i, S.w579066 (a i / a 0 - 1) < 1 := by
    intro i
    have e : a i / a 0 - 1 = (a i - a 0) / a 0 := by field_simp [w713276 0]
    rw [e, map_div₀, w121756 0]
    exact (div_lt_one₀ (zero_lt_iff.mpr hnA)).mpr (hO i 0)
  have hm : ∀ x y : F, S.w579066 (x - 1) < 1 → S.w579066 (y - 1) < 1 → S.w579066 (x * y - 1) < 1 := by
    intro x y hx hy
    have hy1 : S.w579066 y = 1 := by
      have := Valuation.map_eq_of_sub_lt S.w579066 (by rwa [map_one] : S.w579066 (y - 1) < S.w579066 1)
      rwa [map_one] at this
    have e : x * y - 1 = (x - 1) * y + (y - 1) := by ring
    rw [e]
    apply Valuation.map_add_lt _ _ hy
    rw [map_mul, hy1, mul_one]; exact hx
  have hr1 : S.w579066 (a 1 * a 2 * a 3 / a 0 ^ 3 - 1) < 1 := by
    have e : a 1 * a 2 * a 3 / a 0 ^ 3 = a 1 / a 0 * (a 2 / a 0) * (a 3 / a 0) := by
      field_simp [w713276 0]
    rw [e]; exact hm _ _ (hm _ _ (hu 1) (hu 2)) (hu 3)
  have w367731 : S.w579066 (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) < 1 := by
    rw [Valuation.map_sub_swap, sq]; exact hm _ _ hr1 hr1
  have w944431 : S.w579066 (v132842 D a 1 3 / (a 1 * a 3) * (v132842 D a 2 3 / (a 2 * a 3)) *
      (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2)) < f670928 D S.w579066 a ^ 2 := by
    rw [map_mul, map_mul]
    calc _ ≤ f670928 D S.w579066 a * f670928 D S.w579066 a * S.w579066 (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) :=
          mul_le_mul' (mul_le_mul' (w618899 1 3) (w618899 2 3)) le_rfl
      _ < f670928 D S.w579066 a * f670928 D S.w579066 a := mul_lt_of_lt_one_right (by rw [← sq]; exact w594193) w367731
      _ = f670928 D S.w579066 a ^ 2 := (sq _).symm
  have e : (m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + v132842 D a 1 3 / (a 1 * a 3) * (v132842 D a 2 3 / (a 2 * a 3)) =
      w104755 D S.δ0 a * a 0 + v132842 D a 1 3 / (a 1 * a 3) * (v132842 D a 2 3 / (a 2 * a 3)) *
        (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) := by
    simp only [w104755]
    field_simp [w713276 0, w713276 1, w713276 2, w713276 3]
    ring
  rw [e]
  exact Valuation.map_add_lt _ w857782 w944431

theorem w992168 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    m768693 D δ b 0 = 4 * (b 1 * D (b 2) * δ (b 3) - b 1 * δ (b 2) * D (b 3) - D (b 1) * b 2 * δ (b 3)
      + D (b 1) * δ (b 2) * b 3 + δ (b 1) * b 2 * D (b 3) - δ (b 1) * D (b 2) * b 3) ∧
    m768693 D δ b 1 = 4 * (b 0 * D (b 2) * δ (b 3) - b 0 * δ (b 2) * D (b 3) - D (b 0) * b 2 * δ (b 3)
      + D (b 0) * δ (b 2) * b 3 + δ (b 0) * b 2 * D (b 3) - δ (b 0) * D (b 2) * b 3) ∧
    m768693 D δ b 2 = 4 * (b 0 * D (b 1) * δ (b 3) - b 0 * δ (b 1) * D (b 3) - D (b 0) * b 1 * δ (b 3)
      + D (b 0) * δ (b 1) * b 3 + δ (b 0) * b 1 * D (b 3) - δ (b 0) * D (b 1) * b 3) ∧
    m768693 D δ b 3 = 4 * (b 0 * D (b 1) * δ (b 2) - b 0 * δ (b 1) * D (b 2) - D (b 0) * b 1 * δ (b 2)
      + D (b 0) * δ (b 1) * b 2 + δ (b 0) * b 1 * D (b 2) - δ (b 0) * D (b 1) * b 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [m768693, v015178, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply] <;>
    simp [Fin.succAbove] <;> ring_nf

theorem w763918 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) (hq : q.1 ≠ 2)
    (k : Fin 4) : ∃ j, m768693 D δ (v157470 a ζ q) k = m768693 D δ a j ∨ m768693 D δ (v157470 a ζ q) k = -m768693 D δ a j := by
  obtain ⟨i, s⟩ := q
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp_all
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  obtain ⟨h0, h1, h2, h3⟩ := w992168 D δ (v157470 a ζ (i, s))
  obtain ⟨w586492, g1, g2, w731638⟩ := w992168 D δ a
  rcases hi with rfl | rfl <;> cases s <;> rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [h0, h1, h2, h3] <;>
    simp only [v157470, v992182, w002935, w023256, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Bool.false_eq_true, ite_false, ite_true] <;>
    first
    | (refine ⟨0, Or.inl ?_⟩; rw [w586492] <;> ring1)
    | (refine ⟨0, Or.inr ?_⟩; rw [w586492] <;> ring1)
    | (refine ⟨1, Or.inl ?_⟩; rw [g1] <;> ring1)
    | (refine ⟨1, Or.inr ?_⟩; rw [g1] <;> ring1)
    | (refine ⟨2, Or.inl ?_⟩; rw [g2] <;> ring1)
    | (refine ⟨2, Or.inr ?_⟩; rw [g2] <;> ring1)
    | (refine ⟨3, Or.inl ?_⟩; rw [w731638] <;> ring1)
    | (refine ⟨3, Or.inr ?_⟩; rw [w731638] <;> ring1)

theorem w641522 {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (t : Γ)
    (hx : v x ≤ t) (hy : v y ≤ t) (hxy : v (x - y) < t) (n : ℕ) (hn : n ≠ 0) :
    v (x ^ n - y ^ n) < t ^ n := by
  rw [← geom_sum₂_mul, map_mul]
  have hs : v (∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)) ≤ t ^ (n - 1) := by
    apply Valuation.map_sum_le
    intro i hi
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.mp hi; omega
    rw [map_mul, map_pow, map_pow]
    calc v x ^ i * v y ^ (n - 1 - i) ≤ t ^ i * t ^ (n - 1 - i) :=
          mul_le_mul' (pow_le_pow_left' hx i) (pow_le_pow_left' hy _)
      _ = t ^ (n - 1) := by rw [← pow_add]; congr 1; omega
  have ht : t ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hxy)
  calc _ ≤ t ^ (n - 1) * v (x - y) := mul_le_mul' hs le_rfl
    _ < t ^ (n - 1) * t := mul_lt_mul_of_pos_left hxy (zero_lt_iff.mpr (pow_ne_zero _ ht))
    _ = t ^ n := by rw [← pow_succ]; congr 1; omega

theorem w553595 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F)
    (hx : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2)) :
    a 0 ^ 7 * m768693 D δ a 1 - a 1 ^ 7 * m768693 D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        v132842 D a 2 3 ∧
    a 0 ^ 7 * m768693 D δ a 2 + a 2 ^ 7 * m768693 D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        v132842 D a 1 3 ∧
    a 0 ^ 7 * m768693 D δ a 3 + a 3 ^ 7 * m768693 D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        v132842 D a 1 2 := by
  obtain ⟨w586492, g1, g2, w731638⟩ := w992168 D δ a
  refine ⟨?_, ?_, ?_⟩
  · rw [w586492, g1, v132842]
    linear_combination (4 * (D (a 2) * δ (a 3) - δ (a 2) * D (a 3))) * hx -
      (4 * (a 2 * δ (a 3) - δ (a 2) * a 3)) * hd
  · rw [w586492, g2, v132842]
    linear_combination (4 * (D (a 1) * δ (a 3) - δ (a 1) * D (a 3))) * hx -
      (4 * (a 1 * δ (a 3) - δ (a 1) * a 3)) * hd
  · rw [w586492, w731638, v132842]
    linear_combination (4 * (D (a 1) * δ (a 2) - δ (a 1) * D (a 2))) * hx -
      (4 * (a 1 * δ (a 2) - δ (a 1) * a 2)) * hd

theorem w503453 {F : Type} [Field F] (v : Valuation F Γ) (x y M M0 η P s : F)
    (N f670928 : Γ) (hs : s = 1 ∨ s = -1) (hx : v x = N) (hy : v y = N) (hxy : v (y - x) < N)
    (hN : N ≠ 0) (hep : f670928 ≠ 0) (h2 : v 2 < 1) (w646646 : v M0 ≤ f670928 * N ^ 3) (hη : v η < N ^ 8)
    (hP : v P ≤ f670928 * N ^ 2) (w759487 : x ^ 7 * M + s * y ^ 7 * M0 = η * P) :
    v (M - M0) < f670928 * N ^ 3 := by
  have hE : 0 < f670928 * N ^ 3 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have w238992 : 0 < f670928 * N ^ 2 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have w743545 : 0 < N ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hvs : v s = 1 := by rcases hs with rfl | rfl <;> simp
  have e1 : N ^ 8 * (f670928 * N ^ 2) = N ^ 7 * (f670928 * N ^ 3) := by
    have a1 : N ^ 8 = N ^ 7 * N := pow_succ N 7
    have a2 : N ^ 3 = N ^ 2 * N := pow_succ N 2
    rw [a1, a2]; ac_rfl
  have hA : v (η * P) < N ^ 7 * (f670928 * N ^ 3) := by
    rw [map_mul, ← e1]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hP zero_le) (mul_lt_mul_of_pos_right hη w238992)
  have hB : v (s * (y ^ 7 - x ^ 7) * M0) < N ^ 7 * (f670928 * N ^ 3) := by
    rw [map_mul, map_mul, hvs, one_mul]
    have hd := w641522 v y x N hy.le hx.le hxy 7 (by norm_num)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left w646646 zero_le) (mul_lt_mul_of_pos_right hd hE)
  have hC : v (M + s * M0) < f670928 * N ^ 3 := by
    have e2 : x ^ 7 * (M + s * M0) = η * P - s * (y ^ 7 - x ^ 7) * M0 := by
      rw [← w759487]; ring
    have h3 : v (x ^ 7 * (M + s * M0)) < N ^ 7 * (f670928 * N ^ 3) := by
      rw [e2]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hA hB)
    rw [map_mul, map_pow, hx] at h3
    exact (mul_lt_mul_iff_right₀ w743545).mp h3
  rcases hs with rfl | rfl
  · have w694113 : M - M0 = (M + 1 * M0) - 2 * M0 := by ring
    rw [w694113]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _)      (max_lt hC ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left      w646646 zero_le) (mul_lt_of_lt_one_left hE h2)
  · have w694113 : M - M0 = M + -1 * M0 := by ring
    rw [w694113]; exact hC

theorem w207361 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a) (hC : ∀ d q, ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1) :
    ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.w579066 (m768693 D S.δ0 (v157470 a (algebraMap K F z) q) k - m768693 D S.δ0 a 0) < f670928 D S.w579066 a * n746359 S.w579066 a ^ 3 := by
  intro q hq k
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have w573381 : ∀ i, S.w579066 (a i) = n746359 S.w579066 a := by
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w579066 (a i))
    have hm' : n746359 S.w579066 a = S.w579066 (a m) := hm
    intro i
    rw [hm']
    apply Valuation.map_eq_of_sub_lt
    rw [← hm']; exact hO i m
  have hN : n746359 S.w579066 a ≠ 0 := by rw [← w573381 0]; simpa using hs.ne 0
  have hep : f670928 D S.w579066 a ≠ 0 := by
    intro h0; apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hE : 0 < f670928 D S.w579066 a * n746359 S.w579066 a ^ 3 :=
    zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have h2 : S.w579066 (2 : F) < 1 := by simpa using S.small
  have h2p : 0 < S.w579066 (2 : F) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr two_ne_zero)
  have hjm : ∀ j, S.w579066 (m768693 D S.δ0 a j) ≤ f670928 D S.w579066 a * n746359 S.w579066 a ^ 3 := by
    have hxi := ho.2.1
    unfold w486531 at hxi
    rw [dif_neg ho.1, dif_neg (fun ⟨q, hq⟩ => hA q hq), hB] at hxi
    have hmax : max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) ≤ f670928 D S.w579066 a :=
      (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (4 : ℕ) ≠ 0)).mp hxi.le
    intro j
    have hmn : w544947 D S.w579066 S.δ0 a j ≤ f670928 D S.w579066 a :=
      le_trans (Finset.le_sup (f := w544947 D S.w579066 S.δ0 a) (Finset.mem_univ j))
        (le_trans (le_max_right _ _) hmax)
    unfold w544947 at hmn
    exact (div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 3 hN))).mp hmn
  obtain ⟨e, he⟩ : ∃ e : F, e = a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4 := ⟨_, rfl⟩
  have w336380 : ∀ i j, S.w579066 (a i ^ 4 - a j ^ 4) < n746359 S.w579066 a ^ 4 := fun i j =>
    w641522 S.w579066 _ _ _ (w573381 i).le (w573381 j).le (hO i j) 4 (by norm_num)
  have w431311 : ∀ i, S.w579066 (a i ^ 4) ≤ n746359 S.w579066 a ^ 4 := fun i => by rw [map_pow, w573381]
  have hc : S.w579066 (a 1 ^ 4 + a 2 ^ 4 - a 0 ^ 4) ≤ n746359 S.w579066 a ^ 4 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (w431311 1) (w431311 2)) (w431311 0)
  have w759487 : e ^ 2 = 2 * -(e * (a 1 ^ 4 + a 2 ^ 4 - a 0 ^ 4) +
      (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [he]; linear_combination hs.eq
  have w441559 : S.w579066 e ^ 2 < S.w579066 2 * n746359 S.w579066 a ^ 8 := by
    have hb : S.w579066 e ^ 2 ≤ S.w579066 2 * max (S.w579066 e * n746359 S.w579066 a ^ 4)
        (S.w579066 (a 0 ^ 4 - a 1 ^ 4) * S.w579066 (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [← map_pow, w759487, map_mul, Valuation.map_neg]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      refine le_trans (Valuation.map_add _ _ _) (max_le_max ?_ (le_of_eq (map_mul _ _ _)))
      rw [map_mul]
      exact mul_le_mul_of_nonneg_left hc zero_le
    have w728137 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) * S.w579066 (a 0 ^ 4 - a 2 ^ 4) < n746359 S.w579066 a ^ 8 := by
      have := mul_lt_mul'' (w336380 0 1) (w336380 0 2) zero_le zero_le
      rwa [← pow_add] at this
    have w393059 : 0 < S.w579066 2 * n746359 S.w579066 a ^ 8 :=
      mul_pos h2p (zero_lt_iff.mpr (pow_ne_zero _ hN))
    rcases le_total (S.w579066 e * n746359 S.w579066 a ^ 4)
        (S.w579066 (a 0 ^ 4 - a 1 ^ 4) * S.w579066 (a 0 ^ 4 - a 2 ^ 4)) with hm | hm
    · rw [max_eq_right hm] at hb
      exact lt_of_le_of_lt hb (mul_lt_mul_of_pos_left w728137 h2p)
    · rw [max_eq_left hm] at hb
      by_cases he0 : S.w579066 e = 0
      · rw [he0, zero_pow two_ne_zero]; exact w393059
      have h1 : S.w579066 e ≤ S.w579066 2 * n746359 S.w579066 a ^ 4 := by
        have h3 : S.w579066 e * S.w579066 e ≤ S.w579066 e * (S.w579066 2 * n746359 S.w579066 a ^ 4) := by
          rw [← sq, mul_left_comm]; exact hb
        by_contra hlt
        exact absurd h3
          (not_le.mpr (mul_lt_mul_of_pos_left (not_le.mp hlt) (zero_lt_iff.mpr he0)))
      have w033666 : (S.w579066 2 * n746359 S.w579066 a ^ 4) ^ 2 = S.w579066 2 * (S.w579066 2 * n746359 S.w579066 a ^ 8) := by
        rw [mul_pow, ← pow_mul, sq, mul_assoc]
      calc S.w579066 e ^ 2 ≤ (S.w579066 2 * n746359 S.w579066 a ^ 4) ^ 2 := pow_le_pow_left' h1 2
        _ = S.w579066 2 * (S.w579066 2 * n746359 S.w579066 a ^ 8) := w033666
        _ < S.w579066 2 * n746359 S.w579066 a ^ 8 := mul_lt_of_lt_one_left w393059 h2
  obtain ⟨η, hη⟩ : ∃ η : F, η = 4 * (a 0 ^ 7 * S.δ0 (a 0) + a 3 ^ 7 * S.δ0 (a 3) -
      a 1 ^ 7 * S.δ0 (a 1) - a 2 ^ 7 * S.δ0 (a 2)) := ⟨_, rfl⟩
  have hR1 := (w831082 K F S.w579066 S.δ0 h2 S.w121116).1 a hs.eq
  rw [← hη, ← he] at hR1
  have w110318 : S.w579066 η < n746359 S.w579066 a ^ 8 := by
    have hsplit : η = (η + e ^ 2 / 2) - e ^ 2 / 2 := by ring
    rw [hsplit]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt hR1
        (mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hN)) h2)
    · rw [map_div₀, map_pow, div_lt_iff₀ h2p, mul_comm]; exact w441559
  have hd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have w376869 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ w376869
    norm_num at h
    linear_combination h
  obtain ⟨w674330, w399631, w514551⟩ := w553595 D S.δ0 a hs.eq hd
  rw [← hη] at w674330 w399631 w514551
  have w618899 : ∀ r s, S.w579066 (v132842 D a r s) ≤ f670928 D S.w579066 a * n746359 S.w579066 a ^ 2 := by
    intro r s
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2))
      (Finset.mem_univ (r, s))
  have w286148 : ∀ j, S.w579066 (m768693 D S.δ0 a j - m768693 D S.δ0 a 0) < f670928 D S.w579066 a * n746359 S.w579066 a ^ 3 := by
    intro j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl | rfl
    · rw [sub_self, map_zero]; exact hE
    · exact w503453 S.w579066 (a 0) (a 1) _ _ _ _ (-1) _ _ (Or.inr rfl) (w573381 0) (w573381 1)
        (hO 1 0) hN hep h2 (hjm 0) w110318 (w618899 2 3) (by rw [← w674330]; ring)
    · exact w503453 S.w579066 (a 0) (a 2) _ _ _ _ 1 _ _ (Or.inl rfl) (w573381 0) (w573381 2)
        (hO 2 0) hN hep h2 (hjm 0) w110318 (w618899 1 3) (by rw [← w399631]; ring)
    · exact w503453 S.w579066 (a 0) (a 3) _ _ _ _ 1 _ _ (Or.inl rfl) (w573381 0) (w573381 3)
        (hO 3 0) hN hep h2 (hjm 0) w110318 (w618899 1 2) (by rw [← w514551]; ring)
  have w264725 : ∀ j, S.w579066 (m768693 D S.δ0 a j - m768693 D S.δ0 a 0) < f670928 D S.w579066 a * n746359 S.w579066 a ^ 3 ∧
      S.w579066 (-m768693 D S.δ0 a j - m768693 D S.δ0 a 0) < f670928 D S.w579066 a * n746359 S.w579066 a ^ 3 := by
    intro j
    refine ⟨w286148 j, ?_⟩
    have e1 : -m768693 D S.δ0 a j - m768693 D S.δ0 a 0 =
        -(m768693 D S.δ0 a j - m768693 D S.δ0 a 0) - 2 * m768693 D S.δ0 a 0 := by ring
    rw [e1]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [Valuation.map_neg]; exact w286148 j
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hjm 0) zero_le)
        (mul_lt_of_lt_one_left hE h2)
  obtain ⟨j, hj | hj⟩ := w763918 D S.δ0 a (algebraMap K F z) q hq k <;> rw [hj]
  exacts [(w264725 j).1, (w264725 j).2]

theorem w752101 {x y A B : Γ} (hx : x ≤ A) (hy : y < B) (hA : 0 < A) :
    x * y < A * B :=
  lt_of_le_of_lt (mul_le_mul' hx le_rfl) (mul_lt_mul_of_pos_left hy hA)

theorem w025340 {x y A B : Γ} (hx : x < A) (hy : y ≤ B) (hB : 0 < B) :
    x * y < A * B :=
  lt_of_le_of_lt (mul_le_mul' le_rfl hy) (mul_lt_mul_of_pos_right hx hB)

theorem w105480 {γ : Γ} (h : γ ^ 2 < 1) : γ < 1 := by
  by_contra hc
  exact absurd h (not_lt.mpr (one_le_pow₀ (not_lt.mp hc)))

theorem w394407 {F : Type} [Field F] (w : Valuation F Γ) {c : F}
    (hc : w (c - 1) < 1) : w c ≤ 1 := by
  have h := w.map_add (c - 1) 1
  rw [sub_add_cancel, map_one] at h
  exact le_trans h (max_le hc.le le_rfl)

theorem w170140 {F : Type} [Field F] (w : Valuation F Γ) {c d : F}
    (hc : w (c - 1) < 1) (hd : w (d - 1) < 1) : w (c * d - 1) < 1 := by
  have e : c * d - 1 = c * (d - 1) + (c - 1) := by ring
  rw [e]
  refine w.map_add_lt ?_ hc
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_mul' (w394407 w hc) le_rfl) (by rwa [one_mul])

theorem w185702 {F : Type} [Field F] (w : Valuation F Γ) {c : F}
    (hc : w (c - 1) < 1) (n : ℕ) : w (c ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact w170140 w ih hc

theorem w241304 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {c : F} (hc : w (c - 1) < 1) : w (-c - 1) < 1 := by
  have e : -c - 1 = -(c - 1) - 2 := by ring
  rw [e]
  exact w.map_sub_lt (by rwa [Valuation.map_neg]) h2

theorem w779987 {F : Type} [Field F] (w : Valuation F Γ) {c x : F} {E : Γ}
    (hc : w (c - 1) < 1) (hx : w x ≤ E) (hE : E ≠ 0) : w (c * x - x) < E := by
  have e : c * x - x = (c - 1) * x := by ring
  rw [e, map_mul]
  by_cases h0 : w x = 0
  · rw [h0, mul_zero]; exact zero_lt_iff.mpr hE
  · exact lt_of_lt_of_le (by simpa using mul_lt_mul_of_pos_right hc (zero_lt_iff.mpr h0)) hx

theorem w434891 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0)
    (h : w (x - y) < w y) : w (x / y - 1) < 1 := by
  have e : x / y - 1 = (x - y) / y := by field_simp
  rw [e, map_div₀, div_lt_iff₀ (zero_lt_iff.mpr (by simpa using hy)), one_mul]
  exact h

theorem w131730 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hz : ζ ^ 8 = -1) (h1 : w ζ = 1) : w (ζ - 1) < 1 := by
  have h3 : w (ζ ^ 4 + 1) < 1 := by
    apply w105480
    have e : (ζ ^ 4 + 1) ^ 2 = 2 * ζ ^ 4 := by linear_combination hz
    rw [← map_pow, e, map_mul, map_pow, h1, one_pow, mul_one]
    exact h2
  have h4 : w (ζ ^ 2 + 1) < 1 := by
    apply w105480
    have e : (ζ ^ 2 + 1) ^ 2 = (ζ ^ 4 + 1) + 2 * ζ ^ 2 := by ring
    rw [← map_pow, e]
    refine w.map_add_lt h3 ?_
    rw [map_mul, map_pow, h1, one_pow, mul_one]
    exact h2
  apply w105480
  have e : (ζ - 1) ^ 2 = (ζ ^ 2 + 1) - 2 * ζ := by ring
  rw [← map_pow, e]
  refine w.map_sub_lt h4 ?_
  rw [map_mul, h1, mul_one]
  exact h2

theorem w946037 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) (h2 : w 2 < 1) (w739633 : (2 : F) ≠ 0) : w (δ (-2) / 2 + 1) < 1 := by
  have w503105 : w (2 : F) ≠ 0 := by simpa using w739633
  have e0 : δ 0 = 0 := by simpa using hap.mul 0 0
  have e1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simp only [Nat.cast_ofNat, mul_one, one_mul, map_one] at h
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at h
  have w469303 : w (δ (-1)) ≤ w 2 := by
    have h := hap.add 1 (-1)
    rw [add_neg_cancel, e0] at h
    simp only [Nat.cast_ofNat, map_one, Valuation.map_neg, max_self, mul_one] at h
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rwa [Valuation.map_neg]) e1
  have w720830 : w (δ 2 - 2) ≤ w 2 * w 2 := by simpa using hap.prime
  have w526930 : w (δ (-2) - (-1) * δ 2 - 2 * δ (-1)) ≤ w 2 * w 2 := by
    have h := hap.mul (-1) 2
    simp only [Nat.cast_ofNat, Valuation.map_neg, map_one, one_mul] at h
    rwa [show (-1 : F) * 2 = -2 by ring] at h
  have hsum : w (δ (-2) + 2) ≤ w 2 * w 2 := by
    have e : δ (-2) + 2 = (δ (-2) - (-1) * δ 2 - 2 * δ (-1)) - (δ 2 - 2) + 2 * δ (-1) := by
      ring
    rw [e]
    refine w.map_add_le (w.map_sub_le w526930 w720830) ?_
    rw [map_mul]
    exact mul_le_mul' le_rfl w469303
  have e : δ (-2) / 2 + 1 = (δ (-2) + 2) / 2 := by field_simp
  rw [e, map_div₀]
  exact lt_of_le_of_lt ((div_le_iff₀ (zero_lt_iff.mpr w503105)).mpr hsum) h2

theorem w961647 (w831082 : v667774) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) (w739633 : (2 : F) ≠ 0) (ζ : F) (hz : ζ ^ 8 = -1) (h1 : w ζ = 1)
    (hU : w (ζ - 1) < 1) : w (4 * δ ζ - 1) < 1 := by
  have hR := (w831082 K F w δ h2 hap).2 ζ hU
  rw [hz, show (-1 : F) - 1 = -2 by norm_num] at hR
  have w315701 : w (ζ ^ 2 - 1) ≤ 1 := (w185702 w hU 2).le
  have w596486 : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2))) ≤ w 2 := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [map_mul]; exact (mul_le_mul' le_rfl w315701).trans_eq (mul_one _)
    · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact (mul_le_mul' le_rfl h2.le).trans_eq (mul_one _)
    · rw [Valuation.map_neg]
  have hA := w946037 w δ hap h2 w739633
  have h3 : w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) < 1 := by
    have e : 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
        (δ (-2) / 2 + 1) - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by ring
    rw [e]
    exact w.map_sub_lt hA (lt_of_le_of_lt (le_trans hR w596486) h2)
  have e : 4 * δ ζ - 1 = -ζ * (4 * ζ ^ 7 * δ ζ + ζ ^ 4) + (ζ ^ 5 - 1) := by
    linear_combination (4 * δ ζ) * hz
  rw [e]
  refine w.map_add_lt ?_ (w185702 w hU 5)
  rw [map_mul, Valuation.map_neg, h1, one_mul]
  exact h3

theorem w406791 {F : Type} [Field F] (w : Valuation F Γ) {E : Γ} (hE : E ≠ 0)
    (M m m0 c1 c2 w665140 T R : F) (he : M = c1 * m + c2 * w665140 + R) (hc1 : w (c1 - 1) < 1)
    (w009678 : w (c2 - 1) < 1) (hm : w m ≤ E) (hmm : w (m - m0) < E) (hD : w w665140 ≤ E)
    (w432260 : w (w665140 - T) < E) (hR : w R < E) : w (M - (m0 + T)) < E := by
  have e : M - (m0 + T) = (c1 * m - m) + (m - m0) + (c2 * w665140 - w665140) + (w665140 - T) + R := by
    rw [he]; ring
  rw [e]
  refine w.map_add_lt (w.map_add_lt (w.map_add_lt (w.map_add_lt ?_ hmm) ?_) w432260) hR
  · exact w779987 w hc1 hm hE
  · exact w779987 w w009678 hD hE

theorem w083853 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    m768693 D δ (w023256 b) k = m768693 D δ b (k + 2) := by
  simp only [m768693]
  congr 1
  fin_cases k <;> simp [v015178, w023256, Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem w490103 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    m768693 D δ (w002935 ζ 2 a) 0 = -ζ ^ 2 * m768693 D δ a 0 + (-4 * ζ * δ ζ) * (a 2 * v132842 D a 1 3) +
      4 * ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * v132842 D a 3 2 +
        (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * v132842 D a 2 1) := by
  simp [m768693, v015178, w002935, v132842, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem w777418 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    m768693 D δ (w002935 ζ 2 a) 1 = -ζ * m768693 D δ a 3 + (4 * δ ζ) * (a 1 * v132842 D a 0 2) +
      4 * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * v132842 D a 0 2) := by
  simp [m768693, v015178, w002935, v132842, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem w292307 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    m768693 D δ (w002935 ζ 2 a) 2 = -ζ ^ 2 * m768693 D δ a 2 + (4 * ζ * δ ζ) * (a 0 * v132842 D a 1 3) +
      4 * ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * v132842 D a 0 3 +
        (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * v132842 D a 1 0) := by
  simp [m768693, v015178, w002935, v132842, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem w052585 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    m768693 D δ (w002935 ζ 2 a) 3 = -ζ * m768693 D δ a 1 + (-4 * δ ζ) * (a 3 * v132842 D a 0 2) +
      4 * ((δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * v132842 D a 2 0) := by
  simp [m768693, v015178, w002935, v132842, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem w197278 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a) (hC : ∀ d q, ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.w579066 (m768693 D S.δ0 (v157470 a (algebraMap K F z) q) k - m768693 D S.δ0 a 0) < f670928 D S.w579066 a * n746359 S.w579066 a ^ 3) :
    ∀ s k, S.w579066 (m768693 D S.δ0 (v157470 a (algebraMap K F z) (2, s)) k - (m768693 D S.δ0 a 0 + a 0 ^ 3 * (v132842 D a 1 3 / (a 1 * a 3)))) <
      f670928 D S.w579066 a * n746359 S.w579066 a ^ 3 := by
  have hζ1 : S.w579066 (algebraMap K F z) = 1 := w454449 _ z hz
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hDz : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have h2 : S.w579066 (2 : F) < 1 := by simpa using S.small
  have w739633 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr (by norm_num)
  have h80 : (8 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 8]
    exact (map_ne_zero _).mpr (by norm_num)
  have ha0 := hs.ne 0
  have w350689 := hs.ne 1
  have w158765 := hs.ne 2
  have w773225 := hs.ne 3
  have w121756 : ∀ i, S.w579066 (a i) = n746359 S.w579066 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w579066 (a i))
    have hk' : n746359 S.w579066 a = S.w579066 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hN : n746359 S.w579066 a ≠ 0 := by rw [← w121756 0]; simpa using ha0
  have w291740 : 0 < n746359 S.w579066 a := zero_lt_iff.mpr hN
  have w618899 : ∀ i j, S.w579066 (v132842 D a i j) ≤ f670928 D S.w579066 a * n746359 S.w579066 a ^ 2 := by
    intro i j
    rw [f670928, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hep : f670928 D S.w579066 a ≠ 0 := by
    intro h0
    have h := w618899 0 1
    rw [h0, zero_mul] at h
    exact hs.w727026 0 1 (by decide) (by simpa using le_antisymm h zero_le)
  set E := f670928 D S.w579066 a * n746359 S.w579066 a ^ 3 with w730890
  have hE : E ≠ 0 := mul_ne_zero hep (pow_ne_zero 3 hN)
  have w655835 : 0 < E := zero_lt_iff.mpr hE
  have hjm : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a := by
    have h := ht.2.1
    unfold w486531 at h
    rw [dif_neg ho.1, dif_neg (fun ⟨q, hq⟩ => hA q hq), hB] at h
    have h' := le_trans (pow_le_pow_left' (le_max_right (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a)) 4) h.le
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h'
  have hmi : ∀ k, S.w579066 (m768693 D S.δ0 a k) ≤ E := by
    intro k
    have h1 : w544947 D S.w579066 S.δ0 a k ≤ f670928 D S.w579066 a :=
      le_trans (Finset.le_sup (f := w544947 D S.w579066 S.δ0 a) (Finset.mem_univ k)) hjm
    rw [w544947, div_le_iff₀ (pow_pos w291740 3)] at h1
    exact h1
  have w646646 : ∀ k, S.w579066 (m768693 D S.δ0 a k - m768693 D S.δ0 a 0) < E := by
    intro k
    simpa [v157470, v992182, w002935] using hM (0, false) (by decide) k
  have w000837 : S.w579066 (algebraMap K F z - 1) < 1 := w131730 S.w579066 h2 hz' hζ1
  have w887134 : S.w579066 (4 * S.δ0 (algebraMap K F z) - 1) < 1 :=
    w961647 w831082 (K := K) S.w579066 S.δ0 h2 S.w121116 w739633 _ hz' hζ1 w000837
  have hr : ∀ i, S.w579066 (a i / a 0 - 1) < 1 := fun i =>
    w434891 S.w579066 ha0 (by rw [w121756 0]; exact hO i 0)
  have hNN : ∀ x : Γ, x ≤ f670928 D S.w579066 a * n746359 S.w579066 a ^ 2 → n746359 S.w579066 a * x ≤ E := by
    intro x hx
    calc n746359 S.w579066 a * x ≤ n746359 S.w579066 a * (f670928 D S.w579066 a * n746359 S.w579066 a ^ 2) := mul_le_mul' le_rfl hx
      _ = E := by rw [w730890, mul_left_comm, ← pow_succ']
  have w348618 : ∀ i j l, S.w579066 (a i * v132842 D a j l) ≤ E := by
    intro i j l
    rw [map_mul, w121756]
    exact hNN _ (w618899 j l)
  set T := a 0 ^ 3 * (v132842 D a 1 3 / (a 1 * a 3)) with hT
  have w438916 : S.w579066 T ≤ E := by
    rw [hT, map_mul, map_pow, map_div₀, map_mul]
    simp only [w121756]
    have h1 : S.w579066 (v132842 D a 1 3) / (n746359 S.w579066 a * n746359 S.w579066 a) ≤ f670928 D S.w579066 a := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero hN hN)), ← sq]
      exact w618899 1 3
    rw [w730890, mul_comm (f670928 D S.w579066 a)]
    exact mul_le_mul' le_rfl h1
  have w450548 : ∀ i, S.w579066 (a i * v132842 D a 1 3 - T) < E := by
    intro i
    have e : a i * v132842 D a 1 3 = (a i / a 0 * (a 1 / a 0 * (a 3 / a 0))) * T := by
      rw [hT]; field_simp
    rw [e]
    exact w779987 S.w579066
      (w170140 S.w579066 (hr i) (w170140 S.w579066 (hr 1) (hr 3)))
      w438916 hE
  have hSd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0 := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h' : (8 : F) * (a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
        a 2 ^ 7 * D (a 2)) = 0 := by
      norm_num at h
      linear_combination h
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact absurd h'' h80
    · exact h''
  have hW : a 0 ^ 7 * a 1 * a 3 * v132842 D a 0 2 - a 0 ^ 8 * a 2 * v132842 D a 1 3 =
      (a 1 ^ 8 - a 0 ^ 8) * (a 2 * v132842 D a 1 3) - (a 0 ^ 8 - a 2 ^ 8) * (a 1 * v132842 D a 2 3) := by
    simp only [v132842]
    linear_combination (-(a 1 * a 2 * a 3)) * hSd + (a 1 * a 2 * D (a 3)) * hs.eq
  have w376869 : ∀ i, S.w579066 (a i ^ 8 - a 0 ^ 8) < n746359 S.w579066 a ^ 8 := by
    intro i
    have e : a i ^ 8 = (a i / a 0) ^ 8 * a 0 ^ 8 := by field_simp
    rw [e]
    exact w779987 S.w579066 (w185702 S.w579066 (hr i) 8)
      (le_of_eq (by rw [map_pow, w121756])) (pow_ne_zero 8 hN)
  have w703229 : S.w579066 (a 0 ^ 7 * a 1 * a 3 * v132842 D a 0 2 - a 0 ^ 8 * a 2 * v132842 D a 1 3) <
      n746359 S.w579066 a ^ 8 * E := by
    rw [hW]
    refine S.w579066.map_sub_lt ?_ ?_
    · rw [map_mul]; exact w025340 (w376869 1) (w348618 2 1 3) w655835
    · rw [map_mul, Valuation.map_sub_swap]
      exact w025340 (w376869 2) (w348618 1 2 3) w655835
  have w571657 : ∀ i, S.w579066 (a i * v132842 D a 0 2 - T) < E := by
    intro i
    have e : a i * v132842 D a 0 2 - T =
        a i * (a 0 ^ 7 * a 1 * a 3 * v132842 D a 0 2 - a 0 ^ 8 * a 2 * v132842 D a 1 3) /
          (a 0 ^ 7 * a 1 * a 3) + ((a i / a 0 * (a 2 / a 0)) * T - T) := by
      rw [hT]; field_simp; ring
    rw [e]
    refine S.w579066.map_add_lt ?_ (w779987 S.w579066
      (w170140 S.w579066 (hr i) (hr 2)) w438916 hE)
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow]
    simp only [w121756]
    rw [div_lt_iff₀ (zero_lt_iff.mpr (by simp [hN]))]
    calc n746359 S.w579066 a * S.w579066 (a 0 ^ 7 * a 1 * a 3 * v132842 D a 0 2 - a 0 ^ 8 * a 2 * v132842 D a 1 3)
        < n746359 S.w579066 a * (n746359 S.w579066 a ^ 8 * E) := mul_lt_mul_of_pos_left w703229 w291740
      _ = E * (n746359 S.w579066 a ^ 7 * n746359 S.w579066 a * n746359 S.w579066 a) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have w877478 : ∀ i j l, S.w579066 ((S.δ0 (algebraMap K F z * a i) - algebraMap K F z * S.δ0 (a i) -
      a i * S.δ0 (algebraMap K F z)) * v132842 D a j l) ≤ S.w579066 2 * E := by
    intro i j l
    have h := S.w121116.mul (algebraMap K F z) (a i)
    simp only [Nat.cast_ofNat] at h
    rw [hζ1, one_mul, w121756] at h
    rw [map_mul, w730890]
    calc _ ≤ S.w579066 2 * n746359 S.w579066 a * (f670928 D S.w579066 a * n746359 S.w579066 a ^ 2) := mul_le_mul' h (w618899 j l)
      _ = S.w579066 2 * (f670928 D S.w579066 a * n746359 S.w579066 a ^ 3) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have w864785 : S.w579066 (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' h2.le h2.le
  have w840424 : ∀ x : F, S.w579066 x ≤ S.w579066 2 * E →
      S.w579066 (4 * x) < E ∧ S.w579066 (4 * algebraMap K F z * x) < E := by
    intro x hx
    have hx' : S.w579066 x < E :=
      lt_of_le_of_lt hx (by simpa using mul_lt_mul_of_pos_right h2 w655835)
    constructor
    · rw [map_mul]; exact lt_of_le_of_lt ((mul_le_mul' w864785 le_rfl).trans_eq (one_mul _)) hx'
    · rw [map_mul, map_mul, hζ1, mul_one]
      exact lt_of_le_of_lt ((mul_le_mul' w864785 le_rfl).trans_eq (one_mul _)) hx'
  have hc1 : S.w579066 (-algebraMap K F z - 1) < 1 := w241304 S.w579066 h2 w000837
  have w009678 : S.w579066 (-algebraMap K F z ^ 2 - 1) < 1 :=
    w241304 S.w579066 h2 (w185702 S.w579066 w000837 2)
  have w036682 : ∀ k, S.w579066 (m768693 D S.δ0 (w002935 (algebraMap K F z) 2 a) k -
      (m768693 D S.δ0 a 0 + T)) < E := by
    intro k
    fin_cases k
    · refine w406791 S.w579066 hE _ _ _ _ _ _ _ _
        (w490103 D S.δ0 a _ hDz) w009678 ?_ (hmi 0) (w646646 0) (w348618 2 1 3)
        (w450548 2) (w840424 _ (S.w579066.map_add_le (w877478 1 3 2) (w877478 3 2 1))).2
      rw [show -4 * algebraMap K F z * S.δ0 (algebraMap K F z) =
        -(algebraMap K F z * (4 * S.δ0 (algebraMap K F z))) by ring]
      exact w241304 S.w579066 h2 (w170140 S.w579066 w000837 w887134)
    · exact w406791 S.w579066 hE _ _ _ _ _ _ _ _
        (w777418 D S.δ0 a _ hDz) hc1 w887134 (hmi 3) (w646646 3) (w348618 1 0 2)
        (w571657 1) (w840424 _ (w877478 1 0 2)).1
    · refine w406791 S.w579066 hE _ _ _ _ _ _ _ _
        (w292307 D S.δ0 a _ hDz) w009678 ?_ (hmi 2) (w646646 2) (w348618 0 1 3)
        (w450548 0) (w840424 _ (S.w579066.map_add_le (w877478 1 0 3) (w877478 3 1 0))).2
      rw [show 4 * algebraMap K F z * S.δ0 (algebraMap K F z) =
        algebraMap K F z * (4 * S.δ0 (algebraMap K F z)) by ring]
      exact w170140 S.w579066 w000837 w887134
    · refine w406791 S.w579066 hE _ _ _ _ _ _ _ _
        (w052585 D S.δ0 a _ hDz) hc1 ?_ (hmi 1) (w646646 1) (w348618 3 0 2)
        (w571657 3) (w840424 _ (w877478 3 2 0)).1
      rw [show -4 * S.δ0 (algebraMap K F z) = -(4 * S.δ0 (algebraMap K F z)) by ring]
      exact w241304 S.w579066 h2 w887134
  intro s k
  cases s
  · have hc : v157470 a (algebraMap K F z) (2, false) = w002935 (algebraMap K F z) 2 a := by
      simp [v157470, v992182]
    rw [hc]
    exact w036682 k
  · have hc : v157470 a (algebraMap K F z) (2, true) = w023256 (w002935 (algebraMap K F z) 2 a) := by
      simp [v157470, v992182]
    rw [hc, w083853]
    exact w036682 (k + 2)

theorem w704620 {x Y e : Γ} (hx : x ≤ Y) (he : e < 1) (hY : Y ≠ 0) :
    x * e < Y := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul]; exact zero_lt_iff.mpr hY
  calc x * e < x * 1 := mul_lt_mul_of_pos_left he (zero_lt_iff.mpr h0)
    _ = x := mul_one x
    _ ≤ Y := hx

theorem w941958 {F : Type} [Field F] (w : Valuation F Γ) (B : F)
    (hB1 : w B = 1) (h : w (B - 1) < 1) (n : ℕ) : w (B ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show B ^ (n + 1) - 1 = B * (B ^ n - 1) + (B - 1) by ring]
    apply Valuation.map_add_lt _ _ h
    rw [map_mul, hB1, one_mul]
    exact ih

theorem w679502 {x y : Γ} (hx : x < 1) (hy : y ≤ 1) : x * y < 1 :=
  lt_of_le_of_lt (mul_le_mul' le_rfl hy) (by rwa [mul_one])

theorem w691179 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    m768693 D δ b 0 = 4 * (b 1 * (D (b 2) * δ (b 3) - δ (b 2) * D (b 3)) -
      D (b 1) * (b 2 * δ (b 3) - δ (b 2) * b 3) + δ (b 1) * (b 2 * D (b 3) - D (b 2) * b 3)) := by
  simp [m768693, v015178, Matrix.det_fin_three, Fin.succAbove]
  left
  ring


theorem w478059 (w831082 : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (w713276 : ∀ i, b i ≠ 0) (hbe : b 0 ^ 8 ≠ b 1 ^ 8) (w573381 : ∀ i, w (b i) = n746359 w b)
    (hB : w (b 2 / b 3 - 1) < 1) (hep : f670928 D w b ≠ 0) :
    w (w163276 D δ b + v132842 D b 1 3 / (b 1 * b 3) * (m768693 D δ b 0 / (b 1 * b 2 * b 3)) *
      (b 2 ^ 8 / (b 1 ^ 4 * b 3 ^ 4))) < f670928 D w b ^ 2 := by
  have h1 := w713276 1
  have h2' := w713276 2
  have h3 := w713276 3
  have w279899 : (2 : F) ≠ 0 := fun h =>
    two_ne_zero (α := K) ((algebraMap K F).injective (by rw [map_ofNat, map_zero]; exact h))
  have w772833 : v641011 b = b 2 ^ 8 - b 3 ^ 8 := by unfold v641011; linear_combination heq
  have hg : v641011 b / b 3 ^ 8 = (b 2 / b 3) ^ 8 - 1 := by
    rw [div_pow, div_sub_one (pow_ne_zero _ h3), w772833]
  have hgne : b 2 ^ 8 - b 3 ^ 8 ≠ 0 := by
    rw [← w772833]; unfold v641011; exact sub_ne_zero.mpr hbe
  have w840640 : (b 2 / b 3) ^ 8 - 1 ≠ 0 := by
    rw [← hg, w772833]; exact div_ne_zero hgne (pow_ne_zero _ h3)
  have key : w163276 D δ b + v132842 D b 1 3 / (b 1 * b 3) * (m768693 D δ b 0 / (b 1 * b 2 * b 3)) *
      (b 2 ^ 8 / (b 1 ^ 4 * b 3 ^ 4)) =
      (v132842 D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4 *
               (δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
                 ((b 2 / b 3) ^ 4 - 1)) +
        (v132842 D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4 * ((b 2 / b 3) ^ 4 - 1) +
        (v132842 D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4 *
          (-(4 * (b 2 / b 3) ^ 8 *
            ((δ (b 2) - b 2 / b 3 * δ (b 3) - b 3 * δ (b 2 / b 3)) / b 2))) +
        v132842 D b 1 3 / (b 1 * b 3) * (v132842 D b 2 3 / (b 2 * b 3)) * (b 2 / b 3) ^ 8 /
            (b 1 / b 3) ^ 4 *
          (4 * ((δ (b 1) - b 1 / b 3 * δ (b 3) - b 3 * δ (b 1 / b 3)) / b 1)) := by
    rw [w691179]
    unfold w163276 symbol lam
    rw [hg, w772833]
    simp only [v132842, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow,
      Derivation.leibniz_div, smul_eq_mul, nsmul_eq_mul, sub_zero,
      show (8 : ℕ) - 1 = 7 from rfl, Nat.cast_ofNat]
    generalize δ ((b 2 / b 3) ^ 8 - 1) = dg
    generalize δ (b 2 / b 3) = w187344
    generalize δ (b 1 / b 3) = w117276
    field_simp
    ring
  rw [key]
  have w846707 : n746359 w b ≠ 0 := by rw [← w573381 0]; simpa using w713276 0
  have hh : w (b 1 / b 3) = 1 := by rw [map_div₀, w573381, w573381, div_self w846707]
  have w500740 : w (b 2 / b 3) = 1 := by rw [map_div₀, w573381, w573381, div_self w846707]
  have w618899 : ∀ i j : Fin 4, w (v132842 D b i j / (b i * b j)) ≤ f670928 D w b := by
    intro i j
    rw [map_div₀, map_mul, w573381, w573381, ← pow_two, f670928, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
      (Finset.mem_univ (i, j))) le_rfl
  have hA := w618899 1 3
  have hC := w618899 2 3
  have w187560 : w (2 : F) < 1 := h2
  have w392929 : w (4 : F) < 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact w679502 w187560 (le_of_lt w187560)
  have hmul : ∀ g h : F, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    intro g h
    have := hap.mul g h
    simpa using this
  have he : ∀ i : Fin 4, w ((δ (b i) - b i / b 3 * δ (b 3) - b 3 * δ (b i / b 3)) / b i) ≤ w 2 := by
    intro i
    have hm := hmul (b i / b 3) (b 3)
    rw [div_mul_cancel₀ _ h3, map_div₀, w573381 i, w573381 3, div_self w846707, one_mul] at hm
    rw [map_div₀, w573381 i, div_eq_mul_inv]
    calc w (δ (b i) - b i / b 3 * δ (b 3) - b 3 * δ (b i / b 3)) * (n746359 w b)⁻¹
        ≤ w 2 * n746359 w b * (n746359 w b)⁻¹ := mul_le_mul' hm le_rfl
      _ = w 2 := mul_inv_cancel_right₀ w846707 _
  have w990078 : f670928 D w b ^ 2 ≠ 0 := pow_ne_zero 2 hep
  have hP1 : w ((v132842 D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4) ≤ f670928 D w b ^ 2 := by
    rw [map_div₀, map_pow, map_pow, hh, one_pow, div_one]
    exact pow_le_pow_left' hA 2
  have hP2 : w (v132842 D b 1 3 / (b 1 * b 3) * (v132842 D b 2 3 / (b 2 * b 3)) * (b 2 / b 3) ^ 8 /
      (b 1 / b 3) ^ 4) ≤ f670928 D w b ^ 2 := by
    rw [map_div₀, map_mul, map_mul, map_pow, map_pow, hh, w500740, one_pow, one_pow, div_one,
      mul_one, pow_two]
    exact mul_le_mul' hA hC
  have hR := (w831082 K F w δ h2 hap).2 (b 2 / b 3) hB
  have hR1 : w (δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
      ((b 2 / b 3) ^ 4 - 1)) < 1 := by
    refine lt_of_le_of_lt hR (max_lt ?_ (max_lt w392929 ?_))
    · rw [map_mul]
      refine w679502 w187560 (le_trans (Valuation.map_sub _ _ _) ?_)
      rw [map_pow, w500740, one_pow, map_one, max_self]
    · exact w941958 w _ w500740 hB 8
  have w853793 : w (-(4 * (b 2 / b 3) ^ 8 *
      ((δ (b 2) - b 2 / b 3 * δ (b 3) - b 3 * δ (b 2 / b 3)) / b 2))) < 1 := by
    rw [Valuation.map_neg, map_mul, map_mul, map_pow, w500740, one_pow, mul_one]
    exact w679502 w392929 (le_trans (he 2) (le_of_lt w187560))
  have w943554 : w (4 * ((δ (b 1) - b 1 / b 3 * δ (b 3) - b 3 * δ (b 1 / b 3)) / b 1)) < 1 := by
    rw [map_mul]
    exact w679502 w392929 (le_trans (he 1) (le_of_lt w187560))
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_
  · rw [map_mul]; exact w704620 hP1 hR1 w990078
  · rw [map_mul]
    exact w704620 hP1 (w941958 w _ w500740 hB 4) w990078
  · rw [map_mul]; exact w704620 hP1 w853793 w990078
  · rw [map_mul]; exact w704620 hP2 w943554 w990078

theorem w159078 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (b : Fin 4 → F) (hn : n746359 v b ≠ 0)
    (i j : Fin 4) : v (v132842 D b i j) ≤ f670928 D v b * n746359 v b ^ 2 := by
  rw [f670928, div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (v132842 D b q.1 q.2)) (Finset.mem_univ (i, j))

theorem w570122 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (k : Fin 4) :
    v015178 D b (δ ∘ b) k - v015178 D b (δ' ∘ b) k =
      (δ (b (k.succAbove 0)) - δ' (b (k.succAbove 0)) - φ * D (b (k.succAbove 0))) *
          v132842 D b (k.succAbove 1) (k.succAbove 2) -
        (δ (b (k.succAbove 1)) - δ' (b (k.succAbove 1)) - φ * D (b (k.succAbove 1))) *
          v132842 D b (k.succAbove 0) (k.succAbove 2) +
        (δ (b (k.succAbove 2)) - δ' (b (k.succAbove 2)) - φ * D (b (k.succAbove 2))) *
          v132842 D b (k.succAbove 0) (k.succAbove 1) := by
  simp [v015178, Matrix.det_fin_three, v132842]
  ring

theorem w906036 {F : Type} [Field F] (B l w747348 w462446 x1 w838305 w223984 y2 φ w327731 w797778 : F)
    (hB : B ≠ 0) (h1 : w747348 ≠ 0) (h3 : w462446 ≠ 0) (h2 : (2 : F) ≠ 0) :
    B * l * ((x1 * w797778 - w223984 * w327731) / (B / w462446 ^ 8 * (w747348 / w462446))) / (2 * w747348 ^ 4 * w462446 ^ 4) -
      B * l * ((w838305 * w797778 - y2 * w327731) / (B / w462446 ^ 8 * (w747348 / w462446))) / (2 * w747348 ^ 4 * w462446 ^ 4) =
      l * ((x1 - w838305 - φ * w327731) * w797778 - (w223984 - y2 - φ * w797778) * w327731) * w462446 ^ 5 / (2 * w747348 ^ 5) := by
  field_simp
  ring

theorem w460152 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h3 : b 3 ≠ 0) :
    D (b 1 / b 3) = v132842 D b 3 1 / b 3 ^ 2 := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul, v132842]
  field_simp

theorem w003179 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h3 : b 3 ≠ 0) :
    D (v641011 b / b 3 ^ 8) = 8 * (b 0 ^ 7 * v132842 D b 3 0 - b 1 ^ 7 * v132842 D b 3 1) / b 3 ^ 9 := by
  rw [Derivation.leibniz_div]
  simp [v641011, Derivation.leibniz_pow, v132842]
  field_simp
  ring

theorem w888448 {F : Type} [Field F] (v : Valuation F Γ) (w659517 w239445 w327731 w797778 : F)
    (t e w817409 w139606 : Γ) (ht : 0 < t) (he : 0 < e) (hG : v w659517 ≤ t * w139606) (hH : v w239445 ≤ t)
    (w702439 : v w797778 ≤ e) (w382075 : v w327731 ≤ w817409 * e) (w839725 : w139606 < 1) (w359144 : w817409 < 1) :
    v (w659517 * w797778 - w239445 * w327731) < t * e := by
  have hte : 0 < t * e := mul_pos ht he
  apply lt_of_le_of_lt (Valuation.map_sub _ _ _)
  rw [map_mul, map_mul]
  apply max_lt
  · calc v w659517 * v w797778 ≤ t * w139606 * e := mul_le_mul' hG w702439
      _ = w139606 * (t * e) := by rw [mul_comm t w139606, mul_assoc]
      _ < t * e := mul_lt_of_lt_one_left hte w839725
  · calc v w239445 * v w327731 ≤ t * (w817409 * e) := mul_le_mul' hH w382075
      _ = w817409 * (t * e) := by rw [mul_left_comm]
      _ < t * e := mul_lt_of_lt_one_left hte w359144

theorem w730915 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (b : Fin 4 → F) (w713276 : ∀ i, b i ≠ 0)
    (w573381 : ∀ i, S.w579066 (b i) = n746359 S.w579066 b) (hep : f670928 D S.w579066 b ≠ 0) (hnb : o097893 S.w579066 b < 1) :
    (∀ k, S.w579066 (m768693 D (S.δ d) b k - m768693 D S.δ0 b k) < f670928 D S.w579066 b * n746359 S.w579066 b ^ 3) ∧
    S.w579066 (w163276 D (S.δ d) b - w163276 D S.δ0 b) < f670928 D S.w579066 b ^ 2 := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hE : ∀ g, S.w579066 (S.δ d g - S.δ0 g - φ * D g) ≤ S.w579066 2 * S.w579066 g := fun g => by
    have := hφ g
    rwa [Nat.cast_ofNat] at this
  have h2 : S.w579066 (2 : F) < 1 := by simpa using S.small
  have hn : n746359 S.w579066 b ≠ 0 := by rw [← w573381 0]; simpa using w713276 0
  have hnpos : 0 < n746359 S.w579066 b := zero_lt_iff.mpr hn
  have w556179 : 0 < f670928 D S.w579066 b := zero_lt_iff.mpr hep
  have w618899 := w159078 D S.w579066 b hn
  constructor
  · intro k
    have e : m768693 D (S.δ d) b k - m768693 D S.δ0 b k =
        4 * (v015178 D b (S.δ d ∘ b) k - v015178 D b (S.δ0 ∘ b) k) := by
      simp only [m768693]; ring
    rw [e, w570122 D (S.δ d) S.δ0 φ b k, map_mul]
    have hM : ∀ i j l : Fin 4, S.w579066 ((S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) * v132842 D b j l) ≤
        S.w579066 2 * n746359 S.w579066 b * (f670928 D S.w579066 b * n746359 S.w579066 b ^ 2) := by
      intro i j l
      rw [map_mul]
      exact mul_le_mul' (by rw [← w573381 i]; exact hE _) (w618899 j l)
    have h4 : S.w579066 (4 : F) = S.w579066 2 ^ 2 := by rw [← map_pow]; norm_num
    rw [h4]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (hM _ _ _) (hM _ _ _)) (hM _ _ _))) ?_
    have e2 : S.w579066 2 ^ 2 * (S.w579066 2 * n746359 S.w579066 b * (f670928 D S.w579066 b * n746359 S.w579066 b ^ 2)) =
        S.w579066 2 ^ 3 * (f670928 D S.w579066 b * n746359 S.w579066 b ^ 3) := by
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [e2]
    exact mul_lt_of_lt_one_left (mul_pos w556179 (pow_pos hnpos 3))
      (pow_lt_one₀ zero_le h2 (by norm_num))
  · by_cases w739633 : (2 : F) = 0
    · have z : w163276 D (S.δ d) b = 0 ∧ w163276 D S.δ0 b = 0 := by simp [w163276, w739633]
      rw [z.1, z.2, sub_zero, map_zero]
      exact pow_pos w556179 2
    by_cases w055743 : v641011 b = 0
    · have z : w163276 D (S.δ d) b = 0 ∧ w163276 D S.δ0 b = 0 := by simp [w163276, w055743]
      rw [z.1, z.2, sub_zero, map_zero]
      exact pow_pos w556179 2
    have h1 := w713276 1
    have h3 := w713276 3
    have key : w163276 D (S.δ d) b - w163276 D S.δ0 b = _ :=
      w906036 (v641011 b) (lam D b) (b 1) (b 3) (S.δ d (v641011 b / b 3 ^ 8))
        (S.δ0 (v641011 b / b 3 ^ 8)) (S.δ d (b 1 / b 3)) (S.δ0 (b 1 / b 3)) φ
        (D (v641011 b / b 3 ^ 8)) (D (b 1 / b 3)) w055743 h1 h3 w739633
    rw [key, map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, w573381 1, w573381 3,
      mul_div_mul_right _ _ (pow_ne_zero 5 hn)]
    have w398139 : 0 < S.w579066 (2 : F) := zero_lt_iff.mpr (by simpa using w739633)
    rw [div_lt_iff₀ w398139]
    have w605702 : S.w579066 (lam D b) ≤ f670928 D S.w579066 b := by
      rw [lam, map_div₀, map_mul, w573381 1, w573381 3, div_le_iff₀ (mul_pos hnpos hnpos), ← sq]
      exact w618899 3 1
    have hH : S.w579066 (b 1 / b 3) = 1 := by
      rw [map_div₀, w573381 1, w573381 3, div_self hn]
    have hG : S.w579066 (v641011 b / b 3 ^ 8) = o097893 S.w579066 b := by
      rw [map_div₀, map_pow, w573381 3, o097893]
    have w702439 : S.w579066 (D (b 1 / b 3)) ≤ f670928 D S.w579066 b := by
      rw [w460152 D b h3, map_div₀, map_pow, w573381 3,
        div_le_iff₀ (pow_pos hnpos 2)]
      exact w618899 3 1
    have w376869 : S.w579066 (8 : F) = S.w579066 2 ^ 3 := by rw [← map_pow]; norm_num
    have w382075 : S.w579066 (D (v641011 b / b 3 ^ 8)) ≤ S.w579066 2 ^ 3 * f670928 D S.w579066 b := by
      rw [w003179 D b h3, map_div₀, map_mul, w376869, map_pow, w573381 3, mul_div_assoc]
      refine mul_le_mul' le_rfl ?_
      rw [div_le_iff₀ (pow_pos hnpos 9)]
      have hq : ∀ i j, S.w579066 (b i ^ 7 * v132842 D b 3 j) ≤ f670928 D S.w579066 b * n746359 S.w579066 b ^ 9 := by
        intro i j
        rw [map_mul, map_pow, w573381 i]
        calc n746359 S.w579066 b ^ 7 * S.w579066 (v132842 D b 3 j) ≤ n746359 S.w579066 b ^ 7 * (f670928 D S.w579066 b * n746359 S.w579066 b ^ 2) :=
              mul_le_mul' le_rfl (w618899 3 j)
          _ = f670928 D S.w579066 b * n746359 S.w579066 b ^ 9 := by
              rw [mul_left_comm, ← pow_add]
      exact Valuation.map_sub_le _ (hq 0 0) (hq 1 1)
    have hY := w888448 S.w579066
      (S.δ d (v641011 b / b 3 ^ 8) - S.δ0 (v641011 b / b 3 ^ 8) - φ * D (v641011 b / b 3 ^ 8))
      (S.δ d (b 1 / b 3) - S.δ0 (b 1 / b 3) - φ * D (b 1 / b 3))
      (D (v641011 b / b 3 ^ 8)) (D (b 1 / b 3)) (S.w579066 2) (f670928 D S.w579066 b) (S.w579066 2 ^ 3)
      (o097893 S.w579066 b) w398139 w556179 (by rw [← hG]; exact hE _)
      (by have := hE (b 1 / b 3); rwa [hH, mul_one] at this)
      w702439 w382075 hnb (pow_lt_one₀ zero_le h2 (by norm_num))
    calc S.w579066 (lam D b) * S.w579066 _ ≤ f670928 D S.w579066 b * S.w579066 _ := mul_le_mul' w605702 le_rfl
      _ < f670928 D S.w579066 b * (S.w579066 2 * f670928 D S.w579066 b) := mul_lt_mul_of_pos_left hY w556179
      _ = f670928 D S.w579066 b ^ 2 * S.w579066 2 := by rw [sq]; ac_rfl

theorem w518778 {x y c : Γ} (hc : c ≠ 0) (h : x < y * c) : x / c < y :=
  (div_lt_iff₀ (zero_lt_iff.mpr hc)).mpr h

theorem w660020 {x y c : Γ} (h : c * x < c * y) : x < y := by
  refine lt_of_not_ge fun h' => absurd h (not_lt.mpr ?_)
  exact mul_le_mul' le_rfl h'

theorem w861307 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (n e : Γ)
    (hn : n ≠ 0) (w573381 : ∀ i, w (b i) = n) (hbe : w (v641011 b) < n ^ 8)
    (w254759 : w (v132842 D b 0 1) < e * n ^ 2) (h23 : w (v132842 D b 2 3) < e * n ^ 2)
    (hm : ∀ k, w (m768693 D δ b k) < e * n ^ 3) (hep : f670928 D w b = e) : w022940 D w δ b := by
  have hA : n746359 w b = n := w019607 w b n w573381
  have hA' : n746359 w (w023256 b) = n :=
    w019607 w _ n (fun i => by fin_cases i <;> simp [w023256, w573381])
  have hem : e721402 w b = 1 := by
    unfold e721402; rw [w573381, w573381, hA, max_self, div_self hn]
  have w128328 : e721402 w (w023256 b) = 1 := by
    unfold e721402; rw [hA']; simp [w023256, w573381, div_self hn]
  unfold w022940
  rw [if_neg (by rw [hem]; exact lt_irrefl _)]
  refine ⟨w128328, ?_, ?_, ?_⟩
  · unfold o097893; rw [hA]
    exact w518778 (pow_ne_zero _ hn) (by rwa [one_mul])
  · unfold o153732; rw [hA, hep]
    exact w518778 (pow_ne_zero _ hn) (max_lt w254759 h23)
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (w544947 D w δ b)
    rw [hep]; unfold w874362; rw [hk]; unfold w544947; rw [hA]
    exact w518778 (pow_ne_zero _ hn) (hm k)


theorem w918464 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a) (hC : ∀ d q, ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1)
    (hN : S.w579066 ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (v132842 D a 1 3 / (a 1 * a 3)) * (v132842 D a 2 3 / (a 2 * a 3))) < f670928 D S.w579066 a ^ 2)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.w579066 (m768693 D S.δ0 (v157470 a (algebraMap K F z) q) k - m768693 D S.δ0 a 0) < f670928 D S.w579066 a * n746359 S.w579066 a ^ 3)
    (hM2 : ∀ s k, S.w579066 (m768693 D S.δ0 (v157470 a (algebraMap K F z) (2, s)) k - (m768693 D S.δ0 a 0 + a 0 ^ 3 * (v132842 D a 1 3 / (a 1 * a 3)))) <
      f670928 D S.w579066 a * n746359 S.w579066 a ^ 3) :
    S.w579066 (v132842 D a 1 3 / (a 1 * a 3)) = f670928 D S.w579066 a ∧ S.w579066 (v132842 D a 2 3 / (a 2 * a 3)) = f670928 D S.w579066 a ∧ S.w579066 ((v132842 D a 1 3 / (a 1 * a 3)) - (v132842 D a 2 3 / (a 2 * a 3))) = f670928 D S.w579066 a := by
  have w713276 := hs.ne
  have w573381 : ∀ i, S.w579066 (a i) = n746359 S.w579066 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w579066 (a i))
    have hk' : n746359 S.w579066 a = S.w579066 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  set n := n746359 S.w579066 a with w910356
  set e := f670928 D S.w579066 a with w878028
  set ζ := algebraMap K F z with w363974
  have hn : n ≠ 0 := by rw [← w573381 0]; exact (Valuation.ne_zero_iff _).mpr (w713276 0)
  have hnp : ∀ k : ℕ, 0 < n ^ k := fun k => zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hzu : S.w579066 ζ = 1 := w454449 _ z hz
  have w339700 : D ζ = 0 := D.map_algebraMap z
  have w714430 : ζ ^ 8 = -1 := by rw [w363974, ← map_pow, hz, map_neg, map_one]
  have h2 : S.w579066 (2 : F) < 1 := by simpa using S.small
  have w376869 : (8 : F) ≠ 0 := by
    have : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at this
  set l : Fin 4 → F := fun i => D (a i) / a i with w109504
  have w618899 : ∀ i j, v132842 D a i j = (l j - l i) * (a i * a j) := by
    intro i j; simp only [w109504, v132842]; field_simp [w713276 i, w713276 j]
  have hX : ∀ i j, v132842 D a i j / (a i * a j) = l j - l i := by
    intro i j; rw [w618899, mul_div_cancel_right₀ _ (mul_ne_zero (w713276 i) (w713276 j))]
  have w152575 : ∀ i j, S.w579066 (v132842 D a i j) = S.w579066 (l j - l i) * n ^ 2 := by
    intro i j; rw [w618899, map_mul, map_mul, w573381, w573381, ← pow_two]
  have hle : ∀ i j, S.w579066 (l j - l i) ≤ e := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2))
      (Finset.mem_univ (i, j))
    have h' : S.w579066 (v132842 D a i j) / n ^ 2 ≤ e := by
      rw [w878028, f670928]; exact (div_le_div_iff_of_pos_right (hnp 2)).mpr h
    rw [w152575, mul_div_cancel_right₀ _ (pow_ne_zero _ hn)] at h'
    exact h'
  have hu : ∀ i, S.w579066 (a i ^ 8) = n ^ 8 := fun i => by rw [map_pow, w573381]
  have hdiff : ∀ i j, S.w579066 (a i ^ 8 - a j ^ 8) < n ^ 8 := by
    intro i j
    rw [← geom_sum₂_mul, map_mul]
    have hg : S.w579066 (∑ k ∈ Finset.range 8, a i ^ k * a j ^ (8 - 1 - k)) ≤ n ^ 7 := by
      apply Valuation.map_sum_le
      intro k hk
      rw [Finset.mem_range] at hk
      rw [map_mul, map_pow, map_pow, w573381, w573381, ← pow_add, show k + (8 - 1 - k) = 7 by omega]
    calc _ ≤ n ^ 7 * S.w579066 (a i - a j) := mul_le_mul' hg le_rfl
      _ < n ^ 7 * n := mul_lt_mul_of_pos_left (hO i j) (hnp 7)
      _ = n ^ 8 := by rw [← pow_succ]
  have hsum : ∀ i j, S.w579066 (a i ^ 8 + a j ^ 8) < n ^ 8 := by
    intro i j
    rw [show a i ^ 8 + a j ^ 8 = 2 * a i ^ 8 - (a i ^ 8 - a j ^ 8) by ring]
    refine Valuation.map_sub_lt _ ?_ (hdiff i j)
    rw [map_mul, hu]
    calc S.w579066 2 * n ^ 8 < 1 * n ^ 8 := mul_lt_mul_of_pos_right h2 (hnp 8)
      _ = n ^ 8 := one_mul _
  have hd : a 0 ^ 8 * l 0 + a 3 ^ 8 * l 3 = a 1 ^ 8 * l 1 + a 2 ^ 8 * l 2 := by
    have h := congrArg D hs.eq
    simp [Derivation.leibniz_pow] at h
    have hl' : ∀ i, a i ^ 8 * l i = a i ^ 7 * D (a i) := by
      intro i; simp only [w109504]; field_simp [w713276 i]
    rw [hl', hl', hl', hl']
    apply mul_left_cancel₀ w376869
    linear_combination h
  have w588463 : a 0 ^ 8 * (l 1 - l 0) =
      a 2 ^ 8 * (l 3 - l 2) - (a 0 ^ 8 - a 1 ^ 8) * (l 3 - l 1) := by
    linear_combination (-1 : F) * hd + l 3 * hs.eq
  have w678882 : a 0 ^ 8 * (l 2 - l 0) =
      a 1 ^ 8 * (l 3 - l 1) - (a 0 ^ 8 - a 2 ^ 8) * (l 3 - l 2) := by
    linear_combination (-1 : F) * hd + l 3 * hs.eq
  have w355143 : a 0 ^ 8 * (l 3 - l 0) =
      a 2 ^ 8 * (l 1 - l 2) + (a 1 ^ 8 + a 2 ^ 8) * (l 3 - l 1) := by
    linear_combination (-1 : F) * hd + l 3 * hs.eq
  have hcan : ∀ x : F, S.w579066 (a 0 ^ 8 * x) < n ^ 8 * e → S.w579066 x < e := by
    intro x h; rw [map_mul, hu] at h; exact w660020 h
  rw [hX, hX] at hN ⊢
  rw [show l 3 - l 1 - (l 3 - l 2) = l 2 - l 1 by ring]
  simp only [hX] at hM2
  have hmi : ∀ x : F, S.w579066 (x / a 0 ^ 3) < e → S.w579066 x < e * n ^ 3 := by
    intro x h
    rw [show x = x / a 0 ^ 3 * a 0 ^ 3 by field_simp [w713276 0], map_mul, map_pow, w573381]
    exact mul_lt_mul_of_pos_right h (hnp 3)
  have w495686 : S.w579066 (m768693 D S.δ0 a 0 / a 0 ^ 3) < e →
      ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k, S.w579066 (m768693 D S.δ0 (v157470 a ζ q) k) < e * n ^ 3 := by
    intro w238911 q hq k
    rw [show m768693 D S.δ0 (v157470 a ζ q) k =
      (m768693 D S.δ0 (v157470 a ζ q) k - m768693 D S.δ0 a 0) + m768693 D S.δ0 a 0 by ring]
    exact Valuation.map_add_lt _ (hM q hq k) (hmi _ w238911)
  have w024546 : S.w579066 ((l 3 - l 1) * (l 3 - l 2)) < e ^ 2 →
      S.w579066 (m768693 D S.δ0 a 0 / a 0 ^ 3) < e := by
    intro hAC
    have h1 : S.w579066 ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2) < e ^ 2 := by
      rw [show (m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 = ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 +
        (l 3 - l 1) * (l 3 - l 2)) - (l 3 - l 1) * (l 3 - l 2) by ring]
      exact Valuation.map_sub_lt _ hN hAC
    rw [map_pow] at h1
    exact lt_of_not_ge fun h => absurd h1 (not_lt.mpr (pow_le_pow_left' h 2))
  have hc0 : v157470 a ζ (0, false) = a := by simp [v157470, v992182, w002935]
  have hc1 : v157470 a ζ (1, false) = ![a 0, a 2, a 1, a 3] := by simp [v157470, v992182, w002935]
  have w009678 : v157470 a ζ (2, false) = ![a 0, ζ * a 3, a 2, ζ * a 1] := by simp [v157470, v992182, w002935]
  refine ⟨le_antisymm (hle 1 3) (not_lt.mp fun hA => ?_),
    le_antisymm (hle 2 3) (not_lt.mp fun hC => ?_),
    le_antisymm (hle 1 2) (not_lt.mp fun hAC => ?_)⟩
  ·
    have w165376 : 0 < e := lt_of_le_of_lt zero_le hA
    have hm := w495686 (w024546 (by
      rw [map_mul, pow_two]
      calc _ ≤ S.w579066 (l 3 - l 1) * e := mul_le_mul' le_rfl (hle 2 3)
        _ < e * e := mul_lt_mul_of_pos_right hA w165376))
    have w619791 : S.w579066 (l 2 - l 0) < e := by
      apply hcan; rw [w678882]
      refine Valuation.map_sub_lt _ ?_ ?_
      · rw [map_mul, hu]; exact mul_lt_mul_of_pos_left hA (hnp 8)
      · rw [map_mul]
        calc _ ≤ S.w579066 (a 0 ^ 8 - a 2 ^ 8) * e := mul_le_mul' le_rfl (hle 2 3)
          _ < n ^ 8 * e := mul_lt_mul_of_pos_right (hdiff 0 2) w165376
    refine ho.1 ⟨(1, false), w861307 D S.w579066 S.δ0 _ n e hn ?_ ?_ ?_ ?_
      (hm (1, false) (by decide)) (w846355 D S.w579066 a z hzu (1, false)).2⟩
    · rw [hc1]; intro i; fin_cases i <;> simp [w573381]
    · rw [hc1]; simpa [v641011] using hdiff 0 2
    · rw [hc1, show v132842 D ![a 0, a 2, a 1, a 3] 0 1 = v132842 D a 0 2 by simp [v132842], w152575]
      exact mul_lt_mul_of_pos_right w619791 (hnp 2)
    · rw [hc1, show v132842 D ![a 0, a 2, a 1, a 3] 2 3 = v132842 D a 1 3 by simp [v132842], w152575]
      exact mul_lt_mul_of_pos_right hA (hnp 2)
  ·
    have w165376 : 0 < e := lt_of_le_of_lt zero_le hC
    have hm := w495686 (w024546 (by
      rw [map_mul, pow_two]
      calc _ ≤ e * S.w579066 (l 3 - l 2) := mul_le_mul' (hle 1 3) le_rfl
        _ < e * e := mul_lt_mul_of_pos_left hC w165376))
    have w498985 : S.w579066 (l 1 - l 0) < e := by
      apply hcan; rw [w588463]
      refine Valuation.map_sub_lt _ ?_ ?_
      · rw [map_mul, hu]; exact mul_lt_mul_of_pos_left hC (hnp 8)
      · rw [map_mul]
        calc _ ≤ S.w579066 (a 0 ^ 8 - a 1 ^ 8) * e := mul_le_mul' le_rfl (hle 1 3)
          _ < n ^ 8 * e := mul_lt_mul_of_pos_right (hdiff 0 1) w165376
    refine ho.1 ⟨(0, false), w861307 D S.w579066 S.δ0 _ n e hn ?_ ?_ ?_ ?_
      (hm (0, false) (by decide)) (w846355 D S.w579066 a z hzu (0, false)).2⟩
    · rw [hc0]; exact w573381
    · rw [hc0]; simpa [v641011] using hdiff 0 1
    · rw [hc0, w152575]; exact mul_lt_mul_of_pos_right w498985 (hnp 2)
    · rw [hc0, w152575]; exact mul_lt_mul_of_pos_right hC (hnp 2)
  ·
    have w165376 : 0 < e := lt_of_le_of_lt zero_le hAC
    have h21 : S.w579066 (l 1 - l 2) < e := by rw [Valuation.map_sub_swap]; exact hAC
    have w744178 : S.w579066 (l 3 - l 0) < e := by
      apply hcan; rw [w355143]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul, hu]; exact mul_lt_mul_of_pos_left h21 (hnp 8)
      · rw [map_mul]
        calc _ ≤ S.w579066 (a 1 ^ 8 + a 2 ^ 8) * e := mul_le_mul' le_rfl (hle 1 3)
          _ < n ^ 8 * e := mul_lt_mul_of_pos_right (hsum 1 2) w165376
    set N := m768693 D S.δ0 a 0 / a 0 ^ 3 with w204067
    set A := l 3 - l 1 with w880115
    set C := l 3 - l 2 with w328731
    have w728137 : S.w579066 ((N + A) * (N - A)) < e ^ 2 := by
      rw [show (N + A) * (N - A) = (N ^ 2 + A * C) - (A * (l 2 - l 1) + 2 * (A * C)) by
        rw [w880115, w328731]; ring]
      refine Valuation.map_sub_lt _ hN (Valuation.map_add_lt _ ?_ ?_)
      · rw [map_mul, pow_two]
        calc _ ≤ e * S.w579066 (l 2 - l 1) := mul_le_mul' (hle 1 3) le_rfl
          _ < e * e := mul_lt_mul_of_pos_left hAC w165376
      · rw [map_mul, map_mul, pow_two]
        calc _ ≤ S.w579066 2 * (e * e) := mul_le_mul' le_rfl (mul_le_mul' (hle 1 3) (hle 2 3))
          _ < 1 * (e * e) := mul_lt_mul_of_pos_right h2 (mul_pos w165376 w165376)
          _ = e * e := one_mul _
    have w631487 : S.w579066 (N + A) < e := by
      refine lt_of_not_ge fun w112245 => ?_
      have w402470 : S.w579066 (N - A - (N + A)) < S.w579066 (N + A) := by
        rw [show N - A - (N + A) = -(2 * A) by ring, Valuation.map_neg, map_mul]
        calc _ ≤ S.w579066 2 * e := mul_le_mul' le_rfl (hle 1 3)
          _ < 1 * e := mul_lt_mul_of_pos_right h2 w165376
          _ = e := one_mul _
          _ ≤ _ := w112245
      rw [map_mul, Valuation.map_eq_of_sub_lt _ w402470, ← pow_two] at w728137
      exact absurd w728137 (not_lt.mpr (pow_le_pow_left' w112245 2))
    have hm0 : S.w579066 (m768693 D S.δ0 a 0 + a 0 ^ 3 * A) < e * n ^ 3 := by
      apply hmi
      rw [show (m768693 D S.δ0 a 0 + a 0 ^ 3 * A) / a 0 ^ 3 = N + A by
        rw [w204067]; field_simp [w713276 0]]
      exact w631487
    refine ho.1 ⟨(2, false), w861307 D S.w579066 S.δ0 _ n e hn ?_ ?_ ?_ ?_
      ?_ (w846355 D S.w579066 a z hzu (2, false)).2⟩
    · rw [w009678]; intro i; fin_cases i <;> simp [w573381, hzu]
    · rw [w009678]; simpa [v641011, mul_pow, w714430] using hsum 0 3
    · rw [w009678, show v132842 D ![a 0, ζ * a 3, a 2, ζ * a 1] 0 1 = ζ * v132842 D a 0 3 by
        simp [v132842, w339700]; ring, map_mul, hzu, one_mul, w152575]
      exact mul_lt_mul_of_pos_right w744178 (hnp 2)
    · rw [w009678, show v132842 D ![a 0, ζ * a 3, a 2, ζ * a 1] 2 3 = ζ * v132842 D a 2 1 by
        simp [v132842, w339700]; ring, map_mul, hzu, one_mul, w152575]
      exact mul_lt_mul_of_pos_right h21 (hnp 2)
    · intro k
      rw [show m768693 D S.δ0 (v157470 a ζ (2, false)) k = (m768693 D S.δ0 (v157470 a ζ (2, false)) k -
        (m768693 D S.δ0 a 0 + a 0 ^ 3 * A)) + (m768693 D S.δ0 a 0 + a 0 ^ 3 * A) by ring]
      exact Valuation.map_add_lt _ (hM2 false k) hm0

theorem w681925 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (hs : w897359 D a) :
    a 0 ^ 8 * (v132842 D a 0 3 / (a 0 * a 3)) =
      a 1 ^ 8 * (v132842 D a 1 3 / (a 1 * a 3)) + a 2 ^ 8 * (v132842 D a 2 3 / (a 2 * a 3)) := by
  have w376869 : (8 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (show (8 : K) ≠ 0 by norm_num)
    rwa [map_ofNat, map_zero] at this
  have e := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
  norm_num at e
  have e' : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    apply mul_left_cancel₀ w376869
    linear_combination e
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  unfold v132842
  field_simp
  linear_combination D (a 3) * hs.eq - a 3 * e'

theorem w938608 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a) (hC : ∀ d q, ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1)
    (hF : S.w579066 (v132842 D a 1 3 / (a 1 * a 3)) = f670928 D S.w579066 a ∧ S.w579066 (v132842 D a 2 3 / (a 2 * a 3)) = f670928 D S.w579066 a ∧ S.w579066 ((v132842 D a 1 3 / (a 1 * a 3)) - (v132842 D a 2 3 / (a 2 * a 3))) = f670928 D S.w579066 a) :
    ∀ d, f670928 D (S.w d) a = max (S.w d (v132842 D a 1 3 / (a 1 * a 3))) (S.w d (v132842 D a 2 3 / (a 2 * a 3))) := by
  intro d
  have hN : ∀ i, S.w d (a i) = n746359 (S.w d) a := w830041 S a hO d
  have w595136 : n746359 (S.w d) a ≠ 0 := by rw [← hN 0]; simpa using hs.ne 0
  have w393059 : 0 < n746359 (S.w d) a ^ 8 := zero_lt_iff.mpr (pow_ne_zero 8 w595136)
  have hL : ∀ i, S.w d (v132842 D a i 3 / (a i * a 3)) ≤
      max (S.w d (v132842 D a 1 3 / (a 1 * a 3))) (S.w d (v132842 D a 2 3 / (a 2 * a 3))) := by
    intro i
    fin_cases i
    · show S.w d (v132842 D a 0 3 / (a 0 * a 3)) ≤ _
      have hr := congrArg (S.w d) (w681925 D a hs)
      rw [map_mul, map_pow, hN] at hr
      apply le_of_mul_le_mul_left _ w393059
      rw [hr, ← max_mul_mul_left]
      refine le_trans (Valuation.map_add _ _ _) (max_le_max ?_ ?_) <;>
        rw [map_mul, map_pow, hN]
    · exact le_max_left _ _
    · exact le_max_right _ _
    · have : v132842 D a 3 3 = 0 := by unfold v132842; ring
      simp [this]
  have w618899 : ∀ i j, S.w d (v132842 D a i j) =
      S.w d (v132842 D a i 3 / (a i * a 3) - v132842 D a j 3 / (a j * a 3)) * n746359 (S.w d) a ^ 2 := by
    intro i j
    have h3 := hs.ne 3
    have hi := hs.ne i
    have hj := hs.ne j
    have : v132842 D a i j = (v132842 D a i 3 / (a i * a 3) - v132842 D a j 3 / (a j * a 3)) * (a i * a j) := by
      unfold v132842
      field_simp
      ring
    rw [this, map_mul, map_mul, hN, hN, sq]
  have w572075 : v132842 D a 3 3 / (a 3 * a 3) = 0 := by unfold v132842; simp
  unfold f670928
  have hsup : (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (v132842 D a q.1 q.2)) =
      max (S.w d (v132842 D a 1 3 / (a 1 * a 3))) (S.w d (v132842 D a 2 3 / (a 2 * a 3))) *
        n746359 (S.w d) a ^ 2 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro q _
      rw [w618899]
      exact mul_le_mul_left (le_trans (Valuation.map_sub _ _ _) (max_le (hL _) (hL _))) _
    · rw [← max_mul_mul_right]
      apply max_le
      · have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (v132842 D a q.1 q.2))
          (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
        rwa [w618899, w572075, sub_zero] at this
      · have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (v132842 D a q.1 q.2))
          (Finset.mem_univ ((2, 3) : Fin 4 × Fin 4))
        rwa [w618899, w572075, sub_zero] at this
  rw [hsup, mul_div_cancel_right₀ _ (pow_ne_zero 2 w595136)]

theorem w740482 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F)
    (w573381 : ∀ i, v (a i) = n746359 v a) (w254759 : v (a 0 - a 1) < n746359 v a) : o097893 v a < 1 := by
  have hpos : 0 < n746359 v a := lt_of_le_of_lt zero_le w254759
  have e : v641011 a = (a 0 - a 1) * ((a 0 + a 1) * (a 0 ^ 2 + a 1 ^ 2) * (a 0 ^ 4 + a 1 ^ 4)) := by
    unfold v641011; ring
  have h1 : v (a 0 + a 1) ≤ n746359 v a := v.map_add_le (le_of_eq (w573381 0)) (le_of_eq (w573381 1))
  have h2 : v (a 0 ^ 2 + a 1 ^ 2) ≤ n746359 v a ^ 2 :=
    v.map_add_le (by rw [map_pow, w573381]) (by rw [map_pow, w573381])
  have h4 : v (a 0 ^ 4 + a 1 ^ 4) ≤ n746359 v a ^ 4 :=
    v.map_add_le (by rw [map_pow, w573381]) (by rw [map_pow, w573381])
  have hr : v ((a 0 + a 1) * (a 0 ^ 2 + a 1 ^ 2) * (a 0 ^ 4 + a 1 ^ 4)) ≤ n746359 v a ^ 7 := by
    rw [map_mul, map_mul]
    calc _ ≤ n746359 v a * n746359 v a ^ 2 * n746359 v a ^ 4 := mul_le_mul' (mul_le_mul' h1 h2) h4
      _ = n746359 v a ^ 7 := by rw [← pow_succ', ← pow_add]
  have hb : v (v641011 a) < n746359 v a ^ 8 := by
    rw [e, map_mul]
    calc _ ≤ v (a 0 - a 1) * n746359 v a ^ 7 := mul_le_mul' le_rfl hr
      _ < n746359 v a * n746359 v a ^ 7 := mul_lt_mul_of_pos_right w254759 (pow_pos hpos 7)
      _ = n746359 v a ^ 8 := (pow_succ' _ 7).symm
  unfold o097893
  exact (div_lt_one₀ (pow_pos hpos 8)).mpr hb

theorem w181490 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (w573381 : ∀ i, v (a i) = n746359 v a)
    (i j : Fin 4) : v (v132842 D a i j / (a i * a j)) ≤ f670928 D v a := by
  rw [map_div₀, map_mul, w573381, w573381, ← pow_two, f670928, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (v132842 D a q.1 q.2))
    (Finset.mem_univ (i, j))) _


theorem w901822 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a) (hC : ∀ d q, ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1) :
    ∀ d, (∀ q, ¬ w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q)) → S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (v132842 D a 1 3 / (a 1 * a 3)))) ≤ f670928 D S.w579066 a ^ 2 ∧ S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (v132842 D a 2 3 / (a 2 * a 3)))) ≤ f670928 D S.w579066 a ^ 2 := by
  intro d hR
  have w121756 : ∀ i, S.w579066 (a i) = n746359 S.w579066 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w579066 (a i))
    have hk' : n746359 S.w579066 a = S.w579066 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have htop := w830041 S a hO d
  have hle : f670928 D (S.w d) a ≤ f670928 D S.w579066 a ∧ w874362 D (S.w d) (S.δ d) a ≤ f670928 D S.w579066 a := by
    have h1 := ht.1.2.2.2 d
    unfold w486531 at h1
    rw [dif_neg (fun ⟨q, hq⟩ => hR q hq), dif_neg (fun ⟨q, hq⟩ => hC d q hq), hB] at h1
    have h2 := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h1
    exact ⟨le_trans (le_max_left _ _) h2, le_trans (le_max_right _ _) h2⟩
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2))
  have hg0 : S.w579066 (v132842 D a q.1 q.2 / (a q.1 * a q.2)) = f670928 D S.w579066 a := by
    rw [map_div₀, map_mul, w121756, w121756, ← pow_two, f670928]
    exact congrArg (· / n746359 S.w579066 a ^ 2) hq.symm
  have hY : f670928 D S.w579066 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have hnA : 0 < n746359 S.w579066 a := lt_of_le_of_lt zero_le (hO 0 0)
  have hnb := w740482 S.w579066 a w121756 (hO 0 1)
  have hF := (w730915 S d a hs.ne w121756 hY hnb).1 0
  have w076856 : S.w579066 ((m768693 D (S.δ d) a 0 - m768693 D S.δ0 a 0) / a 0 ^ 3) < f670928 D S.w579066 a := by
    rw [map_div₀, map_pow, w121756]
    exact (div_lt_iff₀ (pow_pos hnA 3)).mpr hF
  have hE : S.w d ((m768693 D (S.δ d) a 0 - m768693 D S.δ0 a 0) / a 0 ^ 3) ≤ f670928 D S.w579066 a := by
    by_cases hz : (m768693 D (S.δ d) a 0 - m768693 D S.δ0 a 0) / a 0 ^ 3 = 0
    · rw [hz, map_zero]; exact zero_le
    apply le_of_lt
    apply w520723 hY
    rw [S.size]
    apply w674252 (by simpa using hz) hY
      (by rw [← hg0, S.w342915, S.w342915]) w076856
  have hm1 : S.w d (m768693 D (S.δ d) a 0 / a 0 ^ 3) ≤ f670928 D S.w579066 a := by
    refine le_trans ?_ hle.2
    rw [map_div₀, map_pow, htop]
    exact Finset.le_sup (f := w544947 D (S.w d) (S.δ d) a) (Finset.mem_univ 0)
  have hn : S.w d (m768693 D S.δ0 a 0 / a 0 ^ 3) ≤ f670928 D S.w579066 a := by
    have e : m768693 D S.δ0 a 0 / a 0 ^ 3 = m768693 D (S.δ d) a 0 / a 0 ^ 3 -
        (m768693 D (S.δ d) a 0 - m768693 D S.δ0 a 0) / a 0 ^ 3 := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le hm1 hE)
  have hfin : ∀ y : F, S.w d y ≤ f670928 D S.w579066 a →
      S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - y)) ≤
        f670928 D S.w579066 a ^ 2 := by
    intro y hy
    rw [map_mul, pow_two]
    exact mul_le_mul' hn (le_trans (Valuation.map_sub _ _ _) (max_le hn hy))
  exact ⟨hfin _ (le_trans (w181490 D (S.w d) a htop 1 3) hle.1),
    hfin _ (le_trans (w181490 D (S.w d) a htop 2 3) hle.1)⟩

theorem w212029 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (g h : F) (Y : Γ) (hY : S.w579066 h = Y)
    (hgh : S.w579066 g < Y) (d : S.Dir) : S.w d g < Y := by
  subst hY
  have hh : S.w579066 h ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hgh)
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr hh
  apply w520723 hh
  rw [S.size]
  exact w674252 (by simpa using hg) hh (by rw [S.w342915, S.w342915]) hgh

theorem w375185 {F : Type} [Field F] (w : Valuation F Γ) (N P Q : F) (Y : Γ)
    (hPQ : w P < w Q) (h1 : w P * w Q ≤ Y) (h2 : w (Q * N) ≤ Y) (h3 : w (N ^ 2) ≤ Y) :
    w (N * (N - P)) ≤ Y ∧ w (N * (N - Q)) ≤ Y := by
  rw [map_mul] at h2
  rw [map_pow, sq] at h3
  constructor
  · rw [map_mul]
    refine le_trans (mul_le_mul_right (Valuation.map_sub w N P) _) ?_
    rw [mul_max]
    refine max_le h3 ?_
    rcases le_or_gt (w N) (w Q) with h | h
    · calc w N * w P ≤ w Q * w P := mul_le_mul_left h _
        _ = w P * w Q := mul_comm _ _
        _ ≤ Y := h1
    · exact le_trans (mul_le_mul_right (le_of_lt (lt_trans hPQ h)) _) h3
  · rw [map_mul]
    refine le_trans (mul_le_mul_right (Valuation.map_sub w N Q) _) ?_
    rw [mul_max]
    exact max_le h3 (by rw [mul_comm]; exact h2)

theorem w831857 {K F : Type} [Field K] [Field F] [Algebra K F]
    (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (t : Γ) (hz : v (algebraMap K F z) = 1)
    (ht : ∀ i, v (a i) = t) (q : Fin 3 × Bool) (k : Fin 4) :
    v (v157470 a (algebraMap K F z) q k) = t := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases k <;> simp [v157470, v992182, w002935, w023256, map_mul, hz, ht]

theorem w475380 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F)
    (q : Fin 3 × Bool) (hq : q.1 ≠ 2) (k : Fin 4) : ∃ j, v157470 a ζ q k = a j := by
  obtain ⟨i, s⟩ := q
  fin_cases i
  · cases s <;> fin_cases k <;> simp [v157470, v992182, w002935, w023256]
  · cases s <;> fin_cases k <;> simp [v157470, v992182, w002935, w023256]
  · exact absurd rfl hq

theorem w994088 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (t : Γ)
    (hz : v (algebraMap K F z) = 1) (ht : ∀ i, v (a i) = t) (q : Fin 3 × Bool)
    (hq : q.1 ≠ 2) :
    (v (v132842 D a 2 3 / (a 2 * a 3)) ≤ o153732 D v (v157470 a (algebraMap K F z) q) ∧
      (v132842 D (v157470 a (algebraMap K F z) q) 1 3 /
               (v157470 a (algebraMap K F z) q 1 * v157470 a (algebraMap K F z) q 3) =
               v132842 D a 1 3 / (a 1 * a 3) ∨
        v132842 D (v157470 a (algebraMap K F z) q) 1 3 /
          (v157470 a (algebraMap K F z) q 1 * v157470 a (algebraMap K F z) q 3) =
          -(v132842 D a 1 3 / (a 1 * a 3)))) ∨
    (v (v132842 D a 1 3 / (a 1 * a 3)) ≤ o153732 D v (v157470 a (algebraMap K F z) q) ∧
      (v132842 D (v157470 a (algebraMap K F z) q) 1 3 /
               (v157470 a (algebraMap K F z) q 1 * v157470 a (algebraMap K F z) q 3) =
               v132842 D a 2 3 / (a 2 * a 3) ∨
        v132842 D (v157470 a (algebraMap K F z) q) 1 3 /
          (v157470 a (algebraMap K F z) q 1 * v157470 a (algebraMap K F z) q 3) =
          -(v132842 D a 2 3 / (a 2 * a 3)))) := by
  have w112245 := w376264 D v a z t hz ht q
  have e : ∀ i j, v (v132842 D a i j / (a i * a j)) = v (v132842 D a i j) / t ^ 2 := by
    intro i j; rw [map_div₀, map_mul, ht, ht, sq]
  obtain ⟨i, s⟩ := q
  fin_cases i
  · left
    refine ⟨by rw [e]; simpa using w112245, ?_⟩
    cases s
    · left; simp [v157470, v992182, w002935, v132842]
    · right; simp [v157470, v992182, w002935, w023256, v132842]; ring
  · right
    refine ⟨by rw [e]; simpa using w112245, ?_⟩
    cases s
    · left; simp [v157470, v992182, w002935, v132842]
    · right; simp [v157470, v992182, w002935, w023256, v132842]; ring
  · exact absurd rfl hq

theorem w181933 {F : Type} [Field F] (la m m0 a0 c1 c2 w915672 : F) (ha0 : a0 ≠ 0)
    (h1 : c1 ≠ 0) (h2 : c2 ≠ 0) (h3 : w915672 ≠ 0) :
    la * (m / (c1 * c2 * w915672)) * (c2 ^ 8 / (c1 ^ 4 * w915672 ^ 4)) =
      la * ((c2 / c1) ^ 4 * (c2 / w915672) ^ 4 * (a0 / c1) * (a0 / c2) * (a0 / w915672)) * (m0 / a0 ^ 3) +
        la * ((c2 / c1) ^ 4 * (c2 / w915672) ^ 4 * (a0 / c1) * (a0 / c2) * (a0 / w915672)) *
          ((m - m0) / a0 ^ 3) := by
  field_simp
  ring

theorem w941361 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a) (hC : ∀ d q, ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1)
    (hN : S.w579066 ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (v132842 D a 1 3 / (a 1 * a 3)) * (v132842 D a 2 3 / (a 2 * a 3))) < f670928 D S.w579066 a ^ 2)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.w579066 (m768693 D S.δ0 (v157470 a (algebraMap K F z) q) k - m768693 D S.δ0 a 0) < f670928 D S.w579066 a * n746359 S.w579066 a ^ 3)
    (hF : S.w579066 (v132842 D a 1 3 / (a 1 * a 3)) = f670928 D S.w579066 a ∧ S.w579066 (v132842 D a 2 3 / (a 2 * a 3)) = f670928 D S.w579066 a ∧ S.w579066 ((v132842 D a 1 3 / (a 1 * a 3)) - (v132842 D a 2 3 / (a 2 * a 3))) = f670928 D S.w579066 a)
    (hE : ∀ d, f670928 D (S.w d) a = max (S.w d (v132842 D a 1 3 / (a 1 * a 3))) (S.w d (v132842 D a 2 3 / (a 2 * a 3)))) :
    ∀ d (q : Fin 3 × Bool), q.1 ≠ 2 → w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) → S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (v132842 D a 1 3 / (a 1 * a 3)))) ≤ f670928 D S.w579066 a ^ 2 ∧ S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (v132842 D a 2 3 / (a 2 * a 3)))) ≤ f670928 D S.w579066 a ^ 2 := by
  intro d q hq hR
  have w121756 : ∀ i, S.w579066 (a i) = n746359 S.w579066 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w579066 (a i))
    have hk' : n746359 S.w579066 a = S.w579066 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have htd := w830041 S a hO d
  have hu0 := w454449 S.w579066 z hz
  have hud := w454449 (S.w d) z hz
  have h2 : S.w d 2 < 1 := by
    by_cases w739633 : S.w d (2 : F) = 0
    · rw [w739633]; exact zero_lt_one
    have h0 : S.w579066 (2 : F) < 1 := by simpa using S.small
    have w376289 : (2 : F) ≠ 0 := fun h => w739633 (by rw [h, map_zero])
    apply w520723 one_ne_zero
    rw [S.size]
    have := w674252 (γ := S.w579066 (2 : F)) (γ' := S.w579066 1) (by simpa using w376289)
      (by simp) (by rw [S.w342915, S.w342915]) (by simpa using h0)
    simpa using this
  have w739633 : S.w579066 (2 : F) < 1 := by simpa using S.small
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w430140 := w436837 K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs q
  have w887369 := w994088 D (S.w d) a z (n746359 (S.w d) a) hud htd q hq
  have w023342 := w475380 a (algebraMap K F z) q hq
  have hc0 := w831857 S.w579066 a z (n746359 S.w579066 a) hu0 w121756 q
  have hcd := w831857 (S.w d) a z (n746359 (S.w d) a) hud htd q
  have w973578 := (w846355 D (S.w d) a z hud q).2
  have w371983 := (w846355 D S.w579066 a z hu0 q).2
  have w646646 := hM q hq 0
  have hxb := ht.1.2.2.2 d
  set ζ := algebraMap K F z with hζ
  set c := v157470 a ζ q with w173639
  set t0 := n746359 S.w579066 a with w846707
  set t := n746359 (S.w d) a with w654578
  set e0 := f670928 D S.w579066 a with he0
  set A := v132842 D a 1 3 / (a 1 * a 3) with hA
  set C := v132842 D a 2 3 / (a 2 * a 3) with w517777
  set N := m768693 D S.δ0 a 0 / a 0 ^ 3 with w902749
  have w890153 : w897359 D c := w430140.1
  have w947800 : n746359 S.w579066 c = t0 := w019607 _ _ _ hc0
  have w350611 : n746359 (S.w d) c = t := w019607 _ _ _ hcd
  have w404111 : t0 ≠ 0 := by rw [← w121756 0]; simpa using hs.ne 0
  have w216456 : t ≠ 0 := by rw [← htd 0]; simpa using hs.ne 0
  have w362760 : e0 ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hzb : w211410 D (S.w d) (S.δ d) c ≤ (e0 ^ 2) ^ 2 := by
    rw [← pow_mul, ← hB, ← (w430140.2 hR).1]; exact hxb
  have hR' := hR
  unfold w022940 at hR'
  rw [if_neg (hC d q)] at hR'
  obtain ⟨-, hnb, hnn, -⟩ := hR'
  have hem : e721402 (S.w d) c = 1 := by
    unfold e721402; rw [hcd, hcd, max_self, w350611]; exact div_self w216456
  have w679223 : (o153732 D (S.w d) c * f670928 D (S.w d) c) ^ 2 ≤ w211410 D (S.w d) (S.δ d) c := by
    unfold w211410; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have w121091 : S.w d (w163276 D (S.δ d) c) ^ 2 ≤ w211410 D (S.w d) (S.δ d) c := by
    unfold w211410
    rw [if_pos (by rw [hem, one_pow]; exact hnb)]
    exact le_max_right _ _
  have sq_le : ∀ x y : Γ, x ^ 2 ≤ y ^ 2 → x ≤ y := fun x y h =>
    (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have w239541 : o153732 D (S.w d) c * f670928 D (S.w d) c ≤ e0 ^ 2 := sq_le _ _ (le_trans w679223 hzb)
  have w211625 : S.w d (w163276 D (S.δ d) c) ≤ e0 ^ 2 := sq_le _ _ (le_trans w121091 hzb)
  have w813682 : f670928 D (S.w d) c = max (S.w d A) (S.w d C) := by rw [w973578]; exact hE d
  have hY : S.w579066 (A * A) = e0 ^ 2 := by rw [map_mul, hF.1, sq]
  set la := v132842 D c 1 3 / (c 1 * c 3) with hla
  obtain ⟨P, Q, hPQ, w773064, w297353⟩ : ∃ P Q : F, ((P = C ∧ Q = A) ∨ (P = A ∧ Q = C)) ∧
      S.w d P ≤ o153732 D (S.w d) c ∧ (la = Q ∨ la = -Q) := by
    rcases w887369 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨C, A, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
    · exact ⟨A, C, Or.inr ⟨rfl, rfl⟩, h1, h2⟩
  have w307765 : S.w579066 Q = e0 := by
    rcases hPQ with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hF.1
    · exact hF.2.1
  have w300052 : S.w579066 la = e0 := by
    rcases w297353 with h | h <;> rw [h]
    · exact w307765
    · rw [Valuation.map_neg]; exact w307765
  have w557973 : S.w d la = S.w d Q := by
    rcases w297353 with h | h <;> rw [h]
    rw [Valuation.map_neg]
  have hmax : max (S.w d A) (S.w d C) = max (S.w d P) (S.w d Q) := by
    rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact max_comm _ _
    · rfl
  have hlt : S.w d P < S.w d Q := by
    have h := lt_of_le_of_lt w773064 hnn
    rw [w813682, hmax] at h
    rcases max_choice (S.w d P) (S.w d Q) with hm | hm
    · rw [hm] at h; exact absurd h (lt_irrefl _)
    · rw [hm] at h; exact h
  have w810204 : S.w d P * S.w d Q ≤ e0 ^ 2 := by
    refine le_trans (mul_le_mul' w773064 ?_) w239541
    rw [w813682, hmax]; exact le_max_right _ _
  have hN2 : S.w d (N ^ 2) ≤ e0 ^ 2 := by
    have w070265 := w212029 S _ (A * A) _ hY hN d
    have hAC : S.w d (A * C) = S.w d P * S.w d Q := by
      rw [map_mul]
      rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mul_comm _ _
      · rfl
    have e : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt w070265) ?_)
    rw [hAC]; exact w810204
  have hdiff : ∀ j k, S.w579066 (c j - c k) < t0 := by
    intro j k
    obtain ⟨j', hj⟩ := w023342 j
    obtain ⟨k', hk⟩ := w023342 k
    rw [hj, hk]; exact hO j' k'
  have w961853 : ∀ i, S.w579066 (c i) = n746359 S.w579066 c := fun i => by rw [w947800, hc0]
  have w860288 : f670928 D S.w579066 c ≠ 0 := by rw [w371983]; exact w362760
  have w185482 : S.w579066 (c 2 / c 3 - 1) < 1 := by
    have e : c 2 / c 3 - 1 = (c 2 - c 3) / c 3 := by rw [sub_div, div_self (w890153.ne 3)]
    rw [e, map_div₀, hc0 3, div_lt_one₀ (zero_lt_iff.mpr w404111)]
    exact hdiff 2 3
  have w942893 : o097893 S.w579066 c < 1 := by
    unfold o097893 v641011
    rw [w947800, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ w404111)), ← geom_sum₂_mul, map_mul]
    calc _ ≤ t0 ^ 7 * S.w579066 (c 0 - c 1) := by
          apply mul_le_mul_left ?_ _
          apply Valuation.map_sum_le
          intro i hi
          rw [map_mul, map_pow, map_pow, hc0, hc0, ← pow_add]
          rw [Finset.mem_range] at hi
          exact le_of_eq (congrArg _ (by omega))
      _ < t0 ^ 7 * t0 := mul_lt_mul_of_pos_left (hdiff 0 1) (zero_lt_iff.mpr (pow_ne_zero _ w404111))
      _ = t0 ^ 8 := (pow_succ t0 7).symm
  have hDE := w478059 w831082 D S.w579066 S.δ0 w739633 S.w121116 c w890153.eq w890153.ne w890153.off.1 w961853 w185482
    w860288
  have hDF := (w730915 S d c w890153.ne w961853 w860288 w942893).2
  rw [w371983] at hDE hDF
  set w744651 := la * (m768693 D S.δ0 c 0 / (c 1 * c 2 * c 3)) * (c 2 ^ 8 / (c 1 ^ 4 * c 3 ^ 4)) with w404670
  have hg2 : S.w579066 (w163276 D (S.δ d) c + w744651) < e0 ^ 2 := by
    have e : w163276 D (S.δ d) c + w744651 =
        (w163276 D (S.δ d) c - w163276 D S.δ0 c) + (w163276 D S.δ0 c + w744651) := by ring
    rw [e]; exact Valuation.map_add_lt _ hDF hDE
  have w775091 : S.w d w744651 ≤ e0 ^ 2 := by
    have w056976 := w212029 S _ (A * A) _ hY hg2 d
    have e : w744651 = (w163276 D (S.δ d) c + w744651) - w163276 D (S.δ d) c := by ring
    rw [e]; exact le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt w056976) w211625)
  set U := (c 2 / c 1) ^ 4 * (c 2 / c 3) ^ 4 * (a 0 / c 1) * (a 0 / c 2) * (a 0 / c 3) with hU
  set E := la * U * ((m768693 D S.δ0 c 0 - m768693 D S.δ0 a 0) / a 0 ^ 3) with w730890
  have w255646 : ∀ (v : Valuation F Γ) (s : Γ), s ≠ 0 → (∀ k, v (c k) = s) → v (a 0) = s →
      v U = 1 := by
    intro v s hs0 hcs w994966
    simp only [hU, map_mul, map_pow, map_div₀, hcs, w994966, div_self hs0, one_pow, mul_one]
  have key : w744651 = la * U * N + E :=
    w181933 la _ _ (a 0) (c 1) (c 2) (c 3) (hs.ne 0) (w890153.ne 1) (w890153.ne 2) (w890153.ne 3)
  have w076856 : S.w579066 E < e0 ^ 2 := by
    rw [w730890, map_mul, map_mul, w255646 S.w579066 t0 w404111 hc0 (w121756 0), mul_one, w300052, sq]
    apply mul_lt_mul_of_pos_left _ (zero_lt_iff.mpr w362760)
    rw [map_div₀, map_pow, w121756 0, div_lt_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ w404111))]
    exact w646646
  have w314142 : S.w d (Q * N) ≤ e0 ^ 2 := by
    have w426862 := w212029 S E (A * A) _ hY w076856 d
    have h : S.w d (la * U * N) ≤ e0 ^ 2 := by
      have e : la * U * N = w744651 - E := by rw [key]; ring
      rw [e]; exact le_trans (Valuation.map_sub _ _ _) (max_le w775091 (le_of_lt w426862))
    rwa [map_mul, map_mul, w255646 (S.w d) t w216456 hcd (htd 0), mul_one, w557973, ← map_mul] at h
  have hfin := w375185 (S.w d) N P Q (e0 ^ 2) hlt w810204 w314142 hN2
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hfin.2, hfin.1⟩
  · exact hfin

namespace w993310

theorem w320498 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g / h) / (g / h) - (δ g / g - δ h / h)) ≤ w 2 := by
  have hm := hap.mul (g / h) h
  rw [div_mul_cancel₀ g hh, map_div₀, div_mul_cancel₀ _ ((map_ne_zero w).mpr hh)] at hm
  have w247319 : w g ≠ 0 := (map_ne_zero w).mpr hg
  have key : δ (g / h) / (g / h) - (δ g / g - δ h / h) =
      -((δ g - g / h * δ h - h * δ (g / h)) / g) := by
    field_simp
    ring
  rw [key, Valuation.map_neg, map_div₀, div_le_iff₀ (zero_lt_iff.mpr w247319)]
  simpa using hm

theorem w604968 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (w713276 : ∀ i, c i ≠ 0) :
    4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - m768693 D δ c 0 =
      4 * (c 1 * c 2 * c 3) *
        ((δ (c 2 / c 3) / (c 2 / c 3) - (δ (c 2) / c 2 - δ (c 3) / c 3)) *
            (v132842 D c 3 1 / (c 1 * c 3)) -
          (δ (c 1 / c 3) / (c 1 / c 3) - (δ (c 1) / c 1 - δ (c 3) / c 3)) *
            (v132842 D c 3 2 / (c 2 * c 3))) := by
  have h1 := w713276 1
  have h2 := w713276 2
  have h3 := w713276 3
  have w931234 : (Fin.succAbove (0 : Fin 4) 0) = 1 := rfl
  have w341140 : (Fin.succAbove (0 : Fin 4) 1) = 2 := rfl
  have w824796 : (Fin.succAbove (0 : Fin 4) 2) = 3 := rfl
  simp only [m768693, v015178, symbol, v132842, Derivation.leibniz_div, smul_eq_mul, Matrix.det_fin_three,
    Matrix.of_apply, Function.comp_apply, w931234, w341140, w824796, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem w902170 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ i, w (c i) = n746359 w c) (i j : Fin 4) :
    w (v132842 D c i j / (c j * c i)) ≤ f670928 D w c := by
  have hle : w (v132842 D c i j) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2) :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2)) (Finset.mem_univ (i, j))
  rw [f670928, Valuation.map_div, Valuation.map_mul, hc, hc, ← sq, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' hle le_rfl

theorem w568216 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (c : Fin 4 → F) (w713276 : ∀ i, c i ≠ 0)
    (hc : ∀ i, w (c i) = n746359 w c) :
    w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - m768693 D δ c 0) ≤
      w 8 * f670928 D w c * n746359 w c ^ 3 := by
  have hA := w320498 w δ hap (c 2) (c 3) (w713276 2) (w713276 3)
  have hB := w320498 w δ hap (c 1) (c 3) (w713276 1) (w713276 3)
  have hX1 := w902170 D w c hc 3 1
  have hX2 := w902170 D w c hc 3 2
  have hP : w (c 1 * c 2 * c 3) = n746359 w c ^ 3 := by
    rw [Valuation.map_mul, Valuation.map_mul, hc, hc, hc, pow_three, mul_assoc]
  have w376869 : w 8 = w 4 * w 2 := by
    rw [← Valuation.map_mul]; norm_num
  rw [w604968 D δ c w713276, Valuation.map_mul, Valuation.map_mul, hP]
  have hS : w ((δ (c 2 / c 3) / (c 2 / c 3) - (δ (c 2) / c 2 - δ (c 3) / c 3)) *
            (v132842 D c 3 1 / (c 1 * c 3)) -
          (δ (c 1 / c 3) / (c 1 / c 3) - (δ (c 1) / c 1 - δ (c 3) / c 3)) *
            (v132842 D c 3 2 / (c 2 * c 3))) ≤ w 2 * f670928 D w c := by
    apply Valuation.map_sub_le
    · rw [Valuation.map_mul]; exact mul_le_mul' hA hX1
    · rw [Valuation.map_mul]; exact mul_le_mul' hB hX2
  calc w 4 * n746359 w c ^ 3 * _ ≤ w 4 * n746359 w c ^ 3 * (w 2 * f670928 D w c) := mul_le_mul' le_rfl hS
    _ = w 8 * f670928 D w c * n746359 w c ^ 3 := by rw [w376869]; ac_rfl

theorem w635018 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (w376869 : (8 : F) ≠ 0) (h0 : δ 0 = 0) (B h : F)
    (hB : B ≠ 0) (hh : h ≠ 0) :
    (B ^ 8 - 1) * symbol D δ (B ^ 8 - 1) h / 2 =
      4 * B ^ 8 * symbol D δ B h + (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B) * (D h / h) := by
  have hD : D (B ^ 8 - 1) = 8 * B ^ 7 * D B := by
    rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
    simp [nsmul_eq_mul, smul_eq_mul]
    ring
  have h2 : (2 : F) ≠ 0 := by
    intro h2
    apply w376869
    rw [show (8 : F) = 2 * 4 by norm_num, h2, zero_mul]
  by_cases hg : B ^ 8 - 1 = 0
  · have w634891 : D B = 0 := by
      have h7 : (8 : F) * B ^ 7 ≠ 0 := mul_ne_zero w376869 (pow_ne_zero _ hB)
      have : 8 * B ^ 7 * D B = 0 := by rw [← hD, hg, map_zero]
      exact (mul_eq_zero.mp this).resolve_left h7
    rw [hg, h0]
    unfold symbol
    rw [w634891]
    field_simp
    ring
  · unfold symbol
    rw [hD]
    field_simp
    ring

theorem w509114 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (w376869 : (8 : F) ≠ 0) (h0 : δ 0 = 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (w713276 : ∀ i, c i ≠ 0) :
    w163276 D δ c = (c 3 / c 1) ^ 4 * lam D c * (4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
      (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c) := by
  have h1 := w713276 1
  have h2 := w713276 2
  have h3 := w713276 3
  have hbe : v641011 c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
    unfold v641011
    field_simp
    linear_combination heq
  have w605702 : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
    unfold lam v132842
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have key := w635018 D δ w376869 h0 (c 2 / c 3) (c 1 / c 3)
    (div_ne_zero h2 h3) (div_ne_zero h1 h3)
  rw [← w605702] at key
  rw [← key]
  unfold w163276
  rw [hbe, mul_div_cancel_left₀ _ (pow_ne_zero 8 h3)]
  field_simp

theorem w583982 {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact w.map_add_le ih (le_of_eq w.map_one)

theorem w184551 {F : Type} [Field F] (w : Valuation F Γ) (x : F)
    (hx : 1 ≤ w x) (n k : ℕ) (hk : k ≤ 7) : w ((n : F) * x ^ k) ≤ w x ^ 7 := by
  rw [w.map_mul, w.map_pow]
  calc w (n : F) * w x ^ k ≤ 1 * w x ^ k :=
        mul_le_mul_of_nonneg_right (w583982 w n) zero_le'
    _ = w x ^ k := one_mul _
    _ ≤ w x ^ 7 := pow_le_pow_right₀ hx hk

theorem w774478 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (B : F)
    (hB : w (B ^ 8 - 1) < 1) : w (B - 1) < 1 := by
  by_contra hx'
  have hx := not_lt.mp hx'
  set x := B - 1 with w099048
  have w759487 : x ^ 8 = (B ^ 8 - 1) - 2 * ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5
      + (35 : ℕ) * x ^ 4 + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1) := by
    rw [w099048]; push_cast; ring
  have hpos : 0 < w x := lt_of_lt_of_le zero_lt_one hx
  have h7 : 0 < w x ^ 7 := pow_pos hpos 7
  have hQ : w ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5 + (35 : ℕ) * x ^ 4
      + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1) ≤ w x ^ 7 := by
    have t := w184551 w x hx
    refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le
      (w.map_add_le (t _ _ (by norm_num)) (t _ _ (by norm_num))) (t _ _ (by norm_num)))
      (t _ _ (by norm_num))) (t _ _ (by norm_num))) (t _ _ (by norm_num))) (t _ _ (by norm_num))
  have w804777 : w x ^ 7 ≤ w x ^ 8 := pow_le_pow_right₀ hx (by norm_num)
  have w643135 : 1 ≤ w x ^ 8 := one_le_pow₀ hx
  have w268380 : w (2 * ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5 + (35 : ℕ) * x ^ 4
      + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1)) < w x ^ 8 := by
    rw [w.map_mul]
    calc _ ≤ w 2 * w x ^ 7 := mul_le_mul_of_nonneg_left hQ zero_le'
      _ < w x ^ 7 := mul_lt_of_lt_one_left h7 h2
      _ ≤ w x ^ 8 := w804777
  have hlt : w (x ^ 8) < w x ^ 8 := by
    rw [w759487]
    exact w.map_sub_lt (lt_of_lt_of_le hB w643135) w268380
  rw [w.map_pow] at hlt
  exact lt_irrefl _ hlt

theorem w020791 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (w739633 : (2 : F) ≠ 0)
    (B u : F) (T : Γ) (hB1 : w (B - 1) < 1)
    (hr : w (u - (B ^ 4 - 1)) ≤ max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))) :
    (w u * T ^ 2) ^ 2 ≤
      max (T ^ 4 * w (B ^ 8 - 1) ^ 2 / max (w (B ^ 8 - 1)) (w 4)) ((w 2 * T ^ 2) ^ 2) := by
  have hB : w B = 1 := by
    have := w.map_one_add_of_lt hB1
    rwa [add_sub_cancel] at this
  have w462571 : ∀ k : ℕ, w (B ^ k - 1) ≤ 1 := fun k => by
    refine (w.map_sub _ _).trans (max_le ?_ ?_) <;> simp [hB]
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, w.map_pow]
  set w066881 := w 2 with w304552
  set s := w (B ^ 2 - 1) with hs
  set t := w (B ^ 4 - 1) with ht
  set n := w (B ^ 8 - 1) with hn
  have hs1 : s ≤ 1 := w462571 2
  have hnt : n ≤ t := by
    have e : B ^ 8 - 1 = (B ^ 4 - 1) * (B ^ 4 + 1) := by ring
    have w405886 : w (B ^ 4 + 1) ≤ 1 := by
      refine (w.map_add _ _).trans (max_le ?_ ?_) <;> simp [hB]
    rw [hn, e, w.map_mul]
    simpa using mul_le_mul_right w405886 t
  have w459886 : w066881 ≤ 1 := h2.le
  have w086756 : w (2 * (B ^ 2 - 1)) ≤ w066881 := by
    rw [w.map_mul]; simpa using mul_le_mul_right hs1 w066881
  have w220255 : w 4 ≤ w066881 := by
    rw [h4, pow_two]; simpa using mul_le_mul_right w459886 w066881
  have hu : w u ≤ max (w (u - (B ^ 4 - 1))) t := by
    have := w.map_add (u - (B ^ 4 - 1)) (B ^ 4 - 1)
    rwa [sub_add_cancel] at this
  rcases le_or_gt t w066881 with hc | hc
  · have hum : w u ≤ w066881 :=
      hu.trans (max_le (hr.trans (max_le w086756 (max_le w220255 (hnt.trans hc)))) hc)
    refine le_max_of_le_right ?_
    exact pow_le_pow_left' (mul_le_mul_left hum _) 2
  · have w846707 : t ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hc)
    have w147913 : t ^ 2 ≤ n := by
      have e : (B ^ 4 - 1) ^ 2 = (B ^ 8 - 1) - 2 * (B ^ 4 - 1) := by ring
      have h1 : t ^ 2 ≤ max n (w066881 * t) := by
        have := w.map_sub (B ^ 8 - 1) (2 * (B ^ 4 - 1))
        rwa [← e, w.map_pow, w.map_mul] at this
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exfalso
        have h' := mul_le_mul_left h t⁻¹
        rw [pow_two, mul_inv_cancel_right₀ w846707, mul_inv_cancel_right₀ w846707] at h'
        exact absurd h' (not_le.mpr hc)
    have w143865 : n ≠ 0 := by
      intro h0; rw [h0] at w147913
      exact w846707 (pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm w147913 zero_le'))
    have hmax : max n (w 4) = n := by
      refine max_eq_left ?_
      rw [h4]; exact (pow_le_pow_left' hc.le 2).trans w147913
    have hut : w u ≤ t :=
      hu.trans (max_le (hr.trans (max_le (w086756.trans hc.le)
        (max_le (w220255.trans hc.le) hnt))) le_rfl)
    refine le_max_of_le_left ?_
    rw [hmax, pow_two n, ← mul_assoc, mul_div_cancel_right₀ _ w143865]
    calc (w u * T ^ 2) ^ 2 ≤ (t * T ^ 2) ^ 2 := pow_le_pow_left' (mul_le_mul_left hut _) 2
      _ = T ^ 4 * t ^ 2 := by rw [mul_pow, ← pow_mul]; exact mul_comm _ _
      _ ≤ T ^ 4 * n := mul_le_mul_right w147913 _

theorem w810172 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (n : ℕ) (hn : n ≠ 0) : (n : F) ≠ 0 := by
  intro h
  have h' : algebraMap K F (n : K) = algebraMap K F 0 := by rw [map_natCast, map_zero, h]
  exact (Nat.cast_ne_zero.mpr hn) ((algebraMap K F).injective h')

theorem w211973 {x y t : Γ} (ht : t ≠ 0) (h : x ≤ t * y) : x / t ≤ y := by
  rw [div_le_iff₀ (zero_lt_iff.mpr ht), mul_comm]
  exact h

theorem w424640 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) :
    w 8 ≤ w 2 := by
  have e : (8 : F) = 2 * (2 * 2) := by norm_num
  rw [e, map_mul, map_mul]
  exact mul_le_of_le_one_right' (mul_le_one' h2.le h2.le)

theorem w417494 (w831082 : v667774) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (h2 : w 2 < 1) (hap : v090508 2 w δ) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (w713276 : ∀ i, c i ≠ 0) (hc : ∀ i, w (c i) = n746359 w c) (hb : o097893 w c < 1) :
    (w (lam D c * m768693 D δ c 0) / n746359 w c ^ 3) ^ 2 ≤ max (w211410 D w δ c) ((w 2 * f670928 D w c ^ 2) ^ 2) := by
  have w376869 : (8 : F) ≠ 0 := by
    exact_mod_cast w810172 (K := K) (F := F) 8 (by norm_num)
  have w739633 : (2 : F) ≠ 0 := by
    exact_mod_cast w810172 (K := K) (F := F) 2 (by norm_num)
  have h0 : δ 0 = 0 := by simpa using hap.add 0 0
  have w595136 : n746359 w c ≠ 0 := by rw [← hc 0]; exact (map_ne_zero w).mpr (w713276 0)
  have w313712 : ∀ i j, w (c i / c j) = 1 := fun i j => by rw [map_div₀, hc, hc, div_self w595136]
  have hwB : w (c 2 / c 3) = 1 := w313712 2 3
  have w661713 : w (c 3 / c 1) = 1 := w313712 3 1
  have w466624 : w (c 1 * c 2 * c 3) = n746359 w c ^ 3 := by rw [map_mul, map_mul, hc, hc, hc, pow_three']
  have hbe : v641011 c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
    rw [v641011, mul_sub, mul_one, ← mul_pow, mul_div_cancel₀ _ (w713276 3)]
    linear_combination heq
  have hnb : o097893 w c = w ((c 2 / c 3) ^ 8 - 1) := by
    rw [o097893, hbe, map_mul, map_pow, hc 3, mul_comm, mul_div_assoc, div_self (pow_ne_zero 8 w595136),
      mul_one]
  have hem : e721402 w c = 1 := by rw [e721402, hc, hc, max_self, div_self w595136]
  have hL : w (lam D c) ≤ f670928 D w c := by
    rw [lam, map_div₀, map_mul, hc, hc, ← pow_two, f670928, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D c q.1 q.2))
      (Finset.mem_univ (3, 1))) _
  have w922698 : w (w163276 D δ c) ^ 2 ≤ w211410 D w δ c := by
    rw [w211410, if_pos (by rw [hem, one_pow]; exact hb)]
    exact le_max_right _ _
  have hz2 : p531163 D w c ≤ w211410 D w δ c := by
    rw [w211410]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hpos : p531163 D w c =
      f670928 D w c ^ 4 * w ((c 2 / c 3) ^ 8 - 1) ^ 2 / max (w ((c 2 / c 3) ^ 8 - 1)) (w 4) := by
    rw [p531163, hem, hnb]
    simp only [one_pow, one_mul, mul_one]
  have hB1 := w774478 w h2 (c 2 / c 3) (by rw [← hnb]; exact hb)
  have hr := (w831082 K F w δ h2 hap).2 (c 2 / c 3) hB1
  have hE := w020791 w h2 w739633 (c 2 / c 3) _ (f670928 D w c) hB1 hr
  have hC := w509114 D δ c w376869 h0 heq w713276
  have w222776 := w568216 D w δ hap c w713276 hc
  have hP : w (w163276 D δ c) =
      w (lam D c * (4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c)) := by
    rw [hC, map_mul, map_mul, map_mul, map_pow, w661713, one_pow, one_mul]
  have w036682 : (c 2 / c 3) ^ 8 * (lam D c * m768693 D δ c 0) =
      c 1 * c 2 * c 3 * (lam D c * (4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c) -
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c ^ 2) -
      (c 2 / c 3) ^ 8 * lam D c *
        (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - m768693 D δ c 0) := by
    ring
  have hx : w ((c 2 / c 3) ^ 8 * (lam D c * m768693 D δ c 0)) = w (lam D c * m768693 D δ c 0) := by
    rw [map_mul, map_pow, hwB, one_pow, one_mul]
  have h1 : w (lam D c * m768693 D δ c 0) ≤ max (n746359 w c ^ 3 * max (w (w163276 D δ c))
      (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * f670928 D w c ^ 2))
      (f670928 D w c * (w 8 * f670928 D w c * n746359 w c ^ 3)) := by
    rw [← hx, w036682]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max ?_ ?_)
    · rw [map_mul, w466624, hP]
      refine mul_le_mul_right (le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl ?_)) _
      rw [map_mul, map_pow]
      exact mul_le_mul_right (pow_le_pow_left' hL 2) _
    · rw [map_mul, map_mul, map_pow, hwB, one_pow, one_mul]
      exact mul_le_mul' hL w222776
  have hY : w (lam D c * m768693 D δ c 0) ≤ n746359 w c ^ 3 * max (w (w163276 D δ c))
      (max (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * f670928 D w c ^ 2)
        (w 2 * f670928 D w c ^ 2)) := by
    refine le_trans h1 (max_le ?_ ?_)
    · exact mul_le_mul_right (max_le_max le_rfl (le_max_left _ _)) _
    · have e : f670928 D w c * (w 8 * f670928 D w c * n746359 w c ^ 3) = n746359 w c ^ 3 * (w 8 * f670928 D w c ^ 2) := by
        rw [pow_two]; ac_rfl
      rw [e]
      refine mul_le_mul_right (le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))) _
      exact mul_le_mul_left (w424640 w h2) _
  refine le_trans (pow_le_pow_left' (w211973 (pow_ne_zero 3 w595136) hY) 2) ?_
  rcases max_choice (w (w163276 D δ c))
      (max (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * f670928 D w c ^ 2)
        (w 2 * f670928 D w c ^ 2)) with h | h <;> rw [h]
  · exact le_trans w922698 (le_max_left _ _)
  · rcases max_choice
        (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * f670928 D w c ^ 2)
        (w 2 * f670928 D w c ^ 2) with h' | h' <;> rw [h']
    · exact le_trans hE (max_le_max (by rw [← hpos]; exact hz2) le_rfl)
    · exact le_max_right _ _

theorem w365063 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (g : F) (Y : Γ) (hY : Y ≠ 0)
    (hg : S.w579066 g = Y) : S.w d 2 * S.w d g ^ 2 < Y ^ 2 := by
  have hg0 : g ≠ 0 := fun h => hY (by rw [← hg, h, map_zero])
  have w594193 : Y ^ 2 ≠ 0 := pow_ne_zero 2 hY
  rw [← map_pow, ← map_mul]
  by_cases h0 : S.w d (2 * g ^ 2) = 0
  · rw [h0]; exact zero_lt_iff.mpr w594193
  have w376289 : (2 : F) * g ^ 2 ≠ 0 := fun h => h0 (by rw [h, map_zero])
  have w387345 : S.w579066 (2 : F) < 1 := by simpa using S.small
  have hgp : S.w579066 (g ^ 2) ≠ 0 := by simpa using pow_ne_zero 2 hg0
  apply w520723 w594193
  rw [S.size]
  have e : Y ^ 2 = S.w579066 (g ^ 2) := by rw [map_pow, hg]
  rw [e]
  apply w674252 (by simpa using w376289) hgp (by rw [S.w342915, S.w342915])
  rw [map_mul]
  calc S.w579066 2 * S.w579066 (g ^ 2) < 1 * S.w579066 (g ^ 2) :=
        mul_lt_mul_of_pos_right w387345 (zero_lt_iff.mpr hgp)
    _ = S.w579066 (g ^ 2) := one_mul _


theorem w049088 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a) (hC : ∀ d q, ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1)
    (hF : S.w579066 (v132842 D a 1 3 / (a 1 * a 3)) = f670928 D S.w579066 a ∧ S.w579066 (v132842 D a 2 3 / (a 2 * a 3)) = f670928 D S.w579066 a ∧ S.w579066 ((v132842 D a 1 3 / (a 1 * a 3)) - (v132842 D a 2 3 / (a 2 * a 3))) = f670928 D S.w579066 a)
    (hE : ∀ d, f670928 D (S.w d) a = max (S.w d (v132842 D a 1 3 / (a 1 * a 3))) (S.w d (v132842 D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (2, s)) →
      S.w d (v132842 D a 1 3 / (a 1 * a 3) * m768693 D (S.δ d) (v157470 a (algebraMap K F z) (2, s)) 0) ≤
        f670928 D S.w579066 a ^ 2 * n746359 (S.w d) a ^ 3 := by
  intro d s hR
  have hζ1 : S.w d (algebraMap K F z) = 1 := w454449 _ z hz
  have h2 : S.w d 2 < 1 := by
    by_cases w739633 : S.w d (2 : F) = 0
    · rw [w739633]; exact zero_lt_one
    have h0 : S.w579066 (2 : F) < 1 := by simpa using S.small
    have w376289 : (2 : F) ≠ 0 := fun h => w739633 (by rw [h, map_zero])
    apply w520723 one_ne_zero
    rw [S.size]
    have := w674252 (γ := S.w579066 (2 : F)) (γ' := S.w579066 1) (by simpa using w376289)
      (by simp) (by rw [S.w342915, S.w342915]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w430140 := w436837 K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs (2, s)
  have hxi := (w430140.2 hR).1
  have htop := w830041 S a hO d
  have w144612 : ∀ i, S.w d (v157470 a (algebraMap K F z) (2, s) i) = n746359 (S.w d) a := by
    intro i
    fin_cases i <;> cases s <;> simp [v157470, v992182, w002935, w023256, map_mul, hζ1, htop]
  have hnc : n746359 (S.w d) (v157470 a (algebraMap K F z) (2, s)) = n746359 (S.w d) a :=
    w019607 _ _ _ w144612
  have hDA := w846355 D (S.w d) a z hζ1 (2, s)
  have hb : o097893 (S.w d) (v157470 a (algebraMap K F z) (2, s)) < 1 := by
    have hR' := hR
    unfold w022940 at hR'
    rw [if_neg (hC d (2, s))] at hR'
    exact hR'.2.1
  have hF' := w417494 w831082 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (2, s)) h2
    (S.ap d) w430140.1.eq w430140.1.ne (fun i => by rw [w144612, hnc]) hb
  have w605702 : S.w d (lam D (v157470 a (algebraMap K F z) (2, s)) *
      m768693 D (S.δ d) (v157470 a (algebraMap K F z) (2, s)) 0) =
      S.w d (v132842 D a 1 3 / (a 1 * a 3) * m768693 D (S.δ d) (v157470 a (algebraMap K F z) (2, s)) 0) := by
    have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
    have w396909 : algebraMap K F z ≠ 0 := fun h => by
      rw [h, map_zero] at hζ1; exact zero_ne_one hζ1
    have w350689 := hs.ne 1
    have w773225 := hs.ne 3
    cases s
    · have e : lam D (v157470 a (algebraMap K F z) (2, false)) = v132842 D a 1 3 / (a 1 * a 3) := by
        simp only [lam, v157470, v992182, w002935, v132842]
        simp [Derivation.leibniz, hD]
        field_simp
      rw [e]
    · have e : lam D (v157470 a (algebraMap K F z) (2, true)) = -(v132842 D a 1 3 / (a 1 * a 3)) := by
        simp only [lam, v157470, v992182, w002935, w023256, v132842]
        simp [Derivation.leibniz, hD]
        field_simp
        ring
      rw [e, neg_mul, Valuation.map_neg]
  rw [w605702, hnc, hDA.2, ← hxi] at hF'
  have hX := ht.1.2.2.2 d
  rw [hB] at hX
  have w371983 : f670928 D S.w579066 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hlt : S.w d 2 * f670928 D (S.w d) a ^ 2 < f670928 D S.w579066 a ^ 2 := by
    rw [hE d]
    rcases max_choice (S.w d (v132842 D a 1 3 / (a 1 * a 3))) (S.w d (v132842 D a 2 3 / (a 2 * a 3)))
      with hm | hm
    · rw [hm]; exact w365063 S d _ _ w371983 hF.1
    · rw [hm]; exact w365063 S d _ _ w371983 hF.2.1
  have w033666 : (f670928 D S.w579066 a ^ 2) ^ 2 = f670928 D S.w579066 a ^ 4 := by rw [← pow_mul]
  have hsq : (S.w d 2 * f670928 D (S.w d) a ^ 2) ^ 2 ≤ f670928 D S.w579066 a ^ 4 := by
    rw [← w033666]; exact pow_le_pow_left' (le_of_lt hlt) 2
  have hk : (S.w d (v132842 D a 1 3 / (a 1 * a 3) * m768693 D (S.δ d) (v157470 a (algebraMap K F z) (2, s)) 0) /
      n746359 (S.w d) a ^ 3) ^ 2 ≤ (f670928 D S.w579066 a ^ 2) ^ 2 := by
    rw [w033666]; exact le_trans hF' (max_le hX hsq)
  have w053627 := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hk
  have w143865 : n746359 (S.w d) a ^ 3 ≠ 0 :=
    pow_ne_zero 3 (by rw [← htop 0]; simpa using hs.ne 0)
  calc _ = S.w d (v132842 D a 1 3 / (a 1 * a 3) * m768693 D (S.δ d) (v157470 a (algebraMap K F z) (2, s)) 0) /
        n746359 (S.w d) a ^ 3 * n746359 (S.w d) a ^ 3 := (div_mul_cancel₀ _ w143865).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right w053627 zero_le

theorem w171280 (u : Multiplicative (ℝ ×ₗ ℤ)) :
    w553964 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  simp [w553964]

theorem w230227 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    w553964 (γ * γ') = w553964 γ + w553964 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul, w171280, w171280,
    w171280, toAdd_mul, ofLex_add, Prod.fst_add]

theorem w801111 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : w553964 (γ ^ n) = n * w553964 γ := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one, w171280]
    simp
  | succ n ih =>
    rw [pow_succ, w230227 (pow_ne_zero _ h) h, ih]
    push_cast
    ring

theorem w944649 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (b : Fin 4 → F) (φ : F) :
    m768693 D δ b 0 - m768693 D δ' b 0 = 4 * ((δ (b 1) - δ' (b 1) - φ * D (b 1)) * v132842 D b 2 3 -
      (δ (b 2) - δ' (b 2) - φ * D (b 2)) * v132842 D b 1 3 +
      (δ (b 3) - δ' (b 3) - φ * D (b 3)) * v132842 D b 1 2) := by
  simp [m768693, v015178, Matrix.det_fin_three, v132842, Fin.succAbove]
  ring

theorem w233517 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a) (hC : ∀ d q, ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1)
    (hF : S.w579066 (v132842 D a 1 3 / (a 1 * a 3)) = f670928 D S.w579066 a ∧ S.w579066 (v132842 D a 2 3 / (a 2 * a 3)) = f670928 D S.w579066 a ∧ S.w579066 ((v132842 D a 1 3 / (a 1 * a 3)) - (v132842 D a 2 3 / (a 2 * a 3))) = f670928 D S.w579066 a)
    (hE : ∀ d, f670928 D (S.w d) a = max (S.w d (v132842 D a 1 3 / (a 1 * a 3))) (S.w d (v132842 D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, S.w d (v132842 D a 1 3 / (a 1 * a 3) * (m768693 D (S.δ d) (v157470 a (algebraMap K F z) (2, s)) 0 -
      m768693 D S.δ0 (v157470 a (algebraMap K F z) (2, s)) 0)) < f670928 D S.w579066 a ^ 2 * n746359 (S.w d) a ^ 3 := by
  intro d s
  have hu0 : S.w579066 (algebraMap K F z) = 1 := w454449 _ z hz
  obtain ⟨hnA, hep⟩ := w846355 D S.w579066 a z hu0 (2, s)
  obtain ⟨φ, hφ⟩ := S.compat d
  have w121756 : ∀ i, S.w579066 (a i) = n746359 S.w579066 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w579066 (a i))
    have hk' : n746359 S.w579066 a = S.w579066 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  set c := v157470 a (algebraMap K F z) (2, s) with hc
  set g := v132842 D a 1 3 / (a 1 * a 3) with hg
  have w144612 : ∀ i, S.w579066 (c i) = n746359 S.w579066 a := by
    intro i
    cases s <;> fin_cases i <;> simp [hc, v157470, v992182, w002935, w023256, map_mul, hu0, w121756]
  have hnz : n746359 S.w579066 a ≠ 0 := by rw [← w121756 0]; simpa using hs.ne 0
  have hg0 : g ≠ 0 :=
    div_ne_zero (hs.w727026 1 3 (by decide)) (mul_ne_zero (hs.ne 1) (hs.ne 3))
  have w973078 : f670928 D S.w579066 a ≠ 0 := by rw [← hF.1]; simpa using hg0
  have w618899 : ∀ j k, S.w579066 (v132842 D c j k) ≤ f670928 D S.w579066 a * n746359 S.w579066 a ^ 2 := by
    intro j k
    have h1 : S.w579066 (v132842 D c j k) ≤
        Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D c q.1 q.2)) :=
      Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D c q.1 q.2)) (Finset.mem_univ (j, k))
    have h2 : Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D c q.1 q.2)) =
        f670928 D S.w579066 c * n746359 S.w579066 c ^ 2 := by
      rw [f670928, div_mul_cancel₀ _ (pow_ne_zero _ (by rw [hnA]; exact hnz))]
    rw [h2, hep, hnA] at h1
    exact h1
  have h2 : S.w579066 (2 : F) < 1 := by simpa using S.small
  have he : ∀ i, S.w579066 (S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) ≤ S.w579066 2 * n746359 S.w579066 a := by
    intro i
    have := hφ (c i)
    rw [w144612 i] at this
    simpa using this
  have w220495 : ∀ i j k, S.w579066 ((S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) * v132842 D c j k) ≤
      S.w579066 2 * n746359 S.w579066 a * (f670928 D S.w579066 a * n746359 S.w579066 a ^ 2) := by
    intro i j k
    rw [map_mul]
    exact mul_le_mul' (he i) (w618899 j k)
  have hdiff : S.w579066 (m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) ≤
      S.w579066 4 * (S.w579066 2 * n746359 S.w579066 a * (f670928 D S.w579066 a * n746359 S.w579066 a ^ 2)) := by
    rw [w944649 D (S.δ d) S.δ0 c φ, map_mul]
    refine mul_le_mul' le_rfl ?_
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (w220495 1 2 3) (w220495 2 1 3)) (w220495 3 1 2)
  set y := g ^ 2 * a 0 ^ 3 with hy
  have hwy : S.w579066 y = f670928 D S.w579066 a ^ 2 * n746359 S.w579066 a ^ 3 := by
    rw [hy, map_mul, map_pow, map_pow, hF.1, w121756]
  have hy0 : S.w579066 y ≠ 0 := by
    rw [hwy]; exact mul_ne_zero (pow_ne_zero _ w973078) (pow_ne_zero _ hnz)
  have w376869 : S.w579066 (8 : F) = S.w579066 4 * S.w579066 2 := by rw [← map_mul]; norm_num
  have w820765 : S.w579066 (8 : F) < 1 := by
    have e : (8 : F) = 2 ^ 3 := by norm_num
    rw [e, map_pow]
    exact pow_lt_one₀ zero_le h2 (by norm_num)
  have w262220 : S.w579066 (g * (m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0)) < S.w579066 y := by
    rw [map_mul, hF.1]
    calc f670928 D S.w579066 a * S.w579066 (m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0)
        ≤ f670928 D S.w579066 a * (S.w579066 4 * (S.w579066 2 * n746359 S.w579066 a * (f670928 D S.w579066 a * n746359 S.w579066 a ^ 2))) :=
          mul_le_mul' le_rfl hdiff
      _ = S.w579066 (8 : F) * S.w579066 y := by
          rw [w376869, hwy]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ < S.w579066 y := mul_lt_of_lt_one_left (zero_lt_iff.mpr hy0) w820765
  have hnd : S.w d (a 0) = n746359 (S.w d) a := w830041 S a hO d 0
  have w435190 : n746359 (S.w d) a ≠ 0 := by rw [← hnd]; simpa using hs.ne 0
  have w221876 : f670928 D S.w579066 a ^ 2 * n746359 (S.w d) a ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ w973078) (pow_ne_zero _ w435190)
  by_cases hx : g * (m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) = 0
  · rw [hx, map_zero]; exact zero_lt_iff.mpr w221876
  apply w520723 w221876
  rw [S.size]
  have hl := w674252 (by simpa using hx) hy0 (by rw [S.w342915, S.w342915]) w262220
  have hlg : w553964 (n746359 (S.w d) a) = w553964 (n746359 S.w579066 a) := by rw [← hnd, ← w121756 0, S.size]
  rw [hwy, w230227 (pow_ne_zero _ w973078) (pow_ne_zero _ hnz),
    w801111 hnz, ← hlg, ← w801111 w435190,
    ← w230227 (pow_ne_zero _ w973078) (pow_ne_zero _ w435190)] at hl
  exact hl

theorem w612506 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a) (hC : ∀ d q, ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1)
    (hF : S.w579066 (v132842 D a 1 3 / (a 1 * a 3)) = f670928 D S.w579066 a ∧ S.w579066 (v132842 D a 2 3 / (a 2 * a 3)) = f670928 D S.w579066 a ∧ S.w579066 ((v132842 D a 1 3 / (a 1 * a 3)) - (v132842 D a 2 3 / (a 2 * a 3))) = f670928 D S.w579066 a)
    (hE : ∀ d, f670928 D (S.w d) a = max (S.w d (v132842 D a 1 3 / (a 1 * a 3))) (S.w d (v132842 D a 2 3 / (a 2 * a 3))))
    (hM2 : ∀ s k, S.w579066 (m768693 D S.δ0 (v157470 a (algebraMap K F z) (2, s)) k - (m768693 D S.δ0 a 0 + a 0 ^ 3 * (v132842 D a 1 3 / (a 1 * a 3)))) <
      f670928 D S.w579066 a * n746359 S.w579066 a ^ 3)
    (hK : ∀ d s, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (2, s)) →
      S.w d (v132842 D a 1 3 / (a 1 * a 3) * m768693 D (S.δ d) (v157470 a (algebraMap K F z) (2, s)) 0) ≤
        f670928 D S.w579066 a ^ 2 * n746359 (S.w d) a ^ 3)
    (hK' : ∀ d s, S.w d (v132842 D a 1 3 / (a 1 * a 3) * (m768693 D (S.δ d) (v157470 a (algebraMap K F z) (2, s)) 0 -
      m768693 D S.δ0 (v157470 a (algebraMap K F z) (2, s)) 0)) < f670928 D S.w579066 a ^ 2 * n746359 (S.w d) a ^ 3) :
    ∀ d s, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (2, s)) →
      S.w d (v132842 D a 1 3 / (a 1 * a 3) * (m768693 D S.δ0 a 0 / a 0 ^ 3 + v132842 D a 1 3 / (a 1 * a 3))) ≤
        f670928 D S.w579066 a ^ 2 := by
  intro d s hR
  set A := v132842 D a 1 3 / (a 1 * a 3) with w880115
  set c := v157470 a (algebraMap K F z) (2, s) with w215133
  have w597482 : f670928 D S.w579066 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have w121756 : ∀ i, S.w579066 (a i) = n746359 S.w579066 a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w579066 (a i))
    have hk' : n746359 S.w579066 a = S.w579066 (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have w442826 : n746359 S.w579066 a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le (hO 0 0))
  have ha0 : a 0 ≠ 0 := fun h => w442826 (by rw [← w121756 0, h, map_zero])
  have w579870 : S.w d (a 0) = n746359 (S.w d) a := w830041 S a hO d 0
  have w365202 : n746359 (S.w d) a ≠ 0 := by rw [← w579870]; simpa using ha0
  have h1 : S.w d (A * m768693 D S.δ0 c 0) ≤ f670928 D S.w579066 a ^ 2 * n746359 (S.w d) a ^ 3 := by
    have e : A * m768693 D S.δ0 c 0 =
        A * m768693 D (S.δ d) c 0 - A * (m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (hK d s hR) (le_of_lt (hK' d s)))
  have h2 : S.w d (A * (m768693 D S.δ0 c 0 - (m768693 D S.δ0 a 0 + a 0 ^ 3 * A))) <
      f670928 D S.w579066 a ^ 2 * n746359 (S.w d) a ^ 3 := by
    have hw0 : S.w579066 (A * (m768693 D S.δ0 c 0 - (m768693 D S.δ0 a 0 + a 0 ^ 3 * A))) <
        f670928 D S.w579066 a ^ 2 * n746359 S.w579066 a ^ 3 := by
      rw [map_mul, hF.1]
      calc f670928 D S.w579066 a * S.w579066 (m768693 D S.δ0 c 0 - (m768693 D S.δ0 a 0 + a 0 ^ 3 * A))
          < f670928 D S.w579066 a * (f670928 D S.w579066 a * n746359 S.w579066 a ^ 3) :=
            mul_lt_mul_of_pos_left (hM2 s 0) (zero_lt_iff.mpr w597482)
        _ = f670928 D S.w579066 a ^ 2 * n746359 S.w579066 a ^ 3 := by rw [← mul_assoc, ← sq]
    obtain ⟨κ, hκ⟩ := S.scale A
    have w336326 : S.w579066 (algebraMap K F κ) = f670928 D S.w579066 a := hκ.symm.trans hF.1
    have w296174 : algebraMap K F κ ≠ 0 := fun h => w597482 (by rw [← w336326, h, map_zero])
    have w958848 : S.w d (algebraMap K F κ) = f670928 D S.w579066 a := by
      rw [← w336326]
      exact w494901 (by simpa using w296174) (by simpa using w296174) (S.size _ _)
        (by rw [S.const, S.w342915])
    have w701250 : algebraMap K F κ ^ 2 * a 0 ^ 3 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ w296174) (pow_ne_zero _ ha0)
    have w426862 : S.w d (algebraMap K F κ ^ 2 * a 0 ^ 3) = f670928 D S.w579066 a ^ 2 * n746359 (S.w d) a ^ 3 := by
      rw [map_mul, map_pow, map_pow, w958848, w579870]
    have w076856 : S.w579066 (algebraMap K F κ ^ 2 * a 0 ^ 3) = f670928 D S.w579066 a ^ 2 * n746359 S.w579066 a ^ 3 := by
      rw [map_mul, map_pow, map_pow, w336326, w121756 0]
    rw [← w426862]
    by_cases w333658 : A * (m768693 D S.δ0 c 0 - (m768693 D S.δ0 a 0 + a 0 ^ 3 * A)) = 0
    · rw [w333658, map_zero]; exact zero_lt_iff.mpr (by simpa using w701250)
    apply w520723 (by simpa using w701250)
    rw [S.size, S.size]
    exact w674252 (by simpa using w333658) (by simpa using w701250) (by rw [S.w342915, S.w342915])
      (w076856 ▸ hw0)
  have h3 : S.w d (A * (m768693 D S.δ0 a 0 + a 0 ^ 3 * A)) ≤ f670928 D S.w579066 a ^ 2 * n746359 (S.w d) a ^ 3 := by
    have e : A * (m768693 D S.δ0 a 0 + a 0 ^ 3 * A) =
        A * m768693 D S.δ0 c 0 - A * (m768693 D S.δ0 c 0 - (m768693 D S.δ0 a 0 + a 0 ^ 3 * A)) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le h1 (le_of_lt h2))
  have e : A * (m768693 D S.δ0 a 0 / a 0 ^ 3 + A) = A * (m768693 D S.δ0 a 0 + a 0 ^ 3 * A) / a 0 ^ 3 := by
    field_simp
  rw [e, map_div₀, map_pow, w579870]
  exact (div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ w365202))).mpr h3

theorem w932831 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    w553964 (γ * γ') = w553964 γ + w553964 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul]
  rfl

theorem w586106 : w553964 (1 : Γ) = 0 := by
  have h := w932831 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
  rw [mul_one] at h
  linarith

theorem w593611 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a) (hC : ∀ d q, ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1)
    (hF : S.w579066 (v132842 D a 1 3 / (a 1 * a 3)) = f670928 D S.w579066 a ∧ S.w579066 (v132842 D a 2 3 / (a 2 * a 3)) = f670928 D S.w579066 a ∧ S.w579066 ((v132842 D a 1 3 / (a 1 * a 3)) - (v132842 D a 2 3 / (a 2 * a 3))) = f670928 D S.w579066 a)
    (hE : ∀ d, f670928 D (S.w d) a = max (S.w d (v132842 D a 1 3 / (a 1 * a 3))) (S.w d (v132842 D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (2, s)) →
      S.w d (v132842 D a 1 3 / (a 1 * a 3) - v132842 D a 2 3 / (a 2 * a 3)) *
          max (S.w d (v132842 D a 1 3 / (a 1 * a 3))) (S.w d (v132842 D a 2 3 / (a 2 * a 3))) ≤ f670928 D S.w579066 a ^ 2 ∧
        S.w d 2 * max (S.w d (v132842 D a 1 3 / (a 1 * a 3))) (S.w d (v132842 D a 2 3 / (a 2 * a 3))) ^ 2 <
          f670928 D S.w579066 a ^ 2 := by
  intro d s hR
  have hY : f670928 D S.w579066 a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have ht' := w830041 S a hO d
  have hu := w454449 (S.w d) z hz
  have h2 : S.w d 2 < 1 := by
    by_cases w739633 : S.w d (2 : F) = 0
    · rw [w739633]; exact zero_lt_one
    have h0 : S.w579066 (2 : F) < 1 := by simpa using S.small
    have w376289 : (2 : F) ≠ 0 := fun h => w739633 (by rw [h, map_zero])
    apply w520723 one_ne_zero
    rw [S.size]
    have := w674252 (γ := S.w579066 (2 : F)) (γ' := S.w579066 1) (by simpa using w376289)
      (by simp) (by rw [S.w342915, S.w342915]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w430140 := (w436837 K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs (2, s)).2 hR
  have hb := ht.1.2.2.2 d
  rw [w430140.1, hB] at hb
  have hz2 : (o153732 D (S.w d) (v157470 a (algebraMap K F z) (2, s)) *
      f670928 D (S.w d) (v157470 a (algebraMap K F z) (2, s))) ^ 2 ≤
      w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (2, s)) := by
    unfold w211410
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hnn : o153732 D (S.w d) (v157470 a (algebraMap K F z) (2, s)) *
      f670928 D (S.w d) (v157470 a (algebraMap K F z) (2, s)) ≤ f670928 D S.w579066 a ^ 2 := by
    have h4 : (o153732 D (S.w d) (v157470 a (algebraMap K F z) (2, s)) *
        f670928 D (S.w d) (v157470 a (algebraMap K F z) (2, s))) ^ 2 ≤ (f670928 D S.w579066 a ^ 2) ^ 2 := by
      rw [← pow_mul]; exact le_trans hz2 hb
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h4
  have w112245 := w376264 D (S.w d) a z (n746359 (S.w d) a) hu ht' (2, s)
  have w713276 := hs.ne
  have e : v132842 D a 1 3 / (a 1 * a 3) - v132842 D a 2 3 / (a 2 * a 3) = v132842 D a 1 2 / (a 1 * a 2) := by
    have h1 := w713276 1
    have h2' := w713276 2
    have h3 := w713276 3
    simp only [v132842]
    field_simp
    ring
  have hAC : S.w d (v132842 D a 1 3 / (a 1 * a 3) - v132842 D a 2 3 / (a 2 * a 3)) ≤
      o153732 D (S.w d) (v157470 a (algebraMap K F z) (2, s)) := by
    rw [e, map_div₀, map_mul, ht', ht', ← sq]
    simpa using w112245
  have hep : f670928 D (S.w d) (v157470 a (algebraMap K F z) (2, s)) =
      max (S.w d (v132842 D a 1 3 / (a 1 * a 3))) (S.w d (v132842 D a 2 3 / (a 2 * a 3))) := by
    rw [(w846355 D (S.w d) a z hu (2, s)).2, hE d]
  constructor
  · rw [← hep]
    exact le_trans (mul_le_mul_left hAC _) hnn
  · set M := max (S.w d (v132842 D a 1 3 / (a 1 * a 3))) (S.w d (v132842 D a 2 3 / (a 2 * a 3))) with w357003
    have w671926 : v132842 D a 1 3 / (a 1 * a 3) ≠ 0 := by
      intro h0; apply hY; rw [← hF.1, h0, map_zero]
    have w646646 : M ≠ 0 := by
      intro h0
      have : S.w d (v132842 D a 1 3 / (a 1 * a 3)) ≤ 0 := h0 ▸ le_max_left _ _
      exact w671926 ((S.w d).zero_iff.mp (le_antisymm this zero_le))
    have w138088 : w553964 M = w553964 (f670928 D S.w579066 a) := by
      rcases max_choice (S.w d (v132842 D a 1 3 / (a 1 * a 3))) (S.w d (v132842 D a 2 3 / (a 2 * a 3)))
        with h | h
      · rw [w357003, h, S.size, hF.1]
      · rw [w357003, h, S.size, hF.2.1]
    by_cases w739633 : (2 : F) = 0
    · rw [w739633, map_zero, zero_mul]
      exact zero_lt_iff.mpr (pow_ne_zero 2 hY)
    have w503105 : S.w d (2 : F) ≠ 0 := by simpa using w739633
    have w667311 : w553964 (S.w d 2) < 0 := by
      rw [S.size, ← w586106]
      have h0 : S.w579066 (2 : F) < 1 := by simpa using S.small
      have := w674252 (γ := S.w579066 (2 : F)) (γ' := S.w579066 1) (by simpa using w739633)
        (by simp) (by rw [S.w342915, S.w342915]) (by simpa using h0)
      simpa using this
    apply w520723 (pow_ne_zero 2 hY)
    rw [sq, sq, w932831 w503105 (mul_ne_zero w646646 w646646),
      w932831 w646646 w646646, w932831 hY hY, w138088]
    linarith

theorem w922194 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) :
    ∃ g : F, f670928 D S.w579066 a ^ 2 = S.w579066 g := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2))
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.w579066 (a i))
  have hk' : n746359 S.w579066 a = S.w579066 (a k) := hk
  refine ⟨(v132842 D a q.1 q.2 / a k ^ 2) ^ 2, ?_⟩
  have he : f670928 D S.w579066 a = S.w579066 (v132842 D a q.1 q.2) / n746359 S.w579066 a ^ 2 := by
    unfold f670928; rw [hq]
  rw [he, hk', map_pow, map_div₀, map_pow]

theorem w976936 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (a : Fin 4 → F)
    (hN : S.w579066 ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (v132842 D a 1 3 / (a 1 * a 3)) * (v132842 D a 2 3 / (a 2 * a 3))) < f670928 D S.w579066 a ^ 2) :
    ∀ d, S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (v132842 D a 1 3 / (a 1 * a 3)) * (v132842 D a 2 3 / (a 2 * a 3))) <
      f670928 D S.w579066 a ^ 2 := by
  intro d
  obtain ⟨g, hg⟩ := w922194 S a
  have hpos : 0 < f670928 D S.w579066 a ^ 2 := lt_of_le_of_lt zero_le hN
  have hg0 : S.w579066 g ≠ 0 := by rw [← hg]; exact ne_of_gt hpos
  by_cases hx : (m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 +
      (v132842 D a 1 3 / (a 1 * a 3)) * (v132842 D a 2 3 / (a 2 * a 3)) = 0
  · rw [hx, map_zero]; exact hpos
  rw [hg] at hN ⊢
  apply w520723 hg0
  rw [S.size]
  exact w674252 (by simpa using hx) hg0 (by rw [S.w342915, S.w342915]) hN

theorem w663449 {F : Type} [Field F] (w : Valuation F Γ) (A C N : F) (e : Γ)
    (hAN : w (A * (N + A)) ≤ e ^ 2) (hAC : w (A - C) * max (w A) (w C) ≤ e ^ 2)
    (w827094 : w (N ^ 2 + A * C) < e ^ 2) (h2 : w 2 * max (w A) (w C) ^ 2 < e ^ 2) :
    w (N * (N - A)) ≤ e ^ 2 ∧ w (N * (N - C)) ≤ e ^ 2 := by
  set v := max (w A) (w C) with w826706
  have w689217 : ∀ x y z : F, w (x - y - z) ≤ max (max (w x) (w y)) (w z) := fun x y z =>
    le_trans (w.map_sub _ _) (max_le_max (w.map_sub _ _) le_rfl)
  by_cases w573381 : v ≤ e
  · have ha : w A ≤ e := le_trans (le_max_left _ _) w573381
    have hc : w C ≤ e := le_trans (le_max_right _ _) w573381
    have w512926 : w (A * C) ≤ e ^ 2 := by
      rw [w.map_mul, sq]; exact mul_le_mul' ha hc
    have hN2 : w N ^ 2 ≤ e ^ 2 := by
      have h : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
      rw [← w.map_pow, h]
      exact le_trans (w.map_sub _ _) (max_le w827094.le w512926)
    have hn : w N ≤ e := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hN2
    constructor
    · rw [w.map_mul, sq]
      exact mul_le_mul' hn (le_trans (w.map_sub _ _) (max_le hn ha))
    · rw [w.map_mul, sq]
      exact mul_le_mul' hn (le_trans (w.map_sub _ _) (max_le hn hc))
  · have hv' : e < v := lt_of_not_ge w573381
    have hE : e ^ 2 < v ^ 2 := pow_lt_pow_left₀ hv' zero_le two_ne_zero
    have hsub : w (A - C) < v := by
      by_contra h
      rw [not_lt] at h
      have : v * v ≤ e ^ 2 := le_trans (mul_le_mul_of_nonneg_right h zero_le) hAC
      rw [← sq] at this
      exact absurd hE (not_lt.2 this)
    have hac : w A = v ∧ w C = v := by
      rcases lt_trichotomy (w A) (w C) with h | h | h
      · have h1 : w (A - C) = w C := w.map_sub_eq_of_lt_right h
        have h2 : v = w C := max_eq_right h.le
        rw [h1, ← h2] at hsub; exact absurd hsub (lt_irrefl _)
      · exact ⟨by rw [w826706, h, max_self], by rw [w826706, h, max_self]⟩
      · have h1 : w (A - C) = w A := w.map_sub_eq_of_lt_left h
        have h2 : v = w A := max_eq_left h.le
        rw [h1, ← h2] at hsub; exact absurd hsub (lt_irrefl _)
    obtain ⟨ha, hc⟩ := hac
    have w149746 : w (A * C) = v ^ 2 := by rw [w.map_mul, ha, hc, sq]
    have hN2 : w N ^ 2 = v ^ 2 := by
      have h : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
      rw [← w.map_pow, h, w.map_sub_eq_of_lt_right (by rw [w149746]; exact lt_trans w827094 hE), w149746]
    have hN : w N = v := le_antisymm
      ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hN2.le)
      ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hN2.ge)
    have w631487 : w (N * (N + A)) ≤ e ^ 2 := by
      rw [w.map_mul, hN, ← ha, ← w.map_mul]; exact hAN
    have h2' : ∀ X : F, w X = v → w (2 * N * X) < e ^ 2 := by
      intro X hX
      rw [w.map_mul, w.map_mul, hN, hX, mul_assoc, ← sq]; exact h2
    constructor
    · have h : N * (N - A) = N * (N + A) - 2 * N * A := by ring
      rw [h]
      exact le_trans (w.map_sub _ _) (max_le w631487 (h2' A ha).le)
    · have h : N * (N - C) = N * (N + A) - N * (A - C) - 2 * N * C := by ring
      have hm : w (N * (A - C)) ≤ e ^ 2 := by
        rw [w.map_mul, hN, mul_comm]; exact hAC
      rw [h]
      exact le_trans (w689217 _ _ _) (max_le (max_le w631487 hm) (h2' C hc).le)

end w993310

theorem w734948 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a) (hC : ∀ d q, ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1)
    (hN : S.w579066 ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (v132842 D a 1 3 / (a 1 * a 3)) * (v132842 D a 2 3 / (a 2 * a 3))) < f670928 D S.w579066 a ^ 2)
    (hM2 : ∀ s k, S.w579066 (m768693 D S.δ0 (v157470 a (algebraMap K F z) (2, s)) k - (m768693 D S.δ0 a 0 + a 0 ^ 3 * (v132842 D a 1 3 / (a 1 * a 3)))) <
      f670928 D S.w579066 a * n746359 S.w579066 a ^ 3)
    (hF : S.w579066 (v132842 D a 1 3 / (a 1 * a 3)) = f670928 D S.w579066 a ∧ S.w579066 (v132842 D a 2 3 / (a 2 * a 3)) = f670928 D S.w579066 a ∧ S.w579066 ((v132842 D a 1 3 / (a 1 * a 3)) - (v132842 D a 2 3 / (a 2 * a 3))) = f670928 D S.w579066 a)
    (hE : ∀ d, f670928 D (S.w d) a = max (S.w d (v132842 D a 1 3 / (a 1 * a 3))) (S.w d (v132842 D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (2, s)) → S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (v132842 D a 1 3 / (a 1 * a 3)))) ≤ f670928 D S.w579066 a ^ 2 ∧ S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (v132842 D a 2 3 / (a 2 * a 3)))) ≤ f670928 D S.w579066 a ^ 2 := by
  intro d s hR
  obtain ⟨h1, h2⟩ := w993310.w593611 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB
    hO hC hF hE d s hR
  exact w993310.w663449 (S.w d) _ _ _ _
    (w993310.w612506 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO hC hF hE hM2
      (w993310.w049088 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO hC hF hE)
      (w993310.w233517 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO hC hF hE)
      d s hR)
    h1 (w993310.w976936 S a hN d) h2

theorem w145484 {x y : Γ} (h : x ^ 2 = y ^ 2) : x = y :=
  (pow_left_strictMonoOn₀ (M₀ := Γ) two_ne_zero).injOn (by simp) (by simp) h

theorem w293073 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : w553964 γ < w553964 γ') :
    γ < γ' := by
  rw [w114375 h, w114375 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem w283094 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) {g h : F} (hh : h ≠ 0)
    (hlt : S.w579066 g < S.w579066 h) (d : S.Dir) : S.w d g < S.w d h := by
  have hd : S.w d h ≠ 0 := (S.w d).ne_zero_iff.mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact lt_of_le_of_ne zero_le' (Ne.symm hd)
  have h0 : S.w579066 h ≠ 0 := S.w579066.ne_zero_iff.mpr hh
  have w586492 : S.w579066 g ≠ 0 := S.w579066.ne_zero_iff.mpr hg
  have hl : w553964 (S.w579066 g) < w553964 (S.w579066 h) := by
    by_contra H
    rcases (not_lt.mp H).lt_or_eq with H | H
    · exact absurd hlt (not_lt.mpr (w293073 h0 w586492 H).le)
    · exact absurd hlt (by rw [w494901 h0 w586492 H (by rw [S.w342915, S.w342915])]; exact lt_irrefl _)
  exact w293073 ((S.w d).ne_zero_iff.mpr hg) hd
    (by rw [S.size, S.size]; exact hl)

theorem w303613 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) {g : F} (hg : g ≠ 0)
    (hle : ∀ d, S.w d g ≤ S.w579066 g) (d : S.Dir) : S.w d g = S.w579066 g :=
  w876535 S (S.w579066 g) (S.w579066.ne_zero_iff.mpr hg) (S.w342915 g) (fun d => S.w d g)
    (fun d => (S.w d).ne_zero_iff.mpr hg) hle (fun d => S.size d g) g hg rfl
    (fun _ => le_rfl) d

theorem w403164 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1)
    {x : F} {b : Γ} (hb : 0 < b) (hx : v x ≤ b) : v (2 * x) < b := by
  rw [map_mul]
  calc v 2 * v x ≤ v 2 * b := mul_le_mul_of_nonneg_left hx zero_le'
    _ < 1 * b := mul_lt_mul_of_pos_right h2 hb
    _ = b := one_mul b

theorem w565734 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1)
    {N X Y : F} {e : Γ} (he : 0 < e) (hX : v X = e) (hY : v Y = e) (hXY : v (X - Y) = e)
    (hN : v (N ^ 2 + X * Y) < e ^ 2) (hNe : v N = e) : v (Y + N) = e := by
  have hle : v (Y + N) ≤ e := (Valuation.map_add _ _ _).trans (by rw [hY, hNe, max_self])
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have w381300 : v (N - Y) ≤ e := (Valuation.map_sub _ _ _).trans (by rw [hY, hNe, max_self])
  have w728137 : v ((Y + N) * (N - Y)) < e ^ 2 := by
    rw [map_mul, sq]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt w381300 zero_le' he
  have w759487 : Y * (Y + X) = (N ^ 2 + X * Y) - (Y + N) * (N - Y) := by ring
  have w387345 : v (Y * (Y + X)) < e ^ 2 := by
    rw [w759487]; exact Valuation.map_sub_lt _ hN w728137
  have hYX : v (Y + X) < e := by
    by_contra H
    rw [map_mul, hY, sq] at w387345
    exact absurd w387345 (not_lt.mpr (mul_le_mul_of_nonneg_left (not_lt.mp H) zero_le'))
  have w944724 : X - Y = (Y + X) - 2 * Y := by ring
  have : v (X - Y) < e := by
    rw [w944724]; exact Valuation.map_sub_lt _ hYX (w403164 v h2 he hY.le)
  rw [hXY] at this
  exact lt_irrefl _ this

theorem w365489 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1)
    {N A C : F} {e : Γ} (hA : v A = e) (hC : v C = e) (hAC : v (A - C) = e)
    (hN : v (N ^ 2 + A * C) < e ^ 2) :
    v N = e ∧ v (N * (N - A)) = e ^ 2 ∧ v (N * (N - C)) = e ^ 2 ∧
      v (N * (N - A) + N * (N - C)) = e ^ 2 ∧ v (N ^ 2 * (N ^ 2 - A * C)) < e ^ 4 := by
  have he : e ≠ 0 := by
    rintro rfl
    simp at hN
  have he0 : 0 < e := lt_of_le_of_ne zero_le' (Ne.symm he)
  have w441559 : 0 < e ^ 2 := pow_pos he0 2
  have w549121 : v (A * C) = e ^ 2 := by rw [map_mul, hA, hC, sq]
  have hN2 : v (N ^ 2) = e ^ 2 := by
    have w759487 : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
    rw [w759487, Valuation.map_sub_eq_of_lt_right _ (by rw [w549121]; exact hN), w549121]
  have hNe : v N = e := w145484 (by rw [← map_pow, hN2])
  have w226095 : v (C + N) = e := w565734 v h2 he0 hA hC hAC hN hNe
  have hAN : v (A + N) = e := by
    refine w565734 v h2 he0 hC hA ?_ (by rw [mul_comm]; exact hN) hNe
    rw [Valuation.map_sub_swap]; exact hAC
  have hs1 : v (N * (N - A)) = e ^ 2 := by
    have w759487 : N * (N - A) = (N ^ 2 + A * C) - A * (C + N) := by ring
    have w573381 : v (A * (C + N)) = e ^ 2 := by rw [map_mul, hA, w226095, sq]
    rw [w759487, Valuation.map_sub_eq_of_lt_right _ (by rw [w573381]; exact hN), w573381]
  have w344415 : v (N * (N - C)) = e ^ 2 := by
    have w759487 : N * (N - C) = (N ^ 2 + A * C) - C * (A + N) := by ring
    have w573381 : v (C * (A + N)) = e ^ 2 := by rw [map_mul, hC, hAN, sq]
    rw [w759487, Valuation.map_sub_eq_of_lt_right _ (by rw [w573381]; exact hN), w573381]
  have ht : v (N * (N - A) + N * (N - C)) = e ^ 2 := by
    have w759487 : N * (N - A) + N * (N - C) = N * ((A - C) + 2 * (N - A)) := by ring
    have w631487 : v (N - A) ≤ e := (Valuation.map_sub _ _ _).trans (by rw [hA, hNe, max_self])
    rw [w759487, map_mul, Valuation.map_add_eq_of_lt_left _
      (by rw [hAC]; exact w403164 v h2 he0 w631487), hNe, hAC, sq]
  have w387345 : v (N ^ 2 - A * C) < e ^ 2 := by
    have w759487 : N ^ 2 - A * C = (N ^ 2 + A * C) - 2 * (A * C) := by ring
    rw [w759487]
    exact Valuation.map_sub_lt _ hN (w403164 v h2 w441559 w549121.le)
  refine ⟨hNe, hs1, w344415, ht, ?_⟩
  rw [map_mul, hN2, show e ^ 4 = e ^ 2 * e ^ 2 by rw [← pow_add]]
  exact mul_lt_mul_of_pos_left w387345 w441559

theorem w853193 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (h2 : S.w579066 2 < 1) {N A C : F} {e : Γ}
    (hA : S.w579066 A = e) (hC : S.w579066 C = e) (hAC : S.w579066 (A - C) = e)
    (hN : S.w579066 (N ^ 2 + A * C) < e ^ 2)
    (hS : ∀ d, S.w d (N * (N - A)) ≤ e ^ 2 ∧ S.w d (N * (N - C)) ≤ e ^ 2) (d : S.Dir) :
    S.w d A = e ∧ S.w d C = e ∧ S.w d (A - C) = e := by
  obtain ⟨hNe, h1, h2', ht, w387345⟩ := w365489 S.w579066 h2 hA hC hAC hN
  have he : e ≠ 0 := by
    rintro rfl
    simp at hN
  have he0 : 0 < e := lt_of_le_of_ne zero_le' (Ne.symm he)
  have w595136 : N ≠ 0 := S.w579066.ne_zero_iff.mp (by rw [hNe]; exact he)
  have w713276 : ∀ {g : F}, S.w579066 g = e ^ 2 → g ≠ 0 := fun hg =>
    S.w579066.ne_zero_iff.mp (by rw [hg]; exact pow_ne_zero 2 he)
  have hs1 : ∀ d, S.w d (N * (N - A)) = e ^ 2 := fun d => by
    rw [← h1]; exact w303613 S (w713276 h1) (fun d => by rw [h1]; exact (hS d).1) d
  have w344415 : ∀ d, S.w d (N * (N - C)) = e ^ 2 := fun d => by
    rw [← h2']; exact w303613 S (w713276 h2') (fun d => by rw [h2']; exact (hS d).2) d
  have hst : ∀ d, S.w d (N * (N - A) + N * (N - C)) = e ^ 2 := fun d => by
    rw [← ht]
    refine w303613 S (w713276 ht) (fun d => ?_) d
    rw [ht]
    exact (Valuation.map_add _ _ _).trans (by rw [hs1, w344415, max_self])
  have hpr : ∀ d, S.w d (N * (N - A) * (N * (N - C))) = e ^ 4 := fun d => by
    rw [map_mul, hs1, w344415, ← pow_add]
  have w070265 : ∀ d, S.w d N = e := fun d => by
    have hlt : S.w d (N ^ 2 * (N ^ 2 - A * C)) < S.w d (N * (N - A) * (N * (N - C))) :=
      w283094 S (w713276 h1 |> fun h => mul_ne_zero h (w713276 h2'))
        (by rw [map_mul S.w579066 (N * (N - A)), h1, h2', ← pow_add]; exact w387345) d
    have w759487 : (N * (N - A) + N * (N - C)) * N ^ 2 =
        N * (N - A) * (N * (N - C)) + N ^ 2 * (N ^ 2 - A * C) := by ring
    have w573381 := congrArg (S.w d) w759487
    rw [Valuation.map_add_eq_of_lt_left _ hlt, hpr, map_mul, hst,
      show e ^ 4 = e ^ 2 * e ^ 2 by rw [← pow_add]] at w573381
    exact w145484 (by rw [← map_pow]; exact mul_left_cancel₀ (pow_ne_zero 2 he) w573381)
  have hq : ∀ d {s : F}, S.w d s ≤ e ^ 2 → S.w d (s * N⁻¹) ≤ e := fun d s hs => by
    rw [map_mul, map_inv₀, w070265]
    calc S.w d s * e⁻¹ ≤ e ^ 2 * e⁻¹ := mul_le_mul_of_nonneg_right hs zero_le'
      _ = e := by rw [sq, mul_assoc, mul_inv_cancel₀ he, mul_one]
  have w010422 : ∀ d, S.w d A ≤ S.w579066 A := fun d => by
    have w759487 : A = N - N * (N - A) * N⁻¹ := by field_simp; ring
    rw [hA, w759487]
    exact (Valuation.map_sub _ _ _).trans (max_le (w070265 d).le (hq d (hs1 d).le))
  have w579527 : ∀ d, S.w d C ≤ S.w579066 C := fun d => by
    have w759487 : C = N - N * (N - C) * N⁻¹ := by field_simp; ring
    rw [hC, w759487]
    exact (Valuation.map_sub _ _ _).trans (max_le (w070265 d).le (hq d (w344415 d).le))
  have w348618 : ∀ d, S.w d (A - C) ≤ S.w579066 (A - C) := fun d => by
    have w759487 : A - C = (N * (N - C) - N * (N - A)) * N⁻¹ := by field_simp; ring
    rw [hAC, w759487]
    exact hq d ((Valuation.map_sub _ _ _).trans (by rw [hs1, w344415, max_self]))
  have n0 : ∀ {g : F}, S.w579066 g = e → g ≠ 0 := fun hg =>
    S.w579066.ne_zero_iff.mp (by rw [hg]; exact he)
  exact ⟨(w303613 S (n0 hA) w010422 d).trans hA,
    (w303613 S (n0 hC) w579527 d).trans hC,
    (w303613 S (n0 hAC) w348618 d).trans hAC⟩

theorem w045876 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a) (hC : ∀ d q, ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1)
    (hN : S.w579066 ((m768693 D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (v132842 D a 1 3 / (a 1 * a 3)) * (v132842 D a 2 3 / (a 2 * a 3))) < f670928 D S.w579066 a ^ 2)
    (hF : S.w579066 (v132842 D a 1 3 / (a 1 * a 3)) = f670928 D S.w579066 a ∧ S.w579066 (v132842 D a 2 3 / (a 2 * a 3)) = f670928 D S.w579066 a ∧ S.w579066 ((v132842 D a 1 3 / (a 1 * a 3)) - (v132842 D a 2 3 / (a 2 * a 3))) = f670928 D S.w579066 a)
    (hS : ∀ d, S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (v132842 D a 1 3 / (a 1 * a 3)))) ≤ f670928 D S.w579066 a ^ 2 ∧ S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (v132842 D a 2 3 / (a 2 * a 3)))) ≤ f670928 D S.w579066 a ^ 2) :
    ∀ d (f : Fin 3), S.w d (![v132842 D a 2 3 / (a 2 * a 3), v132842 D a 1 3 / (a 1 * a 3), v132842 D a 1 2 / (a 1 * a 2)] f) = f670928 D S.w579066 a := by
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have hm := w853193 S h2 hF.1 hF.2.1 hF.2.2 hN hS
  have h12 : v132842 D a 1 2 / (a 1 * a 2) =
      v132842 D a 1 3 / (a 1 * a 3) - v132842 D a 2 3 / (a 2 * a 3) := by
    have := hs.ne 1
    have := hs.ne 2
    have := hs.ne 3
    simp only [v132842]
    field_simp
    ring
  intro d f
  fin_cases f
  · exact (hm d).2.1
  · exact (hm d).1
  · show S.w d (v132842 D a 1 2 / (a 1 * a 2)) = _
    rw [h12]
    exact (hm d).2.2

end w539935

theorem w672520 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a) (hC : ∀ d q, ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1) :
    ∀ d, (∀ q, ¬ w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q)) ∧ X ^ 2 ≤ f670928 D (S.w d) a ^ 4 := by
  have hN := w539935.w090419 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO hC
  have hM := w539935.w207361 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO hC
  have hM2 := w539935.w197278 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO hC hM
  have hF := w539935.w918464 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO hC hN hM hM2
  have hE := w539935.w938608 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO hC hF
  have hS : ∀ d, S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (v132842 D a 1 3 / (a 1 * a 3)))) ≤ f670928 D S.w579066 a ^ 2 ∧
      S.w d ((m768693 D S.δ0 a 0 / a 0 ^ 3) * ((m768693 D S.δ0 a 0 / a 0 ^ 3) - (v132842 D a 2 3 / (a 2 * a 3)))) ≤ f670928 D S.w579066 a ^ 2 := by
    intro d
    by_cases h : ∃ q, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q)
    · obtain ⟨⟨i, s⟩, hq⟩ := h
      by_cases hi : i = 2
      · subst hi
        exact w539935.w734948 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO hC hN hM2 hF hE d s hq
      · exact w539935.w941361 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO hC hN hM hF hE d (i, s) hi hq
    · exact w539935.w901822 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO hC d (fun q hq => h ⟨q, hq⟩)
  have hL := w539935.w045876 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO hC hN hF hS
  have hR := w504886 w436837 D S a z X hz hs ht hB hO hC hL
  exact fun d => ⟨hR d, w824501 S a _ X ht hB hO hC hR d⟩

theorem w413896 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (g : F) (hg : g ≠ 0)
    (hd : ∀ d, S.w d g ≤ S.w579066 g) :
    ∃ κ : K, S.w579066 (algebraMap K F κ) = S.w579066 g ∧ S.w579066 (g - algebraMap K F κ) < S.w579066 g := by
  obtain ⟨c, hc⟩ := S.scale g
  have hg0 : S.w579066 g ≠ 0 := by simpa using hg
  have hC : algebraMap K F c ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact hg0 hc
  have w819175 : S.w579066 (algebraMap K F c) ≠ 0 := by simpa using hC
  have w721472 : ∀ d, S.w d (algebraMap K F c) = S.w579066 (algebraMap K F c) := fun d =>
    w494901 (by simpa using hC) w819175 (S.size d _) (by rw [S.const d c, S.w342915])
  have hpos : 0 < S.w579066 (algebraMap K F c) := zero_lt_iff.mpr w819175
  obtain ⟨c', hc'⟩ := S.regular (g / algebraMap K F c) fun d => by
    rw [map_div₀, w721472, ← hc, div_le_one₀ (by rw [hc]; exact hpos)]
    exact hd d
  have h1 : S.w579066 (g / algebraMap K F c) = 1 := by
    rw [map_div₀, ← hc, div_self hg0]
  have h2 : S.w579066 (algebraMap K F c') = 1 := by
    have e : algebraMap K F c' =
        g / algebraMap K F c - (g / algebraMap K F c - algebraMap K F c') := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [h1]; exact hc'), h1]
  refine ⟨c * c', ?_, ?_⟩
  · rw [map_mul, map_mul, h2, mul_one, hc]
  · have e : g - algebraMap K F (c * c') =
        (g / algebraMap K F c - algebraMap K F c') * algebraMap K F c := by
      rw [map_mul]; field_simp
    rw [e, map_mul, hc]
    exact mul_lt_of_lt_one_left hpos hc'

theorem w195890 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (hN : n746359 S.w579066 a ≠ 0)
    (hP : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4)
    (hR : S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (hQ : S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (hd : ∀ d, S.w d ((a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4)) ≤ 1) :
    ∃ c : K, S.w579066 (algebraMap K F c) = 1 ∧ S.w579066 (algebraMap K F c - 1) = 1 ∧
      S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
        n746359 S.w579066 a ^ 4 := by
  have w880662 : n746359 S.w579066 a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have w221876 : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h; rw [h, map_zero] at hR; exact w880662 hR.symm
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
    intro h; rw [h, map_zero] at hP; exact w880662 hP.symm
  set g := (a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) with w799495
  have hg1 : S.w579066 g = 1 := by rw [w799495, map_div₀, hP, hR, div_self w880662]
  obtain ⟨κ, hκ, w374946⟩ := w413896 S g (div_ne_zero hP0 w221876)
    (fun d => by rw [hg1]; exact hd d)
  rw [hg1] at hκ w374946
  have w256002 : S.w579066 (g - 1) = 1 := by
    have e : g - 1 = -(a 1 ^ 4 - a 2 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) := by
      rw [w799495]; field_simp; ring
    rw [e, map_div₀, Valuation.map_neg, hQ, hR, div_self w880662]
  refine ⟨κ, hκ, ?_, hR, ?_⟩
  · have e : algebraMap K F κ - 1 = -(g - algebraMap K F κ) + (g - 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [Valuation.map_neg, w256002]; exact w374946),
      w256002]
  · have e : (a 0 ^ 4 - a 1 ^ 4) - algebraMap K F κ * (a 0 ^ 4 - a 2 ^ 4) =
        (g - algebraMap K F κ) * (a 0 ^ 4 - a 2 ^ 4) := by
      rw [w799495]; field_simp
    rw [e, map_mul, hR]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr w880662) w374946

theorem w741507 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (hs : w897359 D a)
    (h : ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a → S.w579066 (a j) = n746359 S.w579066 a →
      S.w579066 (v132842 D a i j / (a i * a j)) = f670928 D S.w579066 a ∧
      ∀ d, S.w d (v132842 D a i j / (a i * a j)) ≤ f670928 D S.w579066 a) :
    ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a → S.w579066 (a j) = n746359 S.w579066 a → ∃ κ : K,
      S.w579066 (algebraMap K F κ) = f670928 D S.w579066 a ∧
      S.w579066 (v132842 D a i j / (a i * a j) - algebraMap K F κ) < f670928 D S.w579066 a := by
  intro i j hij hi hj
  obtain ⟨h0, hd⟩ := h i j hij hi hj
  have w713276 : v132842 D a i j / (a i * a j) ≠ 0 :=
    div_ne_zero (hs.w727026 i j hij) (mul_ne_zero (hs.ne i) (hs.ne j))
  obtain ⟨κ, hκ, w374946⟩ := w413896 S _ w713276 (fun d => by rw [h0]; exact hd d)
  exact ⟨κ, hκ.trans h0, h0 ▸ w374946⟩

namespace w324649

theorem w899583 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h : ¬ e721402 w c < 1) : max (w (c 0)) (w (c 1)) = n746359 w c := by
  have hle : max (w (c 0)) (w (c 1)) ≤ n746359 w c :=
    max_le (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1))
  by_cases h0 : n746359 w c = 0
  · exfalso
    apply h
    simp only [e721402, h0, div_zero]
    exact zero_lt_one
  · refine le_antisymm hle ?_
    have h1 := not_lt.mp h
    unfold e721402 at h1
    exact (one_le_div₀ (zero_lt_iff.mpr h0)).mp h1

theorem w190073 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    n746359 w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  simp only [n746359]
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from by decide]
  simp [Finset.sup_insert, max_assoc]

theorem w564553 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F)
    (h : ζ ^ 8 = -1) : w ζ = 1 := by
  have w376869 : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, h, Valuation.map_neg, map_one, one_pow]
  exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp w376869

theorem w457214 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ¬ ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a) :
    (∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a) ∧
    X = f670928 D S.w579066 a ^ 2 ∧ w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a ∧
    ∀ k, w743370 D S.w579066 S.δ0 (w021641 k a) ≤ S.w579066 2 * f670928 D S.w579066 a ^ 2 := by
  set ζ := algebraMap K F z with hζ
  have hu : S.w579066 ζ = 1 :=
    w564553 S.w579066 ζ (by rw [hζ, ← map_pow, hz, map_neg, map_one])
  have hA' : ¬ ∃ q, e721402 S.w579066 (v157470 a ζ q) < 1 := fun ⟨q, hq⟩ => hA q hq
  have hq : ∀ q, max (S.w579066 (v157470 a ζ q 0)) (S.w579066 (v157470 a ζ q 1)) = n746359 S.w579066 (v157470 a ζ q) :=
    fun q => w899583 S.w579066 _ (hA q)
  have key : ∀ q, n746359 S.w579066 a ≤ max (S.w579066 (v157470 a ζ q 0)) (S.w579066 (v157470 a ζ q 1)) := by
    intro q
    rw [hq q, w190073 S.w579066 a, w190073 S.w579066 (v157470 a ζ q)]
    rcases q with ⟨i, s⟩
    simp only [max_le_iff]
    fin_cases i <;> cases s <;> simp [v157470, v992182, w002935, w023256, hu, le_max_iff]
  have hle : ∀ i j, max (S.w579066 (a i)) (S.w579066 (a j)) ≤ n746359 S.w579066 a := fun i j =>
    max_le (Finset.le_sup (f := fun i => S.w579066 (a i)) (Finset.mem_univ i))
      (Finset.le_sup (f := fun i => S.w579066 (a i)) (Finset.mem_univ j))
  have w456038 : n746359 S.w579066 a ≤ max (S.w579066 (a 0)) (S.w579066 (a 1)) := by
    simpa [v157470, v992182, w002935, w023256, hu] using key (0, false)
  have w475049 : n746359 S.w579066 a ≤ max (S.w579066 (a 2)) (S.w579066 (a 3)) := by
    simpa [v157470, v992182, w002935, w023256, hu] using key (0, true)
  have w303567 : n746359 S.w579066 a ≤ max (S.w579066 (a 0)) (S.w579066 (a 2)) := by
    simpa [v157470, v992182, w002935, w023256, hu] using key (1, false)
  have w824431 : n746359 S.w579066 a ≤ max (S.w579066 (a 1)) (S.w579066 (a 3)) := by
    simpa [v157470, v992182, w002935, w023256, hu] using key (1, true)
  have w353047 : n746359 S.w579066 a ≤ max (S.w579066 (a 0)) (S.w579066 (a 3)) := by
    simpa [v157470, v992182, w002935, w023256, hu] using key (2, false)
  have w629055 : n746359 S.w579066 a ≤ max (S.w579066 (a 2)) (S.w579066 (a 1)) := by
    simpa [v157470, v992182, w002935, w023256, hu] using key (2, true)
  have hX : X = f670928 D S.w579066 a ^ 2 :=
    (pow_left_inj₀ zero_le zero_le two_ne_zero).mp (by rw [hB, ← pow_mul])
  have hxi : w486531 D S.w579066 S.δ0 a ζ = max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) ^ 4 := by
    unfold w486531
    rw [dite_eq_right ho.1, dite_eq_right hA']
  have hmax : max (f670928 D S.w579066 a) (w874362 D S.w579066 S.δ0 a) = f670928 D S.w579066 a :=
    (pow_left_inj₀ zero_le zero_le (by norm_num : (4 : ℕ) ≠ 0)).mp (by rw [← hxi, ho.2.1, hB])
  have w841737 : v676901 D S.w579066 S.δ0 a ζ = w130820 D S.w579066 S.δ0 a := by
    unfold v676901
    rw [dite_eq_right ho.1, dite_eq_right hA']
  have hjm : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a := by
    rw [← hmax]
    exact le_max_right _ _
  have hij : ∀ i j, i ≠ j → n746359 S.w579066 a ≤ max (S.w579066 (a i)) (S.w579066 (a j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact w456038 | exact w475049 | exact w303567 | exact w824431 | exact w353047 | exact w629055
      | exact w456038.trans_eq (max_comm _ _) | exact w475049.trans_eq (max_comm _ _)
      | exact w303567.trans_eq (max_comm _ _) | exact w824431.trans_eq (max_comm _ _)
      | exact w353047.trans_eq (max_comm _ _) | exact w629055.trans_eq (max_comm _ _)
  refine ⟨fun i j h => le_antisymm (hle i j) (hij i j h), hX, hjm, fun k => ?_⟩
  calc w743370 D S.w579066 S.δ0 (w021641 k a) ≤ w130820 D S.w579066 S.δ0 a :=
          Finset.le_sup (f := fun k => w743370 D S.w579066 S.δ0 (w021641 k a)) (Finset.mem_univ k)
      _ = v676901 D S.w579066 S.δ0 a ζ := w841737.symm
      _ ≤ S.w579066 2 * X := ho.2.2
      _ = S.w579066 2 * f670928 D S.w579066 a ^ 2 := by rw [hX]

theorem w610502 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (n m h P R q g : F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))
    (hP : P = b 0 ^ 4 - b 1 ^ 4) (hR : R = b 0 ^ 4 - b 2 ^ 4) (hq : q = v132842 D b 1 3)
    (hg : g = h + P * R) (hm : b 0 ^ 7 * m = h * q - b 2 ^ 7 * n) :
    b 2 ^ 6 * (n * R + P * (b 2 * q)) ^ 2 =
      2 * (-(b 2 ^ 10 * b 0 ^ 4 * n ^ 2) + b 2 ^ 6 * n * R * P * (b 2 * q) +
        h * q * b 2 ^ 7 * n + P * R * g * q ^ 2 + q ^ 2 * P * b 0 ^ 4 * (P * b 2 ^ 4 - b 0 ^ 8)) -
      q ^ 2 * g ^ 2 + b 0 ^ 8 * b 2 ^ 6 * (n ^ 2 + b 2 * q * (b 1 * v132842 D b 2 3)) +
      b 0 ^ 14 * (m ^ 2 + b 3 * b 0 * v132842 D b 3 1 * v132842 D b 0 1) := by
  have e1 : b 0 ^ 14 * m ^ 2 = (h * q - b 2 ^ 7 * n) ^ 2 := by rw [← hm]; ring
  rw [show b 0 ^ 14 * (m ^ 2 + b 3 * b 0 * v132842 D b 3 1 * v132842 D b 0 1) =
    b 0 ^ 14 * m ^ 2 + b 0 ^ 14 * (b 3 * b 0 * v132842 D b 3 1 * v132842 D b 0 1) by ring, e1]
  subst hP hR hq hg
  simp only [v132842]
  linear_combination
    (b 0 ^ 8 * b 1 * (b 1 * D (b 3) - b 3 * D (b 1)) * D (b 3)) * heq -
    (b 0 ^ 8 * b 1 * (b 1 * D (b 3) - b 3 * D (b 1)) * b 3) * hD

theorem w568481 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (n m h : F) (N E : Γ)
    (hb : ∀ i, w (b i) = N) (hq : w (v132842 D b 1 3) ≤ E * N ^ 2) (hn : w n ≤ E * N ^ 3)
    (h2 : w 2 < 1) (hE : E ≠ 0) (hN : N ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))
    (hm : b 0 ^ 7 * m = h * v132842 D b 1 3 - b 2 ^ 7 * n)
    (hR : w (h + (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ w 2 * N ^ 8)
    (w671926 : w (n ^ 2 + b 2 * v132842 D b 1 3 * (b 1 * v132842 D b 2 3)) ≤ w 2 * (E ^ 2 * N ^ 6))
    (hA2 : w (m ^ 2 + b 3 * b 0 * v132842 D b 3 1 * v132842 D b 0 1) ≤ w 2 * (E ^ 2 * N ^ 6)) :
    w (n * (b 0 ^ 4 - b 2 ^ 4) - (b 0 ^ 4 - b 1 ^ 4) * (b 2 * v132842 D b 1 3)) < E * N ^ 7 := by
  obtain ⟨P, hP⟩ : ∃ P, P = b 0 ^ 4 - b 1 ^ 4 := ⟨_, rfl⟩
  obtain ⟨R, hR'⟩ : ∃ R, R = b 0 ^ 4 - b 2 ^ 4 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4 := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q, q = v132842 D b 1 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = h + P * R := ⟨_, rfl⟩
  have w759487 := w610502 D b n m h P R q g heq hD hP hR' hq' hg (by rw [hm, hq'])
  rw [← hP, ← hR', ← hq']
  rw [← he] at hR
  rw [← hq'] at hq w671926
  have w558977 : w 2 ≤ 1 := h2.le
  have h4 : ∀ i, w (b i ^ 4) = N ^ 4 := fun i => by rw [map_pow, hb]
  have hPb : w P ≤ N ^ 4 := by rw [hP]; exact Valuation.map_sub_le _ (h4 0).le (h4 1).le
  have hRb : w R ≤ N ^ 4 := by rw [hR']; exact Valuation.map_sub_le _ (h4 0).le (h4 2).le
  have hPR : w (P * R) ≤ N ^ 8 := by
    rw [map_mul]
    calc w P * w R ≤ N ^ 4 * N ^ 4 := mul_le_mul' hPb hRb
      _ = N ^ 8 := by rw [← pow_add]
  have hI1 : e ^ 2 = 2 * (P * R + e * b 3 ^ 4) := by
    rw [he, hP, hR']; linear_combination (-1 : F) * heq
  have hee : w e ^ 2 = w 2 * w (P * R + e * b 3 ^ 4) := by rw [← map_pow, hI1, map_mul]
  have w908112 : w e ≤ N ^ 4 := by
    by_contra hlt
    rw [not_le] at hlt
    have hpos : 0 < w e := lt_of_le_of_lt zero_le' hlt
    have h1 : w (P * R + e * b 3 ^ 4) ≤ w e * N ^ 4 := by
      apply Valuation.map_add_le
      · calc w (P * R) ≤ N ^ 8 := hPR
          _ = N ^ 4 * N ^ 4 := by rw [← pow_add]
          _ ≤ w e * N ^ 4 := mul_le_mul' hlt.le le_rfl
      · rw [map_mul, h4]
    have h3 : w e * w e ≤ (w 2 * N ^ 4) * w e := by
      calc w e * w e = w e ^ 2 := by rw [sq]
        _ = w 2 * w (P * R + e * b 3 ^ 4) := hee
        _ ≤ w 2 * (w e * N ^ 4) := mul_le_mul' le_rfl h1
        _ = (w 2 * N ^ 4) * w e := by rw [mul_comm (w e), mul_assoc]
    have h5 : w e ≤ w 2 * N ^ 4 := le_of_mul_le_mul_right h3 hpos
    have w911673 : w 2 * N ^ 4 < N ^ 4 :=
      mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hN)) h2
    exact absurd (lt_of_le_of_lt h5 w911673) (not_lt.mpr hlt.le)
  have w441559 : w e ^ 2 ≤ w 2 * N ^ 8 := by
    rw [hee]
    refine mul_le_mul' le_rfl (Valuation.map_add_le _ hPR ?_)
    rw [map_mul, h4]
    calc w e * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' w908112 le_rfl
      _ = N ^ 8 := by rw [← pow_add]
  have w197285 : g = (h + e ^ 2 / 2) - e * b 3 ^ 4 := by
    rw [hg, hI1]; ring
  have w359144 : w g ≤ N ^ 8 := by
    rw [w197285]
    refine Valuation.map_sub_le _ (le_trans hR ?_) ?_
    · calc w 2 * N ^ 8 ≤ 1 * N ^ 8 := mul_le_mul' w558977 le_rfl
        _ = N ^ 8 := one_mul _
    · rw [map_mul, h4]
      calc w e * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' w908112 le_rfl
        _ = N ^ 8 := by rw [← pow_add]
  have hg2 : w g ^ 2 ≤ w 2 * N ^ 16 := by
    have hle : w g ≤ max (w (h + e ^ 2 / 2)) (w (e * b 3 ^ 4)) := by
      rw [w197285]; exact Valuation.map_sub _ _ _
    rcases le_total (w (h + e ^ 2 / 2)) (w (e * b 3 ^ 4)) with hab | hab
    · rw [max_eq_right hab, map_mul, h4] at hle
      calc w g ^ 2 ≤ (w e * N ^ 4) ^ 2 := pow_le_pow_left' hle 2
        _ = w e ^ 2 * N ^ 8 := by rw [mul_pow, ← pow_mul]
        _ ≤ (w 2 * N ^ 8) * N ^ 8 := mul_le_mul' w441559 le_rfl
        _ = w 2 * N ^ 16 := by rw [mul_assoc, ← pow_add]
    · rw [max_eq_left hab] at hle
      calc w g ^ 2 ≤ (w 2 * N ^ 8) ^ 2 := pow_le_pow_left' (le_trans hle hR) 2
        _ = w 2 * (w 2 * N ^ 16) := by
          rw [mul_pow, sq, mul_assoc, ← pow_mul]
        _ ≤ 1 * (w 2 * N ^ 16) := mul_le_mul' w558977 le_rfl
        _ = w 2 * N ^ 16 := one_mul _
  have w518890 : w h ≤ N ^ 8 := by
    have : h = g - P * R := by rw [hg]; ring
    rw [this]; exact Valuation.map_sub_le _ w359144 hPR
  have hB : ∀ y : F, w y ≤ E ^ 2 * N ^ 20 → w (2 * y) ≤ w 2 * (E ^ 2 * N ^ 20) :=
    fun y hy => by rw [map_mul]; exact mul_le_mul' le_rfl hy
  have t1 : w (b 2 ^ 10 * b 0 ^ 4 * n ^ 2) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow, hb]
    calc N ^ 10 * N ^ 4 * w n ^ 2 ≤ N ^ 10 * N ^ 4 * (E * N ^ 3) ^ 2 :=
          mul_le_mul' le_rfl (pow_le_pow_left' hn 2)
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul, mul_pow]; ac_rfl
  have t2 : w (b 2 ^ 6 * n * R * P * (b 2 * q)) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow, hb]
    calc N ^ 6 * w n * w R * w P * (N * w q) ≤
          N ^ 6 * (E * N ^ 3) * N ^ 4 * N ^ 4 * (N * (E * N ^ 2)) := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have w823203 : w (h * q * b 2 ^ 7 * n) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow, hb]
    calc w h * w q * N ^ 7 * w n ≤ N ^ 8 * (E * N ^ 2) * N ^ 7 * (E * N ^ 3) := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have w748634 : w (P * R * g * q ^ 2) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow]
    calc w P * w R * w g * w q ^ 2 ≤ N ^ 4 * N ^ 4 * N ^ 8 * (E * N ^ 2) ^ 2 := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have w331214 : w (P * b 2 ^ 4 - b 0 ^ 8) ≤ N ^ 8 := by
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul, h4]
      calc w P * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' hPb le_rfl
        _ = N ^ 8 := by rw [← pow_add]
    · rw [map_pow, hb]
  have w874698 : w (q ^ 2 * P * b 0 ^ 4 * (P * b 2 ^ 4 - b 0 ^ 8)) ≤ E ^ 2 * N ^ 20 := by
    rw [map_mul, map_mul, map_mul, map_pow, h4]
    calc w q ^ 2 * w P * N ^ 4 * w (P * b 2 ^ 4 - b 0 ^ 8) ≤
          (E * N ^ 2) ^ 2 * N ^ 4 * N ^ 4 * N ^ 8 := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have w393421 := hB _ (Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact t1) t2) w823203) w748634) w874698)
  have w014643 : w (q ^ 2 * g ^ 2) ≤ w 2 * (E ^ 2 * N ^ 20) := by
    simp only [map_mul, map_pow]
    calc w q ^ 2 * w g ^ 2 ≤ (E * N ^ 2) ^ 2 * (w 2 * N ^ 16) :=
          mul_le_mul' (pow_le_pow_left' hq 2) hg2
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have w223951 : w (b 0 ^ 8 * b 2 ^ 6 * (n ^ 2 + b 2 * q * (b 1 * v132842 D b 2 3))) ≤
      w 2 * (E ^ 2 * N ^ 20) := by
    rw [map_mul, map_mul, map_pow, map_pow, hb, hb]
    calc N ^ 8 * N ^ 6 * w (n ^ 2 + b 2 * q * (b 1 * v132842 D b 2 3)) ≤
          N ^ 8 * N ^ 6 * (w 2 * (E ^ 2 * N ^ 6)) := mul_le_mul' le_rfl w671926
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have w919357 : w (b 0 ^ 14 * (m ^ 2 + b 3 * b 0 * v132842 D b 3 1 * v132842 D b 0 1)) ≤
      w 2 * (E ^ 2 * N ^ 20) := by
    rw [map_mul, map_pow, hb]
    calc N ^ 14 * w (m ^ 2 + b 3 * b 0 * v132842 D b 3 1 * v132842 D b 0 1) ≤
          N ^ 14 * (w 2 * (E ^ 2 * N ^ 6)) := mul_le_mul' le_rfl hA2
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have w264725 : w (b 2 ^ 6 * (n * R + P * (b 2 * q)) ^ 2) ≤ w 2 * (E ^ 2 * N ^ 20) := by
    rw [w759487]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _ w393421 w014643) w223951) w919357
  have hT : w (n * R + P * (b 2 * q)) ^ 2 ≤ w 2 * (E ^ 2 * N ^ 14) := by
    rw [map_mul, map_pow, map_pow, hb] at w264725
    have w911673 : N ^ 6 * w (n * R + P * (b 2 * q)) ^ 2 ≤ N ^ 6 * (w 2 * (E ^ 2 * N ^ 14)) := by
      calc _ ≤ w 2 * (E ^ 2 * N ^ 20) := w264725
        _ = N ^ 6 * (w 2 * (E ^ 2 * N ^ 14)) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    exact le_of_mul_le_mul_left w911673 (zero_lt_iff.mpr (pow_ne_zero _ hN))
  have w966046 : E * N ^ 7 ≠ 0 := mul_ne_zero hE (pow_ne_zero _ hN)
  have hT' : w (n * R + P * (b 2 * q)) < E * N ^ 7 := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le' (lt_of_le_of_lt hT ?_)
    have w713276 : E ^ 2 * N ^ 14 ≠ 0 := by
      rw [show E ^ 2 * N ^ 14 = (E * N ^ 7) ^ 2 by rw [mul_pow, ← pow_mul]]
      exact pow_ne_zero _ w966046
    calc w 2 * (E ^ 2 * N ^ 14) < E ^ 2 * N ^ 14 :=
          mul_lt_of_lt_one_left (zero_lt_iff.mpr w713276) h2
      _ = (E * N ^ 7) ^ 2 := by rw [mul_pow, ← pow_mul]
  have w322482 : w (2 * (P * (b 2 * q))) < E * N ^ 7 := by
    simp only [map_mul]
    rw [hb]
    calc w 2 * (w P * (N * w q)) ≤ w 2 * (N ^ 4 * (N * (E * N ^ 2))) := by gcongr
      _ = w 2 * (E * N ^ 7) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < E * N ^ 7 := mul_lt_of_lt_one_left (zero_lt_iff.mpr w966046) h2
  have hsplit : n * R - P * (b 2 * q) = (n * R + P * (b 2 * q)) - 2 * (P * (b 2 * q)) := by ring
  rw [hsplit]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hT' w322482)

theorem w145382 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h1 := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h1
  have w376869 : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ w376869
  norm_num at h1
  linear_combination h1

theorem w315399 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    v015178 D b (δ ∘ b) 0 =
      δ (b 1) * v132842 D b 2 3 - δ (b 2) * v132842 D b 1 3 + δ (b 3) * v132842 D b 1 2 := by
  simp only [v015178, v132842, Matrix.det_fin_three, Matrix.of_apply]
  simp [Fin.succAbove, Function.comp]
  ring

theorem w906803 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    v015178 D b (δ ∘ b) 2 =
      δ (b 0) * v132842 D b 1 3 - δ (b 1) * v132842 D b 0 3 + δ (b 3) * v132842 D b 0 1 := by
  simp only [v015178, v132842, Matrix.det_fin_three, Matrix.of_apply]
  simp [Fin.succAbove, Function.comp]
  ring

theorem w738521 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    m768693 D δ (w023256 b) 0 = m768693 D δ b 2 := by
  have e : v015178 D (w023256 b) (δ ∘ w023256 b) 0 = v015178 D b (δ ∘ b) 2 := by
    simp only [v015178, w023256, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove, Function.comp]
    ring
  show 4 * v015178 D (w023256 b) (δ ∘ w023256 b) 0 = 4 * v015178 D b (δ ∘ b) 2
  rw [e]

theorem w501055 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 0 ^ 7 * m768693 D δ b 2 = 4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2)) * v132842 D b 1 3 - b 2 ^ 7 * m768693 D δ b 0 := by
  show b 0 ^ 7 * (4 * v015178 D b (δ ∘ b) 2) = _ - b 2 ^ 7 * (4 * v015178 D b (δ ∘ b) 0)
  rw [w315399, w906803]
  simp only [v132842]
  linear_combination (-4 * δ (b 1) * D (b 3) + 4 * δ (b 3) * D (b 1)) * heq +
    (4 * δ (b 1) * b 3 - 4 * δ (b 3) * b 1) * hD

theorem w843647 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    ∃ j, m768693 D δ (w021641 k a) 0 = m768693 D δ a j ∨ m768693 D δ (w021641 k a) 0 = -m768693 D δ a j := by
  fin_cases k
  · exact ⟨0, Or.inl rfl⟩
  · refine ⟨1, Or.inr ?_⟩
    have e : v015178 D (w021641 1 a) (δ ∘ w021641 1 a) 0 = -v015178 D a (δ ∘ a) 1 := by
      simp only [v015178, w021641, Matrix.det_fin_three, Matrix.of_apply]
      simp [Fin.succAbove, Function.comp]
      ring
    show 4 * v015178 D (w021641 1 a) (δ ∘ w021641 1 a) 0 = -(4 * v015178 D a (δ ∘ a) 1)
    rw [e]; ring
  · exact ⟨2, Or.inl (w738521 D δ a)⟩
  · refine ⟨3, Or.inr ?_⟩
    have e : v015178 D (w021641 3 a) (δ ∘ w021641 3 a) 0 = -v015178 D a (δ ∘ a) 3 := by
      simp only [v015178, w021641, Matrix.det_fin_three, Matrix.of_apply]
      simp [Fin.succAbove, Function.comp]
      ring
    show 4 * v015178 D (w021641 3 a) (δ ∘ w021641 3 a) 0 = -(4 * v015178 D a (δ ∘ a) 3)
    rw [e]; ring

theorem w573500 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (N E : Γ)
    (hN : N ≠ 0) (w055743 : w (b 0) = N) (hnA : n746359 w b = N) (h : w743370 D w δ b ≤ w 2 * E ^ 2) :
    w (m768693 D δ b 0 ^ 2 + b 1 * b 2 * v132842 D b 1 3 * v132842 D b 2 3) ≤ w 2 * (E ^ 2 * N ^ 6) := by
  rw [w743370, if_pos (by rw [hnA, w055743]), hnA, w104755, map_div₀, map_pow, w055743] at h
  have w743545 : N ^ 7 ≠ 0 := pow_ne_zero _ hN
  have w586233 : N ^ 7 = N * N ^ 6 := by rw [← pow_succ']
  have key : N * (w (m768693 D δ b 0 ^ 2 + b 1 * b 2 * v132842 D b 1 3 * v132842 D b 2 3) / N ^ 7) * N ^ 6 =
      w (m768693 D δ b 0 ^ 2 + b 1 * b 2 * v132842 D b 1 3 * v132842 D b 2 3) := by
    rw [mul_comm N, mul_assoc, ← w586233, div_mul_cancel₀ _ w743545]
  rw [← key, ← mul_assoc]
  exact mul_le_mul' h le_rfl

theorem w360384 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ¬ ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (hX : X = f670928 D S.w579066 a ^ 2) (hjm : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a)
    (w247376 : ∀ k, w743370 D S.w579066 S.δ0 (w021641 k a) ≤ S.w579066 2 * f670928 D S.w579066 a ^ 2)
    (w264725 : ∀ i, S.w579066 (a i) = n746359 S.w579066 a) :
    ∀ k, S.w579066 (m768693 D S.δ0 (w021641 k a) 0 ^ 2 +
      (w021641 k a 2 * v132842 D (w021641 k a) 1 3) * (w021641 k a 1 * v132842 D (w021641 k a) 2 3)) <
        f670928 D S.w579066 a ^ 2 * n746359 S.w579066 a ^ 6 ∧
    S.w579066 (m768693 D S.δ0 (w021641 k a) 0 * (w021641 k a 0 ^ 4 - w021641 k a 2 ^ 4) -
      (w021641 k a 0 ^ 4 - w021641 k a 1 ^ 4) * (w021641 k a 2 * v132842 D (w021641 k a) 1 3)) <
        f670928 D S.w579066 a * n746359 S.w579066 a ^ 7 := by
  intro k
  have hCF : CharZero F := ⟨fun x y hxy => by
    have h' : algebraMap K F (x : K) = algebraMap K F (y : K) := by simpa using hxy
    exact Nat.cast_injective ((algebraMap K F).injective h')⟩
  have w595136 : n746359 S.w579066 a ≠ 0 := by
    rw [← w264725 0]; exact (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have w794563 : ∀ k i, ∃ j, w021641 k a i = a j := by
    intro k i
    fin_cases k <;> fin_cases i
    all_goals
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
  have w844260 : ∀ k i, S.w579066 (w021641 k a i) = n746359 S.w579066 a := fun k i => by
    obtain ⟨j, hj⟩ := w794563 k i; rw [hj, w264725]
  have w204724 : ∀ k, n746359 S.w579066 (w021641 k a) = n746359 S.w579066 a := by
    intro k
    show Finset.univ.sup (fun i => S.w579066 (w021641 k a i)) = _
    rw [show (fun i => S.w579066 (w021641 k a i)) = fun _ => n746359 S.w579066 a from funext (w844260 k)]
    exact Finset.sup_const Finset.univ_nonempty _
  have hsup : (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2)) =
      f670928 D S.w579066 a * n746359 S.w579066 a ^ 2 := by
    rw [f670928, div_mul_cancel₀ _ (pow_ne_zero _ w595136)]
  have w618899 : ∀ i j, S.w579066 (v132842 D a i j) ≤ f670928 D S.w579066 a * n746359 S.w579066 a ^ 2 := fun i j => by
    rw [← hsup]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have w076856 : f670928 D S.w579066 a ≠ 0 := by
    intro h0
    have h1 := w618899 0 1
    rw [h0, zero_mul, le_zero_iff, Valuation.zero_iff] at h1
    exact hs.w727026 0 1 (by decide) h1
  have hmi : ∀ j, S.w579066 (m768693 D S.δ0 a j) ≤ f670928 D S.w579066 a * n746359 S.w579066 a ^ 3 := fun j => by
    have h1 : w544947 D S.w579066 S.δ0 a j ≤ f670928 D S.w579066 a :=
      le_trans (Finset.le_sup (f := w544947 D S.w579066 S.δ0 a) (Finset.mem_univ j)) hjm
    have h2 : S.w579066 (m768693 D S.δ0 a j) = w544947 D S.w579066 S.δ0 a j * n746359 S.w579066 a ^ 3 := by
      rw [w544947, div_mul_cancel₀ _ (pow_ne_zero _ w595136)]
    rw [h2]; exact mul_le_mul' h1 le_rfl
  have w145475 : ∀ k, w021641 k a 0 ^ 8 + w021641 k a 3 ^ 8 = w021641 k a 1 ^ 8 + w021641 k a 2 ^ 8 := by
    intro k
    have e := hs.eq
    fin_cases k
    · exact e
    · show a 1 ^ 8 + a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8
      linear_combination (-1 : F) * e
    · show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
      linear_combination (-1 : F) * e
    · show a 3 ^ 8 + a 0 ^ 8 = a 2 ^ 8 + a 1 ^ 8
      linear_combination e
  have w532917 : ∀ k, ∃ k', w021641 k' a = w023256 (w021641 k a) := by
    intro k
    fin_cases k
    · exact ⟨2, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨3, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨0, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨1, by funext i; fin_cases i <;> rfl⟩
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  obtain ⟨k', hk'⟩ := w532917 k
  have w671926 := w573500 D S.w579066 S.δ0 (w021641 k a) _ _ w595136 (w844260 k 0) (w204724 k) (w247376 k)
  have hA2 := w573500 D S.w579066 S.δ0 (w023256 (w021641 k a)) _ _ w595136
    (by rw [← hk']; exact w844260 k' 0) (by rw [← hk']; exact w204724 k')
    (by rw [← hk']; exact w247376 k')
  rw [w738521] at hA2
  have w451314 : S.w579066 (m768693 D S.δ0 (w021641 k a) 2 ^ 2 + w021641 k a 3 * w021641 k a 0 *
      v132842 D (w021641 k a) 3 1 * v132842 D (w021641 k a) 0 1) ≤
      S.w579066 2 * (f670928 D S.w579066 a ^ 2 * n746359 S.w579066 a ^ 6) := hA2
  have w767234 : S.w579066 (m768693 D S.δ0 (w021641 k a) 0 ^ 2 +
      w021641 k a 2 * v132842 D (w021641 k a) 1 3 * (w021641 k a 1 * v132842 D (w021641 k a) 2 3)) ≤
      S.w579066 2 * (f670928 D S.w579066 a ^ 2 * n746359 S.w579066 a ^ 6) := by
    rw [show m768693 D S.δ0 (w021641 k a) 0 ^ 2 +
      w021641 k a 2 * v132842 D (w021641 k a) 1 3 * (w021641 k a 1 * v132842 D (w021641 k a) 2 3) =
      m768693 D S.δ0 (w021641 k a) 0 ^ 2 + w021641 k a 1 * w021641 k a 2 * v132842 D (w021641 k a) 1 3 *
        v132842 D (w021641 k a) 2 3 by ring]
    exact w671926
  have hq : S.w579066 (v132842 D (w021641 k a) 1 3) ≤ f670928 D S.w579066 a * n746359 S.w579066 a ^ 2 := by
    obtain ⟨j, hj⟩ := w794563 k 1
    obtain ⟨j', hj'⟩ := w794563 k 3
    rw [show v132842 D (w021641 k a) 1 3 = v132842 D a j j' by simp only [v132842, hj, hj']]
    exact w618899 j j'
  have hn : S.w579066 (m768693 D S.δ0 (w021641 k a) 0) ≤ f670928 D S.w579066 a * n746359 S.w579066 a ^ 3 := by
    obtain ⟨j, hj | hj⟩ := w843647 D S.δ0 a k
    · rw [hj]; exact hmi j
    · rw [hj, Valuation.map_neg]; exact hmi j
  have hR := (w831082 K F S.w579066 S.δ0 h2 S.w121116).1 (w021641 k a) (w145475 k)
  rw [w204724 k] at hR
  have hD := w145382 D (w021641 k a) (w145475 k)
  refine ⟨?_, ?_⟩
  · exact lt_of_le_of_lt w767234 (mul_lt_of_lt_one_left (zero_lt_iff.mpr
      (mul_ne_zero (pow_ne_zero 2 w076856) (pow_ne_zero 6 w595136))) h2)
  · exact w568481 D S.w579066 (w021641 k a) _ _ _ _ _ (w844260 k) hq hn h2 w076856 w595136
      (w145475 k) hD (w501055 D S.δ0 (w021641 k a) (w145475 k) hD) hR w767234 w451314

theorem w389307 {k : Type} [Field k] (h2 : (2 : k) = 0)
    (x1 w838305 w862646 w165832 w171049 w793506 w131753 u v : k) (hx1 : x1 ≠ 0) (hx2 : w838305 ≠ 0)
    (heq : 1 + w862646 ^ 8 - x1 ^ 8 - w838305 ^ 8 = 0)
    (w908846 : w171049 - (x1 ^ 7 * w793506 + w838305 ^ 7 * w131753) = 0)
    (w059894 : w131753 - w838305 * w171049 + w862646 * w165832 = 0)
    (w400209 : u ^ 2 + w838305 * w793506 * (x1 * w131753) = 0)
    (w238992 : u * (1 - w838305 ^ 4) - (1 - x1 ^ 4) * (w838305 * w793506) = 0)
    (w152260 : v ^ 2 + w862646 * w165832 * -w131753 = 0)
    (w669096 : v * (x1 ^ 4 - w862646 ^ 4) - (x1 ^ 4 - 1) * (w862646 * w165832) = 0) :
    u * (1 - x1 ^ 4) - (1 - w838305 ^ 4) * (x1 * w131753) = 0 := by
  by_cases hq : w793506 = 0
  · subst hq
    have hu : u = 0 := by
      have h : u ^ 2 = 0 := by linear_combination w400209
      exact (pow_eq_zero_iff two_ne_zero).mp h
    have hA : w862646 * w165832 = (w838305 ^ 8 - 1) * w131753 := by linear_combination w059894 + w838305 * w908846
    have hB : v = w131753 * (1 - w838305 ^ 4) := by
      have h : (v - w131753 * (1 - w838305 ^ 4)) ^ 2 = 0 := by
        linear_combination w152260 + w131753 * hA + w131753 * (w838305 ^ 4 - 1) * (w131753 * w838305 ^ 4 + v) * h2
      linear_combination (pow_eq_zero_iff two_ne_zero).mp h
    have hC : x1 ^ 4 - w862646 ^ 4 = 1 - w838305 ^ 4 := by
      have h : (x1 ^ 4 - w862646 ^ 4 - (1 - w838305 ^ 4)) ^ 2 = 0 := by
        linear_combination -heq + (x1 ^ 4 * w838305 ^ 4 - x1 ^ 4 * w862646 ^ 4 - x1 ^ 4 - w838305 ^ 4 * w862646 ^ 4
          - w838305 ^ 4 + w862646 ^ 8 + w862646 ^ 4 + 1) * h2
      linear_combination (pow_eq_zero_iff two_ne_zero).mp h
    have hD : x1 ^ 4 * (w131753 * (1 - w838305 ^ 4) ^ 2) = 0 := by
      linear_combination -(w669096 - v * hC - (1 - w838305 ^ 4) * hB + (x1 ^ 4 - 1) * hA)
        - w131753 * (x1 ^ 4 - w838305 ^ 4) * (w838305 ^ 4 - 1) * h2
    have hE : w131753 * (1 - w838305 ^ 4) = 0 := by
      have h3 : w131753 * (1 - w838305 ^ 4) ^ 2 = 0 := (mul_eq_zero.mp hD).resolve_left (pow_ne_zero _ hx1)
      have h4 : (w131753 * (1 - w838305 ^ 4)) ^ 2 = 0 := by linear_combination w131753 * h3
      exact (pow_eq_zero_iff two_ne_zero).mp h4
    linear_combination (1 - x1 ^ 4) * hu - x1 * hE
  · have h : w838305 * w793506 * (u * (1 - x1 ^ 4) - (1 - w838305 ^ 4) * (x1 * w131753)) = 0 := by
      linear_combination u * w238992 - (1 - w838305 ^ 4) * w400209 - w793506 * u * w838305 * (x1 ^ 4 - 1) * h2
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hx2 hq)

theorem w137409 {F : Type} [Field F] (w : Valuation F Γ) (y : w.valuationSubring) :
    IsLocalRing.residue w.valuationSubring y = 0 ↔ w (y : F) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact (Valuation.isEquiv_valuation_valuationSubring w).lt_one_iff_lt_one.symm

theorem w729983 {F : Type} [Field F] (w : Valuation F Γ) (y : w.valuationSubring)
    (h : w (y : F) = 1) : IsLocalRing.residue w.valuationSubring y ≠ 0 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit, ValuationSubring.valuation_eq_one_iff]
  exact (Valuation.isEquiv_valuation_valuationSubring w).eq_one_iff_eq_one.1 h

theorem w969805 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (h : w x ≤ 1) :
    ∃ y : w.valuationSubring, (y : F) = x :=
  ⟨⟨x, (Valuation.mem_valuationSubring_iff w x).2 h⟩, rfl⟩

theorem w435528 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x0 x1 w838305 w862646 w308836 w061671 w210787 w959590 m0 m1 e : F) (hx0 : x0 ≠ 0) (he : e ≠ 0)
    (hx1 : w x1 = w x0) (hx2 : w w838305 = w x0) (hx3 : w w862646 = w x0)
    (w069339 : w w308836 ≤ w e) (w129824 : w w061671 ≤ w e) (w692786 : w w210787 ≤ w e) (w237631 : w w959590 ≤ w e)
    (heq : x0 ^ 8 + w862646 ^ 8 = x1 ^ 8 + w838305 ^ 8)
    (w908846 : x0 ^ 7 * w061671 = x1 ^ 7 * w210787 + w838305 ^ 7 * w959590)
    (w059894 : x0 * w959590 - w838305 * w061671 + w862646 * w308836 = 0)
    (w400209 : w (m0 ^ 2 + w838305 * w210787 * (x1 * w959590)) < (w e * w x0) ^ 2)
    (w238992 : w (m0 * (x0 ^ 4 - w838305 ^ 4) - (x0 ^ 4 - x1 ^ 4) * (w838305 * w210787)) < w e * w x0 ^ 5)
    (w152260 : w (m1 ^ 2 + w862646 * w308836 * (x0 * -w959590)) < (w e * w x0) ^ 2)
    (w669096 : w (m1 * (x1 ^ 4 - w862646 ^ 4) - (x1 ^ 4 - x0 ^ 4) * (w862646 * w308836)) < w e * w x0 ^ 5) :
    w (m0 * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - w838305 ^ 4) * (x1 * w959590)) < w e * w x0 ^ 5 := by
  have hw0 : w x0 ≠ 0 := (Valuation.ne_zero_iff w).2 hx0
  have hwe : w e ≠ 0 := (Valuation.ne_zero_iff w).2 he
  have hex : e * x0 ≠ 0 := mul_ne_zero he hx0
  have w098118 : w (e * x0) = w e * w x0 := Valuation.map_mul w _ _
  have hmb : ∀ m q : F, w (m ^ 2 + q) < (w e * w x0) ^ 2 → w q ≤ (w e * w x0) ^ 2 →
      w m ≤ w (e * x0) := by
    intro m q h1 w860464
    have h3 : w (m ^ 2) ≤ (w e * w x0) ^ 2 := by
      rw [show m ^ 2 = (m ^ 2 + q) - q by ring]
      exact Valuation.map_sub_le w h1.le w860464
    rw [Valuation.map_pow] at h3
    rw [w098118]
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h3
  have w094685 : w (w838305 * w210787 * (x1 * w959590)) ≤ (w e * w x0) ^ 2 := by
    simp only [Valuation.map_mul, hx1, hx2]
    calc _ ≤ w x0 * w e * (w x0 * w e) :=
          mul_le_mul' (mul_le_mul' le_rfl w692786) (mul_le_mul' le_rfl w237631)
      _ = (w e * w x0) ^ 2 := by rw [sq]; ac_rfl
  have w423175 : w (w862646 * w308836 * (x0 * -w959590)) ≤ (w e * w x0) ^ 2 := by
    simp only [Valuation.map_mul, Valuation.map_neg, hx3]
    calc _ ≤ w x0 * w e * (w x0 * w e) :=
          mul_le_mul' (mul_le_mul' le_rfl w069339) (mul_le_mul' le_rfl w237631)
      _ = (w e * w x0) ^ 2 := by rw [sq]; ac_rfl
  have hl : ∀ x c : F, c ≠ 0 → w x ≤ w c → w (x / c) ≤ 1 := fun x c hc h => by
    rw [Valuation.map_div]
    exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hc))).2 h
  have hd : ∀ x c : F, c ≠ 0 → x = x / c * c := fun x c hc => (div_mul_cancel₀ x hc).symm
  obtain ⟨w590009, w722820⟩ := w969805 w (x1 / x0) (hl _ _ hx0 hx1.le)
  obtain ⟨w916073, w594193⟩ := w969805 w (w838305 / x0) (hl _ _ hx0 hx2.le)
  obtain ⟨w824680, w625366⟩ := w969805 w (w862646 / x0) (hl _ _ hx0 hx3.le)
  obtain ⟨w767700, w235015⟩ := w969805 w (w308836 / e) (hl _ _ he w069339)
  obtain ⟨w181157, w674543⟩ := w969805 w (w061671 / e) (hl _ _ he w129824)
  obtain ⟨w805104, w577484⟩ := w969805 w (w210787 / e) (hl _ _ he w692786)
  obtain ⟨w095111, w556607⟩ := w969805 w (w959590 / e) (hl _ _ he w237631)
  obtain ⟨U, hU⟩ := w969805 w (m0 / (e * x0)) (hl _ _ hex (hmb m0 _ w400209 w094685))
  obtain ⟨V, hV⟩ := w969805 w (m1 / (e * x0)) (hl _ _ hex (hmb m1 _ w152260 w423175))
  have w439982 : x1 = (w590009 : F) * x0 := by rw [w722820]; exact hd _ _ hx0
  have w585118 : w838305 = (w916073 : F) * x0 := by rw [w594193]; exact hd _ _ hx0
  have w242015 : w862646 = (w824680 : F) * x0 := by rw [w625366]; exact hd _ _ hx0
  have w750556 : w308836 = (w767700 : F) * e := by rw [w235015]; exact hd _ _ he
  have w242352 : w061671 = (w181157 : F) * e := by rw [w674543]; exact hd _ _ he
  have w842095 : w210787 = (w805104 : F) * e := by rw [w577484]; exact hd _ _ he
  have w261689 : w959590 = (w095111 : F) * e := by rw [w556607]; exact hd _ _ he
  have w094317 : m0 = (U : F) * (e * x0) := by rw [hU]; exact hd _ _ hex
  have w951878 : m1 = (V : F) * (e * x0) := by rw [hV]; exact hd _ _ hex
  have hu1 : ∀ (Y : w.valuationSubring) (x : F), (Y : F) = x / x0 → w x = w x0 →
      IsLocalRing.residue w.valuationSubring Y ≠ 0 := by
    intro Y x hY hx
    apply w729983
    rw [hY, Valuation.map_div, hx, div_self hw0]
  have w387345 : ∀ (P s E : F) (c : Γ), P * s = E → w E < c → w s = c → w P < 1 := by
    intro P s E c h h' hs
    rw [← h, Valuation.map_mul, hs] at h'
    exact lt_one_of_mul_lt_left h'
  have hz : ∀ (P s E : F), P * s = E → E = 0 → s ≠ 0 → w P < 1 := by
    intro P s E h h0 hs
    have hP : P = 0 := by rw [h0] at h; exact (mul_eq_zero.mp h).resolve_right hs
    rw [hP, Valuation.map_zero]
    exact zero_lt_one
  have hr : ∀ y : w.valuationSubring, w (y : F) < 1 →
      IsLocalRing.residue w.valuationSubring y = 0 := fun y h => (w137409 w y).2 h
  have w340674 : x0 * e ≠ 0 := mul_ne_zero hx0 he
  have r1 := hr (1 + w824680 ^ 8 - w590009 ^ 8 - w916073 ^ 8) (by
    push_cast
    exact hz _ (x0 ^ 8) _ (by simp only [w439982, w585118, w242015]; ring) (sub_eq_zero.2 heq)
      (pow_ne_zero _ hx0))
  have r2 := hr (w181157 - (w590009 ^ 7 * w805104 + w916073 ^ 7 * w095111)) (by
    push_cast
    exact hz _ (x0 ^ 7 * e) _ (by simp only [w439982, w585118, w242352, w842095, w261689]; ring)
      (sub_eq_zero.2 w908846) (mul_ne_zero (pow_ne_zero _ hx0) he))
  have w080042 := hr (w095111 - w916073 * w181157 + w824680 * w767700) (by
    push_cast
    exact hz _ (x0 * e) _ (by simp only [w585118, w242015, w750556, w242352, w261689]; ring) w059894 w340674)
  have w773159 := hr (U ^ 2 + w916073 * w805104 * (w590009 * w095111)) (by
    push_cast
    exact w387345 _ ((e * x0) ^ 2) _ _ (by simp only [w094317, w439982, w585118, w842095, w261689]; ring) w400209
      (by rw [Valuation.map_pow, w098118]))
  have w126696 := hr (U * (1 - w916073 ^ 4) - (1 - w590009 ^ 4) * (w916073 * w805104)) (by
    push_cast
    exact w387345 _ (e * x0 ^ 5) _ _ (by simp only [w094317, w439982, w585118, w842095]; ring) w238992
      (by rw [Valuation.map_mul, Valuation.map_pow]))
  have w884570 := hr (V ^ 2 + w824680 * w767700 * -w095111) (by
    push_cast
    exact w387345 _ ((e * x0) ^ 2) _ _ (by simp only [w951878, w242015, w750556, w261689]; ring) w152260
      (by rw [Valuation.map_pow, w098118]))
  have w597132 := hr (V * (w590009 ^ 4 - w824680 ^ 4) - (w590009 ^ 4 - 1) * (w824680 * w767700)) (by
    push_cast
    exact w387345 _ (e * x0 ^ 5) _ _ (by simp only [w951878, w439982, w242015, w750556]; ring) w669096
      (by rw [Valuation.map_mul, Valuation.map_pow]))
  have w969214 := hr (1 + 1) (by
    rw [show (((1 + 1 : w.valuationSubring)) : F) = 2 by push_cast; ring]
    exact h2)
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_neg] at r1 r2 w080042 w773159 w126696 w884570 w597132 w969214
  have key := w389307 (by linear_combination w969214)
    (IsLocalRing.residue w.valuationSubring w590009) (IsLocalRing.residue w.valuationSubring w916073)
    (IsLocalRing.residue w.valuationSubring w824680) (IsLocalRing.residue w.valuationSubring w767700)
    (IsLocalRing.residue w.valuationSubring w181157) (IsLocalRing.residue w.valuationSubring w805104)
    (IsLocalRing.residue w.valuationSubring w095111) (IsLocalRing.residue w.valuationSubring U)
    (IsLocalRing.residue w.valuationSubring V)
    (hu1 w590009 x1 w722820 hx1) (hu1 w916073 w838305 w594193 hx2) (by linear_combination r1) (by linear_combination r2)
    (by linear_combination w080042) (by linear_combination w773159) (by linear_combination w126696)
    (by linear_combination w884570) (by linear_combination w597132)
  have hT : w ((U * (1 - w590009 ^ 4) - (1 - w916073 ^ 4) * (w590009 * w095111) : w.valuationSubring) : F) < 1 :=
    (w137409 w _).1 (by
      simp only [map_sub, map_mul, map_pow, map_one]
      linear_combination key)
  push_cast at hT
  have hfac : m0 * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - w838305 ^ 4) * (x1 * w959590) =
      ((U : F) * (1 - w590009 ^ 4) - (1 - w916073 ^ 4) * (w590009 * w095111)) * (e * x0 ^ 5) := by
    simp only [w094317, w439982, w585118, w261689]; ring
  rw [hfac, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
  calc _ < 1 * (w e * w x0 ^ 5) :=
        mul_lt_mul_of_pos_right hT (zero_lt_iff.2 (mul_ne_zero hwe (pow_ne_zero _ hw0)))
    _ = w e * w x0 ^ 5 := one_mul _

theorem w622920 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ¬ ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (hX : X = f670928 D S.w579066 a ^ 2) (hjm : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a)
    (w247376 : ∀ k, w743370 D S.w579066 S.δ0 (w021641 k a) ≤ S.w579066 2 * f670928 D S.w579066 a ^ 2)
    (w264725 : ∀ i, S.w579066 (a i) = n746359 S.w579066 a) :
    ∀ k, S.w579066 (m768693 D S.δ0 (w021641 k a) 0 * (w021641 k a 0 ^ 4 - w021641 k a 1 ^ 4) -
      (w021641 k a 0 ^ 4 - w021641 k a 2 ^ 4) * (w021641 k a 1 * v132842 D (w021641 k a) 2 3)) <
        f670928 D S.w579066 a * n746359 S.w579066 a ^ 7 := by
  intro k
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hnA : n746359 S.w579066 a ≠ 0 := by rw [← w264725 0]; exact (Valuation.ne_zero_iff _).2 (hs.ne 0)
  have w428092 : ∀ k' i, ∃ j, w021641 k' a i = a j := by
    intro k' i
    fin_cases k' <;> fin_cases i <;> simp [w021641, w023256]
  have hk : ∃ k', w021641 k' a = w021641 1 (w021641 k a) := by
    fin_cases k
    · exact ⟨1, by funext i; fin_cases i <;> simp [w021641, w023256]⟩
    · exact ⟨0, by funext i; fin_cases i <;> simp [w021641, w023256]⟩
    · exact ⟨3, by funext i; fin_cases i <;> simp [w021641, w023256]⟩
    · exact ⟨2, by funext i; fin_cases i <;> simp [w021641, w023256]⟩
  have w721508 : w021641 k a 0 ^ 8 + w021641 k a 3 ^ 8 = w021641 k a 1 ^ 8 + w021641 k a 2 ^ 8 := by
    have h := hs.eq
    fin_cases k <;> simp [w021641, w023256] <;>
      first | linear_combination h | linear_combination -h
  have w826361 : w021641 k a 0 ^ 7 * D (w021641 k a 0) + w021641 k a 3 ^ 7 * D (w021641 k a 3) =
      w021641 k a 1 ^ 7 * D (w021641 k a 1) + w021641 k a 2 ^ 7 * D (w021641 k a 2) := by
    have h := congrArg D w721508
    simp [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have w376869 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ w376869
    linear_combination h
  have w249139 : w021641 k a 0 ^ 7 * v132842 D (w021641 k a) 0 3 =
      w021641 k a 1 ^ 7 * v132842 D (w021641 k a) 1 3 + w021641 k a 2 ^ 7 * v132842 D (w021641 k a) 2 3 := by
    simp only [v132842]
    linear_combination D (w021641 k a 3) * w721508 - w021641 k a 3 * w826361
  have w022592 : w021641 k a 0 * v132842 D (w021641 k a) 2 3 - w021641 k a 2 * v132842 D (w021641 k a) 0 3 +
      w021641 k a 3 * v132842 D (w021641 k a) 0 2 = 0 := by
    simp only [v132842]; ring
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2))
  have hq' : Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2)) =
      S.w579066 (v132842 D a q.1 q.2) := hq
  have hle : ∀ i j, S.w579066 (v132842 D a i j) ≤ S.w579066 (v132842 D a q.1 q.2) := by
    intro i j
    rw [← hq']
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hep : f670928 D S.w579066 a * n746359 S.w579066 a ^ 2 = S.w579066 (v132842 D a q.1 q.2) := by
    rw [← hq']
    exact div_mul_cancel₀ _ (pow_ne_zero _ hnA)
  have he : v132842 D a q.1 q.2 ≠ 0 := by
    intro h0
    have w254759 := hle 0 1
    rw [h0, Valuation.map_zero] at w254759
    exact hs.w727026 0 1 (by decide) ((Valuation.zero_iff _).1 (le_antisymm w254759 zero_le))
  have hwb : ∀ i, S.w579066 (w021641 k a i) = n746359 S.w579066 a := fun i => by
    obtain ⟨j, hj⟩ := w428092 k i
    rw [hj, w264725]
  have w055743 : w021641 k a 0 ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hwb 0]; exact hnA)
  have w618899 : ∀ i j, S.w579066 (v132842 D (w021641 k a) i j) ≤ S.w579066 (v132842 D a q.1 q.2) := by
    intro i j
    obtain ⟨i', hi⟩ := w428092 k i
    obtain ⟨j', hj⟩ := w428092 k j
    have h : v132842 D (w021641 k a) i j = v132842 D a i' j' := by simp only [v132842, hi, hj]
    rw [h]
    exact hle i' j'
  have hc1 : f670928 D S.w579066 a ^ 2 * n746359 S.w579066 a ^ 6 =
      (S.w579066 (v132842 D a q.1 q.2) * S.w579066 (w021641 k a 0)) ^ 2 := by
    rw [← hep, hwb 0]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have w009678 : f670928 D S.w579066 a * n746359 S.w579066 a ^ 7 =
      S.w579066 (v132842 D a q.1 q.2) * S.w579066 (w021641 k a 0) ^ 5 := by
    rw [← hep, hwb 0]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have w374189 := w360384 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO w286148 hX hjm w247376 w264725
  obtain ⟨k', hk'⟩ := hk
  have H0 := w374189 k
  have H1 := w374189 k'
  rw [hk'] at H1
  have w194244 : S.w579066 (m768693 D S.δ0 (w021641 1 (w021641 k a)) 0 ^ 2 +
      w021641 k a 3 * v132842 D (w021641 k a) 0 2 * (w021641 k a 0 * v132842 D (w021641 k a) 3 2)) <
        f670928 D S.w579066 a ^ 2 * n746359 S.w579066 a ^ 6 := H1.1
  have w311448 : S.w579066 (m768693 D S.δ0 (w021641 1 (w021641 k a)) 0 * (w021641 k a 1 ^ 4 - w021641 k a 3 ^ 4) -
      (w021641 k a 1 ^ 4 - w021641 k a 0 ^ 4) * (w021641 k a 3 * v132842 D (w021641 k a) 0 2)) <
        f670928 D S.w579066 a * n746359 S.w579066 a ^ 7 := H1.2
  rw [show v132842 D (w021641 k a) 3 2 = -v132842 D (w021641 k a) 2 3 by simp only [v132842]; ring] at w194244
  rw [hc1] at w194244
  rw [w009678] at w311448
  have w722008 := H0.1
  have w345712 := H0.2
  rw [hc1] at w722008
  rw [w009678] at w345712
  have hfin := w435528 S.w579066 h2 (w021641 k a 0) (w021641 k a 1) (w021641 k a 2)
    (w021641 k a 3) (v132842 D (w021641 k a) 0 2) (v132842 D (w021641 k a) 0 3) (v132842 D (w021641 k a) 1 3)
    (v132842 D (w021641 k a) 2 3) (m768693 D S.δ0 (w021641 k a) 0) (m768693 D S.δ0 (w021641 1 (w021641 k a)) 0)
    (v132842 D a q.1 q.2) w055743 he (by rw [hwb, hwb]) (by rw [hwb, hwb]) (by rw [hwb, hwb])
    (w618899 0 2) (w618899 0 3) (w618899 1 3) (w618899 2 3) w721508 w249139 w022592 w722008 w345712 w194244 w311448
  rw [← w009678] at hfin
  exact hfin

theorem w276813 {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} {x y : F}
    (hx : w x = N) (hy : w y < N) : w (y ^ 8) < w (x ^ 8) ∧ w (x ^ 8) = N ^ 8 := by
  rw [map_pow, map_pow, hx]
  exact ⟨pow_lt_pow_left₀ hy zero_le (by norm_num), rfl⟩

theorem w726176 {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} (hN : N ≠ 0)
    {x y : F} (hx : w x ≤ N) (hy : w y ≤ N) (h : N ^ 8 ≤ w (x ^ 8 - y ^ 8)) :
    w (x ^ 4 - y ^ 4) = N ^ 4 := by
  have w501123 : w (x ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 4
  have w159705 : w (y ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 4
  have hs : w (x ^ 4 - y ^ 4) ≤ N ^ 4 := (Valuation.map_sub _ _ _).trans (max_le w501123 w159705)
  have ha : w (x ^ 4 + y ^ 4) ≤ N ^ 4 := (Valuation.map_add _ _ _).trans (max_le w501123 w159705)
  refine le_antisymm hs (not_lt.mp fun hlt => ?_)
  have e : x ^ 8 - y ^ 8 = (x ^ 4 - y ^ 4) * (x ^ 4 + y ^ 4) := by ring
  rw [e, map_mul] at h
  have w880662 : 0 < N ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have w150494 : w (x ^ 4 - y ^ 4) * w (x ^ 4 + y ^ 4) < N ^ 8 :=
    calc _ ≤ w (x ^ 4 - y ^ 4) * N ^ 4 := mul_le_mul' le_rfl ha
      _ < N ^ 4 * N ^ 4 := mul_lt_mul_of_pos_right hlt w880662
      _ = N ^ 8 := by rw [← pow_add]
  exact absurd h (not_le.mpr w150494)

theorem w342941 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {N : Γ}
    (hN : N ≠ 0) {x y : F} (hx : w x ≤ N) (hy : w y ≤ N) (h : N ^ 8 ≤ w (x ^ 8 + y ^ 8)) :
    w (x ^ 4 - y ^ 4) = N ^ 4 := by
  have w501123 : w (x ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 4
  have w159705 : w (y ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 4
  have hs : w (x ^ 4 - y ^ 4) ≤ N ^ 4 := (Valuation.map_sub _ _ _).trans (max_le w501123 w159705)
  refine le_antisymm hs (not_lt.mp fun hlt => ?_)
  have e : x ^ 8 + y ^ 8 = (x ^ 4 - y ^ 4) ^ 2 + 2 * (x ^ 4 * y ^ 4) := by ring
  have w393059 : 0 < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h1 : w ((x ^ 4 - y ^ 4) ^ 2) < N ^ 8 := by
    rw [map_pow]
    calc _ < (N ^ 4) ^ 2 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
      _ = N ^ 8 := by rw [← pow_mul]
  have h3 : w (2 * (x ^ 4 * y ^ 4)) < N ^ 8 := by
    rw [map_mul, map_mul]
    calc _ ≤ w 2 * (N ^ 4 * N ^ 4) := mul_le_mul' le_rfl (mul_le_mul' w501123 w159705)
      _ = w 2 * N ^ 8 := by rw [← pow_add]
      _ < N ^ 8 := mul_lt_of_lt_one_left w393059 h2
  have w150494 := (Valuation.map_add w _ _).trans_lt (max_lt h1 h3)
  rw [← e] at w150494
  exact absurd h (not_le.mpr w150494)

theorem w242182 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ¬ ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (hX : X = f670928 D S.w579066 a ^ 2) (hjm : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a)
    (w247376 : ∀ k, w743370 D S.w579066 S.δ0 (w021641 k a) ≤ S.w579066 2 * f670928 D S.w579066 a ^ 2)
    (hk : ∃ k, S.w579066 (a k) < n746359 S.w579066 a) :
    S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 := by
  have h2 : S.w579066 2 < 1 := by exact_mod_cast S.small
  obtain ⟨k, hk⟩ := hk
  have w491845 : ∀ i, i ≠ k → S.w579066 (a i) = n746359 S.w579066 a := fun i hi => by
    have h := w286148 i k hi
    rcases le_total (S.w579066 (a k)) (S.w579066 (a i)) with hki | hik
    · rwa [max_eq_left hki] at h
    · rw [max_eq_right hik] at h; exact absurd h hk.ne
  have hle : ∀ i, S.w579066 (a i) ≤ n746359 S.w579066 a := fun i =>
    Finset.le_sup (f := fun i => S.w579066 (a i)) (Finset.mem_univ i)
  have hN : n746359 S.w579066 a ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_ne k
    rw [← w491845 i hi]; simpa using hs.ne i
  have w710869 := fun i (hi : i ≠ k) => w276813 S.w579066 (w491845 i hi) hk
  have sub := fun i j => w726176 S.w579066 hN (hle i) (hle j)
  have add := fun i j => w342941 S.w579066 h2 hN (hle i) (hle j)
  have w704676 : a 0 ^ 8 - a 1 ^ 8 = a 2 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have w278773 : a 0 ^ 8 - a 2 ^ 8 = a 1 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have w824796 : a 1 ^ 8 + a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 := by linear_combination (-1 : F) * hs.eq
  have w963490 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases w963490 with rfl | rfl | rfl | rfl
  · have w459039 := w710869 1 (by decide); have w367924 := w710869 2 (by decide); have w931733 := w710869 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, add 1 2 ?_⟩
    · exact ((Valuation.map_sub_eq_of_lt_right _ w459039.1).trans w459039.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_right _ w367924.1).trans w367924.2).ge
    · rw [w824796]; exact ((Valuation.map_add_eq_of_lt_right _ w931733.1).trans w931733.2).ge
  · have w042989 := w710869 0 (by decide); have w367924 := w710869 2 (by decide); have w931733 := w710869 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, sub 1 2 ?_⟩
    · exact ((Valuation.map_sub_eq_of_lt_left _ w042989.1).trans w042989.2).ge
    · rw [w278773]; exact ((Valuation.map_sub_eq_of_lt_right _ w931733.1).trans w931733.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_right _ w367924.1).trans w367924.2).ge
  · have w042989 := w710869 0 (by decide); have w459039 := w710869 1 (by decide); have w931733 := w710869 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, sub 1 2 ?_⟩
    · rw [w704676]; exact ((Valuation.map_sub_eq_of_lt_right _ w931733.1).trans w931733.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_left _ w042989.1).trans w042989.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_left _ w459039.1).trans w459039.2).ge
  · have w042989 := w710869 0 (by decide); have w459039 := w710869 1 (by decide); have w367924 := w710869 2 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, add 1 2 ?_⟩
    · rw [w704676]; exact ((Valuation.map_sub_eq_of_lt_left _ w367924.1).trans w367924.2).ge
    · rw [w278773]; exact ((Valuation.map_sub_eq_of_lt_left _ w459039.1).trans w459039.2).ge
    · rw [w824796]; exact ((Valuation.map_add_eq_of_lt_left _ w042989.1).trans w042989.2).ge

theorem w150777 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x y : F) (N : Γ) (hx : w x ≤ N) (hy : w y ≤ N) (h : w (x ^ 2 - y ^ 2) < N ^ 2) :
    w (x - y) < N := by
  by_contra hc
  push_neg at hc
  have heq : w (x - y) = N :=
    le_antisymm (le_trans (Valuation.map_sub _ _ _) (max_le hx hy)) hc
  have hN : N ≠ 0 := by
    rintro rfl
    simp at h
  have w595136 : 0 < N := zero_lt_iff.mpr hN
  have e : x ^ 2 - y ^ 2 = (x - y) ^ 2 + 2 * y * (x - y) := by ring
  have hs : w (2 * y * (x - y)) < w ((x - y) ^ 2) := by
    rw [map_mul, map_mul, map_pow, heq, sq]
    calc w 2 * w y * N ≤ w 2 * N * N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy zero_le') zero_le'
      _ < N * N := mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left w595136 h2) w595136
  rw [e, Valuation.map_add_eq_of_lt_left _ hs, map_pow, heq] at h
  exact lt_irrefl _ h

theorem w816736 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x y : F) (N : Γ) (hx : w x ≤ N) (hy : w y ≤ N) (h : w (x ^ 4 - y ^ 4) < N ^ 4) :
    w (x - y) < N := by
  have hx2 : w (x ^ 2) ≤ N ^ 2 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le' hx 2
  have hy2 : w (y ^ 2) ≤ N ^ 2 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le' hy 2
  have e1 : (x ^ 2) ^ 2 - (y ^ 2) ^ 2 = x ^ 4 - y ^ 4 := by ring
  have e2 : (N ^ 2) ^ 2 = N ^ 4 := by rw [← pow_mul]
  refine w150777 w h2 x y N hx hy ?_
  exact w150777 w h2 (x ^ 2) (y ^ 2) (N ^ 2) hx2 hy2 (by rw [e1, e2]; exact h)

theorem w231532 {F : Type} [Field F] (w : Valuation F Γ) (n P R A C : F)
    (M Q : Γ) (hM : 0 < M) (hn : w n ≤ M) (hA : w A ≤ M) (hP : w P < Q) (hR : w R = Q)
    (h1 : w (n ^ 2 + A * C) < M ^ 2) (h3 : w (n * P - R * C) < M * Q) :
    w C < M ∧ w n < M := by
  have w683593 : w (n * P) < M * Q := by
    rw [map_mul]
    calc w n * w P ≤ M * w P := mul_le_mul_of_nonneg_right hn zero_le'
      _ < M * Q := mul_lt_mul_of_pos_left hP hM
  have w911481 : w (R * C) < M * Q := by
    have e : R * C = n * P - (n * P - R * C) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt w683593 h3)
  have hC : w C < M := by
    by_contra hc
    push_neg at hc
    rw [map_mul, hR, mul_comm] at w911481
    exact absurd w911481 (not_lt.mpr (mul_le_mul_of_nonneg_right hc zero_le'))
  have hAC : w (A * C) < M ^ 2 := by
    rw [map_mul, sq]
    calc w A * w C ≤ M * w C := mul_le_mul_of_nonneg_right hA zero_le'
      _ < M * M := mul_lt_mul_of_pos_left hC hM
  have hn2 : w (n ^ 2) < M ^ 2 := by
    have e : n ^ 2 = (n ^ 2 + A * C) - A * C := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 hAC)
  rw [map_pow] at hn2
  exact ⟨hC, lt_of_pow_lt_pow_left₀ 2 hM.le hn2⟩

theorem w322792 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (b i) = N) : n746359 w b = N := by
  unfold n746359
  apply le_antisymm (Finset.sup_le fun i _ => (h i).le)
  rw [← h 0]
  exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)

theorem w795777 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (σ : Fin 4 → Fin 4)
    (hσ : ∀ x, σ (σ x) = x) : n746359 w (a ∘ σ) = n746359 w a ∧ f670928 D w (a ∘ σ) = f670928 D w a := by
  have hn : n746359 w (a ∘ σ) = n746359 w a := by
    unfold n746359
    apply le_antisymm
    · exact Finset.sup_le fun i _ =>
        Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ i))
    · refine Finset.sup_le fun i _ => ?_
      have := Finset.le_sup (f := fun i => w ((a ∘ σ) i)) (Finset.mem_univ (σ i))
      simpa [hσ] using this
  refine ⟨hn, ?_⟩
  unfold f670928
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => Finset.le_sup (f := fun q : Fin 4 × Fin 4 =>
      w (v132842 D a q.1 q.2)) (Finset.mem_univ (σ q.1, σ q.2))
  · refine Finset.sup_le fun q _ => ?_
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D (a ∘ σ) q.1 q.2))
      (Finset.mem_univ (σ q.1, σ q.2))
    simpa [v132842, hσ] using this

theorem w949389 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    w (m768693 D δ (w021641 k a) 0) = w (m768693 D δ a k) := by
  have key : m768693 D δ (w021641 k a) 0 = m768693 D δ a k ∨ m768693 D δ (w021641 k a) 0 = -m768693 D δ a k := by
    fin_cases k <;>
      first
      | (left; rfl)
      | (left; unfold m768693; congr 1
         simp [v015178, Matrix.det_fin_three, w021641, w023256, Fin.succAbove] <;> ring1)
      | (right; unfold m768693; rw [← mul_neg]; congr 1
         simp [v015178, Matrix.det_fin_three, w021641, w023256, Fin.succAbove] <;> ring1)
  rcases key with h | h <;> rw [h]
  rw [Valuation.map_neg]

theorem w299605 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    w (m768693 D δ (a ∘ ![0, 2, 1, 3]) k) = w (m768693 D δ a (![0, 2, 1, 3] k)) := by
  have key : m768693 D δ (a ∘ ![0, 2, 1, 3]) k = m768693 D δ a (![0, 2, 1, 3] k) ∨
      m768693 D δ (a ∘ ![0, 2, 1, 3]) k = -m768693 D δ a (![0, 2, 1, 3] k) := by
    fin_cases k <;>
      first
      | (left; simp [m768693, v015178, Matrix.det_fin_three, Fin.succAbove] <;> ring1)
      | (right; simp [m768693, v015178, Matrix.det_fin_three, Fin.succAbove] <;> ring1)
  rcases key with h | h <;> rw [h]
  rw [Valuation.map_neg]

theorem w705759 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (E N : Γ)
    (hE : 0 < E) (hN : 0 < N) (hb : ∀ i, w (b i) = N)
    (w618899 : ∀ i j, w (v132842 D b i j) ≤ E * N ^ 2) (hn : w (m768693 D δ b 0) ≤ E * N ^ 3)
    (h1 : w (m768693 D δ b 0 ^ 2 + (b 2 * v132842 D b 1 3) * (b 1 * v132842 D b 2 3)) < E ^ 2 * N ^ 6)
    (h2 : w (m768693 D δ b 0 * (b 0 ^ 4 - b 2 ^ 4) - (b 0 ^ 4 - b 1 ^ 4) * (b 2 * v132842 D b 1 3)) <
      E * N ^ 7)
    (h3 : w (m768693 D δ b 0 * (b 0 ^ 4 - b 1 ^ 4) - (b 0 ^ 4 - b 2 ^ 4) * (b 1 * v132842 D b 2 3)) <
      E * N ^ 7) :
    (w (b 0 ^ 4 - b 1 ^ 4) < N ^ 4 → w (b 0 ^ 4 - b 2 ^ 4) = N ^ 4 →
      w (v132842 D b 2 3) < E * N ^ 2 ∧ w (m768693 D δ b 0) < E * N ^ 3) ∧
    (w (b 0 ^ 4 - b 2 ^ 4) < N ^ 4 → w (b 0 ^ 4 - b 1 ^ 4) = N ^ 4 →
      w (v132842 D b 1 3) < E * N ^ 2 ∧ w (m768693 D δ b 0) < E * N ^ 3) := by
  have hM : 0 < E * N ^ 3 := mul_pos hE (pow_pos hN 3)
  have w745021 : E ^ 2 * N ^ 6 = (E * N ^ 3) ^ 2 := by rw [mul_pow, ← pow_mul]
  have w727196 : E * N ^ 7 = E * N ^ 3 * N ^ 4 := by rw [mul_assoc, ← pow_add]
  have w694113 : E * N ^ 3 = N * (E * N ^ 2) := by rw [mul_left_comm, ← pow_succ']
  have hx : ∀ i j k, w (b i * v132842 D b j k) ≤ E * N ^ 3 := by
    intro i j k
    rw [map_mul, hb i, w694113]
    exact mul_le_mul_of_nonneg_left (w618899 j k) zero_le'
  have w740289 : ∀ i (x : F), w (b i * x) < E * N ^ 3 → w x < E * N ^ 2 := by
    intro i x hx'
    rw [map_mul, hb i, w694113] at hx'
    by_contra hc
    push_neg at hc
    exact absurd hx' (not_lt.mpr (mul_le_mul_of_nonneg_left hc zero_le'))
  rw [w745021] at h1
  rw [w727196] at h2 h3
  refine ⟨fun hP hR => ?_, fun hR hP => ?_⟩
  · obtain ⟨hC, hn'⟩ := w231532 w _ _ _ _ _ _ _ hM hn (hx 2 1 3) hP hR h1 h3
    exact ⟨w740289 1 _ hC, hn'⟩
  · have w860464 : w (m768693 D δ b 0 ^ 2 + (b 1 * v132842 D b 2 3) * (b 2 * v132842 D b 1 3)) <
        (E * N ^ 3) ^ 2 := by
      rw [mul_comm (b 1 * _)]
      exact h1
    obtain ⟨hC, hn'⟩ := w231532 w _ _ _ _ _ _ _ hM hn (hx 1 2 3) hR hP w860464 h2
    exact ⟨w740289 2 _ hC, hn'⟩

theorem w827892 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (E N : Γ)
    (hE : 0 < E) (hN : 0 < N) (hb : ∀ i, w (b i) = N) (hep : E ≤ f670928 D w b)
    (hbe : w (b 0 ^ 8 - b 1 ^ 8) < N ^ 8) (w254759 : w (v132842 D b 0 1) < E * N ^ 2)
    (h23 : w (v132842 D b 2 3) < E * N ^ 2) (hmi : ∀ k, w (m768693 D δ b k) < E * N ^ 3) :
    w022940 D w δ b := by
  have hnA : n746359 w b = N := w322792 w b N hb
  have hem : e721402 w b = 1 := by
    rw [e721402, hnA, hb 0, hb 1, max_self, div_self hN.ne']
  unfold w022940
  rw [if_neg (by rw [hem]; exact lt_irrefl 1)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hx : ∀ i, w (w023256 b i) = N := by
      intro i
      fin_cases i <;> simp [w023256, hb]
    rw [e721402, w322792 w _ N hx, hx 0, hx 1, max_self, div_self hN.ne']
  · rw [o097893, v641011, hnA, div_lt_iff₀ (pow_pos hN 8), one_mul]
    exact hbe
  · refine lt_of_lt_of_le ?_ hep
    rw [o153732, hnA, div_lt_iff₀ (pow_pos hN 2)]
    exact max_lt w254759 h23
  · refine lt_of_lt_of_le ?_ hep
    unfold w874362
    rw [Finset.sup_lt_iff (by simpa using hE)]
    intro k _
    rw [w544947, hnA, div_lt_iff₀ (pow_pos hN 3)]
    exact hmi k

theorem w377551 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ¬ ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (hX : X = f670928 D S.w579066 a ^ 2) (hjm : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a)
    (w247376 : ∀ k, w743370 D S.w579066 S.δ0 (w021641 k a) ≤ S.w579066 2 * f670928 D S.w579066 a ^ 2)
    (w264725 : ∀ i, S.w579066 (a i) = n746359 S.w579066 a)
    (w872473 : ∀ k, S.w579066 (m768693 D S.δ0 (w021641 k a) 0 ^ 2 +
        (w021641 k a 2 * v132842 D (w021641 k a) 1 3) * (w021641 k a 1 * v132842 D (w021641 k a) 2 3)) <
          f670928 D S.w579066 a ^ 2 * n746359 S.w579066 a ^ 6 ∧
      S.w579066 (m768693 D S.δ0 (w021641 k a) 0 * (w021641 k a 0 ^ 4 - w021641 k a 2 ^ 4) -
        (w021641 k a 0 ^ 4 - w021641 k a 1 ^ 4) * (w021641 k a 2 * v132842 D (w021641 k a) 1 3)) <
          f670928 D S.w579066 a * n746359 S.w579066 a ^ 7)
    (w347094 : ∀ k, S.w579066 (m768693 D S.δ0 (w021641 k a) 0 * (w021641 k a 0 ^ 4 - w021641 k a 1 ^ 4) -
        (w021641 k a 0 ^ 4 - w021641 k a 2 ^ 4) * (w021641 k a 1 * v132842 D (w021641 k a) 2 3)) <
          f670928 D S.w579066 a * n746359 S.w579066 a ^ 7) :
    S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 := by
  obtain ⟨N, w070265⟩ : ∃ N, n746359 S.w579066 a = N := ⟨_, rfl⟩
  obtain ⟨E, w426862⟩ : ∃ E, f670928 D S.w579066 a = E := ⟨_, rfl⟩
  rw [w070265] at w264725 hO w872473 w347094 ⊢
  rw [w426862] at hjm w872473 w347094
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have w595136 : N ≠ 0 := by
    rw [← w264725 0]
    simpa using hs.ne 0
  have hN : 0 < N := zero_lt_iff.mpr w595136
  have w618899 : ∀ i j, S.w579066 (v132842 D a i j) ≤ E * N ^ 2 := by
    intro i j
    rw [← w426862, f670928, w070265, div_mul_cancel₀ _ (pow_ne_zero _ w595136)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have w655835 : 0 < E := by
    have w254759 : S.w579066 (v132842 D a 0 1) ≠ 0 := by simpa using hs.w727026 0 1 (by decide)
    refine zero_lt_iff.mpr fun hE => w254759 (le_antisymm ?_ zero_le')
    simpa [hE] using w618899 0 1
  have hmi : ∀ k, S.w579066 (m768693 D S.δ0 a k) ≤ E * N ^ 3 := by
    intro k
    have := le_trans (Finset.le_sup (f := w544947 D S.w579066 S.δ0 a) (Finset.mem_univ k)) hjm
    rwa [w544947, w070265, div_le_iff₀ (pow_pos hN 3)] at this
  have w848249 : ∀ i, S.w579066 (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, w264725]
  have hle : ∀ i j, S.w579066 (a i ^ 4 - a j ^ 4) ≤ N ^ 4 := fun i j =>
    le_trans (Valuation.map_sub _ _ _) (max_le (w848249 i).le (w848249 j).le)
  have w376869 : ∀ i j, S.w579066 (a i ^ 4 - a j ^ 4) < N ^ 4 → S.w579066 (a i ^ 8 - a j ^ 8) < N ^ 8 := by
    intro i j h
    have e : a i ^ 8 - a j ^ 8 = (a i ^ 4 - a j ^ 4) * (a i ^ 4 + a j ^ 4) := by ring
    have hs' : S.w579066 (a i ^ 4 + a j ^ 4) ≤ N ^ 4 :=
      le_trans (Valuation.map_add _ _ _) (max_le (w848249 i).le (w848249 j).le)
    rw [e, map_mul, show N ^ 8 = N ^ 4 * N ^ 4 by rw [← pow_add]]
    calc _ ≤ S.w579066 (a i ^ 4 - a j ^ 4) * N ^ 4 := mul_le_mul_of_nonneg_left hs' zero_le'
      _ < N ^ 4 * N ^ 4 := mul_lt_mul_of_pos_right h (pow_pos hN 4)
  have h4 : ∀ i j, S.w579066 (a i ^ 8 - a j ^ 8) < N ^ 8 → S.w579066 (a i ^ 4 - a j ^ 4) < N ^ 4 := by
    intro i j h
    refine w150777 S.w579066 h2 _ _ (N ^ 4) (w848249 i).le (w848249 j).le ?_
    have e1 : ∀ x : F, (x ^ 4) ^ 2 = x ^ 8 := fun x => by ring
    rw [e1, e1, ← pow_mul]
    exact h
  have h1 : ∀ i j, S.w579066 (a i ^ 4 - a j ^ 4) < N ^ 4 → S.w579066 (a i - a j) < N := fun i j h =>
    w816736 S.w579066 h2 _ _ N (w264725 i).le (w264725 j).le h
  have w358084 : ¬ (S.w579066 (a 0 ^ 4 - a 1 ^ 4) < N ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) < N ^ 4) := by
    rintro ⟨hP, hR⟩
    apply hO
    have w687945 : S.w579066 (a 3 ^ 4 - a 0 ^ 4) < N ^ 4 := by
      apply h4
      have e : a 3 ^ 8 - a 0 ^ 8 = -(a 0 ^ 8 - a 1 ^ 8) - (a 0 ^ 8 - a 2 ^ 8) := by
        linear_combination hs.eq
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ (w376869 0 2 hR))
      rw [Valuation.map_neg]
      exact w376869 0 1 hP
    have hd : ∀ i, S.w579066 (a i - a 0) < N := by
      intro i
      fin_cases i
      · simpa using hN
      · rw [Valuation.map_sub_swap]
        exact h1 0 1 hP
      · rw [Valuation.map_sub_swap]
        exact h1 0 2 hR
      · exact h1 3 0 w687945
    intro i j
    have e : a i - a j = (a i - a 0) - (a j - a 0) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hd i) (hd j))
  have w063764 : ∀ k, ∃ σ : Fin 4 → Fin 4, w021641 k a = a ∘ σ := by
    intro k
    fin_cases k
    · exact ⟨id, rfl⟩
    · exact ⟨![1, 0, 3, 2], by funext i; fin_cases i <;> rfl⟩
    · exact ⟨![2, 3, 0, 1], by funext i; fin_cases i <;> rfl⟩
    · exact ⟨![3, 2, 1, 0], by funext i; fin_cases i <;> rfl⟩
  have hI := fun k => w705759 D S.w579066 S.δ0 (w021641 k a) E N w655835 hN
    (by obtain ⟨σ, hσ⟩ := w063764 k; rw [hσ]; exact fun i => w264725 (σ i))
    (by obtain ⟨σ, hσ⟩ := w063764 k; rw [hσ]; exact fun i j => w618899 (σ i) (σ j))
    (by rw [w949389]; exact hmi k) (w872473 k).1 (w872473 k).2 (w347094 k)
  have hPf : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = N ^ 4 := by
    by_contra w713276
    have hP := lt_of_le_of_ne (hle 0 1) w713276
    have hR : S.w579066 (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 := by
      by_contra hne'
      exact w358084 ⟨hP, lt_of_le_of_ne (hle 0 2) hne'⟩
    have h23 : S.w579066 (a 2 ^ 4 - a 3 ^ 4) < N ^ 4 := by
      apply h4
      have e : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -hs.eq
      rw [e]
      exact w376869 0 1 hP
    have h13 : S.w579066 (a 1 ^ 4 - a 3 ^ 4) = N ^ 4 := by
      have e : a 1 ^ 4 - a 3 ^ 4 =
          (a 0 ^ 4 - a 2 ^ 4) + (-(a 0 ^ 4 - a 1 ^ 4) + (a 2 ^ 4 - a 3 ^ 4)) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_, hR]
      rw [hR]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (by rw [Valuation.map_neg]; exact hP) h23)
    obtain ⟨q0, m0⟩ := (hI 0).1 hP hR
    obtain ⟨-, m1⟩ := (hI 1).1
      (by show S.w579066 (a 1 ^ 4 - a 0 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact hP)
      (by show S.w579066 (a 1 ^ 4 - a 3 ^ 4) = N ^ 4; exact h13)
    obtain ⟨w105579, w066881⟩ := (hI 2).1
      (by show S.w579066 (a 2 ^ 4 - a 3 ^ 4) < N ^ 4; exact h23)
      (by show S.w579066 (a 2 ^ 4 - a 0 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact hR)
    obtain ⟨-, w894543⟩ := (hI 3).1
      (by show S.w579066 (a 3 ^ 4 - a 2 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact h23)
      (by show S.w579066 (a 3 ^ 4 - a 1 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact h13)
    rw [w949389] at m0 m1 w066881 w894543
    have w959590 : S.w579066 (v132842 D a 2 3) < E * N ^ 2 := q0
    have w248954 : S.w579066 (v132842 D a 0 1) < E * N ^ 2 := w105579
    apply ho.1
    refine ⟨(0, false), ?_⟩
    have hch : v157470 a (algebraMap K F z) (0, false) = a := rfl
    rw [hch]
    refine w827892 D S.w579066 S.δ0 a E N w655835 hN w264725 w426862.ge (w376869 0 1 hP) w248954 w959590 ?_
    intro k
    fin_cases k
    exacts [m0, m1, w066881, w894543]
  have w897961 : S.w579066 (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 := by
    by_contra w713276
    have hR := lt_of_le_of_ne (hle 0 2) w713276
    have h31 : S.w579066 (a 3 ^ 4 - a 1 ^ 4) < N ^ 4 := by
      apply h4
      have e : a 3 ^ 8 - a 1 ^ 8 = -(a 0 ^ 8 - a 2 ^ 8) := by linear_combination hs.eq
      rw [e, Valuation.map_neg]
      exact w376869 0 2 hR
    have h23 : S.w579066 (a 2 ^ 4 - a 3 ^ 4) = N ^ 4 := by
      have e : a 2 ^ 4 - a 3 ^ 4 =
          (a 0 ^ 4 - a 1 ^ 4) + (-(a 0 ^ 4 - a 2 ^ 4) - (a 3 ^ 4 - a 1 ^ 4)) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_, hPf]
      rw [hPf]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
        (max_lt (by rw [Valuation.map_neg]; exact hR) h31)
    obtain ⟨q0, m0⟩ := (hI 0).2 hR hPf
    obtain ⟨w087246, m1⟩ := (hI 1).2
      (by show S.w579066 (a 1 ^ 4 - a 3 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact h31)
      (by show S.w579066 (a 1 ^ 4 - a 0 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact hPf)
    obtain ⟨-, w066881⟩ := (hI 2).2
      (by show S.w579066 (a 2 ^ 4 - a 0 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact hR)
      (by show S.w579066 (a 2 ^ 4 - a 3 ^ 4) = N ^ 4; exact h23)
    obtain ⟨-, w894543⟩ := (hI 3).2
      (by show S.w579066 (a 3 ^ 4 - a 1 ^ 4) < N ^ 4; exact h31)
      (by show S.w579066 (a 3 ^ 4 - a 2 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact h23)
    rw [w949389] at m0 m1 w066881 w894543
    have hm : ∀ k, S.w579066 (m768693 D S.δ0 a k) < E * N ^ 3 := by
      intro k
      fin_cases k
      exacts [m0, m1, w066881, w894543]
    have w210787 : S.w579066 (v132842 D a 1 3) < E * N ^ 2 := q0
    have w308836 : S.w579066 (v132842 D a 0 2) < E * N ^ 2 := w087246
    apply ho.1
    refine ⟨(1, false), ?_⟩
    have hch : v157470 a (algebraMap K F z) (1, false) = a ∘ ![0, 2, 1, 3] := by
      funext i
      fin_cases i <;> rfl
    rw [hch]
    have hσ : ∀ x : Fin 4, (![0, 2, 1, 3] : Fin 4 → Fin 4) (![0, 2, 1, 3] x) = x := by decide
    obtain ⟨-, hep⟩ := w795777 D S.w579066 a _ hσ
    refine w827892 D S.w579066 S.δ0 _ E N w655835 hN (fun i => w264725 _) (hep.trans w426862).ge
      (by show S.w579066 (a 0 ^ 8 - a 2 ^ 8) < N ^ 8; exact w376869 0 2 hR) w308836 w210787 ?_
    intro k
    rw [w299605]
    exact hm _
  exact ⟨hPf, w897961⟩

theorem w254544 {x y X Y : Γ} (hx : x ≤ X) (hy : y < Y) (hX : X ≠ 0) :
    x * y < X * Y :=
  lt_of_le_of_lt (mul_le_mul' hx le_rfl) (mul_lt_mul_of_pos_left hy (zero_lt_iff.2 hX))

theorem w086297 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (c i) = N) : n746359 w c = N := by
  unfold n746359
  simp only [h]
  exact Finset.sup_const Finset.univ_nonempty N

theorem w676296 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (c i) = N) (hN : N ≠ 0) : e721402 w c = 1 := by
  unfold e721402
  rw [w086297 w c N h, h 0, h 1, max_self, div_self hN]

theorem w570260 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (hN : n746359 w a ≠ 0) (i j : Fin 4) :
    w (v132842 D a i j) ≤ f670928 D w a * n746359 w a ^ 2 := by
  unfold f670928
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2)) (Finset.mem_univ (i, j))

theorem w288218 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (Y : Γ) (hN : n746359 w a ≠ 0)
    (h : ∀ i j, w (v132842 D a i j) ≤ Y * n746359 w a ^ 2) : f670928 D w a ≤ Y := by
  unfold f670928
  rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hN))]
  exact Finset.sup_le fun q _ => h q.1 q.2

theorem w363018 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a c : Fin 4 → F) (hN : n746359 w a ≠ 0)
    (hc : ∀ i, ∃ j, c i = a j) (i j : Fin 4) :
    w (v132842 D c i j) ≤ f670928 D w a * n746359 w a ^ 2 := by
  obtain ⟨i', hi⟩ := hc i
  obtain ⟨j', hj⟩ := hc j
  have e : v132842 D c i j = v132842 D a i' j' := by simp only [v132842, hi, hj]
  rw [e]
  exact w570260 D w a hN i' j'

theorem w851191 {F : Type} [Field F] (a : Fin 4 → F) (k i : Fin 4) :
    ∃ j, w021641 k a i = a j := by
  fin_cases k <;> fin_cases i <;> simp [w021641, w023256]

theorem w054034 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a c : Fin 4 → F) (σ : Fin 4 → Fin 4) (hc : ∀ i, D (c i) = 0)
    (i j : Fin 4) :
    v132842 D (fun k => c k * a (σ k)) i j = c i * c j * v132842 D a (σ i) (σ j) := by
  simp only [v132842, Derivation.leibniz, hc, smul_eq_mul, mul_zero, add_zero]
  ring

theorem w207911 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N E : Γ)
    (hx : w x = N) (hy : w y ≤ E * N ^ 2) : w (x * y) ≤ E * N ^ 3 := by
  rw [map_mul, hx]
  calc N * w y ≤ N * (E * N ^ 2) := mul_le_mul' le_rfl hy
    _ = E * N ^ 3 := by rw [mul_left_comm, ← pow_succ']

theorem w702506 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N E : Γ)
    (hE : E ≠ 0) (hN : N ≠ 0) (hx : w x ≤ E * N ^ 2) (hy : w y < N) :
    w (x * y) < E * N ^ 3 := by
  rw [map_mul, show E * N ^ 3 = E * N ^ 2 * N by rw [mul_assoc, ← pow_succ]]
  exact w254544 hx hy (mul_ne_zero hE (pow_ne_zero 2 hN))

theorem w955508 {F : Type} [Field F] (w : Valuation F Γ) (x u : F) (N : Γ)
    (hN : N ≠ 0) (hx : w x = N) (hu : w u < 1) : w (x * u) < N := by
  rw [map_mul, hx]
  calc N * w u < N * 1 := mul_lt_mul_of_pos_left hu (zero_lt_iff.2 hN)
    _ = N := mul_one N

theorem w696796 {F : Type} [Field F] (w : Valuation F Γ) (n A : F) (T : Γ)
    (h2 : w 2 < 1) (hT : T ≠ 0) (h : w (n - A) < T) (hA : w A ≤ T) : w (-n - A) < T := by
  have e : -n - A = -(n - A) - 2 * A := by ring
  rw [e]
  refine Valuation.map_sub_lt _ (by rw [Valuation.map_neg]; exact h) ?_
  have h' := w254544 hA h2 hT
  rw [mul_one] at h'
  rwa [map_mul, mul_comm]

theorem w615520 {F : Type} [Field F] (w : Valuation F Γ) (T M : Γ) (hT : T ≠ 0)
    (hM : M ≠ 0) (n A C P R : F) (hP : w P = M) (w586463 : w (R - P) < M) (w914168 : w A ≤ T)
    (h2 : w (n * R - P * A) < T * M) (h3 : w (n * P - R * C) < T * M) :
    w (n - A) < T ∧ w (n - C) < T := by
  have w646646 : (0 : Γ) < M := zero_lt_iff.2 hM
  have hR : w R = M := by
    have e : R = P + (R - P) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hP]; exact w586463), hP]
  have hn : w n ≤ T := by
    have h1 : w (n * R) ≤ T * M := by
      have e : n * R = (n * R - P * A) + P * A := by ring
      rw [e]
      refine Valuation.map_add_le _ h2.le ?_
      rw [map_mul, hP, mul_comm M]
      exact mul_le_mul' w914168 le_rfl
    rw [map_mul, hR] at h1
    exact (mul_le_mul_iff_of_pos_right w646646).1 h1
  have w387345 : w (n * (R - P)) < T * M := by
    rw [map_mul]; exact w254544 hn w586463 hT
  constructor
  · have e : P * (n - A) = (n * R - P * A) - n * (R - P) := by ring
    have h : w (P * (n - A)) < T * M := by rw [e]; exact Valuation.map_sub_lt _ h2 w387345
    rw [map_mul, hP, mul_comm T M] at h
    exact (mul_lt_mul_iff_of_pos_left w646646).1 h
  · have e : R * (n - C) = (n * P - R * C) + n * (R - P) := by ring
    have h : w (R * (n - C)) < T * M := by rw [e]; exact Valuation.map_add_lt _ h3 w387345
    rw [map_mul, hR, mul_comm T M] at h
    exact (mul_lt_mul_iff_of_pos_left w646646).1 h
theorem w423881 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (ζ : F)
    (h2 : w 2 < 1) (w739633 : (2 : F) ≠ 0) (hA : v090508 2 w δ) (hz : ζ ^ 8 = -1) :
    w (4 * δ ζ - ζ) < 1 := by
  have w503105 : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 w739633)
  have hmul : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    intro g h; simpa only [Nat.cast_ofNat] using hA.mul g h
  have w081924 : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := by
    intro g h; simpa only [Nat.cast_ofNat] using hA.add g h
  have hpr : w (δ 2 - 2) ≤ w 2 * w 2 := by simpa only [Nat.cast_ofNat] using hA.prime
  have hζ : w ζ = 1 := by
    have w376869 : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, hz, Valuation.map_neg, map_one, one_pow]
    exact pow_left_injective (by norm_num) w376869
  have hι : w (ζ ^ 4) = 1 := by rw [map_pow, hζ, one_pow]
  have w180760 : (1 + ζ ^ 4) * (1 + ζ ^ 4) = 2 * ζ ^ 4 := by linear_combination hz
  have hs : w (1 + ζ ^ 4) * w (1 + ζ ^ 4) = w 2 := by
    rw [← map_mul, w180760, map_mul, hι, mul_one]
  have hs1 : w (1 + ζ ^ 4) ≤ 1 := Valuation.map_add_le _ (le_of_eq (map_one w)) (le_of_eq hι)
  have hs0 : w (1 + ζ ^ 4) < 1 := by
    by_contra h
    have h' : 1 ≤ w (1 + ζ ^ 4) := le_of_not_gt h
    have h'' := mul_le_mul' h' h'
    rw [one_mul, hs] at h''
    exact absurd h2 (not_lt.2 h'')
  have w110546 : w (δ 1) ≤ w 2 := by
    have h := hmul 1 1
    rwa [show δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 by rw [mul_one]; ring, Valuation.map_neg,
      map_one, mul_one, mul_one] at h
  have e1 := hmul (1 + ζ ^ 4) (1 + ζ ^ 4)
  rw [w180760, hs] at e1
  have e2 := w081924 1 (ζ ^ 4)
  rw [map_one, hι, max_self, mul_one] at e2
  have w694113 := hmul 2 (ζ ^ 4)
  rw [hι, mul_one] at w694113
  have key : 2 * ζ ^ 4 * (δ (ζ ^ 4) - 1) =
      (δ (2 * ζ ^ 4) - 2 * δ (ζ ^ 4) - ζ ^ 4 * δ 2) -
      (δ (2 * ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4)) -
      2 * (1 + ζ ^ 4) * (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4)) - 2 * (1 + ζ ^ 4) * δ 1 +
      ζ ^ 4 * (δ 2 - 2) := by ring
  have hb : w (2 * ζ ^ 4 * (δ (ζ ^ 4) - 1)) ≤ w 2 * w 2 := by
    rw [key]
    have t2 : w (2 * (1 + ζ ^ 4) * (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4))) ≤ w 2 * w 2 := by
      rw [map_mul, map_mul]
      calc w 2 * w (1 + ζ ^ 4) * w (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4)) ≤ w 2 * 1 * w 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hs1) e2
        _ = w 2 * w 2 := by rw [mul_one]
    have w823203 : w (2 * (1 + ζ ^ 4) * δ 1) ≤ w 2 * w 2 := by
      rw [map_mul, map_mul]
      calc w 2 * w (1 + ζ ^ 4) * w (δ 1) ≤ w 2 * 1 * w 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hs1) w110546
        _ = w 2 * w 2 := by rw [mul_one]
    have w748634 : w (ζ ^ 4 * (δ 2 - 2)) ≤ w 2 * w 2 := by rw [map_mul, hι, one_mul]; exact hpr
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _
      (Valuation.map_sub_le _ w694113 e1) t2) w823203) w748634
  have hdi : w (δ (ζ ^ 4) - 1) ≤ w 2 := by
    rw [map_mul, map_mul, hι, mul_one] at hb
    exact (mul_le_mul_iff_of_pos_left w503105).1 hb
  have f1 := hmul ζ ζ
  simp only [hζ, mul_one] at f1
  have f2 := hmul (ζ * ζ) (ζ * ζ)
  rw [show ζ * ζ * (ζ * ζ) = ζ ^ 4 by ring] at f2
  simp only [map_mul, hζ, mul_one] at f2
  have w637900 : w (1 - ζ ^ 4) < 1 := by
    rw [show 1 - ζ ^ 4 = 2 - (1 + ζ ^ 4) by ring]
    exact Valuation.map_sub_lt _ h2 hs0
  have w362322 : ζ ^ 3 * (4 * δ ζ - ζ) = (δ (ζ ^ 4) - 1) -
      (δ (ζ ^ 4) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ)) -
      2 * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) + (1 - ζ ^ 4) := by ring
  have hb2 : w (ζ ^ 3 * (4 * δ ζ - ζ)) < 1 := by
    rw [w362322]
    have t1 : w (δ (ζ ^ 4) - 1) < 1 := lt_of_le_of_lt hdi h2
    have t2 : w (δ (ζ ^ 4) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ)) < 1 :=
      lt_of_le_of_lt f2 h2
    have w823203 : w (2 * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ)) < 1 := by
      simp only [map_mul, hζ, mul_one]
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le' h2 (le_of_lt (lt_of_le_of_lt f1 h2))
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _ t1 t2) w823203) w637900
  rwa [map_mul, map_pow, hζ, one_pow, one_mul] at hb2

theorem w804816 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (ζ x : F)
    (h2 : w 2 < 1) (hA : v090508 2 w δ) (hζ : w ζ = 1) (hx : w x ≠ 0) :
    w (4 * (δ (ζ * x) - ζ * δ x - x * δ ζ)) < w x := by
  have hm : w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ w 2 * (w ζ * w x) := by
    simpa only [Nat.cast_ofNat] using hA.mul ζ x
  rw [hζ, one_mul] at hm
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    have h := mul_le_mul' h2.le h2.le
    rwa [one_mul] at h
  rw [map_mul]
  calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (w 2 * w x) := mul_le_mul' h4 hm
    _ = w 2 * w x := one_mul _
    _ < 1 * w x := mul_lt_mul_of_pos_right h2 (zero_lt_iff.2 hx)
    _ = w x := one_mul _

theorem w563478 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    m768693 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 0 =
      ζ ^ 2 * (-(m768693 D δ (w021641 0 a) 0) - w021641 0 a 2 * v132842 D (w021641 0 a) 1 3) -
      ζ * (v132842 D a 1 3 * (a 2 * (4 * δ ζ - ζ)) +
        v132842 D a 1 2 * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) +
        v132842 D a 2 3 * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ))) := by
  simp [m768693, v015178, Matrix.det_fin_three, Fin.succAbove, w021641, w023256, v132842, hD]
  ring

theorem w530353 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    m768693 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 1 =
      ζ * (m768693 D δ (w021641 3 a) 0 - w021641 3 a 2 * v132842 D (w021641 3 a) 1 3) +
      v132842 D a 0 2 * (a 1 * (4 * δ ζ - ζ) + 4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) := by
  simp [m768693, v015178, Matrix.det_fin_three, Fin.succAbove, w021641, w023256, v132842, hD]
  ring

theorem w887904 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    m768693 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 2 =
      ζ ^ 2 * (-(m768693 D δ (w021641 2 a) 0) - w021641 2 a 2 * v132842 D (w021641 2 a) 1 3) +
      ζ * (v132842 D a 1 3 * (a 0 * (4 * δ ζ - ζ)) +
        v132842 D a 1 0 * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) +
        v132842 D a 0 3 * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ))) := by
  simp [m768693, v015178, Matrix.det_fin_three, Fin.succAbove, w021641, w023256, v132842, hD]
  ring

theorem w206366 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    m768693 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 3 =
      ζ * (m768693 D δ (w021641 1 a) 0 - w021641 1 a 2 * v132842 D (w021641 1 a) 1 3) -
      v132842 D a 0 2 * (a 3 * (4 * δ ζ - ζ) + 4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) := by
  simp [m768693, v015178, Matrix.det_fin_three, Fin.succAbove, w021641, w023256, v132842, hD]
  ring

theorem w369176 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ¬ ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (hX : X = f670928 D S.w579066 a ^ 2) (hjm : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a)
    (w247376 : ∀ k, w743370 D S.w579066 S.δ0 (w021641 k a) ≤ S.w579066 2 * f670928 D S.w579066 a ^ 2)
    (w264725 : ∀ i, S.w579066 (a i) = n746359 S.w579066 a)
    (w872473 : ∀ k, S.w579066 (m768693 D S.δ0 (w021641 k a) 0 ^ 2 +
        (w021641 k a 2 * v132842 D (w021641 k a) 1 3) * (w021641 k a 1 * v132842 D (w021641 k a) 2 3)) <
          f670928 D S.w579066 a ^ 2 * n746359 S.w579066 a ^ 6 ∧
      S.w579066 (m768693 D S.δ0 (w021641 k a) 0 * (w021641 k a 0 ^ 4 - w021641 k a 2 ^ 4) -
        (w021641 k a 0 ^ 4 - w021641 k a 1 ^ 4) * (w021641 k a 2 * v132842 D (w021641 k a) 1 3)) <
          f670928 D S.w579066 a * n746359 S.w579066 a ^ 7)
    (w347094 : ∀ k, S.w579066 (m768693 D S.δ0 (w021641 k a) 0 * (w021641 k a 0 ^ 4 - w021641 k a 1 ^ 4) -
        (w021641 k a 0 ^ 4 - w021641 k a 2 ^ 4) * (w021641 k a 1 * v132842 D (w021641 k a) 2 3)) <
          f670928 D S.w579066 a * n746359 S.w579066 a ^ 7) :
    S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 := by
  set w := S.w579066 with hw
  set δ := S.δ0 with hδ
  set ζ : F := algebraMap K F z with w629573
  set N := n746359 w a with w902749
  set E := f670928 D w a with w730890
  have h2 : w 2 < 1 := by simpa only [Nat.cast_ofNat] using S.small
  have w739633 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have w671926 : v090508 2 w δ := S.w121116
  have w714430 : ζ ^ 8 = -1 := by rw [w629573, ← map_pow, hz, map_neg, map_one]
  have hζ : w ζ = 1 := by
    have w376869 : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, w714430, Valuation.map_neg, map_one, one_pow]
    exact pow_left_injective (by norm_num) w376869
  have w339700 : ∀ x, D (ζ * x) = ζ * D x := by
    intro x
    rw [Derivation.leibniz, w629573, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have hN : N ≠ 0 := by rw [← w264725 0]; exact (Valuation.ne_zero_iff w).2 (hs.ne 0)
  have w618899 : ∀ i j, w (v132842 D a i j) ≤ E * N ^ 2 := w570260 D w a hN
  have hE : E ≠ 0 := by
    intro h0
    have h := w618899 0 1
    rw [h0, zero_mul] at h
    exact hs.w727026 0 1 (by decide) ((Valuation.zero_iff w).1 (le_antisymm h zero_le'))
  have hT : E * N ^ 3 ≠ 0 := mul_ne_zero hE (pow_ne_zero 3 hN)
  have w360284 : E * N ^ 3 = N * (E * N ^ 2) := by rw [mul_left_comm, ← pow_succ']
  have w864785 : w (a 1 ^ 4 - a 2 ^ 4) ≤ N ^ 4 :=
    Valuation.map_sub_le _ (le_of_eq (by rw [map_pow, w264725 1]))
      (le_of_eq (by rw [map_pow, w264725 2]))
  by_contra w713276
  have hlt : w (a 1 ^ 4 - a 2 ^ 4) < N ^ 4 := lt_of_le_of_ne w864785 w713276
  obtain ⟨w254759, w574193⟩ := w377551 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO w286148 hX
    hjm w247376 w264725 w872473 w347094
  have w393059 : (0 : Γ) < N ^ 8 := zero_lt_iff.2 (pow_ne_zero _ hN)
  have hsq : w ((a 1 ^ 4 - a 2 ^ 4) ^ 2) < N ^ 8 := by
    rw [map_pow, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]]
    exact pow_lt_pow_left₀ hlt zero_le' two_ne_zero
  have w895881 : ∀ x y : F, w x = N → w y = N → w (2 * (x ^ 4 * y ^ 4)) < N ^ 8 := by
    intro x y hx hy
    rw [map_mul, map_mul, map_pow, map_pow, hx, hy, ← pow_add]
    calc w 2 * N ^ (4 + 4) < 1 * N ^ (4 + 4) := mul_lt_mul_of_pos_right h2 w393059
      _ = N ^ 8 := one_mul _
  have w893897 : w (a 1 ^ 8 + a 2 ^ 8) < N ^ 8 := by
    rw [show a 1 ^ 8 + a 2 ^ 8 = (a 1 ^ 4 - a 2 ^ 4) ^ 2 + 2 * (a 1 ^ 4 * a 2 ^ 4) by ring]
    exact Valuation.map_add_lt _ hsq (w895881 _ _ (w264725 1) (w264725 2))
  have w214862 : w (a 0 ^ 4 - a 3 ^ 4) < N ^ 4 := by
    have e : (a 0 ^ 4 - a 3 ^ 4) ^ 2 =
        (a 1 ^ 4 - a 2 ^ 4) ^ 2 + 2 * (a 1 ^ 4 * a 2 ^ 4) - 2 * (a 0 ^ 4 * a 3 ^ 4) := by
      linear_combination hs.eq
    have h : w ((a 0 ^ 4 - a 3 ^ 4) ^ 2) < N ^ 8 := by
      rw [e]
      exact Valuation.map_sub_lt _ (Valuation.map_add_lt _ hsq (w895881 _ _ (w264725 1) (w264725 2)))
        (w895881 _ _ (w264725 0) (w264725 3))
    rw [map_pow, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at h
    exact lt_of_pow_lt_pow_left₀ 2 zero_le' h
  have h23 : w (a 2 ^ 4 - a 3 ^ 4) = N ^ 4 := by
    have hl : w (a 0 ^ 4 - a 3 ^ 4) < w (a 0 ^ 4 - a 2 ^ 4) := by rw [w574193]; exact w214862
    rw [show a 2 ^ 4 - a 3 ^ 4 = (a 0 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) by ring,
      w.map_sub_eq_of_lt_right hl, w574193]
  have w248363 : ∀ w219224 : Fin 4, w (w021641 w219224 a 0 ^ 4 - w021641 w219224 a 1 ^ 4) = N ^ 4 := by
    intro w219224
    fin_cases w219224 <;> simp [w021641, w023256] <;>
      first | exact w254759 | exact h23 | (rw [Valuation.map_sub_swap]; exact w254759) |
        (rw [Valuation.map_sub_swap]; exact h23)
  have w674219 : ∀ w219224 : Fin 4, w ((w021641 w219224 a 0 ^ 4 - w021641 w219224 a 2 ^ 4) -
      (w021641 w219224 a 0 ^ 4 - w021641 w219224 a 1 ^ 4)) < N ^ 4 := by
    intro w219224
    rw [show ∀ x y t : F, (x - t) - (x - y) = y - t from fun x y t => by ring]
    fin_cases w219224 <;> simp [w021641, w023256] <;>
      first | exact hlt | exact w214862 | (rw [Valuation.map_sub_swap]; exact hlt) |
        (rw [Valuation.map_sub_swap]; exact w214862)
  have w844260 : ∀ w219224 i, w (w021641 w219224 a i) = N := by
    intro w219224 i
    obtain ⟨j, hj⟩ := w851191 a w219224 i
    rw [hj]; exact w264725 j
  have w046923 : ∀ w219224 i j, w (v132842 D (w021641 w219224 a) i j) ≤ E * N ^ 2 := fun w219224 =>
    w363018 D w a (w021641 w219224 a) hN (w851191 a w219224)
  have w093010 : ∀ w219224, w (w021641 w219224 a 2 * v132842 D (w021641 w219224 a) 1 3) ≤ E * N ^ 3 := fun w219224 =>
    w207911 w _ _ N E (w844260 w219224 2) (w046923 w219224 1 3)
  have hrel : ∀ w219224, w (m768693 D δ (w021641 w219224 a) 0 - w021641 w219224 a 2 * v132842 D (w021641 w219224 a) 1 3) <
      E * N ^ 3 ∧ w (m768693 D δ (w021641 w219224 a) 0 - w021641 w219224 a 1 * v132842 D (w021641 w219224 a) 2 3) <
      E * N ^ 3 := by
    intro w219224
    have w586233 : E * N ^ 7 = E * N ^ 3 * N ^ 4 := by rw [mul_assoc, ← pow_add]
    have h2' := (w872473 w219224).2
    have w977972 := w347094 w219224
    rw [w586233] at h2' w977972
    exact w615520 w (E * N ^ 3) (N ^ 4) hT (pow_ne_zero _ hN) _ _ _ _ _ (w248363 w219224)
      (w674219 w219224) (w093010 w219224) h2' w977972
  have w468882 : w (v132842 D a 1 2) < E * N ^ 2 := by
    obtain ⟨w767234, w630840⟩ := hrel 0
    have e : a 3 * v132842 D a 1 2 =
        (m768693 D δ (w021641 0 a) 0 - w021641 0 a 1 * v132842 D (w021641 0 a) 2 3) -
        (m768693 D δ (w021641 0 a) 0 - w021641 0 a 2 * v132842 D (w021641 0 a) 1 3) := by
      simp only [w021641, v132842, Matrix.cons_val_zero]; ring
    have h : w (a 3 * v132842 D a 1 2) < E * N ^ 3 := by
      rw [e]; exact Valuation.map_sub_lt _ w630840 w767234
    rw [map_mul, w264725 3, w360284] at h
    exact (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 hN)).1 h
  have w013597 : w (v132842 D a 0 3) < E * N ^ 2 := by
    obtain ⟨hA1, w821773⟩ := hrel 1
    have e : a 2 * v132842 D a 0 3 =
        (m768693 D δ (w021641 1 a) 0 - w021641 1 a 1 * v132842 D (w021641 1 a) 2 3) -
        (m768693 D δ (w021641 1 a) 0 - w021641 1 a 2 * v132842 D (w021641 1 a) 1 3) := by
      simp [w021641, v132842]; ring
    have h : w (a 2 * v132842 D a 0 3) < E * N ^ 3 := by
      rw [e]; exact Valuation.map_sub_lt _ w821773 hA1
    rw [map_mul, w264725 2, w360284] at h
    exact (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 hN)).1 h
  have hu : w (4 * δ ζ - ζ) < 1 := w423881 w δ ζ h2 w739633 w671926 w714430
  have hr1 : w (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) < N := by
    rw [← w264725 1]
    exact w804816 w δ ζ (a 1) h2 w671926 hζ (by rw [w264725 1]; exact hN)
  have w030696 : w (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) < N := by
    rw [← w264725 3]
    exact w804816 w δ ζ (a 3) h2 w671926 hζ (by rw [w264725 3]; exact hN)
  have hau : ∀ i, w (a i * (4 * δ ζ - ζ)) < N := fun i =>
    w955508 w _ _ N hN (w264725 i) hu
  have w942729 : ∀ x y : F, w x ≤ E * N ^ 2 → w y < N → w (x * y) < E * N ^ 3 :=
    fun x y => w702506 w x y N E hE hN
  have hz2 : ∀ x : F, w (ζ ^ 2 * x) = w x := fun x => by rw [map_mul, map_pow, hζ, one_pow, one_mul]
  have w922698 : ∀ x : F, w (ζ * x) = w x := fun x => by rw [map_mul, hζ, one_mul]
  have hm0 : w (m768693 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 0) < E * N ^ 3 := by
    rw [w563478 D δ a ζ w339700]
    refine Valuation.map_sub_lt _ ?_ ?_
    · rw [hz2]; exact w696796 w _ _ _ h2 hT (hrel 0).1 (w093010 0)
    · rw [w922698]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (w942729 _ _ (w618899 1 3) (hau 2))
        (w942729 _ _ (w618899 1 2) w030696)) (w942729 _ _ (w618899 2 3) hr1)
  have hm1 : w (m768693 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 1) < E * N ^ 3 := by
    rw [w530353 D δ a ζ w339700]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [w922698]; exact (hrel 3).1
    · exact w942729 _ _ (w618899 0 2) (Valuation.map_add_lt _ (hau 1) hr1)
  have w304552 : w (m768693 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 2) < E * N ^ 3 := by
    rw [w887904 D δ a ζ w339700]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [hz2]; exact w696796 w _ _ _ h2 hT (hrel 2).1 (w093010 2)
    · rw [w922698]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (w942729 _ _ (w618899 1 3) (hau 0))
        (w942729 _ _ (w618899 1 0) w030696)) (w942729 _ _ (w618899 0 3) hr1)
  have w078760 : w (m768693 D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 3) < E * N ^ 3 := by
    rw [w206366 D δ a ζ w339700]
    refine Valuation.map_sub_lt _ ?_ ?_
    · rw [w922698]; exact (hrel 1).1
    · exact w942729 _ _ (w618899 0 2) (Valuation.map_add_lt _ (hau 3) w030696)
  apply ho.1
  refine ⟨(2, false), ?_⟩
  have hch : v157470 a ζ (2, false) = ![a 0, ζ * a 3, a 2, ζ * a 1] := rfl
  rw [hch]
  set b : Fin 4 → F := ![a 0, ζ * a 3, a 2, ζ * a 1] with w860044
  have w369194 : ∀ i, w (b i) = N := by
    intro i
    fin_cases i <;> simp [w860044, w922698, w264725]
  have w203463 : n746359 w b = N := w086297 w b N w369194
  have hem : e721402 w b = 1 := w676296 w b N w369194 hN
  have w532917 : ∀ i, w (w023256 b i) = N := by
    intro i
    fin_cases i <;> simp [w023256, w369194]
  have w643909 : ∀ i, D ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 0 := by
    intro i
    fin_cases i <;> simp [w629573]
  have hc1 : ∀ i, w ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 1 := by
    intro i
    fin_cases i <;> simp [hζ]
  have w466155 : ∀ i, (![0, 3, 2, 1] : Fin 4 → Fin 4) ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) = i := by
    intro i
    fin_cases i <;> rfl
  have hbf : b =
      fun k => (![1, ζ, 1, ζ] : Fin 4 → F) k * a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) := by
    rw [w860044]
    funext k
    fin_cases k <;> simp
  have hwb : ∀ i j, w (v132842 D b i j) =
      w (v132842 D a ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) ((![0, 3, 2, 1] : Fin 4 → Fin 4) j)) := by
    intro i j
    rw [hbf, w054034 D a _ _ w643909, map_mul, map_mul, hc1, hc1, one_mul, one_mul]
  have w186581 : ∀ i j, w (v132842 D b i j) ≤ f670928 D w b * N ^ 2 := by
    intro i j
    rw [← w203463]
    exact w570260 D w b (by rw [w203463]; exact hN) i j
  have w148147 : E ≤ f670928 D w b := by
    refine w288218 D w a (f670928 D w b) hN fun i j => ?_
    have h := w186581 ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) ((![0, 3, 2, 1] : Fin 4 → Fin 4) j)
    rwa [hwb, w466155, w466155] at h
  have hnn : o153732 D w b < f670928 D w b := by
    unfold o153732
    rw [w203463, div_lt_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hN)), hwb, hwb]
    have h21 : w (v132842 D a 2 1) = w (v132842 D a 1 2) := by
      rw [show v132842 D a 2 1 = -v132842 D a 1 2 by unfold v132842; ring, Valuation.map_neg]
    refine max_lt ?_ ?_
    · exact lt_of_lt_of_le (show w (v132842 D a 0 3) < E * N ^ 2 from w013597) (mul_le_mul' w148147 le_rfl)
    · refine lt_of_lt_of_le ?_ (mul_le_mul' w148147 le_rfl)
      show w (v132842 D a 2 1) < E * N ^ 2
      rw [h21]; exact w468882
  have w960581 : w874362 D w δ b < f670928 D w b := by
    refine lt_of_lt_of_le ?_ w148147
    unfold w874362
    rw [Finset.sup_lt_iff (lt_of_le_of_lt bot_le (zero_lt_iff.2 hE))]
    intro k _
    unfold w544947
    rw [w203463, div_lt_iff₀ (zero_lt_iff.2 (pow_ne_zero 3 hN))]
    fin_cases k
    · exact hm0
    · exact hm1
    · exact w304552
    · exact w078760
  unfold w022940
  rw [if_neg (by rw [hem]; exact lt_irrefl 1)]
  refine ⟨w676296 w (w023256 b) N w532917 hN, ?_, hnn, w960581⟩
  unfold o097893
  rw [w203463, div_lt_one₀ w393059]
  have hbe : v641011 b = a 1 ^ 8 + a 2 ^ 8 := by
    show a 0 ^ 8 - (ζ * a 3) ^ 8 = a 1 ^ 8 + a 2 ^ 8
    rw [mul_pow, w714430]
    linear_combination hs.eq
  rw [hbe]
  exact w893897

theorem w617388 {a b c d : Γ} (h1 : a ≤ b) (h2 : c < d) (hb : b ≠ 0) :
    a * c < b * d :=
  lt_of_le_of_lt (mul_le_mul' h1 (le_refl c)) (mul_lt_mul_of_pos_left h2 (zero_lt_iff.mpr hb))

theorem w676687 {a c d : Γ} (h : a * c < a * d) (ha : a ≠ 0) : c < d :=
  lt_of_mul_lt_mul_of_le₀ h (zero_lt_iff.mpr ha) le_rfl

theorem w840493 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {y : F} {M : Γ} (hy : w y ≤ M) (hM : M ≠ 0) : w (2 * y) < M := by
  rw [map_mul]
  calc w 2 * w y < 1 * M := by
        rw [mul_comm (w 2), mul_comm 1]; exact w617388 hy h2 hM
    _ = M := one_mul M

theorem w223530 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {X Q y : F} {M : Γ} (hM : M ≠ 0) (hQ : w Q = M ^ 4) (hy : w y ≤ M ^ 8)
    (hX : X - Q ^ 2 = 2 * y) : w X = M ^ 8 := by
  have w376242 : w (Q ^ 2) = M ^ 8 := by rw [map_pow, hQ, ← pow_mul]
  rw [← w376242]
  apply Valuation.map_eq_of_sub_lt
  rw [hX, w376242]
  exact w840493 w h2 hy (pow_ne_zero _ hM)

theorem w402380 {F : Type} [Field F] (w : Valuation F Γ) {x y U V e : F}
    {M E : Γ} (hU : w U = M) (hV : w V = M) (hM : M ≠ 0)
    (hs : w (x * U - y * V) < E * M) (hx : w (x - e * V) < E) : w (y - e * U) < E := by
  have w759487 : V * (y - e * U) = U * (x - e * V) - (x * U - y * V) := by ring
  have h1 : w (U * (x - e * V)) < M * E := by
    rw [map_mul, hU]; exact mul_lt_mul_of_pos_left hx (zero_lt_iff.mpr hM)
  have h2 : w (V * (y - e * U)) < M * E := by
    rw [w759487]; exact Valuation.map_sub_lt _ h1 (by rw [mul_comm M E]; exact hs)
  rw [map_mul, hV] at h2
  exact w676687 (by simpa using h2) hM

theorem w202955 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {x e U : F} {E : Γ} (hE : E ≠ 0) (he : w e * w U ≤ E) (hx : w (x - e * U) < E) :
    w (-x - e * U) < E := by
  have w759487 : -x - e * U = -(x - e * U) - 2 * (e * U) := by ring
  rw [w759487]
  refine Valuation.map_sub_lt _ (by rw [Valuation.map_neg]; exact hx) ?_
  exact w840493 w h2 (by rw [map_mul]; exact he) hE

theorem w234944 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {x y e w615437 w177911 w273140 : F} {E : Γ} (hE : E ≠ 0) (he : w e * w w177911 ≤ E)
    (hx : w (x - e * (w615437 + w177911)) < E) (hy : w (y - e * (w177911 + w273140)) < E) :
    w (x + y - e * (w615437 + w273140)) < E := by
  have w759487 : x + y - e * (w615437 + w273140) =
      (x - e * (w615437 + w177911)) + (y - e * (w177911 + w273140)) + 2 * (e * w177911) := by ring
  rw [w759487]
  exact Valuation.map_add_lt _ (Valuation.map_add_lt _ hx hy)
    (w840493 w h2 (by rw [map_mul]; exact he) hE)

theorem w123191 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x0 x1 w838305 w862646 w210787 w959590 n : F) {N E : Γ} (hN : N ≠ 0) (hE : E ≠ 0)
    (hx0 : w x0 = N) (hx1 : w x1 = N) (hx2 : w w838305 = N) (hx3 : w w862646 = N)
    (heq : x0 ^ 8 + w862646 ^ 8 = x1 ^ 8 + w838305 ^ 8)
    (w692786 : w w210787 ≤ E * N ^ 2) (w237631 : w w959590 ≤ E * N ^ 2)
    (h1 : w (n * (x0 ^ 4 - w838305 ^ 4) - (x0 ^ 4 - x1 ^ 4) * (w838305 * w210787)) < E * N ^ 7)
    (h3 : w (n * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - w838305 ^ 4) * (x1 * w959590)) < E * N ^ 7) :
    w (w210787 / (x1 * w862646) * (w838305 ^ 8 + w862646 ^ 8) - w959590 / (w838305 * w862646) * (x1 ^ 8 + w862646 ^ 8)) <
      E * N ^ 8 := by
  have w713276 : ∀ {x : F}, w x = N → x ≠ 0 := fun hx h0 => hN (by rw [← hx, h0, map_zero])
  have h4 : ∀ {x : F}, w x = N → w (x ^ 4) = N ^ 4 := fun hx => by rw [map_pow, hx]
  have w376869 : ∀ {x : F}, w x = N → w (x ^ 8) = N ^ 8 := fun hx => by rw [map_pow, hx]
  have hm : ∀ {x y : F}, w x = N → w y = N → w (x ^ 4 * y ^ 4) = N ^ 8 := fun hx hy => by
    rw [map_mul, h4 hx, h4 hy, ← pow_add]
  have hP : w (x0 ^ 4 - x1 ^ 4) ≤ N ^ 4 := Valuation.map_sub_le _ (h4 hx0).le (h4 hx1).le
  have hR : w (x0 ^ 4 - w838305 ^ 4) ≤ N ^ 4 := Valuation.map_sub_le _ (h4 hx0).le (h4 hx2).le
  have w722820 : w (x0 ^ 4 * x1 ^ 4 + w862646 ^ 8 - x1 ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (hm hx0 hx1).le (w376869 hx3).le) (w376869 hx1).le
  have w594193 : w (x0 ^ 4 * w838305 ^ 4 + w862646 ^ 8 - w838305 ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (hm hx0 hx2).le (w376869 hx3).le) (w376869 hx2).le
  have hA : w (w838305 * w210787) ≤ E * N ^ 3 := by
    rw [map_mul, hx2]
    calc N * w w210787 ≤ N * (E * N ^ 2) := mul_le_mul' (le_refl N) w692786
      _ = E * N ^ 3 := by rw [mul_left_comm, ← pow_succ']
  have hC : w (x1 * w959590) ≤ E * N ^ 3 := by
    rw [map_mul, hx1]
    calc N * w w959590 ≤ N * (E * N ^ 2) := mul_le_mul' (le_refl N) w237631
      _ = E * N ^ 3 := by rw [mul_left_comm, ← pow_succ']
  have w512847 : w (w838305 * w210787 * (x0 ^ 4 * x1 ^ 4 + w862646 ^ 8 - x1 ^ 8) -
      x1 * w959590 * (x0 ^ 4 * w838305 ^ 4 + w862646 ^ 8 - w838305 ^ 8)) ≤ E * N ^ 11 := by
    have w341140 : E * N ^ 3 * N ^ 8 = E * N ^ 11 := by rw [mul_assoc, ← pow_add]
    apply Valuation.map_sub_le
    · rw [map_mul, ← w341140]; exact mul_le_mul' hA w722820
    · rw [map_mul, ← w341140]; exact mul_le_mul' hC w594193
  have w341140 : N ^ 4 * (E * N ^ 7) = E * N ^ 11 := by rw [mul_left_comm, ← pow_add]
  have w530810 : E * N ^ 11 ≠ 0 := mul_ne_zero hE (pow_ne_zero _ hN)
  have hX : w (w838305 * w210787 * (w838305 ^ 8 + w862646 ^ 8) - x1 * w959590 * (x1 ^ 8 + w862646 ^ 8)) < E * N ^ 11 := by
    have w759487 : w838305 * w210787 * (w838305 ^ 8 + w862646 ^ 8) - x1 * w959590 * (x1 ^ 8 + w862646 ^ 8) =
        -(x0 ^ 4 - x1 ^ 4) * (n * (x0 ^ 4 - w838305 ^ 4) - (x0 ^ 4 - x1 ^ 4) * (w838305 * w210787)) +
        (x0 ^ 4 - w838305 ^ 4) * (n * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - w838305 ^ 4) * (x1 * w959590)) +
        2 * (w838305 * w210787 * (x0 ^ 4 * x1 ^ 4 + w862646 ^ 8 - x1 ^ 8) -
          x1 * w959590 * (x0 ^ 4 * w838305 ^ 4 + w862646 ^ 8 - w838305 ^ 8)) := by
      linear_combination (x1 * w959590 - w838305 * w210787) * heq
    rw [w759487]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) (w840493 w h2 w512847 w530810)
    · rw [map_mul, Valuation.map_neg, ← w341140]
      exact w617388 hP h1 (pow_ne_zero _ hN)
    · rw [map_mul, ← w341140]
      exact w617388 hR h3 (pow_ne_zero _ hN)
  have w157548 : (w210787 / (x1 * w862646) * (w838305 ^ 8 + w862646 ^ 8) - w959590 / (w838305 * w862646) * (x1 ^ 8 + w862646 ^ 8)) *
      (x1 * w838305 * w862646) = w838305 * w210787 * (w838305 ^ 8 + w862646 ^ 8) - x1 * w959590 * (x1 ^ 8 + w862646 ^ 8) := by
    field_simp [w713276 hx1, w713276 hx2, w713276 hx3]
  have w466624 : w (x1 * w838305 * w862646) = N ^ 3 := by
    rw [map_mul, map_mul, hx1, hx2, hx3, pow_three, mul_assoc]
  rw [← w157548, map_mul, w466624] at hX
  apply w676687 (a := N ^ 3) _ (pow_ne_zero _ hN)
  have w694113 : N ^ 3 * (E * N ^ 8) = E * N ^ 11 := by rw [mul_left_comm, ← pow_add]
  rw [w694113, mul_comm (N ^ 3)]
  exact hX

theorem w817275 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ¬ ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (hX : X = f670928 D S.w579066 a ^ 2) (hjm : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a)
    (w247376 : ∀ k, w743370 D S.w579066 S.δ0 (w021641 k a) ≤ S.w579066 2 * f670928 D S.w579066 a ^ 2)
    (w264725 : ∀ i, S.w579066 (a i) = n746359 S.w579066 a)
    (w872473 : ∀ k, S.w579066 (m768693 D S.δ0 (w021641 k a) 0 ^ 2 +
        (w021641 k a 2 * v132842 D (w021641 k a) 1 3) * (w021641 k a 1 * v132842 D (w021641 k a) 2 3)) <
          f670928 D S.w579066 a ^ 2 * n746359 S.w579066 a ^ 6 ∧
      S.w579066 (m768693 D S.δ0 (w021641 k a) 0 * (w021641 k a 0 ^ 4 - w021641 k a 2 ^ 4) -
        (w021641 k a 0 ^ 4 - w021641 k a 1 ^ 4) * (w021641 k a 2 * v132842 D (w021641 k a) 1 3)) <
          f670928 D S.w579066 a * n746359 S.w579066 a ^ 7)
    (w347094 : ∀ k, S.w579066 (m768693 D S.δ0 (w021641 k a) 0 * (w021641 k a 0 ^ 4 - w021641 k a 1 ^ 4) -
        (w021641 k a 0 ^ 4 - w021641 k a 2 ^ 4) * (w021641 k a 1 * v132842 D (w021641 k a) 2 3)) <
          f670928 D S.w579066 a * n746359 S.w579066 a ^ 7)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4) :
    ∃ e : F, S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a := by
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  set N := n746359 S.w579066 a with w070265
  set E := f670928 D S.w579066 a with w426862
  have hN : N ≠ 0 := by rw [← w264725 0]; exact (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have hsup : E * N ^ 2 = Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2) := by
    have w745764 : E = (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2)) / N ^ 2 := rfl
    rw [w745764]; exact div_mul_cancel₀ _ (pow_ne_zero _ hN)
  have w618899 : ∀ i j, S.w579066 (v132842 D a i j) ≤ E * N ^ 2 := fun i j => by
    rw [hsup]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hE : E ≠ 0 := by
    intro h0
    have w254759 := w618899 0 1
    rw [h0, zero_mul] at w254759
    exact hs.w727026 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm w254759 zero_le'))
  have h4 : ∀ i, S.w579066 (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, w264725]
  have w376869 : ∀ i, S.w579066 (a i ^ 8) = N ^ 8 := fun i => by rw [map_pow, w264725]
  have hm : ∀ i j, S.w579066 (a i ^ 4 * a j ^ 4) = N ^ 8 := fun i j => by
    rw [map_mul, h4, h4, ← pow_add]
  have w132607 : S.w579066 (a 0 ^ 8 + a 1 ^ 8) = N ^ 8 :=
    w223530 S.w579066 h2 hN h1.1 (hm 0 1).le (by ring)
  have w298944 : S.w579066 (a 2 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    w223530 S.w579066 h2 hN h1.1
      (Valuation.map_sub_le _ (Valuation.map_add_le _ (hm 0 1).le (w376869 3).le) (w376869 1).le)
      (by linear_combination (-1 : F) * hs.eq)
  have w890341 : S.w579066 (a 0 ^ 8 + a 2 ^ 8) = N ^ 8 :=
    w223530 S.w579066 h2 hN h1.2.1 (hm 0 2).le (by ring)
  have w628280 : S.w579066 (a 1 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    w223530 S.w579066 h2 hN h1.2.1
      (Valuation.map_sub_le _ (Valuation.map_add_le _ (hm 0 2).le (w376869 3).le) (w376869 2).le)
      (by linear_combination (-1 : F) * hs.eq)
  have w938489 : S.w579066 (a 1 ^ 8 + a 2 ^ 8) = N ^ 8 :=
    w223530 S.w579066 h2 hN h1.2.2 (hm 1 2).le (by ring)
  have w063648 : S.w579066 (a 0 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    w223530 S.w579066 h2 hN h1.2.2 (hm 1 2).le (by linear_combination hs.eq)
  have hu : ∀ i j, i ≠ j → S.w579066 (a i ^ 8 + a j ^ 8) = N ^ 8 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | assumption
        | (rw [add_comm]; assumption)
  obtain ⟨L, hL⟩ : ∃ L : Fin 4 → Fin 4 → F, ∀ i j, L i j = v132842 D a i j / (a i * a j) :=
    ⟨_, fun _ _ => rfl⟩
  have w301792 : ∀ i j, L j i = -L i j := fun i j => by
    rw [hL, hL]; simp only [v132842]; field_simp [hs.ne i, hs.ne j]; ring
  have w558846 : ∀ i j k, L i j + L j k = L i k := fun i j k => by
    rw [hL, hL, hL]; simp only [v132842]; field_simp [hs.ne i, hs.ne j, hs.ne k]; ring
  have w647010 : a 1 ^ 8 + a 3 ^ 8 ≠ 0 :=
    (Valuation.ne_zero_iff _).mp (by rw [w628280]; exact pow_ne_zero _ hN)
  obtain ⟨e, he⟩ : ∃ e : F, e = L 1 3 / (a 1 ^ 8 + a 3 ^ 8) := ⟨_, rfl⟩
  have w842380 : e * (a 1 ^ 8 + a 3 ^ 8) = L 1 3 := by rw [he]; exact div_mul_cancel₀ _ w647010
  have w381279 : S.w579066 (L 1 3) ≤ E := by
    have hp : L 1 3 * (a 1 * a 3) = v132842 D a 1 3 := by
      rw [hL]; exact div_mul_cancel₀ _ (mul_ne_zero (hs.ne 1) (hs.ne 3))
    have hw : S.w579066 (L 1 3) * N ^ 2 ≤ E * N ^ 2 := by
      have hq : S.w579066 (L 1 3) * N ^ 2 = S.w579066 (v132842 D a 1 3) := by
        rw [← hp, map_mul, map_mul, w264725, w264725, sq]
      rw [hq]; exact w618899 1 3
    by_contra hlt
    rw [not_le] at hlt
    exact absurd hw (not_le.mpr (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr (pow_ne_zero _ hN))))
  have hle : S.w579066 e * N ^ 8 ≤ E := by rw [← w628280, ← map_mul, w842380]; exact w381279
  have w744702 : ∀ i, S.w579066 e * S.w579066 (a i ^ 8) ≤ E := fun i => by rw [w376869]; exact hle
  have w268222 : ∀ i j, i ≠ j → S.w579066 e * S.w579066 (a i ^ 8 + a j ^ 8) ≤ E := fun i j hij => by
    rw [hu i j hij]; exact hle
  have w393059 : N ^ 8 ≠ 0 := pow_ne_zero _ hN
  have w117642 : S.w579066 (L 1 3 - e * (a 1 ^ 8 + a 3 ^ 8)) < E := by
    rw [w842380, sub_self, map_zero]; exact zero_lt_iff.mpr hE
  have c0 := w123191 S.w579066 h2 (a 0) (a 1) (a 2) (a 3) (v132842 D a 1 3) (v132842 D a 2 3)
    (m768693 D S.δ0 a 0) hN hE (w264725 0) (w264725 1) (w264725 2) (w264725 3) hs.eq (w618899 1 3) (w618899 2 3)
    (w872473 0).2 (w347094 0)
  rw [← hL, ← hL] at c0
  have w601984 : S.w579066 (L 2 3 - e * (a 2 ^ 8 + a 3 ^ 8)) < E :=
    w402380 S.w579066 w298944 w628280 w393059 c0 w117642
  have w078096 : S.w579066 (L 3 2 - e * (a 3 ^ 8 + a 2 ^ 8)) < E := by
    have := w202955 S.w579066 h2 hE (w268222 2 3 (by decide)) w601984
    rwa [← w301792, add_comm] at this
  have c1 := w123191 S.w579066 h2 (a 1) (a 0) (a 3) (a 2) (v132842 D a 0 2) (v132842 D a 3 2)
    (m768693 D S.δ0 (w021641 1 a) 0) hN hE (w264725 1) (w264725 0) (w264725 3) (w264725 2)
    (by linear_combination (-1 : F) * hs.eq) (w618899 0 2) (w618899 3 2) (w872473 1).2 (w347094 1)
  rw [← hL, ← hL, Valuation.map_sub_swap] at c1
  have w575055 : S.w579066 (L 0 2 - e * (a 0 ^ 8 + a 2 ^ 8)) < E :=
    w402380 S.w579066 w890341 (by rw [add_comm]; exact w298944) w393059 c1 w078096
  have w082367 : S.w579066 (L 1 2 - e * (a 1 ^ 8 + a 2 ^ 8)) < E := by
    rw [← w558846 1 3 2]; exact w234944 S.w579066 h2 hE (w744702 3) w117642 w078096
  have w253606 : S.w579066 (L 2 1 - e * (a 2 ^ 8 + a 1 ^ 8)) < E := by
    have := w202955 S.w579066 h2 hE (w268222 1 2 (by decide)) w082367
    rwa [← w301792, add_comm] at this
  have w955894 : S.w579066 (L 0 3 - e * (a 0 ^ 8 + a 3 ^ 8)) < E := by
    rw [← w558846 0 2 3]; exact w234944 S.w579066 h2 hE (w744702 2) w575055 w601984
  have w520238 : S.w579066 (L 0 1 - e * (a 0 ^ 8 + a 1 ^ 8)) < E := by
    rw [← w558846 0 2 1]; exact w234944 S.w579066 h2 hE (w744702 2) w575055 w253606
  have t10 : S.w579066 (L 1 0 - e * (a 1 ^ 8 + a 0 ^ 8)) < E := by
    have := w202955 S.w579066 h2 hE (w268222 0 1 (by decide)) w520238
    rwa [← w301792, add_comm] at this
  have w426652 : S.w579066 (L 2 0 - e * (a 2 ^ 8 + a 0 ^ 8)) < E := by
    have := w202955 S.w579066 h2 hE (w268222 0 2 (by decide)) w575055
    rwa [← w301792, add_comm] at this
  have w719736 : S.w579066 (L 3 0 - e * (a 3 ^ 8 + a 0 ^ 8)) < E := by
    have := w202955 S.w579066 h2 hE (w268222 0 3 (by decide)) w955894
    rwa [← w301792, add_comm] at this
  have w193015 : S.w579066 (L 3 1 - e * (a 3 ^ 8 + a 1 ^ 8)) < E := by
    have := w202955 S.w579066 h2 hE (w268222 1 3 (by decide)) w117642
    rwa [← w301792, add_comm] at this
  have ht : ∀ i j, i ≠ j → S.w579066 (L i j - e * (a i ^ 8 + a j ^ 8)) < E := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | assumption
  have w748464 : E ≤ S.w579066 e * N ^ 8 := by
    by_contra hlt
    rw [not_le] at hlt
    have hlt' : ∀ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
        S.w579066 (v132842 D a q.1 q.2) < E * N ^ 2 := by
      intro q _
      by_cases hq : q.1 = q.2
      · rw [hq, v132842, sub_self, map_zero]
        exact zero_lt_iff.mpr (mul_ne_zero hE (pow_ne_zero _ hN))
      · have w549564 : S.w579066 (L q.1 q.2) < E := by
          have w759487 : L q.1 q.2 = (L q.1 q.2 - e * (a q.1 ^ 8 + a q.2 ^ 8)) +
              e * (a q.1 ^ 8 + a q.2 ^ 8) := by ring
          rw [w759487]
          refine Valuation.map_add_lt _ (ht _ _ hq) ?_
          rw [map_mul, hu _ _ hq]; exact hlt
        have hp : v132842 D a q.1 q.2 = L q.1 q.2 * (a q.1 * a q.2) := by
          rw [hL]; exact (div_mul_cancel₀ _ (mul_ne_zero (hs.ne _) (hs.ne _))).symm
        rw [hp, map_mul, map_mul, w264725, w264725, ← sq]
        exact mul_lt_mul_of_pos_right w549564 (zero_lt_iff.mpr (pow_ne_zero _ hN))
    have := (Finset.sup_lt_iff (zero_lt_iff.mpr (mul_ne_zero hE (pow_ne_zero _ hN)))).mpr hlt'
    rw [← hsup] at this
    exact lt_irrefl _ this
  refine ⟨e, le_antisymm hle w748464, fun i j hij _ _ => ⟨hu i j hij, ?_⟩⟩
  rw [← hL]
  exact ht i j hij

theorem w798156 {x y X Y : Γ} (hx : x < X) (hy : y ≤ Y) (hY : 0 < Y) :
    x * y < X * Y :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy zero_le) (mul_lt_mul_of_pos_right hx hY)

theorem w811137 {F : Type} [Field F] (w : Valuation F Γ) {x y x' y' z : F}
    {N E : Γ} (hN : N ≠ 0) (h : x * y - x' * y' = z) (hx : w x = N) (hx' : w x' = N)
    (hz : w z < N * E) (hy' : w y' = E) : w y = E := by
  have e1 : x * y = x' * y' + z := by linear_combination h
  have h3 : w (x * y) = N * E := by
    rw [e1, Valuation.map_add_eq_of_lt_left _ (by rw [map_mul, hx', hy']; exact hz), map_mul,
      hx', hy']
  rw [map_mul, hx] at h3
  exact mul_left_cancel₀ hN h3

theorem w337257 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x y : F}
    {B : Γ} (h : w (x - y) < B) (hy : w y ≤ B) : w (x + y) < B := by
  have e : x + y = (x - y) + 2 * y := by ring
  rw [e]
  apply Valuation.map_add_lt _ h
  rw [map_mul]
  calc w 2 * w y ≤ w 2 * B := mul_le_mul_of_nonneg_left hy zero_le
    _ < 1 * B := mul_lt_mul_of_pos_right h2 (lt_of_le_of_lt zero_le h)
    _ = B := one_mul B

theorem w200076 {F : Type} [Field F] (w : Valuation F Γ) (N f670928 : Γ)
    (hN : 0 < N) (hep : 0 < f670928) (h2 : w 2 < 1)
    (c0 c1 c2 w915672 w576013 w034071 w599817 w413276 w565278 w904834 m0 m1 w066881 w894543 : F)
    (hc0 : w c0 < N) (hc1 : w c1 = N) (w009678 : w c2 = N) (hc3 : w w915672 = N)
    (w576500 : w w576013 ≤ f670928 * N ^ 2) (w631490 : w w034071 ≤ f670928 * N ^ 2) (w364004 : w w599817 ≤ f670928 * N ^ 2)
    (w146387 : w w413276 ≤ f670928 * N ^ 2) (w376242 : w w565278 ≤ f670928 * N ^ 2) (w853793 : w w904834 ≤ f670928 * N ^ 2)
    (w342299 : w w576013 < f670928 * N ^ 2 → w w034071 < f670928 * N ^ 2 → w w599817 < f670928 * N ^ 2 →
      w w413276 < f670928 * N ^ 2 → w w565278 < f670928 * N ^ 2 → w w904834 < f670928 * N ^ 2 → False)
    (w849485 : c1 * w565278 - c2 * w413276 = c0 * w576013) (w718698 : c1 * w904834 - w915672 * w413276 = c0 * w034071)
    (w054849 : c2 * w904834 - w915672 * w565278 = c0 * w599817)
    (hm0 : w m0 ≤ f670928 * N ^ 3) (hm1 : w m1 < f670928 * N ^ 3) (w304552 : w w066881 < f670928 * N ^ 3)
    (w078760 : w (w894543 ^ 2 + c1 * c2 * w413276 * w565278) < f670928 ^ 2 * N ^ 6)
    (w090912 : w (c0 * m0) < f670928 * N ^ 4 → w (c1 * m1) < f670928 * N ^ 4 → w (c2 * w066881) < f670928 * N ^ 4 →
      w (w915672 * w894543) < f670928 * N ^ 4)
    (w831488 : w (c2 ^ 7 * w576013 + w915672 ^ 7 * w034071) < N ^ 7 * (f670928 * N ^ 2))
    (hL2 : w (c1 ^ 7 * w576013 + w915672 ^ 7 * w599817) < N ^ 7 * (f670928 * N ^ 2))
    (hU : w (c1 ^ 8 + c2 ^ 8 + w915672 ^ 8) < N ^ 8) :
    ∃ e : F, w e * N ^ 8 = f670928 ∧
      w (w576013 / (c1 * c2) - e * (c1 ^ 8 + c2 ^ 8)) < f670928 ∧
      w (w034071 / (c1 * w915672) - e * (c1 ^ 8 + w915672 ^ 8)) < f670928 ∧
      w (w599817 / (c2 * w915672) - e * (c2 ^ 8 + w915672 ^ 8)) < f670928 := by
  have w595136 : N ≠ 0 := ne_of_gt hN
  have w902779 : w w576013 = f670928 * N ^ 2 ∨ w w034071 = f670928 * N ^ 2 ∨ w w599817 = f670928 * N ^ 2 ∨
      w w413276 = f670928 * N ^ 2 ∨ w w565278 = f670928 * N ^ 2 ∨ w w904834 = f670928 * N ^ 2 := by
    by_contra hn
    simp only [not_or] at hn
    exact w342299 (lt_of_le_of_ne w576500 hn.1) (lt_of_le_of_ne w631490 hn.2.1)
      (lt_of_le_of_ne w364004 hn.2.2.1) (lt_of_le_of_ne w146387 hn.2.2.2.1)
      (lt_of_le_of_ne w376242 hn.2.2.2.2.1) (lt_of_le_of_ne w853793 hn.2.2.2.2.2)
  have w076856 : 0 < f670928 * N ^ 2 := mul_pos hep (pow_pos hN 2)
  have w240261 : ∀ P : F, w P ≤ f670928 * N ^ 2 → w (c0 * P) < N * (f670928 * N ^ 2) := fun P hP => by
    rw [map_mul]; exact w798156 hc0 hP w076856
  have w033666 : N * (f670928 * N ^ 3) = f670928 * N ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have w339569 : w w413276 = f670928 * N ^ 2 → w w565278 = f670928 * N ^ 2 → False := by
    intro e1 e2
    have hT : w (c1 * c2 * w413276 * w565278) = f670928 ^ 2 * N ^ 6 := by
      rw [map_mul, map_mul, map_mul, hc1, w009678, e1, e2]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have w080558 : f670928 * N ^ 3 ≤ w w894543 := by
      by_contra hlt
      replace hlt := not_le.mp hlt
      have hsq : w (w894543 ^ 2) < f670928 ^ 2 * N ^ 6 := by
        rw [map_pow]
        calc w w894543 ^ 2 < (f670928 * N ^ 3) ^ 2 := pow_lt_pow_left₀ hlt zero_le two_ne_zero
          _ = f670928 ^ 2 * N ^ 6 := by rw [mul_pow, ← pow_mul]
      have e : c1 * c2 * w413276 * w565278 = (w894543 ^ 2 + c1 * c2 * w413276 * w565278) - w894543 ^ 2 := by ring
      have hh := Valuation.map_sub_lt w w078760 hsq
      rw [← e, hT] at hh
      exact lt_irrefl _ hh
    have h0 : w (c0 * m0) < f670928 * N ^ 4 := by
      rw [map_mul, ← w033666]
      exact w798156 hc0 hm0 (mul_pos hep (pow_pos hN 3))
    have h1 : w (c1 * m1) < f670928 * N ^ 4 := by
      rw [map_mul, hc1, ← w033666]; exact mul_lt_mul_of_pos_left hm1 hN
    have h2' : w (c2 * w066881) < f670928 * N ^ 4 := by
      rw [map_mul, w009678, ← w033666]; exact mul_lt_mul_of_pos_left w304552 hN
    have h3 := w090912 h0 h1 h2'
    rw [map_mul, hc3, ← w033666] at h3
    exact absurd h3 (not_lt.mpr (mul_le_mul_of_nonneg_left w080558 zero_le))
  have w082367 : w w413276 = f670928 * N ^ 2 → w w565278 = f670928 * N ^ 2 :=
    w811137 w w595136 w849485 hc1 w009678 (w240261 _ w576500)
  have w253606 : w w565278 = f670928 * N ^ 2 → w w413276 = f670928 * N ^ 2 :=
    w811137 w w595136 (by linear_combination -w849485 : c2 * w413276 - c1 * w565278 = -(c0 * w576013))
      w009678 hc1 (by rw [Valuation.map_neg]; exact w240261 _ w576500)
  have w193015 : w w904834 = f670928 * N ^ 2 → w w413276 = f670928 * N ^ 2 :=
    w811137 w w595136 (by linear_combination -w718698 : w915672 * w413276 - c1 * w904834 = -(c0 * w034071))
      hc3 hc1 (by rw [Valuation.map_neg]; exact w240261 _ w631490)
  have w078096 : w w904834 = f670928 * N ^ 2 → w w565278 = f670928 * N ^ 2 :=
    w811137 w w595136 (by linear_combination -w054849 : w915672 * w565278 - c2 * w904834 = -(c0 * w599817))
      hc3 w009678 (by rw [Valuation.map_neg]; exact w240261 _ w364004)
  have w743545 : N ^ 7 ≠ 0 := pow_ne_zero 7 w595136
  have w022078 : w w576013 = f670928 * N ^ 2 := by
    rcases w902779 with h | h | h | h | h | h
    · exact h
    · exact w811137 w w743545 (x' := w915672 ^ 7) (y' := -w034071)
        (by ring : c2 ^ 7 * w576013 - w915672 ^ 7 * -w034071 = c2 ^ 7 * w576013 + w915672 ^ 7 * w034071)
        (by rw [map_pow, w009678]) (by rw [map_pow, hc3]) w831488 (by rw [Valuation.map_neg, h])
    · exact w811137 w w743545 (x' := w915672 ^ 7) (y' := -w599817)
        (by ring : c1 ^ 7 * w576013 - w915672 ^ 7 * -w599817 = c1 ^ 7 * w576013 + w915672 ^ 7 * w599817)
        (by rw [map_pow, hc1]) (by rw [map_pow, hc3]) hL2 (by rw [Valuation.map_neg, h])
    · exact (w339569 h (w082367 h)).elim
    · exact (w339569 (w253606 h) h).elim
    · exact (w339569 (w193015 h) (w078096 h)).elim
  have w444029 : c1 ≠ 0 := fun h => w595136 (by rw [← hc1, h, map_zero])
  have w808203 : c2 ≠ 0 := fun h => w595136 (by rw [← w009678, h, map_zero])
  have w304364 : w915672 ≠ 0 := fun h => w595136 (by rw [← hc3, h, map_zero])
  obtain ⟨e, he⟩ : ∃ e, e = w576013 / (c1 * c2 * w915672 ^ 8) := ⟨_, rfl⟩
  have hP : w576013 = e * (c1 * c2 * w915672 ^ 8) := by rw [he]; field_simp
  have hwe : w e * N ^ 8 = f670928 := by
    have hw : w e * (N ^ 8 * N ^ 2) = f670928 * N ^ 2 := by
      rw [he, map_div₀, map_mul, map_mul, map_pow, hc1, w009678, hc3, w022078]
      rw [show N ^ 8 * N ^ 2 = N * N * N ^ 8 by simp only [pow_succ, pow_zero, one_mul]; ac_rfl]
      exact div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero w595136 w595136) (pow_ne_zero 8 w595136))
    rw [← mul_assoc] at hw
    exact mul_right_cancel₀ (pow_ne_zero 2 w595136) hw
  have w932113 : 0 < w e := by
    by_contra h
    have h0 : w e = 0 := le_antisymm (not_lt.mp h) zero_le
    rw [h0, zero_mul] at hwe
    exact hep.ne hwe
  have heU : w (e * (c1 ^ 8 + c2 ^ 8 + w915672 ^ 8)) < f670928 := by
    rw [map_mul, ← hwe]; exact mul_lt_mul_of_pos_left hU w932113
  have w032940 : w (2 * (e * w915672 ^ 8)) < f670928 := by
    rw [map_mul, map_mul, map_pow, hc3, hwe]; exact mul_lt_of_lt_one_left hep h2
  have hR : ∀ (R c : F), w c = N → w R < N ^ 7 * (f670928 * N ^ 2) → w (R / (c * w915672 ^ 8)) < f670928 := by
    intro R c hc hR'
    rw [map_div₀, map_mul, map_pow, hc, hc3, div_lt_iff₀ (mul_pos hN (pow_pos hN 8))]
    calc w R < N ^ 7 * (f670928 * N ^ 2) := hR'
      _ = f670928 * (N * N ^ 8) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  refine ⟨e, hwe, ?_, ?_, ?_⟩
  · rw [show w576013 / (c1 * c2) - e * (c1 ^ 8 + c2 ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + w915672 ^ 8)) + 2 * (e * w915672 ^ 8) by rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) w032940
  · rw [show w034071 / (c1 * w915672) - e * (c1 ^ 8 + w915672 ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + w915672 ^ 8)) + (c2 ^ 7 * w576013 + w915672 ^ 7 * w034071) / (c1 * w915672 ^ 8) by
        rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (hR _ _ hc1 w831488)
  · rw [show w599817 / (c2 * w915672) - e * (c2 ^ 8 + w915672 ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + w915672 ^ 8)) + (c1 ^ 7 * w576013 + w915672 ^ 7 * w599817) / (c2 * w915672 ^ 8) by
        rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (hR _ _ w009678 hL2)

theorem w907227 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : v132842 D a j i = -v132842 D a i j := by
  unfold v132842; ring

theorem w336241 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (s j k : Fin 4) :
    a j * v132842 D a s k - a k * v132842 D a s j = a s * v132842 D a j k := by
  unfold v132842; ring

theorem w906937 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    a 0 * m768693 D δ a 0 - a 1 * m768693 D δ a 1 + a 2 * m768693 D δ a 2 - a 3 * m768693 D δ a 3 = 0 := by
  simp [m768693, v015178, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem w749847 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (r : Fin 4) :
    a 0 ^ 7 * v132842 D a r 0 - a 1 ^ 7 * v132842 D a r 1 - a 2 ^ 7 * v132842 D a r 2 +
      a 3 ^ 7 * v132842 D a r 3 = 0 := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  have w376869 : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
      a 2 ^ 7 * D (a 2) = 0 := by
    have w820765 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ w820765
    linear_combination h
  unfold v132842
  linear_combination a r * w376869 - D (a r) * heq

theorem w832655 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    m768693 D δ (w021641 k a) 0 ^ 2 = m768693 D δ a k ^ 2 := by
  fin_cases k <;> simp [m768693, v015178, w021641, w023256, Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem w583630 {F : Type} (a : Fin 4 → F) (k i : Fin 4) :
    ∃ j, w021641 k a i = a j := by
  fin_cases k <;> fin_cases i <;> simp [w021641, w023256]

theorem w460093 {F : Type} (a : Fin 4 → F) (k i : Fin 4) :
    ∃ j, w021641 k a j = a i := by
  fin_cases k <;> fin_cases i <;>
    first
    | (refine ⟨0, ?_⟩; simp [w021641, w023256]; done)
    | (refine ⟨1, ?_⟩; simp [w021641, w023256]; done)
    | (refine ⟨2, ?_⟩; simp [w021641, w023256]; done)
    | (refine ⟨3, ?_⟩; simp [w021641, w023256]; done)

theorem w798685 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (k : Fin 4) : n746359 w (w021641 k a) = n746359 w a := by
  unfold n746359
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    obtain ⟨j, hj⟩ := w583630 a k i
    rw [hj]
    exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ j)
  · apply Finset.sup_le
    intro i _
    obtain ⟨j, hj⟩ := w460093 a k i
    rw [← hj]
    exact Finset.le_sup (f := fun i => w (w021641 k a i)) (Finset.mem_univ j)

theorem w413865 {F : Type} [Field F] (w : Valuation F Γ) (y : Fin 4 → F) (B : Γ)
    (h : y 0 - y 1 + y 2 - y 3 = 0) (k : Fin 4) (hB : ∀ j, j ≠ k → w (y j) < B) :
    w (y k) < B := by
  have h0 := hB 0
  have h1 := hB 1
  have h2 := hB 2
  have h3 := hB 3
  fin_cases k
  · show w (y 0) < B
    rw [show y 0 = y 1 - y 2 + y 3 by linear_combination h]
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (h1 (by decide)) (h2 (by decide)))
      (h3 (by decide))
  · show w (y 1) < B
    rw [show y 1 = y 0 + y 2 - y 3 by linear_combination -h]
    exact Valuation.map_sub_lt _ (Valuation.map_add_lt _ (h0 (by decide)) (h2 (by decide)))
      (h3 (by decide))
  · show w (y 2) < B
    rw [show y 2 = y 1 - y 0 + y 3 by linear_combination h]
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (h1 (by decide)) (h0 (by decide)))
      (h3 (by decide))
  · show w (y 3) < B
    rw [show y 3 = y 0 - y 1 + y 2 by linear_combination -h]
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (h0 (by decide)) (h1 (by decide)))
      (h2 (by decide))

theorem w498845 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4)
    (h2 : w 2 < 1) (hN : 0 < n746359 w a) (hep : 0 < f670928 D w a) (hk : w (a k) = n746359 w a)
    (h : w743370 D w δ (w021641 k a) ≤ w 2 * f670928 D w a ^ 2) :
    w (m768693 D δ (w021641 k a) 0 ^ 2 + w021641 k a 1 * w021641 k a 2 * v132842 D (w021641 k a) 1 3 *
      v132842 D (w021641 k a) 2 3) < f670928 D w a ^ 2 * n746359 w a ^ 6 := by
  have w055743 : w021641 k a 0 = a k := by fin_cases k <;> simp [w021641, w023256]
  have w595136 : n746359 w a ≠ 0 := hN.ne'
  unfold w743370 at h
  rw [w798685, if_pos (by rw [w055743, hk])] at h
  unfold w104755 at h
  rw [map_div₀, map_pow, w055743, hk] at h
  have w586233 : n746359 w a * n746359 w a ^ 6 = n746359 w a ^ 7 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  calc _ = w (m768693 D δ (w021641 k a) 0 ^ 2 + w021641 k a 1 * w021641 k a 2 * v132842 D (w021641 k a) 1 3 *
          v132842 D (w021641 k a) 2 3) / n746359 w a ^ 7 * n746359 w a ^ 7 :=
        (div_mul_cancel₀ _ (pow_ne_zero 7 w595136)).symm
    _ = n746359 w a * (w (m768693 D δ (w021641 k a) 0 ^ 2 + w021641 k a 1 * w021641 k a 2 *
          v132842 D (w021641 k a) 1 3 * v132842 D (w021641 k a) 2 3) / n746359 w a ^ 7) * n746359 w a ^ 6 := by
        rw [← w586233]; ac_rfl
    _ ≤ w 2 * f670928 D w a ^ 2 * n746359 w a ^ 6 := mul_le_mul_of_nonneg_right h zero_le
    _ < f670928 D w a ^ 2 * n746359 w a ^ 6 := by
      rw [mul_assoc]; exact mul_lt_of_lt_one_left (mul_pos (pow_pos hep 2) (pow_pos hN 6)) h2

theorem w260987 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4)
    (N f670928 : Γ) (hN : 0 < N) (hep : 0 < f670928) (hle : ∀ i, w (a i) ≤ N)
    (w618899 : ∀ i j, w (v132842 D a i j) ≤ f670928 * N ^ 2)
    (w247376 : w (m768693 D δ (w021641 k a) 0 ^ 2 + w021641 k a 1 * w021641 k a 2 * v132842 D (w021641 k a) 1 3 *
      v132842 D (w021641 k a) 2 3) < f670928 ^ 2 * N ^ 6)
    (w387345 : w (w021641 k a 1) < N ∨ w (w021641 k a 2) < N) : w (m768693 D δ a k) < f670928 * N ^ 3 := by
  have hb : ∀ i, w (w021641 k a i) ≤ N := fun i => by
    obtain ⟨j, hj⟩ := w583630 a k i
    rw [hj]; exact hle j
  have hp : ∀ i j, w (v132842 D (w021641 k a) i j) ≤ f670928 * N ^ 2 := fun i j => by
    obtain ⟨i', hi⟩ := w583630 a k i
    obtain ⟨j', hj⟩ := w583630 a k j
    unfold v132842; rw [hi, hj]; exact w618899 i' j'
  have hE : 0 < f670928 * N ^ 2 := mul_pos hep (pow_pos hN 2)
  have h12 : w (w021641 k a 1 * w021641 k a 2) < N * N := by
    rw [map_mul]
    rcases w387345 with h | h
    · exact w798156 h (hb 2) hN
    · rw [mul_comm (w _)]; exact w798156 h (hb 1) hN
  have hT : w (w021641 k a 1 * w021641 k a 2 * v132842 D (w021641 k a) 1 3 * v132842 D (w021641 k a) 2 3) <
      f670928 ^ 2 * N ^ 6 := by
    rw [map_mul, map_mul]
    calc _ < N * N * (f670928 * N ^ 2) * (f670928 * N ^ 2) :=
          w798156 (w798156 h12 (hp 1 3) hE) (hp 2 3) hE
      _ = f670928 ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hsq : w (m768693 D δ a k ^ 2) < f670928 ^ 2 * N ^ 6 := by
    rw [← w832655 D δ a k,
      show m768693 D δ (w021641 k a) 0 ^ 2 = (m768693 D δ (w021641 k a) 0 ^ 2 + w021641 k a 1 * w021641 k a 2 *
        v132842 D (w021641 k a) 1 3 * v132842 D (w021641 k a) 2 3) - w021641 k a 1 * w021641 k a 2 *
        v132842 D (w021641 k a) 1 3 * v132842 D (w021641 k a) 2 3 by ring]
    exact Valuation.map_sub_lt _ w247376 hT
  by_contra hc
  have h' := pow_le_pow_left₀ zero_le (not_lt.mp hc) 2
  rw [map_pow] at hsq
  rw [mul_pow, ← pow_mul] at h'
  exact absurd hsq (not_lt.mpr h')

theorem w580662 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (N f670928 : Γ) (hN : 0 < N)
    (hep : 0 < f670928) (h2 : w 2 < 1) (hle : ∀ i, w (a i) ≤ N)
    (w618899 : ∀ i j, w (v132842 D a i j) ≤ f670928 * N ^ 2) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (r s : Fin 4) (hs : w (a s) < N) (X : F)
    (hX : X = a 0 ^ 7 * v132842 D a r 0 + a 1 ^ 7 * v132842 D a r 1 + a 2 ^ 7 * v132842 D a r 2 +
      a 3 ^ 7 * v132842 D a r 3 - a s ^ 7 * v132842 D a r s) : w X < N ^ 7 * (f670928 * N ^ 2) := by
  have hE : 0 < N ^ 7 * (f670928 * N ^ 2) := mul_pos (pow_pos hN 7) (mul_pos hep (pow_pos hN 2))
  have w220495 : ∀ l, w (a l ^ 7 * v132842 D a r l) ≤ N ^ 7 * (f670928 * N ^ 2) := fun l => by
    rw [map_mul, map_pow]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le (hle l) 7) (w618899 r l)
  have hsum : w (a 0 ^ 7 * v132842 D a r 0 + a 1 ^ 7 * v132842 D a r 1 + a 2 ^ 7 * v132842 D a r 2 +
      a 3 ^ 7 * v132842 D a r 3) < N ^ 7 * (f670928 * N ^ 2) := by
    rw [show a 0 ^ 7 * v132842 D a r 0 + a 1 ^ 7 * v132842 D a r 1 + a 2 ^ 7 * v132842 D a r 2 +
        a 3 ^ 7 * v132842 D a r 3 = 2 * (a 1 ^ 7 * v132842 D a r 1 + a 2 ^ 7 * v132842 D a r 2) by
        linear_combination w749847 D a heq r, map_mul]
    calc w 2 * w (a 1 ^ 7 * v132842 D a r 1 + a 2 ^ 7 * v132842 D a r 2) ≤
          w 2 * (N ^ 7 * (f670928 * N ^ 2)) :=
          mul_le_mul_of_nonneg_left (Valuation.map_add_le _ (w220495 1) (w220495 2)) zero_le
      _ < N ^ 7 * (f670928 * N ^ 2) := mul_lt_of_lt_one_left hE h2
  have w740289 : w (a s ^ 7 * v132842 D a r s) < N ^ 7 * (f670928 * N ^ 2) := by
    rw [map_mul, map_pow]
    exact w798156 (pow_lt_pow_left₀ hs zero_le (by norm_num)) (w618899 r s)
      (mul_pos hep (pow_pos hN 2))
  rw [hX]
  exact Valuation.map_sub_lt _ hsum w740289

theorem w810485 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (N : Γ)
    (hN : 0 < N) (h2 : w 2 < 1) (hle : ∀ i, w (a i) ≤ N)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (s : Fin 4) (hs : w (a s) < N) (X : F)
    (hX : X = a 0 ^ 8 + a 1 ^ 8 + a 2 ^ 8 + a 3 ^ 8 - a s ^ 8) : w X < N ^ 8 := by
  have w376869 : ∀ l, w (a l ^ 8) ≤ N ^ 8 := fun l => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle l) 8
  have hsum : w (a 0 ^ 8 + a 1 ^ 8 + a 2 ^ 8 + a 3 ^ 8) < N ^ 8 := by
    rw [show a 0 ^ 8 + a 1 ^ 8 + a 2 ^ 8 + a 3 ^ 8 = 2 * (a 1 ^ 8 + a 2 ^ 8) by
      linear_combination heq, map_mul]
    calc w 2 * w (a 1 ^ 8 + a 2 ^ 8) ≤ w 2 * N ^ 8 :=
          mul_le_mul_of_nonneg_left (Valuation.map_add_le _ (w376869 1) (w376869 2)) zero_le
      _ < N ^ 8 := mul_lt_of_lt_one_left (pow_pos hN 8) h2
  rw [hX]
  exact Valuation.map_sub_lt _ hsum
    (by rw [map_pow]; exact pow_lt_pow_left₀ hs zero_le (by norm_num))

theorem w799819 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (N f670928 : Γ) (hep : 0 < f670928)
    (h2 : w 2 < 1) (e : F) (hwe : w e * N ^ 8 = f670928) (i j k : Fin 4) (hk : w (a k) = N)
    (hU : w (a i ^ 8 + a j ^ 8 + a k ^ 8) < N ^ 8)
    (hT : w (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928) :
    (w (a i ^ 8 + a j ^ 8) = N ^ 8 ∧
      w (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928) ∧
    (w (a j ^ 8 + a i ^ 8) = N ^ 8 ∧
      w (v132842 D a j i / (a j * a i) - e * (a j ^ 8 + a i ^ 8)) < f670928) := by
  have w181692 : w (a k ^ 8) = N ^ 8 := by rw [map_pow, hk]
  have hij : w (a i ^ 8 + a j ^ 8) = N ^ 8 := by
    rw [show a i ^ 8 + a j ^ 8 = (a i ^ 8 + a j ^ 8 + a k ^ 8) - a k ^ 8 by ring,
      Valuation.map_sub_eq_of_lt_right _ (by rw [w181692]; exact hU), w181692]
  have w032940 : w (2 * (e * (a i ^ 8 + a j ^ 8))) < f670928 := by
    rw [map_mul, map_mul, hij, hwe]; exact mul_lt_of_lt_one_left hep h2
  refine ⟨⟨hij, hT⟩, ⟨by rw [add_comm]; exact hij, ?_⟩⟩
  rw [show v132842 D a j i / (a j * a i) - e * (a j ^ 8 + a i ^ 8) =
      -(v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) + -(2 * (e * (a i ^ 8 + a j ^ 8))) by
      rw [w907227]; ring]
  exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (by rwa [Valuation.map_neg])

theorem w132321 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ¬ ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (hX : X = f670928 D S.w579066 a ^ 2) (hjm : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a)
    (w247376 : ∀ k, w743370 D S.w579066 S.δ0 (w021641 k a) ≤ S.w579066 2 * f670928 D S.w579066 a ^ 2)
    (hk : ∃ k, S.w579066 (a k) < n746359 S.w579066 a)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4) :
    ∃ e : F, S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have hpos : ∀ x : F, x ≠ 0 → 0 < S.w579066 x := fun x hx =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx)
  have hle : ∀ i, S.w579066 (a i) ≤ n746359 S.w579066 a := fun i =>
    Finset.le_sup (f := fun i => S.w579066 (a i)) (Finset.mem_univ i)
  have hN : 0 < n746359 S.w579066 a := lt_of_lt_of_le (hpos _ (hs.ne 0)) (hle 0)
  obtain ⟨s, w387345⟩ := hk
  have htop : ∀ i, i ≠ s → S.w579066 (a i) = n746359 S.w579066 a := fun i hi => by
    have h := w286148 i s hi
    rcases le_total (S.w579066 (a i)) (S.w579066 (a s)) with h' | h'
    · rw [max_eq_right h'] at h
      exact absurd h (ne_of_lt w387345)
    · rwa [max_eq_left h'] at h
  have w730890 : f670928 D S.w579066 a * n746359 S.w579066 a ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2) := by
    unfold f670928
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hN.ne')
  have w618899 : ∀ i j, S.w579066 (v132842 D a i j) ≤ f670928 D S.w579066 a * n746359 S.w579066 a ^ 2 := fun i j => by
    rw [w730890]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have w076856 : 0 < f670928 D S.w579066 a * n746359 S.w579066 a ^ 2 :=
    lt_of_lt_of_le (hpos _ (hs.w727026 0 1 (by decide))) (w618899 0 1)
  have hep : 0 < f670928 D S.w579066 a := zero_lt_iff.mpr fun h => by
    rw [h, zero_mul] at w076856
    exact lt_irrefl _ w076856
  have w342299 : (∀ i j, S.w579066 (v132842 D a i j) < f670928 D S.w579066 a * n746359 S.w579066 a ^ 2) → False := fun h => by
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2))
    have h' := h q.1 q.2
    rw [w730890, hq] at h'
    exact lt_irrefl _ h'
  have hmi : ∀ k, S.w579066 (m768693 D S.δ0 a k) ≤ f670928 D S.w579066 a * n746359 S.w579066 a ^ 3 := fun k => by
    have h := le_trans (Finset.le_sup (f := w544947 D S.w579066 S.δ0 a) (Finset.mem_univ k)) hjm
    unfold w544947 at h
    exact (div_le_iff₀ (pow_pos hN 3)).mp h
  have w823094 := fun k hk => w498845 D S.w579066 S.δ0 a k h2 hN hep hk (w247376 k)
  fin_cases s
  · have hs0 : S.w579066 (a 0) < n746359 S.w579066 a := w387345
    obtain ⟨e, hwe, w224057, w645489, w910070⟩ := w200076 S.w579066 (n746359 S.w579066 a)
      (f670928 D S.w579066 a) hN hep h2 (a 0) (a 1) (a 2) (a 3) (v132842 D a 1 2)
      (v132842 D a 1 3) (v132842 D a 2 3) (v132842 D a 0 1) (v132842 D a 0 2)
      (v132842 D a 0 3) (m768693 D S.δ0 a 0) (m768693 D S.δ0 a 1) (m768693 D S.δ0 a 2)
      (m768693 D S.δ0 a 3) hs0 (htop 1 (by decide)) (htop 2 (by decide))
      (htop 3 (by decide)) (w618899 _ _) (w618899 _ _) (w618899 _ _) (w618899 _ _) (w618899 _ _) (w618899 _ _)
      (fun h12 h13 h23 w094685 w423175 hq3 => w342299 fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [w907227, Valuation.map_neg]; assumption)
          | (simp [v132842]; exact w076856))
      (w336241 D a 0 1 2)
      (w336241 D a 0 1 3)
      (w336241 D a 0 2 3) (hmi 0)
      (w260987 D S.w579066 S.δ0 a 1 _ _ hN hep hle w618899
        (w823094 1 (htop 1 (by decide))) (by simp [w021641, w023256, hs0]))
      (w260987 D S.w579066 S.δ0 a 2 _ _ hN hep hle w618899
        (w823094 2 (htop 2 (by decide))) (by simp [w021641, w023256, hs0]))
      (by
        have h := w823094 3 (htop 3 (by decide))
        rw [w832655] at h
        convert h using 3
        simp [w021641, w023256, v132842]
        try ring)
      (fun h0 h1 h2' => w413865 S.w579066 (fun k => a k * m768693 D S.δ0 a k) _
        (w906937 D S.δ0 a) 3 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (w580662 D S.w579066 a _ _ hN hep h2 hle w618899 hs.eq 1 0 hs0 _
        (by unfold v132842; ring))
      (by
        have h := w580662 D S.w579066 a _ _ hN hep h2 hle w618899 hs.eq 2 0 hs0
          (a 3 ^ 7 * v132842 D a 2 3 - a 1 ^ 7 * v132842 D a 1 2) (by unfold v132842; ring)
        rw [add_comm]
        refine w337257 S.w579066 h2 h ?_
        rw [map_mul, map_pow, htop 1 (by decide)]
        exact mul_le_mul' le_rfl (w618899 _ _))
      (w810485 S.w579066 a _ hN h2 hle hs.eq 0 hs0 _ (by ring))
    have w885901 := w799819 D S.w579066 a _ _ hep h2 e hwe 1 2 3
      (htop 3 (by decide)) (w810485 S.w579066 a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) w224057
    have w734712 := w799819 D S.w579066 a _ _ hep h2 e hwe 1 3 2
      (htop 2 (by decide)) (w810485 S.w579066 a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) w645489
    have w881285 := w799819 D S.w579066 a _ _ hep h2 e hwe 2 3 1
      (htop 1 (by decide)) (w810485 S.w579066 a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) w910070
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact w885901.1
      | exact w885901.2
      | exact w734712.1
      | exact w734712.2
      | exact w881285.1
      | exact w881285.2
  · have hs0 : S.w579066 (a 1) < n746359 S.w579066 a := w387345
    obtain ⟨e, hwe, w224057, w645489, w910070⟩ := w200076 S.w579066 (n746359 S.w579066 a)
      (f670928 D S.w579066 a) hN hep h2 (a 1) (a 0) (a 3) (a 2) (v132842 D a 0 3)
      (v132842 D a 0 2) (v132842 D a 3 2) (v132842 D a 1 0) (v132842 D a 1 3)
      (v132842 D a 1 2) (m768693 D S.δ0 a 1) (m768693 D S.δ0 a 0) (m768693 D S.δ0 a 3)
      (m768693 D S.δ0 a 2) hs0 (htop 0 (by decide)) (htop 3 (by decide))
      (htop 2 (by decide)) (w618899 _ _) (w618899 _ _) (w618899 _ _) (w618899 _ _) (w618899 _ _) (w618899 _ _)
      (fun h12 h13 h23 w094685 w423175 hq3 => w342299 fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [w907227, Valuation.map_neg]; assumption)
          | (simp [v132842]; exact w076856))
      (w336241 D a 1 0 3)
      (w336241 D a 1 0 2)
      (w336241 D a 1 3 2) (hmi 1)
      (w260987 D S.w579066 S.δ0 a 0 _ _ hN hep hle w618899
        (w823094 0 (htop 0 (by decide))) (by simp [w021641, w023256, hs0]))
      (w260987 D S.w579066 S.δ0 a 3 _ _ hN hep hle w618899
        (w823094 3 (htop 3 (by decide))) (by simp [w021641, w023256, hs0]))
      (by
        have h := w823094 2 (htop 2 (by decide))
        rw [w832655] at h
        convert h using 3
        simp [w021641, w023256, v132842]
        try ring)
      (fun h0 h1 h2' => w413865 S.w579066 (fun k => a k * m768693 D S.δ0 a k) _
        (w906937 D S.δ0 a) 2 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (w580662 D S.w579066 a _ _ hN hep h2 hle w618899 hs.eq 0 1 hs0 _
        (by unfold v132842; ring))
      (by
        have h := w580662 D S.w579066 a _ _ hN hep h2 hle w618899 hs.eq 3 1 hs0
          (a 2 ^ 7 * v132842 D a 3 2 - a 0 ^ 7 * v132842 D a 0 3) (by unfold v132842; ring)
        rw [add_comm]
        refine w337257 S.w579066 h2 h ?_
        rw [map_mul, map_pow, htop 0 (by decide)]
        exact mul_le_mul' le_rfl (w618899 _ _))
      (w810485 S.w579066 a _ hN h2 hle hs.eq 1 hs0 _ (by ring))
    have w885901 := w799819 D S.w579066 a _ _ hep h2 e hwe 0 3 2
      (htop 2 (by decide)) (w810485 S.w579066 a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) w224057
    have w734712 := w799819 D S.w579066 a _ _ hep h2 e hwe 0 2 3
      (htop 3 (by decide)) (w810485 S.w579066 a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) w645489
    have w881285 := w799819 D S.w579066 a _ _ hep h2 e hwe 3 2 0
      (htop 0 (by decide)) (w810485 S.w579066 a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) w910070
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact w885901.1
      | exact w885901.2
      | exact w734712.1
      | exact w734712.2
      | exact w881285.1
      | exact w881285.2
  · have hs0 : S.w579066 (a 2) < n746359 S.w579066 a := w387345
    obtain ⟨e, hwe, w224057, w645489, w910070⟩ := w200076 S.w579066 (n746359 S.w579066 a)
      (f670928 D S.w579066 a) hN hep h2 (a 2) (a 0) (a 3) (a 1) (v132842 D a 0 3)
      (v132842 D a 0 1) (v132842 D a 3 1) (v132842 D a 2 0) (v132842 D a 2 3)
      (v132842 D a 2 1) (m768693 D S.δ0 a 2) (m768693 D S.δ0 a 0) (m768693 D S.δ0 a 3)
      (m768693 D S.δ0 a 1) hs0 (htop 0 (by decide)) (htop 3 (by decide))
      (htop 1 (by decide)) (w618899 _ _) (w618899 _ _) (w618899 _ _) (w618899 _ _) (w618899 _ _) (w618899 _ _)
      (fun h12 h13 h23 w094685 w423175 hq3 => w342299 fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [w907227, Valuation.map_neg]; assumption)
          | (simp [v132842]; exact w076856))
      (w336241 D a 2 0 3)
      (w336241 D a 2 0 1)
      (w336241 D a 2 3 1) (hmi 2)
      (w260987 D S.w579066 S.δ0 a 0 _ _ hN hep hle w618899
        (w823094 0 (htop 0 (by decide))) (by simp [w021641, w023256, hs0]))
      (w260987 D S.w579066 S.δ0 a 3 _ _ hN hep hle w618899
        (w823094 3 (htop 3 (by decide))) (by simp [w021641, w023256, hs0]))
      (by
        have h := w823094 1 (htop 1 (by decide))
        rw [w832655] at h
        convert h using 3
        simp [w021641, w023256, v132842]
        try ring)
      (fun h0 h1 h2' => w413865 S.w579066 (fun k => a k * m768693 D S.δ0 a k) _
        (w906937 D S.δ0 a) 1 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (w580662 D S.w579066 a _ _ hN hep h2 hle w618899 hs.eq 0 2 hs0 _
        (by unfold v132842; ring))
      (by
        have h := w580662 D S.w579066 a _ _ hN hep h2 hle w618899 hs.eq 3 2 hs0
          (a 1 ^ 7 * v132842 D a 3 1 - a 0 ^ 7 * v132842 D a 0 3) (by unfold v132842; ring)
        rw [add_comm]
        refine w337257 S.w579066 h2 h ?_
        rw [map_mul, map_pow, htop 0 (by decide)]
        exact mul_le_mul' le_rfl (w618899 _ _))
      (w810485 S.w579066 a _ hN h2 hle hs.eq 2 hs0 _ (by ring))
    have w885901 := w799819 D S.w579066 a _ _ hep h2 e hwe 0 3 1
      (htop 1 (by decide)) (w810485 S.w579066 a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) w224057
    have w734712 := w799819 D S.w579066 a _ _ hep h2 e hwe 0 1 3
      (htop 3 (by decide)) (w810485 S.w579066 a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) w645489
    have w881285 := w799819 D S.w579066 a _ _ hep h2 e hwe 3 1 0
      (htop 0 (by decide)) (w810485 S.w579066 a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) w910070
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact w885901.1
      | exact w885901.2
      | exact w734712.1
      | exact w734712.2
      | exact w881285.1
      | exact w881285.2
  · have hs0 : S.w579066 (a 3) < n746359 S.w579066 a := w387345
    obtain ⟨e, hwe, w224057, w645489, w910070⟩ := w200076 S.w579066 (n746359 S.w579066 a)
      (f670928 D S.w579066 a) hN hep h2 (a 3) (a 1) (a 2) (a 0) (v132842 D a 1 2)
      (v132842 D a 1 0) (v132842 D a 2 0) (v132842 D a 3 1) (v132842 D a 3 2)
      (v132842 D a 3 0) (m768693 D S.δ0 a 3) (m768693 D S.δ0 a 1) (m768693 D S.δ0 a 2)
      (m768693 D S.δ0 a 0) hs0 (htop 1 (by decide)) (htop 2 (by decide))
      (htop 0 (by decide)) (w618899 _ _) (w618899 _ _) (w618899 _ _) (w618899 _ _) (w618899 _ _) (w618899 _ _)
      (fun h12 h13 h23 w094685 w423175 hq3 => w342299 fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [w907227, Valuation.map_neg]; assumption)
          | (simp [v132842]; exact w076856))
      (w336241 D a 3 1 2)
      (w336241 D a 3 1 0)
      (w336241 D a 3 2 0) (hmi 3)
      (w260987 D S.w579066 S.δ0 a 1 _ _ hN hep hle w618899
        (w823094 1 (htop 1 (by decide))) (by simp [w021641, w023256, hs0]))
      (w260987 D S.w579066 S.δ0 a 2 _ _ hN hep hle w618899
        (w823094 2 (htop 2 (by decide))) (by simp [w021641, w023256, hs0]))
      (by
        have h := w823094 0 (htop 0 (by decide))
        rw [w832655] at h
        convert h using 3
        simp [w021641, w023256, v132842]
        try ring)
      (fun h0 h1 h2' => w413865 S.w579066 (fun k => a k * m768693 D S.δ0 a k) _
        (w906937 D S.δ0 a) 0 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (w580662 D S.w579066 a _ _ hN hep h2 hle w618899 hs.eq 1 3 hs0 _
        (by unfold v132842; ring))
      (by
        have h := w580662 D S.w579066 a _ _ hN hep h2 hle w618899 hs.eq 2 3 hs0
          (a 0 ^ 7 * v132842 D a 2 0 - a 1 ^ 7 * v132842 D a 1 2) (by unfold v132842; ring)
        rw [add_comm]
        refine w337257 S.w579066 h2 h ?_
        rw [map_mul, map_pow, htop 1 (by decide)]
        exact mul_le_mul' le_rfl (w618899 _ _))
      (w810485 S.w579066 a _ hN h2 hle hs.eq 3 hs0 _ (by ring))
    have w885901 := w799819 D S.w579066 a _ _ hep h2 e hwe 1 2 0
      (htop 0 (by decide)) (w810485 S.w579066 a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) w224057
    have w734712 := w799819 D S.w579066 a _ _ hep h2 e hwe 1 0 2
      (htop 2 (by decide)) (w810485 S.w579066 a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) w645489
    have w881285 := w799819 D S.w579066 a _ _ hep h2 e hwe 2 0 1
      (htop 1 (by decide)) (w810485 S.w579066 a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) w910070
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact w885901.1
      | exact w885901.2
      | exact w734712.1
      | exact w734712.2
      | exact w881285.1
      | exact w881285.2

theorem w347976 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : w553964 γ < w553964 γ') :
    γ < γ' := by
  rw [w114375 h, w114375 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem w948819 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hgh : S.w579066 g < S.w579066 h) : w553964 (S.w579066 g) < w553964 (S.w579066 h) := by
  have hg0 : S.w579066 g ≠ 0 := by simpa using hg
  have w767044 : S.w579066 h ≠ 0 := by simpa using hh
  rcases lt_trichotomy (w553964 (S.w579066 g)) (w553964 (S.w579066 h)) with hl | hl | hl
  · exact hl
  · exact absurd (w494901 hg0 w767044 hl (by rw [S.w342915, S.w342915])) (ne_of_lt hgh)
  · exact absurd (w347976 w767044 hg0 hl) (not_lt_of_gt hgh)

theorem w771906 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) {g g' : F} (h : S.w579066 (g' - g) < S.w579066 g)
    (d : S.Dir) : S.w d g' = S.w d g := by
  by_cases h0 : g' - g = 0
  · rw [sub_eq_zero.mp h0]
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt_zero h
  have hl := w948819 S h0 hg h
  have hlt : S.w d (g' - g) < S.w d g :=
    w347976 (by simpa using h0) (by simpa using hg)
      (by rw [S.size, S.size]; exact hl)
  have e : g' = g + (g' - g) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ hlt]

theorem w603848 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) {g h : F} (hgh : S.w579066 g < S.w579066 h) (d : S.Dir) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact not_lt_zero hgh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr (by simpa using hh)
  exact w347976 (by simpa using hg) (by simpa using hh)
    (by rw [S.size, S.size]; exact w948819 S hg hh hgh)

theorem w077480 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have hs : S.w579066 2 < S.w579066 1 := by
    have := S.small
    rw [map_one]
    exact_mod_cast this
  have := w603848 S hs d
  rwa [map_one] at this


theorem w964168 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (e : F)
    (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (i j : Fin 4) (hij : i ≠ j) (hi : S.w579066 (a i) = n746359 S.w579066 a) (hj : S.w579066 (a j) = n746359 S.w579066 a)
    (d : S.Dir) : S.w d (e * (a i ^ 8 + a j ^ 8)) = S.w d (v132842 D a i j / (a i * a j)) := by
  obtain ⟨hu, hl⟩ := he.2 i j hij hi hj
  refine (w771906 S ?_ d).symm
  rw [map_mul, hu, he.1]
  exact hl

theorem w804612 (w436837 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a)
    (ht : Top S a (algebraMap K F z) X) (d : S.Dir) (q : Fin 3 × Bool)
    (hq : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q)) :
    w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) ≤ X ^ 2 ∧
      w359541 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) ≤ S.w d 2 * X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h := (w436837 K F D (S.w d) (S.δ d) a _ (w077480 S d) (S.ap d) hz' hs q).2 hq
  rw [← h.1, ← h.2.1]
  exact ⟨ht.1.2.2.2 d, ht.2.2.2 d⟩

theorem w383830 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    w875373 (γ * γ') = w875373 γ + w875373 γ' ∧ w553964 (γ * γ') = w553964 γ + w553964 γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.fst_add, Prod.snd_add]
  exact ⟨by ring, trivial⟩

theorem w844038 {γ X : Γ} (h : γ ≠ 0) (hX : X ≠ 0) (hl : w553964 γ = w553964 X)
    (w088828 : w875373 X = 0) (h0 : 0 ≤ w875373 γ) : γ ≤ X :=
  (v171196 h hX hl).mpr (by omega)

theorem w243473 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F}
    (hz : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)

theorem w268813 {ι : Type} [Fintype ι] (f g : ι → Γ) (τ : ι ≃ ι)
    (h : ∀ i, f i = g (τ i)) : Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => (h i).symm ▸ Finset.le_sup (f := g) (Finset.mem_univ _)
  · refine Finset.sup_le fun j _ => ?_
    rw [← τ.apply_symm_apply j, ← h]
    exact Finset.le_sup (f := f) (Finset.mem_univ _)

theorem w937737 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a b : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (c : Fin 4 → K) (hc : ∀ i, w (algebraMap K F (c i)) = 1)
    (hb : ∀ i, b i = algebraMap K F (c i) * a (σ i)) :
    n746359 w b = n746359 w a ∧ f670928 D w b = f670928 D w a := by
  have w573381 : ∀ i, w (b i) = w (a (σ i)) := fun i => by rw [hb, map_mul, hc, one_mul]
  have hp : ∀ i j, w (v132842 D b i j) = w (v132842 D a (σ i) (σ j)) := by
    intro i j
    have e : v132842 D b i j =
        algebraMap K F (c i) * algebraMap K F (c j) * v132842 D a (σ i) (σ j) := by
      simp only [v132842, hb, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul]
      ring
    rw [e, map_mul, map_mul, hc, hc, one_mul, one_mul]
  have hN : n746359 w b = n746359 w a := w268813 _ _ σ w573381
  refine ⟨hN, ?_⟩
  unfold f670928
  rw [hN, w268813 (fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
    (fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2)) (σ.prodCongr σ) fun q => hp q.1 q.2]

theorem w201345 {K F : Type} [Field K] [Field F] [Algebra K F] (a : Fin 4 → F)
    (z : K) (q : Fin 3 × Bool) :
    ∃ (σ : Equiv.Perm (Fin 4)) (c : Fin 4 → K), (∀ i, c i = 1 ∨ c i = z) ∧
      ∀ i, v157470 a (algebraMap K F z) q i = algebraMap K F (c i) * a (σ i) := by
  obtain ⟨k, s⟩ := q
  fin_cases k <;> cases s
  · exact ⟨1, fun _ => 1, fun _ => Or.inl rfl, fun i => by fin_cases i <;> simp [v157470, v992182, w002935]⟩
  · exact ⟨⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩, fun _ => 1, fun _ => Or.inl rfl,
      fun i => by fin_cases i <;> simp [v157470, v992182, w002935, w023256]⟩
  · exact ⟨Equiv.swap 1 2, fun _ => 1, fun _ => Or.inl rfl,
      fun i => by fin_cases i <;> simp [v157470, v992182, w002935, Equiv.swap_apply_of_ne_of_ne]⟩
  · exact ⟨⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩, fun _ => 1, fun _ => Or.inl rfl,
      fun i => by fin_cases i <;> simp [v157470, v992182, w002935, w023256]⟩
  · exact ⟨⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩, ![1, z, 1, z],
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [v157470, v992182, w002935]⟩
  · exact ⟨⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩, ![1, z, 1, z],
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [v157470, v992182, w002935, w023256]⟩

theorem w895975 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (q : Fin 3 × Bool) :
    n746359 w (v157470 a (algebraMap K F z) q) = n746359 w a ∧ f670928 D w (v157470 a (algebraMap K F z) q) = f670928 D w a := by
  obtain ⟨σ, c, hc, hb⟩ := w201345 a z q
  have hu : w (algebraMap K F z) = 1 :=
    w243473 w (by rw [← map_pow, hz, map_neg, map_one])
  refine w937737 D w a _ σ c (fun i => ?_) hb
  rcases hc i with h | h <;> rw [h]
  · rw [map_one, map_one]
  · exact hu

theorem w213752 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (a : Fin 4 → F) (i j : Fin 4) :
    S.w579066 (a i ^ 4 * a j ^ 4) ≤ n746359 S.w579066 a ^ 8 := by
  have hi : S.w579066 (a i) ≤ n746359 S.w579066 a :=
    Finset.le_sup (f := fun k => S.w579066 (a k)) (Finset.mem_univ i)
  have hj : S.w579066 (a j) ≤ n746359 S.w579066 a :=
    Finset.le_sup (f := fun k => S.w579066 (a k)) (Finset.mem_univ j)
  rw [map_mul, map_pow, map_pow, show 8 = 4 + 4 from rfl, pow_add]
  exact mul_le_mul' (pow_le_pow_left' hi 4) (pow_le_pow_left' hj 4)

theorem w060269 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (x y c : F) (hN : n746359 S.w579066 a ≠ 0)
    (hy : S.w579066 y = n746359 S.w579066 a ^ 8) (hc : S.w579066 c ≤ n746359 S.w579066 a ^ 8) (hxy : x - y = 2 * c)
    (d : S.Dir) : S.w d x = S.w d y := by
  refine w771906 S ?_ d
  have h2 : S.w579066 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < n746359 S.w579066 a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  rw [hxy, hy, map_mul]
  calc S.w579066 2 * S.w579066 c ≤ S.w579066 2 * n746359 S.w579066 a ^ 8 := mul_le_mul' le_rfl hc
    _ < n746359 S.w579066 a ^ 8 := mul_lt_of_lt_one_left hpos h2

theorem w344715 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : n746359 S.w579066 a ≠ 0) (hP : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4) (i j : Fin 4)
    (hij : i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have hy : S.w579066 ((a 0 ^ 4 - a 1 ^ 4) ^ 2) = n746359 S.w579066 a ^ 8 := by rw [map_pow, hP, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact w060269 S a _ _ _ hN hy (w213752 S a 0 1) (by ring) d
  · exact w060269 S a _ _ (a 2 ^ 4 * a 2 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 1 ^ 4)
      hN hy (Valuation.map_add_le _ (Valuation.map_sub_le _ (w213752 S a 2 2)
        (w213752 S a 0 0)) (w213752 S a 0 1))
      (by linear_combination heq) d

theorem w977982 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : n746359 S.w579066 a ≠ 0) (hR : S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4) (i j : Fin 4)
    (hij : i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.w579066 ((a 0 ^ 4 - a 2 ^ 4) ^ 2) = n746359 S.w579066 a ^ 8 := by rw [map_pow, hR, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact w060269 S a _ _ _ hN hy (w213752 S a 0 2) (by ring) d
  · exact w060269 S a _ _ (a 1 ^ 4 * a 1 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 2 ^ 4)
      hN hy (Valuation.map_add_le _ (Valuation.map_sub_le _ (w213752 S a 1 1)
        (w213752 S a 0 0)) (w213752 S a 0 2))
      (by linear_combination heq) d

theorem w459395 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : n746359 S.w579066 a ≠ 0) (hQ : S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4) (i j : Fin 4)
    (hij : i = 1 ∧ j = 2 ∨ i = 0 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.w579066 ((a 1 ^ 4 - a 2 ^ 4) ^ 2) = n746359 S.w579066 a ^ 8 := by rw [map_pow, hQ, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact w060269 S a _ _ _ hN hy (w213752 S a 1 2) (by ring) d
  · exact w060269 S a _ _ (a 1 ^ 4 * a 2 ^ 4) hN hy (w213752 S a 1 2)
      (by linear_combination heq) d

theorem w138798 {F : Type} [Field F] (w : Valuation F Γ)
    (e P R Q L1 L2 w556393 w383021 w851666 w732818 : F) (h1 : w (e * w383021) = w L1) (h2 : w (e * w851666) = w L2)
    (h3 : w (e * w732818) = w w556393) (w721042 : w w383021 = w P ^ 2) (w315701 : w w851666 = w R ^ 2)
    (w015004 : w w732818 = w Q ^ 2) :
    w (e ^ 2 * P ^ 2 * R * Q) ^ 2 = w L1 ^ 2 * w L2 * w w556393 ∧
      w (e ^ 2 * P * R ^ 2 * Q) ^ 2 = w L1 * w L2 ^ 2 * w w556393 := by
  rw [← h1, ← h2, ← h3]
  simp only [map_mul, w721042, w315701, w015004, pow_succ, pow_zero, one_mul]
  constructor <;> ac_rfl

theorem w371190 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hN : n746359 S.w579066 a ≠ 0) (X : Γ)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (d : S.Dir) (i j k l m n : Fin 4) (hij : i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3)
    (w794563 : k = 0 ∧ l = 2 ∨ k = 1 ∧ l = 3) (hmn : m = 1 ∧ n = 2 ∨ m = 0 ∧ n = 3)
    (hi : S.w579066 (a i) = n746359 S.w579066 a) (hj : S.w579066 (a j) = n746359 S.w579066 a)
    (hk : S.w579066 (a k) = n746359 S.w579066 a) (hl : S.w579066 (a l) = n746359 S.w579066 a)
    (hm : S.w579066 (a m) = n746359 S.w579066 a) (hn : S.w579066 (a n) = n746359 S.w579066 a)
    (hG : S.w d (v132842 D a i j / (a i * a j)) ^ 2 * S.w d (v132842 D a k l / (a k * a l)) *
      S.w d (v132842 D a m n / (a m * a n)) ≤ X ^ 2)
    (hG' : S.w d (v132842 D a i j / (a i * a j)) * S.w d (v132842 D a k l / (a k * a l)) ^ 2 *
      S.w d (v132842 D a m n / (a m * a n)) ≤ X ^ 2) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have w307565 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have w078273 : k ≠ l := by rcases w794563 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have w964551 : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  obtain ⟨s1, s2⟩ := w138798 (S.w d) e _ _ _ _ _ _ _ _ _
    (w964168 S a e he i j w307565 hi hj d)
    (w964168 S a e he k l w078273 hk hl d)
    (w964168 S a e he m n w964551 hm hn d)
    (w344715 S a heq hN h1.1 i j hij d)
    (w977982 S a heq hN h1.2.1 k l w794563 d)
    (w459395 S a heq hN h1.2.2 m n hmn d)
  exact ⟨(pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (s1 ▸ hG),
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (s2 ▸ hG')⟩

theorem w198284 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (w286148 : ∀ i j, i ≠ j → max (w (a i)) (w (a j)) = n746359 w a) :
    (∃ i j : Fin 4, (i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3) ∧ w (a i) = n746359 w a ∧ w (a j) = n746359 w a) ∧
    (∃ i j : Fin 4, (i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3) ∧ w (a i) = n746359 w a ∧ w (a j) = n746359 w a) ∧
    (∃ i j : Fin 4, (i = 1 ∧ j = 2 ∨ i = 0 ∧ j = 3) ∧ w (a i) = n746359 w a ∧ w (a j) = n746359 w a) := by
  have t : ∀ i j : Fin 4, i ≠ j → w (a i) = n746359 w a ∨ w (a j) = n746359 w a := fun i j h => by
    rcases max_choice (w (a i)) (w (a j)) with e | e <;> rw [w286148 i j h] at e
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  have w520238 := t 0 1 (by decide)
  have w575055 := t 0 2 (by decide)
  have w955894 := t 0 3 (by decide)
  have w082367 := t 1 2 (by decide)
  have w117642 := t 1 3 (by decide)
  have w601984 := t 2 3 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · by_cases h0 : w (a 0) = n746359 w a
    · by_cases h1 : w (a 1) = n746359 w a
      · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩, h0, h1⟩
      · exact ⟨2, 3, Or.inr ⟨rfl, rfl⟩, w082367.resolve_left h1, w117642.resolve_left h1⟩
    · exact ⟨2, 3, Or.inr ⟨rfl, rfl⟩, w575055.resolve_left h0, w955894.resolve_left h0⟩
  · by_cases h0 : w (a 0) = n746359 w a
    · by_cases h2 : w (a 2) = n746359 w a
      · exact ⟨0, 2, Or.inl ⟨rfl, rfl⟩, h0, h2⟩
      · exact ⟨1, 3, Or.inr ⟨rfl, rfl⟩, w082367.resolve_right h2, w601984.resolve_left h2⟩
    · exact ⟨1, 3, Or.inr ⟨rfl, rfl⟩, w520238.resolve_left h0, w955894.resolve_left h0⟩
  · by_cases h1 : w (a 1) = n746359 w a
    · by_cases h2 : w (a 2) = n746359 w a
      · exact ⟨1, 2, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
      · exact ⟨0, 3, Or.inr ⟨rfl, rfl⟩, w575055.resolve_right h2, w601984.resolve_left h2⟩
    · exact ⟨0, 3, Or.inr ⟨rfl, rfl⟩, w520238.resolve_right h1, w117642.resolve_left h1⟩

namespace w702742

theorem w253875 {N m S p q ε X : Γ} (hN : N ≠ 0) (hm : m ≠ 0) (hp : p ≠ 0)
    (w237598 : p ≤ N ^ 4) (hε : ε * N ^ 8 * m * N ≤ S) (hq : q < p ^ 2 / N ^ 8)
    (w512847 : (S / N ^ 2) ^ 4 * (p ^ 2 / N ^ 8) ^ 2 / ((m / N) ^ 4 * max (p ^ 2 / N ^ 8) q) ≤ X ^ 2) :
    ε ^ 2 * p ^ 2 * N ^ 4 * N ^ 4 ≤ X ∧ ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4 ≤ X := by
  rw [max_eq_left hq.le] at w512847
  have h2 : (ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4) ^ 2 ≤ X ^ 2 := by
    calc (ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4) ^ 2
        = ((ε * N ^ 8 * m * N) / N ^ 2) ^ 4 * (p ^ 2 / N ^ 8) ^ 2 /
          ((m / N) ^ 4 * (p ^ 2 / N ^ 8)) := by field_simp
      _ ≤ (S / N ^ 2) ^ 4 * (p ^ 2 / N ^ 8) ^ 2 / ((m / N) ^ 4 * (p ^ 2 / N ^ 8)) := by
        gcongr
        all_goals exact zero_le
      _ ≤ X ^ 2 := w512847
  have h3 := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h2
  refine ⟨le_trans ?_ h3, h3⟩
  have h4 : p ^ 2 * N ^ 4 ≤ p * (N ^ 4) ^ 2 := by
    rw [sq, sq, mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' w237598 le_rfl)
  calc ε ^ 2 * p ^ 2 * N ^ 4 * N ^ 4 = ε ^ 2 * (p ^ 2 * N ^ 4) * N ^ 4 := by
        rw [mul_assoc (ε ^ 2)]
    _ ≤ ε ^ 2 * (p * (N ^ 4) ^ 2) * N ^ 4 := by gcongr
    _ = ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4 := by simp only [mul_assoc]

theorem w516588 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    ∃ k, n746359 w a = w (a k) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (a i)
  exact ⟨k, hk⟩

theorem w825019 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) : n746359 w a ≠ 0 := by
  intro h0
  have h := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ (0 : Fin 4))
  have h' : w (a 0) = 0 := le_antisymm (le_of_le_of_eq h h0) zero_le
  exact ha ((Valuation.zero_iff w).mp h')

theorem w641783 {F : Type} [Field F] (w : Valuation F Γ) (x y u v : F) (N : Γ)
    (hex : w x = N ∨ w y = N ∨ w u = N ∨ w v = N) (hu : w u ≤ N) (w573381 : w v ≤ N)
    (hx : w x < N) (hy : w y < N) (heq : u ^ 8 - v ^ 8 = x ^ 8 - y ^ 8) :
    w u = N ∧ w v = N := by
  have hs : w (u ^ 8 - v ^ 8) < N ^ 8 := by
    rw [heq]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [map_pow]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
  have hN : w u = N ∨ w v = N := by
    rcases hex with h | h | h | h
    · exact absurd h (ne_of_lt hx)
    · exact absurd h (ne_of_lt hy)
    · exact Or.inl h
    · exact Or.inr h
  rcases hN with h | h
  · refine ⟨h, ?_⟩
    by_contra w713276
    have hlt : w (v ^ 8) < w (u ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne w573381 w713276) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow, h] at hs
    exact lt_irrefl _ hs
  · refine ⟨?_, h⟩
    by_contra w713276
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hu w713276) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, h] at hs
    exact lt_irrefl _ hs

theorem w922554 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (i j : Fin 4) (w314287 : Γ)
    (hmax : max (S.w579066 (a i)) (S.w579066 (a j)) = w314287) (d : S.Dir) :
    ∃ c, (c = i ∨ c = j) ∧ S.w579066 (a c) = w314287 ∧
      S.w d (a c) = max (S.w d (a i)) (S.w d (a j)) := by
  rcases lt_trichotomy (S.w579066 (a i)) (S.w579066 (a j)) with h | h | h
  · have hd := w603848 S h d
    exact ⟨j, Or.inr rfl, by rw [← hmax, max_eq_right h.le], (max_eq_right hd.le).symm⟩
  · have hi : S.w579066 (a i) = w314287 := by rw [← hmax, h, max_self]
    rcases le_total (S.w d (a i)) (S.w         d (a j)) with hd | hd
    · exact ⟨j, Or.inr rfl, by rw [←           h]; exact hi, (max_eq_right hd).symm⟩
    · exact ⟨i, Or.inl rfl, hi, (max_eq_left   hd).symm⟩
  · have hd := w603848 S h d
    exact ⟨i, Or.inl rfl, by rw [← hmax, max_eq_left h.le], (max_eq_left hd.le).symm⟩

theorem w203493 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (t : Fin 4) (d : S.Dir)
    (ht : S.w d (a t) = n746359 (S.w d) a) : S.w579066 (a t) = n746359 S.w579066 a := by
  obtain ⟨k, hk⟩ := w516588 S.w579066 a
  refine le_antisymm (Finset.le_sup (f := fun i => S.w579066 (a i)) (Finset.mem_univ t)) ?_
  rw [hk]
  by_contra h
  have hd := w603848 S (not_le.mp h) d
  rw [ht] at hd
  exact absurd (Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ k)) (not_le.mpr hd)

theorem w880466 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (hN : n746359 S.w579066 a ≠ 0)
    (hP : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 1 ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have hy : S.w579066 ((a 0 ^ 4 - a 1 ^ 4) ^ 2) = n746359 S.w579066 a ^ 8 := by rw [map_pow, hP, ← pow_mul]
  have h1 : S.w579066 (a 1) ≤ n746359 S.w579066 a :=
    Finset.le_sup (f := fun k => S.w579066 (a k)) (Finset.mem_univ 1)
  have hc : S.w579066 (a 1 ^ 4 * (a 0 ^ 4 - a 1 ^ 4)) ≤ n746359 S.w579066 a ^ 8 := by
    rw [map_mul, map_pow, hP, show 8 = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' h1 4) le_rfl
  rw [← map_pow]
  exact w060269 S a _ _ _ hN hy hc (by ring) d

theorem w480709 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (hN : n746359 S.w579066 a ≠ 0)
    (hP : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4) (c : Fin 4) (d : S.Dir) :
    S.w d 4 * S.w d (a c) ^ 8 < S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have h2 : S.w579066 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hc : S.w579066 (a c) ≤ n746359 S.w579066 a :=
    Finset.le_sup (f := fun k => S.w579066 (a k)) (Finset.mem_univ c)
  have hpos : 0 < n746359 S.w579066 a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h0 : S.w579066 (4 * a c ^ 8) < S.w579066 ((a 0 ^ 4 - a 1 ^ 4) ^ 2) := by
    rw [map_pow, hP, ← pow_mul, map_mul, map_pow, show (4 : F) = 2 * 2 by norm_num, map_mul]
    calc S.w579066 2 * S.w579066 2 * S.w579066 (a c) ^ 8 ≤ S.w579066 2 * n746359 S.w579066 a ^ 8 :=
          mul_le_mul' ((mul_le_mul' le_rfl h2.le).trans_eq (mul_one _)) (pow_le_pow_left' hc 8)
      _ < n746359 S.w579066 a ^ 8 := mul_lt_of_lt_one_left hpos h2
  have hd := w603848 S h0 d
  rwa [map_mul, map_pow, map_pow] at hd

theorem w221776 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a b : Fin 4 → F) (e : F) (X : Γ) (i j : Fin 4)
    (hN : n746359 w a ≠ 0) (w369194 : n746359 w b = n746359 w a) (w536220 : f670928 D w b = f670928 D w a)
    (hbe : w (v641011 b) = w (a 0 ^ 4 - a 1 ^ 4) ^ 2) (hm0 : max (w (b 0)) (w (b 1)) ≠ 0)
    (hc : max (w (b 0)) (w (b 1)) * n746359 w a = w (a i) * w (a j))
    (hai : a i ≠ 0) (haj : a j ≠ 0)
    (hL : w (v132842 D a i j / (a i * a j)) = w e * n746359 w a ^ 8)
    (hR : w (a 0 ^ 4 - a 2 ^ 4) = n746359 w a ^ 4) (hR' : w (a 1 ^ 4 - a 2 ^ 4) = n746359 w a ^ 4)
    (hP : a 0 ^ 4 - a 1 ^ 4 ≠ 0)
    (hq : w 4 * max (w (b 0)) (w (b 1)) ^ 8 < w (a 0 ^ 4 - a 1 ^ 4) ^ 2)
    (w512847 : p531163 D w b ≤ X ^ 2) :
    w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hp : w (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by simpa using hP
  have w237598 : w (a 0 ^ 4 - a 1 ^ 4) ≤ n746359 w a ^ 4 := by
    have h0 : w (a 0) ≤ n746359 w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0)
    have h1 : w (a 1) ≤ n746359 w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 1)
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_pow]; exact pow_le_pow_left' h0 4
    · rw [map_pow]; exact pow_le_pow_left' h1 4
  have hij : w (v132842 D a i j) = w e * n746359 w a ^ 8 * (w (a i) * w (a j)) := by
    rw [map_div₀, map_mul, div_eq_iff (mul_ne_zero (by simpa using hai) (by simpa using haj))]
      at hL
    exact hL
  have hε : w e * n746359 w a ^ 8 * max (w (b 0)) (w (b 1)) * n746359 w a ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2) := by
    rw [mul_assoc _ (max _ _), hc, ← hij]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hq' : w 4 * (max (w (b 0)) (w (b 1)) / n746359 w a) ^ 8 <
      w (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 w a ^ 8 := by
    rw [div_pow, ← mul_div_assoc]
    exact div_lt_div_of_pos_right hq (zero_lt_iff.mpr (pow_ne_zero _ hN))
  unfold p531163 o097893 e721402 at w512847
  rw [w536220, w369194, hbe] at w512847
  have h := w253875 hN hm0 hp w237598 hε hq' w512847
  simp only [map_mul, map_pow, hR, hR']
  exact h

theorem w683526 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ¬ ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (hX : X = f670928 D S.w579066 a ^ 2) (hjm : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a)
    (w247376 : ∀ k, w743370 D S.w579066 S.δ0 (w021641 k a) ≤ S.w579066 2 * f670928 D S.w579066 a ^ 2)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (d : S.Dir)
    (s : Bool)
    (hr : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (0, s)))
    (hc : e721402 (S.w d) (v157470 a (algebraMap K F z) (0, s)) < 1)
    (w512847 : w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (w799734 : w359541 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨w369194, w536220⟩ := w895975 D (S.w d) a z hz (0, s)
  have hN := w825019 (S.w d) a (hs.ne 0)
  have w595136 := w825019 S.w579066 a (hs.ne 0)
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
    intro h
    have h' := h1.1
    rw [h, map_zero] at h'
    exact pow_ne_zero 4 w595136 h'.symm
  have hpos : p531163 D (S.w d) (v157470 a (algebraMap K F z) (0, s)) ≤ X ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) w512847
  have hem : max (S.w d (v157470 a (algebraMap K F z) (0, s) 0))
      (S.w d (v157470 a (algebraMap K F z) (0, s) 1)) < n746359 (S.w d) a := by
    unfold e721402 at hc
    rw [w369194, div_lt_one₀ (zero_lt_iff.mpr hN)] at hc
    exact hc
  have w297025 := w880466 S a w595136 h1.1 d
  have hle : ∀ i, S.w d (a i) ≤ n746359 (S.w d) a := fun i =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ i)
  have hw0 : ∀ i, S.w d (a i) ≠ 0 := fun i => by simpa using hs.ne i
  obtain ⟨k, hk⟩ := w516588 (S.w d) a
  have w963490 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  cases s
  · have hb : v157470 a (algebraMap K F z) (0, false) = a := by simp [v157470, v992182, w002935]
    rw [hb] at hem hpos w369194 w536220
    have hx : S.w d (a 0) < n746359 (S.w d) a := (le_max_left _ _).trans_lt hem
    have hy : S.w d (a 1) < n746359 (S.w d) a := (le_max_right _ _).trans_lt hem
    have hex : S.w d (a 0) = n746359 (S.w d) a ∨ S.w d (a 1) = n746359 (S.w d) a ∨
        S.w d (a 2) = n746359 (S.w d) a ∨ S.w d (a 3) = n746359 (S.w d) a := by
      rcases w963490 with rfl | rfl | rfl | rfl
      · exact Or.inl hk.symm
      · exact Or.inr (Or.inl hk.symm)
      · exact Or.inr (Or.inr (Or.inl hk.symm))
      · exact Or.inr (Or.inr (Or.inr hk.symm))
    obtain ⟨h2, -⟩ := w641783 (S.w d) (a 0)                      (a 1) (a 2) (a 3) _ hex (hle 2)
      (hle 3) hx hy (by linear_combination (-1 : F) * hs.eq)
    have w957186 := w203493 S a 2 d h2
    obtain ⟨c, w493305, hc0, hcd⟩ := w922554                     S a 0 1 _ (w286148 0 1 (by decide)) d
    have hR : S.w d (a 0 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow, h2]; exact pow_lt_pow_left₀ hx     zero_le (by norm_num)), map_pow, h2]
    have hR' : S.w d (a 1 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow, h2]; exact pow_lt_pow_left₀ hy     zero_le (by norm_num)), map_pow, h2]
    have w009678 : c ≠ 2 := by rcases w493305 with rfl | rfl <;> decide
    have hL : S.w d (v132842 D a c 2 / (a c * a 2)) = S.w d e * n746359 (S.w d) a ^ 8 := by
      rw [← w964168 S a e he c 2 w009678 hc0 w957186 d,          map_mul]
      rcases w493305 with rfl | rfl
      · rw [w977982 S a hs.eq w595136 h1.2.1 0 2 (Or.inl         ⟨rfl, rfl⟩) d, hR, ← pow_mul]
      · rw [w459395 S a hs.eq w595136 h1.2.2 1 2 (Or.inl         ⟨rfl, rfl⟩) d, hR', ← pow_mul]
    refine w221776 D (S.w d) a a e X c 2 hN                      w369194 w536220 w297025
      (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw0 0)) (le_max_left _ _)))
      (by rw [← hcd, h2]) (hs.ne c) (hs.ne 2) hL hR hR' hP0
      (by rw [← hcd]; exact w480709 S a w595136                  h1.1 c d) hpos
  · have hb : v157470 a (algebraMap K F z) (0, true) = w023256 a := by simp [v157470, v992182, w002935]
    have w055743 : w023256 a 0 = a 2 := rfl
    have hb1 : w023256 a 1 = a 3 := rfl
    rw [hb] at hem hpos w369194 w536220
    rw [w055743, hb1] at hem
    have hx : S.w d (a 2) < n746359 (S.w d) a := (le_max_left _ _).trans_lt hem
    have hy : S.w d (a 3) < n746359 (S.w d) a := (le_max_right _ _).trans_lt hem
    have hex : S.w d (a 2) = n746359 (S.w d) a ∨ S.w d (a 3) = n746359 (S.w d) a ∨
        S.w d (a 0) = n746359 (S.w d) a ∨ S.w d (a 1) = n746359 (S.w d) a := by
      rcases w963490 with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl hk.symm))
      · exact Or.inr (Or.inr (Or.inr hk.symm))
      · exact Or.inl hk.symm
      · exact Or.inr (Or.inl hk.symm)
    obtain ⟨h0, w860464⟩ := w641783 (S.w d) (a 2) (a                    3) (a 0) (a 1) _ hex (hle 0)
      (hle 1) hx hy (by linear_combination hs.eq)
    have w501297 := w203493 S a 0 d h0
    obtain ⟨c, w493305, hc0, hcd⟩ := w922554 S a 2                      3 _ (w286148 2 3 (by decide)) d
    have hR : S.w d (a 0 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_left _ (by
        rw [map_pow, map_pow, h0]; exact pow_lt_pow_left₀ hx zero_le    (by norm_num)), map_pow, h0]
    have hR' : S.w d (a 1 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_left _ (by
        rw [map_pow, map_pow, w860464]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)), map_pow,
        w860464]
    have w009678 : (0 : Fin 4) ≠ c := by rcases w493305 with rfl | rfl <;> decide
    have hL : S.w d (v132842 D a 0 c / (a 0 * a c)) = S.w d e * n746359 (S.w d) a ^ 8 := by
      rw [← w964168 S a e he 0 c w009678 w501297 hc0 d, map_mul]
      rcases w493305 with rfl | rfl
      · rw [w977982 S a hs.eq w595136 h1.2.1 0 2 (Or.inl                ⟨rfl, rfl⟩) d, hR, ← pow_mul]
      · rw [w459395 S a hs.eq w595136 h1.2.2 0 3 (Or.inr                ⟨rfl, rfl⟩) d, hR', ← pow_mul]
    have hbe : v641011 (w023256 a) = a 0 ^ 8 - a 1 ^ 8 := by
      unfold v641011
      rw [w055743, hb1]
      linear_combination (-1 : F) * hs.eq
    refine w221776 D (S.w d) a (w023256 a) e X 0                        c hN w369194 w536220
      (by rw [hbe]; exact w297025)
      (by rw [w055743]; exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw0 2)) (le_max_left _ _)))
      (by rw [w055743, hb1, ← hcd, h0, mul_comm]) (hs.ne 0) (hs.ne c)   hL hR hR' hP0
      (by rw [w055743, hb1, ← hcd]; exact w480709 S a                   w595136 h1.1 c d) hpos

theorem w340170 (ε N m r p q f670928 w903336 w392929 X : Γ) (hN : N ≠ 0) (hm : m ≠ 0)
    (hr : r ≠ 0) (hep : ε * N ^ 8 * m * N ≤ f670928 * N ^ 2) (hnb : w903336 * N ^ 8 = r ^ 2)
    (h4 : w392929 * m ^ 8 ≤ r ^ 2)
    (w512847 : f670928 ^ 4 * w903336 ^ 2 / ((m / N) ^ 4 * max w903336 (w392929 * (m / N) ^ 8)) ≤ X ^ 2)
    (hp : p ≤ N ^ 4) (hq : q ≤ N ^ 4) (w807921 : r ≤ N ^ 4) :
    ε ^ 2 * p ^ 2 * r * q ≤ X ∧ ε ^ 2 * p * r ^ 2 * q ≤ X := by
  have w393059 : (0 : Γ) < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have w942893 : w903336 ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hnb
    exact hr ((pow_eq_zero_iff two_ne_zero).mp hnb.symm)
  have w978027 : max w903336 (w392929 * (m / N) ^ 8) = w903336 := by
    refine max_eq_left ?_
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ w393059, hnb]
    exact h4
  rw [w978027] at w512847
  have ht : m / N ≠ 0 := div_ne_zero hm hN
  have w358315 : ε * N ^ 8 * (m / N) ≤ f670928 := by
    have hN2 : (0 : Γ) < N ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
    rw [← mul_le_mul_iff_left₀ hN2]
    calc ε * N ^ 8 * (m / N) * N ^ 2 = ε * N ^ 8 * (m / N * N) * N := by
          rw [pow_two]; ac_rfl
      _ = ε * N ^ 8 * m * N := by rw [div_mul_cancel₀ _ hN]
      _ ≤ f670928 * N ^ 2 := hep
  generalize m / N = t at w512847 w358315 ht
  have hden : (0 : Γ) < t ^ 4 * w903336 := zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ ht) w942893)
  have hG : (ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ w512847
    rw [le_div_iff₀ hden]
    calc (ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4) ^ 2 * (t ^ 4 * w903336)
        = ε ^ 4 * N ^ 24 * t ^ 4 * w903336 * r ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = (ε * N ^ 8 * t) ^ 4 * w903336 ^ 2 := by
          rw [← hnb]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ f670928 ^ 4 * w903336 ^ 2 := mul_le_mul' (pow_le_pow_left₀ zero_le w358315 4) le_rfl
  have hG' := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hG
  constructor
  · refine le_trans ?_ hG'
    calc ε ^ 2 * p ^ 2 * r * q ≤ ε ^ 2 * (N ^ 4) ^ 2 * r * N ^ 4 :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hp 2)) le_rfl) hq
      _ = ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4 := by rw [pow_two (N ^ 4)]; ac_rfl
  · refine le_trans ?_ hG'
    exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hp)
      (by rw [pow_two]; exact mul_le_mul' le_rfl w807921)) hq

theorem w018219 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a) (d : S.Dir)
    (k l u v : Fin 4) (hku : k ≠ u) (hkv : k ≠ v) (hlu : l ≠ u) (hlv : l ≠ v) (w794563 : k ≠ l)
    (huv : u ≠ v) (w264725 : ∀ t, t = k ∨ t = l ∨ t = u ∨ t = v)
    (heq : a k ^ 8 - a l ^ 8 = a u ^ 8 - a v ^ 8)
    (hc : max (S.w d (a k)) (S.w d (a l)) < n746359 (S.w d) a) :
    ∃ i j, i ≠ j ∧ S.w579066 (a i) = n746359 S.w579066 a ∧ S.w579066 (a j) = n746359 S.w579066 a ∧
      S.w d (a j) = n746359 (S.w d) a ∧ S.w d (a i) < n746359 (S.w d) a ∧
      max (S.w d (a k)) (S.w d (a l)) = S.w d (a i) := by
  have hle : ∀ t, S.w d (a t) ≤ n746359 (S.w d) a := fun t =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ t)
  have w635673 : ∀ t, S.w579066 (a t) ≤ n746359 S.w579066 a := fun t =>
    Finset.le_sup (f := fun k => S.w579066 (a k)) (Finset.mem_univ t)
  have hk : S.w d (a k) < n746359 (S.w d) a := lt_of_le_of_lt (le_max_left _ _) hc
  have hl : S.w d (a l) < n746359 (S.w d) a := lt_of_le_of_lt (le_max_right _ _) hc
  have w376869 : ∀ t, S.w d (a t) < n746359 (S.w d) a → S.w d (a t ^ 8) < n746359 (S.w d) a ^ 8 :=
    fun t h => by rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
  have hK : S.w d (a u ^ 8 - a v ^ 8) < n746359 (S.w d) a ^ 8 :=
    heq ▸ lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (w376869 k hk) (w376869 l hl))
  have hK' : S.w d (a v ^ 8 - a u ^ 8) < n746359 (S.w d) a ^ 8 := by
    rw [Valuation.map_sub_swap]; exact hK
  have key : ∀ x y, S.w d (a x ^ 8 - a y ^ 8) < n746359 (S.w d) a ^ 8 →
      S.w d (a x) = n746359 (S.w d) a → S.w d (a y) = n746359 (S.w d) a := fun x y hxy hx => by
    by_contra hy
    have hy' := w376869 y (lt_of_le_of_ne (hle y) hy)
    have e := Valuation.map_sub_eq_of_lt_left (S.w d)
      (show S.w d (a y ^ 8) < S.w d (a x ^ 8) by rw [map_pow (S.w d) (a x), hx]; exact hy')
    rw [e, map_pow, hx] at hxy
    exact lt_irrefl _ hxy
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.w d (a i))
  have ht' : n746359 (S.w d) a = S.w d (a t) := ht
  have htop : S.w d (a u) = n746359 (S.w d) a ∧ S.w d (a v) = n746359 (S.w d) a := by
    rcases w264725 t with rfl | rfl | rfl | rfl
    · exact absurd ht'.symm (ne_of_lt hk)
    · exact absurd ht'.symm (ne_of_lt hl)
    · exact ⟨ht'.symm, key _ v hK ht'.symm⟩
    · exact ⟨key _ u hK' ht'.symm, ht'.symm⟩
  have top : ∀ x y, x ≠ y → S.w d (a y) ≤ S.w d (a x) → S.w579066 (a x) = n746359 S.w579066 a :=
    fun x y hxy h => by
    by_contra hx
    have hlt : S.w579066 (a x) < n746359 S.w579066 a := lt_of_le_of_ne (w635673 x) hx
    have hy : S.w579066 (a y) = n746359 S.w579066 a := by
      rcases max_choice (S.w579066 (a x)) (S.w579066 (a y)) with e | e <;> rw [w286148 x y hxy] at e
      · exact absurd e.symm (ne_of_lt hlt)
      · exact e.symm
    exact absurd h (not_le.mpr (w603848 S
      (show S.w579066 (a x) < S.w579066 (a y) by rw [hy]; exact hlt) d))
  obtain ⟨j, w844594, hj0⟩ : ∃ j, (j = u ∨ j = v) ∧ S.w579066 (a j) = n746359 S.w579066 a := by
    rcases max_choice (S.w579066 (a u)) (S.w579066 (a v)) with e | e <;> rw [w286148 u v huv] at e
    · exact ⟨u, Or.inl rfl, e.symm⟩
    · exact ⟨v, Or.inr rfl, e.symm⟩
  have w080892 : S.w d (a j) = n746359 (S.w d) a := by
    rcases w844594 with rfl | rfl
    exacts [htop.1, htop.2]
  rcases le_total (S.w d (a k)) (S.w d (a l)) with h | h
  · refine ⟨l, j, ?_, top l k (Ne.symm w794563) h, hj0, w080892, hl, max_eq_right h⟩
    rcases w844594 with rfl | rfl
    exacts [hlu, hlv]
  · refine ⟨k, j, ?_, top k l w794563 h, hj0, w080892, hk, max_eq_left h⟩
    rcases w844594 with rfl | rfl
    exacts [hku, hkv]

theorem w751883 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (hN : n746359 S.w579066 a ≠ 0)
    (hR : S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.w579066 ((a 0 ^ 4 - a 2 ^ 4) ^ 2) = n746359 S.w579066 a ^ 8 := by rw [map_pow, hR, ← pow_mul]
  rw [← map_pow]
  exact w060269 S a _ _ (a 0 ^ 4 * a 2 ^ 4 - a 2 ^ 4 * a 2 ^ 4) hN hy
    (Valuation.map_sub_le _ (w213752 S a 0 2) (w213752 S a 2 2))
    (by ring) d

theorem w592550 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (w713276 : ∀ i, a i ≠ 0) (e : F)
    (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (i j : Fin 4) (hij : i ≠ j) (w802658 : S.w579066 (a i) = n746359 S.w579066 a) (hj0 : S.w579066 (a j) = n746359 S.w579066 a)
    (d : S.Dir) (w080892 : S.w d (a j) = n746359 (S.w d) a) (w759487 : S.w d (a i) < n746359 (S.w d) a) :
    S.w d e * n746359 (S.w d) a ^ 8 * S.w d (a i) * n746359 (S.w d) a ≤
      f670928 D (S.w d) a * n746359 (S.w d) a ^ 2 := by
  have hl := w964168 S a e he i j hij w802658 hj0 d
  have hs : S.w d (a i ^ 8 + a j ^ 8) = n746359 (S.w d) a ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right, map_pow, w080892]
    rw [map_pow, map_pow, w080892]
    exact pow_lt_pow_left₀ w759487 zero_le (by norm_num)
  have hN : n746359 (S.w d) a ≠ 0 := by rw [← w080892]; simpa using w713276 j
  have w618899 : S.w d (v132842 D a i j) =
      S.w d e * n746359 (S.w d) a ^ 8 * S.w d (a i) * n746359 (S.w d) a := by
    have hm : a i * a j ≠ 0 := mul_ne_zero (w713276 i) (w713276 j)
    rw [map_mul, hs] at hl
    rw [← div_mul_cancel₀ (v132842 D a i j) hm, map_mul, ← hl, map_mul, w080892]
    simp only [mul_assoc]
  rw [← w618899]
  unfold f670928
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (v132842 D a q.1 q.2))
    (Finset.mem_univ (i, j))


theorem w454228 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ¬ ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (hX : X = f670928 D S.w579066 a ^ 2) (hjm : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a)
    (w247376 : ∀ k, w743370 D S.w579066 S.δ0 (w021641 k a) ≤ S.w579066 2 * f670928 D S.w579066 a ^ 2)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (d : S.Dir)
    (s : Bool)
    (hr : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (1, s)))
    (hc : e721402 (S.w d) (v157470 a (algebraMap K F z) (1, s)) < 1)
    (w512847 : w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (w799734 : w359541 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have w713276 := hs.ne
  obtain ⟨w285842, w148147⟩ := w895975 D (S.w d) a z hz (1, s)
  have w595136 : n746359 S.w579066 a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (w713276 0)))
      (Finset.le_sup (f := fun k => S.w579066 (a k)) (Finset.mem_univ 0))).ne'
  have hle : ∀ t, S.w d (a t) ≤ n746359 (S.w d) a := fun t =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ t)
  have w070265 : n746359 (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (w713276 0))) (hle 0)).ne'
  have w221876 : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    have h' := h1.2.1
    rw [h, map_zero] at h'
    exact w595136 ((pow_eq_zero_iff (by norm_num)).mp h'.symm)
  have hc' : max (S.w d (v157470 a (algebraMap K F z) (1, s) 0))
      (S.w d (v157470 a (algebraMap K F z) (1, s) 1)) < n746359 (S.w d) a := by
    have h' := hc
    unfold e721402 at h'
    rwa [w285842, div_lt_one₀ (zero_lt_iff.mpr w070265)] at h'
  obtain ⟨i, j, hij, w802658, hj0, w080892, w759487, w978027, hbe⟩ : ∃ i j, i ≠ j ∧
      S.w579066 (a i) = n746359 S.w579066 a ∧ S.w579066 (a j) = n746359 S.w579066 a ∧
      S.w d (a j) = n746359 (S.w d) a ∧ S.w d (a i) < n746359 (S.w d) a ∧
      max (S.w d (v157470 a (algebraMap K F z) (1, s) 0))
        (S.w d (v157470 a (algebraMap K F z) (1, s) 1)) = S.w d (a i) ∧
      S.w d (v641011 (v157470 a (algebraMap K F z) (1, s))) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    cases s
    · have e0 : v157470 a (algebraMap K F z) (1, false) 0 = a 0 := by simp [v157470, v992182, w002935]
      have e1 : v157470 a (algebraMap K F z) (1, false) 1 = a 2 := by simp [v157470, v992182, w002935]
      have w779527 : v641011 (v157470 a (algebraMap K F z) (1, false)) = a 0 ^ 8 - a 2 ^ 8 := by
        simp [v641011, v157470, v992182, w002935]
      rw [e0, e1] at hc' ⊢
      rw [w779527, w751883 S a w595136 h1.2.1 d]
      obtain ⟨i, j, h⟩ := w018219 S a w286148 d 0                      2 1 3 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)    (by decide)
        (by linear_combination hs.eq) hc'
      exact ⟨i, j, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, rfl⟩
    · have e0 : v157470 a (algebraMap K F z) (1, true) 0 = a 1 := by simp [v157470, v992182, w002935, w023256]
      have e1 : v157470 a (algebraMap K F z) (1, true) 1 = a 3 := by simp [v157470, v992182, w002935, w023256]
      have w779527 : v641011 (v157470 a (algebraMap K F z) (1, true)) = a 0 ^ 8 - a 2 ^ 8 := by
        simp only [v641011, v157470, v992182, w002935, w023256, if_true]
        simp
        linear_combination (-1 : F) * hs.eq
      rw [e0, e1] at hc' ⊢
      rw [w779527, w751883 S a w595136 h1.2.1 d]
      obtain ⟨i, j, h⟩ := w018219 S a w286148 d                       1 3 0 2 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)   (by decide)
        (by linear_combination (-1 : F) * hs.eq) hc'
      exact ⟨i, j, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, rfl⟩
  have w253622 : p531163 D (S.w d) (v157470 a (algebraMap K F z) (1, s)) ≤ X ^ 2 :=
    le_trans (by unfold w211410; exact le_max_of_le_left (le_max_right _ _)) w512847
  unfold p531163 e721402 at w253622
  rw [w148147, w285842, w978027] at w253622
  have hnb : o097893 (S.w d) (v157470 a (algebraMap K F z) (1, s)) * n746359 (S.w d) a ^ 8 =
      S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    unfold o097893
    rw [w285842, div_mul_cancel₀ _ (pow_ne_zero _ w070265), hbe]
  have h4 : S.w d 4 * S.w d (a i) ^ 8 ≤ S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have h2 : S.w579066 (2 : F) < 1 := by
      have := S.small
      exact_mod_cast this
    have w110434 : S.w579066 (4 : F) < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) h2
    have hlt : S.w579066 (4 * a i ^ 8) < S.w579066 ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
      rw [map_mul, map_pow, map_pow, w802658, h1.2.1, ← pow_mul]
      exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ w595136)) w110434
    have h' := w603848 S hlt d
    rw [map_mul, map_pow, map_pow] at h'
    exact h'.le
  have w360717 : ∀ x y : Fin 4, S.w d (a x ^ 4 - a y ^ 4) ≤ n746359 (S.w d) a ^ 4 := fun x y =>
    Valuation.map_sub_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle x) 4)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle y) 4)
  have hm0 : S.w d (a i) ≠ 0 := (Valuation.ne_zero_iff _).mpr (w713276 i)
  have hr0 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := (Valuation.ne_zero_iff _).mpr w221876
  have w359813 := w340170 (S.w d e) (n746359 (S.w d) a) (S.w d (a i))
    (S.w d (a 0 ^ 4 - a 2 ^ 4)) (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 1 ^ 4 - a 2 ^ 4))
    (f670928 D (S.w d) a) (o097893 (S.w d) (v157470 a (algebraMap K F z) (1, s))) (S.w d 4) X w070265 hm0 hr0
    (w592550 S a w713276 e he i j hij w802658 hj0 d w080892 w759487) hnb h4 w253622
    (w360717 0 1) (w360717 1 2) (w360717 0 2)
  simp only [map_mul, map_pow]
  exact w359813

theorem w495655 {F : Type} [Field F] (w : Valuation F Γ) (x y u v : F)
    (N : Γ) (h : x ^ 8 + y ^ 8 = u ^ 8 + v ^ 8) (hx : w x < N) (hy : w y < N) (hu : w u ≤ N)
    (w573381 : w v ≤ N) (hN : w u = N ∨ w v = N) : w u = N ∧ w v = N := by
  have hs : w (u ^ 8 + v ^ 8) < N ^ 8 := by
    rw [← h]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_pow]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
  rcases hN with hu' | hv'
  · refine ⟨hu', ?_⟩
    by_contra w713276
    have hlt : w (v ^ 8) < w (u ^ 8) := by
      rw [map_pow, map_pow, hu']
      exact pow_lt_pow_left₀ (lt_of_le_of_ne w573381 w713276) zero_le (by norm_num)
    rw [Valuation.map_add_eq_of_lt_left _ hlt, map_pow, hu'] at hs
    exact lt_irrefl _ hs
  · refine ⟨?_, hv'⟩
    by_contra w713276
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, hv']
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hu w713276) zero_le (by norm_num)
    rw [Valuation.map_add_eq_of_lt_right _ hlt, map_pow, hv'] at hs
    exact lt_irrefl _ hs

theorem w850969 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hx : w x < N) (hy : w y = N) : w (x ^ 4 - y ^ 4) = N ^ 4 ∧ w (y ^ 4 - x ^ 4) = N ^ 4 := by
  have h : w (x ^ 4) < w (y ^ 4) := by
    rw [map_pow, map_pow, hy]
    exact pow_lt_pow_left₀ hx zero_le (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [Valuation.map_sub_eq_of_lt_right _ h, map_pow, hy]
  · rw [Valuation.map_sub_eq_of_lt_left _ h, map_pow, hy]

theorem w700000 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (a : Fin 4 → F) (i j : Fin 4) (N : Γ)
    (hij : max (S.w579066 (a i)) (S.w579066 (a j)) = N) (d : S.Dir) :
    ∃ c, (c = i ∨ c = j) ∧ S.w579066 (a c) = N ∧ S.w d (a c) = max (S.w d (a i)) (S.w d (a j)) := by
  have hi : S.w579066 (a i) ≤ N := by rw [← hij]; exact le_max_left _ _
  have hj : S.w579066 (a j) ≤ N := by rw [← hij]; exact le_max_right _ _
  have w574403 : S.w579066 (a i) = N ∨ S.w579066 (a j) = N := by
    rcases max_choice (S.w579066 (a i)) (S.w579066 (a j)) with e | e <;> rw [hij] at e
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  rcases le_total (S.w d (a j)) (S.w d (a i)) with h | h
  · by_cases hx : S.w579066 (a i) = N
    · exact ⟨i, Or.inl rfl, hx, (max_eq_left h).symm⟩
    · have hy := w574403.resolve_left hx
      have hlt : S.w579066 (a i) < S.w579066 (a j) := by rw [hy]; exact lt_of_le_of_ne hi hx
      exact absurd h (not_le.mpr (w603848 S hlt d))
  · by_cases hy : S.w579066 (a j) = N
    · exact ⟨j, Or.inr rfl, hy, (max_eq_right h).symm⟩
    · have hx := w574403.resolve_right hy
      have hlt : S.w579066 (a j) < S.w579066 (a i) := by rw [hx]; exact lt_of_le_of_ne hj hy
      exact absurd h (not_le.mpr (w603848 S hlt d))

theorem w567261 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (w713276 : ∀ i, a i ≠ 0) (X : Γ)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (hQ : S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (d : S.Dir) (c1 c2 t1 t2 : Fin 4)
    (hidx : c1 = 0 ∧ c2 = 3 ∧ t1 = 1 ∧ t2 = 2 ∨ c1 = 2 ∧ c2 = 1 ∧ t1 = 0 ∧ t2 = 3)
    (hc : max (S.w d (a c1)) (S.w d (a c2)) < n746359 (S.w d) a)
    (hpos : f670928 D (S.w d) a ^ 4 * (S.w d (a 1 ^ 8 + a 2 ^ 8) / n746359 (S.w d) a ^ 8) ^ 2 /
      ((max (S.w d (a c1)) (S.w d (a c2)) / n746359 (S.w d) a) ^ 4 *
        max (S.w d (a 1 ^ 8 + a 2 ^ 8) / n746359 (S.w d) a ^ 8)
          (S.w d 4 * (max (S.w d (a c1)) (S.w d (a c2)) / n746359 (S.w d) a) ^ 8)) ≤ X ^ 2) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have w595136 : n746359 S.w579066 a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using w713276 0))
      (Finset.le_sup (f := fun k => S.w579066 (a k)) (Finset.mem_univ 0))).ne'
  have w070265 : n746359 (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using w713276 0))
      (Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0))).ne'
  have w037374 : ∀ i, S.w d (a i) ≤ n746359 (S.w d) a := fun i =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ i)
  have hc1 : S.w d (a c1) < n746359 (S.w d) a := lt_of_le_of_lt (le_max_left _ _) hc
  have w009678 : S.w d (a c2) < n746359 (S.w d) a := lt_of_le_of_lt (le_max_right _ _) hc
  obtain ⟨i0, -, w802658⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.w d (a k))
  have w069362 : n746359 (S.w d) a = S.w d (a i0) := w802658
  have w264725 : ∀ i, i = c1 ∨ i = c2 ∨ i = t1 ∨ i = t2 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> intro i <;> fin_cases i <;>
      decide
  have hN' : S.w d (a t1) = n746359 (S.w d) a ∨ S.w d (a t2) = n746359 (S.w d) a := by
    rcases w264725 i0 with h | h | h | h <;> subst h
    · exact absurd w069362.symm (ne_of_lt hc1)
    · exact absurd w069362.symm (ne_of_lt w009678)
    · exact Or.inl w069362.symm
    · exact Or.inr w069362.symm
  have heq' : a c1 ^ 8 + a c2 ^ 8 = a t1 ^ 8 + a t2 ^ 8 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact heq
    · linear_combination -heq
  obtain ⟨w038255, w342257⟩ := w495655 (S.w d) _ _ _ _ _ heq' hc1 w009678 (w037374 t1)
    (w037374 t2) hN'
  have hPR : S.w d (a 0 ^ 4 - a 1 ^ 4) = n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨(w850969 _ _ _ _ hc1 w038255).1,
        (w850969 _ _ _ _ hc1 w342257).1⟩
    · exact ⟨(w850969 _ _ _ _ w009678 w038255).2,
        (w850969 _ _ _ _ hc1 w038255).2⟩
  have w348897 : c1 ≠ c2 := by rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  have w750987 : t1 ≠ t2 := by rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  obtain ⟨c, w672386, hc0, hcd⟩ := w700000 S a c1 c2 _ (w286148 c1 c2 w348897) d
  obtain ⟨t, htm, w846707, -⟩ := w700000 S a t1 t2 _ (w286148 t1 t2 w750987) d
  have hct : c ≠ t := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      rcases w672386 with rfl | rfl <;> rcases htm with rfl | rfl <;> decide
  have htd : S.w d (a t) = n746359 (S.w d) a := by rcases htm with rfl | rfl <;> assumption
  set M := max (S.w d (a c1)) (S.w d (a c2)) with w357003
  set w982008 := n746359 (S.w d) a with w860636
  have hM : M ≠ 0 := by rw [← hcd]; simpa using w713276 c
  have w268730 : S.w d (a c) < w982008 := by rw [hcd]; exact hc
  have w376869 : S.w d (a c ^ 8) < S.w d (a t ^ 8) := by
    rw [map_pow, map_pow, htd]; exact pow_lt_pow_left₀ w268730 zero_le (by norm_num)
  have hsum : S.w d (a c ^ 8 + a t ^ 8) = w982008 ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right _ w376869, map_pow, htd]
  have hl := w964168 S a e he c t hct hc0 w846707 d
  rw [map_mul, hsum, map_div₀, map_mul, hcd, htd] at hl
  have w618899 : S.w d (v132842 D a c t) = S.w d e * w982008 ^ 8 * (M * w982008) := by
    rw [hl, div_mul_cancel₀ _ (mul_ne_zero hM w070265)]
  have hep : S.w d e * w982008 ^ 7 * M ≤ f670928 D (S.w d) a := by
    have h' : S.w d e * w982008 ^ 7 * M = S.w d (v132842 D a c t) / w982008 ^ 2 := by
      rw [w618899]; field_simp
    rw [h']
    unfold f670928
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul'
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (v132842 D a q.1 q.2))
        (Finset.mem_univ (c, t))) le_rfl
  have hnb := w459395 S a heq w595136 hQ 1 2 (Or.inl ⟨rfl, rfl⟩) d
  have w759951 : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hQ; exact pow_ne_zero 4 w595136 hQ.symm
  have w308868 : S.w d (a 1 ^ 4 - a 2 ^ 4) ≠ 0 := by simpa using w759951
  have h4 : S.w579066 (4 : F) < 1 := by
    have h2 : S.w579066 (2 : F) < 1 := by have := S.small; exact_mod_cast this
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h2.le) h2
  have w362383 : S.w579066 (4 * a c ^ 8) < S.w579066 ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    rw [map_mul, map_pow, map_pow, hc0, hQ, ← pow_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ w595136)) h4
  have hdir := w603848 S w362383 d
  rw [map_mul, map_pow, map_pow, hcd] at hdir
  have hmax : max (S.w d (a 1 ^ 8 + a 2 ^ 8) / w982008 ^ 8) (S.w d 4 * (M / w982008) ^ 8) =
      S.w d (a 1 ^ 8 + a 2 ^ 8) / w982008 ^ 8 := by
    refine max_eq_left ?_
    rw [hnb, div_pow, ← mul_div_assoc, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' hdir.le le_rfl
  rw [hmax, hnb] at hpos
  have w759487 : (S.w d e * w982008 ^ 7 * M) ^ 4 * (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / w982008 ^ 8) ^ 2 /
      ((M / w982008) ^ 4 * (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / w982008 ^ 8)) =
      (S.w d e ^ 2 * (w982008 ^ 4) ^ 2 * w982008 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4)) ^ 2 := by
    field_simp
  have hle : (S.w d e ^ 2 * (w982008 ^ 4) ^ 2 * w982008 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4)) ^ 2 ≤ X ^ 2 := by
    rw [← w759487]
    refine le_trans ?_ hpos
    rw [div_eq_mul_inv, div_eq_mul_inv (f670928 D (S.w d) a ^ 4 * _)]
    exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' hep 4) le_rfl) le_rfl
  have hG := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hle
  have e1 : S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) =
      S.w d e ^ 2 * (w982008 ^ 4) ^ 2 * w982008 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    simp only [map_mul, map_pow, hPR.1, hPR.2]
  have e2 : S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) =
      S.w d e ^ 2 * (w982008 ^ 4) ^ 2 * w982008 ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    simp only [map_mul, map_pow, hPR.1, hPR.2]; ac_rfl
  exact ⟨e1 ▸ hG, e2 ▸ hG⟩

theorem w962252 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ¬ ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (hX : X = f670928 D S.w579066 a ^ 2) (hjm : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a)
    (w247376 : ∀ k, w743370 D S.w579066 S.δ0 (w021641 k a) ≤ S.w579066 2 * f670928 D S.w579066 a ^ 2)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (d : S.Dir)
    (s : Bool)
    (hr : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (2, s)))
    (hc : e721402 (S.w d) (v157470 a (algebraMap K F z) (2, s)) < 1)
    (w512847 : w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (w799734 : w359541 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hu : S.w d (algebraMap K F z) = 1 := w243473 _ hz'
  obtain ⟨hnA, hep⟩ := w895975 D (S.w d) a z hz (2, s)
  have hpos : p531163 D (S.w d) (v157470 a (algebraMap K F z) (2, s)) ≤ X ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) w512847
  unfold p531163 at hpos
  rw [hep] at hpos
  have w070265 : n746359 (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0))
      (Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0))).ne'
  cases s
  · have w055743 : v157470 a (algebraMap K F z) (2, false) 0 = a 0 := by simp [v157470, v992182, w002935]
    have hb1 : v157470 a (algebraMap K F z) (2, false) 1 = algebraMap     K F z * a 3 := by
      simp [v157470, v992182, w002935]
    have hbe : a 0 ^ 8 - (algebraMap K F z * a 3) ^ 8 = a 1 ^ 8 +         a 2 ^ 8 := by
      rw [mul_pow, hz']; linear_combination hs.eq
    have hem : e721402 (S.w d) (v157470 a (algebraMap K F z) (2, false)) =
        max (S.w d (a 0)) (S.w d (a 3)) / n746359 (S.w d) a := by
      unfold e721402; rw [w055743, hb1, map_mul, hu, one_mul, hnA]
    have hnb : o097893 (S.w d) (v157470 a (algebraMap K F z) (2, false)) =
        S.w d (a 1 ^ 8 + a 2 ^ 8) / n746359 (S.w d) a ^ 8 := by
      unfold o097893 v641011; rw [w055743, hb1, hbe, hnA]
    rw [hem, hnb] at hpos
    rw [hem] at hc
    exact w567261 S a hs.eq hs.ne X w286148 h1.2.2                        e he d 0 3 1 2
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) ((div_lt_one₀ (zero_lt_iff.mpr        w070265)).mp hc) hpos
  · have w055743 : v157470 a (algebraMap K F z) (2, true) 0 = a 2 := by simp [v157470, v992182, w002935, w023256]
    have hb1 : v157470 a (algebraMap K F z) (2, true) 1 = algebraMap     K F z * a 1 := by
      simp [v157470, v992182, w002935, w023256]
    have hbe : a 2 ^ 8 - (algebraMap K F z * a 1) ^ 8 = a 1 ^ 8          + a 2 ^ 8 := by
      rw [mul_pow, hz']; ring
    have hem : e721402 (S.w d) (v157470 a (algebraMap K F z) (2, true)) =
        max (S.w d (a 2)) (S.w d (a 1)) / n746359 (S.w d) a := by
      unfold e721402; rw [w055743, hb1, map_mul, hu, one_mul, hnA]
    have hnb : o097893 (S.w d) (v157470 a (algebraMap K F z) (2, true)) =
        S.w d (a 1 ^ 8 + a 2 ^ 8) / n746359 (S.w d) a ^ 8 := by
      unfold o097893 v641011; rw [w055743, hb1, hbe, hnA]
    rw [hem, hnb] at hpos
    rw [hem] at hc
    exact w567261 S a hs.eq hs.ne X w286148 h1.2.2                       e he d 2 1 0 3
      (Or.inr ⟨rfl, rfl, rfl, rfl⟩) ((div_lt_one₀ (zero_lt_iff.mpr       w070265)).mp hc) hpos

theorem w440629 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (h : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hm ▸ le_max_left _ _
  have hy : w y ≤ N := hm ▸ le_max_right _ _
  rcases max_choice (w x) (w y) with e | e <;> rw [hm] at e
  · refine ⟨e.symm, le_antisymm hy (not_lt.mp fun hlt => ?_)⟩
    have w376869 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow, ← e]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ w376869, map_pow, ← e] at h
    exact lt_irrefl _ h
  · refine ⟨le_antisymm hx (not_lt.mp fun hlt => ?_), e.symm⟩
    have w376869 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, ← e]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ w376869, map_pow, ← e] at h
    exact lt_irrefl _ h

theorem w418012 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hN : n746359 w c ≠ 0) (h : ¬ e721402 w c < 1) : max (w (c 0)) (w (c 1)) = n746359 w c := by
  have h0 : w (c 0) ≤ n746359 w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ 0)
  have h1 : w (c 1) ≤ n746359 w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ 1)
  refine le_antisymm (max_le h0 h1) (not_lt.mp fun hlt => h ?_)
  unfold e721402
  exact (div_lt_one₀ (zero_lt_iff.mpr hN)).mpr hlt

theorem w234070 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : w553964 (γ ^ n) = n * w553964 γ := by
  induction n with
  | zero => simp [w553964]; rfl
  | succ n ih =>
    rw [pow_succ, (w383830 (pow_ne_zero n h) h).2, ih]
    push_cast; ring

theorem w711120 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a b : Fin 4 → F) (δ : F → F) (X : Γ)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (w713276 : ∀ i, a i ≠ 0)
    (hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0) (h2 : (2 : F) ≠ 0)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (d : S.Dir)
    (w309609 : max (S.w d (a 0)) (S.w d (a 1)) = n746359 (S.w d) a)
    (w449804 : max (S.w d (a 2)) (S.w d (a 3)) = n746359 (S.w d) a)
    (hbe : S.w d (a 0 ^ 8 - a 1 ^ 8) < n746359 (S.w d) a ^ 8)
    (w512847 : w211410 D (S.w d) δ b ≤ X ^ 2) (w246726 : e721402 (S.w d) b = 1)
    (w822521 : o097893 (S.w d) b = S.w d (a 0 ^ 8 - a 1 ^ 8) / n746359 (S.w d) a ^ 8)
    (w995022 : o153732 D (S.w d) b =
      max (S.w d (v132842 D a 0 1)) (S.w d (v132842 D a 2 3)) / n746359 (S.w d) a ^ 2)
    (w128856 : f670928 D (S.w d) b = f670928 D (S.w d) a)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have w595136 : n746359 S.w579066 a ≠ 0 := by
    have : S.w579066 (a 0) ≤ n746359 S.w579066 a :=
      Finset.le_sup (f := fun k => S.w579066 (a k)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using w713276 0)) this)
  have w729057 : S.w d (a 2 ^ 8 - a 3 ^ 8) < n746359 (S.w d) a ^ 8 := by
    rw [show a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 by linear_combination -heq]
    exact hbe
  obtain ⟨w565384, w570230⟩ := w440629 (S.w d) _ _ _ w309609 hbe
  obtain ⟨w693508, w215066⟩ := w440629 (S.w d) _ _ _ w449804 w729057
  have w264725 : ∀ i, S.w d (a i) = n746359 (S.w d) a := fun i => by fin_cases i <;> assumption
  have hN : n746359 (S.w d) a ≠ 0 := by rw [← w565384]; simpa using w713276 0
  have w291740 : 0 < n746359 (S.w d) a := zero_lt_iff.mpr hN
  have w216540 : w553964 (1 : Γ) = 0 := by simp [w553964]; rfl
  obtain ⟨⟨i0, w271445, -, w802658, -⟩, -, -⟩ := w198284 S.w579066 a w286148
  have w107672 : w553964 (n746359 (S.w d) a) = w553964 (n746359 S.w579066 a) := by rw [← w264725 i0, ← w802658, S.size]
  have hp0 : S.w d (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by simpa using hP0
  have w438432 : w553964 (S.w d (a 0 ^ 4 - a 1 ^ 4)) = 4 * w553964 (n746359 (S.w d) a) := by
    rw [S.size, h1.1, w234070 w595136, w107672]; norm_num
  have w739633 : S.w d 2 ≠ 0 := by simpa using h2
  have w079205 : w553964 (S.w d 2) < 0 := by
    have hs : S.w579066 2 < S.w579066 1 := by
      have := S.small
      rw [map_one]
      exact_mod_cast this
    have := w948819 S h2 one_ne_zero hs
    rw [S.size]
    rwa [map_one, w216540] at this
  have w536068 : S.w d (2 * a 1 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    have hne2 : S.w d (2 * a 1 ^ 4) ≠ 0 := by
      rw [map_mul, map_pow]; exact mul_ne_zero w739633 (pow_ne_zero 4 (by simpa using w713276 1))
    apply w347976 hne2 hp0
    rw [map_mul, map_pow, w264725 1, (w383830 w739633 (pow_ne_zero 4 hN)).2,
      w234070 hN, w438432]
    push_cast
    linarith
  have w155652 : S.w d (a 0 ^ 8 - a 1 ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
    rw [show a 0 ^ 8 - a 1 ^ 8 = (a 0 ^ 4 - a 1 ^ 4) * ((a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4) by ring,
      map_mul, Valuation.map_add_eq_of_lt_left _ w536068, sq]
  have w237598 : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 := by
    have : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 < (n746359 (S.w d) a ^ 4) ^ 2 := by
      rw [← w155652, ← pow_mul]; exact hbe
    exact lt_of_pow_lt_pow_left₀ 2 zero_le this
  have hL : ∀ i j, S.w d (v132842 D a i j / (a i * a j)) = S.w d (v132842 D a i j) / n746359 (S.w d) a ^ 2 :=
    fun i j => by rw [map_div₀, map_mul, w264725, w264725, sq]
  have hN2 : 0 < n746359 (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hN)
  have w742740 : ∀ i j, S.w d (v132842 D a i j / (a i * a j)) ≤ f670928 D (S.w d) a := fun i j => by
    rw [hL]
    exact (div_le_div_iff_of_pos_right hN2).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (v132842 D a q.1 q.2))
        (Finset.mem_univ (i, j)))
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, w794563, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    w198284 S.w579066 a w286148
  have w307565 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have w078273 : k ≠ l := by rcases w794563 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have w964551 : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have w794754 := w964168 S a e he i j w307565 hi hj d
  have lR := w964168 S a e he k l w078273 hk hl d
  have w082622 := w964168 S a e he m n w964551 hm hn d
  rw [map_mul, w344715 S a heq w595136 h1.1 i j hij d] at w794754
  rw [map_mul, w977982 S a heq w595136 h1.2.1 k l w794563 d] at lR
  rw [map_mul, w459395 S a heq w595136 h1.2.2 m n hmn d] at w082622
  have w807921 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ n746359 (S.w d) a ^ 4 :=
    Valuation.map_sub_le _ (by rw [map_pow, w264725]) (by rw [map_pow, w264725])
  have hq4 : S.w d (a 1 ^ 4 - a 2 ^ 4) ≤ n746359 (S.w d) a ^ 4 :=
    Valuation.map_sub_le _ (by rw [map_pow, w264725]) (by rw [map_pow, w264725])
  have w734877 : (n746359 (S.w d) a ^ 4) ^ 2 = n746359 (S.w d) a ^ 8 := by rw [← pow_mul]
  have w530810 : S.w d e * n746359 (S.w d) a ^ 8 ≤ f670928 D (S.w d) a := by
    by_cases hr : S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4
    · have hq : S.w d (a 1 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 :=
        le_antisymm hq4 (not_lt.mp fun hq => hoff ⟨w237598, hr, hq⟩)
      rw [hq, w734877] at w082622
      rw [w082622]; exact w742740 m n
    · have hr' : S.w d (a 0 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 := le_antisymm w807921 (not_lt.mp hr)
      rw [hr', w734877] at lR
      rw [lR]; exact w742740 k l
  unfold w211410 at w512847
  have hA := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) w512847
  have hB := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) w512847
  rw [w995022, w128856] at hA
  unfold p531163 at hB
  rw [w128856, w246726, w822521, w155652] at hB
  simp only [one_pow, one_mul, mul_one] at hB
  have w393059 : n746359 (S.w d) a ^ 8 ≠ 0 := pow_ne_zero 8 hN
  have w948946 : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 (S.w d) a ^ 8 ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hp0) w393059
  have w615267 : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 (S.w d) a ^ 8 * n746359 (S.w d) a ^ 8 =
      S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := div_mul_cancel₀ _ w393059
  have h4 : S.w d 4 < S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 (S.w d) a ^ 8 := by
    have w033666 : (4 : F) = 2 * 2 := by norm_num
    rw [w033666, map_mul]
    apply w347976 (mul_ne_zero w739633 w739633) w948946
    have hx := (w383830 w948946 w393059).2
    rw [w615267, w234070 hp0, w234070 hN, w438432] at hx
    rw [(w383830 w739633 w739633).2]
    push_cast at hx
    linarith
  rw [max_eq_left (le_of_lt h4), sq (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 (S.w d) a ^ 8),
    ← mul_assoc, mul_div_cancel_right₀ _ w948946] at hB
  have w831488 : S.w d (v132842 D a i j / (a i * a j)) ≤
      max (S.w d (v132842 D a 0 1)) (S.w d (v132842 D a 2 3)) / n746359 (S.w d) a ^ 2 := by
    rw [hL]
    refine (div_le_div_iff_of_pos_right hN2).mpr ?_
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_left _ _
    · exact le_max_right _ _
  have w724209 : S.w d (v132842 D a i j / (a i * a j)) ≤
      S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 (S.w d) a ^ 8 * f670928 D (S.w d) a := by
    rw [← w794754]
    calc S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2
        = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 (S.w d) a ^ 8 * (S.w d e * n746359 (S.w d) a ^ 8) := by
          rw [mul_left_comm, w615267]
      _ ≤ _ := mul_le_mul' le_rfl w530810
  refine w371190 S a heq w595136 X h1 e he d i j k l m n hij w794563 hmn hi hj hk hl hm hn
    ?_ ?_
  · calc S.w d (v132842 D a i j / (a i * a j)) ^ 2 * S.w d (v132842 D a k l / (a k * a l)) *
          S.w d (v132842 D a m n / (a m * a n))
        ≤ (max (S.w d (v132842 D a 0 1)) (S.w d (v132842 D a 2 3)) / n746359 (S.w d) a ^ 2) ^ 2 *
          f670928 D (S.w d) a * f670928 D (S.w d) a :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left' w831488 2) (w742740 k l)) (w742740 m n)
      _ = _ := by rw [mul_pow, sq (f670928 D (S.w d) a), mul_assoc]
      _ ≤ X ^ 2 := hA
  · calc S.w d (v132842 D a i j / (a i * a j)) * S.w d (v132842 D a k l / (a k * a l)) ^ 2 *
          S.w d (v132842 D a m n / (a m * a n))
        ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 (S.w d) a ^ 8 * f670928 D (S.w d) a *
          f670928 D (S.w d) a ^ 2 * f670928 D (S.w d) a :=
          mul_le_mul' (mul_le_mul' w724209 (pow_le_pow_left' (w742740 k l) 2)) (w742740 m n)
      _ = f670928 D (S.w d) a ^ 4 * (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / n746359 (S.w d) a ^ 8) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ X ^ 2 := hB


theorem w602190 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ¬ ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (hX : X = f670928 D S.w579066 a ^ 2) (hjm : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a)
    (w247376 : ∀ k, w743370 D S.w579066 S.δ0 (w021641 k a) ≤ S.w579066 2 * f670928 D S.w579066 a ^ 2)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (d : S.Dir)
    (s : Bool)
    (hr : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (0, s)))
    (hc : ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) (0, s)) < 1)
    (w512847 : w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (w799734 : w359541 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hb : v157470 a (algebraMap K F z) (0, s) = v992182 s a := by simp [v157470, w002935]
  rw [hb] at hr hc w512847
  have h2 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h =>
    hs.off.1 (by linear_combination (a 0 ^ 4 + a 1 ^ 4) * h)
  have w984532 : n746359 (S.w d) a ≠ 0 := by
    have : S.w d (a 0) ≤ n746359 (S.w d) a :=
      Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) this)
  have w532917 : v157470 a (algebraMap K F z) (0, true) = w023256 a := by simp [v157470, w002935, v992182]
  obtain ⟨w510697, w813682⟩ := w895975 D (S.w d) a z hz (0, true)
  rw [w532917] at w510697 w813682
  have w824370 : w023256 (w023256 a) = a := by funext i; fin_cases i <;> rfl
  have hd : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -hs.eq
  unfold w022940 at hr
  rw [if_neg hc] at hr
  obtain ⟨w284325, hnb, -, -⟩ := hr
  have w393059 : 0 < n746359 (S.w d) a ^ 8 := zero_lt_iff.mpr (pow_ne_zero 8 w984532)
  cases s
  · simp only [v992182, Bool.false_eq_true, if_false] at w284325 hnb hc w512847
    have w309609 := w418012 (S.w d) a w984532 hc
    have w449804 := w418012 (S.w d) (w023256 a) (w510697 ▸ w984532)
      (by rw [w284325]; exact lt_irrefl 1)
    rw [w510697] at w449804
    refine w711120 S a a (S.δ d) X hs.eq hs.ne hP0 h2 w286148 h1 e he d w309609
      w449804 ?_ w512847 ?_ rfl rfl rfl hoff
    · unfold o097893 v641011 at hnb
      exact (div_lt_one₀ w393059).mp hnb
    · unfold e721402
      rw [w309609, div_self w984532]
  · simp only [v992182, if_true] at w284325 hnb hc w512847
    rw [w824370] at w284325
    have w309609 := w418012 (S.w d) a w984532 (by rw [w284325]; exact lt_irrefl 1)
    have w449804 := w418012 (S.w d) (w023256 a) (w510697 ▸ w984532) hc
    rw [w510697] at w449804
    refine w711120 S a (w023256 a) (S.δ d) X hs.eq hs.ne hP0 h2 w286148 h1 e he d
      w309609 w449804 ?_ w512847 ?_ ?_ ?_ w813682 hoff
    · unfold o097893 v641011 at hnb
      rw [w510697] at hnb
      rw [← hd]
      exact (div_lt_one₀ w393059).mp hnb
    · unfold e721402
      rw [w510697]
      exact (congrArg (· / n746359 (S.w d) a) w449804).trans (div_self w984532)
    · unfold o097893 v641011
      rw [w510697, ← hd]
      rfl
    · unfold o153732
      rw [w510697, max_comm]
      rfl

theorem w211719 {F : Type} [Field F] (w : Valuation F Γ) (N : Γ) (x y : F)
    (hx : w x ≤ N) (hy : w y ≤ N) (hm : N ≤ max (w x) (w y)) (w376869 : w (x ^ 8 - y ^ 8) < N ^ 8) :
    w x = N ∧ w y = N := by
  have key : ∀ u v : F, w u ≤ N → w v = N → w (u ^ 8 - v ^ 8) < N ^ 8 → w u = N := by
    intro u v hu w573381 h
    by_contra w713276
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, w573381]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hu w713276) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, w573381] at h
    exact lt_irrefl _ h
  rcases le_max_iff.mp hm with h | h
  · have ex : w x = N := le_antisymm hx h
    exact ⟨ex, key y x hy ex (by rw [Valuation.map_sub_swap]; exact w376869)⟩
  · have w445233 : w y = N := le_antisymm hy h
    exact ⟨key x y hx w445233 w376869, w445233⟩

theorem w833635 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hb : b 0 ≠ 0)
    (heq : b 0 ^ 8 - b 1 ^ 8 = b 2 ^ 8 - b 3 ^ 8) (hr : w022940 D w δ b) (hc : ¬ e721402 w b < 1) :
    (∀ i, w (b i) = n746359 w b) ∧ w (b 0 ^ 8 - b 1 ^ 8) < n746359 w b ^ 8 := by
  have hle : ∀ i, w (b i) ≤ n746359 w b := fun i =>
    Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ i)
  have hN : n746359 w b ≠ 0 := by
    intro h
    have := hle 0
    rw [h, le_zero_iff] at this
    exact hb (by simpa using this)
  have hpos : 0 < n746359 w b := zero_lt_iff.mpr hN
  have hac : n746359 w (w023256 b) = n746359 w b :=
    w268813 _ _ ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
      fun i => by fin_cases i <;> rfl
  unfold w022940 at hr
  simp only [hc, ↓reduceIte] at hr
  obtain ⟨h2, h3, -, -⟩ := hr
  unfold e721402 at hc h2
  unfold o097893 v641011 at h3
  rw [div_lt_one₀ hpos, not_lt] at hc
  rw [hac, div_eq_one_iff_eq hN] at h2
  rw [div_lt_one₀ (pow_pos hpos 8)] at h3
  obtain ⟨e0, e1⟩ := w211719 w _ _ _ (hle 0) (hle 1) hc h3
  obtain ⟨e2, w694113⟩ := w211719 w _ _ _ (hle 2) (hle 3) h2.ge
    (by rw [← heq]; exact h3)
  refine ⟨fun i => ?_, h3⟩
  fin_cases i
  exacts [e0, e1, e2, w694113]

theorem w547221 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ)
    (ht : ∀ i, w (b i) = n746359 w b) (hN : n746359 w b ≠ 0) (h4 : w 4 < o097893 w b)
    (w512847 : w211410 D w δ b ≤ X ^ 2) :
    f670928 D w b ^ 4 * o097893 w b ≤ X ^ 2 ∧ o153732 D w b * f670928 D w b ≤ X := by
  have hem : e721402 w b = 1 := by
    unfold e721402
    rw [ht 0, ht 1, max_self, div_self hN]
  have hnb : o097893 w b ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h4)
  have hp : p531163 D w b = f670928 D w b ^ 4 * o097893 w b := by
    unfold p531163
    rw [hem, one_pow, one_pow, one_mul, mul_one, max_eq_left h4.le, pow_two, ← mul_assoc,
      mul_div_assoc, div_self hnb, mul_one]
  have hz := w512847
  unfold w211410 at hz
  refine ⟨?_, ?_⟩
  · rw [← hp]
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
  · have := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp this

theorem w029578 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (d : S.Dir)
    (htop : ∀ i, S.w d (a i) = n746359 (S.w d) a) (w713276 : ∀ i, a i ≠ 0) :
    ∀ i, S.w579066 (a i) = n746359 S.w579066 a := by
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.w579066 (a k))
  intro i
  unfold n746359
  rw [hm]
  exact w494901 (by simpa using w713276 i) (by simpa using w713276 m)
    (by rw [← S.size d, ← S.size d, htop, htop]) (by rw [S.w342915, S.w342915])

theorem w394786 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (hN : n746359 S.w579066 a ≠ 0)
    (hR : S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
  refine w060269 S a _ _ ((a 0 ^ 4 - a 2 ^ 4) * a 2 ^ 4) hN
    (by rw [map_pow, hR, ← pow_mul]) ?_ (by ring) d
  have h2 : S.w579066 (a 2) ≤ n746359 S.w579066 a := Finset.le_sup (f := fun k => S.w579066 (a k)) (Finset.mem_univ 2)
  rw [map_mul, hR, map_pow, show 8 = 4 + 4 from rfl, pow_add]
  exact mul_le_mul_right (pow_le_pow_left' h2 4) _

theorem w340229 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (hs : w897359 D a) (X : Γ)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (d : S.Dir) (htop : ∀ i, S.w d (a i) = n746359 (S.w d) a) (w829029 : ∀ i, S.w579066 (a i) = n746359 S.w579066 a)
    (w387345 : S.w d (a 0 ^ 8 - a 2 ^ 8) < n746359 (S.w d) a ^ 8)
    (hB : f670928 D (S.w d) a ^ 4 * (S.w d (a 0 ^ 8 - a 2 ^ 8) / n746359 (S.w d) a ^ 8) ≤ X ^ 2)
    (hC : S.w d (v132842 D a 0 2) / n746359 (S.w d) a ^ 2 * f670928 D (S.w d) a ≤ X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
        S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have w595136 : n746359 S.w579066 a ≠ 0 := by rw [← w829029 0]; simpa using hs.ne 0
  have hN : n746359 (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hs.ne 0
  have hM : n746359 (S.w d) a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have w931902 : 0 < n746359 (S.w d) a ^ 4 := zero_lt_iff.mpr hM
  have w376869 : n746359 (S.w d) a ^ 8 = n746359 (S.w d) a ^ 4 * n746359 (S.w d) a ^ 4 := by rw [← pow_add]
  have w181890 : S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    rw [← map_pow]; exact w394786 S a w595136 h1.2.1 d
  have hr : S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 := by
    have := w387345
    rw [w181890, w376869, ← pow_two] at this
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp this
  have w051277 : ∀ i j, S.w d (a i ^ 4 - a j ^ 4) ≤ n746359 (S.w d) a ^ 4 := fun i j => by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_pow, htop]
  have hPQ : S.w d (a 0 ^ 4 - a 1 ^ 4) = n746359 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 := by
    have w188036 : a 0 ^ 4 - a 1 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 1 ^ 4 - a 2 ^ 4) := by ring
    have w137746 : a 1 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) := by ring
    by_cases hp : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4
    · have hq : ¬ S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 := fun hq => hoff ⟨hp, hr, hq⟩
      have eq' : S.w d (a 1 ^ 4 - a 2 ^ 4) = n746359 (S.w d) a ^ 4 :=
        le_antisymm (w051277 1 2) (not_lt.mp hq)
      refine ⟨?_, eq'⟩
      rw [w188036, Valuation.map_sub_eq_of_lt_right _ (by rw [eq']; exact hr), eq']
    · have eq' : S.w d (a 0 ^ 4 - a 1 ^ 4) = n746359 (S.w d) a ^ 4 :=
        le_antisymm (w051277 0 1) (not_lt.mp hp)
      refine ⟨eq', ?_⟩
      rw [w137746, Valuation.map_sub_eq_of_lt_right _ (by rw [eq']; exact hr), eq']
  have hq : ∀ i j, S.w d (v132842 D a i j / (a i * a j)) = S.w d (v132842 D a i j) / n746359 (S.w d) a ^ 2 :=
    fun i j => by rw [map_div₀, map_mul, htop, htop, pow_two]
  have hep : ∀ i j, S.w d (v132842 D a i j) / n746359 (S.w d) a ^ 2 ≤ f670928 D (S.w d) a := fun i j => by
    unfold f670928
    exact div_le_div_of_nonneg_right (Finset.le_sup
      (f := fun q : Fin 4 × Fin 4 => S.w d (v132842 D a q.1 q.2)) (Finset.mem_univ (i, j))) zero_le
  have hA : S.w d e * (n746359 (S.w d) a ^ 4 * n746359 (S.w d) a ^ 4) ≤ f670928 D (S.w d) a := by
    have l := w964168 S a e he 0 1 (by decide) (w829029 0) (w829029 1) d
    have u := w344715 S a hs.eq w595136 h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d
    rw [map_mul, u, hPQ.1, hq, pow_two] at l
    rw [l]; exact hep 0 1
  have w491196 : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 * f670928 D (S.w d) a ≤ X := by
    have l := w964168 S a e he 0 2 (by decide) (w829029 0) (w829029 2) d
    have u := w977982 S a hs.eq w595136 h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d
    rw [map_mul, u, hq] at l
    rw [l]; exact hC
  have w808111 : f670928 D (S.w d) a ^ 4 * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 ≤
      X ^ 2 * (n746359 (S.w d) a ^ 4 * n746359 (S.w d) a ^ 4) := by
    rw [w181890, w376869] at hB
    have := mul_le_mul_left hB (n746359 (S.w d) a ^ 4 * n746359 (S.w d) a ^ 4)
    rwa [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hM hM)] at this
  simp only [map_mul, map_pow, hPQ.1, hPQ.2]
  generalize S.w d e = E at hA w491196 w808111 ⊢
  generalize S.w d (a 0 ^ 4 - a 2 ^ 4) = r at w491196 w808111 ⊢
  generalize f670928 D (S.w d) a = p at hA w491196 w808111
  generalize n746359 (S.w d) a ^ 4 = M at hA w808111 w931902 hM ⊢
  constructor
  · have key : (E ^ 2 * M ^ 2 * r * M) ^ 2 * (M * M) = (E * (M * M)) ^ 4 * r ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have h2 : (E ^ 2 * M ^ 2 * r * M) ^ 2 * (M * M) ≤ X ^ 2 * (M * M) := by
      rw [key]
      exact le_trans (mul_le_mul_left (pow_le_pow_left' hA 4) _) w808111
    have h3 := (le_div_iff₀ (mul_pos w931902 w931902)).mpr h2
    rw [mul_div_cancel_right₀ _ (mul_ne_zero hM hM)] at h3
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h3
  · calc E ^ 2 * M * r ^ 2 * M = (E * (M * M)) * (E * r ^ 2) := by
          simp only [pow_two]; ac_rfl
      _ ≤ p * (E * r ^ 2) := mul_le_mul_left hA _
      _ = E * r ^ 2 * p := mul_comm _ _
      _ ≤ X := w491196

theorem w270034 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ¬ ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (hX : X = f670928 D S.w579066 a ^ 2) (hjm : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a)
    (w247376 : ∀ k, w743370 D S.w579066 S.δ0 (w021641 k a) ≤ S.w579066 2 * f670928 D S.w579066 a ^ 2)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (d : S.Dir)
    (s : Bool)
    (hr : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (1, s)))
    (hc : ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) (1, s)) < 1)
    (w512847 : w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (w799734 : w359541 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨hN, hE⟩ := w895975 D (S.w d) a z hz (1, s)
  generalize hb : v157470 a (algebraMap K F z) (1, s) = b at hr hc w512847 w799734 hN hE
  have hbv : (b 0 = a 0 ∧ b 1 = a 2 ∧ b 2 = a 1 ∧ b 3 = a 3) ∨
      (b 0 = a 1 ∧ b 1 = a 3 ∧ b 2 = a 0 ∧ b 3 = a 2) := by
    rw [← hb]; cases s <;> simp [v157470, v992182, w002935, w023256]
  have w036682 : b 0 ^ 8 - b 1 ^ 8 = a 0 ^ 8 - a 2 ^ 8 := by
    rcases hbv with ⟨h0, w860464, -, -⟩ | ⟨h0, w860464, -, -⟩ <;> rw [h0, w860464]
    linear_combination (-1 : F) * hs.eq
  have heq : b 0 ^ 8 - b 1 ^ 8 = b 2 ^ 8 - b 3 ^ 8 := by
    rcases hbv with ⟨h0, w860464, h2, h3⟩ | ⟨h0, w860464, h2, h3⟩ <;> rw [h0, w860464, h2, h3]
    · linear_combination hs.eq
    · linear_combination (-1 : F) * hs.eq
  have w055743 : b 0 ≠ 0 := by
    rcases hbv with ⟨h0, -⟩ | ⟨h0, -⟩ <;> rw [h0] <;> exact hs.ne _
  obtain ⟨w264725, w387345⟩ := w833635 D (S.w d) (S.δ d) b w055743 heq hr hc
  have htop : ∀ i, S.w d (a i) = n746359 (S.w d) a := by
    have e0 := w264725 0
    have e1 := w264725 1
    have e2 := w264725 2
    have w694113 := w264725 3
    rw [hN] at e0 e1 e2 w694113
    rcases hbv with ⟨h0, w860464, h2, h3⟩ | ⟨h0, w860464, h2, h3⟩ <;> rw [h0] at e0 <;> rw [w860464] at e1 <;>
      rw [h2] at e2 <;> rw [h3] at w694113 <;> intro i <;> fin_cases i
    exacts [e0, e2, e1, w694113, e2, e0, w694113, e1]
  have w829029 := w029578 S a d htop hs.ne
  have w595136 : n746359 S.w579066 a ≠ 0 := by rw [← w829029 0]; simpa using hs.ne 0
  have w070265 : n746359 (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hs.ne 0
  have h4 : S.w d 4 < o097893 (S.w d) b := by
    unfold o097893 v641011
    rw [w036682, hN, lt_div_iff₀ (pow_pos (zero_lt_iff.mpr w070265) 8)]
    have h2 : S.w579066 2 < 1 := by
      have := S.small
      exact_mod_cast this
    have w560937 : S.w579066 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      calc S.w579066 2 * S.w579066 2 ≤ S.w579066 2 * 1 := mul_le_mul_right h2.le _
        _ = S.w579066 2 := mul_one _
        _ < 1 := h2
    have c : S.w579066 (4 * a 0 ^ 8) < S.w579066 ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
      rw [map_mul, map_pow, map_pow, h1.2.1, w829029 0, ← pow_mul]
      exact mul_lt_of_lt_one_left (pow_pos (zero_lt_iff.mpr w595136) 8) w560937
    have := w603848 S c d
    rw [map_mul, map_pow, htop 0, ← w394786 S a w595136 h1.2.1 d] at this
    exact this
  obtain ⟨w081952, hZ2⟩ := w547221 D (S.w d) (S.δ d) b X w264725
    (by rw [hN]; exact w070265) h4 w512847
  rw [hN] at w387345
  rw [w036682] at w387345
  refine w340229 S a hs X h1 e he d htop w829029 w387345 ?_ ?_ hoff
  · unfold o097893 v641011 at w081952
    rwa [hE, w036682, hN] at w081952
  · unfold o153732 at hZ2
    rw [hE, hN] at hZ2
    refine le_trans (mul_le_mul_left (div_le_div_of_nonneg_right ?_ zero_le) _) hZ2
    rcases hbv with ⟨h0, w860464, h2, h3⟩ | ⟨h0, w860464, h2, h3⟩
    · have ep' : v132842 D b 0 1 = v132842 D a 0 2 := by simp only [v132842, h0, w860464]
      rw [ep']; exact le_max_left _ _
    · have ep' : v132842 D b 2 3 = v132842 D a 0 2 := by simp only [v132842, h2, h3]
      rw [ep']; exact le_max_right _ _

theorem w892800 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hs : w (x ^ 8 + y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · exfalso
    have hy : w y = N := by rw [← hm, max_eq_right h.le]
    have w376869 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [add_comm, Valuation.map_add_eq_of_lt_left _ w376869, map_pow, hy] at hs
    exact lt_irrefl _ hs
  · have hx : w x = N := by rw [← hm, h, max_self]
    refine ⟨hx, ?_⟩
    rw [← h]
    exact hx
  · exfalso
    have hx : w x = N := by rw [← hm, max_eq_left h.le]
    have w376869 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_add_eq_of_lt_left _ w376869, map_pow, hx] at hs
    exact lt_irrefl _ hs

theorem w882729 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (N : Γ) (hN : n746359 w b = N) (w595136 : N ≠ 0) (h : ¬ e721402 w b < 1) :
    max (w (b 0)) (w (b 1)) = N := by
  have h0 : w (b 0) ≤ n746359 w b := Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ 0)
  have h1 : w (b 1) ≤ n746359 w b := Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ 1)
  rw [hN] at h0 h1
  refine le_antisymm (max_le h0 h1) (not_lt.mp fun hlt => h ?_)
  rw [e721402, hN]
  exact (div_lt_one₀ (zero_lt_iff.mpr w595136)).mpr hlt

theorem w493050 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) : n746359 w a ≠ 0 := by
  intro h0
  have h : w (a 0) ≤ n746359 w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0)
  rw [h0] at h
  exact ha ((Valuation.zero_iff _).mp (le_antisymm h zero_le))

theorem w638332 (A M r f670928 X p q : Γ) (hM : M ≠ 0) (hp : p ≤ M) (hq : q ≤ M)
    (h1 : A * M ^ 2 ≤ f670928) (h2 : f670928 ^ 4 * (r ^ 2 / M ^ 2) ≤ X ^ 2) :
    A ^ 2 * p ^ 2 * q * r ≤ X ∧ A ^ 2 * p * q ^ 2 * r ≤ X := by
  have e : (A * M ^ 2) ^ 4 * (r ^ 2 / M ^ 2) = (A ^ 2 * M ^ 2 * M * r) ^ 2 := by
    rw [← mul_div_assoc, div_eq_iff (pow_ne_zero 2 hM)]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have k : A ^ 2 * M ^ 2 * M * r ≤ X := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp ?_
    rw [← e]
    exact le_trans (mul_le_mul_left (pow_le_pow_left' h1 4) _) h2
  refine ⟨le_trans ?_ k, le_trans ?_ k⟩
  · exact mul_le_mul_left (mul_le_mul' (mul_le_mul_right (pow_le_pow_left' hp 2) _) hq) r
  · calc A ^ 2 * p * q ^ 2 * r ≤ A ^ 2 * M * M ^ 2 * r :=
        mul_le_mul_left (mul_le_mul' (mul_le_mul_right hp _) (pow_le_pow_left' hq 2)) r
      _ = A ^ 2 * M ^ 2 * M * r := by rw [mul_right_comm (A ^ 2) M]

theorem w337602 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ¬ ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (hX : X = f670928 D S.w579066 a ^ 2) (hjm : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a)
    (w247376 : ∀ k, w743370 D S.w579066 S.δ0 (w021641 k a) ≤ S.w579066 2 * f670928 D S.w579066 a ^ 2)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (d : S.Dir)
    (s : Bool)
    (hr : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (2, s)))
    (hc : ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) (2, s)) < 1)
    (w512847 : w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (w799734 : w359541 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hu : S.w d (algebraMap K F z) = 1 := w243473 (S.w d) hz'
  have heq := hs.eq
  have w595136 : n746359 S.w579066 a ≠ 0 := w493050 S.w579066 a (hs.ne 0)
  obtain ⟨w291209, w131366⟩ := w895975 D (S.w d) a z hz (2, s)
  have w374197 : n746359 (S.w d) (w023256 (v157470 a (algebraMap K F z) (2, s))) = n746359 (S.w d) a := by
    cases s
    · exact (w895975 D (S.w d) a z hz (2, true)).1
    · have e : w023256 (v157470 a (algebraMap K F z) (2, true)) = v157470 a (algebraMap K F z) (2, false) := by
        funext i
        fin_cases i <;> simp [v157470, v992182, w002935, w023256]
      rw [e]
      exact (w895975 D (S.w d) a z hz (2, false)).1
  obtain ⟨N, w902749⟩ : ∃ N, n746359 (S.w d) a = N := ⟨_, rfl⟩
  rw [w902749] at w291209 w374197 hoff
  have w070265 : N ≠ 0 := w902749 ▸ w493050 (S.w d) a (hs.ne 0)
  have hr' : e721402 (S.w d) (w023256 (v157470 a (algebraMap K F z) (2, s))) = 1 ∧
      o097893 (S.w d) (v157470 a (algebraMap K F z) (2, s)) < 1 := by
    have h := hr
    unfold w022940 at h
    rw [if_neg hc] at h
    exact ⟨h.1, h.2.1⟩
  have hm1 := w882729 (S.w d) _ N w291209 w070265 hc
  have hem : e721402 (S.w d) (v157470 a (algebraMap K F z) (2, s)) = 1 := by
    rw [e721402, w291209, hm1, div_self w070265]
  have w304552 : max (S.w d (w023256 (v157470 a (algebraMap K F z) (2, s)) 0))
      (S.w d (w023256 (v157470 a (algebraMap K F z) (2, s)) 1)) = N := by
    have h := hr'.1
    rw [e721402, w374197, div_eq_one_iff_eq w070265] at h
    exact h
  have w003287 : max (S.w d (a 0)) (S.w d (a 3)) = N ∧ max (S.w d (a 1)) (S.w d (a 2)) = N ∧
      v641011 (v157470 a (algebraMap K F z) (2, s)) = a 1 ^ 8 + a 2 ^ 8 := by
    cases s
    · have e0 : v157470 a (algebraMap K F z) (2, false) 0 = a 0 := by simp [v157470, v992182, w002935]
      have e1 : v157470 a (algebraMap K F z) (2, false) 1 = algebraMap K F z * a 3 := by
        simp [v157470, v992182, w002935]
      have e2 : w023256 (v157470 a (algebraMap K F z) (2, false)) 0 = a 2 := by
        simp [v157470, v992182, w002935, w023256]
      have w694113 : w023256 (v157470 a (algebraMap K F z) (2, false)) 1 = algebraMap K F z * a 1 := by
        simp [v157470, v992182, w002935, w023256]
      rw [e0, e1, map_mul, hu, one_mul] at hm1
      rw [e2, w694113, map_mul, hu, one_mul] at w304552
      refine ⟨hm1, by rw [max_comm]; exact w304552, ?_⟩
      rw [v641011, e0, e1]
      linear_combination heq - a 3 ^ 8 * hz'
    · have e0 : v157470 a (algebraMap K F z) (2, true) 0 = a 2 := by simp [v157470, v992182, w002935, w023256]
      have e1 : v157470 a (algebraMap K F z) (2, true) 1 = algebraMap K F z * a 1 := by
        simp [v157470, v992182, w002935, w023256]
      have e2 : w023256 (v157470 a (algebraMap K F z) (2, true)) 0 = a 0 := by
        simp [v157470, v992182, w002935, w023256]
      have w694113 : w023256 (v157470 a (algebraMap K F z) (2, true)) 1 = algebraMap K F z * a 3 := by
        simp [v157470, v992182, w002935, w023256]
      rw [e0, e1, map_mul, hu, one_mul] at hm1
      rw [e2, w694113, map_mul, hu, one_mul] at w304552
      refine ⟨w304552, by rw [max_comm]; exact hm1, ?_⟩
      rw [v641011, e0, e1]
      linear_combination (-a 1 ^ 8) * hz'
  obtain ⟨hA, hB, hbe⟩ := w003287
  have w308868 : S.w d (a 1 ^ 8 + a 2 ^ 8) = S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 :=
    w459395 S a heq w595136 h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d
  have w511058 : o097893 (S.w d) (v157470 a (algebraMap K F z) (2, s)) =
      S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 := by
    rw [o097893, w291209, hbe, w308868]
  have hnb : S.w d (a 1 ^ 8 + a 2 ^ 8) < N ^ 8 := by
    have h := hr'.2
    rw [w511058, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ w070265)), ← w308868] at h
    exact h
  obtain ⟨w477685, w682118⟩ := w892800 (S.w d) (a 1) (a 2) N hB hnb
  obtain ⟨h0d, w658379⟩ :=
    w892800 (S.w d) (a 0) (a 3) N hA (by rw [heq]; exact hnb)
  have w264725 : ∀ i, S.w d (a i) = N := by
    intro i
    fin_cases i
    exacts [h0d, w477685, w682118, w658379]
  have h4 : ∀ i, S.w d (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, w264725 i]
  have hRs : S.w d (a 1 ^ 4 - a 2 ^ 4) < N ^ 4 := by
    have h := hnb
    rw [w308868, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at h
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  have w704251 : S.w d (a 0 ^ 4 - a 1 ^ 4) ≤ N ^ 4 :=
    (Valuation.map_sub _ _ _).trans (max_le (h4 0).le (h4 1).le)
  have w551013 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ N ^ 4 :=
    (Valuation.map_sub _ _ _).trans (max_le (h4 0).le (h4 2).le)
  have w513159 : S.w d (a 0 ^ 4 - a 1 ^ 4) = N ^ 4 := by
    by_contra w713276
    have hPl : S.w d (a 0 ^ 4 - a 1 ^ 4) < N ^ 4 := lt_of_le_of_ne w704251 w713276
    have w528665 : S.w d (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 :=
      le_antisymm w551013 (not_lt.mp fun w428503 => hoff ⟨hPl, w428503, hRs⟩)
    have e : a 0 ^ 4 - a 1 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) + -(a 1 ^ 4 - a 2 ^ 4) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, w528665]; exact hRs), w528665]
      at w713276
    exact w713276 rfl
  obtain ⟨⟨i, j, hij, w802658, hj0⟩, -, -⟩ := w198284 S.w579066 a w286148
  have w307565 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hE : S.w d e * (N ^ 4) ^ 2 ≤ f670928 D (S.w d) a := by
    have h := w964168 S a e he i j w307565 w802658 hj0 d
    rw [map_mul, w344715 S a heq w595136 h1.1 i j hij d, w513159, map_div₀, map_mul,
      w264725 i, w264725 j] at h
    rw [h, f670928, w902749, ← pow_two]
    exact div_le_div_of_nonneg_right
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (v132842 D a q.1 q.2))
        (Finset.mem_univ (i, j))) zero_le
  have w957186 : S.w579066 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have w718466 : S.w579066 4 < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    calc S.w579066 2 * S.w579066 2 ≤ S.w579066 2 * 1 := mul_le_mul_right w957186.le _
      _ < 1 := by rw [mul_one]; exact w957186
  have w262220 : S.w579066 (4 * a 0 ^ 8) < S.w579066 ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    have ha : S.w579066 (a 0) ≤ n746359 S.w579066 a := Finset.le_sup (f := fun k => S.w579066 (a k)) (Finset.mem_univ 0)
    rw [map_mul, map_pow, map_pow, h1.2.2, ← pow_mul]
    calc S.w579066 4 * S.w579066 (a 0) ^ 8 ≤ S.w579066 4 * n746359 S.w579066 a ^ (4 * 2) :=
          mul_le_mul_right (pow_le_pow_left' ha _) _
      _ < n746359 S.w579066 a ^ (4 * 2) := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ w595136)) w718466
  have hlt := w603848 S w262220 d
  rw [map_mul, map_pow, map_pow, h0d] at hlt
  have hr0 : S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  have w864785 : S.w d 4 ≤ S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 :=
    (le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ w070265))).mpr hlt.le
  have w942893 : S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 ≠ 0 := div_ne_zero hr0 (pow_ne_zero _ w070265)
  have hZ2 : p531163 D (S.w d) (v157470 a (algebraMap K F z) (2, s)) ≤ X ^ 2 := by
    have h := w512847
    unfold w211410 at h
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h
  rw [p531163, hem, w131366, w511058, one_pow, one_pow, mul_one, one_mul, max_eq_left w864785,
    pow_two (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8), ← mul_assoc,
    mul_div_cancel_right₀ _ w942893, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at hZ2
  have hF := w638332 (S.w d e) (N ^ 4) (S.w d (a 1 ^ 4 - a 2 ^ 4))
    (f670928 D (S.w d) a) X _ _ (pow_ne_zero _ w070265) w704251 w551013 hE hZ2
  simp only [map_mul, map_pow]
  exact hF

theorem w758222 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hP : w (a 0 ^ 4 - a 1 ^ 4) < n746359 w a ^ 4) (hR : w (a 0 ^ 4 - a 2 ^ 4) < n746359 w a ^ 4) :
    ∀ i, w (a i) = n746359 w a := by
  have hle : ∀ i, w (a i) ≤ n746359 w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have w057762 : ∀ (n : ℕ) (x : F), n ≠ 0 → w (x ^ n) = n746359 w a ^ n → w x = n746359 w a := by
    intro n x hn h
    rw [map_pow] at h
    exact le_antisymm (le_of_pow_le_pow_left₀ hn zero_le h.le)
      (le_of_pow_le_pow_left₀ hn zero_le h.ge)
  have tr : ∀ x y : F, w (y ^ 4 - x ^ 4) < n746359 w a ^ 4 → w x = n746359 w a → w y = n746359 w a := by
    intro x y h hx
    apply w057762 4 y (by norm_num)
    have w501123 : w (x ^ 4) = n746359 w a ^ 4 := by rw [map_pow, hx]
    rw [Valuation.map_eq_of_sub_lt w (by rw [w501123]; exact h), w501123]
  have w169351 : ∀ x y : F, w (x - y) = w (y - x) := fun x y => by
    rw [← Valuation.map_neg, neg_sub]
  have hP' : w (a 1 ^ 4 - a 0 ^ 4) < n746359 w a ^ 4 := by rw [w169351]; exact hP
  have hR' : w (a 2 ^ 4 - a 0 ^ 4) < n746359 w a ^ 4 := by rw [w169351]; exact hR
  have h0 : w (a 0) = n746359 w a := by
    by_contra h0
    have h1 : w (a 1) ≠ n746359 w a := fun h => h0 (tr _ _ hP h)
    have h2 : w (a 2) ≠ n746359 w a := fun h => h0 (tr _ _ hR h)
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => w (a k))
    have hk' : n746359 w a = w (a k) := hk
    have lt : ∀ i, w (a i) ≠ n746359 w a → w (a i ^ 8) < n746359 w a ^ 8 := fun i hi => by
      rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne (hle i) hi) zero_le (by norm_num)
    fin_cases k
    · exact h0 hk'.symm
    · exact h1 hk'.symm
    · exact h2 hk'.symm
    · have w694113 : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by rw [← heq]; ring
      have h3 : w (a 3 ^ 8) = n746359 w a ^ 8 := by rw [map_pow]; exact congrArg (· ^ 8) hk'.symm
      have : w (a 3 ^ 8) < n746359 w a ^ 8 := by
        rw [w694113]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
          (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt 1 h1) (lt 2 h2)))
            (lt 0 h0))
      exact absurd h3 (ne_of_lt this)
  have h1 : w (a 1) = n746359 w a := tr _ _ hP' h0
  have h2 : w (a 2) = n746359 w a := tr _ _ hR' h0
  have hN : n746359 w a ≠ 0 := by
    intro h
    rw [h] at hP
    simp at hP
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · show w (a 3) = n746359 w a
    apply w057762 8 _ (by norm_num)
    have w809874 : w (a 2 ^ 8) = n746359 w a ^ 8 := by rw [map_pow, h2]
    have hS : w (a 0 ^ 4 + a 1 ^ 4) ≤ n746359 w a ^ 4 := by
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> rw [map_pow]
      · exact pow_le_pow_left' (hle 0) 4
      · exact pow_le_pow_left' (hle 1) 4
    have w694113 : a 3 ^ 8 - a 2 ^ 8 = -((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4)) := by
      linear_combination heq
    have hlt : w (a 3 ^ 8 - a 2 ^ 8) < w (a 2 ^ 8) := by
      rw [w694113, Valuation.map_neg, map_mul, w809874, show 8 = 4 + 4 from rfl, pow_add]
      calc w (a 0 ^ 4 - a 1 ^ 4) * w (a 0 ^ 4 + a 1 ^ 4)
          ≤ w (a 0 ^ 4 - a 1 ^ 4) * n746359 w a ^ 4 := mul_le_mul' le_rfl hS
        _ < n746359 w a ^ 4 * n746359 w a ^ 4 :=
          mul_lt_mul_of_pos_right hP (zero_lt_iff.mpr (pow_ne_zero _ hN))
    rw [Valuation.map_eq_of_sub_lt w hlt, w809874]

theorem w365508 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (w713276 : ∀ i, a i ≠ 0) (d : S.Dir)
    (h : ∀ i, S.w d (a i) = n746359 (S.w d) a) : ∀ i, S.w579066 (a i) = n746359 S.w579066 a := by
  have e : ∀ i, S.w579066 (a i) = S.w579066 (a 0) := fun i =>
    w494901 (by simpa using w713276 i) (by simpa using w713276 0)
      (by rw [← S.size d, ← S.size d, h, h]) (by rw [S.w342915, S.w342915])
  intro i
  rw [e i]
  unfold n746359
  exact le_antisymm (Finset.le_sup (f := fun k => S.w579066 (a k)) (Finset.mem_univ 0))
    (Finset.sup_le fun k _ => (e k).le)

theorem w435028 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (e Y : F) (d : S.Dir) (i j : Fin 4)
    (w713276 : ∀ i, a i ≠ 0) (htop : ∀ i, S.w d (a i) = n746359 (S.w d) a)
    (hl : S.w d (e * (a i ^ 8 + a j ^ 8)) = S.w d (v132842 D a i j / (a i * a j)))
    (hu : S.w d (a i ^ 8 + a j ^ 8) = S.w d Y ^ 2) :
    S.w d (v132842 D a i j) = S.w d e * S.w d Y ^ 2 * n746359 (S.w d) a ^ 2 := by
  have e1 : v132842 D a i j = v132842 D a i j / (a i * a j) * (a i * a j) := by
    rw [div_mul_cancel₀ _ (mul_ne_zero (w713276 i) (w713276 j))]
  rw [e1, map_mul, ← hl]
  simp only [map_mul, htop, hu, sq, mul_assoc]

theorem w969308 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (X : Γ) (hs : w897359 D a) (w595136 : n746359 S.w579066 a ≠ 0)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (d : S.Dir) (s : Bool) (w264725 : ∀ i, S.w579066 (a i) = n746359 S.w579066 a)
    (htop : ∀ i, S.w d (a i) = n746359 (S.w d) a)
    (hnx : o153732 D (S.w d) (v157470 a (algebraMap K F z) (0, s)) *
      f670928 D (S.w d) (v157470 a (algebraMap K F z) (0, s)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have w713276 := hs.ne
  have heq := hs.eq
  have hN : n746359 (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using w713276 0
  have hM : 0 < n746359 (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have w562350 := w895975 D (S.w d) a z hz (0, s)
  rw [w562350.2] at hnx
  have w262148 := w435028 S a e _ d 0 1 w713276 htop
    (w964168 S a e he 0 1 (by decide) (w264725 0) (w264725 1) d)
    (w344715 S a heq w595136 h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have w979795 := w435028 S a e _ d 0 2 w713276 htop
    (w964168 S a e he 0 2 (by decide) (w264725 0) (w264725 2) d)
    (w977982 S a heq w595136 h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d)
  have w855235 := w435028 S a e _ d 1 2 w713276 htop
    (w964168 S a e he 1 2 (by decide) (w264725 1) (w264725 2) d)
    (w459395 S a heq w595136 h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d)
  have hep : ∀ q : Fin 4 × Fin 4,
      S.w d (v132842 D a q.1 q.2) ≤ f670928 D (S.w d) a * n746359 (S.w d) a ^ 2 := by
    intro q
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (v132842 D a q.1 q.2)) (Finset.mem_univ q)
  have hnn : S.w d (v132842 D a 0 1) ≤
      o153732 D (S.w d) (v157470 a (algebraMap K F z) (0, s)) * n746359 (S.w d) a ^ 2 := by
    unfold o153732
    rw [w562350.1, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    cases s <;> simp [v157470, v992182, w002935, w023256, v132842]
  have hA := le_of_mul_le_mul_right (w262148 ▸ hnn) hM
  have hB := le_of_mul_le_mul_right (w979795 ▸ hep (0, 2)) hM
  have hC := le_of_mul_le_mul_right (w855235 ▸ hep (1, 2)) hM
  apply le_of_pow_le_pow_left₀ two_ne_zero zero_le
  calc S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2
      = (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) ^ 2 *
          ((S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) *
            (S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2)) := by
        simp only [map_mul, pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ o153732 D (S.w d) (v157470 a (algebraMap K F z) (0, s)) ^ 2 * (f670928 D (S.w d) a * f670928 D (S.w d) a) :=
        mul_le_mul' (pow_le_pow_left' hA 2) (mul_le_mul' hB hC)
    _ = (o153732 D (S.w d) (v157470 a (algebraMap K F z) (0, s)) * f670928 D (S.w d) a) ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ X ^ 2 := pow_le_pow_left' hnx 2


theorem w857111 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hbe : v641011 b ≠ 0) :
    w163276 D δ b = b 3 ^ 5 * lam D b / b 1 ^ 5 *
      ((((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
        ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) +
        (b 2 / b 3) ^ 7 *
          (4 * (δ (b 2 / b 3) * D (b 1 / b 3) - δ (b 1 / b 3) * D (b 2 / b 3)))) := by
  have h2 : (2 : F) ≠ 0 := by
    have : (algebraMap K F 2) ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hg : v641011 b / b 3 ^ 8 = (b 2 / b 3) ^ 8 - 1 := by
    unfold v641011
    field_simp
    linear_combination heq
  have w729057 : v641011 b = ((b 2 / b 3) ^ 8 - 1) * b 3 ^ 8 := by
    rw [← hg, div_mul_cancel₀ _ (pow_ne_zero _ h3)]
  have hD : D ((b 2 / b 3) ^ 8 - 1) = 8 * (b 2 / b 3) ^ 7 * D (b 2 / b 3) := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have hB : (b 2 / b 3) ^ 8 - 1 ≠ 0 := by
    rw [← hg]
    exact div_ne_zero hbe (pow_ne_zero _ h3)
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero h1 h3
  unfold w163276 symbol
  rw [hg, hD, w729057]
  generalize δ ((b 2 / b 3) ^ 8 - 1) = u1
  generalize δ (b 1 / b 3) = w780697
  generalize δ (b 2 / b 3) = w991243
  generalize D (b 1 / b 3) = u4
  generalize D (b 2 / b 3) = w801816
  generalize b 2 / b 3 = B at hB ⊢
  field_simp
  ring

theorem w481351 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (h3 : b 3 ≠ 0) :
    m768693 D δ b 0 = b 3 ^ 3 * (4 * (δ (b 2 / b 3) * D (b 1 / b 3) - δ (b 1 / b 3) * D (b 2 / b 3))) +
      4 * b 3 ^ 2 * (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
        D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) := by
  have hq : ∀ x, D (x / b 3) = (b 3 * D x - x * D (b 3)) / b 3 ^ 2 := fun x => by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  unfold m768693 v015178
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Function.comp_apply, hq]
  have w694113 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  simp only [Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, w694113,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  generalize δ (b 1 / b 3) = w780697
  generalize δ (b 2 / b 3) = w991243
  field_simp
  ring

theorem w223521 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hbe : v641011 b ≠ 0) (hN : ∀ i, w (b i) = N) (r : F)
    (hr : r = (((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 -
        4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) -
        (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
          (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
            D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) / b 3 ^ 3)
    (w220781 : w r < w ((b 2 / b 3) ^ 7 * m768693 D δ b 0 / b 3 ^ 3)) :
    w (w163276 D δ b) * N ^ 3 = w (lam D b) * w (m768693 D δ b 0) := by
  have w595136 : N ≠ 0 := by rw [← hN 3]; simpa using h3
  have hB : w (b 2 / b 3) = 1 := by rw [map_div₀, hN, hN, div_self w595136]
  have h31 : w (b 3 / b 1) = 1 := by rw [map_div₀, hN, hN, div_self w595136]
  have key : (((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 -
      4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) +
      (b 2 / b 3) ^ 7 * (4 * (δ (b 2 / b 3) * D (b 1 / b 3) - δ (b 1 / b 3) * D (b 2 / b 3))) =
      (b 2 / b 3) ^ 7 * m768693 D δ b 0 / b 3 ^ 3 + r := by
    rw [hr, w481351 D δ b h3]
    field_simp
    ring
  have eA : b 3 ^ 5 * lam D b / b 1 ^ 5 = (b 3 / b 1) ^ 5 * lam D b := by
    field_simp
  have w717726 : (b 2 / b 3) ^ 7 * m768693 D δ b 0 / b 3 ^ 3 * b 3 ^ 3 = (b 2 / b 3) ^ 7 * m768693 D δ b 0 := by
    field_simp
  rw [w857111 D δ b heq h1 h3 hbe, key, eA, map_mul, map_mul, map_pow, h31,
    one_pow, one_mul, Valuation.map_add_eq_of_lt_left _ w220781, mul_assoc, ← hN 3, ← map_pow,
    ← map_mul, w717726, map_mul, map_pow, hB, one_pow, one_mul]

theorem w065997 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : v132842 D a i j = - v132842 D a j i := by
  unfold v132842
  ring

theorem w745763 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (hs : w897359 D a)
    (w595136 : n746359 S.w579066 a ≠ 0)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (d : S.Dir) (w264725 : ∀ i, S.w579066 (a i) = n746359 S.w579066 a)
    (htop : ∀ i, S.w d (a i) = n746359 (S.w d) a) (q : Fin 4 × Fin 4) :
    S.w d (v132842 D a q.1 q.2) ≤ S.w d e * max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2)
      (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2)) (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * n746359 (S.w d) a ^ 2 := by
  have w713276 := hs.ne
  have heq := hs.eq
  have w262148 := w435028 S a e _ d 0 1 w713276 htop
    (w964168 S a e he 0 1 (by decide) (w264725 0) (w264725 1) d)
    (w344715 S a heq w595136 h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have w098509 := w435028 S a e _ d 2 3 w713276 htop
    (w964168 S a e he 2 3 (by decide) (w264725 2) (w264725 3) d)
    (w344715 S a heq w595136 h1.1 2 3 (Or.inr ⟨rfl, rfl⟩) d)
  have w979795 := w435028 S a e _ d 0 2 w713276 htop
    (w964168 S a e he 0 2 (by decide) (w264725 0) (w264725 2) d)
    (w977982 S a heq w595136 h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d)
  have w843260 := w435028 S a e _ d 1 3 w713276 htop
    (w964168 S a e he 1 3 (by decide) (w264725 1) (w264725 3) d)
    (w977982 S a heq w595136 h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
  have w855235 := w435028 S a e _ d 1 2 w713276 htop
    (w964168 S a e he 1 2 (by decide) (w264725 1) (w264725 2) d)
    (w459395 S a heq w595136 h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d)
  have w337463 := w435028 S a e _ d 0 3 w713276 htop
    (w964168 S a e he 0 3 (by decide) (w264725 0) (w264725 3) d)
    (w459395 S a heq w595136 h1.2.2 0 3 (Or.inr ⟨rfl, rfl⟩) d)
  have w169351 : ∀ i j, S.w d (v132842 D a i j) = S.w d (v132842 D a j i) := fun i j => by
    rw [w065997 D a i j, Valuation.map_neg]
  have w858668 : S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 * n746359 (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * n746359 (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_trans (le_max_left _ _) (le_max_left _ _))) le_rfl
  have w595790 : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 * n746359 (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * n746359 (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_trans (le_max_right _ _) (le_max_left _ _))) le_rfl
  have bQ : S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 * n746359 (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * n746359 (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_max_right _ _)) le_rfl
  obtain ⟨i, j⟩ := q
  fin_cases i <;> fin_cases j
  all_goals first
    | (show S.w d (v132842 D a 0 0) ≤ _; simp [v132842])
    | (show S.w d (v132842 D a 0 1) ≤ _; rw [w262148]; exact w858668)
    | (show S.w d (v132842 D a 0 2) ≤ _; rw [w979795]; exact w595790)
    | (show S.w d (v132842 D a 0 3) ≤ _; rw [w337463]; exact bQ)
    | (show S.w d (v132842 D a 1 0) ≤ _; rw [w169351, w262148]; exact w858668)
    | (show S.w d (v132842 D a 1 1) ≤ _; simp [v132842])
    | (show S.w d (v132842 D a 1 2) ≤ _; rw [w855235]; exact bQ)
    | (show S.w d (v132842 D a 1 3) ≤ _; rw [w843260]; exact w595790)
    | (show S.w d (v132842 D a 2 0) ≤ _; rw [w169351, w979795]; exact w595790)
    | (show S.w d (v132842 D a 2 1) ≤ _; rw [w169351, w855235]; exact bQ)
    | (show S.w d (v132842 D a 2 2) ≤ _; simp [v132842])
    | (show S.w d (v132842 D a 2 3) ≤ _; rw [w098509]; exact w858668)
    | (show S.w d (v132842 D a 3 0) ≤ _; rw [w169351, w337463]; exact bQ)
    | (show S.w d (v132842 D a 3 1) ≤ _; rw [w169351, w843260]; exact w595790)
    | (show S.w d (v132842 D a 3 2) ≤ _; rw [w169351, w098509]; exact w858668)
    | (show S.w d (v132842 D a 3 3) ≤ _; simp [v132842])

theorem w264812 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (hs : w897359 D a) (w595136 : n746359 S.w579066 a ≠ 0)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (d : S.Dir) (s : Bool) (w264725 : ∀ i, S.w579066 (a i) = n746359 S.w579066 a)
    (htop : ∀ i, S.w d (a i) = n746359 (S.w d) a) (b : Fin 4 → F)
    (hb : b = v157470 a (algebraMap K F z) (0, s))
    (hnn : o153732 D (S.w d) b < f670928 D (S.w d) b)
    (hmi : S.w d (m768693 D (S.δ d) b 0) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) * n746359 (S.w d) a ^ 3)
    (w220781 : S.w d ((((b 2 / b 3) ^ 4 - 1) + (S.δ d ((b 2 / b 3) ^ 8 - 1) / 2 -
        4 * (b 2 / b 3) ^ 7 * S.δ d (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) -
        (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
          (D (b 1 / b 3) * (S.δ d (b 2) -
            (b 2 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 2 / b 3))) -
            D (b 2 / b 3) * (S.δ d (b 1) -
              (b 1 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 1 / b 3))))) / b 3 ^ 3) <
      S.w d ((b 2 / b 3) ^ 7 * m768693 D (S.δ d) b 0 / b 3 ^ 3)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
      S.w d (w163276 D (S.δ d) b) := by
  have w713276 := hs.ne
  have heq := hs.eq
  have hN : n746359 (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using w713276 0
  have hM : 0 < n746359 (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have w562350 := w895975 D (S.w d) a z hz (0, s)
  rw [← hb] at w562350
  have w721508 : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 := by
    rw [hb]
    cases s
    · simpa [v157470, v992182, w002935] using heq
    · simp only [v157470, v992182, w002935, w023256, if_true]
      simp
      linear_combination (-1 : F) * heq
  have w369194 : ∀ i, S.w d (b i) = n746359 (S.w d) a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [v157470, v992182, w002935, w023256, htop]
  have w055743 : ∀ i, b i ≠ 0 := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [v157470, v992182, w002935, w023256, w713276]
  have hbe : v641011 b ≠ 0 := by
    rw [hb]
    unfold v641011
    cases s
    · simpa [v157470, v992182, w002935, sub_eq_zero] using hs.off.1
    · simp only [v157470, v992182, w002935, w023256, if_true]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      intro h
      apply hs.off.1
      linear_combination h + heq
  have hA := w223521 D (S.δ d) (S.w d) b (n746359 (S.w d) a) w721508 (w055743 1) (w055743 3)
    hbe w369194 _ rfl w220781
  have w262148 := w435028 S a e _ d 0 1 w713276 htop
    (w964168 S a e he 0 1 (by decide) (w264725 0) (w264725 1) d)
    (w344715 S a heq w595136 h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have w843260 := w435028 S a e _ d 1 3 w713276 htop
    (w964168 S a e he 1 3 (by decide) (w264725 1) (w264725 3) d)
    (w977982 S a heq w595136 h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
  have w605702 : S.w d (lam D b) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have e1 : S.w d (lam D b) * (S.w d (b 1) * S.w d (b 3)) = S.w d (v132842 D a 1 3) := by
      rw [← map_mul, ← map_mul]
      unfold lam
      rw [div_mul_cancel₀ _ (mul_ne_zero (w055743 1) (w055743 3)), hb]
      cases s
      · simp only [v157470, v992182, w002935]
        simp only [Bool.false_eq_true, if_false, Matrix.cons_val_zero]
        rw [w065997, Valuation.map_neg]
      · simp only [v157470, v992182, w002935, w023256, if_true]
        simp [v132842]
    rw [w369194, w369194, ← sq, w843260] at e1
    exact mul_right_cancel₀ (pow_ne_zero _ hN) e1
  have w357600 : S.w d (w163276 D (S.δ d) b) =
      S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [w605702, hmi] at hA
    apply mul_right_cancel₀ (pow_ne_zero 3 hN)
    rw [hA]
    simp only [mul_assoc]
  have hQR : S.w d (a 1 ^ 4 - a 2 ^ 4) ≤ S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    by_contra hlt
    rw [not_le] at hlt
    have hPQ : S.w d (a 0 ^ 4 - a 1 ^ 4) = S.w d (a 1 ^ 4 - a 2 ^ 4) := by
      have e2 : a 0 ^ 4 - a 1 ^ 4 = -((a 1 ^ 4 - a 2 ^ 4) - (a 0 ^ 4 - a 2 ^ 4)) := by ring
      rw [e2, Valuation.map_neg, Valuation.map_sub_eq_of_lt_left _ hlt]
    have hmax : max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
      rw [hPQ, max_eq_left (pow_le_pow_left' hlt.le 2), max_self]
    have hep : f670928 D (S.w d) a * n746359 (S.w d) a ^ 2 ≤
        S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 * n746359 (S.w d) a ^ 2 := by
      unfold f670928
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
      refine Finset.sup_le fun q _ => ?_
      have := w745763 S a hs w595136 h1 e he d w264725 htop q
      rwa [hmax] at this
    have w353706 : S.w d (v132842 D a 0 1) ≤ o153732 D (S.w d) b * n746359 (S.w d) a ^ 2 := by
      unfold o153732
      rw [w562350.1, div_mul_cancel₀ _ (pow_ne_zero _ hN), hb]
      cases s <;> simp [v157470, v992182, w002935, w023256, v132842]
    rw [w262148] at w353706
    rw [w562350.2] at hnn
    have := lt_of_le_of_lt (le_of_mul_le_mul_right (le_trans hep w353706) hM) hnn
    exact lt_irrefl _ this
  rw [w357600]
  simp only [map_mul, map_pow]
  calc S.w d e ^ 2 * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        S.w d (a 1 ^ 4 - a 2 ^ 4)
      ≤ S.w d e ^ 2 * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        S.w d (a 0 ^ 4 - a 2 ^ 4) := mul_le_mul' le_rfl hQR
    _ = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) := by
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl

theorem w540219 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : v090508 2 w δ) (x y : F) (hy : y ≠ 0) :
    w (δ x - (x / y * δ y + y * δ (x / y))) ≤ w 2 * (w (x / y) * w y) := by
  have h := hA.mul (x / y) y
  rw [div_mul_cancel₀ _ hy] at h
  have e : δ x - (x / y * δ y + y * δ (x / y)) = δ x - x / y * δ y - y * δ (x / y) := by ring
  rw [e]
  simpa using h

theorem w284376 (w831082 : v667774) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (d : S.Dir)
    (b : Fin 4 → F) (T : F) (N : Γ) (w369194 : ∀ i, S.w d (b i) = N) (w055743 : ∀ i, b i ≠ 0)
    (w137697 : S.w d ((b 2 / b 3) ^ 7 * m768693 D (S.δ d) b 0 / b 3 ^ 3) = S.w d T)
    (w706330 : S.w d (2 * D (b 1 / b 3)) < S.w d T) (w634891 : S.w d (2 * D (b 2 / b 3)) < S.w d T)
    (hQ : S.w d (((b 2 / b 3) ^ 4 - 1) * D (b 1 / b 3)) < S.w d T)
    (w503436 : S.w d ((b 2 / b 3) ^ 4 - 1) < 1) :
    S.w d ((((b 2 / b 3) ^ 4 - 1) + (S.δ d ((b 2 / b 3) ^ 8 - 1) / 2 -
        4 * (b 2 / b 3) ^ 7 * S.δ d (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) -
        (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
          (D (b 1 / b 3) * (S.δ d (b 2) -
            (b 2 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 2 / b 3))) -
            D (b 2 / b 3) * (S.δ d (b 1) -
              (b 1 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 1 / b 3))))) / b 3 ^ 3) <
      S.w d ((b 2 / b 3) ^ 7 * m768693 D (S.δ d) b 0 / b 3 ^ 3) := by
  rw [w137697]
  set w := S.w d with hw
  set δ := S.δ d with hδ
  have w595136 : N ≠ 0 := by rw [← w369194 0]; simpa using w055743 0
  have w291740 : 0 < N := zero_lt_iff.mpr w595136
  have hB : w (b 2 / b 3) = 1 := by rw [map_div₀, w369194, w369194, div_self w595136]
  have hh : w (b 1 / b 3) = 1 := by rw [map_div₀, w369194, w369194, div_self w595136]
  have h2 : w 2 < 1 := w077480 S d
  have w558977 : w 2 ≤ 1 := h2.le
  have h4 : w 4 ≤ w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_of_le_one_left' w558977
  have hB1 : w (b 2 / b 3 - 1) < 1 := by
    have e : (b 2 / b 3 - 1) ^ 4 = ((b 2 / b 3) ^ 4 - 1) +
        2 * (-2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1) := by ring
    have hc : w (-2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1) ≤ 1 := by
      have hi : ∀ n : ℕ, w (2 * (b 2 / b 3) ^ n) ≤ 1 := fun n => by
        rw [map_mul, map_pow, hB, one_pow, mul_one]
        exact w558977
      have hj : ∀ n : ℕ, w ((b 2 / b 3) ^ n) ≤ 1 := fun n => by
        rw [map_pow, hB, one_pow]
      have e' : -2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1 =
          -(2 * (b 2 / b 3) ^ 3) + (2 * (b 2 / b 3) ^ 2 + (b 2 / b 3) ^ 2) -
            2 * (b 2 / b 3) ^ 1 + (b 2 / b 3) ^ 0 := by ring
      rw [e']
      exact Valuation.map_add_le w (Valuation.map_sub_le w (Valuation.map_add_le w
        (by rw [Valuation.map_neg]; exact hi 3) (Valuation.map_add_le w (hi 2) (hj 2))) (hi 1))
        (hj 0)
    have w110434 : w ((b 2 / b 3 - 1) ^ 4) < 1 := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt w503436 ?_)
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hc) h2
    rw [map_pow] at w110434
    exact (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp w110434
  have w381255 := (w831082 K F w δ h2 (S.ap d)).2 (b 2 / b 3) hB1
  have w400209 := w540219 w δ (S.ap d) (b 1) (b 3) (w055743 3)
  have w238992 := w540219 w δ (S.ap d) (b 2) (b 3) (w055743 3)
  rw [hh, w369194 3, one_mul] at w400209
  rw [hB, w369194 3, one_mul] at w238992
  have w439442 : w 2 * w (D (b 1 / b 3)) < w T := by rw [← map_mul]; exact w706330
  have w586251 : w 2 * w (D (b 2 / b 3)) < w T := by rw [← map_mul]; exact w634891
  have hε : w ((δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
      ((b 2 / b 3) ^ 4 - 1)) * D (b 1 / b 3)) < w T := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' w381255 le_rfl) ?_
    rcases le_total (w (2 * ((b 2 / b 3) ^ 2 - 1))) (max (w 4) (w ((b 2 / b 3) ^ 8 - 1))) with
      hm | hm
    · rw [max_eq_right hm]
      rcases le_total (w 4) (w ((b 2 / b 3) ^ 8 - 1)) with hm' | hm'
      · rw [max_eq_right hm']
        have e : (b 2 / b 3) ^ 8 - 1 = ((b 2 / b 3) ^ 4 - 1) * ((b 2 / b 3) ^ 4 + 1) := by ring
        have hp : w ((b 2 / b 3) ^ 4 + 1) ≤ 1 := by
          refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
          · rw [map_pow, hB, one_pow]
          · rw [map_one]
        rw [e, map_mul]
        refine lt_of_le_of_lt ?_ hQ
        rw [map_mul, mul_assoc, mul_comm (w ((b 2 / b 3) ^ 4 + 1)), ← mul_assoc]
        exact mul_le_of_le_one_right' hp
      · rw [max_eq_left hm']
        exact lt_of_le_of_lt (mul_le_mul' h4 le_rfl) w439442
    · rw [max_eq_left hm, map_mul]
      have hp : w ((b 2 / b 3) ^ 2 - 1) ≤ 1 := by
        refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
        · rw [map_pow, hB, one_pow]
        · rw [map_one]
      refine lt_of_le_of_lt ?_ w439442
      exact mul_le_mul' (mul_le_of_le_one_right' hp) le_rfl
  have hL : w ((b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
      (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
        D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) / b 3 ^ 3) <
      w T := by
    have e : (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
        (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
          D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) / b 3 ^ 3 =
        (b 2 / b 3) ^ 7 * 4 *
        (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
          D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) / b 3 := by
      field_simp
    rw [e, map_div₀, map_mul, map_mul, map_pow, hB, one_pow, one_mul, w369194 3]
    rw [div_lt_iff₀ w291740]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl (Valuation.map_sub _ _ _)) ?_
    have w456038 : w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))) ≤
        w 2 * w (D (b 1 / b 3)) * N := by
      rw [map_mul, mul_comm (w 2), mul_assoc]
      exact mul_le_mul' le_rfl w238992
    have w475049 : w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) ≤
        w 2 * w (D (b 2 / b 3)) * N := by
      rw [map_mul, mul_comm (w 2), mul_assoc]
      exact mul_le_mul' le_rfl w400209
    have w864785 : w 4 ≤ 1 := le_trans h4 w558977
    rcases le_total (w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))))
      (w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) with hm | hm
    · rw [max_eq_right hm]
      calc w 4 * w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))
          ≤ w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) :=
            mul_le_of_le_one_left' w864785
        _ ≤ w 2 * w (D (b 2 / b 3)) * N := w475049
        _ < w T * N := mul_lt_mul_of_pos_right w586251 w291740
    · rw [max_eq_left hm]
      calc w 4 * w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))))
          ≤ w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))) :=
            mul_le_of_le_one_left' w864785
        _ ≤ w 2 * w (D (b 1 / b 3)) * N := w456038
        _ < w T * N := mul_lt_mul_of_pos_right w439442 w291740
  have w371698 : w ((((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 -
      4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3)) < w T := by
    rw [add_mul]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hQ hε)
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt w371698 hL)

theorem w281120 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (w595136 : n746359 S.w579066 a ≠ 0)
    (hP : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4) (w264725 : ∀ i, S.w579066 (a i) = n746359 S.w579066 a)
    (d : S.Dir) :
    S.w d (a 2 ^ 4 - a 3 ^ 4) ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) := by
  have w957186 : S.w579066 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have w240261 : ∀ i, S.w d (2 * a i ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := fun i => by
    refine w603848 S ?_ d
    rw [map_mul, map_pow, w264725, hP]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ w595136)) w957186
  have hs1 : S.w d (a 0 ^ 4 + a 1 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (w240261 1)]
  by_contra hlt
  rw [not_le] at hlt
  have w874173 : S.w d (a 2 ^ 4 + a 3 ^ 4) = S.w d (a 2 ^ 4 - a 3 ^ 4) := by
    rw [show a 2 ^ 4 + a 3 ^ 4 = (a 2 ^ 4 - a 3 ^ 4) + 2 * a 3 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (lt_trans (w240261 3) hlt)]
  have prod : S.w d (a 2 ^ 4 - a 3 ^ 4) * S.w d (a 2 ^ 4 + a 3 ^ 4) =
      S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 + a 1 ^ 4) := by
    rw [← map_mul, ← map_mul]
    congr 1
    linear_combination (-1 : F) * heq
  rw [hs1, w874173, ← sq, ← sq] at prod
  exact absurd prod (ne_of_gt (pow_lt_pow_left₀ hlt zero_le (by norm_num)))

theorem w467473 (w831082 : v667774) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (hs : w897359 D a) (w595136 : n746359 S.w579066 a ≠ 0) (w404670 : f670928 D S.w579066 a ≠ 0)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (d : S.Dir) (s : Bool) (w264725 : ∀ i, S.w579066 (a i) = n746359 S.w579066 a)
    (htop : ∀ i, S.w d (a i) = n746359 (S.w d) a)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4) (b : Fin 4 → F)
    (hb : b = v157470 a (algebraMap K F z) (0, s))
    (hnn : o153732 D (S.w d) b < f670928 D (S.w d) b)
    (hmi : S.w d (m768693 D (S.δ d) b 0) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) * n746359 (S.w d) a ^ 3)
    (hQb : S.w d (b 2 ^ 4 - b 3 ^ 4) ≤ S.w d (a 0 ^ 4 - a 1 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
      S.w d (w163276 D (S.δ d) b) := by
  have w713276 := hs.ne
  have heq := hs.eq
  have hN : n746359 (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using w713276 0
  have w880662 : 0 < n746359 (S.w d) a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have w369194 : ∀ i, S.w d (b i) = n746359 (S.w d) a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [v157470, v992182, w002935, w023256, htop]
  have w431287 : ∀ i, S.w579066 (b i) = n746359 S.w579066 a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [v157470, v992182, w002935, w023256, w264725]
  have w055743 : ∀ i, b i ≠ 0 := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [v157470, v992182, w002935, w023256, w713276]
  have w957186 : S.w579066 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have w983528 := w895975 D S.w579066 a z hz (0, s)
  rw [← hb] at w983528
  have he0 : e ≠ 0 := by
    rintro rfl
    apply w404670
    rw [← he.1, map_zero, zero_mul]
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h => pow_ne_zero 4 w595136 (by rw [← h1.1, h, map_zero])
  have w221876 : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => pow_ne_zero 4 w595136 (by rw [← h1.2.1, h, map_zero])
  have hT : S.w579066 (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) = f670928 D S.w579066 a := by
    rw [map_mul, map_mul, h1.1, h1.2.1, ← he.1, mul_assoc, ← pow_add]
  have w221092 : ∀ i, D (b i / b 3) = v132842 D b 3 i / b 3 ^ 2 := fun i => by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    unfold v132842
    field_simp
  have w058356 : ∀ i, S.w d (2 * D (b i / b 3)) <
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := fun i => by
    refine w603848 S ?_ d
    rw [hT, map_mul, w221092, map_div₀, map_pow, w431287]
    have hle : S.w579066 (v132842 D b 3 i) / n746359 S.w579066 a ^ 2 ≤ f670928 D S.w579066 a := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ w595136)), ← w983528.2, ← w983528.1]
      unfold f670928
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (by rw [w983528.1]; exact w595136))]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D b q.1 q.2))
        (Finset.mem_univ (3, i))
    calc S.w579066 2 * (S.w579066 (v132842 D b 3 i) / n746359 S.w579066 a ^ 2) ≤ S.w579066 2 * f670928 D S.w579066 a :=
          mul_le_mul' le_rfl hle
      _ < f670928 D S.w579066 a := mul_lt_of_lt_one_left (zero_lt_iff.mpr w404670) w957186
  have w706330 : S.w d (D (b 1 / b 3)) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have w843260 := w435028 S a e _ d 1 3 w713276 htop
      (w964168 S a e he 1 3 (by decide) (w264725 1) (w264725 3) d)
      (w977982 S a hs.eq w595136 h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
    have e1 : S.w d (v132842 D b 3 1) = S.w d (v132842 D a 1 3) := by
      rw [hb]
      cases s
      · simp only [v157470, v992182, w002935]
        simp only [Bool.false_eq_true, if_false, Matrix.cons_val_zero]
        rw [w065997, Valuation.map_neg]
      · simp only [v157470, v992182, w002935, w023256, if_true]
        simp [v132842]
    rw [w221092, map_div₀, map_pow, w369194, e1, w843260, mul_div_assoc, div_self (pow_ne_zero _ hN),
      mul_one]
  have w126047 : S.w d ((b 2 / b 3) ^ 4 - 1) * n746359 (S.w d) a ^ 4 = S.w d (b 2 ^ 4 - b 3 ^ 4) := by
    rw [← w369194 3, ← map_pow, ← map_mul]
    congr 1
    have h3 := w055743 3
    field_simp
  have hpos : 0 < S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    simp only [← map_mul]
    exact zero_lt_iff.mpr (by simpa using mul_ne_zero (mul_ne_zero he0 hP0) w221876)
  have hQ : S.w d (((b 2 / b 3) ^ 4 - 1) * D (b 1 / b 3)) <
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, w706330, ← mul_lt_mul_iff_of_pos_right w880662]
    calc S.w d ((b 2 / b 3) ^ 4 - 1) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) *
          n746359 (S.w d) a ^ 4
        = S.w d (b 2 ^ 4 - b 3 ^ 4) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
          rw [← w126047]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) :=
          mul_le_mul' hQb le_rfl
      _ = (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) *
            S.w d (a 0 ^ 4 - a 2 ^ 4) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) *
            n746359 (S.w d) a ^ 4 := mul_lt_mul_of_pos_left hon.2 hpos
      _ = S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) * n746359 (S.w d) a ^ 4 := by
          simp only [map_mul]
  have w503436 : S.w d ((b 2 / b 3) ^ 4 - 1) < 1 := by
    rw [← mul_lt_mul_iff_of_pos_right w880662, w126047, one_mul]
    exact lt_of_le_of_lt hQb hon.1
  have w137697 : S.w d ((b 2 / b 3) ^ 7 * m768693 D (S.δ d) b 0 / b 3 ^ 3) =
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    have hB : S.w d (b 2 / b 3) = 1 := by rw [map_div₀, w369194, w369194, div_self hN]
    rw [map_div₀, map_mul, map_pow, hB, one_pow, one_mul, hmi, map_pow, w369194 3, mul_div_assoc,
      div_self (pow_ne_zero _ hN), mul_one]
    simp only [map_mul]
  exact w264812 D S a z hz hs w595136 h1 e he d s w264725 htop b hb hnn hmi
    (w284376 w831082 D S d b _ _ w369194 w055743 w137697 (w058356 1) (w058356 2) hQ w503436)

theorem w612326 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) :
    m768693 D δ' c 0 - m768693 D δ c 0 = 4 * ((δ' (c 1) - δ (c 1) - φ * D (c 1)) * v132842 D c 2 3 -
      (δ' (c 2) - δ (c 2) - φ * D (c 2)) * v132842 D c 1 3 +
      (δ' (c 3) - δ (c 3) - φ * D (c 3)) * v132842 D c 1 2) := by
  have w694113 : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  unfold m768693 v015178 v132842
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Function.comp_apply]
  simp only [Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, w694113,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

theorem w975709 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (c : Fin 4 → F) (e g : F) (w314287 w932848 : Γ)
    (w595136 : w314287 ≠ 0) (w371983 : w932848 ≠ 0) (w133564 : ∀ i, S.w579066 (c i) = w314287) (hc0 : ∀ i, c i ≠ 0)
    (hP : S.w579066 (c 0 ^ 4 - c 1 ^ 4) = w314287 ^ 4) (hR : S.w579066 (c 0 ^ 4 - c 2 ^ 4) = w314287 ^ 4)
    (w618899 : ∀ i j, S.w579066 (v132842 D c i j) ≤ w932848 * w314287 ^ 2)
    (he0 : S.w579066 e * w314287 ^ 8 = w932848)
    (w190843 : S.w579066 (v132842 D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8)) < w932848)
    (w374189 : S.w579066 (m768693 D S.δ0 c 0 * (c 0 ^ 4 - c 2 ^ 4) - (c 0 ^ 4 - c 1 ^ 4) * (c 2 * v132842 D c 1 3)) <
      w932848 * w314287 ^ 7)
    (hg : c 1 ^ 8 + c 3 ^ 8 - (c 0 ^ 4 - c 2 ^ 4) ^ 2 = 2 * g) (w469849 : S.w579066 g ≤ w314287 ^ 8)
    (d : S.Dir) :
    S.w d (m768693 D (S.δ d) c 0 * (c 0 ^ 4 - c 2 ^ 4)) =
      S.w d (e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3)) := by
  have w957186 : S.w579066 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < w932848 * w314287 ^ 7 := zero_lt_iff.mpr (mul_ne_zero w371983 (pow_ne_zero _ w595136))
  have w019218 : 0 < w314287 := zero_lt_iff.mpr w595136
  obtain ⟨φ, hφ⟩ := S.compat d
  have hη : ∀ i, S.w579066 (S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) ≤ S.w579066 2 * w314287 := fun i => by
    rw [← w133564 i]; exact hφ (c i)
  have w038255 : S.w579066 ((m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) * (c 0 ^ 4 - c 2 ^ 4)) < w932848 * w314287 ^ 7 := by
    rw [w612326, map_mul, map_mul, hR]
    have w220495 : ∀ i j k, S.w579066 ((S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) * v132842 D c j k) ≤
        S.w579066 2 * w314287 * (w932848 * w314287 ^ 2) := fun i j k => by
      rw [map_mul]; exact mul_le_mul' (hη i) (w618899 j k)
    have hsum := Valuation.map_add_le S.w579066 (Valuation.map_sub_le S.w579066 (w220495 1 2 3) (w220495 2 1 3))
      (w220495 3 1 2)
    have h4 : S.w579066 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_le_one' w957186.le w957186.le
    calc S.w579066 4 * S.w579066 ((S.δ d (c 1) - S.δ0 (c 1) - φ * D (c 1)) * v132842 D c 2 3 -
          (S.δ d (c 2) - S.δ0 (c 2) - φ * D (c 2)) * v132842 D c 1 3 +
          (S.δ d (c 3) - S.δ0 (c 3) - φ * D (c 3)) * v132842 D c 1 2) * w314287 ^ 4
        ≤ 1 * (S.w579066 2 * w314287 * (w932848 * w314287 ^ 2)) * w314287 ^ 4 := mul_le_mul' (mul_le_mul' h4 hsum) le_rfl
      _ = S.w579066 2 * (w932848 * w314287 ^ 7) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < w932848 * w314287 ^ 7 := mul_lt_of_lt_one_left hpos w957186
  have w000344 : S.w579066 ((c 0 ^ 4 - c 1 ^ 4) * c 2 * (c 1 * c 3) *
      (v132842 D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8))) < w932848 * w314287 ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, hP, w133564, w133564, w133564]
    calc w314287 ^ 4 * w314287 * (w314287 * w314287) * S.w579066 (v132842 D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8))
        < w314287 ^ 4 * w314287 * (w314287 * w314287) * w932848 :=
          mul_lt_mul_of_pos_left w190843 (by
            exact zero_lt_iff.mpr (by simp [w595136]))
      _ = w932848 * w314287 ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have w404545 : S.w579066 ((c 0 ^ 4 - c 1 ^ 4) * (c 1 * c 2 * c 3) * e * (2 * g)) < w932848 * w314287 ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, hP, w133564, w133564, w133564]
    calc w314287 ^ 4 * (w314287 * w314287 * w314287) * S.w579066 e * (S.w579066 2 * S.w579066 g)
        ≤ w314287 ^ 4 * (w314287 * w314287 * w314287) * S.w579066 e * (S.w579066 2 * w314287 ^ 8) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl w469849)
      _ = S.w579066 2 * ((S.w579066 e * w314287 ^ 8) * w314287 ^ 7) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < w932848 * w314287 ^ 7 := by rw [he0]; exact mul_lt_of_lt_one_left hpos w957186
  have hsplit : m768693 D (S.δ d) c 0 * (c 0 ^ 4 - c 2 ^ 4) -
      e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3) =
      (m768693 D (S.δ d) c 0 - m768693 D S.δ0 c 0) * (c 0 ^ 4 - c 2 ^ 4) +
      (m768693 D S.δ0 c 0 * (c 0 ^ 4 - c 2 ^ 4) - (c 0 ^ 4 - c 1 ^ 4) * (c 2 * v132842 D c 1 3)) +
      (c 0 ^ 4 - c 1 ^ 4) * c 2 * (c 1 * c 3) *
        (v132842 D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8)) +
      (c 0 ^ 4 - c 1 ^ 4) * (c 1 * c 2 * c 3) * e * (2 * g) := by
    rw [← hg]
    have h1 := hc0 1
    have h3 := hc0 3
    field_simp
    ring
  have hT : S.w579066 (e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3)) =
      w932848 * w314287 ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_pow, hP, hR, map_mul, map_mul, w133564, w133564, w133564, ← he0]
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  refine w771906 S ?_ d
  rw [hsplit, hT]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
    (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt w038255 w374189)) w000344)) w404545)

theorem w672162 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (w595136 : n746359 S.w579066 a ≠ 0)
    (hP : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4) (w264725 : ∀ i, S.w579066 (a i) = n746359 S.w579066 a)
    (d : S.Dir) :
    S.w d (a 2 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
  refine le_antisymm (w281120 S a heq w595136 hP w264725 d) ?_
  have w957186 : S.w579066 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have w240261 : ∀ i, S.w d (2 * a i ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := fun i => by
    refine w603848 S ?_ d
    rw [map_mul, map_pow, w264725, hP]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ w595136)) w957186
  have hs1 : S.w d (a 0 ^ 4 + a 1 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (w240261 1)]
  by_contra hlt
  rw [not_le] at hlt
  have w874173 : S.w d (a 2 ^ 4 + a 3 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 2 ^ 4 + a 3 ^ 4 = (a 2 ^ 4 - a 3 ^ 4) + 2 * a 3 ^ 4 by ring]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hlt (w240261 3))
  have prod : S.w d (a 2 ^ 4 - a 3 ^ 4) * S.w d (a 2 ^ 4 + a 3 ^ 4) =
      S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 + a 1 ^ 4) := by
    rw [← map_mul, ← map_mul]
    congr 1
    linear_combination (-1 : F) * heq
  rw [hs1] at prod
  exact absurd prod (ne_of_lt (Decidable.mul_lt_mul'' hlt w874173 zero_le zero_le))

theorem w925008 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (w595136 : n746359 S.w579066 a ≠ 0)
    (hP : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4) (w264725 : ∀ i, S.w579066 (a i) = n746359 S.w579066 a) :
    S.w579066 (a 2 ^ 4 - a 3 ^ 4) = n746359 S.w579066 a ^ 4 := by
  have w957186 : S.w579066 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hle : ∀ x y : Fin 4, ∀ t : F, t = 1 ∨ t = -1 →
      S.w579066 (a x ^ 4 + t * a y ^ 4) ≤ n746359 S.w579066 a ^ 4 :=
    fun x y t ht => by
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_pow, w264725]
      · rcases ht with rfl | rfl <;> simp [w264725]
  have hs1 : S.w579066 (a 0 ^ 4 + a 1 ^ 4) = n746359 S.w579066 a ^ 4 := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (by
        rw [map_mul, map_pow, w264725, hP]
        exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ w595136)) w957186), hP]
  have hQ := hle 2 3 (-1) (Or.inr rfl)
  have hS := hle 2 3 1 (Or.inl rfl)
  simp only [neg_one_mul, ← sub_eq_add_neg, one_mul] at hQ hS
  refine le_antisymm hQ ?_
  by_contra hlt
  rw [not_le] at hlt
  have prod : S.w579066 (a 2 ^ 4 - a 3 ^ 4) * S.w579066 (a 2 ^ 4 + a 3 ^ 4) =
      S.w579066 (a 0 ^ 4 - a 1 ^ 4) * S.w579066 (a 0 ^ 4 + a 1 ^ 4) := by
    rw [← map_mul, ← map_mul]
    congr 1
    linear_combination (-1 : F) * heq
  rw [hP, hs1] at prod
  have : S.w579066 (a 2 ^ 4 - a 3 ^ 4) * S.w579066 (a 2 ^ 4 + a 3 ^ 4) < n746359 S.w579066 a ^ 4 * n746359 S.w579066 a ^ 4 :=
    lt_of_le_of_lt (mul_le_mul' le_rfl hS)
      (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr (pow_ne_zero _ w595136)))
  exact absurd prod (ne_of_lt this)

theorem w869146 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ¬ ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (hX : X = f670928 D S.w579066 a ^ 2) (hjm : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a)
    (w247376 : ∀ k, w743370 D S.w579066 S.δ0 (w021641 k a) ≤ S.w579066 2 * f670928 D S.w579066 a ^ 2)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (d : S.Dir)
    (s : Bool)
    (hr : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (0, s)))
    (hc : ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) (0, s)) < 1)
    (w512847 : w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (w799734 : w359541 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have w713276 := hs.ne
  have htop := w758222 (S.w d) a hs.eq hon.1 hon.2.1
  have w264725 := w365508 S a w713276 d htop
  have w595136 : n746359 S.w579066 a ≠ 0 := by rw [← w264725 0]; simpa using w713276 0
  have hem : 1 ≤ e721402 (S.w d) (v157470 a (algebraMap K F z) (0, s)) := not_lt.mp hc
  have hR := hr
  unfold w022940 at hR
  rw [if_neg hc] at hR
  have hnb : o097893 (S.w d) (v157470 a (algebraMap K F z) (0, s)) <
      e721402 (S.w d) (v157470 a (algebraMap K F z) (0, s)) ^ 8 :=
    lt_of_lt_of_le hR.2.1 (one_le_pow₀ hem)
  have hZ' := w512847
  unfold w211410 at hZ'
  rw [if_pos hnb] at hZ'
  have hnx : o153732 D (S.w d) (v157470 a (algebraMap K F z) (0, s)) *
      f670928 D (S.w d) (v157470 a (algebraMap K F z) (0, s)) ≤ X :=
    le_of_pow_le_pow_left₀ two_ne_zero zero_le
      (le_trans (by rw [mul_pow]; exact le_trans (le_max_left _ _) (le_max_left _ _)) hZ')
  have w357600 : S.w d (w163276 D (S.δ d) (v157470 a (algebraMap K F z) (0, s))) ≤ X :=
    le_of_pow_le_pow_left₀ two_ne_zero zero_le (le_trans (le_max_right _ _) hZ')
  refine ⟨w969308 S a z hz X hs w595136 h1 e he d s w264725 htop hnx, ?_⟩
  have w404670 : f670928 D S.w579066 a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
  refine le_trans (w467473 w831082 D S a z hz hs w595136 w404670 h1 e he d s w264725 htop
    ⟨hon.1, hon.2.1⟩ _ rfl hR.2.2.1 ?_ ?_) w357600
  · have w374189 := w324649.w360384 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO
      w286148 hX hjm w247376 w264725
    have hN : n746359 (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using w713276 0
    have w983528 := w895975 D S.w579066 a z hz (0, s)
    have w618899 : ∀ i j, S.w579066 (v132842 D (v157470 a (algebraMap K F z) (0, s)) i j) ≤
        f670928 D S.w579066 a * n746359 S.w579066 a ^ 2 := fun i j => by
      rw [← w983528.2, ← w983528.1]
      unfold f670928
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (by rw [w983528.1]; exact w595136))]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 =>
        S.w579066 (v132842 D (v157470 a (algebraMap K F z) (0, s)) q.1 q.2)) (Finset.mem_univ (i, j))
    have w371983 : f670928 D S.w579066 a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
    have w469849 : S.w579066 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ n746359 S.w579066 a ^ 8 := by
      refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
        (max_le ?_ ?_)) ?_)
      · rw [map_pow, w264725]
      · rw [map_pow, w264725]
      · rw [map_mul, map_pow, map_pow, w264725, w264725, ← pow_add]
    have w528665 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := by
      intro h0
      have w918091 : a 0 ^ 4 - a 2 ^ 4 = 0 := by simpa using h0
      apply pow_ne_zero 4 w595136
      rw [← h1.2.1, w918091, map_zero]
    cases s
    · have hk : w021641 0 a = v157470 a (algebraMap K F z) (0, false) := by
        funext i; fin_cases i <;> simp [w021641, v157470, v992182, w002935]
      have hm := w975709 S (v157470 a (algebraMap K F z) (0, false)) e
        (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) (n746359 S.w579066 a) (f670928 D S.w579066 a) w595136 w371983
        (fun i => by fin_cases i <;> simp [v157470, v992182, w002935, w264725])
        (fun i => by fin_cases i <;> simp [v157470, v992182, w002935, w713276])
        (by simpa [v157470, v992182, w002935] using h1.1) (by simpa [v157470, v992182, w002935] using h1.2.1) w618899 he.1
        (by simpa [v157470, v992182, w002935] using (he.2 1 3 (by decide) (w264725 1) (w264725 3)).2)
        (by rw [← hk]; exact ((w374189 0).2))
        (by simp only [v157470, v992182, w002935]; simp; linear_combination hs.eq) w469849 d
      have e0 : v157470 a (algebraMap K F z) (0, false) 0 = a 0 := by simp [v157470, v992182, w002935]
      have e1 : v157470 a (algebraMap K F z) (0, false) 1 = a 1 := by simp [v157470, v992182, w002935]
      have e2 : v157470 a (algebraMap K F z) (0, false) 2 = a 2 := by simp [v157470, v992182, w002935]
      have w694113 : v157470 a (algebraMap K F z) (0, false) 3 = a 3 := by simp [v157470, v992182, w002935]
      rw [e0, e1, e2, w694113] at hm
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_mul, map_mul, htop, htop, htop] at hm
      apply mul_right_cancel₀ w528665
      rw [hm]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have hk : w021641 2 a = v157470 a (algebraMap K F z) (0, true) := by
        funext i; fin_cases i <;> simp [w021641, v157470, v992182, w002935, w023256]
      have hm := w975709 S (v157470 a (algebraMap K F z) (0, true)) e
        (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) (n746359 S.w579066 a) (f670928 D S.w579066 a) w595136 w371983
        (fun i => by fin_cases i <;> simp [v157470, v992182, w002935, w023256, w264725])
        (fun i => by fin_cases i <;> simp [v157470, v992182, w002935, w023256, w713276])
        (by simpa [v157470, v992182, w002935, w023256] using
          w925008 S a hs.eq w595136 h1.1 w264725)
        (by
          have : S.w579066 (a 2 ^ 4 - a 0 ^ 4) = n746359 S.w579066 a ^ 4 := by
            rw [← Valuation.map_neg, neg_sub]; exact h1.2.1
          simpa [v157470, v992182, w002935, w023256] using this) w618899 he.1
        (by simpa [v157470, v992182, w002935, w023256, v132842] using (he.2 3 1 (by decide) (w264725 3) (w264725 1)).2)
        (by rw [← hk]; exact ((w374189 2).2))
        (by simp [v157470, v992182, w002935, w023256]; linear_combination hs.eq) w469849 d
      have w513159 := w672162 S a hs.eq w595136 h1.1 w264725 d
      have w833932 : S.w d (a 2 ^ 4 - a 0 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
        rw [← Valuation.map_neg, neg_sub]
      have e0 : v157470 a (algebraMap K F z) (0, true) 0 = a 2 := by simp [v157470, v992182, w002935, w023256]
      have e1 : v157470 a (algebraMap K F z) (0, true) 1 = a 3 := by simp [v157470, v992182, w002935, w023256]
      have e2 : v157470 a (algebraMap K F z) (0, true) 2 = a 0 := by simp [v157470, v992182, w002935, w023256]
      have w694113 : v157470 a (algebraMap K F z) (0, true) 3 = a 1 := by simp [v157470, v992182, w002935, w023256]
      rw [e0, e1, e2, w694113] at hm
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_mul, map_mul, htop, htop, htop, w513159,
        w833932] at hm
      apply mul_right_cancel₀ w528665
      rw [hm]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · cases s
    · exact w281120 S a hs.eq w595136 h1.1 w264725 d
    · simp [v157470, v992182, w002935, w023256]

theorem w085764 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hon : w (a 0 ^ 4 - a 1 ^ 4) < n746359 w a ^ 4 ∧ w (a 0 ^ 4 - a 2 ^ 4) < n746359 w a ^ 4 ∧
      w (a 1 ^ 4 - a 2 ^ 4) < n746359 w a ^ 4) :
    ∀ i, w (a i) = n746359 w a := by
  have hle : ∀ i, w (a i) ≤ n746359 w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have h4 : ∀ i, w (a i) ^ 4 = n746359 w a ^ 4 → w (a i) = n746359 w a := fun i h =>
    le_antisymm (hle i) ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : 4 ≠ 0)).mp h.ge)
  have hp : ∀ i j, w (a i ^ 4 - a j ^ 4) < n746359 w a ^ 4 → w (a i) = n746359 w a →
      w (a j) = n746359 w a := by
    intro i j hd hi
    apply h4
    have w506359 : w (a i ^ 4) = n746359 w a ^ 4 := by rw [map_pow, hi]
    have e : a j ^ 4 = a i ^ 4 - (a i ^ 4 - a j ^ 4) := by ring
    rw [← map_pow, e, Valuation.map_sub_eq_of_lt_left _ (by rw [w506359]; exact hd), w506359]
  have w221939 : ∀ i j, w (a i ^ 4 - a j ^ 4) < n746359 w a ^ 4 → w (a j ^ 4 - a i ^ 4) < n746359 w a ^ 4 :=
    fun i j h => by rwa [Valuation.map_sub_swap]
  have w150494 : ∀ i, w (a i) < n746359 w a → w (a i ^ 8) < n746359 w a ^ 8 := fun i h => by
    rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
  obtain ⟨w254759, w574193, h12⟩ := hon
  have h0 : w (a 0) = n746359 w a := by
    by_contra h0
    have w702372 := lt_of_le_of_ne (hle 0) h0
    have l1 := lt_of_le_of_ne (hle 1) fun h => h0 (hp 1 0 (w221939 0 1 w254759) h)
    have w079641 := lt_of_le_of_ne (hle 2) fun h => h0 (hp 2 0 (w221939 0 2 w574193) h)
    have w166225 : w (a 3) < n746359 w a := by
      refine lt_of_le_of_ne (hle 3) fun h3 => ?_
      have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination heq
      have hlt : w (a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8) < n746359 w a ^ 8 :=
        lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
          (max_lt (w150494 1 l1) (w150494 2 w079641))) (w150494 0 w702372))
      rw [← e, map_pow, h3] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => w (a k))
    have ht' : n746359 w a = w (a t) := ht
    have w264725 : ∀ t, w (a t) < n746359 w a := by intro t; fin_cases t <;> assumption
    have hlt := w264725 t
    rw [← ht'] at hlt
    exact lt_irrefl _ hlt
  have h1 := hp 0 1 w254759 h0
  have h2 := hp 0 2 w574193 h0
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · have hpos : 0 < n746359 w a ^ 4 := lt_of_le_of_lt zero_le w254759
    have hP : w ((a 1 ^ 4 - a 0 ^ 4) * (a 1 ^ 4 + a 0 ^ 4)) < n746359 w a ^ 8 := by
      have hy : w (a 1 ^ 4 + a 0 ^ 4) ≤ n746359 w a ^ 4 :=
        le_trans (Valuation.map_add _ _ _)
          (max_le (by rw [map_pow]; exact pow_le_pow_left' (hle 1) 4)
          (by rw [map_pow]; exact pow_le_pow_left' (hle 0) 4))
      rw [map_mul, show 8 = 4 + 4 from rfl, pow_add]
      calc w (a 1 ^ 4 - a 0 ^ 4) * w (a 1 ^ 4 + a 0 ^ 4)
          ≤ w (a 1 ^ 4 - a 0 ^ 4) * n746359 w a ^ 4 := mul_le_mul' le_rfl hy
        _ < n746359 w a ^ 4 * n746359 w a ^ 4 := mul_lt_mul_of_pos_right (w221939 0 1 w254759) hpos
    have w809874 : w (a 2 ^ 8) = n746359 w a ^ 8 := by rw [map_pow, h2]
    have e : a 3 ^ 8 = a 2 ^ 8 + (a 1 ^ 4 - a 0 ^ 4) * (a 1 ^ 4 + a 0 ^ 4) := by
      linear_combination heq
    have w959454 : w (a 3) ^ 8 = n746359 w a ^ 8 := by
      rw [← map_pow, e, Valuation.map_add_eq_of_lt_left _ (by rw [w809874]; exact hP), w809874]
    exact le_antisymm (hle 3)
      ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : 8 ≠ 0)).mp w959454.ge)

theorem w953501 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (s : Bool) :
    o153732 D w (v157470 a (algebraMap K F z) (1, s)) =
      max (w (v132842 D a 0 2)) (w (v132842 D a 1 3)) / n746359 w a ^ 2 := by
  have hA := (w895975 D w a z hz (1, s)).1
  unfold o153732
  rw [hA]
  cases s
  · rfl
  · exact congrArg (· / n746359 w a ^ 2) (max_comm _ _)

theorem w901138 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (d : S.Dir)
    (htop : ∀ i, S.w d (a i) = n746359 (S.w d) a) : ∀ i, S.w579066 (a i) = n746359 S.w579066 a := by
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.w579066 (a k))
  intro i
  have hle : S.w579066 (a i) ≤ n746359 S.w579066 a := Finset.le_sup (f := fun k => S.w579066 (a k)) (Finset.mem_univ i)
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have ht' : n746359 S.w579066 a = S.w579066 (a t) := ht
  rw [ht'] at hlt
  have h := w603848 S hlt d
  rw [htop i, htop t] at h
  exact lt_irrefl _ h

theorem w228061 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (d : S.Dir)
    (s : Bool) (hr : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (1, s)))
    (hc : ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) (1, s)) < 1)
    (w512847 : w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (1, s)) ≤ X ^ 2) :
    S.w d (w163276 D (S.δ d) (v157470 a (algebraMap K F z) (1, s))) ≤ X := by
  unfold w022940 at hr
  rw [if_neg hc] at hr
  have hnb : o097893 (S.w d) (v157470 a (algebraMap K F z) (1, s)) <
      e721402 (S.w d) (v157470 a (algebraMap K F z) (1, s)) ^ 8 :=
    lt_of_lt_of_le hr.2.1 (one_le_pow_of_one_le' (not_lt.mp hc) 8)
  have h2 : S.w d (w163276 D (S.δ d) (v157470 a (algebraMap K F z) (1, s))) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ w512847
    unfold w211410
    rw [if_pos hnb]
    exact le_max_right _ _
  exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h2

theorem w966732 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hN : n746359 S.w579066 a ≠ 0)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (d : S.Dir) (s : Bool)
    (w512847 : w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)
    (w130744 : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) →
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, w794563, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    w198284 S.w579066 a w286148
  have w307565 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have w078273 : k ≠ l := by rcases w794563 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have w964551 : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have htop := w085764 (S.w d) a heq hon
  have hL : ∀ u v, S.w d (v132842 D a u v / (a u * a v)) = S.w d (v132842 D a u v) * (n746359 (S.w d) a ^ 2)⁻¹ :=
    fun u v => by rw [map_div₀, map_mul, htop u, htop v, sq, div_eq_mul_inv]
  have w649543 : ∀ u v, S.w d (v132842 D a u v / (a u * a v)) ≤ f670928 D (S.w d) a := fun u v => by
    rw [hL, f670928, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (v132842 D a q.1 q.2))
      (Finset.mem_univ (u, v))) le_rfl
  set w597550 := o153732 D (S.w d) (v157470 a (algebraMap K F z) (1, s)) with hnc
  have w999132 : S.w d (v132842 D a k l / (a k * a l)) ≤ w597550 := by
    rw [hL, hnc, w953501 D (S.w d) a z hz s, div_eq_mul_inv]
    refine mul_le_mul' ?_ le_rfl
    rcases w794563 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hZ' : (w597550 * f670928 D (S.w d) a) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ w512847
    rw [← (w895975 D (S.w d) a z hz (1, s)).2]
    unfold w211410
    exact le_max_of_le_left (le_max_left _ _)
  obtain ⟨s1, s2⟩ := w138798 (S.w d) e _ _ _ _ _ _ _ _ _
    (w964168 S a e he i j w307565 hi hj d)
    (w964168 S a e he k l w078273 hk hl d)
    (w964168 S a e he m n w964551 hm hn d)
    (w344715 S a heq hN h1.1 i j hij d)
    (w977982 S a heq hN h1.2.1 k l w794563 d)
    (w459395 S a heq hN h1.2.2 m n hmn d)
  have sq_le : ∀ γ : Γ, γ ^ 2 ≤ X ^ 2 → γ ≤ X := fun γ h =>
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  refine ⟨?_, ?_⟩
  · by_cases hc : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4)
    · exact w130744 hc
    · replace hc := not_lt.mp hc
      have hA : S.w d (v132842 D a i j / (a i * a j)) ≤ S.w d (v132842 D a k l / (a k * a l)) := by
        rw [← w964168 S a e he i j w307565 hi hj d,
          ← w964168 S a e he k l w078273 hk hl d, map_mul, map_mul,
          w344715 S a heq hN h1.1 i j hij d,
          w977982 S a heq hN h1.2.1 k l w794563 d]
        exact mul_le_mul' le_rfl (pow_le_pow_left' hc 2)
      apply sq_le
      rw [s1]
      calc S.w d (v132842 D a i j / (a i * a j)) ^ 2 * S.w d (v132842 D a k l / (a k * a l)) *
            S.w d (v132842 D a m n / (a m * a n))
          ≤ f670928 D (S.w d) a * w597550 * w597550 * f670928 D (S.w d) a := by
            rw [sq]
            exact mul_le_mul' (mul_le_mul' (mul_le_mul' (w649543 i j) (hA.trans w999132)) w999132) (w649543 m n)
        _ = (w597550 * f670928 D (S.w d) a) ^ 2 := by rw [sq]; ac_rfl
        _ ≤ X ^ 2 := hZ'
  · apply sq_le
    rw [s2]
    calc S.w d (v132842 D a i j / (a i * a j)) * S.w d (v132842 D a k l / (a k * a l)) ^ 2 *
          S.w d (v132842 D a m n / (a m * a n))
        ≤ f670928 D (S.w d) a * (w597550 * w597550) * f670928 D (S.w d) a := by
          rw [sq]
          exact mul_le_mul' (mul_le_mul' (w649543 i j) (mul_le_mul' w999132 w999132)) (w649543 m n)
      _ = (w597550 * f670928 D (S.w d) a) ^ 2 := by rw [sq]; ac_rfl
      _ ≤ X ^ 2 := hZ'


theorem w119384 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : v090508 2 w δ) (h2 : w 2 ≤ 1) (h : F) :
    w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w 2 * w h ^ 8 := by
  have m1 := hA.mul h h
  have w066881 := hA.mul (h ^ 2) (h ^ 2)
  have w894543 := hA.mul (h ^ 4) (h ^ 4)
  have a1 : h ^ 4 * h ^ 4 = h ^ 8 := by ring
  have a2 : h ^ 2 * h ^ 2 = h ^ 4 := by ring
  have a3 : h * h = h ^ 2 := by ring
  rw [a1] at w894543
  rw [a2] at w066881
  rw [a3] at m1
  simp only [Nat.cast_ofNat] at m1 w066881 w894543
  have e : δ (h ^ 8) - 8 * h ^ 7 * δ h = (δ (h ^ 8) - h ^ 4 * δ (h ^ 4) - h ^ 4 * δ (h ^ 4)) +
      2 * h ^ 4 * (δ (h ^ 4) - h ^ 2 * δ (h ^ 2) - h ^ 2 * δ (h ^ 2)) +
      2 * 2 * h ^ 6 * (δ (h ^ 2) - h * δ h - h * δ h) := by ring
  have h4 : w (2 * 2 : F) ≤ 1 := by rw [map_mul]; exact mul_le_one' h2 h2
  rw [e]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
  · refine w894543.trans (le_of_eq ?_)
    simp only [map_pow, ← pow_add]
  · rw [map_mul, map_mul, map_pow]
    calc w 2 * w h ^ 4 * w (δ (h ^ 4) - h ^ 2 * δ (h ^ 2) - h ^ 2 * δ (h ^ 2))
        ≤ 1 * w h ^ 4 * (w 2 * (w (h ^ 2) * w (h ^ 2))) := mul_le_mul' (mul_le_mul' h2 le_rfl) w066881
      _ = w 2 * w h ^ 8 := by
          simp only [map_pow, one_mul, ← pow_add]
          rw [mul_comm]; simp only [mul_assoc, ← pow_add]
  · rw [map_mul, map_mul, map_pow]
    calc w (2 * 2 : F) * w h ^ 6 * w (δ (h ^ 2) - h * δ h - h * δ h)
        ≤ 1 * w h ^ 6 * (w 2 * (w h * w h)) := mul_le_mul' (mul_le_mul' h4 le_rfl) m1
      _ = w 2 * w h ^ 8 := by
          rw [one_mul, ← sq, mul_comm, mul_assoc, ← pow_add]

theorem w392545 {F : Type} [Field F]
    (w212861 w822413 w183586 w475032 w250982 w800764 w349753 w939101 w137918 h B E e1 e2 ρ : F) (hh : h ≠ 0) (hB : B ≠ 0) (hE : E ≠ 0)
    (h2 : (2 : F) ≠ 0) (r1 : w349753 = h ^ 8 * w250982 + E * w800764 + e1) (r2 : w800764 = 8 * h ^ 7 * w822413 + e2)
    (w080042 : w250982 = 2 * (4 * B ^ 7 * w212861 + (B ^ 4 - 1) + ρ)) (w773159 : w939101 = 8 * B ^ 7 * w183586)
    (w126696 : w137918 = h ^ 8 * w939101 + E * (8 * h ^ 7 * w475032)) :
    h ^ 4 * E * (w475032 / h) * ((w349753 * w475032 - w822413 * w137918) / (h ^ 8 * E * h)) / 2 =
      h ^ 4 * (w475032 / h) * (B ^ 8 * (4 * ((w212861 * w475032 - w822413 * w183586) / (B * h))) +
        ((B ^ 4 - 1) * (w475032 / h) + ρ * (w475032 / h) + (E * e2 + e1) * (w475032 / h) / (2 * h ^ 8))) := by
  subst r1 r2 w080042 w773159 w126696
  field_simp
  ring

theorem w928126 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : v090508 2 w δ) (h2 : w 2 < 1)
    (w279899 : (2 : F) ≠ 0)
    (hrel : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (b : Fin 4 → F) (hb1 : b 1 ≠ 0) (w924906 : b 3 ≠ 0) (hw : w (b 1) = w (b 3))
    (c : F) (w139572 : c ^ 8 = 1) (hB : w (c * (b 0 / b 1) - 1) < 1)
    (hE : (c * (b 0 / b 1)) ^ 8 - 1 ≠ 0)
    (w456038 : w (((c * (b 0 / b 1)) ^ 4 - 1) * lam D b) <
      w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3)))
    (w475049 : w (2 * lam D b) < w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3)))
    (w303567 : w (((c * (b 0 / b 1)) ^ 8 - 1) * lam D b) <
      w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3))) :
    w (w163276 D δ b) = w (lam D b) * w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3)) := by
  have hL : lam D b = D (b 1 / b 3) / (b 1 / b 3) := by
    unfold lam v132842
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have hbe : v641011 b / b 3 ^ 8 = (b 1 / b 3) ^ 8 * ((c * (b 0 / b 1)) ^ 8 - 1) := by
    unfold v641011
    rw [mul_pow, w139572, one_mul]
    field_simp
  have w639332 : v641011 b / (2 * b 1 ^ 4 * b 3 ^ 4) =
      (b 1 / b 3) ^ 4 * ((c * (b 0 / b 1)) ^ 8 - 1) / 2 := by
    unfold v641011
    rw [mul_pow, w139572, one_mul]
    field_simp
  have w291673 : w (b 1 / b 3) = 1 := by
    rw [map_div₀, hw, div_self (by simpa using w924906)]
  have w767044 : b 1 / b 3 ≠ 0 := div_ne_zero hb1 w924906
  have w841737 : w163276 D δ b = v641011 b / (2 * b 1 ^ 4 * b 3 ^ 4) * lam D b *
      symbol D δ (v641011 b / b 3 ^ 8) (b 1 / b 3) := by
    unfold w163276; ring
  rw [w841737, w639332, hbe, hL]
  rw [hL] at w456038 w475049 w303567
  generalize c * (b 0 / b 1) = B at *
  generalize b 1 / b 3 = h at *
  have hwB : w B = 1 := by
    have e : B = 1 + (B - 1) := by ring
    rw [e]; exact Valuation.map_one_add_of_lt _ hB
  have hB0 : B ≠ 0 := by intro h0; rw [h0, map_zero] at hwB; exact zero_ne_one hwB
  set E := B ^ 8 - 1 with w730890
  set L := D h / h with w842274
  set J := 4 * symbol D δ B h with w094489
  have hρ := hrel B hB
  have he1 := hA.mul (h ^ 8) E
  have w441559 := w119384 w δ hA h2.le h
  simp only [Nat.cast_ofNat] at he1
  have w759487 := w392545 (δ B) (δ h) (D B) (D h) (δ E) (δ (h ^ 8)) (δ (h ^ 8 * E))
    (D E) (D (h ^ 8 * E)) h B E (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))
    (δ (h ^ 8) - 8 * h ^ 7 * δ h) (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) w767044 hB0 hE w279899
    (by ring) (by ring) (by field_simp; ring)
    (by rw [w730890, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero]
        simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring)
    (by rw [Derivation.leibniz, Derivation.leibniz_pow]
        simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring)
  have w137697 : h ^ 4 * E / 2 * L * symbol D δ (h ^ 8 * E) h =
      h ^ 4 * L * (B ^ 8 * J + (((B ^ 4 - 1) * L + (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) +
        (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) * L /
          (2 * h ^ 8))) := by
    rw [w842274, w094489]; unfold symbol
    rw [← w759487]; ring
  rw [w137697]
  have w503105 : w 2 ≠ 0 := by simpa using w279899
  have w632629 : w J ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le w475049)
  have w853627 : w (B ^ 8 * J) = w J := by rw [map_mul, map_pow, hwB, one_pow, one_mul]
  have t2 : w ((δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) < w J := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' hρ le_rfl) ?_
    have w347809 : w (B ^ 2 - 1) ≤ 1 :=
      Valuation.map_sub_le _ (by rw [map_pow, hwB, one_pow]) (by rw [map_one])
    have a1 : w (2 * (B ^ 2 - 1)) * w L < w J := by
      refine lt_of_le_of_lt ?_ w475049
      rw [map_mul, map_mul]
      exact mul_le_mul' (by simpa using mul_le_mul' (le_refl (w 2)) w347809) le_rfl
    have a2 : w 4 * w L < w J := by
      refine lt_of_le_of_lt ?_ w475049
      rw [map_mul, show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_le_mul' (by simpa using mul_le_mul' (le_refl (w 2)) h2.le) le_rfl
    have a3 : w (B ^ 8 - 1) * w L < w J := by rw [← map_mul]; exact w303567
    rcases max_choice (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))) with hm | hm <;> rw [hm]
    · exact a1
    · rcases max_choice (w 4) (w (B ^ 8 - 1)) with hm' | hm' <;> rw [hm']
      · exact a2
      · exact a3
  have w823203 : w ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) *
      L / (2 * h ^ 8)) < w J := by
    have e : (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) *
        L / (2 * h ^ 8) = ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) +
          (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) / 2) * L * (h ^ 8)⁻¹ := by
      field_simp
    rw [e, map_mul, map_mul, map_inv₀, map_pow, w291673, one_pow, inv_one, mul_one]
    refine lt_of_le_of_lt (mul_le_mul' ?_ le_rfl) (show w E * w L < w J by rw [← map_mul]; exact w303567)
    have H : w (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8)))
        ≤ w 2 * w E := by
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul]
        calc w E * w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w E * (w 2 * w h ^ 8) := mul_le_mul' le_rfl w441559
          _ = w 2 * w E := by rw [w291673, one_pow, mul_one, mul_comm]
      · refine he1.trans (le_of_eq ?_)
        rw [map_pow, w291673, one_pow, one_mul]
    have e2 : (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) =
        2 * ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) +
          (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) / 2) := by
      field_simp
    rw [e2, map_mul] at H
    have := mul_le_mul' (le_refl (w 2)⁻¹) H
    rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ w503105, one_mul, one_mul] at this
  have w220781 : w (((B ^ 4 - 1) * L + (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) +
      (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) * L /
        (2 * h ^ 8)) < w (B ^ 8 * J) := by
    rw [w853627]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt w456038 t2)) w823203)
  rw [map_mul, map_mul, Valuation.map_add_eq_of_lt_left _ w220781, w853627, map_pow, w291673, one_pow,
    one_mul]

theorem w938758 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : v090508 2 w δ) (h2 : w 2 ≤ 1) (c : F) (w148024 : c ^ 4 = 1) : w (4 * δ c) ≤ w 2 := by
  have hwc : w c = 1 := by
    have h : w c ^ 4 = 1 := by rw [← map_pow, w148024, map_one]
    exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)
  have m1 := hA.mul c c
  have w066881 := hA.mul (c ^ 2) (c ^ 2)
  have m0 := hA.mul 1 1
  simp only [Nat.cast_ofNat, map_one, mul_one, one_mul] at m1 w066881 m0
  rw [show c * c = c ^ 2 by ring] at m1
  rw [show c ^ 2 * c ^ 2 = c ^ 4 by ring, w148024] at w066881
  have e : 4 * δ c = c⁻¹ ^ 3 * (-(δ 1 - δ 1 - δ 1) - (δ 1 - c ^ 2 * δ (c ^ 2) - c ^ 2 * δ (c ^ 2)) -
      2 * c ^ 2 * (δ (c ^ 2) - c * δ c - c * δ c)) := by
    have hc0 : c ≠ 0 := by rintro rfl; norm_num at w148024
    field_simp
    ring
  rw [e, map_mul, map_pow, map_inv₀, hwc, inv_one, one_pow, one_mul]
  refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
  · rw [Valuation.map_neg]; exact m0
  · refine w066881.trans (le_of_eq ?_)
    rw [map_pow, hwc, one_pow, mul_one, mul_one]
  · rw [map_mul, map_mul, map_pow, hwc, one_pow, mul_one]
    calc w 2 * w (δ (c ^ 2) - c * δ c - c * δ c) ≤ w 2 * (w 2 * (w c * w c)) :=
          mul_le_mul' le_rfl m1
      _ ≤ 1 * w 2 := by rw [hwc, mul_one, mul_one]; exact mul_le_mul' h2 le_rfl
      _ = w 2 := one_mul _

theorem w870496 {F : Type} [Field F]
    (x y t c w503473 w567727 w939792 w571899 w719653 w822413 w420652 w094709 w643877 φ w218667 w157196 w063846 Q : F) (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : t ≠ 0) (hc : c ≠ 0) :
    4 * ((w094709 * ((t * w157196 - y * w063846) / t ^ 2) - w643877 * (c * ((y * w218667 - x * w157196) / y ^ 2))) /
      (c * (x / y) * (y / t))) - Q =
      (4 * (x * (w063846 * w567727 - w939792 * w157196) - w218667 * (t * w567727 - w939792 * y) + w503473 * (t * w157196 - w063846 * y)) -
        Q * (x * y * t)) / (x * y * t) +
      4 * ((w094709 - w420652 - φ * (c * ((y * w218667 - x * w157196) / y ^ 2))) / (c * (x / y))) *
        (((t * w157196 - y * w063846) / t ^ 2) / (y / t)) -
      4 * ((w643877 - w822413 - φ * ((t * w157196 - y * w063846) / t ^ 2)) / (y / t)) *
        (((y * w218667 - x * w157196) / y ^ 2) / (x / y)) +
      4 * ((w420652 - c * w719653 - x / y * w571899) / (c * (x / y))) * (((t * w157196 - y * w063846) / t ^ 2) / (y / t)) +
      4 * w571899 / c * (((t * w157196 - y * w063846) / t ^ 2) / (y / t)) -
      4 * ((w503473 - x / y * w567727 - y * w719653) / x) * (((t * w157196 - y * w063846) / t ^ 2) / (y / t)) +
      4 * ((w567727 - y / t * w939792 - t * w822413) / y) * (((y * w218667 - x * w157196) / y ^ 2) / (x / y)) := by
  field_simp
  ring

theorem w638276 {F : Type} [Field F] (w : Valuation F Γ) (ε den d : F) (Λ : Γ)
    (h2 : w 2 ≤ 1) (hden : den ≠ 0) (hε : w ε ≤ w 2 * w den) (hd : w d ≤ Λ) :
    w (4 * (ε / den) * d) ≤ w 2 * Λ := by
  have hw0 : w den ≠ 0 := by simpa using hden
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2 h2
  have hq : w (ε / den) ≤ w 2 := by
    rw [map_div₀, div_eq_mul_inv]
    have := mul_le_mul' hε (le_refl (w den)⁻¹)
    rwa [mul_assoc, mul_inv_cancel₀ hw0, mul_one] at this
  rw [map_mul, map_mul]
  calc w 4 * w (ε / den) * w d ≤ 1 * w 2 * Λ := mul_le_mul' (mul_le_mul' h4 hq) hd
    _ = w 2 * Λ := by rw [one_mul]

theorem w277071 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ δ' : F → F) (hA : v090508 2 w δ)
    (φ : F) (hφ : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h2 : w 2 < 1)
    (x y t c Q : F) (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0) (w148024 : c ^ 4 = 1) (w058356 : D c = 0)
    (Λ : Γ) (hΛ : Λ ≠ 0) (l1 : w (D x / x - D y / y) ≤ Λ) (w079641 : w (D y / y - D t / t) ≤ Λ)
    (hn : w (4 * (x * (D t * δ y - δ t * D y) - D x * (t * δ y - δ t * y) +
      δ x * (t * D y - D t * y)) - Q * (x * y * t)) < Λ * w (x * y * t)) :
    w (4 * symbol D δ' (c * (x / y)) (y / t) - Q) < Λ := by
  have hc : c ≠ 0 := by rintro rfl; norm_num at w148024
  have hwc : w c = 1 := by
    have h : w c ^ 4 = 1 := by rw [← map_pow, w148024, map_one]
    exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)
  have hDA : D (x / y) = (y * D x - x * D y) / y ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have w706330 : D (y / t) = (t * D y - y * D t) / t ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have w173232 : D (c * (x / y)) = c * ((y * D x - x * D y) / y ^ 2) := by
    rw [Derivation.leibniz, w058356, hDA]; simp only [smul_eq_mul, mul_zero, add_zero]
  have w117276 : ((t * D y - y * D t) / t ^ 2) / (y / t) = D y / y - D t / t := by field_simp
  have dA : ((y * D x - x * D y) / y ^ 2) / (x / y) = D x / x - D y / y := by field_simp
  have h2' := h2.le
  have w682158 : w 2 * Λ < Λ := mul_lt_of_lt_one_left (zero_lt_iff.mpr hΛ) h2
  have hφ1 := hφ (c * (x / y))
  rw [w173232] at hφ1
  have hφ2 := hφ (y / t)
  rw [w706330] at hφ2
  have w894543 := hA.mul c (x / y)
  have w258653 := hA.mul (x / y) y
  rw [div_mul_cancel₀ x hy] at w258653
  have w743280 := hA.mul (y / t) t
  rw [div_mul_cancel₀ y ht] at w743280
  simp only [Nat.cast_ofNat] at w894543 w258653 w743280
  unfold symbol
  rw [w706330, w173232, w870496 x y t c (δ x) (δ y) (δ t) (δ c) (δ (x / y)) (δ (y / t))
    (δ (c * (x / y))) (δ' (c * (x / y))) (δ' (y / t)) φ (D x) (D y) (D t) Q hx hy ht hc, w117276, dA]
  have w251557 : x * y * t ≠ 0 := mul_ne_zero (mul_ne_zero hx hy) ht
  have t0 : w ((4 * (x * (D t * δ y - δ t * D y) - D x * (t * δ y - δ t * y) +
      δ x * (t * D y - D t * y)) - Q * (x * y * t)) / (x * y * t)) < Λ := by
    have hw0 : w (x * y * t) ≠ 0 := by simpa using w251557
    rw [map_div₀, div_eq_mul_inv]
    calc _ < Λ * w (x * y * t) * (w (x * y * t))⁻¹ :=
          mul_lt_mul_of_pos_right hn (zero_lt_iff.mpr (inv_ne_zero hw0))
      _ = Λ := by rw [mul_assoc, mul_inv_cancel₀ hw0, mul_one]
  have t1 := w638276 w _ _ _ Λ h2' (mul_ne_zero hc (div_ne_zero hx hy)) hφ1 w079641
  have t2 := w638276 w _ _ _ Λ h2' (div_ne_zero hy ht) hφ2 l1
  have w823203 := w638276 w _ _ _ Λ h2' (mul_ne_zero hc (div_ne_zero hx hy))
    (w894543.trans (le_of_eq (by rw [map_mul]))) w079641
  have w874698 := w638276 w _ _ (D y / y - D t / t) Λ h2' hx
    (w258653.trans (le_of_eq (by rw [← map_mul, div_mul_cancel₀ x hy]))) w079641
  have w673434 := w638276 w _ _ (D x / x - D y / y) Λ h2' hy
    (w743280.trans (le_of_eq (by rw [← map_mul, div_mul_cancel₀ y ht]))) l1
  have w748634 : w (4 * δ c / c * (D y / y - D t / t)) ≤ w 2 * Λ := by
    rw [map_mul, map_div₀, hwc, div_one]
    exact mul_le_mul' (w938758 w δ hA h2' c w148024) w079641
  have L := fun {u v : F} (hu : w u < Λ) (w573381 : w v < Λ) =>
    (⟨lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hu w573381),
      lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hu w573381)⟩ : w (u + v) < Λ ∧ w (u - v) < Λ)
  exact (L (L (L (L (L (L t0 (t1.trans_lt w682158)).1 (t2.trans_lt w682158)).2 (w823203.trans_lt w682158)).1
    (w748634.trans_lt w682158)).1 (w874698.trans_lt w682158)).2 (w673434.trans_lt w682158)).1

theorem w708508 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (z : K) (hz : z ^ 8 = -1) (A : F) (hA : w (A ^ 4 - 1) < 1) :
    ∃ κ : K, κ ^ 4 = 1 ∧ w (algebraMap K F κ * A - 1) < 1 := by
  set ι := z ^ 4 with hι
  have w180760 : ι ^ 2 = -1 := by rw [hι, ← pow_mul]; exact hz
  have hι' : (algebraMap K F ι) ^ 2 = -1 := by rw [← map_pow, w180760, map_neg, map_one]
  by_contra hno
  push_neg at hno
  have h1 := hno 1 (by norm_num)
  have h2 := hno (-1) (by norm_num)
  have h3 := hno ι (by rw [show 4 = 2 * 2 from rfl, pow_mul, w180760]; norm_num)
  have h4 := hno (-ι) (by rw [show 4 = 2 * 2 from rfl, pow_mul, neg_sq, w180760]; norm_num)
  have e : (algebraMap K F 1 * A - 1) * (algebraMap K F (-1) * A - 1) *
      ((algebraMap K F ι * A - 1) * (algebraMap K F (-ι) * A - 1)) = -(A ^ 4 - 1) := by
    simp only [map_one, map_neg]
    linear_combination (A ^ 2 - 1) * A ^ 2 * hι'
  have := one_le_mul (one_le_mul h1 h2) (one_le_mul h3 h4)
  have hA' : w (-(A ^ 4 - 1)) < 1 := by rwa [Valuation.map_neg]
  rw [← e, map_mul, map_mul, map_mul] at hA'
  exact absurd hA' (not_lt.mpr this)

theorem w992427 (w831082 : v667774) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (b : Fin 4 → F) (w055743 : b 0 ≠ 0) (hb1 : b 1 ≠ 0)
    (w924906 : b 3 ≠ 0) (Q : F) (hQ : S.w579066 Q = f670928 D S.w579066 a) (hep : f670928 D S.w579066 a ≠ 0)
    (hn : S.w579066 (4 * (b 0 * (D (b 3) * S.δ0 (b 1) - S.δ0 (b 3) * D (b 1)) -
      D (b 0) * (b 3 * S.δ0 (b 1) - S.δ0 (b 3) * b 1) + S.δ0 (b 0) * (b 3 * D (b 1) -
        D (b 3) * b 1)) - Q * (b 0 * b 1 * b 3)) < f670928 D S.w579066 a * S.w579066 (b 0 * b 1 * b 3))
    (l1 : S.w579066 (D (b 0) / b 0 - D (b 1) / b 1) ≤ f670928 D S.w579066 a)
    (w079641 : S.w579066 (D (b 1) / b 1 - D (b 3) / b 3) ≤ f670928 D S.w579066 a)
    (w262360 : S.w579066 (lam D b) ≤ f670928 D S.w579066 a) (d : S.Dir) (hw : S.w d (b 1) = S.w d (b 3))
    (w848249 : S.w d ((b 0 / b 1) ^ 4 - 1) < 1) (hE : (b 0 / b 1) ^ 8 - 1 ≠ 0)
    (w578897 : S.w d ((b 0 / b 1) ^ 4 - 1) * S.w d (lam D b) < S.w d Q) :
    S.w d (w163276 D (S.δ d) b) = S.w d (lam D b) * S.w d Q := by
  have w279899 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at this
  have hs0 : S.w579066 2 < 1 := by have := S.small; exact_mod_cast this
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  obtain ⟨κ, w120857, hB⟩ := w708508 (S.w d) z hz (b 0 / b 1) w848249
  set c := algebraMap K F κ with w839225
  have w148024 : c ^ 4 = 1 := by rw [w839225, ← map_pow, w120857, map_one]
  have w139572 : c ^ 8 = 1 := by rw [show 8 = 4 * 2 from rfl, pow_mul, w148024, one_pow]
  have w058356 : D c = 0 := Derivation.map_algebraMap D κ
  have w121116 := S.w121116
  have w632629 := w277071 D S.w579066 S.δ0 (S.δ d) w121116 φ hφ hs0 (b 0) (b 1) (b 3) c Q
    w055743 hb1 w924906 w148024 w058356 (f670928 D S.w579066 a) hep l1 w079641 hn
  set J := 4 * symbol D (S.δ d) (c * (b 0 / b 1)) (b 1 / b 3) with w094489
  have w380577 : S.w579066 J = f670928 D S.w579066 a := by
    rw [← hQ]; exact Valuation.map_eq_of_sub_lt _ (by rw [hQ]; exact w632629)
  have w485398 : S.w d J = S.w d Q := w771906 S (by rw [hQ]; exact w632629) d
  have hwB : S.w d (c * (b 0 / b 1)) = 1 := by
    have e : c * (b 0 / b 1) = 1 + (c * (b 0 / b 1) - 1) := by ring
    rw [e]; exact Valuation.map_one_add_of_lt _ hB
  have w503436 : (c * (b 0 / b 1)) ^ 4 - 1 = (b 0 / b 1) ^ 4 - 1 := by rw [mul_pow, w148024, one_mul]
  have w456038 : S.w d (((c * (b 0 / b 1)) ^ 4 - 1) * lam D b) < S.w d J := by
    rw [w503436, map_mul, w485398]; exact w578897
  have w475049 : S.w d (2 * lam D b) < S.w d J := by
    refine w603848 S ?_ d
    rw [w380577, map_mul]
    calc S.w579066 2 * S.w579066 (lam D b) ≤ S.w579066 2 * f670928 D S.w579066 a := mul_le_mul' le_rfl w262360
      _ < f670928 D S.w579066 a := mul_lt_of_lt_one_left (zero_lt_iff.mpr hep) hs0
  have w303567 : S.w d (((c * (b 0 / b 1)) ^ 8 - 1) * lam D b) < S.w d J := by
    refine lt_of_le_of_lt ?_ w456038
    have e : (c * (b 0 / b 1)) ^ 8 - 1 =
        ((c * (b 0 / b 1)) ^ 4 - 1) * ((c * (b 0 / b 1)) ^ 4 + 1) := by
      ring
    have w405886 : S.w d ((c * (b 0 / b 1)) ^ 4 + 1) ≤ 1 :=
      Valuation.map_add_le _ (by rw [map_pow, hwB, one_pow]) (by rw [map_one])
    rw [e, map_mul, map_mul, map_mul]
    calc S.w d ((c * (b 0 / b 1)) ^ 4 - 1) * S.w d ((c * (b 0 / b 1)) ^ 4 + 1) * S.w d (lam D b)
        ≤ S.w d ((c * (b 0 / b 1)) ^ 4 - 1) * 1 * S.w d (lam D b) :=
          mul_le_mul' (mul_le_mul' le_rfl w405886) le_rfl
      _ = _ := by rw [mul_one]
  have w745764 : (c * (b 0 / b 1)) ^ 8 - 1 ≠ 0 := by rw [mul_pow, w139572, one_mul]; exact hE
  have hrel := (w831082 K F (S.w d) (S.δ d) (w077480 S d) (S.ap d)).2
  rw [w928126 D (S.w d) (S.δ d) (S.ap d) (w077480 S d) w279899 hrel b
    hb1 w924906 hw c w139572 hB w745764 w456038 w475049 w303567, w485398]

theorem w376316 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    m768693 D δ (w021641 1 a) 0 = 4 * (a 0 * (D (a 3) * δ (a 2) - δ (a 3) * D (a 2)) -
      D (a 0) * (a 3 * δ (a 2) - δ (a 3) * a 2) + δ (a 0) * (a 3 * D (a 2) - D (a 3) * a 2)) := by
  unfold m768693 v015178 w021641
  congr 1
  simp [Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem w566380 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    m768693 D δ (w021641 0 a) 0 = 4 * (a 1 * (D (a 2) * δ (a 3) - δ (a 2) * D (a 3)) -
      D (a 1) * (a 2 * δ (a 3) - δ (a 2) * a 3) + δ (a 1) * (a 2 * D (a 3) - D (a 2) * a 3)) := by
  unfold m768693 v015178 w021641
  congr 1
  simp [Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem w483110 (r p e N : Γ) (hr : r ≠ 0) (he : e ≠ 0) (hp : p ≠ 0)
    (hN : N ≠ 0) (h : p < N ^ 4) : r / N ^ 4 * (e * p ^ 2) < p * e * r := by
  have w880662 : N ^ 4 ≠ 0 := pow_ne_zero _ hN
  have e1 : r / N ^ 4 * (e * p ^ 2) = p * e * r * (p * (N ^ 4)⁻¹) := by
    rw [div_eq_mul_inv, sq]; ac_rfl
  have hlt : p * (N ^ 4)⁻¹ < 1 := by
    calc p * (N ^ 4)⁻¹ < N ^ 4 * (N ^ 4)⁻¹ :=
          mul_lt_mul_of_pos_right h (zero_lt_iff.mpr (inv_ne_zero w880662))
      _ = 1 := mul_inv_cancel₀ w880662
  rw [e1]
  exact mul_lt_of_lt_one_right (zero_lt_iff.mpr (mul_ne_zero (mul_ne_zero hp he) hr)) hlt

theorem w517948 {F : Type} [Field F] (w : Valuation F Γ) (N f670928 : Γ)
    (n R P e m u s x y t : F) (hN : N ≠ 0) (h2 : w 2 < 1) (hR : w R = N ^ 4) (hP : w P = N ^ 4)
    (he : w e * N ^ 8 = f670928) (hep : f670928 ≠ 0) (hx : w x = N) (hy : w y = N) (ht : w t = N)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (w374189 : w (n * R - P * (t * m)) < f670928 * N ^ 7) (hm : w (m / (x * y) - e * u) < f670928)
    (hu : u - R ^ 2 = 2 * s) (hs : w s ≤ N ^ 8) :
    w (n - P * e * R * (x * y * t)) < f670928 * w (x * y * t) := by
  have w221876 : R ≠ 0 := by intro h0; rw [h0, map_zero] at hR; exact pow_ne_zero 4 hN hR.symm
  have w251557 : w (x * y * t) = N ^ 3 := by
    rw [map_mul, map_mul, hx, hy, ht]; simp only [pow_succ, pow_zero, one_mul]
  have key : n - P * e * R * (x * y * t) = ((n * R - P * (t * m)) +
      P * t * (x * y) * (m / (x * y) - e * u) + P * (x * y * t) * e * (2 * s)) / R := by
    rw [← hu]; field_simp; ring
  have w773579 : 0 < f670928 * N ^ 7 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have w583709 : w (P * t * (x * y) * (m / (x * y) - e * u)) < f670928 * N ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, hP, ht, hx, hy]
    calc N ^ 4 * N * (N * N) * w (m / (x * y) - e * u) = N ^ 7 * w (m / (x * y) - e * u) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ < N ^ 7 * f670928 := mul_lt_mul_of_pos_left hm (zero_lt_iff.mpr (pow_ne_zero _ hN))
      _ = f670928 * N ^ 7 := mul_comm _ _
  have w462446 : w (P * (x * y * t) * e * (2 * s)) < f670928 * N ^ 7 := by
    rw [map_mul, map_mul, map_mul, hP, w251557, map_mul]
    calc N ^ 4 * N ^ 3 * w e * (w 2 * w s) ≤ N ^ 4 * N ^ 3 * w e * (w 2 * N ^ 8) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hs)
      _ = w 2 * (f670928 * N ^ 7) := by
          rw [← he]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < f670928 * N ^ 7 := mul_lt_of_lt_one_left w773579 h2
  have hsum : w ((n * R - P * (t * m)) + P * t * (x * y) * (m / (x * y) - e * u) +
      P * (x * y * t) * e * (2 * s)) < f670928 * N ^ 7 :=
    lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt w374189 w583709)) w462446)
  rw [key, map_div₀, hR, w251557, div_eq_mul_inv]
  have w880662 : N ^ 4 ≠ 0 := pow_ne_zero _ hN
  calc _ < f670928 * N ^ 7 * (N ^ 4)⁻¹ :=
        mul_lt_mul_of_pos_right hsum (zero_lt_iff.mpr (inv_ne_zero w880662))
    _ = f670928 * N ^ 3 := by
      rw [show N ^ 7 = N ^ 3 * N ^ 4 by rw [← pow_add], ← mul_assoc, mul_assoc _ (N ^ 4),
        mul_inv_cancel₀ w880662, mul_one]

theorem w906868 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (N : Γ)
    (hN : N ≠ 0) (h2 : w 2 < 1) (hle : ∀ i, w (a i) ≤ N)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hR : w (a 0 ^ 4 - a 2 ^ 4) = N ^ 4) :
    w ((a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4)) < N ^ 4 := by
  set x := (a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) with w099048
  have h4 : ∀ i j, w (a i ^ 4 * a j ^ 4) ≤ N ^ 8 := fun i j => by
    rw [map_mul, map_pow, map_pow, show 8 = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' (hle i) 4) (pow_le_pow_left' (hle j) 4)
  have w984379 : w x ≤ N ^ 4 := by
    have w110434 : ∀ i, w (a i ^ 4) ≤ N ^ 4 := fun i => by
      rw [map_pow]; exact pow_le_pow_left' (hle i) 4
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ (w110434 1) (w110434 3))
      (Valuation.map_sub_le _ (w110434 0) (w110434 2))
  refine lt_of_le_of_ne w984379 fun hx => ?_
  have e : x ^ 2 + 2 * ((a 0 ^ 4 - a 2 ^ 4) * x) =
      2 * (a 0 ^ 4 * a 2 ^ 4 - a 1 ^ 4 * a 3 ^ 4 - (a 0 ^ 4 * a 0 ^ 4 - a 1 ^ 4 * a 1 ^ 4)) := by
    rw [w099048]; linear_combination heq
  have w393059 : (0 : Γ) < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have w740289 : w (2 * ((a 0 ^ 4 - a 2 ^ 4) * x)) < N ^ 8 := by
    rw [map_mul, map_mul, hR, hx, ← pow_add]; exact mul_lt_of_lt_one_left w393059 h2
  have w619423 : w (x ^ 2) = N ^ 8 := by rw [map_pow, hx, ← pow_mul]
  have hlhs : w (x ^ 2 + 2 * ((a 0 ^ 4 - a 2 ^ 4) * x)) = N ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [w619423]; exact w740289), w619423]
  have hrhs : w (2 * (a 0 ^ 4 * a 2 ^ 4 - a 1 ^ 4 * a 3 ^ 4 -
      (a 0 ^ 4 * a 0 ^ 4 - a 1 ^ 4 * a 1 ^ 4))) < N ^ 8 := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl (Valuation.map_sub_le _
      (Valuation.map_sub_le _ (h4 0 2) (h4 1 3)) (Valuation.map_sub_le _ (h4 0 0) (h4 1 1)))) ?_
    exact mul_lt_of_lt_one_left w393059 h2
  rw [e] at hlhs
  exact absurd hlhs (ne_of_lt hrhs)

theorem w261652 (w831082 : v667774) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (w374189 : ∀ k, S.w579066 (m768693 D S.δ0 (w021641 k a) 0 ^ 2 +
      (w021641 k a 2 * v132842 D (w021641 k a) 1 3) * (w021641 k a 1 * v132842 D (w021641 k a) 2 3)) <
        f670928 D S.w579066 a ^ 2 * n746359 S.w579066 a ^ 6 ∧
    S.w579066 (m768693 D S.δ0 (w021641 k a) 0 * (w021641 k a 0 ^ 4 - w021641 k a 2 ^ 4) -
      (w021641 k a 0 ^ 4 - w021641 k a 1 ^ 4) * (w021641 k a 2 * v132842 D (w021641 k a) 1 3)) <
        f670928 D S.w579066 a * n746359 S.w579066 a ^ 7)
    (d : S.Dir) (s : Bool)
    (hr : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (1, s)))
    (hc : ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) (1, s)) < 1)
    (w512847 : w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)
    (hPR : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : n746359 S.w579066 a ≠ 0 := by
    intro h0
    have h := Finset.le_sup (f := fun k => S.w579066 (a k)) (Finset.mem_univ 0)
    change S.w579066 (a 0) ≤ n746359 S.w579066 a at h
    rw [h0] at h
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have htd := w085764 (S.w d) a hs.eq hon
  have w264725 := w901138 S a d htd
  have w070265 : n746359 (S.w d) a ≠ 0 := by rw [← htd 0]; simpa using hs.ne 0
  have w311232 : S.w579066 2 < 1 := by have := S.small; exact_mod_cast this
  have hle : ∀ i, S.w579066 (a i) ≤ n746359 S.w579066 a := fun i => le_of_eq (w264725 i)
  have w258759 : ∀ i j, S.w579066 (v132842 D a i j) ≤ f670928 D S.w579066 a * n746359 S.w579066 a ^ 2 := fun i j => by
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hep : f670928 D S.w579066 a ≠ 0 := by
    intro h0
    have := w258759 0 1
    rw [h0, zero_mul] at this
    exact hs.w727026 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm this zero_le))
  have he0 : e ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_mul] at he; exact hep he.1.symm
  have hN2 : S.w579066 (a 0) * S.w579066 (a 0) = n746359 S.w579066 a ^ 2 := by rw [w264725 0, sq]
  have pdiv : ∀ i j k l, S.w579066 (v132842 D a i j / (a k * a l)) ≤ f670928 D S.w579066 a := fun i j k l => by
    rw [map_div₀, map_mul, w264725 k, w264725 l, ← sq, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))]
    exact w258759 i j
  have dl : ∀ i j, S.w579066 (D (a i) / a i - D (a j) / a j) ≤ f670928 D S.w579066 a := fun i j => by
    have e1 : D (a i) / a i - D (a j) / a j = v132842 D a j i / (a j * a i) := by
      unfold v132842; field_simp [hs.ne i, hs.ne j]
    rw [e1]; exact pdiv j i j i
  have w927179 := w906868 S.w579066 a (n746359 S.w579066 a) hN w311232 hle hs.eq h1.2.1
  have w969926 : S.w d (a 1 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) :=
    w771906 S (by rw [h1.2.1]; exact w927179) d
  have w455505 : S.w579066 (a 1 ^ 4 - a 3 ^ 4) = n746359 S.w579066 a ^ 4 := by
    rw [← h1.2.1]; exact Valuation.map_eq_of_sub_lt _ (by rw [h1.2.1]; exact w927179)
  have w791281 : S.w d (a 1 ^ 4 - a 2 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    have e' : a 1 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) := by ring
    rw [e', Valuation.map_sub_eq_of_lt_right _ hPR]
  have w605702 : S.w d (v132842 D a 2 3 / (a 2 * a 3)) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
    rw [← w964168 S a e he 2 3 (by decide) (w264725 2) (w264725 3) d, map_mul,
      w344715 S a hs.eq hN h1.1 2 3 (Or.inr ⟨rfl, rfl⟩) d]
  have hP0 : S.w d (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by
    have : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
      intro h; apply hs.off.1; linear_combination (a 0 ^ 4 + a 1 ^ 4) * h
    simpa using this
  have w221876 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := by
    have : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
      intro h; apply hs.off.2.1; linear_combination (a 0 ^ 4 + a 2 ^ 4) * h
    simpa using this
  have hed : S.w d e ≠ 0 := by simpa using he0
  have w585898 : S.w579066 (a 1 ^ 4 - a 0 ^ 4) = n746359 S.w579066 a ^ 4 := by rw [Valuation.map_sub_swap, h1.1]
  have w327008 : ∀ u v : F, S.w579066 u = n746359 S.w579066 a ^ 4 → S.w579066 v = n746359 S.w579066 a ^ 4 →
      S.w579066 (u * e * v) = f670928 D S.w579066 a := fun u v hu w573381 => by
    rw [map_mul, map_mul, hu, w573381, ← he.1, mul_comm (n746359 S.w579066 a ^ 4), mul_assoc, ← pow_add]
  have hE := w228061 S a z X d s hr hc w512847
  have hgoal : S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 *
        (S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4)) := by
    simp only [map_mul, map_pow, w791281, sq]; ac_rfl
  rw [hgoal]
  cases s with
  | false =>
    have hch : v157470 a (algebraMap K F z) (1, false) = ![a 0, a 2, a 1, a 3] := by
      ext i; fin_cases i <;> rfl
    rw [hch] at hE
    have w926895 : S.w579066 (m768693 D S.δ0 (w021641 1 a) 0 * (a 1 ^ 4 - a 3 ^ 4) -
        (a 1 ^ 4 - a 0 ^ 4) * (a 3 * v132842 D a 0 2)) < f670928 D S.w579066 a * n746359 S.w579066 a ^ 7 := (w374189 1).2
    rw [w376316] at w926895
    have hn := w517948 S.w579066 (n746359 S.w579066 a) (f670928 D S.w579066 a) _ (a 1 ^ 4 - a 3 ^ 4)
      (a 1 ^ 4 - a 0 ^ 4) e (v132842 D a 0 2) (a 0 ^ 8 + a 2 ^ 8)
      (a 2 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 3 ^ 4 + a 1 ^ 4 * a 3 ^ 4) (a 0) (a 2) (a 3) hN w311232 w455505
      w585898 he.1 hep (w264725 0) (w264725 2) (w264725 3) (hs.ne 0) (hs.ne 2) w926895
      (he.2 0 2 (by decide) (w264725 0) (w264725 2)).2 (by linear_combination hs.eq)
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (w213752 S a 2 2)
        (w213752 S a 3 3)) (w213752 S a 1 3))
    have w514489 : lam D ![a 0, a 2, a 1, a 3] = -(v132842 D a 2 3 / (a 2 * a 3)) := by
      unfold lam v132842; simp; ring
    have w848249 : S.w d ((a 0 / a 2) ^ 4 - 1) = S.w d (a 0 ^ 4 - a 2 ^ 4) / n746359 (S.w d) a ^ 4 := by
      have e1 : (a 0 / a 2) ^ 4 - 1 = (a 0 ^ 4 - a 2 ^ 4) / a 2 ^ 4 := by
        field_simp [hs.ne 2]
      rw [e1, map_div₀, map_pow, htd 2]
    have w274997 := w992427 w831082 D S a z hz ![a 0, a 2, a 1, a 3] (hs.ne 0) (hs.ne 2)
      (hs.ne 3) ((a 1 ^ 4 - a 0 ^ 4) * e * (a 1 ^ 4 - a 3 ^ 4)) (w327008 _ _ w585898 w455505) hep hn
      (dl 0 2) (dl 2 3) (by rw [w514489, Valuation.map_neg]; exact pdiv 2 3 2 3) d
      (show S.w d (a 2) = S.w d (a 3) by rw [htd 2, htd 3])
      (show S.w d ((a 0 / a 2) ^ 4 - 1) < 1 by
        rw [w848249, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ w070265))]; exact hon.2.1)
      (show (a 0 / a 2) ^ 8 - 1 ≠ 0 by
        have e1 : (a 0 / a 2) ^ 8 - 1 = (a 0 ^ 8 - a 2 ^ 8) / a 2 ^ 8 := by field_simp [hs.ne 2]
        rw [e1]; exact div_ne_zero (sub_ne_zero.mpr hs.off.2.1) (pow_ne_zero _ (hs.ne 2)))
      (show S.w d ((a 0 / a 2) ^ 4 - 1) * S.w d (lam D ![a 0, a 2, a 1, a 3]) <
          S.w d ((a 1 ^ 4 - a 0 ^ 4) * e * (a 1 ^ 4 - a 3 ^ 4)) by
        rw [w848249, w514489, Valuation.map_neg, w605702, map_mul, map_mul,
          Valuation.map_sub_swap _ (a 1 ^ 4) (a 0 ^ 4), w969926]
        exact w483110 _ _ _ _ w221876 hed hP0 w070265 hon.1)
    rw [w274997, w514489, Valuation.map_neg, w605702, map_mul, map_mul,
      Valuation.map_sub_swap _ (a 1 ^ 4) (a 0 ^ 4), w969926] at hE
    exact hE
  | true =>
    have hch : v157470 a (algebraMap K F z) (1, true) = ![a 1, a 3, a 0, a 2] := by
      ext i; fin_cases i <;> rfl
    rw [hch] at hE
    have w465394 : S.w579066 (m768693 D S.δ0 (w021641 0 a) 0 * (a 0 ^ 4 - a 2 ^ 4) -
        (a 0 ^ 4 - a 1 ^ 4) * (a 2 * v132842 D a 1 3)) < f670928 D S.w579066 a * n746359 S.w579066 a ^ 7 := (w374189 0).2
    rw [w566380] at w465394
    have hn := w517948 S.w579066 (n746359 S.w579066 a) (f670928 D S.w579066 a) _ (a 0 ^ 4 - a 2 ^ 4)
      (a 0 ^ 4 - a 1 ^ 4) e (v132842 D a 1 3) (a 1 ^ 8 + a 3 ^ 8)
      (a 1 ^ 4 * a 1 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 2 ^ 4) (a 1) (a 3) (a 2) hN w311232 h1.2.1
      h1.1 he.1 hep (w264725 1) (w264725 3) (w264725 2) (hs.ne 1) (hs.ne 3) w465394
      (he.2 1 3 (by decide) (w264725 1) (w264725 3)).2 (by linear_combination hs.eq)
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (w213752 S a 1 1)
        (w213752 S a 0 0)) (w213752 S a 0 2))
    have w514489 : lam D ![a 1, a 3, a 0, a 2] = v132842 D a 2 3 / (a 2 * a 3) := by
      unfold lam v132842; simp; ring
    have w848249 : S.w d ((a 1 / a 3) ^ 4 - 1) = S.w d (a 0 ^ 4 - a 2 ^ 4) / n746359 (S.w d) a ^ 4 := by
      have e1 : (a 1 / a 3) ^ 4 - 1 = (a 1 ^ 4 - a 3 ^ 4) / a 3 ^ 4 := by
        field_simp [hs.ne 3]
      rw [e1, map_div₀, map_pow, htd 3, w969926]
    have w274997 := w992427 w831082 D S a z hz ![a 1, a 3, a 0, a 2] (hs.ne 1) (hs.ne 3)
      (hs.ne 2) ((a 0 ^ 4 - a 1 ^ 4) * e * (a 0 ^ 4 - a 2 ^ 4)) (w327008 _ _ h1.1 h1.2.1) hep hn
      (dl 1 3) (dl 3 2) (by rw [w514489]; exact pdiv 2 3 2 3) d
      (show S.w d (a 3) = S.w d (a 2) by rw [htd 3, htd 2])
      (show S.w d ((a 1 / a 3) ^ 4 - 1) < 1 by
        rw [w848249, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ w070265))]; exact hon.2.1)
      (show (a 1 / a 3) ^ 8 - 1 ≠ 0 by
        have e1 : (a 1 / a 3) ^ 8 - 1 = (a 0 ^ 8 - a 2 ^ 8) / a 3 ^ 8 := by
          rw [div_pow, div_sub_one (pow_ne_zero _ (hs.ne 3))]
          congr 1; linear_combination (-1 : F) * hs.eq
        rw [e1]; exact div_ne_zero (sub_ne_zero.mpr hs.off.2.1) (pow_ne_zero _ (hs.ne 3)))
      (show S.w d ((a 1 / a 3) ^ 4 - 1) * S.w d (lam D ![a 1, a 3, a 0, a 2]) <
          S.w d ((a 0 ^ 4 - a 1 ^ 4) * e * (a 0 ^ 4 - a 2 ^ 4)) by
        rw [w848249, w514489, w605702, map_mul, map_mul]
        exact w483110 _ _ _ _ w221876 hed hP0 w070265 hon.1)
    rw [w274997, w514489, w605702, map_mul, map_mul] at hE
    exact hE


theorem w844376 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ¬ ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (hX : X = f670928 D S.w579066 a ^ 2) (hjm : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a)
    (w247376 : ∀ k, w743370 D S.w579066 S.δ0 (w021641 k a) ≤ S.w579066 2 * f670928 D S.w579066 a ^ 2)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (d : S.Dir)
    (s : Bool)
    (hr : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (1, s)))
    (hc : ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) (1, s)) < 1)
    (w512847 : w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (w799734 : w359541 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : n746359 S.w579066 a ≠ 0 := by
    intro h0
    have h := Finset.le_sup (f := fun k => S.w579066 (a k)) (Finset.mem_univ 0)
    change S.w579066 (a 0) ≤ n746359 S.w579066 a at h
    rw [h0] at h
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  exact w966732 S a z X hz hs.eq hN w286148 h1 e he d s w512847 hon
    (fun hPR => w261652 w831082 D S a z X hz hs h1 e he
      (w360384 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO w286148 hX hjm w247376
        (w901138 S a d (w085764 (S.w d) a hs.eq hon)))
      d s hr hc w512847 hon hPR)

theorem w622864 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hon : w (a 0 ^ 4 - a 1 ^ 4) < n746359 w a ^ 4 ∧ w (a 0 ^ 4 - a 2 ^ 4) < n746359 w a ^ 4 ∧
      w (a 1 ^ 4 - a 2 ^ 4) < n746359 w a ^ 4) :
    ∀ i, w (a i) = n746359 w a := by
  have hle : ∀ i, w (a i) ≤ n746359 w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have hlt : ∀ i (n : ℕ), n ≠ 0 → w (a i) ≠ n746359 w a → w (a i ^ n) < n746359 w a ^ n :=
    fun i n hn h => by
      rw [map_pow]
      refine not_le.mp fun hc => h (le_antisymm (hle i) ?_)
      exact (pow_le_pow_iff_left₀ zero_le zero_le hn).mp hc
  have hd : ∀ i j, w (a i) = n746359 w a → w (a j) ≠ n746359 w a →
      w (a i ^ 4 - a j ^ 4) = n746359 w a ^ 4 := fun i j hi hj => by
    have hji : w (a j ^ 4) < w (a i ^ 4) := by
      rw [map_pow w (a i), hi]; exact hlt j 4 (by norm_num) hj
    rw [Valuation.map_sub_eq_of_lt_left _ hji, map_pow, hi]
  have hd' : ∀ i j, w (a i) = n746359 w a → w (a j) ≠ n746359 w a →
      w (a j ^ 4 - a i ^ 4) = n746359 w a ^ 4 := fun i j hi hj => by
    rw [Valuation.map_sub_swap]; exact hd i j hi hj
  obtain ⟨w254759, w574193, h12⟩ := hon
  have c0 : w (a 0) = n746359 w a → w (a 1) = n746359 w a ∧ w (a 2) = n746359 w a := fun h0 =>
    ⟨by_contra fun hc => by rw [hd 0 1 h0 hc] at w254759; exact lt_irrefl _ w254759,
      by_contra fun hc => by rw [hd 0 2 h0 hc] at w574193; exact lt_irrefl _ w574193⟩
  have c1 : w (a 1) = n746359 w a → w (a 0) = n746359 w a := fun h1 =>
    by_contra fun hc => by rw [hd' 1 0 h1 hc] at w254759; exact lt_irrefl _ w254759
  have c2 : w (a 2) = n746359 w a → w (a 0) = n746359 w a := fun h2 =>
    by_contra fun hc => by rw [hd' 2 0 h2 hc] at w574193; exact lt_irrefl _ w574193
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => w (a k))
  have hk' : w (a k) = n746359 w a := hk.symm
  have hN : n746359 w a ≠ 0 := by
    intro h0
    have h4 := w254759
    rw [h0, zero_pow (by norm_num)] at h4
    exact not_lt_zero h4
  by_cases h0 : w (a 0) = n746359 w a
  · obtain ⟨h1, h2⟩ := c0 h0
    have h3 : w (a 3) = n746359 w a := by
      by_contra hc
      have e : a 3 ^ 8 = a 2 ^ 8 - (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4) := by
        linear_combination heq
      have hS : w (a 0 ^ 4 + a 1 ^ 4) ≤ n746359 w a ^ 4 :=
        Valuation.map_add_le _ (by rw [map_pow, h0]) (by rw [map_pow, h1])
      have hpos : 0 < n746359 w a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
      have w740289 : w ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4)) < w (a 2 ^ 8) := by
        rw [map_mul, map_pow, h2, show n746359 w a ^ 8 = n746359 w a ^ 4 * n746359 w a ^ 4 by rw [← pow_add]]
        calc w (a 0 ^ 4 - a 1 ^ 4) * w (a 0 ^ 4 + a 1 ^ 4)
            ≤ w (a 0 ^ 4 - a 1 ^ 4) * n746359 w a ^ 4 := mul_le_mul' le_rfl hS
          _ < n746359 w a ^ 4 * n746359 w a ^ 4 := mul_lt_mul_of_pos_right w254759 hpos
      have w376869 := hlt 3 8 (by norm_num) hc
      rw [e, Valuation.map_sub_eq_of_lt_left _ w740289, map_pow, h2] at w376869
      exact lt_irrefl _ w376869
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · exfalso
    have n1 : w (a 1) ≠ n746359 w a := fun h => h0 (c1 h)
    have w570428 : w (a 2) ≠ n746359 w a := fun h => h0 (c2 h)
    have h3 : w (a 3) = n746359 w a := by
      fin_cases k
      · exact absurd hk' h0
      · exact absurd hk' n1
      · exact absurd hk' w570428
      · exact hk'
    have w830387 : w (a 0 ^ 8) < w (a 3 ^ 8) := by
      rw [map_pow w (a 3), h3]; exact hlt 0 8 (by norm_num) h0
    have hl : w (a 0 ^ 8 + a 3 ^ 8) = n746359 w a ^ 8 := by
      rw [Valuation.map_add_eq_of_lt_right _ w830387, map_pow, h3]
    have hr : w (a 1 ^ 8 + a 2 ^ 8) < n746359 w a ^ 8 :=
      Valuation.map_add_lt _ (hlt 1 8 (by norm_num) n1) (hlt 2 8 (by norm_num) w570428)
    rw [← heq, hl] at hr
    exact lt_irrefl _ hr

theorem w268138 (u p r q N E X : Γ) (hq : min p r ≤ q) (hN : u * q ^ 2 ≤ N)
    (hP : u * p ^ 2 ≤ E) (hR : u * r ^ 2 ≤ E) (h : N * E ≤ X) :
    u ^ 2 * p ^ 2 * r * q ≤ X ∧ u ^ 2 * p * r ^ 2 * q ≤ X := by
  rcases le_total p r with hpr | hpr
  · rw [min_eq_left hpr] at hq
    have hX : u * q ^ 2 * (u * r ^ 2) ≤ X := le_trans (mul_le_mul' hN hR) h
    constructor
    · refine le_trans ?_ hX
      calc u ^ 2 * p ^ 2 * r * q = u * u * (p * p * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (q * r * r * q) := by gcongr
        _ = u * q ^ 2 * (u * r ^ 2) := by simp only [pow_two]; ac_rfl
    · refine le_trans ?_ hX
      calc u ^ 2 * p * r ^ 2 * q = u * u * (p * r * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (q * r * r * q) := by gcongr
        _ = u * q ^ 2 * (u * r ^ 2) := by simp only [pow_two]; ac_rfl
  · rw [min_eq_right hpr] at hq
    have hX : u * q ^ 2 * (u * p ^ 2) ≤ X := le_trans (mul_le_mul' hN hP) h
    constructor
    · refine le_trans ?_ hX
      calc u ^ 2 * p ^ 2 * r * q = u * u * (p * p * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (p * p * q * q) := by gcongr
        _ = u * q ^ 2 * (u * p ^ 2) := by simp only [pow_two]; ac_rfl
    · refine le_trans ?_ hX
      calc u ^ 2 * p * r ^ 2 * q = u * u * (p * r * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (p * p * q * q) := by gcongr
        _ = u * q ^ 2 * (u * p ^ 2) := by simp only [pow_two]; ac_rfl

theorem w750719 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (s : Bool) :
    o153732 D w (v157470 a (algebraMap K F z) (2, s)) =
      max (w (v132842 D a 0 3)) (w (v132842 D a 1 2)) / n746359 w a ^ 2 := by
  have hu : w (algebraMap K F z) = 1 :=
    w243473 w (by rw [← map_pow, hz, map_neg, map_one])
  have h21 : w (v132842 D a 2 1) = w (v132842 D a 1 2) := by
    rw [show v132842 D a 2 1 = -v132842 D a 1 2 by simp only [v132842]; ring, Valuation.map_neg]
  unfold o153732
  rw [(w895975 D w a z hz (2, s)).1]
  cases s
  · have e1 : v132842 D (v157470 a (algebraMap K F z) (2, false)) 0 1 =
        algebraMap K F z * v132842 D a 0 3 := by
      simp [v157470, v992182, w002935, v132842, Derivation.leibniz]; ring
    have e2 : v132842 D (v157470 a (algebraMap K F z) (2, false)) 2 3 =
        algebraMap K F z * v132842 D a 2 1 := by
      simp [v157470, v992182, w002935, v132842, Derivation.leibniz]; ring
    rw [e1, e2, map_mul, map_mul, hu, one_mul, one_mul, h21]
  · have e1 : v132842 D (v157470 a (algebraMap K F z) (2, true)) 0 1 =
        algebraMap K F z * v132842 D a 2 1 := by
      simp [v157470, v992182, w002935, w023256, v132842, Derivation.leibniz]; ring
    have e2 : v132842 D (v157470 a (algebraMap K F z) (2, true)) 2 3 =
        algebraMap K F z * v132842 D a 0 3 := by
      simp [v157470, v992182, w002935, w023256, v132842, Derivation.leibniz]; ring
    rw [e1, e2, map_mul, map_mul, hu, one_mul, one_mul, h21, max_comm]

theorem w205029 (w436837 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a)
    (ht : Top S a (algebraMap K F z) X)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (d : S.Dir) (s : Bool)
    (hr : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (2, s)))
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)
    (hq : min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : n746359 S.w579066 a ≠ 0 := by
    intro h0
    have h' : S.w579066 (a 0) ≤ 0 := by
      rw [← h0]; exact Finset.le_sup (f := fun k => S.w579066 (a k)) (Finset.mem_univ 0)
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h' zero_le))
  have htop := w622864 (S.w d) a hs.eq hon
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, w794563, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    w198284 S.w579066 a w286148
  have w307565 : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have w078273 : k ≠ l := by rcases w794563 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have w964551 : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hL : ∀ x y, x ≠ y → S.w579066 (a x) = n746359 S.w579066 a → S.w579066 (a y) = n746359 S.w579066 a →
      S.w d (v132842 D a x y) / n746359 (S.w d) a ^ 2 = S.w d e * S.w d (a x ^ 8 + a y ^ 8) := by
    intro x y hxy hx hy
    rw [← map_mul, w964168 S a e he x y hxy hx hy d, map_div₀, map_mul, htop x,
      htop y, sq]
  have w596741 : S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 ≤
      o153732 D (S.w d) (v157470 a (algebraMap K F z) (2, s)) := by
    rw [w750719 D (S.w d) a z hz s,
      ← w459395 S a hs.eq hN h1.2.2 m n hmn d, ← hL m n w964551 hm hn,
      div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul' ?_ le_rfl
    rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_right _ _
    · exact le_max_left _ _
  have w864969 : ∀ x y, x ≠ y → S.w579066 (a x) = n746359 S.w579066 a → S.w579066 (a y) = n746359 S.w579066 a →
      S.w d e * S.w d (a x ^ 8 + a y ^ 8) ≤ f670928 D (S.w d) (v157470 a (algebraMap K F z) (2, s)) := by
    intro x y hxy hx hy
    rw [(w895975 D (S.w d) a z hz (2, s)).2, ← hL x y hxy hx hy]
    unfold f670928
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (v132842 D a q.1 q.2))
      (Finset.mem_univ (x, y))) le_rfl
  have hP : S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 ≤
      f670928 D (S.w d) (v157470 a (algebraMap K F z) (2, s)) := by
    rw [← w344715 S a hs.eq hN h1.1 i j hij d]; exact w864969 i j w307565 hi hj
  have hR : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 ≤
      f670928 D (S.w d) (v157470 a (algebraMap K F z) (2, s)) := by
    rw [← w977982 S a hs.eq hN h1.2.1 k l w794563 d]; exact w864969 k l w078273 hk hl
  have w512847 := (w804612 w436837 D S a z X hz hs ht d (2, s) hr).1
  have w713276 : o153732 D (S.w d) (v157470 a (algebraMap K F z) (2, s)) *
      f670928 D (S.w d) (v157470 a (algebraMap K F z) (2, s)) ≤ X := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_trans ?_ w512847)
    unfold w211410
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  obtain ⟨g1, g2⟩ := w268138 _ _ _ _ _ _ X hq w596741 hP hR w713276
  simp only [map_mul, map_pow]
  exact ⟨g1, g2⟩

theorem w392014 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (e : F) (X : Γ)
    (hq : ¬ min (w (a 0 ^ 4 - a 1 ^ 4)) (w (a 0 ^ 4 - a 2 ^ 4)) ≤ w (a 1 ^ 4 - a 2 ^ 4))
    (hG : w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X) :
    w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hlt := lt_min_iff.mp (not_le.mp hq)
  have hsum : a 0 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + (a 1 ^ 4 - a 2 ^ 4) := by ring
  have hpr : w (a 0 ^ 4 - a 2 ^ 4) = w (a 0 ^ 4 - a 1 ^ 4) := by
    rw [hsum, Valuation.map_add_eq_of_lt_left _ hlt.1]
  refine ⟨hG, le_of_eq_of_le ?_ hG⟩
  simp only [map_mul, map_pow, hpr]
  simp only [pow_two]
  ac_rfl

theorem w009004 (w436837 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a)
    (ht : Top S a (algebraMap K F z) X)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (d : S.Dir) (s : Bool)
    (hr : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (2, s)))
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)
    (hH : ¬ min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4) →
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  by_cases hq : min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)
  · exact w205029 w436837 D S a z X hz hs ht w286148 h1 e he d s hr hon hq
  · exact w392014 (S.w d) a e X hq (hH hq)

theorem w189119 (w436837 : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a)
    (ht : Top S a (algebraMap K F z) X) (d : S.Dir) (s : Bool)
    (hr : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (2, s)))
    (hc : ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) (2, s)) < 1) :
    S.w d (w163276 D (S.δ d) (v157470 a (algebraMap K F z) (2, s))) ≤ X := by
  have w512847 := (w804612 w436837 D S a z X hz hs ht d (2, s) hr).1
  have hR := hr
  unfold w022940 at hR
  rw [if_neg hc] at hR
  have hnb : o097893 (S.w d) (v157470 a (algebraMap K F z) (2, s)) <
      e721402 (S.w d) (v157470 a (algebraMap K F z) (2, s)) ^ 8 :=
    lt_of_lt_of_le hR.2.1 (one_le_pow_of_one_le' (not_lt.mp hc) 8)
  refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_trans ?_ w512847)
  unfold w211410
  rw [if_pos hnb]
  exact le_max_right _ _

theorem w523118 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) : v090508 2 S.w579066 (S.δ d) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have A := S.w121116
  have c2 : ((2 : ℕ) : F) = 2 := by norm_num
  have hδ : ∀ g, S.δ d g = S.δ0 g + φ * D g + (S.δ d g - S.δ0 g - φ * D g) := fun g => by ring
  have hr : ∀ g, S.w579066 (S.δ d g - S.δ0 g - φ * D g) ≤ S.w579066 2 * S.w579066 g := hφ
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · rw [c2]
    have A1 := A.add g h
    rw [c2] at A1
    have e : S.δ d (g + h) - S.δ d g - S.δ d h = (S.δ0 (g + h) - S.δ0 g - S.δ0 h) +
        ((S.δ d (g + h) - S.δ0 (g + h) - φ * D (g + h)) -
          (S.δ d g - S.δ0 g - φ * D g) - (S.δ d h - S.δ0 h - φ * D h)) := by
      rw [map_add]; ring
    rw [e]
    refine Valuation.map_add_le _ A1
      (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_)
    · exact le_trans (hr (g + h)) (mul_le_mul' le_rfl (Valuation.map_add _ _ _))
    · exact le_trans (hr g) (mul_le_mul' le_rfl (le_max_left _ _))
    · exact le_trans (hr h) (mul_le_mul' le_rfl (le_max_right _ _))
  · rw [c2]
    have A1 := A.mul g h
    rw [c2] at A1
    have e : S.δ d (g * h) - g * S.δ d h - h * S.δ d g =
        (S.δ0 (g * h) - g * S.δ0 h - h * S.δ0 g) +
        ((S.δ d (g * h) - S.δ0 (g * h) - φ * D (g * h)) -
          g * (S.δ d h - S.δ0 h - φ * D h) - h * (S.δ d g - S.δ0 g - φ * D g)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [e]
    refine Valuation.map_add_le _ A1
      (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_)
    · exact le_trans (hr (g * h)) (le_of_eq (by rw [map_mul]))
    · rw [map_mul]
      calc S.w579066 g * S.w579066 (S.δ d h - S.δ0 h - φ * D h) ≤ S.w579066 g * (S.w579066 2 * S.w579066 h) :=
            mul_le_mul' le_rfl (hr h)
        _ = S.w579066 2 * (S.w579066 g * S.w579066 h) := by rw [mul_left_comm]
    · rw [map_mul]
      calc S.w579066 h * S.w579066 (S.δ d g - S.δ0 g - φ * D g) ≤ S.w579066 h * (S.w579066 2 * S.w579066 g) :=
            mul_le_mul' le_rfl (hr g)
        _ = S.w579066 2 * (S.w579066 g * S.w579066 h) := by rw [mul_left_comm, mul_comm (S.w579066 h)]
  · rw [c2]
    have A1 := A.prime
    rw [c2] at A1
    have hD : D (2 : F) = 0 := by
      rw [show (2 : F) = algebraMap K F 2 from (map_ofNat (algebraMap K F) 2).symm]
      exact D.map_algebraMap 2
    have e : S.δ d 2 - 2 = (S.δ0 2 - 2) + (S.δ d 2 - S.δ0 2 - φ * D 2) := by
      rw [hD]; ring
    rw [e]
    exact Valuation.map_add_le _ A1 (hr 2)


theorem w402120 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (φ g h : F) :
    symbol D (fun x => δ x + φ * D x) g h = symbol D δ g h := by
  unfold symbol
  congr 1
  ring

theorem w856243 {F : Type} [Field F] (w : Valuation F Γ) (t : F)
    (h2 : w 2 < 1) (ht : w t ≤ 1) (hs : w (t ^ 2 - 1) < 1) : w (t - 1) < 1 := by
  have h1 : w (t - 1) ≤ 1 := Valuation.map_sub_le _ ht (le_of_eq (map_one w))
  have e : (t - 1) ^ 2 = (t ^ 2 - 1) - 2 * (t - 1) := by ring
  have hb : w ((t - 1) ^ 2) < 1 := by
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) h2
  by_contra hc
  rw [map_pow] at hb
  exact absurd hb (not_lt.mpr (one_le_pow_of_one_le' (not_lt.mp hc) 2))

theorem w179163 {F : Type} [Field F] (w : Valuation F Γ) (ζ x : F)
    (h2 : w 2 < 1) (hζ : ζ ^ 8 = -1) (hx : w (x ^ 4 - 1) < 1) : w (ζ * x - 1) < 1 := by
  have h4 : w (x ^ 4) = 1 := by
    have e : x ^ 4 = 1 + (x ^ 4 - 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hx), map_one]
  have hx1 : w x = 1 := by
    rw [map_pow] at h4
    rcases lt_trichotomy (w x) 1 with h | h | h
    · exact absurd h4 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd h4 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  have w922698 : w ζ = 1 := by
    have w376869 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
    rcases lt_trichotomy (w ζ) 1 with h | h | h
    · exact absurd w376869 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd w376869 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  have hx2 : w (x ^ 2 - 1) < 1 :=
    w856243 w (x ^ 2) h2 (by rw [map_pow, hx1, one_pow])
      (by rw [← pow_mul]; exact hx)
  have hxx : w (x - 1) < 1 := w856243 w x h2 (le_of_eq hx1) hx2
  have w714430 : w (ζ ^ 8 - 1) < 1 := by
    rw [hζ, show (-1 : F) - 1 = -2 by ring, Valuation.map_neg]; exact h2
  have w188328 : w (ζ ^ 4 - 1) < 1 :=
    w856243 w (ζ ^ 4) h2 (by rw [map_pow, w922698, one_pow])
      (by rw [← pow_mul]; exact w714430)
  have hz2 : w (ζ ^ 2 - 1) < 1 :=
    w856243 w (ζ ^ 2) h2 (by rw [map_pow, w922698, one_pow])
      (by rw [← pow_mul]; exact w188328)
  have w808970 : w (ζ - 1) < 1 := w856243 w ζ h2 (le_of_eq w922698) hz2
  have e : ζ * x - 1 = ζ * (x - 1) + (ζ - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ w808970)
  rw [map_mul, w922698, one_mul]
  exact hxx

theorem w655103 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (B h L g : F) (h2 : (2 : F) ≠ 0) (hh : h ≠ 0) (hg0 : g ≠ 0)
    (w105040 : D g = 8 * B ^ 7 * D B) (hL : D h = L * h) :
    g * L * symbol D δ g h / 2 = L * (L * (B ^ 4 - 1) +
      L * (δ g / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) + 4 * B ^ 8 * symbol D δ B h) := by
  unfold symbol
  rw [w105040, hL]
  field_simp
  ring

theorem w873012 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (w339700 : D ζ = 0) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (w713276 : ∀ i, a i ≠ 0)
    (hbe : a 0 ^ 8 + a 3 ^ 8 ≠ 0) (htwo : (2 : F) ≠ 0) :
    w163276 D δ (v157470 a ζ (2, false)) = (a 1 / a 3) ^ 4 * ((v132842 D a 1 3 / (a 1 * a 3)) *
      ((v132842 D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
        (v132842 D a 1 3 / (a 1 * a 3)) * (δ ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
          4 * (ζ * a 2 / a 1) ^ 7 * δ (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
        4 * (ζ * a 2 / a 1) ^ 8 * symbol D δ (ζ * a 2 / a 1) (a 3 / a 1))) := by
  have w396909 : ζ ≠ 0 := by
    intro h0; rw [h0] at hζ; norm_num at hζ
  have h0 := w713276 0
  have h1 := w713276 1
  have h2 := w713276 2
  have h3 := w713276 3
  have hc : v157470 a ζ (2, false) = ![a 0, ζ * a 3, a 2, ζ * a 1] := by
    funext i; fin_cases i <;> simp [v157470, v992182, w002935]
  have hg : (a 0 ^ 8 - (ζ * a 3) ^ 8) / (ζ * a 1) ^ 8 = (ζ * a 2 / a 1) ^ 8 - 1 := by
    field_simp
    rw [hζ]
    linear_combination heq
  have hh : ζ * a 3 / (ζ * a 1) = a 3 / a 1 := by field_simp
  have hg0 : (ζ * a 2 / a 1) ^ 8 - 1 ≠ 0 := by
    rw [← hg]
    refine div_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero w396909 h1))
    rw [mul_pow, hζ]
    intro hc0; apply hbe; linear_combination hc0
  have hB : ζ * a 2 / a 1 ≠ 0 := div_ne_zero (mul_ne_zero w396909 h2) h1
  have w105040 : D ((ζ * a 2 / a 1) ^ 8 - 1) =
      8 * (ζ * a 2 / a 1) ^ 7 * D (ζ * a 2 / a 1) := by
    rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
    simp only [nsmul_eq_mul, smul_eq_mul, sub_zero]
    push_cast
    ring
  have hL : D (a 3 / a 1) = (v132842 D a 1 3 / (a 1 * a 3)) * (a 3 / a 1) := by
    rw [Derivation.leibniz_div]
    simp only [v132842, smul_eq_mul]
    field_simp
  have hs := w655103 D δ (ζ * a 2 / a 1) (a 3 / a 1)
    (v132842 D a 1 3 / (a 1 * a 3)) _ htwo (div_ne_zero h3 h1) hg0 w105040 hL
  rw [← hs, hc]
  simp only [w163276, v641011, lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_three, Matrix.tail_cons]
  rw [hg, hh]
  have w618899 : v132842 D ![a 0, ζ * a 3, a 2, ζ * a 1] 3 1 = ζ ^ 2 * v132842 D a 1 3 := by
    simp [v132842, Derivation.leibniz, w339700]
    ring
  rw [w618899]
  generalize symbol D δ ((ζ * a 2 / a 1) ^ 8 - 1) (a 3 / a 1) = S
  field_simp
  rw [hζ]
  linear_combination (v132842 D a 1 3 * S) * heq

theorem w877371 (w831082 : v667774) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ - ζ ^ 5) ≤ w 2 := by
  have htwo : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have w922698 : w ζ = 1 := by
    have w376869 : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
    rcases lt_trichotomy (w ζ) 1 with h | h | h
    · exact absurd w376869 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd w376869 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  have hN : n746359 w ![1, 0, 0, ζ] = 1 := by
    unfold n746359
    refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
    · fin_cases i <;> simp [w922698]
    · have := Finset.le_sup (f := fun i => w (![1, 0, 0, ζ] i)) (Finset.mem_univ 0)
      simpa using this
  obtain ⟨hA, -⟩ := w831082 K F w δ h2 hap
  have hT := hA ![1, 0, 0, ζ] (by simp [hζ])
  simp only [hN, one_pow, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] at hT
  have w110546 : w (δ 1) ≤ w 2 := by
    have m := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at m
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at m
    push_cast at m
    exact m
  have w336380 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' (le_of_lt h2) (le_of_lt h2)
  set T := 4 * (1 * δ 1 + ζ ^ 7 * δ ζ - 0 ^ 7 * δ 0 - 0 ^ 7 * δ 0) +
    (1 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4) ^ 2 / 2 with w954161
  have e : 4 * δ ζ - ζ ^ 5 = -ζ * T + 4 * ζ * δ 1 := by
    rw [w954161]
    field_simp
    linear_combination (8 * δ ζ + ζ) * hζ
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, Valuation.map_neg, w922698, one_mul]
    exact hT
  · rw [map_mul, map_mul, w922698, mul_one]
    calc w 4 * w (δ 1) ≤ 1 * w 2 := mul_le_mul' w336380 w110546
      _ = w 2 := one_mul _

theorem w053015 {F : Type} [Field F] (w : Valuation F Γ) (u v : F)
    (h2 : w 2 < 1) (h : w (u ^ 2 - v ^ 2) < w v ^ 2) : w (u - v) < w v := by
  by_contra hc
  have hc' : w v ≤ w (u - v) := not_lt.mp hc
  have w961853 : w v ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at h
    exact not_lt_zero h
  have hpos : 0 < w (u - v) := lt_of_lt_of_le (zero_lt_iff.mpr w961853) hc'
  have e : (u - v) ^ 2 = (u ^ 2 - v ^ 2) - 2 * v * (u - v) := by ring
  have h1 : w (u ^ 2 - v ^ 2) < w (u - v) ^ 2 := lt_of_lt_of_le h (pow_le_pow_left' hc' 2)
  have h3 : w (2 * v * (u - v)) < w (u - v) ^ 2 := by
    rw [map_mul, map_mul, pow_two]
    have h4 : w 2 * w (u - v) < w (u - v) := mul_lt_of_lt_one_left hpos h2
    calc w 2 * w v * w (u - v) ≤ w 2 * w (u - v) * w (u - v) :=
          mul_le_mul' (mul_le_mul' le_rfl hc') le_rfl
      _ < w (u - v) * w (u - v) := mul_lt_mul_of_pos_right h4 hpos
  have h5 := Valuation.map_sub w (u ^ 2 - v ^ 2) (2 * v * (u - v))
  rw [← e, map_pow] at h5
  exact lt_irrefl _ (lt_of_le_of_lt h5 (max_lt h1 h3))

theorem w428609 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : Fin 4 → F) :
    v015178 D a b 0 = b 1 * v132842 D a 2 3 - b 2 * v132842 D a 1 3 + b 3 * v132842 D a 1 2 := by
  unfold v015178 v132842
  rw [Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem w985507 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0)
    (h3 : a 3 ≠ 0) :
    symbol D δ (a 2 / a 1) (a 3 / a 1) + v015178 D a (δ ∘ a) 0 / (a 1 * a 2 * a 3) =
      ((δ (a 3) - a 3 / a 1 * δ (a 1) - a 1 * δ (a 3 / a 1)) * v132842 D a 1 2 -
        (δ (a 2) - a 2 / a 1 * δ (a 1) - a 1 * δ (a 2 / a 1)) * v132842 D a 1 3) /
        (a 1 * a 2 * a 3) := by
  rw [w428609]
  unfold symbol
  simp only [Function.comp, v132842]
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem w968806 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (a : Fin 4 → F) (N T : Γ)
    (hN : ∀ i, S.w579066 (a i) = N) (w595136 : N ≠ 0) (w404670 : T ≠ 0)
    (w618899 : ∀ i j, S.w579066 (v132842 D a i j) ≤ T * N ^ 2) :
    S.w579066 (4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) +
      m768693 D S.δ0 a 0 / (a 1 * a 2 * a 3)) < T := by
  have c2 : ((2 : ℕ) : F) = 2 := by norm_num
  have ha : ∀ i, a i ≠ 0 := fun i h0 => w595136 (by rw [← hN i, h0, map_zero])
  have h1 := ha 1
  have h2 := ha 2
  have h3 := ha 3
  obtain ⟨φ, hφ⟩ := S.compat d
  have A := w523118 S d
  have key : 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) + m768693 D S.δ0 a 0 / (a 1 * a 2 * a 3) =
      4 * (((S.δ d (a 3) - a 3 / a 1 * S.δ d (a 1) - a 1 * S.δ d (a 3 / a 1)) * v132842 D a 1 2 -
        (S.δ d (a 2) - a 2 / a 1 * S.δ d (a 1) - a 1 * S.δ d (a 2 / a 1)) * v132842 D a 1 3) -
        ((S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * v132842 D a 2 3 -
          (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * v132842 D a 1 3 +
          (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * v132842 D a 1 2)) / (a 1 * a 2 * a 3) := by
    have hs := w985507 D (S.δ d) a h1 h2 h3
    rw [w428609] at hs
    have e1 := eq_sub_of_add_eq hs
    unfold m768693
    rw [w428609, e1]
    simp only [Function.comp, v132842]
    field_simp
    ring
  have w503105 : S.w579066 2 < 1 := by
    have := S.small
    rwa [c2] at this
  have hq : ∀ i, S.w579066 (a i / a 1) = 1 := fun i => by rw [map_div₀, hN, hN, div_self w595136]
  have hex : ∀ i, S.w579066 (S.δ d (a i) - a i / a 1 * S.δ d (a 1) - a 1 * S.δ d (a i / a 1)) ≤
      S.w579066 2 * N := fun i => by
    have m := A.mul (a i / a 1) (a 1)
    rw [div_mul_cancel₀ _ h1, c2, hq i, hN 1, one_mul] at m
    exact m
  have hE : ∀ k, S.w579066 (S.δ d (a k) - S.δ0 (a k) - φ * D (a k)) ≤ S.w579066 2 * N := fun k => by
    have m := hφ (a k)
    rwa [c2, hN k] at m
  have hp : ∀ (u : F) i j, S.w579066 u ≤ S.w579066 2 * N →
      S.w579066 (u * v132842 D a i j) ≤ S.w579066 2 * N * (T * N ^ 2) := fun u i j hu => by
    rw [map_mul]
    exact mul_le_mul' hu (w618899 i j)
  have hB := Valuation.map_sub_le _
    (Valuation.map_sub_le _ (hp _ 1 2 (hex 3)) (hp _ 1 3 (hex 2)))
    (Valuation.map_add_le _ (Valuation.map_sub_le _ (hp _ 2 3 (hE 1)) (hp _ 1 3 (hE 2)))
      (hp _ 1 2 (hE 3)))
  have h4 : S.w579066 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' w503105.le w503105.le
  have w360284 : N * N * N ≠ 0 := mul_ne_zero (mul_ne_zero w595136 w595136) w595136
  rw [key, map_div₀, map_mul, map_mul, map_mul, hN 1, hN 2, hN 3]
  calc _ ≤ 1 * (S.w579066 2 * N * (T * N ^ 2)) / (N * N * N) := by
        rw [div_eq_mul_inv _ (N * N * N), div_eq_mul_inv _ (N * N * N)]
        exact mul_le_mul' (mul_le_mul' h4 hB) le_rfl
    _ = S.w579066 2 * T := by
        rw [one_mul, div_eq_mul_inv, show S.w579066 2 * N * (T * N ^ 2) = S.w579066 2 * T * (N * N * N) by
          simp only [pow_two]; ac_rfl, mul_inv_cancel_right₀ w360284]
    _ < T := mul_lt_of_lt_one_left (zero_lt_iff.mpr w404670) w503105

theorem w907863 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (a : Fin 4 → F) (e : F) (N T : Γ)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : ∀ i, S.w579066 (a i) = N) (w595136 : N ≠ 0) (hT : S.w579066 e * N ^ 8 = T) (w404670 : T ≠ 0)
    (w618899 : ∀ i j, S.w579066 (v132842 D a i j) ≤ T * N ^ 2)
    (h13 : S.w579066 (v132842 D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) < T)
    (h23 : S.w579066 (v132842 D a 2 3 / (a 2 * a 3) - e * (a 2 ^ 8 + a 3 ^ 8)) < T)
    (hm : S.w579066 (m768693 D S.δ0 a 0) ≤ T * N ^ 3)
    (w247376 : S.w579066 (m768693 D S.δ0 a 0 ^ 2 + a 1 * a 2 * v132842 D a 1 3 * v132842 D a 2 3) ≤
      S.w579066 2 * T ^ 2 * N ^ 6) :
    S.w579066 ((v132842 D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) ^ 2 -
      (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2) < T ^ 2 := by
  have h2 : S.w579066 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < T := zero_lt_iff.mpr w404670
  have w291740 : 0 < N := zero_lt_iff.mpr w595136
  have w713276 : ∀ i, a i ≠ 0 := fun i h0 => w595136 (by rw [← hN i, h0, map_zero])
  have hs := w968806 S d a N T hN w595136 w404670 w618899
  have hsub : ∀ x y : F, ∀ g : Γ, S.w579066 x < g → S.w579066 y < g → S.w579066 (x - y) < g :=
    fun x y g hx hy => by
      rw [sub_eq_add_neg]; exact Valuation.map_add_lt _ hx (by rwa [Valuation.map_neg])
  have hml : ∀ x y : F, S.w579066 x ≤ T → S.w579066 y < T → S.w579066 (x * y) < T ^ 2 := fun x y hx hy => by
    rw [map_mul, sq]
    calc S.w579066 x * S.w579066 y ≤ T * S.w579066 y := mul_le_mul' hx le_rfl
      _ < T * T := mul_lt_mul_of_pos_left hy hpos
  have w670618 : ∀ x y : F, S.w579066 x < T → S.w579066 y ≤ T → S.w579066 (x * y) < T ^ 2 := fun x y hx hy => by
    rw [mul_comm]; exact hml y x hy hx
  have hp : ∀ i (k : ℕ), S.w579066 (a i ^ k) = N ^ k := fun i k => by rw [map_pow, hN]
  have hU : ∀ i j, S.w579066 (a i ^ 8 + a j ^ 8) ≤ N ^ 8 := fun i j =>
    Valuation.map_add_le _ (le_of_eq (hp i 8)) (le_of_eq (hp j 8))
  have heU : ∀ i j, S.w579066 (e * (a i ^ 8 + a j ^ 8)) ≤ T := fun i j => by
    rw [map_mul, ← hT]; exact mul_le_mul' le_rfl (hU i j)
  have hL : S.w579066 (v132842 D a 1 3 / (a 1 * a 3)) ≤ T := by
    have e1 : v132842 D a 1 3 / (a 1 * a 3) = e * (a 1 ^ 8 + a 3 ^ 8) +
        (v132842 D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) := by ring
    rw [e1]; exact Valuation.map_add_le _ (heU 1 3) (le_of_lt h13)
  have w425072 : S.w579066 (v132842 D a 2 3 / (a 2 * a 3)) ≤ T := by
    have e1 : v132842 D a 2 3 / (a 2 * a 3) = e * (a 2 ^ 8 + a 3 ^ 8) +
        (v132842 D a 2 3 / (a 2 * a 3) - e * (a 2 ^ 8 + a 3 ^ 8)) := by ring
    rw [e1]; exact Valuation.map_add_le _ (heU 2 3) (le_of_lt h23)
  have w360284 : S.w579066 (a 1 * a 2 * a 3) = N ^ 3 := by
    rw [map_mul, map_mul, hN, hN, hN, pow_succ, pow_two]
  have w646646 : S.w579066 (m768693 D S.δ0 a 0 / (a 1 * a 2 * a 3)) ≤ T := by
    rw [map_div₀, w360284]
    exact (div_le_iff₀ (pow_pos w291740 3)).mpr hm
  have hn : S.w579066 ((m768693 D S.δ0 a 0 / (a 1 * a 2 * a 3)) ^ 2 +
      v132842 D a 1 3 / (a 1 * a 3) * (v132842 D a 2 3 / (a 2 * a 3))) ≤ S.w579066 2 * T ^ 2 := by
    have e1 : (m768693 D S.δ0 a 0 / (a 1 * a 2 * a 3)) ^ 2 +
        v132842 D a 1 3 / (a 1 * a 3) * (v132842 D a 2 3 / (a 2 * a 3)) =
        (m768693 D S.δ0 a 0 ^ 2 + a 1 * a 2 * v132842 D a 1 3 * v132842 D a 2 3) / (a 1 * a 2 * a 3) ^ 2 := by
      have := w713276 1; have := w713276 2; have := w713276 3
      field_simp
    rw [e1, map_div₀, map_pow, w360284, ← pow_mul]
    exact (div_le_iff₀ (pow_pos w291740 _)).mpr w247376
  have h4 : ∀ i j, S.w579066 (a i ^ 4 - a j ^ 4) ≤ N ^ 4 := fun i j =>
    Valuation.map_sub_le _ (le_of_eq (hp i 4)) (le_of_eq (hp j 4))
  have w360717 : ∀ i j, S.w579066 (a i ^ 4 * a j ^ 4) ≤ N ^ 8 := fun i j => by
    rw [map_mul, hp, hp, ← pow_add]
  have hc1 : S.w579066 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ N ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (le_of_eq (hp 1 8)) (le_of_eq (hp 0 8)))
      (w360717 0 2)
  have w009678 : S.w579066 (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (w360717 1 2) (le_of_eq (hp 2 8))
  have hsq : ∀ i j, S.w579066 ((a i ^ 4 - a j ^ 4) ^ 2) ≤ N ^ 8 := fun i j => by
    rw [map_pow, show (8 : ℕ) = 4 * 2 from rfl, pow_mul]
    exact pow_le_pow_left' (h4 i j) 2
  have h21 : S.w579066 2 ≤ 1 := le_of_lt h2
  have hc : S.w579066 ((a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) ^ 2 +
      (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 +
      2 * (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8)) ≤ N ^ 16 := by
    have w301197 : N ^ 16 = N ^ 8 * N ^ 8 := by rw [← pow_add]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
    · rw [map_mul, w301197]; exact mul_le_mul' hc1 (hsq 1 2)
    · rw [map_mul, w301197]; exact mul_le_mul' w009678 (hsq 0 2)
    · rw [map_mul, map_mul, w301197]
      calc S.w579066 2 * S.w579066 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) *
            S.w579066 (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) ≤ 1 * N ^ 8 * N ^ 8 :=
            mul_le_mul' (mul_le_mul' h21 hc1) w009678
        _ = N ^ 8 * N ^ 8 := by rw [one_mul]
  set L := v132842 D a 1 3 / (a 1 * a 3) with w842274
  set l23 := v132842 D a 2 3 / (a 2 * a 3) with w893360
  set M0 := m768693 D S.δ0 a 0 / (a 1 * a 2 * a 3) with w713291
  set w419095 := 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) with hsy
  set c : F := (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) ^ 2 +
      (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 +
      2 * (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) with w839225
  have key : (L + w419095) ^ 2 - (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2 =
      e ^ 2 * (2 * c) + e * (a 1 ^ 8 + a 3 ^ 8) * ((L - e * (a 1 ^ 8 + a 3 ^ 8)) -
        (l23 - e * (a 2 ^ 8 + a 3 ^ 8))) +
      (L - e * (a 1 ^ 8 + a 3 ^ 8)) * (L - l23) + (M0 ^ 2 + L * l23) + (-(2 * L * M0)) +
      (w419095 + M0) * (2 * (L - M0) + (w419095 + M0)) := by
    rw [w839225]
    linear_combination (e ^ 2 * (a 1 ^ 8 - a 2 ^ 8)) * heq
  rw [key]
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_) ?_) ?_
  · rw [map_mul, map_mul, map_pow]
    calc S.w579066 e ^ 2 * (S.w579066 2 * S.w579066 c) ≤ S.w579066 e ^ 2 * (S.w579066 2 * N ^ 16) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hc)
      _ = S.w579066 2 * (S.w579066 e * N ^ 8) ^ 2 := by
          rw [mul_pow, ← pow_mul, show 8 * 2 = 16 from rfl, mul_left_comm]
      _ = S.w579066 2 * T ^ 2 := by rw [hT]
      _ < T ^ 2 := mul_lt_of_lt_one_left (pow_pos hpos 2) h2
  · exact hml _ _ (heU 1 3) (hsub _ _ _ h13 h23)
  · exact w670618 _ _ h13 (Valuation.map_sub_le _ hL w425072)
  · exact lt_of_le_of_lt hn (mul_lt_of_lt_one_left (pow_pos hpos 2) h2)
  · rw [Valuation.map_neg, map_mul, map_mul, sq]
    calc S.w579066 2 * S.w579066 L * S.w579066 M0 ≤ S.w579066 2 * T * T := mul_le_mul' (mul_le_mul' le_rfl hL) w646646
      _ = S.w579066 2 * (T * T) := mul_assoc _ _ _
      _ < T * T := mul_lt_of_lt_one_left (mul_pos hpos hpos) h2
  · refine w670618 _ _ hs (Valuation.map_add_le _ ?_ (le_of_lt hs))
    rw [map_mul]
    calc S.w579066 2 * S.w579066 (L - M0) ≤ 1 * T := mul_le_mul' h21 (Valuation.map_sub_le _ hL w646646)
      _ = T := one_mul _

theorem w687968 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ≠ 0) (w339700 : D ζ = 0)
    (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0) (h3 : a 3 ≠ 0) :
    symbol D δ (ζ * a 2 / a 1) (a 3 / a 1) - symbol D δ (a 2 / a 1) (a 3 / a 1) =
      (δ (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - δ (a 2 / a 1) / (a 2 / a 1)) *
        (v132842 D a 1 3 / (a 1 * a 3)) := by
  unfold symbol
  have hB : D (ζ * a 2 / a 1) = ζ * D (a 2 / a 1) := by
    rw [mul_div_assoc, Derivation.leibniz, w339700, smul_eq_mul, smul_eq_mul]
    ring
  have hh : D (a 3 / a 1) = v132842 D a 1 3 / (a 1 * a 3) * (a 3 / a 1) := by
    rw [Derivation.leibniz_div]
    simp only [v132842, smul_eq_mul]
    field_simp
  rw [hB, hh]
  field_simp
  ring

theorem w710316 (w831082 : v667774) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (e : F) (N T w982008 : Γ)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (w713276 : ∀ i, a i ≠ 0)
    (hbe : a 0 ^ 8 + a 3 ^ 8 ≠ 0)
    (hN : ∀ i, S.w579066 (a i) = N) (w595136 : N ≠ 0) (hT : S.w579066 e * N ^ 8 = T) (w404670 : T ≠ 0)
    (w618899 : ∀ i j, S.w579066 (v132842 D a i j) ≤ T * N ^ 2)
    (h13 : S.w579066 (v132842 D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) < T)
    (hu2 : S.w579066 ((v132842 D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) ^ 2 -
      (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2) < T ^ 2)
    (hR : S.w579066 (a 0 ^ 4 - a 2 ^ 4) = N ^ 4) (hQ : S.w579066 (a 1 ^ 4 - a 2 ^ 4) = N ^ 4)
    (hd : ∀ i, S.w d (a i) = w982008) (w528665 : S.w d (a 0 ^ 4 - a 2 ^ 4) < w982008 ^ 4)
    (w308868 : S.w d (a 1 ^ 4 - a 2 ^ 4) < w982008 ^ 4) :
    S.w d (w163276 D (S.δ d) (v157470 a (algebraMap K F z) (2, false))) =
      S.w d (e ^ 2 * (a 0 ^ 4 - a 2 ^ 4) ^ 3 * (a 1 ^ 4 - a 2 ^ 4)) := by
  have w321604 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have w339700 : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have htwo : (2 : F) ≠ 0 := by
    have e2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e2]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  rw [w873012 D (S.δ d) a _ w321604 w339700 heq w713276 hbe htwo]
  generalize algebraMap K F z = ζ at w321604 w339700 ⊢
  have w396909 : ζ ≠ 0 := by
    intro h0
    rw [h0] at w321604
    norm_num at w321604
  have h0 := w713276 0
  have h1 := w713276 1
  have h2 := w713276 2
  have h3 := w713276 3
  have w682118 : S.w d 2 < 1 := w077480 S d
  have w739633 : S.w579066 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have w113289 : S.w d 4 ≤ S.w d 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_of_le_one_left' (le_of_lt w682118)
  have w300900 : S.w d ζ = 1 := w243473 (S.w d) w321604
  have w313521 : S.w579066 ζ = 1 := w243473 S.w579066 w321604
  have w098522 : w982008 ≠ 0 := by
    rw [← hd 1]
    exact (Valuation.ne_zero_iff _).mpr h1
  have w188328 : S.w579066 (ζ ^ 4 - 1) < 1 := by
    have w714430 : S.w579066 ((ζ ^ 4) ^ 2 - 1) < 1 := by
      rw [← pow_mul, w321604, show (-1 : F) - 1 = -2 by ring, Valuation.map_neg]
      exact w739633
    exact w856243 S.w579066 (ζ ^ 4) w739633 (by rw [map_pow, w313521, one_pow]) w714430
  have w735590 : (0 : Γ) < T := zero_lt_iff.mpr w404670
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hT
    exact w404670 hT.symm
  have w221876 : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    rw [h, map_zero] at hR
    exact pow_ne_zero 4 w595136 hR.symm
  have w307765 : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    rw [h, map_zero] at hQ
    exact pow_ne_zero 4 w595136 hQ.symm
  have w961853 : S.w579066 (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) = T := by
    rw [map_mul, map_mul, hR, hQ, ← hT, mul_assoc, ← pow_add]
  have w598398 : (0 : Γ) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (mul_ne_zero (mul_ne_zero he0 w221876) w307765))
  have hu : S.w d (v132842 D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) =
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine w771906 S ?_ d
    refine w053015 S.w579066 _ _ w739633 ?_
    rw [w961853]
    exact hu2
  have w989588 : S.w579066 (a 1 ^ 8 + a 3 ^ 8) ≤ N ^ 8 :=
    Valuation.map_add_le _ (le_of_eq (by rw [map_pow, hN])) (le_of_eq (by rw [map_pow, hN]))
  have w262360 : S.w579066 (v132842 D a 1 3 / (a 1 * a 3)) ≤ T := by
    have e1 : v132842 D a 1 3 / (a 1 * a 3) = (v132842 D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) +
        e * (a 1 ^ 8 + a 3 ^ 8) := by ring
    rw [e1]
    refine Valuation.map_add_le _ (le_of_lt h13) ?_
    rw [map_mul, ← hT]
    exact mul_le_mul' le_rfl w989588
  have w980278 : S.w d (v132842 D a 1 3 / (a 1 * a 3)) = S.w d (e * (a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
    refine w771906 S ?_ d
    have w043364 : S.w579066 (e * (a 0 ^ 4 - a 2 ^ 4) ^ 2) = T := by
      rw [map_mul, map_pow, hR, ← pow_mul, ← hT]
    rw [w043364]
    have e1 : v132842 D a 1 3 / (a 1 * a 3) - e * (a 0 ^ 4 - a 2 ^ 4) ^ 2 =
        (v132842 D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) +
          e * (2 * (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4)) := by
      linear_combination e * heq
    rw [e1]
    refine Valuation.map_add_lt _ h13 ?_
    have hc : S.w579066 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ N ^ 8 :=
      Valuation.map_add_le _ (Valuation.map_sub_le _ (le_of_eq (by rw [map_pow, hN]))
        (le_of_eq (by rw [map_pow, hN])))
        (le_of_eq (by rw [map_mul, map_pow, map_pow, hN, hN, ← pow_add]))
    rw [map_mul, map_mul]
    calc S.w579066 e * (S.w579066 2 * S.w579066 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4))
        = S.w579066 2 * (S.w579066 e * S.w579066 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4)) := mul_left_comm _ _ _
      _ ≤ S.w579066 2 * (S.w579066 e * N ^ 8) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hc)
      _ < T := by rw [hT]; exact mul_lt_of_lt_one_left w735590 w739633
  have w640264 : S.w d (2 * (v132842 D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine w603848 S ?_ d
    rw [w961853, map_mul]
    calc S.w579066 2 * S.w579066 (v132842 D a 1 3 / (a 1 * a 3)) ≤ S.w579066 2 * T := mul_le_mul' le_rfl w262360
      _ < T := mul_lt_of_lt_one_left w735590 w739633
  have w901455 : S.w d ((ζ ^ 4 - 1) * (v132842 D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine w603848 S ?_ d
    rw [w961853, map_mul]
    calc S.w579066 (ζ ^ 4 - 1) * S.w579066 (v132842 D a 1 3 / (a 1 * a 3)) ≤ S.w579066 (ζ ^ 4 - 1) * T :=
          mul_le_mul' le_rfl w262360
      _ < T := mul_lt_of_lt_one_left w735590 w188328
  have w387345 : ∀ g : F, S.w d g < w982008 ^ 4 → S.w d (g / a 1 ^ 4) < 1 := fun g hg => by
    rw [map_div₀, map_pow, hd 1]
    exact (div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero 4 w098522))).mpr hg
  have hRs := w387345 _ w528665
  have hQs := w387345 _ w308868
  have w500740 : S.w d (ζ * a 2 / a 1) = 1 := by
    rw [map_div₀, map_mul, w300900, hd, hd, one_mul, div_self w098522]
  have w263956 : ∀ t : F, S.w d t < 1 → S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) * t) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := fun t ht => by
    rw [map_mul]
    exact mul_lt_of_lt_one_right w598398 ht
  have hq4 : S.w d ((ζ * a 2 / a 1) ^ 4 - 1) =
      S.w d (-(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
    refine w771906 S ?_ d
    have e1 : (ζ * a 2 / a 1) ^ 4 - 1 - -(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) = ζ ^ 4 - 1 := by
      field_simp
      ring
    rw [e1, map_mul, Valuation.map_neg, map_pow, w313521, one_pow, one_mul, map_div₀, hQ, map_pow,
      hN, div_self (pow_ne_zero 4 w595136)]
    exact w188328
  have w857782 : S.w d ((v132842 D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1)) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, w980278, hq4, ← map_mul]
    have e1 : e * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (-(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) =
        e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) *
          (-(ζ ^ 4) * ((a 0 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
      ring
    rw [e1]
    refine w263956 _ ?_
    rw [map_mul, Valuation.map_neg, map_pow, w300900, one_pow, one_mul]
    exact hRs
  have w501123 : S.w d ((a 2 / a 1) ^ 4 - 1) < 1 := by
    have e1 : (a 2 / a 1) ^ 4 - 1 = -((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) := by
      field_simp
      ring
    rw [e1, Valuation.map_neg]
    exact hQs
  have w109975 : S.w d (ζ * a 2 / a 1 - 1) < 1 := by
    rw [mul_div_assoc]
    exact w179163 (S.w d) ζ (a 2 / a 1) w682118 w321604 w501123
  have hE := (w831082 K F (S.w d) (S.δ d) w682118 (S.ap d)).2 (ζ * a 2 / a 1) w109975
  have w720522 : S.w d ((ζ * a 2 / a 1) ^ 8 - 1) = S.w d (((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2) := by
    refine w771906 S ?_ d
    have e1 : (ζ * a 2 / a 1) ^ 8 - 1 - ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2 =
        2 * (-(a 1 ^ 8 + a 2 ^ 8 - a 1 ^ 4 * a 2 ^ 4) / a 1 ^ 8) := by
      rw [div_pow, mul_pow, w321604]
      field_simp
      ring
    have hg : S.w579066 (((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2) = 1 := by
      rw [map_pow, map_div₀, hQ, map_pow, hN, div_self (pow_ne_zero 4 w595136), one_pow]
    rw [e1, hg, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' ?_) w739633
    rw [map_div₀, Valuation.map_neg, map_pow, hN]
    refine (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 8 w595136))).mpr ?_
    exact Valuation.map_sub_le _ (Valuation.map_add_le _ (le_of_eq (by rw [map_pow, hN]))
      (le_of_eq (by rw [map_pow, hN])))
      (le_of_eq (by rw [map_mul, map_pow, map_pow, hN, hN, ← pow_add]))
  have hM1 : S.w d (2 * ((ζ * a 2 / a 1) ^ 2 - 1)) ≤ S.w d 2 := by
    rw [map_mul]
    refine mul_le_of_le_one_right' (Valuation.map_sub_le _ ?_ (le_of_eq (map_one _)))
    rw [map_pow, w500740, one_pow]
  have hL2 : S.w d (v132842 D a 1 3 / (a 1 * a 3)) * S.w d 2 <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [mul_comm, ← map_mul]
    exact w640264
  have hM3 : S.w d (v132842 D a 1 3 / (a 1 * a 3)) * S.w d ((ζ * a 2 / a 1) ^ 8 - 1) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [w980278, w720522, ← map_mul]
    have e1 : e * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2 =
        e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) *
          ((a 0 ^ 4 - a 2 ^ 4) / a 1 ^ 4 * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
      ring
    rw [e1]
    refine w263956 _ ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (le_of_lt hQs)) hRs
  have w944431 : S.w d ((v132842 D a 1 3 / (a 1 * a 3)) *
      (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 - 4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) -
        ((ζ * a 2 / a 1) ^ 4 - 1))) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl hE) ?_
    rcases max_cases (S.w d (2 * ((ζ * a 2 / a 1) ^ 2 - 1)))
        (max (S.w d 4) (S.w d ((ζ * a 2 / a 1) ^ 8 - 1))) with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hm]
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl hM1) hL2
    · rcases max_cases (S.w d 4) (S.w d ((ζ * a 2 / a 1) ^ 8 - 1)) with ⟨hm', -⟩ | ⟨hm', -⟩ <;>
        rw [hm']
      · exact lt_of_le_of_lt (mul_le_mul' le_rfl w113289) hL2
      · exact hM3
  have hc : S.w d (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
      ζ ^ 4) ≤ S.w d 2 := by
    rw [mul_div_assoc ζ (a 2)]
    have A := (S.ap d).mul ζ (a 2 / a 1)
    have c2 : ((2 : ℕ) : F) = 2 := by norm_num
    rw [c2] at A
    have K1 := w877371 w831082 (K := K) (S.w d) (S.δ d) w682118 (S.ap d) ζ w321604
    have hx0 : a 2 / a 1 ≠ 0 := div_ne_zero h2 h1
    have hxd : S.w d (a 2 / a 1) = 1 := by rw [map_div₀, hd, hd, div_self w098522]
    have e1 : 4 * (S.δ d (ζ * (a 2 / a 1)) / (ζ * (a 2 / a 1)) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
        ζ ^ 4 = (4 * (S.δ d (ζ * (a 2 / a 1)) - ζ * S.δ d (a 2 / a 1) - a 2 / a 1 * S.δ d ζ) +
          a 2 / a 1 * (4 * S.δ d ζ - ζ ^ 5)) / (ζ * (a 2 / a 1)) := by
      field_simp
      ring
    rw [e1, map_div₀, map_mul, w300900, hxd, one_mul, div_one]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]
      calc S.w d 4 * S.w d (S.δ d (ζ * (a 2 / a 1)) - ζ * S.δ d (a 2 / a 1) - a 2 / a 1 * S.δ d ζ)
          ≤ 1 * (S.w d 2 * (S.w d ζ * S.w d (a 2 / a 1))) :=
            mul_le_mul' (le_trans w113289 (le_of_lt w682118)) A
        _ = S.w d 2 := by rw [w300900, hxd, one_mul, one_mul, mul_one]
    · rw [map_mul, hxd, one_mul]
      exact K1
  have w828013 : S.w d ((ζ * a 2 / a 1) ^ 8 *
      (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) - ζ ^ 4) *
        (v132842 D a 1 3 / (a 1 * a 3))) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, map_mul, map_pow, w500740, one_pow, one_mul, mul_comm]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hc) hL2
  have w216720 : S.w d ((ζ * a 2 / a 1) ^ 8 * (ζ ^ 4 - 1) * (v132842 D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [mul_assoc, map_mul, map_pow, w500740, one_pow, one_mul]
    exact w901455
  have hdiff := w687968 D (S.δ d) a ζ w396909 w339700 h1 h2 h3
  have w751357 : (v132842 D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
      (v132842 D a 1 3 / (a 1 * a 3)) * (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
        4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
      4 * (ζ * a 2 / a 1) ^ 8 * symbol D (S.δ d) (ζ * a 2 / a 1) (a 3 / a 1) =
      (ζ * a 2 / a 1) ^ 8 *
        (v132842 D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) +
      ((v132842 D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
        (v132842 D a 1 3 / (a 1 * a 3)) * (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
          4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
        (ζ * a 2 / a 1) ^ 8 *
          (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
            ζ ^ 4) * (v132842 D a 1 3 / (a 1 * a 3)) +
        (ζ * a 2 / a 1) ^ 8 * (ζ ^ 4 - 1) * (v132842 D a 1 3 / (a 1 * a 3))) := by
    linear_combination (4 * (ζ * a 2 / a 1) ^ 8) * hdiff
  have w220781 : S.w d ((v132842 D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
        (v132842 D a 1 3 / (a 1 * a 3)) * (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
          4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
        (ζ * a 2 / a 1) ^ 8 *
          (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
            ζ ^ 4) * (v132842 D a 1 3 / (a 1 * a 3)) +
        (ζ * a 2 / a 1) ^ 8 * (ζ ^ 4 - 1) * (v132842 D a 1 3 / (a 1 * a 3))) <
      S.w d ((ζ * a 2 / a 1) ^ 8 *
        (v132842 D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1))) := by
    rw [map_mul, map_pow, w500740, one_pow, one_mul, hu]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ w857782 w944431) w828013) w216720
  have w853627 : S.w d ((ζ * a 2 / a 1) ^ 8) = 1 := by rw [map_pow, w500740, one_pow]
  have ha : S.w d ((a 1 / a 3) ^ 4) = 1 := by
    rw [map_pow, map_div₀, hd, hd, div_self w098522, one_pow]
  rw [w751357, map_mul, map_mul, Valuation.map_add_eq_of_lt_left _ w220781, map_mul, hu, w980278, w853627, ha,
    one_mul, one_mul, ← map_mul]
  congr 1
  ring

theorem w583263 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (hb : ∀ i, w (b i) = N) : n746359 w b = N := by
  unfold n746359
  refine le_antisymm (Finset.sup_le fun i _ => le_of_eq (hb i)) ?_
  rw [← hb 0]
  exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)

theorem w904180 {x y : Γ} (h : x ^ 2 = y ^ 2) : x = y :=
  le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h.le)
    ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h.ge)

theorem w272505 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (w713276 : ∀ i, a i ≠ 0) (d : S.Dir)
    (hd : ∀ i, S.w d (a i) = n746359 (S.w d) a) : ∀ i, S.w579066 (a i) = n746359 S.w579066 a := by
  have w579870 : S.w d (a 0) ≠ 0 := by simpa using w713276 0
  have w313712 : ∀ i, S.w579066 (a i / a 0) = 1 := fun i => by
    have w110546 : S.w d (a i / a 0) = 1 := by
      rw [map_div₀, hd i, ← hd 0]
      exact div_self w579870
    have h0 : S.w579066 (a i / a 0) ≠ 0 := by simpa using div_ne_zero (w713276 i) (w713276 0)
    refine w494901 h0 one_ne_zero ?_ ?_
    · rw [← S.size d, w110546]
    · rw [S.w342915, ← map_one S.w579066, S.w342915]
  have hi : ∀ i, S.w579066 (a i) = S.w579066 (a 0) := fun i => by
    have h := w313712 i
    rw [map_div₀, div_eq_one_iff_eq (by simpa using w713276 0)] at h
    exact h
  intro i
  rw [w583263 S.w579066 a (S.w579066 (a 0)) hi, hi i]

theorem w332012 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (N c : Γ)
    (hb : ∀ i, w (b i) = N) (w595136 : N ≠ 0) (h : w743370 D w δ b ≤ c) :
    w (m768693 D δ b 0 ^ 2 + b 1 * b 2 * v132842 D b 1 3 * v132842 D b 2 3) ≤ c * N ^ 6 := by
  have hnA := w583263 w b N hb
  unfold w743370 at h
  rw [if_pos (by rw [hb 0, hnA]), hnA] at h
  unfold w104755 at h
  rw [map_div₀, map_pow, hb 0] at h
  have e : N * (w (m768693 D δ b 0 ^ 2 + b 1 * b 2 * v132842 D b 1 3 * v132842 D b 2 3) / N ^ 7) * N ^ 6 =
      w (m768693 D δ b 0 ^ 2 + b 1 * b 2 * v132842 D b 1 3 * v132842 D b 2 3) := by
    rw [mul_comm N, mul_assoc, ← pow_succ']
    exact div_mul_cancel₀ _ (pow_ne_zero _ w595136)
  rw [← e]
  exact mul_le_mul' h le_rfl

theorem w389782 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    m768693 D δ (w023256 a) 0 = m768693 D δ a 2 := by
  unfold m768693 v015178
  congr 1
  simp [Matrix.det_fin_three, w023256, Fin.succAbove]
  try ring

theorem w468635 (w831082 : v667774) (w436837 : Choice) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a)
    (ht : Top S a (algebraMap K F z) X)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (hjm : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a)
    (w247376 : ∀ k, w743370 D S.w579066 S.δ0 (w021641 k a) ≤ S.w579066 2 * f670928 D S.w579066 a ^ 2)
    (d : S.Dir) (s : Bool)
    (hr : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (2, s)))
    (hc : ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) (2, s)) < 1)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4)
    (hq : ¬ min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hd := w622864 (S.w d) a hs.eq hon
  have hw0 := w272505 S a hs.ne d hd
  have w595136 : n746359 S.w579066 a ≠ 0 := by rw [← hw0 0]; simpa using hs.ne 0
  have hN2 : n746359 S.w579066 a ^ 2 ≠ 0 := pow_ne_zero _ w595136
  have hsup : ∀ i j, S.w579066 (v132842 D a i j) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2) := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2)) (Finset.mem_univ (i, j))
  have w665134 : f670928 D S.w579066 a * n746359 S.w579066 a ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w579066 (v132842 D a q.1 q.2) := by
    unfold f670928
    exact div_mul_cancel₀ _ hN2
  have w618899 : ∀ i j, S.w579066 (v132842 D a i j) ≤ f670928 D S.w579066 a * n746359 S.w579066 a ^ 2 := fun i j => by
    rw [w665134]; exact hsup i j
  have w404670 : f670928 D S.w579066 a ≠ 0 := by
    intro h0
    have h := w618899 0 1
    rw [h0, zero_mul] at h
    exact hs.w727026 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have w396627 : ∀ k, S.w579066 (m768693 D S.δ0 a k) ≤ f670928 D S.w579066 a * n746359 S.w579066 a ^ 3 := fun k => by
    have h := le_trans (Finset.le_sup (f := w544947 D S.w579066 S.δ0 a) (Finset.mem_univ k)) hjm
    unfold w544947 at h
    have e : S.w579066 (m768693 D S.δ0 a k) / n746359 S.w579066 a ^ 3 * n746359 S.w579066 a ^ 3 = S.w579066 (m768693 D S.δ0 a k) :=
      div_mul_cancel₀ _ (pow_ne_zero _ w595136)
    rw [← e]
    exact mul_le_mul' h le_rfl
  have w948946 := w332012 D S.w579066 S.δ0 a _ _ hw0 w595136 (w247376 0)
  have hu2 := w907863 S d a e _ _ hs.eq hw0 w595136 he.1 w404670 w618899
    (he.2 1 3 (by decide) (hw0 1) (hw0 3)).2 (he.2 2 3 (by decide) (hw0 2) (hw0 3)).2
    (w396627 0) w948946
  have cF := w710316 w831082 S d a z hz e _ _ _ hs.eq hs.ne hs.off.2.2 hw0 w595136
    he.1 w404670 w618899 (he.2 1 3 (by decide) (hw0 1) (hw0 3)).2 hu2 h1.2.1 h1.2.2 hd hon.2.1 hon.2.2
  have w055743 : w023256 a 0 = a 2 := rfl
  have hb1 : w023256 a 1 = a 3 := rfl
  have hb2 : w023256 a 2 = a 0 := rfl
  have w924906 : w023256 a 3 = a 1 := rfl
  have hσ : ∀ i, ∃ k, w023256 a i = a k := by
    intro i
    fin_cases i
    exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have w721508 : w023256 a 0 ^ 8 + w023256 a 3 ^ 8 = w023256 a 1 ^ 8 + w023256 a 2 ^ 8 := by
    rw [w055743, hb1, hb2, w924906]; linear_combination (-1 : F) * hs.eq
  have hneb : ∀ i, w023256 a i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hs.ne k
  have w651294 : w023256 a 0 ^ 8 + w023256 a 3 ^ 8 ≠ 0 := by
    rw [w055743, w924906]
    intro h
    exact hs.off.2.2 (by linear_combination hs.eq + h)
  have w285842 : ∀ i, S.w579066 (w023256 a i) = n746359 S.w579066 a := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hw0 k
  have hdb : ∀ i, S.w d (w023256 a i) = n746359 (S.w d) a := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hd k
  have w186581 : ∀ i j, S.w579066 (v132842 D (w023256 a) i j) ≤ f670928 D S.w579066 a * n746359 S.w579066 a ^ 2 := fun i j => by
    obtain ⟨k, hk⟩ := hσ i
    obtain ⟨l, hl⟩ := hσ j
    unfold v132842
    rw [hk, hl]
    exact w618899 k l
  have hmb : S.w579066 (m768693 D S.δ0 (w023256 a) 0) ≤ f670928 D S.w579066 a * n746359 S.w579066 a ^ 3 := by
    rw [w389782]; exact w396627 2
  have w790270 := w332012 D S.w579066 S.δ0 (w023256 a) _ _ w285842 w595136 (w247376 2)
  have w513309 := w907863 S d (w023256 a) e _ _ w721508 w285842 w595136 he.1 w404670 w186581
    (he.2 3 1 (by decide) (hw0 3) (hw0 1)).2 (he.2 0 1 (by decide) (hw0 0) (hw0 1)).2 hmb w790270
  have hdiff : (a 3 ^ 4 - a 0 ^ 4) ^ 2 - (a 1 ^ 4 - a 2 ^ 4) ^ 2 =
      2 * (a 1 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 0 ^ 4) := by linear_combination hs.eq
  have w376242 : S.w579066 ((a 1 ^ 4 - a 2 ^ 4) ^ 2) = n746359 S.w579066 a ^ 8 := by
    rw [map_pow, h1.2.2, ← pow_mul]
  have w387345 : S.w579066 ((a 3 ^ 4 - a 0 ^ 4) ^ 2 - (a 1 ^ 4 - a 2 ^ 4) ^ 2) <
      S.w579066 ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    have h2 : S.w579066 2 < 1 := by have := S.small; exact_mod_cast this
    have hpos : 0 < n746359 S.w579066 a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ w595136)
    rw [hdiff, w376242, map_mul]
    calc S.w579066 2 * S.w579066 (a 1 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 0 ^ 4) ≤ S.w579066 2 * n746359 S.w579066 a ^ 8 :=
          mul_le_mul' le_rfl (Valuation.map_sub_le _ (w213752 S a 1 2)
            (w213752 S a 3 0))
      _ < n746359 S.w579066 a ^ 8 := mul_lt_of_lt_one_left hpos h2
  have hQb : S.w579066 (w023256 a 1 ^ 4 - w023256 a 2 ^ 4) = n746359 S.w579066 a ^ 4 := by
    rw [hb1, hb2]
    refine w904180 ?_
    rw [← map_pow, Valuation.map_eq_of_sub_lt _ w387345, w376242, ← pow_mul]
  have w308868 : S.w d (a 3 ^ 4 - a 0 ^ 4) = S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    refine w904180 ?_
    rw [← map_pow, ← map_pow]
    exact w771906 S w387345 d
  have hRb : S.w579066 (w023256 a 0 ^ 4 - w023256 a 2 ^ 4) = n746359 S.w579066 a ^ 4 := by
    rw [w055743, hb2, Valuation.map_sub_swap]; exact h1.2.1
  have w923269 : S.w d (w023256 a 0 ^ 4 - w023256 a 2 ^ 4) < n746359 (S.w d) a ^ 4 := by
    rw [w055743, hb2, Valuation.map_sub_swap]; exact hon.2.1
  have w005765 : S.w d (w023256 a 1 ^ 4 - w023256 a 2 ^ 4) < n746359 (S.w d) a ^ 4 := by
    rw [hb1, hb2, w308868]; exact hon.2.2
  have w908345 := w710316 w831082 S d (w023256 a) z hz e _ _ _ w721508 hneb w651294 w285842 w595136
    he.1 w404670 w186581 (he.2 3 1 (by decide) (hw0 3) (hw0 1)).2 w513309 hRb hQb hdb w923269 w005765
  have hch : v157470 a (algebraMap K F z) (2, true) = v157470 (w023256 a) (algebraMap K F z) (2, false) := by
    funext i; fin_cases i <;> simp [v157470, v992182, w002935, w023256]
  have hV : S.w d (w163276 D (S.δ d) (v157470 a (algebraMap K F z) (2, s))) =
      S.w d (e ^ 2 * (a 0 ^ 4 - a 2 ^ 4) ^ 3 * (a 1 ^ 4 - a 2 ^ 4)) := by
    cases s
    · exact cF
    · rw [hch, w908345, w055743, hb1, hb2]
      simp only [map_mul, map_pow]
      rw [Valuation.map_sub_swap (S.w d) (a 2 ^ 4), w308868]
  have hE := w189119 w436837 D S a z X hz hs ht d s hr hc
  have hlt := lt_min_iff.mp (not_le.mp hq)
  have hsum : a 0 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + (a 1 ^ 4 - a 2 ^ 4) := by ring
  have hpr : S.w d (a 0 ^ 4 - a 2 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [hsum, Valuation.map_add_eq_of_lt_left _ hlt.1]
  calc S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4))
      = S.w d (e ^ 2 * (a 0 ^ 4 - a 2 ^ 4) ^ 3 * (a 1 ^ 4 - a 2 ^ 4)) := by
        simp only [map_mul, map_pow, hpr]
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
    _ = S.w d (w163276 D (S.δ d) (v157470 a (algebraMap K F z) (2, s))) := hV.symm
    _ ≤ X := hE

theorem w377099 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ¬ ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (hX : X = f670928 D S.w579066 a ^ 2) (hjm : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a)
    (w247376 : ∀ k, w743370 D S.w579066 S.δ0 (w021641 k a) ≤ S.w579066 2 * f670928 D S.w579066 a ^ 2)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (d : S.Dir)
    (s : Bool)
    (hr : w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (2, s)))
    (hc : ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) (2, s)) < 1)
    (w512847 : w211410 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (w799734 : w359541 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  exact w009004 w436837 D S a z X hz hs ht w286148 h1 e he d s hr hon
    (fun hq => w468635 w831082 w436837 D S a z X hz hs ht h1 e he hjm w247376 d s hr hc
      hon hq)

end w702742

theorem w432229 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ¬ ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (hX : X = f670928 D S.w579066 a ^ 2) (hjm : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a)
    (w247376 : ∀ k, w743370 D S.w579066 S.δ0 (w021641 k a) ≤ S.w579066 2 * f670928 D S.w579066 a ^ 2)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (d : S.Dir) (hd : ∃ q, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨⟨f, s⟩, hq⟩ := hd
  obtain ⟨w512847, w799734⟩ := w804612 w436837 D S a z X hz hs ht d (f, s) hq
  by_cases hc : e721402 (S.w d) (v157470 a (algebraMap K F z) (f, s)) < 1
  · fin_cases f
    · exact w702742.w683526 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO w286148 hX hjm w247376 h1 e he d s hq hc w512847 w799734
    · exact w702742.w454228 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO w286148 hX hjm w247376 h1 e he d s hq hc w512847 w799734
    · exact w702742.w962252 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO w286148 hX hjm w247376 h1 e he d s hq hc w512847 w799734
  · by_cases hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < n746359 (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4 ∧
        S.w d (a 1 ^ 4 - a 2 ^ 4) < n746359 (S.w d) a ^ 4
    · fin_cases f
      · exact w702742.w869146 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO w286148 hX hjm w247376 h1 e he d s hq hc w512847 w799734 hon
      · exact w702742.w844376 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO w286148 hX hjm w247376 h1 e he d s hq hc w512847 w799734 hon
      · exact w702742.w377099 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO w286148 hX hjm w247376 h1 e he d s hq hc w512847 w799734 hon
    · fin_cases f
      · exact w702742.w602190 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO w286148 hX hjm w247376 h1 e he d s hq hc w512847 w799734 hon
      · exact w702742.w270034 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO w286148 hX hjm w247376 h1 e he d s hq hc w512847 w799734 hon
      · exact w702742.w337602 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO w286148 hX hjm w247376 h1 e he d s hq hc w512847 w799734 hon

theorem w835422 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : w553964 γ < w553964 γ') :
    γ < γ' := by
  have e : γ < γ' ↔ toLex (w553964 γ, -w875373 γ) < toLex (w553964 γ', -w875373 γ') := by
    conv_lhs => rw [w114375 h, w114375 h']
    rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  rw [e, Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem w484970 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) {g h : F} (hgh : S.w579066 g < S.w579066 h) (d : S.Dir) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact absurd hgh (not_lt.mpr zero_le)
  have w291673 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr w291673
  have w371075 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have w095200 : S.w579066 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : w553964 (S.w579066 g) < w553964 (S.w579066 h) := by
    by_contra hc
    replace hc := not_lt.mp hc
    rcases lt_or_eq_of_le hc with hc | hc
    · exact absurd hgh (not_lt.mpr (le_of_lt (w835422 w095200 w371075 hc)))
    · have := w494901 w371075 w095200 hc.symm (by rw [S.w342915, S.w342915])
      rw [this] at hgh
      exact lt_irrefl _ hgh
  apply w835422 ((Valuation.ne_zero_iff _).mpr hg) w291673
  rw [S.size, S.size]
  exact hl

theorem w773082 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) {g h : F} (d : S.Dir) (hg : S.w579066 g ≤ S.w579066 h)
    (hd : S.w d h ≤ S.w d g) : S.w579066 g = S.w579066 h :=
  le_antisymm hg (not_lt.mp fun hlt => absurd (w484970 S hlt d) (not_lt.mpr hd))

theorem w186127 {K F : Type} [Field K] [Field F] [Algebra K F] (V : Valuation F Γ)
    (z : K) (hz : z ^ 8 = -1) : V (algebraMap K F z) = 1 := by
  have w376869 : V (algebraMap K F z) ^ 8 = 1 := by
    rw [← map_pow, ← map_pow (algebraMap K F), hz, map_neg, map_one, Valuation.map_neg,
      Valuation.map_one]
  apply le_antisymm
  · exact le_of_pow_le_pow_left₀ (n := 8) (by norm_num) zero_le (by rw [w376869, one_pow])
  · exact le_of_pow_le_pow_left₀ (n := 8) (by norm_num) zero_le (by rw [w376869, one_pow])

theorem w179043 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (V : Valuation F Γ) (a c u : Fin 4 → F) (σ τ : Fin 4 → Fin 4)
    (hστ : ∀ i, σ (τ i) = i) (hc : ∀ i, c i = u i * a (σ i)) (hu : ∀ i, V (u i) = 1)
    (hD : ∀ i, D (u i) = 0) :
    (∀ i, V (c i) = V (a (σ i))) ∧ n746359 V c = n746359 V a ∧ f670928 D V c = f670928 D V a := by
  have h1 : ∀ i, V (c i) = V (a (σ i)) := fun i => by rw [hc, map_mul, hu, one_mul]
  have h2 : ∀ i j, V (v132842 D c i j) = V (v132842 D a (σ i) (σ j)) := fun i j => by
    have e : v132842 D c i j = u i * u j * v132842 D a (σ i) (σ j) := by
      simp only [v132842, hc, Derivation.leibniz, hD, smul_eq_mul, mul_zero, add_zero]
      ring
    rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hn : n746359 V c = n746359 V a := by
    unfold n746359
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (h1 i).le.trans
        (Finset.le_sup (f := fun i => V (a i)) (Finset.mem_univ (σ i)))
    · refine Finset.sup_le fun i _ => ?_
      have := h1 (τ i)
      rw [hστ] at this
      exact this.symm.le.trans (Finset.le_sup (f := fun i => V (c i)) (Finset.mem_univ (τ i)))
  refine ⟨h1, hn, ?_⟩
  unfold f670928
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => (h2 q.1 q.2).le.trans
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => V (v132842 D a q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2)))
  · refine Finset.sup_le fun q _ => ?_
    have := h2 (τ q.1) (τ q.2)
    rw [hστ, hστ] at this
    exact this.symm.le.trans
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => V (v132842 D c q.1 q.2))
        (Finset.mem_univ (τ q.1, τ q.2)))

theorem w999226 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ σ τ : Fin 4 → Fin 4, ∃ u : Fin 4 → F, (∀ i, σ (τ i) = i) ∧
      (∀ i, v157470 a ζ q i = u i * a (σ i)) ∧ (∀ i, u i = 1 ∨ u i = ζ) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · refine ⟨id, id, fun _ => 1, fun i => rfl, fun i => ?_, fun i => Or.inl rfl⟩
    simp [v157470, v992182, w002935]
  · refine ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun _ => 1, ?_, ?_, fun i => Or.inl rfl⟩ <;>
      intro i <;> fin_cases i <;> simp [v157470, v992182, w002935, w023256]
  · refine ⟨![0, 2, 1, 3], ![0, 2, 1, 3], fun _ => 1, ?_, ?_, fun i => Or.inl rfl⟩ <;>
      intro i <;> fin_cases i <;> simp [v157470, v992182, w002935]
  · refine ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun _ => 1, ?_, ?_, fun i => Or.inl rfl⟩ <;>
      intro i <;> fin_cases i <;> simp [v157470, v992182, w002935, w023256]
  · refine ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], ?_, ?_, ?_⟩ <;>
      intro i <;> fin_cases i <;> simp [v157470, v992182, w002935]
  · refine ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], ?_, ?_, ?_⟩ <;>
      intro i <;> fin_cases i <;> simp [v157470, v992182, w002935, w023256]

theorem w369809 (E Q N t f670928 P : Γ) (hN : 0 < N) (ht : 0 < t)
    (hP : P = E * N ^ 8 * (N * (t * N))) (hPl : P ≤ f670928 * N ^ 2) (hQ : Q ≤ (t * N) ^ 4 * N ^ 12) :
    E ^ 2 * Q ≤ (t * f670928) ^ 2 := by
  have hpos : 0 < (t * N ^ 10) ^ 2 := pow_pos (mul_pos ht (pow_pos hN 10)) 2
  rw [← mul_le_mul_iff_left₀ hpos]
  calc E ^ 2 * Q * (t * N ^ 10) ^ 2 = P ^ 2 * Q := by
        rw [hP]
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ (f670928 * N ^ 2) ^ 2 * ((t * N) ^ 4 * N ^ 12) :=
        mul_le_mul' (pow_le_pow_left₀ zero_le hPl 2) hQ
    _ = (t * f670928) ^ 2 * (t * N ^ 10) ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl

theorem w076705 (p r s m N : Γ) (hp : p ≤ N ^ 4) (hr : r ≤ N ^ 4) (hs : s ≤ N ^ 4)
    (h : p ≤ m ^ 4 ∨ r ≤ m ^ 4 ∨ s ≤ m ^ 4) :
    p ^ 2 * r * s ≤ m ^ 4 * N ^ 12 ∧ p * r ^ 2 * s ≤ m ^ 4 * N ^ 12 := by
  rcases h with h | h | h
  · constructor
    · calc p ^ 2 * r * s ≤ m ^ 4 * N ^ 4 * N ^ 4 * N ^ 4 :=
            mul_le_mul' (mul_le_mul' (by rw [pow_two]; exact mul_le_mul' h hp) hr) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · calc p * r ^ 2 * s ≤ m ^ 4 * (N ^ 4 * N ^ 4) * N ^ 4 :=
            mul_le_mul' (mul_le_mul' h (by rw [pow_two]; exact mul_le_mul' hr hr)) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · constructor
    · calc p ^ 2 * r * s ≤ N ^ 4 * N ^ 4 * m ^ 4 * N ^ 4 :=
            mul_le_mul' (mul_le_mul' (by rw [pow_two]; exact mul_le_mul' hp hp) h) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · calc p * r ^ 2 * s ≤ N ^ 4 * (m ^ 4 * N ^ 4) * N ^ 4 :=
            mul_le_mul' (mul_le_mul' hp (by rw [pow_two]; exact mul_le_mul' h hr)) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · constructor
    · calc p ^ 2 * r * s ≤ N ^ 4 * N ^ 4 * N ^ 4 * m ^ 4 :=
            mul_le_mul' (mul_le_mul' (by rw [pow_two]; exact mul_le_mul' hp hp) hr) h
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · calc p * r ^ 2 * s ≤ N ^ 4 * (N ^ 4 * N ^ 4) * m ^ 4 :=
            mul_le_mul' (mul_le_mul' hp (by rw [pow_two]; exact mul_le_mul' hr hr)) h
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem w677308 {F : Type} [Field F] (V : Valuation F Γ) (x y : F) (m : Γ)
    (hx : V x ≤ m) (hy : V y ≤ m) : V (x ^ 4 - y ^ 4) ≤ m ^ 4 :=
  Valuation.map_sub_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 4)
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 4)

theorem w251902 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (d : S.Dir) (x y s t : F) (m : Γ)
    (he : x ^ 8 - y ^ 8 = s ^ 8 - t ^ 8) (hs : S.w d s ≤ m) (ht : S.w d t ≤ m)
    (h2 : S.w579066 (2 * y ^ 4) < S.w579066 (x ^ 4 - y ^ 4)) : S.w d (x ^ 4 - y ^ 4) ≤ m ^ 4 := by
  have hf : x ^ 8 - y ^ 8 = (x ^ 4 - y ^ 4) * (x ^ 4 - y ^ 4 + 2 * y ^ 4) := by ring
  have w081924 : S.w d (x ^ 4 - y ^ 4 + 2 * y ^ 4) = S.w d (x ^ 4 - y ^ 4) :=
    Valuation.map_add_eq_of_lt_left _ (w484970 S h2 d)
  have hb : S.w d (s ^ 8 - t ^ 8) ≤ m ^ 8 :=
    Valuation.map_sub_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hs 8)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le ht 8)
  rw [← he, hf, map_mul, w081924, ← pow_two] at hb
  exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le (by rw [← pow_mul]; exact hb)

theorem w979710 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (d : S.Dir) (x y s t : F) (m : Γ)
    (he : x ^ 8 + y ^ 8 = s ^ 8 + t ^ 8) (hs : S.w d s ≤ m) (ht : S.w d t ≤ m)
    (h2 : S.w579066 (2 * x ^ 4 * y ^ 4) < S.w579066 ((x ^ 4 - y ^ 4) ^ 2)) :
    S.w d (x ^ 4 - y ^ 4) ≤ m ^ 4 := by
  have hf : s ^ 8 + t ^ 8 = (x ^ 4 - y ^ 4) ^ 2 + 2 * x ^ 4 * y ^ 4 := by rw [← he]; ring
  have w081924 : S.w d ((x ^ 4 - y ^ 4) ^ 2 + 2 * x ^ 4 * y ^ 4) = S.w d ((x ^ 4 - y ^ 4) ^ 2) :=
    Valuation.map_add_eq_of_lt_left _ (w484970 S h2 d)
  have hb : S.w d (s ^ 8 + t ^ 8) ≤ m ^ 8 :=
    Valuation.map_add_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hs 8)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le ht 8)
  rw [hf, w081924, map_pow] at hb
  exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le (by rw [← pow_mul]; exact hb)

theorem w603578 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (hs : w897359 D a)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4) (d : S.Dir) (i j : Fin 4) (hij : i ≠ j) (m : Γ)
    (hi : S.w d (a i) ≤ m) (hj : S.w d (a j) ≤ m) :
    S.w d ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤
        m ^ 4 * n746359 (S.w d) a ^ 12 ∧
      S.w d ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
        m ^ 4 * n746359 (S.w d) a ^ 12 := by
  have hle : ∀ k, S.w d (a k) ≤ n746359 (S.w d) a := fun k =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)
  have w635673 : ∀ k, S.w579066 (a k) ≤ n746359 S.w579066 a := fun k =>
    Finset.le_sup (f := fun k => S.w579066 (a k)) (Finset.mem_univ k)
  have w595136 : 0 < n746359 S.w579066 a :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hs.ne 0))) (w635673 0)
  have h2 : S.w579066 (2 : F) < 1 := by simpa using S.small
  have w344415 : ∀ y x : F, S.w579066 y ≤ n746359 S.w579066 a → S.w579066 x = n746359 S.w579066 a ^ 4 →
      S.w579066 (2 * y ^ 4) < S.w579066 x := by
    intro y x hy hx
    rw [hx, map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hy 4))
      (mul_lt_of_lt_one_left (pow_pos w595136 4) h2)
  have w874173 : ∀ x y : F, S.w579066 x ≤ n746359 S.w579066 a → S.w579066 y ≤ n746359 S.w579066 a →
      S.w579066 (x ^ 4 - y ^ 4) = n746359 S.w579066 a ^ 4 →
      S.w579066 (2 * x ^ 4 * y ^ 4) < S.w579066 ((x ^ 4 - y ^ 4) ^ 2) := by
    intro x y hx hy hΔ
    rw [map_pow, hΔ, map_mul, map_mul, map_pow, map_pow, mul_assoc, pow_two]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left₀ zero_le hx 4)
      (pow_le_pow_left₀ zero_le hy 4)))
      (mul_lt_of_lt_one_left (mul_pos (pow_pos w595136 4) (pow_pos w595136 4)) h2)
  have w704676 : a 0 ^ 8 - a 1 ^ 8 = a 2 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have w278773 : a 0 ^ 8 - a 2 ^ 8 = a 1 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have w824796 : a 1 ^ 8 + a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 := hs.eq.symm
  have key : S.w d (a 0 ^ 4 - a 1 ^ 4) ≤ m ^ 4 ∨ S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ m ^ 4 ∨
      S.w d (a 1 ^ 4 - a 2 ^ 4) ≤ m ^ 4 := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Or.inl (w677308 _ _ _ m hi hj)
    · exact Or.inr (Or.inl (w677308 _ _ _ m hi hj))
    · exact Or.inr (Or.inr (w979710 S d _ _ _ _ m w824796 hi hj
        (w874173 _ _ (w635673 1) (w635673 2) h1.2.2)))
    · exact Or.inl (w677308 _ _ _ m hj hi)
    · exact absurd rfl hij
    · exact Or.inr (Or.inr (w677308 _ _ _ m hi hj))
    · exact Or.inr (Or.inl (w251902 S d _ _ _ _ m w278773 hi hj
        (w344415 _ _ (w635673 2) h1.2.1)))
    · exact Or.inr (Or.inl (w677308 _ _ _ m hj hi))
    · exact Or.inr (Or.inr (w677308 _ _ _ m hj hi))
    · exact absurd rfl hij
    · exact Or.inl (w251902 S d _ _ _ _ m w704676 hi hj (w344415 _ _ (w635673 1) h1.1))
    · exact Or.inr (Or.inr (w979710 S d _ _ _ _ m w824796 hj hi
        (w874173 _ _ (w635673 1) (w635673 2) h1.2.2)))
    · exact Or.inr (Or.inl (w251902 S d _ _ _ _ m w278773 hj hi
        (w344415 _ _ (w635673 2) h1.2.1)))
    · exact Or.inl (w251902 S d _ _ _ _ m w704676 hj hi (w344415 _ _ (w635673 1) h1.1))
    · exact absurd rfl hij
  have := w076705 _ _ _ m _ (w677308 _ _ _ _ (hle 0) (hle 1))
    (w677308 _ _ _ _ (hle 0) (hle 2)) (w677308 _ _ _ _ (hle 1) (hle 2))
    key
  simp only [map_mul, map_pow]
  exact this

theorem w650683 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : v895175 2 K F D) (a c : Fin 4 → F) (X : Γ) (hs : w897359 D a)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (d : S.Dir) (i j : Fin 4) (hij : i ≠ j)
    (hc0 : S.w d (c 0) = S.w d (a i)) (hc1 : S.w d (c 1) = S.w d (a j))
    (hnA : n746359 (S.w d) c = n746359 (S.w d) a) (hep : f670928 D (S.w d) c = f670928 D (S.w d) a)
    (hem : e721402 (S.w d) c < 1) (hR : ¬ w022940 D (S.w d) (S.δ d) c)
    (hxi : max (w153357 D (S.w d) c * f670928 D (S.w d) a) (w544947 D (S.w d) (S.δ d) c 2 ^ 2) ^ 2 ≤ X ^ 2)
    (hdiag : ∀ m, S.w d (a i) ≤ m → S.w d (a j) ≤ m →
      S.w d ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤
          m ^ 4 * n746359 (S.w d) a ^ 12 ∧
        S.w d ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
          m ^ 4 * n746359 (S.w d) a ^ 12) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hle : ∀ k, S.w d (a k) ≤ n746359 (S.w d) a := fun k =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)
  have w635673 : ∀ k, S.w579066 (a k) ≤ n746359 S.w579066 a := fun k =>
    Finset.le_sup (f := fun k => S.w579066 (a k)) (Finset.mem_univ k)
  have hpos : ∀ k, 0 < S.w d (a k) := fun k =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hs.ne k))
  have w595136 : 0 < n746359 (S.w d) a := lt_of_lt_of_le (hpos 0) (hle 0)
  have w057628 : e721402 (S.w d) c = max (S.w d (a i)) (S.w d (a j)) / n746359 (S.w d) a := by
    rw [e721402, hc0, hc1, hnA]
  have hmN : max (S.w d (a i)) (S.w d (a j)) < n746359 (S.w d) a := by
    rw [w057628] at hem
    exact (div_lt_one₀ w595136).mp hem
  have hX1 : max (w153357 D (S.w d) c * f670928 D (S.w d) a) (w544947 D (S.w d) (S.δ d) c 2 ^ 2) ≤ X :=
    le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le hxi
  have hXe : (e721402 (S.w d) c * f670928 D (S.w d) a) ^ 2 ≤ X := by
    rw [w022940, if_pos hem, hep] at hR
    by_cases hp : w153357 D (S.w d) c < e721402 (S.w d) c * f670928 D (S.w d) a
    · have hq : e721402 (S.w d) c * f670928 D (S.w d) a ≤ w544947 D (S.w d) (S.δ d) c 2 :=
        not_lt.mp fun h => hR ⟨hp, h⟩
      exact (pow_le_pow_left₀ zero_le hq 2).trans ((le_max_right _ _).trans hX1)
    · refine le_trans ?_ ((le_max_left _ _).trans hX1)
      rw [pow_two]
      exact mul_le_mul' (not_lt.mp hp) (mul_le_of_le_one_left zero_le hem.le)
  obtain ⟨i', w535233, w344869⟩ : ∃ i', S.w d (a i') = max (S.w d (a i)) (S.w d (a j)) ∧
      (i' = i ∨ i' = j) := by
    rcases le_total (S.w d (a i)) (S.w d (a j)) with h | h
    · exact ⟨j, (max_eq_right h).symm, Or.inr rfl⟩
    · exact ⟨i, (max_eq_left h).symm, Or.inl rfl⟩
  have hi'0 : S.w579066 (a i') = n746359 S.w579066 a := by
    obtain ⟨l', w941718, hl'⟩ : ∃ l', (l' = i ∨ l' = j) ∧ S.w579066 (a l') = n746359 S.w579066 a := by
      rcases le_total (S.w579066 (a i)) (S.w579066 (a j)) with h | h
      · exact ⟨j, Or.inr rfl, (max_eq_right h).symm.trans (w286148 i j hij)⟩
      · exact ⟨i, Or.inl rfl, (max_eq_left h).symm.trans (w286148 i j hij)⟩
    have hd' : S.w d (a l') ≤ S.w d (a i') := by
      rw [w535233]
      rcases w941718 with h | h <;> rw [h]
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact (w773082 S d ((w635673 i').trans hl'.symm.le) hd').trans hl'
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun k => S.w d (a k)
  have w844260 : S.w d (a k) = n746359 (S.w d) a := hk.symm
  have w532320 : S.w579066 (a k) = n746359 S.w579066 a := by
    obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun k => S.w579066 (a k)
    exact (w773082 S d ((w635673 k).trans hl.le)
      ((hle l).trans w844260.symm.le)).trans hl.symm
  have hki : k ≠ i' := by
    intro h
    rw [h, w535233] at w844260
    rw [w844260] at hmN
    exact lt_irrefl _ hmN
  obtain ⟨w927355, hdiff⟩ := he.2 k i' hki w532320 hi'0
  have w998132 : S.w579066 (e * (a k ^ 8 + a i' ^ 8)) = f670928 D S.w579066 a := by
    rw [map_mul, w927355, he.1]
  have h0 : S.w579066 (v132842 D a k i' / (a k * a i') - e * (a k ^ 8 + a i' ^ 8)) <
      S.w579066 (e * (a k ^ 8 + a i' ^ 8)) := by
    rw [w998132]
    exact hdiff
  have w833412 := Valuation.map_eq_of_sub_lt _ (w484970 S h0 d)
  have hsum : S.w d (a k ^ 8 + a i' ^ 8) = n746359 (S.w d) a ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_left, map_pow, w844260]
    rw [map_pow, map_pow, w844260, w535233]
    exact pow_lt_pow_left₀ hmN zero_le (by norm_num)
  have w187204 : e721402 (S.w d) c * n746359 (S.w d) a = S.w d (a i') := by
    rw [w057628, div_mul_cancel₀ _ w595136.ne', w535233]
  have w846707 : 0 < e721402 (S.w d) c := by
    refine zero_lt_iff.mpr fun h0 => ?_
    rw [h0, zero_mul] at w187204
    exact (hpos i').ne' w187204.symm
  have hP : S.w d (v132842 D a k i') = S.w d e * n746359 (S.w d) a ^ 8 *
      (n746359 (S.w d) a * (e721402 (S.w d) c * n746359 (S.w d) a)) := by
    rw [Valuation.map_div, map_mul, map_mul, hsum, w844260, ← w187204] at w833412
    exact (div_eq_iff (mul_pos w595136 (mul_pos w846707 w595136)).ne').mp w833412
  have w618899 : S.w d (v132842 D a k i') ≤ f670928 D (S.w d) a * n746359 (S.w d) a ^ 2 := by
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 w595136.ne')]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (v132842 D a q.1 q.2))
      (Finset.mem_univ (k, i'))
  have hQ := hdiag (S.w d (a i')) (by rw [w535233]; exact le_max_left _ _)
    (by rw [w535233]; exact le_max_right _ _)
  rw [← w187204] at hQ
  have e1 : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) =
      e ^ 2 * ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by ring
  have e2 : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4) =
      e ^ 2 * ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) := by ring
  rw [e1, e2]
  constructor
  · rw [map_mul, map_pow]
    exact (w369809 _ _ _ _ _ _ w595136 w846707 hP w618899 hQ.1).trans hXe
  · rw [map_mul, map_pow]
    exact (w369809 _ _ _ _ _ _ w595136 w846707 hP w618899 hQ.2).trans hXe

theorem w816290 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ¬ ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (hX : X = f670928 D S.w579066 a ^ 2) (hjm : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a)
    (w247376 : ∀ k, w743370 D S.w579066 S.δ0 (w021641 k a) ≤ S.w579066 2 * f670928 D S.w579066 a ^ 2)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (d : S.Dir) (hd : ¬ ∃ q, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q))
    (hd' : ∃ q, e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hxi : w486531 D (S.w d) (S.δ d) a (algebraMap K F z) ≤ X ^ 2 := ht.1.2.2.2 d
  unfold w486531 at hxi
  rw [dif_neg hd, dif_pos hd'] at hxi
  obtain ⟨σ, τ, u, hστ, hc, hu⟩ := w999226 a (algebraMap K F z) hd'.choose
  have hu1 : ∀ i, S.w d (u i) = 1 := fun i => by
    rcases hu i with h | h <;> rw [h]
    · exact map_one _
    · exact w186127 _ z hz
  have hD : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h <;> rw [h]
    · exact D.map_one_eq_zero
    · exact D.map_algebraMap z
  obtain ⟨w144612, hnA, hep⟩ := w179043 D (S.w d) a _ u σ τ hστ hc hu1 hD
  have hinj : Function.Injective σ :=
    Finite.injective_iff_surjective.mpr fun i => ⟨τ i, hστ i⟩
  have w254759 : σ 0 ≠ σ 1 := hinj.ne (by decide)
  exact w650683 D S a _ X hs w286148 e he d (σ 0) (σ 1) w254759 (w144612 0) (w144612 1) hnA hep
    hd'.choose_spec (fun h => hd ⟨_, h⟩) hxi
    (fun m hi hj => w603578 S a hs h1 d (σ 0) (σ 1) w254759 m hi hj)

theorem w228266 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (g h : F) (hgh : S.w579066 g < S.w579066 h) (d : S.Dir) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hgh
  have w061861 : S.w d h ≠ 0 := by simpa using hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr w061861
  have hg0 : S.w579066 g ≠ 0 := by simpa using hg
  have w767044 : S.w579066 h ≠ 0 := by simpa using hh
  have hgd : S.w d g ≠ 0 := by simpa using hg
  have w371607 : ∀ {γ γ' : Γ}, γ ≠ 0 → γ' ≠ 0 →
      (γ < γ' ↔ w553964 γ < w553964 γ' ∨ w553964 γ = w553964 γ' ∧ w875373 γ' < w875373 γ) := by
    intro γ γ' h1 h2
    have e : γ < γ' ↔ toLex (w553964 γ, -w875373 γ) < toLex (w553964 γ', -w875373 γ') := by
      conv_lhs => rw [w114375 h1, w114375 h2]
      rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
    rw [e, Prod.Lex.toLex_lt_toLex]
    simp only [neg_lt_neg_iff]
  have hl : w553964 (S.w579066 g) < w553964 (S.w579066 h) := by
    rcases (w371607 hg0 w767044).mp hgh with h1 | ⟨-, h2⟩
    · exact h1
    · rw [S.w342915, S.w342915] at h2
      exact absurd h2 (lt_irrefl _)
  exact (w371607 hgd w061861).mpr (Or.inl (by rw [S.size, S.size]; exact hl))

theorem w798826 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h : ¬ e721402 w c < 1) (k : Fin 4) : w (c k) ≤ max (w (c 0)) (w (c 1)) := by
  have hk : w (c k) ≤ n746359 w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ k)
  refine le_trans hk ?_
  by_cases hN : n746359 w c = 0
  · rw [hN]
    exact zero_le'
  simp only [e721402, not_lt] at h
  rwa [le_div_iff₀ (zero_lt_iff.mpr hN), one_mul] at h

theorem w090487 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (i j : Fin 4) (h0 : w (a 0) ≤ max (w (a i)) (w (a j)))
    (h1 : w (a 1) ≤ max (w (a i)) (w (a j))) (h2 : w (a 2) ≤ max (w (a i)) (w (a j)))
    (h3 : w (a 3) ≤ max (w (a i)) (w (a j))) :
    w (a i) = n746359 w a ∨ w (a j) = n746359 w a := by
  have hm : max (w (a i)) (w (a j)) = n746359 w a := by
    apply le_antisymm
    · exact max_le (Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i))
        (Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ j))
    · refine Finset.sup_le fun k _ => ?_
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
      · exact h3
  rcases max_choice (w (a i)) (w (a j)) with h | h <;> rw [h] at hm
  · exact Or.inl hm
  · exact Or.inr hm

theorem w778446 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (e : F) (i j : Fin 4) (B y : F)
    (hN : n746359 S.w579066 a ≠ 0) (hB : S.w579066 B = n746359 S.w579066 a ^ 4) (hy : S.w579066 y ≤ n746359 S.w579066 a ^ 8)
    (hby : a i ^ 8 + a j ^ 8 - B ^ 2 = 2 * y) (he0 : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a)
    (hl : S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (d : S.Dir) (hai : a i ≠ 0) (hi : S.w d (a i) = n746359 (S.w d) a)
    (hj : S.w d (a j) = n746359 (S.w d) a) :
    S.w d e * S.w d B ^ 2 ≤ f670928 D (S.w d) a := by
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have w393059 : 0 < n746359 S.w579066 a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have w808111 : S.w579066 (B ^ 2) = n746359 S.w579066 a ^ 8 := by
    rw [Valuation.map_pow, hB, ← pow_mul]
  have w352298 : S.w579066 (2 * y) < S.w579066 (B ^ 2) := by
    rw [w808111, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hy) (mul_lt_of_lt_one_left w393059 h2)
  have hs : a i ^ 8 + a j ^ 8 = B ^ 2 + 2 * y := by rw [← hby]; ring
  have hs0 : S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 := by
    rw [hs, Valuation.map_add_eq_of_lt_left _ w352298, w808111]
  have w361782 : S.w d (a i ^ 8 + a j ^ 8) = S.w d B ^ 2 := by
    rw [hs, Valuation.map_add_eq_of_lt_left _ (w228266 S _ _ w352298 d), Valuation.map_pow]
  have w162504 : S.w579066 (e * (a i ^ 8 + a j ^ 8)) = f670928 D S.w579066 a := by
    rw [Valuation.map_mul, hs0, he0]
  have hl' : S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) <
      S.w579066 (e * (a i ^ 8 + a j ^ 8)) := by
    rw [w162504]
    exact hl
  have w760782 : S.w d (v132842 D a i j / (a i * a j)) = S.w d e * S.w d B ^ 2 := by
    have eq : v132842 D a i j / (a i * a j) = e * (a i ^ 8 + a j ^ 8) +
        (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) := by ring
    rw [eq, Valuation.map_add_eq_of_lt_left _ (w228266 S _ _ hl' d),
      Valuation.map_mul, w361782]
  rw [← w760782]
  have w070265 : n746359 (S.w d) a ≠ 0 := by
    rw [← hi]
    simpa using hai
  have hp : S.w d (v132842 D a i j) ≤ f670928 D (S.w d) a * n746359 (S.w d) a ^ 2 := by
    unfold f670928
    rw [div_mul_cancel₀ _ (pow_ne_zero _ w070265)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (v132842 D a q.1 q.2))
      (Finset.mem_univ (i, j))
  rw [map_div₀, Valuation.map_mul, hi, hj, ← sq]
  calc S.w d (v132842 D a i j) / n746359 (S.w d) a ^ 2
      ≤ f670928 D (S.w d) a * n746359 (S.w d) a ^ 2 / n746359 (S.w d) a ^ 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' hp le_rfl
    _ = f670928 D (S.w d) a := mul_div_cancel_right₀ _ (pow_ne_zero _ w070265)

theorem w825840 {F : Type} [Field F] (w : Valuation F Γ) (e P R Q : F) (T X : Γ)
    (hP : w e * w P ^ 2 ≤ T) (hR : w e * w R ^ 2 ≤ T) (hQ : w e * w Q ^ 2 ≤ T)
    (hT : T ^ 4 ≤ X ^ 2) :
    w (e ^ 2 * P ^ 2 * R * Q) ≤ X ∧ w (e ^ 2 * P * R ^ 2 * Q) ≤ X := by
  have w216720 : T ^ 2 * T * T = T ^ 4 := by rw [← pow_succ, ← pow_succ]
  constructor
  · apply le_of_pow_le_pow_left₀ two_ne_zero zero_le'
    have e1 : w (e ^ 2 * P ^ 2 * R * Q) ^ 2 =
        (w e * w P ^ 2) ^ 2 * (w e * w R ^ 2) * (w e * w Q ^ 2) := by
      simp only [map_mul, sq]
      ac_rfl
    rw [e1]
    exact le_trans (w216720 ▸ mul_le_mul' (mul_le_mul' (pow_le_pow_left' hP 2) hR) hQ) hT
  · apply le_of_pow_le_pow_left₀ two_ne_zero zero_le'
    have e1 : w (e ^ 2 * P * R ^ 2 * Q) ^ 2 =
        (w e * w R ^ 2) ^ 2 * (w e * w P ^ 2) * (w e * w Q ^ 2) := by
      simp only [map_mul, sq]
      ac_rfl
    rw [e1]
    exact le_trans (w216720 ▸ mul_le_mul' (mul_le_mul' (pow_le_pow_left' hR 2) hP) hQ) hT

theorem w274077 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ¬ ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (hX : X = f670928 D S.w579066 a ^ 2) (hjm : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a)
    (w247376 : ∀ k, w743370 D S.w579066 S.δ0 (w021641 k a) ≤ S.w579066 2 * f670928 D S.w579066 a ^ 2)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (d : S.Dir) (hd : ¬ ∃ q, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q))
    (hd' : ¬ ∃ q, e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : n746359 S.w579066 a ≠ 0 := by
    have h0 : S.w579066 (a 0) ≤ n746359 S.w579066 a :=
      Finset.le_sup (f := fun i => S.w579066 (a i)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) h0)
  have hT : f670928 D (S.w d) a ^ 4 ≤ X ^ 2 := by
    have h := ht.1.2.2.2 d
    unfold w486531 at h
    rw [dif_neg hd, dif_neg hd'] at h
    exact le_trans (pow_le_pow_left' (le_max_left _ _) 4) h
  have w922698 : S.w d (algebraMap K F z) = 1 := by
    have w376869 : S.w d (algebraMap K F z) ^ 8 = 1 := by
      rw [← Valuation.map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg,
        Valuation.map_one]
    rcases lt_trichotomy (S.w d (algebraMap K F z)) 1 with h | h | h
    · exact absurd w376869 (ne_of_lt ((pow_lt_one_iff (by norm_num)).mpr h))
    · exact h
    · exact absurd w376869 (ne_of_gt ((one_lt_pow_iff (by norm_num)).mpr h))
  have hc : ∀ q k, S.w d (v157470 a (algebraMap K F z) q k) ≤
      max (S.w d (v157470 a (algebraMap K F z) q 0)) (S.w d (v157470 a (algebraMap K F z) q 1)) :=
    fun q k => w798826 (S.w d) _ (fun h => hd' ⟨q, h⟩) k
  have w248954 := w090487 (S.w d) a 0 1
    (le_max_left _ _)
    (le_max_right _ _)
    (by simpa [v157470, v992182, w002935, w023256, w922698] using hc (0, false) 2)
    (by simpa [v157470, v992182, w002935, w023256, w922698] using hc (0, false) 3)
  have w959590 := w090487 (S.w d) a 2 3
    (by simpa [v157470, v992182, w002935, w023256, w922698] using hc (0, true) 2)
    (by simpa [v157470, v992182, w002935, w023256, w922698] using hc (0, true) 3)
    (le_max_left _ _)
    (le_max_right _ _)
  have w308836 := w090487 (S.w d) a 0 2
    (le_max_left _ _)
    (by simpa [v157470, v992182, w002935, w023256, w922698] using hc (1, false) 2)
    (le_max_right _ _)
    (by simpa [v157470, v992182, w002935, w023256, w922698] using hc (1, false) 3)
  have w210787 := w090487 (S.w d) a 1 3
    (by simpa [v157470, v992182, w002935, w023256, w922698] using hc (1, true) 2)
    (le_max_left _ _)
    (by simpa [v157470, v992182, w002935, w023256, w922698] using hc (1, true) 3)
    (le_max_right _ _)
  have w061671 := w090487 (S.w d) a 0 3
    (le_max_left _ _)
    (by simpa [v157470, v992182, w002935, w023256, w922698] using hc (2, false) 3)
    (by simpa [v157470, v992182, w002935, w023256, w922698] using hc (2, false) 2)
    (le_max_right _ _)
  have w967918 := w090487 (S.w d) a 2 1
    (by simpa [v157470, v992182, w002935, w023256, w922698] using hc (2, true) 2)
    (le_max_right _ _)
    (le_max_left _ _)
    (by simpa [v157470, v992182, w002935, w023256, w922698] using hc (2, true) 3)
  have hcd : ∀ i, S.w d (a i) = n746359 (S.w d) a → S.w579066 (a i) = n746359 S.w579066 a := by
    intro i hi
    by_contra h0
    obtain ⟨w271445, -, hj0⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.w579066 (a k))
    have e0 : n746359 S.w579066 a = S.w579066 (a w271445) := hj0
    have hlt : S.w579066 (a i) < S.w579066 (a w271445) := by
      rw [← e0]
      exact lt_of_le_of_ne (Finset.le_sup (f := fun k => S.w579066 (a k)) (Finset.mem_univ i)) h0
    have h3 := w228266 S _ _ hlt d
    have h4 : S.w d (a w271445) ≤ n746359 (S.w d) a :=
      Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ w271445)
    rw [hi] at h3
    exact lt_irrefl _ (lt_of_lt_of_le h3 h4)
  have key : ∀ i j, i ≠ j → ∀ B y : F, S.w579066 B = n746359 S.w579066 a ^ 4 → S.w579066 y ≤ n746359 S.w579066 a ^ 8 →
      a i ^ 8 + a j ^ 8 - B ^ 2 = 2 * y → S.w d (a i) = n746359 (S.w d) a →
      S.w d (a j) = n746359 (S.w d) a → S.w d e * S.w d B ^ 2 ≤ f670928 D (S.w d) a :=
    fun i j hij B y hB hy hby hi hj => w778446 S a e i j B y hN hB hy hby he.1
      (he.2 i j hij (hcd i hi) (hcd j hj)).2 d (hs.ne i) hi hj
  have hle : ∀ i, S.w579066 (a i) ≤ n746359 S.w579066 a := fun i =>
    Finset.le_sup (f := fun k => S.w579066 (a k)) (Finset.mem_univ i)
  have w657229 : ∀ i j, S.w579066 (a i ^ 4 * a j ^ 4) ≤ n746359 S.w579066 a ^ 8 := fun i j => by
    rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      show (8 : ℕ) = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' (hle i) 4) (pow_le_pow_left' (hle j) 4)
  have w844132 : ∀ i, S.w579066 (a i ^ 8) ≤ n746359 S.w579066 a ^ 8 := fun i => by
    rw [Valuation.map_pow]
    exact pow_le_pow_left' (hle i) 8
  have w734968 : S.w579066 (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ n746359 S.w579066 a ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (w844132 1) (w844132 0)) (w657229 0 2)
  have w677082 : S.w579066 (a 2 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 1 ^ 4) ≤ n746359 S.w579066 a ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (w844132 2) (w844132 0)) (w657229 0 1)
  have w122741 := key 0 1 (by decide) _ _ h1.1 (w657229 0 1) (by ring)
  have w769808 := key 0 2 (by decide) _ _ h1.2.1 (w657229 0 2) (by ring)
  have w169780 := key 1 2 (by decide) _ _ h1.2.2 (w657229 1 2) (by ring)
  have w049066 := key 0 3 (by decide) _ _ h1.2.2 (w657229 1 2) (by linear_combination hs.eq)
  have w680246 := key 1 3 (by decide) _ _ h1.2.1 w734968 (by linear_combination hs.eq)
  have w551399 := key 2 3 (by decide) _ _ h1.1 w677082 (by linear_combination hs.eq)
  have fin := w825840 (S.w d) e (a 0 ^ 4 - a 1 ^ 4) (a 0 ^ 4 - a 2 ^ 4)
    (a 1 ^ 4 - a 2 ^ 4) (f670928 D (S.w d) a) X
  by_cases t0 : S.w d (a 0) = n746359 (S.w d) a
  · by_cases t1 : S.w d (a 1) = n746359 (S.w d) a
    · by_cases t2 : S.w d (a 2) = n746359 (S.w d) a
      · exact fin (w122741 t0 t1) (w769808 t0 t2) (w169780 t1 t2) hT
      · have w823203 := w959590.resolve_left t2
        exact fin (w122741 t0 t1) (w680246 t1 w823203) (w049066 t0 w823203) hT
    · have t2 := w967918.resolve_right t1
      have w823203 := w210787.resolve_left t1
      exact fin (w551399 t2 w823203) (w769808 t0 t2) (w049066 t0 w823203) hT
  · have t1 := w248954.resolve_left t0
    have t2 := w308836.resolve_left t0
    have w823203 := w061671.resolve_left t0
    exact fin (w551399 t2 w823203) (w680246 t1 w823203) (w169780 t1 t2) hT

theorem w627243 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) {x y : F} (h : S.w579066 x < S.w579066 y) (d : S.Dir) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  have hy0 : S.w d y ≠ 0 := by simpa using hy
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact zero_lt_iff.mpr hy0
  have hx0 : S.w579066 x ≠ 0 := by simpa using hx
  have w049452 : S.w579066 y ≠ 0 := by simpa using hy
  have hxd : S.w d x ≠ 0 := by simpa using hx
  have hl : w553964 (S.w579066 x) < w553964 (S.w579066 y) := by
    have e := h
    rw [w114375 hx0, w114375 w049452, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
      Prod.Lex.toLex_lt_toLex] at e
    rcases e with e | ⟨-, e⟩
    · simpa using e
    · simp [S.w342915] at e
  rw [w114375 hxd, w114375 hy0, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  left
  simpa [S.size] using hl

theorem w323495 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) {x y : F} (h : S.w579066 (x - y) < S.w579066 y)
    (d : S.Dir) : S.w d x = S.w d y := by
  have e : x = (x - y) + y := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (w627243 S h d)]

theorem w087578 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 p K F D) (c : K) (h : S.w579066 (algebraMap K F c) = 1)
    (d : S.Dir) : S.w d (algebraMap K F c) = 1 := by
  have hc : algebraMap K F c ≠ 0 := by
    intro h0; rw [h0, map_zero] at h; exact zero_ne_one h
  refine w494901 (by simpa using hc) one_ne_zero ?_ ?_
  · rw [S.size, h]
  · rw [S.const d c, ← h, S.w342915]

theorem w737292 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X)
    (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ¬ ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a)
    (w286148 : ∀ i j, i ≠ j → max (S.w579066 (a i)) (S.w579066 (a j)) = n746359 S.w579066 a)
    (hX : X = f670928 D S.w579066 a ^ 2) (hjm : w874362 D S.w579066 S.δ0 a ≤ f670928 D S.w579066 a)
    (w247376 : ∀ k, w743370 D S.w579066 S.δ0 (w021641 k a) ≤ S.w579066 2 * f670928 D S.w579066 a ^ 2)
    (h1 : S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4)
    (e : F) (he : S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a)
    (hK : ∃ c : K, S.w579066 (algebraMap K F c) = 1 ∧ S.w579066 (algebraMap K F c - 1) = 1 ∧
      S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < n746359 S.w579066 a ^ 4)
    (hG : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X) :
    ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a → S.w579066 (a j) = n746359 S.w579066 a →
      ∀ d, S.w d (v132842 D a i j / (a i * a j)) ≤ f670928 D S.w579066 a := by
  intro i j hij hi hj d
  obtain ⟨c, hc1, w009678, hR, hPc⟩ := hK
  have hai : ∀ k, S.w579066 (a k) ≤ n746359 S.w579066 a := fun k =>
    Finset.le_sup (f := fun i => S.w579066 (a i)) (Finset.mem_univ k)
  have hN : n746359 S.w579066 a ≠ 0 := by
    intro h0
    have w783849 := hai 0
    rw [h0] at w783849
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm w783849 zero_le))
  have h2 : S.w579066 (2 : F) < 1 := by simpa using S.small
  have w880662 : 0 < n746359 S.w579066 a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have w393059 : 0 < n746359 S.w579066 a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h4 : ∀ k, S.w579066 (a k ^ 4) ≤ n746359 S.w579066 a ^ 4 := fun k => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hai k) 4
  have w376869 : ∀ k l, S.w579066 (a k ^ 4 * a l ^ 4) ≤ n746359 S.w579066 a ^ 8 := fun k l =>
    calc S.w579066 (a k ^ 4 * a l ^ 4) = S.w579066 (a k ^ 4) * S.w579066 (a l ^ 4) := map_mul _ _ _
      _ ≤ n746359 S.w579066 a ^ 4 * n746359 S.w579066 a ^ 4 := mul_le_mul' (h4 k) (h4 l)
      _ = n746359 S.w579066 a ^ 8 := by rw [← pow_add]
  have w122819 : S.w579066 (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) < n746359 S.w579066 a ^ 4 := by
    have e : (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) ^ 2 = 2 * (a 1 ^ 4 * a 1 ^ 4 +
        a 2 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 1 ^ 4 + a 0 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 3 ^ 4 +
        a 1 ^ 4 * a 2 ^ 4 + a 1 ^ 4 * a 3 ^ 4 + a 2 ^ 4 * a 3 ^ 4) := by
      linear_combination hs.eq
    have hu : S.w579066 (a 1 ^ 4 * a 1 ^ 4 + a 2 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 1 ^ 4 +
        a 0 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 3 ^ 4 + a 1 ^ 4 * a 2 ^ 4 + a 1 ^ 4 * a 3 ^ 4 +
        a 2 ^ 4 * a 3 ^ 4) ≤ n746359 S.w579066 a ^ 8 := by
      repeat' apply Valuation.map_add_le
      all_goals exact w376869 _ _
    have hsq : S.w579066 (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) ^ 2 < (n746359 S.w579066 a ^ 4) ^ 2 := by
      rw [← map_pow, e, map_mul, ← pow_mul]
      calc _ ≤ S.w579066 2 * n746359 S.w579066 a ^ 8 := mul_le_mul' le_rfl hu
        _ < n746359 S.w579066 a ^ 8 := mul_lt_of_lt_one_left w393059 h2
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hsq
  have w387345 : ∀ t, S.w579066 t ≤ n746359 S.w579066 a ^ 4 →
      S.w579066 (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * t) < n746359 S.w579066 a ^ 4 := fun t ht =>
    lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt w122819 (by
      rw [map_mul]
      calc _ ≤ S.w579066 2 * n746359 S.w579066 a ^ 4 := mul_le_mul' le_rfl ht
        _ < n746359 S.w579066 a ^ 4 := mul_lt_of_lt_one_left w880662 h2))
  have hwc := w087578 S c hc1
  have hc' : S.w579066 (algebraMap K F (1 - c)) = 1 := by
    rw [map_sub, map_one, Valuation.map_sub_swap, w009678]
  have w513159 : ∀ d, S.w d (a 0 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.w579066 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
        S.w579066 (algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [map_mul, hc1, one_mul, hR]; exact hPc
    intro d
    rw [w323495 S h d, map_mul, hwc, one_mul]
  have w308868 : ∀ d, S.w d (a 1 ^ 4 - a 2 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.w579066 ((a 1 ^ 4 - a 2 ^ 4) - algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4)) <
        S.w579066 (algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [map_mul, hc', one_mul, hR]
      have e : (a 1 ^ 4 - a 2 ^ 4) - algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4) =
          -((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by
        rw [map_sub, map_one]; ring
      rw [e, Valuation.map_neg]; exact hPc
    intro d
    rw [w323495 S h d, map_mul, w087578 S _ hc', one_mul]
  have w214862 : ∀ d, S.w d (a 0 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.w579066 ((a 0 ^ 4 - a 3 ^ 4) - (a 1 ^ 4 - a 2 ^ 4)) < S.w579066 (a 1 ^ 4 - a 2 ^ 4) := by
      have e : (a 0 ^ 4 - a 3 ^ 4) - (a 1 ^ 4 - a 2 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 1 ^ 4 + a 3 ^ 4) := by ring
      rw [e, h1.2.2]; exact w387345 _ (Valuation.map_add_le _ (h4 1) (h4 3))
    intro d; rw [w323495 S h d, w308868]
  have h13 : ∀ d, S.w d (a 1 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.w579066 ((a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4)) < S.w579066 (a 0 ^ 4 - a 2 ^ 4) := by
      have e : (a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 0 ^ 4 + a 3 ^ 4) := by ring
      rw [e, hR]; exact w387345 _ (Valuation.map_add_le _ (h4 0) (h4 3))
    intro d; rw [w323495 S h d]
  have h23 : ∀ d, S.w d (a 2 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.w579066 ((a 2 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 1 ^ 4)) < S.w579066 (a 0 ^ 4 - a 1 ^ 4) := by
      have e : (a 2 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 0 ^ 4 + a 3 ^ 4) := by ring
      rw [e, h1.1]; exact w387345 _ (Valuation.map_add_le _ (h4 0) (h4 3))
    intro d; rw [w323495 S h d, w513159]
  have hsym : ∀ k l d, S.w d (a k ^ 4 - a l ^ 4) = S.w d (a l ^ 4 - a k ^ 4) := by
    intro k l d; rw [← Valuation.map_neg, neg_sub]
  have hT : S.w d (a i ^ 4 - a j ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact w513159 d | exact rfl | exact w308868 d | exact w214862 d | exact h13 d | exact h23 d
      | exact (hsym _ _ d).trans (w513159 d) | exact hsym _ _ d | exact (hsym _ _ d).trans (w308868 d)
      | exact (hsym _ _ d).trans (w214862 d) | exact (hsym _ _ d).trans (h13 d)
      | exact (hsym _ _ d).trans (h23 d)
  obtain ⟨hy, happ⟩ := he.2 i j hij hi hj
  have hsq : S.w d ((a i ^ 4 - a j ^ 4) ^ 2) = S.w d (a i ^ 8 + a j ^ 8) := by
    have h : S.w579066 ((a i ^ 4 - a j ^ 4) ^ 2 - (a i ^ 8 + a j ^ 8)) < S.w579066 (a i ^ 8 + a j ^ 8) := by
      have e : (a i ^ 4 - a j ^ 4) ^ 2 - (a i ^ 8 + a j ^ 8) = -(2 * (a i ^ 4 * a j ^ 4)) := by
        ring
      rw [e, Valuation.map_neg, map_mul, hy]
      calc _ ≤ S.w579066 2 * n746359 S.w579066 a ^ 8 := mul_le_mul' le_rfl (w376869 i j)
        _ < n746359 S.w579066 a ^ 8 := mul_lt_of_lt_one_left w393059 h2
    exact w323495 S h d
  have hE : S.w579066 (e * (a i ^ 8 + a j ^ 8)) = f670928 D S.w579066 a := by rw [map_mul, hy, he.1]
  have hla : S.w d (v132842 D a i j / (a i * a j)) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    rw [w323495 S (by rw [hE]; exact happ) d, map_mul, ← hsq, map_pow, hT]
  have hG' := hG d
  simp only [map_mul, map_pow, w513159 d, w308868 d] at hG'
  have key : (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) ^ 2 = f670928 D S.w579066 a ^ 2 := by
    rw [← hX, ← hG']
    simp only [mul_pow, pow_succ, pow_zero, one_mul]
    ac_rfl
  rw [hla]
  exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_of_eq key)

end w324649

theorem w823786 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ¬ ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a) :
    (∃ c : K, S.w579066 (algebraMap K F c) = 1 ∧ S.w579066 (algebraMap K F c - 1) = 1 ∧
      S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < n746359 S.w579066 a ^ 4) ∧
    (∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a → S.w579066 (a j) = n746359 S.w579066 a → ∃ κ : K,
      S.w579066 (algebraMap K F κ) = f670928 D S.w579066 a ∧
      S.w579066 (v132842 D a i j / (a i * a j) - algebraMap K F κ) < f670928 D S.w579066 a) := by
  have hN : n746359 S.w579066 a ≠ 0 := by
    have h0 : S.w579066 (a 0) ≤ n746359 S.w579066 a :=
      Finset.le_sup (f := fun i => S.w579066 (a i)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) h0)
  obtain ⟨w286148, hX, hjm, w247376⟩ := w324649.w457214 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO
  have key : (S.w579066 (a 0 ^ 4 - a 1 ^ 4) = n746359 S.w579066 a ^ 4 ∧ S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 (a 1 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4) ∧ ∃ e : F, S.w579066 e * n746359 S.w579066 a ^ 8 = f670928 D S.w579066 a ∧ ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a →
      S.w579066 (a j) = n746359 S.w579066 a → S.w579066 (a i ^ 8 + a j ^ 8) = n746359 S.w579066 a ^ 8 ∧
        S.w579066 (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < f670928 D S.w579066 a := by
    by_cases w264725 : ∀ i, S.w579066 (a i) = n746359 S.w579066 a
    · have w872473 := w324649.w360384 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO w286148 hX hjm w247376 w264725
      have w347094 := w324649.w622920 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO w286148 hX hjm w247376 w264725
      obtain ⟨hP, hR⟩ := w324649.w377551 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO w286148 hX hjm w247376 w264725 w872473 w347094
      have hQ := w324649.w369176 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO w286148 hX hjm w247376 w264725 w872473 w347094
      exact ⟨⟨hP, hR, hQ⟩, w324649.w817275 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO w286148 hX hjm w247376 w264725 w872473 w347094 ⟨hP, hR, hQ⟩⟩
    · have hk : ∃ k, S.w579066 (a k) < n746359 S.w579066 a := by
        push_neg at w264725
        obtain ⟨k, hk⟩ := w264725
        exact ⟨k, lt_of_le_of_ne (Finset.le_sup (f := fun i => S.w579066 (a i)) (Finset.mem_univ k)) hk⟩
      have h1 := w324649.w242182 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO w286148 hX hjm w247376 hk
      exact ⟨h1, w324649.w132321 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO w286148 hX hjm w247376 hk h1⟩
  obtain ⟨h1, e, he⟩ := key
  have he0 := he.1
  have w598901 := he.2
  have hT : f670928 D S.w579066 a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
  have w966046 : 0 < X := zero_lt_iff.mpr ht.1.1
  have w880662 : n746359 S.w579066 a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h => w880662 (by rw [← h1.1, h, map_zero])
  have w221876 : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => w880662 (by rw [← h1.2.1, h, map_zero])
  have w307765 : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => w880662 (by rw [← h1.2.2, h, map_zero])
  have w362760 : e ≠ 0 := by
    rintro rfl
    apply hT
    rw [← he0, map_zero, zero_mul]
  have w748697 : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ w362760) hP0) (pow_ne_zero _ w221876)) w307765
  have w374284 : S.w579066 (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X := by
    simp only [map_mul, map_pow, h1.1, h1.2.1, h1.2.2]
    rw [hX, ← he0, mul_pow, ← pow_mul, ← pow_mul]
    simp only [mul_assoc, ← pow_add]
  have w779249 : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧ S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
    intro d
    by_cases w477685 : ∃ q, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q)
    · exact w324649.w432229 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO w286148 hX hjm w247376 h1 e he d w477685
    · by_cases w682118 : ∃ q, e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1
      · exact w324649.w816290 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO w286148 hX hjm w247376 h1 e he d w477685 w682118
      · exact w324649.w274077 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO w286148 hX hjm w247376 h1 e he d w477685 w682118
  have w967377 : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X := fun d =>
    w876535 S X ht.1.1 ht.1.2.1 (fun d => S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4))) (fun d => by simpa using w748697)
      (fun d => (w779249 d).2) (fun d => by rw [S.size, w374284]) _ w748697 (by rw [w374284]) (fun d => le_rfl) d
  have h2 : ∀ d, S.w d ((a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4)) ≤ 1 := by
    intro d
    have eq : (a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) = (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) / (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) := by
      rw [div_eq_div_iff w221876 w748697]
      ring
    rw [eq, map_div₀, w967377 d, div_le_one₀ w966046]
    exact (w779249 d).1
  have hK := w195890 S a hN h1.1 h1.2.1 h1.2.2 h2
  have h4 := w324649.w737292 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO w286148 hX hjm w247376 h1 e he hK w967377
  refine ⟨hK, w741507 S a hs fun i j hij hi hj => ⟨?_, h4 i j hij hi hj⟩⟩
  obtain ⟨hu, hl⟩ := w598901 i j hij hi hj
  have w573381 : S.w579066 (e * (a i ^ 8 + a j ^ 8)) = f670928 D S.w579066 a := by rw [map_mul, hu, he0]
  have eq : v132842 D a i j / (a i * a j) = e * (a i ^ 8 + a j ^ 8) +
      (v132842 D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) := by ring
  rw [eq, Valuation.map_add_eq_of_lt_left _ (by rw [w573381]; exact hl), w573381]

theorem w240136 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ w553964 γ < w553964 γ' ∨ (w553964 γ = w553964 γ' ∧ w875373 γ' < w875373 γ) := by
  have e : γ < γ' ↔ toLex (w553964 γ, -w875373 γ) < toLex (w553964 γ', -w875373 γ') := by
    conv_lhs => rw [w114375 h, w114375 h']
    rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  rw [e, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only at h2; omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only; omega⟩

theorem w231218 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) {g h : F} (hgh : S.w579066 g < S.w579066 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact absurd hgh (not_lt.mpr zero_le)
  have w735866 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr w735866
  have w173606 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have w537520 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have w586701 : S.w579066 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : w553964 (S.w579066 g) < w553964 (S.w579066 h) := by
    rcases (w240136 w537520 w586701).mp hgh with h1 | ⟨-, h2⟩
    · exact h1
    · rw [S.w342915, S.w342915] at h2
      exact absurd h2 (lt_irrefl 0)
  exact (w240136 w173606 w735866).mpr (Or.inl (by rw [S.size, S.size]; exact hl))

theorem w074054 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (c : K) (hc : S.w579066 (algebraMap K F c) = 1) :
    S.w d (algebraMap K F c) = 1 := by
  have hc0 : algebraMap K F c ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact zero_ne_one hc
  refine w494901 ((Valuation.ne_zero_iff _).mpr hc0) one_ne_zero ?_ ?_
  · rw [S.size, hc]
  · rw [S.const]
    simp [w875373]
    rfl

theorem w615742 {F : Type} [Field F] (v : Valuation F Γ) {x : F} (hx : x ^ 8 = -1) :
    v x = 1 := by
  have w376869 : v x ^ 8 = 1 := by rw [← map_pow, hx, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v x) 1 with h | h | h
  · exact absurd w376869 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd w376869 (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem w052236 {F : Type} [Field F] (v : Valuation F Γ) {p q r : F}
    (h : v (p - q) = v (q - r)) (hq : v q < v p) (hr : v r < v p) : False := by
  have e1 : v (p - q) = v p := Valuation.map_sub_eq_of_lt_left v hq
  have w694113 : v (q - r) < v p := Valuation.map_sub_lt v hq hr
  rw [← h, e1] at w694113
  exact lt_irrefl _ w694113

theorem w522202 {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1) {p q : F}
    {T : Γ} (hT : T ≠ 0) (hp : v p = T) (hq : v q = T) (hd : v (p - q) = T) :
    v (p ^ 2 - q ^ 2) = T ^ 2 ∧ v (p ^ 2 + q ^ 2) = T ^ 2 := by
  have w944431 : 0 < T * T := zero_lt_iff.mpr (mul_ne_zero hT hT)
  have hsq : v ((p - q) ^ 2) = T ^ 2 := by rw [map_pow, hd]
  have hs1 : v (2 * q * (p - q)) < v ((p - q) ^ 2) := by
    rw [hsq, map_mul, map_mul, hq, hd, mul_assoc, sq]
    exact mul_lt_of_lt_one_left w944431 h2
  have w344415 : v (2 * p * q) < v ((p - q) ^ 2) := by
    rw [hsq, map_mul, map_mul, hp, hq, mul_assoc, sq]
    exact mul_lt_of_lt_one_left w944431 h2
  constructor
  · have e : p ^ 2 - q ^ 2 = (p - q) ^ 2 + 2 * q * (p - q) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left v hs1, hsq]
  · have e : p ^ 2 + q ^ 2 = (p - q) ^ 2 + 2 * p * q := by ring
    rw [e, Valuation.map_add_eq_of_lt_left v w344415, hsq]

theorem w402493 (x : Fin 4 → Γ) (B : Γ) (hle : ∀ k, x k ≤ B) (hex : ∃ k, x k = B)
    (w744651 : ¬ (x 1 < x 0 ∧ x 2 < x 0)) (T1 : ¬ (x 0 < x 1 ∧ x 2 < x 1))
    (w074002 : ¬ (x 0 < x 2 ∧ x 1 < x 2)) (U : ¬ (x 0 < x 3 ∧ x 1 < x 3 ∧ x 2 < x 3))
    (w442522 : ¬ (x 0 = B ∧ x 1 = B ∧ x 2 < B ∧ x 3 < B))
    (w654927 : ¬ (x 0 = B ∧ x 2 = B ∧ x 1 < B ∧ x 3 < B))
    (w460001 : ¬ (x 1 = B ∧ x 2 = B ∧ x 0 < B ∧ x 3 < B))
    (i j : Fin 4) (hij : i ≠ j) (hi : x i < B) (hj : x j < B) : False := by
  have hN : ¬ (x 0 < B ∧ x 1 < B ∧ x 2 < B ∧ x 3 < B) := by
    rintro ⟨a0, a1, a2, a3⟩
    obtain ⟨m, hm⟩ := hex
    fin_cases m <;> simp_all
  clear hex
  have w702372 := hle 0
  have l1 := hle 1
  have w079641 := hle 2
  have w166225 := hle 3
  clear hle
  rcases w702372.lt_or_eq with h0 | h0 <;> rcases l1.lt_or_eq with h1 | h1 <;>
    rcases w079641.lt_or_eq with h2 | h2 <;> rcases w166225.lt_or_eq with h3 | h3 <;>
    fin_cases i <;> fin_cases j <;> simp_all

theorem w192013 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) (B : Γ)
    (hB : B ≠ 0) (h2 : v 2 < 1) (hle : ∀ k, v (b k) ≤ B) (hex : ∃ k, v (b k) = B)
    (heq : b 0 ^ 2 + b 3 ^ 2 = b 1 ^ 2 + b 2 ^ 2)
    (h1 : v (b 0 - b 1) = v (b 0 - b 2)) (h3 : v (b 2 - b 1) = v (b 0 - b 2))
    (i j : Fin 4) (hij : i ≠ j) (hi : v (b i) < B) (hj : v (b j) < B) : False := by
  have w931234 : v (b 1 - b 0) = v (b 0 - b 2) := by rw [Valuation.map_sub_swap, h1]
  have w824796 : v (b 1 - b 2) = v (b 0 - b 2) := by rw [Valuation.map_sub_swap, h3]
  have w638318 : v (b 2 - b 0) = v (b 0 - b 2) := Valuation.map_sub_swap _ _ _
  have w744651 : ¬ (v (b 1) < v (b 0) ∧ v (b 2) < v (b 0)) := fun ⟨hq, hr⟩ =>
    w052236 v (p := b 0) (q := b 1) (r := b 2) (by rw [h1, w824796]) hq hr
  have T1 : ¬ (v (b 0) < v (b 1) ∧ v (b 2) < v (b 1)) := fun ⟨hq, hr⟩ =>
    w052236 v (p := b 1) (q := b 0) (r := b 2) (by rw [w931234]) hq hr
  have w074002 : ¬ (v (b 0) < v (b 2) ∧ v (b 1) < v (b 2)) := fun ⟨hq, hr⟩ =>
    w052236 v (p := b 2) (q := b 0) (r := b 1) (by rw [w638318, h1]) hq hr
  have w251207 : ∀ k l, v (b k) < v (b l) → v (b k ^ 2) < v (b l ^ 2) := fun k l h => by
    rw [map_pow, map_pow]
    exact pow_lt_pow_left₀ h zero_le (by norm_num)
  have U : ¬ (v (b 0) < v (b 3) ∧ v (b 1) < v (b 3) ∧ v (b 2) < v (b 3)) := by
    rintro ⟨w586492, g1, g2⟩
    have e : b 3 ^ 2 = b 1 ^ 2 + b 2 ^ 2 - b 0 ^ 2 := by linear_combination heq
    have := Valuation.map_sub_lt v (Valuation.map_add_lt v (w251207 1 3 g1) (w251207 2 3 g2))
      (w251207 0 3 w586492)
    rw [← e] at this
    exact lt_irrefl _ this
  have small : ∀ k l, v (b k) < B → v (b l) < B →
      v (b k ^ 2 - b l ^ 2) < B ^ 2 ∧ v (b k ^ 2 + b l ^ 2) < B ^ 2 := fun k l hk hl => by
    have hk' : v (b k ^ 2) < B ^ 2 := by
      rw [map_pow]; exact pow_lt_pow_left₀ hk zero_le (by norm_num)
    have hl' : v (b l ^ 2) < B ^ 2 := by
      rw [map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    exact ⟨Valuation.map_sub_lt v hk' hl', Valuation.map_add_lt v hk' hl'⟩
  have w442522 : ¬ (v (b 0) = B ∧ v (b 1) = B ∧ v (b 2) < B ∧ v (b 3) < B) := by
    rintro ⟨w586492, g1, g2, w731638⟩
    have hV : v (b 0 - b 2) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [w586492]; exact g2), w586492]
    have := (w522202 v h2 hB w586492 g1 (h1.trans hV)).1
    have e : b 0 ^ 2 - b 1 ^ 2 = b 2 ^ 2 - b 3 ^ 2 := by linear_combination heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 2 3 g2 w731638).1)
  have w654927 : ¬ (v (b 0) = B ∧ v (b 2) = B ∧ v (b 1) < B ∧ v (b 3) < B) := by
    rintro ⟨w586492, g2, g1, w731638⟩
    have hV : v (b 0 - b 1) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [w586492]; exact g1), w586492]
    have := (w522202 v h2 hB w586492 g2 (h1.symm.trans hV)).1
    have e : b 0 ^ 2 - b 2 ^ 2 = b 1 ^ 2 - b 3 ^ 2 := by linear_combination heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 1 3 g1 w731638).1)
  have w460001 : ¬ (v (b 1) = B ∧ v (b 2) = B ∧ v (b 0) < B ∧ v (b 3) < B) := by
    rintro ⟨g1, g2, w586492, w731638⟩
    have hV : v (b 1 - b 0) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [g1]; exact w586492), g1]
    have := (w522202 v h2 hB g2 g1 (h3.trans (w931234.symm.trans hV))).2
    have e : b 2 ^ 2 + b 1 ^ 2 = b 0 ^ 2 + b 3 ^ 2 := by linear_combination -heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 0 3 w586492 w731638).2)
  exact w402493 (fun k => v (b k)) B hle hex w744651 T1 w074002 U w442522 w654927 w460001 i j hij hi hj

theorem w270691 {F : Type} [Field F] (v : Valuation F Γ) (a b : Fin 4 → F)
    (h1 : ∀ k, ∃ l, v (b k) = v (a l)) (h2 : ∀ l, ∃ k, v (a l) = v (b k)) :
    n746359 v b = n746359 v a := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    obtain ⟨l, hl⟩ := h1 k
    rw [hl]
    exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ l)
  · refine Finset.sup_le fun l _ => ?_
    obtain ⟨k, hk⟩ := h2 l
    rw [hk]
    exact Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ k)

theorem w042862 {F : Type} [Field F] (v : Valuation F Γ) (a b : Fin 4 → F)
    (i j : Fin 4) (hij : i ≠ j) (hi : v (b 0) = v (a i)) (hj : v (b 1) = v (a j))
    (hn : n746359 v b = n746359 v a) (ha : n746359 v a ≠ 0)
    (hno : ∀ i j, i ≠ j → v (a i) < n746359 v a → v (a j) < n746359 v a → False) : ¬ e721402 v b < 1 := by
  intro h
  unfold e721402 at h
  rw [hn, div_lt_one₀ (zero_lt_iff.mpr ha), max_lt_iff, hi, hj] at h
  exact hno i j hij h.1 h.2

theorem w649430 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hO : ¬ ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a)
    (hK : (∃ c : K, S.w579066 (algebraMap K F c) = 1 ∧ S.w579066 (algebraMap K F c - 1) = 1 ∧
      S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < n746359 S.w579066 a ^ 4)) :
    ∀ d q, ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1 := by
  intro d
  obtain ⟨c, hc1, w009678, hB0, hlt⟩ := hK
  have h2 : S.w d 2 < 1 := by
    have := w231218 S d (g := 2) (h := 1) (by rw [map_one]; simpa using S.small)
    rwa [map_one] at this
  have w714430 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ : S.w d (algebraMap K F z) = 1 := w615742 _ w714430
  have w144612 : S.w d (algebraMap K F c) = 1 := w074054 S d c hc1
  have w101430 : S.w d (algebraMap K F c - 1) = 1 := by
    rw [← map_one (algebraMap K F), ← map_sub]
    exact w074054 S d _ (by rw [map_sub, map_one]; exact w009678)
  have hlt' : S.w d ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
      S.w d (a 0 ^ 4 - a 2 ^ 4) := w231218 S d (by rw [hB0]; exact hlt)
  have e1 : S.w d (a 0 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have e : a 0 ^ 4 - a 1 ^ 4 = algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4) +
        ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by ring
    have h' : S.w d (algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
      rw [map_mul, w144612, one_mul]
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h']; exact hlt'), h']
  have w694113 : S.w d (a 2 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have e : a 2 ^ 4 - a 1 ^ 4 = (algebraMap K F c - 1) * (a 0 ^ 4 - a 2 ^ 4) +
        ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by ring
    have h' : S.w d ((algebraMap K F c - 1) * (a 0 ^ 4 - a 2 ^ 4)) =
        S.w d (a 0 ^ 4 - a 2 ^ 4) := by
      rw [map_mul, w101430, one_mul]
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h']; exact hlt'), h']
  have hle : ∀ k, S.w d (a k) ≤ n746359 (S.w d) a := fun k =>
    Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ k)
  have hnA : n746359 (S.w d) a ≠ 0 := by
    intro h
    have := hle 0
    rw [h] at this
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm this zero_le))
  have hno : ∀ i j, i ≠ j → S.w d (a i) < n746359 (S.w d) a → S.w d (a j) < n746359 (S.w d) a →
      False := by
    intro i j hij hi hj
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w d (a i))
    refine w192013 (S.w d) (fun k => a k ^ 4) (n746359 (S.w d) a ^ 4) (pow_ne_zero _ hnA)
      h2 (fun k => ?_) ⟨m, ?_⟩ ?_ e1 w694113 i j hij ?_ ?_
    · simp only [map_pow]
      exact pow_le_pow_left₀ zero_le (hle k) 4
    · simp only [map_pow]
      have hm' : n746359 (S.w d) a = S.w d (a m) := hm
      rw [hm']
    · have := hs.eq
      linear_combination this
    · simp only [map_pow]
      exact pow_lt_pow_left₀ hi zero_le (by norm_num)
    · simp only [map_pow]
      exact pow_lt_pow_left₀ hj zero_le (by norm_num)
  rintro ⟨i, s⟩
  fin_cases i <;> cases s
  · exact w042862 _ a _ 0 1 (by decide) (by simp [v157470, v992182, w002935])
      (by simp [v157470, v992182, w002935]) (by simp [v157470, v992182, w002935]) hnA hno
  · exact w042862 _ a _ 2 3 (by decide) (by simp [v157470, v992182, w002935, w023256])
      (by simp [v157470, v992182, w002935, w023256])
      (w270691 _ a _
        (fun k => by fin_cases k <;> simp [v157470, v992182, w002935, w023256, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [v157470, v992182, w002935, w023256, Fin.exists_fin_succ]))
      hnA hno
  · exact w042862 _ a _ 0 2 (by decide) (by simp [v157470, v992182, w002935])
      (by simp [v157470, v992182, w002935])
      (w270691 _ a _
        (fun k => by fin_cases k <;> simp [v157470, v992182, w002935, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [v157470, v992182, w002935, Fin.exists_fin_succ]))
      hnA hno
  · exact w042862 _ a _ 1 3 (by decide) (by simp [v157470, v992182, w002935, w023256])
      (by simp [v157470, v992182, w002935, w023256])
      (w270691 _ a _
        (fun k => by fin_cases k <;> simp [v157470, v992182, w002935, w023256, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [v157470, v992182, w002935, w023256, Fin.exists_fin_succ]))
      hnA hno
  · exact w042862 _ a _ 0 3 (by decide) (by simp [v157470, v992182, w002935])
      (by simp [v157470, v992182, w002935, hζ])
      (w270691 _ a _
        (fun k => by fin_cases k <;> simp [v157470, v992182, w002935, hζ, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [v157470, v992182, w002935, hζ, Fin.exists_fin_succ]))
      hnA hno
  · exact w042862 _ a _ 2 1 (by decide) (by simp [v157470, v992182, w002935, w023256])
      (by simp [v157470, v992182, w002935, w023256, hζ])
      (w270691 _ a _
        (fun k => by fin_cases k <;> simp [v157470, v992182, w002935, w023256, hζ, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [v157470, v992182, w002935, w023256, hζ, Fin.exists_fin_succ]))
      hnA hno

theorem w445592 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : w553964 γ < w553964 γ') :
    γ < γ' := by
  rw [w114375 h, w114375 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem w054665 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : w875373 γ = 0)
    (ho' : w875373 γ' = 0) (hlt : γ < γ') : w553964 γ < w553964 γ' := by
  rw [w114375 h, w114375 h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex] at hlt
  rcases hlt with hlt | ⟨-, hlt⟩
  · exact hlt
  · simp only at hlt
    omega

theorem w016206 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.w579066 (algebraMap K F c) := by
  by_cases hc : algebraMap K F c = 0
  · rw [hc, map_zero, map_zero]
  · exact w494901 (by simpa using hc) (by simpa using hc) (S.size d _)
      (by rw [S.const d c, S.w342915])

theorem w076460 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) {x y : F}
    (h : S.w579066 x < S.w579066 y) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  by_cases hx : x = 0
  · subst hx
    rw [map_zero]
    exact zero_lt_iff.mpr (by simpa using hy)
  · apply w445592 (by simpa using hx) (by simpa using hy)
    rw [S.size, S.size]
    exact w054665 (by simpa using hx) (by simpa using hy) (S.w342915 x) (S.w342915 y) h

theorem w599137 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F}
    (h : ζ ^ 8 = -1) : w ζ = 1 := by
  have w376869 : w ζ ^ 8 = 1 := by rw [← map_pow, h, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with hl | he | hg
  · exact absurd w376869 (ne_of_lt (pow_lt_one₀ zero_le hl (by norm_num)))
  · exact he
  · exact absurd w376869 (ne_of_gt (one_lt_pow₀ hg (by norm_num)))

theorem w068010 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ σ : Fin 4 → Fin 4, Function.Bijective σ ∧ ∃ u : Fin 4 → F, (∀ k, u k = 1 ∨ u k = ζ) ∧
      ∀ k, v157470 a ζ q k = u k * a (σ k) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [v157470, v992182, w002935]⟩
  · exact ⟨![2, 3, 0, 1], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [v157470, v992182, w002935, w023256]⟩
  · exact ⟨![0, 2, 1, 3], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [v157470, v992182, w002935]⟩
  · exact ⟨![1, 3, 0, 2], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [v157470, v992182, w002935, w023256]⟩
  · exact ⟨![0, 3, 2, 1], by decide, ![1, ζ, 1, ζ], fun k => by fin_cases k <;> simp,
      fun k => by fin_cases k <;> simp [v157470, v992182, w002935]⟩
  · exact ⟨![2, 1, 0, 3], by decide, ![1, ζ, 1, ζ], fun k => by fin_cases k <;> simp,
      fun k => by fin_cases k <;> simp [v157470, v992182, w002935, w023256]⟩

theorem w412552 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (q : Fin 3 × Bool) :
    ∃ σ : Fin 4 → Fin 4, Function.Bijective σ ∧
      (∀ k, w (v157470 a (algebraMap K F z) q k) = w (a (σ k))) ∧
      ∀ k l, w (v132842 D (v157470 a (algebraMap K F z) q) k l) = w (v132842 D a (σ k) (σ l)) := by
  obtain ⟨σ, hσ, u, hu, hb⟩ := w068010 a (algebraMap K F z) q
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw : ∀ k, w (u k) = 1 := fun k => by
    rcases hu k with h | h
    · rw [h, map_one]
    · rw [h]
      exact w599137 w hζ
  have hD : ∀ k, D (u k) = 0 := fun k => by
    rcases hu k with h | h
    · rw [h, Derivation.map_one_eq_zero]
    · rw [h, Derivation.map_algebraMap]
  refine ⟨σ, hσ, fun k => by rw [hb, map_mul, hw, one_mul], fun k l => ?_⟩
  have e : v132842 D (v157470 a (algebraMap K F z) q) k l = u k * u l * v132842 D a (σ k) (σ l) := by
    simp only [v132842, hb, Derivation.leibniz, hD, smul_eq_mul]
    ring
  rw [e, map_mul, map_mul, hw, hw, one_mul, one_mul]

theorem w400922 {F : Type} [Field F] (w : Valuation F Γ) (a b : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : Function.Bijective σ) (hb : ∀ k, w (b k) = w (a (σ k))) :
    n746359 w b = n746359 w a := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun k _ => by
      rw [hb]
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ k))
  · exact Finset.sup_le fun k _ => by
      obtain ⟨j, rfl⟩ := hσ.2 k
      rw [← hb]
      exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem w979047 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (N : Γ) (hN : N ≠ 0) (hnA : n746359 w b = N) (h0 : w (b 0) ≤ N) (h1 : w (b 1) ≤ N)
    (h : ¬ e721402 w b < 1) : w (b 0) = N ∨ w (b 1) = N := by
  unfold e721402 at h
  rw [hnA, div_lt_one₀ (zero_lt_iff.mpr hN), not_lt] at h
  rcases max_choice (w (b 0)) (w (b 1)) with e | e
  · rw [e] at h
    exact Or.inl (le_antisymm h0 h)
  · rw [e] at h
    exact Or.inr (le_antisymm h1 h)

theorem w034409 {P : Fin 4 → Prop} (e1 : P 0 ∨ P 1) (e2 : P 0 ∨ P 2)
    (w694113 : P 0 ∨ P 3) (w033666 : P 2 ∨ P 3) (w574061 : P 1 ∨ P 3) (w727708 : P 2 ∨ P 1) :
    ∀ k l, k ≠ l → P k ∨ P l := by
  intro k l w794563
  fin_cases k <;> fin_cases l <;> simp at w794563 ⊢ <;> tauto

theorem w310869 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (a : Fin 4 → F) (w713276 : ∀ i, a i ≠ 0)
    (i j : Fin 4) (κ : K) (hκ : S.w579066 (algebraMap K F κ) = f670928 D S.w579066 a)
    (hl : S.w579066 (v132842 D a i j / (a i * a j) - algebraMap K F κ) < f670928 D S.w579066 a) :
    S.w d (v132842 D a i j) = f670928 D S.w579066 a * (S.w d (a i) * S.w d (a j)) := by
  rw [← hκ] at hl
  have h2 := w076460 S d hl
  have h3 := (S.w d).map_add_eq_of_lt_left h2
  rw [add_sub_cancel, w016206, hκ] at h3
  have e : v132842 D a i j = v132842 D a i j / (a i * a j) * (a i * a j) :=
    (div_mul_cancel₀ _ (mul_ne_zero (w713276 i) (w713276 j))).symm
  rw [e, map_mul, h3, map_mul]

theorem w729352 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ¬ ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a)
    (hK : (∃ c : K, S.w579066 (algebraMap K F c) = 1 ∧ S.w579066 (algebraMap K F c - 1) = 1 ∧
      S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < n746359 S.w579066 a ^ 4) ∧
    (∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a → S.w579066 (a j) = n746359 S.w579066 a → ∃ κ : K,
      S.w579066 (algebraMap K F κ) = f670928 D S.w579066 a ∧
      S.w579066 (v132842 D a i j / (a i * a j) - algebraMap K F κ) < f670928 D S.w579066 a))
    (hF : ∀ d q, ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1) :
    ∀ d q, ¬ w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) := by
  intro d q0 w221876
  have w713276 : ∀ i, a i ≠ 0 := hs.ne
  have hX : X ≠ 0 := ht.1.1
  have w371983 : f670928 D S.w579066 a ≠ 0 := by
    intro h0
    apply hX
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hN : n746359 (S.w d) a ≠ 0 := by
    intro h0
    have : S.w d (a 0) ≤ n746359 (S.w d) a :=
      Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 0)
    rw [h0] at this
    exact w713276 0 (by simpa using le_antisymm this zero_le)
  have hsub : ∀ k, S.w579066 (a k) ≠ n746359 S.w579066 a → S.w d (a k) ≠ n746359 (S.w d) a := by
    intro k hk
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w579066 (a i))
    have h1 : S.w579066 (a k) < S.w579066 (a m) := by
      rw [← hm]
      exact lt_of_le_of_ne (Finset.le_sup (f := fun i => S.w579066 (a i)) (Finset.mem_univ k)) hk
    have h2 := w076460 S d h1
    exact ne_of_lt (lt_of_lt_of_le h2
      (Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ m)))
  have hG : ∀ q, S.w d (v157470 a (algebraMap K F z) q 0) = n746359 (S.w d) a ∨
      S.w d (v157470 a (algebraMap K F z) q 1) = n746359 (S.w d) a := by
    intro q
    obtain ⟨σ, hσ, hwb, -⟩ := w412552 D (S.w d) a z hz q
    have hnA := w400922 (S.w d) a _ σ hσ hwb
    refine w979047 (S.w d) _ _ hN hnA ?_ ?_ (hF d q)
    · rw [hwb]
      exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ _)
    · rw [hwb]
      exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ _)
  have w175387 : S.w d (algebraMap K F z) = 1 :=
    w599137 _ (by rw [← map_pow, hz, map_neg, map_one])
  have w078156 : ∀ k l, k ≠ l → S.w d (a k) = n746359 (S.w d) a ∨ S.w d (a l) = n746359 (S.w d) a := by
    have e1 := hG (0, false)
    have e2 := hG (1, false)
    have w694113 := hG (2, false)
    have w033666 := hG (0, true)
    have w574061 := hG (1, true)
    have w727708 := hG (2, true)
    simp [v157470, v992182, w002935, w023256, w175387] at e1 e2 w694113 w033666 w574061 w727708
    exact w034409 (P := fun i => S.w d (a i) = n746359 (S.w d) a) e1 e2 w694113 w033666 w574061 w727708
  have w926297 : ∀ i j, i ≠ j → S.w d (a i) = n746359 (S.w d) a → S.w d (a j) = n746359 (S.w d) a →
      f670928 D S.w579066 a * n746359 (S.w d) a ^ 2 ≤ S.w d (v132842 D a i j) := by
    intro i j hij hi hj
    have w802658 : S.w579066 (a i) = n746359 S.w579066 a := by
      by_contra h
      exact hsub i h hi
    have hj0 : S.w579066 (a j) = n746359 S.w579066 a := by
      by_contra h
      exact hsub j h hj
    obtain ⟨κ, hκ, hl⟩ := hK.2 i j hij w802658 hj0
    rw [w310869 S d a w713276 i j κ hκ hl, hi, hj, sq]
  have w548221 : ∀ q, f670928 D S.w579066 a ≤ o153732 D (S.w d) (v157470 a (algebraMap K F z) q) := by
    intro q
    obtain ⟨σ, hσ, hwb, w618899⟩ := w412552 D (S.w d) a z hz q
    have hnA := w400922 (S.w d) a _ σ hσ hwb
    have hnn : o153732 D (S.w d) (v157470 a (algebraMap K F z) q) =
        max (S.w d (v132842 D a (σ 0) (σ 1))) (S.w d (v132842 D a (σ 2) (σ 3))) / n746359 (S.w d) a ^ 2 := by
      unfold o153732
      rw [hnA, w618899, w618899]
    rw [hnn, le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hN))]
    by_cases w254759 : S.w d (a (σ 0)) = n746359 (S.w d) a ∧ S.w d (a (σ 1)) = n746359 (S.w d) a
    · exact le_trans (w926297 _ _ (hσ.1.ne (by decide)) w254759.1 w254759.2) (le_max_left _ _)
    · have hx : ∃ x, ¬ S.w d (a x) = n746359 (S.w d) a ∧ x ≠ σ 2 ∧ x ≠ σ 3 := by
        by_cases h0 : S.w d (a (σ 0)) = n746359 (S.w d) a
        · exact ⟨σ 1, fun h => w254759 ⟨h0, h⟩, hσ.1.ne (by decide), hσ.1.ne (by decide)⟩
        · exact ⟨σ 0, h0, hσ.1.ne (by decide), hσ.1.ne (by decide)⟩
      obtain ⟨x, hx, hx2, hx3⟩ := hx
      have h2 := (w078156 x (σ 2) hx2).resolve_left hx
      have h3 := (w078156 x (σ 3) hx3).resolve_left hx
      exact le_trans (w926297 _ _ (hσ.1.ne (by decide)) h2 h3) (le_max_right _ _)
  have h : ∃ q, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q) := ⟨q0, w221876⟩
  have hq := h.choose_spec
  set b := v157470 a (algebraMap K F z) h.choose with w860044
  have hxi : w486531 D (S.w d) (S.δ d) a (algebraMap K F z) = w211410 D (S.w d) (S.δ d) b := by
    unfold w486531
    rw [dif_pos h]
  unfold w022940 at hq
  rw [if_neg (hF d h.choose)] at hq
  have hlt : o153732 D (S.w d) b < f670928 D (S.w d) b := hq.2.2.1
  have hz2 : (o153732 D (S.w d) b * f670928 D (S.w d) b) ^ 2 ≤ w211410 D (S.w d) (S.δ d) b := by
    unfold w211410
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have w700477 : w211410 D (S.w d) (S.δ d) b ≤ f670928 D S.w579066 a ^ 4 := by
    rw [← hxi, ← hB]
    exact ht.1.2.2.2 d
  have hk := w548221 h.choose
  have hpos : 0 < f670928 D S.w579066 a := zero_lt_iff.mpr w371983
  have hm : f670928 D S.w579066 a * f670928 D S.w579066 a < o153732 D (S.w d) b * f670928 D (S.w d) b :=
    calc f670928 D S.w579066 a * f670928 D S.w579066 a ≤ o153732 D (S.w d) b * f670928 D S.w579066 a :=
          mul_le_mul_of_nonneg_right hk zero_le
      _ < o153732 D (S.w d) b * f670928 D (S.w d) b :=
        mul_lt_mul_of_pos_left (lt_of_le_of_lt hk hlt) (lt_of_lt_of_le hpos hk)
  have w304552 := pow_lt_pow_left₀ hm zero_le (n := 2) (by norm_num)
  rw [← sq, ← pow_mul] at w304552
  exact absurd (lt_of_lt_of_le w304552 (le_trans hz2 w700477)) (lt_irrefl _)

theorem w287612 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hle : γ ≤ γ') :
    w553964 γ ≤ w553964 γ' := by
  have e : γ ≤ γ' ↔ toLex (w553964 γ, -w875373 γ) ≤ toLex (w553964 γ', -w875373 γ') := by
    conv_lhs => rw [w114375 h, w114375 h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rcases Prod.Lex.toLex_le_toLex.mp (e.mp hle) with h1 | ⟨h2, -⟩
  · exact h1.le
  · exact h2.le

theorem w443518 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : w553964 γ < w553964 γ') :
    γ < γ' :=
  lt_of_not_ge fun hle => absurd (w287612 h' h hle) (not_le.mpr hl)

theorem w994658 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hle : S.w d g ≤ S.w d h) : S.w579066 g ≤ S.w579066 h := by
  have hg0 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have w767044 : S.w579066 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : w553964 (S.w579066 g) ≤ w553964 (S.w579066 h) := by
    rw [← S.size d g, ← S.size d h]
    exact w287612 ((Valuation.ne_zero_iff _).mpr hg)
      ((Valuation.ne_zero_iff _).mpr hh) hle
  rcases hl.lt_or_eq with hl | hl
  · exact (w443518 hg0 w767044 hl).le
  · exact (w494901 hg0 w767044 hl (by rw [S.w342915, S.w342915])).le

theorem w070132 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hlt : S.w579066 g < S.w579066 h) : S.w d g < S.w d h := by
  have hg0 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have w767044 : S.w579066 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : w553964 (S.w579066 g) < w553964 (S.w579066 h) := by
    rcases (w287612 hg0 w767044 hlt.le).lt_or_eq with hl | hl
    · exact hl
    · exact absurd (w494901 hg0 w767044 hl (by rw [S.w342915, S.w342915])) hlt.ne
  apply w443518 ((Valuation.ne_zero_iff _).mpr hg)
    ((Valuation.ne_zero_iff _).mpr hh)
  rw [S.size d g, S.size d h]
  exact hl

theorem w625887 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (i : Fin 4) (hi : S.w d (a i) = n746359 (S.w d) a) : S.w579066 (a i) = n746359 S.w579066 a := by
  apply le_antisymm (Finset.le_sup (f := fun k => S.w579066 (a k)) (Finset.mem_univ i))
  apply Finset.sup_le
  intro k _
  apply w994658 S d (ha k) (ha i)
  rw [hi]
  exact Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)

theorem w022744 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (i j : Fin 4) (h : n746359 w a ≤ max (w (a i)) (w (a j))) :
    w (a i) = n746359 w a ∨ w (a j) = n746359 w a := by
  have hi : w (a i) ≤ n746359 w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have hj : w (a j) ≤ n746359 w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ j)
  rcases max_choice (w (a i)) (w (a j)) with e | e
  · rw [e] at h
    exact Or.inl (le_antisymm hi h)
  · rw [e] at h
    exact Or.inr (le_antisymm hj h)

theorem w236394 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) (h : ¬ e721402 w a < 1) : n746359 w a ≤ max (w (a 0)) (w (a 1)) := by
  have hpos : 0 < n746359 w a :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha))
      (Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0))
  unfold e721402 at h
  rw [div_lt_one₀ hpos] at h
  exact not_lt.mp h

theorem w066489 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    n746359 w a ≤ n746359 w (w023256 a) := by
  apply Finset.sup_le
  intro k _
  have e : a k = w023256 a (k + 2) := by fin_cases k <;> rfl
  rw [e]
  exact Finset.le_sup (f := fun k => w (w023256 a k)) (Finset.mem_univ _)

theorem w819449 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (a : Fin 4 → F) (X : Γ) (ha : ∀ i, a i ≠ 0)
    (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hK : ∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a → S.w579066 (a j) = n746359 S.w579066 a → ∃ κ : K,
      S.w579066 (algebraMap K F κ) = f670928 D S.w579066 a ∧
      S.w579066 (v132842 D a i j / (a i * a j) - algebraMap K F κ) < f670928 D S.w579066 a)
    (d : S.Dir) (i j : Fin 4) (hij : i ≠ j) (hi : S.w d (a i) = n746359 (S.w d) a)
    (hj : S.w d (a j) = n746359 (S.w d) a) : X ^ 2 ≤ f670928 D (S.w d) a ^ 4 := by
  rw [hB]
  apply pow_le_pow_left'
  obtain ⟨κ, hκ, hr⟩ :=
    hK i j hij (w625887 S d a ha i hi) (w625887 S d a ha j hj)
  by_cases w336326 : algebraMap K F κ = 0
  · rw [← hκ, w336326, map_zero]
    exact zero_le
  have w171187 : S.w d (algebraMap K F κ) = S.w579066 (algebraMap K F κ) :=
    w494901 ((Valuation.ne_zero_iff _).mpr w336326) ((Valuation.ne_zero_iff _).mpr w336326)
      (S.size d _) (by rw [S.const, S.w342915])
  have hwr : S.w d (v132842 D a i j / (a i * a j)) = S.w d (algebraMap K F κ) := by
    apply Valuation.map_eq_of_sub_lt
    by_cases hz : v132842 D a i j / (a i * a j) - algebraMap K F κ = 0
    · rw [hz, map_zero]
      exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr w336326)
    · exact w070132 S d hz w336326 (by rw [hκ]; exact hr)
  have w618899 : v132842 D a i j = v132842 D a i j / (a i * a j) * (a i * a j) :=
    (div_mul_cancel₀ _ (mul_ne_zero (ha i) (ha j))).symm
  have hN : n746359 (S.w d) a ≠ 0 := hi ▸ (Valuation.ne_zero_iff _).mpr (ha i)
  rw [← hκ, ← w171187, ← hwr]
  unfold f670928
  rw [le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hN))]
  calc S.w d (v132842 D a i j / (a i * a j)) * n746359 (S.w d) a ^ 2 = S.w d (v132842 D a i j) := by
        rw [w618899, map_mul, map_mul, hi, hj, sq, div_mul_cancel₀ _ (mul_ne_zero (ha i) (ha j))]
    _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (v132842 D a q.1 q.2))
        (Finset.mem_univ (i, j))

theorem w863843 (w831082 : v667774) (w436837 : Choice) (w833363 : v108580) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : v895175 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : w897359 D a) (ht : Top S a (algebraMap K F z) X) (ho : v426013 D S.w579066 S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ e721402 S.w579066 (v157470 a (algebraMap K F z) q) < 1) (hB : X ^ 2 = f670928 D S.w579066 a ^ 4)
    (hO : ¬ ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a)
    (hK : (∃ c : K, S.w579066 (algebraMap K F c) = 1 ∧ S.w579066 (algebraMap K F c - 1) = 1 ∧
      S.w579066 (a 0 ^ 4 - a 2 ^ 4) = n746359 S.w579066 a ^ 4 ∧
      S.w579066 ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < n746359 S.w579066 a ^ 4) ∧
    (∀ i j, i ≠ j → S.w579066 (a i) = n746359 S.w579066 a → S.w579066 (a j) = n746359 S.w579066 a → ∃ κ : K,
      S.w579066 (algebraMap K F κ) = f670928 D S.w579066 a ∧
      S.w579066 (v132842 D a i j / (a i * a j) - algebraMap K F κ) < f670928 D S.w579066 a))
    (hF : ∀ d q, ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1)
    (hG : ∀ d q, ¬ w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q)) :
    ∀ d, X ^ 2 ≤ f670928 D (S.w d) a ^ 4 := by
  intro d
  have ha := hs.ne
  have e0 : v157470 a (algebraMap K F z) (0, false) = a := by simp [v157470, v992182, w002935]
  have e1 : v157470 a (algebraMap K F z) (0, true) = w023256 a := by simp [v157470, v992182, w002935]
  have w254759 := hF d (0, false)
  have h23 := hF d (0, true)
  rw [e0] at w254759
  rw [e1] at h23
  have w520238 := w022744 (S.w d) a 0 1 (w236394 (S.w d) a (ha 0) w254759)
  have w601984 : S.w d (a 2) = n746359 (S.w d) a ∨ S.w d (a 3) = n746359 (S.w d) a := by
    apply w022744 (S.w d) a 2 3
    exact le_trans (w066489 (S.w d) a)
      (w236394 (S.w d) (w023256 a) (ha 2) h23)
  have st := w819449 S a X ha hB hK.2 d
  rcases w520238 with h0 | h0 <;> rcases w601984 with h2 | h2
  · exact st 0 2 (by decide) h0 h2
  · exact st 0 3 (by decide) h0 h2
  · exact st 1 2 (by decide) h0 h2
  · exact st 1 3 (by decide) h0 h2

end w303923

theorem w303923 : v930451 w690398 := by
  intro w831082 w436837 w833363 K F _ _ _ _ _ D S a z X hz hs ht ho
  have hA := w303923.w590056 w831082 w436837 w833363 D S a z X hz hs ht ho
  have hB := w303923.w450781 w831082 w436837 w833363 D S a z X hz hs ht ho hA
  have key : (∀ d q, ¬ e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1) ∧
      (∀ d, ¬ ∃ q, w022940 D (S.w d) (S.δ d) (v157470 a (algebraMap K F z) q)) ∧
      ∀ d, X ^ 2 ≤ f670928 D (S.w d) a ^ 4 := by
    by_cases hO : ∀ i j, S.w579066 (a i - a j) < n746359 S.w579066 a
    · have hC := w303923.w772683 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO
      have hD := w303923.w672520 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO hC
      exact ⟨hC, fun d ⟨q, hq⟩ => (hD d).1 q hq, fun d => (hD d).2⟩
    · have hK := w303923.w823786 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO
      have hF := w303923.w649430 w831082 w436837 w833363 D S a z X hz hs ht ho hA hO hK.1
      have hG := w303923.w729352 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO hK hF
      have hH := w303923.w863843 w831082 w436837 w833363 D S a z X hz hs ht ho hA hB hO hK hF hG
      exact ⟨hF, fun d ⟨q, hq⟩ => hG d q hq, hH⟩
  intro d
  refine w303923.w708520 S a _ X ht key.2.1 (fun d => ?_) d
  have h2 : ¬ ∃ q, e721402 (S.w d) (v157470 a (algebraMap K F z) q) < 1 := fun ⟨q, hq⟩ => key.1 d q hq
  unfold w486531
  rw [dif_neg (key.2.1 d), dif_neg h2]
  exact le_trans (key.2.2 d) (pow_le_pow_left' (le_max_left _ _) 4)

end w439130.w376741
