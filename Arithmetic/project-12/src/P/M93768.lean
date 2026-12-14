import P.M60413

noncomputable section

namespace w439130.w559789

open w439130.w469703 w439130.w057554 Polynomial Equiv
open Classical

namespace w669307

theorem w161561 (γ : Γ) :
    γ = 0 ∨ ∃ (r : ℝ) (n : ℤ), γ = ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rcases eq_or_ne γ 0 with h | h
  · exact Or.inl h
  · refine Or.inr ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
      (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
    conv_lhs => rw [← WithZero.coe_unzero h]
    rfl

theorem w482420 (r : ℝ) (n : ℤ) :
    w553964 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold w553964
  split_ifs with h
  · exact absurd h WithZero.coe_ne_zero
  · rw [WithZero.unzero_coe]
    rfl

theorem w866515 (r : ℝ) (n : ℤ) :
    w875373 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold w875373
  split_ifs with h
  · exact absurd h WithZero.coe_ne_zero
  · rw [WithZero.unzero_coe]
    rfl

theorem w651725 : ∃ φ : Γ →*₀ Γ, Monotone φ ∧ (∀ γ, w875373 γ = 0 → φ γ = γ) ∧
    ∀ a b : Γ, w553964 a = w553964 b → (a = 0 ↔ b = 0) → φ a = φ b := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative (ℝ ×ₗ ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
        congr 1 }
  have hf : Monotone f := by
    intro x y hxy
    have hxy' := Multiplicative.toAdd_le.mpr hxy
    rw [← Multiplicative.toAdd_le]
    show (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)) : ℝ ×ₗ ℤ) ≤
      toLex ((ofLex (Multiplicative.toAdd y)).1, (0 : ℤ))
    rw [Prod.Lex.toLex_le_toLex']
    exact ⟨Prod.Lex.monotone_fst (Multiplicative.toAdd x) (Multiplicative.toAdd y) hxy',
      fun _ => le_rfl⟩
  have w062960 : ∀ (r : ℝ) (n : ℤ), WithZero.map' f ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) = ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := fun r n => rfl
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, fun γ hγ => ?_, fun a b hab hz => ?_⟩
  · rcases w161561 γ with h | ⟨r, n, rfl⟩
    · rw [h]; rfl
    · rw [w866515] at hγ
      have hn : n = 0 := by omega
      rw [w062960, hn]
  · rcases w161561 a with ha | ⟨r, n, rfl⟩
    · have hb : b = 0 := hz.mp ha
      rw [ha, hb]
    · rcases w161561 b with hb | ⟨r', n', rfl⟩
      · exact absurd (hz.mpr hb) WithZero.coe_ne_zero
      · rw [w482420, w482420] at hab
        rw [w062960, w062960, hab]

theorem w925295 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (d : S.Dir) :
    S.w d 2 < 1 ∧ S.w579066 2 < 1 ∧
      ∀ v : Fin 4 → F, o153732 D S.w579066 v < f670928 D S.w579066 v → o153732 D (S.w d) v < f670928 D (S.w d) v := by
  obtain ⟨φ, w584886, w701573, w520599⟩ := w651725
  have hw : ∀ g, φ (S.w d g) = S.w579066 g := by
    intro g
    rw [w520599 (S.w d g) (S.w579066 g) (S.size d g) (by rw [Valuation.zero_iff, Valuation.zero_iff])]
    exact w701573 _ (S.w342915 g)
  have h2 : S.w d 2 = S.w579066 2 := by
    have hc := S.const d 2
    rw [map_ofNat] at hc
    rw [← w701573 _ hc, hw]
  have hs : S.w579066 2 < 1 := by
    have := S.small
    rwa [Nat.cast_ofNat] at this
  refine ⟨h2 ▸ hs, hs, fun v w573381 => ?_⟩
  have w055743 : (⊥ : Γ) = 0 := rfl
  have hbot : φ ⊥ = ⊥ := by rw [w055743, map_zero]
  have hsup : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y := fun x y => w584886.map_sup x y
  have hnA : φ (n746359 (S.w d) v) = n746359 S.w579066 v := by
    unfold w439130.w469703.n746359
    rw [Finset.apply_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun i _ => hw (v i)
  have hpp : ∀ i j, φ (pp D (S.w d) v i j) = pp D S.w579066 v i j := by
    intro i j
    unfold w439130.w559789.pp
    rw [map_div₀, map_pow, hw, hnA]
  have hep : φ (f670928 D (S.w d) v) = f670928 D S.w579066 v := by
    unfold w439130.w559789.f670928
    rw [Finset.apply_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun c _ => hpp c.1 c.2
  have hnn : φ (o153732 D (S.w d) v) = o153732 D S.w579066 v := by
    unfold w439130.w559789.o153732
    rw [hsup, hpp, hpp]
  by_contra h
  have hle := w584886 (not_lt.mp h)
  rw [hep, hnn] at hle
  exact absurd w573381 (not_lt.mpr hle)

theorem w425184 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w403562 D δ' g h - w403562 D δ g h =
      ((δ' g - δ g - φ * D g) / g * v407895 D h - (δ' h - δ h - φ * D h) / h * v407895 D g) / 2 := by
  unfold w403562 symbol v407895
  rw [← sub_div]
  congr 1
  field_simp
  ring

theorem w601583 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (d : S.Dir) (g h : F) :
    S.w579066 (w403562 D (S.δ d) g h - w403562 D S.δ0 g h) ≤ max (S.w579066 (v407895 D g)) (S.w579066 (v407895 D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  by_cases hg : g = 0
  · simp [hg, w403562, symbol]
  by_cases hh : h = 0
  · simp [hh, w403562, symbol]
  by_cases h2 : (2 : F) = 0
  · rw [w425184 K F D S.δ0 (S.δ d) φ g h hg hh, h2, div_zero, map_zero]
    exact zero_le
  have w503105 : 0 < S.w579066 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h2)
  have he : ∀ x : F, x ≠ 0 → S.w579066 ((S.δ d x - S.δ0 x - φ * D x) / x) ≤ S.w579066 2 := by
    intro x hx
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx))]
    exact hφ x
  rw [w425184 K F D S.δ0 (S.δ d) φ g h hg hh, map_div₀, div_le_iff₀ w503105]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, mul_comm (max _ _)]
    exact mul_le_mul' (he g hg) (le_max_right _ _)
  · rw [map_mul, mul_comm (max _ _)]
    exact mul_le_mul' (he h hh) (le_max_left _ _)

theorem w993191 : ∃ ρ : Γ →*₀ WithZero (Multiplicative ℝ), Monotone ρ ∧
    (∀ x y : Γ, ρ x = ρ y → w553964 x = w553964 y) ∧
    (∀ x y : Γ, (x = 0 ↔ y = 0) → w553964 x = w553964 y → ρ x = ρ y) := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℝ :=
    { toFun := fun x => Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Monotone f := by
    intro x y hxy
    show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1 ≤
      Multiplicative.ofAdd (ofLex (Multiplicative.toAdd y)).1
    rw [Multiplicative.ofAdd_le]
    exact Prod.Lex.monotone_fst _ _ hxy
  have hlg : ∀ a : Multiplicative (ℝ ×ₗ ℤ), w553964 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
    intro a
    unfold w553964
    simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, ?_, ?_⟩
  · intro x y h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · simp [WithZero.map'_coe] at h
    · simp [WithZero.map'_coe] at h
    · rename_i a b
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj] at h
      rw [hlg, hlg]
      exact Multiplicative.ofAdd.injective h
  · intro x y hz h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · exact absurd (hz.1 rfl) WithZero.coe_ne_zero
    · exact absurd (hz.2 rfl) WithZero.coe_ne_zero
    · rename_i a b
      rw [hlg, hlg] at h
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj]
      show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd a)).1 =
        Multiplicative.ofAdd (ofLex (Multiplicative.toAdd b)).1
      rw [h]

theorem w912370 {F : Type} [Field F] {K : Type} [Field K] [Algebra K F]
    (D : Derivation K F F) (ρ : Γ →*₀ WithZero (Multiplicative ℝ)) (hm : Monotone ρ)
    (w w' : Valuation F Γ) (hw : ∀ g, ρ (w g) = ρ (w' g)) (v : Fin 4 → F) (X : F) :
    ρ (f670928 D w v) = ρ (f670928 D w' v) ∧
      ρ (w ((∏ i, v i) * X ^ 7) / n746359 w v ^ 4) = ρ (w' ((∏ i, v i) * X ^ 7) / n746359 w' v ^ 4) := by
  have hsup : ∀ {ι : Type} (s : Finset ι) (f : ι → Γ), ρ (s.sup f) = s.sup (ρ ∘ f) :=
    fun s f => Finset.apply_sup_eq_sup_comp_of_linearOrder ρ hm (map_zero ρ)
  have hn : ρ (n746359 w v) = ρ (n746359 w' v) := by
    unfold n746359; rw [hsup, hsup]; congr 1; funext i; exact hw _
  refine ⟨?_, ?_⟩
  · unfold f670928; rw [hsup, hsup]; congr 1; funext c
    simp only [Function.comp, pp, map_div₀, map_pow, hn, hw]
  · rw [map_div₀, map_div₀, map_pow, map_pow, hn, hw]

theorem w178957 {F : Type} [Field F] {K : Type} [Field K] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (X : F)
    (h : w X ≤ max (w (v407895 D (v 1 / v 3))) (w (v407895 D (v 2 / v 3)))) :
    w ((∏ i, v i) * X ^ 7) / n746359 w v ^ 4 ≤ f670928 D w v := by
  have hn : ∀ i, w (v i) ≤ n746359 w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hpe : ∀ i j, pp D w v i j ≤ f670928 D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  by_cases hN : n746359 w v = 0
  · rw [hN, zero_pow (by norm_num), div_zero]; exact zero_le
  have hN2 : (0 : Γ) < n746359 w v ^ 2 := pow_pos (zero_lt_iff.2 hN) 2
  have hq : ∀ a b, w (v a) * w (v b) / n746359 w v ^ 2 ≤ 1 := fun a b =>
    (div_le_one₀ hN2).2 (by rw [sq]; exact mul_le_mul' (hn a) (hn b))
  have h4 : n746359 w v ^ 4 = n746359 w v ^ 2 * n746359 w v ^ 2 := by rw [← pow_add]
  rw [map_mul, map_pow, Fin.prod_univ_four, map_mul, map_mul, map_mul]
  rcases le_total (w (v407895 D (v 1 / v 3))) (w (v407895 D (v 2 / v 3))) with h1 | h1
  · rw [max_eq_right h1] at h
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w X ^ 7 / n746359 w v ^ 4
        ≤ w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (v407895 D (v 2 / v 3)) ^ 7 / n746359 w v ^ 4 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _
      _ = pp D w v 2 3 * (w (v 0) * w (v 1) / n746359 w v ^ 2) := by
          unfold pp; rw [div_mul_div_comm, ← h4, map_mul, map_mul, map_pow]; congr 1
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ pp D w v 2 3 * 1 := mul_le_mul_right (hq 0 1) _
      _ ≤ f670928 D w v := by rw [mul_one]; exact hpe 2 3
  · rw [max_eq_left h1] at h
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w X ^ 7 / n746359 w v ^ 4
        ≤ w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (v407895 D (v 1 / v 3)) ^ 7 / n746359 w v ^ 4 := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _
      _ = pp D w v 1 3 * (w (v 0) * w (v 2) / n746359 w v ^ 2) := by
          unfold pp; rw [div_mul_div_comm, ← h4, map_mul, map_mul, map_pow]; congr 1
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ pp D w v 1 3 * 1 := mul_le_mul_right (hq 0 2) _
      _ ≤ f670928 D w v := by rw [mul_one]; exact hpe 1 3

theorem w675388 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (d : S.Dir) (v : Fin 4 → F) :
    w553964 (max (f670928 D (S.w d) v) (w648164 D (S.w d) (S.δ d) v)) = w553964 (max (f670928 D S.w579066 v) (w648164 D S.w579066 S.δ0 v)) := by
  obtain ⟨ρ, hm, hlg, hρ⟩ := w993191
  apply hlg
  have hw : ∀ g, ρ (S.w d g) = ρ (S.w579066 g) := fun g =>
    hρ _ _ (by rw [Valuation.zero_iff, Valuation.zero_iff]) (S.size d g)
  have hw0 : ∀ g, ρ (S.w579066 g) = ρ (S.w579066 g) := fun _ => rfl
  set w214124 := w403562 D S.δ0 (v 1 / v 3) (v 2 / v 3) with w966046
  set w935025 := w403562 D (S.δ d) (v 1 / v 3) (v 2 / v 3) with w660390
  have w080892 : w648164 D (S.w d) (S.δ d) v = S.w d ((∏ i, v i) * w935025 ^ 7) / n746359 (S.w d) v ^ 4 := rfl
  have hj0 : w648164 D S.w579066 S.δ0 v = S.w579066 ((∏ i, v i) * w214124 ^ 7) / n746359 S.w579066 v ^ 4 := rfl
  obtain ⟨he, w537968⟩ := w912370 D ρ hm (S.w d) S.w579066 hw v w935025
  rw [hm.map_max, hm.map_max, he, w080892, w537968, hj0]
  have hB : S.w579066 (w935025 - w214124) ≤ max (S.w579066 (v407895 D (v 1 / v 3))) (S.w579066 (v407895 D (v 2 / v 3))) :=
    w601583 K F D S d (v 1 / v 3) (v 2 / v 3)
  by_cases hc : max (S.w579066 (v407895 D (v 1 / v 3))) (S.w579066 (v407895 D (v 2 / v 3))) < S.w579066 w214124
  · have hx : S.w579066 w935025 = S.w579066 w214124 := by
      have := Valuation.map_add_eq_of_lt_left S.w579066 (lt_of_le_of_lt hB hc)
      rwa [add_sub_cancel] at this
    rw [map_mul, map_mul, map_pow, map_pow, hx]
  · push Not at hc
    have hd : S.w579066 w935025 ≤ max (S.w579066 (v407895 D (v 1 / v 3))) (S.w579066 (v407895 D (v 2 / v 3))) := by
      have := Valuation.map_add S.w579066 w214124 (w935025 - w214124)
      rw [add_sub_cancel] at this
      exact this.trans (max_le hc hB)
    rw [max_eq_left (hm (w178957 D S.w579066 v w935025 hd)),
      max_eq_left (hm (w178957 D S.w579066 v w214124 hc))]

theorem w433440 (γ : Γ) (n : ℕ) (hn : n ≠ 0) : w553964 (γ ^ n) = n * w553964 γ := by
  by_cases h : γ = 0
  · subst h; simp [w553964, zero_pow hn]
  · obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
    rw [← WithZero.coe_pow]
    simp [w553964, toAdd_pow]

theorem w426572 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    w553964 (max a b) = max (w553964 a) (w553964 b) := by
  have key : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → x ≤ y → w553964 x ≤ w553964 y := by
    intro x y hx hy hxy
    obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
    obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
    simp only [w553964, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
    exact Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp hxy))
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (key a b ha hb h)]
  · rw [max_eq_left h, max_eq_left (key b a hb ha h)]

theorem w401706 (f : Fin 4 → Γ) (hf : ∀ k, f k ≠ 0) :
    w553964 (Finset.univ.sup f) = max (w553964 (f 0)) (max (w553964 (f 1)) (max (w553964 (f 2)) (w553964 (f 3)))) := by
  have hs : Finset.univ.sup f = max (f 0) (max (f 1) (max (f 2) (f 3))) := by
    apply le_antisymm
    · refine Finset.sup_le fun k _ => ?_
      fin_cases k <;> simp
    · simp only [max_le_iff]
      exact ⟨Finset.le_sup (Finset.mem_univ _), Finset.le_sup (Finset.mem_univ _),
        Finset.le_sup (Finset.mem_univ _), Finset.le_sup (Finset.mem_univ _)⟩
  have w713276 : ∀ a b : Γ, a ≠ 0 → max a b ≠ 0 := fun a b ha h =>
    ha (le_antisymm (h ▸ le_max_left a b) zero_le')
  rw [hs, w426572 (hf 0) (w713276 _ _ (hf 1)), w426572 (hf 1) (w713276 _ _ (hf 2)),
    w426572 (hf 2) (hf 3)]

theorem w797030 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem w950750 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : f670928 D w (u ∘ σ) = f670928 D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [w797030]; rfl
  unfold f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem w562189 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) : f670928 D w u ≠ 0 := by
  obtain ⟨i, j, h⟩ := hu.w727026
  have hij : u i / u j ≠ 0 := div_ne_zero (hu.ne i) (hu.ne j)
  have hom : v407895 D (u i / u j) ≠ 0 := div_ne_zero h hij
  have hnA : n746359 w u ≠ 0 := by
    intro h0
    have : w (u 0) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
    rw [h0] at this
    exact (Valuation.ne_zero_iff w).mpr (hu.ne 0) (le_antisymm this zero_le')
  have hpp : pp D w u i j ≠ 0 := by
    unfold pp
    refine div_ne_zero ?_ (pow_ne_zero _ hnA)
    exact (Valuation.ne_zero_iff w).mpr
      (mul_ne_zero (mul_ne_zero (hu.ne i) (hu.ne j)) (pow_ne_zero _ hom))
  intro h0
  have : pp D w u i j ≤ f670928 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  rw [h0] at this
  exact hpp (le_antisymm this zero_le')

theorem w878093 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) :
    max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) =
      Finset.univ.sup fun k =>
        max (f670928 D w (u ∘ Equiv.swap 0 k)) (w648164 D w δ (u ∘ Equiv.swap 0 k)) := by
  simp only [w950750]
  rw [show (fun k : Fin 4 => max (f670928 D w u) (w648164 D w δ (u ∘ Equiv.swap 0 k))) =
      (fun _ : Fin 4 => f670928 D w u) ⊔ (fun k : Fin 4 => w648164 D w δ (u ∘ Equiv.swap 0 k)) from rfl,
    Finset.sup_sup, Finset.sup_const Finset.univ_nonempty]

theorem w987720 (hA : w851393) (hS : v652425) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (S : v895175 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (w190203 : w702175 S.w579066 S.δ0 q0)
    (hq : ∀ d, w702175 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (w512847 : ¬ w381277 D (S.w d) u) :
    w553964 (w492462 D (S.w d) (S.δ d) u) = w553964 (w492462 D S.w579066 S.δ0 u) := by
  have w019127 : ¬ w381277 D S.w579066 u := by
    rintro ⟨i, hi⟩
    apply w512847
    refine ⟨i, ?_⟩
    have h1 : o153732 D S.w579066 (w694462 i u) < f670928 D S.w579066 (w694462 i u) := by
      rw [show w694462 i u = u ∘ Equiv.swap 1 i.succ from rfl, w950750]; exact hi
    have h2 := (w925295 K F D S d).2.2 _ h1
    rwa [show w694462 i u = u ∘ Equiv.swap 1 i.succ from rfl, w950750] at h2
  have w713276 : ∀ (w : Valuation F Γ) (δ : F → F) (k : Fin 4),
      max (f670928 D w (u ∘ Equiv.swap 0 k)) (w648164 D w δ (u ∘ Equiv.swap 0 k)) ≠ 0 := by
    intro w δ k h
    rw [w950750] at h
    exact w562189 D w u hu (le_antisymm (h ▸ le_max_left _ _) zero_le')
  unfold w492462
  rw [dif_neg w512847, dif_neg w019127, w433440 _ _ (by norm_num),
    w433440 _ _ (by norm_num), w878093, w878093,
    w401706 _ (w713276 _ _), w401706 _ (w713276 _ _)]
  simp only [w675388 K F D S d]

def w105334 (γ : Γ) : ℝ := if γ = 0 then 0 else Real.exp (w553964 γ)

theorem w395066 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    w553964 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [w553964]

theorem w172864 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    w875373 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [w875373]

theorem w534222 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    w105334 (x : Γ) = Real.exp (ofLex (Multiplicative.toAdd x)).1 := by
  simp [w105334, w395066]

theorem w768302 : w105334 0 = 0 := by simp [w105334]

theorem w298136 (γ : Γ) : 0 ≤ w105334 γ := by
  unfold w105334; split_ifs <;> positivity

theorem w263218 {γ : Γ} (h : γ ≠ 0) : 0 < w105334 γ := by
  simp [w105334, h, Real.exp_pos]

theorem w450202 (a b : Γ) :
    w105334 (a * b) = w105334 a * w105334 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [w105334]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [w105334]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  simp only [w534222, toAdd_mul, ofLex_add, Prod.fst_add, Real.exp_add]

theorem w916430 : w105334 1 = 1 := by
  rw [← WithZero.coe_one, w534222]
  simp

theorem w238033 (a : Γ) : w105334 a⁻¹ = (w105334 a)⁻¹ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [w105334]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [← WithZero.coe_inv]
  simp only [w534222, toAdd_inv, ofLex_neg, Prod.fst_neg, Real.exp_neg]

theorem w494765 (a b : Γ) :
    w105334 (a / b) = w105334 a / w105334 b := by
  rw [div_eq_mul_inv, w450202, w238033, div_eq_mul_inv]

theorem w876200 (a : Γ) (n : ℕ) : w105334 (a ^ n) = w105334 a ^ n := by
  induction n with
  | zero => simp [w916430]
  | succ n ih => rw [pow_succ, w450202, ih, pow_succ]

theorem w522026 : Monotone w105334 := by
  intro a b h
  rcases eq_or_ne a 0 with rfl | ha
  · rw [w768302]; exact w298136 b
  have hb : b ≠ 0 := by
    rintro rfl; exact ha (le_antisymm h zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [w534222, w534222]
  exact Real.exp_le_exp.2 (Prod.Lex.monotone_fst _ _ (WithZero.coe_le_coe.1 h))

theorem w797228 (a b : Γ) :
    w105334 (max a b) = max (w105334 a) (w105334 b) :=
  w522026.map_max

theorem w173704 (a b : Γ) :
    w105334 (min a b) = min (w105334 a) (w105334 b) :=
  w522026.map_min

theorem w346982 {a b : Γ} (h : a < b) (ho : w875373 a = w875373 b) :
    w105334 a < w105334 b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  rcases eq_or_ne a 0 with rfl | ha
  · rw [w768302]; exact w263218 hb
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [w172864, w172864, neg_inj] at ho
  rw [w534222, w534222]
  have hxy : Multiplicative.toAdd x < Multiplicative.toAdd y := WithZero.coe_lt_coe.1 h
  rcases Prod.Lex.lt_iff.1 hxy with h1 | ⟨-, h2⟩
  · exact Real.exp_lt_exp.2 h1
  · exact absurd ho (ne_of_lt h2)

theorem w998675 (a : Γ) : w553964 a = Real.log (w105334 a) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [w553964, w105334]
  · simp [w105334, ha]

theorem w464496 {ι : Type} [Fintype ι] [Nonempty ι] (f g : ι → Γ)
    (h : ∀ i, w105334 (f i) = w105334 (g i)) :
    w105334 (Finset.univ.sup f) = w105334 (Finset.univ.sup g) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty f
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty g
  apply le_antisymm
  · rw [hi, h i]
    exact w522026 (Finset.le_sup (f := g) (Finset.mem_univ i))
  · rw [hj, ← h j]
    exact w522026 (Finset.le_sup (f := f) (Finset.mem_univ j))

theorem w648520 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (g : F) :
    w105334 (S.w d g) = w105334 (S.w579066 g) := by
  by_cases hg : g = 0
  · simp [hg]
  · have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have h2 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    simp only [w105334, if_neg h1, if_neg h2, S.size d g]

theorem w590492 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) {g h : F} (hgh : S.w579066 g < S.w579066 h) :
    w105334 (S.w579066 g) < w105334 (S.w579066 h) :=
  w346982 hgh ((S.w342915 g).trans (S.w342915 h).symm)

theorem w276659 {F : Type} [Field F] (w w' : Valuation F Γ)
    (hw : ∀ g, w105334 (w g) = w105334 (w' g))
    (u : Fin 4 → F) : w105334 (n746359 w u) = w105334 (n746359 w' u) :=
  w464496 _ _ fun i => hw (u i)

theorem w525743 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (hw : ∀ g, w105334 (w g) = w105334 (w' g))
    (u : Fin 4 → F) (i j : Fin 4) :
    w105334 (pp D w u i j) = w105334 (pp D w' u i j) := by
  unfold pp
  rw [w494765, w494765, w876200, w876200, hw,
    w276659 w w' hw]

theorem w599115 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (hw : ∀ g, w105334 (w g) = w105334 (w' g))
    (u : Fin 4 → F) : w105334 (f670928 D w u) = w105334 (f670928 D w' u) :=
  w464496 _ _ fun c => w525743 D w w' hw u c.1 c.2

theorem w862966 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (hw : ∀ g, w105334 (w g) = w105334 (w' g))
    (u : Fin 4 → F) : w105334 (o153732 D w u) = w105334 (o153732 D w' u) := by
  unfold o153732
  rw [w797228, w797228, w525743 D w w' hw, w525743 D w w' hw]

theorem w104441 {F : Type} [Field F] (w w' : Valuation F Γ)
    (hw : ∀ g, w105334 (w g) = w105334 (w' g))
    (u : Fin 4 → F) : w105334 (v081207 w u) = w105334 (v081207 w' u) := by
  unfold v081207
  simp only [w494765, w173704, w797228, hw, w276659 w w' hw]

theorem w082003 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (h : w623087 D w u) :
    w105334 (w450672 D w δ u) =
      max (max ((w105334 (f670928 D w u) * w105334 (o153732 D w u)) ^ 7)
        (((w105334 (w (u 0 + u 1)) / w105334 (n746359 w u)) ^ 7 *
          w105334 (f670928 D w u) ^ 2 / w105334 (v081207 w u) ^ 5) ^ 7))
      (max ((w105334 (v081207 w u) * w105334 (f670928 D w u)) ^ 6 *
          (w105334 (w (∏ i, u i)) * w105334 (w (w793085 D δ u)) ^ 7 *
            w105334 (n746359 w u) ^ 3) ^ 8)
        ((w105334 (w (∏ i, u i)) * w105334 (w (w793085 D δ u)) ^ 7 *
            w105334 (n746359 w u) ^ 3) ^ 14)) := by
  simp only [w450672, w541482, if_pos h, map_mul, map_pow, w797228, w450202,
    w876200, w494765]

theorem w578337 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h0 : u 0 ≠ 0) (h1 : u 1 ≠ 0) (h3 : u 3 ≠ 0)
    (hb : u 0 + u 1 ≠ 0) :
    (u 0 + u 1) * v407895 D ((u 0 + u 1) / u 3) =
      u 0 * v407895 D (u 0 / u 1) + (u 0 + u 1) * v407895 D (u 1 / u 3) := by
  simp only [v407895, Derivation.leibniz_div, smul_eq_mul, map_add]
  field_simp
  ring

theorem w867953 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h2 : u 2 ≠ 0) (h3 : u 3 ≠ 0)
    (hb : u 0 + u 1 ≠ 0) (hs : u 0 + u 1 + u 2 + u 3 = 0) :
    (u 0 + u 1) * v407895 D ((u 0 + u 1) / u 3) = -(u 2 * v407895 D (u 2 / u 3)) := by
  have e : u 0 + u 1 = -u 2 - u 3 := by linear_combination hs
  rw [e] at hb ⊢
  simp only [v407895, Derivation.leibniz_div, smul_eq_mul, map_sub, map_neg]
  field_simp
  ring

theorem w570043 (E n s t Y : ℝ) (hn : 0 ≤ n) (w425667 : n ≤ E) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (ht : 0 ≤ t) (w038255 : t ≤ 1) (hY : 0 ≤ Y) (w167856 : Y ≤ max (t ^ 7 * s * E) n) :
    max ((s * E) ^ 6 * Y ^ 8) (Y ^ 14) ≤ max ((E * n) ^ 7) ((t ^ 7 * s ^ 2 * E ^ 2) ^ 7) := by
  have hE : 0 ≤ E := hn.trans w425667
  rcases le_max_iff.1 w167856 with h | h
  · have w022138 : t ^ 56 ≤ t ^ 49 := pow_le_pow_of_le_one ht w038255 (by norm_num)
    have w243946 : t ^ 98 ≤ t ^ 49 := pow_le_pow_of_le_one ht w038255 (by norm_num)
    refine le_max_of_le_right (max_le ?_ ?_)
    · calc (s * E) ^ 6 * Y ^ 8 ≤ (s * E) ^ 6 * (t ^ 7 * s * E) ^ 8 := by gcongr
        _ = t ^ 56 * (s ^ 14 * E ^ 14) := by ring
        _ ≤ t ^ 49 * (s ^ 14 * E ^ 14) := by gcongr
        _ = (t ^ 7 * s ^ 2 * E ^ 2) ^ 7 := by ring
    · calc Y ^ 14 ≤ (t ^ 7 * s * E) ^ 14 := by gcongr
        _ = t ^ 98 * (s ^ 14 * E ^ 14) := by ring
        _ ≤ t ^ 49 * (s ^ 14 * E ^ 14) := by gcongr
        _ = (t ^ 7 * s ^ 2 * E ^ 2) ^ 7 := by ring
  · refine le_max_of_le_left (max_le ?_ ?_)
    · calc (s * E) ^ 6 * Y ^ 8 ≤ (1 * E) ^ 6 * n ^ 8 := by gcongr
        _ = E ^ 6 * n * n ^ 7 := by ring
        _ ≤ E ^ 6 * E * n ^ 7 := by gcongr
        _ = (E * n) ^ 7 := by ring
    · calc Y ^ 14 ≤ n ^ 14 := by gcongr
        _ = n ^ 7 * n ^ 7 := by ring
        _ ≤ E ^ 7 * n ^ 7 := by gcongr
        _ = (E * n) ^ 7 := by ring

theorem w598121 (a1 a3 m N B E n w783556 w699708 δ : ℝ) (hm : 0 < m) (hN : 0 < N) (hB : 0 < B)
    (hmN : a1 * a3 = m * N) (w878935 : 0 ≤ w783556) (w522544 : 0 ≤ δ)
    (hδ : δ ≤ B / (a1 * a3) * max w783556 w699708) (h13 : m * N * w783556 ^ 7 ≤ E * N ^ 2)
    (hq : (B * w699708) ^ 7 ≤ max ((B * w783556) ^ 7) (m ^ 5 * N ^ 2 * n)) :
    (a1 * a3) ^ 2 * δ ^ 7 * N ^ 3 ≤ max ((B / m) ^ 7 * (m / N) * E) n := by
  rw [hmN] at hδ ⊢
  have hX : 0 ≤ max w783556 w699708 := le_max_of_le_left w878935
  have k : 0 < m ^ 5 * N ^ 2 := by positivity
  have w586911 : (m * N) ^ 2 * δ ^ 7 * N ^ 3 ≤ (B * max w783556 w699708) ^ 7 / (m ^ 5 * N ^ 2) := by
    calc (m * N) ^ 2 * δ ^ 7 * N ^ 3 ≤ (m * N) ^ 2 * (B / (m * N) * max w783556 w699708) ^ 7 * N ^ 3 := by
          gcongr
      _ = (B * max w783556 w699708) ^ 7 / (m ^ 5 * N ^ 2) := by field_simp
  have w263271 : (B * w783556) ^ 7 ≤ B ^ 7 * (E * N / m) := by
    rw [mul_pow]
    gcongr
    rw [le_div_iff₀ hm]
    exact le_of_mul_le_mul_right (by linarith) hN
  have hBX : (B * max w783556 w699708) ^ 7 ≤ max (B ^ 7 * (E * N / m)) (m ^ 5 * N ^ 2 * n) := by
    rcases le_total w783556 w699708 with h | h
    · rw [max_eq_right h]; exact hq.trans (max_le_max w263271 le_rfl)
    · rw [max_eq_left h]; exact le_max_of_le_left w263271
  calc _ ≤ (B * max w783556 w699708) ^ 7 / (m ^ 5 * N ^ 2) := w586911
    _ ≤ max (B ^ 7 * (E * N / m)) (m ^ 5 * N ^ 2 * n) / (m ^ 5 * N ^ 2) := by gcongr
    _ = max (B ^ 7 * (E * N / m) / (m ^ 5 * N ^ 2)) (m ^ 5 * N ^ 2 * n / (m ^ 5 * N ^ 2)) :=
        (max_div_div_right k.le _ _).symm
    _ = max ((B / m) ^ 7 * (m / N) * E) n := by
        congr 1
        · field_simp
        · field_simp

theorem w980229 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    n746359 w u = max (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) := by
  unfold n746359
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ _)

theorem w866464 (A B C w279962 w744239 : ℝ)
    (h : w279962 = w744239 ∨ (max (C * w279962 ^ 8) (w279962 ^ 14) ≤ max A B ∧ max (C * w744239 ^ 8) (w744239 ^ 14) ≤ max A B)) :
    max (max A B) (max (C * w744239 ^ 8) (w744239 ^ 14)) = max (max A B) (max (C * w279962 ^ 8) (w279962 ^ 14)) := by
  rcases h with rfl | ⟨h0, hd⟩
  · rfl
  · rw [max_eq_left h0, max_eq_left hd]

theorem w988626 (a0 a1 a2 a3 B E n s N P w362612 w783556 w481471 w699708 J δ w575353 w293067 : ℝ)
    (ha0 : a0 = a1) (w158765 : a2 = a3) (h1 : 0 < a1) (h3 : 0 < a3) (hB : 0 < B)
    (hN : N = max a1 a3) (hs : s = min a1 a3 / max a1 a3) (hP : P = (a1 * a3) ^ 2)
    (h13 : a1 * a3 * w783556 ^ 7 / N ^ 2 ≤ E) (w254759 : a0 * a1 * w362612 ^ 7 / N ^ 2 ≤ n)
    (h23 : a2 * a3 * w481471 ^ 7 / N ^ 2 ≤ n) (hn : 0 ≤ n) (w425667 : n ≤ E)
    (hB1 : B ≤ a1) (w789047 : B ≤ a3) (w878935 : 0 ≤ w783556) (w799270 : 0 ≤ w699708)
    (w094685 : B * w699708 ≤ max (a0 * w362612) (B * w783556)) (w423175 : B * w699708 = a2 * w481471)
    (w513829 : J ≤ max w783556 w699708) (hδ : δ = B * J / (a1 * a3))
    (hr0 : w575353 ≤ δ) (hrd : w293067 ≤ δ) (w342705 : 0 ≤ w575353) (w914835 : 0 ≤ w293067) :
    max ((s * E) ^ 6 * (P * w575353 ^ 7 * N ^ 3) ^ 8) ((P * w575353 ^ 7 * N ^ 3) ^ 14) ≤
        max ((E * n) ^ 7) (((B / N) ^ 7 * E ^ 2 / s ^ 5) ^ 7) ∧
      max ((s * E) ^ 6 * (P * w293067 ^ 7 * N ^ 3) ^ 8) ((P * w293067 ^ 7 * N ^ 3) ^ 14) ≤
        max ((E * n) ^ 7) (((B / N) ^ 7 * E ^ 2 / s ^ 5) ^ 7) := by
  rw [ha0] at w254759 w094685
  rw [w158765] at h23 w423175
  set m := min a1 a3 with w206037
  have hm : 0 < m := lt_min h1 h3
  have w128625 : 0 < N := by rw [hN]; exact lt_max_of_lt_left h1
  have hmN : a1 * a3 = m * N := by
    rw [hN, w206037]
    rcases le_total a1 a3 with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  rw [← hN] at hs
  have w522544 : 0 ≤ δ := w342705.trans hr0
  have w472162 : δ ≤ B / (a1 * a3) * max w783556 w699708 := by
    rw [hδ]
    calc B * J / (a1 * a3) ≤ B * max w783556 w699708 / (a1 * a3) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left w513829 hB.le) (by positivity)
      _ = B / (a1 * a3) * max w783556 w699708 := by ring
  have hN2 : 0 < N ^ 2 := by positivity
  rw [div_le_iff₀ hN2] at h13 w254759 h23
  have w263271 : m * N * w783556 ^ 7 ≤ E * N ^ 2 := by rw [← hmN]; exact h13
  have hq : (B * w699708) ^ 7 ≤ max ((B * w783556) ^ 7) (m ^ 5 * N ^ 2 * n) := by
    rcases le_total a1 a3 with h | h
    · have hm1 : m = a1 := min_eq_left h
      rcases le_max_iff.1 w094685 with h' | h'
      · apply le_max_of_le_right
        calc (B * w699708) ^ 7 ≤ (a1 * w362612) ^ 7 := by gcongr
          _ = a1 ^ 5 * (a1 * a1 * w362612 ^ 7) := by ring
          _ ≤ a1 ^ 5 * (n * N ^ 2) := by gcongr
          _ = m ^ 5 * N ^ 2 * n := by rw [hm1]; ring
      · exact le_max_of_le_left (by gcongr)
    · have w078760 : m = a3 := min_eq_right h
      apply le_max_of_le_right
      rw [w423175]
      calc (a3 * w481471) ^ 7 = a3 ^ 5 * (a3 * a3 * w481471 ^ 7) := by ring
        _ ≤ a3 ^ 5 * (n * N ^ 2) := by gcongr
        _ = m ^ 5 * N ^ 2 * n := by rw [w078760]; ring
  have w953859 := w598121 a1 a3 m N B E n w783556 w699708 δ hm w128625 hB hmN w878935 w522544 w472162
    w263271 hq
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one w128625, hN]; exact min_le_max
  have w038255 : B / m ≤ 1 := by rw [div_le_one hm]; exact le_min hB1 w789047
  have hT : (B / N) ^ 7 * E ^ 2 / s ^ 5 = (B / m) ^ 7 * s ^ 2 * E ^ 2 := by
    rw [hs]; field_simp
  rw [hT]
  have key : ∀ r, 0 ≤ r → r ≤ δ →
      max ((s * E) ^ 6 * (P * r ^ 7 * N ^ 3) ^ 8) ((P * r ^ 7 * N ^ 3) ^ 14) ≤
      max ((E * n) ^ 7) (((B / m) ^ 7 * s ^ 2 * E ^ 2) ^ 7) := by
    intro r hr w197401
    apply w570043 E n s (B / m) _ hn w425667 hs0 hs1 (by positivity) w038255 (by rw [hP]; positivity)
    calc P * r ^ 7 * N ^ 3 ≤ (a1 * a3) ^ 2 * δ ^ 7 * N ^ 3 := by rw [hP]; gcongr
      _ ≤ _ := w953859
      _ = max ((B / m) ^ 7 * s * E) n := by rw [hs]
  exact ⟨key w575353 w342705 hr0, key w293067 w914835 hrd⟩

theorem w774005 (hA : w851393) (hS : v652425) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (S : v895175 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (w190203 : w702175 S.w579066 S.δ0 q0)
    (hq : ∀ d, w702175 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (w333658 : o153732 D S.w579066 u < f670928 D S.w579066 u) (w775185 : o153732 D (S.w d) u < f670928 D (S.w d) u) (w595136 : w623087 D S.w579066 u) :
    w553964 (w450672 D (S.w d) (S.δ d) u) = w553964 (w450672 D S.w579066 S.δ0 u) := by
  classical
  have hw : ∀ g, w105334 (S.w d g) = w105334 (S.w579066 g) := w648520 S d
  have w713276 := hu.ne
  have hbe : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  obtain ⟨-, hb1, w924906⟩ := w595136
  have w070265 : w623087 D (S.w d) u := by
    refine ⟨w775185, ?_, ?_⟩
    · by_contra hc
      have h1 := w522026 (not_lt.1 hc)
      rw [hw, hw] at h1
      exact absurd (w590492 S hb1) (not_lt.2 h1)
    · by_contra hc
      have h1 := w522026 (not_lt.1 hc)
      rw [hw, hw] at h1
      exact absurd (w590492 S w924906) (not_lt.2 h1)
  have w704676 : S.w579066 (u 0) = S.w579066 (u 1) := by
    have h : u 0 = (u 0 + u 1) + -(u 1) := by ring
    rw [h, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
  have w417024 : S.w579066 (u 2) = S.w579066 (u 3) := by
    have h : u 2 = -(u 0 + u 1) + -(u 3) := by linear_combination hsum
    rw [h, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, Valuation.map_neg]),
      Valuation.map_neg]
  rw [w998675, w998675]
  congr 1
  rw [w082003 D _ _ _ w070265, w082003 D _ _ _ ⟨w333658, hb1, w924906⟩,
    w599115 D _ _ hw, w862966 D _ _ hw, w104441 _ _ hw, w276659 _ _ hw]
  simp only [hw]
  apply w866464
  set w083718 := w793085 D (S.δ d) u with w080892
  set w271445 := w793085 D S.δ0 u with hj0
  by_cases hlt : S.w579066 (w083718 - w271445) < S.w579066 w271445
  · left
    have h : S.w579066 w083718 = S.w579066 w271445 := by
      have e : w083718 = w271445 + (w083718 - w271445) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ hlt]
    rw [h]
  right
  rw [not_lt] at hlt
  have w959299 : S.w579066 w083718 ≤ S.w579066 (w083718 - w271445) := by
    have e : w083718 = w271445 + (w083718 - w271445) := by ring
    calc S.w579066 w083718 = S.w579066 (w271445 + (w083718 - w271445)) := by rw [← e]
      _ ≤ max (S.w579066 w271445) (S.w579066 (w083718 - w271445)) := Valuation.map_add _ _ _
      _ = S.w579066 (w083718 - w271445) := max_eq_right hlt
  have hr0 := w522026 hlt
  have hrd := w522026 w959299
  have w610183 := w522026 (w601583 K F D S d (u 1 / u 3) ((u 0 + u 1) / u 3))
  rw [w797228] at w610183
  have hdiff : w083718 - w271445 = (u 0 + u 1) * (w403562 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
      w403562 D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3)) / (u 1 * u 3) := by
    rw [w080892, hj0]; unfold w793085; ring
  have w849748 : w105334 (S.w579066 (w083718 - w271445)) = w105334 (S.w579066 (u 0 + u 1)) *
      w105334 (S.w579066 (w403562 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
        w403562 D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3))) /
      (w105334 (S.w579066 (u 1)) * w105334 (S.w579066 (u 3))) := by
    rw [hdiff, map_div₀, map_mul, map_mul, w494765, w450202, w450202]
  have w094685 := w522026 (Valuation.map_add S.w579066 (u 0 * v407895 D (u 0 / u 1))
    ((u 0 + u 1) * v407895 D (u 1 / u 3)))
  rw [← w578337 D u (w713276 0) (w713276 1) (w713276 3) hbe] at w094685
  simp only [map_mul, w797228, w450202] at w094685
  have w423175 := congrArg (fun z => w105334 (S.w579066 z))
    (w867953 D u (w713276 2) (w713276 3) hbe hsum)
  simp only [map_mul, Valuation.map_neg, w450202] at w423175
  have hpp : ∀ i j, w105334 (pp D S.w579066 u i j) = w105334 (S.w579066 (u i)) *
      w105334 (S.w579066 (u j)) * w105334 (S.w579066 (v407895 D (u i / u j))) ^ 7 /
        w105334 (n746359 S.w579066 u) ^ 2 := by
    intro i j
    unfold pp
    simp only [map_mul, map_pow, w494765, w450202, w876200]
  have h13 : w105334 (pp D S.w579066 u 1 3) ≤ w105334 (f670928 D S.w579066 u) :=
    w522026 (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.w579066 u c.1 c.2)
      (Finset.mem_univ ((1 : Fin 4), (3 : Fin 4))))
  have w254759 : w105334 (pp D S.w579066 u 0 1) ≤ w105334 (o153732 D S.w579066 u) :=
    w522026 (le_max_left _ _)
  have h23 : w105334 (pp D S.w579066 u 2 3) ≤ w105334 (o153732 D S.w579066 u) :=
    w522026 (le_max_right _ _)
  rw [hpp] at h13 w254759 h23
  have w606045 : w105334 (n746359 S.w579066 u) =
      max (w105334 (S.w579066 (u 1))) (w105334 (S.w579066 (u 3))) := by
    rw [w980229, w797228, w797228, w797228, w704676, w417024,
      max_self, max_self]
  have w401429 : w105334 (v081207 S.w579066 u) = min (w105334 (S.w579066 (u 1)))
      (w105334 (S.w579066 (u 3))) /
        max (w105334 (S.w579066 (u 1))) (w105334 (S.w579066 (u 3))) := by
    unfold v081207
    rw [w494765, w173704, w797228, w797228, w704676, w417024,
      max_self, max_self, w606045]
  have w403388 : w105334 (S.w579066 (∏ i, u i)) =
      (w105334 (S.w579066 (u 1)) * w105334 (S.w579066 (u 3))) ^ 2 := by
    rw [Fin.prod_univ_four]
    simp only [map_mul, w450202]
    rw [w704676, w417024]
    ring
  have hpos : ∀ g, g ≠ 0 → 0 < w105334 (S.w579066 g) :=
    fun g hg => w263218 ((Valuation.ne_zero_iff _).2 hg)
  exact w988626 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [w704676]) (by rw [w417024])
    (hpos _ (w713276 1)) (hpos _ (w713276 3)) (hpos _ hbe) w606045 w401429 w403388 h13 w254759 h23
    (w298136 _) (w522026 w333658.le) (w522026 hb1.le)
    (w522026 w924906.le) (w298136 _) (w298136 _) w094685 w423175 w610183 w849748
    hr0 hrd (w298136 _) (w298136 _)

theorem w775577 (γ : Γ) :
    γ = 0 ∨ ∃ (r : ℝ) (n : ℤ), γ = ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rcases eq_or_ne γ 0 with h | h
  · exact Or.inl h
  · refine Or.inr ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
      (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
    exact (WithZero.coe_unzero h).symm

theorem w430730 (r : ℝ) (n : ℤ) :
    w553964 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  unfold w553964
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem w988002 (r : ℝ) (n : ℤ) :
    w875373 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  unfold w875373
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem w002286 : ∃ φ : Γ →*₀ Γ, Monotone φ ∧ (∀ γ, w875373 γ = 0 → φ γ = γ) ∧
    (∀ a b : Γ, w553964 a = w553964 b → (a = 0 ↔ b = 0) → φ a = φ b) ∧ ∀ γ, w553964 (φ γ) = w553964 γ := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative (ℝ ×ₗ ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ)))
      map_one' := rfl
      map_mul' := fun x y => by
        show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
        congr 1 }
  have hf : Monotone f := by
    intro x y hxy
    show Multiplicative.ofAdd (toLex (_, (0 : ℤ))) ≤ Multiplicative.ofAdd (toLex (_, (0 : ℤ)))
    rw [Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex']
    have h1 : (ofLex (Multiplicative.toAdd x)).1 ≤ (ofLex (Multiplicative.toAdd y)).1 :=
      Prod.Lex.monotone_fst_ofLex (Multiplicative.toAdd_le.mpr hxy)
    exact ⟨h1, fun _ => le_rfl⟩
  have w062960 : ∀ (r : ℝ) (n : ℤ), WithZero.map' f ((Multiplicative.ofAdd (toLex (r, n)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) = ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) := fun r n => rfl
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, fun γ hγ => ?_, fun a b hab hz => ?_,
    fun γ => ?_⟩
  · rcases w775577 γ with h | ⟨r, n, rfl⟩
    · rw [h]; rfl
    · rw [w988002] at hγ
      have hn : n = 0 := by omega
      rw [w062960, hn]
  · rcases w775577 a with ha | ⟨r, n, rfl⟩
    · have hb : b = 0 := hz.mp ha
      rw [ha, hb]
    · rcases w775577 b with hb | ⟨r', n', rfl⟩
      · exact absurd (hz.mpr hb) WithZero.coe_ne_zero
      · rw [w430730, w430730] at hab
        rw [w062960, w062960, hab]
  · rcases w775577 γ with h | ⟨r, n, rfl⟩
    · rw [h, map_zero]
    · rw [w062960, w430730, w430730]

theorem w296642 {a b : Γ} (h : a ≤ b) (c : Γ) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' h le_rfl

theorem w593677 (e n b s j : Γ) (hn : n ≤ e) (hs : s ≤ 1) (hs0 : s ≠ 0) (hb : s ≤ b)
    (hj : j ≤ max (s * e) n) :
    max (max ((e * n) ^ 7) ((b ^ 7 * e ^ 2 / s ^ 5) ^ 7)) (max ((s * e) ^ 6 * j ^ 8) (j ^ 14)) =
      max ((e * n) ^ 7) ((b ^ 7 * e ^ 2 / s ^ 5) ^ 7) := by
  have h5 : s ^ 5 ≠ 0 := pow_ne_zero 5 hs0
  have ht : (s * e) ^ 14 ≤ (b ^ 7 * e ^ 2 / s ^ 5) ^ 7 := by
    have h2 : (s * e) ^ 2 = s ^ 7 * e ^ 2 / s ^ 5 := by
      rw [eq_div_iff h5]
      rw [mul_pow, mul_right_comm, ← pow_add]
    have h3 : (s * e) ^ 2 ≤ b ^ 7 * e ^ 2 / s ^ 5 := by
      rw [h2]
      exact w296642 (mul_le_mul' (pow_le_pow_left' hb 7) le_rfl) _
    calc (s * e) ^ 14 = ((s * e) ^ 2) ^ 7 := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_left' h3 7
  have hr : n ^ 14 ≤ (e * n) ^ 7 := by
    calc n ^ 14 = n ^ 7 * n ^ 7 := by rw [← pow_add]
      _ ≤ e ^ 7 * n ^ 7 := mul_le_mul' (pow_le_pow_left' hn 7) le_rfl
      _ = (e * n) ^ 7 := by rw [mul_pow]
  apply max_eq_left
  rcases le_total (s * e) n with w671154 | w671154
  · rw [max_eq_right w671154] at hj
    have w911673 : (s * e) ^ 6 * n ^ 8 ≤ (e * n) ^ 7 := by
      calc (s * e) ^ 6 * n ^ 8 = s ^ 6 * (e ^ 6 * n * n ^ 7) := by
            rw [mul_pow, show (8 : ℕ) = 1 + 7 from rfl, pow_add, pow_one]
            simp only [mul_assoc]
        _ ≤ 1 * (e ^ 6 * e * n ^ 7) :=
            mul_le_mul' ((pow_le_pow_left' hs 6).trans (one_pow 6).le)
              (mul_le_mul' (mul_le_mul' le_rfl hn) le_rfl)
        _ = (e * n) ^ 7 := by rw [one_mul, ← pow_succ, mul_pow]
    refine max_le ?_ ?_
    · exact le_max_of_le_left ((mul_le_mul' le_rfl (pow_le_pow_left' hj 8)).trans w911673)
    · exact le_max_of_le_left ((pow_le_pow_left' hj 14).trans hr)
  · rw [max_eq_left w671154] at hj
    refine max_le ?_ ?_
    · refine le_max_of_le_right (le_trans ?_ ht)
      calc (s * e) ^ 6 * j ^ 8 ≤ (s * e) ^ 6 * (s * e) ^ 8 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hj 8)
        _ = (s * e) ^ 14 := by rw [← pow_add]
    · exact le_max_of_le_right ((pow_le_pow_left' hj 14).trans ht)

theorem w181512 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (h0 : w (u 0) = n746359 w u)
    (hN : ¬ (w (u 0 + u 1) < w (u 1) ∧ w (u 0 + u 1) < w (u 3))) :
    v081207 w u = max (w (u 2)) (w (u 3)) / n746359 w u ∧ v081207 w u ≤ 1 ∧ v081207 w u ≠ 0 ∧
      v081207 w u ≤ w (u 0 + u 1) / n746359 w u := by
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have w595136 : n746359 w u ≠ 0 := by
    rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hM : max (w (u 2)) (w (u 3)) ≤ n746359 w u := max_le (hle 2) (hle 3)
  have w754179 : w (u 1) ≤ w (u 0) := by rw [h0]; exact hle 1
  have w890153 : v081207 w u = max (w (u 2)) (w (u 3)) / n746359 w u := by
    unfold w439130.w469703.v081207
    rw [max_eq_left w754179, h0, min_eq_right hM]
  have h2 : u 2 = -(u 0 + u 1) - u 3 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hbe : max (w (u 2)) (w (u 3)) ≤ w (u 0 + u 1) := by
    by_cases h3 : w (u 3) ≤ w (u 0 + u 1)
    · refine max_le ?_ h3
      rw [h2]
      refine (Valuation.map_sub w _ _).trans (max_le ?_ h3)
      rw [Valuation.map_neg]
    · have h1 : w (u 1) ≤ w (u 0 + u 1) := by
        by_contra h1
        exact hN ⟨lt_of_not_ge h1, lt_of_not_ge h3⟩
      have w783849 : w (u 0) ≤ w (u 0 + u 1) := by
        have := Valuation.map_sub w (u 0 + u 1) (u 1)
        rw [add_sub_cancel_right] at this
        exact this.trans (max_le le_rfl h1)
      rw [h0] at w783849
      exact hM.trans w783849
  have w646646 : max (w (u 2)) (w (u 3)) ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hu.ne 2)))
      (le_max_left _ _)).ne'
  refine ⟨w890153, ?_, ?_, ?_⟩
  · rw [w890153]
    exact (w296642 hM _).trans (div_self w595136).le
  · rw [w890153]
    exact div_ne_zero w646646 w595136
  · rw [w890153]
    exact w296642 hbe _

theorem w400703 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (h0 : w (u 0) = n746359 w u)
    (w890153 : v081207 w u = max (w (u 2)) (w (u 3)) / n746359 w u) (x : F)
    (hx : w x ≤ max (w (v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) :
    w ((∏ i, u i) * x ^ 7) / n746359 w u ^ 4 ≤ max (v081207 w u * f670928 D w u) (o153732 D w u) := by
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have w595136 : n746359 w u ≠ 0 := by
    rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have w880662 : n746359 w u ^ 4 = n746359 w u * n746359 w u ^ 3 := by rw [pow_succ']
  have w360284 : n746359 w u ^ 3 = n746359 w u * n746359 w u ^ 2 := by rw [pow_succ']
  have w728137 : w ((∏ i, u i) * x ^ 7) =
      n746359 w u * w (u 1) * w (u 2) * w (u 3) * w x ^ 7 := by
    rw [map_mul, map_pow, Fin.prod_univ_four, map_mul, map_mul, map_mul, h0]
  rcases le_max_iff.mp hx with hx | hx
  · have hpp : pp D w u 1 3 ≤ f670928 D w u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3))
    have hL : w ((∏ i, u i) * x ^ 7) / n746359 w u ^ 4 =
        w (u 2) * (w (u 1) * w (u 3) * w x ^ 7) / n746359 w u ^ 3 := by
      rw [w728137, w880662, show n746359 w u * w (u 1) * w (u 2) * w (u 3) * w x ^ 7 =
        n746359 w u * (w (u 2) * (w (u 1) * w (u 3) * w x ^ 7)) by ac_rfl, mul_div_mul_left _ _ w595136]
    have hR : v081207 w u * pp D w u 1 3 = max (w (u 2)) (w (u 3)) *
        (w (u 1) * w (u 3) * w (v407895 D (u 1 / u 3)) ^ 7) / n746359 w u ^ 3 := by
      unfold w439130.w559789.pp
      rw [w890153, div_mul_div_comm, ← w360284, map_mul, map_mul, map_pow]
    refine le_max_of_le_left ?_
    calc w ((∏ i, u i) * x ^ 7) / n746359 w u ^ 4 ≤ v081207 w u * pp D w u 1 3 := by
          rw [hL, hR]
          exact w296642
            (mul_le_mul' (le_max_left _ _) (mul_le_mul' le_rfl (pow_le_pow_left' hx 7))) _
      _ ≤ v081207 w u * f670928 D w u := mul_le_mul' le_rfl hpp
  · have hL : w ((∏ i, u i) * x ^ 7) / n746359 w u ^ 4 =
        w (u 1) * (w (u 2) * w (u 3) * w x ^ 7) / n746359 w u ^ 3 := by
      rw [w728137, w880662, show n746359 w u * w (u 1) * w (u 2) * w (u 3) * w x ^ 7 =
        n746359 w u * (w (u 1) * (w (u 2) * w (u 3) * w x ^ 7)) by ac_rfl, mul_div_mul_left _ _ w595136]
    have hR : pp D w u 2 3 = n746359 w u *
        (w (u 2) * w (u 3) * w (v407895 D (u 2 / u 3)) ^ 7) / n746359 w u ^ 3 := by
      unfold w439130.w559789.pp
      rw [w360284, mul_div_mul_left _ _ w595136, map_mul, map_mul, map_pow]
    refine le_max_of_le_right (le_trans ?_ (le_max_right _ _))
    rw [hL, hR]
    exact w296642
      (mul_le_mul' (hle 1) (mul_le_mul' le_rfl (pow_le_pow_left' hx 7))) _

theorem w241850 (hA : w851393) (hS : v652425) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (S : v895175 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (w190203 : w702175 S.w579066 S.δ0 q0)
    (hq : ∀ d, w702175 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (w333658 : o153732 D S.w579066 u < f670928 D S.w579066 u) (w775185 : o153732 D (S.w d) u < f670928 D (S.w d) u) (w070265 : ¬ w623087 D (S.w d) u) (hd : S.w d (u 0) = n746359 (S.w d) u) :
    w553964 (w450672 D (S.w d) (S.δ d) u) = w553964 (w450672 D S.w579066 S.δ0 u) := by
  obtain ⟨φ, w584886, w701573, w520599, w311504⟩ := w002286
  have hw : ∀ g, φ (S.w d g) = S.w579066 g := by
    intro g
    rw [w520599 (S.w d g) (S.w579066 g) (S.size d g) (by rw [Valuation.zero_iff, Valuation.zero_iff])]
    exact w701573 _ (S.w342915 g)
  have w055743 : (⊥ : Γ) = 0 := le_antisymm bot_le zero_le'
  have hbot : φ ⊥ = ⊥ := by rw [w055743, map_zero]
  have hsup : ∀ x y, φ (x ⊔ y) = φ x ⊔ φ y := fun x y => w584886.map_sup x y
  have hnA : φ (n746359 (S.w d) u) = n746359 S.w579066 u := by
    unfold w439130.w469703.n746359
    rw [Finset.comp_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun i _ => hw (u i)
  have hpp : ∀ i j, φ (pp D (S.w d) u i j) = pp D S.w579066 u i j := by
    intro i j
    unfold w439130.w559789.pp
    rw [map_div₀, map_pow, hw, hnA]
  have hep : φ (f670928 D (S.w d) u) = f670928 D S.w579066 u := by
    unfold w439130.w559789.f670928
    rw [Finset.comp_sup_eq_sup_comp φ hsup hbot]
    exact Finset.sup_congr rfl fun c _ => hpp c.1 c.2
  have hnn : φ (o153732 D (S.w d) u) = o153732 D S.w579066 u := by
    unfold w439130.w559789.o153732
    rw [w584886.map_max, hpp, hpp]
  have w890153 : φ (v081207 (S.w d) u) = v081207 S.w579066 u := by
    unfold w439130.w469703.v081207
    rw [map_div₀, w584886.map_min, w584886.map_max, w584886.map_max, hw, hw, hw, hw, hnA]
  have w579870 : S.w579066 (u 0) = n746359 S.w579066 u := by rw [← hw, ← hnA, hd]
  have hlt : ∀ g h, S.w579066 g < S.w579066 h → S.w d g < S.w d h := by
    intro g h hgh
    by_contra hc
    have := w584886 (not_lt.mp hc)
    rw [hw, hw] at this
    exact absurd hgh (not_lt.mpr this)
  have w595136 : ¬ (S.w579066 (u 0 + u 1) < S.w579066 (u 1) ∧ S.w579066 (u 0 + u 1) < S.w579066 (u 3)) :=
    fun h => w070265 ⟨w775185, hlt _ _ h.1, hlt _ _ h.2⟩
  have w901503 : w541482 D (S.w d) (S.δ d) u = w648164 D (S.w d) (S.δ d) u := by
    unfold w439130.w559789.w541482; rw [if_neg w070265, if_pos hd]
  have w800745 : w541482 D S.w579066 S.δ0 u = w648164 D S.w579066 S.δ0 u := by
    unfold w439130.w559789.w541482; rw [if_neg (fun h => w595136 ⟨h.2.1, h.2.2⟩), if_pos w579870]
  obtain ⟨w504786, w485398⟩ : ∃ w504786, w504786 = S.w579066 ((∏ i, u i) *
      w403562 D (S.δ d) (u 1 / u 3) (u 2 / u 3) ^ 7) / n746359 S.w579066 u ^ 4 := ⟨_, rfl⟩
  obtain ⟨w847787, w632629⟩ : ∃ w847787, w847787 = S.w579066 ((∏ i, u i) *
      w403562 D S.δ0 (u 1 / u 3) (u 2 / u 3) ^ 7) / n746359 S.w579066 u ^ 4 := ⟨_, rfl⟩
  have hjk : φ (w648164 D (S.w d) (S.δ d) u) = w504786 := by
    rw [w485398]; unfold w439130.w559789.w648164; rw [map_div₀, map_pow, hw, hnA]
  have w602298 : w648164 D S.w579066 S.δ0 u = w847787 := by rw [w632629]; rfl
  have hz : ∀ (w : Valuation F Γ) (δ : F → F), w450672 D w δ u =
      max (max ((f670928 D w u * o153732 D w u) ^ 7)
        (((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / v081207 w u ^ 5) ^ 7))
      (max ((v081207 w u * f670928 D w u) ^ 6 * w541482 D w δ u ^ 8) (w541482 D w δ u ^ 14)) := fun _ _ => rfl
  have key : φ (w450672 D (S.w d) (S.δ d) u) = w450672 D S.w579066 S.δ0 u := by
    rw [hz, hz, w901503, w800745, w602298]
    simp only [w584886.map_max, map_mul, map_pow, map_div₀, hep, hnn, w890153, hw, hnA, hjk]
    obtain ⟨w863007, hs1, hsn, w718680⟩ := w181512 D S.w579066 u hu w579870 w595136
    have hnle : o153732 D S.w579066 u ≤ f670928 D S.w579066 u := w333658.le
    have hB := w601583 K F D S d (u 1 / u 3) (u 2 / u 3)
    have hsplit : w403562 D (S.δ d) (u 1 / u 3) (u 2 / u 3) = w403562 D S.δ0 (u 1 / u 3) (u 2 / u 3) +
        (w403562 D (S.δ d) (u 1 / u 3) (u 2 / u 3) - w403562 D S.δ0 (u 1 / u 3) (u 2 / u 3)) := by ring
    by_cases hgt : max (S.w579066 (v407895 D (u 1 / u 3))) (S.w579066 (v407895 D (u 2 / u 3))) <
        S.w579066 (w403562 D S.δ0 (u 1 / u 3) (u 2 / u 3))
    · have heq : S.w579066 (w403562 D (S.δ d) (u 1 / u 3) (u 2 / u 3)) =
          S.w579066 (w403562 D S.δ0 (u 1 / u 3) (u 2 / u 3)) := by
        rw [hsplit]
        exact Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt hB hgt)
      rw [w485398, w632629, map_mul, map_mul, map_pow, map_pow, heq]
    · have w614514 := not_lt.mp hgt
      have w484462 : S.w579066 (w403562 D (S.δ d) (u 1 / u 3) (u 2 / u 3)) ≤
          max (S.w579066 (v407895 D (u 1 / u 3))) (S.w579066 (v407895 D (u 2 / u 3))) := by
        rw [hsplit]
        exact (Valuation.map_add _ _ _).trans (max_le w614514 hB)
      have w057948 := w485398 ▸ w400703 D S.w579066 u hu w579870 w863007 _ w484462
      have w671926 := w632629 ▸ w400703 D S.w579066 u hu w579870 w863007 _ w614514
      rw [w593677 _ _ _ _ _ hnle hs1 hsn w718680 w057948,
        w593677 _ _ _ _ _ hnle hs1 hsn w718680 w671926]
  rw [← w311504, key]

theorem w947012 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    w553964 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [w553964]

theorem w477682 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    w875373 (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [w875373]

theorem w934123 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w553964 (x * y) = w553964 x + w553964 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, w947012, w947012, w947012, toAdd_mul,
    ofLex_add, Prod.fst_add]

theorem w302131 (x : Γ) : w553964 x⁻¹ = -w553964 x := by
  by_cases hx : x = 0
  · simp [hx, w553964]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  rw [← WithZero.coe_inv, w947012, w947012, toAdd_inv, ofLex_neg, Prod.fst_neg]

theorem w429257 (x : Γ) (n : ℕ) : w553964 (x ^ n) = n * w553964 x := by
  by_cases hx : x = 0
  · rcases n with _ | n
    · rw [pow_zero, ← WithZero.coe_one, w947012]
      simp
    · simp [hx, w553964]
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  rw [← WithZero.coe_pow, w947012, w947012, toAdd_pow]
  simp [nsmul_eq_mul]

theorem w911036 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : w553964 x ≤ w553964 y := by
  have hy : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx) h)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [w947012, w947012]
  exact Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.2 (WithZero.coe_le_coe.1 h))

theorem w742813 {x y : Γ} (hy : y ≠ 0) (h : w553964 x < w553964 y) : x < y := by
  by_contra h'
  linarith [w911036 hy (not_lt.1 h')]

theorem w234125 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (ho : w875373 x = w875373 y)
    (h : w553964 x = w553964 y) : x = y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [w947012, w947012] at h
  rw [w477682, w477682, neg_inj] at ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h ho

theorem w359017 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w553964 (max x y) = max (w553964 x) (w553964 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (w911036 hx h)]
  · rw [max_eq_left h, max_eq_left (w911036 hy h)]

theorem w899407 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w553964 (min x y) = min (w553964 x) (w553964 y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (w911036 hx h)]
  · rw [min_eq_right h, min_eq_right (w911036 hy h)]

def w580803 (x y : Γ) : Prop := (x = 0 ↔ y = 0) ∧ w553964 x = w553964 y

theorem w695132 {x x' y y' : Γ} (h : w580803 x x') (k : w580803 y y') :
    w580803 (x * y) (x' * y') := by
  refine ⟨by simp [mul_eq_zero, h.1, k.1], ?_⟩
  by_cases hx : x = 0
  · simp [hx, h.1.1 hx]
  by_cases hy : y = 0
  · simp [hy, k.1.1 hy]
  rw [w934123 hx hy, w934123 (fun e => hx (h.1.2 e)) (fun e => hy (k.1.2 e)),
    h.2, k.2]

theorem w689307 {x x' : Γ} (h : w580803 x x') : w580803 x⁻¹ x'⁻¹ :=
  ⟨by simp [h.1], by rw [w302131, w302131, h.2]⟩

theorem w333481 {x x' y y' : Γ} (h : w580803 x x') (k : w580803 y y') :
    w580803 (x / y) (x' / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact w695132 h (w689307 k)

theorem w697031 {x x' : Γ} (h : w580803 x x') (n : ℕ) :
    w580803 (x ^ n) (x' ^ n) :=
  ⟨by simp [pow_eq_zero_iff', h.1], by rw [w429257, w429257, h.2]⟩

theorem w203820 {x x' y y' : Γ} (h : w580803 x x') (k : w580803 y y') :
    w580803 (max x y) (max x' y') := by
  by_cases hx : x = 0
  · rw [hx, h.1.1 hx, max_eq_right (zero_le : (0 : Γ) ≤ y), max_eq_right (zero_le : (0 : Γ) ≤ y')]
    exact k
  by_cases hy : y = 0
  · rw [hy, k.1.1 hy, max_eq_left (zero_le : (0 : Γ) ≤ x), max_eq_left (zero_le : (0 : Γ) ≤ x')]
    exact h
  have hx' : x' ≠ 0 := fun e => hx (h.1.2 e)
  have hy' : y' ≠ 0 := fun e => hy (k.1.2 e)
  refine ⟨iff_of_false ?_ ?_, ?_⟩
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hx') (le_max_left _ _))
  · rw [w359017 hx hy, w359017 hx' hy', h.2, k.2]

theorem w716828 {x x' y y' : Γ} (h : w580803 x x') (k : w580803 y y') :
    w580803 (min x y) (min x' y') := by
  by_cases hx : x = 0
  · rw [hx, h.1.1 hx, min_eq_left (zero_le : (0 : Γ) ≤ y), min_eq_left (zero_le : (0 : Γ) ≤ y')]
    exact ⟨Iff.rfl, rfl⟩
  by_cases hy : y = 0
  · rw [hy, k.1.1 hy, min_eq_right (zero_le : (0 : Γ) ≤ x), min_eq_right (zero_le : (0 : Γ) ≤ x')]
    exact ⟨Iff.rfl, rfl⟩
  have hx' : x' ≠ 0 := fun e => hx (h.1.2 e)
  have hy' : y' ≠ 0 := fun e => hy (k.1.2 e)
  refine ⟨iff_of_false ?_ ?_, ?_⟩
  · rcases min_choice x y with e | e <;> rw [e] <;> assumption
  · rcases min_choice x' y' with e | e <;> rw [e] <;> assumption
  · rw [w899407 hx hy, w899407 hx' hy', h.2, k.2]

theorem w803674 {ι : Type} (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, w580803 (f i) (g i)) : w580803 (s.sup f) (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | insert a s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact w203820 (h a) ih


theorem w476921 {F : Type} [Field F]
    {v1 v2 : Valuation F Γ} (hl : ∀ g, w553964 (v1 g) = w553964 (v2 g)) (g : F) :
    w580803 (v1 g) (v2 g) :=
  ⟨by simp, hl g⟩

theorem w807038 {F : Type} [Field F]
    {v1 v2 : Valuation F Γ} (hl : ∀ g, w553964 (v1 g) = w553964 (v2 g)) (a : Fin 4 → F) :
    w580803 (n746359 v1 a) (n746359 v2 a) :=
  w803674 _ _ _ fun _ => w476921 hl _

theorem w345554 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {v1 v2 : Valuation F Γ} (hl : ∀ g, w553964 (v1 g) = w553964 (v2 g)) (u : Fin 4 → F) :
    w580803 (f670928 D v1 u) (f670928 D v2 u) := by
  unfold f670928
  exact w803674 _ _ _ fun c => by
    unfold pp
    exact w333481 (w476921 hl _) (w697031 (w807038 hl _) 2)

theorem w324489 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {v1 v2 : Valuation F Γ} (hl : ∀ g, w553964 (v1 g) = w553964 (v2 g)) (u : Fin 4 → F) :
    w580803 (o153732 D v1 u) (o153732 D v2 u) := by
  unfold o153732 pp
  exact w203820
    (w333481 (w476921 hl _) (w697031 (w807038 hl _) 2))
    (w333481 (w476921 hl _) (w697031 (w807038 hl _) 2))

theorem w118476 {F : Type} [Field F]
    {v1 v2 : Valuation F Γ} (hl : ∀ g, w553964 (v1 g) = w553964 (v2 g)) (u : Fin 4 → F) :
    w580803 (v081207 v1 u) (v081207 v2 u) := by
  unfold v081207
  exact w333481 (w716828 (w203820 (w476921 hl _)
    (w476921 hl _)) (w203820 (w476921 hl _) (w476921 hl _)))
    (w807038 hl _)

def w672736 {F : Type} [Field F]
    (u : Fin 4 → F) (w : Valuation F Γ) (m : F) : Γ :=
  w ((∏ i, w023256 u i) * m ^ 7) / n746359 w (w023256 u) ^ 4

def w219304 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (m : F) : Γ :=
  max (max ((f670928 D w u * o153732 D w u) ^ 7)
      (((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / v081207 w u ^ 5) ^ 7))
    (max ((v081207 w u * f670928 D w u) ^ 6 * w672736 u w m ^ 8) (w672736 u w m ^ 14))

theorem w604679 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (δ : F → F) (hN : ¬ w623087 D w u)
    (h0 : w (u 0) ≠ n746359 w u) :
    w450672 D w δ u = w219304 D u w (w403562 D δ (u 3 / u 1) (u 0 / u 1)) := by
  simp only [w450672, w541482, hN, h0, ↓reduceIte]
  rfl

theorem w883442 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {v1 v2 : Valuation F Γ} (hl : ∀ g, w553964 (v1 g) = w553964 (v2 g)) (u : Fin 4 → F)
    (m : F) : w580803 (w219304 D u v1 m) (w219304 D u v2 m) := by
  have w513829 : w580803 (w672736 u v1 m) (w672736 u v2 m) :=
    w333481 (w476921 hl _) (w697031 (w807038 hl _) 4)
  have he := w345554 D hl u
  have hs := w118476 hl u
  exact w203820 (w203820 (w697031 (w695132 he
    (w324489 D hl u)) 7) (w697031 (w333481 (w695132
    (w697031 (w333481 (w476921 hl _) (w807038 hl _)) 7)
    (w697031 he 2)) (w697031 hs 5)) 7))
    (w203820 (w695132 (w697031 (w695132 hs he) 6)
    (w697031 w513829 8)) (w697031 w513829 14))

theorem w643211 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) {m m' : F} (h : w m = w m') :
    w219304 D u w m = w219304 D u w m' := by
  simp only [w219304, w672736, map_mul, map_pow, h]



theorem w724409 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) : w (u i) ≤ n746359 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem w375254 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) : 0 < n746359 w u :=
  lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu 0)) (w724409 w u 0)

theorem w070189 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) : n746359 w (w023256 u) = n746359 w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by fin_cases i <;> exact w724409 w u _
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact w724409 w (w023256 u) 2
    · exact w724409 w (w023256 u) 3
    · exact w724409 w (w023256 u) 0
    · exact w724409 w (w023256 u) 1

theorem w450717 {F : Type} [Field F]
    (u : Fin 4 → F) : ∏ i, w023256 u i = u 0 * u 1 * u 2 * u 3 := by
  rw [Fin.prod_univ_four]
  show u 2 * u 3 * u 0 * u 1 = _
  ring

theorem w354472 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) :
    w672736 u w (v407895 D (u 3 / u 1)) ≤ v081207 w u * f670928 D w u := by
  have hn := w375254 w u hu
  have hp : pp D w u 3 1 ≤ f670928 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (3, 1))
  have key : w672736 u w (v407895 D (u 3 / u 1)) =
      w (u 0) * w (u 2) / n746359 w u ^ 2 * pp D w u 3 1 := by
    unfold w672736 pp
    rw [w070189]
    rw [w450717]
    simp only [map_mul, map_pow]
    rw [div_mul_div_comm, ← pow_add]
    congr 1
    simp only [mul_comm, mul_left_comm, mul_assoc]
  rw [key]
  refine mul_le_mul' ?_ hp
  unfold v081207
  have h1 : w (u 0) * w (u 2) / n746359 w u ≤ max (w (u 0)) (w (u 1)) := by
    rw [div_le_iff₀ hn]
    exact mul_le_mul' (le_max_left _ _) (w724409 w u 2)
  have h2 : w (u 0) * w (u 2) / n746359 w u ≤ max (w (u 2)) (w (u 3)) := by
    rw [div_le_iff₀ hn, mul_comm (w (u 0))]
    exact mul_le_mul' (le_max_left _ _) (w724409 w u 0)
  calc w (u 0) * w (u 2) / n746359 w u ^ 2 = w (u 0) * w (u 2) / n746359 w u / n746359 w u := by
        rw [pow_two, div_div]
    _ ≤ _ := div_le_div_of_nonneg_right (le_min h1 h2) zero_le

theorem w470134 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) :
    w672736 u w (v407895 D (u 0 / u 1)) ≤ o153732 D w u := by
  have hn := w375254 w u hu
  have key : w672736 u w (v407895 D (u 0 / u 1)) =
      w (u 2) * w (u 3) / n746359 w u ^ 2 * pp D w u 0 1 := by
    unfold w672736 pp
    rw [w070189]
    rw [w450717]
    simp only [map_mul, map_pow]
    rw [div_mul_div_comm, ← pow_add]
    congr 1
    simp only [mul_comm, mul_left_comm, mul_assoc]
  rw [key]
  have h : w (u 2) * w (u 3) / n746359 w u ^ 2 ≤ 1 := by
    rw [div_le_one₀ (pow_pos hn 2), pow_two]
    exact mul_le_mul' (w724409 w u 2) (w724409 w u 3)
  exact (mul_le_of_le_one_left' h).trans (le_max_left _ _)

theorem w043161 {F : Type} [Field F]
    (u : Fin 4 → F) (w : Valuation F Γ) {m m' : F} (h : w m ≤ w m') :
    w672736 u w m ≤ w672736 u w m' := by
  unfold w672736
  simp only [map_mul, map_pow]
  exact div_le_div_of_nonneg_right (mul_le_mul_right (pow_le_pow_left' h 7) _) zero_le

theorem w811981 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u)
    (hb : w (u 1) ≤ w (u 0 + u 1) ∨ w (u 3) ≤ w (u 0 + u 1)) :
    v081207 w u ≤ w (u 0 + u 1) / n746359 w u := by
  unfold v081207
  apply div_le_div_of_nonneg_right _ zero_le
  rcases hb with h | h
  · apply min_le_of_left_le
    refine max_le ?_ h
    have e : w (u 0) = w ((u 0 + u 1) - u 1) := by congr 1; ring
    rw [e]
    exact Valuation.map_sub_le w le_rfl h
  · apply min_le_of_right_le
    refine max_le ?_ h
    have hs := hu.eq
    simp only [Fin.sum_univ_four] at hs
    have e : w (u 2) = w (-(u 0 + u 1) - u 3) := by congr 1; linear_combination hs
    rw [e]
    exact Valuation.map_sub_le w (by rw [Valuation.map_neg]) h

theorem w856925 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) : 0 < v081207 w u := by
  unfold v081207
  refine zero_lt_iff.2 (div_ne_zero ?_ (w375254 w u hu).ne')
  rcases min_choice (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) with e | e <;> rw [e]
  · exact ((Valuation.pos_iff w).2 (hu 0)).trans_le (le_max_left _ _) |>.ne'
  · exact ((Valuation.pos_iff w).2 (hu 2)).trans_le (le_max_left _ _) |>.ne'

theorem w038393 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) : v081207 w u ≤ 1 := by
  unfold v081207
  rw [div_le_one₀ (w375254 w u hu)]
  exact min_le_of_left_le (max_le (w724409 w u 0) (w724409 w u 1))

theorem w958424 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u)
    (hz : o153732 D w u < f670928 D w u) (hb : w (u 1) ≤ w (u 0 + u 1) ∨ w (u 3) ≤ w (u 0 + u 1)) (m : F)
    (hm : w672736 u w m ≤ v081207 w u * f670928 D w u ∨ w672736 u w m ≤ o153732 D w u) :
    w219304 D u w m = max ((f670928 D w u * o153732 D w u) ^ 7)
      (((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / v081207 w u ^ 5) ^ 7) := by
  unfold w219304
  apply max_eq_left
  have hs1 := w038393 w u hu.ne
  have hs0 := w856925 w u hu.ne
  have hst := w811981 D w u hu hb
  have hNe := hz.le
  generalize w672736 u w m = j at hm ⊢
  generalize v081207 w u = s at *
  generalize f670928 D w u = e at *
  generalize o153732 D w u = N at *
  generalize w (u 0 + u 1) / n746359 w u = t at *
  rcases hm with h | h
  · have key : (s * e) ^ 14 ≤ (t ^ 7 * e ^ 2 / s ^ 5) ^ 7 := by
      rw [show (s * e) ^ 14 = ((s * e) ^ 2) ^ 7 by rw [← pow_mul]]
      apply pow_le_pow_left'
      rw [le_div_iff₀ (pow_pos hs0 5), mul_pow, mul_right_comm, ← pow_add]
      exact mul_le_mul' (pow_le_pow_left' hst 7) le_rfl
    apply max_le
    · calc (s * e) ^ 6 * j ^ 8 ≤ (s * e) ^ 6 * (s * e) ^ 8 :=
          mul_le_mul_right (pow_le_pow_left' h 8) _
        _ = (s * e) ^ 14 := by rw [← pow_add]
        _ ≤ _ := key.trans (le_max_right _ _)
    · exact (pow_le_pow_left' h 14).trans (key.trans (le_max_right _ _))
  · have w456038 : e ^ 6 * N ^ 8 ≤ (e * N) ^ 7 :=
      calc e ^ 6 * N ^ 8 = e ^ 6 * N ^ 7 * N := by rw [pow_succ N 7, mul_assoc]
        _ ≤ e ^ 6 * N ^ 7 * e := mul_le_mul_right hNe _
        _ = (e * N) ^ 7 := by rw [mul_pow, pow_succ e 6]; simp only [mul_comm, mul_assoc]
    apply max_le
    · calc (s * e) ^ 6 * j ^ 8 ≤ e ^ 6 * N ^ 8 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_of_le_one_left' hs1) 6) (pow_le_pow_left' h 8)
        _ ≤ _ := w456038.trans (le_max_left _ _)
    · calc j ^ 14 ≤ N ^ 14 := pow_le_pow_left' h 14
        _ = N ^ 6 * N ^ 8 := by rw [← pow_add]
        _ ≤ e ^ 6 * N ^ 8 := mul_le_mul_left (pow_le_pow_left' hNe 6) _
        _ ≤ _ := w456038.trans (le_max_left _ _)


theorem w249600 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (d : S.Dir) {a b : F} (h : S.w579066 a < S.w579066 b) : S.w d a < S.w d b := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp at h
  by_cases ha : a = 0
  · subst ha
    simpa using (Valuation.pos_iff (S.w d)).2 hb
  have ha0 : S.w579066 a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have w055743 : S.w579066 b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  apply w742813 ((Valuation.ne_zero_iff _).2 hb)
  rw [S.size, S.size]
  refine lt_of_le_of_ne (w911036 ha0 h.le) fun e => h.ne ?_
  exact w234125 ha0 w055743 (by rw [S.w342915, S.w342915]) e

theorem w048241 (hA : w851393) (hS : v652425) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (S : v895175 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (w190203 : w702175 S.w579066 S.δ0 q0)
    (hq : ∀ d, w702175 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (w333658 : o153732 D S.w579066 u < f670928 D S.w579066 u) (w775185 : o153732 D (S.w d) u < f670928 D (S.w d) u) (w070265 : ¬ w623087 D (S.w d) u) (h0 : S.w579066 (u 0) ≠ n746359 S.w579066 u) :
    w553964 (w450672 D (S.w d) (S.δ d) u) = w553964 (w450672 D S.w579066 S.δ0 u) := by
  have w713276 := hu.ne
  have hl : ∀ g, w553964 (S.w d g) = w553964 (S.w579066 g) := S.size d
  have w595136 : ¬ w623087 D S.w579066 u := by
    rintro ⟨_, h1, h3⟩
    exact w070265 ⟨w775185, w249600 D S d h1, w249600 D S d h3⟩
  have w579870 : S.w d (u 0) ≠ n746359 (S.w d) u := by
    intro e
    apply h0
    obtain ⟨k, -, hk⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.w579066 (u i))
    have hk' : n746359 S.w579066 u = S.w579066 (u k) := hk
    have hlg : w553964 (S.w579066 (u 0)) = w553964 (n746359 S.w579066 u) := by
      rw [← hl, e]
      exact (w807038 hl u).2
    refine w234125 ((Valuation.ne_zero_iff _).2 (w713276 0)) ?_ ?_ hlg
    · rw [hk']
      exact (Valuation.ne_zero_iff _).2 (w713276 k)
    · rw [hk', S.w342915, S.w342915]
  rw [w604679 D u (S.w d) (S.δ d) w070265 w579870, w604679 D u S.w579066 S.δ0 w595136 h0]
  have w767336 := w601583 K F D S d (u 3 / u 1) (u 0 / u 1)
  generalize w403562 D (S.δ d) (u 3 / u 1) (u 0 / u 1) = M' at w767336 ⊢
  generalize w403562 D S.δ0 (u 3 / u 1) (u 0 / u 1) = M at w767336 ⊢
  have w512847 : w219304 D u S.w579066 M' = w219304 D u S.w579066 M := by
    by_cases w432643 : S.w579066 M' = S.w579066 M
    · exact w643211 D u S.w579066 w432643
    have hmax : S.w579066 M' ≤ max (S.w579066 (v407895 D (u 3 / u 1))) (S.w579066 (v407895 D (u 0 / u 1))) ∧
        S.w579066 M ≤ max (S.w579066 (v407895 D (u 3 / u 1))) (S.w579066 (v407895 D (u 0 / u 1))) := by
      rcases lt_or_gt_of_ne w432643 with h | h
      · have e : S.w579066 (M' - M) = S.w579066 M := Valuation.map_sub_eq_of_lt_right S.w579066 h
        rw [e] at w767336
        exact ⟨h.le.trans w767336, w767336⟩
      · have e : S.w579066 (M' - M) = S.w579066 M' := Valuation.map_sub_eq_of_lt_left S.w579066 h
        rw [e] at w767336
        exact ⟨w767336, h.le.trans w767336⟩
    have hb : S.w579066 (u 1) ≤ S.w579066 (u 0 + u 1) ∨ S.w579066 (u 3) ≤ S.w579066 (u 0 + u 1) := by
      by_contra hc
      rw [not_or, not_le, not_le] at hc
      exact w595136 ⟨w333658, hc.1, hc.2⟩
    have hm : ∀ m, S.w579066 m ≤ max (S.w579066 (v407895 D (u 3 / u 1))) (S.w579066 (v407895 D (u 0 / u 1))) →
        w672736 u S.w579066 m ≤ v081207 S.w579066 u * f670928 D S.w579066 u ∨ w672736 u S.w579066 m ≤ o153732 D S.w579066 u := by
      intro m hm
      rcases le_max_iff.1 hm with h | h
      · exact Or.inl ((w043161 u S.w579066 h).trans (w354472 D S.w579066 u w713276))
      · exact Or.inr ((w043161 u S.w579066 h).trans (w470134 D S.w579066 u w713276))
    rw [w958424 D S.w579066 u hu w333658 hb M' (hm _ hmax.1),
      w958424 D S.w579066 u hu w333658 hb M (hm _ hmax.2)]
  rw [← w512847]
  exact (w883442 D hl u M').2

theorem w833942 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : v407895 D (a / b) = D a / a - D b / b := by
  unfold v407895
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem w607442 {F : Type} [Field F] (w : Valuation F Γ) (a b x y : F) :
    w (a * b * (x - y) ^ 7) = w (b * a * (y - x) ^ 7) := by
  rw [show b * a * (y - x) ^ 7 = -(a * b * (x - y) ^ 7) by ring, Valuation.map_neg]

theorem w973202 (m a b c x A : Γ) (hm : m ≠ 0) (hb : b ≤ m) (hc : c ≤ m)
    (h : m * x ≤ c * A) : a * b * x ^ 7 ≤ a * c * A ^ 7 := by
  have h7 : (m * x) ^ 7 ≤ (c * A) ^ 7 := pow_le_pow_left' h 7
  have hk : b * c ^ 6 ≤ m ^ 7 := by
    calc b * c ^ 6 ≤ m * m ^ 6 := mul_le_mul' hb (pow_le_pow_left' hc 6)
      _ = m ^ 7 := by rw [pow_succ' m 6]
  have w137697 : m ^ 7 * (a * b * x ^ 7) ≤ m ^ 7 * (a * c * A ^ 7) := by
    calc m ^ 7 * (a * b * x ^ 7) = a * b * (m * x) ^ 7 := by rw [mul_pow]; ac_rfl
      _ ≤ a * b * (c * A) ^ 7 := mul_le_mul' le_rfl h7
      _ = (b * c ^ 6) * (a * c * A ^ 7) := by
        rw [mul_pow, pow_succ c 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ m ^ 7 * (a * c * A ^ 7) := mul_le_mul' hk le_rfl
  have w321957 : m ^ 7 ≠ 0 := pow_ne_zero _ hm
  calc a * b * x ^ 7 = (m ^ 7)⁻¹ * (m ^ 7 * (a * b * x ^ 7)) := (inv_mul_cancel_left₀ w321957 _).symm
    _ ≤ (m ^ 7)⁻¹ * (m ^ 7 * (a * c * A ^ 7)) := mul_le_mul' le_rfl w137697
    _ = a * c * A ^ 7 := inv_mul_cancel_left₀ w321957 _

theorem w396445 {F : Type} [Field F] (w : Valuation F Γ) (m P Q : Γ)
    (a b c e la lb lc le : F) (hm : w (a + b) = m) (hm0 : m ≠ 0) (ha : w a ≤ m) (hb : w b ≤ m)
    (hc : w c ≤ m) (he : w e ≤ m) (hs : c + e = -(a + b))
    (hl : a * la + b * lb + c * lc + e * le = 0)
    (hP : w (a * b * (la - lb) ^ 7) = P) (hQ : w (c * e * (lc - le) ^ 7) = Q) :
    w (a * c * (la - lc) ^ 7) ≤ max P Q := by
  have w759487 : (a + b) * (la - lc) = -(b * (lb - la) + e * (le - lc)) := by
    linear_combination hl - lc * hs
  have hx : m * w (la - lc) ≤ max (w b * w (la - lb)) (w e * w (lc - le)) := by
    rw [← hm, ← Valuation.map_mul, w759487, Valuation.map_neg]
    refine (Valuation.map_add _ _ _).trans ?_
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_sub_swap w lb la,
      Valuation.map_sub_swap w le lc]
  rw [← hP, ← hQ]
  simp only [Valuation.map_mul, Valuation.map_pow]
  rcases le_max_iff.mp hx with h | h
  · exact le_max_of_le_left (w973202 m (w a) (w c) (w b) _ _ hm0 hc hb h)
  · refine le_max_of_le_right ?_
    calc w a * w c * w (la - lc) ^ 7 = w c * w a * w (la - lc) ^ 7 := by ac_rfl
      _ ≤ _ := w973202 m (w c) (w a) (w e) _ _ hm0 ha he h

theorem w897941 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ n746359 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem w963810 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u)
    (hz : w439130.w559789.o153732 D w u < w439130.w559789.f670928 D w u) : w (u 0 + u 1) < n746359 w u := by
  have hle : w (u 0 + u 1) ≤ n746359 w u :=
    (Valuation.map_add _ _ _).trans (max_le (w897941 w u 0) (w897941 w u 1))
  rcases lt_or_eq_of_le hle with h | hm
  · exact h
  exfalso
  refine (not_le.mpr hz) ?_
  have hm0 : n746359 w u ≠ 0 := by
    rw [← hm]; exact (Valuation.ne_zero_iff w).mpr (hu.off 0 1 (by decide))
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h4, map_zero]
  have hul : ∀ i, u i * (D (u i) / u i) = D (u i) := fun i => mul_div_cancel₀ _ (hu.ne i)
  have hl : u 0 * (D (u 0) / u 0) + u 1 * (D (u 1) / u 1) + u 2 * (D (u 2) / u 2) +
      u 3 * (D (u 3) / u 3) = 0 := by rw [hul, hul, hul, hul]; exact hD
  have w249091 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination h4
  have w447567 : u 3 + u 2 = -(u 0 + u 1) := by linear_combination h4
  have w453034 : w (u 1 + u 0) = n746359 w u := by rw [add_comm]; exact hm
  have hb := w897941 w u
  have hpp : ∀ i j, w439130.w559789.pp D w u i j =
      w (u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) / n746359 w u ^ 2 := by
    intro i j
    unfold w439130.w559789.pp
    rw [w833942 D (hu.ne i) (hu.ne j)]
  have key : ∀ i j, w (u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) ≤
      max (w (u 0 * u 1 * (D (u 0) / u 0 - D (u 1) / u 1) ^ 7))
        (w (u 2 * u 3 * (D (u 2) / u 2 - D (u 3) / u 3) ^ 7)) := by
    have w488714 := w396445 w _ _ _ (u 0) (u 1) (u 2) (u 3)
      (D (u 0) / u 0) (D (u 1) / u 1) (D (u 2) / u 2) (D (u 3) / u 3) hm hm0 (hb 0) (hb 1)
      (hb 2) (hb 3) w249091 hl rfl rfl
    have w500170 := w396445 w _ _ _ (u 0) (u 1) (u 3) (u 2)
      (D (u 0) / u 0) (D (u 1) / u 1) (D (u 3) / u 3) (D (u 2) / u 2) hm hm0 (hb 0) (hb 1)
      (hb 3) (hb 2) w447567 (by linear_combination hl) rfl (w607442 w _ _ _ _)
    have w542764 := w396445 w _ _ _ (u 1) (u 0) (u 2) (u 3)
      (D (u 1) / u 1) (D (u 0) / u 0) (D (u 2) / u 2) (D (u 3) / u 3) w453034 hm0 (hb 1) (hb 0)
      (hb 2) (hb 3) (by linear_combination h4) (by linear_combination hl)
      (w607442 w _ _ _ _) rfl
    have w661637 := w396445 w _ _ _ (u 1) (u 0) (u 3) (u 2)
      (D (u 1) / u 1) (D (u 0) / u 0) (D (u 3) / u 3) (D (u 2) / u 2) w453034 hm0 (hb 1) (hb 0)
      (hb 3) (hb 2) (by linear_combination h4) (by linear_combination hl)
      (w607442 w _ _ _ _) (w607442 w _ _ _ _)
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    all_goals first
      | (simp only [sub_self]; simp)
      | exact le_max_left _ _
      | exact le_max_right _ _
      | exact (w607442 w _ _ _ _).le.trans (le_max_left _ _)
      | exact (w607442 w _ _ _ _).le.trans (le_max_right _ _)
      | exact w488714 | exact w500170 | exact w542764 | exact w661637
      | exact (w607442 w _ _ _ _).le.trans w488714
      | exact (w607442 w _ _ _ _).le.trans w500170
      | exact (w607442 w _ _ _ _).le.trans w542764
      | exact (w607442 w _ _ _ _).le.trans w661637
  unfold w439130.w559789.f670928 w439130.w559789.o153732
  refine Finset.sup_le fun c _ => ?_
  have w157548 : ∀ x y : Γ, x ≤ y → x / n746359 w u ^ 2 ≤ y / n746359 w u ^ 2 := fun x y h => by
    rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' h le_rfl
  rw [hpp, hpp, hpp]
  rcases le_max_iff.mp (key c.1 c.2) with h | h
  · exact le_max_of_le_left (w157548 _ _ h)
  · exact le_max_of_le_right (w157548 _ _ h)

theorem w107657 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : w553964 x < w553964 y) : x < y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl h

theorem w589634 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hx0 : w875373 x = 0) (hy0 : w875373 y = 0)
    (h : x < y) : w553964 x < w553964 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at hx0 hy0
  simp only [w553964, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at h
  rcases h with h | ⟨-, h⟩
  · exact h
  · rw [hx0, hy0] at h; exact absurd h (lt_irrefl _)

theorem w177550 (hA : w851393) (hS : v652425) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (S : v895175 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (w190203 : w702175 S.w579066 S.δ0 q0)
    (hq : ∀ d, w702175 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (w333658 : o153732 D S.w579066 u < f670928 D S.w579066 u) (w775185 : o153732 D (S.w d) u < f670928 D (S.w d) u) (w070265 : ¬ w623087 D (S.w d) u) (h0 : S.w579066 (u 0) = n746359 S.w579066 u) (hd : S.w d (u 0) ≠ n746359 (S.w d) u) :
    w553964 (w450672 D (S.w d) (S.δ d) u) = w553964 (w450672 D S.w579066 S.δ0 u) := by
  exfalso
  apply w070265
  have w713276 : ∀ (v : Valuation F Γ) {g : F}, g ≠ 0 → v g ≠ 0 :=
    fun v g hg => (Valuation.ne_zero_iff v).mpr hg
  have w055743 := w963810 D S.w579066 u hu w333658
  have w700477 := w963810 D (S.w d) u hu w775185
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← Fin.sum_univ_four]; exact hu.eq
  have h1 : S.w579066 (u 1) = n746359 S.w579066 u := by
    have hlt : S.w579066 (u 0 + u 1) < S.w579066 (-u 0) := by rw [Valuation.map_neg, h0]; exact w055743
    have := Valuation.map_add_eq_of_lt_right S.w579066 hlt
    rw [show u 0 + u 1 + -u 0 = u 1 by ring, Valuation.map_neg] at this
    rw [this, h0]
  have w579870 : S.w d (u 0) < n746359 (S.w d) u := lt_of_le_of_ne (w897941 _ u 0) hd
  have w110546 : S.w d (u 1) < n746359 (S.w d) u := by
    refine lt_of_le_of_ne (w897941 _ u 1) fun w477685 => ?_
    have := Valuation.map_add_eq_of_lt_right (S.w d) (w579870.trans_eq w477685.symm)
    exact absurd (this.trans w477685) (ne_of_lt w700477)
  have h23 : S.w d (u 2 + u 3) < n746359 (S.w d) u := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination h4, Valuation.map_neg]; exact w700477
  have h3 : S.w d (u 3) = n746359 (S.w d) u := by
    by_contra h3
    have w977972 : S.w d (u 3) < n746359 (S.w d) u := lt_of_le_of_ne (w897941 _ u 3) h3
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w d (u i))
    change n746359 (S.w d) u = S.w d (u k) at hk
    fin_cases k
    · exact absurd hk (ne_of_gt w579870)
    · exact absurd hk (ne_of_gt w110546)
    · have := Valuation.map_add_eq_of_lt_left (S.w d) (w977972.trans_eq hk)
      exact absurd (this.trans hk.symm) (ne_of_lt h23)
    · exact absurd hk (ne_of_gt w977972)
  refine ⟨w775185, ?_, h3 ▸ w700477⟩
  apply w107657 (w713276 _ (hu.off 0 1 (by decide))) (w713276 _ (hu.ne 1))
  rw [S.size, S.size]
  apply w589634 (w713276 _ (hu.off 0 1 (by decide))) (w713276 _ (hu.ne 1)) (S.w342915 _) (S.w342915 _)
  rw [h1]
  exact w055743

theorem w577751 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    w553964 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [w553964]

theorem w306435 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    w875373 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [w875373]

def w413933 : Γ →*₀ ℝ where
  toFun γ := if γ = 0 then 0 else Real.exp (w553964 γ)
  map_zero' := by simp
  map_one' := by
    have h1 : (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [one_ne_zero, ↓reduceIte, h1, w577751]
    simp
  map_mul' a b := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
    obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
    rw [← WithZero.coe_mul]
    simp only [WithZero.coe_ne_zero, ↓reduceIte, w577751, toAdd_mul, ofLex_add,
      Prod.fst_add, Real.exp_add]

theorem w163793 {a : Γ} (ha : a ≠ 0) : w413933 a = Real.exp (w553964 a) := by
  simp [w413933, ha]

theorem w240245 {a : Γ} : w413933 a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_contra ha
    rw [w163793 ha] at h
    exact (Real.exp_pos _).ne' h
  · rintro rfl
    simp

theorem w230070 (a : Γ) : 0 ≤ w413933 a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [w163793 ha]
    exact (Real.exp_pos _).le

theorem w713484 : Monotone w413933 := by
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using w230070 b
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm hab zero_le)
  rw [w163793 ha, w163793 hb]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [w577751, w577751]
  apply Real.exp_le_exp.mpr
  have h2 : Multiplicative.toAdd x ≤ Multiplicative.toAdd y :=
    Multiplicative.toAdd_le.mpr (WithZero.coe_le_coe.mp hab)
  exact (Prod.Lex.le_iff'.mp h2).1

theorem w715139 {a b : Γ} (h : w553964 a = w553964 b) (hz : a = 0 ↔ b = 0) :
    w413933 a = w413933 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [hz.mp rfl]
  · rw [w163793 ha, w163793 (fun hb => ha (hz.mpr hb)), h]

theorem w875302 {a b : Γ} (h : w413933 a = w413933 b) : w553964 a = w553964 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · have hb : b = 0 := w240245.mp (by rw [← h]; simp)
    rw [hb]
  have hb : b ≠ 0 := fun hb => ha (w240245.mp (by rw [h, hb]; simp))
  rw [w163793 ha, w163793 hb] at h
  exact Real.exp_injective h

theorem w434098 {a b : Γ} (ha : w875373 a = 0) (hb : w875373 b = 0)
    (h : w413933 a = w413933 b) : a = b := by
  rcases eq_or_ne a 0 with rfl | ha0
  · exact (w240245.mp (by rw [← h]; simp)).symm
  have w055743 : b ≠ 0 := fun hb => ha0 (w240245.mp (by rw [h, hb]; simp))
  have hl := w875302 h
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha0
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp w055743
  rw [w577751, w577751] at hl
  rw [w306435] at ha hb
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by omega)

theorem w775765 (a b : Γ) :
    w413933 (max a b) = max (w413933 a) (w413933 b) :=
  w713484.map_max

theorem w244558 (a b : Γ) :
    w413933 (min a b) = min (w413933 a) (w413933 b) :=
  w713484.map_min

theorem w465450 (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (max (max (f 0) (f 1)) (f 2)) (f 3) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · simp only [max_le_iff]
    exact ⟨⟨⟨Finset.le_sup (f := f) (Finset.mem_univ 0),
      Finset.le_sup (f := f) (Finset.mem_univ 1)⟩,
      Finset.le_sup (f := f) (Finset.mem_univ 2)⟩, Finset.le_sup (f := f) (Finset.mem_univ 3)⟩

def w447904 {F : Type} [Field F] (w : Valuation F Γ) (x : F) : ℝ := w413933 (w x)

theorem w359363 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    w447904 w (x * y) = w447904 w x * w447904 w y := by
  simp [w447904]

theorem w937143 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    w447904 w (x / y) = w447904 w x / w447904 w y := by
  simp [w447904, map_div₀]

theorem w529294 {F : Type} [Field F] (w : Valuation F Γ) (x : F) :
    w447904 w x⁻¹ = (w447904 w x)⁻¹ := by
  simp [w447904, map_inv₀]

theorem w696775 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (n : ℕ) :
    w447904 w (x ^ n) = w447904 w x ^ n := by
  simp [w447904]

theorem w794161 {F : Type} [Field F] (w : Valuation F Γ) (x : F) :
    w447904 w (-x) = w447904 w x := by
  simp [w447904]

theorem w288532 {F : Type} [Field F] (w : Valuation F Γ) : w447904 w 1 = 1 := by
  simp [w447904]

theorem w830984 {F : Type} [Field F] (w : Valuation F Γ) (x : F) :
    0 ≤ w447904 w x := w230070 _

theorem w766654 {F : Type} [Field F] (w : Valuation F Γ) {x : F} (hx : x ≠ 0) :
    0 < w447904 w x := by
  refine lt_of_le_of_ne (w830984 w x) (fun h => hx ?_)
  exact (Valuation.zero_iff w).mp (w240245.mp h.symm)

theorem w341658 {F : Type} [Field F] (w : Valuation F Γ) {x : F} {c : Γ} (h : w x ≤ c) :
    w447904 w x ≤ w413933 c := w713484 h

theorem w195531 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    w447904 w (x + y) ≤ max (w447904 w x) (w447904 w y) := by
  unfold w447904
  rw [← w775765]
  exact w713484 (w.map_add x y)

theorem w422306 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    w447904 w (x - y) ≤ max (w447904 w x) (w447904 w y) := by
  rw [sub_eq_add_neg, ← w794161 w y]
  exact w195531 w x (-y)

theorem w980620 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    w447904 w x ≤ max (w447904 w (x - y)) (w447904 w y) := by
  have := w195531 w (x - y) y
  rwa [sub_add_cancel] at this

theorem w240530 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : v090508 2 w δ) (g h : F) :
    w447904 w (δ (g + h) - δ g - δ h) ≤
      w447904 w 2 * max (w447904 w g) (w447904 w h) := by
  have := w713484 (hδ.add g h)
  simpa [w447904, w775765] using this

theorem w907845 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : v090508 2 w δ) (g h : F) :
    w447904 w (δ (g * h) - g * δ h - h * δ g) ≤
      w447904 w 2 * (w447904 w g * w447904 w h) := by
  have := w713484 (hδ.mul g h)
  simpa [w447904] using this

theorem w499369 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : v090508 2 w δ) : δ 0 = 0 := by
  have := hδ.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
  exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)

theorem w489303 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : v090508 2 w δ) : w447904 w (δ 1) ≤ w447904 w 2 := by
  have := w907845 hδ 1 1
  simp only [w288532, one_mul, mul_one] at this
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, w794161] at this

theorem w230511 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : v090508 2 w δ) : w447904 w (δ (-1)) ≤ w447904 w 2 := by
  have h1 := w240530 hδ 1 (-1)
  rw [add_neg_cancel, w499369 hδ, w794161, w288532, max_self, mul_one] at h1
  have h2 := w980620 w (δ (-1)) (-(0 - δ 1 - δ (-1)))
  rw [show δ (-1) - -(0 - δ 1 - δ (-1)) = -δ 1 by ring, w794161, w794161] at h2
  exact h2.trans (max_le (w489303 hδ) h1)

theorem w522473 {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0) {x : F} {c : ℝ}
    (h : w447904 w x ≤ w447904 w 2 * c) : w447904 w (x / 2) ≤ c := by
  rw [w937143, div_le_iff₀ (w766654 w h2)]
  linarith

theorem w796161 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {g h h' : F}
    (hg : g ≠ 0) (hh : h ≠ 0) (hh' : h' ≠ 0) :
    w447904 w (w403562 D δ g (h * h') - w403562 D δ g h - w403562 D δ g h') ≤ w447904 w (v407895 D g) := by
  have e : w403562 D δ g (h * h') - w403562 D δ g h - w403562 D δ g h' =
      (-(δ (h * h') - h * δ h' - h' * δ h) * (D g / g) / (h * h')) / 2 := by
    unfold w403562 symbol
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e]
  apply w522473 w h2
  rw [w937143, w359363, w794161, w359363,
    div_le_iff₀ (mul_pos (w766654 w hh) (w766654 w hh'))]
  have := w907845 hδ h h'
  have hn := w830984 w (v407895 D g)
  unfold v407895 at hn ⊢
  nlinarith [w830984 w (D g / g)]

theorem w876381 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {g : F} (hg : g ≠ 0) :
    w447904 w (w403562 D δ g (-1)) ≤ w447904 w (v407895 D g) := by
  have e : w403562 D δ g (-1) = δ (-1) * (D g / g) / 2 := by
    unfold w403562 symbol
    rw [map_neg, D.map_one_eq_zero]
    field_simp
    ring
  rw [e]
  apply w522473 w h2
  rw [w359363]
  unfold v407895
  exact mul_le_mul_of_nonneg_right (w230511 hδ) (w830984 _ _)

theorem w697429 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    w447904 w (w403562 D δ g (-h) - w403562 D δ g h) ≤ w447904 w (v407895 D g) := by
  have h1 := w796161 D hδ h2 hg (neg_ne_zero.mpr one_ne_zero) hh
  rw [neg_one_mul] at h1
  have h3 := w195531 w (w403562 D δ g (-h) - w403562 D δ g (-1) - w403562 D δ g h) (w403562 D δ g (-1))
  rw [show w403562 D δ g (-h) - w403562 D δ g (-1) - w403562 D δ g h + w403562 D δ g (-1) =
    w403562 D δ g (-h) - w403562 D δ g h by ring] at h3
  exact h3.trans (max_le h1 (w876381 D hδ h2 hg))

theorem w325736 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) : w403562 D δ g g = 0 := by
  unfold w403562 symbol
  simp

theorem w935113 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    w447904 w (w403562 D δ g⁻¹ h + w403562 D δ g h) ≤ w447904 w (v407895 D h) := by
  have e : w403562 D δ g⁻¹ h + w403562 D δ g h =
      (δ 1 - (δ (g * g⁻¹) - g * δ g⁻¹ - g⁻¹ * δ g)) * (D h / h) / 2 := by
    rw [mul_inv_cancel₀ hg]
    unfold w403562 symbol
    rw [D.leibniz_inv, smul_eq_mul]
    field_simp
    ring
  rw [e]
  apply w522473 w h2
  rw [w359363]
  unfold v407895
  apply mul_le_mul_of_nonneg_right _ (w830984 _ _)
  have hm := w907845 hδ g g⁻¹
  have hgg : w447904 w g * w447904 w g⁻¹ = 1 := by
    rw [← w359363, mul_inv_cancel₀ hg, w288532]
  rw [hgg, mul_one] at hm
  exact (w422306 w _ _).trans (max_le (w489303 hδ) hm)

theorem w029913 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) (w420040 : 1 + h ≠ 0) :
    w447904 w ((1 + h) * w403562 D δ g (1 + h) - h * w403562 D δ g h) ≤
      max 1 (w447904 w h) * w447904 w (v407895 D g) := by
  have e : (1 + h) * w403562 D δ g (1 + h) - h * w403562 D δ g h =
      -((δ (1 + h) - δ 1 - δ h) + δ 1) * (D g / g) / 2 := by
    unfold w403562 symbol
    rw [map_add, D.map_one_eq_zero, zero_add]
    field_simp
    ring
  rw [e]
  apply w522473 w h2
  rw [w359363, w794161]
  unfold v407895
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (w830984 _ _)
  have ha := w240530 hδ 1 h
  rw [w288532] at ha
  have h1 := w489303 hδ
  have h2p := w830984 w 2
  refine (w195531 w _ _).trans (max_le ha ?_)
  nlinarith [le_max_left 1 (w447904 w h)]

theorem w830787 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x : F) :
    w447904 w (v407895 D x) = w447904 w (D x) / w447904 w x := by
  unfold v407895
  rw [w937143]

theorem w154295 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : v407895 D (-x) = v407895 D x := by
  unfold v407895
  rw [map_neg, neg_div_neg_eq]

theorem w694431 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {x : F} (hx : x ≠ 0) :
    w447904 w (v407895 D x⁻¹) = w447904 w (v407895 D x) := by
  have e : v407895 D x⁻¹ = -v407895 D x := by
    unfold v407895
    rw [D.leibniz_inv, smul_eq_mul]
    field_simp
  rw [e, w794161]

theorem w920650 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w447904 w (v407895 D (x * y)) ≤ max (w447904 w (v407895 D x)) (w447904 w (v407895 D y)) := by
  have e : v407895 D (x * y) = v407895 D x + v407895 D y := by
    unfold v407895
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e]
  exact w195531 w _ _

theorem w241956 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {c : F} (h : w447904 w (1 + c) = w447904 w c) :
    w447904 w (v407895 D (1 + c)) = w447904 w (v407895 D c) := by
  rw [w830787, w830787, h, map_add, D.map_one_eq_zero, zero_add]

theorem w466959 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ δ' : F → F} (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {U h : F}
    (hU : U ≠ 0) (hh : h ≠ 0) (hk : 1 + h ≠ 0)
    (w857782 : w447904 w (w403562 D δ' U (-(1 + h)) - w403562 D δ U (-(1 + h))) ≤
      max (w447904 w (v407895 D U)) (w447904 w (v407895 D (-(1 + h)))))
    (w062830 : w447904 w h = 1) (hrk : w447904 w (1 + h) = 1) :
    w447904 w (-(1 + h) * w403562 D δ' U (-(1 + h)) + h * w403562 D δ U h) ≤
      max (w447904 w (v407895 D U)) (w447904 w (v407895 D h)) := by
  have w559446 : w447904 w (v407895 D (-(1 + h))) = w447904 w (v407895 D h) := by
    rw [w154295, w241956 D w (hrk.trans w062830.symm)]
  rw [w559446] at w857782
  have e : -(1 + h) * w403562 D δ' U (-(1 + h)) + h * w403562 D δ U h =
      -(1 + h) * (w403562 D δ' U (-(1 + h)) - w403562 D δ U (-(1 + h))) +
      (-(1 + h) * (w403562 D δ U (-(1 + h)) - w403562 D δ U (1 + h))) +
      -((1 + h) * w403562 D δ U (1 + h) - h * w403562 D δ U h) := by ring
  rw [e]
  have t2 := w697429 D hδ h2 hU hk
  have w823203 := w029913 D hδ h2 hU hh hk
  rw [w062830, max_self, one_mul] at w823203
  refine (w195531 w _ _).trans (max_le ((w195531 w _ _).trans (max_le ?_ ?_)) ?_)
  · rw [w359363, w794161, hrk, one_mul]
    exact w857782
  · rw [w359363, w794161, hrk, one_mul]
    exact t2.trans (le_max_left _ _)
  · rw [w794161]
    exact w823203.trans (le_max_left _ _)

theorem w020883 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ δ' : F → F} (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {U b : F}
    (hU : U ≠ 0) (hb : b ≠ 0) (hA : 1 + -(b * U⁻¹) ≠ 0)
    (w857782 : w447904 w (w403562 D δ' U b - w403562 D δ U b) ≤
      max (w447904 w (v407895 D U)) (w447904 w (v407895 D b)))
    (w877478 : w447904 w b = w447904 w U) (w207605 : w447904 w (1 + -(b * U⁻¹)) ≤ 1) :
    w447904 w (b * w403562 D δ' U b - U * (1 + -(b * U⁻¹)) * w403562 D δ U⁻¹ (-(1 + -(b * U⁻¹)))) ≤
      w447904 w U * max (w447904 w (v407895 D U)) (w447904 w (v407895 D b)) := by
  set V := U⁻¹ with hV
  set m := -(b * V) with hm
  set A := 1 + m with w948971
  have hV0 : V ≠ 0 := inv_ne_zero hU
  have w632953 : b * V ≠ 0 := mul_ne_zero hb hV0
  have hm0 : m ≠ 0 := neg_ne_zero.mpr w632953
  have w204459 := w766654 w hU
  have hrm : w447904 w m = 1 := by
    rw [hm, w794161, w359363, hV, w529294, w877478]
    field_simp
  have w619027 : w447904 w (v407895 D V) = w447904 w (v407895 D U) := w694431 D w hU
  have e : b * w403562 D δ' U b - U * A * w403562 D δ V (-A) =
      b * (w403562 D δ' U b - w403562 D δ U b) + b * (w403562 D δ V b + w403562 D δ U b) +
      b * ((w403562 D δ V (-(b * V)) - w403562 D δ V (b * V)) +
        (w403562 D δ V (b * V) - w403562 D δ V b - w403562 D δ V V) + w403562 D δ V V) -
      U * (A * w403562 D δ V A - m * w403562 D δ V m) + U * A * (-(w403562 D δ V (-A) - w403562 D δ V A)) := by
    have w262958 : U * m = -b := by rw [hm, hV]; field_simp
    rw [w948971, ← hm]
    linear_combination (-(w403562 D δ V m)) * w262958
  rw [e]
  have w748634 := w935113 D hδ h2 hU hb
  have w960624 := w697429 D hδ h2 hV0 w632953
  have w046282 := w796161 D hδ h2 hV0 hb hV0
  have w673434 := w029913 D hδ h2 hV0 hm0 hA
  have w105799 := w697429 D hδ h2 hV0 hA
  rw [hrm, max_self, one_mul] at w673434
  rw [w325736] at w046282 ⊢
  rw [w619027] at w960624 w046282 w673434 w105799
  set M := max (w447904 w (v407895 D U)) (w447904 w (v407895 D b))
  have hM1 : w447904 w (v407895 D U) ≤ M := le_max_left _ _
  have hM2 : w447904 w (v407895 D b) ≤ M := le_max_right _ _
  have w509288 : 0 ≤ M := (w830984 _ _).trans hM1
  have w407511 : w447904 w ((w403562 D δ V (-(b * V)) - w403562 D δ V (b * V)) +
      (w403562 D δ V (b * V) - w403562 D δ V b - 0) + 0) ≤ M := by
    rw [add_zero]
    refine (w195531 w _ _).trans (max_le (w960624.trans hM1) ?_)
    rw [sub_zero]
    simpa using w046282.trans hM1
  refine (w195531 w _ _).trans (max_le ((w422306 w _ _).trans (max_le
    ((w195531 w _ _).trans (max_le ((w195531 w _ _).trans
      (max_le ?_ ?_)) ?_)) ?_)) ?_)
  · rw [w359363, w877478]
    exact mul_le_mul_of_nonneg_left w857782 w204459.le
  · rw [w359363, w877478]
    exact mul_le_mul_of_nonneg_left (w748634.trans hM2) w204459.le
  · rw [w359363, w877478]
    exact mul_le_mul_of_nonneg_left w407511 w204459.le
  · rw [w359363]
    exact mul_le_mul_of_nonneg_left (w673434.trans hM1) w204459.le
  · rw [w359363, w359363, w794161]
    calc w447904 w U * w447904 w A * w447904 w (w403562 D δ V (-A) - w403562 D δ V A)
        ≤ w447904 w U * 1 * M := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left w207605 w204459.le) (w105799.trans hM1)
            (w830984 _ _) (by positivity)
      _ = w447904 w U * M := by ring

theorem w553134 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) :
    w447904 w x ≤ max (w447904 w (x + y)) (w447904 w y) := by
  have := w422306 w (x + y) y
  rwa [add_sub_cancel_right] at this

theorem w514301 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    w413933 (n746359 w v) = max (max (max (w447904 w (v 0)) (w447904 w (v 1)))
      (w447904 w (v 2))) (w447904 w (v 3)) := by
  unfold n746359
  rw [w465450]
  simp only [w775765, w447904]

theorem w677750 {ι : Type} (s : Finset ι) (hs : s.Nonempty) (f g : ι → Γ)
    (h : ∀ i, w413933 (f i) = w413933 (g i)) :
    w413933 (s.sup f) = w413933 (s.sup g) := by
  obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup s hs f
  obtain ⟨j, hj, w163131⟩ := Finset.exists_mem_eq_sup s hs g
  apply le_antisymm
  · rw [hfi, h i]
    exact w713484 (Finset.le_sup hi)
  · rw [w163131, ← h j]
    exact w713484 (Finset.le_sup hj)

theorem w736215 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    w413933 (w439130.w559789.pp D w u i j) =
      w447904 w (u i * u j * v407895 D (u i / u j) ^ 7) / w413933 (n746359 w u) ^ 2 := by
  unfold w439130.w559789.pp
  rw [map_div₀, map_pow]
  rfl

theorem w863683 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w413933 (v081207 w u) = min (max (w447904 w (u 0)) (w447904 w (u 1)))
      (max (w447904 w (u 2)) (w447904 w (u 3))) / w413933 (n746359 w u) := by
  unfold v081207
  rw [map_div₀, w244558, w775765, w775765]
  rfl

def w532243 (e n b N s j : ℝ) : ℝ :=
  max (max ((e * n) ^ 7) (((b / N) ^ 7 * e ^ 2 / s ^ 5) ^ 7))
    (max ((s * e) ^ 6 * j ^ 8) (j ^ 14))

theorem w129534 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) :
    w413933 (w439130.w559789.w450672 D w δ u) = w532243 (w413933 (w439130.w559789.f670928 D w u))
      (w413933 (w439130.w559789.o153732 D w u)) (w447904 w (u 0 + u 1))
      (w413933 (n746359 w u)) (w413933 (v081207 w u))
      (w413933 (w439130.w559789.w541482 D w δ u)) := by
  unfold w439130.w559789.w450672 w532243
  simp only [w775765, map_mul, map_pow, map_div₀]
  rfl

theorem w355258 {e n b N s j j' : ℝ} (he : 0 ≤ e) (hn : 0 ≤ n) (w713276 : n ≤ e) (hs : 0 < s)
    (hb : b / N = s) (hj : 0 ≤ j) (hj' : 0 ≤ j')
    (h1 : j ≤ max j' (max (s * e) n)) (h2 : j' ≤ max j (max (s * e) n)) :
    w532243 e n b N s j = w532243 e n b N s j' := by
  have w038255 : ((b / N) ^ 7 * e ^ 2 / s ^ 5) ^ 7 = (s * e) ^ 14 := by
    rw [hb]
    field_simp
  have w671154 : 0 ≤ s * e := mul_nonneg hs.le he
  have key : ∀ x, 0 ≤ x → x ≤ max (s * e) n →
      max ((s * e) ^ 6 * x ^ 8) (x ^ 14) ≤ max ((e * n) ^ 7) ((s * e) ^ 14) := by
    intro x hx hxm
    rcases le_total (s * e) n with hc | hc
    · rw [max_eq_right hc] at hxm
      have w428469 : n ^ 14 ≤ (e * n) ^ 7 := by
        rw [mul_pow, show n ^ 14 = n ^ 7 * n ^ 7 by ring]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn w713276 7) (pow_nonneg hn 7)
      refine le_max_of_le_left (max_le ?_ ?_)
      · calc (s * e) ^ 6 * x ^ 8 ≤ n ^ 6 * n ^ 8 :=
              mul_le_mul (pow_le_pow_left₀ w671154 hc 6) (pow_le_pow_left₀ hx hxm 8)
                (pow_nonneg hx 8) (pow_nonneg hn 6)
          _ = n ^ 14 := by ring
          _ ≤ _ := w428469
      · exact (pow_le_pow_left₀ hx hxm 14).trans w428469
    · rw [max_eq_left hc] at hxm
      refine le_max_of_le_right (max_le ?_ ?_)
      · calc (s * e) ^ 6 * x ^ 8 ≤ (s * e) ^ 6 * (s * e) ^ 8 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxm 8) (pow_nonneg w671154 6)
          _ = (s * e) ^ 14 := by ring
      · exact pow_le_pow_left₀ hx hxm 14
  unfold w532243
  rw [w038255]
  by_cases hjm : j ≤ max (s * e) n
  · by_cases w396627 : j' ≤ max (s * e) n
    · rw [max_eq_left (key j hj hjm), max_eq_left (key j' hj' w396627)]
    · exact absurd (h2.trans (max_le hjm le_rfl)) w396627
  · have hj1 : j ≤ j' := by
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exact absurd h hjm
    have w396627 : ¬ j' ≤ max (s * e) n := fun h => hjm (hj1.trans h)
    have hj2 : j' ≤ j := by
      rcases le_max_iff.mp h2 with h | h
      · exact h
      · exact absurd h w396627
    rw [le_antisymm hj1 hj2]

theorem w960964 {P N x z E M : ℝ} (hP : 0 ≤ P) (hN : 0 ≤ N) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (h1 : x ≤ max z E) (h2 : z ≤ max x E) (hM : P * E ^ 7 * N ^ 3 ≤ M) :
    P * x ^ 7 * N ^ 3 ≤ max (P * z ^ 7 * N ^ 3) M ∧
      P * z ^ 7 * N ^ 3 ≤ max (P * x ^ 7 * N ^ 3) M := by
  have mono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → P * a ^ 7 * N ^ 3 ≤ P * b ^ 7 * N ^ 3 := by
    intro a b ha hab
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 7) hP)
      (pow_nonneg hN 3)
  constructor
  · rcases le_total z E with h | h
    · rw [max_eq_right h] at h1
      exact le_max_of_le_right ((mono x E hx h1).trans hM)
    · rw [max_eq_left h] at h1
      exact le_max_of_le_left (mono x z hx h1)
  · rcases le_total x E with h | h
    · rw [max_eq_right h] at h2
      exact le_max_of_le_right ((mono z E hz h2).trans hM)
    · rw [max_eq_left h] at h2
      exact le_max_of_le_left (mono z x hz h2)

theorem w606378 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (u : Fin 4 → F) : w875373 (n746359 S.w579066 u) = 0 := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.w579066 (u i))
  unfold n746359
  rw [hk]
  exact S.w342915 _

theorem w423263 {F : Type} [Field F] (u : Fin 4 → F) :
    (∏ i, w023256 u i) = ∏ i, u i := by
  simp [w023256, Fin.prod_univ_four]
  ring

theorem w796459 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    w413933 (n746359 w (w023256 u)) = w413933 (n746359 w u) := by
  rw [w514301, w514301]
  simp only [w023256, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  apply le_antisymm <;> refine max_le (max_le (max_le ?_ ?_) ?_) ?_ <;>
    simp only [le_max_iff, le_refl, true_or, or_true]

theorem w570140 (a N M : ℝ) (ha : a ≠ 0) : a / N * M / a = M / N := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · field_simp

theorem w152293 (hA : w851393) (hS : v652425) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (S : v895175 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (w190203 : w702175 S.w579066 S.δ0 q0)
    (hq : ∀ d, w702175 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (w333658 : o153732 D S.w579066 u < f670928 D S.w579066 u) (w775185 : o153732 D (S.w d) u < f670928 D (S.w d) u) (w070265 : w623087 D (S.w d) u) (w595136 : ¬ w623087 D S.w579066 u) :
    w553964 (w450672 D (S.w d) (S.δ d) u) = w553964 (w450672 D S.w579066 S.δ0 u) := by
  have h2 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have w240261 : ∀ g, w447904 (S.w d) g = w447904 S.w579066 g := fun g =>
    w715139 (S.size d g) (by rw [Valuation.zero_iff, Valuation.zero_iff])
  have hnA : w413933 (n746359 (S.w d) u) = w413933 (n746359 S.w579066 u) := by
    rw [w514301, w514301]
    simp only [w240261]
  have hpp : ∀ i j, w413933 (w439130.w559789.pp D (S.w d) u i j) =
      w413933 (w439130.w559789.pp D S.w579066 u i j) := by
    intro i j
    rw [w736215, w736215, w240261, hnA]
  have hep : w413933 (w439130.w559789.f670928 D (S.w d) u) =
      w413933 (w439130.w559789.f670928 D S.w579066 u) :=
    w677750 _ Finset.univ_nonempty _ _ (fun c => hpp c.1 c.2)
  have hnn : w413933 (w439130.w559789.o153732 D (S.w d) u) =
      w413933 (w439130.w559789.o153732 D S.w579066 u) := by
    unfold w439130.w559789.o153732
    rw [w775765, w775765, hpp, hpp]
  have w890153 : w413933 (v081207 (S.w d) u) = w413933 (v081207 S.w579066 u) := by
    rw [w863683, w863683]
    simp only [w240261, hnA]
  have w901503 : w413933 (w439130.w559789.w541482 D (S.w d) (S.δ d) u) =
      w447904 S.w579066 ((∏ i, u i) * w439130.w559789.w793085 D (S.δ d) u ^ 7) *
        w413933 (n746359 S.w579066 u) ^ 3 := by
    unfold w439130.w559789.w541482
    simp only [w070265, ↓reduceIte]
    rw [map_mul, map_pow, hnA]
    exact congrArg (· * _) (w240261 _)
  apply w875302
  rw [w129534, w129534, hep, hnn, w240261, hnA, w890153, w901503]
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have w713276 := hu.ne
  have w254759 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have w704676 : S.w d (u 0) = S.w d (u 1) := by
    have e : u 0 = -u 1 + (u 0 + u 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg]; exact w070265.2.1),
      Valuation.map_neg]
  have w417024 : S.w d (u 2) = S.w d (u 3) := by
    have e : u 2 = -u 3 + -(u 0 + u 1) := by linear_combination hsum
    rw [e, Valuation.map_add_eq_of_lt_left _
      (by rw [Valuation.map_neg, Valuation.map_neg]; exact w070265.2.2), Valuation.map_neg]
  have w937686 : w447904 S.w579066 (u 0) = w447904 S.w579066 (u 1) := by
    rw [← w240261 (u 0), ← w240261 (u 1)]
    unfold w447904
    rw [w704676]
  have w860190 : w447904 S.w579066 (u 2) = w447904 S.w579066 (u 3) := by
    rw [← w240261 (u 2), ← w240261 (u 3)]
    unfold w447904
    rw [w417024]
  have hb1 : w447904 S.w579066 (u 0 + u 1) ≤ w447904 S.w579066 (u 1) := by
    rw [← w240261 (u 0 + u 1), ← w240261 (u 1)]
    exact w713484 w070265.2.1.le
  have w924906 : w447904 S.w579066 (u 0 + u 1) ≤ w447904 S.w579066 (u 3) := by
    rw [← w240261 (u 0 + u 1), ← w240261 (u 3)]
    exact w713484 w070265.2.2.le
  have w650225 : w447904 S.w579066 (u 1) ≤ w447904 S.w579066 (u 0 + u 1) ∨
      w447904 S.w579066 (u 3) ≤ w447904 S.w579066 (u 0 + u 1) := by
    by_contra hc
    rw [not_or, not_le, not_le] at hc
    apply w595136
    refine ⟨w333658, ?_, ?_⟩
    · by_contra h
      rw [not_lt] at h
      exact absurd (w713484 h) (not_le.mpr hc.1)
    · by_contra h
      rw [not_lt] at h
      exact absurd (w713484 h) (not_le.mpr hc.2)
  have hN := w514301 S.w579066 u
  have hs := w863683 S.w579066 u
  have hne' : w413933 (w439130.w559789.o153732 D S.w579066 u) ≤ w413933 (w439130.w559789.f670928 D S.w579066 u) :=
    w713484 w333658.le
  have w692786 : w413933 (w439130.w559789.pp D S.w579066 u 1 3) ≤
      w413933 (w439130.w559789.f670928 D S.w579066 u) :=
    w713484 (Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D S.w579066 u c.1 c.2)
      (Finset.mem_univ (1, 3)))
  have w237631 : w413933 (w439130.w559789.pp D S.w579066 u 2 3) ≤
      w413933 (w439130.w559789.o153732 D S.w579066 u) :=
    w713484 (le_max_right _ _)
  have w298922 : w413933 (w439130.w559789.pp D S.w579066 u 0 1) ≤
      w413933 (w439130.w559789.o153732 D S.w579066 u) :=
    w713484 (le_max_left _ _)
  have hP : w447904 S.w579066 (∏ i, u i) = w447904 S.w579066 (u 0) * w447904 S.w579066 (u 1) *
      w447904 S.w579066 (u 2) * w447904 S.w579066 (u 3) := by
    rw [Fin.prod_univ_four, w359363, w359363, w359363]
  have hpos : ∀ i, 0 < w447904 S.w579066 (u i) := fun i => w766654 _ (w713276 i)
  have hβ := w766654 S.w579066 w254759
  rw [w359363, w696775]
  have hu0 := w713276 0
  have hu1 := w713276 1
  have hu2 := w713276 2
  have hu3 := w713276 3
  have w128625 : 0 < w413933 (n746359 S.w579066 u) := by
    rw [hN]
    exact lt_max_of_lt_right (hpos 3)
  have w052339 : w413933 (n746359 S.w579066 u) ≠ 0 := w128625.ne'
  have w281274 : 0 < w413933 (v081207 S.w579066 u) := by
    rw [hs]
    exact div_pos (lt_min (lt_max_of_lt_left (hpos 0)) (lt_max_of_lt_left (hpos 2))) w128625
  have he0 := w230070 (w439130.w559789.f670928 D S.w579066 u)
  have w143865 := w230070 (w439130.w559789.o153732 D S.w579066 u)
  have hP0 := w830984 S.w579066 (∏ i, u i)
  have w922401 : w413933 (w439130.w559789.pp D S.w579066 u 1 3) = w447904 S.w579066 (u 1) *
      w447904 S.w579066 (u 3) * w447904 S.w579066 (v407895 D (u 1 / u 3)) ^ 7 /
        w413933 (n746359 S.w579066 u) ^ 2 := by
    rw [w736215, w359363, w359363, w696775]
  have w832416 : w413933 (w439130.w559789.pp D S.w579066 u 2 3) = w447904 S.w579066 (u 2) *
      w447904 S.w579066 (u 3) * w447904 S.w579066 (v407895 D (u 2 / u 3)) ^ 7 /
        w413933 (n746359 S.w579066 u) ^ 2 := by
    rw [w736215, w359363, w359363, w696775]
  have w015815 : w413933 (w439130.w559789.pp D S.w579066 u 0 1) = w447904 S.w579066 (u 0) *
      w447904 S.w579066 (u 1) * w447904 S.w579066 (v407895 D (u 0 / u 1)) ^ 7 /
        w413933 (n746359 S.w579066 u) ^ 2 := by
    rw [w736215, w359363, w359363, w696775]
  have hU : u 1 / u 3 ≠ 0 := div_ne_zero hu1 hu3
  by_cases hc : S.w579066 (u 0) = n746359 S.w579066 u
  ·
    have w800745 : w413933 (w439130.w559789.w541482 D S.w579066 S.δ0 u) = w447904 S.w579066 (∏ i, u i) *
        w447904 S.w579066 (w403562 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 /
          w413933 (n746359 S.w579066 u) ^ 4 := by
      unfold w439130.w559789.w541482 w439130.w559789.w648164
      simp only [w595136, hc, ↓reduceIte]
      rw [map_div₀, map_pow]
      change w447904 S.w579066 _ / _ = _
      rw [w359363, w696775]
    rw [w800745]
    have w827046 : w447904 S.w579066 (u 0) = w413933 (n746359 S.w579066 u) := congrArg w413933 hc
    have w476229 : w447904 S.w579066 (u 1) = w413933 (n746359 S.w579066 u) := w937686 ▸ w827046
    have w712923 : w447904 S.w579066 (u 3) ≤ w413933 (n746359 S.w579066 u) := by
      rw [hN]
      exact le_max_right _ _
    have w877520 : w447904 S.w579066 (u 0 + u 1) = w447904 S.w579066 (u 3) := by
      refine le_antisymm w924906 ?_
      rcases w650225 with h' | h'
      · linarith
      · exact h'
    have hh : u 2 / u 3 ≠ 0 := div_ne_zero hu2 hu3
    have w779527 : (u 0 + u 1) / u 3 = -(1 + u 2 / u 3) := by
      field_simp
      linear_combination hsum
    have hk : 1 + u 2 / u 3 ≠ 0 := by
      intro h0
      apply div_ne_zero w254759 hu3
      rw [w779527, h0, neg_zero]
    have w062830 : w447904 S.w579066 (u 2 / u 3) = 1 := by
      rw [w937143, w860190]
      exact div_self (hpos 3).ne'
    have hrk : w447904 S.w579066 (1 + u 2 / u 3) = 1 := by
      have e : 1 + u 2 / u 3 = -((u 0 + u 1) / u 3) := by rw [w779527, neg_neg]
      rw [e, w794161, w937143, w877520]
      exact div_self (hpos 3).ne'
    have w857782 : w447904 S.w579066 (w403562 D (S.δ d) (u 1 / u 3) (-(1 + u 2 / u 3)) -
        w403562 D S.δ0 (u 1 / u 3) (-(1 + u 2 / u 3))) ≤ max (w447904 S.w579066 (v407895 D (u 1 / u 3)))
          (w447904 S.w579066 (v407895 D (-(1 + u 2 / u 3)))) := by
      have := w713484 (w601583 K F D S d (u 1 / u 3) (-(1 + u 2 / u 3)))
      rwa [w775765] at this
    have w059037 := w466959 D S.w121116 h2 hU hh hk w857782 w062830 hrk
    have w417174 : w439130.w559789.w793085 D (S.δ d) u =
        -(1 + u 2 / u 3) * w403562 D (S.δ d) (u 1 / u 3) (-(1 + u 2 / u 3)) / u 1 := by
      unfold w439130.w559789.w793085
      rw [← w779527]
      field_simp
    have hXZ : w439130.w559789.w793085 D (S.δ d) u + u 2 / u 3 * w403562 D S.δ0 (u 1 / u 3) (u 2 / u 3) / u 1 =
        (-(1 + u 2 / u 3) * w403562 D (S.δ d) (u 1 / u 3) (-(1 + u 2 / u 3)) +
          u 2 / u 3 * w403562 D S.δ0 (u 1 / u 3) (u 2 / u 3)) / u 1 := by
      rw [w417174]
      ring
    set X := w439130.w559789.w793085 D (S.δ d) u
    set Z := u 2 / u 3 * w403562 D S.δ0 (u 1 / u 3) (u 2 / u 3) / u 1
    set E := max (w447904 S.w579066 (v407895 D (u 1 / u 3))) (w447904 S.w579066 (v407895 D (u 2 / u 3))) /
      w413933 (n746359 S.w579066 u)
    have w733941 : w447904 S.w579066 (X + Z) ≤ E := by
      rw [hXZ, w937143, w476229]
      exact div_le_div_of_nonneg_right w059037 w128625.le
    have hx : w447904 S.w579066 X ≤ max (w447904 S.w579066 Z) E := by
      refine (w553134 S.w579066 X Z).trans ?_
      rw [max_comm]
      exact max_le_max le_rfl w733941
    have hz : w447904 S.w579066 Z ≤ max (w447904 S.w579066 X) E := by
      refine (w553134 S.w579066 Z X).trans ?_
      rw [max_comm, add_comm]
      exact max_le_max le_rfl w733941
    have rZ : w447904 S.w579066 Z = w447904 S.w579066 (w403562 D S.δ0 (u 1 / u 3) (u 2 / u 3)) /
        w413933 (n746359 S.w579066 u) := by
      simp only [Z]
      rw [w937143, w359363, w062830, one_mul, w476229]
    have hB : w447904 S.w579066 (∏ i, u i) *
        w447904 S.w579066 (w403562 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 / w413933 (n746359 S.w579066 u) ^ 4 =
        w447904 S.w579066 (∏ i, u i) * w447904 S.w579066 Z ^ 7 *
          w413933 (n746359 S.w579066 u) ^ 3 := by
      rw [rZ]
      field_simp
    have w076856 : 0 ≤ E := div_nonneg ((w830984 _ _).trans (le_max_left _ _)) w128625.le
    have hMb : w447904 S.w579066 (∏ i, u i) * E ^ 7 * w413933 (n746359 S.w579066 u) ^ 3 ≤
        max (w413933 (v081207 S.w579066 u) * w413933 (w439130.w559789.f670928 D S.w579066 u))
          (w413933 (w439130.w559789.o153732 D S.w579066 u)) := by
      simp only [E]
      rcases le_total (w447904 S.w579066 (v407895 D (u 1 / u 3))) (w447904 S.w579066 (v407895 D (u 2 / u 3)))
        with hle | hle
      · rw [max_eq_right hle]
        refine le_max_of_le_right (le_trans (le_of_eq ?_) w237631)
        rw [w832416, hP, w827046, w476229, w860190]
        field_simp
      · rw [max_eq_left hle]
        refine le_max_of_le_left (le_trans (le_of_eq ?_)
          (mul_le_mul_of_nonneg_left w692786 w281274.le))
        rw [w922401, hP, hs, w827046, w476229, w860190, max_self, max_self, min_eq_right w712923]
        field_simp
    have cl := w960964 hP0 w128625.le (w830984 _ _) (w830984 _ _)
      hx hz hMb
    rw [hB]
    have w369194 : w447904 S.w579066 (u 0 + u 1) / w413933 (n746359 S.w579066 u) =
        w413933 (v081207 S.w579066 u) := by
      rw [hs, w937686, w860190, max_self, max_self, w476229, min_eq_right w712923, w877520]
    exact w355258 he0 w143865 hne' w281274 w369194 
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (w830984 _ _) 7))
        (pow_nonneg w128625.le 3))
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (w830984 _ _) 7))
        (pow_nonneg w128625.le 3)) cl.1 cl.2
  ·
    have w800745 : w413933 (w439130.w559789.w541482 D S.w579066 S.δ0 u) = w447904 S.w579066 (∏ i, u i) *
        w447904 S.w579066 (w403562 D S.δ0 (u 3 / u 1) (u 0 / u 1)) ^ 7 /
          w413933 (n746359 S.w579066 u) ^ 4 := by
      unfold w439130.w559789.w541482 w439130.w559789.w648164
      simp only [w595136, hc, ↓reduceIte]
      rw [map_div₀, map_pow, w796459]
      change w447904 S.w579066 _ / _ = _
      rw [w423263, w359363, w696775]
      rfl
    rw [w800745]
    have w523964 : w447904 S.w579066 (u 1) ≠ 0 := (hpos 1).ne'
    have w827046 : w447904 S.w579066 (u 0) ≠ w413933 (n746359 S.w579066 u) := fun h =>
      hc (w434098 (S.w342915 _) (w606378 S u) h)
    have hN' : w413933 (n746359 S.w579066 u) =
        max (w447904 S.w579066 (u 1)) (w447904 S.w579066 (u 3)) := by
      rw [hN, w937686, w860190]
      simp only [max_self, max_assoc]
    have w112723 : w447904 S.w579066 (u 1) ≤ w447904 S.w579066 (u 3) := by
      by_contra h
      rw [not_le] at h
      apply w827046
      rw [hN', w937686, max_eq_left h.le]
    have w712923 : w447904 S.w579066 (u 3) = w413933 (n746359 S.w579066 u) := by
      rw [hN', max_eq_right w112723]
    have w725986 : w447904 S.w579066 (u 1) < w447904 S.w579066 (u 3) := by
      refine lt_of_le_of_ne w112723 (fun h => w827046 ?_)
      rw [w937686, h, w712923]
    have w195375 : w447904 S.w579066 (u 0 + u 1) = w447904 S.w579066 (u 1) := by
      refine le_antisymm hb1 ?_
      rcases w650225 with h' | h'
      · exact h'
      · linarith
    have hb : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero w254759 hu3
    have w694113 : 1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹) = -(u 0 / u 1) := by
      field_simp
      ring
    have e2 : -(1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹)) = u 0 / u 1 := by
      rw [w694113, neg_neg]
    have w951878 : (u 1 / u 3)⁻¹ = u 3 / u 1 := inv_div _ _
    have hA : 1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹) ≠ 0 := by
      rw [w694113]
      exact neg_ne_zero.mpr (div_ne_zero hu0 hu1)
    have w877478 : w447904 S.w579066 ((u 0 + u 1) / u 3) = w447904 S.w579066 (u 1 / u 3) := by
      rw [w937143, w937143, w195375]
    have w207605 : w447904 S.w579066 (1 + -((u 0 + u 1) / u 3 * (u 1 / u 3)⁻¹)) ≤ 1 := by
      rw [w694113, w794161, w937143, w937686, div_self (hpos 1).ne']
    have w857782 : w447904 S.w579066 (w403562 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
        w403562 D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3)) ≤ max (w447904 S.w579066 (v407895 D (u 1 / u 3)))
          (w447904 S.w579066 (v407895 D ((u 0 + u 1) / u 3))) := by
      have := w713484 (w601583 K F D S d (u 1 / u 3) ((u 0 + u 1) / u 3))
      rwa [w775765] at this
    have w059037 := w020883 D S.w121116 h2 hU hb hA w857782 w877478 w207605
    rw [e2, w694113, w951878] at w059037
    have w994911 : w447904 S.w579066 (v407895 D ((u 0 + u 1) / u 3)) ≤
        max (w447904 S.w579066 (v407895 D (u 1 / u 3))) (w447904 S.w579066 (v407895 D (u 0 / u 1))) := by
      have eg : (u 0 + u 1) / u 3 = u 1 / u 3 * (1 + u 0 / u 1) := by
        field_simp
        ring
      have hg : 1 + u 0 / u 1 ≠ 0 := by
        intro h0
        apply hb
        rw [eg, h0, mul_zero]
      have w840286 : w447904 S.w579066 (1 + u 0 / u 1) = w447904 S.w579066 (u 0 / u 1) := by
        have e : 1 + u 0 / u 1 = (u 0 + u 1) / u 1 := by rw [add_div, div_self hu1, add_comm]
        rw [e, w937143, w937143, w195375, w937686]
      rw [eg]
      exact (w920650 D _ hU hg).trans
        (max_le_max le_rfl (le_of_eq (w241956 D _ w840286)))
    have w417174 : w439130.w559789.w793085 D (S.δ d) u =
        (u 0 + u 1) / u 3 * w403562 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) / u 1 := by
      unfold w439130.w559789.w793085
      field_simp
    have hXZ : w439130.w559789.w793085 D (S.δ d) u + u 0 / u 3 * w403562 D S.δ0 (u 3 / u 1) (u 0 / u 1) / u 1 =
        ((u 0 + u 1) / u 3 * w403562 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3) -
          u 1 / u 3 * -(u 0 / u 1) * w403562 D S.δ0 (u 3 / u 1) (u 0 / u 1)) / u 1 := by
      rw [w417174]
      field_simp
      ring
    set X := w439130.w559789.w793085 D (S.δ d) u
    set Z := u 0 / u 3 * w403562 D S.δ0 (u 3 / u 1) (u 0 / u 1) / u 1
    set E := max (w447904 S.w579066 (v407895 D (u 1 / u 3))) (w447904 S.w579066 (v407895 D (u 0 / u 1))) /
      w413933 (n746359 S.w579066 u)
    have w733941 : w447904 S.w579066 (X + Z) ≤ E := by
      rw [hXZ, w937143]
      refine (div_le_div_of_nonneg_right (w059037.trans (mul_le_mul_of_nonneg_left
        (max_le (le_max_left _ _) w994911) (w830984 _ _))) (hpos 1).le).trans (le_of_eq ?_)
      simp only [E]
      rw [w937143, w712923]
      exact w570140 _ _ _ w523964
    have hx : w447904 S.w579066 X ≤ max (w447904 S.w579066 Z) E := by
      refine (w553134 S.w579066 X Z).trans ?_
      rw [max_comm]
      exact max_le_max le_rfl w733941
    have hz : w447904 S.w579066 Z ≤ max (w447904 S.w579066 X) E := by
      refine (w553134 S.w579066 Z X).trans ?_
      rw [max_comm, add_comm]
      exact max_le_max le_rfl w733941
    have rZ : w447904 S.w579066 Z = w447904 S.w579066 (w403562 D S.δ0 (u 3 / u 1) (u 0 / u 1)) /
        w413933 (n746359 S.w579066 u) := by
      simp only [Z]
      rw [w937143, w359363, w937143, w937686, w712923]
      field_simp
    have hB : w447904 S.w579066 (∏ i, u i) *
        w447904 S.w579066 (w403562 D S.δ0 (u 3 / u 1) (u 0 / u 1)) ^ 7 / w413933 (n746359 S.w579066 u) ^ 4 =
        w447904 S.w579066 (∏ i, u i) * w447904 S.w579066 Z ^ 7 *
          w413933 (n746359 S.w579066 u) ^ 3 := by
      rw [rZ]
      field_simp
    have w076856 : 0 ≤ E := div_nonneg ((w830984 _ _).trans (le_max_left _ _)) w128625.le
    have hsa : w413933 (v081207 S.w579066 u) =
        w447904 S.w579066 (u 1) / w413933 (n746359 S.w579066 u) := by
      rw [hs, w937686, w860190, max_self, max_self, min_eq_left w112723]
    have hMb : w447904 S.w579066 (∏ i, u i) * E ^ 7 * w413933 (n746359 S.w579066 u) ^ 3 ≤
        max (w413933 (v081207 S.w579066 u) * w413933 (w439130.w559789.f670928 D S.w579066 u))
          (w413933 (w439130.w559789.o153732 D S.w579066 u)) := by
      simp only [E]
      rcases le_total (w447904 S.w579066 (v407895 D (u 1 / u 3))) (w447904 S.w579066 (v407895 D (u 0 / u 1)))
        with hle | hle
      · rw [max_eq_right hle]
        refine le_max_of_le_right (le_trans (le_of_eq ?_) w298922)
        rw [w015815, hP, w937686, w860190, ← w712923]
        field_simp
      · rw [max_eq_left hle]
        refine le_max_of_le_left (le_trans (le_of_eq ?_)
          (mul_le_mul_of_nonneg_left w692786 w281274.le))
        rw [w922401, hP, hsa, w937686, w860190, ← w712923]
        field_simp
    have cl := w960964 hP0 w128625.le (w830984 _ _) (w830984 _ _)
      hx hz hMb
    rw [hB]
    have w369194 : w447904 S.w579066 (u 0 + u 1) / w413933 (n746359 S.w579066 u) =
        w413933 (v081207 S.w579066 u) := by
      rw [hsa, w195375]
    exact w355258 he0 w143865 hne' w281274 w369194
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (w830984 _ _) 7))
        (pow_nonneg w128625.le 3))
      (mul_nonneg (mul_nonneg hP0 (pow_nonneg (w830984 _ _) 7))
        (pow_nonneg w128625.le 3)) cl.1 cl.2

namespace w599711

theorem w877134 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem w627610 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : f670928 D w (u ∘ σ) = f670928 D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [w877134]; rfl
  unfold f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem w499819 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (σ : Perm (Fin 4)) : w439130.w559789.w897359 D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  w727026 := by
    obtain ⟨i, j, h⟩ := hu.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w411733 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (g h : F) : w403562 D δ g h = - w403562 D δ h g := by
  unfold w403562 symbol
  rw [mul_comm h g]
  ring

theorem w504856 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (g : F) : w403562 D δ g g = 0 := by
  unfold w403562 symbol
  simp

theorem w746095 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : v090508 2 w δ) : δ 0 = 0 := by
  have h := hδ.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero] at h
  have h' : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  linear_combination -h'

theorem w463605 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : v090508 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hδ.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [mul_one]; ring
  rw [e, Valuation.map_neg, Valuation.map_one, mul_one, mul_one, Nat.cast_ofNat] at h
  exact h

theorem w106562 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : v090508 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hδ.add 1 (-1)
  have e : δ (1 + -1) - δ 1 - δ (-1) = -(δ 1 + δ (-1)) := by
    rw [add_neg_cancel, w746095 w δ hδ]; ring
  rw [e, Valuation.map_neg, Valuation.map_neg, Valuation.map_one, max_self, mul_one,
    Nat.cast_ofNat] at h
  have e2 : δ (-1) = (δ 1 + δ (-1)) - δ 1 := by ring
  rw [e2]
  exact (Valuation.map_sub w _ _).trans (max_le h (w463605 w δ hδ))

theorem w335349 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hδ : v090508 2 w δ) (y : F) : w (δ (-y) + δ y) ≤ w 2 * w y := by
  have h := hδ.mul (-1) y
  have e : δ (-1 * y) - -1 * δ y - y * δ (-1) = δ (-y) + δ y - y * δ (-1) := by
    rw [neg_one_mul]; ring
  rw [e, Valuation.map_neg, Valuation.map_one, one_mul, Nat.cast_ofNat] at h
  have h2 : w (y * δ (-1)) ≤ w 2 * w y := by
    rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul_left (w106562 w δ hδ) _
  have e2 : δ (-y) + δ y = (δ (-y) + δ y - y * δ (-1)) + y * δ (-1) := by ring
  rw [e2]
  exact (Valuation.map_add w _ _).trans (max_le h h2)

theorem w752970 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) (g y : F)
    (hg : g ≠ 0) (hy : y ≠ 0) :
    w (w403562 D δ g (-y) - w403562 D δ g y) ≤ w (v407895 D g) ∧ w (w403562 D δ g 1) ≤ w (v407895 D g) := by
  have w503105 : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  have hwy : (0 : Γ) < w y := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy)
  constructor
  · have key : 2 * y * (w403562 D δ g (-y) - w403562 D δ g y) = (δ (-y) + δ y) * v407895 D g := by
      unfold w403562 symbol v407895
      rw [map_neg]
      field_simp
      ring
    have hk := congrArg w key
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul] at hk
    have hle : w 2 * w y * w (w403562 D δ g (-y) - w403562 D δ g y) ≤ w 2 * w y * w (v407895 D g) := by
      rw [hk]
      exact mul_le_mul_left (w335349 w δ hδ y) _
    exact (mul_le_mul_iff_right₀ (mul_pos w503105 hwy)).1 hle
  · have key : 2 * w403562 D δ g 1 = -(δ 1) * v407895 D g := by
      unfold w403562 symbol v407895
      rw [Derivation.map_one_eq_zero]
      field_simp
      ring
    have hk := congrArg w key
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_neg] at hk
    have hle : w 2 * w (w403562 D δ g 1) ≤ w 2 * w (v407895 D g) := by
      rw [hk]
      exact mul_le_mul_left (w463605 w δ hδ) _
    exact (mul_le_mul_iff_right₀ w503105).1 hle

theorem w289383 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (h1 : 1 + h ≠ 0) :
    w ((1 + h) * w403562 D δ g (1 + h) - h * w403562 D δ g h) ≤ max 1 (w h) * w (v407895 D g) := by
  have hD : D (1 + h) = D h := by simp
  have w759487 : (1 + h) * w403562 D δ g (1 + h) - h * w403562 D δ g h =
      -((δ (1 + h) - δ h) * v407895 D g) / 2 := by
    unfold w403562 symbol v407895
    rw [hD]
    field_simp
    ring
  have w503105 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have w110546 : w (δ 1) ≤ w (2 : F) := by
    have hm := hδ.mul 1 1
    have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [mul_one, one_mul]; ring
    rw [e, Valuation.map_neg] at hm
    simpa using hm
  have hda : w (δ (1 + h) - δ 1 - δ h) ≤ w (2 : F) * max 1 (w h) := by
    have ha := hδ.add 1 h
    simpa using ha
  have hdiff : w (δ (1 + h) - δ h) ≤ w (2 : F) * max 1 (w h) := by
    have e : δ (1 + h) - δ h = δ 1 + (δ (1 + h) - δ 1 - δ h) := by ring
    rw [e]
    refine le_trans (Valuation.map_add w _ _) (max_le ?_ hda)
    exact le_trans w110546 (le_mul_of_one_le_right' (le_max_left _ _))
  rw [w759487, Valuation.map_div, Valuation.map_neg, Valuation.map_mul]
  rw [div_le_iff₀ (zero_lt_iff.mpr w503105)]
  calc w (δ (1 + h) - δ h) * w (v407895 D g) ≤ w (2 : F) * max 1 (w h) * w (v407895 D g) :=
        by gcongr
    _ = max 1 (w h) * w (v407895 D g) * w 2 := by rw [mul_assoc, mul_comm]

theorem w365896 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) (g x y : F)
    (hg : g ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (w403562 D δ g (x * y) - w403562 D δ g x - w403562 D δ g y) ≤ w (v407895 D g) := by
  have hE := hδ.mul x y
  have hcast : ((2 : ℕ) : F) = 2 := by norm_num
  rw [hcast] at hE
  have key : w403562 D δ g (x * y) - w403562 D δ g x - w403562 D δ g y =
      -((δ (x * y) - x * δ y - y * δ x) / (x * y)) * v407895 D g / 2 := by
    unfold w403562 symbol v407895
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [key, map_div₀, map_mul, Valuation.map_neg, map_div₀, map_mul]
  have w258490 : w 2 ≠ 0 := by simpa using h2
  have hxw : w x ≠ 0 := by simpa using hx
  have hyw : w y ≠ 0 := by simpa using hy
  have hb : w 2 * (w x * w y) ≠ 0 := mul_ne_zero w258490 (mul_ne_zero hxw hyw)
  have hle : w (δ (x * y) - x * δ y - y * δ x) / (w 2 * (w x * w y)) ≤ 1 :=
    (div_le_one₀ (zero_lt_iff.mpr hb)).mpr hE
  calc w (δ (x * y) - x * δ y - y * δ x) / (w x * w y) * w (v407895 D g) / w 2
      = w (δ (x * y) - x * δ y - y * δ x) / (w 2 * (w x * w y)) * w (v407895 D g) := by
        field_simp
    _ ≤ 1 * w (v407895 D g) := by gcongr
    _ = w (v407895 D g) := one_mul _

theorem w969026 {F : Type} [Field F] (w : Valuation F Γ) (A B : F) (e : Γ)
    (h : w (A - B) ≤ e) : max (w A) e = max (w B) e := by
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    calc w A = w ((A - B) + B) := by rw [sub_add_cancel]
      _ ≤ max (w (A - B)) (w B) := w.map_add _ _
      _ ≤ max (w B) e := max_le (h.trans (le_max_right _ _)) (le_max_left _ _)
  · refine max_le ?_ (le_max_right _ _)
    calc w B = w (A - (A - B)) := by rw [sub_sub_cancel]
      _ ≤ max (w A) (w (A - B)) := w.map_sub _ _
      _ ≤ max (w A) e := max_le (le_max_left _ _) (h.trans (le_max_right _ _))

theorem w060130 (P x y e E : Γ) (hxy : max x e = max y e) (hP : P * e ^ 7 ≤ E) :
    max E (P * x ^ 7) = max E (P * y ^ 7) := by
  have hm : Monotone fun z : Γ => P * z ^ 7 :=
    fun a b hab => by
      dsimp only; rw [mul_comm P, mul_comm P]; exact mul_le_mul_left (pow_le_pow_left' hab 7) P
  have key : ∀ z : Γ, max E (P * z ^ 7) = max E (P * max z e ^ 7) := by
    intro z
    rw [show P * max z e ^ 7 = max (P * z ^ 7) (P * e ^ 7) from hm.map_max,
      max_comm (P * z ^ 7), ← max_assoc, max_eq_left hP]
  rw [key x, key y, hxy]

theorem w211178 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) (g t : F)
    (hg : g ≠ 0) (w846707 : t ≠ 0) (ht : w t < 1) (h1t : 1 - t ≠ 0) :
    w ((1 - t) * w403562 D δ g ((-1) * (g * (1 - t))) + t * w403562 D δ g (g * t)) ≤ w (v407895 D g) := by
  have hwt : w t ≤ 1 := ht.le
  have w791666 : w (1 - t) ≤ 1 := by
    calc w (1 - t) ≤ max (w 1) (w t) := w.map_sub _ _
      _ ≤ 1 := by rw [w.map_one]; exact max_le le_rfl hwt
  obtain ⟨hA1, hA2⟩ := w752970 D w δ hδ h2 g 1 hg one_ne_zero
  have a3 : w (w403562 D δ g (-1)) ≤ w (v407895 D g) := by
    have := w.map_add_le hA1 hA2
    rwa [sub_add_cancel] at this
  have a1 := w365896 D w δ hδ h2 g (-1) (g * (1 - t)) hg (neg_ne_zero.mpr one_ne_zero)
    (mul_ne_zero hg h1t)
  have a2 := w365896 D w δ hδ h2 g g (1 - t) hg hg h1t
  have w560602 := w289383 D w δ hδ h2 g (-t) hg (neg_ne_zero.mpr w846707)
    (by rwa [← sub_eq_add_neg])
  rw [← sub_eq_add_neg, Valuation.map_neg, max_eq_left hwt, one_mul] at w560602
  have w531508 := (w752970 D w δ hδ h2 g t hg w846707).1
  have w142267 := w365896 D w δ hδ h2 g g t hg hg w846707
  have hE : (1 - t) * w403562 D δ g ((-1) * (g * (1 - t))) + t * w403562 D δ g (g * t) =
      (1 - t) * ((w403562 D δ g ((-1) * (g * (1 - t))) - w403562 D δ g (-1) - w403562 D δ g (g * (1 - t)))
        + (w403562 D δ g (g * (1 - t)) - w403562 D δ g g - w403562 D δ g (1 - t)) + w403562 D δ g (-1))
      + ((1 - t) * w403562 D δ g (1 - t) - -t * w403562 D δ g (-t))
      - t * (w403562 D δ g (-t) - w403562 D δ g t) + t * (w403562 D δ g (g * t) - w403562 D δ g g - w403562 D δ g t) := by
    rw [w504856]; ring
  rw [hE]
  refine w.map_add_le (w.map_sub_le (w.map_add_le ?_ w560602) ?_) ?_
  · rw [w.map_mul]
    exact (mul_le_of_le_one_left' w791666).trans (w.map_add_le (w.map_add_le a1 a2) a3)
  · rw [w.map_mul]; exact (mul_le_of_le_one_left' hwt).trans w531508
  · rw [w.map_mul]; exact (mul_le_of_le_one_left' hwt).trans w142267

theorem w886578 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (w573381 : w439130.w559789.w897359 D v) (hN : w623087 D w v) (h3 : w (v 3) = n746359 w v) :
    max (f670928 D w v) (w648164 D w δ (v ∘ Equiv.swap 0 2)) = max (f670928 D w v) (w541482 D w δ v) := by
  have w713276 := w573381.ne
  have w961853 := w713276 0
  have hv1 := w713276 1
  have w291978 := w713276 2
  have w677075 := w713276 3
  have w687945 : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (w713276 3)
  have w444877 : 0 < w (v 3) := zero_lt_iff.mpr w687945
  have hle : ∀ i, w (v i) ≤ w (v 3) := fun i => by
    rw [h3]; exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have w055743 : v 0 + v 1 ≠ 0 := w573381.off 0 1 (by decide)
  have hg : v 1 / v 3 ≠ 0 := div_ne_zero (w713276 1) (w713276 3)
  have w846707 : (v 0 + v 1) / v 1 ≠ 0 := div_ne_zero w055743 (w713276 1)
  have hwt : w ((v 0 + v 1) / v 1) < 1 := by
    rw [Valuation.map_div]
    exact (div_lt_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (w713276 1)))).mpr hN.2.1
  have h1t : w (1 - (v 0 + v 1) / v 1) = 1 := w.map_one_sub_of_lt hwt
  have w064228 : 1 - (v 0 + v 1) / v 1 ≠ 0 := by
    intro h; rw [h, map_zero] at h1t; exact zero_ne_one h1t
  have hy : v 0 / v 3 = (-1) * (v 1 / v 3 * (1 - (v 0 + v 1) / v 1)) := by
    field_simp; ring
  have hh : (v 0 + v 1) / v 3 = v 1 / v 3 * ((v 0 + v 1) / v 1) := by
    field_simp
  have w032394 := w211178 D w δ hδ h2 (v 1 / v 3) ((v 0 + v 1) / v 1) hg w846707 hwt w064228
  rw [← hy, ← hh] at w032394
  have hmax := w969026 w ((1 - (v 0 + v 1) / v 1) * w403562 D δ (v 1 / v 3) (v 0 / v 3))
    (-((v 0 + v 1) / v 1 * w403562 D δ (v 1 / v 3) ((v 0 + v 1) / v 3))) (w (v407895 D (v 1 / v 3)))
    (by rwa [sub_neg_eq_add])
  rw [w.map_mul, h1t, one_mul, Valuation.map_neg] at hmax
  have e1 : (v ∘ Equiv.swap 0 2) 1 = v 1 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : (v ∘ Equiv.swap 0 2) 2 = v 0 := by simp
  have w694113 : (v ∘ Equiv.swap 0 2) 3 = v 3 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have w728137 : ∏ i, (v ∘ Equiv.swap 0 2) i = ∏ i, v i := Equiv.prod_comp (Equiv.swap 0 2) v
  have hjk : w648164 D w δ (v ∘ Equiv.swap 0 2) =
      w ((∏ i, v i) / v 3 ^ 4) * w (w403562 D δ (v 1 / v 3) (v 0 / v 3)) ^ 7 := by
    unfold w648164
    rw [w728137, w877134, ← h3, e1, e2, w694113, w.map_mul, w.map_div, w.map_pow, w.map_pow,
      mul_div_right_comm]
  have hjs : w541482 D w δ v = w ((∏ i, v i) / v 3 ^ 4) *
      w ((v 0 + v 1) / v 1 * w403562 D δ (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 7 := by
    unfold w541482 w793085
    rw [ite_cond_eq_true _ _ (eq_true hN), ← h3, ← w.map_pow (v 3), ← w.map_mul, ← w.map_pow,
      ← w.map_mul]
    congr 1
    field_simp
  have hP : w ((∏ i, v i) / v 3 ^ 4) * w (v407895 D (v 1 / v 3)) ^ 7 ≤ f670928 D w v := by
    have w759487 : (∏ i, v i) / v 3 ^ 4 * v407895 D (v 1 / v 3) ^ 7 =
        (v 0 / v 3) * (v 2 / v 3) * (v 1 * v 3 * v407895 D (v 1 / v 3) ^ 7 / v 3 ^ 2) := by
      rw [Fin.prod_univ_four]; field_simp
    have h0 : w (v 0 / v 3) ≤ 1 := by rw [w.map_div]; exact (div_le_one₀ w444877).mpr (hle 0)
    have h2' : w (v 2 / v 3) ≤ 1 := by rw [w.map_div]; exact (div_le_one₀ w444877).mpr (hle 2)
    calc w ((∏ i, v i) / v 3 ^ 4) * w (v407895 D (v 1 / v 3)) ^ 7
        = w (v 0 / v 3) * w (v 2 / v 3) * pp D w v 1 3 := by
          unfold pp
          rw [← h3, ← w.map_pow, ← w.map_mul, w759487, w.map_mul, w.map_mul,
            w.map_div (v 1 * v 3 * v407895 D (v 1 / v 3) ^ 7), w.map_pow]
      _ ≤ pp D w v 1 3 := mul_le_of_le_one_left' (mul_le_one' h0 h2')
      _ ≤ f670928 D w v := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
          (Finset.mem_univ (1, 3))
  rw [hjk, hjs]
  exact w060130 _ _ _ _ _ hmax hP

theorem w590227 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (h1 : 1 + h ≠ 0) (hlt : w h < 1) :
    w (w403562 D δ g (-(1 + h))) ≤ max (w h * w (w403562 D δ g h)) (w (v407895 D g)) := by
  obtain ⟨hA, -⟩ := w752970 D w δ hδ h2 g (1 + h) hg h1
  have hB := w289383 D w δ hδ h2 g h hg hh h1
  rw [max_eq_left hlt.le, one_mul] at hB
  have hy : w (1 + h) = 1 := w.map_one_add_of_lt hlt
  have w403120 : w (w403562 D δ g (1 + h)) ≤ max (w h * w (w403562 D δ g h)) (w (v407895 D g)) := by
    have e : (1 + h) * w403562 D δ g (1 + h) =
        ((1 + h) * w403562 D δ g (1 + h) - h * w403562 D δ g h) + h * w403562 D δ g h := by ring
    have hm := w.map_add ((1 + h) * w403562 D δ g (1 + h) - h * w403562 D δ g h) (h * w403562 D δ g h)
    rw [← e, w.map_mul, hy, one_mul, w.map_mul h] at hm
    exact hm.trans (max_le (hB.trans (le_max_right _ _)) (le_max_left _ _))
  have e2 : w403562 D δ g (-(1 + h)) =
      (w403562 D δ g (-(1 + h)) - w403562 D δ g (1 + h)) + w403562 D δ g (1 + h) := by ring
  rw [e2]
  exact (w.map_add _ _).trans (max_le (hA.trans (le_max_right _ _)) w403120)

theorem w571201 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (w573381 : w439130.w559789.w897359 D v) (hN : w623087 D w v) (h3 : w (v 3) = n746359 w v) :
    w648164 D w δ v ≤ max (f670928 D w v) (w541482 D w δ v) := by
  have w713276 := w573381.ne
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using w573381.eq
  have hle : ∀ i, w (v i) ≤ n746359 w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hn : n746359 w v ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 (w713276 3)
  have hpos : ∀ k : ℕ, 0 < n746359 w v ^ k := fun k => zero_lt_iff.2 (pow_ne_zero k hn)
  have w055743 : v 0 + v 1 ≠ 0 := w573381.off 0 1 (by decide)
  set h := (v 0 + v 1) / v 3 with w799057
  set g := v 1 / v 3 with w515170
  have hh : h ≠ 0 := div_ne_zero w055743 (w713276 3)
  have hg : g ≠ 0 := div_ne_zero (w713276 1) (w713276 3)
  have heq : v 2 / v 3 = -(1 + h) := by
    rw [w799057]; field_simp [w713276 3]; linear_combination hsum
  have h1 : 1 + h ≠ 0 := by
    intro h0; apply div_ne_zero (w713276 2) (w713276 3); rw [heq, h0, neg_zero]
  have hlt : w h < 1 := by
    rw [w799057, w.map_div, div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (w713276 3)))]
    exact hN.2.2
  have w513829 := w590227 D w δ hδ h2 g h hg hh h1 hlt
  set P := ∏ i, v i with w599538
  unfold w648164
  rw [← w515170, heq, div_le_iff₀ (hpos 4)]
  rcases le_max_iff.1 w513829 with w112085 | w531709
  ·
    have w626790 : w793085 D δ v = h * w403562 D δ g h / v 1 := by
      unfold w793085; rw [← w515170, w799057]; ring
    have hjs : w541482 D w δ v = w (P * (h * w403562 D δ g h / v 1) ^ 7) * n746359 w v ^ 3 := by
      unfold w541482; rw [if_pos hN, w626790]
    have e1 : P * (h * w403562 D δ g h) ^ 7 = P * (h * w403562 D δ g h / v 1) ^ 7 * v 1 ^ 7 := by
      field_simp [w713276 1]
    calc w (P * w403562 D δ g (-(1 + h)) ^ 7) = w P * w (w403562 D δ g (-(1 + h))) ^ 7 := by
          rw [w.map_mul, w.map_pow]
      _ ≤ w P * (w h * w (w403562 D δ g h)) ^ 7 :=
          mul_le_mul_right (pow_le_pow_left₀ zero_le w112085 7) _
      _ = w (P * (h * w403562 D δ g h / v 1) ^ 7) * w (v 1) ^ 7 := by
          rw [← w.map_mul h, ← w.map_pow, ← w.map_mul, e1, w.map_mul, w.map_pow]
      _ ≤ w (P * (h * w403562 D δ g h / v 1) ^ 7) * n746359 w v ^ 7 :=
          mul_le_mul_right (pow_le_pow_left₀ zero_le (hle 1) 7) _
      _ = w541482 D w δ v * n746359 w v ^ 4 := by rw [hjs, mul_assoc, ← pow_add]
      _ ≤ max (f670928 D w v) (w541482 D w δ v) * n746359 w v ^ 4 := mul_le_mul_left (le_max_right _ _) _
  ·
    have hpp : pp D w v 1 3 ≤ f670928 D w v :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (1, 3))
    have w033666 : pp D w v 1 3 * n746359 w v ^ 4 = w (v 1) * w (v 3) * w (v407895 D g) ^ 7 * n746359 w v ^ 2 := by
      unfold pp
      rw [← w515170, w.map_mul, w.map_mul, w.map_pow, div_mul_eq_mul_div, mul_div_assoc]
      have : n746359 w v ^ 4 / n746359 w v ^ 2 = n746359 w v ^ 2 := by
        rw [div_eq_iff (pow_ne_zero 2 hn), ← pow_add]
      rw [this]
    calc w (P * w403562 D δ g (-(1 + h)) ^ 7) = w P * w (w403562 D δ g (-(1 + h))) ^ 7 := by
          rw [w.map_mul, w.map_pow]
      _ ≤ w P * w (v407895 D g) ^ 7 := mul_le_mul_right (pow_le_pow_left₀ zero_le w531709 7) _
      _ = w (v 1) * w (v 3) * w (v407895 D g) ^ 7 * (w (v 0) * w (v 2)) := by
          rw [w599538, Fin.prod_univ_four, w.map_mul, w.map_mul, w.map_mul]; ac_rfl
      _ ≤ w (v 1) * w (v 3) * w (v407895 D g) ^ 7 * (n746359 w v * n746359 w v) :=
          mul_le_mul_right (mul_le_mul' (hle 0) (hle 2)) _
      _ = pp D w v 1 3 * n746359 w v ^ 4 := by rw [w033666, sq]
      _ ≤ max (f670928 D w v) (w541482 D w δ v) * n746359 w v ^ 4 :=
          mul_le_mul_left (hpp.trans (le_max_left _ _)) _

theorem w797432 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (h1 : w (x - y) ≤ M) (h2 : w y ≤ M) : w x ≤ M := by
  have := w.map_add_le h1 h2
  simpa using this

theorem w081208 {F : Type} [Field F] (w : Valuation F Γ) {a b c : F} {M : Γ}
    (ha : w a ≤ M) (hb : w b ≤ M) (hc : w c ≤ M) : w (a + b + c) ≤ M :=
  w.map_add_le (w.map_add_le ha hb) hc

theorem w832265 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0)
    (h : w x ≤ w y) : w (x / y) ≤ 1 := by
  have hy' : w y ≠ 0 := (Valuation.ne_zero_iff w).mpr hy
  rw [map_div₀, div_eq_mul_inv]
  calc w x * (w y)⁻¹ ≤ w y * (w y)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hy'

theorem w066105 {F : Type} [Field F] (w : Valuation F Γ) (x c : F) (hc : w c ≤ 1) :
    w (x * c) ≤ w x := by
  rw [map_mul]
  exact mul_le_of_le_one_right' hc

theorem w849956 {F : Type} [Field F] (w : Valuation F Γ) (P x y : F)
    (h : w x ≤ w y) : w (P * x ^ 7) ≤ w (P * y ^ 7) := by
  rw [map_mul, map_mul, map_pow, map_pow]
  gcongr

theorem w403094 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (h1 : 1 + h ≠ 0) (hlt : w h < 1) :
    w (w403562 D δ g (-(1 + h))) ≤ max (w (h * w403562 D δ g h)) (w (v407895 D g)) := by
  have hA := (w752970 D w δ hδ h2 g (1 + h) hg h1).1
  have hB := w289383 D w δ hδ h2 g h hg hh h1
  rw [max_eq_left hlt.le, one_mul] at hB
  have hu : w (1 + h) = 1 := Valuation.map_one_add_of_lt w hlt
  have e1 : w (w403562 D δ g (1 + h)) ≤ max (w (h * w403562 D δ g h)) (w (v407895 D g)) := by
    have := w797432 w (x := (1 + h) * w403562 D δ g (1 + h)) (y := h * w403562 D δ g h)
      (hB.trans (le_max_right _ _)) (le_max_left _ _)
    rwa [map_mul, hu, one_mul] at this
  exact w797432 w (hA.trans (le_max_right _ _)) e1

theorem w118926 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (ht : w (h / g) < 1) :
    w (w403562 D δ h (-(g * (1 - h / g)))) ≤ max (w (w403562 D δ g h)) (w (v407895 D h)) := by
  set M := max (w (w403562 D δ g h)) (w (v407895 D h)) with w357003
  set t := h / g with w709570
  have hM : w (v407895 D h) ≤ M := le_max_right _ _
  have w513829 : w (w403562 D δ h g) ≤ M := by
    rw [w411733, Valuation.map_neg]
    exact le_max_left _ _
  have w846707 : t ≠ 0 := div_ne_zero hh hg
  have hnt : w (-t) < 1 := by rwa [Valuation.map_neg]
  have hu : w (1 + -t) = 1 := Valuation.map_one_add_of_lt w hnt
  have h1t : 1 + -t ≠ 0 := by
    intro e
    rw [e, map_zero] at hu
    exact zero_ne_one hu
  have w113279 : 1 - t ≠ 0 := by rwa [sub_eq_add_neg]
  have w129710 : w (w403562 D δ h g⁻¹) ≤ M := by
    have c := w365896 D w δ hδ h2 h g g⁻¹ hh hg (inv_ne_zero hg)
    rw [mul_inv_cancel₀ hg] at c
    have a1 := (w752970 D w δ hδ h2 h 1 hh one_ne_zero).2
    have e : w403562 D δ h g⁻¹ =
        w403562 D δ h 1 - w403562 D δ h g - (w403562 D δ h 1 - w403562 D δ h g - w403562 D δ h g⁻¹) := by ring
    rw [e]
    exact w.map_sub_le (w.map_sub_le (a1.trans hM) w513829) (c.trans hM)
  have eT : w (w403562 D δ h t) ≤ M := by
    have c := w365896 D w δ hδ h2 h h g⁻¹ hh hh (inv_ne_zero hg)
    rw [w504856, sub_zero, ← div_eq_mul_inv] at c
    exact w797432 w (c.trans hM) w129710
  have w454678 : w (w403562 D δ h (-t)) ≤ M :=
    w797432 w (((w752970 D w δ hδ h2 h t hh w846707).1).trans hM) eT
  have w870814 : w (w403562 D δ h (1 + -t)) ≤ M := by
    have b := w289383 D w δ hδ h2 h (-t) hh (neg_ne_zero.mpr w846707) h1t
    rw [max_eq_left hnt.le, one_mul] at b
    have hy : w (-t * w403562 D δ h (-t)) ≤ M := by
      rw [map_mul]
      exact (mul_le_of_le_one_left' hnt.le).trans w454678
    have := w797432 w (b.trans hM) hy
    rwa [map_mul, hu, one_mul] at this
  have w659517 : w (w403562 D δ h (g * (1 - t))) ≤ M := by
    have c := w365896 D w δ hδ h2 h g (1 - t) hh hg w113279
    have e : w403562 D δ h (g * (1 - t)) = (w403562 D δ h (g * (1 - t)) - w403562 D δ h g - w403562 D δ h (1 - t)) +
        w403562 D δ h g + w403562 D δ h (1 - t) := by ring
    rw [e]
    refine w081208 w (c.trans hM) w513829 ?_
    rwa [sub_eq_add_neg]
  exact w797432 w
    (((w752970 D w δ hδ h2 h (g * (1 - t)) hh (mul_ne_zero hg w113279)).1).trans hM) w659517

theorem w129354 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (w573381 : w439130.w559789.w897359 D v) (hN : w623087 D w v) (h3 : w (v 3) = n746359 w v) :
    w648164 D w δ (v ∘ Equiv.swap 0 1) ≤ max (f670928 D w v) (w541482 D w δ v) := by
  have w687945 : v 3 ≠ 0 := w573381.ne 3
  have w754179 : v 1 ≠ 0 := w573381.ne 1
  have w783849 : v 0 ≠ 0 := w573381.ne 0
  have w739633 : v 2 ≠ 0 := w573381.ne 2
  have w055743 : v 0 + v 1 ≠ 0 := w573381.off 0 1 (by decide)
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using w573381.eq
  have hN' := hN
  unfold w623087 at hN'
  obtain ⟨-, hb1, w924906⟩ := hN'
  have hle : ∀ i, w (v i) ≤ w (v 3) := fun i => by
    rw [h3]
    exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have q0 : w (v 0 / v 3) ≤ 1 := w832265 w w687945 (hle 0)
  have w087246 : w (v 1 / v 3) ≤ 1 := w832265 w w687945 (hle 1)
  have w105579 : w (v 2 / v 3) ≤ 1 := w832265 w w687945 (hle 2)
  have hep : ∀ i j, pp D w v i j ≤ f670928 D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have hpp : ∀ i j, pp D w v i j = w (v i * v j * v407895 D (v i / v j) ^ 7 / v 3 ^ 2) := by
    intro i j
    unfold pp
    rw [← h3, ← map_pow, ← map_div₀]
  set P : F := v 0 * v 1 * v 2 * v 3 / v 3 ^ 4 with hP
  set h : F := (v 0 + v 1) / v 3 with w730680
  set g : F := v 1 / v 3 with w799495
  have w767044 : h ≠ 0 := div_ne_zero w055743 w687945
  have hg0 : g ≠ 0 := div_ne_zero w754179 w687945
  have w950397 : w h < 1 := by
    rw [w730680, map_div₀]
    have w677075 : (0 : Γ) < w (v 3) := by
      rw [zero_lt_iff]
      exact (Valuation.ne_zero_iff w).mpr w687945
    exact (div_lt_one₀ w677075).mpr w924906
  have w326185 : w (h / g) < 1 := by
    have e : h / g = (v 0 + v 1) / v 1 := by
      rw [w730680, w799495]
      field_simp
    rw [e, map_div₀]
    have hv1 : (0 : Γ) < w (v 1) := by
      rw [zero_lt_iff]
      exact (Valuation.ne_zero_iff w).mpr w754179
    exact (div_lt_one₀ hv1).mpr hb1
  have hk : v 2 / v 3 = -(1 + h) := by
    have e : v 2 = -(v 3 + (v 0 + v 1)) := by linear_combination hsum
    rw [e, w730680, neg_div, add_div, div_self w687945]
  have hg' : v 0 / v 3 = -(g * (1 - h / g)) := by
    rw [w730680, w799495]
    field_simp
    ring
  have w234943 : 1 + h ≠ 0 := by
    rw [← neg_ne_zero, ← hk]
    exact div_ne_zero w739633 w687945
  have hX : w (w403562 D δ (v 0 / v 3) (v 2 / v 3)) ≤
      max (w (h * w403562 D δ g h)) (max (w (D h)) (w (v407895 D (v 0 / v 3)))) := by
    have s1 := w403094 D w δ hδ h2 (v 0 / v 3) h (div_ne_zero w783849 w687945) w767044 w234943 w950397
    rw [← hk] at s1
    have s2 := w118926 D w δ hδ h2 g h hg0 w767044 w326185
    rw [← hg'] at s2
    have w624511 : w (h * w403562 D δ (v 0 / v 3) h) ≤ max (w (h * w403562 D δ g h)) (w (D h)) := by
      have w121947 : D h = h * v407895 D h := by
        unfold v407895
        field_simp
      rw [map_mul, w411733, Valuation.map_neg, w121947, map_mul, map_mul]
      rcases le_max_iff.mp s2 with c | c
      · exact le_max_of_le_left (by gcongr)
      · exact le_max_of_le_right (by gcongr)
    refine s1.trans (max_le ?_ (le_max_of_le_right (le_max_right _ _)))
    exact w624511.trans (max_le (le_max_left _ _) (le_max_of_le_right (le_max_left _ _)))
  have w706330 : w (D h) ≤
      max (w (v 0 / v 3 * v407895 D (v 0 / v 3))) (w (v 1 / v 3 * v407895 D (v 1 / v 3))) := by
    have e : D h = v 0 / v 3 * v407895 D (v 0 / v 3) + v 1 / v 3 * v407895 D (v 1 / v 3) := by
      unfold v407895
      rw [w730680, add_div, map_add]
      field_simp
    rw [e]
    exact w.map_add _ _
  have hjk : w648164 D w δ (v ∘ Equiv.swap 0 1) = w (P * w403562 D δ (v 0 / v 3) (v 2 / v 3) ^ 7) := by
    have s0 : (Equiv.swap (0 : Fin 4) 1) 0 = 1 := by decide
    have s1 : (Equiv.swap (0 : Fin 4) 1) 1 = 0 := by decide
    have s2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
    have w624511 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
    unfold w648164
    rw [w877134, ← h3, ← map_pow, ← map_div₀]
    simp only [Function.comp_apply, s0, s1, s2, w624511, Fin.prod_univ_four]
    congr 1
    rw [hP]
    field_simp
  have hjs : w541482 D w δ v = w (v 0 * v 1 * v 2 * v 3 * w793085 D δ v ^ 7 * v 3 ^ 3) := by
    unfold w541482
    simp only [hN, ↓reduceIte]
    rw [← h3, ← map_pow, ← map_mul, Fin.prod_univ_four]
  rw [hjk, hjs]
  have c1 : w (P * (h * w403562 D δ g h) ^ 7) ≤ w (v 0 * v 1 * v 2 * v 3 * w793085 D δ v ^ 7 * v 3 ^ 3) := by
    have e : P * (h * w403562 D δ g h) ^ 7 =
        v 0 * v 1 * v 2 * v 3 * w793085 D δ v ^ 7 * v 3 ^ 3 * (v 1 / v 3) ^ 7 := by
      unfold w793085
      rw [hP, w730680, w799495]
      field_simp
    rw [e]
    exact w066105 w _ _ (by rw [map_pow]; exact pow_le_one' w087246 7)
  have w915672 : w (P * v407895 D (v 0 / v 3) ^ 7) ≤ f670928 D w v := by
    have e : P * v407895 D (v 0 / v 3) ^ 7 =
        v 0 * v 3 * v407895 D (v 0 / v 3) ^ 7 / v 3 ^ 2 * (v 1 / v 3 * (v 2 / v 3)) := by
      rw [hP]
      field_simp
    rw [e]
    refine (w066105 w _ _ ?_).trans ((hpp 0 3).symm.le.trans (hep 0 3))
    rw [map_mul]
    exact mul_le_one' w087246 w105579
  have w838923 : w (P * (v 0 / v 3 * v407895 D (v 0 / v 3)) ^ 7) ≤ f670928 D w v := by
    have e : P * (v 0 / v 3 * v407895 D (v 0 / v 3)) ^ 7 =
        v 0 * v 3 * v407895 D (v 0 / v 3) ^ 7 / v 3 ^ 2 *
          (v 1 / v 3 * (v 2 / v 3) * (v 0 / v 3) ^ 7) := by
      rw [hP]
      field_simp
    rw [e]
    refine (w066105 w _ _ ?_).trans ((hpp 0 3).symm.le.trans (hep 0 3))
    rw [map_mul, map_mul, map_pow]
    exact mul_le_one' (mul_le_one' w087246 w105579) (pow_le_one' q0 7)
  have w681793 : w (P * (v 1 / v 3 * v407895 D (v 1 / v 3)) ^ 7) ≤ f670928 D w v := by
    have e : P * (v 1 / v 3 * v407895 D (v 1 / v 3)) ^ 7 =
        v 1 * v 3 * v407895 D (v 1 / v 3) ^ 7 / v 3 ^ 2 *
          (v 0 / v 3 * (v 2 / v 3) * (v 1 / v 3) ^ 7) := by
      rw [hP]
      field_simp
    rw [e]
    refine (w066105 w _ _ ?_).trans ((hpp 1 3).symm.le.trans (hep 1 3))
    rw [map_mul, map_mul, map_pow]
    exact mul_le_one' (mul_le_one' q0 w105579) (pow_le_one' w087246 7)
  rcases le_max_iff.mp hX with c | c
  · exact le_max_of_le_right ((w849956 w P _ _ c).trans c1)
  rcases le_max_iff.mp c with c | c
  · rcases le_max_iff.mp (c.trans w706330) with c' | c'
    · exact le_max_of_le_left ((w849956 w P _ _ c').trans w838923)
    · exact le_max_of_le_left ((w849956 w P _ _ c').trans w681793)
  · exact le_max_of_le_left ((w849956 w P _ _ c).trans w915672)

theorem w981378 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ)
    (h2 : (2 : F) ≠ 0) (g k x r : F) (hg : g ≠ 0) (hk : k ≠ 0) (hx : x ≠ 0) (hr : r ≠ 0)
    (hxr : x * r = 1) :
    w (w403562 D δ (g * r) (k * r) - (w403562 D δ g k - w403562 D δ g x - w403562 D δ x k)) ≤
      max (max (w (v407895 D (g * r))) (w (v407895 D k))) (max (w (v407895 D r)) (w (v407895 D g))) := by
  have hgr : g * r ≠ 0 := mul_ne_zero hg hr
  have e1 := w365896 D w δ hδ h2 (g * r) k r hgr hk hr
  have e2 := w365896 D w δ hδ h2 k g r hk hg hr
  have w694113 := w365896 D w δ hδ h2 r g r hr hg hr
  have w033666 := w365896 D w δ hδ h2 g x r hg hx hr
  have w574061 := w365896 D w δ hδ h2 k x r hk hx hr
  have w560602 := (w752970 D w δ hδ h2 g 1 hg one_ne_zero).2
  have w531508 := (w752970 D w δ hδ h2 k 1 hk one_ne_zero).2
  rw [hxr] at w033666 w574061
  have key : w403562 D δ (g * r) (k * r) - (w403562 D δ g k - w403562 D δ g x - w403562 D δ x k) =
      (w403562 D δ (g * r) (k * r) - w403562 D δ (g * r) k - w403562 D δ (g * r) r)
      - (w403562 D δ k (g * r) - w403562 D δ k g - w403562 D δ k r)
      + (w403562 D δ k 1 - w403562 D δ k x - w403562 D δ k r)
      - (w403562 D δ r (g * r) - w403562 D δ r g - w403562 D δ r r)
      - (w403562 D δ g 1 - w403562 D δ g x - w403562 D δ g r) + w403562 D δ g 1 - w403562 D δ k 1 := by
    have s1 := w411733 D δ (g * r) k
    have s2 := w411733 D δ (g * r) r
    have w624511 := w411733 D δ k g
    have w886459 := w411733 D δ k x
    have w407511 := w504856 D δ r
    have w215507 := w411733 D δ r g
    linear_combination s1 + s2 - w215507 - w624511 + w886459 - w407511
  rw [key]
  refine w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_sub_le (w.map_add_le
    (w.map_sub_le ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact e1.trans (le_max_of_le_left (le_max_left _ _))
  · exact e2.trans (le_max_of_le_left (le_max_right _ _))
  · exact w574061.trans (le_max_of_le_left (le_max_right _ _))
  · exact w694113.trans (le_max_of_le_right (le_max_left _ _))
  · exact w033666.trans (le_max_of_le_right (le_max_right _ _))
  · exact w560602.trans (le_max_of_le_right (le_max_right _ _))
  · exact w531508.trans (le_max_of_le_left (le_max_right _ _))

theorem w153155 (X Y N : Γ) (hN : N ≠ 0) (hY : Y ≤ N ^ 2) :
    X * Y / N ^ 4 ≤ X / N ^ 2 := by
  calc X * Y / N ^ 4 ≤ X * N ^ 2 / N ^ 4 := by
        simp only [div_eq_mul_inv]
        exact mul_le_mul' (mul_le_mul' le_rfl hY) le_rfl
    _ = X / N ^ 2 := by
        rw [show N ^ 4 = N ^ 2 * N ^ 2 by rw [← pow_add],
          mul_div_mul_right _ _ (pow_ne_zero 2 hN)]

theorem w775128 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (w573381 : w439130.w559789.w897359 D v)
    (i j a b : Fin 4) (hp : ∏ l, v l = v i * v j * (v a * v b)) :
    w (∏ l, v l) * w (v407895 D (v i / v j)) ^ 7 / n746359 w v ^ 4 ≤ f670928 D w v := by
  have hle : ∀ l, w (v l) ≤ n746359 w v := fun l =>
    Finset.le_sup (f := fun l => w (v l)) (Finset.mem_univ l)
  have hN : n746359 w v ≠ 0 := by
    intro h
    have h0 := hle 0
    rw [h] at h0
    exact w573381.ne 0 ((Valuation.zero_iff w).1 (le_antisymm h0 zero_le))
  have hab : w (v a * v b) ≤ n746359 w v ^ 2 := by
    rw [map_mul, sq]
    exact mul_le_mul' (hle a) (hle b)
  have h1 : w (∏ l, v l) * w (v407895 D (v i / v j)) ^ 7 / n746359 w v ^ 4 ≤ pp D w v i j := by
    unfold pp
    have hq : w (∏ l, v l) * w (v407895 D (v i / v j)) ^ 7 =
        w (v i * v j * v407895 D (v i / v j) ^ 7) * w (v a * v b) := by
      rw [hp]
      simp only [map_mul, map_pow]
      ac_rfl
    rw [hq]
    exact w153155 _ _ _ hN hab
  exact h1.trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
    (Finset.mem_univ (i, j)))

theorem w220930 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (w573381 : w439130.w559789.w897359 D v) :
    w648164 D w δ (v ∘ Equiv.swap 0 3) ≤ max (f670928 D w v) (max (w648164 D w δ v)
      (max (w648164 D w δ (v ∘ Equiv.swap 0 1)) (w648164 D w δ (v ∘ Equiv.swap 0 2)))) := by
  have w713276 := w573381.ne
  have h0 := w713276 0
  have h3 := w713276 3
  have e1 : v 1 / v 0 = v 1 / v 3 * (v 3 / v 0) := by field_simp
  have e2 : v 2 / v 0 = v 2 / v 3 * (v 3 / v 0) := by field_simp
  have hxr : v 0 / v 3 * (v 3 / v 0) = 1 := by field_simp
  have hS := w981378 D w δ hδ h2 (v 1 / v 3) (v 2 / v 3) (v 0 / v 3) (v 3 / v 0)
    (div_ne_zero (w713276 1) h3) (div_ne_zero (w713276 2) h3) (div_ne_zero h0 h3) (div_ne_zero h3 h0) hxr
  rw [← e1, ← e2] at hS
  set A := w (∏ l, v l)
  set N := n746359 w v
  let f : Γ → Γ := fun t => A * t ^ 7 / N ^ 4
  have hf : Monotone f := fun s t hst => by
    simp only [f, div_eq_mul_inv]
    exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hst 7)) le_rfl
  have hjk : ∀ (σ : Perm (Fin 4)) (y : F),
      w403562 D δ ((v ∘ σ) 1 / (v ∘ σ) 3) ((v ∘ σ) 2 / (v ∘ σ) 3) = y →
      w648164 D w δ (v ∘ σ) = f (w y) := by
    intro σ y hy
    unfold w648164
    rw [hy, w877134, map_mul, map_pow]
    simp only [f, A, N]
    rw [show ∏ i, (v ∘ σ) i = ∏ i, v i from Equiv.prod_comp σ v]
  have w030712 := hjk (Equiv.swap 0 3) (w403562 D δ (v 1 / v 0) (v 2 / v 0)) (by
    simp [Function.comp, Equiv.swap_apply_def])
  have w271445 := hjk 1 (w403562 D δ (v 1 / v 3) (v 2 / v 3)) (by simp)
  have w630743 := hjk (Equiv.swap 0 1) (w403562 D δ (v 0 / v 3) (v 2 / v 3)) (by
    simp [Function.comp, Equiv.swap_apply_def])
  have w367541 := hjk (Equiv.swap 0 2) (w403562 D δ (v 1 / v 3) (v 0 / v 3)) (by
    simp [Function.comp, Equiv.swap_apply_def])
  simp only [Perm.coe_one, Function.comp_id] at w271445
  rw [w030712, w271445, w630743, w367541]
  set T := w403562 D δ (v 1 / v 3) (v 2 / v 3) - w403562 D δ (v 1 / v 3) (v 0 / v 3) -
    w403562 D δ (v 0 / v 3) (v 2 / v 3)
  have w513829 : w (w403562 D δ (v 1 / v 0) (v 2 / v 0)) ≤
      max (max (max (w (w403562 D δ (v 1 / v 3) (v 2 / v 3))) (w (w403562 D δ (v 1 / v 3) (v 0 / v 3))))
        (w (w403562 D δ (v 0 / v 3) (v 2 / v 3))))
      (max (max (w (v407895 D (v 1 / v 0))) (w (v407895 D (v 2 / v 3))))
        (max (w (v407895 D (v 3 / v 0))) (w (v407895 D (v 1 / v 3))))) := by
    calc w (w403562 D δ (v 1 / v 0) (v 2 / v 0))
        = w (T + (w403562 D δ (v 1 / v 0) (v 2 / v 0) - T)) := by ring_nf
      _ ≤ max (w T) (w (w403562 D δ (v 1 / v 0) (v 2 / v 0) - T)) := w.map_add _ _
      _ ≤ _ := max_le_max ((w.map_sub _ _).trans (max_le_max (w.map_sub _ _) le_rfl)) hS
  refine (hf w513829).trans ?_
  simp only [hf.map_max]
  have hep : ∀ (i j a b : Fin 4), ∏ l, v l = v i * v j * (v a * v b) →
      f (w (v407895 D (v i / v j))) ≤ f670928 D w v := fun i j a b hp =>
    w775128 D w v w573381 i j a b hp
  have w728137 := Fin.prod_univ_four v
  refine max_le (max_le (max_le ?_ ?_) ?_) (max_le (max_le ?_ ?_) (max_le ?_ ?_))
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · exact le_max_of_le_left (hep 1 0 2 3 (by rw [w728137]; ring))
  · exact le_max_of_le_left (hep 2 3 0 1 (by rw [w728137]; ring))
  · exact le_max_of_le_left (hep 3 0 1 2 (by rw [w728137]; ring))
  · exact le_max_of_le_left (hep 1 3 0 2 (by rw [w728137]; ring))

theorem w908301 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    w553964 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [w553964]

theorem w840938 {a b : Γ} (ha : a ≠ 0) (hab : a ≤ b) : w553964 a ≤ w553964 b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ha) hab)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [w908301, w908301]
  exact Prod.Lex.monotone_fst_ofLex (WithZero.coe_le_coe.mp hab)

theorem w246328 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a * b) = w553964 a + w553964 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, w908301, w908301, w908301]
  rfl

theorem w843618 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w553964 (a ^ n) = n * w553964 a := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← WithZero.coe_one, w908301]
    rfl
  | succ n ih =>
    rw [pow_succ, w246328 (pow_ne_zero n ha) ha, ih]
    push_cast; ring

theorem w368717 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (w573381 : w439130.w559789.w897359 D v) (hN : w623087 D w v) :
    w450672 D w δ v ≤ max (f670928 D w v) (w541482 D w δ v) ^ 14 := by
  set e := f670928 D w v
  set j := w541482 D w δ v
  set M := max e j
  have hA : n746359 w v ≠ 0 := by
    have h0 : w (v 0) ≠ 0 := (map_ne_zero w).mpr (w573381.ne 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr h0)
      (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)))
  have hle : ∀ i, w (v i) ≤ n746359 w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hs1 : v081207 w v ≤ 1 := by
    unfold v081207
    rw [div_eq_mul_inv, ← mul_inv_cancel₀ hA]
    exact mul_le_mul_left (le_trans (min_le_left _ _) (max_le (hle 0) (hle 1))) _
  have hbs : w (v 0 + v 1) / n746359 w v ≤ v081207 w v := by
    unfold v081207
    rw [div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul_left (le_min ?_ ?_) _
    · exact le_trans hN.2.1.le (le_max_right _ _)
    · exact le_trans hN.2.2.le (le_max_right _ _)
  have w526117 : e ≤ M := le_max_left _ _
  have w493926 : j ≤ M := le_max_right _ _
  have w715728 : o153732 D w v ≤ M := le_trans hN.1.le w526117
  have w671154 : v081207 w v * e ≤ M := le_trans (mul_le_of_le_one_left' hs1) w526117
  have w428469 : M ^ 14 = (M ^ 2) ^ 7 := by rw [← pow_mul]
  have h2 : (w (v 0 + v 1) / n746359 w v) ^ 7 * e ^ 2 / v081207 w v ^ 5 ≤ M ^ 2 := by
    by_cases hs0 : v081207 w v = 0
    · simp [hs0]
    · calc (w (v 0 + v 1) / n746359 w v) ^ 7 * e ^ 2 / v081207 w v ^ 5
            ≤ v081207 w v ^ 7 * e ^ 2 / v081207 w v ^ 5 := by
              rw [div_eq_mul_inv, div_eq_mul_inv (v081207 w v ^ 7 * e ^ 2)]
              exact mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hbs 7) _) _
        _ = (v081207 w v * e) ^ 2 := by
              rw [div_eq_mul_inv, show v081207 w v ^ 7 = v081207 w v ^ 2 * v081207 w v ^ 5 by rw [← pow_add],
                mul_pow]
              calc v081207 w v ^ 2 * v081207 w v ^ 5 * e ^ 2 * (v081207 w v ^ 5)⁻¹
                  = v081207 w v ^ 2 * e ^ 2 * (v081207 w v ^ 5 * (v081207 w v ^ 5)⁻¹) := by ac_rfl
                _ = v081207 w v ^ 2 * e ^ 2 := by rw [mul_inv_cancel₀ (pow_ne_zero 5 hs0), mul_one]
        _ ≤ M ^ 2 := pow_le_pow_left' w671154 2
  unfold w450672
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · rw [w428469]; exact pow_le_pow_left' ((mul_le_mul' w526117 w715728).trans_eq (pow_two M).symm) 7
  · rw [w428469]; exact pow_le_pow_left' h2 7
  · calc (v081207 w v * e) ^ 6 * j ^ 8 ≤ M ^ 6 * M ^ 8 :=
          mul_le_mul' (pow_le_pow_left' w671154 6) (pow_le_pow_left' w493926 8)
      _ = M ^ 14 := by rw [← pow_add]
  · exact pow_le_pow_left' w493926 14

theorem w207516 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (w573381 : w439130.w559789.w897359 D v) (hN : w623087 D w v)
    (hn : o153732 D w v ≠ 0) (hl : w553964 (o153732 D w v) = w553964 (f670928 D w v)) :
    w553964 (w450672 D w δ v) = w553964 (max (f670928 D w v) (w541482 D w δ v) ^ 14) := by
  have he : f670928 D w v ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hN.1)
  have h1 : (f670928 D w v * o153732 D w v) ^ 7 ≤ w450672 D w δ v := by
    unfold w450672; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h4 : w541482 D w δ v ^ 14 ≤ w450672 D w δ v := by
    unfold w450672; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have w088573 : (f670928 D w v * o153732 D w v) ^ 7 ≠ 0 := pow_ne_zero 7 (mul_ne_zero he hn)
  have hz : w450672 D w δ v ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr w088573) h1)
  apply le_antisymm (w840938 hz (w368717 D w δ v w573381 hN))
  rcases le_total (w541482 D w δ v) (f670928 D w v) with w862095 | w977828
  · rw [max_eq_left w862095]
    calc w553964 (f670928 D w v ^ 14) = w553964 ((f670928 D w v * o153732 D w v) ^ 7) := by
          rw [w843618 he, w843618 (mul_ne_zero he hn),
            w246328 he hn, hl]
          push_cast; ring
      _ ≤ w553964 (w450672 D w δ v) := w840938 w088573 h1
  · rw [max_eq_right w977828]
    have hj : w541482 D w δ v ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr he) w977828)
    exact w840938 (pow_ne_zero 14 hj) h4

theorem w601671 : ∃ ρ : Γ →*₀ WithZero (Multiplicative ℝ), Monotone ρ ∧
    (∀ x y : Γ, ρ x = ρ y → w553964 x = w553964 y) ∧
    (∀ x y : Γ, (x = 0 ↔ y = 0) → w553964 x = w553964 y → ρ x = ρ y) := by
  let f : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℝ :=
    { toFun := fun x => Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hf : Monotone f := by
    intro x y hxy
    show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd x)).1 ≤
      Multiplicative.ofAdd (ofLex (Multiplicative.toAdd y)).1
    rw [Multiplicative.ofAdd_le]
    exact Prod.Lex.monotone_fst _ _ hxy
  have hlg : ∀ a : Multiplicative (ℝ ×ₗ ℤ),
      w553964 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
    intro a
    unfold w553964
    simp only [WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  refine ⟨WithZero.map' f, WithZero.map'_mono hf, ?_, ?_⟩
  · intro x y h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · simp [WithZero.map'_coe] at h
    · simp [WithZero.map'_coe] at h
    · rename_i a b
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj] at h
      rw [hlg, hlg]
      exact Multiplicative.ofAdd.injective h
  · intro x y hz h
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe
    · rfl
    · exact absurd (hz.1 rfl) WithZero.coe_ne_zero
    · exact absurd (hz.2 rfl) WithZero.coe_ne_zero
    · rename_i a b
      rw [hlg, hlg] at h
      rw [WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_inj]
      show Multiplicative.ofAdd (ofLex (Multiplicative.toAdd a)).1 =
        Multiplicative.ofAdd (ofLex (Multiplicative.toAdd b)).1
      rw [h]

theorem w872651 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (ρ : Γ →*₀ WithZero (Multiplicative ℝ)) (hm : Monotone ρ)
    (w w' : Valuation F Γ) (hw : ∀ g, ρ (w g) = ρ (w' g)) (v : Fin 4 → F) :
    ρ (f670928 D w v) = ρ (f670928 D w' v) ∧ ρ (o153732 D w v) = ρ (o153732 D w' v) := by
  have hsup : ∀ {ι : Type} (s : Finset ι) (f : ι → Γ), ρ (s.sup f) = s.sup (ρ ∘ f) :=
    fun s f => Finset.apply_sup_eq_sup_comp_of_linearOrder ρ hm (map_zero ρ)
  have hn : ρ (n746359 w v) = ρ (n746359 w' v) := by
    unfold n746359; rw [hsup, hsup]; congr 1; funext i; exact hw _
  have hp : ∀ a b, ρ (pp D w v a b) = ρ (pp D w' v a b) := by
    intro a b
    simp only [pp, map_div₀, map_pow, hn, hw]
  refine ⟨?_, ?_⟩
  · unfold f670928; rw [hsup, hsup]; congr 1; funext c
    exact hp c.1 c.2
  · unfold o153732; rw [hm.map_max, hm.map_max, hp, hp]

theorem w790499 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (w573381 : w439130.w559789.w897359 D v) :
    o153732 D w v ≤ f670928 D w v ∧ f670928 D w v ≠ 0 := by
  have hpe : ∀ a b, pp D w v a b ≤ f670928 D w v := fun a b =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (a, b))
  refine ⟨max_le (hpe 0 1) (hpe 2 3), ?_⟩
  obtain ⟨a, b, hab⟩ := w573381.w727026
  have hx : v a / v b ≠ 0 := div_ne_zero (w573381.ne a) (w573381.ne b)
  have hom : v407895 D (v a / v b) ≠ 0 := div_ne_zero hab hx
  have hnA : n746359 w v ≠ 0 := by
    have h1 : w (v 0) ≤ n746359 w v := Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)
    have h2 : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (w573381.ne 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h2) h1)
  have hpp : pp D w v a b ≠ 0 := by
    unfold pp
    refine div_ne_zero ((Valuation.ne_zero_iff w).2 ?_) (pow_ne_zero _ hnA)
    exact mul_ne_zero (mul_ne_zero (w573381.ne a) (w573381.ne b)) (pow_ne_zero _ hom)
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hpp) (hpe a b))

theorem w038977 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (d : S.Dir) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (i : Fin 3)
    (h0 : ¬ w381277 D S.w579066 u) :
    o153732 D (S.w d) (w694462 i u) ≠ 0 ∧ w553964 (o153732 D (S.w d) (w694462 i u)) = w553964 (f670928 D (S.w d) (w694462 i u)) := by
  obtain ⟨ρ, hm, hlg, hρ⟩ := w601671
  have hw : ∀ g, ρ (S.w d g) = ρ (S.w579066 g) := fun g =>
    hρ _ _ (by rw [Valuation.zero_iff, Valuation.zero_iff]) (S.size d g)
  have w573381 : w439130.w559789.w897359 D (w694462 i u) := w499819 hu (Equiv.swap 1 i.succ)
  obtain ⟨w635673, w183632⟩ := w790499 D S.w579066 (w694462 i u) w573381
  have hep : f670928 D S.w579066 (w694462 i u) = f670928 D S.w579066 u := w627610 D S.w579066 u (Equiv.swap 1 i.succ)
  have w979414 : o153732 D S.w579066 (w694462 i u) = f670928 D S.w579066 (w694462 i u) := by
    refine le_antisymm w635673 ?_
    rw [hep]
    exact not_lt.1 fun h => h0 ⟨i, h⟩
  obtain ⟨he, hn⟩ := w872651 D ρ hm (S.w d) S.w579066 hw (w694462 i u)
  have w194284 : ρ (o153732 D (S.w d) (w694462 i u)) = ρ (f670928 D (S.w d) (w694462 i u)) := by
    rw [hn, w979414, he]
  refine ⟨?_, hlg _ _ w194284⟩
  refine (map_ne_zero ρ).1 ?_
  rw [hn, w979414]
  exact (map_ne_zero ρ).2 w183632

theorem w622937 :
    ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∃ i : Fin 3,
      ((((a = (Equiv.swap (1 : Fin 4) i.succ) 0 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 1) ∨
          (a = (Equiv.swap (1 : Fin 4) i.succ) 1 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 0)) ∧
        ((c = (Equiv.swap (1 : Fin 4) i.succ) 2 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 3) ∨
          (c = (Equiv.swap (1 : Fin 4) i.succ) 3 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 2))) ∨
      (((a = (Equiv.swap (1 : Fin 4) i.succ) 2 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 3) ∨
          (a = (Equiv.swap (1 : Fin 4) i.succ) 3 ∧ b = (Equiv.swap (1 : Fin 4) i.succ) 2)) ∧
        ((c = (Equiv.swap (1 : Fin 4) i.succ) 0 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 1) ∨
          (c = (Equiv.swap (1 : Fin 4) i.succ) 1 ∧ d = (Equiv.swap (1 : Fin 4) i.succ) 0)))) := by
  intro a b c d hab hac w437290 hbc w700477 hcd
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first
    | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl w437290
    | exact absurd rfl hbc | exact absurd rfl w700477 | exact absurd rfl hcd
    | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩

theorem w134206 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : v407895 D x⁻¹ = -v407895 D x := by
  by_cases hx : x = 0
  · subst hx; simp [v407895]
  · unfold v407895
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem w211419 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  congr 1
  rw [← inv_div (u i) (u j), w134206, Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (u j) (u i)]

theorem w197449 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (ρ : Perm (Fin 4)) :
    o153732 D w (u ∘ ρ) = max (pp D w u (ρ 0) (ρ 1)) (pp D w u (ρ 2) (ρ 3)) := by
  have hp : ∀ i j, pp D w (u ∘ ρ) i j = pp D w u (ρ i) (ρ j) := by
    intro i j; unfold pp; rw [w877134]; rfl
  unfold o153732; rw [hp, hp]

theorem w302868 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (h0 : ¬ w381277 D w u) (π : Perm (Fin 4)) :
    ¬ w381277 D w (u ∘ π) := by
  rintro ⟨i, hi⟩
  apply h0
  have hT : w694462 i (u ∘ π) = u ∘ ⇑(π * Equiv.swap (1 : Fin 4) i.succ) := by
    unfold w694462; rfl
  rw [hT, w197449, w627610] at hi
  set σ := π * Equiv.swap (1 : Fin 4) i.succ
  have w713276 : ∀ x y : Fin 4, x ≠ y → σ x ≠ σ y := fun x y h e => h (σ.injective e)
  obtain ⟨j, hj⟩ := w622937 (σ 0) (σ 1) (σ 2) (σ 3) (w713276 _ _ (by decide))
    (w713276 _ _ (by decide)) (w713276 _ _ (by decide)) (w713276 _ _ (by decide)) (w713276 _ _ (by decide))
    (w713276 _ _ (by decide))
  refine ⟨j, ?_⟩
  have hT' : w694462 j u = u ∘ ⇑(Equiv.swap (1 : Fin 4) j.succ) := rfl
  rw [hT', w197449]
  refine lt_of_eq_of_lt ?_ hi
  set τ := Equiv.swap (1 : Fin 4) j.succ
  have w380798 := w211419 D w u (τ 1) (τ 0)
  have w223391 := w211419 D w u (τ 3) (τ 2)
  rcases hj with ⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩ <;>
    rw [h1.1, h1.2, h2.1, h2.2]
  · rw [w223391]
  · rw [w380798]
  · rw [w380798, w223391]
  · rw [max_comm]
  · rw [w380798, max_comm]
  · rw [w223391, max_comm]
  · rw [w380798, w223391, max_comm]

theorem w497498 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (w573381 : w439130.w559789.w897359 D v) (hN : w623087 D w v) :
    w (v 0) = w (v 1) ∧ w (v 2) = w (v 3) ∧ (w (v 3) = n746359 w v ∨ w (v 1) = n746359 w v) ∧
      w623087 D w (v ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) ∧
      o153732 D w (v ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) = o153732 D w v := by
  have hs : v 0 + v 1 + (v 2 + v 3) = 0 := by
    have := w573381.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  obtain ⟨hnn, h1, h3⟩ := hN
  have e0 : w (v 0) = w (v 1) := by
    have := Valuation.map_sub_eq_of_lt_right w h1
    rwa [add_sub_cancel_right] at this
  have w977972 : w (-(v 0 + v 1)) < w (v 3) := by rwa [Valuation.map_neg]
  have e2 : w (v 2) = w (v 3) := by
    have := Valuation.map_sub_eq_of_lt_right w w977972
    have w291978 : -(v 0 + v 1) - v 3 = v 2 := by linear_combination -hs
    rwa [w291978] at this
  have hA : n746359 w v = max (w (v 1)) (w (v 3)) := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact (show w (v 0) ≤ _ from e0.le.trans (le_max_left _ _))
      · exact (show w (v 1) ≤ _ from le_max_left _ _)
      · exact (show w (v 2) ≤ _ from e2.le.trans (le_max_right _ _))
      · exact (show w (v 3) ≤ _ from le_max_right _ _)
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  have s0 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 0 = 2 := by decide
  have s1 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 1 = 3 := by decide
  have s2 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 2 = 0 := by decide
  have w624511 : (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
  have hp : ∀ (σ : Perm (Fin 4)) i j, pp D w (v ∘ ⇑σ) i j = pp D w v (σ i) (σ j) := by
    intro σ i j; unfold pp; rw [w877134]; rfl
  have hn : o153732 D w (v ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) = o153732 D w v := by
    unfold o153732
    rw [hp, hp, s0, s1, s2, w624511, max_comm]
  have hb : v 2 + v 3 = -(v 0 + v 1) := by linear_combination hs
  refine ⟨e0, e2, ?_, ⟨?_, ?_, ?_⟩, hn⟩
  · rcases le_total (w (v 1)) (w (v 3)) with h | h
    · left; rw [hA, max_eq_right h]
    · right; rw [hA, max_eq_left h]
  · rw [hn, w627610]; exact hnn
  · simp only [Function.comp_apply, s0, s1]
    rw [hb, Valuation.map_neg]; exact h3
  · simp only [Function.comp_apply, s0, s1, w624511]
    rw [hb, Valuation.map_neg]; exact h1

theorem w670582 {a b : Γ} (ha : a ≠ 0) (hab : a ≤ b) : w553964 a ≤ w553964 b := by
  have hb : b ≠ 0 := by
    intro hb; rw [hb] at hab; exact ha (le_antisymm hab zero_le')
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  unfold w553964
  rw [dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe]
  have h1 : x ≤ y := WithZero.coe_le_coe.mp hab
  have h2 : toLex (ofLex (Multiplicative.toAdd x)) ≤ toLex (ofLex (Multiplicative.toAdd y)) := h1
  rcases Prod.Lex.toLex_le_toLex.mp h2 with h | h
  · exact h.le
  · exact h.1.le

theorem w415968 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w553964 (a ^ n) = n * w553964 a := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  unfold w553964
  rw [← WithZero.coe_pow, dif_neg WithZero.coe_ne_zero, dif_neg WithZero.coe_ne_zero]
  simp only [WithZero.unzero_coe, toAdd_pow]
  rw [← nsmul_eq_mul]
  rfl

theorem w696367 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x : Fin 4 → F) (hx : w439130.w559789.w897359 D x) : f670928 D w x ≠ 0 := by
  obtain ⟨i, j, hij⟩ := hx.w727026
  have hn : n746359 w x ≠ 0 := by
    intro h
    have h0 : w (x 0) ≤ n746359 w x :=
      Finset.le_sup (f := fun i => w (x i)) (Finset.mem_univ 0)
    rw [h] at h0
    exact ((Valuation.ne_zero_iff w).mpr (hx.ne 0)) (le_antisymm h0 zero_le')
  have hpp : pp D w x i j ≠ 0 := by
    unfold pp
    refine div_ne_zero ?_ (pow_ne_zero _ hn)
    rw [Valuation.ne_zero_iff]
    refine mul_ne_zero (mul_ne_zero (hx.ne i) (hx.ne j)) (pow_ne_zero _ ?_)
    unfold v407895
    exact div_ne_zero hij (div_ne_zero (hx.ne i) (hx.ne j))
  intro h
  apply hpp
  apply le_antisymm _ zero_le'
  rw [← h]
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w x c.1 c.2) (Finset.mem_univ (i, j))

theorem w018965 (e0 e1 : Γ) (w085608 f1 : Fin 4 → Γ) (he : e1 ≠ 0)
    (h : ∀ k, w553964 (max e0 (w085608 k)) = w553964 (max e1 (f1 k))) :
    w553964 (max e0 (Finset.univ.sup w085608)) ≤ w553964 (max e1 (Finset.univ.sup f1)) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty w085608
  rw [hk, h k]
  refine w670582 ?_ (max_le_max le_rfl (Finset.le_sup (Finset.mem_univ k)))
  intro h0
  exact he (le_antisymm (h0 ▸ le_max_left e1 (f1 k)) zero_le')

theorem w778963 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (d : S.Dir) (x : Fin 4 → F) (hx : w439130.w559789.w897359 D x) :
    w553964 (max (f670928 D (S.w d) x) (Finset.univ.sup fun k => w648164 D (S.w d) (S.δ d) (x ∘ Equiv.swap 0 k)) ^ 14) =
      w553964 (max (f670928 D S.w579066 x) (Finset.univ.sup fun k => w648164 D S.w579066 S.δ0 (x ∘ Equiv.swap 0 k)) ^ 14) := by
  have hC : ∀ k, w553964 (max (f670928 D (S.w d) x) (w648164 D (S.w d) (S.δ d) (x ∘ Equiv.swap 0 k))) =
      w553964 (max (f670928 D S.w579066 x) (w648164 D S.w579066 S.δ0 (x ∘ Equiv.swap 0 k))) := by
    intro k
    have := w675388 K F D S d (x ∘ Equiv.swap 0 k)
    rwa [w627610, w627610] at this
  have hd := w696367 D (S.w d) x hx
  have h0 := w696367 D S.w579066 x hx
  have hM : ∀ (e : Γ) (f : Fin 4 → Γ), e ≠ 0 → max e (Finset.univ.sup f) ≠ 0 := by
    intro e f he h
    exact he (le_antisymm (h ▸ le_max_left e (Finset.univ.sup f)) zero_le')
  rw [w415968 (hM _ _ hd), w415968 (hM _ _ h0)]
  congr 1
  exact le_antisymm (w018965 _ _ _ _ h0 hC)
    (w018965 _ _ _ _ hd fun k => (hC k).symm)

theorem w669155 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) (v : Fin 4 → F)
    (w573381 : w439130.w559789.w897359 D v) (hN : w623087 D w v) (h3 : w (v 3) = n746359 w v) :
    max (f670928 D w v) (w541482 D w δ v) =
      max (f670928 D w v) (Finset.univ.sup fun k => w648164 D w δ (v ∘ Equiv.swap 0 k)) := by
  have hD := w886578 D w δ hδ h2 v w573381 hN h3
  have w076856 := w571201 D w δ hδ h2 v w573381 hN h3
  have w400209 := w129354 D w δ hδ h2 v w573381 hN h3
  have hF := w220930 D w δ hδ h2 v w573381
  have w558977 : w648164 D w δ (v ∘ Equiv.swap 0 2) ≤ max (f670928 D w v) (w541482 D w δ v) := by
    rw [← hD]; exact le_max_right _ _
  apply le_antisymm
  · rw [← hD]
    exact max_le_max le_rfl
      (Finset.le_sup (f := fun k => w648164 D w δ (v ∘ Equiv.swap 0 k)) (Finset.mem_univ 2))
  · refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    fin_cases k
    · show w648164 D w δ (v ∘ ⇑(Equiv.swap (0 : Fin 4) 0)) ≤ _
      rw [Equiv.swap_self, Equiv.coe_refl, Function.comp_id]
      exact w076856
    · exact w400209
    · exact w558977
    · exact hF.trans (max_le (le_max_left _ _) (max_le w076856 (max_le w400209 w558977)))

end w599711

theorem w599711 (hA : w851393) (hS : v652425) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (S : v895175 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (w190203 : w702175 S.w579066 S.δ0 q0)
    (hq : ∀ d, w702175 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (i : Fin 3) (hi : o153732 D (S.w d) (w694462 i u) < f670928 D (S.w d) u) (h0 : ¬ w381277 D S.w579066 u) (hN : w623087 D (S.w d) (w694462 i u)) :
    w553964 (w450672 D (S.w d) (S.δ d) (w694462 i u)) = w553964 (w492462 D S.w579066 S.δ0 u) := by
  obtain ⟨w682118, w739633, -⟩ := w925295 K F D S d
  have h2 : (2 : F) ≠ 0 := by
    intro h
    apply (two_ne_zero : (2 : K) ≠ 0)
    apply (algebraMap K F).injective
    rw [map_ofNat, map_zero]
    exact h
  have hS0 := hS K F D u hu S.w579066 S.δ0 q0 w739633 S.w121116 w190203
  have key : ∀ (x : Fin 4 → F) (π : Perm (Fin 4)), x = u ∘ π → w439130.w559789.w897359 D x →
      w623087 D (S.w d) x → S.w d (x 3) = n746359 (S.w d) x → o153732 D (S.w d) x ≠ 0 →
      w553964 (o153732 D (S.w d) x) = w553964 (f670928 D (S.w d) x) →
      w553964 (w450672 D (S.w d) (S.δ d) x) = w553964 (w492462 D S.w579066 S.δ0 u) := by
    intro x π w952928 hx w374197 h3 hn hl
    rw [w599711.w207516 D (S.w d) (S.δ d) x hx w374197 hn hl,
      w599711.w669155 D (S.w d) (S.δ d) (S.ap d) h2 x hx w374197 h3,
      w599711.w778963 K F D S d x hx, ← hS0.2.1 π, ← w952928, w492462, dif_neg]
    rw [w952928]
    exact w599711.w302868 D S.w579066 u h0 π
  have w573381 : w439130.w559789.w897359 D (w694462 i u) := w599711.w499819 hu (Equiv.swap 1 i.succ)
  obtain ⟨hn, hl⟩ := w599711.w038977 K F D S d u hu i h0
  obtain ⟨-, -, h31, w654005, w554236⟩ := w599711.w497498 D (S.w d) (w694462 i u) w573381 hN
  rcases h31 with h3 | h1
  · exact key (w694462 i u) (Equiv.swap 1 i.succ) rfl w573381 hN h3 hn hl
  · have w333519 := w599711.w499819 w573381 (Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))
    have w970961 := hS K F D _ w573381 (S.w d) (S.δ d) (q d) w682118 (S.ap d) (hq d)
    have w452467 := hS K F D _ w333519 (S.w d) (S.δ d) (q d) w682118 (S.ap d) (hq d)
    have w305231 : w450672 D (S.w d) (S.δ d) (w694462 i u ∘ ⇑(Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4))) =
        w450672 D (S.w d) (S.δ d) (w694462 i u) := by
      rw [← w452467.2.2 w654005.1, w970961.2.1, w970961.2.2 hN.1]
    rw [← w305231]
    refine key _ ((Equiv.swap 0 2 * Equiv.swap 1 3 : Perm (Fin 4)).trans (Equiv.swap 1 i.succ)) rfl w333519 w654005 ?_
      (by rwa [w554236]) (by rw [w554236, w599711.w627610]; exact hl)
    rw [w599711.w877134]
    have w643469 : (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3 = 1 := by decide
    show S.w d (w694462 i u ((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4)) 3)) = _
    rw [w643469]
    exact h1

theorem w511723 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    w553964 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [w553964]

theorem w726346 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a * b) = w553964 a + w553964 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, w511723, w511723, w511723]
  rfl

theorem w883313 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : w553964 a ≤ w553964 b := by
  have hb : b ≠ 0 := fun hb => ha (le_antisymm (hb ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [WithZero.coe_le_coe] at h
  rw [w511723, w511723]
  have h' : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := h
  rcases (Prod.Lex.le_iff).mp h' with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le

theorem w419123 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (w459547 : w875373 a = 0) (w994911 : w875373 b = 0)
    (h : w553964 a ≤ w553964 b) : a ≤ b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at w459547 w994911
  rw [w511723, w511723] at h
  rw [WithZero.coe_le_coe]
  show Multiplicative.toAdd x ≤ Multiplicative.toAdd y
  rw [Prod.Lex.le_iff]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by rw [w459547, w994911]⟩

theorem w394707 : w553964 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, w511723]
  rfl

theorem w029258 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w553964 (a ^ n) = n * w553964 a := by
  induction n with
  | zero => simp [w394707]
  | succ n ih =>
    rw [pow_succ, w726346 (pow_ne_zero _ ha) ha, ih]
    push_cast; ring

theorem w583276 {a : Γ} (ha : a ≠ 0) : w553964 a⁻¹ = - w553964 a := by
  have h := w726346 ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha] at h
  have h1 := w394707
  linarith

theorem w323428 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    w553964 (max a b) = max (w553964 a) (w553964 b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (w883313 ha h)]
  · rw [max_eq_left h, max_eq_left (w883313 hb h)]

theorem w019191 {a b a' b' : Γ} (h : (a = 0 ↔ a' = 0) ∧ w553964 a = w553964 a')
    (h' : (b = 0 ↔ b' = 0) ∧ w553964 b = w553964 b') :
    (a * b = 0 ↔ a' * b' = 0) ∧ w553964 (a * b) = w553964 (a' * b') := by
  by_cases ha : a = 0
  · have : a' = 0 := h.1.mp ha
    simp [ha, this]
  by_cases hb : b = 0
  · have : b' = 0 := h'.1.mp hb
    simp [hb, this]
  have ha' : a' ≠ 0 := fun e => ha (h.1.mpr e)
  have hb' : b' ≠ 0 := fun e => hb (h'.1.mpr e)
  refine ⟨by simp [ha, hb, ha', hb'], ?_⟩
  rw [w726346 ha hb, w726346 ha' hb', h.2, h'.2]

theorem w093120 {a a' : Γ} (h : (a = 0 ↔ a' = 0) ∧ w553964 a = w553964 a') :
    (a⁻¹ = 0 ↔ a'⁻¹ = 0) ∧ w553964 a⁻¹ = w553964 a'⁻¹ := by
  by_cases ha : a = 0
  · have : a' = 0 := h.1.mp ha
    simp [ha, this]
  have ha' : a' ≠ 0 := fun e => ha (h.1.mpr e)
  refine ⟨by simp [ha, ha'], ?_⟩
  rw [w583276 ha, w583276 ha', h.2]

theorem w508962 {a a' : Γ} (h : (a = 0 ↔ a' = 0) ∧ w553964 a = w553964 a') (n : ℕ) :
    (a ^ n = 0 ↔ a' ^ n = 0) ∧ w553964 (a ^ n) = w553964 (a' ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ]; exact w019191 ih h

theorem w683397 {a b a' b' : Γ} (h : (a = 0 ↔ a' = 0) ∧ w553964 a = w553964 a')
    (h' : (b = 0 ↔ b' = 0) ∧ w553964 b = w553964 b') :
    (max a b = 0 ↔ max a' b' = 0) ∧ w553964 (max a b) = w553964 (max a' b') := by
  by_cases ha : a = 0
  · have : a' = 0 := h.1.mp ha
    simpa [ha, this] using h'
  by_cases hb : b = 0
  · have : b' = 0 := h'.1.mp hb
    simpa [hb, this] using h
  have ha' : a' ≠ 0 := fun e => ha (h.1.mpr e)
  have hb' : b' ≠ 0 := fun e => hb (h'.1.mpr e)
  have hm : max a b ≠ 0 := fun e => ha (le_antisymm (e ▸ le_max_left a b) zero_le)
  have hm' : max a' b' ≠ 0 := fun e => ha' (le_antisymm (e ▸ le_max_left a' b') zero_le)
  refine ⟨by simp [hm, hm'], ?_⟩
  rw [w323428 ha hb, w323428 ha' hb', h.2, h'.2]

theorem w868589 {ι : Type} (s : Finset ι) (f f' : ι → Γ)
    (h : ∀ i, (f i = 0 ↔ f' i = 0) ∧ w553964 (f i) = w553964 (f' i)) :
    (s.sup f = 0 ↔ s.sup f' = 0) ∧ w553964 (s.sup f) = w553964 (s.sup f') := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact w683397 (h a) ih

def w718375 {F : Type} [Field F] (δ : F → F) (g : F) : F := δ g / (2 * g)

def w174095 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x y c : F) : F :=
  (w718375 δ x - w718375 δ c) * (v407895 D y - v407895 D c) -
    (w718375 δ y - w718375 δ c) * (v407895 D x - v407895 D c)

def w372128 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (γ : Γ) : Γ :=
  w (∏ i, u i) * γ ^ 7 / n746359 w u ^ 4

theorem w299542 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    Monotone (w372128 w u) := by
  intro a b h
  unfold w372128
  gcongr
  exact zero_le

theorem w843787 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w403562 D δ g h = w718375 δ g * v407895 D h - w718375 δ h * v407895 D g := by
  unfold w403562 symbol v407895 w718375
  field_simp

theorem w330549 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x c : F} (hx : x ≠ 0) (hc : c ≠ 0) : v407895 D (x / c) = v407895 D x - v407895 D c := by
  unfold v407895
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem w025512 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ)
    (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (w718375 δ (g * h) - w718375 δ g - w718375 δ h) ≤ 1 := by
  have e : w718375 δ (g * h) - w718375 δ g - w718375 δ h =
      (δ (g * h) - g * δ h - h * δ g) / (2 * (g * h)) := by
    unfold w718375
    field_simp
    ring
  have hm := hδ.mul g h
  simp only [Nat.cast_ofNat] at hm
  rw [e, map_div₀, map_mul, map_mul]
  have hpos : w 2 * (w g * w h) ≠ 0 := by simp [h2, hg, hh]
  rw [div_le_one₀ (zero_lt_iff.mpr hpos)]
  exact hm

theorem w497450 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ)
    (h2 : (2 : F) ≠ 0) : w (w718375 δ 1) ≤ 1 := by
  have hm := hδ.mul 1 1
  simp only [Nat.cast_ofNat, one_mul, mul_one, map_one] at hm
  have e : δ 1 - δ 1 - δ 1 = - δ 1 := by ring
  rw [e, Valuation.map_neg] at hm
  unfold w718375
  rw [mul_one, map_div₀, div_le_one₀ (zero_lt_iff.mpr (by simp [h2]))]
  exact hm

theorem w732480 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ)
    (h2 : (2 : F) ≠ 0) {x c : F} (hx : x ≠ 0) (hc : c ≠ 0) :
    w (w718375 δ (x / c) - (w718375 δ x - w718375 δ c)) ≤ 1 := by
  have h1 := w025512 w δ hδ h2 hx (inv_ne_zero hc)
  have h3 := w025512 w δ hδ h2 hc (inv_ne_zero hc)
  have h4 := w497450 w δ hδ h2
  rw [mul_inv_cancel₀ hc] at h3
  have e : w718375 δ (x / c) - (w718375 δ x - w718375 δ c) =
      (w718375 δ (x * c⁻¹) - w718375 δ x - w718375 δ c⁻¹) -
        (w718375 δ 1 - w718375 δ c - w718375 δ c⁻¹) + w718375 δ 1 := by
    rw [div_eq_mul_inv]; ring
  rw [e]
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ h1 h3) h4

theorem w934811 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {x y c : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hc : c ≠ 0) :
    w (w403562 D δ (x / c) (y / c) - w174095 D δ x y c) ≤
      max (w (v407895 D (x / c))) (w (v407895 D (y / c))) := by
  have e : w403562 D δ (x / c) (y / c) - w174095 D δ x y c =
      (w718375 δ (x / c) - (w718375 δ x - w718375 δ c)) * v407895 D (y / c) -
        (w718375 δ (y / c) - (w718375 δ y - w718375 δ c)) * v407895 D (x / c) := by
    rw [w843787 D δ h2 (div_ne_zero hx hc) (div_ne_zero hy hc), w174095,
      w330549 D hx hc, w330549 D hy hc]
    ring
  rw [e]
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul]
    refine le_max_of_le_right ?_
    calc _ ≤ 1 * w (v407895 D (y / c)) := mul_le_mul_left (w732480 w δ hδ h2 hx hc) _
      _ = _ := one_mul _
  · rw [map_mul]
    refine le_max_of_le_left ?_
    calc _ ≤ 1 * w (v407895 D (x / c)) := mul_le_mul_left (w732480 w δ hδ h2 hy hc) _
      _ = _ := one_mul _

theorem w630932 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (σ : Perm (Fin 4)) : w439130.w559789.w897359 D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  w727026 := by
    obtain ⟨i, j, h⟩ := hu.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w885001 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem w839911 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : f670928 D w (u ∘ σ) = f670928 D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [w885001]; rfl
  unfold f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem w093649 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ n746359 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem w054494 {a b c e : Γ} (h1 : a ≤ max b e) (h2 : b ≤ max c e) : a ≤ max c e :=
  h1.trans (max_le h2 (le_max_right _ _))

theorem w274679 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) {γ α m e : Γ}
    (h : γ ≤ max α m) (hm : w372128 w u m ≤ e) :
    w372128 w u γ ≤ max (w372128 w u α) e := by
  refine (w299542 w u h).trans ?_
  rw [(w299542 w u).map_max]
  exact max_le_max le_rfl hm

theorem w377452 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) {x y : Fin 4} (hxy : x ≠ y) :
    w372128 w u (w (v407895 D (u x / u y))) ≤ f670928 D w u := by
  have hN : n746359 w u ≠ 0 := fun h => hu 0 ((map_eq_zero w).mp
    (le_antisymm (h ▸ w093649 w u 0) zero_le))
  have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.2 ⟨hxy.symm, Finset.mem_univ y⟩
  have w220781 : w (∏ i ∈ (Finset.univ.erase x).erase y, u i) ≤ n746359 w u ^ 2 := by
    rw [map_prod]
    have hc : ((Finset.univ.erase x).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem (Finset.mem_univ x)]
      simp
    rw [← hc]
    exact Finset.prod_le_pow_card _ _ _ fun i _ => w093649 w u i
  have w728137 : ∏ i, u i = u x * (u y * ∏ i ∈ (Finset.univ.erase x).erase y, u i) := by
    rw [Finset.mul_prod_erase _ u hy, Finset.mul_prod_erase _ u (Finset.mem_univ x)]
  have h4 : n746359 w u ^ 4 = n746359 w u ^ 2 * n746359 w u ^ 2 := by rw [← pow_add]
  calc w372128 w u (w (v407895 D (u x / u y)))
      ≤ w (u x) * w (u y) * w (v407895 D (u x / u y)) ^ 7 * n746359 w u ^ 2 / (n746359 w u ^ 2 * n746359 w u ^ 2) := by
        unfold w372128
        rw [w728137, map_mul, map_mul, ← h4]
        refine div_le_div_of_nonneg_right ?_ zero_le
        calc w (u x) * (w (u y) * w (∏ i ∈ (Finset.univ.erase x).erase y, u i)) *
              w (v407895 D (u x / u y)) ^ 7
            ≤ w (u x) * (w (u y) * n746359 w u ^ 2) * w (v407895 D (u x / u y)) ^ 7 :=
              mul_le_mul_left (mul_le_mul_right (mul_le_mul_right w220781 _) _) _
          _ = _ := by ac_rfl
    _ = pp D w u x y := by
        rw [mul_div_mul_right _ _ (pow_ne_zero 2 hN)]
        unfold pp
        rw [map_mul, map_mul, map_pow]
    _ ≤ f670928 D w u :=
        Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (x, y))

theorem w362620 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    w648164 D w δ (u ∘ σ) =
      w372128 w u (w (w403562 D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)))) := by
  unfold w648164 w372128
  rw [w885001, map_mul, map_pow]
  have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
  rw [hp]
  rfl

theorem w183117 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) {x y c : Fin 4} (hxc : x ≠ c) (hyc : y ≠ c) :
    w372128 w u (w (w403562 D δ (u x / u c) (u y / u c))) ≤
        max (w372128 w u (w (w174095 D δ (u x) (u y) (u c)))) (f670928 D w u) ∧
      w372128 w u (w (w174095 D δ (u x) (u y) (u c))) ≤
        max (w372128 w u (w (w403562 D δ (u x / u c) (u y / u c)))) (f670928 D w u) := by
  have h := w934811 D w δ hδ h2 (hu x) (hu y) (hu c)
  have hm : w372128 w u (max (w (v407895 D (u x / u c))) (w (v407895 D (u y / u c)))) ≤ f670928 D w u := by
    rw [(w299542 w u).map_max]
    exact max_le (w377452 D w u hu hxc) (w377452 D w u hu hyc)
  constructor
  · refine w274679 w u ?_ hm
    have e : w403562 D δ (u x / u c) (u y / u c) = w174095 D δ (u x) (u y) (u c) +
        (w403562 D δ (u x / u c) (u y / u c) - w174095 D δ (u x) (u y) (u c)) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le_max le_rfl h)
  · refine w274679 w u ?_ hm
    have e : w174095 D δ (u x) (u y) (u c) = w403562 D δ (u x / u c) (u y / u c) -
        (w403562 D δ (u x / u c) (u y / u c) - w174095 D δ (u x) (u y) (u c)) := by ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le_max le_rfl h)

theorem w813033 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (hK : v870906) (D : Derivation K F F) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u)
    (w : Valuation F Γ) (δ q : F → F) (w258490 : w 2 < 1) (hδ : v090508 2 w δ) (hq : w702175 w δ q)
    (h2 : (2 : F) ≠ 0) (σ : Perm (Fin 4)) {a e c : Fin 4} (ha : σ 0 = a) (h1 : σ 1 = 0)
    (he : σ 2 = e) (hc : σ 3 = c) (hu0 : w (u 0) = n746359 w u) (huc : w (u c) = n746359 w u) :
    w372128 w u (w (w174095 D δ (u 0) (u e) (u c))) ≤
      max (w372128 w u (w (w174095 D δ (u a) (u e) (u c)))) (f670928 D w u) := by
  have hc3 : w ((u ∘ σ) 3) = n746359 w (u ∘ σ) := by
    rw [w885001]
    show w (u (σ 3)) = _
    rw [hc]
    exact huc
  have hk := (hK K F D (u ∘ σ) (w630932 hu σ) w δ q w258490 hδ hq hc3).1
  simp only [Function.comp_apply, ha, h1, he, hc] at hk
  have w713276 := hu.ne
  have hac : a ≠ c := by rw [← ha, ← hc]; exact σ.injective.ne (by decide)
  have w682459 : e ≠ c := by rw [← he, ← hc]; exact σ.injective.ne (by decide)
  have w501297 : (0 : Fin 4) ≠ c := by rw [← h1, ← hc]; exact σ.injective.ne (by decide)
  have hA := w934811 D w δ hδ h2 (w713276 0) (w713276 e) (w713276 c)
  have hB := w934811 D w δ hδ h2 (w713276 a) (w713276 e) (w713276 c)
  have e1 : u 0 * w174095 D δ (u 0) (u e) (u c) =
      (u 0 * w403562 D δ (u 0 / u c) (u e / u c) + u a * w403562 D δ (u a / u c) (u e / u c)) -
        u a * w174095 D δ (u a) (u e) (u c) -
        u a * (w403562 D δ (u a / u c) (u e / u c) - w174095 D δ (u a) (u e) (u c)) -
        u 0 * (w403562 D δ (u 0 / u c) (u e / u c) - w174095 D δ (u 0) (u e) (u c)) := by ring
  have hN : n746359 w u ≠ 0 := by rw [← hu0]; exact (map_ne_zero w).mpr (w713276 0)
  have w960052 : w (u a) ≤ n746359 w u := w093649 w u a
  have key : n746359 w u * w (w174095 D δ (u 0) (u e) (u c)) ≤
      n746359 w u * max (w (w174095 D δ (u a) (u e) (u c)))
        (max (max (w (v407895 D (u 0 / u c))) (w (v407895 D (u e / u c)))) (w (v407895 D (u a / u c)))) := by
    rw [← hu0, ← map_mul, e1, hu0]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · refine hk.trans ?_
      rw [map_mul, huc]
      exact mul_le_mul_right (le_max_of_le_right (le_max_of_le_left (le_max_right _ _))) _
    · rw [map_mul]
      exact (mul_le_mul_left w960052 _).trans (mul_le_mul_right (le_max_left _ _) _)
    · rw [map_mul]
      refine (mul_le_mul_left w960052 _).trans (mul_le_mul_right ?_ _)
      refine hB.trans (max_le ?_ ?_)
      · exact le_max_of_le_right (le_max_right _ _)
      · exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
    · rw [map_mul, hu0]
      exact mul_le_mul_right (hA.trans (le_max_of_le_right (le_max_left _ _))) _
  have w415429 := (mul_le_mul_iff_of_pos_left (zero_lt_iff.mpr hN)).mp key
  refine w274679 w u w415429 ?_
  rw [(w299542 w u).map_max, (w299542 w u).map_max]
  exact max_le (max_le (w377452 D w u w713276 w501297) (w377452 D w u w713276 w682459))
    (w377452 D w u w713276 hac)

theorem w431802 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (x y c : F) : w174095 D δ y c x = w174095 D δ x y c := by
  unfold w174095; ring

theorem w856939 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (hu0 : w (u 0) = n746359 w u) :
    ∃ c, c ≠ 0 ∧ w (u c) = n746359 w u := by
  by_contra hcon
  push_neg at hcon
  have hlt : ∀ c, c ≠ 0 → w (u c) < n746359 w u :=
    fun c hc => lt_of_le_of_ne (w093649 w u c) (hcon c hc)
  have hs := hu.eq
  rw [Fin.sum_univ_four] at hs
  have e : u 0 = -(u 1 + u 2 + u 3) := by linear_combination hs
  have h' : w (u 0) < n746359 w u := by
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (hlt 1 (by decide)) (hlt 2 (by decide)))
      (hlt 3 (by decide))
  exact h'.ne hu0

theorem w786825 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) {e : Γ}
    {P X Y Z : F} (h : P = X + Y + Z) (hP : w372128 w u (w P) ≤ e)
    (hX : w372128 w u (w X) ≤ e) (hY : w372128 w u (w Y) ≤ e) :
    w372128 w u (w Z) ≤ e := by
  have w337609 : Z = P - X - Y := by rw [h]; ring
  have hw : w Z ≤ max (max (w P) (w X)) (w Y) := by
    rw [w337609]
    exact (Valuation.map_sub _ _ _).trans (max_le_max (Valuation.map_sub _ _ _) le_rfl)
  refine (w299542 w u hw).trans ?_
  rw [(w299542 w u).map_max, (w299542 w u).map_max]
  exact max_le (max_le hP hX) hY

theorem w965728 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (hK : v870906) (D : Derivation K F F) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u)
    (w : Valuation F Γ) (δ q : F → F) (w258490 : w 2 < 1) (hδ : v090508 2 w δ) (hq : w702175 w δ q)
    (h2 : (2 : F) ≠ 0) (hu0 : w (u 0) = n746359 w u) :
    w372128 w u (w (w174095 D δ (u 0) (u 2) (u 3))) ≤
        max (w372128 w u (w (w174095 D δ (u 1) (u 2) (u 3)))) (f670928 D w u) ∧
      w372128 w u (w (w174095 D δ (u 1) (u 0) (u 3))) ≤
        max (w372128 w u (w (w174095 D δ (u 1) (u 2) (u 3)))) (f670928 D w u) ∧
      w372128 w u (w (w174095 D δ (u 1) (u 2) (u 0))) ≤
        max (w372128 w u (w (w174095 D δ (u 1) (u 2) (u 3)))) (f670928 D w u) := by
  have hsum : w174095 D δ (u 1) (u 2) (u 3) = w174095 D δ (u 0) (u 2) (u 3) +
      w174095 D δ (u 1) (u 0) (u 3) + w174095 D δ (u 1) (u 2) (u 0) := by
    unfold w174095; ring
  have hP : w372128 w u (w (w174095 D δ (u 1) (u 2) (u 3))) ≤
      max (w372128 w u (w (w174095 D δ (u 1) (u 2) (u 3)))) (f670928 D w u) :=
    le_max_left _ _
  obtain ⟨c, hc0, huc⟩ := w856939 w u hu hu0
  fin_cases c
  · exact absurd rfl hc0
  · have w475049 := w813033 hK D u hu w δ q w258490 hδ hq h2
      (Equiv.ofBijective ![2, 0, 3, 1] (by decide)) (a := 2) (e := 3) (c := 1)
      rfl rfl rfl rfl hu0 huc
    have w303567 := w813033 hK D u hu w δ q w258490 hδ hq h2
      (Equiv.ofBijective ![3, 0, 2, 1] (by decide)) (a := 3) (e := 2) (c := 1)
      rfl rfl rfl rfl hu0 huc
    have e1 : w174095 D δ (u 0) (u 3) (u 1) = w174095 D δ (u 1) (u 0) (u 3) := by
      unfold w174095; ring
    have e2 : w174095 D δ (u 2) (u 3) (u 1) = w174095 D δ (u 1) (u 2) (u 3) := by
      unfold w174095; ring
    have w694113 : w174095 D δ (u 0) (u 2) (u 1) = - w174095 D δ (u 1) (u 2) (u 0) := by
      unfold w174095; ring
    have w033666 : w174095 D δ (u 3) (u 2) (u 1) = - w174095 D δ (u 1) (u 2) (u 3) := by
      unfold w174095; ring
    rw [e1, e2] at w475049
    rw [w694113, w033666] at w303567
    simp only [Valuation.map_neg] at w303567
    exact ⟨w786825 w u (by linear_combination hsum) hP w475049 w303567, w475049, w303567⟩
  · have w456038 := w813033 hK D u hu w δ q w258490 hδ hq h2
      (Equiv.ofBijective ![1, 0, 3, 2] (by decide)) (a := 1) (e := 3) (c := 2)
      rfl rfl rfl rfl hu0 huc
    have w303567 := w813033 hK D u hu w δ q w258490 hδ hq h2
      (Equiv.ofBijective ![3, 0, 1, 2] (by decide)) (a := 3) (e := 1) (c := 2)
      rfl rfl rfl rfl hu0 huc
    have e1 : w174095 D δ (u 0) (u 3) (u 2) = - w174095 D δ (u 0) (u 2) (u 3) := by
      unfold w174095; ring
    have e2 : w174095 D δ (u 1) (u 3) (u 2) = - w174095 D δ (u 1) (u 2) (u 3) := by
      unfold w174095; ring
    have w694113 : w174095 D δ (u 0) (u 1) (u 2) = w174095 D δ (u 1) (u 2) (u 0) := by
      unfold w174095; ring
    have w033666 : w174095 D δ (u 3) (u 1) (u 2) = w174095 D δ (u 1) (u 2) (u 3) := by
      unfold w174095; ring
    rw [e1, e2] at w456038
    rw [w694113, w033666] at w303567
    simp only [Valuation.map_neg] at w456038
    exact ⟨w456038, w786825 w u (by linear_combination hsum) hP w456038 w303567, w303567⟩
  · have w456038 := w813033 hK D u hu w δ q w258490 hδ hq h2
      (Equiv.ofBijective ![1, 0, 2, 3] (by decide)) (a := 1) (e := 2) (c := 3)
      rfl rfl rfl rfl hu0 huc
    have w475049 := w813033 hK D u hu w δ q w258490 hδ hq h2
      (Equiv.ofBijective ![2, 0, 1, 3] (by decide)) (a := 2) (e := 1) (c := 3)
      rfl rfl rfl rfl hu0 huc
    have e1 : w174095 D δ (u 0) (u 1) (u 3) = - w174095 D δ (u 1) (u 0) (u 3) := by
      unfold w174095; ring
    have e2 : w174095 D δ (u 2) (u 1) (u 3) = - w174095 D δ (u 1) (u 2) (u 3) := by
      unfold w174095; ring
    rw [e1, e2] at w475049
    simp only [Valuation.map_neg] at w475049
    exact ⟨w456038, w475049, w786825 w u (by linear_combination hsum) hP w456038 w475049⟩

theorem w499066 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (hK : v870906) (D : Derivation K F F) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u)
    (w : Valuation F Γ) (δ q : F → F) (w258490 : w 2 < 1) (hδ : v090508 2 w δ) (hq : w702175 w δ q)
    (h2 : (2 : F) ≠ 0) (hu0 : w (u 0) = n746359 w u) (i : Fin 3) :
    max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) =
      max (f670928 D w u) (w648164 D w δ (w694462 i u)) := by
  obtain ⟨p1, p2, w042049⟩ := w965728 hK D u hu w δ q w258490 hδ hq h2 hu0
  have w713276 := hu.ne
  set B := w372128 w u (w (w174095 D δ (u 1) (u 2) (u 3))) with w332491
  set E := f670928 D w u
  have w513829 : w648164 D w δ (w694462 i u) ≤ max B E ∧ B ≤ max (w648164 D w δ (w694462 i u)) E := by
    have ht : w694462 i u = u ∘ Equiv.swap 1 i.succ := rfl
    rw [ht, w362620]
    fin_cases i
    · have e1 : (Equiv.swap (1 : Fin 4) 1) 1 = 1 := rfl
      have e2 : (Equiv.swap (1 : Fin 4) 1) 2 = 2 := rfl
      have w694113 : (Equiv.swap (1 : Fin 4) 1) 3 = 3 := rfl
      show w372128 w u (w (w403562 D δ (u ((Equiv.swap (1 : Fin 4) 1) 1) /
          u ((Equiv.swap (1 : Fin 4) 1) 3))
        (u ((Equiv.swap (1 : Fin 4) 1) 2) / u ((Equiv.swap (1 : Fin 4) 1) 3)))) ≤ max B E ∧ _
      rw [e1, e2, w694113]
      have := w183117 D w δ hδ h2 u w713276 (x := 1) (y := 2) (c := 3) (by decide) (by decide)
      exact this
    · have e1 : (Equiv.swap (1 : Fin 4) 2) 1 = 2 := rfl
      have e2 : (Equiv.swap (1 : Fin 4) 2) 2 = 1 := rfl
      have w694113 : (Equiv.swap (1 : Fin 4) 2) 3 = 3 := rfl
      show w372128 w u (w (w403562 D δ (u ((Equiv.swap (1 : Fin 4) 2) 1) /
          u ((Equiv.swap (1 : Fin 4) 2) 3))
        (u ((Equiv.swap (1 : Fin 4) 2) 2) / u ((Equiv.swap (1 : Fin 4) 2) 3)))) ≤ max B E ∧ _
      rw [e1, e2, w694113]
      have := w183117 D w δ hδ h2 u w713276 (x := 2) (y := 1) (c := 3) (by decide) (by decide)
      have e : w174095 D δ (u 2) (u 1) (u 3) = - w174095 D δ (u 1) (u 2) (u 3) := by
        unfold w174095; ring
      rw [e, Valuation.map_neg] at this
      exact this
    · have e1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := rfl
      have e2 : (Equiv.swap (1 : Fin 4) 3) 2 = 2 := rfl
      have w694113 : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := rfl
      show w372128 w u (w (w403562 D δ (u ((Equiv.swap (1 : Fin 4) 3) 1) /
          u ((Equiv.swap (1 : Fin 4) 3) 3))
        (u ((Equiv.swap (1 : Fin 4) 3) 2) / u ((Equiv.swap (1 : Fin 4) 3) 3)))) ≤ max B E ∧ _
      rw [e1, e2, w694113]
      have := w183117 D w δ hδ h2 u w713276 (x := 3) (y := 2) (c := 1) (by decide) (by decide)
      have e : w174095 D δ (u 3) (u 2) (u 1) = - w174095 D δ (u 1) (u 2) (u 3) := by
        unfold w174095; ring
      rw [e, Valuation.map_neg] at this
      exact this
  have hT : ∀ k, w648164 D w δ (u ∘ Equiv.swap 0 k) ≤ max B E := by
    intro k
    rw [w362620]
    fin_cases k
    · have e1 : (Equiv.swap (0 : Fin 4) 0) 1 = 1 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 0) 2 = 2 := rfl
      have w694113 : (Equiv.swap (0 : Fin 4) 0) 3 = 3 := rfl
      show w372128 w u (w (w403562 D δ (u ((Equiv.swap (0 : Fin 4) 0) 1) /
          u ((Equiv.swap (0 : Fin 4) 0) 3))
        (u ((Equiv.swap (0 : Fin 4) 0) 2) / u ((Equiv.swap (0 : Fin 4) 0) 3)))) ≤ max B E
      rw [e1, e2, w694113]
      exact (w183117 D w δ hδ h2 u w713276 (x := 1) (y := 2) (c := 3) (by decide) (by decide)).1
    · have e1 : (Equiv.swap (0 : Fin 4) 1) 1 = 0 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := rfl
      have w694113 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := rfl
      show w372128 w u (w (w403562 D δ (u ((Equiv.swap (0 : Fin 4) 1) 1) /
          u ((Equiv.swap (0 : Fin 4) 1) 3))
        (u ((Equiv.swap (0 : Fin 4) 1) 2) / u ((Equiv.swap (0 : Fin 4) 1) 3)))) ≤ max B E
      rw [e1, e2, w694113]
      exact w054494
        (w183117 D w δ hδ h2 u w713276 (x := 0) (y := 2) (c := 3) (by decide) (by decide)).1 p1
    · have e1 : (Equiv.swap (0 : Fin 4) 2) 1 = 1 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 2) 2 = 0 := rfl
      have w694113 : (Equiv.swap (0 : Fin 4) 2) 3 = 3 := rfl
      show w372128 w u (w (w403562 D δ (u ((Equiv.swap (0 : Fin 4) 2) 1) /
          u ((Equiv.swap (0 : Fin 4) 2) 3))
        (u ((Equiv.swap (0 : Fin 4) 2) 2) / u ((Equiv.swap (0 : Fin 4) 2) 3)))) ≤ max B E
      rw [e1, e2, w694113]
      exact w054494
        (w183117 D w δ hδ h2 u w713276 (x := 1) (y := 0) (c := 3) (by decide) (by decide)).1 p2
    · have e1 : (Equiv.swap (0 : Fin 4) 3) 1 = 1 := rfl
      have e2 : (Equiv.swap (0 : Fin 4) 3) 2 = 2 := rfl
      have w694113 : (Equiv.swap (0 : Fin 4) 3) 3 = 0 := rfl
      show w372128 w u (w (w403562 D δ (u ((Equiv.swap (0 : Fin 4) 3) 1) /
          u ((Equiv.swap (0 : Fin 4) 3) 3))
        (u ((Equiv.swap (0 : Fin 4) 3) 2) / u ((Equiv.swap (0 : Fin 4) 3) 3)))) ≤ max B E
      rw [e1, e2, w694113]
      exact w054494
        (w183117 D w δ hδ h2 u w713276 (x := 1) (y := 2) (c := 0) (by decide) (by decide)).1 w042049
  have w404670 : B ≤ max (w648164 D w δ (u ∘ Equiv.swap 0 0)) E := by
    rw [w362620]
    have e1 : (Equiv.swap (0 : Fin 4) 0) 1 = 1 := rfl
    have e2 : (Equiv.swap (0 : Fin 4) 0) 2 = 2 := rfl
    have w694113 : (Equiv.swap (0 : Fin 4) 0) 3 = 3 := rfl
    show B ≤ max (w372128 w u (w (w403562 D δ (u ((Equiv.swap (0 : Fin 4) 0) 1) /
        u ((Equiv.swap (0 : Fin 4) 0) 3))
      (u ((Equiv.swap (0 : Fin 4) 0) 2) / u ((Equiv.swap (0 : Fin 4) 0) 3))))) E
    rw [e1, e2, w694113]
    exact (w183117 D w δ hδ h2 u w713276 (x := 1) (y := 2) (c := 3) (by decide) (by decide)).2
  apply le_antisymm
  · refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    rw [max_comm]
    exact w054494 (hT k) w513829.2
  · refine max_le (le_max_left _ _) ?_
    have h1 := w054494 w513829.1 w404670
    refine h1.trans (max_le ?_ (le_max_left _ _))
    exact le_max_of_le_right (Finset.le_sup (f := fun k => w648164 D w δ (u ∘ Equiv.swap 0 k))
      (Finset.mem_univ 0))

theorem w653054 {a b a' b' : Γ} (h : (a = 0 ↔ a' = 0) ∧ w553964 a = w553964 a')
    (h' : (b = 0 ↔ b' = 0) ∧ w553964 b = w553964 b') :
    (a / b = 0 ↔ a' / b' = 0) ∧ w553964 (a / b) = w553964 (a' / b') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact w019191 h (w093120 h')

theorem w673150 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (g : F) :
    (S.w d g = 0 ↔ S.w579066 g = 0) ∧ w553964 (S.w d g) = w553964 (S.w579066 g) :=
  ⟨by simp only [map_eq_zero], S.size d g⟩

theorem w060873 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : v895175 2 K F D) (d : S.Dir) (u : Fin 4 → F) :
    ((f670928 D (S.w d) u = 0 ↔ f670928 D S.w579066 u = 0) ∧ w553964 (f670928 D (S.w d) u) = w553964 (f670928 D S.w579066 u)) ∧
      ((o153732 D (S.w d) u = 0 ↔ o153732 D S.w579066 u = 0) ∧ w553964 (o153732 D (S.w d) u) = w553964 (o153732 D S.w579066 u)) := by
  have hA : (n746359 (S.w d) u = 0 ↔ n746359 S.w579066 u = 0) ∧ w553964 (n746359 (S.w d) u) = w553964 (n746359 S.w579066 u) :=
    w868589 _ _ _ fun i => w673150 S d (u i)
  have hp : ∀ i j, (pp D (S.w d) u i j = 0 ↔ pp D S.w579066 u i j = 0) ∧
      w553964 (pp D (S.w d) u i j) = w553964 (pp D S.w579066 u i j) := by
    intro i j
    unfold pp
    exact w653054 (w673150 S d _) (w508962 hA 2)
  unfold f670928 o153732
  exact ⟨w868589 _ _ _ fun c => hp c.1 c.2, w683397 (hp 0 1) (hp 2 3)⟩

theorem w323367 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) : o153732 D w u ≤ f670928 D w u := by
  unfold o153732
  exact max_le
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (0, 1)))
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (2, 3)))

theorem w470846 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) : f670928 D w u ≠ 0 := by
  obtain ⟨a, b, hab⟩ := hu.w727026
  have w713276 := hu.ne
  have hN : n746359 w u ≠ 0 := fun h => w713276 0 ((map_eq_zero w).mp
    (le_antisymm (h ▸ w093649 w u 0) zero_le))
  intro h
  have hle : pp D w u a b ≤ f670928 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (a, b))
  rw [h] at hle
  have h0 : pp D w u a b = 0 := le_antisymm hle zero_le
  unfold pp at h0
  rcases div_eq_zero_iff.mp h0 with h1 | h1
  · rw [map_eq_zero] at h1
    have hom : v407895 D (u a / u b) ≠ 0 := div_ne_zero hab (div_ne_zero (w713276 a) (w713276 b))
    exact mul_ne_zero (mul_ne_zero (w713276 a) (w713276 b)) (pow_ne_zero 7 hom) h1
  · exact pow_ne_zero 2 hN h1

theorem w612635 (hA : w851393) (hS : v652425) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (S : v895175 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (w190203 : w702175 S.w579066 S.δ0 q0)
    (hq : ∀ d, w702175 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (i : Fin 3) (hi : o153732 D (S.w d) (w694462 i u) < f670928 D (S.w d) u) (h0 : ¬ w381277 D S.w579066 u) (hN : ¬ w623087 D (S.w d) (w694462 i u))
    (hd : S.w d (w694462 i u 0) = n746359 (S.w d) (w694462 i u)) :
    w553964 (w450672 D (S.w d) (S.δ d) (w694462 i u)) = w553964 (w492462 D S.w579066 S.δ0 u) := by
  classical
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hK : v870906 := hA.2.2.1
  have w713276 := hu.ne
  have w823652 : S.w579066 2 < 1 := by simpa using S.small
  have w961853 : w694462 i u 0 = u 0 := by
    show u (Equiv.swap 1 i.succ 0) = u 0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm]
  have w822471 : ∀ w : Valuation F Γ, f670928 D w (w694462 i u) = f670928 D w u :=
    fun w => w839911 D w u _
  have w590860 : ∀ w : Valuation F Γ, n746359 w (w694462 i u) = n746359 w u := fun w => w885001 w u _
  have hd' : S.w d (u 0) = n746359 (S.w d) u := by rw [← w590860, ← hd, w961853]
  have hu0 : S.w579066 (u 0) = n746359 S.w579066 u := by
    apply le_antisymm (w093649 _ u 0)
    refine Finset.sup_le fun j _ => ?_
    have hj : S.w d (u j) ≤ S.w d (u 0) := (w093649 _ u j).trans hd'.ge
    have hl := w883313 ((_root_.map_ne_zero _).mpr (w713276 j)) hj
    rw [S.size, S.size] at hl
    exact w419123 ((_root_.map_ne_zero _).mpr (w713276 j))
      ((_root_.map_ne_zero _).mpr (w713276 0))
      (S.w342915 _) (S.w342915 _) hl
  have hP := w499066 hK D u hu S.w579066 S.δ0 q0 w823652 S.w121116 w190203 h2 hu0 i
  have w181890 : w492462 D S.w579066 S.δ0 u =
      max (f670928 D S.w579066 (w694462 i u)) (w648164 D S.w579066 S.δ0 (w694462 i u)) ^ 14 := by
    unfold w492462
    rw [dif_neg h0, hP, w822471]
  have w401429 : w439130.w559789.w897359 D (w694462 i u) := w630932 hu _
  have w076856 : f670928 D S.w579066 (w694462 i u) ≠ 0 := w470846 D S.w579066 _ w401429
  have w187728 : o153732 D S.w579066 (w694462 i u) = f670928 D S.w579066 (w694462 i u) := by
    refine le_antisymm (w323367 D _ _) ?_
    rw [w822471]
    exact not_lt.mp fun h => h0 ⟨i, h⟩
  obtain ⟨w748464, hNe⟩ := w060873 D S d (w694462 i u)
  have w426862 : f670928 D (S.w d) (w694462 i u) ≠ 0 := fun h => w076856 (w748464.1.mp h)
  have w070265 : o153732 D (S.w d) (w694462 i u) ≠ 0 := fun h => w076856 (w187728 ▸ hNe.1.mp h)
  have w107672 : w553964 (o153732 D (S.w d) (w694462 i u)) = w553964 (f670928 D (S.w d) (w694462 i u)) := by
    rw [hNe.2, w748464.2, w187728]
  have hC := w675388 K F D S d (w694462 i u)
  have hjs : w541482 D (S.w d) (S.δ d) (w694462 i u) = w648164 D (S.w d) (S.δ d) (w694462 i u) := by
    unfold w541482
    rw [if_neg hN, if_pos hd]
  set v := w694462 i u with w826706
  set E := f670928 D (S.w d) v with w730890
  set J := w648164 D (S.w d) (S.δ d) v with w094489
  set M := max E J with w357003
  set s := v081207 (S.w d) v with w039754
  have w606045 : n746359 (S.w d) v ≠ 0 := by
    rw [w590860, ← hd']; exact (_root_.map_ne_zero _).mpr (w713276 0)
  have hs1 : s ≤ 1 := by
    rw [w039754, v081207, div_le_one₀ (zero_lt_iff.mpr w606045)]
    exact min_le_left _ _ |>.trans (max_le (w093649 _ v 0) (w093649 _ v 1))
  have hs0 : s ≠ 0 := by
    rw [w039754, v081207]
    refine div_ne_zero ?_ w606045
    refine ne_of_gt (lt_min ?_ ?_)
    · exact lt_max_of_lt_left (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr (w401429.ne 0)))
    · exact lt_max_of_lt_left (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr (w401429.ne 2)))
  have hx : S.w d (v 0 + v 1) / n746359 (S.w d) v ≤ s := by
    rw [w039754, v081207]
    refine div_le_div_of_nonneg_right (le_min (Valuation.map_add _ _ _) ?_) zero_le
    have hs := w401429.eq
    rw [Fin.sum_univ_four] at hs
    have e : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hs
    rw [e, Valuation.map_neg]
    exact Valuation.map_add _ _ _
  have w802460 : E ≤ M := le_max_left _ _
  have w112325 : J ≤ M := le_max_right _ _
  have w974735 : w450672 D (S.w d) (S.δ d) v ≤ M ^ 14 := by
    unfold w450672
    rw [hjs]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · calc (f670928 D (S.w d) v * o153732 D (S.w d) v) ^ 7 ≤ (M * M) ^ 7 :=
            pow_le_pow_left' (mul_le_mul' w802460 ((w323367 D _ v).trans w802460)) 7
        _ = M ^ 14 := by rw [← pow_two, ← pow_mul]
    · have h1 : (S.w d (v 0 + v 1) / n746359 (S.w d) v) ^ 7 ≤ s ^ 5 := by
        calc (S.w d (v 0 + v 1) / n746359 (S.w d) v) ^ 7 ≤ s ^ 7 := pow_le_pow_left' hx 7
          _ = s ^ 5 * s ^ 2 := by rw [← pow_add]
          _ ≤ s ^ 5 := mul_le_of_le_one_right' (pow_le_one' hs1 2)
      have h2' : (S.w d (v 0 + v 1) / n746359 (S.w d) v) ^ 7 * E ^ 2 / s ^ 5 ≤ M ^ 2 := by
        rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 5 hs0)), mul_comm (M ^ 2)]
        exact mul_le_mul' h1 (pow_le_pow_left' w802460 2)
      calc ((S.w d (v 0 + v 1) / n746359 (S.w d) v) ^ 7 * f670928 D (S.w d) v ^ 2 / s ^ 5) ^ 7
          ≤ (M ^ 2) ^ 7 := pow_le_pow_left' h2' 7
        _ = M ^ 14 := by rw [← pow_mul]
    · calc (s * f670928 D (S.w d) v) ^ 6 * J ^ 8 ≤ M ^ 6 * M ^ 8 :=
            mul_le_mul' (pow_le_pow_left' ((mul_le_of_le_one_left' hs1).trans w802460) 6)
              (pow_le_pow_left' w112325 8)
        _ = M ^ 14 := by rw [← pow_add]
    · exact pow_le_pow_left' w112325 14
  have w823851 : (E * o153732 D (S.w d) v) ^ 7 ≤ w450672 D (S.w d) (S.δ d) v := by
    unfold w450672
    exact le_max_of_le_left (le_max_left _ _)
  have w744491 : J ^ 14 ≤ w450672 D (S.w d) (S.δ d) v := by
    unfold w450672
    rw [hjs]
    exact le_max_of_le_right (le_max_right _ _)
  have w530810 : E * o153732 D (S.w d) v ≠ 0 := mul_ne_zero w426862 w070265
  have w333658 : w450672 D (S.w d) (S.δ d) v ≠ 0 := fun h =>
    pow_ne_zero 7 w530810 (le_antisymm (h ▸ w823851) zero_le)
  have w646646 : M ≠ 0 := fun h => w426862 (le_antisymm (h ▸ w802460) zero_le)
  have w699649 : w553964 (w450672 D (S.w d) (S.δ d) v) = 14 * w553964 M := by
    have hu1 := w883313 w333658 w974735
    have w239942 := w883313 (pow_ne_zero 7 w530810) w823851
    rw [w029258 w646646] at hu1
    rw [w029258 w530810, w726346 w426862 w070265, w107672] at w239942
    push_cast at hu1 w239942
    by_cases w513829 : J = 0
    · have w601432 : M = E := by rw [w357003, w513829]; exact max_eq_left zero_le
      rw [w601432] at hu1 ⊢
      linarith
    · have w667311 := w883313 (pow_ne_zero 14 w513829) w744491
      rw [w029258 w513829] at w667311
      push_cast at w667311
      rw [w357003, w323428 w426862 w513829] at hu1 ⊢
      rcases le_total (w553964 E) (w553964 J) with h | h
      · rw [max_eq_right h] at hu1 ⊢; linarith
      · rw [max_eq_left h] at hu1 ⊢; linarith
  have w839736 : max (f670928 D S.w579066 v) (w648164 D S.w579066 S.δ0 v) ≠ 0 := fun h =>
    w076856 (le_antisymm (h ▸ le_max_left _ _) zero_le)
  rw [w699649, w181890, w029258 w839736, ← hC]
  push_cast
  ring


def w173431 (r : ℝ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

def w222218 (γ : Γ) : Γ := if γ = 0 then 0 else w173431 (w553964 γ)

theorem w467109 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    w553964 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [w553964]

theorem w297294 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    w875373 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [w875373]

theorem w750486 (r : ℝ) : w553964 (w173431 r) = r := by
  simp [w173431, w467109]

theorem w806137 (r : ℝ) : w173431 r ≠ 0 := by
  simp [w173431]

theorem w586961 (r s : ℝ) :
    w173431 (r + s) = w173431 r * w173431 s := by
  simp only [w173431, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2

theorem w993402 {r s : ℝ} (h : r ≤ s) : w173431 r ≤ w173431 s := by
  simp only [w173431, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rcases h.lt_or_eq with h | h
  · exact (Prod.Lex.lt_iff.2 (Or.inl (by simpa using h))).le
  · subst h; exact le_rfl

theorem w092325 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a * b) = w553964 a + w553964 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  rw [← WithZero.coe_mul]
  simp only [w467109, toAdd_mul]
  rfl

theorem w232452 {a b : Γ} (ha : a ≠ 0) (h : a ≤ b) : w553964 a ≤ w553964 b := by
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha) h)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [w467109]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le] at h
  rcases Prod.Lex.le_iff.1 h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem w358526 {a : Γ} (ha : a ≠ 0) (h0 : w875373 a = 0) : a = w173431 (w553964 a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  rw [w297294] at h0
  simp only [w173431, w467109, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  simp only [toAdd_ofAdd, ofLex_toLex]
  ext
  · rfl
  · simp; omega

theorem w873114 : w222218 0 = 0 := by simp [w222218]

theorem w007092 {a : Γ} (ha : a ≠ 0) : w222218 a = w173431 (w553964 a) := by
  simp [w222218, ha]

theorem w472546 (a : Γ) : w553964 (w222218 a) = w553964 a := by
  by_cases ha : a = 0
  · simp [ha, w873114]
  · rw [w007092 ha, w750486]

theorem w059338 {a : Γ} (h0 : w875373 a = 0) : w222218 a = a := by
  by_cases ha : a = 0
  · simp [ha, w873114]
  · rw [w007092 ha, ← w358526 ha h0]

def w881929 : Γ →*₀ Γ where
  toFun := w222218
  map_zero' := w873114
  map_one' := by
    rw [w007092 one_ne_zero]
    have : w553964 (1 : Γ) = 0 := by
      have h := w092325 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
      rw [one_mul] at h; linarith
    rw [this]; rfl
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha, w873114]
    by_cases hb : b = 0
    · simp [hb, w873114]
    rw [w007092 ha, w007092 hb, w007092 (mul_ne_zero ha hb),
      w092325 ha hb, w586961]

theorem w650223 (a : Γ) : w881929 a = w222218 a := rfl

theorem w366540 : Monotone w222218 := by
  intro a b h
  by_cases ha : a = 0
  · simp [ha, w873114]
  have hb : b ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha) h)
  rw [w007092 ha, w007092 hb]
  exact w993402 (w232452 ha h)

theorem w434205 (a b : Γ) :
    w222218 (max a b) = max (w222218 a) (w222218 b) :=
  w366540.map_max

theorem w848389 (a b : Γ) :
    w222218 (min a b) = min (w222218 a) (w222218 b) :=
  w366540.map_min

theorem w990553 (a b : Γ) :
    w222218 (a / b) = w222218 a / w222218 b :=
  map_div₀ w881929 a b

theorem w268812 (a b : Γ) :
    w222218 (a * b) = w222218 a * w222218 b :=
  map_mul w881929 a b

theorem w224945 (a : Γ) (n : ℕ) : w222218 (a ^ n) = w222218 a ^ n :=
  map_pow w881929 a n

theorem w627511 {ι : Type} (s : Finset ι) (f : ι → Γ) :
    w222218 (s.sup f) = s.sup fun i => w222218 (f i) :=
  Finset.apply_sup_eq_sup_comp_of_linearOrder _ w366540 (by
    show w222218 ⊥ = ⊥
    exact w873114)

theorem w429192 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : w553964 a = w553964 b) :
    w222218 a = w222218 b := by
  rw [w007092 ha, w007092 hb, h]

theorem w706171 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (g : F) : w222218 (S.w d g) = S.w579066 g := by
  by_cases hg : g = 0
  · simp [hg, w873114]
  have h1 : S.w d g ≠ 0 := by simpa using hg
  have h2 : S.w579066 g ≠ 0 := by simpa using hg
  rw [w007092 h1, S.size d g, ← w358526 h2 (S.w342915 g)]

theorem w332896 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (g : F) : w222218 (S.w579066 g) = S.w579066 g :=
  w059338 (S.w342915 g)

theorem w650051 {F : Type} [Field F] {w' w : Valuation F Γ}
    (hw : ∀ g, w222218 (w' g) = w g) (v : Fin 4 → F) : w222218 (n746359 w' v) = n746359 w v := by
  unfold n746359; rw [w627511]; simp only [hw]

theorem w192700 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, w222218 (w' g) = w g) (v : Fin 4 → F) (i j : Fin 4) :
    w222218 (pp D w' v i j) = pp D w v i j := by
  unfold pp; rw [w990553, w224945, hw, w650051 hw]

theorem w152579 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, w222218 (w' g) = w g) (v : Fin 4 → F) :
    w222218 (f670928 D w' v) = f670928 D w v := by
  unfold f670928; rw [w627511]; simp only [w192700 D hw]

theorem w965631 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, w222218 (w' g) = w g) (v : Fin 4 → F) :
    w222218 (o153732 D w' v) = o153732 D w v := by
  unfold o153732; rw [w434205, w192700 D hw, w192700 D hw]

theorem w968393 {F : Type} [Field F] {w' w : Valuation F Γ}
    (hw : ∀ g, w222218 (w' g) = w g) (v : Fin 4 → F) : w222218 (v081207 w' v) = v081207 w v := by
  unfold v081207
  rw [w990553, w848389, w434205, w434205,
    w650051 hw]
  simp only [hw]

theorem w221424 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, w222218 (w' g) = w g) (δ : F → F) (v : Fin 4 → F) :
    w222218 (w648164 D w' δ v) = w648164 D w δ v := by
  unfold w648164; rw [w990553, w224945, hw, w650051 hw]

theorem w557873 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w' w : Valuation F Γ} (hw : ∀ g, w222218 (w' g) = w g) (δ : F → F) (v : Fin 4 → F) :
    w222218 (w450672 D w' δ v) = max (max ((f670928 D w v * o153732 D w v) ^ 7)
      (((w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v ^ 2 / v081207 w v ^ 5) ^ 7))
      (max ((v081207 w v * f670928 D w v) ^ 6 * w222218 (w541482 D w' δ v) ^ 8)
        (w222218 (w541482 D w' δ v) ^ 14)) := by
  unfold w450672
  simp only [w434205, w224945, w268812, w990553,
    w152579 D hw, w965631 D hw, w968393 hw, w650051 hw, hw]

theorem w051533 {a b c : Γ} (h : b ≤ c) : a * b ≤ a * c := by gcongr

theorem w733292 {a b c : Γ} (h : b ≤ c) : b * a ≤ c * a := by gcongr

theorem w731411 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : v407895 D (x / y) = v407895 D x - v407895 D y := by
  unfold v407895
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

def w165347 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (x y : F) : F := δ x / x * (D y / y) - δ y / y * (D x / x)

def w832277 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (x y z : F) : F :=
  (w165347 D δ x y + w165347 D δ y z + w165347 D δ z x) / 2

theorem w743082 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : v090508 2 w δ) {x z : F} (hz : z ≠ 0) :
    w (δ x - x / z * δ z - z * δ (x / z)) ≤ w 2 * w x := by
  have h := ha.mul (x / z) z
  rw [div_mul_cancel₀ x hz, ← map_mul, div_mul_cancel₀ x hz, Nat.cast_ofNat] at h
  exact h

theorem w218915 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ha : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {x y z : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    w (w403562 D δ (x / z) (y / z) - w832277 D δ x y z) ≤
      max (w (v407895 D (x / z))) (w (v407895 D (y / z))) := by
  set ex := δ x - x / z * δ z - z * δ (x / z) with hex
  set w445233 := δ y - y / z * δ z - z * δ (y / z) with w681325
  have key : w403562 D δ (x / z) (y / z) - w832277 D δ x y z =
      (w445233 / y * v407895 D (x / z) - ex / x * v407895 D (y / z)) / 2 := by
    rw [w731411 D hx hz, w731411 D hy hz, hex, w681325]
    unfold w403562 symbol w832277 w165347 v407895
    rw [Derivation.leibniz_div, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
    ring
  have w503105 : w 2 ≠ 0 := by simpa using h2
  have w279451 : w (ex / x) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 (by simpa using hx))]; exact w743082 ha hz
  have w739879 : w (w445233 / y) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 (by simpa using hy))]; exact w743082 ha hz
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.2 w503105)]
  refine (Valuation.map_sub _ _ _).trans ?_
  rw [map_mul, map_mul]
  refine max_le ?_ ?_
  · calc w (w445233 / y) * w (v407895 D (x / z)) ≤ w 2 * w (v407895 D (x / z)) := w733292 w739879
      _ ≤ max (w (v407895 D (x / z))) (w (v407895 D (y / z))) * w 2 := by
        rw [mul_comm]; exact w733292 (le_max_left _ _)
  · calc w (ex / x) * w (v407895 D (y / z)) ≤ w 2 * w (v407895 D (y / z)) := w733292 w279451
      _ ≤ max (w (v407895 D (x / z))) (w (v407895 D (y / z))) * w 2 := by
        rw [mul_comm]; exact w733292 (le_max_right _ _)

theorem w753421 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : v090508 2 w δ) : δ 0 = 0 := by
  have h := ha.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub] at h
  simpa using h

theorem w089740 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (ha : v090508 2 w δ) (a0 a1 a2 a3 : F) (hs : a0 + a1 + a2 + a3 = 0) (N : Γ)
    (h0 : w a0 ≤ N) (h1 : w a1 ≤ N) (h2 : w a2 ≤ N) (h3 : w a3 ≤ N) :
    w (δ a0 + δ a1 + δ a2 + δ a3) ≤ w 2 * N := by
  have e1 := ha.add a0 a1
  have e2 := ha.add (a0 + a1) a2
  have w694113 := ha.add (a0 + a1 + a2) a3
  rw [hs, w753421 ha] at w694113
  have s1 : w (a0 + a1) ≤ N := Valuation.map_add_le _ h0 h1
  have s2 : w (a0 + a1 + a2) ≤ N := Valuation.map_add_le _ s1 h2
  have w747348 : w (δ (a0 + a1) - δ a0 - δ a1) ≤ w 2 * N := e1.trans (w051533 (max_le h0 h1))
  have w583709 : w (δ (a0 + a1 + a2) - δ (a0 + a1) - δ a2) ≤ w 2 * N :=
    e2.trans (w051533 (max_le s1 h2))
  have w462446 : w (0 - δ (a0 + a1 + a2) - δ a3) ≤ w 2 * N := w694113.trans (w051533 (max_le s2 h3))
  have : δ a0 + δ a1 + δ a2 + δ a3 = -((0 - δ (a0 + a1 + a2) - δ a3) +
      (δ (a0 + a1 + a2) - δ (a0 + a1) - δ a2) + (δ (a0 + a1) - δ a0 - δ a1)) := by ring
  rw [this, Valuation.map_neg]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ w462446 w583709) w747348

def w945943 {F : Type} [Field F] (e o : Fin 4 → F) (p q r : Fin 4) : F :=
  ((e p * o q - e q * o p) + (e q * o r - e r * o q) + (e r * o p - e p * o r)) / 2

theorem w284859 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (p q r : Fin 4) :
    w832277 D δ (a p) (a q) (a r) =
      w945943 (fun i => δ (a i) / a i) (fun i => D (a i) / a i) p q r := rfl

theorem w797043 {F : Type} [Field F] (a e o : Fin 4 → F)
    (hS : a 0 + a 1 + a 2 + a 3 = 0) (hO : a 0 * o 0 + a 1 * o 1 + a 2 * o 2 + a 3 * o 3 = 0) :
    let s := a 0 * e 0 + a 1 * e 1 + a 2 * e 2 + a 3 * e 3
    let T := w945943 e o
    a 0 * T 0 2 3 + a 1 * T 1 2 3 = s * (o 2 - o 3) / 2 ∧
    a 0 * T 1 0 3 + a 2 * T 1 2 3 = s * (o 3 - o 1) / 2 ∧
    a 2 * T 0 2 3 - a 1 * T 1 0 3 = s * (o 3 - o 0) / 2 ∧
    a 3 * T 0 2 3 - a 1 * T 1 2 0 = s * (o 0 - o 2) / 2 ∧
    a 3 * T 1 0 3 - a 2 * T 1 2 0 = s * (o 1 - o 0) / 2 := by
  intro s T
  simp only [s, T, w945943]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (e 2 * o 3 - e 3 * o 2) / 2 * hS - (e 2 - e 3) / 2 * hO
  · linear_combination (e 3 * o 1 - e 1 * o 3) / 2 * hS - (e 3 - e 1) / 2 * hO
  · linear_combination (e 3 * o 0 - e 0 * o 3) / 2 * hS - (e 3 - e 0) / 2 * hO
  · linear_combination (e 0 * o 2 - e 2 * o 0) / 2 * hS - (e 0 - e 2) / 2 * hO
  · linear_combination (e 1 * o 0 - e 0 * o 1) / 2 * hS - (e 1 - e 0) / 2 * hO

theorem w791223 {F : Type} [Field F] {w : Valuation F Γ} (h2 : (2 : F) ≠ 0)
    {am b w457959 w193074 s c : F} {N Ω : Γ} (hN : N ≠ 0) (hm : w am = N) (hb : w b ≤ N)
    (hs : w s ≤ w 2 * N) (hc : w c ≤ Ω) (h : am * w457959 = b * w193074 + s * c / 2) :
    w w457959 ≤ max (w w193074) Ω := by
  have w503105 : w 2 ≠ 0 := by simpa using h2
  have e1 : w (s * c / 2) ≤ N * Ω := by
    rw [map_div₀, map_mul, div_le_iff₀ (zero_lt_iff.2 w503105)]
    calc w s * w c ≤ (w 2 * N) * Ω := by gcongr
      _ = N * Ω * w 2 := by rw [mul_assoc, mul_comm]
  have e2 : N * w w457959 ≤ N * max (w w193074) Ω := by
    rw [← hm, ← map_mul, h, hm]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact (w733292 hb).trans (w051533 (le_max_left _ _))
    · exact e1.trans (w051533 (le_max_right _ _))
  calc w w457959 = N⁻¹ * (N * w w457959) := by rw [inv_mul_cancel_left₀ hN]
    _ ≤ N⁻¹ * (N * max (w w193074) Ω) := w051533 e2
    _ = max (w w193074) Ω := by rw [inv_mul_cancel_left₀ hN]

theorem w514113 {P N E Ω x y : Γ} (w976298 : P * Ω ^ 7 / N ≤ E) (h : x ≤ max y Ω) :
    P * x ^ 7 / N ≤ max (P * y ^ 7 / N) E := by
  have hm : Monotone fun t : Γ => P * t ^ 7 / N := by
    intro a b hab
    simp only
    gcongr <;> simp
  calc P * x ^ 7 / N ≤ P * (max y Ω) ^ 7 / N := hm h
    _ = max (P * y ^ 7 / N) (P * Ω ^ 7 / N) := hm.map_max
    _ ≤ max (P * y ^ 7 / N) E := max_le_max le_rfl w976298

theorem w573862 {P N E Ω w721339 : Γ} (j : Fin 4 → Γ) (w976298 : P * Ω ^ 7 / N ≤ E)
    (h1 : ∀ k, j k ≤ max w721339 Ω) (h2 : ∃ m, w721339 ≤ max (j m) Ω) :
    max E (P * w721339 ^ 7 / N) = max E (Finset.univ.sup fun k => P * j k ^ 7 / N) := by
  obtain ⟨m, hm⟩ := h2
  apply le_antisymm
  · refine max_le (le_max_left _ _) ?_
    refine (w514113 w976298 hm).trans (max_le ?_ (le_max_left _ _))
    exact le_max_of_le_right (Finset.le_sup (f := fun k => P * j k ^ 7 / N) (Finset.mem_univ m))
  · refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    refine (w514113 w976298 (h1 k)).trans (max_le (le_max_right _ _) (le_max_left _ _))

theorem w642353 {a b c Ω : Γ} (h1 : a ≤ max b Ω) (h2 : b ≤ max c Ω) : a ≤ max c Ω :=
  h1.trans (max_le h2 (le_max_right _ _))

theorem w557103 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem w783173 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    w648164 D w δ (u ∘ σ) = w (∏ i, u i) * w (w403562 D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3))) ^ 7 /
      n746359 w u ^ 4 := by
  unfold w648164
  rw [w557103, map_mul, map_pow]
  simp only [Function.comp, Equiv.prod_comp σ u]

theorem w310078 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (w713276 : ∀ i, u i ≠ 0) : n746359 w u ≠ 0 := by
  have h : w (u 0) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  intro h0; rw [h0] at h
  exact (by simpa using w713276 0 : w (u 0) ≠ 0) (le_antisymm h (by simp))

theorem w670439 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem w803956 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (w713276 : ∀ i, u i ≠ 0) :
    w (∏ i, u i) * (Finset.univ.sup fun c : Fin 4 × Fin 4 => w (v407895 D (u c.1 / u c.2))) ^ 7 /
      n746359 w u ^ 4 ≤ f670928 D w u := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty fun c : Fin 4 × Fin 4 => w (v407895 D (u c.1 / u c.2))
  rw [hc]
  obtain ⟨x, y⟩ := c
  simp only
  by_cases hxy : x = y
  · subst hxy
    simp [v407895, div_self (w713276 x)]
  have hN := w310078 w u w713276
  have hpp : pp D w u x y ≤ f670928 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (x, y))
  refine le_trans ?_ hpp
  unfold pp
  have w728137 : w (∏ i, u i) ≤ w (u x) * w (u y) * n746359 w u ^ 2 := by
    rw [← Finset.mul_prod_erase Finset.univ u (Finset.mem_univ x),
      ← Finset.mul_prod_erase (Finset.univ.erase x) u
        (Finset.mem_erase.2 ⟨Ne.symm hxy, Finset.mem_univ y⟩),
      map_mul, map_mul, ← mul_assoc]
    refine w051533 ?_
    rw [map_prod]
    have hc : ((Finset.univ.erase x).erase y).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hxy, Finset.mem_univ y⟩),
        Finset.card_erase_of_mem (Finset.mem_univ x)]
      simp
    rw [← hc]
    exact Finset.prod_le_pow_card _ _ _ fun i _ => w670439 w u i
  have hN2 : n746359 w u ^ 2 ≠ 0 := pow_ne_zero _ hN
  rw [map_mul, map_mul, map_pow,
    div_le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero _ hN)) (zero_lt_iff.2 hN2)]
  calc w (∏ i, u i) * w (v407895 D (u x / u y)) ^ 7 * n746359 w u ^ 2
      ≤ w (u x) * w (u y) * n746359 w u ^ 2 * w (v407895 D (u x / u y)) ^ 7 * n746359 w u ^ 2 := by
        gcongr
    _ = w (u x) * w (u y) * w (v407895 D (u x / u y)) ^ 7 * n746359 w u ^ 4 := by
        rw [show n746359 w u ^ 4 = n746359 w u ^ 2 * n746359 w u ^ 2 by rw [← pow_add]]
        ac_rfl

theorem w412401 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ha : v090508 2 w δ) (h2 : (2 : F) ≠ 0) (u : Fin 4 → F)
    (hu : w439130.w559789.w897359 D u) (i : Fin 3) (hm : w (w694462 i u 2) = n746359 w u) :
    max (f670928 D w u) (w648164 D w δ (w023256 (w694462 i u))) =
      max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) := by
  have w713276 := hu.ne
  have hN := w310078 w u w713276
  set Ω := Finset.univ.sup fun c : Fin 4 × Fin 4 => w (v407895 D (u c.1 / u c.2)) with w976298
  have w387345 := w803956 D w u w713276
  rw [← w976298] at w387345
  have hS : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hDs : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hS, map_zero]
  set e : Fin 4 → F := fun i => δ (u i) / u i with he
  set o : Fin 4 → F := fun i => D (u i) / u i with ho
  have hO : u 0 * o 0 + u 1 * o 1 + u 2 * o 2 + u 3 * o 3 = 0 := by
    simp only [ho, mul_div_cancel₀ _ (w713276 _)]; exact hDs
  have hs : w (u 0 * e 0 + u 1 * e 1 + u 2 * e 2 + u 3 * e 3) ≤ w 2 * n746359 w u := by
    simp only [he, mul_div_cancel₀ _ (w713276 _)]
    exact w089740 ha _ _ _ _ hS _ (w670439 w u 0) (w670439 w u 1)
      (w670439 w u 2) (w670439 w u 3)
  have hc := w797043 u e o hS hO
  simp only at hc
  obtain ⟨c1, c2, w915672, w905775, w383179⟩ := hc
  have w885477 : ∀ p q, w (o p - o q) ≤ Ω := fun p q => by
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (v407895 D (u c.1 / u c.2)))
      (Finset.mem_univ (p, q))
    rw [w731411 D (w713276 p) (w713276 q)] at this
    exact this
  have key : ∀ p q r, w (w403562 D δ (u p / u r) (u q / u r)) ≤ max (w (w945943 e o p q r)) Ω ∧
      w (w945943 e o p q r) ≤ max (w (w403562 D δ (u p / u r) (u q / u r))) Ω := by
    intro p q r
    have hb : w (w403562 D δ (u p / u r) (u q / u r) - w945943 e o p q r) ≤ Ω :=
      (w218915 D ha h2 (w713276 p) (w713276 q) (w713276 r)).trans (max_le
        (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (v407895 D (u c.1 / u c.2)))
          (Finset.mem_univ (p, r)))
        (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (v407895 D (u c.1 / u c.2)))
          (Finset.mem_univ (q, r))))
    constructor
    · calc w (w403562 D δ (u p / u r) (u q / u r))
          = w (w945943 e o p q r +
              (w403562 D δ (u p / u r) (u q / u r) - w945943 e o p q r)) := by
            rw [add_sub_cancel]
        _ ≤ _ := (Valuation.map_add _ _ _).trans (max_le_max le_rfl hb)
    · calc w (w945943 e o p q r)
          = w (w403562 D δ (u p / u r) (u q / u r) -
              (w403562 D δ (u p / u r) (u q / u r) - w945943 e o p q r)) := by
            rw [sub_sub_cancel]
        _ ≤ _ := (Valuation.map_sub _ _ _).trans (max_le_max le_rfl hb)
  have hl : ∀ k, w (u k) ≤ n746359 w u := w670439 w u
  have hln : ∀ k, w (-u k) ≤ n746359 w u := fun k => by rw [Valuation.map_neg]; exact hl k
  set j : Fin 4 → Γ := fun k => w (w403562 D δ (u ((Equiv.swap 0 k) 1) / u ((Equiv.swap 0 k) 3))
    (u ((Equiv.swap 0 k) 2) / u ((Equiv.swap 0 k) 3))) with hj
  have hsup : (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) =
      Finset.univ.sup fun k => w (∏ i, u i) * j k ^ 7 / n746359 w u ^ 4 := by
    congr 1; funext k; rw [w783173]
  rw [hsup]
  have w271445 : j 0 = w (w403562 D δ (u 1 / u 3) (u 2 / u 3)) := by simp [hj]
  have w630743 : j 1 = w (w403562 D δ (u 0 / u 3) (u 2 / u 3)) := by simp [hj, Equiv.swap_apply_of_ne_of_ne]
  have w367541 : j 2 = w (w403562 D δ (u 1 / u 3) (u 0 / u 3)) := by simp [hj, Equiv.swap_apply_of_ne_of_ne]
  have w030712 : j 3 = w (w403562 D δ (u 1 / u 0) (u 2 / u 0)) := by simp [hj, Equiv.swap_apply_of_ne_of_ne]
  have w899202 : w945943 e o 3 0 1 = -w945943 e o 1 0 3 := by
    unfold w945943; ring
  have w697829 : w945943 e o 3 0 2 = w945943 e o 0 2 3 := by
    unfold w945943; ring
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · have hm' : w (u 2) = n746359 w u := by simpa [w694462] using hm
    have hA : w023256 (w694462 0 u) =
        u ∘ ⇑((Equiv.swap (0 : Fin 4) 2     * Equiv.swap (1 : Fin 4) 3 : Perm (Fin 4))) := by
      funext x; fin_cases x <;> simp [w023256, w694462, Equiv.swap_apply_of_ne_of_ne]
    have w817069 : w648164 D w δ (w023256 (w694462 0 u)) =
        w (∏ i, u i) * w (w403562 D δ (u 3 / u 1) (u 0 / u 1)) ^ 7 / n746359 w u ^ 4 := by
      rw [hA, w783173]; rfl
    rw [w817069]
    have t0 := w791223 (w457959 := w945943  e o 1 2 3) (w193074 := w945943 e o 1 0 3)
      h2 hN hm' (hln 0) hs (w885477 3 1) (by linear_combination c2)
    have t1 := w791223 (w457959 := w945943  e o 0 2 3) (w193074 := w945943 e o 1 0 3)
      h2 hN hm' (hl 1) hs (w885477 3 0) (by linear_combination w915672)
    have w823203 := w791223 (w457959 := w945943 e o 1 2 0) (w193074 := w945943 e o 1 0 3)
      h2 hN hm' (hl 3) hs (w885477 0 1) (by linear_combination -w383179)
    have w500368 := key 3 0 1
    rw [w899202, Valuation.map_neg] at w500368
    have h1 : ∀ k, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 →
        j k ≤ max (w (w403562 D δ (u 3 / u 1) (u 0 / u 1))) Ω := by
      rintro k (rfl | rfl | rfl | rfl)
      · rw [w271445]; exact w642353 (w642353 (key 1 2 3).1 t0) w500368.2
      · rw [w630743]; exact w642353 (w642353 (key 0 2 3).1 t1) w500368.2
      · rw [w367541]; exact w642353 (key 1 0 3).1 w500368.2
      · rw [w030712]; exact w642353 (w642353 (key 1 2 0).1 w823203) w500368.2
    refine w573862 j w387345 (fun k => h1 k (by fin_cases k <;> simp)) ⟨2, ?_⟩
    · rw [w367541]; exact w642353 w500368.1 (key 1 0 3).2
  · have hm' : w (u 1) = n746359 w u := by simpa [w694462] using hm
    have hA : w023256 (w694462 1 u) = u ∘ ⇑((Equiv.swap (0 : Fin 4) 1 * Equiv.swap (1 : Fin 4) 3 *
        Equiv.swap (3 : Fin 4) 2 : Perm     (Fin 4))) := by
      funext x; fin_cases x <;> simp [w023256, w694462, Equiv.swap_apply_of_ne_of_ne]
    have w817069 : w648164 D w δ (w023256 (w694462 1 u)) =
        w (∏ i, u i) * w (w403562 D δ (u 3 / u 2) (u 0 / u 2)) ^ 7 / n746359 w u ^ 4 := by
      rw [hA, w783173]; rfl
    rw [w817069]
    have t0 := w791223 (w457959 := w945943  e o 1 2 3) (w193074 := w945943 e o 0 2 3)
      h2 hN hm' (hln 0) hs (w885477 2 3) (by linear_combination c1)
    have t2 := w791223 (w457959 := w945943  e o 1 0 3) (w193074 := w945943 e o 0 2 3)
      h2 hN hm' (hl 2) hs (w885477 0 3) (by linear_combination -w915672)
    have w823203 := w791223 (w457959 := w945943 e o 1 2 0) (w193074 := w945943 e o 0 2 3)
      h2 hN hm' (hl 3) hs (w885477 2 0) (by linear_combination -w905775)
    have w500368 := key 3 0 2
    rw [w697829] at w500368
    have h1 : ∀ k, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 →
        j k ≤ max (w (w403562 D δ (u 3 / u 2) (u 0 / u 2))) Ω := by
      rintro k (rfl | rfl | rfl | rfl)
      · rw [w271445]; exact w642353 (w642353 (key 1 2 3).1 t0) w500368.2
      · rw [w630743]; exact w642353 (key 0 2 3).1 w500368.2
      · rw [w367541]; exact w642353 (w642353 (key 1 0 3).1 t2) w500368.2
      · rw [w030712]; exact w642353 (w642353 (key 1 2 0).1 w823203) w500368.2
    refine w573862 j w387345 (fun k => h1 k (by fin_cases k <;> simp)) ⟨1, ?_⟩
    rw [w630743]; exact w642353 w500368.1 (key 0 2 3).2
  · have hm' : w (u 2) = n746359 w u := by simpa [w694462, Equiv.swap_apply_of_ne_of_ne] using hm
    have hA : w023256 (w694462 2 u) = u ∘ ⇑(Equiv.swap (0 : Fin 4) 2) := by
      funext x; fin_cases x <;> simp [w023256, w694462, Equiv.swap_apply_of_ne_of_ne]
    have w817069 : w648164 D w δ (w023256 (w694462 2 u)) =
        w (∏ i, u i) * w (w403562 D δ (u 1 / u 3) (u 0 / u 3)) ^ 7 / n746359 w u ^ 4 := by
      rw [hA, w783173]; rfl
    rw [w817069]
    have t0 := w791223 (w457959 := w945943  e o 1 2 3) (w193074 := w945943 e o 1 0 3)
      h2 hN hm' (hln 0) hs (w885477 3 1) (by linear_combination c2)
    have t1 := w791223 (w457959 := w945943  e o 0 2 3) (w193074 := w945943 e o 1 0 3)
      h2 hN hm' (hl 1) hs (w885477 3 0) (by linear_combination w915672)
    have w823203 := w791223 (w457959 := w945943 e o 1 2 0) (w193074 := w945943 e o 1 0 3)
      h2 hN hm' (hl 3) hs (w885477 0 1) (by linear_combination -w383179)
    have w500368 := key 1 0 3
    have h1 : ∀ k, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 →
        j k ≤ max (w (w403562 D δ (u 1 / u 3) (u 0 / u 3))) Ω := by
      rintro k (rfl | rfl | rfl | rfl)
      · rw [w271445]; exact w642353 (w642353 (key 1 2 3).1 t0) w500368.2
      · rw [w630743]; exact w642353 (w642353 (key 0 2 3).1 t1) w500368.2
      · rw [w367541]; exact le_max_left _ _
      · rw [w030712]; exact w642353 (w642353 (key 1 2 0).1 w823203) w500368.2
    refine w573862 j w387345 (fun k => h1 k (by fin_cases k <;> simp)) ⟨2, ?_⟩
    rw [w367541]; exact le_max_left _ _

theorem w417779 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (y * x * v407895 D (y / x) ^ 7) = w (x * y * v407895 D (x / y) ^ 7) := by
  rw [w731411 D hy hx, w731411 D hx hy,
    show v407895 D y - v407895 D x = -(v407895 D x - v407895 D y) by ring, mul_comm y x, neg_pow,
    show (-1 : F) ^ 7 = -1 by norm_num]
  simp only [neg_one_mul, mul_neg, Valuation.map_neg]

theorem w305396 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x0 x1 w838305 w862646 : F) (h0 : x0 ≠ 0) (h1 : x1 ≠ 0) (h2 : w838305 ≠ 0) (h3 : w862646 ≠ 0)
    (hs : x0 + x1 + w838305 + w862646 = 0) (hD : D x0 + D x1 + D w838305 + D w862646 = 0) (N : Γ) (hN : N ≠ 0)
    (hb : w (x0 + x1) = N) (l1 : w x1 ≤ N) (w079641 : w w838305 ≤ N) (w166225 : w w862646 ≤ N) :
    w (x0 * w838305 * v407895 D (x0 / w838305) ^ 7) ≤
      max (w (x0 * x1 * v407895 D (x0 / x1) ^ 7)) (w (w838305 * w862646 * v407895 D (w838305 / w862646) ^ 7)) := by
  rw [w731411 D h0 h2, w731411 D h0 h1, w731411 D h2 h3]
  have key : (x0 + x1) * (v407895 D x0 - v407895 D w838305) =
      x1 * (v407895 D x0 - v407895 D x1) + w862646 * (v407895 D w838305 - v407895 D w862646) := by
    unfold v407895
    have w694113 : w862646 = -(x0 + x1 + w838305) := by linear_combination hs
    have w121947 : D w862646 = -(D x0 + D x1 + D w838305) := by linear_combination hD
    rw [w121947]
    field_simp
    rw [w694113]
    ring
  set A := w x1 * w (v407895 D x0 - v407895 D x1)
  set B := w w862646 * w (v407895 D w838305 - v407895 D w862646)
  have hk : N * w (v407895 D x0 - v407895 D w838305) ≤ max A B := by
    rw [← hb, ← map_mul, key]
    refine (Valuation.map_add _ _ _).trans ?_
    rw [map_mul, map_mul]
  have w100004 : N ^ 7 * w (v407895 D x0 - v407895 D w838305) ^ 7 ≤ max (A ^ 7) (B ^ 7) := by
    rw [← mul_pow, ← (pow_left_mono 7).map_max]
    exact pow_le_pow_left' hk 7
  have hA : w x0 * w w838305 * A ^ 7 ≤ N ^ 7 * (w x0 * w x1 * w (v407895 D x0 - v407895 D x1) ^ 7) := by
    have : w w838305 * w x1 ^ 6 ≤ N ^ 7 := by
      calc w w838305 * w x1 ^ 6 ≤ N * N ^ 6 := by gcongr
        _ = N ^ 7 := by rw [← pow_succ']
    calc w x0 * w w838305 * A ^ 7 = (w w838305 * w x1 ^ 6) * (w x0 * w x1 * w (v407895 D x0 - v407895 D x1) ^ 7) := by
          simp only [A, mul_pow]; rw [show w x1 ^ 7 = w x1 ^ 6 * w x1 from pow_succ _ _]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := by gcongr
  have hB : w x0 * w w838305 * B ^ 7 ≤ N ^ 7 * (w w838305 * w w862646 * w (v407895 D w838305 - v407895 D w862646) ^ 7) := by
    have : w x0 * w w862646 ^ 6 ≤ N ^ 7 := by
      have w702372 : w x0 ≤ N := by
        have : x0 = (x0 + x1) - x1 := by ring
        rw [this]; exact Valuation.map_sub_le _ hb.le l1
      calc w x0 * w w862646 ^ 6 ≤ N * N ^ 6 := by gcongr
        _ = N ^ 7 := by rw [← pow_succ']
    calc w x0 * w w838305 * B ^ 7 = (w x0 * w w862646 ^ 6) * (w w838305 * w w862646 * w (v407895 D w838305 - v407895 D w862646) ^ 7) := by
          simp only [B, mul_pow]; rw [show w w862646 ^ 7 = w w862646 ^ 6 * w w862646 from pow_succ _ _]
          simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ _ := by gcongr
  have w743545 : N ^ 7 ≠ 0 := pow_ne_zero _ hN
  simp only [map_mul, map_pow]
  have main : N ^ 7 * (w x0 * w w838305 * w (v407895 D x0 - v407895 D w838305) ^ 7) ≤
      N ^ 7 * max (w x0 * w x1 * w (v407895 D x0 - v407895 D x1) ^ 7)
        (w w838305 * w w862646 * w (v407895 D w838305 - v407895 D w862646) ^ 7) := by
    calc N ^ 7 * (w x0 * w w838305 * w (v407895 D x0 - v407895 D w838305) ^ 7)
        = w x0 * w w838305 * (N ^ 7 * w (v407895 D x0 - v407895 D w838305) ^ 7) := by ac_rfl
      _ ≤ w x0 * w w838305 * max (A ^ 7) (B ^ 7) := w051533 w100004
      _ = max (w x0 * w w838305 * A ^ 7) (w x0 * w w838305 * B ^ 7) :=
          (show Monotone fun t : Γ => w x0 * w w838305 * t from fun a b h => w051533 h).map_max
      _ ≤ _ := by
        rw [(show Monotone fun t : Γ => N ^ 7 * t from fun a b h => w051533 h).map_max]
        exact max_le_max hA hB
  calc _ = (N ^ 7)⁻¹ * (N ^ 7 * (w x0 * w w838305 * w (v407895 D x0 - v407895 D w838305) ^ 7)) := by
        rw [inv_mul_cancel_left₀ w743545]
    _ ≤ (N ^ 7)⁻¹ * (N ^ 7 * max (w x0 * w x1 * w (v407895 D x0 - v407895 D x1) ^ 7)
          (w w838305 * w w862646 * w (v407895 D w838305 - v407895 D w862646) ^ 7)) := w051533 main
    _ = _ := by rw [inv_mul_cancel_left₀ w743545]

theorem w275087 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (w573381 : w439130.w559789.w897359 D v) (h : o153732 D w v < f670928 D w v) :
    w (v 0 + v 1) < n746359 w v := by
  by_contra hc
  rw [not_lt] at hc
  have w713276 := w573381.ne
  have hN := w310078 w v w713276
  have hb : w (v 0 + v 1) = n746359 w v :=
    le_antisymm (Valuation.map_add_le _ (w670439 w v 0) (w670439 w v 1)) hc
  have hS : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := w573381.eq; rwa [Fin.sum_univ_four] at this
  have hDs : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hS, map_zero]
  have hl := w670439 w v
  set W : Fin 4 → Fin 4 → Γ := fun i j => w (v i * v j * v407895 D (v i / v j) ^ 7) with hW
  set M := max (W 0 1) (W 2 3) with hM
  have w419095 : ∀ i j, W j i = W i j := fun i j => w417779 D w (w713276 i) (w713276 j)
  have hd : ∀ i, W i i ≤ M := fun i => by
    simp [W, div_self (w713276 i), v407895]
  have w704676 : W 0 1 ≤ M := le_max_left _ _
  have w417024 : W 2 3 ≤ M := le_max_right _ _
  have w058862 : W 0 2 ≤ M :=
    w305396 D w _ _ _ _ (w713276 0) (w713276 1) (w713276 2) (w713276 3) hS hDs _ hN hb
    (hl 1) (hl 2) (hl 3)
  have w177847 : W 0 3 ≤ M := by
    have := w305396 D w _ _ _ _ (w713276 0) (w713276 1) (w713276 3) (w713276 2) (by linear_combination hS)
      (by linear_combination hDs) _ hN hb (hl 1) (hl 3) (hl 2)
    rwa [show w (v 3 * v 2 * v407895 D (v 3 / v 2) ^ 7) = W 2 3 from w419095 2 3] at this
  have hb' : w (v 1 + v 0) = n746359 w v := by rw [add_comm]; exact hb
  have w903376 : W 1 2 ≤ M := by
    have := w305396 D w _ _ _ _ (w713276 1) (w713276 0) (w713276 2) (w713276 3) (by linear_combination hS)
      (by linear_combination hDs) _ hN hb' (hl 0) (hl 2) (hl 3)
    rwa [show w (v 1 * v 0 * v407895 D (v 1 / v 0) ^ 7) = W 0 1 from w419095 0 1] at this
  have w227430 : W 1 3 ≤ M := by
    have := w305396 D w _ _ _ _ (w713276 1) (w713276 0) (w713276 3) (w713276 2) (by linear_combination hS)
      (by linear_combination hDs) _ hN hb' (hl 0) (hl 3) (hl 2)
    rwa [show w (v 1 * v 0 * v407895 D (v 1 / v 0) ^ 7) = W 0 1 from w419095 0 1,
      show w (v 3 * v 2 * v407895 D (v 3 / v 2) ^ 7) = W 2 3 from w419095 2 3] at this
  have all : ∀ i j, W i j ≤ M := by
    intro i j
    have w850245 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    obtain rfl | rfl | rfl | rfl := w850245 i
    all_goals obtain rfl | rfl | rfl | rfl := w850245 j
    exacts [hd 0, w704676, w058862, w177847, (w419095 0 1).symm ▸ w704676, hd 1, w903376, w227430, (w419095 0 2) ▸ w058862,
      (w419095 1 2) ▸ w903376, hd 2, w417024, (w419095 0 3) ▸ w177847, (w419095 1 3) ▸ w227430, (w419095 2 3).symm ▸ w417024, hd 3]
  have hep : f670928 D w v ≤ o153732 D w v := by
    unfold f670928
    refine Finset.sup_le fun c _ => ?_
    unfold o153732 pp
    have hmono : Monotone fun t : Γ => t / n746359 w v ^ 2 := fun a b h => by
      simp only; gcongr <;> simp
    rw [← hmono.map_max]
    exact hmono (all c.1 c.2)
  exact lt_irrefl _ (h.trans_le hep)

theorem w983885 {N m x a c : Γ} (hN : N ≠ 0) (hmN : m ≤ N) (hx : x ≤ m)
    (hc : N * c ≤ x * a) : N * (N * N * c ^ 7) ≤ m * (x * N * a ^ 7) := by
  have e1 : N * (N * N * c ^ 7) = N ^ 3 * c ^ 7 := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have e2 : (N * c) ^ 7 = N ^ 4 * (N ^ 3 * c ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_add]
  have w694113 : (x * a) ^ 7 = x ^ 6 * (x * a ^ 7) := by rw [mul_pow, ← mul_assoc, ← pow_succ]
  have w033666 : N ^ 5 * m * (x * a ^ 7) = N ^ 4 * (m * (x * N * a ^ 7)) := by
    rw [show N ^ 5 = N ^ 4 * N from pow_succ _ _]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have w911673 : x ^ 6 ≤ N ^ 5 * m := by
    refine (pow_le_pow_left' hx 6).trans ?_
    rw [pow_succ]
    exact w733292 (pow_le_pow_left' hmN 5)
  have key : N ^ 4 * (N ^ 3 * c ^ 7) ≤ N ^ 4 * (m * (x * N * a ^ 7)) := by
    rw [← e2, ← w033666]
    exact (pow_le_pow_left' hc 7).trans (w694113.le.trans (w733292 w911673))
  have w880662 : N ^ 4 ≠ 0 := pow_ne_zero _ hN
  rw [e1]
  calc N ^ 3 * c ^ 7 = (N ^ 4)⁻¹ * (N ^ 4 * (N ^ 3 * c ^ 7)) := by rw [inv_mul_cancel_left₀ w880662]
    _ ≤ (N ^ 4)⁻¹ * (N ^ 4 * (m * (x * N * a ^ 7))) := w051533      key
    _ = m * (x * N * a ^ 7) := by rw [inv_mul_cancel_left₀ w880662]

theorem w186498 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (w573381 : w439130.w559789.w897359 D v) (h2 : w (v 2) = n746359 w v)
    (h3 : w (v 3) = n746359 w v) (hep : f670928 D w v ≠ 0) (hz : ¬ o153732 D w v < f670928 D w v) : v081207 w v = 1 := by
  have w713276 := w573381.ne
  have hN := w310078 w v w713276
  set N := n746359 w v with w902749
  have hl := w670439 w v
  have hS : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := w573381.eq; rwa [Fin.sum_univ_four] at this
  have hDs : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hS, map_zero]
  have w254759 : max (w (v 0)) (w (v 1)) = N := by
    by_contra hm
    set m := max (w (v 0)) (w (v 1)) with w358442
    have w930122 : m < N := lt_of_le_of_ne (max_le (hl 0) (hl 1)) hm
    have m0 : w (v 0) ≤ m := le_max_left _ _
    have m1 : w (v 1) ≤ m := le_max_right _ _
    set a := w (v407895 D (v 0) - v407895 D (v 3))
    set b := w (v407895 D (v 1) - v407895 D (v 3))
    set c := w (v407895 D (v 2) - v407895 D (v 3))
    have w442522 : w (v 0 * v 1 * v407895 D (v 0 / v 1) ^ 7) ≤ w (v 0) * w (v 1) * max a b ^ 7 := by
      rw [w731411 D (w713276 0) (w713276 1), map_mul, map_mul, map_pow,
        show v407895 D (v 0) - v407895 D (v 1) = (v407895 D (v 0) - v407895 D (v 3)) - (v407895 D (v 1) - v407895 D (v 3)) by
          ring]
      gcongr
      exact Valuation.map_sub _ _ _
    have w982269 : w (v 0 * v 3 * v407895 D (v 0 / v 3) ^ 7) = w (v 0) * N * a ^ 7 := by
      rw [w731411 D (w713276 0) (w713276 3), map_mul, map_mul, map_pow, h3]
    have w412145 : w (v 1 * v 3 * v407895 D (v 1 / v 3) ^ 7) = w (v 1) * N * b ^ 7 := by
      rw [w731411 D (w713276 1) (w713276 3), map_mul, map_mul, map_pow, h3]
    have w373774 : w (v 2 * v 3 * v407895 D (v 2 / v 3) ^ 7) = N * N * c ^ 7 := by
      rw [w731411 D (w713276 2) (w713276 3), map_mul, map_mul, map_pow, h2, h3]
    have w433683 : v 2 * (v407895 D (v 2) - v407895 D (v 3)) =
        -(v 0 * (v407895 D (v 0) - v407895 D (v 3))) - v 1 * (v407895 D (v 1) - v407895 D (v 3)) := by
      unfold v407895
      have w572075 : v 3 * (D (v 3) / v 3) = D (v 3) := mul_div_cancel₀ _ (w713276 3)
      rw [mul_sub, mul_sub, mul_sub, mul_div_cancel₀ _ (w713276 2), mul_div_cancel₀ _ (w713276 0),
        mul_div_cancel₀ _ (w713276 1)]
      linear_combination hDs - (D (v 3) / v 3) * hS + w572075
    have hc : N * c ≤ max (w (v 0) * a) (w (v 1) * b) := by
      rw [← h2, ← map_mul, w433683]
      refine (Valuation.map_sub _ _ _).trans ?_
      rw [Valuation.map_neg, map_mul, map_mul]
    set X := max (w (v 0 * v 3 * v407895 D (v 0 / v 3) ^ 7)) (w (v 1 * v 3 * v407895 D (v 1 / v 3) ^ 7))
    have A : N * w (v 0 * v 1 * v407895 D (v 0 / v 1) ^ 7) ≤ m * X := by
      refine (w051533 w442522).trans ?_
      rw [(pow_left_mono 7).map_max, (show Monotone fun t : Γ => w (v 0) * w (v 1) * t from
        fun x y h => w051533 h).map_max,
        (show Monotone fun t : Γ => N * t from fun x y h => w051533 h).map_max,
        (show Monotone fun t : Γ => m * t from fun x y h => w051533 h).map_max, w982269, w412145]
      refine max_le_max ?_ ?_
      · calc N * (w (v 0) * w (v 1) * a ^ 7) = w (v 1) * (w (v 0) * N * a ^ 7) := by
              simp only [mul_comm, mul_left_comm, mul_assoc]
          _ ≤ m * (w (v 0) * N * a ^ 7) := w733292 m1
      · calc N * (w (v 0) * w (v 1) * b ^ 7) = w (v 0) * (w (v 1) * N * b ^ 7) := by
              simp only [mul_comm, mul_left_comm, mul_assoc]
          _ ≤ m * (w (v 1) * N * b ^ 7) := w733292 m0
    have B : N * w (v 2 * v 3 * v407895 D (v 2 / v 3) ^ 7) ≤ m * X := by
      rw [w373774]
      rcases le_max_iff.1 hc with h | h
      · refine (w983885 hN w930122.le m0 h).trans (w051533 ?_)
        rw [← w982269]; exact le_max_left _ _
      · refine (w983885 hN w930122.le m1 h).trans (w051533 ?_)
        rw [← w412145]; exact le_max_right _ _
    have hX : X ≤ f670928 D w v * N ^ 2 := by
      have w973938 : pp D w v 0 3 ≤ f670928 D w v :=
        Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (0, 3))
      have w499652 : pp D w v 1 3 ≤ f670928 D w v :=
        Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (1, 3))
      unfold pp at w973938 w499652
      rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero _ hN))] at w973938 w499652
      exact max_le w973938 w499652
    have hnn : N * (o153732 D w v * N ^ 2) ≤ m * (f670928 D w v * N ^ 2) := by
      unfold o153732 pp
      rw [show max (w (v 0 * v 1 * v407895 D (v 0 / v 1) ^ 7) / n746359 w v ^ 2)
          (w (v 2 * v 3 * v407895 D (v 2 / v 3) ^ 7) / n746359 w v ^ 2) * N ^ 2 =
          max (w (v 0 * v 1 * v407895 D (v 0 / v 1) ^ 7)) (w (v 2 * v 3 * v407895 D (v 2 / v 3) ^ 7)) by
        rw [(show Monotone fun t : Γ => t * N ^ 2 from fun x y h => w733292 h).map_max,
          div_mul_cancel₀ _ (pow_ne_zero _ hN), div_mul_cancel₀ _ (pow_ne_zero _ hN)]]
      rw [(show Monotone fun t : Γ => N * t from fun x y h => w051533 h).map_max]
      exact (max_le A B).trans (w051533 hX)
    have hle : f670928 D w v ≤ o153732 D w v := not_lt.1 hz
    have w238992 : f670928 D w v * N ^ 2 ≠ 0 := mul_ne_zero hep (pow_ne_zero _ hN)
    have : N * (f670928 D w v * N ^ 2) ≤ m * (f670928 D w v * N ^ 2) :=
      (w051533 (w733292 hle)).trans hnn
    have w194011 : N ≤ m := by
      calc N = N * (f670928 D w v * N ^ 2) * (f670928 D w v * N ^ 2)⁻¹ := by rw [mul_inv_cancel_right₀ w238992]
        _ ≤ m * (f670928 D w v * N ^ 2) * (f670928 D w v * N ^ 2)⁻¹ := w733292 this
        _ = m := by rw [mul_inv_cancel_right₀ w238992]
    exact absurd w930122 (not_lt.2 w194011)
  unfold v081207
  rw [w254759, h2, h3, max_self, min_self, div_self hN]

theorem w914040 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (σ : Perm (Fin 4)) : w439130.w559789.w897359 D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  w727026 := by
    obtain ⟨i, j, h⟩ := hu.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w688646 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : f670928 D w (u ∘ σ) = f670928 D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [w557103]; rfl
  unfold f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem w685643 {F : Type} (x : Fin 4 → F) :
    w023256 x = x ∘ ⇑((Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 : Perm (Fin 4))) := by
  funext j; fin_cases j <;> simp [w023256, Equiv.swap_apply_of_ne_of_ne]

theorem w598461 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) : f670928 D w u ≠ 0 := by
  obtain ⟨i, j, h⟩ := hu.w727026
  have w713276 := hu.ne
  have hp : pp D w u i j ≠ 0 := by
    unfold pp
    have hom : v407895 D (u i / u j) ≠ 0 := by
      unfold v407895; exact div_ne_zero h (div_ne_zero (w713276 i) (w713276 j))
    have : w (u i * u j * v407895 D (u i / u j) ^ 7) ≠ 0 := by
      simpa using mul_ne_zero (mul_ne_zero (w713276 i) (w713276 j)) (pow_ne_zero 7 hom)
    exact div_ne_zero this (pow_ne_zero _ (w310078 w u w713276))
  have hle : pp D w u i j ≤ f670928 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  intro h0; rw [h0] at hle; exact hp (le_antisymm hle (by simp))

theorem w284060 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    ∃ k, w (v k) = n746359 w v := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
    fun i => w (v i)
  exact ⟨k, hk.symm⟩

theorem w302975 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {N : Γ}
    (hx : w x = N) (hy : w y ≤ N) (hs : w (x + y) < N) : w y = N := by
  by_contra h
  have hlt : w y < w x := hx ▸ lt_of_le_of_ne hy h
  rw [add_comm, Valuation.map_add_eq_of_lt_right w hlt, hx] at hs
  exact lt_irrefl _ hs

theorem w243784 (a : Γ) : w222218 (w222218 a) = w222218 a := by
  by_cases ha : a = 0
  · simp [ha, w873114]
  rw [w007092 ha, w007092 (w806137 _), w750486]

theorem w125995 (E X B A : Γ) (hBA : B / A ≤ 1) :
    max (max ((E * E) ^ 7) (((B / A) ^ 7 * E ^ 2 / 1 ^ 5) ^ 7))
      (max ((1 * E) ^ 6 * X ^ 8) (X ^ 14)) =
      max E X ^ 14 := by
  have hm : max E X ^ 14 = max (E ^ 14) (X ^ 14) := (pow_left_mono 14).map_max
  have e1 : (E * E) ^ 7 = E ^ 14 := by rw [← pow_two, ← pow_mul]
  have t1 : ((B / A) ^ 7 * E ^ 2 / 1 ^ 5) ^ 7 ≤ E ^ 14 := by
    rw [one_pow, div_one, show E ^ 14 = (E ^ 2) ^ 7 by rw [← pow_mul]]
    refine pow_le_pow_left' ?_ 7
    calc (B / A) ^ 7 * E ^ 2 ≤ 1 * E ^ 2 := w733292 (pow_le_one' hBA 7)
      _ = E ^ 2 := one_mul _
  have t2 : (1 * E) ^ 6 * X ^ 8 ≤ max E X ^ 14 := by
    rw [one_mul, show max E X ^ 14 = max E X ^ 6 * max E X ^ 8 by rw [← pow_add]]
    exact mul_le_mul' (pow_le_pow_left' (le_max_left _ _) 6) (pow_le_pow_left' (le_max_right _ _) 8)
  rw [e1]
  apply le_antisymm
  · rw [hm] at t2 ⊢
    exact max_le (max_le (le_max_left _ _) (t1.trans (le_max_left _ _)))
      (max_le t2 (le_max_right _ _))
  · rw [hm]
    exact max_le (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))

theorem w537393 (hA : w851393) (hS : v652425) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (S : v895175 2 K F D)
    (q0 : F → F) (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (w190203 : w702175 S.w579066 S.δ0 q0)
    (hq : ∀ d, w702175 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (i : Fin 3) (hi : o153732 D (S.w d) (w694462 i u) < f670928 D (S.w d) u) (h0 : ¬ w381277 D S.w579066 u) (hN : ¬ w623087 D (S.w d) (w694462 i u))
    (hd : S.w d (w694462 i u 0) ≠ n746359 (S.w d) (w694462 i u)) :
    w553964 (w450672 D (S.w d) (S.δ d) (w694462 i u)) = w553964 (w492462 D S.w579066 S.δ0 u) := by
  set v := w694462 i u with w826706
  have hσ : v = u ∘ ⇑(Equiv.swap (1 : Fin 4) i.succ) := rfl
  have w401429 : w439130.w559789.w897359 D v := w914040 hu _
  have w279899 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at this
  have w721472 := w706171 S d
  have hw0 := w332896 S
  have w898693 : ∀ w : Valuation F Γ, f670928 D w v = f670928 D w u := fun w => by
    rw [hσ, w688646]
  have w063143 : ∀ w : Valuation F Γ, n746359 w v = n746359 w u := fun w => by
    rw [hσ, w557103]
  have hE : f670928 D S.w579066 u ≠ 0 := w598461 D S.w579066 u hu
  have hjs : w541482 D (S.w d) (S.δ d) v = w648164 D (S.w d) (S.δ d) (w023256 v) := by
    unfold w541482; simp only [hN, hd, ite_false]
  have w333658 : ¬ o153732 D S.w579066 v < f670928 D S.w579066 v := by
    rw [w898693]; exact fun h => h0 ⟨i, h⟩
  have w775185 : o153732 D (S.w d) v < f670928 D (S.w d) v := by rw [w898693]; exact hi
  have w325514 : o153732 D S.w579066 v ≤ f670928 D S.w579066 v := by
    rw [← w965631 D w721472, ← w152579 D w721472]
    exact w366540 w775185.le
  have w986768 : o153732 D S.w579066 v = f670928 D S.w579066 v := le_antisymm w325514 (not_lt.1 w333658)
  have hb := w275087 D (S.w d) v w401429 w775185
  have hl := w670439 (S.w d) v
  have w961853 : S.w d (v 0) < n746359 (S.w d) v := lt_of_le_of_ne (hl 0) hd
  have hv1 : S.w d (v 1) < n746359 (S.w d) v := by
    rw [show v 1 = (v 0 + v 1) - v 0 by ring]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hb w961853)
  have hS : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := w401429.eq; rwa [Fin.sum_univ_four] at this
  have h23 : S.w d (v 2 + v 3) < n746359 (S.w d) v := by
    rw [show v 2 + v 3 = -(v 0 + v 1) by linear_combination hS, Valuation.map_neg]; exact hb
  have w377578 : S.w d (v 2) = n746359 (S.w d) v ∧ S.w d (v 3) = n746359 (S.w d) v := by
    obtain ⟨k, hk⟩ := w284060 (S.w d) v
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
    · exact absurd hk (ne_of_lt w961853)
    · exact absurd hk (ne_of_lt hv1)
    · exact ⟨hk, w302975 _ hk (hl 3) h23⟩
    · exact ⟨w302975 _ hk (hl 2) (by rwa [add_comm] at h23), hk⟩
  have w291978 : S.w579066 (v 2) = n746359 S.w579066 v := by rw [← w721472, w377578.1, w650051 w721472]
  have w677075 : S.w579066 (v 3) = n746359 S.w579066 v := by rw [← w721472, w377578.2, w650051 w721472]
  have w890153 : v081207 S.w579066 v = 1 :=
    w186498 D S.w579066 v w401429 w291978 w677075 (by rw [w898693]; exact hE) w333658
  have hBA : S.w579066 (v 0 + v 1) / n746359 S.w579066 v ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.2 (w310078 _ v w401429.ne)), one_mul]
    exact Valuation.map_add_le _ (w670439 _ v 0) (w670439 _ v 1)
  have w512847 : w222218 (w450672 D (S.w d) (S.δ d) v) =
      max (f670928 D S.w579066 u) (w222218 (w648164 D (S.w d) (S.δ d) (w023256 v))) ^ 14 := by
    rw [w557873 D w721472, hjs, w890153, w986768, w898693 S.w579066]
    exact w125995 _ _ _ _ hBA
  have w532917 : ∀ w : Valuation F Γ, f670928 D w (w023256 v) = f670928 D w u := fun w => by
    rw [w685643, w688646, w898693]
  have hC := w675388 K F D S d (w023256 v)
  rw [w532917, w532917] at hC
  have w944547 : max (f670928 D S.w579066 u) (w222218 (w648164 D (S.w d) (S.δ d) (w023256 v))) =
      max (f670928 D S.w579066 u) (w648164 D S.w579066 S.δ0 (w023256 v)) := by
    have l : w222218 (max (f670928 D (S.w d) u) (w648164 D (S.w d) (S.δ d) (w023256 v))) =
        max (f670928 D S.w579066 u) (w222218 (w648164 D (S.w d) (S.δ d) (w023256 v))) := by
      rw [w434205, w152579 D w721472]
    have r : w222218 (max (f670928 D S.w579066 u) (w648164 D S.w579066 S.δ0 (w023256 v))) =
        max (f670928 D S.w579066 u) (w648164 D S.w579066 S.δ0 (w023256 v)) := by
      rw [w434205, w152579 D hw0, w221424 D hw0]
    rw [← l, ← r]
    refine w429192 ?_ ?_ hC
    · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (w598461 D _ u hu)) (le_max_left _ _))
    · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hE) (le_max_left _ _))
  have w304552 : S.w579066 (w694462 i u 2) = n746359 S.w579066 u := by rw [← w063143]; exact w291978
  have w513829 := w412401 D S.w121116 w279899 u hu i w304552
  have w181890 : w492462 D S.w579066 S.δ0 u =
      max (f670928 D S.w579066 u) (Finset.univ.sup fun k => w648164 D S.w579066 S.δ0 (u ∘ Equiv.swap 0 k)) ^ 14 := by
    unfold w492462; simp only [h0, dif_neg, not_false_eq_true]
  rw [← w472546 (w450672 D (S.w d) (S.δ d) v), w512847, w944547, w826706, w513829, w181890]

theorem w274894 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w439130.w559789.w897359 D u) (σ : Perm (Fin 4)) : w439130.w559789.w897359 D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  w727026 := by
    obtain ⟨i, j, h⟩ := hu.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w641135 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) :
    n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem w847387 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : f670928 D w (u ∘ σ) = f670928 D w u := by
  have hp : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [w641135]; rfl
  unfold f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

end w669307

theorem w066998 : w448204 := by
  intro hA hS K F _ _ _ _ _ D u hu S q0 q hB w190203 hq d
  obtain ⟨w682118, w739633, hnn⟩ := w669307.w925295 K F D S d
  have hSd := hS K F D u hu (S.w d) (S.δ d) (q d) w682118 (S.ap d) (hq d)
  have hS0 := hS K F D u hu S.w579066 S.δ0 q0 w739633 S.w121116 w190203
  by_cases w019127 : w381277 D S.w579066 u
  · obtain ⟨i, hi⟩ := w019127
    have w401429 := w669307.w274894 hu (Equiv.swap 1 i.succ)
    have w333658 : o153732 D S.w579066 (w694462 i u) < f670928 D S.w579066 (w694462 i u) := by
      rw [show w694462 i u = u ∘ Equiv.swap 1 i.succ from rfl, w669307.w847387]; exact hi
    have w775185 := hnn _ w333658
    have w528665 : w492462 D (S.w d) (S.δ d) u = w450672 D (S.w d) (S.δ d) (w694462 i u) := by
      rw [← hSd.2.1 (Equiv.swap 1 i.succ)]
      exact (hS K F D _ w401429 (S.w d) (S.δ d) (q d) w682118 (S.ap d) (hq d)).2.2 w775185
    have w221876 : w492462 D S.w579066 S.δ0 u = w450672 D S.w579066 S.δ0 (w694462 i u) := by
      rw [← hS0.2.1 (Equiv.swap 1 i.succ)]
      exact (hS K F D _ w401429 S.w579066 S.δ0 q0 w739633 S.w121116 w190203).2.2 w333658
    rw [w528665, w221876]
    by_cases w595136 : w623087 D S.w579066 (w694462 i u)
    · exact w669307.w774005 hA hS K F D _ w401429 S q0 q hB w190203 hq d w333658 w775185 w595136
    by_cases w070265 : w623087 D (S.w d) (w694462 i u)
    · exact w669307.w152293 hA hS K F D _ w401429 S q0 q hB w190203 hq d w333658 w775185 w070265 w595136
    by_cases hd : S.w d (w694462 i u 0) = n746359 (S.w d) (w694462 i u)
    · exact w669307.w241850 hA hS K F D _ w401429 S q0 q hB w190203 hq d w333658 w775185 w070265 hd
    by_cases h0 : S.w579066 (w694462 i u 0) = n746359 S.w579066 (w694462 i u)
    · exact w669307.w177550 hA hS K F D _ w401429 S q0 q hB w190203 hq d w333658 w775185 w070265 h0 hd
    · exact w669307.w048241 hA hS K F D _ w401429 S q0 q hB w190203 hq d w333658 w775185 w070265 h0
  · by_cases w675658 : w381277 D (S.w d) u
    · obtain ⟨i, hi⟩ := w675658
      have w401429 := w669307.w274894 hu (Equiv.swap 1 i.succ)
      have w775185 : o153732 D (S.w d) (w694462 i u) < f670928 D (S.w d) (w694462 i u) := by
        rw [show w694462 i u = u ∘ Equiv.swap 1 i.succ from rfl, w669307.w847387]; exact hi
      have w528665 : w492462 D (S.w d) (S.δ d) u = w450672 D (S.w d) (S.δ d) (w694462 i u) := by
        rw [← hSd.2.1 (Equiv.swap 1 i.succ)]
        exact (hS K F D _ w401429 (S.w d) (S.δ d) (q d) w682118 (S.ap d) (hq d)).2.2 w775185
      rw [w528665]
      by_cases hN : w623087 D (S.w d) (w694462 i u)
      · exact w669307.w599711 hA hS K F D u hu S q0 q hB w190203 hq d i hi w019127 hN
      by_cases hd : S.w d (w694462 i u 0) = n746359 (S.w d) (w694462 i u)
      · exact w669307.w612635 hA hS K F D u hu S q0 q hB w190203 hq d i hi w019127 hN hd
      · exact w669307.w537393 hA hS K F D u hu S q0 q hB w190203 hq d i hi w019127 hN hd
    · exact w669307.w987720 hA hS K F D u hu S q0 q hB w190203 hq d w675658

end w439130.w559789
