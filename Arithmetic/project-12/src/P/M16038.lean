import P.M60413

noncomputable section

namespace w439130.w559789

open w439130.w469703 w439130.w057554 Polynomial Equiv
open Classical

namespace w902381

theorem w046069 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) : w (u i) ≤ n746359 w u := by
  unfold n746359
  exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem w226919 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) : ∃ i, w (u i) = n746359 w u := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  exact ⟨i, by unfold n746359; exact h.symm⟩

theorem w641135 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    n746359 w (u ∘ σ) = n746359 w u := by
  apply le_antisymm
  · unfold n746359
    exact Finset.sup_le fun i _ => w046069 w u (σ i)
  · conv_lhs => unfold n746359
    refine Finset.sup_le fun i _ => ?_
    have := w046069 w (u ∘ σ) (σ.symm i)
    simpa using this

theorem w596215 {F : Type} [Field F]
    (w : Valuation F Γ) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (k : Fin 4)
    (hk : w (u k) < n746359 w u) :
    ∃ a b, a ≠ b ∧ a ≠ k ∧ b ≠ k ∧ w (u a) = n746359 w u ∧ w (u b) = n746359 w u := by
  obtain ⟨a, ha⟩ := w226919 w u
  have hak : a ≠ k := by rintro rfl; exact absurd ha (ne_of_lt hk)
  by_contra hno
  have hlt : ∀ b ∈ Finset.univ.erase a, w (u b) < n746359 w u := by
    intro b hb
    refine lt_of_le_of_ne (w046069 w u b) fun hb' => hno ⟨a, b, (Finset.ne_of_mem_erase hb).symm,
      hak, fun w051119 => ?_, ha, hb'⟩
    subst w051119
    exact absurd hb' (ne_of_lt hk)
  have w713276 : n746359 w u ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hk)
  have hs := Valuation.map_sum_lt w w713276 hlt
  have heq : u a = -∑ b ∈ Finset.univ.erase a, u b := by
    rw [eq_neg_iff_add_eq_zero, Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
  have h' := ha
  rw [heq, Valuation.map_neg] at h'
  rw [h'] at hs
  exact lt_irrefl _ hs

theorem w581072 : ∀ k a b : Fin 4, a ≠ b → a ≠ k → b ≠ k →
    ∃ σ : Equiv.Perm (Fin 4), σ 0 = k ∧ σ 2 = a ∧ σ 3 = b := by
  decide

theorem w619678 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hsum : ∑ i, u i = 0) (k : Fin 4) :
    ∃ (σ : Equiv.Perm (Fin 4)) (E : F), σ 0 = k ∧ w293445 D w δ q (u ∘ σ) E := by
  by_cases hN : ∃ σ : Equiv.Perm (Fin 4), σ 0 = k ∧ w623087 D w (u ∘ σ)
  · obtain ⟨σ, hσ, hn⟩ := hN
    exact ⟨σ, _, hσ, Or.inl ⟨hn, rfl⟩⟩
  push Not at hN
  have w498994 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = k → ∀ i, ¬ w623087 D w (w694462 i (u ∘ σ)) := by
    intro σ hσ i
    have h0 : ((Equiv.swap 1 i.succ).trans σ) 0 = k := by
      simp only [Equiv.trans_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hσ]
    exact hN _ h0
  by_cases hk : w (u k) = n746359 w u
  · refine ⟨Equiv.swap 0 k, _, by simp, Or.inr ⟨w498994 _ (by simp), Or.inl ⟨?_, rfl⟩⟩⟩
    simp [w641135, hk]
  · have hlt : w (u k) < n746359 w u := lt_of_le_of_ne (w046069 w u k) hk
    obtain ⟨a, b, hab, hak, w051119, ha, hb⟩ := w596215 w u hsum k hlt
    obtain ⟨σ, h0, h2, h3⟩ := w581072 k a b hab hak w051119
    refine ⟨σ, _, h0, Or.inr ⟨w498994 σ h0, Or.inr ⟨?_, ?_, ?_, rfl⟩⟩⟩ <;>
      simp [w641135, h0, h2, h3, ha, hb, hlt]

theorem w452647 (h : w851393 → v652425 → Val fun D u w δ q => ∀ E, w293445 D w δ q u E →
    v885041 w u E ≤ w492462 D w δ u ∧ ∀ (σ : Equiv.Perm (Fin 4)) E', σ 0 = 0 → w293445 D w δ q (u ∘ σ) E' →
      v885041 w u (E - E') ≤ w 2 ^ 49 * w492462 D w δ u) : w419456 := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr
  exact ⟨fun k => w619678 D w δ q u hu.eq k, h hA hS K F D u hu w δ q h2 hap hfr⟩

theorem w274894 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (σ : Equiv.Perm (Fin 4)) :
    w897359 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  w727026 := by
    obtain ⟨i, j, h⟩ := hu.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w944059 {F : Type} (u : Fin 4 → F) : w694462 0 u = u := by
  unfold w694462
  simp

theorem w210832 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold w439130.w559789.pp
  rw [w641135]
  rfl

theorem w847387 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    f670928 D w (u ∘ σ) = f670928 D w u := by
  apply le_antisymm
  · unfold w439130.w559789.f670928
    refine Finset.sup_le fun c _ => ?_
    rw [w210832]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · unfold w439130.w559789.f670928
    refine Finset.sup_le fun c _ => ?_
    have e : pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
      rw [w210832]
      simp only [Equiv.apply_symm_apply]
    rw [e]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))

theorem w852126 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (h : w623087 D w u) : w381277 D w u :=
  ⟨0, by rw [w944059]; exact h.1⟩

theorem w016002 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) : v885041 w u 0 = 0 := by
  simp [v885041]

theorem w649737 (hS : v652425) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : v090508 2 w δ) (hfr : w702175 w δ q) (i : Fin 3)
    (hi : o153732 D w (w694462 i u) < f670928 D w u) : w492462 D w δ u = w450672 D w δ (w694462 i u) := by
  have w573381 : w897359 D (w694462 i u) := w274894 D u hu (Equiv.swap 1 i.succ)
  obtain ⟨-, w063764, -⟩ := hS K F D u hu w δ q h2 hap hfr
  obtain ⟨-, -, hz⟩ := hS K F D (w694462 i u) w573381 w δ q h2 hap hfr
  rw [← w063764 (Equiv.swap 1 i.succ)]
  exact hz (lt_of_lt_of_eq hi (w847387 D w u (Equiv.swap 1 i.succ)).symm)

theorem w523063 (a b c : Γ) (h : a ≤ c * b) : a / b ≤ c := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · exact (div_le_iff₀ (zero_lt_iff.mpr hb)).mpr h

theorem w792327 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : v407895 D (-x) = v407895 D x := by
  unfold v407895
  rw [map_neg, neg_div_neg_eq]

theorem w083579 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x y : F) :
    w403562 D δ (-x) (-y) = w403562 D δ x y + (δ y + δ (-y)) / y / 2 * v407895 D x -
      (δ x + δ (-x)) / x / 2 * v407895 D y := by
  unfold w403562 symbol v407895
  rw [map_neg, map_neg]
  ring

theorem w878351 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) (x : F) : w ((δ x + δ (-x)) / x / 2) ≤ 1 := by
  have h0 : δ 0 = 0 := by
    have := hap.mul 0 0
    simpa using this
  have he : w (δ x + δ (-x)) ≤ w 2 * w x := by
    have := hap.add x (-x)
    rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
    have e : (0 : F) - δ x - δ (-x) = -(δ x + δ (-x)) := by ring
    rwa [e, Valuation.map_neg] at this
  rw [map_div₀, map_div₀]
  refine w523063 _ _ _ (w523063 _ _ _ ?_)
  rw [one_mul]
  exact he

theorem w279056 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (x y : F) :
    w (w403562 D δ (-x) (-y)) ≤ size D w δ x y := by
  have w513829 : w (w403562 D δ x y) ≤ size D w δ x y := le_max_left _ _
  have hx : w (v407895 D x) ≤ size D w δ x y := le_max_of_le_right (le_max_left _ _)
  have hy : w (v407895 D y) ≤ size D w δ x y := le_max_of_le_right (le_max_right _ _)
  rw [w083579]
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ w513829 ?_) ?_
  · rw [map_mul]
    calc _ ≤ 1 * size D w δ x y := mul_le_mul' (w878351 w δ hap y) hx
      _ = _ := one_mul _
  · rw [map_mul]
    calc _ ≤ 1 * size D w δ x y := mul_le_mul' (w878351 w δ hap x) hy
      _ = _ := one_mul _

theorem w228888 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hap : v090508 2 w δ)
    (hfr : w702175 w δ q) (u : Fin 4 → F) :
    w (v674267 D δ q u) ≤ size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2 := by
  have w513829 := w279056 D w δ hap (u 1 / u 3) (u 2 / u 3)
  have hx : w (v407895 D (u 1 / u 3)) ≤ size D w δ (u 1 / u 3) (u 2 / u 3) :=
    le_max_of_le_right (le_max_left _ _)
  have hy : w (v407895 D (u 2 / u 3)) ≤ size D w δ (u 1 / u 3) (u 2 / u 3) :=
    le_max_of_le_right (le_max_right _ _)
  have hq : ∀ g, w (q g / g ^ 2) ≤ 1 := fun g => by
    rw [map_div₀, map_pow]
    exact w523063 _ _ _ (by rw [one_mul]; exact hfr.bound g)
  unfold v674267 v489398
  rw [neg_div, neg_div, w792327, w792327]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_pow]
    exact pow_le_pow_left' w513829 2
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2 :=
          mul_le_mul' (hq _) (pow_le_pow_left' hy 2)
      _ = _ := one_mul _
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2 :=
          mul_le_mul' (hq _) (pow_le_pow_left' hx 2)
      _ = _ := one_mul _
  · rw [map_mul, sq]
    exact mul_le_mul' hx hy

theorem w789433 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u k * u l * (u i * u j)) (hN : n746359 w u ≠ 0) :
    w (∏ m, u m) * w (v407895 D (u i / u j)) ^ 7 ≤ f670928 D w u * n746359 w u ^ 4 := by
  have e : pp D w u i j * n746359 w u ^ 2 = w (u i) * w (u j) * w (v407895 D (u i / u j)) ^ 7 := by
    unfold w439130.w559789.pp
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN), map_mul, map_mul, map_pow]
  have hpp : pp D w u i j ≤ f670928 D w u := by
    unfold w439130.w559789.f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  calc w (∏ m, u m) * w (v407895 D (u i / u j)) ^ 7
        = (w (u k) * w (u l)) * (w (u i) * w (u j) * w (v407895 D (u i / u j)) ^ 7) := by
          rw [hP, map_mul, map_mul, map_mul]; ac_rfl
    _ ≤ n746359 w u ^ 2 * (pp D w u i j * n746359 w u ^ 2) := by
          rw [e, sq]
          exact mul_le_mul' (mul_le_mul' (w046069 w u k) (w046069 w u l)) le_rfl
    _ ≤ n746359 w u ^ 2 * (f670928 D w u * n746359 w u ^ 2) := mul_le_mul' le_rfl (mul_le_mul' hpp le_rfl)
    _ = f670928 D w u * n746359 w u ^ 4 := by
          rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]; ac_rfl

theorem w781968 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hN : n746359 w u ≠ 0) :
    w (∏ m, u m) * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 7 ≤
      max (f670928 D w u) (w648164 D w δ u) * n746359 w u ^ 4 := by
  have w513829 : w (∏ m, u m) * w (w403562 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 ≤
      max (f670928 D w u) (w648164 D w δ u) * n746359 w u ^ 4 := by
    have e : w648164 D w δ u * n746359 w u ^ 4 =
        w (∏ m, u m) * w (w403562 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 := by
      unfold w439130.w559789.w648164
      rw [div_mul_cancel₀ _ (pow_ne_zero 4 hN), map_mul, map_pow]
    rw [← e]
    exact mul_le_mul' (le_max_right _ _) le_rfl
  have hx := (w789433 D w u 1 3 0 2 (by rw [Fin.prod_univ_four]; ring) hN).trans
    (mul_le_mul' (le_max_left (f670928 D w u) (w648164 D w δ u)) le_rfl)
  have hy := (w789433 D w u 2 3 0 1 (by rw [Fin.prod_univ_four]; ring) hN).trans
    (mul_le_mul' (le_max_left (f670928 D w u) (w648164 D w δ u)) le_rfl)
  unfold w439130.w559789.size
  rcases max_choice (w (w403562 D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) with h | h <;> rw [h]
  · exact w513829
  · rcases max_choice (w (v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3))) with h' | h' <;> rw [h']
    · exact hx
    · exact hy

theorem w051253 : Val fun D u w δ q => w (u 0) = n746359 w u →
    v885041 w u (v674267 D δ q u / u 0) ≤ max (f670928 D w u) (w648164 D w δ u) ^ 14 := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr h0
  have hN : n746359 w u ≠ 0 := h0 ▸ (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hS := w781968 D w δ u hN
  have hH := w228888 D w δ q hap hfr u
  have inner : w ((∏ i, u i) ^ 2 * (v674267 D δ q u / u 0) ^ 7 / u 0) ≤
      max (f670928 D w u) (w648164 D w δ u) ^ 2 := by
    rw [show (∏ i, u i) ^ 2 * (v674267 D δ q u / u 0) ^ 7 / u 0 =
        (∏ i, u i) ^ 2 * v674267 D δ q u ^ 7 / u 0 ^ 8 by ring]
    rw [map_div₀, map_mul, map_pow, map_pow, map_pow, h0]
    refine w523063 _ _ _ ?_
    calc w (∏ i, u i) ^ 2 * w (v674267 D δ q u) ^ 7
          ≤ w (∏ i, u i) ^ 2 * (size D w δ (u 1 / u 3) (u 2 / u 3) ^ 2) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left' hH 7)
      _ = (w (∏ i, u i) * size D w δ (u 1 / u 3) (u 2 / u 3) ^ 7) ^ 2 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ (max (f670928 D w u) (w648164 D w δ u) * n746359 w u ^ 4) ^ 2 := pow_le_pow_left' hS 2
      _ = max (f670928 D w u) (w648164 D w δ u) ^ 2 * n746359 w u ^ 8 := by
            rw [mul_pow, ← pow_mul]
  unfold w439130.w559789.v885041
  calc _ ≤ (max (f670928 D w u) (w648164 D w δ u) ^ 2) ^ 7 := pow_le_pow_left' inner 7
    _ = _ := by rw [← pow_mul]

theorem w596274 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) (g : F) : w (δ (-g) + δ g) ≤ w (2 : F) * w g := by
  have h0 : δ 0 = 0 := by
    have h := hap.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, Valuation.map_zero] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have h := hap.add g (-g)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at h
  have e : δ (-g) + δ g = -(0 - δ g - δ (-g)) := by ring
  rw [e, Valuation.map_neg]
  simpa using h

theorem w925883 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (h2 : (2 : F) ≠ 0) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (w403562 D δ (-x) (-y)) ≤ max (w (w403562 D δ x y)) (max (w (v407895 D x)) (w (v407895 D y))) := by
  have e : w403562 D δ (-x) (-y) = w403562 D δ x y + (-((δ (-x) + δ x) / (2 * x)) * v407895 D y +
      (δ (-y) + δ y) / (2 * y) * v407895 D x) := by
    simp only [w403562, symbol, v407895, map_neg]
    field_simp
    ring
  have w503105 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have k : ∀ z : F, z ≠ 0 → w ((δ (-z) + δ z) / (2 * z)) ≤ 1 := by
    intro z hz
    rw [Valuation.map_div, Valuation.map_mul,
      div_le_one₀ (zero_lt_iff.2 (mul_ne_zero w503105 ((Valuation.ne_zero_iff w).2 hz)))]
    exact w596274 w δ hap z
  have hR : w (-((δ (-x) + δ x) / (2 * x)) * v407895 D y + (δ (-y) + δ y) / (2 * y) * v407895 D x) ≤
      max (w (v407895 D x)) (w (v407895 D y)) := by
    apply Valuation.map_add_le
    · rw [Valuation.map_mul, Valuation.map_neg]
      exact (mul_le_of_le_one_left' (k x hx)).trans (le_max_right _ _)
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left' (k y hy)).trans (le_max_left _ _)
  rw [e]
  exact (Valuation.map_add w _ _).trans (max_le_max le_rfl hR)

theorem w018264 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : w702175 w δ q)
    (g h : F) (hg : g ≠ 0) (w767044 : h ≠ 0) :
    w (v489398 D δ q g h) ≤ max (w (w403562 D δ g h)) (max (w (v407895 D g)) (w (v407895 D h))) ^ 2 := by
  have hq : ∀ f : F, f ≠ 0 → w (q f / f ^ 2) ≤ 1 := by
    intro f hf
    rw [Valuation.map_div, Valuation.map_pow,
      div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2 hf)))]
    exact hfr.bound f
  have hj : w (w403562 D δ g h) ≤ max (w (w403562 D δ g h)) (max (w (v407895 D g)) (w (v407895 D h))) :=
    le_max_left _ _
  have w730512 : w (v407895 D g) ≤ max (w (w403562 D δ g h)) (max (w (v407895 D g)) (w (v407895 D h))) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have w638113 : w (v407895 D h) ≤ max (w (w403562 D δ g h)) (max (w (v407895 D g)) (w (v407895 D h))) :=
    (le_max_right _ _).trans (le_max_right _ _)
  unfold v489398
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [Valuation.map_pow]
    exact pow_le_pow_left' hj 2
  · rw [Valuation.map_mul, Valuation.map_pow]
    exact (mul_le_of_le_one_left' (hq g hg)).trans (pow_le_pow_left' w638113 2)
  · rw [Valuation.map_mul, Valuation.map_pow]
    exact (mul_le_of_le_one_left' (hq h w767044)).trans (pow_le_pow_left' w730512 2)
  · rw [Valuation.map_mul, sq]
    exact mul_le_mul' w730512 w638113

theorem w099630 {F : Type} [Field F] (w : Valuation F Γ) {X Y : F} (Z : F)
    (e : X = Y * Z) (w512847 : w Z ≤ 1) : w X ≤ w Y := by
  rw [e, Valuation.map_mul]
  exact mul_le_of_le_one_right' w512847

theorem w466036 {F : Type} [Field F] (w : Valuation F Γ) (c T1 w074002 : F) (M : Γ)
    (h1 : w (c * T1 ^ 7) ≤ M) (h2 : w (c * w074002 ^ 7) ≤ M) : w (c * (T1 + w074002) ^ 7) ≤ M := by
  rcases le_total (w T1) (w w074002) with h | h
  · have hs : w (T1 + w074002) ≤ w w074002 := Valuation.map_add_le w h le_rfl
    refine le_trans ?_ h2
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hs 7)
  · have hs : w (T1 + w074002) ≤ w T1 := Valuation.map_add_le w le_rfl h
    refine le_trans ?_ h1
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hs 7)


theorem w503374 : Val fun D u w δ q => w (u 2) = n746359 w u → w (u 3) = n746359 w u →
    v885041 w u (u 0 * v674267 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + v407895 D (u 1 / u 3) * w868153 D u / u 2) ≤
      max (f670928 D w u) (w648164 D w δ (u ∘ Equiv.swap 0 2)) ^ 14 := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr h2' w977972
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have w279899 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  have hN2 : w (u 2) ≠ 0 := (Valuation.ne_zero_iff w).2 hu2
  have w360284 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hu3
  have w214862 : w (u 0 / u 3) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 w360284), w977972]
    exact w046069 w u 0
  have h13 : w (u 1 / u 3) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 w360284), w977972]
    exact w046069 w u 1
  have h32 : w (u 3 / u 2) ≤ 1 := by
    rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.2 hN2), h2', w977972]
  have hpp : ∀ i j, pp D w u i j = w (u i * u j * v407895 D (u i / u j) ^ 7 / u 3 ^ 2) := by
    intro i j
    unfold w439130.w559789.pp
    rw [Valuation.map_div, Valuation.map_pow, w977972]
  have hep : ∀ i j, w (u i * u j * v407895 D (u i / u j) ^ 7 / u 3 ^ 2) ≤ f670928 D w u := fun i j => by
    rw [← hpp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hs0 : (Equiv.swap (0 : Fin 4) 2) 0 = 2 := by decide
  have hs1 : (Equiv.swap (0 : Fin 4) 2) 1 = 1 := by decide
  have w344415 : (Equiv.swap (0 : Fin 4) 2) 2 = 0 := by decide
  have w874173 : (Equiv.swap (0 : Fin 4) 2) 3 = 3 := by decide
  have hjk : w648164 D w δ (u ∘ Equiv.swap 0 2) =
      w (u 0 * u 1 * u 2 * u 3 * w403562 D δ (u 1 / u 3) (u 0 / u 3) ^ 7 / u 3 ^ 4) := by
    unfold w439130.w559789.w648164
    rw [w641135, Valuation.map_div (x := u 0 * u 1 * u 2 * u 3 * _), Valuation.map_pow, w977972]
    simp only [Fin.prod_univ_four, Function.comp_apply, hs0, hs1, w344415, w874173]
    ring_nf
  have w502788 : v674267 D δ q (u ∘ Equiv.swap 0 2) = v489398 D δ q (-u 1 / u 3) (-u 0 / u 3) := by
    simp only [v674267, Function.comp_apply, hs1, w344415, w874173]
  have w430807 : ∀ x : F, v407895 D (-x) = v407895 D x := by
    intro x
    simp only [v407895, map_neg, neg_div_neg_eq]
  have hH : w (v674267 D δ q (u ∘ Equiv.swap 0 2)) ≤ max (w (w403562 D δ (u 1 / u 3) (u 0 / u 3)))
      (max (w (v407895 D (u 1 / u 3))) (w (v407895 D (u 0 / u 3)))) ^ 2 := by
    rw [w502788]
    refine (w018264 D w δ q hfr _ _ (div_ne_zero (neg_ne_zero.2 hu1) hu3)
      (div_ne_zero (neg_ne_zero.2 hu0) hu3)).trans (pow_le_pow_left' ?_ 2)
    rw [neg_div, neg_div, w430807, w430807]
    exact max_le (w925883 D w δ hap w279899 _ _ (div_ne_zero hu1 hu3)
      (div_ne_zero hu0 hu3)) (le_max_right _ _)
  unfold v885041
  rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul]
  refine pow_le_pow_left' ?_ 7
  have w382967 : ∀ E : F, (∏ i, u i) ^ 2 * E ^ 7 / u 0 =
      u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * E ^ 7 := by
    intro E
    rw [Fin.prod_univ_four]
    field_simp
  rw [w382967]
  apply w466036
  ·
    have e1 : u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 *
        (u 0 * v674267 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2) ^ 7 =
        u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * u 0 ^ 7 / u 2 ^ 14 *
        v674267 D δ q (u ∘ Equiv.swap 0 2) ^ 7 := by
      field_simp
    rw [e1, Valuation.map_mul, Valuation.map_pow]
    refine le_trans (mul_le_mul' le_rfl (pow_le_pow_left' hH 7)) ?_
    have t1 : ∀ Z : F, w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * u 0 ^ 7 / u 2 ^ 14 * Z ^ 14) ≤
        max (f670928 D w u) (w648164 D w δ (u ∘ Equiv.swap 0 2)) ^ 2 →
        w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * u 0 ^ 7 / u 2 ^ 14) * (w Z ^ 2) ^ 7 ≤
        max (f670928 D w u) (w648164 D w δ (u ∘ Equiv.swap 0 2)) ^ 2 := by
      intro Z h
      rw [← pow_mul, ← Valuation.map_pow, ← Valuation.map_mul]
      exact h
    rcases max_choice (w (w403562 D δ (u 1 / u 3) (u 0 / u 3)))
      (max (w (v407895 D (u 1 / u 3))) (w (v407895 D (u 0 / u 3)))) with hm | hm <;> rw [hm]
    · apply t1
      refine le_trans ?_ (pow_le_pow_left' (le_max_right _ _) 2)
      rw [hjk, ← Valuation.map_pow]
      refine w099630 w ((u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 14) ?_ ?_
      · field_simp
      · rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
        exact mul_le_one' (pow_le_one' w214862 6) (pow_le_one' h32 14)
    · rcases max_choice (w (v407895 D (u 1 / u 3))) (w (v407895 D (u 0 / u 3))) with hm' | hm' <;>
        rw [hm']
      · apply t1
        refine le_trans ?_ (pow_le_pow_left' ((hep 1 3).trans (le_max_left _ _)) 2)
        rw [← Valuation.map_pow]
        refine w099630 w ((u 0 / u 3) ^ 8 * (u 3 / u 2) ^ 12) ?_ ?_
        · field_simp
        · rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
          exact mul_le_one' (pow_le_one' w214862 8) (pow_le_one' h32 12)
      · apply t1
        refine le_trans ?_ (pow_le_pow_left' ((hep 0 3).trans (le_max_left _ _)) 2)
        rw [← Valuation.map_pow]
        refine w099630 w ((u 0 / u 3) ^ 6 * (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 12)
          ?_ ?_
        · field_simp
        · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
            Valuation.map_pow]
          exact mul_le_one' (mul_le_one' (pow_le_one' w214862 6) (pow_le_one' h13 2))
            (pow_le_one' h32 12)
  ·
    have e2 : u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * (v407895 D (u 1 / u 3) * w868153 D u / u 2) ^ 7
        = u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * v407895 D (u 1 / u 3) ^ 7 / u 2 ^ 7 * w868153 D u ^ 7 := by
      field_simp
    rw [e2, Valuation.map_mul, Valuation.map_pow]
    have hG : w (w868153 D u) ≤ max (w (v407895 D (u 0 / u 1))) (w (v407895 D (u 2 / u 3))) := by
      unfold w868153
      exact Valuation.map_add w _ _
    refine le_trans (mul_le_mul' le_rfl (pow_le_pow_left' hG 7)) ?_
    have t2 : ∀ (Z : F) (T : Γ), w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 *
        v407895 D (u 1 / u 3) ^ 7 / u 2 ^ 7 * Z ^ 7) ≤ T →
        w (u 0 * u 1 ^ 2 * u 2 ^ 2 * u 3 ^ 2 * v407895 D (u 1 / u 3) ^ 7 / u 2 ^ 7) * w Z ^ 7 ≤ T := by
      intro Z T h
      rw [← Valuation.map_pow, ← Valuation.map_mul]
      exact h
    refine le_trans ?_ ((pow_le_pow_left' (le_max_left _ _) 2).trans_eq' (sq _))
    rcases max_choice (w (v407895 D (u 0 / u 1))) (w (v407895 D (u 2 / u 3))) with hm | hm <;> rw [hm] <;>
      apply t2
    · refine le_trans ?_ (mul_le_mul' (hep 1 3) (hep 0 1))
      rw [← Valuation.map_mul]
      refine w099630 w ((u 3 / u 2) ^ 5) ?_ ?_
      · field_simp
      · rw [Valuation.map_pow]
        exact pow_le_one' h32 5
    · refine le_trans ?_ (mul_le_mul' (hep 1 3) (hep 2 3))
      rw [← Valuation.map_mul]
      refine w099630 w (u 0 / u 3 * (u 1 / u 3) * (u 3 / u 2) ^ 6) ?_ ?_
      · field_simp
      · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
        exact mul_le_one' (mul_le_one' w214862 h13) (pow_le_one' h32 6)

theorem w071038 : w775528 fun {_ F} _ _ _ D u => ∀ δ q : F → F,
    w057948 D δ q u = (((u 0 + u 1) / u 3 * w403562 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
      q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2 +
      q ((u 0 + u 1) / u 3) * v407895 D (-u 1 / u 3) ^ 2 +
      (u 0 + u 1) / u 3 * v407895 D (-u 1 / u 3) * D ((u 0 + u 1) / u 3) +
      u 0 / u 3 * v407895 D (-u 1 / u 3) * v407895 D (u 0 / u 1)) / (u 2 / u 3) ^ 2 := by
  intro K F _ _ _ _ _ D u hu δ q
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have w254759 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hb : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by
    field_simp
    linear_combination hs
  unfold w057948
  dsimp only
  rw [hb, neg_sq]
  congr 1
  unfold v489398 v407895
  simp only [Derivation.leibniz_div, map_add, map_neg, smul_eq_mul]
  field_simp
  ring

theorem w693140 {a b c d : Γ} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  (mul_le_mul_left h1 c).trans (mul_le_mul_right h2 b)

theorem w107031 {x y k : Γ} (hk : k ≠ 0) (h : x * k ≤ y * k) : x ≤ y :=
  (mul_le_mul_iff_left₀ (zero_lt_iff.2 hk)).1 h

theorem w515663 {a c M s t : Γ} (hst : s ≤ t) (h : c ^ 4 * t ^ 7 ≤ M * a ^ 4) :
    c ^ 4 * s ^ 7 ≤ M * a ^ 4 :=
  le_trans (mul_le_mul_right (pow_le_pow_left' hst 7) _) h

theorem w016678 {a b c : Γ} (hba : b ≤ a) (hbc : b ≤ c) (i : ℕ) (hi : i ≤ 7) :
    b ^ 7 ≤ a ^ i * c ^ (7 - i) := by
  have e : b ^ 7 = b ^ i * b ^ (7 - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
  rw [e]
  exact w693140 (pow_le_pow_left' hba i) (pow_le_pow_left' hbc _)

theorem w759184 {a c N b e w955852 s Z : Γ} (hN : N = max a c) (hs : s * N = min a c)
    (hba : b ≤ a) (hbc : b ≤ c) (w853896 : a * c * w955852 ^ 7 ≤ e * N ^ 2)
    (w512847 : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) :
    (a * c * w955852 ^ 7) ^ 2 * b ^ 14 ≤ Z * a ^ 4 * (a ^ 2 * c ^ 12) := by
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    rw [min_eq_right hca] at hs
    subst N
    calc (a * c * w955852 ^ 7) ^ 2 * b ^ 14 ≤ (e * a ^ 2) ^ 2 * b ^ 14 :=
          mul_le_mul_left (pow_le_pow_left' w853896 2) _
      _ = Z * s ^ 5 * a ^ 7 * (a ^ 4 * b ^ 7) := by
          rw [w512847]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * a ^ 4 * ((s * a) ^ 5 * (a ^ 2 * b ^ 7)) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * a ^ 4 * (c ^ 5 * (a ^ 2 * b ^ 7)) := by rw [hs]
      _ ≤ Z * a ^ 4 * (c ^ 5 * (a ^ 2 * c ^ 7)) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' hbc 7) _) _) _
      _ = Z * a ^ 4 * (a ^ 2 * c ^ 12) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
  · rw [max_eq_right hac] at hN
    rw [min_eq_left hac] at hs
    subst N
    have w616095 := w016678 hba hbc 1 (by norm_num)
    calc (a * c * w955852 ^ 7) ^ 2 * b ^ 14 ≤ (e * c ^ 2) ^ 2 * b ^ 14 :=
          mul_le_mul_left (pow_le_pow_left' w853896 2) _
      _ = Z * s ^ 5 * c ^ 7 * (c ^ 4 * b ^ 7) := by
          rw [w512847]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * ((s * c) ^ 5 * (c ^ 6 * b ^ 7)) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ = Z * (a ^ 5 * (c ^ 6 * b ^ 7)) := by rw [hs]
      _ ≤ Z * (a ^ 5 * (c ^ 6 * (a ^ 1 * c ^ (7 - 1)))) :=
          mul_le_mul_right (mul_le_mul_right (mul_le_mul_right w616095 _) _) _
      _ = Z * a ^ 4 * (a ^ 2 * c ^ 12) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          norm_num
          abel

theorem w532692 {a c N b e w955852 s Z M t : Γ} (ha : a ≠ 0) (hc : c ≠ 0) (hN : N = max a c)
    (hs : s * N = min a c) (hba : b ≤ a) (hbc : b ≤ c) (w853896 : a * c * w955852 ^ 7 ≤ e * N ^ 2)
    (w512847 : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) (w476979 : Z ≤ M) (ht : c ^ 2 * t ≤ b ^ 2 * w955852 ^ 2) :
    c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  apply w107031 (k := a ^ 2 * c ^ 12) (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc))
  calc c ^ 4 * t ^ 7 * (a ^ 2 * c ^ 12) = (c ^ 2 * t) ^ 7 * (a ^ 2 * c ^ 2) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
    _ ≤ (b ^ 2 * w955852 ^ 2) ^ 7 * (a ^ 2 * c ^ 2) := mul_le_mul_left (pow_le_pow_left' ht 7) _
    _ = (a * c * w955852 ^ 7) ^ 2 * b ^ 14 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
    _ ≤ Z * a ^ 4 * (a ^ 2 * c ^ 12) := w759184 hN hs hba hbc w853896 w512847
    _ ≤ M * a ^ 4 * (a ^ 2 * c ^ 12) := mul_le_mul_left (mul_le_mul_left w476979 _) _

theorem w290116 {a c N b e n w191182 w955852 w419661 s Z M t : Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hs : s * N = min a c) (hba : b ≤ a) (hbc : b ≤ c) (w713276 : n ≤ e)
    (w722008 : a ^ 2 * w191182 ^ 7 ≤ n * N ^ 2) (H23 : c ^ 2 * w419661 ^ 7 ≤ n * N ^ 2)
    (w853896 : a * c * w955852 ^ 7 ≤ e * N ^ 2) (w932084 : c * w419661 ≤ max (b * w955852) (a * w191182))
    (w512847 : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) (hM1 : e * n ≤ M) (w476979 : Z ≤ M)
    (ht : t ≤ w419661 ^ 2) : c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  refine w515663 ht ?_
  have hT := w759184 hN hs hba hbc w853896 w512847
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    subst N
    calc c ^ 4 * (w419661 ^ 2) ^ 7 = (c ^ 2 * w419661 ^ 7) ^ 2 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ (n * a ^ 2) ^ 2 := pow_le_pow_left' H23 2
      _ = n * n * a ^ 4 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ M * a ^ 4 := mul_le_mul_left ((mul_le_mul_left w713276 _).trans hM1) _
  · rw [max_eq_right hac] at hN
    subst N
    rcases le_max_iff.1 w932084 with h | h
    · apply w107031 (k := a ^ 2 * c ^ 12)
        (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc))
      calc c ^ 4 * (w419661 ^ 2) ^ 7 * (a ^ 2 * c ^ 12) = (c * w419661) ^ 14 * (a ^ 2 * c ^ 2) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (b * w955852) ^ 14 * (a ^ 2 * c ^ 2) := mul_le_mul_left (pow_le_pow_left' h 14) _
        _ = (a * c * w955852 ^ 7) ^ 2 * b ^ 14 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ Z * a ^ 4 * (a ^ 2 * c ^ 12) := hT
        _ ≤ M * a ^ 4 * (a ^ 2 * c ^ 12) := mul_le_mul_left (mul_le_mul_left w476979 _) _
    · apply w107031 (k := c ^ 10) (pow_ne_zero _ hc)
      calc c ^ 4 * (w419661 ^ 2) ^ 7 * c ^ 10 = (c * w419661) ^ 14 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (a * w191182) ^ 14 := pow_le_pow_left' h 14
        _ = (a ^ 2 * w191182 ^ 7) ^ 2 * a ^ 10 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (n * c ^ 2) ^ 2 * a ^ 10 := mul_le_mul_left (pow_le_pow_left' w722008 2) _
        _ = n * (a ^ 6 * c ^ 4) * (n * a ^ 4) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ e * (c ^ 6 * c ^ 4) * (n * a ^ 4) :=
          mul_le_mul_left (w693140 w713276 (mul_le_mul_left (pow_le_pow_left' hac 6) _)) _
        _ = e * n * a ^ 4 * c ^ 10 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ M * a ^ 4 * c ^ 10 := mul_le_mul_left (mul_le_mul_left hM1 _) _

theorem w441638 {a c N b e n w955852 w419661 M t : Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hba : b ≤ a) (hbc : b ≤ c)
    (H23 : c ^ 2 * w419661 ^ 7 ≤ n * N ^ 2) (w853896 : a * c * w955852 ^ 7 ≤ e * N ^ 2) (hM1 : e * n ≤ M)
    (ht : c * t ≤ b * w955852 * w419661) : c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  apply w107031 (k := a * c ^ 10) (mul_ne_zero ha (pow_ne_zero _ hc))
  have key : c ^ 4 * t ^ 7 * (a * c ^ 10) ≤ a * c * w955852 ^ 7 * (c ^ 2 * w419661 ^ 7) * (b ^ 7 * c ^ 4) :=
    calc c ^ 4 * t ^ 7 * (a * c ^ 10) = (c * t) ^ 7 * (a * c ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ (b * w955852 * w419661) ^ 7 * (a * c ^ 7) := mul_le_mul_left (pow_le_pow_left' ht 7) _
      _ = a * c * w955852 ^ 7 * (c ^ 2 * w419661 ^ 7) * (b ^ 7 * c ^ 4) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
  refine key.trans ?_
  refine le_trans ?_ (mul_le_mul_left (mul_le_mul_left hM1 _) _)
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    subst N
    have w616095 := w016678 hba hbc 1 (by norm_num)
    calc a * c * w955852 ^ 7 * (c ^ 2 * w419661 ^ 7) * (b ^ 7 * c ^ 4)
        ≤ e * a ^ 2 * (n * a ^ 2) * (a ^ 1 * c ^ (7 - 1) * c ^ 4) :=
          w693140 (w693140 w853896 H23) (mul_le_mul_left w616095 _)
      _ = e * n * a ^ 4 * (a * c ^ 10) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          norm_num
          abel
  · rw [max_eq_right hac] at hN
    subst N
    have w616095 := w016678 hba hbc 5 (by norm_num)
    calc a * c * w955852 ^ 7 * (c ^ 2 * w419661 ^ 7) * (b ^ 7 * c ^ 4)
        ≤ e * c ^ 2 * (n * c ^ 2) * (a ^ 5 * c ^ (7 - 5) * c ^ 4) :=
          w693140 (w693140 w853896 H23) (mul_le_mul_left w616095 _)
      _ = e * n * a ^ 4 * (a * c ^ 10) := by
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          norm_num
          abel

theorem w879640 {a c N b e n w191182 w955852 w419661 s Z M t : Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hs : s * N = min a c) (w722008 : a ^ 2 * w191182 ^ 7 ≤ n * N ^ 2)
    (H23 : c ^ 2 * w419661 ^ 7 ≤ n * N ^ 2) (w853896 : a * c * w955852 ^ 7 ≤ e * N ^ 2)
    (w774279 : a * w191182 ≤ max (b * w955852) (c * w419661)) (w512847 : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2)
    (hM1 : e * n ≤ M) (w476979 : Z ≤ M) (ht : c * t ≤ a * w955852 * w191182) :
    c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  rcases le_total c a with hca | hac
  · rw [max_eq_left hca] at hN
    rw [min_eq_right hca] at hs
    subst N
    rcases le_max_iff.1 w774279 with h | h
    · apply w107031 (k := a ^ 2 * c ^ 9)
        (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hc))
      calc c ^ 4 * t ^ 7 * (a ^ 2 * c ^ 9) = (c * t) ^ 7 * (a ^ 2 * c ^ 6) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (a * w955852 * w191182) ^ 7 * (a ^ 2 * c ^ 6) := mul_le_mul_left (pow_le_pow_left' ht 7) _
        _ = (a * w191182) ^ 7 * (w955852 ^ 7 * a ^ 2 * c ^ 6) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (b * w955852) ^ 7 * (w955852 ^ 7 * a ^ 2 * c ^ 6) := mul_le_mul_left (pow_le_pow_left' h 7) _
        _ = (a * c * w955852 ^ 7) ^ 2 * (b ^ 7 * c ^ 4) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (e * a ^ 2) ^ 2 * (b ^ 7 * c ^ 4) := mul_le_mul_left (pow_le_pow_left' w853896 2) _
        _ = Z * s ^ 5 * a ^ 7 * (a ^ 4 * c ^ 4) := by
          rw [w512847]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
        _ = Z * a ^ 4 * ((s * a) ^ 5 * (a ^ 2 * c ^ 4)) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ = Z * a ^ 4 * (c ^ 5 * (a ^ 2 * c ^ 4)) := by rw [hs]
        _ = Z * a ^ 4 * (a ^ 2 * c ^ 9) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ M * a ^ 4 * (a ^ 2 * c ^ 9) := mul_le_mul_left (mul_le_mul_left w476979 _) _
    · apply w107031 (k := a * c ^ 10) (mul_ne_zero ha (pow_ne_zero _ hc))
      calc c ^ 4 * t ^ 7 * (a * c ^ 10) = (c * t) ^ 7 * (a * c ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (a * w955852 * w191182) ^ 7 * (a * c ^ 7) := mul_le_mul_left (pow_le_pow_left' ht 7) _
        _ = (a * w191182) ^ 7 * (w955852 ^ 7 * a * c ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ (c * w419661) ^ 7 * (w955852 ^ 7 * a * c ^ 7) := mul_le_mul_left (pow_le_pow_left' h 7) _
        _ = a * c * w955852 ^ 7 * (c ^ 2 * w419661 ^ 7) * (c * c ^ 10) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ e * a ^ 2 * (n * a ^ 2) * (a * c ^ 10) :=
          w693140 (w693140 w853896 H23) (mul_le_mul_left hca _)
        _ = e * n * a ^ 4 * (a * c ^ 10) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
        _ ≤ M * a ^ 4 * (a * c ^ 10) := mul_le_mul_left (mul_le_mul_left hM1 _) _
  · rw [max_eq_right hac] at hN
    subst N
    apply w107031 (k := c ^ 7) (pow_ne_zero _ hc)
    calc c ^ 4 * t ^ 7 * c ^ 7 = (c * t) ^ 7 * c ^ 4 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ (a * w955852 * w191182) ^ 7 * c ^ 4 := mul_le_mul_left (pow_le_pow_left' ht 7) _
      _ = a * c * w955852 ^ 7 * (a ^ 2 * w191182 ^ 7) * (a ^ 4 * c ^ 3) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ e * c ^ 2 * (n * c ^ 2) * (a ^ 4 * c ^ 3) :=
          mul_le_mul_left (w693140 w853896 w722008) _
      _ = e * n * a ^ 4 * c ^ 7 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ M * a ^ 4 * c ^ 7 := mul_le_mul_left (mul_le_mul_left hM1 _) _

theorem w957758 {a c N b e n w191182 w955852 w419661 s Z M t j w541482 : Γ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hN : N = max a c) (hs : s * N = min a c) (hba : b ≤ a) (hbc : b ≤ c) (w713276 : n ≤ e)
    (w722008 : a ^ 2 * w191182 ^ 7 ≤ n * N ^ 2) (H23 : c ^ 2 * w419661 ^ 7 ≤ n * N ^ 2)
    (w853896 : a * c * w955852 ^ 7 ≤ e * N ^ 2) (w932084 : c * w419661 ≤ max (b * w955852) (a * w191182))
    (w512847 : Z * s ^ 5 * N ^ 7 = b ^ 7 * e ^ 2) (hjs : w541482 = a ^ 2 * c ^ 2 * j ^ 7 * N ^ 3)
    (hM1 : e * n ≤ M) (w476979 : Z ≤ M) (w691808 : w541482 ^ 2 ≤ M)
    (ht : t ≤ max (j * a) w419661 ^ 2) : c ^ 4 * t ^ 7 ≤ M * a ^ 4 := by
  rcases max_choice (j * a) w419661 with h | h <;> rw [h] at ht
  · have haN : a ≤ N := hN ▸ le_max_left a c
    calc c ^ 4 * t ^ 7 ≤ c ^ 4 * ((j * a) ^ 2) ^ 7 := mul_le_mul_right (pow_le_pow_left' ht 7) _
      _ = c ^ 4 * j ^ 14 * a ^ 8 * a ^ 6 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
      _ ≤ c ^ 4 * j ^ 14 * a ^ 8 * N ^ 6 := mul_le_mul_right (pow_le_pow_left' haN 6) _
      _ = w541482 ^ 2 * a ^ 4 := by
          rw [hjs]
          apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_pow]
          abel
      _ ≤ M * a ^ 4 := mul_le_mul_left w691808 _
  · exact w290116 ha hc hN hs hba hbc w713276 w722008 H23 w853896 w932084 w512847 hM1 w476979 ht

theorem w043122 {a c t M : Γ} (ha : a ≠ 0) (h : c ^ 4 * t ^ 7 ≤ M * a ^ 4) :
    (a * a * c * c) ^ 2 * (t / a) ^ 7 / a ≤ M := by
  rw [div_le_iff₀ (zero_lt_iff.2 ha), div_pow, mul_div_assoc',
    div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 7 ha))]
  calc (a * a * c * c) ^ 2 * t ^ 7 = a ^ 4 * (c ^ 4 * t ^ 7) := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel
    _ ≤ a ^ 4 * (M * a ^ 4) := mul_le_mul_right h _
    _ = M * a * a ^ 7 := by
              apply Additive.ofMul.injective
              simp only [ofMul_mul, ofMul_pow]
              abel

theorem w821955 {F : Type} [Field F] (w : Valuation F Γ) {a c M : Γ} {x y : F}
    (hx : c ^ 4 * w x ^ 7 ≤ M * a ^ 4) (hy : c ^ 4 * w y ^ 7 ≤ M * a ^ 4) :
    c ^ 4 * w (x + y) ^ 7 ≤ M * a ^ 4 := by
  rcases le_total (w x) (w y) with h | h
  · exact w515663 ((w.map_add x y).trans (max_le h le_rfl)) hy
  · exact w515663 ((w.map_add x y).trans (max_le le_rfl h)) hx

theorem w380664 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : v407895 D (g / h) = D g / g - D h / h := by
  unfold v407895
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem w687363 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : v407895 D (-g) = v407895 D g := by
  unfold v407895
  rw [map_neg, neg_div_neg_eq]

theorem w915410 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g : F} (hg : g ≠ 0) : D g = g * v407895 D g := by
  unfold v407895
  rw [mul_div_cancel₀ _ hg]

theorem w304771 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {x b : F} (hx : x ≠ 0) (hb : b ≠ 0) (h2 : (2 : F) ≠ 0) :
    w403562 D δ (-x) b = w403562 D δ x b - (δ (-x) + δ x) / 2 * D b / x / b := by
  unfold w403562 symbol
  rw [map_neg]
  generalize δ (-x) = A
  generalize δ x = B
  generalize δ b = C
  generalize D b = E
  generalize D x = G
  field_simp
  ring

theorem w140516 : w851393 → v652425 → Val fun D u w δ q => w623087 D w u →
    v885041 w u ((((u 0 + u 1) / u 3 * w403562 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
      q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2 +
      q ((u 0 + u 1) / u 3) * v407895 D (-u 1 / u 3) ^ 2 +
      (u 0 + u 1) / u 3 * v407895 D (-u 1 / u 3) * D ((u 0 + u 1) / u 3) +
      u 0 / u 3 * v407895 D (-u 1 / u 3) * v407895 D (u 0 / u 1)) / (u 2 / u 3) ^ 2 / u 0) ≤ w450672 D w δ u := by
  intro _ _ K F _ _ _ _ _ D u hu w δ q h2 hap hfr w993545
  obtain ⟨-, hb1, w924906⟩ := id w993545
  have w713276 := hu.ne
  have w122819 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hbe : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have w279899 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have hw1 : w (u 1) = w (u 0) := by
    have e : u 0 = (u 0 + u 1) + -u 1 := by ring
    have h := Valuation.map_add_eq_of_lt_right w (x := u 0 + u 1) (y := -u 1)
      (by rwa [Valuation.map_neg])
    rw [← e, Valuation.map_neg] at h
    exact h.symm
  have w503105 : w (u 2) = w (u 3) := by
    have e : u 2 = -(u 0 + u 1) + -u 3 := by linear_combination w122819
    have h := Valuation.map_add_eq_of_lt_right w (x := -(u 0 + u 1)) (y := -u 3)
      (by rwa [Valuation.map_neg, Valuation.map_neg])
    rw [← e, Valuation.map_neg] at h
    exact h
  have ha0 : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (w713276 0)
  have hc0 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (w713276 3)
  have w631487 : n746359 w u = max (w (u 0)) (w (u 3)) := by
    apply le_antisymm
    · obtain ⟨i, hi⟩ := w226919 w u
      rw [← hi]
      fin_cases i <;> simp [hw1, w503105]
    · exact max_le (w046069 w u 0) (w046069 w u 3)
  have w595136 : n746359 w u ≠ 0 := by
    rw [w631487]
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ha0) (le_max_left _ _))
  have hpp : ∀ i j, w (u i * u j * v407895 D (u i / u j) ^ 7) = w439130.w559789.pp D w u i j * n746359 w u ^ 2 :=
    fun i j => by
      unfold w439130.w559789.pp
      exact (div_mul_cancel₀ _ (pow_ne_zero _ w595136)).symm
  have hep : ∀ i j, w439130.w559789.pp D w u i j ≤ w439130.w559789.f670928 D w u := fun i j => by
    unfold w439130.w559789.f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))
  have w264723 : w439130.w559789.o153732 D w u ≤ w439130.w559789.f670928 D w u := by
    unfold w439130.w559789.o153732
    exact max_le (hep 0 1) (hep 2 3)
  have w722008 : w (u 0) ^ 2 * w (v407895 D (u 0 / u 1)) ^ 7 ≤ w439130.w559789.o153732 D w u * n746359 w u ^ 2 := by
    have h := hpp 0 1
    rw [map_mul, map_mul, map_pow, hw1] at h
    rw [pow_two, h]
    exact mul_le_mul_left (by unfold w439130.w559789.o153732; exact le_max_left _ _) _
  have H23 : w (u 3) ^ 2 * w (v407895 D (u 2 / u 3)) ^ 7 ≤ w439130.w559789.o153732 D w u * n746359 w u ^ 2 := by
    have h := hpp 2 3
    rw [map_mul, map_mul, map_pow, w503105] at h
    rw [pow_two, h]
    exact mul_le_mul_left (by unfold w439130.w559789.o153732; exact le_max_right _ _) _
  have w853896 : w (u 0) * w (u 3) * w (v407895 D (u 1 / u 3)) ^ 7 ≤ w439130.w559789.f670928 D w u * n746359 w u ^ 2 := by
    have h := hpp 1 3
    rw [map_mul, map_mul, map_pow, hw1] at h
    rw [h]
    exact mul_le_mul_left (hep 1 3) _
  have w890153 : v081207 w u * n746359 w u = min (w (u 0)) (w (u 3)) := by
    unfold w439130.w469703.v081207
    rw [hw1, w503105, max_self, max_self]
    exact div_mul_cancel₀ _ w595136
  have w863007 : v081207 w u ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at w890153
    rcases min_choice (w (u 0)) (w (u 3)) with h | h <;> rw [h] at w890153
    · exact ha0 w890153.symm
    · exact hc0 w890153.symm
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, w122819, map_zero]
  have w759487 : (u 0 + u 1) * v407895 D (u 1 / u 3) + u 0 * v407895 D (u 0 / u 1) +
      u 2 * v407895 D (u 2 / u 3) = 0 := by
    have h0 := w713276 0
    have h1 := w713276 1
    have h2' := w713276 2
    have h3 := w713276 3
    rw [w380664 D h1 h3, w380664 D h0 h1, w380664 D h2' h3]
    calc (u 0 + u 1) * (D (u 1) / u 1 - D (u 3) / u 3) + u 0 * (D (u 0) / u 0 - D (u 1) / u 1) +
          u 2 * (D (u 2) / u 2 - D (u 3) / u 3)
        = D (u 0) + D (u 1) + D (u 2) - (u 0 + u 1 + u 2) * (D (u 3) / u 3) := by
          field_simp
          ring
      _ = D (u 0) + D (u 1) + D (u 2) + u 3 * (D (u 3) / u 3) := by
          rw [show u 0 + u 1 + u 2 = -u 3 by linear_combination w122819]
          ring
      _ = 0 := by rw [mul_div_cancel₀ _ h3, hD]
  have w774279 : w (u 0) * w (v407895 D (u 0 / u 1)) ≤
      max (w (u 0 + u 1) * w (v407895 D (u 1 / u 3))) (w (u 3) * w (v407895 D (u 2 / u 3))) := by
    have e : u 0 * v407895 D (u 0 / u 1) =
        -((u 0 + u 1) * v407895 D (u 1 / u 3) + u 2 * v407895 D (u 2 / u 3)) := by linear_combination w759487
    rw [← w503105, ← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
    exact w.map_add _ _
  have w932084 : w (u 3) * w (v407895 D (u 2 / u 3)) ≤
      max (w (u 0 + u 1) * w (v407895 D (u 1 / u 3))) (w (u 0) * w (v407895 D (u 0 / u 1))) := by
    have e : u 2 * v407895 D (u 2 / u 3) =
        -((u 0 + u 1) * v407895 D (u 1 / u 3) + u 0 * v407895 D (u 0 / u 1)) := by linear_combination w759487
    rw [← w503105, ← map_mul, e, Valuation.map_neg, ← map_mul, ← map_mul]
    exact w.map_add _ _
  have hjs : w439130.w559789.w541482 D w δ u =
      w (u 0) ^ 2 * w (u 3) ^ 2 * w (w793085 D δ u) ^ 7 * n746359 w u ^ 3 := by
    unfold w439130.w559789.w541482
    simp only [w993545, ↓reduceIte]
    rw [map_mul, map_pow, Fin.prod_univ_four, map_mul, map_mul, map_mul, hw1, w503105]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_pow]
    abel
  have w512847 : (w (u 0 + u 1) / n746359 w u) ^ 7 * w439130.w559789.f670928 D w u ^ 2 / v081207 w u ^ 5 * v081207 w u ^ 5 *
      n746359 w u ^ 7 = w (u 0 + u 1) ^ 7 * w439130.w559789.f670928 D w u ^ 2 := by
    rw [div_mul_cancel₀ _ (pow_ne_zero 5 w863007), div_pow, mul_right_comm,
      div_mul_cancel₀ _ (pow_ne_zero 7 w595136)]
  have w522544 : δ 0 = 0 := by
    have h := hap.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have hx0 : u 1 / u 3 ≠ 0 := div_ne_zero (w713276 1) (w713276 3)
  have w992106 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero hbe (w713276 3)
  have w803544 : w (u 2 / u 3) = 1 := by rw [map_div₀, w503105, div_self hc0]
  have w826361 : D ((u 0 + u 1) / u 3) = -D (u 2 / u 3) := by
    have e : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
      field_simp [w713276 3]
      linear_combination w122819
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
  have w347625 : w (D ((u 0 + u 1) / u 3)) = w (v407895 D (u 2 / u 3)) := by
    rw [w826361, Valuation.map_neg, w915410 D (div_ne_zero (w713276 2) (w713276 3)), map_mul, w803544,
      one_mul]
  have hom : v407895 D (-u 1 / u 3) = v407895 D (u 1 / u 3) := by rw [neg_div, w687363]
  have hwb : w ((u 0 + u 1) / u 3) = w (u 0 + u 1) / w (u 3) := map_div₀ _ _ _
  have w064173 : 0 < w (2 : F) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 w279899)
  have w038255 : w ((u 0 + u 1) / u 3 * w403562 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      max (w (w793085 D δ u) * w (u 0)) (w (v407895 D (u 2 / u 3))) := by
    have e : (u 0 + u 1) / u 3 * w403562 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) = w793085 D δ u * u 1 -
        (δ (-(u 1 / u 3)) + δ (u 1 / u 3)) / 2 * D ((u 0 + u 1) / u 3) / (u 1 / u 3) := by
      rw [neg_div, w304771 D δ hx0 w992106 w279899, mul_sub]
      unfold w793085
      congr 1
      · field_simp [w713276 1, w713276 3]
      · field_simp [w713276 1, w713276 3, hbe]
    have hs : w (δ (-(u 1 / u 3)) + δ (u 1 / u 3)) ≤ w 2 * w (u 1 / u 3) := by
      have h := hap.add (u 1 / u 3) (-(u 1 / u 3))
      rw [add_neg_cancel, w522544, Valuation.map_neg, max_self] at h
      have e' : (0 : F) - δ (u 1 / u 3) - δ (-(u 1 / u 3)) =
          -(δ (-(u 1 / u 3)) + δ (u 1 / u 3)) := by ring
      rwa [e', Valuation.map_neg] at h
    have w032394 : w ((δ (-(u 1 / u 3)) + δ (u 1 / u 3)) / 2 * D ((u 0 + u 1) / u 3) / (u 1 / u 3)) ≤
        w (v407895 D (u 2 / u 3)) := by
      have hx : w (u 1 / u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 hx0
      have hh : w ((δ (-(u 1 / u 3)) + δ (u 1 / u 3)) / 2) ≤ w (u 1 / u 3) := by
        rw [map_div₀, div_le_iff₀ w064173, mul_comm]
        exact hs
      rw [map_div₀, map_mul, w347625, div_le_iff₀ (zero_lt_iff.2 hx), mul_comm _ (w (u 1 / u 3))]
      exact mul_le_mul_left hh _
    rw [e, ← hw1, ← map_mul]
    exact (w.map_sub _ _).trans (max_le_max le_rfl w032394)
  have h1 : w (u 3) ^ 4 *
      w (((u 0 + u 1) / u 3 * w403562 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) ^ 7 ≤
      max (max (w439130.w559789.f670928 D w u * w439130.w559789.o153732 D w u)
        ((w (u 0 + u 1) / n746359 w u) ^ 7 * w439130.w559789.f670928 D w u ^ 2 / v081207 w u ^ 5))
        (w439130.w559789.w541482 D w δ u ^ 2) * w (u 0) ^ 4 := by
    rw [map_pow]
    exact w957758 ha0 hc0 w631487 w890153 (le_of_lt (hw1 ▸ hb1)) (le_of_lt w924906) w264723 w722008 H23 w853896 w932084
      w512847 hjs (le_max_of_le_left (le_max_left _ _)) (le_max_of_le_left (le_max_right _ _))
      (le_max_right _ _) (pow_le_pow_left' w038255 2)
  set M := max (max (w439130.w559789.f670928 D w u * w439130.w559789.o153732 D w u)
        ((w (u 0 + u 1) / n746359 w u) ^ 7 * w439130.w559789.f670928 D w u ^ 2 / v081207 w u ^ 5))
        (w439130.w559789.w541482 D w δ u ^ 2) with hM
  have hM1 : w439130.w559789.f670928 D w u * w439130.w559789.o153732 D w u ≤ M := le_max_of_le_left (le_max_left _ _)
  have w476979 : (w (u 0 + u 1) / n746359 w u) ^ 7 * w439130.w559789.f670928 D w u ^ 2 / v081207 w u ^ 5 ≤ M :=
    le_max_of_le_left (le_max_right _ _)
  have hba : w (u 0 + u 1) ≤ w (u 0) := le_of_lt (hw1 ▸ hb1)
  have hbc : w (u 0 + u 1) ≤ w (u 3) := le_of_lt w924906
  have h2' : w (u 3) ^ 4 * w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    have w416294 : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (w713276 1)) (w713276 3)
    have hq : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2) ≤ 1 := by
      rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2
        ((Valuation.ne_zero_iff w).2 w416294)))]
      exact hfr.bound _
    refine w290116 ha0 hc0 w631487 w890153 hba hbc w264723 w722008 H23 w853896 w932084 w512847 hM1 w476979 ?_
    rw [map_mul, map_pow, w347625]
    exact (mul_le_mul_left hq _).trans (one_mul _).le
  have h3 : w (u 3) ^ 4 * w (q ((u 0 + u 1) / u 3) * v407895 D (-u 1 / u 3) ^ 2) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    refine w532692 ha0 hc0 w631487 w890153 hba hbc w853896 w512847 w476979 ?_
    rw [map_mul, map_pow, hom, ← mul_assoc]
    refine mul_le_mul_left ?_ _
    calc w (u 3) ^ 2 * w (q ((u 0 + u 1) / u 3)) ≤ w (u 3) ^ 2 * w ((u 0 + u 1) / u 3) ^ 2 :=
          mul_le_mul_right (hfr.bound _) _
      _ = w (u 0 + u 1) ^ 2 := by rw [hwb, ← mul_pow, mul_div_cancel₀ _ hc0]
  have h4 : w (u 3) ^ 4 * w ((u 0 + u 1) / u 3 * v407895 D (-u 1 / u 3) * D ((u 0 + u 1) / u 3)) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    refine w441638 ha0 hc0 w631487 hba hbc H23 w853896 hM1 (le_of_eq ?_)
    rw [map_mul, map_mul, hom, w347625, hwb, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hc0]
  have h5 : w (u 3) ^ 4 * w (u 0 / u 3 * v407895 D (-u 1 / u 3) * v407895 D (u 0 / u 1)) ^ 7 ≤
      M * w (u 0) ^ 4 := by
    refine w879640 ha0 hc0 w631487 w890153 w722008 H23 w853896 w774279 w512847 hM1 w476979 (le_of_eq ?_)
    rw [map_mul, map_mul, hom, map_div₀, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hc0]
  have hX :=
    w821955 w (w821955 w (w821955 w (w821955 w h1 h2') h3) h4) h5
  have w699649 : M ^ 7 ≤ w439130.w559789.w450672 D w δ u := by
    unfold w439130.w559789.w450672
    rcases max_choice (max (w439130.w559789.f670928 D w u * w439130.w559789.o153732 D w u)
        ((w (u 0 + u 1) / n746359 w u) ^ 7 * w439130.w559789.f670928 D w u ^ 2 / v081207 w u ^ 5))
        (w439130.w559789.w541482 D w δ u ^ 2) with h | h <;> rw [hM, h]
    · rcases max_choice (w439130.w559789.f670928 D w u * w439130.w559789.o153732 D w u)
        ((w (u 0 + u 1) / n746359 w u) ^ 7 * w439130.w559789.f670928 D w u ^ 2 / v081207 w u ^ 5) with h' | h' <;>
        rw [h']
      · exact le_max_of_le_left (le_max_left _ _)
      · exact le_max_of_le_left (le_max_right _ _)
    · rw [← pow_mul]
      exact le_max_of_le_right (le_max_right _ _)
  unfold v885041
  simp only [map_div₀, map_mul, map_pow, Fin.prod_univ_four, hw1, w503105, div_self hc0, one_pow,
    div_one]
  exact le_trans (pow_le_pow_left' (w043122 ha0 hX) 7) w699649

theorem w975641 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simp only [zero_mul, mul_zero, map_zero, sub_zero] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem w379135 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [one_mul, mul_one, map_one, Nat.cast_ofNat] at h
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem w236560 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hap.add 1 (-1)
  rw [add_neg_cancel, w975641 w δ hap] at h
  simp only [Valuation.map_neg, map_one, max_self, mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) (w379135 w δ hap)

theorem w298849 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : (2 : F) ≠ 0) (c z : F)
    (hc : c ≠ 0) (hz : z ≠ 0) (w058356 : D c = 0) (hwc : w c = 1) (hδ : w (δ c) ≤ w 2) :
    w (w403562 D δ c z) ≤ w (v407895 D z) := by
  have e : w403562 D δ c z = δ c / (2 * c) * v407895 D z := by
    unfold w403562 w439130.w469703.symbol v407895
    rw [w058356]
    field_simp
    ring
  rw [e, map_mul, map_div₀, map_mul, hwc, mul_one]
  have hpos : 0 < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  calc w (δ c) / w 2 * w (v407895 D z) ≤ 1 * w (v407895 D z) :=
        mul_le_mul' ((div_le_one₀ hpos).2 hδ) le_rfl
    _ = w (v407895 D z) := one_mul _

theorem w322153 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (h2 : (2 : F) ≠ 0) (x y z : F) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    w (w403562 D δ (x * y) z - w403562 D δ x z - w403562 D δ y z) ≤ w (v407895 D z) := by
  have e : w403562 D δ (x * y) z - w403562 D δ x z - w403562 D δ y z =
      (δ (x * y) - x * δ y - y * δ x) / (2 * (x * y)) * v407895 D z := by
    unfold w403562 w439130.w469703.symbol v407895
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hb := hap.mul x y
  rw [Nat.cast_ofNat] at hb
  have hpos : 0 < w (2 * (x * y)) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (mul_ne_zero h2 (mul_ne_zero hx hy)))
  rw [e, map_mul, map_div₀]
  calc _ ≤ 1 * w (v407895 D z) :=
        mul_le_mul' ((div_le_one₀ hpos).2 (by rw [map_mul, map_mul]; exact hb)) le_rfl
    _ = w (v407895 D z) := one_mul _

theorem w559101 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x y : F) : w403562 D δ x y = -w403562 D δ y x := by
  unfold w403562 w439130.w469703.symbol
  rw [mul_comm y x]
  ring

theorem w803912 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (x : F) : w403562 D δ x x = 0 := by
  unfold w403562 w439130.w469703.symbol
  simp

theorem w325509 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : v407895 D (-x) = v407895 D x := by
  unfold v407895
  rw [map_neg, neg_div_neg_eq]

theorem w090959 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    v407895 D (x * y) = v407895 D x + v407895 D y := by
  unfold v407895
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem w009067 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (m : Γ)
    (h : w (x - y) ≤ m) : w x ≤ max (w y) m := by
  have e : x = y + (x - y) := by ring
  rw [e]
  exact (Valuation.map_add w _ _).trans (max_le_max le_rfl h)

theorem w507260 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (h2 : (2 : F) ≠ 0) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (w403562 D δ (-1 * g) (-1 * h) - w403562 D δ g h) ≤ max (w (v407895 D g)) (w (v407895 D h)) := by
  have hn1 : (-1 : F) ≠ 0 := by norm_num
  have hY : -1 * h ≠ 0 := mul_ne_zero hn1 hh
  have hD1 : D (-1) = 0 := by rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
  have hw1 : w (-1) = 1 := by rw [Valuation.map_neg, map_one]
  have hδ1 := w236560 w δ hap
  have ho : w (v407895 D (-1 * h)) = w (v407895 D h) := by rw [neg_one_mul, w325509]
  have d1 := w322153 D w δ hap h2 (-1) g (-1 * h) hn1 hg hY
  have c1 := w298849 D w δ h2 (-1) (-1 * h) hn1 hY hD1 hw1 hδ1
  have d2 := w322153 D w δ hap h2 (-1) h g hn1 hh hg
  have c2 := w298849 D w δ h2 (-1) g hn1 hg hD1 hw1 hδ1
  have a1 := w559101 D δ g (-1 * h)
  have a2 := w559101 D δ h g
  rw [ho] at d1 c1
  have e : w403562 D δ (-1 * g) (-1 * h) - w403562 D δ g h =
      (w403562 D δ (-1 * g) (-1 * h) - w403562 D δ (-1) (-1 * h) - w403562 D δ g (-1 * h)) +
        w403562 D δ (-1) (-1 * h) - (w403562 D δ (-1 * h) g - w403562 D δ (-1) g - w403562 D δ h g) -
        w403562 D δ (-1) g := by
    linear_combination a1 - a2
  rw [e]
  refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · exact d1.trans (le_max_right _ _)
  · exact c1.trans (le_max_right _ _)
  · exact d2.trans (le_max_left _ _)
  · exact c2.trans (le_max_left _ _)

theorem w383845 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (h2 : (2 : F) ≠ 0) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (w403562 D δ (-1 * g⁻¹) (h * g⁻¹) + w403562 D δ g h) ≤ max (w (v407895 D g)) (w (v407895 D h)) := by
  have hn1 : (-1 : F) ≠ 0 := by norm_num
  have hgi : g⁻¹ ≠ 0 := inv_ne_zero hg
  have hW : h * g⁻¹ ≠ 0 := mul_ne_zero hh hgi
  have hD1 : D (-1) = 0 := by rw [map_neg, Derivation.map_one_eq_zero, neg_zero]
  have hw1 : w (-1) = 1 := by rw [Valuation.map_neg, map_one]
  have w121965 : w (1 : F) = 1 := map_one w
  have w730512 : v407895 D g⁻¹ = -v407895 D g := by
    have := w090959 D g g⁻¹ hg hgi
    rw [mul_inv_cancel₀ hg] at this
    have h0 : v407895 D (1 : F) = 0 := by unfold v407895; simp
    linear_combination -this + h0
  have w947425 : w (v407895 D g⁻¹) = w (v407895 D g) := by rw [w730512, Valuation.map_neg]
  have w116287 : w (v407895 D (h * g⁻¹)) ≤ max (w (v407895 D g)) (w (v407895 D h)) := by
    rw [w090959 D h g⁻¹ hh hgi, w730512, ← sub_eq_add_neg, max_comm]
    exact Valuation.map_sub w _ _
  have A1 := w322153 D w δ hap h2 (-1) g⁻¹ (h * g⁻¹) hn1 hgi hW
  have w971503 := w298849 D w δ h2 (-1) (h * g⁻¹) hn1 hW hD1 hw1
    (w236560 w δ hap)
  have A2 := w322153 D w δ hap h2 h g⁻¹ g⁻¹ hh hgi hgi
  have w800264 := w322153 D w δ hap h2 g⁻¹ g h hgi hg hh
  have w101995 := w298849 D w δ h2 1 h one_ne_zero hh (Derivation.map_one_eq_zero D) w121965
    (w379135 w δ hap)
  have s1 := w559101 D δ g⁻¹ (h * g⁻¹)
  have s2 := w559101 D δ h g⁻¹
  have w624511 := w803912 D δ g⁻¹
  have w886459 : w403562 D δ (g⁻¹ * g) h = w403562 D δ 1 h := by rw [inv_mul_cancel₀ hg]
  rw [w947425] at A2
  have e : w403562 D δ (-1 * g⁻¹) (h * g⁻¹) + w403562 D δ g h =
      (w403562 D δ (-1 * g⁻¹) (h * g⁻¹) - w403562 D δ (-1) (h * g⁻¹) - w403562 D δ g⁻¹ (h * g⁻¹)) +
        w403562 D δ (-1) (h * g⁻¹) - (w403562 D δ (h * g⁻¹) g⁻¹ - w403562 D δ h g⁻¹ - w403562 D δ g⁻¹ g⁻¹) +
        w403562 D δ 1 h - (w403562 D δ (g⁻¹ * g) h - w403562 D δ g⁻¹ h - w403562 D δ g h) := by
    linear_combination s1 - s2 - w624511 + w886459
  rw [e]
  refine Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_sub_le w
    (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_
  · exact A1.trans w116287
  · exact w971503.trans w116287
  · exact A2.trans (le_max_left _ _)
  · exact w101995.trans (le_max_right _ _)
  · exact w800264.trans (le_max_right _ _)

theorem w979810 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : w702175 w δ q) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (m : Γ) (hj : w (w403562 D δ g h) ≤ m) (hgm : w (v407895 D g) ≤ m)
    (w844297 : w (v407895 D h) ≤ m) : w (v489398 D δ q g h) ≤ m ^ 2 := by
  have hq : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    rw [map_div₀, map_pow]
    exact (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2 hx)))).2
      (hfr.bound x)
  have hsq : ∀ x : F, w x ≤ m → w (x ^ 2) ≤ m ^ 2 := fun x hx => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 2
  unfold v489398
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · exact hsq _ hj
  · rw [map_mul]
    exact (mul_le_mul' (hq g hg) (hsq _ w844297)).trans_eq (one_mul _)
  · rw [map_mul]
    exact (mul_le_mul' (hq h hh) (hsq _ hgm)).trans_eq (one_mul _)
  · rw [map_mul, sq]
    exact mul_le_mul' hgm w844297

theorem w939055 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (hsum : ∑ i, v i = 0) (h0 : w (v 0) = n746359 w v)
    (hn : ¬ (w (v 0 + v 1) < w (v 1) ∧ w (v 0 + v 1) < w (v 3))) :
    max (w (v 2)) (w (v 3)) ≤ w (v 0 + v 1) := by
  have hle : ∀ k, w (v k) ≤ w (v 0) := fun k => h0 ▸ w046069 w v k
  have e : v 0 + v 1 = -(v 2 + v 3) := by
    rw [Fin.sum_univ_four] at hsum
    linear_combination hsum
  rcases lt_or_eq_of_le (hle 1) with h1 | h1
  · rw [Valuation.map_add_eq_of_lt_left w h1]
    exact max_le (hle 2) (hle 3)
  · by_cases hb : w (v 0 + v 1) < w (v 1)
    · have h3 : w (v 3) ≤ w (v 0 + v 1) := le_of_not_gt fun h => hn ⟨hb, h⟩
      rcases le_or_gt (w (v 2)) (w (v 3)) with h23 | h23
      · exact max_le (h23.trans h3) h3
      · rw [e, Valuation.map_neg, Valuation.map_add_eq_of_lt_left w h23]
        exact max_le le_rfl h23.le
    · have hb' : w (v 1) ≤ w (v 0 + v 1) := le_of_not_gt hb
      exact max_le ((hle 2).trans (h1.symm.le.trans hb')) ((hle 3).trans (h1.symm.le.trans hb'))

theorem w406117 (p c e n : Γ) (hpe : p ≤ e) (hpn : p ≤ n) (hc : c ≤ 1) :
    p ^ 2 * c ^ 2 ≤ e * n := by
  calc p ^ 2 * c ^ 2 ≤ p ^ 2 * 1 := mul_le_mul' le_rfl (pow_le_one₀ zero_le hc)
    _ = p * p := by rw [mul_one, sq]
    _ ≤ e * n := mul_le_mul' hpe hpn

theorem w169595 (p c e s b : Γ) (hs : s ≠ 0) (hp : p ≤ e) (hc : c ≤ s) (hb : s ≤ b) :
    p ^ 2 * c ^ 2 ≤ b ^ 7 * e ^ 2 / s ^ 5 := by
  rw [le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero 5 hs))]
  calc p ^ 2 * c ^ 2 * s ^ 5 ≤ e ^ 2 * s ^ 2 * s ^ 5 :=
        mul_le_mul' (mul_le_mul' (pow_le_pow_left₀ zero_le hp 2)
          (pow_le_pow_left₀ zero_le hc 2)) le_rfl
    _ = s ^ 7 * e ^ 2 := by rw [mul_assoc, ← pow_add, mul_comm]
    _ ≤ b ^ 7 * e ^ 2 := mul_le_mul' (pow_le_pow_left₀ zero_le hb 7) le_rfl

theorem w941681 (X A B C J : Γ) (h : X ≤ max (max A B) (J ^ 2)) :
    X ^ 7 ≤ max (max (A ^ 7) (B ^ 7)) (max C (J ^ 14)) := by
  rcases le_max_iff.1 h with h | h
  · rcases le_max_iff.1 h with h | h
    · exact le_max_of_le_left (le_max_of_le_left (pow_le_pow_left₀ zero_le h 7))
    · exact le_max_of_le_left (le_max_of_le_right (pow_le_pow_left₀ zero_le h 7))
  · refine le_max_of_le_right (le_max_of_le_right ?_)
    rw [show J ^ 14 = (J ^ 2) ^ 7 by rw [← pow_mul]]
    exact pow_le_pow_left₀ zero_le h 7


theorem w755314 : w851393 → v652425 → Val fun D u w δ q => ∀ i, o153732 D w (w694462 i u) < f670928 D w u →
    (∀ j, ¬ w623087 D w (w694462 j u)) → w (u 0) = n746359 w u →
    v885041 w u (v674267 D δ q u / u 0) ≤ w450672 D w δ (w694462 i u) := by
  intro _ _ K F _ _ _ _ _ D u hu w δ q _ hap hfr i hi hnn h0
  have w279899 : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e, _root_.map_ne_zero]
    exact two_ne_zero
  have w713276 := hu.ne
  have w783849 : u 0 ≠ 0 := w713276 0
  have w254759 : u 1 ≠ 0 := w713276 1
  have w214862 : u 3 ≠ 0 := w713276 3
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (w713276 1)) (w713276 3)
  have w004599 : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (w713276 2)) (w713276 3)
  have hom1 : v407895 D (-u 1 / u 3) = v407895 D (u 1 / u 3) := by rw [neg_div, w325509]
  have hom2 : v407895 D (-u 2 / u 3) = v407895 D (u 2 / u 3) := by rw [neg_div, w325509]
  have hpp : ∀ a b, pp D w u a b = w (u a * u b * v407895 D (u a / u b) ^ 7 / u 0 ^ 2) := by
    intro a b
    unfold w439130.w559789.pp
    rw [← h0, map_div₀, map_pow]
  have w372809 : ∀ a b, pp D w u a b ≤ f670928 D w u := by
    intro a b
    unfold w439130.w559789.f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ ((a, b) : Fin 4 × Fin 4))
  have w679984 : ∏ k, u k = u 0 * u 1 * u 2 * u 3 := Fin.prod_univ_four u
  have hsplit : ∀ (x : F) (a b c : Fin 4), ∏ k, u k = u 0 * u a * u b * u c →
      w ((∏ k, u k) ^ 2 * (x ^ 2 / u 0) ^ 7 / u 0) =
        w (u a * u b * x ^ 7 / u 0 ^ 2) ^ 2 * w (u c / u 0) ^ 2 := by
    intro x a b c hp
    rw [hp, ← map_pow, ← map_pow, ← map_mul]
    congr 1
    field_simp
  have hc1 : ∀ c, w (u c / u 0) ≤ 1 := by
    intro c
    rw [map_div₀, h0]
    exact (div_le_one₀ (zero_lt_iff.2 (h0 ▸ (Valuation.ne_zero_iff w).2 w783849))).2 (w046069 w u c)
  have hX : ∀ y : F, w (v674267 D δ q u) ≤ w y →
      w ((∏ k, u k) ^ 2 * (v674267 D δ q u / u 0) ^ 7 / u 0) ≤
        w ((∏ k, u k) ^ 2 * (y / u 0) ^ 7 / u 0) := by
    intro y hy
    simp only [map_mul, map_div₀, map_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le
      (div_le_div_of_nonneg_right hy zero_le) 7)) zero_le
  have w961853 : w694462 i u 0 = u 0 := by
    show u (Equiv.swap 1 i.succ 0) = u 0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm]
  have w401429 : w897359 D (w694462 i u) := w274894 D u hu (Equiv.swap 1 i.succ)
  have w590860 : n746359 w (w694462 i u) = n746359 w u := w641135 w u (Equiv.swap 1 i.succ)
  have w822471 : f670928 D w (w694462 i u) = f670928 D w u := w847387 D w u (Equiv.swap 1 i.succ)
  have w118506 : ∏ k, w694462 i u k = ∏ k, u k := by
    simp only [w694462, Function.comp_apply]
    exact Equiv.prod_comp _ u
  have hjs : w541482 D w δ (w694462 i u) = w648164 D w δ (w694462 i u) := by
    unfold w439130.w559789.w541482
    rw [if_neg (hnn i), if_pos (by rw [w961853, w590860, h0])]
  have hbe := w939055 w (w694462 i u) w401429.eq (by rw [w961853, w590860, h0])
    (fun hb => hnn i ⟨hi.trans_eq w822471.symm, hb⟩)
  have hsne : v081207 w (w694462 i u) ≠ 0 := by
    unfold w439130.w469703.v081207
    refine div_ne_zero (ne_of_gt (lt_min ?_ ?_)) ?_
    · exact lt_max_of_lt_left (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (w401429.ne 0)))
    · exact lt_max_of_lt_left (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (w401429.ne 2)))
    · rw [w590860, ← h0]
      exact (Valuation.ne_zero_iff w).2 w783849
  have w718680 : v081207 w (w694462 i u) ≤ w (w694462 i u 0 + w694462 i u 1) / n746359 w (w694462 i u) := by
    unfold w439130.w469703.v081207
    exact div_le_div_of_nonneg_right ((min_le_right _ _).trans hbe) zero_le
  have hcs : ∀ c : Fin 4, w (u c) ≤ max (w (w694462 i u 2)) (w (w694462 i u 3)) →
      w (u c / u 0) ≤ v081207 w (w694462 i u) := by
    intro c hc
    unfold w439130.w469703.v081207
    rw [map_div₀, h0, ← w590860]
    refine div_le_div_of_nonneg_right (le_min ?_ hc) zero_le
    rw [w961853]
    exact le_max_of_le_left ((w046069 w u c).trans h0.symm.le)
  have hjk : w648164 D w δ (w694462 i u) ^ 2 = w ((∏ k, u k) ^ 2 *
      (w403562 D δ (w694462 i u 1 / w694462 i u 3) (w694462 i u 2 / w694462 i u 3) ^ 2 / u 0) ^ 7 / u 0) := by
    unfold w439130.w559789.w648164
    rw [w118506, w590860, ← h0, ← map_pow, ← map_div₀, ← map_pow]
    congr 1
    field_simp
  have w869464 : w (w403562 D δ (-u 1 / u 3) (-u 2 / u 3)) ≤
        max (w (w403562 D δ (w694462 i u 1 / w694462 i u 3) (w694462 i u 2 / w694462 i u 3)))
          (max (w (v407895 D (-u 1 / u 3))) (w (v407895 D (-u 2 / u 3)))) ∧
      w ((∏ k, u k) ^ 2 * (v407895 D (-u 1 / u 3) ^ 2 / u 0) ^ 7 / u 0) ≤
        max (f670928 D w u * o153732 D w (w694462 i u))
          ((w (w694462 i u 0 + w694462 i u 1) / n746359 w (w694462 i u)) ^ 7 * f670928 D w u ^ 2 /
            v081207 w (w694462 i u) ^ 5) ∧
      w ((∏ k, u k) ^ 2 * (v407895 D (-u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0) ≤
        max (f670928 D w u * o153732 D w (w694462 i u))
          ((w (w694462 i u 0 + w694462 i u 1) / n746359 w (w694462 i u)) ^ 7 * f670928 D w u ^ 2 /
            v081207 w (w694462 i u) ^ 5) := by
    have w857782 := hsplit (v407895 D (-u 1 / u 3)) 1 3 2 (by rw [w679984]; ring)
    have w944431 := hsplit (v407895 D (-u 2 / u 3)) 2 3 1 (by rw [w679984]; ring)
    have w094685 : w (u 1 * u 3 * v407895 D (-u 1 / u 3) ^ 7 / u 0 ^ 2) = pp D w u 1 3 := by
      rw [hom1, hpp]
    have w423175 : w (u 2 * u 3 * v407895 D (-u 2 / u 3) ^ 7 / u 0 ^ 2) = pp D w u 2 3 := by
      rw [hom2, hpp]
    rw [w094685] at w857782
    rw [w423175] at w944431
    rw [w857782, w944431]
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · have c1 : w694462 0 u 1 = u 1 := rfl
      have c2 : w694462 0 u 2 = u 2 := rfl
      have w915672 : w694462 0 u 3 = u 3 := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [c1, c2, w915672, show u 1 / u 3 = -1 * (-u 1 / u 3) by ring,
          show u 2 / u 3 = -1 * (-u 2 / u 3) by ring]
        apply w009067
        rw [Valuation.map_sub_swap]
        exact w507260 D w δ hap w279899 _ _ hg w004599
      · refine le_max_of_le_right (w169595 _ _ _ _ _ hsne (w372809 1 3) (hcs 2 ?_) w718680)
        rw [c2, w915672]
        exact le_max_left _ _
      · refine le_max_of_le_left (w406117 _ _ _ _ (w372809 2 3) ?_ (hc1 1))
        unfold w439130.w559789.o153732
        rw [w944059]
        exact le_max_right _ _
    · have c1 : w694462 1 u 1 = u 2 := rfl
      have c2 : w694462 1 u 2 = u 1 := rfl
      have w915672 : w694462 1 u 3 = u 3 := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [c1, c2, w915672, show u 1 / u 3 = -1 * (-u 1 / u 3) by ring,
          show u 2 / u 3 = -1 * (-u 2 / u 3) by ring,
          w559101 D δ (-1 * (-u 2 / u 3)), Valuation.map_neg]
        apply w009067
        rw [Valuation.map_sub_swap]
        exact w507260 D w δ hap w279899 _ _ hg w004599
      · refine le_max_of_le_left (w406117 _ _ _ _ (w372809 1 3) ?_ (hc1 2))
        unfold w439130.w559789.o153732
        exact le_max_of_le_right (le_of_eq (w210832 D w u (Equiv.swap 1 (Fin.succ 1)) 2 3).symm)
      · refine le_max_of_le_right (w169595 _ _ _ _ _ hsne (w372809 2 3) (hcs 1 ?_) w718680)
        rw [c2, w915672]
        exact le_max_left _ _
    · have c1 : w694462 2 u 1 = u 3 := rfl
      have c2 : w694462 2 u 2 = u 2 := rfl
      have w915672 : w694462 2 u 3 = u 1 := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [c1, c2, w915672, show u 3 / u 1 = -1 * (-u 1 / u 3)⁻¹ by field_simp,
          show u 2 / u 1 = (-u 2 / u 3) * (-u 1 / u 3)⁻¹ by field_simp,
          ← Valuation.map_neg w (w403562 D δ (-1 * (-u 1 / u 3)⁻¹) _)]
        apply w009067
        rw [sub_neg_eq_add, add_comm]
        exact w383845 D w δ hap w279899 _ _ hg w004599
      · refine le_max_of_le_right (w169595 _ _ _ _ _ hsne (w372809 1 3) (hcs 2 ?_) w718680)
        rw [c2, w915672]
        exact le_max_left _ _
      · refine le_max_of_le_right (w169595 _ _ _ _ _ hsne (w372809 2 3) (hcs 1 ?_) w718680)
        rw [c2, w915672]
        exact le_max_right _ _
  obtain ⟨w610183, w857782, w944431⟩ := w869464
  have hm := w979810 D w δ q hfr _ _ hg w004599 _ w610183
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _))
  have w502788 : v674267 D δ q u = v489398 D δ q (-u 1 / u 3) (-u 2 / u 3) := rfl
  rw [← w502788] at hm
  have w755456 : w ((∏ k, u k) ^ 2 * (v674267 D δ q u / u 0) ^ 7 / u 0) ≤
      max (max (f670928 D w u * o153732 D w (w694462 i u))
        ((w (w694462 i u 0 + w694462 i u 1) / n746359 w (w694462 i u)) ^ 7 * f670928 D w u ^ 2 /
          v081207 w (w694462 i u) ^ 5)) (w648164 D w δ (w694462 i u) ^ 2) := by
    rcases max_choice (w (w403562 D δ (w694462 i u 1 / w694462 i u 3) (w694462 i u 2 / w694462 i u 3)))
      (max (w (v407895 D (-u 1 / u 3))) (w (v407895 D (-u 2 / u 3)))) with hc | hc
    · rw [hc, ← map_pow] at hm
      exact le_max_of_le_right ((hX _ hm).trans hjk.symm.le)
    · rw [hc] at hm
      rcases max_choice (w (v407895 D (-u 1 / u 3))) (w (v407895 D (-u 2 / u 3))) with hc' | hc'
      · rw [hc', ← map_pow] at hm
        exact le_max_of_le_left ((hX _ hm).trans w857782)
      · rw [hc', ← map_pow] at hm
        exact le_max_of_le_left ((hX _ hm).trans w944431)
  unfold w439130.w559789.v885041 w439130.w559789.w450672
  rw [w822471, hjs]
  exact w941681 _ _ _ _ _ w755456

theorem w824258 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    v407895 D (g * h) = v407895 D g + v407895 D h := by
  unfold v407895
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem w924491 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : v407895 D (-g) = v407895 D g := by
  unfold v407895
  rw [map_neg, neg_div_neg_eq]

theorem w095433 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (w713276 : ∀ i, u i ≠ 0) :
    u 0 * v407895 D (u 0 / u 3) + u 1 * v407895 D (u 1 / u 3) + u 2 * v407895 D (u 2 / u 3) = 0 := by
  have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, h4, map_zero]
  have h3 := w713276 3
  have e : ∀ k, u k * v407895 D (u k / u 3) = D (u k) - u k * D (u 3) / u 3 := by
    intro k
    have hk := w713276 k
    unfold v407895
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  rw [e, e, e]
  field_simp
  linear_combination u 3 * hD - D (u 3) * h4

theorem w111040 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w403562 D δ g h = δ g / (2 * g) * v407895 D h - δ h / (2 * h) * v407895 D g := by
  unfold w403562 symbol v407895
  field_simp

theorem w472794 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) : δ 0 = 0 := by
  have h := hap.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub] at h
  rw [Valuation.map_neg] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem w243694 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (2 * (g * h)) - δ g / (2 * g) - δ h / (2 * h)) ≤ 1 := by
  have e : δ (g * h) / (2 * (g * h)) - δ g / (2 * g) - δ h / (2 * h) =
      (δ (g * h) - g * δ h - h * δ g) / (2 * g * h) := by
    field_simp
    ring
  have hp : 0 < w (2 * g * h) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (by simp [hg, hh, h2]))
  rw [e, map_div₀, div_le_one₀ hp, map_mul, map_mul, mul_assoc]
  simpa using hap.mul g h

theorem w901767 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {g : F} (hg : g ≠ 0) :
    w (δ (-g) / (2 * -g) - δ g / (2 * g)) ≤ 1 := by
  have e : δ (-g) / (2 * -g) - δ g / (2 * g) = (δ (g + -g) - δ g - δ (-g)) / (2 * g) := by
    rw [add_neg_cancel, w472794 w δ hap]
    field_simp
    ring
  have hp : 0 < w (2 * g) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (by simp [hg, h2]))
  rw [e, map_div₀, div_le_one₀ hp, map_mul]
  simpa using hap.add g (-g)

theorem w692641 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) (h2 : (2 : F) ≠ 0) : w (δ 1 / (2 * 1)) ≤ 1 := by
  have e : δ 1 / (2 * 1) = -(δ (1 * 1) - 1 * δ 1 - 1 * δ 1) / 2 := by
    field_simp
    ring
  have hp : 0 < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  rw [e, map_div₀, div_le_one₀ hp, Valuation.map_neg]
  simpa using hap.mul 1 1

theorem w835183 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {g : F} (hg : g ≠ 0) :
    w (δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g)) ≤ 1 := by
  have h1 := w243694 w δ hap h2 hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg] at h1
  have e : δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g) =
      δ 1 / (2 * 1) - (δ 1 / (2 * 1) - δ g / (2 * g) - δ g⁻¹ / (2 * g⁻¹)) := by ring
  rw [e]
  exact Valuation.map_sub_le w (w692641 w δ hap h2) h1

theorem w925892 {F : Type} [Field F] (w : Valuation F Γ) {e x : F} (he : w e ≤ 1) :
    w (e * x) ≤ w x := by
  rw [map_mul]
  exact mul_le_of_le_one_left' he

theorem w465974 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (w403562 D δ (-g) (-h) - w403562 D δ g h) ≤ max (w (v407895 D g)) (w (v407895 D h)) := by
  rw [w111040 D δ (neg_ne_zero.2 hg) (neg_ne_zero.2 hh), w111040 D δ hg hh,
    w924491, w924491]
  have e : δ (-g) / (2 * -g) * v407895 D h - δ (-h) / (2 * -h) * v407895 D g -
      (δ g / (2 * g) * v407895 D h - δ h / (2 * h) * v407895 D g) =
      (δ (-g) / (2 * -g) - δ g / (2 * g)) * v407895 D h -
        (δ (-h) / (2 * -h) - δ h / (2 * h)) * v407895 D g := by ring
  rw [e, max_comm]
  exact Valuation.map_sub_le w
    ((w925892 w (w901767 w δ hap h2 hg)).trans (le_max_left _ _))
    ((w925892 w (w901767 w δ hap h2 hh)).trans (le_max_right _ _))

theorem w333320 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (w403562 D δ g⁻¹ (h / g) + w403562 D δ g h) ≤ max (w (v407895 D (h / g))) (w (v407895 D g)) := by
  have w122121 : v407895 D g⁻¹ = -v407895 D g := by
    unfold v407895
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp
  have w687105 : v407895 D (h / g) = v407895 D h - v407895 D g := by
    rw [div_eq_mul_inv, w824258 D hh (inv_ne_zero hg), w122121]
    ring
  have key : w403562 D δ g⁻¹ (h / g) + w403562 D δ g h =
      (δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g)) * v407895 D (h / g) +
        ((δ (h * g⁻¹) / (2 * (h * g⁻¹)) - δ h / (2 * h) - δ g⁻¹ / (2 * g⁻¹)) +
          (δ g⁻¹ / (2 * g⁻¹) + δ g / (2 * g))) * v407895 D g := by
    rw [w111040 D δ (inv_ne_zero hg) (div_ne_zero hh hg), w111040 D δ hg hh,
      w122121, w687105, ← div_eq_mul_inv]
    ring_nf
  rw [key]
  have hi := w835183 w δ hap h2 hg
  exact Valuation.map_add_le w
    ((w925892 w hi).trans (le_max_left _ _))
    ((w925892 w (Valuation.map_add_le w
      (w243694 w δ hap h2 hh (inv_ne_zero hg)) hi)).trans (le_max_right _ _))

theorem w325787 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (w713276 : ∀ i, u i ≠ 0)
    (h3 : w (u 3) = n746359 w u) (i j : Fin 4) :
    pp D w u i j = w (u i / u 3 * (u j / u 3) * v407895 D (u i / u j) ^ 7) := by
  unfold w439130.w559789.pp
  rw [← h3, ← map_pow, ← map_div₀]
  congr 1
  have := w713276 3
  field_simp

theorem w200857 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j ≤ f670928 D w u := by
  unfold w439130.w559789.f670928
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))

theorem w686251 {F : Type} [Field F] (w : Valuation F Γ) (c x y : F) (M : Γ)
    (hx : w (c * x ^ 7) ≤ M) (hy : w (c * y ^ 7) ≤ M) : w (c * (x + y) ^ 7) ≤ M := by
  rw [map_mul, map_pow] at hx hy ⊢
  rcases le_total (w x) (w y) with h | h
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' ((Valuation.map_add w x y).trans
      (max_le h le_rfl)) 7)).trans hy
  · exact (mul_le_mul' le_rfl (pow_le_pow_left' ((Valuation.map_add w x y).trans
      (max_le le_rfl h)) 7)).trans hx

theorem w496680 {F : Type} [Field F] (w : Valuation F Γ) (c x y : F) (M : Γ)
    (h : w x ≤ w y) (hy : w (c * y ^ 7) ≤ M) : w (c * x ^ 7) ≤ M := by
  rw [map_mul, map_pow] at hy ⊢
  exact (mul_le_mul' le_rfl (pow_le_pow_left' h 7)).trans hy

theorem w207180 {F : Type} [Field F] (w : Valuation F Γ) (k a b x y : F) (s e M : Γ)
    (hk : w k ≤ 1) (ha : w a ≤ s) (hb : w b ≤ s) (hx : w x ≤ e) (hy : w y ≤ e)
    (hM : (s * e) ^ 2 ≤ M) : w (k * (a * x) * (b * y)) ≤ M := by
  rw [map_mul, map_mul, map_mul, map_mul]
  refine le_trans ?_ hM
  rw [sq]
  calc w k * (w a * w x) * (w b * w y) ≤ 1 * (s * e) * (s * e) :=
        mul_le_mul' (mul_le_mul' hk (mul_le_mul' ha hx)) (mul_le_mul' hb hy)
    _ = s * e * (s * e) := by rw [one_mul]

theorem w127325 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) (δ q : F → F)
    (hfr : w702175 w δ q) (h2 : w (u 2) = n746359 w u) (h3 : w (u 3) = n746359 w u) (s M : Γ)
    (hs0 : w (u 0 / u 3) ≤ s) (hs1 : w (u 1 / u 3) ≤ s) (hM : (s * f670928 D w u) ^ 2 ≤ M)
    (h5 : pp D w u 1 3 * pp D w u 0 1 ≤ M) (w911673 : pp D w u 1 3 * pp D w u 2 3 ≤ M)
    (w513829 : w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
      (u 0 / u 3 * w403562 D δ (-u 1 / u 3) (-u 0 / u 3) ^ 2) ^ 7) ≤ M) :
    v885041 w u (u 0 * v674267 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + v407895 D (u 1 / u 3) * w868153 D u / u 2) ≤
      M ^ 7 := by
  have w713276 := hu.ne
  have n0 := w713276 0
  have n1 := w713276 1
  have w570428 := w713276 2
  have w074350 := w713276 3
  have hN : n746359 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 w074350
  have hY : w (u 3 / u 2) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 w074350)), h3]
    exact w046069 w u k
  have hpp := w325787 D w u w713276 h3
  have hep := w200857 D w u
  have w502788 : v674267 D δ q (u ∘ Equiv.swap 0 2) = v489398 D δ q (-u 1 / u 3) (-u 0 / u 3) := by
    unfold v674267
    simp [Equiv.swap_apply_of_ne_of_ne]
  have w122121 : v407895 D (-u 1 / u 3) = v407895 D (u 1 / u 3) := by rw [neg_div, w924491]
  have w116903 : v407895 D (-u 0 / u 3) = v407895 D (u 0 / u 3) := by rw [neg_div, w924491]
  have hq : ∀ g : F, g ≠ 0 → w (q g / g ^ 2) ≤ 1 := by
    intro g hg
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (pow_ne_zero 2 hg))),
      map_pow]
    exact hfr.bound g
  have hg1 : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n1) w074350
  have hg0 : -u 0 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n0) w074350
  have hE : u 3 * (u 0 * v674267 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 +
      v407895 D (u 1 / u 3) * w868153 D u / u 2) =
      u 0 / u 3 * w403562 D δ (-u 1 / u 3) (-u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2 +
      u 0 / u 3 * (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * v407895 D (u 0 / u 3) ^ 2) * (u 3 / u 2) ^ 2 +
      u 0 / u 3 * (q (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * v407895 D (u 1 / u 3) ^ 2) * (u 3 / u 2) ^ 2 +
      u 0 / u 3 * (v407895 D (u 1 / u 3) * v407895 D (u 0 / u 3)) * (u 3 / u 2) ^ 2 +
      v407895 D (u 1 / u 3) * v407895 D (u 0 / u 1) * (u 3 / u 2) +
      v407895 D (u 1 / u 3) * v407895 D (u 2 / u 3) * (u 3 / u 2) := by
    rw [w502788]
    unfold v489398 w868153
    rw [w122121, w116903]
    field_simp
    ring
  have hc : (∏ i, u i) ^ 2 * (u 0 * v674267 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 +
      v407895 D (u 1 / u 3) * w868153 D u / u 2) ^ 7 / u 0 =
      u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 3 * (u 0 * v674267 D δ q (u ∘ Equiv.swap 0 2) /
        u 2 ^ 2 + v407895 D (u 1 / u 3) * w868153 D u / u 2)) ^ 7 := by
    rw [Fin.prod_univ_four]
    field_simp
  unfold v885041
  refine pow_le_pow_left' ?_ 7
  rw [hc, hE]
  have w533919 : w ((u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12) ≤ 1 := by
    rw [map_mul, map_pow, map_pow, hY, one_pow, mul_one]
    exact pow_le_one₀ zero_le (hle 0)
  have hp : ∀ i j, w (u i / u 3 * (u j / u 3) * v407895 D (u i / u j) ^ 7) ≤ f670928 D w u := by
    intro i j
    rw [← hpp]
    exact hep i j
  refine w686251 w _ _ _ M (w686251 w _ _ _ M
    (w686251 w _ _ _ M (w686251 w _ _ _ M
    (w686251 w _ _ _ M ?_ ?_) ?_) ?_) ?_) ?_
  · refine w496680 w _ _ _ M (le_of_eq ?_) w513829
    rw [Valuation.map_mul w (u 0 / u 3 * w403562 D δ (-u 1 / u 3) (-u 0 / u 3) ^ 2) ((u 3 / u 2) ^ 2),
      map_pow, hY, one_pow, mul_one]
  · have e1 : u 0 / u 3 * (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * v407895 D (u 0 / u 3) ^ 2) *
        (u 3 / u 2) ^ 2 = q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 *
          (u 0 / u 3 * v407895 D (u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2) := by ring
    refine w496680 w _ _ (u 0 / u 3 * v407895 D (u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2) M
      (by rw [e1]; exact w925892 w (hq _ hg1)) ?_
    have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (u 0 / u 3 * v407895 D (u 0 / u 3) ^ 2 * (u 3 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12 *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * v407895 D (u 0 / u 3) ^ 7)) *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * v407895 D (u 0 / u 3) ^ 7)) := by
      field_simp
    rw [e2]
    exact w207180 w _ _ _ _ _ s _ M w533919 hs1 hs1 (hp 0 3) (hp 0 3) hM
  · have e1 : u 0 / u 3 * (q (-u 0 / u 3) / (-u 0 / u 3) ^ 2 * v407895 D (u 1 / u 3) ^ 2) *
        (u 3 / u 2) ^ 2 = q (-u 0 / u 3) / (-u 0 / u 3) ^ 2 *
          (u 0 / u 3 * v407895 D (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 2) := by ring
    refine w496680 w _ _ (u 0 / u 3 * v407895 D (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 2) M
      (by rw [e1]; exact w925892 w (hq _ hg0)) ?_
    have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (u 0 / u 3 * v407895 D (u 1 / u 3) ^ 2 * (u 3 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12 *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * v407895 D (u 1 / u 3) ^ 7)) *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * v407895 D (u 1 / u 3) ^ 7)) := by
      field_simp
    rw [e2]
    exact w207180 w _ _ _ _ _ s _ M w533919 hs0 hs0 (hp 1 3) (hp 1 3) hM
  · have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (u 0 / u 3 * (v407895 D (u 1 / u 3) * v407895 D (u 0 / u 3)) * (u 3 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 3 / u 2) ^ 12 *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * v407895 D (u 0 / u 3) ^ 7)) *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * v407895 D (u 1 / u 3) ^ 7)) := by
      field_simp
    rw [e2]
    exact w207180 w _ _ _ _ _ s _ M w533919 hs1 hs0 (hp 0 3) (hp 1 3) hM
  · have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (v407895 D (u 1 / u 3) * v407895 D (u 0 / u 1) * (u 3 / u 2)) ^ 7 =
        (u 3 / u 2) ^ 5 * (u 1 / u 3 * (u 3 / u 3) * v407895 D (u 1 / u 3) ^ 7) *
          (u 0 / u 3 * (u 1 / u 3) * v407895 D (u 0 / u 1) ^ 7) := by
      field_simp
    rw [e2, map_mul, map_mul, map_pow, hY, one_pow, one_mul, ← hpp, ← hpp]
    exact h5
  · have e2 : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
        (v407895 D (u 1 / u 3) * v407895 D (u 2 / u 3) * (u 3 / u 2)) ^ 7 =
        u 0 / u 3 * (u 1 / u 3) * (u 3 / u 2) ^ 6 *
          ((u 1 / u 3 * (u 3 / u 3) * v407895 D (u 1 / u 3) ^ 7) *
          (u 2 / u 3 * (u 3 / u 3) * v407895 D (u 2 / u 3) ^ 7)) := by
      field_simp
    have hk : w (u 0 / u 3 * (u 1 / u 3) * (u 3 / u 2) ^ 6) ≤ 1 := by
      rw [map_mul, map_mul, map_pow, hY, one_pow, mul_one]
      exact mul_le_one' (hle 0) (hle 1)
    rw [e2]
    refine (w925892 w hk).trans ?_
    rw [map_mul, ← hpp, ← hpp]
    exact w911673

theorem w230260 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : v407895 D g⁻¹ = -v407895 D g := by
  by_cases hg : g = 0
  · simp [hg, v407895]
  unfold v407895
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem w449492 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (w713276 : ∀ i, u i ≠ 0)
    (h2 : w (u 2) = n746359 w u) (h3 : w (u 3) = n746359 w u) :
    pp D w u 0 1 = w (u 0 / u 3) * w (u 1 / u 3) * w (v407895 D (u 0 / u 1)) ^ 7 ∧
    pp D w u 0 2 = w (u 0 / u 3) * w (v407895 D (u 0 / u 2)) ^ 7 ∧
    pp D w u 0 3 = w (u 0 / u 3) * w (v407895 D (u 0 / u 3)) ^ 7 ∧
    pp D w u 1 2 = w (u 1 / u 3) * w (v407895 D (u 1 / u 2)) ^ 7 ∧
    pp D w u 1 3 = w (u 1 / u 3) * w (v407895 D (u 1 / u 3)) ^ 7 ∧
    pp D w u 2 3 = w (v407895 D (u 2 / u 3)) ^ 7 := by
  have hpp := w325787 D w u w713276 h3
  have hN : n746359 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 (w713276 3)
  have w209487 : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  have w572075 : w (u 3 / u 3) = 1 := by rw [div_self (w713276 3), map_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hpp, map_mul, map_mul, map_pow] <;>
    simp only [w209487, w572075, mul_one, one_mul]

theorem w326479 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold w439130.w559789.pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], w230260,
    Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u j)]

theorem w380503 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (w713276 : ∀ i, u i ≠ 0) (i : Fin 4) :
    pp D w u i i = 0 := by
  unfold w439130.w559789.pp
  rw [div_self (w713276 i)]
  simp [v407895]

theorem w629782 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) :
    o153732 D w (w694462 1 u) = max (pp D w u 0 2) (pp D w u 1 3) := by
  unfold w439130.w559789.o153732 w694462
  rw [w210832, w210832]
  simp [Equiv.swap_apply_of_ne_of_ne]

theorem w506670 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ)
    (h2 : w (u 2) = n746359 w u) (h3 : w (u 3) = n746359 w u) (h0 : w (u 0) < n746359 w u)
    (hi : o153732 D w (w694462 1 u) < f670928 D w u) : w (u 1) = n746359 w u := by
  have w713276 := hu.ne
  have w074350 := w713276 3
  have w570428 := w713276 2
  have hN : n746359 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 w074350
  have w444877 : 0 < w (u 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 w074350)
  have hα : w (u 0 / u 3) < 1 := by rw [map_div₀, div_lt_one₀ w444877, h3]; exact h0
  by_contra hb
  have hβ : w (u 1 / u 3) < 1 := by
    rw [map_div₀, div_lt_one₀ w444877, h3]
    exact lt_of_le_of_ne (w046069 w u 1) hb
  have w371983 : 0 < f670928 D w u := lt_of_le_of_lt zero_le hi
  obtain ⟨w248954, w308836, w061671, w967918, w210787, w959590⟩ := w449492 D w u w713276 h2 h3
  have hep := w200857 D w u
  rw [w629782] at hi
  have w574193 : pp D w u 0 2 < f670928 D w u := lt_of_le_of_lt (le_max_left _ _) hi
  have h13 : pp D w u 1 3 < f670928 D w u := lt_of_le_of_lt (le_max_right _ _) hi
  have hm : ∀ {x y : F}, x ≠ 0 → y ≠ 0 → v407895 D (x / y) = v407895 D x - v407895 D y := by
    intro x y hx hy
    rw [div_eq_mul_inv, w824258 D hx (inv_ne_zero hy), w230260]
    ring
  have hX : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (w713276 k) w074350
  have w254759 : pp D w u 0 1 < f670928 D w u := by
    have e : u 0 / u 1 = (u 0 / u 3) / (u 1 / u 3) := by field_simp
    have ho : w (v407895 D (u 0 / u 1)) ≤ max (w (v407895 D (u 0 / u 3))) (w (v407895 D (u 1 / u 3))) := by
      rw [e, hm (hX 0) (hX 1)]
      exact Valuation.map_sub w _ _
    rw [w248954]
    rcases le_max_iff.1 ho with h | h
    · calc w (u 0 / u 3) * w (u 1 / u 3) * w (v407895 D (u 0 / u 1)) ^ 7
          ≤ w (u 1 / u 3) * (w (u 0 / u 3) * w (v407895 D (u 0 / u 3)) ^ 7) := by
            rw [mul_comm (w (u 0 / u 3)), mul_assoc]
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' h 7))
        _ ≤ w (u 1 / u 3) * f670928 D w u := by rw [← w061671]; exact mul_le_mul' le_rfl (hep 0 3)
        _ < f670928 D w u := mul_lt_of_lt_one_left w371983 hβ
    · calc w (u 0 / u 3) * w (u 1 / u 3) * w (v407895 D (u 0 / u 1)) ^ 7
          ≤ w (u 0 / u 3) * (w (u 1 / u 3) * w (v407895 D (u 1 / u 3)) ^ 7) := by
            rw [mul_assoc]
            exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left' h 7))
        _ ≤ w (u 0 / u 3) * f670928 D w u := by rw [← w210787]; exact mul_le_mul' le_rfl (hep 1 3)
        _ < f670928 D w u := mul_lt_of_lt_one_left w371983 hα
  have h23 : pp D w u 2 3 < f670928 D w u := by
    have hs := w095433 D u hu.eq w713276
    have w209487 : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
    have e : u 2 / u 3 * v407895 D (u 2 / u 3) =
        -(u 0 / u 3 * v407895 D (u 0 / u 3) + u 1 / u 3 * v407895 D (u 1 / u 3)) := by
      field_simp
      linear_combination hs
    have ho : w (v407895 D (u 2 / u 3)) ≤
        max (w (u 0 / u 3 * v407895 D (u 0 / u 3))) (w (u 1 / u 3 * v407895 D (u 1 / u 3))) := by
      have := congrArg w e
      rw [map_mul, w209487, one_mul, Valuation.map_neg] at this
      rw [this]
      exact Valuation.map_add w _ _
    rw [w959590]
    rcases le_max_iff.1 ho with h | h
    · calc w (v407895 D (u 2 / u 3)) ^ 7
          ≤ w (u 0 / u 3) ^ 6 * (w (u 0 / u 3) * w (v407895 D (u 0 / u 3)) ^ 7) := by
            refine (pow_le_pow_left' h 7).trans (le_of_eq ?_)
            rw [map_mul, mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ w (u 0 / u 3) ^ 6 * f670928 D w u := by rw [← w061671]; exact mul_le_mul' le_rfl (hep 0 3)
        _ < f670928 D w u := mul_lt_of_lt_one_left w371983 (pow_lt_one₀ zero_le hα (by norm_num))
    · calc w (v407895 D (u 2 / u 3)) ^ 7
          ≤ w (u 1 / u 3) ^ 6 * (w (u 1 / u 3) * w (v407895 D (u 1 / u 3)) ^ 7) := by
            refine (pow_le_pow_left' h 7).trans (le_of_eq ?_)
            rw [map_mul, mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ w (u 1 / u 3) ^ 6 * f670928 D w u := by rw [← w210787]; exact mul_le_mul' le_rfl (hep 1 3)
        _ < f670928 D w u := mul_lt_of_lt_one_left w371983 (pow_lt_one₀ zero_le hβ (by norm_num))
  have w214862 : pp D w u 0 3 < f670928 D w u := by
    have e : u 0 / u 3 = u 0 / u 2 * (u 2 / u 3) := by field_simp
    have ho : w (v407895 D (u 0 / u 3)) ≤ max (w (v407895 D (u 0 / u 2))) (w (v407895 D (u 2 / u 3))) := by
      rw [e, w824258 D (div_ne_zero (w713276 0) (w713276 2)) (hX 2)]
      exact Valuation.map_add w _ _
    rw [w061671]
    rcases le_max_iff.1 ho with h | h
    · exact lt_of_le_of_lt (by rw [w308836]; exact mul_le_mul' le_rfl (pow_le_pow_left' h 7)) w574193
    · refine lt_of_le_of_lt ?_ h23
      rw [w959590]
      exact (mul_le_mul' (le_of_lt hα) (pow_le_pow_left' h 7)).trans (le_of_eq (one_mul _))
  have h12 : pp D w u 1 2 < f670928 D w u := by
    have e : u 1 / u 2 = u 1 / u 3 * (u 2 / u 3)⁻¹ := by field_simp
    have ho : w (v407895 D (u 1 / u 2)) ≤ max (w (v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3))) := by
      rw [e, w824258 D (hX 1) (inv_ne_zero (hX 2)), w230260, ← sub_eq_add_neg]
      exact Valuation.map_sub w _ _
    rw [w967918]
    rcases le_max_iff.1 ho with h | h
    · exact lt_of_le_of_lt (by rw [w210787]; exact mul_le_mul' le_rfl (pow_le_pow_left' h 7)) h13
    · refine lt_of_le_of_lt ?_ h23
      rw [w959590]
      exact (mul_le_mul' (le_of_lt hβ) (pow_le_pow_left' h 7)).trans (le_of_eq (one_mul _))
  have w264725 : ∀ a b, pp D w u a b < f670928 D w u := by
    have hs := w326479 D w u
    have hd := w380503 D w u w713276
    intro a b
    fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first
      | (rw [hd]; exact w371983)
      | exact w254759 | exact w574193 | exact w214862 | exact h12 | exact h13 | exact h23
      | (rw [hs]; first | exact w254759 | exact w574193 | exact w214862 | exact h12 | exact h13 | exact h23)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have := w264725 c.1 c.2
  unfold w439130.w559789.f670928 at this
  rw [hc] at this
  exact lt_irrefl _ this

theorem w639733 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (w713276 : ∀ i, u i ≠ 0)
    (h2 : w (u 2) = n746359 w u) (h3 : w (u 3) = n746359 w u) (s M : Γ)
    (hs0 : w (u 0 / u 3) ≤ s) (hs1 : w (u 1 / u 3) ≤ s) (hM : (s * f670928 D w u) ^ 2 ≤ M) :
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * v407895 D (u 0 / u 3) ^ 2) ^ 7) ≤ M ∧
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * v407895 D (u 1 / u 3) ^ 2) ^ 7) ≤ M ∧
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * v407895 D (u 0 / u 2) ^ 2) ^ 7) ≤ M ∧
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * v407895 D (u 2 / u 3) ^ 2) ^ 7)
      ≤ M := by
  have w570428 := w713276 2
  have w074350 := w713276 3
  have hN : n746359 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 w074350
  have hY : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  have hle : w (u 0 / u 3) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 w074350)), h3]
    exact w046069 w u 0
  have hpp := w325787 D w u w713276 h3
  have hp : ∀ i j, w (u i / u 3 * (u j / u 3) * v407895 D (u i / u j) ^ 7) ≤ f670928 D w u := by
    intro i j
    rw [← hpp]
    exact w200857 D w u i j
  have w533919 : w ((u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2) ≤ 1 := by
    rw [map_mul, map_pow, map_pow, hY, one_pow, mul_one]
    exact pow_le_one₀ zero_le hle
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * v407895 D (u 0 / u 3) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2 *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * v407895 D (u 0 / u 3) ^ 7)) *
          (u 1 / u 3 * (u 0 / u 3 * (u 3 / u 3) * v407895 D (u 0 / u 3) ^ 7)) := by
      field_simp
    rw [e]
    exact w207180 w _ _ _ _ _ s _ M w533919 hs1 hs1 (hp 0 3) (hp 0 3) hM
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * v407895 D (u 1 / u 3) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2 *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * v407895 D (u 1 / u 3) ^ 7)) *
          (u 0 / u 3 * (u 1 / u 3 * (u 3 / u 3) * v407895 D (u 1 / u 3) ^ 7)) := by
      field_simp
    rw [e]
    exact w207180 w _ _ _ _ _ s _ M w533919 hs0 hs0 (hp 1 3) (hp 1 3) hM
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * v407895 D (u 0 / u 2) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 *
          (u 1 / u 3 * (u 0 / u 3 * (u 2 / u 3) * v407895 D (u 0 / u 2) ^ 7)) *
          (u 1 / u 3 * (u 0 / u 3 * (u 2 / u 3) * v407895 D (u 0 / u 2) ^ 7)) := by
      field_simp
    rw [e]
    exact w207180 w _ _ _ _ _ s _ M
      (by rw [map_pow]; exact pow_le_one₀ zero_le hle) hs1 hs1 (hp 0 2) (hp 0 2) hM
  · have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * v407895 D (u 2 / u 3) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 8 *
          (u 1 / u 3 * (u 2 / u 3 * (u 3 / u 3) * v407895 D (u 2 / u 3) ^ 7)) *
          (u 1 / u 3 * (u 2 / u 3 * (u 3 / u 3) * v407895 D (u 2 / u 3) ^ 7)) := by
      field_simp
    rw [e]
    exact w207180 w _ _ _ _ _ s _ M
      (by rw [map_pow]; exact pow_le_one₀ zero_le hle) hs1 hs1 (hp 2 3) (hp 2 3) hM

theorem w315806 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (w713276 : ∀ i, u i ≠ 0) (z : F) (j M : Γ) (hle : w (u 0 / u 3) ≤ 1)
    (hz : w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * z ^ 7) ≤ j) (hM : j ^ 2 ≤ M) :
    w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * z ^ 2) ^ 7) ≤ M := by
  have w074350 := w713276 3
  have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * z ^ 2) ^ 7 =
      (u 0 / u 3) ^ 6 * (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * z ^ 7) ^ 2 := by
    field_simp
  rw [e, map_mul, map_pow, map_pow]
  calc w (u 0 / u 3) ^ 6 * w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * z ^ 7) ^ 2
      ≤ 1 * j ^ 2 := mul_le_mul' (pow_le_one₀ zero_le hle) (pow_le_pow_left' hz 2)
    _ ≤ M := by rw [one_mul]; exact hM

theorem w172738 {F : Type} [Field F] (w : Valuation F Γ) (c a z w617143 w020316 : F) (M : Γ)
    (h : w z ≤ max (w w617143) (w w020316)) (h1 : w (c * (a * w617143 ^ 2) ^ 7) ≤ M)
    (h2 : w (c * (a * w020316 ^ 2) ^ 7) ≤ M) : w (c * (a * z ^ 2) ^ 7) ≤ M := by
  have hm : ∀ y, w z ≤ w y → w (c * (a * y ^ 2) ^ 7) ≤ M → w (c * (a * z ^ 2) ^ 7) ≤ M := by
    intro y hy hy'
    refine w496680 w c _ _ M ?_ hy'
    rw [map_mul, map_mul, map_pow, map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hy 2)
  rcases le_max_iff.1 h with h' | h'
  · exact hm w617143 h' h1
  · exact hm w020316 h' h2

theorem w104180 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (w713276 : ∀ i, u i ≠ 0)
    (h3 : w (u 3) = n746359 w u) (σ : Equiv.Perm (Fin 4)) :
    w648164 D w δ (u ∘ σ) = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      w403562 D δ (u (σ 1) / u (σ 3)) (u (σ 2) / u (σ 3)) ^ 7) := by
  have w074350 := w713276 3
  unfold w439130.w559789.w648164
  rw [w641135, ← h3, ← map_pow, ← map_div₀]
  congr 1
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp σ u, Fin.prod_univ_four]
  field_simp

theorem w519954 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (x : Γ)
    (hx : x ≤ max (max (f670928 D w v * o153732 D w v)
      ((w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v ^ 2 / v081207 w v ^ 5)) (w541482 D w δ v ^ 2)) :
    x ^ 7 ≤ w450672 D w δ v := by
  refine (pow_le_pow_left' hx 7).trans ?_
  unfold w439130.w559789.w450672
  rcases le_total (max (f670928 D w v * o153732 D w v)
      ((w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v ^ 2 / v081207 w v ^ 5)) (w541482 D w δ v ^ 2) with h | h
  · rw [max_eq_right h, ← pow_mul]
    exact le_max_of_le_right (le_max_right _ _)
  · rw [max_eq_left h]
    rcases le_total (f670928 D w v * o153732 D w v)
        ((w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v ^ 2 / v081207 w v ^ 5) with h' | h'
    · rw [max_eq_right h']
      exact le_max_of_le_left (le_max_right _ _)
    · rw [max_eq_left h']
      exact le_max_of_le_left (le_max_left _ _)

theorem w250228 {s e : Γ} (hs : s ≠ 0) : s ^ 7 * e ^ 2 / s ^ 5 = (s * e) ^ 2 := by
  rw [div_eq_iff (pow_ne_zero 5 hs), mul_pow, mul_right_comm (s ^ 2), ← pow_add]

theorem w875486 {F : Type} [Field F] (w : Valuation F Γ) (c a z w617143 w020316 w209388 : F) (M : Γ)
    (h : w z ≤ max (w w617143) (max (w w020316) (w w209388))) (h1 : w (c * (a * w617143 ^ 2) ^ 7) ≤ M)
    (h2 : w (c * (a * w020316 ^ 2) ^ 7) ≤ M) (h3 : w (c * (a * w209388 ^ 2) ^ 7) ≤ M) :
    w (c * (a * z ^ 2) ^ 7) ≤ M := by
  rcases le_max_iff.1 h with h' | h'
  · exact w172738 w c a z w617143 w617143 M (le_max_of_le_left h') h1 h1
  · exact w172738 w c a z w020316 w209388 M h' h2 h3

theorem w990190 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (h2 : (2 : F) ≠ 0) (u : Fin 4 → F) (w713276 : ∀ i, u i ≠ 0) :
    w (w403562 D δ (-u 1 / u 3) (-u 0 / u 3)) ≤ max (w (w403562 D δ (u 1 / u 3) (u 0 / u 3)))
      (max (w (v407895 D (u 1 / u 3))) (w (v407895 D (u 0 / u 3)))) := by
  have hn := w465974 D w δ hap h2 (div_ne_zero (w713276 1) (w713276 3))
    (div_ne_zero (w713276 0) (w713276 3))
  rw [← neg_div, ← neg_div] at hn
  rw [← sub_add_cancel (w403562 D δ (-u 1 / u 3) (-u 0 / u 3)) (w403562 D δ (u 1 / u 3) (u 0 / u 3)),
    max_comm]
  exact Valuation.map_add w _ _ |>.trans (max_le_max hn le_rfl)

theorem w712989 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) (δ q : F → F)
    (hap : v090508 2 w δ) (hfr : w702175 w δ q) (w279899 : (2 : F) ≠ 0)
    (hi : o153732 D w u < f670928 D w u) (hnn : ¬ w623087 D w u) (h0 : w (u 0) < n746359 w u)
    (h2 : w (u 2) = n746359 w u) (h3 : w (u 3) = n746359 w u) :
    v885041 w u (u 0 * v674267 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + v407895 D (u 1 / u 3) * w868153 D u / u 2) ≤
      w450672 D w δ u := by
  have w713276 := hu.ne
  have n0 := w713276 0
  have n1 := w713276 1
  have w074350 := w713276 3
  have hN : n746359 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 w074350
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 w074350)), h3]
    exact w046069 w u k
  have hX : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (w713276 k) w074350
  have hep := w200857 D w u
  have hpp := w325787 D w u w713276 h3
  have w978027 : max (w (u 0)) (w (u 1)) ≤ n746359 w u := max_le (w046069 w u 0) (w046069 w u 1)
  have hbe : w (u 0 + u 1) = max (w (u 0)) (w (u 1)) := by
    have hle' : w (u 0 + u 1) ≤ max (w (u 0)) (w (u 1)) := Valuation.map_add w _ _
    unfold w623087 at hnn
    push Not at hnn
    by_cases h31 : w (u 0 + u 1) < w (u 1)
    · exact le_antisymm hle' (w978027.trans (h3 ▸ hnn hi h31))
    · push Not at h31
      rcases lt_or_ge (w (u 1)) (w (u 0)) with h | h
      · rw [Valuation.map_add_eq_of_lt_left w h, max_eq_left h.le]
      · rw [max_eq_right h]
        exact le_antisymm (hle'.trans (max_eq_right h).le) h31
  have w682153 : v081207 w u = max (w (u 0)) (w (u 1)) / n746359 w u := by
    unfold w439130.w469703.v081207
    rw [h2, h3, max_self, min_eq_left w978027]
  have w890153 : w (u 0 + u 1) / n746359 w u = v081207 w u := by rw [w682153, hbe]
  have w863007 : v081207 w u ≠ 0 := by
    rw [← w890153]
    exact div_ne_zero ((Valuation.ne_zero_iff w).2 (hu.off 0 1 (by decide))) hN
  have hs : ∀ k, k = 0 ∨ k = 1 → w (u k / u 3) ≤ v081207 w u := by
    intro k hk
    rw [map_div₀, h3, w682153]
    refine div_le_div_of_nonneg_right ?_ zero_le
    rcases hk with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hjs : w541482 D w δ u = w648164 D w δ (w023256 u) := by
    unfold w439130.w559789.w541482
    rw [if_neg hnn, if_neg (ne_of_lt h0)]
  have w532917 : w023256 u = u ∘ ((Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap (1 : Fin 4) 3)) := by
    funext k
    fin_cases k <;> simp [w023256, Equiv.swap_apply_of_ne_of_ne]
  have hjk : w541482 D w δ u = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      w403562 D δ (u 3 / u 1) (u 0 / u 1) ^ 7) := by
    rw [hjs, w532917, w104180 D w δ u w713276 h3]
    rfl
  set M := max (max (f670928 D w u * o153732 D w u)
    ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / v081207 w u ^ 5)) (w541482 D w δ u ^ 2) with w357003
  have hM : (v081207 w u * f670928 D w u) ^ 2 ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_of_le_left (le_max_right _ _))
    rw [w890153, w250228 w863007]
  have w349804 : ∀ a b, a ≤ f670928 D w u → b ≤ o153732 D w u → a * b ≤ M := fun a b ha hb =>
    (mul_le_mul' ha hb).trans (le_max_of_le_left (le_max_left _ _))
  have w020070 : pp D w u 0 1 ≤ o153732 D w u := by unfold w439130.w559789.o153732; exact le_max_left _ _
  have w247512 : pp D w u 2 3 ≤ o153732 D w u := by unfold w439130.w559789.o153732; exact le_max_right _ _
  have hY : w (u 2 / u 3) = 1 := by rw [map_div₀, h2, h3, div_self hN]
  obtain ⟨w614346, w909425, -, -⟩ := w639733 D w u w713276 h2 h3 (v081207 w u) M (hs 0 (Or.inl rfl))
    (hs 1 (Or.inr rfl)) hM
  have gj := w315806 w u w713276 (w403562 D δ (u 3 / u 1) (u 0 / u 1)) (w541482 D w δ u) M (hle 0)
    hjk.symm.le (le_max_right _ _)
  have w340815 : w (u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
      (u 0 / u 3 * v407895 D (u 0 / u 1) ^ 2) ^ 7) ≤ M := by
    have e : u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 *
                 (u 0 / u 3 * v407895 D (u 0 / u 1) ^ 2) ^ 7 =
        (u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2 * (u 0 / u 3 * (u 1 / u 3) * v407895 D (u 0 / u 1) ^ 7) *
          (u 0 / u 3 * (u 1 / u 3) * v407895 D (u 0 / u 1) ^ 7) := by
      field_simp
    have hk : w ((u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2) ≤ 1 := by
      rw [map_mul, map_pow, map_pow, hY, one_pow, mul_one]
      exact pow_le_one₀ zero_le (hle 0)
    rw [e, map_mul, map_mul, ← hpp 0 1]
    calc w ((u 0 / u 3) ^ 6 * (u 2 / u 3) ^ 2) * pp D w u 0 1 * pp D w u 0 1
        ≤ 1 * pp D w u 0 1 * pp D w u 0 1 := mul_le_mul' (mul_le_mul' hk le_rfl) le_rfl
      _ ≤ M := by rw [one_mul]; exact w349804 _ _ (hep 0 1) w020070
  have hinv := w333320 D w δ hap w279899 (hX 1) (hX 0)
  rw [inv_div, div_div_div_cancel_right₀ w074350] at hinv
  have hJ2 : w (w403562 D δ (u 1 / u 3) (u 0 / u 3)) ≤ max (w (w403562 D δ (u 3 / u 1) (u 0 / u 1)))
      (max (w (v407895 D (u 0 / u 1))) (w (v407895 D (u 1 / u 3)))) := by
    rw [← add_sub_cancel_left (w403562 D δ (u 3 / u 1) (u 0 / u 1)) (w403562 D δ (u 1 / u 3) (u 0 / u 3))]
    exact (Valuation.map_sub w _ _).trans (max_le (le_max_of_le_right hinv) (le_max_left _ _))
  have w315688 := w875486 w _ _ _ _ _ _ M hJ2 gj w340815 w909425
  have w494796 := w875486 w _ _ _ _ _ _ M (w990190 D w δ hap w279899 u w713276)
    w315688 w909425 w614346
  exact (w127325 D u hu w δ q hfr h2 h3 (v081207 w u) M (hs 0 (Or.inl rfl)) (hs 1 (Or.inr rfl))
    hM (w349804 _ _ (hep 1 3) w020070) (w349804 _ _ (hep 1 3) w247512) w494796).trans
    (w519954 D w δ u M le_rfl)

theorem w475493 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) (δ q : F → F)
    (hap : v090508 2 w δ) (hfr : w702175 w δ q) (w279899 : (2 : F) ≠ 0)
    (hnn : ¬ w623087 D w (w694462 2 u)) (h0 : w (u 0) < n746359 w u)
    (h2 : w (u 2) = n746359 w u) (h3 : w (u 3) = n746359 w u) :
    v885041 w u (u 0 * v674267 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + v407895 D (u 1 / u 3) * w868153 D u / u 2) ≤
      w450672 D w δ (w694462 2 u) := by
  have w713276 := hu.ne
  have w074350 := w713276 3
  have hN : n746359 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 w074350
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 w074350)), h3]
    exact w046069 w u k
  have hep := w200857 D w u
  have w573381 : w694462 2 u = u ∘ Equiv.swap 1 3 := rfl
  have w590860 : n746359 w (w694462 2 u) = n746359 w u := by rw [w573381, w641135]
  have w822471 : f670928 D w (w694462 2 u) = f670928 D w u := by rw [w573381, w847387]
  have w961853 : w694462 2 u 0 = u 0 := rfl
  have hv1 : w694462 2 u 1 = u 3 := rfl
  have w291978 : w694462 2 u 2 = u 2 := rfl
  have w677075 : w694462 2 u 3 = u 1 := rfl
  have hsum : w (w694462 2 u 0 + w694462 2 u 1) = n746359 w u := by
    rw [w961853, hv1, Valuation.map_add_eq_of_lt_right w (h3 ▸ h0), h3]
  have hscv : v081207 w (w694462 2 u) = 1 := by
    unfold w439130.w469703.v081207
    rw [w590860, w961853, hv1, w291978, w677075, h3, h2, max_eq_right h0.le, max_eq_left (w046069 w u 1),
      min_self, div_self hN]
  have w890153 : w (w694462 2 u 0 + w694462 2 u 1) / n746359 w (w694462 2 u) = v081207 w (w694462 2 u) := by
    rw [hscv, hsum, w590860, div_self hN]
  have w863007 : v081207 w (w694462 2 u) ≠ 0 := by rw [hscv]; exact one_ne_zero
  have hjs : w541482 D w δ (w694462 2 u) = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      w403562 D δ (u 1 / u 3) (u 0 / u 3) ^ 7) := by
    unfold w439130.w559789.w541482
    rw [if_neg hnn, if_neg (by rw [w961853, w590860]; exact ne_of_lt h0)]
    have w532917 : w023256 (w694462 2 u) = u ∘ Equiv.swap (0 : Fin 4) 2 := by
      funext k
      fin_cases k <;> rfl
    rw [w532917, w104180 D w δ u w713276 h3]
    rfl
  set M := max (max (f670928 D w (w694462 2 u) * o153732 D w (w694462 2 u))
    ((w (w694462 2 u 0 + w694462 2 u 1) / n746359 w (w694462 2 u)) ^ 7 * f670928 D w (w694462 2 u) ^ 2 /
      v081207 w (w694462 2 u) ^ 5)) (w541482 D w δ (w694462 2 u) ^ 2) with w357003
  have hM : (1 * f670928 D w u) ^ 2 ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_of_le_left (le_max_right _ _))
    rw [w890153, w250228 w863007, hscv, w822471]
  have w729626 : ∀ i j k l, pp D w u i j * pp D w u k l ≤ M := by
    intro i j k l
    refine le_trans ?_ hM
    rw [one_mul, sq]
    exact mul_le_mul' (hep i j) (hep k l)
  obtain ⟨w614346, w909425, -, -⟩ := w639733 D w u w713276 h2 h3 1 M (hle 0) (hle 1) hM
  have gj := w315806 w u w713276 (w403562 D δ (u 1 / u 3) (u 0 / u 3)) (w541482 D w δ (w694462 2 u)) M
    (hle 0) hjs.symm.le (le_max_right _ _)
  have w494796 := w875486 w _ _ _ _ _ _ M (w990190 D w δ hap w279899 u w713276)
    gj w909425 w614346
  exact (w127325 D u hu w δ q hfr h2 h3 1 M (hle 0) (hle 1) hM (w729626 _ _ _ _) (w729626 _ _ _ _)
    w494796).trans (w519954 D w δ (w694462 2 u) M le_rfl)

theorem w501645 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) (δ q : F → F)
    (hap : v090508 2 w δ) (hfr : w702175 w δ q) (w279899 : (2 : F) ≠ 0)
    (hi : o153732 D w (w694462 1 u) < f670928 D w u) (hnn : ¬ w623087 D w (w694462 1 u)) (h0 : w (u 0) < n746359 w u)
    (h2 : w (u 2) = n746359 w u) (h3 : w (u 3) = n746359 w u)
    (hK : w (u 1 * w403562 D δ (u 1 / u 3) (u 0 / u 3) + u 2 * w403562 D δ (u 2 / u 3) (u 0 / u 3)) ≤
      w (u 3 * v407895 D (u 0 / u 3))) :
    v885041 w u (u 0 * v674267 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + v407895 D (u 1 / u 3) * w868153 D u / u 2) ≤
      w450672 D w δ (w694462 1 u) := by
  have w713276 := hu.ne
  have n1 := w713276 1
  have w570428 := w713276 2
  have w074350 := w713276 3
  have hN : n746359 w u ≠ 0 := by rw [← h3]; exact (Valuation.ne_zero_iff w).2 w074350
  have hle : ∀ k, w (u k / u 3) ≤ 1 := by
    intro k
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 w074350)), h3]
    exact w046069 w u k
  have hX : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (w713276 k) w074350
  have hep := w200857 D w u
  have hb := w506670 D u hu w h2 h3 h0 hi
  have w573381 : w694462 1 u = u ∘ Equiv.swap 1 2 := rfl
  have w590860 : n746359 w (w694462 1 u) = n746359 w u := by rw [w573381, w641135]
  have w822471 : f670928 D w (w694462 1 u) = f670928 D w u := by rw [w573381, w847387]
  have w961853 : w694462 1 u 0 = u 0 := rfl
  have hv1 : w694462 1 u 1 = u 2 := rfl
  have w291978 : w694462 1 u 2 = u 1 := rfl
  have w677075 : w694462 1 u 3 = u 3 := rfl
  have hsum : w (w694462 1 u 0 + w694462 1 u 1) = n746359 w u := by
    rw [w961853, hv1, Valuation.map_add_eq_of_lt_right w (h2 ▸ h0), h2]
  have hscv : v081207 w (w694462 1 u) = 1 := by
    unfold w439130.w469703.v081207
    rw [w590860, w961853, hv1, w291978, w677075, h3, h2, hb, max_eq_right h0.le, max_self, min_self,
      div_self hN]
  have w890153 : w (w694462 1 u 0 + w694462 1 u 1) / n746359 w (w694462 1 u) = v081207 w (w694462 1 u) := by
    rw [hscv, hsum, w590860, div_self hN]
  have w863007 : v081207 w (w694462 1 u) ≠ 0 := by rw [hscv]; exact one_ne_zero
  have hjs : w541482 D w δ (w694462 1 u) = w (u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) *
      w403562 D δ (u 3 / u 2) (u 0 / u 2) ^ 7) := by
    unfold w439130.w559789.w541482
    rw [if_neg hnn, if_neg (by rw [w961853, w590860]; exact ne_of_lt h0)]
    have w532917 : w023256 (w694462 1 u) = u ∘ ((Equiv.swap (2 : Fin 4) 3).trans
        ((Equiv.swap (1 : Fin 4) 3).trans (Equiv.swap (0 : Fin 4) 1))) := by
      funext k
      fin_cases k <;> rfl
    rw [w532917, w104180 D w δ u w713276 h3]
    rfl
  set M := max (max (f670928 D w (w694462 1 u) * o153732 D w (w694462 1 u))
    ((w (w694462 1 u 0 + w694462 1 u 1) / n746359 w (w694462 1 u)) ^ 7 * f670928 D w (w694462 1 u) ^ 2 /
      v081207 w (w694462 1 u) ^ 5)) (w541482 D w δ (w694462 1 u) ^ 2) with w357003
  have hM : (1 * f670928 D w u) ^ 2 ≤ M := by
    refine le_trans (le_of_eq ?_) (le_max_of_le_left (le_max_right _ _))
    rw [w890153, w250228 w863007, hscv, w822471]
  have w729626 : ∀ i j k l, pp D w u i j * pp D w u k l ≤ M := by
    intro i j k l
    refine le_trans ?_ hM
    rw [one_mul, sq]
    exact mul_le_mul' (hep i j) (hep k l)
  obtain ⟨w614346, w909425, w022163, w438494⟩ := w639733 D w u w713276 h2 h3 1 M (hle 0) (hle 1) hM
  have gj := w315806 w u w713276 (w403562 D δ (u 3 / u 2) (u 0 / u 2)) (w541482 D w δ (w694462 1 u)) M
    (hle 0) hjs.symm.le (le_max_right _ _)
  have hinv := w333320 D w δ hap w279899 (hX 2) (hX 0)
  rw [inv_div, div_div_div_cancel_right₀ w074350] at hinv
  have hJ2 : w (w403562 D δ (u 2 / u 3) (u 0 / u 3)) ≤ max (w (w403562 D δ (u 3 / u 2) (u 0 / u 2)))
      (max (w (v407895 D (u 0 / u 2))) (w (v407895 D (u 2 / u 3)))) := by
    rw [← add_sub_cancel_left (w403562 D δ (u 3 / u 2) (u 0 / u 2)) (w403562 D δ (u 2 / u 3) (u 0 / u 3))]
    exact (Valuation.map_sub w _ _).trans (max_le (le_max_of_le_right hinv) (le_max_left _ _))
  have w233623 := w875486 w _ _ _ _ _ _ M hJ2 gj w022163 w438494
  have hJ1 : w (w403562 D δ (u 1 / u 3) (u 0 / u 3)) ≤ max (w (w403562 D δ (u 2 / u 3) (u 0 / u 3)))
      (w (v407895 D (u 0 / u 3))) := by
    have e : w403562 D δ (u 1 / u 3) (u 0 / u 3) =
        (u 1 * w403562 D δ (u 1 / u 3) (u 0 / u 3) + u 2 * w403562 D δ (u 2 / u 3) (u 0 / u 3)) / u 1 -
          u 2 / u 1 * w403562 D δ (u 2 / u 3) (u 0 / u 3) := by
      field_simp
      ring
    have h1 : w ((u 1 * w403562 D δ (u 1 / u 3) (u 0 / u 3) + u 2 * w403562 D δ (u 2 / u 3) (u 0 / u 3)) /
        u 1) ≤ w (v407895 D (u 0 / u 3)) := by
      rw [map_div₀]
      refine (div_le_div_of_nonneg_right hK zero_le).trans (le_of_eq ?_)
      rw [map_mul, h3, hb, mul_div_cancel_left₀ _ hN]
    have h2' : w (u 2 / u 1 * w403562 D δ (u 2 / u 3) (u 0 / u 3)) =
        w (w403562 D δ (u 2 / u 3) (u 0 / u 3)) := by
      rw [map_mul, map_div₀, h2, hb, div_self hN, one_mul]
    rw [e, max_comm]
    exact (Valuation.map_sub w _ _).trans (max_le_max h1 h2'.le)
  have w315688 := w172738 w _ _ _ _ _ M hJ1 w233623 w614346
  have w494796 := w875486 w _ _ _ _ _ _ M (w990190 D w δ hap w279899 u w713276)
    w315688 w909425 w614346
  exact (w127325 D u hu w δ q hfr h2 h3 1 M (hle 0) (hle 1) hM (w729626 _ _ _ _) (w729626 _ _ _ _)
    w494796).trans (w519954 D w δ (w694462 1 u) M le_rfl)

theorem w225058 : w851393 → v652425 → Val fun D u w δ q => ∀ i, o153732 D w (w694462 i u) < f670928 D w u →
    (∀ j, ¬ w623087 D w (w694462 j u)) → w (u 0) < n746359 w u → w (u 2) = n746359 w u → w (u 3) = n746359 w u →
    v885041 w u (u 0 * v674267 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + v407895 D (u 1 / u 3) * w868153 D u / u 2) ≤ w450672 D w δ (w694462 i u) := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr i hi hnn h0 h2' w977972
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have w279899 : (2 : F) ≠ 0 := two_ne_zero
  have w869122 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases w869122 with rfl | rfl | rfl
  · have e : w694462 0 u = u := w944059 u
    rw [e] at hi ⊢
    exact w712989 D u hu w δ q hap hfr w279899 hi (e ▸ hnn 0) h0 h2' w977972
  · have hK := (hA.2.2.1 K F D (u ∘ Equiv.swap 0 2) (w274894 D u hu _) w δ q h2 hap hfr
      (by rw [w641135]; exact w977972)).1
    exact w501645 D u hu w δ q hap hfr w279899 hi (hnn 1) h0 h2' w977972 hK
  · exact w475493 D u hu w δ q hap hfr w279899 (hnn 2) h0 h2' w977972

theorem w887692 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x + y) < w y) : w x = w y := by
  by_contra w713276
  rcases lt_or_gt_of_ne w713276 with h' | h'
  · rw [Valuation.map_add_eq_of_lt_right w h'] at h
    exact lt_irrefl _ h
  · rw [Valuation.map_add_eq_of_lt_left w h'] at h
    exact lt_asymm h h'

theorem w057676 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    v407895 D (a * b) = v407895 D a + v407895 D b := by
  simp only [v407895, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem w820356 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    v407895 D (a / b) = v407895 D (a / c) + v407895 D (c / b) := by
  rw [← w057676 D (div_ne_zero ha hc) (div_ne_zero hc hb)]
  congr 1
  field_simp

theorem w738121 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    v407895 D (b / a) = -v407895 D (a / b) := by
  have h := w820356 D ha ha hb
  rw [div_self ha] at h
  have h1 : v407895 D (1 : F) = 0 := by simp [v407895]
  rw [h1] at h
  linear_combination -h

theorem w871483 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold w439130.w559789.pp
  rw [w738121 D (hu i) (hu j)]
  congr 1
  rw [show u j * u i * (-v407895 D (u i / u j)) ^ 7 = -(u i * u j * v407895 D (u i / u j) ^ 7) by ring,
    Valuation.map_neg]

theorem w496599 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j k : Fin 4) : w (v407895 D (u i / u j)) ^ 7 ≤
      max (w (v407895 D (u i / u k)) ^ 7) (w (v407895 D (u k / u j)) ^ 7) := by
  rw [w820356 D (hu i) (hu j) (hu k)]
  have h := pow_le_pow_left' (Valuation.map_add w (v407895 D (u i / u k)) (v407895 D (u k / u j))) 7
  refine le_trans h ?_
  rcases le_total (w (v407895 D (u i / u k))) (w (v407895 D (u k / u j))) with h' | h'
  · rw [max_eq_right h']
    exact le_max_right _ _
  · rw [max_eq_left h']
    exact le_max_left _ _

theorem w906220 {f : Fin 4 → Fin 4 → Γ} {M : Γ} (hs : ∀ i j, f i j = f j i)
    (ht : ∀ i j k, f i j ≤ max (f i k) (f k j)) (w254759 : f 0 1 < M) (h23 : f 2 3 < M)
    (hp : (f 0 2 < M ∧ f 1 3 < M) ∨ (f 0 3 < M ∧ f 1 2 < M)) : ∀ i j, f i j < M := by
  have w721173 : ∀ i j, f i j < M → f j i < M := fun i j h => by rw [hs]; exact h
  have tr : ∀ i j k, f i k < M → f k j < M → f i j < M := fun i j k h h' =>
    lt_of_le_of_lt (ht i j k) (max_lt h h')
  have w754179 := w721173 0 1 w254759
  have w264725 : f 0 2 < M ∧ f 1 3 < M ∧ f 0 3 < M ∧ f 1 2 < M := by
    rcases hp with ⟨w574193, h13⟩ | ⟨w214862, h12⟩
    · exact ⟨w574193, h13, tr 0 3 1 w254759 h13, tr 1 2 0 w754179 w574193⟩
    · exact ⟨tr 0 2 1 w254759 h12, tr 1 3 0 w754179 w214862, w214862, h12⟩
  obtain ⟨w574193, h13, w214862, h12⟩ := w264725
  have hd : ∀ i k, f i k < M → f i i < M := fun i k h => tr i i k h (w721173 i k h)
  intro i j
  fin_cases i <;> fin_cases j
  all_goals first
    | assumption
    | exact w721173 _ _ (by assumption)
    | exact hd _ 1 (by assumption)
    | exact hd _ 0 (by assumption)
    | exact hd _ 0 (w721173 _ _ (by assumption))

theorem w434599 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ 1 = 1 →
    σ = 1 ∨ σ = Equiv.swap 2 3 := by
  decide

theorem w926969 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ 1 ≠ 1 →
    (σ 1 = 2 ∧ ((σ 2 = 1 ∧ σ 3 = 3) ∨ (σ 2 = 3 ∧ σ 3 = 1))) ∨
      (σ 1 = 3 ∧ ((σ 2 = 1 ∧ σ 3 = 2) ∨ (σ 2 = 2 ∧ σ 3 = 1))) := by
  decide

theorem w673732 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → ∃ j : Fin 3,
    σ * Equiv.swap 1 j.succ = 1 ∨ σ * Equiv.swap 1 j.succ = Equiv.swap 2 3 := by
  decide

theorem w325546 : Val fun D u w _ _ => w623087 D w u → ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 →
    (w623087 D w (u ∘ σ) → σ = 1 ∨ σ = Equiv.swap 2 3) ∧ ∃ j, w623087 D w (w694462 j (u ∘ σ)) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN σ w732630
  have w713276 := hu.ne
  have hsum : u 2 + u 3 = -(u 0 + u 1) := by
    have h := hu.eq
    rw [Fin.sum_univ_four] at h
    linear_combination h
  have hw01 : w (u 0) = w (u 1) := w887692 w hN.2.1
  have w803544 : w (u 2) = w (u 3) := by
    apply w887692 w
    rw [hsum, Valuation.map_neg]
    exact hN.2.2
  have s0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := by decide
  have s1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := by decide
  have s2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := by decide
  have w624511 : Equiv.swap (2 : Fin 4) 3 3 = 2 := by decide
  have w261438 : w623087 D w (u ∘ Equiv.swap 2 3) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [w847387]
      unfold w439130.w559789.o153732
      rw [w210832, w210832, s0, s1, s2, w624511, w871483 D w u w713276 3 2]
      exact hN.1
    · simp only [Function.comp_apply, s0, s1]
      exact hN.2.1
    · simp only [Function.comp_apply, s0, s1, w624511]
      rw [w803544]
      exact hN.2.2
  refine ⟨fun w124770 => ?_, ?_⟩
  · by_cases h1 : σ 1 = 1
    · exact w434599 σ w732630 h1
    · exfalso
      have hc := w926969 σ w732630 h1
      have hs1 : w (u 0) = w (u (σ 1)) := by
        have h := w124770.2.1
        simp only [Function.comp_apply, w732630] at h
        exact w887692 w h
      have w416526 : w (u 0) = w (u 2) := by
        rcases hc with ⟨h', -⟩ | ⟨h', -⟩
        · rwa [h'] at hs1
        · rw [hs1, h', w803544]
      have w878566 : ∀ i, w (u i) = w (u 0) := by
        intro i
        fin_cases i
        · rfl
        · exact hw01.symm
        · exact w416526.symm
        · exact w803544.symm.trans w416526.symm
      have hA : n746359 w u = w (u 0) := by
        refine le_antisymm ?_ (w046069 w u 0)
        unfold n746359
        exact Finset.sup_le fun i _ => (w878566 i).le
      have w671926 : n746359 w u ≠ 0 := by
        rw [hA]
        exact (Valuation.ne_zero_iff w).mpr (w713276 0)
      have hpp : ∀ i j, pp D w u i j = w (v407895 D (u i / u j)) ^ 7 := by
        intro i j
        unfold w439130.w559789.pp
        rw [map_mul, map_mul, map_pow, w878566 i, w878566 j, ← hA, ← pow_two]
        exact mul_div_cancel_left₀ _ (pow_ne_zero 2 w671926)
      have w596599 : ∀ i j, w (v407895 D (u i / u j)) ^ 7 = w (v407895 D (u j / u i)) ^ 7 := by
        intro i j
        rw [← hpp, ← hpp, w871483 D w u w713276]
      have hN1 := hN.1
      unfold w439130.w559789.o153732 at hN1
      rw [max_lt_iff, hpp, hpp] at hN1
      have hσ1 := w124770.1
      rw [w847387] at hσ1
      unfold w439130.w559789.o153732 at hσ1
      rw [w210832, w210832, w732630, max_lt_iff] at hσ1
      have hp : (w (v407895 D (u 0 / u 2)) ^ 7 < f670928 D w u ∧ w (v407895 D (u 1 / u 3)) ^ 7 < f670928 D w u) ∨
          (w (v407895 D (u 0 / u 3)) ^ 7 < f670928 D w u ∧ w (v407895 D (u 1 / u 2)) ^ 7 < f670928 D w u) := by
        rcases hc with ⟨e1, ⟨e2, w694113⟩ | ⟨e2, w694113⟩⟩ | ⟨e1, ⟨e2, w694113⟩ | ⟨e2, w694113⟩⟩ <;>
          rw [e1, e2, w694113, hpp, hpp] at hσ1
        · exact Or.inl hσ1
        · exact Or.inl ⟨hσ1.1, by rw [w596599]; exact hσ1.2⟩
        · exact Or.inr hσ1
        · exact Or.inr ⟨hσ1.1, by rw [w596599]; exact hσ1.2⟩
      have key := w906220 (f := fun i j => w (v407895 D (u i / u j)) ^ 7) (M := f670928 D w u)
        w596599 (fun i j k => w496599 D w u w713276 i j k) hN1.1 hN1.2 hp
      obtain ⟨c, -, hc'⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      have hep : f670928 D w u = pp D w u c.1 c.2 := by
        unfold w439130.w559789.f670928
        exact hc'
      have hk : w (v407895 D (u c.1 / u c.2)) ^ 7 < f670928 D w u := key c.1 c.2
      rw [← hpp, ← hep] at hk
      exact lt_irrefl _ hk
  · obtain ⟨j, hj⟩ := w673732 σ w732630
    refine ⟨j, ?_⟩
    have e : w694462 j (u ∘ σ) = u ∘ ⇑(σ * Equiv.swap 1 j.succ) := by
      unfold w694462
      rw [Equiv.Perm.coe_mul]
      rfl
    rw [e]
    rcases hj with h | h
    · rw [h, Equiv.Perm.coe_one]
      exact hN
    · rw [h]
      exact w261438

theorem w686202 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (Δ m : F)
    (h : w Δ ≤ w 2 * w m) : v885041 w u (Δ / u 0) ≤ w 2 ^ 49 * v885041 w u (m / u 0) := by
  unfold v885041
  have e1 : (∏ i, u i) ^ 2 * (Δ / u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 / u 0 ^ 8 * Δ ^ 7 := by ring
  have e2 : (∏ i, u i) ^ 2 * (m / u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 / u 0 ^ 8 * m ^ 7 := by ring
  rw [e1, e2, map_mul, map_mul, map_pow, map_pow]
  have h7 : w Δ ^ 7 ≤ (w 2 * w m) ^ 7 := pow_le_pow_left' h 7
  calc (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w Δ ^ 7) ^ 7
      ≤ (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * (w 2 * w m) ^ 7) ^ 7 :=
        pow_le_pow_left' (mul_le_mul_right h7 _) 7
    _ = w 2 ^ 49 * (w ((∏ i, u i) ^ 2 / u 0 ^ 8) * w m ^ 7) ^ 7 := by
        simp only [mul_pow, ← pow_mul]
        exact mul_left_comm _ _ _

namespace w196488

theorem w092186 {F : Type} [Field F] (w : Valuation F Γ) (x y c : F) (hc : c ≠ 0)
    (h : w (x * c) ≤ w (y * c)) : w x ≤ w y := by
  rw [map_mul, map_mul] at h
  exact (mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc))).1 h

theorem w760861 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (h2 : (2 : F) ≠ 0) :
    (∀ g h, w403562 D δ h g = -w403562 D δ g h) ∧ (∀ g, w403562 D δ g g = 0) ∧
    (∀ g g' h, g ≠ 0 → g' ≠ 0 → h ≠ 0 →
      w (w403562 D δ (g * g') h - w403562 D δ g h - w403562 D δ g' h) ≤ w (v407895 D h)) ∧
    (∀ h, h ≠ 0 → w (w403562 D δ (-1) h) ≤ w (v407895 D h)) ∧
    (∀ g h, g ≠ 0 → h ≠ 0 → w g ≤ 1 →
      w ((1 + g) * w403562 D δ (1 + g) h - g * w403562 D δ g h) ≤ w (v407895 D h)) := by
  obtain ⟨w081924, hmul, -⟩ := hap
  simp only [Nat.cast_ofNat] at w081924 hmul
  have h0 : δ 0 = 0 := by
    have := w081924 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg,
      le_zero_iff, Valuation.zero_iff] at this
    exact this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by rw [add_neg_cancel, h0]; ring
    rw [e]
    refine Valuation.map_sub_le _ ?_ h1
    rw [Valuation.map_neg]
    refine (w081924 1 (-1)).trans ?_
    simp [Valuation.map_neg]
  have hneg : ∀ h, h ≠ 0 → w (w403562 D δ (-1) h) ≤ w (v407895 D h) := by
    intro h hh
    refine w092186 w _ _ 2 h2 ?_
    have e : w403562 D δ (-1) h * 2 = -δ (-1) * v407895 D h := by
      simp only [w403562, symbol, v407895, Derivation.map_neg, Derivation.map_one_eq_zero, neg_zero]
      field_simp
      ring
    rw [e, map_mul, map_mul, Valuation.map_neg, mul_comm (w (v407895 D h))]
    exact mul_le_mul' hm1 le_rfl
  refine ⟨fun g h => ?_, fun g => ?_, fun g g' h hg hg' hh => ?_, hneg, fun g h hg hh hw => ?_⟩
  · simp only [w403562, symbol]
    ring
  · simp [w403562, symbol]
  · refine w092186 w _ _ (2 * (g * g')) (mul_ne_zero h2 (mul_ne_zero hg hg')) ?_
    have e : (w403562 D δ (g * g') h - w403562 D δ g h - w403562 D δ g' h) * (2 * (g * g')) =
        v407895 D h * (δ (g * g') - g * δ g' - g' * δ g) := by
      simp only [w403562, symbol, v407895, Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e, map_mul, map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, map_mul]
    exact hmul g g'
  · by_cases hg1 : 1 + g = 0
    · have eg : g = -1 := by linear_combination hg1
      rw [hg1, zero_mul, zero_sub, eg, neg_one_mul, neg_neg]
      exact hneg h hh
    · refine w092186 w _ _ 2 h2 ?_
      have e : ((1 + g) * w403562 D δ (1 + g) h - g * w403562 D δ g h) * 2 =
          (δ (1 + g) - δ g) * v407895 D h := by
        simp only [w403562, symbol, v407895, Derivation.map_add, Derivation.map_one_eq_zero, zero_add]
        field_simp
        ring
      rw [e, map_mul, map_mul, mul_comm (w (v407895 D h))]
      refine mul_le_mul' ?_ le_rfl
      have e2 : δ (1 + g) - δ g = (δ (1 + g) - δ 1 - δ g) + δ 1 := by ring
      rw [e2]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ h1)
      refine (w081924 1 g).trans ?_
      rw [map_one, max_eq_left hw, mul_one]

theorem w191694 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (h2 : (2 : F) ≠ 0) (b V X : F) (M : Γ) (w055743 : b ≠ 0) (hV : V ≠ 0) (hX : 1 + b = -X)
    (hb : w b < 1) (hM1 : w (b * w403562 D δ V b) ≤ M) (hM2 : w (b * v407895 D V) ≤ M)
    (hM3 : w (v407895 D X) ≤ M) :
    w (b * v407895 D (-V)) ≤ M ∧ w (b * v407895 D b) ≤ M ∧ w (b * v407895 D (1 + b)) ≤ M ∧
    w (b * w403562 D δ (-V) b) ≤ M ∧ w (b * w403562 D δ b (-V)) ≤ M ∧
    w (b * w403562 D δ (1 + b) (-V)) ≤ M ∧ w (b * w403562 D δ (-V) (1 + b)) ≤ M ∧
    w (b * w403562 D δ (1 + b) b) ≤ M ∧ w (b * w403562 D δ b (1 + b)) ≤ M := by
  obtain ⟨hanti, w547274, w081924, hneg, hshift⟩ := w760861 D w δ hap h2
  have h1b : w (1 + b) = 1 := w.map_one_add_of_lt hb
  have w445363 : w b ≤ 1 := hb.le
  have w629270 : 1 + b ≠ 0 := by
    intro h
    rw [h, map_zero] at h1b
    exact zero_ne_one h1b
  have w966046 : X ≠ 0 := by
    intro h
    rw [h, neg_zero] at hX
    exact w629270 hX
  have w167091 : w X = 1 := by
    rw [show X = -(1 + b) by rw [hX, neg_neg], w.map_neg, h1b]
  have w484283 : ∀ g : F, v407895 D (-g) = v407895 D g := by
    intro g
    unfold v407895
    rw [map_neg, neg_div_neg_eq]
  have w826361 : D b = -D X := by
    rw [show b = -X - 1 by linear_combination hX, map_sub, map_neg,
      Derivation.map_one_eq_zero, sub_zero]
  have w562422 : b * v407895 D b = D b := by
    unfold v407895
    field_simp
  have hDX : D X = X * v407895 D X := by
    unfold v407895
    field_simp
  have e2 : w (b * v407895 D b) ≤ M := by
    rw [w562422, w826361, w.map_neg, hDX, map_mul, w167091, one_mul]
    exact hM3
  have e1 : w (b * v407895 D (-V)) ≤ M := by
    rw [w484283]
    exact hM2
  have w825926 : v407895 D (1 + b) = D b / (1 + b) := by
    unfold v407895
    rw [map_add, Derivation.map_one_eq_zero, zero_add]
  have w694113 : w (b * v407895 D (1 + b)) ≤ M := by
    calc w (b * v407895 D (1 + b)) = w b * w (b * v407895 D b) := by
          rw [w825926, w562422, map_mul, map_div₀, h1b, div_one]
      _ ≤ w (b * v407895 D b) := mul_le_of_le_one_left' w445363
      _ ≤ M := e2
  have hdiff : w (w403562 D δ (-V) b - w403562 D δ V b) ≤ w (v407895 D b) := by
    have hA := w081924 (-1) V b (neg_ne_zero.mpr one_ne_zero) hV w055743
    have hB := hneg b w055743
    rw [show w403562 D δ (-V) b - w403562 D δ V b =
      (w403562 D δ ((-1) * V) b - w403562 D δ (-1) b - w403562 D δ V b) + w403562 D δ (-1) b by
        rw [neg_one_mul]; ring]
    exact w.map_add_le hA hB
  have w033666 : w (b * w403562 D δ (-V) b) ≤ M := by
    rw [show b * w403562 D δ (-V) b = b * (w403562 D δ (-V) b - w403562 D δ V b) + b * w403562 D δ V b by ring]
    refine w.map_add_le ?_ hM1
    calc w (b * (w403562 D δ (-V) b - w403562 D δ V b)) ≤ w b * w (v407895 D b) := by
          rw [map_mul]; exact mul_le_mul_right hdiff _
      _ = w (b * v407895 D b) := (map_mul w b _).symm
      _ ≤ M := e2
  have w574061 : w (b * w403562 D δ b (-V)) ≤ M := by
    rw [hanti (-V) b, mul_neg, w.map_neg]
    exact w033666
  have key : ∀ h : F, h ≠ 0 → w (b * v407895 D h) ≤ M → w (b * w403562 D δ b h) ≤ M →
      w (b * w403562 D δ (1 + b) h) ≤ M := by
    intro h hh hom w610183
    have hS := hshift b h w055743 hh w445363
    have hw : w (b * w403562 D δ (1 + b) h) = w (b * ((1 + b) * w403562 D δ (1 + b) h)) := by
      simp only [map_mul, h1b, one_mul]
    rw [hw, show b * ((1 + b) * w403562 D δ (1 + b) h) =
      b * ((1 + b) * w403562 D δ (1 + b) h - b * w403562 D δ b h) + b * (b * w403562 D δ b h) by ring]
    refine w.map_add_le ?_ ?_
    · calc w (b * ((1 + b) * w403562 D δ (1 + b) h - b * w403562 D δ b h)) ≤ w b * w (v407895 D h) := by
            rw [map_mul]; exact mul_le_mul_right hS _
        _ = w (b * v407895 D h) := (map_mul w b _).symm
        _ ≤ M := hom
    · rw [map_mul]
      exact (mul_le_of_le_one_left' w445363).trans w610183
  have w727708 := key (-V) (neg_ne_zero.mpr hV) e1 w574061
  have w734877 := key b w055743 e2 (by rw [w547274, mul_zero, map_zero]; exact zero_le)
  have w586233 : w (b * w403562 D δ (-V) (1 + b)) ≤ M := by
    rw [hanti (1 + b) (-V), mul_neg, w.map_neg]
    exact w727708
  have w089285 : w (b * w403562 D δ b (1 + b)) ≤ M := by
    rw [hanti (1 + b) b, mul_neg, w.map_neg]
    exact w734877
  exact ⟨e1, e2, w694113, w033666, w574061, w727708, w586233, w734877, w089285⟩


theorem w079370 : Val fun D u w δ _ => w623087 D w u →
    w ((u 0 + u 1) / u 3) < 1 ∧ w (1 + ((u 0 + u 1) / u 3)) = 1 ∧
    w (((u 0 + u 1) / u 3) * v407895 D (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * v407895 D ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * v407895 D (1 + ((u 0 + u 1) / u 3))) ≤
      max (w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * w403562 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * w403562 D δ ((u 0 + u 1) / u 3) (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * w403562 D δ (1 + ((u 0 + u 1) / u 3)) (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * w403562 D δ (-u 1 / u 3) (1 + ((u 0 + u 1) / u 3))) ≤
      max (w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * w403562 D δ (1 + ((u 0 + u 1) / u 3)) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * w403562 D δ ((u 0 + u 1) / u 3) (1 + ((u 0 + u 1) / u 3))) ≤
      max (w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  have w392273 : (2 : F) ≠ 0 := by
    have : (2 : F) = algebraMap K F 2 := by rw [map_ofNat]
    rw [this]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have hu3 : u 3 ≠ 0 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have w055743 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) hu3
  have hV : u 1 / u 3 ≠ 0 := div_ne_zero (hu.ne 1) hu3
  have hX : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by
    field_simp
    linear_combination hsum
  have hb : w ((u 0 + u 1) / u 3) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (w.pos_iff.mpr hu3)).mpr hN.2.2
  have h1b : w (1 + (u 0 + u 1) / u 3) = 1 := w.map_one_add_of_lt hb
  obtain ⟨e1, e2, w694113, w033666, w574061, w727708, w586233, w734877, w089285⟩ := w191694 D w δ hap w392273
    ((u 0 + u 1) / u 3) (u 1 / u 3) (u 2 / u 3)
    (max (w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
      (max (w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3))))) w055743 hV hX hb (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  simp only [neg_div] at *
  exact ⟨hb, h1b, e1, e2, w694113, w033666, w574061, w727708, w586233, w734877, w089285⟩

theorem w482522 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    v407895 D (x / y) = -v407895 D (y / x) := by
  unfold v407895
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem w519183 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    v407895 D (g * h) = v407895 D g + v407895 D h := by
  unfold v407895
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem w433041 : Val fun D u w δ _ => w623087 D w u →
    w (((u 0 + u 1) / u 3) * v407895 D (u 3 / u 2)) ≤
      max (w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * v407895 D (((u 0 + u 1) / u 3) * (u 3 / u 2))) ≤
      max (w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * w403562 D δ (u 3 / u 2) (-u 1 / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * w403562 D δ (u 3 / u 2) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * w403562 D δ ((u 0 + u 1) / u 3) (u 3 / u 2)) ≤
      max (w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * w403562 D δ (-u 1 / u 3) (((u 0 + u 1) / u 3) * (u 3 / u 2))) ≤
      max (w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) ∧
    w (((u 0 + u 1) / u 3) * w403562 D δ (u 3 / u 2) (((u 0 + u 1) / u 3) * (u 3 / u 2))) ≤
      max (w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨hb1, w440828, hU, w917417, -, -, w047855, w777678, -, w357702, -⟩ :=
    w079370 K F D u hu w δ q h2 hap hfr hN
  have w376289 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  obtain ⟨hanti, w547274, w081924, hneg, -⟩ := w760861 D w δ hap w376289
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have w156631 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) (hu.ne 3)
  have hUne : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have w339715 : u 3 / u 2 ≠ 0 := div_ne_zero (hu.ne 3) (hu.ne 2)
  have w437672 : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    intro h
    rw [h, map_zero] at w440828
    exact zero_ne_one w440828
  have w994756 : (1 + (u 0 + u 1) / u 3) * (u 3 / u 2) = -1 := by
    have e : 1 + (u 0 + u 1) / u 3 = -u 2 / u 3 := by
      field_simp [hu.ne 3]
      linear_combination hs
    rw [e]
    field_simp [hu.ne 3, hu.ne 2]
  have w060571 : v407895 D (u 3 / u 2) = -v407895 D (u 2 / u 3) :=
    w482522 D _ _ (hu.ne 3) (hu.ne 2)
  set b := (u 0 + u 1) / u 3 with w860044
  set U := -u 1 / u 3 with w119769
  set W := u 3 / u 2 with w591657
  set M := max (w (b * w403562 D δ (u 1 / u 3) b))
    (max (w (b * v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) with hM
  have hC : w (v407895 D (u 2 / u 3)) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hmul : ∀ x y : F, w x ≤ w y → w (b * x) ≤ w (b * y) := fun x y h => by
    rw [map_mul, map_mul]
    gcongr
  have w279790 : w (b * w403562 D δ (-1) U) ≤ M := (hmul _ _ (hneg U hUne)).trans hU
  have w427452 : w (b * w403562 D δ (-1) b) ≤ M := (hmul _ _ (hneg b w156631)).trans w917417
  have g1 : w (b * v407895 D W) ≤ M := by
    rw [w060571, mul_neg, Valuation.map_neg, map_mul]
    exact (mul_le_of_le_one_left' hb1.le).trans hC
  have g2 : w (b * v407895 D (b * W)) ≤ M := by
    rw [w519183 D b W w156631 w339715, mul_add]
    exact Valuation.map_add_le _ w917417 g1
  have w731638 : w (b * w403562 D δ W U) ≤ M := by
    have e : b * w403562 D δ W U = b * w403562 D δ (-1) U - b * w403562 D δ (1 + b) U -
        b * (w403562 D δ ((1 + b) * W) U - w403562 D δ (1 + b) U - w403562 D δ W U) := by
      rw [w994756]
      ring
    rw [e]
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ w279790 w777678)
      ((hmul _ _ (w081924 _ _ _ w437672 w339715 hUne)).trans hU)
  have w969539 : w (b * w403562 D δ W b) ≤ M := by
    have e : b * w403562 D δ W b = b * w403562 D δ (-1) b - b * w403562 D δ (1 + b) b -
        b * (w403562 D δ ((1 + b) * W) b - w403562 D δ (1 + b) b - w403562 D δ W b) := by
      rw [w994756]
      ring
    rw [e]
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ w427452 w357702)
      ((hmul _ _ (w081924 _ _ _ w437672 w339715 w156631)).trans w917417)
  have w120277 : w (b * w403562 D δ b W) ≤ M := by
    rw [hanti W b, mul_neg, Valuation.map_neg]
    exact w969539
  have w393090 : w (b * w403562 D δ U (b * W)) ≤ M := by
    have e : b * w403562 D δ U (b * W) = -(b * w403562 D δ b U + b * w403562 D δ W U +
        b * (w403562 D δ (b * W) U - w403562 D δ b U - w403562 D δ W U)) := by
      rw [hanti (b * W) U]
      ring
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ w047855 w731638)
      ((hmul _ _ (w081924 _ _ _ w156631 w339715 hUne)).trans hU)
  have w002667 : w (b * w403562 D δ W (b * W)) ≤ M := by
    have e : b * w403562 D δ W (b * W) = -(b * w403562 D δ b W +
        b * (w403562 D δ (b * W) W - w403562 D δ b W - w403562 D δ W W)) := by
      rw [hanti (b * W) W, w547274 W]
      ring
    rw [e, Valuation.map_neg]
    exact Valuation.map_add_le _ w120277 ((hmul _ _ (w081924 _ _ _ w156631 w339715 w339715)).trans g1)
  exact ⟨g1, g2, w731638, w969539, w120277, w393090, w002667⟩

theorem w664160 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    v407895 D (x * y) = v407895 D x + v407895 D y := by
  unfold v407895
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem w409766 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (x y : F) : v489398 D δ q x y = v489398 D δ q y x := by
  unfold v489398 w403562 symbol
  ring

theorem w829491 : w775528 fun {_ F} _ _ _ D u => ∀ δ q : F → F,
    w057948 D δ q u - w057948 D δ q (u ∘ Equiv.swap 2 3) = -(((u 0 + u 1) / u 3) ^ 2 * ((v489398 D δ q ((-u 1 / u 3) * (u 3 / u 2)) (((u 0 + u 1) / u 3) * (u 3 / u 2)) - v489398 D δ q (-u 1 / u 3) (((u 0 + u 1) / u 3) * (u 3 / u 2)) - v489398 D δ q (u 3 / u 2) (((u 0 + u 1) / u 3) * (u 3 / u 2))) +
      (v489398 D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (-u 1 / u 3) - v489398 D δ q ((u 0 + u 1) / u 3) (-u 1 / u 3) - v489398 D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (v489398 D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (u 3 / u 2) - v489398 D δ q ((u 0 + u 1) / u 3) (u 3 / u 2) - v489398 D δ q (u 3 / u 2) (u 3 / u 2)) +
      (v489398 D δ q (u 3 / u 2) (u 3 / u 2) - v407895 D (u 3 / u 2) ^ 2) -
      (v489398 D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) (-u 1 / u 3) - v489398 D δ q (1 + ((u 0 + u 1) / u 3)) (-u 1 / u 3) - v489398 D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (v489398 D δ q (-1) (-u 1 / u 3) - v407895 D (-u 1 / u 3) ^ 2) -
      (v489398 D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) ((u 0 + u 1) / u 3) - v489398 D δ q (1 + ((u 0 + u 1) / u 3)) ((u 0 + u 1) / u 3) - v489398 D δ q (u 3 / u 2) ((u 0 + u 1) / u 3)) +
      (v489398 D δ q (-1) ((u 0 + u 1) / u 3) - v407895 D ((u 0 + u 1) / u 3) ^ 2))) +
      ((((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * v489398 D δ q (-u 1 / u 3) (1 + ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * v489398 D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) - ((u 0 + u 1) / u 3) * v407895 D (-u 1 / u 3) * (v407895 D ((u 0 + u 1) / u 3) - v407895 D (-u 1 / u 3))) +
      ((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * v489398 D δ q ((u 0 + u 1) / u 3) (1 + ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * v489398 D δ q ((u 0 + u 1) / u 3) ((u 0 + u 1) / u 3) - ((u 0 + u 1) / u 3) * v407895 D ((u 0 + u 1) / u 3) * (v407895 D ((u 0 + u 1) / u 3) - v407895 D ((u 0 + u 1) / u 3))) +
      ((u 0 + u 1) / u 3) ^ 4 * (v489398 D δ q ((u 0 + u 1) / u 3) ((u 0 + u 1) / u 3) - v407895 D ((u 0 + u 1) / u 3) ^ 2)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) +
      (-2 * (((u 0 + u 1) / u 3) * (1 + 2 * ((u 0 + u 1) / u 3) + 3 * ((u 0 + u 1) / u 3) ^ 2 + ((u 0 + u 1) / u 3) ^ 3) * v407895 D (-u 1 / u 3) * (v407895 D (-u 1 / u 3) - v407895 D ((u 0 + u 1) / u 3)) +
      ((u 0 + u 1) / u 3) ^ 2 * (1 + ((u 0 + u 1) / u 3)) ^ 2 * v407895 D ((u 0 + u 1) / u 3) ^ 2 + ((u 0 + u 1) / u 3) ^ 3 * v489398 D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) := by
  intro K F _ _ _ _ _ D u hu δ q
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have w254759 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have hswap : w057948 D δ q (u ∘ Equiv.swap 2 3) =
      (((u 0 + u 1) / u 2) ^ 2 * v489398 D δ q (-u 1 / u 2) ((u 0 + u 1) / u 2) +
        (u 0 + u 1) / u 2 * v407895 D (-u 1 / u 2) *
          (v407895 D ((u 0 + u 1) / u 2) - v407895 D (-u 1 / u 2))) / (1 + (u 0 + u 1) / u 2) ^ 2 := by
    unfold w057948
    simp only [Function.comp_apply]
    rw [show Equiv.swap (2 : Fin 4) 3 0 = 0 from by decide,
      show Equiv.swap (2 : Fin 4) 3 1 = 1 from by decide,
      show Equiv.swap (2 : Fin 4) 3 3 = 2 from by decide]
  have w994756 : (u 0 + u 1) / u 2 = (u 0 + u 1) / u 3 * (u 3 / u 2) := by
    field_simp
  have hUW : -u 1 / u 2 = -u 1 / u 3 * (u 3 / u 2) := by
    field_simp
  have hm1 : (1 + (u 0 + u 1) / u 3) * (u 3 / u 2) = -1 := by
    field_simp
    linear_combination hs
  rw [hswap, w994756, hUW, hm1]
  dsimp only [w057948]
  set b := (u 0 + u 1) / u 3 with w860044
  set U := -u 1 / u 3 with w119769
  set W := u 3 / u 2 with w591657
  have w055743 : b ≠ 0 := div_ne_zero w254759 h3
  have w416294 : U ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1) h3
  have w547309 : W ≠ 0 := div_ne_zero h3 h2
  have hb1 : 1 + b ≠ 0 := by
    intro h
    rw [h, zero_mul] at hm1
    exact one_ne_zero (neg_eq_zero.mp hm1.symm)
  have hD : D ((1 + b) * W) = 0 := by
    rw [hm1, map_neg, Derivation.map_one_eq_zero, neg_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, Derivation.map_one_eq_zero,
    zero_add] at hD
  have w102958 : D W = -(W * D b) / (1 + b) := by
    field_simp
    linear_combination hD
  have w060571 : v407895 D W = -(b * v407895 D b) / (1 + b) := by
    unfold v407895
    rw [w102958]
    field_simp
  have hW : W = -1 / (1 + b) := by
    field_simp
    linear_combination hm1
  rw [w664160 D U W w416294 w547309, w664160 D b W w055743 w547309, w060571,
    w409766 D δ q (b * W) U, w409766 D δ q (b * W) W,
    w409766 D δ q b U, w409766 D δ q W b,
    w409766 D δ q (1 + b) U, w409766 D δ q (1 + b) b]
  clear_value b U W
  generalize v489398 D δ q (U * W) (b * W) = f1
  generalize v489398 D δ q U (b * W) = f2
  generalize v489398 D δ q W (b * W) = w207706
  generalize v489398 D δ q U b = w816711
  generalize v489398 D δ q W U = w337210
  generalize v489398 D δ q b W = w182488
  generalize v489398 D δ q W W = w544219
  generalize v489398 D δ q U (1 + b) = w075745
  generalize v489398 D δ q (-1) U = w769193
  generalize v489398 D δ q b (1 + b) = w287759
  generalize v489398 D δ q (-1) b = w554925
  generalize v489398 D δ q b b = w885901
  generalize v407895 D U = w121314
  generalize v407895 D b = w557745
  subst hW
  field_simp
  ring

theorem w632431 {F : Type} [Field F] (w : Valuation F Γ) (b E : F) (s M : Γ)
    (hE : w E ≤ w 2 * s ^ 2) (hs : w b * s ≤ M) : w (b ^ 2 * E) ≤ w 2 * M ^ 2 := by
  rw [map_mul, map_pow]
  calc w b ^ 2 * w E ≤ w b ^ 2 * (w 2 * s ^ 2) := mul_le_mul_right hE _
    _ = w 2 * (w b * s) ^ 2 := by rw [mul_pow]; exact mul_left_comm _ _ _
    _ ≤ w 2 * M ^ 2 := mul_le_mul_right (pow_le_pow_left' hs 2) _

theorem w906608 (a x y M : Γ) (hx : a * x ≤ M) (hy : a * y ≤ M) :
    a * max x y ≤ M := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem w338786 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b g h : F) (M : Γ)
    (h1 : w (b * w403562 D δ g h) ≤ M) (h2 : w (b * v407895 D g) ≤ M) (h3 : w (b * v407895 D h) ≤ M) :
    w b * size D w δ g h ≤ M := by
  unfold size
  rw [map_mul] at h1 h2 h3
  exact w906608 _ _ _ _ h1 (w906608 _ _ _ _ h2 h3)

theorem w422409 {F : Type} [Field F] (w : Valuation F Γ)
    (b e1 e2 w694113 w033666 w574061 w727708 w586233 w734877 : F) (T : Γ)
    (h1 : w (b ^ 2 * e1) ≤ T) (h2 : w (b ^ 2 * e2) ≤ T) (h3 : w (b ^ 2 * w694113) ≤ T)
    (h4 : w (b ^ 2 * w033666) ≤ T) (h5 : w (b ^ 2 * w574061) ≤ T) (w911673 : w (b ^ 2 * w727708) ≤ T)
    (h7 : w (b ^ 2 * w586233) ≤ T) (w376869 : w (b ^ 2 * w734877) ≤ T) :
    w (b ^ 2 * (e1 + e2 + w694113 + w033666 - w574061 + w727708 - w586233 + w734877)) ≤ T := by
  rw [show b ^ 2 * (e1 + e2 + w694113 + w033666 - w574061 + w727708 - w586233 + w734877) = b ^ 2 * e1 + b ^ 2 * e2
      + b ^ 2 * w694113 + b ^ 2 * w033666 - b ^ 2 * w574061 + b ^ 2 * w727708 - b ^ 2 * w586233 + b ^ 2 * w734877 by ring]
  exact w.map_add_le (w.map_sub_le (w.map_add_le (w.map_sub_le (w.map_add_le
    (w.map_add_le (w.map_add_le h1 h2) h3) h4) h5) w911673) h7) w376869

theorem w445404 : w851393 → Val fun D u w δ q => w623087 D w u →
    w (((u 0 + u 1) / u 3) ^ 2 * ((v489398 D δ q ((-u 1 / u 3) * (u 3 / u 2)) (((u 0 + u 1) / u 3) * (u 3 / u 2)) - v489398 D δ q (-u 1 / u 3) (((u 0 + u 1) / u 3) * (u 3 / u 2)) - v489398 D δ q (u 3 / u 2) (((u 0 + u 1) / u 3) * (u 3 / u 2))) +
      (v489398 D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (-u 1 / u 3) - v489398 D δ q ((u 0 + u 1) / u 3) (-u 1 / u 3) - v489398 D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (v489398 D δ q (((u 0 + u 1) / u 3) * (u 3 / u 2)) (u 3 / u 2) - v489398 D δ q ((u 0 + u 1) / u 3) (u 3 / u 2) - v489398 D δ q (u 3 / u 2) (u 3 / u 2)) +
      (v489398 D δ q (u 3 / u 2) (u 3 / u 2) - v407895 D (u 3 / u 2) ^ 2) -
      (v489398 D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) (-u 1 / u 3) - v489398 D δ q (1 + ((u 0 + u 1) / u 3)) (-u 1 / u 3) - v489398 D δ q (u 3 / u 2) (-u 1 / u 3)) +
      (v489398 D δ q (-1) (-u 1 / u 3) - v407895 D (-u 1 / u 3) ^ 2) -
      (v489398 D δ q ((1 + ((u 0 + u 1) / u 3)) * (u 3 / u 2)) ((u 0 + u 1) / u 3) - v489398 D δ q (1 + ((u 0 + u 1) / u 3)) ((u 0 + u 1) / u 3) - v489398 D δ q (u 3 / u 2) ((u 0 + u 1) / u 3)) +
      (v489398 D δ q (-1) ((u 0 + u 1) / u 3) - v407895 D ((u 0 + u 1) / u 3) ^ 2))) ≤
      w 2 * (max (w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3))))) ^ 2 := by
  intro hAlg K F _ _ _ _ _ D u w050337 w δ q w503105 hap w613992 w752278
  obtain ⟨-, w347809, w789047, w503436, w349498, -, w122810, w853627, -, w127249, -⟩ :=
    w079370 K F D u w050337 w δ q w503105 hap w613992 w752278
  obtain ⟨w821773, w221389, w234689, w726338, w522864, w312752, w858042⟩ :=
    w433041 K F D u w050337 w δ q w503105 hap w613992 w752278
  have hL := hAlg.2.1 K F D u w050337 w δ q w503105 hap w613992
  have h3 : u 3 ≠ 0 := w050337.ne 3
  have hb : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (w050337.off 0 1 (by decide)) h3
  have hb1 : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    intro h; rw [h, map_zero] at w347809; exact zero_ne_one w347809
  have hU : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (w050337.ne 1)) h3
  have hW : u 3 / u 2 ≠ 0 := div_ne_zero h3 (w050337.ne 2)
  have w994756 := mul_ne_zero hb hW
  set M := max (w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
    (max (w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) with hM
  have w436931 : w ((u 0 + u 1) / u 3 * w403562 D δ (u 3 / u 2) (u 3 / u 2)) ≤ M := by
    simp [w403562, symbol]
  have hS := w338786 D w δ ((u 0 + u 1) / u 3)
  have hX := w906608 (w ((u 0 + u 1) / u 3))
  have hT := w632431 w ((u 0 + u 1) / u 3)
  apply w422409
  · exact hT _ _ _ (hL _ _ _ hU w994756 hW).1
      (hX _ _ _ (hS _ _ _ w312752 w789047 w221389) (hS _ _ _ w858042 w821773 w221389))
  · exact hT _ _ _ (hL _ _ _ hb hU hW).1
      (hX _ _ _ (hS _ _ _ w122810 w503436 w789047) (hS _ _ _ w234689 w821773 w789047))
  · exact hT _ _ _ (hL _ _ _ hb hW hW).1
      (hX _ _ _ (hS _ _ _ w522864 w503436 w821773) (hS _ _ _ w436931 w821773 w821773))
  · exact hT _ _ _ (hL _ _ _ hW hW hW).2.2.1 (by rw [← map_mul]; exact w821773)
  · exact hT _ _ _ (hL _ _ _ hb1 hU hW).1
      (hX _ _ _ (hS _ _ _ w853627 w349498 w789047) (hS _ _ _ w234689 w821773 w789047))
  · exact hT _ _ _ (hL _ _ _ hU hU hU).2.1 (by rw [← map_mul]; exact w789047)
  · exact hT _ _ _ (hL _ _ _ hb1 hb hW).1
      (hX _ _ _ (hS _ _ _ w127249 w349498 w503436) (hS _ _ _ w726338 w821773 w503436))
  · exact hT _ _ _ (hL _ _ _ hb hb hb).2.1 (by rw [← map_mul]; exact w503436)

theorem w629499 {F : Type} [Field F] (w : Valuation F Γ) (b E j o : F) (M : Γ)
    (hE : w E ≤ w 2 * max (w j) (w o) * w o) (hj : w (b * j) ≤ M) (ho : w (b * o) ≤ M) :
    w (b ^ 2 * E) ≤ w 2 * M ^ 2 := by
  have hm : w b * max (w j) (w o) ≤ M := by
    rcases max_choice (w j) (w o) with h | h <;> rw [h, ← map_mul] <;> assumption
  have ho' : w b * w o ≤ M := by rw [← map_mul]; exact ho
  calc w (b ^ 2 * E) = w b ^ 2 * w E := by rw [map_mul, map_pow]
    _ ≤ w b ^ 2 * (w 2 * max (w j) (w o) * w o) := mul_le_mul_right hE _
    _ = w 2 * ((w b * max (w j) (w o)) * (w b * w o)) := by simp only [sq]; ac_rfl
    _ ≤ w 2 * (M * M) := mul_le_mul_right (mul_le_mul' hm ho') _
    _ = w 2 * M ^ 2 := by rw [sq]

theorem w619313 {F : Type} [Field F] (w : Valuation F Γ) (b E o : F) (M : Γ)
    (hb : w b ≤ 1) (hE : w E ≤ w 2 * w o ^ 2) (ho : w (b * o) ≤ M) :
    w (b ^ 4 * E) ≤ w 2 * M ^ 2 := by
  have ho' : w b * w o ≤ M := by rw [← map_mul]; exact ho
  calc w (b ^ 4 * E) = w b ^ 4 * w E := by rw [map_mul, map_pow]
    _ ≤ w b ^ 4 * (w 2 * w o ^ 2) := mul_le_mul_right hE _
    _ = w b ^ 2 * (w 2 * (w b * w o) ^ 2) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ ≤ 1 * (w 2 * M ^ 2) :=
        mul_le_mul' (pow_le_one' hb 2) (mul_le_mul_right (pow_le_pow_left' ho' 2) _)
    _ = w 2 * M ^ 2 := one_mul _

theorem w353549 : w851393 → Val fun D u w δ q => w623087 D w u →
    w ((((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * v489398 D δ q (-u 1 / u 3) (1 + ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * v489398 D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3) - ((u 0 + u 1) / u 3) * v407895 D (-u 1 / u 3) * (v407895 D ((u 0 + u 1) / u 3) - v407895 D (-u 1 / u 3))) +
      ((u 0 + u 1) / u 3) ^ 2 * ((1 + ((u 0 + u 1) / u 3)) ^ 2 * v489398 D δ q ((u 0 + u 1) / u 3) (1 + ((u 0 + u 1) / u 3)) - ((u 0 + u 1) / u 3) ^ 2 * v489398 D δ q ((u 0 + u 1) / u 3) ((u 0 + u 1) / u 3) - ((u 0 + u 1) / u 3) * v407895 D ((u 0 + u 1) / u 3) * (v407895 D ((u 0 + u 1) / u 3) - v407895 D ((u 0 + u 1) / u 3))) +
      ((u 0 + u 1) / u 3) ^ 4 * (v489398 D δ q ((u 0 + u 1) / u 3) ((u 0 + u 1) / u 3) - v407895 D ((u 0 + u 1) / u 3) ^ 2)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) ≤
      w 2 * (max (w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3))))) ^ 2 := by
  intro hA K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨-, hL, -, -⟩ := hA
  have w080602 := hL K F D u hu w δ q h2 hap hfr
  obtain ⟨hb1, hb2, hU, w917417, -, -, -, -, w328980, -, w246939⟩ :=
    w079370 K F D u hu w δ q h2 hap hfr hN
  set b := (u 0 + u 1) / u 3 with w860044
  set U := -u 1 / u 3 with w119769
  set M := max (w (b * w403562 D δ (u 1 / u 3) b)) (max (w (b * v407895 D (u 1 / u 3)))
    (w (v407895 D (u 2 / u 3)))) with w357003
  by_cases w055743 : b = 0
  · rw [w055743]; simp
  have w416294 : U ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have w445363 : w b ≤ 1 := le_of_lt hb1
  have hi := (w080602 U b U w416294 w055743 w416294).2.2.2 w445363 hb2
  have hj := (w080602 b b b w055743 w055743 w055743).2.2.2 w445363 hb2
  have hk := (w080602 b b b w055743 w055743 w055743).2.2.1
  have e1 := w629499 w b _ _ _ M hi w328980 hU
  have e2 := w629499 w b _ _ _ M hj w246939 w917417
  have w694113 := w619313 w b _ _ M w445363 hk w917417
  rw [map_div₀, map_pow, hb2, one_pow, div_one]
  exact Valuation.map_add_le w (Valuation.map_add_le w e1 e2) w694113

theorem w670869 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (hx : w x ≤ 1) :
    w (1 + 2 * x + 3 * x ^ 2 + x ^ 3) ≤ 1 := by
  have e : (1 + 2 * x + 3 * x ^ 2 + x ^ 3 : F) =
      1 + (x + x) + (x ^ 2 + x ^ 2 + x ^ 2) + x ^ 3 := by ring
  have h2 : w (x ^ 2) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx 2
  have h3 : w (x ^ 3) ≤ 1 := by rw [map_pow]; exact pow_le_one' hx 3
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_add_le (le_of_eq w.map_one) ?_) ?_) h3
  · exact w.map_add_le hx hx
  · exact w.map_add_le (w.map_add_le h2 h2) h2

theorem w610343 {F : Type} [Field F] (w : Valuation F Γ) (q : F → F) (g : F)
    (hb : ∀ g, w (q g) ≤ w g ^ 2) (hg : g ≠ 0) : w (q g / g ^ 2) ≤ 1 := by
  have hpos : 0 < w g ^ 2 := pow_pos ((Valuation.pos_iff w).mpr hg) 2
  rw [map_div₀, map_pow, div_le_iff₀ hpos, one_mul]
  exact hb g

theorem w637269 {F : Type} [Field F] (w : Valuation F Γ)
    (b w121314 w557745 j w076694 w340002 P A : F) (M : Γ) (hb : w b ≤ 1) (h1b : w (1 + b) = 1)
    (hU : w (b * w121314) ≤ M) (w994911 : w (b * w557745) ≤ M) (hj : w (b * j) ≤ M)
    (w127002 : w w076694 ≤ 1) (hQb : w w340002 ≤ 1) (hP : b * (w121314 - w557745) = -P) (hA : w (P * w121314) = w A) :
    w (-2 * (b * (1 + 2 * b + 3 * b ^ 2 + b ^ 3) * w121314 * (w121314 - w557745) +
      b ^ 2 * (1 + b) ^ 2 * w557745 ^ 2 + b ^ 3 * (j ^ 2 + w076694 * w557745 ^ 2 + w340002 * w121314 ^ 2 + w121314 * w557745)) /
      (1 + b) ^ 2) ≤ w 2 * max (w A) (M ^ 2) := by
  have e : b * (1 + 2 * b + 3 * b ^ 2 + b ^ 3) * w121314 * (w121314 - w557745) +
      b ^ 2 * (1 + b) ^ 2 * w557745 ^ 2 + b ^ 3 * (j ^ 2 + w076694 * w557745 ^ 2 + w340002 * w121314 ^ 2 + w121314 * w557745) =
      -((1 + 2 * b + 3 * b ^ 2 + b ^ 3) * (P * w121314)) + ((1 + b) ^ 2 * (b * w557745) ^ 2 +
        (b * (b * j) ^ 2 + b * w076694 * (b * w557745) ^ 2 + b * w340002 * (b * w121314) ^ 2 +
          b * (b * w121314) * (b * w557745))) := by
    linear_combination ((1 + 2 * b + 3 * b ^ 2 + b ^ 3) * w121314) * hP
  have hM2 : ∀ x y : F, w x ≤ M → w y ≤ M → w (x * y) ≤ M ^ 2 := fun x y hx hy => by
    rw [map_mul, pow_two]; exact mul_le_mul' hx hy
  have hsq : ∀ c : F, w c ≤ M → w (c ^ 2) ≤ M ^ 2 := fun c hc => by
    rw [map_pow]; exact pow_le_pow_left' hc 2
  have w774095 : ∀ c : F, w c ≤ M ^ 2 → w (b * c) ≤ M ^ 2 := fun c hc => by
    rw [map_mul]; exact (mul_le_mul' hb hc).trans (by rw [one_mul])
  have w187120 : ∀ Q c : F, w Q ≤ 1 → w c ≤ M → w (b * Q * c ^ 2) ≤ M ^ 2 := fun Q c hQ hc => by
    rw [mul_assoc]; refine w774095 _ ?_
    rw [map_mul]; refine (mul_le_mul' hQ (hsq c hc)).trans ?_
    rw [one_mul]
  have hX : w (b * (1 + 2 * b + 3 * b ^ 2 + b ^ 3) * w121314 * (w121314 - w557745) +
      b ^ 2 * (1 + b) ^ 2 * w557745 ^ 2 + b ^ 3 * (j ^ 2 + w076694 * w557745 ^ 2 + w340002 * w121314 ^ 2 + w121314 * w557745)) ≤
      max (w A) (M ^ 2) := by
    rw [e]
    refine w.map_add_le ?_ ?_
    · rw [Valuation.map_neg, map_mul, ← hA]
      exact ((mul_le_mul' (w670869 w b hb) le_rfl).trans (by rw [one_mul])).trans
        (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      refine w.map_add_le ?_ ?_
      · rw [map_mul, map_pow, h1b, one_pow, one_mul]
        exact hsq _ w994911
      · refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) ?_) ?_
        · exact w774095 _ (hsq _ hj)
        · exact w187120 w076694 _ w127002 w994911
        · exact w187120 w340002 _ hQb hU
        · rw [mul_assoc]; exact w774095 _ (hM2 _ _ hU w994911)
  rw [map_div₀, map_pow, h1b, one_pow, div_one, map_mul, Valuation.map_neg]
  exact mul_le_mul' le_rfl hX

theorem w165640 : Val fun D u w δ q => w623087 D w u →
    w (-2 * (((u 0 + u 1) / u 3) * (1 + 2 * ((u 0 + u 1) / u 3) + 3 * ((u 0 + u 1) / u 3) ^ 2 + ((u 0 + u 1) / u 3) ^ 3) * v407895 D (-u 1 / u 3) * (v407895 D (-u 1 / u 3) - v407895 D ((u 0 + u 1) / u 3)) +
      ((u 0 + u 1) / u 3) ^ 2 * (1 + ((u 0 + u 1) / u 3)) ^ 2 * v407895 D ((u 0 + u 1) / u 3) ^ 2 + ((u 0 + u 1) / u 3) ^ 3 * v489398 D δ q (-u 1 / u 3) ((u 0 + u 1) / u 3)) / (1 + ((u 0 + u 1) / u 3)) ^ 2) ≤
      w 2 * max (w (u 0 / u 3 * v407895 D (u 1 / u 3) * v407895 D (u 0 / u 1)))
        ((max (w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (max (w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3))))) ^ 2) := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨hb1, w440828, w105713, w917417, -, w328980, -⟩ := w079370 K F D u hu w δ q h2 hap hfr hN
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h3 := hu.ne 3
  have w254759 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have w416294 : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr h1) h3
  have w055743 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero w254759 h3
  have hP : (u 0 + u 1) / u 3 * (v407895 D (-u 1 / u 3) - v407895 D ((u 0 + u 1) / u 3)) =
      -(u 0 / u 3 * v407895 D (u 0 / u 1)) := by
    unfold v407895
    simp only [Derivation.leibniz_div, map_add, map_neg, smul_eq_mul]
    field_simp
    ring
  have hA : w (u 0 / u 3 * v407895 D (u 0 / u 1) * v407895 D (-u 1 / u 3)) =
      w (u 0 / u 3 * v407895 D (u 1 / u 3) * v407895 D (u 0 / u 1)) := by
    have w535117 : v407895 D (-u 1 / u 3) = v407895 D (u 1 / u 3) := by
      unfold v407895; rw [neg_div, map_neg, neg_div_neg_eq]
    rw [w535117, mul_right_comm]
  unfold v489398
  exact w637269 w _ _ _ _ _ _ _ _ _ hb1.le w440828 w105713 w917417 w328980
    (w610343 w q _ hfr.bound w416294) (w610343 w q _ hfr.bound w055743) hP hA

theorem w365303 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w897359 D u) :
    (u 0 + u 1) * v407895 D (u 1 / u 3) = -(u 0 * v407895 D (u 0 / u 1) + u 2 * v407895 D (u 2 / u 3)) := by
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hs : u 0 / u 3 + u 1 / u 3 + u 2 / u 3 = -1 := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    field_simp
    linear_combination e
  have hD : D (u 0 / u 3) + D (u 1 / u 3) + D (u 2 / u 3) = 0 := by
    have e := congrArg D hs
    rwa [D.map_add, D.map_add, D.map_neg, D.map_one_eq_zero, neg_zero] at e
  have hl := D.leibniz (u 0 / u 1) (u 1 / u 3)
  rw [show u 0 / u 1 * (u 1 / u 3) = u 0 / u 3 by field_simp, smul_eq_mul, smul_eq_mul] at hl
  have he : D (u 0 / u 1) = (D (u 0 / u 3) - u 0 / u 1 * D (u 1 / u 3)) * (u 3 / u 1) := by
    rw [hl]
    field_simp
    ring
  have key : (u 0 + u 1) * v407895 D (u 1 / u 3) + (u 0 * v407895 D (u 0 / u 1) + u 2 * v407895 D (u 2 / u 3)) =
      u 3 * (D (u 0 / u 3) + D (u 1 / u 3) + D (u 2 / u 3)) := by
    unfold w439130.w559789.v407895
    rw [he]
    field_simp
    ring
  rw [hD, mul_zero] at key
  linear_combination key

theorem w816709 {F : Type} [Field F] (w : Valuation F Γ) (a b : F) (hb : w b = 1) :
    w (a * b) = w a := by
  rw [map_mul, hb, mul_one]

theorem w442366 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k : Fin 4) (hk : n746359 w u = w (u k)) :
    pp D w u i j = w (u i * u j * v407895 D (u i / u j) ^ 7 / u k ^ 2) := by
  unfold w439130.w559789.pp
  rw [hk, map_div₀, map_pow]

theorem w740694 : Val fun D u w δ _ => w623087 D w u →
    v885041 w u (u 0 / u 3 * v407895 D (u 1 / u 3) * v407895 D (u 0 / u 1) / u 0) ≤ w450672 D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q _ _ _ hN
  obtain ⟨-, hb1, w924906⟩ := hN
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have w713276 : ∀ i, w (u i) ≠ 0 := fun i h => hu.ne i ((Valuation.zero_iff w).1 h)
  have hs := hu.eq
  rw [Fin.sum_univ_four] at hs
  have w254759 : w (u 0) = w (u 1) := by
    have e := Valuation.map_add_eq_of_lt_left w (x := -u 1) (y := u 0 + u 1)
      (by rwa [Valuation.map_neg])
    rwa [show -u 1 + (u 0 + u 1) = u 0 by ring, Valuation.map_neg] at e
  have w816150 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hs
  have h23 : w (u 2) = w (u 3) := by
    have e := Valuation.map_add_eq_of_lt_left w (x := -u 3) (y := u 2 + u 3)
      (by rwa [Valuation.map_neg, w816150, Valuation.map_neg])
    rwa [show -u 3 + (u 2 + u 3) = u 2 by ring, Valuation.map_neg] at e
  have w511248 : w (u 1 / u 0) = 1 := by rw [map_div₀, w254759, div_self (w713276 1)]
  have w054849 : w (u 2 / u 3) = 1 := by rw [map_div₀, h23, div_self (w713276 3)]
  have hnA : n746359 w u = max (w (u 1)) (w (u 3)) := by
    apply le_antisymm
    · unfold w439130.w469703.n746359
      refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [w254759, h23]
    · exact max_le (w046069 w u 1) (w046069 w u 3)
  have hep : ∀ i j, pp D w u i j ≤ f670928 D w u := fun i j => by
    unfold w439130.w559789.f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have w922698 : (f670928 D w u * o153732 D w u) ^ 7 ≤ w450672 D w δ u := by
    unfold w439130.w559789.w450672
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hz2 : ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / v081207 w u ^ 5) ^ 7 ≤
      w450672 D w δ u := by
    unfold w439130.w559789.w450672
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hX : v885041 w u (u 0 / u 3 * v407895 D (u 1 / u 3) * v407895 D (u 0 / u 1) / u 0) =
      w ((u 0 * v407895 D (u 0 / u 1)) ^ 7 *
        (u 1 ^ 2 * u 2 ^ 2 * v407895 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5))) ^ 7 := by
    unfold w439130.w559789.v885041
    rw [Fin.prod_univ_four]
    congr 2
    field_simp
  rw [hX]
  rcases le_or_gt (w (u 1)) (w (u 3)) with w535100 | hga
  · have hk : n746359 w u = w (u 3) := by rw [hnA, max_eq_right w535100]
    refine le_trans (pow_le_pow_left'      ?_ 7) w922698
    calc w ((u 0 * v407895 D (u 0 / u 1)) ^ 7 *
          (u 1 ^ 2 * u 2 ^ 2 * v407895 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)))
        = w (u 1 * u 3 * v407895 D (u 1 / u 3) ^ 7 / u 3 ^ 2 *
          (u 0 * u 1 * v407895 D (u 0 / u 1) ^ 7 / u 3 ^ 2) * (u 2 / u 3) ^ 2) := by
          congr 1
          field_simp
      _ = pp D w u 1 3 * pp D w u 0 1      := by
          rw [w816709 w _ ((u              2 / u 3) ^ 2) (by rw [map_pow, w054849, one_pow]),
            w442366 D w u 1                3 3 hk, w442366 D w u 0 1 3 hk, ← map_mul]
      _ ≤ f670928 D w u * o153732 D w u := mul_le_mul' (hep 1 3) (le_max_left _ _)
  · have hk : n746359 w u = w (u 1) := by rw [hnA, max_eq_left hga.le]
    have w890153 : v081207 w u = w (u 3 / u 1) := by
      unfold w439130.w469703.v081207
      rw [w254759, h23, max_self, max_self, min_eq_right hga.le, hk, map_div₀]
    have w759487 := w365303 D u            hu
    rcases le_or_gt (w (u 0 * v407895 D (u 0 / u 1))) (w (u 2 * v407895 D (u 2 / u 3))) with hle | hlt
    · refine le_trans (pow_le_pow_left'    ?_ 7) w922698
      have w740289 : w (u 3 / u 1) ≤ 1     := by
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.2  (w713276 1))).2 hga.le
      calc w ((u 0 * v407895 D (u 0 / u 1)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * v407895 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)))
          = w ((u 0 * v407895 D (u 0 / u 1)) ^ 7) *
            w (u 1 ^ 2 * u 2 ^ 2 * v407895 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)) := map_mul _ _ _
        _ ≤ w ((u 2 * v407895 D (u 2 / u 3)) ^ 7) *
            w (u 1 ^ 2 * u 2 ^ 2 * v407895 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)) := by
            refine mul_le_mul' ?_ le_rfl
            rw [map_pow, map_pow]
            exact pow_le_pow_left' hle     7
        _ = w ((u 2 * v407895 D (u 2 / u 3)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * v407895 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5))) :=
            (map_mul _ _ _).symm
        _ = w (u 1 * u 3 * v407895 D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
            (u 2 * u 3 * v407895 D (u 2 / u 3) ^ 7 / u 1 ^ 2) *
            ((u 1 / u 0) ^ 6 * (u 2 /      u 3) ^ 8) * (u 3 / u 1)) := by
            congr 1
            field_simp
        _ = w (u 1 * u 3 * v407895 D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
            (u 2 * u 3 * v407895 D (u 2 / u 3) ^ 7 / u 1 ^ 2)) * w (u 3 / u 1) := by
            rw [map_mul w (u 1 * u 3 *     v407895 D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
              (u 2 * u 3 * v407895 D (u 2 / u 3) ^ 7 / u 1 ^ 2) *
              ((u 1 / u 0) ^ 6 * (u 2      / u 3) ^ 8)) (u 3 / u 1)]
            rw [w816709 w _                ((u 1 / u 0) ^ 6 * (u 2 / u 3) ^ 8)
              (by rw [map_mul, map_pow,    map_pow, w511248, w054849, one_pow, one_pow, one_mul])]
        _ ≤ w (u 1 * u 3 * v407895 D (u 1 / u 3) ^ 7 / u 1 ^ 2 *
            (u 2 * u 3 * v407895 D (u 2 / u 3) ^ 7 / u 1 ^ 2)) := mul_le_of_le_one_right' w740289
        _ = pp D w u 1 3 * pp D w u 2      3 := by
            rw [w442366 D w                u 1 3 1 hk, w442366 D w u 2 3 1 hk, ← map_mul]
        _ ≤ f670928 D w u * o153732 D w u := mul_le_mul' (hep 1 3) (le_max_right _ _)
    · have w764786 : w ((u 0 + u 1) * v407895 D (u 1 / u 3)) = w (u 0 * v407895 D (u 0 / u 1)) := by
        rw [w759487, Valuation.map_neg, Valuation.map_add_eq_of_lt_left w hlt]
      refine le_trans (pow_le_pow_left'    ?_ 7) hz2
      calc w ((u 0 * v407895 D (u 0 / u 1)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * v407895 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5)))
          = w (((u 0 + u 1) * v407895 D (u 1 / u 3)) ^ 7 *
            (u 1 ^ 2 * u 2 ^ 2 * v407895 D (u 1 / u 3) ^ 7 / (u 0 ^ 6 * u 3 ^ 5))) := by
            rw [map_mul, map_mul, map_pow, map_pow, w764786]
        _ = w (((u 0 + u 1) / u 1) ^ 7     * (u 1 * u 3 * v407895 D (u 1 / u 3) ^ 7 / u 1 ^ 2) ^ 2 /
            (u 3 / u 1) ^ 5 * ((u 1 /      u 0) ^ 6 * (u 2 / u 3) ^ 2)) := by
            congr 1
            field_simp
        _ = (w (u 0 + u 1) / n746359 w u) ^ 7 * pp D w u 1 3 ^ 2 / v081207 w u ^ 5 := by
            rw [w816709 w _                ((u 1 / u 0) ^ 6 * (u 2 / u 3) ^ 2)
              (by rw [map_mul, map_pow,    map_pow, w511248, w054849, one_pow, one_pow, one_mul]),
              w442366 D w u                1 3 1 hk, w890153, hk]
            simp only [map_div₀, map_mul,  map_pow]
        _ ≤ (w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / v081207 w u ^ 5 := by
            simp only [div_eq_mul_inv]
            exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' (hep 1 3) 2)) le_rfl

theorem w909949 : Val fun D u w δ _ => w623087 D w u →
    v885041 w u (((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 / u 0) ≤
      w450672 D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  have hu0 := hu.ne 0
  have hu1 := hu.ne 1
  have hu3 := hu.ne 3
  have w254759 : w (u 0) = w (u 1) := by
    have e : u 0 = (u 0 + u 1) + -u 1 := by ring
    calc w (u 0) = w ((u 0 + u 1) + -u 1) := congrArg w e
      _ = w (-u 1) := Valuation.map_add_eq_of_lt_right _ (by rw [Valuation.map_neg]; exact hN.2.1)
      _ = w (u 1) := Valuation.map_neg _ _
  have hz : w541482 D w δ u ^ 14 ≤ w450672 D w δ u := by
    unfold w450672
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  refine le_trans ?_ hz
  simp only [w541482, hN, ↓reduceIte]
  have hE : (∏ i, u i) ^ 2 * (((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 /
      u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 * w793085 D δ u ^ 14 * (u 1 ^ 14 / u 0 ^ 8) := by
    unfold w793085
    field_simp
  have ha : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr hu0
  have w911673 : w (u 1) ^ 14 / w (u 0) ^ 8 = w (u 0) ^ 6 := by
    rw [← w254759, show (14 : ℕ) = 6 + 8 from rfl, pow_add, mul_div_assoc,
      div_self (pow_ne_zero _ ha), mul_one]
  unfold v885041
  rw [hE, map_mul, map_mul, map_div₀, map_pow, map_pow, map_pow, map_pow, w911673, map_mul, map_pow]
  have hle : w (u 0) ^ 6 ≤ n746359 w u ^ 6 := pow_le_pow_left' (w046069 w u 0) 6
  calc (w (∏ i, u i) ^ 2 * w (w793085 D δ u) ^ 14 * w (u 0) ^ 6) ^ 7
      ≤ (w (∏ i, u i) ^ 2 * w (w793085 D δ u) ^ 14 * n746359 w u ^ 6) ^ 7 :=
        pow_le_pow_left' (mul_le_mul_right hle _) 7
    _ = (w (∏ i, u i) * w (w793085 D δ u) ^ 7 * n746359 w u ^ 3) ^ 14 := by
        simp only [mul_pow, ← pow_mul]

theorem w663401 (a c e : Γ) (w284325 : e ≤ a) (w682459 : e ≤ c) :
    e ^ 7 * max a c ^ 6 * min a c ^ 5 ≤ a ^ 6 * c ^ 12 := by
  rcases le_total a c with h | h
  · rw [max_eq_right h, min_eq_left h]
    have h7 : e ^ 7 ≤ a * c ^ 6 := by
      rw [pow_succ']
      exact (mul_le_mul_left w284325 _).trans (mul_le_mul_right (pow_le_pow_left' w682459 6) _)
    calc e ^ 7 * c ^ 6 * a ^ 5 ≤ a * c ^ 6 * c ^ 6 * a ^ 5 :=
          mul_le_mul_left (mul_le_mul_left h7 _) _
      _ = a ^ 6 * c ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · rw [max_eq_left h, min_eq_right h]
    calc e ^ 7 * a ^ 6 * c ^ 5 ≤ c ^ 7 * a ^ 6 * c ^ 5 :=
          mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' w682459 7) _) _
      _ = a ^ 6 * c ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem w426710 (a c e l : Γ) (ha : a ≠ 0) (hc : c ≠ 0) (w284325 : e ≤ a)
    (w682459 : e ≤ c) :
    (a * a * c * c) ^ 2 * ((e / c * l) ^ 2 / a) ^ 7 / a ≤
      (e / max a c) ^ 7 * (a * c * l ^ 7 / max a c ^ 2) ^ 2 / (min a c / max a c) ^ 5 := by
  rcases eq_or_ne l 0 with hl | hl
  · simp [hl]
  rcases eq_or_ne e 0 with he | he
  · simp [he]
  have hN : max a c ≠ 0 := by rcases max_choice a c with h | h <;> rw [h] <;> assumption
  have hm : min a c ≠ 0 := by rcases min_choice a c with h | h <;> rw [h] <;> assumption
  have e1 : (a * a * c * c) ^ 2 * ((e / c * l) ^ 2 / a) ^ 7 / a =
      e ^ 14 * l ^ 14 / (a ^ 4 * c ^ 10) := by
    field_simp
  have e2 : (e / max a c) ^ 7 * (a * c * l ^ 7 / max a c ^ 2) ^ 2 / (min a c / max a c) ^ 5 =
      e ^ 7 * a ^ 2 * c ^ 2 * l ^ 14 / (max a c ^ 6 * min a c ^ 5) := by
    field_simp
  rw [e1, e2, div_le_div_iff₀ (zero_lt_iff.2 (by simp [ha, hc]))
    (zero_lt_iff.2 (by simp [hN, hm]))]
  calc e ^ 14 * l ^ 14 * (max a c ^ 6 * min a c ^ 5)
      = e ^ 7 * l ^ 14 * (e ^ 7 * max a c ^ 6 * min a c ^ 5) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ ≤ e ^ 7 * l ^ 14 * (a ^ 6 * c ^ 12) := mul_le_mul_right (w663401 a c e w284325 w682459) _
    _ = e ^ 7 * a ^ 2 * c ^ 2 * l ^ 14 * (a ^ 4 * c ^ 10) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem w612076 : Val fun D u w δ _ => w623087 D w u →
    v885041 w u (((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3)) ^ 2 / u 0) ≤ w450672 D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨-, w254759, w214862⟩ := hN
  have w344415 : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have w704676 : w (u 0) = w (u 1) := by
    have : u 0 = (u 0 + u 1) - u 1 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right w w254759]
  have w417024 : w (u 2) = w (u 3) := by
    have : u 2 = (u 2 + u 3) - u 3 := by ring
    rw [this, Valuation.map_sub_eq_of_lt_right w (by rw [w344415, Valuation.map_neg]; exact w214862)]
  have hnA : w439130.w469703.n746359 w u = max (w (u 1)) (w (u 3)) := by
    unfold w439130.w469703.n746359
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [w704676, w417024]
    · exact max_le (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
  have w890153 : w439130.w469703.v081207 w u = min (w (u 1)) (w (u 3)) / w439130.w469703.n746359 w u := by
    unfold w439130.w469703.v081207
    rw [w704676, w417024, max_self, max_self]
  have hep : w439130.w559789.pp D w u 1 3 ≤ w439130.w559789.f670928 D w u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D w u c.1 c.2)
      (Finset.mem_univ (1, 3))
  unfold w439130.w559789.pp at hep
  unfold v885041 w439130.w559789.w450672
  refine le_max_of_le_left (le_max_of_le_right (pow_le_pow_left' ?_ 7))
  have w358315 : w (u 1) * w (u 3) * w (v407895 D (u 1 / u 3)) ^ 7 / max (w (u 1)) (w (u 3)) ^ 2 ≤
      w439130.w559789.f670928 D w u := by
    rw [← hnA]
    simpa only [map_mul, map_pow] using hep
  rw [w890153, hnA]
  calc _ = (w (u 1) * w (u 1) * w (u 3) * w (u 3)) ^ 2 *
        ((w (u 0 + u 1) / w (u 3) * w (v407895 D (u 1 / u 3))) ^ 2 / w (u 1)) ^ 7 / w (u 1) := by
        simp only [Fin.prod_univ_four, map_mul, map_div₀, map_pow, w704676, w417024]
    _ ≤ _ := w426710 _ _ _ _ ((map_ne_zero w).2 (hu.ne 1))
        ((map_ne_zero w).2 (hu.ne 3))
        w254759.le w214862.le
    _ ≤ _ := by
        simp only [div_eq_mul_inv]
        have h2 := pow_le_pow_left' (by simpa only [div_eq_mul_inv] using w358315) 2
        exact mul_le_mul_left (mul_le_mul_right h2 _) _

theorem w536111 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (w754179 : w (u 1) = w (u 0)) (h23 : w (u 2) = w (u 3)) :
    n746359 w u = max (w (u 0)) (w (u 3)) := by
  apply le_antisymm
  · unfold n746359
    refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [w754179, h23]
  · unfold n746359
    exact max_le (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))

theorem w690208 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hs : u 0 + u 1 + u 2 + u 3 = 0) (h0 : u 0 ≠ 0)
    (h1 : u 1 ≠ 0) (h2 : u 2 ≠ 0) (h3 : u 3 ≠ 0) :
    -u 2 * v407895 D (u 2 / u 3) = (u 0 + u 1) * v407895 D (u 1 / u 3) + u 0 * v407895 D (u 0 / u 1) := by
  have e : u 2 / u 3 = -1 - u 1 / u 3 - u 0 / u 1 * (u 1 / u 3) := by
    field_simp
    linear_combination hs
  have hD : D (u 2 / u 3) =
      -D (u 1 / u 3) - (u 0 / u 1 * D (u 1 / u 3) + u 1 / u 3 * D (u 0 / u 1)) := by
    rw [e, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero, Derivation.leibniz,
      smul_eq_mul, smul_eq_mul]
    ring
  unfold v407895
  rw [hD]
  field_simp
  ring

theorem w148676 : Val fun D u w δ _ => w623087 D w u →
    v885041 w u (v407895 D (u 2 / u 3) ^ 2 / u 0) ≤ w450672 D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  obtain ⟨-, hb1, w924906⟩ := hN
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    simpa [Fin.sum_univ_four] using this
  have w713276 := hu.ne
  have w754179 : w (u 1) = w (u 0) := by
    have := Valuation.map_sub_eq_of_lt_right w hb1
    rw [add_sub_cancel_right] at this
    exact this.symm
  have h23 : w (u 2) = w (u 3) := by
    rw [show u 2 = -(u 0 + u 1) - u 3 by linear_combination hs]
    exact Valuation.map_sub_eq_of_lt_right w (by rwa [Valuation.map_neg])
  have w281603 : ∀ i, w (u i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (w713276 i)
  have hA := w536111 w u w754179 h23
  have w922698 : (f670928 D w u * o153732 D w u) ^ 7 ≤ w450672 D w δ u := by
    unfold w450672
    exact le_max_of_le_left (le_max_left _ _)
  have hep : ∀ i j, pp D w u i j ≤ f670928 D w u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  unfold v885041
  rw [Fin.prod_univ_four]
  rcases le_or_gt (w (u 3)) (w (u 0)) with hle | hlt
  · have hA' : n746359 w u = w (u 0) := by rw [hA, max_eq_left hle]
    have e : (u 0 * u 1 * u 2 * u 3) ^      2 * (v407895 D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
        (u 2 * u 3 * v407895 D (u 2 / u 3) ^ 7 / u 0 ^ 2) ^ 2 * (u 1 / u 0) ^ 2 := by
      field_simp [w713276 0]
    have hp : w (u 2 * u 3 * v407895 D (u 2 / u 3) ^ 7 / u 0 ^ 2) = pp D w u 2 3 := by
      unfold pp
      rw [hA', Valuation.map_div, Valuation.map_pow]
    have h1 : w (u 1 / u 0) = 1 := by rw    [Valuation.map_div, w754179, div_self (w281603 0)]
    rw [e, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hp, h1, one_pow, mul_one]
    refine le_trans (pow_le_pow_left' ?_    7) w922698
    rw [sq]
    exact mul_le_mul' (hep 2 3) (le_max_right _ _)
  · have hA' : n746359 w u = w (u 3) := by rw [hA, max_eq_right hlt.le]
    by_cases ho : v407895 D (u 2 / u 3) = 0
    · rw [ho]
      simp
    have w759487 := w690208 D u hs          (w713276 0) (w713276 1) (w713276 2) (w713276 3)
    have w700477 : w (u 2 * v407895 D (u 2 / u 3)) ≤
        max (w ((u 0 + u 1) * v407895 D (u 1 / u 3))) (w (u 0 * v407895 D (u 0 / u 1))) := by
      rw [← Valuation.map_neg, ← neg_mul,   w759487]
      exact Valuation.map_add w _ _
    have hpos : w (u 2 * v407895 D (u 2 / u 3)) ≠ 0 :=
      (Valuation.ne_zero_iff w).2 (mul_ne_zero (w713276 2) ho)
    have w842435 : 0 < w (u 2 * v407895 D (u 2 / u 3)) := lt_of_le_of_ne zero_le (Ne.symm hpos)
    have h32 : w (u 3 / u 2) = 1 := by      rw [Valuation.map_div, h23, div_self (w281603 3)]
    have w466624 : 0 < w (u 3) := lt_of_le_of_ne zero_le (Ne.symm (w281603 3))
    rcases le_max_iff.1 w700477 with hc | hc
    · have hL : v407895 D (u 1 / u 3) ≠ 0 := by
        rintro hL
        rw [hL, mul_zero, Valuation.map_zero] at hc
        exact hpos (le_antisymm hc zero_le)
      have w254759 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
      have e : (u 0 * u 1 * u 2 * u 3)      ^ 2 * (v407895 D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
          ((u 0 + u 1) / u 3) ^ 7 * (u      1 * u 3 * v407895 D (u 1 / u 3) ^ 7 / u 3 ^ 2) ^ 2 /
            (u 0 / u 3) ^ 5 *
          (u 2 * v407895 D (u 2 / u 3) / ((u 0 + u 1) * v407895 D (u 1 / u 3))) ^ 14 *
          ((u 0 + u 1) / u 3) ^ 6 * ((u     0 + u 1) / u 0) * (u 3 / u 2) ^ 12 := by
        field_simp [w713276 0, w713276 1, w713276 2, w713276 3]
      have w127315 : w (u 2 * v407895 D (u 2 / u 3) / ((u 0 + u 1) * v407895 D (u 1 / u 3))) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ (lt_of_lt_of_le  w842435 hc)).2 hc
      have w821038 : w ((u 0 + u 1) / u 3) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ w466624).2 w924906.le
      have w574703 : w ((u 0 + u 1) / u 0) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ (lt_of_le_of_ne  zero_le (Ne.symm (w281603 0)))).2
          ((Valuation.map_add w _ _).trans  (by rw [w754179, max_self]))
      have hY : w (((u 0 + u 1) / u 3)      ^ 7 * (u 1 * u 3 * v407895 D (u 1 / u 3) ^ 7 / u 3 ^ 2) ^ 2 /
            (u 0 / u 3) ^ 5) =
          (w (u 0 + u 1) / n746359 w u) ^ 7 * pp D w u 1 3 ^ 2 / (w (u 0) / w (u 3)) ^ 5 := by
        unfold pp
        rw [hA']
        simp only [Valuation.map_div, Valuation.map_mul, Valuation.map_pow]
      have w890153 : v081207 w u = w (u 0) / w (u 3) := by
        unfold v081207
        rw [w754179, h23, max_self, max_self, min_eq_left hlt.le, hA']
      have w038255 : ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / v081207 w u ^ 5) ^ 7 ≤
          w450672 D w δ u := by
        unfold w450672
        exact le_max_of_le_left (le_max_right _ _)
      refine le_trans (pow_le_pow_left'     ?_ 7) w038255
      rw [e, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
        Valuation.map_pow, Valuation.map_pow, Valuation.map_pow, h32, one_pow, mul_one, hY, w890153]
      refine le_trans (mul_le_one' (mul_le_one' (mul_le_one' le_rfl (pow_le_one' w127315 14))
        (pow_le_one' w821038 6)) w574703) ?_
      simp only [div_eq_mul_inv]
      exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' (hep 1 3) 2) _) _
    · have hO : v407895 D (u 0 / u 1) ≠ 0 := by
        rintro hO
        rw [hO, mul_zero, Valuation.map_zero] at hc
        exact hpos (le_antisymm hc zero_le)
      have e : (u 0 * u 1 * u 2 * u 3)      ^ 2 * (v407895 D (u 2 / u 3) ^ 2 / u 0) ^ 7 / u 0 =
          u 2 * u 3 * v407895 D (u 2 / u 3) ^ 7 / u 3 ^ 2 *
            (u 0 * u 1 * v407895 D (u 0 / u 1) ^ 7 / u 3 ^ 2) *
          (u 2 * v407895 D (u 2 / u 3) / (u 0 * v407895 D (u 0 / u 1))) ^ 7 *
          (u 1 / u 3) * (u 3 / u 2) ^ 6     := by
        field_simp [w713276 0, w713276 1, w713276 2, w713276 3]
      have w127315 : w (u 2 * v407895 D (u 2 / u 3) / (u 0 * v407895 D (u 0 / u 1))) ≤ 1 := by
        rw [Valuation.map_div]
        exact (div_le_one₀ (lt_of_lt_of_le  w842435 hc)).2 hc
      have w890304 : w (u 1 / u 3) ≤ 1 := by
        rw [Valuation.map_div, w754179]
        exact (div_le_one₀ w466624).2 hlt.le
      have w237631 : w (u 2 * u 3 * v407895 D (u 2 / u 3) ^ 7 / u 3 ^ 2) = pp D w u 2 3 := by
        unfold pp
        rw [hA', Valuation.map_div, Valuation.map_pow]
      have w298922 : w (u 0 * u 1 * v407895 D (u 0 / u 1) ^ 7 / u 3 ^ 2) = pp D w u 0 1 := by
        unfold pp
        rw [hA', Valuation.map_div, Valuation.map_pow]
      refine le_trans (pow_le_pow_left'     ?_ 7) w922698
      rw [e, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
        Valuation.map_pow, Valuation.map_pow, h32, one_pow, mul_one, w237631, w298922]
      refine le_trans (mul_le_one' (mul_le_one' le_rfl (pow_le_one' w127315 7)) w890304) ?_
      exact mul_le_mul' (hep 2 3) (le_max_left _ _)

end w196488

theorem w203740 : w851393 → Val fun D u w δ q => w623087 D w u →
    w (w057948 D δ q u - w057948 D δ q (u ∘ Equiv.swap 2 3)) ≤ w 2 * max
      (w (u 0 / u 3 * v407895 D (u 1 / u 3) * v407895 D (u 0 / u 1)))
      (max (w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
        (max (w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) ^ 2) := by
  intro hA K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  rw [w196488.w829491 K F D u hu δ q]
  have hE := w196488.w445404 hA K F D u hu w δ q h2 hap hfr hN
  have hF := w196488.w353549 hA K F D u hu w δ q h2 hap hfr hN
  have hG := w196488.w165640 K F D u hu w δ q h2 hap hfr hN
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_)) hG)
  · rw [Valuation.map_neg]
    exact hE.trans (mul_le_mul_right (le_max_right _ _) _)
  · exact hF.trans (mul_le_mul_right (le_max_right _ _) _)


theorem w196488 : w851393 → v652425 → Val fun D u w δ q => w623087 D w u →
    v885041 w u (w057948 D δ q u / u 0 - w057948 D δ q (u ∘ Equiv.swap 2 3) / u 0) ≤ w 2 ^ 49 * w450672 D w δ u := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hN
  have hΔ := w203740 hA K F D u hu w δ q h2 hap hfr hN
  rw [← sub_div]
  have key : ∀ m : F, w (w057948 D δ q u - w057948 D δ q (u ∘ Equiv.swap 2 3)) ≤ w 2 * w m →
      v885041 w u (m / u 0) ≤ w450672 D w δ u →
      v885041 w u ((w057948 D δ q u - w057948 D δ q (u ∘ Equiv.swap 2 3)) / u 0) ≤ w 2 ^ 49 * w450672 D w δ u :=
    fun m h1 h3 => (w686202 w u _ m h1).trans (mul_le_mul_right h3 _)
  rcases le_total (max (w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
      (max (w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) ^ 2)
      (w (u 0 / u 3 * v407895 D (u 1 / u 3) * v407895 D (u 0 / u 1))) with hx | hx
  · rw [max_eq_left hx] at hΔ
    exact key _ hΔ (w196488.w740694 K F D u hu w δ q h2 hap hfr hN)
  · rw [max_eq_right hx] at hΔ
    rcases max_choice (w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
        (max (w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) with hj | hj
    · rw [hj, ← map_pow] at hΔ
      exact key _ hΔ (w196488.w909949 K F D u hu w δ q h2 hap hfr hN)
    · rw [hj] at hΔ
      rcases max_choice (w ((u 0 + u 1) / u 3 * v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))
        with hc | hc
      · rw [hc, ← map_pow] at hΔ
        exact key _ hΔ (w196488.w612076 K F D u hu w δ q h2 hap hfr hN)
      · rw [hc, ← map_pow] at hΔ
        exact key _ hΔ (w196488.w148676 K F D u hu w δ q h2 hap hfr hN)

theorem w487553 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : v090508 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
  exact (map_eq_zero w).1 (le_antisymm h zero_le)

theorem w880423 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : v090508 2 w δ) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at h
    rwa [sub_self, zero_sub, Valuation.map_neg] at h
  refine ⟨h1, ?_⟩
  have h := hap.add 1 (-1)
  rw [add_neg_cancel, Valuation.map_neg, map_one, max_self, mul_one] at h
  rw [show δ (-1) = -(δ 0 - δ 1 - δ (-1)) - δ 1 by rw [w487553 hap]; ring]
  exact Valuation.map_sub_le w (by rwa [Valuation.map_neg]) h1

theorem w438037 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (algebraMap K F).injective.ne (show (2 : K) ≠ 0 from two_ne_zero)
  rwa [map_ofNat, map_zero] at h

theorem w253114 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : v407895 D (-g) = v407895 D g := by
  unfold w439130.w559789.v407895
  rw [map_neg, neg_div_neg_eq]

theorem w151000 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) : v407895 D 1 = 0 := by
  unfold w439130.w559789.v407895
  rw [Derivation.map_one_eq_zero, zero_div]

theorem w876327 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : v407895 D (1 / g) = -v407895 D g := by
  have h := D.leibniz g (1 / g)
  rw [mul_one_div_cancel hg, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  unfold w439130.w559789.v407895
  rw [div_div_eq_mul_div, div_one]
  linear_combination (-1 : F) * h

theorem w099157 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : w403562 D δ h g = -w403562 D δ g h := by
  unfold w439130.w559789.w403562 w439130.w469703.symbol
  ring

theorem w316853 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : w403562 D δ g g = 0 := by
  unfold w439130.w559789.w403562 w439130.w469703.symbol
  simp

theorem w674234 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : v489398 D δ q g h = v489398 D δ q h g := by
  unfold w439130.w559789.v489398
  rw [w099157 D δ g h]
  ring

theorem w067561 {x y c d : Γ} (hc : c ≠ 0) (hd : d ≠ 0) (hx : x ≤ d * c) :
    x * y / c / d ≤ y := by
  rw [div_le_iff₀ (zero_lt_iff.2 hd), div_le_iff₀ (zero_lt_iff.2 hc)]
  calc x * y ≤ d * c * y := mul_le_mul_left hx y
    _ = y * d * c := by rw [mul_comm, ← mul_assoc]

theorem w874506 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (w279899 : (2 : F) ≠ 0) (c h : F)
    (hc : D c = 0) (hwc : w c = 1) (hδ : w (δ c) ≤ w 2) :
    w (w403562 D δ c h) ≤ w (v407895 D h) := by
  have e : w403562 D δ c h = δ c * v407895 D h / c / 2 := by
    unfold w439130.w559789.w403562 w439130.w469703.symbol w439130.w559789.v407895
    simp only [hc, mul_zero, sub_zero]
    ring
  rw [e, map_div₀, map_div₀, map_mul, hwc]
  exact w067561 one_ne_zero ((Valuation.ne_zero_iff w).2 w279899) (by rwa [mul_one])

theorem w169842 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (w279899 : (2 : F) ≠ 0) (g g' h : F) (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (w403562 D δ (g * g') h - w403562 D δ g h - w403562 D δ g' h) ≤ w (v407895 D h) := by
  have e : w403562 D δ (g * g') h - w403562 D δ g h - w403562 D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) * v407895 D h / (g * g') / 2 := by
    unfold w439130.w559789.w403562 w439130.w469703.symbol w439130.w559789.v407895
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e, map_div₀, map_div₀, map_mul]
  exact w067561 ((Valuation.ne_zero_iff w).2 (mul_ne_zero hg hg'))
    ((Valuation.ne_zero_iff w).2 w279899) (by rw [map_mul]; exact hap.mul g g')

theorem w325558 {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} {T : Γ}
    (h : w (x - y - z) ≤ T) (hy : w y ≤ T) (hz : w z ≤ T) : w x ≤ T := by
  rw [show x = x - y - z + y + z by ring]
  exact Valuation.map_add_le w (Valuation.map_add_le w h hy) hz

theorem w766177 {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} {T : Γ}
    (h : w (x - y - z) ≤ T) (hx : w x ≤ T) (hy : w y ≤ T) : w z ≤ T := by
  rw [show z = x - y - (x - y - z) by ring]
  exact Valuation.map_sub_le w (Valuation.map_sub_le w hx hy) h

theorem w928082 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : w702175 w δ q) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) : w (v489398 D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hj : w (w403562 D δ g h) ≤ size D w δ g h := le_max_left _ _
  have hg' : w (v407895 D g) ≤ size D w δ g h := le_trans (le_max_left _ _) (le_max_right _ _)
  have hh' : w (v407895 D h) ≤ size D w δ g h := le_trans (le_max_right _ _) (le_max_right _ _)
  have hq : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    rw [map_div₀, map_pow,
      div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 ((Valuation.ne_zero_iff w).2 hx))), one_mul]
    exact hfr.bound x
  unfold w439130.w559789.v489398
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [map_pow]
    exact pow_le_pow_left' hj 2
  · rw [map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_left' (hq g hg)) (pow_le_pow_left' hh' 2)
  · rw [map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_left' (hq h hh)) (pow_le_pow_left' hg' 2)
  · rw [map_mul, sq]
    exact mul_le_mul' hg' hh'

theorem w424959 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) {g h : F} {T : Γ}
    (hj : w (w403562 D δ g h) ≤ T) (hg : w (v407895 D g) ≤ T) (hh : w (v407895 D h) ≤ T) :
    size D w δ g h ≤ T :=
  max_le hj (max_le hg hh)

theorem w389429 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : v090508 2 w δ) (hfr : w702175 w δ q) (hL : v602443)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    w (v489398 D δ q (-a / b) (-1 / b) - v489398 D δ q (-a) (-b)) ≤
      w 2 * max (w (w403562 D δ a b)) (max (w (v407895 D a)) (w (v407895 D b))) ^ 2 := by
  have hL' := hL K F D u hu w δ q h2 hap hfr
  have w279899 : (2 : F) ≠ 0 := w438037 (K := K)
  have w022437 : w (w403562 D δ a b) ≤ max (w (w403562 D δ a b)) (max (w (v407895 D a)) (w (v407895 D b))) :=
    le_max_left _ _
  have w553500 : w (v407895 D a) ≤ max (w (w403562 D δ a b)) (max (w (v407895 D a)) (w (v407895 D b))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have w789912 : w (v407895 D b) ≤ max (w (w403562 D δ a b)) (max (w (v407895 D a)) (w (v407895 D b))) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  generalize max (w (w403562 D δ a b)) (max (w (v407895 D a)) (w (v407895 D b))) = T at w022437 w553500 w789912 ⊢
  have h1 : (1 : F) ≠ 0 := one_ne_zero
  have hm : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hA : -a ≠ 0 := neg_ne_zero.2 ha
  have hB : -b ≠ 0 := neg_ne_zero.2 hb
  have w512847 : -1 / b ≠ 0 := div_ne_zero hm hb
  have w249481 : -(-1 / b) ≠ 0 := neg_ne_zero.2 w512847
  have hz : ∀ x : F, v407895 D x = 0 → w (v407895 D x) ≤ T := fun x hx => by
    rw [hx, map_zero]
    exact zero_le
  have w657810 : w (v407895 D (-a)) ≤ T := by rw [w253114]; exact w553500
  have w453553 : w (v407895 D (-b)) ≤ T := by rw [w253114]; exact w789912
  have w065667 : w (v407895 D (-1 / b)) ≤ T := by
    rw [neg_div, w253114, w876327 D b hb, Valuation.map_neg]
    exact w789912
  have w731245 : w (v407895 D (-(-1 / b))) ≤ T := by rw [w253114]; exact w065667
  have w802905 : v407895 D 1 = 0 := w151000 D
  have w484229 : v407895 D (-1) = 0 := by rw [w253114]; exact w802905
  obtain ⟨d1, w918407⟩ := w880423 hap
  have w424399 : ∀ x, w (w403562 D δ 1 x) ≤ w (v407895 D x) := fun x =>
    w874506 D w δ w279899 1 x (Derivation.map_one_eq_zero D) (map_one w) d1
  have w954194 : ∀ x, w (w403562 D δ (-1) x) ≤ w (v407895 D x) := fun x =>
    w874506 D w δ w279899 (-1) x (by rw [map_neg, Derivation.map_one_eq_zero, neg_zero])
      (by rw [Valuation.map_neg, map_one]) w918407
  have w715303 : w (w403562 D δ (-b) a) ≤ T := by
    have e := w169842 D w δ hap w279899 (-1) b a hm hb ha
    rw [neg_one_mul] at e
    refine w325558 w (le_trans e w553500) (le_trans (w954194 a) w553500) ?_
    rw [w099157, Valuation.map_neg]
    exact w022437
  have w834408 : w (w403562 D δ (-a) (-b)) ≤ T := by
    have e := w169842 D w δ hap w279899 (-1) a (-b) hm ha hB
    rw [neg_one_mul] at e
    refine w325558 w (le_trans e w453553) (le_trans (w954194 (-b)) w453553) ?_
    rw [w099157, Valuation.map_neg]
    exact w715303
  have w787216 : w (w403562 D δ (-b) (-a)) ≤ T := by
    rw [w099157, Valuation.map_neg]
    exact w834408
  have w836171 : w (w403562 D δ (-1 / b) (-a)) ≤ T := by
    have e := w169842 D w δ hap w279899 (-b) (-1 / b) (-a) hB w512847 hA
    rw [show -b * (-1 / b) = 1 by field_simp] at e
    exact w766177 w (le_trans e w657810) (le_trans (w424399 (-a)) w657810) w787216
  have w447216 : w (w403562 D δ (-a) (-1 / b)) ≤ T := by
    rw [w099157, Valuation.map_neg]
    exact w836171
  have w145522 : w (w403562 D δ (-1 / b) (-1 / b)) ≤ T := by
    rw [w316853, map_zero]
    exact zero_le
  have w430259 : w (w403562 D δ (-(-1 / b)) (-1 / b)) ≤ T := by
    have e := w169842 D w δ hap w279899 (-1) (-1 / b) (-1 / b) hm w512847 w512847
    rw [neg_one_mul] at e
    exact w325558 w (le_trans e w065667) (le_trans (w954194 _) w065667) w145522
  have s1 := w424959 D w δ w447216 w657810 w065667
  have s2 := w424959 D w δ w430259 w731245 w065667
  have w624511 := w424959 D w δ (le_trans (w954194 _) w065667) (hz _ w484229) w065667
  have w886459 := w424959 D w δ w145522 w065667 w065667
  have w407511 := w424959 D w δ w787216 w453553 w657810
  have w215507 := w424959 D w δ w836171 w065667 w657810
  have w550863 := w424959 D w δ (le_trans (w424399 _) w657810) (hz _ w802905) w657810
  have w228407 := w424959 D w δ w834408 w657810 w453553
  have hR : ∀ {x y : Γ}, x ≤ T → y ≤ T → w 2 * max x y ^ 2 ≤ w 2 * T ^ 2 := fun hx hy =>
    mul_le_mul_right (pow_le_pow_left' (max_le hx hy) 2) _
  have hO : w 2 * w (v407895 D (-1 / b)) ^ 2 ≤ w 2 * T ^ 2 :=
    mul_le_mul_right (pow_le_pow_left' w065667 2) _
  have e1 := (hL' (-a) (-1 / b) (-(-1 / b)) hA w512847 w249481).1
  rw [show -a * -(-1 / b) = -a / b by ring] at e1
  have e2 := (hL' (-1) (-1 / b) (-1 / b) hm w512847 w512847).1
  rw [show (-1 : F) * (-1 / b) = -(-1 / b) by ring] at e2
  have w178095 := (hL' 1 (-1 / b) 1 h1 w512847 h1).2
  have w574061 := (hL' (-b) (-a) (-1 / b) hB hA w512847).1
  rw [show -b * (-1 / b) = 1 by field_simp] at w574061
  have w727708 := (hL' 1 (-a) 1 h1 hA h1).1
  rw [mul_one] at w727708
  have key : v489398 D δ q (-a / b) (-1 / b) - v489398 D δ q (-a) (-b) =
      (v489398 D δ q (-a / b) (-1 / b) - v489398 D δ q (-a) (-1 / b) -
        v489398 D δ q (-(-1 / b)) (-1 / b)) +
      (v489398 D δ q (-(-1 / b)) (-1 / b) - v489398 D δ q (-1) (-1 / b) -
        v489398 D δ q (-1 / b) (-1 / b)) +
      (v489398 D δ q (-1) (-1 / b) - v407895 D (-1 / b) ^ 2) +
      (v489398 D δ q (-1 / b) (-1 / b) - v407895 D (-1 / b) ^ 2) + 2 * v407895 D (-1 / b) ^ 2 -
      (v489398 D δ q 1 (-a) - v489398 D δ q (-b) (-a) - v489398 D δ q (-1 / b) (-a)) -
      (v489398 D δ q 1 (-a) - v489398 D δ q 1 (-a) - v489398 D δ q 1 (-a)) -
      2 * v489398 D δ q (-a) (-b) := by
    rw [w674234 D δ q (-b) (-a), w674234 D δ q (-1 / b) (-a)]
    ring
  rw [key]
  refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_sub_le w
    (Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w
    (Valuation.map_add_le w ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact le_trans e1 (hR s1 s2)
  · exact le_trans e2 (hR w624511 w886459)
  · exact le_trans w178095.1 hO
  · exact le_trans w178095.2.1 hO
  · rw [map_mul, map_pow]
    exact hO
  · exact le_trans w574061 (hR w407511 w215507)
  · exact le_trans w727708 (hR w550863 w550863)
  · rw [map_mul]
    exact mul_le_mul_right (le_trans (w928082 D w δ q hfr _ _ hA hB)
      (pow_le_pow_left' w228407 2)) _

theorem w233129 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ = 1 ∨ σ = swap 1 2 ∨
    σ = swap 2 3 ∨ σ = swap 1 3 ∨ σ = swap 1 2 * swap 2 3 ∨ σ = swap 2 3 * swap 1 2 := by
  decide

theorem w397479 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : v090508 2 w δ) (hfr : w702175 w δ q) (hL : v602443)
    (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) :
    w (v674267 D δ q u - v674267 D δ q (u ∘ σ)) ≤ w 2 * max (w (w403562 D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) ^ 2 := by
  have n1 := hu.ne 1
  have w570428 := hu.ne 2
  have w074350 := hu.ne 3
  have ha : u 1 / u 3 ≠ 0 := div_ne_zero n1 w074350
  have hb : u 2 / u 3 ≠ 0 := div_ne_zero w570428 w074350
  have w979360 := w389429 D u hu w δ q h2 hap hfr hL _ _ ha hb
  have G2 := w389429 D u hu w δ q h2 hap hfr hL _ _ hb ha
  rw [w099157, Valuation.map_neg, max_comm (w (v407895 D (u 2 / u 3))),
    w674234 D δ q (-(u 2 / u 3))] at G2
  have h0 : v674267 D δ q u = v489398 D δ q (-(u 1 / u 3)) (-(u 2 / u 3)) := by
    show v489398 D δ q (-u 1 / u 3) (-u 2 / u 3) = _
    rw [neg_div, neg_div]
  have hc : v674267 D δ q (u ∘ σ) = v489398 D δ q (-u (σ 1) / u (σ 3)) (-u (σ 2) / u (σ 3)) := rfl
  have A1 : v489398 D δ q (-u 1 / u 2) (-u 3 / u 2) =
      v489398 D δ q (-(u 1 / u 3) / (u 2 / u 3)) (-1 / (u 2 / u 3)) := by
    congr 1 <;> field_simp
  have A2 : v489398 D δ q (-u 2 / u 1) (-u 3 / u 1) =
      v489398 D δ q (-(u 2 / u 3) / (u 1 / u 3)) (-1 / (u 1 / u 3)) := by
    congr 1 <;> field_simp
  rw [hc, h0]
  rcases w233129 σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show (1 : Equiv.Perm (Fin 4)) 1 = 1 from rfl, show (1 : Equiv.Perm (Fin 4)) 2 = 2 from rfl,
      show (1 : Equiv.Perm (Fin 4)) 3 = 3 from rfl, ← neg_div, ← neg_div, sub_self, map_zero]
    exact zero_le
  · rw [show (swap 1 2 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
      show (swap 1 2 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
      show (swap 1 2 : Equiv.Perm (Fin 4)) 3 = 3 by decide, w674234 D δ q (-u 2 / u 3),
      ← neg_div, ← neg_div, sub_self, map_zero]
    exact zero_le
  · rw [show (swap 2 3 : Equiv.Perm (Fin 4)) 1 = 1 by decide,
      show (swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
      show (swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 by decide, A1, ← neg_sub, Valuation.map_neg]
    exact w979360
  · rw [show (swap 1 3 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
      show (swap 1 3 : Equiv.Perm (Fin 4)) 2 = 2 by decide,
      show (swap 1 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide, w674234 D δ q (-u 3 / u 1),
      A2, ← neg_sub, Valuation.map_neg]
    exact G2
  · rw [show (swap 1 2 * swap 2 3 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
      show (swap 1 2 * swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
      show (swap 1 2 * swap 2 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide,
      A2, ← neg_sub, Valuation.map_neg]
    exact G2
  · rw [show (swap 2 3 * swap 1 2 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
      show (swap 2 3 * swap 1 2 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
      show (swap 2 3 * swap 1 2 : Equiv.Perm (Fin 4)) 3 = 2 by decide,
      w674234 D δ q (-u 3 / u 2), A1, ← neg_sub, Valuation.map_neg]
    exact w979360

theorem w044838 : ∀ τ : Equiv.Perm (Fin 4), τ 0 = 0 → ∃ j : Fin 3,
    τ 1 = swap 1 j.succ 1 ∧ ((τ 2 = swap 1 j.succ 2 ∧ τ 3 = swap 1 j.succ 3) ∨
      (τ 2 = swap 1 j.succ 3 ∧ τ 3 = swap 1 j.succ 2)) := by
  decide

theorem w521198 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold w439130.w559789.pp
  rw [show u j / u i = 1 / (u i / u j) by rw [one_div_div],
    w876327 D _ (div_ne_zero (hu i) (hu j)), Odd.neg_pow (show Odd 7 from ⟨3, rfl⟩),
    mul_neg,
    Valuation.map_neg, mul_comm (u j) (u i)]

theorem w551008 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (τ : Equiv.Perm (Fin 4)) (hτ : τ 0 = 0) : ∃ j, o153732 D w (u ∘ τ) = o153732 D w (w694462 j u) := by
  obtain ⟨j, h1, h23⟩ := w044838 τ hτ
  refine ⟨j, ?_⟩
  have h0 : (swap 1 j.succ : Equiv.Perm (Fin 4)) 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j).symm
  show o153732 D w (u ∘ τ) = o153732 D w (u ∘ (swap 1 j.succ : Equiv.Perm (Fin 4)))
  unfold w439130.w559789.o153732
  rw [w210832, w210832, w210832, w210832, hτ, h0, h1]
  rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · rw [h2, h3]
  · rw [h2, h3, w521198 D w u hu (swap 1 j.succ 3)]

theorem w127919 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (hz : ¬ w381277 D w u) (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) : ¬ w623087 D w (u ∘ σ) := by
  intro hN
  obtain ⟨i, hi⟩ := w852126 D w (u ∘ σ) hN
  apply hz
  have hτ : (σ * swap 1 i.succ) 0 = 0 := by
    rw [Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hσ]
  obtain ⟨j, hj⟩ := w551008 D w u hu _ hτ
  refine ⟨j, ?_⟩
  rw [← hj, ← w847387 D w u σ]
  exact hi

theorem w028305 {x y z v t M N : Γ} (hp : x * y * t ^ 7 ≤ M * N ^ 2) (hz : z ≤ N)
    (w573381 : v ≤ N) : t ^ 7 * (x * y * (z * v)) ≤ M * N ^ 4 := by
  calc t ^ 7 * (x * y * (z * v)) = x * y * t ^ 7 * (z * v) := by ac_rfl
    _ ≤ M * N ^ 2 * (N * N) := mul_le_mul' hp (mul_le_mul' hz w573381)
    _ = M * N ^ 4 := by rw [mul_assoc, ← sq, ← pow_add]

theorem w411073 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hN : n746359 w u ≠ 0) :
    max (w (w403562 D δ (u 1 / u 3) (u 2 / u 3))) (max (w (v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3))))
      ^ 7 * w (∏ i, u i) ≤ max (f670928 D w u)
        (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) * n746359 w u ^ 4 := by
  have w595136 : 0 < n746359 w u := zero_lt_iff.2 hN
  generalize hM : max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) = M
  have hjk : w648164 D w δ u ≤ M := by
    rw [← hM]
    refine le_trans ?_ (le_max_right _ _)
    simpa using Finset.le_sup (f := fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ 0)
  have hpp : ∀ i j, pp D w u i j ≤ M := fun i j => by
    rw [← hM]
    exact le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))) (le_max_left _ _)
  have hP : w (∏ i, u i) = w (u 0) * w (u 1) * w (u 2) * w (u 3) := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul]
  have w766485 : w (w403562 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 * w (∏ i, u i) ≤ M * n746359 w u ^ 4 := by
    unfold w439130.w559789.w648164 at hjk
    rw [div_le_iff₀ (pow_pos w595136 4), map_mul, map_pow, mul_comm] at hjk
    exact hjk
  have w680246 : w (v407895 D (u 1 / u 3)) ^ 7 * w (∏ i, u i) ≤ M * n746359 w u ^ 4 := by
    have h := hpp 1 3
    unfold w439130.w559789.pp at h
    rw [div_le_iff₀ (pow_pos w595136 2), map_mul, map_mul, map_pow] at h
    rw [hP, show w (u 0) * w (u 1) * w (u 2) * w (u 3) =
      w (u 1) * w (u 3) * (w (u 0) * w (u 2)) by ac_rfl]
    exact w028305 h (w046069 w u 0) (w046069 w u 2)
  have w551399 : w (v407895 D (u 2 / u 3)) ^ 7 * w (∏ i, u i) ≤ M * n746359 w u ^ 4 := by
    have h := hpp 2 3
    unfold w439130.w559789.pp at h
    rw [div_le_iff₀ (pow_pos w595136 2), map_mul, map_mul, map_pow] at h
    rw [hP, show w (u 0) * w (u 1) * w (u 2) * w (u 3) =
      w (u 2) * w (u 3) * (w (u 0) * w (u 1)) by ac_rfl]
    exact w028305 h (w046069 w u 0) (w046069 w u 1)
  rcases max_choice (w (w403562 D δ (u 1 / u 3) (u 2 / u 3)))
    (max (w (v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))) with h | h <;> rw [h]
  · exact w766485
  · rcases max_choice (w (v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3))) with h' | h' <;> rw [h']
    · exact w680246
    · exact w551399

theorem w127842 {P N d T M t : Γ} (hN : N ≠ 0) (hd : d ≤ t * T ^ 2)
    (hk : T ^ 7 * P ≤ M * N ^ 4) : (P ^ 2 * (d / N) ^ 7 / N) ^ 7 ≤ t ^ 49 * M ^ 14 := by
  have w595136 : 0 < N := zero_lt_iff.2 hN
  calc (P ^ 2 * (d / N) ^ 7 / N) ^ 7 ≤ (t ^ 7 * M ^ 2) ^ 7 := pow_le_pow_left' ?_ 7
    _ = t ^ 49 * M ^ 14 := by rw [mul_pow, ← pow_mul, ← pow_mul]
  rw [div_le_iff₀ w595136, div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos w595136 7)]
  calc P ^ 2 * d ^ 7 ≤ P ^ 2 * (t * T ^ 2) ^ 7 := mul_le_mul_right (pow_le_pow_left' hd 7) _
    _ = t ^ 7 * (T ^ 7 * P) ^ 2 := by
      have e : (T ^ 2) ^ 7 = (T ^ 7) ^ 2 := by rw [← pow_mul, ← pow_mul]
      rw [mul_pow, e, mul_pow, mul_left_comm, mul_comm (P ^ 2)]
    _ ≤ t ^ 7 * (M * N ^ 4) ^ 2 := mul_le_mul_right (pow_le_pow_left' hk 2) _
    _ = t ^ 7 * M ^ 2 * N * N ^ 7 := by
      have e : (N ^ 4) ^ 2 = N * N ^ 7 := by rw [← pow_mul, ← pow_succ']
      rw [mul_pow, e, ← mul_assoc, ← mul_assoc]

theorem w397919 : w851393 → v652425 → Val fun D u w δ q => ¬ w381277 D w u → w (u 0) = n746359 w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → w293445 D w δ q u E → w293445 D w δ q (u ∘ σ) E' →
      v885041 w u (E - E') ≤ w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE w745764
  have w076856 : E = v674267 D δ q u / u 0 := by
    rcases hE with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨hlt, -⟩⟩
    · exact absurd (w852126 D w u hN) hz
    · exact h
    · exact absurd h0 (ne_of_lt hlt)
  have e0 : (u ∘ σ) 0 = u 0 := by simp [hσ]
  have w796217 : E' = v674267 D δ q (u ∘ σ) / u 0 := by
    rcases w745764 with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨hlt, -⟩⟩
    · exact absurd hN (w127919 D w u hu.ne hz σ hσ)
    · rw [h, e0]
    · rw [e0, w641135, h0] at hlt
      exact absurd hlt (lt_irrefl _)
  subst w076856 w796217
  rw [← sub_div]
  have hN : n746359 w u ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff w).2 (hu.ne 0)
  have hd := w397479 D u hu w δ q h2 hap hfr hA.2.1 σ hσ
  have hk := w411073 D w δ u hN
  unfold w439130.w559789.v885041
  rw [map_div₀, map_mul, map_pow, map_pow, map_div₀, h0]
  exact w127842 hN hd hk

theorem w073625 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → ∃ i : Fin 3,
    σ 1 = Equiv.swap (1 : Fin 4) i.succ 1 ∧
    ((σ 2 = Equiv.swap (1 : Fin 4) i.succ 2 ∧ σ 3 = Equiv.swap (1 : Fin 4) i.succ 3) ∨
      (σ 2 = Equiv.swap (1 : Fin 4) i.succ 3 ∧ σ 3 = Equiv.swap (1 : Fin 4) i.succ 2)) := by
  decide

theorem w160720 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ 2 ≠ 1 → σ 3 ≠ 1 →
    σ = 1 ∨ σ = Equiv.swap 2 3 := by
  decide

theorem w864735 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : v407895 D g⁻¹ = - v407895 D g := by
  unfold w439130.w559789.v407895
  by_cases hg : g = 0
  · simp [hg]
  · rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem w858955 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    w439130.w559789.pp D w u i j = w439130.w559789.pp D w u j i := by
  unfold w439130.w559789.pp
  have h : u j / u i = (u i / u j)⁻¹ := (inv_div _ _).symm
  rw [h, w864735, mul_comm (u j) (u i)]
  congr 1
  rw [show (-v407895 D (u i / u j)) ^ 7 = -(v407895 D (u i / u j) ^ 7) by ring, mul_neg, Valuation.map_neg]

theorem w074135 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    w439130.w559789.o153732 D w (u ∘ σ) =
      max (w439130.w559789.pp D w u (σ 0) (σ 1)) (w439130.w559789.pp D w u (σ 2) (σ 3)) := by
  unfold w439130.w559789.o153732
  rw [w210832, w210832]

theorem w365213 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hz : ¬ w381277 D w u)
    (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) : ¬ w623087 D w (u ∘ σ) := by
  intro hN
  obtain ⟨i, h1, h23⟩ := w073625 σ hσ
  apply hz
  refine ⟨i, ?_⟩
  have hl := hN.1
  rw [w847387, w074135] at hl
  have e : w439130.w559789.o153732 D w (w694462 i u) = w439130.w559789.o153732 D w (u ∘ σ) := by
    unfold w694462
    rw [w074135, w074135]
    have s0 : Equiv.swap (1 : Fin 4) i.succ 0 = 0 :=
      Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm
    rw [s0, hσ, h1]
    rcases h23 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2, h3]
    · rw [h2, h3, w858955 D w u (Equiv.swap (1 : Fin 4) i.succ 3)]
  rw [e, w074135]
  exact hl

theorem w883741 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hz : ¬ w381277 D w u) (h0 : w (u 0) < n746359 w u) (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0)
    (E : F) (hE : w293445 D w δ q (u ∘ σ) E) :
    w (u (σ 2)) = n746359 w u ∧ w (u (σ 3)) = n746359 w u ∧
      E = (u ∘ σ) 0 * v674267 D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
        v407895 D ((u ∘ σ) 1 / (u ∘ σ) 3) * w868153 D (u ∘ σ) / (u ∘ σ) 2 := by
  rcases hE with ⟨hN, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, h2, h3, rfl⟩⟩
  · exact absurd hN (w365213 D w u hz σ hσ)
  · rw [w641135] at h
    simp only [Function.comp_apply, hσ] at h
    exact absurd h (ne_of_lt h0)
  · rw [w641135] at h2 h3
    exact ⟨h2, h3, rfl⟩

theorem w439417 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
    (hz : ¬ w381277 D w u) (h0 : w (u 0) < n746359 w u) (E : F) (hE : w293445 D w δ q u E) :
    w (u 2) = n746359 w u ∧ w (u 3) = n746359 w u ∧
      E = u 0 * v674267 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + v407895 D (u 1 / u 3) * w868153 D u / u 2 :=
  w883741 D w δ q u hz h0 1 rfl E hE

theorem w060555
    (ha : w851393 → v652425 → Val fun D u w δ q => ¬ w381277 D w u → w (u 0) < n746359 w u →
      w (u 2) = n746359 w u → w (u 3) = n746359 w u →
      v885041 w u ((u 0 * v674267 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + v407895 D (u 1 / u 3) * w868153 D u / u 2) -
        ((u ∘ Equiv.swap 2 3) 0 * v674267 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) /
          (u ∘ Equiv.swap 2 3) 2 ^ 2 + v407895 D ((u ∘ Equiv.swap 2 3) 1 / (u ∘ Equiv.swap 2 3) 3) *
            w868153 D (u ∘ Equiv.swap 2 3) / (u ∘ Equiv.swap 2 3) 2)) ≤
        w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) ^ 14)
    (hb : w851393 → v652425 → Val fun D u w δ q => ¬ w381277 D w u → w (u 0) < n746359 w u →
      w (u 1) = n746359 w u → w (u 2) = n746359 w u → w (u 3) = n746359 w u →
      ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 →
      v885041 w u ((u 0 * v674267 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + v407895 D (u 1 / u 3) * w868153 D u / u 2) -
        ((u ∘ σ) 0 * v674267 D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
          v407895 D ((u ∘ σ) 1 / (u ∘ σ) 3) * w868153 D (u ∘ σ) / (u ∘ σ) 2)) ≤
        w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) ^ 14) :
    w851393 → v652425 → Val fun D u w δ q => ¬ w381277 D w u → w (u 0) < n746359 w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → w293445 D w δ q u E → w293445 D w δ q (u ∘ σ) E' →
      v885041 w u (E - E') ≤ w 2 ^ 49 *
        max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE w745764
  obtain ⟨h2u, w619063, rfl⟩ := w439417 D w δ q u hz h0 E hE
  obtain ⟨h2s, h3s, rfl⟩ := w883741 D w δ q u hz h0 σ hσ E' w745764
  by_cases h1 : w (u 1) = n746359 w u
  · exact hb hA hS K F D u hu w δ q h2 hap hfr hz h0 h1 h2u w619063 σ hσ
  · have w570428 : σ 2 ≠ 1 := fun e => h1 (by rw [← e]; exact h2s)
    have w074350 : σ 3 ≠ 1 := fun e => h1 (by rw [← e]; exact h3s)
    rcases w160720 σ hσ w570428 w074350 with rfl | rfl
    · have e1 : (u ∘ ⇑(1 : Equiv.Perm (Fin 4))) = u := rfl
      rw [e1, sub_self, w016002]
      exact zero_le
    · exact ha hA hS K F D u hu w δ q h2 hap hfr hz h0 h2u w619063

def w430484 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (v : Fin 4 → F) : F :=
  v 0 * v674267 D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + v407895 D (v 1 / v 3) * w868153 D v / v 2

def w562578 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) : Γ :=
  max (Finset.univ.sup fun c : Fin 4 × Fin 4 => w (v407895 D (u c.1 / u c.2)))
    (max (w (w403562 D δ (u 1 / u 3) (u 2 / u 3)))
      (max (w (w403562 D δ (u 0 / u 3) (u 2 / u 3))) (w (w403562 D δ (u 1 / u 3) (u 0 / u 3)))))

namespace w673205

theorem w327001 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (E c k : F) (hc : c ≠ 0) (hk : k ≠ 0)
    (h2 : (2 : F) ≠ 0) (hE : w E ≤ w 2 * w c) : w (E * D k / (c * k * 2)) ≤ w (v407895 D k) := by
  have heq : E * D k / (c * k * 2) * (c * 2) = E * v407895 D k := by
    unfold v407895; field_simp
  have hw := congrArg w heq
  simp only [map_mul] at hw
  have hpos : (0 : Γ) < w c * w 2 :=
    zero_lt_iff.2 (mul_ne_zero ((Valuation.ne_zero_iff w).2 hc) ((Valuation.ne_zero_iff w).2 h2))
  refine (mul_le_mul_iff_left₀ hpos).1 ?_
  rw [hw]
  calc w E * w (v407895 D k) ≤ w 2 * w c * w (v407895 D k) := mul_le_mul_left hE _
    _ = w (v407895 D k) * (w c * w 2) := by rw [mul_comm (w 2) (w c)]; exact mul_comm _ _

theorem w402501 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (g g' k : F) (hg : g ≠ 0)
    (hg' : g' ≠ 0) (hk : k ≠ 0) :
    w (w403562 D δ (g * g') k - w403562 D δ g k - w403562 D δ g' k) ≤ w (v407895 D k) ∧
      w (w403562 D δ (-1) k) ≤ w (v407895 D k) ∧ w (w403562 D δ 1 k) ≤ w (v407895 D k) ∧
      w403562 D δ g k = -w403562 D δ k g := by
  by_cases h2 : (2 : F) = 0
  · have hz : ∀ a b, w403562 D δ a b = 0 := fun a b => by simp [w403562, h2]
    simp [hz]
  have hp : w ((2 : ℕ) : F) = w 2 := by norm_num
  have h0 : δ 0 = 0 := by
    have h := hap.add 0 0
    simp only [add_zero, sub_self, zero_sub, Valuation.map_neg, map_zero, max_self,
      mul_zero, le_zero_iff, Valuation.zero_iff] at h
    exact h
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simp only [mul_one, one_mul, sub_self, zero_sub, Valuation.map_neg, map_one, hp] at h
    exact h
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have h := hap.add 1 (-1)
    simp only [add_neg_cancel, h0, Valuation.map_neg, map_one, max_self, mul_one, hp] at h
    have he : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [he]
    exact Valuation.map_sub_le w (by rw [Valuation.map_neg]; exact h) h1
  have hD1 : D (-1) = 0 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he : w403562 D δ (g * g') k - w403562 D δ g k - w403562 D δ g' k =
        (δ (g * g') - g * δ g' - g' * δ g) * D k / (g * g' * k * 2) := by
      unfold w403562 symbol
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rw [he]
    refine w327001 D w _ _ k (mul_ne_zero hg hg') hk h2 ?_
    have h := hap.mul g g'
    rw [hp] at h
    rw [map_mul]
    exact h
  · have he : w403562 D δ (-1) k = δ (-1) * D k / (-1 * k * 2) := by
      unfold w403562 symbol
      rw [hD1, mul_zero, sub_zero]
      field_simp
    rw [he]
    refine w327001 D w _ _ k (by norm_num) hk h2 ?_
    simpa using hm1
  · have he : w403562 D δ 1 k = δ 1 * D k / (1 * k * 2) := by
      unfold w403562 symbol
      rw [Derivation.map_one_eq_zero]
      ring
    rw [he]
    refine w327001 D w _ _ k one_ne_zero hk h2 ?_
    simpa using h1
  · unfold w403562 symbol
    ring

theorem w703393 {a b B : Γ} (ha : a ≤ B) (hb : b ≤ B) : a * b ≤ B ^ 2 := by
  rw [sq]; exact mul_le_mul' ha hb

theorem w319695 {a B : Γ} (ha : a ≤ B) : a ^ 2 ≤ B ^ 2 := by
  rw [sq]; exact w703393 ha ha

theorem w622612 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : w702175 w δ q) (x k : F)
    (B : Γ) (hx : x ≠ 0) (hk : k ≠ 0) (hj : w (w403562 D δ x k) ≤ B) (w224943 : w (v407895 D x) ≤ B)
    (w112801 : w (v407895 D k) ≤ B) : w (v489398 D δ q x k) ≤ B ^ 2 := by
  have hq : ∀ y : F, y ≠ 0 → w (q y / y ^ 2) ≤ 1 := by
    intro y hy
    calc w (q y / y ^ 2) = w (q y) * (w y ^ 2)⁻¹ := by rw [map_div₀, map_pow, div_eq_mul_inv]
      _ ≤ w y ^ 2 * (w y ^ 2)⁻¹ := mul_le_mul_left (hfr.bound y) _
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ ((Valuation.ne_zero_iff w).2 hy))
  unfold w439130.w559789.v489398
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [map_pow]; exact w319695 hj
  · rw [map_mul, map_pow, ← one_mul (B ^ 2)]
    exact mul_le_mul' (hq x hx) (w319695 w112801)
  · rw [map_mul, map_pow, ← one_mul (B ^ 2)]
    exact mul_le_mul' (hq k hk) (w319695 w224943)
  · rw [map_mul]; exact w703393 w224943 w112801

theorem w557005 : v602443 → Val fun {_ F} _ _ _ D _ w δ q => ∀ (g k : F) (B : Γ), g ≠ 0 →
    k ≠ 0 → w (v407895 D g) ≤ B → w (v407895 D k) ≤ B → w (w403562 D δ g k) ≤ B → w (w403562 D δ g⁻¹ k) ≤ B →
    w (w403562 D δ 1 k) ≤ B → w (w403562 D δ (-1) k) ≤ B →
    v489398 D δ q g k = v489398 D δ q k g ∧ w (v489398 D δ q g k) ≤ B ^ 2 ∧
      w (v489398 D δ q g⁻¹ k - v489398 D δ q g k) ≤ w 2 * B ^ 2 ∧
      w (v489398 D δ q (-g) k - v489398 D δ q g k - v407895 D k ^ 2) ≤ w 2 * B ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr g k B hg hk w730512 w112801 w940972 w929165 hj1 w755714
  have w635146 := hL K F D u hu w δ q h2 hap hfr
  have hom1 : v407895 D (1 : F) = 0 := by simp [w439130.w559789.v407895]
  have w652639 : v407895 D (-1 : F) = 0 := by simp [w439130.w559789.v407895]
  have w003937 : w (v407895 D g⁻¹) ≤ B := by rw [w864735, Valuation.map_neg]; exact w730512
  have w274833 : w (0 : F) ≤ B := by rw [map_zero]; exact zero_le
  have w240261 : ∀ x, w (w403562 D δ x k) ≤ B → w (v407895 D x) ≤ B → size D w δ x k ≤ B := by
    intro x h1 w860464
    unfold w439130.w559789.size
    exact max_le h1 (max_le w860464 w112801)
  have hmax : ∀ a b : Γ, a ≤ B → b ≤ B → w 2 * max a b ^ 2 ≤ w 2 * B ^ 2 := fun a b ha hb =>
    mul_le_mul_right (w319695 (max_le ha hb)) _
  have hfg := w622612 D w δ q hfr g k B hg hk w940972 w730512 w112801
  refine ⟨?_, hfg, ?_, ?_⟩
  · unfold w439130.w559789.v489398 w439130.w559789.w403562 w439130.w469703.symbol
    ring
  · have e1 := (w635146 g k g⁻¹ hg hk (inv_ne_zero hg)).1
    rw [mul_inv_cancel₀ hg] at e1
    have e2 := (w635146 1 k 1 one_ne_zero hk one_ne_zero).1
    rw [mul_one] at e2
    have hs1 : size D w δ 1 k ≤ B := w240261 1 hj1 (by rw [hom1]; exact w274833)
    have hf1 : w (v489398 D δ q 1 k) ≤ w 2 * B ^ 2 := by
      have he : v489398 D δ q 1 k - v489398 D δ q 1 k - v489398 D δ q 1 k = -v489398 D δ q 1 k := by ring
      rw [he, Valuation.map_neg] at e2
      exact e2.trans (hmax _ _ hs1 hs1)
    have w791086 := e1.trans (hmax _ _ (w240261 g w940972 w730512) (w240261 g⁻¹ w929165 w003937))
    have hf2 : w (2 * v489398 D δ q g k) ≤ w 2 * B ^ 2 := by
      rw [map_mul]; exact mul_le_mul_right hfg _
    have he : v489398 D δ q g⁻¹ k - v489398 D δ q g k = v489398 D δ q 1 k - 2 * v489398 D δ q g k -
        (v489398 D δ q 1 k - v489398 D δ q g k - v489398 D δ q g⁻¹ k) := by ring
    rw [he]
    exact Valuation.map_sub_le w (Valuation.map_sub_le w hf1 hf2) w791086
  · have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
    have w694113 := (w635146 (-1) k g hm1 hk hg).1
    rw [neg_one_mul] at w694113
    have w033666 := (w635146 (-1) k g hm1 hk hg).2.1
    have he : v489398 D δ q (-g) k - v489398 D δ q g k - v407895 D k ^ 2 =
        (v489398 D δ q (-g) k - v489398 D δ q (-1) k - v489398 D δ q g k) +
          (v489398 D δ q (-1) k - v407895 D k ^ 2) := by ring
    rw [he]
    refine Valuation.map_add_le w
      (w694113.trans (hmax _ _ (w240261 (-1) w755714 (by rw [w652639]; exact w274833)) (w240261 g w940972 w730512))) ?_
    exact w033666.trans (mul_le_mul_right (w319695 w112801) _)

theorem w058183 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    v407895 D (g * h) = v407895 D g + v407895 D h := by
  unfold v407895
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem w095651 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : v407895 D g⁻¹ = -v407895 D g := by
  have h := w058183 D g g⁻¹ hg (inv_ne_zero hg)
  rw [mul_inv_cancel₀ hg] at h
  have h1 : v407895 D (1 : F) = 0 := by simp [v407895]
  rw [h1] at h
  linear_combination -h

theorem w418843 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : v407895 D (-g) = v407895 D g := by
  unfold v407895
  rw [map_neg, neg_div_neg_eq]

theorem w582195 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    v407895 D (g / h) = v407895 D g - v407895 D h := by
  rw [div_eq_mul_inv, w058183 D g h⁻¹ hg (inv_ne_zero hh),
    w095651 D h hh]
  ring

theorem w409199 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (B : Γ) (s : Set Fˣ)
    (hs : ∀ a ∈ s, w (v407895 D (a : F)) ≤ B) :
    ∀ a ∈ Subgroup.closure (insert (-1) s), w (v407895 D (a : F)) ≤ B := by
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · simp [v407895]
    · exact hs x hx
  | one => simp [v407895]
  | mul x y _ _ ihx ihy =>
    rw [Units.val_mul, w058183 D _ _ x.ne_zero y.ne_zero]
    exact Valuation.map_add_le w ihx ihy
  | inv x _ ih =>
    rw [Units.val_inv_eq_inv_val, w095651 D _ x.ne_zero, Valuation.map_neg]
    exact ih

theorem w165826 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (B : Γ) (k : F)
    (hk : k ≠ 0) (w892758 : w (v407895 D k) ≤ B) (s : Set Fˣ) (hs : ∀ a ∈ s, w (w403562 D δ (a : F) k) ≤ B) :
    ∀ a ∈ Subgroup.closure (insert (-1) s), w (w403562 D δ (a : F) k) ≤ B := by
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · have h := (w402501 D w δ hap 1 1 k one_ne_zero one_ne_zero hk).2.1
      simpa using h.trans w892758
    · exact hs x hx
  | one =>
    have h := (w402501 D w δ hap 1 1 k one_ne_zero one_ne_zero hk).2.2.1
    simpa using h.trans w892758
  | mul x y _ _ ihx ihy =>
    have h := (w402501 D w δ hap _ _ k x.ne_zero y.ne_zero hk).1
    have e : w403562 D δ ((x : F) * y) k =
        (w403562 D δ ((x : F) * y) k - w403562 D δ x k - w403562 D δ y k) + w403562 D δ x k + w403562 D δ y k := by ring
    rw [Units.val_mul, e]
    exact Valuation.map_add_le w (Valuation.map_add_le w (h.trans w892758) ihx) ihy
  | inv x _ ih =>
    have hx : (x : F) ≠ 0 := x.ne_zero
    have h := (w402501 D w δ hap _ _ k hx (inv_ne_zero hx) hk).1
    have h1 := (w402501 D w δ hap 1 1 k one_ne_zero one_ne_zero hk).2.2.1
    have e : w403562 D δ (x : F)⁻¹ k =
        w403562 D δ 1 k - (w403562 D δ ((x : F) * (x : F)⁻¹) k - w403562 D δ x k - w403562 D δ (x : F)⁻¹ k) -
          w403562 D δ x k := by
      rw [mul_inv_cancel₀ hx]
      ring
    rw [Units.val_inv_eq_inv_val, e]
    exact Valuation.map_sub_le w (Valuation.map_sub_le w (h1.trans w892758) (h.trans w892758)) ih

theorem w026765 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (B : Γ)
    (s : Set Fˣ) (hO : ∀ a ∈ s, w (v407895 D (a : F)) ≤ B)
    (w513829 : ∀ a ∈ s, ∀ b ∈ s, w (w403562 D δ (a : F) b) ≤ B) :
    ∀ a ∈ Subgroup.closure (insert (-1) s), ∀ b ∈ Subgroup.closure (insert (-1) s),
      w (w403562 D δ (a : F) b) ≤ B := by
  intro a ha b hb
  have h1 : ∀ c ∈ s, w (w403562 D δ (b : F) c) ≤ B := fun c hc =>
    w165826 D w δ hap B c c.ne_zero (hO c hc) s (fun x hx => w513829 x hx c hc) b hb
  have h2 : ∀ c ∈ s, w (w403562 D δ (c : F) b) ≤ B := by
    intro c hc
    rw [(w402501 D w δ hap _ _ _ c.ne_zero c.ne_zero b.ne_zero).2.2.2, Valuation.map_neg]
    exact h1 c hc
  exact w165826 D w δ hap B b b.ne_zero (w409199 D w B s hO b hb) s h2
    a ha

theorem w267848 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hap : v090508 2 w δ) (g k : F)
    (hg : g ≠ 0) (hk : k ≠ 0) : v489398 D δ q g k = v489398 D δ q k g := by
  unfold v489398
  rw [(w402501 D w δ hap g g k hg hg hk).2.2.2]
  ring

theorem w302737 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (g : F)
    (hg : g ≠ 0) : w403562 D δ g g = 0 := by
  have h := (w402501 D w δ hap g g g hg hg hg).2.2.2
  have h2 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (_root_.map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at this
  have h3 : (2 : F) * w403562 D δ g g = 0 := by linear_combination h
  exact (mul_eq_zero.1 h3).resolve_left h2

theorem w539551 : v602443 → Val fun {_ F} _ _ _ D _ w δ q => ∀ (x y z : F) (B : Γ), x ≠ 0 →
    y ≠ 0 → z ≠ 0 → w (v407895 D x) ≤ B → w (v407895 D y) ≤ B → w (v407895 D z) ≤ B → w (w403562 D δ x y) ≤ B →
    w (w403562 D δ x z) ≤ B → w (w403562 D δ z y) ≤ B →
    w (v489398 D δ q (-x / z) (-y / z) - v489398 D δ q (-x) (-y) - v489398 D δ q (-x) (-z) -
      v489398 D δ q (-z) (-y) - v407895 D (x / z) ^ 2 - v407895 D (y / z) ^ 2 - v407895 D z ^ 2) ≤ w 2 * B ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y z B hx hy hz w224943 w529526 w774830 hxy hxz hzy
  have w769049 := hL K F D u hu w δ q h2 hap hfr
  have hB := w557005 hL K F D u hu w δ q h2 hap hfr
  have w290170 : ∀ a ∈ ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ),
      w (v407895 D (a : F)) ≤ B := by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl <;> simpa
  have alt : ∀ g k : F, g ≠ 0 → k ≠ 0 → w403562 D δ g k = -w403562 D δ k g := fun g k hg hk =>
    (w402501 D w δ hap g g k hg hg hk).2.2.2
  have dg : ∀ g : F, g ≠ 0 → w (w403562 D δ g g) ≤ B := fun g hg => by
    rw [w302737 D w δ hap g hg, Valuation.map_zero]
    exact zero_le
  have w340300 : ∀ a ∈ ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ),
      ∀ b ∈ ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ),
      w (w403562 D δ (a : F) b) ≤ B := by
    intro a ha b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp only [Units.val_mk0]
    · exact dg x hx
    · exact hxy
    · exact hxz
    · rw [alt y x hy hx, Valuation.map_neg]; exact hxy
    · exact dg y hy
    · rw [alt y z hy hz, Valuation.map_neg]; exact hzy
    · rw [alt z x hz hx, Valuation.map_neg]; exact hxz
    · exact hzy
    · exact dg z hz
  have w513829 := w026765 D w δ hap B _ w290170 w340300
  have hO := w409199 D w B _ w290170
  have m1 : (-1 : Fˣ) ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have w382937 : Units.mk0 x hx ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (by simp)
  have my : Units.mk0 y hy ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (by simp)
  have w646542 : Units.mk0 z hz ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) :=
    Subgroup.subset_closure (by simp)
  have w125775 := Subgroup.mul_mem _ m1 w382937
  have w117776 := Subgroup.mul_mem _ m1 my
  have w662410 := Subgroup.inv_mem _ w646542
  have w684734 := Subgroup.mul_mem _ w117776 w662410
  have w097175 := Subgroup.one_mem (Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)))
  have w766565 : ((-1 * Units.mk0 x hx : Fˣ) : F) = -x := by
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_mk0]; ring
  have w234395 : ((-1 * Units.mk0 y hy : Fˣ) : F) = -y := by
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_mk0]; ring
  have w191012 : (((Units.mk0 z hz)⁻¹ : Fˣ) : F) = z⁻¹ := by
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
  have w245148 : ((-1 * Units.mk0 y hy * (Units.mk0 z hz)⁻¹ : Fˣ) : F) = -y / z := by
    simp only [Units.val_mul, Units.val_neg, Units.val_one, Units.val_inv_eq_inv_val,
      Units.val_mk0]
    ring
  have w684624 : ((Units.mk0 z hz : Fˣ) : F) = z := Units.val_mk0 hz
  have c1 : ((1 : Fˣ) : F) = 1 := Units.val_one
  have w563259 : ((-1 : Fˣ) : F) = -1 := by simp
  have w893730 : ∀ (a b : Fˣ) (g k : F), a ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) →
      b ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) →
      (a : F) = g → (b : F) = k → w (w403562 D δ g k) ≤ B := by
    rintro a b g k ha hb rfl rfl
    exact w513829 a ha b hb
  have w430829 : ∀ (a : Fˣ) (g : F), a ∈ Subgroup.closure
      (insert (-1) ({Units.mk0 x hx, Units.mk0 y hy, Units.mk0 z hz} : Set Fˣ)) →
      (a : F) = g → w (v407895 D g) ≤ B := by
    rintro a g ha rfl
    exact hO a ha
  have hX : -x ≠ 0 := neg_ne_zero.2 hx
  have hY : -y ≠ 0 := neg_ne_zero.2 hy
  have hzi : z⁻¹ ≠ 0 := inv_ne_zero hz
  have w482913 : -y / z ≠ 0 := div_ne_zero hY hz
  have w531197 := w430829 _ _ w125775 w766565
  have w448801 := w430829 _ _ w117776 w234395
  have w712579 := w430829 _ _ w662410 w191012
  have w501160 := w430829 _ _ w684734 w245148
  have sz : ∀ g k : F, w (w403562 D δ g k) ≤ B → w (v407895 D g) ≤ B → w (v407895 D k) ≤ B →
      size D w δ g k ≤ B := fun g k h1 h2 h3 => max_le h1 (max_le h2 h3)
  have w694780 : ∀ a b : Γ, a ≤ B → b ≤ B → w 2 * max a b ^ 2 ≤ w 2 * B ^ 2 := fun a b ha hb =>
    mul_le_mul' le_rfl (pow_le_pow_left' (max_le ha hb) 2)
  have e1 := ((w769049 (-x) (-y / z) z⁻¹ hX w482913 hzi).1).trans (w694780 _ _
    (sz _ _ (w893730 _ _ _ _ w125775 w684734 w766565 w245148) w531197 w501160) (sz _ _ (w893730 _ _ _ _ w662410 w684734 w191012 w245148) w712579 w501160))
  have e2 := ((w769049 (-y) (-x) z⁻¹ hY hX hzi).1).trans (w694780 _ _
    (sz _ _ (w893730 _ _ _ _ w117776 w125775 w234395 w766565) w448801 w531197) (sz _ _ (w893730 _ _ _ _ w662410 w125775 w191012 w766565) w712579 w531197))
  have w694113 := ((w769049 (-y) z⁻¹ z⁻¹ hY hzi hzi).1).trans (w694780 _ _
    (sz _ _ (w893730 _ _ _ _ w117776 w662410 w234395 w191012) w448801 w712579) (sz _ _ (w893730 _ _ _ _ w662410 w662410 w191012 w191012) w712579 w712579))
  have w033666 := ((w769049 z⁻¹ z⁻¹ z⁻¹ hzi hzi hzi).2.2.1).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' w712579 2))
  have w034423 := hB z (-x) B hz hX w774830 w531197 (w893730 _ _ _ _ w646542 w125775 w684624 w766565) (w893730 _ _ _ _ w662410 w125775 w191012 w766565)
    (w893730 _ _ _ _ w097175 w125775 c1 w766565) (w893730 _ _ _ _ m1 w125775 w563259 w766565)
  have w397505 := hB z (-y) B hz hY w774830 w448801 (w893730 _ _ _ _ w646542 w117776 w684624 w234395) (w893730 _ _ _ _ w662410 w117776 w191012 w234395)
    (w893730 _ _ _ _ w097175 w117776 c1 w234395) (w893730 _ _ _ _ m1 w117776 w563259 w234395)
  have w574061 := w034423.2.2.1
  have w727708 := w034423.2.2.2
  have w586233 := w397505.2.2.1
  have w734877 := w397505.2.2.2
  rw [← div_eq_mul_inv, w267848 D w δ q hap (-x) (-y / z) hX w482913,
    w267848 D w δ q hap z⁻¹ (-y / z) hzi w482913] at e1
  rw [← div_eq_mul_inv, w267848 D w δ q hap (-y) (-x) hY hX] at e2
  rw [← div_eq_mul_inv, w267848 D w δ q hap (-y) z⁻¹ hY hzi] at w694113
  rw [w095651 D z hz] at w033666
  rw [w267848 D w δ q hap (-z) (-x) (neg_ne_zero.2 hz) hX,
    w418843 D x] at w727708
  rw [w418843 D y] at w734877
  have pr : ∀ g k : F, w g ≤ B → w k ≤ B → w (g * k) ≤ B ^ 2 := fun g k hg hk => by
    rw [Valuation.map_mul, sq]
    exact mul_le_mul' hg hk
  have w316332 : w (2 * (-(v407895 D x * v407895 D x) - v407895 D y * v407895 D y + v407895 D x * v407895 D z + v407895 D y * v407895 D z -
      v407895 D z * v407895 D z)) ≤ w 2 * B ^ 2 := by
    rw [Valuation.map_mul]
    refine mul_le_mul' le_rfl ?_
    refine Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w
      (Valuation.map_sub_le w ?_ (pr _ _ w529526 w529526)) (pr _ _ w224943 w774830)) (pr _ _ w529526 w774830))
      (pr _ _ w774830 w774830)
    rw [Valuation.map_neg]
    exact pr _ _ w224943 w224943
  have s1 := Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w e1 e2) w574061) w727708
  have s2 := Valuation.map_sub_le w (Valuation.map_add_le w (Valuation.map_add_le w s1 w694113) w586233) w734877
  have hsum := Valuation.map_add_le w (Valuation.map_add_le w s2 w033666) w316332
  refine le_trans (le_of_eq (congrArg w ?_)) hsum
  rw [w582195 D x z hx hz, w582195 D y z hy hz]
  ring

theorem w704367 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g k : F) :
    v489398 D δ q g k = v489398 D δ q k g := by
  unfold w439130.w559789.v489398 w439130.w559789.w403562 w439130.w469703.symbol
  ring

theorem w165005 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    v407895 D (a * b) = v407895 D a + v407895 D b := by
  unfold w439130.w559789.v407895
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem w468760 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : v407895 D (-g) = v407895 D g := by
  unfold w439130.w559789.v407895
  rw [map_neg, neg_div_neg_eq]

theorem w987761 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (g k : F)
    (B : Γ) (hg : g ≠ 0) (hk : k ≠ 0) (w112801 : w (v407895 D k) ≤ B) (hj : w (w403562 D δ g k) ≤ B) :
    w (w403562 D δ (-g) k) ≤ B ∧ w (w403562 D δ g⁻¹ k) ≤ B ∧ w (w403562 D δ k g) ≤ B := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨h1, h2, -, -⟩ := w402501 D w δ hap (-1) g k (by norm_num) hg hk
    have e : w403562 D δ (-g) k = (w403562 D δ (-1 * g) k - w403562 D δ (-1) k - w403562 D δ g k) +
        w403562 D δ (-1) k + w403562 D δ g k := by
      rw [neg_one_mul]; ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (h1.trans w112801) (h2.trans w112801)) hj
  · obtain ⟨h1, -, h3, -⟩ := w402501 D w δ hap g⁻¹ g k (inv_ne_zero hg) hg hk
    have e : w403562 D δ g⁻¹ k = -(w403562 D δ (g⁻¹ * g) k - w403562 D δ g⁻¹ k - w403562 D δ g k) +
        w403562 D δ 1 k - w403562 D δ g k := by
      rw [inv_mul_cancel₀ hg]; ring
    rw [e]
    refine Valuation.map_sub_le _ (Valuation.map_add_le _ ?_ (h3.trans w112801)) hj
    rw [Valuation.map_neg]
    exact h1.trans w112801
  · have e : w403562 D δ k g = -w403562 D δ g k := by
      unfold w439130.w559789.w403562 w439130.w469703.symbol
      ring
    rw [e, Valuation.map_neg]
    exact hj

theorem w522220 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (g k : F)
    (B : Γ) (hg : g ≠ 0) (hk : k ≠ 0) (w730512 : w (v407895 D g) ≤ B) (w112801 : w (v407895 D k) ≤ B)
    (hj : w (w403562 D δ g k) ≤ B) :
    w (v407895 D (-g)) ≤ B ∧ w (v407895 D (-k)) ≤ B ∧ w (w403562 D δ (-g) (-k)) ≤ B ∧
      w (w403562 D δ (-g)⁻¹ (-k)) ≤ B ∧ w (w403562 D δ 1 (-k)) ≤ B ∧ w (w403562 D δ (-1) (-k)) ≤ B := by
  have w571971 : -g ≠ 0 := neg_ne_zero.2 hg
  have w183657 : -k ≠ 0 := neg_ne_zero.2 hk
  have w836701 : w (v407895 D (-g)) ≤ B := by rw [w468760]; exact w730512
  have ok : w (v407895 D (-k)) ≤ B := by rw [w468760]; exact w112801
  have a1 := (w987761 D w δ hap g k B hg hk w112801 hj).1
  have a2 := (w987761 D w δ hap (-g) k B w571971 hk w112801 a1).2.2
  have a3 := (w987761 D w δ hap k (-g) B hk w571971 w836701 a2).1
  have w560602 := (w987761 D w δ hap (-k) (-g) B w183657 w571971 w836701 a3).2.2
  have w531508 := (w987761 D w δ hap (-g) (-k) B w571971 w183657 ok w560602).2.1
  obtain ⟨-, h2, h3, -⟩ := w402501 D w δ hap 1 1 (-k) one_ne_zero one_ne_zero w183657
  exact ⟨w836701, ok, w560602, w531508, h3.trans ok, h2.trans ok⟩

theorem w555050 : v602443 → Val fun D u w δ q => ∀ B : Γ, (∀ i j, w (v407895 D (u i / u j)) ≤ B) →
    w (w403562 D δ (u 1 / u 3) (u 2 / u 3)) ≤ B → w (w403562 D δ (u 0 / u 3) (u 2 / u 3)) ≤ B →
    w (w403562 D δ (u 1 / u 3) (u 0 / u 3)) ≤ B →
    w (v674267 D δ q u + v674267 D δ q (u ∘ Equiv.swap 0 1) + v674267 D δ q (u ∘ Equiv.swap 0 2) +
      v674267 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) - w868153 D u ^ 2) ≤ w 2 * B ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr B hom hj1 hj2 w300777
  have w713276 := hu.ne
  have w098115 : u 1 / u 3 ≠ 0 := div_ne_zero (w713276 1) (w713276 3)
  have w391737 : u 0 / u 3 ≠ 0 := div_ne_zero (w713276 0) (w713276 3)
  have w431165 : u 2 / u 3 ≠ 0 := div_ne_zero (w713276 2) (w713276 3)
  have hC := w539551 hL K F D u hu w δ q h2 hap hfr (u 1 / u 3) (u 0 / u 3) (u 2 / u 3) B
    w098115 w391737 w431165 (hom 1 3) (hom 0 3) (hom 2 3) w300777 hj1
    (w987761 D w δ hap _ _ B w391737 w431165 (hom 2 3) hj2).2.2
  have e1 : -(u 1 / u 3) / (u 2 / u 3) = -u 1 / u 2 := by field_simp [w713276 3]
  have e2 : -(u 0 / u 3) / (u 2 / u 3) = -u 0 / u 2 := by field_simp [w713276 3]
  have w694113 : u 1 / u 3 / (u 2 / u 3) = u 1 / u 2 := by field_simp [w713276 3]
  have w033666 : u 0 / u 3 / (u 2 / u 3) = u 0 / u 2 := by field_simp [w713276 3]
  rw [e1, e2, w694113, w033666] at hC
  simp only [← neg_div] at hC
  rw [w704367 D δ q (-u 2 / u 3) (-u 0 / u 3)] at hC
  have h0 : v674267 D δ q u = v489398 D δ q (-u 1 / u 3) (-u 2 / u 3) := rfl
  have h1 : v674267 D δ q (u ∘ Equiv.swap 0 1) = v489398 D δ q (-u 0 / u 3) (-u 2 / u 3) := rfl
  have h2' : v674267 D δ q (u ∘ Equiv.swap 0 2) = v489398 D δ q (-u 1 / u 3) (-u 0 / u 3) := rfl
  have w977972 : v674267 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) =
      v489398 D δ q (-u 1 / u 2) (-u 0 / u 2) := rfl
  have hg : v407895 D (u 0 / u 1) = v407895 D (u 0 / u 2) - v407895 D (u 1 / u 2) := by
    have e : u 0 / u 2 = u 0 / u 1 * (u 1 / u 2) := by field_simp [w713276 1, w713276 2]
    rw [e, w165005 D _ _ (div_ne_zero (w713276 0) (w713276 1))
      (div_ne_zero (w713276 1) (w713276 2))]
    ring
  have key : v674267 D δ q u + v674267 D δ q (u ∘ Equiv.swap 0 1) + v674267 D δ q (u ∘ Equiv.swap 0 2) +
      v674267 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) - w868153 D u ^ 2 =
      (v489398 D δ q (-u 1 / u 2) (-u 0 / u 2) - v489398 D δ q (-u 1 / u 3) (-u 0 / u 3) -
        v489398 D δ q (-u 1 / u 3) (-u 2 / u 3) - v489398 D δ q (-u 0 / u 3) (-u 2 / u 3) -
        v407895 D (u 1 / u 2) ^ 2 - v407895 D (u 0 / u 2) ^ 2 - v407895 D (u 2 / u 3) ^ 2) +
      2 * (v489398 D δ q (-u 1 / u 3) (-u 2 / u 3) + v489398 D δ q (-u 0 / u 3) (-u 2 / u 3) +
        v489398 D δ q (-u 1 / u 3) (-u 0 / u 3) + v407895 D (u 1 / u 2) * v407895 D (u 0 / u 2) -
        v407895 D (u 0 / u 2) * v407895 D (u 2 / u 3) + v407895 D (u 1 / u 2) * v407895 D (u 2 / u 3)) := by
    rw [h0, h1, h2', w977972]
    unfold w439130.w559789.w868153
    rw [hg]
    ring
  rw [key]
  have hF : ∀ g k : F, g ≠ 0 → k ≠ 0 → w (v407895 D g) ≤ B → w (v407895 D k) ≤ B →
      w (w403562 D δ g k) ≤ B → w (v489398 D δ q (-g) (-k)) ≤ B ^ 2 := by
    intro g k hg hk w730512 w112801 hj
    obtain ⟨a, b, c, d, e, f⟩ := w522220 D w δ hap g k B hg hk w730512 w112801 hj
    exact (w557005 hL K F D u hu w δ q h2 hap hfr (-g) (-k) B (neg_ne_zero.2 hg)
      (neg_ne_zero.2 hk) a b c d e f).2.1
  have w459039 := hF _ _ w098115 w431165 (hom 1 3) (hom 2 3) hj1
  have w367924 := hF _ _ w391737 w431165 (hom 0 3) (hom 2 3) hj2
  have w931733 := hF _ _ w098115 w391737 (hom 1 3) (hom 0 3) w300777
  simp only [← neg_div] at w459039 w367924 w931733
  have w347809 : ∀ i j k l : Fin 4, w (v407895 D (u i / u j) * v407895 D (u k / u l)) ≤ B ^ 2 := by
    intro i j k l
    rw [map_mul, sq]
    exact mul_le_mul' (hom i j) (hom k l)
  have hX : w (v489398 D δ q (-u 1 / u 3) (-u 2 / u 3) + v489398 D δ q (-u 0 / u 3) (-u 2 / u 3) +
      v489398 D δ q (-u 1 / u 3) (-u 0 / u 3) + v407895 D (u 1 / u 2) * v407895 D (u 0 / u 2) -
      v407895 D (u 0 / u 2) * v407895 D (u 2 / u 3) + v407895 D (u 1 / u 2) * v407895 D (u 2 / u 3)) ≤ B ^ 2 := by
    refine Valuation.map_add_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _
      (Valuation.map_add_le _ (Valuation.map_add_le _ w459039 w367924) w931733) (w347809 1 2 0 2)) (w347809 0 2 2 3)) (w347809 1 2 2 3)
  refine Valuation.map_add_le _ hC ?_
  rw [map_mul]
  exact mul_le_mul' le_rfl hX

theorem w558777 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : w403562 D δ g h = -w403562 D δ h g := by
  unfold w439130.w559789.w403562 w439130.w469703.symbol
  ring

theorem w266752 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : v489398 D δ q g h = v489398 D δ q h g := by
  unfold w439130.w559789.v489398
  rw [w558777 D δ g h]
  ring

theorem w069889 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g h : F) (B : Γ)
    (hg : w (v407895 D g) ≤ B) (hh' : w (v407895 D h) ≤ B) (hj : w (w403562 D δ h g) ≤ B) :
    size D w δ g h ≤ B := by
  unfold w439130.w559789.size
  rw [w558777 D δ g h, Valuation.map_neg]
  exact max_le hj (max_le hg hh')

theorem w961115 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu3 : u 3 ≠ 0) (h3 : w (u 3) = n746359 w u) (X : F) (B : Γ)
    (hX : w X ≤ w 2 * (n746359 w u * B) ^ 2) : w (X / u 3 ^ 2) ≤ w 2 * B ^ 2 := by
  have w713276 : n746359 w u ^ 2 ≠ 0 := pow_ne_zero _ (h3 ▸ (Valuation.ne_zero_iff w).2 hu3)
  rw [map_div₀, map_pow, h3, div_eq_mul_inv]
  calc w X * (n746359 w u ^ 2)⁻¹ ≤ (w 2 * B ^ 2 * n746359 w u ^ 2) * (n746359 w u ^ 2)⁻¹ :=
        mul_le_mul' (by rw [mul_pow, mul_comm (n746359 w u ^ 2), ← mul_assoc] at hX; exact hX) le_rfl
    _ = w 2 * B ^ 2 := by rw [mul_assoc _ (n746359 w u ^ 2), mul_inv_cancel₀ w713276, mul_one]

theorem w540634 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h3 : w (u 3) = n746359 w u) (a b : Fin 4) (s t : Γ) (x : F) (B : Γ) (hs : s ≤ B)
    (ht : t ≤ B) (ho : w x ≤ B) :
    w 2 * max (max (w (u a) * s) (w (u b) * t)) (w (u 3 * x)) ^ 2 ≤ w 2 * (n746359 w u * B) ^ 2 := by
  refine mul_le_mul' le_rfl (pow_le_pow_left' ?_ 2)
  refine max_le (max_le ?_ ?_) ?_
  · exact mul_le_mul' (w046069 w u a) hs
  · exact mul_le_mul' (w046069 w u b) ht
  · rw [map_mul, h3]; exact mul_le_mul' le_rfl ho

theorem w492867 : v870906 → Val fun D u w δ q => w (u 3) = n746359 w u → ∀ B : Γ,
    (∀ i j, w (v407895 D (u i / u j)) ≤ B) →
    w (w403562 D δ (u 1 / u 3) (u 2 / u 3)) ≤ B → w (w403562 D δ (u 0 / u 3) (u 2 / u 3)) ≤ B →
    w (w403562 D δ (u 1 / u 3) (u 0 / u 3)) ≤ B →
    w ((u 2 / u 3) ^ 2 * v674267 D δ q u + (u 0 / u 3) ^ 2 * v674267 D δ q (u ∘ Equiv.swap 0 2) -
      u 0 / u 3 * (u 2 / u 3) * v407895 D (u 1 / u 3) * (v407895 D (u 0 / u 2) + v407895 D (u 1 / u 3))) ≤
        w 2 * B ^ 2 ∧
    w ((u 2 / u 3) ^ 2 * v674267 D δ q (u ∘ Equiv.swap 0 1) +
      (u 1 / u 3) ^ 2 * v674267 D δ q (u ∘ Equiv.swap 0 2) -
      u 1 / u 3 * (u 2 / u 3) * v407895 D (u 0 / u 3) * (v407895 D (u 1 / u 2) + v407895 D (u 0 / u 3))) ≤
        w 2 * B ^ 2 := by
  intro hK K F _ _ _ _ _ D u hu w δ q h2 hap hfr h3 B hom w705016 w564939 w236931
  have hu3 : u 3 ≠ 0 := hu.ne 3
  have a0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
  have a1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := by decide
  have a2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := by decide
  have a3 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
  have w747348 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by decide
  have w583709 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
  have w462446 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by decide
  obtain ⟨c, c0, c1, c2, w915672⟩ : ∃ c : Equiv.Perm (Fin 4), c 0 = 1 ∧ c 1 = 2 ∧ c 2 = 0 ∧ c 3 = 3 :=
    ⟨Equiv.swap 0 2 * Equiv.swap 0 1, by decide⟩
  have d1 : Equiv.swap (0 : Fin 4) 2 1 = 1 := by decide
  have d2 : Equiv.swap (0 : Fin 4) 2 2 = 0 := by decide
  have d3 : Equiv.swap (0 : Fin 4) 2 3 = 3 := by decide
  have hjs : ∀ g h : F, w (w403562 D δ h g) = w (w403562 D δ g h) := fun g h => by
    rw [w558777 D δ h g, Valuation.map_neg]
  constructor
  · have k := (hK K F D (u ∘ Equiv.swap 1 2) (w274894 D u hu _) w δ q h2 hap hfr
      (by rw [w641135]; simpa [a3] using h3)).2
    simp only [Function.comp_apply, w439130.w559789.v674267, w439130.w559789.w868153, a0, a1, a2, a3, w747348, w583709,
      w462446] at k
    have e : (u 2 / u 3) ^ 2 * v674267 D δ q u + (u 0 / u 3) ^ 2 * v674267 D δ q (u ∘ Equiv.swap 0 2) -
        u 0 / u 3 * (u 2 / u 3) * v407895 D (u 1 / u 3) * (v407895 D (u 0 / u 2) + v407895 D (u 1 / u 3)) =
        (u 2 ^ 2 * v489398 D δ q (-u 2 / u 3) (-u 1 / u 3) + u 0 ^ 2 * v489398 D δ q (-u 0 / u 3)
          (-u 1 / u 3) - u 0 * u 2 * v407895 D (u 1 / u 3) * (v407895 D (u 0 / u 2) + v407895 D (u 1 / u 3))) /
          u 3 ^ 2 := by
      simp only [w439130.w559789.v674267, Function.comp_apply, d1, d2, d3]
      rw [w266752 D δ q (-u 2 / u 3), w266752 D δ q (-u 0 / u 3)]
      ring
    rw [e]
    refine w961115 w u hu3 h3 _ B (le_trans k ?_)
    refine w540634 w u h3 2 0 _ _ _ B ?_ ?_ (hom 1 3)
    · exact w069889 D w δ _ _ B (hom 2 3) (hom 1 3) w705016
    · exact w069889 D w δ _ _ B (hom 0 3) (hom 1 3) w236931
  · have k := (hK K F D (u ∘ c) (w274894 D u hu _) w δ q h2 hap
      hfr (by rw [w641135]; simpa [w915672] using h3)).2
    simp only [Function.comp_apply, w439130.w559789.v674267, w439130.w559789.w868153, c0, c1, c2, w915672, w747348, w583709,
      w462446] at k
    have e : (u 2 / u 3) ^ 2 * v674267 D δ q (u ∘ Equiv.swap 0 1) +
        (u 1 / u 3) ^ 2 * v674267 D δ q (u ∘ Equiv.swap 0 2) -
        u 1 / u 3 * (u 2 / u 3) * v407895 D (u 0 / u 3) * (v407895 D (u 1 / u 2) + v407895 D (u 0 / u 3)) =
        (u 2 ^ 2 * v489398 D δ q (-u 2 / u 3) (-u 0 / u 3) + u 1 ^ 2 * v489398 D δ q (-u 1 / u 3)
          (-u 0 / u 3) - u 1 * u 2 * v407895 D (u 0 / u 3) * (v407895 D (u 1 / u 2) + v407895 D (u 0 / u 3))) /
          u 3 ^ 2 := by
      simp only [w439130.w559789.v674267, Function.comp_apply, w747348, w583709, w462446, d1, d2, d3]
      rw [w266752 D δ q (-u 0 / u 3) (-u 2 / u 3)]
      ring
    rw [e]
    refine w961115 w u hu3 h3 _ B (le_trans k ?_)
    refine w540634 w u h3 2 1 _ _ _ B ?_ ?_ (hom 0 3)
    · exact w069889 D w δ _ _ B (hom 2 3) (hom 0 3) w564939
    · exact w069889 D w δ _ _ B (hom 1 3) (hom 0 3) (by rw [hjs]; exact w236931)

theorem w503867 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) : v407895 D (a / c) = v407895 D a - v407895 D c := by
  unfold v407895
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem w557119 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (w713276 : ∀ i, u i ≠ 0) :
    u 0 * v407895 D (u 0) + u 1 * v407895 D (u 1) + u 2 * v407895 D (u 2) + u 3 * v407895 D (u 3) = 0 := by
  have h : ∀ i, u i * v407895 D (u i) = D (u i) := fun i => by
    unfold v407895
    exact mul_div_cancel₀ _ (w713276 i)
  rw [h, h, h, h, ← map_add, ← map_add, ← map_add]
  rw [Fin.sum_univ_four] at hsum
  rw [hsum, map_zero]

theorem w486435 {F : Type} [Field F] (w277002 w747348 w583709 w579066 w247127 w187560 w850106 H0 H1 H2 w478572 : F)
    (hs : w277002 + w747348 + w583709 + 1 = 0) (ht : w277002 * w579066 + w747348 * w247127 + w583709 * w187560 + w850106 = 0) :
    H2 - w583709 ^ 2 * w478572 + w583709 * (w579066 - w247127) * ((w579066 - w247127) + (w187560 - w850106)) =
      -w583709 ^ 2 * (H0 + H1 + H2 + w478572 - ((w579066 - w247127) + (w187560 - w850106)) ^ 2) +
        (w583709 ^ 2 * H0 + w277002 ^ 2 * H2 - w277002 * w583709 * (w247127 - w850106) * ((w579066 - w187560) + (w247127 - w850106))) +
        (w583709 ^ 2 * H1 + w747348 ^ 2 * H2 - w747348 * w583709 * (w579066 - w850106) * ((w247127 - w187560) + (w579066 - w850106))) +
        2 * (w277002 * w747348 - w583709) * H2 +
        2 * (w583709 * ((w247127 - w187560) * (w277002 * (w247127 - w850106) + w747348 * (w579066 - w850106)) -
          ((w579066 - w247127) + (w187560 - w850106)) * (w277002 * (w579066 - w247127) + w583709 * ((w579066 - w247127) + (w187560 - w850106))))) := by
  linear_combination
    (-H2*w277002 - H2*w747348 + H2*w583709 + H2 + w277002^2*w583709*w579066^2 + 2*w277002*w747348*w583709*w579066*w247127 + 2*w277002*w583709^2*w579066*w187560
      + 2*w277002*w583709*w579066^2 - 2*w277002*w583709*w579066*w247127 + w277002*w583709*w579066*w187560 + w747348^2*w583709*w247127^2 + 2*w747348*w583709^2*w247127*w187560
      + 2*w747348*w583709*w579066*w247127 - 2*w747348*w583709*w247127^2 + w747348*w583709*w247127*w187560 + w583709^3*w187560^2 + 2*w583709^2*w579066*w187560 - 2*w583709^2*w247127*w187560
      + w583709^2*w187560^2 + w583709*w579066^2 - 2*w583709*w579066*w247127 + w583709*w579066*w187560 + w583709*w247127^2 - w583709*w247127*w187560) * hs +
    (-w583709*(w277002^2*w579066 + w277002*w747348*w579066 + w277002*w747348*w247127 + w277002*w583709*w579066 + w277002*w583709*w187560 + 3*w277002*w579066 - 2*w277002*w247127 + w277002*w187560
      - w277002*w850106 + w747348^2*w247127 + w747348*w583709*w247127 + w747348*w583709*w187560 + 2*w747348*w579066 - w747348*w247127 + w747348*w187560 - w747348*w850106 + w583709^2*w187560
      + 2*w583709*w579066 - 2*w583709*w247127 + 2*w583709*w187560 - w583709*w850106 + w579066 - w247127)) * ht

theorem w822102 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (H0 H1 H2 w478572 : F) (B : Γ) (hsum : ∑ i, u i = 0)
    (w713276 : ∀ i, u i ≠ 0) (h3 : w (u 3) = n746359 w u) (hom : ∀ i j, w (v407895 D (u i / u j)) ≤ B)
    (w775326 : w H2 ≤ B ^ 2) (hC : w (H0 + H1 + H2 + w478572 - w868153 D u ^ 2) ≤ w 2 * B ^ 2)
    (w574193 : w ((u 2 / u 3) ^ 2 * H0 + (u 0 / u 3) ^ 2 * H2 -
      u 0 / u 3 * (u 2 / u 3) * v407895 D (u 1 / u 3) * (v407895 D (u 0 / u 2) + v407895 D (u 1 / u 3))) ≤
        w 2 * B ^ 2)
    (h12 : w ((u 2 / u 3) ^ 2 * H1 + (u 1 / u 3) ^ 2 * H2 -
      u 1 / u 3 * (u 2 / u 3) * v407895 D (u 0 / u 3) * (v407895 D (u 1 / u 2) + v407895 D (u 0 / u 3))) ≤
        w 2 * B ^ 2) :
    w (H2 - (u 2 / u 3) ^ 2 * w478572 + u 2 / u 3 * v407895 D (u 0 / u 1) * w868153 D u) ≤ w 2 * B ^ 2 := by
  have hω : ∀ i j, v407895 D (u i / u j) = v407895 D (u i) - v407895 D (u j) := fun i j =>
    w503867 D (w713276 i) (w713276 j)
  have w628253 := w713276 3
  have hs : u 0 / u 3 + u 1 / u 3 + u 2 / u 3 + 1 = 0 := by
    have h := hsum
    rw [Fin.sum_univ_four] at h
    field_simp
    linear_combination h
  have ht : u 0 / u 3 * v407895 D (u 0) + u 1 / u 3 * v407895 D (u 1) + u 2 / u 3 * v407895 D (u 2) +
      v407895 D (u 3) = 0 := by
    have h := w557119 D u hsum w713276
    field_simp
    linear_combination h
  have e := w486435 (u 0 / u 3) (u 1 / u 3) (u 2 / u 3) (v407895 D (u 0)) (v407895 D (u 1))
    (v407895 D (u 2)) (v407895 D (u 3)) H0 H1 H2 w478572 hs ht
  rw [← hω 0 1, ← hω 2 3, ← hω 1 3, ← hω 0 2, ← hω 0 3, ← hω 1 2] at e
  unfold w868153 at hC ⊢
  rw [e]
  have hpos : 0 < w (u 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 w628253)
  have hb : ∀ i, w (u i / u 3) ≤ 1 := fun i => by
    rw [map_div₀]
    exact (div_le_one₀ hpos).2 (h3 ▸ w046069 w u i)
  have hm : ∀ x y : F, w x ≤ 1 → w y ≤ B → w (x * y) ≤ B := fun x y hx hy => by
    rw [map_mul]
    simpa using mul_le_mul' hx hy
  have hga : w (v407895 D (u 0 / u 1) + v407895 D (u 2 / u 3)) ≤ B := w.map_add_le (hom 0 1) (hom 2 3)
  have w808111 : ∀ x y : F, w x ≤ B → w y ≤ B → w (x * y) ≤ B ^ 2 := fun x y hx hy => by
    rw [map_mul, pow_two]
    exact mul_le_mul' hx hy
  refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le ?_ w574193) h12) ?_) ?_
  · rw [map_mul, Valuation.map_neg, map_pow]
    calc _ ≤ 1 * (w 2 * B ^ 2) := mul_le_mul' (pow_le_one' (hb 2) 2) hC
      _ = _ := one_mul _
  · have hb01 : w (u 0 / u 3 * (u 1 / u 3) - u 2 / u 3) ≤ 1 :=
      w.map_sub_le (by rw [map_mul]; exact mul_le_one' (hb 0) (hb 1)) (hb 2)
    rw [map_mul, map_mul]
    calc _ ≤ w 2 * 1 * B ^ 2 := mul_le_mul' (mul_le_mul' le_rfl hb01) w775326
      _ = _ := by rw [mul_one]
  · rw [map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul]
    calc _ ≤ 1 * B ^ 2 := by
          refine mul_le_mul' (hb 2) (w.map_sub_le (w808111 _ _ (hom 1 2) ?_) (w808111 _ _ hga ?_))
          · exact w.map_add_le (hm _ _ (hb 0) (hom 1 3)) (hm _ _ (hb 1) (hom 0 3))
          · exact w.map_add_le (hm _ _ (hb 0) (hom 0 1)) (hm _ _ (hb 2) hga)
      _ = _ := one_mul _

theorem w451972 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    v407895 D (a / b) = v407895 D a - v407895 D b := by
  unfold w439130.w559789.v407895
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem w063988 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (w713276 : ∀ i, u i ≠ 0) :
    u 0 * (v407895 D (u 0) - v407895 D (u 1)) + u 2 * (v407895 D (u 2) - v407895 D (u 1)) +
      u 3 * (v407895 D (u 3) - v407895 D (u 1)) = 0 := by
  have hD : ∑ i, D (u i) = 0 := by rw [← map_sum, hsum, map_zero]
  have hw : ∀ i, D (u i) = u i * v407895 D (u i) := fun i => by
    unfold w439130.w559789.v407895
    field_simp [w713276 i]
  rw [Fin.sum_univ_four] at hsum hD
  rw [hw, hw, hw, hw] at hD
  linear_combination hD - v407895 D (u 1) * hsum

theorem w152777 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (hsum : ∑ i, u i = 0) (w713276 : ∀ i, u i ≠ 0) :
    w430484 D δ q u - w430484 D δ q (u ∘ Equiv.swap 2 3) =
      u 0 / u 2 ^ 2 * (v674267 D δ q (u ∘ Equiv.swap 0 2) -
        (u 2 / u 3) ^ 2 * v674267 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) +
        u 2 / u 3 * v407895 D (u 0 / u 1) * w868153 D u) - 2 * v407895 D (u 0 / u 1) * v407895 D (u 1 / u 2) / u 3 := by
  have e0 : (u ∘ Equiv.swap 2 3) 0 = u 0 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e1 : (u ∘ Equiv.swap 2 3) 1 = u 1 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : (u ∘ Equiv.swap 2 3) 2 = u 3 := by simp
  have w694113 : (u ∘ Equiv.swap 2 3) 3 = u 2 := by simp
  have hE := w063988 D u hsum w713276
  unfold w430484 w439130.w559789.w868153
  rw [e0, e1, e2, w694113, w451972 D (w713276 1) (w713276 3),
    w451972 D (w713276 1) (w713276 2), w451972 D (w713276 0) (w713276 1),
    w451972 D (w713276 2) (w713276 3), w451972 D (w713276 3) (w713276 2)]
  have h2 := w713276 2
  have h3 := w713276 3
  generalize v674267 D δ q (u ∘ Equiv.swap 0 2) = X at *
  generalize v674267 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) = Y at *
  generalize v407895 D (u 0) = a at *
  generalize v407895 D (u 1) = b at *
  generalize v407895 D (u 2) = c at *
  generalize v407895 D (u 3) = d at *
  rw [← sub_eq_zero]
  have hz : -(a - b + (c - d)) * (u 0 * (a - b) + u 2 * (c - b) + u 3 * (d - b)) /
      (u 2 * u 3) = 0 := by rw [hE]; simp
  rw [← hz]
  field_simp
  ring

theorem w675709 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    v407895 D (x / y) = v407895 D x - v407895 D y := by
  unfold w439130.w559789.v407895
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem w516798 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) (hx : x ≠ 0) : x * v407895 D x = D x := by
  unfold w439130.w559789.v407895
  field_simp

theorem w059742 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (v : Fin 4 → F) (hsum : ∑ i, v i = 0) (w713276 : ∀ i, v i ≠ 0) :
    w430484 D δ q v - w430484 D δ q (v ∘ Equiv.swap 1 2) =
      v 0 / (v 1 ^ 2 * v 2 ^ 2) * (v 1 ^ 2 * v674267 D δ q (v ∘ Equiv.swap 0 2) -
        v 2 ^ 2 * v674267 D δ q ((v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2) -
        v 1 * v 2 * v407895 D (v 0 / v 3) * w868153 D v) - 2 * v407895 D (v 0 / v 3) * v407895 D (v 2 / v 3) / v 1 := by
  have w573381 : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have hS : v 0 * v407895 D (v 0) + v 1 * v407895 D (v 1) + v 2 * v407895 D (v 2) + v 3 * v407895 D (v 3) = 0 := by
    rw [w516798 D _ (w713276 0), w516798 D _ (w713276 1),
      w516798 D _ (w713276 2), w516798 D _ (w713276 3), ← map_add, ← map_add,
      ← map_add, w573381, map_zero]
  have e1 : v674267 D δ q (v ∘ Equiv.swap 0 2) = v489398 D δ q (-v 1 / v 3) (-v 0 / v 3) := by
    unfold w439130.w559789.v674267
    simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : v674267 D δ q ((v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2) =
      v489398 D δ q (-v 2 / v 3) (-v 0 / v 3) := by
    unfold w439130.w559789.v674267
    simp [Equiv.swap_apply_of_ne_of_ne]
  have w694113 : w868153 D (v ∘ Equiv.swap 1 2) = v407895 D (v 0 / v 2) + v407895 D (v 1 / v 3) := by
    unfold w439130.w559789.w868153
    simp [Equiv.swap_apply_of_ne_of_ne]
  have w033666 : (v ∘ Equiv.swap 1 2) 0 = v 0 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have w574061 : (v ∘ Equiv.swap 1 2) 1 = v 2 := by simp
  have w727708 : (v ∘ Equiv.swap 1 2) 2 = v 1 := by simp
  have w586233 : (v ∘ Equiv.swap 1 2) 3 = v 3 := by simp [Equiv.swap_apply_of_ne_of_ne]
  unfold w430484
  rw [e1, e2, w694113, w033666, w574061, w727708, w586233]
  unfold w439130.w559789.w868153
  have w143865 := w713276 0
  have hn1 := w713276 1
  have hn2 := w713276 2
  have hn3 := w713276 3
  rw [w675709 D _ _ hn1 hn3, w675709 D _ _ w143865 hn1,
    w675709 D _ _ hn2 hn3, w675709 D _ _ w143865 hn2,
    w675709 D _ _ w143865 hn3]
  generalize v489398 D δ q (-v 1 / v 3) (-v 0 / v 3) = f1
  generalize v489398 D δ q (-v 2 / v 3) (-v 0 / v 3) = f2
  generalize v407895 D (v 0) = a at hS ⊢
  generalize v407895 D (v 1) = b at hS ⊢
  generalize v407895 D (v 2) = c at hS ⊢
  generalize v407895 D (v 3) = d at hS ⊢
  have hT : v 0 * a + v 1 * b + v 2 * c + v 3 * d - d * (v 0 + v 1 + v 2 + v 3) = 0 := by
    rw [hS, w573381]
    ring
  linear_combination (norm := skip) ((a - d) - (b - d) + (c - d)) / (v 1 * v 2) * hT
  field_simp
  ring

theorem w499340 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : F) : v407895 D (-a) = v407895 D a := by
  unfold v407895
  rw [map_neg, neg_div_neg_eq]

theorem w208029 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (B : Γ) (w459547 : w (v407895 D a) ≤ B) (w994911 : w (v407895 D b) ≤ B) (hba : w (w403562 D δ b a) ≤ B) :
    w (w403562 D δ a b) ≤ B ∧ w (w403562 D δ (-a) (-b)) ≤ B := by
  have hab := (w673205.w402501 D w δ hap a 1 b ha one_ne_zero hb).2.2.2
  have hnb := (w673205.w402501 D w δ hap a 1 (-b) ha one_ne_zero (neg_ne_zero.2 hb)).2.2.2
  obtain ⟨h1, h2, -, -⟩ :=
    w673205.w402501 D w δ hap (-1) a (-b) (by norm_num) ha (neg_ne_zero.2 hb)
  obtain ⟨h3, h4, -, -⟩ :=
    w673205.w402501 D w δ hap (-1) b a (by norm_num) hb ha
  rw [w499340, neg_one_mul] at h1
  rw [w499340] at h2
  rw [neg_one_mul] at h3
  refine ⟨by rw [hab, Valuation.map_neg]; exact hba, ?_⟩
  have hX : w (w403562 D δ (-b) a) ≤ B := by
    have e : w403562 D δ (-b) a =
        (w403562 D δ (-b) a - w403562 D δ (-1) a - w403562 D δ b a) + w403562 D δ (-1) a + w403562 D δ b a := by ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (h3.trans w459547) (h4.trans w459547)) hba
  rw [hnb] at h1
  have e' : w403562 D δ (-a) (-b) =
      (w403562 D δ (-a) (-b) - w403562 D δ (-1) (-b) - -w403562 D δ (-b) a) + w403562 D δ (-1) (-b) -
        w403562 D δ (-b) a := by ring
  rw [e']
  exact Valuation.map_sub_le _ (Valuation.map_add_le _ (h1.trans w994911) (h2.trans w994911)) hX

theorem w695242 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : w702175 w δ q) (g h : F)
    (hg : g ≠ 0) (hh' : h ≠ 0) (B : Γ) (hj : w (w403562 D δ g h) ≤ B) (w730512 : w (v407895 D g) ≤ B)
    (w638113 : w (v407895 D h) ≤ B) : w (v489398 D δ q g h) ≤ B ^ 2 := by
  have hq : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ (hfr.bound x) zero_le
  unfold v489398
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left' hj 2
  · rw [map_mul, map_pow]
    calc w (q g / g ^ 2) * w (v407895 D h) ^ 2 ≤ 1 * B ^ 2 :=
          mul_le_mul' (hq g hg) (pow_le_pow_left' w638113 2)
      _ = B ^ 2 := one_mul _
  · rw [map_mul, map_pow]
    calc w (q h / h ^ 2) * w (v407895 D g) ^ 2 ≤ 1 * B ^ 2 :=
          mul_le_mul' (hq h hh') (pow_le_pow_left' w730512 2)
      _ = B ^ 2 := one_mul _
  · rw [map_mul, pow_two]; exact mul_le_mul' w730512 w638113

theorem w916672 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    v407895 D (a / b) = v407895 D a - v407895 D b := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c * b := ⟨a / b, (div_mul_cancel₀ a hb).symm⟩
  have hc : c ≠ 0 := left_ne_zero_of_mul ha
  rw [mul_div_cancel_right₀ c hb]
  unfold v407895
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem w450441 : v870906 → Val fun D v w δ q => w (v 3) = n746359 w v → ∀ B : Γ,
    (∀ i j, w (v407895 D (v i / v j)) ≤ B) →
    w (w403562 D δ (v 1 / v 3) (v 2 / v 3)) ≤ B → w (w403562 D δ (v 0 / v 3) (v 2 / v 3)) ≤ B →
    w (w403562 D δ (v 1 / v 3) (v 0 / v 3)) ≤ B →
    w (v 1 ^ 2 * v674267 D δ q (v ∘ Equiv.swap 0 2) -
      v 2 ^ 2 * v674267 D δ q ((v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2) -
      v 1 * v 2 * v407895 D (v 0 / v 3) * w868153 D v) ≤ w 2 * (n746359 w v * B) ^ 2 := by
  intro hK K F _ _ _ _ _ D v w573381 w δ q h2 hap hfr h3 B hom hj1 hj2 w300777
  have w713276 : ∀ i, v i ≠ 0 := w573381.ne
  set v' := (v ∘ Equiv.swap 1 2) ∘ Equiv.swap 0 2 with hv'
  have e0 : v' 0 = v 1 := congrArg v (by decide)
  have e1 : v' 1 = v 2 := congrArg v (by decide)
  have e2 : v' 2 = v 0 := congrArg v (by decide)
  have w694113 : v' 3 = v 3 := congrArg v (by decide)
  have hs' : w897359 D v' := w274894 D _ (w274894 D v w573381 _) _
  have hn' : n746359 w v' = n746359 w v := by rw [hv', w641135, w641135]
  have w977972 : w (v' 3) = n746359 w v' := by rw [w694113, hn', h3]
  obtain ⟨-, hk⟩ := hK K F D v' hs' w δ q h2 hap hfr w977972
  have hH : v674267 D δ q (v' ∘ Equiv.swap 0 1) = v674267 D δ q (v ∘ Equiv.swap 0 2) := by
    unfold v674267
    simp [v', Equiv.swap_apply_def]
  have hg' : w868153 D v' = v407895 D (v 1 / v 2) + v407895 D (v 0 / v 3) := by
    unfold w868153
    rw [e0, e1, e2, w694113]
  have hg : w868153 D v = v407895 D (v 1 / v 2) + v407895 D (v 0 / v 3) + 2 * v407895 D (v 2 / v 1) := by
    unfold w868153
    simp only [w916672 D _ _ (w713276 _) (w713276 _)]
    ring
  rw [e0, e1, e2, w694113, hH, hg'] at hk
  obtain ⟨w551277, w774822⟩ := w208029 D w δ hap (v 2 / v 3) (v 0 / v 3)
    (div_ne_zero (w713276 2) (w713276 3)) (div_ne_zero (w713276 0) (w713276 3)) B (hom 2 3) (hom 0 3) hj2
  have w813697 : w (v674267 D δ q v') ≤ B ^ 2 := by
    unfold v674267
    rw [e1, e2, w694113, neg_div, neg_div]
    refine w695242 D w δ q hfr _ _ (neg_ne_zero.2 (div_ne_zero (w713276 2) (w713276 3)))
      (neg_ne_zero.2 (div_ne_zero (w713276 0) (w713276 3))) B w774822 ?_ ?_
    · rw [w499340]; exact hom 2 3
    · rw [w499340]; exact hom 0 3
  have w731994 : ∀ i, w (v i) ≤ n746359 w v := fun i => w046069 w v i
  have w450802 : size D w δ (v 2 / v 3) (v 0 / v 3) ≤ B :=
    max_le w551277 (max_le (hom 2 3) (hom 0 3))
  have w809678 : size D w δ (v 1 / v 3) (v 0 / v 3) ≤ B :=
    max_le w300777 (max_le (hom 1 3) (hom 0 3))
  have hM : max (max (w (v 2) * size D w δ (v 2 / v 3) (v 0 / v 3))
      (w (v 1) * size D w δ (v 1 / v 3) (v 0 / v 3))) (w (v 3 * v407895 D (v 0 / v 3))) ≤
      n746359 w v * B := by
    refine max_le (max_le (mul_le_mul' (w731994 2) w450802) (mul_le_mul' (w731994 1) w809678)) ?_
    rw [map_mul]
    exact mul_le_mul' (w731994 3) (hom 0 3)
  have hK' : w (v 2 ^ 2 * v674267 D δ q v' + v 1 ^ 2 * v674267 D δ q (v ∘ Equiv.swap 0 2) -
      v 1 * v 2 * v407895 D (v 0 / v 3) * (v407895 D (v 1 / v 2) + v407895 D (v 0 / v 3))) ≤
      w 2 * (n746359 w v * B) ^ 2 :=
    hk.trans (mul_le_mul_right (pow_le_pow_left' hM 2) _)
  have hX : w (2 * v 2 ^ 2 * v674267 D δ q v') ≤ w 2 * (n746359 w v * B) ^ 2 := by
    simp only [map_mul, map_pow, mul_pow, mul_assoc]
    exact mul_le_mul_right (mul_le_mul' (pow_le_pow_left' (w731994 2) 2) w813697) _
  have hY : w (2 * v 1 * v 2 * v407895 D (v 0 / v 3) * v407895 D (v 2 / v 1)) ≤
      w 2 * (n746359 w v * B) ^ 2 := by
    have e : 2 * v 1 * v 2 * v407895 D (v 0 / v 3) * v407895 D (v 2 / v 1) =
        2 * ((v 1 * v407895 D (v 0 / v 3)) * (v 2 * v407895 D (v 2 / v 1))) := by ring
    rw [e, map_mul, map_mul, pow_two]
    refine mul_le_mul_right (mul_le_mul' ?_ ?_) _
    · rw [map_mul]; exact mul_le_mul' (w731994 1) (hom 0 3)
    · rw [map_mul]; exact mul_le_mul' (w731994 2) (hom 2 1)
  have hT : v 1 ^ 2 * v674267 D δ q (v ∘ Equiv.swap 0 2) - v 2 ^ 2 * v674267 D δ q v' -
      v 1 * v 2 * v407895 D (v 0 / v 3) * w868153 D v =
      (v 2 ^ 2 * v674267 D δ q v' + v 1 ^ 2 * v674267 D δ q (v ∘ Equiv.swap 0 2) -
        v 1 * v 2 * v407895 D (v 0 / v 3) * (v407895 D (v 1 / v 2) + v407895 D (v 0 / v 3))) -
      2 * v 2 ^ 2 * v674267 D δ q v' - 2 * v 1 * v 2 * v407895 D (v 0 / v 3) * v407895 D (v 2 / v 1) := by
    rw [hg]; ring
  rw [hT]
  exact Valuation.map_sub_le _ (Valuation.map_sub_le _ hK' hX) hY

theorem w241924 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g k : F) : w403562 D δ k g = -w403562 D δ g k := by
  unfold w403562 symbol
  rw [mul_comm k g]
  ring

theorem w031065 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : w403562 D δ g g = 0 := by
  unfold w403562 symbol
  simp

theorem w221950 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g k : F) (B : Γ)
    (h : w (w403562 D δ g k) ≤ B) : w (w403562 D δ k g) ≤ B := by
  rw [w241924, Valuation.map_neg]
  exact h

theorem w256552 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (g g' k : F)
    (hg : g ≠ 0) (hg' : g' ≠ 0) (hk : k ≠ 0) (B : Γ) (h1 : w (w403562 D δ g k) ≤ B)
    (h2 : w (w403562 D δ g' k) ≤ B) (hk' : w (v407895 D k) ≤ B) : w (w403562 D δ (g * g') k) ≤ B := by
  have hA := (w402501 D w δ hap g g' k hg hg' hk).1
  have e : w403562 D δ (g * g') k =
      (w403562 D δ (g * g') k - w403562 D δ g k - w403562 D δ g' k) + w403562 D δ g k + w403562 D δ g' k := by ring
  rw [e]
  exact le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
    (max_le (hA.trans hk') h1)) h2)

theorem w187072 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (g k : F)
    (hg : g ≠ 0) (hk : k ≠ 0) (B : Γ) (h1 : w (w403562 D δ g k) ≤ B) (hk' : w (v407895 D k) ≤ B) :
    w (w403562 D δ g⁻¹ k) ≤ B := by
  obtain ⟨hA, -, w510383, -⟩ := w402501 D w δ hap g g⁻¹ k hg (inv_ne_zero hg) hk
  rw [mul_inv_cancel₀ hg] at hA
  have e : w403562 D δ g⁻¹ k =
      w403562 D δ 1 k - w403562 D δ g k - (w403562 D δ 1 k - w403562 D δ g k - w403562 D δ g⁻¹ k) := by ring
  rw [e]
  exact le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
    (max_le (w510383.trans hk') h1)) (hA.trans hk'))

theorem w423866 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (g k : F)
    (hg : g ≠ 0) (hk : k ≠ 0) (B : Γ) (h1 : w (w403562 D δ g k) ≤ B) (hk' : w (v407895 D k) ≤ B) :
    w (w403562 D δ (-g) k) ≤ B := by
  have h := (w402501 D w δ hap (-1) g k (neg_ne_zero.2 one_ne_zero) hg hk).2.1
  rw [neg_eq_neg_one_mul g]
  exact w256552 D w δ hap (-1) g k (neg_ne_zero.2 one_ne_zero) hg hk B (h.trans hk')
    h1 hk'

theorem w741830 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : v407895 D (-g) = v407895 D g := by
  unfold v407895
  rw [Derivation.map_neg, neg_div_neg_eq]

theorem w406708 {F : Type} [Field F] (w : Valuation F Γ) (δ q : F → F)
    (hq : w702175 w δ q) (g : F) (hg : g ≠ 0) : w (q g / g ^ 2) ≤ 1 := by
  have h0 : w g ^ 2 ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff w).2 hg)
  rw [map_div₀, map_pow, div_le_one₀ (zero_lt_iff.2 h0)]
  exact hq.bound g

theorem w592011 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : w702175 w δ q) (g h : F)
    (hg : g ≠ 0) (hh : h ≠ 0) (B : Γ) (hj : w (w403562 D δ g h) ≤ B) (w730512 : w (v407895 D g) ≤ B)
    (w638113 : w (v407895 D h) ≤ B) : w (v489398 D δ q g h) ≤ B ^ 2 := by
  unfold v489398
  have t1 : w (w403562 D δ g h ^ 2) ≤ B ^ 2 := by rw [map_pow]; exact pow_le_pow_left' hj 2
  have t2 : w (q g / g ^ 2 * v407895 D h ^ 2) ≤ B ^ 2 := by
    rw [map_mul, map_pow]
    exact (mul_le_mul' (w406708 w δ q hq g hg) (pow_le_pow_left' w638113 2)).trans_eq
      (one_mul _)
  have w823203 : w (q h / h ^ 2 * v407895 D g ^ 2) ≤ B ^ 2 := by
    rw [map_mul, map_pow]
    exact (mul_le_mul' (w406708 w δ q hq h hh) (pow_le_pow_left' w730512 2)).trans_eq
      (one_mul _)
  have w748634 : w (v407895 D g * v407895 D h) ≤ B ^ 2 := by
    rw [map_mul, sq]; exact mul_le_mul' w730512 w638113
  exact le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
    (max_le (le_trans (Valuation.map_add _ _ _) (max_le t1 t2)) w823203)) w748634)

theorem w046504 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (u : Fin 4 → F) (w713276 : ∀ i, u i ≠ 0)
    (B : Γ) (hom : ∀ i j, w (v407895 D (u i / u j)) ≤ B) (hj1 : w (w403562 D δ (u 1 / u 3) (u 2 / u 3)) ≤ B)
    (hj2 : w (w403562 D δ (u 0 / u 3) (u 2 / u 3)) ≤ B) (w300777 : w (w403562 D δ (u 1 / u 3) (u 0 / u 3)) ≤ B)
    (a b c : Fin 4) : w (w403562 D δ (u a / u c) (u b / u c)) ≤ B ∧
      ∀ q : F → F, w702175 w δ q → w (v489398 D δ q (-u a / u c) (-u b / u c)) ≤ B ^ 2 := by
  have h3 : u 3 ≠ 0 := w713276 3
  have w822548 : ∀ i, u i / u 3 ≠ 0 := fun i => div_ne_zero (w713276 i) h3
  have hX : ∀ i j, w (w403562 D δ (u i / u 3) (u j / u 3)) ≤ B := by
    have w572075 : u 3 / u 3 = 1 := div_self h3
    have w313712 : ∀ j, w (w403562 D δ 1 (u j / u 3)) ≤ B := fun j =>
      ((w402501 D w δ hap 1 1 (u j / u 3) one_ne_zero one_ne_zero
        (w822548 j)).2.2.1).trans (hom j 3)
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | (rw [w031065, Valuation.map_zero]; exact zero_le)
      | exact hj1 | exact hj2 | exact w300777
      | exact w221950 D w δ _ _ B hj1
      | exact w221950 D w δ _ _ B hj2
      | exact w221950 D w δ _ _ B w300777
      | (simp only [Fin.isValue, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one] at *
         first
         | (rw [w572075]; exact w313712 _)
         | (rw [w572075]; exact w221950 D w δ _ _ B (w313712 _)))
  have hr : ∀ a c, u a / u c = u a / u 3 * (u c / u 3)⁻¹ := fun a c => by
    have := w713276 a; have := w713276 c; field_simp
  have hL : ∀ k : F, k ≠ 0 → w (v407895 D k) ≤ B → (∀ i, w (w403562 D δ (u i / u 3) k) ≤ B) →
      ∀ a c, w (w403562 D δ (u a / u c) k) ≤ B := by
    intro k hk w112801 hik a c
    rw [hr a c]
    exact w256552 D w δ hap _ _ k (w822548 a) (inv_ne_zero (w822548 c)) hk B (hik a)
      (w187072 D w δ hap _ k (w822548 c) hk B (hik c) w112801) w112801
  have w513829 : ∀ a b c, w (w403562 D δ (u a / u c) (u b / u c)) ≤ B := by
    intro a b c
    refine hL _ (div_ne_zero (w713276 b) (w713276 c)) (hom b c) (fun i => ?_) a c
    exact w221950 D w δ _ _ B
      (hL _ (w822548 i) (hom i 3) (fun j => hX j i) b c)
  refine ⟨w513829 a b c, fun q hq => ?_⟩
  have hx : u a / u c ≠ 0 := div_ne_zero (w713276 a) (w713276 c)
  have hy : u b / u c ≠ 0 := div_ne_zero (w713276 b) (w713276 c)
  rw [neg_div, neg_div]
  refine w592011 D w δ q hq _ _ (neg_ne_zero.2 hx) (neg_ne_zero.2 hy) B ?_
    (by rw [w741830]; exact hom a c) (by rw [w741830]; exact hom b c)
  have hxy : w (w403562 D δ (-(u a / u c)) (u b / u c)) ≤ B :=
    w423866 D w δ hap _ _ hx hy B (w513829 a b c) (hom b c)
  have hyx : w (w403562 D δ (-(u b / u c)) (-(u a / u c))) ≤ B :=
    w423866 D w δ hap _ _ hy (neg_ne_zero.2 hx) B (w221950 D w δ _ _ B hxy)
      (by rw [w741830]; exact hom a c)
  exact w221950 D w δ _ _ B hyx

theorem w566842 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (h2 : w (u 2) = n746359 w u) (h3 : w (u 3) = n746359 w u) (i j : Fin 4) (hij : i ≠ j) :
    w (u 0) * w (u 1) ≤ w (u i) * w (u j) := by
  have ha := w046069 w u 0
  have hb := w046069 w u 1
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (hij rfl).elim
    | (try simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, h2, h3]
       first
        | exact le_rfl
        | exact (mul_comm _ _).le
        | exact mul_le_mul_right hb _
        | exact (mul_le_mul_right hb _).trans (mul_comm _ _).le
        | exact mul_le_mul_left ha _
        | exact (mul_le_mul_left ha _).trans (mul_comm _ _).le
        | exact mul_le_mul' ha hb)

theorem w304443 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (w713276 : ∀ i, u i ≠ 0) (h2 : w (u 2) = n746359 w u)
    (h3 : w (u 3) = n746359 w u) :
    w562578 D w δ u ^ 7 * (w (u 0) * w (u 1)) ≤
      max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) * n746359 w u ^ 2 := by
  set M := max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) with hM
  set N := n746359 w u with hN
  have w595136 : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).mpr (w713276 2)
  have w291740 : 0 < N := zero_lt_iff.mpr w595136
  have w728137 : w (∏ i, u i) = w (u 0) * w (u 1) * N ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h2, h3, pow_two, mul_assoc]
  have hom : ∀ c : Fin 4 × Fin 4,
      w (v407895 D (u c.1 / u c.2)) ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 := by
    intro ⟨i, j⟩
    by_cases hij : i = j
    · subst hij
      have : v407895 D (u i / u i) = 0 := by
        rw [div_self (w713276 i)]; unfold w439130.w559789.v407895; simp
      rw [this, map_zero, zero_pow (by norm_num), zero_mul]
      exact zero_le
    · have hpp : pp D w u i j ≤ M :=
        le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
          (Finset.mem_univ (i, j))) (le_max_left _ _)
      unfold w439130.w559789.pp at hpp
      rw [div_le_iff₀ (pow_pos w291740 2), map_mul, map_mul, map_pow] at hpp
      calc w (v407895 D (u i / u j)) ^ 7 * (w (u 0) * w (u 1))
          ≤ w (v407895 D (u i / u j)) ^ 7 * (w (u i) * w (u j)) :=
            mul_le_mul_right (w566842 w u h2 h3 i j hij) _
        _ = w (u i) * w (u j) * w (v407895 D (u i / u j)) ^ 7 := mul_comm _ _
        _ ≤ M * N ^ 2 := hpp
  have hjk : ∀ k : Fin 4, w (w403562 D δ ((u ∘ Equiv.swap 0 k) 1 / (u ∘ Equiv.swap 0 k) 3)
      ((u ∘ Equiv.swap 0 k) 2 / (u ∘ Equiv.swap 0 k) 3)) ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 := by
    intro k
    have hj : w648164 D w δ (u ∘ Equiv.swap 0 k) ≤ M :=
      le_trans (Finset.le_sup (f := fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k))
        (le_max_right _ _)
    unfold w439130.w559789.w648164 at hj
    have hpc : ∏ i, (u ∘ Equiv.swap 0 k) i = ∏ i, u i := Equiv.prod_comp (Equiv.swap 0 k) u
    rw [w641135, ← hN, hpc, div_le_iff₀ (pow_pos w291740 4), map_mul, map_pow, w728137] at hj
    rw [← mul_le_mul_iff_left₀ (pow_pos w291740 2)]
    convert hj using 1
    · ac_rfl
    · rw [mul_assoc, ← pow_add]
  have w532320 := hjk 0
  have w578897 := hjk 1
  have w053627 := hjk 2
  simp only [Equiv.swap_self, Equiv.coe_refl, Function.comp_apply, id_eq, Equiv.swap_apply_def]
    at w532320 w578897 w053627
  simp only [Fin.isValue, Fin.reduceEq, ite_false, ite_true] at w532320 w578897 w053627
  unfold w562578
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => w (v407895 D (u c.1 / u c.2)))
  rw [hc]
  have key : ∀ x y : Γ, x ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 →
      y ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 → max x y ^ 7 * (w (u 0) * w (u 1)) ≤ M * N ^ 2 := by
    intro x y hx hy
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  exact key _ _ (hom c) (key _ _ w532320 (key _ _ w578897 w053627))

theorem w256632 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (w713276 : ∀ i, u i ≠ 0) (h2 : w (u 2) = n746359 w u)
    (h3 : w (u 3) = n746359 w u) (X : F)
    (hX : w X ≤ w 2 * (w (u 0) * w562578 D w δ u ^ 2 / n746359 w u ^ 2)) :
    v885041 w u X ≤ w 2 ^ 49 *
      max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  set M := max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) with hM
  have hB := w304443 D w δ u w713276 h2 h3
  rw [← hM] at hB
  set N := n746359 w u with hN
  set w144611 := w562578 D w δ u with w500740
  have w595136 : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).mpr (w713276 2)
  have w291740 : 0 < N := zero_lt_iff.mpr w595136
  have ha0 : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (w713276 0)
  have hap : 0 < w (u 0) := zero_lt_iff.mpr ha0
  have w728137 : w (∏ i, u i) = w (u 0) * w (u 1) * N ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h2, h3, pow_two, mul_assoc]
  have key : w (∏ i, u i) ^ 2 * w X ^ 7 / w (u 0) ≤ w 2 ^ 7 * M ^ 2 := by
    rw [div_le_iff₀ hap, w728137]
    calc (w (u 0) * w (u 1) * N ^ 2) ^ 2 * w X ^ 7
        ≤ (w (u 0) * w (u 1) * N ^ 2) ^ 2 * (w 2 * (w (u 0) * w144611 ^ 2 / N ^ 2)) ^ 7 :=
          mul_le_mul_right (pow_le_pow_left' hX 7) _
      _ = w 2 ^ 7 * w (u 0) * (w144611 ^ 7 * (w (u 0) * w (u 1))) ^ 2 * (w (u 0) ^ 6 / N ^ 10) := by
          field_simp
      _ ≤ w 2 ^ 7 * w (u 0) * (M * N ^ 2) ^ 2 * (w (u 0) ^ 6 / N ^ 10) :=
          mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' hB 2) _) _
      _ = w 2 ^ 7 * M ^ 2 * w (u 0) * (w (u 0) ^ 6 / N ^ 6) := by field_simp
      _ ≤ w 2 ^ 7 * M ^ 2 * w (u 0) * 1 :=
          mul_le_mul_right ((div_le_one₀ (pow_pos w291740 6)).mpr (pow_le_pow_left' (w046069 w u 0) 6)) _
      _ = w 2 ^ 7 * M ^ 2 * w (u 0) := mul_one _
  unfold v885041
  simp only [map_div₀, map_mul, map_pow]
  calc _ ≤ (w 2 ^ 7 * M ^ 2) ^ 7 := pow_le_pow_left' key 7
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]

theorem w329212 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (w713276 : ∀ i, u i ≠ 0) (i j : Fin 4) :
    w (u i) * w (u j) * w (v407895 D (u i / u j)) ^ 7 ≤
      max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) * n746359 w u ^ 2 := by
  have hN : 0 < n746359 w u :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (w713276 0))) (w046069 w u 0)
  have hpp : pp D w u i j ≤
      max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) :=
    le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (i, j))) (le_max_left _ _)
  unfold w439130.w559789.pp at hpp
  rwa [div_le_iff₀ (pow_pos hN 2), map_mul, map_mul, map_pow] at hpp

theorem w052677 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (w713276 : ∀ i, u i ≠ 0) (h2 : w (u 2) = n746359 w u)
    (h3 : w (u 3) = n746359 w u) (a b : Fin 4) (ha : a = 1 ∨ w (u a) = n746359 w u)
    (hb : w (u b) = n746359 w u) (X : F)
    (hX : w X ≤ w 2 * (w (v407895 D (u 0 / u a)) * w (v407895 D (u a / u b)) / n746359 w u)) :
    v885041 w u X ≤ w 2 ^ 49 *
      max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have w359842 : w (u 1) ≤ w (u a) := by
    rcases ha with rfl | ha
    · exact le_rfl
    · rw [ha]; exact w046069 w u 1
  have h1 := w329212 D w δ u w713276 0 a
  have h2' := w329212 D w δ u w713276 a b
  rw [hb] at h2'
  set M := max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) with hM
  set N := n746359 w u with hN
  have w595136 : N ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).mpr (w713276 2)
  have w291740 : 0 < N := zero_lt_iff.mpr w595136
  have w019127 : w (u 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (w713276 0)
  have w253622 : 0 < w (u 0) := zero_lt_iff.mpr w019127
  have w671926 : w (u a) ≠ 0 := (Valuation.ne_zero_iff w).mpr (w713276 a)
  have w626069 : 0 < w (u a) := zero_lt_iff.mpr w671926
  have w728137 : w (∏ i, u i) = w (u 0) * w (u 1) * N ^ 2 := by
    rw [Fin.prod_univ_four, map_mul, map_mul, map_mul, h2, h3, pow_two, mul_assoc]
  set w254642 := w (v407895 D (u 0 / u a)) with w594065
  set w130405 := w (v407895 D (u a / u b)) with w087399
  set Z := w (u 0) with w512847
  set Y := w (u 1) with hY
  set A := w (u a) with hA
  have key : w (∏ i, u i) ^ 2 * w X ^ 7 / Z ≤ w 2 ^ 7 * M ^ 2 := by
    rw [div_le_iff₀ w253622, w728137]
    calc (Z * Y * N ^ 2) ^ 2 * w X ^ 7
        ≤ (Z * Y * N ^ 2) ^ 2 * (w 2 * (w254642 * w130405 / N)) ^ 7 :=
          mul_le_mul_right (pow_le_pow_left' hX 7) _
      _ = w 2 ^ 7 * Z * ((Z * A * w254642 ^ 7) * (A * N * w130405 ^ 7)) * (Y ^ 2 / (A ^ 2 * N ^ 4)) := by
          field_simp
      _ ≤ w 2 ^ 7 * Z * ((M * N ^ 2) * (M * N ^ 2)) * (Y ^ 2 / (A ^ 2 * N ^ 4)) :=
          mul_le_mul_left (mul_le_mul_right (mul_le_mul' h1 h2') _) _
      _ = w 2 ^ 7 * M ^ 2 * Z * (Y ^ 2 / A ^ 2) := by field_simp
      _ ≤ w 2 ^ 7 * M ^ 2 * Z * 1 :=
          mul_le_mul_right ((div_le_one₀ (pow_pos w626069 2)).mpr (pow_le_pow_left' w359842 2)) _
      _ = w 2 ^ 7 * M ^ 2 * Z := mul_one _
  unfold v885041
  simp only [map_div₀, map_mul, map_pow]
  calc _ ≤ (w 2 ^ 7 * M ^ 2) ^ 7 := pow_le_pow_left' key 7
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]

end w673205

theorem w417115 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F)
    (h : w X ≤ w Y) : v885041 w u X ≤ v885041 w u Y := by
  unfold v885041
  apply pow_le_pow_left'
  simp only [map_mul, map_pow, div_eq_mul_inv]
  exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _

theorem w289410 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F) :
    v885041 w u (X - Y) ≤ max (v885041 w u X) (v885041 w u Y) := by
  rcases le_total (w X) (w Y) with h | h
  · refine le_max_of_le_right (w417115 w u _ _ ((w.map_sub X Y).trans ?_))
    exact max_le h le_rfl
  · refine le_max_of_le_left (w417115 w u _ _ ((w.map_sub X Y).trans ?_))
    exact max_le le_rfl h

theorem w393108 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) :
    w (v407895 D (u i / u j)) ≤ w562578 D w δ u :=
  le_max_of_le_left (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (v407895 D (u c.1 / u c.2)))
    (Finset.mem_univ (i, j)))

theorem w000790 (hA : w851393) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : v090508 2 w δ) (hfr : w702175 w δ q)
    (hu2 : w (u 2) = n746359 w u) (hu3 : w (u 3) = n746359 w u) (τ : Equiv.Perm (Fin 4)) (hτ : τ 0 = 0)
    (w038255 : τ 1 = 1 ∨ w (u (τ 1)) = n746359 w u) (w342257 : w (u (τ 2)) = n746359 w u)
    (w000344 : w (u (τ 3)) = n746359 w u) :
    v885041 w u (w430484 D δ q (u ∘ τ) - w430484 D δ q ((u ∘ τ) ∘ Equiv.swap 2 3)) ≤
      w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have w573381 : w897359 D (u ∘ τ) := w274894 D u hu τ
  have w867565 : n746359 w (u ∘ τ) = n746359 w u := w641135 w u τ
  have hom : ∀ i j, w (v407895 D ((u ∘ τ) i / (u ∘ τ) j)) ≤ w562578 D w δ u :=
    fun i j => w393108 D w δ u (τ i) (τ j)
  have w513829 := w673205.w046504 D w δ hap u hu.ne (w562578 D w δ u)
    (w393108 D w δ u) (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have hj1 : w (w403562 D δ ((u ∘ τ) 1 / (u ∘ τ) 3) ((u ∘ τ) 2 / (u ∘ τ) 3)) ≤ w562578 D w δ u :=
    (w513829 (τ 1) (τ 2) (τ 3)).1
  have hj2 : w (w403562 D δ ((u ∘ τ) 0 / (u ∘ τ) 3) ((u ∘ τ) 2 / (u ∘ τ) 3)) ≤ w562578 D w δ u :=
    (w513829 (τ 0) (τ 2) (τ 3)).1
  have w300777 : w (w403562 D δ ((u ∘ τ) 1 / (u ∘ τ) 3) ((u ∘ τ) 0 / (u ∘ τ) 3)) ≤ w562578 D w δ u :=
    (w513829 (τ 1) (τ 0) (τ 3)).1
  have w677075 : w ((u ∘ τ) 3) = n746359 w (u ∘ τ) := by rw [w867565]; exact w000344
  have hC := w673205.w555050 hA.2.1 K F D (u ∘ τ) w573381 w δ q h2 hap hfr _ hom hj1 hj2 w300777
  obtain ⟨w008497, w676849⟩ := w673205.w492867 hA.2.2.1 K F D (u ∘ τ) w573381 w δ q h2 hap hfr w677075
    _ hom hj1 hj2 w300777
  have w775326 : w (v674267 D δ q ((u ∘ τ) ∘ Equiv.swap 0 2)) ≤ w562578 D w δ u ^ 2 :=
    (w513829 (τ 1) (τ 0) (τ 3)).2 q hfr
  have hKx := w673205.w822102 D w (u ∘ τ) _ _ _ _ _ w573381.eq w573381.ne w677075 hom w775326 hC w008497 w676849
  rw [w673205.w152777 D δ q (u ∘ τ) w573381.eq w573381.ne]
  have w143865 : n746359 w u ≠ 0 := by rw [← hu2]; exact (Valuation.ne_zero_iff w).2 (hu.ne 2)
  refine (w289410 w u _ _).trans (max_le ?_ ?_)
  · apply w673205.w256632 D w δ u hu.ne hu2 hu3
    show w (u (τ 0) / u (τ 2) ^ 2 * _) ≤ _
    rw [hτ, map_mul, map_div₀, map_pow, w342257]
    calc w (u 0) / n746359 w u ^ 2 * w _ ≤ w (u 0) / n746359 w u ^ 2 * (w 2 * w562578 D w δ u ^ 2) :=
          mul_le_mul_right hKx _
      _ = _ := by simp only [div_eq_mul_inv]; ac_rfl
  · apply w673205.w052677 D w δ u hu.ne hu2 hu3 (τ 1) (τ 2) w038255 w342257
    show w (2 * v407895 D (u (τ 0) / u (τ 1)) * v407895 D (u (τ 1) / u (τ 2)) / u (τ 3)) ≤ _
    rw [hτ, map_div₀, map_mul, map_mul, w000344, mul_assoc, mul_div_assoc]

theorem w312016 (hA : w851393) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : v090508 2 w δ) (hfr : w702175 w δ q)
    (hu2 : w (u 2) = n746359 w u) (hu3 : w (u 3) = n746359 w u) (τ : Equiv.Perm (Fin 4)) (hτ : τ 0 = 0)
    (w038255 : w (u (τ 1)) = n746359 w u) (w342257 : w (u (τ 2)) = n746359 w u) (w000344 : w (u (τ 3)) = n746359 w u) :
    v885041 w u (w430484 D δ q (u ∘ τ) - w430484 D δ q ((u ∘ τ) ∘ Equiv.swap 1 2)) ≤
      w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have w573381 : w897359 D (u ∘ τ) := w274894 D u hu τ
  have w867565 : n746359 w (u ∘ τ) = n746359 w u := w641135 w u τ
  have hom : ∀ i j, w (v407895 D ((u ∘ τ) i / (u ∘ τ) j)) ≤ w562578 D w δ u :=
    fun i j => w393108 D w δ u (τ i) (τ j)
  have w513829 := w673205.w046504 D w δ hap u hu.ne (w562578 D w δ u)
    (w393108 D w δ u) (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
    (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))
  have w677075 : w ((u ∘ τ) 3) = n746359 w (u ∘ τ) := by rw [w867565]; exact w000344
  have hR := w673205.w450441 hA.2.2.1 K F D (u ∘ τ) w573381 w δ q h2 hap hfr w677075 _ hom
    (w513829 (τ 1) (τ 2) (τ 3)).1 (w513829 (τ 0) (τ 2) (τ 3)).1 (w513829 (τ 1) (τ 0) (τ 3)).1
  rw [w867565] at hR
  rw [w673205.w059742 D δ q (u ∘ τ) w573381.eq w573381.ne]
  have w143865 : n746359 w u ≠ 0 := by rw [← hu2]; exact (Valuation.ne_zero_iff w).2 (hu.ne 2)
  refine (w289410 w u _ _).trans (max_le ?_ ?_)
  · apply w673205.w256632 D w δ u hu.ne hu2 hu3
    show w (u (τ 0) / (u (τ 1) ^ 2 * u (τ 2) ^ 2) * _) ≤ _
    rw [hτ, map_mul, map_div₀, map_mul, map_pow, map_pow, w038255, w342257]
    calc w (u 0) / (n746359 w u ^ 2 * n746359 w u ^ 2) * w _ ≤
          w (u 0) / (n746359 w u ^ 2 * n746359 w u ^ 2) * (w 2 * (n746359 w u * w562578 D w δ u) ^ 2) :=
          mul_le_mul_right hR _
      _ = _ := by
        rw [mul_pow]
        field_simp
  · apply w673205.w052677 D w δ u hu.ne hu2 hu3 (τ 3) (τ 2) (Or.inr w000344) w342257
    show w (2 * v407895 D (u (τ 0) / u (τ 3)) * v407895 D (u (τ 2) / u (τ 3)) / u (τ 1)) ≤ _
    rw [hτ, map_div₀, map_mul, map_mul, w038255, ← inv_div (u (τ 2)) (u (τ 3)), w864735,
      Valuation.map_neg, mul_assoc, mul_div_assoc]

theorem w065980 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (X Y : F) :
    v885041 w u (X + Y) ≤ max (v885041 w u X) (v885041 w u Y) := by
  have h := w289410 w u X (-Y)
  rw [sub_neg_eq_add] at h
  exact h.trans (max_le_max le_rfl (w417115 w u _ _ (by rw [Valuation.map_neg])))

theorem w235583 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 →
    σ = 1 ∨ σ = 1 * Equiv.swap 2 3 ∨ σ = 1 * Equiv.swap 1 2 ∨
      σ = 1 * Equiv.swap 2 3 * Equiv.swap 1 2 ∨ σ = 1 * Equiv.swap 1 2 * Equiv.swap 2 3 ∨
      σ = 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 1 2 := by
  decide

theorem w044434 : ∀ j : Fin 4, j ≠ 0 → j = 1 ∨ j = 2 ∨ j = 3 := by
  decide

theorem w471558 (hA : w851393) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : v090508 2 w δ) (hfr : w702175 w δ q)
    (hu1 : w (u 1) = n746359 w u) (hu2 : w (u 2) = n746359 w u) (hu3 : w (u 3) = n746359 w u)
    (σ : Equiv.Perm (Fin 4)) (hσ : σ 0 = 0) :
    v885041 w u (w430484 D δ q u - w430484 D δ q (u ∘ σ)) ≤ w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  have w619423 : ∀ τ : Equiv.Perm (Fin 4), τ 0 = 0 → ∀ i : Fin 4, i ≠ 0 → w (u (τ i)) = n746359 w u := by
    intro τ hτ i hi
    have h0 : τ i ≠ 0 := fun h => hi (τ.injective (h.trans hτ.symm))
    rcases w044434 _ h0 with h | h | h <;> rw [h]
    · exact hu1
    · exact hu2
    · exact hu3
  have ext : ∀ τ s : Equiv.Perm (Fin 4), τ 0 = 0 → (s = Equiv.swap 2 3 ∨ s = Equiv.swap 1 2) →
      v885041 w u (w430484 D δ q u - w430484 D δ q (u ∘ τ)) ≤ w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 →
      v885041 w u (w430484 D δ q u - w430484 D δ q (u ∘ ⇑(τ * s))) ≤ w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
    intro τ s hτ hs hP
    have e : w430484 D δ q u - w430484 D δ q (u ∘ ⇑(τ * s)) =
        (w430484 D δ q u - w430484 D δ q (u ∘ τ)) +
          (w430484 D δ q (u ∘ τ) - w430484 D δ q ((u ∘ τ) ∘ s)) := by
      rw [Equiv.Perm.coe_mul, ← Function.comp_assoc]
      ring
    rw [e]
    refine (w065980 w u _ _).trans (max_le hP ?_)
    rcases hs with rfl | rfl
    · exact w000790 hA D u hu w δ q h2 hap hfr hu2 hu3 τ hτ
        (Or.inr (w619423 τ hτ 1 (by decide))) (w619423 τ hτ 2 (by decide)) (w619423 τ hτ 3 (by decide))
    · exact w312016 hA D u hu w δ q h2 hap hfr hu2 hu3 τ hτ
        (w619423 τ hτ 1 (by decide)) (w619423 τ hτ 2 (by decide)) (w619423 τ hτ 3 (by decide))
  have w047994 : v885041 w u (w430484 D δ q u - w430484 D δ q (u ∘ ⇑(1 : Equiv.Perm (Fin 4)))) ≤
      w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
    have e1 : (u ∘ ⇑(1 : Equiv.Perm (Fin 4))) = u := rfl
    rw [e1, sub_self, w016002]
    exact zero_le
  have A1 := ext 1 (Equiv.swap 2 3) rfl (Or.inl rfl) w047994
  have A2 := ext 1 (Equiv.swap 1 2) rfl (Or.inr rfl) w047994
  have w800264 := ext _ (Equiv.swap 1 2) (by decide) (Or.inr rfl) A1
  have w029086 := ext _ (Equiv.swap 2 3) (by decide) (Or.inl rfl) A2
  have w771673 := ext _ (Equiv.swap 1 2) (by decide) (Or.inr rfl) w029086
  rcases w235583 σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact w047994
  · exact A1
  · exact A2
  · exact w800264
  · exact w029086
  · exact w771673

theorem w673205 : w851393 → v652425 → Val fun D u w δ q => ¬ w381277 D w u → w (u 0) < n746359 w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → w293445 D w δ q u E → w293445 D w δ q (u ∘ σ) E' →
      v885041 w u (E - E') ≤ w 2 ^ 49 * max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) ^ 14 := by
  refine w060555 ?_ ?_
  · intro hA _ K F _ _ _ _ _ D u hu w δ q h2 hap hfr _ _ h2u w619063
    exact w000790 hA D u hu w δ q h2 hap hfr h2u w619063 1 rfl (Or.inl rfl) h2u w619063
  · intro hA _ K F _ _ _ _ _ D u hu w δ q h2 hap hfr _ _ w794512 h2u w619063 σ hσ
    exact w471558 hA D u hu w δ q h2 hap hfr w794512 h2u w619063 σ hσ

theorem w360174 {F : Type} [Field F] (w : Valuation F Γ) (B : Γ) :
    ∀ (l : List F), (∀ y ∈ l, w y ≤ B) → w l.sum ≤ B
  | [], _ => by rw [List.sum_nil, Valuation.map_zero]; exact zero_le
  | y :: l, h => by
    rw [List.sum_cons]
    exact (Valuation.map_add w _ _).trans (max_le (h y (by simp))
      (w360174 w B l fun z hz => h z (by simp [hz])))

theorem w839035 {F : Type} [Field F] (w : Valuation F Γ) (B : Γ) {x : F}
    (l : List F) (hx : x = l.sum) (h : ∀ y ∈ l, w y ≤ B) : w x ≤ B := by
  rw [hx]
  exact w360174 w B l h

theorem w933126 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h : (algebraMap K F) 2 = 2 := map_ofNat _ 2
  rw [← h]
  exact (_root_.map_ne_zero _).mpr two_ne_zero

theorem w875502 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) : δ 0 = 0 := by
  have h := hap.mul 0 0
  simpa using h

theorem w901909 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [mul_one, one_mul, Valuation.map_one, Nat.cast_ofNat] at h
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h

theorem w909194 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hap.add 1 (-1)
  simp only [add_neg_cancel, Valuation.map_one, Valuation.map_neg, max_self, mul_one,
    Nat.cast_ofNat, w875502 w δ hap] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact (Valuation.map_sub w _ _).trans
    (max_le (by rwa [Valuation.map_neg]) (w901909 w δ hap))

theorem w486436 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (w767044 : h ≠ 0) :
    v407895 D (g * h) = v407895 D g + v407895 D h := by
  unfold v407895
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem w878060 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : v407895 D (-g) = v407895 D g := by
  unfold v407895
  rw [map_neg, neg_div_neg_eq]

theorem w364107 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    v407895 D (b / a) = -v407895 D (a / b) := by
  have h := w486436 D (div_ne_zero hb ha) (div_ne_zero ha hb)
  rw [show b / a * (a / b) = 1 by field_simp] at h
  have h1 : v407895 D (1 : F) = 0 := by simp [v407895]
  rw [h1] at h
  linear_combination -h

theorem w943115 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : w403562 D δ g h = -w403562 D δ h g := by
  unfold w403562 symbol
  ring

theorem w159665 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : w403562 D δ g g = 0 := by
  unfold w403562 symbol
  ring

theorem w088844 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (w767044 : h ≠ 0) (h2 : (2 : F) ≠ 0) :
    w403562 D δ (g * g') h - w403562 D δ g h - w403562 D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (2 * (g * g')) * v407895 D h := by
  unfold w403562 symbol v407895
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem w719656 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (h2 : (2 : F) ≠ 0) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0) (w767044 : h ≠ 0) :
    w (w403562 D δ (g * g') h - w403562 D δ g h - w403562 D δ g' h) ≤ w (v407895 D h) := by
  rw [w088844 D δ hg hg' w767044 h2, Valuation.map_mul, Valuation.map_div,
    Valuation.map_mul]
  have hm := hap.mul g g'
  simp only [Nat.cast_ofNat] at hm
  have hw : w 2 * w (g * g') ≠ 0 := by
    rw [← Valuation.map_mul]
    exact (Valuation.ne_zero_iff w).mpr (mul_ne_zero h2 (mul_ne_zero hg hg'))
  have hle : w (δ (g * g') - g * δ g' - g' * δ g) / (w 2 * w (g * g')) ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.mpr hw), one_mul, Valuation.map_mul]
    exact hm
  calc _ ≤ 1 * w (v407895 D h) := mul_le_mul' hle le_rfl
    _ = _ := one_mul _

theorem w294600 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : (2 : F) ≠ 0) {c h : F}
    (hc : w c = 1) (w058356 : D c = 0) (hδ : w (δ c) ≤ w 2) :
    w (w403562 D δ c h) ≤ w (v407895 D h) := by
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hc
    exact zero_ne_one hc
  by_cases w767044 : h = 0
  · subst w767044
    simp [w403562, symbol]
  have e : w403562 D δ c h = δ c / (2 * c) * v407895 D h := by
    unfold w403562 symbol v407895
    rw [w058356, mul_zero, sub_zero]
    field_simp
  rw [e, Valuation.map_mul, Valuation.map_div, Valuation.map_mul, hc, mul_one]
  have hw : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have hle : w (δ c) / w 2 ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.mpr hw), one_mul]
    exact hδ
  calc _ ≤ 1 * w (v407895 D h) := mul_le_mul' hle le_rfl
    _ = _ := one_mul _

theorem w956929 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : v489398 D δ q g h = v489398 D δ q h g := by
  unfold v489398
  rw [w943115 D δ g h]
  ring

theorem w875437 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hfr : w702175 w δ q) (g h : F) :
    w (v489398 D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hq : ∀ x : F, w (q x / x ^ 2) ≤ 1 := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr
      ((Valuation.ne_zero_iff w).mpr (pow_ne_zero 2 hx))), one_mul]
    simpa using hfr.bound x
  have hj : w (w403562 D δ g h) ≤ size D w δ g h := le_max_left _ _
  have w730512 : w (v407895 D g) ≤ size D w δ g h := (le_max_left _ _).trans (le_max_right _ _)
  have w638113 : w (v407895 D h) ≤ size D w δ g h := (le_max_right _ _).trans (le_max_right _ _)
  unfold v489398
  refine w839035 w _ [w403562 D δ g h ^ 2, q g / g ^ 2 * v407895 D h ^ 2,
    q h / h ^ 2 * v407895 D g ^ 2, v407895 D g * v407895 D h] (by simp only [List.sum_cons, List.sum_nil]; ring) ?_
  intro y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · rw [Valuation.map_pow]; exact pow_le_pow_left' hj 2
  · rw [Valuation.map_mul, Valuation.map_pow]
    calc _ ≤ 1 * size D w δ g h ^ 2 := mul_le_mul' (hq g) (pow_le_pow_left' w638113 2)
      _ = _ := one_mul _
  · rw [Valuation.map_mul, Valuation.map_pow]
    calc _ ≤ 1 * size D w δ g h ^ 2 := mul_le_mul' (hq h) (pow_le_pow_left' w730512 2)
      _ = _ := one_mul _
  · rw [Valuation.map_mul, sq]; exact mul_le_mul' w730512 w638113

theorem w091403 (hA : w851393) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ)
    (δ q : F → F) (h2 : w 2 < 1) (hap : v090508 2 w δ) (hfr : w702175 w δ q) {a b c : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (v489398 D δ q (-a / b) (-c / b) - v489398 D δ q (-a / c) (-b / c)) ≤
      w 2 * size D w δ (-a / c) (-b / c) ^ 2 := by
  have hL := hA.2.1 K F D u hu w δ q h2 hap hfr
  have ht : (2 : F) ≠ 0 := w933126 (K := K)
  set x := -a / c with hxd
  set y := -b / c with w590547
  set m := -c / b with w424745
  set Z := size D w δ x y with w512847
  have hx0 : x ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha) hc
  have hy0 : y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) hc
  have hm0 : m ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) hb
  have w430093 : -a / b = x * -m := by rw [hxd, w424745]; field_simp
  have w972661 : y * m = 1 := by rw [w590547, w424745]; field_simp
  have hn1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have w484229 : v407895 D (1 : F) = 0 := by simp [v407895]
  have w675268 : v407895 D (-1 : F) = 0 := by rw [w878060, w484229]
  have w343531 : v407895 D m = -v407895 D y := by
    have h := w486436 D hy0 hm0
    rw [w972661, w484229] at h
    linear_combination -h
  have w224943 : w (v407895 D x) ≤ Z := (le_max_left _ _).trans (le_max_right _ _)
  have w529526 : w (v407895 D y) ≤ Z := (le_max_right _ _).trans (le_max_right _ _)
  have hom : w (v407895 D m) ≤ Z := by rw [w343531, Valuation.map_neg]; exact w529526
  have w658766 : w (v407895 D (-m)) ≤ Z := by rw [w878060]; exact hom
  have w333658 : w (0 : F) ≤ Z := by rw [Valuation.map_zero]; exact zero_le
  have w378444 : w (w403562 D δ x y) ≤ Z := le_max_left _ _
  have w742935 : w (w403562 D δ y x) ≤ Z := by
    rw [w943115, Valuation.map_neg]; exact w378444
  have w110546 : D (1 : F) = 0 := Derivation.map_one_eq_zero D
  have w459076 : D (-1 : F) = 0 := by rw [map_neg, w110546, neg_zero]
  have hj1 : ∀ h : F, w (w403562 D δ 1 h) ≤ w (v407895 D h) := fun h =>
    w294600 D w δ ht (Valuation.map_one w) w110546 (w901909 w δ hap)
  have w418011 : ∀ h : F, w (w403562 D δ (-1) h) ≤ w (v407895 D h) := fun h =>
    w294600 D w δ ht (by rw [Valuation.map_neg, Valuation.map_one]) w459076
      (w909194 w δ hap)
  have w885787 : w (w403562 D δ (-m) m) ≤ Z := by
    have h := w719656 D w δ hap ht hn1 hm0 hm0
    rw [neg_one_mul, w159665, sub_zero] at h
    have e : w403562 D δ (-m) m = (w403562 D δ (-m) m - w403562 D δ (-1) m) + w403562 D δ (-1) m := by ring
    rw [e]
    exact (Valuation.map_add w _ _).trans (max_le (h.trans hom) ((w418011 m).trans hom))
  have w906363 : w (w403562 D δ x m) ≤ Z := by
    have h := w719656 D w δ hap ht hy0 hm0 hx0
    rw [w972661] at h
    rw [w943115, Valuation.map_neg]
    have e : w403562 D δ m x = w403562 D δ 1 x - w403562 D δ y x - (w403562 D δ 1 x - w403562 D δ y x - w403562 D δ m x) := by
      ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le ((Valuation.map_sub w _ _).trans
      (max_le ((hj1 x).trans w224943) w742935)) (h.trans w224943))
  have hs : ∀ {g h : F}, w (w403562 D δ g h) ≤ Z → w (v407895 D g) ≤ Z → w (v407895 D h) ≤ Z →
      size D w δ g h ≤ Z := fun h1 h2 h3 => max_le h1 (max_le h2 h3)
  have hsq : ∀ s t : Γ, s ≤ Z → t ≤ Z → w 2 * max s t ^ 2 ≤ w 2 * Z ^ 2 := fun s t hs ht =>
    mul_le_mul' le_rfl (pow_le_pow_left' (max_le hs ht) 2)
  have w896916 : ∀ s : Γ, s ≤ Z → w 2 * s ^ 2 ≤ w 2 * Z ^ 2 := fun s hs =>
    mul_le_mul' le_rfl (pow_le_pow_left' hs 2)
  have w889807 : size D w δ x m ≤ Z := hs w906363 w224943 hom
  have w269288 : size D w δ (-m) m ≤ Z := hs w885787 w658766 hom
  have w271844 : size D w δ (-1) m ≤ Z := hs ((w418011 m).trans hom) (by rw [w675268]; exact w333658) hom
  have w276720 : size D w δ m m ≤ Z := hs (by rw [w159665]; exact w333658) hom hom
  have w694328 : size D w δ y x ≤ Z := hs w742935 w529526 w224943
  have w392062 : size D w δ m x ≤ Z := hs (by rw [w943115, Valuation.map_neg]; exact w906363)
    hom w224943
  have w684245 : size D w δ 1 x ≤ Z := hs ((hj1 x).trans w224943) (by rw [w484229]; exact w333658) w224943
  have p1 := (hL x m (-m) hx0 hm0 (neg_ne_zero.mpr hm0)).1
  have p2 := (hL (-1) m m hn1 hm0 hm0).1
  have w042049 := (hL x m x hx0 hm0 hx0).2.1
  have w182631 := (hL x m x hx0 hm0 hx0).2.2.1
  have w734003 := (hL y x m hy0 hx0 hm0).1
  have w868376 := (hL 1 x 1 one_ne_zero hx0 one_ne_zero).1
  rw [neg_one_mul] at p2
  rw [w972661] at w734003
  rw [one_mul] at w868376
  have hxm := w956929 D δ q x m
  have hyx := w956929 D δ q y x
  have w503105 : w (2 : F) ≤ w 2 := le_rfl
  rw [w430093]
  refine w839035 w _
    [v489398 D δ q (x * -m) m - v489398 D δ q x m - v489398 D δ q (-m) m,
     v489398 D δ q (-m) m - v489398 D δ q (-1) m - v489398 D δ q m m,
     v489398 D δ q (-1) m - v407895 D m ^ 2, v489398 D δ q m m - v407895 D m ^ 2, 2 * v407895 D m ^ 2,
     -(v489398 D δ q 1 x - v489398 D δ q y x - v489398 D δ q m x),
     -(v489398 D δ q 1 x - v489398 D δ q 1 x - v489398 D δ q 1 x), -(2 * v489398 D δ q x y)]
    (by simp only [List.sum_cons, List.sum_nil]; linear_combination hxm - hyx) ?_
  intro t ht'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact p1.trans (hsq _ _ w889807 w269288)
  · exact p2.trans (hsq _ _ w271844 w276720)
  · exact w042049.trans (w896916 _ hom)
  · exact w182631.trans (w896916 _ hom)
  · rw [Valuation.map_mul, Valuation.map_pow]; exact w896916 _ hom
  · rw [Valuation.map_neg]; exact w734003.trans (hsq _ _ w694328 w392062)
  · rw [Valuation.map_neg]; exact w868376.trans (hsq _ _ w684245 w684245)
  · rw [Valuation.map_neg, Valuation.map_mul]
    exact mul_le_mul' le_rfl (w875437 D w δ q hfr x y)

theorem w664386 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (ht : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (w767044 : h ≠ 0) :
    w (w403562 D δ ((-1) * g) ((-1) * h)) ≤ max (w (w403562 D δ g h)) (max (w (v407895 D g)) (w (v407895 D h))) := by
  have hn1 : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have w240097 : (-1) * h ≠ 0 := mul_ne_zero hn1 w767044
  have w110546 : D (1 : F) = 0 := Derivation.map_one_eq_zero D
  have w459076 : D (-1 : F) = 0 := by rw [map_neg, w110546, neg_zero]
  have w418011 : ∀ k : F, w (w403562 D δ (-1) k) ≤ w (v407895 D k) := fun k =>
    w294600 D w δ ht (by rw [Valuation.map_neg, Valuation.map_one]) w459076
      (w909194 w δ hap)
  have w971419 : v407895 D ((-1) * h) = v407895 D h := by rw [neg_one_mul, w878060]
  have e1 := w719656 D w δ hap ht hn1 hg w240097
  have e2 := w719656 D w δ hap ht hn1 w767044 hg
  rw [w971419] at e1
  set M := max (w (w403562 D δ g h)) (max (w (v407895 D g)) (w (v407895 D h)))
  have w730512 : w (v407895 D g) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have w638113 : w (v407895 D h) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hj : w (w403562 D δ g h) ≤ M := le_max_left _ _
  have a1 := w943115 D δ g ((-1) * h)
  have a2 := w943115 D δ h g
  refine w839035 w M
    [w403562 D δ ((-1) * g) ((-1) * h) - w403562 D δ (-1) ((-1) * h) - w403562 D δ g ((-1) * h),
     w403562 D δ (-1) ((-1) * h),
     -(w403562 D δ ((-1) * h) g - w403562 D δ (-1) g - w403562 D δ h g), -w403562 D δ (-1) g, w403562 D δ g h]
    (by simp only [List.sum_cons, List.sum_nil]; linear_combination a1 - a2) ?_
  intro t ht'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl | rfl
  · exact e1.trans w638113
  · exact (w418011 _).trans (by rw [w971419]; exact w638113)
  · rw [Valuation.map_neg]; exact e2.trans w730512
  · rw [Valuation.map_neg]; exact (w418011 g).trans w730512
  · exact hj

theorem w226571 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (ht : (2 : F) ≠ 0) {g h k : F} (hg : g ≠ 0) (w767044 : h ≠ 0) (hk : k ≠ 0) (hgk : g * k = 1) :
    w (w403562 D δ g h) ≤ max (w (w403562 D δ k (h * k))) (max (w (v407895 D g)) (w (v407895 D h))) := by
  have w110546 : D (1 : F) = 0 := Derivation.map_one_eq_zero D
  have w484229 : v407895 D (1 : F) = 0 := by simp [v407895]
  have w484075 : v407895 D k = -v407895 D g := by
    have h := w486436 D hg hk
    rw [hgk, w484229] at h
    linear_combination -h
  have e1 := w719656 D w δ hap ht w767044 hk hk
  have e2 := w719656 D w δ hap ht hg hk w767044
  rw [w159665, sub_zero] at e1
  rw [hgk] at e2
  have hj1 : w (w403562 D δ 1 h) ≤ w (v407895 D h) :=
    w294600 D w δ ht (Valuation.map_one w) w110546 (w901909 w δ hap)
  set M := max (w (w403562 D δ k (h * k))) (max (w (v407895 D g)) (w (v407895 D h)))
  have w730512 : w (v407895 D g) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have w638113 : w (v407895 D h) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have w112801 : w (v407895 D k) ≤ M := by rw [w484075, Valuation.map_neg]; exact w730512
  have a1 := w943115 D δ k (h * k)
  have a2 := w943115 D δ k h
  refine w839035 w M
    [w403562 D δ 1 h, -(w403562 D δ 1 h - w403562 D δ g h - w403562 D δ k h),
     -(w403562 D δ (h * k) k - w403562 D δ h k), -w403562 D δ k (h * k)]
    (by simp only [List.sum_cons, List.sum_nil]; linear_combination a1 - a2) ?_
  intro t ht'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht'
  rcases ht' with rfl | rfl | rfl | rfl
  · exact hj1.trans w638113
  · rw [Valuation.map_neg]; exact e2.trans w638113
  · rw [Valuation.map_neg]; exact e1.trans w112801
  · rw [Valuation.map_neg]; exact le_max_left _ _

theorem w207424 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g h : F) :
    size D w δ g h = size D w δ h g := by
  unfold size
  rw [w943115 D δ g h, Valuation.map_neg, max_comm (w (v407895 D g))]

theorem w064741 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (w713276 : ∀ k, u k ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold w439130.w559789.pp
  rw [w364107 D (w713276 i) (w713276 j), Odd.neg_pow (by decide : Odd 7), mul_neg,
    Valuation.map_neg,
    mul_comm (u j) (u i)]

theorem w974067 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (w713276 : ∀ k, v k ≠ 0)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) (h : w623087 D w (v ∘ Equiv.swap 2 3)) : w623087 D w v := by
  obtain ⟨h1, h2, h3⟩ := h
  have e0 : (v ∘ Equiv.swap 2 3) 0 = v 0 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e1 : (v ∘ Equiv.swap 2 3) 1 = v 1 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have w694113 : (v ∘ Equiv.swap 2 3) 3 = v 2 := by simp
  rw [e0, e1] at h2 h3
  rw [w694113] at h3
  refine ⟨?_, h2, ?_⟩
  · have hn : o153732 D w (v ∘ Equiv.swap 2 3) = o153732 D w v := by
      unfold w439130.w559789.o153732
      rw [w210832, w210832]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide),
        w064741 D w v w713276 3 2]
    rw [← hn, ← w847387 D w v (Equiv.swap 2 3)]
    exact h1
  · have e : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hsum
    rw [e, Valuation.map_neg] at h3 ⊢
    by_contra hc
    have w205885 : w (v 2) ≠ w (v 3) := by
      intro h23
      rw [← h23] at hc
      exact hc h3
    rw [Valuation.map_add_of_distinct_val w w205885] at h3
    exact absurd (le_max_left _ _) (not_le.mpr h3)

theorem w067422 {a b c Z : Γ} (ha : a ^ 7 ≤ Z) (hb : b ^ 7 ≤ Z) (hc : c ^ 7 ≤ Z) :
    max a (max b c) ^ 7 ≤ Z := by
  have hmono : ∀ x y : Γ, x ^ 7 ≤ Z → y ^ 7 ≤ Z → max x y ^ 7 ≤ Z := fun x y hx hy => by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; exact hy
    · rw [max_eq_left h]; exact hx
  exact hmono _ _ ha (hmono _ _ hb hc)

theorem w504246 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F)
    (w713276 : ∀ k, v k ≠ 0) (hsum : v 0 + v 1 + v 2 + v 3 = 0) (h0 : w (v 0) = n746359 w v)
    (hN : ¬ w623087 D w v) (hn : o153732 D w v < f670928 D w v) :
    max (f670928 D w v * o153732 D w v) (max ((v081207 w v * f670928 D w v) ^ 2) (w648164 D w δ v ^ 2)) ^ 7 ≤
      w450672 D w δ v ∧ w (v 2) ≤ v081207 w v * n746359 w v ∧ w (v 3) ≤ v081207 w v * n746359 w v := by
  set N := n746359 w v with w070265
  set M := max (w (v 2)) (w (v 3)) with w588167
  have hw : ∀ k, w (v k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (w713276 k)
  have w595136 : N ≠ 0 := by rw [← h0]; exact hw 0
  have hM : M ≤ N := max_le (w046069 w v 2) (w046069 w v 3)
  have hmax : max (w (v 0)) (w (v 1)) = N := by rw [h0]; exact max_eq_left (w046069 w v 1)
  have w890153 : v081207 w v = M / N := by
    unfold w439130.w469703.v081207
    rw [hmax, min_eq_right hM]
  have w022454 : v081207 w v * N = M := by rw [w890153]; exact div_mul_cancel₀ M w595136
  have e : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hsum
  have w243587 : w (v 0 + v 1) = M := by
    apply le_antisymm
    · rw [e, Valuation.map_neg]; exact Valuation.map_add w _ _
    by_contra hlt
    push Not at hlt
    apply hN
    have w262220 : w (v 0 + v 1) < w (v 0) := by rw [h0]; exact lt_of_lt_of_le hlt hM
    have h1 : w (v 0 + v 1) < w (v 1) := by
      have w961853 : w (v 0) ≤ max (w (v 0 + v 1)) (w (v 1)) := by
        have := Valuation.map_sub w (v 0 + v 1) (v 1)
        rwa [add_sub_cancel_right] at this
      rcases le_max_iff.mp w961853 with h | h
      · exact absurd h (not_le.mpr w262220)
      · exact lt_of_lt_of_le w262220 h
    refine ⟨hn, h1, ?_⟩
    by_contra h3
    push Not at h3
    have h32 : w (v 3) < w (v 2) := by
      have w650860 : w (v 3) < M := lt_of_le_of_lt h3 hlt
      rcases le_total (w (v 2)) (w (v 3)) with h | h
      · rw [w588167, max_eq_right h] at w650860; exact absurd w650860 (lt_irrefl _)
      · exact lt_of_le_of_ne h (fun h' => by rw [w588167, h', max_self] at w650860; exact lt_irrefl _ w650860)
    have w002273 : w (v 2 + v 3) = M := by
      rw [Valuation.map_add_of_distinct_val w (ne_of_gt h32)]
    rw [e, Valuation.map_neg, w002273] at hlt
    exact lt_irrefl _ hlt
  have w646646 : M ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw 2)) (le_max_left _ _))
  have w863007 : v081207 w v ≠ 0 := by
    intro h
    rw [h, zero_mul] at w022454
    exact w646646 w022454.symm
  have hjs : w541482 D w δ v = w648164 D w δ v := by
    unfold w439130.w559789.w541482
    rw [if_neg hN, if_pos h0]
  refine ⟨w067422 ?_ ?_ ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · have w038255 : ((w (v 0 + v 1) / N) ^ 7 * f670928 D w v ^ 2 / v081207 w v ^ 5) ^ 7 =
        ((v081207 w v * f670928 D w v) ^ 2) ^ 7 := by
      congr 1
      rw [w243587, ← w890153, mul_pow, show v081207 w v ^ 7 = v081207 w v ^ 5 * v081207 w v ^ 2 by rw [← pow_add],
        mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero 5 w863007)]
    rw [← w038255]
    exact (le_max_right _ _).trans (le_max_left _ _)
  · rw [← pow_mul, ← hjs]
    exact (le_max_right _ _).trans (le_max_right _ _)
  · rw [w022454]; exact le_max_left _ _
  · rw [w022454]; exact le_max_right _ _

theorem w555347 (N p : Γ) : (N * N) ^ 2 * (p * N ^ 2) ^ 2 = p ^ 2 * N ^ 8 := by
  simp only [mul_pow, ← pow_mul, Nat.reduceMul]
  rw [show N ^ 8 = N ^ 2 * N ^ 2 * N ^ 4 by rw [← pow_add, ← pow_add]]
  simp only [mul_left_comm, mul_assoc]

theorem w868911 (N s e : Γ) :
    (N * (s * N)) ^ 2 * (e * N ^ 2) ^ 2 = (s * e) ^ 2 * N ^ 8 := by
  simp only [mul_pow, ← pow_mul, Nat.reduceMul]
  rw [show N ^ 8 = N ^ 2 * N ^ 2 * N ^ 4 by rw [← pow_add, ← pow_add]]
  simp only [mul_left_comm, mul_assoc]

theorem w066593 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (a b c d : Fin 4)
    (hP : ∏ i, v i = v c * v d * (v a * v b)) (w595136 : n746359 w v ≠ 0) :
    w (∏ i, v i) ^ 2 * w (v407895 D (v a / v b)) ^ 14 =
      (w (v c) * w (v d)) ^ 2 * (pp D w v a b * n746359 w v ^ 2) ^ 2 := by
  have hpp : pp D w v a b * n746359 w v ^ 2 = w (v a * v b * v407895 D (v a / v b) ^ 7) := by
    unfold w439130.w559789.pp
    exact div_mul_cancel₀ _ (pow_ne_zero 2 w595136)
  have e : (∏ i, v i) ^ 2 * v407895 D (v a / v b) ^ 14 =
      (v c * v d) ^ 2 * (v a * v b * v407895 D (v a / v b) ^ 7) ^ 2 := by
    rw [hP]; ring
  rw [hpp, ← Valuation.map_mul, ← Valuation.map_pow, ← Valuation.map_pow, ← Valuation.map_pow,
    ← Valuation.map_mul, ← Valuation.map_pow, ← Valuation.map_mul, e]

theorem w962427 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F)
    (w713276 : ∀ k, v k ≠ 0) (h2 : w (v 2) ≤ v081207 w v * n746359 w v) (h3 : w (v 3) ≤ v081207 w v * n746359 w v) :
    w (∏ i, v i) ^ 2 * max (w (w403562 D δ (v 1 / v 3) (v 2 / v 3))) (max (w (v407895 D (v 1 / v 2)))
      (max (w (v407895 D (v 1 / v 3))) (w (v407895 D (v 2 / v 3))))) ^ 14 ≤
      max (f670928 D w v * o153732 D w v) (max ((v081207 w v * f670928 D w v) ^ 2) (w648164 D w δ v ^ 2)) * n746359 w v ^ 8 := by
  set N := n746359 w v with w070265
  set T := max (f670928 D w v * o153732 D w v) (max ((v081207 w v * f670928 D w v) ^ 2) (w648164 D w δ v ^ 2))
  have w595136 : N ≠ 0 := by
    intro h
    have := w046069 w v 0
    rw [← w070265, h, le_zero_iff, Valuation.zero_iff] at this
    exact w713276 0 this
  have w974297 : ∀ k, w (v k) ≤ N := fun k => w046069 w v k
  have hep : ∀ a b, pp D w v a b ≤ f670928 D w v := fun a b => by
    unfold w439130.w559789.f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (a, b))
  have w857782 : f670928 D w v * o153732 D w v ≤ T := le_max_left _ _
  have w944431 : (v081207 w v * f670928 D w v) ^ 2 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have w828013 : w648164 D w δ v ^ 2 ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hP := Fin.prod_univ_four v
  have w513829 : w (∏ i, v i) ^ 2 * w (w403562 D δ (v 1 / v 3) (v 2 / v 3)) ^ 14 ≤ T * N ^ 8 := by
    have hjk : w648164 D w δ v * N ^ 4 = w ((∏ i, v i) * w403562 D δ (v 1 / v 3) (v 2 / v 3) ^ 7) := by
      unfold w439130.w559789.w648164
      exact div_mul_cancel₀ _ (pow_ne_zero 4 w595136)
    have e : w (∏ i, v i) ^ 2 * w (w403562 D δ (v 1 / v 3) (v 2 / v 3)) ^ 14 =
        w648164 D w δ v ^ 2 * N ^ 8 := by
      rw [show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul], ← mul_pow, hjk, Valuation.map_mul,
        Valuation.map_pow, mul_pow, ← pow_mul]
    rw [e]
    exact mul_le_mul' w828013 le_rfl
  have w703464 : w (∏ i, v i) ^ 2 * w (v407895 D (v 2 / v 3)) ^ 14 ≤ T * N ^ 8 := by
    rw [w066593 D w v 2 3 0 1 (by rw [hP]; ring) w595136]
    have hnn : pp D w v 2 3 ≤ o153732 D w v := le_max_right _ _
    calc _ ≤ (N * N) ^ 2 * (pp D w v 2 3 * N ^ 2) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (w974297 0) (w974297 1)) 2) le_rfl
      _ = pp D w v 2 3 ^ 2 * N ^ 8 := w555347 N _
      _ ≤ T * N ^ 8 := mul_le_mul' ((sq (pp D w v 2 3)).le.trans
          ((mul_le_mul' (hep 2 3) hnn).trans w857782)) le_rfl
  have w878935 : w (∏ i, v i) ^ 2 * w (v407895 D (v 1 / v 3)) ^ 14 ≤ T * N ^ 8 := by
    rw [w066593 D w v 1 3 0 2 (by rw [hP]; ring) w595136]
    calc _ ≤ (N * (v081207 w v * N)) ^ 2 * (f670928 D w v * N ^ 2) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (w974297 0) h2) 2)
            (pow_le_pow_left' (mul_le_mul' (hep 1 3) le_rfl) 2)
      _ = (v081207 w v * f670928 D w v) ^ 2 * N ^ 8 := w868911 N _ _
      _ ≤ T * N ^ 8 := mul_le_mul' w944431 le_rfl
  have w334786 : w (∏ i, v i) ^ 2 * w (v407895 D (v 1 / v 2)) ^ 14 ≤ T * N ^ 8 := by
    rw [w066593 D w v 1 2 0 3 (by rw [hP]; ring) w595136]
    calc _ ≤ (N * (v081207 w v * N)) ^ 2 * (f670928 D w v * N ^ 2) ^ 2 :=
          mul_le_mul' (pow_le_pow_left' (mul_le_mul' (w974297 0) h3) 2)
            (pow_le_pow_left' (mul_le_mul' (hep 1 2) le_rfl) 2)
      _ = (v081207 w v * f670928 D w v) ^ 2 * N ^ 8 := w868911 N _ _
      _ ≤ T * N ^ 8 := mul_le_mul' w944431 le_rfl
  rcases max_choice (w (v407895 D (v 1 / v 3))) (w (v407895 D (v 2 / v 3))) with h | h <;> rw [h] <;>
    rcases max_choice (w (v407895 D (v 1 / v 2))) _ with h' | h' <;> rw [h'] <;>
    rcases max_choice (w (w403562 D δ (v 1 / v 3) (v 2 / v 3))) _ with h'' | h'' <;> rw [h''] <;>
    assumption

theorem w224025 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (d : F)
    {Z w048350 T R : Γ} (w595136 : n746359 w u ≠ 0) (h0 : w (u 0) = n746359 w u) (hd : w d ≤ w 2 * Z ^ 2)
    (w512847 : Z ≤ w048350) (hG : w (∏ i, u i) ^ 2 * w048350 ^ 14 ≤ T * n746359 w u ^ 8) (hT : T ^ 7 ≤ R) :
    v885041 w u (d / u 0) ≤ w 2 ^ 49 * R := by
  have e : (∏ i, u i) ^ 2 * (d / u 0) ^ 7 / u 0 = (∏ i, u i) ^ 2 * d ^ 7 / u 0 ^ 8 := by ring
  unfold w439130.w559789.v885041
  rw [e, Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
    Valuation.map_pow, h0]
  have hX : w (∏ i, u i) ^ 2 * w d ^ 7 / n746359 w u ^ 8 ≤ w 2 ^ 7 * T := by
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 8 w595136))]
    calc w (∏ i, u i) ^ 2 * w d ^ 7 ≤ w (∏ i, u i) ^ 2 * (w 2 * w048350 ^ 2) ^ 7 :=
          mul_le_mul' le_rfl (pow_le_pow_left'
            (hd.trans (mul_le_mul' le_rfl (pow_le_pow_left' w512847 2))) 7)
      _ = w 2 ^ 7 * (w (∏ i, u i) ^ 2 * w048350 ^ 14) := by
          simp only [mul_pow, ← pow_mul, Nat.reduceMul]; exact mul_left_comm _ _ _
      _ ≤ w 2 ^ 7 * (T * n746359 w u ^ 8) := mul_le_mul' le_rfl hG
      _ = w 2 ^ 7 * T * n746359 w u ^ 8 := (mul_assoc _ _ _).symm
  calc (w (∏ i, u i) ^ 2 * w d ^ 7 / n746359 w u ^ 8) ^ 7 ≤ (w 2 ^ 7 * T) ^ 7 := pow_le_pow_left' hX 7
    _ = w 2 ^ 49 * T ^ 7 := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    _ ≤ w 2 ^ 49 * R := mul_le_mul' le_rfl hT

theorem w241626 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (ht : (2 : F) ≠ 0) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    size D w δ (-a / c) (-b / c) ≤
      max (w (w403562 D δ (a / c) (b / c))) (max (w (v407895 D (a / c))) (w (v407895 D (b / c)))) := by
  have w986238 : -a / c = (-1) * (a / c) := by ring
  have w779527 : -b / c = (-1) * (b / c) := by ring
  unfold size
  rw [w986238, w779527, neg_one_mul, neg_one_mul, w878060, w878060, ← neg_one_mul,
    ← neg_one_mul (b / c)]
  exact max_le (w664386 D w δ hap ht (div_ne_zero ha hc) (div_ne_zero hb hc))
    (max_le_max (le_refl _) (le_refl _) |>.trans (le_max_right _ _))

theorem w750451 : w851393 → v652425 → Val fun D u w δ q => ∀ i, o153732 D w (w694462 i u) < f670928 D w u →
    (∀ j, ¬ w623087 D w (w694462 j u)) → w (u 0) = n746359 w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → w293445 D w δ q u E → w293445 D w δ q (u ∘ σ) E' →
      v885041 w u (E - E') ≤ w 2 ^ 49 * w450672 D w δ (w694462 i u) := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ hE w745764
  have ht : (2 : F) ≠ 0 := w933126 (K := K)
  have w713276 : ∀ k, u k ≠ 0 := hu.ne
  have w595136 : n746359 w u ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (w713276 0)
  have w076856 : E = v674267 D δ q u / u 0 := by
    rcases hE with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact absurd (by rw [w944059]; exact hN) (hnn 0)
    · exact h
    · exact absurd h0 (ne_of_lt h)
  have hcases : ∀ τ : Equiv.Perm (Fin 4), τ 0 = 0 → τ = 1 ∨ τ = Equiv.swap 2 3 ∨
      τ = Equiv.swap 1 2 ∨ τ = Equiv.swap 1 2 * Equiv.swap 2 3 ∨ τ = Equiv.swap 1 3 ∨
      τ = Equiv.swap 1 3 * Equiv.swap 2 3 := by decide
  have w497699 : ∀ τ : Equiv.Perm (Fin 4),
      (u ∘ τ) 0 + (u ∘ τ) 1 + (u ∘ τ) 2 + (u ∘ τ) 3 = 0 := by
    intro τ
    have := (w274894 D u hu τ).eq
    rwa [Fin.sum_univ_four] at this
  have w344443 : ∀ τ : Equiv.Perm (Fin 4), ∀ k, (u ∘ τ) k ≠ 0 := fun τ k => w713276 (τ k)
  have t1 : w694462 1 u = u ∘ Equiv.swap 1 2 := rfl
  have t2 : w694462 2 u = u ∘ Equiv.swap 1 3 := rfl
  have w654005 : ¬ w623087 D w (u ∘ σ) := by
    have w221939 : ∀ τ : Equiv.Perm (Fin 4), ¬ w623087 D w (u ∘ τ) →
        ¬ w623087 D w (u ∘ ⇑(τ * Equiv.swap 2 3 : Equiv.Perm (Fin 4))) := by
      intro τ h hN
      have e : u ∘ ⇑(τ * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) = (u ∘ τ) ∘ Equiv.swap 2 3 := rfl
      rw [e] at hN
      exact h (w974067 D w (u ∘ τ) (w344443 τ) (w497699 τ) hN)
    have n0 : ¬ w623087 D w (u ∘ (1 : Equiv.Perm (Fin 4))) := by
      have := hnn 0
      rwa [w944059] at this
    have n1 : ¬ w623087 D w (u ∘ Equiv.swap 1 2) := by rw [← t1]; exact hnn 1
    have w570428 : ¬ w623087 D w (u ∘ Equiv.swap 1 3) := by rw [← t2]; exact hnn 2
    rcases hcases σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact n0
    · have := w221939 1 n0
      rwa [one_mul] at this
    · exact n1
    · exact w221939 _ n1
    · exact w570428
    · exact w221939 _ w570428
  have w904517 : (u ∘ σ) 0 = u 0 := by simp [hσ]
  have w014627 : E' = v674267 D δ q (u ∘ σ) / u 0 := by
    rcases w745764 with ⟨hN, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
    · exact absurd hN w654005
    · rw [h, w904517]
    · rw [w904517, w641135] at h
      exact absurd h0 (ne_of_lt h)
  have w971503 : w (v489398 D δ q (-u 1 / u 3) (-u 2 / u 3) - v489398 D δ q (-u 1 / u 2) (-u 3 / u 2)) ≤
      w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    rw [Valuation.map_sub_swap]
    exact w091403 hA D u hu w δ q h2 hap hfr (w713276 1) (w713276 2) (w713276 3)
  have w643057 : w (v489398 D δ q (-u 1 / u 3) (-u 2 / u 3) - v489398 D δ q (-u 2 / u 1) (-u 3 / u 1)) ≤
      w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    rw [Valuation.map_sub_swap, w956929 D δ q (-u 1 / u 3),
      w207424 D w δ (-u 1 / u 3)]
    exact w091403 hA D u hu w δ q h2 hap hfr (w713276 2) (w713276 1) (w713276 3)
  have w579418 : w (0 : F) ≤ w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    rw [Valuation.map_zero]; exact zero_le
  have hdiff : w (v674267 D δ q u - v674267 D δ q (u ∘ σ)) ≤
      w 2 * size D w δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 := by
    have w365541 : ∀ τ : Equiv.Perm (Fin 4), v674267 D δ q (u ∘ τ) =
        v489398 D δ q (-u (τ 1) / u (τ 3)) (-u (τ 2) / u (τ 3)) := fun τ => rfl
    have w382363 : v674267 D δ q u = v489398 D δ q (-u 1 / u 3) (-u 2 / u 3) := rfl
    rw [w365541 σ, w382363]
    rcases hcases σ hσ with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Equiv.Perm.one_apply, sub_self]; exact w579418
    · rw [show (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 1 by decide,
        show (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
        show (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 by decide]
      exact w971503
    · rw [show (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
        show (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
        show (Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 3 = 3 by decide,
        w956929 D δ q (-u 2 / u 3), sub_self]
      exact w579418
    · rw [show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 2 by decide,
        show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 by decide,
        show (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide]
      exact w643057
    · rw [show (Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
        show (Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 2 = 2 by decide,
        show (Equiv.swap 1 3 : Equiv.Perm (Fin 4)) 3 = 1 by decide,
        w956929 D δ q (-u 3 / u 1)]
      exact w643057
    · rw [show (Equiv.swap 1 3 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 3 by decide,
        show (Equiv.swap 1 3 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 1 by decide,
        show (Equiv.swap 1 3 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 by decide,
        w956929 D δ q (-u 3 / u 2)]
      exact w971503
  have hd' : E - E' = (v674267 D δ q u - v674267 D δ q (u ∘ σ)) / u 0 := by rw [w076856, w014627, sub_div]
  have w961853 : (w694462 i u) 0 = u 0 := by
    show u (Equiv.swap 1 i.succ 0) = u 0
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm]
  have w590860 : n746359 w (w694462 i u) = n746359 w u := w641135 w u _
  have w822471 : f670928 D w (w694462 i u) = f670928 D w u := w847387 D w u _
  have w728137 : ∏ k, (w694462 i u) k = ∏ k, u k := Equiv.prod_comp _ u
  have hz := w504246 D w δ (w694462 i u) (w344443 _) (w497699 _) (by rw [w961853, w590860]; exact h0)
    (hnn i) (by rw [w822471]; exact hi)
  have hG := w962427 D w δ (w694462 i u) (w344443 _) hz.2.1 hz.2.2
  rw [w728137, w590860] at hG
  rw [hd']
  refine w224025 w u _ w595136 h0 hdiff ?_ hG hz.1
  refine (w241626 D w δ hap ht (w713276 1) (w713276 2) (w713276 3)).trans ?_
  have key : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases key i with rfl | rfl | rfl
  · show _ ≤ max (w (w403562 D δ (u 1 / u 3) (u 2 / u 3))) (max (w (v407895 D (u 1 / u 2)))
      (max (w (v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3)))))
    exact max_le_max le_rfl (le_max_right _ _)
  · show _ ≤ max (w (w403562 D δ (u 2 / u 3) (u 1 / u 3))) (max (w (v407895 D (u 2 / u 1)))
      (max (w (v407895 D (u 2 / u 3))) (w (v407895 D (u 1 / u 3)))))
    rw [w943115 D δ (u 2 / u 3), Valuation.map_neg, max_comm (w (v407895 D (u 2 / u 3)))]
    exact max_le_max le_rfl (le_max_right _ _)
  · show _ ≤ max (w (w403562 D δ (u 3 / u 1) (u 2 / u 1))) (max (w (v407895 D (u 3 / u 2)))
      (max (w (v407895 D (u 3 / u 1))) (w (v407895 D (u 2 / u 1)))))
    have hk : u 1 / u 3 * (u 3 / u 1) = 1 := by
      rw [div_mul_div_comm, mul_comm (u 3) (u 1), div_self (mul_ne_zero (w713276 1) (w713276 3))]
    have hhk : u 2 / u 3 * (u 3 / u 1) = u 2 / u 1 := by
      rw [div_mul_div_comm, mul_comm (u 3) (u 1), mul_div_mul_right _ _ (w713276 3)]
    have hj := w226571 D w δ hap ht (div_ne_zero (w713276 1) (w713276 3))
      (div_ne_zero (w713276 2) (w713276 3)) (div_ne_zero (w713276 3) (w713276 1)) hk
    rw [hhk] at hj
    have w955852 : w (v407895 D (u 1 / u 3)) = w (v407895 D (u 3 / u 1)) := by
      rw [w364107 D (w713276 1) (w713276 3), Valuation.map_neg]
    have w419661 : w (v407895 D (u 2 / u 3)) ≤ max (w (v407895 D (u 2 / u 1))) (w (v407895 D (u 3 / u 1))) := by
      have e := w486436 D (div_ne_zero (w713276 2) (w713276 1)) (div_ne_zero (w713276 1) (w713276 3))
      rw [show u 2 / u 1 * (u 1 / u 3) = u 2 / u 3 by
        rw [div_mul_div_comm, mul_comm (u 2) (u 1), mul_div_mul_left _ _ (w713276 1)]] at e
      rw [e, ← w955852]
      exact Valuation.map_add w _ _
    set w048350 := max (w (w403562 D δ (u 3 / u 1) (u 2 / u 1))) (max (w (v407895 D (u 3 / u 2)))
      (max (w (v407895 D (u 3 / u 1))) (w (v407895 D (u 2 / u 1)))))
    have w513829 : w (w403562 D δ (u 3 / u 1) (u 2 / u 1)) ≤ w048350 := le_max_left _ _
    have h31 : w (v407895 D (u 3 / u 1)) ≤ w048350 :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h21 : w (v407895 D (u 2 / u 1)) ≤ w048350 :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have h13 : w (v407895 D (u 1 / u 3)) ≤ w048350 := w955852 ▸ h31
    have h23 : w (v407895 D (u 2 / u 3)) ≤ w048350 := w419661.trans (max_le h21 h31)
    exact max_le (hj.trans (max_le w513829 (max_le h13 h23))) (max_le h13 h23)


theorem w423579 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) :
    v407895 D (a / c) = D a / a - D c / c := by
  unfold v407895
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem w888038 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a b c d : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hs : a + b + c + d = 0) (hD : D a + D b + D c + D d = 0) :
    (a + b) * v407895 D (a / c) = b * v407895 D (a / b) - d * v407895 D (d / c) := by
  rw [w423579 D ha hc, w423579 D ha hb, w423579 D hd hc]
  field_simp
  linear_combination (a * c) * hD - (a * D c) * hs

theorem w101387 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b c d : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hs : a + b + c + d = 0) (hab : a + b ≠ 0) (M : Γ)
    (hM : w (a + b) = M) (haM : w a ≤ M) (w774095 : w b ≤ M) (hcM : w c ≤ M) (w944241 : w d ≤ M) :
    w (a * c * v407895 D (a / c) ^ 7) ≤
      max (w (a * b * v407895 D (a / b) ^ 7)) (w (c * d * v407895 D (c / d) ^ 7)) := by
  have hD : D a + D b + D c + D d = 0 := by
    rw [← map_add, ← map_add, ← map_add, hs, map_zero]
  have w759487 := congrArg w (w888038 D ha hb hc hd hs hD)
  have w646646 : 0 < M := by rw [← hM]; exact zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hab)
  have key : M * w (v407895 D (a / c)) ≤ max (w b * w (v407895 D (a / b))) (w d * w (v407895 D (d / c))) := by
    rw [← hM, ← Valuation.map_mul, w759487, ← Valuation.map_mul, ← Valuation.map_mul]
    exact Valuation.map_sub _ _ _
  have w512847 : w (v407895 D (c / d)) = w (v407895 D (d / c)) := by
    rw [w423579 D hc hd, w423579 D hd hc, ← Valuation.map_neg]
    congr 1
    ring
  have e : ∀ x y z : F, w (x * y * z ^ 7) = w x * w y * w z ^ 7 := fun x y z => by
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
  rw [e, e, e, w512847]
  refine le_of_mul_le_mul_right (a := M ^ 7) ?_ (pow_pos w646646 7)
  rcases le_max_iff.1 key with h | h
  · calc w a * w c * w (v407895 D (a / c)) ^ 7 * M ^ 7
          = w a * w c * (M * w (v407895 D (a / c))) ^ 7 := by
            rw [mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w a * w c * (w b * w (v407895 D (a / b))) ^ 7 := by gcongr
      _ = w a * w b * w (v407895 D (a / b)) ^ 7 * (w c * w b ^ 6) := by
            rw [mul_pow, pow_succ' (w b) 6]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w a * w b * w (v407895 D (a / b)) ^ 7 * (M * M ^ 6) := by gcongr
      _ ≤ max (w a * w b * w (v407895 D (a / b)) ^ 7) (w c * w d * w (v407895 D (d / c)) ^ 7) * M ^ 7 := by
        rw [← pow_succ']
        gcongr
        exact le_max_left _ _
  · calc w a * w c * w (v407895 D (a / c)) ^ 7 * M ^ 7
          = w a * w c * (M * w (v407895 D (a / c))) ^ 7 := by
            rw [mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w a * w c * (w d * w (v407895 D (d / c))) ^ 7 := by gcongr
      _ = w c * w d * w (v407895 D (d / c)) ^ 7 * (w a * w d ^ 6) := by
            rw [mul_pow, pow_succ' (w d) 6]; simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ w c * w d * w (v407895 D (d / c)) ^ 7 * (M * M ^ 6) := by gcongr
      _ ≤ max (w a * w b * w (v407895 D (a / b)) ^ 7) (w c * w d * w (v407895 D (d / c)) ^ 7) * M ^ 7 := by
        rw [← pow_succ']
        gcongr
        exact le_max_right _ _

theorem w977133 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    w (b * a * v407895 D (b / a) ^ 7) = w (a * b * v407895 D (a / b) ^ 7) := by
  have h : b * a * v407895 D (b / a) ^ 7 = -(a * b * v407895 D (a / b) ^ 7) := by
    rw [w423579 D hb ha, w423579 D ha hb]
    ring
  rw [h, Valuation.map_neg]

theorem w508946 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (w573381 : ∀ i, v i ≠ 0)
    (i j : Fin 4) : pp D w v j i = pp D w v i j := by
  unfold w439130.w559789.pp
  rw [w977133 D w (w573381 i) (w573381 j)]

theorem w112534 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (w573381 : ∀ i, v i ≠ 0)
    (i : Fin 4) : pp D w v i i = 0 := by
  unfold w439130.w559789.pp v407895
  simp [div_self (w573381 i)]

theorem w840144 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (w573381 : w897359 D v)
    (hM : w (v 0 + v 1) = n746359 w v) : f670928 D w v ≤ o153732 D w v := by
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by rw [← w573381.eq, Fin.sum_univ_four]
  have hM' : w (v 2 + v 3) = n746359 w v := by
    rw [show v 2 + v 3 = -(v 0 + v 1) by linear_combination hs, Valuation.map_neg, hM]
  have hle := w046069 w v
  have w713276 := w573381.ne
  have cr : ∀ a b c d : Fin 4, v a + v b + v c + v d = 0 → v a + v b ≠ 0 →
      w (v a + v b) = n746359 w v → pp D w v a c ≤ max (pp D w v a b) (pp D w v c d) := by
    intro a b c d hs' hab w384687
    unfold w439130.w559789.pp
    have := w101387 D w (w713276 a) (w713276 b) (w713276 c) (w713276 d) hs' hab _ w384687
      (hle a) (hle b) (hle c) (hle d)
    have w269440 : ∀ x y n : Γ, x ≤ y → x / n ≤ y / n := fun x y n h => by
      rw [div_eq_mul_inv, div_eq_mul_inv]; gcongr
    rcases le_max_iff.1 this with h | h
    · exact le_max_of_le_left (w269440 _ _ _ h)
    · exact le_max_of_le_right (w269440 _ _ _ h)
  have w248954 : pp D w v 0 1 ≤ o153732 D w v := le_max_left _ _
  have w959590 : pp D w v 2 3 ≤ o153732 D w v := le_max_right _ _
  have w109661 : pp D w v 1 0 ≤ o153732 D w v := (w508946 D w v w713276 0 1).le.trans w248954
  have w983546 : pp D w v 3 2 ≤ o153732 D w v := (w508946 D w v w713276 2 3).le.trans w959590
  have w191182 : v 0 + v 1 ≠ 0 := w573381.off 0 1 (by decide)
  have w344252 : v 1 + v 0 ≠ 0 := w573381.off 1 0 (by decide)
  have w419661 : v 2 + v 3 ≠ 0 := w573381.off 2 3 (by decide)
  have w097164 : v 3 + v 2 ≠ 0 := w573381.off 3 2 (by decide)
  have w745251 : w (v 1 + v 0) = n746359 w v := by rw [add_comm]; exact hM
  have w676341 : w (v 3 + v 2) = n746359 w v := by rw [add_comm]; exact hM'
  unfold w439130.w559789.f670928
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j
  all_goals first
    | exact (le_of_eq (w112534 D w v w713276 _)).trans zero_le
    | exact w248954 | exact w109661 | exact w959590 | exact w983546
    | exact (cr 0 1 2 3 (by linear_combination hs) w191182 hM).trans (max_le w248954 w959590)
    | exact (cr 0 1 3 2 (by linear_combination hs) w191182 hM).trans (max_le w248954 w983546)
    | exact (cr 1 0 2 3 (by linear_combination hs) w344252 w745251).trans (max_le w109661 w959590)
    | exact (cr 1 0 3 2 (by linear_combination hs) w344252 w745251).trans (max_le w109661 w983546)
    | exact (cr 2 3 0 1 (by linear_combination hs) w419661 hM').trans (max_le w959590 w248954)
    | exact (cr 2 3 1 0 (by linear_combination hs) w419661 hM').trans (max_le w959590 w109661)
    | exact (cr 3 2 0 1 (by linear_combination hs) w097164 w676341).trans (max_le w983546 w248954)
    | exact (cr 3 2 1 0 (by linear_combination hs) w097164 w676341).trans (max_le w983546 w109661)

theorem w538697 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 0 → σ = 1 ∨ σ = Equiv.swap 2 3 ∨
    ((σ 1 = 2 ∨ σ 1 = 3) ∧ (σ 2 = 1 ∨ σ 3 = 1)) := by
  decide

namespace w770290

theorem w205768 {F : Type} [Field F] (w : Valuation F Γ) (x y c : F) (hc : c ≠ 0)
    (h : w (x * c) ≤ w (y * c)) : w x ≤ w y := by
  rw [map_mul, map_mul] at h
  exact (mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc))).1 h

theorem w397394 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (h2 : (2 : F) ≠ 0) :
    (∀ g h, w403562 D δ h g = -w403562 D δ g h) ∧ (∀ g, w403562 D δ g g = 0) ∧
    (∀ g g' h, g ≠ 0 → g' ≠ 0 → h ≠ 0 →
      w (w403562 D δ (g * g') h - w403562 D δ g h - w403562 D δ g' h) ≤ w (v407895 D h)) ∧
    (∀ h, h ≠ 0 → w (w403562 D δ (-1) h) ≤ w (v407895 D h)) ∧
    (∀ g h, g ≠ 0 → h ≠ 0 → w g ≤ 1 →
      w ((1 + g) * w403562 D δ (1 + g) h - g * w403562 D δ g h) ≤ w (v407895 D h)) := by
  obtain ⟨w081924, hmul, -⟩ := hap
  simp only [Nat.cast_ofNat] at w081924 hmul
  have h0 : δ 0 = 0 := by
    have := w081924 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub, Valuation.map_neg,
      le_zero_iff, Valuation.zero_iff] at this
    exact this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by rw [add_neg_cancel, h0]; ring
    rw [e]
    refine Valuation.map_sub_le _ ?_ h1
    rw [Valuation.map_neg]
    refine (w081924 1 (-1)).trans ?_
    simp [Valuation.map_neg]
  have hneg : ∀ h, h ≠ 0 → w (w403562 D δ (-1) h) ≤ w (v407895 D h) := by
    intro h hh
    refine w205768 w _ _ 2 h2 ?_
    have e : w403562 D δ (-1) h * 2 = -δ (-1) * v407895 D h := by
      simp only [w403562, symbol, v407895, Derivation.map_neg, Derivation.map_one_eq_zero, neg_zero]
      field_simp
      ring
    rw [e, map_mul, map_mul, Valuation.map_neg, mul_comm (w (v407895 D h))]
    exact mul_le_mul' hm1 le_rfl
  refine ⟨fun g h => ?_, fun g => ?_, fun g g' h hg hg' hh => ?_, hneg, fun g h hg hh hw => ?_⟩
  · simp only [w403562, symbol]
    ring
  · simp [w403562, symbol]
  · refine w205768 w _ _ (2 * (g * g')) (mul_ne_zero h2 (mul_ne_zero hg hg')) ?_
    have e : (w403562 D δ (g * g') h - w403562 D δ g h - w403562 D δ g' h) * (2 * (g * g')) =
        v407895 D h * (δ (g * g') - g * δ g' - g' * δ g) := by
      simp only [w403562, symbol, v407895, Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e, map_mul, map_mul]
    refine mul_le_mul' le_rfl ?_
    rw [map_mul, map_mul]
    exact hmul g g'
  · by_cases hg1 : 1 + g = 0
    · have eg : g = -1 := by linear_combination hg1
      rw [hg1, zero_mul, zero_sub, eg, neg_one_mul, neg_neg]
      exact hneg h hh
    · refine w205768 w _ _ 2 h2 ?_
      have e : ((1 + g) * w403562 D δ (1 + g) h - g * w403562 D δ g h) * 2 =
          (δ (1 + g) - δ g) * v407895 D h := by
        simp only [w403562, symbol, v407895, Derivation.map_add, Derivation.map_one_eq_zero, zero_add]
        field_simp
        ring
      rw [e, map_mul, map_mul, mul_comm (w (v407895 D h))]
      refine mul_le_mul' ?_ le_rfl
      have e2 : δ (1 + g) - δ g = (δ (1 + g) - δ 1 - δ g) + δ 1 := by ring
      rw [e2]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ h1)
      refine (w081924 1 g).trans ?_
      rw [map_one, max_eq_left hw, mul_one]

theorem w198465 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (h2 : (2 : F) ≠ 0) (g h k : F)
    (hh : h ≠ 0) (hk : k ≠ 0) (hhk : h + k ≠ 0) :
    w ((h + k) * w403562 D δ (h + k) g - h * w403562 D δ h g - k * w403562 D δ k g) ≤
      max (w h) (w k) * w (v407895 D g) := by
  obtain ⟨w081924, -, -⟩ := hap
  simp only [Nat.cast_ofNat] at w081924
  by_cases hg : g = 0
  · subst hg
    simp [w403562, symbol, v407895]
  have e : ((h + k) * w403562 D δ (h + k) g - h * w403562 D δ h g - k * w403562 D δ k g) * 2 =
      (δ (h + k) - δ h - δ k) * v407895 D g := by
    simp only [w403562, symbol, v407895, Derivation.map_add]
    field_simp
    ring
  refine (mul_le_mul_iff_of_pos_right (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 h2))).1 ?_
  rw [← map_mul, e, map_mul]
  calc w (δ (h + k) - δ h - δ k) * w (v407895 D g) ≤ w 2 * max (w h) (w k) * w (v407895 D g) :=
        mul_le_mul' (w081924 h k) le_rfl
    _ = max (w h) (w k) * w (v407895 D g) * w 2 := by
        rw [mul_comm (w 2), mul_assoc, mul_assoc, mul_comm (w 2)]

theorem w387980 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (h2 : (2 : F) ≠ 0) :
    (∀ h, h ≠ 0 → w (w403562 D δ 1 h) ≤ w (v407895 D h)) ∧
    (∀ g h, g ≠ 0 → h ≠ 0 → w (w403562 D δ g⁻¹ h + w403562 D δ g h) ≤ w (v407895 D h)) ∧
    (∀ x y, x ≠ 0 → y ≠ 0 →
      w (w403562 D δ x y - w403562 D δ (1 / y) (x / y)) ≤ max (w (v407895 D x)) (w (v407895 D y))) := by
  obtain ⟨hanti, w547274, hmul, -, -⟩ := w397394 D w δ hap h2
  obtain ⟨-, hmul', -⟩ := hap
  simp only [Nat.cast_ofNat] at hmul'
  have h1 : w (δ 1) ≤ w 2 := by
    have := hmul' 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg] at this
    exact this
  have c1 : ∀ h, h ≠ 0 → w (w403562 D δ 1 h) ≤ w (v407895 D h) := by
    intro h hh
    refine w205768 w _ _ 2 h2 ?_
    have e : w403562 D δ 1 h * 2 = δ 1 * v407895 D h := by
      simp only [w403562, symbol, v407895, Derivation.map_one_eq_zero]
      field_simp
      ring
    rw [e, map_mul, map_mul, mul_comm (w (v407895 D h))]
    exact mul_le_mul' h1 le_rfl
  have c2 : ∀ g h, g ≠ 0 → h ≠ 0 → w (w403562 D δ g⁻¹ h + w403562 D δ g h) ≤ w (v407895 D h) := by
    intro g h hg hh
    have hm := hmul g g⁻¹ h hg (inv_ne_zero hg) hh
    rw [mul_inv_cancel₀ hg] at hm
    have e : w403562 D δ g⁻¹ h + w403562 D δ g h =
        w403562 D δ 1 h - (w403562 D δ 1 h - w403562 D δ g h - w403562 D δ g⁻¹ h) := by ring
    rw [e]
    exact Valuation.map_sub_le _ (c1 h hh) hm
  have w020332 : ∀ y, y ≠ 0 → w (v407895 D y⁻¹) = w (v407895 D y) := by
    intro y hy
    have e := w423579 D (one_ne_zero : (1 : F) ≠ 0) hy
    rw [one_div, Derivation.map_one_eq_zero, zero_div, zero_sub] at e
    rw [e, Valuation.map_neg]
    rfl
  refine ⟨c1, c2, fun x y hx hy => ?_⟩
  have hyi : y⁻¹ ≠ 0 := inv_ne_zero hy
  have hA := hmul x y⁻¹ y⁻¹ hx hyi hyi
  rw [w020332 y hy] at hA
  have hB := c2 y x hy hx
  have e : w403562 D δ x y - w403562 D δ (1 / y) (x / y) =
      (w403562 D δ (x * y⁻¹) y⁻¹ - w403562 D δ x y⁻¹ - w403562 D δ y⁻¹ y⁻¹) - (w403562 D δ y⁻¹ x + w403562 D δ y x) := by
    rw [one_div, div_eq_mul_inv]
    linear_combination (-1 : F) * hanti (x * y⁻¹) y⁻¹ + hanti y⁻¹ x + hanti x y + w547274 y⁻¹
  rw [e]
  exact Valuation.map_sub_le _ (hA.trans (le_max_right _ _)) (hB.trans (le_max_left _ _))

theorem w816406 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : w403562 D δ h g = -w403562 D δ g h := by
  simp only [w403562, symbol]
  rw [mul_comm h g]
  ring

theorem w563800 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : v407895 D g⁻¹ = -v407895 D g := by
  simp only [v407895]
  rw [D.leibniz_inv, smul_eq_mul]
  field_simp

theorem w248939 (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
  rwa [map_ofNat, map_zero] at h

theorem w458031 {F : Type} [Field F] (w : Valuation F Γ) (δ q : F → F)
    (hfr : w702175 w δ q) (g x : F) (hg : g ≠ 0) : w (q g / g ^ 2 * x) ≤ w x := by
  rw [map_mul, map_div₀, map_pow]
  have hpos : (0 : Γ) < w g ^ 2 := pow_pos ((Valuation.pos_iff w).2 hg) 2
  have h1 : w (q g) / w g ^ 2 ≤ 1 := div_le_one_of_le₀ (hfr.bound g) (le_of_lt hpos)
  calc w (q g) / w g ^ 2 * w x ≤ 1 * w x := mul_le_mul' h1 le_rfl
    _ = w x := one_mul _

theorem w965704 : v602443 → Val fun {_ F} _ _ _ D _ w δ q =>
    (∀ g h : F, v489398 D δ q g h = v489398 D δ q h g) ∧
    (∀ g h : F, g ≠ 0 → h ≠ 0 → w (v489398 D δ q g h) ≤ size D w δ g h ^ 2) ∧
    (∀ h : F, h ≠ 0 → w (v489398 D δ q 1 h) ≤ w 2 * w (v407895 D h) ^ 2) ∧
    (∀ g h : F, g ≠ 0 → h ≠ 0 →
      w (v489398 D δ q g⁻¹ h + v489398 D δ q g h) ≤ w 2 * size D w δ g h ^ 2) := by
  intro hL K F _ _ _ _ _ D u hu w δ q w503105 hap hfr
  have h2 : (2 : F) ≠ 0 := w248939 K F
  obtain ⟨hA1, hA2, -⟩ := w387980 D w δ hap h2
  have w451795 := hL K F D u hu w δ q w503105 hap hfr
  have hom1 : v407895 D (1 : F) = 0 := by simp [v407895]
  have hsq : ∀ a b : Γ, a ≤ b → a ^ 2 ≤ b ^ 2 := fun a b hab => by
    rw [sq, sq]
    exact mul_le_mul' hab hab
  have w313712 : ∀ h : F, h ≠ 0 → w (v489398 D δ q 1 h) ≤ w 2 * w (v407895 D h) ^ 2 := by
    intro h hh
    have hs : size D w δ 1 h ≤ w (v407895 D h) := by
      unfold size
      refine max_le (hA1 h hh) (max_le ?_ le_rfl)
      rw [hom1, map_zero]
      exact zero_le
    obtain ⟨hl, -⟩ := w451795 1 h 1 one_ne_zero hh one_ne_zero
    rw [mul_one, max_self] at hl
    have e : v489398 D δ q 1 h - v489398 D δ q 1 h - v489398 D δ q 1 h = -v489398 D δ q 1 h := by ring
    rw [e, Valuation.map_neg] at hl
    exact hl.trans (mul_le_mul' le_rfl (hsq _ _ hs))
  refine ⟨?_, ?_, w313712, ?_⟩
  · intro g h
    simp only [v489398]
    rw [w816406 D δ g h]
    ring
  · intro g h hg hh
    have hj : w (w403562 D δ g h) ≤ size D w δ g h := le_max_left _ _
    have hg' : w (v407895 D g) ≤ size D w δ g h := (le_max_left _ _).trans (le_max_right _ _)
    have hh' : w (v407895 D h) ≤ size D w δ g h := (le_max_right _ _).trans (le_max_right _ _)
    unfold v489398
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
    · rw [map_pow]
      exact hsq _ _ hj
    · refine (w458031 w δ q hfr g _ hg).trans ?_
      rw [map_pow]
      exact hsq _ _ hh'
    · refine (w458031 w δ q hfr h _ hh).trans ?_
      rw [map_pow]
      exact hsq _ _ hg'
    · rw [map_mul, sq]
      exact mul_le_mul' hg' hh'
  · intro g h hg hh
    have hh' : w (v407895 D h) ≤ size D w δ g h := (le_max_right _ _).trans (le_max_right _ _)
    have w240261 : size D w δ g⁻¹ h ≤ size D w δ g h := by
      unfold size
      refine max_le ?_ (max_le ?_ (le_max_right _ _ |>.trans (le_max_right _ _)))
      · have e : w403562 D δ g⁻¹ h = (w403562 D δ g⁻¹ h + w403562 D δ g h) - w403562 D δ g h := by ring
        rw [e]
        exact Valuation.map_sub_le w ((hA2 g h hg hh).trans
          ((le_max_right _ _).trans (le_max_right _ _))) (le_max_left _ _)
      · rw [w563800 D g hg, Valuation.map_neg]
        exact (le_max_left _ _).trans (le_max_right _ _)
    obtain ⟨hl, -⟩ := w451795 g h g⁻¹ hg hh (inv_ne_zero hg)
    rw [mul_inv_cancel₀ hg, max_eq_left w240261] at hl
    have e : v489398 D δ q g⁻¹ h + v489398 D δ q g h =
        v489398 D δ q 1 h - (v489398 D δ q 1 h - v489398 D δ q g h - v489398 D δ q g⁻¹ h) := by ring
    rw [e]
    exact Valuation.map_sub_le w
      ((w313712 h hh).trans (mul_le_mul' le_rfl (hsq _ _ hh'))) hl

theorem w722667 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (h2 : (2 : F) ≠ 0) (x y : F)
    (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : w x < 1) (hy1 : w y < 1)
    (hb : w (x + y) = max (w x) (w y)) :
    x + y ≠ 0 ∧ 1 + (x + y) ≠ 0 ∧ w (1 + (x + y)) = 1 ∧
    w (v407895 D (x + y)) ≤ max (w (w403562 D δ x y)) (max (w (v407895 D x)) (w (v407895 D y))) ∧
    w (v407895 D (1 + (x + y))) ≤ max (w (w403562 D δ x y)) (max (w (v407895 D x)) (w (v407895 D y))) ∧
    w (w403562 D δ x (x + y)) ≤ max (w (w403562 D δ x y)) (max (w (v407895 D x)) (w (v407895 D y))) ∧
    w (w403562 D δ y (x + y)) ≤ max (w (w403562 D δ x y)) (max (w (v407895 D x)) (w (v407895 D y))) ∧
    w (w403562 D δ x (1 + (x + y))) ≤ max (w (w403562 D δ x y)) (max (w (v407895 D x)) (w (v407895 D y))) ∧
    w (w403562 D δ y (1 + (x + y))) ≤ max (w (w403562 D δ x y)) (max (w (v407895 D x)) (w (v407895 D y))) := by
  obtain ⟨w789970, w547274, -, -, hshift⟩ := w397394 D w δ hap h2
  have w493926 : w (w403562 D δ x y) ≤ max (w (w403562 D δ x y)) (max (w (v407895 D x)) (w (v407895 D y))) :=
    le_max_left _ _
  have w755455 : w (v407895 D x) ≤ max (w (w403562 D δ x y)) (max (w (v407895 D x)) (w (v407895 D y))) :=
    le_max_of_le_right (le_max_left _ _)
  have w167360 : w (v407895 D y) ≤ max (w (w403562 D δ x y)) (max (w (v407895 D x)) (w (v407895 D y))) :=
    le_max_of_le_right (le_max_right _ _)
  generalize max (w (w403562 D δ x y)) (max (w (v407895 D x)) (w (v407895 D y))) = M at w493926 w755455 w167360 ⊢
  have hxpos : 0 < w x := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hx)
  have w743982 : 0 < w (x + y) := by rw [hb]; exact lt_max_of_lt_left hxpos
  have w055743 : x + y ≠ 0 := (Valuation.ne_zero_iff w).1 w743982.ne'
  have hb1 : w (x + y) < 1 := by rw [hb]; exact max_lt hx1 hy1
  have hxb : w x ≤ w (x + y) := by rw [hb]; exact le_max_left _ _
  have hyb : w y ≤ w (x + y) := by rw [hb]; exact le_max_right _ _
  have hP : w (1 + (x + y)) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left w (by rwa [map_one]), map_one]
  have hP0 : 1 + (x + y) ≠ 0 := (Valuation.ne_zero_iff w).1 (by rw [hP]; exact one_ne_zero)
  have cancel : ∀ t : Γ, w (x + y) * t ≤ w (x + y) * M → t ≤ M := fun t h =>
    (mul_le_mul_iff_of_pos_left w743982).1 h
  have w994911 : w (v407895 D (x + y)) ≤ M := by
    have e1 : (x + y) * v407895 D (x + y) = x * v407895 D x + y * v407895 D y := by
      simp only [v407895]
      rw [map_add D x y]
      field_simp
    apply cancel
    rw [← Valuation.map_mul, e1]
    refine Valuation.map_add_le w ?_ ?_
    · rw [Valuation.map_mul]; exact mul_le_mul' hxb w755455
    · rw [Valuation.map_mul]; exact mul_le_mul' hyb w167360
  have w510453 : w (v407895 D (1 + (x + y))) ≤ M := by
    have e2 : (1 + (x + y)) * v407895 D (1 + (x + y)) = (x + y) * v407895 D (x + y) := by
      simp only [v407895]
      rw [map_add D 1 (x + y), Derivation.map_one_eq_zero, zero_add]
      field_simp
    have h3 := congrArg w e2
    rw [Valuation.map_mul w (1 + (x + y)), hP, one_mul, Valuation.map_mul] at h3
    rw [h3]
    calc w (x + y) * w (v407895 D (x + y)) ≤ 1 * M := mul_le_mul' hb1.le w994911
      _ = M := one_mul M
  have w246939 : ∀ g, g ≠ 0 → w (v407895 D g) ≤ M → w (x * w403562 D δ x g) ≤ w (x + y) * M →
      w (y * w403562 D δ y g) ≤ w (x + y) * M → w (w403562 D δ (x + y) g) ≤ M := by
    intro g hg w998494 h1 h3
    apply cancel
    rw [← Valuation.map_mul]
    have s := w198465 D w δ hap h2 g x y hx hy w055743
    rw [← hb] at s
    have e : (x + y) * w403562 D δ (x + y) g = ((x + y) * w403562 D δ (x + y) g - x * w403562 D δ x g -
        y * w403562 D δ y g) + x * w403562 D δ x g + y * w403562 D δ y g := by ring
    rw [e]
    refine Valuation.map_add_le w (Valuation.map_add_le w (s.trans ?_) h1) h3
    exact mul_le_mul' le_rfl w998494
  have w373507 : w (w403562 D δ (x + y) x) ≤ M := by
    refine w246939 x hx w755455 ?_ ?_
    · rw [w547274 x, mul_zero, map_zero]; exact zero_le
    · rw [w789970 x y, Valuation.map_mul, Valuation.map_neg]; exact mul_le_mul' hyb w493926
  have w396901 : w (w403562 D δ (x + y) y) ≤ M := by
    refine w246939 y hy w167360 ?_ ?_
    · rw [Valuation.map_mul]; exact mul_le_mul' hxb w493926
    · rw [w547274 y, mul_zero, map_zero]; exact zero_le
  have w044308 : ∀ g, g ≠ 0 → w (v407895 D g) ≤ M → w (w403562 D δ (x + y) g) ≤ M →
      w (w403562 D δ (1 + (x + y)) g) ≤ M := by
    intro g hg w998494 hbg
    have s := hshift (x + y) g w055743 hg hb1.le
    have e : (1 + (x + y)) * w403562 D δ (1 + (x + y)) g = ((1 + (x + y)) * w403562 D δ (1 + (x + y)) g -
        (x + y) * w403562 D δ (x + y) g) + (x + y) * w403562 D δ (x + y) g := by ring
    have h3 := congrArg w e
    rw [Valuation.map_mul w (1 + (x + y)), hP, one_mul] at h3
    rw [h3]
    refine Valuation.map_add_le w (s.trans w998494) ?_
    rw [Valuation.map_mul]
    calc w (x + y) * w (w403562 D δ (x + y) g) ≤ 1 * M := mul_le_mul' hb1.le hbg
      _ = M := one_mul M
  refine ⟨w055743, hP0, hP, w994911, w510453, ?_, ?_, ?_, ?_⟩
  · rw [w789970 (x + y) x, Valuation.map_neg]; exact w373507
  · rw [w789970 (x + y) y, Valuation.map_neg]; exact w396901
  · rw [w789970 (1 + (x + y)) x, Valuation.map_neg]; exact w044308 x hx w755455 w373507
  · rw [w789970 (1 + (x + y)) y, Valuation.map_neg]; exact w044308 y hy w167360 w396901

theorem w972121 : v602443 → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y : F, x ≠ 0 → y ≠ 0 →
    w (v489398 D δ q (-y) (-x) - (v489398 D δ q x y + v407895 D x ^ 2 + v407895 D y ^ 2)) ≤
      w 2 * max (w (w403562 D δ x y)) (max (w (v407895 D x)) (w (v407895 D y))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q w503105 hap hfr x y hx hy
  have hL' := hL K F D u hu w δ q w503105 hap hfr
  have h2 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at this
  obtain ⟨halt, -, hmul, hneg, -⟩ := w397394 D w δ hap h2
  set M := max (w (w403562 D δ x y)) (max (w (v407895 D x)) (w (v407895 D y))) with hM
  have hm1 : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hnx : -x ≠ 0 := neg_ne_zero.2 hx
  have hom : v407895 D (-x) = v407895 D x := by simp only [v407895, map_neg, neg_div_neg_eq]
  have hom1 : v407895 D (-1 : F) = 0 := by simp [v407895]
  have w493926 : w (w403562 D δ x y) ≤ M := le_max_left _ _
  have w755455 : w (v407895 D x) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have w167360 : w (v407895 D y) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hsym : ∀ g h : F, v489398 D δ q g h = v489398 D δ q h g := by
    intro g h
    simp only [v489398]
    rw [halt g h]
    ring
  have w537968 : w (w403562 D δ (-x) y) ≤ M := by
    have e : w403562 D δ (-x) y = (w403562 D δ ((-1) * x) y - w403562 D δ (-1) y - w403562 D δ x y) +
        w403562 D δ (-1) y + w403562 D δ x y := by rw [neg_one_mul]; ring
    rw [e]
    refine (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) w493926)
    · exact (hmul (-1) x y hm1 hx hy).trans w167360
    · exact (hneg y hy).trans w167360
  have s1 : size D w δ (-1) (-x) ≤ M := by
    refine max_le ((hneg (-x) hnx).trans ?_) (max_le ?_ ?_)
    · rw [hom]; exact w755455
    · rw [hom1, map_zero]; exact zero_le
    · rw [hom]; exact w755455
  have s2 : size D w δ y (-x) ≤ M := by
    refine max_le ?_ (max_le w167360 ?_)
    · rw [halt (-x) y, Valuation.map_neg]; exact w537968
    · rw [hom]; exact w755455
  have w624511 : size D w δ (-1) y ≤ M := by
    refine max_le ((hneg y hy).trans w167360) (max_le ?_ w167360)
    rw [hom1, map_zero]; exact zero_le
  have w886459 : size D w δ x y ≤ M := le_rfl
  have e1 := (hL' (-1) (-x) y hm1 hnx hy).1
  have e2 := (hL' (-1) (-x) y hm1 hnx hy).2.1
  have w694113 := (hL' (-1) y x hm1 hy hx).1
  have w033666 := (hL' (-1) y x hm1 hy hx).2.1
  have w747348 : w (v489398 D δ q ((-1) * y) (-x) - v489398 D δ q (-1) (-x) - v489398 D δ q y (-x)) ≤
      w 2 * M ^ 2 := e1.trans (by gcongr; exact max_le s1 s2)
  have w583709 : w (v489398 D δ q (-1) (-x) - v407895 D (-x) ^ 2) ≤ w 2 * M ^ 2 := by
    refine e2.trans ?_
    rw [hom]
    gcongr
  have w462446 : w (v489398 D δ q ((-1) * x) y - v489398 D δ q (-1) y - v489398 D δ q x y) ≤ w 2 * M ^ 2 :=
    w694113.trans (by gcongr; exact max_le w624511 w886459)
  have w810668 : w (v489398 D δ q (-1) y - v407895 D y ^ 2) ≤ w 2 * M ^ 2 := w033666.trans (by gcongr)
  have key : v489398 D δ q (-y) (-x) - (v489398 D δ q x y + v407895 D x ^ 2 + v407895 D y ^ 2) =
      ((v489398 D δ q ((-1) * y) (-x) - v489398 D δ q (-1) (-x) - v489398 D δ q y (-x)) +
        (v489398 D δ q (-1) (-x) - v407895 D (-x) ^ 2)) +
      ((v489398 D δ q ((-1) * x) y - v489398 D δ q (-1) y - v489398 D δ q x y) +
        (v489398 D δ q (-1) y - v407895 D y ^ 2)) := by
    rw [neg_one_mul, neg_one_mul, hom, hsym y (-x)]
    ring
  rw [key]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ w747348 w583709) (Valuation.map_add_le _ w462446 w810668)

theorem w566757 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) (hg : g ≠ 0) : v407895 D g⁻¹ = -v407895 D g := by
  simp only [v407895, Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem w062530 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    v407895 D (g * h) = v407895 D g + v407895 D h := by
  simp only [v407895, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem w944360 : v602443 → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y : F, x ≠ 0 → y ≠ 0 →
    w x < 1 → w y < 1 → w (x + y) = max (w x) (w y) →
    w (v489398 D δ q (y / (1 + (x + y))) (x / (1 + (x + y))) - (v489398 D δ q x y -
      v489398 D δ q x (1 + (x + y)) - v489398 D δ q y (1 + (x + y)) + v407895 D (1 + (x + y)) ^ 2)) ≤
      w 2 * max (w (w403562 D δ x y)) (max (w (v407895 D x)) (w (v407895 D y))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y hx hy hx1 hy1 hb
  have w279899 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  obtain ⟨-, hP0, -, -, w510453, -, -, w882803, w560019⟩ :=
    w722667 D w δ hap w279899 x y hx hy hx1 hy1 hb
  obtain ⟨hanti, w547274, w081924, -, -⟩ := w397394 D w δ hap w279899
  obtain ⟨-, hinv, -⟩ := w387980 D w δ hap w279899
  obtain ⟨hsym, -, -, w494443⟩ := w965704 hL K F D u hu w δ q h2 hap hfr
  have hL' := hL K F D u hu w δ q h2 hap hfr
  rw [div_eq_mul_inv, div_eq_mul_inv]
  set P := 1 + (x + y) with w799076
  set M := max (w (w403562 D δ x y)) (max (w (v407895 D x)) (w (v407895 D y))) with hM
  have hPi : P⁻¹ ≠ 0 := inv_ne_zero hP0
  have w636476 : x * P⁻¹ ≠ 0 := mul_ne_zero hx hPi
  have w224943 : w (v407895 D x) ≤ M := le_max_of_le_right (le_max_left _ _)
  have w529526 : w (v407895 D y) ≤ M := le_max_of_le_right (le_max_right _ _)
  have w378444 : w (w403562 D δ x y) ≤ M := le_max_left _ _
  have w696040 : w (v407895 D P⁻¹) ≤ M := by
    rw [w566757 D P hP0, Valuation.map_neg]
    exact w510453
  have w824552 : w (v407895 D (x * P⁻¹)) ≤ M := by
    rw [w062530 D x P⁻¹ hx hPi]
    exact Valuation.map_add_le _ w224943 w696040
  have w136626 : w (w403562 D δ P y) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact w560019
  have w102382 : w (w403562 D δ P x) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact w882803
  have w069648 : w (w403562 D δ P⁻¹ y) ≤ M := by
    have e : w403562 D δ P⁻¹ y = (w403562 D δ P⁻¹ y + w403562 D δ P y) - w403562 D δ P y := by ring
    rw [e]
    exact Valuation.map_sub_le _ ((hinv P y hP0 hy).trans w529526) w136626
  have w739478 : w (w403562 D δ P⁻¹ x) ≤ M := by
    have e : w403562 D δ P⁻¹ x = (w403562 D δ P⁻¹ x + w403562 D δ P x) - w403562 D δ P x := by ring
    rw [e]
    exact Valuation.map_sub_le _ ((hinv P x hP0 hx).trans w224943) w102382
  have w228692 : w (w403562 D δ x P⁻¹) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact w739478
  have w971110 : w (w403562 D δ P⁻¹ P⁻¹) ≤ M := by
    rw [w547274, map_zero]
    exact zero_le
  have w578963 : w (w403562 D δ (x * P⁻¹) y) ≤ M := by
    have e : w403562 D δ (x * P⁻¹) y = (w403562 D δ (x * P⁻¹) y - w403562 D δ x y - w403562 D δ P⁻¹ y) +
        w403562 D δ x y + w403562 D δ P⁻¹ y := by ring
    rw [e]
    exact Valuation.map_add_le _
      (Valuation.map_add_le _ ((w081924 x P⁻¹ y hx hPi hy).trans w529526) w378444) w069648
  have w978292 : w (w403562 D δ y (x * P⁻¹)) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact w578963
  have w240008 : w (w403562 D δ (x * P⁻¹) P⁻¹) ≤ M := by
    have e : w403562 D δ (x * P⁻¹) P⁻¹ = (w403562 D δ (x * P⁻¹) P⁻¹ - w403562 D δ x P⁻¹ - w403562 D δ P⁻¹ P⁻¹) +
        w403562 D δ x P⁻¹ + w403562 D δ P⁻¹ P⁻¹ := by ring
    rw [e]
    exact Valuation.map_add_le _
      (Valuation.map_add_le _ ((w081924 x P⁻¹ P⁻¹ hx hPi hPi).trans w696040) w228692) w971110
  have w810004 : w (w403562 D δ P⁻¹ (x * P⁻¹)) ≤ M := by
    rw [hanti, Valuation.map_neg]
    exact w240008
  have w240261 : ∀ g h : F, w (w403562 D δ g h) ≤ M → w (v407895 D g) ≤ M → w (v407895 D h) ≤ M →
      size D w δ g h ≤ M := fun g h a b c => max_le a (max_le b c)
  have hsq : ∀ a b : Γ, a ≤ M → b ≤ M → w 2 * max a b ^ 2 ≤ w 2 * M ^ 2 :=
    fun a b ha hb => mul_le_mul' le_rfl (pow_le_pow_left' (max_le ha hb) 2)
  have w747348 := ((hL' y (x * P⁻¹) P⁻¹ hy w636476 hPi).1).trans
    (hsq _ _ (w240261 _ _ w978292 w529526 w824552) (w240261 _ _ w810004 w696040 w824552))
  have w583709 := ((hL' x y P⁻¹ hx hy hPi).1).trans
    (hsq _ _ (w240261 _ _ w378444 w224943 w529526) (w240261 _ _ w069648 w696040 w529526))
  have w462446 := ((hL' x P⁻¹ P⁻¹ hx hPi hPi).1).trans
    (hsq _ _ (w240261 _ _ w228692 w224943 w696040) (w240261 _ _ w971110 w696040 w696040))
  have w810668 := (w494443 P y hP0 hy).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (w240261 _ _ w136626 w510453 w529526) 2))
  have w623347 := (w494443 P x hP0 hx).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (w240261 _ _ w102382 w510453 w224943) 2))
  have w355749 := ((hL' P⁻¹ P⁻¹ P⁻¹ hPi hPi hPi).2.2.1).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' w696040 2))
  have w415444 : v407895 D P⁻¹ ^ 2 = v407895 D P ^ 2 := by rw [w566757 D P hP0, neg_sq]
  have key : v489398 D δ q (y * P⁻¹) (x * P⁻¹) -
      (v489398 D δ q x y - v489398 D δ q x P - v489398 D δ q y P + v407895 D P ^ 2) =
      (v489398 D δ q (y * P⁻¹) (x * P⁻¹) - v489398 D δ q y (x * P⁻¹) - v489398 D δ q P⁻¹ (x * P⁻¹)) +
      (v489398 D δ q (x * P⁻¹) y - v489398 D δ q x y - v489398 D δ q P⁻¹ y) +
      (v489398 D δ q (x * P⁻¹) P⁻¹ - v489398 D δ q x P⁻¹ - v489398 D δ q P⁻¹ P⁻¹) +
      (v489398 D δ q P⁻¹ y + v489398 D δ q P y) + (v489398 D δ q P⁻¹ x + v489398 D δ q P x) +
      (v489398 D δ q P⁻¹ P⁻¹ - v407895 D P⁻¹ ^ 2) := by
    linear_combination hsym y (x * P⁻¹) + hsym P⁻¹ (x * P⁻¹) + hsym x P⁻¹ - hsym P y -
      hsym P x + w415444
  rw [key]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ (Valuation.map_add_le _ w747348 w583709) w462446) w810668) w623347) w355749

theorem w483832 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hap : v090508 2 w δ)
    (h2 : (2 : F) ≠ 0)
    (L1 : ∀ g h g' : F, g ≠ 0 → h ≠ 0 → g' ≠ 0 →
      w (v489398 D δ q (g * g') h - v489398 D δ q g h - v489398 D δ q g' h) ≤
        w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2)
    (w129794 : ∀ g h : F, g ≠ 0 → h ≠ 0 → w h ≤ 1 → w (1 + h) = 1 →
      w ((1 + h) ^ 2 * v489398 D δ q g (1 + h) - h ^ 2 * v489398 D δ q g h -
        h * v407895 D g * (v407895 D h - v407895 D g)) ≤
        w 2 * max (w (w403562 D δ g (1 + h))) (w (v407895 D g)) * w (v407895 D g))
    (w187803 : ∀ g h : F, g ≠ 0 → h ≠ 0 → w (v489398 D δ q g h) ≤ size D w δ g h ^ 2)
    (w236492 : ∀ g h : F, g ≠ 0 → h ≠ 0 →
      w (v489398 D δ q g⁻¹ h + v489398 D δ q g h) ≤ w 2 * size D w δ g h ^ 2)
    (w505289 : ∀ g h : F, g ≠ 0 → h ≠ 0 → w (w403562 D δ g⁻¹ h + w403562 D δ g h) ≤ w (v407895 D h))
    (g x y : F) (hg : g ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0)
    (hyx : w y ≤ w x) (hb : w (x + y) = w x) :
    w ((x + y) ^ 2 * v489398 D δ q g (x + y) - x ^ 2 * v489398 D δ q g x -
      y ^ 2 * v489398 D δ q g y - x * y * v407895 D g * (v407895 D x + v407895 D y + v407895 D g)) ≤
      w 2 * w x ^ 2 * max (max (w (w403562 D δ g x)) (w (w403562 D δ g y)))
        (max (w (v407895 D g)) (max (w (v407895 D x)) (w (v407895 D y)))) ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S, S = max (max (w (w403562 D δ g x)) (w (w403562 D δ g y)))
      (max (w (v407895 D g)) (max (w (v407895 D x)) (w (v407895 D y)))) := ⟨_, rfl⟩
  rw [← hS]
  have sjx : w (w403562 D δ g x) ≤ S := hS ▸ le_max_of_le_left (le_max_left _ _)
  have w834300 : w (w403562 D δ g y) ≤ S := hS ▸ le_max_of_le_left (le_max_right _ _)
  have w892645 : w (v407895 D g) ≤ S := hS ▸ le_max_of_le_right (le_max_left _ _)
  have w851241 : w (v407895 D x) ≤ S := hS ▸ le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have w511341 : w (v407895 D y) ≤ S := hS ▸ le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have anti : ∀ a b : F, w403562 D δ a b = -w403562 D δ b a := fun a b => by
    unfold w403562 symbol
    ring
  have sym : ∀ a b : F, v489398 D δ q a b = v489398 D δ q b a := fun a b => by
    unfold v489398
    rw [anti a b]
    ring
  have w002666 : ∀ a b : F, w (w403562 D δ a b) = w (w403562 D δ b a) := fun a b => by
    rw [anti, Valuation.map_neg]
  obtain ⟨-, -, w616108, -, w752960⟩ := w397394 D w δ hap h2
  obtain ⟨t, ht⟩ : ∃ t, t = y * x⁻¹ := ⟨_, rfl⟩
  have w500833 : y = x * t := by
    rw [ht]
    field_simp
  have w846707 : t ≠ 0 := by
    rw [ht]
    exact mul_ne_zero hy (inv_ne_zero hx)
  have hx0 : 0 < w x := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx)
  have hxt : x * (1 + t) = x + y := by
    rw [w500833]
    ring
  have h1t : 1 + t ≠ 0 := by
    intro h
    apply hxy
    rw [← hxt, h, mul_zero]
  have wt : w t ≤ 1 := by
    have h : w x * w t ≤ w x * 1 := by
      rw [← map_mul, ← w500833, mul_one]
      exact hyx
    exact le_of_mul_le_mul_left h hx0
  have w831066 : w (1 + t) = 1 := by
    have h : w x * w (1 + t) = w x * 1 := by
      rw [← map_mul, hxt, hb, mul_one]
    exact mul_left_cancel₀ (ne_of_gt hx0) h
  have w782733 : v407895 D t = v407895 D y - v407895 D x := by
    rw [ht, ← div_eq_mul_inv, w423579 D hy hx]
    rfl
  have oinv : v407895 D x⁻¹ = -v407895 D x := by
    rw [← one_div, w423579 D one_ne_zero hx, Derivation.map_one_eq_zero]
    unfold v407895
    ring
  have w529777 : w (v407895 D t) ≤ S := by
    rw [w782733]
    exact Valuation.map_sub_le _ w511341 w851241
  have w147269 : w (v407895 D (1 + t)) ≤ S := by
    have e : v407895 D (1 + t) = t * v407895 D t / (1 + t) := by
      unfold v407895
      rw [map_add, Derivation.map_one_eq_zero, zero_add]
      field_simp
    rw [e, map_div₀, w831066, div_one, map_mul]
    exact (mul_le_mul' wt w529777).trans (one_mul S).le
  have w611394 : w (w403562 D δ x⁻¹ g) ≤ S := by
    have e : w403562 D δ x⁻¹ g = (w403562 D δ x⁻¹ g + w403562 D δ x g) - w403562 D δ x g := by ring
    rw [e]
    exact Valuation.map_sub_le _ ((w505289 x g hx hg).trans w892645) (by rw [w002666]; exact sjx)
  have w313549 : w (w403562 D δ t g) ≤ S := by
    have e : w403562 D δ t g = (w403562 D δ (y * x⁻¹) g - w403562 D δ y g - w403562 D δ x⁻¹ g) +
        w403562 D δ y g + w403562 D δ x⁻¹ g := by
      rw [ht]
      ring
    rw [e]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) w611394
    · exact (w616108 y x⁻¹ g hy (inv_ne_zero hx) hg).trans w892645
    · rw [w002666]
      exact w834300
  have w861414 : w (w403562 D δ (1 + t) g) ≤ S := by
    have e : (1 + t) * w403562 D δ (1 + t) g =
        ((1 + t) * w403562 D δ (1 + t) g - t * w403562 D δ t g) + t * w403562 D δ t g := by ring
    have h := congrArg w e
    rw [map_mul, w831066, one_mul] at h
    rw [h]
    refine Valuation.map_add_le _ ((w752960 t g w846707 hg wt).trans w892645) ?_
    rw [map_mul]
    exact (mul_le_mul' wt w313549).trans (one_mul S).le
  have w211243 : size D w δ x g ≤ S := max_le (by rw [w002666]; exact sjx) (max_le w851241 w892645)
  have w057851 : size D w δ (1 + t) g ≤ S := max_le w861414 (max_le w147269 w892645)
  have w048699 : size D w δ y g ≤ S := max_le (by rw [w002666]; exact w834300) (max_le w511341 w892645)
  have w536462 : size D w δ x⁻¹ g ≤ S :=
    max_le w611394 (max_le (by rw [oinv, Valuation.map_neg]; exact w851241) w892645)
  have w096714 : size D w δ g x ≤ S := max_le sjx (max_le w892645 w851241)
  have w400209 : w (v489398 D δ q g (x + y) - v489398 D δ q g x - v489398 D δ q g (1 + t)) ≤
      w 2 * S ^ 2 := by
    have h := L1 x g (1 + t) hx hg h1t
    rw [hxt, sym (x + y) g, sym x g, sym (1 + t) g] at h
    refine h.trans ?_
    gcongr
    exact max_le w211243 w057851
  have w238992 : w ((1 + t) ^ 2 * v489398 D δ q g (1 + t) - t ^ 2 * v489398 D δ q g t -
      t * v407895 D g * (v407895 D y - v407895 D x - v407895 D g)) ≤ w 2 * S ^ 2 := by
    have h := w129794 g t hg w846707 wt w831066
    rw [w782733] at h
    refine h.trans ?_
    rw [sq, ← mul_assoc]
    gcongr
    exact max_le (by rw [w002666]; exact w861414) w892645
  have w303042 : w (v489398 D δ q g t - v489398 D δ q g y + v489398 D δ q g x) ≤ w 2 * S ^ 2 := by
    have e : v489398 D δ q g t - v489398 D δ q g y + v489398 D δ q g x =
        (v489398 D δ q (y * x⁻¹) g - v489398 D δ q y g - v489398 D δ q x⁻¹ g) +
        (v489398 D δ q x⁻¹ g + v489398 D δ q x g) := by
      rw [sym (y * x⁻¹) g, sym y g, sym x⁻¹ g, sym x g, ht]
      ring
    rw [e]
    refine Valuation.map_add_le _ ((L1 y g x⁻¹ hy hg (inv_ne_zero hx)).trans ?_)
      ((w236492 x g hx hg).trans ?_)
    · gcongr
      exact max_le w048699 w536462
    · gcongr
  have w370334 : w (v489398 D δ q g x - v407895 D g * v407895 D x - v407895 D g ^ 2) ≤ S ^ 2 := by
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
    · exact (w187803 g x hg hx).trans (by gcongr)
    · rw [map_mul, sq]
      exact mul_le_mul' w892645 w851241
    · rw [map_pow]
      gcongr
  have key : (x + y) ^ 2 * v489398 D δ q g (x + y) - x ^ 2 * v489398 D δ q g x -
      y ^ 2 * v489398 D δ q g y - x * y * v407895 D g * (v407895 D x + v407895 D y + v407895 D g) =
      (x + y) ^ 2 * (v489398 D δ q g (x + y) - v489398 D δ q g x - v489398 D δ q g (1 + t)) +
      x ^ 2 * ((1 + t) ^ 2 * v489398 D δ q g (1 + t) - t ^ 2 * v489398 D δ q g t -
        t * v407895 D g * (v407895 D y - v407895 D x - v407895 D g)) +
      y ^ 2 * (v489398 D δ q g t - v489398 D δ q g y + v489398 D δ q g x) +
      2 * x * y * (v489398 D δ q g x - v407895 D g * v407895 D x - v407895 D g ^ 2) := by
    linear_combination (v489398 D δ q g (1 + t) * (2 * x + x * t + y) -
      v489398 D δ q g t * (y + x * t) - x * v407895 D g * (v407895 D y - v407895 D x - v407895 D g)) * w500833
  rw [key]
  have ac : ∀ a : Γ, w x ^ 2 * (w 2 * a) = w 2 * w x ^ 2 * a := fun a => by
    rw [mul_left_comm, mul_assoc]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_mul, map_pow, hb, ← ac]
    exact mul_le_mul' le_rfl w400209
  · rw [map_mul, map_pow, ← ac]
    exact mul_le_mul' le_rfl w238992
  · rw [map_mul, map_pow, ← ac]
    exact mul_le_mul' (pow_le_pow_left' hyx 2) w303042
  · rw [map_mul, map_mul, map_mul, sq (w x), ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' le_rfl hyx) w370334


theorem w627185 : v602443 → Val fun {_ F} _ _ _ D _ w δ q => ∀ g x y : F, g ≠ 0 → x ≠ 0 →
    y ≠ 0 → x + y ≠ 0 → w (x + y) = max (w x) (w y) →
    w ((x + y) ^ 2 * v489398 D δ q g (x + y) - x ^ 2 * v489398 D δ q g x - y ^ 2 * v489398 D δ q g y -
      x * y * v407895 D g * (v407895 D x + v407895 D y + v407895 D g)) ≤
      w 2 * w (x + y) ^ 2 * max (max (w (w403562 D δ g x)) (w (w403562 D δ g y)))
        (max (w (v407895 D g)) (max (w (v407895 D x)) (w (v407895 D y)))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q w258490 hap hfr g x y hg hx hy hxy hb
  have h2 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (_root_.map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have L := hL K F D u hu w δ q w258490 hap hfr
  obtain ⟨-, w187803, -, w236492⟩ := w965704 hL K F D u hu w δ q w258490 hap hfr
  obtain ⟨-, w505289, -⟩ := w387980 D w δ hap h2
  have L1 := fun a b c (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) => (L a b c ha hb hc).1
  have w129794 := fun a b (ha : a ≠ 0) (hb : b ≠ 0) => (L a b a ha hb ha).2.2.2
  rcases le_total (w y) (w x) with hyx | hxy'
  · rw [hb, max_eq_left hyx]
    exact w483832 D w δ q hap h2 L1 w129794 w187803 w236492 w505289 g x y hg hx hy hxy hyx
      (hb.trans (max_eq_left hyx))
  · have h := w483832 D w δ q hap h2 L1 w129794 w187803 w236492 w505289 g y x hg hy hx
      (by rwa [add_comm]) hxy' (by rw [add_comm, hb, max_eq_right hxy'])
    rw [add_comm y x] at h
    rw [hb, max_eq_right hxy', max_comm (w (w403562 D δ g x)), max_comm (w (v407895 D x))]
    refine le_of_eq_of_le ?_ h
    congr 1
    ring

theorem w817762 : v602443 → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y g : F, x ≠ 0 → y ≠ 0 →
    w x < 1 → w y < 1 → w (x + y) = max (w x) (w y) → (g = x ∨ g = y) →
    w ((1 + (x + y)) ^ 2 * v489398 D δ q g (1 + (x + y)) - (x ^ 2 * v489398 D δ q g x +
      y ^ 2 * v489398 D δ q g y + x * y * v407895 D g * (v407895 D x + v407895 D y + v407895 D g)) -
      (x + y) * v407895 D g * (v407895 D (x + y) - v407895 D g)) ≤
      w 2 * max (w (w403562 D δ x y)) (max (w (v407895 D x)) (w (v407895 D y))) ^ 2 := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y g hx hy hx1 hy1 hb hg
  have w279899 : (2 : F) ≠ 0 := by
    have h : (algebraMap K F) 2 ≠ 0 := (_root_.map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  obtain ⟨w055743, -, hP1, -, -, -, -, w882803, w560019⟩ :=
    w722667 D w δ hap w279899 x y hx hy hx1 hy1 hb
  obtain ⟨hanti, w547274, -⟩ := w397394 D w δ hap w279899
  set M := max (w (w403562 D δ x y)) (max (w (v407895 D x)) (w (v407895 D y))) with w357003
  have w755455 : w (v407895 D x) ≤ M := le_max_of_le_right (le_max_left _ _)
  have w167360 : w (v407895 D y) ≤ M := le_max_of_le_right (le_max_right _ _)
  have w493926 : w (w403562 D δ x y) ≤ M := le_max_left _ _
  have hg0 : g ≠ 0 := by rcases hg with rfl | rfl <;> assumption
  have w998494 : w (v407895 D g) ≤ M := by rcases hg with rfl | rfl <;> assumption
  have w581941 : w (w403562 D δ g (1 + (x + y))) ≤ M := by rcases hg with rfl | rfl <;> assumption
  have hbw : w (x + y) ≤ 1 := hb ▸ max_le hx1.le hy1.le
  have hA := ((hL K F D u hu w δ q h2 hap hfr g (x + y) g hg0 w055743 hg0).2.2.2 hbw hP1).trans
    (show w 2 * max (w (w403562 D δ g (1 + (x + y)))) (w (v407895 D g)) * w (v407895 D g) ≤ w 2 * M ^ 2 by
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul' (mul_le_mul' le_rfl (max_le w581941 w998494)) w998494)
  have hS : max (max (w (w403562 D δ g x)) (w (w403562 D δ g y)))
      (max (w (v407895 D g)) (max (w (v407895 D x)) (w (v407895 D y)))) ≤ M := by
    refine max_le (max_le ?_ ?_) (max_le w998494 (max_le w755455 w167360))
    · rcases hg with rfl | rfl
      · rw [w547274, map_zero]; exact zero_le
      · rw [hanti, Valuation.map_neg]; exact w493926
    · rcases hg with rfl | rfl
      · exact w493926
      · rw [w547274, map_zero]; exact zero_le
  have hB := (w627185 hL K F D u hu w δ q h2 hap hfr g x y hg0 hx hy w055743 hb).trans
    (show w 2 * w (x + y) ^ 2 * max (max (w (w403562 D δ g x)) (w (w403562 D δ g y)))
        (max (w (v407895 D g)) (max (w (v407895 D x)) (w (v407895 D y)))) ^ 2 ≤ w 2 * M ^ 2 by
      calc _ ≤ w 2 * 1 * M ^ 2 := by
            gcongr
            exact pow_le_one' hbw 2
        _ = w 2 * M ^ 2 := by rw [mul_one])
  have e : (1 + (x + y)) ^ 2 * v489398 D δ q g (1 + (x + y)) - (x ^ 2 * v489398 D δ q g x +
      y ^ 2 * v489398 D δ q g y + x * y * v407895 D g * (v407895 D x + v407895 D y + v407895 D g)) -
      (x + y) * v407895 D g * (v407895 D (x + y) - v407895 D g) =
      ((1 + (x + y)) ^ 2 * v489398 D δ q g (1 + (x + y)) - (x + y) ^ 2 * v489398 D δ q g (x + y) -
        (x + y) * v407895 D g * (v407895 D (x + y) - v407895 D g)) +
      ((x + y) ^ 2 * v489398 D δ q g (x + y) - x ^ 2 * v489398 D δ q g x - y ^ 2 * v489398 D δ q g y -
        x * y * v407895 D g * (v407895 D x + v407895 D y + v407895 D g)) := by ring
  show w _ ≤ w 2 * M ^ 2
  rw [e]
  exact (Valuation.map_add _ _ _).trans (max_le hA hB)

theorem w413330 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) :
    v407895 D (a / c) = v407895 D a - v407895 D c :=
  w423579 D ha hc

theorem w729374 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : v407895 D (-g) = v407895 D g := by
  unfold v407895
  rw [map_neg, neg_div_neg_eq]

theorem w389903 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : v407895 D (1 / g) = -v407895 D g := by
  rw [w413330 D one_ne_zero hg]
  unfold v407895
  simp

theorem w935626 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g : F} (hg : g ≠ 0) : g * v407895 D g = D g := by
  unfold v407895
  field_simp

theorem w380998 {F : Type} [Field F]
    (x y w148394 w981868 w289015 w041592 N w459039 w367924 w035759 w080790 w907862 w593085 w468428 : F)
    (hP : 1 + (x + y) ≠ 0) (hs : x + y ≠ 0)
    (w510453 : (1 + (x + y)) * w289015 = x * w148394 + y * w981868) (w936555 : (x + y) * w041592 = x * w148394 + y * w981868)
    (hyx : w468428 = N) :
    x * w459039 / (-(1 + (x + y))) ^ 2 + w981868 * (w148394 - w981868 + w289015) / -(1 + (x + y)) -
      (x * w367924 + (w981868 - w289015) * (w148394 - w981868 + -w289015)) =
    -(2 * (w981868 * (w148394 - w981868) * (1 + y) / (1 + (x + y)) ^ 2))
      - 2 * (x * (N * (x * y + x + y) - w148394 ^ 2 * (x * y + 1) + w148394 * w981868 * (y + 2)
        - w981868 ^ 2 * (x * y + y + 2)) / (1 + (x + y)) ^ 2)
      + x / (1 + (x + y)) ^ 2 * (w459039 - (N + w148394 ^ 2 + w981868 ^ 2))
      - x * (w367924 - (N - w907862 - w593085 + w289015 ^ 2))
      + x / (1 + (x + y)) ^ 2 * ((1 + (x + y)) ^ 2 * w907862 - (x ^ 2 * w035759 + y ^ 2 * N
        + x * y * w148394 * (w148394 + w981868 + w148394)) - (x + y) * w148394 * (w041592 - w148394))
      + x / (1 + (x + y)) ^ 2 * ((1 + (x + y)) ^ 2 * w593085 - (x ^ 2 * w468428 + y ^ 2 * w080790
        + x * y * w981868 * (w148394 + w981868 + w981868)) - (x + y) * w981868 * (w041592 - w981868))
      + x ^ 3 / (1 + (x + y)) ^ 2 * (w035759 - w148394 ^ 2)
      + x * y ^ 2 / (1 + (x + y)) ^ 2 * (w080790 - w981868 ^ 2) := by
  have e1 : w289015 = (x * w148394 + y * w981868) / (1 + (x + y)) := by
    rw [eq_div_iff hP]; linear_combination w510453
  have e2 : w041592 = (x * w148394 + y * w981868) / (x + y) := by
    rw [eq_div_iff hs]; linear_combination w936555
  subst hyx
  rw [e1, e2]
  have hn : -(1 + (x + y)) ≠ 0 := neg_ne_zero.mpr hP
  field_simp
  ring

theorem w484905 {a s e c m t : Γ} (ha : a ≤ s) (he : e ≤ c * m)
    (ht : c * (s * m) ≤ t) : a * e ≤ t :=
  calc a * e ≤ s * (c * m) := mul_le_mul' ha he
    _ = c * (s * m) := mul_left_comm _ _ _
    _ ≤ t := ht

theorem w902918 : v602443 → Val fun {_ F} _ _ _ D _ w δ q => ∀ x y r : F, x ≠ 0 → y ≠ 0 →
    w x < 1 → w y < 1 → w (x + y) = max (w x) (w y) → 1 + x + y + r = 0 →
    w ((x * v489398 D δ q (-y) (-x) / r ^ 2 + v407895 D y * (v407895 D (x / y) + v407895 D r) / r) -
      (x * v489398 D δ q (-y / r) (-x / r) + v407895 D (y / r) * (v407895 D (x / y) + v407895 D (1 / r)))) ≤
      w 2 * max (w (v407895 D y) * w (v407895 D x - v407895 D y)) (w x * max (w (w403562 D δ x y)) (max (w (v407895 D x)) (w (v407895 D y))) ^ 2) := by
  intro hL K F _ _ _ _ _ D u hu w δ q h2 hap hfr x y r hx hy hx1 hy1 hb hr
  obtain ⟨hsym, hN, -, -⟩ := w965704 hL K F D u hu w δ q h2 hap hfr
  have hD := w972121 hL K F D u hu w δ q h2 hap hfr x y hx hy
  have hE := w944360 hL K F D u hu w δ q h2 hap hfr x y hx hy hx1 hy1 hb
  have w860779 := w817762 hL K F D u hu w δ q h2 hap hfr x y x hx hy hx1 hy1 hb (Or.inl rfl)
  have w312585 := w817762 hL K F D u hu w δ q h2 hap hfr x y y hx hy hx1 hy1 hb (Or.inr rfl)
  have w477127 := (hL K F D u hu w δ q h2 hap hfr x x x hx hx hx).2.2.1
  have w294601 := (hL K F D u hu w δ q h2 hap hfr y y y hy hy hy).2.2.1
  have hNM : w (v489398 D δ q x y) ≤ max (w (w403562 D δ x y)) (max (w (v407895 D x)) (w (v407895 D y))) ^ 2 :=
    hN x y hx hy
  set M := max (w (w403562 D δ x y)) (max (w (v407895 D x)) (w (v407895 D y))) with hM
  have hxy1 : w (x + y) < 1 := by rw [hb]; exact max_lt hx1 hy1
  have hP1 : w (1 + (x + y)) = 1 := Valuation.map_one_add_of_lt w hxy1
  have hP0 : 1 + (x + y) ≠ 0 := fun h => by rw [h, map_zero] at hP1; exact zero_ne_one hP1
  have hs0 : x + y ≠ 0 := fun h => by
    rw [h, map_zero] at hb
    exact hx ((Valuation.zero_iff w).1
      (le_antisymm ((le_max_left (w x) (w y)).trans hb.symm.le) zero_le))
  obtain rfl : r = -(1 + (x + y)) := by linear_combination hr
  have w773064 : -(1 + (x + y)) ≠ 0 := neg_ne_zero.mpr hP0
  rw [neg_div_neg_eq y, neg_div_neg_eq x, w413330 D hy w773064,
    w389903 D w773064, w729374, w413330 D hx hy]
  have w510453 : (1 + (x + y)) * v407895 D (1 + (x + y)) = x * v407895 D x + y * v407895 D y := by
    rw [w935626 D hP0, w935626 D hx, w935626 D hy,
      map_add, map_add, Derivation.map_one_eq_zero, zero_add]
  have w936555 : (x + y) * v407895 D (x + y) = x * v407895 D x + y * v407895 D y := by
    rw [w935626 D hs0, w935626 D hx, w935626 D hy,
      map_add]
  rw [w380998 x y (v407895 D x) (v407895 D y) (v407895 D (1 + (x + y))) (v407895 D (x + y))
    (v489398 D δ q x y) (v489398 D δ q (-y) (-x))
    (v489398 D δ q (y / (1 + (x + y))) (x / (1 + (x + y)))) (v489398 D δ q x x) (v489398 D δ q y y)
    (v489398 D δ q x (1 + (x + y))) (v489398 D δ q y (1 + (x + y))) (v489398 D δ q y x)
    hP0 hs0 w510453 w936555 (hsym y x)]
  have hwx : w x ≤ 1 := hx1.le
  have hwy : w y ≤ 1 := hy1.le
  have w503105 : w 2 ≤ 1 := h2.le
  have w224943 : w (v407895 D x) ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have w529526 : w (v407895 D y) ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have w717890 : w ((1 + (x + y)) ^ 2) = 1 := by rw [Valuation.map_pow, hP1, one_pow]
  have hT : w 2 * (w x * M ^ 2) ≤
      w 2 * max (w (v407895 D y) * w (v407895 D x - v407895 D y)) (w x * M ^ 2) :=
    mul_le_mul' le_rfl (le_max_right _ _)
  have w443835 : w (1 + y) ≤ 1 := w.map_add_le w.map_one.le hwy
  have hsq : ∀ a b : F, w a ≤ M → w b ≤ M → w (a * b) ≤ M ^ 2 := fun a b ha hb' => by
    rw [Valuation.map_mul, sq]; exact mul_le_mul' ha hb'
  have w227713 : ∀ a : F, w a ≤ M → w (a ^ 2) ≤ M ^ 2 := fun a ha => by
    rw [sq]; exact hsq a a ha ha
  have hR : w (v489398 D δ q x y * (x * y + x + y) - v407895 D x ^ 2 * (x * y + 1) +
      v407895 D x * v407895 D y * (y + 2) - v407895 D y ^ 2 * (x * y + y + 2)) ≤ M ^ 2 := by
    have w674330 : w (x * y) ≤ 1 := by rw [Valuation.map_mul]; exact mul_le_one' hwx hwy
    refine w.map_sub_le (w.map_add_le (w.map_sub_le ?_ ?_) ?_) ?_
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one hNM (w.map_add_le (w.map_add_le w674330 hwx) hwy)
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one (w227713 _ w224943) (w.map_add_le w674330 w.map_one.le)
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one (hsq _ _ w224943 w529526) (w.map_add_le hwy w503105)
    · rw [Valuation.map_mul]
      exact mul_le_of_le_of_le_one (w227713 _ w529526) (w.map_add_le (w.map_add_le w674330 hwy) w503105)
  refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_sub_le
    (w.map_add_le (w.map_sub_le ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_div, w717890, div_one, Valuation.map_mul,
      Valuation.map_mul]
    exact mul_le_mul' le_rfl ((mul_le_of_le_one_right' w443835).trans (le_max_left _ _))
  · rw [Valuation.map_mul, Valuation.map_div, w717890, div_one, Valuation.map_mul]
    exact le_trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hR)) hT
  · rw [Valuation.map_mul, Valuation.map_div, w717890, div_one]
    exact w484905 le_rfl hD hT
  · rw [Valuation.map_mul]
    exact w484905 le_rfl hE hT
  · rw [Valuation.map_mul, Valuation.map_div, w717890, div_one]
    exact w484905 le_rfl w860779 hT
  · rw [Valuation.map_mul, Valuation.map_div, w717890, div_one]
    exact w484905 le_rfl w312585 hT
  · rw [Valuation.map_mul, Valuation.map_div, w717890, div_one, Valuation.map_pow, pow_succ]
    exact w484905 (mul_le_of_le_one_left' (pow_le_one' hwx 2))
      (w477127.trans (mul_le_mul' le_rfl (pow_le_pow_left' w224943 2))) hT
  · rw [Valuation.map_mul, Valuation.map_div, w717890, div_one, Valuation.map_mul]
    exact w484905 (mul_le_of_le_one_right' (by
        rw [Valuation.map_pow]; exact pow_le_one' hwy 2))
      (w294601.trans (mul_le_mul' le_rfl (pow_le_pow_left' w529526 2))) hT

theorem w765114 : Val fun D u w _ _ => o153732 D w u < f670928 D w u → ¬ w623087 D w u →
    w (u 0) < n746359 w u → w (u 1) < n746359 w u → w (u 2) = n746359 w u → w (u 3) = n746359 w u →
    u 0 / u 3 ≠ 0 ∧ u 1 / u 3 ≠ 0 ∧ w (u 0 / u 3) < 1 ∧ w (u 1 / u 3) < 1 ∧
    w (u 0 / u 3 + u 1 / u 3) = max (w (u 0 / u 3)) (w (u 1 / u 3)) ∧
    1 + u 0 / u 3 + u 1 / u 3 + u 2 / u 3 = 0 := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' w977972
  have w350953 : u 3 ≠ 0 := hu.ne 3
  have w466624 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 w350953
  have hd : ∀ a : F, w (a / u 3) = w a / w (u 3) := fun a => map_div₀ w a (u 3)
  have hlt : ∀ a : F, w a < w (u 3) → w (a / u 3) < 1 := fun a ha => by
    rw [hd, div_lt_one₀ (zero_lt_iff.2 w466624)]
    exact ha
  have hmono : Monotone fun t : Γ => t / w (u 3) := fun s t hst => by
    simp only [div_eq_mul_inv]
    exact mul_le_mul_left hst _
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rwa [Fin.sum_univ_four] at this
  have hmax : w (u 0 + u 1) = max (w (u 0)) (w (u 1)) := by
    have hle : w (u 0 + u 1) ≤ max (w (u 0)) (w (u 1)) := Valuation.map_add w _ _
    have w491648 : w (u 0 + u 1) < w (u 3) := by
      rw [w977972]
      exact lt_of_le_of_lt hle (max_lt h0 h1)
    have w112245 : w (u 1) ≤ w (u 0 + u 1) := by
      by_contra hc
      exact hN ⟨hnn, lt_of_not_ge hc, w491648⟩
    rcases lt_or_ge (w (u 1)) (w (u 0)) with hc | hc
    · rw [Valuation.map_add_eq_of_lt_left w hc, max_eq_left hc.le]
    · rw [max_eq_right hc]
      exact le_antisymm (hle.trans (max_eq_right hc).le) w112245
  refine ⟨div_ne_zero (hu.ne 0) w350953, div_ne_zero (hu.ne 1) w350953, hlt _ (by rw [w977972]; exact h0),
    hlt _ (by rw [w977972]; exact h1), ?_, ?_⟩
  · rw [← add_div, hd, hd, hd, hmax]
    exact hmono.map_max
  · field_simp
    linear_combination hsum

theorem w256121 {F : Type} [Field F] (a0 a2 a3 f1 f2 w802905 w538570 w179563 w413218 w225275 : F)
    (h2 : a2 ≠ 0) (h3 : a3 ≠ 0) :
    (a0 * f1 / a2 ^ 2 + w802905 * (w538570 + w179563) / a2) - (a0 * f2 / a3 ^ 2 + w413218 * (w538570 + w225275) / a3) =
      ((a0 / a3 * f1 / (a2 / a3) ^ 2 + w802905 * (w538570 + w179563) / (a2 / a3)) -
        (a0 / a3 * f2 + w413218 * (w538570 + w225275))) / a3 := by
  field_simp

theorem w965782 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (h23 : w (u 2) = w (u 3)) (H : F) :
    v885041 w u (H / u 3) = (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * w H ^ 7) ^ 7 := by
  have h0 := hu 0
  have h1 := hu 1
  have h2 := hu 2
  have h3 := hu 3
  have e : (∏ i, u i) ^ 2 * (H / u 3) ^ 7 / u 0 =
      u 0 / u 3 * (u 1 / u 3) ^ 2 * (u 2 / u 3) ^ 2 * H ^ 7 := by
    rw [Fin.prod_univ_four]
    field_simp
  have hr : w (u 2 / u 3) = 1 := by
    rw [Valuation.map_div, h23]
    exact div_self ((Valuation.ne_zero_iff w).2 h3)
  unfold v885041
  rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hr, one_pow, mul_one]

theorem w241774 : Val fun D u w δ q => w (u 2) = n746359 w u → w (u 3) = n746359 w u → ∀ W : Γ,
    w ((u 0 / u 3 * v489398 D δ q (-(u 1 / u 3)) (-(u 0 / u 3)) / (u 2 / u 3) ^ 2 +
        v407895 D (u 1 / u 3) * (v407895 D (u 0 / u 3 / (u 1 / u 3)) + v407895 D (u 2 / u 3)) / (u 2 / u 3)) -
      (u 0 / u 3 * v489398 D δ q (-(u 1 / u 3) / (u 2 / u 3)) (-(u 0 / u 3) / (u 2 / u 3)) +
        v407895 D (u 1 / u 3 / (u 2 / u 3)) * (v407895 D (u 0 / u 3 / (u 1 / u 3)) + v407895 D (1 / (u 2 / u 3))))) ≤
      w 2 * W →
    v885041 w u ((u 0 * v674267 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + v407895 D (u 1 / u 3) * w868153 D u / u 2) -
      ((u ∘ Equiv.swap 2 3) 0 * v674267 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) /
        (u ∘ Equiv.swap 2 3) 2 ^ 2 + v407895 D ((u ∘ Equiv.swap 2 3) 1 / (u ∘ Equiv.swap 2 3) 3) *
        w868153 D (u ∘ Equiv.swap 2 3) / (u ∘ Equiv.swap 2 3) 2)) ≤
      w 2 ^ 49 * (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * W ^ 7) ^ 7 := by
  intro K F _ _ _ _ _ D u hu w δ q _ _ _ w087697 w202155 W hW
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have a0 : (u ∘ Equiv.swap 2 3) 0 = u 0 := rfl
  have a1 : (u ∘ Equiv.swap 2 3) 1 = u 1 := rfl
  have a2 : (u ∘ Equiv.swap 2 3) 2 = u 3 := rfl
  have a3 : (u ∘ Equiv.swap 2 3) 3 = u 2 := rfl
  have e1 : v674267 D δ q (u ∘ Equiv.swap 0 2) = v489398 D δ q (-(u 1 / u 3)) (-(u 0 / u 3)) := by
    show v489398 D δ q (-u 1 / u 3) (-u 0 / u 3) = _
    rw [neg_div, neg_div]
  have e2 : w868153 D u = v407895 D (u 0 / u 3 / (u 1 / u 3)) + v407895 D (u 2 / u 3) := by
    show v407895 D (u 0 / u 1) + v407895 D (u 2 / u 3) = _
    congr 2
    field_simp
  have w694113 : v674267 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) =
      v489398 D δ q (-(u 1 / u 3) / (u 2 / u 3)) (-(u 0 / u 3) / (u 2 / u 3)) := by
    show v489398 D δ q (-u 1 / u 2) (-u 0 / u 2) = _
    congr 1 <;> field_simp
  have w033666 : v407895 D (u 1 / u 2) = v407895 D (u 1 / u 3 / (u 2 / u 3)) := by
    congr 1
    field_simp
  have w574061 : w868153 D (u ∘ Equiv.swap 2 3) =
      v407895 D (u 0 / u 3 / (u 1 / u 3)) + v407895 D (1 / (u 2 / u 3)) := by
    show v407895 D (u 0 / u 1) + v407895 D (u 3 / u 2) = _
    congr 2 <;> field_simp
  rw [a0, a1, a2, a3, e1, e2, w694113, w033666, w574061, w256121 _ _ _ _ _ _ _ _ _ _ h2 h3,
    w965782 w u hu.ne (w087697.trans w202155.symm)]
  calc (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * w _ ^ 7) ^ 7
      ≤ (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * (w 2 * W) ^ 7) ^ 7 :=
        pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hW 7)) 7
    _ = w 2 ^ 49 * (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 * W ^ 7) ^ 7 := by
        rw [mul_pow (w 2) W 7, mul_left_comm _ (w 2 ^ 7),
          mul_pow (w 2 ^ 7), ← pow_mul]

theorem w847781 (X Y w570889 w467010 w590554 J w033713 f670928 nn s w541482 : Γ) (hX : X ≤ 1) (w502759 : Y ≤ s)
    (hXs : X ≤ s) (h13 : Y * w467010 ^ 7 ≤ f670928) (w214862 : X * w570889 ^ 7 ≤ f670928)
    (w254759 : X * Y * w590554 ^ 7 ≤ nn)
    (hjs : X * Y * J ^ 7 ≤ w541482) (w513829 : w033713 ≤ max J (max w570889 w467010)) :
    X * Y ^ 2 * max (w467010 * w590554) (X * max w033713 (max w570889 w467010) ^ 2) ^ 7 ≤
      max (f670928 * nn) (max ((s * f670928) ^ 2) (w541482 ^ 2)) := by
  have hM : max w033713 (max w570889 w467010) ≤ max J (max w570889 w467010) := max_le w513829 (le_max_right _ _)
  rcases le_total (w467010 * w590554) (X * max w033713 (max w570889 w467010) ^ 2) with h | h
  · rw [max_eq_right h]
    refine (mul_le_mul' le_rfl
      (pow_le_pow_left' (mul_le_mul' le_rfl (pow_le_pow_left' hM 2)) 7)).trans ?_
    rcases max_choice J (max w570889 w467010) with e | e <;> rw [e]
    · calc X * Y ^ 2 * (X * J ^ 2) ^ 7 = (X * Y * J ^ 7) ^ 2 * X ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ w541482 ^ 2 * 1 := mul_le_mul' (pow_le_pow_left' hjs 2) (pow_le_one' hX 6)
        _ ≤ _ := by rw [mul_one]; exact le_max_of_le_right (le_max_right _ _)
    · have w344415 : f670928 ^ 2 * (1 * s ^ 2) ≤ max (f670928 * nn) (max ((s * f670928) ^ 2) (w541482 ^ 2)) := by
        rw [one_mul, mul_pow, mul_comm]; exact le_max_of_le_right (le_max_left _ _)
      rcases max_choice w570889 w467010 with e' | e' <;> rw [e']
      · calc X * Y ^ 2 * (X * w570889 ^ 2) ^ 7 = (X * w570889 ^ 7) ^ 2 * (X ^ 6 * Y ^ 2) := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ f670928 ^ 2 * (1 * s ^ 2) := mul_le_mul' (pow_le_pow_left' w214862 2)
              (mul_le_mul' (pow_le_one' hX 6) (pow_le_pow_left' w502759 2))
          _ ≤ _ := w344415
      · calc X * Y ^ 2 * (X * w467010 ^ 2) ^ 7 = (Y * w467010 ^ 7) ^ 2 * (X ^ 6 * X ^ 2) := by
              simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ f670928 ^ 2 * (1 * s ^ 2) := mul_le_mul' (pow_le_pow_left' h13 2)
              (mul_le_mul' (pow_le_one' hX 6) (pow_le_pow_left' hXs 2))
          _ ≤ _ := w344415
  · rw [max_eq_left h]
    calc X * Y ^ 2 * (w467010 * w590554) ^ 7 = (Y * w467010 ^ 7) * (X * Y * w590554 ^ 7) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ f670928 * nn := mul_le_mul' h13 w254759
      _ ≤ _ := le_max_left _ _

theorem w058729 : Val fun D u w δ _ => o153732 D w u < f670928 D w u → ¬ w623087 D w u →
    w (u 0) < n746359 w u → w (u 1) < n746359 w u → w (u 2) = n746359 w u → w (u 3) = n746359 w u →
    (w (u 0 / u 3) * w (u 1 / u 3) ^ 2 *
      max (w (v407895 D (u 1 / u 3)) * w (v407895 D (u 0 / u 3) - v407895 D (u 1 / u 3)))
        (w (u 0 / u 3) * max (w (w403562 D δ (u 0 / u 3) (u 1 / u 3))) (max (w (v407895 D (u 0 / u 3))) (w (v407895 D (u 1 / u 3)))) ^ 2) ^ 7) ^ 7 ≤
      w450672 D w δ u := by
  intro K F _ _ _ _ _ D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' w977972
  obtain ⟨hx, hy, hx1, hy1, hb, -⟩ :=
    w765114 K F D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' w977972
  have w713276 := hu.ne
  have hu0 := w713276 0
  have hu1 := w713276 1
  have hu3 := w713276 3
  have hA : n746359 w u ≠ 0 := by rw [← w977972]; exact (Valuation.ne_zero_iff w).2 (w713276 3)
  have w279899 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (_root_.map_ne_zero _).2 two_ne_zero
  have w269440 : ∀ (a : F) (n : ℕ), w a / n746359 w u ^ n = w (a / u 3 ^ n) := fun a n => by
    rw [map_div₀, map_pow, w977972]
  have w210787 : pp D w u 1 3 = w (u 1 / u 3) * w (v407895 D (u 1 / u 3)) ^ 7 := by
    unfold w439130.w559789.pp
    rw [w269440, ← map_pow, ← map_mul]
    congr 1
    field_simp
  have w061671 : pp D w u 0 3 = w (u 0 / u 3) * w (v407895 D (u 0 / u 3)) ^ 7 := by
    unfold w439130.w559789.pp
    rw [w269440, ← map_pow, ← map_mul]
    congr 1
    field_simp
  have w430807 : v407895 D (u 0 / u 1) = v407895 D (u 0 / u 3) - v407895 D (u 1 / u 3) := by
    rw [w423579 D (w713276 0) (w713276 1), w423579 D (w713276 0) (w713276 3),
      w423579 D (w713276 1) (w713276 3)]
    ring
  have w248954 : pp D w u 0 1 =
      w (u 0 / u 3) * w (u 1 / u 3) * w (v407895 D (u 0 / u 3) - v407895 D (u 1 / u 3)) ^ 7 := by
    unfold w439130.w559789.pp
    rw [w430807, w269440, ← map_pow, ← map_mul, ← map_mul]
    congr 1
    field_simp
  have hep : ∀ i j, pp D w u i j ≤ f670928 D w u := fun i j => by
    unfold w439130.w559789.f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have w020070 : pp D w u 0 1 ≤ o153732 D w u := by
    unfold w439130.w559789.o153732
    exact le_max_left _ _
  have hs : w (u 0 + u 1) / n746359 w u = w (u 0 / u 3 + u 1 / u 3) := by
    rw [← add_div, map_div₀, w977972]
  have w890153 : v081207 w u = w (u 0 / u 3 + u 1 / u 3) := by
    unfold w439130.w469703.v081207
    rw [h2', w977972, max_self, min_eq_left (max_lt h0 h1).le, hb, map_div₀, map_div₀, w977972]
    rcases le_total (w (u 0)) (w (u 1)) with h | h
    · rw [max_eq_right h, max_eq_right (by
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' h le_rfl)]
    · rw [max_eq_left h, max_eq_left (by
        rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' h le_rfl)]
  have hs0 : w (u 0 / u 3 + u 1 / u 3) ≠ 0 := by
    refine (Valuation.ne_zero_iff w).2 ?_
    rw [← add_div]
    exact div_ne_zero (hu.off 0 1 (by decide)) (w713276 3)
  have w513829 : w (w403562 D δ (u 0 / u 3) (u 1 / u 3)) ≤ max (w (w403562 D δ (1 / (u 1 / u 3))
      (u 0 / u 3 / (u 1 / u 3)))) (max (w (v407895 D (u 0 / u 3))) (w (v407895 D (u 1 / u 3)))) := by
    obtain ⟨-, -, w569935⟩ := w387980 D w δ hap w279899
    have h3 := w569935 _ _ hx hy
    have e : w403562 D δ (u 0 / u 3) (u 1 / u 3) = (w403562 D δ (u 0 / u 3) (u 1 / u 3) -
        w403562 D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3))) +
        w403562 D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3)) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le (h3.trans (le_max_right _ _)) (le_max_left _ _))
  have hjs : w541482 D w δ u = w (u 0 / u 3) * w (u 1 / u 3) *
      w (w403562 D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3))) ^ 7 := by
    unfold w439130.w559789.w541482
    rw [if_neg hN, if_neg (ne_of_lt h0)]
    unfold w439130.w559789.w648164
    have hac : w439130.w469703.w023256 u =
        u ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) := by
      funext i
      fin_cases i <;> rfl
    have hnA : n746359 w (w439130.w469703.w023256 u) = n746359 w u := by rw [hac, w641135]
    have w728137 : (∏ i, w439130.w469703.w023256 u i) = u 0 * u 1 * u 2 * u 3 := by
      rw [Fin.prod_univ_four]
      show u 2 * u 3 * u 0 * u 1 = _
      ring
    have a1 : w439130.w469703.w023256 u 1 = u 3 := rfl
    have a2 : w439130.w469703.w023256 u 2 = u 0 := rfl
    have a3 : w439130.w469703.w023256 u 3 = u 1 := rfl
    have w572148 : u 3 / u 1 = 1 / (u 1 / u 3) := by field_simp
    have w704676 : u 0 / u 1 = u 0 / u 3 / (u 1 / u 3) := by field_simp
    have key : ∀ j : F, u 0 * u 1 * u 2 * u 3 * j ^ 7 / u 3 ^ 4 =
        u 0 / u 3 * (u 1 / u 3) * (u 2 / u 3) * j ^ 7 := fun j => by field_simp
    have w803544 : w (u 2 / u 3) = 1 := by rw [map_div₀, h2', w977972, div_self hA]
    rw [hnA, w728137, a1, a2, a3, w572148, w704676, w269440, key, map_mul, map_mul, map_mul, map_pow, w803544,
      mul_one]
  have w359813 := w847781 (w (u 0 / u 3)) (w (u 1 / u 3)) (w (v407895 D (u 0 / u 3)))
    (w (v407895 D (u 1 / u 3))) (w (v407895 D (u 0 / u 3) - v407895 D (u 1 / u 3)))
    (w (w403562 D δ (1 / (u 1 / u 3)) (u 0 / u 3 / (u 1 / u 3))))
    (w (w403562 D δ (u 0 / u 3) (u 1 / u 3))) (f670928 D w u) (o153732 D w u) (w (u 0 / u 3 + u 1 / u 3))
    (w541482 D w δ u) hx1.le (by rw [hb]; exact le_max_right _ _) (by rw [hb]; exact le_max_left _ _)
    (by rw [← w210787]; exact hep 1 3) (by rw [← w061671]; exact hep 0 3)
    (by rw [← w248954]; exact w020070) hjs.symm.le w513829
  refine (pow_le_pow_left' w359813 7).trans ?_
  unfold w439130.w559789.w450672
  rw [hs, w890153]
  have e2 : w (u 0 / u 3 + u 1 / u 3) ^ 7 * f670928 D w u ^ 2 / w (u 0 / u 3 + u 1 / u 3) ^ 5 =
      (w (u 0 / u 3 + u 1 / u 3) * f670928 D w u) ^ 2 := by
    rw [show w (u 0 / u 3 + u 1 / u 3) ^ 7 = w (u 0 / u 3 + u 1 / u 3) ^ 5 *
      w (u 0 / u 3 + u 1 / u 3) ^ 2 by rw [← pow_add], mul_assoc,
      mul_div_cancel_left₀ _ (pow_ne_zero 5 hs0), mul_pow]
  rw [e2]
  rcases max_choice (f670928 D w u * o153732 D w u)
      (max ((w (u 0 / u 3 + u 1 / u 3) * f670928 D w u) ^ 2) (w541482 D w δ u ^ 2)) with e | e <;> rw [e]
  · exact le_max_of_le_left (le_max_left _ _)
  · rcases max_choice ((w (u 0 / u 3 + u 1 / u 3) * f670928 D w u) ^ 2) (w541482 D w δ u ^ 2)
      with e' | e' <;> rw [e']
    · exact le_max_of_le_left (le_max_right _ _)
    · rw [← pow_mul]
      exact le_max_of_le_right (le_max_right _ _)

end w770290

theorem w830446 : w851393 → v652425 → Val fun D u w δ q => o153732 D w u < f670928 D w u →
    ¬ w623087 D w u → w (u 0) < n746359 w u → w (u 1) < n746359 w u → w (u 2) = n746359 w u →
    w (u 3) = n746359 w u →
    v885041 w u ((u 0 * v674267 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 + v407895 D (u 1 / u 3) * w868153 D u / u 2) -
      ((u ∘ Equiv.swap 2 3) 0 * v674267 D δ q ((u ∘ Equiv.swap 2 3) ∘ Equiv.swap 0 2) /
        (u ∘ Equiv.swap 2 3) 2 ^ 2 + v407895 D ((u ∘ Equiv.swap 2 3) 1 / (u ∘ Equiv.swap 2 3) 3) *
        w868153 D (u ∘ Equiv.swap 2 3) / (u ∘ Equiv.swap 2 3) 2)) ≤ w 2 ^ 49 * w450672 D w δ u := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' w977972
  obtain ⟨hx, hy, hx1, hy1, hb, hr⟩ :=
    w770290.w765114 K F D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' w977972
  have hH := w770290.w902918 hA.2.1 K F D u hu w δ q h2 hap hfr _ _ _ hx hy hx1 hy1 hb hr
  refine (w770290.w241774 K F D u hu w δ q h2 hap hfr h2' w977972 _ hH).trans ?_
  exact mul_le_mul' le_rfl
    (w770290.w058729 K F D u hu w δ q h2 hap hfr hnn hN h0 h1 h2' w977972)

theorem w770290 : w851393 → v652425 → Val fun D u w δ q => ∀ i, o153732 D w (w694462 i u) < f670928 D w u →
    (∀ j, ¬ w623087 D w (w694462 j u)) → w (u 0) < n746359 w u →
    ∀ (σ : Equiv.Perm (Fin 4)) E E', σ 0 = 0 → w293445 D w δ q u E → w293445 D w δ q (u ∘ σ) E' →
      v885041 w u (E - E') ≤ w 2 ^ 49 * w450672 D w δ (w694462 i u) := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ hE w745764
  have hle := w046069 w u
  rcases hE with ⟨hN, -⟩ | ⟨-, ⟨w918091, -⟩ | ⟨-, h2', w977972, rfl⟩⟩
  · exact absurd (by rw [w944059]; exact hN) (hnn 0)
  · exact absurd w918091 (ne_of_lt h0)
  have hsum : ∀ k, w (u k) = n746359 w u → w (u 0 + u k) = n746359 w u := fun k hk => by
    rw [Valuation.map_add_eq_of_lt_right w (by rw [hk]; exact h0), hk]
  have t0 : ∀ j : Fin 3, w694462 j u 0 = u 0 := fun j => by
    simp only [w694462, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j).symm]
  have t1 : ∀ j : Fin 3, w694462 j u 1 = u j.succ := fun j => by simp [w694462]
  have w750667 : w (w694462 i u 0 + w694462 i u 1) ≠ n746359 w u := fun hj => by
    have w573381 : w897359 D (w694462 i u) := w274894 D u hu _
    have hn : n746359 w (w694462 i u) = n746359 w u := w641135 w u _
    have h' := w840144 D w (w694462 i u) w573381 (hj.trans hn.symm)
    have he : f670928 D w (w694462 i u) = f670928 D w u := w847387 D w u _
    rw [he] at h'
    exact absurd hi (not_lt.2 h')
  have w802658 : i = 0 := by
    by_contra w713276
    apply w750667
    rw [t0, t1]
    apply hsum
    fin_cases i
    · exact absurd rfl w713276
    · simpa using h2'
    · simpa using w977972
  subst w802658
  rw [w944059] at hi ⊢
  have h1 : w (u 1) < n746359 w u := by
    refine lt_of_le_of_ne (hle 1) fun h1 => w750667 ?_
    rw [t0, t1]
    exact hsum _ h1
  have w070485 : ¬ w623087 D w u := by simpa [w944059] using hnn 0
  rcases w538697 σ hσ with rfl | rfl | ⟨hs1, w249091⟩
  · rcases w745764 with ⟨hN', -⟩ | ⟨-, ⟨w918091, -⟩ | ⟨-, -, -, rfl⟩⟩
    · exact absurd (by simpa using hN') w070485
    · exact absurd (by simpa [w641135] using w918091) (ne_of_lt h0)
    · simp only [Equiv.Perm.coe_one, Function.comp_id, sub_self, w016002]
      exact zero_le
  · rcases w745764 with ⟨hN', -⟩ | ⟨-, ⟨w918091, -⟩ | ⟨-, -, -, rfl⟩⟩
    · exfalso
      apply w070485
      refine ⟨hi, ?_, ?_⟩
      · simpa [Equiv.swap_apply_def] using hN'.2.1
      · exact (lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt h0 h1)).trans_eq w977972.symm
    · exfalso
      have e0 : (u ∘ Equiv.swap (2 : Fin 4) 3) 0 = u 0 := by simp [Equiv.swap_apply_def]
      rw [e0, w641135] at w918091
      exact ne_of_lt h0 w918091
    · exact w830446 hA hS K F D u hu w δ q h2 hap hfr hi w070485 h0 h1 h2' w977972
  · have hσ1 : w (u (σ 1)) = n746359 w u := by
      rcases hs1 with h | h <;> rw [h]
      exacts [h2', w977972]
    exfalso
    rcases w745764 with ⟨hN', -⟩ | ⟨-, ⟨w918091, -⟩ | ⟨-, w155332, w249260, -⟩⟩
    · have h' := hN'.2.1
      simp only [Function.comp_apply, hσ] at h'
      rw [hsum _ hσ1, hσ1] at h'
      exact lt_irrefl _ h'
    · simp only [Function.comp_apply, hσ, w641135] at w918091
      exact ne_of_lt h0 w918091
    · rw [w641135] at w155332 w249260
      simp only [Function.comp_apply] at w155332 w249260
      rcases w249091 with h | h
      · rw [h] at w155332
        exact ne_of_lt h1 w155332
      · rw [h] at w249260
        exact ne_of_lt h1 w249260

end w902381

theorem w902381 : w419456 := by
  refine w902381.w452647 ?_
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hap hfr E hE
  have hsup : ∀ k, w648164 D w δ (u ∘ Equiv.swap 0 k) ≤
      Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k) := fun k =>
    Finset.le_sup (f := fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k)
  have w602298 : w648164 D w δ u ≤ Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k) := by
    simpa using hsup 0
  have w830813 : w623087 D w u → w492462 D w δ u = w450672 D w δ u := fun hN =>
    (hS K F D u hu w δ q h2 hap hfr).2.2 hN.1
  refine ⟨?_, ?_⟩
  · by_cases hz : w381277 D w u
    · rcases hE with ⟨hN, rfl⟩ | ⟨hnn, ⟨h0, rfl⟩ | ⟨h0, h2', w977972, rfl⟩⟩
      · rw [w830813 hN, w902381.w071038 K F D u hu δ q]
        exact w902381.w140516 hA hS K F D u hu w δ q h2 hap hfr hN
      · obtain ⟨i, hi⟩ := hz
        rw [w902381.w649737 hS D u hu w δ q h2 hap hfr i hi]
        exact w902381.w755314 hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0
      · obtain ⟨i, hi⟩ := hz
        rw [w902381.w649737 hS D u hu w δ q h2 hap hfr i hi]
        exact w902381.w225058 hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0 h2' w977972
    · rw [w439130.w559789.w492462, dif_neg hz]
      rcases hE with ⟨hN, -⟩ | ⟨-, ⟨h0, rfl⟩ | ⟨-, h2', w977972, rfl⟩⟩
      · exact absurd (w902381.w852126 D w u hN) hz
      · exact (w902381.w051253 K F D u hu w δ q h2 hap hfr h0).trans
          (pow_le_pow_left' (max_le_max le_rfl w602298) 14)
      · exact (w902381.w503374 K F D u hu w δ q h2 hap hfr h2' w977972).trans
          (pow_le_pow_left' (max_le_max le_rfl (hsup 2)) 14)
  · intro σ E' hσ w745764
    by_cases hz : w381277 D w u
    · by_cases hN : w623087 D w u
      · have w214820 : E = w057948 D δ q u / u 0 := by
          rcases hE with ⟨-, h⟩ | ⟨hnn, -⟩
          · exact h
          · exact absurd (by rw [w902381.w944059]; exact hN) (hnn 0)
        subst w214820
        obtain ⟨w417284, w688451⟩ := w902381.w325546 K F D u hu w δ q h2 hap hfr hN σ hσ
        rcases w745764 with ⟨hN', rfl⟩ | ⟨hnn', -⟩
        · rcases w417284 hN' with rfl | rfl
          · simp only [Equiv.Perm.coe_one, Function.comp_id, sub_self, w902381.w016002]
            exact zero_le
          · rw [w830813 hN]
            have h0 : (u ∘ Equiv.swap (2 : Fin 4) 3) 0 = u 0 := by
              simp [Equiv.swap_apply_of_ne_of_ne]
            rw [h0]
            exact w902381.w196488 hA hS K F D u hu w δ q h2 hap hfr hN
        · obtain ⟨j, hj⟩ := w688451
          exact absurd hj (hnn' j)
      · rcases hE with ⟨hN', -⟩ | ⟨hnn, w076856⟩
        · exact absurd hN' hN
        · obtain ⟨i, hi⟩ := hz
          rw [w902381.w649737 hS D u hu w δ q h2 hap hfr i hi]
          rcases eq_or_lt_of_le (w902381.w046069 w u 0) with h0 | h0
          · exact w902381.w750451 hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ
              (Or.inr ⟨hnn, w076856⟩) w745764
          · exact w902381.w770290 hA hS K F D u hu w δ q h2 hap hfr i hi hnn h0 σ E E' hσ
              (Or.inr ⟨hnn, w076856⟩) w745764
    · rw [w439130.w559789.w492462, dif_neg hz]
      rcases eq_or_lt_of_le (w902381.w046069 w u 0) with h0 | h0
      · exact w902381.w397919 hA hS K F D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE w745764
      · exact w902381.w673205 hA hS K F D u hu w δ q h2 hap hfr hz h0 σ E E' hσ hE w745764

end w439130.w559789
