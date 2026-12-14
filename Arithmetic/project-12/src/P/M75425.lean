import P.M60413

noncomputable section

namespace w439130.w559789

open w439130.w469703 w439130.w057554 Polynomial Equiv
open Classical

namespace w734457

theorem w792865 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (x y : F) :
    v885041 w u (x + y) ≤ max (v885041 w u x) (v885041 w u y) := by
  have key : ∀ a b : F, w a ≤ w b → v885041 w u a ≤ v885041 w u b := by
    intro a b h
    simp only [v885041, map_pow, map_div₀, map_mul]
    gcongr
    all_goals exact zero_le
  rcases le_total (w x) (w y) with h | h
  · exact (key _ _ ((w.map_add x y).trans (max_le h le_rfl))).trans (le_max_right _ _)
  · exact (key _ _ ((w.map_add x y).trans (max_le le_rfl h))).trans (le_max_left _ _)

def w133080 : ℝ ×ₗ ℤ →+ ℝ ×ₗ ℤ where
  toFun x := toLex ((ofLex x).1, 0)
  map_zero' := rfl
  map_add' x y := by
    apply ofLex.injective
    ext <;> simp

theorem w283447 (x : ℝ ×ₗ ℤ) : w133080 x = toLex ((ofLex x).1, 0) := rfl

def w779208 : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative w133080)

theorem w017084 : Monotone w779208 := by
  intro x y h
  induction x using WithZero.recZeroCoe with
  | zero => simp
  | coe a =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe b =>
      rw [w779208, WithZero.map'_coe, WithZero.map'_coe, WithZero.coe_le_coe]
      rw [WithZero.coe_le_coe] at h
      have h' : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := h
      show w133080 (Multiplicative.toAdd a) ≤ w133080 (Multiplicative.toAdd b)
      rw [Prod.Lex.le_iff] at h' ⊢
      simp only [w283447, ofLex_toLex]
      rcases h' with h' | ⟨h', -⟩
      · exact Or.inl h'
      · exact Or.inr ⟨h', le_rfl⟩

theorem w635032 (x y : Γ) (h0 : x = 0 ↔ y = 0) (hl : w553964 x = w553964 y) (ho : w875373 y = 0) :
    w779208 x = y := by
  induction x using WithZero.recZeroCoe with
  | zero => rw [map_zero]; exact (h0.mp rfl).symm
  | coe a =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd (h0.mpr rfl) (by simp)
    | coe b =>
      rw [w779208, WithZero.map'_coe, WithZero.coe_inj]
      simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
        neg_eq_zero] at hl ho
      apply Multiplicative.toAdd.injective
      apply ofLex.injective
      show ofLex (w133080 (Multiplicative.toAdd a)) = ofLex (Multiplicative.toAdd b)
      rw [w283447, ofLex_toLex]
      ext
      · exact hl
      · exact ho.symm

theorem w240498 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (g : F) : w779208 (S.w d g) = S.w579066 g :=
  w635032 _ _ (by simp) (S.size d g) (S.w342915 g)

theorem w920509 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D)
    (d : S.Dir) (v : Fin 4 → F) : w623087 D S.w579066 v → w623087 D (S.w d) v := by
  have w573381 : ∀ g, w779208 (S.w d g) = S.w579066 g := w240498 S d
  have hm : Monotone w779208 := w017084
  have hA : w779208 (n746359 (S.w d) v) = n746359 S.w579066 v := by
    unfold n746359
    rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ hm (map_zero _)]
    simp only [Function.comp_def, w573381]
  have hp : ∀ i j, w779208 (w439130.w559789.pp D (S.w d) v i j) =
      w439130.w559789.pp D S.w579066 v i j := by
    intro i j
    simp only [w439130.w559789.pp, map_div₀, map_pow, w573381, hA]
  have he : w779208 (w439130.w559789.f670928 D (S.w d) v) = w439130.w559789.f670928 D S.w579066 v := by
    unfold w439130.w559789.f670928
    rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ hm (map_zero _)]
    simp only [Function.comp_def, hp]
  have hn : w779208 (w439130.w559789.o153732 D (S.w d) v) = w439130.w559789.o153732 D S.w579066 v := by
    simp only [w439130.w559789.o153732, hm.map_max, hp]
  have lt : ∀ a b : Γ, w779208 a < w779208 b → a < b :=
    fun a b h => lt_of_not_ge fun h' => h.not_ge (hm h')
  rintro ⟨h1, h2, h3⟩
  refine ⟨lt _ _ ?_, lt _ _ ?_, lt _ _ ?_⟩
  · rw [hn, he]; exact h1
  · rw [w573381, w573381]; exact h2
  · rw [w573381, w573381]; exact h3

theorem w456666 (γ : Γ) (hγ : γ ≠ 0) :
    ∃ x : Multiplicative (ℝ ×ₗ ℤ), γ = (x : Γ) ∧ w553964 γ = (ofLex (Multiplicative.toAdd x)).1 ∧
      w875373 γ = -(ofLex (Multiplicative.toAdd x)).2 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  refine ⟨x, rfl, ?_, ?_⟩
  · simp [w553964, WithZero.coe_ne_zero]
  · simp [w875373, WithZero.coe_ne_zero]

theorem w712913 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h : γ ≤ δ) : w553964 γ ≤ w553964 δ := by
  obtain ⟨x, rfl, hx, -⟩ := w456666 γ hγ
  obtain ⟨y, rfl, hy, -⟩ := w456666 δ hδ
  rw [hx, hy]
  have h1 : x ≤ y := WithZero.coe_le_coe.mp h
  have h2 : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := Multiplicative.toAdd_le.mpr h1
  rcases Prod.Lex.le_iff.mp h2 with h3 | ⟨h3, -⟩
  · exact h3.le
  · exact h3.le

theorem w893865 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h : w553964 γ ≤ w553964 δ)
    (w854569 : w875373 γ = 0) (w235450 : w875373 δ = 0) : γ ≤ δ := by
  obtain ⟨x, rfl, hx, hxo⟩ := w456666 γ hγ
  obtain ⟨y, rfl, hy, hyo⟩ := w456666 δ hδ
  rw [hx, hy] at h
  rw [hxo] at w854569
  rw [hyo] at w235450
  apply WithZero.coe_le_coe.mpr
  apply Multiplicative.toAdd_le.mp
  apply Prod.Lex.le_iff.mpr
  rcases h.lt_or_eq with h3 | h3
  · exact Or.inl h3
  · exact Or.inr ⟨h3, by omega⟩

theorem w436979 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D)
    (d : S.Dir) (v : Fin 4 → F) (i : Fin 4) : S.w d (v i) = n746359 (S.w d) v → S.w579066 (v i) = n746359 S.w579066 v := by
  intro h
  apply le_antisymm
  · exact Finset.le_sup (f := fun j => S.w579066 (v j)) (Finset.mem_univ i)
  · apply Finset.sup_le
    intro j _
    have hj : S.w d (v j) ≤ n746359 (S.w d) v :=
      Finset.le_sup (f := fun j => S.w d (v j)) (Finset.mem_univ j)
    rw [← h] at hj
    by_cases w361038 : v j = 0
    · simp [w361038]
    have w731994 : v i ≠ 0 := by
      intro h0
      apply w361038
      rw [h0, map_zero] at hj
      exact (S.w d).zero_iff.mp (le_antisymm hj zero_le)
    have hdj : S.w d (v j) ≠ 0 := (S.w d).ne_zero_iff.mpr w361038
    have hdi : S.w d (v i) ≠ 0 := (S.w d).ne_zero_iff.mpr w731994
    have hl := w712913 hdj hdi hj
    rw [S.size, S.size] at hl
    exact w893865 ((S.w579066).ne_zero_iff.mpr w361038) ((S.w579066).ne_zero_iff.mpr w731994) hl
      (S.w342915 _) (S.w342915 _)

theorem w586384 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : n746359 w (u ∘ τ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem w906389 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ τ) i j = pp D w u (τ i) (τ j) := by
  simp only [pp, w586384, Function.comp]

theorem w129451 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) :
    w439130.w559789.f670928 D w (u ∘ τ) = w439130.w559789.f670928 D w u := by
  unfold w439130.w559789.f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w906389]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ τ) c.1 c.2)
      (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa [w906389] using this

theorem w766431 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : v407895 D x⁻¹ = -v407895 D x := by
  by_cases hx : x = 0
  · simp [v407895, hx]
  · simp only [v407895, Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem w289629 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], w766431,
    Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u j) (u i)]

theorem w741646 (a b c : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    (b = swap 1 a 2 ∧ c = swap 1 a 3) ∨ (b = swap 1 a 3 ∧ c = swap 1 a 2) := by
  revert a b c
  decide

theorem w348036 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (hτ : τ 0 = 0) :
    w381277 D w (u ∘ τ) → w381277 D w u := by
  rintro ⟨i, hi⟩
  set ρ : Perm (Fin 4) := (swap 1 i.succ).trans τ with w782590
  have hρ : w694462 i (u ∘ τ) = u ∘ ρ := by
    ext k; simp [w694462, ρ]
  have w401770 : ρ 0 = 0 := by
    simp only [w782590, Equiv.trans_apply]
    rw [swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hτ]
  have w713276 : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b h e => h (ρ.injective e)
  have h1 : ρ 1 ≠ 0 := w401770 ▸ w713276 1 0 (by decide)
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, j.succ = ρ 1 := ⟨(ρ 1).pred h1, Fin.succ_pred _ _⟩
  refine ⟨j, ?_⟩
  rw [hρ, w129451] at hi
  have e1 : w439130.w559789.o153732 D w (u ∘ ρ) = max (pp D w u 0 (ρ 1)) (pp D w u (ρ 2) (ρ 3)) := by
    simp only [w439130.w559789.o153732, w906389, w401770]
  have e2 : w439130.w559789.o153732 D w (w694462 j u) =
      max (pp D w u 0 (ρ 1)) (pp D w u (swap 1 (ρ 1) 2) (swap 1 (ρ 1) 3)) := by
    have : w694462 j u = u ∘ (swap 1 j.succ : Perm (Fin 4)) := rfl
    rw [this]
    simp only [w439130.w559789.o153732, w906389, hj]
    rw [swap_apply_of_ne_of_ne (by decide) (hj ▸ Fin.succ_ne_zero j).symm, swap_apply_left]
  have w694113 : w439130.w559789.o153732 D w (w694462 j u) = w439130.w559789.o153732 D w (u ∘ ρ) := by
    rw [e1, e2]
    rcases w741646 (ρ 1) (ρ 2) (ρ 3) h1 (w401770 ▸ w713276 2 0 (by decide))
      (w401770 ▸ w713276 3 0 (by decide)) (w713276 1 2 (by decide)) (w713276 1 3 (by decide))
      (w713276 2 3 (by decide)) with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · rw [hb, hc]
    · rw [hb, hc, w289629 D w u (swap 1 (ρ 1) 3)]
  rw [w694113]
  exact hi

theorem w421425 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ) (two : (2 : F) ≠ 0)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (w403562 D δ (-x) (-y)) ≤ max (w (w403562 D δ x y)) (max (w (v407895 D x)) (w (v407895 D y))) := by
  have h2 : w 2 ≠ 0 := by simpa using two
  have w522544 : δ 0 = 0 := by
    have := hδ.add 0 0
    simpa using this
  have hneg : ∀ z : F, w (δ (-z) + δ z) ≤ w 2 * w z := by
    intro z
    have := hδ.add z (-z)
    rw [add_neg_cancel, w522544, Valuation.map_neg, max_self, ← Valuation.map_neg] at this
    simpa [add_comm] using this
  set e1 := δ (-x) + δ x with he1
  set e2 := δ (-y) + δ y with w441559
  have key : w403562 D δ (-x) (-y) = w403562 D δ x y + ((e2 / y) * v407895 D x - (e1 / x) * v407895 D y) / 2 := by
    have a1 : δ (-x) = e1 - δ x := by rw [he1]; ring
    have a2 : δ (-y) = e2 - δ y := by rw [w441559]; ring
    simp only [w403562, symbol, v407895, map_neg, a1, a2]
    field_simp
    ring
  have b : ∀ (e z t : F), z ≠ 0 → w e ≤ w 2 * w z → w (e / z * t) ≤ w 2 * w t := by
    intro e z t hz he
    have hz' : w z ≠ 0 := by simpa using hz
    rw [map_mul, Valuation.map_div, div_eq_mul_inv]
    calc w e * (w z)⁻¹ * w t ≤ w 2 * w z * (w z)⁻¹ * w t := by gcongr
      _ = w 2 * w t := by rw [mul_assoc (w 2), mul_inv_cancel₀ hz', mul_one]
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr h2)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · calc _ ≤ w 2 * w (v407895 D x) := b _ _ _ hy (hneg y)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_left _ _
  · calc _ ≤ w 2 * w (v407895 D y) := b _ _ _ hx (hneg x)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_right _ _

theorem w983845 (hA : w851393) (hS : v652425) (hN : w558669) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (w190203 : w702175 S.w579066 S.δ0 q0) (hq : ∀ d, w702175 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ w623087 D (S.w d) (w694462 i (u ∘ σ)))) (h2 : (S.w d) ((u ∘ σ) 0) = n746359 (S.w d) (u ∘ σ))
    (w860464 : (∀ i, ¬ w623087 D S.w579066 (w694462 i (u ∘ σ)))) (h2' : S.w579066 ((u ∘ σ) 0) = n746359 S.w579066 (u ∘ σ))
    (hz : ¬ w381277 D S.w579066 u) :
    v885041 S.w579066 u ((v674267 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (v674267 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.w579066 2 ^ 49 * w492462 D S.w579066 S.δ0 u := by
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have two : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rw [map_ofNat, map_zero] at h
    exact h
  have w047883 := hS K F D u hu S.w579066 S.δ0 q0 h2 S.w121116 w190203
  have w606045 : n746359 S.w579066 (u ∘ σ) = n746359 S.w579066 u := w586384 _ _ _
  have w525928 : ¬ w381277 D S.w579066 (u ∘ σ) := fun h => hz (w348036 D S.w579066 u σ hσ h)
  have w181890 : w439130.w559789.w492462 D S.w579066 S.δ0 u = (max (w439130.w559789.f670928 D S.w579066 (u ∘ σ))
      (Finset.univ.sup fun k => w648164 D S.w579066 S.δ0 ((u ∘ σ) ∘ swap 0 k))) ^ 14 := by
    rw [← w047883.2.1 σ]
    simp only [w439130.w559789.w492462, w525928, ↓reduceDIte]
  set v := u ∘ σ with w573381
  set M := max (w439130.w559789.f670928 D S.w579066 v) (Finset.univ.sup fun k => w648164 D S.w579066 S.δ0 (v ∘ swap 0 k))
    with hM
  set w := S.w579066 with hw
  set N := n746359 w u with hN
  have w879684 : ∀ i, v i ≠ 0 := fun i => hu.ne (σ i)
  have w961853 : v 0 = u 0 := by simp [w573381, hσ]
  have hw0 : w (v 0) = N := h2'.trans w606045
  have w595136 : N ≠ 0 := by rw [← hw0]; simpa using w879684 0
  have w128625 : 0 < N := zero_lt_iff.mpr w595136
  have hle : ∀ i, w (v i) ≤ N := fun i =>
    w606045 ▸ Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have w728137 : ∏ i, u i = ∏ i, v i := (Equiv.prod_comp σ u).symm
  set P := w (∏ i, v i) with hP
  have w368823 : P = N * w (v 1) * w (v 2) * w (v 3) := by
    rw [hP, Fin.prod_univ_four, map_mul, map_mul, map_mul, hw0]
  set x := v 1 / v 3 with hx
  set y := v 2 / v 3 with hy
  have hx0 : x ≠ 0 := div_ne_zero (w879684 1) (w879684 3)
  have hy0 : y ≠ 0 := div_ne_zero (w879684 2) (w879684 3)
  set s := max (w (w403562 D S.δ0 x y)) (max (w (v407895 D x)) (w (v407895 D y))) with hs
  have w210497 : P * w (w403562 D S.δ0 x y) ^ 7 / N ^ 4 ≤ M := by
    have e : w648164 D w S.δ0 v = P * w (w403562 D S.δ0 x y) ^ 7 / N ^ 4 := by
      simp only [w648164, map_mul, map_pow, w606045, hP, hx, hy]
    rw [← e]
    refine le_trans ?_ (le_max_right _ _)
    have := Finset.le_sup (f := fun k => w648164 D w S.δ0 (v ∘ swap 0 k)) (Finset.mem_univ 0)
    simpa using this
  have tom : ∀ a b : Fin 4, (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) →
      P * w (v407895 D (v a / v 3)) ^ 7 / N ^ 4 ≤ M := by
    intro a b hab
    have hep : pp D w v a 3 ≤ M := by
      refine le_trans ?_ (le_max_left _ _)
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (a, 3))
    refine le_trans ?_ hep
    have w157577 : pp D w v a 3 = w (v a) * w (v 3) * w (v407895 D (v a / v 3)) ^ 7 / N ^ 2 := by
      simp only [pp, map_mul, map_pow, w606045]
    rw [w157577, w368823]
    have e : N * w (v 1) * w (v 2) * w (v 3) = N * w (v a) * w (v b) * w (v 3) := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · rw [mul_assoc N, mul_comm (w (v 1)), ← mul_assoc N]
    rw [e]
    have e2 : N * w (v a) * w (v b) * w (v 3) * w (v407895 D (v a / v 3)) ^ 7 / N ^ 4 =
        w (v a) * w (v 3) * w (v407895 D (v a / v 3)) ^ 7 / N ^ 2 * (w (v b) / N) := by
      field_simp
    rw [e2]
    calc _ ≤ w (v a) * w (v 3) * w (v407895 D (v a / v 3)) ^ 7 / N ^ 2 * 1 := by
          gcongr
          exact (div_le_iff₀ w128625).2 (by simpa using hle b)
      _ = _ := mul_one _
  have w370229 : P * w (v407895 D x) ^ 7 / N ^ 4 ≤ M := tom 1 2 (Or.inl ⟨rfl, rfl⟩)
  have ty : P * w (v407895 D y) ^ 7 / N ^ 4 ≤ M := tom 2 1 (Or.inr ⟨rfl, rfl⟩)
  have w684822 : P * s ^ 7 / N ^ 4 ≤ M := by
    have hc : s = w (w403562 D S.δ0 x y) ∨ s = w (v407895 D x) ∨ s = w (v407895 D y) := by
      rcases max_choice (w (w403562 D S.δ0 x y)) (max (w (v407895 D x)) (w (v407895 D y))) with h | h
      · exact Or.inl (hs.trans h)
      · rcases max_choice (w (v407895 D x)) (w (v407895 D y)) with h' | h'
        · exact Or.inr (Or.inl ((hs.trans h).trans h'))
        · exact Or.inr (Or.inr ((hs.trans h).trans h'))
    rcases hc with e | e | e <;> rw [e] <;> assumption
  have w240261 : size D w S.δ0 (-v 1 / v 3) (-v 2 / v 3) ≤ s := by
    have w911259 : ∀ z : F, v407895 D (-z) = v407895 D z := fun z => by simp [v407895, neg_div_neg_eq]
    rw [neg_div, neg_div]
    unfold size
    rw [w911259, w911259]
    exact max_le (w421425 D w S.δ0 (by simpa using S.w121116) two x y hx0 hy0)
      (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)))
  have hU := hA.2.2.2 K F D u hu S q0 q hB w190203 hq d (-v 1 / v 3) (-v 2 / v 3)
    (div_ne_zero (neg_ne_zero.mpr (w879684 1)) (w879684 3))
    (div_ne_zero (neg_ne_zero.mpr (w879684 2)) (w879684 3))
  have hXY : w (v674267 D S.δ0 q0 v - v674267 D (S.δ d) (q d) v) ≤ w 2 * s ^ 2 := by
    rw [Valuation.map_sub_swap]
    exact hU.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le w240261 2))
  rw [w181890]
  unfold v885041
  rw [← sub_div, w961853, w728137]
  have w694113 : w ((∏ i, v i) ^ 2 * ((v674267 D S.δ0 q0 v - v674267 D (S.δ d) (q d) v) / u 0) ^ 7 / u 0) =
      P ^ 2 * w (v674267 D S.δ0 q0 v - v674267 D (S.δ d) (q d) v) ^ 7 / N ^ 8 := by
    rw [← w961853]
    simp only [map_mul, map_pow, Valuation.map_div, hw0, hP]
    field_simp
  rw [w694113]
  have w033666 : P ^ 2 * (w 2 * s ^ 2) ^ 7 / N ^ 8 = w 2 ^ 7 * (P * s ^ 7 / N ^ 4) ^ 2 := by
    field_simp
  calc (P ^ 2 * w (v674267 D S.δ0 q0 v - v674267 D (S.δ d) (q d) v) ^ 7 / N ^ 8) ^ 7
      ≤ (P ^ 2 * (w 2 * s ^ 2) ^ 7 / N ^ 8) ^ 7 :=
        pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right
          (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hXY 7)) zero_le) 7
    _ = w 2 ^ 49 * (P * s ^ 7 / N ^ 4) ^ 14 := by rw [w033666, mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ w 2 ^ 49 * M ^ 14 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le w684822 14)

theorem w411463 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : v407895 D (g * h) = v407895 D g + v407895 D h := by
  simp only [v407895, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem w144119 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : v407895 D (-g) = v407895 D g := by
  simp only [v407895, Derivation.map_neg, neg_div_neg_eq]

theorem w346946 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    w (v407895 D (b / a)) = w (v407895 D (a / b)) := by
  have e := w411463 D (div_ne_zero ha hb) (div_ne_zero hb ha)
  rw [show a / b * (b / a) = 1 by field_simp] at e
  have e1 : v407895 D (1 : F) = 0 := by simp [v407895]
  rw [e1] at e
  have : v407895 D (b / a) = - v407895 D (a / b) := by linear_combination -e
  rw [this, Valuation.map_neg]

theorem w671476 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    v407895 D (x / y) = v407895 D (x / z) - v407895 D (y / z) := by
  have e := w411463 D (div_ne_zero hx hy) (div_ne_zero hy hz)
  rw [show x / y * (y / z) = x / z by field_simp] at e
  rw [e]; ring

theorem w204681 {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0)
    (a b c d : F) (ha : w a ≤ w 2) (hb : w b ≤ w 2) :
    w ((a * c + b * d) / 2) ≤ max (w c) (w d) := by
  have w503105 : 0 < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  rw [map_div₀, div_le_iff₀ w503105]
  refine (Valuation.map_add w _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_left _ _) ha
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_right _ _) hb

theorem w710990 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) : δ 0 = 0 := by
  have h := hap.add 0 0
  simp only [add_zero, map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff] at h
  linear_combination -h

theorem w057523 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) {A : F} (hA : A ≠ 0) : w ((δ (-A) + δ A) / A) ≤ w 2 := by
  have h := hap.add A (-A)
  rw [add_neg_cancel, w710990 w δ hap, Valuation.map_neg, max_self,
    Nat.cast_ofNat] at h
  have hA' : 0 < w A := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hA)
  rw [map_div₀, div_le_iff₀ hA']
  rw [show (0 : F) - δ A - δ (-A) = -(δ (-A) + δ A) by ring, Valuation.map_neg] at h
  exact h

theorem w170121 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {A B : F}
    (hA : A ≠ 0) (hB : B ≠ 0) :
    w (w403562 D δ (-A) (-B)) ≤ max (w (w403562 D δ A B)) (max (w (v407895 D A)) (w (v407895 D B))) := by
  have key : w403562 D δ (-A) (-B) = w403562 D δ A B +
      ((-((δ (-A) + δ A) / A)) * v407895 D B + ((δ (-B) + δ B) / B) * v407895 D A) / 2 := by
    simp only [w403562, symbol, v407895, Derivation.map_neg]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_add w _ _).trans (max_le_max le_rfl ?_)
  refine (w204681 w h2 _ _ _ _ ?_ (w057523 w δ hap hB)).trans ?_
  · rw [Valuation.map_neg]; exact w057523 w δ hap hA
  · rw [max_comm]

theorem w921362 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (A B : F) : w403562 D δ B A = - w403562 D δ A B := by
  simp only [w403562, symbol]
  ring

theorem w615639 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (h2 : (2 : F) ≠ 0)
    {A B : F} (hA : A ≠ 0) (hB : B ≠ 0) :
    w (w403562 D δ (A / B) B⁻¹ + w403562 D δ A B) ≤ max (w (v407895 D B)) (w (v407895 D (A / B))) := by
  have key : w403562 D δ (A / B) B⁻¹ + w403562 D δ A B =
      (((δ A - A / B * δ B - B * δ (A / B)) / A) * v407895 D B +
        (-(B * δ B⁻¹ + B⁻¹ * δ B)) * v407895 D (A / B)) / 2 := by
    simp only [w403562, symbol, v407895, Derivation.leibniz_div, Derivation.leibniz_inv, smul_eq_mul]
    field_simp
    ring
  rw [key]
  have hA' : 0 < w A := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hA)
  refine w204681 w h2 _ _ _ _ ?_ ?_
  · have h := hap.mul (A / B) B
    rw [div_mul_cancel₀ A hB, Nat.cast_ofNat, ← Valuation.map_mul, div_mul_cancel₀ A hB] at h
    rw [map_div₀, div_le_iff₀ hA']
    exact h
  · have h := hap.mul B B⁻¹
    rw [mul_inv_cancel₀ hB, Nat.cast_ofNat, ← Valuation.map_mul, mul_inv_cancel₀ hB,
      Valuation.map_one, mul_one] at h
    have h1 := hap.mul 1 1
    rw [mul_one, Nat.cast_ofNat, Valuation.map_one, mul_one, mul_one, one_mul] at h1
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h1
    rw [Valuation.map_neg, show B * δ B⁻¹ + B⁻¹ * δ B = δ 1 - (δ 1 - B * δ B⁻¹ - B⁻¹ * δ B) by ring]
    exact (Valuation.map_sub w _ _).trans (max_le h1 h)

theorem w434323 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (h2 : (2 : F) ≠ 0)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    w (w403562 D δ (x / y) (z / y)) ≤
      max (w (w403562 D δ (x / z) (y / z))) (max (w (v407895 D (y / z))) (w (v407895 D (x / y)))) := by
  have h := w615639 D w δ hap h2 (div_ne_zero hx hz) (div_ne_zero hy hz)
  rw [show x / z / (y / z) = x / y by field_simp, inv_div] at h
  rw [show w403562 D δ (x / y) (z / y) = (w403562 D δ (x / y) (z / y) + w403562 D δ (x / z) (y / z)) -
    w403562 D δ (x / z) (y / z) by ring]
  refine (Valuation.map_sub w _ _).trans ?_
  rw [max_comm]
  exact max_le_max le_rfl h

theorem w096659 : ∀ a b c : Fin 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
    (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 1 ∧ c = 3) ∨ (a = 1 ∧ b = 3 ∧ c = 2) ∨
    (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 3 ∧ c = 1) ∨ (a = 3 ∧ b = 2 ∧ c = 1) := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp

theorem w211898 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (h2 : (2 : F) ≠ 0)
    (t : Fin 4 → F) (w713276 : ∀ i, t i ≠ 0) (a b c : Fin 4)
    (habc : (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 2 ∧ b = 1 ∧ c = 3) ∨ (a = 1 ∧ b = 3 ∧ c = 2) ∨
      (a = 3 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 3 ∧ c = 1) ∨ (a = 3 ∧ b = 2 ∧ c = 1)) :
    size D w δ (-t a / t c) (-t b / t c) ≤ max (w (w403562 D δ (t 1 / t 3) (t 2 / t 3)))
      (max (max (w (v407895 D (t 1 / t 2))) (w (v407895 D (t 1 / t 3)))) (w (v407895 D (t 2 / t 3)))) := by
  have hn := w170121 D w δ hap h2 (div_ne_zero (w713276 a) (w713276 c))
    (div_ne_zero (w713276 b) (w713276 c))
  have hs : size D w δ (-t a / t c) (-t b / t c) ≤ max (w (w403562 D δ (t a / t c) (t b / t c)))
      (max (w (v407895 D (t a / t c))) (w (v407895 D (t b / t c)))) := by
    unfold size
    rw [neg_div, neg_div, w144119, w144119]
    exact max_le hn (le_max_right _ _)
  refine hs.trans ?_
  have w885901 := w346946 D w (w713276 1) (w713276 2)
  have w734712 := w346946 D w (w713276 1) (w713276 3)
  have w881285 := w346946 D w (w713276 2) (w713276 3)
  have s := fun i j => congrArg w (w921362 D δ (t i / t 3) (t j / t 3))
  have s2 := fun i j => congrArg w (w921362 D δ (t i / t 2) (t j / t 2))
  have s1 := fun i j => congrArg w (w921362 D δ (t i / t 1) (t j / t 1))
  have w572948 := w434323 D w δ hap h2 (w713276 1) (w713276 2) (w713276 3)
  have w154335 := w434323 D w δ hap h2 (w713276 2) (w713276 1) (w713276 3)
  simp only [Valuation.map_neg] at s s2 s1
  rcases habc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · (try simp only [max_le_iff]); (repeat' apply And.intro)
    all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s 1 2]
    (try simp only [max_le_iff]); (repeat' apply And.intro)
    all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [w881285]
    refine max_le (w572948.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s2 1 3, w881285]
    refine max_le (w572948.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s 1 2] at w154335
    rw [w885901] at w154335
    rw [w885901, w734712]
    refine max_le (w154335.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]
  · rw [s 1 2] at w154335
    rw [w885901] at w154335
    rw [s1 2 3, w885901, w734712]
    refine max_le (w154335.trans ?_) ?_
    all_goals
      (try simp only [max_le_iff]); (repeat' apply And.intro)
      all_goals simp only [le_max_iff, le_refl, true_or, or_true]

theorem w230684 {F : Type} [Field F] (w : Valuation F Γ) (t : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : n746359 w (t ∘ π) = n746359 w t := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (t i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((t ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using this

theorem w054157 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (π : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (t ∘ π) i j = pp D w t (π i) (π j) := by
  unfold pp
  rw [w230684]
  rfl

theorem w408597 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (π : Equiv.Perm (Fin 4)) :
    w439130.w559789.f670928 D w (t ∘ π) = w439130.w559789.f670928 D w t := by
  unfold w439130.w559789.f670928
  simp only [w054157]
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w t c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w t (π c.1) (π c.2))
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa using this

theorem w211536 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) {i j : Fin 4} (hi : t i ≠ 0) (hj : t j ≠ 0) :
    pp D w t i j = pp D w t j i := by
  unfold pp
  rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_mul,
    Valuation.map_mul, Valuation.map_pow, w346946 D w hj hi, mul_comm (w (t i))]

theorem w906951 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (hs : ∑ i, t i = 0) (w713276 : ∀ i, t i ≠ 0)
    (π : Equiv.Perm (Fin 4)) (h0 : π 0 = 0) (h1 : π 1 = 1)
    (h23 : (π 2 = 2 ∧ π 3 = 3) ∨ (π 2 = 3 ∧ π 3 = 2)) : w623087 D w t → w623087 D w (t ∘ π) := by
  rintro ⟨hn, hb1, w924906⟩
  have hnn : o153732 D w (t ∘ π) = o153732 D w t := by
    unfold o153732
    rw [w054157, w054157, h0, h1]
    rcases h23 with ⟨e2, w694113⟩ | ⟨e2, w694113⟩
    · rw [e2, w694113]
    · rw [e2, w694113, w211536 D w t (w713276 3) (w713276 2)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hnn, w408597]; exact hn
  · simp only [Function.comp_apply, h0, h1]; exact hb1
  · simp only [Function.comp_apply, h0, h1]
    rcases h23 with ⟨_, w694113⟩ | ⟨_, w694113⟩
    · rw [w694113]; exact w924906
    · rw [w694113]
      rw [Fin.sum_univ_four] at hs
      have e : t 2 = -((t 0 + t 1) + t 3) := by linear_combination hs
      rw [e, Valuation.map_neg, Valuation.map_add_eq_of_lt_right w w924906]
      exact w924906

theorem w699498 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (t : Fin 4 → F) (hs : ∑ i, t i = 0) (w713276 : ∀ i, t i ≠ 0)
    (h0 : w (t 0) = n746359 w t) (w752278 : ¬ w623087 D w t) (w815141 : o153732 D w t < w439130.w559789.f670928 D w t) :
    v081207 w t ≤ w (t 0 + t 1) / n746359 w t ∧ v081207 w t ≠ 0 := by
  have pos : ∀ i, 0 < w (t i) := fun i => (Valuation.pos_iff w).2 (w713276 i)
  have hn : 0 < n746359 w t := h0 ▸ pos 0
  have le : ∀ i, w (t i) ≤ n746359 w t := fun i =>
    Finset.le_sup (f := fun i => w (t i)) (Finset.mem_univ i)
  unfold v081207
  refine ⟨?_, div_ne_zero ?_ hn.ne'⟩
  · apply div_le_div_of_nonneg_right _ zero_le
    have hc : w (t 1) ≤ w (t 0 + t 1) ∨ w (t 3) ≤ w (t 0 + t 1) := by
      by_contra hc
      simp only [not_or, not_le] at hc
      exact w752278 ⟨w815141, hc.1, hc.2⟩
    rcases hc with hc | hc
    · refine (min_le_left _ _).trans ((max_le (le 0) (le 1)).trans ?_)
      rw [← h0]
      have e : t 0 = (t 0 + t 1) - t 1 := by ring
      rw [e]
      exact (Valuation.map_sub w _ _).trans (max_le le_rfl hc) |>.trans_eq (by rw [← e])
    · refine (min_le_right _ _).trans (max_le ?_ hc)
      rw [Fin.sum_univ_four] at hs
      have e : t 2 = -((t 0 + t 1) + t 3) := by linear_combination hs
      rw [e, Valuation.map_neg]
      exact (Valuation.map_add w _ _).trans (max_le le_rfl hc)
  · exact (lt_min (lt_max_of_lt_left (pos 0)) (lt_max_of_lt_left (pos 2))).ne'

theorem w284374 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (t : Fin 4 → F) (X : F) (hs : ∑ i, t i = 0)
    (w713276 : ∀ i, t i ≠ 0) (h0 : w (t 0) = n746359 w t) (w752278 : ¬ w623087 D w t)
    (w815141 : o153732 D w t < w439130.w559789.f670928 D w t)
    (hX : w X ≤ w 2 * max (w (w403562 D δ (t 1 / t 3) (t 2 / t 3)))
      (max (max (w (v407895 D (t 1 / t 2))) (w (v407895 D (t 1 / t 3)))) (w (v407895 D (t 2 / t 3)))) ^ 2) :
    w ((∏ i, t i) ^ 2 * (X / t 0) ^ 7 / t 0) ^ 7 ≤ w 2 ^ 49 * w439130.w559789.w450672 D w δ t := by
  have hT : t 0 ≠ 0 := w713276 0
  have hn : 0 < w (t 0) := (Valuation.pos_iff w).2 hT
  have le : ∀ i, w (t i) ≤ w (t 0) := fun i =>
    (Finset.le_sup (f := fun i => w (t i)) (Finset.mem_univ i)).trans_eq h0.symm
  have gen : ∀ f : F, w X ≤ w 2 * w f ^ 2 →
      w ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0) ^ 7 ≤ w439130.w559789.w450672 D w δ t →
      w ((∏ i, t i) ^ 2 * (X / t 0) ^ 7 / t 0) ^ 7 ≤ w 2 ^ 49 * w439130.w559789.w450672 D w δ t := by
    intro f hf hz
    have e : w ((∏ i, t i) ^ 2 * (X / t 0) ^ 7 / t 0) ≤
        w (2 ^ 7 * ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0)) := by
      rw [show (2 : F) ^ 7 * ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0) =
        (∏ i, t i) ^ 2 * (2 * f ^ 2 / t 0) ^ 7 / t 0 by ring]
      simp only [map_mul, map_div₀, map_pow]
      gcongr
    calc _ ≤ w (2 ^ 7 * ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0)) ^ 7 :=
          pow_le_pow_left₀ zero_le e 7
      _ = w 2 ^ 49 * w ((∏ i, t i) ^ 2 * (f ^ 2 / t 0) ^ 7 / t 0) ^ 7 := by
          rw [map_mul, map_pow, mul_pow, ← pow_mul]
      _ ≤ _ := mul_le_mul' le_rfl hz
  obtain ⟨w890153, w863007⟩ := w699498 D w t hs w713276 h0 w752278 w815141
  have w808696 : 0 < v081207 w t ^ 5 := pow_pos (zero_lt_iff.2 w863007) 5
  have w970999 : (w439130.w559789.f670928 D w t * o153732 D w t) ^ 7 ≤ w439130.w559789.w450672 D w δ t := by
    unfold w439130.w559789.w450672; exact le_max_of_le_left (le_max_left _ _)
  have w749787 : ((w (t 0 + t 1) / n746359 w t) ^ 7 * w439130.w559789.f670928 D w t ^ 2 / v081207 w t ^ 5) ^ 7 ≤
      w439130.w559789.w450672 D w δ t := by
    unfold w439130.w559789.w450672; exact le_max_of_le_left (le_max_right _ _)
  have w700015 : w439130.w559789.w541482 D w δ t ^ 14 ≤ w439130.w559789.w450672 D w δ t := by
    unfold w439130.w559789.w450672; exact le_max_of_le_right (le_max_right _ _)
  have A2 : w439130.w559789.f670928 D w t ^ 2 * v081207 w t ^ 2 ≤
      (w (t 0 + t 1) / n746359 w t) ^ 7 * w439130.w559789.f670928 D w t ^ 2 / v081207 w t ^ 5 := by
    rw [le_div_iff₀ w808696]
    calc w439130.w559789.f670928 D w t ^ 2 * v081207 w t ^ 2 * v081207 w t ^ 5
        = w439130.w559789.f670928 D w t ^ 2 * v081207 w t ^ 7 := by rw [mul_assoc, ← pow_add]
      _ ≤ w439130.w559789.f670928 D w t ^ 2 * (w (t 0 + t 1) / n746359 w t) ^ 7 :=
          mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le w890153 7)
      _ = _ := mul_comm _ _
  have w563068 : ∀ i j, pp D w t i j = w (t i * t j * v407895 D (t i / t j) ^ 7 / t 0 ^ 2) := by
    intro i j
    unfold pp
    rw [← h0, map_div₀, map_pow]
  have hpp : ∀ i j, w (t i * t j * v407895 D (t i / t j) ^ 7 / t 0 ^ 2) ≤ w439130.w559789.f670928 D w t := by
    intro i j
    rw [← w563068]
    unfold w439130.w559789.f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w t c.1 c.2) (Finset.mem_univ (i, j))
  have w877049 : ∀ i, i = 2 ∨ i = 3 → w (t i) / w (t 0) ≤ v081207 w t := by
    intro i hi
    unfold v081207
    rw [← h0]
    refine div_le_div_of_nonneg_right (le_min ((le i).trans (le_max_left _ _)) ?_) zero_le
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have cross : ∀ i j k, i ≠ 0 → (k = 2 ∨ k = 3) →
      (∏ i, t i) ^ 2 * (v407895 D (t i / t j) ^ 2 / t 0) ^ 7 / t 0 =
        (t i * t j * v407895 D (t i / t j) ^ 7 / t 0 ^ 2) ^ 2 * (t k / t 0) ^ 2 →
      w ((∏ i, t i) ^ 2 * (v407895 D (t i / t j) ^ 2 / t 0) ^ 7 / t 0) ^ 7 ≤
        w439130.w559789.w450672 D w δ t := by
    intro i j k _ hk e
    refine le_trans ?_ w749787
    apply pow_le_pow_left₀ zero_le _ 7
    rw [e, map_mul, map_pow, map_pow, map_div₀ w (t k)]
    exact (mul_le_mul' (pow_le_pow_left₀ zero_le (hpp i j) 2)
      (pow_le_pow_left₀ zero_le (w877049 k hk) 2)).trans A2
  rcases max_choice (w (w403562 D δ (t 1 / t 3) (t 2 / t 3)))
    (max (max (w (v407895 D (t 1 / t 2))) (w (v407895 D (t 1 / t 3)))) (w (v407895 D (t 2 / t 3))))
    with hm | hm <;> rw [hm] at hX
  · refine gen _ hX (le_trans (le_of_eq ?_) w700015)
    unfold w439130.w559789.w541482 at ⊢
    simp only [w752278, h0, ↓reduceIte]
    unfold w648164
    rw [← h0, show (∏ i, t i) ^ 2 * (w403562 D δ (t 1 / t 3) (t 2 / t 3) ^ 2 / t 0) ^ 7 / t 0 =
      ((∏ i, t i) * w403562 D δ (t 1 / t 3) (t 2 / t 3) ^ 7 / t 0 ^ 4) ^ 2 by field_simp]
    simp only [map_pow, map_div₀, map_mul, ← pow_mul, Nat.reduceMul]
  rcases max_choice (max (w (v407895 D (t 1 / t 2))) (w (v407895 D (t 1 / t 3)))) (w (v407895 D (t 2 / t 3)))
    with w304552 | w304552 <;> rw [w304552] at hX
  · rcases max_choice (w (v407895 D (t 1 / t 2))) (w (v407895 D (t 1 / t 3))) with w078760 | w078760 <;>
      rw [w078760] at hX
    · refine gen _ hX (cross 1 2 3 (by decide) (Or.inr rfl) ?_)
      rw [Fin.prod_univ_four]; field_simp
    · refine gen _ hX (cross 1 3 2 (by decide) (Or.inl rfl) ?_)
      rw [Fin.prod_univ_four]; field_simp
  · refine gen _ hX (le_trans ?_ w970999)
    apply pow_le_pow_left₀ zero_le _ 7
    rw [show (∏ i, t i) ^ 2 * (v407895 D (t 2 / t 3) ^ 2 / t 0) ^ 7 / t 0 =
      (t 2 * t 3 * v407895 D (t 2 / t 3) ^ 7 / t 0 ^ 2) ^ 2 * (t 1 / t 0) ^ 2 by
        rw [Fin.prod_univ_four]; field_simp]
    rw [map_mul, map_pow, map_pow, map_div₀ w (t 1)]
    have h1 : (w (t 1) / w (t 0)) ^ 2 ≤ 1 := pow_le_one₀ zero_le ((div_le_one₀ hn).2 (le 1))
    have hnn : w (t 2 * t 3 * v407895 D (t 2 / t 3) ^ 7 / t 0 ^ 2) ≤ o153732 D w t := by
      rw [← w563068]
      unfold o153732
      exact le_max_right _ _
    calc _ ≤ w (t 2 * t 3 * v407895 D (t 2 / t 3) ^ 7 / t 0 ^ 2) ^ 2 * 1 := mul_le_mul' le_rfl h1
      _ = w (t 2 * t 3 * v407895 D (t 2 / t 3) ^ 7 / t 0 ^ 2) *
          w (t 2 * t 3 * v407895 D (t 2 / t 3) ^ 7 / t 0 ^ 2) := by rw [mul_one, sq]
      _ ≤ _ := mul_le_mul' (hpp 2 3) hnn

theorem w359941 (hA : w851393) (hS : v652425) (hN : w558669) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (w190203 : w702175 S.w579066 S.δ0 q0) (hq : ∀ d, w702175 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ w623087 D (S.w d) (w694462 i (u ∘ σ)))) (h2 : (S.w d) ((u ∘ σ) 0) = n746359 (S.w d) (u ∘ σ))
    (w860464 : (∀ i, ¬ w623087 D S.w579066 (w694462 i (u ∘ σ)))) (h2' : S.w579066 ((u ∘ σ) 0) = n746359 S.w579066 (u ∘ σ))
    (hz : w381277 D S.w579066 u) :
    v885041 S.w579066 u ((v674267 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (v674267 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.w579066 2 ^ 49 * w492462 D S.w579066 S.δ0 u := by
  have w279899 : (2 : F) ≠ 0 := by
    have e : (algebraMap K F) 2 = 2 := map_ofNat _ 2
    rw [← e]
    exact (map_ne_zero (algebraMap K F)).2 two_ne_zero
  have hap := S.w121116
  unfold w439130.w559789.w492462
  rw [dite_cond_eq_true (eq_true hz)]
  obtain ⟨t, ht⟩ : ∃ t, t = w694462 hz.choose u := ⟨_, rfl⟩
  have hspec : o153732 D S.w579066 t < w439130.w559789.f670928 D S.w579066 u := ht ▸ hz.choose_spec
  rw [← ht]
  set τ := Equiv.swap (1 : Fin 4) hz.choose.succ with hτ
  have htu : t = u ∘ τ := ht
  have w551961 : τ 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero hz.choose).symm
  have w846707 : t 0 = u 0 := by rw [htu, Function.comp_apply, w551961]
  have w728137 : ∏ i, t i = ∏ i, u i := by rw [htu]; exact Equiv.prod_comp τ u
  have hsum : ∑ i, t i = 0 := by
    rw [htu]
    exact (Equiv.sum_comp τ u).trans hu.eq
  have htne : ∀ j, t j ≠ 0 := fun j => by rw [htu]; exact hu.ne _
  have h0t : S.w579066 (t 0) = n746359 S.w579066 t := by
    rw [htu, w230684, Function.comp_apply, w551961]
    simpa [hσ, w230684] using h2'
  have w815141 : o153732 D S.w579066 t < w439130.w559789.f670928 D S.w579066 t := by
    rw [htu, w408597]
    rw [htu] at hspec
    exact hspec
  set ρ := σ.trans τ with hρ
  have w573381 : u ∘ σ = t ∘ ρ := by
    funext k
    simp [htu, hρ, hτ, Equiv.swap_apply_self]
  have w401770 : ρ 0 = 0 := by simp [hρ, hσ, w551961]
  have hinj : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b h e => h (ρ.injective e)
  have hcases := w096659 (ρ 1) (ρ 2) (ρ 3)
    (fun e => absurd (w401770.trans e.symm) (hinj 0 1 (by decide)))
    (fun e => absurd (w401770.trans e.symm) (hinj 0 2 (by decide)))
    (fun e => absurd (w401770.trans e.symm) (hinj 0 3 (by decide)))
    (hinj 1 2 (by decide)) (hinj 1 3 (by decide)) (hinj 2 3 (by decide))
  have w752278 : ¬ w623087 D S.w579066 t := by
    intro hN
    have key : ∀ j : Fin 3, (ρ (Equiv.swap 1 j.succ 1) = 1) →
        ((ρ (Equiv.swap 1 j.succ 2) = 2 ∧ ρ (Equiv.swap 1 j.succ 3) = 3) ∨
          (ρ (Equiv.swap 1 j.succ 2) = 3 ∧ ρ (Equiv.swap 1 j.succ 3) = 2)) → False := by
      intro j e1 w417024
      apply w860464 j
      have e : w694462 j (u ∘ σ) = t ∘ ((Equiv.swap 1 j.succ).trans ρ) := by
        rw [w573381]; rfl
      rw [e]
      refine w906951 D S.w579066 t hsum htne _ ?_ e1 w417024 hN
      show ρ (Equiv.swap 1 j.succ 0) = 0
      rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero j).symm, w401770]
    rcases hcases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact key 0 (by simpa using a) (Or.inl ⟨by simpa using b, by simpa using c⟩)
    · exact key 1 (by simpa [Equiv.swap_apply_left] using b)
        (Or.inl ⟨by simpa [Equiv.swap_apply_right] using a,
          by simpa [Equiv.swap_apply_of_ne_of_ne] using c⟩)
    · exact key 0 (by simpa using a) (Or.inr ⟨by simpa using b, by simpa using c⟩)
    · exact key 1 (by simpa [Equiv.swap_apply_left] using b)
        (Or.inr ⟨by simpa [Equiv.swap_apply_right] using a,
          by simpa [Equiv.swap_apply_of_ne_of_ne] using c⟩)
    · exact key 2 (by simpa [Equiv.swap_apply_left] using c)
        (Or.inr ⟨by simpa [Equiv.swap_apply_of_ne_of_ne] using b,
          by simpa [Equiv.swap_apply_right] using a⟩)
    · exact key 2 (by simpa [Equiv.swap_apply_left] using c)
        (Or.inl ⟨by simpa [Equiv.swap_apply_of_ne_of_ne] using b,
          by simpa [Equiv.swap_apply_right] using a⟩)
  have hsize := w211898 D S.w579066 S.δ0 hap w279899 t htne (ρ 1) (ρ 2) (ρ 3) hcases
  have hg : -(u ∘ σ) 1 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne _)) (hu.ne _)
  have hh' : -(u ∘ σ) 2 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne _)) (hu.ne _)
  have hU := hA.2.2.2 K F D u hu S q0 q hB w190203 hq d _ _ hg hh'
  have hX : S.w579066 (v674267 D S.δ0 q0 (u ∘ σ) - v674267 D (S.δ d) (q d) (u ∘ σ)) ≤ S.w579066 2 *
      max (S.w579066 (w403562 D S.δ0 (t 1 / t 3) (t 2 / t 3))) (max (max (S.w579066 (v407895 D (t 1 / t 2)))
        (S.w579066 (v407895 D (t 1 / t 3)))) (S.w579066 (v407895 D (t 2 / t 3)))) ^ 2 := by
    unfold v674267
    rw [Valuation.map_sub_swap]
    refine hU.trans ?_
    rw [w573381]
    gcongr
    exact hsize
  have hs := w284374 D S.w579066 S.δ0 t _ hsum htne h0t w752278 w815141 hX
  rw [w728137, w846707] at hs
  have e : (u ∘ σ) 0 = u 0 := by simp [hσ]
  unfold v885041
  rw [e, ← sub_div]
  exact hs

theorem w899627 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (τ : Perm (Fin 4)) : n746359 w (a ∘ τ) = n746359 w a := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((a ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem w571742 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    v407895 D (b / a) = -v407895 D (a / b) := by
  have hx : a / b ≠ 0 := div_ne_zero ha hb
  have hy : b / a ≠ 0 := div_ne_zero hb ha
  have hxy : a / b * (b / a) = 1 := by field_simp
  have h := D.leibniz (a / b) (b / a)
  rw [hxy, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
  unfold v407895
  generalize a / b = x at *
  generalize b / a = y at *
  calc D y / y = x * D y := by rw [div_eq_iff hy]; linear_combination (-D y) * hxy
    _ = -(y * D x) := by linear_combination -h
    _ = -(D x / x) := by rw [neg_inj, eq_div_iff hx]; linear_combination (D x) * hxy

theorem w190069 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (i j : Fin 4) : pp D w a i j = pp D w a j i := by
  unfold pp
  rw [w571742 D (a i) (a j) (ha i) (ha j), Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (a j) (a i)]

theorem w707016 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (τ : Perm (Fin 4))
    (i j : Fin 4) : pp D w (a ∘ τ) i j = pp D w a (τ i) (τ j) := by
  simp only [pp, Function.comp_apply, w899627]

theorem w645382 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (τ : Perm (Fin 4)) :
    w439130.w559789.f670928 D w (a ∘ τ) = w439130.w559789.f670928 D w a := by
  unfold w439130.w559789.f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w707016]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w a c.1 c.2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (a ∘ τ) c.1 c.2)
      (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa [w707016] using this

theorem w027193 :
    ∀ a b c : Fin 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
    ∀ i : Fin 3,
      ((![0, a, b, c] (swap 1 i.succ 0) = swap 1 (0 : Fin 3).succ 0 ∧
        ![0, a, b, c] (swap 1 i.succ 1) = swap 1 (0 : Fin 3).succ 1) ∧
      ((![0, a, b, c] (swap 1 i.succ 2) = swap 1 (0 : Fin 3).succ 2 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (0 : Fin 3).succ 3) ∨
       (![0, a, b, c] (swap 1 i.succ 2) = swap 1 (0 : Fin 3).succ 3 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (0 : Fin 3).succ 2))) ∨
      ((![0, a, b, c] (swap 1 i.succ 0) = swap 1 (1 : Fin 3).succ 0 ∧
        ![0, a, b, c] (swap 1 i.succ 1) = swap 1 (1 : Fin 3).succ 1) ∧
      ((![0, a, b, c] (swap 1 i.succ 2) = swap 1 (1 : Fin 3).succ 2 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (1 : Fin 3).succ 3) ∨
       (![0, a, b, c] (swap 1 i.succ 2) = swap 1 (1 : Fin 3).succ 3 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (1 : Fin 3).succ 2))) ∨
      ((![0, a, b, c] (swap 1 i.succ 0) = swap 1 (2 : Fin 3).succ 0 ∧
        ![0, a, b, c] (swap 1 i.succ 1) = swap 1 (2 : Fin 3).succ 1) ∧
      ((![0, a, b, c] (swap 1 i.succ 2) = swap 1 (2 : Fin 3).succ 2 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (2 : Fin 3).succ 3) ∨
       (![0, a, b, c] (swap 1 i.succ 2) = swap 1 (2 : Fin 3).succ 3 ∧
        ![0, a, b, c] (swap 1 i.succ 3) = swap 1 (2 : Fin 3).succ 2))) := by
  decide

theorem w744955 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu0 : ∀ i, u i ≠ 0)
    (σ : Perm (Fin 4)) (hσ : σ 0 = 0) (hz : ¬ w381277 D w u) : ¬ w381277 D w (u ∘ σ) := by
  rintro ⟨i, hi⟩
  apply hz
  have w547779 : ∀ k, σ k = ![0, σ 1, σ 2, σ 3] k := by
    intro k; fin_cases k <;> simp [hσ]
  have w713276 : ∀ k, k ≠ 0 → σ k ≠ 0 := fun k hk h => hk (σ.injective (h.trans hσ.symm))
  have hdi : ∀ k l : Fin 4, k ≠ l → σ k ≠ σ l := fun k l w794563 h => w794563 (σ.injective h)
  rw [w645382] at hi
  have key := w027193 (σ 1) (σ 2) (σ 3) (w713276 1 (by decide)) (w713276 2 (by decide))
    (w713276 3 (by decide)) (hdi 1 2 (by decide)) (hdi 1 3 (by decide)) (hdi 2 3 (by decide)) i
  simp only [← w547779] at key
  rcases key with ⟨⟨e0, e1⟩, he⟩ | ⟨⟨e0, e1⟩, he⟩ | ⟨⟨e0, e1⟩, he⟩ <;>
  [refine ⟨0, lt_of_eq_of_lt ?_ hi⟩; refine ⟨1, lt_of_eq_of_lt ?_ hi⟩;
    refine ⟨2, lt_of_eq_of_lt ?_ hi⟩] <;>
  · simp only [w439130.w559789.o153732, w694462]
    rw [w707016 D w (u ∘ σ), w707016 D w (u ∘ σ),
      w707016 D w u σ, w707016 D w u σ, w707016 D w u,
      w707016 D w u]
    rw [e0, e1]
    rcases he with ⟨e2, w694113⟩ | ⟨e2, w694113⟩
    · rw [e2, w694113]
    · rw [e2, w694113]
      congr 1
      exact w190069 D w u hu0 _ _

theorem w383584 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ) (a b : F)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    size D w δ (-a) (-b) ≤ max (w (w403562 D δ a b)) (max (w (v407895 D a)) (w (v407895 D b))) := by
  have hom : ∀ x : F, v407895 D (-x) = v407895 D x := fun x => by simp [v407895, neg_div_neg_eq]
  have h0 : δ 0 = 0 := by
    have := hδ.mul 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff w).1 (le_antisymm this zero_le)
  have he : ∀ x : F, x ≠ 0 → w ((δ (-x) + δ x) / x) ≤ w 2 := fun x hx => by
    have := hδ.add x (-x)
    rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx))]
    have e : δ (-x) + δ x = -(0 - δ x - δ (-x)) := by ring
    rwa [e, Valuation.map_neg]
  unfold size
  rw [hom, hom]
  refine max_le ?_ (le_max_right _ _)
  by_cases h2 : (2 : F) = 0
  · simp [w403562, h2]
  have key : w403562 D δ (-a) (-b) = w403562 D δ a b +
      ((δ (-b) + δ b) / b * v407895 D a - (δ (-a) + δ a) / a * v407895 D b) / 2 := by
    simp only [w403562, symbol, v407895, map_neg]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_add w _ _).trans (max_le_max le_rfl ?_)
  have w503105 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 w503105)]
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    calc _ ≤ w 2 * w (v407895 D a) := by gcongr; exact he b hb
      _ ≤ _ := by rw [mul_comm]; gcongr;  exact le_max_left _ _
  · rw [map_mul]
    calc _ ≤ w 2 * w (v407895 D b) := by gcongr; exact he a ha
      _ ≤ _ := by rw [mul_comm]; gcongr;  exact le_max_right _ _

theorem w109051 (hA : w851393) (hS : v652425) (hN : w558669) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (w190203 : w702175 S.w579066 S.δ0 q0) (hq : ∀ d, w702175 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ w623087 D (S.w d) (w694462 i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < n746359 (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = n746359 (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = n746359 (S.w d) (u ∘ σ))
    (w860464 : (∀ i, ¬ w623087 D S.w579066 (w694462 i (u ∘ σ)))) (w918091 : S.w579066 ((u ∘ σ) 0) < n746359 S.w579066 (u ∘ σ)) (h2' : S.w579066 ((u ∘ σ) 2) = n746359 S.w579066 (u ∘ σ)) (w977972 : S.w579066 ((u ∘ σ) 3) = n746359 S.w579066 (u ∘ σ))
    (hz : ¬ w381277 D S.w579066 u) :
    v885041 S.w579066 u (((u ∘ σ) 0 * v674267 D S.δ0 q0 ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      v407895 D ((u ∘ σ) 1 / (u ∘ σ) 3) * w868153 D (u ∘ σ) / (u ∘ σ) 2) -
      ((u ∘ σ) 0 * v674267 D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      v407895 D ((u ∘ σ) 1 / (u ∘ σ) 3) * w868153 D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.w579066 2 ^ 49 * w492462 D S.w579066 S.δ0 u := by
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have w713276 : ∀ i, u i ≠ 0 := hu.ne
  have w961853 : (u ∘ σ) 0 = u 0 := by simp [hσ]
  have w022696 : S.w579066 ((u ∘ σ) 0) = S.w579066 (u 0) := by rw [w961853]
  have hN : n746359 S.w579066 (u ∘ σ) = n746359 S.w579066 u := w899627 _ _ _
  rw [hN] at w918091 h2' w977972
  have w671926 : S.w579066 (u 0) ≠ 0 := (Valuation.ne_zero_iff _).2 (w713276 0)
  have w595136 : n746359 S.w579066 u ≠ 0 := by rw [← w977972]; exact (Valuation.ne_zero_iff _).2 (w713276 _)
  have hAN : S.w579066 (u 0) ≤ n746359 S.w579066 u := by rw [← w022696]; exact w918091.le
  have hV1 : S.w579066 ((u ∘ σ) 1) ≤ n746359 S.w579066 u := by
    rw [← hN]; exact Finset.le_sup (f := fun i => S.w579066 ((u ∘ σ) i)) (Finset.mem_univ 1)
  have hx1 : (u ∘ σ) 1 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (w713276 _) (w713276 _)
  have hx0 : (u ∘ σ) 0 / (u ∘ σ) 3 ≠ 0 := div_ne_zero (w713276 _) (w713276 _)
  have c1 : ((u ∘ σ) ∘ Equiv.swap 0 2) 1 = (u ∘ σ) 1 := by
    simp [swap_apply_of_ne_of_ne]
  have c2 : ((u ∘ σ) ∘ Equiv.swap 0 2) 2 = (u ∘ σ) 0 := by simp
  have w915672 : ((u ∘ σ) ∘ Equiv.swap 0 2) 3 = (u ∘ σ) 3 := by
    simp [swap_apply_of_ne_of_ne]
  have w502788 : ∀ δ qq : F → F, v674267 D δ qq ((u ∘ σ) ∘ Equiv.swap 0 2) =
      v489398 D δ qq (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 0 / (u ∘ σ) 3)) := by
    intro δ qq
    simp only [v674267]
    rw [c1, c2, w915672, neg_div, neg_div]
  have hU := hA.2.2.2 K F D u hu S q0 q hB w190203 hq d (-((u ∘ σ) 1 / (u ∘ σ) 3))
    (-((u ∘ σ) 0 / (u ∘ σ) 3)) (neg_ne_zero.2 hx1) (neg_ne_zero.2 hx0)
  have w240261 := w383584 D S.w579066 S.δ0 S.w121116 _ _ hx1 hx0
  rw [w502788, w502788]
  have e : ∀ X Y C : F,
      ((u ∘ σ) 0 * X / (u ∘ σ) 2 ^ 2 + C) - ((u ∘ σ) 0 * Y / (u ∘ σ) 2 ^ 2 + C)
      = (u ∘ σ) 0 * (-(Y - X)) / (u ∘ σ) 2 ^ 2 := by intros; ring
  rw [e]
  have w181890 : w492462 D S.w579066 S.δ0 u = w492462 D S.w579066 S.δ0 (u ∘ σ) :=
    ((hS K F D u hu S.w579066 S.δ0 q0 h2 S.w121116 w190203).2.1 σ).symm
  have w525928 := w744955 D S.w579066 u w713276 σ hσ hz
  rw [w181890]
  unfold w439130.w559789.w492462
  simp only [w525928, ↓reduceDIte]
  have w728137 : ∏ i, u i = ∏ i, (u ∘ σ) i := (Equiv.prod_comp σ u).symm
  have hP : S.w579066 (∏ i, u i) = S.w579066 (u 0) * S.w579066 ((u ∘ σ) 1) * n746359 S.w579066 u * n746359 S.w579066 u := by
    rw [w728137, map_prod]
    simp only [Fin.prod_univ_four]
    rw [w022696, h2', w977972]
  have hjk : w648164 D S.w579066 S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 2) = S.w579066 (∏ i, u i) *
      S.w579066 (w403562 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 /
      n746359 S.w579066 u ^ 4 := by
    unfold w648164
    have hp2 : ∏ i, ((u ∘ σ) ∘ Equiv.swap 0 2) i = ∏ i, u i :=
      (Equiv.prod_comp _ _).trans (Equiv.prod_comp _ _)
    rw [hp2, w899627, hN, map_mul, map_pow, c1, c2, w915672]
  have w181071 : pp D S.w579066 (u ∘ σ) 1 3 = S.w579066 ((u ∘ σ) 1) * n746359 S.w579066 u *
      S.w579066 (v407895 D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / n746359 S.w579066 u ^ 2 := by
    unfold pp
    rw [map_mul, map_mul, map_pow, w977972, hN]
  have w289198 : pp D S.w579066 (u ∘ σ) 0 3 = S.w579066 (u 0) * n746359 S.w579066 u *
      S.w579066 (v407895 D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / n746359 S.w579066 u ^ 2 := by
    unfold pp
    rw [map_mul, map_mul, map_pow, w977972, hN, w022696]
  unfold v885041
  simp only [map_pow, map_mul, map_div₀, Valuation.map_neg]
  rw [w022696, h2']
  set M := max (w439130.w559789.f670928 D S.w579066 (u ∘ σ))
    (Finset.univ.sup fun k => w648164 D S.w579066 S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 k)) with hM
  set A := S.w579066 (u 0) with hA'
  set N := n746359 S.w579066 u with hN'
  set P := S.w579066 (∏ i, u i) with hP'
  set s := size D S.w579066 S.δ0 (-((u ∘ σ) 1 / (u ∘ σ) 3)) (-((u ∘ σ) 0 / (u ∘ σ) 3))
    with hs'
  set w844658 := S.w579066 ((u ∘ σ) 1) with hV1'
  have w128625 : (0 : Γ) < N := zero_lt_iff.2 w595136
  have w530217 : A / N ≤ 1 := (div_le_one₀ w128625).2 hAN
  have w937518 : w844658 / N ≤ 1 := (div_le_one₀ w128625).2 hV1
  have hK : P * A ^ 3 * s ^ 7 / N ^ 7 ≤ M := by
    rcases le_max_iff.1 w240261 with hs | hs
    · calc P * A ^ 3 * s ^ 7 / N ^ 7
          ≤ P * A ^ 3 * S.w579066 (w403562 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7
            / N ^ 7 := by
            gcongr; all_goals exact zero_le
        _ = (P * S.w579066 (w403562 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 4)
            * (A / N) ^ 3 := by field_simp
        _ ≤ P * S.w579066 (w403562 D S.δ0 ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 4 :=
            mul_le_of_le_one_right' (pow_le_one₀ zero_le w530217)
        _ = w648164 D S.w579066 S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 2) := hjk.symm
        _ ≤ M := le_max_of_le_right (Finset.le_sup
            (f := fun k => w648164 D S.w579066 S.δ0 ((u ∘ σ) ∘ Equiv.swap 0 k)) (Finset.mem_univ 2))
    rcases le_max_iff.1 hs with hs | hs
    · calc P * A ^ 3 * s ^ 7 / N ^ 7
          ≤ P * A ^ 3 * S.w579066 (v407895 D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / N ^ 7 := by
            gcongr; all_goals exact zero_le
        _ = (w844658 * N * S.w579066 (v407895 D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / N ^ 2) * (A / N) ^ 4 := by
            rw [hP]; field_simp
        _ ≤ w844658 * N * S.w579066 (v407895 D ((u ∘ σ) 1 / (u ∘ σ) 3)) ^ 7 / N ^ 2 :=
            mul_le_of_le_one_right' (pow_le_one₀ zero_le w530217)
        _ = pp D S.w579066 (u ∘ σ) 1 3 := w181071.symm
        _ ≤ M := le_max_of_le_left (Finset.le_sup
            (f := fun c : Fin 4 × Fin 4 => pp D S.w579066 (u ∘ σ) c.1 c.2) (Finset.mem_univ (1, 3)))
    · calc P * A ^ 3 * s ^ 7 / N ^ 7
          ≤ P * A ^ 3 * S.w579066 (v407895 D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 7 := by
            gcongr; all_goals exact zero_le
        _ = (A * N * S.w579066 (v407895 D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 2) *
            ((A / N) ^ 3 * (w844658 / N)) := by
            rw [hP]; field_simp
        _ ≤ A * N * S.w579066 (v407895 D ((u ∘ σ) 0 / (u ∘ σ) 3)) ^ 7 / N ^ 2 :=
            mul_le_of_le_one_right' (mul_le_one' (pow_le_one₀ zero_le w530217) w937518)
        _ = pp D S.w579066 (u ∘ σ) 0 3 := w289198.symm
        _ ≤ M := le_max_of_le_left (Finset.le_sup
            (f := fun c : Fin 4 × Fin 4 => pp D S.w579066 (u ∘ σ) c.1 c.2) (Finset.mem_univ (0, 3)))
  calc (P ^ 2 * (A * S.w579066 (v489398 D (S.δ d) (q d) (-((u ∘ σ) 1 / (u ∘ σ) 3))
          (-((u ∘ σ) 0 / (u ∘ σ) 3)) - v489398 D S.δ0 q0 (-((u ∘ σ) 1 / (u ∘ σ) 3))
          (-((u ∘ σ) 0 / (u ∘ σ) 3))) / N ^ 2) ^ 7 / A) ^ 7
      ≤ (P ^ 2 * (A * (S.w579066 2 * s ^ 2) / N ^ 2) ^ 7 / A) ^ 7 := by
            gcongr; all_goals exact zero_le
    _ = (S.w579066 2 ^ 7 * (P * A ^ 3 * s ^ 7 / N ^ 7) ^ 2) ^ 7 := by
        congr 1; field_simp
    _ ≤ (S.w579066 2 ^ 7 * M ^ 2) ^ 7 := by gcongr
    _ = S.w579066 2 ^ 49 * M ^ 14 := by rw [mul_pow, ← pow_mul, ← pow_mul]

theorem w018379 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (π : Perm (Fin 4)) : n746359 w (a ∘ π) = n746359 w a := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((a ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using h

theorem w903824 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (π : Perm (Fin 4)) (i j : Fin 4) :
    w439130.w559789.pp D w (a ∘ π) i j = w439130.w559789.pp D w a (π i) (π j) := by
  unfold w439130.w559789.pp
  rw [w018379]
  rfl

theorem w483546 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (π : Perm (Fin 4)) :
    w439130.w559789.f670928 D w (a ∘ π) = w439130.w559789.f670928 D w a := by
  unfold w439130.w559789.f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w903824]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D w a c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have e : w439130.w559789.pp D w a c.1 c.2 =
        w439130.w559789.pp D w (a ∘ π) (π.symm c.1) (π.symm c.2) := by
      rw [w903824, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [e]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D w (a ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))

theorem w832790 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) (hg : g ≠ 0) : v407895 D g⁻¹ = -v407895 D g := by
  unfold v407895
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem w531511 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : v407895 D (-g) = v407895 D g := by
  unfold v407895
  rw [map_neg, neg_div_neg_eq]

theorem w625001 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) (i j : Fin 4) :
    w439130.w559789.pp D w a i j = w439130.w559789.pp D w a j i := by
  unfold w439130.w559789.pp
  have e : a j / a i = (a i / a j)⁻¹ := (inv_div _ _).symm
  rw [e, w832790 D _ (div_ne_zero (ha i) (ha j)), Odd.neg_pow (by decide), mul_neg,
    Valuation.map_neg, mul_comm (a j) (a i)]

theorem w537668 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {a : Fin 4 → F} (h : w439130.w559789.w897359 D a) (π : Perm (Fin 4)) : w439130.w559789.w897359 D (a ∘ π) :=
  ⟨by rw [← h.eq]; exact Equiv.sum_comp π a, fun i => h.ne _,
    fun i j hij => h.off _ _ (π.injective.ne hij),
    by obtain ⟨i, j, hij⟩ := h.w727026; exact ⟨π.symm i, π.symm j, by simpa using hij⟩⟩

theorem w641346 (P : Fin 4 → Fin 4 → Γ) (hP : ∀ i j, P i j = P j i)
    (ρ : Perm (Fin 4)) (h0 : ρ 0 = 0) (E : Γ) (h : max (P (ρ 0) (ρ 1)) (P (ρ 2) (ρ 3)) < E) :
    max (P 0 1) (P 2 3) < E ∨ max (P 2 0) (P 1 3) < E ∨ max (P 0 3) (P 2 1) < E := by
  have d1 : ρ 1 ≠ 0 := by rw [← h0]; exact ρ.injective.ne (by decide)
  have d2 : ρ 2 ≠ 0 := by rw [← h0]; exact ρ.injective.ne (by decide)
  have d3 : ρ 3 ≠ 0 := by rw [← h0]; exact ρ.injective.ne (by decide)
  have w714907 : ρ 1 ≠ ρ 2 := ρ.injective.ne (by decide)
  have w098115 : ρ 1 ≠ ρ 3 := ρ.injective.ne (by decide)
  have w431165 : ρ 2 ≠ ρ 3 := ρ.injective.ne (by decide)
  rw [h0, max_lt_iff] at h
  obtain ⟨ha, hb⟩ := h
  simp only [max_lt_iff]
  generalize ρ 1 = x at *
  generalize ρ 2 = y at *
  generalize ρ 3 = z at *
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp_all [hP 1 0, hP 2 0, hP 3 2, hP 3 1, hP 2 1]

theorem w776657 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : v090508 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have h := hδ.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub,
      Valuation.map_neg] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have h := hδ.mul 1 1
    simp only [mul_one, one_mul, map_one, sub_self, zero_sub, Valuation.map_neg,
      Nat.cast_ofNat] at h
    exact h
  refine ⟨h0, h1, ?_⟩
  have h := hδ.add 1 (-1)
  simp only [add_neg_cancel, h0, map_one, Valuation.map_neg, max_self, mul_one, zero_sub,
    Nat.cast_ofNat] at h
  have e : δ (-1) = -(-δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]
  exact h

theorem w117441 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : v090508 2 w δ) (a : F) : w (δ (-a) + δ a) ≤ w 2 * w a := by
  have hm := (w776657 hδ).2.2
  have h : w (δ (-a) + δ a - a * δ (-1)) ≤ w 2 * w a := by
    have h' := hδ.mul (-1) a
    simp only [neg_one_mul, Valuation.map_neg, map_one, one_mul, sub_neg_eq_add,
      Nat.cast_ofNat] at h'
    exact h'
  have e : δ (-a) + δ a = (δ (-a) + δ a - a * δ (-1)) + a * δ (-1) := by ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le h ?_)
  rw [Valuation.map_mul, mul_comm]
  exact mul_le_mul_left hm _

theorem w839089 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : v090508 2 w δ) (a : F) (ha : a ≠ 0) : w (a⁻¹ * δ a + a * δ a⁻¹) ≤ w 2 := by
  have h1 := (w776657 hδ).2.1
  have hw : w a ≠ 0 := (Valuation.ne_zero_iff w).2 ha
  have h : w (δ 1 - a⁻¹ * δ a - a * δ a⁻¹) ≤ w 2 := by
    have h' := hδ.mul a⁻¹ a
    simp only [inv_mul_cancel₀ ha, map_inv₀, inv_mul_cancel₀ hw, mul_one, Nat.cast_ofNat] at h'
    exact h'
  have e : a⁻¹ * δ a + a * δ a⁻¹ = δ 1 - (δ 1 - a⁻¹ * δ a - a * δ a⁻¹) := by ring
  rw [e]
  exact (Valuation.map_sub _ _ _).trans (max_le h1 h)

theorem w730388 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : v090508 2 w δ) (a b : F) (ha : a ≠ 0) :
    w (δ b - b / a * δ a - a * δ (b / a)) ≤ w 2 * w b := by
  have h' := hδ.mul (b / a) a
  rw [← Valuation.map_mul, div_mul_cancel₀ b ha] at h'
  simp only [Nat.cast_ofNat] at h'
  exact h'

theorem w761168 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : w403562 D δ g h = -w403562 D δ h g := by
  unfold w403562 symbol
  ring

theorem w829653 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : v090508 2 w δ) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    w (w403562 D δ (-a) (-b) - w403562 D δ a b) ≤ max (w (v407895 D a)) (w (v407895 D b)) := by
  have hwa : w a ≠ 0 := (Valuation.ne_zero_iff w).2 ha
  have hwb : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb
  have w503105 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have e1 : w ((δ (-a) + δ a) / a) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hwa)]; exact w117441 hδ a
  have e2 : w ((δ (-b) + δ b) / b) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hwb)]; exact w117441 hδ b
  have key : w403562 D δ (-a) (-b) - w403562 D δ a b =
      ((δ (-b) + δ b) / b * v407895 D a - (δ (-a) + δ a) / a * v407895 D b) / 2 := by
    unfold w403562 symbol v407895
    simp only [map_neg]
    field_simp
    ring
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.2 w503105)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, mul_comm (max _ _)]; exact mul_le_mul' e2 (le_max_left _ _)
  · rw [map_mul, mul_comm (max _ _)]; exact mul_le_mul' e1 (le_max_right _ _)

theorem w510498 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : v090508 2 w δ) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    w (w403562 D δ a⁻¹ (b / a) + w403562 D δ a b) ≤ max (w (v407895 D a)) (w (v407895 D b)) := by
  have hwb : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb
  have w503105 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have e1 := w839089 hδ a ha
  have e2 : w ((δ b - b / a * δ a - a * δ (b / a)) / b) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 hwb)]; exact w730388 hδ a b ha
  have key : w403562 D δ a⁻¹ (b / a) + w403562 D δ a b =
      ((a⁻¹ * δ a + a * δ a⁻¹) * (v407895 D b - v407895 D a) -
        (δ b - b / a * δ a - a * δ (b / a)) / b * v407895 D a) / 2 := by
    unfold w403562 symbol v407895
    rw [Derivation.leibniz_inv, Derivation.leibniz_div]
    simp only [smul_eq_mul]
    generalize δ (b / a) = t1
    generalize δ a⁻¹ = t2
    field_simp
    ring
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.2 w503105)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul, mul_comm (max _ _)]
    exact mul_le_mul' e1 ((Valuation.map_sub _ _ _).trans (max_comm _ _).le)
  · rw [map_mul, mul_comm (max _ _)]; exact mul_le_mul' e2 (le_max_left _ _)

theorem w273025 {x y n : Γ} (h : x ≤ y) : x / n ≤ y / n := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _

theorem w993211 {F : Type} [Field F] (w : Valuation F Γ) (a1 a2 a3 Z : F)
    (h2 : a2 ≠ 0) (h32 : w a3 = w a2) : w (a1 * a3 * Z) / w a2 ^ 2 = w (a1 / a2) * w Z := by
  have hw : w a2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  rw [← map_pow, ← map_div₀, show a1 * a3 * Z / a2 ^ 2 = a1 / a2 * (a3 / a2) * Z by
    ring, map_mul, map_mul, map_div₀ w a3 a2, h32, div_self hw, mul_one]

theorem w491039 {F : Type} [Field F] (w : Valuation F Γ) (a0 a1 a2 a3 Z : F)
    (h2 : a2 ≠ 0) (h32 : w a3 = w a2) :
    w (a0 * a1 * a2 * a3 * Z) / w a2 ^ 4 = w (a0 / a2) * w (a1 / a2) * w Z := by
  have hw : w a2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  rw [← map_pow, ← map_div₀, show a0 * a1 * a2 * a3 * Z / a2 ^ 4 =
    a0 / a2 * (a1 / a2) * (a3 / a2) * Z by field_simp, map_mul, map_mul, map_mul,
    map_div₀ w a3 a2, h32, div_self hw, mul_one]

theorem w595815 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (a0 a1 a2 a3 : F)
    (hb : ∏ i, b i = a0 * a1 * a2 * a3) (hn : n746359 w b = w a2) (h2 : a2 ≠ 0) (h32 : w a3 = w a2) :
    w648164 D w δ b = w (a0 / a2) * w (a1 / a2) * w (w403562 D δ (b 1 / b 3) (b 2 / b 3)) ^ 7 := by
  unfold w648164
  rw [hb, hn, w491039 w _ _ _ _ _ h2 h32, map_pow]

theorem w182979 {F : Type} (b : Fin 4 → F) :
    w023256 b = b ∘ ⇑((Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3 : Perm (Fin 4))) := by
  funext k
  fin_cases k <;> rfl

theorem w982239 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) :
    ((w (a 0 + a 1) / n746359 w a) ^ 7 * w439130.w559789.f670928 D w a ^ 2 / v081207 w a ^ 5) ^ 7 ≤
      w439130.w559789.w450672 D w δ a ∧ w439130.w559789.w541482 D w δ a ^ 14 ≤ w439130.w559789.w450672 D w δ a := by
  unfold w439130.w559789.w450672
  exact ⟨le_max_of_le_left (le_max_right _ _), le_max_of_le_right (le_max_right _ _)⟩

theorem w623580 (w575353 r1 μ β E A B w121925 J R : Γ) (hμ : μ ≠ 0)
    (h0 : w575353 ≤ 1) (h1 : r1 ≤ 1) (w334027 : w575353 ≤ μ) (w521642 : r1 ≤ μ) (hβ : μ ≤ β)
    (hA : r1 * A ^ 7 ≤ E) (hB : w575353 * B ^ 7 ≤ E) (w513829 : J ≤ max w121925 (max A B))
    (hR1 : (β ^ 7 * E ^ 2 / μ ^ 5) ^ 7 ≤ R) (w043364 : (w575353 * r1 * w121925 ^ 7) ^ 14 ≤ R) :
    (w575353 ^ 8 * r1 ^ 2 * max J (max A B) ^ 14) ^ 7 ≤ R := by
  have hp : ∀ x : Γ, (x ^ 7) ^ 2 = x ^ 14 := fun x => by rw [← pow_mul]
  have w376869 : w575353 ^ 8 ≤ w575353 ^ 2 := by
    rw [show w575353 ^ 8 = w575353 ^ 2 * w575353 ^ 6 by rw [← pow_add]]
    exact mul_le_of_le_one_right' (pow_le_one' h0 6)
  have w512847 : max J (max A B) ≤ max w121925 (max A B) := max_le w513829 (le_max_right _ _)
  have w952903 : μ ^ 2 * E ^ 2 ≤ β ^ 7 * E ^ 2 / μ ^ 5 := by
    rw [le_div_iff₀ (zero_lt_iff.2 (pow_ne_zero 5 hμ)), mul_right_comm, ← pow_add]
    exact mul_le_mul_left (pow_le_pow_left' hβ 7) _
  have key : w575353 ^ 8 * r1 ^ 2 * max J (max A B) ^ 14 ≤
      max (β ^ 7 * E ^ 2 / μ ^ 5) ((w575353 * r1 * w121925 ^ 7) ^ 2) := by
    refine (mul_le_mul_right (pow_le_pow_left' w512847 14) _).trans ?_
    rcases max_choice w121925 (max A B) with h | h <;> rw [h]
    · refine le_max_of_le_right ?_
      rw [mul_pow, mul_pow, hp]
      exact mul_le_mul_left (mul_le_mul_left w376869 _) _
    · refine le_max_of_le_left (le_trans ?_ w952903)
      rcases max_choice A B with h' | h' <;> rw [h']
      · calc w575353 ^ 8 * r1 ^ 2 * A ^ 14 = w575353 ^ 8 * (r1 * A ^ 7) ^ 2 := by
              rw [mul_assoc, mul_pow, hp]
          _ ≤ μ ^ 2 * E ^ 2 :=
              mul_le_mul' (w376869.trans (pow_le_pow_left' w334027 2)) (pow_le_pow_left' hA 2)
      · calc w575353 ^ 8 * r1 ^ 2 * B ^ 14 = (w575353 ^ 6 * r1 ^ 2) * (w575353 * B ^ 7) ^ 2 := by
              rw [mul_pow, hp, show w575353 ^ 8 = w575353 ^ 6 * w575353 ^ 2 by rw [← pow_add]]; ac_rfl
          _ ≤ μ ^ 2 * E ^ 2 := by
              refine mul_le_mul' ?_ (pow_le_pow_left' hB 2)
              exact (mul_le_of_le_one_left' (pow_le_one' h0 6)).trans (pow_le_pow_left' w521642 2)
  rcases max_choice (β ^ 7 * E ^ 2 / μ ^ 5) ((w575353 * r1 * w121925 ^ 7) ^ 2) with h | h <;> rw [h] at key
  · exact (pow_le_pow_left' key 7).trans hR1
  · calc _ ≤ ((w575353 * r1 * w121925 ^ 7) ^ 2) ^ 7 := pow_le_pow_left' key 7
      _ = (w575353 * r1 * w121925 ^ 7) ^ 14 := by rw [← pow_mul]
      _ ≤ R := w043364

theorem w621554 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v a : Fin 4 → F) (R w121925 J : Γ)
    (w573381 : ∀ i, v i ≠ 0) (w729378 : w (v 0) ≤ w (v 2)) (w709795 : w (v 1) ≤ w (v 2))
    (w492195 : w (v 3) = w (v 2)) (hna : n746359 w a = w (v 2))
    (hep : w439130.w559789.f670928 D w a = w439130.w559789.f670928 D w v) (w867565 : n746359 w v = w (v 2))
    (hm0 : w (v 0) ≤ min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))))
    (hm1 : w (v 1) ≤ min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))))
    (hbe : min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) ≤ w (a 0 + a 1))
    (hjs : w439130.w559789.w541482 D w δ a = w (v 0 / v 2) * w (v 1 / v 2) * w121925 ^ 7)
    (w513829 : J ≤ max w121925 (max (w (v407895 D (v 1 / v 3))) (w (v407895 D (v 0 / v 3)))))
    (hR : R = w439130.w559789.w450672 D w δ a) :
    (w (v 0 / v 2) ^ 8 * w (v 1 / v 2) ^ 2 *
      max J (max (w (v407895 D (v 1 / v 3))) (w (v407895 D (v 0 / v 3)))) ^ 14) ^ 7 ≤ R := by
  have hnz : w (v 2) ≠ 0 := (Valuation.ne_zero_iff w).2 (w573381 2)
  have w917482 : min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) ≠ 0 := by
    intro h; rw [h] at hm0
    exact (Valuation.ne_zero_iff w).2 (w573381 0) (le_antisymm hm0 zero_le)
  have w890153 : v081207 w a = min (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) / w (v 2) := by
    rw [v081207, hna]
  have hr0 : w (v 0 / v 2) = w (v 0) / w (v 2) := map_div₀ _ _ _
  have hr1 : w (v 1 / v 2) = w (v 1) / w (v 2) := map_div₀ _ _ _
  have w922401 : w439130.w559789.pp D w v 1 3 = w (v 1 / v 2) * w (v407895 D (v 1 / v 3)) ^ 7 := by
    unfold w439130.w559789.pp; rw [w867565, w993211 w _ _ _ _ (w573381 2) w492195, map_pow]
  have w830739 : w439130.w559789.pp D w v 0 3 = w (v 0 / v 2) * w (v407895 D (v 0 / v 3)) ^ 7 := by
    unfold w439130.w559789.pp; rw [w867565, w993211 w _ _ _ _ (w573381 2) w492195, map_pow]
  have hE : ∀ i j, w439130.w559789.pp D w v i j ≤ w439130.w559789.f670928 D w a := fun i j => by
    rw [hep]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D w v c.1 c.2)
      (Finset.mem_univ (i, j))
  have hz := w982239 D w δ a
  refine w623580 _ _ (v081207 w a) (w (a 0 + a 1) / n746359 w a) (w439130.w559789.f670928 D w a) _ _ w121925 J R
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ w513829 ?_ ?_
  · rw [w890153]; exact div_ne_zero w917482 hnz
  · rw [hr0, div_le_iff₀ (zero_lt_iff.2 hnz), one_mul]; exact w729378
  · rw [hr1, div_le_iff₀ (zero_lt_iff.2 hnz), one_mul]; exact w709795
  · rw [hr0, w890153]; exact w273025 hm0
  · rw [hr1, w890153]; exact w273025 hm1
  · rw [w890153, hna]; exact w273025 hbe
  · rw [← w922401]; exact hE 1 3
  · rw [← w830739]; exact hE 0 3
  · rw [hR]; exact hz.1
  · rw [hR, ← hjs]; exact hz.2

theorem w453913 (hA : w851393) (hS : v652425) (hN : w558669) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (w190203 : w702175 S.w579066 S.δ0 q0) (hq : ∀ d, w702175 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ w623087 D (S.w d) (w694462 i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < n746359 (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = n746359 (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = n746359 (S.w d) (u ∘ σ))
    (w860464 : (∀ i, ¬ w623087 D S.w579066 (w694462 i (u ∘ σ)))) (w918091 : S.w579066 ((u ∘ σ) 0) < n746359 S.w579066 (u ∘ σ)) (h2' : S.w579066 ((u ∘ σ) 2) = n746359 S.w579066 (u ∘ σ)) (w977972 : S.w579066 ((u ∘ σ) 3) = n746359 S.w579066 (u ∘ σ))
    (hz : w381277 D S.w579066 u) :
    v885041 S.w579066 u (((u ∘ σ) 0 * v674267 D S.δ0 q0 ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      v407895 D ((u ∘ σ) 1 / (u ∘ σ) 3) * w868153 D (u ∘ σ) / (u ∘ σ) 2) -
      ((u ∘ σ) 0 * v674267 D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      v407895 D ((u ∘ σ) 1 / (u ∘ σ) 3) * w868153 D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.w579066 2 ^ 49 * w492462 D S.w579066 S.δ0 u := by
  have w387345 : S.w579066 2 < 1 := by simpa using S.small
  have w573381 : w439130.w559789.w897359 D (u ∘ σ) := w537668 hu σ
  have w175097 := (hS K F D u hu S.w579066 S.δ0 q0 w387345 S.w121116 w190203).2.1
  have w592610 : w492462 D S.w579066 S.δ0 (u ∘ σ) = w492462 D S.w579066 S.δ0 u := w175097 σ
  have w181890 : ∀ τ : Perm (Fin 4), w492462 D S.w579066 S.δ0 ((u ∘ σ) ∘ τ) = w492462 D S.w579066 S.δ0 u :=
    fun τ => w175097 (τ.trans σ)
  have w904201 : w439130.w559789.f670928 D S.w579066 u = w439130.w559789.f670928 D S.w579066 (u ∘ σ) :=
    (w483546 D S.w579066 u σ).symm
  have w728137 : ∏ i, u i = (u ∘ σ) 0 * (u ∘ σ) 1 * (u ∘ σ) 2 * (u ∘ σ) 3 := by
    rw [← Equiv.prod_comp σ u]; exact Fin.prod_univ_four _
  have hu0 : u 0 = (u ∘ σ) 0 := by simp [hσ]
  obtain ⟨i, hi⟩ := hz
  have w498994 : w694462 i u = (u ∘ σ) ∘ ⇑((Equiv.swap 1 i.succ).trans σ.symm) := by
    funext x; simp [w694462]
  rw [w498994, w904201] at hi
  unfold w439130.w559789.o153732 at hi
  simp only [w903824 D S.w579066 (u ∘ σ) ((Equiv.swap 1 i.succ).trans σ.symm)] at hi
  have w401770 : ((Equiv.swap 1 i.succ).trans σ.symm) 0 = 0 := by
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm,
      Equiv.symm_apply_eq, hσ]
  have hcases := w641346 (w439130.w559789.pp D S.w579066 (u ∘ σ))
    (w625001 D S.w579066 (u ∘ σ) w573381.ne) _ w401770 _ hi
  clear hi w498994 w401770
  generalize u ∘ σ = v at *
  have w713276 := w573381.ne
  have w279899 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (_root_.map_ne_zero _).2 two_ne_zero
  have w867565 : n746359 S.w579066 v = S.w579066 (v 2) := h2'.symm
  have w492195 : S.w579066 (v 3) = S.w579066 (v 2) := w977972.trans h2'.symm
  have hnz : S.w579066 (v 2) ≠ 0 := (Valuation.ne_zero_iff _).2 (w713276 2)
  have hle : ∀ k, S.w579066 (v k) ≤ S.w579066 (v 2) := fun k => by
    rw [← w867565]; exact Finset.le_sup (f := fun i => S.w579066 (v i)) (Finset.mem_univ k)
  have hx0 : S.w579066 (v 0) < S.w579066 (v 2) := by rw [← w867565]; exact w918091
  have s1 : (Equiv.swap (0 : Fin 4) 2) 1 = 1 := by decide
  have s2 : (Equiv.swap (0 : Fin 4) 2) 2 = 0 := by decide
  have w624511 : (Equiv.swap (0 : Fin 4) 2) 3 = 3 := by decide
  have hhf : ∀ δ qq, v674267 D δ qq (v ∘ Equiv.swap 0 2) =
      v489398 D δ qq (-(v 1 / v 3)) (-(v 0 / v 3)) := by
    intro δ qq; simp only [v674267, Function.comp_apply, s1, s2, w624511, neg_div]
  have w133591 : v 1 / v 3 ≠ 0 := div_ne_zero (w713276 1) (w713276 3)
  have w624860 : v 0 / v 3 ≠ 0 := div_ne_zero (w713276 0) (w713276 3)
  have w062544 := hA.2.2.2 K F D u hu S q0 q hB w190203 hq d (-(v 1 / v 3)) (-(v 0 / v 3))
    (neg_ne_zero.2 w133591) (neg_ne_zero.2 w624860)
  rw [hhf, hhf]
  generalize v489398 D S.δ0 q0 (-(v 1 / v 3)) (-(v 0 / v 3)) = H0 at w062544 ⊢
  generalize v489398 D (S.δ d) (q d) (-(v 1 / v 3)) (-(v 0 / v 3)) = w776185 at w062544 ⊢
  generalize v407895 D (v 1 / v 3) * w868153 D v / v 2 = c
  have w240261 : size D S.w579066 S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) =
      max (S.w579066 (w403562 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
        (max (S.w579066 (v407895 D (v 1 / v 3))) (S.w579066 (v407895 D (v 0 / v 3)))) := by
    simp only [size, w531511]
  have hY : S.w579066 (H0 - w776185) ≤ S.w579066 2 * (max (S.w579066 (w403562 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
      (max (S.w579066 (v407895 D (v 1 / v 3))) (S.w579066 (v407895 D (v 0 / v 3))))) ^ 2 := by
    rw [Valuation.map_sub_swap, ← w240261]; exact w062544
  obtain ⟨Z, w512847⟩ : ∃ Z, Z = max (S.w579066 (w403562 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
      (max (S.w579066 (v407895 D (v 1 / v 3))) (S.w579066 (v407895 D (v 0 / v 3)))) := ⟨_, rfl⟩
  rw [← w512847] at hY
  have hX : (∏ i, u i) ^ 2 * ((v 0 * H0 / v 2 ^ 2 + c) - (v 0 * w776185 / v 2 ^ 2 + c)) ^ 7 / u 0 =
      (v 0 / v 2) ^ 8 * (v 1 / v 2) ^ 2 * (v 3 / v 2) ^ 2 * (H0 - w776185) ^ 7 := by
    have := w713276 0; have := w713276 1; have := w713276 2; have := w713276 3
    rw [w728137, hu0, show (v 0 * H0 / v 2 ^ 2 + c) - (v 0 * w776185 / v 2 ^ 2 + c) =
      v 0 * (H0 - w776185) / v 2 ^ 2 by ring]
    field_simp
  have w223115 : S.w579066 (v 3 / v 2) = 1 := by rw [map_div₀, w492195, div_self hnz]
  have w247376 : v885041 S.w579066 u ((v 0 * H0 / v 2 ^ 2 + c) - (v 0 * w776185 / v 2 ^ 2 + c)) ≤
      S.w579066 2 ^ 49 * (S.w579066 (v 0 / v 2) ^ 8 * S.w579066 (v 1 / v 2) ^ 2 * Z ^ 14) ^ 7 := by
    unfold v885041
    rw [hX, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, w223115, one_pow,
      mul_one]
    calc _ ≤ (S.w579066 (v 0 / v 2) ^ 8 * S.w579066 (v 1 / v 2) ^ 2 * (S.w579066 2 * Z ^ 2) ^ 7) ^ 7 := by
          gcongr
      _ = _ := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]; ac_rfl
  refine w247376.trans (mul_le_mul_right ?_ _)
  rw [w512847]
  have w123077 : S.w579066 (w403562 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))) ≤
      max (S.w579066 (w403562 D S.δ0 (v 1 / v 3) (v 0 / v 3)))
        (max (S.w579066 (v407895 D (v 1 / v 3))) (S.w579066 (v407895 D (v 0 / v 3)))) := by
    have e := w829653 D S.w121116 (v 1 / v 3) (v 0 / v 3) w133591 w624860 w279899
    rw [show w403562 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) =
      (w403562 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) - w403562 D S.δ0 (v 1 / v 3) (v 0 / v 3)) +
        w403562 D S.δ0 (v 1 / v 3) (v 0 / v 3) by ring]
    exact (Valuation.map_add _ _ _).trans (max_le (e.trans (le_max_right _ _)) (le_max_left _ _))
  rcases hcases with hc | hc | hc
  ·
    have w993545 : ¬ w439130.w559789.w623087 D S.w579066 v := by
      have h := w860464 0
      rwa [show w694462 0 v = v by funext x; simp [w694462]] at h
    have hnn : w439130.w559789.o153732 D S.w579066 v < w439130.w559789.f670928 D S.w579066 v := hc
    have hR := (hS K F D v w573381 S.w579066 S.δ0 q0 w387345 S.w121116 w190203).2.2 hnn
    have hjs : w439130.w559789.w541482 D S.w579066 S.δ0 v = S.w579066 (v 0 / v 2) * S.w579066 (v 1 / v 2) *
        S.w579066 (w403562 D S.δ0 (v 3 / v 1) (v 0 / v 1)) ^ 7 := by
      rw [w439130.w559789.w541482, if_neg w993545, if_neg (ne_of_lt w918091),
        w595815 D S.w579066 S.δ0 (w023256 v) (v 0) (v 1) (v 2) (v 3) ?_ ?_ (w713276 2) w492195]
      · rfl
      · rw [Fin.prod_univ_four]; show v 2 * v 3 * v 0 * v 1 = _; ring
      · rw [w182979, w018379, w867565]
    have w513829 : S.w579066 (w403562 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))) ≤
        max (S.w579066 (w403562 D S.δ0 (v 3 / v 1) (v 0 / v 1)))
          (max (S.w579066 (v407895 D (v 1 / v 3))) (S.w579066 (v407895 D (v 0 / v 3)))) := by
      have e := w510498 D S.w121116 (v 1 / v 3) (v 0 / v 3) w133591 w624860 w279899
      have e1 : (v 1 / v 3)⁻¹ = v 3 / v 1 := inv_div _ _
      have e2 : v 0 / v 3 / (v 1 / v 3) = v 0 / v 1 := by
        rw [div_div_div_cancel_right₀ (w713276 3)]
      rw [e1, e2] at e
      refine w123077.trans (max_le ?_ (le_max_right _ _))
      rw [show w403562 D S.δ0 (v 1 / v 3) (v 0 / v 3) =
        (w403562 D S.δ0 (v 3 / v 1) (v 0 / v 1) + w403562 D S.δ0 (v 1 / v 3) (v 0 / v 3)) -
          w403562 D S.δ0 (v 3 / v 1) (v 0 / v 1) by ring]
      refine (Valuation.map_sub _ _ _).trans (max_le (e.trans (le_max_right _ _)) (le_max_left _ _))
    have hbe : min (max (S.w579066 (v 0)) (S.w579066 (v 1))) (max (S.w579066 (v 2)) (S.w579066 (v 3))) ≤
        S.w579066 (v 0 + v 1) := by
      refine (min_le_left _ _).trans ?_
      have hN : ¬ (S.w579066 (v 0 + v 1) < S.w579066 (v 1) ∧ S.w579066 (v 0 + v 1) < S.w579066 (v 3)) :=
        fun h => w993545 (by unfold w439130.w559789.w623087; exact ⟨hnn, h⟩)
      rcases not_and_or.1 hN with h | h
      · rw [not_lt] at h
        refine max_le ?_ h
        have e : v 0 = (v 0 + v 1) - v 1 := by ring
        exact (congrArg S.w579066 e).trans_le ((Valuation.map_sub _ _ _).trans (max_le le_rfl h))
      · rw [not_lt, w492195] at h
        exact max_le ((hle 0).trans h) ((hle 1).trans h)
    rw [← w592610, hR]
    exact w621554 D S.w579066 S.δ0 v v _ _ _ w713276 hx0.le (hle 1) w492195 w867565 rfl w867565
      (le_min (le_max_left _ _) ((hle 0).trans (le_max_left _ _)))
      (le_min (le_max_right _ _) ((hle 1).trans (le_max_left _ _))) hbe hjs w513829 rfl
  ·
    obtain ⟨τ, t0, t1, t2, w823203⟩ : ∃ τ : Perm (Fin 4), τ 0 = 2 ∧ τ 1 = 0 ∧ τ 2 = 1 ∧ τ 3 = 3 :=
      ⟨Equiv.swap 0 2 * Equiv.swap 1 2, by decide, by decide, by decide, by decide⟩
    have a0 : (v ∘ τ) 0 = v 2 := by simp [t0]
    have a1 : (v ∘ τ) 1 = v 0 := by simp [t1]
    have a2 : (v ∘ τ) 2 = v 1 := by simp [t2]
    have a3 : (v ∘ τ) 3 = v 3 := by simp [w823203]
    have hnn : w439130.w559789.o153732 D S.w579066 (v ∘ τ) < w439130.w559789.f670928 D S.w579066 (v ∘ τ) := by
      unfold w439130.w559789.o153732
      rw [w903824, w903824, w483546, t0, t1, t2, w823203]; exact hc
    have hR := (hS K F D (v ∘ τ) (w537668 w573381 τ) S.w579066 S.δ0 q0 w387345 S.w121116 w190203).2.2 hnn
    have hsum : S.w579066 ((v ∘ τ) 0 + (v ∘ τ) 1) = S.w579066 (v 2) := by
      rw [a0, a1]; exact Valuation.map_add_eq_of_lt_left S.w579066 hx0
    have w993545 : ¬ w439130.w559789.w623087 D S.w579066 (v ∘ τ) := by
      intro hN
      unfold w439130.w559789.w623087 at hN
      have h := hN.2.1
      rw [hsum, a1] at h
      exact absurd h (not_lt.2 hx0.le)
    have hna : n746359 S.w579066 (v ∘ τ) = S.w579066 (v 2) := by rw [w018379, w867565]
    have hjs : w439130.w559789.w541482 D S.w579066 S.δ0 (v ∘ τ) = S.w579066 (v 0 / v 2) * S.w579066 (v 1 / v 2) *
        S.w579066 (w403562 D S.δ0 (v 0 / v 3) (v 1 / v 3)) ^ 7 := by
      rw [w439130.w559789.w541482, if_neg w993545, if_pos (by rw [a0, hna]),
        w595815 D S.w579066 S.δ0 (v ∘ τ) (v 0) (v 1) (v 2) (v 3) ?_ hna (w713276 2) w492195, a1, a2, a3]
      rw [show ∏ i, (v ∘ τ) i = ∏ i, v (τ i) from rfl, Equiv.prod_comp τ v, Fin.prod_univ_four]
    have w513829 : S.w579066 (w403562 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))) ≤
        max (S.w579066 (w403562 D S.δ0 (v 0 / v 3) (v 1 / v 3)))
          (max (S.w579066 (v407895 D (v 1 / v 3))) (S.w579066 (v407895 D (v 0 / v 3)))) := by
      rwa [w761168 D S.δ0 (v 0 / v 3), Valuation.map_neg]
    rw [← w181890 τ, hR]
    refine w621554 D S.w579066 S.δ0 v (v ∘ τ) _ _ _ w713276 hx0.le (hle 1) w492195 hna
      (w483546 D S.w579066 v τ) w867565 ?_ ?_ ?_ hjs w513829 rfl
    · rw [a0, a1, a2, a3]
      exact le_min (le_max_right _ _) ((hle 0).trans (w492195 ▸ le_max_right _ _))
    · rw [a0, a1, a2, a3]
      exact le_min ((hle 1).trans (le_max_left _ _)) (le_max_left _ _)
    · rw [hsum, a0, a1]
      exact (min_le_left _ _).trans (max_le le_rfl (hle 0))
  ·
    obtain ⟨τ, t0, t1, t2, w823203⟩ : ∃ τ : Perm (Fin 4), τ 0 = 0 ∧ τ 1 = 3 ∧ τ 2 = 2 ∧ τ 3 = 1 :=
      ⟨Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
    have a0 : (v ∘ τ) 0 = v 0 := by simp [t0]
    have a1 : (v ∘ τ) 1 = v 3 := by simp [t1]
    have a2 : (v ∘ τ) 2 = v 2 := by simp [t2]
    have a3 : (v ∘ τ) 3 = v 1 := by simp [w823203]
    have hnn : w439130.w559789.o153732 D S.w579066 (v ∘ τ) < w439130.w559789.f670928 D S.w579066 (v ∘ τ) := by
      unfold w439130.w559789.o153732
      rw [w903824, w903824, w483546, t0, t1, t2, w823203]; exact hc
    have hR := (hS K F D (v ∘ τ) (w537668 w573381 τ) S.w579066 S.δ0 q0 w387345 S.w121116 w190203).2.2 hnn
    have hsum : S.w579066 ((v ∘ τ) 0 + (v ∘ τ) 1) = S.w579066 (v 2) := by
      rw [a0, a1, Valuation.map_add_eq_of_lt_right S.w579066
        (show S.w579066 (v 0) < S.w579066 (v 3) by rw [w492195]; exact hx0), w492195]
    have w993545 : ¬ w439130.w559789.w623087 D S.w579066 (v ∘ τ) := by
      intro hN
      unfold w439130.w559789.w623087 at hN
      have h := hN.2.1
      rw [hsum, a1, w492195] at h
      exact lt_irrefl _ h
    have hna : n746359 S.w579066 (v ∘ τ) = S.w579066 (v 2) := by rw [w018379, w867565]
    have hjs : w439130.w559789.w541482 D S.w579066 S.δ0 (v ∘ τ) = S.w579066 (v 0 / v 2) * S.w579066 (v 1 / v 2) *
        S.w579066 (w403562 D S.δ0 (v 1 / v 3) (v 0 / v 3)) ^ 7 := by
      rw [w439130.w559789.w541482, if_neg w993545, if_neg (by rw [a0, hna]; exact ne_of_lt hx0),
        w595815 D S.w579066 S.δ0 (w023256 (v ∘ τ)) (v 0) (v 1) (v 2) (v 3) ?_ ?_ (w713276 2) w492195]
      · show _ * _ * S.w579066 (w403562 D S.δ0 ((v ∘ τ) 3 / (v ∘ τ) 1) ((v ∘ τ) 0 / (v ∘ τ) 1)) ^ 7 = _
        rw [a0, a1, a3]
      · rw [Fin.prod_univ_four]
        show (v ∘ τ) 2 * (v ∘ τ) 3 * (v ∘ τ) 0 * (v ∘ τ) 1 = _
        rw [a0, a1, a2, a3]; ring
      · rw [w182979, w018379, hna]
    rw [← w181890 τ, hR]
    refine w621554 D S.w579066 S.δ0 v (v ∘ τ) _ _ _ w713276 hx0.le (hle 1) w492195 hna
      (w483546 D S.w579066 v τ) w867565 ?_ ?_ ?_ hjs (w123077) rfl
    · rw [a0, a1, a2, a3]
      exact le_min (le_max_left _ _) ((hle 0).trans (le_max_left _ _))
    · rw [a0, a1, a2, a3]
      exact le_min ((hle 1).trans (w492195 ▸ le_max_right _ _)) (le_max_right _ _)
    · rw [hsum, a0, a1, w492195]
      exact (min_le_left _ _).trans (max_le (hle 0) le_rfl)

theorem w917635 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : n746359 w (u ∘ τ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem w038844 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ τ) i j = pp D w u (τ i) (τ j) := by
  simp only [pp, w917635, Function.comp]

theorem w654134 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) :
    w439130.w559789.f670928 D w (u ∘ τ) = w439130.w559789.f670928 D w u := by
  unfold w439130.w559789.f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w038844]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ τ) c.1 c.2)
      (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa [w038844] using this

theorem w830448 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : v407895 D x⁻¹ = -v407895 D x := by
  by_cases hx : x = 0
  · simp [v407895, hx]
  · simp only [v407895, Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem w996106 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], w830448,
    Odd.neg_pow (by decide), mul_neg, Valuation.map_neg, mul_comm (u j) (u i)]

theorem w571246 (a b c : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    (b = swap 1 a 2 ∧ c = swap 1 a 3) ∨ (b = swap 1 a 3 ∧ c = swap 1 a 2) := by
  revert a b c
  decide

theorem w288267 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (hτ : τ 0 = 0) :
    w381277 D w (u ∘ τ) → w381277 D w u := by
  rintro ⟨i, hi⟩
  set ρ : Perm (Fin 4) := (swap 1 i.succ).trans τ with w782590
  have hρ : w694462 i (u ∘ τ) = u ∘ ρ := by
    ext k; simp [w694462, ρ]
  have w401770 : ρ 0 = 0 := by
    simp only [w782590, Equiv.trans_apply]
    rw [swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero i).symm, hτ]
  have w713276 : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b h e => h (ρ.injective e)
  have h1 : ρ 1 ≠ 0 := w401770 ▸ w713276 1 0 (by decide)
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, j.succ = ρ 1 := ⟨(ρ 1).pred h1, Fin.succ_pred _ _⟩
  refine ⟨j, ?_⟩
  rw [hρ, w654134] at hi
  have e1 : w439130.w559789.o153732 D w (u ∘ ρ) = max (pp D w u 0 (ρ 1)) (pp D w u (ρ 2) (ρ 3)) := by
    simp only [w439130.w559789.o153732, w038844, w401770]
  have e2 : w439130.w559789.o153732 D w (w694462 j u) =
      max (pp D w u 0 (ρ 1)) (pp D w u (swap 1 (ρ 1) 2) (swap 1 (ρ 1) 3)) := by
    have : w694462 j u = u ∘ (swap 1 j.succ : Perm (Fin 4)) := rfl
    rw [this]
    simp only [w439130.w559789.o153732, w038844, hj]
    rw [swap_apply_of_ne_of_ne (by decide) (hj ▸ Fin.succ_ne_zero j).symm, swap_apply_left]
  have w694113 : w439130.w559789.o153732 D w (w694462 j u) = w439130.w559789.o153732 D w (u ∘ ρ) := by
    rw [e1, e2]
    rcases w571246 (ρ 1) (ρ 2) (ρ 3) h1 (w401770 ▸ w713276 2 0 (by decide))
      (w401770 ▸ w713276 3 0 (by decide)) (w713276 1 2 (by decide)) (w713276 1 3 (by decide))
      (w713276 2 3 (by decide)) with ⟨hb, hc⟩ | ⟨hb, hc⟩
    · rw [hb, hc]
    · rw [hb, hc, w996106 D w u (swap 1 (ρ 1) 3)]
  rw [w694113]
  exact hi

theorem w758949 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ) (two : (2 : F) ≠ 0)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (w403562 D δ (-x) (-y)) ≤ max (w (w403562 D δ x y)) (max (w (v407895 D x)) (w (v407895 D y))) := by
  have h2 : w 2 ≠ 0 := by simpa using two
  have w522544 : δ 0 = 0 := by
    have := hδ.add 0 0
    simpa using this
  have hneg : ∀ z : F, w (δ (-z) + δ z) ≤ w 2 * w z := by
    intro z
    have := hδ.add z (-z)
    rw [add_neg_cancel, w522544, Valuation.map_neg, max_self, ← Valuation.map_neg] at this
    simpa [add_comm] using this
  set e1 := δ (-x) + δ x with he1
  set e2 := δ (-y) + δ y with w441559
  have key : w403562 D δ (-x) (-y) = w403562 D δ x y + ((e2 / y) * v407895 D x - (e1 / x) * v407895 D y) / 2 := by
    have a1 : δ (-x) = e1 - δ x := by rw [he1]; ring
    have a2 : δ (-y) = e2 - δ y := by rw [w441559]; ring
    simp only [w403562, symbol, v407895, map_neg, a1, a2]
    field_simp
    ring
  have b : ∀ (e z t : F), z ≠ 0 → w e ≤ w 2 * w z → w (e / z * t) ≤ w 2 * w t := by
    intro e z t hz he
    have hz' : w z ≠ 0 := by simpa using hz
    rw [map_mul, Valuation.map_div, div_eq_mul_inv]
    calc w e * (w z)⁻¹ * w t ≤ w 2 * w z * (w z)⁻¹ * w t := by gcongr
      _ = w 2 * w t := by rw [mul_assoc (w 2), mul_inv_cancel₀ hz', mul_one]
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr h2)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · calc _ ≤ w 2 * w (v407895 D x) := b _ _ _ hy (hneg y)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_left _ _
  · calc _ ≤ w 2 * w (v407895 D y) := b _ _ _ hx (hneg x)
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_right _ _

theorem w201500 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (π : Perm (Fin 4)) : w439130.w559789.w897359 D (u ∘ π) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp π u
  ne i := hu.ne (π i)
  off i j hij := hu.off (π i) (π j) (π.injective.ne hij)
  w727026 := by
    obtain ⟨i, j, h⟩ := hu.w727026
    exact ⟨π.symm i, π.symm j, by simpa using h⟩

theorem w199433 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : v489398 D δ q g h = v489398 D δ q h g := by
  unfold v489398 w403562 symbol
  ring

theorem w612021 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : w403562 D δ g h = -w403562 D δ h g := by
  unfold w403562 symbol
  ring

theorem w347966 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    v407895 D (x / y) = v407895 D x - v407895 D y := by
  simp only [v407895, div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul]
  field_simp
  ring

theorem w579853 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : ∀ g, w (q g) ≤ w g ^ 2)
    (g h : F) : w (v489398 D δ q g h) ≤ size D w δ g h ^ 2 := by
  have hr : ∀ z : F, w (q z / z ^ 2) ≤ 1 := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · have hz' : 0 < w z ^ 2 := by
        have : w z ≠ 0 := by simpa using hz
        exact pow_pos (zero_lt_iff.mpr this) 2
      rw [Valuation.map_div, map_pow, div_le_iff₀ hz', one_mul]
      exact hq z
  have sj : w (w403562 D δ g h) ≤ size D w δ g h := le_max_left _ _
  have sg : w (v407895 D g) ≤ size D w δ g h := le_max_of_le_right (le_max_left _ _)
  have sh : w (v407895 D h) ≤ size D w δ g h := le_max_of_le_right (le_max_right _ _)
  have t1 : w (w403562 D δ g h ^ 2) ≤ size D w δ g h ^ 2 := by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le sj 2
  have t2 : ∀ a b : F, w (v407895 D b) ≤ size D w δ g h →
      w (q a / a ^ 2 * v407895 D b ^ 2) ≤ size D w δ g h ^ 2 := by
    intro a b hb
    rw [map_mul, map_pow]
    calc _ ≤ 1 * size D w δ g h ^ 2 := mul_le_mul' (hr a) (pow_le_pow_left₀ zero_le hb 2)
      _ = _ := one_mul _
  have w748634 : w (v407895 D g * v407895 D h) ≤ size D w δ g h ^ 2 := by
    rw [map_mul, sq]; exact mul_le_mul' sg sh
  unfold v489398
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans
    (max_le ((Valuation.map_add _ _ _).trans (max_le t1 (t2 g h sh))) (t2 h g sg))) w748634)


theorem w064449 (hA : w851393) (hS : v652425) (hN : w558669) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (w190203 : w702175 S.w579066 S.δ0 q0) (hq : ∀ d, w702175 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ w623087 D (S.w d) (w694462 i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < n746359 (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = n746359 (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = n746359 (S.w d) (u ∘ σ))
    (w860464 : (∀ i, ¬ w623087 D S.w579066 (w694462 i (u ∘ σ)))) (w918091 : S.w579066 ((u ∘ σ) 0) = n746359 S.w579066 (u ∘ σ)) (h2' : S.w579066 ((u ∘ σ) 2) = n746359 S.w579066 (u ∘ σ)) (w977972 : S.w579066 ((u ∘ σ) 3) = n746359 S.w579066 (u ∘ σ))
    (hz : ¬ w381277 D S.w579066 u) :
    v885041 S.w579066 u ((v674267 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) -
      ((u ∘ σ) 0 * v674267 D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      v407895 D ((u ∘ σ) 1 / (u ∘ σ) 3) * w868153 D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.w579066 2 ^ 49 * w492462 D S.w579066 S.δ0 u := by
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have two : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rw [map_ofNat, map_zero] at h
    exact h
  have w047883 := hS K F D u hu S.w579066 S.δ0 q0 h2 S.w121116 w190203
  have w606045 : n746359 S.w579066 (u ∘ σ) = n746359 S.w579066 u := w917635 _ _ _
  have w525928 : ¬ w381277 D S.w579066 (u ∘ σ) := fun h => hz (w288267 D S.w579066 u σ hσ h)
  have w181890 : w439130.w559789.w492462 D S.w579066 S.δ0 u = (max (w439130.w559789.f670928 D S.w579066 (u ∘ σ))
      (Finset.univ.sup fun k => w648164 D S.w579066 S.δ0 ((u ∘ σ) ∘ swap 0 k))) ^ 14 := by
    rw [← w047883.2.1 σ]
    simp only [w439130.w559789.w492462, w525928, ↓reduceDIte]
  set τ : Perm (Fin 4) := (swap 0 2).trans ((swap 0 1).trans σ) with hτ
  have w812059 : n746359 S.w579066 (u ∘ τ) = n746359 S.w579066 u := w917635 _ _ _
  set v := u ∘ σ with w573381
  have c0 : (u ∘ τ) 0 = v 2 := by simp [hτ, w573381, swap_apply_def]
  have c1 : (u ∘ τ) 1 = v 0 := by simp [hτ, w573381, swap_apply_def]
  have c2 : (u ∘ τ) 2 = v 1 := by simp [hτ, w573381, swap_apply_def]
  have w915672 : (u ∘ τ) 3 = v 3 := by simp [hτ, w573381, swap_apply_def]
  set w := S.w579066 with hw
  set N := n746359 w u with hN
  have w879684 : ∀ i, v i ≠ 0 := fun i => hu.ne (σ i)
  have w961853 : v 0 = u 0 := by simp [w573381, hσ]
  have hw0 : w (v 0) = N := w918091.trans w606045
  have w503105 : w (v 2) = N := h2'.trans w606045
  have w466624 : w (v 3) = N := w977972.trans w606045
  have w595136 : N ≠ 0 := by rw [← hw0]; simpa using w879684 0
  have w128625 : 0 < N := zero_lt_iff.mpr w595136
  have hle : ∀ i, w (v i) ≤ N := fun i =>
    w606045 ▸ Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have w728137 : ∏ i, u i = ∏ i, v i := (Equiv.prod_comp σ u).symm
  set P := w (∏ i, v i) with hP
  have w188036 : P = N * w (v 1) * N * N := by
    rw [hP, Fin.prod_univ_four, map_mul, map_mul, map_mul, hw0, w503105, w466624]
  have ha0 : v 1 / v 3 ≠ 0 := div_ne_zero (w879684 1) (w879684 3)
  have w055743 : v 0 / v 3 ≠ 0 := div_ne_zero (w879684 0) (w879684 3)
  set s := max (max (w (w403562 D S.δ0 (v 1 / v 3) (v 0 / v 3))) (w (w403562 D S.δ0 (v 1 / v 3) (v 2 / v 3))))
    (max (w (v407895 D (v 1 / v 3))) (max (w (v407895 D (v 0 / v 3))) (w (v407895 D (v 2 / v 3))))) with hs
  set M := max (w439130.w559789.f670928 D w v) (Finset.univ.sup fun k => w648164 D w S.δ0 (v ∘ swap 0 k))
    with hM
  have w994186 : w (w403562 D S.δ0 (v 1 / v 3) (v 0 / v 3)) ≤ s := le_max_of_le_left (le_max_left _ _)
  have w209774 : w (w403562 D S.δ0 (v 1 / v 3) (v 2 / v 3)) ≤ s := le_max_of_le_left (le_max_right _ _)
  have w537118 : w (v407895 D (v 1 / v 3)) ≤ s := le_max_of_le_right (le_max_left _ _)
  have w582664 : w (v407895 D (v 0 / v 3)) ≤ s := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have sc : w (v407895 D (v 2 / v 3)) ≤ s := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have w950100 : w (v 1) / N ≤ 1 := (div_le_iff₀ w128625).2 (by simpa using hle 1)
  have w416336 : ∀ i j, pp D w v i j ≤ M := fun i j => le_trans
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j)))
    (le_max_left _ _)
  have ta : P * w (v407895 D (v 1 / v 3)) ^ 7 / N ^ 4 ≤ M := by
    have e : pp D w v 1 3 = P * w (v407895 D (v 1 / v 3)) ^ 7 / N ^ 4 := by
      simp only [pp, map_mul, map_pow, w606045, w466624, w188036]
      field_simp
    exact e ▸ w416336 1 3
  have w975862 : ∀ i : Fin 4, w (v i) = N → P * w (v407895 D (v i / v 3)) ^ 7 / N ^ 4 ≤ M := by
    intro i hi
    have e : P * w (v407895 D (v i / v 3)) ^ 7 / N ^ 4 = pp D w v i 3 * (w (v 1) / N) := by
      simp only [pp, map_mul, map_pow, w606045, w466624, hi, w188036]
      field_simp
    rw [e]
    calc _ ≤ pp D w v i 3 * 1 := mul_le_mul' le_rfl w950100
      _ ≤ M := by rw [mul_one]; exact w416336 i 3
  have tb := w975862 0 hw0
  have w525304 := w975862 2 w503105
  have s1 : (swap 0 2 : Perm (Fin 4)) 1 = 1 := by decide
  have s2 : (swap 0 2 : Perm (Fin 4)) 2 = 0 := by decide
  have w624511 : (swap 0 2 : Perm (Fin 4)) 3 = 3 := by decide
  have w359690 : P * w (w403562 D S.δ0 (v 1 / v 3) (v 0 / v 3)) ^ 7 / N ^ 4 ≤ M := by
    have e : w648164 D w S.δ0 (v ∘ swap 0 2) =
        P * w (w403562 D S.δ0 (v 1 / v 3) (v 0 / v 3)) ^ 7 / N ^ 4 := by
      simp only [w648164, map_mul, map_pow, w917635, w606045, Function.comp_apply, s1, s2, w624511,
        Equiv.prod_comp, hP]
    rw [← e]
    refine le_trans ?_ (le_max_right _ _)
    exact Finset.le_sup (f := fun k => w648164 D w S.δ0 (v ∘ swap 0 k)) (Finset.mem_univ 2)
  have w337522 : P * w (w403562 D S.δ0 (v 1 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 ≤ M := by
    have e : w648164 D w S.δ0 v = P * w (w403562 D S.δ0 (v 1 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 := by
      simp only [w648164, map_mul, map_pow, w606045, hP]
    rw [← e]
    refine le_trans ?_ (le_max_right _ _)
    have := Finset.le_sup (f := fun k => w648164 D w S.δ0 (v ∘ swap 0 k)) (Finset.mem_univ 0)
    simpa using this
  have hmax : ∀ x y : Γ, P * x ^ 7 / N ^ 4 ≤ M → P * y ^ 7 / N ^ 4 ≤ M →
      P * (max x y) ^ 7 / N ^ 4 ≤ M := by
    intro x y hx hy
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have w684822 : P * s ^ 7 / N ^ 4 ≤ M :=
    hmax _ _ (hmax _ _ w359690 w337522) (hmax _ _ ta (hmax _ _ tb w525304))
  have w911259 : ∀ z : F, v407895 D (-z) = v407895 D z := fun z => by simp [v407895, neg_div_neg_eq]
  have w829656 : size D w S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3)) ≤ s := by
    unfold size
    rw [w911259, w911259]
    exact max_le ((w758949 D w S.δ0 (by simpa using S.w121116) two _ _ ha0 w055743).trans
      (max_le w994186 (max_le w537118 w582664))) (max_le w537118 w582664)
  have w820797 : ∀ δ q, v674267 D δ q v = v489398 D δ q (-(v 1 / v 3)) (-(v 2 / v 3)) := by
    intro δ q
    simp only [v674267, neg_div]
  have w513270 : ∀ δ q, v674267 D δ q (v ∘ swap 0 2) = v489398 D δ q (-(v 1 / v 3)) (-(v 0 / v 3)) := by
    intro δ q
    simp only [v674267, Function.comp_apply, s1, s2, w624511, neg_div]
  have hU := hA.2.2.2 K F D u hu S q0 q hB w190203 hq d (-(v 1 / v 3)) (-(v 0 / v 3))
    (neg_ne_zero.mpr ha0) (neg_ne_zero.mpr w055743)
  have w259668 : w (v674267 D (S.δ d) (q d) (v ∘ swap 0 2) - v674267 D S.δ0 q0 (v ∘ swap 0 2)) ≤ w 2 * s ^ 2 := by
    rw [w513270, w513270]
    exact hU.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le w829656 2))
  have hB0 : w (v674267 D S.δ0 q0 (v ∘ swap 0 2)) ≤ s ^ 2 := by
    rw [w513270]
    exact (w579853 D w S.δ0 q0 w190203.bound _ _).trans (pow_le_pow_left₀ zero_le w829656 2)
  have t1 : ((swap 0 1 : Perm (Fin 4))) 1 = 0 := by decide
  have t2 : ((swap 0 1 : Perm (Fin 4))) 2 = 2 := by decide
  have w823203 : ((swap 0 1 : Perm (Fin 4))) 3 = 3 := by decide
  have w500368 : v674267 D S.δ0 q0 (u ∘ τ) = v674267 D S.δ0 q0 (v ∘ swap 0 2) := by
    rw [w513270]
    unfold v674267
    rw [c1, c2, w915672, neg_div, neg_div]
    exact w199433 D _ _ _ _
  have w044747 : v674267 D S.δ0 q0 ((u ∘ τ) ∘ swap 0 1) = v674267 D S.δ0 q0 v := by
    rw [w820797]
    unfold v674267
    simp only [Function.comp_apply, t1, t2, w823203]
    rw [← Function.comp_apply (f := u) (g := τ), ← Function.comp_apply (f := u) (g := τ),
      ← Function.comp_apply (f := u) (g := τ), c0, c2, w915672, neg_div, neg_div]
    exact w199433 D _ _ _ _
  have hK := hA.2.2.1 K F D (u ∘ τ) (w201500 D u hu τ) w S.δ0 q0 h2 S.w121116 w190203
  have w240580 : w ((u ∘ τ) 3) = n746359 w (u ∘ τ) := by rw [w915672, w812059, w466624]
  have hK' := (hK w240580).2
  rw [w500368, w044747, c0, c1, c2, w915672] at hK'
  have w671245 : size D w S.δ0 (v 0 / v 3) (v 1 / v 3) ≤ s := by
    unfold size
    rw [w612021, Valuation.map_neg]
    exact max_le w994186 (max_le w582664 w537118)
  have w420074 : size D w S.δ0 (v 2 / v 3) (v 1 / v 3) ≤ s := by
    unfold size
    rw [w612021, Valuation.map_neg]
    exact max_le w209774 (max_le sc w537118)
  have hKs : max (max (w (v 0) * size D w S.δ0 (v 0 / v 3) (v 1 / v 3))
      (w (v 2) * size D w S.δ0 (v 2 / v 3) (v 1 / v 3))) (w (v 3 * v407895 D (v 1 / v 3))) ≤ N * s := by
    refine max_le (max_le ?_ ?_) ?_
    · rw [hw0]; exact mul_le_mul' le_rfl w671245
    · rw [w503105]; exact mul_le_mul' le_rfl w420074
    · rw [map_mul, w466624]; exact mul_le_mul' le_rfl w537118
  have w594884 := hK'.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hKs 2))
  have hG : w868153 D (u ∘ τ) - w868153 D v = 2 * (v407895 D (v 1) - v407895 D (v 0)) := by
    unfold w868153
    rw [c0, c1, c2, w915672, w347966 D _ _ (w879684 2) (w879684 0),
      w347966 D _ _ (w879684 1) (w879684 3), w347966 D _ _ (w879684 0) (w879684 1),
      w347966 D _ _ (w879684 2) (w879684 3)]
    ring
  have hL : w (v407895 D (v 1) - v407895 D (v 0)) ≤ s := by
    have e : v407895 D (v 1) - v407895 D (v 0) = v407895 D (v 1 / v 3) - v407895 D (v 0 / v 3) := by
      rw [w347966 D _ _ (w879684 1) (w879684 3), w347966 D _ _ (w879684 0) (w879684 3)]
      ring
    rw [e]
    exact (Valuation.map_sub _ _ _).trans (max_le w537118 w582664)
  have final : ∀ Y : F, w Y ≤ w 2 * s ^ 2 / N → v885041 w u Y ≤ w 2 ^ 49 * w439130.w559789.w492462 D w S.δ0 u := by
    intro Y hY
    rw [w181890]
    unfold v885041
    rw [w728137, ← w961853]
    have w694113 : w ((∏ i, v i) ^ 2 * Y ^ 7 / v 0) = P ^ 2 * w Y ^ 7 / N := by
      simp only [map_mul, map_pow, Valuation.map_div, hw0, hP]
    rw [w694113]
    have w033666 : P ^ 2 * (w 2 * s ^ 2 / N) ^ 7 / N = w 2 ^ 7 * (P * s ^ 7 / N ^ 4) ^ 2 := by
      field_simp
    calc (P ^ 2 * w Y ^ 7 / N) ^ 7 ≤ (P ^ 2 * (w 2 * s ^ 2 / N) ^ 7 / N) ^ 7 :=
          pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right
            (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hY 7)) zero_le) 7
      _ = w 2 ^ 49 * (P * s ^ 7 / N ^ 4) ^ 14 := by rw [w033666, mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ w 2 ^ 49 * M ^ 14 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le w684822 14)
  refine final _ ?_
  have w759487 : v674267 D S.δ0 q0 v / v 0 - (v 0 * v674267 D (S.δ d) (q d) (v ∘ swap 0 2) / v 2 ^ 2 +
      v407895 D (v 1 / v 3) * w868153 D v / v 2) =
      (v 0 ^ 2 * v674267 D S.δ0 q0 (v ∘ swap 0 2) + v 2 ^ 2 * v674267 D S.δ0 q0 v -
        v 2 * v 0 * v407895 D (v 1 / v 3) * w868153 D (u ∘ τ)) / (v 0 * v 2 ^ 2) -
      (v674267 D (S.δ d) (q d) (v ∘ swap 0 2) - v674267 D S.δ0 q0 (v ∘ swap 0 2)) * v 0 / v 2 ^ 2 -
      2 * v 0 * v674267 D S.δ0 q0 (v ∘ swap 0 2) / v 2 ^ 2 +
      v407895 D (v 1 / v 3) * (w868153 D (u ∘ τ) - w868153 D v) / v 2 := by
    have := w879684 0
    have := w879684 2
    field_simp
    ring
  rw [w759487]
  have w456038 : w ((v 0 ^ 2 * v674267 D S.δ0 q0 (v ∘ swap 0 2) + v 2 ^ 2 * v674267 D S.δ0 q0 v -
      v 2 * v 0 * v407895 D (v 1 / v 3) * w868153 D (u ∘ τ)) / (v 0 * v 2 ^ 2)) ≤ w 2 * s ^ 2 / N := by
    rw [Valuation.map_div, map_mul, map_pow, hw0, w503105]
    calc _ ≤ w 2 * (N * s) ^ 2 / (N * N ^ 2) := div_le_div_of_nonneg_right w594884 zero_le
      _ = _ := by field_simp
  have w475049 : w ((v674267 D (S.δ d) (q d) (v ∘ swap 0 2) - v674267 D S.δ0 q0 (v ∘ swap 0 2)) * v 0 / v 2 ^ 2)
      ≤ w 2 * s ^ 2 / N := by
    rw [Valuation.map_div, map_mul, map_pow, hw0, w503105]
    calc _ ≤ w 2 * s ^ 2 * N / N ^ 2 := div_le_div_of_nonneg_right (mul_le_mul' w259668 le_rfl) zero_le
      _ = _ := by field_simp
  have w303567 : w (2 * v 0 * v674267 D S.δ0 q0 (v ∘ swap 0 2) / v 2 ^ 2) ≤ w 2 * s ^ 2 / N := by
    rw [Valuation.map_div, map_mul, map_mul, map_pow, hw0, w503105]
    calc _ ≤ w 2 * N * s ^ 2 / N ^ 2 := div_le_div_of_nonneg_right (mul_le_mul' le_rfl hB0) zero_le
      _ = _ := by field_simp
  have w824431 : w (v407895 D (v 1 / v 3) * (w868153 D (u ∘ τ) - w868153 D v) / v 2) ≤ w 2 * s ^ 2 / N := by
    rw [hG, Valuation.map_div, map_mul, map_mul, w503105]
    calc _ ≤ s * (w 2 * s) / N :=
          div_le_div_of_nonneg_right (mul_le_mul' w537118 (mul_le_mul' le_rfl hL)) zero_le
      _ = _ := by field_simp
  exact (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
    (max_le ((Valuation.map_sub _ _ _).trans (max_le w456038 w475049)) w303567)) w824431)

theorem w045252 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v407895 D (x / y) = v407895 D x - v407895 D y := by
  obtain ⟨z, rfl⟩ : ∃ z, x = z * y := ⟨x / y, by field_simp⟩
  have hz : z ≠ 0 := by rintro rfl; simp at hx
  rw [mul_div_cancel_right₀ z hy]
  unfold v407895
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem w636235 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : v407895 D (-x) = v407895 D x := by
  unfold v407895
  rw [map_neg, neg_div_neg_eq]

theorem w696236 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : v489398 D δ q g h = v489398 D δ q h g := by
  unfold v489398 w403562 symbol
  ring

theorem w090529 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : w403562 D δ h g = -w403562 D δ g h := by
  unfold w403562 symbol
  ring

theorem w528257 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ)
    (h2 : w 2 ≠ 0) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (w403562 D δ (-x) (-y)) ≤ max (w (w403562 D δ x y)) (max (w (v407895 D x)) (w (v407895 D y))) := by
  have h0 : δ 0 = 0 := by
    have h := hδ.add 0 0
    rw [add_zero, map_zero, max_self, mul_zero] at h
    have h' := (Valuation.zero_iff w).mp (le_antisymm h zero_le)
    linear_combination -h'
  have hex : ∀ g : F, g ≠ 0 → w ((δ (-g) + δ g) / (2 * g)) ≤ 1 := by
    intro g hg
    have h := hδ.add g (-g)
    rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at h
    have hw : 0 < w 2 * w g :=
      lt_of_le_of_ne zero_le (Ne.symm (mul_ne_zero h2 ((Valuation.ne_zero_iff w).mpr hg)))
    rw [map_div₀, map_mul, div_le_one₀ hw]
    calc w (δ (-g) + δ g) = w (0 - δ g - δ (-g)) := by
          rw [← Valuation.map_neg]; congr 1; ring
      _ ≤ _ := by simpa using h
  have w759487 : w403562 D δ (-x) (-y) = w403562 D δ x y - (δ (-x) + δ x) / (2 * x) * v407895 D y +
      (δ (-y) + δ y) / (2 * y) * v407895 D x := by
    unfold w403562 symbol v407895
    rw [map_neg D x, map_neg D y]
    field_simp
    ring
  rw [w759487]
  refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_sub _ _ _).trans
    (max_le (le_max_left _ _) ?_)) ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (hex x hx)).trans (le_max_of_le_right (le_max_right _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' (hex y hy)).trans (le_max_of_le_right (le_max_left _ _))

theorem w225680 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (hq : ∀ g, w (q g) ≤ w g ^ 2)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : w (v489398 D δ q g h) ≤ size D w δ g h ^ 2 := by
  have w094685 : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := fun x hx => by
    rw [map_div₀, map_pow, div_le_one₀ (lt_of_le_of_ne zero_le
      (Ne.symm (pow_ne_zero 2 ((Valuation.ne_zero_iff w).mpr hx))))]
    exact hq x
  have a1 : w (w403562 D δ g h) ≤ size D w δ g h := le_max_left _ _
  have a2 : w (v407895 D g) ≤ size D w δ g h := le_max_of_le_right (le_max_left _ _)
  have a3 : w (v407895 D h) ≤ size D w δ g h := le_max_of_le_right (le_max_right _ _)
  unfold v489398
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left₀ zero_le a1 2
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (w094685 g hg)).trans (pow_le_pow_left₀ zero_le a3 2)
  · rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (w094685 h hh)).trans (pow_le_pow_left₀ zero_le a2 2)
  · rw [map_mul, sq]; exact mul_le_mul' a2 a3

theorem w457714 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (π : Perm (Fin 4)) : n746359 w (u ∘ π) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using this

theorem w560728 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4))
    (i j : Fin 4) : pp D w (u ∘ π) i j = pp D w u (π i) (π j) := by
  unfold pp
  rw [w457714]
  rfl

theorem w971242 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (π : Perm (Fin 4)) :
    f670928 D w (u ∘ π) = f670928 D w u := by
  unfold w439130.w559789.f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w560728]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (π c.1, π c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ π) c.1 c.2)
      (Finset.mem_univ (π.symm c.1, π.symm c.2))
    simpa [w560728] using this

theorem w103046 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold pp
  rw [w045252 D (hu i) (hu j), w045252 D (hu j) (hu i),
    show u j * u i * (v407895 D (u j) - v407895 D (u i)) ^ 7 =
      -(u i * u j * (v407895 D (u i) - v407895 D (u j)) ^ 7) by ring, Valuation.map_neg]

theorem w208771 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {u : Fin 4 → F} (hu : w897359 D u) (π : Perm (Fin 4)) :
    w897359 D (u ∘ π) where
  eq := (Equiv.sum_comp π u).trans hu.eq
  ne i := hu.ne _
  off i j h := hu.off _ _ (π.injective.ne h)
  w727026 := by
    obtain ⟨i, j, h⟩ := hu.w727026
    exact ⟨π.symm i, π.symm j, by simpa using h⟩

theorem w703952 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (w573381 : ∀ i, v i ≠ 0)
    (ρ : Perm (Fin 4)) (hρ : ρ 0 = 0) (X : Γ) (h : o153732 D w (v ∘ ρ) < X) :
    (pp D w v 0 1 < X ∧ pp D w v 2 3 < X) ∨ (pp D w v 0 2 < X ∧ pp D w v 1 3 < X) ∨
      (pp D w v 0 3 < X ∧ pp D w v 1 2 < X) := by
  unfold w439130.w559789.o153732 at h
  rw [max_lt_iff, w560728, w560728, hρ] at h
  have key : ∀ x y z : Fin 4, x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ y → x ≠ z → y ≠ z →
      (x = 1 ∧ (y = 2 ∧ z = 3 ∨ y = 3 ∧ z = 2)) ∨ (x = 2 ∧ (y = 1 ∧ z = 3 ∨ y = 3 ∧ z = 1)) ∨
      (x = 3 ∧ (y = 1 ∧ z = 2 ∨ y = 2 ∧ z = 1)) := by
    intro x y z; fin_cases x <;> fin_cases y <;> fin_cases z <;> simp
  have hi : ∀ a b : Fin 4, a ≠ b → ρ a ≠ ρ b := fun a b hab => ρ.injective.ne hab
  have n0 : ∀ a : Fin 4, a ≠ 0 → ρ a ≠ 0 := fun a ha => by rw [← hρ]; exact hi a 0 ha
  have s := w103046 D w v w573381
  rcases key (ρ 1) (ρ 2) (ρ 3) (n0 1 (by simp)) (n0 2 (by simp)) (n0 3 (by simp))
    (hi 1 2 (by simp)) (hi 1 3 (by simp)) (hi 2 3 (by simp)) with
    ⟨e1, ⟨e2, w694113⟩ | ⟨e2, w694113⟩⟩ | ⟨e1, ⟨e2, w694113⟩ | ⟨e2, w694113⟩⟩ | ⟨e1, ⟨e2, w694113⟩ | ⟨e2, w694113⟩⟩ <;>
    rw [e1, e2, w694113] at h
  · exact Or.inl h
  · exact Or.inl ⟨h.1, by rw [s]; exact h.2⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inl ⟨h.1, by rw [s]; exact h.2⟩)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inr ⟨h.1, by rw [s]; exact h.2⟩)

theorem w042117 (hS : v652425) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (b : Fin 4 → F) (hb : w897359 D b)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hδ : v090508 2 w δ) (hq : w702175 w δ q)
    (hz : o153732 D w b < f670928 D w b) (h0 : w (b 0) = n746359 w b) (w254759 : w (b 0 + b 1) = n746359 w b)
    (h23 : max (w (b 2)) (w (b 3)) = n746359 w b) :
    f670928 D w b ^ 14 ≤ w492462 D w δ b ∧ w648164 D w δ b ^ 14 ≤ w492462 D w δ b := by
  have w713276 : n746359 w b ≠ 0 := by rw [← h0]; exact (Valuation.ne_zero_iff w).mpr (hb.ne 0)
  have h1 : w (b 1) ≤ n746359 w b := Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1)
  have w890153 : v081207 w b = 1 := by
    unfold v081207; rw [h0, max_eq_left h1, h23, min_self, div_self w713276]
  have w752278 : ¬ w623087 D w b := fun h => absurd h.2.1 (by rw [w254759]; exact not_lt.mpr h1)
  have hjs : w439130.w559789.w541482 D w δ b = w648164 D w δ b := by
    unfold w439130.w559789.w541482; rw [if_neg w752278, if_pos h0]
  rw [(hS K F D b hb w δ q h2 hδ hq).2.2 hz]
  unfold w439130.w559789.w450672
  rw [hjs, w890153, w254759, div_self w713276]
  simp only [one_pow, one_mul, div_one]
  constructor
  · refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
    rw [← pow_mul]
  · exact le_max_of_le_right (le_max_right _ _)

theorem w322879 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (w961853 : v 0 ≠ 0) (T : Γ) (hT : w (v 0) = T) (i j : Fin 4) (e c : F) (R : Γ)
    (w728137 : (∏ k, v k) ^ 2 = (v i * v j) ^ 2 * v 0 ^ 4 * c) (hc : w c ≤ 1)
    (hR : (w (v i * v j * e ^ 7) / T ^ 2) ^ 14 ≤ R) :
    (w (∏ k, v k) ^ 2 * (w e ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  rw [← hT] at hR ⊢
  have h1 : w (∏ k, v k) ^ 2 * (w e ^ 2 / w (v 0)) ^ 7 / w (v 0) =
      (w (v i * v j * e ^ 7) / w (v 0) ^ 2) ^ 2 * w c := by
    have : (∏ k, v k) ^ 2 * (e ^ 2 / v 0) ^ 7 / v 0 = (v i * v j * e ^ 7 / v 0 ^ 2) ^ 2 * c := by
      rw [w728137]; field_simp; try ring
    simpa only [map_mul, map_pow, map_div₀] using congrArg w this
  rw [h1]
  refine le_trans ?_ hR
  rw [show (14 : ℕ) = 2 * 7 from rfl, pow_mul]
  exact pow_le_pow_left₀ zero_le (mul_le_of_le_one_right' hc) 7

theorem w024000 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (w961853 : v 0 ≠ 0) (T : Γ) (hT : w (v 0) = T) (e : F) (R : Γ)
    (hR : (w ((∏ k, v k) * e ^ 7) / T ^ 4) ^ 14 ≤ R) :
    (w (∏ k, v k) ^ 2 * (w e ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  rw [← hT] at hR ⊢
  have h1 : w (∏ k, v k) ^ 2 * (w e ^ 2 / w (v 0)) ^ 7 / w (v 0) =
      (w ((∏ k, v k) * e ^ 7) / w (v 0) ^ 4) ^ 2 := by
    have : (∏ k, v k) ^ 2 * (e ^ 2 / v 0) ^ 7 / v 0 = ((∏ k, v k) * e ^ 7 / v 0 ^ 4) ^ 2 := by
      field_simp; try ring
    simpa only [map_mul, map_pow, map_div₀] using congrArg w this
  rw [h1, ← pow_mul]
  exact hR

theorem w960138 (W T R a b : Γ) (hab : a ≤ b)
    (hb : (W ^ 2 * (b ^ 2 / T) ^ 7 / T) ^ 7 ≤ R) : (W ^ 2 * (a ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  refine le_trans ?_ hb
  refine pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right (mul_le_mul_right
    (pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right (pow_le_pow_left₀ zero_le hab 2)
    zero_le) 7) _) zero_le) 7

theorem w771998 (W T R a b : Γ) (ha : (W ^ 2 * (a ^ 2 / T) ^ 7 / T) ^ 7 ≤ R)
    (hb : (W ^ 2 * (b ^ 2 / T) ^ 7 / T) ^ 7 ≤ R) :
    (W ^ 2 * (max a b ^ 2 / T) ^ 7 / T) ^ 7 ≤ R := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left h]; exact ha

theorem w812597 (hA : w851393) (hS : v652425) (hN : w558669) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (w190203 : w702175 S.w579066 S.δ0 q0) (hq : ∀ d, w702175 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : (∀ i, ¬ w623087 D (S.w d) (w694462 i (u ∘ σ)))) (h0 : (S.w d) ((u ∘ σ) 0) < n746359 (S.w d) (u ∘ σ)) (h2 : (S.w d) ((u ∘ σ) 2) = n746359 (S.w d) (u ∘ σ)) (h3 : (S.w d) ((u ∘ σ) 3) = n746359 (S.w d) (u ∘ σ))
    (w860464 : (∀ i, ¬ w623087 D S.w579066 (w694462 i (u ∘ σ)))) (w918091 : S.w579066 ((u ∘ σ) 0) = n746359 S.w579066 (u ∘ σ)) (h2' : S.w579066 ((u ∘ σ) 2) = n746359 S.w579066 (u ∘ σ)) (w977972 : S.w579066 ((u ∘ σ) 3) = n746359 S.w579066 (u ∘ σ))
    (hz : w381277 D S.w579066 u) :
    v885041 S.w579066 u ((v674267 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) -
      ((u ∘ σ) 0 * v674267 D (S.δ d) (q d) ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      v407895 D ((u ∘ σ) 1 / (u ∘ σ) 3) * w868153 D (u ∘ σ) / (u ∘ σ) 2)) ≤ S.w579066 2 ^ 49 * w492462 D S.w579066 S.δ0 u := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have w503105 : S.w579066 2 < 1 := by simpa using S.small
  have w376289 : S.w579066 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have w573381 : w897359 D (u ∘ σ) := w208771 D hu σ
  have w240064 := hS K F D u hu S.w579066 S.δ0 q0 w503105 S.w121116 w190203
  have w592610 : w492462 D S.w579066 S.δ0 (u ∘ σ) = w492462 D S.w579066 S.δ0 u := w240064.2.1 σ
  have w822471 : f670928 D S.w579066 (u ∘ σ) = f670928 D S.w579066 u := w971242 D S.w579066 u σ
  have w247376 : ∀ E, v885041 S.w579066 u E =
      (S.w579066 (∏ i, (u ∘ σ) i) ^ 2 * S.w579066 E ^ 7 / S.w579066 ((u ∘ σ) 0)) ^ 7 := by
    intro E
    have hp : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
    have h0 : (u ∘ σ) 0 = u 0 := by simp [hσ]
    unfold v885041
    rw [hp, h0, map_div₀, map_mul, map_pow, map_pow]
  have w699649 : ∃ ρ : Perm (Fin 4), ρ 0 = 0 ∧ o153732 D S.w579066 ((u ∘ σ) ∘ ρ) < f670928 D S.w579066 (u ∘ σ) := by
    obtain ⟨i, hi⟩ := hz
    refine ⟨σ.symm * Equiv.swap 1 i.succ, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simp)
        (Fin.succ_ne_zero i).symm, Equiv.symm_apply_eq, hσ]
    · have e : (u ∘ σ) ∘ ⇑(σ.symm * Equiv.swap 1 i.succ) = w694462 i u := by
        funext j; simp [w694462]
      rw [e, w822471]; exact hi
  rw [w247376, ← w592610]
  clear w247376 w592610 w822471 hz
  set v := u ∘ σ with w624778
  clear_value v
  have w879684 := w573381.ne
  have w970961 := hS K F D v w573381 S.w579066 S.δ0 q0 w503105 S.w121116 w190203
  have w347260 : Equiv.swap (0 : Fin 4) 2 1 = 1 := by
    simp only [Equiv.swap_apply_def]; try simp
  have w524142 : Equiv.swap (0 : Fin 4) 2 2 = 0 := by
    simp only [Equiv.swap_apply_def]; try simp
  have w246574 : Equiv.swap (0 : Fin 4) 2 3 = 3 := by
    simp only [Equiv.swap_apply_def]; try simp
  have w120777 : Equiv.swap (0 : Fin 4) 2 0 = 2 := by
    simp only [Equiv.swap_apply_def]; try simp
  simp only [v674267, w868153, Function.comp_apply, w347260, w524142, w246574]
  set T := n746359 S.w579066 v with hT
  have w172530 : T ≠ 0 := by rw [← w918091]; exact (Valuation.ne_zero_iff _).mpr (w879684 0)
  have w735590 : 0 < T := lt_of_le_of_ne zero_le (Ne.symm w172530)
  have hv1 : S.w579066 (v 1) ≤ T := Finset.le_sup (f := fun i => S.w579066 (v i)) (Finset.mem_univ 1)
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by have := w573381.eq; rwa [Fin.sum_univ_four] at this
  set π : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 0 2 with hπ
  have p0 : π 0 = 2 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have p1 : π 1 = 0 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have p2 : π 2 = 1 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have w042049 : π 3 = 3 := by rw [hπ]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; try simp
  have ha : w897359 D (v ∘ π) := w208771 D w573381 π
  have w773225 : S.w579066 ((v ∘ π) 3) = n746359 S.w579066 (v ∘ π) := by
    rw [w457714, Function.comp_apply, w042049]; exact w977972
  have w701617 : Equiv.swap (0 : Fin 4) 1 0 = 1 := by
    simp only [Equiv.swap_apply_def]; try simp
  have w817427 : Equiv.swap (0 : Fin 4) 1 1 = 0 := by
    simp only [Equiv.swap_apply_def]; try simp
  have w644514 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by
    simp only [Equiv.swap_apply_def]; try simp
  have w991981 : Equiv.swap (0 : Fin 4) 1 3 = 3 := by
    simp only [Equiv.swap_apply_def]; try simp
  obtain ⟨hK0, hK1⟩ := hA.2.2.1 K F D (v ∘ π) ha S.w579066 S.δ0 q0 w503105 S.w121116 w190203 w773225
  simp only [v674267, w868153, Function.comp_apply, p0, p1, p2, w042049, w701617, w817427, w644514, w991981] at hK0 hK1
  rw [w696236 D S.δ0 q0 (-v 0 / v 3),
    w696236 D S.δ0 q0 (-v 2 / v 3)] at hK1
  have w861260 : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (w879684 1)) (w879684 3)
  have w530526 : -v 0 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (w879684 0)) (w879684 3)
  have hU := hA.2.2.2 K F D u hu S q0 q hB w190203 hq d (-v 1 / v 3) (-v 0 / v 3) w861260 w530526
  have hBs := w225680 D S.w579066 S.δ0 q0 w190203.bound w861260 w530526
  have w759487 : v489398 D S.δ0 q0 (-v 1 / v 3) (-v 2 / v 3) / v 0 -
      (v 0 * v489398 D (S.δ d) (q d) (-v 1 / v 3) (-v 0 / v 3) / v 2 ^ 2 +
        v407895 D (v 1 / v 3) * (v407895 D (v 0 / v 1) + v407895 D (v 2 / v 3)) / v 2) =
      (v 0 ^ 2 * v489398 D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) +
          v 2 ^ 2 * v489398 D S.δ0 q0 (-v 1 / v 3) (-v 2 / v 3) -
          v 2 * v 0 * v407895 D (v 1 / v 3) * (v407895 D (v 2 / v 0) + v407895 D (v 1 / v 3))) /
        (v 0 * v 2 ^ 2) -
      v 0 * (v489398 D (S.δ d) (q d) (-v 1 / v 3) (-v 0 / v 3) -
        v489398 D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3)) / v 2 ^ 2 -
      2 * (v 0 * v489398 D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) / v 2 ^ 2) +
      2 * (v407895 D (v 1 / v 3) * v407895 D (v 1 / v 0) / v 2) := by
    have w961853 := w879684 0
    have w796739 := w879684 1
    have w291978 := w879684 2
    have w677075 := w879684 3
    rw [w045252 D (w879684 1) (w879684 3), w045252 D (w879684 0) (w879684 1),
      w045252 D (w879684 2) (w879684 3), w045252 D (w879684 2) (w879684 0),
      w045252 D (w879684 1) (w879684 0)]
    field_simp
    ring
  rw [w759487, w918091]
  set s1 := size D S.w579066 S.δ0 (v 0 / v 3) (v 1 / v 3) with hs1
  set s2 := size D S.w579066 S.δ0 (v 2 / v 3) (v 1 / v 3) with w344415
  set w824680 := size D S.w579066 S.δ0 (-v 1 / v 3) (-v 0 / v 3) with w625366
  set Y := max (max s1 s2) (max w824680 (S.w579066 (v407895 D (v 1 / v 0)))) with hY
  have w528757 : S.w579066 (v407895 D (v 1 / v 3)) ≤ s1 := le_max_of_le_right (le_max_right _ _)
  have w650208 : S.w579066 (v407895 D (v 1 / v 3)) ≤ Y := w528757.trans (le_max_of_le_left (le_max_left _ _))
  have w291059 : w824680 ≤ Y := le_max_of_le_right (le_max_left _ _)
  have w988118 : S.w579066 (v407895 D (v 1 / v 0)) ≤ Y := le_max_of_le_right (le_max_right _ _)
  have hG : S.w579066 ((v 0 ^ 2 * v489398 D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) +
          v 2 ^ 2 * v489398 D S.δ0 q0 (-v 1 / v 3) (-v 2 / v 3) -
          v 2 * v 0 * v407895 D (v 1 / v 3) * (v407895 D (v 2 / v 0) + v407895 D (v 1 / v 3))) /
        (v 0 * v 2 ^ 2) -
      v 0 * (v489398 D (S.δ d) (q d) (-v 1 / v 3) (-v 0 / v 3) -
        v489398 D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3)) / v 2 ^ 2 -
      2 * (v 0 * v489398 D S.δ0 q0 (-v 1 / v 3) (-v 0 / v 3) / v 2 ^ 2) +
      2 * (v407895 D (v 1 / v 3) * v407895 D (v 1 / v 0) / v 2)) ≤ S.w579066 2 * (Y ^ 2 / T) := by
    refine Valuation.map_add_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_) ?_
    · have hM : max (max (S.w579066 (v 0) * s1) (S.w579066 (v 2) * s2))
          (S.w579066 (v 3 * v407895 D (v 1 / v 3))) ≤ T * Y := by
        rw [map_mul, w918091, h2', w977972]
        refine max_le (max_le ?_ ?_) ?_
        · exact mul_le_mul_right (le_max_of_le_left (le_max_left _ _)) T
        · exact mul_le_mul_right (le_max_of_le_left (le_max_right _ _)) T
        · exact mul_le_mul_right w650208 T
      rw [map_div₀, map_mul, map_pow, w918091, h2']
      calc _ ≤ S.w579066 2 * (T * Y) ^ 2 / (T * T ^ 2) :=
            div_le_div_of_nonneg_right (hK1.trans (mul_le_mul_right
              (pow_le_pow_left₀ zero_le hM 2) _)) zero_le
        _ = S.w579066 2 * (Y ^ 2 / T) := by field_simp; try ring
    · rw [map_div₀, map_mul, map_pow, w918091, h2']
      calc _ ≤ T * (S.w579066 2 * Y ^ 2) / T ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_right (hU.trans (mul_le_mul_right
              (pow_le_pow_left₀ zero_le w291059 2) _)) T) zero_le
        _ = S.w579066 2 * (Y ^ 2 / T) := by field_simp; try ring
    · rw [map_mul, map_div₀, map_mul, map_pow, w918091, h2']
      calc _ ≤ S.w579066 2 * (T * Y ^ 2 / T ^ 2) :=
            mul_le_mul_right (div_le_div_of_nonneg_right (mul_le_mul_right
              (hBs.trans (pow_le_pow_left₀ zero_le w291059 2)) T) zero_le) _
        _ = S.w579066 2 * (Y ^ 2 / T) := by field_simp; try ring
    · rw [map_mul, map_div₀, map_mul, h2']
      calc _ ≤ S.w579066 2 * (Y * Y / T) :=
            mul_le_mul_right (div_le_div_of_nonneg_right (mul_le_mul' w650208 w988118) zero_le) _
        _ = S.w579066 2 * (Y ^ 2 / T) := by rw [sq]
  refine le_trans (pow_le_pow_left₀ zero_le (div_le_div_of_nonneg_right
    (mul_le_mul_right (pow_le_pow_left₀ zero_le hG 7) _) zero_le) 7) ?_
  have w861758 : (S.w579066 (∏ i, v i) ^ 2 * (S.w579066 2 * (Y ^ 2 / T)) ^ 7 / T) ^ 7 =
      S.w579066 2 ^ 49 * (S.w579066 (∏ i, v i) ^ 2 * (Y ^ 2 / T) ^ 7 / T) ^ 7 := by field_simp; try ring
  rw [w861758]
  refine mul_le_mul_right ?_ _
  set w585370 := w403562 D S.δ0 (v 0 / v 3) (v 1 / v 3) with hJ1
  set w153466 := w403562 D S.δ0 (v 2 / v 3) (v 1 / v 3) with hJ2
  have hpp := w103046 D S.w579066 v w879684
  obtain ⟨ρ, hρ, w970267⟩ := w699649
  have w218117 := w703952 D S.w579066 v w879684 ρ hρ _ w970267
  have w814021 : ∀ π' : Perm (Fin 4), w492462 D S.w579066 S.δ0 (v ∘ π') = w492462 D S.w579066 S.δ0 v := w970961.2.1
  have w236824 : ∀ x : F, (-x) ^ 7 = -x ^ 7 := fun x => Odd.neg_pow ⟨3, by norm_num⟩ x
  have w181890 : f670928 D S.w579066 v ^ 14 ≤ w492462 D S.w579066 S.δ0 v ∧
      ((S.w579066 ((∏ i, v i) * w585370 ^ 7) / T ^ 4) ^ 14 ≤ w492462 D S.w579066 S.δ0 v ∨
        (S.w579066 ((∏ i, v i) * w153466 ^ 7) / T ^ 4) ^ 14 ≤ w492462 D S.w579066 S.δ0 v) := by
    rcases w218117 with w512847 | w512847 | w512847
    ·
      have hs : S.w579066 (v 0 + v 1) = T := by
        refine le_antisymm ((Valuation.map_add _ _ _).trans (max_le (le_of_eq w918091) hv1)) ?_
        by_contra hlt
        rw [not_le] at hlt
        have w922282 : S.w579066 (v 1) = T := by
          by_contra w713276
          have w242314 : S.w579066 (v 1) < S.w579066 (v 0) := by rw [w918091]; exact lt_of_le_of_ne hv1 w713276
          rw [Valuation.map_add_eq_of_lt_left S.w579066 w242314, w918091] at hlt
          exact lt_irrefl _ hlt
        apply w860464 0
        have w368920 : w694462 0 v = v := by funext j; simp [w694462]
        rw [w368920]
        refine ⟨?_, by rw [w922282]; exact hlt, by rw [w977972]; exact hlt⟩
        unfold w439130.w559789.o153732; exact max_lt w512847.1 w512847.2
      obtain ⟨hep, hjk⟩ := w042117 hS D v w573381 S.w579066 S.δ0 q0 w503105 S.w121116 w190203
        (by unfold w439130.w559789.o153732; exact max_lt w512847.1 w512847.2) w918091 hs
        (by rw [h2', w977972, max_self])
      refine ⟨hep, Or.inr ?_⟩
      have e : w648164 D S.w579066 S.δ0 v = S.w579066 ((∏ i, v i) * w153466 ^ 7) / T ^ 4 := by
        unfold w648164
        rw [w090529, w236824, mul_neg, Valuation.map_neg]
      rw [← e]; exact hjk
    ·
      have s0 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s1' : Equiv.swap (1 : Fin 4) 2 1 = 2 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s2' : Equiv.swap (1 : Fin 4) 2 2 = 1 := by
        simp only [Equiv.swap_apply_def]; try simp
      have w624511 : Equiv.swap (1 : Fin 4) 2 3 = 3 := by
        simp only [Equiv.swap_apply_def]; try simp
      have hs : S.w579066 (v 0 + v 2) = T := by
        refine le_antisymm ((Valuation.map_add _ _ _).trans (max_le (le_of_eq w918091)
          (le_of_eq h2'))) ?_
        by_contra hlt
        rw [not_le] at hlt
        apply w860464 1
        have w368920 : w694462 1 v = v ∘ ⇑(Equiv.swap (1 : Fin 4) 2) := rfl
        rw [w368920]
        refine ⟨?_, ?_, ?_⟩
        · unfold w439130.w559789.o153732
          rw [w560728, w560728, w971242, s0, s1', s2', w624511]
          exact max_lt w512847.1 w512847.2
        · simp only [Function.comp_apply, s0, s1']; rw [h2']; exact hlt
        · simp only [Function.comp_apply, s0, s1', w624511]; rw [w977972]; exact hlt
      obtain ⟨hep, hjk⟩ := w042117 hS D (v ∘ π) ha S.w579066 S.δ0 q0 w503105 S.w121116 w190203
        (by
          unfold w439130.w559789.o153732
          rw [w560728, w560728, w971242, p0, p1, p2, w042049,
            hpp 2 0]
          exact max_lt w512847.1 w512847.2)
        (by rw [w457714, Function.comp_apply, p0]; exact h2')
        (by simp only [Function.comp_apply, p0, p1]; rw [w457714, add_comm]; exact hs)
        (by simp only [Function.comp_apply, p2, w042049]; rw [w457714, w977972]
            exact max_eq_right hv1)
      rw [w971242, w814021] at hep
      rw [w814021] at hjk
      refine ⟨hep, Or.inl ?_⟩
      have e : w648164 D S.w579066 S.δ0 (v ∘ π) = S.w579066 ((∏ i, v i) * w585370 ^ 7) / T ^ 4 := by
        unfold w648164
        simp only [Function.comp_apply, p1, p2, w042049]
        rw [w457714, Equiv.prod_comp π v]
      rw [← e]; exact hjk
    ·
      have s0 : Equiv.swap (1 : Fin 4) 3 0 = 0 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s1' : Equiv.swap (1 : Fin 4) 3 1 = 3 := by
        simp only [Equiv.swap_apply_def]; try simp
      have s2' : Equiv.swap (1 : Fin 4) 3 2 = 2 := by
        simp only [Equiv.swap_apply_def]; try simp
      have w624511 : Equiv.swap (1 : Fin 4) 3 3 = 1 := by
        simp only [Equiv.swap_apply_def]; try simp
      have w824796 : v 1 + v 2 = -(v 0 + v 3) := by linear_combination hsum
      have hs : S.w579066 (v 0 + v 3) = T := by
        refine le_antisymm ((Valuation.map_add _ _ _).trans (max_le (le_of_eq w918091)
          (le_of_eq w977972))) ?_
        by_contra hlt
        rw [not_le] at hlt
        have w922282 : S.w579066 (v 1) = T := by
          by_contra w713276
          have w242314 : S.w579066 (v 1) < S.w579066 (v 2) := by rw [h2']; exact lt_of_le_of_ne hv1 w713276
          have := Valuation.map_add_eq_of_lt_right S.w579066 w242314
          rw [w824796, Valuation.map_neg, h2'] at this
          rw [this] at hlt
          exact lt_irrefl _ hlt
        apply w860464 2
        have w368920 : w694462 2 v = v ∘ ⇑(Equiv.swap (1 : Fin 4) 3) := rfl
        rw [w368920]
        refine ⟨?_, ?_, ?_⟩
        · unfold w439130.w559789.o153732
          rw [w560728, w560728, w971242, s0, s1', s2', w624511,
            hpp 2 1]
          exact max_lt w512847.1 w512847.2
        · simp only [Function.comp_apply, s0, s1']; rw [w977972]; exact hlt
        · simp only [Function.comp_apply, s0, s1', w624511]; rw [w922282]; exact hlt
      have hs' : S.w579066 (v 2 + v 1) = T := by
        rw [add_comm, w824796, Valuation.map_neg, hs]
      obtain ⟨hep, hjk⟩ := w042117 hS D (v ∘ Equiv.swap 0 2)
        (w208771 D w573381 _) S.w579066 S.δ0 q0 w503105 S.w121116 w190203
        (by
          unfold w439130.w559789.o153732
          rw [w560728, w560728, w971242, w120777, w347260, w524142, w246574,
            hpp 2 1]
          exact max_lt w512847.2 w512847.1)
        (by rw [w457714, Function.comp_apply, w120777]; exact h2')
        (by simp only [Function.comp_apply, w120777, w347260]; rw [w457714]; exact hs')
        (by simp only [Function.comp_apply, w524142, w246574]; rw [w457714, w918091, w977972, max_self])
      rw [w971242, w814021] at hep
      rw [w814021] at hjk
      refine ⟨hep, Or.inl ?_⟩
      have e : w648164 D S.w579066 S.δ0 (v ∘ Equiv.swap 0 2) = S.w579066 ((∏ i, v i) * w585370 ^ 7) / T ^ 4 := by
        unfold w648164
        simp only [Function.comp_apply, w347260, w524142, w246574]
        rw [w457714, Equiv.prod_comp, w090529, w236824, mul_neg,
          Valuation.map_neg]
      rw [← e]; exact hjk
  obtain ⟨hep, hjk⟩ := w181890
  have w961853 := w879684 0
  have w698111 : ∀ (i j : Fin 4) (c : F), (∏ k, v k) ^ 2 = (v i * v j) ^ 2 * v 0 ^ 4 * c →
      S.w579066 c ≤ 1 → (S.w579066 (∏ i, v i) ^ 2 * (S.w579066 (v407895 D (v i / v j)) ^ 2 / T) ^ 7 / T) ^ 7 ≤
        w492462 D S.w579066 S.δ0 v := fun i j c hp hc =>
    w322879 S.w579066 v w961853 T w918091 i j _ c _ hp hc (le_trans (pow_le_pow_left₀ zero_le
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.w579066 v c.1 c.2)
        (Finset.mem_univ (i, j))) 14) hep)
  have hsq : ∀ x : F, S.w579066 x ≤ 1 → S.w579066 (x ^ 2) ≤ 1 := fun x hx => by
    rw [map_pow]; exact pow_le_one₀ zero_le hx
  have w909425 := w698111 1 3 ((v 2 / v 0) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by rw [map_div₀, h2', w918091, div_self w172530]))
  have w614346 := w698111 0 3 ((v 1 * v 2 / v 0 ^ 2) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by
      rw [map_div₀, map_mul, map_pow, h2', w918091, div_le_one₀ (lt_of_le_of_ne zero_le
        (Ne.symm (pow_ne_zero 2 w172530)))]
      exact (mul_le_mul_left hv1 T).trans (le_of_eq (sq T).symm)))
  have w438494 := w698111 2 3 ((v 1 / v 0) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by rw [map_div₀, w918091, div_le_one₀ w735590]; exact hv1))
  have w762454 := w698111 1 0 ((v 2 * v 3 / v 0 ^ 2) ^ 2) (by rw [Fin.prod_univ_four]; field_simp; try ring)
    (hsq _ (by rw [map_div₀, map_mul, map_pow, h2', w977972, w918091, ← sq,
      div_self (pow_ne_zero 2 w172530)]))
  have w656176 := w960138 (S.w579066 (∏ i, v i)) T (w492462 D S.w579066 S.δ0 v)
  have w507285 := w771998 (S.w579066 (∏ i, v i)) T (w492462 D S.w579066 S.δ0 v)
  have w721790 : S.w579066 (v 0 * w585370 + v 2 * w153466) ≤ S.w579066 (v 3 * v407895 D (v 1 / v 3)) := hK0
  have w623271 : S.w579066 w585370 ≤ max (S.w579066 w153466) (S.w579066 (v407895 D (v 1 / v 3))) := by
    have h : S.w579066 (v 0 * w585370) ≤ max (S.w579066 (v 3 * v407895 D (v 1 / v 3))) (S.w579066 (v 2 * w153466)) := by
      rw [show v 0 * w585370 = (v 0 * w585370 + v 2 * w153466) - v 2 * w153466 by ring]
      exact (Valuation.map_sub _ _ _).trans (max_le_max w721790 le_rfl)
    rw [map_mul, map_mul, map_mul, w918091, h2', w977972] at h
    have h' := h.trans (max_le (mul_le_mul_right (le_max_right _ _) T)
      (mul_le_mul_right (le_max_left _ _) T))
    exact (mul_le_mul_iff_right₀ w735590).mp h'
  have w225075 : S.w579066 w153466 ≤ max (S.w579066 w585370) (S.w579066 (v407895 D (v 1 / v 3))) := by
    have h : S.w579066 (v 2 * w153466) ≤ max (S.w579066 (v 3 * v407895 D (v 1 / v 3))) (S.w579066 (v 0 * w585370)) := by
      rw [show v 2 * w153466 = (v 0 * w585370 + v 2 * w153466) - v 0 * w585370 by ring]
      exact (Valuation.map_sub _ _ _).trans (max_le_max w721790 le_rfl)
    rw [map_mul, map_mul, map_mul, w918091, h2', w977972] at h
    have h' := h.trans (max_le (mul_le_mul_right (le_max_right _ _) T)
      (mul_le_mul_right (le_max_left _ _) T))
    exact (mul_le_mul_iff_right₀ w735590).mp h'
  have w494796 : (S.w579066 (∏ i, v i) ^ 2 * (S.w579066 w585370 ^ 2 / T) ^ 7 / T) ^ 7 ≤ w492462 D S.w579066 S.δ0 v ∧
      (S.w579066 (∏ i, v i) ^ 2 * (S.w579066 w153466 ^ 2 / T) ^ 7 / T) ^ 7 ≤ w492462 D S.w579066 S.δ0 v := by
    rcases hjk with h | h
    · have g1 := w024000 S.w579066 v w961853 T w918091 w585370 _ h
      exact ⟨g1, w656176 _ _ w225075 (w507285 _ _ g1 w909425)⟩
    · have g2 := w024000 S.w579066 v w961853 T w918091 w153466 _ h
      exact ⟨w656176 _ _ w623271 (w507285 _ _ g2 w909425), g2⟩
  have w971333 : (S.w579066 (∏ i, v i) ^ 2 * (s1 ^ 2 / T) ^ 7 / T) ^ 7 ≤ w492462 D S.w579066 S.δ0 v :=
    w507285 _ _ w494796.1 (w507285 _ _ w614346 w909425)
  have w693851 : (S.w579066 (∏ i, v i) ^ 2 * (s2 ^ 2 / T) ^ 7 / T) ^ 7 ≤ w492462 D S.w579066 S.δ0 v :=
    w507285 _ _ w494796.2 (w507285 _ _ w438494 w909425)
  have w782040 : (S.w579066 (∏ i, v i) ^ 2 * (w824680 ^ 2 / T) ^ 7 / T) ^ 7 ≤ w492462 D S.w579066 S.δ0 v := by
    have w694113 : w824680 = max (S.w579066 (w403562 D S.δ0 (-(v 1 / v 3)) (-(v 0 / v 3))))
        (max (S.w579066 (v407895 D (v 1 / v 3))) (S.w579066 (v407895 D (v 0 / v 3)))) := by
      rw [w625366]; unfold size
      rw [neg_div, neg_div, w636235, w636235]
    have hj := w528257 D S.w579066 S.δ0 S.w121116 w376289 (div_ne_zero (w879684 1) (w879684 3))
      (div_ne_zero (w879684 0) (w879684 3))
    rw [w090529 D S.δ0 (v 0 / v 3) (v 1 / v 3), Valuation.map_neg] at hj
    rw [w694113]
    exact w507285 _ _ (w656176 _ _ hj (w507285 _ _ w494796.1 (w507285 _ _ w909425 w614346))) (w507285 _ _ w909425 w614346)
  exact w507285 _ _ (w507285 _ _ w971333 w693851) (w507285 _ _ w782040 w762454)

theorem w479907 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (σ : Perm (Fin 4)) (hu : w897359 D u) : w897359 D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j h := hu.off (σ i) (σ j) fun e => h (σ.injective e)
  w727026 := by
    obtain ⟨i, j, h⟩ := hu.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w068320 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0)
    (h2 : (2 : F) ≠ 0) : w (w403562 D δ (-g) h) ≤ max (w (w403562 D δ g h)) (w (v407895 D h)) := by
  have h0 : δ 0 = 0 := by simpa using hδ.add 0 0
  have he : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have e : δ (-g) + δ g = -(δ (g + -g) - δ g - δ (-g)) := by rw [add_neg_cancel, h0]; ring
    rw [e, Valuation.map_neg]
    have := hδ.add g (-g)
    simpa only [Valuation.map_neg, max_self, Nat.cast_ofNat] using this
  have key : w403562 D δ (-g) h = w403562 D δ g h + (-(δ (-g) + δ g) / (2 * g)) * v407895 D h := by
    simp only [w403562, symbol, v407895, map_neg]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le_max le_rfl ?_)
  rw [map_mul, map_div₀, Valuation.map_neg, map_mul]
  apply mul_le_of_le_one_left'
  have w713276 : w 2 * w g ≠ 0 :=
    mul_ne_zero ((Valuation.ne_zero_iff _).mpr h2) ((Valuation.ne_zero_iff _).mpr hg)
  rw [div_le_one₀ (zero_lt_iff.mpr w713276)]
  exact he

theorem w333482 {a b c : Γ} (hc : c ≠ 0) (h : a ≤ b) : a / c ≤ b / c :=
  (div_le_div_iff₀ (zero_lt_iff.mpr hc) (zero_lt_iff.mpr hc)).mpr (by gcongr)

theorem w645021 (P x t t' : Γ) (hx : x ≠ 0) (h : t ≤ t') :
    (P ^ 2 * t ^ 14 / x ^ 8) ^ 7 ≤ (P ^ 2 * t' ^ 14 / x ^ 8) ^ 7 :=
  pow_le_pow_left' (w333482 (pow_ne_zero 8 hx) (by gcongr)) 7

theorem w412601 (P a x N : Γ) (hx : x ≠ 0) (w254376 : x ≤ N) :
    P ^ 2 * (a * x) ^ 14 / x ^ 8 ≤ (P * a ^ 7 * N ^ 3) ^ 2 := by
  have e : P ^ 2 * (a * x) ^ 14 / x ^ 8 = (P * a ^ 7 * x ^ 3) ^ 2 := by field_simp
  rw [e]; gcongr

theorem w075168 (x y s o N : Γ) (hx : x ≠ 0) (hy : y ≠ 0) (hsx : s ≤ x) (hsy : s ≤ y)
    (hN : (N = x ∧ y ≤ x) ∨ (N = y ∧ x ≤ y)) :
    (x * x * y * y) ^ 2 * (s / y * o) ^ 14 / x ^ 8 ≤
      (s / N) ^ 7 * (x * y * o ^ 7 / N ^ 2) ^ 2 / (min x y / N) ^ 5 := by
  rcases hN with ⟨rfl, hyx⟩ | ⟨rfl, hxy⟩
  · rw [min_eq_right hyx]
    have e : (N * N * y * y) ^ 2 * (s / y * o) ^ 14 / N ^ 8 =
        (s / N) ^ 7 * (N * y * o ^ 7 / N ^ 2) ^ 2 / (y / N) ^ 5 * (s / y) ^ 7 := by
      field_simp
    rw [e]
    apply mul_le_of_le_one_right'
    apply pow_le_one'
    exact (div_le_one₀ (zero_lt_iff.mpr hy)).mpr hsy
  · rw [min_eq_left hxy]
    have e : (x * x * N * N) ^ 2 * (s / N * o) ^ 14 / x ^ 8 =
        (s / N) ^ 7 * (x * N * o ^ 7 / N ^ 2) ^ 2 / (x / N) ^ 5 * ((s / x) * (s / N) ^ 6) := by
      field_simp
    rw [e]
    apply mul_le_of_le_one_right'
    apply mul_le_one'
    · exact (div_le_one₀ (zero_lt_iff.mpr hx)).mpr hsx
    · apply pow_le_one'
      exact (div_le_one₀ (zero_lt_iff.mpr hy)).mpr hsy

theorem w245627 (x y t : Γ) (hx : x ≠ 0) :
    (x * x * y * y) ^ 2 * t ^ 14 / x ^ 8 = (y * y * t ^ 7 / x ^ 2) ^ 2 := by
  field_simp

theorem w933856 (x y t : Γ) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≤ y) :
    (x * x * y * y) ^ 2 * (x / y * t) ^ 14 / x ^ 8 ≤ (x * x * t ^ 7 / y ^ 2) ^ 2 := by
  have e : (x * x * y * y) ^ 2 * (x / y * t) ^ 14 / x ^ 8 =
      (x * x * t ^ 7 / y ^ 2) ^ 2 * (x / y) ^ 6 := by
    field_simp
  rw [e]
  apply mul_le_of_le_one_right'
  apply pow_le_one'
  exact (div_le_one₀ (zero_lt_iff.mpr hy)).mpr hxy

theorem w036949 (hA : w851393) (hS : v652425) (hN : w558669) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (w190203 : w702175 S.w579066 S.δ0 q0) (hq : ∀ d, w702175 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : w623087 D (S.w d) (u ∘ σ)) (w860464 : w623087 D S.w579066 (u ∘ σ)) :
    v885041 S.w579066 u ((w057948 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (w057948 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.w579066 2 ^ 49 * w492462 D S.w579066 S.δ0 u := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have w279899 : (2 : F) ≠ 0 := two_ne_zero
  have w573381 : w897359 D (u ∘ σ) := w479907 D u σ hu
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have w181890 : w492462 D S.w579066 S.δ0 u = w450672 D S.w579066 S.δ0 (u ∘ σ) := by
    rw [← (hS K F D u hu S.w579066 S.δ0 q0 h2 S.w121116 w190203).2.1 σ]
    exact (hS K F D (u ∘ σ) w573381 S.w579066 S.δ0 q0 h2 S.w121116 w190203).2.2 w860464.1
  have w062544 := hA.2.2.2 K F D u hu S q0 q hB w190203 hq d
  have w728137 : ∏ i, u i = ∏ i, (u ∘ σ) i := (Equiv.prod_comp σ u).symm
  have hu0 : u 0 = (u ∘ σ) 0 := by simp [hσ]
  have hap := S.w121116
  rw [w181890]
  unfold v885041
  rw [w728137, hu0]
  clear w728137 hu0 w181890 h1
  generalize u ∘ σ = v at w573381 w860464 ⊢
  obtain ⟨hnn, hs1, w874173⟩ := w860464
  have w713276 : ∀ i, v i ≠ 0 := w573381.ne
  have w961853 := w713276 0
  have hv1 := w713276 1
  have w677075 := w713276 3
  have hw : ∀ i, S.w579066 (v i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (w713276 i)
  have w254759 : v 0 + v 1 ≠ 0 := w573381.off 0 1 (by decide)
  have hsum : v 2 = -(v 0 + v 1) - v 3 := by
    have := w573381.eq
    rw [Fin.sum_univ_four] at this
    linear_combination this
  have hx : S.w579066 (v 1) = S.w579066 (v 0) := by
    have e : v 0 = (v 0 + v 1) + -v 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
  have hy : S.w579066 (v 3) = S.w579066 (v 2) := by
    rw [hsum, sub_eq_add_neg,
      Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, Valuation.map_neg]),
      Valuation.map_neg]
  have w055743 : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero w254759 (w713276 3)
  have hU : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (w713276 1)) (w713276 3)
  have hwb : S.w579066 ((v 0 + v 1) / v 3) = S.w579066 (v 0 + v 1) / S.w579066 (v 2) := by rw [map_div₀, hy]
  have hb1 : S.w579066 ((v 0 + v 1) / v 3) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.mpr (hw 3))]; exact w874173
  have h1b : S.w579066 (1 + (v 0 + v 1) / v 3) = 1 := Valuation.map_one_add_of_lt _ hb1
  have hX : w057948 D S.δ0 q0 v / v 0 - w057948 D (S.δ d) (q d) v / v 0 =
      ((v 0 + v 1) / v 3) ^ 2 * (v489398 D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3) -
        v489398 D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3)) /
        ((1 + (v 0 + v 1) / v 3) ^ 2 * v 0) := by
    simp only [w057948]
    rw [div_div, div_div, ← sub_div]
    congr 1
    ring
  have hΔ := w062544 _ _ hU w055743
  rw [Valuation.map_sub_swap] at hΔ
  have w948457 : S.w579066 (w057948 D S.δ0 q0 v / v 0 - w057948 D (S.δ d) (q d) v / v 0) ≤
      S.w579066 2 * (S.w579066 ((v 0 + v 1) / v 3) *
        size D S.w579066 S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 2 / S.w579066 (v 0) := by
    rw [hX, map_div₀, map_mul, map_mul, map_pow, map_pow, h1b, one_pow, one_mul]
    apply w333482 (hw 0)
    calc S.w579066 ((v 0 + v 1) / v 3) ^ 2 * S.w579066 (v489398 D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3) -
          v489398 D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3))
        ≤ S.w579066 ((v 0 + v 1) / v 3) ^ 2 *
          (S.w579066 2 * size D S.w579066 S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3) ^ 2) := by gcongr
      _ = _ := by rw [mul_pow]; exact mul_left_comm _ _ _
  have hom : v407895 D (-(v 1 / v 3)) = v407895 D (v 1 / v 3) := by
    simp only [v407895, map_neg, neg_div_neg_eq]
  have w483874 : S.w579066 ((v 0 + v 1) / v 3) * S.w579066 (v407895 D ((v 0 + v 1) / v 3)) =
      S.w579066 (D ((v 0 + v 1) / v 3)) := by
    rw [← map_mul]; congr 1; simp only [v407895]
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self w055743, mul_one]
  have hjn := w068320 D S.w579066 S.δ0 S.w121116 (v 1 / v 3) ((v 0 + v 1) / v 3)
    (div_ne_zero (w713276 1) (w713276 3)) w055743 w279899
  have w438916 : S.w579066 ((v 0 + v 1) / v 3) * size D S.w579066 S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3) ≤
      max (S.w579066 ((v 0 + v 1) / v 3 * w403562 D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3)))
        (max (S.w579066 ((v 0 + v 1) / v 3 * v407895 D (v 1 / v 3))) (S.w579066 (D ((v 0 + v 1) / v 3)))) := by
    have hm : Monotone (fun t : Γ => S.w579066 ((v 0 + v 1) / v 3) * t) := fun a b h => by
      dsimp only; gcongr
    rw [size, neg_div, hom, map_mul, map_mul, ← w483874]
    refine (hm (max_le_max hjn le_rfl)).trans ?_
    dsimp only
    rw [hm.map_max, hm.map_max, hm.map_max]
    exact max_le (max_le (le_max_left _ _) (le_max_of_le_right (le_max_right _ _)))
      (le_max_of_le_right le_rfl)
  have w729679 : ∀ i, S.w579066 (v i) ≤ n746359 S.w579066 v := fun i =>
    Finset.le_sup (f := fun i => S.w579066 (v i)) (Finset.mem_univ i)
  have w595136 : n746359 S.w579066 v ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw 0)) (w729679 0))
  have w291209 : (n746359 S.w579066 v = S.w579066 (v 0) ∧ S.w579066 (v 2) ≤ S.w579066 (v 0)) ∨
      (n746359 S.w579066 v = S.w579066 (v 2) ∧ S.w579066 (v 0) ≤ S.w579066 (v 2)) := by
    have w112245 : n746359 S.w579066 v ≤ max (S.w579066 (v 0)) (S.w579066 (v 2)) := by
      unfold n746359; apply Finset.sup_le; intro i _; fin_cases i <;> simp [hx, hy]
    rcases le_total (S.w579066 (v 0)) (S.w579066 (v 2)) with h | h
    · exact Or.inr ⟨le_antisymm (w112245.trans (max_eq_right h).le) (w729679 2), h⟩
    · exact Or.inl ⟨le_antisymm (w112245.trans (max_eq_left h).le) (w729679 0), h⟩
  have w890153 : v081207 S.w579066 v = min (S.w579066 (v 0)) (S.w579066 (v 2)) / n746359 S.w579066 v := by
    unfold v081207; rw [hx, hy, max_self, max_self]
  have w863007 : v081207 S.w579066 v ≠ 0 := by
    rw [w890153]; refine div_ne_zero ?_ w595136
    rcases min_choice (S.w579066 (v 0)) (S.w579066 (v 2)) with h | h <;> rw [h] <;> exact hw _
  have hjs : w541482 D S.w579066 S.δ0 v = S.w579066 ((∏ i, v i) * w793085 D S.δ0 v ^ 7) * n746359 S.w579066 v ^ 3 := by
    unfold w541482; rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hnn, hs1, w874173⟩ h)]
  have hpp : ∀ i j, pp D S.w579066 v i j ≤ f670928 D S.w579066 v := fun i j => by
    unfold f670928; exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.w579066 v c.1 c.2)
      (Finset.mem_univ (i, j))
  have w081952 : (f670928 D S.w579066 v * o153732 D S.w579066 v) ^ 7 ≤ w450672 D S.w579066 S.δ0 v := by
    unfold w450672; exact le_max_of_le_left (le_max_left _ _)
  have hZ2 : ((S.w579066 (v 0 + v 1) / n746359 S.w579066 v) ^ 7 * f670928 D S.w579066 v ^ 2 / v081207 S.w579066 v ^ 5) ^ 7 ≤
      w450672 D S.w579066 S.δ0 v := by
    unfold w450672; exact le_max_of_le_left (le_max_right _ _)
  have w019326 : w541482 D S.w579066 S.δ0 v ^ 14 ≤ w450672 D S.w579066 S.δ0 v := by
    unfold w450672; exact le_max_of_le_right (le_max_right _ _)
  have hsq : ∀ a, a ≤ o153732 D S.w579066 v → (a ^ 2) ^ 7 ≤ w450672 D S.w579066 S.δ0 v := fun a ha => by
    refine le_trans (pow_le_pow_left' ?_ 7) w081952
    rw [sq]; exact mul_le_mul' (ha.trans hnn.le) ha
  have hP : S.w579066 (∏ i, v i) = S.w579066 (v 0) * S.w579066 (v 0) * S.w579066 (v 2) * S.w579066 (v 2) := by
    rw [map_prod, Fin.prod_univ_four, hx, hy]
  have w203289 : (S.w579066 (∏ i, v i) ^ 2 * S.w579066 ((v 0 + v 1) / v 3 *
      w403562 D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 14 / S.w579066 (v 0) ^ 8) ^ 7 ≤
      w450672 D S.w579066 S.δ0 v := by
    have e1 : (v 0 + v 1) / v 3 * w403562 D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3) =
        w793085 D S.δ0 v * v 1 := by
      have h1 := w713276 1
      have h3 := w713276 3
      unfold w793085; field_simp
    rw [e1, map_mul, hx]
    refine le_trans (pow_le_pow_left' (w412601 _ _ _ _ (hw 0) (w729679 0)) 7) (le_trans ?_ w019326)
    rw [hjs, map_mul, map_pow, ← pow_mul]
  have w392273 : (S.w579066 (∏ i, v i) ^ 2 * S.w579066 ((v 0 + v 1) / v 3 * v407895 D (v 1 / v 3)) ^ 14 /
      S.w579066 (v 0) ^ 8) ^ 7 ≤ w450672 D S.w579066 S.δ0 v := by
    rw [map_mul, hwb, hP]
    refine le_trans (pow_le_pow_left' (w075168 _ _ _ _ _ (hw 0) (hw 2)
      (by rw [← hx]; exact hs1.le) (by rw [← hy]; exact w874173.le) w291209) 7) (le_trans ?_ hZ2)
    apply pow_le_pow_left'
    rw [w890153]
    apply w333482 (by rw [← w890153]; exact pow_ne_zero 5 w863007)
    have h13 := hpp 1 3
    unfold pp at h13
    rw [map_mul, map_mul, map_pow, hx, hy] at h13
    gcongr
  have w896231 : (S.w579066 (∏ i, v i) ^ 2 * S.w579066 (D ((v 0 + v 1) / v 3)) ^ 14 /
      S.w579066 (v 0) ^ 8) ^ 7 ≤ w450672 D S.w579066 S.δ0 v := by
    rcases w291209 with ⟨w374197, hyx⟩ | ⟨w451763, hxy⟩
    · have e2 : v 2 / v 3 = -1 - (v 0 + v 1) / v 3 := by
        rw [hsum, sub_div, div_self w677075]; ring
      have w694113 : D (v 2 / v 3) = -D ((v 0 + v 1) / v 3) := by
        rw [e2, map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
      have ho : S.w579066 (v407895 D (v 2 / v 3)) = S.w579066 (D ((v 0 + v 1) / v 3)) := by
        unfold v407895
        rw [map_div₀ S.w579066, w694113, Valuation.map_neg, map_div₀ S.w579066 (v 2) (v 3), hy, div_self (hw 2),
          div_one]
      have h23 : pp D S.w579066 v 2 3 ≤ o153732 D S.w579066 v := le_max_right _ _
      unfold pp at h23
      rw [map_mul, map_mul, map_pow, hy, ho, w374197] at h23
      rw [hP, w245627 _ _ _ (hw 0)]
      exact hsq _ h23
    · have w033666 : D ((v 0 + v 1) / v 3) =
          v 1 / v 3 * D (v 0 / v 1) + (v 0 + v 1) / v 3 * v407895 D (v 1 / v 3) := by
        have e : (v 0 + v 1) / v 3 = v 1 / v 3 * (1 + v 0 / v 1) := by
          field_simp; ring
        rw [e, Derivation.leibniz, map_add, Derivation.map_one_eq_zero, zero_add,
          smul_eq_mul, smul_eq_mul]
        unfold v407895; field_simp
      have hle := Valuation.map_add S.w579066 (v 1 / v 3 * D (v 0 / v 1))
        ((v 0 + v 1) / v 3 * v407895 D (v 1 / v 3))
      rw [← w033666] at hle
      refine le_trans (w645021 _ _ _ _ (hw 0) hle) ?_
      rcases max_choice (S.w579066 (v 1 / v 3 * D (v 0 / v 1)))
        (S.w579066 ((v 0 + v 1) / v 3 * v407895 D (v 1 / v 3))) with hc | hc <;> rw [hc]
      · have ho : S.w579066 (v407895 D (v 0 / v 1)) = S.w579066 (D (v 0 / v 1)) := by
          unfold v407895
          rw [map_div₀ S.w579066 (D (v 0 / v 1)) (v 0 / v 1), map_div₀ S.w579066 (v 0) (v 1), hx,
            div_self (hw 0), div_one]
        have w791923 : pp D S.w579066 v 0 1 ≤ o153732 D S.w579066 v := le_max_left _ _
        unfold pp at w791923
        rw [map_mul, map_mul, map_pow, hx, ho, w451763] at w791923
        rw [map_mul, map_div₀ S.w579066 (v 1) (v 3), hx, hy, hP]
        exact le_trans (pow_le_pow_left' (w933856 _ _ _ (hw 0) (hw 2) hxy) 7) (hsq _ w791923)
      · exact w392273
  calc _ = (S.w579066 (∏ i, v i) ^ 2 * S.w579066 (w057948 D S.δ0 q0 v / v 0 - w057948 D (S.δ d) (q d) v / v 0) ^ 7 /
        S.w579066 (v 0)) ^ 7 := by rw [map_div₀, map_mul, map_pow, map_pow]
    _ ≤ (S.w579066 (∏ i, v i) ^ 2 * (S.w579066 2 * (S.w579066 ((v 0 + v 1) / v 3) *
        size D S.w579066 S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 2 / S.w579066 (v 0)) ^ 7 /
        S.w579066 (v 0)) ^ 7 := by
      apply pow_le_pow_left'
      apply w333482 (hw 0)
      gcongr
    _ = S.w579066 2 ^ 49 * (S.w579066 (∏ i, v i) ^ 2 * (S.w579066 ((v 0 + v 1) / v 3) *
        size D S.w579066 S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 14 / S.w579066 (v 0) ^ 8) ^ 7 := by
      field_simp
    _ ≤ S.w579066 2 ^ 49 * w450672 D S.w579066 S.δ0 v := by
      gcongr
      refine le_trans (w645021 _ _ _ _ (hw 0) w438916) ?_
      rcases max_choice (S.w579066 ((v 0 + v 1) / v 3 * w403562 D S.δ0 (v 1 / v 3) ((v 0 + v 1) / v 3)))
        (max (S.w579066 ((v 0 + v 1) / v 3 * v407895 D (v 1 / v 3))) (S.w579066 (D ((v 0 + v 1) / v 3))))
        with hc | hc <;> rw [hc]
      · exact w203289
      · rcases max_choice (S.w579066 ((v 0 + v 1) / v 3 * v407895 D (v 1 / v 3)))
          (S.w579066 (D ((v 0 + v 1) / v 3))) with hc' | hc' <;> rw [hc']
        · exact w392273
        · exact w896231

theorem w814957 {x y : Γ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx : w875373 x = 0) (hy : w875373 y = 0)
    (h : w553964 x ≤ w553964 y) : x ≤ y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx0
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy0
  simp only [w553964, w875373, dif_neg hx0, dif_neg hy0, WithZero.unzero_coe] at h hx hy
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, ← toLex_ofLex (Multiplicative.toAdd a),
    ← toLex_ofLex (Multiplicative.toAdd b), Prod.Lex.toLex_le_toLex]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

theorem w068296 {x y : Γ} (hx0 : x ≠ 0) (hy0 : y ≠ 0) (h : x ≤ y) : w553964 x ≤ w553964 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx0
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy0
  simp only [w553964, dif_neg hx0, dif_neg hy0, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, ← toLex_ofLex (Multiplicative.toAdd a),
    ← toLex_ofLex (Multiplicative.toAdd b), Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

theorem w862197 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : S.w d x < S.w d y) :
    S.w579066 x ≤ S.w579066 y := by
  apply w814957 ((S.w579066).ne_zero_iff.mpr hx) ((S.w579066).ne_zero_iff.mpr hy) (S.w342915 x)
      (S.w342915 y)
  rw [← S.size d x, ← S.size d y]
  exact w068296 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) h.le

theorem w043632 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (h : S.w d x = S.w d y) :
    S.w579066 x = S.w579066 y := by
  have hx0 := (S.w579066).ne_zero_iff.mpr hx
  have hy0 := (S.w579066).ne_zero_iff.mpr hy
  have hl : w553964 (S.w579066 x) = w553964 (S.w579066 y) := by rw [← S.size d x, ← S.size d y, h]
  exact le_antisymm (w814957 hx0 hy0 (S.w342915 x) (S.w342915 y) hl.le)
    (w814957 hy0 hx0 (S.w342915 y) (S.w342915 x) hl.ge)

theorem w767378 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w897359 D u) (σ : Perm (Fin 4)) : w897359 D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (fun h => hij (σ.injective h))
  w727026 := by
    obtain ⟨i, j, h⟩ := hu.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w582757 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) {v : Fin 4 → F} (w573381 : w897359 D v) (h : w623087 D (S.w d) v) :
    S.w579066 (v 0 + v 1) ≤ S.w579066 (v 3) ∧ S.w579066 (v 2) = S.w579066 (v 3) ∧ S.w579066 (v 0) = S.w579066 (v 1) := by
  obtain ⟨_, w254759, w214862⟩ := h
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using w573381.eq
  have w791923 : v 0 + v 1 ≠ 0 := w573381.off 0 1 (by decide)
  refine ⟨w862197 S d w791923 (w573381.ne 3) w214862, ?_, ?_⟩
  · apply w043632 S d (w573381.ne 2) (w573381.ne 3)
    have e : v 2 = -(v 0 + v 1) - v 3 := by linear_combination hs
    rw [e, (S.w d).map_sub_eq_of_lt_right (by rwa [Valuation.map_neg])]
  · apply w043632 S d (w573381.ne 0) (w573381.ne 1)
    have e : v 0 = (v 0 + v 1) - v 1 := by ring
    rw [e, (S.w d).map_sub_eq_of_lt_right w254759]

theorem w383485 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) {x y : F} (h : S.w d x ≤ S.w d y) : S.w579066 x ≤ S.w579066 y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · exfalso; rw [hy, Valuation.map_zero] at h
    exact hx ((S.w d).zero_iff.mp (le_antisymm h zero_le'))
  apply w814957 ((S.w579066).ne_zero_iff.mpr hx) ((S.w579066).ne_zero_iff.mpr hy) (S.w342915 x)
      (S.w342915 y)
  rw [← S.size d x, ← S.size d y]
  exact w068296 ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) h

theorem w309861 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (ap : v090508 2
    w δ) :
    w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h1 := ap.mul 1 1
  have h0 := ap.add 0 0
  have hm := ap.add 1 (-1)
  simp only [Nat.cast_ofNat, mul_one, one_mul, map_one, add_zero, map_zero, max_self, mul_zero]
      at h1 h0 hm
  have e1 : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rw [e1, Valuation.map_neg] at h1
  have e0 : δ 0 - δ 0 - δ 0 = -δ 0 := by ring
  rw [e0, Valuation.map_neg] at h0
  have w579870 : δ 0 = 0 := (w.zero_iff).mp (le_antisymm h0 zero_le')
  refine ⟨h1, ?_⟩
  have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by
    rw [add_neg_cancel, w579870]; ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]
  simpa [Valuation.map_neg] using hm

theorem w413765 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : w403562 D δ g h = -w403562 D δ h g := by
  unfold w403562 symbol; ring

theorem w108145 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {g g' h : F} (hg : g ≠ 0)
    (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (w403562 D δ (g * g') h - w403562 D δ g h - w403562 D δ g' h) ≤ w (v407895 D h) := by
  have e : w403562 D δ (g * g') h - w403562 D δ g h - w403562 D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * v407895 D h / 2 := by
    unfold w403562 symbol v407895
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hm := ap.mul g g'
  simp only [Nat.cast_ofNat] at hm
  have w503105 : (0 : Γ) < w 2 := zero_lt_iff.mpr ((w.ne_zero_iff).mpr h2)
  have w316762 : (0 : Γ) < w (g * g') := zero_lt_iff.mpr ((w.ne_zero_iff).mpr (mul_ne_zero hg hg'))
  rw [e, Valuation.map_div, Valuation.map_mul, Valuation.map_div, div_le_iff₀ w503105,
    div_mul_eq_mul_div, div_le_iff₀ w316762, Valuation.map_mul]
  calc w (δ (g * g') - g * δ g' - g' * δ g) * w (v407895 D h) ≤ w 2 * (w g * w g') * w (v407895 D h) := by
        gcongr
    _ = _ := by ac_rfl

theorem w816900 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : v090508 2 w δ) (h2 : (2 : F) ≠ 0) (h : F) :
    w (w403562 D δ 1 h) ≤ w (v407895 D h) ∧ w (w403562 D δ (-1) h) ≤ w (v407895 D h) := by
  have w503105 : (0 : Γ) < w 2 := zero_lt_iff.mpr ((w.ne_zero_iff).mpr h2)
  obtain ⟨h1, hm1⟩ := w309861 ap
  have e1 : w403562 D δ 1 h = δ 1 * v407895 D h / 2 := by
    unfold w403562 symbol v407895; rw [Derivation.map_one_eq_zero]; ring
  have em : w403562 D δ (-1) h = -(δ (-1) * v407895 D h / 2) := by
    unfold w403562 symbol v407895; rw [map_neg, Derivation.map_one_eq_zero]; ring
  rw [e1, em, Valuation.map_neg, Valuation.map_div, Valuation.map_mul, Valuation.map_div,
    Valuation.map_mul]
  constructor
  · rw [div_le_iff₀ w503105]
    calc w (δ 1) * w (v407895 D h) ≤ w 2 * w (v407895 D h) := by gcongr
      _ = _ := by ac_rfl
  · rw [div_le_iff₀ w503105]
    calc w (δ (-1)) * w (v407895 D h) ≤ w 2 * w (v407895 D h) := by gcongr
      _ = _ := by ac_rfl

theorem w170521 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) :
    v407895 D (-x) = v407895 D x := by
  unfold v407895; rw [map_neg, neg_div_neg_eq]

theorem w271570 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : w (w403562 D δ (-x) (-y) - w403562 D δ x y) ≤ max (w (v407895 D x)) (w (v407895 D y)) := by
  have hny : -y ≠ 0 := neg_ne_zero.mpr hy
  have a1 := w108145 D ap h2 (neg_ne_zero.mpr one_ne_zero) hx hny
  have a2 := (w816900 D ap h2 (-y)).2
  have a3 := w108145 D ap h2 (neg_ne_zero.mpr one_ne_zero) hy hx
  have w560602 := (w816900 D ap h2 x).2
  rw [w170521] at a1 a2
  have e : w403562 D δ (-x) (-y) - w403562 D δ x y = (w403562 D δ (-1 * x) (-y) - w403562 D δ (-1) (-y) - w403562 D δ x
      (-y)) +
      w403562 D δ (-1) (-y) - (w403562 D δ (-1 * y) x - w403562 D δ (-1) x - w403562 D δ y x) - w403562 D δ (-1) x := by
    rw [w413765 D δ x (-y), w413765 D δ x y]
    simp only [neg_one_mul]; ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ (w560602.trans (le_max_left _ _)))
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ (a3.trans (le_max_left _ _)))
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (a2.trans (le_max_right _ _)))
  exact a1.trans (le_max_right _ _)

theorem w448872 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (ap : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F} (hx : x ≠ 0)
    (hy : y ≠ 0) : w (w403562 D δ x⁻¹ (y * x⁻¹) + w403562 D δ x y) ≤ max (w (v407895 D x)) (w (v407895 D (y * x⁻¹)))
        := by
  have hxi : x⁻¹ ≠ 0 := inv_ne_zero hx
  have hz : y * x⁻¹ ≠ 0 := mul_ne_zero hy hxi
  have a1 := w108145 D ap h2 hx hxi hz
  have a2 := (w816900 D ap h2 (y * x⁻¹)).1
  have a3 := w108145 D ap h2 hy hxi hx
  have w560602 := w108145 D ap h2 hx hxi hx
  have w531508 := (w816900 D ap h2 x).1
  rw [mul_inv_cancel₀ hx] at a1 w560602
  have hs : w403562 D δ x x = 0 := by unfold w403562 symbol; ring
  have e : w403562 D δ x⁻¹ (y * x⁻¹) + w403562 D δ x y = -(w403562 D δ 1 (y * x⁻¹) - w403562 D δ x (y * x⁻¹) - w403562 D δ
      x⁻¹ (y * x⁻¹))
      + w403562 D δ 1 (y * x⁻¹) + (w403562 D δ (y * x⁻¹) x - w403562 D δ y x - w403562 D δ x⁻¹ x)
      - (w403562 D δ 1 x - w403562 D δ x x - w403562 D δ x⁻¹ x) + w403562 D δ 1 x := by
    rw [w413765 D δ x (y * x⁻¹), w413765 D δ x y, hs]; ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (w531508.trans (le_max_left _ _)))
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ (w560602.trans (le_max_left _ _)))
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (a3.trans (le_max_left _ _)))
  refine (Valuation.map_add _ _ _).trans (max_le ?_ (a2.trans (le_max_right _ _)))
  rw [Valuation.map_neg]; exact a1.trans (le_max_right _ _)

theorem w706990 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    S.w579066 (w403562 D (S.δ d) g h - w403562 D S.δ0 g h) ≤ max (S.w579066 (v407895 D g)) (S.w579066 (v407895 D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have eg := hφ g
  have w766643 := hφ h
  simp only [Nat.cast_ofNat] at eg w766643
  have e : w403562 D (S.δ d) g h - w403562 D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / g * v407895 D h / 2 - (S.δ d h - S.δ0 h - φ * D h) / h * v407895 D g /
          2 := by
    unfold w403562 symbol v407895; field_simp; ring
  have w503105 : (0 : Γ) < S.w579066 2 := zero_lt_iff.mpr ((S.w579066.ne_zero_iff).mpr h2)
  have w316762 : (0 : Γ) < S.w579066 g := zero_lt_iff.mpr ((S.w579066.ne_zero_iff).mpr hg)
  have w291673 : (0 : Γ) < S.w579066 h := zero_lt_iff.mpr ((S.w579066.ne_zero_iff).mpr hh)
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · refine le_trans ?_ (le_max_right _ _)
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_div, div_le_iff₀ w503105,
        div_mul_eq_mul_div,
      div_le_iff₀ w316762]
    calc S.w579066 (S.δ d g - S.δ0 g - φ * D g) * S.w579066 (v407895 D h) ≤ S.w579066 2 * S.w579066 g * S.w579066 (v407895 D h) :=
        by gcongr
      _ = _ := by ac_rfl
  · refine le_trans ?_ (le_max_left _ _)
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_div, div_le_iff₀ w503105,
        div_mul_eq_mul_div,
      div_le_iff₀ w291673]
    calc S.w579066 (S.δ d h - S.δ0 h - φ * D h) * S.w579066 (v407895 D g) ≤ S.w579066 2 * S.w579066 h * S.w579066 (v407895 D g) :=
        by gcongr
      _ = _ := by ac_rfl

theorem w676159 (hA : w851393) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D) (q0 :
        F → F)
    (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (w190203 : w702175 S.w579066 S.δ0 q0)
    (hq : ∀ d, w702175 (S.w d) (S.δ d) (q d)) (d : S.Dir) (v : Fin 4 → F) (w573381 : w897359 D v)
    (hn : w623087 D (S.w d) v) (w279899 : (2 : F) ≠ 0) :
    S.w579066 (v674267 D S.δ0 q0 v - w057948 D (S.δ d) (q d) v) ≤
      S.w579066 2 * size D S.w579066 S.δ0 (-v 1 / v 3) (-v 2 / v 3) ^ 2 := by
  have w752278 := w582757 S d w573381 hn
  set b := (v 0 + v 1) / v 3 with w860044
  set U := -v 1 / v 3 with hU
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using w573381.eq
  have h3 := w573381.ne 3
  have e1 : -v 2 / v 3 = 1 + b := by
    rw [w860044]; field_simp; linear_combination -hs
  have w416294 : U ≠ 0 := by rw [hU]; exact div_ne_zero (neg_ne_zero.mpr (w573381.ne 1)) h3
  have w055743 : b ≠ 0 := div_ne_zero (w573381.off 0 1 (by decide)) h3
  have w629270 : (1 + b) ≠ 0 := by rw [← e1]; exact div_ne_zero (neg_ne_zero.mpr (w573381.ne 2)) h3
  obtain ⟨_, w254759, w214862⟩ := hn
  have w194226 : (0 : Γ) < S.w d (v 3) := zero_lt_iff.mpr (((S.w d).ne_zero_iff).mpr h3)
  have w700477 : S.w d b ≤ 1 := by
    rw [w860044, Valuation.map_div, div_le_iff₀ w194226, one_mul]; exact w214862.le
  have w738506 : S.w d (v 2) = S.w d (v 3) := by
    have e : v 2 = -(v 0 + v 1) - v 3 := by linear_combination hs
    rw [e, (S.w d).map_sub_eq_of_lt_right (by rwa [Valuation.map_neg])]
  have w514942 : S.w d (1 + b) = 1 := by
    rw [← e1, Valuation.map_div, Valuation.map_neg, w738506, div_self w194226.ne']
  have h1b : S.w579066 (1 + b) = 1 := by
    have w144834 : S.w579066 (v 3) ≠ 0 := (S.w579066.ne_zero_iff).mpr h3
    rw [← e1, Valuation.map_div, Valuation.map_neg, w752278.2.1, div_self w144834]
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have w682118 : S.w d 2 < 1 := by
    by_contra hc
    rw [not_lt] at hc
    have := w383485 S d (x := 1) (y := 2) (by rwa [Valuation.map_one])
    rw [Valuation.map_one] at this
    exact absurd h2 (not_lt.mpr this)
  have hL := (hA.2.1 K F D u hu (S.w d) (S.δ d) (q d) w682118 (S.ap d) (hq d) U b U w416294 w055743
      w416294).2.2.2 w700477 w514942
  have w062544 := hA.2.2.2 K F D u hu S q0 q hB w190203 hq d U (1 + b) w416294 w629270
  rw [e1]
  set s := size D S.w579066 S.δ0 U (1 + b) with w039754
  have w965338 : S.w579066 (v407895 D U) ≤ s := le_max_of_le_right (le_max_left _ _)
  set N := (1 + b) ^ 2 * v489398 D (S.δ d) (q d) U (1 + b) - b ^ 2 * v489398 D (S.δ d) (q d) U b -
    b * v407895 D U * (v407895 D b - v407895 D U) with w902749
  have hN : S.w579066 N ≤ S.w579066 2 * s ^ 2 := by
    by_cases hM : S.w d (w403562 D (S.δ d) U (1 + b)) ≤ S.w d (v407895 D U)
    · rw [max_eq_right hM] at hL
      have ht := w383485 S d (x := N) (y := 2 * v407895 D U * v407895 D U)
        (by rw [Valuation.map_mul, Valuation.map_mul]; exact hL)
      rw [Valuation.map_mul, Valuation.map_mul, mul_assoc] at ht
      refine ht.trans ?_
      rw [sq]; gcongr
    · rw [max_eq_left (not_le.mp hM).le] at hL
      have ht := w383485 S d (x := N) (y := 2 * w403562 D (S.δ d) U (1 + b) * v407895 D U)
        (by rw [Valuation.map_mul, Valuation.map_mul]; exact hL)
      rw [Valuation.map_mul, Valuation.map_mul, mul_assoc] at ht
      refine ht.trans ?_
      have hj : S.w579066 (w403562 D (S.δ d) U (1 + b)) ≤ s := by
        have e : w403562 D (S.δ d) U (1 + b) = (w403562 D (S.δ d) U (1 + b) - w403562 D S.δ0 U (1 + b)) + w403562 D
            S.δ0 U (1 + b) := by
          ring
        rw [e]
        refine (Valuation.map_add _ _ _).trans (max_le ?_ (le_max_left _ _))
        exact (w706990 S d w279899 w416294 w629270).trans (le_max_right _ _)
      rw [sq]; gcongr
  have key : v674267 D S.δ0 q0 v - w057948 D (S.δ d) (q d) v =
      -(v489398 D (S.δ d) (q d) U (1 + b) - v489398 D S.δ0 q0 U (1 + b)) + N / (1 + b) ^ 2 := by
    have w005399 : v674267 D S.δ0 q0 v = v489398 D S.δ0 q0 U (1 + b) := by unfold v674267; rw [e1]
    have w072856 : w057948 D (S.δ d) (q d) v =
        (b ^ 2 * v489398 D (S.δ d) (q d) U b + b * v407895 D U * (v407895 D b - v407895 D U)) / (1 + b) ^ 2 := rfl
    rw [w005399, w072856, w902749]; field_simp; ring
  rw [key]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_neg]; exact w062544
  · rw [Valuation.map_div, map_pow, h1b, one_pow, div_one]; exact hN

theorem w117120 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (τ : Perm
    (Fin 4)) :
    n746359 w (v ∘ τ) = n746359 w v := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (τ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((v ∘ τ) i)) (Finset.mem_univ (τ.symm i))
    simpa using this

theorem w380517 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (τ : Perm (Fin 4)) : f670928 D w (v ∘ τ) = f670928 D w v := by
  unfold f670928 pp
  rw [w117120]
  apply le_antisymm
  · exact Finset.sup_le fun c _ => Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w (v c.1 * v c.2 * v407895 D (v c.1 / v c.2) ^ 7) / n746359 w v ^ 2)
      (Finset.mem_univ (τ c.1, τ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w ((v ∘ τ) c.1 * (v ∘ τ) c.2 * v407895 D ((v ∘ τ) c.1 / (v ∘ τ)
          c.2) ^ 7) /
        n746359 w v ^ 2) (Finset.mem_univ (τ.symm c.1, τ.symm c.2))
    simpa using this

theorem w441162 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {v : Fin 4 → F} (w573381 : ∀ i, v i ≠ 0) (h0 : w (v 0) = n746359 w v) (i j k : Fin 4)
    (hp : (∏ i, v i) = v 0 * v i * v j * v k) :
    w ((∏ i, v i) ^ 2 * v407895 D (v i / v j) ^ 14 / v 0 ^ 8) = pp D w v i j ^ 2 * w (v k / v 0) ^ 2
        := by
  unfold pp
  rw [← h0, hp]
  have w783849 := w573381 0
  have e : (v 0 * v i * v j * v k) ^ 2 * v407895 D (v i / v j) ^ 14 / v 0 ^ 8 =
      (v i * v j * v407895 D (v i / v j) ^ 7 / v 0 ^ 2) ^ 2 * (v k / v 0) ^ 2 := by
    field_simp
  rw [e]
  simp only [map_mul, map_pow, map_div₀]

theorem w981903 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) {v : Fin 4 → F} (w573381 : ∀ i, v i ≠ 0) (h0 : w (v 0) = n746359 w v) :
    w ((∏ i, v i) ^ 2 * w403562 D δ (v 1 / v 3) (v 2 / v 3) ^ 14 / v 0 ^ 8) = w648164 D w δ v ^ 2 := by
  unfold w648164
  rw [← h0]
  have w783849 := w573381 0
  have e : (∏ i, v i) ^ 2 * w403562 D δ (v 1 / v 3) (v 2 / v 3) ^ 14 / v 0 ^ 8 =
      ((∏ i, v i) * w403562 D δ (v 1 / v 3) (v 2 / v 3) ^ 7 / v 0 ^ 4) ^ 2 := by
    field_simp
  rw [e]
  simp only [map_mul, map_pow, map_div₀]

theorem w818271 (hS : v652425) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (ap : v090508 2 w δ) (fr : w702175 w δ q) {v : Fin 4 → F} (w573381 : w897359 D v) (τ : Perm (Fin 4))
    (hz : o153732 D w (v ∘ τ) < f670928 D w v) : w492462 D w δ v = w450672 D w δ (v ∘ τ) := by
  rw [← (hS K F D v w573381 w δ q h2 ap fr).2.1 τ]
  exact (hS K F D (v ∘ τ) (w767378 w573381 τ) w δ q h2 ap fr).2.2 (by rwa [w380517])

theorem w229017 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (t : Fin 4 → F) (hn : ¬ w623087 D w t) (h0 : w (t 0) = n746359 w t) :
    w541482 D w δ t = w648164 D w δ t := by
  unfold w541482; rw [if_neg hn, if_pos h0]

theorem w647021 {F : Type} [Field F] (w : Valuation F Γ) (t : Fin 4 → F) (e : Γ)
    (w254759 : w (t 0 + t 1) = n746359 w t) (w890153 : v081207 w t = 1) (hA : n746359 w t ≠ 0) :
    ((w (t 0 + t 1) / n746359 w t) ^ 7 * e ^ 2 / v081207 w t ^ 5) ^ 7 = e ^ 14 := by
  rw [w254759, div_self hA, w890153]; simp only [one_pow, one_mul, div_one]; rw [← pow_mul]

theorem w584057 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (t : Fin 4 → F) :
    w541482 D w δ t ^ 14 ≤ w450672 D w δ t ∧ (w (t 0 + t 1) = n746359 w t → v081207 w t = 1 → n746359 w t ≠ 0 →
      f670928 D w t ^ 14 ≤ w450672 D w δ t) := by
  refine ⟨le_max_of_le_right (le_max_right _ _), fun w254759 w890153 hA => ?_⟩
  unfold w450672
  rw [w647021 w t _ w254759 w890153 hA]
  exact le_max_of_le_left (le_max_right _ _)

theorem w943388 {y e : Γ} (h : y ≤ e ^ 2) : y ^ 7 ≤ e ^ 14 :=
  (pow_le_pow_left' h 7).trans_eq (by rw [← pow_mul])

theorem w155061 {F : Type} [Field F] (w : Valuation F Γ) (P a : F) {z z' : F}
    (h : w z ≤ w z') : w (P ^ 2 * z ^ 14 / a ^ 8) ≤ w (P ^ 2 * z' ^ 14 / a ^ 8) := by
  simp only [map_div₀, map_mul, map_pow]
  gcongr
  all_goals exact zero_le'

theorem w079383 (hS : v652425) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (ap : v090508 2 w δ) (fr : w702175 w δ q) {v : Fin 4 → F} (w573381 : w897359 D v) (w279899 : (2 : F) ≠ 0)
    (h0 : w (v 0) = n746359 w v) (w254759 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3))
    (hb : w (v 0 + v 1) ≤ w (v 3)) (w264725 : ∀ i, ¬ w623087 D w (w694462 i v)) :
    w ((∏ i, v i) ^ 2 * v407895 D (v 1 / v 3) ^ 14 / v 0 ^ 8) ^ 7 ≤ w492462 D w δ v ∧
    w ((∏ i, v i) ^ 2 * v407895 D (v 2 / v 3) ^ 14 / v 0 ^ 8) ^ 7 ≤ w492462 D w δ v ∧
    w ((∏ i, v i) ^ 2 * w403562 D δ (v 1 / v 3) (v 2 / v 3) ^ 14 / v 0 ^ 8) ^ 7 ≤ w492462 D w δ v := by
  have w713276 := w573381.ne
  have w431311 : (∏ i, v i) = v 0 * v 1 * v 2 * v 3 := Fin.prod_univ_four _
  have w800085 := w441162 D w w713276 h0 1 3 2 (by rw [w431311]; ring)
  have w535055 := w441162 D w w713276 h0 2 3 1 (by rw [w431311]; ring)
  have w150864 := w441162 D w w713276 h0 2 1 3 (by rw [w431311]; ring)
  have w462811 := w981903 D w δ w713276 h0
  have w671926 : w (v 0) ≠ 0 := (w.ne_zero_iff).mpr (w713276 0)
  have hle : ∀ i, w (v i) ≤ w (v 0) := fun i => h0 ▸ Finset.le_sup (f := fun i => w (v i))
      (Finset.mem_univ i)
  have hr : ∀ i, w (v i / v 0) ≤ 1 := fun i => by
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr w671926), one_mul]; exact hle i
  have hr1 : w (v 1 / v 0) = 1 := by rw [Valuation.map_div, ← w254759, div_self w671926]
  have hpp : ∀ i j, pp D w v i j ≤ f670928 D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have w012057 : pp D w v 1 3 ^ 2 * w (v 2 / v 0) ^ 2 ≤ f670928 D w v ^ 2 := by
    calc pp D w v 1 3 ^ 2 * w (v 2 / v 0) ^ 2 ≤ f670928 D w v ^ 2 * 1 ^ 2 := by
          gcongr
          · exact hpp 1 3
          · exact hr 2
      _ = _ := by rw [one_pow, mul_one]
  have w380321 : pp D w v 2 3 ^ 2 * w (v 1 / v 0) ^ 2 ≤ f670928 D w v ^ 2 := by
    rw [hr1, one_pow, mul_one]; gcongr; exact hpp 2 3
  have w813600 : pp D w v 2 1 ^ 2 * w (v 3 / v 0) ^ 2 ≤ f670928 D w v ^ 2 := by
    calc pp D w v 2 1 ^ 2 * w (v 3 / v 0) ^ 2 ≤ f670928 D w v ^ 2 * 1 ^ 2 := by
          gcongr
          · exact hpp 2 1
          · exact hr 3
      _ = _ := by rw [one_pow, mul_one]

  have w208533 : ∀ t : Fin 4 → F, (w648164 D w δ t ^ 2) ^ 7 = w648164 D w δ t ^ 14 := fun t => by rw [←
      pow_mul]
  have w416526 : w (v 2 / v 0) = w (v 3 / v 0) := by rw [Valuation.map_div, Valuation.map_div, h23]
  have hρ : w (v 3 / v 0) ≠ 0 := (w.ne_zero_iff).mpr (div_ne_zero (w713276 3) (w713276 0))
  rw [w800085, w535055]
  by_cases hz : w381277 D w v
  swap
  · have hR : w492462 D w δ v =
        max (f670928 D w v) (Finset.univ.sup fun k => w648164 D w δ (v ∘ Equiv.swap 0 k)) ^ 14 := by
      unfold w492462; rw [dif_neg hz]
    rw [hR, w462811, w208533]
    have hjk : w648164 D w δ v ≤ Finset.univ.sup fun k => w648164 D w δ (v ∘ Equiv.swap 0 k) := by
      have := Finset.le_sup (f := fun k => w648164 D w δ (v ∘ Equiv.swap 0 k)) (Finset.mem_univ 0)
      simpa [Equiv.swap_self] using this
    refine ⟨w943388 (w012057.trans ?_), w943388 (w380321.trans ?_), ?_⟩
    · gcongr; exact le_max_left _ _
    · gcongr; exact le_max_left _ _
    · gcongr; exact hjk.trans (le_max_right _ _)
  obtain ⟨i, hi⟩ := hz
  fin_cases i
  ·
    have ht : w694462 0 v = v := by funext j; simp [w694462]
    change o153732 D w (w694462 0 v) < f670928 D w v at hi
    rw [ht] at hi
    have w143865 := w264725 0
    rw [ht] at w143865
    rw [(hS K F D v w573381 w δ q h2 ap fr).2.2 hi, w462811, w208533]
    have he : w (v 0 + v 1) = w (v 3) :=
      le_antisymm hb (not_lt.mp fun hlt => w143865 ⟨hi, lt_of_lt_of_le hlt ((hle 3).trans w254759.le), hlt⟩)
    have w890153 : v081207 w v = w (v 3 / v 0) := by
      unfold v081207
      rw [← w254759, max_self, h23, max_self, min_eq_right (hle 3), ← h0, Valuation.map_div]
    have w944431 : (w (v 3 / v 0) ^ 2 * f670928 D w v ^ 2) ^ 7 ≤ w450672 D w δ v := by
      calc (w (v 3 / v 0) ^ 2 * f670928 D w v ^ 2) ^ 7 =
            ((w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v ^ 2 / v081207 w v ^ 5) ^ 7 := by
            rw [he, w890153, ← h0, ← Valuation.map_div]
            congr 1
            symm
            rw [div_eq_iff (pow_ne_zero 5 hρ), mul_right_comm, ← pow_add]
        _ ≤ w450672 D w δ v := by unfold w450672; exact le_max_of_le_left (le_max_right _ _)
    refine ⟨(pow_le_pow_left' ?_ 7).trans w944431, ?_, ?_⟩
    · rw [w416526, mul_comm]; gcongr; exact hpp 1 3
    · refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _ : _ ≤ w450672 D w δ v))
      rw [hr1, one_pow, mul_one, sq]
      exact pow_le_pow_left' (mul_le_mul' (hpp 2 3) (le_max_right _ _)) 7
    · have h := (w584057 D w δ v).1
      rwa [w229017 D w δ v w143865 h0] at h
  ·
    change o153732 D w (w694462 1 v) < f670928 D w v at hi
    have hR := w818271 hS D w δ q h2 ap fr w573381 (Equiv.swap 1 (Fin.succ 1)) hi
    change w492462 D w δ v = w450672 D w δ (w694462 1 v) at hR
    have hnt := w264725 1
    set t := w694462 1 v with w709570
    have t0 : t 0 = v 0 := by simp [w709570, w694462, Equiv.swap_apply_of_ne_of_ne]
    have t1 : t 1 = v 2 := by simp [w709570, w694462]
    have t2 : t 2 = v 1 := by simp [w709570, w694462]
    have w823203 : t 3 = v 3 := by simp [w709570, w694462, Equiv.swap_apply_of_ne_of_ne]
    have hnA : n746359 w t = n746359 w v := w117120 w v _
    have w732749 : f670928 D w t = f670928 D w v := w380517 D w v _
    have w571671 : o153732 D w t < f670928 D w t := by rw [w732749]; exact hi
    have he : w (t 0 + t 1) = n746359 w t := by
      rw [t0, t1, hnA, ← h0]
      rcases (hle 2).lt_or_eq with hlt | heq
      · exact w.map_add_eq_of_lt_left hlt
      · refine le_antisymm ((w.map_add _ _).trans (max_le le_rfl (hle 2))) ?_
        by_contra hc
        rw [not_le] at hc
        refine hnt ⟨w571671, ?_, ?_⟩
        · rw [t0, t1, heq]; exact hc
        · rw [t0, t1, w823203, ← h23, heq]; exact hc
    have w890153 : v081207 w t = 1 := by
      unfold v081207
      rw [t0, t1, t2, w823203, hnA, ← h0, ← w254759, max_eq_left (hle 2), max_eq_left (hle 3), min_self,
          div_self w671926]
    have hT := (w584057 D w δ t).2 he w890153 (by rw [hnA, ← h0]; exact w671926)
    rw [w732749] at hT
    have w167635 : (∏ i, t i) = ∏ i, v i := by
      simp only [w709570, w694462, Function.comp]; exact Equiv.prod_comp _ v
    have hjk : w648164 D w δ t = w648164 D w δ v := by
      unfold w648164
      rw [hnA, w167635, t1, t2, w823203, w413765 D δ (v 2 / v 3), Odd.neg_pow (by decide),
          mul_neg,
        Valuation.map_neg]
    have hjs := (w584057 D w δ t).1
    rw [w229017 D w δ t hnt (by rw [t0, hnA, h0]), hjk] at hjs
    rw [hR, w462811, w208533]
    exact ⟨(w943388 w012057).trans hT, (w943388 w380321).trans hT, hjs⟩
  ·
    change o153732 D w (w694462 2 v) < f670928 D w v at hi
    have hR := w818271 hS D w δ q h2 ap fr w573381 (Equiv.swap 1 (Fin.succ 2)) hi
    change w492462 D w δ v = w450672 D w δ (w694462 2 v) at hR
    have hnt := w264725 2
    set t := w694462 2 v with w709570
    have t0 : t 0 = v 0 := by simp [w709570, w694462, Equiv.swap_apply_of_ne_of_ne]
    have t1 : t 1 = v 3 := by simp [w709570, w694462]
    have t2 : t 2 = v 2 := by simp [w709570, w694462, Equiv.swap_apply_of_ne_of_ne]
    have w823203 : t 3 = v 1 := by simp [w709570, w694462]
    have hnA : n746359 w t = n746359 w v := w117120 w v _
    have w732749 : f670928 D w t = f670928 D w v := w380517 D w v _
    have w571671 : o153732 D w t < f670928 D w t := by rw [w732749]; exact hi
    have he : w (t 0 + t 1) = n746359 w t := by
      rw [t0, t1, hnA, ← h0]
      rcases (hle 3).lt_or_eq with hlt | heq
      · exact w.map_add_eq_of_lt_left hlt
      · refine le_antisymm ((w.map_add _ _).trans (max_le le_rfl (hle 3))) ?_
        by_contra hc
        rw [not_le] at hc
        refine hnt ⟨w571671, ?_, ?_⟩
        · rw [t0, t1, heq]; exact hc
        · rw [t0, t1, w823203, ← w254759]; exact hc
    have w890153 : v081207 w t = 1 := by
      unfold v081207
      rw [t0, t1, t2, w823203, hnA, ← h0, ← w254759, max_eq_left (hle 3), max_eq_right (hle 2), min_self,
          div_self w671926]
    have hT := (w584057 D w δ t).2 he w890153 (by rw [hnA, ← h0]; exact w671926)
    rw [w732749] at hT
    have w167635 : (∏ i, t i) = ∏ i, v i := by
      simp only [w709570, w694462, Function.comp]; exact Equiv.prod_comp _ v
    have hjs := (w584057 D w δ t).1
    rw [w229017 D w δ t hnt (by rw [t0, hnA, h0])] at hjs
    have w112793 := w981903 D w δ (v := t)
      (fun i => by simp only [w709570, w694462, Function.comp]; exact w713276 _)
      (by rw [t0, hnA, h0])
    rw [w167635, t0, t1, t2, w823203] at w112793
    have hx : v 1 / v 3 ≠ 0 := div_ne_zero (w713276 1) (w713276 3)
    have hy : v 2 / v 3 ≠ 0 := div_ne_zero (w713276 2) (w713276 3)
    have hinv := w448872 D ap w279899 hx hy
    have e1 : (v 1 / v 3)⁻¹ = v 3 / v 1 := inv_div _ _
    have e2 : v 2 / v 3 * (v 3 / v 1) = v 2 / v 1 := by
      have := w713276 3; field_simp
    rw [e1, e2] at hinv
    have w061180 : w (w403562 D δ (v 1 / v 3) (v 2 / v 3)) ≤
        max (w (w403562 D δ (v 3 / v 1) (v 2 / v 1))) (max (w (v407895 D (v 1 / v 3))) (w (v407895 D (v 2 / v
            1)))) := by
      have e : w403562 D δ (v 1 / v 3) (v 2 / v 3) =
          (w403562 D δ (v 3 / v 1) (v 2 / v 1) + w403562 D δ (v 1 / v 3) (v 2 / v 3)) - w403562 D δ (v 3 / v 1)
                   (v 2 / v 1) := by
        ring
      rw [e]
      exact (w.map_sub _ _).trans (max_le (hinv.trans (le_max_right _ _)) (le_max_left _ _))
    rw [hR]
    refine ⟨(w943388 w012057).trans hT, (w943388 w380321).trans hT, ?_⟩
    rcases le_max_iff.mp w061180 with h | h
    · refine (pow_le_pow_left' (w155061 w _ _ h) 7).trans ?_
      rw [w112793, w208533]; exact hjs
    rcases le_max_iff.mp h with h | h
    · refine (pow_le_pow_left' (w155061 w _ _ h) 7).trans ?_
      rw [w800085]; exact (w943388 w012057).trans hT
    · refine (pow_le_pow_left' (w155061 w _ _ h) 7).trans ?_
      rw [w150864]; exact (w943388 w813600).trans hT

theorem w766043 {F : Type} [Field F] (w : Valuation F Γ) {X z P a : F} (ha : a ≠ 0)
    (h : w X ≤ w 2 * w z ^ 2) :
    w (P ^ 2 * (X / a) ^ 7 / a) ≤ w 2 ^ 7 * w (P ^ 2 * z ^ 14 / a ^ 8) := by
  have e : P ^ 2 * (X / a) ^ 7 / a = P ^ 2 * X ^ 7 / a ^ 8 := by field_simp
  rw [e]
  simp only [map_div₀, map_mul, map_pow]
  calc w P ^ 2 * w X ^ 7 / w a ^ 8 ≤ w P ^ 2 * (w 2 * w z ^ 2) ^ 7 / w a ^ 8 := by
        gcongr
        all_goals exact zero_le'
    _ = w 2 ^ 7 * (w P ^ 2 * w z ^ 14 / w a ^ 8) := by
        rw [mul_pow, ← pow_mul, show 2 * 7 = 14 from rfl, mul_div_assoc, mul_div_assoc,
            mul_div_assoc,
          mul_left_comm]

theorem w287618 (hA : w851393) (hS : v652425) (hN : w558669) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (w190203 : w702175 S.w579066 S.δ0 q0) (hq : ∀ d, w702175 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : w623087 D (S.w d) (u ∘ σ)) (w860464 : ¬ w623087 D S.w579066 (u ∘ σ)) (w264725 : (∀ i, ¬ w623087 D S.w579066 (w694462 i (u ∘ σ))))
    (w918091 : S.w579066 ((u ∘ σ) 0) = n746359 S.w579066 (u ∘ σ)) :
    v885041 S.w579066 u ((v674267 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) - (w057948 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.w579066 2 ^ 49 * w492462 D S.w579066 S.δ0 u := by
  have w573381 := w767378 hu σ
  have w279899 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    intro h0; apply h; rw [map_ofNat, map_zero]; exact h0
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have w752278 := w582757 S d w573381 h1
  have w359813 := w676159 hA D u hu S q0 q hB w190203 hq d (u ∘ σ) w573381 h1 w279899
  have w700477 := w079383 hS D S.w579066 S.δ0 q0 h2 S.w121116 w190203 w573381 w279899 w918091 w752278.2.2 w752278.2.1
      w752278.1 w264725
  have w181890 : w492462 D S.w579066 S.δ0 u = w492462 D S.w579066 S.δ0 (u ∘ σ) :=
    ((hS K F D u hu S.w579066 S.δ0 q0 h2 S.w121116 w190203).2.1 σ).symm
  set v := u ∘ σ with w826706
  have w713276 := w573381.ne
  have hx : v 1 / v 3 ≠ 0 := div_ne_zero (w713276 1) (w713276 3)
  have hy : v 2 / v 3 ≠ 0 := div_ne_zero (w713276 2) (w713276 3)
  have w240261 : size D S.w579066 S.δ0 (-v 1 / v 3) (-v 2 / v 3) ≤
      max (S.w579066 (w403562 D S.δ0 (v 1 / v 3) (v 2 / v 3))) (max (S.w579066 (v407895 D (v 1 / v 3))) (S.w579066 (v407895 D
          (v 2 / v 3)))) := by
    unfold size
    rw [neg_div, neg_div, w170521, w170521]
    refine max_le ?_ (le_max_right _ _)
    have hj := w271570 D S.w121116 w279899 hx hy
    have e : w403562 D S.δ0 (-(v 1 / v 3)) (-(v 2 / v 3)) =
        (w403562 D S.δ0 (-(v 1 / v 3)) (-(v 2 / v 3)) - w403562 D S.δ0 (v 1 / v 3) (v 2 / v 3)) +
          w403562 D S.δ0 (v 1 / v 3) (v 2 / v 3) := by ring
    rw [e]
    exact (S.w579066.map_add _ _).trans (max_le (hj.trans (le_max_right _ _)) (le_max_left _ _))
  have hpu : (∏ i, u i) = ∏ i, v i := (Equiv.prod_comp σ u).symm
  have hu0 : u 0 = v 0 := by rw [w826706, Function.comp, hσ]
  have hfin : ∀ z : F, size D S.w579066 S.δ0 (-v 1 / v 3) (-v 2 / v 3) ≤ S.w579066 z →
      S.w579066 ((∏ i, v i) ^ 2 * z ^ 14 / v 0 ^ 8) ^ 7 ≤ w492462 D S.w579066 S.δ0 v →
      v885041 S.w579066 u ((v674267 D S.δ0 q0 v / v 0) - (w057948 D (S.δ d) (q d) v / v 0)) ≤
        S.w579066 2 ^ 49 * w492462 D S.w579066 S.δ0 u := by
    intro z hz hG
    unfold v885041
    rw [hpu, hu0, ← sub_div, w181890]
    have hX : S.w579066 (v674267 D S.δ0 q0 v - w057948 D (S.δ d) (q d) v) ≤ S.w579066 2 * S.w579066 z ^ 2 :=
      w359813.trans (by gcongr)
    calc S.w579066 ((∏ i, v i) ^ 2 * ((v674267 D S.δ0 q0 v - w057948 D (S.δ d) (q d) v) / v 0) ^ 7 / v 0) ^ 7
        ≤ (S.w579066 2 ^ 7 * S.w579066 ((∏ i, v i) ^ 2 * z ^ 14 / v 0 ^ 8)) ^ 7 :=
          pow_le_pow_left' (w766043 S.w579066 (w713276 0) hX) 7
      _ = S.w579066 2 ^ 49 * S.w579066 ((∏ i, v i) ^ 2 * z ^ 14 / v 0 ^ 8) ^ 7 := by rw [mul_pow, ← pow_mul]
      _ ≤ S.w579066 2 ^ 49 * w492462 D S.w579066 S.δ0 v := by gcongr
  rcases le_max_iff.mp w240261 with h | h
  · exact hfin _ h w700477.2.2
  rcases le_max_iff.mp h with h | h
  · exact hfin _ h w700477.1
  · exact hfin _ h w700477.2.1

namespace w937597

def w209888 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  v 0 * v674267 D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + v407895 D (v 1 / v 3) * w868153 D v / v 2

def P {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (v : Fin 4 → F) : Γ :=
  max (w (v407895 D (v 1 / v 3)) * max (w (v 0) / w (v 3) * w (v407895 D (v 1 / v 3))) (w (v407895 D (v 0 / v 1))))
    (w (v 0) / w (v 3) * max (w (w403562 D δ (v 1 / v 3) (v 0 / v 1))) (max (w (v407895 D (v 0 / v 1))) (w (v407895 D (v 1 / v 3)))) ^ 2)

def B {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F)
    (v : Fin 4 → F) : Γ :=
  max (max (w (v407895 D (v 1 / v 3)) * w (v407895 D (v 0 / v 1))) (w (v407895 D (v 1 / v 3)) * w (v407895 D (v 2 / v 3))))
    (max (w (v 0) / w (v 3) * max (w (v407895 D (v 0 / v 1))) (w (v407895 D (v 1 / v 3))) ^ 2) (w (v 3 * w209888 D δ q v)))

def v357555 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  v489398 D δ q (-v 1 / v 3) (-v 0 / v 3) - 2 * v407895 D (-v 1 / v 3) ^ 2 - v489398 D δ q (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1)

def e2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  (1 + -(v 0 + v 1) / v 1) ^ 2 * v489398 D δ q (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1) -
    (-(v 0 + v 1) / v 1) ^ 2 * v489398 D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) -
    -(v 0 + v 1) / v 1 * v407895 D (-v 1 / v 3) * (v407895 D (-(v 0 + v 1) / v 1) - v407895 D (-v 1 / v 3))

def w694113 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F) (v : Fin 4 → F) : F :=
  v489398 D δ q (-v 1 / v 3) ((v 0 + v 1) / v 3) - v489398 D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) - v407895 D (-v 1 / v 3) ^ 2

def v044035 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Fin 4 → F) : F :=
  2 * v407895 D (v 1 / v 3) * (-v 1 / v 3 * v407895 D (v 1 / v 3) - (1 + (v 0 + v 1) / v 3) * v407895 D (v 0 / v 1))

theorem w332367 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {u : Fin 4 → F}
    (hu : w897359 D u) (σ : Perm (Fin 4)) : w897359 D (u ∘ σ) where
  eq := by simpa [Function.comp] using (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  w727026 := by
    obtain ⟨i, j, h⟩ := hu.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w663377 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (E : F) : v885041 w (u ∘ σ) E = v885041 w u E := by
  unfold v885041
  rw [show (∏ i, (u ∘ σ) i) = ∏ i, u i from Equiv.prod_comp σ u]
  simp [hσ]

theorem w385092 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (hs : ∑ i, v i = 0)
    (h3 : v 3 ≠ 0) (h23 : w (v 2) = w (v 3)) : w (1 + (v 0 + v 1) / v 3) = 1 := by
  have hs' : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hs
  have e : 1 + (v 0 + v 1) / v 3 = -(v 2 / v 3) := by
    field_simp
    linear_combination hs'
  rw [e, Valuation.map_neg, map_div₀, h23, div_self]
  exact (Valuation.ne_zero_iff w).2 h3

theorem w974259 {F : Type} [Field F] (w : Valuation F Γ) (X Y c : F) (hc : c ≠ 0)
    (hX : w X ≤ w c) : w (X * Y / c) ≤ w Y := by
  rw [map_div₀, map_mul, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hc)),
    mul_comm (w Y)]
  gcongr

theorem w089328 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) : δ 0 = 0 ∧ w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have hm := hap.mul
  have ha := hap.add
  simp only [Nat.cast_ofNat] at hm ha
  have h0 : δ 0 = 0 := by
    have := hm 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff w).1 (le_antisymm this zero_le)
  have h1 : w (δ 1) ≤ w 2 := by
    have := hm 1 1
    simp only [mul_one, one_mul, map_one] at this
    have e : δ 1 = -(δ 1 - δ 1 - δ 1) := by ring
    rw [e, Valuation.map_neg]
    exact this
  refine ⟨h0, h1, ?_⟩
  have := ha 1 (-1)
  simp only [add_neg_cancel, h0, map_one, Valuation.map_neg, max_self, mul_one] at this
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h1)
  rw [Valuation.map_neg]
  exact this

theorem w152822 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (h2 : w 2 < 1) (hap : v090508 2 w δ) :
    (∀ g h : F, g ≠ 0 → h ≠ 0 → w (w403562 D δ (-g) h - w403562 D δ g h) ≤ w (v407895 D h)) ∧
    (∀ g g' h : F, g ≠ 0 → g' ≠ 0 → h ≠ 0 → w (w403562 D δ (g * g') h - w403562 D δ g h - w403562 D δ g' h) ≤ w (v407895 D h)) ∧
    (∀ g h : F, g ≠ 0 → 1 + g ≠ 0 → h ≠ 0 → w g ≤ 1 →
      w ((1 + g) * w403562 D δ (1 + g) h - g * w403562 D δ g h) ≤ w (v407895 D h)) ∧
    (∀ g h : F, w403562 D δ g h = -w403562 D δ h g) := by
  obtain ⟨_, h1, hm1⟩ := w089328 w δ hap
  have hm := hap.mul
  have ha := hap.add
  simp only [Nat.cast_ofNat] at hm ha
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g h hg hh
    by_cases w320510 : (2 : F) = 0
    · simp [w403562, w320510]
    have e : w403562 D δ (-g) h - w403562 D δ g h = -(δ (-g) + δ g) * v407895 D h / (2 * g) := by
      unfold w403562 symbol v407895
      rw [map_neg]
      field_simp
      ring
    rw [e]
    refine w974259 w _ _ _ (mul_ne_zero w320510 hg) ?_
    have e2 : -(δ (-g) + δ g) = -((δ (-1 * g) - -1 * δ g - g * δ (-1)) + g * δ (-1)) := by
      rw [neg_one_mul]
      ring
    rw [e2, Valuation.map_neg, map_mul]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · exact (hm (-1) g).trans_eq (by simp)
    · rw [map_mul, mul_comm]
      gcongr
  · intro g g' h hg hg' hh
    by_cases w320510 : (2 : F) = 0
    · simp [w403562, w320510]
    have e : w403562 D δ (g * g') h - w403562 D δ g h - w403562 D δ g' h =
        (δ (g * g') - g * δ g' - g' * δ g) * v407895 D h / (2 * g * g') := by
      unfold w403562 symbol v407895
      simp only [Derivation.leibniz, smul_eq_mul]
      field_simp
      ring
    rw [e]
    refine w974259 w _ _ _ (mul_ne_zero (mul_ne_zero w320510 hg) hg') ?_
    rw [map_mul, map_mul, mul_assoc]
    exact hm g g'
  · intro g h hg hg1 hh w316762
    by_cases w320510 : (2 : F) = 0
    · simp [w403562, w320510]
    have e : (1 + g) * w403562 D δ (1 + g) h - g * w403562 D δ g h = (δ (1 + g) - δ g) * v407895 D h / 2 := by
      unfold w403562 symbol v407895
      simp only [map_add, Derivation.map_one_eq_zero, zero_add]
      field_simp
      ring
    rw [e]
    refine w974259 w _ _ _ w320510 ?_
    have e2 : δ (1 + g) - δ g = (δ (1 + g) - δ 1 - δ g) + δ 1 := by ring
    rw [e2]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ h1)
    have := ha 1 g
    rw [map_one, max_eq_left w316762, mul_one] at this
    exact this
  · intro g h
    unfold w403562 symbol
    ring

theorem w083253 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (hl : w553964 a = w553964 b) (w459547 : w875373 a = 0)
    (w994911 : w875373 b = 0) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [w553964, w875373, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl w459547 w994911
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl (by omega)

theorem w670899 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D)
    (d : S.Dir) (v : Fin 4 → F) (w573381 : ∀ i, v i ≠ 0) (h1 : w623087 D (S.w d) v) : S.w579066 (v 0) = S.w579066 (v 1) := by
  unfold w623087 at h1
  have hd : S.w d (v 0) = S.w d (v 1) := by
    by_contra w713276
    have h := h1.2.1
    rw [Valuation.map_add_of_distinct_val (S.w d) w713276] at h
    exact absurd h (not_lt.2 (le_max_right _ _))
  apply w083253
  · exact (Valuation.ne_zero_iff _).2 (w573381 0)
  · exact (Valuation.ne_zero_iff _).2 (w573381 1)
  · rw [← S.size d, ← S.size d, hd]
  · exact S.w342915 _
  · exact S.w342915 _

theorem w788174 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v407895 D (x / y) = D x / x - D y / y := by
  unfold v407895
  rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem w887123 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ q : F → F)
    (v : Fin 4 → F) (w573381 : w897359 D v) :
    v 3 * (w209888 D δ q v - w057948 D δ q v / v 0) * (1 + (v 0 + v 1) / v 3) ^ 2 =
      v044035 D v + -v 0 / v 1 * (-v 1 / v 3) * v357555 D δ q v + -v 1 / v 3 * e2 D δ q v / (-v 0 / v 1) -
        (-(v 0 + v 1) / v 1) ^ 2 * (-v 1 / v 3) * w694113 D δ q v / (-v 0 / v 1) := by
  obtain ⟨heq, w713276, hoff, -⟩ := w573381
  have h0 := w713276 0
  have h1 := w713276 1
  have h2 := w713276 2
  have h3 := w713276 3
  have w254759 : v 0 + v 1 ≠ 0 := hoff 0 1 (by decide)
  have hs : v 2 = -(v 0 + v 1 + v 3) := by
    rw [Fin.sum_univ_four] at heq
    linear_combination heq
  unfold w209888 v674267 w057948 w868153 v357555 e2 w694113 v044035
  simp only [Function.comp_apply, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 0) (by decide : (1 : Fin 4) ≠ 2),
    Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0) (by decide : (3 : Fin 4) ≠ 2)]
  generalize v489398 D δ q (-v 1 / v 3) (-v 0 / v 3) = f1
  generalize v489398 D δ q (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1) = f2
  generalize v489398 D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) = w207706
  generalize v489398 D δ q (-v 1 / v 3) ((v 0 + v 1) / v 3) = w816711
  rw [w788174 D h1 h3, w788174 D (neg_ne_zero.2 h1) h3,
    w788174 D h0 h1, w788174 D h2 h3, w788174 D w254759 h3,
    w788174 D (neg_ne_zero.2 w254759) h1]
  have w396930 : v 0 + v 1 + v 3 ≠ 0 := by
    intro h
    exact h2 (by rw [hs, h, neg_zero])
  rw [hs]
  simp only [map_neg, map_add]
  generalize D (v 0) = d0
  generalize D (v 1) = d1
  generalize D (v 3) = d3
  generalize v 0 = a at *
  generalize v 1 = b at *
  generalize v 3 = c at *
  have hbc : c + (a + b) ≠ 0 := by rwa [add_comm]
  field_simp
  ring

theorem w930814 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : v489398 D δ q g h = v489398 D δ q h g := by
  unfold v489398 w403562 symbol
  ring

theorem w761318 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : v407895 D (-g) = v407895 D g := by
  simp [v407895, neg_div_neg_eq]

theorem w081913 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g g' : F) (hg : g ≠ 0) (hg' : g' ≠ 0) : v407895 D (g * g') = v407895 D g + v407895 D g' := by
  simp only [v407895, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem w151964 {F : Type} [Field F] (w : Valuation F Γ) (a b c d : F) (m : Γ)
    (ha : w a ≤ m) (hb : w b ≤ m) (hc : w c ≤ m) (hd : w d ≤ m) : w (a + b + c + d) ≤ m :=
  (w.map_add _ _).trans (max_le ((w.map_add _ _).trans
    (max_le ((w.map_add _ _).trans (max_le ha hb)) hc)) hd)

theorem w397353 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : v090508 2 w δ)
    (U : F) (hU : U ≠ 0) : w (w403562 D δ (-1) U) ≤ w (v407895 D U) := by
  have w513829 := (w152822 D w δ h2 hap).1 1 U one_ne_zero hU
  have e : w403562 D δ 1 U = δ 1 / 2 * v407895 D U := by
    simp only [w403562, symbol, v407895, Derivation.map_one_eq_zero]
    ring
  have h1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [mul_one, one_mul, map_one, Nat.cast_ofNat] at this
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this
  have h3 : w (w403562 D δ 1 U) ≤ w (v407895 D U) := by
    rw [e, map_mul, map_div₀]
    calc w (δ 1) / w 2 * w (v407895 D U) ≤ 1 * w (v407895 D U) := by
          gcongr
          exact div_le_one_of_le₀ h1 zero_le
      _ = w (v407895 D U) := one_mul _
  calc w (w403562 D δ (-1) U) = w ((w403562 D δ (-1) U - w403562 D δ 1 U) + w403562 D δ 1 U) := by ring_nf
    _ ≤ max _ _ := w.map_add _ _
    _ ≤ w (v407895 D U) := max_le w513829 h3

theorem w701492 (hL : v602443) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (w573381 : w897359 D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) (hq : w702175 w δ q)
    (w254759 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (w214862 : w (v 0) < w (v 3)) :
    w (-v 0 / v 1 * (-v 1 / v 3) * v357555 D δ q v) ≤ w 2 * P D w δ v := by
  have hl := hL K F D v w573381 w δ q h2 hap hq
  have w513829 := w152822 D w δ h2 hap
  have h0 := w573381.ne 0
  have h1 := w573381.ne 1
  have h3 := w573381.ne 3
  have hU : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have hA : -v 0 / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 h0) h1
  have hAU : -v 0 / v 1 * (-v 1 / v 3) ≠ 0 := mul_ne_zero hA hU
  have eA : 1 + -(v 0 + v 1) / v 1 = -v 0 / v 1 := by
    field_simp
    ring
  have eB : -v 0 / v 3 = -1 * (-v 0 / v 1 * (-v 1 / v 3)) := by
    field_simp
  have hcU : v407895 D (-v 1 / v 3) = v407895 D (v 1 / v 3) := by
    rw [neg_div, w761318]
  have w970366 : v407895 D (-v 0 / v 1) = v407895 D (v 0 / v 1) := by
    rw [neg_div, w761318]
  obtain ⟨M, hM⟩ : ∃ M : Γ, M = max (w (w403562 D δ (v 1 / v 3) (v 0 / v 1)))
      (max (w (v407895 D (v 0 / v 1))) (w (v407895 D (v 1 / v 3)))) := ⟨_, rfl⟩
  have w728376 : w (v407895 D (-v 1 / v 3)) ≤ M := by
    rw [hcU, hM]
    exact le_max_of_le_right (le_max_right _ _)
  have w571516 : w (v407895 D (-v 0 / v 1)) ≤ M := by
    rw [w970366, hM]
    exact le_max_of_le_right (le_max_left _ _)
  have w493926 : w (w403562 D δ (v 1 / v 3) (v 0 / v 1)) ≤ M := by
    rw [hM]
    exact le_max_left _ _
  have w139506 : w (w403562 D δ (-v 0 / v 1) (-v 1 / v 3)) ≤ M := by
    have s1 := w513829.1 (v 1 / v 3) (-v 0 / v 1) (div_ne_zero h1 h3) hA
    have s2 := w513829.1 (v 0 / v 1) (v 1 / v 3) (div_ne_zero h0 h1) (div_ne_zero h1 h3)
    have s2' : w (w403562 D δ (-v 0 / v 1) (v 1 / v 3) - w403562 D δ (v 0 / v 1) (v 1 / v 3)) ≤ M := by
      rw [neg_div]
      refine s2.trans ?_
      rw [hM]
      exact le_max_of_le_right (le_max_right _ _)
    have s1' : w (w403562 D δ (-v 1 / v 3) (-v 0 / v 1) - w403562 D δ (v 1 / v 3) (-v 0 / v 1)) ≤ M := by
      rw [neg_div (v 3) (v 1)]
      exact s1.trans w571516
    rw [w513829.2.2.2, Valuation.map_neg]
    calc w (w403562 D δ (-v 1 / v 3) (-v 0 / v 1))
        = w ((w403562 D δ (-v 1 / v 3) (-v 0 / v 1) - w403562 D δ (v 1 / v 3) (-v 0 / v 1)) +
            w403562 D δ (v 1 / v 3) (-v 0 / v 1)) := by rw [sub_add_cancel]
      _ ≤ max _ _ := w.map_add _ _
      _ ≤ M := by
        refine max_le s1' ?_
        rw [w513829.2.2.2, Valuation.map_neg]
        calc w (w403562 D δ (-v 0 / v 1) (v 1 / v 3))
            = w ((w403562 D δ (-v 0 / v 1) (v 1 / v 3) - w403562 D δ (v 0 / v 1) (v 1 / v 3)) +
                w403562 D δ (v 0 / v 1) (v 1 / v 3)) := by rw [sub_add_cancel]
          _ ≤ max _ _ := w.map_add _ _
          _ ≤ M := by
            refine max_le s2' ?_
            rw [w513829.2.2.2, Valuation.map_neg]
            exact w493926
  have hom1 : v407895 D (-1 : F) = 0 := by simp [v407895]
  have w492985 : w403562 D δ (-v 1 / v 3) (-v 1 / v 3) = 0 := by simp [w403562, symbol]
  have hs1 : size D w δ (-1) (-v 1 / v 3) ≤ M := by
    unfold size
    rw [hom1, map_zero]
    exact max_le ((w397353 D w δ h2 hap _ hU).trans w728376) (max_le zero_le w728376)
  have w344415 : size D w δ (-v 0 / v 1) (-v 1 / v 3) ≤ M :=
    max_le w139506 (max_le w571516 w728376)
  have w874173 : size D w δ (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3) ≤ M := by
    unfold size
    have t := w513829.2.1 (-v 0 / v 1) (-v 1 / v 3) (-v 1 / v 3) hA hU hU
    rw [w492985, sub_zero] at t
    refine max_le ?_ (max_le ?_ w728376)
    · calc w (w403562 D δ (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3))
          = w ((w403562 D δ (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3) -
                w403562 D δ (-v 0 / v 1) (-v 1 / v 3)) +
              w403562 D δ (-v 0 / v 1) (-v 1 / v 3)) := by rw [sub_add_cancel]
        _ ≤ max _ _ := w.map_add _ _
        _ ≤ M := max_le (t.trans w728376) w139506
    · rw [w081913 D _ _ hA hU]
      exact (w.map_add _ _).trans (max_le w571516 w728376)
  have w122819 : size D w δ (-v 1 / v 3) (-v 1 / v 3) ≤ M := by
    unfold size
    rw [w492985, map_zero]
    exact max_le zero_le (max_le w728376 w728376)
  have T1 := (hl (-1) (-v 1 / v 3) (-v 0 / v 1 * (-v 1 / v 3)) (neg_ne_zero.2 one_ne_zero) hU hAU).1
  have w074002 := (hl (-v 0 / v 1) (-v 1 / v 3) (-v 1 / v 3) hA hU hU).1
  have w801880 := (hl 1 (-v 1 / v 3) 1 one_ne_zero hU one_ne_zero).2
  have mono : ∀ a : Γ, a ≤ M → w 2 * a ^ 2 ≤ w 2 * M ^ 2 :=
    fun a ha => mul_le_mul_right (pow_le_pow_left' ha 2) _
  have he1 : v357555 D δ q v =
      (v489398 D δ q (-1 * (-v 0 / v 1 * (-v 1 / v 3))) (-v 1 / v 3) - v489398 D δ q (-1) (-v 1 / v 3) -
          v489398 D δ q (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3)) +
        (v489398 D δ q (-v 0 / v 1 * (-v 1 / v 3)) (-v 1 / v 3) -
          v489398 D δ q (-v 0 / v 1) (-v 1 / v 3) -
          v489398 D δ q (-v 1 / v 3) (-v 1 / v 3)) +
        (v489398 D δ q (-1) (-v 1 / v 3) - v407895 D (-v 1 / v 3) ^ 2) +
        (v489398 D δ q (-v 1 / v 3) (-v 1 / v 3) - v407895 D (-v 1 / v 3) ^ 2) := by
    unfold v357555
    rw [eA, eB, w930814 D δ q (-v 1 / v 3) (-1 * (-v 0 / v 1 * (-v 1 / v 3))),
      w930814 D δ q (-v 1 / v 3) (-v 0 / v 1)]
    ring
  have he : w (v357555 D δ q v) ≤ w 2 * M ^ 2 := by
    rw [he1]
    exact w151964 w _ _ _ _ _ (T1.trans (mono _ (max_le hs1 w874173)))
      (w074002.trans (mono _ (max_le w344415 w122819))) (w801880.1.trans (mono _ w728376)) (w801880.2.1.trans (mono _ w728376))
  have hρ : w (-v 0 / v 1 * (-v 1 / v 3)) = w (v 0) / w (v 3) := by
    rw [map_mul, map_div₀, map_div₀, Valuation.map_neg, Valuation.map_neg, w254759,
      div_self ((Valuation.ne_zero_iff w).2 h1), one_mul]
  rw [Valuation.map_mul w (-v 0 / v 1 * (-v 1 / v 3)), hρ]
  unfold P
  rw [← hM]
  calc w (v 0) / w (v 3) * w (v357555 D δ q v) ≤ w (v 0) / w (v 3) * (w 2 * M ^ 2) :=
        mul_le_mul_right he _
    _ = w 2 * (w (v 0) / w (v 3) * M ^ 2) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_right (le_max_right _ _) _

theorem w933466 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : v407895 D (-g) = v407895 D g := by
  simp [v407895, neg_div_neg_eq]

theorem w514372 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : v090508 2 w δ) (g h : F) (hg : g ≠ 0)
    (hh : h ≠ 0) :
    w (w403562 D δ (-g) (-h)) ≤ max (w (w403562 D δ g h)) (max (w (v407895 D g)) (w (v407895 D h))) := by
  obtain ⟨hJs, -, -, w112085⟩ := w152822 D w δ h2 hap
  have e1 := hJs g (-h) hg (neg_ne_zero.2 hh)
  have e2 := hJs h g hh hg
  rw [w933466] at e1
  have hsplit : w403562 D δ (-g) (-h) = (w403562 D δ (-g) (-h) - w403562 D δ g (-h))
      + (-(w403562 D δ (-h) g - w403562 D δ h g)) + w403562 D δ g h := by
    linear_combination w112085 g (-h) - w112085 g h
  rw [hsplit]
  refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le ?_ ?_)) (le_max_left _ _))
  · exact e1.trans ((le_max_right _ _).trans (le_max_right _ _))
  · rw [Valuation.map_neg]
    exact e2.trans ((le_max_left _ _).trans (le_max_right _ _))

theorem w490011 (hL : v602443) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (w573381 : w897359 D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) (hq : w702175 w δ q)
    (w254759 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (w214862 : w (v 0) < w (v 3)) :
    w (v044035 D v) ≤ w 2 * P D w δ v ∧ w (-v 1 / v 3 * e2 D δ q v / (-v 0 / v 1)) ≤ w 2 * P D w δ v := by
  have w713276 := w573381.ne
  have hv1 : v 1 ≠ 0 := w713276 1
  have w860464 : v 1 / v 3 ≠ 0 := div_ne_zero (w713276 1) (w713276 3)
  have w918091 : v 0 / v 1 ≠ 0 := div_ne_zero (w713276 0) (w713276 1)
  have hw1 : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (w713276 1)
  have hU : w (-v 1 / v 3) = w (v 0) / w (v 3) := by rw [map_div₀, Valuation.map_neg, ← w254759]
  have hA1 : w (v 0 / v 1) = 1 := by rw [map_div₀, w254759, div_self hw1]
  have hA : w (-v 0 / v 1) = 1 := by rw [neg_div, Valuation.map_neg, hA1]
  have hunit := w385092 w v w573381.eq (w713276 3) h23
  have w799076 : P D w δ v = max (w (v407895 D (v 1 / v 3)) *
      max (w (v 0) / w (v 3) * w (v407895 D (v 1 / v 3))) (w (v407895 D (v 0 / v 1))))
      (w (v 0) / w (v 3) * max (w (w403562 D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (v407895 D (v 0 / v 1))) (w (v407895 D (v 1 / v 3)))) ^ 2) := rfl
  constructor
  · unfold v044035
    rw [map_mul, map_mul, mul_assoc]
    refine mul_le_mul_right ?_ _
    have hx : w (-v 1 / v 3 * v407895 D (v 1 / v 3)) = w (v 0) / w (v 3) * w (v407895 D (v 1 / v 3)) := by
      rw [map_mul, hU]
    have hy : w ((1 + (v 0 + v 1) / v 3) * v407895 D (v 0 / v 1)) = w (v407895 D (v 0 / v 1)) := by
      rw [map_mul, hunit, one_mul]
    have hsub : w (-v 1 / v 3 * v407895 D (v 1 / v 3) - (1 + (v 0 + v 1) / v 3) * v407895 D (v 0 / v 1)) ≤
        max (w (v 0) / w (v 3) * w (v407895 D (v 1 / v 3))) (w (v407895 D (v 0 / v 1))) :=
      (w.map_sub _ _).trans (le_of_eq (by rw [hx, hy]))
    refine (mul_le_mul_right hsub _).trans ?_
    rw [w799076]
    exact le_max_left _ _
  · have hg : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (w713276 1)) (w713276 3)
    have hh : -(v 0 + v 1) / v 1 ≠ 0 :=
      div_ne_zero (neg_ne_zero.2 (w573381.off 0 1 (by decide))) (w713276 1)
    have w313712 : 1 + -(v 0 + v 1) / v 1 = -(v 0 / v 1) := by
      field_simp
      ring
    have w003360 : w (-(v 0 + v 1) / v 1) ≤ 1 := by
      rw [show -(v 0 + v 1) / v 1 = -(v 0 / v 1) - 1 by field_simp; ring]
      refine (w.map_sub _ _).trans (max_le ?_ ?_)
      · rw [Valuation.map_neg, hA1]
      · rw [map_one]
    have hS := (hL K F D v w573381 w δ q h2 hap hq (-v 1 / v 3) (-(v 0 + v 1) / v 1) (-v 1 / v 3)
      hg hh hg).2.2.2 w003360 (by rw [w313712, Valuation.map_neg, hA1])
    have hS' : w (e2 D δ q v) ≤ w 2 * max (w (w403562 D δ (-v 1 / v 3) (1 + -(v 0 + v 1) / v 1)))
        (w (v407895 D (-v 1 / v 3))) * w (v407895 D (-v 1 / v 3)) := hS
    rw [w313712, neg_div, w933466] at hS'
    have w513829 := w514372 D w δ h2 hap (v 1 / v 3) (v 0 / v 1) w860464 w918091
    have w107972 : w (-v 1 / v 3 * e2 D δ q v / (-v 0 / v 1)) =
        w (v 0) / w (v 3) * w (e2 D δ q v) := by
      rw [map_div₀, map_mul, hU, hA, div_one]
    have hM1 : max (w (w403562 D δ (-(v 1 / v 3)) (-(v 0 / v 1)))) (w (v407895 D (v 1 / v 3))) ≤
        max (w (w403562 D δ (v 1 / v 3) (v 0 / v 1)))
          (max (w (v407895 D (v 0 / v 1))) (w (v407895 D (v 1 / v 3)))) :=
      max_le (w513829.trans (max_le (le_max_left _ _)
        (max_le ((le_max_right _ _).trans (le_max_right _ _))
          ((le_max_left _ _).trans (le_max_right _ _)))))
        ((le_max_right _ _).trans (le_max_right _ _))
    have hM2 : w (v407895 D (v 1 / v 3)) ≤
        max (w (w403562 D δ (v 1 / v 3) (v 0 / v 1)))
          (max (w (v407895 D (v 0 / v 1))) (w (v407895 D (v 1 / v 3)))) :=
      (le_max_right _ _).trans (le_max_right _ _)
    rw [w107972, w799076]
    refine (mul_le_mul_right (hS'.trans (mul_le_mul' (mul_le_mul_right hM1 _) hM2)) _).trans ?_
    refine le_of_eq_of_le ?_ (mul_le_mul_right (le_max_right _ _) _)
    rw [sq]
    ac_rfl

theorem w262719 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (g h : F) : v489398 D δ q g h = v489398 D δ q h g := by
  unfold v489398 w403562 symbol
  ring

theorem w142789 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : v407895 D (-g) = v407895 D g := by
  unfold v407895
  rw [map_neg, neg_div_neg_eq]

theorem w955105 {F : Type} [Field F] (w : Valuation F Γ) (a b : F) :
    w a ≤ max (w (a - b)) (w b) := by
  simpa using w.map_add (a - b) b

theorem w372321 (a b c X : Γ) (hb : a * b ≤ X) (hc : a * c ≤ X) :
    a * max b c ≤ X := by
  rcases max_choice b c with e | e <;> rw [e] <;> assumption

theorem w971631 (hL : v602443) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (v : Fin 4 → F) (w573381 : w897359 D v)
    (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1) (hap : v090508 2 w δ) (hq : w702175 w δ q)
    (g U : F) (hg : g ≠ 0) (hU : U ≠ 0) :
    w (v489398 D δ q U (g * U) - v489398 D δ q U g - v407895 D U ^ 2) ≤
      w 2 * max (size D w δ g U) (w (v407895 D U)) ^ 2 := by
  obtain ⟨c1, -, w915672, -⟩ := hL K F D v w573381 w δ q h2 hap hq g U U hg hU hU
  have w492985 : size D w δ U U = w (v407895 D U) := by
    simp only [size, w403562, symbol, sub_self, zero_div, map_zero, max_self]
    exact max_eq_right zero_le
  rw [w492985] at c1
  have e : v489398 D δ q U (g * U) - v489398 D δ q U g - v407895 D U ^ 2 =
      (v489398 D δ q (g * U) U - v489398 D δ q g U - v489398 D δ q U U) +
        (v489398 D δ q U U - v407895 D U ^ 2) := by
    rw [w262719 D δ q U (g * U), w262719 D δ q U g]
    ring
  rw [e]
  refine (Valuation.map_add w _ _).trans (max_le c1 (w915672.trans ?_))
  gcongr
  exact le_max_right _ _

theorem w357243 (hL : v602443) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (w573381 : w897359 D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) (hq : w702175 w δ q)
    (w254759 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (w214862 : w (v 0) < w (v 3)) :
    w ((-(v 0 + v 1) / v 1) ^ 2 * (-v 1 / v 3) * w694113 D δ q v / (-v 0 / v 1)) ≤ w 2 * P D w δ v := by
  have n0 := w573381.ne 0
  have n1 := w573381.ne 1
  have w074350 := w573381.ne 3
  have w334632 : v 0 + v 1 ≠ 0 := w573381.off 0 1 (by decide)
  obtain ⟨w585370, -, w710860, w507425⟩ := w152822 D w δ h2 hap
  have hb : (v 0 + v 1) / v 3 = (-(v 0 + v 1) / v 1) * (-v 1 / v 3) := by
    field_simp
  have hA1 : 1 + -(v 0 + v 1) / v 1 = -v 0 / v 1 := by
    field_simp
    ring
  have w147219 : -(v 0 + v 1) / v 1 = -v 0 / v 1 - 1 := by
    field_simp
    ring
  have w902915 : -(v 0 + v 1) / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 w334632) n1
  have n746359 : -v 0 / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 n0) n1
  have w535036 : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n1) w074350
  have w002111 : v 0 / v 1 ≠ 0 := div_ne_zero n0 n1
  have w861260 : v 1 / v 3 ≠ 0 := div_ne_zero n1 w074350
  have w247127 : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 n1
  have w362677 : w (-v 0 / v 1) = 1 := by
    rw [map_div₀, Valuation.map_neg, w254759, div_self w247127]
  have w708880 : w (-v 1 / v 3) = w (v 0) / w (v 3) := by
    rw [map_div₀, Valuation.map_neg, w254759]
  have w132972 : w (-(v 0 + v 1) / v 1) ≤ 1 := by
    rw [w147219]
    refine (Valuation.map_sub w _ _).trans ?_
    rw [w362677, map_one, max_self]
  have w879495 : v407895 D (-v 1 / v 3) = v407895 D (v 1 / v 3) := by
    rw [neg_div, w142789]
  have w948308 : v407895 D (-v 0 / v 1) = v407895 D (v 0 / v 1) := by
    rw [neg_div, w142789]
  have w977832 : w (w403562 D δ (-v 0 / v 1) (-v 1 / v 3)) ≤ max (w (w403562 D δ (v 1 / v 3) (v 0 / v 1)))
      (max (w (v407895 D (v 0 / v 1))) (w (v407895 D (v 1 / v 3)))) := by
    rw [w507425, Valuation.map_neg, neg_div, neg_div]
    have a1 := w585370 (v 1 / v 3) (-(v 0 / v 1)) w861260 (neg_ne_zero.2 w002111)
    have a2 := w585370 (v 0 / v 1) (v 1 / v 3) w002111 w861260
    rw [w142789] at a1
    have w747348 : w (w403562 D δ (v 1 / v 3) (-(v 0 / v 1))) = w (w403562 D δ (-(v 0 / v 1)) (v 1 / v 3)) := by
      rw [w507425, Valuation.map_neg]
    have w583709 : w (w403562 D δ (v 0 / v 1) (v 1 / v 3)) = w (w403562 D δ (v 1 / v 3) (v 0 / v 1)) := by
      rw [w507425, Valuation.map_neg]
    refine (w955105 w _ (w403562 D δ (v 1 / v 3) (-(v 0 / v 1)))).trans (max_le ?_ ?_)
    · exact a1.trans (le_max_of_le_right (le_max_left _ _))
    · rw [w747348]
      refine (w955105 w _ (w403562 D δ (v 0 / v 1) (v 1 / v 3))).trans (max_le ?_ ?_)
      · exact a2.trans (le_max_of_le_right (le_max_right _ _))
      · rw [w583709]
        exact le_max_left _ _
  have w435535 : w (-(v 0 + v 1) / v 1) * w (v407895 D (-v 1 / v 3)) ≤
      max (w (w403562 D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (v407895 D (v 0 / v 1))) (w (v407895 D (v 1 / v 3)))) := by
    rw [w879495]
    exact (mul_le_of_le_one_left' w132972).trans (le_max_of_le_right (le_max_right _ _))
  have w202795 : w (-(v 0 + v 1) / v 1) * w (v407895 D (-(v 0 + v 1) / v 1)) ≤
      max (w (w403562 D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (v407895 D (v 0 / v 1))) (w (v407895 D (v 1 / v 3)))) := by
    have e : -(v 0 + v 1) / v 1 * v407895 D (-(v 0 + v 1) / v 1) = -v 0 / v 1 * v407895 D (-v 0 / v 1) := by
      unfold v407895
      rw [mul_div_cancel₀ _ w902915, mul_div_cancel₀ _ n746359, w147219, map_sub, Derivation.map_one_eq_zero,
        sub_zero]
    rw [← map_mul, e, map_mul, w362677, one_mul, w948308]
    exact le_max_of_le_right (le_max_left _ _)
  have w766485 : w (-(v 0 + v 1) / v 1) * w (w403562 D δ (-(v 0 + v 1) / v 1) (-v 1 / v 3)) ≤
      max (w (w403562 D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (v407895 D (v 0 / v 1))) (w (v407895 D (v 1 / v 3)))) := by
    have t := w710860 (-(v 0 + v 1) / v 1) (-v 1 / v 3) w902915 (by rw [hA1]; exact n746359) w535036 w132972
    rw [hA1, w879495] at t
    rw [← map_mul]
    refine (w955105 w _ (-v 0 / v 1 * w403562 D δ (-v 0 / v 1) (-v 1 / v 3))).trans
      (max_le ?_ ?_)
    · rw [← Valuation.map_neg, neg_sub]
      exact t.trans (le_max_of_le_right (le_max_right _ _))
    · rw [map_mul, w362677, one_mul]
      exact w977832
  have w818866 : w (-(v 0 + v 1) / v 1) * max (size D w δ (-(v 0 + v 1) / v 1) (-v 1 / v 3))
      (w (v407895 D (-v 1 / v 3))) ≤
      max (w (w403562 D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (v407895 D (v 0 / v 1))) (w (v407895 D (v 1 / v 3)))) := by
    refine w372321 _ _ _ _ ?_ w435535
    exact w372321 _ _ _ _ w766485 (w372321 _ _ _ _ w202795 w435535)
  have E := w971631 hL D v w573381 w δ q h2 hap hq _ _ w902915 w535036
  unfold w694113
  rw [hb, map_div₀, w362677, div_one, map_mul, map_mul, map_pow, w708880]
  calc w (-(v 0 + v 1) / v 1) ^ 2 * (w (v 0) / w (v 3)) *
        w (v489398 D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1 * (-v 1 / v 3)) -
          v489398 D δ q (-v 1 / v 3) (-(v 0 + v 1) / v 1) - v407895 D (-v 1 / v 3) ^ 2)
      ≤ w (-(v 0 + v 1) / v 1) ^ 2 * (w (v 0) / w (v 3)) *
        (w 2 * max (size D w δ (-(v 0 + v 1) / v 1) (-v 1 / v 3)) (w (v407895 D (-v 1 / v 3))) ^ 2) := by
        gcongr
    _ = w 2 * (w (v 0) / w (v 3) * (w (-(v 0 + v 1) / v 1) *
        max (size D w δ (-(v 0 + v 1) / v 1) (-v 1 / v 3)) (w (v407895 D (-v 1 / v 3)))) ^ 2) := by
        rw [mul_pow]
        ac_rfl
    _ ≤ w 2 * (w (v 0) / w (v 3) * max (w (w403562 D δ (v 1 / v 3) (v 0 / v 1)))
        (max (w (v407895 D (v 0 / v 1))) (w (v407895 D (v 1 / v 3)))) ^ 2) := by
        gcongr
    _ ≤ w 2 * P D w δ v := by
        gcongr
        exact le_max_right _ _

theorem w204203 {F : Type} [Field F] (w : Valuation F Γ) (a c : F) :
    w a ≤ max (w c) (w (a - c)) := by
  have := w.map_add c (a - c)
  rwa [add_sub_cancel] at this

theorem w773253 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : v407895 D (-g) = v407895 D g := by
  simp only [v407895, map_neg, neg_div_neg_eq]

theorem w876415 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g g' : F) (hg : g ≠ 0) (hg' : g' ≠ 0) : v407895 D (g * g') = v407895 D g + v407895 D g' := by
  simp only [v407895, Derivation.leibniz, smul_eq_mul]
  field_simp
  ring

theorem w238287 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) (h4 : ∀ g h : F, w403562 D δ g h = -w403562 D δ h g) : w403562 D δ g g = 0 := by
  by_cases h : (2 : F) = 0
  · simp [w403562, h]
  · have e := h4 g g
    have : 2 * w403562 D δ g g = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left h

theorem w795508 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : v090508 2 w δ) (x y : F) (hx : x ≠ 0)
    (hy : y ≠ 0) (hy1 : -y - 1 ≠ 0) (hwy : w y = 1) :
    w (-y - 1) * size D w δ (-x) ((-y - 1) * -x) ≤
      max (w (w403562 D δ x y)) (max (w (v407895 D y)) (w (v407895 D x))) := by
  obtain ⟨w585370, w153466, w710860, w507425⟩ := w152822 D w δ h2 hap
  have hU : -x ≠ 0 := neg_ne_zero.2 hx
  have hA : -y ≠ 0 := neg_ne_zero.2 hy
  have w420040 : w (-y - 1) ≤ 1 := by
    refine (w.map_sub _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_neg, hwy]
    · rw [w.map_one]
  set M := max (w (w403562 D δ x y)) (max (w (v407895 D y)) (w (v407895 D x))) with hM
  have w441057 : w (v407895 D (-x)) ≤ M := by
    rw [w773253]; exact le_max_of_le_right (le_max_right _ _)
  have w929975 : w (v407895 D (-y)) ≤ M := by
    rw [w773253]; exact le_max_of_le_right (le_max_left _ _)
  have hcU : w (-y - 1) * w (v407895 D (-x)) ≤ M := (mul_le_of_le_one_left' w420040).trans w441057
  have w721339 : w (w403562 D δ (-y) (-x)) ≤ M := by
    have e1 : w403562 D δ (-y) (-x) = -w403562 D δ (-x) (-y) := w507425 _ _
    have w456038 := w585370 x (-y) hx hA
    have w475049 := w585370 y x hy hx
    have e2 : w403562 D δ x (-y) = -w403562 D δ (-y) x := w507425 _ _
    have w694113 : w403562 D δ y x = -w403562 D δ x y := w507425 _ _
    rw [e1, Valuation.map_neg]
    refine (w204203 w _ (w403562 D δ x (-y))).trans (max_le ?_ (w456038.trans w929975))
    rw [e2, Valuation.map_neg]
    refine (w204203 w _ (w403562 D δ y x)).trans (max_le ?_ (w475049.trans ?_))
    · rw [w694113, Valuation.map_neg]; exact le_max_left _ _
    · exact le_max_of_le_right (le_max_right _ _)
  have sh : w ((-y - 1) * w403562 D δ (-y - 1) (-x)) ≤ M := by
    have k := w710860 (-y - 1) (-x) hy1 (by rw [show 1 + (-y - 1) = -y by ring]; exact hA) hU w420040
    rw [show 1 + (-y - 1) = -y by ring] at k
    refine (w204203 w _ (-y * w403562 D δ (-y) (-x))).trans (max_le ?_ ?_)
    · rw [w.map_mul, Valuation.map_neg, hwy, one_mul]; exact w721339
    · rw [Valuation.map_sub_swap]; exact k.trans w441057
  have hj : w (-y - 1) * w (w403562 D δ (-x) ((-y - 1) * -x)) ≤ M := by
    rw [← w.map_mul, w507425, mul_neg, Valuation.map_neg]
    have k := w153466 (-y - 1) (-x) (-x) hy1 hU hU
    rw [w238287 D δ (-x) w507425, sub_zero] at k
    refine (w204203 w _ ((-y - 1) * w403562 D δ (-y - 1) (-x))).trans (max_le sh ?_)
    rw [← mul_sub, w.map_mul]
    exact (mul_le_mul' le_rfl k).trans hcU
  have hb : w (-y - 1) * w (v407895 D ((-y - 1) * -x)) ≤ M := by
    rw [← w.map_mul, w876415 D _ _ hy1 hU, mul_add]
    refine w.map_add_le ?_ (by rw [w.map_mul]; exact hcU)
    have e : (-y - 1) * v407895 D (-y - 1) = -y * v407895 D (-y) := by
      simp only [v407895, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
      field_simp
    rw [e, w.map_mul, Valuation.map_neg, hwy, one_mul]
    exact w929975
  unfold size
  rw [mul_max, mul_max]
  exact max_le hj (max_le hcU hb)

theorem w132165 (hA : w851393) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (w573381 : w897359 D v) (S : v895175 2 K F D) (q0 : F → F) (q : S.Dir → F → F)
    (hB : ∃ t, w198150 S t) (w190203 : w702175 S.w579066 S.δ0 q0) (hq : ∀ d, w702175 (S.w d) (S.δ d) (q d)) (d : S.Dir)
    (w254759 : S.w579066 (v 0) = S.w579066 (v 1)) (h23 : S.w579066 (v 2) = S.w579066 (v 3)) (w214862 : S.w579066 (v 0) < S.w579066 (v 3)) :
    S.w579066 (v 3 * (w057948 D S.δ0 q0 v / v 0 - w057948 D (S.δ d) (q d) v / v 0)) ≤ S.w579066 2 * P D S.w579066 S.δ0 v := by
  have n0 := w573381.ne 0
  have n1 := w573381.ne 1
  have w074350 := w573381.ne 3
  have w334632 : v 0 + v 1 ≠ 0 := w573381.off 0 1 (by decide)
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have hap : v090508 2 S.w579066 S.δ0 := S.w121116
  have w416294 : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 n1) w074350
  have w055743 : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero w334632 w074350
  have huniq := hA.2.2.2 K F D v w573381 S q0 q hB w190203 hq d (-v 1 / v 3) ((v 0 + v 1) / v 3) w416294 w055743
  have hunit : S.w579066 (1 + (v 0 + v 1) / v 3) = 1 := w385092 S.w579066 v w573381.eq w074350 h23
  have e1 : v 3 * (w057948 D S.δ0 q0 v / v 0 - w057948 D (S.δ d) (q d) v / v 0) =
      v 3 / v 0 * ((v 0 + v 1) / v 3) ^ 2 *
        (v489398 D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3) -
          v489398 D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3)) / (1 + (v 0 + v 1) / v 3) ^ 2 := by
    simp only [w057948]
    ring
  have e2 : v 3 / v 0 * ((v 0 + v 1) / v 3) ^ 2 =
      v 1 / v 0 * (v 1 / v 3) * (-(v 0 + v 1) / v 1) ^ 2 := by
    field_simp
  have hy : v 0 / v 1 ≠ 0 := div_ne_zero n0 n1
  have hx : v 1 / v 3 ≠ 0 := div_ne_zero n1 w074350
  have w766643 : -(v 0 + v 1) / v 1 = -(v 0 / v 1) - 1 := by field_simp; ring
  have w094317 : -v 1 / v 3 = -(v 1 / v 3) := neg_div _ _
  have w779527 : (v 0 + v 1) / v 3 = (-(v 0 / v 1) - 1) * -(v 1 / v 3) := by field_simp; ring
  have hy1 : -(v 0 / v 1) - 1 ≠ 0 := by rw [← w766643]; exact div_ne_zero (neg_ne_zero.2 w334632) n1
  have hwy : S.w579066 (v 0 / v 1) = 1 := by
    rw [map_div₀, w254759, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have w240261 := w795508 D S.w579066 S.δ0 h2 hap (v 1 / v 3) (v 0 / v 1) hx hy hy1 hwy
  rw [← w779527, ← w766643, ← w094317] at w240261
  rw [e1, e2, map_div₀, map_pow, hunit, one_pow, div_one, map_mul, map_mul, map_mul, map_pow]
  have r1 : S.w579066 (v 1 / v 0) = 1 := by
    rw [map_div₀, w254759, div_self ((Valuation.ne_zero_iff _).2 n1)]
  have r2 : S.w579066 (v 1 / v 3) = S.w579066 (v 0) / S.w579066 (v 3) := by rw [map_div₀, w254759]
  rw [r1, r2, one_mul, Valuation.map_sub_swap]
  set M := max (S.w579066 (w403562 D S.δ0 (v 1 / v 3) (v 0 / v 1)))
    (max (S.w579066 (v407895 D (v 0 / v 1))) (S.w579066 (v407895 D (v 1 / v 3)))) with hM
  set ρ := S.w579066 (v 0) / S.w579066 (v 3)
  set hw := S.w579066 (-(v 0 + v 1) / v 1)
  set sz := size D S.w579066 S.δ0 (-v 1 / v 3) ((v 0 + v 1) / v 3)
  calc ρ * hw ^ 2 * S.w579066 (v489398 D (S.δ d) (q d) (-v 1 / v 3) ((v 0 + v 1) / v 3) -
          v489398 D S.δ0 q0 (-v 1 / v 3) ((v 0 + v 1) / v 3))
      ≤ ρ * hw ^ 2 * (S.w579066 2 * sz ^ 2) := mul_le_mul' le_rfl huniq
    _ = S.w579066 2 * (ρ * (hw * sz) * (hw * sz)) := by rw [sq, sq]; ac_rfl
    _ ≤ S.w579066 2 * (ρ * M * M) := mul_le_mul' le_rfl (mul_le_mul' (mul_le_mul' le_rfl w240261) w240261)
    _ = S.w579066 2 * (ρ * M ^ 2) := by rw [sq, mul_assoc]
    _ ≤ S.w579066 2 * P D S.w579066 S.δ0 v := mul_le_mul' le_rfl (le_max_right _ _)

theorem w226860 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : v407895 D (-x) = v407895 D x := by
  unfold v407895
  rw [map_neg, neg_div_neg_eq]

theorem w947307 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    v407895 D (x * y) = v407895 D x + v407895 D y := by
  unfold v407895
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem w972209 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : w403562 D δ g g = 0 := by
  simp [w403562, symbol]

theorem w930007 (a b c : Γ) : a * max b c = max (a * b) (a * c) := by
  rcases le_total b c with h | h
  · rw [max_eq_right h, max_eq_right (mul_le_mul_right h a)]
  · rw [max_eq_left h, max_eq_left (mul_le_mul_right h a)]

theorem w680939 (a b : Γ) : max a b ^ 2 = max (a ^ 2) (b ^ 2) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left' h 2)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left' h 2)]

theorem w962044 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : v090508 2 w δ) (w586492 g1 : F)
    (hg0 : w586492 ≠ 0) (hg1 : g1 ≠ 0) :
    w (w403562 D δ g1 w586492) ≤
      max (w (w403562 D δ (-g1) (-(w586492 * g1)))) (max (w (v407895 D w586492)) (w (v407895 D g1))) := by
  obtain ⟨hJ1, hJ2, -, w984489⟩ := w152822 D w δ h2 hap
  have hP : w586492 * g1 ≠ 0 := mul_ne_zero hg0 hg1
  have w041106 : -(w586492 * g1) ≠ 0 := neg_ne_zero.2 hP
  have hW : w (v407895 D (-(w586492 * g1))) ≤ max (w (v407895 D w586492)) (w (v407895 D g1)) := by
    rw [w226860, w947307 D _ _ hg0 hg1]
    exact w.map_add _ _
  have e : w403562 D δ g1 w586492 = w403562 D δ (-g1) (-(w586492 * g1)) -
      (w403562 D δ (-g1) (-(w586492 * g1)) - w403562 D δ g1 (-(w586492 * g1))) +
      (w403562 D δ (-(w586492 * g1)) g1 - w403562 D δ (w586492 * g1) g1) +
      (w403562 D δ (w586492 * g1) g1 - w403562 D δ w586492 g1 - w403562 D δ g1 g1) := by
    rw [w984489 g1 w586492, w984489 (-(w586492 * g1)) g1, w972209]
    ring
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_sub_le (le_max_left _ _) ?_) ?_) ?_
  · exact le_max_of_le_right ((hJ1 g1 _ hg1 w041106).trans hW)
  · exact le_max_of_le_right ((hJ1 _ g1 hP hg1).trans (le_max_right _ _))
  · exact le_max_of_le_right ((hJ2 w586492 g1 g1 hg0 hg1 hg1).trans (le_max_right _ _))

theorem w559934 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hq : w702175 w δ q) (U W : F) (M : Γ)
    (w728376 : w (v407895 D U) ≤ M) (w550440 : w (v407895 D W) ≤ M) :
    w (w403562 D δ U W) ^ 2 ≤ max (w (v489398 D δ q U W)) (M ^ 2) := by
  have hb : ∀ g : F, w (q g / g ^ 2) ≤ 1 := by
    intro g
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ (hq.bound g) zero_le
  have e : w403562 D δ U W ^ 2 = v489398 D δ q U W -
      (q U / U ^ 2 * v407895 D W ^ 2 + q W / W ^ 2 * v407895 D U ^ 2 + v407895 D U * v407895 D W) := by
    unfold v489398
    ring
  rw [← map_pow, e]
  refine (w.map_sub _ _).trans (max_le_max le_rfl ?_)
  refine w.map_add_le (w.map_add_le ?_ ?_) ?_
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * M ^ 2 := mul_le_mul' (hb U) (pow_le_pow_left' w550440 2)
      _ = M ^ 2 := one_mul _
  · rw [map_mul, map_pow]
    calc _ ≤ 1 * M ^ 2 := mul_le_mul' (hb W) (pow_le_pow_left' w728376 2)
      _ = M ^ 2 := one_mul _
  · rw [map_mul, pow_two]
    exact mul_le_mul' w728376 w550440

theorem w695784 (w441057 w929975 w246706 ρ w721339 t f X : Γ) (w257781 : w721339 ≤ max t (max w929975 w441057))
    (hsq : t ^ 2 ≤ max f (max w929975 w441057 ^ 2)) (hf : ρ * f ≤ max X (w441057 * max w929975 w246706)) :
    max (w441057 * max (ρ * w441057) w929975) (ρ * max w721339 (max w929975 w441057) ^ 2) ≤
      max (max (w441057 * w929975) (w441057 * w246706)) (max (ρ * max w929975 w441057 ^ 2) X) := by
  have hM : ρ * max w929975 w441057 ^ 2 ≤ max (max (w441057 * w929975) (w441057 * w246706)) (max (ρ * max w929975 w441057 ^ 2) X) :=
    le_max_of_le_right (le_max_left _ _)
  have hF : ρ * f ≤ max (max (w441057 * w929975) (w441057 * w246706)) (max (ρ * max w929975 w441057 ^ 2) X) := by
    refine hf.trans (max_le (le_max_of_le_right (le_max_right _ _)) ?_)
    rw [w930007]
    exact le_max_left _ _
  apply max_le
  · rw [w930007]
    apply max_le
    · rw [mul_left_comm, ← pow_two]
      exact (mul_le_mul_right (pow_le_pow_left' (le_max_right _ _) 2) ρ).trans hM
    · exact le_max_of_le_left (le_max_left _ _)
  · have h1 : max w721339 (max w929975 w441057) ^ 2 ≤ max f (max w929975 w441057 ^ 2) := by
      refine (pow_le_pow_left' (max_le w257781 (le_max_right _ _)) 2).trans ?_
      rw [w680939]
      exact max_le hsq (le_max_right _ _)
    refine (mul_le_mul_right h1 ρ).trans ?_
    rw [w930007]
    exact max_le hF hM

theorem w787293 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (w573381 : w897359 D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) (hq : w702175 w δ q)
    (h23 : w (v 2) = w (v 3)) : P D w δ v ≤ B D w δ q v := by
  have w713276 := w573381.ne
  have h0 := w713276 0
  have h1 := w713276 1
  have h2n := w713276 2
  have h3 := w713276 3
  have hg0 : v 0 / v 1 ≠ 0 := div_ne_zero h0 h1
  have hg1 : v 1 / v 3 ≠ 0 := div_ne_zero h1 h3
  have w179694 : -v 0 / v 3 = -(v 0 / v 1 * (v 1 / v 3)) := by field_simp
  have w494636 : -v 1 / v 3 = -(v 1 / v 3) := neg_div _ _
  have w502788 : v674267 D δ q (v ∘ Equiv.swap 0 2) =
      v489398 D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) := by
    simp only [v674267, Function.comp, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (show (1 : Fin 4) ≠ 0 by decide)
        (show (1 : Fin 4) ≠ 2 by decide),
      Equiv.swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
        (show (3 : Fin 4) ≠ 2 by decide)]
    rw [w494636, w179694]
  have hW : w (v407895 D (-(v 0 / v 1 * (v 1 / v 3)))) ≤
      max (w (v407895 D (v 0 / v 1))) (w (v407895 D (v 1 / v 3))) := by
    rw [w226860, w947307 D _ _ hg0 hg1]
    exact w.map_add _ _
  have w728376 : w (v407895 D (-(v 1 / v 3))) ≤ max (w (v407895 D (v 0 / v 1))) (w (v407895 D (v 1 / v 3))) := by
    rw [w226860]
    exact le_max_right _ _
  have w257781 := w962044 D w δ h2 hap _ _ hg0 hg1
  have hsq := w559934 D w δ q hq _ _ _ w728376 hW
  have hE : v 3 * w209888 D δ q v =
      v 0 / v 3 * v489398 D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) * (v 3 / v 2) ^ 2 +
        v407895 D (v 1 / v 3) * w868153 D v * (v 3 / v 2) := by
    unfold w209888
    rw [w502788]
    field_simp
  have h32 : w (v 3 / v 2) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 h3)]
  have w152636 : w (w868153 D v) ≤ max (w (v407895 D (v 0 / v 1))) (w (v407895 D (v 2 / v 3))) := by
    unfold w868153
    exact w.map_add _ _
  have hf : w (v 0) / w (v 3) * w (v489398 D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3)))) ≤
      max (w (v 3 * w209888 D δ q v))
        (w (v407895 D (v 1 / v 3)) * max (w (v407895 D (v 0 / v 1))) (w (v407895 D (v 2 / v 3)))) := by
    have e2 : v 0 / v 3 * v489398 D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) * (v 3 / v 2) ^ 2 =
        v 3 * w209888 D δ q v - v407895 D (v 1 / v 3) * w868153 D v * (v 3 / v 2) := by
      rw [hE]
      ring
    rw [← map_div₀]
    calc _ = w (v 0 / v 3 * v489398 D δ q (-(v 1 / v 3)) (-(v 0 / v 1 * (v 1 / v 3))) *
          (v 3 / v 2) ^ 2) := by rw [map_mul, map_mul, map_pow, h32, one_pow, mul_one]
      _ ≤ _ := by
        rw [e2]
        refine (w.map_sub _ _).trans (max_le_max le_rfl ?_)
        rw [map_mul, map_mul, h32, mul_one]
        exact mul_le_mul_right w152636 _
  unfold P B
  exact w695784 _ _ _ _ _ _ _ _ w257781 hsq hf

theorem w982436 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (w573381 : ∀ i, v i ≠ 0)
    (w254759 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (X : F) (w488775 : Γ) (hX : w (v 3 * X) ≤ w 2 * w488775) :
    v885041 w v X ≤ w 2 ^ 49 * ((w (v 0) / w (v 3)) ^ 3 * w488775 ^ 7) ^ 7 := by
  have hx : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (w573381 0)
  have hn : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (w573381 3)
  have key : w ((∏ i, v i) ^ 2 * X ^ 7 / v 0) = (w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7 := by
    simp only [map_mul, map_pow, map_div₀, Fin.prod_univ_four, ← w254759, h23]
    have e1 : (w (v 0) * w (v 0) * w (v 3) * w (v 3)) ^ 2 * w X ^ 7 / w (v 0) =
        w (v 0) ^ 3 * w (v 3) ^ 4 * w X ^ 7 := by
      rw [div_eq_iff hx]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    have e2 : (w (v 0) / w (v 3)) ^ 3 * (w (v 3) * w X) ^ 7 =
        w (v 0) ^ 3 * w (v 3) ^ 4 * w X ^ 7 := by
      rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hn)]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [e1, e2]
  have step : (w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7 ≤
      w 2 ^ 7 * ((w (v 0) / w (v 3)) ^ 3 * w488775 ^ 7) := by
    calc (w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7
        ≤ (w (v 0) / w (v 3)) ^ 3 * (w 2 * w488775) ^ 7 := by gcongr
      _ = w 2 ^ 7 * ((w (v 0) / w (v 3)) ^ 3 * w488775 ^ 7) := by
        rw [mul_pow]; exact mul_left_comm _ _ _
  unfold v885041
  rw [key]
  calc ((w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7) ^ 7
      ≤ (w 2 ^ 7 * ((w (v 0) / w (v 3)) ^ 3 * w488775 ^ 7)) ^ 7 := by gcongr
    _ = w 2 ^ 49 * ((w (v 0) / w (v 3)) ^ 3 * w488775 ^ 7) ^ 7 := by rw [mul_pow, ← pow_mul]

theorem w724945 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (w254759 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (w214862 : w (v 0) < w (v 3)) :
    n746359 w v = w (v 3) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [← w254759, h23, w214862.le]
  · exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3)

theorem w915679 (r x y R : Γ) (hx : (r ^ 3 * x ^ 7) ^ 7 ≤ R)
    (hy : (r ^ 3 * y ^ 7) ^ 7 ≤ R) : (r ^ 3 * max x y ^ 7) ^ 7 ≤ R := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem w921987 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (w573381 : w897359 D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) (hq : w702175 w δ q)
    (w254759 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (w214862 : w (v 0) < w (v 3)) (hz : ¬ w381277 D w v) (w303042 : v885041 w v (w209888 D δ q v) ≤ w492462 D w δ v) :
    ((w (v 0) / w (v 3)) ^ 3 * B D w δ q v ^ 7) ^ 7 ≤ w492462 D w δ v := by
  have hc := w724945 w v w254759 h23 w214862
  have ha : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (w573381.ne 0)
  have hc0 : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (w573381.ne 3)
  have hρ : w (v 0) / w (v 3) ≤ 1 := div_le_one_of_le₀ w214862.le zero_le
  have w974173 : ∀ n : ℕ, (w (v 0) / w (v 3)) ^ n ≤ 1 := fun n => pow_le_one₀ zero_le hρ
  have hep : ∀ i j, pp D w v i j ≤ f670928 D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have w181890 : f670928 D w v ^ 14 ≤ w492462 D w δ v := by
    unfold w492462
    rw [dif_neg hz]
    exact pow_le_pow_left₀ zero_le (le_max_left _ _) 14
  have hsq : ∀ X : Γ, X ≤ f670928 D w v ^ 2 → X ^ 7 ≤ w492462 D w δ v := fun X hX =>
    (pow_le_pow_left₀ zero_le hX 7).trans (by rw [← pow_mul]; exact w181890)
  have w248954 : pp D w v 0 1 = (w (v 0) / w (v 3)) ^ 2 * w (v407895 D (v 0 / v 1)) ^ 7 := by
    unfold pp
    rw [hc]
    simp only [map_mul, map_pow, ← w254759]
    field_simp
  have w210787 : pp D w v 1 3 = w (v 0) / w (v 3) * w (v407895 D (v 1 / v 3)) ^ 7 := by
    unfold pp
    rw [hc]
    simp only [map_mul, map_pow, ← w254759]
    field_simp
  have w959590 : pp D w v 2 3 = w (v407895 D (v 2 / v 3)) ^ 7 := by
    unfold pp
    rw [hc]
    simp only [map_mul, map_pow, h23]
    field_simp
  unfold B
  refine w915679 _ _ _ _ (w915679 _ _ _ _ ?_ ?_)
    (w915679 _ _ _ _ ?_ ?_)
  · apply hsq
    calc _ = pp D w v 1 3 * pp D w v 0 1 := by rw [w210787, w248954]; field_simp
      _ ≤ f670928 D w v * f670928 D w v := mul_le_mul' (hep 1 3) (hep 0 1)
      _ = f670928 D w v ^ 2 := (sq _).symm
  · apply hsq
    calc _ = (w (v 0) / w (v 3)) ^ 2 * (pp D w v 1 3 * pp D w v 2 3) := by
          rw [w210787, w959590]; field_simp
      _ ≤ pp D w v 1 3 * pp D w v 2 3 := mul_le_of_le_one_left zero_le (w974173 2)
      _ ≤ f670928 D w v * f670928 D w v := mul_le_mul' (hep 1 3) (hep 2 3)
      _ = f670928 D w v ^ 2 := (sq _).symm
  · rcases max_choice (w (v407895 D (v 0 / v 1))) (w (v407895 D (v 1 / v 3))) with h | h <;> rw [h] <;>
      apply hsq
    · calc _ = (w (v 0) / w (v 3)) ^ 6 * (pp D w v 0 1 * pp D w v 0 1) := by
            rw [w248954]; field_simp
        _ ≤ pp D w v 0 1 * pp D w v 0 1 := mul_le_of_le_one_left zero_le (w974173 6)
        _ ≤ f670928 D w v * f670928 D w v := mul_le_mul' (hep 0 1) (hep 0 1)
        _ = f670928 D w v ^ 2 := (sq _).symm
    · calc _ = (w (v 0) / w (v 3)) ^ 8 * (pp D w v 1 3 * pp D w v 1 3) := by
            rw [w210787]; field_simp
        _ ≤ pp D w v 1 3 * pp D w v 1 3 := mul_le_of_le_one_left zero_le (w974173 8)
        _ ≤ f670928 D w v * f670928 D w v := mul_le_mul' (hep 1 3) (hep 1 3)
        _ = f670928 D w v ^ 2 := (sq _).symm
  · have e : (w (v 0) / w (v 3)) ^ 3 * w (v 3 * w209888 D δ q v) ^ 7 =
        w ((∏ i, v i) ^ 2 * w209888 D δ q v ^ 7 / v 0) := by
      simp only [Fin.prod_univ_four, map_mul, map_pow, map_div₀, ← w254759, h23]
      field_simp
    rw [e]
    exact w303042

theorem w059514 {F : Type} (v : Fin 4 → F) : w694462 0 v = v := by
  funext j
  simp [w694462]

theorem w553824 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (v ∘ σ) = n746359 w v := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((v ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem w472640 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (σ : Perm (Fin 4)) :
    w439130.w559789.f670928 D w (v ∘ σ) = w439130.w559789.f670928 D w v := by
  have hp : ∀ i j, w439130.w559789.pp D w (v ∘ σ) i j = w439130.w559789.pp D w v (σ i) (σ j) := by
    intro i j
    simp only [w439130.w559789.pp, w553824, Function.comp_apply]
  unfold w439130.w559789.f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D w v c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D w (v ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa only [hp, Equiv.apply_symm_apply] using h

theorem w296583 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (w573381 : ∀ i, v i ≠ 0) (w254759 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (X : F) :
    w439130.w559789.v885041 w v X = ((w (v 0) / w (v 3)) ^ 3 * w (v 3 * X) ^ 7) ^ 7 := by
  have hx : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (w573381 0)
  have hn : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (w573381 3)
  unfold w439130.w559789.v885041
  congr 1
  simp only [map_mul, map_pow, map_div₀, Fin.prod_univ_four, ← w254759, h23]
  field_simp

theorem w309794 (r x1 w838305 w862646 w023185 R : Γ) (h1 : (r ^ 3 * x1 ^ 7) ^ 7 ≤ R)
    (h2 : (r ^ 3 * w838305 ^ 7) ^ 7 ≤ R) (h3 : (r ^ 3 * w862646 ^ 7) ^ 7 ≤ R)
    (h4 : (r ^ 3 * w023185 ^ 7) ^ 7 ≤ R) : (r ^ 3 * max (max x1 w838305) (max w862646 w023185) ^ 7) ^ 7 ≤ R := by
  have hf : Monotone fun x : Γ => (r ^ 3 * x ^ 7) ^ 7 := fun x y hxy => by
    simp only
    gcongr
  have e1 := hf.map_max (a := max x1 w838305) (b := max w862646 w023185)
  have e2 := hf.map_max (a := x1) (b := w838305)
  have w694113 := hf.map_max (a := w862646) (b := w023185)
  rw [e1, e2, w694113]
  exact max_le (max_le h1 h2) (max_le h3 h4)


theorem w717473 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (w573381 : w897359 D v) (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (hap : v090508 2 w δ) (hq : w702175 w δ q)
    (w254759 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) (w214862 : w (v 0) < w (v 3)) (hn : ¬ w623087 D w v) (hz : w381277 D w v) (w303042 : v885041 w v (w209888 D δ q v) ≤ w492462 D w δ v) :
    ((w (v 0) / w (v 3)) ^ 3 * B D w δ q v ^ 7) ^ 7 ≤ w492462 D w δ v := by
  have hN : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (w573381.ne 3)
  have ha : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).2 (w573381.ne 0)
  have hnA : n746359 w v = w (v 3) := by
    apply le_antisymm
    · unfold n746359
      refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · simpa using w214862.le
      · simpa [← w254759] using w214862.le
      · simpa using h23.le
      · simp
    · exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3)
  have hρ : w (v 0) / w (v 3) ≤ 1 := by
    calc w (v 0) / w (v 3) ≤ w (v 3) / w (v 3) := by gcongr; exact zero_le'
      _ = 1 := div_self hN
  have w502670 : ∀ k : ℕ, (w (v 0) / w (v 3)) ^ k ≤ 1 := fun k => pow_le_one₀ zero_le' hρ
  have w248954 : w439130.w559789.pp D w v 0 1 = (w (v 0) / w (v 3)) ^ 2 * w (v407895 D (v 0 / v 1)) ^ 7 := by
    simp only [w439130.w559789.pp, map_mul, map_pow, hnA, ← w254759]
    field_simp
  have w210787 : w439130.w559789.pp D w v 1 3 = w (v 0) / w (v 3) * w (v407895 D (v 1 / v 3)) ^ 7 := by
    simp only [w439130.w559789.pp, map_mul, map_pow, hnA, ← w254759]
    field_simp
  have w959590 : w439130.w559789.pp D w v 2 3 = w (v407895 D (v 2 / v 3)) ^ 7 := by
    simp only [w439130.w559789.pp, map_mul, map_pow, hnA, h23]
    field_simp
  have w704676 : w439130.w559789.pp D w v 0 1 ≤ w439130.w559789.f670928 D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D w v c.1 c.2)
      (Finset.mem_univ (0, 1))
  have w499652 : w439130.w559789.pp D w v 1 3 ≤ w439130.w559789.f670928 D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D w v c.1 c.2)
      (Finset.mem_univ (1, 3))
  have w417024 : w439130.w559789.pp D w v 2 3 ≤ w439130.w559789.f670928 D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D w v c.1 c.2)
      (Finset.mem_univ (2, 3))
  have w334632 : w439130.w559789.pp D w v 0 1 ≤ w439130.w559789.o153732 D w v := le_max_left _ _
  have w910547 : w439130.w559789.pp D w v 2 3 ≤ w439130.w559789.o153732 D w v := le_max_right _ _
  have ne : w439130.w559789.o153732 D w v ≤ w439130.w559789.f670928 D w v := max_le w704676 w417024
  have w512847 : (w439130.w559789.f670928 D w v * w439130.w559789.o153732 D w v) ^ 7 ≤ w439130.w559789.w492462 D w δ v ∧
      ((w (v 0) / w (v 3)) ^ 2 * w439130.w559789.f670928 D w v ^ 2) ^ 7 ≤ w439130.w559789.w492462 D w δ v := by
    unfold w439130.w559789.w492462
    rw [dif_pos hz]
    have hs := hz.choose_spec
    generalize hz.choose = i at hs ⊢
    have w253262 : w439130.w559789.f670928 D w (w694462 i v) = w439130.w559789.f670928 D w v := w472640 D w v _
    have w371033 : n746359 w (w694462 i v) = w (v 3) := (w553824 w v _).trans hnA
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    have w965006 : ((w439130.w559789.f670928 D w v) ^ 2) ^ 7 ≤ w439130.w559789.w450672 D w δ (w694462 i v) →
        (w439130.w559789.f670928 D w v * w439130.w559789.o153732 D w v) ^ 7 ≤ w439130.w559789.w450672 D w δ (w694462 i v) ∧
        ((w (v 0) / w (v 3)) ^ 2 * w439130.w559789.f670928 D w v ^ 2) ^ 7 ≤
          w439130.w559789.w450672 D w δ (w694462 i v) := by
      intro h
      refine ⟨le_trans ?_ h, le_trans ?_ h⟩
      · rw [sq]
        gcongr
      · gcongr
        exact mul_le_of_le_one_left' (w502670 2)
    rcases hi with rfl | rfl | rfl
    · rw [w059514] at hs ⊢
      have w635673 : w (v 0 + v 1) ≤ w (v 0) := (w.map_add _ _).trans (by rw [← w254759, max_self])
      have h0 : w (v 0 + v 1) = w (v 0) := by
        refine le_antisymm w635673 (not_lt.1 fun hlt => hn ⟨hs, ?_, lt_of_le_of_lt w635673 w214862⟩)
        rwa [← w254759]
      have w890153 : v081207 w v = w (v 0) / w (v 3) := by
        unfold v081207
        rw [hnA, ← w254759, h23, max_self, max_self, min_eq_left w214862.le]
      unfold w439130.w559789.w450672
      refine ⟨le_max_of_le_left (le_max_left _ _),
        le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))⟩
      rw [h0, hnA, w890153]
      field_simp
    · apply w965006
      have hs1 : w (w694462 1 v 0 + w694462 1 v 1) = w (v 3) := by
        simp only [w694462, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 1 = 2 by decide,
          Valuation.map_add_eq_of_lt_right _ (h23 ▸ w214862), h23]
      have w890153 : v081207 w (w694462 1 v) = 1 := by
        unfold v081207
        rw [w371033]
        simp only [w694462, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 1 = 2 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 2 = 1 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 1)) 3 = 3 by decide,
          ← w254759, h23]
        simp only [max_eq_right w214862.le, min_self, div_self hN]
      unfold w439130.w559789.w450672
      refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
      rw [hs1, w371033, w890153, w253262, div_self hN]
      simp
    · apply w965006
      have hs1 : w (w694462 2 v 0 + w694462 2 v 1) = w (v 3) := by
        simp only [w694462, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 1 = 3 by decide,
          Valuation.map_add_eq_of_lt_right _ w214862]
      have w890153 : v081207 w (w694462 2 v) = 1 := by
        unfold v081207
        rw [w371033]
        simp only [w694462, Function.comp_apply]
        rw [show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 0 = 0 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 1 = 3 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 2 = 2 by decide,
          show (Equiv.swap (1 : Fin 4) (Fin.succ 2)) 3 = 1 by decide,
          ← w254759, h23]
        simp only [max_eq_right w214862.le, max_eq_left w214862.le, min_self, div_self hN]
      unfold w439130.w559789.w450672
      refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
      rw [hs1, w371033, w890153, w253262, div_self hN]
      simp
  have w462571 : ∀ x y : Γ, x ≤ y → y ^ 7 ≤ w439130.w559789.w492462 D w δ v →
      x ^ 7 ≤ w439130.w559789.w492462 D w δ v :=
    fun x y hxy hy => le_trans (by gcongr) hy
  unfold B
  apply w309794
  ·
    refine w462571 _ _ ?_ w512847.1
    have e : (w (v 0) / w (v 3)) ^ 3 * (w (v407895 D (v 1 / v 3)) * w (v407895 D (v 0 / v 1))) ^ 7 =
        w439130.w559789.pp D w v 1 3 * w439130.w559789.pp D w v 0 1 := by
      rw [w210787, w248954]
      field_simp
    rw [e]
    exact mul_le_mul' w499652 w334632
  ·
    refine w462571 _ _ ?_ w512847.1
    have e : (w (v 0) / w (v 3)) ^ 3 * (w (v407895 D (v 1 / v 3)) * w (v407895 D (v 2 / v 3))) ^ 7 =
        (w (v 0) / w (v 3)) ^ 2 * (w439130.w559789.pp D w v 1 3 * w439130.w559789.pp D w v 2 3) := by
      rw [w210787, w959590]
      field_simp
    rw [e]
    exact (mul_le_of_le_one_left' (w502670 2)).trans (mul_le_mul' w499652 w910547)
  ·
    rcases max_choice (w (v407895 D (v 0 / v 1))) (w (v407895 D (v 1 / v 3))) with hm | hm <;> rw [hm]
    · refine w462571 _ _ ?_ w512847.1
      have e : (w (v 0) / w (v 3)) ^ 3 * (w (v 0) / w (v 3) * w (v407895 D (v 0 / v 1)) ^ 2) ^ 7 =
          (w (v 0) / w (v 3)) ^ 6 * (w439130.w559789.pp D w v 0 1 * w439130.w559789.pp D w v 0 1) := by
        rw [w248954]
        field_simp
      rw [e]
      exact (mul_le_of_le_one_left' (w502670 6)).trans (mul_le_mul' w704676 w334632)
    · refine w462571 _ _ ?_ w512847.2
      have e : (w (v 0) / w (v 3)) ^ 3 * (w (v 0) / w (v 3) * w (v407895 D (v 1 / v 3)) ^ 2) ^ 7 =
          (w (v 0) / w (v 3)) ^ 2 * ((w (v 0) / w (v 3)) ^ 6 *
            (w439130.w559789.pp D w v 1 3 * w439130.w559789.pp D w v 1 3)) := by
        rw [w210787]
        field_simp
      rw [e]
      gcongr
      rw [← sq]
      exact (mul_le_of_le_one_left' (w502670 6)).trans (by gcongr)
  ·
    rw [← w296583 w v w573381.ne w254759 h23]
    exact w303042

end w937597


theorem w937597 (hA : w851393) (hS : v652425) (hN : w558669) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (w190203 : w702175 S.w579066 S.δ0 q0) (hq : ∀ d, w702175 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : w623087 D (S.w d) (u ∘ σ)) (w860464 : ¬ w623087 D S.w579066 (u ∘ σ)) (w264725 : (∀ i, ¬ w623087 D S.w579066 (w694462 i (u ∘ σ))))
    (w918091 : S.w579066 ((u ∘ σ) 0) < n746359 S.w579066 (u ∘ σ)) (h2' : S.w579066 ((u ∘ σ) 2) = n746359 S.w579066 (u ∘ σ)) (w977972 : S.w579066 ((u ∘ σ) 3) = n746359 S.w579066 (u ∘ σ)) :
    v885041 S.w579066 u (((u ∘ σ) 0 * v674267 D S.δ0 q0 ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      v407895 D ((u ∘ σ) 1 / (u ∘ σ) 3) * w868153 D (u ∘ σ) / (u ∘ σ) 2) -
      (w057948 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.w579066 2 ^ 49 * w492462 D S.w579066 S.δ0 u := by
  have w401429 : w897359 D (u ∘ σ) := w937597.w332367 hu σ
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have w254759 : S.w579066 ((u ∘ σ) 0) = S.w579066 ((u ∘ σ) 1) := w937597.w670899 S d _ w401429.ne h1
  have h23 : S.w579066 ((u ∘ σ) 2) = S.w579066 ((u ∘ σ) 3) := h2'.trans w977972.symm
  have w214862 : S.w579066 ((u ∘ σ) 0) < S.w579066 ((u ∘ σ) 3) := by rw [w977972]; exact w918091
  have hb1 := w937597.w385092 S.w579066 (u ∘ σ) w401429.eq (w401429.ne 3) h23
  have w821773 := w937597.w887123 D S.δ0 q0 (u ∘ σ) w401429
  have w221389 := w937597.w701492 hA.2.1 D (u ∘ σ) w401429 S.w579066 S.δ0 q0 h2 S.w121116 w190203 w254759 h23 w214862
  have w234689 := w937597.w490011 hA.2.1 D (u ∘ σ) w401429 S.w579066 S.δ0 q0 h2 S.w121116 w190203 w254759 h23 w214862
  have w726338 := w937597.w357243 hA.2.1 D (u ∘ σ) w401429 S.w579066 S.δ0 q0 h2 S.w121116 w190203 w254759 h23 w214862
  have w733795 := w937597.w132165 hA D (u ∘ σ) w401429 S q0 q hB w190203 hq d w254759 h23 w214862
  have w075212 := w937597.w787293 D (u ∘ σ) w401429 S.w579066 S.δ0 q0 h2 S.w121116 w190203 h23
  have hc0 : S.w579066 ((u ∘ σ) 3 * (w937597.w209888 D S.δ0 q0 (u ∘ σ) - w057948 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0)) ≤
      S.w579066 2 * w937597.P D S.w579066 S.δ0 (u ∘ σ) := by
    have e := congrArg S.w579066 w821773
    rw [map_mul, map_pow, hb1, one_pow, mul_one] at e
    rw [e]
    exact Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ w234689.1 w221389) w234689.2) w726338
  have hdiff : S.w579066 ((u ∘ σ) 3 * (w937597.w209888 D S.δ0 q0 (u ∘ σ) - w057948 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤
      S.w579066 2 * w937597.B D S.w579066 S.δ0 q0 (u ∘ σ) := by
    have e : (u ∘ σ) 3 * (w937597.w209888 D S.δ0 q0 (u ∘ σ) - w057948 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0) =
        (u ∘ σ) 3 * (w937597.w209888 D S.δ0 q0 (u ∘ σ) - w057948 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0) +
        (u ∘ σ) 3 * (w057948 D S.δ0 q0 (u ∘ σ) / (u ∘ σ) 0 - w057948 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0) := by ring
    rw [e]
    exact (Valuation.map_add_le _ hc0 w733795).trans (by gcongr)
  have w247376 := w937597.w982436 S.w579066 (u ∘ σ) w401429.ne w254759 h23 _ _ hdiff
  have w303042 : v885041 S.w579066 (u ∘ σ) (w937597.w209888 D S.δ0 q0 (u ∘ σ)) ≤ w492462 D S.w579066 S.δ0 (u ∘ σ) :=
    ((hN K F D (u ∘ σ) w401429 S.w579066 S.δ0 q0 h2 S.w121116 w190203).2 _ (Or.inr ⟨w264725, Or.inr ⟨w918091, h2', w977972, rfl⟩⟩)).1
  have w181890 : ((S.w579066 ((u ∘ σ) 0) / S.w579066 ((u ∘ σ) 3)) ^ 3 * w937597.B D S.w579066 S.δ0 q0 (u ∘ σ) ^ 7) ^ 7 ≤
      w492462 D S.w579066 S.δ0 (u ∘ σ) := by
    by_cases hz : w381277 D S.w579066 (u ∘ σ)
    · exact w937597.w717473 D (u ∘ σ) w401429 S.w579066 S.δ0 q0 h2 S.w121116 w190203 w254759 h23 w214862 w860464 hz w303042
    · exact w937597.w921987 D (u ∘ σ) w401429 S.w579066 S.δ0 q0 h2 S.w121116 w190203 w254759 h23 w214862 hz w303042
  have hsym : w492462 D S.w579066 S.δ0 (u ∘ σ) = w492462 D S.w579066 S.δ0 u := (hS K F D u hu S.w579066 S.δ0 q0 h2 S.w121116 w190203).2.1 σ
  show v885041 S.w579066 u (w937597.w209888 D S.δ0 q0 (u ∘ σ) - w057948 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0) ≤ _
  rw [← w937597.w663377 S.w579066 u σ hσ, ← hsym]
  exact w247376.trans (by gcongr)

theorem w511851 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (h : w (x + y) < w y) :
    w x = w y := by
  by_contra w713276
  rw [Valuation.map_add_of_distinct_val w w713276] at h
  exact absurd h (not_lt.mpr (le_max_right _ _))

theorem w006463 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x : Fin 4 → F) (a : Γ) (ha : a ≠ 0) (hx : ∀ k, w (x k) = a)
    (k l : Fin 4) :
    w439130.w559789.pp D w x k l = w (x l * D (x k) - x k * D (x l)) ^ 7 / (a * a) ^ 6 / a ^ 2 := by
  have hA : n746359 w x = a := by
    unfold n746359
    simp only [hx]
    exact Finset.sup_const Finset.univ_nonempty a
  have hk : x k ≠ 0 := fun h => ha (by rw [← hx k, h, map_zero])
  have hl : x l ≠ 0 := fun h => ha (by rw [← hx l, h, map_zero])
  have e : x k * x l * v407895 D (x k / x l) ^ 7 =
      (x l * D (x k) - x k * D (x l)) ^ 7 / (x k * x l) ^ 6 := by
    unfold v407895
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  unfold w439130.w559789.pp
  rw [hA, e, map_div₀, map_pow, map_pow, map_mul, hx k, hx l]

theorem w452153 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (w713276 : ∀ k, v k ≠ 0) (hsum : ∑ k, v k = 0) (i : Fin 3)
    (hi : i ≠ 0) (h : w623087 D w v) (h' : w623087 D w (w694462 i v)) : False := by
  have w122819 : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using hsum
  have w704676 : w (v 0) = w (v 1) := w511851 w h.2.1
  have w417024 : w (v 2) = w (v 3) := by
    apply w511851 w
    have e : v 2 + v 3 = -(v 0 + v 1) := by linear_combination w122819
    rw [e, Valuation.map_neg]
    exact h.2.2
  obtain ⟨P, hP⟩ : ∃ P : Fin 4 → Fin 4 → F, P = fun k l => v l * D (v k) - v k * D (v l) :=
    ⟨_, rfl⟩
  have hPz : ∀ k, P k k = 0 := fun k => by simp only [hP, sub_self]
  have hPs : ∀ k l, w (P l k) = w (P k l) := fun k l => by
    rw [show P l k = -P k l by simp only [hP]; ring, Valuation.map_neg]
  have hD : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, w122819, map_zero]
  have hrel : ∀ l, P 0 l + P 1 l + P 2 l + P 3 l = 0 := fun l => by
    simp only [hP]
    linear_combination v l * hD - D (v l) * w122819
  have w881442 : ∀ k₁ k₂ k₃ l, P k₁ l = -(P k₂ l + P k₃ l) →
      w (P k₁ l) ≤ max (w (P k₂ l)) (w (P k₃ l)) := fun k₁ k₂ k₃ l e => by
    rw [e, Valuation.map_neg]
    exact Valuation.map_add w _ _
  have ha : w (v 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (w713276 0)
  obtain ⟨f, hf⟩ : ∃ f : Γ → Γ, f = fun t => t ^ 7 / (w (v 0) * w (v 0)) ^ 6 / w (v 0) ^ 2 :=
    ⟨_, rfl⟩
  have w336052 : Monotone f := fun s t hst => by
    simp only [hf, div_eq_mul_inv]
    exact mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hst 7) _) _
  have w085608 : f 0 = 0 := by simp [hf]
  have hpp : ∀ x : Fin 4 → F, (∀ k, w (x k) = w (v 0)) → ∀ k l,
      w439130.w559789.pp D w x k l = f (w (x l * D (x k) - x k * D (x l))) :=
    fun x hx k l => by rw [hf]; exact w006463 D w x _ ha hx k l
  have hep : ∀ x : Fin 4 → F, (∀ k, w (x k) = w (v 0)) → ∀ M,
      (∀ k l, f (w (x l * D (x k) - x k * D (x l))) ≤ M) → w439130.w559789.f670928 D w x ≤ M :=
    fun x hx M hb => by
      unfold w439130.w559789.f670928
      refine Finset.sup_le fun c _ => ?_
      rw [hpp x hx]
      exact hb c.1 c.2
  have dg : ∀ M k, f (w (P k k)) ≤ M := fun M k => by rw [hPz, map_zero, w085608]; exact zero_le
  have w419095 : ∀ M k l, f (w (P k l)) ≤ M → f (w (P l k)) ≤ M := fun M k l hb => by
    rw [hPs]; exact hb
  have up : ∀ M k₁ k₂ k₃ l, P k₁ l = -(P k₂ l + P k₃ l) → f (w (P k₂ l)) ≤ M →
      f (w (P k₃ l)) ≤ M → f (w (P k₁ l)) ≤ M := fun M k₁ k₂ k₃ l e b₂ b₃ =>
    (w336052 (w881442 k₁ k₂ k₃ l e)).trans (by rw [w336052.map_max]; exact max_le b₂ b₃)
  fin_cases i
  · exact absurd rfl hi
  · have t : w (v 0) = w (v 2) := w511851 w h'.2.1
    have hx0 : ∀ k, w (v k) = w (v 0) := by
      intro k
      fin_cases k
      · rfl
      · exact w704676.symm
      · exact t.symm
      · exact w417024.symm.trans t.symm
    have hx1 : ∀ k, w (w694462 1 v k) = w (v 0) := fun k => hx0 _
    set M := max (max (f (w (P 0 1))) (f (w (P 2 3)))) (max (f (w (P 0 2))) (f (w (P 1 3)))) with hM
    have b₁ : f (w (P 0 1)) ≤ M := le_max_of_le_left (le_max_left _ _)
    have b₂ : f (w (P 2 3)) ≤ M := le_max_of_le_left (le_max_right _ _)
    have b₃ : f (w (P 0 2)) ≤ M := le_max_of_le_right (le_max_left _ _)
    have b₄ : f (w (P 1 3)) ≤ M := le_max_of_le_right (le_max_right _ _)
    have w758661 : f (w (P 0 3)) ≤ M :=
      up M 0 1 2 3 (by linear_combination hrel 3 - hPz 3) b₄ b₂
    have b₆ : f (w (P 1 2)) ≤ M :=
      up M 1 0 3 2 (by linear_combination hrel 2 - hPz 2) b₃ (w419095 M 2 3 b₂)
    have bound : ∀ k l, f (w (P k l)) ≤ M := by
      intro k l
      fin_cases k <;> fin_cases l
      all_goals first
        | exact dg M _ | exact b₁ | exact b₂ | exact b₃ | exact b₄ | exact w758661 | exact b₆
        | exact w419095 M _ _ b₁ | exact w419095 M _ _ b₂ | exact w419095 M _ _ b₃ | exact w419095 M _ _ b₄
        | exact w419095 M _ _ w758661 | exact w419095 M _ _ b₆
    have hn : w439130.w559789.o153732 D w v = max (f (w (P 0 1))) (f (w (P 2 3))) := by
      unfold w439130.w559789.o153732
      rw [hpp v hx0, hpp v hx0, hP]
    have hn' : w439130.w559789.o153732 D w (w694462 1 v) = max (f (w (P 0 2))) (f (w (P 1 3))) := by
      unfold w439130.w559789.o153732
      rw [hpp _ hx1, hpp _ hx1, hP]
      rfl
    have he : w439130.w559789.f670928 D w v ≤ M := hep v hx0 M fun k l => by
      have b := bound k l
      rw [hP] at b
      exact b
    have w681963 : w439130.w559789.f670928 D w (w694462 1 v) ≤ M :=
      hep _ hx1 M fun k l => by
        have b := bound (Equiv.swap 1 (Fin.succ 1) k) (Equiv.swap 1 (Fin.succ 1) l)
        rw [hP] at b
        exact b
    have c1 : w439130.w559789.o153732 D w v < w439130.w559789.f670928 D w v := h.1
    have c2 : w439130.w559789.o153732 D w (w694462 1 v) < w439130.w559789.f670928 D w (w694462 1 v) := h'.1
    rw [hn] at c1
    rw [hn'] at c2
    exact lt_irrefl M (max_lt (c1.trans_le he) (c2.trans_le w681963))
  · have t : w (v 0) = w (v 3) := w511851 w h'.2.1
    have hx0 : ∀ k, w (v k) = w (v 0) := by
      intro k
      fin_cases k
      · rfl
      · exact w704676.symm
      · exact w417024.trans t.symm
      · exact t.symm
    have hx1 : ∀ k, w (w694462 2 v k) = w (v 0) := fun k => hx0 _
    set M := max (max (f (w (P 0 1))) (f (w (P 2 3)))) (max (f (w (P 0 3))) (f (w (P 2 1)))) with hM
    have b₁ : f (w (P 0 1)) ≤ M := le_max_of_le_left (le_max_left _ _)
    have b₂ : f (w (P 2 3)) ≤ M := le_max_of_le_left (le_max_right _ _)
    have b₃ : f (w (P 0 3)) ≤ M := le_max_of_le_right (le_max_left _ _)
    have b₄ : f (w (P 2 1)) ≤ M := le_max_of_le_right (le_max_right _ _)
    have w758661 : f (w (P 0 2)) ≤ M :=
      up M 0 1 3 2 (by linear_combination hrel 2 - hPz 2) (w419095 M 2 1 b₄) (w419095 M 2 3 b₂)
    have b₆ : f (w (P 1 3)) ≤ M :=
      up M 1 0 2 3 (by linear_combination hrel 3 - hPz 3) b₃ b₂
    have bound : ∀ k l, f (w (P k l)) ≤ M := by
      intro k l
      fin_cases k <;> fin_cases l
      all_goals first
        | exact dg M _ | exact b₁ | exact b₂ | exact b₃ | exact b₄ | exact w758661 | exact b₆
        | exact w419095 M _ _ b₁ | exact w419095 M _ _ b₂ | exact w419095 M _ _ b₃ | exact w419095 M _ _ b₄
        | exact w419095 M _ _ w758661 | exact w419095 M _ _ b₆
    have hn : w439130.w559789.o153732 D w v = max (f (w (P 0 1))) (f (w (P 2 3))) := by
      unfold w439130.w559789.o153732
      rw [hpp v hx0, hpp v hx0, hP]
    have hn' : w439130.w559789.o153732 D w (w694462 2 v) = max (f (w (P 0 3))) (f (w (P 2 1))) := by
      unfold w439130.w559789.o153732
      rw [hpp _ hx1, hpp _ hx1, hP]
      rfl
    have he : w439130.w559789.f670928 D w v ≤ M := hep v hx0 M fun k l => by
      have b := bound k l
      rw [hP] at b
      exact b
    have w681963 : w439130.w559789.f670928 D w (w694462 2 v) ≤ M :=
      hep _ hx1 M fun k l => by
        have b := bound (Equiv.swap 1 (Fin.succ 2) k) (Equiv.swap 1 (Fin.succ 2) l)
        rw [hP] at b
        exact b
    have c1 : w439130.w559789.o153732 D w v < w439130.w559789.f670928 D w v := h.1
    have c2 : w439130.w559789.o153732 D w (w694462 2 v) < w439130.w559789.f670928 D w (w694462 2 v) := h'.1
    rw [hn] at c1
    rw [hn'] at c2
    exact lt_irrefl M (max_lt (c1.trans_le he) (c2.trans_le w681963))

theorem w897173 (hA : w851393) (hS : v652425) (hN : w558669) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (S : v895175 2 K F D) (q0 : F → F)
    (q : S.Dir → F → F) (hB : ∃ t, w198150 S t) (w190203 : w702175 S.w579066 S.δ0 q0) (hq : ∀ d, w702175 (S.w d) (S.δ d) (q d))
    (d : S.Dir) (σ : Perm (Fin 4)) (hσ : σ 0 = 0)
    (h1 : w623087 D (S.w d) (u ∘ σ)) (hno : ¬ ∃ E'', w293445 D S.w579066 S.δ0 q0 (u ∘ σ) E'') :
    ∃ τ : Perm (Fin 4), τ 0 = 0 ∧ ∃ E'', w293445 D S.w579066 S.δ0 q0 ((u ∘ σ) ∘ τ) E'' ∧
      v885041 S.w579066 u (E'' - (w057948 D (S.δ d) (q d) (u ∘ σ) / (u ∘ σ) 0)) ≤ S.w579066 2 ^ 49 * w492462 D S.w579066 S.δ0 u := by
  exfalso
  have w713276 : ∀ k, (u ∘ σ) k ≠ 0 := fun k => hu.ne _
  have hsum : ∑ k, (u ∘ σ) k = 0 := by
    rw [← hu.eq]
    exact Equiv.sum_comp σ u
  have w498994 : ∃ i, w623087 D S.w579066 (w694462 i (u ∘ σ)) := by
    by_contra w264725
    push_neg at w264725
    apply hno
    have hle : S.w579066 ((u ∘ σ) 0) ≤ n746359 S.w579066 (u ∘ σ) :=
      Finset.le_sup (f := fun i => S.w579066 ((u ∘ σ) i)) (Finset.mem_univ 0)
    rcases hle.eq_or_lt with heq | hlt
    · exact ⟨_, Or.inr ⟨w264725, Or.inl ⟨heq, rfl⟩⟩⟩
    · have w122819 : (u ∘ σ) 0 + (u ∘ σ) 1 + (u ∘ σ) 2 + (u ∘ σ) 3 = 0 := by
        simpa [Fin.sum_univ_four] using hsum
      have w704676 : S.w d ((u ∘ σ) 0) = S.w d ((u ∘ σ) 1) := w511851 (S.w d) h1.2.1
      have w417024 : S.w d ((u ∘ σ) 2) = S.w d ((u ∘ σ) 3) := by
        apply w511851 (S.w d)
        have e : (u ∘ σ) 2 + (u ∘ σ) 3 = -((u ∘ σ) 0 + (u ∘ σ) 1) := by
          linear_combination w122819
        rw [e, Valuation.map_neg]
        exact h1.2.2
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
        (fun i => S.w d ((u ∘ σ) i))
      have hj' : n746359 (S.w d) (u ∘ σ) = S.w d ((u ∘ σ) j) := hj
      have top : S.w d ((u ∘ σ) 0) = n746359 (S.w d) (u ∘ σ) ∨
          (S.w d ((u ∘ σ) 2) = n746359 (S.w d) (u ∘ σ) ∧ S.w d ((u ∘ σ) 3) = n746359 (S.w d) (u ∘ σ)) := by
        fin_cases j
        · exact Or.inl hj'.symm
        · exact Or.inl (w704676.trans hj'.symm)
        · exact Or.inr ⟨hj'.symm, w417024.symm.trans hj'.symm⟩
        · exact Or.inr ⟨w417024.trans hj'.symm, hj'.symm⟩
      rcases top with t | ⟨t2, w823203⟩
      · exact absurd (w436979 S d _ 0 t) hlt.ne
      · exact ⟨_, Or.inr ⟨w264725, Or.inr ⟨hlt, w436979 S d _ 2 t2,
          w436979 S d _ 3 w823203, rfl⟩⟩⟩
  obtain ⟨i, hi⟩ := w498994
  by_cases w802658 : i = 0
  · subst w802658
    apply hno
    have e : w694462 0 (u ∘ σ) = u ∘ σ := by
      funext k
      simp [w694462]
    rw [e] at hi
    exact ⟨_, Or.inl ⟨hi, rfl⟩⟩
  · exact w452153 D (S.w d) (u ∘ σ) w713276 hsum i w802658 h1 (w920509 S d _ hi)

end w734457

theorem w637542 : w622630 := by
  intro hA hS hN K F _ _ _ _ _ D u hu S q0 q hB w190203 hq d σ E E' hσ hE w745764
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have w595136 := hN K F D u hu S.w579066 S.δ0 q0 h2 S.w121116 w190203
  suffices key : ∃ σ' : Perm (Fin 4), σ' 0 = 0 ∧ ∃ E'', w293445 D S.w579066 S.δ0 q0 (u ∘ σ') E'' ∧
      v885041 S.w579066 u (E'' - E') ≤ S.w579066 2 ^ 49 * w492462 D S.w579066 S.δ0 u by
    obtain ⟨σ', hσ', E'', w005286, hc⟩ := key
    have h1 := (w595136.2 E hE).2 σ' E'' hσ' w005286
    calc v885041 S.w579066 u (E - E') = v885041 S.w579066 u ((E - E'') + (E'' - E')) := by rw [sub_add_sub_cancel]
      _ ≤ max (v885041 S.w579066 u (E - E'')) (v885041 S.w579066 u (E'' - E')) := w734457.w792865 _ _ _ _
      _ ≤ _ := max_le h1 hc
  have w896373 : (∀ i, ¬ w623087 D (S.w d) (w694462 i (u ∘ σ))) → ∀ i, ¬ w623087 D S.w579066 (w694462 i (u ∘ σ)) :=
    fun h i hn => h i (w734457.w920509 S d _ hn)
  have hle : S.w579066 ((u ∘ σ) 0) ≤ n746359 S.w579066 (u ∘ σ) :=
    Finset.le_sup (f := fun i => S.w579066 ((u ∘ σ) i)) (Finset.mem_univ 0)
  rcases w745764 with ⟨hn, rfl⟩ | ⟨w264725, ⟨h0, rfl⟩ | ⟨hlt, h2t, w482674, rfl⟩⟩
  ·
    by_cases w143865 : w623087 D S.w579066 (u ∘ σ)
    · exact ⟨σ, hσ, _, Or.inl ⟨w143865, rfl⟩,
        w734457.w036949 hA hS hN D u hu S q0 q hB w190203 hq d σ hσ hn w143865⟩
    by_cases hc : ∃ E'', w293445 D S.w579066 S.δ0 q0 (u ∘ σ) E''
    · obtain ⟨E'', w005286⟩ := hc
      rcases w005286 with ⟨h, _⟩ | ⟨w878566, ⟨h0, rfl⟩ | ⟨w262220, w739633, w687945, rfl⟩⟩
      · exact absurd h w143865
      · exact ⟨σ, hσ, _, Or.inr ⟨w878566, Or.inl ⟨h0, rfl⟩⟩,
          w734457.w287618 hA hS hN D u hu S q0 q hB w190203 hq d σ hσ hn w143865 w878566 h0⟩
      · exact ⟨σ, hσ, _, Or.inr ⟨w878566, Or.inr ⟨w262220, w739633, w687945, rfl⟩⟩,
          w734457.w937597 hA hS hN D u hu S q0 q hB w190203 hq d σ hσ hn w143865 w878566 w262220 w739633 w687945⟩
    · obtain ⟨τ, hτ, E'', w005286, hc'⟩ := w734457.w897173 hA hS hN D u hu S q0 q hB w190203 hq d σ hσ hn hc
      refine ⟨τ.trans σ, by simp [hτ, hσ], E'', ?_, hc'⟩
      have e : u ∘ ⇑(τ.trans σ) = (u ∘ σ) ∘ τ := by ext; simp
      rw [e]; exact w005286
  ·
    have w918091 := w734457.w436979 S d _ 0 h0
    refine ⟨σ, hσ, _, Or.inr ⟨w896373 w264725, Or.inl ⟨w918091, rfl⟩⟩, ?_⟩
    by_cases hz : w381277 D S.w579066 u
    · exact w734457.w359941 hA hS hN D u hu S q0 q hB w190203 hq d σ hσ w264725 h0 (w896373 w264725) w918091 hz
    · exact w734457.w983845 hA hS hN D u hu S q0 q hB w190203 hq d σ hσ w264725 h0 (w896373 w264725) w918091 hz
  ·
    have h2' := w734457.w436979 S d _ 2 h2t
    have w977972 := w734457.w436979 S d _ 3 w482674
    rcases lt_or_eq_of_le hle with hlt' | heq'
    · refine ⟨σ, hσ, _, Or.inr ⟨w896373 w264725, Or.inr ⟨hlt', h2', w977972, rfl⟩⟩, ?_⟩
      by_cases hz : w381277 D S.w579066 u
      · exact w734457.w453913 hA hS hN D u hu S q0 q hB w190203 hq d σ hσ w264725 hlt h2t w482674 (w896373 w264725) hlt' h2' w977972 hz
      · exact w734457.w109051 hA hS hN D u hu S q0 q hB w190203 hq d σ hσ w264725 hlt h2t w482674 (w896373 w264725) hlt' h2' w977972 hz
    · refine ⟨σ, hσ, _, Or.inr ⟨w896373 w264725, Or.inl ⟨heq', rfl⟩⟩, ?_⟩
      by_cases hz : w381277 D S.w579066 u
      · exact w734457.w812597 hA hS hN D u hu S q0 q hB w190203 hq d σ hσ w264725 hlt h2t w482674 (w896373 w264725) heq' h2' w977972 hz
      · exact w734457.w064449 hA hS hN D u hu S q0 q hB w190203 hq d σ hσ w264725 hlt h2t w482674 (w896373 w264725) heq' h2' w977972 hz

end w439130.w559789
