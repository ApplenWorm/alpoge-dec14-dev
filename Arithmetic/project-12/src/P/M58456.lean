import P.M60413

noncomputable section

namespace w439130.w559789

open w439130.w469703 w439130.w057554 Polynomial Equiv
open Classical

namespace w462490

def mk (x : ℝ) (k : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem v935861 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem w857264 (x : ℝ) (k : ℤ) : w553964 (mk x k) = x := by
  simp [w553964, mk]

theorem w318744 (x : ℝ) (k : ℤ) : w875373 (mk x k) = -k := by
  simp [w875373, mk]

theorem w177997 (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = mk x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [mk]⟩

theorem w557184 (x y : ℝ) (k j : ℤ) :
    mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk; rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]; exact Prod.Lex.toLex_le_toLex

theorem v433296 : (1 : Γ) = mk 0 0 := rfl

theorem w453810 : w553964 (1 : Γ) = 0 := by rw [v433296, w857264]

theorem w309752 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w553964 (a * b) = w553964 a + w553964 b := by
  obtain ⟨x, k, rfl⟩ := w177997 a ha
  obtain ⟨y, j, rfl⟩ := w177997 b hb
  rw [v935861]; simp only [w857264]

theorem w814998 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w553964 (a ^ n) = n * w553964 a := by
  induction n with
  | zero => simp [w453810]
  | succ n ih => rw [pow_succ, w309752 (pow_ne_zero _ ha) ha, ih]; push_cast; ring

theorem w693358 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : w553964 a ≤ w553964 b := by
  obtain ⟨x, k, rfl⟩ := w177997 a ha
  obtain ⟨y, j, rfl⟩ := w177997 b hb
  rw [w557184] at h; simp only [w857264]
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem w686263 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) (hl : w553964 a = w553964 b) :
    w875373 b ≤ w875373 a := by
  obtain ⟨x, k, rfl⟩ := w177997 a ha
  obtain ⟨y, j, rfl⟩ := w177997 b hb
  rw [w557184] at h; simp only [w857264, w318744] at hl ⊢
  rcases h with h | ⟨-, h⟩
  · exact absurd hl h.ne
  · omega

theorem w982526 {a b : Γ} (hb : b ≠ 0) (h : w553964 a < w553964 b) : a < b := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact zero_lt_iff.mpr hb
  obtain ⟨x, k, rfl⟩ := w177997 a ha
  obtain ⟨y, j, rfl⟩ := w177997 b hb
  simp only [w857264] at h
  refine not_le.mp fun h' => ?_
  rw [w557184] at h'
  rcases h' with h' | ⟨h', -⟩ <;> linarith

theorem w805300 {a : Γ} (ha : a ≠ 0) (h : a < 1) (w088828 : w875373 a = 0) : w553964 a < 0 := by
  obtain ⟨x, k, rfl⟩ := w177997 a ha
  simp only [w857264]; simp only [w318744] at w088828
  have hk : k = 0 := by omega
  subst hk
  rw [v433296] at h
  have h2 : ¬ mk 0 0 ≤ mk x 0 := not_le.mpr h
  rw [w557184] at h2
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact hx
  · exact absurd (Or.inr ⟨rfl, le_refl _⟩) h2
  · exact absurd (Or.inl hx) h2

theorem w274894 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w897359 D u) (σ : Perm (Fin 4)) : w897359 D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  w727026 := by
    obtain ⟨i, j, h⟩ := hu.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w841164 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) : S.w579066 2 < 1 ∧ w553964 (S.w579066 2) < 0 := by
  have h2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have w713276 : (2 : F) ≠ 0 := by
    rw [h2]; exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have h0 : S.w579066 2 < 1 := by exact_mod_cast S.small
  exact ⟨h0, w805300 ((Valuation.ne_zero_iff _).mpr w713276) h0 (S.w342915 2)⟩

theorem w280035 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  apply w982526 one_ne_zero
  rw [S.size, w453810]; exact (w841164 S).2

end w462490

theorem w462490 : w715914 := by
  intro hL K F _ _ _ _ _ D u hu S q0 q hB hF0 w995398 w285542
  obtain ⟨_, w607907, w635249, w670323, w315391, _⟩ := hL
  simp only [w135607, not_forall, not_lt, exists_prop] at w285542
  obtain ⟨w118748, E, hE, hRE⟩ := w285542
  have w573381 : w897359 D (u ∘ w118748) := w462490.w274894 hu w118748
  obtain ⟨h0, w667311⟩ := w462490.w841164 S
  have w240064 := w607907 K F D u hu S.w579066 S.δ0 q0 h0 S.w121116 hF0
  have w606045 := ((w670323 K F D (u ∘ w118748) w573381 S.w579066 S.δ0 q0 h0 S.w121116 hF0).2 E hE).1
  have w666257 : w492462 D S.w579066 S.δ0 (u ∘ w118748) = w492462 D S.w579066 S.δ0 u := w240064.2.1 w118748
  have w214820 : v885041 S.w579066 (u ∘ w118748) E = w492462 D S.w579066 S.δ0 u := le_antisymm (w666257 ▸ w606045) hRE
  have w221876 : w492462 D S.w579066 S.δ0 u ≠ 0 := w240064.1
  have hy0 : S.w579066 ((∏ i, (u ∘ w118748) i) ^ 2 * E ^ 7 / (u ∘ w118748) 0) ^ 7 = w492462 D S.w579066 S.δ0 u := w214820
  have hy : (∏ i, (u ∘ w118748) i) ^ 2 * E ^ 7 / (u ∘ w118748) 0 ≠ 0 := by
    intro h; rw [h, map_zero, zero_pow (by norm_num)] at hy0; exact w221876 hy0.symm
  have w076856 : E ≠ 0 := by rintro rfl; simp at hy
  unfold Sub
  refine ⟨fun d => w875373 (S.w d (((∏ i, (u ∘ w118748) i) ^ 2 * E ^ 7 / (u ∘ w118748) 0) ^ 7)),
    S.fin _, fun d => ?_, (S.sum _).le⟩
  unfold v739766
  have hd := w462490.w280035 S d
  have hSd := w607907 K F D u hu (S.w d) (S.δ d) (q d) hd (S.ap d) (w995398 d)
  obtain ⟨σ', E', hσ', w745764⟩ :=
    (w670323 K F D (u ∘ w118748) w573381 (S.w d) (S.δ d) (q d) hd (S.ap d) (w995398 d)).1 0
  have hN' := ((w670323 K F D ((u ∘ w118748) ∘ σ') (w462490.w274894 w573381 σ') (S.w d) (S.δ d)
    (q d) hd (S.ap d) (w995398 d)).2 E' w745764).1
  have w528665 : w492462 D (S.w d) (S.δ d) ((u ∘ w118748) ∘ σ') = w492462 D (S.w d) (S.δ d) u := by
    have := hSd.2.1 (w118748 * σ')
    rwa [Equiv.Perm.coe_mul, ← Function.comp_assoc] at this
  have w817546 := w315391 K F D (u ∘ w118748) w573381 S q0 q hB hF0 w995398 d σ' E E' hσ' hE w745764
  rw [w666257, ← w214820] at w817546
  simp only [v885041, mul_div_right_comm _ (_ ^ 7), map_mul, map_pow] at w817546
  have w105981 : S.w d E' = S.w d E := by
    rcases eq_or_ne (E - E') 0 with h | h
    · rw [sub_eq_zero.mp h]
    have hc : S.w579066 ((∏ i, (u ∘ w118748) i) ^ 2 / (u ∘ w118748) 0) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact div_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => w573381.ne i))
        (w573381.ne 0)
    set c := S.w579066 ((∏ i, (u ∘ w118748) i) ^ 2 / (u ∘ w118748) 0) with w215133
    have ha : S.w579066 E ≠ 0 := (Valuation.ne_zero_iff _).mpr w076856
    have hb : S.w579066 (E - E') ≠ 0 := (Valuation.ne_zero_iff _).mpr h
    have ht : S.w579066 2 ≠ 0 := fun h2 => by rw [h2] at w667311; simp [w553964] at w667311
    have key := w462490.w693358 (pow_ne_zero _ (mul_ne_zero hc (pow_ne_zero _ hb)))
      (mul_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ (mul_ne_zero hc (pow_ne_zero _ ha)))) w817546
    rw [w462490.w814998 (mul_ne_zero hc (pow_ne_zero _ hb)),
      w462490.w309752 hc (pow_ne_zero _ hb), w462490.w814998 hb,
      w462490.w309752 (pow_ne_zero _ ht) (pow_ne_zero _ (mul_ne_zero hc (pow_ne_zero _ ha))),
      w462490.w814998 ht, w462490.w814998 (mul_ne_zero hc (pow_ne_zero _ ha)),
      w462490.w309752 hc (pow_ne_zero _ ha), w462490.w814998 ha] at key
    push_cast at key
    have hlt : S.w d (E' - E) < S.w d E := by
      apply w462490.w982526 ((Valuation.ne_zero_iff _).mpr w076856)
      rw [S.size, S.size, Valuation.map_sub_swap]; linarith
    have w081924 := Valuation.map_add_eq_of_lt_left (S.w d) hlt
    have he : E + (E' - E) = E' := by ring
    rwa [he] at w081924
  have hp : ∏ i, ((u ∘ w118748) ∘ σ') i = ∏ i, (u ∘ w118748) i := Equiv.prod_comp σ' (u ∘ w118748)
  have w918091 : ((u ∘ w118748) ∘ σ') 0 = (u ∘ w118748) 0 := by simp [hσ']
  have w590547 : S.w d ((∏ i, (u ∘ w118748) i) ^ 2 * E ^ 7 / (u ∘ w118748) 0) =
      S.w d ((∏ i, ((u ∘ w118748) ∘ σ') i) ^ 2 * E' ^ 7 / ((u ∘ w118748) ∘ σ') 0) := by
    rw [hp, w918091]; simp only [map_mul, map_div₀, map_pow, w105981]
  have hle : S.w d (((∏ i, (u ∘ w118748) i) ^ 2 * E ^ 7 / (u ∘ w118748) 0) ^ 7) ≤
      w492462 D (S.w d) (S.δ d) u := by
    rw [map_pow, w590547, ← w528665]; exact hN'
  have hlg : w553964 (S.w d (((∏ i, (u ∘ w118748) i) ^ 2 * E ^ 7 / (u ∘ w118748) 0) ^ 7)) =
      w553964 (w492462 D (S.w d) (S.δ d) u) := by
    rw [S.size, map_pow, hy0]; exact (w635249 K F D u hu S q0 q hB hF0 w995398 d).symm
  exact w462490.w686263 ((Valuation.ne_zero_iff _).mpr (pow_ne_zero _ hy)) hSd.1 hle hlg

end w439130.w559789
