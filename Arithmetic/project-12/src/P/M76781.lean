import P.M60413

noncomputable section

namespace w439130.w559789

open w439130.w469703 w439130.w057554 Polynomial Equiv
open Classical

namespace w526036

theorem w946305 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : v407895 D (x / y) = v407895 D x - v407895 D y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  unfold v407895
  rw [h]
  field_simp
  ring

theorem w972023 {B A N c a b a' o w802905 : Γ} (h : B * o ≤ a' * w802905)
    (h1 : a' * a * w802905 ^ 7 * c ≤ N) (hb : b ≤ A) (ha' : a' ≤ A) :
    B ^ 7 * (a * b * o ^ 7 * c) ≤ A ^ 7 * N := by
  calc B ^ 7 * (a * b * o ^ 7 * c) = b * (a * (B * o) ^ 7 * c) := by
        rw [mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc]
    _ ≤ b * (a * (a' * w802905) ^ 7 * c) :=
        mul_le_mul' le_rfl
          (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) le_rfl)
    _ = (b * a' ^ 6) * (a' * a * w802905 ^ 7 * c) := by
        rw [mul_pow, show a' ^ 7 = a' ^ 6 * a' by rw [← pow_succ]]
        simp only [mul_comm, mul_left_comm, mul_assoc]
    _ ≤ (A * A ^ 6) * N := mul_le_mul' (mul_le_mul' hb (pow_le_pow_left₀ zero_le ha' 6)) h1
    _ = A ^ 7 * N := by rw [← pow_succ']

theorem w536443 {B A N c a b a' b' o w802905 w538570 : Γ} (h : B * o ≤ max (a' * w802905) (b' * w538570))
    (h1 : a' * a * w802905 ^ 7 * c ≤ N) (h2 : b' * b * w538570 ^ 7 * c ≤ N) (ha : a ≤ A) (hb : b ≤ A)
    (ha' : a' ≤ A) (hb' : b' ≤ A) : B ^ 7 * (a * b * o ^ 7 * c) ≤ A ^ 7 * N := by
  rcases max_choice (a' * w802905) (b' * w538570) with hm | hm <;> rw [hm] at h
  · exact w972023 h h1 hb ha'
  · rw [mul_comm a b]
    exact w972023 h h2 ha hb'

theorem w329956 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : w897359 D u) :
    w (u 0 + u 1) ^ 7 * f670928 D w u ≤ n746359 w u ^ 7 * o153732 D w u := by
  have w713276 := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  obtain ⟨l, hl⟩ : ∃ l : Fin 4 → F, ∀ i, v407895 D (u i) = l i := ⟨fun i => v407895 D (u i), fun _ => rfl⟩
  have hD : u 0 * l 0 + u 1 * l 1 + u 2 * l 2 + u 3 * l 3 = 0 := by
    have e : ∀ i, u i * l i = D (u i) := fun i => by
      rw [← hl i, v407895, mul_div_cancel₀ _ (w713276 i)]
    rw [e, e, e, e, ← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hom : ∀ i j, v407895 D (u i / u j) = l i - l j := fun i j => by
    rw [w946305 D (w713276 i) (w713276 j), hl, hl]
  set A := n746359 w u with w948971
  have hle : ∀ i, w (u i) ≤ A := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hpp : ∀ i j, pp D w u i j = w (u i) * w (u j) * w (l i - l j) ^ 7 * (A ^ 2)⁻¹ := by
    intro i j
    simp only [pp]
    rw [hom, map_mul, map_mul, map_pow, div_eq_mul_inv]
  have hsym : ∀ i j, pp D w u i j = pp D w u j i := by
    intro i j
    rw [hpp, hpp, Valuation.map_sub_swap w (l i) (l j), mul_comm (w (u i))]
  have w254759 : pp D w u 0 1 ≤ o153732 D w u := le_max_left _ _
  have h23 : pp D w u 2 3 ≤ o153732 D w u := le_max_right _ _
  have w754179 : pp D w u 1 0 ≤ o153732 D w u := hsym 0 1 ▸ w254759
  have h32 : pp D w u 3 2 ≤ o153732 D w u := hsym 2 3 ▸ h23
  have hdiag : ∀ i, pp D w u i i ≤ o153732 D w u := fun i => by
    rw [hpp, sub_self, map_zero, zero_pow (by norm_num), mul_zero, zero_mul]
    exact zero_le
  have hB : w (u 0 + u 1) ≤ A := le_trans (Valuation.map_add w _ _) (max_le (hle 0) (hle 1))
  have w740289 : ∀ i j, pp D w u i j ≤ o153732 D w u →
      w (u 0 + u 1) ^ 7 * pp D w u i j ≤ A ^ 7 * o153732 D w u := fun i j h =>
    mul_le_mul' (pow_le_pow_left₀ zero_le hB 7) h
  have w168253 : ∀ i i' j j' : Fin 4, u i + u i' = u 0 + u 1 →
      u i * l i + u i' * l i' + u j * l j + u j' * l j' = 0 →
      u i + u i' + u j + u j' = 0 →
      pp D w u i' i ≤ o153732 D w u → pp D w u j' j ≤ o153732 D w u →
      w (u 0 + u 1) ^ 7 * pp D w u i j ≤ A ^ 7 * o153732 D w u := by
    intro i i' j j' hb w785565 hs hi hj
    have w759487 : (u 0 + u 1) * (l i - l j) = -(u i' * (l i' - l i) + u j' * (l j' - l j)) := by
      rw [← hb]; linear_combination w785565 - l j * hs
    have w573381 : w (u 0 + u 1) * w (l i - l j) ≤
        max (w (u i') * w (l i' - l i)) (w (u j') * w (l j' - l j)) := by
      rw [← map_mul, ← map_mul, ← map_mul, w759487, Valuation.map_neg]
      exact Valuation.map_add w _ _
    rw [hpp] at hi hj ⊢
    exact w536443 w573381 hi hj (hle i) (hle j) (hle i') (hle j')
  have w227430 := w168253 1 0 3 2 (add_comm _ _) (by linear_combination hD) (by linear_combination hsum)
    w254759 h23
  have w177847 := w168253 0 1 3 2 rfl (by linear_combination hD) (by linear_combination hsum) w754179 h23
  have w903376 := w168253 1 0 2 3 (add_comm _ _) (by linear_combination hD) (by linear_combination hsum)
    w254759 h32
  have w058862 := w168253 0 1 2 3 rfl (by linear_combination hD) (by linear_combination hsum) w754179 h32
  have key : ∀ c : Fin 4 × Fin 4, w (u 0 + u 1) ^ 7 * pp D w u c.1 c.2 ≤ A ^ 7 * o153732 D w u := by
    rintro ⟨i, j⟩
    have h4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    rcases h4 i with rfl | rfl | rfl | rfl <;> rcases h4 j with rfl | rfl | rfl | rfl
    · exact w740289 _ _ (hdiag 0)
    · exact w740289 _ _ w254759
    · exact w058862
    · exact w177847
    · exact w740289 _ _ w754179
    · exact w740289 _ _ (hdiag 1)
    · exact w903376
    · exact w227430
    · rw [hsym 2 0]; exact w058862
    · rw [hsym 2 1]; exact w903376
    · exact w740289 _ _ (hdiag 2)
    · exact w740289 _ _ h23
    · rw [hsym 3 0]; exact w177847
    · rw [hsym 3 1]; exact w227430
    · exact w740289 _ _ h32
    · exact w740289 _ _ (hdiag 3)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have hep : f670928 D w u = pp D w u c.1 c.2 := hc
  rw [hep]
  exact key c

theorem w201194 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x : F} (hx : x ≠ 0) : D x = x * v407895 D x := by
  unfold v407895; field_simp

theorem w190808 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : v407895 D (x / y) = v407895 D x - v407895 D y := by
  unfold v407895
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem w180604 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : v407895 D (-x) = v407895 D x := by
  unfold v407895; rw [map_neg, neg_div_neg_eq]

theorem w466039 {s β N L B J E n : Γ} (hs1 : s < 1) (hβ : 0 < β) (w761064 : β < s)
    (hB : B ≤ max (s * N) (β * L)) (hE : E = s * L ^ 7) (hn : n = max (s * s * N ^ 7) (B ^ 7))
    (w425667 : n < E) (hpos : 0 < E * n) (w038255 : β ^ 7 * E ^ 2 / s ^ 5 ≤ E * n)
    (hjs : (J ^ 7 / s ^ 5) ^ 2 ≤ E * n) :
    n = s * s * N ^ 7 ∧ 0 < L ∧ 0 < N ∧ J ^ 2 < L * s * N ∧ B ^ 2 < L * s * N ∧
      β ^ 2 * L ^ 2 < L * s * N ∧ β * L * B < L * s * N := by
  have hs0 : 0 < s := hβ.trans w761064
  have hsne : s ≠ 0 := hs0.ne'
  have w404728 : β ≠ 0 := hβ.ne'
  have w052936 : E * n ≠ 0 := hpos.ne'
  have w076856 : E ≠ 0 := left_ne_zero_of_mul w052936
  have w143865 : n ≠ 0 := right_ne_zero_of_mul w052936
  have w262360 : L ≠ 0 := by
    rintro rfl
    exact w076856 (by rw [hE]; simp)
  have hLp : 0 < L := zero_lt_iff.2 w262360
  have w195375 : β < 1 := w761064.trans hs1
  have w456038 : β ^ 7 * E ≤ s ^ 5 * n := by
    rw [div_le_iff₀ (pow_pos hs0 5)] at w038255
    have e1 : β ^ 7 * E ^ 2 = (β ^ 7 * E) * E := by field_simp
    have e2 : E * n * s ^ 5 = (s ^ 5 * n) * E := by field_simp
    rw [e1, e2] at w038255
    exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 w076856)).1 w038255
  have w696009 : s ^ 5 < s := by
    have : s ^ 5 = s * s ^ 4 := by field_simp
    rw [this]
    calc s * s ^ 4 < s * 1 := mul_lt_mul_of_pos_left (pow_lt_one₀ zero_le (hs1) (by norm_num)) hs0
      _ = s := mul_one s
  have hnn : n = s * s * N ^ 7 := by
    rw [hn]
    refine max_eq_left ?_
    rcases le_max_iff.1 hB with hB1 | hB1
    ·
      have a1 : B ^ 7 ≤ (s * N) ^ 7 := pow_le_pow_left₀ zero_le hB1 7
      have a2 : (s * N) ^ 7 = (s * s * N ^ 7) * s ^ 5 := by field_simp
      rw [a2] at a1
      exact a1.trans (mul_le_of_le_one_right' (pow_le_one₀ zero_le hs1.le))
    ·
      by_contra h
      have h' : n = B ^ 7 := by rw [hn, max_eq_right (le_of_not_ge h)]
      have a1 : n ≤ (β * L) ^ 7 := by rw [h']; exact pow_le_pow_left₀ zero_le hB1 7
      have a2 : β ^ 7 * E ≤ β ^ 7 * (s ^ 5 * L ^ 7) := by
        calc β ^ 7 * E ≤ s ^ 5 * n := w456038
          _ ≤ s ^ 5 * (β * L) ^ 7 := mul_le_mul' le_rfl a1
          _ = β ^ 7 * (s ^ 5 * L ^ 7) := by field_simp
      have a3 : E ≤ s ^ 5 * L ^ 7 := (mul_le_mul_iff_of_pos_left (pow_pos hβ 7)).1 a2
      rw [hE] at a3
      have w560602 : s ^ 5 * L ^ 7 < s * L ^ 7 := mul_lt_mul_of_pos_right w696009 (pow_pos hLp 7)
      exact absurd a3 (not_le.2 w560602)
  have w595136 : N ≠ 0 := by
    rintro rfl
    exact w143865 (by rw [hnn]; simp)
  have w291740 : 0 < N := zero_lt_iff.2 w595136
  have hM : 0 < L * s * N := mul_pos (mul_pos hLp hs0) w291740
  have w475049 : β ^ 7 * L ^ 7 ≤ s ^ 6 * N ^ 7 := by
    have a1 : s * (β ^ 7 * L ^ 7) ≤ s * (s ^ 6 * N ^ 7) := by
      calc s * (β ^ 7 * L ^ 7) = β ^ 7 * E := by rw [hE]; field_simp
        _ ≤ s ^ 5 * n := w456038
        _ = s * (s ^ 6 * N ^ 7) := by rw [hnn]; field_simp
    exact (mul_le_mul_iff_of_pos_left hs0).1 a1
  have w794384 : β ^ 2 * L ^ 2 < L * s * N := by
    refine lt_of_pow_lt_pow_left' 7 ?_
    have w616095 : β ^ 7 < s := (pow_le_of_le_one zero_le w195375.le (by norm_num)).trans_lt w761064
    calc (β ^ 2 * L ^ 2) ^ 7 = (β ^ 7 * L ^ 7) * (β ^ 7 * L ^ 7) := by field_simp
      _ ≤ (s ^ 6 * N ^ 7) * (β ^ 7 * L ^ 7) := mul_le_mul' w475049 le_rfl
      _ = (s ^ 6 * N ^ 7 * L ^ 7) * β ^ 7 := by field_simp
      _ < (s ^ 6 * N ^ 7 * L ^ 7) * s :=
          mul_lt_mul_of_pos_left w616095
            (mul_pos (mul_pos (pow_pos hs0 6) (pow_pos w291740 7)) (pow_pos hLp 7))
      _ = (L * s * N) ^ 7 := by field_simp
  have w482950 : B < L := by
    refine lt_of_pow_lt_pow_left' 7 ?_
    calc B ^ 7 ≤ n := by rw [hn]; exact le_max_right _ _
      _ < E := w425667
      _ = s * L ^ 7 := hE
      _ ≤ L ^ 7 := mul_le_of_le_one_left' hs1.le
  have hsN : 0 < s * N := mul_pos hs0 w291740
  have w347809 : B ^ 2 < L * s * N := by
    rcases le_max_iff.1 hB with hB1 | hB1
    · calc B ^ 2 = B * B := pow_two B
        _ ≤ B * (s * N) := mul_le_mul' le_rfl hB1
        _ < L * (s * N) := mul_lt_mul_of_pos_right w482950 hsN
        _ = L * s * N := (mul_assoc _ _ _).symm
    · calc B ^ 2 ≤ (β * L) ^ 2 := pow_le_pow_left₀ zero_le hB1 2
        _ = β ^ 2 * L ^ 2 := mul_pow _ _ _
        _ < L * s * N := w794384
  have w513829 : J ^ 2 < L * s * N := by
    refine lt_of_pow_lt_pow_left' 7 ?_
    rw [div_pow, div_le_iff₀ (pow_pos (pow_pos hs0 5) 2), hE, hnn] at hjs
    have w940935 : s ^ 6 < 1 := pow_lt_one₀ zero_le hs1 (by norm_num)
    calc (J ^ 2) ^ 7 = (J ^ 7) ^ 2 := by field_simp
      _ ≤ s * L ^ 7 * (s * s * N ^ 7) * (s ^ 5) ^ 2 := hjs
      _ = (L * s * N) ^ 7 * s ^ 6 := by field_simp
      _ < (L * s * N) ^ 7 * 1 := mul_lt_mul_of_pos_left w940935 (pow_pos hM 7)
      _ = (L * s * N) ^ 7 := mul_one _
  have w328641 : β * L * B < L * s * N := by
    rcases le_max_iff.1 hB with hB1 | hB1
    · calc β * L * B ≤ β * L * (s * N) := mul_le_mul' le_rfl hB1
        _ = β * (L * s * N) := by field_simp
        _ < 1 * (L * s * N) := mul_lt_mul_of_pos_right w195375 hM
        _ = L * s * N := one_mul _
    · calc β * L * B ≤ β * L * (β * L) := mul_le_mul' le_rfl hB1
        _ = β ^ 2 * L ^ 2 := by field_simp
        _ < L * s * N := w794384
  exact ⟨hnn, hLp, w291740, w513829, w347809, w794384, w328641⟩

theorem w383192 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    calc w (u i) = w ((u ∘ σ) (σ.symm i)) := by simp
      _ ≤ n746359 w (u ∘ σ) := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))

theorem w259260 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [w383192]; rfl

theorem w673960 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) : f670928 D w (u ∘ σ) = f670928 D w u := by
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w259260]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    calc pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
          rw [w259260]; simp
      _ ≤ f670928 D w (u ∘ σ) := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
          (Finset.mem_univ (σ.symm c.1, σ.symm c.2))

theorem w820947 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w897359 D u) (σ : Equiv.Perm (Fin 4)) : w897359 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  w727026 := by
    obtain ⟨i, j, h⟩ := hu.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w120589 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (h2 : (2 : F) ≠ 0)
    (w713276 : ∀ i, u i ≠ 0) (w055743 : u 0 + u 1 ≠ 0) (hsum : u 0 + u 1 + u 2 + u 3 = 0)
    (hδ : v090508 2 w δ) (hq : w702175 w δ q) (hN : w623087 D w u) (h13 : w (u 1) < w (u 3))
    (hz : w450672 D w δ u = (f670928 D w u * o153732 D w u) ^ 7) (hpos : 0 < f670928 D w u * o153732 D w u)
    (hep : f670928 D w u ≤ pp D w u 1 3) :
    (f670928 D w u * o153732 D w u) ^ 7 ≤ v885041 w u (w057948 D δ q u / u 0) := by
  have h0 := w713276 0
  have h1 := w713276 1
  have h2' := w713276 2
  have h3 := w713276 3
  have w466624 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 h3
  have hbs : u 0 + u 1 = -(u 2 + u 3) := by linear_combination hsum
  have hbw : w (u 0 + u 1) = w (u 2 + u 3) := by rw [hbs, Valuation.map_neg]
  have w254759 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hbw ▸ hN.2.2)
  have hnA : n746359 w u = w (u 3) := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_)
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact (w254759.trans_lt h13).le
    · exact h13.le
    · exact h23.le
    · exact le_rfl
    · omega
  have w190203 : w (u 0 / u 3) = w (u 1 / u 3) := by rw [map_div₀, map_div₀, w254759]
  have w423175 : w (u 2 / u 3) = 1 := by rw [map_div₀, h23, div_self w466624]
  have w550909 : w (u 0 / u 1) = 1 := by
    rw [map_div₀, w254759, div_self ((Valuation.ne_zero_iff w).2 h1)]
  have hs1 : w (u 1 / u 3) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 w466624)]; exact h13
  have w814361 : 0 < w ((u 0 + u 1) / u 3) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (div_ne_zero w055743 h3))
  have w761064 : w ((u 0 + u 1) / u 3) < w (u 1 / u 3) := by
    rw [map_div₀, map_div₀]
    exact (div_lt_div_iff_of_pos_right (zero_lt_iff.2 w466624)).2 hN.2.1
  have hpp : ∀ i j, pp D w u i j =
      w (u i / u 3) * w (u j / u 3) * w (v407895 D (u i) - v407895 D (u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [hnA, w190808 D (w713276 i) (w713276 j)]
    simp only [map_div₀, map_mul, map_pow]
    field_simp
  have hE : f670928 D w u = w (u 1 / u 3) * w (v407895 D (u 1) - v407895 D (u 3)) ^ 7 := by
    apply le_antisymm
    · rw [hpp, div_self h3, map_one, mul_one] at hep; exact hep
    · have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (1, 3))
      rw [hpp, div_self h3, map_one, mul_one] at this; exact this
  have hn : o153732 D w u = max (w (u 1 / u 3) * w (u 1 / u 3) * w (v407895 D (u 0) - v407895 D (u 1)) ^ 7)
      (w (v407895 D (u 2) - v407895 D (u 3)) ^ 7) := by
    unfold o153732; rw [hpp, hpp, w190203, w423175, div_self h3, map_one, one_mul, one_mul]
  have w342208 : u 2 * v407895 D (u 2) = -(u 0 * v407895 D (u 0) + u 1 * v407895 D (u 1) + u 3 * v407895 D (u 3)) := by
    rw [← w201194 D h2', ← w201194 D h0, ← w201194 D h1,
      ← w201194 D h3]
    have : u 2 = -(u 0 + u 1 + u 3) := by linear_combination hsum
    rw [this, map_neg, map_add, map_add]
  have w994911 : v407895 D ((u 0 + u 1) / u 3) =
      (u 0 * v407895 D (u 0) + u 1 * v407895 D (u 1)) / (u 0 + u 1) - v407895 D (u 3) := by
    rw [w190808 D w055743 h3, ← w201194 D h0, ← w201194 D h1, ← map_add]
    rfl
  have w499321 : u 2 / u 3 * (v407895 D (u 2) - v407895 D (u 3)) =
      -(u 0 / u 3 * (v407895 D (u 0) - v407895 D (u 1))) - (u 0 + u 1) / u 3 * (v407895 D (u 1) - v407895 D (u 3)) := by
    field_simp
    linear_combination w342208 - v407895 D (u 3) * hsum
  have w826361 : (u 0 + u 1) / u 3 * v407895 D ((u 0 + u 1) / u 3) =
      -(u 2 / u 3 * (v407895 D (u 2) - v407895 D (u 3))) := by
    rw [w994911]
    field_simp
    linear_combination w342208 - v407895 D (u 3) * hsum
  have hB : w (v407895 D (u 2) - v407895 D (u 3)) ≤ max (w (u 1 / u 3) * w (v407895 D (u 0) - v407895 D (u 1)))
      (w ((u 0 + u 1) / u 3) * w (v407895 D (u 1) - v407895 D (u 3))) := by
    have := congrArg w w499321
    rw [map_mul, w423175, one_mul] at this
    rw [this]
    refine (Valuation.map_sub w _ _).trans (max_le_max (le_of_eq ?_) (le_of_eq ?_))
    · rw [Valuation.map_neg, map_mul, w190203]
    · rw [map_mul]
  have w890153 : v081207 w u = w (u 1 / u 3) := by
    unfold v081207; rw [hnA, w254759, max_self, h23, max_self, min_eq_left h13.le, map_div₀]
  unfold w450672 at hz
  have w038255 := (le_max_of_le_left (le_max_right _ _)).trans hz.le
  have hjs := (le_max_of_le_right (le_max_right _ _)).trans hz.le
  rw [pow_le_pow_iff_left₀ zero_le zero_le (by norm_num), hnA, ← map_div₀, w890153] at w038255
  rw [show w541482 D w δ u ^ 14 = (w541482 D w δ u ^ 2) ^ 7 by rw [← pow_mul],
    pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)] at hjs
  have w473645 : w541482 D w δ u = w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 /
      w (u 1 / u 3) ^ 5 := by
    unfold w541482
    simp only [hN, ↓reduceIte]
    rw [hnA, ← map_pow w (u 3), ← map_mul]
    have : (∏ i, u i) * w793085 D δ u ^ 7 * u 3 ^ 3 =
        ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 / (u 1 / u 3) ^ 5 *
          (u 0 / u 1 * (u 2 / u 3)) := by
      unfold w793085; rw [Fin.prod_univ_four]; field_simp
    rw [this, map_mul, map_mul, w550909, w423175, mul_one, mul_one, map_div₀, map_pow, map_pow]
  rw [w473645] at hjs
  obtain ⟨hnn, hLp, w291740, w513829, w347809, w794384, w328641⟩ :=
    w466039 hs1 w814361 w761064 hB hE hn hN.1 hpos w038255 hjs
  have w262360 : v407895 D (u 1) - v407895 D (u 3) ≠ 0 := (Valuation.ne_zero_iff w).1 hLp.ne'
  have w595136 : v407895 D (u 0) - v407895 D (u 1) ≠ 0 := (Valuation.ne_zero_iff w).1 w291740.ne'
  have hT : (u 0 + u 1) / u 3 * (v407895 D ((u 0 + u 1) / u 3) - (v407895 D (u 1) - v407895 D (u 3))) =
      u 0 / u 3 * (v407895 D (u 0) - v407895 D (u 1)) := by
    rw [w994911]; field_simp; ring
  have hU : -u 1 / u 3 = -(u 1 / u 3) := neg_div _ _
  have w190741 : v407895 D (-u 1 / u 3) = v407895 D (u 1) - v407895 D (u 3) := by
    rw [hU, w180604, w190808 D h1 h3]
  have w156631 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero w055743 h3
  have w076920 : u 1 / u 3 ≠ 0 := div_ne_zero h1 h3
  have hUne : -u 1 / u 3 ≠ 0 := by rw [hU]; exact neg_ne_zero.2 w076920
  have w347625 : w ((u 0 + u 1) / u 3 * v407895 D ((u 0 + u 1) / u 3)) = w (v407895 D (u 2) - v407895 D (u 3)) := by
    rw [w826361, Valuation.map_neg, map_mul, w423175, one_mul]
  have w522544 : δ 0 = 0 := by
    have := hδ.mul 0 0
    simpa using this
  have w943137 : w (δ (u 1 / u 3) + δ (-(u 1 / u 3))) ≤ w 2 * w (u 1 / u 3) := by
    have := hδ.add (u 1 / u 3) (-(u 1 / u 3))
    rw [add_neg_cancel, w522544, Valuation.map_neg, max_self,
      show (0 : F) - δ (u 1 / u 3) - δ (-(u 1 / u 3)) = -(δ (u 1 / u 3) + δ (-(u 1 / u 3))) by ring,
      Valuation.map_neg] at this
    simpa using this
  have w810908 : (u 0 + u 1) / u 3 * w403562 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) =
      (u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) -
        (δ (u 1 / u 3) + δ (-(u 1 / u 3))) * D ((u 0 + u 1) / u 3) / (2 * (u 1 / u 3)) := by
    rw [hU]; unfold w403562 symbol; rw [map_neg]; field_simp; ring
  have w503105 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have w303204 : w ((u 0 + u 1) / u 3 * w403562 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
        (w (v407895 D (u 2) - v407895 D (u 3))) := by
    rw [w810908]
    refine (Valuation.map_sub w _ _).trans (max_le_max le_rfl ?_)
    rw [map_div₀, map_mul, map_mul, w201194 D w156631, w347625,
      div_le_iff₀ (zero_lt_iff.2 (mul_ne_zero w503105 ((Valuation.ne_zero_iff w).2 w076920)))]
    calc _ ≤ w 2 * w (u 1 / u 3) * w (v407895 D (u 2) - v407895 D (u 3)) := mul_le_mul' w943137 le_rfl
      _ = w (v407895 D (u 2) - v407895 D (u 3)) * (w 2 * w (u 1 / u 3)) := mul_comm _ _
  set M := w (v407895 D (u 1) - v407895 D (u 3)) * w (u 1 / u 3) * w (v407895 D (u 0) - v407895 D (u 1)) with hM
  have w646646 : M ≠ 0 := (mul_pos (mul_pos hLp (w814361.trans w761064)) w291740).ne'
  have e1 : w (((u 0 + u 1) / u 3 * w403562 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) < M := by
    rw [map_pow]
    rcases le_max_iff.1 w303204 with h | h
    · exact (pow_le_pow_left₀ zero_le h 2).trans_lt w513829
    · exact (pow_le_pow_left₀ zero_le h 2).trans_lt w347809
  have e2 : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 *
      ((u 0 + u 1) / u 3 * v407895 D ((u 0 + u 1) / u 3)) ^ 2) < M := by
    rw [map_mul, map_pow (w) ((u 0 + u 1) / u 3 * v407895 D ((u 0 + u 1) / u 3)), w347625]
    refine lt_of_le_of_lt ?_ w347809
    refine mul_le_of_le_one_left' ?_
    rw [map_div₀, map_pow,
      div_le_one₀ (pow_pos (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hUne)) 2)]
    exact hq.bound _
  have w694113 : w (q ((u 0 + u 1) / u 3) * (v407895 D (u 1) - v407895 D (u 3)) ^ 2) < M := by
    rw [map_mul, map_pow]
    refine lt_of_le_of_lt ?_ w794384
    exact mul_le_mul' (hq.bound _) le_rfl
  have w033666 : w ((u 0 + u 1) / u 3 * (v407895 D (u 1) - v407895 D (u 3)) *
      ((u 0 + u 1) / u 3 * v407895 D ((u 0 + u 1) / u 3))) < M := by
    rw [map_mul, map_mul, w347625]; exact w328641
  have w738511 : w ((u 0 + u 1) / u 3 * (v407895 D (u 1) - v407895 D (u 3)) *
      (v407895 D ((u 0 + u 1) / u 3) - (v407895 D (u 1) - v407895 D (u 3)))) = M := by
    rw [show ∀ x y z : F, x * y * z = y * (x * z) from fun x y z => by ring, hT, map_mul, map_mul,
      w190203, hM, mul_assoc]
  have hnum : w057948 D δ q u = ((u 0 + u 1) / u 3 * (v407895 D (u 1) - v407895 D (u 3)) *
      (v407895 D ((u 0 + u 1) / u 3) - (v407895 D (u 1) - v407895 D (u 3))) +
      ((((u 0 + u 1) / u 3 * w403562 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
        q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * ((u 0 + u 1) / u 3 * v407895 D ((u 0 + u 1) / u 3)) ^ 2 +
        q ((u 0 + u 1) / u 3) * (v407895 D (u 1) - v407895 D (u 3)) ^ 2) +
        (u 0 + u 1) / u 3 * (v407895 D (u 1) - v407895 D (u 3)) *
          ((u 0 + u 1) / u 3 * v407895 D ((u 0 + u 1) / u 3)))) / (1 + (u 0 + u 1) / u 3) ^ 2 := by
    simp only [w057948, v489398, w190741]
    congr 1
    field_simp
    ring
  have h1b : w (1 + (u 0 + u 1) / u 3) = 1 := by
    rw [show 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) by field_simp; linear_combination hsum,
      Valuation.map_neg, w423175]
  have w291673 : w (w057948 D δ q u) = M := by
    rw [hnum, map_div₀, map_pow, h1b, one_pow, div_one, Valuation.map_add_eq_of_lt_left w, w738511]
    rw [w738511]
    exact Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w e1 e2) w694113) w033666
  have w415328 : w ((v407895 D (u 1) - v407895 D (u 3)) * (u 0 / u 3 * (v407895 D (u 0) - v407895 D (u 1)))) = M := by
    rw [map_mul, map_mul, w190203, hM, mul_assoc]
  have w172530 : (v407895 D (u 1) - v407895 D (u 3)) * (u 0 / u 3 * (v407895 D (u 0) - v407895 D (u 1))) ≠ 0 :=
    mul_ne_zero w262360 (mul_ne_zero (div_ne_zero h0 h3) w595136)
  have hr : w (w057948 D δ q u /
      ((v407895 D (u 1) - v407895 D (u 3)) * (u 0 / u 3 * (v407895 D (u 0) - v407895 D (u 1))))) = 1 := by
    rw [map_div₀, w291673, w415328, div_self w646646]
  have w759487 : (∏ i, u i) ^ 2 * (w057948 D δ q u / u 0) ^ 7 / u 0 =
      (u 1 / u 3 * (v407895 D (u 1) - v407895 D (u 3)) ^ 7) *
        (u 0 / u 3 * (u 1 / u 3) * (v407895 D (u 0) - v407895 D (u 1)) ^ 7) * (u 2 / u 3) ^ 2 *
        (w057948 D δ q u /
          ((v407895 D (u 1) - v407895 D (u 3)) * (u 0 / u 3 * (v407895 D (u 0) - v407895 D (u 1))))) ^ 7 := by
    rw [Fin.prod_univ_four]; field_simp
  unfold v885041
  rw [w759487, map_mul, map_pow w (w057948 D δ q u / _) 7, hr, one_pow, mul_one, map_mul,
    map_pow w (u 2 / u 3) 2, w423175, one_pow, mul_one, hE, hnn]
  apply le_of_eq
  simp only [map_mul, map_pow, w190203]

theorem w097956 (hA : w851393) (hS : v652425) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : v090508 2 w δ) (hq : w702175 w δ q) (hL : w135607 D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : w623087 D w u) (h13 : w (u 1) < w (u 3)) (hR : w492462 D w δ u = (f670928 D w u * o153732 D w u) ^ 7) :
    False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have w279899 : (2 : F) ≠ 0 := two_ne_zero
  have w047883 := hS K F D u hu w δ q h2 hδ hq
  have w512847 : w492462 D w δ u = w450672 D w δ u := w047883.2.2 hnn
  have hpos : 0 < f670928 D w u * o153732 D w u := by
    refine zero_lt_iff.2 fun h0 => w047883.1 ?_
    rw [hR, h0]; exact zero_pow (by norm_num)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rw [Fin.sum_univ_four] at this; exact this
  have w466624 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu.ne 3)
  have hbw : w (u 0 + u 1) = w (u 2 + u 3) := by
    rw [show u 0 + u 1 = -(u 2 + u 3) by linear_combination hsum, Valuation.map_neg]
  have w254759 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hbw ▸ hN.2.2)
  have hnA : n746359 w u = w (u 3) := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_)
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact (w254759.trans_lt h13).le
    · exact h13.le
    · exact h23.le
    · exact le_rfl
    · omega
  have hpp : ∀ i j, pp D w u i j =
      w (u i / u 3) * w (u j / u 3) * w (v407895 D (u i) - v407895 D (u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [hnA, w190808 D (hu.ne i) (hu.ne j)]
    simp only [map_div₀, map_mul, map_pow]
    field_simp
  have hle : ∀ k, w (u k / u 3) ≤ 1 := fun k => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 w466624), ← hnA]
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  have ha : ∀ i j, pp D w u i j ≤
      max (w (u i / u 3) * w (v407895 D (u i) - v407895 D (u 3)) ^ 7)
        (w (u j / u 3) * w (v407895 D (u j) - v407895 D (u 3)) ^ 7) := by
    intro i j
    rw [hpp]
    have hm : w (v407895 D (u i) - v407895 D (u j)) ≤
        max (w (v407895 D (u i) - v407895 D (u 3))) (w (v407895 D (u j) - v407895 D (u 3))) := by
      have := Valuation.map_sub w (v407895 D (u i) - v407895 D (u 3)) (v407895 D (u j) - v407895 D (u 3))
      rwa [sub_sub_sub_cancel_right] at this
    rcases le_max_iff.1 hm with h | h
    · refine le_max_of_le_left ?_
      calc _ ≤ w (u i / u 3) * w (u j / u 3) * w (v407895 D (u i) - v407895 D (u 3)) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = w (u j / u 3) * (w (u i / u 3) * w (v407895 D (u i) - v407895 D (u 3)) ^ 7) := by ac_rfl
        _ ≤ 1 * (w (u i / u 3) * w (v407895 D (u i) - v407895 D (u 3)) ^ 7) := mul_le_mul' (hle j) le_rfl
        _ = _ := one_mul _
    · refine le_max_of_le_right ?_
      calc _ ≤ w (u i / u 3) * w (u j / u 3) * w (v407895 D (u j) - v407895 D (u 3)) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = w (u i / u 3) * (w (u j / u 3) * w (v407895 D (u j) - v407895 D (u 3)) ^ 7) := by ac_rfl
        _ ≤ 1 * (w (u j / u 3) * w (v407895 D (u j) - v407895 D (u 3)) ^ 7) := mul_le_mul' (hle i) le_rfl
        _ = _ := one_mul _
  have hp3 : ∀ k, pp D w u k 3 = w (u k / u 3) * w (v407895 D (u k) - v407895 D (u 3)) ^ 7 := fun k => by
    rw [hpp, div_self (hu.ne 3), map_one, mul_one]
  have hak : ∀ k, w (u k / u 3) * w (v407895 D (u k) - v407895 D (u 3)) ^ 7 ≤
      max (max (pp D w u 1 3) (pp D w u 0 3)) (o153732 D w u) := by
    intro k
    rw [← hp3]
    rcases k with ⟨_ | _ | _ | _ | n, hn⟩
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
    · refine le_of_eq_of_le ?_ zero_le
      show pp D w u 3 3 = 0
      rw [hpp, sub_self]; simp
    · omega
  have w990078 : f670928 D w u ≤ max (pp D w u 1 3) (pp D w u 0 3) := by
    have h : f670928 D w u ≤ max (max (pp D w u 1 3) (pp D w u 0 3)) (o153732 D w u) :=
      Finset.sup_le fun c _ => (ha c.1 c.2).trans (max_le (hak _) (hak _))
    rcases le_max_iff.1 h with h' | h'
    · exact h'
    · exact absurd h' (not_le.2 hnn)
  have hz : w450672 D w δ u = (f670928 D w u * o153732 D w u) ^ 7 := w512847.symm.trans hR
  rcases le_total (pp D w u 0 3) (pp D w u 1 3) with hc | hc
  · have w114118 : f670928 D w u ≤ pp D w u 1 3 := w990078.trans (max_le le_rfl hc)
    have key := w120589 D w δ q u w279899 hu.ne (hu.off 0 1 (by decide)) hsum hδ hq hN h13 hz
      hpos w114118
    have w800715 := hL (Equiv.refl _) (w057948 D δ q u / u 0) (Or.inl ⟨hN, rfl⟩)
    change v885041 w u (w057948 D δ q u / u 0) < w492462 D w δ u at w800715
    rw [hR] at w800715
    exact absurd key (not_le.2 w800715)
  · have e0 : swap (0 : Fin 4) 1 0 = 1 := swap_apply_left _ _
    have e1 : swap (0 : Fin 4) 1 1 = 0 := swap_apply_right _ _
    have e2 : swap (0 : Fin 4) 1 2 = 2 := swap_apply_of_ne_of_ne (by decide) (by decide)
    have w694113 : swap (0 : Fin 4) 1 3 = 3 := swap_apply_of_ne_of_ne (by decide) (by decide)
    have w961853 : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by rw [Function.comp_apply, e0]
    have hv1 : (u ∘ swap (0 : Fin 4) 1) 1 = u 0 := by rw [Function.comp_apply, e1]
    have w677075 : (u ∘ swap (0 : Fin 4) 1) 3 = u 3 := by rw [Function.comp_apply, w694113]
    have w401429 := w820947 hu (swap (0 : Fin 4) 1)
    have w822471 : f670928 D w (u ∘ swap (0 : Fin 4) 1) = f670928 D w u := w673960 D w u _
    have w217927 : o153732 D w (u ∘ swap (0 : Fin 4) 1) = o153732 D w u := by
      unfold o153732
      rw [w259260, w259260, e0, e1, e2, w694113, hpp 1 0, hpp 0 1,
        Valuation.map_sub_swap w (v407895 D (u 1))]
      congr 1
      ac_rfl
    have w606045 : w623087 D w (u ∘ swap (0 : Fin 4) 1) := by
      refine ⟨by rw [w822471, w217927]; exact hnn, ?_, ?_⟩
      · rw [w961853, hv1, add_comm, w254759]; exact hN.2.1
      · rw [w961853, hv1, w677075, add_comm]; exact hN.2.2
    have w243175 : w ((u ∘ swap (0 : Fin 4) 1) 1) < w ((u ∘ swap (0 : Fin 4) 1) 3) := by
      rw [hv1, w677075, w254759]; exact h13
    have w970961 := hS K F D (u ∘ swap (0 : Fin 4) 1) w401429 w δ q h2 hδ hq
    have w525928 : w450672 D w δ (u ∘ swap (0 : Fin 4) 1) =
        (f670928 D w (u ∘ swap (0 : Fin 4) 1) * o153732 D w (u ∘ swap (0 : Fin 4) 1)) ^ 7 := by
      rw [← w970961.2.2 w606045.1, w047883.2.1 (swap (0 : Fin 4) 1), hR, w822471, w217927]
    have w929566 : 0 < f670928 D w (u ∘ swap (0 : Fin 4) 1) * o153732 D w (u ∘ swap (0 : Fin 4) 1) := by
      rw [w822471, w217927]; exact hpos
    have w647096 : f670928 D w (u ∘ swap (0 : Fin 4) 1) ≤ pp D w (u ∘ swap (0 : Fin 4) 1) 1 3 := by
      rw [w822471, w259260, e1, w694113]; exact w990078.trans (max_le hc le_rfl)
    have w497699 : (u ∘ swap (0 : Fin 4) 1) 0 + (u ∘ swap (0 : Fin 4) 1) 1 +
        (u ∘ swap (0 : Fin 4) 1) 2 + (u ∘ swap (0 : Fin 4) 1) 3 = 0 := by
      have := w401429.eq; rw [Fin.sum_univ_four] at this; exact this
    have key := w120589 D w δ q (u ∘ swap (0 : Fin 4) 1) w279899 w401429.ne
      (w401429.off 0 1 (by decide)) w497699 hδ hq w606045 w243175 w525928 w929566 w647096
    have w800715 := hL (swap (0 : Fin 4) 1)
      (w057948 D δ q (u ∘ swap (0 : Fin 4) 1) / (u ∘ swap (0 : Fin 4) 1) 0) (Or.inl ⟨w606045, rfl⟩)
    rw [hR, ← w822471, ← w217927] at w800715
    exact absurd key (not_le.2 w800715)

theorem w282283 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
  · exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · calc w (u i) = w ((u ∘ σ) (σ.symm i)) := by simp
      _ ≤ n746359 w (u ∘ σ) := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ _)

theorem w035794 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [w282283]
  rfl

theorem w445472 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : f670928 D w (u ∘ σ) = f670928 D w u := by
  refine le_antisymm (Finset.sup_le fun c _ => ?_) (Finset.sup_le fun c _ => ?_)
  · show pp D w (u ∘ σ) c.1 c.2 ≤ f670928 D w u
    rw [w035794]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · show pp D w u c.1 c.2 ≤ f670928 D w (u ∘ σ)
    calc pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
          rw [w035794]; simp
      _ ≤ f670928 D w (u ∘ σ) :=
          Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
            (Finset.mem_univ (σ.symm c.1, σ.symm c.2))

theorem w098447 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (σ : Perm (Fin 4)) (hu : w897359 D u) : w897359 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  w727026 := by
    obtain ⟨i, j, h⟩ := hu.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w385032 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F} (σ : Perm (Fin 4))
    (w296263 : w492462 D w δ (u ∘ σ) = w492462 D w δ u) (hL : w135607 D w δ q u) :
    w135607 D w δ q (u ∘ σ) := by
  intro τ E hE
  rw [w296263]
  exact hL (σ * τ) E hE


theorem w635691 (hA : w851393) (hS : v652425) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : v090508 2 w δ) (hq : w702175 w δ q) (hL : w135607 D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : w623087 D w u) (h31 : w (u 3) < w (u 1)) (hR : w492462 D w δ u = (f670928 D w u * o153732 D w u) ^ 7) :
    False := by
  obtain ⟨-, hRs, -⟩ := hS K F D u hu w δ q h2 hδ hq
  have key : ∀ σ : Perm (Fin 4), σ 0 = 2 → σ 1 = 3 → σ 2 = 0 → σ 3 = 1 → False := by
    intro σ s0 s1 s2 w624511
    have hu' := w098447 σ hu
    have hep := w445472 D w u σ
    have hnn' : o153732 D w (u ∘ σ) = o153732 D w u := by
      unfold o153732
      rw [w035794, w035794, s0, s1, s2, w624511]
      exact max_comm _ _
    have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
    have hsum : w ((u ∘ σ) 0 + (u ∘ σ) 1) = w (u 0 + u 1) := by
      simp only [Function.comp_apply, s0, s1]
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination h4, Valuation.map_neg]
    have hN' : w623087 D w (u ∘ σ) := by
      unfold w623087 at hN ⊢
      refine ⟨by rw [hnn', hep]; exact hnn, ?_, ?_⟩
      · rw [hsum]; simpa only [Function.comp_apply, s1] using hN.2.2
      · rw [hsum]; simpa only [Function.comp_apply, w624511] using hN.2.1
    have w263271 : w ((u ∘ σ) 1) < w ((u ∘ σ) 3) := by
      simpa only [Function.comp_apply, s1, w624511] using h31
    have hR' : w492462 D w δ (u ∘ σ) = (f670928 D w (u ∘ σ) * o153732 D w (u ∘ σ)) ^ 7 := by
      rw [hRs σ, hep, hnn']; exact hR
    exact w097956 hA hS K F D (u ∘ σ) hu' w δ q h2 hδ hq (w385032 σ (hRs σ) hL)
      (by rw [hnn', hep]; exact hnn) hN' w263271 hR'
  exact key (swap 0 2 * swap 1 3) (by decide) (by decide) (by decide) (by decide)

theorem w800981 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : v407895 D (g / h) = D g / g - D h / h := by
  unfold v407895
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem w694581 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : v407895 D (-g) = v407895 D g := by
  unfold v407895; rw [map_neg, neg_div_neg_eq]


theorem w836946 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ) {x b : F}
    (hx : x ≠ 0) (hb : b ≠ 0) :
    w (b * w403562 D δ (-x) b - b * w403562 D δ x b) ≤ w (D b) := by
  have w279899 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at this
  have h0 : δ 0 = 0 := by
    have := hδ.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub] at this
    simpa using this
  have hs : w (δ (-x) + δ x) ≤ w 2 * w x := by
    have := hδ.add (-x) x
    rw [neg_add_cancel, h0, Valuation.map_neg, max_self,
      show (0 : F) - δ (-x) - δ x = -(δ (-x) + δ x) by ring, Valuation.map_neg] at this
    exact this
  have key : b * w403562 D δ (-x) b - b * w403562 D δ x b = -(δ (-x) + δ x) * D b / (2 * x) := by
    unfold w403562 symbol
    rw [map_neg]
    field_simp
    ring
  rw [key, map_div₀, map_mul, map_mul, Valuation.map_neg]
  have hpos : 0 < w 2 * w x := by
    exact mul_pos ((Valuation.pos_iff w).2 w279899) ((Valuation.pos_iff w).2 hx)
  rw [div_le_iff₀ hpos]
  calc w (δ (-x) + δ x) * w (D b) ≤ (w 2 * w x) * w (D b) := mul_le_mul' hs le_rfl
    _ = w (D b) * (w 2 * w x) := mul_comm _ _

theorem w699961 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (u : Fin 4 → F) (hu : w897359 D u) :
    D ((u 0 + u 1) / u 3) = -(u 2 / u 3) * v407895 D (u 2 / u 3) ∧
    (u 0 + u 1) / u 3 * v407895 D (u 1 / u 3) =
      -(u 2 / u 3) * v407895 D (u 2 / u 3) - u 0 / u 3 * v407895 D (u 0 / u 1) ∧
    w057948 D δ q u * (1 + (u 0 + u 1) / u 3) ^ 2 =
      ((u 0 + u 1) / u 3 * w403562 D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
      q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2 +
      q ((u 0 + u 1) / u 3) * v407895 D (u 1 / u 3) ^ 2 +
      (u 0 + u 1) / u 3 * v407895 D (u 1 / u 3) * D ((u 0 + u 1) / u 3) +
      v407895 D (u 1 / u 3) * (u 0 / u 3 * v407895 D (u 0 / u 1)) := by
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hb : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
    field_simp; linear_combination hsum
  have w826361 : D ((u 0 + u 1) / u 3) = -(u 2 / u 3) * v407895 D (u 2 / u 3) := by
    rw [hb, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold v407895; field_simp
  have hrel : (u 0 + u 1) / u 3 * v407895 D (u 1 / u 3) =
      -(u 2 / u 3) * v407895 D (u 2 / u 3) - u 0 / u 3 * v407895 D (u 0 / u 1) := by
    rw [w800981 D h1 h3, w800981 D h2 h3, w800981 D h0 h1]
    field_simp
    linear_combination u 1 * u 3 * hD - u 1 * D (u 3) * hsum
  refine ⟨w826361, hrel, ?_⟩
  have w055743 : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) h3
  have h1b : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    rw [hb]; intro h; apply h2; field_simp at h; linear_combination -h
  have hU : v407895 D (-u 1 / u 3) = v407895 D (u 1 / u 3) := by
    rw [neg_div, w694581]
  have w994911 : v407895 D ((u 0 + u 1) / u 3) = D ((u 0 + u 1) / u 3) / ((u 0 + u 1) / u 3) := rfl
  have w036682 : D ((u 0 + u 1) / u 3) - (u 0 + u 1) / u 3 * v407895 D (u 1 / u 3) =
      u 0 / u 3 * v407895 D (u 0 / u 1) := by
    rw [w826361, hrel]; ring
  unfold w057948 v489398
  simp only []
  rw [hU, w994911, div_mul_cancel₀ _ (pow_ne_zero 2 h1b)]
  set b := (u 0 + u 1) / u 3
  set o := v407895 D (u 1 / u 3)
  rw [← w036682]
  field_simp

theorem w576114 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hu : w897359 D u)
    (hδ : v090508 2 w δ) (hq : w702175 w δ q)
    (w240261 : ∀ i, w (u i) = w (u 3)) (hb : w (u 0 + u 1) < w (u 3))
    (hrp : w (v407895 D (u 2 / u 3)) ≤ w (v407895 D (u 0 / u 1)))
    (hpe : w (v407895 D (u 0 / u 1)) < w (v407895 D (u 1 / u 3)))
    (hp0 : 0 < w (v407895 D (u 0 / u 1)))
    (hx : w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 8 ≤
      w (v407895 D (u 1 / u 3)) * w (v407895 D (u 0 / u 1)) ^ 7) :
    w (w057948 D δ q u) = w (v407895 D (u 1 / u 3)) * w (v407895 D (u 0 / u 1)) := by
  obtain ⟨w826361, hrel, w354342⟩ := w699961 D δ q u hu
  have h3 := hu.ne 3
  have w330745 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 h3
  have hunit : ∀ i, w (u i / u 3) = 1 := fun i => by rw [map_div₀, w240261 i, div_self w330745]
  set p := w (v407895 D (u 0 / u 1)) with hp
  set r := w (v407895 D (u 2 / u 3)) with hr
  set e := w (v407895 D (u 1 / u 3)) with he
  set b := (u 0 + u 1) / u 3 with w860044
  have w055743 : b ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) h3
  have hwb : w b < 1 := by
    rw [w860044, map_div₀, div_lt_one₀ ((Valuation.pos_iff w).2 h3)]; exact hb
  have w281255 : w (1 + b) = 1 := Valuation.map_one_add_of_lt w hwb
  have he0 : 0 < e := lt_trans hp0 hpe
  have hep : 0 < e * p := mul_pos he0 hp0
  have w347625 : w (D b) = r := by
    rw [w826361, map_mul, Valuation.map_neg, hunit 2, one_mul]
  have hbe : w b * e ≤ p := by
    rw [he, ← map_mul, hrel]
    refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
    · rw [map_mul, Valuation.map_neg, hunit 2, one_mul]; exact hrp
    · rw [map_mul, hunit 0, one_mul]
  have hpp : p * p < e * p := mul_lt_mul_of_pos_right hpe hp0
  have w227885 : r * r < e * p := lt_of_le_of_lt (mul_le_mul' hrp hrp) hpp
  have hx2 : w (b * w403562 D δ (u 1 / u 3) b) ^ 2 < e * p := by
    refine lt_of_pow_lt_pow_left₀ 4 zero_le ?_
    rw [← pow_mul]
    refine lt_of_le_of_lt hx ?_
    have h3 : p ^ 3 < e ^ 3 := pow_lt_pow_left₀ hpe zero_le (by norm_num)
    have hpos : 0 < e * p ^ 4 := mul_pos he0 (pow_pos hp0 4)
    calc e * p ^ 7 = (e * p ^ 4) * p ^ 3 := by rw [mul_assoc, ← pow_add]
      _ < (e * p ^ 4) * e ^ 3 := mul_lt_mul_of_pos_left h3 hpos
      _ = (e * p) ^ 4 := by
        rw [mul_pow]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have w328980 : w (b * w403562 D δ (-u 1 / u 3) b) ^ 2 < e * p := by
    have hd := w836946 D w δ hδ (x := u 1 / u 3) (div_ne_zero (hu.ne 1) h3) w055743
    rw [w347625] at hd
    have hle : w (b * w403562 D δ (-u 1 / u 3) b) ≤ max (w (b * w403562 D δ (u 1 / u 3) b)) r := by
      have : b * w403562 D δ (-u 1 / u 3) b =
          (b * w403562 D δ (-(u 1 / u 3)) b - b * w403562 D δ (u 1 / u 3) b) + b * w403562 D δ (u 1 / u 3) b := by
        rw [neg_div]; ring
      rw [this]
      refine le_trans (Valuation.map_add w _ _) (max_le (le_max_of_le_right hd) (le_max_left _ _))
    rw [pow_two]
    rcases le_max_iff.1 hle with h | h
    · refine lt_of_le_of_lt (mul_le_mul' h h) ?_
      rw [← pow_two]; exact hx2
    · exact lt_of_le_of_lt (mul_le_mul' h h) w227885
  have w094685 : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2) ≤ 1 := by
    have hU : w (-u 1 / u 3) = 1 := by rw [neg_div, Valuation.map_neg, hunit 1]
    rw [map_div₀, map_pow, hU, one_pow, div_one]
    simpa [hU] using hq.bound (-u 1 / u 3)
  have w944431 : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D b ^ 2) < e * p := by
    rw [map_mul, map_pow, w347625]
    refine lt_of_le_of_lt (mul_le_of_le_one_left zero_le w094685) ?_
    rw [pow_two]; exact w227885
  have w828013 : w (q b * v407895 D (u 1 / u 3) ^ 2) < e * p := by
    rw [map_mul, map_pow, ← he]
    calc w (q b) * e ^ 2 ≤ w b ^ 2 * e ^ 2 := mul_le_mul' (hq.bound b) le_rfl
      _ = (w b * e) * (w b * e) := by rw [← mul_pow, pow_two]
      _ ≤ p * p := mul_le_mul' hbe hbe
      _ < e * p := hpp
  have w216720 : w (b * v407895 D (u 1 / u 3) * D b) < e * p := by
    rw [map_mul, map_mul, ← he, w347625]
    exact lt_of_le_of_lt (mul_le_mul' hbe hrp) hpp
  have w857782 : w ((b * w403562 D δ (-u 1 / u 3) b) ^ 2) < e * p := by rw [map_pow]; exact w328980
  have hL : w (v407895 D (u 1 / u 3) * (u 0 / u 3 * v407895 D (u 0 / u 1))) = e * p := by
    rw [map_mul, map_mul, hunit 0, one_mul]
  have hR : w ((b * w403562 D δ (-u 1 / u 3) b) ^ 2 + q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D b ^ 2 +
      q b * v407895 D (u 1 / u 3) ^ 2 + b * v407895 D (u 1 / u 3) * D b) < e * p :=
    lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add w _ _)
      (max_lt (lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt w857782 w944431)) w828013)) w216720)
  have hsum := congrArg w w354342
  rw [map_mul, map_pow, w281255, one_pow, mul_one, Valuation.map_add_eq_of_lt_right w (hL ▸ hR),
    hL] at hsum
  exact hsum

theorem w673247 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (w713276 : ∀ i, u i ≠ 0)
    (hN : w623087 D w u) (w240261 : ∀ i, w (u i) = w (u 3)) (hnA : n746359 w u = w (u 3)) :
    w541482 D w δ u = w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 := by
  have w671926 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (w713276 3)
  unfold w541482
  simp only [hN, ↓reduceIte]
  have hj : w793085 D δ u = (u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) / u 1 := by
    unfold w793085; field_simp [w713276 1, w713276 3]
  rw [hj, Fin.prod_univ_four, map_mul, map_pow, map_div₀, map_mul, map_mul, map_mul,
    w240261 0, w240261 1, w240261 2, hnA, div_pow]
  generalize w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) = X
  generalize w (u 3) = A at *
  field_simp

theorem w638050 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (E : F)
    (w713276 : ∀ i, u i ≠ 0) (w240261 : ∀ i, w (u i) = w (u 3)) :
    v885041 w u (E / u 0) = (w E ^ 7) ^ 7 := by
  have w671926 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (w713276 3)
  unfold v885041
  rw [Fin.prod_univ_four, map_div₀, map_mul, map_pow, map_pow, map_div₀, map_mul, map_mul,
    map_mul, w240261 0, w240261 1, w240261 2]
  congr 1
  generalize w E = X
  generalize w (u 3) = A at *
  field_simp

theorem w598632 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hu : w897359 D u)
    (hδ : v090508 2 w δ) (hq : w702175 w δ q) (hN : w623087 D w u) (h13 : w (u 1) = w (u 3))
    (hrp : w (v407895 D (u 2 / u 3)) ≤ w (v407895 D (u 0 / u 1)))
    (w512847 : w492462 D w δ u = w450672 D w δ u) (hR : w492462 D w δ u = (f670928 D w u * o153732 D w u) ^ 7)
    (w221876 : w492462 D w δ u ≠ 0) :
    w492462 D w δ u ≤ v885041 w u (w057948 D δ q u / u 0) := by
  have w713276 : ∀ i, u i ≠ 0 := hu.ne
  have w816150 : u 0 + u 1 = -(u 2 + u 3) := by
    have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
    linear_combination hsum
  have hbw : w (u 0 + u 1) = w (u 2 + u 3) := by rw [w816150, Valuation.map_neg]
  have w254759 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hbw ▸ hN.2.2)
  have w240261 : ∀ i, w (u i) = w (u 3) := by
    intro i; fin_cases i
    · exact w254759.trans h13
    · exact h13
    · exact h23
    · rfl
  set A := w (u 3) with w948971
  have w671926 : A ≠ 0 := (Valuation.ne_zero_iff w).2 (w713276 3)
  have hnA : n746359 w u = A := by
    refine le_antisymm (Finset.sup_le fun i _ => (w240261 i).le) ?_
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)
  have hpp : ∀ i j, pp D w u i j = w (v407895 D (u i / u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [map_mul, map_mul, map_pow, w240261 i, w240261 j, hnA, pow_two, mul_comm (A * A),
      mul_div_assoc, div_self (mul_ne_zero w671926 w671926), mul_one]
  set p := w (v407895 D (u 0 / u 1)) with hp
  set r := w (v407895 D (u 2 / u 3)) with hr
  set e := w (v407895 D (u 1 / u 3)) with he
  have hl : ∀ i j, v407895 D (u i / u j) = D (u i) / u i - D (u j) / u j :=
    fun i j => w800981 D (w713276 i) (w713276 j)
  have hc : ∀ i, w (D (u i) / u i - D (u 3) / u 3) ≤ max e (max p r) := by
    intro i; fin_cases i
    · have : D (u 0) / u 0 - D (u 3) / u 3 = v407895 D (u 0 / u 1) + v407895 D (u 1 / u 3) := by
        rw [hl, hl]; ring
      simp only [Fin.zero_eta, Fin.isValue]
      rw [this]
      exact le_trans (Valuation.map_add w _ _)
        (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_left _ _))
    · simp only [Fin.mk_one, Fin.isValue]
      rw [← hl]; exact le_max_left _ _
    · simp only [Fin.reduceFinMk, Fin.isValue]
      rw [← hl]; exact le_max_of_le_right (le_max_right _ _)
    · simp only [Fin.reduceFinMk, Fin.isValue, sub_self, map_zero]
      exact zero_le
  have w264725 : ∀ i j, w (v407895 D (u i / u j)) ≤ max e (max p r) := by
    intro i j
    rw [hl, show D (u i) / u i - D (u j) / u j =
      (D (u i) / u i - D (u 3) / u 3) - (D (u j) / u j - D (u 3) / u 3) by ring]
    exact le_trans (Valuation.map_sub w _ _) (max_le (hc i) (hc j))
  have hM : max e (max p r) = max e p := by rw [max_eq_left hrp]
  have hnn : o153732 D w u = p ^ 7 := by
    unfold o153732; rw [hpp, hpp]; exact max_eq_left (pow_le_pow_left₀ zero_le hrp 7)
  have w545166 : f670928 D w u ≤ (max e p) ^ 7 := by
    refine Finset.sup_le fun c _ => ?_
    rw [hpp, ← hM]
    exact pow_le_pow_left₀ zero_le (w264725 _ _) 7
  have hpe : p < e := by
    have h1 : p ^ 7 < (max e p) ^ 7 := hnn ▸ lt_of_lt_of_le hN.1 w545166
    have h2 := lt_of_pow_lt_pow_left₀ 7 zero_le h1
    rcases lt_max_iff.1 h2 with h | h
    · exact h
    · exact absurd h (lt_irrefl _)
  have hep : f670928 D w u ≤ e ^ 7 := by rw [← max_eq_left hpe.le]; exact w545166
  have w358315 : e ^ 7 ≤ f670928 D w u := by
    rw [← hpp 1 3]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3))
  have hp0 : 0 < p := by
    refine zero_lt_iff.2 fun h => w221876 ?_
    rw [hR, hnn, h]; simp
  have w890153 : v081207 w u = 1 := by
    unfold v081207
    rw [hnA, w240261 0, w240261 1, w240261 2, ← w948971]
    simp only [max_self, min_self]
    exact div_self w671926
  set X := w ((u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) with hX
  have hjs : w541482 D w δ u = X ^ 7 := w673247 D w δ u w713276 hN w240261 hnA
  have w120189 : X ^ 8 ≤ e * p ^ 7 := by
    have hz : (v081207 w u * f670928 D w u) ^ 6 * w541482 D w δ u ^ 8 ≤ w492462 D w δ u := by
      rw [w512847]; unfold w450672; exact le_max_of_le_right (le_max_left _ _)
    rw [w890153, one_mul, hjs, hR, hnn] at hz
    have hpos : 0 < f670928 D w u ^ 6 := pow_pos (lt_of_lt_of_le (pow_pos (lt_trans hp0 hpe) 7) w358315) 6
    have h1 : (X ^ 8) ^ 7 ≤ (e * p ^ 7) ^ 7 := by
      refine le_of_mul_le_mul_left ?_ hpos
      calc f670928 D w u ^ 6 * (X ^ 8) ^ 7 = f670928 D w u ^ 6 * (X ^ 7) ^ 8 := by rw [← pow_mul, ← pow_mul]
        _ ≤ (f670928 D w u * p ^ 7) ^ 7 := hz
        _ = f670928 D w u ^ 6 * (f670928 D w u * (p ^ 7) ^ 7) := by
          rw [mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ f670928 D w u ^ 6 * (e ^ 7 * (p ^ 7) ^ 7) := mul_le_mul' le_rfl (mul_le_mul' hep le_rfl)
        _ = f670928 D w u ^ 6 * (e * p ^ 7) ^ 7 := by rw [mul_pow]
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h1
  have w702648 : ∀ i, w (u i) = w (u 3) := w240261
  have w359813 := w576114 D w δ q u hu hδ hq w702648 hN.2.2 hrp hpe hp0 w120189
  have w247376 : v885041 w u (w057948 D δ q u / u 0) = ((e * p) ^ 7) ^ 7 := by
    rw [w638050 w u _ w713276 w240261, w359813]
  rw [w247376, hR, hnn]
  refine pow_le_pow_left₀ zero_le ?_ 7
  rw [mul_pow]
  exact mul_le_mul' hep le_rfl

theorem w257846 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w897359 D u) (σ : Equiv.Perm (Fin 4)) : w897359 D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne := fun i => hu.ne (σ i)
  off := fun i j h => hu.off (σ i) (σ j) (σ.injective.ne h)
  w727026 := by
    obtain ⟨i, j, h⟩ := hu.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w119812 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
  · exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem w493130 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [w119812]; rfl

theorem w996396 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    f670928 D w (u ∘ σ) = f670928 D w u := by
  unfold f670928
  refine le_antisymm (Finset.sup_le fun c _ => ?_) (Finset.sup_le fun c _ => ?_)
  · rw [w493130]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [w493130] using this

theorem w668948 (hA : w851393) (hS : v652425) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : v090508 2 w δ) (hq : w702175 w δ q) (hL : w135607 D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : w623087 D w u) (h13 : w (u 1) = w (u 3)) (hR : w492462 D w δ u = (f670928 D w u * o153732 D w u) ^ 7) :
    False := by
  have w047883 := hS K F D u hu w δ q h2 hδ hq
  have w221876 : w492462 D w δ u ≠ 0 := w047883.1
  have w512847 : w492462 D w δ u = w450672 D w δ u := w047883.2.2 hnn
  by_cases hrp : w (v407895 D (u 2 / u 3)) ≤ w (v407895 D (u 0 / u 1))
  · have w795422 := w598632 D w δ q u hu hδ hq hN h13 hrp w512847 hR w221876
    have w800715 := hL (Equiv.refl _) (w057948 D δ q u / u 0)
      (Or.inl ⟨by simpa using hN, by simp⟩)
    simp only [Equiv.coe_refl, Function.comp_id] at w800715
    exact absurd w795422 (not_le.2 w800715)
  · set σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3 with hσ
    have w732630 : σ 0 = 2 := by decide
    have hσ1 : σ 1 = 3 := by decide
    have hσ2 : σ 2 = 0 := by decide
    have w643469 : σ 3 = 1 := by decide
    have w961853 : (u ∘ σ) 0 = u 2 := by simp [w732630]
    have hv1 : (u ∘ σ) 1 = u 3 := by simp [hσ1]
    have w291978 : (u ∘ σ) 2 = u 0 := by simp [hσ2]
    have w677075 : (u ∘ σ) 3 = u 1 := by simp [w643469]
    have hvs : w897359 D (u ∘ σ) := w257846 hu σ
    have w970961 := hS K F D (u ∘ σ) hvs w δ q h2 hδ hq
    have w666257 : w492462 D w δ (u ∘ σ) = w492462 D w δ u := w047883.2.1 σ
    have w822471 : f670928 D w (u ∘ σ) = f670928 D w u := w996396 D w u σ
    have w217927 : o153732 D w (u ∘ σ) = o153732 D w u := by
      unfold o153732; rw [w493130, w493130, w732630, hσ1, hσ2, w643469]
      exact max_comm _ _
    have w816150 : u 0 + u 1 = -(u 2 + u 3) := by
      have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
      linear_combination hsum
    have hbw : w (u 2 + u 3) = w (u 0 + u 1) := by rw [w816150, Valuation.map_neg]
    have w606045 : w623087 D w (u ∘ σ) := by
      refine ⟨by rw [w822471, w217927]; exact hnn, ?_, ?_⟩
      · rw [w961853, hv1, hbw]; exact h13 ▸ hN.2.1
      · rw [w961853, hv1, w677075, hbw]; exact hN.2.1
    have w243175 : w ((u ∘ σ) 1) = w ((u ∘ σ) 3) := by rw [hv1, w677075]; exact h13.symm
    have w692564 : w (v407895 D ((u ∘ σ) 2 / (u ∘ σ) 3)) ≤ w (v407895 D ((u ∘ σ) 0 / (u ∘ σ) 1)) := by
      rw [w961853, hv1, w291978, w677075]; exact (not_le.1 hrp).le
    have w795422 := w598632 D w δ q (u ∘ σ) hvs hδ hq w606045 w243175 w692564
      (w970961.2.2 (by rw [w822471, w217927]; exact hnn)) (by rw [w666257, hR, w822471, w217927]) (w666257 ▸ w221876)
    have w800715 := hL σ (w057948 D δ q (u ∘ σ) / (u ∘ σ) 0) (Or.inl ⟨w606045, rfl⟩)
    rw [w666257] at w795422
    exact absurd w795422 (not_le.2 w800715)

theorem w678539 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : v407895 D (x / y) = v407895 D x - v407895 D y := by
  unfold v407895
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem w678307 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : v407895 D (-x) = v407895 D x := by
  unfold v407895
  rw [map_neg, neg_div_neg_eq]

theorem w875808 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g h : F} (hg : g ≠ 0) (hk : h ≠ 0) :
    w403562 D δ g h = (δ g / g * v407895 D h - δ h / h * v407895 D g) / 2 := by
  unfold w403562 symbol v407895
  field_simp

theorem w724525 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (hδ : v090508 2 w δ) :
    δ 0 = 0 := by
  have h := hδ.mul 0 0
  simp only [mul_zero, map_zero, zero_mul, sub_zero] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem w938217 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (hδ : v090508 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have h := hδ.mul 1 1
  simp only [mul_one, one_mul, map_one] at h
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h

theorem w744813 {F : Type} [Field F] {w : Valuation F Γ} (w279899 : (2 : F) ≠ 0)
    {e1 e2 w802905 w538570 : F} (h1 : w e1 ≤ w 2) (h2 : w e2 ≤ w 2) :
    w ((e1 * w802905 + e2 * w538570) / 2) ≤ max (w w802905) (w w538570) := by
  have w503105 : 0 < w 2 := (Valuation.pos_iff w).2 w279899
  rw [map_div₀, div_le_iff₀ w503105]
  refine le_trans (Valuation.map_add w _ _) (max_le ?_ ?_)
  · rw [map_mul, mul_comm]
    exact mul_le_mul' (le_max_left _ _) h1
  · rw [map_mul, mul_comm]
    exact mul_le_mul' (le_max_right _ _) h2

theorem w663996 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : v090508 2 w δ) (w279899 : (2 : F) ≠ 0) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    w (w403562 D δ (-x) (-y) - w403562 D δ x y) ≤ max (w (v407895 D x)) (w (v407895 D y)) := by
  have e : w403562 D δ (-x) (-y) - w403562 D δ x y =
      ((δ (-y) + δ y) / y * v407895 D x + (-(δ (-x) + δ x) / x) * v407895 D y) / 2 := by
    rw [w875808 D δ (neg_ne_zero.2 hx) (neg_ne_zero.2 hy), w875808 D δ hx hy,
      w678307, w678307]
    field_simp
    ring
  have hn : ∀ z : F, z ≠ 0 → w ((δ (-z) + δ z) / z) ≤ w 2 := by
    intro z hz
    have h := hδ.add z (-z)
    rw [add_neg_cancel, w724525 hδ, Valuation.map_neg, max_self] at h
    rw [show (0 : F) - δ z - δ (-z) = -(δ (-z) + δ z) by ring, Valuation.map_neg] at h
    have hz' : 0 < w z := (Valuation.pos_iff w).2 hz
    rw [map_div₀, div_le_iff₀ hz']
    exact h
  rw [e]
  refine w744813 w279899 (hn y hy) ?_
  rw [neg_div, Valuation.map_neg]
  exact hn x hx

theorem w038090 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : v090508 2 w δ) (w279899 : (2 : F) ≠ 0) {A B : F}
    (hA : A ≠ 0) (hB : B ≠ 0) :
    w (w403562 D δ (1 / A) (B / A) + w403562 D δ A B) ≤ max (w (v407895 D (B / A))) (w (v407895 D A)) := by
  have hBA : B / A ≠ 0 := div_ne_zero hB hA
  have e : w403562 D δ (1 / A) (B / A) + w403562 D δ A B =
      ((A * δ (1 / A) + δ A / A) * v407895 D (B / A) +
        (δ (B / A) / (B / A) + δ A / A - δ B / B) * v407895 D A) / 2 := by
    rw [w875808 D δ (one_div_ne_zero hA) hBA, w875808 D δ hA hB,
      w678539 D one_ne_zero hA, w678539 D hB hA]
    have h1 : v407895 D (1 : F) = 0 := by unfold v407895; simp
    rw [h1]
    field_simp
    ring
  rw [e]
  have w056385 : 0 < w A := (Valuation.pos_iff w).2 hA
  have hwB : 0 < w B := (Valuation.pos_iff w).2 hB
  refine w744813 w279899 ?_ ?_
  · have h := hδ.mul A (1 / A)
    rw [mul_one_div_cancel hA, map_div₀, map_one, mul_one_div_cancel w056385.ne', mul_one] at h
    have e2 : A * δ (1 / A) + δ A / A = δ 1 - (δ 1 - A * δ (1 / A) - 1 / A * δ A) := by ring
    rw [e2]
    refine le_trans (Valuation.map_sub w _ _) (max_le (w938217 hδ) h)
  · have h := hδ.mul (B / A) A
    rw [div_mul_cancel₀ B hA, map_div₀, div_mul_cancel₀ _ w056385.ne'] at h
    have e2 : δ (B / A) / (B / A) + δ A / A - δ B / B =
        -((δ B - B / A * δ A - A * δ (B / A)) / B) := by
      field_simp
      ring
    rw [e2, Valuation.map_neg, map_div₀, div_le_iff₀ hwB]
    exact h

theorem w403219 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ q : F → F} (hq : w702175 w δ q) {g h : F} (hg : g ≠ 0) (hk : h ≠ 0) :
    w (v489398 D δ q g h) ≤ max (w (w403562 D δ g h)) (max (w (v407895 D g)) (w (v407895 D h))) ^ 2 := by
  set m := max (w (w403562 D δ g h)) (max (w (v407895 D g)) (w (v407895 D h)))
  have hj : w (w403562 D δ g h) ≤ m := le_max_left _ _
  have hg' : w (v407895 D g) ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hh' : w (v407895 D h) ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have w094685 : ∀ z : F, z ≠ 0 → w (q z / z ^ 2) ≤ 1 := by
    intro z hz
    have hz2 : 0 < w z ^ 2 := pow_pos ((Valuation.pos_iff w).2 hz) 2
    rw [map_div₀, map_pow, div_le_iff₀ hz2, one_mul]
    exact hq.bound z
  unfold v489398
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left₀ zero_le hj 2
  · rw [map_mul, map_pow, ← one_mul (m ^ 2)]
    exact mul_le_mul' (w094685 g hg) (pow_le_pow_left₀ zero_le hh' 2)
  · rw [map_mul, map_pow, ← one_mul (m ^ 2)]
    exact mul_le_mul' (w094685 h hk) (pow_le_pow_left₀ zero_le hg' 2)
  · rw [map_mul, pow_two]; exact mul_le_mul' hg' hh'

theorem w633866 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (w713276 : ∀ i, v i ≠ 0) (w279899 : (2 : F) ≠ 0)
    (hδ : v090508 2 w δ) (hq : w702175 w δ q) (a s X : Γ) (ha : 0 < a) (w536068 : w (v 2) = a)
    (h3a : w (v 3) = a) (h0 : w (v 0) ≤ s * a) (h1 : w (v 1) ≤ s * a) (hs : s < 1) (hX : 0 < X)
    (hK : (w (v 0) * w (v 1) * w (w403562 D δ (v 1 / v 3) (v 0 / v 3)) ^ 7 / a ^ 2) ^ 2 ≤ X)
    (w330189 : (s * (w (v 0) * a * w (v407895 D (v 0 / v 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X)
    (w631490 : (s * (w (v 1) * a * w (v407895 D (v 1 / v 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X)
    (hP : X ≤ (w (v 1) * a * w (v407895 D (v 1 / v 3)) ^ 7 / a ^ 2) *
      (w (v 0) * w (v 1) * w (v407895 D (v 0 / v 1)) ^ 7 / a ^ 2))
    (h23 : w (v407895 D (v 2 / v 3)) < w (v407895 D (v 0 / v 1))) :
    X ^ 7 ≤ v885041 w v (v 0 * v674267 D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 +
      v407895 D (v 1 / v 3) * w868153 D v / v 2) := by
  have hx0 : 0 < w (v 0) := (Valuation.pos_iff w).2 (w713276 0)
  have hx1 : 0 < w (v 1) := (Valuation.pos_iff w).2 (w713276 1)
  have w677075 : v 3 ≠ 0 := w713276 3
  set x0 := w (v 0) with w122803
  set x1 := w (v 1) with w442253
  set w955852 := w (v407895 D (v 1 / v 3)) with w397075
  set w191182 := w (v407895 D (v 0 / v 1)) with w887085
  set w515333 := w (v407895 D (v 0 / v 3)) with w500026
  set w721339 := w (w403562 D δ (v 1 / v 3) (v 0 / v 3)) with w419144
  set w034071 := x1 * a * w955852 ^ 7 / a ^ 2 with w678814
  set w214119 := x0 * x1 * w191182 ^ 7 / a ^ 2 with w471746
  have w094430 : 0 < w034071 * w214119 := lt_of_lt_of_le hX hP
  have w528757 : 0 < w955852 := by
    refine zero_lt_iff.2 fun h => (left_ne_zero_of_mul w094430.ne') ?_
    rw [w678814, h]; simp
  have w796352 : 0 < w191182 := by
    refine zero_lt_iff.2 fun h => (right_ne_zero_of_mul w094430.ne') ?_
    rw [w471746, h]; simp
  set c := x0 * x1 ^ 2 * a ^ 4 with hcd
  have hΦ : c * (w955852 * w191182 / a) ^ 7 = w034071 * w214119 := by
    rw [hcd, w678814, w471746]
    field_simp
  have key : ∀ y : Γ, c * y ^ 7 < X → y < w955852 * w191182 / a := by
    intro y hy
    by_contra hc
    push Not at hc
    have := mul_le_mul' (le_refl c) (pow_le_pow_left₀ zero_le hc 7)
    rw [hΦ] at this
    exact absurd (lt_of_lt_of_le hy (hP.trans this)) (lt_irrefl _)
  have hxa : x0 / a ≤ s := (div_le_iff₀ ha).2 h0
  have w682630 : x1 / a ≤ s := (div_le_iff₀ ha).2 h1
  have w940935 : s ^ 6 * X < X := mul_lt_of_lt_one_left hX (pow_lt_one₀ zero_le hs (by norm_num))
  set w544947 := v407895 D (v 1 / v 3) * v407895 D (v 0 / v 1) / v 2 with w758586
  have hmn : w w544947 = w955852 * w191182 / a := by
    rw [w758586, map_div₀, map_mul, w536068]
  have hE : v 0 * v674267 D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + v407895 D (v 1 / v 3) * w868153 D v / v 2 =
      w544947 + (v407895 D (v 1 / v 3) * v407895 D (v 2 / v 3) / v 2 +
        v 0 * v674267 D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2) := by
    rw [w758586]; unfold w868153; ring
  have hr1 : w (v407895 D (v 1 / v 3) * v407895 D (v 2 / v 3) / v 2) < w w544947 := by
    rw [hmn, map_div₀, map_mul, w536068]
    set w419661 := w (v407895 D (v 2 / v 3))
    show w955852 * w419661 / a < w955852 * w191182 / a
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h23 w528757) (inv_pos.2 ha)
  have w502788 : v674267 D δ q (v ∘ Equiv.swap 0 2) = v489398 D δ q (-(v 1 / v 3)) (-(v 0 / v 3)) := by
    unfold v674267
    simp [Function.comp, Equiv.swap_apply_of_ne_of_ne, neg_div]
  have hjn : w (w403562 D δ (-(v 1 / v 3)) (-(v 0 / v 3))) ≤ max w721339 (max w955852 w515333) := by
    have e := w663996 D hδ w279899 (div_ne_zero (w713276 1) w677075) (div_ne_zero (w713276 0) w677075)
    rw [show w403562 D δ (-(v 1 / v 3)) (-(v 0 / v 3)) = (w403562 D δ (-(v 1 / v 3)) (-(v 0 / v 3)) -
      w403562 D δ (v 1 / v 3) (v 0 / v 3)) + w403562 D δ (v 1 / v 3) (v 0 / v 3) by ring]
    exact le_trans (Valuation.map_add w _ _)
      (max_le (le_trans e (le_max_right _ _)) (le_max_left _ _))
  have w513270 : w (v674267 D δ q (v ∘ Equiv.swap 0 2)) ≤ max w721339 (max w955852 w515333) ^ 2 := by
    rw [w502788]
    refine le_trans (w403219 D hq (neg_ne_zero.2 (div_ne_zero (w713276 1) w677075))
      (neg_ne_zero.2 (div_ne_zero (w713276 0) w677075))) (pow_le_pow_left₀ zero_le ?_ 2)
    rw [w678307, w678307]
    exact max_le hjn
      (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)))
  have w220495 : ∀ t : Γ, c * (x0 * t ^ 2 / a ^ 2) ^ 7 < X → x0 * t ^ 2 / a ^ 2 < w w544947 := by
    intro t ht; rw [hmn]; exact key _ ht
  have hmax : x0 * max w721339 (max w955852 w515333) ^ 2 / a ^ 2 < w w544947 := by
    rcases max_choice w721339 (max w955852 w515333) with hm | hm <;> rw [hm]
    · refine w220495 _ (lt_of_le_of_lt ?_ w940935)
      have e : c * (x0 * w721339 ^ 2 / a ^ 2) ^ 7 = (x0 / a) ^ 6 * (x0 * x1 * w721339 ^ 7 / a ^ 2) ^ 2 := by
        rw [hcd]; field_simp
      rw [e]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le hxa 6) hK
    · rcases max_choice w955852 w515333 with hm' | hm' <;> rw [hm'] <;>
        refine w220495 _ (lt_of_le_of_lt ?_ w940935)
      · have e : c * (x0 * w955852 ^ 2 / a ^ 2) ^ 7 = (x0 / a) ^ 6 * ((x0 / a) * w034071) ^ 2 := by
          rw [hcd, w678814]; field_simp
        rw [e]
        refine mul_le_mul' (pow_le_pow_left₀ zero_le hxa 6) (le_trans ?_ w631490)
        exact pow_le_pow_left₀ zero_le (mul_le_mul' hxa le_rfl) 2
      · have e : c * (x0 * w515333 ^ 2 / a ^ 2) ^ 7 =
            (x0 / a) ^ 6 * ((x1 / a) * (x0 * a * w515333 ^ 7 / a ^ 2)) ^ 2 := by
          rw [hcd]; field_simp
        rw [e]
        refine mul_le_mul' (pow_le_pow_left₀ zero_le hxa 6) (le_trans ?_ w330189)
        exact pow_le_pow_left₀ zero_le (mul_le_mul' w682630 le_rfl) 2
  have w367731 : w (v 0 * v674267 D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2) < w w544947 := by
    refine lt_of_le_of_lt ?_ hmax
    rw [map_div₀, map_mul, map_pow, w536068, div_le_iff₀ (pow_pos ha 2),
      div_mul_cancel₀ _ (pow_pos ha 2).ne']
    exact mul_le_mul' le_rfl w513270
  have hw : w (v 0 * v674267 D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + v407895 D (v 1 / v 3) * w868153 D v / v 2) =
      w w544947 := by
    rw [hE]
    exact Valuation.map_add_eq_of_lt_left w (Valuation.map_add_lt w hr1 w367731)
  unfold v885041
  refine pow_le_pow_left₀ zero_le (le_trans hP (le_of_eq ?_)) 7
  rw [map_div₀, map_mul, map_pow, map_pow, hw, hmn, Fin.prod_univ_four, map_mul, map_mul, map_mul,
    w536068, h3a, ← hΦ, hcd]
  field_simp
  rfl

theorem w591319 {x y : Γ} (h : x ^ 7 ≤ y ^ 7) : x ≤ y :=
  le_of_not_gt fun hc => absurd h (not_le.2 (pow_lt_pow_left₀ hc zero_le (by norm_num)))

theorem w412530 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (a : Γ)
    (hle : ∀ i, w (v i) ≤ a) (k : Fin 4) (hk : w (v k) = a) : n746359 w v = a :=
  le_antisymm (Finset.sup_le fun i _ => hle i)
    (hk ▸ Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ k))

theorem w997818 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : w403562 D δ g h = -w403562 D δ h g := by
  unfold w403562 symbol
  rw [mul_comm h g]
  ring

theorem w458539 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) (hi : u i ≠ 0) : pp D w u i i = 0 := by
  unfold pp v407895
  rw [div_self hi]
  simp

theorem w420150 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) (hi : u i ≠ 0) (hj : u j ≠ 0) :
    pp D w u j i = pp D w u i j := by
  unfold pp
  have e : v407895 D (u j / u i) = -v407895 D (u i / u j) := by
    rw [w678539 D hj hi, w678539 D hi hj]; ring
  rw [e, neg_pow, show ((-1 : F) ^ 7) = -1 by norm_num, neg_one_mul, mul_neg, Valuation.map_neg,
    mul_comm (u j) (u i)]

theorem w239102 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (w713276 : ∀ i, u i ≠ 0) (a : Γ) (hA : n746359 w u = a)
    (w536068 : w (u 2) = a) (h3a : w (u 3) = a) (k : Fin 4) (hk : w (u k) ≤ a) :
    pp D w u k 2 ≤ max (pp D w u k 3) (pp D w u 2 3) := by
  have e : v407895 D (u k / u 2) = v407895 D (u k / u 3) - v407895 D (u 2 / u 3) := by
    rw [w678539 D (w713276 k) (w713276 2), w678539 D (w713276 k) (w713276 3),
      w678539 D (w713276 2) (w713276 3)]; ring
  have hb : w (v407895 D (u k / u 2)) ≤ max (w (v407895 D (u k / u 3))) (w (v407895 D (u 2 / u 3))) := by
    rw [e]; exact Valuation.map_sub w _ _
  unfold pp
  simp only [map_mul, map_pow, hA, w536068, h3a]
  rcases le_max_iff.1 hb with h | h
  · exact le_max_of_le_left (div_le_div_of_nonneg_right
      (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) zero_le)
  · exact le_max_of_le_right (div_le_div_of_nonneg_right
      (mul_le_mul' (mul_le_mul' hk le_rfl) (pow_le_pow_left₀ zero_le h 7)) zero_le)

theorem w857912 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w713276 : ∀ i, u i ≠ 0) (hsum : u 0 + u 1 + u 2 + u 3 = 0) :
    u 2 * v407895 D (u 2 / u 3) = -((u 0 + u 1) * v407895 D (u 1 / u 3)) - u 0 * v407895 D (u 0 / u 1) ∧
    u 2 * v407895 D (u 2 / u 3) = -((u 0 + u 1) * v407895 D (u 0 / u 3)) + u 1 * v407895 D (u 0 / u 1) := by
  have hl : ∀ i, u i * v407895 D (u i) = D (u i) := fun i => by unfold v407895; field_simp [w713276 i]
  have hD : u 0 * v407895 D (u 0) + u 1 * v407895 D (u 1) + u 2 * v407895 D (u 2) + u 3 * v407895 D (u 3) = 0 := by
    rw [hl, hl, hl, hl, ← map_add, ← map_add, ← map_add, hsum, map_zero]
  rw [w678539 D (w713276 2) (w713276 3), w678539 D (w713276 1) (w713276 3),
    w678539 D (w713276 0) (w713276 1), w678539 D (w713276 0) (w713276 3)]
  constructor <;> linear_combination hD - v407895 D (u 3) * hsum

theorem w225700 {a s E N w248954 w959590 w596062 xj w122661 w191182 w419661 : Γ} (ha : 0 < a) (hs0 : 0 < s)
    (hs : s < 1) (hE : 0 < E) (hxi : w596062 = s * a) (hxj : xj ≤ w596062)
    (h : a * w419661 ≤ max (w596062 * w122661) (xj * w191182)) (hpi : w596062 * a * w122661 ^ 7 / a ^ 2 ≤ E)
    (w298922 : w248954 = w596062 * xj * w191182 ^ 7 / a ^ 2) (w237631 : w959590 = w419661 ^ 7) (hN : N = max w248954 w959590)
    (hsN : s ^ 2 * E ≤ N) : w959590 ≤ w248954 := by
  have w629007 : 0 < a ^ 7 := pow_pos ha 7
  rcases le_max_iff.1 h with h1 | h1
  · by_contra hc
    push Not at hc
    have w291740 : N = w959590 := by rw [hN]; exact max_eq_right hc.le
    have e : (w596062 * w122661) ^ 7 = a ^ 7 * (s ^ 6 * (w596062 * a * w122661 ^ 7 / a ^ 2)) := by
      rw [hxi]; field_simp
    have h7 : a ^ 7 * w959590 ≤ a ^ 7 * (s ^ 6 * E) := by
      rw [w237631, ← mul_pow]
      calc (a * w419661) ^ 7 ≤ (w596062 * w122661) ^ 7 := pow_le_pow_left₀ zero_le h1 7
        _ = a ^ 7 * (s ^ 6 * (w596062 * a * w122661 ^ 7 / a ^ 2)) := e
        _ ≤ a ^ 7 * (s ^ 6 * E) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hpi)
    have w376869 := (mul_le_mul_iff_of_pos_left w629007).1 h7
    have hlt : s ^ 6 * E < s ^ 2 * E := by
      rw [show s ^ 6 * E = s ^ 4 * (s ^ 2 * E) by rw [← mul_assoc, ← pow_add]]
      exact mul_lt_of_lt_one_left (mul_pos (pow_pos hs0 2) hE)
        (pow_lt_one₀ zero_le hs (by norm_num))
    exact absurd ((hsN.trans (le_of_eq w291740)).trans w376869) (not_le.2 hlt)
  · have hia : w596062 ≤ a := by rw [hxi]; exact mul_le_of_le_one_left zero_le hs.le
    have h7 : a ^ 7 * w959590 ≤ a ^ 7 * w248954 := by
      rw [w237631, ← mul_pow]
      calc (a * w419661) ^ 7 ≤ (xj * w191182) ^ 7 := pow_le_pow_left₀ zero_le h1 7
        _ = xj ^ 5 * (xj * (xj    * w191182 ^ 7)) := by field_simp
        _ ≤ a ^ 5 * (w596062 * (xj * w191182 ^ 7)) :=
          mul_le_mul' (pow_le_pow_left₀ zero_le (hxj.trans hia) 5) (mul_le_mul' hxj le_rfl)
        _ = a ^ 7 * w248954 := by rw [w298922]; field_simp
    exact (mul_le_mul_iff_of_pos_left w629007).1 h7

theorem w286140 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (M a : Γ)
    (h0 : w (u 0) ≤ M) (h1 : w (u 1) ≤ M) (w515705 : M < a) (h2 : w (u 2) = a) (h3 : w (u 3) = a)
    (w254759 : w (u 0 + u 1) = M) (h23 : w (u 2 + u 3) = M) (i j k : Fin 4) (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) : ¬ (w (u i + u j) < w (u j) ∧ w (u i + u j) < w (u k)) := by
  have m : ∀ p r, w (u p) < a → w (u r) = a → w (u p + u r) = a ∧ w (u r + u p) = a :=
    fun p r hp hr => ⟨(Valuation.map_add_eq_of_lt_right w (hr ▸ hp)).trans hr,
      (Valuation.map_add_eq_of_lt_left w (hr ▸ hp)).trans hr⟩
  have w754179 : w (u 1 + u 0) = M := by rw [add_comm]; exact w254759
  have h32 : w (u 3 + u 2) = M := by rw [add_comm]; exact h23
  obtain ⟨w574193, w739633⟩ := m 0 2 (lt_of_le_of_lt h0 w515705) h2
  obtain ⟨w214862, w687945⟩ := m 0 3 (lt_of_le_of_lt h0 w515705) h3
  obtain ⟨h12, h21⟩ := m 1 2 (lt_of_le_of_lt h1 w515705) h2
  obtain ⟨h13, h31⟩ := m 1 3 (lt_of_le_of_lt h1 w515705) h3
  rintro ⟨hA, hB⟩
  have hc : ∀ n : Fin 4, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by decide
  rcases hc i with rfl | rfl | rfl | rfl <;> rcases hc j with rfl | rfl | rfl | rfl <;>
    rcases hc k with rfl | rfl | rfl | rfl <;>
    first | exact hij rfl | exact hki rfl | exact hkj rfl | order

theorem w352220 (hA : w851393) (hS : v652425) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : v090508 2 w δ) (hq : w702175 w δ q) (hL : w135607 D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : ¬ w623087 D w u) (hV : max (w (u 0)) (w (u 1)) < n746359 w u)
    (hbe : w (u 0 + u 1) = v081207 w u * n746359 w u) (w890153 : v081207 w u < 1) (hR : w492462 D w δ u = (f670928 D w u * o153732 D w u) ^ 7) :
    False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have w279899 : (2 : F) ≠ 0 := two_ne_zero
  have w713276 := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hpos : ∀ i, 0 < w (u i) := fun i => (Valuation.pos_iff w).2 (w713276 i)
  obtain ⟨a, w437290⟩ : ∃ a, n746359 w u = a := ⟨_, rfl⟩
  rw [w437290] at hV hbe
  have w844165 : w (u 0) < a := lt_of_le_of_lt (le_max_left _ _) hV
  have w559078 : w (u 1) < a := lt_of_le_of_lt (le_max_right _ _) hV
  have hle : ∀ i, w (u i) ≤ a := fun i =>
    w437290 ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hb : w (u 0 + u 1) < a := lt_of_le_of_lt (Valuation.map_add w _ _) hV
  have w865380 : w (u 2 + u 3) = w (u 0 + u 1) := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
  have w249091 : w (u 2 + u 3) < a := w865380 ▸ hb
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have hk' : w (u k) = a := hk.symm.trans w437290
  have w148024 : ∀ n : Fin 4, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by decide
  have h23 : w (u 2) = a ∧ w (u 3) = a := by
    rcases w148024 k with rfl | rfl | rfl | rfl
    · exact absurd hk' w844165.ne
    · exact absurd hk' w559078.ne
    · refine ⟨hk', ?_⟩
      rw [show u 3 = (u 2 + u 3) + -u 2 by ring, Valuation.map_add_eq_of_lt_right w
        (by rwa [Valuation.map_neg, hk']), Valuation.map_neg, hk']
    · refine ⟨?_, hk'⟩
      rw [show u 2 = (u 2 + u 3) + -u 3 by ring, Valuation.map_add_eq_of_lt_right w
        (by rwa [Valuation.map_neg, hk']), Valuation.map_neg, hk']
  obtain ⟨w536068, h3a⟩ := h23
  have ha : 0 < a := w536068 ▸ hpos 2
  have hsa : v081207 w u * a = max (w (u 0)) (w (u 1)) := by
    unfold v081207
    rw [w437290, div_mul_cancel₀ _ ha.ne', w536068, h3a, max_self]
    exact min_eq_left hV.le
  set s := v081207 w u with w361782
  have w492095 : w (u 0) ≤ s * a := hsa ▸ le_max_left _ _
  have w592326 : w (u 1) ≤ s * a := hsa ▸ le_max_right _ _
  have hs0 : 0 < s := by
    refine zero_lt_iff.2 fun h => ?_
    rw [h, zero_mul] at hsa
    exact (lt_of_lt_of_le (hpos 0) (le_max_left _ _)).ne hsa
  have w515705 : s * a < a := mul_lt_of_lt_one_left ha w890153
  have w047883 := hS K F D u hu w δ q h2 hδ hq
  have w512847 : w492462 D w δ u = w450672 D w δ u := w047883.2.2 hnn
  set E := f670928 D w u with w426862
  set N := o153732 D w u with w070265
  set X := E * N with w660390
  have w437185 : 0 < X := zero_lt_iff.2 fun h => w047883.1 (by rw [hR, h]; simp)
  have hE : 0 < E := lt_of_le_of_lt zero_le hnn
  have w038255 : (s * E) ^ 2 ≤ X := by
    have h1 : ((w (u 0 + u 1) / n746359 w u) ^ 7 * E ^ 2 / s ^ 5) ^ 7 ≤ w492462 D w δ u := by
      rw [w512847]; unfold w450672; exact le_max_of_le_left (le_max_right _ _)
    have e : ((w (u 0 + u 1) / n746359 w u) ^ 7 * E ^ 2 / s ^ 5) ^ 7 = ((s * E) ^ 2) ^ 7 := by
      rw [hbe, w437290]
      field_simp
    rw [e, hR] at h1
    exact w591319 h1
  have hjs : w541482 D w δ u ^ 2 ≤ X := by
    have h1 : w541482 D w δ u ^ 14 ≤ w492462 D w δ u := by
      rw [w512847]; unfold w450672; exact le_max_of_le_right (le_max_right _ _)
    rw [show w541482 D w δ u ^ 14 = (w541482 D w δ u ^ 2) ^ 7 by rw [← pow_mul], hR] at h1
    exact w591319 h1
  have hpp : ∀ i j, pp D w u i j = w (u i) * w (u j) * w (v407895 D (u i / u j)) ^ 7 / a ^ 2 := by
    intro i j; unfold pp; rw [map_mul, map_mul, map_pow, w437290]
  have w139432 : ∀ i j, pp D w u i j ≤ E := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have w288796 : E ≤ max (pp D w u 0 3) (pp D w u 1 3) := by
    set w886707 := max (max (pp D w u 0 1) (pp D w u 2 3)) (max (pp D w u 0 3) (pp D w u 1 3))
    have w506225 : pp D w u 0 1 ≤ w886707 := le_max_of_le_left (le_max_left _ _)
    have w881285 : pp D w u 2 3 ≤ w886707 := le_max_of_le_left (le_max_right _ _)
    have w690897 : pp D w u 0 3 ≤ w886707 := le_max_of_le_right (le_max_left _ _)
    have w734712 : pp D w u 1 3 ≤ w886707 := le_max_of_le_right (le_max_right _ _)
    have w531290 : pp D w u 0 2 ≤ w886707 :=
      (w239102 D w u w713276 a w437290 w536068 h3a 0 (hle 0)).trans (max_le w690897 w881285)
    have w885901 : pp D w u 1 2 ≤ w886707 :=
      (w239102 D w u w713276 a w437290 w536068 h3a 1 (hle 1)).trans (max_le w734712 w881285)
    have hsy : ∀ i j, pp D w u j i = pp D w u i j := fun i j =>
      w420150 D w u i j (w713276 i) (w713276 j)
    have w547274 : ∀ i, pp D w u i i ≤ w886707 := fun i =>
      (w458539 D w u i (w713276 i)).le.trans zero_le
    have w120792 : E ≤ w886707 := by
      refine Finset.sup_le fun c _ => ?_
      rcases c with ⟨i, j⟩
      show pp D w u i j ≤ w886707
      rcases w148024 i with rfl | rfl | rfl | rfl <;> rcases w148024 j with rfl | rfl | rfl | rfl <;>
        first
          | exact w547274 _
          | exact w506225
          | exact w881285
          | exact w690897
          | exact w734712
          | exact w531290
          | exact w885901
          | exact (hsy _ _).trans_le w506225
          | exact (hsy _ _).trans_le w881285
          | exact (hsy _ _).trans_le w690897
          | exact (hsy _ _).trans_le w734712
          | exact (hsy _ _).trans_le w531290
          | exact (hsy _ _).trans_le w885901
    exact (le_max_iff.1 w120792).resolve_left (not_le.2 hnn)
  have hsN : s ^ 2 * E ≤ N := by
    refine (mul_le_mul_iff_of_pos_left hE).1 ?_
    rw [show E * (s ^ 2 * E) = (s * E) ^ 2 by rw [mul_pow, mul_comm, pow_two E, mul_assoc]]
    exact w038255
  have w759487 := w857912 D u w713276 hsum
  have w865359 : pp D w u 2 3 ≤ pp D w u 0 1 := by
    have w237631 : pp D w u 2 3 = w (v407895 D (u 2 / u 3)) ^ 7 := by
      rw [hpp, w536068, h3a]; field_simp
    have w803544 : w (u 2 * v407895 D (u 2 / u 3)) = a * w (v407895 D (u 2 / u 3)) := by rw [map_mul, w536068]
    rcases le_total (w (u 0)) (w (u 1)) with hl | hl
    · have hxi : w (u 1) = s * a := by rw [hsa, max_eq_right hl]
      refine w225700 ha hs0 w890153 hE  hxi hl ?_ ((hpp 1 3).symm.trans_le (w139432 1 3) |>.trans_eq'
        (by rw [h3a])) (by rw [hpp, mul_comm (w (u 0))]) w237631 rfl hsN
      rw [← w803544, w759487.1]
      refine le_trans (Valuation.map_sub w _ _) (max_le_max ?_ ?_)
      · rw [Valuation.map_neg, map_mul, hbe, hxi]
      · rw [map_mul]
    · have hxi : w (u 0) = s * a := by rw [hsa, max_eq_left hl]
      refine w225700 ha hs0 w890153 hE  hxi hl ?_ ((hpp 0 3).symm.trans_le (w139432 0 3) |>.trans_eq'
        (by rw [h3a])) (hpp 0 1) w237631 rfl hsN
      rw [← w803544, w759487.2]
      refine le_trans (Valuation.map_add w _ _) (max_le_max ?_ ?_)
      · rw [Valuation.map_neg, map_mul, hbe, hxi]
      · rw [map_mul]
  have w748284 : N = pp D w u 0 1 := max_eq_left w865359
  have w668439 : 0 < pp D w u 0 1 := by
    rw [← w748284]; exact zero_lt_iff.2 fun h => w437185.ne' (by rw [w660390, h, mul_zero])
  have w741871 : w (v407895 D (u 2 / u 3)) < w (v407895 D (u 0 / u 1)) := by
    have w237631 : pp D w u 2 3 = w (v407895 D (u 2 / u 3)) ^ 7 := by rw [hpp, w536068, h3a]; field_simp
    have w796352 : 0 < w (v407895 D (u 0 / u 1)) :=
      zero_lt_iff.2 fun h => w668439.ne' (by rw [hpp, h]; simp)
    have w756347 : pp D w u 0 1 ≤ s ^ 2 * w (v407895 D (u 0 / u 1)) ^ 7 := by
      have e : pp D w u 0 1 = (w (u 0) / a) * (w (u 1) / a) * w (v407895 D (u 0 / u 1)) ^ 7 := by
        rw [hpp]; field_simp
      rw [e, pow_two]
      exact mul_le_mul' (mul_le_mul' ((div_le_iff₀ ha).2 w492095) ((div_le_iff₀ ha).2 w592326)) le_rfl
    refine lt_of_pow_lt_pow_left' 7 ?_
    rw [← w237631]
    exact lt_of_le_of_lt (w865359.trans w756347)
      (mul_lt_of_lt_one_left (pow_pos w796352 7) (pow_lt_one₀ zero_le w890153 (by norm_num)))
  have w513829 := w038090 D hδ w279899 (div_ne_zero (w713276 1) (w713276 3)) (div_ne_zero (w713276 0) (w713276 3))
  rw [one_div_div, div_div_div_cancel_right₀ (w713276 3)] at w513829
  have w257781 : w (w403562 D δ (u 1 / u 3) (u 0 / u 3)) ≤ max (w (w403562 D δ (u 3 / u 1) (u 0 / u 1)))
      (max (w (v407895 D (u 0 / u 1))) (w (v407895 D (u 1 / u 3)))) := by
    rw [show w403562 D δ (u 1 / u 3) (u 0 / u 3) = (w403562 D δ (u 3 / u 1) (u 0 / u 1) +
      w403562 D δ (u 1 / u 3) (u 0 / u 3)) - w403562 D δ (u 3 / u 1) (u 0 / u 1) by ring]
    exact le_trans (Valuation.map_sub w _ _) (max_le (le_max_of_le_right w513829) (le_max_left _ _))
  have w473645 : w541482 D w δ u = w (u 0) * w (u 1) * w (w403562 D δ (u 3 / u 1) (u 0 / u 1)) ^ 7 / a ^ 2 := by
    unfold w541482
    rw [if_neg hN, if_neg (by rw [w437290]; exact w844165.ne)]
    unfold w648164 w023256
    have hnA : n746359 w ![u 2, u 3, u 0, u 1] = a := w412530 w _ a
      (fun i => by rcases w148024 i with rfl | rfl | rfl | rfl <;> simp [hle]) 0 (by simp [w536068])
    rw [hnA]
    simp [Fin.prod_univ_four, map_mul, w536068, h3a]
    field_simp
  have hK : (w (u 0) * w (u 1) * w (w403562 D δ (u 1 / u 3) (u 0 / u 3)) ^ 7 / a ^ 2) ^ 2 ≤ X := by
    have mono : ∀ t, w (w403562 D δ (u 1 / u 3) (u 0 / u 3)) ≤ t →
        w (u 0) * w (u 1) * w (w403562 D δ (u 1 / u 3) (u 0 / u 3)) ^ 7 / a ^ 2 ≤
          w (u 0) * w (u 1) * t ^ 7 / a ^ 2 := fun t h =>
      div_le_div_of_nonneg_right (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) zero_le
    rcases max_choice (w (w403562 D δ (u 3 / u 1) (u 0 / u 1)))
      (max (w (v407895 D (u 0 / u 1))) (w (v407895 D (u 1 / u 3)))) with hm | hm <;> rw [hm] at w257781
    · exact (pow_le_pow_left₀ zero_le ((mono _ w257781).trans_eq w473645.symm) 2).trans hjs
    · rcases max_choice (w (v407895 D (u 0 / u 1))) (w (v407895 D (u 1 / u 3))) with hm' | hm' <;>
        rw [hm'] at w257781
      · refine (pow_le_pow_left₀ zero_le ((mono _ w257781).trans_eq (hpp 0 1).symm) 2).trans ?_
        rw [← w748284, pow_two, w660390]
        exact mul_le_mul' hnn.le le_rfl
      · refine (pow_le_pow_left₀ zero_le ((mono _ w257781).trans ?_) 2).trans w038255
        have e : w (u 0) * w (u 1) * w (v407895 D (u 1 / u 3)) ^ 7 / a ^ 2 =
            (w (u 0) / a) * pp D w u 1 3 := by
          rw [hpp, h3a]; field_simp
        rw [e]
        exact mul_le_mul' ((div_le_iff₀ ha).2 w492095) (w139432 1 3)
  have w830739 : pp D w u 0 3 = w (u 0) * a * w (v407895 D (u 0 / u 3)) ^ 7 / a ^ 2 := by rw [hpp, h3a]
  have w922401 : pp D w u 1 3 = w (u 1) * a * w (v407895 D (u 1 / u 3)) ^ 7 / a ^ 2 := by rw [hpp, h3a]
  have w330189 : (s * (w (u 0) * a * w (v407895 D (u 0 / u 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X := by
    rw [← w830739]; exact (pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl (w139432 0 3)) 2).trans w038255
  have w631490 : (s * (w (u 1) * a * w (v407895 D (u 1 / u 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X := by
    rw [← w922401]; exact (pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl (w139432 1 3)) 2).trans w038255
  have w194282 : ∀ (σ : Perm (Fin 4)) (i : Fin 3), ¬ w623087 D w (w694462 i (u ∘ σ)) := by
    intro σ i w271105
    have hg : Function.Injective (fun n => σ (Equiv.swap (1 : Fin 4) i.succ n)) :=
      σ.injective.comp (Equiv.swap _ _).injective
    exact w286140 w u (s * a) a w492095 w592326 w515705 w536068 h3a hbe (w865380.trans hbe)
      (σ (Equiv.swap 1 i.succ 0)) (σ (Equiv.swap 1 i.succ 1)) (σ (Equiv.swap 1 i.succ 3))
      (fun h => absurd (hg h) (by decide)) (fun h => absurd (hg h) (by decide))
      (fun h => absurd (hg h) (by decide)) ⟨w271105.2.1, w271105.2.2⟩
  rcases le_max_iff.1 w288796 with w303042 | w303042
  ·
    set v := u ∘ ⇑(Equiv.swap (0 : Fin 4) 1) with w624778
    have w961853 : v 0 = u 1 := by simp [w624778]
    have hv1 : v 1 = u 0 := by simp [w624778]
    have w291978 : v 2 = u 2 := by simp [w624778, Equiv.swap_apply_of_ne_of_ne]
    have w677075 : v 3 = u 3 := by simp [w624778, Equiv.swap_apply_of_ne_of_ne]
    have w348847 : w (v407895 D (u 1 / u 0)) = w (v407895 D (u 0 / u 1)) := by
      rw [w678539 D (w713276 1) (w713276 0), w678539 D (w713276 0) (w713276 1),
        ← Valuation.map_neg, neg_sub]
    have w403388 : X ≤ (w (u 0) * a * w (v407895 D (u 0 / u 3)) ^ 7 / a ^ 2) *
        (w (u 1) * w (u 0) * w (v407895 D (u 0 / u 1)) ^ 7 / a ^ 2) := by
      rw [← w830739, mul_comm (w (u 1)) (w (u 0)), ← hpp 0 1, ← w748284, w660390]
      exact mul_le_mul' w303042 le_rfl
    have w247376 := w633866 D w δ q v (fun i => w713276 _) w279899 hδ hq a s X ha
      (by rw [w291978]; exact w536068) (by rw [w677075]; exact h3a) (by rw [w961853]; exact w592326)
      (by rw [hv1]; exact w492095) w890153 w437185
      (by rw [w961853, hv1, w677075, w997818 D δ (u 0 / u 3), Valuation.map_neg,
        mul_comm (w (u 1))]; exact hK)
      (by rw [w961853, w677075]; exact w631490) (by rw [hv1, w677075]; exact w330189)
      (by rw [w961853, hv1, w677075, w348847]; exact w403388) (by rw [w961853, hv1, w291978, w677075, w348847]; exact w741871)
    have hnA : n746359 w v = a := w412530 w v a (fun i => hle _) 2 (by rw [w291978]; exact w536068)
    have hIs : w293445 D w δ q v (v 0 * v674267 D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 +
        v407895 D (v 1 / v 3) * w868153 D v / v 2) :=
      Or.inr ⟨fun i => w194282 _ i, Or.inr ⟨by rw [hnA, w961853]; exact w559078, by rw [hnA, w291978]; exact w536068,
        by rw [hnA, w677075]; exact h3a, rfl⟩⟩
    have w800715 := hL (Equiv.swap 0 1) _ hIs
    rw [hR] at w800715
    exact absurd (lt_of_le_of_lt w247376 w800715) (lt_irrefl _)
  ·
    have w577635 : X ≤ (w (u 1) * a * w (v407895 D (u 1 / u 3)) ^ 7 / a ^ 2) *
        (w (u 0) * w (u 1) * w (v407895 D (u 0 / u 1)) ^ 7 / a ^ 2) := by
      rw [← w922401, ← hpp 0 1, ← w748284, w660390]
      exact mul_le_mul' w303042 le_rfl
    have w247376 := w633866 D w δ q u w713276 w279899 hδ hq a s X ha w536068 h3a w492095 w592326 w890153 w437185 hK w330189
      w631490 w577635 w741871
    have hIs : w293445 D w δ q u (u 0 * v674267 D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 +
        v407895 D (u 1 / u 3) * w868153 D u / u 2) :=
      Or.inr ⟨fun i => w194282 1 i, Or.inr ⟨by rw [w437290]; exact w844165, by rw [w437290]; exact w536068,
        by rw [w437290]; exact h3a, rfl⟩⟩
    have w800715 : v885041 w u _ < w492462 D w δ u := hL 1 _ hIs
    rw [hR] at w800715
    exact absurd (lt_of_le_of_lt w247376 w800715) (lt_irrefl _)

theorem w257908 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : n746359 w (u ∘ τ) ≤ n746359 w u := by
  unfold n746359
  exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (τ i))

theorem w819210 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : n746359 w (u ∘ τ) = n746359 w u := by
  refine le_antisymm (w257908 w u τ) ?_
  have h := w257908 w (u ∘ τ) τ.symm
  have e : (u ∘ τ) ∘ τ.symm = u := by funext i; simp
  rwa [e] at h

theorem w162803 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ τ) i j = pp D w u (τ i) (τ j) := by
  unfold pp
  rw [w819210 w u τ]
  rfl

theorem w131904 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) : f670928 D w (u ∘ τ) ≤ f670928 D w u := by
  unfold f670928
  refine Finset.sup_le fun c _ => ?_
  rw [w162803 D w u τ c.1 c.2]
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
    (Finset.mem_univ (τ c.1, τ c.2))

theorem w563168 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) : f670928 D w (u ∘ τ) = f670928 D w u := by
  refine le_antisymm (w131904 D w u τ) ?_
  have h := w131904 D w (u ∘ τ) τ.symm
  have e : (u ∘ τ) ∘ τ.symm = u := by funext i; simp
  rwa [e] at h

theorem w254508 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (τ : Perm (Fin 4)) (hu : w897359 D u) : w897359 D (u ∘ τ) := by
  obtain ⟨heq, w713276, hoff, w495259⟩ := hu
  refine ⟨?_, fun i => w713276 _, fun i j hij => hoff _ _ (τ.injective.ne hij), ?_⟩
  · show ∑ i, u (τ i) = 0
    rw [Equiv.sum_comp τ u]
    exact heq
  · obtain ⟨i, j, h⟩ := w495259
    exact ⟨τ.symm i, τ.symm j, by simpa using h⟩

theorem w450310 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (τ : Perm (Fin 4))
    (hR : w492462 D w δ (u ∘ τ) = w492462 D w δ u) (hL : w135607 D w δ q u) : w135607 D w δ q (u ∘ τ) := by
  intro σ E hE
  rw [hR]
  exact hL (τ * σ) E hE

theorem w712896 (hA : w851393) (hS : v652425) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : v090508 2 w δ) (hq : w702175 w δ q) (hL : w135607 D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : ¬ w623087 D w u) (hV : max (w (u 2)) (w (u 3)) < n746359 w u)
    (hbe : w (u 0 + u 1) = v081207 w u * n746359 w u) (w890153 : v081207 w u < 1) (hR : w492462 D w δ u = (f670928 D w u * o153732 D w u) ^ 7) :
    False := by
  obtain ⟨τ, e0, e1, e2, w694113⟩ : ∃ τ : Perm (Fin 4), τ 0 = 2 ∧ τ 1 = 3 ∧ τ 2 = 0 ∧ τ 3 = 1 :=
    ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
  have c0 : (u ∘ τ) 0 = u 2 := by rw [Function.comp_apply, e0]
  have c1 : (u ∘ τ) 1 = u 3 := by rw [Function.comp_apply, e1]
  have c2 : (u ∘ τ) 2 = u 0 := by rw [Function.comp_apply, e2]
  have w915672 : (u ∘ τ) 3 = u 1 := by rw [Function.comp_apply, w694113]
  have hu' := w254508 D u τ hu
  have w181890 : w492462 D w δ (u ∘ τ) = w492462 D w δ u := (hS K F D u hu w δ q h2 hδ hq).2.1 τ
  have hnA := w819210 w u τ
  have hep := w563168 D w u τ
  have hnn' : o153732 D w (u ∘ τ) = o153732 D w u := by
    unfold o153732
    rw [w162803, w162803, e0, e1, e2, w694113, max_comm]
  have w553095 : v081207 w (u ∘ τ) = v081207 w u := by
    unfold v081207
    rw [hnA, c0, c1, c2, w915672, min_comm]
  have hs : ∑ i, u i = 0 := hu.eq
  rw [Fin.sum_univ_four] at hs
  have hb : w (u 0 + u 1) = w (u 2 + u 3) := by
    rw [show u 0 + u 1 = -(u 2 + u 3) by linear_combination hs, Valuation.map_neg]
  refine w352220 hA hS K F D (u ∘ τ) hu' w δ q h2 hδ hq (w450310 D w δ q u τ w181890 hL)
    (by rw [hnn', hep]; exact hnn) ?_ (by rw [c0, c1, hnA]; exact hV)
    (by rw [c0, c1, w553095, hnA, ← hb]; exact hbe) (by rw [w553095]; exact w890153)
    (by rw [w181890, hep, hnn']; exact hR)
  intro hN'
  apply hN
  unfold w623087 at hN' ⊢
  rw [c0, c1, w915672, ← hb, hnn', hep] at hN'
  exact ⟨hN'.1, hN'.2.2, hN'.2.1⟩

theorem w440714 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : v407895 D (x / y) = D x / x - D y / y := by
  unfold v407895
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem w391973 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {V c : F}
    (hV : V ≠ 0) (hc : c ≠ 0) :
    w (w403562 D δ (-1 / V) (c * (-1 / V)) + w403562 D δ V c) ≤ max (w (v407895 D V)) (w (v407895 D c)) := by
  have e2 : w ((2 : ℕ) : F) = w 2 := by norm_num
  have hU : (-1 / V : F) ≠ 0 := div_ne_zero (neg_ne_zero.2 one_ne_zero) hV
  have hUV : -1 / V * V = -1 := by field_simp
  have w641463 : D (-1 / V) = D V / V ^ 2 := by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_neg,
      Derivation.map_one_eq_zero]
    field_simp
    simp
  have w579870 : δ 0 = 0 := by
    have h := hδ.add 0 0
    rw [add_zero, Valuation.map_zero, max_self, mul_zero,
      show δ 0 - δ 0 - δ 0 = -δ 0 by ring, Valuation.map_neg] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have w110546 : w (δ 1) ≤ w 2 := by
    have h := hδ.mul 1 1
    simp only [mul_one, one_mul, Valuation.map_one, e2] at h
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h
    exact h
  have w333680 : w (δ (-1)) ≤ w 2 := by
    have h := hδ.add 1 (-1)
    rw [add_neg_cancel, w579870, Valuation.map_neg, Valuation.map_one, max_self, mul_one, e2] at h
    calc w (δ (-1)) = w (-(0 - δ 1 - δ (-1)) - δ 1) := congrArg w (by ring)
      _ ≤ max (w (-(0 - δ 1 - δ (-1)))) (w (δ 1)) := Valuation.map_sub w _ _
      _ ≤ w 2 := max_le (by rw [Valuation.map_neg]; exact h) w110546
  have key : 2 * (w403562 D δ (-1 / V) (c * (-1 / V)) + w403562 D δ V c) =
      -(D c / c) * ((-1 / V) * δ V + V * δ (-1 / V)) -
        (δ (c * (-1 / V)) - c * δ (-1 / V) - (-1 / V) * δ c) / (c * (-1 / V)) *
          (D (-1 / V) / (-1 / V)) := by
    simp only [w403562, symbol, Derivation.leibniz, smul_eq_mul, w641463]
    field_simp
    ring
  have w616946 : w (-1 / V) * w V = 1 := by
    rw [← Valuation.map_mul, hUV, Valuation.map_neg, Valuation.map_one]
  have hA2 : w ((-1 / V) * δ V + V * δ (-1 / V)) ≤ w 2 := by
    have h := hδ.mul (-1 / V) V
    rw [hUV, e2, w616946, mul_one] at h
    calc _ = w (δ (-1) - (δ (-1) - (-1 / V) * δ V - V * δ (-1 / V))) := congrArg w (by ring)
      _ ≤ max (w (δ (-1))) (w (δ (-1) - (-1 / V) * δ V - V * δ (-1 / V))) :=
          Valuation.map_sub w _ _
      _ ≤ w 2 := max_le w333680 h
  have hA1 : w ((δ (c * (-1 / V)) - c * δ (-1 / V) - (-1 / V) * δ c) / (c * (-1 / V))) ≤ w 2 := by
    have h := hδ.mul c (-1 / V)
    rw [e2] at h
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (mul_ne_zero hc hU)), map_mul]
    exact h
  have w965338 : w (D (-1 / V) / (-1 / V)) = w (v407895 D V) := by
    rw [w641463, show D V / V ^ 2 / (-1 / V) = -(D V / V) by field_simp, Valuation.map_neg]
    rfl
  have w137697 : w 2 * w (w403562 D δ (-1 / V) (c * (-1 / V)) + w403562 D δ V c) ≤
      w 2 * max (w (v407895 D V)) (w (v407895 D c)) := by
    rw [← Valuation.map_mul, key]
    refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_mul, Valuation.map_neg, mul_comm]
      exact mul_le_mul' hA2 (le_max_right _ _)
    · rw [Valuation.map_mul, w965338]
      exact mul_le_mul' hA1 (le_max_left _ _)
  by_contra hcon
  push Not at hcon
  exact absurd w137697 (not_le.2 (mul_lt_mul_of_pos_left hcon ((Valuation.pos_iff w).2 h2)))

theorem w180929 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (hsum : u 0 + u 1 + u 2 + u 3 = 0) (w713276 : ∀ i, u i ≠ 0)
    (h23 : u 2 + u 3 ≠ 0) :
    ((u 2 + u 3) / u 1) ^ 2 * v489398 D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * v407895 D (-u 3 / u 1) * (v407895 D ((u 2 + u 3) / u 1) - v407895 D (-u 3 / u 1)) =
      -(u 0 * (u 0 + u 1) * v407895 D (u 1 / u 3) ^ 2 / u 1 ^ 2) +
        (((u 2 + u 3) / u 1) ^ 2 * w403562 D δ (-u 3 / u 1) ((u 2 + u 3) / u 1) ^ 2 +
          ((u 2 + u 3) / u 1) ^ 2 * (q (-u 3 / u 1) / (-u 3 / u 1) ^ 2) *
            v407895 D ((u 2 + u 3) / u 1) ^ 2 +
          q ((u 2 + u 3) / u 1) * v407895 D (-u 3 / u 1) ^ 2 +
          ((u 2 + u 3) / u 1) ^ 2 * v407895 D (u 1 / u 3) ^ 2 +
          -(u 0 ^ 2 * v407895 D (u 1 / u 3) * v407895 D (u 0 / u 1) / u 1 ^ 2)) := by
  have h0 : u 0 = -(u 1 + u 2 + u 3) := by linear_combination hsum
  have w143865 := w713276 0
  have hn1 := w713276 1
  have hn2 := w713276 2
  have hn3 := w713276 3
  have w578075 : u 1 + u 2 + u 3 ≠ 0 := fun h => w143865 (by rw [h0, h, neg_zero])
  unfold v489398
  simp only [v407895, Derivation.leibniz_div, smul_eq_mul, map_add, map_neg]
  rw [h0]
  simp only [map_add, map_neg]
  field_simp
  ring

theorem w005960 (a c G e n : Γ) (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
    (h : (e * n) ^ 7 < ((G / c) ^ 7 * e ^ 2 / (a / c) ^ 5) ^ 7) :
    n * (a ^ 5 * c ^ 2) < G ^ 7 * e := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have h1 : e * n < (G / c) ^ 7 * e ^ 2 / (a / c) ^ 5 := lt_of_pow_lt_pow_left₀ 7 zero_le h
  have h2 : (G / c) ^ 7 * e ^ 2 / (a / c) ^ 5 * (a ^ 5 * c ^ 2) = e * (G ^ 7 * e) := by
    field_simp
  have h4 := mul_lt_mul_of_pos_right h1 (mul_pos (pow_pos ha 5) (pow_pos hc 2))
  rw [h2, mul_assoc] at h4
  exact lt_of_mul_lt_mul_left' h4

theorem w359600 (a c G e n Y : Γ) (ha : 0 < a) (hc : 0 < c) (w292498 : G < a) (hac : a ≤ c)
    (hpp : a * a * Y ^ 7 / c ^ 2 ≤ n) (hK : n * (a ^ 5 * c ^ 2) < G ^ 7 * e)
    (he : e ≤ a / c * Y ^ 7) : False := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have e1 : a * a * Y ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) = a ^ 7 * Y ^ 7 := by field_simp
  have w616420 : G ^ 7 * (a / c) ≤ a ^ 7 := by
    calc G ^ 7 * (a / c) ≤ a ^ 7 * 1 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le w292498.le 7) ((div_le_one₀ hc).2 hac)
      _ = a ^ 7 := mul_one _
  have : a ^ 7 * Y ^ 7 < a ^ 7 * Y ^ 7 := calc
    a ^ 7 * Y ^ 7 = a * a * Y ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) := e1.symm
    _ ≤ n * (a ^ 5 * c ^ 2) := mul_le_mul' hpp le_rfl
    _ < G ^ 7 * e := hK
    _ ≤ G ^ 7 * (a / c * Y ^ 7) := mul_le_mul' le_rfl he
    _ = G ^ 7 * (a / c) * Y ^ 7 := (mul_assoc _ _ _).symm
    _ ≤ a ^ 7 * Y ^ 7 := mul_le_mul' w616420 le_rfl
  exact lt_irrefl _ this

theorem w897352 (a c G e n Z : Γ) (ha : 0 < a) (hc : 0 < c) (w292498 : G < a) (hac : a ≤ c)
    (hpp : c * c * Z ^ 7 / c ^ 2 ≤ n) (hK : n * (a ^ 5 * c ^ 2) < G ^ 7 * e)
    (he : e ≤ a / c * Z ^ 7) : False := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have e1 : c * c * Z ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) = (a ^ 5 * c ^ 2) * Z ^ 7 := by field_simp
  have w616420 : G ^ 7 * (a / c) ≤ a ^ 5 * c ^ 2 := by
    calc G ^ 7 * (a / c) ≤ a ^ 7 * 1 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le w292498.le 7) ((div_le_one₀ hc).2 hac)
      _ = a ^ 5 * a ^ 2 := by rw [mul_one, ← pow_add]
      _ ≤ a ^ 5 * c ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hac 2)
  have : (a ^ 5 * c ^ 2) * Z ^ 7 < (a ^ 5 * c ^ 2) * Z ^ 7 := calc
    (a ^ 5 * c ^ 2) * Z ^ 7 = c * c * Z ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) := e1.symm
    _ ≤ n * (a ^ 5 * c ^ 2) := mul_le_mul' hpp le_rfl
    _ < G ^ 7 * e := hK
    _ ≤ G ^ 7 * (a / c * Z ^ 7) := mul_le_mul' le_rfl he
    _ = G ^ 7 * (a / c) * Z ^ 7 := (mul_assoc _ _ _).symm
    _ ≤ (a ^ 5 * c ^ 2) * Z ^ 7 := mul_le_mul' w616420 le_rfl
  exact lt_irrefl _ this

theorem w624368 (a c G e n X Y : Γ) (ha : 0 < a) (hc : 0 < c) (hac : a ≤ c)
    (hpp : a * a * Y ^ 7 / c ^ 2 ≤ n) (hK : n * (a ^ 5 * c ^ 2) < G ^ 7 * e)
    (he : e = a / c * X ^ 7) : Y * a < G * X := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have e1 : a * a * Y ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) = (Y * a) ^ 7 := by field_simp
  have h1 : a / c * X ^ 7 ≤ X ^ 7 := by
    calc a / c * X ^ 7 ≤ 1 * X ^ 7 := mul_le_mul' ((div_le_one₀ hc).2 hac) le_rfl
      _ = X ^ 7 := one_mul _
  have : (Y * a) ^ 7 < (G * X) ^ 7 := calc
    (Y * a) ^ 7 = a * a * Y ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) := e1.symm
    _ ≤ n * (a ^ 5 * c ^ 2) := mul_le_mul' hpp le_rfl
    _ < G ^ 7 * e := hK
    _ ≤ G ^ 7 * X ^ 7 := by rw [he]; exact mul_le_mul' le_rfl h1
    _ = (G * X) ^ 7 := (mul_pow _ _ _).symm
  exact lt_of_pow_lt_pow_left₀ 7 zero_le this

theorem w107184 (a c G X w847787 e s j : Γ) (ha : 0 < a) (hc : 0 < c) (hG : 0 < G) (hX : 0 < X)
    (w292498 : G < a) (hs : s = a / c) (he : e = a / c * X ^ 7)
    (hj : j = a * a * c * c * (G * w847787 / (a * c)) ^ 7 * c ^ 3)
    (h : (s * e) ^ 6 * j ^ 8 ≤ ((G / c) ^ 7 * e ^ 2 / s ^ 5) ^ 7) : G * w847787 ^ 2 < a * X ^ 2 := by
  subst hs he hj
  have ha' := ha.ne'
  have hc' := hc.ne'
  have hG' := hG.ne'
  have hX' := hX.ne'
  have hM : 0 < G ^ 49 * X ^ 42 / (a ^ 28 * c ^ 28) :=
    div_pos (mul_pos (pow_pos hG _) (pow_pos hX _)) (mul_pos (pow_pos ha _) (pow_pos hc _))
  have e1 : (a / c * (a / c * X ^ 7)) ^ 6 * (a * a * c * c * (G * w847787 / (a * c)) ^ 7 * c ^ 3) ^ 8 =
      (G * w847787 ^ 8) ^ 7 * (G ^ 49 * X ^ 42 / (a ^ 28 * c ^ 28)) := by field_simp
  have e2 : ((G / c) ^ 7 * (a / c * X ^ 7) ^ 2 / (a / c) ^ 5) ^ 7 =
      (a * X ^ 8) ^ 7 * (G ^ 49 * X ^ 42 / (a ^ 28 * c ^ 28)) := by field_simp
  rw [e1, e2] at h
  have h1 : G * w847787 ^ 8 ≤ a * X ^ 8 := by
    by_contra hc1
    push Not at hc1
    exact absurd h (not_le.2 (mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ hc1 zero_le (by norm_num)) hM))
  by_contra w513829
  push Not at w513829
  have w694113 : (G * w847787 ^ 2) ^ 4 = G ^ 3 * (G * w847787 ^ 8) := by field_simp
  have w033666 : (a * X ^ 2) ^ 4 = a ^ 3 * (a * X ^ 8) := by field_simp
  have h5 : a ^ 3 * (a * X ^ 8) ≤ G ^ 3 * (a * X ^ 8) := by
    calc a ^ 3 * (a * X ^ 8) = (a * X ^ 2) ^ 4 := w033666.symm
      _ ≤ (G * w847787 ^ 2) ^ 4 := pow_le_pow_left₀ zero_le w513829 4
      _ = G ^ 3 * (G * w847787 ^ 8) := w694113
      _ ≤ G ^ 3 * (a * X ^ 8) := mul_le_mul' le_rfl h1
  exact absurd h5 (not_le.2 (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ w292498 zero_le (by norm_num))
    (mul_pos ha (pow_pos hX 8))))

theorem w294676 (a G X Y w585370 : Γ) (ha : 0 < a) (hG : 0 < G) (hX : 0 < X) (w292498 : G < a)
    (w817816 : Y * a < G * X) (w513829 : G * w585370 ^ 2 < a * X ^ 2) :
    (G / a) ^ 2 * w585370 ^ 2 < a * G * X ^ 2 / a ^ 2 ∧
      (G / a) ^ 2 * (a * Y / G) ^ 2 < a * G * X ^ 2 / a ^ 2 ∧
      (G / a) ^ 2 * X ^ 2 < a * G * X ^ 2 / a ^ 2 ∧
      a ^ 2 * X * Y / a ^ 2 < a * G * X ^ 2 / a ^ 2 := by
  have ha' := ha.ne'
  have hG' := hG.ne'
  have hk : 0 < G / a ^ 2 := div_pos hG (pow_pos ha 2)
  have w717726 : a * G * X ^ 2 / a ^ 2 = G / a ^ 2 * (a * X ^ 2) := by field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e1 : (G / a) ^ 2 * w585370 ^ 2 = G / a ^ 2 * (G * w585370 ^ 2) := by field_simp
    rw [e1, w717726]
    exact mul_lt_mul_of_pos_left w513829 hk
  · have hYX : Y ≤ X := by
      have : Y * a < X * a :=
        lt_of_lt_of_le w817816 (by rw [mul_comm X]; exact mul_le_mul' w292498.le le_rfl)
      exact (lt_of_mul_lt_mul_right' this).le
    have e1 : (G / a) ^ 2 * (a * Y / G) ^ 2 = 1 / a * (Y * (Y * a)) := by field_simp
    have e2 : a * G * X ^ 2 / a ^ 2 = 1 / a * (X * (G * X)) := by field_simp
    rw [e1, e2]
    refine mul_lt_mul_of_pos_left ?_ (div_pos zero_lt_one ha)
    calc Y * (Y * a) ≤ X * (Y * a) := mul_le_mul' hYX le_rfl
      _ < X * (G * X) := mul_lt_mul_of_pos_left w817816 hX
  · have e1 : (G / a) ^ 2 * X ^ 2 = G / a ^ 2 * (G * X ^ 2) := by field_simp
    rw [e1, w717726]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right w292498 (pow_pos hX 2)) hk
  · have e1 : a ^ 2 * X * Y / a ^ 2 = X / a * (Y * a) := by field_simp
    have e2 : a * G * X ^ 2 / a ^ 2 = X / a * (G * X) := by field_simp
    rw [e1, e2]
    exact mul_lt_mul_of_pos_left w817816 (div_pos hX ha)

theorem w417508 (a c G X : Γ) (ha : a ≠ 0) (hc : c ≠ 0) :
    (c * c * a * a) ^ 2 * (a * G * X ^ 2 / a ^ 2 / c) ^ 7 / c =
      (G / c) ^ 7 * (a / c * X ^ 7) ^ 2 / (a / c) ^ 5 := by
  field_simp

theorem w549181 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (w : Valuation F Γ) (hL : w135607 D w δ q u)
    (hR : w492462 D w δ u = ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / v081207 w u ^ 5) ^ 7)
    (hnA : n746359 w u = w (u 3)) (w890153 : v081207 w u = w (u 1) / w (u 3))
    (w444966 : f670928 D w u = w (u 1) / w (u 3) * w (v407895 D (u 1 / u 3)) ^ 7)
    (w615652 : pp D w u 1 3 = w (u 1) / w (u 3) * w (v407895 D (u 1 / u 3)) ^ 7)
    (hnn : o153732 D w u < f670928 D w u) (w689217 : ∀ j, w (u j) ≤ w (u 3)) (hw0 : w (u 0) = w (u 1))
    (w503105 : w (u 2) = w (u 3)) (w865380 : w (u 2 + u 3) = w (u 0 + u 1))
    (w292498 : w (u 0 + u 1) < w (u 1)) (h13 : w (u 1) < w (u 3)) (ha : 0 < w (u 1)) (hc : 0 < w (u 3))
    (hwH : w (((u 2 + u 3) / u 1) ^ 2 * v489398 D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * v407895 D (-u 3 / u 1) * (v407895 D ((u 2 + u 3) / u 1) - v407895 D (-u 3 / u 1))) =
      w (u 1) * w (u 0 + u 1) * w (v407895 D (u 1 / u 3)) ^ 2 / w (u 1) ^ 2)
    (h1b : w (1 + (u 2 + u 3) / u 1) = 1) : False := by
  set X := w (v407895 D (u 1 / u 3)) with w836095
  have w593120 : ∀ v : Fin 4 → F, pp D w v 3 1 ≤ f670928 D w v := fun v =>
    Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w v p.1 p.2) (Finset.mem_univ (3, 1))
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hs0 : σ 0 = 2 := by decide
  have hs1 : σ 1 = 3 := by decide
  have w344415 : σ 2 = 0 := by decide
  have w874173 : σ 3 = 1 := by decide
  have w732630 : (u ∘ σ) 0 = u 2 := by rw [Function.comp_apply, hs0]
  have hσ1 : (u ∘ σ) 1 = u 3 := by rw [Function.comp_apply, hs1]
  have hσ2 : (u ∘ σ) 2 = u 0 := by rw [Function.comp_apply, w344415]
  have w643469 : (u ∘ σ) 3 = u 1 := by rw [Function.comp_apply, w874173]
  have hH : w057948 D δ q (u ∘ σ) =
      (((u 2 + u 3) / u 1) ^ 2 * v489398 D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * v407895 D (-u 3 / u 1) * (v407895 D ((u 2 + u 3) / u 1) - v407895 D (-u 3 / u 1))) /
        (1 + (u 2 + u 3) / u 1) ^ 2 := by
    simp only [w057948, w732630, hσ1, w643469]
  have w346112 : w (w057948 D δ q (u ∘ σ)) = w (u 1) * w (u 0 + u 1) * X ^ 2 / w (u 1) ^ 2 := by
    rw [hH, map_div₀, hwH, map_pow, h1b, one_pow, div_one]
  have w590860 : n746359 w (u ∘ σ) = w (u 3) :=
    le_antisymm (Finset.sup_le fun j _ => w689217 (σ j))
      (by rw [← hσ1]; exact Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ 1))
  have w710571 : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [w590860, hnA]; rfl
  have w606045 : w623087 D w (u ∘ σ) := by
    refine ⟨?_, ?_, ?_⟩
    · have w217927 : o153732 D w (u ∘ σ) = o153732 D w u := by
        unfold w439130.w559789.o153732; rw [w710571, w710571, hs0, hs1, w344415, w874173, max_comm]
      have w822471 : pp D w u 1 3 ≤ f670928 D w (u ∘ σ) := by
        rw [show pp D w u 1 3 = pp D w (u ∘ σ) 3 1 by rw [w710571, w874173, hs1]]
        exact w593120 (u ∘ σ)
      rw [w217927]
      calc o153732 D w u < f670928 D w u := hnn
        _ = pp D w u 1 3 := by rw [w444966, w615652]
        _ ≤ _ := w822471
    · rw [w732630, hσ1, w865380]; exact w292498.trans h13
    · rw [w732630, hσ1, w643469, w865380]; exact w292498
  have w800715 := hL σ (w057948 D δ q (u ∘ σ) / (u ∘ σ) 0) (Or.inl ⟨w606045, rfl⟩)
  unfold v885041 at w800715
  rw [hR, hnA, w890153, w444966, Fin.prod_univ_four, w732630, hσ1, hσ2, w643469, map_div₀, map_mul, map_pow,
    map_pow, map_div₀, map_mul, map_mul, map_mul, w346112, hw0, w503105,
    ← w417508 (w (u 1)) (w (u 3)) (w (u 0 + u 1)) X ha.ne' hc.ne'] at w800715
  exact lt_irrefl _ w800715

theorem w838605 (hA : w851393) (hS : v652425) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : v090508 2 w δ) (hq : w702175 w δ q) (hL : w135607 D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : w623087 D w u) (h13 : w (u 1) < w (u 3)) (w829611 : (f670928 D w u * o153732 D w u) ^ 7 < w492462 D w δ u)
    (hR : w492462 D w δ u = ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / v081207 w u ^ 5) ^ 7) :
    False := by
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have w713276 := hu.ne
  have w143865 := w713276 0
  have hn1 := w713276 1
  have hn2 := w713276 2
  have hn3 := w713276 3
  have w392273 : (2 : F) ≠ 0 := by
    have h := (_root_.map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have w297025 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have w264593 : u 2 + u 3 ≠ 0 := hu.off 2 3 (by decide)
  have w816150 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have w865380 : w (u 2 + u 3) = w (u 0 + u 1) := by rw [w816150, Valuation.map_neg]
  have hw0 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have w503105 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]
        exact Valuation.map_sub_eq_of_lt_left w (by rw [w865380]; exact hN.2.2)
  have ha : 0 < w (u 1) := (Valuation.pos_iff w).2 hn1
  have hc : 0 < w (u 3) := (Valuation.pos_iff w).2 hn3
  have hG : 0 < w (u 0 + u 1) := (Valuation.pos_iff w).2 w297025
  have w292498 : w (u 0 + u 1) < w (u 1) := hN.2.1
  have w689217 : ∀ j, w (u j) ≤ w (u 3) := by
    intro j
    match j with
    | 0 => exact (hw0.trans_lt h13).le
    | 1 => exact h13.le
    | 2 => exact w503105.le
    | 3 => exact le_rfl
  have hnA : n746359 w u = w (u 3) :=
    le_antisymm (Finset.sup_le fun j _ => w689217 j)
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
  have w890153 : v081207 w u = w (u 1) / w (u 3) := by
    unfold v081207; rw [hnA, hw0, w503105, max_self, max_self, min_eq_left h13.le]
  have hom : ∀ i j, v407895 D (u i / u j) = D (u i) / u i - D (u j) / u j :=
    fun i j => w440714 D (w713276 i) (w713276 j)
  set X := w (v407895 D (u 1 / u 3)) with w836095
  set Y := w (v407895 D (u 0 / u 1)) with w850221
  set Z := w (v407895 D (u 2 / u 3)) with w508491
  have hm : ∀ i, w (D (u i) / u i - D (u 3) / u 3) ≤ max X (max Y Z) := by
    intro i
    match i with
    | 0 =>
      rw [show D (u 0) / u 0 - D (u 3) / u 3 = v407895 D (u 0 / u 1) + v407895 D (u 1 / u 3) by
        rw [hom, hom]; ring]
      exact (Valuation.map_add w _ _).trans
        (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_left _ _))
    | 1 => rw [← hom]; exact le_max_left _ _
    | 2 => rw [← hom]; exact le_max_of_le_right (le_max_right _ _)
    | 3 => rw [sub_self, Valuation.map_zero]; exact zero_le
  have w966180 : ∀ i j, w (v407895 D (u i / u j)) ≤ max X (max Y Z) := by
    intro i j
    rw [hom i j, show D (u i) / u i - D (u j) / u j =
      (D (u i) / u i - D (u 3) / u 3) - (D (u j) / u j - D (u 3) / u 3) by ring]
    exact (Valuation.map_sub w _ _).trans (max_le (hm i) (hm j))
  have hdiag : ∀ i, pp D w u i i = 0 := by
    intro i; unfold pp; rw [div_self (w713276 i)]; simp [v407895]
  have hsym : ∀ i j, pp D w u i j = pp D w u j i := by
    intro i j; unfold pp; rw [hom i j, hom j i]; congr 1
    rw [show u j * u i * (D (u j) / u j - D (u i) / u i) ^ 7 =
      -(u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) by ring, Valuation.map_neg]
  have w992560 : ∀ i j, w (u i) * w (u j) = w (u 1) * w (u 3) →
      pp D w u i j = w (u 1) / w (u 3) * w (v407895 D (u i / u j)) ^ 7 := by
    intro i j hij
    unfold pp
    rw [map_mul, map_mul, map_pow, hij, hnA]
    have := hc.ne'
    field_simp
  have w647096 : f670928 D w u ≤ max (o153732 D w u) (w (u 1) / w (u 3) * max X (max Y Z) ^ 7) := by
    have w168253 : ∀ i j, w (u i) * w (u j) = w (u 1) * w (u 3) →
        pp D w u i j ≤ max (o153732 D w u) (w (u 1) / w (u 3) * max X (max Y Z) ^ 7) := by
      intro i j hij
      rw [w992560 i j hij]
      exact le_max_of_le_right (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (w966180 i j) 7))
    have w253953 : pp D w u 0 1 ≤ o153732 D w u := le_max_left _ _
    have w282191 : pp D w u 2 3 ≤ o153732 D w u := le_max_right _ _
    unfold w439130.w559789.f670928
    refine Finset.sup_le fun p _ => ?_
    obtain ⟨i, j⟩ := p
    dsimp only
    match i, j with
    | 0, 0 => rw [hdiag]; exact zero_le
    | 1, 1 => rw [hdiag]; exact zero_le
    | 2, 2 => rw [hdiag]; exact zero_le
    | 3, 3 => rw [hdiag]; exact zero_le
    | 0, 1 => exact le_max_of_le_left w253953
    | 1, 0 => rw [hsym]; exact le_max_of_le_left w253953
    | 2, 3 => exact le_max_of_le_left w282191
    | 3, 2 => rw [hsym]; exact le_max_of_le_left w282191
    | 0, 2 => exact w168253 0 2 (by rw [hw0, w503105])
    | 0, 3 => exact w168253 0 3 (by rw [hw0])
    | 1, 2 => exact w168253 1 2 (by rw [w503105])
    | 1, 3 => exact w168253 1 3 rfl
    | 2, 0 => exact w168253 2 0 (by rw [w503105, hw0, mul_comm])
    | 2, 1 => exact w168253 2 1 (by rw [w503105, mul_comm])
    | 3, 0 => exact w168253 3 0 (by rw [hw0, mul_comm])
    | 3, 1 => exact w168253 3 1 (mul_comm _ _)
  have w371983 : 0 < f670928 D w u := lt_of_le_of_lt zero_le hnn
  have w545166 : f670928 D w u ≤ w (u 1) / w (u 3) * max X (max Y Z) ^ 7 := by
    rcases le_max_iff.1 w647096 with h | h
    · exact absurd (lt_of_lt_of_le hnn h) (lt_irrefl _)
    · exact h
  have w522571 : w (u 1) / w (u 3) * X ^ 7 ≤ f670928 D w u := by
    rw [← w992560 1 3 rfl]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w u p.1 p.2) (Finset.mem_univ (1, 3))
  have hK : o153732 D w u * (w (u 1) ^ 5 * w (u 3) ^ 2) < w (u 0 + u 1) ^ 7 * f670928 D w u := by
    have h := w829611
    rw [hR, hnA, w890153] at h
    exact w005960 _ _ _ _ _ ha hc w371983 h
  have w015815 : w (u 1) * w (u 1) * Y ^ 7 / w (u 3) ^ 2 ≤ o153732 D w u := by
    have : pp D w u 0 1 = w (u 1) * w (u 1) * Y ^ 7 / w (u 3) ^ 2 := by
      unfold pp; rw [map_mul, map_mul, map_pow, hw0, hnA]
    rw [← this]; exact le_max_left _ _
  have w832416 : w (u 3) * w (u 3) * Z ^ 7 / w (u 3) ^ 2 ≤ o153732 D w u := by
    have : pp D w u 2 3 = w (u 3) * w (u 3) * Z ^ 7 / w (u 3) ^ 2 := by
      unfold pp; rw [map_mul, map_mul, map_pow, w503105, hnA]
    rw [← this]; exact le_max_right _ _
  have w444966 : f670928 D w u = w (u 1) / w (u 3) * X ^ 7 := by
    rcases max_choice X (max Y Z) with hM | hM
    · rw [hM] at w545166; exact le_antisymm w545166 w522571
    · rcases max_choice Y Z with hM' | hM'
      · rw [hM, hM'] at w545166
        exact (w359600 _ _ _ _ _ _ ha hc w292498 h13.le w015815 hK w545166).elim
      · rw [hM, hM'] at w545166
        exact (w897352 _ _ _ _ _ _ ha hc w292498 h13.le w832416 hK w545166).elim
  have w817816 : Y * w (u 1) < w (u 0 + u 1) * X :=
    w624368 _ _ _ _ _ _ _ ha hc h13.le w015815 hK w444966
  have w966046 : 0 < X := by
    rcases (zero_le : (0 : Γ) ≤ X).lt_or_eq with h | h
    · exact h
    · rw [← h] at w444966; simp at w444966; exact absurd w444966 w371983.ne'
  have w322731 : w492462 D w δ u = w439130.w559789.w450672 D w δ u := (hS K F D u hu w δ q h2 hδ hq).2.2 hnn
  have w342257 : (v081207 w u * f670928 D w u) ^ 6 * w439130.w559789.w541482 D w δ u ^ 8 ≤ w492462 D w δ u := by
    rw [w322731]; unfold w439130.w559789.w450672; exact le_max_of_le_right (le_max_left _ _)
  have hjs : w439130.w559789.w541482 D w δ u = w (u 1) * w (u 1) * w (u 3) * w (u 3) *
      (w (u 0 + u 1) * w (w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) / (w (u 1) * w (u 3))) ^ 7 *
        w (u 3) ^ 3 := by
    unfold w439130.w559789.w541482; simp only [hN, ↓reduceIte]
    rw [hnA]
    simp only [Fin.prod_univ_four, w793085, map_mul, map_div₀, map_pow, hw0, w503105]
  have w632629 : w (u 0 + u 1) * w (w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 < w (u 1) * X ^ 2 := by
    have hR' := hR
    rw [hnA] at hR'
    exact w107184 _ _ _ _ _ _ _ _ ha hc hG w966046 w292498 w890153 w444966 hjs (by rw [← hR']; exact w342257)
  have hcc : w (v407895 D ((u 0 + u 1) / u 3)) ≤ X := by
    have e : v407895 D ((u 0 + u 1) / u 3) =
        u 0 * v407895 D (u 0 / u 1) / (u 0 + u 1) + v407895 D (u 1 / u 3) := by
      rw [w440714 D w297025 hn3, hom, hom, map_add]
      field_simp
      ring
    rw [e]
    refine (Valuation.map_add w _ _).trans (max_le ?_ le_rfl)
    rw [map_div₀, map_mul, hw0, div_le_iff₀ hG, mul_comm (w (u 1)), mul_comm X]
    exact w817816.le
  have hJ1 : w (w403562 D δ (-u 3 / u 1) ((u 2 + u 3) / u 1)) ≤
      max (w (w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) X := by
    have w094317 : -u 3 / u 1 = -1 / (u 1 / u 3) := by field_simp
    have w779527 : (u 2 + u 3) / u 1 = (u 0 + u 1) / u 3 * (-1 / (u 1 / u 3)) := by
      rw [w816150]; field_simp
    have hj := w391973 D w δ hδ w392273 (div_ne_zero hn1 hn3) (div_ne_zero w297025 hn3)
    rw [← w779527, ← w094317] at hj
    calc _ = w ((w403562 D δ (-u 3 / u 1) ((u 2 + u 3) / u 1) +
            w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) - w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) :=
          congrArg w (add_sub_cancel_right _ _).symm
      _ ≤ max (w (w403562 D δ (-u 3 / u 1) ((u 2 + u 3) / u 1) +
            w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (w (w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) :=
          Valuation.map_sub w _ _
      _ ≤ _ := max_le (hj.trans (max_le (le_max_right _ _) (hcc.trans (le_max_right _ _))))
          (le_max_left _ _)
  have w719267 :
      w (u 0 + u 1) * w (w403562 D δ (-u 3 / u 1) ((u 2 + u 3) / u 1)) ^ 2 < w (u 1) * X ^ 2 := by
    rcases le_max_iff.1 hJ1 with h | h
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 2)) w632629
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 2))
        (mul_lt_mul_of_pos_right w292498 (pow_pos w966046 2))
  obtain ⟨r1, r2, w080042, w126696⟩ := w294676 _ _ _ _ _ ha hG w966046 w292498 w817816 w719267
  have w278713 : w ((u 2 + u 3) / u 1) = w (u 0 + u 1) / w (u 1) := by rw [map_div₀, w865380]
  have w218734 : v407895 D (-u 3 / u 1) = -v407895 D (u 1 / u 3) := by
    rw [w440714 D (neg_ne_zero.2 hn3) hn1, hom, map_neg]; field_simp; ring
  have w512339 : v407895 D ((u 2 + u 3) / u 1) = u 0 * v407895 D (u 0 / u 1) / (u 0 + u 1) := by
    have hD : D (u 2 + u 3) = -D (u 0 + u 1) := by rw [w816150, map_neg]
    rw [w440714 D w264593 hn1, hD, map_add, hom, w816150]
    field_simp
    ring
  have w688074 : w (v407895 D ((u 2 + u 3) / u 1)) = w (u 1) * Y / w (u 0 + u 1) := by
    rw [w512339, map_div₀, map_mul, hw0]
  have w492985 : 0 < w (-u 3 / u 1) := (Valuation.pos_iff w).2 (div_ne_zero (neg_ne_zero.2 hn3) hn1)
  have w094685 : w (q (-u 3 / u 1) / (-u 3 / u 1) ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos w492985 2)]; exact hq.bound _
  have w668771 : w (-(u 0 * (u 0 + u 1) * v407895 D (u 1 / u 3) ^ 2 / u 1 ^ 2)) =
      w (u 1) * w (u 0 + u 1) * X ^ 2 / w (u 1) ^ 2 := by
    rw [Valuation.map_neg, map_div₀, map_mul, map_mul, map_pow, map_pow, hw0]
  have hwH : w (((u 2 + u 3) / u 1) ^ 2 * v489398 D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * v407895 D (-u 3 / u 1) * (v407895 D ((u 2 + u 3) / u 1) - v407895 D (-u 3 / u 1))) =
      w (u 1) * w (u 0 + u 1) * X ^ 2 / w (u 1) ^ 2 := by
    rw [w180929 D δ q u hsum w713276 w264593]
    refine (Valuation.map_add_eq_of_lt_left w ?_).trans w668771
    rw [w668771]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w
      (Valuation.map_add_lt w ?_ ?_) ?_) ?_) ?_
    · rw [map_mul, map_pow, map_pow, w278713]; exact r1
    · refine lt_of_le_of_lt ?_ r2
      rw [map_mul, map_mul, map_pow, map_pow, w278713, w688074]
      calc _ ≤ (w (u 0 + u 1) / w (u 1)) ^ 2 * 1 * (w (u 1) * Y / w (u 0 + u 1)) ^ 2 :=
            mul_le_mul' (mul_le_mul' le_rfl w094685) le_rfl
        _ = _ := by rw [mul_one]
    · refine lt_of_le_of_lt ?_ w080042
      rw [map_mul, map_pow, w218734, Valuation.map_neg]
      calc _ ≤ w ((u 2 + u 3) / u 1) ^ 2 * X ^ 2 := mul_le_mul' (hq.bound _) le_rfl
        _ = _ := by rw [w278713]
    · rw [map_mul, map_pow, map_pow, w278713]; exact w080042
    · rw [Valuation.map_neg, map_div₀, map_mul, map_mul, map_pow, map_pow, hw0]; exact w126696
  have h1b : w (1 + (u 2 + u 3) / u 1) = 1 := by
    have : 1 + (u 2 + u 3) / u 1 = -(u 0 / u 1) := by rw [w816150]; field_simp; ring
    rw [this, Valuation.map_neg, map_div₀, hw0, div_self ha.ne']
  exact w549181 D δ q u w hL hR hnA w890153 w444966 (w992560 1 3 rfl) hnn w689217 hw0 w503105 w865380 w292498 h13
    ha hc hwH h1b

theorem w974504 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w897359 D u) (σ : Equiv.Perm (Fin 4)) : w897359 D (u ∘ σ) := by
  refine ⟨?_, fun i => hu.ne _, fun i j hij => hu.off _ _ (σ.injective.ne hij), ?_⟩
  · rw [← hu.eq]
    exact Equiv.sum_comp σ u
  · obtain ⟨i, j, h⟩ := hu.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w447162 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem w196162 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [w447162]
  rfl

theorem w435454 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    f670928 D w (u ∘ σ) = f670928 D w u := by
  unfold f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [w196162]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [w196162] using h

theorem w908418 (hA : w851393) (hS : v652425) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : v090508 2 w δ) (hq : w702175 w δ q) (hL : w135607 D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : w623087 D w u) (h31 : w (u 3) < w (u 1)) (w829611 : (f670928 D w u * o153732 D w u) ^ 7 < w492462 D w δ u)
    (hR : w492462 D w δ u = ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / v081207 w u ^ 5) ^ 7) :
    False := by
  obtain ⟨σ, e0, e1, e2, w694113⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = 2 ∧ σ 1 = 3 ∧ σ 2 = 0 ∧ σ 3 = 1 :=
    ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
  have w573381 : w897359 D (u ∘ σ) := w974504 hu σ
  have w666257 : w492462 D w δ (u ∘ σ) = w492462 D w δ u := (hS K F D u hu w δ q h2 hδ hq).2.1 σ
  have hA' : n746359 w (u ∘ σ) = n746359 w u := w447162 w u σ
  have w745764 : f670928 D w (u ∘ σ) = f670928 D w u := w435454 D w u σ
  have hN' : o153732 D w (u ∘ σ) = o153732 D w u := by
    unfold o153732
    rw [w196162, w196162, e0, e1, e2, w694113, max_comm]
  have w553095 : v081207 w (u ∘ σ) = v081207 w u := by
    unfold v081207
    rw [hA']
    simp only [Function.comp_apply, e0, e1, e2, w694113]
    rw [min_comm]
  have hb' : w ((u ∘ σ) 0 + (u ∘ σ) 1) = w (u 0 + u 1) := by
    simp only [Function.comp_apply, e0, e1]
    have hs : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hs, Valuation.map_neg]
  have w606045 : w623087 D w (u ∘ σ) := by
    refine ⟨hN' ▸ w745764 ▸ hN.1, ?_, ?_⟩
    · rw [hb']
      simpa only [Function.comp_apply, e1] using hN.2.2
    · rw [hb']
      simpa only [Function.comp_apply, w694113] using hN.2.1
  have h13 : w ((u ∘ σ) 1) < w ((u ∘ σ) 3) := by
    simpa only [Function.comp_apply, e1, w694113] using h31
  have w980278 : w135607 D w δ q (u ∘ σ) := by
    intro τ E hE
    rw [w666257]
    exact hL (σ * τ) E hE
  have w217927 : o153732 D w (u ∘ σ) < f670928 D w (u ∘ σ) := by rw [hN', w745764]; exact hnn
  have w159459 : (f670928 D w (u ∘ σ) * o153732 D w (u ∘ σ)) ^ 7 < w492462 D w δ (u ∘ σ) := by
    rw [hN', w745764, w666257]; exact w829611
  have w384938 : w492462 D w δ (u ∘ σ) = ((w ((u ∘ σ) 0 + (u ∘ σ) 1) / n746359 w (u ∘ σ)) ^ 7 *
      f670928 D w (u ∘ σ) ^ 2 / v081207 w (u ∘ σ) ^ 5) ^ 7 := by
    rw [w666257, hb', hA', w745764, w553095]; exact hR
  exact w838605 hA hS K F D (u ∘ σ) w573381 w δ q h2 hδ hq w980278 w217927 w606045 h13 w159459 w384938

theorem w264915 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : v407895 D (x / y) = v407895 D x - v407895 D y := by
  unfold v407895
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem w100096 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : v407895 D (-x) = v407895 D x := by
  unfold v407895
  rw [Derivation.map_neg, neg_div_neg_eq]

theorem w057500 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : v090508 2 w δ) : δ 0 = 0 := by
  have := hδ.mul 0 0
  simpa using this

theorem w345774 {F : Type} [Field F] {w : Valuation F Γ} {e g : F} (h2 : (2 : F) ≠ 0)
    (hg : g ≠ 0) (he : w e ≤ w 2 * w g) : w (e / g / 2) ≤ 1 := by
  have h2' : 0 < w 2 := (Valuation.pos_iff w).2 h2
  have hg' : 0 < w g := (Valuation.pos_iff w).2 hg
  rw [map_div₀, map_div₀, div_le_one₀ h2', div_le_iff₀ hg']
  exact he

theorem w395474 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : w (w403562 D δ (-g) h - w403562 D δ g h) ≤ w (v407895 D h) := by
  have e : w403562 D δ (-g) h - w403562 D δ g h = -((δ (-g) + δ g) / g / 2) * v407895 D h := by
    unfold w403562 symbol v407895
    rw [Derivation.map_neg]
    field_simp
    ring
  have he : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have := hδ.add g (-g)
    rw [add_neg_cancel, w057500 hδ, Valuation.map_neg, max_self] at this
    have e2 : (0 : F) - δ g - δ (-g) = -(δ (-g) + δ g) := by ring
    rw [e2, Valuation.map_neg] at this
    simpa using this
  rw [e, map_mul, Valuation.map_neg]
  exact mul_le_of_le_one_left zero_le (w345774 h2 hg he)

theorem w525581 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {x y h : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hh : h ≠ 0) :
    w (w403562 D δ (x * y) h - w403562 D δ x h - w403562 D δ y h) ≤ w (v407895 D h) := by
  have e : w403562 D δ (x * y) h - w403562 D δ x h - w403562 D δ y h =
      (δ (x * y) - x * δ y - y * δ x) / (x * y) / 2 * v407895 D h := by
    unfold w403562 symbol v407895
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
    ring
  have he := hδ.mul x y
  rw [e, map_mul]
  refine mul_le_of_le_one_left zero_le (w345774 h2 (mul_ne_zero hx hy) ?_)
  simpa [map_mul] using he

theorem w034733 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {h : F}
    (hh : h ≠ 0) : w (w403562 D δ 1 h) ≤ w (v407895 D h) := by
  have e : w403562 D δ 1 h = -(-δ 1 / 1 / 2) * v407895 D h := by
    unfold w403562 symbol v407895
    rw [Derivation.map_one_eq_zero]
    field_simp
    ring
  have he : w (-δ 1) ≤ w 2 * w 1 := by
    have := hδ.mul 1 1
    simpa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring] using this
  rw [e, map_mul, Valuation.map_neg]
  exact mul_le_of_le_one_left zero_le (w345774 h2 one_ne_zero he)

theorem w397181 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : w403562 D δ g h = -w403562 D δ h g := by
  unfold w403562 symbol
  rw [mul_comm h g]
  ring

theorem w981002 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) : w403562 D δ g g = 0 := by
  unfold w403562 symbol
  simp

theorem w899791 {F : Type} [Field F] {w : Valuation F Γ} {a b : F} {M : Γ}
    (ha : w a ≤ M) (hb : w b ≤ M) : w (a + b) ≤ M :=
  (Valuation.map_add w a b).trans (max_le ha hb)

theorem w064732 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {x b : F}
    (hx : x ≠ 0) (hb : b ≠ 0) : w (b * w403562 D δ (-x) b - b * w403562 D δ x b) ≤ w (D b) := by
  rw [← mul_sub, map_mul]
  calc w b * w (w403562 D δ (-x) b - w403562 D δ x b) ≤ w b * w (v407895 D b) :=
        mul_le_mul_right (w395474 D hδ h2 hx hb) _
    _ = w (D b) := by rw [← map_mul]; unfold v407895; rw [mul_div_cancel₀ _ hb]

theorem w841806 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {x h : F}
    (hx : x ≠ 0) (hh : h ≠ 0) :
    w (h * w403562 D δ (-x⁻¹) h + h * w403562 D δ x (-(h * x))) ≤ max (w (D h)) (w (h * v407895 D x)) := by
  have hxi : x⁻¹ ≠ 0 := inv_ne_zero hx
  have hhx : h * x ≠ 0 := mul_ne_zero hh hx
  set M := max (w (v407895 D h)) (w (v407895 D x)) with hM
  have e1 := (w395474 D hδ h2 hxi hh).trans (le_max_left _ (w (v407895 D x)))
  have e2 := (w525581 D hδ h2 hx hxi hh).trans (le_max_left _ (w (v407895 D x)))
  have w694113 : w (w403562 D δ (x * x⁻¹) h) ≤ M := by
    rw [mul_inv_cancel₀ hx]; exact (w034733 D hδ h2 hh).trans (le_max_left _ _)
  have w033666 := (w395474 D hδ h2 hhx hx).trans (le_max_right (w (v407895 D h)) _)
  have w574061 := (w525581 D hδ h2 hh hx hx).trans (le_max_right (w (v407895 D h)) _)
  have key : w403562 D δ (-x⁻¹) h + w403562 D δ x (-(h * x)) =
      (w403562 D δ (-x⁻¹) h - w403562 D δ x⁻¹ h) + w403562 D δ (x * x⁻¹) h
        + -(w403562 D δ (x * x⁻¹) h - w403562 D δ x h - w403562 D δ x⁻¹ h)
        + -(w403562 D δ (-(h * x)) x - w403562 D δ (h * x) x)
        + -(w403562 D δ (h * x) x - w403562 D δ h x - w403562 D δ x x) := by
    rw [w397181 D δ x (-(h * x)), w397181 D δ h x, w981002]
    ring
  have hs : w (w403562 D δ (-x⁻¹) h + w403562 D δ x (-(h * x))) ≤ M := by
    rw [key]
    refine w899791
      (w899791 (w899791 (w899791 e1 w694113) ?_) ?_) ?_
    · rw [Valuation.map_neg]; exact e2
    · rw [Valuation.map_neg]; exact w033666
    · rw [Valuation.map_neg]; exact w574061
  rw [← mul_add, map_mul]
  have w706330 : w (D h) = w h * w (v407895 D h) := by
    rw [← map_mul]; unfold v407895; rw [mul_div_cancel₀ _ hh]
  rcases le_max_iff.1 hs with hs | hs
  · exact le_max_of_le_left (w706330 ▸ mul_le_mul_right hs _)
  · exact le_max_of_le_right (by rw [map_mul]; exact mul_le_mul_right hs _)

theorem w891536 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (v : Fin 4 → F) (h3 : v 3 ≠ 0) (h1 : v 1 ≠ 0) (w254759 : v 0 + v 1 ≠ 0)
    (h1b : 1 + (v 0 + v 1) / v 3 ≠ 0) :
    w057948 D δ q v * (1 + (v 0 + v 1) / v 3) ^ 2 =
      ((v 0 + v 1) / v 3 * w403562 D δ (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 2 +
      (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2 * D ((v 0 + v 1) / v 3) ^ 2 +
        q ((v 0 + v 1) / v 3) * v407895 D (-v 1 / v 3) ^ 2 +
        (v 0 + v 1) / v 3 * v407895 D (-v 1 / v 3) * D ((v 0 + v 1) / v 3) +
        v407895 D (-v 1 / v 3) * D ((v 0 + v 1) / v 3) -
        (v 0 + v 1) / v 3 * v407895 D (-v 1 / v 3) ^ 2) := by
  have hb : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero w254759 h3
  unfold w057948
  dsimp only
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 h1b)]
  unfold v489398
  rw [show v407895 D ((v 0 + v 1) / v 3) = D ((v 0 + v 1) / v 3) / ((v 0 + v 1) / v 3) from rfl]
  field_simp
  ring

theorem w901507 {A c β E N Y l n : Γ} (hβ : 0 < β) (w971392 : β < c) (w970366 : c ≤ A)
    (hl : c * l ^ 7 ≤ E * A) (hn : c ^ 2 * n ^ 7 ≤ N * A ^ 2) (w986768 : N ≤ E)
    (K1 : E * N * A ^ 4 < c ^ 4 * Y ^ 14) (K2 : β ^ 7 * E ^ 2 * A ^ 2 < c ^ 9 * Y ^ 14) :
    n < Y ∧ β * l < c * Y ∧ β * l ^ 2 < c * Y ^ 2 ∧ l * n < Y ^ 2 := by
  have hc : 0 < c := hβ.trans w971392
  have hA : 0 < A := hc.trans_le w970366
  have w667311 : c ^ 2 * l ^ 14 ≤ E ^ 2 * A ^ 2 := by
    calc c ^ 2 * l ^ 14 = (c * l ^ 7) ^ 2 := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]
      _ ≤ (E * A) ^ 2 := pow_le_pow_left₀ zero_le hl 2
      _ = E ^ 2 * A ^ 2 := mul_pow _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : c ^ 4 * n ^ 14 < c ^ 4 * Y ^ 14 := by
      calc c ^ 4 * n ^ 14 = (c ^ 2 * n ^ 7) ^ 2 := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]
        _ ≤ (N * A ^ 2) ^ 2 := pow_le_pow_left₀ zero_le hn 2
        _ = N * N * A ^ 4 := by rw [mul_pow, ← pow_mul, sq]
        _ ≤ E * N * A ^ 4 := mul_le_mul_left (mul_le_mul_left w986768 N) _
        _ < c ^ 4 * Y ^ 14 := K1
    exact lt_of_pow_lt_pow_left₀ 14 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 4)).1 h1)
  · have h1 : c ^ 2 * (β * l) ^ 14 < c ^ 2 * (c * Y) ^ 14 := by
      calc c ^ 2 * (β * l) ^ 14 = β ^ 7 * (β ^ 7 * (c ^ 2 * l ^ 14)) := by
            simp only [mul_pow]
            rw [show β ^ 14 = β ^ 7 * β ^ 7 by rw [← pow_add]]
            simp only [mul_assoc, mul_left_comm]
        _ ≤ β ^ 7 * (β ^ 7 * (E ^ 2 * A ^ 2)) := mul_le_mul_right (mul_le_mul_right w667311 _) _
        _ = β ^ 7 * (β ^ 7 * E ^ 2 * A ^ 2) := by simp only [mul_comm, mul_assoc, mul_left_comm]
        _ < β ^ 7 * (c ^ 9 * Y ^ 14) := mul_lt_mul_of_pos_left K2 (pow_pos hβ 7)
        _ ≤ c ^ 7 * (c ^ 9 * Y ^ 14) :=
            mul_le_mul_left (pow_le_pow_left₀ zero_le w971392.le 7) _
        _ = c ^ 2 * (c * Y) ^ 14 := by
            rw [mul_pow, show c ^ 14 = c ^ 5 * c ^ 9 by rw [← pow_add],
              show c ^ 7 = c ^ 2 * c ^ 5 by rw [← pow_add]]
            simp only [mul_assoc]
    exact lt_of_pow_lt_pow_left₀ 14 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 2)).1 h1)
  · have h1 : c ^ 2 * (β * l ^ 2) ^ 7 < c ^ 2 * (c * Y ^ 2) ^ 7 := by
      calc c ^ 2 * (β * l ^ 2) ^ 7 = β ^ 7 * (c ^ 2 * l ^ 14) := by
            simp only [mul_pow, ← pow_mul, Nat.reduceMul]
            simp only [mul_left_comm]
        _ ≤ β ^ 7 * (E ^ 2 * A ^ 2) := mul_le_mul_right w667311 _
        _ = β ^ 7 * E ^ 2 * A ^ 2 := by simp only [mul_comm, mul_assoc]
        _ < c ^ 9 * Y ^ 14 := K2
        _ = c ^ 2 * (c * Y ^ 2) ^ 7 := by
            simp only [mul_pow, ← pow_mul, Nat.reduceMul]
            rw [show c ^ 9 = c ^ 2 * c ^ 7 by rw [← pow_add]]
            simp only [mul_assoc]
    exact lt_of_pow_lt_pow_left₀ 7 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 2)).1 h1)
  · have hK : E * N * A ^ 3 < c ^ 3 * Y ^ 14 := by
      have h1 : A * (E * N * A ^ 3) < A * (c ^ 3 * Y ^ 14) := by
        calc A * (E * N * A ^ 3) = E * N * A ^ 4 := by
              rw [show A ^ 4 = A * A ^ 3 by rw [pow_succ']]
              simp only [mul_assoc, mul_left_comm]
          _ < c ^ 4 * Y ^ 14 := K1
          _ = c * (c ^ 3 * Y ^ 14) := by rw [pow_succ']; simp only [mul_assoc]
          _ ≤ A * (c ^ 3 * Y ^ 14) := mul_le_mul_left w970366 _
      exact (mul_lt_mul_iff_right₀ hA).1 h1
    have h1 : c ^ 3 * (l * n) ^ 7 < c ^ 3 * (Y ^ 2) ^ 7 := by
      calc c ^ 3 * (l * n) ^ 7 = (c * l ^ 7) * (c ^ 2 * n ^ 7) := by
            rw [mul_pow, show c ^ 3 = c * c ^ 2 by rw [pow_succ']]
            simp only [mul_assoc, mul_left_comm]
        _ ≤ (E * A) * (N * A ^ 2) := mul_le_mul' hl hn
        _ = E * N * A ^ 3 := by
            rw [show A ^ 3 = A * A ^ 2 by rw [pow_succ']]
            simp only [mul_comm, mul_assoc, mul_left_comm]
        _ < c ^ 3 * Y ^ 14 := hK
        _ = c ^ 3 * (Y ^ 2) ^ 7 := by rw [← pow_mul]
    exact lt_of_pow_lt_pow_left₀ 7 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 3)).1 h1)

theorem w008924 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hq : w702175 w δ q) (v : Fin 4 → F)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) (w713276 : ∀ i, v i ≠ 0) (w254759 : v 0 + v 1 ≠ 0)
    (w924906 : w (v 0 + v 1) < w (v 3)) (h31 : w (v 3) ≤ w (v 1)) (E N Y : Γ)
    (hl : w (v 1 * v 3 * v407895 D (v 1 / v 3) ^ 7) ≤ E * w (v 1) ^ 2)
    (hn : w (v 2 * v 3 * v407895 D (v 2 / v 3) ^ 7) ≤ N * w (v 1) ^ 2) (w986768 : N ≤ E)
    (K1 : E * N * w (v 1) ^ 4 < w (v 3) ^ 4 * Y ^ 14)
    (K2 : w (v 0 + v 1) ^ 7 * E ^ 2 * w (v 1) ^ 2 < w (v 3) ^ 9 * Y ^ 14) :
    w (D ((v 0 + v 1) / v 3)) < Y ∧ w ((v 0 + v 1) / v 3 * v407895 D (v 1 / v 3)) < Y ∧
    (w ((v 0 + v 1) / v 3 * w403562 D δ (-v 1 / v 3) ((v 0 + v 1) / v 3)) = Y →
      w (w057948 D δ q v) = Y ^ 2) := by
  have h1 := w713276 1
  have h2 := w713276 2
  have h3 := w713276 3
  have hA : 0 < w (v 1) := (Valuation.pos_iff w).2 h1
  have hc : 0 < w (v 3) := (Valuation.pos_iff w).2 h3
  have hβ : 0 < w (v 0 + v 1) := (Valuation.pos_iff w).2 w254759
  have w503105 : w (v 2) = w (v 3) := by
    rw [show v 2 = -((v 0 + v 1) + v 3) by linear_combination hsum, Valuation.map_neg,
      Valuation.map_add_eq_of_lt_right w w924906]
  have hla : v407895 D (-v 1 / v 3) = v407895 D (v 1 / v 3) := by rw [neg_div, w100096]
  set la := v407895 D (v 1 / v 3) with w618638
  set w523663 := v407895 D (v 2 / v 3) with w910417
  set b := (v 0 + v 1) / v 3 with w860044
  have w156631 : b ≠ 0 := div_ne_zero w254759 h3
  have hwb : w b = w (v 0 + v 1) / w (v 3) := map_div₀ _ _ _
  have w826361 : D b = -(v 2 / v 3) * w523663 := by
    rw [w860044, show (v 0 + v 1) / v 3 = -(v 2 / v 3) - 1 by field_simp; linear_combination hsum,
      map_sub, Derivation.map_neg, Derivation.map_one_eq_zero, w910417]
    unfold v407895
    field_simp
    ring
  have w347625 : w (D b) = w w523663 := by
    rw [w826361, map_mul, Valuation.map_neg, map_div₀, w503105, div_self hc.ne', one_mul]
  have hl' : w (v 3) * w la ^ 7 ≤ E * w (v 1) := by
    have : w (v 1) * (w (v 3) * w la ^ 7) ≤ w (v 1) * (E * w (v 1)) := by
      calc w (v 1) * (w (v 3) * w la ^ 7) = w (v 1 * v 3 * la ^ 7) := by
            rw [map_mul, map_mul, map_pow, mul_assoc]
        _ ≤ E * w (v 1) ^ 2 := hl
        _ = w (v 1) * (E * w (v 1)) := by rw [sq]; simp only [mul_left_comm]
    exact le_of_mul_le_mul_left this hA
  have hn' : w (v 3) ^ 2 * w w523663 ^ 7 ≤ N * w (v 1) ^ 2 := by
    calc w (v 3) ^ 2 * w w523663 ^ 7 = w (v 2 * v 3 * w523663 ^ 7) := by
          rw [map_mul, map_mul, map_pow, w503105, sq]
      _ ≤ N * w (v 1) ^ 2 := hn
  obtain ⟨w674330, w399631, w514551, w532452⟩ := w901507 hβ w924906 h31 hl' hn' w986768 K1 K2
  have hY : 0 < Y := lt_of_le_of_lt zero_le w674330
  have w248627 : w (b * la) < Y := by
    rw [map_mul, hwb, div_mul_eq_mul_div, div_lt_iff₀ hc, mul_comm Y]
    exact w399631
  refine ⟨w347625 ▸ w674330, w248627, fun hM => ?_⟩
  have hb1 : w b < 1 := by rw [hwb, div_lt_one₀ hc]; exact w924906
  have h1b : w (1 + b) = 1 := Valuation.map_one_add_of_lt w hb1
  have w847864 : 1 + b ≠ 0 := by
    intro h0; rw [h0, map_zero] at h1b; exact zero_ne_one h1b
  have hex := w891536 D δ q v h3 h1 w254759 w847864
  rw [← w860044, hla] at hex
  have hU : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have w594193 : w ((b * w403562 D δ (-v 1 / v 3) b) ^ 2) = Y ^ 2 := by rw [map_pow, hM]
  have w294601 : ∀ x y : Γ, x < Y → y ≤ Y → x * y < Y ^ 2 := fun x y hx hy =>
    calc x * y ≤ x * Y := mul_le_mul_right hy _
      _ < Y * Y := mul_lt_mul_of_pos_right hx hY
      _ = Y ^ 2 := (sq Y).symm
  have t1 : w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2 * D b ^ 2) < Y ^ 2 := by
    rw [map_mul, map_pow]
    have w908310 : w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2) ≤ 1 := by
      rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hU) 2)]
      exact hq.bound _
    calc w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2) * w (D b) ^ 2 ≤ w (D b) ^ 2 :=
          mul_le_of_le_one_left zero_le w908310
      _ < Y ^ 2 := pow_lt_pow_left₀ (w347625 ▸ w674330) zero_le (by norm_num)
  have t2 : w (q b * la ^ 2) < Y ^ 2 := by
    rw [map_mul, map_pow]
    calc w (q b) * w la ^ 2 ≤ w b ^ 2 * w la ^ 2 := mul_le_mul_left (hq.bound b) _
      _ = w (b * la) ^ 2 := by rw [map_mul, mul_pow]
      _ < Y ^ 2 := pow_lt_pow_left₀ w248627 zero_le (by norm_num)
  have w823203 : w (b * la * D b) < Y ^ 2 := by
    rw [map_mul]; exact w294601 _ _ w248627 (w347625 ▸ w674330).le
  have w748634 : w (la * D b) < Y ^ 2 := by
    rw [map_mul, w347625]; exact w532452
  have w874698 : w (-(b * la ^ 2)) < Y ^ 2 := by
    rw [Valuation.map_neg, map_mul, map_pow, hwb, div_mul_eq_mul_div, div_lt_iff₀ hc,
      mul_comm _ (w (v 3))]
    exact w514551
  have hR : w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2 * D b ^ 2 + q b * la ^ 2 + b * la * D b +
      la * D b - b * la ^ 2) < Y ^ 2 := by
    rw [sub_eq_add_neg]
    exact Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w
      (Valuation.map_add_lt w t1 t2) w823203) w748634) w874698
  have w182475 := Valuation.map_add_eq_of_lt_left w (w594193.symm ▸ hR)
  rw [← hex, map_mul, map_pow, h1b, one_pow, mul_one, w594193] at w182475
  exact w182475

theorem w691763 {F : Type} [Field F] (w : Valuation F Γ) {X Y r : F} (h : X = Y * r)
    (hr : w r = 1) : w X = w Y := by
  rw [h, map_mul, hr, mul_one]

theorem w918027 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (w713276 : ∀ i, u i ≠ 0) (w254759 : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) (a c' J : F)
    (hac : (a = u 1 ∧ c' = u 3) ∨ (a = u 3 ∧ c' = u 1)) :
    (w ((∏ i, u i) * J ^ 7) * w a ^ 3) ^ 2 * w a ^ 4 = w c' ^ 4 * w (a * J) ^ 14 := by
  have hr : w ((u 0 / u 1) ^ 2 * (u 2 / u 3) ^ 2) = 1 := by
    rw [map_mul, map_pow, map_pow, map_div₀, map_div₀, w254759, h23,
      div_self ((Valuation.ne_zero_iff w).2 (w713276 1)),
      div_self ((Valuation.ne_zero_iff w).2 (w713276 3))]
    simp
  have e1 : (w ((∏ i, u i) * J ^ 7) * w a ^ 3) ^ 2 * w a ^ 4 =
      w (((∏ i, u i) * J ^ 7 * a ^ 3) ^ 2 * a ^ 4) := by simp only [map_mul, map_pow]
  have e2 : w c' ^ 4 * w (a * J) ^ 14 = w (c' ^ 4 * (a * J) ^ 14) := by
    simp only [map_mul, map_pow]
  rw [e1, e2]
  refine w691763 w ?_ hr
  rw [Fin.prod_univ_four]
  have := w713276 0
  have := w713276 1
  have := w713276 2
  have := w713276 3
  rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> field_simp

theorem w158566 {E N w541482 S T : Γ} (hjs : w541482 ^ 2 * S = T) (hS : 0 < S)
    (h : (E * N) ^ 7 < w541482 ^ 14) : E * N * S < T := by
  have h' : E * N < w541482 ^ 2 :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (by rw [← pow_mul]; exact h)
  rw [← hjs]
  exact mul_lt_mul_of_pos_right h' hS

theorem w415416 {E w541482 x s A β c T : Γ} (hA : 0 < A) (hs : 0 < s) (hβ : β = x * A)
    (hc : c = s * A) (hjs : w541482 ^ 2 * A ^ 4 = c ^ 4 * T)
    (h : (x ^ 7 * E ^ 2 / s ^ 5) ^ 7 < w541482 ^ 14) : β ^ 7 * E ^ 2 * A ^ 2 < c ^ 9 * T := by
  have h' : x ^ 7 * E ^ 2 / s ^ 5 < w541482 ^ 2 :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (by rw [← pow_mul]; exact h)
  rw [div_lt_iff₀ (pow_pos hs 5)] at h'
  have h'' := mul_lt_mul_of_pos_right h' (pow_pos hA 9)
  calc β ^ 7 * E ^ 2 * A ^ 2 = x ^ 7 * E ^ 2 * A ^ 9 := by
        rw [hβ, mul_pow, show A ^ 9 = A ^ 7 * A ^ 2 by rw [← pow_add]]
        simp only [mul_assoc, mul_left_comm]
    _ < w541482 ^ 2 * s ^ 5 * A ^ 9 := h''
    _ = (s * A) ^ 5 * (w541482 ^ 2 * A ^ 4) := by
        rw [mul_pow, show A ^ 9 = A ^ 5 * A ^ 4 by rw [← pow_add]]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = c ^ 9 * T := by
        rw [hjs, ← hc, show c ^ 9 = c ^ 5 * c ^ 4 by rw [← pow_add], mul_assoc]

theorem w244418 {F : Type} [Field F] (w : Valuation F Γ) (P H x0 a J : F) (ha : a ≠ 0)
    (hx : w x0 = w a) (hH : w H = w ((a * J) ^ 2)) :
    w (P ^ 2 * (H / x0) ^ 7 / x0) ^ 7 = (w (P * J ^ 7) * w a ^ 3) ^ 14 := by
  have e : w (P ^ 2 * (H / x0) ^ 7 / x0) = w ((P * J ^ 7 * a ^ 3) ^ 2) := by
    calc w (P ^ 2 * (H / x0) ^ 7 / x0) = w (P ^ 2 * ((a * J) ^ 2 / a) ^ 7 / a) := by
          simp only [map_mul, map_div₀, map_pow, hx, hH]
      _ = w ((P * J ^ 7 * a ^ 3) ^ 2) := by congr 1; field_simp
  rw [e]
  simp only [map_mul, map_pow]
  rw [← pow_mul]

theorem w810916 (hA : w851393) (hS : v652425) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : v090508 2 w δ) (hq : w702175 w δ q) (hL : w135607 D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : w623087 D w u) (w829611 : (f670928 D w u * o153732 D w u) ^ 7 < w492462 D w δ u)
    (w857782 : ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / v081207 w u ^ 5) ^ 7 < w492462 D w δ u) (w513829 : v081207 w u * f670928 D w u ≤ w541482 D w δ u)
    (hR : w492462 D w δ u = w541482 D w δ u ^ 14) :
    False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have w279899 : (2 : F) ≠ 0 := two_ne_zero
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have w713276 := hu.ne
  have w798896 : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have w264593 : u 2 + u 3 ≠ 0 := hu.off 2 3 (by decide)
  have w816150 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have w865380 : w (u 2 + u 3) = w (u 0 + u 1) := by rw [w816150, Valuation.map_neg]
  have w254759 : w (u 0) = w (u 1) := by
    rw [show u 0 = (u 0 + u 1) - u 1 by ring]
    exact Valuation.map_sub_eq_of_lt_right w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    rw [show u 2 = (u 2 + u 3) - u 3 by ring]
    exact Valuation.map_sub_eq_of_lt_right w (w865380 ▸ hN.2.2)
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hpp : ∀ i j, pp D w u i j ≤ f670928 D w u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hjs : w541482 D w δ u = w ((∏ i, u i) * w793085 D δ u ^ 7) * n746359 w u ^ 3 := by
    unfold w541482; simp only [hN, ↓reduceIte]
  rw [hR, hjs] at w829611 w857782
  have w986768 : o153732 D w u ≤ f670928 D w u := hN.1.le
  have hpos : ∀ i, 0 < w (u i) := fun i => (Valuation.pos_iff w).2 (w713276 i)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  change n746359 w u = w (u i) at hi
  have w869464 : n746359 w u = w (u 1) ∨ n746359 w u = w (u 3) := by
    fin_cases i
    · left; simpa [w254759] using hi
    · left; simpa using hi
    · right; simpa [h23] using hi
    · right; simpa using hi
  rcases w869464 with hA1 | w427030
  ·
    have h31 : w (u 3) ≤ w (u 1) := hA1 ▸ hle 3
    have hl : w (u 1 * u 3 * v407895 D (u 1 / u 3) ^ 7) ≤ f670928 D w u * w (u 1) ^ 2 := by
      have := hpp 1 3
      unfold pp at this
      rwa [hA1, div_le_iff₀ (pow_pos (hpos 1) 2)] at this
    have hn : w (u 2 * u 3 * v407895 D (u 2 / u 3) ^ 7) ≤ o153732 D w u * w (u 1) ^ 2 := by
      have : pp D w u 2 3 ≤ o153732 D w u := le_max_right _ _
      unfold pp at this
      rwa [hA1, div_le_iff₀ (pow_pos (hpos 1) 2)] at this
    have hsq := w918027 w u w713276 w254759 h23 (u 1) (u 3) (w793085 D δ u) (Or.inl ⟨rfl, rfl⟩)
    have w890153 : v081207 w u = w (u 3) / w (u 1) := by
      unfold v081207
      rw [w254759, h23, max_self, max_self, min_eq_right h31, hA1]
    rw [w890153, hA1, ← map_div₀, ← map_div₀] at w857782
    rw [hA1] at w829611
    have K1 := w158566 hsq (pow_pos (hpos 1) 4) w829611
    have K2 := w415416 (hpos 1) ((Valuation.pos_iff w).2 (div_ne_zero (w713276 3) (w713276 1)))
      (by rw [← map_mul, div_mul_cancel₀ _ (w713276 1)]) (by rw [← map_mul, div_mul_cancel₀ _ (w713276 1)])
      hsq w857782
    obtain ⟨w826361, -, hfin⟩ := w008924 D w δ q hq u hsum w713276 w798896 hN.2.2 h31 _ _ _ hl hn w986768
      K1 K2
    have w679729 : u 1 * w793085 D δ u = (u 0 + u 1) / u 3 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3) := by
      have h1 := w713276 1
      have h3 := w713276 3
      unfold w793085
      field_simp
    have hmn := w064732 D hδ w279899 (div_ne_zero (w713276 1) (w713276 3))
      (div_ne_zero w798896 (w713276 3))
    rw [← neg_div] at hmn
    have hM := Valuation.map_eq_of_sub_lt w (lt_of_le_of_lt hmn (by rw [← w679729]; exact w826361))
    rw [← w679729] at hM
    have hH := hfin hM
    have hIs : w293445 D w δ q (u ∘ ⇑(1 : Perm (Fin 4))) (w057948 D δ q u / u 0) := by
      simp only [Perm.coe_one, Function.comp_id]
      exact Or.inl ⟨hN, rfl⟩
    have w800715 := hL 1 _ hIs
    simp only [Perm.coe_one, Function.comp_id] at w800715
    unfold v885041 at w800715
    rw [w244418 w _ _ _ _ _ (w713276 1) w254759 (by rw [hH, map_pow]), hR, hjs, hA1] at w800715
    exact lt_irrefl _ w800715
  ·
    have h13 : w (u 1) ≤ w (u 3) := w427030 ▸ hle 1
    obtain ⟨σ, w732630, hσ1, hσ2, w643469⟩ : ∃ σ : Perm (Fin 4), σ 0 = 2 ∧ σ 1 = 3 ∧ σ 2 = 0 ∧ σ 3 = 1 :=
      ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
    have w961853 : (u ∘ σ) 0 = u 2 := by rw [Function.comp_apply, w732630]
    have hv1 : (u ∘ σ) 1 = u 3 := by rw [Function.comp_apply, hσ1]
    have w291978 : (u ∘ σ) 2 = u 0 := by rw [Function.comp_apply, hσ2]
    have w677075 : (u ∘ σ) 3 = u 1 := by rw [Function.comp_apply, w643469]
    have hl : w ((u ∘ σ) 1 * (u ∘ σ) 3 * v407895 D ((u ∘ σ) 1 / (u ∘ σ) 3) ^ 7) ≤
        f670928 D w u * w ((u ∘ σ) 1) ^ 2 := by
      have := hpp 3 1
      unfold pp at this
      rwa [hv1, w677075, w427030.symm, ← div_le_iff₀ (pow_pos (hpos 3 |>.trans_eq w427030.symm) 2)]
    have hn : w ((u ∘ σ) 2 * (u ∘ σ) 3 * v407895 D ((u ∘ σ) 2 / (u ∘ σ) 3) ^ 7) ≤
        o153732 D w u * w ((u ∘ σ) 1) ^ 2 := by
      have : pp D w u 0 1 ≤ o153732 D w u := le_max_left _ _
      unfold pp at this
      rwa [hv1, w291978, w677075, w427030.symm, ← div_le_iff₀ (pow_pos (hpos 3 |>.trans_eq w427030.symm) 2)]
    have hsq := w918027 w u w713276 w254759 h23 (u 3) (u 1) (w793085 D δ u) (Or.inr ⟨rfl, rfl⟩)
    have w890153 : v081207 w u = w (u 1) / w (u 3) := by
      unfold v081207
      rw [w254759, h23, max_self, max_self, min_eq_left h13, w427030]
    rw [w890153, w427030, ← map_div₀, ← map_div₀] at w857782
    rw [w427030] at w829611
    have K1 := w158566 hsq (pow_pos (hpos 3) 4) w829611
    have K2 := w415416 (hpos 3) ((Valuation.pos_iff w).2 (div_ne_zero (w713276 1) (w713276 3)))
      (by rw [← map_mul, div_mul_cancel₀ _ (w713276 3)]) (by rw [← map_mul, div_mul_cancel₀ _ (w713276 3)])
      hsq w857782
    obtain ⟨w826361, w248627, hfin⟩ := w008924 D w δ q hq (u ∘ σ)
      (by rw [w961853, hv1, w291978, w677075]; linear_combination hsum) (fun i => w713276 (σ i))
      (by rw [w961853, hv1]; exact w264593) (by rw [w961853, hv1, w677075, w865380]; exact hN.2.1)
      (by rw [hv1, w677075]; exact h13) _ _ _ hl hn w986768 (by rw [hv1, w677075]; exact K1)
      (by rw [w961853, hv1, w677075, w865380]; exact K2)
    rw [w961853, hv1, w677075, w816150] at w826361 w248627 hfin
    have h1 := w713276 1
    have h3 := w713276 3
    have hx : u 1 / u 3 ≠ 0 := div_ne_zero h1 h3
    have hh : -(u 0 + u 1) / u 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 w798896) h1
    have hmi := w841806 D hδ w279899 hx hh
    have w779527 : -(-(u 0 + u 1) / u 1 * (u 1 / u 3)) = (u 0 + u 1) / u 3 := by field_simp
    have w094317 : -(u 1 / u 3)⁻¹ = -u 3 / u 1 := by rw [inv_div, neg_div]
    have w918005 : w (-(u 0 + u 1) / u 1 * v407895 D (u 1 / u 3)) =
        w (-(u 0 + u 1) / u 1 * v407895 D (u 3 / u 1)) := by
      rw [w264915 D h1 h3, w264915 D h3 h1,
        show v407895 D (u 1) - v407895 D (u 3) = -(v407895 D (u 3) - v407895 D (u 1)) by ring, mul_neg,
        Valuation.map_neg]
    rw [w779527, w094317, w918005] at hmi
    have w679729 : u 3 * w793085 D δ u = -(-(u 0 + u 1) / u 1 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) := by
      unfold w793085
      field_simp
    have hM := Valuation.map_eq_of_sub_lt w (y := -(u 0 + u 1) / u 1 *
        w403562 D δ (-u 3 / u 1) (-(u 0 + u 1) / u 1))
      (x := -(-(u 0 + u 1) / u 1 * w403562 D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
      (by rw [sub_neg_eq_add, ← w679729]; exact lt_of_le_of_lt hmi (max_lt w826361 w248627))
    rw [← w679729] at hM
    have hH := hfin hM
    have w590860 : n746359 w (u ∘ σ) = n746359 w u := by
      refine le_antisymm (Finset.sup_le fun i _ => hle (σ i)) ?_
      rw [w427030, ← hv1]
      exact Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ 1)
    have w781612 : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
      intro i j
      unfold pp
      rw [w590860]
      rfl
    have hep : f670928 D w u ≤ f670928 D w (u ∘ σ) := by
      refine Finset.sup_le fun c _ => ?_
      calc pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
            rw [w781612, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        _ ≤ f670928 D w (u ∘ σ) := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
            (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    have w217927 : o153732 D w (u ∘ σ) = o153732 D w u := by
      unfold o153732
      rw [w781612, w781612, w732630, hσ1, hσ2, w643469, max_comm]
    have w606045 : w623087 D w (u ∘ σ) := by
      refine ⟨w217927 ▸ lt_of_lt_of_le hN.1 hep, ?_, ?_⟩
      · rw [w961853, hv1, w865380]; exact w865380 ▸ hN.2.2
      · rw [w961853, hv1, w677075, w865380]; exact hN.2.1
    have w800715 := hL σ _ (Or.inl ⟨w606045, rfl⟩)
    unfold v885041 at w800715
    have w728137 : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
    rw [w728137, w961853, w244418 w _ _ _ _ _ h3 h23 (by rw [hH, map_pow]), hR, hjs, w427030] at w800715
    exact lt_irrefl _ w800715

theorem w188498 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : v090508 2 w δ) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have := hδ.add 0 0
    simpa using this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hδ.mul 1 1
    simpa using this
  refine ⟨h1, ?_⟩
  have := hδ.add 1 (-1)
  simp only [add_neg_cancel, h0, zero_sub, Nat.cast_ofNat, map_one, Valuation.map_neg] at this
  rw [show -δ 1 - δ (-1) = -(δ 1 + δ (-1)) by ring, Valuation.map_neg, max_self,
    mul_one] at this
  calc w (δ (-1)) = w ((δ 1 + δ (-1)) - δ 1) := by ring_nf
    _ ≤ max (w (δ 1 + δ (-1))) (w (δ 1)) := Valuation.map_sub w _ _
    _ ≤ w 2 := max_le this h1

theorem w061622 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : w403562 D δ h g = - w403562 D δ g h := by
  unfold w403562 symbol; ring

theorem w854378 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) : w403562 D δ g g = 0 := by
  unfold w403562 symbol; ring

theorem w692225 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {g g' h : F}
    (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (w403562 D δ (g * g') h - w403562 D δ g h - w403562 D δ g' h) ≤ w (v407895 D h) := by
  have e : w403562 D δ (g * g') h - w403562 D δ g h - w403562 D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * v407895 D h / 2 := by
    unfold w403562 symbol v407895; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
  have hm := hδ.mul g g'
  have w503105 : 0 < w 2 := (Valuation.pos_iff w).2 h2
  have hgg : 0 < w (g * g') := (Valuation.pos_iff w).2 (mul_ne_zero hg hg')
  rw [e, map_div₀, map_mul, map_div₀, div_le_iff₀ w503105]
  have h' : w (δ (g * g') - g * δ g' - g' * δ g) / w (g * g') ≤ w 2 := by
    rw [div_le_iff₀ hgg, map_mul]; simpa using hm
  calc _ ≤ w 2 * w (v407895 D h) := mul_le_mul_left h' _
    _ = _ := mul_comm _ _

theorem w153793 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (h2 : (2 : F) ≠ 0) {c h : F} (hc : D c = 0) (hc1 : w c = 1)
    (w943137 : w (δ c) ≤ w 2) (hh : h ≠ 0) : w (w403562 D δ c h) ≤ w (v407895 D h) := by
  have hc0 : c ≠ 0 := fun e => by simp [e] at hc1
  have e : w403562 D δ c h = δ c / c * v407895 D h / 2 := by
    unfold w403562 symbol v407895; rw [hc]; field_simp; ring
  have w503105 : 0 < w 2 := (Valuation.pos_iff w).2 h2
  rw [e, map_div₀, map_mul, map_div₀, hc1, div_one, div_le_iff₀ w503105]
  calc _ ≤ w 2 * w (v407895 D h) := mul_le_mul_left w943137 _
    _ = _ := mul_comm _ _

theorem w260401 {F : Type} [Field F] (w : Valuation F Γ) {M : Γ} {x y z t : F}
    (hx : w x ≤ M) (hy : w y ≤ M) (hz : w z ≤ M) (ht : w t ≤ M) : w (x + y - (z + t)) ≤ M :=
  le_trans (Valuation.map_sub w _ _) (max_le (le_trans (Valuation.map_add w _ _) (max_le hx hy))
    (le_trans (Valuation.map_add w _ _) (max_le hz ht)))

theorem w848427 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : v407895 D (-g) = v407895 D g := by
  unfold v407895; rw [map_neg, neg_div_neg_eq]

theorem w390592 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {g : F} (hg : g ≠ 0) : w (v407895 D g⁻¹) = w (v407895 D g) := by
  have : v407895 D g⁻¹ = - v407895 D g := by
    unfold v407895; rw [Derivation.leibniz_inv, smul_eq_mul]; field_simp
  rw [this, Valuation.map_neg]

theorem w998151 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    w (w403562 D δ (-a) (-b) - w403562 D δ a b) ≤ max (w (v407895 D a)) (w (v407895 D b)) := by
  have hd := w188498 hδ
  have e1 := w692225 D hδ h2 (g := -1) (g' := a) (h := -b) (by norm_num) ha
    (neg_ne_zero.2 hb)
  have e2 := w692225 D hδ h2 (g := -1) (g' := b) (h := a) (by norm_num) hb ha
  have c1 := w153793 D h2 (c := -1) (h := -b) (by simp) (by simp) hd.2
    (neg_ne_zero.2 hb)
  have c2 := w153793 D h2 (c := -1) (h := a) (by simp) (by simp) hd.2 ha
  rw [w848427] at e1 c1
  rw [neg_one_mul] at e1 e2
  have s1 := w061622 D δ (-b) a
  have s2 := w061622 D δ a b
  have e : w403562 D δ (-a) (-b) - w403562 D δ a b =
      (w403562 D δ (-a) (-b) - w403562 D δ (-1) (-b) - w403562 D δ a (-b)) + w403562 D δ (-1) (-b) -
        ((w403562 D δ (-b) a - w403562 D δ (-1) a - w403562 D δ b a) + w403562 D δ (-1) a) := by
    linear_combination s1 - s2
  rw [e]
  exact w260401 w (e1.trans (le_max_right _ _)) (c1.trans (le_max_right _ _))
    (e2.trans (le_max_left _ _)) (c2.trans (le_max_left _ _))

theorem w202582 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    w (w403562 D δ b⁻¹ (a * b⁻¹) - w403562 D δ a b) ≤ max (w (v407895 D a)) (w (v407895 D b)) := by
  have hd := w188498 hδ
  have w521748 : b⁻¹ ≠ 0 := inv_ne_zero hb
  have w694113 := w692225 D hδ h2 (g := a) (g' := b⁻¹) (h := b⁻¹) ha w521748 w521748
  have w033666 := w692225 D hδ h2 (g := b) (g' := b⁻¹) (h := a) hb w521748 ha
  have c := w153793 D h2 (c := 1) (h := a) (by simp) (by simp) hd.1 ha
  rw [w390592 D w hb] at w694113
  rw [mul_inv_cancel₀ hb] at w033666
  have w624511 := w061622 D δ (a * b⁻¹) b⁻¹
  have w886459 := w061622 D δ b⁻¹ a
  have w407511 := w061622 D δ a b
  have z := w854378 D δ b⁻¹
  have e : w403562 D δ b⁻¹ (a * b⁻¹) - w403562 D δ a b = w403562 D δ 1 a + 0 -
      ((w403562 D δ (a * b⁻¹) b⁻¹ - w403562 D δ a b⁻¹ - w403562 D δ b⁻¹ b⁻¹) +
        (w403562 D δ 1 a - w403562 D δ b a - w403562 D δ b⁻¹ a)) := by
    linear_combination w624511 - w886459 - z - w407511
  rw [e]
  exact w260401 w (c.trans (le_max_left _ _)) (by simp)
    (w694113.trans (le_max_right _ _)) (w033666.trans (le_max_left _ _))

theorem w836861 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ q : F → F} (hq : w702175 w δ q) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hlt : max (w (v407895 D g)) (w (v407895 D h)) < w (w403562 D δ g h)) :
    w (v489398 D δ q g h) = w (w403562 D δ g h) ^ 2 := by
  have w377427 : w (q g / g ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hg) 2)]
    exact hq.bound g
  have w348626 : w (q h / h ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hh) 2)]
    exact hq.bound h
  have hY : w (q g / g ^ 2 * v407895 D h ^ 2 + q h / h ^ 2 * v407895 D g ^ 2 + v407895 D g * v407895 D h) <
      w (w403562 D δ g h ^ 2) := by
    rw [map_pow]
    refine lt_of_le_of_lt ?_ (pow_lt_pow_left₀ hlt zero_le two_ne_zero)
    refine le_trans (Valuation.map_add w _ _)
      (max_le (le_trans (Valuation.map_add w _ _) (max_le ?_ ?_)) ?_)
    · rw [map_mul, map_pow]
      calc _ ≤ 1 * w (v407895 D h) ^ 2 := mul_le_mul_left w377427 _
        _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ zero_le (le_max_right _ _) 2
    · rw [map_mul, map_pow]
      calc _ ≤ 1 * w (v407895 D g) ^ 2 := mul_le_mul_left w348626 _
        _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ zero_le (le_max_left _ _) 2
    · rw [map_mul, sq]; exact mul_le_mul' (le_max_left _ _) (le_max_right _ _)
  have w160708 : v489398 D δ q g h = w403562 D δ g h ^ 2 +
      (q g / g ^ 2 * v407895 D h ^ 2 + q h / h ^ 2 * v407895 D g ^ 2 + v407895 D g * v407895 D h) := by
    unfold v489398; ring
  rw [w160708, Valuation.map_add_eq_of_lt_left w hY, map_pow]

theorem w617205 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w897359 D u) (σ : Perm (Fin 4)) : w897359 D (u ∘ σ) where
  eq := by simpa using (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  w727026 := by
    obtain ⟨i, j, h⟩ := hu.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w794322 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  exact le_antisymm
    (Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i)))
    (Finset.sup_le fun i _ => by
      simpa using Finset.le_sup (f := fun j => w ((u ∘ σ) j)) (Finset.mem_univ (σ.symm i)))

theorem w504894 {A P Q s e p J X Y : Γ} (hA : 0 < A) (w513829 : s * e < J)
    (w984489 : J * A ^ 4 = A * A * (P * Q) * Y ^ 7) (hs : Q ≤ s * A) (hp : p * A ^ 2 = P * A * X ^ 7)
    (hpe : p ≤ e) : X < Y := by
  by_contra h
  have h1 : J * A ^ 4 ≤ s * e * A ^ 4 := calc
    J * A ^ 4 = A * A * (P * Q) * Y ^ 7 := w984489
    _ ≤ A * A * (P * Q) * X ^ 7 := mul_le_mul_right (pow_le_pow_left₀ zero_le (not_lt.1 h) 7) _
    _ = Q * (P * A * X ^ 7) * A := by ac_rfl
    _ = Q * (p * A ^ 2) * A := by rw [hp]
    _ ≤ s * A * (p * A ^ 2) * A := mul_le_mul_left (mul_le_mul_left hs _) _
    _ = s * p * A ^ 4 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ ≤ s * e * A ^ 4 := mul_le_mul_left (mul_le_mul_right hpe _) _
  exact absurd (mul_lt_mul_of_pos_right w513829 (pow_pos hA 4)) (not_lt.2 h1)

theorem w494672 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : w897359 D u)
    (hV : max (w (u 0)) (w (u 1)) < n746359 w u) : w (u 2) = n746359 w u ∧ w (u 3) = n746359 w u := by
  have hs : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  have hb : w (u 2 + u 3) < n746359 w u := by
    rw [hs, Valuation.map_neg]; exact lt_of_le_of_lt (Valuation.map_add w _ _) hV
  have le : ∀ i, w (u i) ≤ n746359 w u := fun i => Finset.le_sup (f := fun i => w (u i))
    (Finset.mem_univ i)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  change n746359 w u = w (u i) at hi
  have w506359 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases w506359 with rfl | rfl | rfl | rfl
  · exact absurd hV (not_lt.2 (hi ▸ le_max_left _ _))
  · exact absurd hV (not_lt.2 (hi ▸ le_max_right _ _))
  · refine ⟨hi.symm, le_antisymm (le 3) (not_lt.1 fun h3 => ?_)⟩
    rw [Valuation.map_add_eq_of_lt_left w (hi ▸ h3), ← hi] at hb
    exact lt_irrefl _ hb
  · refine ⟨le_antisymm (le 2) (not_lt.1 fun h2 => ?_), hi.symm⟩
    rw [Valuation.map_add_eq_of_lt_right w (hi ▸ h2), ← hi] at hb
    exact lt_irrefl _ hb

theorem w836226 (hA : w851393) (hS : v652425) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : v090508 2 w δ) (hq : w702175 w δ q) (hL : w135607 D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : ¬ w623087 D w u) (hV : max (w (u 0)) (w (u 1)) < n746359 w u)
    (hbe : w (u 0 + u 1) = v081207 w u * n746359 w u) (w890153 : v081207 w u < 1) (w829611 : (f670928 D w u * o153732 D w u) ^ 7 < w492462 D w δ u)
    (w513829 : v081207 w u * f670928 D w u < w541482 D w δ u) (hR : w492462 D w δ u = w541482 D w δ u ^ 14) :
    False := by
  have w279899 : (2 : F) ≠ 0 := fun h =>
    two_ne_zero ((algebraMap K F).injective (by rw [map_ofNat, h, map_zero]))
  have w921895 : 0 < n746359 w u := lt_of_le_of_lt zero_le hV
  obtain ⟨hu2, hu3⟩ := w494672 w hu hV
  have w713276 : ∀ i, u i ≠ 0 := hu.ne
  have w827614 : v081207 w u * n746359 w u = max (w (u 0)) (w (u 1)) := by
    unfold v081207; rw [hu2, hu3, max_self, min_eq_left hV.le, div_mul_cancel₀ _ w921895.ne']
  have hs : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  set a := u 0 / u 3 with w112074
  set b := u 1 / u 3 with w749989
  have ha : a ≠ 0 := div_ne_zero (w713276 0) (w713276 3)
  have hb : b ≠ 0 := div_ne_zero (w713276 1) (w713276 3)
  have w572148 : u 3 / u 1 = b⁻¹ := by rw [w749989, inv_div]
  have w704676 : u 0 / u 1 = a * b⁻¹ := by
    rw [w112074, w749989, inv_div, div_mul_div_comm, mul_comm (u 3) (u 1),
      mul_div_mul_right _ _ (w713276 3)]
  set Y := w (w403562 D δ b⁻¹ (a * b⁻¹)) with hY
  have hjs : w541482 D w δ u * n746359 w u ^ 4 = n746359 w u * n746359 w u * (w (u 0) * w (u 1)) * Y ^ 7 := by
    have hnx : n746359 w (w023256 u) = n746359 w u := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
      · fin_cases i <;> simp [w023256] <;>
          exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ _)
      · calc n746359 w u = w (w023256 u 0) := by simp [w023256, hu2]
          _ ≤ _ := Finset.le_sup (f := fun i      => w (w023256 u i)) (Finset.mem_univ 0)
    unfold w541482
    rw [if_neg hN, if_neg (ne_of_lt (lt_of_le_of_lt (le_max_left _ _) hV))]
    unfold w648164
    rw [hnx, div_mul_cancel₀ _ (pow_ne_zero 4 w921895.ne')]
    have c0 : w023256 u 0 = u 2 := rfl
    have c1 : w023256 u 1 = u 3 := rfl
    have c2 : w023256 u 2 = u 0 := rfl
    have w915672 : w023256 u 3 = u 1 := rfl
    rw [Fin.prod_univ_four, c0, c1, c2, w915672, w572148, w704676, map_mul, map_pow, map_mul, map_mul,
      map_mul, hu2, hu3]
    ac_rfl
  have w093696 : w (v407895 D a) < Y := by
    refine w504894 w921895 w513829 hjs (by rw [w827614]; exact le_max_right _ _) ?_
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (0, 3)))
    unfold pp
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 w921895.ne'), map_mul, map_mul, map_pow, hu3]
  have w755456 : w (v407895 D b) < Y := by
    have w655721 : w541482 D w δ u * n746359 w u ^ 4 = n746359 w u * n746359 w u * (w (u 1) * w (u 0)) * Y ^ 7 := by
      rw [hjs, mul_comm (w (u 0))]
    refine w504894 w921895 w513829 w655721 (by rw [w827614]; exact le_max_left _ _) ?_
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3)))
    unfold pp
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 w921895.ne'), map_mul, map_mul, map_pow, hu3]
  have hM : max (w (v407895 D a)) (w (v407895 D b)) < Y := max_lt w093696 w755456
  have hab : w (w403562 D δ a b) = Y := by
    refine Valuation.map_eq_of_sub_lt w ?_
    rw [Valuation.map_sub_swap]
    exact lt_of_le_of_lt (w202582 D hδ w279899 ha hb) hM
  have hnab : w (w403562 D δ (-a) (-b)) = Y := by
    rw [← hab]
    refine Valuation.map_eq_of_sub_lt w ?_
    rw [hab]
    exact lt_of_le_of_lt (w998151 D hδ w279899 ha hb) hM
  have w365541 : w (v489398 D δ q (-a) (-b)) = Y ^ 2 := by
    rw [w836861 D hq (neg_ne_zero.2 ha) (neg_ne_zero.2 hb), hnab]
    rw [w848427, w848427, hnab]
    exact hM
  let σ : Perm (Fin 4) := swap 0 1 * swap 0 2
  have hs0 : σ 0 = 2 := by decide
  have hs1 : σ 1 = 0 := by decide
  have w344415 : σ 2 = 1 := by decide
  have w874173 : σ 3 = 3 := by decide
  have w961853 : (u ∘ σ) 0 = u 2 := by rw [Function.comp_apply, hs0]
  have hv1 : (u ∘ σ) 1 = u 0 := by rw [Function.comp_apply, hs1]
  have w291978 : (u ∘ σ) 2 = u 1 := by rw [Function.comp_apply, w344415]
  have w677075 : (u ∘ σ) 3 = u 3 := by rw [Function.comp_apply, w874173]
  have w401429 := w617205 hu σ
  have w590860 : n746359 w (u ∘ σ) = n746359 w u := w794322 w u σ
  have hnot : ∀ v' : Fin 4 → F, w897359 D v' → w (v' 0 + v' 1) = n746359 w v' → ¬ w623087 D w v' := by
    intro v' hv' he hN'
    have hpos : 0 < n746359 w v' := lt_of_lt_of_le ((Valuation.pos_iff w).2 (hv'.ne 0))
      (Finset.le_sup (f := fun i => w (v' i)) (Finset.mem_univ 0))
    have key := w329956 D w v' hv'
    rw [he] at key
    exact absurd key (not_le.2 (mul_lt_mul_of_pos_left hN'.1 (pow_pos hpos 7)))
  have w752278 : ∀ i, ¬ w623087 D w (w694462 i (u ∘ σ)) := by
    intro i
    have w050337 : w897359 D (w694462 i (u ∘ σ)) := w617205 w401429 _
    have hnt : n746359 w (w694462 i (u ∘ σ)) = n746359 w u := by unfold w694462; rw [w794322, w590860]
    fin_cases i
    · refine hnot _ w050337 ?_
      rw [hnt]
      show w ((u ∘ σ) 0 + (u ∘ σ) 1) = n746359 w u
      rw [w961853, hv1]
      exact (Valuation.map_add_eq_of_lt_left w
        (by rw [hu2]; exact lt_of_le_of_lt (le_max_left _ _) hV)).trans hu2
    · refine hnot _ w050337 ?_
      rw [hnt]
      show w ((u ∘ σ) 0 + (u ∘ σ) 2) = n746359 w u
      rw [w961853, w291978]
      exact (Valuation.map_add_eq_of_lt_left w
        (by rw [hu2]; exact lt_of_le_of_lt (le_max_right _ _) hV)).trans hu2
    · intro hN'
      have h3 := hN'.2.2
      change w ((u ∘ σ) 0 + (u ∘ σ) 3) < w ((u ∘ σ) 1) at h3
      rw [w961853, w677075, hv1, hs, Valuation.map_neg, hbe, w827614] at h3
      exact absurd h3 (not_lt.2 (le_max_left _ _))
  have hIs : w293445 D w δ q (u ∘ σ) (v674267 D δ q (u ∘ σ) / (u ∘ σ) 0) :=
    Or.inr ⟨w752278, Or.inl ⟨by rw [w590860, w961853, hu2], rfl⟩⟩
  have w800715 := hL σ _ hIs
  have w502788 : v674267 D δ q (u ∘ σ) = v489398 D δ q (-a) (-b) := by
    unfold v674267; rw [hv1, w291978, w677075, neg_div, neg_div]
  refine absurd w800715 (not_lt.2 ?_)
  rw [hR]
  unfold v885041
  rw [w502788, Fin.prod_univ_four, w961853, hv1, w291978, w677075]
  rw [map_div₀, map_mul, map_pow, map_pow, map_div₀, w365541, map_mul, map_mul, map_mul, hu2, hu3]
  have key : (n746359 w u * w (u 0) * w (u 1) * n746359 w u) ^ 2 * (Y ^ 2 / n746359 w u) ^ 7 / n746359 w u =
      w541482 D w δ u ^ 2 := by
    have w376869 : n746359 w u ^ 8 ≠ 0 := pow_ne_zero 8 w921895.ne'
    apply mul_right_cancel₀ w376869
    rw [div_pow, ← mul_div_assoc, div_div, show n746359 w u ^ 7 * n746359 w u = n746359 w u ^ 8 by
      rw [← pow_succ], div_mul_cancel₀ _ w376869, show w541482 D w δ u ^ 2 * n746359 w u ^ 8 =
      (w541482 D w δ u * n746359 w u ^ 4) ^ 2 by rw [mul_pow, ← pow_mul], hjs]
    simp only [mul_pow, ← pow_mul]
    rw [Nat.mul_comm 2 7]
    ac_rfl
  rw [key, ← pow_mul]

theorem w508252 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : v090508 2 w δ) (x : F) : w (δ (-x) + δ x) ≤ w 2 * w x := by
  have h0 : δ 0 = 0 := by
    have h := hδ.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h
    have : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff w).1 (le_antisymm h zero_le)
    linear_combination -this
  have h := hδ.add x (-x)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at h
  have e : δ (-x) + δ x = -(0 - δ x - δ (-x)) := by ring
  rw [e, Valuation.map_neg]
  exact h

theorem w573084 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    w (w403562 D δ (-x) (-y) - w403562 D δ x y) ≤ max (w (v407895 D x)) (w (v407895 D y)) := by
  have key : w403562 D δ (-x) (-y) - w403562 D δ x y =
      (δ (-y) + δ y) / (2 * y) * v407895 D x - (δ (-x) + δ x) / (2 * x) * v407895 D y := by
    unfold w403562 symbol v407895
    simp only [map_neg]
    field_simp
    ring
  have hb : ∀ z : F, z ≠ 0 → w ((δ (-z) + δ z) / (2 * z)) ≤ 1 := by
    intro z hz
    have hp : 0 < w (2 * z) := (Valuation.pos_iff w).2 (mul_ne_zero h2 hz)
    rw [Valuation.map_div, div_le_one₀ hp, Valuation.map_mul]
    exact w508252 hδ z
  rw [key]
  refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
  · rw [Valuation.map_mul]
    exact le_trans (mul_le_of_le_one_left' (hb y hy)) (le_max_left _ _)
  · rw [Valuation.map_mul]
    exact le_trans (mul_le_of_le_one_left' (hb x hx)) (le_max_right _ _)

theorem w744291 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : v407895 D (x * y) = v407895 D x + v407895 D y := by
  unfold v407895
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem w758867 (hA : w851393) (hS : v652425) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : v090508 2 w δ) (hq : w702175 w δ q) (hL : w135607 D w δ q u)
    (hnn : o153732 D w u < f670928 D w u)
    (hN : ¬ w623087 D w u) (hV : max (w (u 2)) (w (u 3)) < n746359 w u)
    (hbe : w (u 0 + u 1) = v081207 w u * n746359 w u) (w890153 : v081207 w u < 1) (w829611 : (f670928 D w u * o153732 D w u) ^ 7 < w492462 D w δ u)
    (w513829 : v081207 w u * f670928 D w u < w541482 D w δ u) (hR : w492462 D w δ u = w541482 D w δ u ^ 14) :
    False := by
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have w402470 : w (u 2) < n746359 w u := lt_of_le_of_lt (le_max_left _ _) hV
  have w536535 : w (u 3) < n746359 w u := lt_of_le_of_lt (le_max_right _ _) hV
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have w050955 : n746359 w u = w (u i) := hi
  have h0 : w (u 0) = n746359 w u := by
    refine le_antisymm (hle 0) (not_lt.1 fun h => ?_)
    have h1 : w (u 1) < n746359 w u := by
      have e : u 1 = -(u 0 + u 2 + u 3) := by linear_combination hs
      rw [e, Valuation.map_neg]
      exact Valuation.map_add_lt w (Valuation.map_add_lt w h w402470) w536535
    have : w (u i) < n746359 w u := by
      fin_cases i
      · exact h
      · exact h1
      · exact w402470
      · exact w536535
    exact (ne_of_lt this) w050955.symm
  have h1 : w (u 1) = n746359 w u := by
    refine le_antisymm (hle 1) (not_lt.1 fun h => ?_)
    have w918091 : w (u 0) < n746359 w u := by
      have e : u 0 = -(u 1 + u 2 + u 3) := by linear_combination hs
      rw [e, Valuation.map_neg]
      exact Valuation.map_add_lt w (Valuation.map_add_lt w h w402470) w536535
    exact absurd h0 (ne_of_lt w918091)
  have w744165 : ∀ j, ¬ w623087 D w (w694462 j u) := by
    intro j hj
    have h2' := hj.2.1
    fin_cases j
    · exact hN (by simpa [w694462] using hj)
    · simp [w694462, Equiv.swap_apply_of_ne_of_ne] at h2'
      rw [Valuation.map_add_eq_of_lt_left w (h0 ▸ w402470)] at h2'
      exact absurd (lt_trans h2' w402470) (by rw [h0]; exact lt_irrefl _)
    · simp [w694462, Equiv.swap_apply_of_ne_of_ne] at h2'
      rw [Valuation.map_add_eq_of_lt_left w (h0 ▸ w536535)] at h2'
      exact absurd (lt_trans h2' w536535) (by rw [h0]; exact lt_irrefl _)
  have hjs : w541482 D w δ u = w648164 D w δ u := by
    simp only [w541482, hN, h0, ↓reduceIte]
  have hA : 0 < n746359 w u := lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 0)) (hle 0)
  have w671926 : n746359 w u ≠ 0 := hA.ne'
  set m := max (w (u 2)) (w (u 3)) with hm
  have w187560 : 0 < w (u 2) := (Valuation.pos_iff w).2 (hu.ne 2)
  have w850106 : 0 < w (u 3) := (Valuation.pos_iff w).2 (hu.ne 3)
  have hm0 : 0 < m := lt_of_lt_of_le w187560 (le_max_left _ _)
  have w553095 : v081207 w u = m / n746359 w u := by
    unfold v081207; rw [h0, h1, max_self, min_eq_right hV.le]
  have hjk : w648164 D w δ u =
      w (u 2) * w (u 3) * w (w403562 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 / n746359 w u ^ 2 := by
    unfold w648164
    rw [Fin.prod_univ_four, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
      Valuation.map_mul, Valuation.map_pow, h0, h1]
    field_simp
  have hpp : ∀ i j, pp D w u i j ≤ f670928 D w u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hJ' : v081207 w u * f670928 D w u < w648164 D w δ u := hjs ▸ w513829
  have step : ∀ i j x, w (u i) * w (u j) = n746359 w u * x →
      m * x * w (v407895 D (u i / u j)) ^ 7 <
        w (u 2) * w (u 3) * w (w403562 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 := by
    intro i j x hij
    have hlt := lt_of_le_of_lt (mul_le_mul' (le_refl (v081207 w u)) (hpp i j)) hJ'
    have e1 : v081207 w u * pp D w u i j = m * x * w (v407895 D (u i / u j)) ^ 7 / n746359 w u ^ 2 := by
      unfold pp
      rw [w553095, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hij]
      field_simp
    rw [e1, hjk] at hlt
    have hp2 : 0 < n746359 w u ^ 2 := pow_pos hA 2
    have := mul_lt_mul_of_pos_right hlt hp2
    rwa [div_mul_cancel₀ _ hp2.ne', div_mul_cancel₀ _ hp2.ne'] at this
  have w459547 : w (v407895 D (u 1 / u 3)) < w (w403562 D δ (u 1 / u 3) (u 2 / u 3)) := by
    have h := step 1 3 (w (u 3)) (by rw [h1])
    have h' : m * w (u 3) * w (v407895 D (u 1 / u 3)) ^ 7 <
        m * w (u 3) * w (w403562 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 :=
      lt_of_lt_of_le h (mul_le_mul' (mul_le_mul' (le_max_left _ _) le_rfl) le_rfl)
    exact lt_of_pow_lt_pow_left' 7 (lt_of_mul_lt_mul_left' h')
  have w994911 : w (v407895 D (u 2 / u 1)) < w (w403562 D δ (u 1 / u 3) (u 2 / u 3)) := by
    have h := step 2 1 (w (u 2)) (by rw [h1, mul_comm])
    have h' : m * w (u 2) * w (v407895 D (u 2 / u 1)) ^ 7 <
        m * w (u 2) * w (w403562 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 :=
      lt_of_lt_of_le h (by
        rw [mul_comm m (w (u 2))]
        exact mul_le_mul' (mul_le_mul' le_rfl (le_max_right _ _)) le_rfl)
    exact lt_of_pow_lt_pow_left' 7 (lt_of_mul_lt_mul_left' h')
  have w824485 : w (v407895 D (u 2 / u 3)) < w (w403562 D δ (u 1 / u 3) (u 2 / u 3)) := by
    have e : u 2 / u 3 = u 2 / u 1 * (u 1 / u 3) := by
      field_simp [hu.ne 1, hu.ne 3]
    calc w (v407895 D (u 2 / u 3)) = w (v407895 D (u 2 / u 1) + v407895 D (u 1 / u 3)) := by
          rw [e, w744291 D (div_ne_zero (hu.ne 2) (hu.ne 1))
            (div_ne_zero (hu.ne 1) (hu.ne 3))]
      _ < _ := Valuation.map_add_lt w w994911 w459547
  have w279899 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  have hon : ∀ x y : F, v407895 D (-x / y) = v407895 D (x / y) := by
    intro x y; unfold v407895; rw [neg_div, map_neg, neg_div_neg_eq]
  have w953326 : w (w403562 D δ (-u 1 / u 3) (-u 2 / u 3)) = w (w403562 D δ (u 1 / u 3) (u 2 / u 3)) := by
    have hd := w573084 D hδ w279899 (div_ne_zero (hu.ne 1) (hu.ne 3))
      (div_ne_zero (hu.ne 2) (hu.ne 3))
    have hd' := lt_of_le_of_lt hd (max_lt w459547 w824485)
    rw [neg_div, neg_div]
    calc _ = w (w403562 D δ (u 1 / u 3) (u 2 / u 3) +
          (w403562 D δ (-(u 1 / u 3)) (-(u 2 / u 3)) - w403562 D δ (u 1 / u 3) (u 2 / u 3))) := by ring_nf
      _ = _ := Valuation.map_add_eq_of_lt_left w hd'
  have hqb : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    have hp : 0 < w (x ^ 2) := (Valuation.pos_iff w).2 (pow_ne_zero 2 hx)
    rw [Valuation.map_div, div_le_one₀ hp, Valuation.map_pow]
    exact hq.bound x
  have w365541 : w (v674267 D δ q u) = w (w403562 D δ (u 1 / u 3) (u 2 / u 3)) ^ 2 := by
    set w271445 := w (w403562 D δ (u 1 / u 3) (u 2 / u 3)) with hj0
    have ha' : w (v407895 D (-u 1 / u 3)) < w271445 := (hon _ _).symm ▸ w459547
    have hb' : w (v407895 D (-u 2 / u 3)) < w271445 := (hon _ _).symm ▸ w824485
    have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne 1)) (hu.ne 3)
    have hh' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne 2)) (hu.ne 3)
    have w555321 : 0 < w271445 := lt_of_le_of_lt zero_le w459547
    have sq : ∀ a b : Γ, a < w271445 → b < w271445 → a * b < w271445 ^ 2 := fun a b ha hb => by
      rw [pow_two]
      calc a * b ≤ a * w271445 := mul_le_mul' le_rfl hb.le
        _ < w271445 * w271445 := mul_lt_mul_of_pos_right ha w555321
    unfold v674267 v489398
    rw [show ∀ a b c d : F, a + b + c + d = a + (b + c + d) from fun a b c d => by ring]
    rw [Valuation.map_add_eq_of_lt_left w, Valuation.map_pow, w953326]
    rw [Valuation.map_pow, w953326]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w ?_ ?_) ?_
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hqb _ hg))
        (by rw [pow_two]; exact sq _ _ hb' hb')
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hqb _ hh'))
        (by rw [pow_two]; exact sq _ _ ha' ha')
    · rw [Valuation.map_mul]
      exact sq _ _ ha' hb'
  have hIs : w293445 D w δ q u (v674267 D δ q u / u 0) := Or.inr ⟨w744165, Or.inl ⟨h0, rfl⟩⟩
  have w800715 := hL (Equiv.refl _) _ hIs
  have w247376 : v885041 w u (v674267 D δ q u / u 0) = w492462 D w δ u := by
    rw [hR, hjs]
    unfold v885041 w648164
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      Valuation.map_div, w365541, h0, Valuation.map_mul, Valuation.map_pow]
    field_simp
  exact lt_irrefl _ (w247376 ▸ w800715)


theorem w880236 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w897359 D u) : u 0 + u 1 + u 2 + u 3 = 0 := by
  simpa [Fin.sum_univ_four] using hu.eq

theorem w046069 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ n746359 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem w678566 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : w897359 D u) : 0 < n746359 w u :=
  lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 0)) (w046069 w u 0)

theorem w107252 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (hA : 0 < n746359 w u) :
    v081207 w u * n746359 w u = min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) := by
  unfold v081207; exact div_mul_cancel₀ _ hA.ne'

theorem w143946 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (hA : 0 < n746359 w u) :
    v081207 w u ≤ 1 := by
  unfold v081207
  rw [div_le_one₀ hA]
  exact le_trans (min_le_left _ _) (max_le (w046069 w u 0) (w046069 w u 1))

theorem w329787 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : w897359 D u) : 0 < v081207 w u := by
  have hA := w678566 w hu
  unfold v081207
  refine div_pos ?_ hA
  refine lt_min (lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 0)) (le_max_left _ _))
    (lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 2)) (le_max_left _ _))

theorem w332317 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : w897359 D u) (hnn : o153732 D w u < f670928 D w u)
    (hN : ¬ w623087 D w u) : w (u 0 + u 1) = v081207 w u * n746359 w u := by
  rw [w107252 w u (w678566 w hu)]
  have h23 : u 0 + u 1 = -(u 2 + u 3) := by linear_combination w880236 hu
  have hb : w (u 0 + u 1) = w (u 2 + u 3) := by rw [h23, Valuation.map_neg]
  apply le_antisymm
  · exact le_min (Valuation.map_add w _ _) (hb ▸ Valuation.map_add w _ _)
  · unfold w623087 at hN
    push Not at hN
    rcases le_or_gt (w (u 1)) (w (u 0 + u 1)) with h1 | h1
    · apply min_le_of_left_le
      refine max_le ?_ h1
      calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
        _ ≤ max (w (u 0 + u 1)) (w (u 1)) := Valuation.map_sub w _ _
        _ = w (u 0 + u 1) := max_eq_left h1
    · have h3 : w (u 3) ≤ w (u 2 + u 3) := hb ▸ hN hnn h1
      apply min_le_of_right_le
      rw [hb]
      refine max_le ?_ h3
      calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
        _ ≤ max (w (u 2 + u 3)) (w (u 3)) := Valuation.map_sub w _ _
        _ = w (u 2 + u 3) := max_eq_left h3

theorem w855851 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : w897359 D u) (hnn : o153732 D w u < f670928 D w u)
    (hN : ¬ w623087 D w u) : v081207 w u < 1 := by
  have hA := w678566 w hu
  refine lt_of_le_of_ne (w143946 w u hA) fun h1 => ?_
  have hb := w332317 w hu hnn hN
  rw [h1, one_mul] at hb
  have key := w329956 D w u hu
  rw [hb] at key
  exact absurd key (not_le.2 (mul_lt_mul_of_pos_left hnn (pow_pos hA 7)))

theorem w434964 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (hA : 0 < n746359 w u)
    (h : v081207 w u < 1) : max (w (u 0)) (w (u 1)) < n746359 w u ∨ max (w (u 2)) (w (u 3)) < n746359 w u := by
  unfold v081207 at h
  rw [div_lt_one₀ hA] at h
  exact min_lt_iff.1 h

theorem w742103 {E N s : Γ} (w800076 : 0 < E) (h : (E * N) ^ 7 < (s * E) ^ 14) : N < s ^ 2 * E := by
  have h' : (E * N) ^ 7 < (E * (s ^ 2 * E)) ^ 7 := by
    rw [show (E * (s ^ 2 * E)) ^ 7 = (s * E) ^ 14 by
      rw [mul_left_comm, ← pow_two, ← mul_pow, ← pow_mul]]
    exact h
  have h'' := lt_of_pow_lt_pow_left' 7 h'
  exact lt_of_mul_lt_mul_left' h''


theorem w186539 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : w897359 D u) (hN : w623087 D w u) (h13 : w (u 1) = w (u 3)) :
    ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / v081207 w u ^ 5) ^ 7 ≤ (f670928 D w u * o153732 D w u) ^ 7 := by
  have hA := w678566 w hu
  have w816150 : u 0 + u 1 = -(u 2 + u 3) := by linear_combination w880236 hu
  have hb : w (u 0 + u 1) = w (u 2 + u 3) := by rw [w816150, Valuation.map_neg]
  have w254759 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hb ▸ hN.2.2)
  have hnA : n746359 w u = w (u 1) := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_) (w046069 w u 1)
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact w254759.le
    · exact le_rfl
    · exact (h23.trans h13.symm).le
    · exact h13.symm.le
    · omega
  have w890153 : v081207 w u = 1 := by
    have w713276 : w (u 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu.ne 1)
    unfold v081207
    rw [hnA, w254759, h23, ← h13, max_self, min_self, div_self w713276]
  rw [w890153, one_pow, div_one]
  refine pow_le_pow_left₀ zero_le ?_ 7
  rw [pow_two, ← mul_assoc, mul_comm _ (f670928 D w u)]
  refine mul_le_mul' le_rfl ?_
  have key := w329956 D w u hu
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hA 7), mul_comm (o153732 D w u)]
  exact key

end w526036

theorem w658012 : w709921 := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hδ hq hL hnn
  have w047883 := hS K F D u hu w δ q h2 hδ hq
  have w512847 : w492462 D w δ u = w450672 D w δ u := w047883.2.2 hnn
  have w921895 := w526036.w678566 w hu
  have hE : 0 < f670928 D w u := lt_of_le_of_lt zero_le hnn
  have hs1 : v081207 w u ≤ 1 := w526036.w143946 w u w921895
  have hs0 : 0 < v081207 w u := w526036.w329787 w hu
  unfold w439130.w559789.w450672 at w512847
  set R := w492462 D w δ u with w726349
  set E := f670928 D w u with w730890
  set N := o153732 D w u with w902749
  set s := v081207 w u with w039754
  set J := w541482 D w δ u with w094489
  set b := w (u 0 + u 1) with w860044
  set A := n746359 w u with w948971
  have w048814 : (E * N) ^ 7 ≤ R := w512847 ▸ le_max_of_le_left (le_max_left _ _)
  have w705761 : ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 ≤ R := w512847 ▸ le_max_of_le_left (le_max_right _ _)
  have w594248 : (s * E) ^ 6 * J ^ 8 ≤ R := w512847 ▸ le_max_of_le_right (le_max_left _ _)
  have w815212 : J ^ 14 ≤ R := w512847 ▸ le_max_of_le_right (le_max_right _ _)
  have w829611 : (E * N) ^ 7 < R := by
    by_contra hc
    have w802492 : R = (E * N) ^ 7 := le_antisymm (not_lt.1 hc) w048814
    by_cases hN : w623087 D w u
    · rcases lt_trichotomy (w (u 1)) (w (u 3)) with h | h | h
      · exact w526036.w097956 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h w802492
      · exact w526036.w668948 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h w802492
      · exact w526036.w635691 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h w802492
    · have hbe := w526036.w332317 w hu hnn hN
      have hslt := w526036.w855851 w hu hnn hN
      rcases w526036.w434964 w u w921895 hslt with hV | hV
      · exact w526036.w352220 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt w802492
      · exact w526036.w712896 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt w802492
  have w551013 : ∀ X : Γ, ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 ≤ X → (s * E) ^ 6 * J ^ 8 ≤ X →
      J ^ 14 ≤ X → R ≤ X := by
    intro X h1 h2' h3
    have : R ≤ max ((E * N) ^ 7) X := by
      rw [w512847]
      exact max_le (max_le (le_max_left _ _) (le_max_of_le_right h1))
        (max_le (le_max_of_le_right h2') (le_max_of_le_right h3))
    rcases le_max_iff.1 this with h | h
    · exact absurd (lt_of_lt_of_le w829611 h) (lt_irrefl _)
    · exact h
  by_cases hN : w623087 D w u
  ·
    have w857782 : ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 < R := by
      rcases lt_trichotomy (w (u 1)) (w (u 3)) with h | h | h
      · by_contra hc
        exact w526036.w838605 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h w829611
          (le_antisymm (not_lt.1 hc) w705761)
      · exact lt_of_le_of_lt (w526036.w186539 w hu hN h) w829611
      · by_contra hc
        exact w526036.w908418 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h w829611
          (le_antisymm (not_lt.1 hc) w705761)
    have w513829 : J < s * E := by
      by_contra hc
      push Not at hc
      refine w526036.w810916 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN w829611 w857782 hc
        (le_antisymm ?_ w815212)
      have w933884 : (s * E) ^ 6 * J ^ 8 ≤ J ^ 14 := by
        rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add]]
        exact mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
      have : R ≤ max (max ((E * N) ^ 7) (((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7)) (J ^ 14) := by
        rw [w512847]
        exact max_le (le_max_left _ _) (max_le (le_max_of_le_right w933884) (le_max_right _ _))
      rcases le_max_iff.1 this with h | h
      · exact absurd (lt_of_lt_of_le (max_lt w829611 w857782) h) (lt_irrefl _)
      · exact h
    have w470273 : J ^ 14 ≤ (s * E) ^ 6 * J ^ 8 := by
      rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add]]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le w513829.le 6) le_rfl
    have w224936 : R = (s * E) ^ 6 * J ^ 8 := by
      refine le_antisymm ?_ w594248
      have : R ≤ max (max ((E * N) ^ 7) (((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7)) ((s * E) ^ 6 * J ^ 8) := by
        rw [w512847]
        exact max_le (le_max_left _ _) (max_le (le_max_right _ _) (le_max_of_le_right w470273))
      rcases le_max_iff.1 this with h | h
      · exact absurd (lt_of_lt_of_le (max_lt w829611 w857782) h) (lt_irrefl _)
      · exact h
    have w944431 : (s * E) ^ 6 * J ^ 8 ≤ (s * E) ^ 14 := by
      rw [show (s * E) ^ 14 = (s * E) ^ 6 * (s * E) ^ 8 by rw [← pow_add]]
      exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le w513829.le 8)
    refine ⟨w526036.w742103 hE (lt_of_lt_of_le w829611 (w224936 ▸ w944431)), fun h => absurd hN h,
      fun _ => ⟨w224936, w513829, w829611, w857782⟩⟩
  ·
    have hbe : b = s * A := w526036.w332317 w hu hnn hN
    have hslt := w526036.w855851 w hu hnn hN
    have w627736 : ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 = (s * E) ^ 14 := by
      rw [hbe, mul_div_cancel_right₀ _ w921895.ne']
      have h7 : s ^ 7 * E ^ 2 / s ^ 5 = (s * E) ^ 2 := by
        rw [show s ^ 7 * E ^ 2 = s ^ 5 * (s * E) ^ 2 by rw [mul_pow, ← mul_assoc, ← pow_add]]
        exact mul_div_cancel_left₀ _ (pow_ne_zero _ hs0.ne')
      rw [h7, ← pow_mul]
    have w513829 : J ≤ s * E := by
      by_contra hc
      push Not at hc
      have hlt : (s * E) ^ 14 < J ^ 14 := pow_lt_pow_left₀ hc zero_le (by norm_num)
      have hR : R = J ^ 14 := by
        refine le_antisymm (w551013 _ (w627736 ▸ hlt.le) ?_ le_rfl) w815212
        rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add]]
        exact mul_le_mul' (pow_le_pow_left₀ zero_le hc.le 6) le_rfl
      rcases w526036.w434964 w u w921895 hslt with hV | hV
      · exact w526036.w836226 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt w829611 hc hR
      · exact w526036.w758867 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt w829611 hc hR
    have w802492 : R = (s * E) ^ 14 := by
      refine le_antisymm (w551013 _ w627736.le ?_ (pow_le_pow_left₀ zero_le w513829 14)) (w627736 ▸ w705761)
      rw [show (s * E) ^ 14 = (s * E) ^ 6 * (s * E) ^ 8 by rw [← pow_add]]
      exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le w513829 8)
    exact ⟨w526036.w742103 hE (w802492 ▸ w829611), fun _ => ⟨hslt, w802492⟩, fun h => absurd h hN⟩

end w439130.w559789
