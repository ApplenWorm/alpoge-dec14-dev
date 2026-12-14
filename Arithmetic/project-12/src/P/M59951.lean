import P.M73788

noncomputable section

namespace w439130.w559789

open w439130.w469703
open Classical w439130.w057554 Equiv

namespace w784965

def w628919 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (u : Fin 4 → F) : Γ :=
  max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ (u ∘ Equiv.swap 0 k))

theorem w641135 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun j => w ((u ∘ σ) j)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem w151398 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : v407895 D x⁻¹ = -v407895 D x := by
  unfold v407895
  rw [Derivation.leibniz_inv, smul_eq_mul]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · field_simp

theorem w108962 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u i j = pp D w u j i := by
  unfold pp
  have e : u j / u i = (u i / u j)⁻¹ := (inv_div _ _).symm
  have e2 : u j * u i * (-v407895 D (u i / u j)) ^ 7 = -(u i * u j * v407895 D (u i / u j) ^ 7) := by ring
  rw [e, w151398, e2, Valuation.map_neg]

theorem w283937 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [w641135]
  rfl

theorem w955127 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    f670928 D w (u ∘ σ) = f670928 D w u := by
  unfold f670928
  simp only [w283937]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using this

theorem w160416 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (a b x y : Fin 4)
    (h : a = x ∧ b = y ∨ a = y ∧ b = x) : pp D w u a b = pp D w u x y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact w108962 D w u _ _

theorem w514646 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 3) (a b c d : Fin 4)
    (hT : ∀ j, Equiv.swap (1 : Fin 4) i.succ j = ![a, b, c, d] j) :
    o153732 D w (w694462 i u) = max (pp D w u a b) (pp D w u c d) := by
  unfold o153732
  rw [show w694462 i u = u ∘ (Equiv.swap (1 : Fin 4) i.succ : Equiv.Perm (Fin 4)) from rfl,
    w283937, w283937, hT, hT, hT, hT]
  rfl

theorem w863102 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    (((a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) ∧ (c = 2 ∧ d = 3 ∨ c = 3 ∧ d = 2)) ∨
      ((a = 2 ∧ b = 3 ∨ a = 3 ∧ b = 2) ∧ (c = 0 ∧ d = 1 ∨ c = 1 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 2 ∨ a = 2 ∧ b = 0) ∧ (c = 1 ∧ d = 3 ∨ c = 3 ∧ d = 1)) ∨
      ((a = 1 ∧ b = 3 ∨ a = 3 ∧ b = 1) ∧ (c = 0 ∧ d = 2 ∨ c = 2 ∧ d = 0))) ∨
    (((a = 0 ∧ b = 3 ∨ a = 3 ∧ b = 0) ∧ (c = 2 ∧ d = 1 ∨ c = 1 ∧ d = 2)) ∨
      ((a = 2 ∧ b = 1 ∨ a = 1 ∧ b = 2) ∧ (c = 0 ∧ d = 3 ∨ c = 3 ∧ d = 0))) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

theorem w069179 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (w512847 : ¬ w381277 D w u) (σ : Equiv.Perm (Fin 4)) :
    ¬ w623087 D w (u ∘ σ) := by
  intro hN
  apply w512847
  have hlt : o153732 D w (u ∘ σ) < f670928 D w u := by
    have := hN.1
    rwa [w955127] at this
  unfold o153732 at hlt
  simp only [w283937] at hlt
  have h := w863102 (σ 0) (σ 1) (σ 2) (σ 3) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  all_goals
    rw [w160416 D w u _ _ _ _ h1, w160416 D w u _ _ _ _ h2] at hlt
  · refine ⟨0, ?_⟩
    rw [w514646 D w u 0 0 1 2 3 (fun j => by fin_cases j <;> simp)]
    exact hlt
  · refine ⟨0, ?_⟩
    rw [w514646 D w u 0 0 1 2 3 (fun j => by fin_cases j <;> simp),
      max_comm]
    exact hlt
  · refine ⟨1, ?_⟩
    rw [w514646 D w u 1 0 2 1 3 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def])]
    exact hlt
  · refine ⟨1, ?_⟩
    rw [w514646 D w u 1 0 2 1 3 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def]),
      max_comm]
    exact hlt
  · refine ⟨2, ?_⟩
    rw [w514646 D w u 2 0 3 2 1 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def])]
    exact hlt
  · refine ⟨2, ?_⟩
    rw [w514646 D w u 2 0 3 2 1 (fun j => by fin_cases j <;> simp [Equiv.swap_apply_def]),
      max_comm]
    exact hlt

theorem w744202 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w439130.w559789.w897359 D u) (σ : Equiv.Perm (Fin 4)) :
    w439130.w559789.w897359 D (u ∘ σ) where
  eq := by
    have h := hu.eq
    rw [← Equiv.sum_comp σ u] at h
    exact h
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  w727026 := by
    obtain ⟨i, j, h⟩ := hu.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w099728 {a b : Γ} : a ^ 7 ≤ b ^ 7 ↔ a ≤ b :=
  pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)

theorem w618526 {a b : Γ} : a ^ 7 < b ^ 7 ↔ a < b :=
  pow_lt_pow_iff_left₀ zero_le zero_le (by norm_num)

theorem w756926 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) (E : F) :
    v885041 w (u ∘ σ) E = w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) ^ 7 := by
  unfold v885041
  rw [show (∏ i, (u ∘ σ) i) = ∏ i, u i from Equiv.prod_comp σ u]
  rfl

theorem w135469 {F : Type} [Field F] (w : Valuation F Γ) (P x y : F) :
    w (P * x ^ 7 / y) = w P / w y * w x ^ 7 := by
  rw [map_div₀, map_mul, map_pow, mul_div_right_comm]

theorem w587523 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hA : v090508 2 w δ) (hF : w702175 w δ q) (w070485 : w558669) (w047883 : v652425)
    (w512847 : ¬ w381277 D w u) :
    w628919 D w δ u ≠ 0 ∧ ∀ (σ : Equiv.Perm (Fin 4)) (E : F), w293445 D w δ q (u ∘ σ) E →
      w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) ≤ w628919 D w δ u ^ 2 ∧
      (w448512 D w δ q u (σ 0) → w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) = w628919 D w δ u ^ 2) ∧
      (¬ w448512 D w δ q u (σ 0) → w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) < w628919 D w δ u ^ 2) := by
  have hS : ∀ σ : Equiv.Perm (Fin 4), w439130.w559789.w897359 D (u ∘ σ) := w744202 D u hu
  have w028155 := w047883 K F D u hu w δ q h2 hA hF
  have w181890 : w439130.w559789.w492462 D w δ u = w628919 D w δ u ^ 14 := by
    unfold w439130.w559789.w492462
    simp only [w512847, ↓reduceDIte]
    rfl
  have w428469 : w628919 D w δ u ^ 14 = (w628919 D w δ u ^ 2) ^ 7 := by rw [← pow_mul]
  have hM : w628919 D w δ u ≠ 0 := by
    intro h
    apply w028155.1
    rw [w181890, h]
    exact zero_pow (by norm_num)
  have hM2 : w628919 D w δ u ^ 2 ≠ 0 := pow_ne_zero _ hM
  have hR : ∀ τ : Equiv.Perm (Fin 4), w439130.w559789.w492462 D w δ (u ∘ τ) = (w628919 D w δ u ^ 2) ^ 7 := by
    intro τ
    rw [w028155.2.1 τ, w181890, w428469]
  have hle : ∀ (σ : Equiv.Perm (Fin 4)) (E : F), w293445 D w δ q (u ∘ σ) E →
      w ((∏ i, u i) ^ 2 * E ^ 7 / u (σ 0)) ≤ w628919 D w δ u ^ 2 := by
    intro σ E hE
    have h := ((w070485 K F D (u ∘ σ) (hS σ) w δ q h2 hA hF).2 E hE).1
    rw [w756926, hR] at h
    exact w099728.1 h
  refine ⟨hM, fun σ E hE => ⟨hle σ E hE, fun hr => ?_, fun hr => ?_⟩⟩
  · obtain ⟨τ, E', hτ, w745764, w247376⟩ := hr
    have hT' : w ((∏ i, u i) ^ 2 * E' ^ 7 / u (τ 0)) = w628919 D w δ u ^ 2 := by
      rw [w756926, w181890, w428469] at w247376
      exact le_antisymm (w099728.1 w247376.le) (w099728.1 w247376.ge)
    have w401770 : (τ⁻¹ * σ : Equiv.Perm (Fin 4)) 0 = 0 := by
      simp [Equiv.Perm.mul_apply, ← hτ]
    have hcomp : (u ∘ τ) ∘ (τ⁻¹ * σ : Equiv.Perm (Fin 4)) = u ∘ σ := by
      funext x
      simp
    have w238992 : w293445 D w δ q ((u ∘ τ) ∘ (τ⁻¹ * σ : Equiv.Perm (Fin 4))) E := hcomp ▸ hE
    have hd := ((w070485 K F D (u ∘ τ) (hS τ) w δ q h2 hA hF).2 E' w745764).2 _ E w401770 w238992
    rw [w756926, hR, show w 2 ^ 49 = (w 2 ^ 7) ^ 7 by rw [← pow_mul], ← mul_pow] at hd
    have hd' := w099728.1 hd
    rw [hτ] at hT' hd'
    set C := w ((∏ i, u i) ^ 2) / w (u (σ 0)) with hC
    rw [w135469] at hT' hd' ⊢
    have w353514 : w 2 ^ 7 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    have hlt : C * w (E' - E) ^ 7 < C * w E' ^ 7 := by
      rw [hT']
      refine lt_of_le_of_lt hd' (mul_lt_of_lt_one_left ?_ w353514)
      exact lt_of_le_of_ne zero_le (Ne.symm hM2)
    have hlt' : w (E' - E) < w E' := by
      refine w618526.1 (lt_of_not_ge fun w112245 => ?_)
      exact absurd (mul_le_mul_right w112245 C) (not_le.2 hlt)
    have hw : w E = w E' := by
      have := Valuation.map_sub_eq_of_lt_left w hlt'
      rwa [sub_sub_cancel] at this
    rw [hw, hT']
  · refine lt_of_le_of_ne (hle σ E hE) fun h => hr ⟨σ, E, rfl, hE, ?_⟩
    rw [w756926, h, w181890, w428469]

theorem w513150 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) : v407895 D (g * h) = v407895 D g + v407895 D h := by
  unfold v407895
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem w158339 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : w897359 D u) (i j : Fin 4) (hij : i ≠ j)
    (hi : w (u i) < n746359 w u) (hj : w (u j) < n746359 w u) : pp D w u i j < f670928 D w u := by
  classical
  have w713276 : ∀ m, u m ≠ 0 := hu.ne
  have w595136 : n746359 w u ≠ 0 := by
    intro h0
    have := hi
    rw [h0] at this
    exact (not_lt_of_ge zero_le) this
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun m => w (u m)
  have w844260 : w (u k) = n746359 w u := hk.symm
  have hom : v407895 D (u i / u j) = v407895 D (u i / u k) - v407895 D (u j / u k) := by
    have hq : u i / u k = (u i / u j) * (u j / u k) := by
      field_simp [w713276 i, w713276 j, w713276 k]
    have := w513150 D (u i / u j) (u j / u k) (div_ne_zero (w713276 i) (w713276 j))
      (div_ne_zero (w713276 j) (w713276 k))
    rw [← hq] at this
    rw [this]
    ring
  have hle : ∀ c : Fin 4 × Fin 4, pp D w u c.1 c.2 ≤ f670928 D w u := fun c =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ c)
  have hN2 : (0 : Γ) < n746359 w u ^ 2 := lt_of_le_of_ne zero_le (pow_ne_zero 2 w595136).symm
  rcases eq_or_ne (w (v407895 D (u i / u j))) 0 with h0 | h0
  ·
    have w289198 : pp D w u i j = 0 := by
      unfold pp
      rw [map_mul, map_pow, h0, zero_pow (by norm_num), mul_zero, zero_div]
    rw [w289198]
    obtain ⟨a, b, hab⟩ := hu.w727026
    have hpab : pp D w u a b ≠ 0 := by
      unfold pp
      refine div_ne_zero ?_ (pow_ne_zero 2 w595136)
      rw [map_ne_zero]
      refine mul_ne_zero (mul_ne_zero (w713276 a) (w713276 b)) (pow_ne_zero 7 ?_)
      unfold v407895
      exact div_ne_zero hab (div_ne_zero (w713276 a) (w713276 b))
    exact lt_of_lt_of_le (lt_of_le_of_ne zero_le hpab.symm) (hle (a, b))
  · have w500811 : w (v407895 D (u i / u j)) ≤ max (w (v407895 D (u i / u k))) (w (v407895 D (u j / u k))) := by
      rw [hom]; exact Valuation.map_sub _ _ _
    have key : ∀ a b : Fin 4, w (u b) < n746359 w u →
        w (v407895 D (u i / u j)) ≤ w (v407895 D (u a / u k)) →
        w (u a) * w (u b) = w (u i) * w (u j) → pp D w u i j < pp D w u a k := by
      intro a b hb hx hab
      unfold pp
      rw [div_lt_div_iff_of_pos_right hN2, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
        ← hab, w844260]
      have hx0 : (0 : Γ) < w (v407895 D (u i / u j)) ^ 7 :=
        lt_of_le_of_ne zero_le (pow_ne_zero 7 h0).symm
      have w982738 : w (v407895 D (u i / u j)) ^ 7 ≤ w (v407895 D (u a / u k)) ^ 7 :=
        pow_le_pow_left₀ zero_le hx 7
      have ha0 : (0 : Γ) < w (u a) := lt_of_le_of_ne zero_le ((map_ne_zero w).2 (w713276 a)).symm
      calc w (u a) * w (u b) * w (v407895 D (u i / u j)) ^ 7
          < w (u a) * n746359 w u * w (v407895 D (u i / u j)) ^ 7 :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hb ha0) hx0
        _ ≤ w (u a) * n746359 w u * w (v407895 D (u a / u k)) ^ 7 := mul_le_mul_of_nonneg_left w982738 zero_le
    rcases le_total (w (v407895 D (u j / u k))) (w (v407895 D (u i / u k))) with hxy | hxy
    · have hx : w (v407895 D (u i / u j)) ≤ w (v407895 D (u i / u k)) := by
        simpa [max_eq_left hxy] using w500811
      exact lt_of_lt_of_le (key i j hj hx rfl) (hle (i, k))
    · have hx : w (v407895 D (u i / u j)) ≤ w (v407895 D (u j / u k)) := by
        simpa [max_eq_right hxy] using w500811
      exact lt_of_lt_of_le (key j i hi hx (mul_comm _ _)) (hle (j, k))

theorem w914195 {F : Type} [Field F] (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    ∏ i, u i = u (σ 0) * u (σ 1) * u (σ 2) * u (σ 3) := by
  rw [← Equiv.prod_comp σ u, Fin.prod_univ_four]

theorem w733460 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (M : Γ) (hM : M ≠ 0)
    (hpp : ∀ i j, pp D w u i j ≤ M) (σ : Equiv.Perm (Fin 4))
    (h0 : w (u (σ 0)) < n746359 w u) (h2 : w (u (σ 2)) = n746359 w u) (h3 : w (u (σ 3)) = n746359 w u)
    (hE : w ((∏ i, u i) ^ 2 * ((u ∘ σ) 0 * v674267 D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
      v407895 D ((u ∘ σ) 1 / (u ∘ σ) 3) * w868153 D (u ∘ σ) / (u ∘ σ) 2) ^ 7 / u (σ 0)) = M ^ 2)
    (w745764 : w ((∏ i, u i) ^ 2 * (v674267 D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / u (σ 2)) ^ 7 / u (σ 2)) ≤
      M ^ 2) :
    pp D w u (σ 0) (σ 1) = M ∧ w ((∏ i, u i) * w868153 D (u ∘ σ) ^ 7) / n746359 w u ^ 4 = M := by
  have hP := w914195 u σ
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hg : w868153 D (u ∘ σ) = v407895 D (u (σ 0) / u (σ 1)) + v407895 D (u (σ 2) / u (σ 3)) := rfl
  generalize hH : v674267 D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) = H at hE w745764
  simp only [Function.comp_apply] at hE
  rw [hg] at hE ⊢
  have hk := hu (σ 0); have hs := hu (σ 1); have hr := hu (σ 2); have ht := hu (σ 3)
  have hN : n746359 w u ≠ 0 := by rw [← h2]; exact (Valuation.ne_zero_iff w).2 hr
  have hN' : (0 : Γ) < n746359 w u := zero_lt_iff.2 hN
  have hM' : (0 : Γ) < M := zero_lt_iff.2 hM
  set P := ∏ i, u i with w799076
  set o := v407895 D (u (σ 1) / u (σ 3)) with ho
  set w802905 := v407895 D (u (σ 0) / u (σ 1)) with w122121
  set w538570 := v407895 D (u (σ 2) / u (σ 3)) with w687105
  set N := n746359 w u with w902749
  set C : F := P ^ 2 / (u (σ 0) * u (σ 2)) with hC
  have w819175 : w C ≠ 0 := by
    rw [Valuation.ne_zero_iff, hC, hP]
    exact div_ne_zero (pow_ne_zero _ (by simp [hk, hs, hr, ht])) (mul_ne_zero hk hr)
  set X : F := u (σ 2) * (u (σ 0) * H / u (σ 2) ^ 2 + o * (w802905 + w538570) / u (σ 2)) with hX
  set Y : F := u (σ 0) * (H / u (σ 2)) with hY
  set Z : F := o * (w802905 + w538570) with w512847
  have w331489 : X - Y = Z := by
    rw [hX, hY, w512847]; field_simp; ring
  have w417174 : C * X ^ 7 =
      P ^ 2 * (u (σ 0) * H / u (σ 2) ^ 2 + o * (w802905 + w538570) / u (σ 2)) ^ 7 / u (σ 0) *
        u (σ 2) ^ 6 := by
    rw [hC, hX]; field_simp; ring
  have w679729 : C * Y ^ 7 = P ^ 2 * (H / u (σ 2)) ^ 7 / u (σ 2) * u (σ 0) ^ 6 := by
    rw [hC, hY]; field_simp
  have eZ : C * Z ^ 7 = (u (σ 1) * u (σ 3) * o ^ 7) * (P * (w802905 + w538570) ^ 7) := by
    rw [hC, w512847, hP]; field_simp
  have w943191 : w (C * X ^ 7) = M ^ 2 * N ^ 6 := by
    rw [w417174, map_mul, hE, map_pow, h2]
  have w448475 : w (C * Y ^ 7) < M ^ 2 * N ^ 6 := by
    rw [w679729, map_mul, map_pow]
    calc _ ≤ M ^ 2 * w (u (σ 0)) ^ 6 := mul_le_mul_of_nonneg_right w745764 zero_le
      _ < M ^ 2 * N ^ 6 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h0 zero_le (by norm_num))
          (pow_pos hM' _)
  have hYX : w Y < w X := by
    have h := w448475
    rw [← w943191, map_mul, map_mul, map_pow, map_pow] at h
    exact lt_of_pow_lt_pow_left₀ 7 zero_le (lt_of_mul_lt_mul_left h zero_le)
  have w539138 : w (u (σ 1) * u (σ 3) * o ^ 7) * w (P * (w802905 + w538570) ^ 7) = M ^ 2 * N ^ 6 := by
    rw [← map_mul, ← eZ, ← w331489, map_mul, map_pow, Valuation.map_sub_eq_of_lt_left w hYX, ← map_pow,
      ← map_mul, w943191]
  have w292498 : pp D w u (σ 1) (σ 3) * (w (P * (w802905 + w538570) ^ 7) / N ^ 4) = M ^ 2 := by
    unfold pp
    rw [div_mul_div_comm, w539138, ← pow_add, mul_div_assoc, div_self (pow_ne_zero _ hN), mul_one]
  have w209814 : M ≤ w (P * (w802905 + w538570) ^ 7) / N ^ 4 := by
    refine le_of_mul_le_mul_left ?_ hM'
    calc M * M = M ^ 2 := (sq M).symm
      _ = _ := w292498.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hpp _ _) zero_le
  have hN2 : (0 : Γ) < N ^ 2 := pow_pos hN' _
  have w880662 : (0 : Γ) < N ^ 4 := pow_pos hN' _
  have w360717 : N ^ 4 = N ^ 2 * N ^ 2 := by rw [← pow_add]
  have e1 : w (P * w802905 ^ 7) / N ^ 4 = pp D w u (σ 0) (σ 1) := by
    unfold pp
    rw [← w902749, hP, show u (σ 0) * u (σ 1) * u (σ 2) * u (σ 3) * w802905 ^ 7 =
      u (σ 0) * u (σ 1) * w802905 ^ 7 * (u (σ 2) * u (σ 3)) by ring, map_mul, map_mul w (u (σ 2)),
      h2, h3,
      ← sq, w360717, mul_div_mul_right _ _ (pow_ne_zero 2 hN)]
  have e2 : w (P * w538570 ^ 7) / N ^ 4 =
      pp D w u (σ 2) (σ 3) * (w (u (σ 0)) * w (u (σ 1)) / N ^ 2) := by
    unfold pp
    rw [← w902749, div_mul_div_comm, ← w360717, ← map_mul, ← map_mul, hP]
    congr 2
    ring
  have hx : w (u (σ 0)) * w (u (σ 1)) / N ^ 2 < 1 := by
    rw [div_lt_one₀ hN2]
    calc _ ≤ w (u (σ 0)) * N := mul_le_mul_of_nonneg_left (hle _) zero_le
      _ < N * N := mul_lt_mul_of_pos_right h0 hN'
      _ = N ^ 2 := (sq N).symm
  have hlt : w (P * w538570 ^ 7) / N ^ 4 < M := by
    rw [e2]
    calc _ ≤ M * (w (u (σ 0)) * w (u (σ 1)) / N ^ 2) := mul_le_mul_of_nonneg_right (hpp _ _) zero_le
      _ < M := mul_lt_of_lt_one_right hM' hx
  have hsum := w.map_add w802905 w538570
  rcases le_total (w w538570) (w w802905) with h | h
  · rw [max_eq_left h] at hsum
    have w399561 : w (P * (w802905 + w538570) ^ 7) / N ^ 4 ≤ pp D w u (σ 0) (σ 1) := by
      rw [← e1, div_le_div_iff_of_pos_right w880662, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hsum 7) zero_le
    exact ⟨le_antisymm (hpp _ _) (w209814.trans w399561), le_antisymm (w399561.trans (hpp _ _)) w209814⟩
  · rw [max_eq_right h] at hsum
    have w400025 : w (P * (w802905 + w538570) ^ 7) / N ^ 4 ≤ w (P * w538570 ^ 7) / N ^ 4 := by
      rw [div_le_div_iff_of_pos_right w880662, map_mul, map_mul, map_pow, map_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hsum 7) zero_le
    exact absurd (w209814.trans_lt (w400025.trans_lt hlt)) (lt_irrefl _)

theorem w298385 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hA : v090508 2 w δ)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul]
  have hgh : w g * w h ≠ 0 := mul_ne_zero ((map_ne_zero w).2 hg) ((map_ne_zero w).2 hh)
  calc w (δ (g * h) - g * δ h - h * δ g) / (w g * w h)
      ≤ w 2 * (w g * w h) / (w g * w h) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_left (hA.mul g h) _
    _ = w 2 := by rw [mul_div_assoc, div_self hgh, mul_one]

theorem w439567 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hA : v090508 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have := hA.mul 1 1
  simp only [mul_one, one_mul, map_one] at this
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at this

theorem w657175 {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0) (e : F)
    (he : w e ≤ w 2) : w (e / 2) ≤ 1 := by
  rw [map_div₀, div_eq_mul_inv]
  calc w e * (w 2)⁻¹ ≤ w 2 * (w 2)⁻¹ := mul_le_mul_left he _
    _ = 1 := mul_inv_cancel₀ ((map_ne_zero w).2 h2)

theorem w851358 {F : Type} [Field F] (w : Valuation F Γ) (a b : F) (ha : w a ≤ 1) :
    w (a * b) ≤ w b := by
  rw [map_mul]
  calc w a * w b ≤ 1 * w b := mul_le_mul_left ha _
    _ = w b := one_mul _

theorem w904431 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : v090508 2 w δ) (x y : F) (hx : x ≠ 0)
    (hy : y ≠ 0) :
    w (w403562 D δ (1 / y) (x / y)) ≤ max (w (w403562 D δ x y)) (max (w (v407895 D (x / y))) (w (v407895 D y))) := by
  by_cases w320510 : (2 : F) = 0
  · have : w403562 D δ (1 / y) (x / y) = 0 := by simp [w403562, w320510]
    rw [this, map_zero]
    exact zero_le
  have w838079 := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at w838079
  have w826361 := D.leibniz (1 / y) y
  rw [one_div_mul_cancel hy, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at w826361
  have w130341 : D (x / y) = (D x - x / y * D y) / y := by
    rw [eq_div_iff hy]
    linear_combination -w838079
  have w541904 : D (1 / y) = -(1 / y * D y) / y := by
    rw [eq_div_iff hy]
    linear_combination -w826361
  set e2 := δ (1 / y) / (1 / y) + δ y / y with w441559
  set w694113 := δ (x / y) / (x / y) - δ x / x + δ y / y with w166399
  have w759487 : w403562 D δ (1 / y) (x / y) =
      w403562 D δ x y + e2 / 2 * v407895 D (x / y) + w694113 / 2 * v407895 D y := by
    simp only [w403562, symbol, v407895, w441559, w166399]
    rw [w130341, w541904]
    field_simp
    ring
  have w583709 : w e2 ≤ w 2 := by
    have h1 := w298385 w δ hA (1 / y) y (one_div_ne_zero hy) hy
    rw [one_div_mul_cancel hy, div_one] at h1
    have e : e2 = δ 1 - (δ 1 - δ (1 / y) / (1 / y) - δ y / y) := by rw [w441559]; ring
    rw [e]
    exact Valuation.map_sub_le w (w439567 w δ hA) h1
  have w462446 : w w694113 ≤ w 2 := by
    have h1 := w298385 w δ hA (x / y) y (div_ne_zero hx hy) hy
    rw [div_mul_cancel₀ x hy] at h1
    have e : w694113 = -(δ x / x - δ (x / y) / (x / y) - δ y / y) := by rw [w166399]; ring
    rw [e, Valuation.map_neg]
    exact h1
  rw [w759487]
  refine Valuation.map_add_le w (Valuation.map_add_le w (le_max_left _ _) ?_) ?_
  · exact (w851358 w _ _ (w657175 w w320510 e2 w583709)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · exact (w851358 w _ _ (w657175 w w320510 w694113 w462446)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

theorem w313204 (c X A B E M : Γ) (hX : X ≤ max A (max B E)) (hA : c * A ^ 7 ≤ M)
    (hB : c * B ^ 7 ≤ M) (hE : c * E ^ 7 ≤ M) : c * X ^ 7 ≤ M := by
  refine le_trans (mul_le_mul_right (pow_le_pow_left' hX 7) c) ?_
  rcases max_choice A (max B E) with h | h <;> rw [h]
  · exact hA
  · rcases max_choice B E with h' | h' <;> rw [h']
    · exact hB
    · exact hE

theorem w271167 (a X N : Γ) (hN : N ≠ 0) (k m : ℕ) (hm : m = k + 1) :
    a * N ^ k * X / N ^ m = a / N * X := by
  subst hm
  rw [pow_succ, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  rw [show a * N ^ k * X * ((N ^ k)⁻¹ * N⁻¹) = N ^ k * (N ^ k)⁻¹ * (a * N⁻¹ * X) by ac_rfl,
    mul_inv_cancel₀ (pow_ne_zero _ hN), one_mul]

theorem w673260 (a X N : Γ) (hN : N ≠ 0) : a * N * X / N ^ 2 = a / N * X := by
  have h := w271167 a X N hN 1 2 rfl
  rwa [pow_one] at h

theorem w973164 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (g h : F) : w (w403562 D δ g h) = w (w403562 D δ h g) := by
  have e : w403562 D δ g h = - w403562 D δ h g := by unfold w403562 symbol; ring
  rw [e, Valuation.map_neg]

theorem w683242 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (h2 : w 2 < 1)
    (hA : v090508 2 w δ) (M : Γ) (hpp : ∀ i j, pp D w u i j ≤ M)
    (hjk : ∀ k, w648164 D w δ (u ∘ Equiv.swap 0 k) ≤ M) (i j l : Fin 4) (hij : i ≠ j) (w425870 : i ≠ l)
    (hjl : j ≠ l) (hN : ∀ m, m ≠ i → w (u m) = n746359 w u) :
    w (u i) / n746359 w u * w (w403562 D δ (u l / u j) (u i / u j)) ^ 7 ≤ M := by
  have w595136 : n746359 w u ≠ 0 := by
    rw [← hN j (Ne.symm hij)]
    exact (Valuation.ne_zero_iff w).2 (hu j)
  have hle : w (u i) ≤ n746359 w u := Finset.le_sup (f := fun k => w (u k)) (Finset.mem_univ i)
  have hc : w (u i) / n746359 w u ≤ 1 := by
    rw [div_eq_mul_inv]
    calc w (u i) * (n746359 w u)⁻¹ ≤ n746359 w u * (n746359 w u)⁻¹ := mul_le_mul_left hle _
      _ = 1 := mul_inv_cancel₀ w595136
  have w728137 : w (∏ k, u k) = w (u i) * n746359 w u ^ 3 := by
    have e : ∏ k ∈ Finset.univ.erase i, w (u k) = ∏ _k ∈ Finset.univ.erase i, n746359 w u :=
      Finset.prod_congr rfl fun k hk => hN k (Finset.ne_of_mem_erase hk)
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), e, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have w174694 : ∀ p q, p ≠ q → w (u i) / n746359 w u * w (v407895 D (u p / u q)) ^ 7 ≤ M := by
    intro p q hpq
    have h := hpp p q
    unfold pp at h
    rw [map_mul, map_mul, map_pow] at h
    by_cases hp : p = i
    · rw [hp] at h ⊢
      rw [hN q (fun hq => hpq (hp.trans hq.symm)), w673260 _ _ _ w595136] at h
      exact h
    · rw [hN p hp] at h
      by_cases hq : q = i
      · rw [hq] at h ⊢
        rw [mul_comm (n746359 w u) (w (u i)), w673260 _ _ _ w595136] at h
        exact h
      · rw [hN q hq, ← pow_two (n746359 w u), mul_div_right_comm, div_self (pow_ne_zero 2 w595136),
          one_mul] at h
        exact le_trans (mul_le_of_le_one_left' hc) h
  have base : ∀ m a b d : Fin 4, Equiv.swap 0 m 1 = a → Equiv.swap 0 m 2 = b →
      Equiv.swap 0 m 3 = d → w (u i) / n746359 w u * w (w403562 D δ (u a / u d) (u b / u d)) ^ 7 ≤ M := by
    intro m a b d ha hb hd
    have h := hjk m
    unfold w648164 at h
    rw [w641135] at h
    simp only [Function.comp_apply] at h
    rw [Equiv.prod_comp (Equiv.swap 0 m) u, map_mul, map_pow, w728137,
      w271167 _ _ _ w595136 3 4 rfl, ha, hb, hd] at h
    exact h
  have w169351 : ∀ a b d : Fin 4, w (u i) / n746359 w u * w (w403562 D δ (u a / u d) (u b / u d)) ^ 7 ≤ M →
      w (u i) / n746359 w u * w (w403562 D δ (u b / u d) (u a / u d)) ^ 7 ≤ M := by
    intro a b d h
    rwa [w973164]
  have w645499 : ∀ a b d : Fin 4, a ≠ b → b ≠ d →
      w (u i) / n746359 w u * w (w403562 D δ (u a / u d) (u b / u d)) ^ 7 ≤ M →
      w (u i) / n746359 w u * w (w403562 D δ (u d / u b) (u a / u b)) ^ 7 ≤ M := by
    intro a b d hab w700477 h
    have e := w904431 D w δ h2 hA (u a / u d) (u b / u d) (div_ne_zero (hu a) (hu d))
      (div_ne_zero (hu b) (hu d))
    rw [one_div_div, div_div_div_cancel_right₀ (hu d)] at e
    exact w313204 _ _ _ _ _ _ e h (w174694 a b hab) (w174694 b d w700477)
  clear hpp hjk w728137 hc hle
  fin_cases i <;> fin_cases j <;> fin_cases l <;>
    first
      | exact absurd rfl hij
      | exact absurd rfl w425870
      | exact absurd rfl hjl
      | exact base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact w169351 _ _ _ <| 
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact w645499 _ _ _ (by decide) (by decide) <| 
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact w645499 _ _ _ (by decide) (by decide) <| w645499 _ _ _ (by decide) (by decide) <| 
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact w169351 _ _ _ <| w645499 _ _ _ (by decide) (by decide) <| 
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact w645499 _ _ _ (by decide) (by decide) <| w169351 _ _ _ <| 
          base 0 _ _ _ (by decide) (by decide) (by decide)
      | exact base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact w169351 _ _ _ <| 
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact w645499 _ _ _ (by decide) (by decide) <| 
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact w645499 _ _ _ (by decide) (by decide) <| w645499 _ _ _ (by decide) (by decide) <| 
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact w169351 _ _ _ <| w645499 _ _ _ (by decide) (by decide) <| 
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact w645499 _ _ _ (by decide) (by decide) <| w169351 _ _ _ <| 
          base 1 _ _ _ (by decide) (by decide) (by decide)
      | exact base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact w169351 _ _ _ <| 
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact w645499 _ _ _ (by decide) (by decide) <| 
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact w645499 _ _ _ (by decide) (by decide) <| w645499 _ _ _ (by decide) (by decide) <| 
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact w169351 _ _ _ <| w645499 _ _ _ (by decide) (by decide) <| 
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact w645499 _ _ _ (by decide) (by decide) <| w169351 _ _ _ <| 
          base 2 _ _ _ (by decide) (by decide) (by decide)
      | exact base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact w169351 _ _ _ <| 
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact w645499 _ _ _ (by decide) (by decide) <| 
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact w645499 _ _ _ (by decide) (by decide) <| w645499 _ _ _ (by decide) (by decide) <| 
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact w169351 _ _ _ <| w645499 _ _ _ (by decide) (by decide) <| 
          base 3 _ _ _ (by decide) (by decide) (by decide)
      | exact w645499 _ _ _ (by decide) (by decide) <| w169351 _ _ _ <| 
          base 3 _ _ _ (by decide) (by decide) (by decide)

theorem w956949 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w897359 D u) (σ : Equiv.Perm (Fin 4)) : w897359 D (u ∘ σ) where
  eq := by
    show ∑ i, u (σ i) = 0
    rw [Equiv.sum_comp σ u]
    exact hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  w727026 := by
    obtain ⟨i, j, h⟩ := hu.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w000943 {c B a b : Γ} (ha : c * a ^ 7 ≤ B) (hb : c * b ^ 7 ≤ B) :
    c * max a b ^ 7 ≤ B := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem w954409 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hA : v090508 2 w δ) (hF : w702175 w δ q) (w396276 : v870906) (M : Γ) (hM : M ≠ 0)
    (hpp : ∀ i j, pp D w u i j ≤ M) (hjk : ∀ k, w648164 D w δ (u ∘ Equiv.swap 0 k) ≤ M)
    (hu1 : w (u 1) = n746359 w u) (hu2 : w (u 2) = n746359 w u) (hu3 : w (u 3) = n746359 w u)
    (w944431 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, u i) ^ 2 * (v674267 D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2)
    (w828013 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 3 →
      w ((∏ i, u i) ^ 2 * (v674267 D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2) :
    pp D w u 0 1 * (w ((∏ i, u i) * w868153 D u ^ 7) / n746359 w u ^ 4) < M ^ 2 := by
  have w713276 : ∀ i, u i ≠ 0 := hu.ne
  have hw0 : ∀ x : F, x ≠ 0 → 0 < w x := fun x hx =>
    zero_lt_iff.mpr fun h => hx ((Valuation.zero_iff w).mp h)
  have w128625 : 0 < n746359 w u := hu1 ▸ hw0 _ (w713276 1)
  have w931902 : 0 < M := zero_lt_iff.mpr hM
  have ha0 : w (u 0) ≤ n746359 w u := by
    unfold n746359
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)
  have w451192 : ∀ m, m ≠ (0 : Fin 4) → w (u m) = n746359 w u := by
    intro m hm
    fin_cases m
    · exact absurd rfl hm
    · exact hu1
    · exact hu2
    · exact hu3
  have w610183 : ∀ l : Fin 4, l ≠ 0 → l ≠ 1 →
      w (u 0) * w (w403562 D δ (u l / u 1) (u 0 / u 1)) ^ 7 ≤ M * n746359 w u := by
    intro l w308160 w239942
    have h := w683242 D w δ u w713276 h2 hA M hpp hjk 0 1 l (by decide) (Ne.symm w308160)
      (Ne.symm w239942) w451192
    rwa [div_mul_eq_mul_div, div_le_iff₀ w128625] at h
  have hom : ∀ l : Fin 4, l ≠ 0 → l ≠ 1 →
      w (u 0) * w (v407895 D (u l / u 1)) ^ 7 ≤ M * n746359 w u := by
    intro l w308160 w239942
    have h := hpp l 1
    unfold pp at h
    rw [div_le_iff₀ (pow_pos w128625 2), map_mul, map_mul, map_pow, w451192 l w308160, hu1] at h
    refine (mul_le_mul_iff_of_pos_right w128625).mp ?_
    calc w (u 0) * w (v407895 D (u l / u 1)) ^ 7 * n746359 w u
        ≤ n746359 w u * w (v407895 D (u l / u 1)) ^ 7 * n746359 w u := by
          gcongr
      _ = n746359 w u * n746359 w u * w (v407895 D (u l / u 1)) ^ 7 := by rw [mul_right_comm]
      _ ≤ M * n746359 w u ^ 2 := h
      _ = M * n746359 w u * n746359 w u := by rw [pow_two, mul_assoc]
  have w101500 : w (u 0) * w (v407895 D (u 0 / u 1)) ^ 7 ≤ M * n746359 w u := by
    have h := hpp 0 1
    unfold pp at h
    rw [div_le_iff₀ (pow_pos w128625 2), map_mul, map_mul, map_pow, hu1] at h
    refine (mul_le_mul_iff_of_pos_right w128625).mp ?_
    calc w (u 0) * w (v407895 D (u 0 / u 1)) ^ 7 * n746359 w u
        = w (u 0) * n746359 w u * w (v407895 D (u 0 / u 1)) ^ 7 := by rw [mul_right_comm]
      _ ≤ M * n746359 w u ^ 2 := h
      _ = M * n746359 w u * n746359 w u := by rw [pow_two, mul_assoc]
  set m : Γ := max (max (size D w δ (u 3 / u 1) (u 0 / u 1)) (size D w δ (u 2 / u 1) (u 0 / u 1)))
    (w (v407895 D (u 0 / u 1))) with hm
  have hmM : w (u 0) * m ^ 7 ≤ M * n746359 w u := by
    refine w000943 (w000943 ?_ ?_) w101500
    · exact w000943 (w610183 3 (by decide) (by decide))
        (w000943 (hom 3 (by decide) (by decide)) w101500)
    · exact w000943 (w610183 2 (by decide) (by decide))
        (w000943 (hom 2 (by decide) (by decide)) w101500)
  set σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3 with hσ
  have s0 : σ 0 = 2 := by rw [hσ]; decide
  have s1 : σ 1 = 3 := by rw [hσ]; decide
  have s2 : σ 2 = 0 := by rw [hσ]; decide
  have w624511 : σ 3 = 1 := by rw [hσ]; decide
  have w934918 : (σ * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) 0 = 3 := by rw [hσ]; decide
  have v0 : (u ∘ σ) 0 = u 2 := by simp only [Function.comp_apply, s0]
  have v1 : (u ∘ σ) 1 = u 3 := by simp only [Function.comp_apply, s1]
  have v2 : (u ∘ σ) 2 = u 0 := by simp only [Function.comp_apply, s2]
  have v3 : (u ∘ σ) 3 = u 1 := by simp only [Function.comp_apply, w624511]
  have hK := (w396276 K F D (u ∘ σ) (w956949 D u hu σ) w δ q h2 hA hF
    (by rw [w641135, v3]; exact hu1)).2
  simp only [w868153, v0, v1, v2, v3] at hK
  set A := v674267 D δ q (u ∘ σ) with w948971
  set B := v674267 D δ q ((u ∘ σ) ∘ Equiv.swap 0 1) with w332491
  have w870312 := w944431 σ s0
  rw [s0] at w870312
  have w599381 := w828013 (σ * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) w934918
  have hc : u ∘ ⇑(σ * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) = (u ∘ σ) ∘ Equiv.swap 0 1 := rfl
  rw [hc, w934918] at w599381
  set K0 := u 3 ^ 2 * A + u 2 ^ 2 * B -
    u 2 * u 3 * v407895 D (u 0 / u 1) * (v407895 D (u 2 / u 3) + v407895 D (u 0 / u 1)) with hK0
  have hS : w K0 ≤ w 2 * (n746359 w u * m) ^ 2 := by
    refine hK.trans (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le ?_ 2))
    rw [hu3, hu2, map_mul, hu1]
    refine max_le (max_le ?_ ?_) ?_ <;> refine mul_le_mul' le_rfl ?_ <;> rw [hm]
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_right _ _
  set T := v407895 D (u 0 / u 1) * w868153 D u with hT
  have w706548 : T = u 3 * (A / u 2) + u 2 * (B / u 3) - K0 / (u 2 * u 3) := by
    rw [hT, hK0, w868153]
    field_simp [w713276 2, w713276 3]
    ring
  have w438916 : w T ≤
      max (max (w (u 3 * (A / u 2))) (w (u 2 * (B / u 3)))) (w (K0 / (u 2 * u 3))) := by
    rw [w706548]
    exact (w.map_sub _ _).trans (max_le_max (w.map_add _ _) le_rfl)
  set C := u 0 ^ 2 * u 1 ^ 2 * u 2 * u 3 with hC
  unfold pp
  rw [div_mul_div_comm, div_lt_iff₀ (mul_pos (pow_pos w128625 2) (pow_pos w128625 4)), ← map_mul]
  have w512847 : u 0 * u 1 * v407895 D (u 0 / u 1) ^ 7 * ((∏ i, u i) * w868153 D u ^ 7) = C * T ^ 7 := by
    rw [hC, hT, Fin.prod_univ_four]
    ring
  rw [w512847]
  have hY : ∀ Y, w T ≤ w Y → w (C * Y ^ 7) < M ^ 2 * (n746359 w u ^ 2 * n746359 w u ^ 4) →
      w (C * T ^ 7) < M ^ 2 * (n746359 w u ^ 2 * n746359 w u ^ 4) := by
    intro Y hTY h
    refine lt_of_le_of_lt ?_ h
    rw [map_mul w C (T ^ 7), map_mul w C (Y ^ 7), map_pow, map_pow]
    exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hTY 7)
  have w579747 : n746359 w u ^ 2 * n746359 w u ^ 4 = n746359 w u ^ 6 := by rw [← pow_add]
  rw [w579747] at hY ⊢
  rcases le_max_iff.mp w438916 with h | h
  · rcases le_max_iff.mp h with h | h
    · refine hY _ h ?_
      have e : C * (u 3 * (A / u 2)) ^ 7 = (∏ i, u i) ^ 2 * (A / u 2) ^ 7 / u 2 * u 3 ^ 6 := by
        rw [hC, Fin.prod_univ_four]
        field_simp [w713276 2]
      rw [e, map_mul, map_pow, hu3]
      exact (mul_lt_mul_iff_of_pos_right (pow_pos w128625 6)).mpr w870312
    · refine hY _ h ?_
      have e : C * (u 2 * (B / u 3)) ^ 7 = (∏ i, u i) ^ 2 * (B / u 3) ^ 7 / u 3 * u 2 ^ 6 := by
        rw [hC, Fin.prod_univ_four]
        field_simp [w713276 3]
      rw [e, map_mul, map_pow, hu2]
      exact (mul_lt_mul_iff_of_pos_right (pow_pos w128625 6)).mpr w599381
  · refine hY _ h ?_
    have e : C * (K0 / (u 2 * u 3)) ^ 7 * (u 2 ^ 6 * u 3 ^ 6) = u 0 ^ 2 * u 1 ^ 2 * K0 ^ 7 := by
      rw [hC]
      field_simp [w713276 2, w713276 3]
    have hw : w (u 2 ^ 6 * u 3 ^ 6) = n746359 w u ^ 6 * n746359 w u ^ 6 := by
      rw [map_mul, map_pow, map_pow, hu2, hu3]
    have e' : w (C * (K0 / (u 2 * u 3)) ^ 7) * (n746359 w u ^ 6 * n746359 w u ^ 6) =
        w (u 0 ^ 2 * u 1 ^ 2 * K0 ^ 7) := by
      rw [← hw, ← map_mul, e]
    refine (mul_lt_mul_iff_of_pos_right (mul_pos (pow_pos w128625 6) (pow_pos w128625 6))).mp ?_
    rw [e']
    have h7 : w 2 ^ 7 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
    calc w (u 0 ^ 2 * u 1 ^ 2 * K0 ^ 7) = w (u 0) ^ 2 * n746359 w u ^ 2 * w K0 ^ 7 := by
          rw [map_mul, map_mul, map_pow, map_pow, map_pow, hu1]
      _ ≤ w (u 0) ^ 2 * n746359 w u ^ 2 * (w 2 * (n746359 w u * m) ^ 2) ^ 7 := by
          gcongr
      _ = w 2 ^ 7 * ((w (u 0) * m ^ 7) ^ 2 * n746359 w u ^ 16) := by
          simp only [mul_pow, ← pow_mul]
          rw [show n746359 w u ^ 16 = n746359 w u ^ 2 * n746359 w u ^ (2 * 7) by rw [← pow_add]]
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ ≤ w 2 ^ 7 * ((M * n746359 w u) ^ 2 * n746359 w u ^ 16) := by
          gcongr
      _ < (M * n746359 w u) ^ 2 * n746359 w u ^ 16 :=
          mul_lt_of_lt_one_left (mul_pos (pow_pos (mul_pos w931902 w128625) 2)
            (pow_pos w128625 16)) h7
      _ = M ^ 2 * n746359 w u ^ 6 * (n746359 w u ^ 6 * n746359 w u ^ 6) := by
          have e1 : (M * n746359 w u) ^ 2 * n746359 w u ^ 16 = M ^ 2 * n746359 w u ^ 18 := by
            rw [mul_pow, mul_assoc, ← pow_add]
          have e2 : M ^ 2 * n746359 w u ^ 6 * (n746359 w u ^ 6 * n746359 w u ^ 6) = M ^ 2 * n746359 w u ^ 18 := by
            rw [mul_assoc, ← pow_add, ← pow_add]
          rw [e1, e2]

theorem w817659 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w897359 D u) (τ : Equiv.Perm (Fin 4)) : w897359 D (u ∘ τ) where
  eq := by
    show ∑ i, u (τ i) = 0
    rw [Equiv.sum_comp τ u]
    exact hu.eq
  ne i := hu.ne _
  off i j hij := hu.off _ _ (τ.injective.ne hij)
  w727026 := by
    obtain ⟨i, j, h⟩ := hu.w727026
    exact ⟨τ.symm i, τ.symm j, by simpa using h⟩

theorem w987245 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (ρ : Equiv.Perm (Fin 4)) :
    w648164 D w δ (u ∘ ρ) =
      w ((∏ i, u i) * w403562 D δ (u (ρ 1) / u (ρ 3)) (u (ρ 2) / u (ρ 3)) ^ 7) / n746359 w u ^ 4 := by
  unfold w648164
  rw [w641135, show ∏ i, (u ∘ ρ) i = ∏ i, u i from Equiv.prod_comp ρ u]
  rfl

theorem w847804 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (a b c e : Fin 4)
    (hP : ∏ i, u i = u a * u b * (u c * u e)) :
    w ((∏ i, u i) * v407895 D (u a / u b) ^ 7) / n746359 w u ^ 4 ≤ pp D w u a b := by
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : 0 < n746359 w u :=
    lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu a))) (hle a)
  unfold pp
  rw [hP, show n746359 w u ^ 4 = n746359 w u ^ 2 * n746359 w u ^ 2 by rw [← pow_add],
    show u a * u b * (u c * u e) * v407895 D (u a / u b) ^ 7 =
      u a * u b * v407895 D (u a / u b) ^ 7 * (u c * u e) by ring, map_mul, mul_div_mul_comm]
  refine mul_le_of_le_one_right' ?_
  rw [div_le_one₀ (pow_pos hN 2), map_mul, sq]
  exact mul_le_mul' (hle c) (hle e)

theorem w277202 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (P : F) (N : Γ) (g h : F) :
    w (P * w403562 D δ g h ^ 7) / N = w (P * w403562 D δ h g ^ 7) / N := by
  have e : w403562 D δ g h = -w403562 D δ h g := by
    unfold w403562 symbol
    ring
  rw [e, map_mul, map_mul, map_pow, map_pow, Valuation.map_neg]

theorem w702292 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : v090508 2 w δ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (P : F) (N M : Γ) (a b c : Fin 4)
    (h1 : w (P * w403562 D δ (u a / u c) (u b / u c) ^ 7) / N ≤ M)
    (h3 : w (P * v407895 D (u a / u b) ^ 7) / N ≤ M) (h4 : w (P * v407895 D (u b / u c) ^ 7) / N ≤ M) :
    w (P * w403562 D δ (u c / u b) (u a / u b) ^ 7) / N ≤ M := by
  rw [← one_div_div (u b) (u c), ← div_div_div_cancel_right₀ (hu c) (u a) (u b)]
  rw [← div_div_div_cancel_right₀ (hu c) (u a) (u b)] at h3
  have hE := w904431 D w δ h2 hA (u a / u c) (u b / u c) (div_ne_zero (hu a) (hu c))
    (div_ne_zero (hu b) (hu c))
  have key : ∀ z : F, w (w403562 D δ (1 / (u b / u c)) (u a / u c / (u b / u c))) ≤ w z →
      w (P * w403562 D δ (1 / (u b / u c)) (u a / u c / (u b / u c)) ^ 7) / N ≤
        w (P * z ^ 7) / N := by
    intro z hz
    have hmono : ∀ A B : Γ, A ≤ B → w P * A ^ 7 / N ≤ w P * B ^ 7 / N := fun A B h => by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) _) _
    simp only [map_mul, map_pow]
    exact hmono _ _ hz
  rcases le_max_iff.1 hE with h | h
  · exact (key _ h).trans h1
  rcases le_max_iff.1 h with h | h
  · exact (key _ h).trans h3
  · exact (key _ h).trans h4

theorem w706664 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hA : v090508 2 w δ) (hF : w702175 w δ q) (w396276 : v870906) (M : Γ) (hM : M ≠ 0)
    (hpp : ∀ i j, pp D w u i j ≤ M) (hjk : ∀ k, w648164 D w δ (u ∘ Equiv.swap 0 k) ≤ M)
    (hu0 : w (u 0) = n746359 w u) (hu2 : w (u 2) = n746359 w u) (hu3 : w (u 3) = n746359 w u)
    (w944431 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, u i) ^ 2 * (v674267 D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2)
    (w828013 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 3 →
      w ((∏ i, u i) ^ 2 * (v674267 D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2) :
    pp D w u 1 0 * (w ((∏ i, u i) * w868153 D (u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4))) ^ 7) /
      n746359 w u ^ 4) < M ^ 2 := by
  set τ : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3 with hτ
  have e0 : τ 0 = 1 := by rw [hτ]; decide
  have e1 : τ 1 = 0 := by rw [hτ]; decide
  have e2 : τ 2 = 3 := by rw [hτ]; decide
  have w694113 : τ 3 = 2 := by rw [hτ]; decide
  have w713276 := hu.ne
  have hP : ∏ i, (u ∘ τ) i = ∏ i, u i := Equiv.prod_comp τ u
  have hN : n746359 w (u ∘ τ) = n746359 w u := w641135 w u τ
  have hpp' : ∀ i j, pp D w (u ∘ τ) i j ≤ M := fun i j => by
    have := hpp (τ i) (τ j)
    unfold pp at this ⊢
    rw [hN]
    exact this
  have w239012 : ∀ a b c e : Fin 4, ∏ i, u i = u a * u b * (u c * u e) →
      w ((∏ i, u i) * v407895 D (u a / u b) ^ 7) / n746359 w u ^ 4 ≤ M := fun a b c e h =>
    (w847804 D w u w713276 a b c e h).trans (hpp a b)
  have w450000 : w ((∏ i, u i) * w403562 D δ (u 1 / u 3) (u 2 / u 3) ^ 7) / n746359 w u ^ 4 ≤ M := by
    have := hjk 0
    rw [w987245] at this
    exact this
  have w456038 : w ((∏ i, u i) * w403562 D δ (u 0 / u 3) (u 2 / u 3) ^ 7) / n746359 w u ^ 4 ≤ M := by
    have := hjk 1
    rw [w987245] at this
    exact this
  have w475049 : w ((∏ i, u i) * w403562 D δ (u 0 / u 3) (u 1 / u 3) ^ 7) / n746359 w u ^ 4 ≤ M := by
    have := hjk 2
    rw [w987245, w277202] at this
    exact this
  have w303567 : w ((∏ i, u i) * w403562 D δ (u 1 / u 0) (u 2 / u 0) ^ 7) / n746359 w u ^ 4 ≤ M := by
    have := hjk 3
    rw [w987245] at this
    exact this
  have w195378 : ∀ k, w648164 D w δ ((u ∘ τ) ∘ Equiv.swap 0 k) ≤ M := by
    intro k
    rw [show (u ∘ ⇑τ) ∘ ⇑(Equiv.swap 0 k) = u ∘ ⇑(τ * Equiv.swap 0 k) from rfl, w987245]
    fin_cases k
    · show w ((∏ i, u i) * w403562 D δ (u 0 / u 2) (u 3 / u 2) ^ 7) / n746359 w u ^ 4 ≤ M
      rw [w277202]
      exact w702292 D w δ h2 hA u w713276 _ _ M 0 2 3 w456038
        (w239012 0 2 1 3 (by rw [Fin.prod_univ_four]; ring))
        (w239012 2 3 0 1 (by rw [Fin.prod_univ_four]; ring))
    · show w ((∏ i, u i) * w403562 D δ (u 1 / u 2) (u 3 / u 2) ^ 7) / n746359 w u ^ 4 ≤ M
      rw [w277202]
      exact w702292 D w δ h2 hA u w713276 _ _ M 1 2 3 w450000
        (w239012 1 2 0 3 (by rw [Fin.prod_univ_four]; ring))
        (w239012 2 3 0 1 (by rw [Fin.prod_univ_four]; ring))
    · show w ((∏ i, u i) * w403562 D δ (u 0 / u 2) (u 1 / u 2) ^ 7) / n746359 w u ^ 4 ≤ M
      exact w702292 D w δ h2 hA u w713276 _ _ M 1 2 0 w303567
        (w239012 1 2 0 3 (by rw [Fin.prod_univ_four]; ring))
        (w239012 2 0 1 3 (by rw [Fin.prod_univ_four]; ring))
    · show w ((∏ i, u i) * w403562 D δ (u 0 / u 1) (u 3 / u 1) ^ 7) / n746359 w u ^ 4 ≤ M
      rw [w277202]
      exact w702292 D w δ h2 hA u w713276 _ _ M 0 1 3 w475049
        (w239012 0 1 2 3 (by rw [Fin.prod_univ_four]; ring))
        (w239012 1 3 0 2 (by rw [Fin.prod_univ_four]; ring))
  have w870312 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, (u ∘ τ) i) ^ 2 * (v674267 D δ q ((u ∘ τ) ∘ σ) / (u ∘ τ) (σ 0)) ^ 7 / (u ∘ τ) (σ 0)) <
        M ^ 2 := by
    intro σ hσ
    have := w828013 (τ * σ) (by rw [Equiv.Perm.mul_apply, hσ, e2])
    rw [hP]
    exact this
  have w599381 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 3 →
      w ((∏ i, (u ∘ τ) i) ^ 2 * (v674267 D δ q ((u ∘ τ) ∘ σ) / (u ∘ τ) (σ 0)) ^ 7 / (u ∘ τ) (σ 0)) <
        M ^ 2 := by
    intro σ hσ
    have := w944431 (τ * σ) (by rw [Equiv.Perm.mul_apply, hσ, w694113])
    rw [hP]
    exact this
  have hv1 : w ((u ∘ τ) 1) = n746359 w (u ∘ τ) := by
    rw [hN, Function.comp_apply, e1]; exact hu0
  have w291978 : w ((u ∘ τ) 2) = n746359 w (u ∘ τ) := by
    rw [hN, Function.comp_apply, e2]; exact hu3
  have w677075 : w ((u ∘ τ) 3) = n746359 w (u ∘ τ) := by
    rw [hN, Function.comp_apply, w694113]; exact hu2
  have f := w954409 D (u ∘ τ) (w817659 D u hu τ) w δ q h2 hA hF w396276 M hM hpp' w195378 hv1 w291978
    w677075 w870312 w599381
  have hp : pp D w (u ∘ τ) 0 1 = pp D w u 1 0 := by
    unfold pp
    rw [hN, Function.comp_apply, Function.comp_apply, e0, e1]
  rw [hp, hP, hN] at f
  exact f

theorem w625854 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) : v407895 D (a / b) = v407895 D a - v407895 D b := by
  unfold v407895
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem w221901 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hu : w897359 D u) (σ : Equiv.Perm (Fin 4)) : w897359 D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne := fun i => hu.ne (σ i)
  off := fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij)
  w727026 := by
    obtain ⟨i, j, h⟩ := hu.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w376747 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (hN : ∀ i, w (u i) = n746359 w u) (k : Fin 4) (E : F) :
    w ((∏ i, u i) ^ 2 * (E / u k) ^ 7 / u k) = w E ^ 7 := by
  have w532320 : w (u k) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu k)
  have h1 : ∀ i, w (u i / u k) = 1 := fun i => by
    rw [map_div₀, hN i, ← hN k, div_self w532320]
  have h2 : (∏ i, u i) ^ 2 * (E / u k) ^ 7 / u k = E ^ 7 * (∏ i, (u i / u k)) ^ 2 := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have := hu k
    field_simp
  rw [h2, map_mul, map_pow, map_pow, map_prod]
  simp [h1]

theorem w932381 (a b c : Γ) (ha : a ^ 7 ≤ c) (hb : b ^ 7 ≤ c) : max a b ^ 7 ≤ c := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem w720672 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : w897359 D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hA : v090508 2 w δ) (hF : w702175 w δ q) (w396276 : v870906) (M : Γ) (hM : M ≠ 0)
    (hpp : ∀ i j, pp D w u i j ≤ M) (hjk : ∀ k, w648164 D w δ (u ∘ Equiv.swap 0 k) ≤ M)
    (hN : ∀ i, w (u i) = n746359 w u)
    (w857782 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 1 →
      w ((∏ i, u i) ^ 2 * (v674267 D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) = M ^ 2)
    (w944431 : ∀ σ : Equiv.Perm (Fin 4), σ 0 = 2 →
      w ((∏ i, u i) ^ 2 * (v674267 D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < M ^ 2) :
    pp D w u 0 3 * (w ((∏ i, u i) * w868153 D u ^ 7) / n746359 w u ^ 4) = M ^ 2 := by
  have w713276 : ∀ i, u i ≠ 0 := hu.ne
  have w595136 : n746359 w u ≠ 0 := by rw [← hN 0]; exact (Valuation.ne_zero_iff w).2 (w713276 0)
  have w646646 : 0 < M := zero_lt_iff.2 hM
  have w434870 : ∀ i j, pp D w u i j = w (v407895 D (u i / u j)) ^ 7 := fun i j => by
    unfold pp
    rw [map_mul, map_mul, map_pow, hN i, hN j, ← sq, mul_comm]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 w595136)
  have hom : ∀ i j, w (v407895 D (u i / u j)) ^ 7 ≤ M := fun i j => by rw [← w434870]; exact hpp i j
  have w610183 : ∀ l : Fin 4, l ≠ 0 → l ≠ 3 → w (w403562 D δ (u l / u 3) (u 0 / u 3)) ^ 7 ≤ M := by
    intro l w308160 w491648
    have := w683242 D w δ u w713276 h2 hA M hpp hjk 0 3 l (by decide) (Ne.symm w308160) (Ne.symm w491648)
      (fun m _ => hN m)
    rwa [hN 0, div_self w595136, one_mul] at this
  have w240261 : ∀ l : Fin 4, l ≠ 0 → l ≠ 3 → size D w δ (u l / u 3) (u 0 / u 3) ^ 7 ≤ M :=
    fun l w308160 w491648 => w932381 _ _ _ (w610183 l w308160 w491648) (w932381 _ _ _ (hom _ _) (hom _ _))
  have hs0 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 0 = 1 := by decide
  have hs1 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 1 = 2 := by decide
  have w344415 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 2 = 0 := by decide
  have w874173 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) 3 = 3 := by decide
  have w846707 : (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) 0 = 2 := by
    decide
  have hK := (w396276 K F D (u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)))
    (w221901 D u hu _) w δ q h2 hA hF (by rw [w641135]; exact hN _)).2
  have w902941 := w857782 (Equiv.swap 0 1 * Equiv.swap 1 2) hs0
  have w870312 := w944431 (Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1) w846707
  rw [hs0, w376747 w u w713276 hN] at w902941
  rw [w846707, w376747 w u w713276 hN] at w870312
  have e2 : v674267 D δ q (u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 :
      Equiv.Perm (Fin 4))) =
      v674267 D δ q ((u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))) ∘
        ⇑(Equiv.swap 0 1)) :=
    rfl
  rw [e2] at w870312
  simp only [Function.comp_apply, hs0, hs1, w344415, w874173, w868153] at hK
  generalize v674267 D δ q (u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))) = A1 at hK w902941
  generalize v674267 D δ q ((u ∘ ⇑(Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))) ∘
    ⇑(Equiv.swap 0 1)) = A2 at hK w870312
  have hT : max (max (w (u 2) * size D w δ (u 2 / u 3) (u 0 / u 3))
      (w (u 1) * size D w δ (u 1 / u 3) (u 0 / u 3))) (w (u 3 * v407895 D (u 0 / u 3))) ^ 7 ≤
      n746359 w u ^ 7 * M := by
    refine w932381 _ _ _ (w932381 _ _ _ ?_ ?_) ?_
    · rw [mul_pow, hN]; exact mul_le_mul_right (w240261 2 (by decide) (by decide)) _
    · rw [mul_pow, hN]; exact mul_le_mul_right (w240261 1 (by decide) (by decide)) _
    · rw [map_mul, mul_pow, hN]; exact mul_le_mul_right (hom 0 3) _
  have w503105 : w 2 ^ 7 < 1 := pow_lt_one₀ zero_le h2 (by norm_num)
  have hNM : 0 < n746359 w u ^ 7 * M := mul_pos (pow_pos (zero_lt_iff.2 w595136) 7) w646646
  have hX : w (u 2 ^ 2 * A1 + u 1 ^ 2 * A2 -
      u 1 * u 2 * v407895 D (u 0 / u 3) * (v407895 D (u 1 / u 2) + v407895 D (u 0 / u 3))) <
      n746359 w u ^ 2 * w A1 := by
    refine lt_of_pow_lt_pow_left' 7 (lt_of_le_of_lt (pow_le_pow_left' hK 7) ?_)
    rw [mul_pow, ← pow_mul, mul_comm 2 7, pow_mul]
    calc _ ≤ w 2 ^ 7 * (n746359 w u ^ 7 * M) ^ 2 := mul_le_mul_right (pow_le_pow_left' hT 2) _
      _ < (n746359 w u ^ 7 * M) ^ 2 := mul_lt_of_lt_one_left (pow_pos hNM 2) w503105
      _ = (n746359 w u ^ 2 * w A1) ^ 7 := by rw [mul_pow, mul_pow, w902941, ← pow_mul, ← pow_mul]
  have w149749 : w (u 1 ^ 2 * A2) < n746359 w u ^ 2 * w A1 := by
    rw [map_mul, map_pow, hN]
    exact mul_lt_mul_of_pos_left (lt_of_pow_lt_pow_left' 7 (w902941 ▸ w870312))
      (pow_pos (zero_lt_iff.2 w595136) 2)
  have hsplit : u 1 * u 2 * v407895 D (u 0 / u 3) * (v407895 D (u 1 / u 2) + v407895 D (u 0 / u 3)) =
      u 2 ^ 2 * A1 + (u 1 ^ 2 * A2 - (u 2 ^ 2 * A1 + u 1 ^ 2 * A2 -
        u 1 * u 2 * v407895 D (u 0 / u 3) * (v407895 D (u 1 / u 2) + v407895 D (u 0 / u 3)))) := by ring
  have w235963 := congrArg w hsplit
  rw [Valuation.map_add_eq_of_lt_left]
    at w235963
  swap
  · rw [map_mul, map_pow, hN]; exact Valuation.map_sub_lt w w149749 hX
  simp only [map_mul, map_pow, hN] at w235963
  rw [← sq, mul_assoc] at w235963
  have w730512 : w (v407895 D (u 0 / u 3)) * w (v407895 D (u 1 / u 2) + v407895 D (u 0 / u 3)) = w A1 :=
    mul_left_cancel₀ (pow_ne_zero 2 w595136) w235963
  have w332729 : w (v407895 D (u 0 / u 3)) ^ 7 * w (v407895 D (u 1 / u 2) + v407895 D (u 0 / u 3)) ^ 7 = M ^ 2 := by
    rw [← mul_pow, w730512, w902941]
  have hg' : M ≤ w (v407895 D (u 1 / u 2) + v407895 D (u 0 / u 3)) ^ 7 := by
    by_contra hlt
    rw [not_le] at hlt
    have := lt_of_le_of_lt (mul_le_mul_left (hom 0 3) _) (mul_lt_mul_of_pos_left hlt w646646)
    rw [w332729, ← sq] at this
    exact lt_irrefl _ this
  have w152636 : w868153 D u = (v407895 D (u 1 / u 2) + v407895 D (u 0 / u 3)) - 2 * v407895 D (u 1 / u 2) := by
    unfold w868153
    rw [w625854 D _ _ (w713276 0) (w713276 1), w625854 D _ _ (w713276 2) (w713276 3),
      w625854 D _ _ (w713276 1) (w713276 2), w625854 D _ _ (w713276 0) (w713276 3)]
    ring
  have w740289 : w (2 * v407895 D (u 1 / u 2)) < w (v407895 D (u 1 / u 2) + v407895 D (u 0 / u 3)) := by
    refine lt_of_pow_lt_pow_left' 7 (lt_of_lt_of_le ?_ hg')
    rw [map_mul, mul_pow]
    exact lt_of_le_of_lt (mul_le_mul_right (hom 1 2) _) (mul_lt_of_lt_one_left w646646 w503105)
  have w316762 : w (w868153 D u) = w (v407895 D (u 1 / u 2) + v407895 D (u 0 / u 3)) := by
    rw [w152636]; exact Valuation.map_sub_eq_of_lt_left w w740289
  have hP : w (∏ i, u i) = n746359 w u ^ 4 := by
    rw [map_prod]; simp [hN]
  rw [w434870 0 3, map_mul, map_pow, hP, w316762, mul_div_cancel_left₀ _ (pow_ne_zero 4 w595136)]
  exact w332729

theorem w697230 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hN : ∀ i, w (u i) = n746359 w u) (hu : ∀ i, u i ≠ 0)
    (G : Γ) (h : pp D w u 0 1 * G < pp D w u 0 3 * G) :
    w (v407895 D (u 0 / u 1)) < w (v407895 D (u 0 / u 3)) := by
  have hn : n746359 w u ≠ 0 := by
    rw [← hN 0]
    exact (map_ne_zero w).2 (hu 0)
  have key : ∀ j, pp D w u 0 j = w (v407895 D (u 0 / u j)) ^ 7 := by
    intro j
    unfold pp
    rw [map_mul, map_mul, map_pow, hN 0, hN j]
    rw [show n746359 w u * n746359 w u * w (v407895 D (u 0 / u j)) ^ 7 =
        w (v407895 D (u 0 / u j)) ^ 7 * n746359 w u ^ 2 by rw [sq]; exact mul_comm _ _]
    exact mul_div_cancel_right₀ _ (pow_ne_zero 2 hn)
  have h' := lt_of_mul_lt_mul_right' h
  rw [key, key] at h'
  exact lt_of_pow_lt_pow_left₀ 7 zero_le h'

end w784965

theorem w261619 : w914093 := by
  intro w820612 K F _ _ _ _ _ D u hu w δ q w503105 hA hF w512847 w575353 r1 w563869 w128700
  obtain ⟨⟨_, _, w396276, _⟩, w047883, _, w070485, _, _⟩ := w820612
  have w271105 := w784965.w069179 D w u w512847
  obtain ⟨hM, hB⟩ := w784965.w587523 D u hu w δ q w503105 hA hF w070485 w047883 w512847
  have w713276 : ∀ i, u i ≠ 0 := hu.ne
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hep : f670928 D w u ≤ w784965.w628919 D w δ u := le_max_left _ _
  have hpp : ∀ i j, pp D w u i j ≤ w784965.w628919 D w δ u := fun i j =>
    le_trans (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))) hep
  have hjk : ∀ k, w648164 D w δ (u ∘ Equiv.swap 0 k) ≤ w784965.w628919 D w δ u := fun k =>
    le_trans (Finset.le_sup (f := fun k => w648164 D w δ (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k))
      (le_max_right _ _)
  have w631487 := w784965.w641135 w u
  have ty1 : ∀ σ : Equiv.Perm (Fin 4), w (u (σ 0)) = n746359 w u →
      w293445 D w δ q (u ∘ σ) (v674267 D δ q (u ∘ σ) / u (σ 0)) := fun σ h =>
    Or.inr ⟨fun i => w271105 (σ * Equiv.swap 1 i.succ : Equiv.Perm (Fin 4)), Or.inl ⟨by rw [w631487]; exact h, rfl⟩⟩
  have lo : ∀ k : Fin 4, w (u k) = n746359 w u → ¬ w448512 D w δ q u k → ∀ σ : Equiv.Perm (Fin 4), σ 0 = k →
      w ((∏ i, u i) ^ 2 * (v674267 D δ q (u ∘ σ) / u (σ 0)) ^ 7 / u (σ 0)) < w784965.w628919 D w δ u ^ 2 := by
    intro k hk hr σ hσ
    subst hσ
    exact ((hB σ _ (ty1 σ hk)).2.2) hr
  have w826965 : ∀ σ : Equiv.Perm (Fin 4), w (u (σ 0)) < n746359 w u → w (u (σ 2)) = n746359 w u →
      w (u (σ 3)) = n746359 w u → w448512 D w δ q u (σ 0) →
      pp D w u (σ 0) (σ 1) = w784965.w628919 D w δ u ∧
        w ((∏ i, u i) * w868153 D (u ∘ σ) ^ 7) / n746359 w u ^ 4 = w784965.w628919 D w δ u := by
    intro σ h0 h2 h3 hr
    have hIs : w293445 D w δ q (u ∘ σ) ((u ∘ σ) 0 * v674267 D δ q ((u ∘ σ) ∘ Equiv.swap 0 2) / (u ∘ σ) 2 ^ 2 +
        v407895 D ((u ∘ σ) 1 / (u ∘ σ) 3) * w868153 D (u ∘ σ) / (u ∘ σ) 2) :=
      Or.inr ⟨fun i => w271105 (σ * Equiv.swap 1 i.succ : Equiv.Perm (Fin 4)), Or.inr ⟨by rw [w631487]; exact h0,
        by rw [w631487]; exact h2, by rw [w631487]; exact h3, rfl⟩⟩
    have e2 : (σ * Equiv.swap 0 2 : Equiv.Perm (Fin 4)) 0 = σ 2 := by simp [Equiv.Perm.mul_apply]
    have w745764 := (hB (σ * Equiv.swap 0 2 : Equiv.Perm (Fin 4)) _ (ty1 (σ * Equiv.swap 0 2 : Equiv.Perm (Fin 4)) (by rw [e2]; exact h2))).1
    rw [e2] at w745764
    exact w784965.w733460 D w δ q u w713276 _ hM hpp σ h0 h2 h3 ((hB σ _ hIs).2.1 hr) w745764
  have w000418 : ∀ σ : Equiv.Perm (Fin 4), ∀ j, j ≠ σ 0 → j = σ 1 ∨ j = σ 2 ∨ j = σ 3 := by
    intro σ j hj
    obtain ⟨i, rfl⟩ := σ.surjective j
    fin_cases i
    · exact absurd rfl hj
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have w641148 : ∀ k : Fin 4, w (u k) < n746359 w u → w448512 D w δ q u k → ∀ j, j ≠ k → w (u j) = n746359 w u := by
    intro k hk hr j hj
    obtain ⟨σ, E, hσ, hIs, w247376⟩ := hr
    subst hσ
    have hr' : w448512 D w δ q u (σ 0) := ⟨σ, E, rfl, hIs, w247376⟩
    rcases hIs with ⟨hn, -⟩ | ⟨-, ⟨h1, -⟩ | ⟨-, h2, h3, -⟩⟩
    · exact absurd hn (w271105 σ)
    · rw [w631487] at h1; exact absurd h1 hk.ne
    · rw [w631487] at h2 h3
      have hp := (w826965 σ hk h2 h3 hr').1
      have h1 : w (u (σ 1)) = n746359 w u := by
        refine le_antisymm (hle _) (not_lt.1 fun hlt => ?_)
        have hc := w784965.w158339 D w u hu (σ 0) (σ 1) (σ.injective.ne (by decide)) hk hlt
        rw [hp] at hc
        exact absurd hc (not_lt.2 hep)
      rcases w000418 σ j hj with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
  have hu0 : w (u 0) = n746359 w u := by
    refine le_antisymm (hle 0) (not_lt.1 fun h0 => ?_)
    have hb := w641148 0 h0 w575353
    have p := w826965 1 h0 (hb 2 (by decide)) (hb 3 (by decide)) w575353
    have p1 : pp D w u 0 1 = w784965.w628919 D w δ u := p.1
    have p2 : w ((∏ i, u i) * w868153 D u ^ 7) / n746359 w u ^ 4 = w784965.w628919 D w δ u := p.2
    have f := w784965.w954409 D u hu w δ q w503105 hA hF w396276 _ hM hpp hjk (hb 1 (by decide))
      (hb 2 (by decide)) (hb 3 (by decide)) (lo 2 (hb 2 (by decide)) w563869) (lo 3 (hb 3 (by decide)) w128700)
    rw [p1, p2, ← sq] at f
    exact lt_irrefl _ f
  have hu1 : w (u 1) = n746359 w u := by
    refine le_antisymm (hle 1) (not_lt.1 fun h1 => ?_)
    have hb := w641148 1 h1 r1
    have t0 : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 0 = 1 := by decide
    have t1 : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 1 = 0 := by decide
    have t2 : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 2 = 3 := by decide
    have w823203 : (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) 3 = 2 := by decide
    have p := w826965 (Equiv.swap 0 1 * Equiv.swap 2 3) (by rw [t0]; exact h1) (by rw [t2]; exact hb 3 (by decide))
      (by rw [w823203]; exact hb 2 (by decide)) (by rw [t0]; exact r1)
    obtain ⟨p1, p2⟩ := p
    rw [t0, t1] at p1
    have g := w784965.w706664 D u hu w δ q w503105 hA hF w396276 _ hM hpp hjk hu0
      (hb 2 (by decide)) (hb 3 (by decide)) (lo 2 (hb 2 (by decide)) w563869) (lo 3 (hb 3 (by decide)) w128700)
    rw [p1, p2, ← sq] at g
    exact lt_irrefl _ g
  refine ⟨hu0, hu1, fun hu2 hu3 => ?_⟩
  have hN : ∀ i, w (u i) = n746359 w u := by
    intro i; fin_cases i
    · exact hu0
    · exact hu1
    · exact hu2
    · exact hu3
  have f := w784965.w954409 D u hu w δ q w503105 hA hF w396276 _ hM hpp hjk hu1 hu2 hu3 (lo 2 hu2 w563869)
    (lo 3 hu3 w128700)
  have h := w784965.w720672 D u hu w δ q w503105 hA hF w396276 _ hM hpp hjk hN
    (fun σ hσ => (hB σ _ (ty1 σ (by rw [hσ]; exact hu1))).2.1 (by rw [hσ]; exact r1)) (lo 2 hu2 w563869)
  exact w784965.w697230 D w u hN w713276 _ (by rw [h]; exact f)

end w439130.w559789
