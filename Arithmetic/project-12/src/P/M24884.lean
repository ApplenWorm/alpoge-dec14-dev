import P.M60413

noncomputable section

namespace w439130.w559789

open w439130.w469703 w439130.w057554 Polynomial Equiv
open Classical


namespace w117286

theorem w020700 {F : Type} [Field F] (w : Valuation F Γ)
    (v : Fin 4 → F) (w573381 : ∀ k, v k ≠ 0) : n746359 w v ≠ 0 := by
  have hle : w (v 0) ≤ n746359 w v :=
    Finset.le_sup (f := fun k => w (v k)) (Finset.mem_univ 0)
  intro h0
  rw [h0] at hle
  exact (w.ne_zero_iff.mpr (w573381 0)) (le_antisymm hle zero_le)

theorem w030622 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4)
    (hi : v i ≠ 0) (hj : v j ≠ 0) (hD : D (v i / v j) ≠ 0) (hn : n746359 w v ≠ 0) :
    f670928 D w v ≠ 0 := by
  have hom : v407895 D (v i / v j) ≠ 0 := div_ne_zero hD (div_ne_zero hi hj)
  have hp : pp D w v i j ≠ 0 :=
    div_ne_zero (w.ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero hi hj) (pow_ne_zero _ hom)))
      (pow_ne_zero _ hn)
  have hle : pp D w v i j ≤ f670928 D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hp) hle)

theorem w928410 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F)
    (w573381 : ∀ k, v k ≠ 0) (w254759 : v 0 + v 1 ≠ 0) (he : f670928 D w v ≠ 0) : w450672 D w δ v ≠ 0 := by
  have hn := w020700 w v w573381
  have hpos : ∀ k, 0 < w (v k) := fun k => zero_lt_iff.mpr (w.ne_zero_iff.mpr (w573381 k))
  have hm : min (max (w (v 0)) (w (v 1))) (max (w (v 2)) (w (v 3))) ≠ 0 :=
    ne_of_gt (lt_min (lt_of_lt_of_le (hpos 0) (le_max_left _ _))
      (lt_of_lt_of_le (hpos 2) (le_max_left _ _)))
  have w890153 : v081207 w v ≠ 0 := div_ne_zero hm hn
  have hB : ((w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v ^ 2 / v081207 w v ^ 5) ^ 7 ≠ 0 :=
    pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ (div_ne_zero
      (w.ne_zero_iff.mpr w254759) hn)) (pow_ne_zero _ he)) (pow_ne_zero _ w890153))
  have hle : ((w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v ^ 2 / v081207 w v ^ 5) ^ 7 ≤ w450672 D w δ v :=
    le_max_of_le_left (le_max_right _ _)
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hB) hle)

theorem w024176 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hu : w897359 D u)
    (hB : ∀ i j : Fin 3, o153732 D w (w694462 i u) < f670928 D w u → o153732 D w (w694462 j u) < f670928 D w u → i = j) :
    w492462 D w δ u ≠ 0 ∧ (o153732 D w u < f670928 D w u → w492462 D w δ u = w450672 D w δ u) := by
  obtain ⟨i, j, hij⟩ := hu.w727026
  have w713276 := hu.ne
  have hu0 := w020700 w u w713276
  have hep : f670928 D w u ≠ 0 := w030622 D w u i j (w713276 i) (w713276 j) hij hu0
  have t0 : w694462 0 u = u := by
    funext k
    simp [w694462]
  refine ⟨?_, ?_⟩
  · unfold w492462
    split_ifs with hz
    · set c := hz.choose
      set σ := Equiv.swap (1 : Fin 4) c.succ
      have hσ : ∀ k, w694462 c u (σ k) = u k := by
        intro k
        simp [w694462, σ]
      have w573381 : ∀ k, w694462 c u k ≠ 0 := fun k => by
        simp only [w694462, Function.comp_apply]
        exact w713276 _
      have h0 : w694462 c u 0 = u 0 := by
        simp only [w694462, Function.comp_apply]
        rw [Equiv.swap_apply_of_ne_of_ne (by decide) (Fin.succ_ne_zero c).symm]
      have h1 : w694462 c u 1 = u c.succ := by
        simp only [w694462, Function.comp_apply, Equiv.swap_apply_left]
      have w254759 : w694462 c u 0 + w694462 c u 1 ≠ 0 := by
        rw [h0, h1]
        exact hu.off 0 c.succ (Fin.succ_ne_zero c).symm
      have w000881 : f670928 D w (w694462 c u) ≠ 0 := by
        apply w030622 D w (w694462 c u) (σ i) (σ j) (w573381 _) (w573381 _)
        · rw [hσ, hσ]
          exact hij
        · exact w020700 w _ w573381
      exact w928410 D w δ (w694462 c u) w573381 w254759 w000881
    · exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hep) (le_max_left _ _)))
  · intro hn
    have w143865 : o153732 D w (w694462 0 u) < f670928 D w u := by
      rw [t0]
      exact hn
    have hz : w381277 D w u := ⟨0, w143865⟩
    have hc : hz.choose = 0 := hB _ _ hz.choose_spec w143865
    unfold w492462
    split_ifs
    rw [hc, t0]

theorem w444603 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    v407895 D (g / h) = v407895 D g - v407895 D h := by
  unfold v407895
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem w206416 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  conv_rhs => rw [← Finset.map_univ_equiv σ, Finset.sup_map]
  rfl

theorem w440336 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (i j : Fin 4) : pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [w206416]
  rfl

theorem w450035 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4)
    (hi : u i ≠ 0) (hj : u j ≠ 0) :
    pp D w u i j = w (u i * u j * (v407895 D (u i) - v407895 D (u j)) ^ 7) / n746359 w u ^ 2 := by
  unfold pp
  rw [w444603 D _ _ hi hj]

theorem w940094 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  by_cases hi : u i = 0
  · simp [pp, hi]
  by_cases hj : u j = 0
  · simp [pp, hj]
  rw [w450035 D w u i j hi hj, w450035 D w u j i hj hi]
  congr 1
  rw [show u j * u i * (v407895 D (u j) - v407895 D (u i)) ^ 7 =
    -(u i * u j * (v407895 D (u i) - v407895 D (u j)) ^ 7) by ring, Valuation.map_neg]

theorem w529997 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    pp D w u i i = 0 := by
  by_cases hi : u i = 0
  · simp [pp, hi]
  · simp [pp, v407895, div_self hi]

theorem w422096 (w492572 w352017 w926680 w569026 w191182 w505962 w515333 w955852 w419661 : Γ)
    (h0 : w492572 ≠ 0) (h3 : w569026 ≠ 0)
    (t1 : w515333 ≤ max w191182 w955852) (t2 : w515333 ≤ max w505962 w419661)
    (w624511 : w492572 * w515333 ≤ max (w352017 * w955852) (w926680 * w419661)) (s0 : w569026 * w515333 ≤ max (w352017 * w191182) (w926680 * w505962))
    (w254759 : w492572 * w352017 * w191182 ^ 7 < w492572 * w569026 * w515333 ^ 7) (w574193 : w492572 * w926680 * w505962 ^ 7 < w492572 * w569026 * w515333 ^ 7)
    (h13 : w352017 * w569026 * w955852 ^ 7 < w492572 * w569026 * w515333 ^ 7) (h23 : w926680 * w569026 * w419661 ^ 7 < w492572 * w569026 * w515333 ^ 7) :
    False := by
  have p0 : 0 < w492572 ^ 6 := zero_lt_iff.mpr (pow_ne_zero _ h0)
  have w042049 : 0 < w569026 ^ 6 := zero_lt_iff.mpr (pow_ne_zero _ h3)
  have e1 : w352017 < w569026 ∨ w352017 < w492572 := by
    rcases le_max_iff.mp t1 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      exact absurd w254759 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' le_rfl hc) (pow_le_pow_left₀ zero_le h 7)))
    · right; refine lt_of_not_ge fun hc => ?_
      exact absurd h13 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' hc le_rfl) (pow_le_pow_left₀ zero_le h 7)))
  have e2 : w926680 < w569026 ∨ w926680 < w492572 := by
    rcases le_max_iff.mp t2 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      exact absurd w574193 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' le_rfl hc) (pow_le_pow_left₀ zero_le h 7)))
    · right; refine lt_of_not_ge fun hc => ?_
      exact absurd h23 (not_lt.mpr
        (mul_le_mul' (mul_le_mul' hc le_rfl) (pow_le_pow_left₀ zero_le h 7)))
  have e0 : w492572 < w352017 ∨ w492572 < w926680 := by
    rcases le_max_iff.mp w624511 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      refine absurd h13 (not_lt.mpr ((mul_le_mul_iff_right₀ p0).mp ?_))
      calc w492572 ^ 6 * (w492572 * w569026 * w515333 ^ 7) = w569026 * (w492572 * w515333) ^ 7 := by
            rw [mul_pow, pow_succ w492572 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ w569026 * (w352017 * w955852) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = w352017 ^ 6 * (w352017 * w569026 * w955852 ^ 7) := by
            rw [mul_pow, pow_succ w352017 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ w492572 ^ 6 * (w352017 * w569026 * w955852 ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
    · right; refine lt_of_not_ge fun hc => ?_
      refine absurd h23 (not_lt.mpr ((mul_le_mul_iff_right₀ p0).mp ?_))
      calc w492572 ^ 6 * (w492572 * w569026 * w515333 ^ 7) = w569026 * (w492572 * w515333) ^ 7 := by
            rw [mul_pow, pow_succ w492572 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ w569026 * (w926680 * w419661) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = w926680 ^ 6 * (w926680 * w569026 * w419661 ^ 7) := by
            rw [mul_pow, pow_succ w926680 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ w492572 ^ 6 * (w926680 * w569026 * w419661 ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
  have w694113 : w569026 < w352017 ∨ w569026 < w926680 := by
    rcases le_max_iff.mp s0 with h | h
    · left; refine lt_of_not_ge fun hc => ?_
      refine absurd w254759 (not_lt.mpr ((mul_le_mul_iff_right₀ w042049).mp ?_))
      calc w569026 ^ 6 * (w492572 * w569026 * w515333 ^ 7) = w492572 * (w569026 * w515333) ^ 7 := by
            rw [mul_pow, pow_succ w569026 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ w492572 * (w352017 * w191182) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = w352017 ^ 6 * (w492572 * w352017 * w191182 ^ 7) := by
            rw [mul_pow, pow_succ w352017 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ w569026 ^ 6 * (w492572 * w352017 * w191182 ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
    · right; refine lt_of_not_ge fun hc => ?_
      refine absurd w574193 (not_lt.mpr ((mul_le_mul_iff_right₀ w042049).mp ?_))
      calc w569026 ^ 6 * (w492572 * w569026 * w515333 ^ 7) = w492572 * (w569026 * w515333) ^ 7 := by
            rw [mul_pow, pow_succ w569026 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ w492572 * (w926680 * w505962) ^ 7 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = w926680 ^ 6 * (w492572 * w926680 * w505962 ^ 7) := by
            rw [mul_pow, pow_succ w926680 6]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ w569026 ^ 6 * (w492572 * w926680 * w505962 ^ 7) :=
            mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
  rcases e0 with a | a <;> rcases e1 with b | b <;> rcases e2 with c | c <;>
    rcases w694113 with d | d <;> order

theorem w250531 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (k : Fin 3) :
    o153732 D w (w694462 k u) = max (pp D w u (swap 1 k.succ 0) (swap 1 k.succ 1))
      (pp D w u (swap 1 k.succ 2) (swap 1 k.succ 3)) := by
  unfold o153732 w694462
  rw [w440336, w440336]

theorem w024977 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : w897359 D u) (a b c d : Fin 4)
    (h1 : pp D w u a b < pp D w u a d) (h2 : pp D w u a c < pp D w u a d)
    (h3 : pp D w u b d < pp D w u a d) (h4 : pp D w u c d < pp D w u a d)
    (hs : u a + u b + u c + u d = 0) : False := by
  have w713276 := hu.ne
  have hN : 0 < n746359 w u ^ 2 := by
    refine zero_lt_iff.mpr (pow_ne_zero _ fun h => w713276 a ?_)
    have hle : w (u a) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ a)
    rw [h] at hle
    exact (Valuation.zero_iff w).mp (le_antisymm hle zero_le)
  have q : ∀ i j, pp D w u i j =
      w (u i) * w (u j) * w (v407895 D (u i) - v407895 D (u j)) ^ 7 / n746359 w u ^ 2 := fun i j => by
    rw [w450035 D w u i j (w713276 i) (w713276 j)]
    simp only [map_mul, map_pow]
  rw [q, q, div_lt_div_iff_of_pos_right hN] at h1 h2 h3 h4
  have hx : ∀ i, D (u i) = u i * v407895 D (u i) := fun i => by
    unfold v407895
    field_simp [w713276 i]
  have hD : u a * v407895 D (u a) + u b * v407895 D (u b) + u c * v407895 D (u c) + u d * v407895 D (u d) = 0 := by
    rw [← hx, ← hx, ← hx, ← hx, ← map_add, ← map_add, ← map_add, hs, map_zero]
  have t1 : w (v407895 D (u a) - v407895 D (u d)) ≤
      max (w (v407895 D (u a) - v407895 D (u b))) (w (v407895 D (u b) - v407895 D (u d))) := by
    rw [show v407895 D (u a) - v407895 D (u d) = (v407895 D (u a) - v407895 D (u b)) + (v407895 D (u b) - v407895 D (u d)) by
      ring]
    exact Valuation.map_add _ _ _
  have t2 : w (v407895 D (u a) - v407895 D (u d)) ≤
      max (w (v407895 D (u a) - v407895 D (u c))) (w (v407895 D (u c) - v407895 D (u d))) := by
    rw [show v407895 D (u a) - v407895 D (u d) = (v407895 D (u a) - v407895 D (u c)) + (v407895 D (u c) - v407895 D (u d)) by
      ring]
    exact Valuation.map_add _ _ _
  have w624511 : w (u a) * w (v407895 D (u a) - v407895 D (u d)) ≤
      max (w (u b) * w (v407895 D (u b) - v407895 D (u d))) (w (u c) * w (v407895 D (u c) - v407895 D (u d))) := by
    have e : u a * (v407895 D (u a) - v407895 D (u d)) =
        -(u b * (v407895 D (u b) - v407895 D (u d))) + -(u c * (v407895 D (u c) - v407895 D (u d))) := by
      linear_combination hD - v407895 D (u d) * hs
    rw [← map_mul, ← map_mul, ← map_mul, e]
    refine le_trans (Valuation.map_add _ _ _) ?_
    rw [Valuation.map_neg, Valuation.map_neg]
  have s0 : w (u d) * w (v407895 D (u a) - v407895 D (u d)) ≤
      max (w (u b) * w (v407895 D (u a) - v407895 D (u b))) (w (u c) * w (v407895 D (u a) - v407895 D (u c))) := by
    have e : u d * (v407895 D (u a) - v407895 D (u d)) =
        -(u b * (v407895 D (u a) - v407895 D (u b))) + -(u c * (v407895 D (u a) - v407895 D (u c))) := by
      linear_combination v407895 D (u a) * hs - hD
    rw [← map_mul, ← map_mul, ← map_mul, e]
    refine le_trans (Valuation.map_add _ _ _) ?_
    rw [Valuation.map_neg, Valuation.map_neg]
  exact w422096 (w (u a)) (w (u b)) (w (u c)) (w (u d)) _ _ _ _ _
    ((Valuation.ne_zero_iff w).mpr (w713276 a)) ((Valuation.ne_zero_iff w).mpr (w713276 d))
    t1 t2 w624511 s0 h1 h2 h3 h4

theorem w905809 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : w897359 D u) (a b c d : Fin 4)
    (w264725 : ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d) (hs : u a + u b + u c + u d = 0)
    (c1 c2 : Fin 4) (h1 : pp D w u a c < pp D w u c1 c2) (h2 : pp D w u a d < pp D w u c1 c2)
    (h3 : pp D w u b c < pp D w u c1 c2) (h4 : pp D w u b d < pp D w u c1 c2) : False := by
  rcases w264725 c1 with e | e | e | e <;> rcases w264725 c2 with e' | e' | e' | e' <;>
    rw [e, e'] at h1 h2 h3 h4 <;>
    first
      | (rw [w529997] at h1; exact absurd h1 (not_lt.mpr zero_le))
      | exact absurd h1 (lt_irrefl _)
      | exact absurd h2 (lt_irrefl _)
      | exact absurd h3 (lt_irrefl _)
      | exact absurd h4 (lt_irrefl _)
      | exact absurd h1 (by rw [w940094 D w u]; exact lt_irrefl _)
      | exact absurd h2 (by rw [w940094 D w u]; exact lt_irrefl _)
      | exact absurd h3 (by rw [w940094 D w u]; exact lt_irrefl _)
      | exact absurd h4 (by rw [w940094 D w u]; exact lt_irrefl _)
      | exact w024977 D w u hu a c d b h1 h2 (by rw [w940094 D w u c b]; exact h3)
          (by rw [w940094 D w u d b]; exact h4) (by linear_combination hs)
      | exact w024977 D w u hu b c d a h3 h4 (by rw [w940094 D w u c a]; exact h1)
          (by rw [w940094 D w u d a]; exact h2) (by linear_combination hs)
      | exact w024977 D w u hu c a b d (by rw [w940094 D w u c a]; exact h1)
          (by rw [w940094 D w u c b]; exact h3) h2 h4 (by linear_combination hs)
      | exact w024977 D w u hu d a b c (by rw [w940094 D w u d a]; exact h2)
          (by rw [w940094 D w u d b]; exact h4) h1 h3 (by linear_combination hs)

theorem w428455 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : w897359 D u) (i j : Fin 3)
    (hi : o153732 D w (w694462 i u) < f670928 D w u) (hj : o153732 D w (w694462 j u) < f670928 D w u) : i = j := by
  by_contra hij
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have hep : f670928 D w u = pp D w u c.1 c.2 := hc
  rw [hep, w250531, max_lt_iff] at hi hj
  obtain ⟨hi1, w264240⟩ := hi
  obtain ⟨hj1, hj2⟩ := hj
  fin_cases i <;> fin_cases j <;> simp at hij <;> simp [Equiv.swap_apply_def] at hi1 w264240 hj1 hj2
  · exact w905809 D w u hu 0 3 2 1 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hj1
      hi1
      (by rw [w940094 D w u 3 2]; exact w264240)
      (by rw [w940094 D w u 3 1]; exact hj2)
  · exact w905809 D w u hu 0 2 1 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hi1
      hj1
      hj2
      w264240
  · exact w905809 D w u hu 0 3 2 1 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hi1
      hj1
      (by rw [w940094 D w u 3 2]; exact hj2)
      (by rw [w940094 D w u 3 1]; exact w264240)
  · exact w905809 D w u hu 0 1 2 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hi1
      hj1
      (by rw [w940094 D w u 1 2]; exact hj2)
      w264240
  · exact w905809 D w u hu 0 2 1 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hj1
      hi1
      w264240
      hj2
  · exact w905809 D w u hu 0 1 2 3 (by decide)
      (by have h := hu.eq; simp only [Fin.sum_univ_four] at h; linear_combination h) _ _
      hj1
      hi1
      (by rw [w940094 D w u 1 2]; exact w264240)
      hj2

theorem w002059 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (g : F) : v407895 D g⁻¹ = -v407895 D g := by
  by_cases hg : g = 0
  · simp [v407895, hg]
  · unfold v407895
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem w772716 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    w439130.w559789.pp D w u i j = w439130.w559789.pp D w u j i := by
  unfold w439130.w559789.pp
  rw [show u j / u i = (u i / u j)⁻¹ by rw [inv_div], w002059, neg_pow,
    show (-1 : F) ^ 7 = -1 by norm_num, neg_one_mul, mul_neg, Valuation.map_neg, mul_comm (u j)]

theorem w396934 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : w439130.w469703.n746359 w (u ∘ σ) = w439130.w469703.n746359 w u := by
  unfold w439130.w469703.n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem w817760 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (i j : Fin 4) : w439130.w559789.pp D w (u ∘ σ) i j = w439130.w559789.pp D w u (σ i) (σ j) := by
  unfold w439130.w559789.pp
  rw [w396934]
  rfl

theorem w423514 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    w439130.w559789.f670928 D w (u ∘ σ) = w439130.w559789.f670928 D w u := by
  unfold w439130.w559789.f670928
  simp only [w817760]
  apply le_antisymm
  · exact Finset.sup_le fun c _ =>
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D w u c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w439130.w559789.pp D w u (σ c.1) (σ c.2))
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using h

def w935156 (a b c d a' b' c' d' : Fin 4) : Prop :=
  (((a = a' ∧ b = b') ∨ (a = b' ∧ b = a')) ∧ ((c = c' ∧ d = d') ∨ (c = d' ∧ d = c'))) ∨
  (((a = c' ∧ b = d') ∨ (a = d' ∧ b = c')) ∧ ((c = a' ∧ d = b') ∨ (c = b' ∧ d = a')))

theorem w992557 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (a b c d a' b' c' d' : Fin 4)
    (h : w935156 a b c d a' b' c' d') :
    max (w439130.w559789.pp D w u a b) (w439130.w559789.pp D w u c d) =
      max (w439130.w559789.pp D w u a' b') (w439130.w559789.pp D w u c' d') := by
  rcases h with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    simp only [w772716 D w u, max_comm]

theorem w459772 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ∀ i : Fin 3, ∃ j : Fin 3, w935156
      (![a, b, c, d] (Equiv.swap 1 i.succ 0)) (![a, b, c, d] (Equiv.swap 1 i.succ 1))
      (![a, b, c, d] (Equiv.swap 1 i.succ 2)) (![a, b, c, d] (Equiv.swap 1 i.succ 3))
      (Equiv.swap 1 j.succ 0) (Equiv.swap 1 j.succ 1) (Equiv.swap 1 j.succ 2)
      (Equiv.swap 1 j.succ 3) := by
  unfold w935156
  decide

theorem w961705 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (i : Fin 3) : ∃ j : Fin 3,
      w439130.w559789.o153732 D w (w439130.w469703.w694462 i (u ∘ σ)) =
        w439130.w559789.o153732 D w (w439130.w469703.w694462 j u) := by
  have hf : (σ : Fin 4 → Fin 4) = ![σ 0, σ 1, σ 2, σ 3] := by
    funext k
    fin_cases k <;> rfl
  have hd : ∀ k l : Fin 4, k ≠ l → σ k ≠ σ l := fun k l h => σ.injective.ne h
  obtain ⟨j, hj⟩ := w459772 (σ 0) (σ 1) (σ 2) (σ 3) (hd 0 1 (by decide))
    (hd 0 2 (by decide)) (hd 0 3 (by decide)) (hd 1 2 (by decide)) (hd 1 3 (by decide))
    (hd 2 3 (by decide)) i
  refine ⟨j, ?_⟩
  rw [← hf] at hj
  unfold w439130.w559789.o153732 w439130.w469703.w694462
  rw [w817760 D w (u ∘ σ) (Equiv.swap 1 i.succ) 0 1,
    w817760 D w (u ∘ σ) (Equiv.swap 1 i.succ) 2 3, w817760 D w u σ,
    w817760 D w u σ, w817760 D w u (Equiv.swap 1 j.succ) 0 1,
    w817760 D w u (Equiv.swap 1 j.succ) 2 3]
  exact w992557 D w u _ _ _ _ _ _ _ _ hj

theorem w710050 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    f670928 D w (u ∘ σ) = f670928 D w u ∧ (w381277 D w (u ∘ σ) ↔ w381277 D w u) ∧ (w897359 D u → w897359 D (u ∘ σ)) := by
  refine ⟨w423514 D w u σ, ?_, ?_⟩
  · constructor
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := w961705 D w u σ i
      refine ⟨j, ?_⟩
      rw [← hj, ← w423514 D w u σ]
      exact hi
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := w961705 D w (u ∘ σ) σ⁻¹ i
      have w266882 : (u ∘ σ) ∘ ⇑σ⁻¹ = u := by
        funext k
        simp
      rw [w266882] at hj
      refine ⟨j, ?_⟩
      rw [← hj, w423514 D w u σ]
      exact hi
  · intro hu
    refine ⟨?_, fun i => hu.ne (σ i), fun i j hij => hu.off (σ i) (σ j) (σ.injective.ne hij), ?_⟩
    · rw [← hu.eq]
      exact Equiv.sum_comp σ u
    · obtain ⟨i, j, h⟩ := hu.w727026
      exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w033185 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h = δ g / g * v407895 D h - δ h / h * v407895 D g := by
  unfold symbol v407895
  field_simp

theorem w541683 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    v407895 D (x / y) = v407895 D x - v407895 D y := by
  unfold v407895
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem w180486 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have hgh : g * h ≠ 0 := mul_ne_zero hg hh
  have key : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  have hw0 : w (g * h) ≠ 0 := (Valuation.ne_zero_iff w).mpr hgh
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hw0), map_mul]
  simpa only [Nat.cast_ofNat] using hap.mul g h

theorem w205799 {F : Type} [Field F] (w : Valuation F Γ) (e : F) (he : w e ≤ w 2) :
    w (e / 2) ≤ 1 := by
  rw [map_div₀]
  exact div_le_of_le_mul₀ zero_le zero_le (by rwa [one_mul])


theorem w468269 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hw : w 2 < 1) (hap : v090508 2 w δ) (a b c : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (w403562 D δ (a / c) (b / c) - w403562 D δ (b / a) (c / a)) ≤
      max (w (v407895 D (a / b))) (max (w (v407895 D (b / c))) (w (v407895 D (c / a)))) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have E : ∀ g h : F, g ≠ 0 → h ≠ 0 → w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 :=
    fun g h hg hh => w180486 w δ hap g h hg hh
  have e1 := E (a / c) c (div_ne_zero ha hc) hc
  have e2 := E (b / c) c (div_ne_zero hb hc) hc
  have w694113 := E (b / a) a (div_ne_zero hb ha) ha
  have w033666 := E (c / a) a (div_ne_zero hc ha) ha
  have w087246 : a / c * c = a := by field_simp
  have w105579 : b / c * c = b := by field_simp
  have w358612 : b / a * a = b := by field_simp
  have w862949 : c / a * a = c := by field_simp
  rw [w087246] at e1
  rw [w105579] at e2
  rw [w358612] at w694113
  rw [w862949] at w033666
  obtain ⟨w926895, w400209, e1⟩ : ∃ x, x = δ a / a - δ (a / c) / (a / c) - δ c / c ∧ w x ≤ w 2 :=
    ⟨_, rfl, e1⟩
  obtain ⟨E2, w238992, e2⟩ : ∃ x, x = δ b / b - δ (b / c) / (b / c) - δ c / c ∧ w x ≤ w 2 :=
    ⟨_, rfl, e2⟩
  obtain ⟨w209888, w303042, w694113⟩ : ∃ x, x = δ b / b - δ (b / a) / (b / a) - δ a / a ∧ w x ≤ w 2 :=
    ⟨_, rfl, w694113⟩
  obtain ⟨w608183, w370334, w033666⟩ : ∃ x, x = δ c / c - δ (c / a) / (c / a) - δ a / a ∧ w x ≤ w 2 :=
    ⟨_, rfl, w033666⟩
  have key : w403562 D δ (a / c) (b / c) - w403562 D δ (b / a) (c / a) =
      -w926895 / 2 * v407895 D (b / c) + (w209888 - E2) / 2 * v407895 D (c / a) + w608183 / 2 * v407895 D (a / b) := by
    unfold w403562
    rw [w033185 D δ _ _ (div_ne_zero ha hc) (div_ne_zero hb hc),
      w033185 D δ _ _ (div_ne_zero hb ha) (div_ne_zero hc ha),
      w541683 D a c ha hc, w541683 D b c hb hc,
      w541683 D b a hb ha, w541683 D c a hc ha,
      w541683 D a b ha hb, w400209, w238992, w303042, w370334]
    ring
  have hb1 : w (-w926895 / 2) ≤ 1 := by
    rw [neg_div, Valuation.map_neg]
    exact w205799 w w926895 e1
  have hb2 : w ((w209888 - E2) / 2) ≤ 1 :=
    w205799 w _ ((Valuation.map_sub w _ _).trans (max_le w694113 e2))
  have w924906 : w (w608183 / 2) ≤ 1 := w205799 w w608183 w033666
  rw [key]
  refine (Valuation.map_add w _ _).trans
    (max_le ((Valuation.map_add w _ _).trans (max_le ?_ ?_)) ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hb1).trans (le_max_of_le_right (le_max_left _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hb2).trans (le_max_of_le_right (le_max_right _ _))
  · rw [map_mul]
    exact (mul_le_of_le_one_left' w924906).trans (le_max_left _ _)

theorem w973367 (E A B X Y m : Γ) (hX : X ≤ max Y m) (hY : Y ≤ max X m)
    (hm : A * m ^ 7 / B ≤ E) : max E (A * X ^ 7 / B) = max E (A * Y ^ 7 / B) := by
  have mono : ∀ s t : Γ, s ≤ t → A * s ^ 7 / B ≤ A * t ^ 7 / B := by
    intro s t h
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' h 7)) le_rfl
  have key : ∀ s t : Γ, s ≤ max t m → A * s ^ 7 / B ≤ max E (A * t ^ 7 / B) := by
    intro s t h
    have h' := mono _ _ h
    rcases max_choice t m with hc | hc <;> rw [hc] at h'
    · exact le_trans h' (le_max_right _ _)
    · exact le_trans h' (le_trans hm (le_max_left _ _))
  exact le_antisymm (max_le (le_max_left _ _) (key X Y hX)) (max_le (le_max_left _ _) (key Y X hY))

theorem w057920 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : w403562 D δ g h = -w403562 D δ h g := by
  unfold w439130.w559789.w403562 w439130.w469703.symbol
  ring

theorem w774938 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : n746359 w (u ∘ π) = n746359 w u := by
  unfold w439130.w469703.n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (π i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ π) i)) (Finset.mem_univ (π.symm i))
    simpa using h

theorem w240433 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : w648164 D w δ (u ∘ π) =
      w ((∏ i, u i) * w403562 D δ (u (π 1) / u (π 3)) (u (π 2) / u (π 3)) ^ 7) / n746359 w u ^ 4 := by
  unfold w439130.w559789.w648164
  rw [w774938]
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp π u]

theorem w921626 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (a b : Fin 4) (hab : a ≠ b) :
    w (∏ i, u i) * w (v407895 D (u a / u b)) ^ 7 / n746359 w u ^ 4 ≤ f670928 D w u := by
  have hle : ∀ i, w (u i) ≤ n746359 w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hN : n746359 w u ≠ 0 := by
    intro h
    have h0 := hle 0
    rw [h] at h0
    exact hu 0 ((Valuation.zero_iff w).mp (le_antisymm h0 zero_le))
  have hP : w (∏ i, u i) ≤ w (u a) * w (u b) * n746359 w u ^ 2 := by
    rw [map_prod]
    have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun i => w (u i)) (Finset.mem_univ a),
      ← Finset.mul_prod_erase (Finset.univ.erase a) (fun i => w (u i)) hb, ← mul_assoc]
    refine mul_le_mul' le_rfl ?_
    have hc : ((Finset.univ.erase a).erase b).card = 2 := by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a)]
      simp
    rw [← hc]
    exact Finset.prod_le_pow_card _ _ _ fun i _ => hle i
  calc w (∏ i, u i) * w (v407895 D (u a / u b)) ^ 7 / n746359 w u ^ 4
      ≤ w (u a) * w (u b) * n746359 w u ^ 2 * w (v407895 D (u a / u b)) ^ 7 / n746359 w u ^ 4 := by
        rw [div_eq_mul_inv _ (n746359 w u ^ 4), div_eq_mul_inv _ (n746359 w u ^ 4)]
        exact mul_le_mul' (mul_le_mul' hP le_rfl) le_rfl
    _ = n746359 w u ^ 2 * (w (u a) * w (u b) * w (v407895 D (u a / u b)) ^ 7) /
        (n746359 w u ^ 2 * n746359 w u ^ 2) := by
        rw [← pow_add]
        ac_rfl
    _ = pp D w u a b := by
        rw [mul_div_mul_left _ _ (pow_ne_zero 2 hN)]
        unfold w439130.w559789.pp
        rw [map_mul, map_mul, map_pow]
    _ ≤ f670928 D w u := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (a, b))

theorem w257588 {α : Type} (G : Fin 4 → Fin 4 → Fin 4 → α)
    (h1 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b a c)
    (h2 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b c a)
    (a b c m : Fin 4) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (w960052 : m ≠ a) (hmb : m ≠ b)
    (w171211 : m ≠ c) : G a b c = G (m + 1) (m + 2) (m + 3) := by
  have w624511 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G c a b := fun a b c x y z =>
    (h2 a b c x y z).trans (h2 b c a y (Ne.symm z) (Ne.symm x))
  have w886459 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G a c b := fun a b c x y z =>
    (w624511 a b c x y z).trans (h1 c a b (Ne.symm z) x (Ne.symm y))
  have w407511 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G c b a := fun a b c x y z =>
    (h2 a b c x y z).trans (h1 b c a y (Ne.symm z) (Ne.symm x))
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases m <;>
    first
    | exact absurd rfl hab | exact absurd rfl hbc | exact absurd rfl hac
    | exact absurd rfl w960052 | exact absurd rfl hmb | exact absurd rfl w171211
    | rfl
    | exact h1 _ _ _ (by decide) (by decide) (by decide)
    | exact h2 _ _ _ (by decide) (by decide) (by decide)
    | exact w624511 _ _ _ (by decide) (by decide) (by decide)
    | exact w886459 _ _ _ (by decide) (by decide) (by decide)
    | exact w407511 _ _ _ (by decide) (by decide) (by decide)

theorem w081236 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 → w (w403562 D δ (a / c) (b / c) - w403562 D δ (b / a) (c / a)) ≤
      max (w (v407895 D (a / b))) (max (w (v407895 D (b / c))) (w (v407895 D (c / a)))))
    (hu : w897359 D u) (σ : Equiv.Perm (Fin 4)) (hep : f670928 D w (u ∘ σ) = f670928 D w u)
    (hz : ¬ w381277 D w u) (hz' : ¬ w381277 D w (u ∘ σ)) : w492462 D w δ (u ∘ σ) = w492462 D w δ u := by
  have w713276 := hu.ne
  let G : Fin 4 → Fin 4 → Fin 4 → Γ := fun a b c =>
    max (f670928 D w u) (w ((∏ i, u i) * w403562 D δ (u a / u c) (u b / u c) ^ 7) / n746359 w u ^ 4)
  have h1 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b a c := by
    intro a b c _ _ _
    simp only [G]
    rw [w057920 D δ (u a / u c),
      show ∀ x y : F, x * (-y) ^ 7 = -(x * y ^ 7) from fun x y => by ring, Valuation.map_neg]
  have h2 : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → G a b c = G b c a := by
    intro a b c hab hbc hac
    simp only [G]
    have hd := hD (u a) (u b) (u c) (w713276 a) (w713276 b) (w713276 c)
    simp only [map_mul, map_pow]
    apply w973367
    · calc w (w403562 D δ (u a / u c) (u b / u c))
          = w (w403562 D δ (u b / u a) (u c / u a) +
            (w403562 D δ (u a / u c) (u b / u c) - w403562 D δ (u b / u a) (u c / u a))) := by ring_nf
        _ ≤ _ := Valuation.map_add _ _ _
        _ ≤ _ := max_le_max le_rfl hd
    · calc w (w403562 D δ (u b / u a) (u c / u a))
          = w (w403562 D δ (u a / u c) (u b / u c) +
            (w403562 D δ (u b / u a) (u c / u a) - w403562 D δ (u a / u c) (u b / u c))) := by ring_nf
        _ ≤ _ := Valuation.map_add _ _ _
        _ ≤ _ := max_le_max le_rfl (by rw [Valuation.map_sub_swap]; exact hd)
    · rcases max_choice (w (v407895 D (u a / u b))) (max (w (v407895 D (u b / u c))) (w (v407895 D (u c / u a))))
        with hc | hc <;> rw [hc]
      · exact w921626 D w u w713276 a b hab
      · rcases max_choice (w (v407895 D (u b / u c))) (w (v407895 D (u c / u a))) with hc' | hc' <;> rw [hc']
        · exact w921626 D w u w713276 b c hbc
        · exact w921626 D w u w713276 c a (Ne.symm hac)
  have hG : ∀ π : Equiv.Perm (Fin 4),
      max (f670928 D w u) (w648164 D w δ (u ∘ π)) = G (π 0 + 1) (π 0 + 2) (π 0 + 3) := by
    intro π
    rw [w240433]
    exact w257588 G h1 h2 (π 1) (π 2) (π 3) (π 0) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide)) (π.injective.ne (by decide))
      (π.injective.ne (by decide)) (π.injective.ne (by decide))
  have hK : ∀ π ρ : Equiv.Perm (Fin 4), π 0 = ρ 0 →
      max (f670928 D w u) (w648164 D w δ (u ∘ π)) = max (f670928 D w u) (w648164 D w δ (u ∘ ρ)) := by
    intro π ρ h
    rw [hG π, hG ρ, h]
  have hle : ∀ σ₁ σ₂ : Equiv.Perm (Fin 4),
      max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ ((u ∘ σ₁) ∘ Equiv.swap 0 k)) ≤
        max (f670928 D w u) (Finset.univ.sup fun k => w648164 D w δ ((u ∘ σ₂) ∘ Equiv.swap 0 k)) := by
    intro σ₁ σ₂
    refine max_le (le_max_left _ _) (Finset.sup_le fun k _ => ?_)
    calc w648164 D w δ ((u ∘ σ₁) ∘ Equiv.swap 0 k)
        ≤ max (f670928 D w u) (w648164 D w δ (u ∘ ⇑(σ₁ * Equiv.swap 0 k))) := le_max_right _ _
      _ = max (f670928 D w u) (w648164 D w δ (u ∘ ⇑(σ₂ * Equiv.swap 0 (σ₂.symm (σ₁ k))))) :=
          hK _ _ (by simp [Equiv.Perm.mul_apply])
      _ ≤ _ := max_le_max le_rfl
          (Finset.le_sup (f := fun k => w648164 D w δ ((u ∘ σ₂) ∘ Equiv.swap 0 k))
            (Finset.mem_univ (σ₂.symm (σ₁ k))))
  unfold w439130.w559789.w492462
  rw [dite_eq_right_of_eq_false (eq_false hz'), dite_eq_right_of_eq_false (eq_false hz), hep]
  congr 1
  exact le_antisymm (hle σ 1) (hle 1 σ)

theorem w927222 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (i j : Fin 4) :
    pp D w v i j = pp D w v j i := by
  unfold pp
  congr 1
  have hinv : v j / v i = (v i / v j)⁻¹ := by rw [inv_div]
  have hom : ∀ x : F, v407895 D x⁻¹ = -v407895 D x := by
    intro x
    by_cases hx : x = 0
    · simp [v407895, hx]
    · unfold v407895
      rw [Derivation.leibniz_inv, smul_eq_mul]
      field_simp
  rw [hinv, hom]
  have hneg : v j * v i * (-v407895 D (v i / v j)) ^ 7 = -(v i * v j * v407895 D (v i / v j) ^ 7) := by ring
  rw [hneg, Valuation.map_neg]

theorem w814473 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) : n746359 w (v ∘ π) = n746359 w v := by
  unfold n746359
  calc (Finset.univ.sup fun i => w ((v ∘ π) i))
      = (Finset.univ.map π.toEmbedding).sup (fun i => w (v i)) := by rw [Finset.sup_map]; rfl
    _ = Finset.univ.sup (fun i => w (v i)) := by rw [Finset.univ_map_equiv_to_embedding]

theorem w156070 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F)
    (π : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (v ∘ π) i j = pp D w v (π i) (π j) := by
  unfold pp
  rw [w814473]
  rfl

theorem w077066 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) (a b x y : Fin 4)
    (h : a = x ∧ b = y ∨ a = y ∧ b = x) : pp D w v a b = pp D w v x y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact w927222 D w v _ _

theorem w666611 : ∀ π : Equiv.Perm (Fin 4),
    ((π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0) ∨ (π 0 = 2 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 2)) →
    ∃ l ∈ ([[], [0], [1], [0, 1], [2], [2, 0], [2, 1], [2, 0, 1]] : List (List (Fin 3))),
      (l.map ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3]).prod = π := by
  decide

theorem w591284 : ∀ π : Equiv.Perm (Fin 4),
    ¬ ((π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0) ∨ (π 0 = 2 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 2)) →
    ((π 0 = 0 ∧ π 1 = 2 ∨ π 0 = 2 ∧ π 1 = 0) ∧ (π 2 = 1 ∧ π 3 = 3 ∨ π 2 = 3 ∧ π 3 = 1)) ∨
    ((π 0 = 1 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 1) ∧ (π 2 = 0 ∧ π 3 = 2 ∨ π 2 = 2 ∧ π 3 = 0)) ∨
    ((π 0 = 0 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 0) ∧ (π 2 = 2 ∧ π 3 = 1 ∨ π 2 = 1 ∧ π 3 = 2)) ∨
    ((π 0 = 2 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 2) ∧ (π 2 = 0 ∧ π 3 = 3 ∨ π 2 = 3 ∧ π 3 = 0)) := by
  decide

theorem w670275 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (v : Fin 4 → F) :
    o153732 D w (w694462 0 v) = o153732 D w v ∧ o153732 D w (w694462 1 v) = max (pp D w v 0 2) (pp D w v 1 3) ∧
      o153732 D w (w694462 2 v) = max (pp D w v 0 3) (pp D w v 2 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : w694462 0 v = v := by
      funext x
      simp [w694462]
    rw [h]
  · show max (pp D w (v ∘ Equiv.swap 1 2) 0 1) (pp D w (v ∘ Equiv.swap 1 2) 2 3) = _
    rw [w156070, w156070]
    simp [Equiv.swap_apply_def]
  · show max (pp D w (v ∘ Equiv.swap 1 3) 0 1) (pp D w (v ∘ Equiv.swap 1 3) 2 3) = _
    rw [w156070, w156070]
    simp [Equiv.swap_apply_def]

theorem w869091 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hgen : ∀ v : Fin 4 → F, w897359 D v → o153732 D w v < f670928 D w v →
      w450672 D w δ (v ∘ Equiv.swap 0 1) = w450672 D w δ v ∧
      w450672 D w δ (v ∘ Equiv.swap 2 3) = w450672 D w δ v ∧ w450672 D w δ (w023256 v) = w450672 D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), f670928 D w (v ∘ τ) = f670928 D w v ∧
      (w381277 D w (v ∘ τ) ↔ w381277 D w v) ∧ (w897359 D v → w897359 D (v ∘ τ)))
    (v : Fin 4 → F) (w573381 : w897359 D v) (hn : o153732 D w v < f670928 D w v) (x : Fin 3) :
    w897359 D (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) ∧
      o153732 D w (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) <
        f670928 D w (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) ∧
      w450672 D w δ (v ∘ ![Equiv.swap 0 1, Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3] x) =
        w450672 D w δ v := by
  refine ⟨(hC v _).2.2 w573381, ?_, ?_⟩
  · rw [(hC v _).1]
    refine lt_of_eq_of_lt ?_ hn
    unfold o153732
    rw [w156070, w156070]
    fin_cases x
    · simp [Equiv.swap_apply_def, w927222 D w v 1 0]
    · simp [Equiv.swap_apply_def, w927222 D w v 3 2]
    · simp [Equiv.swap_apply_def, Equiv.Perm.mul_apply, max_comm]
  · obtain ⟨h1, h2, h3⟩ := hgen v w573381 hn
    fin_cases x
    · exact h1
    · exact h2
    · have hac : v ∘ (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) = w023256 v := by
        funext i
        fin_cases i <;> simp [w023256, Equiv.swap_apply_def]
      show w450672 D w δ (v ∘ (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4))) = w450672 D w δ v
      rw [hac]
      exact h3

theorem w786399 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hgen : ∀ v : Fin 4 → F, w897359 D v → o153732 D w v < f670928 D w v →
      w450672 D w δ (v ∘ Equiv.swap 0 1) = w450672 D w δ v ∧
      w450672 D w δ (v ∘ Equiv.swap 2 3) = w450672 D w δ v ∧ w450672 D w δ (w023256 v) = w450672 D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), f670928 D w (v ∘ τ) = f670928 D w v ∧
      (w381277 D w (v ∘ τ) ↔ w381277 D w v) ∧ (w897359 D v → w897359 D (v ∘ τ))) :
    ∀ (l : List (Fin 3)) (v : Fin 4 → F), w897359 D v → o153732 D w v < f670928 D w v →
      w450672 D w δ (v ∘ (l.map ![Equiv.swap 0 1, Equiv.swap 2 3,
        Equiv.swap 0 2 * Equiv.swap 1 3]).prod) = w450672 D w δ v := by
  intro l
  induction l with
  | nil => intro v _ _; simp
  | cons x l ih =>
    intro v w573381 hn
    obtain ⟨hv', hn', hz'⟩ := w869091 D w δ hgen hC v w573381 hn x
    rw [List.map_cons, List.prod_cons, Equiv.Perm.coe_mul, ← Function.comp_assoc, ih _ hv' hn', hz']

theorem w857146 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hB : ∀ v : Fin 4 → F, w897359 D v → ∀ i j : Fin 3, o153732 D w (w694462 i v) < f670928 D w v →
      o153732 D w (w694462 j v) < f670928 D w v → i = j)
    (hgen : ∀ v : Fin 4 → F, w897359 D v → o153732 D w v < f670928 D w v →
      w450672 D w δ (v ∘ Equiv.swap 0 1) = w450672 D w δ v ∧
      w450672 D w δ (v ∘ Equiv.swap 2 3) = w450672 D w δ v ∧ w450672 D w δ (w023256 v) = w450672 D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), f670928 D w (v ∘ τ) = f670928 D w v ∧
      (w381277 D w (v ∘ τ) ↔ w381277 D w v) ∧ (w897359 D v → w897359 D (v ∘ τ)))
    (v : Fin 4 → F) (w573381 : w897359 D v) (hn : o153732 D w v < f670928 D w v) (π : Equiv.Perm (Fin 4))
    (hπ : o153732 D w (v ∘ π) < f670928 D w v) : w450672 D w δ (v ∘ π) = w450672 D w δ v := by
  by_cases hP : (π 0 = 0 ∧ π 1 = 1 ∨ π 0 = 1 ∧ π 1 = 0) ∨ (π 0 = 2 ∧ π 1 = 3 ∨ π 0 = 3 ∧ π 1 = 2)
  · obtain ⟨l, -, hl⟩ := w666611 π hP
    rw [← hl]
    exact w786399 D w δ hgen hC l v w573381 hn
  · exfalso
    obtain ⟨w846707, w038255, w342257⟩ := w670275 D w v
    have h0 : o153732 D w (w694462 0 v) < f670928 D w v := by rwa [w846707]
    have hnn : o153732 D w (v ∘ π) = max (pp D w v (π 0) (π 1)) (pp D w v (π 2) (π 3)) := by
      unfold o153732
      rw [w156070, w156070]
    rcases w591284 π hP with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have h1 : o153732 D w (w694462 1 v) < f670928 D w v := by
        rwa [w038255, ← w077066 D w v _ _ _ _ ha, ← w077066 D w v _ _ _ _ hb, ← hnn]
      exact absurd (hB v w573381 0 1 h0 h1) (by decide)
    · have h1 : o153732 D w (w694462 1 v) < f670928 D w v := by
        rwa [w038255, ← w077066 D w v _ _ _ _ ha, ← w077066 D w v _ _ _ _ hb,
          max_comm, ← hnn]
      exact absurd (hB v w573381 0 1 h0 h1) (by decide)
    · have h2 : o153732 D w (w694462 2 v) < f670928 D w v := by
        rwa [w342257, ← w077066 D w v _ _ _ _ ha, ← w077066 D w v _ _ _ _ hb, ← hnn]
      exact absurd (hB v w573381 0 2 h0 h2) (by decide)
    · have h2 : o153732 D w (w694462 2 v) < f670928 D w v := by
        rwa [w342257, ← w077066 D w v _ _ _ _ ha, ← w077066 D w v _ _ _ _ hb,
          max_comm, ← hnn]
      exact absurd (hB v w573381 0 2 h0 h2) (by decide)

theorem w169273 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F)
    (hB : ∀ v : Fin 4 → F, w897359 D v → ∀ i j : Fin 3, o153732 D w (w694462 i v) < f670928 D w v →
      o153732 D w (w694462 j v) < f670928 D w v → i = j)
    (hgen : ∀ v : Fin 4 → F, w897359 D v → o153732 D w v < f670928 D w v →
      w450672 D w δ (v ∘ Equiv.swap 0 1) = w450672 D w δ v ∧ w450672 D w δ (v ∘ Equiv.swap 2 3) = w450672 D w δ v ∧
      w450672 D w δ (w023256 v) = w450672 D w δ v)
    (hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), f670928 D w (v ∘ τ) = f670928 D w v ∧
      (w381277 D w (v ∘ τ) ↔ w381277 D w v) ∧ (w897359 D v → w897359 D (v ∘ τ)))
    (hu : w897359 D u) (σ : Equiv.Perm (Fin 4)) (hz : w381277 D w u) (hz' : w381277 D w (u ∘ σ)) :
    w492462 D w δ (u ∘ σ) = w492462 D w δ u := by
  rw [w492462, w492462, dif_pos hz', dif_pos hz]
  have hep : ∀ (a : Fin 4 → F) (i : Fin 3), f670928 D w (w694462 i a) = f670928 D w a :=
    fun a i => (hC a (Equiv.swap 1 i.succ)).1
  have w573381 : w897359 D (w694462 hz.choose u) := (hC u (Equiv.swap 1 hz.choose.succ)).2.2 hu
  have hn : o153732 D w (w694462 hz.choose u) < f670928 D w (w694462 hz.choose u) := by
    rw [hep]
    exact hz.choose_spec
  have heq : w694462 hz'.choose (u ∘ σ) =
      w694462 hz.choose u ∘ (Equiv.swap 1 hz.choose.succ * σ * Equiv.swap 1 hz'.choose.succ) := by
    funext x
    simp [w694462]
  rw [heq]
  refine w857146 D w δ hB hgen hC _ w573381 hn _ ?_
  rw [← heq, hep]
  exact lt_of_lt_of_eq hz'.choose_spec (hC u σ).1

theorem w380357 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : v407895 D (g / h) = v407895 D g - v407895 D h := by
  unfold v407895
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem w835607 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : v407895 D g⁻¹ = - v407895 D g := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp [v407895]
  · unfold v407895
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp

theorem w044802 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : w403562 D δ g h = - w403562 D δ h g := by
  unfold w403562 symbol
  rw [mul_comm h g]
  ring

theorem w279814 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} {e : Γ}
    (h : w (a + b) ≤ e) : max (w a) e = max (w b) e := by
  have key : ∀ x y : F, w (x + y) ≤ e → w x ≤ max (w y) e := by
    intro x y hxy
    calc w x = w ((x + y) + -y) := by rw [add_neg_cancel_right]
      _ ≤ max (w (x + y)) (w (-y)) := w.map_add _ _
      _ ≤ max (w y) e := by
        rw [Valuation.map_neg]; exact max_le (le_max_of_le_right hxy) (le_max_left _ _)
  have h' : w (b + a) ≤ e := by rwa [add_comm]
  exact le_antisymm (max_le (key a b h) (le_max_right _ _)) (max_le (key b a h') (le_max_right _ _))

theorem w009607 {F : Type} [Field F] (w : Valuation F Γ) {a b : F} {e : Γ}
    (h : w (a - b) ≤ e) : max (w a) e = max (w b) e := by
  have := w279814 w (a := a) (b := -b) (e := e) (by rwa [← sub_eq_add_neg])
  rwa [Valuation.map_neg] at this

theorem w563342 {x y e c : Γ} (hc : c ≠ 0)
    (h : max (c * x) (c * e) = max (c * y) (c * e)) : max x e = max y e := by
  rw [← mul_max, ← mul_max] at h
  exact mul_left_cancel₀ hc h

theorem w465043 {x y e1 e : Γ} (h : max x e1 = max y e1) (he : e1 ≤ e) :
    max x e = max y e := by
  calc max x e = max (max x e1) e := by rw [max_assoc, max_eq_right he]
    _ = max (max y e1) e := by rw [h]
    _ = max y e := by rw [max_assoc, max_eq_right he]

theorem w574131 {x y e : Γ} (f : Γ → Γ) (hf : Monotone f) (h : max x e = max y e) :
    max (f x) (f e) = max (f y) (f e) := by
  rw [← hf.map_max, ← hf.map_max, h]

theorem w000268 (T s e n J J' : Γ) (hn : n ≤ e) (hT : (s * e) ^ 14 ≤ T)
    (w513829 : max J (max (s * e) n) = max J' (max (s * e) n)) :
    max (max ((e * n) ^ 7) T) (max ((s * e) ^ 6 * J ^ 8) (J ^ 14)) =
      max (max ((e * n) ^ 7) T) (max ((s * e) ^ 6 * J' ^ 8) (J' ^ 14)) := by
  set m := max (s * e) n with hm
  have w592499 : m ^ 14 ≤ max ((e * n) ^ 7) T := by
    rcases le_total (s * e) n with h | h
    · rw [hm, max_eq_right h]
      have : n ^ 14 ≤ (e * n) ^ 7 := by
        rw [show n ^ 14 = (n * n) ^ 7 by rw [mul_pow, ← pow_add]]
        exact pow_le_pow_left' (mul_le_mul_left hn n) 7
      exact le_max_of_le_left this
    · rw [hm, max_eq_left h]; exact le_max_of_le_right hT
  have small : ∀ X : Γ, X ≤ m → max ((s * e) ^ 6 * X ^ 8) (X ^ 14) ≤ max ((e * n) ^ 7) T := by
    intro X hX
    have w671154 : s * e ≤ m := le_max_left _ _
    refine max_le (le_trans ?_ w592499) (le_trans (pow_le_pow_left' hX 14) w592499)
    calc (s * e) ^ 6 * X ^ 8 ≤ m ^ 6 * m ^ 8 :=
          mul_le_mul' (pow_le_pow_left' w671154 6) (pow_le_pow_left' hX 8)
      _ = m ^ 14 := by rw [← pow_add]
  by_cases w812727 : J ≤ m
  · by_cases w245597 : J' ≤ m
    · rw [max_eq_left (small J w812727), max_eq_left (small J' w245597)]
    · exfalso
      rw [max_eq_right w812727, max_eq_left (le_of_lt (not_le.mp w245597))] at w513829
      exact w245597 (le_of_eq w513829.symm)
  · have hlt := not_le.mp w812727
    rw [max_eq_left hlt.le] at w513829
    have : J' = J := by
      by_cases h' : J' ≤ m
      · rw [max_eq_right h'] at w513829; exact absurd w513829 (ne_of_gt hlt)
      · rw [max_eq_left (not_le.mp h').le] at w513829; exact w513829.symm
    rw [this]

theorem w158888 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (h2 : (2 : F) ≠ 0) {a b c d : F}
    {N : Γ} (hs : a + b + c + d = 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (w984532 : w a ≤ N) (w285842 : w b ≤ N) (w291209 : w c ≤ N) (w070265 : w d ≤ N) :
    w (b * w403562 D δ (b / d) (c / d) + a * w403562 D δ (a / d) (c / d)) ≤ N * w (v407895 D (c / d)) := by
  have e0 : a = a / d * d := (div_mul_cancel₀ a hd).symm
  have e1 : b = b / d * d := (div_mul_cancel₀ b hd).symm
  have e2 : c = c / d * d := (div_mul_cancel₀ c hd).symm
  generalize a / d = w253539 at e0 ⊢
  generalize b / d = w223984 at e1 ⊢
  generalize c / d = r at e2 ⊢
  subst e0 e1 e2
  have hy0 : w253539 ≠ 0 := left_ne_zero_of_mul ha
  have hy1 : w223984 ≠ 0 := left_ne_zero_of_mul hb
  have hr : r ≠ 0 := left_ne_zero_of_mul hc
  have hsum : w253539 + w223984 + r = -1 := by
    have : (w253539 + w223984 + r + 1) * d = 0 := by linear_combination hs
    rcases mul_eq_zero.mp this with h | h
    · linear_combination h
    · exact absurd h hd
  have hD0 : D w253539 + D w223984 + D r = 0 := by
    have := congrArg D hsum
    simpa [map_add] using this
  have hD1 : D w223984 = - D w253539 - D r := by linear_combination hD0
  have w759487 : w223984 * d * w403562 D δ w223984 r + w253539 * d * w403562 D δ w253539 r =
      d * ((δ w253539 + δ w223984 + δ r) / 2) * v407895 D r := by
    unfold w403562 symbol v407895
    rw [hD1]
    field_simp
    ring
  rw [w759487]
  have w522544 : δ 0 = 0 := by
    have := hap.mul 0 0
    simpa using this
  have hδ1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at this
    rwa [show δ 1 - δ 1 - δ 1 = - δ 1 by ring, Valuation.map_neg] at this
  have w728815 : w (δ (-1)) ≤ w 2 := by
    have := hap.add 1 (-1)
    simp only [add_neg_cancel, w522544, map_one, Valuation.map_neg, max_self, mul_one] at this
    have h' : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [h']
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ hδ1)
    rwa [Valuation.map_neg]
  set M' : Γ := max (max 1 (w w253539)) (max (w w223984) (w r)) with hM'
  have hE : w (δ w253539 + δ w223984 + δ r) ≤ w 2 * M' := by
    have eq : δ w253539 + δ w223984 + δ r = δ (-1) - (δ (w253539 + w223984) - δ w253539 - δ w223984)
        - (δ (w253539 + w223984 + r) - δ (w253539 + w223984) - δ r) := by rw [hsum]; ring
    rw [eq]
    have a1 : w (δ (-1)) ≤ w 2 * M' :=
      le_trans w728815 (le_mul_of_one_le_right' (le_trans (le_max_left _ _) (le_max_left _ _)))
    have a2 : w (δ (w253539 + w223984) - δ w253539 - δ w223984) ≤ w 2 * M' := by
      refine le_trans (hap.add w253539 w223984) (mul_le_mul_right ?_ _)
      exact max_le (le_trans (le_max_right _ _) (le_max_left _ _))
        (le_trans (le_max_left _ _) (le_max_right _ _))
    have a3 : w (δ (w253539 + w223984 + r) - δ (w253539 + w223984) - δ r) ≤ w 2 * M' := by
      refine le_trans (hap.add (w253539 + w223984) r) (mul_le_mul_right ?_ _)
      refine max_le (le_trans (w.map_add _ _) (max_le ?_ ?_))
        (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact le_trans (le_max_right _ _) (le_max_left _ _)
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_sub _ _ _) (max_le a1 a2)) a3)
  have w503105 : (0 : Γ) < w 2 := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr h2
  have w238992 : w ((δ w253539 + δ w223984 + δ r) / 2) ≤ M' := by
    rw [Valuation.map_div, div_le_iff₀ w503105, mul_comm]; exact hE
  have w944241 : w d * M' ≤ N := by
    rw [hM', mul_max, mul_max, mul_max, mul_one]
    refine max_le (max_le w070265 ?_) (max_le ?_ ?_)
    · rw [← map_mul, mul_comm]; exact w984532
    · rw [← map_mul, mul_comm]; exact w285842
    · rw [← map_mul, mul_comm]; exact w291209
  rw [map_mul, map_mul]
  exact mul_le_mul_left (le_trans (mul_le_mul_right w238992 _) w944241) _

theorem w366943 (x y : Γ) : (max x y) ^ 7 = max (x ^ 7) (y ^ 7) :=
  (show Monotone (fun z : Γ => z ^ 7) from fun _ _ h => pow_le_pow_left' h 7).map_max

theorem w268462 (N a1 a2 w191182 w505962 w515333 w843415 w955852 w419661 : Γ) (hN : 0 < N) (h1 : a1 < N)
    (h2 : a2 ≤ N) (ha : N * w505962 ≤ max (a1 * w843415) (N * w419661)) (hb : w843415 ≤ max w191182 w505962)
    (hc : N * w955852 ≤ max (N * w191182) (a2 * w843415)) (hd : N * w515333 ≤ max (a1 * w955852) (a2 * w419661)) :
    let n := max (N * a1 * w191182 ^ 7) (a2 * N * w419661 ^ 7)
    N * a2 * w505962 ^ 7 ≤ n ∧ a1 * a2 * w843415 ^ 7 ≤ n ∧ a1 * N * w955852 ^ 7 ≤ n ∧ N * N * w515333 ^ 7 ≤ n := by
  intro n
  have w579747 : 0 < N ^ 6 := pow_pos hN 6
  have w306891 : a1 ^ 6 < N ^ 6 := pow_lt_pow_left₀ h1 zero_le (by norm_num)
  have w492433 : a2 ^ 6 ≤ N ^ 6 := pow_le_pow_left' h2 6
  have w537118 : N ^ 6 * (N * a2 * w505962 ^ 7) ≤
      max (a1 ^ 6 * (a1 * a2 * w843415 ^ 7)) (N ^ 6 * (a2 * N * w419661 ^ 7)) := by
    calc N ^ 6 * (N * a2 * w505962 ^ 7) = a2 * (N * w505962) ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ a2 * (max (a1 * w843415) (N * w419661)) ^ 7 := mul_le_mul_right (pow_le_pow_left' ha 7) a2
      _ = max (a1 ^ 6 * (a1 * a2 * w843415 ^ 7)) (N ^ 6 * (a2 * N * w419661 ^ 7)) := by
          rw [w366943, mul_max]
          congr 1 <;> (simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have w582664 : N * (a1 * a2 * w843415 ^ 7) ≤ max (a2 * (N * a1 * w191182 ^ 7)) (a1 * (N * a2 * w505962 ^ 7)) := by
    calc N * (a1 * a2 * w843415 ^ 7) ≤ N * (a1 * a2 * (max w191182 w505962) ^ 7) :=
          mul_le_mul_right (mul_le_mul_right (pow_le_pow_left' hb 7) _) _
      _ = max (a2 * (N * a1 * w191182 ^ 7)) (a1 * (N * a2 * w505962 ^ 7)) := by
          rw [w366943, mul_max, mul_max]
          congr 1 <;> ac_rfl
  have sc : N ^ 6 * (a1 * N * w955852 ^ 7) ≤
      max (N ^ 6 * (N * a1 * w191182 ^ 7)) (a2 ^ 6 * (a1 * a2 * w843415 ^ 7)) := by
    calc N ^ 6 * (a1 * N * w955852 ^ 7) = a1 * (N * w955852) ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ a1 * (max (N * w191182) (a2 * w843415)) ^ 7 := mul_le_mul_right (pow_le_pow_left' hc 7) a1
      _ = max (N ^ 6 * (N * a1 * w191182 ^ 7)) (a2 ^ 6 * (a1 * a2 * w843415 ^ 7)) := by
          rw [w366943, mul_max]
          congr 1 <;> (simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have sd : N ^ 6 * (N * N * w515333 ^ 7) ≤
      max (a1 ^ 6 * (a1 * N * w955852 ^ 7)) (a2 ^ 6 * (a2 * N * w419661 ^ 7)) := by
    calc N ^ 6 * (N * N * w515333 ^ 7) = N * (N * w515333) ^ 7 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ N * (max (a1 * w955852) (a2 * w419661)) ^ 7 := mul_le_mul_right (pow_le_pow_left' hd 7) N
      _ = max (a1 ^ 6 * (a1 * N * w955852 ^ 7)) (a2 ^ 6 * (a2 * N * w419661 ^ 7)) := by
          rw [w366943, mul_max]
          congr 1 <;> (simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have hn1 : N * a1 * w191182 ^ 7 ≤ n := le_max_left _ _
  have hn2 : a2 * N * w419661 ^ 7 ≤ n := le_max_right _ _
  have hX : max (N * a2 * w505962 ^ 7) (a1 * a2 * w843415 ^ 7) ≤ n := by
    by_contra hc'
    have hlt := not_le.mp hc'
    have hpos : 0 < max (N * a2 * w505962 ^ 7) (a1 * a2 * w843415 ^ 7) := lt_of_le_of_lt zero_le hlt
    rcases le_total (a1 * a2 * w843415 ^ 7) (N * a2 * w505962 ^ 7) with h | h
    · rw [max_eq_left h] at hlt hpos
      have e1 : a1 ^ 6 * (a1 * a2 * w843415 ^ 7) < N ^ 6 * (N * a2 * w505962 ^ 7) :=
        lt_of_le_of_lt (mul_le_mul_right h _) (mul_lt_mul_of_pos_right w306891 hpos)
      have e2 : N ^ 6 * (a2 * N * w419661 ^ 7) < N ^ 6 * (N * a2 * w505962 ^ 7) :=
        mul_lt_mul_of_pos_left (lt_of_le_of_lt hn2 hlt) w579747
      exact absurd w537118 (not_le.mpr (max_lt e1 e2))
    · rw [max_eq_right h] at hlt hpos
      have e1 : a2 * (N * a1 * w191182 ^ 7) < N * (a1 * a2 * w843415 ^ 7) :=
        lt_of_le_of_lt (mul_le_mul' h2 hn1) (mul_lt_mul_of_pos_left hlt hN)
      have e2 : a1 * (N * a2 * w505962 ^ 7) < N * (a1 * a2 * w843415 ^ 7) :=
        lt_of_le_of_lt (mul_le_mul_right h _) (mul_lt_mul_of_pos_right h1 hpos)
      exact absurd w582664 (not_le.mpr (max_lt e1 e2))
  have w165832 := le_trans (le_max_left _ _) hX
  have w236228 := le_trans (le_max_right _ _) hX
  have w793506 : a1 * N * w955852 ^ 7 ≤ n := by
    refine not_lt.mp fun h => absurd sc (not_le.mpr (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_mul_right hn1 _) (mul_lt_mul_of_pos_left h w579747)
    · exact lt_of_le_of_lt (mul_le_mul' w492433 w236228) (mul_lt_mul_of_pos_left h w579747)
  have w171049 : N * N * w515333 ^ 7 ≤ n := by
    refine not_lt.mp fun h => absurd sd (not_le.mpr (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_mul' w306891.le w793506) (mul_lt_mul_of_pos_left h w579747)
    · exact lt_of_le_of_lt (mul_le_mul' w492433 hn2) (mul_lt_mul_of_pos_left h w579747)
  exact ⟨w165832, w236228, w793506, w171049⟩

theorem w367450 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem w612517 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ n746359 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem w249387 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ∃ i, w (u i) = n746359 w u := by
  obtain ⟨i, -, h⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  exact ⟨i, h.symm⟩

theorem w031056 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    pp D w u i j = w (u i) * w (u j) * w (v407895 D (u i / u j)) ^ 7 / n746359 w u ^ 2 := by
  unfold pp; rw [map_mul, map_mul, map_pow]

theorem w984966 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (g h : F) : w (v407895 D (h / g)) = w (v407895 D (g / h)) := by
  rw [← inv_div g h, w835607, Valuation.map_neg]

theorem w020997 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u j i = pp D w u i j := by
  rw [w031056, w031056, w984966 D w (u i) (u j), mul_comm (w (u j))]

theorem w167931 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (w713276 : ∀ i, u i ≠ 0) (i : Fin 4) : pp D w u i i = 0 := by
  rw [w031056, div_self (w713276 i)]
  simp [v407895]

theorem w491615 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) : pp D w u i j ≤ f670928 D w u :=
  Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))

theorem w072252 {F : Type} [Field F] (w : Valuation F Γ) {x y z t : F}
    (h : x + y + z + t = 0) : w x ≤ max (w y) (max (w z) (w t)) := by
  have : x = -(y + (z + t)) := by linear_combination h
  rw [this, Valuation.map_neg]
  exact le_trans (w.map_add _ _) (max_le_max le_rfl (w.map_add _ _))

theorem w658697 {F : Type} [Field F] (w : Valuation F Γ) {a b c d : F}
    (hs : a + b + c + d = 0) (hb : w b < w a) (hc : w c < w a) (hd : w d < w a) : False :=
  absurd (w072252 w hs) (not_le.mpr (max_lt hb (max_lt hc hd)))

theorem w159609 {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w (a + b) < w a) : w a = w b := by
  by_contra w713276
  rcases lt_or_gt_of_ne w713276 with h' | h'
  · rw [Valuation.map_add_eq_of_lt_right w h'] at h
    exact absurd h (not_lt.mpr h'.le)
  · rw [Valuation.map_add_eq_of_lt_left w h'] at h
    exact lt_irrefl _ h

theorem w896173 {F : Type} [Field F] (w : Valuation F Γ) {a b : F}
    (h : w b ≤ w (a + b)) : max (w a) (w b) ≤ w (a + b) := by
  refine max_le ?_ h
  by_contra h'
  have hlt := not_le.mp h'
  have := w159609 w hlt
  rw [this] at hlt
  exact absurd h (not_le.mpr hlt)

theorem w650688 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hs : u 0 + u 1 + u 2 + u 3 = 0) (w713276 : ∀ i, u i ≠ 0) (b : Fin 4) :
    u 0 * v407895 D (u 0 / u b) + u 1 * v407895 D (u 1 / u b) + u 2 * v407895 D (u 2 / u b) +
      u 3 * v407895 D (u 3 / u b) = 0 := by
  have hDs : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    have := congrArg D hs; simpa [map_add] using this
  have key : ∀ i, u i * v407895 D (u i / u b) = D (u i) - u i * (D (u b) / u b) := by
    intro i
    rw [w380357 D (w713276 i) (w713276 b)]
    unfold v407895
    rw [mul_sub, mul_div_cancel₀ _ (w713276 i)]
  rw [key, key, key, key]
  linear_combination hDs - (D (u b) / u b) * hs

theorem w074193 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (w573381 : w897359 D v) (hn : o153732 D w v < f670928 D w v)
    (h0 : w (v 0) = n746359 w v) (h3 : w (v 3) = n746359 w v) (h1 : w (v 1) < n746359 w v)
    (h2 : w (v 2) < n746359 w v) : False := by
  have w713276 := w573381.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := w573381.eq; rwa [Fin.sum_univ_four] at this
  set N := n746359 w v with w070265
  have hN : 0 < N := by rw [← h0]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (w713276 0))
  have w012489 : ∀ i, w (v407895 D (v i / v i)) = 0 := by
    intro i; rw [div_self (w713276 i)]; simp [v407895]
  have w965897 : ∀ i j, w (v i * v407895 D (v i / v j)) = w (v i) * w (v407895 D (v i / v j)) :=
    fun i j => map_mul _ _ _
  have ia : N * w (v407895 D (v 0 / v 2)) ≤
      max (w (v 1) * w (v407895 D (v 1 / v 2))) (N * w (v407895 D (v 2 / v 3))) := by
    have := w072252 w (w650688 D v hs w713276 2)
    rw [w965897, w965897, w965897, w965897, w012489, mul_zero, h0, h3, w984966 D w (v 2) (v 3),
      max_eq_right zero_le] at this
    exact this
  have ib : w (v407895 D (v 1 / v 2)) ≤ max (w (v407895 D (v 0 / v 1))) (w (v407895 D (v 0 / v 2))) := by
    have e : v407895 D (v 1 / v 2) = v407895 D (v 1 / v 0) + v407895 D (v 0 / v 2) := by
      rw [w380357 D (w713276 1) (w713276 2), w380357 D (w713276 1) (w713276 0),
        w380357 D (w713276 0) (w713276 2)]; ring
    rw [e, ← w984966 D w (v 0) (v 1)]
    exact w.map_add _ _
  have w912599 : N * w (v407895 D (v 1 / v 3)) ≤
      max (N * w (v407895 D (v 0 / v 1))) (w (v 2) * w (v407895 D (v 1 / v 2))) := by
    have hb1 := w650688 D v hs w713276 1
    have := w072252 w (x := v 3 * v407895 D (v 3 / v 1)) (y := v 0 * v407895 D (v 0 / v 1))
      (z := v 2 * v407895 D (v 2 / v 1)) (t := v 1 * v407895 D (v 1 / v 1)) (by linear_combination hb1)
    rw [w965897, w965897, w965897, w965897, w012489, mul_zero, h0, h3, w984966 D w (v 1) (v 3),
      w984966 D w (v 1) (v 2), max_eq_left zero_le] at this
    exact this
  have id : N * w (v407895 D (v 0 / v 3)) ≤
      max (w (v 1) * w (v407895 D (v 1 / v 3))) (w (v 2) * w (v407895 D (v 2 / v 3))) := by
    have := w072252 w (w650688 D v hs w713276 3)
    rw [w965897, w965897, w965897, w965897, w012489, mul_zero, h0, max_eq_left zero_le] at this
    exact this
  obtain ⟨w165832, w236228, w793506, w171049⟩ := w268462 N (w (v 1)) (w (v 2)) _ _ _ _ _ _ hN h1 h2.le
    ia ib w912599 id
  have hnn : o153732 D w v = max (N * w (v 1) * w (v407895 D (v 0 / v 1)) ^ 7 / N ^ 2)
      (w (v 2) * N * w (v407895 D (v 2 / v 3)) ^ 7 / N ^ 2) := by
    unfold o153732; rw [w031056, w031056, h0, h3]
  have hN2 : (0 : Γ) < N ^ 2 := pow_pos hN 2
  have key : ∀ Q : Γ, Q ≤ max (N * w (v 1) * w (v407895 D (v 0 / v 1)) ^ 7)
      (w (v 2) * N * w (v407895 D (v 2 / v 3)) ^ 7) → Q / N ^ 2 ≤ o153732 D w v := by
    intro Q hQ
    rw [hnn]
    rcases le_max_iff.mp hQ with h | h
    · exact le_max_of_le_left ((div_le_div_iff_of_pos_right hN2).mpr h)
    · exact le_max_of_le_right ((div_le_div_iff_of_pos_right hN2).mpr h)
  have w248954 : pp D w v 0 1 ≤ o153732 D w v := le_max_left _ _
  have w959590 : pp D w v 2 3 ≤ o153732 D w v := le_max_right _ _
  have w308836 : pp D w v 0 2 ≤ o153732 D w v := by rw [w031056, h0]; exact key _ w165832
  have w967918 : pp D w v 1 2 ≤ o153732 D w v := by rw [w031056]; exact key _ w236228
  have w210787 : pp D w v 1 3 ≤ o153732 D w v := by rw [w031056, h3]; exact key _ w793506
  have w061671 : pp D w v 0 3 ≤ o153732 D w v := by rw [w031056, h0, h3]; exact key _ w171049
  have w419095 : ∀ i j, pp D w v i j ≤ o153732 D w v → pp D w v j i ≤ o153732 D w v := by
    intro i j h; rw [w020997]; exact h
  have dg : ∀ i, pp D w v i i ≤ o153732 D w v := by
    intro i; rw [w167931 D w v w713276]; exact zero_le
  have w751485 : ∀ i j, pp D w v i j ≤ o153732 D w v := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact dg _ | exact w248954 | exact w308836 | exact w061671 | exact w967918 | exact w210787 | exact w959590
      | exact w419095 _ _ w248954 | exact w419095 _ _ w308836 | exact w419095 _ _ w061671 | exact w419095 _ _ w967918
      | exact w419095 _ _ w210787 | exact w419095 _ _ w959590
  have hep : f670928 D w v ≤ o153732 D w v := Finset.sup_le fun c _ => w751485 c.1 c.2
  exact absurd hn (not_lt.mpr hep)

theorem w948766 (x y p q o N : Γ) (hN : N ≠ 0) :
    x * y * (p * q) * o ^ 7 / N ^ 4 = (x * y / N ^ 2) * (p * q * o ^ 7 / N ^ 2) := by
  rw [div_mul_div_comm, div_eq_div_iff (pow_ne_zero _ hN)
    (mul_ne_zero (pow_ne_zero _ hN) (pow_ne_zero _ hN))]
  simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem w864814 (x y p q o N : Γ) (hN : 0 < N) (hx : x ≤ N) (hy : y ≤ N) :
    x * y * (p * q) * o ^ 7 / N ^ 4 ≤ p * q * o ^ 7 / N ^ 2 := by
  rw [w948766 x y p q o N hN.ne']
  refine mul_le_of_le_one_left' ((div_le_one₀ (pow_pos hN 2)).mpr ?_)
  rw [sq]; exact mul_le_mul' hx hy

theorem w382278 (x y p q o N : Γ) (hN : 0 < N) (hy : y ≤ N) :
    x * y * (p * q) * o ^ 7 / N ^ 4 ≤ x / N * (p * q * o ^ 7 / N ^ 2) := by
  rw [w948766 x y p q o N hN.ne']
  refine mul_le_mul_left ?_ _
  rw [sq, ← div_mul_div_comm]
  exact mul_le_of_le_one_right' ((div_le_one₀ hN).mpr hy)

theorem w846320 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) :
    w648164 D w δ u = w (∏ i, u i) * w (w403562 D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 / n746359 w u ^ 4 := by
  unfold w648164; rw [map_mul, map_pow]

theorem w922663 {F : Type} [Field F] (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u

theorem w069368 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [w367450]; rfl

theorem w735090 (f : Γ → Γ) (hf : Monotone f) {a b c : Γ} (ha : f a ≤ c) (hb : f b ≤ c) :
    f (max a b) ≤ c := by
  rw [hf.map_max]; exact max_le ha hb

theorem w408029 {F : Type} (u : Fin 4 → F) :
    w023256 u = u ∘ ((Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4))) := by
  funext i; fin_cases i <;> rfl

theorem w777729 {F : Type} (u : Fin 4 → F) :
    w023256 (u ∘ Equiv.swap 0 1) =
      u ∘ ((Equiv.swap 0 1 * (Equiv.swap 0 2 * Equiv.swap 1 3) : Equiv.Perm (Fin 4))) := by
  funext i; fin_cases i <;> rfl

theorem w578642 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (w573381 : w897359 D v)
    (hap : v090508 2 w δ) (h2 : (2 : F) ≠ 0) (hn : o153732 D w v < f670928 D w v)
    (hN : ¬ w623087 D w v) (hN' : ¬ w623087 D w (v ∘ Equiv.swap 0 1)) (h0 : w (v 0) = n746359 w v)
    (hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      w (w403562 D δ (a / c) (b / c) - w403562 D δ (b / a) (c / a)) ≤
        max (w (v407895 D (a / b))) (max (w (v407895 D (b / c))) (w (v407895 D (c / a))))) :
    max (w541482 D w δ (v ∘ Equiv.swap 0 1)) (max (v081207 w v * f670928 D w v) (o153732 D w v)) =
      max (w541482 D w δ v) (max (v081207 w v * f670928 D w v) (o153732 D w v)) := by
  have w713276 := w573381.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := w573381.eq; rwa [Fin.sum_univ_four] at this
  set N := n746359 w v with w070265
  have w595136 : 0 < N := by
    rw [← h0]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (w713276 0))
  have hle : ∀ i, w (v i) ≤ N := fun i => w612517 w v i
  set P := w (∏ i, v i) with w513159
  have hP : P = w (v 0) * w (v 1) * w (v 2) * w (v 3) := by
    rw [w513159, Fin.prod_univ_four, map_mul, map_mul, map_mul]
  set m := max (v081207 w v * f670928 D w v) (o153732 D w v) with hm
  have hf : Monotone (fun x : Γ => P * x ^ 7 / N ^ 4) := fun x y h =>
    (div_le_div_iff_of_pos_right (pow_pos w595136 4)).mpr (mul_le_mul_right (pow_le_pow_left' h 7) P)
  have w173450 : w541482 D w δ v = P * w (w403562 D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 := by
    unfold w541482; rw [if_neg hN, if_pos h0, w846320]
  have w785542 : o153732 D w v ≤ m := le_max_right _ _
  have hpp : ∀ i j, pp D w v i j = w (v i) * w (v j) * w (v407895 D (v i / v j)) ^ 7 / N ^ 2 :=
    fun i j => w031056 D w v i j
  by_cases h1 : w (v 1) = N
  · have hjs : w541482 D w δ (v ∘ Equiv.swap 0 1) =
        P * w (w403562 D δ (v 0 / v 3) (v 2 / v 3)) ^ 7 / N ^ 4 := by
      unfold w541482
      rw [if_neg hN', if_pos (by rw [w367450]; exact h1), w846320,
        w922663, w367450]
      rfl
    have k := w158888 D w δ hap h2 (a := v 0) (b := v 1) (c := v 2) (d := v 3) (N := N)
      hs (w713276 0) (w713276 1) (w713276 2) (w713276 3) (hle 0) (hle 1) (hle 2) (hle 3)
    have e1 := w279814 w k
    rw [map_mul, map_mul, h1, h0] at e1
    have w694113 := w574131 _ hf (w563342 w595136.ne' e1)
    have hb : P * w (v407895 D (v 2 / v 3)) ^ 7 / N ^ 4 ≤ m := by
      have hPa : P = w (v 0) * w (v 1) * (w (v 2) * w (v 3)) := by rw [hP]; ac_rfl
      rw [hPa]
      refine le_trans (w864814 _ _ _ _ _ _ w595136 (hle 0) (hle 1)) (le_trans ?_ w785542)
      rw [← hpp]; unfold o153732; exact le_max_right _ _
    rw [hjs, w173450]
    exact (w465043 w694113 hb).symm
  · have w860464 : w (v 1) < N := lt_of_le_of_ne (hle 1) h1
    have hjs : w541482 D w δ (v ∘ Equiv.swap 0 1) =
        P * w (w403562 D δ (v 3 / v 0) (v 1 / v 0)) ^ 7 / N ^ 4 := by
      unfold w541482
      rw [if_neg hN', if_neg (by rw [w367450]; exact h1), w777729,
        w846320, w922663, w367450]
      rfl
    by_cases h2' : w (v 2) = N
    · have w890153 : v081207 w v = 1 := by
        unfold v081207
        rw [← w070265, show max (w (v 0)) (w (v 1)) = N by rw [h0]; exact max_eq_left (hle 1),
          show max (w (v 2)) (w (v 3)) = N by rw [h2']; exact max_eq_left (hle 3), min_self,
          div_self w595136.ne']
      have w875482 : f670928 D w v ≤ m := by rw [hm, w890153, one_mul]; exact le_max_left _ _
      have k := w158888 D w δ hap h2 (a := v 2) (b := v 0) (c := v 1) (d := v 3) (N := N)
        (by linear_combination hs) (w713276 2) (w713276 0) (w713276 1) (w713276 3) (hle 2) (hle 0) (hle 1) (hle 3)
      rw [w044802 D δ (v 2 / v 3) (v 1 / v 3)] at k
      have e1 := w279814 w k
      rw [map_mul, map_mul, Valuation.map_neg, h0, h2'] at e1
      have eA := w563342 w595136.ne' e1
      have w396367 := hD (v 0) (v 1) (v 3) (w713276 0) (w713276 1) (w713276 3)
      rw [w044802 D δ (v 1 / v 0) (v 3 / v 0)] at w396367
      have eB := w009607 w w396367
      rw [Valuation.map_neg] at eB
      have w164545 := (w465043 eA (le_max_left _ (max (w (v407895 D (v 0 / v 1)))
        (max (w (v407895 D (v 1 / v 3))) (w (v407895 D (v 3 / v 0))))))).symm.trans
        (w465043 eB (le_max_right (w (v407895 D (v 1 / v 3))) _))
      have w694113 := w574131 _ hf w164545
      have w603971 : P * w (v407895 D (v 1 / v 3)) ^ 7 / N ^ 4 ≤ m := by
        have hPa : P = w (v 0) * w (v 2) * (w (v 1) * w (v 3)) := by rw [hP]; ac_rfl
        rw [hPa]
        refine le_trans (w864814 _ _ _ _ _ _ w595136 (hle 0) (hle 2)) (le_trans ?_ w875482)
        rw [← hpp]; exact w491615 D w v 1 3
      have w416749 : P * w (v407895 D (v 0 / v 1)) ^ 7 / N ^ 4 ≤ m := by
        have hPa : P = w (v 2) * w (v 3) * (w (v 0) * w (v 1)) := by rw [hP]; ac_rfl
        rw [hPa]
        refine le_trans (w864814 _ _ _ _ _ _ w595136 (hle 2) (hle 3)) (le_trans ?_ w875482)
        rw [← hpp]; exact w491615 D w v 0 1
      have w831409 : P * w (v407895 D (v 3 / v 0)) ^ 7 / N ^ 4 ≤ m := by
        have hPa : P = w (v 1) * w (v 2) * (w (v 3) * w (v 0)) := by rw [hP]; ac_rfl
        rw [hPa]
        refine le_trans (w864814 _ _ _ _ _ _ w595136 (hle 1) (hle 2)) (le_trans ?_ w875482)
        rw [← hpp]; exact w491615 D w v 3 0
      have hb := w735090 _ hf w603971 (w735090 _ hf w416749 (w735090 _ hf w603971 w831409))
      rw [hjs, w173450]
      exact (w465043 w694113 hb).symm
    · have w155332 : w (v 2) < N := lt_of_le_of_ne (hle 2) h2'
      have h3 : w (v 3) = N := by
        by_contra h3
        exact w658697 w hs (by rw [h0]; exact w860464) (by rw [h0]; exact w155332)
          (by rw [h0]; exact lt_of_le_of_ne (hle 3) h3)
      exact (w074193 D w v w573381 hn h0 h3 w860464 w155332).elim

theorem w350128 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (w573381 : w897359 D v)
    (hN : ¬ w623087 D w v) (hN' : ¬ w623087 D w (v ∘ Equiv.swap 0 1)) (h0 : w (v 0) < n746359 w v)
    (h1 : w (v 1) < n746359 w v)
    (hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      w (w403562 D δ (a / c) (b / c) - w403562 D δ (b / a) (c / a)) ≤
        max (w (v407895 D (a / b))) (max (w (v407895 D (b / c))) (w (v407895 D (c / a))))) :
    max (w541482 D w δ (v ∘ Equiv.swap 0 1)) (max (v081207 w v * f670928 D w v) (o153732 D w v)) =
      max (w541482 D w δ v) (max (v081207 w v * f670928 D w v) (o153732 D w v)) := by
  have w713276 := w573381.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := w573381.eq; rwa [Fin.sum_univ_four] at this
  set N := n746359 w v with w070265
  have w595136 : 0 < N := lt_of_le_of_lt zero_le (lt_of_le_of_lt' h0.le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (w713276 0))))
  have hle : ∀ i, w (v i) ≤ N := fun i => w612517 w v i
  have h23 : w (v 2) = N ∧ w (v 3) = N := by
    obtain ⟨i, hi⟩ := w249387 w v
    fin_cases i
    · exact absurd hi (ne_of_lt h0)
    · exact absurd hi (ne_of_lt h1)
    · have hi' : w (v 2) = N := hi
      refine ⟨hi', ?_⟩
      by_contra h3
      exact w658697 w (a := v 2) (b := v 0) (c := v 1) (d := v 3)
        (by linear_combination hs) (by rw [hi']; exact h0) (by rw [hi']; exact h1)
        (by rw [hi']; exact lt_of_le_of_ne (hle 3) h3)
    · have hi' : w (v 3) = N := hi
      refine ⟨?_, hi'⟩
      by_contra h2
      exact w658697 w (a := v 3) (b := v 0) (c := v 1) (d := v 2)
        (by linear_combination hs) (by rw [hi']; exact h0) (by rw [hi']; exact h1)
        (by rw [hi']; exact lt_of_le_of_ne (hle 2) h2)
  obtain ⟨h2, h3⟩ := h23
  set P := w (∏ i, v i) with w513159
  have hP : P = w (v 0) * w (v 1) * w (v 2) * w (v 3) := by
    rw [w513159, Fin.prod_univ_four, map_mul, map_mul, map_mul]
  set m := max (v081207 w v * f670928 D w v) (o153732 D w v) with hm
  have hf : Monotone (fun x : Γ => P * x ^ 7 / N ^ 4) := fun x y h =>
    (div_le_div_iff_of_pos_right (pow_pos w595136 4)).mpr (mul_le_mul_right (pow_le_pow_left' h 7) P)
  have hpp : ∀ i j, pp D w v i j = w (v i) * w (v j) * w (v407895 D (v i / v j)) ^ 7 / N ^ 2 :=
    fun i j => w031056 D w v i j
  have w173450 : w541482 D w δ v = P * w (w403562 D δ (v 3 / v 1) (v 0 / v 1)) ^ 7 / N ^ 4 := by
    unfold w541482
    rw [if_neg hN, if_neg h0.ne, w408029, w846320, w922663,
      w367450]
    rfl
  have hjs : w541482 D w δ (v ∘ Equiv.swap 0 1) =
      P * w (w403562 D δ (v 3 / v 0) (v 1 / v 0)) ^ 7 / N ^ 4 := by
    unfold w541482
    rw [if_neg hN', if_neg (by rw [w367450]; exact h1.ne), w777729,
      w846320, w922663, w367450]
    rfl
  have w890153 : v081207 w v = max (w (v 0)) (w (v 1)) / N := by
    unfold v081207
    rw [← w070265, show max (w (v 2)) (w (v 3)) = N by rw [h2, h3, max_self],
      min_eq_left (max_le (hle 0) (hle 1))]
  have d1 := hD (v 3) (v 0) (v 1) (w713276 3) (w713276 0) (w713276 1)
  have d2 := hD (v 0) (v 1) (v 3) (w713276 0) (w713276 1) (w713276 3)
  rw [w044802 D δ (v 1 / v 0) (v 3 / v 0)] at d2
  have eA := w009607 w d1
  have eB := w009607 w d2
  rw [Valuation.map_neg] at eB
  have w164545 := (w465043 eA (le_max_left _ (max (w (v407895 D (v 0 / v 1)))
    (max (w (v407895 D (v 1 / v 3))) (w (v407895 D (v 3 / v 0))))))).trans
    (w465043 eB (le_max_right (max (w (v407895 D (v 3 / v 0)))
      (max (w (v407895 D (v 0 / v 1))) (w (v407895 D (v 1 / v 3))))) _))
  have w694113 := w574131 _ hf w164545
  have w831409 : P * w (v407895 D (v 3 / v 0)) ^ 7 / N ^ 4 ≤ m := by
    have hPa : P = w (v 1) * w (v 2) * (w (v 3) * w (v 0)) := by rw [hP]; ac_rfl
    rw [hPa]
    refine le_trans (w382278 _ _ _ _ _ _ w595136 (hle 2)) (le_trans ?_ (le_max_left _ _))
    rw [← hpp, w890153]
    exact mul_le_mul' ((div_le_div_iff_of_pos_right w595136).mpr (le_max_right _ _))
      (w491615 D w v 3 0)
  have w603971 : P * w (v407895 D (v 1 / v 3)) ^ 7 / N ^ 4 ≤ m := by
    have hPa : P = w (v 0) * w (v 2) * (w (v 1) * w (v 3)) := by rw [hP]; ac_rfl
    rw [hPa]
    refine le_trans (w382278 _ _ _ _ _ _ w595136 (hle 2)) (le_trans ?_ (le_max_left _ _))
    rw [← hpp, w890153]
    exact mul_le_mul' ((div_le_div_iff_of_pos_right w595136).mpr (le_max_left _ _))
      (w491615 D w v 1 3)
  have w416749 : P * w (v407895 D (v 0 / v 1)) ^ 7 / N ^ 4 ≤ m := by
    have hPa : P = w (v 2) * w (v 3) * (w (v 0) * w (v 1)) := by rw [hP]; ac_rfl
    rw [hPa]
    refine le_trans (w864814 _ _ _ _ _ _ w595136 (hle 2) (hle 3))
      (le_trans ?_ (le_max_right _ _))
    rw [← hpp]; unfold o153732; exact le_max_left _ _
  have hb := w735090 _ hf (w735090 _ hf w831409 (w735090 _ hf w416749 w603971))
    (w735090 _ hf w416749 (w735090 _ hf w603971 w831409))
  rw [hjs, w173450]
  exact (w465043 w694113 hb).symm

theorem w581244 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : w851393) (w573381 : w897359 D v)
    (hw : w 2 < 1) (hap : v090508 2 w δ) (hfr : w702175 w δ q) (hn : o153732 D w v < f670928 D w v)
    (hN : ¬ w623087 D w v) : w450672 D w δ (v ∘ Equiv.swap 0 1) = w450672 D w δ v := by
  have w713276 := w573381.ne
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := w573381.eq; rwa [Fin.sum_univ_four] at this
  have h2 : (2 : F) ≠ 0 := by
    have e : (algebraMap K F) 2 = 2 := map_ofNat _ 2
    rw [← e]; exact (map_ne_zero_iff _ (algebraMap K F).injective).mpr two_ne_zero
  have hD : ∀ a b c : F, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      w (w403562 D δ (a / c) (b / c) - w403562 D δ (b / a) (c / a)) ≤
        max (w (v407895 D (a / b))) (max (w (v407895 D (b / c))) (w (v407895 D (c / a)))) :=
    fun a b c ha hb hc => w468269 D w δ hw hap a b c ha hb hc
  have w595136 : 0 < n746359 w v := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (w713276 0)))
    (w612517 w v 0)
  have hnA : n746359 w (v ∘ Equiv.swap 0 1) = n746359 w v := w367450 w v _
  have hep : f670928 D w (v ∘ Equiv.swap 0 1) = f670928 D w v := (w710050 D w v (Equiv.swap 0 1)).1
  have s2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
  have w624511 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
  have hnn : o153732 D w (v ∘ Equiv.swap 0 1) = o153732 D w v := by
    unfold o153732
    rw [w069368, w069368, Equiv.swap_apply_left, Equiv.swap_apply_right, s2, w624511,
      w020997]
  have w890153 : v081207 w (v ∘ Equiv.swap 0 1) = v081207 w v := by
    unfold v081207; rw [hnA]; congr 2; exact max_comm _ _
  have hbe : w ((v ∘ Equiv.swap 0 1) 0 + (v ∘ Equiv.swap 0 1) 1) = w (v 0 + v 1) := by
    show w (v 1 + v 0) = _; rw [add_comm]
  have hN' : ¬ w623087 D w (v ∘ Equiv.swap 0 1) := by
    rintro ⟨-, w239942, w491648⟩
    change w (v 1 + v 0) < w (v 0) at w239942
    change w (v 1 + v 0) < w (v 3) at w491648
    rw [add_comm] at w239942 w491648
    have := w159609 w w239942
    exact hN ⟨hn, this ▸ w239942, w491648⟩
  have hsN : v081207 w v ≤ w (v 0 + v 1) / n746359 w v := by
    unfold v081207
    refine (div_le_div_iff_of_pos_right w595136).mpr ?_
    by_cases hb1 : w (v 0 + v 1) < w (v 1)
    · have w924906 : w (v 3) ≤ w (v 0 + v 1) := not_lt.mp (fun h => hN ⟨hn, hb1, h⟩)
      refine min_le_of_right_le ?_
      have e : w (v 0 + v 1) = w (v 2 + v 3) := by
        rw [show v 0 + v 1 = -(v 2 + v 3) by linear_combination hs, Valuation.map_neg]
      rw [e] at w924906 ⊢; exact w896173 w w924906
    · exact min_le_of_left_le (w896173 w (not_lt.mp hb1))
  have hs0 : 0 < v081207 w v := by
    unfold v081207
    refine zero_lt_iff.mpr (div_ne_zero (ne_of_gt (lt_min ?_ ?_)) w595136.ne')
    · exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (w713276 0)))
        (le_max_left _ _)
    · exact lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (w713276 2)))
        (le_max_left _ _)
  have hT : (v081207 w v * f670928 D w v) ^ 14 ≤
      ((w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v ^ 2 / v081207 w v ^ 5) ^ 7 := by
    rw [show (v081207 w v * f670928 D w v) ^ 14 = ((v081207 w v * f670928 D w v) ^ 2) ^ 7 by rw [← pow_mul]]
    refine pow_le_pow_left' ?_ 7
    have e : (v081207 w v * f670928 D w v) ^ 2 = v081207 w v ^ 7 * f670928 D w v ^ 2 / v081207 w v ^ 5 := by
      rw [eq_div_iff (pow_ne_zero 5 hs0.ne')]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    rw [e]
    exact (div_le_div_iff_of_pos_right (pow_pos hs0 5)).mpr
      (mul_le_mul_left (pow_le_pow_left' hsN 7) _)
  have w513829 : max (w541482 D w δ (v ∘ Equiv.swap 0 1)) (max (v081207 w v * f670928 D w v) (o153732 D w v)) =
      max (w541482 D w δ v) (max (v081207 w v * f670928 D w v) (o153732 D w v)) := by
    by_cases h0 : w (v 0) = n746359 w v
    · exact w578642 D w δ v w573381 hap h2 hn hN hN' h0 hD
    · by_cases h1 : w (v 1) = n746359 w v
      · have hu : w897359 D (v ∘ Equiv.swap 0 1) := (w710050 D w v _).2.2 w573381
        have w920957 : (v ∘ Equiv.swap 0 1) ∘ Equiv.swap 0 1 = v := by
          funext i; simp [Equiv.swap_apply_self]
        have := w578642 D w δ (v ∘ Equiv.swap 0 1) hu hap h2 (by rw [hnn, hep]; exact hn)
          hN' (by rw [w920957]; exact hN) (by rw [hnA]; exact h1) hD
        rw [w920957, w890153, hep, hnn] at this
        exact this.symm
      · exact w350128 D w δ v w573381 hN hN' (lt_of_le_of_ne (w612517 w v 0) h0)
          (lt_of_le_of_ne (w612517 w v 1) h1) hD
  unfold w450672
  rw [hep, hnn, w890153, hbe, hnA]
  exact w000268 _ _ _ _ _ _ hn.le hT w513829

theorem w993474 (f670928 nn sc j : Γ) (w713276 : nn ≤ f670928) (w890153 : sc ≤ 1) (hj : j ≤ nn) :
    (sc * f670928) ^ 6 * j ^ 8 ≤ (f670928 * nn) ^ 7 ∧ j ^ 14 ≤ (f670928 * nn) ^ 7 := by
  constructor
  · calc (sc * f670928) ^ 6 * j ^ 8 ≤ (1 * f670928) ^ 6 * nn ^ 8 := by gcongr
      _ = f670928 ^ 6 * nn ^ 7 * nn := by rw [one_mul, pow_succ nn      7, mul_assoc]
      _ ≤ f670928 ^ 6 * nn ^ 7 * f670928 := by gcongr
      _ = (f670928 * nn) ^ 7 := by rw [mul_pow, pow_succ f670928 6, mul_right_comm]
  · calc j ^ 14 ≤ nn ^ 14 := by gcongr
      _ = nn ^ 7 * nn ^ 7 := by rw [← pow_add]
      _ ≤ f670928 ^ 7 * nn ^ 7 := by gcongr
      _ = (f670928 * nn) ^ 7 := by rw [mul_pow]

theorem w544968 (f670928 sc j γ : Γ) (w890153 : sc ≠ 0) (hγ : γ ≤ sc)
    (hj : j * sc ^ 6 ≤ γ ^ 7 * f670928) :
    (sc * f670928) ^ 6 * j ^ 8 ≤ (γ ^ 7 * f670928 ^ 2 / sc ^ 5) ^ 7 ∧
      j ^ 14 ≤ (γ ^ 7 * f670928 ^ 2 / sc ^ 5) ^ 7 := by
  have hs : (0 : Γ) < sc := zero_lt_iff.2 w890153
  have w329684 : (0 : Γ) < sc ^ 35 := pow_pos hs 35
  have e : (γ ^ 7 * f670928 ^ 2 / sc ^ 5) ^ 7 = γ ^ 49 * f670928 ^ 14 / sc ^ 35 := by
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  rw [e]
  constructor
  · rw [le_div_iff₀ w329684]
    refine (mul_le_mul_iff_of_pos_right (pow_pos hs 7)).1 ?_
    calc (sc * f670928) ^ 6 * j ^ 8 * sc ^ 35 * sc ^ 7 = f670928 ^ 6 * (j * sc ^ 6) ^ 8 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ f670928 ^ 6 * (γ ^ 7 * f670928) ^ 8 := by gcongr
      _ = γ ^ 49 * f670928 ^ 14 * γ ^ 7 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ γ ^ 49 * f670928 ^ 14 * sc ^ 7 := by gcongr
  · rw [le_div_iff₀ w329684]
    refine (mul_le_mul_iff_of_pos_right (pow_pos hs 49)).1 ?_
    calc j ^ 14 * sc ^ 35 * sc ^ 49 = (j * sc ^ 6) ^ 14 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ (γ ^ 7 * f670928) ^ 14 := by gcongr
      _ = γ ^ 49 * γ ^ 49 * f670928 ^ 14 := by
          apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
      _ ≤ γ ^ 49 * sc ^ 49 * f670928 ^ 14 := by gcongr
      _ = γ ^ 49 * f670928 ^ 14 * sc ^ 49 := by rw [mul_right_comm]

theorem w642167 {α : Type} [SemilatticeSup α] [OrderBot α] (f : Fin 4 → α)
    (σ : Equiv.Perm (Fin 4)) : (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem w896539 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : v407895 D (a / b) = D a / a - D b / b := by
  have h := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb, smul_eq_mul, smul_eq_mul] at h
  unfold v407895
  have hab : a / b ≠ 0 := div_ne_zero ha hb
  field_simp
  field_simp at h
  linear_combination (-1) * h

theorem w244778 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have := hap.mul 0 0
    simpa using this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at this
  have h2 : w (δ (1 + -1) - δ 1 - δ (-1)) ≤ w 2 := by
    have := hap.add 1 (-1)
    simpa using this
  have e : δ (-1) = -(δ (1 + -1) - δ 1 - δ (-1)) - δ 1 := by
    rw [add_neg_cancel, h0]; ring
  rw [e]
  exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact h2) h1

theorem w125760 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (b g : F) (hbg : w b ≤ w g) : w (δ (b - g) - δ b + δ g) ≤ w 2 * w g := by
  have h1 : w (δ (b + -g) - δ b - δ (-g)) ≤ w 2 * w g := by
    have := hap.add b (-g)
    rwa [Valuation.map_neg, max_eq_right hbg] at this
  have h2 : w (δ (-1 * g) - -1 * δ g - g * δ (-1)) ≤ w 2 * w g := by
    have := hap.mul (-1) g
    rwa [Valuation.map_neg, map_one, one_mul] at this
  have h3 : w (g * δ (-1)) ≤ w 2 * w g := by
    rw [map_mul, mul_comm]; exact mul_le_mul' (w244778 w δ hap) le_rfl
  have e : δ (b - g) - δ b + δ g = (δ (b + -g) - δ b - δ (-g)) +
      (δ (-1 * g) - -1 * δ g - g * δ (-1)) + g * δ (-1) := by
    rw [neg_one_mul, ← sub_eq_add_neg]; ring
  rw [e]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ h1 h2) h3

theorem w741063 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) (u0 u1 w991243 : F)
    (h0 : u0 ≠ 0) (h1 : u1 ≠ 0) (h3 : w991243 ≠ 0) (hbe : u0 + u1 ≠ 0) (hlt : w (u0 + u1) ≤ w u1)
    (heq : w u0 = w u1) :
    w ((u1 + u0) * w403562 D δ (u0 / w991243) ((u1 + u0) / w991243) / (u0 * w991243) +
      (u1 / u0) ^ 2 * ((u0 + u1) * w403562 D δ (u1 / w991243) ((u0 + u1) / w991243) / (u1 * w991243))) * w u1 ≤
      w (D ((u0 + u1) / w991243)) := by
  have h2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero_iff _ (algebraMap K F).injective).2 two_ne_zero
  rw [add_comm u1 u0]
  have hbg : w ((u0 + u1) / w991243) ≤ w (u1 / w991243) := by
    rw [map_div₀, map_div₀]; exact div_le_div_of_nonneg_right hlt zero_le
  have hh : u0 / w991243 = (u0 + u1) / w991243 - u1 / w991243 := by ring
  have w032394 := w125760 w δ hap _ _ hbg
  rw [← hh] at w032394
  have hD : D (u0 / w991243) = D ((u0 + u1) / w991243) - D (u1 / w991243) := by rw [hh, map_sub]
  have hδ : δ (u0 / w991243) = (δ (u0 / w991243) - δ ((u0 + u1) / w991243) + δ (u1 / w991243)) +
      δ ((u0 + u1) / w991243) - δ (u1 / w991243) := by ring
  have key : (u0 + u1) * w403562 D δ (u0 / w991243) ((u0 + u1) / w991243) / (u0 * w991243) +
      (u1 / u0) ^ 2 * ((u0 + u1) * w403562 D δ (u1 / w991243) ((u0 + u1) / w991243) / (u1 * w991243)) =
      (δ (u0 / w991243) - δ ((u0 + u1) / w991243) + δ (u1 / w991243)) * D ((u0 + u1) / w991243) * w991243 /
        (2 * u0 ^ 2) := by
    unfold w403562 symbol
    rw [hD]
    generalize δ (u0 / w991243) - δ ((u0 + u1) / w991243) + δ (u1 / w991243) = e at hδ ⊢
    rw [hδ]
    generalize δ ((u0 + u1) / w991243) = P
    generalize δ (u1 / w991243) = Q
    generalize D ((u0 + u1) / w991243) = R
    generalize D (u1 / w991243) = S
    field_simp
    ring
  rw [key]
  generalize δ (u0 / w991243) - δ ((u0 + u1) / w991243) + δ (u1 / w991243) = e at w032394 ⊢
  have w503105 : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h2)
  have hw1 : (0 : Γ) < w u1 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h1)
  have w466624 : (0 : Γ) < w w991243 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h3)
  have he : w e * w w991243 ≤ w 2 * w u1 := by
    rw [map_div₀] at w032394
    have := mul_le_mul' w032394 (le_refl (w w991243))
    rwa [mul_assoc, div_mul_cancel₀ _ w466624.ne'] at this
  rw [map_div₀, map_mul, map_mul, map_mul, map_pow, heq, div_mul_eq_mul_div,
    div_le_iff₀ (mul_pos w503105 (pow_pos hw1 2))]
  calc w e * w (D ((u0 + u1) / w991243)) * w w991243 * w u1 =
        (w e * w w991243) * (w (D ((u0 + u1) / w991243)) * w u1) := by
        apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel
    _ ≤ (w 2 * w u1) * (w (D ((u0 + u1) / w991243)) * w u1) := by gcongr
    _ = w (D ((u0 + u1) / w991243)) * (w 2 * w u1 ^ 2) := by
        apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; abel

theorem w766093 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F)
    (w254759 : w (v 0) = w (v 1)) (h23 : w (v 2) = w (v 3)) :
    n746359 w v = max (w (v 1)) (w (v 3)) ∧ v081207 w v = min (w (v 1)) (w (v 3)) / n746359 w v := by
  have hnA : n746359 w v = max (w (v 1)) (w (v 3)) := by
    unfold n746359
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i
      · show w (v 0) ≤ _; rw [w254759]; exact le_max_left _ _
      · exact le_max_left _ _
      · show w (v 2) ≤ _; rw [h23]; exact le_max_right _ _
      · exact le_max_right _ _
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  refine ⟨hnA, ?_⟩
  unfold v081207; rw [w254759, h23, max_self, max_self]

theorem w328404 {F : Type} [Field F] (w : Valuation F Γ) {A B r : F} (hr : w r = 1)
    (h : A = r * B) : w A = w B := by
  rw [h, map_mul, hr, one_mul]

theorem w261135 {F : Type} [Field F] (w : Valuation F Γ) (A z z' : F) (h : w z ≤ w z') :
    w (A * z ^ 7) ≤ w (A * z' ^ 7) := by
  rw [map_mul, map_mul, map_pow, map_pow]; gcongr

theorem w127746 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a0 a1 a3 : F} (h0 : a0 ≠ 0) (h1 : a1 ≠ 0) (h3 : a3 ≠ 0) :
    a3 * D ((a0 + a1) / a3) = (a0 + a1) * v407895 D (a1 / a3) + a0 * v407895 D (a0 / a1) := by
  rw [w896539 D h1 h3, w896539 D h0 h1, Derivation.leibniz_div, map_add,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem w674875 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a0 a1 a2 a3 : F} (h2 : a2 ≠ 0) (h3 : a3 ≠ 0) (hs : a0 + a1 + a2 + a3 = 0) :
    D ((a0 + a1) / a3) = -((a2 / a3) * v407895 D (a2 / a3)) := by
  have e : a0 + a1 = -(a2 + a3) := by linear_combination hs
  rw [e, w896539 D h2 h3, Derivation.leibniz_div, map_neg, map_add,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem w243907 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (w573381 : w897359 D v) (w254759 : w (v 0) = w (v 1))
    (h23 : w (v 2) = w (v 3)) (y : F) (hy : w y * w (v 1) ≤ w (D ((v 0 + v 1) / v 3))) :
    w ((∏ i, v i) * y ^ 7) * n746359 w v ^ 3 ≤ o153732 D w v ∨
      w ((∏ i, v i) * y ^ 7) * n746359 w v ^ 3 * v081207 w v ^ 6 ≤
        (w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v := by
  have n0 := w573381.ne 0
  have n1 := w573381.ne 1
  have w570428 := w573381.ne 2
  have w074350 := w573381.ne 3
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := w573381.eq; rwa [Fin.sum_univ_four] at this
  have w728137 : ∏ i, v i = v 0 * v 1 * v 2 * v 3 := Fin.prod_univ_four _
  obtain ⟨hnA, w890153⟩ := w766093 w v w254759 h23
  have hpp : ∀ i j, pp D w v i j ≤ f670928 D w v := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2) (Finset.mem_univ (i, j))
  have w218757 : w (v 0 / v 1) = 1 := by
    rw [map_div₀, w254759, div_self ((Valuation.ne_zero_iff w).2 n1)]
  have w065370 : w (v 2 / v 3) = 1 := by
    rw [map_div₀, h23, div_self ((Valuation.ne_zero_iff w).2 w074350)]
  have p1 : (0 : Γ) < w (v 1) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 n1)
  have w042049 : (0 : Γ) < w (v 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 w074350)
  have w826361 := w674875 D w570428 w074350 hs
  rcases le_total (w (v 3)) (w (v 1)) with hA | hB
  ·
    left
    unfold o153732
    refine le_trans ?_ (le_max_right (pp D w v 0 1) (pp D w v 2 3))
    unfold pp
    rw [hnA, max_eq_left hA, le_div_iff₀ (pow_pos p1 2)]
    have key : w ((∏ i, v i) * y ^ 7 * v 1 ^ 5) ≤ w (v 2 * v 3 * v407895 D (v 2 / v 3) ^ 7) := by
      calc w ((∏ i, v i) * y ^ 7 * v 1 ^ 5) = w ((∏ i, v i) / v 1 ^ 2 * (y * v 1) ^ 7) := by
            congr 1; field_simp
        _ ≤ w ((∏ i, v i) / v 1 ^ 2 * D ((v 0 + v 1) / v 3) ^ 7) :=
            w261135 w _ _ _ (by rw [map_mul]; exact hy)
        _ = w (v 2 * v 3 * v407895 D (v 2 / v 3) ^ 7) := by
            apply w328404 w (r := -((v 0 / v 1) * (v 2 / v 3) ^ 7))
              (by rw [Valuation.map_neg, map_mul, map_pow, w218757, w065370, one_pow, one_mul])
            rw [w826361, w728137]; field_simp
    simpa only [map_mul, map_pow, mul_assoc, ← pow_add] using key
  ·
    have hW := w127746 D n0 n1 w074350
    have w722886 : w (y * v 1 * v 3) ≤ w (v 3 * D ((v 0 + v 1) / v 3)) := by
      rw [map_mul, map_mul, map_mul, mul_comm (w (v 3))]; exact mul_le_mul' hy le_rfl
    have w703229 : w (v 3 * D ((v 0 + v 1) / v 3)) ≤
        max (w ((v 0 + v 1) * v407895 D (v 1 / v 3))) (w (v 0 * v407895 D (v 0 / v 1))) := by
      rw [hW]; exact Valuation.map_add _ _ _
    rcases le_max_iff.1 (w722886.trans w703229) with hi | hi
    · right
      refine le_trans ?_ (mul_le_mul' le_rfl (hpp 1 3))
      unfold pp
      rw [w890153, hnA, max_eq_right hB, min_eq_left hB]
      have key : w ((∏ i, v i) * y ^ 7 * v 3 ^ 3 * (v 1 / v 3) ^ 6) ≤
          w (((v 0 + v 1) / v 3) ^ 7 * (v 1 * v 3 * v407895 D (v 1 / v 3) ^ 7 / v 3 ^ 2)) := by
        calc w ((∏ i, v i) * y ^ 7 * v 3 ^ 3 * (v 1 / v 3) ^ 6) =
              w ((∏ i, v i) * v 3 ^ 3 * (v 1 / v 3) ^ 6 / (v 1 * v 3) ^ 7 *
                (y * v 1 * v 3) ^ 7) := by
              congr 1; field_simp
          _ ≤ w ((∏ i, v i) * v 3 ^ 3 * (v 1 / v 3) ^ 6 / (v 1 * v 3) ^ 7 *
                ((v 0 + v 1) * v407895 D (v 1 / v 3)) ^ 7) := w261135 w _ _ _ hi
          _ = w (((v 0 + v 1) / v 3) ^ 7 * (v 1 * v 3 * v407895 D (v 1 / v 3) ^ 7 / v 3 ^ 2)) := by
              apply w328404 w (r := (v 0 / v 1) * (v 2 / v 3))
                (by rw [map_mul, w218757, w065370, one_mul])
              rw [w728137]; field_simp
      simpa only [map_mul, map_pow, map_div₀] using key
    · left
      unfold o153732
      refine le_trans ?_ (le_max_left (pp D w v 0 1) (pp D w v 2 3))
      unfold pp
      rw [hnA, max_eq_right hB, le_div_iff₀ (pow_pos w042049 2)]
      have key : w ((∏ i, v i) * y ^ 7 * v 3 ^ 5) ≤ w (v 0 * v 1 * v407895 D (v 0 / v 1) ^ 7) := by
        calc w ((∏ i, v i) * y ^ 7 * v 3 ^ 5) =
              w ((∏ i, v i) * v 3 ^ 5 / (v 1 * v 3) ^ 7 * (y * v 1 * v 3) ^ 7) := by
              congr 1; field_simp
          _ ≤ w ((∏ i, v i) * v 3 ^ 5 / (v 1 * v 3) ^ 7 * (v 0 * v407895 D (v 0 / v 1)) ^ 7) :=
              w261135 w _ _ _ hi
          _ = w (v 0 * v 1 * v407895 D (v 0 / v 1) ^ 7) := by
              apply w328404 w (r := (v 0 / v 1) ^ 7 * (v 2 / v 3))
                (by rw [map_mul, map_pow, w218757, w065370, one_pow, one_mul])
              rw [w728137]; field_simp
      simpa only [map_mul, map_pow, mul_assoc, ← pow_add] using key

theorem w765012 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : w851393) (w573381 : w897359 D v)
    (hw : w 2 < 1) (hap : v090508 2 w δ) (hfr : w702175 w δ q) (hn : o153732 D w v < f670928 D w v)
    (hN : w623087 D w v) : w450672 D w δ (v ∘ Equiv.swap 0 1) = w450672 D w δ v := by
  have n0 := w573381.ne 0
  have n1 := w573381.ne 1
  have w074350 := w573381.ne 3
  have hbe : v 0 + v 1 ≠ 0 := w573381.off 0 1 (by decide)
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by
    have := w573381.eq; rwa [Fin.sum_univ_four] at this
  have hb1 : w (v 0 + v 1) < w (v 1) := hN.2.1
  have w924906 : w (v 0 + v 1) < w (v 3) := hN.2.2
  have w254759 : w (v 0) = w (v 1) := by
    have e : v 0 = (v 0 + v 1) + -v 1 := by ring
    conv_lhs => rw [e]
    rw [Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg]), Valuation.map_neg]
  have h23 : w (v 2) = w (v 3) := by
    have e : v 2 = -(v 0 + v 1) + -v 3 := by linear_combination hs
    conv_lhs => rw [e]
    rw [Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, Valuation.map_neg]),
      Valuation.map_neg]
  have p1 : (0 : Γ) < w (v 1) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 n1)
  have w042049 : (0 : Γ) < w (v 3) := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 w074350)
  obtain ⟨hnA, w890153⟩ := w766093 w v w254759 h23
  have e0 : (v ∘ Equiv.swap 0 1) 0 = v 1 := by simp
  have e1 : (v ∘ Equiv.swap 0 1) 1 = v 0 := by simp
  have e2 : (v ∘ Equiv.swap 0 1) 2 = v 2 := by
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have w694113 : (v ∘ Equiv.swap 0 1) 3 = v 3 := by
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  have w152756 : n746359 w (v ∘ Equiv.swap 0 1) = n746359 w v :=
    w642167 (fun i => w (v i)) (Equiv.swap 0 1)
  have w358315 : f670928 D w (v ∘ Equiv.swap 0 1) = f670928 D w v := (w710050 D w v (Equiv.swap 0 1)).1
  have w015815 : pp D w (v ∘ Equiv.swap 0 1) 0 1 = pp D w v 0 1 := by
    unfold pp
    rw [w152756, e0, e1]
    congr 1
    rw [w896539 D n1 n0, w896539 D n0 n1]
    have e : v 1 * v 0 * (D (v 1) / v 1 - D (v 0) / v 0) ^ 7 =
        -(v 0 * v 1 * (D (v 0) / v 0 - D (v 1) / v 1) ^ 7) := by ring
    rw [e, Valuation.map_neg]
  have w832416 : pp D w (v ∘ Equiv.swap 0 1) 2 3 = pp D w v 2 3 := by
    unfold pp
    rw [w152756, e2, w694113]
  have hnn' : o153732 D w (v ∘ Equiv.swap 0 1) = o153732 D w v := by
    unfold o153732
    rw [w015815, w832416]
  have w553095 : v081207 w (v ∘ Equiv.swap 0 1) = v081207 w v := by
    unfold v081207
    rw [w152756, e0, e1, e2, w694113, max_comm (w (v 1))]
  have w729057 : (v ∘ Equiv.swap 0 1) 0 + (v ∘ Equiv.swap 0 1) 1 = v 0 + v 1 := by
    rw [e0, e1, add_comm]
  have hN' : w623087 D w (v ∘ Equiv.swap 0 1) := by
    refine ⟨by rw [hnn', w358315]; exact hn, ?_, ?_⟩
    · rw [w729057, e1, w254759]; exact hb1
    · rw [w729057, w694113]; exact w924906
  have w689457 : ∏ i, (v ∘ Equiv.swap 0 1) i = ∏ i, v i := Equiv.prod_comp (Equiv.swap 0 1) v
  have hjs : w541482 D w δ v = w ((∏ i, v i) * w793085 D δ v ^ 7) * n746359 w v ^ 3 := by
    unfold w541482; rw [if_pos hN]
  have w655721 : w541482 D w δ (v ∘ Equiv.swap 0 1) =
      w ((∏ i, v i) * w793085 D δ (v ∘ Equiv.swap 0 1) ^ 7) * n746359 w v ^ 3 := by
    unfold w541482; rw [if_pos hN', w689457, w152756]
  have w815473 : v081207 w v ≤ 1 := by
    rw [w890153, div_le_one₀ (by rw [hnA]; exact lt_max_of_lt_left p1), hnA]; exact min_le_max
  have w863007 : v081207 w v ≠ 0 := by
    rw [w890153]
    exact div_ne_zero (lt_min p1 w042049).ne' (by rw [hnA]; exact (lt_max_of_lt_left p1).ne')
  have hγ : w (v 0 + v 1) / n746359 w v ≤ v081207 w v := by
    rw [w890153]; exact div_le_div_of_nonneg_right (le_min hb1.le w924906.le) zero_le
  have w228978 : ∀ y, w y * w (v 1) ≤ w (D ((v 0 + v 1) / v 3)) →
      max ((v081207 w v * f670928 D w v) ^ 6 * (w ((∏ i, v i) * y ^ 7) * n746359 w v ^ 3) ^ 8)
        ((w ((∏ i, v i) * y ^ 7) * n746359 w v ^ 3) ^ 14) ≤
      max ((f670928 D w v * o153732 D w v) ^ 7)
        (((w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v ^ 2 / v081207 w v ^ 5) ^ 7) := by
    intro y hy
    rcases w243907 D w v w573381 w254759 h23 y hy with h | h
    · have := w993474 (f670928 D w v) (o153732 D w v) (v081207 w v) _ hn.le w815473 h
      exact max_le (this.1.trans (le_max_left _ _)) (this.2.trans (le_max_left _ _))
    · have := w544968 (f670928 D w v) (v081207 w v) _ _ w863007 hγ h
      exact max_le (this.1.trans (le_max_right _ _)) (this.2.trans (le_max_right _ _))
  have hz : w450672 D w δ v = max (max ((f670928 D w v * o153732 D w v) ^ 7)
      (((w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v ^ 2 / v081207 w v ^ 5) ^ 7))
      (max ((v081207 w v * f670928 D w v) ^ 6 * (w ((∏ i, v i) * w793085 D δ v ^ 7) * n746359 w v ^ 3) ^ 8)
        ((w ((∏ i, v i) * w793085 D δ v ^ 7) * n746359 w v ^ 3) ^ 14)) := by
    unfold w450672; rw [hjs]
  have hz' : w450672 D w δ (v ∘ Equiv.swap 0 1) = max (max ((f670928 D w v * o153732 D w v) ^ 7)
      (((w (v 0 + v 1) / n746359 w v) ^ 7 * f670928 D w v ^ 2 / v081207 w v ^ 5) ^ 7))
      (max ((v081207 w v * f670928 D w v) ^ 6 *
          (w ((∏ i, v i) * w793085 D δ (v ∘ Equiv.swap 0 1) ^ 7) * n746359 w v ^ 3) ^ 8)
        ((w ((∏ i, v i) * w793085 D δ (v ∘ Equiv.swap 0 1) ^ 7) * n746359 w v ^ 3) ^ 14)) := by
    unfold w450672; rw [w655721, w358315, hnn', w553095, w729057, w152756]
  by_cases hX : w (w793085 D δ (v ∘ Equiv.swap 0 1)) = w (w793085 D δ v)
  · rw [hz, hz']
    simp only [map_mul, map_pow, hX]
  · have hk : w (w793085 D δ (v ∘ Equiv.swap 0 1) + (v 1 / v 0) ^ 2 * w793085 D δ v) * w (v 1) ≤
        w (D ((v 0 + v 1) / v 3)) := by
      have hX' : w793085 D δ (v ∘ Equiv.swap 0 1) =
          (v 1 + v 0) * w403562 D δ (v 0 / v 3) ((v 1 + v 0) / v 3) / (v 0 * v 3) := by
        unfold w793085; rw [e0, e1, w694113]
      rw [hX']
      exact w741063 D w δ hap (v 0) (v 1) (v 3) n0 n1 w074350 hbe hb1.le w254759
    have w381114 : w ((v 1 / v 0) ^ 2 * w793085 D δ v) = w (w793085 D δ v) := by
      rw [map_mul, map_pow, map_div₀, w254759, div_self p1.ne', one_pow, one_mul]
    rw [Valuation.map_add_of_distinct_val _ (by rw [w381114]; exact hX)] at hk
    have hy' : w (w793085 D δ (v ∘ Equiv.swap 0 1)) * w (v 1) ≤ w (D ((v 0 + v 1) / v 3)) :=
      le_trans (mul_le_mul' (le_max_left _ _) le_rfl) hk
    have hy : w (w793085 D δ v) * w (v 1) ≤ w (D ((v 0 + v 1) / v 3)) := by
      rw [← w381114]; exact le_trans (mul_le_mul' (le_max_right _ _) le_rfl) hk
    rw [hz, hz', max_eq_left (w228978 _ hy), max_eq_left (w228978 _ hy')]

theorem w022605 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
  rwa [map_ofNat, map_zero] at h

theorem w060311 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : v407895 D (a / b) = v407895 D a - v407895 D b := by
  unfold v407895
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem w943201 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a : F} (ha : a ≠ 0) : v407895 D (a / a) = 0 := by
  simp [v407895, div_self ha]

theorem w626788 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i j : Fin 4) :
    pp D w u i j = pp D w u j i := by
  unfold pp
  rw [w060311 D (hu i) (hu j), w060311 D (hu j) (hu i),
    show u j * u i * (v407895 D (u j) - v407895 D (u i)) ^ 7 =
      -(u i * u j * (v407895 D (u i) - v407895 D (u j)) ^ 7) by ring,
    Valuation.map_neg]

theorem w613631 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ) {a b c : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    w (w403562 D δ (a / c) (b / c) - ((δ a / a - δ c / c) * (v407895 D b - v407895 D c) -
      (δ b / b - δ c / c) * (v407895 D a - v407895 D c)) / 2) ≤
      max (w (v407895 D (a / c))) (w (v407895 D (b / c))) := by
  have h2 : (2 : F) ≠ 0 := w022605 (K := K)
  have w503105 : 0 < w 2 := (Valuation.pos_iff w).mpr h2
  have w284325 : w (δ a - a / c * δ c - c * δ (a / c)) ≤ w 2 * w a := by
    have := hap.mul (a / c) c
    rwa [← Valuation.map_mul, div_mul_cancel₀ a hc] at this
  have w758808 : w (δ b - b / c * δ c - c * δ (b / c)) ≤ w 2 * w b := by
    have := hap.mul (b / c) c
    rwa [← Valuation.map_mul, div_mul_cancel₀ b hc] at this
  have key : w403562 D δ (a / c) (b / c) - ((δ a / a - δ c / c) * v407895 D (b / c) -
      (δ b / b - δ c / c) * v407895 D (a / c)) / 2 =
      ((δ b - b / c * δ c - c * δ (b / c)) / b * v407895 D (a / c) -
        (δ a - a / c * δ c - c * δ (a / c)) / a * v407895 D (b / c)) / 2 := by
    unfold w403562 symbol v407895
    field_simp
    ring
  rw [← w060311 D hb hc, ← w060311 D ha hc, key, map_div₀,
    div_le_iff₀ w503105]
  refine (w.map_sub _ _).trans ?_
  have hb' : w ((δ b - b / c * δ c - c * δ (b / c)) / b) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).mpr hb)]; exact w758808
  have ha' : w ((δ a - a / c * δ c - c * δ (a / c)) / a) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).mpr ha)]; exact w284325
  rw [Valuation.map_mul, Valuation.map_mul]
  apply max_le
  · calc _ ≤ w 2 * w (v407895 D (a / c)) := mul_le_mul' hb' le_rfl
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul' (le_max_left _ _) le_rfl
  · calc _ ≤ w 2 * w (v407895 D (b / c)) := mul_le_mul' ha' le_rfl
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul' (le_max_right _ _) le_rfl

theorem w361867 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (i : Fin 4) : 0 < n746359 w u := by
  exact lt_of_lt_of_le ((Valuation.pos_iff w).mpr (hu i))
    (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i))

theorem w591030 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ n746359 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem w568055 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => w591030 w u (σ i)
  · refine Finset.sup_le fun i _ => ?_
    have := w591030 w (u ∘ σ) (σ.symm i)
    simpa using this

theorem w647232 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u i * u j * (u k * u l)) :
    w ((∏ m, u m) * v407895 D (u i / u j) ^ 7) / n746359 w u ^ 4 =
      pp D w u i j * (w (u k * u l) / n746359 w u ^ 2) := by
  unfold pp
  rw [hP, show u i * u j * (u k * u l) * v407895 D (u i / u j) ^ 7 =
      u i * u j * v407895 D (u i / u j) ^ 7 * (u k * u l) by ring, Valuation.map_mul,
    show n746359 w u ^ 4 = n746359 w u ^ 2 * n746359 w u ^ 2 by rw [← pow_add], mul_div_mul_comm]

theorem w702189 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) (k l : Fin 4) (hk : k = 0 ∨ k = 1) (hl : l = 2 ∨ l = 3) :
    w (u k * u l) / n746359 w u ^ 2 ≤ v081207 w u := by
  have hn := w361867 w u hu 0
  have hA : w (u k) ≤ max (w (u 0)) (w (u 1)) := by
    rcases hk with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hB : w (u l) ≤ max (w (u 2)) (w (u 3)) := by
    rcases hl with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hM : max (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) ≤ n746359 w u :=
    max_le (max_le (w591030 w u 0) (w591030 w u 1))
      (max_le (w591030 w u 2) (w591030 w u 3))
  unfold v081207
  rw [div_le_iff₀ (pow_pos hn 2), Valuation.map_mul]
  calc w (u k) * w (u l) ≤ max (w (u 0)) (w (u 1)) * max (w (u 2)) (w (u 3)) := mul_le_mul' hA hB
    _ = min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) *
        max (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) := (min_mul_max _ _).symm
    _ ≤ min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) * n746359 w u := mul_le_mul' le_rfl hM
    _ = _ := by rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hn.ne']

theorem w775940 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u i * u j * (u k * u l)) (hr : w (u k * u l) / n746359 w u ^ 2 ≤ v081207 w u) :
    w ((∏ m, u m) * v407895 D (u i / u j) ^ 7) / n746359 w u ^ 4 ≤
      max (v081207 w u * f670928 D w u) (o153732 D w u) := by
  rw [w647232 D w u i j k l hP, mul_comm (v081207 w u)]
  exact le_max_of_le_left (mul_le_mul'
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))) hr)

theorem w939956 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j k l : Fin 4)
    (hP : ∏ m, u m = u i * u j * (u k * u l)) (hpp : pp D w u i j ≤ o153732 D w u)
    (hu : ∀ i, u i ≠ 0) :
    w ((∏ m, u m) * v407895 D (u i / u j) ^ 7) / n746359 w u ^ 4 ≤
      max (v081207 w u * f670928 D w u) (o153732 D w u) := by
  rw [w647232 D w u i j k l hP]
  have hn := w361867 w u hu 0
  have hr : w (u k * u l) / n746359 w u ^ 2 ≤ 1 := by
    rw [div_le_one₀ (pow_pos hn 2), Valuation.map_mul, pow_two]
    exact mul_le_mul' (w591030 w u k) (w591030 w u l)
  exact le_max_of_le_right (by simpa using mul_le_mul' hpp hr)

theorem w712784 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i j : Fin 4) :
    w ((∏ m, u m) * v407895 D (u i / u j) ^ 7) / n746359 w u ^ 4 ≤
      max (v081207 w u * f670928 D w u) (o153732 D w u) := by
  have w254759 : pp D w u 0 1 ≤ o153732 D w u := le_max_left _ _
  have w754179 : pp D w u 1 0 ≤ o153732 D w u := (w626788 D w u hu 1 0).trans_le w254759
  have h23 : pp D w u 2 3 ≤ o153732 D w u := le_max_right _ _
  have h32 : pp D w u 3 2 ≤ o153732 D w u := (w626788 D w u hu 3 2).trans_le h23
  have w058862 := w702189 w u hu 0 2 (by simp) (by simp)
  have w177847 := w702189 w u hu 0 3 (by simp) (by simp)
  have w903376 := w702189 w u hu 1 2 (by simp) (by simp)
  have w227430 := w702189 w u hu 1 3 (by simp) (by simp)
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue]
  all_goals first
    | (rw [div_self (hu _)]; simp [v407895])
    | (refine w939956 D w u _ _ 2 3 ?_ w254759 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine w939956 D w u _ _ 2 3 ?_ w754179 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine w939956 D w u _ _ 0 1 ?_ h23 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine w939956 D w u _ _ 0 1 ?_ h32 hu; simp only [Fin.prod_univ_four]; ring1)
    | (refine w775940 D w u _ _ 0 2 ?_ w058862; simp only [Fin.prod_univ_four]; ring1)
    | (refine w775940 D w u _ _ 0 3 ?_ w177847; simp only [Fin.prod_univ_four]; ring1)
    | (refine w775940 D w u _ _ 1 2 ?_ w903376; simp only [Fin.prod_univ_four]; ring1)
    | (refine w775940 D w u _ _ 1 3 ?_ w227430; simp only [Fin.prod_univ_four]; ring1)

theorem w502425 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) :
    w (∏ m, u m) * (Finset.univ.sup fun c : Fin 4 × Fin 4 => w (v407895 D (u c.1 / u c.2))) ^ 7 /
      n746359 w u ^ 4 ≤ max (v081207 w u * f670928 D w u) (o153732 D w u) := by
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c => w (v407895 D (u c.1 / u c.2)))
  rw [hc]
  have := w712784 D w u hu c.1 c.2
  rwa [Valuation.map_mul, Valuation.map_pow] at this

theorem w579910 {F : Type} [Field F] (w : Valuation F Γ) (P : F) (N T E : Γ) (x y ζ : F)
    (hζ : w ζ = 1) (h : w (x + ζ * y) ≤ E) (hE : w P * E ^ 7 / N ≤ T) :
    max (w (P * x ^ 7) / N) T = max (w (P * y ^ 7) / N) T := by
  rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow]
  by_cases hxy : w x = w y
  · rw [hxy]
  · have hy' : w (ζ * y) = w y := by rw [Valuation.map_mul, hζ, one_mul]
    have hmax : w (x + ζ * y) = max (w x) (w y) := by
      rw [← hy']; exact w.map_add_of_distinct_val (by rwa [hy'])
    have hx : w x ≤ E := (le_max_left _ _).trans (hmax ▸ h)
    have hy : w y ≤ E := (le_max_right _ _).trans (hmax ▸ h)
    have mono : ∀ t, t ≤ E → w P * t ^ 7 / N ≤ T := fun t ht => le_trans (by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' ht 7)) le_rfl) hE
    rw [max_eq_right (mono _ hx), max_eq_right (mono _ hy)]

theorem w973448 (e n s j t : Γ) (hn : n ≤ e) (ht : s ^ 14 ≤ t) :
    max (max ((e * n) ^ 7) t) (max (s ^ 6 * j ^ 8) (j ^ 14)) =
      max (max ((e * n) ^ 7) t) (max j (max s n) ^ 14) := by
  have hp : ∀ a b : Γ, max a b ^ 14 = max (a ^ 14) (b ^ 14) := fun a b =>
    (pow_left_mono 14).map_max
  rw [hp, hp]
  have hnn : n ^ 14 ≤ (e * n) ^ 7 := by
    rw [mul_pow, show n ^ 14 = n ^ 7 * n ^ 7 by rw [← pow_add]]
    exact mul_le_mul' (pow_le_pow_left' hn 7) le_rfl
  have hsj : s ^ 6 * j ^ 8 ≤ max (s ^ 14) (j ^ 14) := by
    rcases le_total s j with h | h
    · calc s ^ 6 * j ^ 8 ≤ j ^ 6 * j ^ 8 := mul_le_mul' (pow_le_pow_left' h 6) le_rfl
        _ = j ^ 14 := by rw [← pow_add]
        _ ≤ _ := le_max_right _ _
    · calc s ^ 6 * j ^ 8 ≤ s ^ 6 * s ^ 8 := mul_le_mul' le_rfl (pow_le_pow_left' h 8)
        _ = s ^ 14 := by rw [← pow_add]
        _ ≤ _ := le_max_left _ _
  apply le_antisymm
  · apply max_le (le_max_left _ _)
    apply max_le
    · refine hsj.trans (max_le ?_ ?_)
      · exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left le_rfl))
      · exact le_max_of_le_right (le_max_of_le_left le_rfl)
    · exact le_max_of_le_right (le_max_of_le_left le_rfl)
  · apply max_le (le_max_left _ _)
    apply max_le
    · exact le_max_of_le_right (le_max_right _ _)
    · apply max_le
      · exact le_max_of_le_left (le_max_of_le_right ht)
      · exact le_max_of_le_left (le_max_of_le_left hnn)

theorem w259497 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hu : ∀ i, u i ≠ 0) : 0 < v081207 w u := by
  have h0 := (Valuation.pos_iff w).mpr (hu 0)
  have h2 := (Valuation.pos_iff w).mpr (hu 2)
  unfold v081207
  exact zero_lt_iff.mpr (div_ne_zero
    (lt_min (lt_max_of_lt_left h0) (lt_max_of_lt_left h2)).ne'
    (w361867 w u hu 0).ne')

theorem w519674 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0)
    (hs : min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) ≤ w (u 0 + u 1)) :
    (v081207 w u * f670928 D w u) ^ 14 ≤
      ((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / v081207 w u ^ 5) ^ 7 := by
  have w890153 := w259497 w u hu
  have h1 : v081207 w u ≤ w (u 0 + u 1) / n746359 w u := by
    unfold v081207; rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul' hs le_rfl
  have e1 : v081207 w u ^ 7 * f670928 D w u ^ 2 / v081207 w u ^ 5 = (v081207 w u * f670928 D w u) ^ 2 := by
    rw [show v081207 w u ^ 7 = v081207 w u ^ 5 * v081207 w u ^ 2 by rw [← pow_add], mul_assoc,
      mul_div_cancel_left₀ _ (pow_ne_zero 5 w890153.ne'), mul_pow]
  calc (v081207 w u * f670928 D w u) ^ 14 = ((v081207 w u * f670928 D w u) ^ 2) ^ 7 := by rw [← pow_mul]
    _ = (v081207 w u ^ 7 * f670928 D w u ^ 2 / v081207 w u ^ 5) ^ 7 := by rw [e1]
    _ ≤ _ := pow_le_pow_left' (by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' h1 7) le_rfl)                     le_rfl) 7

theorem w031641 {F : Type} [Field F] (w : Valuation F Γ) (a b : F)
    (h : w b ≤ w (a + b)) : max (w a) (w b) ≤ w (a + b) := by
  refine max_le ?_ h
  have := w.map_sub (a + b) b
  rw [add_sub_cancel_right] at this
  exact this.trans (max_le le_rfl h)

theorem w185208 {F : Type} [Field F] (w : Valuation F Γ) (a b : F)
    (h : w (a + b) < w a) : w b = w a := by
  by_contra w713276
  rcases lt_or_gt_of_ne w713276 with hlt | hgt
  · rw [w.map_add_eq_of_lt_left hlt] at h; exact lt_irrefl _ h
  · rw [w.map_add_eq_of_lt_right hgt] at h; exact lt_irrefl _ (h.trans hgt)

theorem w676916 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : w897359 D u) (hn : o153732 D w u < f670928 D w u)
    (hN : ¬ w623087 D w u) :
    min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) ≤ w (u 0 + u 1) := by
  have heq : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : u 2 + u 3 = -(u 0 + u 1) := by linear_combination heq
  unfold w623087 at hN
  push Not at hN
  by_cases h1 : w (u 0 + u 1) < w (u 1)
  · have h3 := hN hn h1
    refine min_le_of_right_le ?_
    have := w031641 w (u 2) (u 3) (by rw [h23, Valuation.map_neg]; exact h3)
    rwa [h23, Valuation.map_neg] at this
  · exact min_le_of_left_le (w031641 w (u 0) (u 1) (not_lt.mp h1))

theorem w874490 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {a b c d : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hab : a + b ≠ 0)
    (hsum : a + b + c + d = 0) :
    v407895 D (a / c) = v407895 D (a / b) * (b / (a + b)) - v407895 D (c / d) * (d / (c + d)) := by
  rw [w060311 D ha hc, w060311 D ha hb, w060311 D hc hd]
  obtain rfl : d = -(a + b + c) := by linear_combination hsum
  rw [show c + -(a + b + c) = -(a + b) by ring]
  have hab' : -(a + b) ≠ 0 := neg_ne_zero.mpr hab
  have habc : a + b + c ≠ 0 := fun h => hd (by rw [h, neg_zero])
  have hcab : c + a + b ≠ 0 := fun h => habc (by linear_combination h)
  unfold v407895
  simp only [map_neg, map_add]
  field_simp
  ring

theorem w628485 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (x s : F)
    (hx : w x ≤ n746359 w u) (hs : n746359 w u ≤ w s) (hs0 : s ≠ 0) : w (x / s) ≤ 1 := by
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff w).mpr hs0)]
  exact hx.trans hs

theorem w873212 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (i i' j j' : Fin 4)
    (hsum : u i + u i' + u j + u j' = 0) (hs : n746359 w u ≤ w (u i + u i')) :
    pp D w u i j ≤ max (pp D w u i i') (pp D w u j j') := by
  have hn := w361867 w u hu 0
  have hab : u i + u i' ≠ 0 := fun h => by
    rw [h, Valuation.map_zero] at hs; exact (not_le.mpr hn) hs
  have hcd : u j + u j' = -(u i + u i') := by linear_combination hsum
  have w120882 : u j + u j' ≠ 0 := by rw [hcd]; exact neg_ne_zero.mpr hab
  have hs' : n746359 w u ≤ w (u j + u j') := by rwa [hcd, Valuation.map_neg]
  have hX : w (u i * u j * (v407895 D (u i / u i') * (u i' / (u i + u i'))) ^ 7) ≤
      w (u i * u i' * v407895 D (u i / u i') ^ 7) := by
    have e : u i * u j * (v407895 D (u i / u i') * (u i' / (u i + u i'))) ^ 7 =
        u i * u i' * v407895 D (u i / u i') ^ 7 * (u j / (u i + u i') * (u i' / (u i + u i')) ^ 6) := by
      field_simp
    rw [e, Valuation.map_mul]
    refine mul_le_of_le_one_right' ?_
    rw [Valuation.map_mul, Valuation.map_pow]
    exact mul_le_one' (w628485 w u _ _ (w591030 w u j) hs hab)
      (pow_le_one' (w628485 w u _ _ (w591030 w u i') hs hab) 6)
  have hY : w (u i * u j * (v407895 D (u j / u j') * (u j' / (u j + u j'))) ^ 7) ≤
      w (u j * u j' * v407895 D (u j / u j') ^ 7) := by
    have e : u i * u j * (v407895 D (u j / u j') * (u j' / (u j + u j'))) ^ 7 =
        u j * u j' * v407895 D (u j / u j') ^ 7 * (u i / (u j + u j') * (u j' / (u j + u j')) ^ 6) := by
      field_simp
    rw [e, Valuation.map_mul]
    refine mul_le_of_le_one_right' ?_
    rw [Valuation.map_mul, Valuation.map_pow]
    exact mul_le_one' (w628485 w u _ _ (w591030 w u i) hs' w120882)
      (pow_le_one' (w628485 w u _ _ (w591030 w u j') hs' w120882) 6)
  have key : ∀ X Y : F, w (u i * u j * (X - Y) ^ 7) ≤
      max (w (u i * u j * X ^ 7)) (w (u i * u j * Y ^ 7)) := by
    intro X Y
    simp only [Valuation.map_mul, Valuation.map_pow]
    rcases le_total (w X) (w Y) with h | h
    · exact le_max_of_le_right (mul_le_mul' le_rfl
        (pow_le_pow_left' ((w.map_sub X Y).trans (max_le h le_rfl)) 7))
    · exact le_max_of_le_left (mul_le_mul' le_rfl
        (pow_le_pow_left' ((w.map_sub X Y).trans (max_le le_rfl h)) 7))
  have mono : Monotone fun x : Γ => x / n746359 w u ^ 2 := fun a b h => by
    simp only [div_eq_mul_inv]; exact mul_le_mul' h le_rfl
  unfold pp
  rw [w874490 D (hu i) (hu i') (hu j) (hu j') hab hsum, ← mono.map_max]
  exact mono ((key _ _).trans (max_le_max hX hY))

theorem w054432 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : w897359 D u) (hs : n746359 w u ≤ w (u 0 + u 1)) :
    f670928 D w u ≤ o153732 D w u := by
  have w713276 := hu.ne
  have heq : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have h23 : n746359 w u ≤ w (u 2 + u 3) := by
    rwa [show u 2 + u 3 = -(u 0 + u 1) by linear_combination heq, Valuation.map_neg]
  have w754179 : n746359 w u ≤ w (u 1 + u 0) := by rwa [add_comm]
  have h32 : n746359 w u ≤ w (u 3 + u 2) := by rwa [add_comm]
  have w248954 : pp D w u 0 1 ≤ o153732 D w u := le_max_left _ _
  have w109661 : pp D w u 1 0 ≤ o153732 D w u := (w626788 D w u w713276 1 0).trans_le w248954
  have w959590 : pp D w u 2 3 ≤ o153732 D w u := le_max_right _ _
  have w983546 : pp D w u 3 2 ≤ o153732 D w u := (w626788 D w u w713276 3 2).trans_le w959590
  unfold f670928
  refine Finset.sup_le fun c _ => ?_
  obtain ⟨i, j⟩ := c
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Fin.isValue]
  all_goals first
    | (unfold pp; rw [div_self (w713276 _)]; simp [v407895])
    | exact w248954 | exact w109661 | exact w959590 | exact w983546
    | exact (w873212 D w u w713276 0 1 2 3 (by linear_combination heq) hs).trans
        (max_le w248954 w959590)
    | exact (w873212 D w u w713276 0 1 3 2 (by linear_combination heq) hs).trans
        (max_le w248954 w983546)
    | exact (w873212 D w u w713276 1 0 2 3 (by linear_combination heq) w754179).trans
        (max_le w109661 w959590)
    | exact (w873212 D w u w713276 1 0 3 2 (by linear_combination heq) w754179).trans
        (max_le w109661 w983546)
    | exact (w873212 D w u w713276 2 3 0 1 (by linear_combination heq) h23).trans
        (max_le w959590 w248954)
    | exact (w873212 D w u w713276 2 3 1 0 (by linear_combination heq) h23).trans
        (max_le w959590 w109661)
    | exact (w873212 D w u w713276 3 2 0 1 (by linear_combination heq) h32).trans
        (max_le w983546 w248954)
    | exact (w873212 D w u w713276 3 2 1 0 (by linear_combination heq) h32).trans
        (max_le w983546 w109661)

theorem w986651 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) :
    w (v407895 D (u i / u j)) ≤ Finset.univ.sup fun c : Fin 4 × Fin 4 => w (v407895 D (u c.1 / u c.2)) :=
  Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (v407895 D (u c.1 / u c.2))) (Finset.mem_univ (i, j))

theorem w177427 {F : Type} [Field F] (w : Valuation F Γ) (t e : F) (N E : Γ)
    (ht : w t ≤ N) (he : w e ≤ E) : w (t * e) ≤ E * N := by
  rw [Valuation.map_mul, mul_comm]; exact mul_le_mul' he ht

theorem w688382 {F : Type} [Field F] (a0 a1 a2 a3 w763331 L1 L2 w556393 M0 w064955 M2 w654583 : F)
    (h : a0 + a1 + a2 + a3 = 0) (h3 : a3 ≠ 0) :
    ((w556393 - L1) * (M0 - w064955) - (w763331 - L1) * (w654583 - w064955)) / 2 + a2 / a3 * (((L2 - L1) * (M0 - w064955) - (w763331 -
        L1) * (M2 - w064955)) / 2) =
      (a1 * ((L1 - w556393) * (M0 - w654583) - (w763331 - w556393) * (w064955 - w654583)) / 2 + a2 * ((L2 - w556393) * (M0 - w654583) -
          (w763331 - w556393) * (M2 - w654583)) / 2 -
        a0 * ((w763331 - w556393) * (w064955 - w654583) - (L1 - w556393) * (M0 - w654583)) / 2 - a2 * ((L2 - w556393) * (w064955 - w654583) -
            (L1 - w556393) * (M2 - w654583)) / 2) / a3 := by
  obtain rfl : a0 = -(a1 + a2 + a3) := by linear_combination h
  field_simp
  ring

theorem w529375 {F : Type} [Field F] (u : Fin 4 → F) :
    w023256 u = u ∘ (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 :
      Equiv.Perm (Fin 4)) := by
  funext i
  fin_cases i <;> simp [w023256, Equiv.swap_apply_of_ne_of_ne]

theorem w668326 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    n746359 w (w023256 u) = n746359 w u := by
  rw [w529375, w568055]

theorem w534671 {F : Type} [Field F] (u : Fin 4 → F) :
    ∏ m, w023256 u m = ∏ m, u m := by
  simp [w023256, Fin.prod_univ_four]; ring

theorem w706632 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (hu : w897359 D u) (hn : o153732 D w u < f670928 D w u)
    (hN : ¬ w623087 D w u) :
    w450672 D w δ u = max (max ((f670928 D w u * o153732 D w u) ^ 7)
      (((w (u 0 + u 1) / n746359 w u) ^ 7 * f670928 D w u ^ 2 / v081207 w u ^ 5) ^ 7))
      (max (w541482 D w δ u) (max (v081207 w u * f670928 D w u) (o153732 D w u)) ^ 14) := by
  unfold w450672
  exact w973448 _ _ _ _ _ hn.le
    (w519674 D w u hu.ne (w676916 D w u hu hn hN))

theorem w325633 {F : Type} [Field F] (w : Valuation F Γ) (x y L1 L2 w556393 w064955 M2 w654583 : F)
    (E : Γ) (hx : w (x - ((L1 - w556393) * (M2 - w654583) - (L2 - w556393) * (w064955 - w654583)) / 2) ≤ E)
    (hy : w (y - ((L1 - L2) * (w654583 - M2) - (w556393 - L2) * (w064955 - M2)) / 2) ≤ E) :
    w (x + 1 * y) ≤ E := by
  rw [show x + 1 * y = (x - ((L1 - w556393) * (M2 - w654583) - (L2 - w556393) * (w064955 - w654583)) / 2) +
    (y - ((L1 - L2) * (w654583 - M2) - (w556393 - L2) * (w064955 - M2)) / 2) by ring]
  exact Valuation.map_add_le w hx hy

theorem w812429 {F : Type} [Field F] (w : Valuation F Γ)
    (x y p1 p2 r1 r2 a0 a1 a2 a3 w763331 L1 L2 w556393 M0 w064955 M2 w654583 : F) (E : Γ)
    (h : a0 + a1 + a2 + a3 = 0) (h3 : a3 ≠ 0) (hζ : w (a2 / a3) = 1)
    (ha0 : w a0 ≤ w a3) (w350689 : w a1 ≤ w a3) (w158765 : w a2 ≤ w a3)
    (hx : w (x - ((w556393 - L1) * (M0 - w064955) - (w763331 - L1) * (w654583 - w064955)) / 2) ≤ E)
    (hy : w (y - ((L2 - L1) * (M0 - w064955) - (w763331 - L1) * (M2 - w064955)) / 2) ≤ E)
    (hp1 : w (p1 - ((L1 - w556393) * (M0 - w654583) - (w763331 - w556393) * (w064955 - w654583)) / 2) ≤ E)
    (hp2 : w (p2 - ((L2 - w556393) * (M0 - w654583) - (w763331 - w556393) * (M2 - w654583)) / 2) ≤ E)
    (hr1 : w (r1 - ((w763331 - w556393) * (w064955 - w654583) - (L1 - w556393) * (M0 - w654583)) / 2) ≤ E)
    (w367731 : w (r2 - ((L2 - w556393) * (w064955 - w654583) - (L1 - w556393) * (M2 - w654583)) / 2) ≤ E)
    (w578897 : w (a1 * p1 + a2 * p2) ≤ E * w a3) (w053627 : w (a0 * r1 + a2 * r2) ≤ E * w a3) :
    w (x + a2 / a3 * y) ≤ E := by
  have w759487 := w688382 a0 a1 a2 a3 w763331 L1 L2 w556393 M0 w064955 M2 w654583 h h3
  rw [show x + a2 / a3 * y = (x - ((w556393 - L1) * (M0 - w064955) - (w763331 - L1) * (w654583 - w064955)) / 2) +
      a2 / a3 * (y - ((L2 - L1) * (M0 - w064955) - (w763331 - L1) * (M2 - w064955)) / 2) +
      ((a1 * p1 + a2 * p2) - a1 * (p1 - ((L1 - w556393) * (M0 - w654583) - (w763331 - w556393) * (w064955 - w654583)) / 2) -
        a2 * (p2 - ((L2 - w556393) * (M0 - w654583) - (w763331 - w556393) * (M2 - w654583)) / 2) - (a0 * r1 + a2 * r2) +
        a0 * (r1 - ((w763331 - w556393) * (w064955 - w654583) - (L1 - w556393) * (M0 - w654583)) / 2) +
        a2 * (r2 - ((L2 - w556393) * (w064955 - w654583) - (L1 - w556393) * (M2 - w654583)) / 2)) / a3 by
      linear_combination w759487]
  have hpos : 0 < w a3 := (Valuation.pos_iff w).mpr h3
  refine Valuation.map_add_le w (Valuation.map_add_le w hx ?_) ?_
  · rw [Valuation.map_mul, hζ, one_mul]; exact hy
  · rw [map_div₀, div_le_iff₀ hpos]
    refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_sub_le w
      (Valuation.map_sub_le w (Valuation.map_sub_le w w578897 ?_) ?_) w053627) ?_) ?_
    · exact w177427 w _ _ _ _ w350689 hp1
    · exact w177427 w _ _ _ _ w158765 hp2
    · exact w177427 w _ _ _ _ ha0 hr1
    · exact w177427 w _ _ _ _ w158765 w367731

theorem w186818 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : w851393) (w573381 : w897359 D v)
    (hw : w 2 < 1) (hap : v090508 2 w δ) (hfr : w702175 w δ q) (hn : o153732 D w v < f670928 D w v)
    (hN : ¬ w623087 D w v) : w450672 D w δ (v ∘ Equiv.swap 2 3) = w450672 D w δ v := by
  have w713276 := w573381.ne
  have heq : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using w573381.eq
  have e0 : (v ∘ Equiv.swap 2 3) 0 = v 0 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e1 : (v ∘ Equiv.swap 2 3) 1 = v 1 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e2 : (v ∘ Equiv.swap 2 3) 2 = v 3 := by simp
  have w694113 : (v ∘ Equiv.swap 2 3) 3 = v 2 := by simp
  have hv' : w897359 D (v ∘ Equiv.swap 2 3) := (w710050 D w v (Equiv.swap 2 3)).2.2 w573381
  have hnA : n746359 w (v ∘ Equiv.swap 2 3) = n746359 w v := w568055 w v _
  have hep : f670928 D w (v ∘ Equiv.swap 2 3) = f670928 D w v := (w710050 D w v (Equiv.swap 2 3)).1
  have w298922 : pp D w (v ∘ Equiv.swap 2 3) 0 1 = pp D w v 0 1 := by unfold pp; rw [e0, e1, hnA]
  have w237631 : pp D w (v ∘ Equiv.swap 2 3) 2 3 = pp D w v 2 3 := by
    rw [← w626788 D w v w713276 3 2]; unfold pp; rw [e2, w694113, hnA]
  have hnn : o153732 D w (v ∘ Equiv.swap 2 3) = o153732 D w v := by unfold o153732; rw [w298922, w237631]
  have w890153 : v081207 w (v ∘ Equiv.swap 2 3) = v081207 w v := by
    unfold v081207; rw [e0, e1, e2, w694113, hnA, max_comm (w (v 3))]
  have w728137 : ∏ m, (v ∘ Equiv.swap 2 3) m = ∏ m, v m := by
    rw [Fin.prod_univ_four, Fin.prod_univ_four, e0, e1, e2, w694113]; ring
  have h23 : v 2 + v 3 = -(v 0 + v 1) := by linear_combination heq
  have hN' : ¬ w623087 D w (v ∘ Equiv.swap 2 3) := by
    intro h
    apply hN
    unfold w623087 at h ⊢
    rw [hnn, hep, e0, e1, w694113] at h
    refine ⟨h.1, h.2.1, ?_⟩
    have : w (v 2 + v 3) < w (v 2) := by rw [h23, Valuation.map_neg]; exact h.2.2
    rw [w185208 w (v 2) (v 3) this]; exact h.2.2
  have hn' : o153732 D w (v ∘ Equiv.swap 2 3) < f670928 D w (v ∘ Equiv.swap 2 3) := by
    rw [hnn, hep]; exact hn
  rw [w706632 D w δ _ hv' hn' hN', w706632 D w δ v w573381 hn hN,
    hep, hnn, w890153, hnA, e0, e1]
  suffices hjs : max (w541482 D w δ (v ∘ Equiv.swap 2 3)) (max (v081207 w v * f670928 D w v) (o153732 D w v)) =
      max (w541482 D w δ v) (max (v081207 w v * f670928 D w v) (o153732 D w v)) by rw [hjs]
  have w976298 := w502425 D w v w713276
  unfold w541482
  rw [if_neg hN', if_neg hN, e0, hnA]
  by_cases h0 : w (v 0) = n746359 w v
  · rw [if_pos h0, if_pos h0]
    unfold w648164
    rw [w728137, hnA, e1, e2, w694113]
    refine (w579910 w _ _ _ _ _ _ 1 (by simp) ?_ w976298).symm
    have h1 := w613631 D w δ hap (w713276 1) (w713276 2) (w713276 3)
    have h2 := w613631 D w δ hap (w713276 1) (w713276 3) (w713276 2)
    exact w325633 w _ _ _ _ _ _ _ _ _
      (h1.trans (max_le (w986651 D w v 1 3) (w986651 D w v 2 3)))
      (h2.trans (max_le (w986651 D w v 1 2) (w986651 D w v 3 2)))
  · rw [if_neg h0, if_neg h0]
    have w262220 : w (v 0) < n746359 w v := lt_of_le_of_ne (w591030 w v 0) h0
    have hlt : w (v 0 + v 1) < n746359 w v := by
      by_contra hc
      exact (not_le.mpr hn) (w054432 D w v w573381 (not_lt.mp hc))
    have w242314 : w (v 1) < n746359 w v := by
      refine lt_of_le_of_ne (w591030 w v 1) fun h1 => ?_
      rw [w.map_add_eq_of_lt_right (h1 ▸ w262220)] at hlt
      exact lt_irrefl _ (h1 ▸ hlt)
    have w820277 : w (v 2 + v 3) < n746359 w v := by rw [h23, Valuation.map_neg]; exact hlt
    have w803544 : w (v 2) = n746359 w v ∧ w (v 3) = n746359 w v := by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
        Finset.univ_nonempty (fun i => w (v i))
      change n746359 w v = w (v i) at hi
      fin_cases i <;> simp only [Fin.reduceFinMk, Fin.isValue] at hi
      · exact absurd hi.symm (ne_of_lt w262220)
      · exact absurd hi.symm (ne_of_lt w242314)
      · refine ⟨hi.symm, ?_⟩
        by_contra h3
        have w977972 : w (v 3) < w (v 2) := hi ▸ lt_of_le_of_ne (w591030 w v 3) h3
        rw [w.map_add_eq_of_lt_left w977972, ← hi] at w820277
        exact lt_irrefl _ w820277
      · refine ⟨?_, hi.symm⟩
        by_contra h2
        have h2' : w (v 2) < w (v 3) := hi ▸ lt_of_le_of_ne (w591030 w v 2) h2
        rw [w.map_add_eq_of_lt_right h2', ← hi] at w820277
        exact lt_irrefl _ w820277
    have w570033 : 0 < w (v 3) := (Valuation.pos_iff w).mpr (w713276 3)
    have w986238 : w648164 D w δ (w023256 v) =
        w ((∏ m, v m) * w403562 D δ (v 3 / v 1) (v 0 / v 1) ^ 7) / n746359 w v ^ 4 := by
      unfold w648164; rw [w534671, w668326]; rfl
    have ea' : w648164 D w δ (w023256 (v ∘ Equiv.swap 2 3)) =
        w ((∏ m, v m) * w403562 D δ (v 2 / v 1) (v 0 / v 1) ^ 7) / n746359 w v ^ 4 := by
      unfold w648164; rw [w534671, w668326, w728137, hnA]; rfl
    rw [w986238, ea']
    have hζ : w (v 2 / v 3) = 1 := by
      rw [map_div₀, w803544.1, w803544.2, div_self (w361867 w v w713276 0).ne']
    refine (w579910 w _ _ _ _ _ _ (v 2 / v 3) hζ ?_ w976298).symm
    have w456038 : w (v 1 * w403562 D δ (v 1 / v 3) (v 0 / v 3) + v 2 * w403562 D δ (v 2 / v 3) (v 0 / v 3)) ≤
        w (v 3 * v407895 D (v 0 / v 3)) := by
      have := hA.2.2.1 K F D (v ∘ Equiv.swap 0 2) ((w710050 D w v _).2.2 w573381) w δ q hw hap hfr
        (by rw [w568055]; simpa [Equiv.swap_apply_of_ne_of_ne] using w803544.2)
      simpa [Equiv.swap_apply_of_ne_of_ne] using this.1
    have w475049 : w (v 0 * w403562 D δ (v 0 / v 3) (v 1 / v 3) + v 2 * w403562 D δ (v 2 / v 3) (v 1 / v 3)) ≤
        w (v 3 * v407895 D (v 1 / v 3)) := by
      have := hA.2.2.1 K F D
        (v ∘ (Equiv.swap (0 : Fin 4) 1 * Equiv.swap (0 : Fin 4) 2 : Equiv.Perm (Fin 4)))
        ((w710050 D w v _).2.2 w573381) w δ q hw hap hfr
        (by rw [w568055]; simpa [Equiv.swap_apply_of_ne_of_ne] using w803544.2)
      simpa [Equiv.swap_apply_of_ne_of_ne] using this.1
    have hx := w613631 D w δ hap (w713276 3) (w713276 0) (w713276 1)
    have hy := w613631 D w δ hap (w713276 2) (w713276 0) (w713276 1)
    have w747348 := w613631 D w δ hap (w713276 1) (w713276 0) (w713276 3)
    have w583709 := w613631 D w δ hap (w713276 2) (w713276 0) (w713276 3)
    have c1 := w613631 D w δ hap (w713276 0) (w713276 1) (w713276 3)
    have c2 := w613631 D w δ hap (w713276 2) (w713276 1) (w713276 3)
    have w360284 : ∀ i, w (v i) ≤ w (v 3) := fun i => w803544.2 ▸ w591030 w v i
    have lo := w986651 D w v
    exact w812429 w _ _ _ _ _ _ (v 0) (v 1) (v 2) (v 3) _ _ _ _ _ _ _ _ _ heq (w713276 3) hζ
      (w360284 0) (w360284 1) (w360284 2) (hx.trans (max_le (lo 3 1) (lo 0 1)))
      (hy.trans (max_le (lo 2 1) (lo 0 1))) (w747348.trans (max_le (lo 1 3) (lo 0 3)))
      (w583709.trans (max_le (lo 2 3) (lo 0 3))) (c1.trans (max_le (lo 0 3) (lo 1 3)))
      (c2.trans (max_le (lo 2 3) (lo 1 3)))
      (w456038.trans (by rw [Valuation.map_mul, mul_comm]; exact mul_le_mul' (lo 0 3) le_rfl))
      (w475049.trans (by rw [Valuation.map_mul, mul_comm]; exact mul_le_mul' (lo 1 3) le_rfl))

theorem w279269 (f670928 w733006 w743629 τ j : Γ) (w713276 : w733006 ≤ f670928) (hs1 : w743629 ≤ 1) (hτ : τ ≤ w743629)
    (hs0 : w743629 ≠ 0) (hj : j ≤ max w733006 ((τ / w743629) ^ 7 * (w743629 * f670928))) :
    max ((w743629 * f670928) ^ 6 * j ^ 8) (j ^ 14) ≤ max ((f670928 * w733006) ^ 7) ((τ ^ 7 * f670928 ^ 2 / w743629 ^ 5) ^ 7) := by
  have h0 : 0 < w743629 := zero_lt_iff.2 hs0
  obtain ⟨ρ, rfl⟩ : ∃ ρ, τ = ρ * w743629 := ⟨τ / w743629, (div_mul_cancel₀ τ hs0).symm⟩
  have w653026 : ρ ≤ 1 := by
    have : ρ * w743629 ≤ 1 * w743629 := by rwa [one_mul]
    exact (mul_le_mul_iff_of_pos_right h0).1 this
  have hq : ρ * w743629 / w743629 = ρ := by field_simp
  have hT : ((ρ * w743629) ^ 7 * f670928 ^ 2 / w743629 ^ 5) ^ 7 = (ρ ^ 7) ^ 7 * (w743629 * f670928) ^ 14 := by field_simp
  rw [hq] at hj
  rw [hT]
  have w671154 : w743629 * f670928 ≤ f670928 := by simpa using mul_le_mul_left hs1 f670928
  rcases le_max_iff.1 hj with h | h
  · apply le_max_of_le_left
    apply max_le
    · calc (w743629 * f670928) ^ 6 * j ^ 8 ≤ f670928 ^ 6 * (w733006 ^ 7 * w733006) := by
            rw [← pow_succ]; exact mul_le_mul' (pow_le_pow_left' w671154 6) (pow_le_pow_left' h 8)
        _ ≤ f670928 ^ 6 * (w733006 ^ 7 * f670928) := mul_le_mul_right (mul_le_mul_right w713276 _) _
        _ = (f670928 * w733006) ^ 7 := by field_simp
    · calc j ^ 14 ≤ w733006 ^ 7 * w733006 ^ 7 := by rw [← pow_add]; exact pow_le_pow_left' h 14
        _ ≤ f670928 ^ 7 * w733006 ^ 7 := mul_le_mul_left (pow_le_pow_left' w713276 7) _
        _ = (f670928 * w733006) ^ 7 := (mul_pow _ _ _).symm
  · apply le_max_of_le_right
    have hr : ρ ^ 7 ≤ 1 := pow_le_one' w653026 7
    apply max_le
    · calc (w743629 * f670928) ^ 6 * j ^ 8 ≤ (w743629 * f670928) ^ 6 * (ρ ^ 7 * (w743629 * f670928)) ^ 8 :=
            mul_le_mul_right (pow_le_pow_left' h 8) _
        _ = (ρ ^ 7) ^ 7 * (ρ ^ 7 * (w743629 * f670928) ^ 14) := by field_simp
        _ ≤ (ρ ^ 7) ^ 7 * (1 * (w743629 * f670928) ^ 14) := mul_le_mul_right (mul_le_mul_left hr _) _
        _ = (ρ ^ 7) ^ 7 * (w743629 * f670928) ^ 14 := by rw [one_mul]
    · calc j ^ 14 ≤ (ρ ^ 7 * (w743629 * f670928)) ^ 14 := pow_le_pow_left' h 14
        _ = (ρ ^ 7) ^ 7 * ((ρ ^ 7) ^ 7 * (w743629 * f670928) ^ 14) := by field_simp
        _ ≤ 1 * ((ρ ^ 7) ^ 7 * (w743629 * f670928) ^ 14) := mul_le_mul_left (pow_le_one' hr 7) _
        _ = (ρ ^ 7) ^ 7 * (w743629 * f670928) ^ 14 := one_mul _

theorem w718535 (a c t n w362612 w481471 w685762 w783556 W f670928 w733006 : Γ) (ha : a ≠ 0) (hc : c ≠ 0)
    (hn : n = max a c) (w298922 : a * a * w362612 ^ 7 / n ^ 2 ≤ w733006)
    (w237631 : c * c * w481471 ^ 7 / n ^ 2 ≤ w733006) (w843367 : a * c * w685762 ^ 7 / n ^ 2 ≤ f670928)
    (w692786 : a * c * w783556 ^ 7 / n ^ 2 ≤ f670928) (hr1 : a * w362612 ≤ max (c * w481471) (t * w783556))
    (w367731 : c * w481471 ≤ max (a * w362612) (t * w783556))
    (hW : a * c ^ 2 * W ≤
      max (max (c * a * w362612) (c ^ 2 * w481471)) (max (t * c * w783556) (t * c * w685762))) :
    a * a * c * c * W ^ 7 * n ^ 3 ≤
      max w733006 ((t / n / (min a c / n)) ^ 7 * (min a c / n * f670928)) := by
  have ha0 : 0 < a := zero_lt_iff.2 ha
  have hc0 : 0 < c := zero_lt_iff.2 hc
  have w143865 : n ≠ 0 := (lt_of_lt_of_le ha0 (hn ▸ le_max_left a c)).ne'
  have hm0 : min a c ≠ 0 := by rcases min_choice a c with h | h <;> rw [h] <;> assumption
  have hm : a * c = n * min a c := by
    rcases le_total a c with h | h
    · rw [hn, max_eq_right h, min_eq_left h, mul_comm]
    · rw [hn, max_eq_left h, min_eq_right h]
  have w780183 : ∀ O, a * c * O ^ 7 / n ^ 2 ≤ f670928 → a * c ^ 2 * W ≤ t * c * O →
      a * a * c * c * W ^ 7 * n ^ 3 ≤ (t / n / (min a c / n)) ^ 7 * (min a c / n * f670928) := by
    intro O hO h
    have h1 : a * c * W ≤ t * O := by
      have : a * c * W * c ≤ t * O * c := by
        calc a * c * W * c = a * c ^ 2 * W := by rw [sq]; ac_rfl
          _ ≤ t * c * O := h
          _ = t * O * c := mul_right_comm _ _ _
      exact (mul_le_mul_iff_of_pos_right hc0).1 this
    calc a * a * c * c * W ^ 7 * n ^ 3 = (a * c * W) ^ 7 * n ^ 3 / (a ^ 5 * c ^ 5) := by
          field_simp
      _ ≤ (t * O) ^ 7 * n ^ 3 / (a ^ 5 * c ^ 5) := by gcongr; exact zero_le
      _ = t ^ 7 * (a * c * O ^ 7 / n ^ 2) * n ^ 5 / (a * c) ^ 6 := by field_simp
      _ ≤ t ^ 7 * f670928 * n ^ 5 / (a * c) ^ 6 := by gcongr; exact zero_le
      _ = (t / n / (min a c / n)) ^ 7 * (min a c / n * f670928) := by rw [hm]; field_simp
  have w549969 : n = c → c * W ≤ w362612 → a * a * c * c * W ^ 7 * n ^ 3 ≤ w733006 := by
    intro hnc h
    calc a * a * c * c * W ^ 7 * n ^ 3 = a * a * (c * W) ^ 7 / n ^ 2 := by rw [hnc]; field_simp
      _ ≤ a * a * w362612 ^ 7 / n ^ 2 := by gcongr; exact zero_le
      _ ≤ w733006 := w298922
  have w191938 : n = a → a * W ≤ w481471 → a * a * c * c * W ^ 7 * n ^ 3 ≤ w733006 := by
    intro hna h
    calc a * a * c * c * W ^ 7 * n ^ 3 = c * c * (a * W) ^ 7 / n ^ 2 := by rw [hna]; field_simp
      _ ≤ c * c * w481471 ^ 7 / n ^ 2 := by gcongr; exact zero_le
      _ ≤ w733006 := w237631
  have w929975 : a * c ^ 2 * W ≤ c * a * w362612 → c * W ≤ w362612 := fun h =>
    (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (mul_ne_zero ha hc))).1
      (by calc c * W * (a * c) = a * c ^ 2 * W := by rw [sq]; ac_rfl
            _ ≤ c * a * w362612 := h
            _ = w362612 * (a * c) := by ac_rfl)
  have w010438 : a * c ^ 2 * W ≤ c ^ 2 * w481471 → a * W ≤ w481471 := fun h =>
    (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (pow_ne_zero 2 hc))).1
      (by calc a * W * c ^ 2 = a * c ^ 2 * W := by ac_rfl
            _ ≤ c ^ 2 * w481471 := h
            _ = w481471 * c ^ 2 := mul_comm _ _)
  rcases le_max_iff.1 hW with h | h
  · rcases le_max_iff.1 h with h | h
    · rcases le_total a c with hac | hca
      · exact le_max_of_le_left (w549969 (by rw [hn, max_eq_right hac]) (w929975 h))
      · have hna : n = a := by rw [hn, max_eq_left hca]
        rcases le_max_iff.1 hr1 with r | r
        · refine le_max_of_le_left (w191938 hna (w010438 ?_))
          calc a * c ^ 2 * W ≤ c * a * w362612 := h
            _ = c * (a * w362612) := mul_assoc _ _ _
            _ ≤ c * (c * w481471) := mul_le_mul_right r _
            _ = c ^ 2 * w481471 := by rw [sq, mul_assoc]
        · refine le_max_of_le_right (w780183 w783556 w692786 ?_)
          calc a * c ^ 2 * W ≤ c * a * w362612 := h
            _ = c * (a * w362612) := mul_assoc _ _ _
            _ ≤ c * (t * w783556) := mul_le_mul_right r _
            _ = t * c * w783556 := by ac_rfl
    · rcases le_total c a with hca | hac
      · exact le_max_of_le_left (w191938 (by rw [hn, max_eq_left hca]) (w010438 h))
      · have hnc : n = c := by rw [hn, max_eq_right hac]
        rcases le_max_iff.1 w367731 with r | r
        · refine le_max_of_le_left (w549969 hnc (w929975 ?_))
          calc a * c ^ 2 * W ≤ c ^ 2 * w481471 := h
            _ = c * (c * w481471) := by rw [sq, mul_assoc]
            _ ≤ c * (a * w362612) := mul_le_mul_right r _
            _ = c * a * w362612 := (mul_assoc _ _ _).symm
        · refine le_max_of_le_right (w780183 w783556 w692786 ?_)
          calc a * c ^ 2 * W ≤ c ^ 2 * w481471 := h
            _ = c * (c * w481471) := by rw [sq, mul_assoc]
            _ ≤ c * (t * w783556) := mul_le_mul_right r _
            _ = t * c * w783556 := by ac_rfl
  · rcases le_max_iff.1 h with h | h
    · exact le_max_of_le_right (w780183 w783556 w692786 h)
    · exact le_max_of_le_right (w780183 w685762 w843367 h)

theorem w405714 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : x * D y - y * D x = -(x * y * v407895 D (x / y)) := by
  unfold v407895; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; ring

theorem w536064 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : v407895 D (y / x) = -v407895 D (x / y) := by
  unfold v407895; rw [Derivation.leibniz_div, Derivation.leibniz_div]; simp only [smul_eq_mul]
  field_simp; ring

theorem w992141 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (hs : u 0 + u 1 + u 2 + u 3 = 0) (w713276 : ∀ i, u i ≠ 0) :
    u 0 * v407895 D (u 0 / u 1) + u 2 * v407895 D (u 2 / u 3) + (u 0 + u 1) * v407895 D (u 1 / u 3) = 0 := by
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hs, map_zero]
  have h0 := w713276 0
  have h1 := w713276 1
  have h2 := w713276 2
  have h3 := w713276 3
  have key : u 0 * v407895 D (u 0 / u 1) + u 2 * v407895 D (u 2 / u 3) + (u 0 + u 1) * v407895 D (u 1 / u 3) =
      (D (u 0) + D (u 1) + D (u 2) + D (u 3)) - D (u 3) / u 3 * (u 0 + u 1 + u 2 + u 3) := by
    unfold v407895; simp only [Derivation.leibniz_div, smul_eq_mul]; field_simp; ring
  rw [key, hD, hs]; simp

theorem w887658 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (X S Z Z' : F) (hX : X ≠ 0) (hS : S ≠ 0) (w512847 : Z ≠ 0) (hZ' : Z' ≠ 0)
    (h2 : (2 : F) ≠ 0) (hsum : Z' = -S - Z) :
    2 * X ^ 2 * (S * w403562 D δ (X / Z') (S / Z') / (X * Z') * Z' ^ 2 +
      S * w403562 D δ (X / Z) (S / Z) / (X * Z) * Z ^ 2) =
    (δ Z' + δ S + δ Z) * (S * D X - X * D S)
      - (δ X - X / Z * δ Z - Z * δ (X / Z)) * (Z * D S - S * D Z)
      + (δ S - S / Z * δ Z - Z * δ (S / Z)) * (Z * D X - X * D Z)
      - (δ X - X / Z' * δ Z' - Z' * δ (X / Z')) * (Z' * D S - S * D Z')
      + (δ S - S / Z' * δ Z' - Z' * δ (S / Z')) * (Z' * D X - X * D Z') := by
  subst hsum
  unfold w403562 symbol
  simp only [Derivation.leibniz_div, smul_eq_mul, map_sub, map_neg]
  field_simp
  ring

theorem w874216 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) (y z : F) : w (δ (-(y + z)) + δ y + δ z) ≤ w 2 * max (w y) (w z) := by
  have h0 : δ 0 = 0 := by
    have h := hap.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h
    have h' := (Valuation.zero_iff w).1 (le_antisymm h zero_le)
    linear_combination -h'
  have h1 := hap.add (-(y + z)) (y + z)
  have h2 := hap.add y z
  rw [neg_add_cancel, h0, Valuation.map_neg, max_self] at h1
  simp only [Nat.cast_ofNat] at h1 h2
  have e : δ (-(y + z)) + δ y + δ z =
      -(0 - δ (-(y + z)) - δ (y + z)) - (δ (y + z) - δ y - δ z) := by ring
  rw [e]
  refine Valuation.map_sub_le w ?_ h2
  rw [Valuation.map_neg]
  exact h1.trans (mul_le_mul_right (Valuation.map_add w y z) _)

theorem w333671 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) (X Z : F) (w512847 : Z ≠ 0) :
    w (δ X - X / Z * δ Z - Z * δ (X / Z)) ≤ w 2 * w X := by
  have h := hap.mul (X / Z) Z
  rw [div_mul_cancel₀ X w512847, map_div₀, div_mul_cancel₀ _ ((Valuation.ne_zero_iff w).2 w512847)] at h
  simpa using h

theorem w081811 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  unfold n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem w079644 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : w851393) (w573381 : w897359 D v)
    (hw : w 2 < 1) (hap : v090508 2 w δ) (hfr : w702175 w δ q) (hn : o153732 D w v < f670928 D w v)
    (hN : w623087 D w v) : w450672 D w δ (v ∘ Equiv.swap 2 3) = w450672 D w δ v := by
  have hs : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using w573381.eq
  obtain ⟨hn', w254759, w214862⟩ := hN
  have w713276 := w573381.ne
  have hS0 : v 0 + v 1 ≠ 0 := w573381.off 0 1 (by decide)
  have e0 : (v ∘ Equiv.swap 2 3) 0 = v 0 := by simp [Equiv.swap_apply_def]
  have e1 : (v ∘ Equiv.swap 2 3) 1 = v 1 := by simp [Equiv.swap_apply_def]
  have e2 : (v ∘ Equiv.swap 2 3) 2 = v 3 := by simp
  have w694113 : (v ∘ Equiv.swap 2 3) 3 = v 2 := by simp
  have hw01 : w (v 0) = w (v 1) := by
    by_contra h
    have := Valuation.map_add_of_distinct_val w h
    rw [this] at w254759
    exact (not_lt.2 (le_max_right _ _)) w254759
  have w377578 : v 2 + v 3 = -(v 0 + v 1) := by linear_combination hs
  have w803544 : w (v 2) = w (v 3) := by
    by_contra h
    have := Valuation.map_add_of_distinct_val w h
    rw [w377578, Valuation.map_neg] at this
    rw [this] at w214862
    exact (not_lt.2 (le_max_right _ _)) w214862
  have ha : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (w713276 1)
  have hc : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (w713276 3)
  have hnA : n746359 w v = max (w (v 1)) (w (v 3)) := by
    unfold n746359
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      fin_cases i <;> simp [hw01, w803544]
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  have w143865 : n746359 w v ≠ 0 := by
    rw [hnA]; exact (lt_of_lt_of_le (zero_lt_iff.2 ha) (le_max_left _ _)).ne'
  have w152756 : n746359 w (v ∘ Equiv.swap 2 3) = n746359 w v := w081811 w v _
  have w358315 : f670928 D w (v ∘ Equiv.swap 2 3) = f670928 D w v := (w710050 D w v _).1
  have hpp : ∀ (u : Fin 4 → F) (i j : Fin 4),
      pp D w u i j = w (u i) * w (u j) * w (v407895 D (u i / u j)) ^ 7 / n746359 w u ^ 2 := by
    intro u i j; unfold pp; rw [map_mul, map_mul, map_pow]
  have w758108 : w (v407895 D (v 3 / v 2)) = w (v407895 D (v 2 / v 3)) := by
    rw [w536064 D (v 2) (v 3) (w713276 2) (w713276 3), Valuation.map_neg]
  have hnn' : o153732 D w (v ∘ Equiv.swap 2 3) = o153732 D w v := by
    unfold o153732; simp only [hpp]; rw [w152756, e0, e1, e2, w694113, w758108, mul_comm (w (v 3))]
  have w553095 : v081207 w (v ∘ Equiv.swap 2 3) = v081207 w v := by
    unfold v081207; rw [w152756, e0, e1, e2, w694113, max_comm (w (v 3))]
  have w890153 : v081207 w v = min (w (v 1)) (w (v 3)) / n746359 w v := by
    unfold v081207; rw [hw01, w803544, max_self, max_self]
  have hN' : w623087 D w (v ∘ Equiv.swap 2 3) := by
    refine ⟨by rw [hnn', w358315]; exact hn', ?_, ?_⟩
    · rw [e0, e1]; exact w254759
    · rw [e0, e1, w694113, w803544]; exact w214862
  have hjs : w541482 D w δ v = w (v 1) * w (v 1) * w (v 3) * w (v 3) * w (w793085 D δ v) ^ 7 *
      n746359 w v ^ 3 := by
    unfold w541482; rw [if_pos ⟨hn', w254759, w214862⟩, Fin.prod_univ_four]; simp only [map_mul, map_pow]
    rw [hw01, w803544]
  have w655721 : w541482 D w δ (v ∘ Equiv.swap 2 3) = w (v 1) * w (v 1) * w (v 3) * w (v 3) *
      w (w793085 D δ (v ∘ Equiv.swap 2 3)) ^ 7 * n746359 w v ^ 3 := by
    unfold w541482; rw [if_pos hN', Fin.prod_univ_four]; simp only [map_mul, map_pow]
    rw [e0, e1, e2, w694113, hw01, w803544, w152756]
  have hJ' : w793085 D δ (v ∘ Equiv.swap 2 3) =
      (v 0 + v 1) * w403562 D δ (v 1 / v 2) ((v 0 + v 1) / v 2) / (v 1 * v 2) := by
    unfold w793085; rw [e0, e1, w694113]
  have w513829 : w793085 D δ v = (v 0 + v 1) * w403562 D δ (v 1 / v 3) ((v 0 + v 1) / v 3) / (v 1 * v 3) := rfl
  have h2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at h
  have w503105 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have w759487 := w887658 D δ (v 1) (v 0 + v 1) (v 3) (v 2) (w713276 1) hS0 (w713276 3) (w713276 2) h2
    (by linear_combination hs)
  rw [← hJ', ← w513829] at w759487
  have w986290 : (v 0 + v 1) * D (v 1) - v 1 * D (v 0 + v 1) = -(v 0 * v 1 * v407895 D (v 0 / v 1)) := by
    rw [← w405714 D _ _ (w713276 0) (w713276 1), map_add]; ring
  have w047565 : v 0 + v 1 = -(v 2 + v 3) := by linear_combination hs
  have w480103 : v 3 * D (v 0 + v 1) - (v 0 + v 1) * D (v 3) = -(v 2 * v 3 * v407895 D (v 2 / v 3)) := by
    rw [← w405714 D _ _ (w713276 2) (w713276 3), w047565]; simp only [map_neg, map_add]; ring
  have w227430 : v 3 * D (v 1) - v 1 * D (v 3) = v 1 * v 3 * v407895 D (v 1 / v 3) := by
    linear_combination -(w405714 D _ _ (w713276 1) (w713276 3))
  have w538700 : v 2 * D (v 0 + v 1) - (v 0 + v 1) * D (v 2) = v 2 * v 3 * v407895 D (v 2 / v 3) := by
    have h := w405714 D _ _ (w713276 2) (w713276 3)
    rw [w047565]; simp only [map_neg, map_add]; linear_combination -h
  have w903376 : v 2 * D (v 1) - v 1 * D (v 2) = v 1 * v 2 * v407895 D (v 1 / v 2) := by
    linear_combination -(w405714 D _ _ (w713276 1) (w713276 2))
  rw [w986290, w480103, w227430, w538700, w903376] at w759487
  have hk := w874216 w δ hap (v 0 + v 1) (v 3)
  rw [show -(v 0 + v 1 + v 3) = v 2 by linear_combination -hs, max_eq_right w214862.le] at hk
  have hm1 := w333671 w δ hap (v 1) (v 3) (w713276 3)
  have w304552 := w333671 w δ hap (v 0 + v 1) (v 3) (w713276 3)
  have w293533 := w333671 w δ hap (v 1) (v 2) (w713276 2)
  have w741462 := w333671 w δ hap (v 0 + v 1) (v 2) (w713276 2)
  set w744042 := w793085 D δ (v ∘ Equiv.swap 2 3) * v 2 ^ 2 + w793085 D δ v * v 3 ^ 2 with w962639
  have hG : w (2 * v 1 ^ 2 * w744042) ≤ w 2 * (w (v 1) * max (max (w (v 3) * w (v 1) *
      w (v407895 D (v 0 / v 1))) (w (v 3) ^ 2 * w (v407895 D (v 2 / v 3))))
      (max (w (v 0 + v 1) * w (v 3) * w (v407895 D (v 1 / v 3)))
        (w (v 0 + v 1) * w (v 3) * w (v407895 D (v 1 / v 2))))) := by
    rw [w759487]
    refine Valuation.map_add_le w (Valuation.map_sub_le w (Valuation.map_add_le w
      (Valuation.map_sub_le w ?_ ?_) ?_) ?_) ?_
    · rw [map_mul, Valuation.map_neg, map_mul, map_mul, hw01]
      calc _ ≤ (w 2 * w (v 3)) * (w (v 1) * w (v 1) * w (v407895 D (v 0 / v 1))) :=
            mul_le_mul_left hk _
        _ = w 2 * (w (v 1) * (w (v 3) * w (v 1) * w (v407895 D (v 0 / v 1)))) := by ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_left (le_max_left _ _)) _) _
    · rw [map_mul, Valuation.map_neg, map_mul, map_mul, w803544]
      calc _ ≤ (w 2 * w (v 1)) * (w (v 3) * w (v 3) * w (v407895 D (v 2 / v 3))) :=
            mul_le_mul_left hm1 _
        _ = w 2 * (w (v 1) * (w (v 3) ^ 2 * w (v407895 D (v 2 / v 3)))) := by rw [sq]; ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_left (le_max_right _ _)) _) _
    · rw [map_mul, map_mul, map_mul]
      calc _ ≤ (w 2 * w (v 0 + v 1)) * (w (v 1) * w (v 3) * w (v407895 D (v 1 / v 3))) :=
            mul_le_mul_left w304552 _
        _ = w 2 * (w (v 1) * (w (v 0 + v 1) * w (v 3) * w (v407895 D (v 1 / v 3)))) := by ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_right (le_max_left _ _)) _) _
    · rw [map_mul, map_mul, map_mul, w803544]
      calc _ ≤ (w 2 * w (v 1)) * (w (v 3) * w (v 3) * w (v407895 D (v 2 / v 3))) :=
            mul_le_mul_left w293533 _
        _ = w 2 * (w (v 1) * (w (v 3) ^ 2 * w (v407895 D (v 2 / v 3)))) := by rw [sq]; ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_left (le_max_right _ _)) _) _
    · rw [map_mul, map_mul, map_mul, w803544]
      calc _ ≤ (w 2 * w (v 0 + v 1)) * (w (v 1) * w (v 3) * w (v407895 D (v 1 / v 2))) :=
            mul_le_mul_left w741462 _
        _ = w 2 * (w (v 1) * (w (v 0 + v 1) * w (v 3) * w (v407895 D (v 1 / v 2)))) := by ac_rfl
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right
            (le_max_of_le_right (le_max_right _ _)) _) _
  set R := max (max (w (v 3) * w (v 1) * w (v407895 D (v 0 / v 1)))
      (w (v 3) ^ 2 * w (v407895 D (v 2 / v 3))))
      (max (w (v 0 + v 1) * w (v 3) * w (v407895 D (v 1 / v 3)))
        (w (v 0 + v 1) * w (v 3) * w (v407895 D (v 1 / v 2)))) with hR
  have hSig : w (v 1) * w w744042 ≤ R := by
    have e : w (2 * v 1 ^ 2 * w744042) = w (v 1) * w w744042 * (w 2 * w (v 1)) := by
      rw [map_mul, map_mul, map_pow, sq]; ac_rfl
    have hG' : w (v 1) * w w744042 * (w 2 * w (v 1)) ≤ R * (w 2 * w (v 1)) := by
      rw [← e]; exact hG.trans (le_of_eq (by ac_rfl))
    exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (mul_ne_zero w503105 ha))).1 hG'
  by_cases w619423 : R < w (v 1) * (w (w793085 D δ v) * w (v 3) ^ 2)
  · have hlt : w w744042 < w (w793085 D δ v * v 3 ^ 2) := by
      rw [map_mul, map_pow]
      by_contra hc'
      rw [not_lt] at hc'
      exact absurd (lt_of_le_of_lt ((mul_le_mul_right hc' _).trans hSig) w619423) (lt_irrefl _)
    have heq := Valuation.map_eq_of_sub_lt w (x := -(w793085 D δ v * v 3 ^ 2))
      (y := w793085 D δ (v ∘ Equiv.swap 2 3) * v 2 ^ 2)
      (by rw [sub_neg_eq_add, Valuation.map_neg]; exact hlt)
    rw [Valuation.map_neg, map_mul, map_mul, map_pow, map_pow, w803544] at heq
    have w012486 : w (w793085 D δ (v ∘ Equiv.swap 2 3)) = w (w793085 D δ v) :=
      mul_right_cancel₀ (pow_ne_zero 2 hc) heq
    unfold w450672
    rw [w655721, hjs, w012486, w358315, hnn', w553095, w152756, e0, e1]
  · rw [not_lt] at w619423
    have hW : w (v 1) * w (v 3) ^ 2 * w (w793085 D δ v) ≤ R := by
      calc _ = w (v 1) * (w (w793085 D δ v) * w (v 3) ^ 2) := by ac_rfl
        _ ≤ R := w619423
    have hW' : w (v 1) * w (v 3) ^ 2 * w (w793085 D δ (v ∘ Equiv.swap 2 3)) ≤ R := by
      have h := Valuation.map_sub w w744042 (w793085 D δ v * v 3 ^ 2)
      have e : w744042 - w793085 D δ v * v 3 ^ 2 = w793085 D δ (v ∘ Equiv.swap 2 3) * v 2 ^ 2 := by
        rw [w962639]; ring
      rw [e] at h
      simp only [map_mul, map_pow] at h
      rw [w803544] at h
      rcases le_max_iff.1 h with h | h
      · calc _ = w (v 1) * (w (w793085 D δ (v ∘ Equiv.swap 2 3)) * w (v 3) ^ 2) := by ac_rfl
          _ ≤ w (v 1) * w w744042 := mul_le_mul_right h _
          _ ≤ R := hSig
      · calc _ = w (v 1) * (w (w793085 D δ (v ∘ Equiv.swap 2 3)) * w (v 3) ^ 2) := by ac_rfl
          _ ≤ w (v 1) * (w (w793085 D δ v) * w (v 3) ^ 2) := mul_le_mul_right h _
          _ ≤ R := w619423
    have w298922 : w (v 1) * w (v 1) * w (v407895 D (v 0 / v 1)) ^ 7 / n746359 w v ^ 2 ≤ o153732 D w v := by
      unfold o153732; rw [hpp, hpp, hw01]; exact le_max_left _ _
    have w237631 : w (v 3) * w (v 3) * w (v407895 D (v 2 / v 3)) ^ 7 / n746359 w v ^ 2 ≤ o153732 D w v := by
      unfold o153732; rw [hpp, hpp, hw01, w803544]; exact le_max_right _ _
    have w843367 : w (v 1) * w (v 3) * w (v407895 D (v 1 / v 2)) ^ 7 / n746359 w v ^ 2 ≤ f670928 D w v :=
      calc _ = pp D w v 1 2 := by rw [hpp, w803544]
        _ ≤ f670928 D w v := Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w v p.1 p.2)
            (Finset.mem_univ ((1 : Fin 4), (2 : Fin 4)))
    have w692786 : w (v 1) * w (v 3) * w (v407895 D (v 1 / v 3)) ^ 7 / n746359 w v ^ 2 ≤ f670928 D w v :=
      calc _ = pp D w v 1 3 := by rw [hpp]
        _ ≤ f670928 D w v := Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w v p.1 p.2)
            (Finset.mem_univ ((1 : Fin 4), (3 : Fin 4)))
    have hrel := w992141 D v hs w713276
    have hr1 : w (v 1) * w (v407895 D (v 0 / v 1)) ≤
        max (w (v 3) * w (v407895 D (v 2 / v 3))) (w (v 0 + v 1) * w (v407895 D (v 1 / v 3))) := by
      have h : w (v 0 * v407895 D (v 0 / v 1)) ≤ max (w (v 2 * v407895 D (v 2 / v 3)))
          (w ((v 0 + v 1) * v407895 D (v 1 / v 3))) := by
        rw [show v 0 * v407895 D (v 0 / v 1) = -(v 2 * v407895 D (v 2 / v 3) +
          (v 0 + v 1) * v407895 D (v 1 / v 3)) by linear_combination hrel, Valuation.map_neg]
        exact Valuation.map_add w _ _
      simp only [map_mul] at h; rw [hw01, w803544] at h; exact h
    have w367731 : w (v 3) * w (v407895 D (v 2 / v 3)) ≤
        max (w (v 1) * w (v407895 D (v 0 / v 1))) (w (v 0 + v 1) * w (v407895 D (v 1 / v 3))) := by
      have h : w (v 2 * v407895 D (v 2 / v 3)) ≤ max (w (v 0 * v407895 D (v 0 / v 1)))
          (w ((v 0 + v 1) * v407895 D (v 1 / v 3))) := by
        rw [show v 2 * v407895 D (v 2 / v 3) = -(v 0 * v407895 D (v 0 / v 1) +
          (v 0 + v 1) * v407895 D (v 1 / v 3)) by linear_combination hrel, Valuation.map_neg]
        exact Valuation.map_add w _ _
      simp only [map_mul] at h; rw [hw01, w803544] at h; exact h
    have hb := w718535 (w (v 1)) (w (v 3)) (w (v 0 + v 1)) (n746359 w v) _ _ _ _ _
      (f670928 D w v) (o153732 D w v) ha hc hnA w298922 w237631 w843367 w692786 hr1 w367731 hW
    have hb' := w718535 (w (v 1)) (w (v 3)) (w (v 0 + v 1)) (n746359 w v) _ _ _ _ _
      (f670928 D w v) (o153732 D w v) ha hc hnA w298922 w237631 w843367 w692786 hr1 w367731 hW'
    have hs1 : v081207 w v ≤ 1 := by
      rw [w890153, div_le_iff₀ (zero_lt_iff.2 w143865), one_mul, hnA]; exact min_le_max
    have hτ : w (v 0 + v 1) / n746359 w v ≤ v081207 w v := by
      rw [w890153, div_le_div_iff₀ (zero_lt_iff.2 w143865) (zero_lt_iff.2 w143865)]
      exact mul_le_mul_left (le_min w254759.le w214862.le) _
    have hs0 : v081207 w v ≠ 0 := by
      rw [w890153]; refine div_ne_zero ?_ w143865
      rcases min_choice (w (v 1)) (w (v 3)) with h | h <;> rw [h] <;> assumption
    have hab := w279269 (f670928 D w v) (o153732 D w v) (v081207 w v) (w (v 0 + v 1) / n746359 w v)
      (w541482 D w δ v) hn'.le hs1 hτ hs0 (by rw [hjs, w890153]; exact hb)
    have hab' := w279269 (f670928 D w v) (o153732 D w v) (v081207 w v) (w (v 0 + v 1) / n746359 w v)
      (w541482 D w δ (v ∘ Equiv.swap 2 3)) hn'.le hs1 hτ hs0 (by rw [w655721, w890153]; exact hb')
    unfold w450672
    rw [w358315, hnn', w553095, w152756, e0, e1, max_eq_left hab, max_eq_left hab']

theorem w555850 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : v407895 D (x / y) = D x / x - D y / y := by
  unfold v407895
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem w026211 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (x * y * v407895 D (x / y) ^ 7) = w (y * x * v407895 D (y / x) ^ 7) := by
  rw [w555850 D x y hx hy, w555850 D y x hy hx]
  have h : (D y / y - D x / x) ^ 7 = -((D x / x - D y / y) ^ 7) := by ring
  rw [h, mul_neg, Valuation.map_neg, mul_comm y x]

theorem w454169 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a b c d : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hs : a + b + c + d = 0) (W : Γ) (hW : W ≠ 0) (w437021 : w a ≤ W) (w994756 : w b ≤ W)
    (w673740 : w c ≤ W) (w163277 : w d ≤ W) (hab : W ≤ w (a + b)) :
    w (a * c * v407895 D (a / c) ^ 7) ≤ w (a * b * v407895 D (a / b) ^ 7) ∨
      w (a * c * v407895 D (a / c) ^ 7) ≤ w (c * d * v407895 D (c / d) ^ 7) := by
  have w759487 : (a + b) * v407895 D (a / c) = b * v407895 D (a / b) + d * v407895 D (c / d) := by
    rw [w555850 D a c ha hc, w555850 D a b ha hb, w555850 D c d hc hd]
    have h0 : D a + D b + D c + D d = 0 := by rw [← map_add, ← map_add, ← map_add, hs, map_zero]
    have hA : a * (D a / a) = D a := mul_div_cancel₀ _ ha
    have hB : b * (D b / b) = D b := mul_div_cancel₀ _ hb
    have hC : c * (D c / c) = D c := mul_div_cancel₀ _ hc
    have hD : d * (D d / d) = D d := mul_div_cancel₀ _ hd
    linear_combination hA + hB + hC + hD + h0 - (D c / c) * hs
  have w573381 : w (a + b) * w (v407895 D (a / c)) ≤
      max (w b * w (v407895 D (a / b))) (w d * w (v407895 D (c / d))) := by
    rw [← map_mul, w759487, ← map_mul, ← map_mul]
    exact w.map_add _ _
  have w971262 : W ^ 7 ≠ 0 := pow_ne_zero _ hW
  have cancel : ∀ x y : Γ, x * W ^ 7 ≤ y * W ^ 7 → x ≤ y := fun x y h => by
    calc x = x * W ^ 7 * (W ^ 7)⁻¹ := (mul_inv_cancel_right₀ w971262 x).symm
      _ ≤ y * W ^ 7 * (W ^ 7)⁻¹ := mul_le_mul_left h _
      _ = y := mul_inv_cancel_right₀ w971262 y
  simp only [map_mul, map_pow]
  rcases le_max_iff.mp (le_trans (mul_le_mul_left hab _) w573381) with h1 | h1
  · left
    apply cancel
    calc w a * w c * w (v407895 D (a / c)) ^ 7 * W ^ 7
        = w a * w c * (W * w (v407895 D (a / c))) ^ 7 := by
          rw [mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w a * w c * (w b * w (v407895 D (a / b))) ^ 7 := mul_le_mul_right (pow_le_pow_left' h1 7) _
      _ = w a * w b * w (v407895 D (a / b)) ^ 7 * (w c * w b ^ 6) := by
          rw [mul_pow, pow_succ (w b) 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w a * w b * w (v407895 D (a / b)) ^ 7 * W ^ 7 := by
          apply mul_le_mul_right _ _
          rw [pow_succ W 6, mul_comm (W ^ 6) W]
          exact mul_le_mul' w673740 (pow_le_pow_left' w994756 6)
  · right
    apply cancel
    calc w a * w c * w (v407895 D (a / c)) ^ 7 * W ^ 7
        = w a * w c * (W * w (v407895 D (a / c))) ^ 7 := by
          rw [mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w a * w c * (w d * w (v407895 D (c / d))) ^ 7 := mul_le_mul_right (pow_le_pow_left' h1 7) _
      _ = w c * w d * w (v407895 D (c / d)) ^ 7 * (w a * w d ^ 6) := by
          rw [mul_pow, pow_succ (w d) 6]; simp only [mul_comm, mul_left_comm, mul_assoc]
      _ ≤ w c * w d * w (v407895 D (c / d)) ^ 7 * W ^ 7 := by
          apply mul_le_mul_right _ _
          rw [pow_succ W 6, mul_comm (W ^ 6) W]
          exact mul_le_mul' w437021 (pow_le_pow_left' w163277 6)

theorem w228669 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (w573381 : w897359 D v) (hn : o153732 D w v < f670928 D w v) :
    w (v 0 + v 1) < n746359 w v := by
  by_contra w112245
  rw [not_lt] at w112245
  have h4 : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using w573381.eq
  have hi : ∀ i, w (v i) ≤ n746359 w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hW : n746359 w v ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (w573381.ne 0))) (hi 0)).ne'
  have hsq : 0 < n746359 w v ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hW)
  have w659897 : n746359 w v ≤ w (v 1 + v 0) := by rwa [add_comm]
  have w249091 : n746359 w v ≤ w (v 2 + v 3) := by
    rwa [show v 2 + v 3 = -(v 0 + v 1) by linear_combination h4, Valuation.map_neg]
  have w447567 : n746359 w v ≤ w (v 3 + v 2) := by rwa [add_comm]
  have hsym : ∀ i j, pp D w v i j = pp D w v j i := fun i j => by
    unfold pp
    rw [w026211 D w (v i) (v j) (w573381.ne i) (w573381.ne j)]
  have w254759 : pp D w v 0 1 ≤ o153732 D w v := le_max_left _ _
  have h23 : pp D w v 2 3 ≤ o153732 D w v := le_max_right _ _
  have w754179 : pp D w v 1 0 ≤ o153732 D w v := by rw [hsym]; exact w254759
  have h32 : pp D w v 3 2 ≤ o153732 D w v := by rw [hsym]; exact h23
  have w869464 : ∀ a b c d : Fin 4, v a + v b + v c + v d = 0 → n746359 w v ≤ w (v a + v b) →
      pp D w v a b ≤ o153732 D w v → pp D w v c d ≤ o153732 D w v → pp D w v a c ≤ o153732 D w v := by
    intro a b c d hs hab hb hd
    rcases w454169 D w (v a) (v b) (v c) (v d) (w573381.ne a) (w573381.ne b) (w573381.ne c) (w573381.ne d)
      hs (n746359 w v) hW (hi a) (hi b) (hi c) (hi d) hab with h | h
    · exact le_trans ((div_le_div_iff_of_pos_right hsq).mpr h) hb
    · exact le_trans ((div_le_div_iff_of_pos_right hsq).mpr h) hd
  have hdiag : ∀ i, pp D w v i i ≤ o153732 D w v := fun i => by
    simp [pp, v407895, div_self (w573381.ne i)]
  have w264725 : ∀ c ∈ (Finset.univ : Finset (Fin 4 × Fin 4)), pp D w v c.1 c.2 ≤ o153732 D w v := by
    rintro ⟨i, j⟩ -
    fin_cases i <;> fin_cases j
    · exact hdiag 0
    · exact w254759
    · exact w869464 0 1 2 3 (by linear_combination h4) w112245 w254759 h23
    · exact w869464 0 1 3 2 (by linear_combination h4) w112245 w254759 h32
    · exact w754179
    · exact hdiag 1
    · exact w869464 1 0 2 3 (by linear_combination h4) w659897 w754179 h23
    · exact w869464 1 0 3 2 (by linear_combination h4) w659897 w754179 h32
    · exact w869464 2 3 0 1 (by linear_combination h4) w249091 h23 w254759
    · exact w869464 2 3 1 0 (by linear_combination h4) w249091 h23 w754179
    · exact hdiag 2
    · exact h23
    · exact w869464 3 2 0 1 (by linear_combination h4) w447567 h32 w254759
    · exact w869464 3 2 1 0 (by linear_combination h4) w447567 h32 w754179
    · exact h32
    · exact hdiag 3
  exact absurd (Finset.sup_le w264725) (not_le.mpr hn)

theorem w039666 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : w851393) (w573381 : w897359 D v)
    (hw : w 2 < 1) (hap : v090508 2 w δ) (hfr : w702175 w δ q) (hn : o153732 D w v < f670928 D w v)
    (hN : ¬ w623087 D w v) : w450672 D w δ (w023256 v) = w450672 D w δ v := by
  have h4 : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using w573381.eq
  have hi : ∀ i, w (v i) ≤ n746359 w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have w081952 := w228669 D w v w573381 hn
  have w288949 : w023256 v 0 = v 2 := rfl
  have w834250 : w023256 v 1 = v 3 := rfl
  have w052916 : w023256 v 2 = v 0 := rfl
  have w726533 : w023256 v 3 = v 1 := rfl
  have w824370 : w023256 (w023256 v) = v := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨σ, w063764⟩ : ∃ σ : Equiv.Perm (Fin 4), w023256 v = v ∘ σ := by
    refine ⟨Equiv.swap 0 2 * Equiv.swap 1 3, ?_⟩
    funext i
    fin_cases i <;> simp [w023256, Equiv.swap_apply_def]
  have hnA : n746359 w (w023256 v) = n746359 w v := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        fin_cases i
        · exact hi 2
        · exact hi 3
        · exact hi 0
        · exact hi 1
    · exact Finset.sup_le fun i _ => by
        have h : ∀ j, w (w023256 v j) ≤ n746359 w (w023256 v) := fun j =>
          Finset.le_sup (f := fun j => w (w023256 v j)) (Finset.mem_univ j)
        fin_cases i
        · exact h 2
        · exact h 3
        · exact h 0
        · exact h 1
  have hpp : ∀ i j, pp D w (w023256 v) i j = pp D w v (σ i) (σ j) := fun i j => by
    unfold pp
    rw [hnA, w063764]
    rfl
  have hep : f670928 D w (w023256 v) = f670928 D w v := by
    unfold f670928
    apply le_antisymm
    · refine Finset.sup_le fun c _ => ?_
      rw [hpp]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
        (Finset.mem_univ (σ c.1, σ c.2))
    · refine Finset.sup_le fun c _ => ?_
      have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (w023256 v) c.1 c.2)
        (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
      simpa [hpp] using h
  have hnn : o153732 D w (w023256 v) = o153732 D w v := by
    simp only [o153732, pp, hnA, w288949, w834250, w052916, w726533]
    exact max_comm _ _
  have w890153 : v081207 w (w023256 v) = v081207 w v := by
    simp only [v081207, hnA, w288949, w834250, w052916, w726533]
    rw [min_comm]
  have hs : w (w023256 v 0 + w023256 v 1) = w (v 0 + v 1) := by
    rw [w288949, w834250, show v 2 + v 3 = -(v 0 + v 1) by linear_combination h4, Valuation.map_neg]
  have w984532 : ¬ w623087 D w (w023256 v) := by
    rintro ⟨-, h1, h2⟩
    rw [hs, w834250] at h1
    rw [hs, w726533] at h2
    exact hN ⟨hn, h2, h1⟩
  have w574403 : w (v 1) ≤ w (v 0 + v 1) ∨ w (v 3) ≤ w (v 0 + v 1) := by
    by_contra h
    rw [not_or, not_le, not_le] at h
    exact hN ⟨hn, h.1, h.2⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (v i))
  have hm' : n746359 w v = w (v m) := hm
  have hjs : w541482 D w δ (w023256 v) = w541482 D w δ v := by
    unfold w541482
    simp only [hN, w984532, w288949, hnA, ↓reduceIte]
    rcases w574403 with h | h
    · have h0 : w (v 0) < n746359 w v := by
        refine lt_of_le_of_lt ?_ w081952
        have e := w.map_sub (v 0 + v 1) (v 1)
        rw [add_sub_cancel_right] at e
        exact le_trans e (max_le le_rfl h)
      have h2 : w (v 2) = n746359 w v := by
        by_contra w713276
        have w126279 : w (v 2) < n746359 w v := lt_of_le_of_ne (hi 2) w713276
        fin_cases m
        · exact absurd hm' (ne_of_gt h0)
        · exact absurd hm' (ne_of_gt (lt_of_le_of_lt h w081952))
        · exact absurd hm' (ne_of_gt w126279)
        · have h23 : w (v 2 + v 3) = w (v 3) :=
            Valuation.map_add_eq_of_lt_right w (lt_of_lt_of_le w126279 (le_of_eq hm'))
          rw [show v 2 + v 3 = -(v 0 + v 1) by linear_combination h4, Valuation.map_neg] at h23
          exact absurd (h23.trans hm'.symm) (ne_of_lt w081952)
      simp only [h2, ne_of_lt h0, ↓reduceIte]
    · have h2 : w (v 2) < n746359 w v := by
        refine lt_of_le_of_lt ?_ w081952
        rw [show v 2 = -(v 0 + v 1) - v 3 by linear_combination h4]
        refine le_trans (w.map_sub _ _) (max_le ?_ h)
        rw [Valuation.map_neg]
      have h0 : w (v 0) = n746359 w v := by
        by_contra w713276
        have w259635 : w (v 0) < n746359 w v := lt_of_le_of_ne (hi 0) w713276
        fin_cases m
        · exact absurd hm' (ne_of_gt w259635)
        · have w254759 : w (v 0 + v 1) = w (v 1) :=
            Valuation.map_add_eq_of_lt_right w (lt_of_lt_of_le w259635 (le_of_eq hm'))
          exact absurd (w254759.trans hm'.symm) (ne_of_lt w081952)
        · exact absurd hm' (ne_of_gt h2)
        · exact absurd hm' (ne_of_gt (lt_of_le_of_lt h w081952))
      simp only [ne_of_lt h2, h0, w824370, ↓reduceIte]
  simp only [w450672, hep, hnn, hnA, w890153, hs, hjs]

theorem w480918 (nn f670928 b sc x : Γ) (h1 : nn < f670928) (h2 : b < sc) (h3 : sc ≤ 1)
    (hx : x ≤ max nn (b ^ 7 * f670928 / sc ^ 6)) :
    max ((sc * f670928) ^ 6 * x ^ 8) (x ^ 14) ≤
      max ((f670928 * nn) ^ 7) ((b ^ 7 * f670928 ^ 2 / sc ^ 5) ^ 7) := by
  have w890153 : sc ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h2)
  have hbs : b / sc ≤ 1 := by
    rw [div_le_iff₀ (zero_lt_iff.mpr w890153), one_mul]; exact h2.le
  rcases le_max_iff.mp hx with hx | hx
  · have w713276 : nn ≤ f670928 := h1.le
    refine max_le (le_max_of_le_left ?_) (le_max_of_le_left ?_)
    · calc (sc * f670928) ^ 6 * x ^ 8 ≤ (1 * f670928) ^ 6 * nn ^ 8 := by gcongr
        _ = f670928 ^ 6 * nn ^ 7 * nn := by rw [one_mul, mul_assoc, ←     pow_succ]
        _ ≤ f670928 ^ 6 * nn ^ 7 * f670928 := by gcongr
        _ = (f670928 * nn) ^ 7 := by
          rw [mul_pow, pow_succ f670928 6]; simp only [mul_assoc, mul_comm]
    · calc x ^ 14 ≤ nn ^ 14 := by gcongr
        _ = nn ^ 7 * nn ^ 7 := by rw [← pow_add]
        _ ≤ f670928 ^ 7 * nn ^ 7 := by gcongr
        _ = (f670928 * nn) ^ 7 := by rw [mul_pow]
  · refine max_le (le_max_of_le_right ?_) (le_max_of_le_right ?_)
    · calc (sc * f670928) ^ 6 * x ^ 8 ≤ (sc * f670928) ^ 6 * (b ^ 7 * f670928 / sc ^ 6) ^ 8 := by gcongr
        _ = (b ^ 7 * f670928 ^ 2 / sc ^ 5) ^ 7 * (b / sc) ^ 7 := by field_simp
        _ ≤ (b ^ 7 * f670928 ^ 2 / sc ^ 5) ^ 7 * 1 := by gcongr; exact pow_le_one' hbs 7
        _ = _ := mul_one _
    · calc x ^ 14 ≤ (b ^ 7 * f670928 / sc ^ 6) ^ 14 := by gcongr
        _ = (b ^ 7 * f670928 ^ 2 / sc ^ 5) ^ 7 * (b / sc) ^ 49 := by field_simp
        _ ≤ (b ^ 7 * f670928 ^ 2 / sc ^ 5) ^ 7 * 1 := by gcongr; exact pow_le_one' hbs 49
        _ = _ := mul_one _

theorem w257327 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h = δ g / g * v407895 D h - δ h / h * v407895 D g := by
  unfold symbol v407895
  field_simp

theorem w103237 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    v407895 D (x / y) = v407895 D x - v407895 D y := by
  unfold v407895
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem w883997 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x : F) : v407895 D (-x) = v407895 D x := by
  unfold v407895
  rw [map_neg, neg_div_neg_eq]

theorem w184395 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : v090508 2 w δ) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have hgh : g * h ≠ 0 := mul_ne_zero hg hh
  have key : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  have hw0 : w (g * h) ≠ 0 := (Valuation.ne_zero_iff w).mpr hgh
  rw [key, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hw0), map_mul]
  simpa only [Nat.cast_ofNat] using hap.mul g h

theorem w517751 {F : Type} [Field F] (w : Valuation F Γ) (e : F) (he : w e ≤ w 2) :
    w (e / 2) ≤ 1 := by
  rw [map_div₀]
  exact div_le_of_le_mul₀ zero_le zero_le (by rwa [one_mul])

theorem w898102 {F : Type} [Field F] [CharZero F] (w : Valuation F Γ) (δ q : F → F)
    (hap : v090508 2 w δ) (hfr : w702175 w δ q) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h1 : w (δ 1) ≤ w 2 := by
    have := hap.mul 1 1
    simp only [one_mul, map_one, mul_one, Nat.cast_ofNat] at this
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at this
  have w579870 : δ 0 = 0 := by
    have := hap.mul 0 0
    simp only [mul_zero, zero_mul, map_zero, sub_zero] at this
    exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)
  have w190203 : q 0 = 0 := by
    have := hfr.bound 0
    rw [map_zero, zero_pow two_ne_zero] at this
    exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)
  refine ⟨h1, ?_⟩
  have ha := hfr.add 1 (-1)
  rw [add_neg_cancel, w579870, w190203] at ha
  set Y := (0 - δ 1 - δ (-1)) / 2 with hY
  have w094685 : w (q 1) ≤ 1 := by simpa using hfr.bound 1
  have hqm : w (q (-1)) ≤ 1 := by simpa using hfr.bound (-1)
  have w503105 : w (2 : F) ≤ 1 := by
    have := w.map_add 1 1
    rw [map_one, max_self, one_add_one_eq_two] at this
    exact this
  have hr : w (0 - q 1 - q (-1) - 1 * -1 - Y ^ 2) ≤ 1 := by
    refine ha.trans ?_
    simp only [map_one, Valuation.map_neg, max_self, one_pow, mul_one]
    exact w503105
  have w864974 : w (Y ^ 2) ≤ 1 := by
    have e : Y ^ 2 = (0 - q 1 - q (-1) - 1 * -1) - (0 - q 1 - q (-1) - 1 * -1 - Y ^ 2) := by ring
    rw [e]
    refine Valuation.map_sub_le w ?_ hr
    refine Valuation.map_sub_le w ?_ (by simp)
    exact Valuation.map_sub_le w (Valuation.map_sub_le w (by simp) w094685) hqm
  have w651264 : w Y ≤ 1 := by
    by_contra hc
    push Not at hc
    have := one_lt_pow' hc (two_ne_zero)
    rw [← map_pow] at this
    exact absurd w864974 (not_le.mpr this)
  have hs : w (δ 1 + δ (-1)) ≤ w 2 := by
    have e : δ 1 + δ (-1) = -(2 * Y) := by rw [hY]; field_simp; ring
    rw [e, Valuation.map_neg, map_mul]
    exact mul_le_of_le_one_right' w651264
  have e : δ (-1) = (δ 1 + δ (-1)) - δ 1 := by ring
  rw [e]
  exact Valuation.map_sub_le w hs h1

theorem w854809 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
    (h1 : w (δ 1) ≤ w 2) (hm1 : w (δ (-1)) ≤ w 2)
    (v : Fin 4 → F) (w713276 : ∀ i, v i ≠ 0) (hb : v 0 + v 1 ≠ 0) (hs : v 2 + v 3 = -(v 0 + v 1)) :
    w ((w793085 D δ v - w793085 D δ (w023256 v)) * (v 1 * v 3)) ≤
      max (w ((v 0 + v 1) * v407895 D ((v 0 + v 1) / v 3))) (w ((v 0 + v 1) * v407895 D (v 1 / v 3))) := by
  have h0 := w713276 0
  have w860464 := w713276 1
  have h3 := w713276 3
  have hX : v 1 / v 3 ≠ 0 := div_ne_zero w860464 h3
  have hh : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero hb h3
  have hg1 : v 3 / v 1 ≠ 0 := div_ne_zero h3 w860464
  have w371883 : -((v 0 + v 1) / v 3) ≠ 0 := neg_ne_zero.mpr hh
  have hg2 : -(v 0 + v 1) / v 1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) w860464
  have e1 := w184395 w δ hap _ _ hX hg1
  have e2 := w184395 w δ hap _ _ w371883 hg1
  have w694113 := w184395 w δ hap (-1) _ (by norm_num) hh
  have w087246 : v 1 / v 3 * (v 3 / v 1) = 1 := by field_simp
  have w105579 : -((v 0 + v 1) / v 3) * (v 3 / v 1) = -(v 0 + v 1) / v 1 := by field_simp
  have w358612 : -1 * ((v 0 + v 1) / v 3) = -((v 0 + v 1) / v 3) := by ring
  rw [w087246] at e1
  rw [w105579] at e2
  rw [w358612] at w694113
  obtain ⟨w926895, w400209, e1⟩ : ∃ x, x = δ 1 / 1 - δ (v 1 / v 3) / (v 1 / v 3) -
      δ (v 3 / v 1) / (v 3 / v 1) ∧ w x ≤ w 2 := ⟨_, rfl, e1⟩
  obtain ⟨E2, w238992, e2⟩ : ∃ x, x = δ (-(v 0 + v 1) / v 1) / (-(v 0 + v 1) / v 1) -
      δ (-((v 0 + v 1) / v 3)) / (-((v 0 + v 1) / v 3)) - δ (v 3 / v 1) / (v 3 / v 1) ∧
      w x ≤ w 2 := ⟨_, rfl, e2⟩
  obtain ⟨w209888, w303042, w694113⟩ : ∃ x, x = δ (-((v 0 + v 1) / v 3)) / (-((v 0 + v 1) / v 3)) -
      δ (-1) / (-1) - δ ((v 0 + v 1) / v 3) / ((v 0 + v 1) / v 3) ∧ w x ≤ w 2 := ⟨_, rfl, w694113⟩
  have ja : w793085 D δ (w023256 v) =
      (v 2 + v 3) * w403562 D δ (v 3 / v 1) ((v 2 + v 3) / v 1) / (v 3 * v 1) := rfl
  have key : (w793085 D δ v - w793085 D δ (w023256 v)) * (v 1 * v 3) =
      (v 0 + v 1) * v407895 D ((v 0 + v 1) / v 3) * ((δ 1 / 1 - w926895) / 2) +
      (v 0 + v 1) * v407895 D (v 1 / v 3) * ((E2 + w209888 + δ (-1) / (-1)) / 2) := by
    rw [ja, hs]
    unfold w793085 w403562
    rw [w257327 D δ _ _ hX hh, w257327 D δ _ _ hg1 hg2, w400209, w238992, w303042,
      w103237 D (v 1) (v 3) w860464 h3, w103237 D (v 0 + v 1) (v 3) hb h3,
      w103237 D (v 3) (v 1) h3 w860464,
      w103237 D (-(v 0 + v 1)) (v 1) (neg_ne_zero.mpr hb) w860464, w883997]
    field_simp
    ring
  have ha : w ((δ 1 / 1 - w926895) / 2) ≤ 1 := by
    rw [div_one]
    exact w517751 w _ (Valuation.map_sub_le w h1 e1)
  have hb' : w ((E2 + w209888 + δ (-1) / (-1)) / 2) ≤ 1 := by
    refine w517751 w _ ?_
    rw [div_neg, div_one, ← sub_eq_add_neg]
    exact Valuation.map_sub_le w (le_trans (Valuation.map_add w _ _) (max_le e2 w694113)) hm1
  rw [key]
  refine (Valuation.map_add w _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_right' ha).trans (le_max_left _ _)
  · rw [map_mul]
    exact (mul_le_of_le_one_right' hb').trans (le_max_right _ _)

theorem w880099 (m1 w894543 A sc j w590009 w916073 nn f670928 b : Γ) (hm1 : m1 ≠ 0) (w078760 : w894543 ≠ 0)
    (hA : A = max m1 w894543) (w890153 : sc = min m1 w894543 / A)
    (hj : j * (m1 * w894543) ≤ max w590009 w916073) (w722820 : w590009 ^ 7 ≤ nn * (sc ^ 5 * A ^ 7))
    (w594193 : w916073 ^ 7 ≤ b ^ 7 * f670928 / sc ^ 6 * (sc ^ 5 * A ^ 7)) :
    (m1 * w894543) ^ 2 * j ^ 7 * A ^ 3 ≤ max nn (b ^ 7 * f670928 / sc ^ 6) := by
  have w671926 : A ≠ 0 := by rw [hA]; rcases le_total m1 w894543 with h | h <;> simp [h, hm1, w078760]
  have w159613 : min m1 w894543 ≠ 0 := by rcases le_total m1 w894543 with h | h <;> simp [h, hm1, w078760]
  have w863007 : sc ≠ 0 := by rw [w890153]; exact div_ne_zero w159613 w671926
  have hm : m1 * w894543 = sc * A ^ 2 := by
    rw [w890153, ← min_mul_max m1 w894543, ← hA]; field_simp
  have hc : sc ^ 5 * A ^ 7 ≠ 0 := mul_ne_zero (pow_ne_zero _ w863007) (pow_ne_zero _ w671926)
  have e : (m1 * w894543) ^ 2 * j ^ 7 * A ^ 3 = (j * (m1 * w894543)) ^ 7 / (sc ^ 5 * A ^ 7) := by
    rw [hm]; field_simp
  rw [e, div_le_iff₀ (zero_lt_iff.mpr hc)]
  rcases le_max_iff.mp hj with h | h
  · calc (j * (m1 * w894543)) ^ 7 ≤ w590009 ^ 7 := by gcongr
      _ ≤ nn * (sc ^ 5 * A ^ 7) := w722820
      _ ≤ _ := by gcongr; exact le_max_left _          _
  · calc (j * (m1 * w894543)) ^ 7 ≤ w916073 ^ 7 := by gcongr
      _ ≤ b ^ 7 * f670928 / sc ^ 6 * (sc ^ 5 * A ^     7) := w594193
      _ ≤ _ := by gcongr; exact le_max_right           _ _

theorem w324029 (m A o nn : Γ) (w671926 : A ≠ 0) (hp : m * m * o ^ 7 / A ^ 2 ≤ nn) :
    (m * o) ^ 7 ≤ nn * ((m / A) ^ 5 * A ^ 7) := by
  calc (m * o) ^ 7 = m * m * o ^ 7 / A ^ 2 * ((m / A) ^ 5 * A ^ 7) := by field_simp
    _ ≤ _ := by gcongr

theorem w949212 (m1 w894543 A sc o be f670928 : Γ) (w671926 : A ≠ 0) (w863007 : sc ≠ 0)
    (hm : m1 * w894543 = sc * A ^ 2) (hp : m1 * w894543 * o ^ 7 / A ^ 2 ≤ f670928) :
    (be * o) ^ 7 ≤ (be / A) ^ 7 * f670928 / sc ^ 6 * (sc ^ 5 * A ^ 7) := by
  calc (be * o) ^ 7 = (be / A) ^ 7 * (m1 * w894543 * o ^ 7 / A ^ 2) / sc ^ 6 * (sc ^ 5 * A ^ 7) := by
        rw [hm]; field_simp
    _ ≤ _ := by gcongr; exact zero_le


theorem w108864 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Fin 4 → F) (w713276 : ∀ i, v i ≠ 0) (hb : v 0 + v 1 ≠ 0)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) :
    (v 0 + v 1) * v407895 D ((v 0 + v 1) / v 3) = -(v 2 * v407895 D (v 2 / v 3)) ∧
    (v 0 + v 1) * v407895 D ((v 0 + v 1) / v 3) =
      v 0 * v407895 D (v 0 / v 1) + (v 0 + v 1) * v407895 D (v 1 / v 3) := by
  have hD : D (v 0) + D (v 1) + D (v 2) + D (v 3) = 0 := by
    have := congrArg D hsum
    simpa [map_add] using this
  have h0 := w713276 0
  have h1 := w713276 1
  have h2 := w713276 2
  have h3 := w713276 3
  rw [w103237 D (v 0 + v 1) (v 3) hb h3, w103237 D (v 2) (v 3) h2 h3,
    w103237 D (v 0) (v 1) h0 h1, w103237 D (v 1) (v 3) h1 h3]
  unfold v407895
  rw [map_add]
  constructor
  · field_simp
    linear_combination v 3 * hD - D (v 3) * hsum
  · field_simp
    ring

theorem w097376 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (hA : w851393) (w573381 : w897359 D v)
    (hw : w 2 < 1) (hap : v090508 2 w δ) (hfr : w702175 w δ q) (hn : o153732 D w v < f670928 D w v)
    (hN : w623087 D w v) : w450672 D w δ (w023256 v) = w450672 D w δ v := by
  have hCF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hδ1, w728815⟩ := w898102 w δ q hap hfr
  obtain ⟨heq, w713276, hoff, -⟩ := w573381
  have hN' := hN
  obtain ⟨hnn, hb1, w924906⟩ := hN
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by simpa [Fin.sum_univ_four] using heq
  have hs : v 2 + v 3 = -(v 0 + v 1) := by linear_combination hsum
  have hbe : v 0 + v 1 ≠ 0 := hoff 0 1 (by decide)
  have hw0 : w (v 0) = w (v 1) := by
    have := Valuation.map_sub_eq_of_lt_right w hb1
    rwa [add_sub_cancel_right] at this
  have w503105 : w (v 2) = w (v 3) := by
    have h' : w (-(v 0 + v 1)) < w (v 3) := by rwa [Valuation.map_neg]
    have := Valuation.map_sub_eq_of_lt_right w h'
    rwa [← hs, add_sub_cancel_right] at this
  have hm1 : w (v 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (w713276 1)
  have w078760 : w (v 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (w713276 3)
  have hnA : n746359 w v = max (w (v 1)) (w (v 3)) := by
    unfold n746359
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [hw0, w503105]
    · exact max_le (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 1))
        (Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 3))
  have w091454 : n746359 w (w023256 v) = n746359 w v := by
    rw [hnA]
    unfold n746359
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i <;> simp [w023256, hw0, w503105]
    · exact max_le (Finset.le_sup (f := fun i => w (w023256 v i)) (Finset.mem_univ 3))
        (Finset.le_sup (f := fun i => w (w023256 v i)) (Finset.mem_univ 1))
  have w671926 : n746359 w v ≠ 0 := by
    rw [hnA]; rcases le_total (w (v 1)) (w (v 3)) with h | h <;> simp [h, hm1, w078760]
  have hσ : w023256 v = v ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3) := by
    funext i
    fin_cases i <;> simp [w023256, Equiv.swap_apply_def]
  have hep : w439130.w559789.f670928 D w (w023256 v) = w439130.w559789.f670928 D w v := by
    rw [hσ]; exact (w710050 D w v _).1
  have w142331 : w439130.w559789.o153732 D w (w023256 v) = w439130.w559789.o153732 D w v := by
    have e : w439130.w559789.o153732 D w (w023256 v) = max (pp D w v 2 3) (pp D w v 0 1) := by
      unfold w439130.w559789.o153732 pp
      rw [w091454]
      rfl
    rw [e, max_comm]
    rfl
  have w890153 : v081207 w v = min (w (v 1)) (w (v 3)) / n746359 w v := by
    unfold v081207
    rw [hw0, w503105, max_self, max_self]
  have w397463 : v081207 w (w023256 v) = v081207 w v := by
    unfold v081207
    rw [w091454]
    show min (max (w (v 2)) (w (v 3))) (max (w (v 0)) (w (v 1))) / n746359 w v = _
    rw [min_comm]
  have w488875 : w (w023256 v 0 + w023256 v 1) = w (v 0 + v 1) := by
    show w (v 2 + v 3) = _
    rw [hs, Valuation.map_neg]
  have w984532 : w623087 D w (w023256 v) := by
    refine ⟨by rw [w142331, hep]; exact hnn, ?_, ?_⟩
    · show w (v 2 + v 3) < w (v 3)
      rw [hs, Valuation.map_neg]; exact w924906
    · show w (v 2 + v 3) < w (v 1)
      rw [hs, Valuation.map_neg]; exact hb1
  have w728137 : ∏ i, w023256 v i = ∏ i, v i := by
    simp only [Fin.prod_univ_four]
    show v 2 * v 3 * v 0 * v 1 = _
    ring
  have w473645 : w439130.w559789.w541482 D w δ v = w ((∏ i, v i) * w793085 D δ v ^ 7) * n746359 w v ^ 3 := by
    unfold w439130.w559789.w541482
    rw [if_pos hN']
  have w683065 : w439130.w559789.w541482 D w δ (w023256 v) =
      w ((∏ i, v i) * w793085 D δ (w023256 v) ^ 7) * n746359 w v ^ 3 := by
    unfold w439130.w559789.w541482
    rw [if_pos w984532, w728137, w091454]
  have hwP : w (∏ i, v i) = (w (v 1) * w (v 3)) ^ 2 := by
    simp only [Fin.prod_univ_four, map_mul]
    rw [hw0, w503105, mul_pow, sq, sq]
    simp only [mul_comm, mul_left_comm]
  have w692786 : pp D w v 1 3 ≤ w439130.w559789.f670928 D w v :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w v c.1 c.2)
      (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
  have w237631 : pp D w v 2 3 ≤ w439130.w559789.o153732 D w v := le_max_right _ _
  have w298922 : pp D w v 0 1 ≤ w439130.w559789.o153732 D w v := le_max_left _ _
  have w499652 : pp D w v 1 3 = w (v 1) * w (v 3) * w (v407895 D (v 1 / v 3)) ^ 7 / n746359 w v ^ 2 := by
    simp only [pp, map_mul, map_pow]
  have w417024 : pp D w v 2 3 = w (v 3) * w (v 3) * w (v407895 D (v 2 / v 3)) ^ 7 / n746359 w v ^ 2 := by
    simp only [pp, map_mul, map_pow, w503105]
  have w704676 : pp D w v 0 1 = w (v 1) * w (v 1) * w (v407895 D (v 0 / v 1)) ^ 7 / n746359 w v ^ 2 := by
    simp only [pp, map_mul, map_pow, hw0]
  rw [w499652] at w692786
  rw [w417024] at w237631
  rw [w704676] at w298922
  unfold w439130.w559789.w450672
  rw [w683065, w473645, hep, w142331, w397463, w488875, w091454]
  by_cases w513829 : w (w793085 D δ (w023256 v)) = w (w793085 D δ v)
  · rw [map_mul, map_mul, map_pow, map_pow, w513829]
  set J := w793085 D δ v with w094489
  set J' := w793085 D δ (w023256 v) with w436032
  have w815212 : w J ≤ w (J - J') ∧ w J' ≤ w (J - J') := by
    rcases lt_or_gt_of_ne w513829 with h | h
    · rw [Valuation.map_sub_eq_of_lt_left w h]; exact ⟨le_rfl, h.le⟩
    · rw [Valuation.map_sub_eq_of_lt_right w h]; exact ⟨h.le, le_rfl⟩
  have hd := w854809 D w δ hap hδ1 w728815 v w713276 hbe hs
  rw [← w094489, ← w436032, map_mul, map_mul] at hd
  obtain ⟨w653112, w944724⟩ := w108864 D v w713276 hbe hsum
  set A := n746359 w v with w948971
  set m1 := w (v 1) with w774925
  set w894543 := w (v 3) with w201607
  set w921832 := v081207 w v with w561344
  set b := w (v 0 + v 1) / A with w860044
  set w898693 := w439130.w559789.f670928 D w v with w212367
  set w870324 := w439130.w559789.o153732 D w v with w501169
  have w863007 : w921832 ≠ 0 := by
    rw [w890153]
    refine div_ne_zero ?_ w671926
    rcases le_total m1 w894543 with h | h <;> simp [h, hm1, w078760]
  have hm : m1 * w894543 = w921832 * A ^ 2 := by
    rw [w890153, hnA, ← min_mul_max m1 w894543]; field_simp
  have w586402 : b < w921832 := by
    rw [w890153]
    exact div_lt_div_of_pos_right (lt_min hb1 w924906) (zero_lt_iff.mpr w671926)
  have w815473 : w921832 ≤ 1 := by
    rw [w890153, div_le_iff₀ (zero_lt_iff.mpr w671926), one_mul, hnA]
    exact min_le_max
  have w594193 : w ((v 0 + v 1) * v407895 D (v 1 / v 3)) ^ 7 ≤
      b ^ 7 * w898693 / w921832 ^ 6 * (w921832 ^ 5 * A ^ 7) := by
    rw [map_mul]
    exact w949212 m1 w894543 A w921832 _ _ w898693 w671926 w863007 hm w692786
  obtain ⟨w590009, w722820, w450578⟩ : ∃ w590009 : Γ, w590009 ^ 7 ≤ w870324 * (w921832 ^ 5 * A ^ 7) ∧
      w ((v 0 + v 1) * v407895 D ((v 0 + v 1) / v 3)) ≤ max w590009 (w ((v 0 + v 1) * v407895 D (v 1 / v 3))) := by
    rcases le_total w894543 m1 with h | h
    · refine ⟨w (v 2 * v407895 D (v 2 / v 3)), ?_, ?_⟩
      · have w553095 : w921832 = w894543 / A := by rw [w890153, hnA, min_eq_right h]
        rw [map_mul, w503105, w553095]
        exact w324029 w894543 A _ w870324           w671926 w237631
      · rw [w653112, Valuation.map_neg]; exact le_max_left _ _
    · refine ⟨w (v 0 * v407895 D (v 0 / v 1)), ?_, ?_⟩
      · have w553095 : w921832 = m1 / A := by rw [w890153, hnA, min_eq_left h]
        rw [map_mul, hw0, w553095]
        exact w324029 m1 A _ w870324           w671926 w298922
      · rw [w944724]; exact Valuation.map_add w _ _
  have w378092 : ∀ j : Γ, j ≤ w (J - J') →
      (m1 * w894543) ^ 2 * j ^ 7 * A ^ 3 ≤ max w870324 (b ^ 7 * w898693 / w921832 ^ 6) := by
    intro j hj
    refine w880099 m1 w894543 A w921832 j w590009 _ w870324 w898693 b hm1 w078760 hnA w890153 ?_ w722820 w594193
    calc j * (m1 * w894543) ≤ w (J - J') * (m1 * w894543) := by gcongr
      _ ≤ max (w ((v 0 + v 1) * v407895 D ((v 0 + v 1) / v 3)))
          (w ((v 0 + v 1) * v407895 D (v 1 / v 3))) := by exact  hd
      _ ≤ _ := max_le w450578 (le_max_right _ _)
  have habs := fun x hx => w480918 w870324 w898693 b w921832 x hnn w586402 w815473 hx
  rw [map_mul, map_mul, map_pow, map_pow, hwP]
  rw [max_eq_left (habs _ (w378092 _ w815212.2)), max_eq_left (habs _ (w378092 _ w815212.1))]

end w117286

theorem w532855 : w466008 := by
  unfold w466008 v652425 Val w775528
  intro hA K F _ _ _ _ _ D u hu w δ q hw hap hfr
  have hB : ∀ v : Fin 4 → F, w897359 D v → ∀ i j : Fin 3, o153732 D w (w694462 i v) < f670928 D w v →
      o153732 D w (w694462 j v) < f670928 D w v → i = j := fun v w573381 => w117286.w428455 D w v w573381
  have hC : ∀ (v : Fin 4 → F) (τ : Equiv.Perm (Fin 4)), f670928 D w (v ∘ τ) = f670928 D w v ∧
      (w381277 D w (v ∘ τ) ↔ w381277 D w v) ∧ (w897359 D v → w897359 D (v ∘ τ)) :=
    fun v τ => w117286.w710050 D w v τ
  have hgen : ∀ v : Fin 4 → F, w897359 D v → o153732 D w v < f670928 D w v →
      w450672 D w δ (v ∘ Equiv.swap 0 1) = w450672 D w δ v ∧ w450672 D w δ (v ∘ Equiv.swap 2 3) = w450672 D w δ v ∧
      w450672 D w δ (w023256 v) = w450672 D w δ v := by
    intro v w573381 hn
    by_cases hN : w623087 D w v
    · exact ⟨w117286.w765012 D w δ q v hA w573381 hw hap hfr hn hN,
        w117286.w079644 D w δ q v hA w573381 hw hap hfr hn hN,
        w117286.w097376 D w δ q v hA w573381 hw hap hfr hn hN⟩
    · exact ⟨w117286.w581244 D w δ q v hA w573381 hw hap hfr hn hN,
        w117286.w186818 D w δ q v hA w573381 hw hap hfr hn hN,
        w117286.w039666 D w δ q v hA w573381 hw hap hfr hn hN⟩
  have hA' := w117286.w024176 D w δ u hu (hB u hu)
  refine ⟨hA'.1, fun σ => ?_, hA'.2⟩
  by_cases hz : w381277 D w u
  · exact w117286.w169273 D w δ u hB hgen hC hu σ hz ((hC u σ).2.1.mpr hz)
  · exact w117286.w081236 D w δ u (w117286.w468269 D w δ hw hap) hu σ (hC u σ).1 hz
      (fun h => hz ((hC u σ).2.1.mp h))

end w439130.w559789
