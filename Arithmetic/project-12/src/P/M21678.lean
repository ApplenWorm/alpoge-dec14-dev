import P.M60413

noncomputable section

namespace w439130.w559789

open w439130.w469703 w439130.w057554 Polynomial Equiv
open Classical

namespace w665436

def w192698 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F)
    (S : v895175 2 K F D) (q0 : F → F) (q : S.Dir → F → F) : Prop :=
  Loc ∧ w897359 D u ∧ (∃ t, w198150 S t) ∧ w702175 S.w579066 S.δ0 q0 ∧ (∀ d, w702175 (S.w d) (S.δ d) (q d)) ∧
    w135607 D S.w579066 S.δ0 q0 u ∧ ¬ w381277 D S.w579066 u ∧ w831674 S.w579066 u

def w114185 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (u : Fin 4 → F) : Γ :=
  Finset.univ.sup fun k : Fin 4 => w648164 D w δ (u ∘ Equiv.swap 0 k)

def w882494 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : v895175 2 K F D)
    (τ : F) (d : S.Dir) : ℤ :=
  max (max 0 (w875373 (S.w d τ))) (max (w875373 (S.w d (τ + 1))) (-w875373 (S.w d τ)))

def w224903 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F)
    (S : v895175 2 K F D) (τ : F) : Prop :=
  v407895 D (u 1 / u 3) ≠ 0 ∧
    S.w579066 (v407895 D (u 2 / u 3) - τ ^ 2 * v407895 D (u 1 / u 3)) < S.w579066 (v407895 D (u 1 / u 3)) ∧
    S.w579066 τ = 1 ∧ S.w579066 (τ + 1) = 1

theorem w639056 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hO : ∀ i j, w (u i + u j) < w439130.w469703.n746359 w u) (i : Fin 4) :
    w (u i) = w439130.w469703.n746359 w u := by
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have hk' : w439130.w469703.n746359 w u = w (u k) := hk
  have hle : w (u i) ≤ w439130.w469703.n746359 w u :=
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  rw [hk'] at hlt
  have h := hO i k
  rw [w.map_add_eq_of_lt_right hlt, hk'] at h
  exact lt_irrefl _ h

theorem w264243 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : w439130.w469703.n746359 w (u ∘ σ) = w439130.w469703.n746359 w u := by
  unfold w439130.w469703.n746359
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem w682151 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    w439130.w559789.f670928 D w (u ∘ σ) = w439130.w559789.f670928 D w u := by
  unfold w439130.w559789.f670928 w439130.w559789.pp
  rw [w264243 w u σ]
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    exact Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w (u c.1 * u c.2 * v407895 D (u c.1 / u c.2) ^ 7) /
        w439130.w469703.n746359 w u ^ 2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w ((u ∘ σ) c.1 * (u ∘ σ) c.2 *
        v407895 D ((u ∘ σ) c.1 / (u ∘ σ) c.2) ^ 7) / w439130.w469703.n746359 w u ^ 2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using h

theorem w129228 (a x : Γ) (ha : a ≠ 0) : (a ^ 4) ^ 2 * (x / a) ^ 7 / a = x ^ 7 := by
  rw [div_eq_iff ha, div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 7 ha), ← pow_mul,
    mul_assoc, ← pow_succ', mul_comm]

theorem w617096 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) :
    S.w579066 (v674267 D S.δ0 q0 u) ^ 7 < max (f670928 D S.w579066 u) (w114185 D S.w579066 S.δ0 u) ^ 2 := by
  obtain ⟨_, hu, _, _, _, w285542, w512847, hO⟩ := hS
  have w264725 := w639056 S.w579066 u hO
  have hnot : ∀ i, ¬ w623087 D S.w579066 (w694462 i u) := fun i h =>
    w512847 ⟨i, lt_of_lt_of_eq h.1 (by exact w682151 D S.w579066 u (Equiv.swap 1 i.succ))⟩
  have h1 := w285542 (Equiv.refl _) (v674267 D S.δ0 q0 u / u 0)
  simp only [Equiv.coe_refl, Function.comp_id] at h1
  have h2 := h1 (Or.inr ⟨hnot, Or.inl ⟨w264725 0, rfl⟩⟩)
  have ha : w439130.w469703.n746359 S.w579066 u ≠ 0 := by
    rw [← w264725 0]
    exact (Valuation.ne_zero_iff _).mpr (hu.ne 0)
  have w728137 : S.w579066 (∏ i, u i) = w439130.w469703.n746359 S.w579066 u ^ 4 := by
    rw [map_prod, Fin.prod_univ_four, w264725 0, w264725 1, w264725 2, w264725 3]
    simp only [pow_succ, pow_zero, one_mul]
  have w247376 : v885041 S.w579066 u (v674267 D S.δ0 q0 u / u 0) = (S.w579066 (v674267 D S.δ0 q0 u) ^ 7) ^ 7 := by
    unfold v885041
    rw [map_div₀, map_mul, map_pow, map_pow, map_div₀, w728137, w264725 0,
      w129228 _ _ ha]
  have hR : w492462 D S.w579066 S.δ0 u =
      (max (f670928 D S.w579066 u) (w114185 D S.w579066 S.δ0 u) ^ 2) ^ 7 := by
    rw [w492462, dif_neg w512847, ← pow_mul]
    rfl
  rw [w247376, hR] at h2
  refine lt_of_not_ge fun hc => ?_
  exact absurd (pow_le_pow_left' hc 7) (not_le.mpr h2)

theorem w749567 {F : Type} [Field F] (w : Valuation F Γ) (M : Γ) (x y : F)
    (hx : w x ^ 7 ≤ M) (hy : w y ^ 7 ≤ M) : w (x + y) ^ 7 ≤ M := by
  rcases le_max_iff.mp (w.map_add x y) with h | h
  · exact (pow_le_pow_left' h 7).trans hx
  · exact (pow_le_pow_left' h 7).trans hy

theorem w157056 {F : Type} [Field F] (w : Valuation F Γ) (M : Γ) (x y : F)
    (hx : w x ^ 7 < M) (hy : w y ^ 7 < M) : w (x + y) ^ 7 < M := by
  rcases le_max_iff.mp (w.map_add x y) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' h 7) hx
  · exact lt_of_le_of_lt (pow_le_pow_left' h 7) hy

theorem w190034 {F : Type} [Field F] (w : Valuation F Γ) (M : Γ) (k y z : F)
    (hk : w k < 1) (hy : w y ^ 7 ≤ M) (hz : w z ^ 7 ≤ M) (hM : 0 < M) :
    w (k * y * z) ^ 7 < M ^ 2 := by
  have w100004 : w k ^ 7 < 1 := pow_lt_one₀ zero_le hk (by norm_num)
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM.ne'
  rw [map_mul, map_mul, mul_pow, mul_pow, mul_assoc]
  calc w k ^ 7 * (w y ^ 7 * w z ^ 7) ≤ w k ^ 7 * M ^ 2 := by
        rw [sq]; exact mul_le_mul' le_rfl (mul_le_mul' hy hz)
    _ < 1 * M ^ 2 := mul_lt_mul_of_pos_right w100004 (zero_lt_iff.mpr hM2)
    _ = M ^ 2 := one_mul _

theorem w276665 {F : Type} [Field F] (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (w739633 : (2 : F) ≠ 0) (hA : v090508 2 w δ) (hF : w702175 w δ q) (g : F) (hg : w (g - 1) < 1) :
    ∃ s r : F, q g / g ^ 2 = s ^ 2 + r ∧ w s ≤ 1 ∧ w r < 1 := by
  set e := g - 1 with he
  have w112245 : g = 1 + e := by rw [he]; ring
  have w316762 : w g = 1 := by
    rw [w112245, Valuation.map_add_eq_of_lt_left w (by rwa [w.map_one])]; exact w.map_one
  have hg0 : g ≠ 0 := by intro h; rw [h, w.map_zero] at w316762; exact zero_ne_one w316762
  have w919761 : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr w739633
  have hmax : max (w 1) (w e) = 1 := by rw [w.map_one]; exact max_eq_left hg.le
  have w110546 : w (δ 1) ≤ w 2 := by
    have := hA.mul 1 1
    simp only [mul_one, one_mul, w.map_one, Nat.cast_ofNat] at this
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this
  have hΔ : w (δ (1 + e) - δ 1 - δ e) ≤ w 2 := by
    have := hA.add 1 e
    rwa [hmax, Nat.cast_ofNat, mul_one] at this
  have w094685 : w (q 1 + (δ 1 / 2) ^ 2) ≤ w 2 := by
    have := hF.mul 1 1
    simp only [mul_one, one_mul, one_pow, w.map_one] at this
    rwa [show q 1 - q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2 = -(q 1 + (δ 1 / 2) ^ 2) by ring,
      Valuation.map_neg] at this
  have hqa : w (q (1 + e) - q 1 - q e - 1 * e - ((δ (1 + e) - δ 1 - δ e) / 2) ^ 2) ≤ w 2 := by
    have := hF.add 1 e
    rwa [hmax, one_pow, mul_one] at this
  have w221290 : w (q e) < 1 := lt_of_le_of_lt (hF.bound e) (pow_lt_one₀ zero_le hg (by norm_num))
  set Δ := δ (1 + e) - δ 1 - δ e with w963605
  set s0 := (Δ + δ 1) / 2 with hs0
  have w411156 : w s0 ≤ 1 := by
    have h : w (Δ + δ 1) ≤ w 2 := (w.map_add _ _).trans (max_le hΔ w110546)
    have h' : s0 * 2 = Δ + δ 1 := by rw [hs0]; field_simp
    have h'' : w s0 * w 2 ≤ 1 * w 2 := by rw [← map_mul, h', one_mul]; exact h
    by_contra hc
    rw [not_le] at hc
    exact absurd h'' (not_le.mpr (mul_lt_mul_of_pos_right hc (zero_lt_iff.mpr w919761)))
  set w575353 := q g - s0 ^ 2 with hr0
  have w342705 : w575353 = (q (1 + e) - q 1 - q e - 1 * e - (Δ / 2) ^ 2) + (q 1 + (δ 1 / 2) ^ 2) +
      q e + e + (-(δ 1 * s0)) := by
    rw [hr0, hs0, w112245]; field_simp; ring
  have hds : w (-(δ 1 * s0)) < 1 := by
    rw [Valuation.map_neg, map_mul]
    calc w (δ 1) * w s0 ≤ w 2 * 1 := mul_le_mul' w110546 w411156
      _ < 1 := by rwa [mul_one]
  have w290580 : w w575353 < 1 := by
    rw [w342705]
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ hds)
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ hg)
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ w221290)
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ (lt_of_le_of_lt w094685 h2))
    exact lt_of_le_of_lt hqa h2
  refine ⟨s0 / g, w575353 / g ^ 2, ?_, ?_, ?_⟩
  · rw [show q g = s0 ^ 2 + w575353 by rw [hr0]; ring]; field_simp
  · rw [map_div₀, w316762, div_one]; exact w411156
  · rw [map_div₀, map_pow, w316762, one_pow, div_one]; exact w290580

theorem w828276 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (δ q : F → F) (hL : Loc)
    (hu : w897359 D u) (h2 : w 2 < 1) (hA : v090508 2 w δ) (hF : w702175 w δ q) (hO : w831674 w u) :
    w (v407895 D (u 1 / u 3) * v407895 D (u 2 / u 3)) ^ 7 ≤ f670928 D w u ^ 2 ∧
    ∃ X : F, w (v674267 D δ q u - X ^ 2 - v407895 D (u 1 / u 3) * v407895 D (u 2 / u 3)) ^ 7 <
        max (f670928 D w u) (w X ^ 7) ^ 2 ∧
      w (w403562 D δ (-u 1 / u 3) (-u 2 / u 3)) ^ 7 ≤ max (f670928 D w u) (w X ^ 7) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have w739633 : (2 : F) ≠ 0 := two_ne_zero
  have hN : ∀ i, w (u i) = n746359 w u := by
    intro i
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    have hle : w (u i) ≤ n746359 w u :=
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    refine le_antisymm hle ?_
    by_contra hc
    rw [not_le] at hc
    have hj' : w (u i) < w (u j) := by rw [← hj]; exact hc
    have := hO i j
    rw [Valuation.map_add_eq_of_lt_right w hj', ← hj] at this
    exact lt_irrefl _ (this.trans_le le_rfl)
  have w595136 : n746359 w u ≠ 0 := by rw [← hN 0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hpp : ∀ i j, pp D w u i j = w (v407895 D (u i / u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [map_mul, map_mul, map_pow, hN i, hN j, ← sq]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 w595136)
  have hle : ∀ i j, w (v407895 D (u i / u j)) ^ 7 ≤ f670928 D w u := by
    intro i j
    rw [← hpp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have w371983 : 0 < f670928 D w u := by
    obtain ⟨i, j, hij⟩ := hu.w727026
    have hx : u i / u j ≠ 0 := div_ne_zero (hu.ne i) (hu.ne j)
    have ho : v407895 D (u i / u j) ≠ 0 := div_ne_zero hij hx
    have : w (v407895 D (u i / u j)) ^ 7 ≠ 0 := pow_ne_zero 7 ((Valuation.ne_zero_iff w).mpr ho)
    exact lt_of_lt_of_le (zero_lt_iff.mpr this) (hle i j)
  have hom : ∀ i, v407895 D (-u i / u 3) = v407895 D (u i / u 3) := by
    intro i
    unfold v407895
    rw [neg_div, map_neg, neg_div_neg_eq]
  have w466624 : ∀ i, w (-u i / u 3 - 1) < 1 := by
    intro i
    have e1 : -u i / u 3 - 1 = -((u i + u 3) / u 3) := by field_simp [hu.ne 3]; ring
    rw [e1, Valuation.map_neg, map_div₀, hN 3]
    by_contra hc
    rw [not_lt] at hc
    have h1 := mul_le_mul' hc (le_refl (n746359 w u))
    rw [one_mul, div_mul_cancel₀ _ w595136] at h1
    exact absurd (hO i 3) (not_lt.mpr h1)
  obtain ⟨sg, w510753, hsg, w917250, w737166⟩ := w276665 w δ q h2 w739633 hA hF _ (w466624 1)
  obtain ⟨sh, w156232, w800729, w430599, w216287⟩ := w276665 w δ q h2 w739633 hA hF _ (w466624 2)
  have w502788 : v674267 D δ q u = w403562 D δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 +
      (sg ^ 2 + w510753) * v407895 D (u 2 / u 3) ^ 2 + (sh ^ 2 + w156232) * v407895 D (u 1 / u 3) ^ 2 +
      v407895 D (u 1 / u 3) * v407895 D (u 2 / u 3) := by
    unfold v674267 v489398
    rw [hsg, w800729, hom 1, hom 2]
  set a := v407895 D (u 1 / u 3) with ha
  set c := v407895 D (u 2 / u 3) with hc
  set n := w403562 D δ (-u 1 / u 3) (-u 2 / u 3) with hn
  have w629007 : w a ^ 7 ≤ f670928 D w u := hle 1 3
  have w704080 : w c ^ 7 ≤ f670928 D w u := hle 2 3
  refine ⟨?_, n + sg * c + sh * a, ?_⟩
  · rw [map_mul, mul_pow, sq]
    exact mul_le_mul' w629007 w704080
  set X := n + sg * c + sh * a with hX
  set M := max (f670928 D w u) (w X ^ 7) with hM
  have w646646 : 0 < M := lt_of_lt_of_le w371983 (le_max_left _ _)
  have haM : w a ^ 7 ≤ M := w629007.trans (le_max_left _ _)
  have hcM : w c ^ 7 ≤ M := w704080.trans (le_max_left _ _)
  have w540962 : w X ^ 7 ≤ M := le_max_right _ _
  have w387345 : ∀ s y : F, w s ≤ 1 → w y ^ 7 ≤ M → w (-(s * y)) ^ 7 ≤ M := by
    intro s y hs hy
    rw [Valuation.map_neg, map_mul]
    exact (pow_le_pow_left' (mul_le_of_le_one_left' hs) 7).trans hy
  have w715728 : w n ^ 7 ≤ M := by
    have e2 : n = X + -(sg * c) + -(sh * a) := by rw [hX]; ring
    rw [e2]
    exact w749567 w M _ _ (w749567 w M _ _ w540962 (w387345 _ _ w917250 hcM))
      (w387345 _ _ w430599 haM)
  refine ⟨?_, w715728⟩
  have h2s : ∀ s : F, w s ≤ 1 → w (-(2 * s)) < 1 := by
    intro s hs
    rw [Valuation.map_neg, map_mul]
    calc w 2 * w s ≤ w 2 * 1 := mul_le_mul' le_rfl hs
      _ < 1 := by rwa [mul_one]
  have w980009 : w (-(2 * sg * sh)) < 1 := by
    rw [Valuation.map_neg, map_mul, map_mul]
    calc w 2 * w sg * w sh ≤ w 2 * 1 * 1 := mul_le_mul' (mul_le_mul' le_rfl w917250) w430599
      _ < 1 := by rwa [mul_one, mul_one]
  have w694113 : v674267 D δ q u - X ^ 2 - a * c = w510753 * c * c + w156232 * a * a + (-(2 * sg)) * n * c +
      (-(2 * sh)) * n * a + (-(2 * sg * sh)) * a * c := by
    rw [w502788, hX]; ring
  rw [w694113]
  refine w157056 w _ _ _ ?_ (w190034 w M _ _ _ w980009 haM hcM w646646)
  refine w157056 w _ _ _ ?_ (w190034 w M _ _ _ (h2s _ w430599) w715728 haM w646646)
  refine w157056 w _ _ _ ?_ (w190034 w M _ _ _ (h2s _ w917250) w715728 hcM w646646)
  exact w157056 w _ _ _ (w190034 w M _ _ _ w737166 hcM hcM w646646)
    (w190034 w M _ _ _ w216287 haM haM w646646)

theorem w221620 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {p : ℕ}
    (hA : v090508 p w δ) : δ 0 = 0 := by
  have h := hA.mul 0 0
  simp only [mul_zero, zero_mul, map_zero, sub_zero] at h
  simpa using h

theorem w133286 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : v090508 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 := w221620 hA
  have h1 := hA.mul 1 1
  have h2 := hA.add 1 (-1)
  simp only [mul_one, one_mul, map_one, Valuation.map_neg, max_self, add_neg_cancel, h0,
    Nat.cast_ofNat] at h1 h2
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) + (δ 1 - δ 1 - δ 1) := by ring
  rw [e]
  exact Valuation.map_add_le w (by rwa [Valuation.map_neg]) h1

theorem w645546 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (h : w (x - y) ≤ M) (hy : w y ≤ M) : w x ≤ M := by
  simpa using Valuation.map_add_le w h hy

theorem w459566 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : v407895 D (-x) = v407895 D x := by
  simp [v407895, neg_div_neg_eq]

theorem w940886 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : w403562 D δ g h = -w403562 D δ h g := by
  simp only [w403562, symbol]
  ring

theorem w002320 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : v090508 2 w δ) (w279899 : (2 : F) ≠ 0) {g g' h : F}
    (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (w403562 D δ (g * g') h - w403562 D δ g h - w403562 D δ g' h) ≤ w (v407895 D h) := by
  have hm := hA.mul g g'
  simp only [Nat.cast_ofNat] at hm
  obtain ⟨A, w948971⟩ : ∃ A, A = δ (g * g') - g * δ g' - g' * δ g := ⟨_, rfl⟩
  rw [← w948971] at hm
  have e : w403562 D δ (g * g') h - w403562 D δ g h - w403562 D δ g' h = A * v407895 D h / (g * g' * 2) := by
    have hd : δ (g * g') = A + g * δ g' + g' * δ g := by rw [w948971]; ring
    simp only [w403562, symbol, v407895, hd, Derivation.leibniz, smul_eq_mul]
    field_simp
    ring
  rw [e, map_div₀, map_mul, map_mul, map_mul]
  have hpos : 0 < w g * w g' * w 2 := by
    simp only [zero_lt_iff, ne_eq, mul_eq_zero, Valuation.zero_iff, not_or]
    exact ⟨⟨hg, hg'⟩, w279899⟩
  rw [div_le_iff₀ hpos]
  calc w A * w (v407895 D h) ≤ w 2 * (w g * w g') * w (v407895 D h) := mul_le_mul_left hm _
    _ = w (v407895 D h) * (w g * w g' * w 2) := by ac_rfl

theorem w943737 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : v090508 2 w δ) (w279899 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : w (w403562 D δ (-g) h - w403562 D δ g h) ≤ w (v407895 D h) := by
  have h1 := w002320 D w δ hA w279899 (neg_ne_zero.mpr one_ne_zero) hg hh
  rw [neg_one_mul] at h1
  have h0 : w (w403562 D δ (-1) h) ≤ w (v407895 D h) := by
    have hn := w133286 hA
    have e : w403562 D δ (-1) h = -(δ (-1) * v407895 D h / 2) := by
      simp only [w403562, symbol, v407895, map_neg, Derivation.map_one_eq_zero, neg_zero, mul_zero,
        sub_zero]
      field_simp
    rw [e, Valuation.map_neg, map_div₀, map_mul]
    have hp : 0 < w 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr w279899)
    rw [div_le_iff₀ hp]
    calc w (δ (-1)) * w (v407895 D h) ≤ w 2 * w (v407895 D h) := mul_le_mul_left hn _
      _ = w (v407895 D h) * w 2 := mul_comm _ _
  have e2 : w403562 D δ (-g) h - w403562 D δ g h =
      (w403562 D δ (-g) h - w403562 D δ (-1) h - w403562 D δ g h) + w403562 D δ (-1) h := by ring
  rw [e2]
  exact Valuation.map_add_le w h1 h0

theorem w244528 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : v090508 2 w δ)
    (w279899 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (w403562 D δ g (-h) - w403562 D δ g h) ≤ w (v407895 D g) := by
  have e : w403562 D δ g (-h) - w403562 D δ g h = -(w403562 D δ (-h) g - w403562 D δ h g) := by
    rw [w940886 D δ g (-h), w940886 D δ g h]
    ring
  rw [e, Valuation.map_neg]
  exact w943737 D w δ hA w279899 hh hg

theorem w393892 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : v090508 2 w δ)
    (w279899 : (2 : F) ≠ 0) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (w403562 D δ (g / g') h - (w403562 D δ g h - w403562 D δ g' h)) ≤ w (v407895 D h) := by
  have h1 := w002320 D w δ hA w279899 (div_ne_zero hg hg') hg' hh
  rw [div_mul_cancel₀ g hg'] at h1
  have e : w403562 D δ (g / g') h - (w403562 D δ g h - w403562 D δ g' h) =
      -(w403562 D δ g h - w403562 D δ (g / g') h - w403562 D δ g' h) := by ring
  rw [e, Valuation.map_neg]
  exact h1

theorem w544386 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : v090508 2 w δ)
    (w279899 : (2 : F) ≠ 0) {g h h' : F} (hg : g ≠ 0) (hh : h ≠ 0) (hh' : h' ≠ 0) :
    w (w403562 D δ g (h / h') - (w403562 D δ g h - w403562 D δ g h')) ≤ w (v407895 D g) := by
  have e : w403562 D δ g (h / h') - (w403562 D δ g h - w403562 D δ g h') =
      -(w403562 D δ (h / h') g - (w403562 D δ h g - w403562 D δ h' g)) := by
    rw [w940886 D δ g (h / h'), w940886 D δ g h, w940886 D δ g h']
    ring
  rw [e, Valuation.map_neg]
  exact w393892 D w δ hA w279899 hh hh' hg

theorem w822951 {F : Type} [Field F] (w : Valuation F Γ) {x y z X Y Z : F} {M : Γ}
    (hx : w x = w z) (hy : w y = w z) (hz : z ≠ 0) (hk : w (y * X + x * Y) ≤ w (z * Z))
    (hX : w X ≤ M) (w512847 : w Z ≤ M) : w Y ≤ M := by
  have w333658 : 0 < w z := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hz)
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact w333658.ne hx
  have e : Y = ((y * X + x * Y) - y * X) / x := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hx0]
  rw [e, map_div₀, hx, div_le_iff₀ w333658]
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · refine hk.trans ?_
    rw [map_mul, mul_comm]
    exact mul_le_mul_left w512847 _
  · rw [map_mul, hy, mul_comm]
    exact mul_le_mul_left hX _

theorem w697723 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w897359 D u) (σ : Equiv.Perm (Fin 4)) : w897359 D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  w727026 := by
    obtain ⟨i, j, h⟩ := hu.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w055436 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (δ q : F → F) (hL : Loc)
    (hu : w897359 D u) (h2 : w 2 < 1) (hA : v090508 2 w δ) (hF : w702175 w δ q) (hO : w831674 w u) :
    w114185 D w δ u ≤ max (f670928 D w u) (w (w403562 D δ (-u 1 / u 3) (-u 2 / u 3)) ^ 7) := by
  have w279899 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  obtain ⟨⟨-, -, w396276, -⟩, -⟩ := hL
  have w713276 : ∀ i, u i ≠ 0 := hu.ne
  have w264725 : ∀ i, w (u i) = n746359 w u := by
    intro i
    have hle : w (u i) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    by_contra hne'
    have hlt : w (u i) < w (u j) := lt_of_lt_of_eq (lt_of_le_of_ne hle hne') hj
    have h := hO i j
    rw [Valuation.map_add_eq_of_lt_right w hlt] at h
    exact (lt_irrefl _) (lt_of_lt_of_eq h hj)
  have w595136 : n746359 w u ≠ 0 := by
    rw [← w264725 0]
    exact (Valuation.ne_zero_iff w).mpr (w713276 0)
  have hnA : ∀ v : Fin 4 → F, (∀ i, w (v i) = n746359 w u) → n746359 w v = n746359 w u := by
    intro v w573381
    refine le_antisymm (Finset.sup_le fun i _ => (w573381 i).le) ?_
    rw [← w573381 0]
    exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)
  have hjk : ∀ v : Fin 4 → F, (∀ i, w (v i) = n746359 w u) →
      w648164 D w δ v = w (w403562 D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 := by
    intro v w573381
    unfold w648164
    rw [hnA v w573381, map_mul, map_pow, map_prod]
    simp only [w573381, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 4 w595136)
  obtain ⟨E, w730890⟩ : ∃ E, E = Finset.univ.sup fun c : Fin 4 × Fin 4 =>
      w (v407895 D (u c.1 / u c.2)) := ⟨_, rfl⟩
  have hE : ∀ i j, w (v407895 D (u i / u j)) ≤ E := fun i j => by
    rw [w730890]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (v407895 D (u c.1 / u c.2)))
      (Finset.mem_univ (i, j))
  have w881168 : E ^ 7 ≤ f670928 D w u := by
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun c : Fin 4 × Fin 4 => w (v407895 D (u c.1 / u c.2)))
    have hc' : E = w (v407895 D (u c.1 / u c.2)) := w730890.trans hc
    have hp : pp D w u c.1 c.2 = w (v407895 D (u c.1 / u c.2)) ^ 7 := by
      unfold pp
      rw [map_mul, map_mul, map_pow, w264725, w264725, ← sq]
      exact mul_div_cancel_left₀ _ (pow_ne_zero 2 w595136)
    rw [hc', ← hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ c)
  obtain ⟨M, w357003⟩ : ∃ M, M = max E (w (w403562 D δ (-u 1 / u 3) (-u 2 / u 3))) := ⟨_, rfl⟩
  have hom : ∀ i j, w (v407895 D (u i / u j)) ≤ M := fun i j => by
    rw [w357003]
    exact le_max_of_le_left (hE i j)
  have h3 : u 3 ≠ 0 := w713276 3
  have hq : ∀ i j, u i / u j ≠ 0 := fun i j => div_ne_zero (w713276 i) (w713276 j)
  have s0 : w (w403562 D δ (u 1 / u 3) (u 2 / u 3)) ≤ M := by
    have w513829 : w (w403562 D δ (-(u 1 / u 3)) (-(u 2 / u 3))) ≤ M := by
      rw [w357003, ← neg_div, ← neg_div]
      exact le_max_right _ _
    have hA1 := w943737 D w δ hA w279899 (hq 1 3) (neg_ne_zero.mpr (hq 2 3))
    rw [w459566, Valuation.map_sub_swap] at hA1
    have hB := w645546 w (hA1.trans (hom 2 3)) w513829
    have hA2 := w244528 D w δ hA w279899 (hq 1 3) (hq 2 3)
    rw [Valuation.map_sub_swap] at hA2
    exact w645546 w (hA2.trans (hom 1 3)) hB
  have w532320 := (w396276 K F D u hu w δ q h2 hA hF (w264725 3)).1
  have s1 : w (w403562 D δ (u 0 / u 3) (u 2 / u 3)) ≤ M :=
    w822951 w ((w264725 0).trans (w264725 3).symm) ((w264725 1).trans (w264725 3).symm) h3 w532320
      s0 (hom 2 3)
  have w538026 : ∀ i, w ((u ∘ Equiv.swap 1 2) i) = n746359 w u := fun i => w264725 _
  have w053627 := (w396276 K F D (u ∘ Equiv.swap 1 2) (w697723 hu _) w δ q h2 hA hF
    (by rw [hnA _ w538026]; exact w538026 3)).1
  have e0 : Equiv.swap (1 : Fin 4) 2 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have e1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := Equiv.swap_apply_left _ _
  have e2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := Equiv.swap_apply_right _ _
  have w694113 : Equiv.swap (1 : Fin 4) 2 3 = 3 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  simp only [Function.comp_apply, e0, e1, e2, w694113] at w053627
  have s2 : w (w403562 D δ (u 1 / u 3) (u 0 / u 3)) ≤ M := by
    have hX : w (w403562 D δ (u 2 / u 3) (u 1 / u 3)) ≤ M := by
      rw [w940886, Valuation.map_neg]
      exact s0
    have h' := w822951 w ((w264725 0).trans (w264725 3).symm) ((w264725 2).trans (w264725 3).symm)
      h3 w053627 hX (hom 1 3)
    rw [w940886, Valuation.map_neg]
    exact h'
  have hba : (u 1 / u 3) / (u 0 / u 3) = u 1 / u 0 := by field_simp
  have hca : (u 2 / u 3) / (u 0 / u 3) = u 2 / u 0 := by field_simp
  have w624511 : w (w403562 D δ (u 1 / u 0) (u 2 / u 0)) ≤ M := by
    have t1 := w393892 D w δ hA w279899 (hq 1 3) (hq 0 3)
      (div_ne_zero (hq 2 3) (hq 0 3))
    rw [hba, hca] at t1
    have t2 := w544386 D w δ hA w279899 (hq 1 3) (hq 2 3) (hq 0 3)
    rw [hca] at t2
    have w823203 := w544386 D w δ hA w279899 (hq 0 3) (hq 2 3) (hq 0 3)
    rw [hca] at w823203
    have w824370 : w403562 D δ (u 0 / u 3) (u 0 / u 3) = 0 := by simp [w403562, symbol]
    rw [w824370, sub_zero] at w823203
    have w747348 : w (w403562 D δ (u 1 / u 3) (u 2 / u 0)) ≤ M :=
      w645546 w (t2.trans (hom 1 3)) (Valuation.map_sub_le w s0 s2)
    have w583709 : w (w403562 D δ (u 0 / u 3) (u 2 / u 0)) ≤ M := w645546 w (w823203.trans (hom 0 3)) s1
    exact w645546 w (t1.trans (hom 2 0)) (Valuation.map_sub_le w w747348 w583709)
  unfold w114185
  refine Finset.sup_le fun k _ => ?_
  rw [hjk (u ∘ Equiv.swap 0 k) fun i => w264725 _]
  have hb : w (w403562 D δ ((u ∘ Equiv.swap 0 k) 1 / (u ∘ Equiv.swap 0 k) 3)
      ((u ∘ Equiv.swap 0 k) 2 / (u ∘ Equiv.swap 0 k) 3)) ≤ M := by
    fin_cases k <;> simp [Equiv.swap_apply_def] <;> assumption
  rw [w357003] at hb
  rcases le_max_iff.mp hb with h | h
  · exact le_max_of_le_left ((pow_le_pow_left' h 7).trans w881168)
  · exact le_max_of_le_right (pow_le_pow_left' h 7)

theorem w497507 {F : Type} [Field F] (w : Valuation F Γ) (H X P : F) (e J n : Γ)
    (hP : w P ^ 7 ≤ e ^ 2) (hX : w (H - X ^ 2 - P) ^ 7 < max e (w X ^ 7) ^ 2)
    (hn : n ≤ max e (w X ^ 7)) (w513829 : J ≤ max e n) (hH : w H ^ 7 < max e J ^ 2) :
    J ≤ e ∧ w H ^ 7 < e ^ 2 := by
  have w757178 : J ≤ e := by
    by_contra hc
    push Not at hc
    have w841737 : e < n := by
      rcases lt_max_iff.1 (lt_of_lt_of_le hc w513829) with h | h
      · exact absurd h (lt_irrefl e)
      · exact h
    have w108903 : J ≤ n := by rwa [max_eq_right w841737.le] at w513829
    have w681325 : e < w X ^ 7 := by
      rcases lt_max_iff.1 (lt_of_lt_of_le w841737 hn) with h | h
      · exact absurd h (lt_irrefl e)
      · exact h
    rw [max_eq_right w681325.le] at hX hn
    have hsq : (w X ^ 7) ^ 2 = w (X ^ 2) ^ 7 := by
      simp only [w.map_pow, ← pow_mul]
    have hP2 : w P < w (X ^ 2) := by
      apply lt_of_pow_lt_pow_left' 7
      rw [← hsq]
      exact lt_of_le_of_lt hP (pow_lt_pow_left₀ w681325 zero_le two_ne_zero)
    have hR : w (H - X ^ 2 - P) < w (X ^ 2) := by
      apply lt_of_pow_lt_pow_left' 7
      rwa [← hsq]
    have w740289 : w (P + (H - X ^ 2 - P)) < w (X ^ 2) := w.map_add_lt hP2 hR
    have w674471 : w H = w (X ^ 2) := by
      have hsplit : H = X ^ 2 + (P + (H - X ^ 2 - P)) := by ring
      rw [hsplit, w.map_add_eq_of_lt_left w740289]
    have w619423 : max e J ^ 2 ≤ w H ^ 7 := by
      rw [max_eq_right hc.le, w674471, ← hsq]
      exact pow_le_pow_left' (w108903.trans hn) 2
    exact absurd hH (not_lt.2 w619423)
  refine ⟨w757178, ?_⟩
  rwa [max_eq_left w757178] at hH

theorem w763033 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (c : Γ)
    (w573381 : ∀ k, w (v k) = c) : n746359 w v = c := by
  apply le_antisymm
  · exact Finset.sup_le fun k _ => (w573381 k).le
  · rw [← w573381 0]
    exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)

theorem w972603 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (c : Γ) (w573381 : ∀ k, w (v k) = c) (hc : c ≠ 0)
    (i j : Fin 4) : pp D w v i j = w (v407895 D (v i / v j)) ^ 7 := by
  unfold pp
  rw [w763033 w v c w573381, map_mul, map_mul, map_pow, w573381, w573381,
    show c * c * w (v407895 D (v i / v j)) ^ 7 = w (v407895 D (v i / v j)) ^ 7 * c ^ 2 by
      rw [sq, mul_comm]]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ hc)

theorem w192248 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : v407895 D (x / y) = v407895 D x - v407895 D y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  unfold v407895
  rw [h]
  field_simp
  ring

theorem w177109 {F : Type} [Field F] {w : Valuation F Γ} {u : Fin 4 → F}
    (hO : w831674 w u) (k : Fin 4) : w (u k) = n746359 w u := by
  obtain ⟨w450000, -, w532320⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have hle : w (u k) ≤ n746359 w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have h1 : w (u w450000) = n746359 w u := w532320.symm
  have h2 := hO w450000 k
  rw [Valuation.map_add_eq_of_lt_left w (h1 ▸ hlt), h1] at h2
  exact lt_irrefl _ h2

theorem w589574 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) (X : F)
    (hX : S.w579066 (v674267 D S.δ0 q0 u - X ^ 2 - v407895 D (u 1 / u 3) * v407895 D (u 2 / u 3)) ^ 7 <
      max (f670928 D S.w579066 u) (S.w579066 X ^ 7) ^ 2)
    (hH : S.w579066 (v674267 D S.δ0 q0 u) ^ 7 < f670928 D S.w579066 u ^ 2) :
    w224903 u S (X / v407895 D (u 1 / u 3)) := by
  obtain ⟨-, hu, -, -, -, -, w512847, hO⟩ := hS
  have hN : ∀ k, S.w579066 (u k) = n746359 S.w579066 u := w177109 hO
  have w595136 : n746359 S.w579066 u ≠ 0 := by
    rw [← hN 0]
    exact (map_ne_zero S.w579066).2 (hu.ne 0)
  have hpp : ∀ i j, pp D S.w579066 u i j = S.w579066 (v407895 D (u i / u j)) ^ 7 :=
    w972603 D S.w579066 u _ hN w595136
  have w266186 : ∀ (t : Fin 3) i j,
      pp D S.w579066 (w694462 t u) i j = S.w579066 (v407895 D (w694462 t u i / w694462 t u j)) ^ 7 :=
    fun t => w972603 D S.w579066 (w694462 t u) _ (fun k => hN _) w595136
  have hx : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (hu.ne k) (hu.ne 3)
  have hdiff : ∀ i j, v407895 D (u i / u j) = v407895 D (u i / u 3) - v407895 D (u j / u 3) := by
    intro i j
    rw [← w192248 D (hx i) (hx j)]
    congr 1
    field_simp [hu.ne i, hu.ne j, hu.ne 3]
  have w572075 : v407895 D (u 3 / u 3) = 0 := by
    rw [div_self (hu.ne 3)]
    simp [v407895]
  obtain ⟨M, hM⟩ : ∃ M, M = max (max (S.w579066 (v407895 D (u 0 / u 3))) (S.w579066 (v407895 D (u 1 / u 3))))
      (S.w579066 (v407895 D (u 2 / u 3))) := ⟨_, rfl⟩
  have haM : ∀ k, S.w579066 (v407895 D (u k / u 3)) ≤ M := by
    intro k
    fin_cases k <;> simp [hM, w572075]
  have hom : ∀ i j, S.w579066 (v407895 D (u i / u j)) ≤ M := fun i j => by
    rw [hdiff]
    exact (S.w579066.map_sub _ _).trans (max_le (haM i) (haM j))
  have w326149 : f670928 D S.w579066 u ≤ M ^ 7 := by
    unfold w439130.w559789.f670928
    exact Finset.sup_le fun c _ => by
      rw [hpp]
      exact pow_le_pow_left₀ zero_le (hom _ _) 7
  have w900252 : ∀ k, S.w579066 (v407895 D (u k / u 3)) ^ 7 ≤ f670928 D S.w579066 u := fun k => by
    rw [← hpp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.w579066 u c.1 c.2)
      (Finset.mem_univ (k, 3))
  have hMk : ∃ k, S.w579066 (v407895 D (u k / u 3)) = M := by
    rcases le_total (max (S.w579066 (v407895 D (u 0 / u 3))) (S.w579066 (v407895 D (u 1 / u 3))))
      (S.w579066 (v407895 D (u 2 / u 3))) with h | h
    · exact ⟨2, by rw [hM, max_eq_right h]⟩
    · rcases le_total (S.w579066 (v407895 D (u 0 / u 3))) (S.w579066 (v407895 D (u 1 / u 3))) with h' | h'
      · exact ⟨1, by rw [hM, max_eq_left h, max_eq_right h']⟩
      · exact ⟨0, by rw [hM, max_eq_left h, max_eq_left h']⟩
  have w401111 : M ^ 7 ≤ f670928 D S.w579066 u := by
    obtain ⟨k, hk⟩ := hMk
    rw [← hk]
    exact w900252 k
  have w646646 : M ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hu.w727026
    intro h0
    have h1 := hom i j
    rw [h0] at h1
    have h2 := (map_eq_zero S.w579066).1 (le_antisymm h1 zero_le)
    exact div_ne_zero hij (div_ne_zero (hu.ne i) (hu.ne j)) h2
  have w839736 : 0 < M := zero_lt_iff.2 w646646
  have hsum : u 0 / u 3 + u 1 / u 3 + u 2 / u 3 = -1 := by
    have h := hu.eq
    simp only [Fin.sum_univ_four] at h
    field_simp [hu.ne 3]
    linear_combination h
  have hDs : D (u 0 / u 3) + D (u 1 / u 3) + D (u 2 / u 3) = 0 := by
    rw [← map_add, ← map_add, hsum]
    simp
  have hR : v407895 D (u 0 / u 3) + v407895 D (u 1 / u 3) + v407895 D (u 2 / u 3) =
      v407895 D (u 0 / u 3) * (u 0 / u 3 + 1) + v407895 D (u 1 / u 3) * (u 1 / u 3 + 1) +
        v407895 D (u 2 / u 3) * (u 2 / u 3 + 1) := by
    have e : ∀ k, v407895 D (u k / u 3) * (u k / u 3) = D (u k / u 3) :=
      fun k => div_mul_cancel₀ _ (hx k)
    linear_combination -(e 0) - e 1 - e 2 - hDs
  have hη : ∀ k, S.w579066 (u k / u 3 + 1) < 1 := fun k => by
    rw [show u k / u 3 + 1 = (u k + u 3) / u 3 by field_simp [hu.ne 3], map_div₀, hN 3]
    exact (div_lt_one₀ (zero_lt_iff.2 w595136)).2 (hO k 3)
  have w220495 : ∀ k, S.w579066 (v407895 D (u k / u 3) * (u k / u 3 + 1)) < M := fun k => by
    rw [map_mul]
    calc _ ≤ M * S.w579066 (u k / u 3 + 1) := by gcongr; exact haM k
      _ < M * 1 := mul_lt_mul_of_pos_left (hη     k) w839736
      _ = M := mul_one M
  have w253493 : S.w579066 (v407895 D (u 0 / u 3) + v407895 D (u 1 / u 3) + v407895 D (u 2 / u 3)) < M := by
    rw [hR]
    exact S.w579066.map_add_lt (S.w579066.map_add_lt (w220495 0) (w220495 1)) (w220495 2)
  have h2 : S.w579066 2 < 1 := by
    have h := S.small
    simpa using h
  have w889174 : ∀ y, S.w579066 y ≤ M → S.w579066 (2 * y) < M := fun y hy => by
    rw [map_mul]
    calc S.w579066 2 * S.w579066 y ≤ S.w579066 2 * M := by gcongr
      _ < 1 * M := mul_lt_mul_of_pos_right h2               w839736
      _ = M := one_mul M
  have hz : ∀ t, f670928 D S.w579066 u ≤ o153732 D S.w579066 (w694462 t u) := fun t => not_lt.1 fun h => w512847 ⟨t, h⟩
  have key : ∀ y z : F, S.w579066 y < M → S.w579066 z < M →
      ¬ f670928 D S.w579066 u ≤ max (S.w579066 y ^ 7) (S.w579066 z ^ 7) := by
    intro y z hy hz' h
    have h7 := h.trans_lt (max_lt (pow_lt_pow_left₀ hy zero_le (by norm_num))
      (pow_lt_pow_left₀ hz' zero_le (by norm_num)))
    exact lt_irrefl _ (w401111.trans_lt h7)
  have n0 : o153732 D S.w579066 (w694462 0 u) =
      max (S.w579066 (v407895 D (u 0 / u 1)) ^ 7) (S.w579066 (v407895 D (u 2 / u 3)) ^ 7) := by
    unfold w439130.w559789.o153732
    rw [w266186, w266186]
    rfl
  have n1 : o153732 D S.w579066 (w694462 1 u) =
      max (S.w579066 (v407895 D (u 0 / u 2)) ^ 7) (S.w579066 (v407895 D (u 1 / u 3)) ^ 7) := by
    unfold w439130.w559789.o153732
    rw [w266186, w266186]
    rfl
  have w570428 : o153732 D S.w579066 (w694462 2 u) =
      max (S.w579066 (v407895 D (u 0 / u 3)) ^ 7) (S.w579066 (v407895 D (u 2 / u 1)) ^ 7) := by
    unfold w439130.w559789.o153732
    rw [w266186, w266186]
    rfl
  have hc' : S.w579066 (v407895 D (u 2 / u 3)) = M := by
    by_contra w713276
    have hlt := lt_of_le_of_ne (haM 2) w713276
    refine key (v407895 D (u 0 / u 1)) (v407895 D (u 2 / u 3)) ?_ hlt (n0 ▸ hz 0)
    rw [show v407895 D (u 0 / u 1) = (v407895 D (u 0 / u 3) + v407895 D (u 1 / u 3) + v407895 D (u 2 / u 3)) -
      2 * v407895 D (u 1 / u 3) - v407895 D (u 2 / u 3) by rw [hdiff]; ring]
    exact S.w579066.map_sub_lt (S.w579066.map_sub_lt w253493 (w889174 _ (haM 1))) hlt
  have ha' : S.w579066 (v407895 D (u 1 / u 3)) = M := by
    by_contra w713276
    have hlt := lt_of_le_of_ne (haM 1) w713276
    refine key (v407895 D (u 0 / u 2)) (v407895 D (u 1 / u 3)) ?_ hlt (n1 ▸ hz 1)
    rw [show v407895 D (u 0 / u 2) = (v407895 D (u 0 / u 3) + v407895 D (u 1 / u 3) + v407895 D (u 2 / u 3)) -
      v407895 D (u 1 / u 3) - 2 * v407895 D (u 2 / u 3) by rw [hdiff]; ring]
    exact S.w579066.map_sub_lt (S.w579066.map_sub_lt w253493 hlt) (w889174 _ (haM 2))
  have ha0 : S.w579066 (v407895 D (u 0 / u 3)) = M := by
    by_contra w713276
    have hlt := lt_of_le_of_ne (haM 0) w713276
    refine key (v407895 D (u 0 / u 3)) (v407895 D (u 2 / u 1)) hlt ?_ (w570428 ▸ hz 2)
    rw [show v407895 D (u 2 / u 1) = (v407895 D (u 0 / u 3) + v407895 D (u 1 / u 3) + v407895 D (u 2 / u 3)) -
      v407895 D (u 0 / u 3) - 2 * v407895 D (u 1 / u 3) by rw [hdiff]; ring]
    exact S.w579066.map_sub_lt (S.w579066.map_sub_lt w253493 hlt) (w889174 _ (haM 1))
  have hac : S.w579066 (v407895 D (u 1 / u 3) + v407895 D (u 2 / u 3)) = M := by
    rw [show v407895 D (u 1 / u 3) + v407895 D (u 2 / u 3) = -v407895 D (u 0 / u 3) +
      (v407895 D (u 0 / u 3) + v407895 D (u 1 / u 3) + v407895 D (u 2 / u 3)) by ring,
      S.w579066.map_add_eq_of_lt_left, S.w579066.map_neg, ha0]
    rw [S.w579066.map_neg, ha0]
    exact w253493
  have hP : S.w579066 (v407895 D (u 1 / u 3) * v407895 D (u 2 / u 3)) = M ^ 2 := by
    rw [map_mul, ha', hc', sq]
  have w394813 : S.w579066 X ^ 7 ≤ f670928 D S.w579066 u := by
    by_contra hgt
    rw [not_le] at hgt
    rw [max_eq_right hgt.le, show (S.w579066 X ^ 7) ^ 2 = (S.w579066 X ^ 2) ^ 7 by
      rw [← pow_mul, ← pow_mul]] at hX
    have hE := lt_of_pow_lt_pow_left₀ 7 zero_le hX
    have w837062 : S.w579066 (v674267 D S.δ0 q0 u) < S.w579066 X ^ 2 := by
      refine lt_of_pow_lt_pow_left₀ 7 zero_le (hH.trans ?_)
      rw [show (S.w579066 X ^ 2) ^ 7 = (S.w579066 X ^ 7) ^ 2 by rw [← pow_mul, ← pow_mul]]
      exact pow_lt_pow_left₀ hgt zero_le two_ne_zero
    have hP' : S.w579066 (v407895 D (u 1 / u 3) * v407895 D (u 2 / u 3)) < S.w579066 X ^ 2 := by
      rw [hP]
      exact pow_lt_pow_left₀ (lt_of_pow_lt_pow_left₀ 7 zero_le (w401111.trans_lt hgt)) zero_le
        two_ne_zero
    have h3 : S.w579066 (X ^ 2) < S.w579066 X ^ 2 := by
      rw [show X ^ 2 = v674267 D S.δ0 q0 u - (v674267 D S.δ0 q0 u - X ^ 2 -
        v407895 D (u 1 / u 3) * v407895 D (u 2 / u 3)) - v407895 D (u 1 / u 3) * v407895 D (u 2 / u 3) by ring]
      exact S.w579066.map_sub_lt (S.w579066.map_sub_lt w837062 hE) hP'
    rw [map_pow] at h3
    exact lt_irrefl _ h3
  have hmax : max (f670928 D S.w579066 u) (S.w579066 X ^ 7) ≤ M ^ 7 := max_le w326149 (w394813.trans w326149)
  have w361125 : (M ^ 7) ^ 2 = (M ^ 2) ^ 7 := by rw [← pow_mul, ← pow_mul]
  have hE : S.w579066 (v674267 D S.δ0 q0 u - X ^ 2 - v407895 D (u 1 / u 3) * v407895 D (u 2 / u 3)) < M ^ 2 := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le (hX.trans_le ?_)
    rw [← w361125]
    exact pow_le_pow_left₀ zero_le hmax 2
  have w775326 : S.w579066 (v674267 D S.δ0 q0 u) < M ^ 2 := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le (hH.trans_le ?_)
    rw [← w361125]
    exact pow_le_pow_left₀ zero_le w326149 2
  have hY : S.w579066 (X ^ 2 - v407895 D (u 1 / u 3) * v407895 D (u 2 / u 3)) < M ^ 2 := by
    rw [show X ^ 2 - v407895 D (u 1 / u 3) * v407895 D (u 2 / u 3) = v674267 D S.δ0 q0 u -
      (v674267 D S.δ0 q0 u - X ^ 2 - v407895 D (u 1 / u 3) * v407895 D (u 2 / u 3)) -
      2 * (v407895 D (u 1 / u 3) * v407895 D (u 2 / u 3)) by ring]
    refine S.w579066.map_sub_lt (S.w579066.map_sub_lt w775326 hE) ?_
    rw [map_mul, hP]
    exact mul_lt_of_lt_one_left (pow_pos w839736 2) h2
  have hX2 : S.w579066 X ^ 2 = M ^ 2 := by
    rw [← map_pow, ← hP]
    exact S.w579066.map_eq_of_sub_lt (by rw [hP]; exact hY)
  have w167091 : S.w579066 X = M :=
    le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le hX2.le)
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le hX2.ge)
  have w350689 : v407895 D (u 1 / u 3) ≠ 0 := fun h => w646646 (by rw [← ha', h, map_zero])
  have hτ : S.w579066 (X / v407895 D (u 1 / u 3)) = 1 := by
    rw [map_div₀, w167091, ha', div_self w646646]
  refine ⟨w350689, ?_, hτ, ?_⟩
  · rw [show v407895 D (u 2 / u 3) - (X / v407895 D (u 1 / u 3)) ^ 2 * v407895 D (u 1 / u 3) =
      -(X ^ 2 - v407895 D (u 1 / u 3) * v407895 D (u 2 / u 3)) / v407895 D (u 1 / u 3) by
        field_simp
        ring, map_div₀, Valuation.map_neg, ha']
    exact (div_lt_iff₀ w839736).2 (by rw [← sq]; exact hY)
  · have e : (X / v407895 D (u 1 / u 3) + 1) ^ 2 =
        (v407895 D (u 1 / u 3) + v407895 D (u 2 / u 3)) / v407895 D (u 1 / u 3) +
          ((X ^ 2 - v407895 D (u 1 / u 3) * v407895 D (u 2 / u 3)) / v407895 D (u 1 / u 3) ^ 2 +
            2 * (X / v407895 D (u 1 / u 3))) := by
      field_simp
      ring
    have h1 : S.w579066 ((v407895 D (u 1 / u 3) + v407895 D (u 2 / u 3)) / v407895 D (u 1 / u 3)) = 1 := by
      rw [map_div₀, hac, ha', div_self w646646]
    have hsq : S.w579066 ((X / v407895 D (u 1 / u 3) + 1) ^ 2) = 1 := by
      rw [e, S.w579066.map_add_eq_of_lt_left, h1]
      rw [h1]
      refine S.w579066.map_add_lt ?_ ?_
      · rw [map_div₀, map_pow, ha']
        exact (div_lt_one₀ (pow_pos w839736 2)).2 hY
      · rw [map_mul, hτ, mul_one]
        exact h2
    rw [map_pow] at hsq
    exact le_antisymm
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le (by rw [hsq, one_pow]))
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le (by rw [hsq, one_pow]))

theorem w735278 {a : Γ} (ha : a ≠ 0) :
    ∃ r : ℝ, ∃ n : ℤ, a = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ∧
      w553964 a = r ∧ w875373 a = -n := by
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  refine ⟨(ofLex (Multiplicative.toAdd b)).1, (ofLex (Multiplicative.toAdd b)).2, ?_, ?_, ?_⟩
  · rfl
  · simp [w553964, ha]
  · simp [w875373, ha]

theorem w437724 (r s : ℝ) (n m : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) <
      ((Multiplicative.ofAdd (toLex (s, m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔
      r < s ∨ r = s ∧ n < m := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem w857042 :
    (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem w185595 : w875373 (1 : Γ) = 0 := by
  have h1 := w857042
  rw [h1]; simp [w875373]

theorem w748499 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w875373 (a * b) = w875373 a + w875373 b := by
  obtain ⟨r, n, rfl, -, hn⟩ := w735278 ha
  obtain ⟨s, m, rfl, -, hm⟩ := w735278 hb
  rw [hn, hm, ← WithZero.coe_mul, ← ofAdd_add]
  have h : ((Multiplicative.ofAdd (toLex (r, n) + toLex (s, m)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≠ 0 :=
    WithZero.coe_ne_zero
  simp only [w875373, h, dite_false, WithZero.unzero_coe, toAdd_ofAdd]
  show -(n + m) = -n + -m
  ring

theorem w865551 {a : Γ} (ha : a ≠ 0) (k : ℕ) : w875373 (a ^ k) = k * w875373 a := by
  induction k with
  | zero => rw [pow_zero, w185595]; simp
  | succ k ih =>
    rw [pow_succ, w748499 (pow_ne_zero _ ha) ha, ih]
    push_cast; ring

theorem w279234 (x : Γ) (hx : w553964 x = 0) : w875373 (max 1 x) = min 0 (w875373 x) := by
  by_cases h0 : x = 0
  · subst h0; rw [max_eq_left zero_le, w185595]; simp [w875373]
  obtain ⟨r, n, rfl, hr, hn⟩ := w735278 h0
  have hr0 : r = 0 := by rw [← hr, hx]
  subst hr0
  have h1 := w857042
  rw [hn]
  rcases le_or_gt n 0 with w143865 | w143865
  · have : ((Multiplicative.ofAdd (toLex ((0 : ℝ), n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤ 1 := by
      rw [h1, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
      right; exact ⟨rfl, w143865⟩
    rw [max_eq_left this, w185595]; omega
  · have : (1 : Γ) ≤
        ((Multiplicative.ofAdd (toLex ((0 : ℝ), n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
      rw [h1, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
      right; exact ⟨rfl, w143865.le⟩
    rw [max_eq_right this, ← hn]; omega

theorem w032321 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ha0 : w875373 a = 0) (w055743 : w875373 b = 0)
    (h : a < b) : w553964 a < w553964 b := by
  obtain ⟨r, n, rfl, hr, hn⟩ := w735278 ha
  obtain ⟨s, m, rfl, hs, hm⟩ := w735278 hb
  rw [w437724] at h
  rw [hr, hs]
  rcases h with h | ⟨-, h⟩
  · exact h
  · omega

theorem w147957 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : w553964 a < w553964 b) : a < b := by
  obtain ⟨r, n, rfl, hr, hn⟩ := w735278 ha
  obtain ⟨s, m, rfl, hs, hm⟩ := w735278 hb
  rw [w437724]; left; rwa [← hr, ← hs]

theorem w189584 : w553964 (1 : Γ) = 0 := by
  have h1 := w857042
  rw [h1]; simp [w553964]

theorem w961339 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : v407895 D (x / y) = v407895 D x - v407895 D y := by
  unfold v407895
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem w153158 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {p : ℕ} (S : v895175 p K F D) (d : S.Dir) {x y : F} (h : S.w579066 (x - y) < S.w579066 y) :
    S.w d x = S.w d y := by
  by_cases hxy : x - y = 0
  · rw [sub_eq_zero.mp hxy]
  have hy : y ≠ 0 := by
    intro hy; rw [hy, map_zero] at h; exact absurd h (not_lt.mpr zero_le)
  have h1 := w032321 ((S.w579066.ne_zero_iff).mpr hxy) ((S.w579066.ne_zero_iff).mpr hy)
    (S.w342915 _) (S.w342915 _) h
  rw [← S.size d (x - y), ← S.size d y] at h1
  have h2 := w147957 (((S.w d).ne_zero_iff).mpr hxy) (((S.w d).ne_zero_iff).mpr hy) h1
  have : x = y + (x - y) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left _ h2]

theorem w099905 {F : Type} [Field F] (v : Valuation F Γ) {s x : F} {N α : Γ}
    (hs : v s < N) (hx : v x ≤ α) (hα : α ≠ 0) : v (s * x) < N * α := by
  rw [map_mul]
  calc v s * v x ≤ v s * α := mul_le_mul_right hx _
    _ < N * α := (mul_lt_mul_iff_left₀ (zero_lt_iff.mpr hα)).mpr hs

theorem w058443 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) {τ : F} (hτ : w224903 u S τ) (d : S.Dir) :
    w875373 (f670928 D (S.w d) u) = 7 * (w875373 (S.w d (v407895 D (u 1 / u 3))) + 2 * min 0 (w875373 (S.w d τ))) := by
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS
  obtain ⟨w671926, hCA, hτ1, w506309⟩ := hτ
  have w713276 := hu.ne
  have h2 : S.w579066 (2 : F) < 1 := by simpa using S.small
  have hN : ∀ j, S.w579066 (u j) = n746359 S.w579066 u := by
    intro j
    apply le_antisymm (Finset.le_sup (f := fun i => S.w579066 (u i)) (Finset.mem_univ j))
    obtain ⟨k, -, hk⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.w579066 (u i))
    have hk' : n746359 S.w579066 u = S.w579066 (u k) := hk
    by_contra hlt
    rw [not_le, hk] at hlt
    have := hO k j
    rw [Valuation.map_add_eq_of_lt_left _ hlt, hk'] at this
    exact lt_irrefl _ this
  have hU : ∀ i, S.w d (u i) = S.w d (u 3) := by
    intro i
    rw [← Valuation.map_neg (S.w d) (u 3)]
    apply w153158
    rw [Valuation.map_neg, sub_neg_eq_add, hN 3]
    exact hO i 3
  have w070265 : n746359 (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hU i).le
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hu3 : S.w d (u 3) ≠ 0 := ((S.w d).ne_zero_iff).mpr (w713276 3)
  obtain ⟨E, hE⟩ : ∃ E : Fin 4 → F, E = fun i => v407895 D (u i) := ⟨_, rfl⟩
  have hom : ∀ i j, v407895 D (u i / u j) = E i - E j := fun i j => by
    rw [hE]; exact w961339 D (w713276 i) (w713276 j)
  have he : ∀ i, u i * E i = D (u i) := fun i => by
    rw [hE]; simp only [v407895]; field_simp [w713276 i]
  rw [hom] at w671926 hCA
  rw [hom] at hCA
  rw [hom]
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    have := congrArg D hsum; simpa [map_add] using this
  have hrel : u 0 * (E 0 - E 3) + u 1 * (E 1 - E 3) + u 2 * (E 2 - E 3) = 0 := by
    linear_combination he 0 + he 1 + he 2 + he 3 + hD - E 3 * hsum
  set A := E 1 - E 3 with w948971
  set B := E 0 - E 3 with w332491
  set C := E 2 - E 3 with w517777
  set α := S.w579066 A with hα
  have hα0 : α ≠ 0 := (S.w579066.ne_zero_iff).mpr w671926
  have w996709 : (0 : Γ) < α := zero_lt_iff.mpr hα0
  have w990699 : S.w579066 (u 3) ≠ 0 := (S.w579066.ne_zero_iff).mpr (w713276 3)
  have hQ : S.w579066 (τ ^ 2 * A) = α := by rw [map_mul, map_pow, hτ1, one_pow, one_mul]
  have hP : S.w579066 ((τ + 1) ^ 2 * A) = α := by rw [map_mul, map_pow, w506309, one_pow, one_mul]
  have w336141 : S.w579066 (τ * A) = α := by rw [map_mul, hτ1, one_mul]
  have hC : S.w579066 C = α := by
    rw [← hQ]; apply Valuation.map_eq_of_sub_lt; rw [hQ]; exact hCA
  have hB : S.w579066 B ≤ α := by
    have e1 : u 0 * B = -(u 1 * A + u 2 * C) := by linear_combination hrel
    have e2 : S.w579066 (u 0 * B) ≤ S.w579066 (u 3) * α := by
      rw [e1, Valuation.map_neg]
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul, hN 1, hN 3]
      · rw [map_mul, hN 2, hN 3, hC]
    rw [map_mul, hN 0, ← hN 3] at e2
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr w990699)).mp e2
  have w951793 : ∀ x : F, S.w579066 x ≤ α → S.w579066 (2 * x) < α := fun x hx => by
    rw [map_mul]
    calc S.w579066 2 * S.w579066 x ≤ S.w579066 2 * α := mul_le_mul_right hx _
      _ < α := mul_lt_of_lt_one_left w996709 h2
  have w387345 : ∀ i x, S.w579066 x ≤ α → S.w579066 ((u i + u 3) * x) < S.w579066 (u 3) * α := fun i x hx =>
    w099905 _ (by rw [hN 3]; exact hO i 3) hx hα0
  have w256562 : S.w579066 (B + A + C) < α := by
    have e1 : u 3 * (B + A + C) = (u 0 + u 3) * B + (u 1 + u 3) * A + (u 2 + u 3) * C := by
      linear_combination -hrel
    have e2 : S.w579066 (u 3 * (B + A + C)) < S.w579066 (u 3) * α := by
      rw [e1]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (w387345 0 B hB) (w387345 1 A le_rfl))
        (w387345 2 C hC.le)
    rw [map_mul] at e2
    exact (mul_lt_mul_iff_right₀ (zero_lt_iff.mpr w990699)).mp e2
  have w225942 : S.w d C = S.w d (τ ^ 2 * A) := by
    apply w153158; rw [hQ]; exact hCA
  have w144969 : S.w d B = S.w d ((τ + 1) ^ 2 * A) := by
    rw [← Valuation.map_neg (S.w d) B]
    apply w153158
    rw [hP, show -B - (τ + 1) ^ 2 * A = -(B + A + C) + (C - τ ^ 2 * A) + -(2 * (τ * A)) by ring]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ hCA) ?_
    · rw [Valuation.map_neg]; exact w256562
    · rw [Valuation.map_neg]; exact w951793 _ w336141.le
  have w941480 : S.w d (A - C) = S.w d ((τ + 1) ^ 2 * A) := by
    apply w153158
    rw [hP, show A - C - (τ + 1) ^ 2 * A = -(C - τ ^ 2 * A) + -(2 * (τ * A)) + -(2 * (τ ^ 2 * A))
      by ring]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · rw [Valuation.map_neg]; exact hCA
    · rw [Valuation.map_neg]; exact w951793 _ w336141.le
    · rw [Valuation.map_neg]; exact w951793 _ hQ.le
  have w598764 : S.w d (B - A) = S.w d (τ ^ 2 * A) := by
    rw [← Valuation.map_neg (S.w d) (B - A)]
    apply w153158
    rw [hQ, show -(B - A) - τ ^ 2 * A = -(B + A + C) + 2 * A + (C - τ ^ 2 * A) by ring]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ (w951793 _ le_rfl)) hCA
    rw [Valuation.map_neg]; exact w256562
  have w450080 : S.w d (B - C) = S.w d A := by
    rw [← Valuation.map_neg (S.w d) (B - C)]
    apply w153158
    rw [show -(B - C) - A = -(B + A + C) + 2 * C by ring]
    refine Valuation.map_add_lt _ ?_ (w951793 _ hC.le)
    rw [Valuation.map_neg]; exact w256562
  set M := max 1 (S.w d τ) with hM
  set T := M ^ 2 * S.w d A with hT
  have hM1 : 1 ≤ M := le_max_left _ _
  have w427540 : S.w d A ≤ T := by
    calc S.w d A = 1 * S.w d A := (one_mul _).symm
      _ ≤ T := mul_le_mul_left (one_le_pow_of_one_le' hM1 2) _
  have bQ : S.w d (τ ^ 2 * A) ≤ T := by
    rw [map_mul, map_pow]
    exact mul_le_mul_left (pow_le_pow_left' (le_max_right _ _) 2) _
  have w858668 : S.w d ((τ + 1) ^ 2 * A) ≤ T := by
    rw [map_mul, map_pow]
    refine mul_le_mul_left (pow_le_pow_left' ?_ 2) _
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_max_right _ _) ?_)
    rw [map_one]; exact le_max_left _ _

  have w986290 : S.w d (E 0 - E 1) ≤ T := by
    rw [show E 0 - E 1 = B - A by rw [w332491, w948971]; ring, w598764]; exact bQ
  have w058862 : S.w d (E 0 - E 2) ≤ T := by
    rw [show E 0 - E 2 = B - C by rw [w332491, w517777]; ring, w450080]; exact w427540
  have w177847 : S.w d (E 0 - E 3) ≤ T := w144969.le.trans w858668
  have w903376 : S.w d (E 1 - E 2) ≤ T := by
    rw [show E 1 - E 2 = A - C by rw [w948971, w517777]; ring, w941480]; exact w858668
  have w227430 : S.w d (E 1 - E 3) ≤ T := w427540
  have w480103 : S.w d (E 2 - E 3) ≤ T := w225942.le.trans bQ
  have w564439 : S.w d (E 1 - E 0) ≤ T := by rw [Valuation.map_sub_swap]; exact w986290
  have w838923 : S.w d (E 2 - E 0) ≤ T := by rw [Valuation.map_sub_swap]; exact w058862
  have w384068 : S.w d (E 3 - E 0) ≤ T := by rw [Valuation.map_sub_swap]; exact w177847
  have w681793 : S.w d (E 2 - E 1) ≤ T := by rw [Valuation.map_sub_swap]; exact w903376
  have w605400 : S.w d (E 3 - E 1) ≤ T := by rw [Valuation.map_sub_swap]; exact w227430
  have w238667 : S.w d (E 3 - E 2) ≤ T := by rw [Valuation.map_sub_swap]; exact w480103
  have hV : ∀ i j, S.w d (E i - E j) ≤ T := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | (rw [sub_self, map_zero]; exact zero_le)
      | exact w986290 | exact w058862 | exact w177847 | exact w564439 | exact w903376 | exact w227430
      | exact w838923 | exact w681793 | exact w480103 | exact w384068 | exact w605400 | exact w238667
  have hpp : ∀ i j, pp D (S.w d) u i j = S.w d (E i - E j) ^ 7 := by
    intro i j
    show S.w d (u i * u j * v407895 D (u i / u j) ^ 7) / n746359 (S.w d) u ^ 2 = _
    rw [map_mul, map_mul, map_pow, hU i, hU j, w070265, hom, pow_two]
    exact mul_div_cancel_left₀ _ (mul_ne_zero hu3 hu3)
  have hep : w439130.w559789.f670928 D (S.w d) u = T ^ 7 := by
    unfold w439130.w559789.f670928
    apply le_antisymm
    · exact Finset.sup_le fun c _ => by rw [hpp]; exact pow_le_pow_left' (hV c.1 c.2) 7
    · rcases le_total (S.w d τ) 1 with h | h
      · have w706548 : T = S.w d (E 1 - E 3) := by
          show M ^ 2 * S.w d A = S.w d A
          rw [show M = 1 from max_eq_left h, one_pow, one_mul]
        rw [w706548, ← hpp 1 3]
        exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
          (Finset.mem_univ (1, 3))
      · have w706548 : T = S.w d (E 2 - E 3) := by
          show M ^ 2 * S.w d A = S.w d C
          rw [show M = S.w d τ from max_eq_right h, w225942, map_mul, map_pow]
        rw [w706548, ← hpp 2 3]
        exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
          (Finset.mem_univ (2, 3))
  have w646646 : M ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hM1)
  have w405486 : S.w d A ≠ 0 := ((S.w d).ne_zero_iff).mpr w671926
  have w404670 : T ≠ 0 := mul_ne_zero (pow_ne_zero 2 w646646) w405486
  have hlg : w553964 (S.w d τ) = 0 := by rw [S.size d τ, hτ1, w189584]
  rw [hep, w865551 w404670 7, hT, w748499 (pow_ne_zero 2 w646646) w405486,
    w865551 w646646 2, hM, w279234 _ hlg]
  push_cast
  ring

theorem w012149 {γ : Γ} (h : γ ≠ 0) :
    ∃ r : ℝ, ∃ n : ℤ,
      γ = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  refine ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
  conv_lhs => rw [← WithZero.coe_unzero h]
  rfl

theorem w477393 (r : ℝ) (n : ℤ) :
    w553964 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [w553964]

theorem w614610 (r : ℝ) (n : ℤ) :
    w875373 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [w875373]

theorem w824328 (r r' : ℝ) (n n' : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
      ((Multiplicative.ofAdd (toLex (r', n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex (r + r', n + n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem w008545 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) : w875373 (γ * η) = w875373 γ + w875373 η := by
  obtain ⟨r, n, rfl⟩ := w012149 hγ
  obtain ⟨r', n', rfl⟩ := w012149 hη
  rw [w824328, w614610, w614610, w614610]
  ring

theorem w650678 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) : w553964 (γ * η) = w553964 γ + w553964 η := by
  obtain ⟨r, n, rfl⟩ := w012149 hγ
  obtain ⟨r', n', rfl⟩ := w012149 hη
  rw [w824328, w477393, w477393, w477393]

theorem w866746 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) (h : w553964 γ = w553964 η) :
    γ ≤ η ↔ w875373 η ≤ w875373 γ := by
  obtain ⟨r, n, rfl⟩ := w012149 hγ
  obtain ⟨r', n', rfl⟩ := w012149 hη
  rw [w477393, w477393] at h
  subst h
  rw [w614610, w614610, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩

theorem w793554 {γ η : Γ} (hη : η ≠ 0) (h : w553964 γ < w553964 η) : γ < η := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact pos_iff_ne_zero.2 hη
  obtain ⟨r, n, rfl⟩ := w012149 hγ
  obtain ⟨r', n', rfl⟩ := w012149 hη
  rw [w477393, w477393] at h
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

theorem w424915 : w553964 (1 : Γ) = 0 ∧ w875373 (1 : Γ) = 0 := by
  have h : (1 : Γ) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h, w477393, w614610]
  simp

theorem w725414 {γ η : Γ} (hγ : γ ≠ 0) (h : γ ≤ η) : w553964 γ ≤ w553964 η := by
  by_contra hlt
  exact absurd h (not_le.mpr (w793554 hγ (lt_of_not_ge hlt)))

theorem w816271 {γ : Γ} (h : γ ≠ 0) : w553964 γ⁻¹ = -w553964 γ := by
  have e := w650678 h (inv_ne_zero h)
  rw [mul_inv_cancel₀ h, w424915.1] at e
  linarith

theorem w533069 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : w875373 (γ ^ n) = n * w875373 γ := by
  induction n with
  | zero => simp [w424915.2]
  | succ n ih =>
    rw [pow_succ, w008545 (pow_ne_zero _ h) h, ih]
    push_cast
    ring

theorem w037942 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    w553964 (max a b) = max (w553964 a) (w553964 b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (w725414 ha h)]
  · rw [max_eq_left h, max_eq_left (w725414 hb h)]


def w109768 (a b : Γ) : Prop := (a = 0 ↔ b = 0) ∧ w553964 a = w553964 b

theorem w907496 {a a' b b' : Γ} (ha : w109768 a a')
    (hb : w109768 b b') : w109768 (a * b) (a' * b') := by
  by_cases h0 : a = 0
  · have e : a' = 0 := ha.1.1 h0
    simp [w109768, h0, e]
  by_cases h1 : b = 0
  · have e : b' = 0 := hb.1.1 h1
    simp [w109768, h1, e]
  have w918091 : a' ≠ 0 := fun h => h0 (ha.1.2 h)
  have w860464 : b' ≠ 0 := fun h => h1 (hb.1.2 h)
  refine ⟨by simp [h0, h1, w918091, w860464], ?_⟩
  rw [w650678 h0 h1, w650678 w918091 w860464, ha.2, hb.2]

theorem w686266 {a a' : Γ} (ha : w109768 a a') :
    w109768 a⁻¹ a'⁻¹ := by
  by_cases h0 : a = 0
  · have e : a' = 0 := ha.1.1 h0
    simp [w109768, h0, e]
  have w918091 : a' ≠ 0 := fun h => h0 (ha.1.2 h)
  refine ⟨by simp [h0, w918091], ?_⟩
  rw [w816271 h0, w816271 w918091, ha.2]

theorem w113816 {a a' b b' : Γ} (ha : w109768 a a')
    (hb : w109768 b b') : w109768 (a / b) (a' / b') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact w907496 ha (w686266 hb)

theorem w697694 {a a' : Γ} (ha : w109768 a a') (n : ℕ) :
    w109768 (a ^ n) (a' ^ n) := by
  induction n with
  | zero => exact ⟨by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact w907496 ih ha

theorem w083390 {a a' b b' : Γ} (ha : w109768 a a')
    (hb : w109768 b b') : w109768 (max a b) (max a' b') := by
  by_cases h0 : a = 0
  · have e : a' = 0 := ha.1.1 h0
    rw [h0, e, max_eq_right zero_le, max_eq_right zero_le]
    exact hb
  by_cases h1 : b = 0
  · have e : b' = 0 := hb.1.1 h1
    rw [h1, e, max_eq_left zero_le, max_eq_left zero_le]
    exact ha
  have w918091 : a' ≠ 0 := fun h => h0 (ha.1.2 h)
  have w860464 : b' ≠ 0 := fun h => h1 (hb.1.2 h)
  refine ⟨⟨fun h => absurd h ?_, fun h => absurd h ?_⟩, ?_⟩
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h0) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 w918091) (le_max_left _ _))
  · rw [w037942 h0 h1, w037942 w918091 w860464, ha.2, hb.2]

theorem w465509 {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, w109768 (f i) (g i)) : w109768 (s.sup f) (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact w083390 (h i) ih

theorem w187906 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (g : F) : w109768 (S.w d g) (S.w579066 g) :=
  ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], S.size d g⟩

theorem w513350 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (v : Fin 4 → F) :
    w109768 (n746359 (S.w d) v) (n746359 S.w579066 v) :=
  w465509 _ _ _ fun i => w187906 S d (v i)

theorem w576587 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (v : Fin 4 → F) :
    w109768 (f670928 D (S.w d) v) (f670928 D S.w579066 v) :=
  w465509 _ _ _ fun _ =>
    w113816 (w187906 S d _)
      (w697694 (w513350 S d v) 2)

theorem w589050 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (δ : F → F) (v : Fin 4 → F) :
    w109768 (w648164 D (S.w d) δ v)
      (S.w579066 ((∏ i, v i) * w403562 D δ (v 1 / v 3) (v 2 / v 3) ^ 7) / n746359 S.w579066 v ^ 4) :=
  w113816 (w187906 S d _)
    (w697694 (w513350 S d v) 4)

theorem w510927 {a a0 b w277002 : Γ} (ha : w109768 a a0)
    (hb : w109768 b w277002) (hba : w277002 ≤ a0) (ha0 : a0 ≠ 0) :
    w875373 (max a b ^ 14) ≤ 14 * w875373 a := by
  have ha' : a ≠ 0 := fun h => ha0 (ha.1.1 h)
  rcases le_total b a with h | h
  · rw [max_eq_left h, w533069 ha']
    norm_num
  · have hb' : b ≠ 0 := by
      rintro rfl
      exact ha' (le_antisymm h zero_le)
    have w055743 : w277002 ≠ 0 := fun h' => hb' (hb.1.2 h')
    have h1 : w553964 b ≤ w553964 a := by
      rw [hb.2, ha.2]
      exact w725414 w055743 hba
    have h2 : w553964 a ≤ w553964 b := w725414 ha' h
    have h3 := (w866746 ha' hb' (le_antisymm h2 h1)).1 h
    rw [max_eq_right h, w533069 hb']
    push_cast
    omega


theorem w474494 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (w403562 D δ' g h) ≤ max (w (w403562 D δ g h)) (max (w (v407895 D g)) (w (v407895 D h))) := by
  have w279899 : (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).1 h2
  have hx : w ((δ' g - δ g - φ * D g) / g) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hg))]
    exact hc g
  have hy : w ((δ' h - δ h - φ * D h) / h) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hh))]
    exact hc h
  have he : w403562 D δ' g h = w403562 D δ g h + ((δ' g - δ g - φ * D g) / g * v407895 D h -
      (δ' h - δ h - φ * D h) / h * v407895 D g) / 2 := by
    simp only [w403562, symbol, v407895]
    field_simp
    ring
  have hb : w (((δ' g - δ g - φ * D g) / g * v407895 D h -
      (δ' h - δ h - φ * D h) / h * v407895 D g) / 2) ≤ max (w (v407895 D g)) (w (v407895 D h)) := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 h2)]
    refine le_trans (Valuation.map_sub _ _ _) ?_
    rw [map_mul, map_mul]
    refine max_le ?_ ?_
    · rw [mul_comm (max _ _)]
      exact le_trans (mul_le_mul_left hx _) (mul_le_mul_right (le_max_right _ _) _)
    · rw [mul_comm (max _ _)]
      exact le_trans (mul_le_mul_left hy _) (mul_le_mul_right (le_max_left _ _) _)
  rw [he]
  exact le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl hb)

theorem w561451 {a b Q N : Γ} (ha : a ≤ N) (hb : b ≤ N) (hN : N ≠ 0) :
    a * b * Q / N ^ 4 ≤ Q / N ^ 2 := by
  calc a * b * Q / N ^ 4 ≤ N * N * Q / N ^ 4 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_left (mul_le_mul_left (mul_le_mul' ha hb) Q) _
    _ = Q / N ^ 2 := by
        rw [← sq, show N ^ 4 = N ^ 2 * N ^ 2 by rw [← pow_add],
          mul_div_mul_left _ _ (pow_ne_zero 2 hN)]

theorem w101517 {a x y N : Γ} (h : x ≤ y) : a * x ^ 7 / N ≤ a * y ^ 7 / N := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) a) _

theorem w438025 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : n746359 w (u ∘ σ) = n746359 w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have e : u i = (u ∘ σ) (σ.symm i) := by simp
    rw [e]
    exact Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))

theorem w377809 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (u : Fin 4 → F) (w713276 : ∀ i, u i ≠ 0)
    (σ : Equiv.Perm (Fin 4)) (hk : w648164 D w δ (u ∘ σ) ≤ f670928 D w u) :
    w ((∏ i, (u ∘ σ) i) * w403562 D δ' ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) ^ 7) /
      n746359 w (u ∘ σ) ^ 4 ≤ f670928 D w u := by
  set v := u ∘ σ with w573381
  have w961853 : ∀ i, v i ≠ 0 := fun i => w713276 (σ i)
  have hle : ∀ i, w (v i) ≤ n746359 w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hN : n746359 w v ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (w961853 0))) (hle 0))
  have hpp : ∀ i j, pp D w v i j ≤ f670928 D w u := fun i j => by
    show w (v i * v j * v407895 D (v i / v j) ^ 7) / n746359 w v ^ 2 ≤ _
    rw [w573381, w438025]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ i, σ j))
  have w610183 := w474494 D w δ δ' φ h2 hc (div_ne_zero (w961853 1) (w961853 3))
    (div_ne_zero (w961853 2) (w961853 3))
  have hom : ∀ i, w (∏ i, v i) * w (v407895 D (v i / v 3)) ^ 7 / n746359 w v ^ 4 ≤ pp D w v i 3 →
      w (∏ i, v i) * w (v407895 D (v i / v 3)) ^ 7 / n746359 w v ^ 4 ≤ f670928 D w u :=
    fun i h => le_trans h (hpp i 3)
  rw [map_mul, map_pow]
  rcases le_max_iff.1 w610183 with h | h
  · refine le_trans (w101517 h) (le_trans (le_of_eq ?_) hk)
    show _ = w ((∏ i, v i) * w403562 D δ (v 1 / v 3) (v 2 / v 3) ^ 7) / n746359 w v ^ 4
    rw [map_mul, map_pow]
  rcases le_max_iff.1 h with h | h
  · refine le_trans (w101517 h) (hom 1 ?_)
    show _ ≤ w (v 1 * v 3 * v407895 D (v 1 / v 3) ^ 7) / n746359 w v ^ 2
    simp only [Fin.prod_univ_four, map_mul, map_pow]
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (v407895 D (v 1 / v 3)) ^ 7 / n746359 w v ^ 4
        = w (v 0) * w (v 2) * (w (v 1) * w (v 3) * w (v407895 D (v 1 / v 3)) ^ 7) / n746359 w v ^ 4 := by
          congr 1
          ac_rfl
      _ ≤ _ := w561451 (hle 0) (hle 2) hN
  · refine le_trans (w101517 h) (hom 2 ?_)
    show _ ≤ w (v 2 * v 3 * v407895 D (v 2 / v 3) ^ 7) / n746359 w v ^ 2
    simp only [Fin.prod_univ_four, map_mul, map_pow]
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (v407895 D (v 2 / v 3)) ^ 7 / n746359 w v ^ 4
        = w (v 0) * w (v 1) * (w (v 2) * w (v 3) * w (v407895 D (v 2 / v 3)) ^ 7) / n746359 w v ^ 4 := by
          congr 1
          ac_rfl
      _ ≤ _ := w561451 (hle 0) (hle 1) hN

theorem w298850 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : w897359 D u) : f670928 D w u ≠ 0 := by
  obtain ⟨i, j, h⟩ := hu.w727026
  have hq : u i / u j ≠ 0 := div_ne_zero (hu.ne i) (hu.ne j)
  have hN : n746359 w u ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu.ne 0)))
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)))
  have hp : pp D w u i j ≠ 0 := by
    refine div_ne_zero ?_ (pow_ne_zero _ hN)
    rw [Valuation.ne_zero_iff]
    exact mul_ne_zero (mul_ne_zero (hu.ne i) (hu.ne j)) (pow_ne_zero _ (div_ne_zero h hq))
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hp)
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))))


theorem w476432 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) (w513829 : w114185 D S.w579066 S.δ0 u ≤ f670928 D S.w579066 u) (d : S.Dir)
    (hd : ¬ w381277 D (S.w d) u) :
    v739766 u S d ≤ 14 * w875373 (f670928 D (S.w d) u) := by
  have hu : w897359 D u := hS.2.1
  obtain ⟨φ, hφ⟩ := S.compat d
  have w279899 : (2 : F) ≠ 0 := by
    have e := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at e
  have h2 : S.w579066 2 ≠ 0 := (Valuation.ne_zero_iff _).2 w279899
  have hc : ∀ g, S.w579066 (S.δ d g - S.δ0 g - φ * D g) ≤ S.w579066 2 * S.w579066 g := by
    intro g
    simpa using hφ g
  show w875373 (w492462 D (S.w d) (S.δ d) u) ≤ _
  rw [w439130.w559789.w492462, dif_neg hd]
  refine w510927 (w576587 S d u)
    (w465509 _ _ _ fun k => w589050 S d (S.δ d) (u ∘ Equiv.swap 0 k))
    (Finset.sup_le fun k _ => w377809 D S.w579066 S.δ0 (S.δ d) φ h2 hc u hu.ne
      (Equiv.swap 0 k) (le_trans ?_ w513829)) (w298850 D S.w579066 u hu)
  exact Finset.le_sup (f := fun k => w648164 D S.w579066 S.δ0 (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k)

namespace w752342

theorem w035276 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : w553964 γ < w553964 γ') :
    γ < γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [w553964, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl hl

theorem w741978 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : w875373 γ = w875373 γ')
    (hlt : γ < γ') : w553964 γ < w553964 γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [w553964, w875373, WithZero.coe_ne_zero, ↓reduceDIte,
    WithZero.unzero_coe] at ho ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at hlt
  rcases hlt with hl | ⟨_, h2⟩
  · exact hl
  · omega

theorem w988021 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    w553964 (γ * γ') = w553964 γ + w553964 γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [w553964, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe,
    toAdd_mul]
  rfl

theorem w034906 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) {x y z : F} (h : S.w579066 x < S.w579066 y) (hz : z ≠ 0)
    (w333658 : w553964 (S.w d z) = 0) :
    S.w d x < S.w d (y * z) := by
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := by
      rintro rfl
      exact lt_irrefl _ h
    rw [map_zero, map_mul]
    exact zero_lt_iff.mpr (mul_ne_zero ((S.w d).ne_zero_iff.mpr hy) ((S.w d).ne_zero_iff.mpr hz))
  · have hy : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      exact not_lt_zero h
    have w590547 : S.w d y ≠ 0 := (S.w d).ne_zero_iff.mpr hy
    have w775185 : S.w d z ≠ 0 := (S.w d).ne_zero_iff.mpr hz
    apply w035276 ((S.w d).ne_zero_iff.mpr hx)
      (by rw [map_mul]; exact mul_ne_zero w590547 w775185)
    rw [map_mul, w988021 w590547 w775185, w333658, add_zero, S.size, S.size]
    exact w741978 ((S.w579066).ne_zero_iff.mpr hx) ((S.w579066).ne_zero_iff.mpr hy)
      (by rw [S.w342915, S.w342915]) h

theorem w727448 (γ : Γ) (h : γ ≠ 0) : γ < 1 ↔ w553964 γ < 0 ∨ (w553964 γ = 0 ∧ 0 < w875373 γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  have h1 : ((x : Γ) < 1) ↔ x < 1 := by
    rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  rw [h1]
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff]
  simp only [ofLex_zero, Prod.fst_zero, Prod.snd_zero, neg_pos]

theorem w613022 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : v895175 2 K F D} (hO : w831674 S.w579066 u) (i : Fin 4) :
    S.w579066 (u i) = n746359 S.w579066 u := by
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.w579066 (u k))
  have hm' : n746359 S.w579066 u = S.w579066 (u m) := hm
  apply le_antisymm (Finset.le_sup (f := fun k => S.w579066 (u k)) (Finset.mem_univ i))
  by_contra hle
  have hlt : S.w579066 (u i) < S.w579066 (u m) := hm ▸ not_le.mp hle
  have h := hO i m
  rw [S.w579066.map_add_eq_of_lt_right hlt, hm'] at h
  exact lt_irrefl _ h

theorem w718763 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} (hu : w897359 D u) (hO : w831674 S.w579066 u)
    (i j k : Fin 4) :
    (u i + u j) / u k ≠ 0 ∧ w553964 (S.w579066 ((u i + u j) / u k)) < 0 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hs : u i + u j ≠ 0 := by
    by_cases hij : i = j
    · subst hij
      rw [← two_mul]
      exact mul_ne_zero two_ne_zero (hu.ne i)
    · exact hu.off i j hij
  have w713276 : (u i + u j) / u k ≠ 0 := div_ne_zero hs (hu.ne k)
  refine ⟨w713276, ?_⟩
  have hk : 0 < S.w579066 (u k) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hu.ne k))
  have h3 : S.w579066 ((u i + u j) / u k) < 1 := by
    rw [map_div₀, div_lt_one₀ hk, w613022 hO k]
    exact hO i j
  rcases (w727448 _ ((Valuation.ne_zero_iff _).mpr w713276)).mp h3 with h | h
  · exact h
  · exact absurd h.2 (by rw [S.w342915]; exact lt_irrefl 0)

theorem w235001 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) (d : S.Dir) (i j : Fin 4) :
    S.w d (u i / u j) = 1 ∧ w553964 (S.w d ((u i + u j) / u 3)) < 0 := by
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS
  refine ⟨?_, ?_⟩
  · obtain ⟨w713276, hlg⟩ := w718763 hu hO i j j
    have h1 : S.w d ((u i + u j) / u j) < 1 := by
      refine (w727448 _ ((Valuation.ne_zero_iff _).mpr w713276)).mpr (Or.inl ?_)
      rw [S.size]
      exact hlg
    have he : (u i + u j) / u j = u i / u j + 1 := by
      rw [add_div, div_self (hu.ne j)]
    rw [he, ← (S.w d).map_one] at h1
    have h2 := Valuation.map_sub_eq_of_lt_right (S.w d) h1
    rwa [add_sub_cancel_right, (S.w d).map_one] at h2
  · rw [S.size]
    exact (w718763 hu hO i j 3).2

theorem w780563 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    w553964 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [w553964]

theorem w941504 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    w553964 (a * b) = w553964 a + w553964 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, w780563, w780563, w780563,
    toAdd_mul, ofLex_add, Prod.fst_add]

theorem w550090 {a : Γ} (ha : a ≠ 0) (n : ℕ) : w553964 (a ^ n) = n * w553964 a := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul,
      show (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, w780563]
    rfl
  | succ n ih =>
    rw [pow_succ, w941504 (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem w131156 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) :
    w553964 a ≤ w553964 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [w780563, w780563]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | h
  · exact h.le
  · exact h.1.le

theorem w156260 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    v407895 D (x / y) = v407895 D x - v407895 D y := by
  unfold v407895
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem w484040 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {x : F} (h1 : w x = 1) :
    w (D x) = w (v407895 D x) := by
  unfold v407895
  rw [map_div₀, h1, div_one]

theorem w932079 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {c : Γ} (hc : c ≠ 0)
    (h : ∀ i, w (u i) = c) (i j : Fin 4) :
    pp D w u i j = w (v407895 D (u i / u j)) ^ 7 := by
  have hn : n746359 w u = c := by
    unfold n746359
    simp only [h]
    exact Finset.sup_const Finset.univ_nonempty c
  unfold pp
  rw [map_mul, map_mul, map_pow, h, h, hn, sq, mul_comm (c * c)]
  exact mul_div_cancel_right₀ _ (mul_ne_zero hc hc)

theorem w287452 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) {τ : F} (hτ : w224903 u S τ) :
    f670928 D S.w579066 u = S.w579066 (v407895 D (u 1 / u 3)) ^ 7 ∧ ∀ d, f670928 D (S.w d) u ≠ 0 ∧
      w553964 (f670928 D (S.w d) u) = 7 * w553964 (S.w d (v407895 D (u 1 / u 3))) := by
  have hS' := hS
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS'
  have w713276 : ∀ i, u i ≠ 0 := hu.ne
  obtain ⟨i0, -, w802658⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.w579066 (u i))
  have w069362 : n746359 S.w579066 u = S.w579066 (u i0) := by
    unfold n746359
    exact w802658
  have hw : ∀ i, S.w579066 (u i) = S.w579066 (u i0) := by
    intro i
    have hlt : S.w579066 (u i + u i0) < S.w579066 (-u i0) := by
      rw [Valuation.map_neg, ← w069362]
      exact hO i i0
    have e : u i = -u i0 + (u i + u i0) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ hlt, Valuation.map_neg]
  have h0 : S.w579066 (u i0) ≠ 0 := (_root_.map_ne_zero _).mpr (w713276 i0)
  have hq : ∀ i, S.w579066 (u i / u 3) = 1 := fun i => by rw [map_div₀, hw i, hw 3, div_self h0]
  have w289198 := w932079 D S.w579066 u h0 hw
  have hom : ∀ i j, v407895 D (u i / u j) = v407895 D (u i / u 3) - v407895 D (u j / u 3) := by
    intro i j
    rw [← w156260 D (div_ne_zero (w713276 i) (w713276 3)) (div_ne_zero (w713276 j) (w713276 3))]
    congr 1
    exact (div_div_div_cancel_right₀ (w713276 3) _ _).symm
  obtain ⟨ha0, hlt, hτ1, -⟩ := hτ
  have w630299 : S.w579066 (τ ^ 2 * v407895 D (u 1 / u 3)) = S.w579066 (v407895 D (u 1 / u 3)) := by
    rw [map_mul, map_pow, hτ1, one_pow, one_mul]
  have hc : S.w579066 (v407895 D (u 2 / u 3)) = S.w579066 (v407895 D (u 1 / u 3)) := by
    have e : v407895 D (u 2 / u 3) =
        τ ^ 2 * v407895 D (u 1 / u 3) + (v407895 D (u 2 / u 3) - τ ^ 2 * v407895 D (u 1 / u 3)) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [w630299]), w630299]
  have h3 : v407895 D (u 3 / u 3) = 0 := by
    rw [div_self (w713276 3)]
    unfold v407895
    simp
  have hsum : u 0 / u 3 = -(u 1 / u 3) - u 2 / u 3 - 1 := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    have w977972 := w713276 3
    field_simp
    linear_combination e
  have hw0 : S.w579066 (v407895 D (u 0 / u 3)) ≤ S.w579066 (v407895 D (u 1 / u 3)) := by
    have w121947 : D (-(u 1 / u 3) - u 2 / u 3 - 1) = -D (u 1 / u 3) - D (u 2 / u 3) := by
      rw [map_sub D, map_sub D, map_neg D, Derivation.map_one_eq_zero, sub_zero]
    rw [← w484040 D S.w579066 (hq 0), hsum, w121947]
    calc S.w579066 (-D (u 1 / u 3) - D (u 2 / u 3))
        ≤ max (S.w579066 (-D (u 1 / u 3))) (S.w579066 (D (u 2 / u 3))) := Valuation.map_sub _ _ _
      _ = S.w579066 (v407895 D (u 1 / u 3)) := by
        rw [Valuation.map_neg, w484040 D S.w579066 (hq 1),
          w484040 D S.w579066 (hq 2), hc, max_self]
  have hk : ∀ k, S.w579066 (v407895 D (u k / u 3)) ≤ S.w579066 (v407895 D (u 1 / u 3)) := by
    intro k
    fin_cases k
    · exact hw0
    · exact le_rfl
    · exact hc.le
    · show S.w579066 (v407895 D (u 3 / u 3)) ≤ _
      rw [h3, map_zero]
      exact zero_le
  have hb : ∀ i j, S.w579066 (v407895 D (u i / u j)) ≤ S.w579066 (v407895 D (u 1 / u 3)) := by
    intro i j
    rw [hom]
    exact (Valuation.map_sub _ _ _).trans (max_le (hk i) (hk j))
  have w371983 : f670928 D S.w579066 u = S.w579066 (v407895 D (u 1 / u 3)) ^ 7 := by
    unfold f670928
    apply le_antisymm
    · exact Finset.sup_le fun c _ => by
        show pp D S.w579066 u c.1 c.2 ≤ _
        rw [w289198]
        exact pow_le_pow_left' (hb _ _) 7
    · rw [← w289198 1 3]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.w579066 u c.1 c.2)
        (Finset.mem_univ (1, 3))
  refine ⟨w371983, fun d => ?_⟩
  have w658379 : S.w d (u 3) ≠ 0 := (_root_.map_ne_zero _).mpr (w713276 3)
  have w573381 : ∀ i, S.w d (u i) = S.w d (u 3) := fun i => by
    have e := (w235001 hS d i 3).1
    rw [map_div₀, div_eq_one_iff_eq w658379] at e
    exact e
  have w911035 := w932079 D (S.w d) u w658379 w573381
  have w351263 : S.w d (v407895 D (u 1 / u 3)) ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have hle : S.w d (v407895 D (u 1 / u 3)) ^ 7 ≤ f670928 D (S.w d) u := by
    rw [← w911035 1 3]
    unfold f670928
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ (1, 3))
  have w564710 : S.w d (v407895 D (u 1 / u 3)) ^ 7 ≠ 0 := pow_ne_zero 7 w351263
  have w362511 : f670928 D (S.w d) u ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr w564710) hle)
  refine ⟨w362511, ?_⟩
  obtain ⟨c, -, w173639⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
  have w813682 : f670928 D (S.w d) u = S.w d (v407895 D (u c.1 / u c.2)) ^ 7 := by
    rw [← w911035]
    exact w173639
  have w211676 : S.w d (v407895 D (u c.1 / u c.2)) ≠ 0 := fun h =>
    w362511 (by rw [w813682, h, zero_pow (by norm_num)])
  have hm0 : S.w579066 (v407895 D (u c.1 / u c.2)) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero (S.w d)).mp w211676)
  have w008899 : S.w579066 (v407895 D (u 1 / u 3)) ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have h1 : w553964 (S.w d (v407895 D (u c.1 / u c.2))) ≤ w553964 (S.w d (v407895 D (u 1 / u 3))) := by
    rw [S.size, S.size]
    exact w131156 hm0 w008899 (hb _ _)
  have h2 : w553964 (S.w d (v407895 D (u 1 / u 3)) ^ 7) ≤ w553964 (S.w d (v407895 D (u c.1 / u c.2)) ^ 7) := by
    rw [← w813682]
    exact w131156 w564710 w362511 hle
  rw [w550090 w351263, w550090 w211676] at h2
  rw [w813682, w550090 w211676]
  push_cast at h2 ⊢
  linarith

theorem w309283 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    w553964 (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [w553964]

theorem w608338 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w553964 (x * y) = w553964 x + w553964 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, w309283, w309283, w309283,
    toAdd_mul]
  rfl

theorem w181018 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w553964 (x / y) = w553964 x - w553964 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_div, w309283, w309283, w309283,
    toAdd_div]
  rfl

theorem w533628 (x : Γ) (n : ℕ) : w553964 (x ^ n) = n * w553964 x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← WithZero.coe_one, w309283]
    rfl
  | succ n ih =>
    by_cases hx : x = 0
    · subst hx
      simp [w553964]
    · rw [pow_succ, w608338 (pow_ne_zero n hx) hx, ih]
      push_cast
      ring

theorem w461967 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : w553964 x ≤ w553964 y := by
  have hy : y ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.2 hx) h).ne'
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [w309283, w309283]
  have h' : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := WithZero.coe_le_coe.1 h
  rcases Prod.Lex.le_iff.1 h' with h1 | h1
  · exact h1.le
  · exact h1.1.le

theorem w279221 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w553964 (max x y) = max (w553964 x) (w553964 y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (w461967 hx h)]
  · rw [max_eq_left h, max_eq_left (w461967 hy h)]

theorem w376389 {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ w553964 x = w553964 x')
    (hy : (y = 0 ↔ y' = 0) ∧ w553964 y = w553964 y') :
    (max x y = 0 ↔ max x' y' = 0) ∧ w553964 (max x y) = w553964 (max x' y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.1 h0, max_eq_right zero_le, max_eq_right zero_le]
    exact hy
  by_cases h1 : y = 0
  · rw [h1, hy.1.1 h1, max_eq_left zero_le, max_eq_left zero_le]
    exact hx
  have w918091 : x' ≠ 0 := fun h => h0 (hx.1.2 h)
  have w860464 : y' ≠ 0 := fun h => h1 (hy.1.2 h)
  refine ⟨iff_of_false ?_ ?_, ?_⟩
  · exact (lt_of_lt_of_le (zero_lt_iff.2 h0) (le_max_left _ _)).ne'
  · exact (lt_of_lt_of_le (zero_lt_iff.2 w918091) (le_max_left _ _)).ne'
  · rw [w279221 h0 h1, w279221 w918091 w860464, hx.2, hy.2]

theorem w686388 {ι : Type} (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, (f i = 0 ↔ g i = 0) ∧ w553964 (f i) = w553964 (g i)) :
    (s.sup f = 0 ↔ s.sup g = 0) ∧ w553964 (s.sup f) = w553964 (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact w376389 (h a) ih

theorem w726584 {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ w553964 x = w553964 x')
    (hy : (y = 0 ↔ y' = 0) ∧ w553964 y = w553964 y') :
    (x * y = 0 ↔ x' * y' = 0) ∧ w553964 (x * y) = w553964 (x' * y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.1 h0, zero_mul, zero_mul]
    exact ⟨Iff.rfl, rfl⟩
  by_cases h1 : y = 0
  · rw [h1, hy.1.1 h1, mul_zero, mul_zero]
    exact ⟨Iff.rfl, rfl⟩
  have w918091 : x' ≠ 0 := fun h => h0 (hx.1.2 h)
  have w860464 : y' ≠ 0 := fun h => h1 (hy.1.2 h)
  refine ⟨iff_of_false (mul_ne_zero h0 h1) (mul_ne_zero w918091 w860464), ?_⟩
  rw [w608338 h0 h1, w608338 w918091 w860464, hx.2, hy.2]

theorem w849524 {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ w553964 x = w553964 x')
    (hy : (y = 0 ↔ y' = 0) ∧ w553964 y = w553964 y') :
    (x / y = 0 ↔ x' / y' = 0) ∧ w553964 (x / y) = w553964 (x' / y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.1 h0, zero_div, zero_div]
    exact ⟨Iff.rfl, rfl⟩
  by_cases h1 : y = 0
  · rw [h1, hy.1.1 h1, div_zero, div_zero]
    exact ⟨Iff.rfl, rfl⟩
  have w918091 : x' ≠ 0 := fun h => h0 (hx.1.2 h)
  have w860464 : y' ≠ 0 := fun h => h1 (hy.1.2 h)
  refine ⟨iff_of_false (div_ne_zero h0 h1) (div_ne_zero w918091 w860464), ?_⟩
  rw [w181018 h0 h1, w181018 w918091 w860464, hx.2, hy.2]

theorem w934893 {x x' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ w553964 x = w553964 x') (n : ℕ) :
    (x ^ n = 0 ↔ x' ^ n = 0) ∧ w553964 (x ^ n) = w553964 (x' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ⟨Iff.rfl, rfl⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact w726584 ih hx

theorem w010133 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (u : Fin 4 → F) (d : S.Dir) :
    (f670928 D (S.w d) u = 0 ↔ f670928 D S.w579066 u = 0) ∧ w553964 (f670928 D (S.w d) u) = w553964 (f670928 D S.w579066 u) := by
  have hw : ∀ g, (S.w d g = 0 ↔ S.w579066 g = 0) ∧ w553964 (S.w d g) = w553964 (S.w579066 g) := fun g =>
    ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], S.size d g⟩
  have hA : (n746359 (S.w d) u = 0 ↔ n746359 S.w579066 u = 0) ∧ w553964 (n746359 (S.w d) u) = w553964 (n746359 S.w579066 u) :=
    w686388 _ _ _ fun i => hw (u i)
  unfold w439130.w559789.f670928 w439130.w559789.pp
  exact w686388 _ _ _ fun c =>
    w849524 (hw _) (w934893 hA 2)

theorem w545497 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q)
    (w513829 : w114185 D S.w579066 S.δ0 u ≤ f670928 D S.w579066 u) (d : S.Dir) :
    w553964 (w492462 D (S.w d) (S.δ d) u) = 14 * w553964 (f670928 D (S.w d) u) := by
  obtain ⟨hL, hu, hB, hF0, hF, -, w512847, -⟩ := hS
  have h1 := hL.2.2.1 K F D u hu S q0 q hB hF0 hF d
  have h0 : w492462 D S.w579066 S.δ0 u = f670928 D S.w579066 u ^ 14 := by
    unfold w439130.w559789.w492462
    rw [dite_cond_eq_false (eq_false w512847)]
    show max (f670928 D S.w579066 u) (w114185 D S.w579066 S.δ0 u) ^ 14 = _
    rw [max_eq_left w513829]
  rw [h1, h0, w533628, (w010133 S u d).2]
  push_cast
  ring

theorem w412121 {γ : Γ} (h : w553964 γ < 0) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  · obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
    unfold w553964 at h
    rw [dif_neg h0, WithZero.unzero_coe] at h
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
    exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem w461694 {γ : Γ} (h0 : γ ≠ 0) (h : γ < 1) (ho : w875373 γ = 0) : w553964 γ < 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  unfold w553964
  unfold w875373 at ho
  rw [dif_neg h0, WithZero.unzero_coe] at ho ⊢
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one] at h
  rcases Prod.Lex.lt_iff.mp h with h1 | ⟨-, h2⟩
  · exact h1
  · exfalso
    simp at h2
    omega

theorem w740246 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) (d : S.Dir)
    (hd : o153732 D (S.w d) (w694462 0 u) < f670928 D (S.w d) u) :
    f670928 D (S.w d) u ^ 6 *
        S.w d ((u 0 + u 1) / u 3 * w403562 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 56 ≤
      w492462 D (S.w d) (S.δ d) u := by
  have w713276 : ∀ i, u i ≠ 0 := hS.2.1.ne
  have w498994 : w694462 0 u = u := by
    funext i
    simp [w694462]
  rw [w498994] at hd
  have hw0 : S.w579066 2 < 1 := by simpa using S.small
  have h2 : S.w d 2 < 1 := by
    apply w412121
    rw [S.size]
    have w739633 : (2 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2]
      exact (_root_.map_ne_zero _).mpr two_ne_zero
    exact w461694 ((_root_.map_ne_zero _).mpr w739633) hw0 (S.w342915 2)
  have w047883 := hS.1.2.1 K F D u hS.2.1 (S.w d) (S.δ d) (q d) h2 (S.ap d) (hS.2.2.2.2.1 d)
  rw [w047883.2.2 hd]
  have hw1 : S.w d (u 1) ≠ 0 := (_root_.map_ne_zero _).mpr (w713276 1)
  have heq : ∀ i, S.w d (u i) = S.w d (u 1) := fun i => by
    have h := (w235001 hS d i 1).1
    rwa [map_div₀, div_eq_one_iff_eq hw1] at h
  have hnA : w439130.w469703.n746359 (S.w d) u = S.w d (u 1) := by
    unfold w439130.w469703.n746359
    simp_rw [heq]
    exact Finset.sup_const Finset.univ_nonempty _
  have w890153 : w439130.w469703.v081207 (S.w d) u = 1 := by
    unfold w439130.w469703.v081207
    rw [heq 0, heq 2, heq 3, max_self, min_self, hnA, div_self hw1]
  have hlt : S.w d ((u 0 + u 1) / u 3) < 1 :=
    w412121 (w235001 hS d 0 1).2
  have h3 : S.w d (u 0 + u 1) < S.w d (u 3) := by
    have e : u 0 + u 1 = (u 0 + u 1) / u 3 * u 3 := (div_mul_cancel₀ _ (w713276 3)).symm
    rw [e, map_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr (w713276 3))) hlt
  have w993545 : w439130.w559789.w623087 D (S.w d) u := ⟨hd, heq 3 ▸ h3, h3⟩
  have hjs : w439130.w559789.w541482 D (S.w d) (S.δ d) u =
      S.w d ((u 0 + u 1) / u 3 * w403562 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 := by
    unfold w439130.w559789.w541482
    rw [if_pos w993545]
    have e : (∏ i, u i) * w439130.w559789.w793085 D (S.δ d) u ^ 7 =
        ((u 0 + u 1) / u 3 * w403562 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 *
          (u 0 / u 1 * (u 2 / u 1) * (u 3 / u 1) / u 1 ^ 3) := by
      unfold w439130.w559789.w793085
      rw [Fin.prod_univ_four]
      field_simp [w713276 0, w713276 1, w713276 2, w713276 3]
    rw [e, map_mul, map_div₀, map_mul, map_mul, (w235001 hS d 0 1).1,
      (w235001 hS d 2 1).1, (w235001 hS d 3 1).1, map_pow,
      map_pow (S.w d) (u 1) 3, hnA, one_mul, one_mul,
      mul_assoc, one_div, inv_mul_cancel₀ (pow_ne_zero 3 hw1), mul_one]
  unfold w439130.w559789.w450672
  rw [w890153, hjs, one_mul]
  refine le_trans (le_of_eq ?_) (le_max_of_le_right (le_max_left _ _))
  rw [← pow_mul]

theorem w835186 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    w553964 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 ∧
      w875373 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [w553964, w875373]

theorem w838672 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    w553964 (a * b) = w553964 a + w553964 b ∧ w875373 (a * b) = w875373 a + w875373 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [w835186, toAdd_mul, ofLex_add, Prod.fst_add, Prod.snd_add]
  exact ⟨trivial, by ring⟩

theorem w976364 : w553964 (1 : Γ) = 0 ∧ w875373 (1 : Γ) = 0 := by
  have h := w835186 1
  simpa using h

theorem w480006 {a : Γ} (ha : a ≠ 0) (n : ℕ) :
    w553964 (a ^ n) = n * w553964 a ∧ w875373 (a ^ n) = n * w875373 a := by
  induction n with
  | zero => simpa using w976364
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := w838672 (pow_ne_zero n ha) ha
    rw [h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem w145440 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : w553964 a = w553964 b)
    (h2 : w875373 a = w875373 b) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [(w835186 x).1, (w835186 y).1] at h1
  rw [(w835186 x).2, (w835186 y).2, neg_inj] at h2
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2

theorem w135411 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) {τ : F} (hτ : w224903 u S τ) (d : S.Dir)
    (hd : o153732 D (S.w d) (w694462 0 u) < f670928 D (S.w d) u)
    (hF : w875373 (f670928 D (S.w d) u) = 7 * (w875373 (S.w d (v407895 D (u 1 / u 3))) + 2 * min 0 (w875373 (S.w d τ)))) :
    0 < w875373 (S.w d τ) := by
  by_contra w444464
  have hneg := not_lt.mp w444464
  have hu : w897359 D u := hS.2.1
  obtain ⟨hom, hlt, hτ1, hτ2⟩ := hτ
  have w551961 : τ ≠ 0 := by
    intro h
    rw [h, map_zero] at hτ1
    exact zero_ne_one hτ1
  have w411831 : w553964 (S.w d τ) = 0 := by rw [S.size, hτ1]; exact w976364.1
  have w060693 : S.w d τ ≠ 0 := (Valuation.ne_zero_iff _).mpr w551961
  have w590547 : S.w d (v407895 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hom
  have w333658 : w553964 (S.w d (τ ^ 2)) = 0 := by
    rw [map_pow, (w480006 w060693 2).1, w411831, mul_zero]
  have hA := w034906 S d hlt (pow_ne_zero 2 w551961) w333658
  have hc : S.w d (v407895 D (u 2 / u 3)) = S.w d (v407895 D (u 1 / u 3)) * S.w d τ ^ 2 := by
    have e : v407895 D (u 2 / u 3) =
        (v407895 D (u 2 / u 3) - τ ^ 2 * v407895 D (u 1 / u 3)) + v407895 D (u 1 / u 3) * τ ^ 2 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ hA, map_mul, map_pow]
  have hc0 : S.w d (v407895 D (u 1 / u 3)) * S.w d τ ^ 2 ≠ 0 := mul_ne_zero w590547 (pow_ne_zero 2 w060693)
  obtain ⟨-, hC⟩ := w287452 hS ⟨hom, hlt, hτ1, hτ2⟩
  obtain ⟨w076856, w299217⟩ := hC d
  have w159613 : min 0 (w875373 (S.w d τ)) = w875373 (S.w d τ) := min_eq_right hneg
  rw [w159613] at hF
  have hE : f670928 D (S.w d) u = S.w d (v407895 D (u 2 / u 3)) ^ 7 := by
    rw [hc]
    apply w145440 w076856 (pow_ne_zero 7 hc0)
    · rw [w299217, (w480006 hc0 7).1, (w838672 w590547 (pow_ne_zero 2 w060693)).1,
        (w480006 w060693 2).1, w411831]
      push_cast
      ring
    · rw [hF, (w480006 hc0 7).2, (w838672 w590547 (pow_ne_zero 2 w060693)).2,
        (w480006 w060693 2).2]
      push_cast
      ring
  have hu3 : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hui : ∀ i, S.w d (u i) = S.w d (u 3) := by
    intro i
    have h1 := (w235001 hS d i 3).1
    rw [map_div₀, div_eq_one_iff_eq hu3] at h1
    exact h1
  have hnA : n746359 (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hui i).le
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hpp : pp D (S.w d) u 2 3 = f670928 D (S.w d) u := by
    rw [hE, pp, hnA, map_mul, map_mul, map_pow, hui 2, div_eq_iff (pow_ne_zero 2 hu3), sq]
    exact mul_comm _ _
  have w498994 : w694462 0 u = u := by
    funext i
    simp [w694462]
  rw [w498994] at hd
  have hle : f670928 D (S.w d) u ≤ o153732 D (S.w d) u := by
    rw [← hpp]
    exact le_max_right _ _
  exact absurd hd (not_lt.mpr hle)

theorem w515714 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ g h : F) (h2 : (2 : F) ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (hbg : w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (w514821 : w (δ' h - δ h - φ * D h) ≤ w 2 * w h) :
    w (w403562 D δ' g h - w403562 D δ g h) ≤ max (w (v407895 D g)) (w (v407895 D h)) := by
  have key : w403562 D δ' g h - w403562 D δ g h =
      (δ' g - δ g - φ * D g) / (2 * g) * v407895 D h - (δ' h - δ h - φ * D h) / (2 * h) * v407895 D g := by
    simp only [w403562, symbol, v407895]
    field_simp
    ring
  have hA : w ((δ' g - δ g - φ * D g) / (2 * g)) ≤ 1 := by
    rw [div_eq_mul_inv, map_mul]
    calc w (δ' g - δ g - φ * D g) * w ((2 * g)⁻¹) ≤ w (2 * g) * w ((2 * g)⁻¹) := by
          rw [map_mul w (2 : F) g]
          exact mul_le_mul_of_nonneg_right hbg zero_le
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero h2 hg), map_one]
  have hB : w ((δ' h - δ h - φ * D h) / (2 * h)) ≤ 1 := by
    rw [div_eq_mul_inv, map_mul]
    calc w (δ' h - δ h - φ * D h) * w ((2 * h)⁻¹) ≤ w (2 * h) * w ((2 * h)⁻¹) := by
          rw [map_mul w (2 : F) h]
          exact mul_le_mul_of_nonneg_right w514821 zero_le
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero h2 hh), map_one]
  rw [key]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hA).trans (le_max_right _ _)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hB).trans (le_max_left _ _)

theorem w458987 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : w403562 D δ (-g) (-h) = w403562 D (fun x => -δ (-x)) g h := by
  simp only [w403562, symbol, map_neg, neg_mul_neg]
  ring

theorem w051932 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : v090508 2 w δ) (g : F) :
    w (-δ (-g) - δ g - 0 * g) ≤ w 2 * w g := by
  have h0 : δ 0 = 0 := by
    have := hA.mul 0 0
    simpa using this
  have := hA.add g (-g)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
  have e : -δ (-g) - δ g - 0 * g = 0 - δ g - δ (-g) := by ring
  rw [e]
  simpa using this

theorem w340033 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : v895175 2 K F D} {τ : F} (hτ : w224903 u S τ) :
    S.w579066 (v407895 D (u 2 / u 3)) ≤ S.w579066 (v407895 D (u 1 / u 3)) := by
  have e : v407895 D (u 2 / u 3) =
      (v407895 D (u 2 / u 3) - τ ^ 2 * v407895 D (u 1 / u 3)) + τ ^ 2 * v407895 D (u 1 / u 3) := by ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le hτ.2.1.le ?_)
  rw [map_mul, map_pow, hτ.2.2.1, one_pow, one_mul]

theorem w880203 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hO : w831674 w u) (j : Fin 4) : w (u j) = n746359 w u := by
  obtain ⟨i0, -, w802658⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have e : n746359 w u = w (u i0) := w802658
  have hlt : w (u j + u i0) < w (u i0) := e ▸ hO j i0
  have : u j = -u i0 + (u j + u i0) := by ring
  rw [e, this, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg]),
    Valuation.map_neg]

theorem w995160 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) {τ : F} (hτ : w224903 u S τ)
    (w513829 : w114185 D S.w579066 S.δ0 u ≤ f670928 D S.w579066 u) :
    S.w579066 (w403562 D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.w579066 (v407895 D (u 1 / u 3)) ∧
      ∀ d, S.w579066 (w403562 D (S.δ d) (-u 1 / u 3) (-u 2 / u 3)) ≤ S.w579066 (v407895 D (u 1 / u 3)) := by
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := id hS
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have ha : u 1 / u 3 ≠ 0 := div_ne_zero (hu.ne 1) (hu.ne 3)
  have hb : u 2 / u 3 ≠ 0 := div_ne_zero (hu.ne 2) (hu.ne 3)
  have w957186 : S.w579066 ((2 : ℕ) : F) = S.w579066 2 := by norm_num
  have hba := w340033 hτ
  have hnA := w880203 S.w579066 u hO
  have hjk : S.w579066 (w403562 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 ≤ S.w579066 (v407895 D (u 1 / u 3)) ^ 7 := by
    have h1 : w648164 D S.w579066 S.δ0 u ≤ w114185 D S.w579066 S.δ0 u := by
      unfold w114185
      have := Finset.le_sup (f := fun k : Fin 4 => w648164 D S.w579066 S.δ0 (u ∘ Equiv.swap 0 k))
        (Finset.mem_univ 0)
      simpa using this
    have h3 := h1.trans w513829
    rw [(w287452 hS hτ).1] at h3
    have hn : n746359 S.w579066 u ≠ 0 := by
      rw [← hnA 0]
      exact (_root_.map_ne_zero _).mpr (hu.ne 0)
    have e : w648164 D S.w579066 S.δ0 u = S.w579066 (w403562 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 := by
      unfold w648164
      rw [map_mul, map_prod, Fin.prod_univ_four, hnA 0, hnA 1, hnA 2, hnA 3, map_pow,
        show n746359 S.w579066 u * n746359 S.w579066 u * n746359 S.w579066 u * n746359 S.w579066 u = n746359 S.w579066 u ^ 4 by
          simp only [pow_succ, pow_zero, one_mul]]
      exact mul_div_cancel_left₀ _ (pow_ne_zero 4 hn)
    rwa [e] at h3
  have hj1 : S.w579066 (w403562 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ S.w579066 (v407895 D (u 1 / u 3)) :=
    (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hjk
  have hmax : max (S.w579066 (v407895 D (u 1 / u 3))) (S.w579066 (v407895 D (u 2 / u 3))) =
      S.w579066 (v407895 D (u 1 / u 3)) := max_eq_left hba
  have w671926 : S.w579066 (w403562 D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.w579066 (v407895 D (u 1 / u 3)) := by
    rw [neg_div, neg_div, w458987]
    have hd := w515714 D S.w579066 S.δ0 (fun x => -S.δ0 (-x)) 0 (u 1 / u 3) (u 2 / u 3)
      h2 ha hb (by have := w051932 S.w579066 S.δ0 S.w121116 (u 1 / u 3); simpa using this)
      (by have := w051932 S.w579066 S.δ0 S.w121116 (u 2 / u 3); simpa using this)
    rw [hmax] at hd
    have e : w403562 D (fun x => -S.δ0 (-x)) (u 1 / u 3) (u 2 / u 3) =
        (w403562 D (fun x => -S.δ0 (-x)) (u 1 / u 3) (u 2 / u 3) - w403562 D S.δ0 (u 1 / u 3) (u 2 / u 3)) +
          w403562 D S.δ0 (u 1 / u 3) (u 2 / u 3) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hd hj1)
  refine ⟨w671926, fun d => ?_⟩
  obtain ⟨φ, hφ⟩ := S.compat d
  have hd := w515714 D S.w579066 S.δ0 (S.δ d) φ (-u 1 / u 3) (-u 2 / u 3) h2
    (div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3))
    (div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) (hu.ne 3))
    (by rw [← w957186]; exact hφ _) (by rw [← w957186]; exact hφ _)
  have hom : ∀ i, v407895 D (-u i / u 3) = v407895 D (u i / u 3) := by
    intro i
    simp only [v407895, neg_div, map_neg, div_neg, neg_neg]
  rw [hom, hom, hmax] at hd
  have e : w403562 D (S.δ d) (-u 1 / u 3) (-u 2 / u 3) =
      (w403562 D (S.δ d) (-u 1 / u 3) (-u 2 / u 3) - w403562 D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) +
        w403562 D S.δ0 (-u 1 / u 3) (-u 2 / u 3) := by ring
  rw [e]
  exact (Valuation.map_add _ _ _).trans (max_le hd w671926)


theorem w644609 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) {τ : F} (hτ : w224903 u S τ)
    (hA : S.w579066 (v674267 D S.δ0 q0 u) ^ 7 < S.w579066 (v407895 D (u 1 / u 3)) ^ 14)
    (hj : S.w579066 (w403562 D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.w579066 (v407895 D (u 1 / u 3))) (d : S.Dir) :
    S.w579066 (v674267 D (S.δ d) (q d) u) < S.w579066 (v407895 D (u 1 / u 3)) ^ 2 := by
  obtain ⟨hL, hu, hB, hF0, w995398, -⟩ := hS
  have hU := hL.1.2.2.2
  have h3 : u 3 ≠ 0 := hu.ne 3
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) h3
  have hg' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) h3
  have key := hU K F D u hu S q0 q hB hF0 w995398 d _ _ hg hg'
  have hom : ∀ x : F, v407895 D (-x) = v407895 D x := by
    intro x
    simp only [v407895, map_neg, neg_div_neg_eq]
  set A := S.w579066 (v407895 D (u 1 / u 3)) with w948971
  have w671926 : A ≠ 0 := (_root_.map_ne_zero _).mpr hτ.1
  have w921895 : 0 < A ^ 2 := pow_pos (zero_lt_iff.mpr w671926) 2
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have w035608 : S.w579066 (τ ^ 2 * v407895 D (u 1 / u 3)) = A := by
    rw [map_mul, map_pow, hτ.2.2.1, one_pow, one_mul]
  have hc : S.w579066 (v407895 D (u 2 / u 3)) = A := by
    rw [← w035608]
    exact Valuation.map_eq_of_sub_lt _ (by rw [w035608]; exact hτ.2.1)
  have hsize : size D S.w579066 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ≤ A := by
    unfold size
    refine max_le hj (max_le ?_ ?_)
    · rw [neg_div, hom]
    · rw [neg_div, hom, hc]
  have hdiff : S.w579066 (v674267 D (S.δ d) (q d) u - v674267 D S.δ0 q0 u) < A ^ 2 := by
    refine lt_of_le_of_lt key ?_
    calc S.w579066 2 * size D S.w579066 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2 ≤ S.w579066 2 * A ^ 2 :=
          by gcongr
      _ < A ^ 2 := mul_lt_of_lt_one_left w921895 h2
  have hA2 : S.w579066 (v674267 D S.δ0 q0 u) < A ^ 2 := by
    by_contra w533221
    have hcon := not_lt.mp w533221
    have h7 : A ^ 14 ≤ S.w579066 (v674267 D S.δ0 q0 u) ^ 7 := by
      calc A ^ 14 = (A ^ 2) ^ 7 := by rw [← pow_mul]
        _ ≤ _ := pow_le_pow_left' hcon 7
    exact absurd hA (not_lt.mpr h7)
  have hsplit : v674267 D (S.δ d) (q d) u =
      (v674267 D (S.δ d) (q d) u - v674267 D S.δ0 q0 u) + v674267 D S.δ0 q0 u := by ring
  rw [hsplit]
  exact Valuation.map_add_lt _ hdiff hA2

theorem w984817 (γ : Γ) (h0 : γ ≠ 0) (hl : w553964 γ < 0) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [w553964, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe] at hl
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have key : toLex (ofLex (Multiplicative.toAdd x)) < toLex ((0 : ℝ), (0 : ℤ)) := by
    rw [Prod.Lex.lt_iff]
    left
    exact hl
  exact key

theorem w462259 (γ : Γ) (h0 : γ ≠ 0) (hl : w553964 γ = 0) (ho : 0 < w875373 γ) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [w553964, w875373, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
    at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have key : toLex (ofLex (Multiplicative.toAdd x)) < toLex ((0 : ℝ), (0 : ℤ)) := by
    rw [Prod.Lex.lt_iff]
    right
    exact ⟨hl, by show (ofLex (Multiplicative.toAdd x)).2 < (0 : ℤ); omega⟩
  exact key

theorem w204805 (x y : Γ) (h : x ^ 2 = y ^ 2) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hxy zero_le two_ne_zero))
  · exact hxy
  · exact absurd h (ne_of_gt (pow_lt_pow_left₀ hxy zero_le two_ne_zero))

theorem w819551 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) {τ : F} (hτ : w224903 u S τ) (d : S.Dir)
    (w060693 : 0 < w875373 (S.w d τ)) (hH : S.w579066 (v674267 D (S.δ d) (q d) u) < S.w579066 (v407895 D (u 1 / u 3)) ^ 2)
    (hj : S.w579066 (w403562 D (S.δ d) (-u 1 / u 3) (-u 2 / u 3)) ≤ S.w579066 (v407895 D (u 1 / u 3))) :
    S.w d ((u 0 + u 1) / u 3 * w403562 D (S.δ d) (-u 1 / u 3) ((u 0 + u 1) / u 3)) =
      S.w d (τ * v407895 D (u 1 / u 3)) := by
  have hu := hS.2.1
  have w080602 := hS.1.1.2.1
  have w995398 := hS.2.2.2.2.1 d
  have hCF : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).mp inferInstance
  have h3 : u 3 ≠ 0 := hu.ne 3
  have w149482 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    exact this
  have w004599 : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
    field_simp
    linear_combination w149482
  have w234943 : 1 + (u 0 + u 1) / u 3 = -u 2 / u 3 := by
    rw [w004599, neg_div]
    ring
  have hom : ∀ x : F, v407895 D (-x) = v407895 D x := by
    intro x
    simp only [v407895, map_neg, neg_div_neg_eq]
  have w551961 : τ ≠ 0 := by
    rintro rfl
    have h1 := hτ.2.2.1
    rw [map_zero] at h1
    exact zero_ne_one h1
  have w333658 : w553964 (S.w d (τ ^ 2)) = 0 := by
    rw [S.size, map_pow, hτ.2.2.1, one_pow]
    simp [w553964]
    rfl
  have w360823 : D ((u 0 + u 1) / u 3) = -(u 2 / u 3) * v407895 D (u 2 / u 3) := by
    have h2' : u 2 ≠ 0 := hu.ne 2
    rw [w004599, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero, v407895]
    field_simp
  set v := S.w d with w573381
  set δ := S.δ d with hδ
  set Q := q d with hQ
  set g := -u 1 / u 3 with w799495
  set h := (u 0 + u 1) / u 3 with w730680
  set a := v407895 D (u 1 / u 3) with w692773
  set c := v407895 D (u 2 / u 3) with w839225
  have hga : v407895 D g = a := by rw [w799495, neg_div, hom]
  have hg0 : g ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) h3
  have w767044 : h ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) h3
  have ha0 : a ≠ 0 := hτ.1
  have w089848 : v a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have w198596 : S.w579066 a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have w360125 : v τ ≠ 0 := (_root_.map_ne_zero _).mpr w551961
  have tr : ∀ x : F, S.w579066 x < S.w579066 (a ^ 2) → v x < v (a ^ 2 * τ ^ 2) :=
    fun x hx => w034906 S d hx (pow_ne_zero 2 w551961) w333658
  have w258490 : S.w579066 2 < 1 := by simpa using S.small
  have w254570 : v 2 < 1 := by
    have := w034906 S d (x := 2) (y := 1) (z := 1) (by rw [map_one]; exact w258490)
      one_ne_zero (by rw [map_one]; simp [w553964]; rfl)
    rwa [mul_one, map_one] at this
  have w871779 := (w235001 hS d 0 1).2
  have w377578 : v (u 2 / u 3) = 1 := (w235001 hS d 2 3).1
  have w735866 : v h < 1 := w984817 _ ((_root_.map_ne_zero _).mpr w767044) w871779
  have w291673 : S.w579066 h < 1 := w984817 _ ((_root_.map_ne_zero _).mpr w767044)
    (by rw [← S.size d]; exact w871779)
  have w232928 : v (1 + h) = 1 := by rw [w234943, neg_div, Valuation.map_neg, w377578]
  have w079977 : v τ < 1 :=
    w462259 _ w360125 (by rw [w573381, S.size, hτ.2.2.1]; simp [w553964]; rfl) w060693
  have hlt := w034906 S d hτ.2.1 (pow_ne_zero 2 w551961) w333658
  have hc : v c = v (a * τ ^ 2) := by
    apply Valuation.map_eq_of_sub_lt
    rw [show c - a * τ ^ 2 = c - τ ^ 2 * a by ring]
    exact hlt
  have w706330 : D h = -(u 2 / u 3) * c := w360823
  have w567589 : v (D h) = v (a * τ ^ 2) := by
    rw [w706330, map_mul, Valuation.map_neg, w377578, one_mul, hc]
  have L := (w080602 K F D u hu v δ Q w254570 (S.ap d) w995398 g h g hg0 w767044 hg0).2.2.2 w735866.le w232928
  rw [hga] at L
  set E := (1 + h) ^ 2 * v489398 D δ Q g (1 + h) - h ^ 2 * v489398 D δ Q g h - h * a * (v407895 D h - a)
    with w730890
  have w365541 : v489398 D δ Q g (1 + h) = v674267 D δ Q u := by
    rw [w234943]
    rfl
  have key : (h * w403562 D δ g h) ^ 2 = -(a * D h) + ((1 + h) ^ 2 * v674267 D δ Q u + -E + h * a ^ 2 +
      -(Q g / g ^ 2 * D h ^ 2) + -(Q h * a ^ 2) + -(a * h * D h)) := by
    rw [w730890, w365541]
    have w142655 : v407895 D h = D h / h := rfl
    simp only [v489398, hga, w142655]
    field_simp
    ring
  set T := v (a ^ 2 * τ ^ 2) with hT
  have hM : v (-(a * D h)) = T := by
    rw [Valuation.map_neg, map_mul, w567589, hT, map_mul, map_mul, map_pow, map_pow, pow_two (v a),
      mul_assoc]
  have w702062 : 0 < S.w579066 (a ^ 2) := by
    rw [map_pow]
    exact pow_pos (zero_lt_iff.mpr w198596) 2
  have w747348 : v ((1 + h) ^ 2 * v674267 D δ Q u) < T := by
    rw [map_mul, map_pow, w232928, one_pow, one_mul]
    exact tr _ (by rw [map_pow]; exact hH)
  have w583709 : v (-E) < T := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt L ?_
    rcases max_choice (v (w403562 D δ g (1 + h))) (v a) with hm | hm
    · rw [hm, ← map_mul, ← map_mul]
      apply tr
      rw [map_mul, map_mul, map_pow, pow_two]
      have hj' : S.w579066 (w403562 D δ g (1 + h)) ≤ S.w579066 a := by rw [w234943]; exact hj
      calc S.w579066 2 * S.w579066 (w403562 D δ g (1 + h)) * S.w579066 a ≤ S.w579066 2 * S.w579066 a * S.w579066 a := by gcongr
        _ = S.w579066 2 * (S.w579066 a * S.w579066 a) := mul_assoc _ _ _
        _ < S.w579066 a * S.w579066 a :=
          mul_lt_of_lt_one_left (zero_lt_iff.mpr (mul_ne_zero w198596 w198596)) w258490
    · rw [hm, ← map_mul, ← map_mul]
      apply tr
      rw [map_mul, map_mul, map_pow, pow_two, mul_assoc]
      exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (mul_ne_zero w198596 w198596)) w258490
  have w462446 : v (h * a ^ 2) < T := by
    apply tr
    rw [map_mul]
    exact mul_lt_of_lt_one_left w702062 w291673
  have w810668 : v (-(Q g / g ^ 2 * D h ^ 2)) < T := by
    rw [Valuation.map_neg, map_mul, map_div₀, map_pow, map_pow, w567589]
    have hq : v (Q g) / v g ^ 2 ≤ 1 := by
      have hg2 : 0 < v g ^ 2 := pow_pos (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr hg0)) 2
      rw [div_le_one₀ hg2]
      exact w995398.bound g
    have w387345 : v (a * τ ^ 2) ^ 2 < T := by
      rw [hT, map_mul, map_mul, map_pow, map_pow, mul_pow, ← pow_mul]
      have hpos : 0 < v a ^ 2 * v τ ^ 2 :=
        zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero 2 w089848) (pow_ne_zero 2 w360125))
      have w342257 : v τ ^ 2 < 1 := pow_lt_one₀ zero_le w079977 two_ne_zero
      calc v a ^ 2 * v τ ^ (2 * 2) = v τ ^ 2 * (v a ^ 2 * v τ ^ 2) := by
            rw [pow_mul, pow_two (v τ ^ 2)]; ac_rfl
        _ < v a ^ 2 * v τ ^ 2 := mul_lt_of_lt_one_left hpos w342257
    calc v (Q g) / v g ^ 2 * v (a * τ ^ 2) ^ 2 ≤ 1 * v (a * τ ^ 2) ^ 2 := by gcongr
      _ = v (a * τ ^ 2) ^ 2 := one_mul _
      _ < T := w387345
  have w820797 : S.w579066 (h ^ 2 * a ^ 2) < S.w579066 (a ^ 2) := by
    rw [map_mul]
    exact mul_lt_of_lt_one_left w702062 (by rw [map_pow]; exact pow_lt_one₀ zero_le w291673 two_ne_zero)
  have w623347 : v (-(Q h * a ^ 2)) < T := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt ?_ (tr _ w820797)
    rw [map_mul, map_mul, map_pow]
    gcongr
    rw [map_pow]
    exact w995398.bound h
  have w355749 : v (-(a * h * D h)) < T := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt ?_ (tr _ (by rw [map_mul]; exact mul_lt_of_lt_one_left w702062 w291673))
    rw [map_mul, map_mul, w567589, map_mul, map_mul, map_pow, map_pow]
    have w342257 : v τ ^ 2 ≤ 1 := (pow_lt_one₀ zero_le w079977 two_ne_zero).le
    calc v a * v h * (v a * v τ ^ 2) ≤ v a * v h * (v a * 1) := by gcongr
      _ = v h * v a ^ 2 := by rw [mul_one, pow_two]; ac_rfl
  have hB : v ((1 + h) ^ 2 * v674267 D δ Q u + -E + h * a ^ 2 + -(Q g / g ^ 2 * D h ^ 2) +
      -(Q h * a ^ 2) + -(a * h * D h)) < T :=
    v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt w747348 w583709) w462446) w810668) w623347) w355749
  have hsq : v (h * w403562 D δ g h) ^ 2 = v (τ * a) ^ 2 := by
    rw [← map_pow, key, Valuation.map_add_eq_of_lt_left _ (by rw [hM]; exact hB), hM, hT,
      ← map_pow]
    congr 1
    ring
  exact w204805 _ _ hsq

theorem w995341 (γ : Γ) (h0 : γ ≠ 0) (hl : w553964 γ = 0) (ho : 0 < w875373 γ) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have key : toLex (ofLex (Multiplicative.toAdd x)) < toLex ((0 : ℝ), (0 : ℤ)) := by
    rw [Prod.Lex.lt_iff]
    right
    exact ⟨hl, by show (ofLex (Multiplicative.toAdd x)).2 < (0 : ℤ); omega⟩
  exact key

theorem w338946 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) {τ : F} (hτ : w224903 u S τ) (d : S.Dir)
    (w060693 : 0 < w875373 (S.w d τ))
    (hI : S.w d ((u 0 + u 1) / u 3 * w403562 D (S.δ d) (-u 1 / u 3) ((u 0 + u 1) / u 3)) =
      S.w d (τ * v407895 D (u 1 / u 3))) :
    S.w d ((u 0 + u 1) / u 3 * w403562 D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) =
      S.w d (τ * v407895 D (u 1 / u 3)) := by
  have hu := hS.2.1
  have hA : v090508 2 (S.w d) (S.δ d) := S.ap d
  have hCF : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).mp inferInstance
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have w377578 : S.w d (u 2 / u 3) = 1 := (w235001 hS d 2 3).1
  have w149482 : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    exact this
  have w004599 : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
    field_simp [hu.ne 3]
    linear_combination w149482
  rw [neg_div] at hI
  set v := S.w d with w573381
  set δ := S.δ d with hδ
  set g := u 1 / u 3 with hg
  set h := (u 0 + u 1) / u 3 with hh
  have hg0 : g ≠ 0 := div_ne_zero (hu.ne 1) (hu.ne 3)
  have w767044 : h ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) (hu.ne 3)
  have w522544 : δ 0 = 0 := by
    have := hA.mul 0 0
    simpa using this
  have hsum : v (δ g + δ (-g)) ≤ v 2 * v g := by
    have := hA.add g (-g)
    rw [add_neg_cancel, w522544, Valuation.map_neg, max_self, Nat.cast_ofNat] at this
    calc v (δ g + δ (-g)) = v (0 - δ g - δ (-g)) := by
          rw [← Valuation.map_neg]; congr 1; ring
      _ ≤ _ := this
  have w759487 : h * w403562 D δ g h - h * w403562 D δ (-g) h = (δ g + δ (-g)) * D h / (2 * g) := by
    simp only [w403562, symbol, map_neg]
    field_simp
    ring
  have w706330 : v (D h) = v (v407895 D (u 2 / u 3)) := by
    rw [w004599, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero, Valuation.map_neg, v407895,
      map_div₀ v, w377578, div_one]
  have hdiff : v (h * w403562 D δ g h - h * w403562 D δ (-g) h) ≤ v (v407895 D (u 2 / u 3)) := by
    rw [w759487, ← w706330, map_div₀, map_mul, map_mul]
    have w713276 : v 2 * v g ≠ 0 := mul_ne_zero ((_root_.map_ne_zero _).mpr h2)
      ((_root_.map_ne_zero _).mpr hg0)
    rw [div_le_iff₀ (zero_lt_iff.mpr w713276), mul_comm (v (D h))]
    exact mul_le_mul_of_nonneg_right hsum zero_le
  have w551961 : τ ≠ 0 := by
    rintro rfl
    have h1 := hτ.2.2.1
    rw [map_zero] at h1
    exact zero_ne_one h1
  have hlt := w034906 S d hτ.2.1 (pow_ne_zero 2 w551961) (by
    rw [S.size, map_pow, hτ.2.2.1, one_pow]
    simp [w553964]
    rfl)
  have hc : v (v407895 D (u 2 / u 3)) = v (v407895 D g * τ ^ 2) := by
    apply Valuation.map_eq_of_sub_lt
    calc v (v407895 D (u 2 / u 3) - v407895 D g * τ ^ 2) = v (v407895 D (u 2 / u 3) - τ ^ 2 * v407895 D g) := by
          rw [mul_comm (v407895 D g)]
      _ < _ := hlt
  have w079977 : v τ < 1 := w995341 _ ((_root_.map_ne_zero _).mpr w551961)
    (by rw [w573381, S.size, hτ.2.2.1]; simp [w553964]; rfl) w060693
  have ha0 : v (v407895 D g) ≠ 0 := (_root_.map_ne_zero _).mpr hτ.1
  have w287649 : v τ ≠ 0 := (_root_.map_ne_zero _).mpr w551961
  have w740289 : v (v407895 D g * τ ^ 2) < v (τ * v407895 D g) := by
    rw [map_mul, map_mul, map_pow, pow_two]
    calc v (v407895 D g) * (v τ * v τ) = v τ * (v τ * v (v407895 D g)) := by
          rw [mul_comm, mul_assoc]
      _ < 1 * (v τ * v (v407895 D g)) :=
          mul_lt_mul_of_pos_right w079977 (zero_lt_iff.mpr (mul_ne_zero w287649 ha0))
      _ = v τ * v (v407895 D g) := one_mul _
  rw [← hI]
  apply Valuation.map_eq_of_sub_lt
  rw [hI]
  exact lt_of_le_of_lt (hdiff.trans hc.le) w740289


theorem w964024 (x : Γ) (hx : x ≠ 0) :
    ∃ (r : ℝ) (n : ℤ),
      x = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  exact ⟨(ofLex (Multiplicative.toAdd y)).1, (ofLex (Multiplicative.toAdd y)).2, rfl⟩

theorem w554795 (r : ℝ) (n : ℤ) :
    w553964 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [w553964]

theorem w807267 (r : ℝ) (n : ℤ) :
    w875373 ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [w875373]

theorem w364397 (a b : ℝ) (m k : ℤ) :
    ((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
        ((Multiplicative.ofAdd (toLex (b, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex (a + b, m + k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rfl

theorem w068947 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) :
    w553964 (x * y) = w553964 x + w553964 y ∧ w875373 (x * y) = w875373 x + w875373 y := by
  obtain ⟨a, m, rfl⟩ := w964024 x hx
  obtain ⟨b, k, rfl⟩ := w964024 y hy
  rw [w364397]
  constructor
  · simp only [w554795]
  · simp only [w807267]
    ring

theorem w382243 (x : Γ) (hx : x ≠ 0) (n : ℕ) :
    w553964 (x ^ n) = n * w553964 x ∧ w875373 (x ^ n) = n * w875373 x := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
        Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [pow_zero, h1, w554795, w807267]
    simp
  | succ n ih =>
    rw [pow_succ, (w068947 _ _ (pow_ne_zero _ hx) hx).1,
      (w068947 _ _ (pow_ne_zero _ hx) hx).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem w542539 (x y : Γ) (hx : x ≠ 0) (h : x ≤ y) (hl : w553964 x = w553964 y) :
    y ≠ 0 ∧ w875373 y ≤ w875373 x := by
  have hy : y ≠ 0 := ne_of_gt ((zero_lt_iff.mpr hx).trans_le h)
  refine ⟨hy, ?_⟩
  obtain ⟨a, m, rfl⟩ := w964024 x hx
  obtain ⟨b, k, rfl⟩ := w964024 y hy
  simp only [w554795] at hl
  simp only [w807267]
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex] at h
  rcases h with h | h
  · exact absurd hl (ne_of_lt h)
  · simp only at h
    omega

theorem w519267 (e t α R : Γ) (he : e ≠ 0) (ht : t ≠ 0) (hα : α ≠ 0)
    (hX : e ^ 6 * (t * α) ^ 56 ≤ R) (hR : w553964 R = 14 * w553964 e) (w298783 : w553964 e = 7 * w553964 α)
    (w326185 : w553964 t = 0) (w088828 : w875373 e = 7 * w875373 α) :
    w875373 R ≤ 14 * w875373 e + 56 * w875373 t := by
  have w630299 : t * α ≠ 0 := mul_ne_zero ht hα
  have h1 := w068947 t α ht hα
  have h2 := w382243 e he 6
  have h3 := w382243 (t * α) w630299 56
  have h4 := w068947 (e ^ 6) ((t * α) ^ 56) (pow_ne_zero _ he) (pow_ne_zero _ w630299)
  have hY : e ^ 6 * (t * α) ^ 56 ≠ 0 := mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ w630299)
  have hl : w553964 (e ^ 6 * (t * α) ^ 56) = w553964 R := by
    rw [h4.1, h2.1, h3.1, h1.1, hR, w298783, w326185]
    push_cast
    ring
  have h5 := (w542539 _ _ hY hX hl).2
  rw [h4.2, h2.2, h3.2, h1.2] at h5
  push_cast at h5
  omega

end w752342

theorem w299892 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) {τ : F} (hτ : w224903 u S τ)
    (w513829 : w114185 D S.w579066 S.δ0 u ≤ f670928 D S.w579066 u) (d : S.Dir)
    (hd : o153732 D (S.w d) (w694462 0 u) < f670928 D (S.w d) u) :
    v739766 u S d ≤ 14 * w875373 (f670928 D (S.w d) u) + 56 * w882494 S τ d := by
  open w752342 in
  obtain ⟨w819175, w742565⟩ := w287452 hS hτ
  have w671926 := w617096 hS
  rw [max_eq_left w513829, w819175, ← pow_mul] at w671926
  obtain ⟨hj0, w080892⟩ := w752342.w995160 hS hτ w513829
  have hH := w752342.w644609 hS hτ w671926 hj0 d
  have w995398 := w058443 hS hτ d
  have w060693 := w752342.w135411 hS hτ d hd w995398
  have hI := w752342.w819551 hS hτ d w060693 hH (w080892 d)
  have hJ2 := w752342.w338946 hS hτ d w060693 hI
  have hE := w752342.w740246 hS d hd
  rw [hJ2, map_mul] at hE
  have hD := w752342.w545497 hS w513829 d
  obtain ⟨w713276, hlg⟩ := w742565 d
  have w551961 : τ ≠ 0 := by
    rintro rfl
    have h1 := hτ.2.2.1
    rw [map_zero] at h1
    exact zero_ne_one h1
  have w846707 : S.w d τ ≠ 0 := (_root_.map_ne_zero _).mpr w551961
  have hα : S.w d (v407895 D (u 1 / u 3)) ≠ 0 := (_root_.map_ne_zero _).mpr hτ.1
  have w326185 : w553964 (S.w d τ) = 0 := by
    rw [S.size, hτ.2.2.1]
    simp [w553964]
    rfl
  have w088828 : w875373 (f670928 D (S.w d) u) = 7 * w875373 (S.w d (v407895 D (u 1 / u 3))) := by
    rw [w995398, min_eq_left w060693.le]
    ring
  have hk := w752342.w519267 _ _ _ _ w713276 w846707 hα hE hD hlg w326185 w088828
  have w770581 : w875373 (S.w d τ) ≤ w882494 S τ d := le_max_of_le_left (le_max_right _ _)
  show w875373 (w492462 D (S.w d) (S.δ d) u) ≤ _
  omega

theorem w589848 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ w553964 x < w553964 y ∨ (w553964 x = w553964 y ∧ w875373 y ≤ w875373 x) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [w553964, w875373, dif_neg hx, dif_neg hy, WithZero.unzero_coe, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff, neg_le_neg_iff]

theorem w574241 {x y : Γ} (hy : y ≠ 0) (h : w553964 x < w553964 y) : x < y := by
  by_cases hx : x = 0
  · subst hx; exact zero_lt_iff.mpr hy
  refine not_le.mp fun hle => ?_
  rcases (w589848 hy hx).mp hle with h' | ⟨h', _⟩ <;> linarith

theorem w885938 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hle : x ≤ y) (h : w553964 x = w553964 y) :
    w875373 y ≤ w875373 x := by
  rcases (w589848 hx hy).mp hle with h' | ⟨_, h'⟩
  · linarith
  · exact h'

theorem w817129 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w553964 (x * y) = w553964 x + w553964 y ∧ w875373 (x * y) = w875373 x + w875373 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  have hxy : ((a : Γ) * (b : Γ)) ≠ 0 := mul_ne_zero hx hy
  rw [← WithZero.coe_mul] at hxy ⊢
  simp only [w553964, w875373, dif_neg hx, dif_neg hy, dif_neg hxy, WithZero.unzero_coe, toAdd_mul]
  constructor
  · rfl
  · show -((ofLex (Multiplicative.toAdd a)).2 + (ofLex (Multiplicative.toAdd b)).2) = _
    ring

theorem w604711 : w553964 (1 : Γ) = 0 ∧ w875373 (1 : Γ) = 0 := by
  have h : (1 : Γ) ≠ 0 := one_ne_zero
  simp only [w553964, w875373, dif_neg h]
  constructor <;> rfl

theorem w445395 {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    w553964 (x ^ n) = n * w553964 x ∧ w875373 (x ^ n) = n * w875373 x := by
  induction n with
  | zero => simpa using w604711
  | succ n ih =>
    rw [pow_succ, (w817129 (pow_ne_zero n hx) hx).1,
      (w817129 (pow_ne_zero n hx) hx).2, ih.1, ih.2]
    push_cast; constructor <;> ring

theorem w300090 {x : Γ} (hx : x ≠ 0) : w553964 x⁻¹ = -w553964 x ∧ w875373 x⁻¹ = -w875373 x := by
  have h := w817129 hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, w604711.1, w604711.2] at h
  constructor <;> linarith [h.1, h.2]

theorem w376490 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) {g h : F} (hgh : S.w579066 g < S.w579066 h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at hgh
  have w579870 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · subst hg; simpa [zero_lt_iff] using w579870
  apply w574241 w579870
  rw [S.size, S.size]
  have hg0 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.w579066 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_contra hc
  rw [not_lt] at hc
  refine absurd hgh (not_lt.mpr ((w589848 h0 hg0).mpr ?_))
  rcases hc.lt_or_eq with hc | hc
  · exact Or.inl hc
  · exact Or.inr ⟨hc, by rw [S.w342915, S.w342915]⟩

theorem w977660 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) {g h : F} (hgh : S.w579066 (g - h) < S.w579066 h) : S.w d g = S.w d h := by
  have := w376490 S d hgh
  have e : g = h + (g - h) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ this]

theorem w133312 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) :
    (∀ i, S.w579066 (u i) = n746359 S.w579066 u) ∧ (∀ d i, S.w d (u i) = n746359 (S.w d) u) ∧
      ∀ d i j, S.w d (u i + u j) < S.w d (u j) := by
  have hO : w831674 S.w579066 u := hS.2.2.2.2.2.2.2
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => S.w579066 (u i))
  have hnA : n746359 S.w579066 u = S.w579066 (u k) := hk
  have h0 : ∀ i, S.w579066 (u i) = S.w579066 (u k) := by
    intro i
    have h1 : S.w579066 (u i + u k) < S.w579066 (u k) := by rw [← hnA]; exact hO i k
    have e : u i = (u i + u k) - u k := by ring
    rw [e, Valuation.map_sub_eq_of_lt_right _ h1]
  have hd : ∀ d i, S.w d (u i) = S.w d (u k) := by
    intro d i
    have h1 : S.w579066 (u i - -u k) < S.w579066 (-u k) := by
      rw [sub_neg_eq_add, Valuation.map_neg, ← hnA]; exact hO i k
    rw [w977660 S d h1, Valuation.map_neg]
  have hnd : ∀ d, n746359 (S.w d) u = S.w d (u k) := by
    intro d
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hd d i).le
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ k)
  refine ⟨fun i => (h0 i).trans hnA.symm, fun d i => (hd d i).trans (hnd d).symm, ?_⟩
  intro d i j
  apply w376490 S d
  rw [h0 j, ← hnA]
  exact hO i j

theorem w128923 {ι : Type} [Fintype ι] (f : ι → Γ) (σ : Equiv.Perm ι) :
    (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _))
    (Finset.sup_le fun i _ => ?_)
  have := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
  simpa using this

theorem w626191 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w897359 D u) : w897359 D (w694462 1 u) := by
  have e : ∀ i, w694462 1 u i = u (Equiv.swap 1 2 i) := fun i => rfl
  refine ⟨?_, fun i => by rw [e]; exact hu.ne _, fun i j hij => by
    rw [e, e]; exact hu.off _ _ ((Equiv.swap 1 2).injective.ne hij), ?_⟩
  · rw [show (∑ i, w694462 1 u i) = ∑ i, u (Equiv.swap 1 2 i) from rfl,
      Equiv.sum_comp (Equiv.swap 1 2) u]
    exact hu.eq
  · obtain ⟨i, j, h⟩ := hu.w727026
    refine ⟨Equiv.swap 1 2 i, Equiv.swap 1 2 j, ?_⟩
    rw [e, e, Equiv.swap_apply_self, Equiv.swap_apply_self]
    exact h

theorem w979036 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) :
    n746359 w (w694462 1 u) = n746359 w u ∧ f670928 D w (w694462 1 u) = f670928 D w u := by
  have hA : n746359 w (w694462 1 u) = n746359 w u :=
    w128923 (fun i => w (u i)) (Equiv.swap 1 2)
  refine ⟨hA, ?_⟩
  show Finset.univ.sup (fun c : Fin 4 × Fin 4 => pp D w (w694462 1 u) c.1 c.2) =
    Finset.univ.sup (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  rw [← w128923 (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
    (Equiv.prodCongr (Equiv.swap 1 2) (Equiv.swap 1 2))]
  congr 1
  funext c
  show pp D w (w694462 1 u) c.1 c.2 = pp D w u (Equiv.swap 1 2 c.1) (Equiv.swap 1 2 c.2)
  unfold pp
  rw [hA]
  rfl


theorem w933542 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    v407895 D (g / h) = v407895 D g - v407895 D h := by
  have e : D g = g / h * D h + h * D (g / h) := by
    have := D.leibniz (g / h) h
    rw [div_mul_cancel₀ g hh] at this
    simpa [smul_eq_mul] using this
  have e' : D (g / h) = (D g - g / h * D h) / h := by
    rw [eq_div_iff hh]
    linear_combination (-1 : F) * e
  simp only [v407895]
  rw [e']
  field_simp

theorem w373749 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hu : w897359 D u) (hU : ∀ i, w (u i) = n746359 w u) :
    f670928 D w u = max (w (v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3))) ^ 7 ∧
      w (v407895 D (u 1 / u 3)) ^ 7 ≤ o153732 D w (w694462 1 u) := by
  have w713276 := hu.ne
  have w143865 : n746359 w u ≠ 0 := by rw [← hU 0]; exact (Valuation.ne_zero_iff _).mpr (w713276 0)
  have hpp : ∀ i j, pp D w u i j = w (v407895 D (u i / u j)) ^ 7 := by
    intro i j
    simp only [pp, Valuation.map_mul, Valuation.map_pow, hU]
    rw [div_eq_iff (pow_ne_zero 2 w143865), sq]
    ac_rfl
  have hx : ∀ i j, v407895 D (u i / u j) = v407895 D (u i / u 3) - v407895 D (u j / u 3) := by
    intro i j
    rw [w933542 D (w713276 i) (w713276 j), w933542 D (w713276 i) (w713276 3),
      w933542 D (w713276 j) (w713276 3)]
    ring
  have hx3 : v407895 D (u 3 / u 3) = 0 := by simp [v407895, div_self (w713276 3)]
  have hq : ∀ k, w (u k / u 3) = 1 := by
    intro k
    rw [Valuation.map_div, hU, hU, div_self w143865]
  have w467461 : ∀ k, u k / u 3 * v407895 D (u k / u 3) = D (u k / u 3) := by
    intro k
    have : u k / u 3 ≠ 0 := div_ne_zero (w713276 k) (w713276 3)
    simp only [v407895]
    exact mul_div_cancel₀ _ this
  have hsum : u 0 / u 3 = -(u 1 / u 3) - u 2 / u 3 - 1 := by
    have h4 := hu.eq
    rw [Fin.sum_univ_four] at h4
    field_simp [w713276 3]
    linear_combination h4
  have hD0 : u 0 / u 3 * v407895 D (u 0 / u 3) =
      -(u 1 / u 3 * v407895 D (u 1 / u 3)) - u 2 / u 3 * v407895 D (u 2 / u 3) := by
    rw [w467461, w467461, w467461, hsum]
    simp [Derivation.map_one_eq_zero]
  set M := max (w (v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3))) with hM
  have w646646 : w (v407895 D (u 0 / u 3)) ≤ M := by
    have : w (v407895 D (u 0 / u 3)) = w (u 0 / u 3 * v407895 D (u 0 / u 3)) := by
      rw [Valuation.map_mul, hq, one_mul]
    rw [this, hD0]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · rw [Valuation.map_neg, Valuation.map_mul, hq, one_mul]; exact le_max_left _ _
    · rw [Valuation.map_mul, hq, one_mul]; exact le_max_right _ _
  have hMk : ∀ k, w (v407895 D (u k / u 3)) ≤ M := by
    intro k
    fin_cases k
    · exact w646646
    · exact le_max_left _ _
    · exact le_max_right _ _
    · simp only [Fin.reduceFinMk, Fin.isValue]
      rw [hx3, Valuation.map_zero]; exact zero_le
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · refine Finset.sup_le fun c _ => ?_
    rw [hpp, hx]
    exact pow_le_pow_left₀ zero_le
      (le_trans (Valuation.map_sub _ _ _) (max_le (hMk _) (hMk _))) 7
  · have h13 := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
    have h23 := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ ((2, 3) : Fin 4 × Fin 4))
    rw [hpp] at h13 h23
    rcases le_total (w (v407895 D (u 1 / u 3))) (w (v407895 D (u 2 / u 3))) with h | h
    · rw [hM, max_eq_right h]; exact h23
    · rw [hM, max_eq_left h]; exact h13
  · have w867565 : n746359 w (w694462 1 u) = n746359 w u := (w979036 D u w).1
    have e2 : w694462 1 u 2 = u 1 := by
      show u (Equiv.swap 1 (Fin.succ 1) 2) = u 1
      congr 1
    have w694113 : w694462 1 u 3 = u 3 := by
      show u (Equiv.swap 1 (Fin.succ 1) 3) = u 3
      congr 1
    have w710571 : pp D w (w694462 1 u) 2 3 = pp D w u 1 3 := by
      simp only [pp, e2, w694113, w867565]
    rw [← hpp, ← w710571]
    exact le_max_right _ _

theorem w449205 {F : Type} [Field F] (K : Type) [Field K] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : v090508 2 w δ) (h2 : (2 : F) ≠ 0)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : w (w403562 D δ (-g) h - w403562 D δ g h) ≤ w (v407895 D h) := by
  have w522544 : δ 0 = 0 := by
    have := hA.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff] at this
    linear_combination -this
  have he : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have := hA.add g (-g)
    simp only [add_neg_cancel, w522544, Valuation.map_neg, max_self, Nat.cast_ofNat] at this
    have e : δ (-g) + δ g = -(0 - δ g - δ (-g)) := by ring
    rw [e, Valuation.map_neg]
    exact this
  have w503105 : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have w316762 : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hg' : -g ≠ 0 := neg_ne_zero.mpr hg
  have key : w403562 D δ (-g) h - w403562 D δ g h = -((δ (-g) + δ g) * D h) / (2 * g * h) := by
    simp only [w403562, symbol, map_neg]
    field_simp
    ring
  rw [key, Valuation.map_div, Valuation.map_neg, Valuation.map_mul, Valuation.map_mul,
    Valuation.map_mul, v407895, Valuation.map_div, div_eq_mul_inv, div_eq_mul_inv]
  calc w (δ (-g) + δ g) * w (D h) * (w 2 * w g * w h)⁻¹
      ≤ (w 2 * w g) * w (D h) * (w 2 * w g * w h)⁻¹ := by
        exact mul_le_mul_left (mul_le_mul_left he _) _
    _ = w (D h) * (w h)⁻¹ := by
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_mul_left _ _ (mul_ne_zero w503105 w316762)]

theorem w422063 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    S.w579066 (w403562 D (S.δ d) g h - w403562 D S.δ0 g h) ≤ max (S.w579066 (v407895 D g)) (S.w579066 (v407895 D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have w503105 : S.w579066 (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hb : ∀ x : F, x ≠ 0 → S.w579066 ((S.δ d x - S.δ0 x - φ * D x) / (2 * x)) ≤ 1 := by
    intro x hx
    have := hφ x
    simp only [Nat.cast_ofNat] at this
    have hx' : S.w579066 x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
    rw [Valuation.map_div, Valuation.map_mul, div_eq_mul_inv]
    calc S.w579066 (S.δ d x - S.δ0 x - φ * D x) * (S.w579066 2 * S.w579066 x)⁻¹
        ≤ (S.w579066 2 * S.w579066 x) * (S.w579066 2 * S.w579066 x)⁻¹ := mul_le_mul_left this _
      _ = 1 := mul_inv_cancel₀ (mul_ne_zero w503105 hx')
  have key : w403562 D (S.δ d) g h - w403562 D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / (2 * g) * v407895 D h -
        (S.δ d h - S.δ0 h - φ * D h) / (2 * h) * v407895 D g := by
    simp only [w403562, symbol, v407895]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hb g hg)).trans (le_max_right _ _)
  · rw [Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hb h hh)).trans (le_max_left _ _)


theorem w732208 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) (w513829 : w114185 D S.w579066 S.δ0 u ≤ f670928 D S.w579066 u) :
    w492462 D S.w579066 S.δ0 u = f670928 D S.w579066 u ^ 14 := by
  have w512847 : ¬ w381277 D S.w579066 u := hS.2.2.2.2.2.2.1
  rw [w439130.w559789.w492462, dif_neg w512847]
  have hm : max (f670928 D S.w579066 u) (Finset.univ.sup fun k => w648164 D S.w579066 S.δ0 (u ∘ Equiv.swap 0 k)) =
      f670928 D S.w579066 u := max_eq_left w513829
  rw [hm]

theorem w553171 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) {τ : F} (hτ : w224903 u S τ) (d : S.Dir) :
    S.w d (v407895 D (u 2 / u 3)) = S.w d τ ^ 2 * S.w d (v407895 D (u 1 / u 3)) ∧ w553964 (S.w d τ) = 0 ∧
      S.w579066 (v407895 D (u 2 / u 3)) = S.w579066 (v407895 D (u 1 / u 3)) := by
  obtain ⟨_, hlt, h1, _⟩ := hτ
  have e0 : S.w579066 (τ ^ 2 * v407895 D (u 1 / u 3)) = S.w579066 (v407895 D (u 1 / u 3)) := by
    rw [Valuation.map_mul, Valuation.map_pow, h1, one_pow, one_mul]
  rw [← e0] at hlt
  have e : τ ^ 2 * v407895 D (u 1 / u 3) + (v407895 D (u 2 / u 3) - τ ^ 2 * v407895 D (u 1 / u 3)) =
      v407895 D (u 2 / u 3) := by ring
  have hc0 := Valuation.map_add_eq_of_lt_left S.w579066 hlt
  rw [e] at hc0
  refine ⟨?_, ?_, hc0.trans e0⟩
  · rw [w977660 S d hlt, Valuation.map_mul, Valuation.map_pow]
  · rw [S.size, h1]
    exact w604711.1

theorem w382863 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) {τ : F} (hτ : w224903 u S τ)
    (w513829 : w114185 D S.w579066 S.δ0 u ≤ f670928 D S.w579066 u) :
    S.w579066 (w403562 D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.w579066 (v407895 D (u 1 / u 3)) := by
  have hu : w897359 D u := hS.2.1
  have hU := (w133312 hS).1
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have h' : algebraMap K F 2 = algebraMap K F 0 := by rw [map_ofNat, map_zero]; exact h
    exact two_ne_zero ((algebraMap K F).injective h')
  have w713276 : ∀ i, u i ≠ 0 := hu.ne
  have hg : u 1 / u 3 ≠ 0 := div_ne_zero (w713276 1) (w713276 3)
  have hh : u 2 / u 3 ≠ 0 := div_ne_zero (w713276 2) (w713276 3)
  have hc : S.w579066 (v407895 D (u 2 / u 3)) = S.w579066 (v407895 D (u 1 / u 3)) := by
    have h1 : S.w579066 (τ ^ 2 * v407895 D (u 1 / u 3)) = S.w579066 (v407895 D (u 1 / u 3)) := by
      rw [Valuation.map_mul, Valuation.map_pow, hτ.2.2.1, one_pow, one_mul]
    have h3 : S.w579066 (v407895 D (u 2 / u 3) - τ ^ 2 * v407895 D (u 1 / u 3)) <
        S.w579066 (τ ^ 2 * v407895 D (u 1 / u 3)) := by
      rw [h1]; exact hτ.2.1
    have h4 := Valuation.map_add_eq_of_lt_left S.w579066 h3
    have e : τ ^ 2 * v407895 D (u 1 / u 3) + (v407895 D (u 2 / u 3) - τ ^ 2 * v407895 D (u 1 / u 3)) =
        v407895 D (u 2 / u 3) := by ring
    rw [e] at h4
    rw [h4, h1]
  have hep : f670928 D S.w579066 u = S.w579066 (v407895 D (u 1 / u 3)) ^ 7 := by
    rw [(w373749 D u S.w579066 hu hU).1, hc, max_self]
  have hnA : n746359 S.w579066 u ≠ 0 := by
    rw [← hU 0]; exact (Valuation.ne_zero_iff _).mpr (w713276 0)
  have hk : w648164 D S.w579066 S.δ0 (u ∘ Equiv.swap 0 0) ≤ w114185 D S.w579066 S.δ0 u :=
    Finset.le_sup (f := fun k : Fin 4 => w648164 D S.w579066 S.δ0 (u ∘ Equiv.swap 0 k)) (Finset.mem_univ 0)
  rw [Equiv.swap_self, Equiv.coe_refl, Function.comp_id] at hk
  have hjk : w648164 D S.w579066 S.δ0 u = S.w579066 (w403562 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 := by
    unfold w648164
    rw [Valuation.map_mul, Valuation.map_pow, map_prod]
    simp only [hU, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [mul_comm, mul_div_assoc, div_self (pow_ne_zero 4 hnA), mul_one]
  have w610183 : S.w579066 (w403562 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ S.w579066 (v407895 D (u 1 / u 3)) := by
    have h7 : S.w579066 (w403562 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 ≤ S.w579066 (v407895 D (u 1 / u 3)) ^ 7 := by
      rw [← hjk, ← hep]; exact hk.trans w513829
    by_contra hlt
    exact absurd h7 (not_le.mpr (pow_lt_pow_left₀ (not_le.mp hlt) zero_le' (by norm_num)))
  have hanti : ∀ g h : F, w403562 D S.δ0 g h = -w403562 D S.δ0 h g := by
    intro g h; unfold w403562 symbol; ring
  have hom_neg : ∀ g : F, v407895 D (-g) = v407895 D g := by
    intro g; unfold v407895; rw [map_neg, neg_div_neg_eq]
  rw [neg_div, neg_div]
  set g := u 1 / u 3 with w799495
  set h := u 2 / u 3 with w730680
  have d1 := w449205 K D S.w579066 S.δ0 S.w121116 h2 hg (neg_ne_zero.mpr hh)
  have d2 := w449205 K D S.w579066 S.δ0 S.w121116 h2 hh hg
  rw [hom_neg] at d1
  have w694113 : w403562 D S.δ0 (-g) (-h) = w403562 D S.δ0 g h + (w403562 D S.δ0 (-g) (-h) - w403562 D S.δ0 g (-h)) -
      (w403562 D S.δ0 (-h) g - w403562 D S.δ0 h g) := by
    rw [hanti g (-h), hanti g h]; ring
  rw [w694113, sub_eq_add_neg]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ w610183 ?_) ?_
  · exact d1.trans hc.le
  · rw [Valuation.map_neg]; exact d2

theorem w170225 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) {τ : F} (hτ : w224903 u S τ)
    (w513829 : w114185 D S.w579066 S.δ0 u ≤ f670928 D S.w579066 u) (d : S.Dir) :
    S.w579066 (v674267 D (S.δ d) (q d) u) < S.w579066 (v407895 D (u 1 / u 3)) ^ 2 := by
  have hA := w617096 hS
  have hU := (w133312 hS).1
  have hj := w382863 hS hτ w513829
  have hc := (w553171 hS hτ d).2.2
  obtain ⟨hL, hu, hB, hF0, hF, -, -, -⟩ := id hS
  obtain ⟨⟨-, -, -, w589802⟩, -⟩ := hL
  have hep := (w373749 D u S.w579066 hu hU).1
  rw [hc, max_self] at hep
  have ha0 : S.w579066 (v407895 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have h0 : S.w579066 (v674267 D S.δ0 q0 u) < S.w579066 (v407895 D (u 1 / u 3)) ^ 2 := by
    rw [max_eq_left w513829, hep] at hA
    by_contra hc'
    push_neg at hc'
    have h7 := pow_le_pow_left₀ zero_le' hc' 7
    rw [pow_right_comm] at h7
    exact absurd (lt_of_le_of_lt h7 hA) (lt_irrefl _)
  have hom : ∀ x : F, v407895 D (-x) = v407895 D x := fun x => by
    simp only [v407895, map_neg, neg_div_neg_eq]
  have e1 : v407895 D (-u 1 / u 3) = v407895 D (u 1 / u 3) := by rw [neg_div, hom]
  have e2 : v407895 D (-u 2 / u 3) = v407895 D (u 2 / u 3) := by rw [neg_div, hom]
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have hh' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) (hu.ne 3)
  have w062544 : S.w579066 (v674267 D (S.δ d) (q d) u - v674267 D S.δ0 q0 u) ≤
      S.w579066 2 * size D S.w579066 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2 :=
    w589802 K F D u hu S q0 q hB hF0 hF d _ _ hg hh'
  have w240261 : size D S.w579066 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ≤ S.w579066 (v407895 D (u 1 / u 3)) := by
    simp only [size, e1, e2, hc, max_self]
    exact max_le hj le_rfl
  have hdiff : S.w579066 (v674267 D (S.δ d) (q d) u - v674267 D S.δ0 q0 u) < S.w579066 (v407895 D (u 1 / u 3)) ^ 2 :=
    calc _ ≤ S.w579066 2 * size D S.w579066 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2 := w062544
      _ ≤ S.w579066 2 * S.w579066 (v407895 D (u 1 / u 3)) ^ 2 :=
        mul_le_mul_right (pow_le_pow_left₀ zero_le' w240261 2) _
      _ < S.w579066 (v407895 D (u 1 / u 3)) ^ 2 :=
        mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 ha0)) h2
  have e : v674267 D (S.δ d) (q d) u = v674267 D S.δ0 q0 u + (v674267 D (S.δ d) (q d) u - v674267 D S.δ0 q0 u) := by
    ring
  rw [e]
  exact Valuation.map_add_lt _ h0 hdiff

theorem w906254 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : w553964 x = w553964 y)
    (ho : w875373 x = w875373 y) : x = y :=
  le_antisymm ((w589848 hx hy).mpr (Or.inr ⟨hl, ho.ge⟩))
    ((w589848 hy hx).mpr (Or.inr ⟨hl.symm, ho.le⟩))

theorem w657393 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : w553964 x = w553964 y)
    (ho : w875373 y < w875373 x) : x < y :=
  not_le.mp fun h => by
    rcases (w589848 hy hx).mp h with h | ⟨_, h⟩ <;> linarith

theorem w517066 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : w553964 x ≤ w553964 y := by
  rcases (w589848 hx hy).mp h with h | ⟨h, _⟩ <;> linarith

theorem w282699 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) {g h : F} (hg : g ≠ 0) (hgh : S.w579066 g < S.w579066 h) :
    w553964 (S.w579066 g) < w553964 (S.w579066 h) := by
  have hh : h ≠ 0 := by rintro rfl; simp at hgh
  have hg0 : S.w579066 g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.w579066 h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_contra hc
  rw [not_lt] at hc
  refine absurd hgh (not_lt.mpr ((w589848 h0 hg0).mpr ?_))
  rcases hc.lt_or_eq with hc | hc
  · exact Or.inl hc
  · exact Or.inr ⟨hc, by rw [S.w342915, S.w342915]⟩

theorem w733577 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) {τ : F} (hτ : w224903 u S τ)
    (w513829 : w114185 D S.w579066 S.δ0 u ≤ f670928 D S.w579066 u) (d : S.Dir) (ht : 1 < S.w d τ) :
    S.w d ((u 0 + u 2) / u 3 * w403562 D (S.δ d) (u 2 / u 3) ((u 0 + u 2) / u 3)) =
      S.w d (v407895 D (u 1 / u 3)) * S.w d τ := by
  have hu : w897359 D u := hS.2.1
  have hO : w831674 S.w579066 u := hS.2.2.2.2.2.2.2
  have w995398 : w702175 (S.w d) (S.δ d) (q d) := hS.2.2.2.2.1 d
  obtain ⟨w416294, w563258, w286148⟩ := w133312 hS
  obtain ⟨hct, hlt, hc0⟩ := w553171 hS hτ d
  have w279899 : (2 : F) ≠ 0 := by
    have : (algebraMap K F) 2 ≠ 0 := (_root_.map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have w543890 : 0 < S.w d (u 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu3)
  have w145064 : 0 < S.w579066 (u 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu3)
  have h13 : S.w d (u 1 / u 3) = 1 := by
    rw [Valuation.map_div, w563258 d 1, w563258 d 3, div_self]
    rw [← w563258 d 3]; exact w543890.ne'
  obtain ⟨b, hb⟩ : ∃ b, b = (u 0 + u 2) / u 3 := ⟨_, rfl⟩
  rw [← hb]
  have w055743 : b ≠ 0 := by rw [hb]; exact div_ne_zero (hu.off 0 2 (by decide)) hu3
  have w155652 : b = -(u 1 / u 3) - 1 := by
    rw [hb, show u 0 + u 2 = -u 1 - u 3 by linear_combination hsum, sub_div, neg_div,
      div_self hu3]
  have h1b : 1 + b = -u 1 / u 3 := by rw [w155652, neg_div]; ring
  have w826361 : D b = -(u 1 / u 3 * v407895 D (u 1 / u 3)) := by
    rw [w155652, map_sub, Derivation.map_neg, Derivation.map_one_eq_zero, sub_zero, v407895,
      mul_div_cancel₀ _ (div_ne_zero hu1 hu3)]
  have w347625 : S.w d (D b) = S.w d (v407895 D (u 1 / u 3)) := by
    rw [w826361, Valuation.map_neg, Valuation.map_mul, h13, one_mul]
  have w732697 : S.w d (1 + b) = 1 := by
    rw [h1b, neg_div, Valuation.map_neg, h13]
  have hbv : S.w d b < 1 := by
    rw [hb, Valuation.map_div, div_lt_one₀ w543890, w563258 d 3, ← w563258 d 2]
    exact w286148 d 0 2
  have w759005 : w553964 (S.w d b) < 0 := by
    rw [S.size]
    have h0 : S.w579066 b < S.w579066 1 := by
      rw [Valuation.map_one, hb, Valuation.map_div, div_lt_one₀ w145064, w416294 3]
      exact hO 0 2
    have := w282699 S w055743 h0
    rwa [Valuation.map_one, w604711.1] at this
  have w739633 : S.w579066 2 < S.w579066 1 := by
    rw [Valuation.map_one]; simpa using S.small
  have w682118 : S.w d 2 < 1 := by
    simpa using w376490 S d w739633
  have w079205 : w553964 (S.w d 2) < 0 := by
    rw [S.size]
    have := w282699 S w279899 w739633
    rwa [Valuation.map_one, w604711.1] at this
  have ha0 : v407895 D (u 1 / u 3) ≠ 0 := hτ.1
  have hx0 : S.w d (v407895 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have w846707 : S.w d τ ≠ 0 := (lt_trans zero_lt_one ht).ne'
  have w639853 : w875373 (S.w d τ) < 0 := by
    by_contra hc
    rw [not_lt] at hc
    have : S.w d τ ≤ 1 := (w589848 w846707 one_ne_zero).mpr
      (Or.inr ⟨by rw [hlt, w604711.1], by rw [w604711.2]; exact hc⟩)
    exact absurd ht (not_lt.mpr this)
  have hU : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu2) hu3
  have w965338 : v407895 D (-u 2 / u 3) = v407895 D (u 2 / u 3) := by
    simp only [v407895, neg_div, Derivation.map_neg, div_neg, neg_neg]
  have hom1 : v407895 D (-u 1 / u 3) = v407895 D (u 1 / u 3) := by
    simp only [v407895, neg_div, Derivation.map_neg, div_neg, neg_neg]
  have w980461 : S.w d (v407895 D (-u 2 / u 3)) = S.w d τ ^ 2 * S.w d (v407895 D (u 1 / u 3)) := by rw [w965338, hct]
  have w961492 : S.w d (v407895 D (-u 2 / u 3)) ≠ 0 := by
    rw [w980461]; exact mul_ne_zero (pow_ne_zero 2 w846707) hx0
  have w898940 : w553964 (S.w d (v407895 D (-u 2 / u 3))) = w553964 (S.w d (v407895 D (u 1 / u 3))) := by
    rw [w980461, (w817129 (pow_ne_zero 2 w846707) hx0).1, (w445395 w846707 2).1, hlt]; ring
  have w021028 : S.w d b ≠ 0 := (Valuation.ne_zero_iff _).mpr w055743
  have w683932 : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr w279899
  have w080602 := hS.1.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) w682118 (S.ap d) w995398 (-u 2 / u 3) b 1
    hU w055743 one_ne_zero
  have hE := w080602.2.2.2 hbv.le w732697
  have w994911 : D b = b * v407895 D b := by rw [v407895, mul_div_cancel₀ _ w055743]
  have hX : b ^ 2 * (q d b / b ^ 2) = q d b := mul_div_cancel₀ _ (pow_ne_zero 2 w055743)
  have w759487 : (b * w403562 D (S.δ d) (-u 2 / u 3) b) ^ 2 =
      -(v407895 D (-u 2 / u 3) * D b) +
      ((1 + b) ^ 2 * v489398 D (S.δ d) (q d) (-u 2 / u 3) (1 + b) + -((1 + b) ^ 2
          * v489398 D (S.δ d) (q d) (-u 2 / u 3) (1 + b) -
          b ^ 2 * v489398 D (S.δ d) (q d) (-u 2 / u 3) b -
          b * v407895 D (-u 2 / u 3) * (v407895 D b - v407895 D (-u 2 / u 3))) + b * v407895 D (-u 2 / u 3) ^ 2 +
              -(q d (-u 2 / u 3) / (-u 2 / u 3) ^ 2 * D b ^ 2) +
        -(q d b * v407895 D (-u 2 / u 3) ^ 2) + -(b * v407895 D (-u 2 / u 3) * D b)) := by
    simp only [v489398]
    linear_combination (v407895 D (-u 2 / u 3) + q d (-u 2 / u 3) / (-u 2 / u 3) ^ 2 * (D b + b
        * v407895 D b) +
      b * v407895 D (-u 2 / u 3)) * w994911 - v407895 D (-u 2 / u 3) ^ 2 * hX
  have hM : S.w d (-(v407895 D (-u 2 / u 3) * D b)) = S.w d τ ^ 2 * S.w d (v407895 D (u 1 / u 3))
      * S.w d (v407895 D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, w980461, w347625]
  have w404670 : S.w d τ ^ 2 * S.w d (v407895 D (u 1 / u 3)) * S.w d (v407895 D (u 1 / u 3))
      ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 w846707) hx0) hx0
  have w294159 : w553964 (S.w d τ ^ 2 * S.w d (v407895 D (u 1 / u 3)) * S.w d (v407895 D (u 1 / u 3))) = 2
      * w553964 (S.w d (v407895 D (u 1 / u 3))) := by
    rw [(w817129 (mul_ne_zero (pow_ne_zero 2 w846707) hx0) hx0).1,
      (w817129 (pow_ne_zero 2 w846707) hx0).1, (w445395 w846707 2).1, hlt]
    ring
  have w132871 : w875373 (S.w d τ ^ 2 * S.w d (v407895 D (u 1 / u 3)) * S.w d (v407895 D (u 1 / u 3))) = 2
      * w875373 (S.w d τ) + 2 * w875373 (S.w d (v407895 D (u 1 / u 3))) := by
    rw [(w817129 (mul_ne_zero (pow_ne_zero 2 w846707) hx0) hx0).2,
      (w817129 (pow_ne_zero 2 w846707) hx0).2, (w445395 w846707 2).2]
    push_cast; ring
  have hx2 : S.w d (v407895 D (u 1 / u 3)) ^ 2 < S.w d τ ^ 2 * S.w d (v407895 D (u 1 / u 3))
      * S.w d (v407895 D (u 1 / u 3)) := by
    refine w657393 (pow_ne_zero 2 hx0) w404670 ?_ ?_
    · rw [w294159, (w445395 hx0 2).1]; push_cast; ring
    · rw [w132871, (w445395 hx0 2).2]; push_cast; omega
  have w061861 : S.w d (v674267 D (S.δ d) (q d) u) < S.w d (v407895 D (u 1 / u 3)) ^ 2 := by
    have h := w170225 hS hτ w513829 d
    rw [← Valuation.map_pow] at h
    have h' := w376490 S d h
    rwa [Valuation.map_pow] at h'
  have w306100 : v489398 D (S.δ d) (q d) (-u 2 / u 3) (1 + b) = v674267 D (S.δ d) (q d) u := by
    rw [h1b]; simp only [v674267, v489398, w403562, symbol]; ring
  have ta : S.w d ((1 + b) ^ 2 * v489398 D (S.δ d) (q d) (-u 2 / u 3) (1 + b)) < S.w d τ ^ 2
      * S.w d (v407895 D (u 1 / u 3)) * S.w d (v407895 D (u 1 / u 3)) := by
    rw [Valuation.map_mul, Valuation.map_pow, w732697, one_pow, one_mul, w306100]
    exact lt_trans w061861 hx2
  have w485398 : S.w d (w403562 D (S.δ d) (-u 2 / u 3) (1 + b)) = 0 ∨
      w553964 (S.w d (w403562 D (S.δ d) (-u 2 / u 3) (1 + b))) ≤ w553964 (S.w d (v407895 D (u 1 / u 3))) := by
    by_cases hz : w403562 D (S.δ d) (-u 2 / u 3) (1 + b) = 0
    · left; rw [hz, Valuation.map_zero]
    right
    rw [S.size, S.size]
    have hle : S.w579066 (w403562 D (S.δ d) (-u 2 / u 3) (1 + b)) ≤ S.w579066 (v407895 D (u 1 / u 3)) := by
      rw [h1b]
      have e1 : w403562 D (S.δ d) (-u 2 / u 3) (-u 1 / u 3) =
          -w403562 D (S.δ d) (-u 1 / u 3) (-u 2 / u 3) := by
        simp only [w403562, symbol]; ring
      rw [e1, Valuation.map_neg]
      have hc := w422063 S d w279899 (div_ne_zero (neg_ne_zero.mpr hu1) hu3) hU
      rw [hom1, w965338, hc0, max_self] at hc
      have hj := w382863 hS hτ w513829
      rw [← sub_add_cancel (w403562 D (S.δ d) (-u 1 / u 3) (-u 2 / u 3))
        (w403562 D S.δ0 (-u 1 / u 3) (-u 2 / u 3))]
      exact Valuation.map_add_le _ hc hj
    exact w517066 ((Valuation.ne_zero_iff _).mpr hz)
      ((Valuation.ne_zero_iff _).mpr ha0) hle
  have tb : S.w d (-((1 + b) ^ 2 * v489398 D (S.δ d) (q d) (-u 2 / u 3) (1 + b) -
          b ^ 2 * v489398 D (S.δ d) (q d) (-u 2 / u 3) b -
          b * v407895 D (-u 2 / u 3) * (v407895 D b - v407895 D (-u 2 / u 3)))) < S.w d τ ^ 2
              * S.w d (v407895 D (u 1 / u 3)) * S.w d (v407895 D (u 1 / u 3)) := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt hE ?_
    have hm0 : max (S.w d (w403562 D (S.δ d) (-u 2 / u 3) (1 + b))) (S.w d (v407895 D (-u 2 / u 3))) ≠ 0 :=
      (lt_of_lt_of_le (zero_lt_iff.mpr w961492) (le_max_right _ _)).ne'
    have hlm : w553964 (max (S.w d (w403562 D (S.δ d) (-u 2 / u 3) (1 + b))) (S.w d (v407895 D (-u 2 / u 3))))
        ≤ w553964 (S.w d (v407895 D (u 1 / u 3))) := by
      rcases le_total (S.w d (w403562 D (S.δ d) (-u 2 / u 3) (1 + b)))
          (S.w d (v407895 D (-u 2 / u 3))) with h | h
      · rw [max_eq_right h, w898940]
      · rw [max_eq_left h]
        rcases w485398 with h' | h'
        · rw [h'] at h; exact absurd (le_antisymm h zero_le) w961492
        · exact h'
    apply w574241 w404670
    rw [(w817129 (mul_ne_zero w683932 hm0) w961492).1, (w817129 w683932 hm0).1, w898940, w294159]
    linarith
  have w525304 : S.w d (b * v407895 D (-u 2 / u 3) ^ 2) < S.w d τ ^ 2 * S.w d (v407895 D (u 1 / u 3))
      * S.w d (v407895 D (u 1 / u 3)) := by
    rw [Valuation.map_mul, Valuation.map_pow]
    apply w574241 w404670
    rw [(w817129 w021028 (pow_ne_zero 2 w961492)).1, (w445395 w961492 2).1, w898940, w294159]
    push_cast; linarith
  have w627172 : S.w d (-(q d (-u 2 / u 3) / (-u 2 / u 3) ^ 2 * D b ^ 2)) < S.w d τ ^ 2
      * S.w d (v407895 D (u 1 / u 3)) * S.w d (v407895 D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_pow, w347625]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) hx2
    rw [Valuation.map_div, Valuation.map_pow]
    exact (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 2 ((Valuation.ne_zero_iff _).mpr hU)))).mpr
      (w995398.bound _)
  have w654577 : S.w d (-(q d b * v407895 D (-u 2 / u 3) ^ 2)) < S.w d τ ^ 2 * S.w d (v407895 D (u 1 / u 3))
      * S.w d (v407895 D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_pow]
    refine lt_of_le_of_lt (mul_le_mul' (w995398.bound b) le_rfl) ?_
    apply w574241 w404670
    rw [(w817129 (pow_ne_zero 2 w021028) (pow_ne_zero 2 w961492)).1, (w445395 w021028 2).1,
      (w445395 w961492 2).1, w898940, w294159]
    push_cast; linarith
  have w589363 : S.w d (-(b * v407895 D (-u 2 / u 3) * D b)) < S.w d τ ^ 2 * S.w d (v407895 D (u 1 / u 3))
      * S.w d (v407895 D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, w347625]
    apply w574241 w404670
    rw [(w817129 (mul_ne_zero w021028 w961492) hx0).1, (w817129 w021028 w961492).1, w898940, w294159]
    linarith
  have hR := Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ ta tb) w525304) w627172) w654577) w589363
  rw [← hM] at hR
  have hsq : S.w d (b * w403562 D (S.δ d) (-u 2 / u 3) b) ^ 2 = S.w d τ ^ 2 * S.w d (v407895 D (u 1 / u 3))
      * S.w d (v407895 D (u 1 / u 3)) := by
    rw [← Valuation.map_pow, w759487, Valuation.map_add_eq_of_lt_left _ hR, hM]
  have w922378 : S.w d (b * w403562 D (S.δ d) (-u 2 / u 3) b) ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq; exact w404670 hsq.symm
  have w433012 : S.w d (v407895 D (u 1 / u 3)) * S.w d τ ≠ 0 := mul_ne_zero hx0 w846707
  have hbj : S.w d (b * w403562 D (S.δ d) (-u 2 / u 3) b) = S.w d (v407895 D (u 1 / u 3)) * S.w d τ := by
    have hl := congrArg w553964 hsq
    have ho := congrArg w875373 hsq
    rw [(w445395 w922378 2).1, w294159] at hl
    rw [(w445395 w922378 2).2, w132871] at ho
    refine w906254 w922378 w433012 ?_ ?_
    · rw [(w817129 hx0 w846707).1, hlt]; push_cast at hl; linarith
    · rw [(w817129 hx0 w846707).2]; push_cast at ho; omega
  have hneg := w449205 K D (S.w d) (S.δ d) (S.ap d) w279899 (div_ne_zero hu2 hu3) w055743
  rw [← neg_div] at hneg
  have w740289 : S.w d (b * (w403562 D (S.δ d) (-u 2 / u 3) b - w403562 D (S.δ d) (u 2 / u 3) b)) <
      S.w d (b * w403562 D (S.δ d) (-u 2 / u 3) b) := by
    rw [hbj, Valuation.map_mul]
    calc S.w d b * S.w d (w403562 D (S.δ d) (-u 2 / u 3) b - w403562 D (S.δ d) (u 2 / u 3) b)
        ≤ S.w d b * S.w d (v407895 D b) := mul_le_mul' le_rfl hneg
      _ = S.w d (v407895 D (u 1 / u 3)) := by rw [← Valuation.map_mul, ← w994911, w347625]
      _ < S.w d (v407895 D (u 1 / u 3)) * S.w d τ := w657393 hx0 w433012
          (by rw [(w817129 hx0 w846707).1, hlt, add_zero])
          (by rw [(w817129 hx0 w846707).2]; omega)
  have e2 : b * w403562 D (S.δ d) (u 2 / u 3) b = b * w403562 D (S.δ d) (-u 2 / u 3) b -
      b * (w403562 D (S.δ d) (-u 2 / u 3) b - w403562 D (S.δ d) (u 2 / u 3) b) := by ring
  rw [e2, Valuation.map_sub_eq_of_lt_left _ w740289, hbj]

theorem w983069 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) (d : S.Dir) (hd : o153732 D (S.w d) (w694462 1 u) < f670928 D (S.w d) u) :
    w541482 D (S.w d) (S.δ d) (w694462 1 u) =
      S.w d ((u 0 + u 2) / u 3 * w403562 D (S.δ d) (u 2 / u 3) ((u 0 + u 2) / u 3)) ^ 7 ∧
      v081207 (S.w d) (w694462 1 u) = 1 := by
  have hu : w897359 D u := hS.2.1
  obtain ⟨-, hU, hP⟩ := w133312 hS
  have hU' := hU d
  obtain ⟨hnA, hep⟩ := w979036 D u (S.w d)
  have e0 : w694462 1 u 0 = u 0 := rfl
  have e1 : w694462 1 u 1 = u 2 := rfl
  have e2 : w694462 1 u 2 = u 1 := rfl
  have w694113 : w694462 1 u 3 = u 3 := rfl
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hN : n746359 (S.w d) u ≠ 0 := by rw [← hU' 0]; exact (Valuation.ne_zero_iff _).mpr h0
  have w993545 : w623087 D (S.w d) (w694462 1 u) := by
    refine ⟨hep ▸ hd, ?_, ?_⟩
    · rw [e0, e1]; exact hP d 0 2
    · rw [e0, e1, w694113, hU' 3, ← hU' 2]; exact hP d 0 2
  constructor
  · rw [w439130.w559789.w541482, if_pos w993545, hnA, ← hU' 3, ← Valuation.map_pow (S.w d) (u 3) 3,
      ← Valuation.map_mul (S.w d)]
    have hA : (∏ i, w694462 1 u i) * w793085 D (S.δ d) (w694462 1 u) ^ 7 * u 3 ^ 3 =
        ((u 0 + u 2) / u 3 * w403562 D (S.δ d) (u 2 / u 3) ((u 0 + u 2) / u 3)) ^ 7 *
          (u 0 * u 1 * u 3 ^ 4 / u 2 ^ 6) := by
      simp only [w793085, Fin.prod_univ_four, e0, e1, e2, w694113]
      field_simp
    have w313712 : S.w d (u 0 * u 1 * u 3 ^ 4 / u 2 ^ 6) = 1 := by
      rw [Valuation.map_div, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
        Valuation.map_pow, hU' 0, hU' 1, hU' 3, hU' 2, ← pow_two, ← pow_add,
        div_self (pow_ne_zero _ hN)]
    rw [hA, Valuation.map_mul, w313712, mul_one, Valuation.map_pow]
  · rw [v081207, hnA, e0, e1, e2, w694113, hU' 0, hU' 1, hU' 2, hU' 3, max_self, min_self, div_self hN]

theorem w335530 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) {τ : F} (hτ : w224903 u S τ)
    (w513829 : w114185 D S.w579066 S.δ0 u ≤ f670928 D S.w579066 u) (d : S.Dir)
    (hd : o153732 D (S.w d) (w694462 1 u) < f670928 D (S.w d) u) :
    v739766 u S d ≤ 14 * w875373 (f670928 D (S.w d) u) + 56 * w882494 S τ d := by
  have hu : w897359 D u := hS.2.1
  have w682118 : S.w d 2 < 1 := by
    have h := w376490 S d (g := (2 : F)) (h := 1) (by simpa using S.small)
    simpa using h
  have w995398 : w702175 (S.w d) (S.δ d) (q d) := hS.2.2.2.2.1 d
  have hsy := hS.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) w682118 (S.ap d) w995398
  have w476697 := hS.1.2.1 K F D (w694462 1 u) (w626191 hu) (S.w d) (S.δ d) (q d) w682118 (S.ap d) w995398
  obtain ⟨_, w822471⟩ := w979036 D u (S.w d)
  have w181890 : w492462 D (S.w d) (S.δ d) u = w450672 D (S.w d) (S.δ d) (w694462 1 u) := by
    rw [← hsy.2.1 (Equiv.swap (1 : Fin 4) 2)]
    exact w476697.2.2 (by rw [w822471]; exact hd)
  obtain ⟨w416294, w563258, -⟩ := w133312 hS
  obtain ⟨hc', hlt, hc0⟩ := w553171 hS hτ d
  have hxd : S.w d (v407895 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have ht : 1 < S.w d τ := by
    by_contra hc
    rw [not_lt] at hc
    obtain ⟨he, hn⟩ := w373749 D u (S.w d) hu (w563258 d)
    have hle : f670928 D (S.w d) u ≤ o153732 D (S.w d) (w694462 1 u) := by
      rw [he]
      refine le_trans (le_of_eq ?_) hn
      congr 1
      apply max_eq_left
      rw [hc']
      calc S.w d τ ^ 2 * S.w d (v407895 D (u 1 / u 3)) ≤ 1 * S.w d (v407895 D (u 1 / u 3)) :=
            mul_le_mul_left (pow_le_one' hc 2) _
        _ = _ := one_mul _
    exact absurd hd (not_lt.mpr hle)
  have htd : S.w d τ ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht)
  have w973578 : f670928 D (S.w d) u = (S.w d τ ^ 2 * S.w d (v407895 D (u 1 / u 3))) ^ 7 := by
    rw [(w373749 D u (S.w d) hu (w563258 d)).1, hc']
    congr 1
    exact max_eq_right (le_mul_of_one_le_left' (one_le_pow_of_one_le' ht.le 2))
  have w371983 : f670928 D S.w579066 u = S.w579066 (v407895 D (u 1 / u 3)) ^ 7 := by
    rw [(w373749 D u S.w579066 hu w416294).1, hc0, max_self]
  have hcont := hS.1.2.2.1 K F D u hu S q0 q hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 d
  have w942115 := w732208 hS w513829
  obtain ⟨hjs, w890153⟩ := w983069 hS d hd
  have w359813 := w733577 hS hτ w513829 d ht
  have hC : (v081207 (S.w d) (w694462 1 u) * f670928 D (S.w d) (w694462 1 u)) ^ 6 *
      w541482 D (S.w d) (S.δ d) (w694462 1 u) ^ 8 ≤ w492462 D (S.w d) (S.δ d) u := by
    rw [w181890]
    unfold w439130.w559789.w450672
    exact le_max_of_le_right (le_max_left _ _)
  rw [w890153, one_mul, w822471, w973578, hjs, w359813] at hC
  have hA : S.w d τ ^ 2 * S.w d (v407895 D (u 1 / u 3)) ≠ 0 := mul_ne_zero (pow_ne_zero _ htd) hxd
  have hB : S.w d (v407895 D (u 1 / u 3)) * S.w d τ ≠ 0 := mul_ne_zero hxd htd
  have w281000 : (S.w d τ ^ 2 * S.w d (v407895 D (u 1 / u 3))) ^ 7 ≠ 0 := pow_ne_zero _ hA
  have w122810 : (S.w d (v407895 D (u 1 / u 3)) * S.w d τ) ^ 7 ≠ 0 := pow_ne_zero _ hB
  have w906346 := w817129 (pow_ne_zero 6 w281000) (pow_ne_zero 8 w122810)
  have w988088 := w445395 w281000 6
  have w853627 := w445395 w122810 8
  have hA' := w445395 hA 7
  have hB' := w445395 hB 7
  have w106705 := w817129 (pow_ne_zero 2 htd) hxd
  have w536209 := w817129 hxd htd
  have w342257 := w445395 htd 2
  have w941112 : w492462 D (S.w d) (S.δ d) u ≠ 0 := hsy.1
  have hx0 : S.w579066 (v407895 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have w255037 : w553964 (w492462 D (S.w d) (S.δ d) u) = 98 * w553964 (S.w d (v407895 D (u 1 / u 3))) := by
    rw [hcont, w942115, w371983, ← pow_mul, (w445395 hx0 _).1, S.size]
    push_cast; ring
  have w088828 := w885938 (mul_ne_zero (pow_ne_zero 6 w281000) (pow_ne_zero 8 w122810)) w941112 hC (by
    rw [w255037, w906346.1, w988088.1, w853627.1, hA'.1, hB'.1, w106705.1, w536209.1, w342257.1, hlt]
    push_cast; ring)
  rw [w906346.2, w988088.2, w853627.2, hA'.2, hB'.2, w106705.2, w536209.2, w342257.2] at w088828
  have w639853 : w875373 (S.w d τ) < 0 := by
    have h1 := w885938 one_ne_zero htd ht.le (by rw [w604711.1, hlt])
    rw [w604711.2] at h1
    rcases h1.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have : S.w d τ ≤ 1 := (w589848 htd one_ne_zero).mpr
        (Or.inr ⟨by rw [hlt, w604711.1], by rw [w604711.2, h1]⟩)
      exact absurd ht (not_lt.mpr this)
  have w038255 : S.w d (τ + 1) = S.w d τ :=
    Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact ht)
  have hk : w882494 S τ d = -w875373 (S.w d τ) := by
    unfold w882494
    rw [w038255]
    omega
  have w784412 : v739766 u S d = w875373 (w492462 D (S.w d) (S.δ d) u) := rfl
  rw [w784412, hk, w973578, (w445395 hA 7).2, w106705.2, w342257.2]
  push_cast at w088828 ⊢
  linarith

theorem w584722 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ w553964 x < w553964 y ∨ (w553964 x = w553964 y ∧ w875373 y ≤ w875373 x) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  rw [← Multiplicative.toAdd_le]
  exact Prod.Lex.le_iff

theorem w295332 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    w553964 (x * y) = w553964 x + w553964 y ∧ w875373 (x * y) = w875373 x + w875373 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  exact ⟨rfl, neg_add _ _⟩

theorem w041571 : w553964 (1 : Γ) = 0 ∧ w875373 (1 : Γ) = 0 := by
  have h : (1 : Γ) ≠ 0 := one_ne_zero
  have := w295332 h h
  rw [one_mul] at this
  constructor <;> linarith [this.1, this.2]

theorem w900027 {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    w553964 (x ^ n) = n * w553964 x ∧ w875373 (x ^ n) = n * w875373 x := by
  induction n with
  | zero => simpa using w041571
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := w295332 (pow_ne_zero n hx) hx
    rw [h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem w366372 {x y : Γ} (hy : y ≠ 0) (h : w553964 x < w553964 y) : x < y := by
  by_cases hx : x = 0
  · subst hx; exact zero_lt_iff.mpr hy
  · refine lt_of_not_ge fun hyx => ?_
    rcases (w584722 hy hx).mp hyx with h' | ⟨h', _⟩ <;> linarith

theorem w162585 {x y : Γ} (hx : x ≠ 0) (hxo : w875373 x = 0) (hyo : w875373 y = 0) (h : x < y) :
    w553964 x < w553964 y := by
  have hy : y ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  rcases (w584722 hx hy).mp h.le with h' | ⟨h', _⟩
  · exact h'
  · exact absurd h (not_lt.mpr ((w584722 hy hx).mpr (Or.inr ⟨h'.symm, by omega⟩)))

theorem w005468 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : w553964 x = w553964 y) (h : x ≤ y) :
    w875373 y ≤ w875373 x := by
  rcases (w584722 hx hy).mp h with h' | ⟨_, h'⟩
  · linarith
  · exact h'

theorem w203813 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) {x y : F} (h : S.w579066 x < S.w579066 y) (d : S.Dir) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  have w590547 : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  by_cases hx : x = 0
  · subst hx; rw [Valuation.map_zero]; exact zero_lt_iff.mpr w590547
  apply w366372 w590547
  rw [S.size d x, S.size d y]
  exact w162585 ((Valuation.ne_zero_iff _).mpr hx) (S.w342915 x) (S.w342915 y) h

theorem w379726 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) {x y : F} (h : S.w579066 (x - y) < S.w579066 y) (d : S.Dir) : S.w d x = S.w d y := by
  have h' := w203813 S h d
  calc S.w d x = S.w d ((x - y) + y) := by rw [sub_add_cancel]
    _ = S.w d y := Valuation.map_add_eq_of_lt_right _ h'

theorem w322337 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) {u : Fin 4 → F} (hO : w831674 S.w579066 u) :
    (∀ i, S.w579066 (u i) = n746359 S.w579066 u) ∧ ∀ d i, S.w d (u i) = S.w d (u 3) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => S.w579066 (u i))
  have hj' : n746359 S.w579066 u = S.w579066 (u j) := hj
  have h1 : ∀ i, S.w579066 (u i) = n746359 S.w579066 u := by
    intro i
    have h : S.w579066 (u i - -u j) < S.w579066 (-u j) := by
      rw [sub_neg_eq_add, Valuation.map_neg, ← hj']; exact hO i j
    rw [Valuation.map_eq_of_sub_lt S.w579066 h, Valuation.map_neg, hj']
  refine ⟨h1, fun d i => ?_⟩
  have h : S.w579066 (u i - -u 3) < S.w579066 (-u 3) := by
    rw [sub_neg_eq_add, Valuation.map_neg, h1 3]; exact hO i 3
  rw [w379726 S h d, Valuation.map_neg]

theorem w343468 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (c : Γ)
    (h : ∀ i, w (u i) = c) : n746359 w u = c := by
  show Finset.univ.sup (fun i => w (u i)) = c
  rw [show (fun i => w (u i)) = fun _ => c from funext h]
  exact Finset.sup_const Finset.univ_nonempty _

theorem w989391 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : w559789.w897359 D u) (σ : Perm (Fin 4)) : w559789.w897359 D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  w727026 := by
    obtain ⟨i, j, h⟩ := hu.w727026
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem w557110 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (c : Γ) (hc : c ≠ 0) (h : ∀ i, w (u i) = c) (i j : Fin 4) :
    w559789.pp D w u i j = w (v407895 D (u i / u j)) ^ 7 := by
  unfold w559789.pp
  rw [w343468 w u c h, map_mul, map_mul, map_pow, h i, h j, ← sq, mul_div_right_comm,
    div_self (pow_ne_zero 2 hc), one_mul]

theorem w263955 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (hn : n746359 w (u ∘ σ) = n746359 w u) :
    w559789.f670928 D w (u ∘ σ) = w559789.f670928 D w u := by
  have hp : ∀ i j, w559789.pp D w (u ∘ σ) i j = w559789.pp D w u (σ i) (σ j) := by
    intro i j; unfold w559789.pp; rw [hn]; rfl
  unfold w559789.f670928
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w559789.pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w559789.pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem w631046 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : v407895 D (x / y) = v407895 D x - v407895 D y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  unfold v407895
  rw [h]
  field_simp
  ring

theorem w123519 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : v895175 2 K F D} {τ : F} (hu : w559789.w897359 D u)
    (w595136 : ∀ i, S.w579066 (u i) = n746359 S.w579066 u) (hτ : w224903 u S τ) :
    w559789.f670928 D S.w579066 u = S.w579066 (v407895 D (u 1 / u 3)) ^ 7 := by
  have hnA : n746359 S.w579066 u ≠ 0 := by rw [← w595136 3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hg : ∀ k, S.w579066 (u k / u 3) = 1 := fun k => by rw [map_div₀, w595136 k, w595136 3, div_self hnA]
  have hom : ∀ k, S.w579066 (v407895 D (u k / u 3)) = S.w579066 (D (u k / u 3)) := fun k => by
    unfold v407895; rw [map_div₀, hg k, div_one]
  have hc : S.w579066 (v407895 D (u 2 / u 3)) ≤ S.w579066 (v407895 D (u 1 / u 3)) := by
    have h := hτ.2.1
    have e : v407895 D (u 2 / u 3) =
        (v407895 D (u 2 / u 3) - τ ^ 2 * v407895 D (u 1 / u 3)) + τ ^ 2 * v407895 D (u 1 / u 3) := by ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le h.le ?_)
    rw [map_mul, map_pow, hτ.2.2.1, one_pow, one_mul]
  have hsum : D (u 0 / u 3) = -(D (u 1 / u 3) + D (u 2 / u 3)) := by
    have h3 := hu.ne 3
    have e : u 0 / u 3 = -1 - u 1 / u 3 - u 2 / u 3 := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    rw [e, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero]
    ring
  have hb : ∀ k, S.w579066 (v407895 D (u k / u 3)) ≤ S.w579066 (v407895 D (u 1 / u 3)) := by
    intro k
    fin_cases k
    · show S.w579066 (v407895 D (u 0 / u 3)) ≤ _
      rw [hom 0, hsum, Valuation.map_neg]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [← hom 1]
      · rw [← hom 2]; exact hc
    · exact le_rfl
    · exact hc
    · show S.w579066 (v407895 D (u 3 / u 3)) ≤ _
      rw [div_self (hu.ne 3)]
      unfold v407895
      rw [Derivation.map_one_eq_zero, zero_div, Valuation.map_zero]
      exact zero_le
  have hle : w559789.pp D S.w579066 u 1 3 ≤ w559789.f670928 D S.w579066 u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w559789.pp D S.w579066 u c.1 c.2) (Finset.mem_univ (1, 3))
  rw [w557110 D S.w579066 u _ hnA w595136] at hle
  refine le_antisymm ?_ hle
  unfold w559789.f670928
  refine Finset.sup_le fun c _ => ?_
  show w559789.pp D S.w579066 u c.1 c.2 ≤ _
  rw [w557110 D S.w579066 u _ hnA w595136]
  refine pow_le_pow_left' ?_ 7
  rw [← div_div_div_cancel_right₀ (hu.ne 3) (u c.1) (u c.2),
    w631046 D (div_ne_zero (hu.ne _) (hu.ne 3)) (div_ne_zero (hu.ne _) (hu.ne 3)),
    sub_eq_add_neg]
  exact (Valuation.map_add _ _ _).trans (max_le (hb _) (by rw [Valuation.map_neg]; exact hb _))

namespace w370480

theorem w230607 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : w553964 x ≤ w553964 y := by
  rcases (w584722 hx hy).mp h with h' | ⟨h', _⟩
  · exact h'.le
  · exact h'.le

theorem w871737 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {τ : F} (hu : w559789.w897359 D u)
    (w595136 : ∀ i, S.w579066 (u i) = n746359 S.w579066 u) (w070265 : ∀ d i, S.w d (u i) = S.w d (u 3))
    (hτ : w224903 u S τ) (d : S.Dir) (w713276 : w559789.f670928 D (S.w d) u ≠ 0) :
    w553964 (w559789.f670928 D (S.w d) u) ≤ 7 * w553964 (S.w579066 (v407895 D (u 1 / u 3))) := by
  have w193092 : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hnA : n746359 S.w579066 u ≠ 0 := by rw [← w595136 3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c : Fin 4 × Fin 4 => w559789.pp D (S.w d) u c.1 c.2)
  have he : w559789.f670928 D (S.w d) u = S.w d (v407895 D (u c.1 / u c.2)) ^ 7 := by
    rw [← w557110 D (S.w d) u _ w193092 (w070265 d)]; exact hc
  have hom : v407895 D (u c.1 / u c.2) ≠ 0 := by
    intro h; rw [he, h, Valuation.map_zero, zero_pow (by norm_num)] at w713276; exact w713276 rfl
  have hw0 : S.w579066 (v407895 D (u c.1 / u c.2)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hom
  have ha0 : S.w579066 (v407895 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have hle : S.w579066 (v407895 D (u c.1 / u c.2)) ^ 7 ≤ S.w579066 (v407895 D (u 1 / u 3)) ^ 7 := by
    rw [← w557110 D S.w579066 u _ hnA w595136, ← w123519 hu w595136 hτ]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w559789.pp D S.w579066 u c.1 c.2)
      (Finset.mem_univ c)
  have h7 := w230607 (pow_ne_zero 7 hw0) (pow_ne_zero 7 ha0) hle
  rw [(w900027 hw0 7).1, (w900027 ha0 7).1] at h7
  rw [he, (w900027 ((Valuation.ne_zero_iff _).mpr hom) 7).1, S.size d]
  exact_mod_cast h7

theorem w779268 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) {τ : F} (hτ : w224903 u S τ) (d : S.Dir)
    (hd : o153732 D (S.w d) (w694462 2 u) < f670928 D (S.w d) u) :
    S.w d (τ + 1) < 1 ∧
      S.w d (v407895 D (u 2 / u 1)) = S.w d (τ + 1) ^ 2 * S.w d (v407895 D (u 1 / u 3)) := by
  obtain ⟨w595136, w070265⟩ := w322337 S hS.2.2.2.2.2.2.2
  have hu : w559789.w897359 D u := hS.2.1
  have w193092 : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have w501310 : S.w579066 ((τ - 1) - (τ + 1)) < S.w579066 (τ + 1) := by
    rw [hτ.2.2.2, show (τ - 1) - (τ + 1) = -(2 : F) by ring, Valuation.map_neg]
    have := S.small
    simpa using this
  have w770460 : S.w d (τ - 1) = S.w d (τ + 1) := w379726 S w501310 d
  have hom : v407895 D (u 2 / u 1) =
      (τ + 1) * (τ - 1) * v407895 D (u 1 / u 3) + (v407895 D (u 2 / u 3) - τ ^ 2 * v407895 D (u 1 / u 3)) := by
    rw [← div_div_div_cancel_right₀ (hu.ne 3) (u 2) (u 1),
      w631046 D (div_ne_zero (hu.ne 2) (hu.ne 3)) (div_ne_zero (hu.ne 1) (hu.ne 3))]
    ring
  have hE : S.w d (v407895 D (u 2 / u 3) - τ ^ 2 * v407895 D (u 1 / u 3)) <
      S.w d ((τ + 1) * (τ - 1) * v407895 D (u 1 / u 3)) := by
    have h0 : S.w579066 (v407895 D (u 2 / u 3) - τ ^ 2 * v407895 D (u 1 / u 3)) <
        S.w579066 ((τ + 1) * (τ - 1) * v407895 D (u 1 / u 3)) := by
      rw [map_mul, map_mul, Valuation.map_eq_of_sub_lt _ w501310, hτ.2.2.2, one_mul, one_mul]
      exact hτ.2.1
    exact w203813 S h0 d
  have w114966 : S.w d (v407895 D (u 2 / u 1)) = S.w d (τ + 1) ^ 2 * S.w d (v407895 D (u 1 / u 3)) := by
    rw [hom, Valuation.map_add_eq_of_lt_left _ hE, map_mul, map_mul, w770460, sq]
  refine ⟨?_, w114966⟩
  by_contra hlt
  rw [not_lt] at hlt
  have hτ1 : S.w d (τ + 1) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hlt)
  have ha : S.w d (v407895 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have w216540 : w553964 (S.w d (τ + 1)) = 0 := by rw [S.size, hτ.2.2.2]; exact w041571.1
  have w068834 : w875373 (S.w d (τ + 1)) ≤ 0 := by
    have := w005468 one_ne_zero hτ1 (by rw [w216540, w041571.1]) hlt
    rwa [w041571.2] at this
  have w512912 : w875373 (S.w d (τ + 1)) ≤ min 0 (w875373 (S.w d τ)) := by
    refine le_min w068834 ?_
    by_cases hneg : w875373 (S.w d τ) < 0
    · have w551961 : S.w d τ ≠ 0 := by intro h; rw [h] at hneg; simp [w875373] at hneg
      have hgt : S.w d 1 < S.w d τ :=   by
        rw [Valuation.map_one]
        refine lt_of_not_ge fun hle     => ?_
        rcases (w584722 w551961         one_ne_zero).mp hle with h | ⟨_, h'⟩
        · rw [S.size, hτ.2.2.1, w041571.1] at h; exact lt_irrefl _ h
        · rw [w041571.2] at h';         omega
      exact (congrArg w875373 (Valuation.map_add_eq_of_lt_left _ hgt)).le
    · rw [not_lt] at hneg; exact w068834.trans hneg
  have w966046 : S.w d (τ + 1) ^ 2 * S.w d (v407895 D (u 1 / u 3)) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hτ1) ha
  have hnn : (S.w d (τ + 1) ^ 2 * S.w d (v407895 D (u 1 / u 3))) ^ 7 ≤
      w559789.o153732 D (S.w d) (w694462 2 u) := by
    refine le_trans ?_ (le_max_right _ _)
    rw [w557110 D (S.w d) (w694462 2 u) (S.w d (u 3)) w193092 (fun i => w070265 d _), ← w114966]
    exact le_of_eq (by simp [w694462, Equiv.swap_apply_def])
  have w713276 : w559789.f670928 D (S.w d) u ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hd)
  have w538757 := w871737 hu w595136 w070265 hτ d w713276
  have w878163 := w058443 hS hτ d
  obtain ⟨hm1, w304552⟩ := w295332 (pow_ne_zero 2 hτ1) ha
  obtain ⟨w094685, w423175⟩ := w900027 hτ1 2
  obtain ⟨hp1, hp2⟩ := w900027 w966046 7
  have hla : w553964 (S.w d (v407895 D (u 1 / u 3))) = w553964 (S.w579066 (v407895 D (u 1 / u 3))) := S.size d _
  have hep : w559789.f670928 D (S.w d) u ≤ (S.w d (τ + 1) ^ 2 * S.w d (v407895 D (u 1 / u 3))) ^ 7 := by
    rw [w584722 w713276 (pow_ne_zero 7 w966046), hp1, hp2, hm1, w304552, w094685, w423175, w216540]
    push_cast at w538757 w878163 ⊢
    rcases lt_or_eq_of_le w538757 with h | h
    · left; linarith
    · right; constructor
      · linarith
      · rw [w878163]; nlinarith [w512912]
  exact absurd (lt_of_lt_of_le hd (hep.trans hnn)) (lt_irrefl _)

theorem w306255 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0) (w767044 : h ≠ 0) :
    symbol D δ (g * g') h - symbol D δ g h - symbol D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * v407895 D h := by
  unfold symbol v407895
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem w487205 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {h : F} (w767044 : h ≠ 0) :
    symbol D δ (-1) h = -δ (-1) * v407895 D h := by
  unfold symbol v407895
  rw [map_neg, Derivation.map_one_eq_zero]
  field_simp
  ring

theorem w631738 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : v090508 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 := hA.mul 0 0
  have h1 := hA.mul 1 1
  have hs := hA.add 1 (-1)
  simp only [Nat.cast_ofNat, mul_zero, zero_mul, sub_zero, Valuation.map_zero,
    Valuation.map_one, mul_one, one_mul, add_neg_cancel, Valuation.map_neg, max_self] at h0 h1 hs
  have w579870 : δ 0 = 0 := by simpa using h0
  rw [w579870, zero_sub] at hs
  have w860464 : w (δ 1) ≤ w 2 := by
    have e : δ 1 = -(δ 1 - δ 1 - δ 1) := by ring
    rw [e, Valuation.map_neg]; exact h1
  have e : δ (-1) = -(-δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ w860464)
  rw [Valuation.map_neg]; exact hs

theorem w526587 {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0)
    (a x : F) (ha : w a ≤ w 2) : w (a * x / 2) ≤ w x := by
  have ht : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  rw [map_div₀, map_mul, div_le_iff₀ (zero_lt_iff.mpr ht), mul_comm (w x)]
  gcongr

theorem w489865 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : v090508 2 w δ) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (w767044 : h ≠ 0) :
    w (w403562 D δ (g * g') h - w403562 D δ g h - w403562 D δ g' h) ≤ w (v407895 D h) ∧
      w (w403562 D δ (-1) h) ≤ w (v407895 D h) := by
  by_cases h2 : (2 : F) = 0
  · simp [w403562, h2]
  have e1 : w403562 D δ (g * g') h - w403562 D δ g h - w403562 D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * v407895 D h / 2 := by
    rw [← w306255 D δ hg hg' w767044]; unfold w403562; ring
  have e2 : w403562 D δ (-1) h = -δ (-1) * v407895 D h / 2 := by
    unfold w403562; rw [w487205 D δ w767044]
  rw [e1, e2]
  refine ⟨w526587 w h2 _ _ ?_, w526587 w h2 _ _ ?_⟩
  · have hm := hA.mul g g'
    rw [Nat.cast_ofNat] at hm
    have hgg : w (g * g') ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero hg hg')
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.mpr hgg), map_mul w g g']
    exact hm
  · rw [Valuation.map_neg]; exact w631738 w δ hA

theorem w905788 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (w767044 : h ≠ 0) :
    S.w579066 (w403562 D (S.δ d) g h - w403562 D S.δ0 g h) ≤ max (S.w579066 (v407895 D g)) (S.w579066 (v407895 D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have w957186 : ((2 : ℕ) : F) = 2 := by norm_num
  simp only [w957186] at hφ
  have hsym : symbol D (S.δ d) g h - symbol D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / g * v407895 D h - (S.δ d h - S.δ0 h - φ * D h) / h * v407895 D g := by
    simp only [symbol, v407895]
    field_simp
    ring
  have w036682 : w403562 D (S.δ d) g h - w403562 D S.δ0 g h =
      ((S.δ d g - S.δ0 g - φ * D g) / g * v407895 D h -
        (S.δ d h - S.δ0 h - φ * D h) / h * v407895 D g) / 2 := by
    simp only [w403562]
    rw [← sub_div, hsym]
  rw [w036682]
  by_cases h2 : (2 : F) = 0
  · rw [h2, div_zero, Valuation.map_zero]
    exact zero_le
  have w503105 : S.w579066 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hq : ∀ x : F, x ≠ 0 → S.w579066 ((S.δ d x - S.δ0 x - φ * D x) / x) ≤ S.w579066 2 := by
    intro x hx
    have hwx : S.w579066 x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.2 hwx)]
    exact hφ x
  rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.2 w503105)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_right _ _) (hq g hg)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_left _ _) (hq h w767044)

theorem w669856 {x y : Γ} (h : x ^ 7 ≤ y ^ 7) : x ≤ y :=
  le_of_pow_le_pow_left₀ (by norm_num) zero_le h

theorem w298370 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {s : F} (hs : s ^ 2 = 1) (x : F) : v407895 D (s * x) = v407895 D x := by
  have h : (s - 1) * (s + 1) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp h with h | h
  · rw [sub_eq_zero.mp h, one_mul]
  · rw [eq_neg_of_add_eq_zero_left h]
    unfold v407895
    rw [neg_one_mul, map_neg, neg_div_neg_eq]

theorem w936602 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : w403562 D δ g h = -w403562 D δ h g := by
  simp only [w403562, symbol]
  ring

theorem w062533 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : w403562 D δ g g = 0 := by
  simp only [w403562, symbol, sub_self, zero_div]

theorem w664976 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : v090508 2 w δ) {h : F}
    (w767044 : h ≠ 0) : w (w403562 D δ 1 h) ≤ w (v407895 D h) := by
  have e := (w489865 D w δ hA one_ne_zero one_ne_zero w767044).1
  rwa [one_mul, show w403562 D δ 1 h - w403562 D δ 1 h - w403562 D δ 1 h = -w403562 D δ 1 h by ring,
    Valuation.map_neg] at e

theorem w795182 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : v090508 2 w δ) {g g' h : F}
    (hg : g ≠ 0) (hg' : g' ≠ 0) (w767044 : h ≠ 0) {A : Γ} (hom : w (v407895 D h) ≤ A)
    (h1 : w (w403562 D δ g h) ≤ A) (h2 : w (w403562 D δ g' h) ≤ A) : w (w403562 D δ (g * g') h) ≤ A := by
  have e := (w489865 D w δ hA hg hg' w767044).1
  rw [show w403562 D δ (g * g') h =
      (w403562 D δ (g * g') h - w403562 D δ g h - w403562 D δ g' h) + w403562 D δ g h + w403562 D δ g' h by ring]
  exact (Valuation.map_add _ _ _).trans
    (max_le ((Valuation.map_add _ _ _).trans (max_le (e.trans hom) h1)) h2)

theorem w041852 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : v090508 2 w δ) {g h : F}
    (hg : g ≠ 0) (w767044 : h ≠ 0) {A : Γ} (hom : w (v407895 D h) ≤ A) (h1 : w (w403562 D δ g h) ≤ A) :
    w (w403562 D δ g⁻¹ h) ≤ A := by
  have e := (w489865 D w δ hA hg (inv_ne_zero hg) w767044).1
  rw [mul_inv_cancel₀ hg] at e
  have e1 := w664976 D w δ hA w767044
  rw [show w403562 D δ g⁻¹ h =
      w403562 D δ 1 h - (w403562 D δ 1 h - w403562 D δ g h - w403562 D δ g⁻¹ h) - w403562 D δ g h by ring]
  exact (Valuation.map_sub _ _ _).trans
    (max_le ((Valuation.map_sub _ _ _).trans (max_le (e1.trans hom) (e.trans hom))) h1)

theorem w834181 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : v090508 2 w δ) {s h : F}
    (hs : s ^ 2 = 1) (w767044 : h ≠ 0) : w (w403562 D δ s h) ≤ w (v407895 D h) := by
  have h' : (s - 1) * (s + 1) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp h' with h' | h'
  · rw [sub_eq_zero.mp h']
    exact w664976 D w δ hA w767044
  · rw [eq_neg_of_add_eq_zero_left h']
    exact (w489865 D w δ hA one_ne_zero one_ne_zero w767044).2

theorem w519095 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : v090508 2 w δ) {s a b h : F}
    (hs : s ^ 2 = 1) (ha : a ≠ 0) (hb : b ≠ 0) (w767044 : h ≠ 0) {A : Γ} (hom : w (v407895 D h) ≤ A)
    (h1 : w (w403562 D δ a h) ≤ A) (h2 : w (w403562 D δ b h) ≤ A) : w (w403562 D δ (s * (a / b)) h) ≤ A := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  rw [div_eq_mul_inv]
  refine w795182 D w δ hA hs0 (mul_ne_zero ha (inv_ne_zero hb)) w767044 hom
    ((w834181 D w δ hA hs w767044).trans hom) ?_
  exact w795182 D w δ hA ha (inv_ne_zero hb) w767044 hom h1
    (w041852 D w δ hA hb w767044 hom h2)

theorem w245204 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (c : Γ) (hc : c ≠ 0)
    (h : ∀ i, w (v i) = c) : w559789.w648164 D w δ v = w (w403562 D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 := by
  unfold w559789.w648164
  rw [w343468 w v c h, map_mul, map_pow, map_prod]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 4 hc)

theorem w456358 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) {τ : F} (hτ : w224903 u S τ)
    (w513829 : w114185 D S.w579066 S.δ0 u ≤ f670928 D S.w579066 u) :
    (∀ i j, S.w579066 (v407895 D (u i / u j)) ≤ S.w579066 (v407895 D (u 1 / u 3))) ∧
      ∀ s t : F, s ^ 2 = 1 → t ^ 2 = 1 → ∀ i j k l,
        S.w579066 (w403562 D S.δ0 (s * (u i / u j)) (t * (u k / u l))) ≤ S.w579066 (v407895 D (u 1 / u 3)) ∧
          ∀ d, S.w579066 (w403562 D (S.δ d) (s * (u i / u j)) (t * (u k / u l))) ≤
            S.w579066 (v407895 D (u 1 / u 3)) := by
  have hu : w559789.w897359 D u := hS.2.1
  obtain ⟨w595136, -⟩ := w322337 S hS.2.2.2.2.2.2.2
  have hnA : n746359 S.w579066 u ≠ 0 := by rw [← w595136 3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hep := w123519 hu w595136 hτ
  have hom : ∀ i j, S.w579066 (v407895 D (u i / u j)) ≤ S.w579066 (v407895 D (u 1 / u 3)) := by
    intro i j
    have hle : w559789.pp D S.w579066 u i j ≤ w559789.f670928 D S.w579066 u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w559789.pp D S.w579066 u c.1 c.2)
        (Finset.mem_univ (i, j))
    rw [w557110 D S.w579066 u _ hnA w595136, hep] at hle
    exact w669856 hle
  have hk : ∀ k : Fin 4, S.w579066 (w403562 D S.δ0 ((u ∘ Equiv.swap 0 k) 1 / (u ∘ Equiv.swap 0 k) 3)
      ((u ∘ Equiv.swap 0 k) 2 / (u ∘ Equiv.swap 0 k) 3)) ≤ S.w579066 (v407895 D (u 1 / u 3)) := by
    intro k
    have h1 : w559789.w648164 D S.w579066 S.δ0 (u ∘ Equiv.swap 0 k) ≤ w114185 D S.w579066 S.δ0 u :=
      Finset.le_sup (f := fun k : Fin 4 => w559789.w648164 D S.w579066 S.δ0 (u ∘ Equiv.swap 0 k))
        (Finset.mem_univ k)
    rw [w245204 D S.w579066 S.δ0 (u ∘ Equiv.swap 0 k) _ hnA (fun i => w595136 _)] at h1
    exact w669856 ((h1.trans w513829).trans_eq hep)
  have w575353 : S.w579066 (w403562 D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ S.w579066 (v407895 D (u 1 / u 3)) := by
    simpa using hk 0
  have r1 : S.w579066 (w403562 D S.δ0 (u 0 / u 3) (u 2 / u 3)) ≤ S.w579066 (v407895 D (u 1 / u 3)) := by
    simpa [Equiv.swap_apply_of_ne_of_ne] using hk 1
  have r2 : S.w579066 (w403562 D S.δ0 (u 1 / u 3) (u 0 / u 3)) ≤ S.w579066 (v407895 D (u 1 / u 3)) := by
    simpa [Equiv.swap_apply_of_ne_of_ne] using hk 2
  have hr : ∀ a, u a / u 3 ≠ 0 := fun a => div_ne_zero (hu.ne a) (hu.ne 3)
  have w169351 : ∀ g h : F, S.w579066 (w403562 D S.δ0 g h) = S.w579066 (w403562 D S.δ0 h g) := fun g h => by
    rw [w936602, Valuation.map_neg]
  have base : ∀ a b : Fin 4, S.w579066 (w403562 D S.δ0 (u a / u 3) (u b / u 3)) ≤
      S.w579066 (v407895 D (u 1 / u 3)) := by
    have w572075 : u 3 / u 3 = 1 := div_self (hu.ne 3)
    have zero : ∀ g, S.w579066 (w403562 D S.δ0 g g) ≤ S.w579066 (v407895 D (u 1 / u 3)) := fun g => by
      rw [w062533, Valuation.map_zero]; exact zero_le
    have one : ∀ b, S.w579066 (w403562 D S.δ0 (u 3 / u 3) (u b / u 3)) ≤ S.w579066 (v407895 D (u 1 / u 3)) :=
      fun b => by
        rw [w572075]; exact (w664976 D S.w579066 S.δ0 S.w121116 (hr b)).trans (hom b 3)
    have one' : ∀ a, S.w579066 (w403562 D S.δ0 (u a / u 3) (u 3 / u 3)) ≤ S.w579066 (v407895 D (u 1 / u 3)) :=
      fun a => (w169351 _ _).trans_le (one a)
    intro a b
    match a, b with
    | 0, 0 => exact zero _
    | 0, 1 => exact (w169351 _ _).trans_le r2
    | 0, 2 => exact r1
    | 0, 3 => exact one' _
    | 1, 0 => exact r2
    | 1, 1 => exact zero _
    | 1, 2 => exact w575353
    | 1, 3 => exact one' _
    | 2, 0 => exact (w169351 _ _).trans_le r1
    | 2, 1 => exact (w169351 _ _).trans_le w575353
    | 2, 2 => exact zero _
    | 2, 3 => exact one' _
    | 3, 0 => exact one _
    | 3, 1 => exact one _
    | 3, 2 => exact one _
    | 3, 3 => exact zero _
  have gen : ∀ s t : F, s ^ 2 = 1 → t ^ 2 = 1 → ∀ i j k l,
      S.w579066 (w403562 D S.δ0 (s * (u i / u j)) (t * (u k / u l))) ≤ S.w579066 (v407895 D (u 1 / u 3)) := by
    intro s t hs ht i j k l
    have q : ∀ a b, u a / u b = (u a / u 3) / (u b / u 3) := fun a b =>
      (div_div_div_cancel_right₀ (hu.ne 3) _ _).symm
    have w846707 : t ≠ 0 := by rintro rfl; norm_num at ht
    have hh : t * (u k / u l) ≠ 0 := mul_ne_zero w846707 (div_ne_zero (hu.ne k) (hu.ne l))
    have w142655 : S.w579066 (v407895 D (t * (u k / u l))) ≤ S.w579066 (v407895 D (u 1 / u 3)) := by
      rw [w298370 D ht]; exact hom k l
    have w204339 : ∀ a, S.w579066 (w403562 D S.δ0 (u a / u 3) (t * (u k / u l))) ≤
        S.w579066 (v407895 D (u 1 / u 3)) := by
      intro a
      rw [w169351, q k l]
      exact w519095 D S.w579066 S.δ0 S.w121116 ht (hr k) (hr l) (hr a) (hom a 3)
        (base k a) (base l a)
    rw [q i j]
    exact w519095 D S.w579066 S.δ0 S.w121116 hs (hr i) (hr j) hh w142655 (w204339 i) (w204339 j)
  refine ⟨hom, fun s t hs ht i j k l => ⟨gen s t hs ht i j k l, fun d => ?_⟩⟩
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have w846707 : t ≠ 0 := by rintro rfl; norm_num at ht
  have hC := w905788 S d (mul_ne_zero hs0 (div_ne_zero (hu.ne i) (hu.ne j)))
    (mul_ne_zero w846707 (div_ne_zero (hu.ne k) (hu.ne l)))
  rw [w298370 D hs, w298370 D ht] at hC
  rw [show w403562 D (S.δ d) (s * (u i / u j)) (t * (u k / u l)) =
      (w403562 D (S.δ d) (s * (u i / u j)) (t * (u k / u l)) -
        w403562 D S.δ0 (s * (u i / u j)) (t * (u k / u l))) +
        w403562 D S.δ0 (s * (u i / u j)) (t * (u k / u l)) by ring]
  exact (Valuation.map_add _ _ _).trans
    (max_le (hC.trans (max_le (hom i j) (hom k l))) (gen s t hs ht i j k l))

theorem w397881 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) {τ : F} (hτ : w224903 u S τ)
    (w513829 : w114185 D S.w579066 S.δ0 u ≤ f670928 D S.w579066 u) (d : S.Dir) :
    S.w579066 (v674267 D (S.δ d) (q d) u) < S.w579066 (v407895 D (u 1 / u 3)) ^ 2 := by
  have hu : w559789.w897359 D u := hS.2.1
  have w595136 := (w322337 S hS.2.2.2.2.2.2.2).1
  have hep := w123519 (S := S) hu w595136 hτ
  have ha0 : S.w579066 (v407895 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have h0 : S.w579066 (v674267 D S.δ0 q0 u) < S.w579066 (v407895 D (u 1 / u 3)) ^ 2 := by
    have hA := w617096 hS
    rw [max_eq_left w513829, hep, ← pow_mul, mul_comm 7 2, pow_mul] at hA
    exact lt_of_pow_lt_pow_left' 7 hA
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have hh' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) (hu.ne 3)
  have hU := hS.1.1.2.2.2 K F D u hu S q0 q hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 d _ _ hg hh'
  obtain ⟨hD1, w750152⟩ := w456358 hS hτ w513829
  have hneg : ∀ x : F, -x = (-1) * x := fun x => by ring
  have hom : ∀ x : F, v407895 D (-x) = v407895 D x := by
    intro x; unfold v407895; rw [map_neg, neg_div_neg_eq]
  have hs : size D S.w579066 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ≤ S.w579066 (v407895 D (u 1 / u 3)) := by
    unfold size
    refine max_le ?_ (max_le ?_ ?_)
    · rw [neg_div (u 3) (u 1), neg_div (u 3) (u 2), hneg (u 1 / u 3), hneg (u 2 / u 3)]
      exact (w750152 (-1) (-1) (by norm_num) (by norm_num) 1 3 2 3).1
    · rw [neg_div, hom]
    · rw [neg_div, hom]; exact hD1 2 3
  have h2 : S.w579066 2 < 1 := by have := S.small; simpa using this
  have hpos : 0 < S.w579066 (v407895 D (u 1 / u 3)) ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 ha0)
  have hdiff : S.w579066 (v674267 D (S.δ d) (q d) u - v674267 D S.δ0 q0 u) < S.w579066 (v407895 D (u 1 / u 3)) ^ 2 := by
    refine lt_of_le_of_lt hU ?_
    calc S.w579066 2 * size D S.w579066 S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2
        ≤ S.w579066 2 * S.w579066 (v407895 D (u 1 / u 3)) ^ 2 := mul_le_mul_right (pow_le_pow_left' hs 2) _
      _ < 1 * S.w579066 (v407895 D (u 1 / u 3)) ^ 2 := mul_lt_mul_of_pos_right h2 hpos
      _ = S.w579066 (v407895 D (u 1 / u 3)) ^ 2 := one_mul _
  calc S.w579066 (v674267 D (S.δ d) (q d) u)
      = S.w579066 ((v674267 D (S.δ d) (q d) u - v674267 D S.δ0 q0 u) + v674267 D S.δ0 q0 u) := by rw [sub_add_cancel]
    _ ≤ max (S.w579066 (v674267 D (S.δ d) (q d) u - v674267 D S.δ0 q0 u)) (S.w579066 (v674267 D S.δ0 q0 u)) :=
        Valuation.map_add _ _ _
    _ < S.w579066 (v407895 D (u 1 / u 3)) ^ 2 := max_lt hdiff h0

theorem w510819 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) {a : Γ} (ha : a ≠ 0) {z m : F}
    (hz : S.w d z ≤ S.w d 2 * S.w d m ^ 2) (hm : S.w579066 m ≤ a) : S.w579066 z < a ^ 2 := by
  by_cases w333658 : z = 0
  · subst w333658; rw [Valuation.map_zero]; exact zero_lt_iff.mpr (pow_ne_zero 2 ha)
  have hwz : S.w d z ≠ 0 := (Valuation.ne_zero_iff _).mpr w333658
  have hR : S.w d 2 * S.w d m ^ 2 ≠ 0 := fun h => hwz (le_antisymm (h ▸ hz) zero_le)
  have h2 : S.w d 2 ≠ 0 := left_ne_zero_of_mul hR
  have hm0 : S.w d m ≠ 0 := fun h => hR (by rw [h]; simp)
  have hmm : m ≠ 0 := fun h => hm0 (by rw [h, Valuation.map_zero])
  have w739633 : (2 : F) ≠ 0 := fun h => h2 (by rw [h, Valuation.map_zero])
  have w815794 : S.w579066 m ≠ 0 := (Valuation.ne_zero_iff _).mpr hmm
  have w239942 : w553964 (S.w d z) ≤ w553964 (S.w d 2 * S.w d m ^ 2) := by
    rcases (w584722 hwz hR).mp hz with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  have hmul := w295332 h2 (pow_ne_zero 2 hm0)
  have w462571 := w900027 hm0 2
  have hs : S.w579066 (2 : F) < 1 := by simpa using S.small
  have w694981 : w553964 (S.w579066 2) < 0 := by
    have := w162585 ((Valuation.ne_zero_iff _).mpr w739633) (S.w342915 2)
      (by rw [← Valuation.map_one S.w579066]; exact S.w342915 1) hs
    rwa [w041571.1] at this
  have hlm : w553964 (S.w579066 m) ≤ w553964 a := by
    rcases (w584722 w815794 ha).mp hm with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  have hpa := w900027 ha 2
  apply w366372 (pow_ne_zero 2 ha)
  rw [hmul.1, w462571.1, S.size d 2, S.size d m, S.size d z] at w239942
  rw [hpa.1]
  push_cast at w239942 ⊢
  linarith

theorem w852295 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) {a M N : Γ} (hM : ∃ m, M = S.w d m ∧ S.w579066 m ≤ a)
    (hN : ∃ m, N = S.w d m ∧ S.w579066 m ≤ a) : ∃ m, max M N = S.w d m ∧ S.w579066 m ≤ a := by
  rcases max_choice M N with e | e <;> rw [e]
  · exact hM
  · exact hN

theorem w428232 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) {a : Γ} {g h : F} (hj : S.w579066 (w403562 D (S.δ d) g h) ≤ a)
    (hg : S.w579066 (v407895 D g) ≤ a) (w767044 : S.w579066 (v407895 D h) ≤ a) :
    ∃ m, size D (S.w d) (S.δ d) g h = S.w d m ∧ S.w579066 m ≤ a :=
  w852295 S d ⟨_, rfl, hj⟩ (w852295 S d ⟨_, rfl, hg⟩ ⟨_, rfl, w767044⟩)

theorem w615950 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : v489398 D δ q g h = v489398 D δ q h g := by
  simp only [v489398, w403562, symbol]
  ring

theorem w843456 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : v407895 D (-g) = v407895 D g := by
  unfold v407895
  rw [map_neg, neg_div_neg_eq]

theorem w949144 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) {τ : F} (hτ : w224903 u S τ)
    (w513829 : w114185 D S.w579066 S.δ0 u ≤ f670928 D S.w579066 u) (d : S.Dir) :
    S.w579066 (v674267 D (S.δ d) (q d) (w694462 2 u) + v674267 D (S.δ d) (q d) u) <
      S.w579066 (v407895 D (u 1 / u 3)) ^ 2 := by
  have hu : w559789.w897359 D u := hS.2.1
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have w682118 : S.w d 2 < 1 := by
    have h : S.w579066 (2 : F) < S.w579066 1 := by rw [Valuation.map_one]; simpa using S.small
    simpa using w203813 S h d
  have w769049 := hS.1.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) w682118 (S.ap d) (hS.2.2.2.2.1 d)
  have w227209 := w456358 hS hτ w513829
  have ha : S.w579066 (v407895 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have hR : ∀ z z' : F, (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z = s * (u i / u j)) →
      (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z' = s * (u i / u j)) →
      z ≠ 0 ∧ S.w579066 (v407895 D z) ≤ S.w579066 (v407895 D (u 1 / u 3)) ∧
        S.w579066 (w403562 D (S.δ d) z z') ≤ S.w579066 (v407895 D (u 1 / u 3)) := by
    rintro z z' ⟨s, i, j, hs, rfl⟩ ⟨t, k, l, ht, rfl⟩
    have w344415 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have w342257 : t ^ 2 = 1 := by rcases ht with rfl | rfl <;> norm_num
    refine ⟨?_, ?_, ((w227209.2 s t w344415 w342257 i j k l).2 d)⟩
    · refine mul_ne_zero ?_ (div_ne_zero (hu.ne i) (hu.ne j))
      rcases hs with rfl | rfl <;> norm_num
    · rcases hs with rfl | rfl
      · rw [one_mul]; exact w227209.1 i j
      · rw [neg_one_mul, w843456]; exact w227209.1 i j
  have w240261 : ∀ z z' : F, (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z = s * (u i / u j)) →
      (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z' = s * (u i / u j)) →
      ∃ m, size D (S.w d) (S.δ d) z z' = S.w d m ∧ S.w579066 m ≤ S.w579066 (v407895 D (u 1 / u 3)) :=
    fun z z' hz hz' => w428232 S d (hR z z' hz hz').2.2 (hR z z' hz hz').2.1
      (hR z' z hz' hz).2.1
  have Rx : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -u 1 / u 3 = s * (u i / u j) :=
    ⟨-1, 1, 3, Or.inr rfl, by ring⟩
  have w542467 : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -u 2 / u 3 = s * (u i / u j) :=
    ⟨-1, 2, 3, Or.inr rfl, by ring⟩
  have w682062 : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -u 3 / u 1 = s * (u i / u j) :=
    ⟨-1, 3, 1, Or.inr rfl, by ring⟩
  have w223642 : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -(-u 3 / u 1) = s * (u i / u j) :=
    ⟨1, 3, 1, Or.inl rfl, by ring⟩
  have w392597 : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ (-1 : F) = s * (u i / u j) :=
    ⟨-1, 1, 1, Or.inr rfl, by rw [div_self h1]; ring⟩
  obtain ⟨x, hx⟩ : ∃ x : F, x = -u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : F, y = -u 2 / u 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : F, g = -u 3 / u 1 := ⟨_, rfl⟩
  rw [← hx] at Rx
  rw [← hy] at w542467
  rw [← hg] at w682062 w223642
  have hx0 := (hR x x Rx Rx).1
  have hy0 := (hR y y w542467 w542467).1
  have hg0 := (hR g g w682062 w682062).1
  have w844703 := (hR _ _ w223642 w223642).1
  have hm0 := (hR _ _ w392597 w392597).1
  have hxg : x * g = (-1) * (-1) := by rw [hx, hg]; field_simp
  set Q := q d with hQ
  set δ := S.δ d with hδ
  have w407511 : v674267 D δ Q (w694462 2 u) = v489398 D δ Q (y * -g) g := by
    rw [w615950]
    show v489398 D δ Q (-u 3 / u 1) (-u 2 / u 1) = _
    congr 1
    · exact hg.symm
    · rw [hy, hg]; field_simp
  have w215507 : v674267 D δ Q u = v489398 D δ Q x y := by rw [hx, hy]; rfl
  have s1 : v489398 D δ Q ((-1) * g) g = v489398 D δ Q (-g) g := by rw [neg_one_mul]
  have s2 : v489398 D δ Q (x * g) y = v489398 D δ Q ((-1) * (-1)) y := by rw [hxg]
  have w886459 : v489398 D δ Q y g = v489398 D δ Q g y := w615950 D δ Q y g
  have key : v674267 D δ Q (w694462 2 u) + v674267 D δ Q u =
      (v489398 D δ Q (y * -g) g - v489398 D δ Q y g - v489398 D δ Q (-g) g) +
      (v489398 D δ Q ((-1) * g) g - v489398 D δ Q (-1) g - v489398 D δ Q g g) +
      (v489398 D δ Q (-1) g - v407895 D g ^ 2) + (v489398 D δ Q g g - v407895 D g ^ 2) +
      -(v489398 D δ Q (x * g) y - v489398 D δ Q x y - v489398 D δ Q g y) +
      (v489398 D δ Q ((-1) * (-1)) y - v489398 D δ Q (-1) y - v489398 D δ Q (-1) y) +
      (v489398 D δ Q (-1) y - v407895 D y ^ 2) + (v489398 D δ Q (-1) y - v407895 D y ^ 2) +
      2 * v407895 D g ^ 2 + 2 * v407895 D y ^ 2 := by
    linear_combination w407511 + w215507 + w886459 - s1 + s2
  rw [key]
  have tr := fun {z m : F} (hz : S.w d z ≤ S.w d 2 * S.w d m ^ 2)
    (hm : S.w579066 m ≤ S.w579066 (v407895 D (u 1 / u 3))) => w510819 S d ha hz hm
  have w461754 : ∀ {z : F} {M : Γ}, S.w d z ≤ S.w d 2 * M ^ 2 →
      (∃ m, M = S.w d m ∧ S.w579066 m ≤ S.w579066 (v407895 D (u 1 / u 3))) →
      S.w579066 z < S.w579066 (v407895 D (u 1 / u 3)) ^ 2 := by
    rintro z M hz ⟨m, rfl, hm⟩
    exact tr hz hm
  have w098041 : ∀ z : F, S.w579066 (v407895 D z) ≤ S.w579066 (v407895 D (u 1 / u 3)) →
      S.w579066 (2 * v407895 D z ^ 2) < S.w579066 (v407895 D (u 1 / u 3)) ^ 2 := by
    intro z hz
    exact tr (by rw [map_mul, map_pow]) hz
  have w330596 := (hR g g w682062 w682062).2.1
  have w388757 := (hR y y w542467 w542467).2.1
  have w926895 := w461754 (w769049 y g (-g) hy0 hg0 w844703).1
    (w852295 S d (w240261 y g w542467 w682062) (w240261 _ g w223642 w682062))
  have E2 := w461754 (w769049 (-1) g g hm0 hg0 hg0).1
    (w852295 S d (w240261 _ g w392597 w682062) (w240261 g g w682062 w682062))
  have w209888 := tr (w769049 g g g hg0 hg0 hg0).2.1 w330596
  have w608183 := tr (w769049 g g g hg0 hg0 hg0).2.2.1 w330596
  have w248003 := w461754 (w769049 x y g hx0 hy0 hg0).1
    (w852295 S d (w240261 x y Rx w542467) (w240261 g y w682062 w542467))
  rw [← Valuation.map_neg] at w248003
  have E6 := w461754 (w769049 (-1) y (-1) hm0 hy0 hm0).1
    (w852295 S d (w240261 _ y w392597 w542467) (w240261 _ y w392597 w542467))
  have E7 := tr (w769049 y y y hy0 hy0 hy0).2.1 w388757
  have E8 := w098041 g w330596
  have w670005 := w098041 y w388757
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ w926895 E2) w209888) w608183) w248003) E6)
    E7) E7) E8) w670005

theorem w112087 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) {g h : F} (hg : g ≠ 0) (w767044 : h ≠ 0) :
    h ^ 2 * v489398 D δ q g h =
      (h * w403562 D δ g h) ^ 2 + q g / g ^ 2 * D h ^ 2 + q h * v407895 D g ^ 2 + h * v407895 D g * D h := by
  unfold v489398
  simp only [v407895]
  field_simp

theorem w578113 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (d : S.Dir) {x y z : F} (hz : S.w579066 z = 1) (hy : y ≠ 0)
    (h : S.w579066 x < S.w579066 y) : S.w d x < S.w d y * S.w d z := by
  have w333658 : z ≠ 0 := by rintro rfl; simp at hz
  have w590547 : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  have w775185 : S.w d z ≠ 0 := (Valuation.ne_zero_iff _).mpr w333658
  by_cases hx : x = 0
  · subst hx; rw [Valuation.map_zero]; exact zero_lt_iff.mpr (mul_ne_zero w590547 w775185)
  apply w366372 (mul_ne_zero w590547 w775185)
  rw [(w295332 w590547 w775185).1, S.size d x, S.size d y, S.size d z, hz, w041571.1,
    add_zero]
  exact w162585 ((Valuation.ne_zero_iff _).mpr hx) (S.w342915 x) (S.w342915 y) h

theorem w780502 {F : Type} [Field F] (w : Valuation F Γ) {m a : F} (h2 : w 2 < 1)
    (ha : a ≠ 0) (hm : w m ≤ w a) : w (2 * m * a) < w (a ^ 2) := by
  have hwa : 0 < w a := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha)
  rw [map_mul, map_mul, map_pow, sq, mul_assoc]
  calc w 2 * (w m * w a) ≤ w 2 * (w a * w a) := by gcongr
    _ < 1 * (w a * w a) := mul_lt_mul_of_pos_right h2 (mul_pos hwa hwa)
    _ = w a * w a := one_mul _

theorem w775323 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) {τ : F} (hτ : w224903 u S τ)
    (w513829 : w114185 D S.w579066 S.δ0 u ≤ f670928 D S.w579066 u) (d : S.Dir)
    (hd : o153732 D (S.w d) (w694462 2 u) < f670928 D (S.w d) u) :
    S.w d (((u 0 + u 3) / u 1 * w403562 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) ^ 2 -
        v407895 D (u 1 / u 3) * D ((u 0 + u 3) / u 1)) <
      (S.w d (v407895 D (u 1 / u 3)) * S.w d (τ + 1)) ^ 2 := by
  have hu : w559789.w897359 D u := hS.2.1
  obtain ⟨w595136, w070265⟩ := w322337 S hS.2.2.2.2.2.2.2
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have w214862 : u 0 + u 3 ≠ 0 := hu.off 0 3 (by decide)
  obtain ⟨hτ1, w129519⟩ := w779268 hS hτ d hd
  have w995398 := hS.2.2.2.2.1 d
  have w769049 := hS.1.1.2.1
  obtain ⟨-, w227209⟩ := w456358 hS hτ w513829
  have w076856 := w397881 hS hτ w513829 d
  have hF0 := w949144 hS hτ w513829 d
  have ha0 : v407895 D (u 1 / u 3) ≠ 0 := hτ.1
  have w551961 : τ + 1 ≠ 0 := by
    intro h; have := hτ.2.2.2; rw [h, Valuation.map_zero] at this; exact zero_ne_one this
  have w416526 : S.w579066 (2 : F) < 1 := by simpa using S.small
  have w027988 : S.w d (2 : F) < 1 := by
    have := w203813 S (x := (2 : F)) (y := 1) (by rwa [Valuation.map_one]) d
    rwa [Valuation.map_one] at this
  have w055743 : (u 0 + u 3) / u 1 ≠ 0 := div_ne_zero w214862 h1
  have hnA : 0 < n746359 S.w579066 u := by
    rw [← w595136 1]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h1)
  have w499488 : S.w579066 ((u 0 + u 3) / u 1) < 1 := by
    rw [map_div₀, w595136 1, div_lt_one₀ hnA]
    exact hS.2.2.2.2.2.2.2 0 3
  have w481409 : S.w d ((u 0 + u 3) / u 1) < 1 := by
    have := w203813 S (x := (u 0 + u 3) / u 1) (y := 1) (by rwa [Valuation.map_one]) d
    rwa [Valuation.map_one] at this
  have hb1 : 1 + (u 0 + u 3) / u 1 = -u 2 / u 1 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    field_simp
    linear_combination this
  have w281255 : S.w d (1 + (u 0 + u 3) / u 1) = 1 := by
    rw [hb1, map_div₀, Valuation.map_neg, w070265 d 2, w070265 d 1,
      div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have hg0 : -u 3 / u 1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr h3) h1
  have w316762 : S.w d (-u 3 / u 1) = 1 := by
    rw [map_div₀, Valuation.map_neg, w070265 d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have w730512 : v407895 D (-u 3 / u 1) = -v407895 D (u 1 / u 3) := by
    rw [w631046 D (neg_ne_zero.mpr h3) h1, w631046 D h1 h3]
    unfold v407895
    rw [map_neg, neg_div_neg_eq]
    ring
  have w826361 : D ((u 0 + u 3) / u 1) = -(u 2 / u 1 * v407895 D (u 2 / u 1)) := by
    have e : (u 0 + u 3) / u 1 = -1 - u 2 / u 1 := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
    unfold v407895
    rw [mul_div_cancel₀ _ (div_ne_zero h2 h1)]
  have w511238 : S.w d (u 2 / u 1) = 1 := by
    rw [map_div₀, w070265 d 2, w070265 d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have w347625 : S.w d (D ((u 0 + u 3) / u 1)) =
      S.w d (τ + 1) ^ 2 * S.w d (v407895 D (u 1 / u 3)) := by
    rw [w826361, Valuation.map_neg, map_mul, w511238, one_mul, w129519]
  have hσ1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := by decide
  have hσ2 : (Equiv.swap (1 : Fin 4) 3) 2 = 2 := by decide
  have w643469 : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
  have w502788 : v674267 D (S.δ d) (q d) (w694462 2 u) =
      v489398 D (S.δ d) (q d) (-u 3 / u 1) (1 + (u 0 + u 3) / u 1) := by
    rw [hb1, show w694462 2 u = u ∘ Equiv.swap 1 3 from rfl]
    simp only [v674267, Function.comp_apply, hσ1, hσ2, w643469]
  have w023013 : S.w579066 (v674267 D (S.δ d) (q d) (w694462 2 u)) < S.w579066 (v407895 D (u 1 / u 3) ^ 2) := by
    rw [map_pow]
    have e : v674267 D (S.δ d) (q d) (w694462 2 u) =
        (v674267 D (S.δ d) (q d) (w694462 2 u) + v674267 D (S.δ d) (q d) u) - v674267 D (S.δ d) (q d) u := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hF0 w076856)
  have w610183 : S.w579066 (w403562 D (S.δ d) (-u 3 / u 1) (1 + (u 0 + u 3) / u 1)) ≤
      S.w579066 (v407895 D (u 1 / u 3)) := by
    have := (w227209 (-1) (-1) (by norm_num) (by norm_num) 3 1 2 1).2 d
    rwa [neg_one_mul, neg_one_mul, ← neg_div, ← neg_div, ← hb1] at this
  have w229907 := (w769049 K F D u hu (S.w d) (S.δ d) (q d) w027988 (S.ap d) w995398 (-u 3 / u 1)
    ((u 0 + u 3) / u 1) 1 hg0 w055743 one_ne_zero).2.2.2 w481409.le w281255
  have w596238 := w112087 D (S.δ d) (q d) hg0 w055743
  have w994911 : (u 0 + u 3) / u 1 * v407895 D ((u 0 + u 3) / u 1) = D ((u 0 + u 3) / u 1) := by
    unfold v407895; field_simp
  rw [w730512] at w229907 w596238
  set b := (u 0 + u 3) / u 1 with w860044
  set g := -u 3 / u 1 with w799495
  set a := v407895 D (u 1 / u 3) with w692773
  set E := (1 + b) ^ 2 * v489398 D (S.δ d) (q d) g (1 + b) - b ^ 2 * v489398 D (S.δ d) (q d) g b -
    b * -a * (v407895 D b - -a) with w730890
  have key : (b * w403562 D (S.δ d) g b) ^ 2 - a * D b =
      (1 + b) ^ 2 * v489398 D (S.δ d) (q d) g (1 + b) - E + b * a ^ 2 -
        q d g / g ^ 2 * D b ^ 2 - q d b * a ^ 2 + b * a * D b := by
    rw [w730890]
    linear_combination (-1 : F) * w596238 + a * w994911
  rw [key]
  have hT : ∀ x, S.w579066 x < S.w579066 (a ^ 2) →
      S.w d x < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    intro x hx
    have := w578113 S d (z := (τ + 1) ^ 2)
      (by rw [map_pow, hτ.2.2.2, one_pow]) (pow_ne_zero 2 ha0) hx
    rwa [map_pow, map_pow, ← mul_pow] at this
  have hwa : 0 < S.w d a := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha0)
  have hwt : 0 < S.w d (τ + 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr w551961)
  have w198596 : 0 < S.w579066 a := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha0)
  have t1 : S.w d ((1 + b) ^ 2 * v489398 D (S.δ d) (q d) g (1 + b)) <
      (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [map_mul, map_pow, w281255, one_pow, one_mul, ← w502788]
    exact hT _ w023013
  have t2 : S.w d E < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [Valuation.map_neg] at w229907
    refine lt_of_le_of_lt w229907 ?_
    rcases max_choice (S.w d (w403562 D (S.δ d) g (1 + b))) (S.w d a) with hm | hm
    · rw [hm, ← map_mul, ← map_mul]
      exact hT _ (w780502 S.w579066 w416526 ha0 w610183)
    · rw [hm, ← map_mul, ← map_mul]
      exact hT _ (w780502 S.w579066 w416526 ha0 le_rfl)
  have w823203 : S.w d (b * a ^ 2) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    refine hT _ ?_
    rw [map_mul]
    exact mul_lt_of_lt_one_left (by rw [map_pow]; exact pow_pos w198596 2) w499488
  have w748634 : S.w d (q d g / g ^ 2 * D b ^ 2) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [map_mul, map_div₀, map_pow, map_pow, w316762, one_pow, div_one, w347625]
    have hq : S.w d (q d g) ≤ 1 := by
      have := w995398.bound g; rwa [w316762, one_pow] at this
    refine lt_of_le_of_lt (mul_le_of_le_one_left' hq) ?_
    rw [mul_pow, mul_pow, mul_comm (S.w d a ^ 2)]
    refine mul_lt_mul_of_pos_right ?_ (pow_pos hwa 2)
    rw [← pow_mul]
    exact pow_lt_pow_right_of_lt_one₀ hwt hτ1 (by norm_num)
  have w874698 : S.w d (q d b * a ^ 2) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    refine lt_of_le_of_lt ?_ (hT (b ^ 2 * a ^ 2) ?_)
    · rw [map_mul, map_mul]
      exact mul_le_mul' (by rw [map_pow]; exact w995398.bound b) le_rfl
    · rw [map_mul]
      refine mul_lt_of_lt_one_left (by rw [map_pow]; exact pow_pos w198596 2) ?_
      rw [map_pow]
      exact pow_lt_one₀ zero_le w499488 two_ne_zero
  have w673434 : S.w d (b * a * D b) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [map_mul, map_mul, w347625]
    have e : S.w d b * S.w d a * (S.w d (τ + 1) ^ 2 * S.w d a) =
        S.w d b * (S.w d a * S.w d (τ + 1)) ^ 2 := by
      rw [mul_pow, sq, sq]; ac_rfl
    rw [e]
    exact mul_lt_of_lt_one_left (pow_pos (mul_pos hwa hwt) 2) w481409
  exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _
    (Valuation.map_add_lt _ (Valuation.map_sub_lt _ t1 t2) w823203) w748634) w874698) w673434

end w370480


theorem w713875 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) {τ : F} (hτ : w224903 u S τ)
    (w513829 : w114185 D S.w579066 S.δ0 u ≤ f670928 D S.w579066 u) (d : S.Dir)
    (hd : o153732 D (S.w d) (w694462 2 u) < f670928 D (S.w d) u) :
    S.w d (v407895 D (u 1 / u 3)) * S.w d (τ + 1) ≤ S.w d (u 1 * w793085 D (S.δ d) (w694462 2 u)) := by
  obtain ⟨hτ1, w129519⟩ := w370480.w779268 hS hτ d hd
  have w137697 := w370480.w775323 hS hτ w513829 d hd
  have hu : w559789.w897359 D u := hS.2.1
  obtain ⟨-, w070265⟩ := w322337 S hS.2.2.2.2.2.2.2
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have w055743 : (u 0 + u 3) / u 1 ≠ 0 := div_ne_zero (hu.off 0 3 (by decide)) h1
  have hV : u 3 / u 1 ≠ 0 := div_ne_zero h3 h1
  have w214862 : u 0 + u 3 ≠ 0 := hu.off 0 3 (by decide)
  have w732630 : (Equiv.swap (1 : Fin 4) 3) 0 = 0 := by decide
  have hσ1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := by decide
  have w643469 : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
  have hG : u 1 * w793085 D (S.δ d) (w694462 2 u) =
      (u 0 + u 3) / u 1 * w403562 D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1) * (u 1 / u 3) := by
    rw [show w694462 2 u = u ∘ Equiv.swap 1 3 from rfl]
    simp only [w793085, Function.comp_apply, w732630, hσ1, w643469]
    field_simp
  have w508232 : S.w d (u 1 / u 3) = 1 := by
    rw [map_div₀, w070265 d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have w511238 : S.w d (u 2 / u 1) = 1 := by
    rw [map_div₀, w070265 d 2, w070265 d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have w826361 : D ((u 0 + u 3) / u 1) = -(u 2 / u 1 * v407895 D (u 2 / u 1)) := by
    have e : (u 0 + u 3) / u 1 = -1 - u 2 / u 1 := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
    unfold v407895
    rw [mul_div_cancel₀ _ (div_ne_zero h2 h1)]
  have w347625 : S.w d (D ((u 0 + u 3) / u 1)) =
      S.w d (τ + 1) ^ 2 * S.w d (v407895 D (u 1 / u 3)) := by
    rw [w826361, Valuation.map_neg, map_mul, w511238, one_mul, w129519]
  have ha0 : v407895 D (u 1 / u 3) ≠ 0 := hτ.1
  have w551961 : τ + 1 ≠ 0 := by
    intro h; have := hτ.2.2.2; rw [h, Valuation.map_zero] at this; exact zero_ne_one this
  have hwa : S.w d (v407895 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have hwt : S.w d (τ + 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr w551961
  have hT : S.w d (v407895 D (u 1 / u 3)) * S.w d (τ + 1) ≠ 0 := mul_ne_zero hwa hwt
  have w519396 : S.w d (D ((u 0 + u 3) / u 1)) < S.w d (v407895 D (u 1 / u 3)) * S.w d (τ + 1) := by
    rw [w347625, sq, mul_assoc, mul_comm (S.w d (v407895 D (u 1 / u 3))) (S.w d (τ + 1))]
    calc S.w d (τ + 1) * (S.w d (τ + 1) * S.w d (v407895 D (u 1 / u 3)))
        < 1 * (S.w d (τ + 1) * S.w d (v407895 D (u 1 / u 3))) :=
          mul_lt_mul_of_pos_right hτ1 (zero_lt_iff.mpr (mul_ne_zero hwt hwa))
      _ = S.w d (τ + 1) * S.w d (v407895 D (u 1 / u 3)) := one_mul _
  obtain ⟨hB1, w347809⟩ := w370480.w489865 D (S.w d) (S.δ d) (S.ap d) (g := -1)
    (g' := u 3 / u 1) (h := (u 0 + u 3) / u 1) (neg_ne_zero.mpr one_ne_zero) hV w055743
  rw [neg_one_mul, ← neg_div] at hB1
  have w303204 : S.w d (w403562 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) -
      w403562 D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1)) ≤ S.w d (v407895 D ((u 0 + u 3) / u 1)) := by
    have e : w403562 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) -
        w403562 D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1) =
        (w403562 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) - w403562 D (S.δ d) (-1) ((u 0 + u 3) / u 1) -
          w403562 D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1)) + w403562 D (S.δ d) (-1) ((u 0 + u 3) / u 1) := by
      ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hB1 w347809)
  have hdiff : S.w d ((u 0 + u 3) / u 1 * w403562 D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1) -
      (u 0 + u 3) / u 1 * w403562 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) <
      S.w d (v407895 D (u 1 / u 3)) * S.w d (τ + 1) := by
    rw [← mul_sub, map_mul, Valuation.map_sub_swap]
    refine lt_of_le_of_lt ?_ w519396
    calc S.w d ((u 0 + u 3) / u 1) * S.w d (w403562 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) -
          w403562 D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1))
        ≤ S.w d ((u 0 + u 3) / u 1) * S.w d (v407895 D ((u 0 + u 3) / u 1)) :=
          by gcongr
      _ = S.w d (D ((u 0 + u 3) / u 1)) := by
          unfold v407895
          rw [← map_mul]
          congr 1
          field_simp [w214862]
  have hsq : S.w d (((u 0 + u 3) / u 1 * w403562 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) ^ 2) =
      (S.w d (v407895 D (u 1 / u 3)) * S.w d (τ + 1)) ^ 2 := by
    have w055343 : S.w d (v407895 D (u 1 / u 3) * D ((u 0 + u 3) / u 1)) =
        (S.w d (v407895 D (u 1 / u 3)) * S.w d (τ + 1)) ^ 2 := by
      rw [map_mul, w347625, mul_pow, sq, sq]; ac_rfl
    rw [← w055343] at w137697 ⊢
    exact Valuation.map_eq_of_sub_lt _ w137697
  have w432456 : S.w d ((u 0 + u 3) / u 1 * w403562 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) =
      S.w d (v407895 D (u 1 / u 3)) * S.w d (τ + 1) := by
    rw [map_pow] at hsq
    have key : ∀ x y : Γ, x < y → x ^ 2 < y ^ 2 := fun x y h => by
      have hy : y ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
      rw [sq, sq]
      calc x * x ≤ x * y := by gcongr
        _ < y * y := mul_lt_mul_of_pos_right h (zero_lt_iff.mpr hy)
    rcases lt_trichotomy (S.w d ((u 0 + u 3) / u 1 * w403562 D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)))
      (S.w d (v407895 D (u 1 / u 3)) * S.w d (τ + 1)) with h | h | h
    · exact absurd hsq (key _ _ h).ne
    · exact h
    · exact absurd hsq (key _ _ h).ne'
  rw [hG, map_mul, w508232, mul_one, Valuation.map_eq_of_sub_lt _ (hdiff.trans_eq w432456.symm), w432456]

theorem w370480 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) {τ : F} (hτ : w224903 u S τ)
    (w513829 : w114185 D S.w579066 S.δ0 u ≤ f670928 D S.w579066 u) (d : S.Dir)
    (hd : o153732 D (S.w d) (w694462 2 u) < f670928 D (S.w d) u) :
    v739766 u S d ≤ 14 * w875373 (f670928 D (S.w d) u) + 56 * w882494 S τ d := by
  have hL := hS.1
  have hu : w559789.w897359 D u := hS.2.1
  have hB := hS.2.2.1
  have hF0 := hS.2.2.2.1
  have hF := hS.2.2.2.2.1
  have w512847 := hS.2.2.2.2.2.2.1
  have hO := hS.2.2.2.2.2.2.2
  have hF' := w058443 hS hτ d
  have w359813 := w713875 hS hτ w513829 d hd
  obtain ⟨ha0, w242877, w551961, hτ1⟩ := hτ
  obtain ⟨w595136, w070265⟩ := w322337 S hO
  have hN : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have w682118 : S.w d 2 < 1 := by
    have h : S.w579066 (2 : F) < S.w579066 1 := by rw [Valuation.map_one]; simpa using S.small
    simpa using w203813 S h d
  have hsym := hL.2.1 K F D u hu (S.w d) (S.δ d) (q d) w682118 (S.ap d) (hF d)
  have hu' := w989391 hu (Equiv.swap 1 3)
  have w592570 := hL.2.1 K F D _ hu' (S.w d) (S.δ d) (q d) w682118 (S.ap d) (hF d)
  have w313178 : ∀ i, S.w d ((u ∘ Equiv.swap 1 3) i) = S.w d (u 3) := fun i => w070265 d _
  have w152756 : n746359 (S.w d) (u ∘ Equiv.swap 1 3) = n746359 (S.w d) u := by
    rw [w343468 _ _ _ w313178, w343468 _ _ _ (w070265 d)]
  have hep := w263955 D (S.w d) u (Equiv.swap 1 3) w152756
  have w498994 : w694462 2 u = u ∘ Equiv.swap 1 3 := rfl
  rw [w498994] at hd w359813
  have w181890 : w492462 D (S.w d) (S.δ d) u = w450672 D (S.w d) (S.δ d) (u ∘ Equiv.swap 1 3) := by
    rw [← hsym.2.1 (Equiv.swap 1 3)]; exact w592570.2.2 (by rw [hep]; exact hd)
  have w732630 : (Equiv.swap (1 : Fin 4) 3) 0 = 0 := by decide
  have hσ1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := by decide
  have w643469 : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
  have w752278 : w623087 D (S.w d) (u ∘ Equiv.swap 1 3) := by
    refine ⟨by rw [hep]; exact hd, ?_, ?_⟩
    · simp only [Function.comp_apply, w732630, hσ1]
      exact w203813 S (by rw [w595136 3]; exact hO 0 3) d
    · simp only [Function.comp_apply, w732630, hσ1, w643469]
      exact w203813 S (by rw [w595136 1]; exact hO 0 3) d
  have hjs : w541482 D (S.w d) (S.δ d) (u ∘ Equiv.swap 1 3) =
      S.w d (u 1 * w793085 D (S.δ d) (u ∘ Equiv.swap 1 3)) ^ 7 := by
    unfold w559789.w541482
    rw [if_pos w752278, w343468 _ _ _ w313178, map_mul, map_pow, map_prod]
    simp only [w313178, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [map_mul, w070265 d 1, mul_pow, mul_right_comm, ← pow_add]
  have w890153 : v081207 (S.w d) (u ∘ Equiv.swap 1 3) = 1 := by
    unfold v081207
    rw [w343468 _ _ _ w313178]
    simp only [w313178, max_self, min_self]
    exact div_self hN
  have w699649 : ∀ E, E ≤ f670928 D (S.w d) u →
      E ^ 6 * (S.w d (v407895 D (u 1 / u 3)) * S.w d (τ + 1)) ^ 56 ≤ w492462 D (S.w d) (S.δ d) u := by
    intro E hE
    rw [w181890]
    refine le_trans ?_ (le_max_of_le_right (le_max_left _ _))
    rw [w890153, one_mul, hep, hjs, ← pow_mul]
    exact mul_le_mul' (pow_le_pow_left' hE 6) (pow_le_pow_left' w359813 56)
  have w371983 := w123519 hu w595136 ⟨ha0, w242877, w551961, hτ1⟩
  have w835017 : w492462 D S.w579066 S.δ0 u = f670928 D S.w579066 u ^ 14 := by
    unfold w559789.w492462; rw [dif_neg w512847]; exact congrArg (· ^ 14) (max_eq_left w513829)
  have hcont := hL.2.2.1 K F D u hu S q0 q hB hF0 hF d
  have w198596 : S.w579066 (v407895 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have w334996 : w553964 (w492462 D (S.w d) (S.δ d) u) = 98 * w553964 (S.w579066 (v407895 D (u 1 / u 3))) := by
    rw [hcont, w835017, w371983, ← pow_mul, (w900027 w198596 _).1]
    norm_num
  have w206648 : w492462 D (S.w d) (S.δ d) u ≠ 0 := hsym.1
  have w088573 : τ + 1 ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at hτ1; exact zero_ne_one hτ1
  have w159317 : τ ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at w551961; exact zero_ne_one w551961
  have hwa : S.w d (v407895 D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have hw1 : S.w d (τ + 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr w088573
  have hwt : S.w d τ ≠ 0 := (Valuation.ne_zero_iff _).mpr w159317
  have w538011 : w553964 (S.w d (v407895 D (u 1 / u 3))) = w553964 (S.w579066 (v407895 D (u 1 / u 3))) := S.size d _
  have w216540 : w553964 (S.w d (τ + 1)) = 0 := by rw [S.size, hτ1]; exact w041571.1
  have w991133 : w553964 (S.w d τ) = 0 := by rw [S.size, w551961]; exact w041571.1
  show w875373 (w492462 D (S.w d) (S.δ d) u) ≤ _
  unfold w882494
  by_cases ht : 0 ≤ w875373 (S.w d τ)
  · have hE : S.w d (v407895 D (u 1 / u 3)) ^ 7 ≤ f670928 D (S.w d) u := by
      rw [← w557110 D (S.w d) u _ hN (w070265 d) 1 3]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w559789.pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ (1, 3))
    have hC := w699649 _ hE
    have w166251 : (S.w d (v407895 D (u 1 / u 3)) ^ 7) ^ 6 *
        (S.w d (v407895 D (u 1 / u 3)) * S.w d (τ + 1)) ^ 56 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hwa)) (pow_ne_zero _ (mul_ne_zero hwa hw1))
    have hm := w295332 (pow_ne_zero 6 (pow_ne_zero 7 hwa))
      (pow_ne_zero 56 (mul_ne_zero hwa hw1))
    have p1 := w900027 (pow_ne_zero 7 hwa) 6
    have p2 := w900027 hwa 7
    have w042049 := w900027 (mul_ne_zero hwa hw1) 56
    have w066881 := w295332 hwa hw1
    have w147644 : w553964 ((S.w d (v407895 D (u 1 / u 3)) ^ 7) ^ 6 *
        (S.w d (v407895 D (u 1 / u 3)) * S.w d (τ + 1)) ^ 56) = w553964 (w492462 D (S.w d) (S.δ d) u) := by
      rw [w334996, hm.1, p1.1, p2.1, w042049.1, w066881.1, w216540, w538011]; push_cast; ring
    have w088828 := w005468 w166251 w206648 w147644 hC
    rw [hm.2, p1.2, p2.2, w042049.2, w066881.2] at w088828
    push_cast at w088828
    omega
  · rw [not_le] at ht
    have hgt : 1 < S.w d τ := by
      have h1 : (1 : Γ) ≤ S.w d τ := (w584722 one_ne_zero hwt).mpr
        (Or.inr ⟨by rw [w991133, w041571.1], by rw [w041571.2]; exact ht.le⟩)
      refine lt_of_le_of_ne h1 fun h => ?_
      rw [← h, w041571.2] at ht
      exact lt_irrefl _ ht
    have w791666 : S.w d (τ + 1) = S.w d τ :=
      Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact hgt)
    have hc : S.w d (v407895 D (u 2 / u 3)) = S.w d τ ^ 2 * S.w d (v407895 D (u 1 / u 3)) := by
      rw [w379726 S (y := τ ^ 2 * v407895 D (u 1 / u 3)) ?_ d, map_mul, map_pow]
      rw [map_mul, map_pow, w551961, one_pow, one_mul]
      exact w242877
    have hE : (S.w d τ ^ 2 * S.w d (v407895 D (u 1 / u 3))) ^ 7 ≤ f670928 D (S.w d) u := by
      rw [← hc, ← w557110 D (S.w d) u _ hN (w070265 d) 2 3]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w559789.pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ (2, 3))
    have hC := w699649 _ hE
    rw [w791666] at hC
    have hx : S.w d τ ^ 2 * S.w d (v407895 D (u 1 / u 3)) ≠ 0 := mul_ne_zero (pow_ne_zero _ hwt) hwa
    have w166251 : ((S.w d τ ^ 2 * S.w d (v407895 D (u 1 / u 3))) ^ 7) ^ 6 *
        (S.w d (v407895 D (u 1 / u 3)) * S.w d τ) ^ 56 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hx)) (pow_ne_zero _ (mul_ne_zero hwa hwt))
    have hm := w295332 (pow_ne_zero 6 (pow_ne_zero 7 hx))
      (pow_ne_zero 56 (mul_ne_zero hwa hwt))
    have p1 := w900027 (pow_ne_zero 7 hx) 6
    have p2 := w900027 hx 7
    have w042049 := w900027 (mul_ne_zero hwa hwt) 56
    have w066881 := w295332 hwa hwt
    have w894543 := w295332 (pow_ne_zero 2 hwt) hwa
    have w182631 := w900027 hwt 2
    have w147644 : w553964 (((S.w d τ ^ 2 * S.w d (v407895 D (u 1 / u 3))) ^ 7) ^ 6 *
        (S.w d (v407895 D (u 1 / u 3)) * S.w d τ) ^ 56) = w553964 (w492462 D (S.w d) (S.δ d) u) := by
      rw [w334996, hm.1, p1.1, p2.1, w042049.1, w066881.1, w894543.1, w182631.1, w991133, w538011]; push_cast; ring
    have w088828 := w005468 w166251 w206648 w147644 hC
    rw [hm.2, p1.2, p2.2, w042049.2, w066881.2, w894543.2, w182631.2] at w088828
    push_cast at w088828
    omega

theorem w276040 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : w553964 a < w553964 b) : a < b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [w553964, WithZero.coe_ne_zero, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe]
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem w121577 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : w553964 a = w553964 b)
    (h2 : w875373 b ≤ w875373 a) : a ≤ b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [w553964, w875373, WithZero.coe_ne_zero,
    WithZero.unzero_coe] at h1 h2
  rw [WithZero.coe_le_coe]
  rcases (neg_le_neg_iff.mp h2).lt_or_eq with h | h
  · exact (Prod.Lex.lt_iff.mpr (Or.inr ⟨h1, h⟩)).le
  · have : Multiplicative.toAdd x = Multiplicative.toAdd y := by
      apply ofLex.injective
      exact Prod.ext h1 h
    exact (Multiplicative.toAdd.injective this).le

theorem w865378 : w553964 (1 : Γ) = 0 ∧ w875373 (1 : Γ) = 0 := by
  constructor <;> rfl

theorem w522949 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : v895175 2 K F D) (d : S.Dir) {x y : F} (h : S.w579066 x < S.w579066 y) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  have hdy : S.w d y ≠ 0 := (S.w d).ne_zero_iff.mpr hy
  by_cases hx : x = 0
  · subst hx
    simpa [zero_lt_iff] using hdy
  have h0x : S.w579066 x ≠ 0 := S.w579066.ne_zero_iff.mpr hx
  have w285138 : S.w579066 y ≠ 0 := S.w579066.ne_zero_iff.mpr hy
  apply w276040 ((S.w d).ne_zero_iff.mpr hx) hdy
  rw [S.size, S.size]
  by_contra hle'
  have hle := not_lt.mp hle'
  rcases hle.lt_or_eq with hlt | heq
  · exact absurd h (not_lt.mpr (w276040 w285138 h0x hlt).le)
  · exact absurd h (not_lt.mpr (w121577 w285138 h0x heq (by rw [S.w342915, S.w342915])))

theorem w218680 {F : Type} [Field F] (v : Valuation F Γ) {a b : F}
    (h : v (a + b) < v b) : v a = v b := by
  have := v.map_eq_of_sub_lt (y := a) (x := -b) (by rwa [sub_neg_eq_add, v.map_neg])
  rwa [v.map_neg] at this

theorem w011954 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : v407895 D (x / y) = v407895 D x - v407895 D y := by
  unfold v407895
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem w535640 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) {U : Γ} (hU : U ≠ 0) (w573381 : ∀ k, w (v k) = U)
    (a b : Fin 4) : w439130.w559789.pp D w v a b = w (v407895 D (v a / v b)) ^ 7 := by
  have hN : n746359 w v = U := by
    unfold n746359
    simp only [w573381]
    exact Finset.sup_const Finset.univ_nonempty U
  unfold w439130.w559789.pp
  rw [hN, map_mul, map_mul, map_pow, w573381, w573381, sq, mul_div_cancel_left₀ _ (mul_ne_zero hU hU)]

theorem w592763 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : v895175 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : w192698 u S q0 q) {τ : F} (hτ : w224903 u S τ) (d : S.Dir) (i : Fin 3)
    (hd : o153732 D (S.w d) (w694462 i u) < f670928 D (S.w d) u) :
    0 < w882494 S τ d := by
  by_contra hk'
  have hk := not_lt.mp hk'
  simp only [w882494, max_le_iff] at hk
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS
  obtain ⟨w671926, hR, w551961, hτ1⟩ := hτ
  have w713276 : ∀ i, u i ≠ 0 := hu.ne
  set w579066 := S.w579066 with hw0
  set w := S.w d with hw
  set A := v407895 D (u 1 / u 3) with w948971
  set B := v407895 D (u 2 / u 3) with w332491
  set C := v407895 D (u 0 / u 3) with w517777
  have hN : ∀ i, w579066 (u i + u 3) < w579066 (u 3) := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun i => w579066 (u i)
    have h3 : w579066 (u 3) = w579066 (u k) := w218680 w579066 (by
      have := hO 3 k
      rwa [n746359, hk] at this)
    intro i
    have := hO i 3
    rwa [n746359, hk, ← h3] at this
  have w563258 : ∀ i, w (u i) = w (u 3) := fun i =>
    w218680 w (w522949 S d (hN i))
  have hU : w (u 3) ≠ 0 := w.ne_zero_iff.mpr (w713276 3)
  have hrel : u 0 * C + u 1 * A + u 2 * B = 0 := by
    have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
      have := hu.eq
      rwa [Fin.sum_univ_four] at this
    have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
      rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
    have w793388 : ∀ i, D (u i) = v407895 D (u i) * u i := fun i => by
      unfold v407895
      rw [div_mul_cancel₀ _ (w713276 i)]
    rw [w948971, w332491, w517777, w011954 D (w713276 0) (w713276 3),
      w011954 D (w713276 1) (w713276 3), w011954 D (w713276 2) (w713276 3)]
    linear_combination hD - w793388 0 - w793388 1 - w793388 2 - w793388 3 - v407895 D (u 3) * hsum
  have hα : w579066 A ≠ 0 := w579066.ne_zero_iff.mpr w671926
  have hτ2 : w579066 (τ ^ 2 * A) = w579066 A := by rw [map_mul, map_pow, w551961, one_pow, one_mul]
  have hB0 : w579066 B = w579066 A := by
    rw [← hτ2]
    exact w579066.map_eq_of_sub_lt (by rwa [hτ2])
  have hε : ∀ i, w579066 ((u i + u 3) / u 3) < 1 := fun i => by
    rw [map_div₀]
    exact (div_lt_one₀ (zero_lt_iff.mpr (w579066.ne_zero_iff.mpr (w713276 3)))).mpr (hN i)
  have w578794 : A + B + C = (u 0 + u 3) / u 3 * C + (u 1 + u 3) / u 3 * A +
      (u 2 + u 3) / u 3 * B := by
    field_simp [w713276 3]
    linear_combination -hrel
  have w740289 : ∀ i X β, w579066 X ≤ β → β ≠ 0 → w579066 ((u i + u 3) / u 3 * X) < β := by
    intro i X β hX hβ
    rw [map_mul]
    calc w579066 ((u i + u 3) / u 3) * w579066 X ≤ w579066 ((u i + u 3) / u 3) * β := mul_le_mul_right hX _
      _ < β := mul_lt_of_lt_one_left (zero_lt_iff.mpr hβ) (hε i)
  have w766879 : ∀ β, w579066 A ≤ β → w579066 C ≤ β → w579066 (A + B + C) < β := by
    intro β w610600 w921742
    have hβ : β ≠ 0 := ne_bot_of_le_ne_bot hα w610600
    rw [w578794]
    refine lt_of_le_of_lt (w579066.map_add _ _) (max_lt (lt_of_le_of_lt (w579066.map_add _ _)
      (max_lt (w740289 0 C β w921742 hβ) (w740289 1 A β w610600 hβ))) (w740289 2 B β (hB0 ▸ w610600) hβ))
  have w819175 : w579066 C ≤ w579066 A := by
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have h1 := w766879 (w579066 C) hlt.le le_rfl
    have h2 : w579066 (A + B) < w579066 C :=
      lt_of_le_of_lt (w579066.map_add _ _) (max_lt hlt (hB0 ▸ hlt))
    have h3 : C = (A + B + C) - (A + B) := by ring
    have h4 := lt_of_le_of_lt (w579066.map_sub (A + B + C) (A + B)) (max_lt h1 h2)
    rw [← h3] at h4
    exact lt_irrefl _ h4
  have w932360 : w579066 (C + (1 + τ ^ 2) * A) < w579066 A := by
    have h3 : C + (1 + τ ^ 2) * A = (A + B + C) - (B - τ ^ 2 * A) := by ring
    rw [h3]
    exact lt_of_le_of_lt (w579066.map_sub _ _) (max_lt (w766879 _ le_rfl w819175) hR)
  have w060693 : w τ = 1 := by
    have w159317 : τ ≠ 0 := by
      rintro rfl
      simp at w551961
    apply le_antisymm
    · exact w121577 (w.ne_zero_iff.mpr w159317) one_ne_zero
        (by rw [hw, S.size, w551961]) (by rw [w865378.2]; omega)
    · exact w121577 one_ne_zero (w.ne_zero_iff.mpr w159317)
        (by rw [hw, S.size, w551961]) (by rw [w865378.2]; omega)
  have w736932 : w (τ + 1) = 1 := by
    have hne1 : τ + 1 ≠ 0 := by
      intro h
      rw [h, map_zero] at hτ1
      exact zero_ne_one hτ1
    apply le_antisymm
    · calc w (τ + 1) ≤ max (w τ) (w 1) := w.map_add _ _
        _ = 1 := by rw [w060693, map_one, max_self]
    · exact w121577 one_ne_zero (w.ne_zero_iff.mpr hne1)
        (by rw [hw, S.size, hτ1]) (by rw [w865378.2]; omega)
  have w682118 : w 2 < 1 := by
    have h := w522949 S d (x := 2) (y := 1) (by simpa using S.small)
    rwa [map_one] at h
  have hsq : w (1 + τ ^ 2) = 1 := by
    have h4 : w ((τ + 1) ^ 2) = 1 := by rw [map_pow, w736932, one_pow]
    rw [← h4]
    apply w.map_eq_of_sub_lt
    have h3 : 1 + τ ^ 2 - (τ + 1) ^ 2 = -(2 * τ) := by ring
    rw [h3, w.map_neg, map_mul, w060693, mul_one, h4]
    exact w682118
  have hM : w A ≠ 0 := w.ne_zero_iff.mpr w671926
  have w259668 : w B = w A := by
    have h5 : w (τ ^ 2 * A) = w A := by rw [map_mul, map_pow, w060693, one_pow, one_mul]
    rw [← h5]
    exact w.map_eq_of_sub_lt (by rw [h5]; exact w522949 S d hR)
  have w742565 : w C = w A := by
    have h5 : w (-((1 + τ ^ 2) * A)) = w A := by rw [w.map_neg, map_mul, hsq, one_mul]
    rw [← h5]
    exact w.map_eq_of_sub_lt (by rw [h5, sub_neg_eq_add]; exact w522949 S d w932360)
  have hΔ : ∀ i, w (v407895 D (u i / u 3)) ≤ w A := by
    intro i
    fin_cases i
    · exact w742565.le
    · exact le_rfl
    · exact w259668.le
    · simp [v407895, div_self (w713276 3)]
  have w264725 : ∀ a b, w (v407895 D (u a / u b)) ≤ w A := by
    intro a b
    have w911673 : v407895 D (u a / u b) = v407895 D (u a / u 3) - v407895 D (u b / u 3) := by
      rw [w011954 D (w713276 a) (w713276 b), w011954 D (w713276 a) (w713276 3),
        w011954 D (w713276 b) (w713276 3)]
      ring
    rw [w911673]
    exact le_trans (w.map_sub _ _) (max_le (hΔ a) (hΔ b))
  have hep : w439130.w559789.f670928 D w u ≤ w A ^ 7 := by
    unfold w439130.w559789.f670928
    refine Finset.sup_le fun c _ => ?_
    rw [w535640 D w u hU w563258]
    exact pow_le_pow_left' (w264725 _ _) 7
  have w498994 : ∀ k, w (w694462 i u k) = w (u 3) := fun k => w563258 _
  have hnn : w A ^ 7 ≤ w439130.w559789.o153732 D w (w694462 i u) := by
    unfold w439130.w559789.o153732
    rw [w535640 D w (w694462 i u) hU w498994, w535640 D w (w694462 i u) hU w498994]
    simp only [w694462, Function.comp_apply]
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl
    · have e2 : Equiv.swap (1 : Fin 4) (Fin.succ (0 : Fin 3)) 2 = 2 := by decide
      have w694113 : Equiv.swap (1 : Fin 4) (Fin.succ (0 : Fin 3)) 3 = 3 := by decide
      simp only [e2, w694113]
      exact le_max_of_le_right (pow_le_pow_left' w259668.ge 7)
    · have e2 : Equiv.swap (1 : Fin 4) (Fin.succ (1 : Fin 3)) 2 = 1 := by decide
      have w694113 : Equiv.swap (1 : Fin 4) (Fin.succ (1 : Fin 3)) 3 = 3 := by decide
      simp only [e2, w694113]
      exact le_max_right _ _
    · have e0 : Equiv.swap (1 : Fin 4) (Fin.succ (2 : Fin 3)) 0 = 0 := by decide
      have e1 : Equiv.swap (1 : Fin 4) (Fin.succ (2 : Fin 3)) 1 = 3 := by decide
      simp only [e0, e1]
      exact le_max_of_le_left (pow_le_pow_left' w742565.ge 7)
  exact absurd hd (not_lt.mpr (le_trans hep hnn))

theorem w983658 : w875373 (1 : Γ) = 0 ∧ w553964 (1 : Γ) = 0 := by
  constructor <;> simp [w875373, w553964] <;> rfl

theorem w129453 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : w553964 γ = w553964 γ') :
    γ ≤ γ' ↔ w875373 γ' ≤ w875373 γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [w553964, w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h1 | ⟨_, h2⟩)
    · exact absurd hl (ne_of_lt h1)
    · omega
  · intro h2
    exact Or.inr ⟨hl, by omega⟩

theorem w060672 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (τ : F) (hτ : S.w579066 τ = 1) (hτ1 : S.w579066 (τ + 1) = 1) (d : S.Dir) :
    (0 < w875373 (S.w d τ) → w875373 (S.w d (τ + 1)) = 0) ∧
    (w875373 (S.w d τ) < 0 → w875373 (S.w d (τ + 1)) = w875373 (S.w d τ)) ∧
    (w875373 (S.w d τ) = 0 → 0 ≤ w875373 (S.w d (τ + 1))) := by
  obtain ⟨w802905, -⟩ := w983658
  have n0 : τ ≠ 0 := by
    rintro rfl
    simp at hτ
  have n1 : τ + 1 ≠ 0 := by
    intro h
    rw [h] at hτ1
    simp at hτ1
  have a0 : S.w d τ ≠ 0 := (Valuation.ne_zero_iff _).2 n0
  have a1 : S.w d (τ + 1) ≠ 0 := (Valuation.ne_zero_iff _).2 n1
  have e1 : S.w d 1 = 1 := Valuation.map_one _
  have w702372 : w553964 (S.w d τ) = w553964 1 := by rw [S.size, hτ]
  have l1 : w553964 (S.w d (τ + 1)) = w553964 1 := by rw [S.size, hτ1]
  have c0 := w129453 a0 one_ne_zero w702372
  have w090228 := w129453 one_ne_zero a0 w702372.symm
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hlt : S.w d τ < S.w d 1 := by
      rw [e1]
      refine lt_of_le_of_ne (c0.2 (by omega)) (fun e => ?_)
      rw [e] at h
      omega
    rw [Valuation.map_add_eq_of_lt_right _ hlt, e1, w802905]
  · have hlt : S.w d 1 < S.w d τ := by
      rw [e1]
      refine lt_of_le_of_ne (w090228.2 (by omega)) (fun e => ?_)
      rw [← e] at h
      omega
    rw [Valuation.map_add_eq_of_lt_left _ hlt]
  · have hle : S.w d (τ + 1) ≤ 1 := Valuation.map_add_le _ (c0.2 (by omega)) e1.le
    have := (w129453 a1 one_ne_zero l1).1 hle
    omega

theorem w593129 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (a τ : F) (hτ : S.w579066 τ = 1) (hτ1 : S.w579066 (τ + 1) = 1) (d : S.Dir) :
    98 * (w875373 (S.w d a) + 2 * min 0 (w875373 (S.w d τ))) + 56 * w882494 S τ d =
        98 * w875373 (S.w d a) + 56 * w875373 (S.w d τ) + 56 * w875373 (S.w d (τ + 1)) -
          28 * max 0 (-w875373 (S.w d τ)) ∧
      w882494 S τ d = w875373 (S.w d τ) + w875373 (S.w d (τ + 1)) + 3 * max 0 (-w875373 (S.w d τ)) ∧
      0 ≤ w882494 S τ d := by
  obtain ⟨h1, h2, h3⟩ := w060672 S τ hτ hτ1 d
  simp only [w882494]
  omega

theorem w760097 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : v895175 2 K F D) (a τ : F) (hτ : S.w579066 τ = 1) (hτ1 : S.w579066 (τ + 1) = 1) :
    (Function.support fun d => 98 * (w875373 (S.w d a) + 2 * min 0 (w875373 (S.w d τ))) + 56 * w882494 S τ d).Finite ∧
    ∑ᶠ d, (98 * (w875373 (S.w d a) + 2 * min 0 (w875373 (S.w d τ))) + 56 * w882494 S τ d) ≤ 0 ∧
    (∑ᶠ d, (98 * (w875373 (S.w d a) + 2 * min 0 (w875373 (S.w d τ))) + 56 * w882494 S τ d) = 0 →
      ∀ d, w882494 S τ d = 0) := by
  have hT : ({d | w875373 (S.w d a) ≠ 0} ∪ {d | w875373 (S.w d τ) ≠ 0} ∪
      {d | w875373 (S.w d (τ + 1)) ≠ 0}).Finite := ((S.fin a).union (S.fin τ)).union (S.fin _)
  have key := w593129 S a τ hτ hτ1
  have out : ∀ d, d ∉ hT.toFinset → w875373 (S.w d a) = 0 ∧ w875373 (S.w d τ) = 0 ∧
      w875373 (S.w d (τ + 1)) = 0 := by
    intro d hd
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hd
    exact ⟨hd.1.1, hd.1.2, hd.2⟩
  have sub : ∀ g : S.Dir → ℤ, (∀ d, w875373 (S.w d a) = 0 → w875373 (S.w d τ) = 0 →
      w875373 (S.w d (τ + 1)) = 0 → g d = 0) → ∑ᶠ d, g d = ∑ d ∈ hT.toFinset, g d := by
    intro g hg
    refine finsum_eq_sum_of_support_subset g (fun d hd => ?_)
    by_contra hn
    obtain ⟨e1, e2, w694113⟩ := out d hn
    exact hd (hg d e1 e2 w694113)
  have w537118 : ∑ d ∈ hT.toFinset, w875373 (S.w d a) = 0 := by
    rw [← sub _ fun d h _ _ => h]
    exact S.sum a
  have st : ∑ d ∈ hT.toFinset, w875373 (S.w d τ) = 0 := by
    rw [← sub _ fun d _ h _ => h]
    exact S.sum τ
  have w084595 : ∑ d ∈ hT.toFinset, w875373 (S.w d (τ + 1)) = 0 := by
    rw [← sub _ fun d _ _ h => h]
    exact S.sum (τ + 1)
  have hm : 0 ≤ ∑ d ∈ hT.toFinset, max 0 (-w875373 (S.w d τ)) :=
    Finset.sum_nonneg fun d _ => le_max_left _ _
  have hf : ∑ᶠ d, (98 * (w875373 (S.w d a) + 2 * min 0 (w875373 (S.w d τ))) + 56 * w882494 S τ d) =
      -28 * ∑ d ∈ hT.toFinset, max 0 (-w875373 (S.w d τ)) := by
    rw [sub]
    · rw [Finset.sum_congr rfl fun d _ => (key d).1]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, w537118, st, w084595]
      ring
    · intro d h1 h2 h3
      have := key d
      omega
  have hk : ∑ d ∈ hT.toFinset, w882494 S τ d = 3 * ∑ d ∈ hT.toFinset, max 0 (-w875373 (S.w d τ)) := by
    rw [Finset.sum_congr rfl fun d _ => (key d).2.1]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, st, w084595]
    ring
  refine ⟨?_, ?_, fun h0 d => ?_⟩
  · refine hT.subset fun d hd => ?_
    by_contra hn
    have hn' : d ∉ hT.toFinset := by simpa using hn
    obtain ⟨e1, e2, w694113⟩ := out d hn'
    have := key d
    exact hd (by simp only; omega)
  · rw [hf]
    omega
  · by_cases hd : d ∈ hT.toFinset
    · have hs : ∑ d ∈ hT.toFinset, w882494 S τ d = 0 := by
        rw [hf] at h0
        omega
      exact (Finset.sum_eq_zero_iff_of_nonneg fun d _ => (key d).2.2).1 hs d hd
    · obtain ⟨e1, e2, w694113⟩ := out d hd
      have := key d
      omega

end w665436

theorem w665436 : w202038 := by
  intro hL K F _ _ _ _ _ D u hu S q0 q hB hF0 hF w285542 w512847 hO
  have hS : w665436.w192698 u S q0 q := ⟨hL, hu, hB, hF0, hF, w285542, w512847, hO⟩
  have h2 : S.w579066 2 < 1 := by simpa using S.small
  have hA := w665436.w617096 hS
  obtain ⟨hP, X, hX, hn⟩ := w665436.w828276 D u S.w579066 S.δ0 q0 hL hu h2 S.w121116 hF0 hO
  have hC := w665436.w055436 D u S.w579066 S.δ0 q0 hL hu h2 S.w121116 hF0 hO
  obtain ⟨w513829, hH⟩ := w665436.w497507 S.w579066 _ X _ _ _ _ hP hX hn hC hA
  have hτ := w665436.w589574 hS X hX hH
  obtain ⟨hfin, hsum, w579418⟩ := w665436.w760097 S (v407895 D (u 1 / u 3)) (X / v407895 D (u 1 / u 3))
    hτ.2.2.1 hτ.2.2.2
  have w532320 : ∀ d, 0 ≤ w665436.w882494 S (X / v407895 D (u 1 / u 3)) d :=
    fun d => le_max_of_le_left (le_max_left _ _)
  have w784412 : ∀ d, v739766 u S d ≤ 98 * (w875373 (S.w d (v407895 D (u 1 / u 3))) +
      2 * min 0 (w875373 (S.w d (X / v407895 D (u 1 / u 3))))) +
      56 * w665436.w882494 S (X / v407895 D (u 1 / u 3)) d := by
    intro d
    have e := w665436.w058443 hS hτ d
    have k := w532320 d
    by_cases hz : w381277 D (S.w d) u
    · obtain ⟨i, hi⟩ := hz
      fin_cases i
      · have := w665436.w299892 hS hτ w513829 d hi
        omega
      · have := w665436.w335530 hS hτ w513829 d hi
        omega
      · have := w665436.w370480 hS hτ w513829 d hi
        omega
    · have := w665436.w476432 hS w513829 d hz
      omega
  refine ⟨⟨_, hfin, w784412, hsum⟩, fun w947021 d hz => ?_⟩
  have w029106 : ∀ d, 0 ≤ 98 * (w875373 (S.w d (v407895 D (u 1 / u 3))) +
      2 * min 0 (w875373 (S.w d (X / v407895 D (u 1 / u 3))))) +
      56 * w665436.w882494 S (X / v407895 D (u 1 / u 3)) d :=
    fun d => (w947021 d) ▸ w784412 d
  have h0 := w579418 (le_antisymm hsum (finsum_nonneg w029106)) d
  obtain ⟨i, hi⟩ := hz
  have := w665436.w592763 hS hτ d i hi
  omega

end w439130.w559789
