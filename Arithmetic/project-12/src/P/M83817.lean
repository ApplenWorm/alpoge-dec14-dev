import P.M60787

noncomputable section

namespace w439130.w376741

open Classical w439130.w469703 w439130.w057554 IntermediateField

namespace w710202

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem w046069 (w : Valuation F Γ) (b : Fin 4 → F) (i : Fin 4) : w (b i) ≤ n746359 w b :=
  Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)

theorem w312799 (w : Valuation F Γ) (b : Fin 4 → F) :
    n746359 w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · simp only [max_le_iff]
    exact ⟨⟨w046069 w b 0, w046069 w b 1⟩, w046069 w b 2, w046069 w b 3⟩

theorem w678566 (w : Valuation F Γ) (b : Fin 4 → F) (h : ∀ i, b i ≠ 0) : 0 < n746359 w b :=
  lt_of_lt_of_le ((Valuation.pos_iff w).2 (h 0)) (w046069 w b 0)

theorem w887455 (w : Valuation F Γ) {x y : F} {N : Γ} (hm : max (w x) (w y) = N)
    (hs : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hm ▸ le_max_left _ _
  have hy : w y ≤ N := hm ▸ le_max_right _ _
  by_contra hc
  rcases lt_or_eq_of_le hx with hx' | hx'
  · have hy' : w y = N := by
      rcases max_choice (w x) (w y) with h | h <;> rw [h] at hm
      · exact absurd hm (ne_of_lt hx')
      · exact hm
    have w376869 : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, hy']; exact pow_lt_pow_left₀ hx' zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ w376869, map_pow, hy'] at hs
    exact lt_irrefl _ hs
  · have hy' : w y < N := lt_of_le_of_ne hy fun h => hc ⟨hx', h⟩
    have w376869 : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow, hx']; exact pow_lt_pow_left₀ hy' zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ w376869, map_pow, hx'] at hs
    exact lt_irrefl _ hs

end w710202

namespace w710202
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def w925765 (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) : Γ :=
  Finset.univ.sup fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)

theorem w146908 (w : Valuation F Γ) (b : Fin 4 → F) : n746359 w (w023256 b) = n746359 w b := by
  rw [w312799, w312799]; simp [w023256, max_comm]

theorem w822810 (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (w713276 : ∀ i, b i ≠ 0) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h : w022940 D w δ b) :
    (max (w (b 0)) (w (b 1)) < n746359 w b ∧ w (b 2) = n746359 w b ∧ w (b 3) = n746359 w b) ∨
    ((∀ i, w (b i) = n746359 w b) ∧ w (v132842 D b 0 1) < w925765 D w b ∧ w (v132842 D b 2 3) < w925765 D w b) := by
  have hN := w678566 w b w713276
  have w393059 : (0 : Γ) < n746359 w b ^ 8 := pow_pos hN 8
  have hbe : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination -heq
  unfold w022940 at h
  split_ifs at h with hem
  · left
    have hm : max (w (b 0)) (w (b 1)) < n746359 w b := by
      rwa [e721402, div_lt_one₀ hN] at hem
    have h23 : max (w (b 2)) (w (b 3)) = n746359 w b := by
      rw [w312799 w b] at hm ⊢
      rcases max_choice (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with h' | h' <;>
        rw [h'] at hm ⊢
      · exact absurd hm (lt_irrefl _)
    have hs : w (b 2 ^ 8 - b 3 ^ 8) < n746359 w b ^ 8 := by
      rw [hbe]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) ?_
      rw [map_pow, map_pow]
      exact max_lt (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_left _ _) hm) zero_le (by norm_num))
        (pow_lt_pow_left₀ (lt_of_le_of_lt (le_max_right _ _) hm) zero_le (by norm_num))
    exact ⟨hm, w887455 w h23 hs⟩
  · right
    obtain ⟨w570565, hnb, hnn, -⟩ := h
    have w912459 : max (w (b 0)) (w (b 1)) = n746359 w b := by
      refine le_antisymm (max_le (w046069 w b 0) (w046069 w b 1)) ?_
      rw [e721402, div_lt_one₀ hN] at hem
      exact not_lt.1 hem
    have w676891 : max (w (b 2)) (w (b 3)) = n746359 w b := by
      rw [e721402, w146908, div_eq_one_iff_eq (ne_of_gt hN)] at w570565
      rw [← w570565]; simp [w023256]
    have hs : w (b 0 ^ 8 - b 1 ^ 8) < n746359 w b ^ 8 := by
      rwa [o097893, div_lt_one₀ w393059] at hnb
    have hs' : w (b 2 ^ 8 - b 3 ^ 8) < n746359 w b ^ 8 := by rwa [hbe]
    obtain ⟨h0, h1⟩ := w887455 w w912459 hs
    obtain ⟨h2, h3⟩ := w887455 w w676891 hs'
    refine ⟨fun i => by fin_cases i <;> assumption, ?_⟩
    have hN2 : (0 : Γ) < n746359 w b ^ 2 := pow_pos hN 2
    rw [o153732, f670928, div_lt_div_iff_of_pos_right hN2, max_lt_iff] at hnn
    exact hnn

end w710202

namespace w710202
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem w836318 (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) :
    w (v132842 D a j i) = w (v132842 D a i j) := by
  rw [← Valuation.map_neg]; congr 1; simp only [v132842]; ring

theorem transfer (D : Derivation K F F) (w : Valuation F Γ) (a b : Fin 4 → F) (σ : Fin 4 → Fin 4)
    (hσ : Function.Surjective σ) (c : Fin 4 → F) (hc : ∀ x, D (c x) = 0) (hw : ∀ x, w (c x) = 1)
    (hb : ∀ x, b x = c x * a (σ x)) :
    (∀ x, w (b x) = w (a (σ x))) ∧ (∀ x y, w (v132842 D b x y) = w (v132842 D a (σ x) (σ y))) ∧
      n746359 w b = n746359 w a ∧ w925765 D w b = w925765 D w a := by
  have h1 : ∀ x, w (b x) = w (a (σ x)) := fun x => by rw [hb, map_mul, hw, one_mul]
  have h2 : ∀ x y, w (v132842 D b x y) = w (v132842 D a (σ x) (σ y)) := fun x y => by
    have : v132842 D b x y = c x * c y * v132842 D a (σ x) (σ y) := by
      simp only [v132842, hb, Derivation.leibniz, hc, smul_eq_mul]; ring
    rw [this, map_mul, map_mul, hw, hw, one_mul, one_mul]
  refine ⟨h1, h2, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact Finset.sup_le fun x _ => (h1 x).symm ▸ w046069 w a (σ x)
  · refine Finset.sup_le fun y _ => ?_
    obtain ⟨x, rfl⟩ := hσ y
    exact (h1 x) ▸ w046069 w b x
  · refine Finset.sup_le fun q _ => ?_
    rw [h2]; exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D a q.1 q.2))
      (Finset.mem_univ (σ q.1, σ q.2))
  · refine Finset.sup_le fun q _ => ?_
    obtain ⟨x, hx⟩ := hσ q.1
    obtain ⟨y, hy⟩ := hσ q.2
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2))
      (Finset.mem_univ (x, y))
    simp only at this
    rw [h2, hx, hy] at this
    exact this

theorem w140224 (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a b : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : Function.Surjective σ) (c : Fin 4 → F) (hc : ∀ x, D (c x) = 0)
    (hw : ∀ x, w (c x) = 1) (hb : ∀ x, b x = c x * a (σ x))
    (w713276 : ∀ i, b i ≠ 0) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h : w022940 D w δ b) :
    (w (a (σ 0)) < n746359 w a ∧ w (a (σ 1)) < n746359 w a ∧ w (a (σ 2)) = n746359 w a ∧
      w (a (σ 3)) = n746359 w a) ∨
    ((∀ i, w (a i) = n746359 w a) ∧ w (v132842 D a (σ 0) (σ 1)) < w925765 D w a ∧
      w (v132842 D a (σ 1) (σ 0)) < w925765 D w a ∧ w (v132842 D a (σ 2) (σ 3)) < w925765 D w a ∧
      w (v132842 D a (σ 3) (σ 2)) < w925765 D w a) := by
  obtain ⟨h1, h2, h3, h4⟩ := transfer D w a b σ hσ c hc hw hb
  rcases w822810 D w δ b w713276 heq h with ⟨hm, hb2, w924906⟩ | ⟨w264725, hp, hq⟩
  · left
    rw [max_lt_iff, h1, h1, h3] at hm
    rw [h1, h3] at hb2 w924906
    exact ⟨hm.1, hm.2, hb2, w924906⟩
  · right
    rw [h2, h4] at hp hq
    refine ⟨fun i => ?_, hp, by rwa [w836318], hq, by rwa [w836318]⟩
    obtain ⟨x, rfl⟩ := hσ i
    rw [← h1, w264725 x, h3]

end w710202

namespace w710202
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem w265577 [CharZero F] (D : Derivation K F F) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  have w376869 : (8 : F) * (a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
      a 2 ^ 7 * D (a 2)) = 0 := by
    push_cast at h; linear_combination h
  rcases mul_eq_zero.1 w376869 with h | h
  · norm_num at h
  · linear_combination h

theorem w364845 (w : Valuation F Γ) {x y z : F} {M : Γ} (h : x + y + z = 0) (hx : w x < M)
    (hy : w y < M) : w z < M := by
  have : z = -(x + y) := by linear_combination h
  rw [this, Valuation.map_neg]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)

theorem w184661 (w : Valuation F Γ) {u p : F} {N E : Γ} (hN : 0 < N) (hu : w u = N) :
    w (u ^ 7 * p) < N ^ 7 * E ↔ w p < E := by
  rw [map_mul, map_pow, hu]
  have h7 : (0 : Γ) < N ^ 7 := pow_pos hN 7
  constructor
  · intro h; by_contra h'
    exact absurd (mul_le_mul_of_nonneg_left (not_lt.1 h') (le_of_lt h7)) (not_le.2 h)
  · intro h; exact mul_lt_mul_of_pos_left h h7

theorem w980093 (w : Valuation F Γ) {u1 w780697 w991243 p1 p2 w042049 : F} {N E : Γ} (hN : 0 < N)
    (h1 : w u1 = N) (h2 : w w780697 = N) (h3 : w w991243 = N)
    (h : u1 ^ 7 * p1 + w780697 ^ 7 * p2 + w991243 ^ 7 * w042049 = 0) (hp1 : w p1 < E) (hp2 : w p2 < E) :
    w w042049 < E :=
  (w184661 w hN h3).1 (w364845 w h ((w184661 w hN h1).2 hp1) ((w184661 w hN h2).2 hp2))

theorem w708822 (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F)
    (h : ∀ x y : Fin 4, x < y → w (v132842 D a x y) < w925765 D w a) : False := by
  have hE : (0 : Γ) < w925765 D w a := lt_of_le_of_lt zero_le (h 0 1 (by decide))
  have : w925765 D w a < w925765 D w a := by
    refine (Finset.sup_lt_iff hE).2 fun q _ => ?_
    obtain ⟨x, y⟩ := q
    rcases lt_trichotomy x y with hxy | rfl | hxy
    · exact h x y hxy
    · simpa [v132842] using hE
    · rw [w836318]; exact h y x hxy
  exact lt_irrefl _ this

theorem v919740 [CharZero F] (D : Derivation K F F) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    (a 1) ^ 7 * v132842 D a 1 0 + (a 2) ^ 7 * v132842 D a 2 0 + (a 3) ^ 7 * v132842 D a 0 3 = 0 ∧
    (a 0) ^ 7 * v132842 D a 0 1 + (a 3) ^ 7 * v132842 D a 3 1 + (a 2) ^ 7 * v132842 D a 1 2 = 0 ∧
    (a 0) ^ 7 * v132842 D a 0 2 + (a 3) ^ 7 * v132842 D a 3 2 + (a 1) ^ 7 * v132842 D a 2 1 = 0 := by
  have hd := w265577 D a heq
  refine ⟨?_, ?_, ?_⟩ <;> simp only [v132842]
  · linear_combination (-(D (a 0))) * heq + a 0 * hd
  · linear_combination (D (a 1)) * heq - a 1 * hd
  · linear_combination (D (a 2)) * heq - a 2 * hd

variable [CharZero F] (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F)

theorem w143088 (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (w713276 : ∀ i, a i ≠ 0)
    (w264725 : ∀ i, w (a i) = n746359 w a) (w254759 : w (v132842 D a 0 1) < w925765 D w a)
    (h23 : w (v132842 D a 2 3) < w925765 D w a) (w574193 : w (v132842 D a 0 2) < w925765 D w a)
    (h13 : w (v132842 D a 1 3) < w925765 D w a) : False := by
  have hN := w678566 w a w713276
  obtain ⟨w575353, r1, -⟩ := v919740 D a heq
  have w214862 := w980093 w hN (w264725 1) (w264725 2) (w264725 3) w575353 (by rwa [w836318]) (by rwa [w836318])
  have h12 := w980093 w hN (w264725 0) (w264725 3) (w264725 2) r1 w254759 (by rwa [w836318])
  refine w708822 D w a fun x y hxy => ?_
  fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | assumption

theorem w894071 (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (w713276 : ∀ i, a i ≠ 0)
    (w264725 : ∀ i, w (a i) = n746359 w a) (w254759 : w (v132842 D a 0 1) < w925765 D w a)
    (h23 : w (v132842 D a 2 3) < w925765 D w a) (w214862 : w (v132842 D a 0 3) < w925765 D w a)
    (h12 : w (v132842 D a 1 2) < w925765 D w a) : False := by
  have hN := w678566 w a w713276
  obtain ⟨w575353, r1, -⟩ := v919740 D a heq
  have w228715 : (a 1) ^ 7 * v132842 D a 1 0 + (a 3) ^ 7 * v132842 D a 0 3 + (a 2) ^ 7 * v132842 D a 2 0 = 0 := by
    linear_combination w575353
  have w047157 : (a 0) ^ 7 * v132842 D a 0 1 + (a 2) ^ 7 * v132842 D a 1 2 + (a 3) ^ 7 * v132842 D a 3 1 = 0 := by
    linear_combination r1
  have w574193 := w980093 w hN (w264725 1) (w264725 3) (w264725 2) w228715 (by rwa [w836318]) w214862
  have h13 := w980093 w hN (w264725 0) (w264725 2) (w264725 3) w047157 w254759 h12
  rw [w836318] at w574193 h13
  refine w708822 D w a fun x y hxy => ?_
  fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | assumption

theorem w367960 (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (w713276 : ∀ i, a i ≠ 0)
    (w264725 : ∀ i, w (a i) = n746359 w a) (w574193 : w (v132842 D a 0 2) < w925765 D w a)
    (h13 : w (v132842 D a 1 3) < w925765 D w a) (w214862 : w (v132842 D a 0 3) < w925765 D w a)
    (h12 : w (v132842 D a 1 2) < w925765 D w a) : False := by
  have hN := w678566 w a w713276
  obtain ⟨-, r1, r2⟩ := v919740 D a heq
  have w047157 : (a 3) ^ 7 * v132842 D a 3 1 + (a 2) ^ 7 * v132842 D a 1 2 + (a 0) ^ 7 * v132842 D a 0 1 = 0 := by
    linear_combination r1
  have w095221 : (a 0) ^ 7 * v132842 D a 0 2 + (a 1) ^ 7 * v132842 D a 2 1 + (a 3) ^ 7 * v132842 D a 3 2 = 0 := by
    linear_combination r2
  have w254759 := w980093 w hN (w264725 3) (w264725 2) (w264725 0) w047157 (by rwa [w836318]) h12
  have h23 := w980093 w hN (w264725 0) (w264725 1) (w264725 3) w095221 w574193 (by rwa [w836318])
  rw [w836318] at h23
  refine w708822 D w a fun x y hxy => ?_
  fin_cases x <;> fin_cases y <;> first | exact absurd hxy (by decide) | assumption

end w710202

namespace w710202
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def sig (q : Fin 3 × Bool) : Fin 4 → Fin 4 :=
  if q.2 then ![![2, 3, 0, 1], ![1, 3, 0, 2], ![2, 1, 0, 3]] q.1
  else ![![0, 1, 2, 3], ![0, 2, 1, 3], ![0, 3, 2, 1]] q.1

def v111333 (ζ : F) (i : Fin 3) : Fin 4 → F := if i = 2 then ![1, ζ, 1, ζ] else fun _ => 1

theorem w918210 (q : Fin 3 × Bool) : Function.Surjective (sig q) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> decide

theorem w667821 (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) (x : Fin 4) :
    v157470 a ζ q x = v111333 ζ q.1 x * a (sig q x) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases x <;> simp [v157470, v992182, w002935, w023256, sig, v111333]

theorem w700883 (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h' | h' | h'
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h' (by norm_num)))
  · exact h'
  · exact absurd h (ne_of_gt (one_lt_pow₀ h' (by norm_num)))

theorem w500185 [CharZero F] (D : Derivation K F F) {ζ : F} (hz : ζ ^ 8 = -1) : D ζ = 0 := by
  have h := congrArg D hz
  rw [Derivation.leibniz_pow, map_neg, Derivation.map_one_eq_zero, neg_zero] at h
  simp only [nsmul_eq_mul, smul_eq_mul] at h
  have hζ : ζ ≠ 0 := by rintro rfl; norm_num at hz
  rcases mul_eq_zero.1 h with h | h
  · norm_num at h
  rcases mul_eq_zero.1 h with h | h
  · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) hζ
  · exact h

theorem w824304 [CharZero F] (D : Derivation K F F) {ζ : F} (hz : ζ ^ 8 = -1) (i : Fin 3)
    (x : Fin 4) :
    D (v111333 ζ i x) = 0 := by
  have := w500185 D hz
  unfold v111333; split_ifs <;> fin_cases x <;> simp [this]

theorem w308450 (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) (i : Fin 3) (x : Fin 4) :
    w (v111333 ζ i x) = 1 := by
  have := w700883 w hz
  unfold v111333; split_ifs <;> fin_cases x <;> simp [this]

theorem w018493 [CharZero F] (D : Derivation K F F) (a : Fin 4 → F) {ζ : F} (hz : ζ ^ 8 = -1)
    (hs : w897359 D a) (q : Fin 3 × Bool) : w897359 D (v157470 a ζ q) := by
  have hζ : ζ ≠ 0 := by rintro rfl; norm_num at hz
  have hD := w500185 D hz
  obtain ⟨heq, w713276, ⟨w802905, w538570, w179563⟩, w495259⟩ := hs
  refine ⟨?_, fun x => ?_, ?_, fun x y hxy => ?_⟩
  · obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s <;> simp [v157470, v992182, w002935, w023256, mul_pow, hz] <;>
      first | linear_combination heq | linear_combination -heq
  · rw [w667821]; exact mul_ne_zero (by unfold v111333; split_ifs <;> fin_cases x <;> simp [hζ]) (w713276 _)
  · obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s <;> refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
      simp [v157470, v992182, w002935, w023256, mul_pow, hz] at h <;>
      first
      | exact w802905 (by linear_combination h) | exact w802905 (by linear_combination -h)
      | exact w802905 (by linear_combination h + heq) | exact w802905 (by linear_combination h - heq)
      | exact w802905 (by linear_combination -h + heq) | exact w802905 (by linear_combination -h - heq)
      | exact w538570 (by linear_combination h) | exact w538570 (by linear_combination -h)
      | exact w538570 (by linear_combination h + heq) | exact w538570 (by linear_combination h - heq)
      | exact w538570 (by linear_combination -h + heq) | exact w538570 (by linear_combination -h - heq)
      | exact w179563 (by linear_combination h) | exact w179563 (by linear_combination -h)
      | exact w179563 (by linear_combination h + heq)
  · have hinj : Function.Injective (sig q) := Finite.injective_iff_surjective.2 (w918210 q)
    have : v132842 D (v157470 a ζ q) x y = v111333 ζ q.1 x * v111333 ζ q.1 y * v132842 D a (sig q x) (sig q y) := by
      simp only [v132842, w667821, Derivation.leibniz, w824304 D hz, smul_eq_mul]; ring
    rw [this]
    refine mul_ne_zero (mul_ne_zero ?_ ?_) (w495259 _ _ fun h => hxy (hinj h)) <;>
      (unfold v111333; split_ifs <;> fin_cases x <;> fin_cases y <;> simp [hζ])

end w710202

namespace w710202
variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]

theorem w022446 (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) {ζ : F}
    (hz : ζ ^ 8 = -1) (hs : w897359 D a) (q : Fin 3 × Bool) (h : w022940 D w δ (v157470 a ζ q)) :
    (w (a (sig q 0)) < n746359 w a ∧ w (a (sig q 1)) < n746359 w a ∧ w (a (sig q 2)) = n746359 w a ∧
      w (a (sig q 3)) = n746359 w a) ∨
    (w (a 0) = n746359 w a ∧ w (a 1) = n746359 w a ∧ w (a 2) = n746359 w a ∧ w (a 3) = n746359 w a ∧
      w (v132842 D a (sig q 0) (sig q 1)) < w925765 D w a ∧
      w (v132842 D a (sig q 1) (sig q 0)) < w925765 D w a ∧ w (v132842 D a (sig q 2) (sig q 3)) < w925765 D w a ∧
      w (v132842 D a (sig q 3) (sig q 2)) < w925765 D w a) := by
  have hb := w018493 D a hz hs q
  rcases w140224 D w δ a (v157470 a ζ q) (sig q) (w918210 q) (v111333 ζ q.1) (w824304 D hz q.1)
    (w308450 w hz q.1) (w667821 a ζ q) hb.ne hb.eq h with h | ⟨w264725, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨w264725 0, w264725 1, w264725 2, w264725 3, h⟩

set_option maxHeartbeats 800000 in
theorem v633342 (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) {ζ : F}
    (hz : ζ ^ 8 = -1) (hs : w897359 D a) (q q' : Fin 3 × Bool) (h : w022940 D w δ (v157470 a ζ q))
    (h' : w022940 D w δ (v157470 a ζ q')) : q'.1 = q.1 := by
  have w674330 := w022446 D w δ a hz hs q h
  have w399631 := w022446 D w δ a hz hs q' h'
  by_contra w713276
  have heq := hs.eq
  have w183632 := hs.ne
  obtain ⟨i, s⟩ := q
  obtain ⟨i', s'⟩ := q'
  fin_cases i <;> fin_cases i' <;> simp at w713276 <;> cases s <;> cases s' <;>
    simp [sig] at w674330 w399631 <;>
    rcases w674330 with ⟨x1, w838305, w862646, w023185⟩ | ⟨x1, w838305, w862646, w023185, w330657, w291764, w252284, w736149⟩ <;>
    rcases w399631 with ⟨w223984, y2, w501625, w822701⟩ | ⟨w223984, y2, w501625, w822701, w372155, w556408, w620099, w273586⟩ <;>
    first
    | order
    | exact w143088 D w a heq w183632 (fun i => by fin_cases i <;> assumption) ‹_› ‹_› ‹_› ‹_›
    | exact w894071 D w a heq w183632 (fun i => by fin_cases i <;> assumption) ‹_› ‹_› ‹_› ‹_›
    | exact w367960 D w a heq w183632 (fun i => by fin_cases i <;> assumption) ‹_› ‹_› ‹_› ‹_›

end w710202

namespace w710202
variable {K F : Type} [Field K] [Field F] [Algebra K F]

section approx
variable (w : Valuation F Γ) (δ : F → F) (hap : v090508 2 w δ)
include hap

theorem w408068 (x y : F) : w (δ (x * y) - x * δ y - y * δ x) ≤ w 2 * (w x * w y) := by
  have h := hap.mul x y
  simpa only [Nat.cast_ofNat] using h

theorem w349405 : w (δ 1) ≤ w 2 := by
  have h := w408068 w δ hap 1 1
  rw [one_mul, one_mul, map_one, mul_one, mul_one] at h
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem w809670 (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y = (δ (x * y) - x * δ y - y * δ x) / (x * y) := by
    field_simp; ring
  have hp : (0 : Γ) < w x * w y := by
    rw [← map_mul]; exact (Valuation.pos_iff w).2 (mul_ne_zero hx hy)
  rw [e, Valuation.map_div, map_mul, div_le_iff₀ hp]
  exact w408068 w δ hap x y

theorem w450825 (x : F) (hx : x ≠ 0) (n : ℕ) :
    w (δ (x ^ (n + 1)) / x ^ (n + 1) - (n + 1 : F) * (δ x / x)) ≤ w 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : δ (x ^ (n + 1 + 1)) / x ^ (n + 1 + 1) - ((n + 1 + 1 : ℕ) : F) * (δ x / x) =
        (δ (x ^ (n + 1) * x) / (x ^ (n + 1) * x) - δ (x ^ (n + 1)) / x ^ (n + 1) - δ x / x) +
        (δ (x ^ (n + 1)) / x ^ (n + 1) - (n + 1 : F) * (δ x / x)) := by
      rw [pow_succ]; push_cast; ring
    push_cast at e ⊢
    rw [e]
    exact le_trans (Valuation.map_add _ _ _)
      (max_le (w809670 w δ hap _ _ (pow_ne_zero _ hx) hx) ih)

theorem w611318 (h : F) (hh : h ≠ 0) : w (δ h⁻¹ / h⁻¹ + δ h / h) ≤ w 2 := by
  have l := w809670 w δ hap h h⁻¹ hh (inv_ne_zero hh)
  rw [mul_inv_cancel₀ hh, div_one] at l
  have e : δ h⁻¹ / h⁻¹ + δ h / h = δ 1 - (δ 1 - δ h / h - δ h⁻¹ / h⁻¹) := by ring
  rw [e]
  refine le_trans (Valuation.map_sub _ _ _) (max_le (w349405 w δ hap) l)

theorem w022456 (hw : w 2 < 1) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g / h ^ 8) / (g / h ^ 8) - δ g / g + 8 * (δ h / h)) ≤ w 2 := by
  have hk : h⁻¹ ≠ 0 := inv_ne_zero hh
  have e1 := w809670 w δ hap g (h⁻¹ ^ 8) hg (pow_ne_zero _ hk)
  have e2 := w450825 w δ hap h⁻¹ hk 7
  have w694113 := w611318 w δ hap h hh
  have w078352 : w (8 : F) ≤ 1 := by
    have : (8 : F) = 2 ^ 3 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le (le_of_lt hw)
  have hq : g / h ^ 8 = g * h⁻¹ ^ 8 := by rw [inv_pow, div_eq_mul_inv]
  have e : δ (g / h ^ 8) / (g / h ^ 8) - δ g / g + 8 * (δ h / h) =
      (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g - δ (h⁻¹ ^ 8) / h⁻¹ ^ 8) +
      (δ (h⁻¹ ^ (7 + 1)) / h⁻¹ ^ (7 + 1) - ((7 : ℕ) + 1 : F) * (δ h⁻¹ / h⁻¹)) +
      8 * (δ h⁻¹ / h⁻¹ + δ h / h) := by
    rw [hq]; norm_num; ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
    (max_le e1 e2)) ?_)
  rw [map_mul]
  calc w 8 * w (δ h⁻¹ / h⁻¹ + δ h / h) ≤ 1 * w 2 := mul_le_mul' w078352 w694113
    _ = w 2 := one_mul _

end approx

theorem w748775 (D : Derivation K F F) (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h + symbol D δ (g / h ^ 8) h⁻¹ =
      -((δ (g / h ^ 8) / (g / h ^ 8) - δ g / g + 8 * (δ h / h)) * (D h / h)) -
      (δ h⁻¹ / h⁻¹ + δ h / h) * (D g / g - 8 * (D h / h)) := by
  unfold symbol
  rw [Derivation.leibniz_div, Derivation.leibniz_inv, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  generalize δ (g / h ^ 8) = A
  generalize δ h⁻¹ = B
  generalize δ g = C
  generalize δ h = E
  field_simp
  ring

end w710202

namespace w710202
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem w030966 (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    v641011 (w023256 b) = v641011 b := by
  simp only [v641011, w023256, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination -heq

theorem w322228 (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (w713276 : ∀ i, b i ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hbe : v641011 b ≠ 0) (h2 : (2 : F) ≠ 0) :
    w163276 D δ b - w163276 D δ (w023256 b) =
      -(v641011 b / b 3 ^ 8 * lam D b ^ 2 *
        ((δ ((v641011 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) / ((v641011 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) -
          δ (v641011 b / b 3 ^ 8) / (v641011 b / b 3 ^ 8) + 8 * (δ (b 1 / b 3) / (b 1 / b 3))) / 2) /
        (b 1 / b 3) ^ 4) -
      4 * (δ (b 1 / b 3)⁻¹ / (b 1 / b 3)⁻¹ + δ (b 1 / b 3) / (b 1 / b 3)) * lam D b *
        (b 0 / b 3) ^ 7 * (v132842 D b 1 0 / (b 1 * b 3)) / (b 1 / b 3) ^ 4 := by
  have h0 := w713276 0; have h1 := w713276 1; have h3 := w713276 3
  have hg : v641011 b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ h3)
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero h1 h3
  have s := w748775 D δ (v641011 b / b 3 ^ 8) (b 1 / b 3) hg hh
  have w986238 : w163276 D δ (w023256 b) = v641011 b * -lam D b *
      symbol D δ ((v641011 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) (b 1 / b 3)⁻¹ / (2 * b 3 ^ 4 * b 1 ^ 4) := by
    have e2 : v641011 b / b 1 ^ 8 = (v641011 b / b 3 ^ 8) / (b 1 / b 3) ^ 8 := by
      rw [div_pow]; field_simp
    have w694113 : b 3 / b 1 = (b 1 / b 3)⁻¹ := by rw [inv_div]
    have w033666 : lam D (w023256 b) = -lam D b := by
      simp only [lam, v132842, w023256]; simp; field_simp; ring
    rw [← e2, ← w694113, ← w033666, ← w030966 b heq]
    rfl
  have w005041 : D (b 1 / b 3) / (b 1 / b 3) = lam D b := by
    simp only [lam, v132842]; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have w894435 : D (v641011 b / b 3 ^ 8) / (v641011 b / b 3 ^ 8) - 8 * (D (b 1 / b 3) / (b 1 / b 3)) =
      8 * b 0 ^ 7 * v132842 D b 1 0 / (v641011 b * b 1) := by
    have hb : v641011 b = b 0 ^ 8 - b 1 ^ 8 := rfl
    rw [Derivation.leibniz_div, Derivation.leibniz_div, hb, map_sub, Derivation.leibniz_pow,
      Derivation.leibniz_pow, Derivation.leibniz_pow]
    rw [hb] at hbe
    simp only [smul_eq_mul, nsmul_eq_mul, v132842]
    have w729057 : b 0 ^ 8 - b 1 ^ 8 ≠ 0 := hbe
    field_simp
    ring
  rw [w986238]
  unfold w163276
  rw [w894435, w005041] at s
  generalize δ ((v641011 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) = A at s ⊢
  generalize δ (b 1 / b 3)⁻¹ = B at s ⊢
  generalize δ (v641011 b / b 3 ^ 8) = C at s ⊢
  generalize δ (b 1 / b 3) = E at s ⊢
  generalize symbol D δ (v641011 b / b 3 ^ 8) (b 1 / b 3) = X at s ⊢
  generalize symbol D δ ((v641011 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) (b 1 / b 3)⁻¹ = Y at s ⊢
  linear_combination (norm := skip) (v641011 b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4)) * s
  field_simp
  ring

end w710202

namespace w710202
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem w784413 (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (w713276 : ∀ i, b i ≠ 0) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (hbe : v641011 b ≠ 0)
    (h2 : (2 : F) ≠ 0) (hw : w 2 < 1) (hap : v090508 2 w δ) (w264725 : ∀ i, w (b i) = n746359 w b) :
    w (w163276 D δ b - w163276 D δ (w023256 b)) ≤ max (o097893 w b * f670928 D w b ^ 2) (o153732 D w b * f670928 D w b) := by
  have hN := w678566 w b w713276
  have w595136 : n746359 w b ≠ 0 := ne_of_gt hN
  have hg : v641011 b / b 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ (w713276 3))
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero (w713276 1) (w713276 3)
  have w274854 := w022456 w δ hap hw (v641011 b / b 3 ^ 8) (b 1 / b 3) hg hh
  have w651994 := w611318 w δ hap (b 1 / b 3) hh
  rw [w322228 D δ b w713276 heq hbe h2]
  generalize (δ ((v641011 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) / ((v641011 b / b 3 ^ 8) / (b 1 / b 3) ^ 8) -
    δ (v641011 b / b 3 ^ 8) / (v641011 b / b 3 ^ 8) + 8 * (δ (b 1 / b 3) / (b 1 / b 3))) = e1 at w274854 ⊢
  generalize (δ (b 1 / b 3)⁻¹ / (b 1 / b 3)⁻¹ + δ (b 1 / b 3) / (b 1 / b 3)) = e2 at w651994 ⊢
  have w814908 : w (v641011 b / b 3 ^ 8) = o097893 w b := by rw [Valuation.map_div, map_pow, w264725 3]; rfl
  have w132972 : w (b 1 / b 3) = 1 := by rw [Valuation.map_div, w264725, w264725, div_self w595136]
  have wr : w (b 0 / b 3) = 1 := by rw [Valuation.map_div, w264725, w264725, div_self w595136]
  have hN2 : (0 : Γ) < n746359 w b ^ 2 := pow_pos hN 2
  have wl : w (lam D b) ≤ f670928 D w b := by
    rw [lam, Valuation.map_div, map_mul, w264725, w264725, ← sq, f670928, div_le_div_iff_of_pos_right hN2]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (v132842 D b q.1 q.2)) (Finset.mem_univ (3, 1))
  have wp : w (v132842 D b 1 0 / (b 1 * b 3)) ≤ o153732 D w b := by
    rw [Valuation.map_div, map_mul, w264725, w264725, ← sq, o153732, div_le_div_iff_of_pos_right hN2,
      w836318]
    exact le_max_left _ _
  have w465223 : (0 : Γ) < w 2 := (Valuation.pos_iff w).2 h2
  have w392929 : w (4 : F) ≤ 1 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le (le_of_lt hw)
  refine le_trans (Valuation.map_sub _ _ _) (max_le_max ?_ ?_)
  · rw [Valuation.map_neg, Valuation.map_div, map_pow, w132972, one_pow, div_one, map_mul, map_mul,
      map_pow, w814908, Valuation.map_div]
    calc o097893 w b * w (lam D b) ^ 2 * (w e1 / w 2) ≤ o097893 w b * f670928 D w b ^ 2 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le wl 2))
            ((div_le_one₀ w465223).2 w274854)
      _ = o097893 w b * f670928 D w b ^ 2 := mul_one _
  · rw [Valuation.map_div, map_pow, w132972, one_pow, div_one, map_mul, map_mul, map_mul, map_mul,
      map_pow, wr, one_pow, mul_one]
    have h42 : w 4 * w e2 ≤ 1 := mul_le_one' w392929 (le_trans w651994 (le_of_lt hw))
    calc w 4 * w e2 * w (lam D b) * w (v132842 D b 1 0 / (b 1 * b 3)) ≤ 1 * f670928 D w b * o153732 D w b :=
          mul_le_mul' (mul_le_mul' h42 wl) wp
      _ = o153732 D w b * f670928 D w b := by rw [one_mul, mul_comm]

end w710202

namespace w710202
variable {K F : Type} [Field K] [Field F] [Algebra K F]

omit [Field F] in
theorem w055391 (b : Fin 4 → F) : w023256 (w023256 b) = b := by
  funext x; fin_cases x <;> rfl

theorem w229234 (w : Valuation F Γ) (b : Fin 4 → F) (w713276 : ∀ i, b i ≠ 0) : e721402 w b ≤ 1 := by
  rw [e721402, div_le_one₀ (w678566 w b w713276)]
  exact max_le (w046069 w b 0) (w046069 w b 1)

theorem w419852 (w : Valuation F Γ) (M : Γ) (x y : F) (hd : w (x - y) ^ 2 ≤ M) :
    max M (w x ^ 2) = max M (w y ^ 2) := by
  have key : ∀ u v : F, w (u - v) ^ 2 ≤ M → w u ^ 2 ≤ max M (w v ^ 2) := by
    intro u v h
    have t := w.map_add v (u - v)
    rw [add_sub_cancel] at t
    rcases le_total (w v) (w (u - v)) with h' | h'
    · rw [max_eq_right h'] at t
      exact le_max_of_le_left (le_trans (pow_le_pow_left₀ zero_le t 2) h)
    · rw [max_eq_left h'] at t
      exact le_max_of_le_right (pow_le_pow_left₀ zero_le t 2)
  have hd' : w (y - x) ^ 2 ≤ M := by rwa [Valuation.map_sub_swap]
  exact le_antisymm (max_le (le_max_left _ _) (key x y hd))
    (max_le (le_max_left _ _) (key y x hd'))

theorem w304026 (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    f670928 D w (w023256 b) = f670928 D w b := by
  have t := transfer D w b (w023256 b) ![2, 3, 0, 1] (by decide) (fun _ => 1)
    (fun _ => Derivation.map_one_eq_zero D) (fun _ => map_one w)
    (fun x => by fin_cases x <;> simp [w023256])
  show w925765 D w (w023256 b) / n746359 w (w023256 b) ^ 2 = w925765 D w b / n746359 w b ^ 2
  rw [t.2.2.2, w146908]

theorem w858483 (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    o153732 D w (w023256 b) = o153732 D w b := by
  unfold o153732; rw [w146908, max_comm]; rfl

theorem w547799 (w : Valuation F Γ) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) : o097893 w (w023256 b) = o097893 w b := by
  unfold o097893; rw [w030966 b heq, w146908]

theorem w172618 (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    w130820 D w δ (w023256 b) = w130820 D w δ b := by
  have hk : ∀ k, w021641 k (w023256 b) = w021641 (![2, 3, 0, 1] k) b := by
    intro k; funext x; fin_cases k <;> fin_cases x <;> rfl
  unfold w130820
  simp only [hk]
  apply le_antisymm
  · exact Finset.sup_le fun k _ =>
      Finset.le_sup (f := fun k => w743370 D w δ (w021641 k b)) (Finset.mem_univ _)
  · refine Finset.sup_le fun k _ => ?_
    obtain ⟨j, rfl⟩ : ∃ j, ![(2 : Fin 4), 3, 0, 1] j = k := by fin_cases k <;> decide
    exact Finset.le_sup (f := fun k => w743370 D w δ (w021641 (![2, 3, 0, 1] k) b)) (Finset.mem_univ j)

theorem w845403 [CharZero F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (b : Fin 4 → F) (hs : w897359 D b) (hw : w 2 < 1) (hap : v090508 2 w δ) (hr : w022940 D w δ b)
    (hr' : w022940 D w δ (w023256 b)) :
    w211410 D w δ b = w211410 D w δ (w023256 b) ∧ w359541 D w δ b = w359541 D w δ (w023256 b) := by
  have w713276 := hs.ne
  have heq := hs.eq
  have hbe : v641011 b ≠ 0 := sub_ne_zero.2 hs.off.1
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hN := w678566 w b w713276
  have hem : e721402 w b = 1 := by
    by_contra hc
    have hlt : e721402 w b < 1 := lt_of_le_of_ne (w229234 w b w713276) hc
    have w367731 := hr'
    unfold w022940 at w367731
    have ha : ¬ e721402 w (w023256 b) < 1 := by
      rcases w822810 D w δ b w713276 heq hr with ⟨-, h2', w977972⟩ | ⟨w264725, -⟩
      · rw [e721402, w146908, div_lt_one₀ hN]
        simp [w023256, h2', w977972]
      · rw [e721402, div_lt_one₀ hN] at hlt
        exact absurd hlt (by rw [w264725 0, w264725 1, max_self]; exact lt_irrefl _)
    rw [ite_eq_right_of_eq_false _ _ (eq_false ha), w055391] at w367731
    exact hc w367731.1
  have hr1 := hr
  unfold w022940 at hr1
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hem]; exact lt_irrefl 1))] at hr1
  obtain ⟨w128328, hnb, -, -⟩ := hr1
  have w264725 : ∀ i, w (b i) = n746359 w b := by
    rcases w822810 D w δ b w713276 heq hr with ⟨hm, -⟩ | ⟨w264725, -⟩
    · rw [e721402, div_eq_one_iff_eq (ne_of_gt hN)] at hem
      exact absurd hm (by rw [hem]; exact lt_irrefl _)
    · exact w264725
  have close := w784413 D w δ b w713276 heq hbe h2 hw hap w264725
  have w100791 : (0 : Γ) < w 4 := (Valuation.pos_iff w).2 (by norm_num)
  have w392929 : w (4 : F) ≤ 1 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le (le_of_lt hw)
  have hpos : o097893 w b ^ 2 * f670928 D w b ^ 4 ≤ p531163 D w b := by
    rw [p531163, hem, one_pow, one_pow, one_mul, mul_one]
    rw [le_div_iff₀ (lt_of_lt_of_le w100791 (le_max_right _ _)), mul_comm (f670928 D w b ^ 4)]
    exact mul_le_of_le_one_right zero_le (max_le (le_of_lt hnb) w392929)
  have hd : w (w163276 D δ b - w163276 D δ (w023256 b)) ^ 2 ≤
      max ((o153732 D w b * f670928 D w b) ^ 2) (p531163 D w b) := by
    refine le_trans (pow_le_pow_left₀ zero_le close 2) ?_
    rcases le_total (o097893 w b * f670928 D w b ^ 2) (o153732 D w b * f670928 D w b) with h | h
    · rw [max_eq_right h]; exact le_max_left _ _
    · rw [max_eq_left h]; refine le_max_of_le_right (le_trans (le_of_eq ?_) hpos)
      rw [mul_pow, ← pow_mul]
  have hz2 : w211410 D w δ b = w211410 D w δ (w023256 b) := by
    unfold w211410
    rw [w858483, w304026, w547799 w b heq, w128328, hem, one_pow]
    have hp : p531163 D w (w023256 b) = p531163 D w b := by
      unfold p531163; rw [w547799 w b heq, w304026, hem, w128328]
    rw [hp, ite_eq_left_of_eq_true _ _ (eq_true hnb), ite_eq_left_of_eq_true _ _ (eq_true hnb)]
    exact w419852 w _ _ _ hd
  refine ⟨hz2, ?_⟩
  unfold w359541
  rw [← hz2, hem, w128328, w304026, w858483, w172618]

end w710202

theorem w710202 : w243529 := by
  intro _ K F _ _ _ _ _ D w δ a ζ hw hap hz hs q
  have : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  refine ⟨w710202.w018493 D a hz hs q, fun hq => ?_⟩
  have hex : ∃ q, w022940 D w δ (v157470 a ζ q) := ⟨q, hq⟩
  have key : ∀ q0, w022940 D w δ (v157470 a ζ q0) → q0.1 = q.1 →
      w211410 D w δ (v157470 a ζ q0) = w211410 D w δ (v157470 a ζ q) ∧
      w359541 D w δ (v157470 a ζ q0) = w359541 D w δ (v157470 a ζ q) := by
    intro q0 h0 h1
    obtain ⟨i, s⟩ := q
    obtain ⟨i0, s0⟩ := q0
    simp only at h1
    subst h1
    have hb : w897359 D (w002935 ζ i0 a) := by
      simpa [v157470, v992182] using w710202.w018493 D a hz hs (i0, false)
    cases s0 <;> cases s
    · exact ⟨rfl, rfl⟩
    · simp only [v157470, v992182] at h0 hq ⊢
      exact w710202.w845403 D w δ _ hb hw hap h0 hq
    · simp only [v157470, v992182] at h0 hq ⊢
      obtain ⟨e1, e2⟩ := w710202.w845403 D w δ _ hb hw hap hq h0
      exact ⟨e1.symm, e2.symm⟩
    · exact ⟨rfl, rfl⟩
  have hu := w710202.v633342 D w δ a hz hs q hex.choose hq hex.choose_spec
  refine ⟨?_, ?_, fun q' hq' => w710202.v633342 D w δ a hz hs q q' hq hq'⟩
  · unfold w486531; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact (key _ hex.choose_spec hu).1
  · unfold v676901; rw [dite_eq_left_of_eq_true (eq_true hex)]; exact (key _ hex.choose_spec hu).2

end w439130.w376741
