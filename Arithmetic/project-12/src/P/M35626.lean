import P.M38354
import P.M85440

noncomputable section

namespace w439130.w242815

open NumberField IsDedekindDomain Height Module w439130.w559789 w439130.w559789.Field w439130.w057554 w439130.w208215

section w820381

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem w818302 {x : L} (w905775 w915672 c2 c1 c0 : L) (w560602 : IsAlgebraic k w905775)
    (a3 : IsAlgebraic k w915672) (a2 : IsAlgebraic k c2) (a1 : IsAlgebraic k c1)
    (a0 : IsAlgebraic k c0) (w713276 : w905775 ≠ 0 ∨ w915672 ≠ 0)
    (h : w905775 * x ^ 4 + w915672 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 = 0) : IsAlgebraic k x := by
  by_contra hx
  have ht : Transcendental (algebraicClosure k L) x := Transcendental.algebraicClosure hx
  let e : ∀ c : L, IsAlgebraic k c → algebraicClosure k L :=
    fun c hc => ⟨c, mem_algebraicClosure_iff.mpr hc⟩
  let p : Polynomial (algebraicClosure k L) :=
    Polynomial.C (e w905775 w560602) * Polynomial.X ^ 4 + Polynomial.C (e w915672 a3) * Polynomial.X ^ 3 +
      Polynomial.C (e c2 a2) * Polynomial.X ^ 2 + Polynomial.C (e c1 a1) * Polynomial.X +
        Polynomial.C (e c0 a0)
  have hp : Polynomial.aeval x p = 0 := by simpa [p, e] using h
  have h0 := (transcendental_iff.mp ht) p hp
  have h4 : p.coeff 4 = e w905775 w560602 := by simp [p]
  have h3 : p.coeff 3 = e w915672 a3 := by simp [p]
  rw [h0, Polynomial.coeff_zero] at h4 h3
  rcases w713276 with w713276 | w713276
  · exact w713276 (congrArg Subtype.val h4).symm
  · exact w713276 (congrArg Subtype.val h3).symm

theorem w328096 {a : Fin 4 → L} (h : ∀ i, a i = 0) : ¬ w345138 k a := by
  rintro ⟨i, j, hij⟩
  exact hij (by rw [h i, zero_div]; exact isAlgebraic_zero)

theorem w541910 {N : ℕ} (hN : 0 < N) {a : Fin 4 → L}
    (σ : Equiv.Perm (Fin 4)) (h : ∀ i, a (σ i) ^ N = 0) : ¬ w345138 k a :=
  w328096 fun i => by
    have := h (σ.symm i)
    rw [σ.apply_symm_apply] at this
    exact (pow_eq_zero_iff hN.ne').mp this

theorem w036268 {N : ℕ} (hN : 0 < N) {a : Fin 4 → L}
    (σ : Equiv.Perm (Fin 4)) (m : Fin 4) (hm : a (σ m) ≠ 0)
    (h : ∀ i, IsAlgebraic k (a (σ i) ^ N / a (σ m) ^ N)) : ¬ w345138 k a := by
  have h' : ∀ i, IsAlgebraic k (a i / a (σ m)) := fun i => by
    have := h (σ.symm i)
    rw [σ.apply_symm_apply, ← div_pow] at this
    exact this.of_pow hN
  rintro ⟨i, j, hij⟩
  apply hij
  by_cases hj : a j = 0
  · rw [hj, div_zero]; exact isAlgebraic_zero
  have e : a i / a j = (a i / a (σ m)) * (a j / a (σ m))⁻¹ := by field_simp
  rw [e]
  exact (h' i).mul (h' j).inv

theorem w210512 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (u : Fin 4 → R) : w016495 (fun i => f (u i)) = f (w016495 u) := by
  simp [w016495, w324735, map_ofNat f]

theorem w639868 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : R × R) (i : Fin 4) : v477196 (f P.1, f P.2) i = f (v477196 P i) := by
  fin_cases i <;> simp [v477196, map_ofNat f]

theorem w586354 {E : Type} [Field E] [Algebra k E] (n : ℕ) :
    IsAlgebraic k (n : E) := by
  simpa using isAlgebraic_algebraMap (R := k) (A := E) (n : k)

theorem w297738 {E : Type} [Field E] [Algebra k E] {P : E × E}
    (h1 : IsAlgebraic k P.1) (h2 : IsAlgebraic k P.2) (i : Fin 4) :
    IsAlgebraic k (v477196 P i) := by
  have c2 : IsAlgebraic k (2 : E) := by simpa using w586354 (k := k) (E := E) 2
  have w915672 : IsAlgebraic k (3 : E) := by simpa using w586354 (k := k) (E := E) 3
  have w238667 : IsAlgebraic k (32 : E) := by
    simpa using w586354 (k := k) (E := E) 32
  fin_cases i
  · exact (((h1.pow 2).add w915672).sub (c2.mul h2)).pow 2
  · exact (((h1.pow 2).add w915672).add (c2.mul h2)).pow 2
  · exact c2.neg.mul ((h1.add isAlgebraic_one).pow 4)
  · exact w238667.neg


theorem w514221 (n : ℕ) [n.AtLeastTwo] :
    IsAlgebraic k (OfNat.ofNat n : L) := by
  convert w586354 (k := k) (E := L) n using 1

variable [CharZero L]

theorem w878870 {x y w : L} (hxy : y ^ 2 = x ^ 3 + x + 2)
    (hw : IsAlgebraic k w) (hrel : (x ^ 2 + 3 - w) ^ 2 = 4 * y ^ 2) : IsAlgebraic k x := by
  refine w818302 1 (-4) (6 - 2 * w) (-4) ((3 - w) ^ 2 - 8)
    ?_ ?_ ?_ ?_ ?_ (Or.inl one_ne_zero) (by linear_combination hrel + 4 * hxy)
  all_goals
    repeat'
      first
      | exact isAlgebraic_one
      | assumption
      | apply w514221
      | apply IsAlgebraic.neg
      | apply IsAlgebraic.add
      | apply IsAlgebraic.sub
      | apply IsAlgebraic.mul
      | apply IsAlgebraic.pow

theorem w779159 {x y r : L} (hxy : y ^ 2 = x ^ 3 + x + 2)
    (hr : IsAlgebraic k r) (hrel : (1 - r) * (x ^ 2 + 3) = 2 * (1 + r) * y) :
    IsAlgebraic k x := by
  refine w818302 ((1 - r) ^ 2) (-4 * (1 + r) ^ 2) (6 * (1 - r) ^ 2)
    (-4 * (1 + r) ^ 2) (9 * (1 - r) ^ 2 - 8 * (1 + r) ^ 2) ?_ ?_ ?_ ?_ ?_ ?_
    (by linear_combination ((1 - r) * (x ^ 2 + 3) + 2 * (1 + r) * y) * hrel +
      4 * (1 + r) ^ 2 * hxy)
  rotate_left 5
  · by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    have : r = 1 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
      linear_combination -this
    rw [this] at h2
    norm_num at h2
  all_goals
    repeat'
      first
      | exact isAlgebraic_one
      | assumption
      | apply w514221
      | apply IsAlgebraic.neg
      | apply IsAlgebraic.add
      | apply IsAlgebraic.sub
      | apply IsAlgebraic.mul
      | apply IsAlgebraic.pow

theorem w370809 {x y s : L} (hxy : y ^ 2 = x ^ 3 + x + 2)
    (hs : IsAlgebraic k s) (hrel : ((1 - s) * x ^ 2 - 2 * s * x + (3 - s)) ^ 2 = 4 * y ^ 2) :
    IsAlgebraic k x := by
  refine w818302 ((1 - s) ^ 2) (-4 * s * (1 - s) - 4)
    (4 * s ^ 2 + 2 * (1 - s) * (3 - s)) (-4 * s * (3 - s) - 4) ((3 - s) ^ 2 - 8)
    ?_ ?_ ?_ ?_ ?_ ?_ (by linear_combination hrel + 4 * hxy)
  rotate_left 5
  · by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    have : s = 1 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1
      linear_combination -this
    rw [this] at h2
    norm_num at h2
  all_goals
    repeat'
      first
      | exact isAlgebraic_one
      | assumption
      | apply w514221
      | apply IsAlgebraic.neg
      | apply IsAlgebraic.add
      | apply IsAlgebraic.sub
      | apply IsAlgebraic.mul
      | apply IsAlgebraic.pow

theorem w664577 {x y : L} (hxy : y ^ 2 = x ^ 3 + x + 2)
    (hxt : Transcendental k x) (i j : Fin 4) (hij : i ≠ j) :
    Transcendental k (v477196 (x, y) i / v477196 (x, y) j) := by
  have hX : x + 1 ≠ 0 := fun h => hxt (by
    have : x = -1 := by linear_combination h
    rw [this]; exact isAlgebraic_one.neg)
  have w169351 : ∀ p q : L, IsAlgebraic k (p / q) → IsAlgebraic k (q / p) := fun p q h => by
    rw [← inv_div]; exact h.inv
  have c2 : IsAlgebraic k (2 : L) := by simpa using w586354 (k := k) (E := L) 2
  have w349820 : IsAlgebraic k (16 : L) := by
    simpa using w586354 (k := k) (E := L) 16
  have w238667 : IsAlgebraic k (32 : L) := by
    simpa using w586354 (k := k) (E := L) 32
  have p0 : v477196 (x, y) 0 = (x ^ 2 + 3 - 2 * y) ^ 2 := rfl
  have p1 : v477196 (x, y) 1 = (x ^ 2 + 3 + 2 * y) ^ 2 := rfl
  have p2 : v477196 (x, y) 2 = -2 * (x + 1) ^ 4 := rfl
  have w042049 : v477196 (x, y) 3 = -32 := rfl
  have w551399 : IsAlgebraic k (v477196 (x, y) 2 / v477196 (x, y) 3) → IsAlgebraic k x := fun h => by
    rw [p2, w042049] at h
    have h1 : IsAlgebraic k ((x + 1) ^ 4) := by
      have e : (x + 1) ^ 4 = 16 * (-2 * (x + 1) ^ 4 / -32) := by ring
      rw [e]; exact w349820.mul h
    have e : x = (x + 1) - 1 := by ring
    rw [e]; exact (h1.of_pow (by norm_num)).sub isAlgebraic_one
  have w049066 : IsAlgebraic k (v477196 (x, y) 0 / v477196 (x, y) 3) → IsAlgebraic k x := fun h => by
    rw [p0, w042049] at h
    have hw : IsAlgebraic k (x ^ 2 + 3 - 2 * y) := by
      have e : (x ^ 2 + 3 - 2 * y) ^ 2 = -32 * ((x ^ 2 + 3 - 2 * y) ^ 2 / -32) := by ring
      exact IsAlgebraic.of_pow two_pos (by rw [e]; exact w238667.neg.mul h)
    exact w878870 hxy hw (by ring)
  have w680246 : IsAlgebraic k (v477196 (x, y) 1 / v477196 (x, y) 3) → IsAlgebraic k x := fun h => by
    rw [p1, w042049] at h
    have hw : IsAlgebraic k (x ^ 2 + 3 + 2 * y) := by
      have e : (x ^ 2 + 3 + 2 * y) ^ 2 = -32 * ((x ^ 2 + 3 + 2 * y) ^ 2 / -32) := by ring
      exact IsAlgebraic.of_pow two_pos (by rw [e]; exact w238667.neg.mul h)
    exact w878870 hxy hw (by ring)
  have w122741 : IsAlgebraic k (v477196 (x, y) 0 / v477196 (x, y) 1) → IsAlgebraic k x := fun h => by
    rw [p0, p1, ← div_pow] at h
    by_cases hw1 : x ^ 2 + 3 + 2 * y = 0
    · exact w878870 (w := 0) hxy isAlgebraic_zero
        (by linear_combination (x ^ 2 + 3 - 2 * y) * hw1)
    · have hr := div_mul_cancel₀ (x ^ 2 + 3 - 2 * y) hw1
      exact w779159 hxy (h.of_pow two_pos) (by linear_combination -hr)
  have w769808 : IsAlgebraic k (v477196 (x, y) 0 / v477196 (x, y) 2) → IsAlgebraic k x := fun h => by
    rw [p0, p2] at h
    set s := (x ^ 2 + 3 - 2 * y) / (x + 1) ^ 2 with w333378
    have w344415 : s ^ 2 = -2 * ((x ^ 2 + 3 - 2 * y) ^ 2 / (-2 * (x + 1) ^ 4)) := by
      rw [w333378]; field_simp
    have hs : s * (x + 1) ^ 2 = x ^ 2 + 3 - 2 * y := div_mul_cancel₀ _ (pow_ne_zero 2 hX)
    refine w370809 hxy (s := s)
      (IsAlgebraic.of_pow two_pos (by rw [w344415]; exact c2.neg.mul h)) ?_
    linear_combination -((1 - s) * x ^ 2 - 2 * s * x + (3 - s) + 2 * y) * hs
  have w169780 : IsAlgebraic k (v477196 (x, y) 1 / v477196 (x, y) 2) → IsAlgebraic k x := fun h => by
    rw [p1, p2] at h
    set s := (x ^ 2 + 3 + 2 * y) / (x + 1) ^ 2 with w333378
    have w344415 : s ^ 2 = -2 * ((x ^ 2 + 3 + 2 * y) ^ 2 / (-2 * (x + 1) ^ 4)) := by
      rw [w333378]; field_simp
    have hs : s * (x + 1) ^ 2 = x ^ 2 + 3 + 2 * y := div_mul_cancel₀ _ (pow_ne_zero 2 hX)
    refine w370809 hxy (s := s)
      (IsAlgebraic.of_pow two_pos (by rw [w344415]; exact c2.neg.mul h)) ?_
    linear_combination -((1 - s) * x ^ 2 - 2 * s * x + (3 - s) - 2 * y) * hs
  intro h
  apply hxt
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact w122741 h | exact w769808 h | exact w049066 h | exact w169780 h | exact w680246 h | exact w551399 h
    | exact w122741 (w169351 _ _ h) | exact w769808 (w169351 _ _ h) | exact w049066 (w169351 _ _ h)
    | exact w169780 (w169351 _ _ h) | exact w680246 (w169351 _ _ h) | exact w551399 (w169351 _ _ h)

end w820381

theorem w631841 : w500461 := by
  intro w116842 w645112 w646797 k L _ _ _ _ N a hN hC hg w696303 hsum w340610
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨j, hj⟩ := w340610
  set σ := v137121 j with hσ
  have w595136 : 0 < N := by omega
  let b : Fin 4 → L := fun i => a (σ i) ^ N
  have w285511 : ∑ i, b i = 0 := (Equiv.sum_comp σ (fun i => a i ^ N)).trans hsum
  have hbo : w016495 b = 0 := hj
  let f := algebraMap L (AlgebraicClosure L)
  have : CharZero (AlgebraicClosure L) := charZero_of_injective_algebraMap f.injective
  obtain ⟨c, hc⟩ := (w116842 (AlgebraicClosure L) (fun i => f (b i))).mp
    ⟨by rw [← map_sum, w285511, map_zero], by rw [w210512, hbo, map_zero]⟩
  have w579418 : (∀ i, b i = 0) → False := fun h =>
    w541910 w595136 σ h w696303
  have c2 : IsAlgebraic k (2 : L) := by simpa using w586354 (k := k) (E := L) 2
  have w238667 : IsAlgebraic k (32 : L) := by
    simpa using w586354 (k := k) (E := L) 32
  rcases hc with hc | ⟨P, hP, hc⟩
  · exfalso
    have e0 : f (b 0) = c * 1 := congrFun hc 0
    have e1 : f (b 1) = c * 1 := congrFun hc 1
    have e2 : f (b 2) = c * -2 := congrFun hc 2
    have w694113 : f (b 3) = c * 0 := congrFun hc 3
    have w462446 : b 3 = 0 := f.injective (by rw [w694113, mul_zero, map_zero])
    have w747348 : b 1 = b 0 := f.injective (by rw [e1, e0])
    have w583709 : b 2 = -2 * b 0 := f.injective (by rw [e2, map_mul, e0, map_neg, map_ofNat]; ring)
    by_cases h0 : b 0 = 0
    · apply w579418
      intro i
      fin_cases i
      · exact h0
      · exact w747348.trans h0
      · exact w583709.trans (by rw [h0, mul_zero])
      · exact w462446
    · have hm : a (σ 0) ≠ 0 := fun h => h0 (by show a (σ 0) ^ N = 0; rw [h, zero_pow w595136.ne'])
      refine w036268 w595136 σ 0 hm (fun i => ?_) w696303
      fin_cases i
      · show IsAlgebraic k (b 0 / b 0); rw [div_self h0]; exact isAlgebraic_one
      · show IsAlgebraic k (b 1 / b 0); rw [w747348, div_self h0]; exact isAlgebraic_one
      · show IsAlgebraic k (b 2 / b 0); rw [w583709, mul_div_assoc, div_self h0, mul_one]
        exact c2.neg
      · show IsAlgebraic k (b 3 / b 0); rw [w462446, zero_div]; exact isAlgebraic_zero
  · have e : ∀ i, f (b i) = c * v477196 P i := fun i => congrFun hc i
    have h32 : v477196 P 3 = -32 := rfl
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact w579418 fun i => f.injective (by rw [e i, zero_mul, map_zero])
    have w924906 : b 3 ≠ 0 := by
      intro h
      have := e 3
      rw [h, map_zero, h32] at this
      exact hc0 (by linear_combination this / 32)
    have w078760 : a (σ 3) ≠ 0 := fun h => w924906 (by show a (σ 3) ^ N = 0; rw [h, zero_pow w595136.ne'])
    let v : Fin 4 → L := fun i => -32 * b i / b 3
    have w573381 : ∀ i, v477196 P i = f (v i) := by
      intro i
      show v477196 P i = f (-32 * b i / b 3)
      simp only [map_div₀, map_mul, map_neg, map_ofNat]
      rw [e i, e 3, h32, eq_div_iff (mul_ne_zero hc0 (by norm_num))]
      ring
    have w775088 : ∀ i, IsAlgebraic k (v i) → IsAlgebraic k (a (σ i) ^ N / a (σ 3) ^ N) := by
      intro i h
      have e' : a (σ i) ^ N / a (σ 3) ^ N = (-32 : L)⁻¹ * v i := by
        show b i / b 3 = (-32 : L)⁻¹ * (-32 * b i / b 3)
        rw [mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]
      rw [e']
      exact w238667.neg.inv.mul h
    obtain ⟨d, w579870, hd⟩ := w645112
    by_cases hdP : Polynomial.aeval P.1 d = 0
    · exfalso
      have w813849 : IsAlgebraic ℚ P.1 := ⟨d, w579870, hdP⟩
      have h1 : IsAlgebraic k P.1 := w813849.tower_top k
      have w908465 : IsAlgebraic k (2 : AlgebraicClosure L) := by
        simpa using w586354 (k := k) (E := AlgebraicClosure L) 2
      have h2 : IsAlgebraic k P.2 := IsAlgebraic.of_pow two_pos (by
        rw [show P.2 ^ 2 = P.1 ^ 3 + P.1 + 2 from hP]
        exact ((h1.pow 3).add h1).add w908465)
      have w731994 : ∀ i, IsAlgebraic k (v i) := fun i => (isAlgebraic_algebraMap_iff f.injective).mp
        (by rw [← w573381 i]; exact w297738 h1 h2 i)
      exact w036268 w595136 σ 3 w078760 (fun i => w775088 i (w731994 i)) w696303
    obtain ⟨hx, hy⟩ := hd (AlgebraicClosure L) f.fieldRange P hP hdP
      (fun i => RingHom.mem_fieldRange.mpr ⟨v i, (w573381 i).symm⟩)
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.mp hx
    obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp hy
    have hxy : y ^ 2 = x ^ 3 + x + 2 := f.injective (by
      simp only [map_pow, map_add, map_ofNat]
      rw [hx, hy]
      exact hP)
    have w710571 : ∀ i, v477196 (x, y) i = v i := fun i => f.injective (by
      rw [← w639868, ← w573381]
      congr 1
      exact Prod.ext hx hy)
    have hxt : Transcendental k x := fun hxa => by
      have hya : IsAlgebraic k y := IsAlgebraic.of_pow two_pos (by
        rw [hxy]; exact ((hxa.pow 3).add hxa).add c2)
      exact w036268 w595136 σ 3 w078760
        (fun i => w775088 i (w710571 i ▸ w297738 (P := (x, y)) hxa hya i)) w696303
    have hX : x + 1 ≠ 0 := fun h => hxt (by
      have : x = -1 := by linear_combination h
      rw [this]; exact isAlgebraic_one.neg)
    have hz : (a (σ 2) / a (σ 3)) ^ N = (x + 1) ^ 4 / 16 := by
      rw [div_pow]
      have h2 : -2 * (x + 1) ^ 4 = -32 * b 2 / b 3 := w710571 2
      change b 2 / b 3 = _
      rw [eq_div_iff w924906] at h2
      rw [div_eq_div_iff w924906 (by norm_num)]
      linear_combination h2 / 2
    rcases (show N = 7 ∨ N = 8 ∨ 9 ≤ N by omega) with h7 | w376869 | w004267
    · exfalso
      have := w646797 k L (x, y) ((a (σ 2) / a (σ 3)) ^ 2 / (x + 1)) (1 / 256) 1 7 hC hxy hxt
        (by norm_num) (by norm_num) (by norm_num) (by
          rw [h7] at hz
          rw [Algebra.smul_def, div_pow, ← pow_mul, show 2 * 7 = 7 * 2 by norm_num, pow_mul, hz]
          dsimp only
          simp only [map_div₀, map_one, map_ofNat, pow_one]
          field_simp
          ring)
      omega
    · refine ⟨w376869, ?_⟩
      subst w376869
      intro i j hij
      have key : ∀ i' j', i' ≠ j' → Transcendental k (a (σ i') / a (σ j')) := by
        intro i' j' hij' halg
        have w820765 : IsAlgebraic k (b i' / b j') := by
          have := halg.pow 8
          rwa [div_pow] at this
        have e' : b i' / b j' = v477196 (x, y) i' / v477196 (x, y) j' := by
          rw [w710571, w710571]
          show b i' / b j' = (-32 * b i' / b 3) / (-32 * b j' / b 3)
          rw [div_div_div_cancel_right₀ w924906, mul_div_mul_left _ _ (by norm_num : (-32 : L) ≠ 0)]
        exact w664577 hxy hxt i' j' hij' (e' ▸ w820765)
      have := key (σ.symm i) (σ.symm j) (fun h => hij (σ.symm.injective h))
      simpa using this
    · exfalso
      have := w646797 k L (x, y) (a (σ 2) / a (σ 3)) (1 / 16) 4 N hC hxy hxt
        (by norm_num) (by norm_num) (by omega) (by
          rw [hz, Algebra.smul_def]
          dsimp only
          simp only [map_div₀, map_one, map_ofNat]
          ring)
      omega

end w439130.w242815
