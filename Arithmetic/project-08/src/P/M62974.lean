module
public import P.M69495

@[expose] public section

namespace w387988.w746454

open w387988 w351061 Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime]

section Reduce

variable {K : Type} [Field K] (χ : w012249 p →+* K)

noncomputable def w915798 (z : ℂ) : K :=
  if h : z ∈ w012249 p then χ ⟨z, h⟩ else 0

theorem w807353 {z : ℂ} (h : z ∈ w012249 p) : w915798 χ z = χ ⟨z, h⟩ := by
  simp [w915798, h]

theorem w647733 {z w : ℂ} (hz : z ∈ w012249 p) (hw : w ∈ w012249 p) :
    w915798 χ (z + w) = w915798 χ z + w915798 χ w := by
  rw [w807353 χ (add_mem hz hw), w807353 χ hz, w807353 χ hw, ← map_add]
  rfl

theorem w539692 {z w : ℂ} (hz : z ∈ w012249 p) (hw : w ∈ w012249 p) :
    w915798 χ (z * w) = w915798 χ z * w915798 χ w := by
  rw [w807353 χ (mul_mem hz hw), w807353 χ hz, w807353 χ hw, ← map_mul]
  rfl

theorem w548130 (m : ℕ) : w915798 χ (m : ℂ) = m := by
  rw [w807353 χ (natCast_mem _ m), ← map_natCast χ m]
  rfl

theorem w071696 (m : ℤ) : w915798 χ (m : ℂ) = m := by
  rw [w807353 χ (intCast_mem _ m), ← map_intCast χ m]
  rfl

theorem w254696 : w915798 χ 0 = 0 := by exact_mod_cast w548130 χ 0

theorem w552920 : w915798 χ 1 = 1 := by exact_mod_cast w548130 χ 1

theorem w037551 {ι : Type*} (t : Finset ι) (f : ι → ℂ)
    (h : ∀ i ∈ t, f i ∈ w012249 p) :
    w915798 χ (∑ i ∈ t, f i) = ∑ i ∈ t, w915798 χ (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [w254696]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      w647733 χ (h a (Finset.mem_insert_self a t))
        (sum_mem fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

end Reduce

theorem w207709 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ w012249 p := by
  unfold w012249
  exact Subring.subset_closure (Set.mem_singleton _)

theorem w020658 (s t : ZMod p) : w341795 (s + t) = w341795 s * w341795 t := by
  simp only [w341795, mul_add, AddChar.map_add_eq_mul]

theorem w494699 : w341795 (0 : ZMod p) = 1 := by
  simp [w341795]

theorem w980348 (t : ZMod p) : w341795 t ∈ w012249 p := by
  have h : w341795 t = (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ ((48 : ZMod p)⁻¹ * t).val := by
    rw [w341795, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [h]
  exact pow_mem w207709 _

theorem w477948 (t : ZMod p) : w341795 t * w341795 (-t) = 1 := by
  rw [← w020658, add_neg_cancel, w494699]

theorem w548617 (w310665 : (48 : ZMod p) ≠ 0) : ∑ t : ZMod p, w341795 t = 0 := by
  have w713276 : (ZMod.stdAddChar (N := p)).mulShift (48 : ZMod p)⁻¹ ≠ 1 :=
    ZMod.isPrimitive_stdAddChar p (inv_ne_zero w310665)
  simpa [AddChar.mulShift_apply, w341795] using AddChar.sum_eq_zero_of_ne_one w713276

theorem v310393 {z : ℂ} (hz : z ∈ w012249 p) :
    starRingEnd ℂ z ∈ w012249 p := by
  have hgen : starRingEnd ℂ (ZMod.stdAddChar (1 : ZMod p)) ∈ w012249 p := by
    rw [← AddChar.map_neg_eq_conj]
    have h : (ZMod.stdAddChar (-1 : ZMod p) : ℂ) =
        (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (-1 : ZMod p).val := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [h]
    exact pow_mem w207709 _
  have w428092 : (w012249 p).map (starRingEnd ℂ) ≤ w012249 p := by
    unfold w012249
    rw [RingHom.map_closure, Subring.closure_le]
    rintro _ ⟨y, hy, rfl⟩
    rw [Set.mem_singleton_iff.1 hy]
    exact hgen
  exact w428092 ⟨z, hz, rfl⟩

theorem w155157 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g h : SL(2, ZMod p))
    (f : (Fin 3 → ZMod p) → ℂ) : w849359 ρ (g * h) f = w849359 ρ g (w849359 ρ h f) := by
  funext x
  simp only [w849359, map_mul, Matrix.mul_apply]
  rw [Finset.sum_congr rfl fun y _ => by rw [Finset.prod_univ_sum]]
  simp only [Fintype.piFinset_univ, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

def w196306 (n : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-6 : ℤ) 6).filter
    fun w => w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 2 * n ∧ (6 : ℤ) ∣ w 0 + w 1 + w 2

theorem w214643 {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) :
    (w196306 n).card ≤ 36 ∧ 0 < (w196306 n).card := by
  rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem w413723 {n : ℕ} {w : Fin 3 → ℤ} : w ∈ w196306 n ↔ (∀ i, -6 ≤ w i ∧ w i ≤ 6) ∧
    w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 2 * n ∧ (6 : ℤ) ∣ w 0 + w 1 + w 2 := by
  simp [w196306, Fintype.mem_piFinset]

theorem w850205 {n : ℕ} (hn : n ≤ 19) {w : Fin 3 → ℤ} (hw : w ⬝ᵥ w = 2 * n)
    (w911673 : (6 : ℤ) ∣ ∑ i, w i) : w ∈ w196306 n := by
  simp only [dotProduct, Fin.sum_univ_three] at hw w911673
  have hn' : (n : ℤ) ≤ 19 := by exact_mod_cast hn
  refine w413723.2 ⟨fun i => ?_, hw, w911673⟩
  fin_cases i <;> simp <;> constructor <;>
    nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1), mul_self_nonneg (w 2)]

theorem w445131 (hp : 13 ≤ p) {n : ℕ} {w w' : Fin 3 → ℤ} (hw : w ∈ w196306 n)
    (hw' : w' ∈ w196306 n) (h : (fun i => (w i : ZMod p)) = fun i => (w' i : ZMod p)) : w = w' := by
  funext i
  have hi := congrFun h i
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hi
  have b := (w413723.1 hw).1 i
  have b' := (w413723.1 hw').1 i
  have hlt : |w' i - w i| < (p : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hi hlt
  omega

theorem w418503 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : w787283 n κ)
    {w : Fin 3 → ℤ} (hw : w ∈ w196306 n) : κ w = 1 ∨ κ w = -1 := by
  obtain ⟨-, hsq, w911673⟩ := w413723.1 hw
  have h := hκ.1 w
  have hc : (6 : ℤ) ∣ ∑ i, w i ∧ w ⬝ᵥ w ≡ 2 * n [ZMOD 48] := by
    refine ⟨by simpa [Fin.sum_univ_three] using w911673, ?_⟩
    simp only [dotProduct, Fin.sum_univ_three]
    rw [hsq]
  simp only [hc, and_self, ite_true] at h
  have h2 : (κ w - 1) * (κ w + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h1 | h1
  · left; linarith
  · right; linarith

theorem w277271 {n : ℕ} (hn : n ≤ 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : w787283 n κ) (x : Fin 3 → ZMod p) :
    w267104 n κ x = ∑ w ∈ w196306 n, if (fun i => (w i : ZMod p)) = x then κ w else 0 := by
  classical
  unfold w267104
  have w660186 : ∀ w : Fin 3 → ℤ, (∑ᶠ (_ : w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x), κ w) =
      if w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x then κ w else 0 := fun w => finsum_eq_if
  simp_rw [w660186]
  rw [finsum_eq_sum_of_support_subset (s := w196306 n)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have hsq : w ⬝ᵥ w = 2 * n := by
      simp only [dotProduct, Fin.sum_univ_three]
      exact (w413723.1 hw).2.1
    simp [hsq]
  · intro w hw
    rw [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hw
    obtain ⟨⟨hsq, -⟩, w880153⟩ := hw
    refine w850205 hn hsq ?_
    have h := hκ.1 w
    have w713276 : κ w ^ 2 ≠ 0 := pow_ne_zero 2 w880153
    rw [h] at w713276
    by_contra w911673
    exact w713276 (ite_eq_right_iff.2 fun hc => absurd hc.1 w911673)

section Cube

variable {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}

theorem w224412 (hρ : w106290 ρ) {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0)
    (V : Finset (Fin 3 → ZMod p)) (ν : ZMod p) (φ : (Fin 3 → ZMod p) → ℂ) (hφ : ∀ y ∉ V, φ y = 0)
    (hV : ∀ y ∈ V, y ⬝ᵥ y = ν) (x : Fin 3 → ZMod p) :
    w849359 ρ g φ x = ∑ y ∈ V, (ρ g 0 0 ^ 3 * w341795 (g 1 1 * ν / g 1 0) * φ y) *
      w341795 ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := by
  obtain ⟨C, hC⟩ := hρ.2.2.1 g hg
  have w819175 : ρ g 0 0 = C := by rw [hC]; simp [w494699]
  unfold w849359
  rw [← Finset.sum_subset (Finset.subset_univ V) fun y _ hy => by rw [hφ y hy, mul_zero]]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [w819175]
  simp only [hC, Fin.prod_univ_three]
  have key : w341795 ((g 0 0 * x 0 ^ 2 - 2 * x 0 * y 0 + g 1 1 * y 0 ^ 2) / g 1 0) *
      w341795 ((g 0 0 * x 1 ^ 2 - 2 * x 1 * y 1 + g 1 1 * y 1 ^ 2) / g 1 0) *
      w341795 ((g 0 0 * x 2 ^ 2 - 2 * x 2 * y 2 + g 1 1 * y 2 ^ 2) / g 1 0) =
      w341795 (g 1 1 * ν / g 1 0) * w341795 ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := by
    rw [← w020658, ← w020658, ← w020658]
    congr 1
    rw [← hV y hy]
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  linear_combination (C ^ 3 * φ y) * key

theorem w507047 (hρ : w106290 ρ) {g : SL(2, ZMod p)} (hg : g 1 0 = 0)
    (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) (hx : φ (fun i => g 0 0 * x i) = 0) :
    w849359 ρ g φ x = 0 := by
  classical
  obtain ⟨C, -, hC⟩ := hρ.2.2.2 g hg
  unfold w849359
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : y = fun i => g 0 0 * x i
  · rw [hy, hx, mul_zero]
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ g 0 0 * x i := by
      by_contra h
      push Not at h
      exact hy (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [hC]; exact ite_eq_right_iff.2 fun h => absurd h hi), zero_mul]

theorem w614123 (hρ : w106290 ρ) {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0) :
    (p : ℂ) * (ρ g 0 0 * starRingEnd ℂ (ρ g 0 0)) = 1 := by
  obtain ⟨C, hC⟩ := hρ.2.2.1 g hg
  have w819175 : ρ g 0 0 = C := by rw [hC]; simp [w494699]
  have h1 := congrFun (congrFun (hρ.1 g) 0) 0
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have w220495 : ∀ y, ρ g 0 y * (ρ g)ᴴ y 0 = C * starRingEnd ℂ C := fun y => by
    rw [Matrix.conjTranspose_apply, hC]
    simp only [star_mul', RCLike.star_def]
    have hw : ∀ t : ZMod p, w341795 t * starRingEnd ℂ (w341795 t) = 1 := fun t => by
      rw [w341795, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
        AddChar.map_zero_eq_one]
    linear_combination (C * starRingEnd ℂ C) *
      hw ((g 0 0 * 0 ^ 2 - 2 * 0 * y + g 1 1 * y ^ 2) / g 1 0)
  simp only [w220495, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h1
  rw [w819175]
  exact h1

end Cube

theorem w363178 {m : ℕ} (h0 : 0 < m) (hm : m < p) : (m : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd h0 h) (by omega)

theorem w824293 (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (w592256 : J.trace = 0) (w754179 : J 1 0 ≠ 0) : ∃ g ∈ w808351 J, g 1 0 ≠ 0 := by
  classical
  have w206190 : J 1 1 = -J 0 0 := by
    rw [Matrix.trace_fin_two] at w592256
    linear_combination w592256
  set d : ZMod p := -J 0 0 ^ 2 - J 0 1 * J 1 0 with hd
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast w363178 (p := p) (m := 2) (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast w363178 (p := p) (m := 3) (by omega) (by omega)
  obtain ⟨a, ha, hN⟩ : ∃ a : ZMod p, a ≠ 0 ∧ a ^ 2 + d ≠ 0 := by
    by_cases h1 : (1 : ZMod p) + d = 0
    · refine ⟨2, h2, fun h => h3 ?_⟩
      linear_combination h - h1
    · exact ⟨1, one_ne_zero, by simpa using h1⟩
  set N := a ^ 2 + d
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    !![N⁻¹ * (a ^ 2 - d + 2 * a * J 0 0), N⁻¹ * (2 * a * J 0 1);
      N⁻¹ * (2 * a * J 1 0), N⁻¹ * (a ^ 2 - d - 2 * a * J 0 0)]
  have hM : M.det = 1 := by
    rw [Matrix.det_fin_two_of]
    field_simp
    rw [hd]
    ring
  refine ⟨⟨M, hM⟩, ?_, ?_⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ?_⟩
    change M * J = J * M
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, w206190] <;> ring
  · change N⁻¹ * (2 * a * J 1 0) ≠ 0
    exact mul_ne_zero (inv_ne_zero hN) (mul_ne_zero (mul_ne_zero h2 ha) w754179)

theorem w615021 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : Fin 2 → ZMod p}
    {c : ZMod p} (hp : p ≠ 2) (hc : c ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (haJ : a ᵥ* J = c • a)
    (w841186 : b ᵥ* J = -c • b) : J.trace = 0 ∧ J.det = -c ^ 2 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  have e1 := congrFun haJ 0
  have e2 := congrFun haJ 1
  have w694113 := congrFun w841186 0
  have w033666 := congrFun w841186 1
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at e1 e2 w694113 w033666
  have w783849 : (a 0 * b 1 - a 1 * b 0) * J 0 0 = c * (a 0 * b 1 + a 1 * b 0) := by
    linear_combination b 1 * e1 - a 1 * w694113
  have w206190 : (a 0 * b 1 - a 1 * b 0) * J 1 1 = -c * (a 1 * b 0 + a 0 * b 1) := by
    linear_combination -b 0 * e2 + a 0 * w033666
  have w254759 : (a 0 * b 1 - a 1 * b 0) * J 0 1 = 2 * c * a 1 * b 1 := by
    linear_combination b 1 * e2 - a 1 * w033666
  have w754179 : (a 0 * b 1 - a 1 * b 0) * J 1 0 = -2 * c * a 0 * b 0 := by
    linear_combination -b 0 * e1 + a 0 * w694113
  have hd : a 0 * b 1 - a 1 * b 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at w783849 w254759 w754179
    have s1 : a 0 * b 1 + a 1 * b 0 = 0 := (mul_eq_zero.mp w783849.symm).resolve_left hc
    have w627721 : a 0 * b 1 = 0 := by
      have h' : 2 * (a 0 * b 1) = 0 := by linear_combination s1 + h0
      exact (mul_eq_zero.mp h').resolve_left h2
    have w776937 : a 1 * b 0 = 0 := by linear_combination s1 - w627721
    have w107368 : a 1 * b 1 = 0 := by
      have h' : (2 * c) * (a 1 * b 1) = 0 := by linear_combination -w254759
      exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero h2 hc)
    have w330225 : a 0 * b 0 = 0 := by
      have h' : (2 * c) * (a 0 * b 0) = 0 := by linear_combination w754179
      exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero h2 hc)
    apply hb
    by_cases ha0 : a 0 = 0
    · have w350689 : a 1 ≠ 0 := by
        intro w350689
        apply ha
        ext i
        fin_cases i <;> simp [ha0, w350689]
      ext i
      fin_cases i
      · simpa using (mul_eq_zero.mp w776937).resolve_left w350689
      · simpa using (mul_eq_zero.mp w107368).resolve_left w350689
    · ext i
      fin_cases i
      · simpa using (mul_eq_zero.mp w330225).resolve_left ha0
      · simpa using (mul_eq_zero.mp w627721).resolve_left ha0
  constructor
  · rw [trace_fin_two]
    refine mul_left_cancel₀ hd ?_
    linear_combination w783849 + w206190
  · rw [det_fin_two]
    refine mul_left_cancel₀ (pow_ne_zero 2 hd) ?_
    linear_combination ((a 0 * b 1 - a 1 * b 0) * J 1 1) * w783849 +
      (c * (a 0 * b 1 + a 1 * b 0)) * w206190 - ((a 0 * b 1 - a 1 * b 0) * J 1 0) * w254759 -
      (2 * c * a 1 * b 1) * w754179

theorem w123817 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (w754179 : J 1 0 ≠ 0)
    {R : Finset SL(2, ZMod p)} (hR : R ⊆ w808351 J) :
    (R.filter fun g => g 1 0 = 0).card ≤ 4 := by
  have key : ∀ g ∈ R.filter (fun g : SL(2, ZMod p) => g 1 0 = 0), g 1 0 = 0 ∧
      g 0 0 ^ 4 = 1 ∧ g 0 0 * g 1 1 = 1 ∧
      g 0 1 * J 1 0 = (g 0 0 ^ 2 - 1) * g 0 0 * J 0 0 := by
    intro g hg
    rw [Finset.mem_filter] at hg
    obtain ⟨w939040, hg10⟩ := hg
    have hN := hR w939040
    simp only [w808351, Finset.mem_filter, Finset.mem_univ, true_and] at hN
    have w557112 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have h' := g.2
      rwa [det_fin_two] at h'
    rw [hg10, mul_zero, sub_zero] at w557112
    rcases hN with h | h
    · have w196225 := congrFun (congrFun h 0) 0
      have w564439 := congrFun (congrFun h 1) 0
      simp only [mul_apply, Fin.sum_univ_two] at w196225 w564439
      have w341140 : g 1 1 = g 0 0 :=
        mul_right_cancel₀ w754179 (by linear_combination w564439 - J 0 0 * hg10 + J 1 1 * hg10)
      have w704676 : g 0 1 * J 1 0 = 0 := by linear_combination w196225 + J 0 1 * hg10
      have sq : g 0 0 ^ 2 = 1 := by linear_combination w557112 - g 0 0 * w341140
      refine ⟨hg10, ?_, w557112, ?_⟩
      · linear_combination (g 0 0 ^ 2 + 1) * sq
      · rw [w704676, sq]; ring
    · have w196225 := congrFun (congrFun h 0) 0
      have w564439 := congrFun (congrFun h 1) 0
      simp only [mul_apply, Fin.sum_univ_two, Matrix.neg_apply] at w196225 w564439
      have w341140 : g 1 1 = -g 0 0 :=
        mul_right_cancel₀ w754179 (by linear_combination w564439 - J 0 0 * hg10 - J 1 1 * hg10)
      have sq : g 0 0 ^ 2 = -1 := by
        linear_combination -w557112 + g 0 0 * w341140
      refine ⟨hg10, ?_, w557112, ?_⟩
      · linear_combination (g 0 0 ^ 2 - 1) * sq
      · linear_combination w196225 - J 0 1 * hg10 - (g 0 0 * J 0 0) * sq
  calc (R.filter fun g => g 1 0 = 0).card
      ≤ (Polynomial.nthRoots 4 (1 : ZMod p)).toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun g => g 0 0) ?_ ?_
        · intro g hg
          simp only [Finset.mem_coe, Multiset.mem_toFinset]
          rw [Polynomial.mem_nthRoots (by norm_num)]
          exact (key g hg).2.1
        · intro g hg h hh e
          obtain ⟨w762454, -, w113447, w340815⟩ := key g hg
          obtain ⟨w747106, -, hd, w254759⟩ := key h hh
          simp only at e
          have hg0 : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one w113447
          have w314265 : g 0 1 = h 0 1 := mul_right_cancel₀ w754179 (by rw [w340815, w254759, e])
          have w083317 : g 1 1 = h 1 1 := mul_left_cancel₀ hg0 (by rw [w113447, e, hd])
          apply Subtype.ext
          rw [eta_fin_two g.1, eta_fin_two h.1]
          rw [e, w314265, w083317, w762454, w747106]
    _ ≤ 4 := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 4 1)

theorem w030564 (δ : SL(2, ZMod p)) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {g : SL(2, ZMod p)} (hg : g ∈ w808351 J) :
    δ⁻¹ * g * δ ∈ w808351 ((δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1) := by
  have hδ : δ.1 * (δ⁻¹ : SL(2, ZMod p)).1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  unfold w808351 at hg ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  have e1 : (δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * (g.1 * J) * δ.1 := by
    rw [show (δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * g.1 * (δ.1 * (δ⁻¹ : SL(2, ZMod p)).1) * J * δ.1 by
        simp only [Matrix.mul_assoc], hδ, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have e2 : (δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * (J * g.1) * δ.1 := by
    rw [show (δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * J * (δ.1 * (δ⁻¹ : SL(2, ZMod p)).1) * g.1 * δ.1 by
        simp only [Matrix.mul_assoc], hδ, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [e1, e2]
  rcases hg with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h, Matrix.mul_neg, Matrix.neg_mul])

theorem w175343 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (h : SL(2, ZMod p)) {ι : Type*} (t : Finset ι) (f : ι → (Fin 3 → ZMod p) → ℂ)
    (x : Fin 3 → ZMod p) :
    w849359 ρ h (fun y => ∑ i ∈ t, f i y) x = ∑ i ∈ t, w849359 ρ h (f i) x := by
  unfold w849359
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

end w387988.w746454
