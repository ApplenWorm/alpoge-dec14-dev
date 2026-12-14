module
public import P.M65051
import P.M42778
import P.M52601
import P.M29282

@[expose] public section

namespace w439130.v262029.v131027

open w387988 Matrix
open scoped MatrixGroups

namespace w217299

section w507421

variable {L : Subfield ℂ} (v : AbsoluteValue L ℝ) (w573381 : IsNonarchimedean v)

def v942309 : Subring L where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    have ha' : v a ≤ 1 := ha
    have hb' : v b ≤ 1 := hb
    show v (a * b) ≤ 1
    rw [map_mul]
    nlinarith [v.nonneg a, v.nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (w573381 a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

def v620943 : Ideal (v942309 v w573381) where
  carrier := {a | v a < 1}
  add_mem' {a b} ha hb := (w573381 a b).trans_lt (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' c a ha := by
    have ha' : v (a : L) < 1 := ha
    show v ((c : L) * a) < 1
    rw [map_mul]
    calc v c * v a ≤ 1 * v a := mul_le_mul_of_nonneg_right c.2 (v.nonneg _)
      _ < 1 := by rwa [one_mul]

theorem w855958 : (v620943 v w573381).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun I x hle hx hxI => ?_⟩
  · have h1 : v ((1 : v942309 v w573381) : L) < 1 := h
    simp at h1
  · have hx1 : v (x : L) = 1 := le_antisymm x.2 (not_lt.mp hx)
    have hx0 : (x : L) ≠ 0 := by
      intro h
      rw [h, map_zero] at hx1
      exact zero_ne_one hx1
    have hinv : (x : L)⁻¹ ∈ v942309 v w573381 := by
      show v (x : L)⁻¹ ≤ 1
      rw [map_inv₀, hx1, inv_one]
    have h1 : (1 : v942309 v w573381) = ⟨(x : L)⁻¹, hinv⟩ * x :=
      Subtype.ext (by simp [hx0])
    rw [h1]
    exact I.mul_mem_left _ hxI

instance : (v620943 v w573381).IsMaximal := w855958 v w573381

abbrev v711957 : Type := v942309 v w573381 ⧸ v620943 v w573381

noncomputable instance : Field (v711957 v w573381) := Ideal.Quotient.field _

noncomputable def v513559 : Subring ℂ := (v942309 v w573381).map L.subtype

theorem v622157 {z : ℂ} : z ∈ v513559 v w573381 ↔ ∃ a : L, v a ≤ 1 ∧ (a : ℂ) = z := by
  simp only [v513559, Subring.mem_map]
  rfl

noncomputable def w923063 : v513559 v w573381 →+* v711957 v w573381 :=
  (Ideal.Quotient.mk (v620943 v w573381)).comp
    ((v942309 v w573381).equivMapOfInjective L.subtype Subtype.val_injective).symm.toRingHom

noncomputable def reduce (z : ℂ) : v711957 v w573381 := by
  classical
  exact if h : z ∈ v513559 v w573381 then w923063 v w573381 ⟨z, h⟩ else 0

theorem w014331 {z : ℂ} (h : z ∈ v513559 v w573381) : reduce v w573381 z = w923063 v w573381 ⟨z, h⟩ := by
  simp [reduce, h]

theorem w962499 {z w : ℂ} (hz : z ∈ v513559 v w573381) (hw : w ∈ v513559 v w573381) :
    reduce v w573381 (z + w) = reduce v w573381 z + reduce v w573381 w := by
  rw [w014331 v w573381 (add_mem hz hw), w014331 v w573381 hz, w014331 v w573381 hw, ← map_add]
  rfl

theorem w524716 {z w : ℂ} (hz : z ∈ v513559 v w573381) (hw : w ∈ v513559 v w573381) :
    reduce v w573381 (z * w) = reduce v w573381 z * reduce v w573381 w := by
  rw [w014331 v w573381 (mul_mem hz hw), w014331 v w573381 hz, w014331 v w573381 hw, ← map_mul]
  rfl

theorem w715107 : reduce v w573381 1 = 1 := by
  rw [w014331 v w573381 (one_mem _), ← map_one (w923063 v w573381)]
  rfl

theorem w238313 : reduce v w573381 0 = 0 := by
  rw [w014331 v w573381 (zero_mem _), ← map_zero (w923063 v w573381)]
  rfl

theorem w080083 (m : ℕ) : reduce v w573381 (m : ℂ) = m := by
  rw [w014331 v w573381 (natCast_mem _ m), ← map_natCast (w923063 v w573381) m]
  rfl

theorem w724538 {ι : Type*} (t : Finset ι) (f : ι → ℂ) (h : ∀ i ∈ t, f i ∈ v513559 v w573381) :
    reduce v w573381 (∑ i ∈ t, f i) = ∑ i ∈ t, reduce v w573381 (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [w238313]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      w962499 v w573381 (h a (Finset.mem_insert_self a t))
        (sum_mem fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem w744838 {a : L} (ha : v a ≤ 1) :
    reduce v w573381 (a : ℂ) = Ideal.Quotient.mk (v620943 v w573381) ⟨a, ha⟩ := by
  have hm : (a : ℂ) ∈ v513559 v w573381 := (v622157 v w573381).2 ⟨a, ha, rfl⟩
  rw [w014331 v w573381 hm]
  have he : ((v942309 v w573381).equivMapOfInjective L.subtype Subtype.val_injective).symm ⟨(a : ℂ), hm⟩ =
      ⟨a, ha⟩ := by
    rw [RingEquiv.symm_apply_eq]
    rfl
  change Ideal.Quotient.mk _
    (((v942309 v w573381).equivMapOfInjective L.subtype Subtype.val_injective).symm ⟨(a : ℂ), hm⟩) = _
  rw [he]

theorem w749561 {a : L} (ha : v a = 1) : reduce v w573381 (a : ℂ) ≠ 0 := by
  rw [w744838 v w573381 ha.le, Ne, Ideal.Quotient.eq_zero_iff_mem]
  intro h
  have h1 : v a < 1 := h
  rw [ha] at h1
  exact lt_irrefl _ h1

theorem w485710 {z : ℂ} (hz : z ∈ v513559 v w573381) (h : reduce v w573381 z ≠ 0) :
    ∃ a : L, (a : ℂ) = z ∧ v a = 1 := by
  obtain ⟨a, ha, rfl⟩ := (v622157 v w573381).1 hz
  refine ⟨a, rfl, le_antisymm ha (not_lt.mp fun hlt => h ?_)⟩
  rw [w744838 v w573381 ha, Ideal.Quotient.eq_zero_iff_mem]
  exact hlt

end w507421

section w122308

variable {p : ℕ} [Fact p.Prime]

theorem w020658 (s t : ZMod p) : w341795 (s + t) = w341795 s * w341795 t := by
  simp only [w341795, mul_add, AddChar.map_add_eq_mul]

theorem w494699 : w341795 (0 : ZMod p) = 1 := by
  simp [w341795]

theorem w202594 {L : Subfield ℂ} (v : AbsoluteValue L ℝ)
    (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) (t : ZMod p) :
    ∃ a : L, (a : ℂ) = w341795 t ∧ v a = 1 := by
  set ζ : L := ⟨_, hζ⟩ with w629573
  have w462571 : ζ ^ p = 1 := by
    apply Subtype.ext
    simp only [w629573, SubmonoidClass.coe_pow, OneMemClass.coe_one]
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self, AddChar.map_zero_eq_one]
  have hv1 : v ζ = 1 := by
    have h : v ζ ^ p = 1 := by rw [← map_pow, w462571, map_one]
    exact (pow_eq_one_iff_of_nonneg (v.nonneg _) (Fact.out : p.Prime).ne_zero).1 h
  refine ⟨ζ ^ ((48 : ZMod p)⁻¹ * t).val, ?_, by rw [map_pow, hv1, one_pow]⟩
  simp only [w629573, SubmonoidClass.coe_pow, w341795]
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

theorem w548617 (w310665 : (48 : ZMod p) ≠ 0) : ∑ t : ZMod p, w341795 t = 0 := by
  have w713276 : (ZMod.stdAddChar (N := p)).mulShift (48 : ZMod p)⁻¹ ≠ 1 :=
    ZMod.isPrimitive_stdAddChar p (inv_ne_zero w310665)
  simpa [AddChar.mulShift_apply, w341795] using AddChar.sum_eq_zero_of_ne_one w713276

end w122308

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

theorem w445131 {p : ℕ} (hp : 13 ≤ p) {n : ℕ} {w w' : Fin 3 → ℤ} (hw : w ∈ w196306 n)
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

theorem w418503 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : w787283 n κ) {w : Fin 3 → ℤ}
    (hw : w ∈ w196306 n) : κ w = 1 ∨ κ w = -1 := by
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

theorem w430679 {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : n ≤ 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : w787283 n κ) (x : Fin 3 → ZMod p) :
    w267104 n κ x = ∑ w ∈ w196306 n, if (fun i => (w i : ZMod p)) = x then (κ w : ℂ) else 0 := by
  classical
  unfold w267104
  have w660186 : ∀ w : Fin 3 → ℤ, (∑ᶠ (_ : w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x), (κ w : ℂ)) =
      if w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x then (κ w : ℂ) else 0 := fun w => finsum_eq_if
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
    have w713276 : κ w ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast w880153)
    rw [h] at w713276
    by_contra w911673
    exact w713276 (ite_eq_right_iff.2 fun hc => absurd hc.1 w911673)

section Cube

variable {p : ℕ} [Fact p.Prime] {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}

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
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hC]; exact ite_eq_right_iff.2 fun h => absurd h hi),
      zero_mul]

theorem w974835 (φ : (Fin 3 → ZMod p) → ℂ) : w849359 ρ 1 φ = φ := by
  classical
  funext x
  unfold w849359
  rw [map_one, Finset.sum_eq_single x (fun y _ hy => ?_) (by simp)]
  · simp [Matrix.one_apply_eq]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hy (funext h).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (show (1 : Matrix (ZMod p) (ZMod p) ℂ) (x i) (y i) = 0 from Matrix.one_apply_ne hi), zero_mul]

theorem w661621 (hρ : w106290 ρ) {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0) : ρ g 0 0 ≠ 0 := by
  obtain ⟨C, hC⟩ := hρ.2.2.1 g hg
  intro h0
  have w819175 : C = 0 := by rw [← h0, hC]; simp [w494699]
  have hz : ρ g = 0 := by
    ext x y
    rw [hC, w819175, zero_mul, Matrix.zero_apply]
  have h1 := hρ.1 g
  rw [hz, zero_mul] at h1
  exact zero_ne_one h1

end Cube

section w332686

variable {p : ℕ} [Fact p.Prime]

theorem v635489 {m : ℕ} (h0 : 0 < m) (hm : m < p) : (m : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd h0 h) (by omega)

theorem w824293 (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (w592256 : J.trace = 0)
    (w754179 : J 1 0 ≠ 0) : ∃ g ∈ w808351 J, g 1 0 ≠ 0 := by
  classical
  have w206190 : J 1 1 = -J 0 0 := by
    rw [Matrix.trace_fin_two] at w592256
    linear_combination w592256
  set d : ZMod p := -J 0 0 ^ 2 - J 0 1 * J 1 0 with hd
  have h2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast v635489 (p := p) (m := 2) (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast v635489 (p := p) (m := 3) (by omega) (by omega)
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
    show M * J = J * M
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, w206190] <;> ring
  · show N⁻¹ * (2 * a * J 1 0) ≠ 0
    exact mul_ne_zero (inv_ne_zero hN) (mul_ne_zero (mul_ne_zero h2 ha) w754179)

theorem v133787 (hp : p ≠ 2) {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (w592256 : J.trace = 0)
    (w557112 : J.det ≠ 0) (w754179 : J 1 0 ≠ 0) {R : Finset SL(2, ZMod p)} (hR : R ⊆ w808351 J) :
    (R.filter fun g => g 1 0 = 0).card ≤ 4 := by
  classical
  refine le_trans (Finset.card_le_card ?_)
    (w466339 p hp J w592256 w557112 w754179 0 0 1 (by simp))
  intro g hg
  rw [Finset.mem_filter] at hg ⊢
  exact ⟨hR hg.1, by simp [hg.2]⟩

end w332686

section Character

variable {L : Subfield ℂ} (v : AbsoluteValue L ℝ) (w573381 : IsNonarchimedean v) {p : ℕ} [Fact p.Prime]

theorem w980348 (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) (t : ZMod p) :
    w341795 t ∈ v513559 v w573381 := by
  obtain ⟨a, ha, h1⟩ := w202594 v hζ t
  exact (v622157 v w573381).2 ⟨a, h1.le, ha⟩

noncomputable def w793876 (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) :
    AddChar (ZMod p) (v711957 v w573381) where
  toFun t := reduce v w573381 (w341795 t)
  map_zero_eq_one' := by rw [w494699, w715107]
  map_add_eq_mul' a b := by
    rw [w020658, w524716 v w573381 (w980348 v w573381 hζ a) (w980348 v w573381 hζ b)]

theorem w784303 (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) (t : ZMod p) :
    w793876 v w573381 hζ t = reduce v w573381 (w341795 t) := rfl

end Character

end w217299

open w217299 in
theorem w429267 : w217299 := by
  intro w604275 w768056 p n s k _ κ ρ J R h L v w793104 hθ hκ hρ w592256 w557112 w754179 hR w573381 hζ w710571
  classical
  have hp : 100 ≤ p := by
    have h1 := w387988.w890344.w529221 w793104
    have h2 : (100 : ℝ) ≤ 2 ^ 200 := by norm_num
    exact_mod_cast h2.trans h1
  have hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 := hθ.1
  have w160491 : n ≤ 19 := by omega
  have w310665 : (48 : ZMod p) ≠ 0 := by
    exact_mod_cast v635489 (p := p) (m := 48) (by omega) (by omega)
  have hE : ∀ g x y, ρ g x y ∈ v513559 v w573381 := fun g x y => by
    obtain ⟨a, ha, hle, -⟩ := w768056 p ρ L v (by omega) hρ w573381 hζ w710571 g x y
    exact (v622157 v w573381).2 ⟨a, hle, ha⟩
  have w506240 : ∀ t : ZMod p, w341795 t ∈ v513559 v w573381 := w980348 v w573381 hζ
  have w570746 : ∀ g (φ : (Fin 3 → ZMod p) → ℂ), (∀ y, φ y ∈ v513559 v w573381) →
      ∀ x, w849359 ρ g φ x ∈ v513559 v w573381 :=
    fun g φ hφ x => sum_mem fun y _ => mul_mem (prod_mem fun i _ => hE g _ _) (hφ y)
  set e : (Fin 3 → ZMod p) → ℂ := w267104 (p := p) n κ with he
  set V : Finset (Fin 3 → ZMod p) := (w196306 n).image fun w i => (w i : ZMod p)
  have w497870 : ∀ x, e x ∈ v513559 v w573381 := fun x => by
    rw [he, w430679 w160491 hκ x]
    exact sum_mem fun w _ => by split_ifs; exacts [intCast_mem _ _, zero_mem _]
  have w210246 : ∀ x ∉ V, e x = 0 := fun x hx => by
    rw [he, w430679 w160491 hκ x]
    exact Finset.sum_eq_zero fun w hw =>
      ite_eq_right_iff.2 fun hwx => absurd (Finset.mem_image.2 ⟨w, hw, hwx⟩) hx
  have w669993 : ∀ x ∈ V, ∃ a : L, (a : ℂ) = e x ∧ v a = 1 := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    rw [he, w430679 w160491 hκ, Finset.sum_eq_single w]
    · refine ⟨(κ w : L), by simp, ?_⟩
      rcases w418503 hκ hw with h1 | h1 <;> simp [h1]
    · intro w' hw' w713276
      exact ite_eq_right_iff.2 fun hc => absurd (w445131 (by omega) hw' hw hc) w713276
    · intro hw'
      exact absurd hw hw'
  have w599953 : V.card ≤ 36 := Finset.card_image_le.trans (w214643 hn).1
  have w536982 : V.Nonempty := (Finset.card_pos.1 (w214643 hn).2).image _
  set ν : ZMod p := 2 * n
  have w306409 : ∀ y ∈ V, y ⬝ᵥ y = ν := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
    have h1 := congrArg (Int.cast : ℤ → ZMod p) (w413723.1 hw).2.1
    push_cast at h1
    simp only [dotProduct, Fin.sum_univ_three]
    exact h1
  have hν : ν ≠ 0 := by
    have h1 := v635489 (p := p) (m := 2 * n) (by omega) (by omega)
    push_cast at h1
    exact h1
  set ψ := w793876 v w573381 hζ with w712321
  have hψ : ψ ≠ 1 := by
    intro h1
    have w264725 : ∀ t, reduce v w573381 (w341795 t) = 1 := fun t => by
      rw [← w784303 v w573381 hζ, ← w712321, h1, AddChar.one_apply]
    have hsum := congrArg (reduce v w573381) (w548617 w310665)
    rw [w724538 v w573381 _ _ fun t _ => w506240 t, w238313] at hsum
    simp only [w264725, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hsum
    have hp0 := w749561 v w573381 (w710571 (p : L) (by simp))
    rw [show (((p : L)) : ℂ) = (p : ℂ) by simp, w080083] at hp0
    exact hp0 hsum
  set s' := R.filter fun g => g 1 0 ≠ 0 with w039754
  set Z := ((R.filter fun g => g 1 0 = 0) ×ˢ V).image fun q => (q.1 0 0)⁻¹ • q.2
  have w512847 : Z.card ≤ 200 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    have h4 := v133787 (by omega) w592256 w557112 w754179 hR.1
    nlinarith
  have w848779 : s'.Nonempty := by
    obtain ⟨g, hg, hg10⟩ := w824293 (by omega) w592256 w754179
    rcases hR.2.1 g hg with w939040 | w939040
    · exact ⟨g, Finset.mem_filter.2 ⟨w939040, hg10⟩⟩
    · refine ⟨-g, Finset.mem_filter.2 ⟨w939040, ?_⟩⟩
      simpa [Matrix.SpecialLinearGroup.coe_neg] using hg10
  have w855195 : ∀ g ∈ s', g 1 0 ≠ 0 ∧ -g ∉ s' := fun g hg => by
    rw [Finset.mem_filter] at hg
    exact ⟨hg.2, fun hng => hR.2.2 g hg.1 (Finset.mem_filter.1 hng).1⟩
  set c : SL(2, ZMod p) → (Fin 3 → ZMod p) → v711957 v w573381 :=
    fun g y => reduce v w573381 (ρ g 0 0 ^ 3 * w341795 (g 1 1 * ν / g 1 0) * e y)
  have hc : ∀ g ∈ s', ∀ y ∈ V, c g y ≠ 0 := fun g hg y hy => by
    have hg10 := (Finset.mem_filter.1 hg).2
    obtain ⟨a₁, ha₁, hv₁⟩ : ∃ a : L, (a : ℂ) = ρ g 0 0 ∧ v a = 1 := by
      obtain ⟨a, ha, -, h1⟩ := w768056 p ρ L v (by omega) hρ w573381 hζ w710571 g 0 0
      exact ⟨a, ha, h1 (w661621 hρ hg10)⟩
    obtain ⟨a₂, ha₂, hv₂⟩ := w202594 v hζ (g 1 1 * ν / g 1 0)
    obtain ⟨a₃, ha₃, w738076⟩ := w669993 y hy
    have hmul : ((a₁ ^ 3 * a₂ * a₃ : L) : ℂ) = ρ g 0 0 ^ 3 * w341795 (g 1 1 * ν / g 1 0) * e y := by
      simp [ha₁, ha₂, ha₃]
    have hvm : v (a₁ ^ 3 * a₂ * a₃) = 1 := by
      rw [map_mul, map_mul, map_pow, hv₁, hv₂, w738076]
      norm_num
    have := w749561 v w573381 hvm
    rwa [hmul] at this
  obtain ⟨x, w859824, hx⟩ := w604275 p (v711957 v w573381) ψ J s' V Z ν c hψ w793104 w592256 w557112 w754179
    ((Finset.filter_subset _ _).trans hR.1) w848779 w855195 w536982 w599953 hν w306409 w512847 hc
  set u := w754698 ρ R e with w657862
  have w498909 : ∀ y, u y ∈ v513559 v w573381 := fun y => by
    rw [w657862, w754698, Finset.sum_apply]
    exact sum_mem fun g _ => w570746 g e w497870 y
  have w960908 : reduce v w573381 (u x) ≠ 0 := by
    have hsplit : u x = ∑ g ∈ s', w849359 ρ g e x := by
      rw [w657862, w754698, Finset.sum_apply, w039754, Finset.sum_filter_of_ne]
      intro g hg w713276 hg10
      apply w713276
      refine w507047 hρ hg10 e x (w210246 _ fun hmem => w859824 ?_)
      have w779381 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
        have h1 := g.2
        rwa [Matrix.det_fin_two] at h1
      have w783849 : g 0 0 ≠ 0 := by
        intro h0
        rw [h0, hg10] at w779381
        simp at w779381
      refine Finset.mem_image.2 ⟨(g, fun i => g 0 0 * x i),
        Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hg, hg10⟩, hmem⟩, ?_⟩
      funext i
      simp [← mul_assoc, inv_mul_cancel₀ w783849]
    have hA : ∀ g y, ρ g 0 0 ^ 3 * w341795 (g 1 1 * ν / g 1 0) * e y ∈ v513559 v w573381 :=
      fun g y => mul_mem (mul_mem (pow_mem (hE g 0 0) 3) (w506240 _)) (w497870 y)
    rw [hsplit, Finset.sum_congr rfl fun g hg =>
      w224412 hρ (Finset.mem_filter.1 hg).2 V ν e w210246 w306409 x,
      w724538 v w573381 _ _ fun g _ => sum_mem fun y _ => mul_mem (hA g y) (w506240 _)]
    convert hx using 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [w724538 v w573381 _ _ fun y _ => mul_mem (hA g y) (w506240 _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [w524716 v w573381 (hA g y) (w506240 _)]
    rfl
  have w315505 : ∀ y, w849359 ρ h u y ∈ v513559 v w573381 := w570746 h u w498909
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨a, ha, h1⟩ := (v622157 v w573381).1 (w315505 y)
    exact ⟨a, h1, ha⟩
  · by_contra hno
    push Not at hno
    have w579418 : ∀ y, reduce v w573381 (w849359 ρ h u y) = 0 := fun y => by
      by_contra hy
      obtain ⟨a, ha, h1⟩ := w485710 v w573381 (w315505 y) hy
      exact hno y a ha h1
    have w266882 : u x = w849359 ρ h⁻¹ (w849359 ρ h u) x := by
      rw [← w261447, inv_mul_cancel, w974835]
    apply w960908
    rw [w266882]
    show reduce v w573381 (∑ y, (∏ i, ρ h⁻¹ (x i) (y i)) * w849359 ρ h u y) = 0
    rw [w724538 v w573381 _ _ fun y _ => mul_mem (prod_mem fun i _ => hE _ _ _) (w315505 y)]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [w524716 v w573381 (prod_mem fun i _ => hE _ _ _) (w315505 y), w579418 y, mul_zero]

end w439130.v262029.v131027
