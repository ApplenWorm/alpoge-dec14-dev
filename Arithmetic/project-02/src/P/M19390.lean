import P.M45309
import P.M24923

noncomputable section

namespace w439130.w705092.w303889

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open w541206 w742786
open w772194 (v506607 w142498)
open w541206 w742786
open w772194 (v506607 w142498)

namespace w857294
open HahnSeries (single)

theorem w582974 (x : ℂ⸨X⸩) (n : ℤ) : (w107538 x).coeff n = ((n : ℂ) + 1) * x.coeff (n + 1) := by
  simp [w107538, LaurentSeries.hasseDeriv_coeff, zsmul_eq_mul]

theorem w195071 (p : PowerSeries ℂ) (n : ℤ) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff n =
      if 0 ≤ n then PowerSeries.coeff n.toNat p else 0 := by
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp [HahnSeries.ofPowerSeries_apply_coeff]
  · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨m, hm⟩
    simp at hm
    omega

theorem w038183 (p : PowerSeries ℂ) :
    w107538 (HahnSeries.ofPowerSeries ℤ ℂ p) =
      HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.derivative (R := ℂ) p) := by
  ext n
  rw [w582974, w195071, w195071]
  by_cases h : 0 ≤ n
  · rw [ite_eq_left (by omega), ite_eq_left h, PowerSeries.coeff_derivative]
    have : (n + 1).toNat = n.toNat + 1 := by omega
    rw [this, mul_comm]
    congr 1
    have h2 : ((n.toNat : ℤ) : ℂ) = (n : ℂ) := by rw [Int.toNat_of_nonneg h]
    rw [← h2]
    push_cast
    ring
  · rw [ite_eq_right h]
    by_cases h' : n = -1
    · subst h'
      simp
    · rw [ite_eq_right (by omega), mul_zero]

theorem w720794 (a : ℤ) (x : ℂ⸨X⸩) :
    w107538 (single a (1 : ℂ) * x) = single (a - 1) (a : ℂ) * x + single a (1 : ℂ) * w107538 x := by
  ext n
  rw [HahnSeries.coeff_add, w582974, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
    HahnSeries.coeff_single_mul, w582974]
  have h1 : n - (a - 1) = n + 1 - a := by ring
  have h2 : n - a + 1 = n + 1 - a := by ring
  rw [h1, h2, show n + 1 - a = n + 1 - a from rfl]
  push_cast
  ring

theorem w154818 (m : ℤ) : (single m (1 : ℂ) : ℂ⸨X⸩) = (single 1 (1 : ℂ) : ℂ⸨X⸩) ^ m := by
  rcases m with j | j
  · simp [HahnSeries.single_pow]
  · rw [zpow_negSucc, HahnSeries.single_pow]
    apply eq_inv_of_mul_eq_one_left
    rw [HahnSeries.single_mul_single]
    simp only [one_pow, mul_one, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    rw [Int.negSucc_eq]
    simp

theorem w796742 : (single 1 (1 : ℂ) : ℂ⸨X⸩) ≠ 0 := by
  simp

theorem w546601 (x : ℂ⸨X⸩) : x = single x.order (1 : ℂ) *
    HahnSeries.ofPowerSeries ℤ ℂ x.powerSeriesPart := by
  rw [LaurentSeries.ofPowerSeries_powerSeriesPart, ← mul_assoc, HahnSeries.single_mul_single]
  simp

theorem w351506 (x y : ℂ⸨X⸩) : w107538 (x * y) = x * w107538 y + y * w107538 x := by
  obtain ⟨a, P, hx⟩ : ∃ a P, x = single a (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ P :=
    ⟨_, _, w546601 x⟩
  obtain ⟨b, Q, hy⟩ : ∃ b Q, y = single b (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ Q :=
    ⟨_, _, w546601 y⟩
  subst hx hy
  have hPQ : w107538 (HahnSeries.ofPowerSeries ℤ ℂ (P * Q)) = HahnSeries.ofPowerSeries ℤ ℂ P *
      w107538 (HahnSeries.ofPowerSeries ℤ ℂ Q) + HahnSeries.ofPowerSeries ℤ ℂ Q *
      w107538 (HahnSeries.ofPowerSeries ℤ ℂ P) := by
    rw [w038183, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, w038183,
      w038183]
  have hs : (single (a + b) (1 : ℂ) : ℂ⸨X⸩) = single a 1 * single b 1 := by
    rw [HahnSeries.single_mul_single, mul_one]
  have hxy : single a (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ P *
      (single b (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ Q) =
      single (a + b) (1 : ℂ) * HahnSeries.ofPowerSeries ℤ ℂ (P * Q) := by
    rw [hs, map_mul]; ring
  rw [hxy, w720794, hPQ, w720794, w720794]
  have e1 : ∀ (m : ℤ) (c : ℂ), (single m c : ℂ⸨X⸩) = HahnSeries.C c * single m (1 : ℂ) := by
    intro m c
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  rw [e1 (a + b - 1), e1 (a - 1), e1 (b - 1)]
  rw [w154818 (a + b - 1), w154818 (a - 1), w154818 (b - 1),
    w154818 (a + b), w154818 a, w154818 b]
  set t : ℂ⸨X⸩ := single 1 (1 : ℂ)
  have ht : t ≠ 0 := w796742
  have w986238 : t ^ a = t * t ^ (a - 1) := by rw [← zpow_one_add₀ ht]; ring_nf
  have w779527 : t ^ b = t * t ^ (b - 1) := by rw [← zpow_one_add₀ ht]; ring_nf
  have w371967 : t ^ (a + b - 1) = t * t ^ (a - 1) * t ^ (b - 1) := by
    rw [mul_assoc, ← zpow_add₀ ht, ← zpow_one_add₀ ht]; ring_nf
  have w862708 : t ^ (a + b) = t * t * t ^ (a - 1) * t ^ (b - 1) := by
    rw [mul_assoc, mul_assoc, ← zpow_add₀ ht, ← zpow_one_add₀ ht, ← zpow_one_add₀ ht]; ring_nf
  rw [w371967, w862708, w986238, w779527]
  push_cast
  simp only [map_add]
  ring

def w515619 : Derivation ℂ ℂ⸨X⸩ ℂ⸨X⸩ where
  toFun := w107538
  map_add' x y := map_add (LaurentSeries.derivative ℂ) x y
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [Algebra.smul_def, w541206.w075639 c (w107538 x), w541206.w752861]
    ext n
    rw [w582974, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, w582974]
    simp only [sub_zero]
    ring
  map_one_eq_zero' := by
    ext n
    show (w107538 1).coeff n = (0 : ℂ⸨X⸩).coeff n
    rw [w582974, HahnSeries.coeff_one, HahnSeries.coeff_zero]
    by_cases h : n = -1
    · subst h; simp
    · rw [ite_eq_right (by omega)]; simp
  leibniz' x y := by
    show w107538 (x * y) = x • w107538 y + y • w107538 x
    rw [smul_eq_mul, smul_eq_mul]; exact w351506 x y

theorem w101631 (x : ℂ⸨X⸩) : w515619 x = w107538 x := rfl

end w857294

namespace w857294
open HahnSeries (single)

def w768082 (u : ℂ⸨X⸩) : Prop := ∀ m < 0, u.coeff m = 0

theorem w712261 {u : ℂ⸨X⸩} (h : w768082 u) (hu : u ≠ 0) : 0 ≤ u.order := by
  by_contra h'
  have h2 := HahnSeries.leadingCoeff_ne_zero.mpr hu
  rw [HahnSeries.leadingCoeff_eq] at h2
  exact h2 (h _ (by omega))

theorem w704451 {u v : ℂ⸨X⸩} (hu : w768082 u) (w573381 : w768082 v) : w768082 (u * v) := by
  intro m hm
  by_cases hu0 : u = 0
  · simp [hu0]
  by_cases w961853 : v = 0
  · simp [w961853]
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul hu0 w961853]
  have := w712261 hu hu0
  have := w712261 w573381 w961853
  omega

theorem w425798 : w768082 1 := by
  intro m hm
  rw [HahnSeries.coeff_one, ite_eq_right (by omega)]

theorem w661510 {u : ℂ⸨X⸩} (hu : w768082 u) (n : ℕ) : w768082 (u ^ n) := by
  induction n with
  | zero => simpa using w425798
  | succ n ih => rw [pow_succ]; exact w704451 ih hu

theorem w101923 {u : ℂ⸨X⸩} (hu : w768082 u) : w768082 (w107538 u) := by
  intro m hm
  rw [w582974]
  by_cases h : m = -1
  · subst h; simp
  · rw [hu _ (by omega), mul_zero]

theorem w490097 (u : ℂ⸨X⸩) : (w107538 u).coeff (-1) = 0 := by
  rw [w582974]; simp

theorem w033216 (c : ℂ) (u : ℂ⸨X⸩) (n : ℤ) :
    (algebraMap ℂ ℂ⸨X⸩ c * u).coeff n = c * u.coeff n := by
  rw [w541206.w752861, HahnSeries.coeff_single_mul, sub_zero]

theorem w630673 {τ : ℂ⸨X⸩} (h0 : ∀ n < 1, τ.coeff n = 0) (h1 : τ.coeff 1 = 1) (m : ℤ) :
    (τ ^ m * w107538 τ).coeff (-1) = if m = -1 then 1 else 0 := by
  have hτ : τ ≠ 0 := by
    intro h; rw [h] at h1; simp at h1
  split_ifs with hm
  · subst hm
    set w : ℂ⸨X⸩ := single (-1) (1 : ℂ) * τ with hw
    have w635425 : τ = single 1 (1 : ℂ) * w := by
      rw [hw, ← mul_assoc, HahnSeries.single_mul_single]; simp
    have hwn : w768082 w := by
      intro m hm
      rw [hw, HahnSeries.coeff_single_mul]
      rw [one_mul]; exact h0 (m - -1) (by omega)
    have hw0 : w.coeff 0 = 1 := by
      rw [hw, HahnSeries.coeff_single_mul]; simpa using h1
    have w281603 : w ≠ 0 := by
      intro h; rw [h] at hw0; simp at hw0
    have hwo : w.order = 0 := by
      have := HahnSeries.order_le_of_coeff_ne_zero (x := w) (g := 0)
        (by rw [hw0]; exact one_ne_zero)
      have := w712261 hwn w281603
      omega
    have hwi : w768082 w⁻¹ := by
      have w447208 : w⁻¹ ≠ 0 := inv_ne_zero w281603
      have ho := HahnSeries.order_mul w447208 w281603
      rw [inv_mul_cancel₀ w281603, HahnSeries.order_one, hwo] at ho
      intro m hm
      apply HahnSeries.coeff_eq_zero_of_lt_order
      omega
    have hd : w107538 τ = w + single 1 (1 : ℂ) * w107538 w := by
      rw [w635425, w720794]; simp
    have ht : (single 1 (1 : ℂ) : ℂ⸨X⸩) ≠ 0 := w796742
    have key : τ ^ (-1 : ℤ) * w107538 τ = single (-1) (1 : ℂ) + w⁻¹ * w107538 w := by
      rw [hd, zpow_neg_one, w635425, mul_inv, mul_add]
      have e : (single (-1) (1 : ℂ) : ℂ⸨X⸩) = (single 1 (1 : ℂ))⁻¹ := by
        rw [w154818 (-1), zpow_neg_one]
      rw [e]
      field_simp
    rw [key, HahnSeries.coeff_add, w704451 hwi (w101923 hwn) _ (by omega)]
    simp
  · have hD := Derivation.leibniz_zpow w515619 τ (m + 1)
    rw [w101631, w101631, add_sub_cancel_right] at hD
    have e : w107538 (τ ^ (m + 1)) = algebraMap ℂ ℂ⸨X⸩ ((m : ℂ) + 1) * (τ ^ m * w107538 τ) := by
      rw [hD, zsmul_eq_mul, smul_eq_mul]
      have : ((m + 1 : ℤ) : ℂ⸨X⸩) = algebraMap ℂ ℂ⸨X⸩ ((m : ℂ) + 1) := by
        rw [map_add, map_one, map_intCast]; push_cast; ring
      rw [this]
    have := w490097 (τ ^ (m + 1))
    rw [e, w033216] at this
    have hm1 : (m : ℂ) + 1 ≠ 0 := by
      intro h
      apply hm
      have : ((m + 1 : ℤ) : ℂ) = 0 := by push_cast; exact h
      have := Int.cast_eq_zero.mp this
      omega
    exact (mul_eq_zero.mp this).resolve_left hm1

end w857294

namespace w857294
open HahnSeries (single)

theorem w474446 (j : ℤ) (c : ℂ) :
    (single j c : ℂ⸨X⸩) = algebraMap ℂ ℂ⸨X⸩ c * (single 1 (1 : ℂ) : ℂ⸨X⸩) ^ j := by
  rw [← w154818, w541206.w752861, HahnSeries.single_mul_single, zero_add, mul_one]

theorem w860889 (Ψ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (hΨ : w575226 1 Ψ) (d : ℂ⸨X⸩) (e : ℤ) :
    (Ψ d * Ψ (single 1 (1 : ℂ)) ^ e * w107538 (Ψ (single 1 (1 : ℂ)))).coeff (-1) =
      d.coeff (-1 - e) := by
  set τ := Ψ (single 1 (1 : ℂ)) with w357142
  have hs0 : ∀ m < (1 : ℤ), (single 1 (1 : ℂ) : ℂ⸨X⸩).coeff m = 0 := by
    intro m hm; rw [HahnSeries.coeff_single_of_ne (by omega)]
  have w551961 : ∀ m < (1 : ℤ), τ.coeff m = 0 := (hΨ 1 _ hs0).1
  have hτ1 : τ.coeff 1 = 1 := by
    rw [(hΨ 1 _ hs0).2]; simp
  have hτ : τ ≠ 0 := by
    intro h; rw [h] at hτ1; simp at hτ1
  have w147330 : w768082 τ := fun m hm => w551961 m (by omega)
  have w198739 : ∀ (j : ℤ) (c : ℂ), Ψ (single j c) = algebraMap ℂ ℂ⸨X⸩ c * τ ^ j := by
    intro j c
    rw [w474446, map_mul, AlgEquiv.commutes, map_zpow₀]
  set N : ℕ := (-e).toNat with hN
  set L : ℤ := min d.order (-1 - e) with hL
  set p : ℂ⸨X⸩ := ∑ j ∈ Finset.Ico L (N : ℤ), single j (d.coeff j) with hp
  have hpc : ∀ m, p.coeff m = if m ∈ Finset.Ico L (N : ℤ) then d.coeff m else 0 := by
    intro m
    rw [hp, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_single]
    by_cases w660186 : m ∈ Finset.Ico L (N : ℤ)
    · rw [if_pos w660186, Finset.sum_eq_single m]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro h; exact absurd w660186 h
    · rw [if_neg w660186]
      apply Finset.sum_eq_zero
      intro j hj
      have : m ≠ j := fun h => w660186 (h ▸ hj)
      simp [this]
  set r : ℂ⸨X⸩ := single (-(N : ℤ)) (1 : ℂ) * (d - p) with hr
  have hdr : d = p + single (N : ℤ) (1 : ℂ) * r := by
    rw [hr, ← mul_assoc, HahnSeries.single_mul_single]
    simp
  have hrn : w768082 r := by
    intro m hm
    rw [hr, HahnSeries.coeff_single_mul, one_mul, HahnSeries.coeff_sub, hpc]
    by_cases w660186 : m - -(N : ℤ) ∈ Finset.Ico L (N : ℤ)
    · rw [if_pos w660186, sub_self]
    · rw [if_neg w660186, sub_zero]
      apply HahnSeries.coeff_eq_zero_of_lt_order
      simp only [Finset.mem_Ico, not_and, not_lt] at w660186
      have : m - -(N : ℤ) < N := by omega
      by_contra hc
      push_neg at hc
      have h1 : L ≤ m - -(N : ℤ) := le_trans (min_le_left _ _) hc
      exact absurd (w660186 h1) (by omega)
  have w437670 : w768082 (Ψ r) := fun m hm => (hΨ 0 r (fun m hm => hrn m hm)).1 m hm
  have w063150 : Ψ d = ∑ j ∈ Finset.Ico L (N : ℤ), algebraMap ℂ ℂ⸨X⸩ (d.coeff j) * τ ^ j +
      τ ^ (N : ℤ) * Ψ r := by
    conv_lhs => rw [hdr]
    rw [map_add, map_mul, hp, map_sum, w198739, map_one, one_mul]
    simp only [w198739]
  have hNe : 0 ≤ (N : ℤ) + e := by omega
  have eq : Ψ d * τ ^ e * w107538 τ = ∑ j ∈ Finset.Ico L (N : ℤ), algebraMap ℂ ℂ⸨X⸩ (d.coeff j) *
      (τ ^ (j + e) * w107538 τ) + τ ^ (((N : ℤ) + e).toNat) * (Ψ r * w107538 τ) := by
    rw [w063150, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      rw [zpow_add₀ hτ]; ring
    · rw [← zpow_natCast, Int.toNat_of_nonneg hNe, zpow_add₀ hτ]; ring
  rw [eq, HahnSeries.coeff_add, w704451 (w661510 w147330 _) (w704451 w437670 (w101923 w147330)) _ (by omega),
    add_zero, HahnSeries.coeff_sum]
  simp only [w033216, w630673 w551961 hτ1]
  have w500537 : ∀ j : ℤ, (j + e = -1) ↔ (j = -1 - e) := fun j => by omega
  simp only [w500537, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  rw [if_pos]
  simp only [Finset.mem_Ico]
  constructor
  · exact min_le_right _ _
  · omega

end w857294

namespace w857294

theorem w412264 {K : Type} [Field K] [Algebra ℂ K] {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} (φ : A)
    (b : Fin k → A) (hb : v359387 φ b) (M : Fin k → Fin k → ℂ[X]) (y : A)
    (hM : ∀ a, y * b a = ∑ a', aeval φ (M a a') * b a') (h : Fin k → (A →ₐ[ℂ] K))
    (hinj : Function.Injective h) (t : K) (ht : ∀ j, h j φ = t) :
    aeval t (∑ a, M a a) = ∑ j, h j y := by
  classical
  set V : Matrix (Fin k) (Fin k) K := Matrix.of fun a j => h j (b a) with hV
  have w000881 : ∀ j (P : ℂ[X]), h j (aeval φ P) = aeval t P := by
    intro j P; rw [← Polynomial.aeval_algHom_apply, ht]
  have w557112 : V.det ≠ 0 := by
    intro h0
    obtain ⟨v, w961853, w573381⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply w961853
    have hg : Function.Injective (fun j => (h j : A →* K)) := by
      intro i j hij
      apply hinj
      ext z
      exact congrArg (fun f : A →* K => f z) hij
    have hli := (linearIndependent_monoidHom A K).comp _ hg
    have hsum : ∑ j, v j • ((fun f : A →* K => (f : A → K)) ∘ (fun j => (h j : A →* K))) j
        = 0 := by
      funext z
      obtain ⟨q, hq, -⟩ := hb z
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
        Pi.zero_apply, MonoidHom.coe_coe]
      rw [hq]
      simp only [map_sum, map_mul, w000881, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro a _
      have ha := congrFun w573381 a
      simp only [Matrix.mulVec, dotProduct, hV, Matrix.of_apply, Pi.zero_apply] at ha
      calc ∑ j, v j * (aeval t (q a) * h j (b a))
          = aeval t (q a) * ∑ j, h j (b a) * v j := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = 0 := by rw [ha, mul_zero]
    exact funext (Fintype.linearIndependent_iff.mp hli v hsum)
  set M' : Matrix (Fin k) (Fin k) K := Matrix.of fun a a' => aeval t (M a a') with hM'
  have w940844 : M' * V = V * Matrix.diagonal (fun j => h j y) := by
    ext a j
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [hM', hV, Matrix.of_apply]
    have := congrArg (h j) (hM a)
    simp only [map_mul, map_sum, w000881] at this
    rw [← this, mul_comm]
  have hinv : IsUnit V.det := isUnit_iff_ne_zero.mpr w557112
  have w453078 : M' = V * Matrix.diagonal (fun j => h j y) * V⁻¹ := by
    rw [← w940844, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hinv, Matrix.mul_one]
  have w592256 : M'.trace = ∑ j, h j y := by
    rw [w453078, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hinv,
      Matrix.one_mul, Matrix.trace_diagonal]
  rw [map_sum, ← w592256]
  simp [Matrix.trace, hM']

theorem w758013 {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} (φ : A) (b : Fin k → A) (hb : v359387 φ b)
    (M : Fin k → Fin k → ℂ[X]) (y : A) (hM : ∀ a, y * b a = ∑ a', aeval φ (M a a') * b a')
    (T : ℂ) (hT : (w715738 φ T).ncard = k) : ∑ᶠ x ∈ w715738 φ T, x y = (∑ a, M a a).eval T := by
  classical
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exfalso
      obtain ⟨q, hq, -⟩ := hb 1
      simp at hq
    · exact hk
  have hfin : (w715738 φ T).Finite := Set.finite_of_ncard_pos (by omega)
  set s := hfin.toFinset with hs
  have hcard : s.card = k := by rw [Set.ncard_eq_toFinset_card _ hfin] at hT; exact hT
  let e : Fin k ≃ s := (s.equivFin.trans (finCongr hcard)).symm
  have hmem : ∀ j, (e j).1 ∈ w715738 φ T := fun j => hfin.mem_toFinset.mp (e j).2
  have hinj : Function.Injective (fun j => (e j).1) := fun i j hij =>
    e.injective (Subtype.ext hij)
  have := w412264 (K := ℂ) φ b hb M y hM (fun j => (e j).1) hinj T (fun j => hmem j)
  rw [Polynomial.coe_aeval_eq_eval] at this
  rw [this, finsum_mem_eq_finite_toFinset_sum _ hfin, ← hs, ← Finset.sum_coe_sort s]
  exact (Equiv.sum_comp e (fun x : s => x.1 y)).symm

end w857294

namespace w857294
open HahnSeries (single)

theorem v966035 (k : ℕ) (hk : 0 < k) (n : ℤ) (j : ℕ) (h : (k : ℤ) * n = (j : ℤ) * k) :
    (j : ℤ) = n := by
  have h2 : (k : ℤ) * (n - j) = 0 := by rw [mul_sub, h]; ring
  rcases mul_eq_zero.mp h2 with h3 | h3 <;> omega

theorem w130157 (k : ℕ) (hk : 0 < k) (Q : ℂ[X]) (n : ℤ) :
    (aeval (single (-(k : ℤ)) (1 : ℂ) : ℂ⸨X⸩) Q).coeff (-((k : ℤ) * n)) =
      if 0 ≤ n then Q.coeff n.toNat else 0 := by
  rw [aeval_eq_sum_range, HahnSeries.coeff_sum]
  simp only [HahnSeries.single_pow, one_pow, Algebra.smul_def, w033216,
    HahnSeries.coeff_single]
  have hc : ∀ i : ℕ, (-((k : ℤ) * n) = i • (-(k : ℤ))) ↔ (i : ℤ) = n := by
    intro i
    rw [nsmul_eq_mul]
    constructor
    · intro h
      have h2 : (k : ℤ) * (n - i) = 0 := by linarith
      rcases mul_eq_zero.mp h2 with h3 | h3
      · omega
      · omega
    · intro h; rw [← h]; ring
  simp only [hc, mul_ite, mul_one, mul_zero]
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    simp only [Nat.cast_inj, Int.toNat_natCast]
    by_cases hm : m ∈ Finset.range (Q.natDegree + 1)
    · rw [Finset.sum_eq_single m]
      · simp [mul_comm]
      · intro j _ hj
        simp [hj]
        intro h
        exact absurd (by exact_mod_cast v966035 k hk _ _ h) hj
      · intro h; exact absurd hm h
    · rw [Finset.sum_eq_zero]
      · rw [Finset.mem_range, not_lt] at hm
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      · intro j hj
        have : j ≠ m := fun h => hm (h ▸ hj)
        simp [this]
        intro h
        exact absurd (by exact_mod_cast v966035 k hk _ _ h) this
  · apply Finset.sum_eq_zero
    intro j _
    have : (j : ℤ) ≠ n := by omega
    simp [this]
    intro h
    exact absurd (v966035 k hk n j h) this

theorem w251543 (w432456 : w541206.v375591) (hch : w541206.w857110) {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ}
    (hk : 0 < k) (φ f : A) (hφ : w371391 k φ.1) (hf : w371391 (k + 1) f.1) (b : Fin k → A)
    (hb : v359387 φ b) (M : Fin k → Fin k → ℂ[X]) (y : A)
    (hM : ∀ a, y * b a = ∑ a', aeval φ (M a a') * b a') (n : ℤ) :
    (y.1 * w107538 φ.1 * φ.1 ^ (-n - 1)).coeff (-1) =
      if 0 ≤ n then -(∑ a, M a a).coeff n.toNat else 0 := by
  have hku : IsUnit (k : ℂ) := isUnit_iff_ne_zero.mpr (by exact_mod_cast hk.ne')
  obtain ⟨Φ, ⟨hΦ, w403298⟩, -⟩ := w432456 ℂ k φ.1 hk hku hφ
  have hΨ : w575226 1 Φ.symm := by
    have := (((hch ℂ).2 1).2 Φ hΦ).1
    rwa [inv_one] at this
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / k) with w151379
  have hω : IsPrimitiveRoot ω k := Complex.isPrimitiveRoot_exp k hk.ne'
  have w038838 : ∀ j : ℕ, ω ^ j ≠ 0 := fun j => pow_ne_zero _ (hω.ne_zero hk.ne')
  have hR : ∀ j : Fin k, ∃ R : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩, ∀ z m,
      (R z).coeff m = (ω ^ (j : ℕ)) ^ m * z.coeff m := by
    intro j
    obtain ⟨R, -, hR⟩ := ((hch ℂ).2 (Units.mk0 (ω ^ (j : ℕ)) (w038838 j))).1
    exact ⟨R, fun z m => by rw [hR, Units.val_zpow_eq_zpow_val, Units.val_mk0]⟩
  choose R hR using hR
  let h : Fin k → (A →ₐ[ℂ] ℂ⸨X⸩) := fun j =>
    ((R j : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩).comp (Φ : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩)).comp A.val
  have hh : ∀ j z, h j z = R j (Φ z.1) := fun j z => rfl
  have w850858 : ∀ j : ℕ, (ω ^ j) ^ k = 1 := by
    intro j; rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have w983780 : ∀ (j : ℕ) (m : ℤ), (ω ^ j) ^ ((k : ℤ) * m) = 1 := by
    intro j m; rw [zpow_mul, zpow_natCast, w850858, one_zpow]
  have ht : ∀ j, h j φ = single (-(k : ℤ)) (1 : ℂ) := by
    intro j
    rw [hh, w403298]
    ext m
    rw [hR, HahnSeries.coeff_single]
    split_ifs with hm
    · subst hm; rw [show -(k : ℤ) = k * (-1) by ring, w983780, one_mul]
    · rw [mul_zero]
  have w279373 : (Φ f.1).coeff (-((k : ℤ) + 1)) = 1 := by
    have h1 := (hΦ (-((k : ℤ) + 1)) f.1 (fun m hm => hf.2 m (by push_cast; omega))).2
    rw [h1]
    have h2 := hf.1
    push_cast at h2
    rw [h2]
    simp
  have key : ∀ j : ℕ, (ω ^ j) ^ (-((k : ℤ) + 1)) = (ω ^ j)⁻¹ := by
    intro j
    rw [zpow_neg, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      pow_succ, w850858, one_mul]
  have hinj : Function.Injective h := by
    intro i i' hii
    have e1 := congrArg (fun g : A →ₐ[ℂ] ℂ⸨X⸩ => (g f).coeff (-((k : ℤ) + 1))) hii
    simp only [hh, hR, w279373, mul_one, key, inv_inj] at e1
    exact Fin.ext (hω.pow_inj i.2 i'.2 e1)
  have w592256 := w412264 φ b hb M y hM h hinj _ ht
  set d := Φ y.1 with hd
  have w639332 : (k : ℂ) * d.coeff (-((k : ℤ) * n)) =
      if 0 ≤ n then (∑ a, M a a).coeff n.toNat else 0 := by
    have e2 := congrArg (fun z : ℂ⸨X⸩ => z.coeff (-((k : ℤ) * n))) w592256
    rw [w130157 k hk, HahnSeries.coeff_sum] at e2
    rw [e2]
    have w694113 : ∀ j : Fin k, (h j y).coeff (-((k : ℤ) * n)) = d.coeff (-((k : ℤ) * n)) := by
      intro j
      rw [hh, hR, show -((k : ℤ) * n) = (k : ℤ) * (-n) by ring, w983780, one_mul]
    rw [Finset.sum_congr rfl (fun j _ => w694113 j), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  set τ := Φ.symm (single 1 (1 : ℂ)) with w357142
  have hτ : τ ≠ 0 := fun h0 => w796742 (Φ.symm.injective (h0.trans (map_zero _).symm))
  have w968312 : φ.1 = τ ^ (-(k : ℤ)) := by
    rw [w357142, ← map_zpow₀, ← w154818, ← w403298, AlgEquiv.symm_apply_apply]
  have w590547 : y.1 = Φ.symm d := (AlgEquiv.symm_apply_apply Φ y.1).symm
  have w197245 : w107538 (τ ^ (-(k : ℤ))) =
      algebraMap ℂ ℂ⸨X⸩ (-(k : ℂ)) * (τ ^ (-(k : ℤ) - 1) * w107538 τ) := by
    have w033666 := Derivation.leibniz_zpow w515619 τ (-(k : ℤ))
    rw [w101631, w101631] at w033666
    rw [w033666, zsmul_eq_mul, smul_eq_mul, map_neg, map_natCast]
    push_cast
    ring
  have hexpr : y.1 * w107538 φ.1 * φ.1 ^ (-n - 1) =
      algebraMap ℂ ℂ⸨X⸩ (-(k : ℂ)) * (Φ.symm d * τ ^ ((k : ℤ) * n - 1) * w107538 τ) := by
    rw [w968312, w197245, w590547, ← zpow_mul,
      show (k : ℤ) * n - 1 = (-(k : ℤ) - 1) + (-(k : ℤ) * (-n - 1)) by ring, zpow_add₀ hτ]
    ring
  rw [hexpr, w033216, w357142, w860889 _ hΨ,
    show -1 - ((k : ℤ) * n - 1) = -((k : ℤ) * n) by ring, neg_mul, w639332]
  split_ifs <;> simp

end w857294

theorem w857294 : w644445 := by
  intro E A γ k φ f y hA hk hφ hf
  obtain ⟨⟨b, hb⟩, -⟩ := E.w474180 A γ k φ f hA hk hφ hf
  have w942263 : ∀ a, ∃ q : Fin k → ℂ[X], y * b a = ∑ a', aeval φ (q a') * b a' :=
    fun a => (hb (y * b a)).exists
  choose M hM using w942263
  exact ⟨∑ a, M a a, fun T hT => w857294.w758013 φ b hb M y hM T hT,
    fun n => w857294.w251543 E.root E.w700253 hk φ f hφ hf b hb M y hM n⟩

end w439130.w705092.w303889
