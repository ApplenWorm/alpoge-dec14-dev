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

namespace w312528

lemma w631693 (c : ℂ) (x : ℂ⸨X⸩) : c • x = HahnSeries.single 0 c * x := by
  ext n; rw [HahnSeries.coeff_smul, HahnSeries.coeff_single_zero_mul, smul_eq_mul]

lemma w243349 (c : ℂ) : algebraMap ℂ ℂ⸨X⸩ c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply]

lemma smul_mul' (c : ℂ) (x y : ℂ⸨X⸩) : (c • x) * y = c • (x * y) := by
  rw [w631693, w631693, mul_assoc]

def w151294 (n : ℤ) (y : ℂ⸨X⸩) : Prop := ∀ m < n, y.coeff m = 0

lemma w273580 {n : ℤ} {y : ℂ⸨X⸩} : w151294 n y ↔ (n : WithTop ℤ) ≤ y.orderTop := by
  rw [HahnSeries.le_orderTop_iff_forall]
  exact ⟨fun h j hj => h j (WithTop.coe_lt_coe.1 hj), fun h m hm => h m (WithTop.coe_lt_coe.2 hm)⟩

lemma w551909 {a b : ℤ} {x y : ℂ⸨X⸩} (hx : w151294 a x) (hy : w151294 b y) : w151294 (a + b) (x * y) := by
  rw [w273580] at *
  calc ((a + b : ℤ) : WithTop ℤ) = (a : WithTop ℤ) + b := WithTop.coe_add a b
    _ ≤ x.orderTop + y.orderTop := add_le_add hx hy
    _ ≤ (x * y).orderTop := HahnSeries.orderTop_add_le_mul

lemma w775859 {n : ℤ} {x y : ℂ⸨X⸩} (hx : w151294 n x) (hy : w151294 n y) : w151294 n (x - y) := fun m hm => by
  rw [HahnSeries.coeff_sub, hx m hm, hy m hm, sub_zero]

lemma w170994 (k : ℤ) (c : ℂ) : w151294 k (HahnSeries.single k c) := fun _ hm =>
  HahnSeries.coeff_single_of_ne hm.ne

lemma w862874 (y : ℂ⸨X⸩) (n : ℤ) : (w107538 y).coeff n = ((n : ℂ) + 1) * y.coeff (n + 1) := by
  simp only [w107538, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]
  push_cast; ring

lemma w588758 {n : ℤ} {y : ℂ⸨X⸩} (h : w151294 n y) : w151294 (n - 1) (w107538 y) := fun m hm => by
  rw [w862874, h (m + 1) (by omega), mul_zero]

lemma w468894 {y : ℂ⸨X⸩} (h : w151294 0 y) : w151294 0 (w107538 y) := fun m hm => by
  rw [w862874]
  rcases eq_or_lt_of_le (show m + 1 ≤ 0 by omega) with h1 | h1
  · rw [show (m : ℂ) + 1 = ((m + 1 : ℤ) : ℂ) by push_cast; ring, h1]; simp
  · rw [h (m + 1) h1, mul_zero]

lemma w165851 (k : ℤ) (c : ℂ) :
    w107538 (HahnSeries.single k c) = HahnSeries.single (k - 1) ((k : ℂ) * c) := by
  ext n
  rw [w862874, HahnSeries.coeff_single, HahnSeries.coeff_single]
  by_cases h : n = k - 1
  · subst h; simp
  · rw [if_neg (by omega), if_neg h, mul_zero]

def w456816 (y : ℂ⸨X⸩) : ℂ⸨X⸩ := HahnSeries.single 1 1 * w107538 y

lemma w127329 (y : ℂ⸨X⸩) (n : ℤ) : (w456816 y).coeff n = (n : ℂ) * y.coeff n := by
  rw [w456816, HahnSeries.coeff_single_mul, w862874, one_mul, sub_add_cancel]; push_cast; ring

lemma w238392 (y : ℂ⸨X⸩) : (w456816 y).support ⊆ y.support := fun n hn => by
  rw [HahnSeries.mem_support] at *; rw [w127329] at hn; exact right_ne_zero_of_mul hn

lemma w668482 (x y : ℂ⸨X⸩) : w456816 (x * y) = w456816 x * y + x * w456816 y := by
  ext m
  rw [HahnSeries.coeff_add, w127329, HahnSeries.coeff_mul (x := x) (y := y),
    HahnSeries.coeff_mul_left' x.isPWO_support (w238392 x),
    HahnSeries.coeff_mul_right' y.isPWO_support (w238392 y), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w842588 hij => ?_
  rw [Finset.mem_addAntidiagonal] at hij
  rw [w127329, w127329, ← hij.2.2]; push_cast; ring

lemma w024068 (y : ℂ⸨X⸩) : w107538 y = HahnSeries.single (-1) 1 * w456816 y := by
  rw [w456816, ← mul_assoc, HahnSeries.single_mul_single]; simp

lemma w351506 (x y : ℂ⸨X⸩) : w107538 (x * y) = w107538 x * y + x * w107538 y := by
  rw [w024068 (x * y), w024068 x, w024068 y, w668482]; ring

lemma v861684 (k : ℤ) (c : ℂ) :
    HahnSeries.single k c = c • HahnSeries.single k (1 : ℂ) := by
  ext m
  rw [HahnSeries.coeff_smul, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

lemma w868481 : HahnSeries.single (1 : ℤ) (1 : ℂ) * HahnSeries.single (-1) 1 = 1 := by
  rw [HahnSeries.single_mul_single]; simp

lemma w772137 : HahnSeries.single (-1 : ℤ) (1 : ℂ) * HahnSeries.single 1 1 = 1 := by
  rw [HahnSeries.single_mul_single]; simp

lemma w063804 : w107538 (HahnSeries.single (1 : ℤ) (1 : ℂ)) = 1 := by
  rw [w165851]; simp

lemma w414594 : w107538 (1 : ℂ⸨X⸩) = 0 := by
  rw [← HahnSeries.single_zero_one, w165851]; simp

lemma w546601 (z : ℂ⸨X⸩) (N : ℤ) : ∃ (s : Finset ℤ) (t : ℂ⸨X⸩),
    z = ∑ k ∈ s, HahnSeries.single k (z.coeff k) + t ∧ w151294 N t := by
  refine ⟨Finset.Ico z.order N, z - ∑ k ∈ Finset.Ico z.order N, HahnSeries.single k (z.coeff k),
    by abel, fun m hm => ?_⟩
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  by_cases h : m ∈ Finset.Ico z.order N
  · rw [Finset.sum_eq_single_of_mem m h
      (fun k _ hk => HahnSeries.coeff_single_of_ne (Ne.symm hk)), HahnSeries.coeff_single_same,
      sub_self]
  · rw [Finset.sum_eq_zero (fun k hk => HahnSeries.coeff_single_of_ne
      (fun e => h (by rw [e]; exact hk)))]
    rw [Finset.mem_Ico] at h
    rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), sub_zero]

section change
variable {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩}

lemma w232743 (c : ℂ) (y : ℂ⸨X⸩) : Φ (c • y) = c • Φ y := by
  have e := Φ.commutes c
  rw [w243349] at e
  rw [w631693, w631693, map_mul Φ, e]

def w342001 (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) : ℂ⸨X⸩ →ₗ[ℂ] ℂ⸨X⸩ where
  toFun y := w107538 (Φ y) - Φ (w107538 y) * w107538 (Φ (HahnSeries.single 1 1))
  map_add' x y := by simp only [map_add, add_mul]; abel
  map_smul' c y := by simp only [w232743, map_smul, smul_mul', smul_sub, RingHom.id_apply]

lemma w963644 (y : ℂ⸨X⸩) :
    w342001 Φ y = w107538 (Φ y) - Φ (w107538 y) * w107538 (Φ (HahnSeries.single 1 1)) := rfl

lemma w754885 (y z : ℂ⸨X⸩) : w342001 Φ (y * z) = w342001 Φ y * Φ z + Φ y * w342001 Φ z := by
  simp only [w963644, map_mul, w351506, map_add]; ring

lemma w166047 : w342001 Φ 1 = 0 := by
  rw [w963644, map_one Φ, w414594, map_zero Φ, zero_mul, sub_zero]

lemma w311155 : w342001 Φ (HahnSeries.single 1 1) = 0 := by
  rw [w963644, w063804, map_one Φ, one_mul, sub_self]

lemma w390694 (h : w575226 μ Φ) : w151294 1 (Φ (HahnSeries.single 1 1)) :=
  (h 1 _ (w170994 1 1)).1

lemma w052831 (h : w575226 μ Φ) : w151294 0 (w107538 (Φ (HahnSeries.single 1 1))) := by
  have := w588758 (w390694 h); rwa [sub_self] at this

lemma w218798 (h : w575226 μ Φ) : Φ (HahnSeries.single 1 1) ≠ 0 := by
  intro h0
  have h1 := (h 1 (HahnSeries.single 1 1) (w170994 1 1)).2
  rw [h0, HahnSeries.coeff_single_same, mul_one, HahnSeries.coeff_zero] at h1
  exact (μ ^ (1 : ℤ)).ne_zero h1.symm

lemma w336181 (h : w575226 μ Φ) : w342001 Φ (HahnSeries.single (-1) 1) = 0 := by
  have e := w166047 (Φ := Φ)
  rw [← w772137, w754885, w311155, mul_zero, add_zero] at e
  exact (mul_eq_zero.1 e).resolve_right (w218798 h)

lemma w942910 {y : ℂ⸨X⸩} (hy : w342001 Φ y = 0) (n : ℕ) : w342001 Φ (y ^ n) = 0 := by
  induction n with
  | zero => rw [pow_zero]; exact w166047
  | succ n ih => rw [pow_succ, w754885, ih, hy]; simp

lemma w794236 (h : w575226 μ Φ) (k : ℤ) (c : ℂ) : w342001 Φ (HahnSeries.single k c) = 0 := by
  rw [v861684, map_smul]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have e : HahnSeries.single (n : ℤ) (1 : ℂ) = HahnSeries.single 1 1 ^ n := by
      rw [HahnSeries.single_pow]; simp
    rw [e, w942910 w311155, smul_zero]
  · have e : HahnSeries.single (-(n : ℤ)) (1 : ℂ) = HahnSeries.single (-1) 1 ^ n := by
      rw [HahnSeries.single_pow]; simp
    rw [e, w942910 (w336181 h), smul_zero]

lemma w931316 (h : w575226 μ Φ) {N : ℤ} {t : ℂ⸨X⸩} (ht : w151294 N t) : w151294 (N - 1) (w342001 Φ t) := by
  rw [w963644]
  have h1 : w151294 (N - 1) (w107538 (Φ t)) := w588758 (h N t ht).1
  have h2 : w151294 (N - 1) (Φ (w107538 t)) := (h (N - 1) _ (w588758 ht)).1
  have h3 := w551909 h2 (w052831 h)
  rw [add_zero] at h3
  exact w775859 h1 h3

lemma v113546 (h : w575226 μ Φ) (y : ℂ⸨X⸩) :
    w107538 (Φ y) = Φ (w107538 y) * w107538 (Φ (HahnSeries.single 1 1)) := by
  have e : w342001 Φ y = 0 := by
    refine HahnSeries.ext (funext fun m => ?_)
    obtain ⟨s, t, hz, ht⟩ := w546601 y (m + 2)
    rw [hz, map_add, map_sum]
    simp only [w794236 h, Finset.sum_const_zero, zero_add]
    exact w931316 h ht m (by omega)
  rw [w963644, sub_eq_zero] at e; exact e

lemma w822181 (σ τ : ℂ⸨X⸩) (h1 : w151294 1 σ) (h2 : w151294 (-1) τ) (h3 : τ * σ = 1) :
    (τ * w107538 σ).coeff (-1) = 1 := by
  have hσ : σ = HahnSeries.single 1 1 * (HahnSeries.single (-1) 1 * σ) := by
    rw [← mul_assoc, w868481, one_mul]
  have huv : (HahnSeries.single 1 1 * τ) * (HahnSeries.single (-1) 1 * σ) = 1 := by
    calc (HahnSeries.single 1 1 * τ) * (HahnSeries.single (-1) 1 * σ)
        = (HahnSeries.single 1 1 * HahnSeries.single (-1) 1) * (τ * σ) := by ring
      _ = 1 := by rw [w868481, h3, one_mul]
  have hd : w107538 σ = HahnSeries.single (-1) 1 * σ +
      HahnSeries.single 1 1 * w107538 (HahnSeries.single (-1) 1 * σ) := by
    conv_lhs => rw [hσ]
    rw [w351506, w063804, one_mul]
  have hu : w151294 0 (HahnSeries.single 1 1 * τ) := by
    have := w551909 (w170994 1 1) h2; rwa [add_neg_cancel] at this
  have w573381 : w151294 0 (HahnSeries.single (-1) 1 * σ) := by
    have := w551909 (w170994 (-1) 1) h1; rwa [neg_add_cancel] at this
  have hw := w551909 hu (w468894 w573381)
  rw [add_zero] at hw
  have key : τ * w107538 σ = HahnSeries.single (-1) 1 +
      (HahnSeries.single 1 1 * τ) * w107538 (HahnSeries.single (-1) 1 * σ) := by
    calc τ * w107538 σ = (HahnSeries.single (-1) 1 * HahnSeries.single 1 1) *
          (τ * (HahnSeries.single (-1) 1 * σ)) + (HahnSeries.single (-1) 1 *
          HahnSeries.single 1 1) * (τ * HahnSeries.single 1 1 *
          w107538 (HahnSeries.single (-1) 1 * σ)) := by rw [w772137, hd]; ring
      _ = HahnSeries.single (-1) 1 * ((HahnSeries.single 1 1 * τ) *
          (HahnSeries.single (-1) 1 * σ)) + (HahnSeries.single (-1) 1 *
          HahnSeries.single 1 1) * ((HahnSeries.single 1 1 * τ) *
          w107538 (HahnSeries.single (-1) 1 * σ)) := by ring
      _ = _ := by rw [huv, w772137]; ring
  rw [key, HahnSeries.coeff_add, HahnSeries.coeff_single_same, hw (-1) (by norm_num), add_zero]

lemma w987598 (h : w575226 μ Φ) :
    (Φ (HahnSeries.single (-1) 1) * w107538 (Φ (HahnSeries.single 1 1))).coeff (-1) = 1 :=
  w822181 _ _ (w390694 h) (h (-1) _ (w170994 (-1) 1)).1
    (by rw [← map_mul Φ, w772137, map_one Φ])

lemma w158004 (h : w575226 μ Φ) {k : ℤ} (hk : k ≠ -1) :
    (Φ (HahnSeries.single k 1) * w107538 (Φ (HahnSeries.single 1 1))).coeff (-1) = 0 := by
  have hk' : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (show k + 1 ≠ 0 by omega)
  have e : HahnSeries.single k (1 : ℂ) =
      w107538 (HahnSeries.single (k + 1) (((k : ℂ) + 1)⁻¹)) := by
    rw [w165851, add_sub_cancel_right]; push_cast; rw [mul_inv_cancel₀ hk']
  rw [e, ← v113546 h, w862874]; norm_num

lemma w990467 (h : w575226 μ Φ) (z : ℂ⸨X⸩) :
    (Φ z * w107538 (Φ (HahnSeries.single 1 1))).coeff (-1) = z.coeff (-1) := by
  obtain ⟨s, t, hz, ht⟩ := w546601 z 0
  have hst : ∀ k ∈ s, (Φ (HahnSeries.single k (z.coeff k)) *
      w107538 (Φ (HahnSeries.single 1 1))).coeff (-1) =
      (HahnSeries.single k (z.coeff k)).coeff (-1) := by
    intro k _
    rw [v861684 k (z.coeff k), w232743, smul_mul', HahnSeries.coeff_smul,
      HahnSeries.coeff_smul]
    by_cases hk : k = -1
    · subst hk; rw [w987598 h, HahnSeries.coeff_single_same]
    · rw [w158004 h hk, HahnSeries.coeff_single_of_ne (Ne.symm hk)]
  have htv := w551909 (h 0 t ht).1 (w052831 h)
  rw [add_zero] at htv
  rw [hz, map_add, map_sum, add_mul, Finset.sum_mul, HahnSeries.coeff_add, HahnSeries.coeff_sum,
    HahnSeries.coeff_add, HahnSeries.coeff_sum, Finset.sum_congr rfl hst, htv (-1) (by norm_num),
    ht (-1) (by norm_num)]

lemma w635571 {g : ℕ} {C C' : w569116 ℂ g} (hI : C.v463352 C' μ Φ) {ω : ℂ⸨X⸩}
    (hω : ω ∈ w382262 C.ring) : Φ ω * w107538 (Φ (HahnSeries.single 1 1)) ∈ w382262 C'.ring := by
  refine ⟨?_, fun y hy => ?_⟩
  · have := w551909 (hI.1 0 ω hω.1).1 (w052831 hI.1)
    rw [add_zero] at this; exact this
  · rw [← hI.2] at hy
    obtain ⟨w253539, hy0, rfl⟩ := Subalgebra.mem_map.1 hy
    have e : ((Φ : ℂ⸨X⸩ →ₐ[ℂ] ℂ⸨X⸩) w253539) = Φ w253539 := rfl
    rw [e, ← mul_assoc, ← map_mul Φ, w990467 hI.1]
    exact hω.2 w253539 hy0

end change

section w482450
variable {g : ℕ} {C : w569116 ℂ g}

lemma w090395 (C : w569116 ℂ g) : (Set.ofPred (· ∈ C.w658876)).Finite := C.w658876.finite_toSet

lemma v547014 (hV : C.v225906) : (w090395 C).toFinset.card = g := by
  have e : (w090395 C).toFinset = C.w658876 := by ext; simp [Set.ofPred]
  rw [e, hV.card]

lemma w568471 (hV : C.v225906) (a : Fin g) : a.1 < (w090395 C).toFinset.card := by
  rw [v547014 hV]; exact a.2

lemma w492940 (hV : C.v225906) (a : Fin g) : v585129 C a ∈ C.w658876 :=
  Nat.nth_mem_of_lt_card (w090395 C) (w568471 hV a)

lemma w265296 (hV : C.v225906) : StrictMono (v585129 C) := fun _ b hab =>
  Nat.nth_lt_nth_of_lt_card (w090395 C) hab (w568471 hV b)

lemma w585944 (hV : C.v225906) {a b : Fin g} (h : v585129 C a = v585129 C b) : a = b :=
  (w265296 hV).injective h

lemma w022510 (hV : C.v225906) : Set.range (v585129 C) = C.w658876 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a, rfl⟩; exact w492940 hV a
  · intro i hi
    have : i ∈ Nat.nth (· ∈ C.w658876) '' Set.Iio (w090395 C).toFinset.card := by
      rw [Nat.image_nth_Iio_card]; exact hi
    obtain ⟨n, hn, rfl⟩ := this
    exact ⟨⟨n, by rw [← v547014 hV]; exact hn⟩, rfl⟩

lemma w575897 (hV : C.v225906) (a : Fin g) : 1 ≤ v585129 C a := (hV.range _ (w492940 hV a)).1

lemma w877504 (hV : C.v225906) : ∑ a, v585129 C a = ∑ i ∈ C.w658876, i := by
  have w102701 : Finset.univ.image (v585129 C) = C.w658876 := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, w022510 hV]
  rw [← w102701, Finset.sum_image (fun a _ b _ h => w585944 hV h)]

lemma w863100 (C : w569116 ℂ g) (a : Fin g) (n : ℕ) : (v066965 C a).coeff (n : ℤ) =
    (if n + 1 = v585129 C a then 1 else 0) - (C.f (n + 1)).coeff (-(v585129 C a : ℤ)) := by
  rw [v066965, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk]

lemma w562815 (C : w569116 ℂ g) (a : Fin g) : w151294 0 (v066965 C a) := fun m hm => by
  rw [v066965, PowerSeries.coeff_coe, if_pos hm]

lemma w910063 (hV : C.v225906) (a b : Fin g) :
    (v066965 C a).coeff ((v585129 C b : ℤ) - 1) = if a = b then 1 else 0 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, v585129 C b = n + 1 := ⟨v585129 C b - 1, by have := w575897 hV b; omega⟩
  have hz := hV.zero _ (w492940 hV b)
  rw [hn, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, w863100, ← hn, hz,
    HahnSeries.coeff_zero, sub_zero]
  by_cases hab : a = b
  · subst hab; simp
  · rw [if_neg (fun h => hab (w585944 hV h.symm)), if_neg hab]

lemma w832055 (hV : C.v225906) {ω : ℂ⸨X⸩} (hω : w151294 0 ω) {j : ℕ} (hj : j ∉ C.w658876) :
    (C.f j * ω).coeff (-1) = ω.coeff ((j : ℤ) - 1) +
      ∑ a, ω.coeff ((v585129 C a : ℤ) - 1) * (C.f j).coeff (-(v585129 C a : ℤ)) := by
  have ht : w151294 1 (C.f j - (HahnSeries.single (-(j : ℤ)) 1 +
      ∑ a, HahnSeries.single (-(v585129 C a : ℤ)) ((C.f j).coeff (-(v585129 C a : ℤ))))) := by
    intro m hm
    obtain ⟨i, rfl⟩ : ∃ i : ℕ, m = -(i : ℤ) := ⟨(-m).toNat, by omega⟩
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_add, HahnSeries.coeff_sum]
    by_cases hi : i ∈ C.w658876
    · obtain ⟨b, rfl⟩ : ∃ b, v585129 C b = i := by
        rw [← Set.mem_range, w022510 hV]; exact hi
      have h1 : (HahnSeries.single (-(j : ℤ)) (1 : ℂ)).coeff (-(v585129 C b : ℤ)) = 0 :=
        HahnSeries.coeff_single_of_ne (by
          intro e; apply hj; have : v585129 C b = j := by omega
          rw [← this]; exact hi)
      rw [h1, Finset.sum_eq_single b (fun a _ hab => HahnSeries.coeff_single_of_ne (by
          intro e; apply hab; apply w585944 hV; omega)) (by simp),
        HahnSeries.coeff_single_same]
      ring
    · rw [hV.w730648 j hj i hi, Finset.sum_eq_zero (fun a _ => HahnSeries.coeff_single_of_ne (by
          intro e; apply hi; have : i = v585129 C a := by omega
          rw [this]; exact w492940 hV a))]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, HahnSeries.coeff_single_same]; ring
      · rw [if_neg hij, HahnSeries.coeff_single_of_ne (by omega)]; ring
  have hsplit : C.f j * ω = (HahnSeries.single (-(j : ℤ)) 1 +
      ∑ a, HahnSeries.single (-(v585129 C a : ℤ)) ((C.f j).coeff (-(v585129 C a : ℤ)))) * ω +
      (C.f j - (HahnSeries.single (-(j : ℤ)) 1 +
      ∑ a, HahnSeries.single (-(v585129 C a : ℤ)) ((C.f j).coeff (-(v585129 C a : ℤ))))) * ω := by ring
  have w895881 := w551909 ht hω
  rw [hsplit, HahnSeries.coeff_add, w895881 (-1) (by norm_num), add_zero, add_mul, Finset.sum_mul,
    HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_single_mul, one_mul,
    show (-1 : ℤ) - -(j : ℤ) = (j : ℤ) - 1 by ring]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [HahnSeries.coeff_single_mul, mul_comm,
    show (-1 : ℤ) - -(v585129 C a : ℤ) = (v585129 C a : ℤ) - 1 by ring]

lemma w303018 (hV : C.v225906) {x y : ℂ⸨X⸩} (hx : x ∈ Submodule.span ℂ (Set.range C.f))
    (hy : y ∈ Submodule.span ℂ (Set.range C.f)) : x * y ∈ Submodule.span ℂ (Set.range C.f) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hV.mul i j
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [mul_comm, smul_mul', mul_comm]; exact Submodule.smul_mem _ c hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul c x _ hx => rw [smul_mul']; exact Submodule.smul_mem _ c hx

lemma w518802 (hV : C.v225906) {y : ℂ⸨X⸩} (hy : y ∈ C.ring) :
    y ∈ Submodule.span ℂ (Set.range C.f) := by
  have hy' : y ∈ Algebra.adjoin ℂ (Set.range C.f) := hy
  clear hy
  induction hy' using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap r =>
    have e : HahnSeries.single 0 r = r • C.f 0 := by rw [hV.one, w631693, mul_one]
    rw [w243349, e]
    exact Submodule.smul_mem (Submodule.span ℂ (Set.range C.f)) r
      (Submodule.subset_span (Set.mem_range_self (f := C.f) 0))
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy => exact w303018 hV hx hy

lemma w021514 (hV : C.v225906) {ω : ℂ⸨X⸩} (hω : w151294 0 ω) (hc : ∀ j ∉ C.w658876, ω.coeff ((j : ℤ) - 1) +
    ∑ a, ω.coeff ((v585129 C a : ℤ) - 1) * (C.f j).coeff (-(v585129 C a : ℤ)) = 0) {y : ℂ⸨X⸩}
    (hy : y ∈ C.ring) : (y * ω).coeff (-1) = 0 := by
  have hs := w518802 hV hy
  clear hy
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    by_cases hj : j ∈ C.w658876
    · rw [hV.zero j hj, zero_mul]; rfl
    · rw [w832055 hV hω hj]; exact hc j hj
  | zero => rw [zero_mul]; rfl
  | add x y _ _ hx hy => rw [add_mul, HahnSeries.coeff_add, hx, hy, add_zero]
  | smul c x _ hx => rw [smul_mul', HahnSeries.coeff_smul, hx, smul_zero]

lemma w626134 (hV : C.v225906) (ω : ℂ⸨X⸩) (m : ℕ) :
    (∑ a, ω.coeff ((v585129 C a : ℤ) - 1) • v066965 C a).coeff (m : ℤ) =
      if m + 1 ∈ C.w658876 then ω.coeff (m : ℤ)
      else -∑ a, ω.coeff ((v585129 C a : ℤ) - 1) * (C.f (m + 1)).coeff (-(v585129 C a : ℤ)) := by
  rw [HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, w863100]
  split_ifs with h
  · obtain ⟨b, hb⟩ : ∃ b, v585129 C b = m + 1 := by
      rw [← Set.mem_range, w022510 hV]; exact h
    rw [hV.zero _ h, Finset.sum_eq_single b]
    · rw [if_pos hb.symm, hb]; simp
    · intro a _ hab
      rw [if_neg (fun h' => hab (w585944 hV (h'.symm.trans hb.symm)))]; simp
    · simp
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [if_neg (fun h' => h (by rw [h']; exact w492940 hV a))]; ring

lemma w943420 (hV : C.v225906) (ω : ℂ⸨X⸩) :
    ω ∈ w382262 C.ring ↔ ω = ∑ a, ω.coeff ((v585129 C a : ℤ) - 1) • v066965 C a := by
  have hvb : w151294 0 (∑ a, ω.coeff ((v585129 C a : ℤ) - 1) • v066965 C a) := fun m hm => by
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun a _ => by rw [HahnSeries.coeff_smul, w562815 C a m hm, smul_zero]
  constructor
  · rintro ⟨h0, h1⟩
    refine HahnSeries.ext (funext fun n => ?_)
    rcases lt_or_ge n 0 with hn | hn
    · rw [h0 n hn, hvb n hn]
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [w626134 hV]
      split_ifs with h
      · rfl
      · have e := w832055 hV h0 h
        rw [h1 _ (Algebra.subset_adjoin ⟨m + 1, rfl⟩)] at e
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at e
        linear_combination -e
  · intro h
    have hc : ∀ n, ω.coeff n = (∑ a, ω.coeff ((v585129 C a : ℤ) - 1) • v066965 C a).coeff n :=
      fun n => congrArg (fun x : ℂ⸨X⸩ => x.coeff n) h
    have h0 : w151294 0 ω := fun m hm => (hc m).trans (hvb m hm)
    refine ⟨h0, fun y hy => w021514 hV h0 ?_ hy⟩
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | w569242
    · have e1 : ∀ a, (C.f 0).coeff (-(v585129 C a : ℤ)) = 0 := fun a => by
        rw [hV.one, HahnSeries.coeff_one, if_neg]; have := w575897 hV a; omega
      simp only [e1, mul_zero, Finset.sum_const_zero, add_zero]
      exact h0 _ (by norm_num)
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have e := hc m
      rw [w626134 hV, if_neg hj] at e
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [e, neg_add_cancel]

end w482450

end w312528


theorem w312528 : w777522 := by
  intro _ g C hV
  refine ⟨fun a b => w312528.w910063 hV a b, fun ω => w312528.w943420 hV ω,
    ⟨w312528.w877504 hV, w312528.w265296 hV, w312528.w022510 hV⟩,
    fun C' μ Φ hI => ⟨w312528.v113546 hI.1, fun ω hω => w312528.w635571 hI hω⟩⟩

end w439130.w705092.w303889
