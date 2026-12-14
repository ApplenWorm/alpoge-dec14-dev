module
public import P.M84773

@[expose] public section

noncomputable section
namespace w439130.w843312
open w439130.V

namespace w952267

section Point
variable {K F : Type} [Field K] [Field F] (z : v294081 K F)

theorem w273828 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp only [v294081.val, h, ↓reduceDIte]

theorem v767216 : z.val 0 = 0 := by
  rw [w273828 z (zero_mem _)]
  exact map_zero z.φ

theorem v511997 : z.val 1 = 1 := by
  rw [w273828 z (one_mem _)]
  exact map_one z.φ

theorem v854966 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [w273828 z (add_mem hx hy), w273828 z hx, w273828 z hy]
  exact map_add z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem v939105 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [w273828 z (mul_mem hx hy), w273828 z hx, w273828 z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem v855644 {x : K} (hx : x ∈ z.A) (n : ℕ) : z.val (x ^ n) = z.val x ^ n := by
  rw [w273828 z (pow_mem hx n), w273828 z hx]
  exact map_pow z.φ ⟨x, hx⟩ n

theorem v082918 {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using v767216 z
  | cons a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ z.A := fun i hi => h i (Finset.mem_cons_of_mem hi)
    rw [Finset.sum_cons, Finset.sum_cons, v854966 z (h a (Finset.mem_cons_self a s)) (sum_mem hs), ih hs]

theorem w427006 {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∏ i ∈ s, f i) = ∏ i ∈ s, z.val (f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using v511997 z
  | cons a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ z.A := fun i hi => h i (Finset.mem_cons_of_mem hi)
    rw [Finset.prod_cons, Finset.prod_cons, v939105 z (h a (Finset.mem_cons_self a s)) (prod_mem hs), ih hs]

theorem v122144 {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) : z.val y⁻¹ = (z.val y)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← v939105 z hy hy', mul_inv_cancel₀ h0, v511997])

theorem w921950 {k ι : Type} [Field k] [Algebra k K] [Fintype ι] (P : MvPolynomial ι k) (x : ι → K)
    (hx : ∀ i, x i ∈ z.A) (hc : ∀ d ∈ P.support, algebraMap k K (P.coeff d) ∈ z.A) :
    z.val (MvPolynomial.aeval x P) =
      ∑ d ∈ P.support, z.val (algebraMap k K (P.coeff d)) * ∏ i, z.val (x i) ^ d i := by
  have hp : ∀ d : ι →₀ ℕ, ∏ i, x i ^ d i ∈ z.A := fun d => prod_mem fun i _ => pow_mem (hx i) _
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', v082918 z _ _ fun d hd => mul_mem (hc d hd) (hp d)]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [v939105 z (hc d hd) (hp d), w427006 z _ _ fun i _ => pow_mem (hx i) _]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => v855644 z (hx i) _)

end Point

theorem w779922 {ι : Type} [Fintype ι] (x : ι → ℝ) (d : ι →₀ ℕ) (hd : d ≠ 0) {r : ℝ} (hr : r ≤ 1)
    (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ r) : ∏ i, x i ^ d i ≤ r := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by simpa using Finsupp.ne_iff.1 hd
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have w220781 : ∏ i ∈ Finset.univ.erase j, x i ^ d i ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => pow_nonneg (h0 i) _) fun i _ => pow_le_one₀ (h0 i) ((h1 i).trans hr)
  have hxj : x j ^ d j ≤ x j := pow_le_of_le_one (h0 j) ((h1 j).trans hr) hj
  calc x j ^ d j * ∏ i ∈ Finset.univ.erase j, x i ^ d i ≤ x j * 1 :=
        mul_le_mul hxj w220781 (Finset.prod_nonneg fun i _ => pow_nonneg (h0 i) _) (h0 j)
    _ ≤ r := by rw [mul_one]; exact h1 j

theorem w443402 {Γ₀ ι : Type} [LinearOrderedCommGroupWithZero Γ₀] [Fintype ι] (x : ι → Γ₀)
    (d : ι →₀ ℕ) (hd : d ≠ 0) (h : ∀ i, x i < 1) : ∏ i, x i ^ d i < 1 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by simpa using Finsupp.ne_iff.1 hd
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have w220781 : ∏ i ∈ Finset.univ.erase j, x i ^ d i ≤ 1 :=
    Finset.prod_le_one fun i _ => pow_le_one' (h i).le _
  have hxj : x j ^ d j < 1 := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [hn, pow_succ]
    exact (mul_le_of_le_one_left' (pow_le_one' (h j).le n)).trans_lt (h j)
  exact (mul_le_of_le_one_right' w220781).trans_lt hxj

section w569116
variable {k K : Type} [Field k] [Field K] [Algebra k K]

open Classical in
def w565032 {A : Type} [Fintype A] (D : Derivation k K K) (s : A → K) (u : K) : Finset K :=
  (({u, u⁻¹} ∪ Finset.univ.image fun a => s a / D u) ∪
    Finset.univ.image fun p : A × A => (s p.1 * D (s p.2) - s p.2 * D (s p.1)) / D u ^ 3).filter (· ≠ 0)

variable {A : Type} [Fintype A] {D : Derivation k K K} {s : A → K} {u y : K}

theorem w329577 : y ∈ w565032 D s u ↔ (y = u ∨ y = u⁻¹ ∨ (∃ a, s a / D u = y) ∨
    ∃ a b, (s a * D (s b) - s b * D (s a)) / D u ^ 3 = y) ∧ y ≠ 0 := by
  unfold w565032
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and, Prod.exists, or_assoc]

theorem w960875 (hy : y ∈ w565032 D s u) : y ≠ 0 := (w329577.1 hy).2

theorem w191818 {p : K → Prop} (h₁ : p u) (h₂ : p u⁻¹) (h₃ : ∀ a, p (s a / D u))
    (h₄ : ∀ a b, p ((s a * D (s b) - s b * D (s a)) / D u ^ 3)) : ∀ y ∈ w565032 D s u, p y := by
  intro y hy
  rcases (w329577.1 hy).1 with rfl | rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩
  exacts [h₁, h₂, h₃ a, h₄ a b]

theorem w903560 (hy : y = u ∨ y = u⁻¹ ∨ (∃ a, s a / D u = y) ∨
    ∃ a b, (s a * D (s b) - s b * D (s a)) / D u ^ 3 = y) (h0 : y ≠ 0) : y ∈ w565032 D s u :=
  w329577.2 ⟨hy, h0⟩

end w569116

end w952267

open w952267 in
theorem w639846 : w952267 := by
  classical
  intro hL w512847 k K _ _ _ _ hK D t w378312 A _ s hs
  let Y : {u : K // u ≠ 0 ∧ D u ≠ 0} → Finset K := fun u => w565032 D s u.1
  obtain ⟨Ξ, w943557⟩ := w512847 k K _ Y (fun u y hy => w960875 hy) fun V hV => by
    obtain ⟨u, huV, w486781, w575570, h₁, h₂⟩ := hL k K hK D t w378312 A s hs V hV
    have hu : u ≠ 0 := by rintro rfl; exact w575570 (map_zero D)
    exact ⟨⟨u, hu, w575570⟩, w191818 huV w486781 h₁ h₂⟩
  have hP : ∀ ψ : ∀ u : Ξ, {y // y ∈ Y u.1}, ∃ P : MvPolynomial Ξ k, MvPolynomial.constantCoeff P = 0 ∧
      MvPolynomial.aeval (fun u : Ξ => ((ψ u : K))⁻¹) P = 1 := fun ψ => w943557 (fun u => ψ u) fun u => (ψ u).2
  choose P hP₀ hP₁ using hP
  let M : ℕ := Finset.univ.sup fun ψ => (P ψ).support.card
  let S : Finset k := Finset.univ.biUnion fun ψ => (P ψ).support.image (P ψ).coeff
  let Γ : Finset K := (Ξ.biUnion fun u => Y u ∪ (Y u).image (·⁻¹) ∪ {D u.1 / u.1}) ∪ S.image (algebraMap k K)
  refine ⟨Ξ.image Subtype.val, Γ, S, (M + 1) ^ 2 + 2, ?_, ?_⟩
  · intro u hu
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
    exact v.2.2
  intro F _ z hΓ
  have hY : ∀ u ∈ Ξ, ∀ y ∈ Y u, y ∈ z.A := fun u hu y hy => hΓ _ (Finset.mem_union_left _
    (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_union_left _ (Finset.mem_union_left _ hy)⟩))
  have w740560 : ∀ u ∈ Ξ, ∀ y ∈ Y u, y⁻¹ ∈ z.A := fun u hu y hy => hΓ _ (Finset.mem_union_left _
    (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy))⟩))
  have w575570 : ∀ u ∈ Ξ, D u.1 / u.1 ∈ z.A := fun u hu => hΓ _ (Finset.mem_union_left _
    (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩))
  have w639332 : ∀ ψ, ∀ d ∈ (P ψ).support, (P ψ).coeff d ∈ S := fun ψ d hd =>
    Finset.mem_biUnion.2 ⟨ψ, Finset.mem_univ _, Finset.mem_image_of_mem _ hd⟩
  have hS : ∀ ψ, ∀ d ∈ (P ψ).support, algebraMap k K ((P ψ).coeff d) ∈ z.A := fun ψ d hd =>
    hΓ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (w639332 ψ d hd)))
  have w579870 : ∀ ψ, ∀ d ∈ (P ψ).support, d ≠ 0 := by
    rintro ψ d hd rfl
    exact MvPolynomial.mem_support_iff.1 hd (by rw [← MvPolynomial.constantCoeff_eq]; exact hP₀ ψ)
  have w759487 : ∀ ψ : ∀ u : Ξ, {y // y ∈ Y u.1}, 1 = ∑ d ∈ (P ψ).support,
      z.val (algebraMap k K ((P ψ).coeff d)) * ∏ u, (z.val (ψ u))⁻¹ ^ d u := by
    intro ψ
    have hx : ∀ u : Ξ, ((ψ u : K))⁻¹ ∈ z.A := fun u => w740560 u.1 u.2 _ (ψ u).2
    rw [← v511997 z, ← hP₁ ψ, w921950 z _ _ hx (hS ψ)]
    refine Finset.sum_congr rfl fun d _ => congrArg _ (Finset.prod_congr rfl fun u _ => ?_)
    rw [v122144 z (hY u.1 u.2 _ (ψ u).2) (hx u) (w960875 (ψ u).2)]
  refine ⟨fun w ν hν w789863 => ?_, fun O w799368 => ?_⟩
  ·
    set T : ℝ := (M + 1) * ν with hT
    have w857782 : 1 ≤ T := by
      rw [hT]; nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    obtain ⟨u, hu, w700477⟩ : ∃ u ∈ Ξ, ∀ y ∈ Y u, w (z.val y) ≤ T := by
      by_contra w713276
      simp only [not_exists, not_and, not_forall, not_le] at w713276
      have hch : ∀ u : Ξ, ∃ y ∈ Y u.1, T < w (z.val y) := fun u => by
        obtain ⟨y, hy, h⟩ := w713276 u.1 u.2
        exact ⟨y, hy, h⟩
      choose f hf w860469 using hch
      let ψ : ∀ u : Ξ, {y // y ∈ Y u.1} := fun u => ⟨f u, hf u⟩
      have w220495 : ∀ d ∈ (P ψ).support,
          w (z.val (algebraMap k K ((P ψ).coeff d)) * ∏ u, (z.val (ψ u))⁻¹ ^ d u) ≤ ν * T⁻¹ := by
        intro d hd
        rw [map_mul, map_prod]
        refine mul_le_mul (w789863 _ (w639332 ψ d hd)) ?_ (Finset.prod_nonneg fun u _ => w.nonneg _) (by linarith)
        simp_rw [map_pow, map_inv₀]
        refine w779922 _ d (w579870 ψ d hd) (inv_le_one_of_one_le₀ w857782) (fun u => inv_nonneg.2 (w.nonneg _))
          fun u => inv_anti₀ (by linarith) (w860469 u).le
      have hcard := Finset.le_sup (f := fun ψ => (P ψ).support.card) (Finset.mem_univ ψ)
      have h1 : (1 : ℝ) ≤ (P ψ).support.card * (ν * T⁻¹) := by
        calc (1 : ℝ) = w 1 := (map_one w).symm
          _ = w (∑ d ∈ (P ψ).support, _) := by rw [← w759487 ψ]
          _ ≤ ∑ d ∈ (P ψ).support, w _ := w.sum_le _ _
          _ ≤ ∑ d ∈ (P ψ).support, ν * T⁻¹ := Finset.sum_le_sum w220495
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have w250827 : ν * T⁻¹ = ((M : ℝ) + 1)⁻¹ := by
        rw [hT]; field_simp
      rw [w250827] at h1
      have hM : ((P ψ).support.card : ℝ) ≤ M := by exact_mod_cast hcard
      have : ((P ψ).support.card : ℝ) * ((M : ℝ) + 1)⁻¹ < 1 := by
        rw [← div_eq_mul_inv, div_lt_one (by positivity)]; linarith
      linarith
    refine ⟨u.1, Finset.mem_image_of_mem _ hu, fun a => ?_⟩
    have hu0 : u.1 ≠ 0 := u.2.1
    have w327823 : D u.1 ≠ 0 := u.2.2
    have hN : T ^ 2 ≤ ((((M + 1) ^ 2 + 2 : ℕ) : ℝ)) * ν ^ ((M + 1) ^ 2 + 2) := by
      rw [hT, mul_pow]
      have h1 : ((M : ℝ) + 1) ^ 2 ≤ (((M + 1) ^ 2 + 2 : ℕ) : ℝ) := by push_cast; linarith
      have h2 : ν ^ 2 ≤ ν ^ ((M + 1) ^ 2 + 2) := pow_le_pow_right₀ hν (by omega)
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    by_cases ha : s a = 0
    · rw [ha, v767216, map_zero]
      exact mul_nonneg (by positivity) (w.nonneg _)
    have w365541 : s a / D u.1 ∈ Y u := w903560 (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))) (div_ne_zero ha w327823)
    have w325884 : u.1 ∈ Y u := w903560 (Or.inl rfl) hu0
    have heq : s a = s a / D u.1 * (D u.1 / u.1) * u.1 := by field_simp
    rw [heq, v939105 z (mul_mem (hY u hu _ w365541) (w575570 u hu)) (hY u hu _ w325884),
      v939105 z (hY u hu _ w365541) (w575570 u hu), map_mul, map_mul]
    have hA := w700477 _ w365541
    have hC := w700477 _ w325884
    calc w (z.val (s a / D u.1)) * w (z.val (D u.1 / u.1)) * w (z.val u.1)
        ≤ T * w (z.val (D u.1 / u.1)) * T :=
          mul_le_mul (mul_le_mul_of_nonneg_right hA (w.nonneg _)) hC (w.nonneg _)
            (mul_nonneg (by linarith) (w.nonneg _))
      _ = T ^ 2 * w (z.val (D u.1 / u.1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hN (w.nonneg _)
  ·
    obtain ⟨u, hu, w700477⟩ : ∃ u ∈ Ξ, ∀ y ∈ Y u, z.val y ∈ O := by
      by_contra w713276
      simp only [not_exists, not_and, not_forall] at w713276
      have hch : ∀ u : Ξ, ∃ y ∈ Y u.1, z.val y ∉ O := fun u => by
        obtain ⟨y, hy, h⟩ := w713276 u.1 u.2
        exact ⟨y, hy, h⟩
      choose f hf w439759 using hch
      let ψ : ∀ u : Ξ, {y // y ∈ Y u.1} := fun u => ⟨f u, hf u⟩
      have w740289 : ∀ u : Ξ, O.valuation (z.val (ψ u))⁻¹ < 1 := by
        intro u
        have hle : O.valuation (z.val (ψ u))⁻¹ ≤ 1 :=
          (O.valuation_le_one_iff _).2 ((O.mem_or_inv_mem _).resolve_left (w439759 u))
        refine lt_of_le_of_ne hle fun h1 => w439759 u ((O.valuation_le_one_iff _).1 ?_)
        rw [map_inv₀, inv_eq_one] at h1
        exact h1.le
      have hlt : O.valuation (1 : F) < 1 := by
        rw [w759487 ψ]
        refine Valuation.map_sum_lt _ one_ne_zero fun d hd => ?_
        rw [map_mul, map_prod]
        simp_rw [map_pow]
        exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (w799368 _ (w639332 ψ d hd)))).trans_lt
          (w443402 _ d (w579870 ψ d hd) w740289)
      exact (map_one O.valuation ▸ hlt).false
    have hu0 : u.1 ≠ 0 := u.2.1
    have w327823 : D u.1 ≠ 0 := u.2.2
    refine ⟨u.1, Finset.mem_image_of_mem _ hu, ?_, fun a => ?_, fun a b => ?_⟩
    · have w325884 : u.1 ∈ Y u := w903560 (Or.inl rfl) hu0
      have w562687 : u.1⁻¹ ∈ Y u := w903560 (Or.inr (Or.inl rfl)) (inv_ne_zero hu0)
      have h1 := (O.valuation_le_one_iff _).2 (w700477 _ w325884)
      have h2 := (O.valuation_le_one_iff _).2 (w700477 _ w562687)
      have w728137 : O.valuation (z.val u.1) * O.valuation (z.val u.1⁻¹) = 1 := by
        rw [← map_mul, ← v939105 z (hY u hu _ w325884) (hY u hu _ w562687), mul_inv_cancel₀ hu0, v511997, map_one]
      refine le_antisymm h1 ?_
      calc (1 : _) = _ := w728137.symm
        _ ≤ O.valuation (z.val u.1) := mul_le_of_le_one_right' h2
    · by_cases h0 : s a / D u.1 = 0
      · rw [h0, v767216]; exact O.zero_mem
      exact w700477 _ (w903560 (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))) h0)
    · by_cases h0 : (s a * D (s b) - s b * D (s a)) / D u.1 ^ 3 = 0
      · rw [h0, v767216]; exact O.zero_mem
      exact w700477 _ (w903560 (Or.inr (Or.inr (Or.inr ⟨a, b, rfl⟩))) h0)

end w439130.w843312
