import P.M78262
import P.M51599
import P.M31256

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w903466 Finset

namespace w462640

variable {K : Type} [Field K] {M : w322504.{0} K} {k : ℕ}

theorem w964531 [Infinite K] (D D' : w904492.v999155 M k) (b : Fin k) (hg : ∀ a ≠ b, D.g a = D'.g a)
    (hz : ∀ a ≠ b, D.z a = D'.z a) {p : K × K} (hp : p ≠ 0) :
    dist (D.v565840.v892529 p) (D'.v565840.v892529 p) ≤ w225675 (D.z b) + w225675 (D'.z b) := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := b.pos; omega⟩
  let drop : w904492.v999155 M (j + 1) → w904492.v999155 M (j + 1) := fun E =>
    { E with z := Function.update E.z b 0, R := Function.update E.R b 0,
             int := fun a => by
               by_cases h : a = b
               · subst h; simpa using w936444.w253190
               · simpa [Function.update_of_ne h] using E.int a }
  let w433116 : w904492.v999155 M j :=
    { g := D.g ∘ b.succAbove, det := fun v => D.det _,
      w560302 := fun v w h => D.w560302 (b.succAbove_right_injective.ne h),
      z := D.z ∘ b.succAbove, R := D.R ∘ b.succAbove, int := fun v => D.int _ }
  have w305471 : ∀ E : w904492.v999155 M (j + 1), dist (E.v565840.v892529 p) ((drop E).v565840.v892529 p) ≤ w225675 (E.z b) := fun E => by
    refine (w904492.w477901 E (drop E) rfl p hp).trans_eq ?_
    rw [Finset.sum_eq_single b (fun a _ ha => by simp [drop, Function.update_of_ne ha]) (by simp)]
    simp [drop, w225675]
  have left : ∀ E : w904492.v999155 M (j + 1), (∀ a ≠ b, E.g a = D.g a) → (∀ a ≠ b, E.z a = D.z a) →
      (drop E).v565840.v892529 p = w433116.v565840.v892529 p := fun E hE w745764 => by
    have := w904492.w519466 w433116 (drop E) b.succAboveEmb 0
      (fun v => ⟨1, by simp [drop, w433116, hE _ (b.succAbove_ne v)]⟩)
      (fun v => by simp [drop, w433116, w745764 _ (b.succAbove_ne v)])
      (fun w hw => by
        obtain rfl : w = b := by simpa using hw
        simp [drop]) p 1 one_ne_zero
    simpa using this
  have e₁ := left D (fun _ _ => rfl) (fun _ _ => rfl)
  have e₂ := left D' (fun a ha => (hg a ha).symm) (fun a ha => (hz a ha).symm)
  have n₁ := w305471 D
  have n₂ := w305471 D'
  rw [e₁] at n₁
  rw [e₂] at n₂
  linarith [dist_triangle_right (D.v565840.v892529 p) (D'.v565840.v892529 p) (w433116.v565840.v892529 p)]


def v272779 {m' : ℕ} (σ : Fin k → Fin m') (a : Fin k) : ℕ := (finProdFinEquiv (a, σ a) : ℕ) + 1

theorem w224038 {m' : ℕ} (σ : Fin k → Fin m') : Function.Injective (v272779 σ) := fun _ _ h =>
  (Prod.mk.inj (finProdFinEquiv.injective (Fin.ext (Nat.succ_injective h)))).1

theorem w651890 {m' : ℕ} (σ : Fin k → Fin m') (a : Fin k) : 1 ≤ v272779 σ a ∧ v272779 σ a ≤ k * m' :=
  ⟨Nat.le_add_left 1 _, (finProdFinEquiv (a, σ a)).2⟩

theorem w940974 {m' : ℕ} (σ : Fin k → Fin m') (b : Fin k) (i : Fin m') :
    v272779 (Function.update σ b i) b = (finProdFinEquiv (b, i) : ℕ) + 1 := by
  simp [v272779]

theorem w471444 {m' : ℕ} (σ : Fin k → Fin m') {a b : Fin k} (h : a ≠ b) (i : Fin m') :
    v272779 (Function.update σ b i) a = v272779 σ a := by
  simp [v272779, Function.update_of_ne h]

variable [CharZero K]

def w480057 (z : ℕ → M.F) {R : ℕ} (hz : ∀ s, w904492.w327685 (z s) R) (x : Fin k → ℕ) (hx : Function.Injective x) :
    w904492.v999155 M k where
  g a := w837720 K !![1, -(x a : ℤ); 0, 1]
  det a := by simp [Matrix.det_fin_two]
  w560302 a b h := by simpa [w837720] using (hx.ne h).symm
  z a := z (x a)
  R _ := R
  int a := hz _

theorem w313494 (z : ℕ → M.F) {R : ℕ} (hz : ∀ s, w904492.w327685 (z s) R) (x : Fin k → ℕ)
    (hx : Function.Injective x) :
    (w480057 z hz x hx).v565840.w545985 (w480057 z hz x hx).v565840 ≤
      ∑ a, w530770 (z (x a)) ((w480057 z hz x hx).v565840.v892529 ((x a : K), 1)) := by
  rw [← w904492.v999155.w264937, w904492.v999155.w943908]
  have dg := w936444.w523666 (w480057 z hz x hx).v565840
  have w038678 : ∀ a, (w480057 z hz x hx).v565840.w625229 ((w480057 z hz x hx).g a) ((w480057 z hz x hx).z a)
      ((w480057 z hz x hx).R a) ≤ w530770 (z (x a)) ((w480057 z hz x hx).v565840.v892529 ((x a : K), 1)) := fun a => by
    have := (w904492.w072233 ((w480057 z hz x hx).det a) (w480057 z hz x hx).v565840 _ _
      ((w480057 z hz x hx).int a)).2
    have e : (-(w480057 z hz x hx).g a 0 1, (w480057 z hz x hx).g a 0 0) = ((x a : K), 1) := by
      simp [w480057, w837720]
    rwa [e] at this
  linarith [Finset.sum_le_sum fun a (_ : a ∈ univ) => w038678 a]

theorem w115276 {k G E r : ℝ} (hk : 0 < k) (h : G - k * E ≤ k * (2 * r ^ 2)) :
    r ^ 2 + k⁻¹ ^ 2 * G - 2 * k⁻¹ * E ≤ r ^ 2 - k⁻¹ ^ 2 * G + 4 * r ^ 2 * k⁻¹ := by
  have w836529 := mul_le_mul_of_nonneg_left h (sq_nonneg k⁻¹)
  have e₁ : k⁻¹ ^ 2 * (G - k * E) = k⁻¹ ^ 2 * G - k⁻¹ * E := by field_simp
  have e₂ : k⁻¹ ^ 2 * (k * (2 * r ^ 2)) = 2 * r ^ 2 * k⁻¹ := by field_simp
  linarith

end w462640

open w462640 in
theorem w907149 : w462640 := by
  intro K _ _ M k m' R z r hk hm hz hr
  classical
  have : NeZero m' := ⟨by omega⟩
  let D : (Fin k → Fin m') → w904492.v999155 M k := fun σ => w480057 z hz (v272779 σ) (w224038 σ)
  let h : (Fin k → Fin m') → ℕ → M.F := fun σ x => (D σ).v565840.v892529 ((x : K), 1)
  let G : (Fin k → Fin m') → ℝ := fun σ => (D σ).v565840.w545985 (D σ).v565840
  let f : Fin k → (Fin k → Fin m') → ℝ := fun b σ => w530770 (z (v272779 σ b)) (h σ (v272779 σ b))
  let q : (Fin k → Fin m') → Fin k → Fin m' → ℝ := fun σ b i =>
    w530770 (z (v272779 (Function.update σ b i) b)) (h σ (v272779 (Function.update σ b i) b))
  have w575353 : 0 ≤ r := hr 0 ▸ dist_nonneg
  have deg : ∀ σ, G σ ≤ ∑ b, f b σ := fun σ => w313494 z hz (v272779 σ) (w224038 σ)
  have move : ∀ σ b i, f b (Function.update σ b i) - q σ b i ≤ 2 * r ^ 2 := fun σ b i => by
    refine (w000746 _ _ _).trans ?_
    have w305471 : dist (h (Function.update σ b i) (v272779 (Function.update σ b i) b))
        (h σ (v272779 (Function.update σ b i) b)) ≤ r + r :=
      (w964531 (D (Function.update σ b i)) (D σ) b
        (fun a ha => by simp [D, w480057, w471444 σ ha])
        (fun a ha => by simp [D, w480057, w471444 σ ha]) (w936444.w420380 (K := K) _)).trans_eq
        (congrArg₂ (· + ·) (hr _) (hr _))
    rw [hr]
    nlinarith
  have avg : ∀ σ, (k : ℝ) * (𝔼 s : Fin (k * m'), w530770 (z (s + 1)) (h σ (s + 1))) = ∑ b, 𝔼 i, q σ b i := fun σ => by
    rw [← Fintype.expect_equiv finProdFinEquiv (fun p => w530770 (z (finProdFinEquiv p + 1)) (h σ (finProdFinEquiv p + 1)))
      _ (fun _ => rfl), ← univ_product_univ, expect_product]
    have := Fintype.card_mul_expect fun b : Fin k => 𝔼 i, q σ b i
    rw [Fintype.card_fin] at this
    rw [← this]
    simp only [q, w940974]
  have swap : 𝔼 σ, ∑ b, 𝔼 i, f b (Function.update σ b i) = 𝔼 σ, ∑ b, f b σ := by
    rw [expect_sum_comm, expect_sum_comm]
    exact sum_congr rfl fun b _ => w936444.w839927 (f b) b
  have bound : ∀ σ, ∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i ≤ k * (2 * r ^ 2) := fun σ => by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ _b : Fin k, 2 * r ^ 2 := sum_le_sum fun b _ => by
          rw [← expect_sub_distrib]
          exact expect_le univ_nonempty fun i _ => move σ b i
      _ = k * (2 * r ^ 2) := by simp
  have mean : 𝔼 σ, (G σ - k * 𝔼 s : Fin (k * m'), w530770 (z (s + 1)) (h σ (s + 1))) ≤ k * (2 * r ^ 2) := by
    have le : 𝔼 σ, (G σ - k * 𝔼 s : Fin (k * m'), w530770 (z (s + 1)) (h σ (s + 1))) ≤
        𝔼 σ, ((∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) +
          (∑ b, 𝔼 i, f b (Function.update σ b i) - ∑ b, 𝔼 i, q σ b i)) :=
      expect_le_expect fun σ _ => by rw [avg]; linarith [deg σ]
    have e : 𝔼 σ, (∑ b, f b σ - ∑ b, 𝔼 i, f b (Function.update σ b i)) = 0 := by
      rw [expect_sub_distrib, swap, sub_self]
    rw [expect_add_distrib, e, zero_add] at le
    exact le.trans (expect_le univ_nonempty fun σ _ => bound σ)
  obtain ⟨σ, -, hσ⟩ := exists_le_of_expect_le univ_nonempty mean
  refine ⟨v272779 σ, D σ, w651890 σ, fun a => rfl, fun a => rfl, fun a => rfl, ?_⟩
  have norm : ∀ x : ℕ, w225675 (h σ x) ^ 2 = G σ := fun x => ((D σ).v565840.w439138 (w936444.w420380 _)).symm
  have term : ∀ s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • h σ (s + 1)) ^ 2 =
      r ^ 2 + (k : ℝ)⁻¹ ^ 2 * G σ - 2 * (k : ℝ)⁻¹ * w530770 (z (s + 1)) (h σ (s + 1)) := fun s => by
    rw [v758105, w889675, w659468, hr, mul_pow, norm]
    push_cast
    ring
  have zero : w225675 ((k : ℝ≥0)⁻¹ • (D σ).v565840.v892529 (0, 1)) ^ 2 = (k : ℝ)⁻¹ ^ 2 * G σ := by
    rw [w889675, mul_pow, ← (D σ).v565840.w439138 (w936444.w420380 _)]
    push_cast
    rfl
  have : NeZero (k * m') := ⟨Nat.mul_ne_zero hk.ne' hm.ne'⟩
  change 𝔼 s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • h σ (s + 1)) ^ 2 ≤ _
  rw [expect_congr rfl fun s _ => term s, zero, expect_sub_distrib, expect_add_distrib, ← mul_expect,
    ← mul_expect, Fintype.expect_const, Fintype.expect_const, div_eq_mul_inv]
  exact w115276 (by exact_mod_cast hk) hσ

end w439130.E.w999802
