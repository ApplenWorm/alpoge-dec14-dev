module

public import P.M45441
import P.M35098

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace v746865
variable {A : v746865} {k : ℕ}
theorem w797744 (E : w904492.v999155 A.M k) (h : ∀ v, A.w152852 (E.z v)) (e : ℕ) : A.v968609 (E.w915440 e) :=
  (E.w686196 (fun v => (h v).2) e e).2
theorem w696187 (E : w904492.v999155 A.M k) (h : ∀ v, A.w152852 (E.z v)) {p : ℚ × ℚ} (hp : p ≠ 0) :
    A.w152852 ((E.h A.mass).v892529 p) := by
  refine ⟨(E.w677824.image (·.v892529 p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [E.w567093, E.w515711 _ hp]
  exact w807091 _ (E.w686196 (fun v => (h v).2) _ _).1
theorem w893040 (E : w904492.v999155 A.M k) (h : ∀ v, A.w152852 (E.z v)) (p : ℚ × ℚ) : A.w152852 (E.v892529 p) := by
  by_cases hp : E.w932892 p
  · exact E.w775319 hp ▸ w696187 E h hp.1
  · rw [w904492.v999155.v892529, dite_eq_right hp]
    exact w152852.v665726
theorem w494126.w492455 (E : w494126 A k) (P : Nat.Primes)
    (h : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ E.w858857 v 0 0 * E.w858857 w 0 1 - E.w858857 v 0 1 * E.w858857 w 0 0) :
    ∃ E', E.w540751 P E' := by
  refine ⟨⟨fun v => w837720 _ (E.w858857 v), fun v => ?_, fun v w hvw e => h hvw ?_, fun v => A.w420401 P (E.z v), E.R,
    fun v => w267651 P (E.int v)⟩, fun _ => rfl, fun _ => rfl, rfl⟩
  · rw [← Int.cast_det, E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (w637941 P)]
    push_cast
    exact sub_eq_zero.2 e
theorem w864523 (E : w494126 A k) (P : Nat.Primes) (E' : w904492.v999155 (A.res P).M k) (h : E.w540751 P E') (e : ℕ) :
    A.red P (E.w915440 e) ≤ E'.w915440 e := w982506.w864523 E h e
end v746865

namespace v622112
open v746865
variable {A : v746865} (d : v622112 A) (C : ℝ)

def w234850 : Prop := ∀ {k} (E : w494126 A k) (ν : v001272 A) (e : ℕ), 2 * E.w492462 ≤ e →
  ∑ v, -d.w664959 ν (E.z v) - C * e ^ 2 * Real.log (2 * E.H * e) ≤ d.w733565 ν (E.w915440 e)
def w755707 : Prop := ∀ {k} (E : w494126 A k) (e : ℕ), e ≤ 2 * E.w492462 + 1 → 1 ≤ E.w492462 →
  ∑ v, -d.D (E.z v) - C * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462) ≤ d.deg (E.w915440 e) ∧
  ∃ δ : Nat.Primes → ℝ, (∀ P, 0 ≤ δ P) ∧
    (∀ s : Finset Nat.Primes, ∑ P ∈ s, δ P * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462)) ∧
    ∀ P (E' : w904492.v999155 (A.res P).M k), E.w540751 P E' → w322504.w553964 (E'.w915440 e) - w322504.w553964 (E.w915440 e) ≤ δ P

private theorem w711980 {C C' : ℝ} (h : C ≤ C') (H m : ℕ) :
    C * m ^ 2 * Real.log (2 * H * m) ≤ C' * m ^ 2 * Real.log (2 * H * m) := by
  have log : 0 ≤ Real.log (2 * H * m) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * m)
  gcongr

theorem w154510 : ∀ᶠ C in atTop, d.w234850 C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E ν e he
  linarith [w982506.w833699 E d ν he, w711980 hC E.H e]

private theorem w289911 {C : ℝ} (hC : 90 ≤ C) {k : ℕ} (E : w494126 A k) (hR : 1 ≤ E.w492462) {e : ℕ}
    (he : e ≤ 2 * E.w492462 + 1) (s : Finset Nat.Primes) :
    ∑ P ∈ s, A.w884184 P (w982506.v924429 E e) (w982506.v073241 E e) * Real.log P ≤
      ∑ v, d.D (E.z v) + C * E.w492462 ^ 2 * Real.log (2 * E.H * E.w492462) := by
  have law := w982506.w375583 E d hR he s
  rw [Finset.sum_neg_distrib] at law
  linarith [d.nonpos _ (w797744 E.tov999155 E.fin e), w711980 hC E.H E.w492462]

theorem w606018 : ∀ᶠ C in atTop, d.w755707 C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E e he hR
  refine ⟨?_, fun P => A.w884184 P (w982506.v924429 E e) (w982506.v073241 E e), fun _ => ENNReal.toReal_nonneg,
    d.w289911 hC E hR he, fun P E' h => w982506.w813951 E d h e⟩
  have law := w982506.w375583 E d hR he ∅
  rw [Finset.sum_empty, add_zero] at law
  linarith [w711980 hC E.H E.w492462]

theorem w493448 : ∀ᶠ C in atTop, d.w908431 C := by
  filter_upwards [eventually_ge_atTop 90] with C hC k E
  refine ⟨w982506.w336717 E, w982506.w810437 E, fun s => ?_, fun P E' h =>
    ⟨fun p p' hp hp' => w982506.w877675 E h hp hp', fun p hp => w982506.w284318 E h hp⟩⟩
  have w038678 := Finset.sum_le_sum fun P (_ : P ∈ s) =>
    mul_le_mul_of_nonneg_right (w982506.w099896 E d P) (Real.log_natCast_nonneg P)
  simp only [Finset.sum_mul] at w038678
  rw [Finset.sum_comm] at w038678
  refine w038678.trans ((Finset.sum_le_card_nsmul _ _ _ fun j hj => d.w289911 hC E ?_ ?_ s).trans_eq ?_)
  · have := Finset.mem_range.1 hj
    omega
  · have := Finset.mem_range.1 hj
    omega
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two]

end v622112
end w357961
