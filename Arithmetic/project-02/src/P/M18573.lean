import P.M51156
import P.M83746

noncomputable section
namespace w439130.w777336
open w351061 NumberField MvPolynomial w439130.V w439130.V.w618655 w439130.V.w121505 w439130.w056610 w439130.w534333
open w439130.w056610.w637777 (w968506)

private theorem w552000 {E : Type} [Field E] [NumberField E] (x : E) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem w957310 {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) (hG : v074912.w353828 G) : v074912.w353828 G' := by
  intro E g x y hx hy
  obtain ⟨h1, h2, h3, h4, h5, w911673⟩ := hG E g x y hx hy
  exact ⟨w968506 (h g) h1, w968506 (h g) h2, w968506 (h g) h3, w968506 (h g) h4,
    fun i => w968506 (h g) (h5 i), fun m hm => w968506 (h g) (w911673 m hm)⟩

private theorem w878669 {a : ℕ} {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) {K : Type} [Field K] [CharZero K] {n : ℕ}
    {z : Fin n → K} (hG : w945843 a G z) : w945843 a G' z where
  quot := by
    intro g ι _ w x h1 h2 h3
    exact w968506 (h g) (hG.quot g ι w x h1 h2 h3)
  base := by
    intro g ι _ y x h1 h2 h3 h4
    exact w968506 (h g) (hG.base g ι y x h1 h2 h3 h4)
  det := by
    intro g M hM
    exact w968506 (h g) (hG.det g M hM)
  deriv := by
    intro g D x h1 h2
    exact w968506 (h g) (hG.deriv g D x h1 h2)

private theorem w198277 {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) (hG : w805659.w210951 G) :
    w805659.w210951 G' := by
  intro g F τ _ _ _ w x R hR hk hx
  refine (hG g F τ w x R hR hk hx).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h g) ?_)
  exact add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => w552000 (w l))

private theorem w995893 {G G' : ℕ → ℕ} (h : ∀ g, G g ≤ G' g) (hG : w332159 G) : w332159 G' := by
  intro g F ι _ _ _ w x hx
  refine (hG g F ι w x hx).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h g) ?_)
  exact add_nonneg zero_le_one (Finset.sum_nonneg fun l _ => w552000 (w l))

private theorem w104065 (a : ℕ) : Monotone (w127987 a) := fun b b' h => by
  unfold w127987
  exact Nat.pow_le_pow_left (by omega) _

private theorem w552060 (a b : ℕ) {k : ℕ} (hk : k ≤ 2 ^ (10 ^ 5 * (a + 1))) : (b + 2) ^ k ≤ w127987 a b := by
  unfold w127987
  exact Nat.pow_le_pow_right (by omega) hk

private theorem w089393 (a : ℕ) {m : ℕ} (hm : m ≤ 100 * (a + 1)) : 2 ^ m ≤ 2 ^ (10 ^ 5 * (a + 1)) :=
  Nat.pow_le_pow_right (by norm_num) (hm.trans (Nat.mul_le_mul_right _ (by norm_num)))

private theorem w450060 (a b : ℕ) : b ≤ w127987 a b :=
  (Nat.le_add_right b 2).trans (by simpa using w552060 a b (k := 1) Nat.one_le_two_pow)

private theorem w006214 (a : ℕ) {i : ℕ} (hi : 0 < i) (b : ℕ) : w127987 a b ≤ (w127987 a)^[i] b := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  exact Function.id_le_iterate_of_id_le (fun x => w450060 a x) j (w127987 a b)

private theorem w635568 (a b : ℕ) : (a + b + 2) ^ 4 ≤ w127987 a b := by
  have e0 : a + b + 2 ≤ (a + 1) * (b + 2) := by nlinarith
  have e1 : (a + 1) * (b + 2) ≤ 2 ^ a * (b + 2) := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
  have e2 : 2 ^ a * (b + 2) ≤ (b + 2) ^ (a + 1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) a)
  have w694113 : (a + 1) * 4 ≤ 2 ^ (10 ^ 5 * (a + 1)) := by
    have f1 : (a + 1) * 4 ≤ 2 ^ (a + 1) * 4 := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    have f2 : 2 ^ (a + 1) * 4 = 2 ^ (a + 3) := by ring
    exact f1.trans (f2.le.trans (w089393 a (by omega)))
  calc (a + b + 2) ^ 4 ≤ ((b + 2) ^ (a + 1)) ^ 4 := Nat.pow_le_pow_left (e0.trans (e1.trans e2)) 4
    _ = (b + 2) ^ ((a + 1) * 4) := by rw [← pow_mul]
    _ ≤ w127987 a b := w552060 a b w694113

private theorem w579763 (a b : ℕ) : (b + 2) ^ 200 ≤ w127987 a b :=
  w552060 a b ((by norm_num : 200 ≤ 2 ^ 8).trans (w089393 a (by omega)))

private theorem w388970 (hF : v817492.w575420) (a b : ℕ) : (v817492.w522146 0)^[9] b ≤ w127987 a b := by
  have h := (hF 0).2.1 9 b
  rw [Nat.zero_add, Nat.zero_add] at h
  refine h.trans (w552060 a b ?_)
  calc 11 ^ (2 * 9) ≤ (2 ^ 4) ^ (2 * 9) := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (4 * (2 * 9)) := by rw [← pow_mul]
    _ ≤ 2 ^ (10 ^ 5 * (a + 1)) := w089393 a (by omega)

theorem w654775 : w777336.w655598 := by
  intro hF w571516 w932139 hR hQ a i hi
  have hle := w006214 a hi
  refine ⟨(w104065 a).iterate i, fun b => (w635568 a b).trans (hle b),
    w957310 (fun g => (w579763 a g).trans (hle g)) w571516, ?_,
    w198277 (fun g => (w388970 hF a g).trans (hle g)) hR,
    w995893 (fun g => (w388970 hF a g).trans (hle g)) hQ⟩
  intro K _ _ n z hz hn
  exact w878669 hle (w932139 a K n z hz hn)

end w439130.w777336
