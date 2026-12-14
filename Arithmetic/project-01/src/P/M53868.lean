import P.M98206
import P.M01202
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M11823
import P.M76893
import P.M29070
import P.M65448
import P.M29784
import P.M57335

set_option linter.unusedSectionVars false
open Module Matrix w242173.K w123946 w217432
noncomputable section
namespace w357067.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : w811617 n → k} {a a' b b' : w811617 n}
open w123946.w136695

theorem w100966 (E : ℚ → k) {β : w811617 n} (h : 4 • β ∈ w829584 n) : ∃ (i : w529675 n 4) (t : ℚ),
    ∀ θ, w702885 2 E θ → ∀ A, T E θ A β = E t * T E θ A (w837989 i) := by
  obtain ⟨z, hz⟩ := w230604.1 h
  obtain ⟨i, hl, -⟩ := w924620 four_ne_zero hz
  obtain ⟨l, rfl⟩ : ∃ l, β = w837989 i + l := ⟨β - w837989 i, by abel⟩
  rw [add_sub_cancel_left] at hl
  refine ⟨i, l.1 ⬝ᵥ l.2 + w419095 (w837989 i) l, fun θ h A => ?_⟩
  rw [T, T, ← add_assoc, h.w443008 _ l hl, ← mul_assoc, ← mul_assoc, ← h.add, ← h.add]
  simp only [w584172, map_add, LinearMap.add_apply, w403633 l A]
  congr 2
  ring

theorem w901265 {β : w811617 n} (h : 2 • β ∈ w829584 n) : 4 • β ∈ w829584 n := w681868 h

theorem w760301 (h : w702885 2 E θ) (h' : w702885 2 E θ') {c : k} (p : w972854 4 E θ a = c • w972854 4 E θ' a')
    {β : w811617 n} (m : 4 • β ∈ w829584 n) : T E θ (4 • a) β = c * T E θ' (4 • a') β := by
  obtain ⟨i, t, e⟩ := w100966 E m
  rw [e θ h, e θ' h', show T E θ (4 • a) (w837989 i) = c * T E θ' (4 • a') (w837989 i) from congrFun p i]
  ring

theorem w900591 (d : w157196 a) (d' : w157196 b) : w157196 (a + b) ∧ w157196 (a - b) ∧ w157196 (4 • a) := by
  obtain ⟨i, p⟩ := d
  obtain ⟨j, q⟩ := d'
  have p' : 2 ^ (i + j) • a ∈ w829584 n := by rw [add_comm, pow_add, mul_smul]; exact nsmul_mem p _
  have q' : 2 ^ (i + j) • b ∈ w829584 n := by rw [pow_add, mul_smul]; exact nsmul_mem q _
  exact ⟨⟨_, by rw [smul_add]; exact add_mem p' q'⟩, ⟨_, by rw [smul_sub]; exact sub_mem p' q'⟩,
    i, by rw [smul_comm]; exact nsmul_mem p 4⟩

theorem w373770 (h : w702885 2 E θ) (s : w467740 θ) (d : w157196 a) : ∃ i, w972854 4 E θ a i ≠ 0 := by
  obtain ⟨b, b₁, b₂⟩ := s _ (w900591 d d).2.2
  obtain ⟨i, t, e⟩ := w100966 E (w901265 b₁)
  exact ⟨i, right_ne_zero_of_mul ((e θ h (4 • a)).symm.trans_ne (mul_ne_zero (w506093 h _) b₂))⟩

theorem w404077 (E : ℚ → k) (β : Fin 4 → w811617 n) (h₁ : ∀ j, 4 • β j ∈ w829584 n) (h₂ : 2 • ∑ j, β j ∈ w829584 n) :
    ∃ (κ : w529675 n 2 → k) (ι : w529675 n 2 → Fin 4 → w529675 n 4), ∀ θ, w392597 E θ → ∀ (A : Fin 4 → w811617 n) (B : w811617 n),
      ∑ j, A j = 2 • B → 2 ^ Fintype.card n * ∏ j, T E θ (A j) (β j) =
        ∑ b, κ b * ∏ j, T E θ (A j - B) (w837989 (ι b j)) := by
  obtain ⟨δ, hδ⟩ : ∃ δ, ∑ j, β j = 2 • δ := ⟨(2 : ℚ)⁻¹ • ∑ j, β j, by module⟩
  choose ι u hu using fun (b : w529675 n 2) j => w100966 E (β := β j - δ + w837989 b) (by
    rw [smul_add, smul_sub]
    exact add_mem (sub_mem (h₁ j) (by rwa [show 4 • δ = 2 • 2 • δ by module, ← hδ]))
      (w901265 (w454351 two_ne_zero b)))
  refine ⟨fun b => E (-w419095 (w837989 b) (2 • δ)) * ∏ j, E (u b j), ι, fun θ R A B hA => ?_⟩
  have h := R.w178655
  have s1 : ∀ (A : Fin 4 → w811617 n) B, ∑ j, A j = 2 • B → ∑ j, (A j - B) = -(2 • B) := fun A B h => by
    rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    module
  have s2 : ∑ j, (A j - B + (β j - δ)) = -(2 • (B + δ)) := by
    rw [Finset.sum_add_distrib, s1 A B hA, s1 β δ hδ]
    module
  have e1 := R.w833144 fun i => A i - B + (β i - δ)
  rw [s2] at e1
  have e2 : ∀ j, A j - B + (β j - δ) - (2 : ℚ)⁻¹ • -(2 • (B + δ)) = A j + β j := fun j => by module
  simp only [e2] at e1
  simp only [T, Finset.prod_mul_distrib]
  rw [mul_left_comm, e1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have w694113 := Finset.prod_congr (rfl : (Finset.univ : Finset (Fin 4)) = _)
    fun j _ => hu b j θ h (A j - B)
  simp only [T, Finset.prod_mul_distrib, ← add_assoc] at w694113
  simp only [← add_assoc, add_sub_assoc'] at w694113 ⊢
  rw [mul_assoc _ (∏ j, E (u b j)), ← w694113]
  have w033666 : ∑ j, w419095 (β j) (A j) + w419095 (w837989 b) (-(2 • (B + δ))) =
      -w419095 (w837989 b) (2 • δ) + ∑ j, w419095 (β j - δ + w837989 b) (A j - B) := by
    simp only [w584172, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← map_sum, ← LinearMap.sum_apply, hA, hδ,
      map_neg, map_nsmul, LinearMap.smul_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [w883577 h, w883577 h, ← mul_assoc, ← h.add, w033666, h.add]
  ring

variable (h : w392597 E θ) (h' : w392597 E θ') (t : (2 : k) ≠ 0) (s : w467740 θ) (s' : w467740 θ') (o : w682678 E θ θ' 0 0)
include h h'

theorem w682678.v480196 (p : w682678 E θ θ' a a') : w682678 E θ θ' (-a) (-a') := by
  obtain ⟨c, c₀, p⟩ := p
  refine ⟨c, c₀, funext fun i => ?_⟩
  change T E θ (4 • -a) (w837989 i) = c * T E θ' (4 • -a') (w837989 i)
  rw [smul_neg, smul_neg, ← neg_neg (w837989 i), w651700 h.w178655, w651700 h'.w178655]
  exact w760301 h.w178655 h'.w178655 p (smul_neg 4 (w837989 i) ▸ neg_mem (w454351 four_ne_zero i))

theorem w682678.w443008 (p : w682678 E θ θ' a a') (l : b - a ∈ w829584 n) (l' : b' - a' ∈ w829584 n) : w682678 E θ θ' b b' := by
  obtain ⟨c, c₀, p⟩ := p
  have e := w305243 h.w178655 a l
  have e' := w305243 h'.w178655 a' l'
  rw [add_sub_cancel] at e e'
  exact ⟨_, mul_ne_zero (mul_ne_zero (w506093 h.w178655 _) c₀) (inv_ne_zero (w506093 h.w178655 _)), by
    rw [e, e', p, smul_smul, smul_smul]
    exact congrArg (· • _) (inv_mul_cancel_right₀ (w506093 h.w178655 _) _).symm⟩

include t s s' o

theorem w682678.add (d : w157196 a) (d' : w157196 b) (p : w682678 E θ θ' a a') (q : w682678 E θ θ' b b') :
    w682678 E θ θ' (a + b) (a' + b') := by
  obtain ⟨c₁, n₁, p₁⟩ := p.v480196 h h'
  obtain ⟨c₂, n₂, p₂⟩ := q.v480196 h h'
  obtain ⟨c₃, n₃, p₃⟩ := q
  obtain ⟨c₀, n₀, p₀⟩ := o
  obtain ⟨j, hj⟩ := w373770 h.w178655 s (w900591 d d').2.1
  obtain ⟨i₀, hi⟩ := w373770 h.w178655 s (w900591 d d').1
  have m := fun i : w529675 n 4 => w454351 four_ne_zero i
  have key : ∀ i, w972854 4 E θ (a + b) i * (c₀ ^ 2 * w972854 4 E θ (a - b) j) =
      c₃ * c₂ * c₁ ^ 2 * w972854 4 E θ' (a' - b') j * w972854 4 E θ' (a' + b') i := fun i => by
    obtain ⟨x, x₁, x₂⟩ := s 0 ⟨0, by simp⟩
    have w650875 : 4 • -(w837989 i + w837989 j) ∈ w829584 n := by
      rw [smul_neg, smul_add]; exact neg_mem (add_mem (m i) (m j))
    obtain ⟨y, y₁, y₂⟩ := s (-(w837989 i + w837989 j)) ⟨2, w650875⟩
    rw [zero_add] at x₂
    have my : 4 • (-(w837989 i + w837989 j) + y) ∈ w829584 n := smul_add 4 _ y ▸ add_mem w650875 (w901265 y₁)
    obtain ⟨κ, ι, H⟩ := w404077 E ![w837989 i, w837989 j, -(w837989 i + w837989 j) + y, x]
      (by
        intro l
        fin_cases l
        exacts [m i, m j, my, w901265 x₁])
      (by
        convert add_mem x₁ y₁ using 1
        simp only [Fin.sum_univ_four, cons_val]
        module)
    have R : ∀ θ, w392597 E θ → ∀ a b : w811617 n, 2 ^ Fintype.card n * (w972854 4 E θ (a + b) i *
        w972854 4 E θ (a - b) j * T E θ (4 • 0) (-(w837989 i + w837989 j) + y) * T E θ (4 • 0) x) =
        ∑ l, κ l * (w972854 4 E θ b (ι l 0) * w972854 4 E θ (-b) (ι l 1) * w972854 4 E θ (-a) (ι l 2) *
          w972854 4 E θ (-a) (ι l 3)) := fun θ h a b => by
      have := H θ h ![4 • (a + b), 4 • (a - b), 4 • 0, 4 • 0] (4 • a) (by
        simp only [Fin.sum_univ_four, cons_val]
        module)
      simp only [Fin.prod_univ_four, cons_val, show 4 • (a + b) - 4 • a = 4 • b by module,
        show 4 • (a - b) - 4 • a = 4 • -b by module,
        show 4 • (0 : w811617 n) - 4 • a = 4 • -a by module] at this
      exact this
    have e := R θ h a b
    have e' := R θ' h' a' b'
    have z₁ := w760301 h.w178655 h'.w178655 p₀ my
    have z₂ := w760301 h.w178655 h'.w178655 p₀ (w901265 x₁)
    have w₁ : T E θ' (4 • 0) (-(w837989 i + w837989 j) + y) ≠ 0 :=
      right_ne_zero_of_mul (z₁.symm.trans_ne (by rwa [smul_zero, v105993 h.w178655]))
    have w₂ : T E θ' (4 • 0) x ≠ 0 :=
      right_ne_zero_of_mul (z₂.symm.trans_ne (by rwa [smul_zero, v105993 h.w178655]))
    rw [z₁, z₂, p₁, p₂, p₃] at e
    have e₂ := congrArg (c₃ * c₂ * c₁ ^ 2 * ·) e'
    simp only [Finset.mul_sum] at e₂
    have e₃ := e.trans ((Finset.sum_congr rfl fun l _ => by
      simp only [Pi.smul_apply, smul_eq_mul]; ring).trans e₂.symm)
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (Fintype.card n) t) (mul_ne_zero w₁ w₂)) ?_
    linear_combination e₃
  have w := mul_ne_zero (pow_ne_zero 2 n₀) hj
  refine ⟨c₃ * c₂ * c₁ ^ 2 * w972854 4 E θ' (a' - b') j / (c₀ ^ 2 * w972854 4 E θ (a - b) j),
    div_ne_zero (left_ne_zero_of_mul ((key i₀).symm.trans_ne (mul_ne_zero hi w))) w,
    funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← key, mul_div_cancel_right₀ _ w]

end w357067.K

end
