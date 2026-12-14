module
public import P.M88718

@[expose] public section

noncomputable section
namespace w439130.v648205.w626428
open MvPolynomial

namespace w146688

theorem mono {f : w260135} {S S' : Set (ℚ × ℚ)} (h : S ⊆ S') (hs : w731249 f S') : w731249 f S := by
  obtain ⟨H, δ, C, hH, hδ, hT⟩ := hs
  exact ⟨H, δ, C, hH, hδ, fun N hN T hTS => hT N hN T fun z hz =>
    ⟨h (hTS z hz).1, (hTS z hz).2.1, (hTS z hz).2.2⟩⟩

theorem v939105 (H H' : w260135) (z : ℤ × ℤ) : val (H * H') z = val H z * val H' z := by
  simp [val, ev]

theorem v005054 {f : w260135} {S S' : Set (ℚ × ℚ)} (hs : w731249 f S) (hs' : w731249 f S') :
    w731249 f (S ∪ S') := by
  classical
  obtain ⟨H, δ, C, hH, hδ, hT⟩ := hs
  obtain ⟨H', δ', C', w837062, w472162, hT'⟩ := hs'
  refine ⟨H * H', min δ δ', max C 0 + max C' 0, mul_ne_zero hH w837062, lt_min hδ w472162,
    fun N hN T hTS => ?_⟩
  let P : ℤ × ℤ → Prop := fun z => ((z.1 : ℚ), (z.2 : ℚ)) ∈ S
  have h₁ := hT N hN (T.filter P) fun z hz => by
    rw [Finset.mem_filter] at hz
    obtain ⟨-, h₂, h₃⟩ := hTS z hz.1
    rw [v939105] at h₂
    exact ⟨hz.2, left_ne_zero_of_mul h₂, h₃⟩
  have h₂ := hT' N hN (T.filter fun z => ¬ P z) fun z hz => by
    rw [Finset.mem_filter] at hz
    obtain ⟨h₁, h₂, h₃⟩ := hTS z hz.1
    rw [v939105] at h₂
    exact ⟨h₁.resolve_left hz.2, right_ne_zero_of_mul h₂, h₃⟩
  have hc := Finset.card_filter_add_card_filter_not (s := T) P
  have hN₀ : (0 : ℝ) ≤ N := by linarith
  have hp : N ^ (1 - δ) ≤ N ^ (1 - min δ δ') :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith [min_le_left δ δ'])
  have hp' : N ^ (1 - δ') ≤ N ^ (1 - min δ δ') :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith [min_le_right δ δ'])
  calc (T.card : ℝ) = ((T.filter P).card : ℝ) + ((T.filter fun z => ¬ P z).card : ℝ) := by
        rw [← hc]; push_cast; ring
    _ ≤ C * N ^ (1 - δ) + C' * N ^ (1 - δ') := add_le_add h₁ h₂
    _ ≤ max C 0 * N ^ (1 - min δ δ') + max C' 0 * N ^ (1 - min δ δ') := by
        apply add_le_add
        · exact (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hN₀ _)).trans
            (mul_le_mul_of_nonneg_left hp (le_max_right C 0))
        · exact (mul_le_mul_of_nonneg_right (le_max_left C' 0) (Real.rpow_nonneg hN₀ _)).trans
            (mul_le_mul_of_nonneg_left hp' (le_max_right C' 0))
    _ = (max C 0 + max C' 0) * N ^ (1 - min δ δ') := by ring

theorem w532323 {f H : w260135} {S : Set (ℚ × ℚ)} (hH : H ≠ 0)
    (h : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → val H z = 0) : w731249 f S := by
  refine ⟨H, 1, 0, hH, one_pos, fun N _ T hT => ?_⟩
  have : T = ∅ := Finset.eq_empty_of_forall_notMem fun z hz => (hT z hz).2.1 (h z (hT z hz).1)
  simp [this]

def w900191 (i : Fin 2) (A : ℚ) : w260135 := ∏ n ∈ Finset.Icc (-⌈A⌉) ⌈A⌉, (X i - C (n : ℚ))

theorem w137950 (i : Fin 2) (A : ℚ) : w900191 i A ≠ 0 := by
  rw [w900191, Finset.prod_ne_zero_iff]
  intro n _ h
  have := congrArg (eval fun _ => (n : ℚ) + 1) h
  simp at this

theorem w444622 {i : Fin 2} {A : ℚ} {x : Fin 2 → ℚ} {n : ℤ} (hx : x i = n)
    (hn : |(n : ℚ)| ≤ A) :
    eval x (w900191 i A) = 0 := by
  rw [w900191, map_prod]
  refine Finset.prod_eq_zero (i := n) ?_ (by simp [hx])
  have h₁ : (n : ℚ) ≤ (⌈A⌉ : ℤ) := (le_abs_self _).trans (hn.trans (Int.le_ceil A))
  have h₂ : (-n : ℚ) ≤ (⌈A⌉ : ℤ) := (neg_le_abs _).trans (hn.trans (Int.le_ceil A))
  have h₁' : n ≤ ⌈A⌉ := by exact_mod_cast h₁
  have h₂' : -n ≤ ⌈A⌉ := by exact_mod_cast h₂
  rw [Finset.mem_Icc]
  constructor <;> omega

end w146688

open w146688 in
theorem w956456 : w415724 := fun f =>
  ⟨fun _ _ h hs => mono h hs, fun _ _ hs hs' => v005054 hs hs', fun A =>
    ⟨w532323 (w137950 0 A) fun z hz => w444622 (by simp) hz,
      w532323 (w137950 1 A) fun z hz => w444622 (by simp) hz⟩⟩

end w439130.v648205.w626428
