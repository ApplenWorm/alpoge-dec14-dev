import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M11823
import P.M76893
import P.M29070
import P.M65448
import P.M24750
import P.M09020

set_option linter.unusedSectionVars false
open Matrix w242173.K w123946 w892023 w217432 w123946.w136695 Polynomial
noncomputable section
namespace w357067.K.w997872

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type}

theorem w742244 [NormedField k] [IsUltrametricDist k] {E : ℚ → k} {θ : w811617 n → k} (h : w392597 E θ) (t : ‖(2 : k)‖ = 1)
    (u : ∀ s, ‖E s‖ = 1) (le : ∀ a, ‖θ a‖ ≤ 1) (s : ∀ a, w157196 a → ∃ b, 2 • b ∈ w829584 n ∧ ‖θ (a + b)‖ = 1)
    (ne : ∀ a, ∃ b : w529675 n 4, θ (a + w837989 b) ≠ 0) (a : w811617 n) : ∃ b : w529675 n 4, ‖θ (a + w837989 b)‖ = 1 := by
  choose ν hν using fun A => Finite.exists_max fun i : w529675 n 4 => ‖θ (A + w837989 i)‖
  have w382937 (A β) (m : 4 • β ∈ w829584 n) : ‖θ (A + β)‖ ≤ ‖θ (A + w837989 (ν A))‖ := by
    obtain ⟨i, w, e⟩ := w100966 E m
    simpa [T, u] using (congrArg norm (e θ h.w178655 A)).trans_le (by simpa [T, u] using hν A i)
  have m := fun i : w529675 n 4 => w454351 four_ne_zero i
  have up {A A'} (l : A - A' ∈ w829584 n) : ‖θ (A + w837989 (ν A))‖ ≤ ‖θ (A' + w837989 (ν A'))‖ := by
    convert w382937 A' (A - A' + w837989 (ν A)) (smul_add 4 (A - A') _ ▸ add_mem (nsmul_mem l 4) (m _)) using 3
    abel
  obtain ⟨N, z, o⟩ := w974038 a
  have := NeZero.mk z
  obtain ⟨c, hc⟩ := Finite.exists_min fun c : w529675 n N => ‖θ (w837989 c + w837989 (ν (w837989 c)))‖
  have lo (A) (o : N • A ∈ w829584 n) : ‖θ (w837989 c + w837989 (ν (w837989 c)))‖ ≤ ‖θ (A + w837989 (ν A))‖ :=
    (w938414.w831976 z o).elim fun b l => (hc b).trans (up (neg_sub A _ ▸ neg_mem l))
  refine ⟨ν a, (le _).antisymm (le_trans ?_ (lo a o))⟩
  have l := lo (2 • w837989 c) (smul_comm N 2 (w837989 c) ▸ nsmul_mem (w454351 z c) 2)
  generalize w837989 c = B at l ⊢
  obtain ⟨x, x₁, x₂⟩ := s 0 ⟨0, by simp⟩
  obtain ⟨y, y₁, y₂⟩ := s (-w837989 (ν (2 • B))) (w157196.v480196 ⟨2, m _⟩)
  have m₁ := m (ν (2 • B))
  generalize w837989 (ν (2 • B)) = β at l y₂ m₁
  obtain ⟨δ, rfl⟩ : ∃ δ, y = 2 • δ := ⟨(2 : ℚ)⁻¹ • y, by module⟩
  replace y₁ : 4 • δ ∈ w829584 n := by rwa [smul_smul] at y₁
  have e := congrArg norm (h.w833144 ![B + (β - δ - x), -(B + (β - δ + x)), -(B + δ), -(B + δ)])
  rw [show ∑ j, ![B + (β - δ - x), -(B + (β - δ + x)), -(B + δ), -(B + δ)] j = (2 : ℚ) • -(B + δ + x) by
    simp only [Fin.sum_univ_four, cons_val]; module, inv_smul_smul₀ two_ne_zero] at e
  simp only [Fin.prod_univ_four, cons_val, norm_mul, norm_pow, t, show B + (β - δ - x) - -(B + δ + x) = 2 • B + β by module,
    show -(B + (β - δ + x)) - -(B + δ + x) = -β + 2 • δ by module, show -(B + δ) - -(B + δ + x) = 0 + x by module,
    x₂, y₂, one_pow, mul_one, one_mul] at e
  have p : 0 < ‖θ (B + w837989 (ν B))‖ := (ne B).elim fun b o => (norm_pos_iff.2 o).trans_le (hν B b)
  have : ‖θ (2 • B + β)‖ ≤ ‖θ (B + w837989 (ν B))‖ ^ 4 := e.trans_le
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b _ => by
      have b₁ := w901265 (w454351 two_ne_zero b)
      have x₃ := w901265 x₁
      have w571971 (γ) (o : 4 • γ ∈ w829584 n) : ‖θ (-(B + γ) + w837989 b)‖ ≤ ‖θ (B + w837989 (ν B))‖ := by
        rw [← h.w178655.even, show -(-(B + γ) + w837989 b) = B + (γ - w837989 b) by abel]
        exact w382937 _ _ (smul_sub 4 γ _ ▸ sub_mem o b₁)
      have a₁ := w382937 B (β - δ - x + w837989 b) (by simpa only [smul_add, smul_sub] using add_mem (sub_mem (sub_mem m₁ y₁) x₃) b₁)
      have a₂ := w571971 (β - δ + x) (by simpa only [smul_add, smul_sub] using add_mem (sub_mem m₁ y₁) x₃)
      have a₃ := w571971 δ y₁
      simp only [norm_mul, u, one_mul, add_assoc B, pow_succ, pow_zero]
      gcongr)
  by_contra! o
  exact (l.trans this).not_gt (pow_lt_self_of_lt_one₀ p o (by decide))

theorem w308992 [Field k] {E : ℚ → k} {θ : w811617 n → k} (h : w392597 E θ) (t : (2 : k) ≠ 0) (s : w467740 θ)
    (ne : ∀ a, ∃ b : w529675 n 4, θ (a + w837989 b) ≠ 0) : w359708 2 θ := fun a => by
  obtain ⟨i, o⟩ := ne (-a)
  obtain ⟨x, x₁, x₂⟩ := s (w837989 i) ⟨2, w454351 four_ne_zero i⟩
  obtain ⟨b, b₁, b₂⟩ := w276866 h t ![-a + w837989 i, -a + w837989 i, w837989 i + x, -(w837989 i + x)] (fun j => by
    fin_cases j
    exacts [o, o, x₂, (h.w178655.even _).trans_ne x₂]) 2
  refine ⟨x + b, smul_add 2 x b ▸ add_mem x₁ b₁, ?_⟩
  convert b₂ using 2
  simp only [Fin.sum_univ_four, cons_val]
  module

end w357067.K.w997872

end
