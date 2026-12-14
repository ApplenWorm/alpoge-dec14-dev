module
public import P.M45971
public import P.M31066

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w883580.Field.w892557
open w357961 w080701 w883580.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace w182235

theorem w485646 (b : Module.Basis D ℤ O) {q M : ℕ} (s : ℕ) (y : w778835 D q) (z : w778835 D M) :
    w136914 b y + (s : O) * w136914 b z = ∑ c, (((y c).val : ℤ) + s * (z c).val) • b c := by
  simp only [w136914, Finset.mul_sum, add_smul, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem w697627 (b : Module.Basis D ℤ O) {N : ℕ} [NeZero N] (n : D → ℤ)
    (h0 : ∀ c, 0 ≤ n c) (hN : ∀ c, n c < N) :
    w136914 b (w909024 b N (∑ c, n c • b c)) = ∑ c, n c • b c := by
  simp only [w136914, w909024, b.repr_sum_self]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ZMod.val_intCast, Int.emod_eq_of_lt (h0 c) (hN c)]

theorem w043525 {s M N₁ : ℕ} [NeZero M] (w882606 : s ∣ N₁) (hs : 0 < s) {a : ℕ} (ha : a < N₁)
    {_ : DecidablePred fun c : ZMod M => s * M ≤ a + s * c.val} :
    ((Finset.univ.filter fun c : ZMod M => s * M ≤ a + s * c.val).card : ℝ) ≤ (N₁ / s : ℕ) := by
  obtain ⟨k, rfl⟩ := w882606
  rw [Nat.mul_div_cancel_left k hs]
  have hle : (Finset.univ.filter fun c : ZMod M => s * M ≤ a + s * c.val).card ≤
      (Finset.Ico (M - k) M).card := by
    refine Finset.card_le_card_of_injOn (fun c => c.val) ?_ ?_
    · intro c hc
      have hc' : s * M ≤ a + s * c.val := (Finset.mem_filter.1 hc).2
      have hlt : c.val < M := ZMod.val_lt c
      have hMk : M < k + c.val + 1 := by
        by_contra hh
        push_neg at hh
        have h1 : s * (k + c.val + 1) ≤ s * M := Nat.mul_le_mul_left s hh
        nlinarith
      simp only [Finset.coe_Ico, Set.mem_Ico]
      omega
    · intro c _ c' _ h
      exact ZMod.val_injective M h
  rw [Nat.card_Ico] at hle
  exact_mod_cast hle.trans (by omega)

end w182235

open w182235 w883580.Field.w591437 in
theorem w976184 (b : Module.Basis D ℤ O) {s N N₁ M : ℕ} [NeZero N] [NeZero N₁] [NeZero M]
    (hNM : N = s * M) (w882606 : s ∣ N₁) {X₁ : w131897 → w778835 D N₁} {T : w131897 → O} {Z' : w131897 → w778835 D M}
    (w512847 : w369767 Z') (hi : Indep Z' fun ω => (X₁ ω, T ω)) :
    v780494 (fun ω => w136914 b (w909024 b N (w136914 b (w251105 b (X₁ ω) (T ω)) + (s : O) * w136914 b (Z' ω))) ≠
      w136914 b (w251105 b (X₁ ω) (T ω)) + (s : O) * w136914 b (Z' ω)) ≤ Fintype.card D * (N₁ : ℝ) / N := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exact absurd (by rw [hNM, h, zero_mul]) (NeZero.ne N)
    · exact h
  have w069565 : ∀ j, v780494 (fun ω => s * M ≤ (w251105 b (X₁ ω) (T ω) j).val + s * (Z' ω j).val) ≤
      (N₁ : ℝ) / N := by
    intro j
    have hij : Indep (fun ω => Z' ω j) (fun ω => (X₁ ω, T ω)) :=
      hi.mono (fun ω ω' h => by rw [h]) (fun ω ω' h => h)
    refine (v724198.w950119 (w750216 w512847 j) hij
      (fun w541791 c => s * M ≤ (w251105 b w541791.1 w541791.2 j).val + s * c.val) (m := ((N₁ / s : ℕ) : ℝ))
      fun ω => w043525 w882606 hs (ZMod.val_lt (w251105 b (X₁ ω) (T ω) j))).trans
      (le_of_eq ?_)
    rw [ZMod.card, Nat.cast_div w882606 (by exact_mod_cast hs.ne'), hNM, Nat.cast_mul]
    field_simp
  calc v780494 _ ≤ v780494 (fun ω => ∃ j ∈ (Finset.univ : Finset D),
        s * M ≤ (w251105 b (X₁ ω) (T ω) j).val + s * (Z' ω j).val) := by
        refine v724198.w344807 fun ω hω => ?_
        by_contra hc
        push_neg at hc
        apply hω
        rw [w485646]
        refine w697627 b _ (fun c => by positivity) fun c => ?_
        have := hc c (Finset.mem_univ c)
        rw [hNM]
        exact_mod_cast this
    _ ≤ ∑ j ∈ (Finset.univ : Finset D),
        v780494 (fun ω => s * M ≤ (w251105 b (X₁ ω) (T ω) j).val + s * (Z' ω j).val) := w521121 _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset D), ((N₁ : ℝ) / N) := Finset.sum_le_sum fun j _ => w069565 j
    _ = Fintype.card D * (N₁ : ℝ) / N := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end w883580.Field.w892557
