module
public import P.M45037
public import P.M33057
public import P.M48539
public import P.M07723
public import P.M17167

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086.w028429
open w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w374405 {c m vr Z : ℝ} {sh : ℕ → ℝ} (hc : 0 < c) (hm : 1 ≤ m) (w012822 : 0 < vr)
    (w800729 : ∀ p, 0 ≤ sh p ∧ sh p ≤ 1) :
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh p * Real.log p *
        (w873176 (m ^ 2 / p) / m ^ 2 - w873176 (vr * m ^ 2 / p) / (vr * m ^ 2)) ≤
      ∑ P ∈ (Finset.Icc ⌈8 * c * m⌉₊ ⌊Z⌋₊).subtype Nat.Prime, sh (P : ℕ) * Real.log ((P : ℕ) : ℝ) *
        (w873176 (m ^ 2 / ((P : ℕ) : ℝ)) / m ^ 2 -
          w873176 (vr * m ^ 2 / ((P : ℕ) : ℝ)) / (vr * m ^ 2)) +
        16 * c * (4 + 2 * Real.log m) / m := by
  set κ := w873176 with w493070
  set N := ⌈8 * c * m⌉₊ with hN
  have w304552 : 0 < m ^ 2 := by positivity
  rw [Finset.sum_subtype_eq_sum_filter (f := fun p : ℕ => sh p * Real.log (p : ℝ) *
    (κ (m ^ 2 / (p : ℝ)) / m ^ 2 - κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2)))]
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime) (fun p => N ≤ p)]
  have e1 : ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => N ≤ p) =
      (Finset.Icc N ⌊Z⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Iic]
    tauto
  rw [e1]
  have w740289 := w883580.w928143 (κ := κ)
    (fun y hy => ⟨w273368 hy.le, w906806 hy⟩) hc hm
  have hsub : ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => ¬ N ≤ p) ⊆
      (Finset.Ioo 0 N).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Iic, not_le] at hp ⊢
    exact ⟨⟨hp.1.2.pos, hp.2⟩, hp.1.2⟩
  have h2 : ∑ p ∈ ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => ¬ N ≤ p),
      sh p * Real.log (p : ℝ) * (κ (m ^ 2 / (p : ℝ)) / m ^ 2 - κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2)) ≤
      ∑ p ∈ (Finset.Ioo 0 N).filter Nat.Prime, Real.log (p : ℝ) * (κ (m ^ 2 / (p : ℝ)) / m ^ 2) := by
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
    · have w578897 : 0 ≤ κ (m ^ 2 / (p : ℝ)) / m ^ 2 :=
        div_nonneg (w273368 (by positivity)) w304552.le
      have w053627 : 0 ≤ κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2) :=
        div_nonneg (w273368 (by positivity)) (by positivity)
      have hl := Real.log_natCast_nonneg p
      have hs := w800729 p
      nlinarith [mul_nonneg (mul_nonneg hs.1 hl) w053627, mul_nonneg (sub_nonneg.2 hs.2) (mul_nonneg hl w578897)]
    · intro p _ _
      exact mul_nonneg (Real.log_natCast_nonneg p)
        (div_nonneg (w273368 (by positivity)) w304552.le)
  linarith

theorem w002620 (σ : L ≃ₐ[ℚ] L) (p : ℕ) : 0 ≤ w761053 L σ p ∧ w761053 L σ p ≤ 1 := by
  obtain ⟨w555552, w430599, -⟩ := w001988 L
  exact ⟨w555552 σ p, (Finset.single_le_sum (fun c _ => w555552 c p) (Finset.mem_univ σ)).trans (w430599 p)⟩

theorem w772486 {q : Nat.Primes} (hq : (q : ℕ) ∈ w844987 L) : ∃ p : v921748 L, p.1.P = q := by
  have w926297 : w767388 L q := by
    obtain ⟨-, h1⟩ := hq
    unfold w761053 at h1
    split_ifs at h1 with h
    · exact h.2
    · exact absurd h1 (by norm_num)
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  have hc := w379014 (L := L) (q : ℕ) w926297
  have hpos : 0 < Nat.card (𝓞 L →+* AlgebraicClosure (ZMod (q : ℕ))) := by
    rw [hc]; exact Module.finrank_pos
  obtain ⟨ι⟩ := (Nat.card_pos_iff.1 hpos).1
  exact ⟨⟨⟨q, ι⟩, w926297⟩, rfl⟩

theorem w144266 (w : w178017 L) (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ p ∈ w899822 σ S, w.w866283 p * f p.1.P = ∑ P ∈ S, w761053 L σ (P : ℕ) * Real.log (P : ℕ) * f P := by
  rw [← w693200 σ S f]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hd : (Fintype.card w.D : ℝ) = Module.finrank ℚ L := by
    exact_mod_cast (Module.finrank_eq_card_basis w.b).symm
  simp only [Ext.w866283, hd]

theorem w544047 {c m M a r hi top Q : ℝ} (hc1 : 1 ≤ c) (hm0 : 0 < m) (hmM : m * M = a) (ha0 : 0 < a)
    (hr : r ≤ 2) (hhi : M / c ≤ hi) (htop : r * a = top) (hQ : 32 * c * m ≤ Q) : 16 * top ≤ Q * hi := by
  have hc0 : (0 : ℝ) < c := by linarith
  have w646646 : 0 ≤ M := by
    by_contra h
    push_neg at h
    nlinarith
  have e1 : 32 * c * m * (M / c) = 32 * a := by rw [← hmM]; field_simp
  have e2 : 32 * c * m * (M / c) ≤ Q * hi :=
    mul_le_mul hQ hhi (div_nonneg w646646 hc0.le) (le_trans (mul_nonneg (by linarith) hm0.le) hQ)
  have w694113 : r * a ≤ 2 * a := mul_le_mul_of_nonneg_right hr ha0.le
  rw [← htop]; linarith

theorem w361865 {w568087 j₀ m : ℝ} {c : ℕ} (hc : 1 ≤ c) (hm : 2 ≤ m) (hj : 0 < j₀) (hκ : w568087 ≤ m) :
    w568087 * j₀ / (j₀ * m ^ c) ≤ 1 := by
  rw [div_le_one (by positivity)]
  have e1 : m ≤ m ^ c := le_self_pow₀ (by linarith) (by omega)
  have w694113 := mul_le_mul_of_nonneg_right (hκ.trans e1) hj.le
  linarith

end w883580.Field.v690086.w028429
