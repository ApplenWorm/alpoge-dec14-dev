module
public import P.M18644
public import P.M33960
import P.M91256
import P.M81169
import P.M94857

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n r : ℕ}

private theorem w659363 {c : Fin (r + 1) → ℕ → ℝ≥0} {U : Set ℝ} (hUI : U ⊆ v383305 p) (i : Fin (r + 1))
    (m : ℕ) : w883580.v036057 p (w908345 c U i m - w908345 c U i (m + 1)) = (c i m - c i (m + 1)) • w357961.w560388.w868153 U := by
  funext μ
  simp only [w883580.v036057, w908345]
  by_cases h : μ ∈ v383305 p
  · rw [Set.indicator_of_mem h]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [tsub_mul]
  · have h0 : w357961.w560388.w868153 U μ = 0 := Set.indicator_of_notMem (fun hu => h (hUI hu)) _
    rw [Set.indicator_of_notMem h]
    simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero]

theorem w382380 {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : w228431 n c) {U : Set ℝ} (hU : IsOpen U)
    (hUI : U ⊆ v383305 p) {E : w131897 → Fin (r + 1) → ZMod (p ^ n)} (hE : w369767 E) :
    w883580.Cone.v896483 S n (w908345 c U) E = S.v248192 (w357961.w560388.w868153 U) n (fun α ω => E ω α) (w920300.w047857.v133105 n c) := by
  have hpf : w727035 p (w357961.w560388.w868153 U) := w018765 hU.measurableSet hUI
  simp only [w883580.Cone.v896483, w883580.w255659, w357961.w560388.w911996.v248192]
  refine w357961.w080701.w660159 fun α _ => ?_
  have w413653 : w369767 fun ω => E ω α := ((w834876 (E := fun α ω => E ω α)).1 hE).1 α
  calc w381257 (Finset.range n) (fun m => S.G (w883580.v036057 p (w908345 c U α m - w908345 c U α (m + 1))) n (m + 1)
          fun ω => E ω α)
      = w381257 (Finset.range n) (fun m => (c α m - c α (m + 1)) • S.G (w357961.w560388.w868153 U) n (m + 1)
          fun ω => E ω α) :=
        w357961.w080701.w660159 fun m hm => by
          rw [w659363 hUI α m, S.w501587 hpf _ (Finset.mem_range.1 hm) w413653]
    _ = w381257 Finset.univ (fun j : Fin n => (c α j - c α (j + 1)) • S.G (w357961.w560388.w868153 U) n (j + 1)
          fun ω => E ω α) :=
        w357961.w080701.w368836.w593050 (S.w152097 w413653).1
          fun j hj => Cone.smul _ (Cone.gen (Or.inl ⟨_, _, hpf, hj, rfl⟩))
    _ = _ := rfl

private theorem w061708 (f : ℕ → ℝ≥0) (hf : Antitone f) {k : ℕ} (m : ℕ) (hm : k ≤ m) :
    ∑ q ∈ Finset.Ico k m, (f q - f (q + 1)) + f m = f k := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m w815056 ih =>
    rw [Finset.sum_Ico_succ_top w815056, add_assoc, tsub_add_cancel_of_le (hf (Nat.le_succ m)), ih]

theorem w346855 {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : w228431 n c) (i : Fin (r + 1)) (j : ℕ) :
    ∑ q ∈ (Finset.univ : Finset (Fin n)).filter (fun q : Fin n => j ≤ (q : ℕ)), w920300.w047857.v133105 n c (i, q) = c i j := by
  have hq : ∀ q : Fin n, (if j ≤ (q : ℕ) then w920300.w047857.v133105 n c (i, q) else 0) =
      (fun m : ℕ => if j ≤ m then c i m - c i (m + 1) else 0) q := fun _ => rfl
  rw [Finset.sum_filter, Finset.sum_congr rfl fun q _ => hq q,
    Fin.sum_univ_eq_sum_range (fun m : ℕ => if j ≤ m then c i m - c i (m + 1) else 0) n,
    ← Finset.sum_filter]
  have hs : (Finset.range n).filter (fun m => j ≤ m) = Finset.Ico j n := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact and_comm
  rw [hs]
  by_cases hj : j ≤ n
  · have h := w061708 (c i) (hc.1 i) n hj
    rwa [hc.2 i n le_rfl, add_zero] at h
  · push_neg at hj
    rw [Finset.Ico_eq_empty_of_le hj.le, Finset.sum_empty, hc.2 i j hj.le]

end w920300.w047857
