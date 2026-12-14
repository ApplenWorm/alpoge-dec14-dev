module

public import P.M41141
public import P.M80661
import P.M80052
import P.M01645
import P.M90789
import P.M79874
import P.M94857

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v795985
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}

variable {r m k : ℕ}

theorem w496542 {R : Type*} [CommRing R] (w062960 : m + k = r) (Z : Fin (r + 1) → R) (s : R) (i : Fin (m + 1)) :
    (((k + (i : ℕ)).choose k : ℕ) : R) * w786356 s Z ⟨k + (i : ℕ), by have := i.isLt; omega⟩ =
      w786356 s (v121055 r k m Z) i := by
  subst w062960
  classical
  set w620957 : ℕ → R := fun l => if h : l < m + k + 1 then Z ⟨l, h⟩ else 0 with w104329
  have w593734 : ∀ (j : ℕ) (hj : j < m + k + 1), w786356 s Z ⟨j, hj⟩ =
      ∑ l ∈ Finset.range (m + k + 1), ((l.choose j : ℕ) : R) * s ^ (l - j) * w620957 l := by
    intro j hj
    simp only [w786356, Matrix.mulVec, dotProduct, w846005]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [w104329, dif_pos l.isLt, Fin.eta]
  have w362322 : w786356 s (v121055 (m + k) k m Z) i =
      ∑ x ∈ Finset.range (m + 1), ((x.choose (i : ℕ) : ℕ) : R) * s ^ (x - i) *
        ((((x + k).choose k : ℕ) : R) * w620957 (x + k)) := by
    simp only [w786356, Matrix.mulVec, dotProduct, w846005]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h1 : (l : ℕ) + k ≤ m + k := by omega
    have h2 : (l : ℕ) + k < m + k + 1 := by omega
    simp only [v121055, w104329, dif_pos h1, dif_pos h2]
  have hc : ∀ x : ℕ, (k + (i : ℕ)).choose k * (k + x).choose (k + (i : ℕ)) = x.choose i * (k + x).choose k := by
    intro x
    by_cases hix : (i : ℕ) ≤ x
    · have h := Nat.choose_mul (n := k + x) (k := k + (i : ℕ)) (s := k) (by omega)
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at h
      rw [mul_comm, h, mul_comm]
    · rw [Nat.choose_eq_zero_of_lt (by omega : k + x < k + (i : ℕ)), Nat.choose_eq_zero_of_lt (by omega : x < (i : ℕ))]
      simp
  rw [w593734 (k + (i : ℕ)) (by omega), w362322, show m + k + 1 = k + (m + 1) by ring, Finset.sum_range_add,
    Finset.sum_eq_zero (fun l hl => by
      rw [Finset.mem_range] at hl
      rw [Nat.choose_eq_zero_of_lt (by omega : l < k + (i : ℕ))]
      simp), zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Nat.add_sub_add_left, show x + k = k + x from add_comm x k]
  have hcR : (((k + (i : ℕ)).choose k : ℕ) : R) * (((k + x).choose (k + (i : ℕ)) : ℕ) : R) =
      ((x.choose (i : ℕ) : ℕ) : R) * (((k + x).choose k : ℕ) : R) := by rw [← Nat.cast_mul, ← Nat.cast_mul, hc x]
  linear_combination (s ^ (x - (i : ℕ)) * w620957 (k + x)) * hcR

theorem w948562 (hpr : r < p) (w062960 : m + k = r) {a : w228079 m} (ha : w192414 n a)
    {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) (v : ℤ) :
    w085783 S n (w687120 r k a) Z v = w085783 S n a (fun ω => v121055 r k m (Z ω)) v := by
  subst w062960
  classical
  have w594631 : w369767 fun ω => w786356 (v : ZMod (p ^ n)) (Z ω) := w047857.w137077.w954222 w512847 _
  obtain ⟨ℒ, w900957, hmem, -, -⟩ := S.w500293 (E := fun α ω => w786356 (v : ZMod (p ^ n)) (Z ω) α) w594631
  let i : Fin (m + 1) ↪ Fin (m + k + 1) :=
    ⟨fun l => ⟨k + (l : ℕ), by omega⟩, fun a b h => by simpa [Fin.ext_iff] using h⟩
  have hi : ∀ l, ((i l : Fin (m + k + 1)) : ℕ) = k + l := fun l => rfl
  have w800715 : ∀ α : Fin (m + k + 1), (α : ℕ) < k → w687120 (m + k) k a α = 0 := by
    intro α hα
    funext j μ
    simp only [w687120]
    rw [dif_neg (fun h => absurd h.1 (by omega))]
    rfl
  have w539582 : ∀ α : Fin (m + k + 1), (hα : k ≤ (α : ℕ)) →
      w687120 (m + k) k a α = a ⟨(α : ℕ) - k, by omega⟩ := by
    intro α hα
    funext j μ
    simp only [w687120]
    rw [dif_pos ⟨hα, by omega⟩]
  have hu : ∀ α, w883580.w255659 S n (w687120 (m + k) k a α) (fun ω => w786356 (v : ZMod (p ^ n)) (Z ω) α) ∈ ℒ := by
    intro α
    by_cases hα : k ≤ (α : ℕ)
    · rw [w539582 α hα]; exact hmem α _ (w883580.Cone.w616143 S (ha _))
    · rw [w800715 α (by omega), w883580.Cone.w549911 S (w047857.w137077.w750216 w594631 α)]; exact w900957.zero
  simp only [w085783, w883580.Cone.v896483]
  rw [w900957.w909269 i hu ?_]
  · refine w660159 fun l _ => ?_
    have w618899 : w687120 (m + k) k a (i l) = a l := by
      rw [w539582 (i l) (by rw [hi]; omega)]
      exact congrArg a (Fin.ext (by simp only [hi]; omega))
    have hcop : Nat.Coprime ((k + (l : ℕ)).choose k) (p ^ n) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd]
      intro hd
      have h1 : p ∣ (k + (l : ℕ)).factorial := by
        rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)]
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hd _) _
      have := ((Fact.out : p.Prime).dvd_factorial).1 h1
      have := l.isLt
      omega
    have w082701 : (fun ω => w786356 (v : ZMod (p ^ n)) (v121055 (m + k) k m (Z ω)) l) =
        fun ω => (ZMod.unitOfCoprime _ hcop : ZMod (p ^ n)) * w786356 (v : ZMod (p ^ n)) (Z ω) (i l) := by
      funext ω
      rw [ZMod.coe_unitOfCoprime, ← w496542 rfl (Z ω) _ l]
      rfl
    simp only [Function.comp_apply]
    rw [w618899, w082701, w883580.Cone.w865065 S (ha l) _ (w047857.w137077.w750216 w594631 (i l))]
  · intro α hα
    have := α.isLt
    have hlt : (α : ℕ) < k := by
      by_contra w112245
      exact hα ⟨⟨(α : ℕ) - k, by omega⟩, Fin.ext (by rw [hi]; show k + ((α : ℕ) - k) = α; omega)⟩
    show w883580.w255659 S n (w687120 (m + k) k a α) (fun ω => w786356 (v : ZMod (p ^ n)) (Z ω) α) = 0
    rw [w800715 α hlt]
    exact w883580.Cone.w549911 S (w047857.w137077.w750216 w594631 α)

private theorem w136420 {ϖ : ℝ≥0} {f : ℝ → ℕ} (hf : w533285 p n ϖ f) (c : ℕ) :
    w883580.w849085 n (ϖ • (c • v777704 f)) := by
  refine ⟨fun j => ?_, ⟨ϖ * c, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · show Measurable fun μ => ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0))
    exact (measurable_from_nat (f := fun q => ϖ • (c • (if j < q then (1 : ℝ≥0) else 0)))).comp hf.measurable
  · show ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0)) ≤ ϖ * c
    split_ifs <;> simp
  · show ϖ • (c • (if j + 1 < f μ then (1 : ℝ≥0) else 0)) ≤ ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0))
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (by omega : j < f μ) h2
    · simp
    · exact le_rfl
  · funext μ
    show ϖ • (c • (if j < f μ then (1 : ℝ≥0) else 0)) = 0
    rw [if_neg (by have := hf.le μ; omega), _root_.smul_zero, _root_.smul_zero]

theorem w279960 (hW : w883580.w356041) (hpr : r < p) (hn : 1 ≤ n) {ϖ : ℝ≥0} {f : ℝ → ℕ}
    (hf : w533285 p n ϖ f) (w062960 : m + k = r) {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) :
    v475459 S n ϖ m k f (fun ω => v121055 r k m (Z ω)) =
      ϖ⁻¹ • v812354 p (w592841 p)
        (w741632 S n (w687120 r k (ϖ • w683893 (m := m) (fun i => 3 * (m - i)) f))
          (w687120 r k (ϖ • w683893 (m := m) (fun i => 3 * (m - i)) f))
          (ϖ • w683893 (m := r) (fun i => if (i : ℕ) ≤ m then 4 * (r - i) else 0) f) Z) (v617641.v500975 p (some 0)) := by
  subst w062960
  classical
  have hrows : w192414 n (ϖ • w683893 (m := m) (fun i => 3 * (m - i)) f) := fun i => w136420 hf _
  have hinf : w541456 S n (ϖ • w683893 (m := m) (fun i => 4 * (m - i + k)) f) (fun ω => v121055 (m + k) k m (Z ω)) =
      w541456 S n (ϖ • w683893 (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f) Z := by
    obtain ⟨ℒ, w900957, hmem, -, -⟩ := S.w500293 (E := fun α ω => Z ω α) w512847
    let i : Fin (m + 1) ↪ Fin (m + k + 1) :=
      ⟨fun l => ⟨k + (l : ℕ), by omega⟩, fun a b h => by simpa [Fin.ext_iff] using h⟩
    have hi : ∀ l, ((i l : Fin (m + k + 1)) : ℕ) = k + l := fun l => rfl
    have hu : ∀ α, w883580.w255659 S n ((ϖ • w683893 (m := m + k)
        (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f) (Fin.rev α)) (fun ω => Z ω α) ∈ ℒ :=
      fun α => hmem α _ (w883580.Cone.w616143 S (w136420 hf _))
    simp only [w541456, w883580.Cone.v896483, Function.comp_apply]
    rw [w900957.w909269 i hu ?_]
    · refine w660159 fun l _ => ?_
      simp only [Function.comp_apply]
      have hl := l.isLt
      have w501435 : ((Fin.rev (i l) : Fin (m + k + 1)) : ℕ) = m - l := by rw [Fin.val_rev, hi]; omega
      have w017010 : ((Fin.rev l : Fin (m + 1)) : ℕ) = m - l := by rw [Fin.val_rev]; omega
      have w908846 : (ϖ • w683893 (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f)
          (Fin.rev (i l)) = (ϖ • w683893 (m := m) (fun i => 4 * (m - i + k)) f) (Fin.rev l) := by
        show ϖ • ((if ((Fin.rev (i l) : Fin (m + k + 1)) : ℕ) ≤ m then 4 * (m + k - (Fin.rev (i l) : ℕ)) else 0) •
          v777704 f) = ϖ • ((4 * (m - (Fin.rev l : ℕ) + k)) • v777704 f)
        have e : 4 * (m + k - (m - (l : ℕ))) = 4 * (m - (m - (l : ℕ)) + k) := by omega
        rw [w501435, w017010, if_pos (Nat.sub_le m l), e]
      have hcop : Nat.Coprime ((k + (l : ℕ)).choose k) (p ^ n) := by
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, (Fact.out : p.Prime).coprime_iff_not_dvd]
        intro hd
        have h1 : p ∣ (k + (l : ℕ)).factorial := by
          rw [← Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right k l)]
          exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hd _) _
        have := ((Fact.out : p.Prime).dvd_factorial).1 h1
        omega
      have w082701 : (fun ω => v121055 (m + k) k m (Z ω) l) =
          fun ω => (ZMod.unitOfCoprime _ hcop : ZMod (p ^ n)) * Z ω (i l) := by
        funext ω
        rw [ZMod.coe_unitOfCoprime]
        simp only [v121055]
        rw [dif_pos (by omega)]
        exact congrArg₂ (· * ·) (by rw [Nat.add_comm (l : ℕ) k])
          (congrArg (Z ω) (Fin.ext (by rw [hi]; show (l : ℕ) + k = k + l; omega)))
      rw [w908846, w082701]
      exact w883580.Cone.w865065 S (w136420 hf _ :
        w883580.w849085 n ((ϖ • w683893 (m := m) (fun i => 4 * (m - i + k)) f) (Fin.rev l))) _
        (w047857.w137077.w750216 w512847 (i l))
    · intro α hα
      have := α.isLt
      have hlt : (α : ℕ) < k := by
        by_contra w112245
        exact hα ⟨⟨(α : ℕ) - k, by omega⟩, Fin.ext (by rw [hi]; show k + ((α : ℕ) - k) = α; omega)⟩
      have hz : (ϖ • w683893 (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f)
          (Fin.rev α) = 0 := by
        show ϖ • ((if ((Fin.rev α : Fin (m + k + 1)) : ℕ) ≤ m then 4 * (m + k - (Fin.rev α : ℕ)) else 0) •
          v777704 f) = 0
        rw [if_neg (by rw [Fin.val_rev]; omega), zero_smul, _root_.smul_zero]
      show w883580.w255659 S n _ (fun ω => Z ω α) = 0
      rw [hz]
      exact w883580.Cone.w549911 S (w047857.w137077.w750216 w512847 α)
  have w833458 : w741632 S n (ϖ • w683893 (m := m) (fun i => 3 * (m - i)) f) (ϖ • w683893 (m := m) (fun i => 3 * (m - i)) f)
      (ϖ • w683893 (m := m) (fun i => 4 * (m - i + k)) f) (fun ω => v121055 (m + k) k m (Z ω)) =
      w741632 S n (w687120 (m + k) k (ϖ • w683893 (m := m) (fun i => 3 * (m - i)) f))
        (w687120 (m + k) k (ϖ • w683893 (m := m) (fun i => 3 * (m - i)) f))
        (ϖ • w683893 (m := m + k) (fun i => if (i : ℕ) ≤ m then 4 * (m + k - i) else 0) f) Z := by
    funext w
    unfold w741632
    split_ifs
    · exact hinf
    · exact (w948562 S hpr rfl hrows w512847 (-2)).symm
    · exact (w948562 S hpr rfl hrows w512847 (-1)).symm
  unfold v475459
  rw [w833458]

end w920300.v795985
