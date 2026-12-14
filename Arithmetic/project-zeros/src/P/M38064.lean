module

public import P.M05742
public import P.M44948
public import P.M39815

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w127321
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w296662

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : w672285 W (m + 1)} {Z : Fin (r + 1) → w131897 → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem w895512 {f : ℕ → ℝ≥0} (hf : Antitone f) (l : ℕ) : ∀ n : ℕ,
    ∑ j ∈ Finset.range n, (if l ≤ j then f j - f (j + 1) else 0) = f l - f (max l n)
  | 0 => by rw [Finset.sum_range_zero, max_eq_left (Nat.zero_le l), tsub_self]
  | n + 1 => by
    rw [Finset.sum_range_succ, w895512 hf l n]
    by_cases h : l ≤ n
    · rw [if_pos h, max_eq_right h, max_eq_right (by omega : l ≤ n + 1)]
      exact tsub_add_tsub_cancel (hf h) (hf (Nat.le_succ n))
    · rw [if_neg h, max_eq_left (by omega : n ≤ l), max_eq_left (by omega : n + 1 ≤ l), tsub_self, add_zero]

theorem w606286 (hc : w228431 (m + 1) c) (i : Fin (r + 1)) (l : ℕ) :
    w357961.w075803.w499190 (fun j : Fin (m + 1) => v133105 (m + 1) c (i, j)) l = c i l := by
  have h := w895512 (hc.1 i) l (m + 1)
  rw [hc.2 i (max l (m + 1)) (le_max_right l (m + 1)), tsub_zero] at h
  exact (Fin.sum_univ_eq_sum_range (fun j => if l ≤ j then c i j - c i (j + 1) else 0) (m + 1)).trans h

theorem w730370 (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) : ∃ μ ∈ v383305 p, 0 < w868153 U μ := by
  by_contra w713276
  push_neg at w713276
  have h0 : w868153 U = 0 := by
    funext μ
    by_cases hμ : μ ∈ U
    · exact le_antisymm (w713276 μ (hUI hμ)) (by positivity)
    · simp [w868153, hμ]
  have h := ok.pos
  rw [h0] at h
  simp [w025060] at h

theorem w871590 (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (hc : w228431 (m + 1) c) (hic : w948984 p (w908345 c U))
    (i : Fin r) (k : ℕ) :
    w357961.w075803.w499190 (fun j : Fin (m + 1) => v133105 (m + 1) c (i.castSucc, j)) (k + 1) ≤
      w357961.w075803.w499190 (fun j : Fin (m + 1) => v133105 (m + 1) c (i.succ, j)) k := by
  rw [w606286 hc, w606286 hc]
  obtain ⟨μ, hμ, hpos⟩ := w730370 hUI ok
  have h := hic.2 i k μ hμ
  simp only [w908345, Pi.smul_apply, smul_eq_mul] at h
  exact le_of_mul_le_mul_right h hpos

def w360104 (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)) : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p) :=
  Matrix.of fun i l => (p : v608917 p) ^ ((l : ℕ) - i) * M i l

omit [NeZero p] in
theorem w547184 (i : Fin r) (y : v608917 p) :
    (transvection i.castSucc i.succ y : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)).BlockTriangular id := by
  intro j l hlj
  have hjl : j ≠ l := (ne_of_lt hlj).symm
  simp only [transvection, Matrix.add_apply, Matrix.one_apply_ne hjl, Matrix.single_apply, zero_add]
  rw [if_neg]
  rintro ⟨rfl, rfl⟩
  exact absurd hlj (lt_asymm ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)))

omit [NeZero p] in
theorem w641760 {M : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)} (hM : M.BlockTriangular id)
    (i : Fin r) (y : v608917 p) :
    w360104 (transvection i.castSucc i.succ y * M) =
      transvection i.castSucc i.succ ((p : v608917 p) * y) * w360104 M := by
  ext j l
  by_cases hj : j = i.castSucc
  · subst hj
    simp only [w360104, Matrix.of_apply, transvection_mul_apply_same]
    by_cases hl : (i.succ : ℕ) ≤ l
    · have e : (l : ℕ) - (i.castSucc : ℕ) = ((l : ℕ) - (i.succ : ℕ)) + 1 := by
        simp only [Fin.coe_castSucc, Fin.val_succ] at hl ⊢
        omega
      rw [e, pow_succ]
      ring
    · rw [hM (show id l < id i.succ from (Fin.lt_def.2 (by omega) : l < i.succ))]
      ring
  · simp only [w360104, Matrix.of_apply, transvection_mul_apply_of_ne, hj, ne_eq, not_false_eq_true]

omit [NeZero p] in
theorem w823563 : w360104 (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)) = 1 := by
  ext i l
  by_cases h : i = l
  · subst h
    simp [w360104]
  · simp [w360104, Matrix.one_apply_ne h]

omit [NeZero p] in
theorem w160591 (y : v608917 p) : w360104 (w846005 r y) = w846005 r ((p : v608917 p) * y) := by
  ext i l
  simp only [w360104, w846005, Matrix.of_apply]
  ring

omit [NeZero p] in
theorem w553574 (a b : Fin (r + 1)) (t : v608917 p) (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)) :
    transvection a b t * M = M.updateRow a (M a + t • M b) := by
  ext j l
  by_cases hj : j = a
  · subst hj
    simp [transvection_mul_apply_same, updateRow_self]
  · rw [transvection_mul_apply_of_ne (ha := hj), updateRow_ne hj]

omit [NeZero p] in
theorem w261610 {M : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)} (hu : M.BlockTriangular id)
    (hd : ∀ j, M j j = 1) (x : v608917 p) : w012146 (w360104 M * w846005 r x) := by
  refine w565755.v249888.w413537.w008069 ?_
  have hs : (w360104 M).BlockTriangular id := fun j l h => by simp only [w360104, Matrix.of_apply, hu h, mul_zero]
  rw [Matrix.det_mul, Matrix.det_of_upperTriangular hs, w507908]
  simp [w360104, hd]

theorem w287838 (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (hξ : w092834 S U lam m ξ)
    (hc : w228431 (m + 1) c) (hic : w948984 p (w908345 c U)) (w512847 : w369767 fun ω α => Z α ω) (x : v608917 p)
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)) (i : Fin r) (y : v608917 p)
    (hM : M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧
      ξ Z (w360104 M * w846005 r x) (v133105 (m + 1) c) = ξ Z (w846005 r x) (v133105 (m + 1) c)) :
    (transvection i.castSucc i.succ y * M).BlockTriangular id ∧
      (∀ j, (transvection i.castSucc i.succ y * M) j j = 1) ∧
      ξ Z (w360104 (transvection i.castSucc i.succ y * M) * w846005 r x) (v133105 (m + 1) c) =
        ξ Z (w846005 r x) (v133105 (m + 1) c) := by
  obtain ⟨hu, hd, hm⟩ := hM
  refine ⟨(w547184 i y).mul hu, fun j => ?_, ?_⟩
  · by_cases hj : j = i.castSucc
    · subst hj
      have h0 : M i.succ i.castSucc = 0 := hu (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      rw [transvection_mul_apply_same, h0, mul_zero, add_zero, hd]
    · rw [transvection_mul_apply_of_ne (ha := hj), hd]
  · have w713276 : i.castSucc ≠ i.succ := ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)).ne
    have hw := w261610 hu hd x
    have hs := hξ.2.w381272 Z (w360104 M * w846005 r x) (v133105 (m + 1) c) i.castSucc i.succ 1 y w713276 w512847 hw
      (fun k => w871590 hUI ok hc hic i k)
    rw [pow_one] at hs
    rw [w641760 hu, Matrix.mul_assoc, w553574]
    exact hs.trans hm

theorem w636973 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (hξ : w092834 S U lam m ξ)
    (hc : w228431 (m + 1) c) (hic : w948984 p (w908345 c U)) (w512847 : w369767 fun ω α => Z α ω) {x x' : v608917 p}
    (hx : x.coeff 0 = x'.coeff 0) :
    ξ Z (w846005 r x) (v133105 (m + 1) c) = ξ Z (w846005 r x') (v133105 (m + 1) c) := by
  obtain ⟨y, hy⟩ := w565755.v249888.w415993.w640085 (x := x' - x) (by
    rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
      hx, sub_self])
  have hQ := w745841 r (fun M => M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧
      ξ Z (w360104 M * w846005 r x) (v133105 (m + 1) c) = ξ Z (w846005 r x) (v133105 (m + 1) c))
    ⟨Matrix.blockTriangular_one, fun j => Matrix.one_apply_eq j, by rw [w823563, Matrix.one_mul]⟩
    (fun M i t hM => w287838 S hUI ok hξ hc hic w512847 x M i t hM) y
  have hx' : x' = (p : v608917 p) * y + x := by rw [← hy]; ring
  rw [hx', ← w700195, ← w160591, hQ.2.2]

end w920300.w047857.w127321
