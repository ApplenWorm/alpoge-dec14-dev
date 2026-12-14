module

public import P.M05742
public import P.M44948
public import P.M38064
public import P.M72246
public import P.M61085
public import P.M02435
public import P.M39815
public import P.M47051
public import P.M80661

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w920300.w047857.w617389

theorem w274198 (f : ℕ → ℝ) (i : ℕ) : ∀ n, i ≤ n →
    ∑ j ∈ Finset.range n, (if i ≤ j then f j - f (j + 1) else 0) = f i - f n
  | 0, h => by
    obtain rfl : i = 0 := by omega
    simp
  | n + 1, h => by
    rcases Nat.lt_or_ge i (n + 1) with h' | h'
    · rw [Finset.sum_range_succ, w274198 f i n (by omega), if_pos (by omega)]
      ring
    · obtain rfl : i = n + 1 := by omega
      rw [Finset.sum_eq_zero fun j hj => if_neg (by simp only [Finset.mem_range] at hj; omega)]
      ring

theorem w361913 {n j k : ℕ} (hj : j < n) (hk : k < n) :
    ((min j k : ℕ) : ℝ) + 1 = ∑ i ∈ Finset.range n, if i ≤ j then (if i ≤ k then (1 : ℝ) else 0) else 0 := by
  have e : ∀ i, (if i ≤ j then (if i ≤ k then (1 : ℝ) else 0) else 0) = if i ≤ min j k then 1 else 0 := by
    intro i
    by_cases h1 : i ≤ j <;> by_cases h2 : i ≤ k <;> simp [h1, h2, le_min_iff]
  simp only [e]
  rw [Finset.sum_boole]
  have : (Finset.range n).filter (fun i => i ≤ min j k) = Finset.range (min j k + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]
  push_cast
  ring

theorem abel (n : ℕ) (f g : ℕ → ℝ) (w044520 : f n = 0) (hgn : g n = 0) :
    ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      (f j - f (j + 1)) * (((min j k : ℕ) : ℝ) + 1) * (g k - g (k + 1)) = ∑ i ∈ Finset.range n, f i * g i := by
  have h1 : ∀ j ∈ Finset.range n, ∀ k ∈ Finset.range n,
      (f j - f (j + 1)) * (((min j k : ℕ) : ℝ) + 1) * (g k - g (k + 1)) =
        ∑ i ∈ Finset.range n, (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) := by
    intro j hj k hk
    rw [w361913 (Finset.mem_range.1 hj) (Finset.mem_range.1 hk), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  calc _ = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => h1 j hj k hk
    _ = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) := Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range n, if i ≤ j then f j - f (j + 1) else 0) *
        (∑ k ∈ Finset.range n, if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun i _ => (Finset.sum_mul_sum _ _ _ _).symm
    _ = ∑ i ∈ Finset.range n, f i * g i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := (Finset.mem_range.1 hi).le
        rw [w274198 f i n hi', w274198 g i n hi', w044520, hgn, sub_zero, sub_zero]

theorem w889402 (n : ℕ) (f g : ℕ → ℝ) (w044520 : f n = 0) (hgn : g n = 0) :
    ∑ j : Fin n, ∑ k : Fin n, (f j - f (j + 1)) * (((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * (g k - g (k + 1)) =
      ∑ i ∈ Finset.range n, f i * g i := by
  rw [← abel n f g w044520 hgn, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun k => (f j - f (j + 1)) * (((min (j : ℕ) k : ℕ) : ℝ) + 1) * (g k - g (k + 1))) n

end w920300.w047857.w617389

namespace w920300.w047857
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w296662

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : w672285 W (m + 1)} {Z : Fin (r + 1) → w131897 → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem w617389.w711759 (r : ℕ) (x : v608917 p) : w012146 (w846005 r x) :=
  w920300.w296662.w565755.v249888.w413537.w008069 (by rw [w507908]; exact isUnit_one)

theorem w636973 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (hξ : w092834 S U lam m ξ)
    (hc : w228431 (m + 1) c) (hic : w948984 p (w908345 c U)) (w512847 : w369767 fun ω α => Z α ω) {x x' : v608917 p}
    (hx : x.coeff 0 = x'.coeff 0) :
    ξ Z (w846005 r x) (v133105 (m + 1) c) = ξ Z (w846005 r x') (v133105 (m + 1) c) :=
  w127321.w636973 S hU hUI ok hξ hc hic w512847 hx

theorem w307697 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (hξ : w092834 S U lam m ξ)
    (hc : w228431 (m + 1) c) (hfc : w518834 p (w908345 c U)) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : w228431 (m + 1) y) (hfy : w518834 p (w908345 y U))
    (w512847 : w369767 fun ω α => Z α ω) {x : v608917 p} {v : ℤ} (hxv : IsUnit (x - (v : v608917 p))) :
    w530770 (w085783 S (m + 1) (w908345 y U) (fun ω α => Z α ω) v) (ξ Z (w846005 r x) (v133105 (m + 1) c)) =
      w362081 p (m + 1) (w908345 y U) (w908345 c U) :=
  w836249.w307697 S hU hUI ok hξ hc hfc hy hfy w512847 hxv

theorem w121437 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (hξ : w092834 S U lam m ξ)
    (hc : w228431 (m + 1) c) {c' : Fin (r + 1) → ℕ → ℝ≥0} (hc' : w228431 (m + 1) c') (w512847 : w369767 fun ω α => Z α ω)
    (x : v608917 p) :
    w530770 (ξ Z (w846005 r x) (v133105 (m + 1) c)) (ξ Z (w846005 r x) (v133105 (m + 1) c')) =
      w183652 p (m + 1) (w908345 c U) (w908345 c' U) := by
  rw [hξ.2.gram Z (w846005 r x) _ _ w512847 (w617389.w711759 r x), Fintype.sum_prod_type]
  unfold w183652
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Fintype.sum_prod_type]
  have h1 : ∀ j : Fin (m + 1), ∑ β : Fin (r + 1), ∑ k : Fin (m + 1), (v133105 (m + 1) c (α, j) : ℝ) *
      w075803.v376252 (Fin (r + 1)) (m + 1) (w025060 p (w868153 U) (w868153 U)) (α, j) (β, k) * (v133105 (m + 1) c' (β, k) : ℝ) =
      ∑ k : Fin (m + 1), (v133105 (m + 1) c (α, j) : ℝ) *
        ((((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * w025060 p (w868153 U) (w868153 U)) * (v133105 (m + 1) c' (α, k) : ℝ) := by
    intro j
    rw [Finset.sum_eq_single α]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [w075803.v376252, if_pos rfl]
    · intro β _ hβ
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [w075803.v376252, if_neg (Ne.symm hβ)]
      ring
    · intro h
      exact absurd (Finset.mem_univ α) h
  rw [Finset.sum_congr rfl fun j _ => h1 j]
  have hF : ∀ (d : Fin (r + 1) → ℕ → ℝ≥0), w228431 (m + 1) d → ∀ j : ℕ,
      ((d α j - d α (j + 1) : ℝ≥0) : ℝ) = (d α j : ℝ) - d α (j + 1) :=
    fun d hd j => NNReal.coe_sub (hd.1 α (Nat.le_succ j))
  have e1 : ∀ j k : Fin (m + 1), (v133105 (m + 1) c (α, j) : ℝ) *
      ((((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * w025060 p (w868153 U) (w868153 U)) * (v133105 (m + 1) c' (α, k) : ℝ) =
      ((c α j : ℝ) - c α (j + 1)) * (((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * ((c' α k : ℝ) - c' α (k + 1)) *
        w025060 p (w868153 U) (w868153 U) := by
    intro j k
    simp only [v133105]
    rw [hF c hc, hF c' hc']
    ring
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => e1 j k]
  simp only [← Finset.sum_mul]
  rw [w617389.w889402 (m + 1) (fun i => (c α i : ℝ)) (fun i => (c' α i : ℝ))
    (by simp [hc.2 α (m + 1) le_rfl]) (by simp [hc'.2 α (m + 1) le_rfl])]
  simp only [w883580.Cone.v376252, w908345, w883580.Cone.w643795.w221163, w883580.Cone.w643795.w533796 hUI,
    w883580.Cone.w643795.w571191]
  rw [Finset.sum_mul]

theorem w260770 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (hξ : w092834 S U lam m ξ)
    (hc : w228431 (m + 1) c) (x : v608917 p) :
    w762319 fun E : w131897 → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (w846005 r x) (v133105 (m + 1) c) :=
  (w445215.w784688 S hU hUI ok hξ hc x).1

theorem w810443 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (hξ : w092834 S U lam m ξ)
    (hc : w228431 (m + 1) c) (w512847 : w369767 fun ω α => Z α ω) (x : v608917 p) {u : W.M.F} (hu : w406324 u) :
    0 ≤ w530770 (ξ Z (w846005 r x) (v133105 (m + 1) c)) u := by
  have h := w445215.w784688 S hU hUI ok hξ hc x
  exact w398690 h.1 h.2 w512847 hu

theorem w017336 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (hξ : w092834 S U lam m ξ)
    (hc : w228431 (m + 1) c) (w512847 : w369767 fun ω α => Z α ω) (x : v608917 p) :
    v050344 (fun ω α => Z α ω) (ξ Z (w846005 r x) (v133105 (m + 1) c)) := by
  intro g hg
  rw [hξ.2.w163620 Z (w846005 r x) _ g w512847 (w617389.w711759 r x)]
  have e : (fun α => w205776 g (Z α)) = Z := by
    funext α ω
    exact congrArg (fun F => F ω α) hg
  rw [e]

theorem w657752 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (hξ : w092834 S U lam m ξ)
    (hc : w228431 (m + 1) c) (w512847 : w369767 fun ω α => Z α ω) (x : v608917 p) (B : w036615) :
    -w790473 p (m + 1) (w908345 c U) ≤ w530770 (ξ Z (w846005 r x) (v133105 (m + 1) c)) (B.v480196 W) :=
  w147186.w657752 S hU hUI ok hξ hc w512847 x B

end w920300.w047857
