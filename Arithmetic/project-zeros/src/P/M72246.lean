module

public import P.M05742
public import P.M79874
public import P.M44948
public import P.M41928
public import P.M50049
public import P.M39815
public import P.M47051

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w511046
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w296662 w920300.w047857 w920300.w047857.w137077

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} {n r : ℕ}

theorem w751080 {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)} (hw : IsUnit w.det) : w012146 w :=
  w920300.w296662.w565755.v249888.w413537.w008069 hw

def w364013 (a : Fin (r + 1) × Fin n → ℝ≥0) : Prop :=
  ∀ α γ : Fin (r + 1), γ ≤ α → ∀ k,
    w357961.w075803.w499190 (fun j => a (α, j)) k ≤ w357961.w075803.w499190 (fun j => a (γ, j)) k

variable {ζ : w357961.w075803.w745122 W n} {ξ : w672285 W n} {κ : ℝ} {Z : Fin (r + 1) → w131897 → ZMod (p ^ n)}

theorem w624038 (hξ : w970193 ζ ξ κ) (w512847 : w369767 fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : w364013 a) {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)} (hw : IsUnit w.det) (α : Fin (r + 1))
    (χ : Fin (r + 1) → v608917 p) (s : Finset (Fin (r + 1))) (hs : ∀ γ ∈ s, γ < α) :
    (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)).det = w.det ∧
      ξ Z (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) a = ξ Z w a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert γ s hγ ih =>
    have w695666 : γ < α := hs γ (Finset.mem_insert_self γ s)
    obtain ⟨hd, hx⟩ := ih fun δ hδ => hs δ (Finset.mem_insert_of_mem hδ)
    have w713276 : α ≠ γ := ne_of_gt w695666
    have e : w.updateRow α (w α + ∑ δ ∈ insert γ s, χ δ • w δ) =
        (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).updateRow α
          ((w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) α +
            χ γ • (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) γ) := by
      ext i l
      rcases eq_or_ne i α with rfl | hi
      · simp only [Matrix.updateRow_self, Matrix.updateRow_ne w713276.symm, Finset.sum_insert hγ, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [Matrix.updateRow_ne hi]
    have hw' : IsUnit (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).det := by rw [hd]; exact hw
    refine ⟨?_, ?_⟩
    · rw [e, Matrix.det_updateRow_add_smul_self _ w713276, hd]
    · have h := hξ.w381272 Z (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) a α γ 0 (χ γ) w713276 w512847 (w751080 hw')
        (fun k => ha α γ w695666.le k)
      rw [pow_zero, one_mul] at h
      rw [e, h, hx]

theorem w430153 (hξ : w970193 ζ ξ κ) (w512847 : w369767 fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : w364013 a) {T C : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)} (hT : ∀ i j, i < j → T i j = 0)
    (w000959 : ∀ i, IsUnit (T i i)) (hC : IsUnit C.det) : ξ Z (T * C) a = ξ Z C a := by
  classical
  let e : Fin (r + 1) → Fin (r + 1) → v608917 p := fun i j => ↑(w000959 i).unit⁻¹ * T i j
  let V : Finset (Fin (r + 1)) → Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p) := fun s =>
    Matrix.of fun i => if i ∈ s then C i + ∑ γ ∈ Finset.univ.filter (· < i), e i γ • C γ else C i
  have w045080 : ∀ s i, i ∈ s → V s i = C i + ∑ γ ∈ Finset.univ.filter (· < i), e i γ • C γ :=
    fun s i h => by simp only [V]; exact if_pos h
  have w586479 : ∀ s i, i ∉ s → V s i = C i := fun s i h => by simp only [V]; exact if_neg h
  have key : ∀ s : Finset (Fin (r + 1)), (V s).det = C.det ∧ ξ Z (V s) a = ξ Z C a := by
    intro s
    refine Finset.induction_on_min s ?_ ?_
    · have h0 : V ∅ = C := by
        ext i l
        rw [w586479 ∅ i (Finset.notMem_empty i)]
      rw [h0]
      exact ⟨rfl, rfl⟩
    · intro α s w159613 ih
      have hα : α ∉ s := fun h => lt_irrefl α (w159613 α h)
      have e1 : V (insert α s) = (V s).updateRow α ((V s) α +
          ∑ γ ∈ Finset.univ.filter (· < α), e α γ • (V s) γ) := by
        ext i : 1
        rcases eq_or_ne i α with rfl | hi
        · rw [Matrix.updateRow_self, w045080 _ i (Finset.mem_insert_self i s), w586479 s i hα]
          have hsum : ∑ γ ∈ Finset.univ.filter (· < i), e i γ • V s γ =
              ∑ γ ∈ Finset.univ.filter (· < i), e i γ • C γ :=
            Finset.sum_congr rfl fun γ hγ => by
              rw [w586479 s γ fun h => lt_asymm (Finset.mem_filter.1 hγ).2 (w159613 γ h)]
          rw [hsum]
        · rw [Matrix.updateRow_ne hi]
          by_cases hs : i ∈ s
          · rw [w045080 _ i (Finset.mem_insert_of_mem hs), w045080 s i hs]
          · rw [w586479 _ i (by simp [hi, hs]), w586479 s i hs]
      obtain ⟨hd, hx⟩ := ih
      obtain ⟨hd', hx'⟩ := w624038 hξ w512847 ha (w := V s) (by rw [hd]; exact hC) α (e α) _
        fun γ hγ => (Finset.mem_filter.1 hγ).2
      exact ⟨by rw [e1, hd', hd], by rw [e1, hx', hx]⟩
  obtain ⟨hfd, hfin⟩ := key Finset.univ
  have w807069 : T * C = Matrix.of fun i l => T i i * V Finset.univ i l := by
    ext i l
    rw [Matrix.mul_apply, Matrix.of_apply, w045080 _ i (Finset.mem_univ i), Pi.add_apply, Finset.sum_apply,
      mul_add, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i)]
    have hA : ∑ j ∈ Finset.univ.filter (fun j => ¬ j < i), T i j * C j l = T i i * C i l := by
      refine Finset.sum_eq_single_of_mem i (by simp) fun j hj hji => ?_
      have : i < j := lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2) (Ne.symm hji)
      rw [hT i j this, zero_mul]
    have hB : ∑ γ ∈ Finset.univ.filter (· < i), T i i * (e i γ • C γ) l =
        ∑ j ∈ Finset.univ.filter (· < i), T i j * C j l := by
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [e, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
    rw [hA, hB, add_comm]
  calc ξ Z (T * C) a = ξ Z (Matrix.of fun i l => T i i * V Finset.univ i l) a := by rw [w807069]
    _ = ξ Z (V Finset.univ) a := hξ.unit Z _ a (fun i => T i i) w512847 (w751080 (by rw [hfd]; exact hC)) w000959
    _ = ξ Z C a := hfin

theorem w895512 {f : ℕ → ℝ≥0} (hf : Antitone f) (l : ℕ) : ∀ n : ℕ,
    ∑ j ∈ Finset.range n, (if l ≤ j then f j - f (j + 1) else 0) = f l - f (max l n)
  | 0 => by rw [Finset.sum_range_zero, max_eq_left (Nat.zero_le l), tsub_self]
  | n + 1 => by
    rw [Finset.sum_range_succ, w895512 hf l n]
    by_cases h : l ≤ n
    · rw [if_pos h, max_eq_right h, max_eq_right (by omega : l ≤ n + 1)]
      exact tsub_add_tsub_cancel (hf h) (hf (Nat.le_succ n))
    · rw [if_neg h, max_eq_left (by omega : n ≤ l), max_eq_left (by omega : n + 1 ≤ l), tsub_self, add_zero]

theorem w606286 {m : ℕ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : w228431 (m + 1) c) (i : Fin (r + 1)) (l : ℕ) :
    w357961.w075803.w499190 (fun j : Fin (m + 1) => v133105 (m + 1) c (i, j)) l = c i l := by
  have h := w895512 (hc.1 i) l (m + 1)
  rw [hc.2 i (max l (m + 1)) (le_max_right l (m + 1)), tsub_zero] at h
  exact (Fin.sum_univ_eq_sum_range (fun j => if l ≤ j then c i j - c i (j + 1) else 0) (m + 1)).trans h

theorem w730370 {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) :
    ∃ μ ∈ v383305 p, 0 < w868153 U μ := by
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

theorem w053789 {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) {m : ℕ}
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : w228431 (m + 1) c) (hfc : w518834 p (w908345 c U)) :
    w364013 (v133105 (m + 1) c) := by
  intro α γ w695666 k
  rw [w606286 hc, w606286 hc]
  obtain ⟨μ, hμ, hpos⟩ := w730370 hUI ok
  have h := w259843 hfc w695666 k μ hμ
  simp only [w908345, Pi.smul_apply, smul_eq_mul] at h
  exact le_of_mul_le_mul_right h hpos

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

end w920300.w047857.w511046

namespace w920300.w047857.w836249
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w296662 w920300.w047857 w920300.w047857.w137077 w920300.w047857.w511046

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : w672285 W (m + 1)} {Z : Fin (r + 1) → w131897 → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem w341731 (hUI : U ⊆ v383305 p) (hξ : w092834 S U lam m ξ) (hc : w228431 (m + 1) c)
    {c' : Fin (r + 1) → ℕ → ℝ≥0} (hc' : w228431 (m + 1) c') (w512847 : w369767 fun ω α => Z α ω)
    {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)} (hw : w012146 w) :
    w530770 (ξ Z w (v133105 (m + 1) c)) (ξ Z w (v133105 (m + 1) c')) = w183652 p (m + 1) (w908345 c U) (w908345 c' U) := by
  rw [hξ.2.gram Z w _ _ w512847 hw, Fintype.sum_prod_type]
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
  rw [w889402 (m + 1) (fun i => (c α i : ℝ)) (fun i => (c' α i : ℝ))
    (by simp [hc.2 α (m + 1) le_rfl]) (by simp [hc'.2 α (m + 1) le_rfl])]
  simp only [w883580.Cone.v376252, w908345, w883580.Cone.w643795.w221163, w883580.Cone.w643795.w533796 hUI,
    w883580.Cone.w643795.w571191]
  rw [Finset.sum_mul]

theorem w307697 (hU : IsOpen U) (hUI : U ⊆ v383305 p) (ok : v364617 p (w868153 U) lam) (hξ : w092834 S U lam m ξ)
    (hc : w228431 (m + 1) c) (hfc : w518834 p (w908345 c U)) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : w228431 (m + 1) y) (hfy : w518834 p (w908345 y U))
    (w512847 : w369767 fun ω α => Z α ω) {x : v608917 p} {v : ℤ} (hxv : IsUnit (x - (v : v608917 p))) :
    w530770 (w085783 S (m + 1) (w908345 y U) (fun ω α => Z α ω) v) (ξ Z (w846005 r x) (v133105 (m + 1) c)) =
      w362081 p (m + 1) (w908345 y U) (w908345 c U) := by
  classical
  obtain ⟨C, T₁, T₂, hC, h1, h2, w857782, w356436, w944431, w978585⟩ := w040101 r x (v : v608917 p) hxv
  have hE : w369767 fun ω => w786356 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) := w954222 w512847 _
  have w167635 : ∀ α ω, w786356 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α =
      ∑ β, (((w846005 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) * Z β ω := by
    intro α ω
    simp only [w786356, Matrix.mulVec, dotProduct, w846005]
    push_cast
    rfl
  have hL : (fun α ω => w786356 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α) =
      fun α ω => ∑ β, (((w846005 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) *
        Z β ω := by
    funext α ω
    exact w167635 α ω
  have w161208 : w369767 fun ω α => ∑ β, (((w846005 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
      ZMod (p ^ (m + 1))) * Z β ω := by
    have e : (fun ω α => ∑ β, (((w846005 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
        ZMod (p ^ (m + 1))) * Z β ω) = fun ω => w786356 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) := by
      funext ω α
      exact (w167635 α ω).symm
    rw [e]
    exact hE
  have hM : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (v608917 p)) *
      (w846005 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ).map (Int.cast : ℤ → v608917 p) = w846005 r (v : v608917 p) := by
    rw [Matrix.one_mul]
    ext i l
    simp only [Matrix.map_apply, w846005]
    push_cast
    rfl
  have w434411 : w085783 S (m + 1) (w908345 y U) (fun ω α => Z α ω) v = ξ Z (w846005 r (v : v608917 p)) (v133105 (m + 1) y) :=
    calc w085783 S (m + 1) (w908345 y U) (fun ω α => Z α ω) v
        = S.v248192 (w868153 U) (m + 1) (fun α ω => w786356 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α)
            (v133105 (m + 1) y) := w382380 S hy hU hUI hE
      _ = ξ (fun α ω => w786356 ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α) 1 (v133105 (m + 1) y) :=
          (hξ.2.base _ _ hE).symm
      _ = ξ (fun α ω => ∑ β, (((w846005 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
            ZMod (p ^ (m + 1))) * Z β ω) 1 (v133105 (m + 1) y) := by rw [hL]
      _ = ξ Z (1 * (w846005 r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ).map (Int.cast : ℤ → v608917 p))
            (v133105 (m + 1) y) :=
          hξ.2.pull Z _ 1 _ w512847 w161208 (w751080 (by rw [Matrix.det_one]; exact isUnit_one))
      _ = ξ Z (w846005 r (v : v608917 p)) (v133105 (m + 1) y) := by rw [hM]
  have e2 : w846005 r x = T₂.submatrix Fin.rev Fin.rev * C.submatrix Fin.rev id := by
    refine Matrix.ext fun i l => ?_
    have h := congrFun (congrFun h2 (Fin.rev i)) l
    simp only [Matrix.submatrix_apply, id, Fin.rev_rev, Matrix.mul_apply] at h ⊢
    rw [h]
    exact Fintype.sum_equiv Fin.revPerm (fun k => T₂ (Fin.rev i) k * C k l)
      (fun j => T₂ (Fin.rev i) (Fin.rev j) * C (Fin.rev j) l) (fun k => by simp)
  have hC' : IsUnit (C.submatrix Fin.rev id).det := by
    have h := congrArg Matrix.det e2
    rw [w507908, Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_right (h ▸ isUnit_one)
  have w436782 : w228431 (m + 1) fun i => c (Fin.rev i) := ⟨fun i => hc.1 _, fun i j hj => hc.2 _ j hj⟩
  have w693142 : ξ Z (w846005 r x) (v133105 (m + 1) c) = ξ Z C (v133105 (m + 1) fun i => c (Fin.rev i)) := by
    rw [e2, w430153 (T := T₂.submatrix Fin.rev Fin.rev) (C := C.submatrix Fin.rev id) hξ.2 w512847 (w053789 hUI ok hc hfc) (fun i j hij => w944431 (Fin.rev_lt_rev.mpr hij))
      (fun i => w978585 _) hC']
    have hs := hξ.2.sub Z C Fin.revPerm.toEmbedding (v133105 (m + 1) fun i => c (Fin.rev i)) w512847 (w751080 hC)
      (fun q hq => (hq ⟨Fin.rev q.1, by simp⟩).elim)
    have hw : (fun q : Fin (r + 1) × Fin (m + 1) =>
        v133105 (m + 1) (fun i => c (Fin.rev i)) (Fin.revPerm.toEmbedding q.1, q.2)) = v133105 (m + 1) c := by
      funext q
      simp [v133105]
    rw [hw] at hs
    exact hs.symm
  rw [w434411, h1, w430153 (T := T₁) (C := C) hξ.2 w512847 (w053789 hUI ok hy hfy)
    (fun i j hij => w857782 (OrderDual.toDual_lt_toDual.mpr hij)) w356436 hC, w693142,
    w341731 S hUI hξ hy w436782 w512847 (w751080 hC)]
  rfl

end w920300.w047857.w836249
