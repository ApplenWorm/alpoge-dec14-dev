module
public import P.M26065
public import P.M82320
public import P.M47090
public import P.M95471
public import P.M05742
public import P.M22007

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w322900
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter w920300.v359527

def w791366 (g : w566519) (f : ℕ → ℕ) (r m k : ℕ) : Fin 3 → Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0 :=
  Fin.cons (fun α => w929982 g f r m α) fun _ => fun α => w557181 g f r k α

theorem w062001 (g : w566519) (f : ℕ → ℕ) (r m k : ℕ) :
    w791366 g f r m k 0 = fun α => w929982 g f r m α := rfl

theorem w518489 (g : w566519) (f : ℕ → ℕ) (r m k : ℕ) :
    w791366 g f r m k 1 = fun α => w557181 g f r k α := rfl

theorem w702703 (g : w566519) (f : ℕ → ℕ) (r m k : ℕ) :
    w791366 g f r m k 2 = fun α => w557181 g f r k α := rfl

theorem w018753 {P a b : ℕ} (ha : a < P) (hb : b < P) (h : ((a : ZMod P)) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

theorem w501235 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (t : ℝ≥0) : w849085 n (t • a) := by
  obtain ⟨h1, ⟨B, h2⟩, h3, h4⟩ := ha
  refine ⟨fun j => by rw [Pi.smul_apply]; exact (h1 j).const_smul _, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_,
    fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h2 j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h3 j μ) (by positivity)
  · rw [Pi.smul_apply, h4 j hj, _root_.smul_zero]

open Classical in
theorem w410292 {w : w883580.w178017} {g : w566519} {f : ℕ → ℕ} {n r m k : ℕ} (w062960 : m + k = r) (hn : 1 ≤ n)
    {ϖ : ℝ≥0} (hϖ : ϖ ≠ 0) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (w518737 : r < (P : ℕ))
    (w789783 : v795985.w533285 (P : ℕ) n ϖ (w710799 g f)) (w532384 : ∀ j μ, w501028 g f j μ = v795985.v777704 (w710799 g f) j μ)
    (hst : ∀ i α, w849085 n (w791366 g f r m k i α))
    (E : w131897 → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (hE : w369767 E) :
    w967363 n ϖ m k g f P (w751062 k m E) = (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
            v812354 (P : ℕ) (Finset.univ.image fun i => v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
              (v173046.w726541 (w := w) P n ![0, 1, 2] w071925 ϖ (fun i => w364621 (w071925 i)) 0 (w791366 g f r m k) E)
              (v173046.w917994 (P : ℕ) (1, 0))) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  set Z : w131897 → Fin (r + 1) → ZMod ((P : ℕ) ^ n) := fun o l => E o ((), l) with w508491
  have w512847 : w369767 Z :=
    w357961.w080701.w063112.w523873 hE (Equiv.arrowCongr (Equiv.punitProd (Fin (r + 1))) (Equiv.refl _))
  have hc : (3 : ℝ≥0) * (((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ = ϖ⁻¹ := by
    rw [mul_inv, ← mul_assoc, Nat.cast_ofNat, mul_inv_cancel₀ (by norm_num), one_mul]
  rw [smul_smul, hc]
  unfold w967363
  rw [dif_pos h7]
  have hsub := v795985.w279960 (w.sys P h7) w.w012600 w518737 hn w789783 w062960 w512847 (ϖ := ϖ)
  rw [show (fun o (i : Fin (m + 1)) => w751062 k m E o ((), i)) = fun ω => v795985.v121055 r k m (Z ω) from rfl, hsub]
  have hP2 : (P : ℕ) ≠ 2 := by omega
  have w102701 : (Finset.univ.image fun i => v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      {((0 : ZMod P) : OnePoint (ZMod P)), ((1 : ZMod P) : OnePoint (ZMod P)), ((2 : ZMod P) : OnePoint (ZMod P))} := by
    ext u
    simp [Fin.exists_fin_succ, v617641.v500975, eq_comm]
  have w167635 : v173046.w917994 (P : ℕ) (1, 0) = OnePoint.infty := by
    simp [v173046.w917994]
  have hn3 : v795985.w592841 (P : ℕ) = {((-1 : ZMod P) : OnePoint (ZMod P)), ((-2 : ZMod P) : OnePoint (ZMod P)),
      OnePoint.infty} := by
    unfold v795985.w592841
    simp [v617641.v500975]
  have h0 : v617641.v500975 (P : ℕ) (some 0) = ((0 : ZMod P) : OnePoint (ZMod P)) := by
    simp [v617641.v500975]
  have hch : ∀ j u : Fin 3, v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) j)) =
      v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) → j = u := by
    intro j u h
    simp only [v617641.v500975, OnePoint.some_eq_iff] at h
    have h' : (((![0, 1, 2] : Fin 3 → ℕ) j : ℕ) : ZMod P) = (((![0, 1, 2] : Fin 3 → ℕ) u : ℕ) : ZMod P) := by
      fin_cases j <;> fin_cases u <;> simpa using h
    have hlt : ∀ v : Fin 3, (![0, 1, 2] : Fin 3 → ℕ) v < (P : ℕ) := by
      intro v; fin_cases v <;> simp <;> omega
    have := w018753 (hlt j) (hlt u) h'
    fin_cases j <;> fin_cases u <;> simp_all
  have w833458 : ∀ u : Fin 3, v173046.w726541 (w := w) P n ![0, 1, 2] w071925 ϖ (fun i => w364621 (w071925 i)) 0
      (w791366 g f r m k) E (v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u))) =
      (ϖ * w364621 (w071925 u)) • w497057 (w.sys P h7) n (v173046.w040076 0 (w791366 g f r m k u) ()) Z (w071925 u) := by
    intro u
    have hex : ∃ i, v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)) =
        v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) := ⟨u, rfl⟩
    unfold v173046.w726541
    rw [dif_pos hex]
    have hcu := hch _ _ hex.choose_spec
    rw [hcu]
    simp only [Pi.zero_apply]
    unfold v173046.w720366
    rw [dif_pos h7, Finset.univ_unique, w068635]
  have w018201 : ∀ u : Fin 3, u ≠ 0 → ((ϖ * w364621 (w071925 u)) • v173046.w040076 (r := r) 0 (w791366 g f r m k u) () :
      w228079 r) = v795985.w687120 r k (ϖ • v795985.w683893 (m := m) (fun i => 3 * (m - i)) (w710799 g f)) := by
    intro u hu
    funext i j μ
    have hi := i.isLt
    have hu' : w791366 g f r m k u = fun α => w557181 g f r k α := by
      fin_cases u
      · exact absurd rfl hu
      · rfl
      · rfl
    have hcu : w364621 (w071925 u) = 3 := by
      fin_cases u
      · exact absurd rfl hu
      · rfl
      · rfl
    rw [hu', hcu]
    · by_cases hik : (i : ℕ) < k
      · have h1 : ¬ (k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m) := fun h => by omega
        simp only [v173046.w040076, Pi.smul_apply, smul_eq_mul, w557181, if_pos hik, v795985.w687120, dif_neg h1,
          Pi.zero_apply, mul_zero]
      · have h1 : k ≤ (i : ℕ) ∧ (i : ℕ) - k ≤ m := ⟨by omega, by omega⟩
        simp only [v173046.w040076, Pi.smul_apply, smul_eq_mul, w557181, if_neg hik, v795985.w687120, dif_pos h1,
          v795985.w683893, nsmul_eq_mul, w532384, add_zero]
        rw [show m - ((i : ℕ) - k) = r - (i : ℕ) by omega]
        simp
        push_cast
        ring
  have w216955 : ((ϖ * w364621 (w071925 0)) • v173046.w040076 (r := r) 0 (w791366 g f r m k 0) () : w228079 r) =
      ϖ • v795985.w683893 (m := r) (fun i => if (i : ℕ) ≤ m then 4 * (r - i) else 0) (w710799 g f) := by
    funext i j μ
    simp only [w062001]
    by_cases w588651 : (i : ℕ) ≤ m
    · simp only [v173046.w040076, Pi.smul_apply, smul_eq_mul, w929982, if_neg (not_lt.mpr w588651), if_pos w588651,
        v795985.w683893, nsmul_eq_mul, w532384, add_zero, w364621, w071925]
      simp
      push_cast
      ring
    · have hmi : m < (i : ℕ) := by omega
      simp only [v173046.w040076, Pi.smul_apply, smul_eq_mul, w929982, if_pos hmi, if_neg w588651,
        v795985.w683893, Pi.zero_apply, mul_zero, zero_smul]
  have hT : ∀ u : Fin 3, w192414 n (v173046.w040076 (r := r) 0 (w791366 g f r m k u) ()) :=
    fun u i => w501235 (hst u ((), i)) _
  have w462342 : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ ((-2 : ZMod P) : OnePoint (ZMod P)) := by
    intro h
    have h' : (-1 : ZMod P) = -2 := OnePoint.coe_injective h
    have h'' : (1 : ZMod P) = 0 := by linear_combination h'
    exact one_ne_zero h''
  rw [w102701, w167635, v173046.w935942 (P : ℕ) hP2 _ _ ?_ ?_ ?_, hn3, h0]
  · rw [show ((2 : ZMod P) : OnePoint (ZMod P)) = v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 2)) by
      simp [v617641.v500975], w833458 2, ← w802653 (w.sys P h7) (hT 2) _ w512847, w018201 2 (by decide)]
    unfold v795985.w741632
    simp [v617641.v500975, w462342]
    rfl
  · rw [show ((1 : ZMod P) : OnePoint (ZMod P)) = v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 1)) by
      simp [v617641.v500975], w833458 1, ← w802653 (w.sys P h7) (hT 1) _ w512847, w018201 1 (by decide)]
    unfold v795985.w741632
    simp [v617641.v500975]
    rfl
  · rw [show ((0 : ZMod P) : OnePoint (ZMod P)) = v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 0)) by
      simp [v617641.v500975], w833458 0, ← w802653 (w.sys P h7) (hT 0) _ w512847, w216955]
    unfold v795985.w741632
    simp [v617641.v500975]
    rfl


theorem w695263 {Θ T : ℝ} (hΘ : 0 ≤ Θ) (h : Θ ^ 3000 ≤ T) : Θ ^ 3 ≤ T ^ (1 / 1000 : ℝ) := by
  have h1 : (Θ ^ 3) ^ (1000 : ℕ) ≤ T := by rw [← pow_mul]; simpa using h
  calc Θ ^ 3 = ((Θ ^ 3) ^ (1000 : ℕ)) ^ ((1000 : ℕ) : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
    _ ≤ T ^ ((1000 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = T ^ (1 / 1000 : ℝ) := by norm_num

theorem w702392 (sc : w816080) (h2 : 2 ≤ sc.T ^ (1 / 1000 : ℝ)) :
    w648824.v670591 sc 5 ≤ w648824.v670591 sc 6 / 2 := by
  have w404670 : 0 < sc.T := by linarith [sc.w487912]
  have w857782 : 1 ≤ sc.T := by linarith [sc.w487912]
  have hsplit : w648824.v670591 sc 5 = w648824.v670591 sc 6 * (sc.T ^ ((1 / 3 : ℝ) ^ 5 - (1 / 3 : ℝ) ^ 6))⁻¹ := by
    unfold w648824.v670591
    rw [← Real.rpow_neg w404670.le, ← Real.rpow_add w404670]
    congr 1
    ring
  have w619423 : 2 ≤ sc.T ^ ((1 / 3 : ℝ) ^ 5 - (1 / 3 : ℝ) ^ 6) :=
    h2.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))
  have w911673 : 0 ≤ w648824.v670591 sc 6 := by unfold w648824.v670591; positivity
  rw [hsplit, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ w911673
  exact inv_anti₀ (by norm_num) w619423

theorem w636535 {Θ T : ℝ} (hΘ : 100 ≤ Θ) (h : Θ ^ 3000 ≤ T) : 10000 * Θ ≤ T ^ (1 / 1000 : ℝ) := by
  have h3 := w695263 (by linarith) h
  have h2 : (100 : ℝ) ^ 2 ≤ Θ ^ 2 := by nlinarith
  have h4 : Θ ^ 3 = Θ ^ 2 * Θ := by ring
  nlinarith

theorem w000856 (g : w566519) {i j : ℕ} (h : i ≠ j) : Disjoint (g.w158275 i) (g.w158275 j) := by
  wlog hij : i < j generalizing i j
  · exact (this (Ne.symm h) (lt_of_le_of_ne (not_lt.mp hij) (Ne.symm h))).symm
  rw [Set.disjoint_left]
  intro μ h1 h2
  simp only [w566519.w158275, Set.mem_Ioc] at h1 h2
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hij
  have : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (j * g.η) := by
    apply mul_le_mul_of_nonneg_left _ g.w751549.le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hij' g.w890138.le
  linarith [h1.2, h2.1]

theorem w601533 (g : w566519) (f : ℕ → ℕ) {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ}
    (hμ : μ ∈ g.w158275 i₀) : w710799 g f μ = f i₀ := by
  classical
  unfold w710799
  rw [Finset.sum_eq_single i₀ (fun i _ w713276 => by
      have hni : μ ∉ g.w158275 i := fun h => Set.disjoint_left.mp (w000856 g w713276) h hμ
      simp [hni])
    (fun h => absurd (Finset.mem_range.mpr hi₀) h)]
  simp [hμ]

theorem w673392 (g : w566519) (f : ℕ → ℕ) {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.w158275 i) :
    w710799 g f μ = 0 := by
  classical
  unfold w710799
  exact Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.mp hi)]

theorem w845175 (g : w566519) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) :
    w501028 g f j μ = v795985.v777704 (w710799 g f) j μ := by
  classical
  by_cases h : ∃ i₀ < g.K, μ ∈ g.w158275 i₀
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [v795985.v777704, w601533 g f hi₀ hμ]
    unfold w501028
    rw [Finset.sum_eq_single i₀ (fun i _ w713276 => by
        have hni : μ ∉ g.w158275 i := fun h => Set.disjoint_left.mp (w000856 g w713276) h hμ
        simp [hni])
      (fun h => absurd (Finset.mem_range.mpr hi₀) h)]
    simp [hμ]
  · simp only [not_exists, not_and] at h
    rw [v795985.v777704, w673392 g f h]
    unfold w501028
    simp only [Nat.not_lt_zero, ↓reduceIte]
    exact Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.mp hi)]

theorem w615136 (g : w566519) (f : ℕ → ℕ) {N : ℕ} (hf : ∀ i, f i ≤ N) (μ : ℝ) :
    w710799 g f μ ≤ N := by
  by_cases h : ∃ i₀ < g.K, μ ∈ g.w158275 i₀
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [w601533 g f hi₀ hμ]
    exact hf i₀
  · simp only [not_exists, not_and] at h
    rw [w673392 g f h]
    exact Nat.zero_le _

theorem w035634 (g : w566519) (f : ℕ → ℕ) {N : ℕ} (hf : ∀ i, f i ≤ N) : w849085 N (w501028 g f) := by
  classical
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold w501028
    refine Finset.measurable_sum _ fun i _ => ?_
    by_cases hc : j < f i
    · simp only [hc, ↓reduceIte]
      exact measurable_one.indicator measurableSet_Ioc
    · simp only [hc, ↓reduceIte]
      exact measurable_const
  · rw [w845175]
    unfold v795985.v777704
    split_ifs <;> simp
  · rw [w845175, w845175]
    unfold v795985.v777704
    split_ifs with h1 h2 <;> first | (exfalso; omega) | simp
  · funext μ
    rw [w845175]
    unfold v795985.v777704
    have := w615136 g f hf μ
    simp [show ¬ j < w710799 g f μ by omega]

theorem w454974 (g : w566519) (f : ℕ → ℕ) (r m k : ℕ) (i : Fin 3) (α : Unit × Fin (r + 1)) :
    w791366 g f r m k i α = 0 ∨ w791366 g f r m k i α = w501028 g f := by
  fin_cases i
  · show w929982 g f r m α = 0 ∨ w929982 g f r m α = w501028 g f
    unfold w929982
    split_ifs <;> simp
  · show w557181 g f r k α = 0 ∨ w557181 g f r k α = w501028 g f
    unfold w557181
    split_ifs <;> simp
  · show w557181 g f r k α = 0 ∨ w557181 g f r k α = w501028 g f
    unfold w557181
    split_ifs <;> simp

end w920300.w322900
