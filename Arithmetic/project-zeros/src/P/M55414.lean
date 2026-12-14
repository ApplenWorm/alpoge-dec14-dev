module
public import P.M26065
public import P.M82320
public import P.M47090
public import P.M05742

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527.w134787
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter w920300.v359527

variable {w : w883580.w178017}

private lemma w458670 {g : w566519} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.w158275 i) (hj : μ ∈ g.w158275 j) : i = j := by
  have key : ∀ {a b : ℕ}, μ ∈ g.w158275 a → μ ∈ g.w158275 b → a ≤ b := by
    intro a b ha hb
    simp only [w566519.w158275, Set.mem_Ioc] at ha hb
    have h1 : g.β * Real.exp (a * g.η) < g.β * Real.exp ((b + 1) * g.η) := lt_of_lt_of_le ha.1 hb.2
    have h2 : Real.exp (a * g.η) < Real.exp ((b + 1) * g.η) := lt_of_mul_lt_mul_left h1 g.w751549.le
    have h3 : (a : ℝ) * g.η < (b + 1) * g.η := Real.exp_lt_exp.mp h2
    have h4 : (a : ℝ) < b + 1 := lt_of_mul_lt_mul_right h3 g.w890138.le
    have h5 : a < b + 1 := by exact_mod_cast h4
    omega
  exact le_antisymm (key hi hj) (key hj hi)

private lemma w082736 {g : w566519} {f : ℕ → ℕ} {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.w158275 i₀)
    (j : ℕ) : w501028 g f j μ = if j < f i₀ then 1 else 0 := by
  unfold w501028
  rw [Finset.sum_eq_single i₀]
  · split_ifs <;> simp [hμ]
  · intro i _ w713276
    have hn : μ ∉ g.w158275 i := fun h => w713276 (w458670 h hμ)
    split_ifs <;> simp [hn]
  · intro h
    exact absurd (Finset.mem_range.mpr hi₀) h

private lemma w790212 {g : w566519} {f : ℕ → ℕ} {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.w158275 i) (j : ℕ) :
    w501028 g f j μ = 0 := by
  unfold w501028
  refine Finset.sum_eq_zero fun i hi => ?_
  have hn := h i (Finset.mem_range.mp hi)
  split_ifs <;> simp [hn]

private lemma w811606 {g : w566519} {f : ℕ → ℕ} {i₀ : ℕ} (hi₀ : i₀ < g.K) {μ : ℝ} (hμ : μ ∈ g.w158275 i₀) :
    w710799 g f μ = f i₀ := by
  unfold w710799
  rw [Finset.sum_eq_single i₀]
  · simp [hμ]
  · intro i _ w713276
    have hn : μ ∉ g.w158275 i := fun h => w713276 (w458670 h hμ)
    simp [hn]
  · intro h
    exact absurd (Finset.mem_range.mpr hi₀) h

private lemma w786138 {g : w566519} {f : ℕ → ℕ} {μ : ℝ} (h : ∀ i < g.K, μ ∉ g.w158275 i) :
    w710799 g f μ = 0 := by
  unfold w710799
  refine Finset.sum_eq_zero fun i hi => ?_
  simp [h i (Finset.mem_range.mp hi)]

private lemma w048691 (g : w566519) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) :
    v795985.v777704 (w710799 g f) j μ = w501028 g f j μ := by
  by_cases h : ∃ i < g.K, μ ∈ g.w158275 i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [w082736 hi₀ hμ, v795985.v777704, w811606 hi₀ hμ]
  · push_neg at h
    rw [w790212 h, v795985.v777704, w786138 h]
    simp

private lemma w334869 (g : w566519) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : w501028 g f j μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.w158275 i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [w082736 hi₀ hμ]
    split_ifs <;> simp
  · push_neg at h
    rw [w790212 h]
    exact zero_le_one

private lemma w065880 (g : w566519) {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, f i ≤ n) : w849085 n (w501028 g f) := by
  refine ⟨fun j => ?_, ⟨1, w334869 g f⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold w501028
    refine Finset.measurable_sum _ fun i _ => ?_
    split_ifs
    · exact measurable_const.indicator (show MeasurableSet (g.w158275 i) from measurableSet_Ioc)
    · exact measurable_const
  · unfold w501028
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h1 h2 <;> first | exact le_rfl | positivity | (exfalso; omega)
  · funext μ
    unfold w501028
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ¬ j < f i := by have := hf i; omega
    simp [this]

private lemma w491507 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (c : ℝ≥0) : w849085 n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hmono, hz⟩ := ha
  refine ⟨fun j => ?_, ⟨c * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact measurable_const.mul (hm j)
  · simpa [Pi.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left (hB j μ) (zero_le : (0 : ℝ≥0) ≤ c)
  · simpa [Pi.smul_apply, smul_eq_mul] using mul_le_mul_of_nonneg_left (hmono j μ) (zero_le : (0 : ℝ≥0) ≤ c)
  · funext μ
    simp [Pi.smul_apply, hz j hj]

private lemma w075384 {P a b : ℕ} (ha : a < P) (hb : b < P) (h : ((a : ZMod P)) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

open Classical in
theorem w203539 (g : w566519) (f : ℕ → ℕ) {n : ℕ} (w044520 : ∀ i, f i ≤ n) (m k : ℕ) {ϖ : ℝ≥0} (hϖ : 0 < ϖ)
    (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {E : w131897 → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)} (hE : w369767 E) :
    w967363 (w := w) n ϖ m k g f P E = (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
      v812354 (P : ℕ) (Finset.univ.image fun i => v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
        (v173046.w726541 (w := w) (r := m) P n (![0, 1, 2] : Fin 3 → ℤ) w071925 ϖ (fun i => w364621 (w071925 i))
          (fun i => w794213 k (w071925 i)) (fun _ _ => w501028 g f) E)
        (v173046.w917994 (P : ℕ) (1, 0))) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 : 7 ≤ (P : ℕ) := hP
  set Z : w131897 → Fin (m + 1) → ZMod ((P : ℕ) ^ n) := fun o l => E o ((), l) with w508491
  have w512847 : w369767 Z :=
    w357961.w080701.w063112.w523873 hE (Equiv.arrowCongr (Equiv.punitProd (Fin (m + 1))) (Equiv.refl _))
  have hc : (3 : ℝ≥0) * (((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ = ϖ⁻¹ := by
    rw [mul_inv, ← mul_assoc, Nat.cast_ofNat, mul_inv_cancel₀ (by norm_num), one_mul]
  rw [smul_smul, hc]
  unfold w967363
  rw [dif_pos h7]
  unfold v795985.v475459
  have hP2 : (P : ℕ) ≠ 2 := by omega
  have w102701 : (Finset.univ.image fun i => v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      {((0 : ZMod P) : OnePoint (ZMod P)), ((1 : ZMod P) : OnePoint (ZMod P)),
        ((2 : ZMod P) : OnePoint (ZMod P))} := by
    ext u
    simp [Fin.exists_fin_succ, v617641.v500975, eq_comm]
  have w167635 : v173046.w917994 (P : ℕ) (1, 0) = OnePoint.infty := by
    simp [v173046.w917994]
  have hn3 : v795985.w592841 (P : ℕ) = {((-1 : ZMod P) : OnePoint (ZMod P)), ((-2 : ZMod P) : OnePoint (ZMod P)),
      OnePoint.infty} := by
    unfold v795985.w592841
    simp [v617641.v500975]
  have w333658 : v617641.v500975 (P : ℕ) (some 0) = ((0 : ZMod P) : OnePoint (ZMod P)) := by
    simp [v617641.v500975]
  have hch : ∀ j u : Fin 3, v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) j)) =
      v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) → j = u := by
    intro j u h
    simp only [v617641.v500975, OnePoint.some_eq_iff] at h
    have h' : (((![0, 1, 2] : Fin 3 → ℕ) j : ℕ) : ZMod P) = (((![0, 1, 2] : Fin 3 → ℕ) u : ℕ) : ZMod P) := by
      fin_cases j <;> fin_cases u <;> simpa using h
    have hlt : ∀ v : Fin 3, (![0, 1, 2] : Fin 3 → ℕ) v < (P : ℕ) := by
      intro v; fin_cases v <;> simp <;> omega
    have := w075384 (hlt j) (hlt u) h'
    fin_cases j <;> fin_cases u <;> simp_all
  have w833458 : ∀ u : Fin 3, v173046.w726541 (w := w) (r := m) P n ![0, 1, 2] w071925 ϖ (fun i => w364621 (w071925 i))
      (fun i => w794213 k (w071925 i)) (fun _ _ => w501028 g f) E
      (v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u))) =
      (ϖ * w364621 (w071925 u)) • w497057 (w.sys P h7) n
        (v173046.w040076 (r := m) (w794213 k (w071925 u)) (fun _ : Unit × Fin (m + 1) => w501028 g f) ()) Z
        (w071925 u) := by
    intro u
    have hex : ∃ i, v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)) =
        v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) u)) := ⟨u, rfl⟩
    unfold v173046.w726541
    rw [dif_pos hex]
    have hcu := hch _ _ hex.choose_spec
    rw [hcu]
    unfold v173046.w720366
    rw [dif_pos h7, Finset.univ_unique, w068635]
  have w732126 : ∀ u : Fin 3, u ≠ 0 → ((ϖ * w364621 (w071925 u)) •
      v173046.w040076 (r := m) (w794213 k (w071925 u)) (fun _ : Unit × Fin (m + 1) => w501028 g f) () : w228079 m) =
      ϖ • v795985.w683893 (m := m) (fun i => 3 * (m - i)) (w710799 g f) := by
    intro u hu
    have hcu : w364621 (w071925 u) = 3 ∧ w794213 k (w071925 u) = 0 := by
      fin_cases u
      · exact absurd rfl hu
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    rw [hcu.1, hcu.2]
    funext i j μ
    simp only [v173046.w040076, Pi.smul_apply, smul_eq_mul, v795985.w683893, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, w048691, add_zero]
    push_cast
    try simp only [w048691]
    ring
  have w216955 : ((ϖ * w364621 (w071925 0)) •
      v173046.w040076 (r := m) (w794213 k (w071925 0)) (fun _ : Unit × Fin (m + 1) => w501028 g f) () : w228079 m) =
      ϖ • v795985.w683893 (m := m) (fun i => 4 * (m - i + k)) (w710799 g f) := by
    have hcu : w364621 (w071925 0) = 4 ∧ w794213 k (w071925 0) = k := ⟨rfl, rfl⟩
    rw [hcu.1, hcu.2]
    funext i j μ
    simp only [v173046.w040076, Pi.smul_apply, smul_eq_mul, v795985.w683893, nsmul_eq_mul, Pi.mul_apply,
      Pi.natCast_apply, w048691]
    push_cast
    try simp only [w048691]
    ring
  have hT : ∀ u : Fin 3, w192414 n
      (v173046.w040076 (r := m) (w794213 k (w071925 u)) (fun _ : Unit × Fin (m + 1) => w501028 g f) ()) :=
    fun u i => w491507 (w065880 g w044520) _
  have w462342 : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ ((-2 : ZMod P) : OnePoint (ZMod P)) := by
    intro h
    have h' : (-1 : ZMod P) = -2 := OnePoint.coe_injective h
    have h'' : (1 : ZMod P) = 0 := by linear_combination h'
    exact one_ne_zero h''
  rw [w102701, w167635, v173046.w935942 (P : ℕ) hP2 _ _ ?_ ?_ ?_, hn3, w333658]
  · rw [show ((2 : ZMod P) : OnePoint (ZMod P)) = v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 2)) by
      simp [v617641.v500975], w833458 2, ← w802653 (w.sys P h7) (hT 2) _ w512847, w732126 2 (by decide)]
    unfold v795985.w741632
    simp [v617641.v500975, w462342]
    rfl
  · rw [show ((1 : ZMod P) : OnePoint (ZMod P)) = v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 1)) by
      simp [v617641.v500975], w833458 1, ← w802653 (w.sys P h7) (hT 1) _ w512847, w732126 1 (by decide)]
    unfold v795985.w741632
    simp [v617641.v500975]
    rfl
  · rw [show ((0 : ZMod P) : OnePoint (ZMod P)) = v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 0)) by
      simp [v617641.v500975], w833458 0, ← w802653 (w.sys P h7) (hT 0) _ w512847, w216955]
    unfold v795985.w741632
    simp [v617641.v500975]
    rfl

end w920300.v359527.w134787
