module

public import P.M26065
public import P.M82320
public import P.M47090
public import P.M05742
public import P.M22007

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v359527
open w883580 w357961 w357961.w080701 w903466 v767560 w920300.w047857 w920300.Filter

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

private lemma w984809 (g : w566519) (f : ℕ → ℕ) : v795985.v777704 (w710799 g f) = w501028 g f := by
  funext j μ
  by_cases h : ∃ i < g.K, μ ∈ g.w158275 i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [w082736 hi₀ hμ, v795985.v777704, w811606 hi₀ hμ]
  · push Not at h
    rw [w790212 h, v795985.v777704, w786138 h]
    simp

private lemma w334869 (g : w566519) (f : ℕ → ℕ) (j : ℕ) (μ : ℝ) : w501028 g f j μ ≤ 1 := by
  by_cases h : ∃ i < g.K, μ ∈ g.w158275 i
  · obtain ⟨i₀, hi₀, hμ⟩ := h
    rw [w082736 hi₀ hμ]
    split_ifs <;> simp
  · push Not at h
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

private lemma w415569 {w : w883580.w178017} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {sc : w816080} {τ' : ℝ} {y : w889322 w (∀ α, ZMod (q α))}
    {yp w107740 : ∀ P : Nat.Primes, (w131897 → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    {e e' : ℝ} (c : ℝ≥0) (h : v922859 sc τ' y yp e) (hc : 1 ≤ c) (he : 0 ≤ e) (hee : (c : ℝ) * e ≤ e')
    (hyp : ∀ P ∈ sc.ω.S, ∀ E : w131897 → σ → ZMod ((P : ℕ) ^ sc.n), w369767 E → c • yp P E = w107740 P E) :
    v922859 sc τ' (w889322.smul c y) w107740 e' := by
  intro X hX
  have hM := h X hX
  unfold v052466.w953472 at hM ⊢
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hee' : e ≤ e' := le_trans (by nlinarith) hee
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) (hM.trans hee')
  · intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 ?_⟩
    intro E hE hτ
    have hd := hQ E hE hτ
    rw [← hyp P hP.1 E hE]
    show dist (w.A.w420401 P (c • y.Y X)) ((w.core P).v133105 (c • yp P E)) ≤ e'
    rw [v746865.w817772, Core.w460046, w903466.v039638]
    exact le_trans (mul_le_mul_of_nonneg_left hd c.2) hee
  · intro P _ _
    exact sc.ω.nonneg P

private lemma w248579 {sc : w816080} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : 30 * w648824.v670591 sc 5 ≤ 17 * w648824.v670591 sc 6 := by
  unfold w648824.v670591
  have w404670 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  set x : ℝ := sc.T ^ (((729 : ℕ) : ℝ)⁻¹) with w099048
  have hx0 : 0 < x := Real.rpow_pos_of_pos w404670 _
  have w254762 : x ^ 729 = sc.T := Real.rpow_inv_natCast_pow w404670.le (by norm_num)
  have w911673 : sc.T ^ (-((1 / 3 : ℝ) ^ 6)) = x⁻¹ := by
    rw [Real.rpow_neg w404670.le, w099048]
    norm_num
  have h5 : sc.T ^ (-((1 / 3 : ℝ) ^ 5)) = (x ^ 3)⁻¹ := by
    rw [Real.rpow_neg w404670.le, w099048, ← Real.rpow_mul_natCast w404670.le]
    norm_num
  rw [h5, w911673]
  have hx2 : 2 ≤ x := by
    by_contra hlt
    push Not at hlt
    have h1 : x ^ 729 < 2 ^ 729 := pow_lt_pow_left₀ hlt hx0.le (by norm_num)
    rw [w254762] at h1
    have h2 : (2 : ℝ) ^ 729 < 10 ^ 5000 :=
      calc (2 : ℝ) ^ 729 ≤ 10 ^ 729 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ < 10 ^ 5000 := pow_lt_pow_right₀ (by norm_num) (by norm_num)
    exact absurd (lt_of_lt_of_le (h1.trans h2) hT) (lt_irrefl _)
  have w501123 : 4 ≤ x ^ 2 := by nlinarith
  have key : 30 * x ≤ 17 * x ^ 3 := by
    have hx3 : x ^ 3 = x * x ^ 2 := by ring
    rw [hx3]
    nlinarith [mul_le_mul_of_nonneg_left w501123 hx0.le]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hx0]
  linarith

private lemma w649052 {P : ℕ} (hP : 7 ≤ P) {a b : ℤ} (hab : a ≠ b) (h : |a - b| ≤ 2) :
    (a : ZMod P) ≠ (b : ZMod P) := by
  intro he
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at he
  have w713276 : 0 < |b - a| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hab))
  have hle := Int.le_of_dvd w713276 ((dvd_abs _ _).mpr he)
  rw [abs_sub_comm] at hle
  have : (7 : ℤ) ≤ P := by exact_mod_cast hP
  omega

private lemma w149907 {P : ℕ} (hP : 7 ≤ P) (a b : Fin 3)
    (h : v617641.v500975 P (some ((![0, 1, 2] : Fin 3 → ℤ) a)) = v617641.v500975 P (some ((![0, 1, 2] : Fin 3 → ℤ) b))) :
    a = b := by
  have h' := OnePoint.coe_injective h
  by_contra hab
  refine w649052 hP (w999859.ne hab) ?_ h'
  fin_cases a <;> fin_cases b <;> simp

open Classical in
private lemma w383864 {w : w883580.w178017} (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (g : w566519) (f : ℕ → ℕ)
    (w044520 : ∀ i, f i ≤ n) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (E : w131897 → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n))
    (hE : w369767 E) :
    (3 : ℝ≥0) • ((((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ •
      v812354 (P : ℕ) (Finset.univ.image fun i => v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)))
        (v173046.w726541 (w := w) P n ![0, 1, 2] w071925 ϖ (fun i => w364621 (w071925 i)) (fun i => w794213 k (w071925 i))
          (fun _ _ => w501028 g f) E) (v173046.w917994 (P : ℕ) (1, 0))) = w967363 (w := w) n ϖ m k g f P E := by
  have w512847 : w369767 (fun o (i : Fin (m + 1)) => E o ((), i)) := by
    let e : (Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) ≃ (Fin (m + 1) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := fun x i => x ((), i), invFun := fun y a => y a.2,
        left_inv := fun x => by funext a; rfl, right_inv := fun y => rfl }
    exact hE.comp (w546029 e)
  have w833458 : ∀ i : Fin 3, v173046.w726541 (w := w) P n ![0, 1, 2] w071925 ϖ (fun i => w364621 (w071925 i))
      (fun i => w794213 k (w071925 i)) (fun _ _ => w501028 g f) E
        (v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      w497057 (w.sys P hP) n ((ϖ * w364621 (w071925 i)) • v173046.w040076 (w794213 k (w071925 i)) (fun _ => w501028 g f) ())
        (fun o l => E o ((), l)) (w071925 i) := by
    intro i
    have hex : ∃ j, v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) j)) =
        v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i)) := ⟨i, rfl⟩
    unfold v173046.w726541
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    rw [w149907 hP _ _ hex.choose_spec]
    unfold v173046.w720366
    rw [dite_eq_left_of_eq_true (eq_true hP), Finset.univ_unique, w068635]
    have hT : w192414 n (v173046.w040076 (w794213 k (w071925 i)) (fun _ : Unit × Fin (m + 1) => w501028 g f) ()) :=
      fun l => w491507 (w065880 g w044520) _
    rw [w047857.w802653 (w.sys P hP) hT _ w512847]
  have h3 : (3 : ℝ≥0) * (((3 : ℕ) : ℝ≥0) * ϖ)⁻¹ = ϖ⁻¹ := by
    rw [mul_inv, ← mul_assoc]
    norm_num
  rw [smul_smul, h3]
  unfold w967363
  rw [dite_eq_left_of_eq_true (eq_true hP)]
  unfold v795985.v475459
  refine congrArg (fun x => ϖ⁻¹ • x) ?_
  have w181343 : (Finset.univ.image fun i : Fin 3 => v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) i))) =
      {((0 : ZMod P) : OnePoint (ZMod P)), ((1 : ZMod P) : OnePoint (ZMod P)),
        ((2 : ZMod P) : OnePoint (ZMod P))} := by
    ext x
    simp [v617641.v500975, Fin.exists_fin_succ, eq_comm]
  have w167635 : v173046.w917994 (P : ℕ) (1, 0) = OnePoint.infty := by simp [v173046.w917994]
  have hn3 : v795985.w592841 (P : ℕ) = {((-1 : ZMod P) : OnePoint (ZMod P)), ((-2 : ZMod P) : OnePoint (ZMod P)),
      OnePoint.infty} := by
    simp [v795985.w592841, v617641.v500975]
  have h0 : v617641.v500975 (P : ℕ) (some 0) = ((0 : ZMod P) : OnePoint (ZMod P)) := by simp [v617641.v500975]
  rw [w181343, w167635, hn3, h0]
  refine v173046.w935942 (P : ℕ) (by omega) _ _ ?_ ?_ ?_
  · have e2 : ((2 : ZMod P) : OnePoint (ZMod P)) = v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 2)) := by simp [v617641.v500975]
    have n1 : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ v617641.v500975 (P : ℕ) none := OnePoint.coe_ne_infty _
    have w570428 : ((-1 : ZMod P) : OnePoint (ZMod P)) ≠ v617641.v500975 (P : ℕ) (some (-2)) := by
      intro h
      have h' := OnePoint.coe_injective h
      exact w649052 hP (a := -1) (b := -2) (by norm_num) (by norm_num) (by simpa using h')
    rw [e2, w833458 2]
    simp only [v795985.w741632, n1, w570428, ↓reduceIte]
    have w434411 : (ϖ * w364621 (w071925 2)) • v173046.w040076 (w794213 k (w071925 2)) (fun _ : Unit × Fin (m + 1) => w501028 g f) () =
        ϖ • v795985.w683893 (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) (w710799 g f) := by
      funext l j μ
      simp [v173046.w040076, v795985.w683893, w984809, w071925, w364621, w794213, smul_eq_mul, nsmul_eq_mul]
      ring
    exact w434411 ▸ rfl
  · have e1 : ((1 : ZMod P) : OnePoint (ZMod P)) = v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 1)) := by simp [v617641.v500975]
    have n1 : v617641.v500975 (P : ℕ) (some (-2)) ≠ v617641.v500975 (P : ℕ) none := OnePoint.coe_ne_infty _
    have w570428 : ((-2 : ZMod P) : OnePoint (ZMod P)) = v617641.v500975 (P : ℕ) (some (-2)) := by simp [v617641.v500975]
    rw [e1, w833458 1]
    simp only [v795985.w741632, n1, w570428, ↓reduceIte]
    have w434411 : (ϖ * w364621 (w071925 1)) • v173046.w040076 (w794213 k (w071925 1)) (fun _ : Unit × Fin (m + 1) => w501028 g f) () =
        ϖ • v795985.w683893 (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) (w710799 g f) := by
      funext l j μ
      simp [v173046.w040076, v795985.w683893, w984809, w071925, w364621, w794213, smul_eq_mul, nsmul_eq_mul]
      ring
    exact w434411 ▸ rfl
  · have e0 : ((0 : ZMod P) : OnePoint (ZMod P)) = v617641.v500975 (P : ℕ) (some ((![0, 1, 2] : Fin 3 → ℤ) 0)) := by simp [v617641.v500975]
    rw [e0, w833458 0]
    simp only [v795985.w741632, v617641.v500975, ↓reduceIte]
    have w434411 : (ϖ * w364621 (w071925 0)) • v173046.w040076 (w794213 k (w071925 0)) (fun _ : Unit × Fin (m + 1) => w501028 g f) () =
        ϖ • v795985.w683893 (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) (w710799 g f) := by
      funext l j μ
      simp [v173046.w040076, v795985.w683893, w984809, w071925, w364621, w794213, smul_eq_mul, nsmul_eq_mul]
      ring
    exact w434411 ▸ rfl

theorem w806247 : ∃ c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → w648824.w841544 sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.w158275 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' →
    ∀ J : w.w514595 sc q (w501028 g f),
      v922859 sc (sc.τ / sc.T) (w002081 m k J q' ϖ R) (w967363 sc.n ϖ m k g f) (20 * w648824.v670591 sc 6) := by
  refine ⟨3000, ?_⟩
  intro w sc g w106278 w465659 w890153 w528228 Θ r m k hm w062960 hrn w156941 hΘ w671688 w981415 w813904 hη ϖ i₀ hi₀ hϖ f w044520 hf R w235926 w751564
    q q' _ _ w985840 w463900 hq' J
  obtain ⟨-, hK, w611488, w874779, -⟩ := w106278
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) w890153.1
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w155282 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 2) ^ 1000 ≤ sc.T :=
      calc (Θ ^ 2) ^ 1000 = Θ ^ 2000 := by ring
        _ ≤ Θ ^ 3000 := pow_le_pow_right₀ w650868 (by norm_num)
        _ ≤ sc.T := w671688
    have h2 : ((Θ ^ 2) ^ 1000) ^ (1 / 1000 : ℝ) = Θ ^ 2 := by
      rw [show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    rw [← h2]
    exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have w523093 : (m : ℝ) + k = r := by exact_mod_cast w062960
  have hrs : (r : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have hm0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h3s : ((3 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hβ : sc.T ^ 2 ≤ g.β := le_trans (pow_le_pow_right₀ w857782 (by norm_num)) w874779
  have w603626 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.w890138.le)
  have w326949 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right g.w751549.le w603626
  have w428888 : sc.T ≤ (ϖ : ℝ) := by
    rw [hϖ]
    have w414016 : sc.T ≤ 2 / 5 * sc.T ^ 2 := by nlinarith
    linarith
  have w041374 : (0 : ℝ) < ϖ := by linarith
  have w339800 : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (le_trans (Nat.le_add_right _ _) hi₀)
  have w865228 : Real.exp (i₀ * g.η) ≤ sc.T :=
    le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right w339800 g.w890138.le)) w611488
  have w195375 : 1 ≤ g.β := le_trans (one_le_pow₀ w857782) hβ
  have w320978 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w482701 : (ϖ : ℝ) ≤ sc.G := by
    rw [hϖ]
    calc 2 / 5 * (g.β * Real.exp (i₀ * g.η)) ≤ g.β * sc.T := by
          have := mul_le_mul_of_nonneg_left w865228 g.w751549.le
          have : 0 ≤ g.β * Real.exp (i₀ * g.η) := by positivity
          linarith
      _ ≤ (g.β * sc.T) ^ 3000 := le_self_pow₀ w320978 (by norm_num)
      _ ≤ sc.G := w465659
  have w871291 : sc.G ^ 2 ≤ (R : ℝ) / (ϖ : ℝ) := by
    rw [le_div_iff₀ w041374]
    linarith
  have w417284 : (1 : ℝ) ≤ sc.G := le_trans w857782 sc.w935568
  have hΛ : sc.G ^ 100 ≤ sc.ω.Λ := le_trans (pow_le_pow_right₀ w417284 (by norm_num)) w528228
  have w670618 : m ≤ r := by omega
  have hQ : (3 : ℝ) ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 ≤ q := by
    have h1 : (3 : ℝ) ^ m ≤ 3 ^ r := pow_le_pow_right₀ (by norm_num) w670618
    have h2 : (m : ℝ) + 1 ≤ r + 1 := by linarith [(Nat.cast_le.mpr w670618 : (m : ℝ) ≤ r)]
    have h3 : (3 : ℝ) ^ m * (m + 1) ≤ 3 ^ r * (r + 1) := mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (q' : ℝ) * sc.T ^ 10)
    calc (3 : ℝ) ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 = (3 ^ m * (m + 1)) * ((q' : ℝ) * sc.T ^ 10) := by ring
      _ ≤ (3 ^ r * (r + 1)) * ((q' : ℝ) * sc.T ^ 10) := h4
      _ = (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ q := w985840
  have w142431 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ q' by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q'))
    linarith
  have hnm : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have hc : ∀ i : Fin 3, (w364621 (w071925 i) : ℝ) + m + w794213 k (w071925 i) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro i
    fin_cases i <;> simp [w071925, w364621, w794213] <;> linarith
  have hnd : ∀ (i : Fin 3) (u : ℤ), w071925 i = some u → |u| ≤ 2 := by
    intro i u h
    fin_cases i <;> simp [w071925] at h <;> subst h <;> norm_num
  have w167635 : v477383.w318935 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have w240261 : (∀ i, (|(![0, 1, 2] : Fin 3 → ℤ) i| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧
      (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧ (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith
    all_goals simp; linarith
  have ho : ∀ i : Fin 3, v477383.w790130 (w889322.smul (w364621 (w071925 i)) (v173046.v493246 (fun _ : Unit × Fin (m + 1) => q') (w071925 i)
      (w794213 k (w071925 i)) (v173046.w782227 (Q := fun _ : Unit × Fin (m + 1) => q) (w794213 k (w071925 i)) fun _ => J)))
      ((R : ℝ) / (ϖ : ℝ)) (w648824.v670591 sc 5) := fun i =>
    w920300.v468098.w963775.w186290 (v173046.w341179 w890153 (w071925 i) (hnd i) (w794213 k (w071925 i)) (w364621 (w071925 i))
      (hc i) (fun _ => J) (fun _ => hq') (fun _ => w463900) hnm) w871291
  have h5 := v173046.w834328 (w := w) (Φ := Unit) (r := m) w890153 w999859 (by norm_num) h3s w167635 w240261 ϖ w428888 w482701
    R w751564 hΛ w071925 hnd (fun i => w364621 (w071925 i)) (fun i => w794213 k (w071925 i)) hc
    (g := fun _ _ => w501028 g f) (fun _ _ => w065880 g w044520) (fun _ _ => w334869 g f) hnm
    (Q := fun _ _ => q) (fun _ _ => w142431) (Q' := fun _ => q') (fun _ _ => J) (fun _ _ _ => hQ) (fun _ => hq') ho
  have w911673 : 0 ≤ w648824.v670591 sc 6 ∧ 0 ≤ w648824.v670591 sc 5 := by unfold w648824.v670591; constructor <;> positivity
  refine w415569 3 h5 (by norm_num) (by linarith [w911673.1, w911673.2]) ?_ ?_
  · have := w248579 w890153.1
    push_cast
    linarith [w911673.1]
  · intro P w572634 E hE
    exact w383864 sc.n ϖ m k g f w044520 P (sc.ω.w899016 P w572634) E hE

end w920300.v359527
