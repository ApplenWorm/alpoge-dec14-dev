import P.M67850

noncomputable section

namespace w439130.w469703

open Classical

namespace w279672

open Polynomial

abbrev w216463 (p : ℕ) [Fact p.Prime] := PadicAlgCl p

abbrev w857780 (p : ℕ) [Fact p.Prime] := RatFunc (PadicAlgCl p)

def mk (x : ℝ) (k : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

def ex {p : ℕ} [Fact p.Prime] (a : w216463 p) (P : (w216463 p)[X]) : (w216463 p)[X] := P.comp (X + C a)

def w991681 {p : ℕ} [Fact p.Prime] (a : w216463 p) (t : Bool) (s : ℝ) (k : ℤ) (P : (w216463 p)[X]) : Γ :=
  (ex a P).support.sup fun n =>
    mk ((if t then Real.log ‖(ex a P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ))

theorem w350024 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem w506063 : mk 0 0 = 1 := rfl

theorem w685702 (x : ℝ) (k : ℤ) (n : ℕ) : mk x k ^ n = mk (n * x) (n * k) := by
  induction n with
  | zero => simpa using w506063.symm
  | succ n ih =>
    rw [pow_succ, ih, w350024]
    congr 1 <;> push_cast <;> ring

theorem w072650 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem w052990 {x y : ℝ} (h : x ≤ y) (k : ℤ) : mk x k ≤ mk y k := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex'.2 ⟨h, fun _ => le_rfl⟩

theorem w729938 {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]
    {a b c d : Γ₀} (h1 : a < b) (h2 : c ≤ d) (hd : d ≠ 0) :
    a * c < b * d :=
  (mul_le_mul' le_rfl h2).trans_lt (mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 hd))

theorem w543997 (p : ℕ) [Fact p.Prime] : ∃ φ : Valuation (w216463 p) Γ,
    ∀ c, φ c = if c = 0 then 0 else mk (Real.log ‖c‖) 0 := by
  refine ⟨
    { toFun := fun c => if c = 0 then 0 else mk (Real.log ‖c‖) 0
      map_zero' := by simp
      map_one' := by simpa using w506063
      map_mul' := fun x y => by
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        simp only [mul_eq_zero, hx, hy, or_self, ite_false, w350024, add_zero, norm_mul]
        rw [Real.log_mul (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hy)]
      map_add_le_max' := fun x y => by
        by_cases hxy : x + y = 0
        · simp [hxy]
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        simp only [hxy, hx, hy, ite_false]
        have hl : Real.log ‖x + y‖ ≤ max (Real.log ‖x‖) (Real.log ‖y‖) := by
          rcases le_total ‖x‖ ‖y‖ with h | h
          · exact (Real.log_le_log (norm_pos_iff.2 hxy) ((PadicAlgCl.isNonarchimedean p x y).trans
              (max_le h le_rfl))).trans (le_max_right _ _)
          · exact (Real.log_le_log (norm_pos_iff.2 hxy) ((PadicAlgCl.isNonarchimedean p x y).trans
              (max_le le_rfl h))).trans (le_max_left _ _)
        rcases le_total (Real.log ‖x‖) (Real.log ‖y‖) with h | h
        · rw [max_eq_right h] at hl
          exact (w052990 hl 0).trans (le_max_right _ _)
        · rw [max_eq_left h] at hl
          exact (w052990 hl 0).trans (le_max_left _ _) }, fun _ => rfl⟩

theorem w401881 (p : ℕ) [Fact p.Prime] (t : Bool) : ∃ φ : Valuation (w216463 p) Γ,
    ∀ c, c ≠ 0 → φ c = mk (if t then Real.log ‖c‖ else 0) 0 := by
  cases t
  · exact ⟨1, fun c hc => by simp [Valuation.one_apply_of_ne_zero hc, w506063]⟩
  · obtain ⟨φ, hφ⟩ := w543997 p
    exact ⟨φ, fun c hc => by simp [hφ, hc]⟩

def w418424 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) : Γ₀ :=
  P.support.sup fun n => φ (P.coeff n) * g ^ n

theorem w296691 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) (n : ℕ) :
    φ (P.coeff n) * g ^ n ≤ w418424 φ g P := by
  by_cases hn : n ∈ P.support
  · exact Finset.le_sup (f := fun n => φ (P.coeff n) * g ^ n) hn
  · rw [Polynomial.notMem_support_iff.1 hn, φ.map_zero, zero_mul]
    exact zero_le

theorem w840248 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    {P : R[X]} (hP : P ≠ 0) : w418424 φ g P ≠ 0 := by
  intro h
  have h1 := w296691 φ g P P.natDegree
  rw [h, le_zero_iff, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact Polynomial.leadingCoeff_ne_zero.2 hP ((Valuation.zero_iff φ).1 h1)
  · exact pow_ne_zero _ hg h1

theorem w223253 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) :
    w418424 φ g 0 = 0 := by
  simp only [w418424, Polynomial.support_zero, Finset.sup_empty]
  exact le_antisymm bot_le zero_le

theorem w217814 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P : R[X]) (hP : P ≠ 0) : ∃ n, φ (P.coeff n) * g ^ n = w418424 φ g P ∧
      ∀ m < n, φ (P.coeff m) * g ^ m < w418424 φ g P := by
  obtain ⟨n0, w143865, he⟩ := Finset.exists_mem_eq_sup P.support
    (Polynomial.support_nonempty.2 hP) fun n => φ (P.coeff n) * g ^ n
  let S := P.support.filter fun n => φ (P.coeff n) * g ^ n = w418424 φ g P
  have hS : S.Nonempty := ⟨n0, Finset.mem_filter.2 ⟨w143865, he.symm⟩⟩
  refine ⟨S.min' hS, (Finset.mem_filter.1 (S.min'_mem hS)).2, fun m hm => ?_⟩
  refine lt_of_le_of_ne (w296691 φ g P m) fun h => ?_
  have hm0 : m ∈ P.support := by
    rw [Polynomial.mem_support_iff]
    intro h0
    rw [h0, φ.map_zero, zero_mul] at h
    exact w840248 φ hg hP h.symm
  exact absurd (S.min'_le m (Finset.mem_filter.2 ⟨hm0, h⟩)) (not_le.2 hm)

theorem w954832 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P Q : R[X]) :
    w418424 φ g (P + Q) ≤ max (w418424 φ g P) (w418424 φ g Q) := by
  refine Finset.sup_le fun n _ => ?_
  rw [Polynomial.coeff_add]
  refine (mul_le_mul' (φ.map_add _ _) le_rfl).trans ?_
  rcases le_total (φ (P.coeff n)) (φ (Q.coeff n)) with h | h
  · rw [max_eq_right h]
    exact (w296691 φ g Q n).trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact (w296691 φ g P n).trans (le_max_left _ _)

theorem w425003 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    w418424 φ g (P * Q) ≤ w418424 φ g P * w418424 φ g Q := by
  refine Finset.sup_le fun n _ => ?_
  have hgn : 0 < g ^ n := zero_lt_iff.2 (pow_ne_zero _ hg)
  rw [← le_mul_inv_iff₀ hgn, Polynomial.coeff_mul]
  refine φ.map_sum_le fun x hx => ?_
  rw [le_mul_inv_iff₀ hgn, φ.map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, pow_add,
    mul_mul_mul_comm]
  exact mul_le_mul' (w296691 φ g P x.1) (w296691 φ g Q x.2)

theorem w942750 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    w418424 φ g (P * Q) = w418424 φ g P * w418424 φ g Q := by
  by_cases hP : P = 0
  · simp [hP, w223253]
  by_cases hQ : Q = 0
  · simp [hQ, w223253]
  refine le_antisymm (w425003 φ hg P Q) ?_
  obtain ⟨i, hi, hi'⟩ := w217814 φ hg P hP
  obtain ⟨j, hj, hj'⟩ := w217814 φ hg Q hQ
  have hA := w840248 φ hg hP
  have hB := w840248 φ hg hQ
  have hgn : 0 < g ^ (i + j) := zero_lt_iff.2 (pow_ne_zero _ hg)
  have w728137 : ∀ x y : ℕ, φ (P.coeff x * Q.coeff y) * g ^ (x + y) =
      (φ (P.coeff x) * g ^ x) * (φ (Q.coeff y) * g ^ y) := fun x y => by
    rw [φ.map_mul, pow_add, mul_mul_mul_comm]
  have key : φ ((P * Q).coeff (i + j)) = φ (P.coeff i * Q.coeff j) := by
    rw [Polynomial.coeff_mul]
    refine φ.map_sum_eq_of_lt (f := fun x => P.coeff x.1 * Q.coeff x.2) (j := (i, j))
      (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl) fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx1
    refine lt_of_mul_lt_mul_right ?_ (zero_le (a := g ^ (i + j)))
    show φ (P.coeff x.1 * Q.coeff x.2) * g ^ (i + j) < φ (P.coeff i * Q.coeff j) * g ^ (i + j)
    rw [← hs, w728137, hs, w728137, hi, hj]
    rcases lt_trichotomy x.1 i with h | h | h
    · exact w729938 (hi' _ h) (w296691 φ g Q _) hB
    · exfalso
      refine hx2 (Finset.mem_singleton.2 (Prod.ext h ?_))
      simp only
      omega
    · rw [mul_comm, mul_comm (w418424 φ g P)]
      exact w729938 (hj' _ (by omega)) (w296691 φ g P _) hA
  calc w418424 φ g P * w418424 φ g Q
      = φ ((P * Q).coeff (i + j)) * g ^ (i + j) := by rw [key, w728137, hi, hj]
    _ ≤ w418424 φ g (P * Q) := w296691 φ g _ _

def w881034 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0) :
    Valuation R[X] Γ₀ where
  toFun := w418424 φ g
  map_zero' := w223253 φ g
  map_one' := by
    show w418424 φ g 1 = 1
    rw [w418424, ← Polynomial.C_1, Polynomial.support_C one_ne_zero, Finset.sup_singleton]
    simp
  map_mul' := w942750 φ hg
  map_add_le_max' := w954832 φ g

theorem w209413 (p : ℕ) [Fact p.Prime] (a : w216463 p) (t : Bool) (s : ℝ) (k : ℤ)
    (φ : Valuation (w216463 p) Γ) (hφ : ∀ c, c ≠ 0 → φ c = mk (if t then Real.log ‖c‖ else 0) 0)
    (P : (w216463 p)[X]) : w991681 a t s k P = w418424 φ (mk s k) (ex a P) := by
  unfold w991681 w418424
  refine Finset.sup_congr rfl fun n hn => ?_
  rw [hφ _ (Polynomial.mem_support_iff.1 hn), w685702,
    w350024]
  congr 1
  ring

theorem w429564 {p : ℕ} [Fact p.Prime] (a : w216463 p) {P : (w216463 p)[X]} (hP : P ≠ 0) :
    ex a P ≠ 0 := by
  intro h
  apply hP
  have h2 : (ex a P).comp (X - C a) = P := by
    simp [ex, Polynomial.comp_assoc]
  rw [← h2, h, Polynomial.zero_comp]

theorem w415297 (p : ℕ) [Fact p.Prime] (a : w216463 p) (t : Bool) (s : ℝ) (k : ℤ) :
    ∃ v : Valuation (w857780 p) Γ, ∀ P : (w216463 p)[X],
      v (algebraMap (w216463 p)[X] (w857780 p) P) = w991681 a t s k P := by
  obtain ⟨φ, hφ⟩ := w401881 p t
  let V : Valuation (w216463 p)[X] Γ :=
    (w881034 φ (w072650 s k)).comap (Polynomial.compRingHom (X + C a))
  have hS : nonZeroDivisors (w216463 p)[X] ≤ V.supp.primeCompl := by
    intro P hP hsupp
    rw [SetLike.mem_coe, Valuation.mem_supp_iff] at hsupp
    exact w840248 _ (w072650 s k)
      (w429564 a (nonZeroDivisors.ne_zero hP)) hsupp
  refine ⟨V.extendToLocalization hS (w857780 p), fun P => ?_⟩
  rw [Valuation.extendToLocalization_apply_map_apply, w209413 p a t s k φ hφ]
  rfl

def v481252 {p : ℕ} [Fact p.Prime] (a : w216463 p) (t : Bool) (s : ℝ) (k : ℤ) : Valuation (w857780 p) Γ :=
  Classical.choose (w415297 p a t s k)

theorem w162595 (K : Type*) [Field K] :
    ∃ D : Derivation K (RatFunc K) (RatFunc K), D RatFunc.X = 1 ∧
      ∀ P : K[X], D (algebraMap K[X] (RatFunc K) P) =
        algebraMap K[X] (RatFunc K) (derivative P) := by
  let F := RatFunc K
  let i : K[X] →+* F := algebraMap K[X] F
  let g : K[X] →+* TrivSqZeroExt F F :=
    { toFun := fun P => TrivSqZeroExt.inl (i P) + TrivSqZeroExt.inr (i (derivative P))
      map_one' := by ext <;> simp
      map_mul' := by
        intro P Q
        ext
        · simp
          ring
        · simp [derivative_mul, smul_eq_mul]
          ring
      map_zero' := by ext <;> simp
      map_add' := by intro P Q; ext <;> simp <;> ring }
  have hgf : ∀ P, (g P).fst = i P := fun P => by simp [g]
  have hgs : ∀ P, (g P).snd = i (derivative P) := fun P => by simp [g]
  have hg : ∀ y : nonZeroDivisors K[X], IsUnit (g y) := by
    intro y
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    have : (y : K[X]) ≠ 0 := nonZeroDivisors.ne_zero y.2
    rw [hgf]
    have h2 := (IsFractionRing.injective K[X] F).ne this
    rw [map_zero] at h2
    exact isUnit_iff_ne_zero.mpr h2
  let L : F →+* TrivSqZeroExt F F := IsLocalization.lift (M := nonZeroDivisors K[X]) hg
  have w467514 : ∀ P : K[X], L (i P) = g P := fun P => IsLocalization.lift_eq hg P
  have hfst : ∀ x : F, (L x).fst = x := by
    have h : ((TrivSqZeroExt.fstHom F F F).toRingHom).comp L = RingHom.id F := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors K[X])
      refine RingHom.ext fun P => ?_
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [w467514 P]
      exact hgf P
    intro x
    exact congrArg (fun f : F →+* F => f x) h
  have hC : ∀ c : K, (L (algebraMap K F c)).snd = 0 := by
    intro c
    have : algebraMap K F c = i (Polynomial.C c) := (RatFunc.algebraMap_C c).symm
    rw [this, w467514, hgs]
    simp
  let w407988 : F →ₗ[K] F :=
    { toFun := fun x => (L x).snd
      map_add' := by intro x y; simp
      map_smul' := by
        intro c x
        simp only [RingHom.id_apply, Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul, hfst, hC]
        simp }
  refine ⟨Derivation.mk' w407988 ?_, ?_, ?_⟩
  · intro a b
    show (L (a * b)).snd = a • (L b).snd + b • (L a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst]
    simp [smul_eq_mul]
    ring
  · show (L RatFunc.X).snd = 1
    rw [← RatFunc.algebraMap_X]
    show (L (i Polynomial.X)).snd = 1
    rw [w467514, hgs]
    simp [i]
  · intro P
    show (L (i P)).snd = i (derivative P)
    rw [w467514, hgs]

theorem w064816 (p : ℕ) [Fact p.Prime] :
    ∃ D : Derivation (w216463 p) (w857780 p) (w857780 p), D RatFunc.X = 1 ∧
      ∀ P : (w216463 p)[X], D (algebraMap (w216463 p)[X] (w857780 p) P) = algebraMap (w216463 p)[X] (w857780 p) (derivative P) := by
  exact w162595 (w216463 p)

def w109557 (p : ℕ) [Fact p.Prime] : Derivation (w216463 p) (w857780 p) (w857780 p) := Classical.choose (w064816 p)

def w586882 (p : ℕ) [Fact p.Prime] (l : w216463 p → w216463 p) : Prop :=
  (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : w216463 p)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : w216463 p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : w216463 p)‖

def w850021 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (b : w216463 p) (P : (w216463 p)[X]) : (w216463 p)[X] :=
  ((ex b P).sum fun n c => C (c * l c) * X ^ n).comp (X - C b)

def v231836 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (b : w216463 p) (g : w857780 p) : w857780 p :=
  (algebraMap (w216463 p)[X] (w857780 p) g.denom * algebraMap (w216463 p)[X] (w857780 p) (w850021 l b g.num) -
    algebraMap (w216463 p)[X] (w857780 p) g.num * algebraMap (w216463 p)[X] (w857780 p) (w850021 l b g.denom)) /
    algebraMap (w216463 p)[X] (w857780 p) g.denom ^ 2

theorem w585412 {p : ℕ} [Fact p.Prime] (x y : w216463 p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem w010223 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → w216463 p)
    (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (w585412 _ _).trans (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem w408300 {p : ℕ} [Fact p.Prime] (b : w216463 p) (A B : (w216463 p)[X]) :
    ex b (A + B) = ex b A + ex b B := by simp [ex, add_comp]

theorem w201265 {p : ℕ} [Fact p.Prime] (b : w216463 p) (A B : (w216463 p)[X]) :
    ex b (A - B) = ex b A - ex b B := by simp [ex, sub_comp]

theorem w396985 {p : ℕ} [Fact p.Prime] (b : w216463 p) (A B : (w216463 p)[X]) :
    ex b (A * B) = ex b A * ex b B := by simp [ex, mul_comp]

theorem w851929 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (b : w216463 p)
    (P : (w216463 p)[X]) (n : ℕ) :
    (ex b (w850021 l b P)).coeff n = (ex b P).coeff n * l ((ex b P).coeff n) := by
  have h1 : ex b (w850021 l b P) = (ex b P).sum fun n c => C (c * l c) * X ^ n := by
    simp only [ex, w850021, comp_assoc]
    simp
  rw [h1, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h]; simp

theorem w660779 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (b c : w216463 p) :
    w850021 l b (C c) = C (c * l c) := by
  simp only [w850021, ex, C_comp]
  rw [Polynomial.sum_C_index (by simp)]
  simp

theorem w604771 {x y : ℝ} (k : ℤ) (h : x ≤ y) : mk x k ≤ mk y k := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem w759173 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem w354675 {p : ℕ} [Fact p.Prime] (b c : w216463 p) (s : ℝ) (k : ℤ) (hc : c ≠ 0) :
    w991681 b true s k (C c) = mk (Real.log ‖c‖) 0 := by
  simp [w991681, ex, C_comp, Polynomial.support_C hc]

theorem w338133 {p : ℕ} [Fact p.Prime] (b : w216463 p) (s : ℝ) (k : ℤ) (P : (w216463 p)[X])
    (n : ℕ) (hn : (ex b P).coeff n ≠ 0) :
    mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ w991681 b true s k P := by
  unfold w991681
  exact Finset.le_sup (f := fun n =>
    mk ((if true then Real.log ‖(ex b P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ)))
    (Polynomial.mem_support_iff.mpr hn)

theorem w470175 {p : ℕ} [Fact p.Prime] (b : w216463 p) (s : ℝ) (k : ℤ) (P : (w216463 p)[X])
    (T : Γ) (h : ∀ n, (ex b P).coeff n ≠ 0 →
      mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ T) :
    w991681 b true s k P ≤ T := by
  unfold w991681
  refine Finset.sup_le fun n hn => ?_
  simpa using h n (Polynomial.mem_support_iff.mp hn)

theorem w369503 {p : ℕ} [Fact p.Prime] (s : ℝ) (k : ℤ) (n : ℕ) (e a : w216463 p)
    (he : e ≠ 0) (ha : a ≠ 0) (h : ‖e‖ ≤ ‖(p : w216463 p)‖ * ‖a‖) :
    mk (Real.log ‖e‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤
      mk (Real.log ‖(p : w216463 p)‖) 0 * mk (Real.log ‖a‖ + (n : ℝ) * s) (k * (n : ℤ)) := by
  have hp : (p : w216463 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [w759173, zero_add]
  apply w604771
  have := Real.log_le_log (norm_pos_iff.mpr he) h
  rw [Real.log_mul (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr ha)] at this
  linarith

theorem w970214 {p : ℕ} [Fact p.Prime] {e a : w216463 p} {c : ℝ} (he : e ≠ 0)
    (h : ‖e‖ ≤ c * ‖a‖) : a ≠ 0 := by
  rintro rfl
  rw [norm_zero, mul_zero] at h
  exact he (norm_le_zero_iff.mp h)

theorem w843289 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) {ι : Type*}
    (s : Finset ι) (f : ι → w216463 p) (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖(∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)‖ ≤ ‖(p : w216463 p)‖ * r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mul_nonneg (norm_nonneg _) hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hl.2.1 (f a) (∑ i ∈ s, f i)
    have h2 := ih fun i hi => h i (by simp [hi])
    have h3 : ‖∑ i ∈ s, f i‖ ≤ r := w010223 s f r hr fun i hi => h i (by simp [hi])
    have h4 : ‖f a‖ ≤ r := h a (by simp)
    have e : (f a + ∑ i ∈ s, f i) * l (f a + ∑ i ∈ s, f i) -
        (f a * l (f a) + ∑ i ∈ s, f i * l (f i)) =
        ((f a + ∑ i ∈ s, f i) * l (f a + ∑ i ∈ s, f i) - f a * l (f a) -
          (∑ i ∈ s, f i) * l (∑ i ∈ s, f i)) +
        ((∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)) := by ring
    rw [e]
    refine (w585412 _ _).trans (max_le (h1.trans ?_) h2)
    exact mul_le_mul_of_nonneg_left (max_le h4 h3) (norm_nonneg _)

theorem w370039 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (b : w216463 p)
    (s : ℝ) (k : ℤ) (A B : (w216463 p)[X]) :
    w991681 b true s k (w850021 l b (A + B) - w850021 l b A - w850021 l b B) ≤
      mk (Real.log ‖(p : w216463 p)‖) 0 * max (w991681 b true s k A) (w991681 b true s k B) := by
  refine w470175 b s k _ _ fun n hn => ?_
  have hc : (ex b (w850021 l b (A + B) - w850021 l b A - w850021 l b B)).coeff n =
      ((ex b A).coeff n + (ex b B).coeff n) * l ((ex b A).coeff n + (ex b B).coeff n) -
        (ex b A).coeff n * l ((ex b A).coeff n) - (ex b B).coeff n * l ((ex b B).coeff n) := by
    simp only [w201265, coeff_sub, w851929, w408300, coeff_add]
  rw [hc] at hn ⊢
  have hb := hl.2.1 ((ex b A).coeff n) ((ex b B).coeff n)
  rcases le_total ‖(ex b A).coeff n‖ ‖(ex b B).coeff n‖ with h | h
  · rw [max_eq_right h] at hb
    have hB : (ex b B).coeff n ≠ 0 := w970214 hn hb
    refine (w369503 s k n _ _ hn hB hb).trans ?_
    exact mul_le_mul_right ((w338133 b s k B n hB).trans (le_max_right _ _)) _
  · rw [max_eq_left h] at hb
    have hA : (ex b A).coeff n ≠ 0 := w970214 hn hb
    refine (w369503 s k n _ _ hn hA hb).trans ?_
    exact mul_le_mul_right ((w338133 b s k A n hA).trans (le_max_left _ _)) _

theorem w979792 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l)
    (a h : ℕ → w216463 p) (n : ℕ) :
    ∃ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      ‖(∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2) *
          l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2)
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * (h y.2 * l (h y.2))
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * l (a y.1) * h y.2‖ ≤
        ‖(p : w216463 p)‖ * ‖a x.1 * h x.2‖ := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (Finset.HasAntidiagonal.antidiagonal n)
    (fun y => ‖a y.1 * h y.2‖) ⟨(0, n), by simp⟩
  refine ⟨x, hx, ?_⟩
  set S := Finset.HasAntidiagonal.antidiagonal n
  have e : (∑ y ∈ S, a y.1 * h y.2) * l (∑ y ∈ S, a y.1 * h y.2)
        - ∑ y ∈ S, a y.1 * (h y.2 * l (h y.2)) - ∑ y ∈ S, a y.1 * l (a y.1) * h y.2 =
      ((∑ y ∈ S, a y.1 * h y.2) * l (∑ y ∈ S, a y.1 * h y.2) -
        ∑ y ∈ S, a y.1 * h y.2 * l (a y.1 * h y.2)) +
      ∑ y ∈ S, a y.1 * h y.2 * (l (a y.1 * h y.2) - l (a y.1) - l (h y.2)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have e1 : ∀ y ∈ S, a y.1 * (h y.2 * l (h y.2)) = a y.1 * h y.2 * l (h y.2) := fun _ _ => by ring
    have e2 : ∀ y ∈ S, a y.1 * l (a y.1) * h y.2 = a y.1 * h y.2 * l (a y.1) := fun _ _ => by ring
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
    ring
  rw [e]
  have hr : 0 ≤ ‖a x.1 * h x.2‖ := norm_nonneg _
  refine (w585412 _ _).trans (max_le ?_ ?_)
  · exact w843289 l hl S (fun y => a y.1 * h y.2) _ hr hmax
  · refine w010223 S _ _ (mul_nonneg (norm_nonneg _) hr) fun y hy => ?_
    by_cases h0 : a y.1 = 0
    · simp only [h0, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    by_cases h1 : h y.2 = 0
    · simp only [h1, mul_zero, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hl.1 _ _ h0 h1) (hmax y hy) (norm_nonneg _) (norm_nonneg _)

theorem w296258 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (b : w216463 p)
    (s : ℝ) (k : ℤ) (A H : (w216463 p)[X]) :
    w991681 b true s k (w850021 l b (A * H) - A * w850021 l b H - w850021 l b A * H) ≤
      mk (Real.log ‖(p : w216463 p)‖) 0 * (w991681 b true s k A * w991681 b true s k H) := by
  refine w470175 b s k _ _ fun n hn => ?_
  have hc : (ex b (w850021 l b (A * H) - A * w850021 l b H - w850021 l b A * H)).coeff n =
      (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2) *
        l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2)
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 *
          ((ex b H).coeff y.2 * l ((ex b H).coeff y.2))
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * l ((ex b A).coeff y.1) *
          (ex b H).coeff y.2 := by
    simp only [w201265, coeff_sub, w851929, w396985, coeff_mul]
  rw [hc] at hn ⊢
  obtain ⟨x, hx, hb⟩ := w979792 l hl (fun i => (ex b A).coeff i)
    (fun i => (ex b H).coeff i) n
  have w184933 : (ex b A).coeff x.1 * (ex b H).coeff x.2 ≠ 0 := w970214 hn hb
  have hA : (ex b A).coeff x.1 ≠ 0 := left_ne_zero_of_mul w184933
  have hH : (ex b H).coeff x.2 ≠ 0 := right_ne_zero_of_mul w184933
  refine (w369503 s k n _ _ hn w184933 hb).trans ?_
  refine mul_le_mul_right ?_ _
  have hn' : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have e : mk (Real.log ‖(ex b A).coeff x.1 * (ex b H).coeff x.2‖ + (n : ℝ) * s) (k * (n : ℤ)) =
      mk (Real.log ‖(ex b A).coeff x.1‖ + (x.1 : ℝ) * s) (k * (x.1 : ℤ)) *
        mk (Real.log ‖(ex b H).coeff x.2‖ + (x.2 : ℝ) * s) (k * (x.2 : ℤ)) := by
    rw [w759173, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hA)
      (norm_ne_zero_iff.mpr hH), ← hn']
    push_cast
    congr 1 <;> ring
  rw [e]
  exact mul_le_mul' (w338133 b s k A _ hA) (w338133 b s k H _ hH)

def w642970 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (b : w216463 p) (A B : (w216463 p)[X]) : w857780 p :=
  (algebraMap (w216463 p)[X] (w857780 p) B * algebraMap (w216463 p)[X] (w857780 p) (w850021 l b A) -
    algebraMap (w216463 p)[X] (w857780 p) A * algebraMap (w216463 p)[X] (w857780 p) (w850021 l b B)) /
    algebraMap (w216463 p)[X] (w857780 p) B ^ 2

theorem w094947 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (b : w216463 p) (g : w857780 p) :
    v231836 l b g = w642970 l b g.num g.denom := rfl

theorem w426942 {p : ℕ} [Fact p.Prime] (b : w216463 p) (s : ℝ) (k : ℤ) (P : (w216463 p)[X]) :
    v481252 b true s k (algebraMap (w216463 p)[X] (w857780 p) P) = w991681 b true s k P :=
  Classical.choose_spec (w415297 p b true s k) P

theorem w165183 {p : ℕ} [Fact p.Prime] (b : w216463 p) (s : ℝ) (k : ℤ) :
    v481252 b true s k (p : w857780 p) = mk (Real.log ‖(p : w216463 p)‖) 0 := by
  have hp : (p : w216463 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : w857780 p) = algebraMap (w216463 p)[X] (w857780 p) (C (p : w216463 p)) := by simp
  rw [e, w426942, w354675 b _ s k hp]

theorem w704860 {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t y z : F)
    (h : v e ≤ c * v t) (hz : t / y = z) : v (e / y) ≤ c * v z := by
  rw [← hz, map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  exact mul_le_mul_left h _


theorem w971153 {F : Type*} [Field F] (x y h w287158 w738747 w117276 w776358 w021243 : F) (hy : y ≠ 0)
    (hh : h ≠ 0) :
    (y * h * w776358 - x * h * w021243) / (y * h) ^ 2 - (y * w287158 - x * w738747) / y ^ 2 =
      (w776358 - x * w117276 - w287158 * h) / (y * h) - x * (w021243 - y * w117276 - w738747 * h) / (y * (y * h)) := by
  field_simp
  ring

theorem w636198 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (b : w216463 p) (s : ℝ)
    (k : ℤ) (X Y H : (w216463 p)[X]) (hY : Y ≠ 0) (hH : H ≠ 0) :
    v481252 b true s k (w642970 l b (X * H) (Y * H) - w642970 l b X Y) ≤
      v481252 b true s k (p : w857780 p) *
        v481252 b true s k (algebraMap (w216463 p)[X] (w857780 p) X / algebraMap (w216463 p)[X] (w857780 p) Y) := by
  have hY' : algebraMap (w216463 p)[X] (w857780 p) Y ≠ 0 := by simpa using hY
  have w837062 : algebraMap (w216463 p)[X] (w857780 p) H ≠ 0 := by simpa using hH
  have hm := w296258 l hl b s k
  simp only [← w426942, map_sub, map_mul] at hm
  unfold w642970
  rw [map_mul, map_mul, w971153 _ _ _ _ _ _ _ _ hY' w837062]
  refine Valuation.map_sub_le _ ?_ ?_
  · refine w704860 _ _ _ (algebraMap (w216463 p)[X] (w857780 p) X * algebraMap (w216463 p)[X] (w857780 p) H)
      _ _ ?_ (by field_simp)
    rw [w165183, map_mul]
    exact hm X H
  · refine w704860 _ _ _ (algebraMap (w216463 p)[X] (w857780 p) X *
      (algebraMap (w216463 p)[X] (w857780 p) Y * algebraMap (w216463 p)[X] (w857780 p) H)) _ _ ?_ (by field_simp)
    rw [w165183, map_mul, map_mul]
    calc _ ≤ v481252 b true s k (algebraMap (w216463 p)[X] (w857780 p) X) * (mk (Real.log ‖(p : w216463 p)‖) 0 *
          (v481252 b true s k (algebraMap (w216463 p)[X] (w857780 p) Y) *
            v481252 b true s k (algebraMap (w216463 p)[X] (w857780 p) H))) := mul_le_mul_right (hm Y H) _
      _ = _ := by rw [map_mul]; exact mul_left_comm _ _ _

theorem w879800 {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t1 t2 y w617143 w020316 : F)
    (h : v e ≤ c * max (v t1) (v t2)) (h1 : t1 / y = w617143) (h2 : t2 / y = w020316) :
    v (e / y) ≤ c * max (v w617143) (v w020316) := by
  rcases le_total (v t1) (v t2) with h' | h'
  · rw [max_eq_right h'] at h
    exact (w704860 v c e t2 y w020316 h h2).trans (mul_le_mul_right (le_max_right _ _) _)
  · rw [max_eq_left h'] at h
    exact (w704860 v c e t1 y w617143 h h1).trans (mul_le_mul_right (le_max_left _ _) _)

theorem w921847 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (b : w216463 p) (s : ℝ)
    (k : ℤ) (A B : (w216463 p)[X]) (hB : B ≠ 0) :
    v481252 b true s k (w642970 l b A B -
        v231836 l b (algebraMap (w216463 p)[X] (w857780 p) A / algebraMap (w216463 p)[X] (w857780 p) B)) ≤
      v481252 b true s k (p : w857780 p) *
        v481252 b true s k (algebraMap (w216463 p)[X] (w857780 p) A / algebraMap (w216463 p)[X] (w857780 p) B) := by
  have hM := RatFunc.denom_ne_zero (algebraMap (w216463 p)[X] (w857780 p) A / algebraMap (w216463 p)[X] (w857780 p) B)
  have hB' : algebraMap (w216463 p)[X] (w857780 p) B ≠ 0 := by simpa using hB
  have w393929 := RatFunc.num_div_denom
    (algebraMap (w216463 p)[X] (w857780 p) A / algebraMap (w216463 p)[X] (w857780 p) B)
  set g := algebraMap (w216463 p)[X] (w857780 p) A / algebraMap (w216463 p)[X] (w857780 p) B with hg
  have hM' : algebraMap (w216463 p)[X] (w857780 p) g.denom ≠ 0 := by simpa using hM
  have w168253 : A * g.denom = g.num * B := by
    apply IsFractionRing.injective (w216463 p)[X] (w857780 p)
    rw [map_mul, map_mul]
    rw [hg, div_eq_div_iff hM' hB'] at w393929
    exact w393929.symm
  have e : w642970 l b A B - v231836 l b g =
      -(w642970 l b (A * g.denom) (B * g.denom) - w642970 l b A B) +
        (w642970 l b (g.num * B) (g.denom * B) - w642970 l b g.num g.denom) := by
    rw [w094947, w168253, mul_comm B g.denom]
    ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact w636198 l hl b s k A B g.denom hB hM
  · have := w636198 l hl b s k g.num g.denom B hM hB
    rwa [w393929] at this

theorem w451177 {F : Type*} [Field F] (a w128421 c e w015032 w271599 w685942 de w264436 w514074 w958220 w021764 : F)
    (hb : w128421 ≠ 0) (he : e ≠ 0) :
    ((w128421 * e) * w264436 - (a * e + c * w128421) * w021764) / (w128421 * e) ^ 2 - (w128421 * w015032 - a * w271599) / w128421 ^ 2 -
        (e * w685942 - c * de) / e ^ 2 =
      (w264436 - w514074 - w958220) / (w128421 * e) + (w514074 - a * de - w015032 * e) / (w128421 * e) +
        (w958220 - c * w271599 - w685942 * w128421) / (w128421 * e) -
        (a * e + c * w128421) * (w021764 - w128421 * de - w271599 * e) / ((w128421 * e) * (w128421 * e)) := by
  field_simp
  ring

theorem w331408 {F : Type*} [Field F] (a w128421 c e w015032 w271599 w685942 de w517781 w021764 : F)
    (hb : w128421 ≠ 0) (he : e ≠ 0) :
    ((w128421 * e) * w517781 - (a * c) * w021764) / (w128421 * e) ^ 2 - a / w128421 * ((e * w685942 - c * de) / e ^ 2) -
        c / e * ((w128421 * w015032 - a * w271599) / w128421 ^ 2) =
      (w517781 - a * w685942 - w015032 * c) / (w128421 * e) -
        (a * c) * (w021764 - w128421 * de - w271599 * e) / ((w128421 * e) * (w128421 * e)) := by
  field_simp
  ring

theorem w889694 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (b : w216463 p)
    (s : ℝ) (k : ℤ) (x : w857780 p) (X H : (w216463 p)[X]) :
    v481252 b true s k (x * (algebraMap (w216463 p)[X] (w857780 p) (w850021 l b (X * H)) -
        algebraMap (w216463 p)[X] (w857780 p) X * algebraMap (w216463 p)[X] (w857780 p) (w850021 l b H) -
        algebraMap (w216463 p)[X] (w857780 p) (w850021 l b X) * algebraMap (w216463 p)[X] (w857780 p) H)) ≤
      v481252 b true s k (p : w857780 p) *
        v481252 b true s k (x * (algebraMap (w216463 p)[X] (w857780 p) X * algebraMap (w216463 p)[X] (w857780 p) H)) := by
  have hm := w296258 l hl b s k X H
  simp only [← w426942, map_sub, map_mul] at hm
  rw [w165183, map_mul, map_mul]
  calc _ ≤ v481252 b true s k x * (mk (Real.log ‖(p : w216463 p)‖) 0 *
        (v481252 b true s k (algebraMap (w216463 p)[X] (w857780 p) X) *
          v481252 b true s k (algebraMap (w216463 p)[X] (w857780 p) H))) := mul_le_mul_right hm _
    _ = _ := by
      rw [Valuation.map_mul (v481252 b true s k) (algebraMap (w216463 p)[X] (w857780 p) X)]
      exact mul_left_comm _ _ _

theorem w674202 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (b : w216463 p)
    (s : ℝ) (k : ℤ) (X H : (w216463 p)[X]) :
    v481252 b true s k (algebraMap (w216463 p)[X] (w857780 p) (w850021 l b (X + H)) -
        algebraMap (w216463 p)[X] (w857780 p) (w850021 l b X) - algebraMap (w216463 p)[X] (w857780 p) (w850021 l b H)) ≤
      v481252 b true s k (p : w857780 p) * max (v481252 b true s k (algebraMap (w216463 p)[X] (w857780 p) X))
        (v481252 b true s k (algebraMap (w216463 p)[X] (w857780 p) H)) := by
  have ha := w370039 l hl b s k X H
  simp only [← w426942, map_sub] at ha
  rwa [w165183]

theorem w796847 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (b : w216463 p)
    (s : ℝ) (k : ℤ) (g h : w857780 p) :
    v481252 b true s k (v231836 l b (g + h) - v231836 l b g - v231836 l b h) ≤
      v481252 b true s k (p : w857780 p) * max (v481252 b true s k g) (v481252 b true s k h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (w216463 p)[X] (w857780 p) g.denom ≠ 0 := by simpa using hB
  have w745764 : algebraMap (w216463 p)[X] (w857780 p) h.denom ≠ 0 := by simpa using hE
  have hsum : algebraMap (w216463 p)[X] (w857780 p) (g.num * h.denom + h.num * g.denom) /
      algebraMap (w216463 p)[X] (w857780 p) (g.denom * h.denom) = g + h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_add, map_mul]; field_simp
  have hR := w921847 l hl b s k (g.num * h.denom + h.num * g.denom) (g.denom * h.denom)
    (mul_ne_zero hB hE)
  rw [hsum] at hR
  have e : v231836 l b (g + h) - v231836 l b g - v231836 l b h =
      -(w642970 l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) - v231836 l b (g + h)) +
        (w642970 l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) -
          w642970 l b g.num g.denom - w642970 l b h.num h.denom) := by
    rw [w094947 l b g, w094947 l b h]; ring
  rw [e]
  have hmax : v481252 b true s k (g + h) ≤ max (v481252 b true s k g) (v481252 b true s k h) :=
    Valuation.map_add _ _ _
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR.trans (mul_le_mul_right hmax _)
  simp only [w642970]
  rw [map_mul (algebraMap (w216463 p)[X] (w857780 p)) g.denom h.denom,
    map_add (algebraMap (w216463 p)[X] (w857780 p)) (g.num * h.denom) (h.num * g.denom),
    map_mul (algebraMap (w216463 p)[X] (w857780 p)) g.num h.denom,
    map_mul (algebraMap (w216463 p)[X] (w857780 p)) h.num g.denom,
    w451177 _ _ _ _ _ _ _ _ _ (algebraMap (w216463 p)[X] (w857780 p) (w850021 l b (g.num * h.denom)))
      (algebraMap (w216463 p)[X] (w857780 p) (w850021 l b (h.num * g.denom))) _ hB' w745764]
  have w931373 : algebraMap (w216463 p)[X] (w857780 p) g.num * algebraMap (w216463 p)[X] (w857780 p) h.denom /
      (algebraMap (w216463 p)[X] (w857780 p) g.denom * algebraMap (w216463 p)[X] (w857780 p) h.denom) = g := by
    conv_rhs => rw [← hg]
    field_simp
  have w355847 : algebraMap (w216463 p)[X] (w857780 p) h.num * algebraMap (w216463 p)[X] (w857780 p) g.denom /
      (algebraMap (w216463 p)[X] (w857780 p) g.denom * algebraMap (w216463 p)[X] (w857780 p) h.denom) = h := by
    conv_rhs => rw [← hh]
    field_simp
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · have ha := w674202 l hl b s k (g.num * h.denom) (h.num * g.denom)
    rw [map_mul (algebraMap (w216463 p)[X] (w857780 p)) g.num h.denom,
      map_mul (algebraMap (w216463 p)[X] (w857780 p)) h.num g.denom] at ha
    exact w879800 _ _ _ _ _ _ _ _ ha w931373 w355847
  · have hm := w889694 l hl b s k 1 g.num h.denom
    rw [one_mul, one_mul] at hm
    exact (w704860 _ _ _ _ _ _ hm w931373).trans (mul_le_mul_right (le_max_left _ _) _)
  · have hm := w889694 l hl b s k 1 h.num g.denom
    rw [one_mul, one_mul] at hm
    exact (w704860 _ _ _ _ _ _ hm w355847).trans (mul_le_mul_right (le_max_right _ _) _)
  · have hm := w889694 l hl b s k
      (algebraMap (w216463 p)[X] (w857780 p) g.num * algebraMap (w216463 p)[X] (w857780 p) h.denom +
        algebraMap (w216463 p)[X] (w857780 p) h.num * algebraMap (w216463 p)[X] (w857780 p) g.denom) g.denom h.denom
    refine (w704860 _ _ _ _ _ (g + h) hm ?_).trans (mul_le_mul_right hmax _)
    conv_rhs => rw [← hg, ← hh]
    field_simp

theorem w871513 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (b : w216463 p)
    (s : ℝ) (k : ℤ) (g h : w857780 p) :
    v481252 b true s k (v231836 l b (g * h) - g * v231836 l b h - h * v231836 l b g) ≤
      v481252 b true s k (p : w857780 p) * (v481252 b true s k g * v481252 b true s k h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (w216463 p)[X] (w857780 p) g.denom ≠ 0 := by simpa using hB
  have w745764 : algebraMap (w216463 p)[X] (w857780 p) h.denom ≠ 0 := by simpa using hE
  have w728137 : algebraMap (w216463 p)[X] (w857780 p) (g.num * h.num) /
      algebraMap (w216463 p)[X] (w857780 p) (g.denom * h.denom) = g * h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_mul]; field_simp
  have hR := w921847 l hl b s k (g.num * h.num) (g.denom * h.denom) (mul_ne_zero hB hE)
  rw [w728137] at hR
  rw [← Valuation.map_mul (v481252 b true s k) g h]
  have e : v231836 l b (g * h) - g * v231836 l b h - h * v231836 l b g =
      -(w642970 l b (g.num * h.num) (g.denom * h.denom) - v231836 l b (g * h)) +
        (w642970 l b (g.num * h.num) (g.denom * h.denom) -
          algebraMap (w216463 p)[X] (w857780 p) g.num / algebraMap (w216463 p)[X] (w857780 p) g.denom *
            w642970 l b h.num h.denom -
          algebraMap (w216463 p)[X] (w857780 p) h.num / algebraMap (w216463 p)[X] (w857780 p) h.denom *
            w642970 l b g.num g.denom) := by
    rw [hg, hh, w094947 l b g, w094947 l b h]; ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR
  simp only [w642970]
  rw [map_mul (algebraMap (w216463 p)[X] (w857780 p)) g.denom h.denom,
    map_mul (algebraMap (w216463 p)[X] (w857780 p)) g.num h.num,
    w331408 _ _ _ _ _ _ _ _ _ _ hB' w745764]
  refine Valuation.map_sub_le _ ?_ ?_
  · have hm := w889694 l hl b s k 1 g.num h.num
    rw [one_mul, one_mul] at hm
    refine w704860 _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp
  · have hm := w889694 l hl b s k
      (algebraMap (w216463 p)[X] (w857780 p) g.num * algebraMap (w216463 p)[X] (w857780 p) h.num) g.denom h.denom
    refine w704860 _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp

theorem w353547 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (b : w216463 p)
    (s : ℝ) (k : ℤ) :
    v481252 b true s k (v231836 l b (p : w857780 p) - p) ≤
      v481252 b true s k (p : w857780 p) * v481252 b true s k (p : w857780 p) := by
  have hp0 : (p : w216463 p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp : algebraMap (w216463 p)[X] (w857780 p) (C (p : w216463 p)) / algebraMap (w216463 p)[X] (w857780 p) 1 =
      (p : w857780 p) := by simp
  have hR := w921847 l hl b s k (C (p : w216463 p)) 1 one_ne_zero
  rw [hp] at hR
  have hQ : w642970 l b (C (p : w216463 p)) 1 - (p : w857780 p) =
      algebraMap (w216463 p)[X] (w857780 p) (C ((p : w216463 p) * (l p - 1 - l 1))) := by
    unfold w642970
    rw [← C_1, w660779, w660779]
    simp only [map_one, one_mul, one_pow, div_one, mul_sub, mul_one, map_sub, map_mul]
    simp
    ring
  have e : v231836 l b (p : w857780 p) - p =
      -(w642970 l b (C (p : w216463 p)) 1 - v231836 l b (p : w857780 p)) +
        (w642970 l b (C (p : w216463 p)) 1 - p) := by ring
  rw [e]
  refine Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact hR) ?_
  rw [hQ, w426942, w165183]
  have h1 : ‖l 1‖ ≤ ‖(p : w216463 p)‖ := by
    have := hl.1 1 1 one_ne_zero one_ne_zero
    rwa [mul_one, sub_sub, ← two_mul, show l 1 - 2 * l 1 = -l 1 by ring, norm_neg] at this
  have h2 : ‖l p - 1 - l 1‖ ≤ ‖(p : w216463 p)‖ := by
    rw [sub_eq_add_neg (l p - 1)]
    exact (w585412 _ _).trans (max_le hl.2.2 (by rwa [norm_neg]))
  by_cases he : (p : w216463 p) * (l p - 1 - l 1) = 0
  · rw [he, C_0]
    simp [w991681, ex]
  rw [w354675 b _ s k he]
  have hb : ‖(p : w216463 p) * (l p - 1 - l 1)‖ ≤ ‖(p : w216463 p)‖ * ‖(p : w216463 p)‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  simpa using w369503 s k 0 _ _ he hp0 hb

theorem w926563 (p : ℕ) [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (b : w216463 p) (s : ℝ)
    (k : ℤ) : v090508 p (v481252 b true s k) (v231836 l b) :=
  ⟨w796847 l hl b s k, w871513 l hl b s k, w353547 l hl b s k⟩

theorem w332261 {p : ℕ} [Fact p.Prime] (x y : w216463 p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem w870209 (x y : ℝ) : mk x 0 * mk y 0 = mk (x + y) 0 := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem w970765 {x y : ℝ} (h : x ≤ y) : mk x 0 ≤ mk y 0 := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_mono ⟨h, le_rfl⟩

theorem w796444 (x : ℝ) (n : ℕ) : mk x 0 ^ n = mk (n * x) 0 := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rfl
  | succ n ih =>
    rw [pow_succ, ih, w870209]
    congr 1
    push_cast
    ring

theorem w375292 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → w216463 p)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, ‖f i‖ ≤ M) : ‖∑ i ∈ s, f i‖ ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (w332261 _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem w784058 {p : ℕ} [Fact p.Prime] {l : w216463 p → w216463 p} (hl : w586882 p l) :
    ‖l 1‖ ≤ ‖(p : w216463 p)‖ := by
  have h := hl.1 1 1 one_ne_zero one_ne_zero
  have e : l (1 * 1) - l 1 - l 1 = -l 1 := by rw [mul_one]; ring
  rwa [e, norm_neg] at h

theorem w230172 {p : ℕ} [Fact p.Prime] (j : ℕ) : ‖(j : w216463 p)‖ ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    exact (w332261 _ _).trans (max_le ih norm_one.le)

theorem w174883 {p : ℕ} [Fact p.Prime] {l : w216463 p → w216463 p} (hl : w586882 p l) (j : ℕ) :
    ‖(j : w216463 p) * l j‖ ≤ ‖(p : w216463 p)‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h2 := hl.2.1 (j : w216463 p) 1
    have hm : max ‖(j : w216463 p)‖ ‖(1 : w216463 p)‖ ≤ 1 := max_le (w230172 j) norm_one.le
    have h3 : ‖((j : w216463 p) + 1) * l ((j : w216463 p) + 1) - (j : w216463 p) * l j - 1 * l 1‖ ≤
        ‖(p : w216463 p)‖ :=
      h2.trans ((mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans (le_of_eq (mul_one _)))
    have e : ((j + 1 : ℕ) : w216463 p) * l ((j + 1 : ℕ) : w216463 p) =
        (((j : w216463 p) + 1) * l ((j : w216463 p) + 1) - (j : w216463 p) * l j - 1 * l 1) +
          ((j : w216463 p) * l j + 1 * l 1) := by push_cast; ring
    rw [e]
    refine (w332261 _ _).trans (max_le h3 ((w332261 _ _).trans (max_le ih ?_)))
    simpa using w784058 hl

theorem w556995 {p : ℕ} [Fact p.Prime] {l : w216463 p → w216463 p} (hl : w586882 p l) {β : w216463 p}
    (hβ : β ≠ 0) (m : ℕ) : ‖l (β ^ m) - (m : w216463 p) * l β‖ ≤ ‖(p : w216463 p)‖ := by
  induction m with
  | zero => simpa using w784058 hl
  | succ m ih =>
    have h := hl.1 (β ^ m) β (pow_ne_zero _ hβ) hβ
    have e : l (β ^ (m + 1)) - ((m + 1 : ℕ) : w216463 p) * l β =
        (l (β ^ m * β) - l (β ^ m) - l β) + (l (β ^ m) - (m : w216463 p) * l β) := by
      rw [pow_succ]; push_cast; ring
    rw [e]
    exact (w332261 _ _).trans (max_le h ih)

theorem w314020 {p : ℕ} [Fact p.Prime] {l : w216463 p → w216463 p} (hl : w586882 p l) {ι : Type*}
    (s : Finset ι) (f : ι → w216463 p) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, ‖f i‖ ≤ M) :
    ‖(∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)‖ ≤ ‖(p : w216463 p)‖ * M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, zero_mul, sub_zero, norm_zero]
    exact mul_nonneg (norm_nonneg _) hM
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hi' := h i (Finset.mem_insert_self _ _)
    have hs : ∀ j ∈ s, ‖f j‖ ≤ M := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hS := w375292 s f hM hs
    have h3 : ‖(f i + ∑ j ∈ s, f j) * l (f i + ∑ j ∈ s, f j) - f i * l (f i) -
        (∑ j ∈ s, f j) * l (∑ j ∈ s, f j)‖ ≤ ‖(p : w216463 p)‖ * M :=
      (hl.2.1 (f i) (∑ j ∈ s, f j)).trans
        (mul_le_mul_of_nonneg_left (max_le hi' hS) (norm_nonneg _))
    have e : (f i + ∑ j ∈ s, f j) * l (f i + ∑ j ∈ s, f j) -
        (f i * l (f i) + ∑ j ∈ s, f j * l (f j)) =
        ((f i + ∑ j ∈ s, f j) * l (f i + ∑ j ∈ s, f j) - f i * l (f i) -
          (∑ j ∈ s, f j) * l (∑ j ∈ s, f j)) +
        ((∑ j ∈ s, f j) * l (∑ j ∈ s, f j) - ∑ j ∈ s, f j * l (f j)) := by ring
    rw [e]
    exact (w332261 _ _).trans (max_le h3 (ih hs))

theorem w598233 {p : ℕ} [Fact p.Prime] {l : w216463 p → w216463 p} (hl : w586882 p l) (c β : w216463 p)
    (hβ : β ≠ 0) (n k : ℕ) {M : ℝ} (hM : 0 ≤ M) (hc : k ≤ n → ‖c * β ^ (n - k)‖ ≤ M) :
    ‖c * (n.choose k : w216463 p) * β ^ (n - k) * l (c * (n.choose k : w216463 p) * β ^ (n - k)) -
      c * (n.choose k : w216463 p) * β ^ (n - k) * (l c + ((n - k : ℕ) : w216463 p) * l β)‖ ≤
      ‖(p : w216463 p)‖ * M := by
  have w729626 : 0 ≤ ‖(p : w216463 p)‖ * M := mul_nonneg (norm_nonneg _) hM
  by_cases w999132 : k ≤ n
  swap
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp w999132)]
    simpa using w729626
  by_cases hc0 : c = 0
  · simpa [hc0] using w729626
  set C : w216463 p := (n.choose k : w216463 p) with w517777
  set q : w216463 p := β ^ (n - k) with hq
  have w819175 : C ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos w999132).ne'
  have w190203 : q ≠ 0 := pow_ne_zero _ hβ
  have w177481 : ‖C‖ ≤ 1 := w230172 _
  have hT : ‖c * C * q‖ ≤ M := by
    have := hc w999132
    rw [norm_mul] at this
    rw [norm_mul, norm_mul]
    calc ‖c‖ * ‖C‖ * ‖q‖ ≤ ‖c‖ * 1 * ‖q‖ := by gcongr
      _ ≤ M := by rw [mul_one]; exact this
  have e : c * C * q * l (c * C * q) - c * C * q * (l c + ((n - k : ℕ) : w216463 p) * l β) =
      ((c * C * q * (l (c * (C * q)) - l c - l (C * q)) +
        c * C * q * (l (C * q) - l C - l q)) +
        c * C * q * (l q - ((n - k : ℕ) : w216463 p) * l β)) + c * q * (C * l C) := by
    rw [← mul_assoc c C q]; ring
  rw [e]
  have w747348 : ‖c * C * q * (l (c * (C * q)) - l c - l (C * q))‖ ≤ ‖(p : w216463 p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : w216463 p)‖]
    exact mul_le_mul hT (hl.1 _ _ hc0 (mul_ne_zero w819175 w190203)) (norm_nonneg _) hM
  have w583709 : ‖c * C * q * (l (C * q) - l C - l q)‖ ≤ ‖(p : w216463 p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : w216463 p)‖]
    exact mul_le_mul hT (hl.1 _ _ w819175 w190203) (norm_nonneg _) hM
  have w462446 : ‖c * C * q * (l q - ((n - k : ℕ) : w216463 p) * l β)‖ ≤ ‖(p : w216463 p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : w216463 p)‖]
    exact mul_le_mul hT (w556995 hl hβ _) (norm_nonneg _) hM
  have w810668 : ‖c * q * (C * l C)‖ ≤ ‖(p : w216463 p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : w216463 p)‖]
    exact mul_le_mul (hc w999132) (w174883 hl _) (norm_nonneg _) hM
  exact (w332261 _ _).trans (max_le ((w332261 _ _).trans
    (max_le ((w332261 _ _).trans (max_le w747348 w583709)) w462446)) w810668)

theorem w273635 {p : ℕ} [Fact p.Prime] (a : w216463 p) (s : ℝ) (P : (w216463 p)[X]) :
    v481252 a true s 0 (algebraMap (w216463 p)[X] (w857780 p) P) = w991681 a true s 0 P :=
  Classical.choose_spec (w415297 p a true s 0) P

theorem w323338 {p : ℕ} [Fact p.Prime] (a : w216463 p) (s : ℝ) (P : (w216463 p)[X]) (n : ℕ)
    (hn : (ex a P).coeff n ≠ 0) :
    mk (Real.log ‖(ex a P).coeff n‖ + n * s) 0 ≤
      v481252 a true s 0 (algebraMap (w216463 p)[X] (w857780 p) P) := by
  rw [w273635]
  unfold w991681
  have h := Finset.le_sup (f := fun n : ℕ => mk ((if true then Real.log ‖(ex a P).coeff n‖ else 0) +
    (n : ℝ) * s) (0 * (n : ℤ))) (mem_support_iff.mpr hn)
  simpa using h

theorem w849639 {p : ℕ} [Fact p.Prime] (a : w216463 p) (s t : ℝ) (P : (w216463 p)[X])
    (h : ∀ n, (ex a P).coeff n ≠ 0 → Real.log ‖(ex a P).coeff n‖ + n * s ≤ t) :
    v481252 a true s 0 (algebraMap (w216463 p)[X] (w857780 p) P) ≤ mk t 0 := by
  rw [w273635]
  unfold w991681
  refine Finset.sup_le fun n hn => ?_
  simp only [↓reduceIte, zero_mul]
  exact w970765 (h n (mem_support_iff.mp hn))

theorem w104068 {p : ℕ} [Fact p.Prime] (a : w216463 p) (s t : ℝ) (e : w216463 p)
    (he : ‖e‖ ≤ Real.exp t) :
    v481252 a true s 0 (algebraMap (w216463 p)[X] (w857780 p) (C e)) ≤ mk t 0 := by
  refine w849639 a s t _ fun n hn => ?_
  simp only [ex, C_comp, coeff_C] at hn ⊢
  split_ifs at hn ⊢ with h0
  · subst h0
    have hpos : 0 < ‖e‖ := norm_pos_iff.mpr hn
    simpa using (Real.log_le_iff_le_exp hpos).mpr he
  · exact absurd rfl hn

theorem w313251 {p : ℕ} [Fact p.Prime] (a : w216463 p) (s : ℝ) :
    mk (Real.log ‖(p : w216463 p)‖) 0 ≤ v481252 a true s 0 (p : w857780 p) := by
  have hp : (p : w216463 p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have e : (p : w857780 p) = algebraMap (w216463 p)[X] (w857780 p) (C (p : w216463 p)) := by simp
  have h := w323338 a s (C (p : w216463 p)) 0 (by simpa [ex] using hp)
  rw [e]
  simpa [ex] using h

theorem w922983 {p : ℕ} [Fact p.Prime] (a b : w216463 p) (s : ℝ) (hb : ‖b - a‖ ≤ Real.exp s) :
    v481252 a true s 0 (algebraMap (w216463 p)[X] (w857780 p) (X - C b)) ≤ mk s 0 := by
  refine w849639 a s s _ fun n hn => ?_
  rcases n with _ | _ | n
  · simp only [ex, sub_comp, X_comp, C_comp, coeff_sub, coeff_add, coeff_X_zero, coeff_C_zero,
      zero_add] at hn ⊢
    have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr hn
    rw [norm_sub_rev] at hpos
    have := (Real.log_le_iff_le_exp hpos).mpr hb
    rw [norm_sub_rev]
    simpa using this
  · simp [ex, coeff_X] at hn ⊢
  · exfalso
    apply hn
    simp [ex, coeff_X]

theorem w959212 {p : ℕ} [Fact p.Prime] (a b : w216463 p) (s t : ℝ) (hb : ‖b - a‖ ≤ Real.exp s)
    (N : ℕ) (e : ℕ → w216463 p) (h : ∀ k ∈ Finset.range N, ‖e k‖ ≤ Real.exp (t - k * s)) :
    v481252 a true s 0 (algebraMap (w216463 p)[X] (w857780 p) (∑ k ∈ Finset.range N, C (e k) * (X - C b) ^ k)) ≤
      mk t 0 := by
  rw [map_sum]
  refine Valuation.map_sum_le _ fun k hk => ?_
  rw [map_mul, map_pow, Valuation.map_mul, Valuation.map_pow]
  calc _ ≤ mk (t - k * s) 0 * mk s 0 ^ k :=
        mul_le_mul' (w104068 a s _ _ (h k hk)) (pow_le_pow_left' (w922983 a b s hb) k)
    _ = mk t 0 := by
        rw [w796444, w870209]
        congr 1
        ring

theorem w161191 {p : ℕ} [Fact p.Prime] (a : w216463 p) (P : (w216463 p)[X]) :
    (ex a P).natDegree = P.natDegree := by
  rw [ex, ← taylor_apply, natDegree_taylor]

theorem w760398 {p : ℕ} [Fact p.Prime] (a b : w216463 p) (P : (w216463 p)[X]) (k : ℕ) :
    (ex b P).coeff k = ∑ n ∈ Finset.range (P.natDegree + 1),
      (ex a P).coeff n * (n.choose k : w216463 p) * (b - a) ^ (n - k) := by
  have e1 : ex b P = taylor (b - a) (ex a P) := by
    simp only [ex, ← taylor_apply, taylor_taylor, sub_add_cancel]
  rw [e1, taylor_coeff, hasseDeriv_apply, eval_sum,
    sum_over_range' _ (fun n => by simp) (P.natDegree + 1)
      (by rw [w161191]; exact Nat.lt_succ_self _)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [eval_monomial]
  ring

theorem w578798 {p : ℕ} [Fact p.Prime] (N : ℕ) (f : ℕ → w216463 p) (q : (w216463 p)[X]) :
    (∑ n ∈ Finset.range N, C (f n) * X ^ n).comp q = ∑ n ∈ Finset.range N, C (f n) * q ^ n := by
  simp [sum_comp, mul_comp]

theorem w199250 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (b : w216463 p) (P : (w216463 p)[X]) :
    w850021 l b P = ∑ k ∈ Finset.range (P.natDegree + 1),
      C ((ex b P).coeff k * l ((ex b P).coeff k)) * (X - C b) ^ k := by
  rw [w850021, sum_over_range' _ (fun n => by simp) (P.natDegree + 1)
    (by rw [w161191]; exact Nat.lt_succ_self _), w578798]

theorem w687002 {p : ℕ} [Fact p.Prime] (a : w216463 p) (P : (w216463 p)[X]) :
    P = ∑ n ∈ Finset.range (P.natDegree + 1), C ((ex a P).coeff n) * (X - C a) ^ n := by
  have e1 : P = (ex a P).comp (X - C a) := by
    rw [ex, comp_assoc]
    simp
  conv_lhs => rw [e1, as_sum_range_C_mul_X_pow' (ex a P)
    (by rw [w161191]; exact Nat.lt_succ_self (P.natDegree))]
  rw [w578798]

theorem w822528 {p : ℕ} [Fact p.Prime] (a b : w216463 p) (N n : ℕ) (hn : n < N) :
    ∑ k ∈ Finset.range N, C ((n.choose k : w216463 p) * (b - a) ^ (n - k)) * (X - C b) ^ k =
      (X - C a) ^ n := by
  have e : X - C a = (X - C b) + C (b - a) := by rw [C_sub]; ring
  have hsub : Finset.range (n + 1) ⊆ Finset.range N := fun x hx => by
    simp only [Finset.mem_range] at hx ⊢; omega
  rw [e, add_pow, ← Finset.sum_subset hsub (fun k _ hk => ?_)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, map_pow, map_natCast]
    ring
  · rw [Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem w113460 {p : ℕ} [Fact p.Prime] (a b : w216463 p) (N n : ℕ) (hn : n < N) :
    ∑ k ∈ Finset.range N,
      C (((n - k : ℕ) : w216463 p) * (n.choose k : w216463 p) * (b - a) ^ (n - k)) * (X - C b) ^ k =
      C (b - a) * (n : (w216463 p)[X]) * (X - C a) ^ (n - 1) := by
  rcases n with _ | m
  · simp
  rw [Nat.add_one_sub_one, ← w822528 a b N m (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have w083233 : ((m + 1 - k : ℕ) : w216463 p) * ((m + 1).choose k : w216463 p) =
      ((m + 1 : ℕ) : w216463 p) * (m.choose k : w216463 p) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, mul_comm, ← Nat.choose_mul_succ_eq, mul_comm]
  by_cases hk : k ≤ m
  · have hp : (b - a) ^ (m + 1 - k) = (b - a) * (b - a) ^ (m - k) := by
      rw [Nat.sub_add_comm hk, pow_succ, mul_comm]
    rw [w083233, hp]
    simp only [map_mul, map_pow, map_natCast]
    ring
  · rw [not_le] at hk
    have h0 : ((m + 1 - k : ℕ) : w216463 p) * ((m + 1).choose k : w216463 p) = 0 := by
      rw [w083233, Nat.choose_eq_zero_of_lt hk]; simp
    rw [h0, Nat.choose_eq_zero_of_lt hk]
    simp

theorem w585970 {p : ℕ} [Fact p.Prime] (a : w216463 p) (P : (w216463 p)[X]) :
    derivative P = ∑ n ∈ Finset.range (P.natDegree + 1),
      C ((ex a P).coeff n) * ((n : (w216463 p)[X]) * (X - C a) ^ (n - 1)) := by
  conv_lhs => rw [w687002 a P]
  rw [derivative_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [derivative_C_mul, derivative_pow]
  simp

theorem w349847 {p : ℕ} [Fact p.Prime] (N : ℕ) (w : ℕ → w216463 p) (u : ℕ → ℕ → w216463 p)
    (Y : (w216463 p)[X]) :
    ∑ n ∈ Finset.range N, C (w n) * ∑ k ∈ Finset.range N, C (u n k) * Y ^ k =
      ∑ k ∈ Finset.range N, C (∑ n ∈ Finset.range N, w n * u n k) * Y ^ k := by
  simp only [Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
  rw [C_mul]
  ring

theorem w315869 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (a b : w216463 p) (P : (w216463 p)[X]) :
    w850021 l b P - w850021 l a P - C ((b - a) * l (b - a)) * derivative P =
      ∑ k ∈ Finset.range (P.natDegree + 1), C ((ex b P).coeff k * l ((ex b P).coeff k) -
        ∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * (n.choose k : w216463 p) *
          (b - a) ^ (n - k) * (l ((ex a P).coeff n) + ((n - k : ℕ) : w216463 p) * l (b - a))) *
        (X - C b) ^ k := by
  have hA : w850021 l a P = ∑ k ∈ Finset.range (P.natDegree + 1),
      C (∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * l ((ex a P).coeff n) *
        ((n.choose k : w216463 p) * (b - a) ^ (n - k))) * (X - C b) ^ k := by
    rw [w199250 l a P, ← w349847]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [w822528 a b _ n (Finset.mem_range.mp hn)]
  have hB : C ((b - a) * l (b - a)) * derivative P = ∑ k ∈ Finset.range (P.natDegree + 1),
      C (∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * l (b - a) *
        (((n - k : ℕ) : w216463 p) * (n.choose k : w216463 p) * (b - a) ^ (n - k))) * (X - C b) ^ k := by
    rw [w585970 a P, Finset.mul_sum _ _ (C ((b - a) * l (b - a))), ← w349847]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [w113460 a b _ n (Finset.mem_range.mp hn)]
    rw [C_mul, C_mul]
    ring
  rw [w199250 l b P, hA, hB, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sub_mul, ← sub_mul, ← C_sub, ← C_sub]
  congr 2
  rw [sub_sub, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun n _ => by ring

theorem w497363 {p : ℕ} [Fact p.Prime] (c β : w216463 p) (s L : ℝ) (n k : ℕ) (w999132 : k ≤ n)
    (hc : ‖c‖ ≤ Real.exp (L - n * s)) (hβ : ‖β‖ ≤ Real.exp s) :
    ‖c * β ^ (n - k)‖ ≤ Real.exp (L - k * s) := by
  rw [norm_mul, norm_pow]
  calc ‖c‖ * ‖β‖ ^ (n - k) ≤ Real.exp (L - n * s) * Real.exp s ^ (n - k) := by gcongr
    _ = Real.exp (L - k * s) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub w999132]
      congr 1
      ring

theorem w820848 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (a b : w216463 p)
    (s : ℝ) (hb : ‖b - a‖ ≤ Real.exp s) (hba : b ≠ a) (P : (w216463 p)[X]) :
    v481252 a true s 0 (algebraMap (w216463 p)[X] (w857780 p)
      (w850021 l b P - w850021 l a P - C ((b - a) * l (b - a)) * derivative P)) ≤
      v481252 a true s 0 (p : w857780 p) * v481252 a true s 0 (algebraMap (w216463 p)[X] (w857780 p) P) := by
  by_cases hP : P = 0
  · subst hP
    simp [w850021, ex]
  have hex : ex a P ≠ 0 := by
    intro h
    apply hP
    rw [w687002 a P]
    simp [h]
  obtain ⟨n0, w143865, hmax⟩ := Finset.exists_max_image (ex a P).support
    (fun n => Real.log ‖(ex a P).coeff n‖ + n * s) (Polynomial.nonempty_support_iff.mpr hex)
  have hc : ∀ n, ‖(ex a P).coeff n‖ ≤
      Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - n * s) := by
    intro n
    by_cases h0 : (ex a P).coeff n = 0
    · rw [h0, norm_zero]; exact (Real.exp_pos _).le
    · have h1 := hmax n (mem_support_iff.mpr h0)
      have hpos : 0 < ‖(ex a P).coeff n‖ := norm_pos_iff.mpr h0
      rw [← Real.log_le_iff_le_exp hpos]
      linarith
  have hβ : b - a ≠ 0 := sub_ne_zero.mpr hba
  have hp : (p : w216463 p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have w032394 : ∀ k ∈ Finset.range (P.natDegree + 1),
      ‖(ex b P).coeff k * l ((ex b P).coeff k) -
        ∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * (n.choose k : w216463 p) *
          (b - a) ^ (n - k) * (l ((ex a P).coeff n) + ((n - k : ℕ) : w216463 p) * l (b - a))‖ ≤
        Real.exp (Real.log ‖(p : w216463 p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s) - k * s) := by
    intro k _
    have hM : 0 ≤ Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) :=
      (Real.exp_pos _).le
    have hT : ∀ n ∈ Finset.range (P.natDegree + 1),
        ‖(ex a P).coeff n * (n.choose k : w216463 p) * (b - a) ^ (n - k)‖ ≤
          Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) := by
      intro n _
      by_cases w999132 : k ≤ n
      · have h1 := w497363 _ _ s _ n k w999132 (hc n) hb
        rw [norm_mul, norm_mul]
        rw [norm_mul] at h1
        calc _ ≤ ‖(ex a P).coeff n‖ * 1 * ‖(b - a) ^ (n - k)‖ := by
              gcongr
              exact w230172 _
          _ ≤ _ := by rw [mul_one]; exact h1
      · rw [Nat.choose_eq_zero_of_lt (not_le.mp w999132)]
        simpa using hM
    have h1 := w314020 hl (Finset.range (P.natDegree + 1))
      (fun n => (ex a P).coeff n * (n.choose k : w216463 p) * (b - a) ^ (n - k)) hM hT
    rw [← w760398] at h1
    have h2 : ‖∑ n ∈ Finset.range (P.natDegree + 1),
        (ex a P).coeff n * (n.choose k : w216463 p) * (b - a) ^ (n - k) *
          l ((ex a P).coeff n * (n.choose k : w216463 p) * (b - a) ^ (n - k)) -
        ∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * (n.choose k : w216463 p) *
          (b - a) ^ (n - k) * (l ((ex a P).coeff n) + ((n - k : ℕ) : w216463 p) * l (b - a))‖ ≤
        ‖(p : w216463 p)‖ * Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) := by
      rw [← Finset.sum_sub_distrib]
      exact w375292 _ _ (mul_nonneg (norm_nonneg _) hM) fun n _ =>
        w598233 hl _ _ hβ n k hM fun w999132 => w497363 _ _ s _ n k w999132 (hc n) hb
    have e : ∀ x y z : w216463 p, x - z = (x - y) + (y - z) := fun x y z => by ring
    rw [e _ (∑ n ∈ Finset.range (P.natDegree + 1),
        (ex a P).coeff n * (n.choose k : w216463 p) * (b - a) ^ (n - k) *
          l ((ex a P).coeff n * (n.choose k : w216463 p) * (b - a) ^ (n - k)))]
    calc _ ≤ ‖(p : w216463 p)‖ * Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) :=
          (w332261 _ _).trans (max_le h1 h2)
      _ = _ := by
          rw [show Real.log ‖(p : w216463 p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s) - k * s =
            Real.log ‖(p : w216463 p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) by ring,
            Real.exp_add, Real.exp_log (norm_pos_iff.mpr hp)]
  rw [w315869]
  calc _ ≤ mk (Real.log ‖(p : w216463 p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s)) 0 :=
        w959212 a b s _ hb _ _ w032394
    _ = mk (Real.log ‖(p : w216463 p)‖) 0 * mk (Real.log ‖(ex a P).coeff n0‖ + n0 * s) 0 :=
        (w870209 _ _).symm
    _ ≤ _ := mul_le_mul' (w313251 a s) (w323338 a s P n0 (mem_support_iff.mp w143865))

theorem w954917 (p : ℕ) [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (a b : w216463 p) (s : ℝ)
    (hb : ‖b - a‖ ≤ Real.exp s) (g : w857780 p) :
    v481252 a true s 0 (v231836 l b g - v231836 l a g - algebraMap (w216463 p) (w857780 p) ((b - a) * l (b - a)) * w109557 p g) ≤
      v481252 a true s 0 (p : w857780 p) * v481252 a true s 0 g := by
  by_cases hba : b = a
  · subst hba
    simp
  have hQ : algebraMap (w216463 p)[X] (w857780 p) g.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (w216463 p)[X] (w857780 p))).mpr g.denom_ne_zero
  have hg : g = algebraMap (w216463 p)[X] (w857780 p) g.num / algebraMap (w216463 p)[X] (w857780 p) g.denom :=
    (RatFunc.num_div_denom g).symm
  have hD : ∀ P : (w216463 p)[X], w109557 p (algebraMap (w216463 p)[X] (w857780 p) P) =
      algebraMap (w216463 p)[X] (w857780 p) (derivative P) := (Classical.choose_spec (w064816 p)).2
  have w190810 : ∀ x : w216463 p, algebraMap (w216463 p)[X] (w857780 p) (C x) = algebraMap (w216463 p) (w857780 p) x :=
    fun x => by
      rw [IsScalarTower.algebraMap_apply (w216463 p) (w216463 p)[X] (w857780 p), Polynomial.algebraMap_eq]
  have w105040 : w109557 p g = (algebraMap (w216463 p)[X] (w857780 p) g.denom *
      algebraMap (w216463 p)[X] (w857780 p) (derivative g.num) - algebraMap (w216463 p)[X] (w857780 p) g.num *
      algebraMap (w216463 p)[X] (w857780 p) (derivative g.denom)) /
        algebraMap (w216463 p)[X] (w857780 p) g.denom ^ 2 := by
    conv_lhs => rw [hg]
    rw [Derivation.leibniz_div, hD, hD, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  have key : v231836 l b g - v231836 l a g - algebraMap (w216463 p) (w857780 p) ((b - a) * l (b - a)) * w109557 p g =
      (algebraMap (w216463 p)[X] (w857780 p) g.denom * algebraMap (w216463 p)[X] (w857780 p)
        (w850021 l b g.num - w850021 l a g.num - C ((b - a) * l (b - a)) * derivative g.num) -
        algebraMap (w216463 p)[X] (w857780 p) g.num * algebraMap (w216463 p)[X] (w857780 p)
        (w850021 l b g.denom - w850021 l a g.denom - C ((b - a) * l (b - a)) * derivative g.denom)) /
        algebraMap (w216463 p)[X] (w857780 p) g.denom ^ 2 := by
    unfold v231836
    rw [w105040]
    simp only [map_sub, map_mul, w190810]
    ring
  set v := v481252 a true s 0
  have hA : v (algebraMap (w216463 p)[X] (w857780 p) g.denom) ≠ 0 := (Valuation.ne_zero_iff v).mpr hQ
  have hnum : v (algebraMap (w216463 p)[X] (w857780 p) g.denom * algebraMap (w216463 p)[X] (w857780 p)
        (w850021 l b g.num - w850021 l a g.num - C ((b - a) * l (b - a)) * derivative g.num) -
        algebraMap (w216463 p)[X] (w857780 p) g.num * algebraMap (w216463 p)[X] (w857780 p)
        (w850021 l b g.denom - w850021 l a g.denom - C ((b - a) * l (b - a)) * derivative g.denom)) ≤
      v (p : w857780 p) * v (algebraMap (w216463 p)[X] (w857780 p) g.num) *
        v (algebraMap (w216463 p)[X] (w857780 p) g.denom) := by
    refine (Valuation.map_sub v _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_mul]
      calc _ ≤ v (algebraMap (w216463 p)[X] (w857780 p) g.denom) *
            (v (p : w857780 p) * v (algebraMap (w216463 p)[X] (w857780 p) g.num)) :=
            mul_le_mul' le_rfl (w820848 l hl a b s hb hba g.num)
        _ = _ := by rw [mul_comm]
    · rw [Valuation.map_mul]
      calc _ ≤ v (algebraMap (w216463 p)[X] (w857780 p) g.num) *
            (v (p : w857780 p) * v (algebraMap (w216463 p)[X] (w857780 p) g.denom)) :=
            mul_le_mul' le_rfl (w820848 l hl a b s hb hba g.denom)
        _ = _ := by rw [mul_left_comm, mul_assoc]
  rw [key]
  conv_rhs => rw [hg]
  rw [map_div₀, map_div₀, map_pow, div_eq_mul_inv, div_eq_mul_inv]
  calc _ ≤ v (p : w857780 p) * v (algebraMap (w216463 p)[X] (w857780 p) g.num) *
        v (algebraMap (w216463 p)[X] (w857780 p) g.denom) * (v (algebraMap (w216463 p)[X] (w857780 p) g.denom) ^ 2)⁻¹ :=
        mul_le_mul' hnum le_rfl
    _ = _ := by
      rw [pow_two, mul_inv_rev, ← mul_assoc, mul_assoc _ (v (algebraMap (w216463 p)[X] (w857780 p) g.denom)),
        mul_inv_cancel₀ hA, mul_one, mul_assoc]

def v566950 {p : ℕ} [Fact p.Prime] (s : ℝ) (x : w216463 p) : w216463 p :=
  Classical.epsilon fun y => ‖y - x‖ < Real.exp s

abbrev w362565 {p : ℕ} [Fact p.Prime] (a : w216463 p) (s : ℝ) : Type :=
  Option {x : w216463 p // ‖x - a‖ ≤ Real.exp s ∧ v566950 s x = x}

def w531359 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) (s : ℝ) (x : w216463 p) : w216463 p :=
  if ∃ y ∈ Z, ‖y - x‖ < Real.exp s then Classical.epsilon fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s
  else x

def w635675 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) (a : w216463 p) (s : ℝ) : w362565 a s → w216463 p
  | none => a
  | some x => w531359 Z s x.1

def w882494 {p : ℕ} [Fact p.Prime] {a : w216463 p} {s : ℝ} : w362565 a s → ℤ
  | none => 1
  | some _ => -1

theorem w776074 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem w998845 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := by
  unfold mk; rw [← WithZero.coe_inv, ← ofAdd_neg]; rfl

theorem w296406 (x : ℝ) (k : ℤ) : w553964 (mk x k) = x := by
  simp [w553964, mk]

theorem w234564 (x : ℝ) (k : ℤ) : w875373 (mk x k) = -k := by
  simp [w875373, mk]

theorem w514901 : w553964 0 = 0 := by simp [w553964]

theorem w678367 : w875373 0 = 0 := by simp [w875373]

theorem w179419 (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = mk x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [mk]⟩

theorem w079688 (x y : ℝ) (k j : ℤ) :
    mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk; rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]; exact Prod.Lex.toLex_le_toLex

theorem w529074 : (1 : Γ) = mk 0 0 := rfl

theorem w970352 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    w553964 (γ / δ) = w553964 γ - w553964 δ := by
  obtain ⟨x, k, rfl⟩ := w179419 γ hγ
  obtain ⟨y, j, rfl⟩ := w179419 δ hδ
  rw [div_eq_mul_inv, w998845, w776074]
  simp only [w296406]; ring

theorem w115917 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    w875373 (γ / δ) = w875373 γ - w875373 δ := by
  obtain ⟨x, k, rfl⟩ := w179419 γ hγ
  obtain ⟨y, j, rfl⟩ := w179419 δ hδ
  rw [div_eq_mul_inv, w998845, w776074]
  simp only [w234564]; ring

theorem w830642 {p : ℕ} [Fact p.Prime] (v : Valuation (w857780 p) Γ) (g : w857780 p)
    (hg : g ≠ 0) :
    v g = v (algebraMap (w216463 p)[X] (w857780 p) g.num) / v (algebraMap (w216463 p)[X] (w857780 p) g.denom) ∧
    v (algebraMap (w216463 p)[X] (w857780 p) g.num) ≠ 0 ∧
    v (algebraMap (w216463 p)[X] (w857780 p) g.denom) ≠ 0 := by
  refine ⟨by rw [← map_div₀, RatFunc.num_div_denom], ?_, ?_⟩
  · rw [Valuation.ne_zero_iff, Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective _),
      RatFunc.num_eq_zero_iff]
    exact hg
  · rw [Valuation.ne_zero_iff, Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective _)]
    exact RatFunc.denom_ne_zero g

theorem w912262 {p : ℕ} [Fact p.Prime] (v w : Valuation (w857780 p) Γ)
    (h : ∀ P, w553964 (v (algebraMap (w216463 p)[X] (w857780 p) P)) = w553964 (w (algebraMap (w216463 p)[X] (w857780 p) P)))
    (g : w857780 p) : w553964 (v g) = w553964 (w g) := by
  by_cases hg : g = 0
  · simp [hg]
  obtain ⟨w573381, hv1, w291978⟩ := w830642 v g hg
  obtain ⟨hw, hw1, w503105⟩ := w830642 w g hg
  rw [w573381, hw, w970352 _ _ hv1 w291978, w970352 _ _ hw1 w503105, h, h]

theorem w128686 {p : ℕ} [Fact p.Prime] (v : Valuation (w857780 p) Γ)
    (h : ∀ P, w875373 (v (algebraMap (w216463 p)[X] (w857780 p) P)) = 0) (g : w857780 p) : w875373 (v g) = 0 := by
  by_cases hg : g = 0
  · simp [hg, w678367]
  obtain ⟨w573381, hv1, w291978⟩ := w830642 v g hg
  rw [w573381, w115917 _ _ hv1 w291978, h, h, sub_zero]

theorem w549590 {p : ℕ} [Fact p.Prime] (a : w216463 p) (t : Bool) (s : ℝ) (k : ℤ)
    (P : (w216463 p)[X]) : v481252 a t s k (algebraMap (w216463 p)[X] (w857780 p) P) = w991681 a t s k P := by
  unfold v481252; exact Classical.choose_spec (w415297 p a t s k) P

theorem w812160 {p : ℕ} [Fact p.Prime] (a : w216463 p) (P : (w216463 p)[X]) :
    ex a P = taylor a P := by
  rw [taylor_apply]; rfl

theorem w869274 {p : ℕ} [Fact p.Prime] (a : w216463 p) (P : (w216463 p)[X]) (h : P ≠ 0) :
    ex a P ≠ 0 := by
  rw [w812160, Ne, taylor_eq_zero]; exact h

theorem w300643 {p : ℕ} [Fact p.Prime] (a : w216463 p) (t : Bool) (s : ℝ) (k : ℤ) :
    w991681 a t s k (0 : (w216463 p)[X]) = 0 := by
  simp only [w991681, ex, zero_comp, support_zero, Finset.sup_empty]; rfl

theorem w608925 {p : ℕ} [Fact p.Prime] (a : w216463 p) (s : ℝ) (k : ℤ)
    (P : (w216463 p)[X]) (h : P ≠ 0) : ∃ n ∈ (ex a P).support,
      w991681 a true s k P = mk (Real.log ‖(ex a P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) := by
  unfold w991681
  exact Finset.exists_mem_eq_sup _ (nonempty_support_iff.mpr (w869274 a P h)) _

theorem w041238 {p : ℕ} [Fact p.Prime] (a : w216463 p) (s : ℝ) (k : ℤ) (P : (w216463 p)[X])
    (n : ℕ) (hn : n ∈ (ex a P).support) :
    mk (Real.log ‖(ex a P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ w991681 a true s k P := by
  unfold w991681
  exact Finset.le_sup (f := fun n : ℕ =>
    mk ((if true then Real.log ‖(ex a P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ))) hn

theorem w363466 {p : ℕ} [Fact p.Prime] (a : w216463 p) (s : ℝ) (k : ℤ) (P : (w216463 p)[X])
    (n : ℕ) (hn : n ∈ (ex a P).support) :
    Real.log ‖(ex a P).coeff n‖ + n * s ≤ w553964 (w991681 a true s k P) := by
  have hP : P ≠ 0 := by
    rintro rfl; simp [ex] at hn
  obtain ⟨m, -, he⟩ := w608925 a s k P hP
  have hle := w041238 a s k P n hn
  rw [he] at hle ⊢
  rw [w296406]
  rcases (w079688 _ _ _ _).mp hle with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem w093223 {p : ℕ} [Fact p.Prime] (Q : (w216463 p)[X]) (t : w216463 p) (s M : ℝ)
    (ht : ‖t‖ ≤ Real.exp s) (hM : ∀ m, Q.coeff m ≠ 0 → Real.log ‖Q.coeff m‖ + m * s ≤ M)
    (n : ℕ) (hn : (taylor t Q).coeff n ≠ 0) : Real.log ‖(taylor t Q).coeff n‖ + n * s ≤ M := by
  have key : ‖(taylor t Q).coeff n‖ ≤ Real.exp (M - n * s) := by
    rw [taylor_coeff, eval_eq_sum_range]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le ?_
    intro i _
    rw [hasseDeriv_coeff, norm_mul, norm_mul, norm_pow]
    by_cases hq : Q.coeff (i + n) = 0
    · rw [hq, norm_zero, mul_zero, zero_mul]; exact (Real.exp_pos _).le
    have h1 := hM _ hq
    have hc : ‖(((i + n).choose n : ℕ) : w216463 p)‖ ≤ 1 :=
      IsUltrametricDist.norm_natCast_le_one (w216463 p) _
    have hq' : ‖Q.coeff (i + n)‖ ≤ Real.exp (M - ((i + n : ℕ) : ℝ) * s) := by
      rw [← Real.exp_log (norm_pos_iff.mpr hq)]; exact Real.exp_le_exp.mpr (by linarith)
    have ht' : ‖t‖ ^ i ≤ Real.exp (i * s) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (norm_nonneg _) ht i
    calc ‖(((i + n).choose n : ℕ) : w216463 p)‖ * ‖Q.coeff (i + n)‖ * ‖t‖ ^ i
        ≤ 1 * Real.exp (M - ((i + n : ℕ) : ℝ) * s) * Real.exp (i * s) := by gcongr
      _ = Real.exp (M - n * s) := by
        rw [one_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hpos : 0 < ‖(taylor t Q).coeff n‖ := norm_pos_iff.mpr hn
  have h2 := Real.log_le_log hpos key
  rw [Real.log_exp] at h2; linarith

theorem w905313 {p : ℕ} [Fact p.Prime] (a b : w216463 p) (s : ℝ) (k : ℤ)
    (hb : ‖b - a‖ ≤ Real.exp s) (P : (w216463 p)[X]) :
    w553964 (w991681 b true s k P) = w553964 (w991681 a true s 0 P) := by
  by_cases hP : P = 0
  · subst hP; rw [w300643, w300643]
  have gen : ∀ (c d : w216463 p) (w456038 w475049 : ℤ), ‖d - c‖ ≤ Real.exp s →
      w553964 (w991681 d true s w456038 P) ≤ w553964 (w991681 c true s w475049 P) := by
    intro c d w456038 w475049 hcd
    obtain ⟨n, hn, he⟩ := w608925 d s w456038 P hP
    have hex : ex d P = taylor (d - c) (ex c P) := by
      rw [w812160, w812160, taylor_taylor, sub_add_cancel]
    rw [he, w296406]
    rw [hex] at hn ⊢
    exact w093223 (ex c P) (d - c) s _ hcd
      (fun m hm => w363466 c s w475049 P m (mem_support_iff.mpr hm)) n
      (mem_support_iff.mp hn)
  exact le_antisymm (gen a b k 0 hb) (gen b a 0 k (by rwa [norm_sub_rev]))

theorem w824081 {p : ℕ} [Fact p.Prime] (x : w216463 p) :
    algebraMap (w216463 p) (w857780 p) x = algebraMap (w216463 p)[X] (w857780 p) (C x) := by
  rw [IsScalarTower.algebraMap_apply (w216463 p) (w216463 p)[X] (w857780 p)]; rfl

theorem w151039 {p : ℕ} [Fact p.Prime] (a : w216463 p) (s : ℝ) (k : ℤ) (x : w216463 p)
    (hx : x ≠ 0) : w991681 a true s k (C x) = mk (Real.log ‖x‖) 0 := by
  unfold w991681 ex; rw [C_comp, support_C hx, Finset.sup_singleton]
  simp

theorem w111934 {p : ℕ} [Fact p.Prime] (b : w216463 p) (s : ℝ) (k : ℤ) (x : w216463 p)
    (hx : x ≠ 0) : v481252 b true s k (algebraMap (w216463 p) (w857780 p) x) = mk (Real.log ‖x‖) 0 := by
  rw [w824081, w549590, w151039 _ _ _ _ hx]

theorem w647775 {p : ℕ} [Fact p.Prime] (b : w216463 p) (s : ℝ) (k : ℤ) (x : w216463 p) :
    w875373 (v481252 b true s k (algebraMap (w216463 p) (w857780 p) x)) = 0 := by
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero, w678367]
  rw [w111934 _ _ _ _ hx, w234564]; rfl

theorem w503298 {p : ℕ} [Fact p.Prime] (a : w216463 p) (s : ℝ) :
    v481252 a true s 0 (p : w857780 p) < 1 := by
  have hp0 : (p : w216463 p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hn : ‖(p : w216463 p)‖ = ‖(p : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p]; exact PadicAlgCl.norm_extends p _
  have w463900 : Real.log ‖(p : w216463 p)‖ < 0 :=
    Real.log_neg (norm_pos_iff.mpr hp0) (hn ▸ Padic.norm_p_lt_one)
  rw [← map_natCast (algebraMap (w216463 p) (w857780 p)) p, w111934 _ _ _ _ hp0,
    w529074, lt_iff_not_ge, w079688]
  rintro (h | ⟨h, -⟩) <;> linarith

theorem w924027 {p : ℕ} [Fact p.Prime] (a : w216463 p) (s : ℝ) (g : w857780 p) :
    w875373 (v481252 a true s 0 g) = 0 := by
  refine w128686 _ (fun P => ?_) g
  rw [w549590]
  by_cases hP : P = 0
  · rw [hP, w300643, w678367]
  obtain ⟨n, -, he⟩ := w608925 a s 0 P hP
  rw [he, w234564]; simp

theorem w711881 {p : ℕ} [Fact p.Prime] (a ρ : w216463 p) (s : ℝ) (hρ : ρ ≠ 0)
    (w691115 : Real.log ‖ρ‖ = s) (P : (w216463 p)[X]) : ∃ x : w216463 p,
      v481252 a true s 0 (algebraMap (w216463 p)[X] (w857780 p) P) =
        v481252 a true s 0 (algebraMap (w216463 p) (w857780 p) x) := by
  by_cases hP : P = 0
  · exact ⟨0, by simp [hP]⟩
  obtain ⟨n, hn, he⟩ := w608925 a s 0 P hP
  have hc := mem_support_iff.mp hn
  refine ⟨(ex a P).coeff n * ρ ^ n, ?_⟩
  rw [w549590, he, w111934 _ _ _ _ (mul_ne_zero hc (pow_ne_zero _ hρ)),
    norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.mpr hc)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hρ)), Real.log_pow, w691115]
  simp

theorem w680829 {p : ℕ} [Fact p.Prime] (a ρ : w216463 p) (s : ℝ) (hρ : ρ ≠ 0)
    (w691115 : Real.log ‖ρ‖ = s) (g : w857780 p) :
    ∃ x : w216463 p, v481252 a true s 0 g = v481252 a true s 0 (algebraMap (w216463 p) (w857780 p) x) := by
  by_cases hg : g = 0
  · exact ⟨0, by simp [hg]⟩
  obtain ⟨w573381, -, -⟩ := w830642 (v481252 a true s 0) g hg
  obtain ⟨x, hx⟩ := w711881 a ρ s hρ w691115 g.num
  obtain ⟨y, hy⟩ := w711881 a ρ s hρ w691115 g.denom
  exact ⟨x / y, by rw [w573381, hx, hy, ← map_div₀ (v481252 a true s 0),
    ← map_div₀ (algebraMap (w216463 p) (w857780 p))]⟩

theorem w992189 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) (a : w216463 p) (s : ℝ)
    (d : w362565 a s) : ‖w635675 Z a s d - a‖ ≤ Real.exp s := by
  rcases d with _ | ⟨x, hx, -⟩
  · simp [w635675, (Real.exp_pos s).le]
  · simp only [w635675, w531359]
    split_ifs with h
    · have he := Classical.epsilon_spec (p := fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) h
      calc ‖Classical.epsilon (fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) - a‖
          = ‖(Classical.epsilon (fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) - x) + (x - a)‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ Real.exp s := max_le he.2.le hx
    · exact hx

theorem w990968 {p : ℕ} [Fact p.Prime] (a ρ : w216463 p) (s : ℝ) (hρ : ρ ≠ 0)
    (w691115 : Real.log ‖ρ‖ = s) :
    ∃ σ : w857780 p, (∀ P : (w216463 p)[X], v481252 a true s 0 (Polynomial.aeval σ P) =
        P.support.sup fun n => v481252 a true s 0 (algebraMap (w216463 p) (w857780 p) (P.coeff n))) ∧
      ∀ g, g ≠ 0 → ∃ P Q : (w216463 p)[X], v481252 a true s 0
        (g - Polynomial.aeval σ P / Polynomial.aeval σ Q) < v481252 a true s 0 g := by
  have hA : ∀ P : (w216463 p)[X],
      Polynomial.aeval (algebraMap (w216463 p)[X] (w857780 p) (C ρ⁻¹ * (X - C a))) P =
        algebraMap (w216463 p)[X] (w857780 p) (P.comp (C ρ⁻¹ * (X - C a))) := fun P => by
    rw [Polynomial.aeval_algebraMap_apply, ← comp_eq_aeval]
  refine ⟨algebraMap (w216463 p)[X] (w857780 p) (C ρ⁻¹ * (X - C a)), fun P => ?_, fun g hg => ?_⟩
  · rw [hA, w549590]
    have hex : ex a (P.comp (C ρ⁻¹ * (X - C a))) = P.comp (C ρ⁻¹ * X) := by
      unfold ex
      rw [comp_assoc, mul_comp, C_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
    unfold w991681; rw [hex]
    have hsupp : (P.comp (C ρ⁻¹ * X)).support = P.support := by
      ext n; simp [mem_support_iff, hρ]
    rw [hsupp]
    refine Finset.sup_congr rfl fun n hn => ?_
    have hc := mem_support_iff.mp hn
    rw [w111934 _ _ _ _ hc, comp_C_mul_X_coeff, norm_mul, norm_pow, norm_inv,
      Real.log_mul (norm_ne_zero_iff.mpr hc)
        (pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.mpr hρ))),
      Real.log_pow, Real.log_inv, w691115]
    simp only [ite_true]
    congr 1
    · ring
    · simp
  · refine ⟨g.num.comp (C a + C ρ * X), g.denom.comp (C a + C ρ * X), ?_⟩
    have hX : (C a + C ρ * X).comp (C ρ⁻¹ * (X - C a)) = (X : (w216463 p)[X]) := by
      rw [add_comp, mul_comp, C_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
        mul_inv_cancel₀ hρ, C_1, one_mul, add_sub_cancel]
    rw [hA, hA, comp_assoc, comp_assoc, hX, comp_X, comp_X, RatFunc.num_div_denom, sub_self,
      map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hg)

theorem w477005 {p : ℕ} [Fact p.Prime] (Q : (w216463 p)[X]) :
    algebraMap (w216463 p)[X] (w857780 p) Q ∈ Algebra.adjoin (w216463 p) {(RatFunc.X : w857780 p)} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨Q, by change aeval _ Q = _; rw [← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply,
    aeval_X_left_apply]⟩

theorem w838155 {p : ℕ} [Fact p.Prime] (g : w857780 p)
    (hg : g ∈ Algebra.adjoin (w216463 p) {(RatFunc.X : w857780 p)}) :
    ∃ P : (w216463 p)[X], g = algebraMap (w216463 p)[X] (w857780 p) P := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
  obtain ⟨P, rfl⟩ := hg
  exact ⟨P, by change aeval _ P = _; rw [← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply,
    aeval_X_left_apply]⟩

theorem w134250 {p : ℕ} [Fact p.Prime] (P : (w216463 p)[X]) :
    w109557 p (algebraMap (w216463 p)[X] (w857780 p) P) = algebraMap (w216463 p)[X] (w857780 p) (derivative P) := by
  unfold w109557; exact (Classical.choose_spec (w064816 p)).2 P

theorem w971370 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (s : ℝ) :
    ∀ g ∈ Algebra.adjoin (w216463 p) {(RatFunc.X : w857780 p)},
      w109557 p g ∈ Algebra.adjoin (w216463 p) {(RatFunc.X : w857780 p)} ∧
      (∀ b, v231836 l b g ∈ Algebra.adjoin (w216463 p) {(RatFunc.X : w857780 p)}) ∧
      ∀ b, 0 ≤ w875373 (v481252 b true s (-1) g) := by
  intro g hg
  obtain ⟨P, rfl⟩ := w838155 g hg
  refine ⟨?_, fun b => ?_, fun b => ?_⟩
  · rw [w134250]; exact w477005 _
  · unfold v231836
    rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one, one_pow, div_one, one_mul]
    exact Subalgebra.sub_mem _ (w477005 _)
      (Subalgebra.mul_mem _ (w477005 _) (w477005 _))
  · rw [w549590]
    by_cases hP : P = 0
    · rw [hP, w300643, w678367]
    obtain ⟨n, -, he⟩ := w608925 b s (-1) P hP
    rw [he, w234564]; omega

theorem w696549 (p : ℕ) [Fact p.Prime] (l : w216463 p → w216463 p) (Z : Finset (w216463 p)) (a c : w216463 p) :
    (∀ d : w362565 a (Real.log ‖c‖), ‖w635675 Z a (Real.log ‖c‖) d - a‖ ≤ Real.exp (Real.log ‖c‖)) ∧
    v481252 a true (Real.log ‖c‖) 0 (p : w857780 p) < 1 ∧
    (∀ g, w875373 (v481252 a true (Real.log ‖c‖) 0 g) = 0) ∧
    (∀ (b : w216463 p) (k : ℤ) (g : w857780 p), ‖b - a‖ ≤ Real.exp (Real.log ‖c‖) →
      w553964 (v481252 b true (Real.log ‖c‖) k g) = w553964 (v481252 a true (Real.log ‖c‖) 0 g)) ∧
    (∀ (b : w216463 p) (k : ℤ) (x : w216463 p), w875373 (v481252 b true (Real.log ‖c‖) k (algebraMap (w216463 p) (w857780 p) x)) = 0) ∧
    (∀ g, ∃ x : w216463 p, v481252 a true (Real.log ‖c‖) 0 g =
      v481252 a true (Real.log ‖c‖) 0 (algebraMap (w216463 p) (w857780 p) x)) ∧
    (∃ s : w857780 p, (∀ P : (w216463 p)[X], v481252 a true (Real.log ‖c‖) 0 (Polynomial.aeval s P) =
        P.support.sup fun n => v481252 a true (Real.log ‖c‖) 0 (algebraMap (w216463 p) (w857780 p) (P.coeff n))) ∧
      ∀ g, g ≠ 0 → ∃ P Q : (w216463 p)[X], v481252 a true (Real.log ‖c‖) 0
        (g - Polynomial.aeval s P / Polynomial.aeval s Q) < v481252 a true (Real.log ‖c‖) 0 g) ∧
    (∀ g ∈ Algebra.adjoin (w216463 p) {(RatFunc.X : w857780 p)},
      w109557 p g ∈ Algebra.adjoin (w216463 p) {(RatFunc.X : w857780 p)} ∧
      (∀ b, v231836 l b g ∈ Algebra.adjoin (w216463 p) {(RatFunc.X : w857780 p)}) ∧
      ∀ b, 0 ≤ w875373 (v481252 b true (Real.log ‖c‖) (-1) g)) := by
  set s := Real.log ‖c‖ with hs
  obtain ⟨ρ, hρ, w691115⟩ : ∃ ρ : w216463 p, ρ ≠ 0 ∧ Real.log ‖ρ‖ = s := by
    by_cases hc : c = 0
    · exact ⟨1, one_ne_zero, by simp [hs, hc]⟩
    · exact ⟨c, hc, rfl⟩
  refine ⟨fun d => w992189 Z a s d, w503298 a s, fun g => w924027 a s g,
    fun b k g hb => w912262 _ _ (fun P => ?_) g, fun b k x => w647775 b s k x,
    fun g => w680829 a ρ s hρ w691115 g, w990968 a ρ s hρ w691115,
    w971370 l s⟩
  rw [w549590, w549590]; exact w905313 a b s k hb P

theorem w992996 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem w361184 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := rfl

theorem w378549 : mk 0 0 = 1 := rfl

theorem w100904 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem w936027 {x y : ℝ} {k j : ℤ} : mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem w463563 {x y : ℝ} {k j : ℤ} : mk x k < mk y j ↔ x < y ∨ x = y ∧ k < j := by
  unfold mk
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem w184033 (x : ℝ) (k : ℤ) : w875373 (mk x k) = -k := by
  unfold w875373; rw [dif_neg (w100904 x k)]; rfl

theorem w999574 (x : ℝ) (k : ℤ) : w553964 (mk x k) = x := by
  unfold w553964; rw [dif_neg (w100904 x k)]; rfl

theorem w866612 {γ : Γ} (h : γ ≠ 0) : ∃ x k, γ = mk x k :=
  ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, (WithZero.coe_unzero h).symm⟩

theorem w259344 : w875373 (0 : Γ) = 0 := by
  unfold w875373; simp

theorem w166280 : w875373 (1 : Γ) = 0 := by
  rw [← w378549, w184033]; rfl

theorem w969287 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : w875373 (γ * δ) = w875373 γ + w875373 δ := by
  obtain ⟨x, k, rfl⟩ := w866612 hγ
  obtain ⟨y, j, rfl⟩ := w866612 hδ
  rw [w992996, w184033, w184033, w184033]; ring

theorem w336473 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : w553964 (γ * δ) = w553964 γ + w553964 δ := by
  obtain ⟨x, k, rfl⟩ := w866612 hγ
  obtain ⟨y, j, rfl⟩ := w866612 hδ
  rw [w992996, w999574, w999574, w999574]

theorem w072693 (γ : Γ) : w875373 γ⁻¹ = -w875373 γ := by
  by_cases h : γ = 0
  · subst h; rw [inv_zero, w259344]; rfl
  obtain ⟨x, k, rfl⟩ := w866612 h
  rw [w361184, w184033, w184033]

theorem w908682 {γ : Γ} (h : γ ≠ 0) : γ = mk (w553964 γ) (-w875373 γ) := by
  obtain ⟨x, k, rfl⟩ := w866612 h
  rw [w999574, w184033, neg_neg]

theorem w631747 {p : ℕ} [Fact p.Prime] (b : w216463 p) (s : ℝ) (k : ℤ) {x : w216463 p}
    (hx : x ≠ 0) : w991681 b true s k (C x) = mk (Real.log ‖x‖) 0 := by
  have h1 : ex b (C x) = C x := by simp [ex]
  unfold w991681; rw [h1, support_C hx, Finset.sup_singleton]; simp

theorem w577007 {p : ℕ} [Fact p.Prime] (b : w216463 p) (s : ℝ) (k : ℤ) :
    w991681 b true s k (X - C b) = mk s k := by
  have h1 : ex b (X - C b) = X := by simp [ex]
  unfold w991681; rw [h1, support_X, Finset.sup_singleton]; simp

def w479891 {p : ℕ} [Fact p.Prime] (α : w216463 p) : w857780 p :=
  algebraMap (w216463 p)[X] (w857780 p) (X - C α)

theorem w109182 {p : ℕ} [Fact p.Prime] (b : w216463 p) (s : ℝ) (k : ℤ) (P : (w216463 p)[X]) :
    v481252 b true s k (algebraMap (w216463 p)[X] (w857780 p) P) = w991681 b true s k P :=
  Classical.choose_spec (w415297 p b true s k) P

theorem w235365 {p : ℕ} [Fact p.Prime] (x : w216463 p) :
    algebraMap (w216463 p) (w857780 p) x = algebraMap (w216463 p)[X] (w857780 p) (C x) := by
  rw [IsScalarTower.algebraMap_apply (w216463 p) (w216463 p)[X] (w857780 p), Polynomial.algebraMap_eq]

theorem w061040 {p : ℕ} [Fact p.Prime] (b : w216463 p) (s : ℝ) (k : ℤ) {x : w216463 p}
    (hx : x ≠ 0) : v481252 b true s k (algebraMap (w216463 p) (w857780 p) x) = mk (Real.log ‖x‖) 0 := by
  rw [w235365, w109182, w631747 b s k hx]

theorem w062373 {p : ℕ} [Fact p.Prime] (b : w216463 p) (s : ℝ) (k : ℤ) :
    v481252 b true s k (w479891 b) = mk s k := by
  unfold w479891; rw [w109182, w577007]

theorem w125025 {p : ℕ} [Fact p.Prime] (b : w216463 p) (s : ℝ) (k : ℤ) (x : w216463 p) :
    w875373 (v481252 b true s k (algebraMap (w216463 p) (w857780 p) x)) = 0 := by
  by_cases hx : x = 0
  · subst hx; rw [map_zero, map_zero, w259344]
  rw [w061040 b s k hx, w184033, neg_zero]

theorem w823802 {p : ℕ} [Fact p.Prime] (α : w216463 p) : w479891 α ≠ 0 :=
  RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero α)

theorem w376426 {p : ℕ} [Fact p.Prime] (b α : w216463 p) :
    w479891 α = w479891 b + algebraMap (w216463 p) (w857780 p) (b - α) := by
  unfold w479891; rw [w235365, ← map_add]; congr 1; rw [C_sub]; ring

theorem w651579 {p : ℕ} [Fact p.Prime] (b : w216463 p) (s : ℝ) {k : ℤ} (hk : k ≠ 0)
    (α : w216463 p) : w875373 (v481252 b true s k (w479891 α)) =
      if v481252 b true s k (algebraMap (w216463 p) (w857780 p) (b - α)) < mk s k then -k else 0 := by
  rw [w376426 b α]
  split_ifs with h
  · rw [Valuation.map_add_eq_of_lt_left _ (by rwa [w062373]), w062373,
      w184033]
  · have w713276 : v481252 b true s k (algebraMap (w216463 p) (w857780 p) (b - α)) ≠ mk s k := by
      intro he
      have := w125025 b s k (b - α)
      rw [he, w184033] at this; exact hk (neg_eq_zero.mp this)
    have hlt : mk s k < v481252 b true s k (algebraMap (w216463 p) (w857780 p) (b - α)) :=
      lt_of_le_of_ne (not_lt.mp h) (Ne.symm w713276)
    rw [Valuation.map_add_eq_of_lt_right _ (by rwa [w062373]), w125025]

theorem w831449 {p : ℕ} [Fact p.Prime] (P : (w216463 p)[X]) :
    algebraMap (w216463 p)[X] (w857780 p) P =
      algebraMap (w216463 p) (w857780 p) P.leadingCoeff * (P.roots.map w479891).prod := by
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (k := w216463 p) (p := P))
  conv_lhs => rw [← h]
  rw [map_mul, map_multiset_prod, Multiset.map_map, w235365]; rfl

theorem w615407 {p : ℕ} [Fact p.Prime] (V : Valuation (w857780 p) Γ) {x y : w857780 p}
    (hx : x ≠ 0) (hy : y ≠ 0) : w875373 (V (x * y)) = w875373 (V x) + w875373 (V y) := by
  rw [map_mul]; exact w969287 ((V.ne_zero_iff).mpr hx) ((V.ne_zero_iff).mpr hy)

theorem w791101 {p : ℕ} [Fact p.Prime] (M : Multiset (w216463 p)) :
    (M.map w479891).prod ≠ 0 :=
  Multiset.prod_ne_zero (by simp [w823802])

theorem w532804 {p : ℕ} [Fact p.Prime] (V : Valuation (w857780 p) Γ) (M : Multiset (w216463 p)) :
    w875373 (V (M.map w479891).prod) = (M.map fun α => w875373 (V (w479891 α))).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [w166280]
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons,
      w615407 V (w823802 a) (w791101 M), ih]
    simp

theorem w592419 {p : ℕ} [Fact p.Prime] (V : Valuation (w857780 p) Γ)
    (hV : ∀ x : w216463 p, w875373 (V (algebraMap (w216463 p) (w857780 p) x)) = 0) (g : w857780 p) (hg : g ≠ 0) :
    w875373 (V g) = (g.num.roots.map fun α => w875373 (V (w479891 α))).sum -
      (g.denom.roots.map fun α => w875373 (V (w479891 α))).sum := by
  have hn : g.num ≠ 0 := fun h => hg (by rw [← RatFunc.num_div_denom g, h, map_zero, zero_div])
  have hd : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hn' : algebraMap (w216463 p) (w857780 p) g.num.leadingCoeff ≠ 0 := by
    simpa using leadingCoeff_ne_zero.mpr hn
  have hd' : algebraMap (w216463 p) (w857780 p) g.denom.leadingCoeff ≠ 0 := by
    simpa using leadingCoeff_ne_zero.mpr hd
  have hD : algebraMap (w216463 p) (w857780 p) g.denom.leadingCoeff * (g.denom.roots.map w479891).prod
      ≠ 0 := mul_ne_zero hd' (w791101 _)
  conv_lhs => rw [← RatFunc.num_div_denom g, w831449 g.num, w831449 g.denom]
  rw [div_eq_mul_inv, w615407 V (mul_ne_zero hn' (w791101 _))
      (inv_ne_zero hD), map_inv₀, w072693,
    w615407 V hn' (w791101 _),
    w615407 V hd' (w791101 _),
    hV, hV, w532804, w532804]
  ring

theorem w019687 {p : ℕ} [Fact p.Prime] (b : w216463 p) (s : ℝ) (α : w216463 p) :
    v481252 b true s (-1) (algebraMap (w216463 p) (w857780 p) (b - α)) < mk s (-1) ↔ ‖α - b‖ < Real.exp s := by
  rw [norm_sub_rev]
  by_cases h : b - α = 0
  · rw [h, map_zero, map_zero, norm_zero]
    exact ⟨fun _ => Real.exp_pos s, fun _ => zero_lt_iff.mpr (w100904 _ _)⟩
  rw [w061040 b s _ h, w463563, ← Real.log_lt_iff_lt_exp (norm_pos_iff.mpr h)]
  constructor
  · rintro (h1 | ⟨_, h2⟩)
    · exact h1
    · omega
  · intro h1; exact Or.inl h1

theorem w301912 {p : ℕ} [Fact p.Prime] (b : w216463 p) (s : ℝ) (α : w216463 p) :
    v481252 b true s 1 (algebraMap (w216463 p) (w857780 p) (b - α)) < mk s 1 ↔ ‖α - b‖ ≤ Real.exp s := by
  rw [norm_sub_rev]
  by_cases h : b - α = 0
  · rw [h, map_zero, map_zero, norm_zero]
    exact ⟨fun _ => (Real.exp_pos s).le, fun _ => zero_lt_iff.mpr (w100904 _ _)⟩
  rw [w061040 b s _ h, w463563, ← Real.log_le_iff_le_exp (norm_pos_iff.mpr h)]
  constructor
  · rintro (h1 | ⟨h1, _⟩)
    · exact h1.le
    · exact h1.le
  · intro h1
    rcases h1.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by norm_num⟩

theorem w121328 {p : ℕ} [Fact p.Prime] (x y z : w216463 p) :
    ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖ := by
  have := IsUltrametricDist.norm_add_le_max (x - y) (y - z)
  rwa [sub_add_sub_cancel] at this

theorem w797697 {p : ℕ} [Fact p.Prime] (s : ℝ) (x : w216463 p) :
    ‖v566950 s x - x‖ < Real.exp s :=
  Classical.epsilon_spec (p := fun y => ‖y - x‖ < Real.exp s) ⟨x, by simp [Real.exp_pos]⟩

theorem w100190 {p : ℕ} [Fact p.Prime] (s : ℝ) {x y : w216463 p}
    (h : ‖x - y‖ < Real.exp s) : v566950 s x = v566950 s y := by
  unfold v566950; congr 1; funext z; apply propext; constructor
  · intro hz; exact lt_of_le_of_lt (w121328 z x y) (max_lt hz h)
  · intro hz; exact lt_of_le_of_lt (w121328 z y x) (max_lt hz (by rwa [norm_sub_rev]))

theorem w102616 {p : ℕ} [Fact p.Prime] (s : ℝ) (α : w216463 p) : v566950 s (v566950 s α) = v566950 s α :=
  w100190 s (w797697 s α)

theorem w643075 {p : ℕ} [Fact p.Prime] (s : ℝ) {x : w216463 p} (hx : v566950 s x = x)
    (α : w216463 p) : ‖α - x‖ < Real.exp s ↔ v566950 s α = x := by
  constructor
  · intro h; rw [w100190 s h, hx]
  · intro h; rw [← h, norm_sub_rev]; exact w797697 s α

theorem w404732 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) (s : ℝ) (x : w216463 p) :
    ‖w531359 Z s x - x‖ < Real.exp s := by
  unfold w531359; split_ifs with h
  · obtain ⟨y, hy, h2⟩ := h
    exact (Classical.epsilon_spec (p := fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) ⟨y, hy, h2⟩).2
  · simp [Real.exp_pos]

theorem w743344 {p : ℕ} [Fact p.Prime] (a : w216463 p) (s : ℝ) (α : w216463 p) :
    w875373 (v481252 a true s 1 (w479891 α)) = if ‖α - a‖ ≤ Real.exp s then -1 else 0 := by
  rw [w651579 a s one_ne_zero α]; simp only [w301912]

theorem w235979 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) (s : ℝ) {x : w216463 p}
    (hx : v566950 s x = x) (α : w216463 p) :
    w875373 (v481252 (w531359 Z s x) true s (-1) (w479891 α)) = if v566950 s α = x then 1 else 0 := by
  rw [w651579 _ s (by norm_num) α]; simp only [w019687]
  have : ‖α - w531359 Z s x‖ < Real.exp s ↔ v566950 s α = x := by
    rw [← w643075 s hx α]; constructor
    · intro h
      exact lt_of_le_of_lt (w121328 α (w531359 Z s x) x) (max_lt h (w404732 Z s x))
    · intro h
      exact lt_of_le_of_lt (w121328 α x (w531359 Z s x))
        (max_lt h (by rw [norm_sub_rev]; exact w404732 Z s x))
  simp only [this, neg_neg]

def w601103 {p : ℕ} [Fact p.Prime] (a : w216463 p) (s : ℝ) (α : w216463 p) : w362565 a s :=
  if h : ‖v566950 s α - a‖ ≤ Real.exp s ∧ v566950 s (v566950 s α) = v566950 s α then some ⟨v566950 s α, h⟩
  else none

theorem w585320 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) (a : w216463 p) (s : ℝ)
    (S : Finset (w362565 a s)) (α : w216463 p) (h0 : none ∈ S) (h1 : w601103 a s α ∈ S) :
    ∑ d ∈ S, w875373 (v481252 (w635675 Z a s d) true s (w882494 d) (w479891 α)) = 0 := by
  by_cases hα : ‖α - a‖ ≤ Real.exp s
  · have w573381 : ‖v566950 s α - a‖ ≤ Real.exp s ∧ v566950 s (v566950 s α) = v566950 s α :=
      ⟨le_trans (w121328 _ α a) (max_le (w797697 s α).le hα),
        w102616 s α⟩
    have hd : w601103 a s α = some ⟨v566950 s α, w573381⟩ := by
      unfold w601103; rw [dif_pos w573381]
    rw [hd] at h1
    have w167635 : ∀ d ∈ S, w875373 (v481252 (w635675 Z a s d) true s (w882494 d) (w479891 α)) =
        (if d = none then -1 else 0) + (if d = some ⟨v566950 s α, w573381⟩ then 1 else 0) := by
      intro d _
      rcases d with _ | x
      · show w875373 (v481252 a true s 1 (w479891 α)) = _
        rw [w743344, if_pos hα]; simp
      · show w875373 (v481252 (w531359 Z s x.1) true s (-1) (w479891 α)) = _
        rw [w235979 Z s x.2.2 α, if_neg (Option.some_ne_none x), zero_add]
        by_cases hx : v566950 s α = x.1
        · obtain rfl : x = ⟨v566950 s α, w573381⟩ := Subtype.ext hx.symm
          simp
        · rw [if_neg hx, if_neg (fun h => hx (congrArg Subtype.val (Option.some.inj h)).symm)]
    rw [Finset.sum_congr rfl w167635, Finset.sum_add_distrib, Finset.sum_ite_eq' S none,
      Finset.sum_ite_eq' S, if_pos h0, if_pos h1]
    norm_num
  · apply Finset.sum_eq_zero; intro d _
    rcases d with _ | x
    · show w875373 (v481252 a true s 1 (w479891 α)) = 0
      rw [w743344, if_neg hα]
    · show w875373 (v481252 (w531359 Z s x.1) true s (-1) (w479891 α)) = 0
      rw [w235979 Z s x.2.2 α, if_neg]; intro h; apply hα
      exact le_trans (w121328 α x.1 a)
        (max_le ((w643075 s x.2.2 α).mpr h).le x.2.1)

theorem w935398 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) (a : w216463 p) (s : ℝ)
    (x : {x : w216463 p // ‖x - a‖ ≤ Real.exp s ∧ v566950 s x = x}) (α : w216463 p)
    (h : w601103 a s α ≠ some x) :
    w875373 (v481252 (w531359 Z s x.1) true s (-1) (w479891 α)) = 0 := by
  rw [w235979 Z s x.2.2 α, if_neg]; intro he; apply h
  unfold w601103
  rw [dif_pos (by rw [he]; exact x.2)]; congr 1; exact Subtype.ext he

theorem w045213 {ι β : Type*} (S : Finset ι) (M : Multiset β) (f : ι → β → ℤ) :
    ∑ d ∈ S, (M.map (f d)).sum = (M.map fun α => ∑ d ∈ S, f d α).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => simp [Finset.sum_add_distrib, ih]

def w954269 {p : ℕ} [Fact p.Prime] (a : w216463 p) (s : ℝ) (g : w857780 p) : Finset (w362565 a s) :=
  insert none ((g.num.roots + g.denom.roots).toFinset.image (w601103 a s))

theorem w335983 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) (a : w216463 p) (s : ℝ)
    (g : w857780 p) (d : w362565 a s) (hd : d ∉ w954269 a s g) :
    w875373 (v481252 (w635675 Z a s d) true s (w882494 d) g) = 0 := by
  by_cases hg : g = 0
  · rw [hg, map_zero, w259344]
  rcases d with _ | x
  · exact absurd (Finset.mem_insert_self _ _) hd
  rw [w592419 _ (w125025 _ _ _) g hg]
  have hz : ∀ α ∈ g.num.roots + g.denom.roots,
      w875373 (v481252 (w635675 Z a s (some x)) true s (w882494 (some x)) (w479891 α)) = 0 := by
    intro α hα; apply w935398; intro he; apply hd
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr hα, he⟩)
  rw [Multiset.sum_eq_zero, Multiset.sum_eq_zero, sub_zero]
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact hz α (Multiset.mem_add.mpr (Or.inr hα))
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact hz α (Multiset.mem_add.mpr (Or.inl hα))

theorem w873649 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) (a : w216463 p) (s : ℝ) (g : w857780 p) :
    {d : w362565 a s | w875373 (v481252 (w635675 Z a s d) true s (w882494 d) g) ≠ 0}.Finite :=
  (w954269 a s g).finite_toSet.subset fun d hd => by
    by_contra h; exact hd (w335983 Z a s g d h)

theorem w561466 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) (a : w216463 p) (s : ℝ) (g : w857780 p) :
    ∑ᶠ d : w362565 a s, w875373 (v481252 (w635675 Z a s d) true s (w882494 d) g) = 0 := by
  rw [finsum_eq_sum_of_support_subset _ (s := w954269 a s g) fun d hd => by
    by_contra h; exact (Function.mem_support.mp hd) (w335983 Z a s g d h)]
  by_cases hg : g = 0
  · apply Finset.sum_eq_zero; intro d _; rw [hg, map_zero, w259344]
  rw [Finset.sum_congr rfl fun d _ => w592419 _ (w125025 _ _ _) g hg,
    Finset.sum_sub_distrib, w045213, w045213, Multiset.sum_eq_zero,
    Multiset.sum_eq_zero, sub_zero]
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact w585320 Z a s _ α (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr hα)), rfl⟩))
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact w585320 Z a s _ α (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hα)), rfl⟩))

theorem w740496 {p : ℕ} [Fact p.Prime] (V : Valuation (w857780 p) Γ) {x y : w857780 p}
    (hy : y ≠ 0) (h : V x < V y) : V (x / y) < 1 := by
  rw [Valuation.map_div]; exact (div_lt_one₀ (zero_lt_iff.mpr ((V.ne_zero_iff).mpr hy))).mpr h

theorem w709786 {p : ℕ} [Fact p.Prime] (V : Valuation (w857780 p) Γ) {x : w857780 p}
    (h : V (x - 1) < 1) : V x = 1 := by
  have := Valuation.map_one_add_of_lt V h; rwa [add_sub_cancel] at this

theorem w329126 {p : ℕ} [Fact p.Prime] (V : Valuation (w857780 p) Γ) {x y : w857780 p}
    (hx : V (x - 1) < 1) (hy : V (y - 1) < 1) : V (x * y - 1) < 1 := by
  have : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [this]; apply Valuation.map_add_lt V
  · rw [map_mul, w709786 V hx, one_mul]; exact hy
  · exact hx

theorem w534018 {p : ℕ} [Fact p.Prime] (V : Valuation (w857780 p) Γ) {x y : w857780 p}
    (hx : V (x - 1) < 1) (hy : V (y - 1) < 1) : V (x / y - 1) < 1 := by
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [zero_sub, Valuation.map_neg, map_one] at hy; exact lt_irrefl _ hy
  have : x / y - 1 = ((x - 1) - (y - 1)) / y := by field_simp; ring
  rw [this, Valuation.map_div, w709786 V hy, div_one]
  exact lt_of_le_of_lt (Valuation.map_sub V _ _) (max_lt hx hy)

theorem w752916 {p : ℕ} [Fact p.Prime] (V : Valuation (w857780 p) Γ) (u : w216463 p → w857780 p)
    (hu : ∀ α, V (u α - 1) < 1) (M : Multiset (w216463 p)) : V ((M.map u).prod - 1) < 1 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => rw [Multiset.map_cons, Multiset.prod_cons]; exact w329126 V (hu a) ih

theorem w194325 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : w875373 (γ ^ n) = n * w875373 γ := by
  induction n with
  | zero => simp [w166280]
  | succ n ih => rw [pow_succ, w969287 (pow_ne_zero _ h) h, ih]; push_cast; ring

theorem w598831 {p : ℕ} [Fact p.Prime] (y : w857780 p) (c : w216463 p → w216463 p) (e : w216463 p → ℕ)
    (u : w216463 p → w857780 p) (h : ∀ α, w479891 α = algebraMap (w216463 p) (w857780 p) (c α) * y ^ e α * u α)
    (M : Multiset (w216463 p)) : (M.map w479891).prod =
      algebraMap (w216463 p) (w857780 p) (M.map c).prod * y ^ (M.map e).sum * (M.map u).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, map_mul, pow_add]
    rw [h a]; ring

theorem w003639 {p : ℕ} [Fact p.Prime] (b : w216463 p) (s : ℝ) {k : ℤ} (hk : k ≠ 0) (α : w216463 p)
    (h : ¬ v481252 b true s k (algebraMap (w216463 p) (w857780 p) (b - α)) < mk s k) :
    mk s k < v481252 b true s k (algebraMap (w216463 p) (w857780 p) (b - α)) ∧ b - α ≠ 0 := by
  have w713276 : v481252 b true s k (algebraMap (w216463 p) (w857780 p) (b - α)) ≠ mk s k := by
    intro he; have := w125025 b s k (b - α); rw [he, w184033] at this
    exact hk (neg_eq_zero.mp this)
  refine ⟨lt_of_le_of_ne (not_lt.mp h) (Ne.symm w713276), fun h0 => h ?_⟩
  rw [h0, map_zero, map_zero]; exact zero_lt_iff.mpr (w100904 _ _)

theorem w698633 {p : ℕ} [Fact p.Prime] (b : w216463 p) (s : ℝ) {k : ℤ} (hk : k ≠ 0) :
    ∃ (c : w216463 p → w216463 p) (e : w216463 p → ℕ) (u : w216463 p → w857780 p), (∀ α, c α ≠ 0) ∧
      (∀ α, w479891 α = algebraMap (w216463 p) (w857780 p) (c α) * w479891 b ^ e α * u α) ∧
      ∀ α, v481252 b true s k (u α - 1) < 1 := by
  have w836084 : w479891 b ≠ 0 := w823802 b
  refine ⟨fun α => if v481252 b true s k (algebraMap (w216463 p) (w857780 p) (b - α)) < mk s k then 1 else b - α,
    fun α => if v481252 b true s k (algebraMap (w216463 p) (w857780 p) (b - α)) < mk s k then 1 else 0,
    fun α => if v481252 b true s k (algebraMap (w216463 p) (w857780 p) (b - α)) < mk s k then
      w479891 α / w479891 b else w479891 α / algebraMap (w216463 p) (w857780 p) (b - α),
    ?_, ?_, ?_⟩
  · intro α; by_cases h : v481252 b true s k (algebraMap (w216463 p) (w857780 p) (b - α)) < mk s k
    · simp only [h, if_true]; exact one_ne_zero
    · simp only [h, if_false]; exact (w003639 b s hk α h).2
  · intro α; by_cases h : v481252 b true s k (algebraMap (w216463 p) (w857780 p) (b - α)) < mk s k
    · simp only [h, if_true]; rw [map_one, one_mul, pow_one, mul_div_cancel₀ _ w836084]
    · simp only [h, if_false]
      have hC : algebraMap (w216463 p) (w857780 p) (b - α) ≠ 0 :=
        (_root_.map_ne_zero _).mpr (w003639 b s hk α h).2
      rw [pow_zero, mul_one, mul_div_cancel₀ _ hC]
  · intro α; by_cases h : v481252 b true s k (algebraMap (w216463 p) (w857780 p) (b - α)) < mk s k
    · simp only [h, if_true]
      have : w479891 α / w479891 b - 1 =
          algebraMap (w216463 p) (w857780 p) (b - α) / w479891 b := by
        rw [w376426 b α, add_div, div_self w836084]; ring
      rw [this]; exact w740496 _ w836084 (by rwa [w062373])
    · simp only [h, if_false]
      have hC : algebraMap (w216463 p) (w857780 p) (b - α) ≠ 0 :=
        (_root_.map_ne_zero _).mpr (w003639 b s hk α h).2
      have : w479891 α / algebraMap (w216463 p) (w857780 p) (b - α) - 1 =
          w479891 b / algebraMap (w216463 p) (w857780 p) (b - α) := by
        rw [w376426 b α, add_div, div_self hC]; ring
      rw [this]
      exact w740496 _ hC (by rw [w062373]; exact (w003639 b s hk α h).1)

theorem w113809 {p : ℕ} [Fact p.Prime] (b : w216463 p) (s : ℝ) {k : ℤ} (hk : k ≠ 0)
    (g : w857780 p) (hg1 : v481252 b true s k g ≤ 1) :
    ∃ x : w216463 p, v481252 b true s k (g - algebraMap (w216463 p) (w857780 p) x) < 1 := by
  by_cases hlt : v481252 b true s k g < 1
  · exact ⟨0, by rwa [map_zero, sub_zero]⟩
  have hV1 : v481252 b true s k g = 1 := le_antisymm hg1 (not_lt.mp hlt)
  have hg : g ≠ 0 := by rintro rfl; rw [map_zero] at hV1; exact zero_ne_one hV1
  obtain ⟨c, e, u, hc, w554030, hu⟩ := w698633 b s hk
  have hn : g.num ≠ 0 := fun h => hg (by rw [← RatFunc.num_div_denom g, h, map_zero, zero_div])
  have hd : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have w836084 : w479891 b ≠ 0 := w823802 b
  set V := v481252 b true s k with hV
  set w084172 := w479891 b with w316864
  set w265173 := (g.num.roots.map u).prod with w371901
  set w786159 := (g.denom.roots.map u).prod with w563258
  set nN := (g.num.roots.map e).sum with hnN
  set w354734 := (g.denom.roots.map e).sum with w446003
  set w369169 := (g.num.roots.map c).prod with w773064
  set w544874 := (g.denom.roots.map c).prod with w513159
  have w561938 : V (w265173 - 1) < 1 := w752916 V u hu g.num.roots
  have w665496 : V (w786159 - 1) < 1 := w752916 V u hu g.denom.roots
  have w662250 : w786159 ≠ 0 := fun h => by
    rw [h, zero_sub, Valuation.map_neg, map_one] at w665496; exact lt_irrefl _ w665496
  have hW : V (w265173 / w786159 - 1) < 1 := w534018 V w561938 w665496
  have w547309 : w265173 / w786159 ≠ 0 := fun h => by
    rw [h, zero_sub, Valuation.map_neg, map_one] at hW; exact lt_irrefl _ hW
  have w912229 : w369169 ≠ 0 := Multiset.prod_ne_zero (by simp [hc])
  have w948701 : w544874 ≠ 0 := Multiset.prod_ne_zero (by simp [hc])
  have hln : g.num.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have w760782 : g.denom.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hd
  have hA : algebraMap (w216463 p)[X] (w857780 p) g.num = algebraMap (w216463 p) (w857780 p) g.num.leadingCoeff *
      (algebraMap (w216463 p) (w857780 p) w369169 * w084172 ^ nN * w265173) := by
    rw [w831449, w598831 w084172 c e u w554030]
  have hB : algebraMap (w216463 p)[X] (w857780 p) g.denom = algebraMap (w216463 p) (w857780 p) g.denom.leadingCoeff *
      (algebraMap (w216463 p) (w857780 p) w544874 * w084172 ^ w354734 * w786159) := by
    rw [w831449, w598831 w084172 c e u w554030]
  set c0 := g.num.leadingCoeff * w369169 / (g.denom.leadingCoeff * w544874) with hc0
  have w614570 : c0 ≠ 0 := div_ne_zero (mul_ne_zero hln w912229) (mul_ne_zero w760782 w948701)
  have w819175 : algebraMap (w216463 p) (w857780 p) c0 ≠ 0 := (_root_.map_ne_zero _).mpr w614570
  have w036682 : g * w084172 ^ w354734 = algebraMap (w216463 p) (w857780 p) c0 * w084172 ^ nN * (w265173 / w786159) := by
    have hg' := RatFunc.num_div_denom g
    rw [hA, hB] at hg'
    rw [← hg', hc0, map_div₀, map_mul, map_mul]
    have h1 : algebraMap (w216463 p) (w857780 p) g.denom.leadingCoeff ≠ 0 := (_root_.map_ne_zero _).mpr w760782
    have h2 : algebraMap (w216463 p) (w857780 p) w544874 ≠ 0 := (_root_.map_ne_zero _).mpr w948701
    field_simp
  have w088828 : w875373 (V (g * w084172 ^ w354734)) =
      w875373 (V (algebraMap (w216463 p) (w857780 p) c0 * w084172 ^ nN * (w265173 / w786159))) := by rw [w036682]
  rw [w615407 V hg (pow_ne_zero _ w836084),
    w615407 V (mul_ne_zero w819175 (pow_ne_zero _ w836084)) w547309,
    w615407 V w819175 (pow_ne_zero _ w836084), map_pow, map_pow,
    w194325 ((V.ne_zero_iff).mpr w836084), w194325 ((V.ne_zero_iff).mpr w836084),
    w125025, hV1, w709786 V hW, w166280, w316864, w062373,
    w184033] at w088828
  have hnn : w354734 = nN := by
    have : (w354734 : ℤ) * -k = (nN : ℤ) * -k := by linarith
    exact_mod_cast mul_right_cancel₀ (neg_ne_zero.mpr hk) this
  rw [hnn] at w036682
  have hg2 : g = algebraMap (w216463 p) (w857780 p) c0 * (w265173 / w786159) := by
    apply mul_right_cancel₀ (pow_ne_zero nN w836084)
    rw [w036682]; ring
  refine ⟨c0, ?_⟩
  have hVc : V (algebraMap (w216463 p) (w857780 p) c0) = 1 := by
    have := hV1; rw [hg2, map_mul, w709786 V hW, mul_one] at this; exact this
  rw [hg2, ← mul_sub_one, map_mul, hVc, one_mul]; exact hW

theorem w172057 {p : ℕ} [Fact p.Prime] (b b' : w216463 p) (s : ℝ) (k k' : ℤ) (x : w216463 p) :
    v481252 b true s k (algebraMap (w216463 p) (w857780 p) x) = v481252 b' true s k' (algebraMap (w216463 p) (w857780 p) x) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [w061040 b s k hx, w061040 b' s k' hx]

theorem w503728 (p : ℕ) [Fact p.Prime] (Z : Finset (w216463 p)) (a c : w216463 p) :
    (∀ (d : w362565 a (Real.log ‖c‖)) (g : w857780 p),
      v481252 (w635675 Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (w882494 d) g ≤ 1 →
      ∃ x : w216463 p, v481252 (w635675 Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (w882494 d)
        (g - algebraMap (w216463 p) (w857780 p) x) < 1) ∧
    (∀ g : w857780 p, {d : w362565 a (Real.log ‖c‖) |
      w875373 (v481252 (w635675 Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (w882494 d) g) ≠ 0}.Finite) ∧
    (∀ g : w857780 p, ∑ᶠ d : w362565 a (Real.log ‖c‖),
      w875373 (v481252 (w635675 Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (w882494 d) g) = 0) ∧
    (∀ g : w857780 p, (∀ d : w362565 a (Real.log ‖c‖),
      v481252 (w635675 Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (w882494 d) g ≤ 1) →
      ∃ x : w216463 p, v481252 a true (Real.log ‖c‖) 0 (g - algebraMap (w216463 p) (w857780 p) x) < 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d g hg
    rcases d with _ | x
    · exact w113809 (k := 1) a _ one_ne_zero g hg
    · exact w113809 (k := -1) (w531359 Z _ x.1) _ (by norm_num) g hg
  · intro g; exact w873649 Z a _ g
  · intro g; exact w561466 Z a _ g
  · intro g hreg
    set s := Real.log ‖c‖ with hs
    have hE := w696549 p (fun y => y) Z a c
    obtain ⟨x, hx⟩ := w113809 (k := 1) a s one_ne_zero g (hreg none)
    refine ⟨x, ?_⟩
    set h := g - algebraMap (w216463 p) (w857780 p) x with hh
    by_cases h0 : h = 0
    · rw [h0, map_zero]; exact zero_lt_one
    have w240261 : ∀ d : w362565 a s,
        w553964 (v481252 (w635675 Z a s d) true s (w882494 d) h) = w553964 (v481252 a true s 0 h) :=
      fun d => hE.2.2.2.1 _ _ h (hE.1 d)
    have w713276 : ∀ (b : w216463 p) (k : ℤ), v481252 b true s k h ≠ 0 :=
      fun b k => (Valuation.ne_zero_iff _).mpr h0
    by_cases hL : w553964 (v481252 a true s 0 h) < 0
    · rw [w908682 (w713276 a 0), ← w378549, w463563]; exact Or.inl hL
    exfalso
    have w671639 : w553964 (v481252 a true s 1 h) = w553964 (v481252 a true s 0 h) := w240261 none
    have w974735 := hx
    rw [w908682 (w713276 a 1), ← w378549, w463563, w671639] at w974735
    rcases w974735 with w974735 | ⟨w262360, w088828⟩
    · exact hL w974735
    have hxv : v481252 a true s 1 (algebraMap (w216463 p) (w857780 p) x) ≤ 1 := by
      have : algebraMap (w216463 p) (w857780 p) x = g - h := by rw [hh]; ring
      rw [this]; exact le_trans (Valuation.map_sub _ _ _) (max_le (hreg none) hx.le)
    have hdn : ∀ y, 0 ≤ w875373 (v481252 (w635675 Z a s (some y)) true s (w882494 (some y)) h) := by
      intro y
      have h1 : v481252 (w635675 Z a s (some y)) true s (w882494 (some y)) h ≤ 1 := by
        rw [hh]; refine le_trans (Valuation.map_sub _ _ _) (max_le (hreg (some y)) ?_)
        rw [w172057 _ a s _ 1]; exact hxv
      rw [w908682 (w713276 _ _), ← w378549, w936027, w240261 (some y),
        w262360] at h1
      rcases h1 with h1 | ⟨_, h1⟩
      · exact absurd h1 (lt_irrefl 0)
      · linarith
    have hsum := w561466 Z a s h
    rw [finsum_eq_sum_of_support_subset _ (s := w954269 a s h) fun d hd => by
      by_contra hn; exact (Function.mem_support.mp hd) (w335983 Z a s h d hn)] at hsum
    rw [← Finset.add_sum_erase _ _ (by unfold w954269; exact Finset.mem_insert_self none _)]
      at hsum
    have hpos : 0 ≤ ∑ d ∈ (w954269 a s h).erase none,
        w875373 (v481252 (w635675 Z a s d) true s (w882494 d) h) := by
      apply Finset.sum_nonneg; intro d hd
      rcases d with _ | y
      · exact absurd rfl (Finset.ne_of_mem_erase hd)
      · exact hdn y
    have : 0 < w875373 (v481252 (w635675 Z a s none) true s (w882494 (none : w362565 a s)) h) := by
      show 0 < w875373 (v481252 a true s 1 h); linarith
    linarith

def star (p : ℕ) [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (Z : Finset (w216463 p)) (a c : w216463 p) :
    v895175 p (w216463 p) (w857780 p) (w109557 p) where
  w579066 := v481252 a true (Real.log ‖c‖) 0
  δ0 := v231836 l a
  Dir := w362565 a (Real.log ‖c‖)
  w d := v481252 (w635675 Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (w882494 d)
  δ d := v231836 l (w635675 Z a (Real.log ‖c‖) d)
  small := (w696549 p l Z a c).2.1
  w342915 := (w696549 p l Z a c).2.2.1
  size d g := (w696549 p l Z a c).2.2.2.1 _ _ g ((w696549 p l Z a c).1 d)
  const _ x := (w696549 p l Z a c).2.2.2.2.1 _ _ x
  scale := (w696549 p l Z a c).2.2.2.2.2.1
  value := (w503728 p Z a c).1
  fin := (w503728 p Z a c).2.1
  sum := (w503728 p Z a c).2.2.1
  regular := (w503728 p Z a c).2.2.2
  w121116 := w926563 p l hl a _ 0
  ap _ := w926563 p l hl _ _ _
  compat d := ⟨_, w954917 p l hl a _ _ ((w696549 p l Z a c).1 d)⟩

def w057009 {p : ℕ} [Fact p.Prime] (b : w216463 p) (g : w857780 p) : Set ℝ :=
  {σ | ∃ P ∈ ({g.num, g.denom} : Set (w216463 p)[X]), ∃ Q ∈ ({g.num, g.denom} : Set (w216463 p)[X]),
    ∃ i j : ℕ, i ≠ j ∧ (ex b P).coeff i ≠ 0 ∧ (ex b Q).coeff j ≠ 0 ∧
      Real.log ‖(ex b P).coeff i‖ + i * σ = Real.log ‖(ex b Q).coeff j‖ + j * σ}

def w059896 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) (base : Set (w857780 p)) : Prop :=
  ∀ g ∈ base, g ≠ 0 → ∀ x : w216463 p, g.num.eval x = 0 ∨ g.denom.eval x = 0 → x ∈ Z

theorem w791787 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem w055491 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := rfl

theorem w798580 (x y : ℝ) (k j : ℤ) : mk x k / mk y j = mk (x - y) (k - j) := by
  rw [div_eq_mul_inv, w055491, w791787, ← sub_eq_add_neg, ← sub_eq_add_neg]

theorem w653675 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem w758299 : (1 : Γ) = mk 0 0 := rfl

theorem w779623 (x y : ℝ) (k j : ℤ) : mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem w505001 (x y : ℝ) (k j : ℤ) : mk x k < mk y j ↔ x < y ∨ x = y ∧ k < j := by
  unfold mk
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem w561719 (x : ℝ) (k : ℤ) : w553964 (mk x k) = x := by
  unfold w553964
  split_ifs with h
  · exact absurd h (w653675 x k)
  · rfl

theorem w939460 (x : ℝ) (k : ℤ) : w875373 (mk x k) = -k := by
  unfold w875373
  split_ifs with h
  · exact absurd h (w653675 x k)
  · rfl

theorem w500357 {p : ℕ} [Fact p.Prime] (c : w216463 p) (t : Bool) (s : ℝ) (k : ℤ)
    (P : (w216463 p)[X]) : v481252 c t s k (algebraMap (w216463 p)[X] (w857780 p) P) = w991681 c t s k P :=
  Classical.choose_spec (w415297 p c t s k) P

theorem w682729 {p : ℕ} [Fact p.Prime] (v : Valuation (w857780 p) Γ) (g : w857780 p) :
    v g = v (algebraMap (w216463 p)[X] (w857780 p) g.num) / v (algebraMap (w216463 p)[X] (w857780 p) g.denom) := by
  conv_lhs => rw [← RatFunc.num_div_denom g]
  rw [map_div₀]

theorem w076881 {p : ℕ} [Fact p.Prime] (c : w216463 p) (P : (w216463 p)[X]) :
    (ex c P).comp (X - C c) = P := by
  simp [ex, Polynomial.comp_assoc]

theorem w435267 {p : ℕ} [Fact p.Prime] (c : w216463 p) {P : (w216463 p)[X]} (hP : P ≠ 0) :
    ex c P ≠ 0 := by
  intro h
  apply hP
  rw [← w076881 c P, h, Polynomial.zero_comp]

theorem w389667 {p : ℕ} [Fact p.Prime] (c : w216463 p) (k : ℤ) (P : (w216463 p)[X]) :
    w991681 c false 0 k P = (ex c P).support.sup fun n => mk 0 (k * n) := by
  simp [w991681]

theorem w862264 {p : ℕ} [Fact p.Prime] (c : w216463 p) (k : ℤ) {P : (w216463 p)[X]}
    (hP : P ≠ 0) : ∃ i ∈ (ex c P).support, w991681 c false 0 k P = mk 0 (k * i) ∧
      ∀ n ∈ (ex c P).support, k * (n : ℤ) ≤ k * i := by
  rw [w389667]
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup _
    (Polynomial.support_nonempty.2 (w435267 c hP)) (fun n : ℕ => mk 0 (k * n))
  refine ⟨i, hi, h, fun n hn => ?_⟩
  have := Finset.le_sup (f := fun n : ℕ => mk 0 (k * n)) hn
  rw [h, w779623] at this
  rcases this with h1 | h1
  · exact absurd h1 (lt_irrefl _)
  · exact h1.2

theorem w564923 {p : ℕ} [Fact p.Prime] (c : w216463 p) (P : (w216463 p)[X]) :
    ex c (derivative P) = derivative (ex c P) := by
  simp [ex, Polynomial.derivative_comp]

theorem w572469 {p : ℕ} [Fact p.Prime] (c : w216463 p) (k : ℤ) (P : (w216463 p)[X]) :
    w991681 c false 0 k (derivative P) ≤ w991681 c false 0 k P * mk 0 (-k) := by
  rw [w389667, w389667, w564923]
  refine Finset.sup_le fun n hn => ?_
  have h1 : n + 1 ∈ (ex c P).support := by
    rw [Polynomial.mem_support_iff] at hn ⊢
    intro h
    apply hn
    rw [Polynomial.coeff_derivative, h, zero_mul]
  have := Finset.le_sup (f := fun n : ℕ => mk 0 (k * n)) h1
  calc mk 0 (k * n) = mk 0 (k * ((n + 1 : ℕ) : ℤ)) * mk 0 (-k) := by
        rw [w791787]
        congr 1
        · ring
        · push_cast
          ring
    _ ≤ _ := mul_le_mul_left this _

theorem w542833 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (c : w216463 p) (P : (w216463 p)[X])
    (n : ℕ) : (ex c (w850021 l c P)).coeff n = (ex c P).coeff n * l ((ex c P).coeff n) := by
  have : ex c (w850021 l c P) = (ex c P).sum fun n x => C (x * l x) * X ^ n := by
    simp [ex, w850021, Polynomial.comp_assoc]
  rw [this, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, zero_mul]

theorem w085975 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (c : w216463 p) (k : ℤ)
    (P : (w216463 p)[X]) : w991681 c false 0 k (w850021 l c P) ≤ w991681 c false 0 k P := by
  rw [w389667, w389667]
  refine Finset.sup_mono fun n hn => ?_
  rw [Polynomial.mem_support_iff] at hn ⊢
  intro h
  apply hn
  rw [w542833, h, zero_mul]

theorem w387617 {p : ℕ} [Fact p.Prime] (x : w216463 p) :
    algebraMap (w216463 p) (w857780 p) x = algebraMap (w216463 p)[X] (w857780 p) (C x) := by
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem w420865 {p : ℕ} [Fact p.Prime] (c : w216463 p) (k : ℤ) {g : w857780 p} (hg : g ≠ 0) :
    ∃ j : ℤ, v481252 c false 0 k g = mk 0 j := by
  rw [w682729, w500357, w500357]
  obtain ⟨i, -, hi, -⟩ := w862264 c k (RatFunc.num_ne_zero hg)
  obtain ⟨j, -, hj, -⟩ := w862264 c k (RatFunc.denom_ne_zero g)
  exact ⟨_, by rw [hi, hj, w798580, sub_self]⟩

theorem w216928 {p : ℕ} [Fact p.Prime] (c : w216463 p) (k : ℤ) (g : w857780 p) :
    w553964 (v481252 c false 0 k g) = 0 := by
  by_cases hg : g = 0
  · rw [hg, map_zero]
    simp [w553964]
  · obtain ⟨j, hj⟩ := w420865 c k hg
    rw [hj, w561719]

theorem w203924 {p : ℕ} [Fact p.Prime] (c : w216463 p) (k : ℤ) (x : w216463 p) :
    w875373 (v481252 c false 0 k (algebraMap (w216463 p) (w857780 p) x)) = 0 := by
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero]
    simp [w875373]
  · rw [w387617, w500357, w389667]
    simp [ex, Polynomial.support_C hx, w939460]

theorem w529124 {p : ℕ} [Fact p.Prime] (P : (w216463 p)[X]) :
    w109557 p (algebraMap (w216463 p)[X] (w857780 p) P) = algebraMap (w216463 p)[X] (w857780 p) (derivative P) :=
  (Classical.choose_spec (w064816 p)).2 P

theorem w113425 {p : ℕ} [Fact p.Prime] (c : w216463 p) (k : ℤ) (g : w857780 p) :
    v481252 c false 0 k (w109557 p g) ≤ v481252 c false 0 k g * mk 0 (-k) := by
  have w920755 : ∀ P : (w216463 p)[X], v481252 c false 0 k (w109557 p (algebraMap (w216463 p)[X] (w857780 p) P)) ≤
      v481252 c false 0 k (algebraMap (w216463 p)[X] (w857780 p) P) * mk 0 (-k) := by
    intro P
    rw [w529124, w500357, w500357]
    exact w572469 c k P
  have w646646 : v481252 c false 0 k (algebraMap (w216463 p)[X] (w857780 p) g.denom) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  conv_lhs => rw [← RatFunc.num_div_denom g]
  conv_rhs => rw [w682729]
  set u := v481252 c false 0 k
  set N := algebraMap (w216463 p)[X] (w857780 p) g.num
  set M := algebraMap (w216463 p)[X] (w857780 p) g.denom
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have h1 : u (M * w109557 p N - N * w109557 p M) ≤ u M * u N * mk 0 (-k) := by
    refine (Valuation.map_sub u _ _).trans (max_le ?_ ?_)
    · rw [map_mul, mul_assoc]
      exact mul_le_mul_right (w920755 _) _
    · rw [map_mul, mul_comm (u M) (u N), mul_assoc]
      exact mul_le_mul_right (w920755 _) _
  rw [map_mul, map_pow, map_inv₀]
  calc (u M)⁻¹ ^ 2 * u (M * w109557 p N - N * w109557 p M) ≤ (u M)⁻¹ ^ 2 * (u M * u N * mk 0 (-k)) :=
        mul_le_mul_right h1 _
    _ = (u M)⁻¹ * u M * ((u M)⁻¹ * u N * mk 0 (-k)) := by rw [pow_two]; ac_rfl
    _ = u N / u M * mk 0 (-k) := by
      rw [inv_mul_cancel₀ w646646, one_mul, div_eq_mul_inv, mul_comm (u N)]

theorem w558295 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (c : w216463 p) (k : ℤ) (g : w857780 p) :
    v481252 c false 0 k (v231836 l c g) ≤ v481252 c false 0 k g := by
  have w646646 : v481252 c false 0 k (algebraMap (w216463 p)[X] (w857780 p) g.denom) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  conv_rhs => rw [w682729]
  unfold v231836
  set u := v481252 c false 0 k
  have hd : ∀ P : (w216463 p)[X], u (algebraMap (w216463 p)[X] (w857780 p) (w850021 l c P)) ≤
      u (algebraMap (w216463 p)[X] (w857780 p) P) := by
    intro P
    rw [w500357, w500357]
    exact w085975 l c k P
  set N := algebraMap (w216463 p)[X] (w857780 p) g.num
  set M := algebraMap (w216463 p)[X] (w857780 p) g.denom
  have h1 : u (M * algebraMap (w216463 p)[X] (w857780 p) (w850021 l c g.num) -
      N * algebraMap (w216463 p)[X] (w857780 p) (w850021 l c g.denom)) ≤ u M * u N := by
    refine (Valuation.map_sub u _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact mul_le_mul_right (hd _) _
    · rw [map_mul, mul_comm (u M) (u N)]
      exact mul_le_mul_right (hd _) _
  rw [map_div₀, map_pow, div_eq_mul_inv]
  calc _ ≤ u M * u N * (u M ^ 2)⁻¹ := mul_le_mul_left h1 _
    _ = (u M)⁻¹ * u M * (u N * (u M)⁻¹) := by rw [pow_two, mul_inv]; ac_rfl
    _ = u N / u M := by rw [inv_mul_cancel₀ w646646, one_mul, div_eq_mul_inv]

theorem w583574 (a b : ℤ) : mk 0 a ≤ mk 0 b ↔ a ≤ b := by
  rw [w779623]
  constructor
  · rintro (h | h)
    · exact absurd h (lt_irrefl _)
    · exact h.2
  · exact fun h => Or.inr ⟨rfl, h⟩

theorem w485526 (a b : ℤ) : mk 0 a < mk 0 b ↔ a < b := by
  rw [w505001]
  constructor
  · rintro (h | h)
    · exact absurd h (lt_irrefl _)
    · exact h.2
  · exact fun h => Or.inr ⟨rfl, h⟩

theorem w220421 {p : ℕ} [Fact p.Prime] (c : w216463 p) {k : ℤ} (hk : k ≠ 0) {g : w857780 p}
    (hg : v481252 c false 0 k g ≤ 1) :
    ∃ x : w216463 p, v481252 c false 0 k (g - algebraMap (w216463 p) (w857780 p) x) < 1 := by
  obtain ⟨i, hi, w483325, hmax⟩ := w862264 c k (RatFunc.denom_ne_zero g)
  have hci : (ex c g.denom).coeff i ≠ 0 := Polynomial.mem_support_iff.1 hi
  refine ⟨(ex c g.num).coeff i / (ex c g.denom).coeff i, ?_⟩
  set x := (ex c g.num).coeff i / (ex c g.denom).coeff i with w099048
  set R := g.num - C x * g.denom with w726349
  have hM : algebraMap (w216463 p)[X] (w857780 p) g.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  have hsub : g - algebraMap (w216463 p) (w857780 p) x =
      algebraMap (w216463 p)[X] (w857780 p) R / algebraMap (w216463 p)[X] (w857780 p) g.denom := by
    rw [w726349, map_sub, map_mul, sub_div, mul_div_assoc, div_self hM, mul_one,
      RatFunc.num_div_denom, w387617]
  have hNM : w991681 c false 0 k g.num ≤ mk 0 (k * i) := by
    rw [w682729, w500357, w500357, w483325] at hg
    calc w991681 c false 0 k g.num = w991681 c false 0 k g.num / mk 0 (k * i) * mk 0 (k * i) := by
          rw [div_mul_cancel₀ _ (w653675 _ _)]
      _ ≤ 1 * mk 0 (k * i) := mul_le_mul_left hg _
      _ = _ := one_mul _
  have w037024 : ex c R = ex c g.num - C x * ex c g.denom := by
    simp [w726349, ex, Polynomial.sub_comp, Polynomial.mul_comp]
  have hlt : ∀ n ∈ (ex c R).support, k * (n : ℤ) < k * i := by
    intro n hn
    rw [Polynomial.mem_support_iff, w037024, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hn
    have hni : n ≠ i := by
      rintro rfl
      apply hn
      rw [w099048, div_mul_cancel₀ _ hci, sub_self]
    have hle : k * (n : ℤ) ≤ k * i := by
      by_cases hN : (ex c g.num).coeff n = 0
      · have : (ex c g.denom).coeff n ≠ 0 := by
          intro h
          apply hn
          rw [hN, h, mul_zero, sub_zero]
        exact hmax n (Polynomial.mem_support_iff.2 this)
      · have h1 := Finset.le_sup (f := fun n : ℕ => mk 0 (k * n)) (Polynomial.mem_support_iff.2 hN)
        rw [← w389667] at h1
        exact (w583574 _ _).1 (h1.trans hNM)
    refine lt_of_le_of_ne hle fun h => hni ?_
    have := mul_left_cancel₀ hk h
    exact_mod_cast this
  rw [hsub, map_div₀, w500357, w500357, w483325]
  by_cases hR : R = 0
  · have h0 : w991681 c false 0 k 0 = 0 := by simp [w991681, ex]
    rw [hR, h0, zero_div]
    exact zero_lt_one
  · obtain ⟨j, hj, w380164, -⟩ := w862264 c k hR
    rw [w380164, w798580, sub_self, w758299, w485526]
    linarith [hlt j hj]

theorem w421926 {k : ℤ} (hk : k = 1 ∨ k = -1) {i j : ℕ} (hij : k * (j : ℤ) < k * i)
    (w670450 w387013 s : ℝ) (h : w670450 + i * s ≤ w387013 + j * s) :
    ∃ σ : ℝ, w670450 + i * σ = w387013 + j * σ ∧ (k : ℝ) * s ≤ k * σ := by
  have w713276 : (i : ℝ) - j ≠ 0 := by
    intro h'
    have : (i : ℤ) = j := by exact_mod_cast sub_eq_zero.1 h'
    rw [this] at hij
    exact lt_irrefl _ hij
  set σ := (w387013 - w670450) / ((i : ℝ) - j)
  have hσ : ((i : ℝ) - j) * σ = w387013 - w670450 := mul_div_cancel₀ _ w713276
  refine ⟨σ, by linear_combination hσ, ?_⟩
  rcases hk with rfl | rfl
  · have hij' : (j : ℝ) < i := by exact_mod_cast (by linarith : (j : ℤ) < i)
    push_cast
    by_contra hc
    rw [not_le] at hc
    have := mul_lt_mul_of_pos_left (by linarith : σ < s) (by linarith : (0 : ℝ) < i - j)
    linarith
  · have hij' : (i : ℝ) < j := by exact_mod_cast (by linarith : (i : ℤ) < j)
    push_cast
    by_contra hc
    rw [not_le] at hc
    have := mul_lt_mul_of_neg_left (by linarith : s < σ) (by linarith : (i : ℝ) - j < 0)
    linarith

theorem w156658 {p : ℕ} [Fact p.Prime] (c : w216463 p) {k : ℤ} (hk : k = 1 ∨ k = -1) (s : ℝ)
    (g : w857780 p) (w854758 : ∀ σ ∈ w057009 c g, (k : ℝ) * σ < k * s) {P : (w216463 p)[X]}
    (hP : P ∈ ({g.num, g.denom} : Set (w216463 p)[X])) (hP0 : P ≠ 0) :
    ∃ i ∈ (ex c P).support, w991681 c false 0 k P = mk 0 (k * i) ∧
      w991681 c true s k P = mk (Real.log ‖(ex c P).coeff i‖ + i * s) (k * i) := by
  obtain ⟨i, hi, hu, hmax⟩ := w862264 c k hP0
  refine ⟨i, hi, hu, ?_⟩
  have hdom : ∀ n ∈ (ex c P).support, n ≠ i →
      Real.log ‖(ex c P).coeff n‖ + n * s < Real.log ‖(ex c P).coeff i‖ + i * s := by
    intro n hn hni
    by_contra hle
    rw [not_lt] at hle
    have hlt : k * (n : ℤ) < k * i :=
      lt_of_le_of_ne (hmax n hn) (fun h => hni (by rcases hk with rfl | rfl <;> omega))
    obtain ⟨σ, hσ, w099518⟩ := w421926 hk hlt _ _ s hle
    have := w854758 σ ⟨P, hP, P, hP, i, n, fun h => hni h.symm, Polynomial.mem_support_iff.1 hi,
      Polynomial.mem_support_iff.1 hn, hσ⟩
    linarith
  show ((ex c P).support.sup fun n =>
    mk (Real.log ‖(ex c P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ))) = _
  apply le_antisymm
  · refine Finset.sup_le fun n hn => ?_
    by_cases hni : n = i
    · rw [hni]
    · rw [w779623]
      exact Or.inl (hdom n hn hni)
  · exact Finset.le_sup (f := fun n : ℕ =>
      mk (Real.log ‖(ex c P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ))) hi

theorem w563497 {p : ℕ} [Fact p.Prime] (l : w216463 p → w216463 p) (c : w216463 p) {k : ℤ}
    (hk : k = 1 ∨ k = -1) (s : ℝ) (T : Set (w857780 p)) (n : ℤ) (hn : n = 1 + k)
    (hT : ∀ g ∈ T, ∀ σ ∈ w057009 c g, (k : ℝ) * σ < k * s) :
    ∃ u : Valuation (w857780 p) Γ, (∀ g, w553964 (u g) = 0) ∧
      (∀ x : w216463 p, w875373 (u (algebraMap (w216463 p) (w857780 p) x)) = 0) ∧
      (∀ g, w109557 p g ≠ 0 → (0 ≤ w875373 (u g) → n ≤ w875373 (u (w109557 p g))) ∧
        n - 1 ≤ w875373 (u (w109557 p g)) - w875373 (u g)) ∧
      (∀ g, u (v231836 l c g) ≤ u g) ∧
      ∀ g ∈ T, w875373 (v481252 c true s k g) = w875373 (u g) ∧ (v481252 c true s k g ≤ 1 → u g ≤ 1) := by
  subst hn
  refine ⟨v481252 c false 0 k, w216928 c k, w203924 c k, ?_, w558295 l c k,
    ?_⟩
  · intro g w105040
    have hg : g ≠ 0 := by
      rintro rfl
      exact w105040 (map_zero _)
    obtain ⟨j, hj⟩ := w420865 c k hg
    obtain ⟨j', hj'⟩ := w420865 c k w105040
    have h1 := w113425 c k g
    rw [hj, hj', w791787, zero_add, w583574] at h1
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [hj, w939460] at h0
      have hle : v481252 c false 0 k g ≤ 1 := by
        rw [hj, w758299, w583574]
        omega
      obtain ⟨x, hx⟩ := w220421 c (by rcases hk with rfl | rfl <;> norm_num) hle
      have hD : w109557 p (g - algebraMap (w216463 p) (w857780 p) x) = w109557 p g := by
        rw [map_sub, Derivation.map_algebraMap, sub_zero]
      have w713276 : g - algebraMap (w216463 p) (w857780 p) x ≠ 0 := by
        intro h
        rw [h, map_zero] at hD
        exact w105040 hD.symm
      obtain ⟨m, hm⟩ := w420865 c k w713276
      have h2 := w113425 c k (g - algebraMap (w216463 p) (w857780 p) x)
      rw [hD, hj', hm, w791787, zero_add, w583574] at h2
      rw [hm, w758299, w485526] at hx
      rw [hj', w939460]
      omega
    · rw [hj, hj', w939460, w939460]
      omega
  · intro g hg
    by_cases w586492 : g = 0
    · subst w586492
      simp only [map_zero]
      exact ⟨trivial, fun h => h⟩
    have w652731 := hT g hg
    obtain ⟨i, hi, hui, hwi⟩ :=
      w156658 c hk s g w652731 (P := g.num) (by simp) (RatFunc.num_ne_zero w586492)
    obtain ⟨j, hj, w575102, w192477⟩ :=
      w156658 c hk s g w652731 (P := g.denom) (by simp) (RatFunc.denom_ne_zero g)
    rw [w682729 (v481252 c true s k), w682729 (v481252 c false 0 k), w500357,
      w500357, w500357, w500357, hui, w575102, hwi, w192477,
      w798580, w798580, w939460, w939460]
    refine ⟨rfl, fun hle => ?_⟩
    rw [w758299, w779623] at hle
    rw [sub_self, w758299, w583574]
    by_contra hlt
    rw [not_le] at hlt
    have hij : k * (j : ℤ) < k * i := by linarith
    have hgt : Real.log ‖(ex c g.denom).coeff j‖ + j * s <
        Real.log ‖(ex c g.num).coeff i‖ + i * s := by
      by_contra w400025
      rw [not_lt] at w400025
      obtain ⟨σ, hσ, w099518⟩ := w421926 hk hij _ _ s w400025
      have w713276 : i ≠ j := by
        rintro rfl
        exact lt_irrefl _ hij
      have := w652731 σ ⟨g.num, by simp, g.denom, by simp, i, j, w713276, Polynomial.mem_support_iff.1 hi,
        Polynomial.mem_support_iff.1 hj, hσ⟩
      linarith
    rcases hle with h | h
    · linarith
    · linarith [h.1]

theorem w229216 (p : ℕ) [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (Z : Finset (w216463 p))
    (a c : w216463 p) (T : Set (w857780 p)) :
    ((∀ g ∈ T, ∀ σ ∈ w057009 a g, σ < Real.log ‖c‖) →
      (star p l hl Z a c).v728938 T 2 (none : w362565 a (Real.log ‖c‖))) ∧
    ∀ d : w362565 a (Real.log ‖c‖), d ≠ none →
      (∀ g ∈ T, ∀ σ ∈ w057009 (w635675 Z a (Real.log ‖c‖) d) g, Real.log ‖c‖ < σ) →
      (star p l hl Z a c).v728938 T 0 d := by
  refine ⟨fun h => ?_, ?_⟩
  · exact w563497 l a (Or.inl rfl) _ T 2 (by norm_num) fun g hg σ hσ => by
      have := h g hg σ hσ
      push_cast
      linarith
  · rintro (_ | x) hd h
    · exact absurd rfl hd
    · exact w563497 l _ (Or.inr rfl) _ T 0 (by norm_num) fun g hg σ hσ => by
        have := h g hg σ hσ
        push_cast
        linarith

theorem w235161 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem w425660 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := by
  unfold mk
  rw [← WithZero.coe_inv, ← ofAdd_neg]
  rfl

theorem w555956 (x : ℝ) (k : ℤ) : w875373 (mk x k) = -k := by
  unfold w875373 mk
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem w957171 {x y : ℝ} {k j : ℤ} (h : toLex (x, k) ≤ toLex (y, j)) :
    mk x k ≤ mk y j := by
  unfold mk
  exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr h)

def w304683 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) : (w216463 p)[X] := ∏ y ∈ Z, (X - C y)

theorem w681685 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) : w304683 Z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun y _ => X_sub_C_ne_zero y

def w791068 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) : Subalgebra (w216463 p) (w857780 p) where
  carrier := {g | ∃ (P : (w216463 p)[X]) (n : ℕ), g = algebraMap (w216463 p)[X] (w857780 p) P *
    (algebraMap (w216463 p)[X] (w857780 p) (w304683 Z ^ n))⁻¹}
  mul_mem' := by
    rintro _ _ ⟨P, n, rfl⟩ ⟨P', n', rfl⟩
    exact ⟨P * P', n + n', by simp only [map_mul, map_pow, pow_add, mul_inv]; ring⟩
  add_mem' := by
    rintro _ _ ⟨P, n, rfl⟩ ⟨P', n', rfl⟩
    refine ⟨P * w304683 Z ^ n' + P' * w304683 Z ^ n, n + n', ?_⟩
    have hq : algebraMap (w216463 p)[X] (w857780 p) (w304683 Z) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (w681685 Z)
    simp only [map_add, map_mul, map_pow, pow_add]
    field_simp
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  algebraMap_mem' c := ⟨C c, 0, by
    rw [pow_zero, map_one, inv_one, mul_one, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]⟩

theorem w566263 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) (P : (w216463 p)[X]) :
    algebraMap (w216463 p)[X] (w857780 p) P ∈ w791068 Z :=
  ⟨P, 0, by simp⟩

theorem w610548 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) {P : (w216463 p)[X]} {n : ℕ}
    (hP : P ≠ 0) (h : P ∣ w304683 Z ^ n) :
    (algebraMap (w216463 p)[X] (w857780 p) P)⁻¹ ∈ w791068 Z := by
  obtain ⟨S, hS⟩ := h
  have hS0 : S ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hS
    exact pow_ne_zero n (w681685 Z) hS
  refine ⟨S, n, ?_⟩
  have h1 := RatFunc.algebraMap_ne_zero hP
  have h2 := RatFunc.algebraMap_ne_zero hS0
  rw [hS, map_mul]
  field_simp

theorem w649316 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) {P : (w216463 p)[X]} (hP : P ≠ 0)
    (w512847 : ∀ x, P.eval x = 0 → x ∈ Z) : P ∣ w304683 Z ^ Multiset.card P.roots := by
  have key : ∀ s : Multiset (w216463 p), (∀ a ∈ s, a ∈ Z) →
      (s.map fun a => X - C a).prod ∣ w304683 Z ^ Multiset.card s := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      refine mul_dvd_mul ?_ (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb))
      unfold w304683
      exact Finset.dvd_prod_of_mem (fun y => X - C y) (hs a (Multiset.mem_cons.mpr (Or.inl rfl)))
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P)
    IsAlgClosed.card_roots_eq_natDegree]
  rw [(isUnit_C.mpr (leadingCoeff_ne_zero.mpr hP).isUnit).mul_left_dvd]
  exact key _ fun a ha => w512847 a ((mem_roots hP).mp ha)

theorem w422951 {p : ℕ} [Fact p.Prime] {Z : Finset (w216463 p)} {base : Set (w857780 p)}
    (hB : w059896 Z base) {g : w857780 p} (hg : g ∈ base) :
    g ∈ w791068 Z ∧ g⁻¹ ∈ w791068 Z := by
  by_cases h0 : g = 0
  · subst h0
    rw [inv_zero]
    exact ⟨zero_mem _, zero_mem _⟩
  have hn : g.num ≠ 0 := fun h => h0 (RatFunc.num_eq_zero_iff.mp h)
  have hd := g.denom_ne_zero
  have hnm := w610548 Z hn (w649316 Z hn fun x hx => hB g hg h0 x (Or.inl hx))
  have hdm := w610548 Z hd (w649316 Z hd fun x hx => hB g hg h0 x (Or.inr hx))
  have e := RatFunc.num_div_denom g
  constructor
  · rw [← e, div_eq_mul_inv]
    exact mul_mem (w566263 Z _) hdm
  · rw [← e, inv_div, div_eq_mul_inv]
    exact mul_mem (w566263 Z _) hnm

theorem w380690 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) {g : w857780 p}
    (hg : g ∈ w791068 Z) : (algebraMap (w216463 p)[X] (w857780 p) g.denom)⁻¹ ∈ w791068 Z := by
  obtain ⟨P, n, rfl⟩ := hg
  refine w610548 Z (n := n) (RatFunc.denom_ne_zero _) ?_
  have := RatFunc.denom_div_dvd P (w304683 Z ^ n)
  rwa [div_eq_mul_inv] at this

theorem w469149 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) {g : w857780 p}
    (hg : g ∈ w791068 Z) : w109557 p g ∈ w791068 Z := by
  obtain ⟨P, n, rfl⟩ := hg
  have hD : ∀ P : (w216463 p)[X], w109557 p (algebraMap (w216463 p)[X] (w857780 p) P) =
      algebraMap (w216463 p)[X] (w857780 p) (derivative P) := (Classical.choose_spec (w064816 p)).2
  have hu : (algebraMap (w216463 p)[X] (w857780 p) (w304683 Z ^ n))⁻¹ ∈ w791068 Z :=
    ⟨1, n, by simp⟩
  simp only [Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, hD]
  exact add_mem (mul_mem (w566263 Z _) (mul_mem (neg_mem (pow_mem hu 2))
    (w566263 Z _))) (mul_mem hu (w566263 Z _))

theorem w840998 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) (l : w216463 p → w216463 p) (b : w216463 p)
    {g : w857780 p} (hg : g ∈ w791068 Z) : v231836 l b g ∈ w791068 Z := by
  have hd := w380690 Z hg
  unfold v231836
  rw [div_eq_mul_inv, pow_two, mul_inv]
  exact mul_mem (sub_mem (mul_mem (w566263 Z _) (w566263 Z _))
    (mul_mem (w566263 Z _) (w566263 Z _))) (mul_mem hd hd)

theorem w761587 {p : ℕ} [Fact p.Prime] (z y : w216463 p) (s : ℝ)
    (h : Real.exp s ≤ ‖y - z‖) : w991681 z true s (-1) (X - C y) = mk (Real.log ‖z - y‖) 0 := by
  have he : ex z (X - C y) = X + C (z - y) := by
    unfold ex
    rw [sub_comp, X_comp, C_comp, C_sub]
    ring
  have hL : s ≤ Real.log ‖z - y‖ := by
    have := Real.log_le_log (Real.exp_pos s) h
    rwa [Real.log_exp, norm_sub_rev] at this
  have hzy : z - y ≠ 0 := by
    intro h0
    rw [← norm_neg, neg_sub, h0, norm_zero] at h
    exact absurd h (not_le.mpr (Real.exp_pos s))
  unfold w991681
  rw [he]
  apply le_antisymm
  · apply Finset.sup_le
    intro n hn
    rw [mem_support_iff] at hn
    rcases n with _ | _ | n
    · simp
    · simp
      exact w957171 (Prod.Lex.toLex_le_toLex.mpr
        (hL.lt_or_eq.imp id fun h => ⟨h, by norm_num⟩))
    · exfalso
      apply hn
      simp [coeff_X]
  · have h0 : (0 : ℕ) ∈ (X + C (z - y)).support := by
      rw [mem_support_iff]
      simpa using hzy
    refine le_trans (le_of_eq ?_) (Finset.le_sup h0)
    simp

theorem w957548 {p : ℕ} [Fact p.Prime] (z : w216463 p) (s : ℝ) {P : (w216463 p)[X]}
    (hP : P ≠ 0) : ∃ (x : ℝ) (m : ℕ), w991681 z true s (-1) P = mk x (-(m : ℤ)) := by
  have w713276 : (ex z P).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
    intro h
    unfold ex at h
    rcases comp_eq_zero_iff.mp h with h | ⟨_, h⟩
    · exact hP h
    · have := congrArg natDegree h
      rw [natDegree_X_add_C, natDegree_C] at this
      exact one_ne_zero this
  unfold w991681
  obtain ⟨n, _, hn⟩ := Finset.exists_mem_eq_sup _ w713276
    (fun n => mk ((if true then Real.log ‖(ex z P).coeff n‖ else 0) + (n : ℝ) * s)
      (-1 * (n : ℤ)))
  exact ⟨_, n, by rw [hn, neg_one_mul]⟩

theorem w731087 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) (z : w216463 p) (s : ℝ)
    (hz : ∀ y ∈ Z, Real.exp s ≤ ‖y - z‖) (n : ℕ) :
    ∃ x : ℝ, v481252 z true s (-1) (algebraMap (w216463 p)[X] (w857780 p) (w304683 Z ^ n)) = mk x 0 := by
  have w573381 : ∀ P : (w216463 p)[X], v481252 z true s (-1) (algebraMap (w216463 p)[X] (w857780 p) P) =
      w991681 z true s (-1) P := Classical.choose_spec (w415297 p z true s (-1))
  have h1 : ∃ x : ℝ, v481252 z true s (-1) (algebraMap (w216463 p)[X] (w857780 p) (w304683 Z)) =
      mk x 0 := by
    unfold w304683
    rw [map_prod, map_prod]
    refine Finset.prod_induction _ (fun γ => ∃ x : ℝ, γ = mk x 0) ?_ ⟨0, ?_⟩ ?_
    · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨x + y, by rw [w235161, add_zero]⟩
    · rfl
    · intro y hy
      exact ⟨_, (w573381 _).trans (w761587 z y s (hz y hy))⟩
  obtain ⟨x, hx⟩ := h1
  rw [map_pow, map_pow, hx]
  clear hx
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨y + x, by rw [pow_succ, hy, w235161, add_zero]⟩

theorem w266260 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) (z : w216463 p) (s : ℝ)
    (hz : ∀ y ∈ Z, Real.exp s ≤ ‖y - z‖) {g : w857780 p} (hg : g ∈ w791068 Z) :
    0 ≤ w875373 (v481252 z true s (-1) g) := by
  obtain ⟨P, n, rfl⟩ := hg
  by_cases hP : P = 0
  · subst hP
    simp [w875373]
  have w573381 : ∀ P : (w216463 p)[X], v481252 z true s (-1) (algebraMap (w216463 p)[X] (w857780 p) P) =
      w991681 z true s (-1) P := Classical.choose_spec (w415297 p z true s (-1))
  obtain ⟨x, m, hx⟩ := w957548 z s hP
  obtain ⟨y, hy⟩ := w731087 Z z s hz n
  rw [map_mul, map_inv₀, hy, w573381, hx, w425660, w235161, w555956]
  simp

theorem w001330 (p : ℕ) [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (Z : Finset (w216463 p))
    (base : Set (w857780 p)) (hB : w059896 Z base) (a c : w216463 p)
    (z : {x : w216463 p // ‖x - a‖ ≤ Real.exp (Real.log ‖c‖) ∧ v566950 (Real.log ‖c‖) x = x})
    (hz : ∀ y ∈ Z, Real.exp (Real.log ‖c‖) ≤ ‖y - z.1‖) :
    (star p l hl Z a c).v810589 base (some z : w362565 a (Real.log ‖c‖)) := by
  have hc : w635675 Z a (Real.log ‖c‖) (some z) = z.1 := by
    show w531359 Z _ z.1 = z.1
    unfold w531359
    rw [if_neg]
    rintro ⟨y, hy, hlt⟩
    exact absurd (hz y hy) (not_le.mpr hlt)
  refine ⟨w791068 Z, fun g hg => w422951 hB hg,
    fun g hg => ⟨w469149 Z hg, w840998 Z l (w635675 Z a (Real.log ‖c‖) (some z)) hg, ?_⟩⟩
  show 0 ≤ w875373 (v481252 (w635675 Z a (Real.log ‖c‖) (some z)) true (Real.log ‖c‖) (-1) g)
  rw [hc]
  exact w266260 Z z.1 _ hz hg

def w767388 (p : ℕ) [Fact p.Prime] (Z : Finset (w216463 p)) (T : w216463 p → Set (w857780 p)) (m : ℕ)
    (w570589 : ℕ → w216463 p) : Prop :=
  0 ∈ Z ∧ (∀ j ≤ m, w570589 j ≠ 0) ∧ (∀ j < m, ‖w570589 (j + 1)‖ < ‖w570589 j‖) ∧
  (∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → ‖w570589 m‖ < ‖a - b‖ ∧ ‖a - b‖ < ‖w570589 0‖ ∧ ∃ j ≤ m, ‖w570589 j‖ = ‖a - b‖) ∧
  ∀ b ∈ Z, ∀ g ∈ T b, ∀ σ ∈ w057009 b g, Real.log ‖w570589 m‖ < σ ∧ σ < Real.log ‖w570589 0‖ ∧
    ∀ j < m, ¬ (Real.log ‖w570589 (j + 1)‖ < σ ∧ σ < Real.log ‖w570589 j‖)

theorem w367548 {p : ℕ} [Fact p.Prime] {a b : w216463 p} (ha : a ≠ 0) (hb : b ≠ 0) {n : ℕ}
    (hn : 0 < n) {σ : ℝ} (h : (n : ℝ) * σ = Real.log ‖a‖ - Real.log ‖b‖) :
    ∃ x : w216463 p, x ≠ 0 ∧ ‖x‖ = Real.exp σ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a / b) hn
  have w333658 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hz
    exact div_ne_zero ha hb hz.symm
  refine ⟨z, w333658, ?_⟩
  have h1 : ‖z‖ ^ n = Real.exp σ ^ n := by
    rw [← norm_pow, hz, norm_div, ← Real.exp_nat_mul, h, Real.exp_sub,
      Real.exp_log (norm_pos_iff.2 ha), Real.exp_log (norm_pos_iff.2 hb)]
  exact (pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le hn.ne').1 h1

theorem w957112 {p : ℕ} [Fact p.Prime] (b : w216463 p) (g : w857780 p) {σ : ℝ}
    (hσ : σ ∈ w057009 b g) : ∃ x : w216463 p, x ≠ 0 ∧ ‖x‖ = Real.exp σ := by
  obtain ⟨P, -, Q, -, i, j, hij, hi, hj, h⟩ := hσ
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · refine w367548 hi hj (Nat.sub_pos_of_lt hlt) ?_
    rw [Nat.cast_sub hlt.le]
    linear_combination -h
  · refine w367548 hj hi (Nat.sub_pos_of_lt hlt) ?_
    rw [Nat.cast_sub hlt.le]
    linear_combination h

theorem w354310 {p : ℕ} [Fact p.Prime] (b : w216463 p) (g : w857780 p) :
    (w057009 b g).Finite := by
  set M := max (ex b g.num).natDegree (ex b g.denom).natDegree
  have hS : ({g.num, g.denom} : Set (w216463 p)[X]).Finite := Set.toFinite _
  refine (((hS.prod hS).prod ((Set.finite_Iic M).prod (Set.finite_Iic M))).image
    (fun q => (Real.log ‖(ex b q.1.2).coeff q.2.2‖ - Real.log ‖(ex b q.1.1).coeff q.2.1‖) /
      ((q.2.1 : ℝ) - q.2.2))).subset ?_
  rintro σ ⟨P, hP, Q, hQ, i, j, hij, hi, hj, h⟩
  have hM : ∀ R ∈ ({g.num, g.denom} : Set (w216463 p)[X]), (ex b R).natDegree ≤ M := by
    rintro R (rfl | rfl)
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨((P, Q), (i, j)), ⟨⟨hP, hQ⟩, (le_natDegree_of_ne_zero hi).trans (hM P hP),
    (le_natDegree_of_ne_zero hj).trans (hM Q hQ)⟩, ?_⟩
  have w713276 : (i : ℝ) - j ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hij)
  show (Real.log ‖(ex b Q).coeff j‖ - Real.log ‖(ex b P).coeff i‖) / ((i : ℝ) - j) = σ
  rw [div_eq_iff w713276]
  linear_combination -h

theorem w001573 {p : ℕ} [Fact p.Prime] (W : Finset ℝ) (w713276 : W.Nonempty)
    (hW : ∀ w ∈ W, ∃ x : w216463 p, x ≠ 0 ∧ ‖x‖ = w) :
    ∃ (m : ℕ) (w570589 : ℕ → w216463 p), (∀ j ≤ m, w570589 j ≠ 0) ∧
      (∀ i j, i < j → j ≤ m → ‖w570589 j‖ < ‖w570589 i‖) ∧ (∀ j ≤ m, ‖w570589 j‖ ∈ W) ∧
      ∀ w ∈ W, ∃ j ≤ m, ‖w570589 j‖ = w := by
  revert w713276 hW
  refine Finset.induction_on_max W (fun h => absurd h Finset.not_nonempty_empty) ?_
  intro a s w994966 ih _ hW
  obtain ⟨x, hx0, hx⟩ := hW a (Finset.mem_insert_self a s)
  rcases s.eq_empty_or_nonempty with rfl | hs
  · refine ⟨0, fun _ => x, fun _ _ => hx0, fun i j hij hj => by omega, ?_, ?_⟩
    · intro j _
      rw [hx]
      exact Finset.mem_insert_self a _
    · intro w hw
      have hwa : w = a := by simpa using hw
      exact ⟨0, le_rfl, hx.trans hwa.symm⟩
  · obtain ⟨m, w570589, h0, hlt, hmem, w264725⟩ :=
      ih hs (fun w hw => hW w (Finset.mem_insert_of_mem hw))
    refine ⟨m + 1, fun j => match j with | 0 => x | k + 1 => w570589 k, ?_, ?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => exact hx0
      | succ k => exact h0 k (by omega)
    · intro i j hij hj
      cases j with
      | zero => omega
      | succ k =>
        cases i with
        | zero =>
          show ‖w570589 k‖ < ‖x‖
          rw [hx]
          exact w994966 _ (hmem k (by omega))
        | succ i => exact hlt i k (by omega) (by omega)
    · intro j hj
      cases j with
      | zero =>
        show ‖x‖ ∈ insert a s
        rw [hx]
        exact Finset.mem_insert_self a s
      | succ k => exact Finset.mem_insert_of_mem (hmem k (by omega))
    · intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact ⟨0, Nat.zero_le _, hx⟩
      · obtain ⟨j, hj, e⟩ := w264725 w hw
        exact ⟨j + 1, by omega, e⟩

theorem w665113 (p : ℕ) [Fact p.Prime] (base : Set (w857780 p)) (T : w216463 p → Set (w857780 p))
    (hb : base.Finite) (hT : ∀ b, (T b).Finite) :
    ∃ (Z : Finset (w216463 p)) (m : ℕ) (w570589 : ℕ → w216463 p), w059896 Z base ∧ w767388 p Z T m w570589 := by
  let Z : Finset (w216463 p) := insert 0
    (hb.toFinset.biUnion fun g => g.num.roots.toFinset ∪ g.denom.roots.toFinset)
  have w512847 : w059896 Z base := by
    intro g hg hg0 x hx
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨g, hb.mem_toFinset.2 hg, ?_⟩)
    rcases hx with hx | hx
    · exact Finset.mem_union_left _
        (Multiset.mem_toFinset.2 ((mem_roots (RatFunc.num_ne_zero hg0)).2 hx))
    · exact Finset.mem_union_right _
        (Multiset.mem_toFinset.2 ((mem_roots (RatFunc.denom_ne_zero g)).2 hx))
  let S : Set ℝ := ((fun q : w216463 p × w216463 p => ‖q.1 - q.2‖) ''
      (((Z : Set (w216463 p)) ×ˢ (Z : Set (w216463 p))) ∩ {q | q.1 ≠ q.2})) ∪
    ⋃ b ∈ (Z : Set (w216463 p)), ⋃ g ∈ T b, Real.exp '' w057009 b g
  have w430589 : S.Finite := by
    refine Set.Finite.union
      ((((Z.finite_toSet).prod Z.finite_toSet).inter_of_left _).image _) ?_
    exact Z.finite_toSet.biUnion fun b _ =>
      (hT b).biUnion fun g _ => (w354310 b g).image _
  have w871604 : ∀ w ∈ S, ∃ x : w216463 p, x ≠ 0 ∧ ‖x‖ = w := by
    rintro w (⟨q, ⟨-, hq⟩, rfl⟩ | hw)
    · exact ⟨q.1 - q.2, sub_ne_zero.2 hq, rfl⟩
    · simp only [Set.mem_iUnion] at hw
      obtain ⟨b, -, g, -, σ, hσ, rfl⟩ := hw
      exact w957112 b g hσ
  obtain ⟨M, hM⟩ := w430589.bddAbove
  obtain ⟨M', hM'⟩ := (w430589.image fun w => w⁻¹).bddAbove
  obtain ⟨w541791, hxt⟩ := NormedField.exists_lt_norm (w216463 p) (max (max M M') 0)
  have w433012 : 0 < ‖w541791‖ := lt_of_le_of_lt (le_max_right _ _) hxt
  have w973549 : w541791 ≠ 0 := norm_pos_iff.1 w433012
  have w398848 : ∀ w ∈ S, 0 < w := fun w hw => by
    obtain ⟨x, hx0, rfl⟩ := w871604 w hw
    exact norm_pos_iff.2 hx0
  have w974735 : ∀ w ∈ S, w < ‖w541791‖ := fun w hw =>
    lt_of_le_of_lt ((hM hw).trans ((le_max_left _ _).trans (le_max_left _ _))) hxt
  have w127870 : ∀ w ∈ S, ‖w541791⁻¹‖ < w := fun w hw => by
    rw [norm_inv, inv_lt_comm₀ w433012 (w398848 w hw)]
    exact lt_of_le_of_lt ((hM' ⟨w, hw, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _)))
      hxt
  let W : Finset ℝ := insert ‖w541791‖ (insert ‖w541791⁻¹‖ w430589.toFinset)
  have w526719 : ∀ w ∈ S, w ∈ W := fun w hw =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (w430589.mem_toFinset.2 hw))
  have hWr : ∀ w ∈ W, ∃ x : w216463 p, x ≠ 0 ∧ ‖x‖ = w := by
    intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨w541791, w973549, rfl⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨w541791⁻¹, inv_ne_zero w973549, rfl⟩
    exact w871604 w (w430589.mem_toFinset.1 hw)
  obtain ⟨m, w570589, h0, hlt, -, w264725⟩ :=
    w001573 W ⟨_, Finset.mem_insert_self _ _⟩ hWr
  have hanti : ∀ i j, i ≤ j → j ≤ m → ‖w570589 j‖ ≤ ‖w570589 i‖ := by
    intro i j hij hj
    rcases hij.lt_or_eq with h | rfl
    · exact (hlt i j h hj).le
    · exact le_rfl
  have hpos : ∀ k ≤ m, 0 < ‖w570589 k‖ := fun k hk => norm_pos_iff.2 (h0 k hk)
  obtain ⟨w636601, w268762, w368920⟩ := w264725 _ (Finset.mem_insert_self _ _)
  obtain ⟨w555825, w246939, w779527⟩ :=
    w264725 _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have htop : ∀ w ∈ S, w < ‖w570589 0‖ := fun w hw =>
    lt_of_lt_of_le (w368920 ▸ w974735 w hw) (hanti 0 w636601 (Nat.zero_le _) w268762)
  have hbot : ∀ w ∈ S, ‖w570589 m‖ < w := fun w hw =>
    lt_of_le_of_lt (hanti w555825 m w246939 le_rfl) (w779527 ▸ w127870 w hw)
  refine ⟨Z, m, w570589, w512847, Finset.mem_insert_self 0 _, h0,
    fun j hj => hlt j (j + 1) (Nat.lt_succ_self j) hj, ?_, ?_⟩
  · intro a ha b hb' hab
    have hw : ‖a - b‖ ∈ S := Or.inl ⟨(a, b), ⟨⟨ha, hb'⟩, hab⟩, rfl⟩
    obtain ⟨j, hj, e⟩ := w264725 _ (w526719 _ hw)
    exact ⟨hbot _ hw, htop _ hw, j, hj, e⟩
  · intro b w746082 g hg σ hσ
    have hw : Real.exp σ ∈ S := by
      refine Or.inr ?_
      simp only [Set.mem_iUnion]
      exact ⟨b, w746082, g, hg, σ, hσ, rfl⟩
    obtain ⟨j, hj, e⟩ := w264725 _ (w526719 _ hw)
    have w115057 : σ = Real.log ‖w570589 j‖ := by rw [e, Real.log_exp]
    refine ⟨(Real.log_lt_iff_lt_exp (hpos m le_rfl)).2 (hbot _ hw),
      (Real.lt_log_iff_exp_lt (hpos 0 (Nat.zero_le _))).2 (htop _ hw), ?_⟩
    rintro k hk ⟨h1, h2⟩
    rw [w115057] at h1 h2
    have w860464 := (Real.log_lt_log_iff (hpos _ hk) (hpos j hj)).1 h1
    have h2' := (Real.log_lt_log_iff (hpos j hj) (hpos k hk.le)).1 h2
    rcases le_or_gt j k with hjk | hjk
    · exact absurd (hanti j k hjk hk.le) (not_le.2 h2')
    · exact absurd (hanti (k + 1) j hjk hj) (not_le.2 w860464)

def w247762 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) (s : ℝ) (b : w216463 p) : w216463 p :=
  Classical.epsilon fun y => y ∈ Z ∧ ‖y - b‖ ≤ Real.exp s

theorem w664113 {p : ℕ} [Fact p.Prime] (x y : w216463 p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem w211987 {p : ℕ} [Fact p.Prime] {Z : Finset (w216463 p)} (s : ℝ) {b : w216463 p} (h : b ∈ Z) :
    w247762 Z s b ∈ Z ∧ ‖w247762 Z s b - b‖ ≤ Real.exp s :=
  Classical.epsilon_spec (p := fun y => y ∈ Z ∧ ‖y - b‖ ≤ Real.exp s)
    ⟨b, h, by simpa using (Real.exp_pos s).le⟩

theorem w956305 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) (s : ℝ) {b b' : w216463 p}
    (h : ‖b - b'‖ ≤ Real.exp s) : w247762 Z s b = w247762 Z s b' := by
  unfold w247762
  congr 1
  funext y
  apply propext
  constructor
  · rintro ⟨hy, h1⟩
    refine ⟨hy, ?_⟩
    have := w664113 (y - b) (b - b')
    rw [sub_add_sub_cancel] at this
    exact this.trans (max_le h1 h)
  · rintro ⟨hy, h1⟩
    refine ⟨hy, ?_⟩
    have := w664113 (y - b') (b' - b)
    rw [sub_add_sub_cancel, ← norm_neg (b' - b), neg_sub] at this
    exact this.trans (max_le h1 h)

def w657451 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) (m : ℕ) (w570589 : ℕ → w216463 p) : Type :=
  {x : ℕ × w216463 p // x.1 ≤ m ∧ x.2 ∈ Z ∧ w247762 Z (Real.log ‖w570589 x.1‖) x.2 = x.2}

def w263446 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) (m : ℕ) (w570589 : ℕ → w216463 p) (h0 : (0 : w216463 p) ∈ Z) :
    w657451 Z m w570589 :=
  ⟨(0, w247762 Z (Real.log ‖w570589 0‖) 0), Nat.zero_le _, (w211987 _ h0).1,
    w956305 Z _ (w211987 _ h0).2⟩

def w967994 (p : ℕ) [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (Z : Finset (w216463 p)) (m : ℕ)
    (w570589 : ℕ → w216463 p) (x : w657451 Z m w570589) : v895175 p (w216463 p) (w857780 p) (w109557 p) :=
  star p l hl Z x.1.2 (w570589 x.1.1)

def w137725 {p : ℕ} [Fact p.Prime] {Z : Finset (w216463 p)} {m : ℕ} {w570589 : ℕ → w216463 p} (x : w657451 Z m w570589)
    (d : w362565 x.1.2 (Real.log ‖w570589 x.1.1‖)) (y : w657451 Z m w570589) : Prop :=
  y.1.1 = x.1.1 + 1 ∧ ∃ z, d = some z ∧ ‖z.1 - y.1.2‖ < ‖w570589 x.1.1‖

def w588883 (p : ℕ) [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (Z : Finset (w216463 p)) (m : ℕ)
    (w570589 : ℕ → w216463 p) (e e' : Σ x : w657451 Z m w570589, (w967994 p l hl Z m w570589 x).Dir) : Prop :=
  (w137725 e.1 e.2 e'.1 ∧ e'.2 = none) ∨ (w137725 e'.1 e'.2 e.1 ∧ e.2 = none)

theorem w052895 {p : ℕ} [Fact p.Prime] (s : ℝ) (x : w216463 p) :
    ‖v566950 s x - x‖ < Real.exp s :=
  Classical.epsilon_spec (p := fun y => ‖y - x‖ < Real.exp s)
    ⟨x, by simpa using Real.exp_pos s⟩

theorem w813268 {p : ℕ} [Fact p.Prime] (s : ℝ) {x y : w216463 p}
    (h : ‖y - x‖ < Real.exp s) : v566950 s y = v566950 s x := by
  unfold v566950
  congr 1
  funext w
  apply propext
  constructor
  · intro hw
    have := w664113 (w - y) (y - x)
    rw [sub_add_sub_cancel] at this
    exact lt_of_le_of_lt this (max_lt hw h)
  · intro hw
    have := w664113 (w - x) (x - y)
    rw [sub_add_sub_cancel, ← norm_neg (x - y), neg_sub] at this
    exact lt_of_le_of_lt this (max_lt hw h)

theorem w508084 {p : ℕ} [Fact p.Prime] (s : ℝ) (x : w216463 p) :
    v566950 s (v566950 s x) = v566950 s x :=
  w813268 s (w052895 s x)

theorem w322714 (p : ℕ) [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (base : Set (w857780 p))
    (w982453 : (w857780 p → w857780 p) → Set (w857780 p)) (Z : Finset (w216463 p)) (m : ℕ) (w570589 : ℕ → w216463 p)
    (hG : w767388 p Z (fun b => w982453 (v231836 l b)) m w570589) (hB : w059896 Z base) (x : w657451 Z m w570589)
    (d : (w967994 p l hl Z m w570589 x).Dir) :
    (∃ e', w588883 p l hl Z m w570589 ⟨x, d⟩ e') ∨ (w967994 p l hl Z m w570589 x).v810589 base d ∨
      ∃ n : ℤ, 0 ≤ n ∧ (w967994 p l hl Z m w570589 x).v728938 (w982453 ((w967994 p l hl Z m w570589 x).δ d)) n d := by
  obtain ⟨⟨j, a⟩, hj, ha, hca⟩ := x
  have hr : ∀ i ≤ m, Real.exp (Real.log ‖w570589 i‖) = ‖w570589 i‖ := fun i hi =>
    Real.exp_log (norm_pos_iff.mpr (hG.2.1 i hi))
  change w362565 a (Real.log ‖w570589 j‖) at d
  rcases d with _ | z
  · rcases j with _ | j
    · right; right
      refine ⟨2, by norm_num, ?_⟩
      exact (w229216 p l hl Z a (w570589 0) _).1
        (fun g hg σ hσ => (hG.2.2.2.2 a ha g hg σ hσ).2.1)
    · left
      have h1 : ‖v566950 (Real.log ‖w570589 j‖) a - w247762 Z (Real.log ‖w570589 j‖) a‖ ≤
          Real.exp (Real.log ‖w570589 j‖) := by
        have := w664113 (v566950 (Real.log ‖w570589 j‖) a - a) (a - w247762 Z (Real.log ‖w570589 j‖) a)
        rw [sub_add_sub_cancel, ← norm_neg (a - _), neg_sub] at this
        exact this.trans (max_le (w052895 _ a).le (w211987 _ ha).2)
      refine ⟨⟨⟨(j, w247762 Z (Real.log ‖w570589 j‖) a), by omega, (w211987 _ ha).1,
        w956305 Z _ (w211987 _ ha).2⟩,
        (some ⟨v566950 (Real.log ‖w570589 j‖) a, h1, w508084 _ a⟩ :
          w362565 (w247762 Z (Real.log ‖w570589 j‖) a) (Real.log ‖w570589 j‖))⟩, ?_⟩
      refine Or.inr ⟨⟨rfl, _, rfl, ?_⟩, rfl⟩
      have := w052895 (Real.log ‖w570589 j‖) a
      rwa [hr j (by omega)] at this
  · by_cases hb : ∃ y ∈ Z, ‖y - z.1‖ < Real.exp (Real.log ‖w570589 j‖)
    · obtain ⟨b, w746082, hbz⟩ := hb
      rcases lt_or_eq_of_le hj with hjm | rfl
      · left
        refine ⟨⟨⟨(j + 1, w247762 Z (Real.log ‖w570589 (j + 1)‖) b), hjm, (w211987 _ w746082).1,
          w956305 Z _ (w211987 _ w746082).2⟩, none⟩, Or.inl ⟨⟨rfl, z, rfl, ?_⟩, rfl⟩⟩
        have h2 := w664113 (z.1 - b) (b - w247762 Z (Real.log ‖w570589 (j + 1)‖) b)
        rw [sub_add_sub_cancel] at h2
        have h3 : ‖z.1 - b‖ < ‖w570589 j‖ := by
          rw [← norm_neg, neg_sub]
          exact lt_of_lt_of_eq hbz (hr j hj)
        have h4 : ‖b - w247762 Z (Real.log ‖w570589 (j + 1)‖) b‖ < ‖w570589 j‖ := by
          rw [← norm_neg, neg_sub]
          have := (w211987 (Real.log ‖w570589 (j + 1)‖) w746082).2
          rw [hr (j + 1) hjm] at this
          exact lt_of_le_of_lt this (hG.2.2.1 j hjm)
        exact lt_of_le_of_lt h2 (max_lt h3 h4)
      · right; right
        refine ⟨0, le_rfl, ?_⟩
        refine (w229216 p l hl Z a (w570589 j) _).2 (some z) (by simp) ?_
        intro g hg σ hσ
        have hc : w635675 Z a (Real.log ‖w570589 j‖) (some z) ∈ Z := by
          show w531359 Z _ z.1 ∈ Z
          unfold w531359
          rw [ite_cond_eq_true _ _ (eq_true ⟨b, w746082, hbz⟩)]
          exact (Classical.epsilon_spec
            (p := fun y => y ∈ Z ∧ ‖y - z.1‖ < Real.exp (Real.log ‖w570589 j‖)) ⟨b, w746082, hbz⟩).1
        exact (hG.2.2.2.2 _ hc g hg σ hσ).1
    · right; left
      push Not at hb
      exact w001330 p l hl Z base hB a (w570589 j) z hb

theorem w651500 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem w064734 (x : ℝ) (k : ℤ) : w553964 (mk x k) = x := by
  simp [w553964, mk]

theorem w797870 (x : ℝ) (k : ℤ) : w875373 (mk x k) = -k := by
  simp [w875373, mk]

theorem w902919 (x x' : ℝ) (k k' : ℤ) :
    mk x k ≤ mk x' k' ↔ x < x' ∨ (x = x' ∧ k ≤ k') := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem w275569 : (1 : Γ) = mk 0 0 := rfl

theorem w556266 (x x' : ℝ) (k k' : ℤ) : mk x k / mk x' k' = mk (x - x') (k - k') := by
  unfold mk
  rw [← WithZero.coe_div]
  rfl

theorem w583395 {p : ℕ} [Fact p.Prime] (a : w216463 p) (t : Bool) (s : ℝ) (k : ℤ)
    (P : (w216463 p)[X]) : v481252 a t s k (algebraMap (w216463 p)[X] (w857780 p) P) = w991681 a t s k P :=
  Classical.choose_spec (w415297 p a t s k) P

theorem w374436 {p : ℕ} [Fact p.Prime] (a : w216463 p) (t : Bool) (s : ℝ) (k : ℤ)
    (g : w857780 p) : v481252 a t s k g = w991681 a t s k g.num / w991681 a t s k g.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom g]
  rw [map_div₀, w583395, w583395]

theorem w614580 (A B lo hi : ℝ) (hle : lo ≤ hi) (h1 : A + B * lo < 0)
    (h2 : 0 < A + B * hi) : ∃ σ, lo < σ ∧ σ < hi ∧ A + B * σ = 0 := by
  have hc : ContinuousOn (fun σ : ℝ => A + B * σ) (Set.Icc lo hi) := by fun_prop
  obtain ⟨σ, ⟨hs1, w344415⟩, hs⟩ := intermediate_value_Ioo hle hc ⟨h1, h2⟩
  exact ⟨σ, hs1, w344415, hs⟩

theorem w913833 {p : ℕ} [Fact p.Prime] (b : w216463 p) (P : (w216463 p)[X]) (hP : P ≠ 0) :
    ex b P ≠ 0 := by
  intro h
  apply hP
  have : (ex b P).comp (X - C b) = P := by
    simp [ex, Polynomial.comp_assoc]
  rw [← this, h, Polynomial.zero_comp]

theorem w273857 {p : ℕ} [Fact p.Prime] (b : w216463 p) (P : (w216463 p)[X]) (hP : P ≠ 0)
    (lo hi : ℝ) (hlt : lo < hi)
    (hc : ∀ i ∈ (ex b P).support, ∀ j ∈ (ex b P).support, i ≠ j → ∀ σ, lo < σ → σ < hi →
      Real.log ‖(ex b P).coeff i‖ + i * σ ≠ Real.log ‖(ex b P).coeff j‖ + j * σ) :
    ∃ n ∈ (ex b P).support,
      w991681 b true hi (-1) P = mk (Real.log ‖(ex b P).coeff n‖ + n * hi) (-1 * n) ∧
      w991681 b true lo 1 P = mk (Real.log ‖(ex b P).coeff n‖ + n * lo) (1 * n) := by
  have w713276 : (ex b P).support.Nonempty :=
    Polynomial.support_nonempty.2 (w913833 b P hP)
  set L : ℕ → ℝ := fun i => Real.log ‖(ex b P).coeff i‖ with hL
  set mid := (lo + hi) / 2 with hmid
  have hm1 : lo < mid := by rw [hmid]; linarith
  have w304552 : mid < hi := by rw [hmid]; linarith
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image _ (fun i : ℕ => L i + i * mid) w713276
  have hstrict : ∀ i ∈ (ex b P).support, i ≠ n → L i + i * mid < L n + n * mid := fun i hi w660186 =>
    lt_of_le_of_ne (hmax i hi) (hc i hi n hn w660186 mid hm1 w304552)
  have w659129 : ∀ i ∈ (ex b P).support, i ≠ n →
      L i + i * hi < L n + n * hi ∨ (L i + i * hi = L n + n * hi ∧ n < i) := by
    intro i hi' w660186
    have hs := hstrict i hi' w660186
    rcases lt_trichotomy (L i + i * hi) (L n + n * hi) with h | h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have h1 : ((n : ℝ) - i) * (mid - hi) > 0 := by nlinarith
      have h2 : (n : ℝ) - i < 0 := by
        by_contra hh
        nlinarith [not_lt.mp hh]
      exact_mod_cast (show (n : ℝ) < i by linarith)
    · exfalso
      obtain ⟨σ, hs1, w344415, w874173⟩ := w614580 (L i - L n) ((i : ℝ) - n) mid hi w304552.le
        (by linarith) (by linarith)
      exact hc i hi' n hn w660186 σ (by linarith) w344415 (by linarith)
  have w334006 : ∀ i ∈ (ex b P).support, i ≠ n →
      L i + i * lo < L n + n * lo ∨ (L i + i * lo = L n + n * lo ∧ i < n) := by
    intro i hi' w660186
    have hs := hstrict i hi' w660186
    rcases lt_trichotomy (L i + i * lo) (L n + n * lo) with h | h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have h1 : ((n : ℝ) - i) * (mid - lo) > 0 := by nlinarith
      have h2 : (n : ℝ) - i > 0 := by
        by_contra hh
        nlinarith [not_lt.mp hh]
      exact_mod_cast (show (i : ℝ) < n by linarith)
    · exfalso
      obtain ⟨σ, hs1, w344415, w874173⟩ := w614580 (L n - L i) ((n : ℝ) - i) lo mid hm1.le
        (by linarith) (by linarith)
      exact hc i hi' n hn w660186 σ hs1 (by linarith) (by linarith)
  refine ⟨n, hn, ?_, ?_⟩
  · unfold w991681
    simp only [↓reduceIte]
    apply le_antisymm
    · refine Finset.sup_le fun i hi' => ?_
      by_cases w660186 : i = n
      · rw [w660186]
      · rw [w902919]
        rcases w659129 i hi' w660186 with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, by omega⟩
    · exact Finset.le_sup (f := fun i : ℕ =>
        mk ((if true = true then Real.log ‖(ex b P).coeff i‖ else 0) + (i : ℝ) * hi) (-1 * (i : ℤ)))
        hn
  · unfold w991681
    simp only [↓reduceIte]
    apply le_antisymm
    · refine Finset.sup_le fun i hi' => ?_
      by_cases w660186 : i = n
      · rw [w660186]
      · rw [w902919]
        rcases w334006 i hi' w660186 with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, by omega⟩
    · exact Finset.le_sup (f := fun i : ℕ =>
        mk ((if true = true then Real.log ‖(ex b P).coeff i‖ else 0) + (i : ℝ) * lo) (1 * (i : ℤ)))
        hn

theorem w847229 {p : ℕ} [Fact p.Prime] (b : w216463 p) (g : w857780 p) (P Q : (w216463 p)[X])
    (hP : P = g.num ∨ P = g.denom) (hQ : Q = g.num ∨ Q = g.denom) (i j : ℕ) (hij : i ≠ j)
    (hi : i ∈ (ex b P).support) (hj : j ∈ (ex b Q).support) (σ : ℝ)
    (h : Real.log ‖(ex b P).coeff i‖ + i * σ = Real.log ‖(ex b Q).coeff j‖ + j * σ) :
    σ ∈ w057009 b g :=
  ⟨P, by rcases hP with rfl | rfl <;> simp, Q, by rcases hQ with rfl | rfl <;> simp, i, j, hij,
    Polynomial.mem_support_iff.1 hi, Polynomial.mem_support_iff.1 hj, h⟩

theorem w073135 {p : ℕ} [Fact p.Prime] (b : w216463 p) (lo hi : ℝ) (hlt : lo < hi)
    (g : w857780 p) (hc : ∀ σ ∈ w057009 b g, ¬ (lo < σ ∧ σ < hi)) :
    w875373 (v481252 b true lo 1 g) = -w875373 (v481252 b true hi (-1) g) ∧
    w553964 (v481252 b true lo 1 g) = w553964 (v481252 b true hi (-1) g) - (hi - lo) * w875373 (v481252 b true hi (-1) g) ∧
    (v481252 b true hi (-1) g ≤ 1 ↔ v481252 b true lo 1 g ≤ 1) := by
  by_cases hg : g = 0
  · subst hg
    simp [w875373, w553964]
  have hnum := RatFunc.num_ne_zero hg
  have hden := RatFunc.denom_ne_zero g
  have own : ∀ P : (w216463 p)[X], (P = g.num ∨ P = g.denom) →
      ∀ i ∈ (ex b P).support, ∀ j ∈ (ex b P).support, i ≠ j → ∀ σ, lo < σ → σ < hi →
        Real.log ‖(ex b P).coeff i‖ + i * σ ≠ Real.log ‖(ex b P).coeff j‖ + j * σ :=
    fun P hP i hi j hj hij σ h1 h2 h =>
      hc σ (w847229 b g P P hP hP i j hij hi hj σ h) ⟨h1, h2⟩
  obtain ⟨n1, hn1, w433693, w743998⟩ := w273857 b g.num hnum lo hi hlt (own _ (Or.inl rfl))
  obtain ⟨w570428, hn2, w675167, w519254⟩ := w273857 b g.denom hden lo hi hlt (own _ (Or.inr rfl))
  have cross : n1 ≠ w570428 → ∀ σ, lo < σ → σ < hi →
      Real.log ‖(ex b g.num).coeff n1‖ + n1 * σ ≠ Real.log ‖(ex b g.denom).coeff w570428‖ + w570428 * σ :=
    fun w713276 σ h1 h2 h =>
      hc σ (w847229 b g _ _ (Or.inl rfl) (Or.inr rfl) n1 w570428 w713276 hn1 hn2 σ h) ⟨h1, h2⟩
  set A1 := Real.log ‖(ex b g.num).coeff n1‖
  set A2 := Real.log ‖(ex b g.denom).coeff w570428‖
  rw [w374436, w374436, w433693, w743998, w675167, w519254, w556266,
    w556266, w797870, w797870, w064734, w064734,
    w275569, w902919, w902919]
  refine ⟨by ring, by push_cast; ring, ?_⟩
  by_cases hn : n1 = w570428
  · subst hn
    constructor
    · rintro (h | ⟨h, _⟩)
      · left; linarith
      · right; constructor <;> linarith
    · rintro (h | ⟨h, _⟩)
      · left; linarith
      · right; constructor <;> linarith
  · have cr := cross hn
    have hlen : 0 < hi - lo := by linarith
    rcases lt_or_gt_of_ne hn with h12 | h12
    · have hB : (n1 : ℝ) < w570428 := by exact_mod_cast h12
      have hd : A1 + n1 * lo - (A2 +      w570428 * lo) - (A1 + n1 * hi - (A2 + w570428 * hi)) =
          (hi - lo) * (w570428 - n1) := by ring
      have hpos : 0 < (hi - lo) * ((w570428 : ℝ) - n1) := mul_pos hlen (by linarith)
      constructor
      · rintro (h | ⟨_, h'⟩)
        · by_cases hl : A1 + n1 * lo      - (A2 + w570428 * lo) ≤ 0
          · rcases hl.lt_or_eq with hl    | hl
            · exact Or.inl hl
            · exact Or.inr ⟨hl, by omega⟩
          · exfalso
            push Not at hl
            obtain ⟨σ, s1, s2, w624511⟩ := w614580 (A2 - A1) ((w570428 : ℝ) - n1) lo hi hlt.le
              (by linarith) (by linarith)
            exact cr σ s1 s2 (by linarith)
        · exfalso; omega
      · rintro (h | ⟨h, _⟩)
        · exact Or.inl (by linarith)
        · exact Or.inl (by linarith)
    · have hB : (w570428 : ℝ) < n1 := by exact_mod_cast h12
      have hd : A1 + n1 * hi - (A2 +      w570428 * hi) - (A1 + n1 * lo - (A2 + w570428 * lo)) =
          (hi - lo) * (n1 - w570428) := by ring
      have hpos : 0 < (hi - lo) * ((n1    : ℝ) - w570428) := mul_pos hlen (by linarith)
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact Or.inl (by linarith)
        · exact Or.inl (by linarith)
      · rintro (h | ⟨_, h'⟩)
        · by_cases hh : A1 + n1 * hi      - (A2 + w570428 * hi) ≤ 0
          · rcases hh.lt_or_eq with hh    | hh
            · exact Or.inl hh
            · exact Or.inr ⟨hh, by omega⟩
          · exfalso
            push Not at hh
            obtain ⟨σ, s1, s2, w624511⟩ := w614580 (A1 - A2) ((n1 : ℝ) - w570428) lo hi hlt.le
              (by linarith) (by linarith)
            exact cr σ s1 s2 (by linarith)
        · exfalso; omega

theorem w603253 {p : ℕ} [Fact p.Prime] (m : ℕ) (w570589 : ℕ → w216463 p)
    (h : ∀ j < m, ‖w570589 (j + 1)‖ < ‖w570589 j‖) (i i' : ℕ) (hii : i ≤ i') (hi' : i' ≤ m) :
    ‖w570589 i'‖ ≤ ‖w570589 i‖ := by
  induction i', hii using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (h k (by omega)).le.trans (ih (by omega))

theorem w974983 {p : ℕ} [Fact p.Prime] (T : w216463 p → Set (w857780 p)) (Z : Finset (w216463 p))
    (m : ℕ) (w570589 : ℕ → w216463 p) (hG : w767388 p Z T m w570589) (j : ℕ) (y : w657451 Z m w570589)
    (hy : y.1.1 = j + 1) (z : w216463 p) (hz : ‖z - y.1.2‖ < ‖w570589 j‖) :
    w531359 Z (Real.log ‖w570589 j‖) z = y.1.2 := by
  have hjm : j < m := by have := y.2.1; omega
  have hr : ∀ i ≤ m, Real.exp (Real.log ‖w570589 i‖) = ‖w570589 i‖ := fun i hi =>
    Real.exp_log (norm_pos_iff.2 (hG.2.1 i hi))
  have w687878 : y.1.2 ∈ Z := y.2.2.1
  have hlt : ‖w570589 (j + 1)‖ < ‖w570589 j‖ := hG.2.2.1 j hjm
  unfold w531359
  have hex : ∃ w ∈ Z, ‖w - z‖ < Real.exp (Real.log ‖w570589 j‖) :=
    ⟨y.1.2, w687878, by rw [hr j hjm.le, ← norm_neg, neg_sub]; exact hz⟩
  simp only [hex, ↓reduceIte]
  calc _ = w247762 Z (Real.log ‖w570589 y.1.1‖) y.1.2 := ?_
    _ = y.1.2 := y.2.2.2
  unfold w247762
  congr 1
  funext w
  apply propext
  rw [hr j hjm.le, hr _ y.2.1, hy]
  constructor
  · rintro ⟨hw, h1⟩
    refine ⟨hw, ?_⟩
    by_cases hwy : w = y.1.2
    · rw [hwy, sub_self, norm_zero]; exact norm_nonneg _
    obtain ⟨-, -, i, w588651, hi⟩ := hG.2.2.2.1 w hw y.1.2 w687878 hwy
    have h2 : ‖w - y.1.2‖ < ‖w570589 j‖ := by
      have := w664113 (w - z) (z - y.1.2)
      rw [sub_add_sub_cancel] at this
      exact this.trans_lt (max_lt h1 hz)
    rw [← hi] at h2 ⊢
    have hji : j < i := by
      by_contra hh
      exact absurd (w603253 m w570589 hG.2.2.1 i j (by omega) hjm.le) (not_le.2 h2)
    exact w603253 m w570589 hG.2.2.1 (j + 1) i (by omega) w588651
  · rintro ⟨hw, h1⟩
    refine ⟨hw, ?_⟩
    have := w664113 (w - y.1.2) (y.1.2 - z)
    rw [sub_add_sub_cancel] at this
    refine this.trans_lt (max_lt (h1.trans_lt hlt) ?_)
    rw [← norm_neg, neg_sub]
    exact hz

theorem w624937 (p : ℕ) [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l)
    (w982453 : (w857780 p → w857780 p) → Set (w857780 p)) (Z : Finset (w216463 p)) (m : ℕ) (w570589 : ℕ → w216463 p)
    (hG : w767388 p Z (fun b => w982453 (v231836 l b)) m w570589) (e e' : Σ x : w657451 Z m w570589, (w967994 p l hl Z m w570589 x).Dir)
    (h : w588883 p l hl Z m w570589 e e') :
    (w967994 p l hl Z m w570589 e.1).δ e.2 = (w967994 p l hl Z m w570589 e'.1).δ e'.2 ∧ ∃ len : ℝ, 0 < len ∧
      ∀ g ∈ w982453 ((w967994 p l hl Z m w570589 e.1).δ e.2),
        w875373 ((w967994 p l hl Z m w570589 e'.1).w e'.2 g) = -w875373 ((w967994 p l hl Z m w570589 e.1).w e.2 g) ∧
        w553964 ((w967994 p l hl Z m w570589 e'.1).w e'.2 g) =
          w553964 ((w967994 p l hl Z m w570589 e.1).w e.2 g) - len * w875373 ((w967994 p l hl Z m w570589 e.1).w e.2 g) ∧
        ((w967994 p l hl Z m w570589 e.1).w e.2 g ≤ 1 ↔ (w967994 p l hl Z m w570589 e'.1).w e'.2 g ≤ 1) := by
  rcases h with ⟨hd, w681963⟩ | ⟨hd, he⟩
  · obtain ⟨x, d⟩ := e
    obtain ⟨y, d'⟩ := e'
    dsimp only at hd w681963
    subst w681963
    obtain ⟨w378092, z, rfl, hz⟩ := hd
    have hc := w974983 _ Z m w570589 hG x.1.1 y w378092 z.1 hz
    have hjm : x.1.1 < m := by have := y.2.1; omega
    have w687878 : y.1.2 ∈ Z := y.2.2.1
    have hlt : Real.log ‖w570589 (x.1.1 + 1)‖ < Real.log ‖w570589 x.1.1‖ :=
      Real.log_lt_log (norm_pos_iff.2 (hG.2.1 _ (by omega))) (hG.2.2.1 _ hjm)
    refine ⟨?_, Real.log ‖w570589 x.1.1‖ - Real.log ‖w570589 y.1.1‖, by rw [w378092]; linarith,
      fun g hg => ?_⟩
    · show v231836 l (w531359 Z (Real.log ‖w570589 x.1.1‖) z.1) = v231836 l y.1.2
      rw [hc]
    · change g ∈ w982453 (v231836 l (w531359 Z (Real.log ‖w570589 x.1.1‖) z.1)) at hg
      rw [hc] at hg
      have w652731 : ∀ σ ∈ w057009 y.1.2 g,
          ¬ (Real.log ‖w570589 (x.1.1 + 1)‖ < σ ∧ σ < Real.log ‖w570589 x.1.1‖) :=
        fun σ hσ => (hG.2.2.2.2 _ w687878 g hg σ hσ).2.2 _ hjm
      obtain ⟨c1, c2, w915672⟩ := w073135 y.1.2 _ _ hlt g w652731
      rw [← w378092] at c1 c2 w915672
      have hw1 : (w967994 p l hl Z m w570589 x).w (some z) g =
          v481252 y.1.2 true (Real.log ‖w570589 x.1.1‖) (-1) g := by
        show v481252 (w531359 Z (Real.log ‖w570589 x.1.1‖) z.1) true (Real.log ‖w570589 x.1.1‖) (-1) g = _
        rw [hc]
      have w503105 : (w967994 p l hl Z m w570589 y).w none g = v481252 y.1.2 true (Real.log ‖w570589 y.1.1‖) 1 g :=
        rfl
      dsimp only
      rw [hw1, w503105]
      exact ⟨c1, c2, w915672⟩
  · obtain ⟨y, d'⟩ := e
    obtain ⟨x, d⟩ := e'
    dsimp only at hd he
    subst he
    obtain ⟨w378092, z, rfl, hz⟩ := hd
    have hc := w974983 _ Z m w570589 hG x.1.1 y w378092 z.1 hz
    have hjm : x.1.1 < m := by have := y.2.1; omega
    have w687878 : y.1.2 ∈ Z := y.2.2.1
    have hlt : Real.log ‖w570589 (x.1.1 + 1)‖ < Real.log ‖w570589 x.1.1‖ :=
      Real.log_lt_log (norm_pos_iff.2 (hG.2.1 _ (by omega))) (hG.2.2.1 _ hjm)
    refine ⟨?_, Real.log ‖w570589 x.1.1‖ - Real.log ‖w570589 y.1.1‖, by rw [w378092]; linarith,
      fun g hg => ?_⟩
    · show v231836 l y.1.2 = v231836 l (w531359 Z (Real.log ‖w570589 x.1.1‖) z.1)
      rw [hc]
    · change g ∈ w982453 (v231836 l y.1.2) at hg
      have w652731 : ∀ σ ∈ w057009 y.1.2 g,
          ¬ (Real.log ‖w570589 (x.1.1 + 1)‖ < σ ∧ σ < Real.log ‖w570589 x.1.1‖) :=
        fun σ hσ => (hG.2.2.2.2 _ w687878 g hg σ hσ).2.2 _ hjm
      obtain ⟨c1, c2, w915672⟩ := w073135 y.1.2 _ _ hlt g w652731
      rw [← w378092] at c1 c2 w915672
      have hw1 : (w967994 p l hl Z m w570589 x).w (some z) g =
          v481252 y.1.2 true (Real.log ‖w570589 x.1.1‖) (-1) g := by
        show v481252 (w531359 Z (Real.log ‖w570589 x.1.1‖) z.1) true (Real.log ‖w570589 x.1.1‖) (-1) g = _
        rw [hc]
      have w503105 : (w967994 p l hl Z m w570589 y).w none g = v481252 y.1.2 true (Real.log ‖w570589 y.1.1‖) 1 g :=
        rfl
      dsimp only
      rw [hw1, w503105]
      refine ⟨by omega, ?_, w915672.symm⟩
      rw [c2, c1]
      push_cast
      ring


theorem w739208 {p : ℕ} [Fact p.Prime] (s : ℝ) (x : w216463 p) :
    ‖v566950 s x - x‖ < Real.exp s :=
  Classical.epsilon_spec (p := fun y => ‖y - x‖ < Real.exp s)
    ⟨x, by simpa using Real.exp_pos s⟩

theorem w642372 {p : ℕ} [Fact p.Prime] (s : ℝ) {x x' : w216463 p}
    (h : ‖x - x'‖ < Real.exp s) : v566950 s x = v566950 s x' := by
  unfold v566950
  congr 1
  funext y
  apply propext
  constructor
  · intro h1
    have := w664113 (y - x) (x - x')
    rw [sub_add_sub_cancel] at this
    exact this.trans_lt (max_lt h1 h)
  · intro h1
    have := w664113 (y - x') (x' - x)
    rw [sub_add_sub_cancel, ← norm_neg (x' - x), neg_sub] at this
    exact this.trans_lt (max_lt h1 h)

theorem w906106 {p : ℕ} [Fact p.Prime] {Z : Finset (w216463 p)} {T : w216463 p → Set (w857780 p)}
    {m : ℕ} {w570589 : ℕ → w216463 p} (hG : w767388 p Z T m w570589) {j : ℕ} (hj : j ≤ m) :
    Real.exp (Real.log ‖w570589 j‖) = ‖w570589 j‖ :=
  Real.exp_log (norm_pos_iff.mpr (hG.2.1 j hj))

theorem w812783 {p : ℕ} [Fact p.Prime] {Z : Finset (w216463 p)} {T : w216463 p → Set (w857780 p)}
    {m : ℕ} {w570589 : ℕ → w216463 p} (hG : w767388 p Z T m w570589) (x : w657451 Z m w570589) (hx : x.1.1 = 0) :
    x = w263446 Z m w570589 hG.1 := by
  obtain ⟨⟨j, a⟩, hjm, ha, hc⟩ := x
  simp only at hx
  subst hx
  have hc' : w247762 Z (Real.log ‖w570589 0‖) a = a := hc
  have hd : ‖a - 0‖ ≤ Real.exp (Real.log ‖w570589 0‖) := by
    rw [w906106 hG (Nat.zero_le m)]
    by_cases h0 : a = 0
    · simp [h0]
    · exact (hG.2.2.2.1 a ha 0 hG.1 h0).2.1.le
  apply Subtype.ext
  show ((0 : ℕ), a) = (0, w247762 Z (Real.log ‖w570589 0‖) 0)
  rw [Prod.mk.injEq]
  exact ⟨rfl, hc'.symm.trans (w956305 Z _ hd)⟩

theorem w554706 {p : ℕ} [Fact p.Prime] {Z : Finset (w216463 p)} {T : w216463 p → Set (w857780 p)}
    {m : ℕ} {w570589 : ℕ → w216463 p} (hG : w767388 p Z T m w570589) (x : w657451 Z m w570589) (i : ℕ)
    (hi : x.1.1 = i + 1) :
    ∃ (y : w657451 Z m w570589) (d : w362565 y.1.2 (Real.log ‖w570589 y.1.1‖)),
      d ≠ none ∧ w137725 y d x := by
  have w588651 : i ≤ m := by have := x.2.1; omega
  have hcs := w211987 (Real.log ‖w570589 i‖) x.2.2.1
  have hr := w739208 (Real.log ‖w570589 i‖) x.1.2
  have w227885 := w642372 (Real.log ‖w570589 i‖) hr
  have hz : ‖v566950 (Real.log ‖w570589 i‖) x.1.2 - w247762 Z (Real.log ‖w570589 i‖) x.1.2‖ ≤
      Real.exp (Real.log ‖w570589 i‖) := by
    have := w664113 (v566950 (Real.log ‖w570589 i‖) x.1.2 - x.1.2)
      (x.1.2 - w247762 Z (Real.log ‖w570589 i‖) x.1.2)
    rw [sub_add_sub_cancel] at this
    refine this.trans (max_le hr.le ?_)
    rw [← norm_neg, neg_sub]
    exact hcs.2
  refine ⟨⟨(i, w247762 Z (Real.log ‖w570589 i‖) x.1.2), w588651, hcs.1, w956305 Z _ hcs.2⟩,
    some ⟨v566950 (Real.log ‖w570589 i‖) x.1.2, hz, w227885⟩, Option.some_ne_none _, hi, _, rfl, ?_⟩
  show ‖v566950 (Real.log ‖w570589 i‖) x.1.2 - x.1.2‖ < ‖w570589 i‖
  exact hr.trans_eq (w906106 hG w588651)

theorem w331253 (p : ℕ) [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (Z : Finset (w216463 p))
    (T : w216463 p → Set (w857780 p)) (m : ℕ) (w570589 : ℕ → w216463 p) (hG : w767388 p Z T m w570589) :
    (∀ x, Relation.ReflTransGen (fun y z => ∃ d d', w588883 p l hl Z m w570589 ⟨y, d⟩ ⟨z, d'⟩)
      (w263446 Z m w570589 hG.1) x) ∧
    (∀ x, x ≠ w263446 Z m w570589 hG.1 → ∃ (y : w657451 Z m w570589) (d : (w967994 p l hl Z m w570589 y).Dir),
      d ≠ none ∧ w588883 p l hl Z m w570589 ⟨x, none⟩ ⟨y, d⟩ ∧ m - x.1.1 < m - y.1.1) ∧
    (∀ x (d : (w967994 p l hl Z m w570589 x).Dir) e', d ≠ none → w588883 p l hl Z m w570589 ⟨x, d⟩ e' →
      e'.2 = none ∧ m - e'.1.1.1 < m - x.1.1) ∧
    (∀ x e', w588883 p l hl Z m w570589 ⟨x, none⟩ e' → e'.2 ≠ none) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · suffices h : ∀ (n : ℕ) (x : w657451 Z m w570589), x.1.1 = n →
        Relation.ReflTransGen (fun y z => ∃ d d', w588883 p l hl Z m w570589 ⟨y, d⟩ ⟨z, d'⟩)
          (w263446 Z m w570589 hG.1) x from fun x => h _ x rfl
    intro n
    induction n with
    | zero =>
      intro x hx
      obtain rfl := w812783 hG x hx
      exact Relation.ReflTransGen.refl
    | succ i ih =>
      intro x hx
      obtain ⟨y, d, _, hd⟩ := w554706 hG x i hx
      exact (ih y (by have := hd.1; omega)).tail ⟨d, none, Or.inl ⟨hd, rfl⟩⟩
  · intro x hx
    obtain ⟨i, hi⟩ : ∃ i, x.1.1 = i + 1 := by
      rcases h : x.1.1 with _ | i
      · exact absurd (w812783 hG x h) hx
      · exact ⟨i, rfl⟩
    obtain ⟨y, d, hdn, hd⟩ := w554706 hG x i hi
    refine ⟨y, d, hdn, Or.inr ⟨hd, rfl⟩, ?_⟩
    have := x.2.1
    have := hd.1
    omega
  · rintro x d e' hdn (⟨hd, he⟩ | ⟨_, hd⟩)
    · refine ⟨he, ?_⟩
      have h1 : e'.1.1.1 ≤ m := e'.1.2.1
      have h2 : e'.1.1.1 = x.1.1 + 1 := hd.1
      omega
    · exact absurd hd hdn
  · rintro x e' (⟨⟨_, z, hz, _⟩, _⟩ | ⟨⟨_, z, hz, _⟩, _⟩)
    · cases hz
    · rw [hz]
      exact Option.some_ne_none _

theorem w947118 {p : ℕ} [Fact p.Prime] (Z : Finset (w216463 p)) (m : ℕ) (w570589 : ℕ → w216463 p) :
    Finite (w657451 Z m w570589) :=
  Finite.of_injective (β := Fin (m + 1) × Z)
    (fun x => (⟨x.1.1, Nat.lt_succ_of_le x.2.1⟩, ⟨x.1.2, x.2.2.1⟩)) (by
      rintro ⟨⟨j, a⟩, h⟩ ⟨⟨j', a'⟩, h'⟩ hh
      simp only [Prod.mk.injEq, Fin.mk.injEq, Subtype.mk.injEq] at hh
      obtain ⟨rfl, rfl⟩ := hh
      rfl)

def w873203 (p : ℕ) [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (base : Set (w857780 p))
    (w982453 : (w857780 p → w857780 p) → Set (w857780 p)) (Z : Finset (w216463 p)) (m : ℕ) (w570589 : ℕ → w216463 p)
    (hG : w767388 p Z (fun b => w982453 (v231836 l b)) m w570589) (hB : w059896 Z base) :
    Complex p (w216463 p) (w857780 p) (w109557 p) base w982453 where
  V := w657451 Z m w570589
  finite := w947118 Z m w570589
  root := w263446 Z m w570589 hG.1
  S := w967994 p l hl Z m w570589
  Edge := w588883 p l hl Z m w570589
  symm _ _ h := h.symm
  kinds x d := w322714 p l hl base w982453 Z m w570589 hG hB x d
  edge e e' h := w624937 p l hl w982453 Z m w570589 hG e e' h
  conn := (w331253 p l hl Z _ m w570589 hG).1

def w150829 (p : ℕ) [Fact p.Prime] (l : w216463 p → w216463 p) (hl : w586882 p l) (base : Set (w857780 p))
    (w982453 : (w857780 p → w857780 p) → Set (w857780 p)) (Z : Finset (w216463 p)) (m : ℕ) (w570589 : ℕ → w216463 p)
    (hG : w767388 p Z (fun b => w982453 (v231836 l b)) m w570589) (hB : w059896 Z base) :
    (w873203 p l hl base w982453 Z m w570589 hG hB).w796188 (Algebra.adjoin (w216463 p) {(RatFunc.X : w857780 p)}) where
  up _ := none
  height x := m - x.1.1
  w129731 x := (w696549 p l Z x.1.2 (w570589 x.1.1)).2.2.2.2.2.2.1
  top := (w229216 p l hl Z _ _ _).1 fun g hg σ hσ =>
    (hG.2.2.2.2 _ (w211987 _ hG.1).1 g hg σ hσ).2.1
  parent := (w331253 p l hl Z _ m w570589 hG).2.1
  child := (w331253 p l hl Z _ m w570589 hG).2.2.1
  w652607 := (w331253 p l hl Z _ m w570589 hG).2.2.2
  poly x g hg := by
    obtain ⟨h1, h2, h3⟩ := (w696549 p l Z x.1.2 (w570589 x.1.1)).2.2.2.2.2.2.2 g hg
    refine ⟨h1, h2 _, fun d => ⟨h2 _, ?_⟩⟩
    rcases d with _ | d
    · intro h
      exact absurd rfl h
    · intro _
      exact h3 _

end w279672

theorem w279672 : w445758 := by
  intro hE p hp
  obtain ⟨l, hl⟩ := hE p
  refine ⟨w439130.w469703.w279672.w109557 p,
    (Classical.choose_spec (w439130.w469703.w279672.w064816 p)).1, ?_⟩
  intro base w982453 hb ht
  obtain ⟨Z, m, w570589, hB, hG⟩ := w439130.w469703.w279672.w665113 p base
    (fun b => w982453 (w439130.w469703.w279672.v231836 l b)) hb (fun b => ht _)
  exact ⟨w439130.w469703.w279672.w873203 p l hl base w982453 Z m w570589 hG hB,
    ⟨w439130.w469703.w279672.w150829 p l hl base w982453 Z m w570589 hG hB⟩⟩

end w439130.w469703
