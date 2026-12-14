module
public import P.M41196

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

theorem w324438 (w : InfinitePlace ℚ) (k : ℤ) : w (k : ℚ) = |(k : ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]

theorem w797999 : ∑ v : InfinitePlace ℚ, v.mult = 1 := by
  rw [InfinitePlace.sum_mult_eq, Module.finrank_self]

theorem w891259 (w : InfinitePlace ℚ) : w.mult = 1 := by
  have hle : w.mult ≤ ∑ v : InfinitePlace ℚ, v.mult :=
    Finset.single_le_sum (fun v _ => Nat.zero_le v.mult) (Finset.mem_univ w)
  have hpos : 0 < w.mult := w.mult_pos
  rw [w797999] at hle
  omega

theorem w056465 : Fintype.card (InfinitePlace ℚ) = 1 := by
  have hs := w797999
  simp only [w891259, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one] at hs
  exact hs

theorem w015408 : Nonempty (InfinitePlace ℚ) :=
  Fintype.card_pos_iff.mp (by rw [w056465]; exact Nat.one_pos)

theorem w155657 (v : FinitePlace ℚ) (k : ℤ) : v (k : ℚ) ≤ 1 := by
  have h := FinitePlace.norm_le_one ℚ v.maximalIdeal (k : 𝓞 ℚ)
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  simpa using h

theorem w259033 (v : FinitePlace ℚ) : v (1 : ℚ) = 1 := by
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply, map_one, norm_one]

theorem w442833 {n : ℕ} (v : FinitePlace ℚ) (z : Fin n → ℤ) (i₀ : Fin n)
    (h1 : z i₀ = 1) : w369295 v (fun i => (z i : ℚ)) = 1 := by
  have : Nonempty (Fin n) := ⟨i₀⟩
  apply le_antisymm
  · exact ciSup_le fun i => w155657 v (z i)
  · have h := le_ciSup (Set.finite_range fun i => v (z i : ℚ)).bddAbove i₀
    simp only [h1, Int.cast_one, w259033] at h
    exact h

theorem w554093 {n : ℕ} (w : InfinitePlace ℚ) (z : Fin n → ℤ) :
    w467041 w (fun i => (z i : ℚ)) = w646365 z := by
  unfold w467041 w646365
  simp only [w324438]

theorem w060717 {n : ℕ} (z : Fin n → ℤ) (i₀ : Fin n) (h1 : z i₀ = 1) :
    w126728 (fun i => (z i : ℚ)) = w646365 z := by
  have hw : ∀ w : InfinitePlace ℚ, w467041 w (fun i => (z i : ℚ)) ^ w.mult = w646365 z := fun w => by
    rw [w891259, pow_one, w554093]
  unfold w126728
  rw [finprod_congr fun v => w442833 v z i₀ h1, finprod_one, mul_one,
    Finset.prod_congr rfl fun w _ => hw w, Finset.prod_const, Finset.card_univ,
    w056465, pow_one]

theorem w614117 {n : ℕ} (z : Fin n → ℤ) (i₀ : Fin n) (h1 : z i₀ = 1) :
    v818239 (fun i => (z i : ℚ)) = Real.log (w646365 z) := by
  unfold v818239
  rw [w060717 z i₀ h1, Module.finrank_self, Nat.cast_one, div_one]

theorem w318851 {n : ℕ} (z : Fin n → ℤ) (M : ℝ) (j : Fin n) (hj : |(z j : ℝ)| = M)
    (h : ∀ i, |(z i : ℝ)| ≤ M) : w646365 z = M := by
  have : Nonempty (Fin n) := ⟨j⟩
  apply le_antisymm (ciSup_le h)
  rw [← hj]
  exact le_ciSup (Set.finite_range fun i => |(z i : ℝ)|).bddAbove j

theorem w863121 : Real.log |(discr ℚ : ℝ)| = 0 := by
  rw [NumberField.discr_rat]; simp

theorem w252791 (B : ℝ) : ∃ N : ℕ, 1 ≤ N ∧ B < Real.log N := by
  refine ⟨⌈Real.exp B⌉₊ + 1, by omega, ?_⟩
  have h : Real.exp B < ((⌈Real.exp B⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil (Real.exp B)]
  have := Real.log_lt_log (Real.exp_pos B) h
  rwa [Real.log_exp] at this

def w562202 : Fin 3 → Fin 3 → ℚ := fun r => Pi.single r 1

theorem w238741 (r : Fin 3) (x : Fin 3 → ℚ) : w562202 r ⬝ᵥ x = x r := by
  simp [w562202, dotProduct, Pi.single_apply]

theorem w583080 : LinearIndependent ℚ w562202 := by
  convert (Pi.basisFun ℚ (Fin 3)).linearIndependent using 1
  funext r
  simp [w562202]

theorem w432693 :
    v249888 w562202 (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) :=
  ⟨fun _ => w583080, fun v w573381 => by simp at w573381⟩

theorem w925504 (r : Fin 3) : w819823 (w562202 r) = 0 := by
  have e : (Fin.cons 1 (w562202 r) : Fin (3 + 1) → ℚ) =
      fun i => (((Fin.cons (1 : ℤ) (Pi.single r (1 : ℤ)) : Fin (3 + 1) → ℤ) i : ℤ) : ℚ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · by_cases h : j = r <;> simp [w562202, h]
  have hb : ∀ i, |(((Fin.cons (1 : ℤ) (Pi.single r (1 : ℤ)) : Fin (3 + 1) → ℤ) i : ℤ) : ℝ)| ≤ 1 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · by_cases h : j = r <;> simp [h]
  unfold w819823
  rw [e, w614117 _ 0 (by simp), w318851 _ 1 0 (by simp) hb, Real.log_one]

theorem w689056 : w224273 w562202 = 0 := by
  unfold w224273
  simp [w925504]

theorem w761246 : v674267 w562202 (∅ : Finset (FinitePlace ℚ)) = 1 := by
  unfold v674267 w285502
  rw [w689056, w863121, Finset.prod_empty, Real.log_one]
  norm_num

theorem w983566 : w682728 w562202 = 1 := by
  unfold w682728
  rw [w689056, w863121]
  norm_num

theorem w163952 (x : Fin 3 → ℚ) (hx : x 2 = 0) :
    lhs w562202 (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) x = 0 := by
  obtain ⟨w⟩ := w015408
  have h0 : w (0 : ℚ) = 0 := by simp
  unfold lhs
  rw [Finset.prod_empty, mul_one]
  refine Finset.prod_eq_zero (Finset.mem_univ w) (Finset.prod_eq_zero (Finset.mem_univ 2) ?_)
  simp only [id, w238741, hx, w891259, pow_one]
  rw [h0, zero_div]

def w282695 (N : ℕ) : Fin 3 → ℤ := ![1, N, 0]

def w169384 : Fin 3 → ℤ := ![0, 0, 1]

def w019184 (N : ℕ) : Fin 3 → ℤ := ![1, N, -((N : ℤ) + 1)]

theorem w402643 (N : ℕ) (hN : 1 ≤ N) : w646365 (w282695 N) = N := by
  refine w318851 _ _ 1 (by simp [w282695]) fun i => ?_
  fin_cases i <;> simp [w282695, hN]

theorem w596188 : w646365 w169384 = 1 := by
  refine w318851 _ _ 2 (by simp [w169384]) fun i => ?_
  fin_cases i <;> simp [w169384]

theorem w059122 (N : ℕ) : w646365 (w019184 N) = (N : ℝ) + 1 := by
  have h0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  have hj : |((w019184 N 2 : ℤ) : ℝ)| = (N : ℝ) + 1 := by
    show |(((-((N : ℤ) + 1)) : ℤ) : ℝ)| = _
    push_cast
    rw [abs_neg, abs_of_nonneg h0]
  refine w318851 _ _ 2 hj fun i => ?_
  fin_cases i
  · simp [w019184]
  · simp [w019184]
  · exact hj.le

theorem w710735 (t : ℕ) (B : ℝ) :
    ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
      lhs w562202 (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) x ≤
        w126728 x ^ (-(((3 : ℕ) : ℝ) + 1 / ((t : ℝ) + 1))) ∧
      B < v818239 x ∧ ∃ y : Fin 3 → ℚ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ v818239 y = 0 := by
  obtain ⟨N, hN, hB⟩ := w252791 B
  refine ⟨fun i => (w282695 N i : ℚ), ?_, ?_, ?_, fun i => (w169384 i : ℚ), ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [w282695] at this
  · rw [w163952 _ (by simp [w282695]),
      w060717 (w282695 N) 0 (by simp [w282695]), w402643 N hN]
    positivity
  · rwa [w614117 (w282695 N) 0 (by simp [w282695]), w402643 N hN]
  · intro h
    have := congrFun h 2
    simp [w169384] at this
  · simp [dotProduct, Fin.sum_univ_three, w282695, w169384]
  · rw [w614117 w169384 2 (by simp [w169384]), w596188, Real.log_one]

theorem w330858 (t A : ℕ) :
    Module.finrank ℚ ℚ = 1 ∧
      v249888 w562202 (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) ∧
      ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
        lhs w562202 (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) x ≤
          w126728 x ^ (-(((3 : ℕ) : ℝ) + 1 / ((t : ℝ) + 1))) ∧
        (A : ℝ) * v674267 w562202 (∅ : Finset (FinitePlace ℚ)) < v818239 x ∧
        ∃ y : Fin 3 → ℚ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧
          v818239 y ≤ A * v674267 w562202 (∅ : Finset (FinitePlace ℚ)) := by
  obtain ⟨x, hx, hl, hB, y, hy, hxy, hy0⟩ :=
    w710735 t ((A : ℝ) * v674267 w562202 (∅ : Finset (FinitePlace ℚ)))
  refine ⟨Module.finrank_self ℚ, w432693, x, hx, hl, hB, y, hy, hxy, ?_⟩
  rw [hy0, w761246]
  positivity

theorem w624419 (t A : ℕ) :
    Module.finrank ℚ ℚ = 1 ∧ LinearIndependent ℚ (fun i : Fin 3 => w562202 (id i)) ∧
      ∃ x : Fin 3 → ℤ, x ≠ 0 ∧
        ∏ i : Fin 3, ‖∑ j : Fin 3, (Rat.castHom ℂ) (w562202 (id i) j) * (x j : ℂ)‖ ≤
          w646365 x ^ (-(1 / ((t : ℝ) + 1))) ∧
        (A : ℝ) * w682728 w562202 < Real.log (w646365 x) ∧
        ∃ y : Fin 3 → ℤ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ Real.log (w646365 y) ≤ A * w682728 w562202 := by
  obtain ⟨N, hN, hB⟩ := w252791 ((A : ℝ) * w682728 w562202)
  refine ⟨Module.finrank_self ℚ, w583080, w282695 N, ?_, ?_, ?_,
    w169384, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [w282695] at this
  · rw [Finset.prod_eq_zero (Finset.mem_univ 2)
      (by simp [w562202, Pi.single_apply, w282695]),
      w402643 N hN]
    positivity
  · rwa [w402643 N hN]
  · intro h
    have := congrFun h 2
    simp [w169384] at this
  · simp [dotProduct, Fin.sum_univ_three, w282695, w169384]
  · rw [w596188, Real.log_one, w983566]
    positivity

theorem w469499 (N : ℕ) : ∑ i : Fin 3, (w019184 N i : ℚ) = 0 := by
  simp [Fin.sum_univ_three, w019184]
  ring

theorem w201541 (N : ℕ) (hN : 1 ≤ N) :
    w820413 (n := 2) (fun i : Fin 3 => (w019184 N i : ℚ)) := by
  have hN' : (1 : ℚ) ≤ N := by exact_mod_cast hN
  intro I w713276 huniv
  have e : ∑ i ∈ I, (w019184 N i : ℚ) =
      ∑ i : Fin 3, if i ∈ I then (w019184 N i : ℚ) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e, Fin.sum_univ_three]
  by_cases h0 : (0 : Fin 3) ∈ I <;> by_cases h1 : (1 : Fin 3) ∈ I <;>
    by_cases h2 : (2 : Fin 3) ∈ I
  · exact absurd (Finset.eq_univ_of_forall fun i => by fin_cases i <;> assumption) huniv
  all_goals first
    | (obtain ⟨i, hi⟩ := w713276; fin_cases i <;> contradiction)
    | (simp only [h0, h1, h2, ite_true, ite_false]
       simp only [w019184, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
         Matrix.cons_val_two, Matrix.tail_cons]
       push_cast
       intro h
       linarith)

theorem w263641 (B : ℝ) :
    ∃ x : Fin 3 → ℚ, ∑ i, x i = 0 ∧ w820413 (n := 2) x ∧ B < v818239 x := by
  obtain ⟨N, hN, hB⟩ := w252791 B
  refine ⟨fun i => (w019184 N i : ℚ), w469499 N,
    w201541 N hN, ?_⟩
  rw [w614117 (w019184 N) 0 (by simp [w019184]), w059122 N]
  exact hB.trans (Real.log_lt_log (by exact_mod_cast hN) (by linarith))


theorem w171484 {n : ℕ} (y : Fin n → ℚ) (hy : y ≠ 0) :
    ∃ (c : ℚ) (z : Fin n → ℤ), c ≠ 0 ∧ Finset.univ.gcd z = 1 ∧ y = c • fun i => (z i : ℚ) := by
  classical
  have hD : (∏ j, ((y j).den : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by exact_mod_cast (y j).den_ne_zero
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℤ, ∀ i, (w i : ℚ) = (∏ j, ((y j).den : ℚ)) * y i := by
    refine ⟨fun i => (y i).num * ∏ j ∈ Finset.univ.erase i, ((y j).den : ℤ), fun i => ?_⟩
    have hp : ((y i).den : ℚ) * ∏ j ∈ Finset.univ.erase i, ((y j).den : ℚ) =
        ∏ j, ((y j).den : ℚ) :=
      Finset.mul_prod_erase _ (fun j => ((y j).den : ℚ)) (Finset.mem_univ i)
    push_cast
    rw [← hp, ← Rat.mul_den_eq_num]
    ring
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  have : Nonempty (Fin n) := ⟨i₀⟩
  obtain ⟨z, hz, hgcd⟩ := Finset.extract_gcd w Finset.univ_nonempty
  have hg : ((Finset.univ.gcd w : ℤ) : ℚ) ≠ 0 := by
    intro h0
    have h1 : w i₀ = 0 :=
      Finset.gcd_eq_zero_iff.mp (by exact_mod_cast h0) i₀ (Finset.mem_univ _)
    have h2 := hw i₀
    rw [h1, Int.cast_zero] at h2
    exact mul_ne_zero hD hi₀ h2.symm
  refine ⟨((Finset.univ.gcd w : ℤ) : ℚ) / ∏ j, ((y j).den : ℚ), z, div_ne_zero hg hD, hgcd, ?_⟩
  funext i
  have h1 := hw i
  rw [hz i (Finset.mem_univ i)] at h1
  push_cast at h1
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hD]
  linear_combination -h1

private theorem w691142 {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K)
    (hx : x ≠ 0) : w126728 x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem w771788 {n : ℕ} [Nonempty (Fin n)] (c : ℚ) (z : Fin n → ℤ) (hc : c ≠ 0)
    (hz : Finset.univ.gcd z = 1) :
    v818239 (c • fun i => (z i : ℚ)) = Real.log (((⨆ i, |z i| : ℤ)) : ℝ) := by
  have w333658 : (fun i => (z i : ℚ)) ≠ 0 := by
    intro h
    apply one_ne_zero (α := ℤ)
    rw [← hz]
    refine Finset.gcd_eq_zero_iff.mpr fun i _ => ?_
    have := congrFun h i
    simpa using this
  unfold v818239
  rw [w691142 _ (smul_ne_zero hc w333658), Height.mulHeight_smul_eq_mulHeight _ hc,
    Module.finrank_self, Nat.cast_one, div_one,
    show (fun i => (z i : ℚ)) = Int.cast ∘ z from rfl, Rat.mulHeight_eq_max_abs_of_gcd_eq_one hz]

def w459960 (N : ℕ) : Fin 3 → ℤ := ![1, N, (N : ℤ) ^ 2]

theorem w708088 (N : ℕ) (hN : 1 ≤ N) (a b c : ℤ) (ha : |a| < N)
    (hb : |b| < N) (h : a + b * N + c * (N : ℤ) ^ 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have w595136 : (N : ℤ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have ha0 : a = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-(b + c * N), by linear_combination h⟩ ha
  subst ha0
  have h' : b + c * N = 0 := by
    have h2 : (N : ℤ) * (b + c * N) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left w595136
  have w055743 : b = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-c, by linear_combination h'⟩ hb
  subst w055743
  refine ⟨rfl, rfl, ?_⟩
  have h3 : c * N = 0 := by linear_combination h'
  exact (mul_eq_zero.mp h3).resolve_right w595136

theorem w164609 (N : ℕ) (hN : 1 ≤ N) (y : Fin 3 → ℚ) (hy : y ≠ 0)
    (hyx : y ⬝ᵥ (fun i => (w459960 N i : ℚ)) = 0) : Real.log N ≤ v818239 y := by
  obtain ⟨c, z, hc, hz, hyz⟩ := w171484 y hy
  subst hyz
  rw [w771788 c z hc hz]
  have hrel : z 0 + z 1 * N + z 2 * (N : ℤ) ^ 2 = 0 := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, w459960,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons] at hyx
    push_cast at hyx
    have h1 : c * (((z 0 + z 1 * N + z 2 * (N : ℤ) ^ 2 : ℤ)) : ℚ) = 0 := by
      push_cast
      linear_combination hyx
    exact_mod_cast (mul_eq_zero.mp h1).resolve_left hc
  have hM : ∀ i, |z i| ≤ ⨆ j, |z j| := fun i =>
    le_ciSup (Set.finite_range fun j => |z j|).bddAbove i
  have hNM : (N : ℤ) ≤ ⨆ j, |z j| := by
    refine not_lt.mp fun hlt => ?_
    obtain ⟨h0, h1, h2⟩ := w708088 N hN (z 0) (z 1) (z 2)
      ((hM 0).trans_lt hlt) ((hM 1).trans_lt hlt) hrel
    have h3 : Finset.univ.gcd z = 0 :=
      Finset.gcd_eq_zero_iff.mpr fun i _ => by fin_cases i <;> assumption
    rw [hz] at h3
    exact one_ne_zero h3
  exact Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hNM)

theorem w435664 (N : ℕ) (hN : 1 ≤ N) : w646365 (w459960 N) = (N : ℝ) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have w360284 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hj : |((w459960 N 2 : ℤ) : ℝ)| = (N : ℝ) ^ 2 := by
    show |((((N : ℤ) ^ 2) : ℤ) : ℝ)| = _
    push_cast
    exact abs_of_nonneg (by positivity)
  refine w318851 _ _ 2 hj fun i => ?_
  fin_cases i
  · show |(((1 : ℤ)) : ℝ)| ≤ _
    rw [Int.cast_one, abs_one]
    exact hN2
  · show |(((N : ℤ)) : ℝ)| ≤ _
    rw [Int.cast_natCast, Nat.abs_cast]
    exact w360284
  · exact hj.le

theorem w076946 : w767044 w562202 = 1 := by
  unfold w767044
  rw [w689056, w863121]
  norm_num

theorem w746925 (A : ℕ) :
    ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
      (∀ y : Fin 3 → ℚ, y ≠ 0 → v818239 y ≤ A * w767044 w562202 → y ⬝ᵥ x ≠ 0) ∧
      (A : ℝ) * w767044 w562202 < v818239 x := by
  obtain ⟨N, hN, hB⟩ := w252791 ((A : ℝ) * w767044 w562202)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨fun i => (w459960 N i : ℚ), ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [w459960] at this
  · intro y hy hyA hyx
    have := w164609 N hN y hy hyx
    linarith
  · rw [w614117 (w459960 N) 0 (by simp [w459960]), w435664 N hN]
    exact hB.trans_le (Real.log_le_log (by linarith) (by nlinarith))

end w439130.v447140.v804606
