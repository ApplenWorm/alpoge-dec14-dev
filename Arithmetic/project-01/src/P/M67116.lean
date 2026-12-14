import P.M55095

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216.M
open Polynomial Height Module

section Field
variable {K : Type} [Field K]

def w000881 (n : ℕ) (A : K[X]) (v : Fin 2 → K) : K :=
  ∑ t ∈ Finset.range (n + 1), A.coeff t * (v 0 ^ t * v 1 ^ (n - t))

theorem w757051 (n : ℕ) (A : K[X]) (hA : A.natDegree ≤ n) (v : Fin 2 → K) (h1 : v 1 ≠ 0) :
    w000881 n A v = v 1 ^ n * A.eval (v 0 / v 1) := by
  rw [w000881, eval_eq_sum_range' (by omega : A.natDegree < n + 1), Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' : t ≤ n := by simp at ht; omega
  have hp : v 1 ^ n = v 1 ^ (n - t) * v 1 ^ t := by rw [← pow_add, Nat.sub_add_cancel ht']
  rw [hp, div_pow]
  field_simp

theorem w190523 (n : ℕ) (A : K[X]) (v : Fin 2 → K) (h1 : v 1 = 0) :
    w000881 n A v = A.coeff n * v 0 ^ n := by
  rw [w000881, Finset.sum_eq_single n]
  · simp
  · intro t ht w147913
    have : 0 < n - t := by simp at ht; omega
    simp [h1, zero_pow this.ne']
  · intro h; simp at h

theorem w211508 (n m : ℕ) (A B : K[X]) (hA : A.natDegree ≤ n) (hB : B.natDegree ≤ m)
    (v : Fin 2 → K) : w000881 (n + m) (A * B) v = w000881 n A v * w000881 m B v := by
  by_cases h1 : v 1 = 0
  · rw [w190523 _ _ _ h1, w190523 _ _ _ h1, w190523 _ _ _ h1,
      coeff_mul_add_eq_of_natDegree_le hA hB, pow_add]
    ring
  · rw [w757051 _ _ (natDegree_mul_le.trans (add_le_add hA hB)) _ h1, w757051 _ _ hA _ h1,
      w757051 _ _ hB _ h1, eval_mul, pow_add]
    ring

theorem w012096 (n : ℕ) (A B : K[X]) (v : Fin 2 → K) : w000881 n (A + B) v = w000881 n A v + w000881 n B v := by
  simp [w000881, add_mul, Finset.sum_add_distrib]

theorem w591884 (n : ℕ) (a : K) (A : K[X]) (v : Fin 2 → K) : w000881 n (C a * A) v = a * w000881 n A v := by
  simp [w000881, Finset.mul_sum, mul_assoc]

theorem w218295 (n : ℕ) (v : Fin 2 → K) : w000881 n (X ^ n) v = v 0 ^ n := by
  rw [w000881, Finset.sum_eq_single n]
  · simp
  · intro t _ w147913; simp [coeff_X_pow, w147913]
  · intro h; simp at h

theorem w479265 (n : ℕ) (v : Fin 2 → K) : w000881 n (1 : K[X]) v = v 1 ^ n := by
  rw [w000881, Finset.sum_eq_single 0]
  · simp
  · intro t _ w846707; simp [coeff_one, w846707]
  · intro h; simp at h

def w282051 (n : ℕ) (v : Fin 2 → K) (t : Fin (n + 1)) : K := v 0 ^ (t : ℕ) * v 1 ^ (n - t)

theorem w943561 (n : ℕ) {v : Fin 2 → K} (w573381 : v ≠ 0) : w282051 n v ≠ 0 := by
  intro h
  apply w573381
  have h1 : v 0 ^ n * v 1 ^ (n - n) = 0 := congrFun h (Fin.last n)
  have h2 : v 0 ^ 0 * v 1 ^ (n - 0) = 0 := congrFun h ⟨0, n.succ_pos⟩
  rw [Nat.sub_self, pow_zero, mul_one] at h1
  rw [pow_zero, one_mul, Nat.sub_zero] at h2
  exact funext (Fin.forall_fin_two.mpr ⟨by_contra fun h => pow_ne_zero n h h1, by_contra fun h => pow_ne_zero n h h2⟩)


abbrev w774189 (n : ℕ) := Option (Fin 2 × Fin 2 × Fin (n + 1))

abbrev w647678 (n : ℕ) := Fin 2 × Fin (n + (n + 1) + 1)

def v758432 (n : ℕ) (k : Fin 2) : ℕ := if k = 0 then n + (n + 1) else 0

def row (n : ℕ) (P : Fin 2 → K[X]) (c₀ : K) (i : w647678 n) : w774189 n → K
  | none => if (i.2 : ℕ) = v758432 n i.1 then c₀ else 0
  | some p => if p.1 = i.1 ∧ (p.2.2 : ℕ) ≤ i.2 then (P p.2.1).coeff (i.2 - p.2.2) else 0

def w119390 (n : ℕ) (c : w774189 n → K) (k j : Fin 2) : K[X] :=
  ∑ t : Fin (n + 1), C (c (some (k, j, t))) * X ^ (t : ℕ)

theorem w030213 (n : ℕ) (c : w774189 n → K) (k j : Fin 2) (t : Fin (n + 1)) :
    (w119390 n c k j).coeff t = c (some (k, j, t)) := by
  simp [w119390, coeff_C_mul, coeff_X_pow, Fin.val_inj]

theorem w008243 (n : ℕ) (c : w774189 n → K) (k j : Fin 2) : (w119390 n c k j).natDegree ≤ n :=
  natDegree_sum_le_of_forall_le _ _ fun t _ => (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem w737934 (n : ℕ) (P : Fin 2 → K[X]) (c₀ : K) (c : w774189 n → K) (k : Fin 2)
    (e : Fin (n + (n + 1) + 1)) :
    row n P c₀ (k, e) ⬝ᵥ c =
      (∑ j, w119390 n c k j * P j).coeff e + (if (e : ℕ) = v758432 n k then c₀ else 0) * c none := by
  rw [dotProduct, Fintype.sum_option, add_comm]
  congr 1
  simp only [row, w119390, Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul, coeff_X_pow_mul',
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · simp only [true_and]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  · intro k' _ hk'; simp [hk']
  · simp

theorem w672279 (n : ℕ) (P : Fin 2 → K[X]) (w795580 : ∀ j, (P j).natDegree ≤ n + 1) (c₀ : K)
    (c : w774189 n → K) (hc : ∀ i, row n P c₀ i ⬝ᵥ c = 0) (k : Fin 2) :
    ∑ j, w119390 n c k j * P j + C (c₀ * c none) * X ^ v758432 n k = 0 := by
  ext e
  rw [coeff_add, coeff_C_mul_X_pow, coeff_zero]
  by_cases he : e < n + (n + 1) + 1
  · have := hc (k, ⟨e, he⟩)
    rw [w737934] at this
    simpa [ite_mul] using this
  · have hd : (∑ j, w119390 n c k j * P j).natDegree ≤ n + (n + 1) :=
      natDegree_sum_le_of_forall_le _ _ fun j _ =>
        natDegree_mul_le.trans (add_le_add (w008243 n c k j) (w795580 j))
    have h1 : (∑ j, w119390 n c k j * P j).coeff e = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : e ≠ v758432 n k := by unfold v758432; split_ifs <;> omega
    rw [h1, if_neg h2, add_zero]

theorem w841187 (n : ℕ) (P : Fin 2 → K[X]) (w795580 : ∀ j, (P j).natDegree ≤ n + 1)
    (hcop : IsCoprime (P 0) (P 1)) (htop : (P 0).coeff (n + 1) ≠ 0 ∨ (P 1).coeff (n + 1) ≠ 0)
    (c₀ : K) (c : w774189 n → K) (hc0 : c ≠ 0) (hc : ∀ i, row n P c₀ i ⬝ᵥ c = 0) : c none ≠ 0 := by
  intro h0
  have hA : ∀ k j, w119390 n c k j = 0 := by
    intro k
    have e := w672279 n P w795580 c₀ c hc k
    rw [h0, mul_zero, map_zero, zero_mul, add_zero, Fin.sum_univ_two] at e
    have hd : ∀ j, (w119390 n c k j).natDegree < n + 1 := fun j => Nat.lt_succ_of_le (w008243 n c k j)
    rcases htop with h | h
    · have w513159 : (P 0).natDegree = n + 1 := le_antisymm (w795580 0) (le_natDegree_of_ne_zero h)
      have hP0 : P 0 ≠ 0 := fun h' => h (by simp [h'])
      have h1 : w119390 n c k 1 = 0 := by
        refine eq_zero_of_dvd_of_natDegree_lt ?_ (by rw [w513159]; exact hd 1)
        exact hcop.dvd_of_dvd_mul_right ⟨-(w119390 n c k 0), by linear_combination e⟩
      have w918091 : w119390 n c k 0 = 0 := by
        rw [h1, zero_mul, add_zero] at e
        exact (mul_eq_zero.mp e).resolve_right hP0
      exact Fin.forall_fin_two.mpr ⟨w918091, h1⟩
    · have w513159 : (P 1).natDegree = n + 1 := le_antisymm (w795580 1) (le_natDegree_of_ne_zero h)
      have hP1 : P 1 ≠ 0 := fun h' => h (by simp [h'])
      have w918091 : w119390 n c k 0 = 0 := by
        refine eq_zero_of_dvd_of_natDegree_lt ?_ (by rw [w513159]; exact hd 0)
        exact hcop.symm.dvd_of_dvd_mul_right ⟨-(w119390 n c k 1), by linear_combination e⟩
      have h1 : w119390 n c k 1 = 0 := by
        rw [w918091, zero_mul, zero_add] at e
        exact (mul_eq_zero.mp e).resolve_right hP1
      exact Fin.forall_fin_two.mpr ⟨w918091, h1⟩
  apply hc0
  funext o
  rcases o with _ | ⟨k, j, t⟩
  · exact h0
  · have := congrArg (fun p => p.coeff t) (hA k j)
    simpa [w030213] using this

theorem w871586 {ι κ : Type} [Fintype ι] [Fintype κ] (row : ι → κ → K)
    (h : Fintype.card ι < Fintype.card κ) : ∃ c : κ → K, c ≠ 0 ∧ ∀ i, row i ⬝ᵥ c = 0 := by
  classical
  have hk : LinearMap.ker (Matrix.mulVecLin (Matrix.of row)) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_fintype_fun_eq_card] using h)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).mp hk
  refine ⟨c, hc0, fun i => ?_⟩
  have := congrFun (LinearMap.mem_ker.mp hc) i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec] using this

end Field

section Height
variable {K : Type} [Field K] [AdmissibleAbsValues K]

theorem v319936 (n : ℕ) {v : Fin 2 → K} (w573381 : v ≠ 0) :
    logHeight (w282051 n v) ≤ n * logHeight v := by
  have w434411 := logHeight_fun_prod_eq (K := K) (α := Fin n) (ι := fun _ => Fin 2) (x := fun _ => v)
    (fun _ => w573381)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at w434411
  rw [← w434411]
  have : w282051 n v = (fun I : Fin n → Fin 2 => ∏ a, v (I a)) ∘
      (fun t : Fin (n + 1) => fun a : Fin n => if (a : ℕ) < t then 0 else 1) := by
    funext t
    have ht := t.isLt
    simp only [Function.comp, w282051]
    rw [Fin.prod_univ_eq_prod_range (fun a => v (if a < (t : ℕ) then 0 else 1)) n,
      Finset.prod_apply_ite, Finset.prod_const, Finset.prod_const]
    congr 2
    · rw [show (Finset.range n).filter (fun a => a < (t : ℕ)) = Finset.range t from by
        ext a; simp; omega]
      simp
    · rw [show (Finset.range n).filter (fun a => ¬ a < (t : ℕ)) = Finset.Ico (t : ℕ) n from by
        ext a; simp; omega]
      simp
  rw [this]
  exact logHeight_comp_le _ _

theorem w338276 {α β : Type} [Finite α] [Finite β] (x : β → K) (y : α → K)
    (h : ∀ a, y a = 0 ∨ ∃ b, y a = x b) : logHeight y ≤ logHeight x := by
  have : ∀ a, ∃ s : β ⊕ Unit, y a = Sum.elim x (0 : Unit → K) s := by
    intro a
    rcases h a with h | ⟨b, hb⟩
    · exact ⟨Sum.inr (), by simp [h]⟩
    · exact ⟨Sum.inl b, hb⟩
  choose g hg using this
  have hy : y = Sum.elim x (0 : Unit → K) ∘ g := funext hg
  rw [hy]
  exact (logHeight_comp_le g _).trans (logHeight_sumElim_zero_eq x).le


end Height

section Main
variable {K : Type} [Field K] [NumberField K]

theorem v388482 (h4 : v568754.w790561) (h0 : v568754.v132643) (n : ℕ) (f : w247009 K (n + 1)) (v : Fin 2 → K)
    (w573381 : v ≠ 0) :
    ((n : ℝ) + 1) * logHeight v ≤ finrank ℚ K * Real.log (((n : ℝ) + 1) * 2) +
      ((4 * n + 5) * w458449 (n + 1) ![f.F, f.G] + finrank ℚ K * (4 * n + 5) ^ 2) +
      logHeight (f.v089970 v) := by
  obtain ⟨hP, hQ, hcop, htop, w639332, hact, -, hnz, -⟩ := h0 K (n + 1) f
  set w246706 := w029893 (n + 1) ![f.F, f.G] with w093242
  set J := w458449 (n + 1) ![f.F, f.G] with w513829
  have w632629 : 0 ≤ J := logHeight_nonneg _
  set PP : Fin 2 → K[X] := ![v568754.w255389 f.F, v568754.w255389 f.G] with w717890
  have w795580 : ∀ j, (PP j).natDegree ≤ n + 1 := Fin.forall_fin_two.mpr ⟨hP, hQ⟩
  have hcoe : ∀ j (k : Fin (n + 1 + 1)), (PP j).coeff k = w246706 (j, k) :=
    Fin.forall_fin_two.mpr ⟨fun k => (w639332 k).1.symm, fun k => (w639332 k).2.symm⟩
  have w239979 : ∀ j, w000881 (n + 1) (PP j) v = f.v089970 v j := by
    intro j
    rw [hact, w000881, Finset.sum_range]
    simp only [hcoe]
  obtain ⟨p, hp⟩ : ∃ p, w246706 p ≠ 0 := by
    rcases htop with h | h
    · exact ⟨(0, Fin.last _), by rw [← hcoe]; exact h⟩
    · exact ⟨(1, Fin.last _), by rw [← hcoe]; exact h⟩
  set c₀ := w246706 p
  have hrows : ∀ i, logHeight (row n PP c₀ i) ≤ J := by
    intro i
    refine w338276 w246706 _ fun o => ?_
    rcases o with _ | ⟨k', j, t⟩
    · simp only [row]
      split_ifs
      · exact Or.inr ⟨p, rfl⟩
      · exact Or.inl rfl
    · simp only [row]
      split_ifs with h
      · by_cases hm : (i.2 : ℕ) - t ≤ n + 1
        · exact Or.inr ⟨(j, ⟨(i.2 : ℕ) - t, by omega⟩), hcoe j ⟨_, _⟩⟩
        · exact Or.inl (coeff_eq_zero_of_natDegree_lt ((w795580 j).trans_lt (by omega)))
      · exact Or.inl rfl
  have hcard : Fintype.card (w647678 n) < Fintype.card (w774189 n) := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega
  obtain ⟨c, hc0, hc⟩ := w871586 (row n PP c₀) hcard
  obtain ⟨c', w911698, hc', w363983⟩ := h4 K (w647678 n) (w774189 n) (row n PP c₀) J c w632629 hrows hc0 hc
  have hR : c' none ≠ 0 := w841187 n PP w795580 hcop htop c₀ c' w911698 hc'
  set r : K := -(c₀ * c' none) with hr
  have hr0 : r ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hp hR)
  have w759487 : ∀ k, r * v k ^ (n + (n + 1)) =
      ∑ j, (∑ t : Fin (n + 1), c' (some (k, j, t)) * w282051 n v t) * f.v089970 v j := by
    intro k
    have hk := w672279 n PP w795580 c₀ c' hc' k
    have hk' : ∑ j, w119390 n c' k j * PP j = C r * X ^ v758432 n k := by
      rw [hr, map_neg, neg_mul, eq_neg_iff_add_eq_zero]; exact hk
    have h1 := congrArg (fun A => w000881 (n + (n + 1)) A v) hk'
    simp only [Fin.sum_univ_two, w012096, w591884] at h1
    rw [w211508 n (n + 1) _ _ (w008243 n c' k 0) (w795580 0), w211508 n (n + 1) _ _ (w008243 n c' k 1) (w795580 1),
      w239979, w239979] at h1
    have hX : w000881 (n + (n + 1)) (X ^ v758432 n k) v = v k ^ (n + (n + 1)) := by
      revert k; rw [Fin.forall_fin_two]
      refine ⟨by simp [v758432, w218295], by simp [v758432, w479265]⟩
    have hA : ∀ j, w000881 n (w119390 n c' k j) v = ∑ t : Fin (n + 1), c' (some (k, j, t)) * w282051 n v t := by
      intro j; rw [w000881, Finset.sum_range]; simp only [w030213, w282051]
    rw [Fin.sum_univ_two, ← hA, ← hA, ← hX, h1]
  set g : Fin 2 × (Fin (n + 1) × Fin 2) → w774189 n := fun q => some (q.1, q.2.2, q.2.1)
  set A := (r⁻¹ • c') ∘ g
  set z : Fin (n + 1) × Fin 2 → K := fun q => w282051 n v q.1 * f.v089970 v q.2
  have w990265 : (fun k => ∑ i, A (k, i) * z i) = v ^ (n + (n + 1)) := by
    funext k
    rw [Pi.pow_apply, ← mul_right_inj' hr0, w759487 k]
    simp only [A, z, g, Function.comp, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
    field_simp
  have w745081 := logHeight_linearMap_apply_le A z
  rw [w990265, logHeight_pow, NumberField.totalWeight_eq_finrank] at w745081
  have w318764 : logHeight A ≤ logHeight c' :=
    (logHeight_comp_le g _).trans (logHeight_smul_eq_logHeight c' (inv_ne_zero hr0)).le
  have hz : logHeight z = logHeight (w282051 n v) + logHeight (f.v089970 v) :=
    logHeight_fun_mul_eq (w943561 n w573381) (hnz v w573381)
  have hm := v319936 n w573381
  have w807791 : (Fintype.card (w774189 n) : ℝ) = 4 * n + 5 := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have w617538 : (Nat.card (Fin (n + 1) × Fin 2) : ℝ) = ((n : ℝ) + 1) * 2 := by
    simp
  rw [w807791] at w363983
  rw [w617538, hz] at w745081
  have hN : (((n + (n + 1) : ℕ)) : ℝ) * logHeight v = (n : ℝ) * logHeight v + ((n : ℝ) + 1) * logHeight v := by
    push_cast; ring
  linarith

theorem v645221 (h0 : v568754.v132643) (n : ℕ) (f : w247009 K (n + 1)) (v : Fin 2 → K) (w573381 : v ≠ 0) :
    logHeight (f.v089970 v) ≤ finrank ℚ K * Real.log ((n : ℝ) + 2) + w458449 (n + 1) ![f.F, f.G] +
      ((n : ℝ) + 1) * logHeight v := by
  obtain ⟨-, -, -, -, -, hact, -, -, -⟩ := h0 K (n + 1) f
  have hfv : f.v089970 v = fun j => ∑ k, w029893 (n + 1) ![f.F, f.G] (j, k) * w282051 (n + 1) v k :=
    funext fun j => hact v j
  have w745081 := logHeight_linearMap_apply_le (w029893 (n + 1) ![f.F, f.G]) (w282051 (n + 1) v)
  rw [← hfv, NumberField.totalWeight_eq_finrank] at w745081
  have hm := v319936 (n + 1) w573381
  have hc : (Nat.card (Fin (n + 1 + 1)) : ℝ) = (n : ℝ) + 2 := by simp; ring
  rw [hc] at w745081
  push_cast at hm
  unfold w458449
  linarith

theorem w481962 (h4 : v568754.w790561) (h0 : v568754.v132643) : v568754.v773960 := by
  intro de hde
  obtain ⟨n, rfl⟩ : ∃ n, de = n + 1 := ⟨de - 1, by omega⟩
  refine ⟨(4 * (n : ℝ) + 5) ^ 2 + 4 * n + 5, ?_⟩
  intro K _ _ f v w573381
  have hL := v388482 h4 h0 n f v w573381
  have hU := v645221 h0 n f v w573381
  have w632629 : 0 ≤ w458449 (n + 1) ![f.F, f.G] := logHeight_nonneg _
  have w579870 : (0 : ℝ) ≤ finrank ℚ K := by positivity
  have w240261 : v568754.v115716 f = finrank ℚ K + w458449 (n + 1) ![f.F, f.G] := rfl
  have w239942 : Real.log (((n : ℝ) + 1) * 2) ≤ ((n : ℝ) + 1) * 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have w667311 : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have w143865 : (0 : ℝ) ≤ n := by positivity
  rw [w240261, abs_le]
  push_cast
  constructor
  · nlinarith [mul_nonneg w579870 w143865, mul_nonneg w632629 w143865, mul_nonneg w579870 (mul_nonneg w143865 w143865),
      mul_nonneg w632629 (mul_nonneg w143865 w143865), mul_le_mul_of_nonneg_left w239942 w579870]
  · nlinarith [mul_nonneg w579870 w143865, mul_nonneg w632629 w143865, mul_nonneg w579870 (mul_nonneg w143865 w143865),
      mul_nonneg w632629 (mul_nonneg w143865 w143865), mul_le_mul_of_nonneg_left w667311 w579870]

end Main
end w018216.M
