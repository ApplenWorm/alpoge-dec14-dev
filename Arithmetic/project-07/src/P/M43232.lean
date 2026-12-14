module
public import P.M41089

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial w439130.V w439130.V.w618655 w351061

namespace w028040

section Span
variable {F : Type} [Field F]

def w404837 {ι : Type} [Fintype ι] (x : ι → F) (N : ℕ) (u : F) : Prop :=
  ∃ n : ι → ℤ, (∀ k, |n k| ≤ N) ∧ u = ∑ k, (n k : F) * x k

namespace w404837
variable {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → F} {z : κ → F}

theorem v665726 (N : ℕ) : w404837 x N 0 := ⟨0, fun k => by simp, by simp⟩

theorem mono {N M : ℕ} {u : F} (h : w404837 x N u) (hNM : N ≤ M) : w404837 x M u := by
  obtain ⟨n, hn, rfl⟩ := h
  exact ⟨n, fun k => (hn k).trans (by exact_mod_cast hNM), rfl⟩

theorem v493246 [DecidableEq ι] (k : ι) : w404837 x 1 (x k) :=
  ⟨Pi.single k 1, fun l => by by_cases h : l = k <;> simp [h], by simp [Pi.single_apply]⟩

theorem add {N M : ℕ} {u v : F} (hu : w404837 x N u) (w573381 : w404837 x M v) : w404837 x (N + M) (u + v) := by
  obtain ⟨n, hn, rfl⟩ := hu
  obtain ⟨n', hn', rfl⟩ := w573381
  refine ⟨n + n', fun k => ?_, ?_⟩
  · simp only [Pi.add_apply]; push_cast
    exact (abs_add_le _ _).trans (add_le_add (hn k) (hn' k))
  · simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem v480196 {N : ℕ} {u : F} (hu : w404837 x N u) : w404837 x N (-u) := by
  obtain ⟨n, hn, rfl⟩ := hu
  exact ⟨-n, fun k => by simpa using hn k, by simp [Finset.sum_neg_distrib]⟩

theorem v121055 {N M : ℕ} {u v : F} (hu : w404837 x N u) (w573381 : w404837 x M v) : w404837 x (N + M) (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add w573381.v480196

theorem v298397 {N : ℕ} {u : F} (hu : w404837 x N u) (c : ℤ) : w404837 x (c.natAbs * N) ((c : F) * u) := by
  obtain ⟨n, hn, rfl⟩ := hu
  refine ⟨fun k => c * n k, fun k => ?_, ?_⟩
  · rw [abs_mul]; push_cast
    exact mul_le_mul (by simp) (hn k) (abs_nonneg _) (by positivity)
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring

theorem v246168 {N : ℕ} {u : F} (hu : w404837 x N u) (c : ℕ) : w404837 x (c * N) ((c : F) * u) := by
  simpa using hu.v298397 (c : ℤ)

theorem v078602 {α : Type} (s : Finset α) (u : α → F) {N : ℕ} (h : ∀ a ∈ s, w404837 x N (u a)) :
    w404837 x (s.card * N) (∑ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v665726 (x := x) 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, add_mul, one_mul, add_comm _ N]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem mul {N M : ℕ} {u v : F} (hu : w404837 x N u) (w573381 : w404837 z M v) :
    w404837 (fun p : ι × κ => x p.1 * z p.2) (N * M) (u * v) := by
  obtain ⟨n, hn, rfl⟩ := hu
  obtain ⟨n', hn', rfl⟩ := w573381
  refine ⟨fun p => n p.1 * n' p.2, fun p => ?_, ?_⟩
  · rw [abs_mul]; push_cast
    exact mul_le_mul (hn _) (hn' _) (abs_nonneg _) (by positivity)
  · rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    push_cast; ring

end w404837
end Span

section w475431
variable {F : Type} [Field F] [NumberField F]
open Height

private lemma w707436 {ι : Type} [Finite ι] (L : ι → F) (hL : ∀ i, L i = 0 ∨ L i = 1 ∨ L i = -1) :
    logHeight L ≤ 0 := by
  classical
  let f : ι → Fin 3 := fun i => if L i = 0 then 0 else if L i = 1 then 1 else 2
  have hf : L = ![(0 : F), 1, -1] ∘ f := by
    ext i
    have h1 : (-1 : F) ≠ 1 := by norm_num
    have h0 : (-1 : F) ≠ 0 := by norm_num
    rcases hL i with h | h | h <;> simp [f, h, h1, h0]
  have h3 : logHeight ![(0 : F), 1, -1] = 0 := by
    rw [logHeight_cons_zero, ← logHeight₁_div_eq_logHeight]
    simp [logHeight₁_neg, logHeight₁_one]
  rw [hf]; exact (logHeight_comp_le f _).trans h3.le

omit [NumberField F] in
private lemma w729261 (N k : ℕ) (hk : k ≤ N) (s : F) :
    ∑ r : Fin N, (if (r : ℕ) < k then s else 0) = k * s := by
  rw [Fin.sum_univ_eq_sum_range (fun r => if r < k then s else 0), ← Finset.sum_filter]
  have : (Finset.range N).filter (· < k) = Finset.range k := by
    ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this]; simp

private lemma w943578 {ι : Type} [Fintype ι] (n : ι → ℤ) (N : ℕ) (hn : ∀ i, |n i| ≤ N) :
    logHeight (fun i => (n i : F)) ≤ totalWeight F * Real.log N := by
  let L : ι × Fin N → F := fun p => if (p.2 : ℕ) < (n p.1).natAbs then ((n p.1).sign : F) else 0
  have hrep : (fun i => (n i : F)) = fun i => ∑ r, L (i, r) * (fun _ : Fin N => (1 : F)) r := by
    ext i
    simp only [mul_one, L]
    rw [w729261 N _ (by have := hn i; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this)]
    conv_lhs => rw [← Int.sign_mul_natAbs (n i)]
    push_cast; rw [Int.abs_eq_natAbs, Int.cast_natCast, mul_comm]
  rw [hrep]
  refine (logHeight_linearMap_apply_le L _).trans ?_
  have hL : logHeight L ≤ 0 := w707436 L fun p => by
    simp only [L]
    split_ifs
    · rcases Int.sign_trichotomy (n p.1) with h | h | h <;> simp [h]
    · simp
  have h1 : logHeight (fun _ : Fin N => (1 : F)) = 0 :=
    show logHeight (1 : Fin N → F) = 0 from logHeight_one
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  linarith

theorem w210227 {ι ι' : Type} [Fintype ι] [Fintype ι'] (x : ι → F) (y : ι' → F) (N : ℕ)
    (h : ∀ j, w404837 x N (y j)) :
    logHeight y ≤ totalWeight F * (Real.log (Fintype.card ι) + Real.log N) + logHeight x := by
  choose n hn hy using h
  have hrep : y = fun j => ∑ k, (fun p : ι' × ι => (n p.1 p.2 : F)) (j, k) * x k := funext hy
  rw [hrep]
  refine (logHeight_linearMap_apply_le (fun p : ι' × ι => (n p.1 p.2 : F)) x).trans ?_
  have := w943578 (F := F) (fun p : ι' × ι => n p.1 p.2) N fun p => hn p.1 p.2
  rw [Nat.card_eq_fintype_card]
  nlinarith
end w475431

section Poly
variable {F : Type} [Field F]

def w076559 (A : F[X][X]) : F[X][X] := A.sum fun i a => monomial i (derivative a)

theorem w308303 (A : F[X][X]) (i : ℕ) : (w076559 A).coeff i = derivative (A.coeff i) := by
  classical
  simp only [w076559, Polynomial.sum_def, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (fun hi => by simp [Polynomial.notMem_support_iff.mp hi])]
  simp

theorem w122895 (A B : F[X][X]) : w076559 (A + B) = w076559 A + w076559 B := by
  ext1 i; simp [w308303]

theorem w694040 {A : F[X][X]} {a b : ℕ} (h : w027929 A a) (hab : a ≤ b) : w027929 A b :=
  ⟨h.1.trans hab, fun i => (h.2 i).trans hab⟩

theorem w093034 {A B : F[X][X]} {a b : ℕ} (hA : w027929 A a) (hB : w027929 B b) :
    w027929 (A * B) (a + b) := by
  refine ⟨natDegree_mul_le.trans (add_le_add hA.1 hB.1), fun k => ?_⟩
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun p _ =>
    natDegree_mul_le.trans (add_le_add (hA.2 _) (hB.2 _))

theorem w497831 {A B : F[X][X]} {a : ℕ} (hA : w027929 A a) (hB : w027929 B a) : w027929 (A + B) a :=
  ⟨(natDegree_add_le _ _).trans (max_le hA.1 hB.1), fun k => by
    rw [coeff_add]; exact (natDegree_add_le _ _).trans (max_le (hA.2 k) (hB.2 k))⟩

theorem w240579 {A : F[X][X]} {a : ℕ} (hA : w027929 A a) : w027929 (-A) a :=
  ⟨by rw [natDegree_neg]; exact hA.1, fun k => by rw [coeff_neg, natDegree_neg]; exact hA.2 k⟩

theorem w375450 {A B : F[X][X]} {a : ℕ} (hA : w027929 A a) (hB : w027929 B a) : w027929 (A - B) a := by
  rw [sub_eq_add_neg]; exact w497831 hA (w240579 hB)

theorem w007160 {p : F[X]} {a : ℕ} (hp : p.natDegree ≤ a) : w027929 (C p) a :=
  ⟨by simp, fun k => by rw [coeff_C]; split_ifs <;> simp [hp]⟩

theorem w512515 {A : F[X][X]} {a : ℕ} (hA : w027929 A a) : w027929 (w076559 A) a := by
  refine ⟨?_, fun k => by rw [w308303]; exact natDegree_derivative_le _ |>.trans (by have := hA.2 k; omega)⟩
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [w308303, coeff_eq_zero_of_natDegree_lt (hA.1.trans_lt hi)]; simp

theorem w102493 {A : F[X][X]} {a : ℕ} (hA : w027929 A a) : w027929 (derivative A) a := by
  refine ⟨natDegree_derivative_le _ |>.trans (by have := hA.1; omega), fun k => ?_⟩
  rw [coeff_derivative]
  exact natDegree_mul_le.trans (by
    have := hA.2 (k + 1); have h2 : ((↑k : F[X]) + 1).natDegree = 0 := by
      rw [show ((↑k : F[X]) + 1) = C ((k : F) + 1) by simp]; exact natDegree_C _
    omega)
end Poly

section w348821
variable {F : Type} [Field F] {ι κ : Type} [Fintype ι] [Fintype κ]

def w348821 (x : ι → F) (N : ℕ) (A : F[X][X]) : Prop := ∀ i j, w404837 x N ((A.coeff i).coeff j)

namespace w348821
variable {x : ι → F} {z : κ → F}

theorem mono {N M : ℕ} {A : F[X][X]} (h : w348821 x N A) (hNM : N ≤ M) : w348821 x M A :=
  fun i j => (h i j).mono hNM

theorem add {N M : ℕ} {A B : F[X][X]} (hA : w348821 x N A) (hB : w348821 x M B) :
    w348821 x (N + M) (A + B) := fun i j => by simpa using (hA i j).add (hB i j)

theorem v121055 {N M : ℕ} {A B : F[X][X]} (hA : w348821 x N A) (hB : w348821 x M B) :
    w348821 x (N + M) (A - B) := fun i j => by simpa using (hA i j).v121055 (hB i j)

theorem v246168 {N : ℕ} {A : F[X][X]} (hA : w348821 x N A) (c : ℕ) : w348821 x (c * N) ((c : F[X][X]) * A) :=
  fun i j => by
    rw [show (c : F[X][X]) = C (C (c : F)) by simp, coeff_C_mul, coeff_C_mul]
    exact (hA i j).v246168 c

theorem w076559 {N a : ℕ} {A : F[X][X]} (hA : w348821 x N A) (hd : w027929 A a) :
    w348821 x (a * N) (w076559 A) := fun i j => by
  rw [w308303, coeff_derivative]
  by_cases hj : j + 1 ≤ a
  · rw [show (A.coeff i).coeff (j + 1) * ((j : F) + 1) = ((j + 1 : ℕ) : F) * (A.coeff i).coeff (j + 1) by
      push_cast; ring]
    exact ((hA i (j + 1)).v246168 (j + 1)).mono (Nat.mul_le_mul_right _ hj)
  · rw [coeff_eq_zero_of_natDegree_lt (by have := hd.2 i; omega), zero_mul]; exact w404837.v665726 _

theorem v367928 {N a : ℕ} {A : F[X][X]} (hA : w348821 x N A) (hd : w027929 A a) :
    w348821 x (a * N) (derivative A) := fun i j => by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ a
  · rw [show ((↑i : F[X]) + 1) = C ((i + 1 : ℕ) : F) by simp, coeff_mul_C, mul_comm ((A.coeff (i + 1)).coeff j)]
    exact ((hA (i + 1) j).v246168 (i + 1)).mono (Nat.mul_le_mul_right _ hi)
  · rw [coeff_eq_zero_of_natDegree_lt (p := A) (by have := hd.1; omega)]; simpa using w404837.v665726 _

theorem mul {N M a b : ℕ} {A B : F[X][X]} (hA : w348821 x N A) (hB : w348821 z M B) (ha : w027929 A a)
    (hb : w027929 B b) :
    w348821 (fun p : ι × κ => x p.1 * z p.2) ((a + b + 1) * ((a + b + 1) * (N * M))) (A * B) := fun k l => by
  have hAB := w093034 ha hb
  by_cases hk : k ≤ a + b
  · by_cases hl : l ≤ a + b
    · rw [coeff_mul, finsetSum_coeff]
      refine (w404837.v078602 _ _ fun p _ => ?_).mono (Nat.mul_le_mul (by simp; omega) le_rfl)
      rw [coeff_mul]
      exact (w404837.v078602 _ _ fun q _ => (hA _ _).mul (hB _ _)).mono (Nat.mul_le_mul (by simp; omega) le_rfl)
    · rw [coeff_eq_zero_of_natDegree_lt (by have := hAB.2 k; omega)]; exact w404837.v665726 _
  · rw [coeff_eq_zero_of_natDegree_lt (p := A * B) (by have := hAB.1; omega)]; simpa using w404837.v665726 _
end w348821
end w348821

section Family
variable {F : Type} [Field F]

def w520262 {r : ℕ} (Ps : Fin r → F[X][X]) (s : ℕ) : Option (Fin r × Fin (s + 1) × Fin (s + 1)) → F
  | none => 1
  | some p => ((Ps p.1).coeff p.2.1).coeff p.2.2

theorem w395975 {r : ℕ} (Ps : Fin r → F[X][X]) {s : ℕ} (hs : ∀ k, w027929 (Ps k) s) (k : Fin r) :
    w348821 (w520262 Ps s) 1 (Ps k) := fun i j => by
  classical
  by_cases hi : i ≤ s
  · by_cases hj : j ≤ s
    · exact w404837.v493246 (x := w520262 Ps s) (some (k, ⟨i, by omega⟩, ⟨j, by omega⟩))
    · rw [coeff_eq_zero_of_natDegree_lt (by have := (hs k).2 i; omega)]; exact w404837.v665726 _
  · rw [coeff_eq_zero_of_natDegree_lt (p := Ps k) (by have := (hs k).1; omega)]; simpa using w404837.v665726 _

theorem w271871 (m : ℕ) : w027929 (m : F[X][X]) 0 := by
  rw [show (m : F[X][X]) = C (m : F[X]) by simp]
  exact w007160 (by simp)

end Family

section w075803
variable {F : Type} [Field F] [NumberField F]
open Height

theorem w636317 {ι : Type} [Fintype ι] (v : ι → F) :
    logHeight (fun o : Option ι => o.elim 1 v) ≤ ∑ i, logHeight₁ (v i) := by
  classical
  let y : (ι → Fin 2) → F := fun S => ∏ i, ![1, v i] (S i)
  let f : Option ι → ι → Fin 2 := fun o => o.elim (fun _ => 0) fun i j => if j = i then 1 else 0
  have hyf : (fun o : Option ι => o.elim 1 v) = y ∘ f := by
    ext o
    cases o with
    | none => simp [y, f]
    | some i =>
      simp only [Option.elim_some, Function.comp_apply, y, f]
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
      simp
  have hy : logHeight y = ∑ i, logHeight ![1, v i] :=
    logHeight_fun_prod_eq (x := fun i => ![1, v i]) fun i h => by simpa using congrFun h 0
  rw [hyf]
  refine (logHeight_comp_le f y).trans (le_of_eq ?_)
  rw [hy]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [logHeight_swap, ← logHeight₁_eq_logHeight]

theorem w726529 : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
  exact_mod_cast NumberField.totalWeight_eq_finrank F

theorem w531337 {r : ℕ} (Ps : Fin r → F[X][X]) (s : ℕ) {h : ℝ}
    (hh : ∀ k i j, ht ((Ps k).coeff i |>.coeff j) ≤ h) :
    logHeight (w520262 Ps s) / finrank ℚ F ≤ r * (s + 1) ^ 2 * h := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have e : w520262 Ps s = fun o => o.elim 1 fun p => ((Ps p.1).coeff p.2.1).coeff p.2.2 := by
    ext o; cases o <;> rfl
  rw [e, div_le_iff₀ hF]
  refine (w636317 _).trans ?_
  have : ∀ p : Fin r × Fin (s + 1) × Fin (s + 1), logHeight₁ (((Ps p.1).coeff p.2.1).coeff p.2.2) ≤
      h * finrank ℚ F := fun p => by
    have := hh p.1 p.2.1 p.2.2
    unfold ht at this
    rwa [div_le_iff₀ hF] at this
  refine (Finset.sum_le_sum fun p _ => this p).trans (le_of_eq ?_)
  simp [Finset.sum_const, Fintype.card_prod]; ring

theorem w157451 {ι : Type} [Fintype ι] {x : ι → F} {N : ℕ} (hN : 1 ≤ N) {k : ι} (hk : x k = 1) {u : F}
    (hu : w404837 x N u) :
    ht u ≤ Real.log (Fintype.card ι) + Real.log N + logHeight x / finrank ℚ F := by
  classical
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h1 : w404837 x N 1 := by rw [← hk]; exact (w404837.v493246 k).mono hN
  have := w210227 x ![u, 1] N fun j => by
    fin_cases j
    · exact hu
    · exact h1
  rw [w726529] at this
  unfold ht
  rw [logHeight₁_eq_logHeight, div_le_iff₀ hF, add_mul, div_mul_cancel₀ _ hF.ne']
  linarith
end w075803


end w028040

end w387988.w897473
