import P.M89907
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.K
open MvPolynomial Module
open E291425 (w687479)
open w955610 (w001567 Over w874281)
open w955610.D
variable {N : ℕ} {ι κ Ω : Type} [Field Ω] [Algebra w687479 Ω] {E : IntermediateField ℚ w687479}
def w984274 (E : IntermediateField ℚ w687479) (ι : Type) : Subring (MvPolynomial ι w687479) where
  carrier := {A | w878349 E A}
  zero_mem' := fun _ => zero_mem E
  one_mem' := fun m => by classical rw [coeff_one]; split_ifs; exacts [one_mem E, zero_mem E]
  add_mem' := fun h k m => add_mem (h m) (k m)
  neg_mem' := fun h m => neg_mem (h m)
  mul_mem' := fun h k m => by classical rw [coeff_mul]; exact sum_mem fun _ _ => mul_mem (h _) (k _)
theorem w438546 {c : w687479} (h : c ∈ E) : C c ∈ w984274 E ι := fun m => by
  classical rw [coeff_C]; split_ifs; exacts [h, zero_mem E]
theorem w183375 (i : ι) : X i ∈ w984274 E ι := fun m => by
  classical rw [X, coeff_monomial]; split_ifs; exacts [one_mem E, zero_mem E]
theorem w077279 {u : ι → MvPolynomial κ w687479} {q : MvPolynomial ι w687479} (h : w878349 E q) (k : ∀ i, w878349 E (u i)) :
    w878349 E (bind₁ u q) := by
  rw [bind₁, aeval_def, eval₂_eq]
  exact sum_mem (S := w984274 E κ) fun m _ => mul_mem (w438546 (h m)) (prod_mem fun i _ => pow_mem (k i) _)
theorem w019401 {q : MvPolynomial ι w687479} (h : w878349 E q) {a : ι → w687479} (k : ∀ i, a i ∈ E) : eval a q ∈ E := by
  rw [eval_eq]; exact sum_mem fun m _ => mul_mem (h m) (prod_mem fun i _ => pow_mem (k i) _)
theorem w211660 {u : ι → MvPolynomial κ w687479} {δ : ℕ} (h : ∀ i, (u i).totalDegree ≤ δ) (c : w687479) (m : ι →₀ ℕ) :
    (C c * ∏ i ∈ m.support, u i ^ m i).totalDegree ≤ (∑ i ∈ m.support, m i) * δ := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finset.sum_mul]
  exact (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h i)))
theorem w172739 {u : ι → MvPolynomial κ w687479} {δ : ℕ} (h : ∀ i, (u i).totalDegree ≤ δ) (q : MvPolynomial ι w687479) :
    (bind₁ u q).totalDegree ≤ q.totalDegree * δ := by
  rw [bind₁, aeval_def, eval₂_eq]
  exact totalDegree_finsetSum_le fun m hm => (w211660 h _ m).trans (Nat.mul_le_mul_right _ (le_totalDegree hm))
theorem w029846 (u : ι → MvPolynomial κ w687479) (w : MvPolynomial κ w687479) (q : MvPolynomial ι w687479) {t δ : ℕ}
    (hq : q.totalDegree ≤ t) (hu : ∀ i, (u i).totalDegree ≤ δ) (hw : w.totalDegree ≤ δ) : ∃ p : MvPolynomial κ w687479,
    p.totalDegree ≤ t * δ ∧ (∀ E, w878349 E q → (∀ i, w878349 E (u i)) → w878349 E w → w878349 E p) ∧ ∀ (Ω : Type) [Field Ω] [Algebra w687479 Ω]
      (y : κ → Ω), aeval y w ≠ 0 → aeval y p = aeval y w ^ t * aeval (fun i => aeval y (u i) / aeval y w) q := by
  have h : ∀ m ∈ q.support, ∑ i ∈ m.support, m i ≤ t := fun m hm => (le_totalDegree hm).trans hq
  refine ⟨∑ m ∈ q.support, C (q.coeff m) * (∏ i ∈ m.support, u i ^ m i) * w ^ (t - ∑ i ∈ m.support, m i),
    totalDegree_finsetSum_le fun m hm => (totalDegree_mul _ _).trans ((add_le_add (w211660 hu _ m)
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hw))).trans_eq ?_), fun E a b c => sum_mem (S := w984274 E κ)
      fun m _ => mul_mem (mul_mem (w438546 (a m)) (prod_mem fun i _ => pow_mem (b i) _)) (pow_mem c _), fun Ω _ _ y hy => ?_⟩
  · rw [← add_mul, Nat.add_sub_cancel' (h m hm)]
  · rw [aeval_def (p := q), eval₂_eq, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (h m hm)
    simp only [map_mul, map_prod, map_pow, aeval_C, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
      Nat.add_sub_cancel_left, pow_add]
    field_simp
def w117276 (Φ : E291425.v838904 w687479 N) (i : Fin (N + 1)) : w047994 N := bind₁ (v080706 X) (Φ.F i)
theorem w079632 (Φ : E291425.v838904 w687479 N) (i) (a : Fin N → Ω) : aeval a (w117276 Φ i) = Φ.v987712 (v080706 a) i := by
  rw [w117276, aeval_bind₁, show (fun i => aeval a (v080706 (X : Fin N → w047994 N) i)) = v080706 a from
    funext fun i => by cases i using Fin.cases <;> simp [v080706]]
  rfl
theorem w380279 (Φ : E291425.v838904 w687479 N) (i) : (w117276 Φ i).totalDegree ≤ Φ.d :=
  (w172739 (δ := 1) (fun i => by cases i using Fin.cases <;> simp [v080706]) _).trans (by simpa using (Φ.hom i).totalDegree_le)
theorem w005296 {Φ : E291425.v838904 w687479 N} (h : ∀ i, w878349 E (Φ.F i)) (i) : w878349 E (w117276 Φ i) := w077279 (h i) fun i => by
  cases i using Fin.cases
  exacts [one_mem (w984274 E _), w183375 _]
theorem w742253 (Φ : E291425.v838904 w687479 N) (q : w047994 N) {t : ℕ} (hq : q.totalDegree ≤ t) : ∃ p : w047994 N, p.totalDegree ≤ t * Φ.d ∧
    (∀ E, w878349 E q → (∀ i, w878349 E (Φ.F i)) → w878349 E p) ∧ ∀ (Ω : Type) [Field Ω] [Algebra w687479 Ω] (y : Fin N → Ω), den Φ y ≠ 0 →
      aeval y p = den Φ y ^ t * aeval (v089970 Φ y) q := by
  obtain ⟨p, a, b, c⟩ := w029846 (fun l => w117276 Φ l.succ) (w117276 Φ 0) q hq (fun _ => w380279 _ _) (w380279 _ _)
  simp only [w079632] at c
  exact ⟨p, a, fun E h k => b E h (fun _ => w005296 k _) (w005296 k _), c⟩
theorem w081416 {d : ℕ} {A B : w047994 N} (a : A.totalDegree ≤ d) (b : B.totalDegree ≤ d) (e e' : Fin N → ι) :
    (rename e A * rename e' B).totalDegree ≤ 2 * d :=
  (totalDegree_mul _ _).trans (by have := totalDegree_rename_le e A; have := totalDegree_rename_le e' B; omega)
theorem w379687 {Φ Φ' : E291425.v838904 w687479 N} (h : Φ'.d = Φ.d) (q : w260135 N) : ∃ p : w260135 N, p.totalDegree ≤ q.totalDegree * (2 * Φ.d) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra w687479 Ω] (x y : Fin N → Ω), den Φ x ≠ 0 → den Φ' y ≠ 0 →
      (aeval (Sum.elim x y) p = 0 ↔ aeval (Sum.elim (v089970 Φ x) (v089970 Φ' y)) q = 0) := by
  have d := fun i j => w081416 (w380279 Φ i) ((w380279 Φ' j).trans h.le) Sum.inl Sum.inr
  obtain ⟨p, a, -, c⟩ := w029846 (Sum.elim (fun l => rename Sum.inl (w117276 Φ l.succ) * rename Sum.inr (w117276 Φ' 0))
    fun l => rename Sum.inl (w117276 Φ 0) * rename Sum.inr (w117276 Φ' l.succ)) _ q le_rfl (by rintro (l | l) <;> exact d _ _) (d 0 0)
  refine ⟨p, a, fun Ω _ _ x y hx hy => ?_⟩
  have e : ∀ i j, aeval (Sum.elim x y) (rename Sum.inl (w117276 Φ i) * rename Sum.inr (w117276 Φ' j) : w260135 N) =
      Φ.v987712 (v080706 x) i * Φ'.v987712 (v080706 y) j := fun i j => by simp [aeval_rename, w079632]
  have h0 := (e 0 0).trans_ne (mul_ne_zero hx hy)
  rw [c Ω _ h0, mul_eq_zero, or_iff_right (pow_ne_zero _ h0)]
  refine Eq.congr_left (congrArg (aeval · q) (funext ?_))
  rintro (l | l)
  · rw [Sum.elim_inl, e, e]; exact mul_div_mul_right _ _ hy
  · rw [Sum.elim_inr, e, e]; exact mul_div_mul_left _ _ hx
theorem w684199 {Φ : E291425.v838904 w687479 N} (g : E291425.v838904 w687479 N) {a : Fin N → Ω} (h : den Φ a ≠ 0) :
    den (Φ.v115946 g) a = den Φ a ^ g.d * den g (v089970 Φ a) ∧ v089970 (Φ.v115946 g) a = v089970 g (v089970 Φ a) := by
  have e : Φ.v987712 (v080706 a) = den Φ a • v080706 (v089970 Φ a) := funext fun i => by
    cases i using Fin.cases
    · exact (mul_one _).symm
    · exact (mul_div_cancel₀ _ h).symm
  have k : ∀ i, (Φ.v115946 g).v987712 (v080706 a) i = den Φ a ^ g.d * g.v987712 (v080706 (v089970 Φ a)) i := fun i =>
    (Φ.w506261 _ _).trans (by rw [e]; exact congrFun (g.v501751 _ _) i)
  exact ⟨k 0, funext fun l => by rw [v089970, den, k, k]; exact mul_div_mul_left _ _ (pow_ne_zero _ h)⟩
variable {f : ℕ → E291425.v838904 w687479 N} {j n : ℕ}
def v858917 (f : ℕ → E291425.v838904 w687479 N) (j n : ℕ) : E291425.v838904 w687479 N := Nat.rec (.v122109 _ _) (fun n Φ => Φ.v115946 (f (j + n))) n
theorem w385684 (a : Fin N → Ω) (i n : ℕ) : w059429 f j a (i + n) = w059429 f (j + i) (w059429 f j a i) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg₂ v089970 (congrArg f (add_assoc j i n).symm) ih
theorem v364617.le {a : Fin N → Ω} (h : v364617 f j n a) {i : ℕ} (k : i ≤ n) : v364617 f j i a := fun t ht => h t (ht.trans_le k)
theorem v364617.shift {a : Fin N → Ω} (h : v364617 f j n a) {i t : ℕ} (k : i + t ≤ n) : v364617 f (j + i) t (w059429 f j a i) := fun s hs => by
  rw [← w385684, add_assoc]; exact h _ (by omega)
theorem v364617.v858917 {a : Fin N → Ω} (h : v364617 f j n a) : den (v858917 f j n) a ≠ 0 ∧ v089970 (v858917 f j n) a = w059429 f j a n := by
  induction n with
  | zero => simp [K.v858917, den, v089970, w059429, E291425.v838904.v122109, E291425.v838904.v987712, v080706, funext_iff]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (h.le n.le_succ)
    obtain ⟨w456038, w475049⟩ := w684199 (f (j + n)) h1
    rw [h2] at w456038 w475049
    exact ⟨w456038.trans_ne (mul_ne_zero (pow_ne_zero _ h1) (h n n.lt_succ_self)), w475049⟩
def w614456 (f : ℕ → E291425.v838904 w687479 N) (j n : ℕ) : w047994 N := ∏ i ∈ Finset.range n, w117276 (v858917 f j (i + 1)) 0
theorem w864893 {a : Fin N → Ω} : v364617 f j n a ↔ aeval a (w614456 f j n) ≠ 0 := by
  simp only [w614456, map_prod, Finset.prod_ne_zero_iff, Finset.mem_range, w079632]
  refine ⟨fun h i hi => (h.le hi).v858917.1, fun h i => ?_⟩
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := v364617.v858917 (n := i) fun t ht => ih t ht (ht.trans hi)
    have := (w684199 (f (j + i)) h1).1.symm.trans_ne (h i hi)
    rw [h2] at this
    exact right_ne_zero_of_mul this
theorem w891836 (h : ∀ i < n, ∀ l, w878349 E ((f (j + i)).F l)) : ∀ l, w878349 E ((v858917 f j n).F l) := by
  induction n with
  | zero => exact w183375
  | succ n ih => exact fun l => w077279 (h n n.lt_succ_self l) (ih fun i hi => h i (by omega))
theorem w869829 (h : ∀ i < n, ∀ l, w878349 E ((f (j + i)).F l)) : w878349 E (w614456 f j n) := prod_mem (S := w984274 E _) fun i hi =>
  w005296 (w891836 fun t ht => h t (by have := Finset.mem_range.1 hi; omega)) 0
theorem w998315 {f' : ℕ → E291425.v838904 w687479 N} (h : ∀ i < n, (f' (j + i)).d = (f (j + i)).d) : (v858917 f' j n).d = (v858917 f j n).d := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg₂ (· * ·) (ih fun i hi => h i (by omega)) (h n n.lt_succ_self)
structure w224615 (f : ℕ → E291425.v838904 w687479 N) (L W : ℕ) (U : ℝ) : Prop where
  two : 2 ≤ W
  one : 1 ≤ U
  nn : ∀ a : Fin N → w687479, 0 ≤ v679732 a
  deg : ∀ j < L, W ≤ (f j).d ∧ (f j).d ≤ W ^ 2
  cr : ∀ j < L, ∀ a, den (f j) a ≠ 0 → W * v679732 a ≤ v679732 (v089970 (f j) a) + U
namespace w224615
variable {L W : ℕ} {U : ℝ} (s : w224615 f L W U) {a : Fin N → w687479}
include s
theorem w624794 (h : j + n ≤ L) : W ^ n ≤ (v858917 f j n).d ∧ (v858917 f j n).d ≤ W ^ (2 * n) := by
  induction n with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    obtain ⟨c, d⟩ := s.deg (j + n) (by omega)
    exact ⟨Nat.mul_le_mul a c, (Nat.mul_le_mul b d).trans_eq (by ring)⟩
theorem w968514 (h : j + n ≤ L) : (w614456 f j n).totalDegree ≤ W ^ (3 * n) := by
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ (W ^ (2 * n)) fun i hi => ?_).trans ?_)
  · have := Finset.mem_range.1 hi
    exact (w380279 _ _).trans ((s.w624794 (by omega)).2.trans (Nat.pow_le_pow_right (by have := s.two; omega) (by omega)))
  · rw [Finset.card_range, smul_eq_mul, show 3 * n = n + 2 * n by ring, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.lt_pow_self s.two).le
theorem w807418 (t : ℕ) {V : ℝ} (h : j + (n + t) ≤ L) (k : v364617 f j (n + t) a) (e : v679732 (w059429 f j a (n + t)) ≤ W ^ t * V + U) :
    v679732 (w059429 f j a n) ≤ V + U := by
  induction t with
  | zero => simpa using e
  | succ t ih =>
    have w : (2 : ℝ) ≤ W := by exact_mod_cast s.two
    refine ih (by omega) (k.le (by omega)) (le_of_mul_le_mul_left ((s.cr _ (by omega) _ (k (n + t) (by omega))).trans
      ((add_le_add e le_rfl).trans ?_)) (by linarith))
    rw [pow_succ]; nlinarith [s.one]
theorem w426179 {V : ℝ} (v : 0 ≤ V) (h : j + n ≤ L) (k : v364617 f j n a) (e : v679732 (w059429 f j a n) ≤ V + U) {i : ℕ} (hi : i ≤ n) :
    v679732 (w059429 f j a i) ≤ V + U := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
  exact s.w807418 t h k (e.trans (add_le_add (le_mul_of_one_le_left v
    (one_le_pow₀ (by exact_mod_cast one_le_two.trans s.two))) le_rfl))
theorem w942729 (h : j + n ≤ L) (k : v364617 f j n a) (e : v679732 (w059429 f j a n) ≤ U + U) : w943200 (v858917 f j n) (U + U) a :=
  ⟨k.v858917.1, s.w426179 (zero_le_one.trans s.one) h k e n.zero_le, k.v858917.2 ▸ e⟩
theorem v401834 (h : j + n ≤ L) (k : v364617 f j n a) : w193074 (v858917 f j n) U a :=
  ⟨k.v858917.1, k.v858917.2 ▸ s.w426179 (s.nn _) h k (by linarith [s.one]) n.zero_le⟩
end w224615

end w901613.K
