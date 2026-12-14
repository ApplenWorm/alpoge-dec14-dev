import P.M12641
import P.M96421
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace w901613.w546555
open MvPolynomial Module
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (w687479 w704041 w042895)
open w955610 (v818239 v896959 w874281 Over)
open w901613.w885523 (w231743 w366016)
noncomputable section
variable {ι ι' τ τ' : Type}

section
variable [Fintype ι] [Fintype ι'] {D : ℕ → ℕ} {w : ℕ → ℝ}
def w527224 (D : ℕ → ℕ) (w : ℕ → ℝ) (x : ι → Q) : Prop := ∃ c : ℕ, ∀ᶠ n in w769829, v818239 (v821038 n x) ≤ c * (D n : ℝ) ^ c * w n
def v010796 (D : ℕ → ℕ) (w : ℕ → ℝ) : Prop := ∀ᶠ n in w769829, 1 ≤ D n ∧ 1 ≤ w n
theorem w129098 {D w : ℝ} (h : 1 ≤ D) (h' : 0 ≤ w) (a b : ℕ) :
    a * D ^ a * w + b * D ^ b * w ≤ (a + b : ℕ) * D ^ (a + b) * w := by
  rw [Nat.cast_add, add_mul, add_mul]
  gcongr <;> omega
theorem w235887 {a : Q} : w231710 D w a ↔ w527224 D w ![1, a] := exists_congr fun _ => eventually_congr
  ((w157055 (K := w687479)).mono fun n h => by rw [show v821038 n ![1, a] = ![1, w460362 a n] by ext i; fin_cases i; exacts [h, rfl]])
theorem w527224.v091140 (p : v010796 D w) {x : ι → Q} {z : ι' → Q} (h : w527224 D w x) {g : Q} (w586492 : g ≠ 0)
    (v : ∀ O : ValuationSubring Q, Over w687479 O → ∀ i, O.valuation (g * z i) ≤ w874281 O x) : w527224 D w z := by
  rcases eq_or_ne z 0 with rfl | z0
  · exact ⟨0, .of_forall fun n => (w955610.w980487 (w460362 0 n)).trans_le (by simp)⟩
  obtain ⟨c, h⟩ := h
  obtain ⟨C, e⟩ := v081207.w634901 z x z0 1 1 w586492 fun O o => by
    rw [pow_one, pow_one, ← w955610.w816080.w698969]
    exact Finset.sup_le fun i _ => v O o i
  obtain ⟨b, hb⟩ := exists_nat_ge C
  refine ⟨c + b, ?_⟩
  filter_upwards [h, e, p] with n h e p
  have d1 : (1 : ℝ) ≤ D n := Nat.one_le_cast.2 p.1
  have := w129098 d1 (zero_le_one.trans p.2) c b
  have : (b : ℝ) * 1 * 1 ≤ b * D n ^ b * w n := by gcongr; exacts [one_le_pow₀ d1, p.2]
  rw [Nat.cast_one, one_mul, one_mul] at e
  exact le_trans e (by change v818239 (v821038 n x) + C ≤ _; linarith)
theorem w527224.mul (p : v010796 D w) {x : ι → Q} {y : ι' → Q} (h : w527224 D w x) (h' : w527224 D w y) (x0 : x ≠ 0) (w253539 : y ≠ 0) :
    w527224 D w fun i : ι × ι' => x i.1 * y i.2 := by
  obtain ⟨a, h⟩ := h
  obtain ⟨b, h'⟩ := h'
  refine ⟨a + b, ?_⟩
  filter_upwards [h, h', p, w937067 x0, w937067 w253539, eventually_all.2 fun i : ι × ι' => w256264 (x i.1) (y i.2)] with n h h' p u v e
  exact ((congrArg v818239 (_root_.funext e)).trans (w955610.w839882 u v)).trans_le
    ((add_le_add h h').trans (w129098 (Nat.one_le_cast.2 p.1) (zero_le_one.trans p.2) a b))
theorem w198960 (O : ValuationSubring Q) {x : ι → Q} {a : Q} (h : ∃ i, x i = a) : O.valuation a ≤ w874281 O x :=
  h.elim fun i e => e ▸ Finset.le_sup (f := fun i => O.valuation (x i)) (Finset.mem_univ i)
theorem w527224.v964276 (p : v010796 D w) {x : ι → Q} (h : w527224 D w x) (i j : ι) : w231710 D w (x i / x j) := by
  rcases eq_or_ne (x j) 0 with e | e
  · exact w235887.2 (w527224.v091140 p (x := fun _ : Unit => 1) ⟨0, .of_forall fun n => (w955610.w980487 (w460362 1 n)).trans_le (by simp)⟩
      one_ne_zero fun O _ l => by fin_cases l <;> simp [e, w874281])
  · exact w235887.2 (h.v091140 p e fun O _ l => by
      fin_cases l
      exacts [w198960 O ⟨j, (mul_one _).symm⟩, w198960 O ⟨i, (mul_div_cancel₀ _ e).symm⟩])
theorem w739677 (p : v010796 D w) (s : Finset Q) (h : ∀ a ∈ s, w231710 D w a) : ∃ (ι : Type) (_ : Fintype ι) (x : ι → Q),
    w527224 D w x ∧ (∃ i, x i = 1) ∧ ∀ a ∈ s, ∃ i, x i = a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Unit, inferInstance, fun _ => 1, ⟨0, .of_forall fun n => (w955610.w980487 (w460362 1 n)).trans_le (by simp)⟩,
      ⟨(), rfl⟩, by simp⟩
  | insert a s _ ih =>
    obtain ⟨ι, _, x, a1, ⟨i, a2⟩, a3⟩ := ih fun b e => h b (Finset.mem_insert_of_mem e)
    exact ⟨_, inferInstance, _, a1.mul p (w235887.1 (h a (Finset.mem_insert_self _ _)))
      (Function.ne_iff.2 ⟨i, a2.trans_ne one_ne_zero⟩) (Function.ne_iff.2 ⟨0, one_ne_zero⟩), ⟨(i, 0), by simp [a2]⟩,
      Finset.forall_mem_insert _ _ _ |>.2 ⟨⟨(i, 1), by simp [a2]⟩, fun b e => (a3 b e).elim fun l q => ⟨(l, 0), by simp [q]⟩⟩⟩
theorem w503849 (p : v010796 D w) {a : Q} : a ∈ v229546 D w ↔ w231710 D w a := by
  refine ⟨fun h => ?_, fun h => Subfield.subset_closure h⟩
  have n0 : ∀ a : Q, ![1, a] ≠ 0 := fun a => Function.ne_iff.2 ⟨0, one_ne_zero⟩
  induction h using Subfield.closure_induction with
  | mem _ h => exact h
  | one => simpa using (w527224.v964276 p (x := fun _ : Unit => 1) ⟨0, .of_forall fun n =>
      (w955610.w980487 (w460362 1 n)).trans_le (by simp)⟩ () ())
  | add a b _ _ h h' => exact w235887.2 (((w235887.1 h).mul p (w235887.1 h') (n0 _) (n0 _)).v091140 p one_ne_zero fun O _ l => by
      fin_cases l
      exacts [w198960 O ⟨(0, 0), rfl⟩, (congrArg _ (one_mul _)).trans_le
        (O.valuation.map_add_le (w198960 O ⟨(1, 0), mul_one _⟩) (w198960 O ⟨(0, 1), one_mul _⟩))])
  | neg a _ h => exact w235887.2 ((w235887.1 h).v091140 p one_ne_zero fun O _ l => by
      fin_cases l
      exacts [w198960 O ⟨0, (one_mul _).symm⟩, ((congrArg _ (one_mul _)).trans (O.valuation.map_neg a)).trans_le
        (w198960 O ⟨1, rfl⟩)])
  | inv a _ h => simpa using (w235887.1 h).v964276 p 0 1
  | mul a b _ _ h h' => simpa using ((w235887.1 h).mul p (w235887.1 h') (n0 _) (n0 _)).v964276 p (1, 1) (0, 0)
theorem w254221 (p : v010796 D w) {z : ι → Q} (h : ∀ i, z i ∈ v229546 D w) : w527224 D w z := by
  classical
  obtain ⟨_, _, x, a1, -, a3⟩ := w739677 p (Finset.univ.image z) (Finset.forall_mem_image.2 fun i _ => (w503849 p).1 (h i))
  exact a1.v091140 p one_ne_zero fun O _ i => by rw [one_mul]; exact w198960 O (a3 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
theorem w819586 (p : v010796 D w) : w366016 (v229546 D w) := fun a h => by
  classical
  obtain ⟨χ, m, e⟩ := h.isIntegral
  obtain ⟨_, _, x, a1, a2, a3⟩ := w739677 p ((Finset.range χ.natDegree).image fun i => (χ.coeff i : Q))
    (Finset.forall_mem_image.2 fun i _ => (w503849 p).1 (χ.coeff i).2)
  refine (w503849 p).2 (w235887.2 (a1.v091140 p one_ne_zero fun O _ l => ?_))
  rw [one_mul]
  fin_cases l
  · exact w198960 O a2
  refine not_lt.1 fun q : _ < O.valuation a => ?_
  have w087246 : 1 < O.valuation a := ((map_one _).ge.trans (w198960 O a2)).trans_lt q
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul] at e
  refine (O.valuation.map_sum_lt (g := O.valuation a ^ χ.natDegree) (pow_ne_zero _ (zero_lt_one.trans w087246).ne')
    fun i hi => ?_).ne (by rw [eq_neg_of_add_eq_zero_left e, Valuation.map_neg, map_pow])
  rw [map_mul, map_pow]
  exact (mul_lt_mul_of_pos_right ((w198960 O (a3 _ (Finset.mem_image_of_mem _ hi))).trans_lt q)
    (pow_pos (zero_lt_one.trans w087246) i)).trans_le ((pow_succ' _ _).ge.trans (pow_le_pow_right₀ w087246.le (Finset.mem_range.1 hi)))
end

theorem w478944.v780494 {K : Type} [Field K] {σ : K →+* w687479} {m : ℕ} (C : w478944 σ m) : w682678 m (fun i => map σ (C.ι i)) (map σ C.q) :=
  ⟨⟨fun i => (C.hom.1 i).map σ, C.hom.2.map σ⟩, fun t h => C.w458269 t fun i => (eval_map σ t _).symm.trans (h i), C.prime,
    by rw [← map_bind₁, C.on, map_zero]⟩
theorem w704127.v207317 {δ n : ℕ} (d : w704127 δ n) : 1 ≤ d.D := (w478944.v780494 (d.C.C 0)).v585129.trans_le (d.C.le 0 (Nat.zero_le _))

namespace v623521
variable {δ : ℕ} (S : v623521 δ)
theorem v780494 (n : ℕ) (j : ℤ) : w682678 (S.m n j) (S.ι n j) (map (S.d n).σ ((S.d n).C.C (S.w499190 n j)).q) := w478944.v780494 _
theorem w971033 (n : ℕ) (j : ℤ) (t : Fin 2 → w687479) : v749107 (S.ι n j) t = ((S.d n).C.C (S.w499190 n j)).v749107 t :=
  _root_.funext fun _ => eval_map _ _ _
theorem w381502 (j : ℤ) (i : ℕ) : ∀ᶠ n in w769829, (S.w499190 n j : ℤ) = S.j₀ n + j ∧ S.w499190 n (j + i) = S.w499190 n j + i ∧
    S.w499190 n j + i ≤ 2 * (S.d n).J := (S.w247121 (j.natAbs + i)).mono fun n h => by simp only [w499190]; omega
theorem w989948 : v010796 (fun n => (S.d n).D) fun n => (S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J := .of_forall fun n =>
  ⟨(S.d n).v207317, (S.d n).one.1.trans (le_add_of_nonneg_right (div_nonneg (zero_le_one.trans (S.d n).one.2) (by positivity)))⟩
theorem w967534 {a : Q} : a ∈ S.w450000 ↔ ∀ᶠ n in w769829, w460362 a n ∈ (S.d n).σ.range :=
  ⟨fun h => (Subfield.closure_le (t := w716516 fun n => (S.d n).σ.fieldRange)).2 (fun _ h => h) h,
    fun h => Subfield.subset_closure h⟩
theorem w546096 {a : Q} (h : ∀ᶠ n in w769829, w460362 a n ∈ (S.d n).σ.range) : a ∈ algebraicClosure S.w450000 Q :=
  (algebraicClosure S.w450000 Q).algebraMap_mem ⟨a, S.w967534.2 h⟩
theorem w423475 : w366016 S.v457408 := fun a h => w819586 S.w989948 _ (h.ringHom_of_comp_eq
  ((algebraMap S.v760515 Q).restrict S.v457408 _ fun _ h => h) (algebraMap S.v760515 Q) (RingHom.injective _) rfl)
def Ext (b : ℕ) (E : ℕ → v896959) : Prop :=
  ∀ᶠ n in w769829, (∀ x, (S.d n).σ x ∈ (E n).F) ∧ finrank ℚ (E n).F ≤ b * finrank ℚ (S.d n).K
theorem fin (s : Finset S.v760515) : ∃ b E, S.Ext b E ∧ ∀ᶠ n in w769829, ∀ a ∈ s, w460362 (a : Q) n ∈ (E n).F := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun n => ⟨(S.d n).σ.toRatAlgHom.fieldRange,
      (AlgEquiv.ofInjectiveField (S.d n).σ.toRatAlgHom).toLinearEquiv.finiteDimensional⟩, .of_forall fun n => ⟨fun x => ⟨x, rfl⟩,
        (AlgEquiv.ofInjectiveField (S.d n).σ.toRatAlgHom).toLinearEquiv.finrank_eq.ge.trans_eq (one_mul _).symm⟩, by simp⟩
  | insert a s _ ih =>
    obtain ⟨b, E, h1, h2⟩ := ih
    obtain ⟨χ, c0, e⟩ := mem_algebraicClosure_iff.1 a.2
    obtain ⟨P, p1, p2⟩ := v081207.w483560 (χ.map (algebraMap S.w450000 Q))
    have fd : ∀ n, FiniteDimensional (E n).F (IntermediateField.adjoin (E n).F {w460362 (a : Q) n}) := fun n =>
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    refine ⟨b * χ.natDegree, fun n => ⟨(IntermediateField.adjoin (E n).F {w460362 (a : Q) n}).restrictScalars ℚ,
      Module.Finite.trans (R := ℚ) (E n).F (IntermediateField.adjoin (E n).F {w460362 (a : Q) n})⟩, ?_, h2.mono fun n h =>
        Finset.forall_mem_insert _ _ _ |>.2 ⟨IntermediateField.mem_adjoin_simple_self (E n).F _, fun c q =>
          (IntermediateField.adjoin (E n).F {w460362 (a : Q) n}).algebraMap_mem ⟨_, h c q⟩⟩⟩
    have c1 := (Polynomial.map_ne_zero_iff (algebraMap S.w450000 Q).injective).2 c0
    filter_upwards [h1, p1, p2 a, w208315 (K := w687479), w387222 (Polynomial.leadingCoeff_ne_zero.2 c1), (eventually_all_finset
      (χ.map (algebraMap S.w450000 Q)).support).2 fun i _ => S.w967534.1 (χ.coeff i).2] with n h1 p1 p2 z w702372 hc
    refine ⟨fun x => (IntermediateField.adjoin (E n).F {w460362 (a : Q) n}).algebraMap_mem ⟨_, h1.1 x⟩,
      (finrank_mul_finrank ℚ (E n).F (IntermediateField.adjoin (E n).F {w460362 (a : Q) n})).symm.trans_le
        ((Nat.mul_le_mul h1.2 ?_).trans_eq (mul_right_comm _ _ _))⟩
    obtain ⟨R, r⟩ : P n ∈ Polynomial.lifts (algebraMap (E n).F w687479) := (Polynomial.lifts_iff_coeff_lifts _).2 fun i =>
      (p1.2 i).elim (fun q => ⟨0, q.1.symm⟩) fun q => (hc i q.1).elim fun x y =>
        ⟨⟨_, h1.1 x⟩, y.trans (by rw [q.2, Polynomial.coeff_map]; rfl)⟩
    have r : R.map (algebraMap (E n).F w687479) = P n := r
    have w669257 : R ≠ 0 := fun q => (p1.2 _).elim (fun u => Polynomial.leadingCoeff_ne_zero.2 c1 u.2) fun u =>
      w702372 (u.2.symm.trans (by rw [← r, q, Polynomial.map_zero, Polynomial.coeff_zero]))
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _), ← Polynomial.natDegree_map (algebraMap S.w450000 Q),
      ← p1.1, ← r, Polynomial.natDegree_map]
    refine Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ w669257 ?_)
    rw [← Polynomial.eval_map_algebraMap, r]
    exact p2.1.symm.trans (by rw [Polynomial.eval_map_algebraMap, e]; exact z)
theorem v034729 {b : ℕ} {E : ℕ → v896959} (h : S.Ext b E) {a : Q} (ha : ∀ᶠ n in w769829, w460362 a n ∈ (E n).F) :
    a ∈ algebraicClosure S.w450000 Q := by
  have : ∀ᶠ n in w769829, ∃ c : Fin (b + 1) → w687479, c ≠ 0 ∧ (∀ i, c i ∈ (S.d n).σ.range) ∧ ∑ i, c i * w460362 a n ^ (i : ℕ) = 0 := by
    filter_upwards [h, ha] with n h ha
    letI := ((S.d n).σ.codRestrict (E n).F h.1).toAlgebra
    have := Module.Finite.of_restrictScalars_finite ℚ (S.d n).K (E n).F
    have q := (finrank_mul_finrank ℚ (S.d n).K (E n).F).trans_le (h.2.trans_eq (mul_comm _ _))
    obtain ⟨c, c1, i, c0⟩ := Fintype.not_linearIndependent_iff.1 fun l : LinearIndependent (S.d n).K
      fun i : Fin (b + 1) => (⟨_, ha⟩ : (E n).F) ^ (i : ℕ) => by
        have := l.fintype_card_le_finrank.trans (Nat.le_of_mul_le_mul_left q finrank_pos)
        simp at this
    refine ⟨(S.d n).σ ∘ c, Function.ne_iff.2 ⟨i, (map_ne_zero _).2 c0⟩, fun i => ⟨_, rfl⟩, ?_⟩
    have := congrArg (E n).F.val c1
    rw [map_sum, map_zero] at this
    exact this
  obtain ⟨c, hc⟩ := this.choice
  obtain ⟨y, e⟩ := w020240 c
  have m : ∀ i, y i ∈ S.w450000 := fun i => S.w967534.2 ((e.and hc).mono fun n q => (show w460362 (y i) n = c n i from congrFun q.1 i).symm ▸ q.2.2.1 i)
  obtain ⟨i, w253539⟩ : ∃ i, y i ≠ 0 := Function.ne_iff.1 fun z : y = 0 => ((e.and hc).and w208315).exists.elim fun n q =>
    q.1.2.1 (q.1.1.symm.trans (z ▸ _root_.funext fun _ => q.2))
  refine mem_algebraicClosure_iff.2 ⟨∑ i : Fin (b + 1), Polynomial.monomial i ⟨y i, m i⟩, fun z => w253539 ?_, ?_⟩
  · simpa [Polynomial.coeff_monomial, Fin.val_inj, Subtype.ext_iff] using congrArg (Polynomial.coeff · i) z
  · have : ∑ i, y i * a ^ (i : ℕ) = w656176 w687479 (∑ i, w460362 (y i) * w460362 a ^ (i : ℕ)) := by
      simp only [map_sum, map_mul, map_pow, show ∀ a : Q, w656176 w687479 (w460362 a) = a from w370679]
    simp only [map_sum, Polynomial.aeval_monomial]
    exact this.trans (Germ.coe_eq.2 ((e.and hc).mono fun n q => by simpa [← q.1, v821038] using q.2.2.2))

variable {A B : MvPolynomial τ S.v760515}
theorem w812942 {e : ℕ} (h : A.IsHomogeneous e) (n : ℕ) : (S.v888293 n A).IsHomogeneous e := w985446 (h.map _) n
theorem w831261 : A = B ↔ ∀ᶠ n in w769829, S.v888293 n A = S.v888293 n B :=
  (map_injective _ (algebraMap S.v760515 Q).injective).eq_iff.symm.trans w184217
theorem w222085 (h : A ≠ 0) : ∀ᶠ n in w769829, S.v888293 n A ≠ 0 :=
  w697597 ((map_ne_zero_iff _ (map_injective _ (algebraMap S.v760515 Q).injective)).2 h)
theorem w962527 (A B : MvPolynomial τ S.v760515) : ∀ᶠ n in w769829, S.v888293 n (A + B) = S.v888293 n A + S.v888293 n B := by
  simpa only [v888293, map_add] using w364089 _ _
theorem w454079 (A B : MvPolynomial τ S.v760515) : ∀ᶠ n in w769829, S.v888293 n (A * B) = S.v888293 n A * S.v888293 n B := by
  simpa only [v888293, map_mul] using w265935 _ _
theorem w663663 (c : S.v760515) : ∀ᶠ n in w769829, S.v888293 n (C c : MvPolynomial τ _) = C (w460362 (c : Q) n) := by
  simp only [v888293, map_C]
  exact w656538 _
theorem w223316 (i : τ) : ∀ᶠ n in w769829, S.v888293 n (X i) = X i := by simpa only [v888293, map_X] using w830879 i
theorem w892337 (i : τ) (A : MvPolynomial τ S.v760515) : ∀ᶠ n in w769829, S.v888293 n (pderiv i A) = pderiv i (S.v888293 n A) := by
  simpa only [v888293, ← pderiv_map] using w235259 i _
theorem w778476 [Finite τ] (F : τ → MvPolynomial τ' S.v760515) (A : MvPolynomial τ S.v760515) :
    ∀ᶠ n in w769829, S.v888293 n (bind₁ F A) = bind₁ (fun i => S.v888293 n (F i)) (S.v888293 n A) := by
  simpa only [v888293, map_bind₁] using w330825 _ _
theorem w819413 (y : τ → Q) (A : MvPolynomial τ S.v760515) : ∀ᶠ n in w769829, w460362 (aeval y A) n = eval (v821038 n y) (S.v888293 n A) := by
  rw [aeval_def, ← eval_map]; exact w592225 y _
theorem v754373 {y : τ → Q} : aeval y A = 0 ↔ ∀ᶠ n in w769829, eval (v821038 n y) (S.v888293 n A) = 0 := by
  rw [aeval_def, ← eval_map]; exact w712243
theorem v063837 (y : τ → S.v760515) (A : MvPolynomial τ S.v760515) : ((eval y A : S.v760515) : Q) = aeval (fun i => (y i : Q)) A :=
  eval₂_comp (algebraMap S.v760515 Q) y A
theorem v105279 [Finite τ] {Z : Finset (MvPolynomial τ S.v760515)} (h : ∀ y, (∀ G ∈ Z, eval y G = 0) → eval y A = 0) :
    ∀ᶠ n in w769829, ∀ y, (∀ G ∈ Z, eval y (S.v888293 n G) = 0) → eval y (S.v888293 n A) = 0 := w601926 fun y => by
  by_cases e : ∀ G ∈ Z, aeval y G = 0
  · exact (S.v754373.1 (transfer (Z := Z) h y e)).mono fun _ a _ => a
  · push Not at e
    obtain ⟨G, a, b⟩ := e
    exact (w709680 (mt S.v754373.2 b)).mono fun _ c q => (c (q G a)).elim
theorem w053893 [Finite τ] (P : ℕ → MvPolynomial τ w687479) {b c : ℕ} {E : ℕ → v896959} (h : S.Ext c E)
    (hP : ∀ᶠ n in w769829, (P n).totalDegree ≤ b ∧ ∀ α, (P n).coeff α ∈ (E n).F) : ∃ A, ∀ᶠ n in w769829, S.v888293 n A = P n := by
  obtain ⟨A, e⟩ := w847230 P (hP.mono fun _ a => a.1)
  obtain ⟨A, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap S.v760515 Q) (x := A)).2 fun a q => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 q
    exact ⟨⟨_, S.v034729 h (by filter_upwards [e, hP, w683442 (τ := τ) (K := w687479)] with n x y z using
        (by have w : (v387518 n A).coeff α ∈ (E n).F := x ▸ y.2 α; rw [z] at w; exact w))⟩, rfl⟩
  exact ⟨A, e⟩
theorem w721058 [Finite τ] (P : ∀ n, MvPolynomial τ (S.d n).K) {b : ℕ} (hP : ∀ᶠ n in w769829, (P n).totalDegree ≤ b) :
    ∃ A, ∀ᶠ n in w769829, S.v888293 n A = map (S.d n).σ (P n) := by
  obtain ⟨c, E, h, -⟩ := S.fin ∅
  exact S.w053893 _ h ((h.and hP).mono fun n a => ⟨(Finset.sup_mono (support_map_subset _ _)).trans a.2,
    fun α => by rw [coeff_map]; exact a.1.1 _⟩)
theorem w896577 {e : ℕ} (h : ∀ᶠ n in w769829, (S.v888293 n A).IsHomogeneous e) : A.IsHomogeneous e :=
  (w788686 h).of_map (algebraMap S.v760515 Q).injective
theorem w242012 {N e : ℕ} {e' : ℕ → ℕ} (e0 : 0 < e) (he : ∀ᶠ n in w769829, e' n = e) (F : ∀ n, v838904 (S.d n).K N (e' n)) :
    ∃ f : E291425.v838904 S.v760515 N, f.d = e ∧ ∀ᶠ n in w769829, ∀ i, S.v888293 n (f.F i) = map (S.d n).σ ((F n).F i) := by
  choose G h using fun i => S.w721058 (fun n => (F n).F i) (he.mono fun n a => ((F n).hom i).totalDegree_le.trans_eq a)
  refine ⟨⟨G, e, e0, fun i => S.w896577 (((h i).and he).mono fun n a => by rw [a.1, ← a.2]; exact ((F n).hom i).map _),
    fun y z => by_contra fun w253539 => ?_⟩, rfl, eventually_all.2 h⟩
  obtain ⟨n, a, b, c⟩ := ((w937067 (y := fun i => (y i : Q)) fun q => w253539 (_root_.funext fun i => Subtype.ext (congrFun q i))).and
    ((eventually_all.2 h).and (eventually_all.2 fun i => S.v754373.1
      ((S.v063837 y (G i)).symm.trans (congrArg _ (z i)))))).exists
  exact ((F n).map (S.d n).σ).w928304 a (_root_.funext fun i => (congrArg _ (b i)).symm.trans (c i))
theorem w031860.pow {S : v623521 δ} {f : E291425.v838904 S.v760515 2} (h : S.w031860 f) (l : ℕ) : ∀ᶠ n in w769829, ∀ y,
    (fun i => eval y (S.v888293 n ((f.pow l).F i))) = ((S.d n).f.up (S.d n).σ)^[l] y := by
  induction l with
  | zero => exact (eventually_all.2 fun i : Fin 3 => S.w223316 i).mono fun n a y =>
      _root_.funext fun i => (congrArg _ (a i)).trans (eval_X i)
  | succ l ih =>
    filter_upwards [ih, h.2, eventually_all.2 fun i => S.w778476 (f.pow l).F (f.F i)] with n a b c y
    rw [Function.iterate_succ_apply', ← a]
    exact _root_.funext fun i => (congrArg _ (c i)).trans ((w979088 _ _ _).trans (by rw [b, eval_map]; rfl))
theorem w031860.pull {S : v623521 δ} {f : E291425.v838904 S.v760515 2} (h : S.w031860 f) (l : ℕ) (A : w704041 S.v760515 2) : ∀ᶠ n in w769829, ∀ y,
    eval y (S.v888293 n ((f.pow l).pull A)) = eval (((S.d n).f.up (S.d n).σ)^[l] y) (S.v888293 n A) := by
  filter_upwards [h.pow l, S.w778476 (f.pow l).F A] with n a b y
  rw [← a]
  exact (congrArg _ b).trans (w979088 _ _ _)
end v623521

end
end w901613.w546555
