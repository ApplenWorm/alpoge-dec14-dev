import P.M48180
import P.M89907
import P.M97642
import P.M17593
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.X
open MvPolynomial Module Finset
open NumberField Height w901613.K
open E291425 (w687479)
open w955610 (w001567)
noncomputable section
variable {ι κ : Type} [Fintype ι] [Fintype κ] {N : ℕ}

theorem w787510 {L : Type} [Field L] [NumberField L] (j : L →+* w687479) (x : ι → L) : v156560 (j ∘ x) = logHeight x / finrank ℚ L := by
  have le : IntermediateField.adjoin ℚ (Set.range (j ∘ x)) ≤ j.toRatAlgHom.fieldRange :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ⟨x i, rfl⟩)
  have := w018216.M.w187230 _ L ι ((AlgEquiv.ofInjectiveField j.toRatAlgHom).symm.toAlgHom.toRingHom.comp
    (IntermediateField.inclusion le).toRingHom) fun i => ⟨(j ∘ x) i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  rw [v156560, div_eq_div_iff (by exact_mod_cast finrank_pos.ne') (by exact_mod_cast finrank_pos.ne'), mul_comm, ← this, mul_comm]
  congr 2
  exact funext fun i => (AlgEquiv.ofInjectiveField j.toRatAlgHom).symm_apply_apply (x i)
theorem w597161 (x : ι → w687479) (y : κ → w687479) : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* w687479)
    (x' : ι → L) (y' : κ → L), x = j ∘ x' ∧ y = j ∘ y' :=
  ⟨IntermediateField.adjoin ℚ (Set.range (Sum.elim x y)), _, w086941 _, algebraMap _ _,
    fun i => ⟨_, IntermediateField.subset_adjoin _ _ ⟨.inl i, rfl⟩⟩, fun i => ⟨_, IntermediateField.subset_adjoin _ _ ⟨.inr i, rfl⟩⟩,
    rfl, rfl⟩
theorem w652942 (x : ι → w687479) : 0 ≤ v156560 x := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
theorem w697901 (x y : ι → w687479) : v156560 (x * y) ≤ v156560 x + v156560 y := by
  obtain ⟨L, _, _, j, x, y, rfl, rfl⟩ := w597161 x y
  rw [show j ∘ x * j ∘ y = j ∘ (x * y) from funext fun i => (map_mul j _ _).symm, w787510, w787510, w787510, ← add_div]
  exact div_le_div_of_nonneg_right (logHeight_mul_le x y) (Nat.cast_nonneg _)
theorem w130219 (f : κ → ι) (x : ι → w687479) : v156560 (x ∘ f) ≤ v156560 x := by
  obtain ⟨L, _, _, j, x, -, rfl, -⟩ := w597161 x x
  rw [Function.comp_assoc, w787510, w787510]
  exact div_le_div_of_nonneg_right (logHeight_comp_le f x) (Nat.cast_nonneg _)
theorem w341964 (x : ι → w687479) {c : w687479} (h : c ≠ 0) : v156560 (c • x) = v156560 x := by
  obtain ⟨L, _, _, j, x, y, rfl, e⟩ := w597161 x fun _ : Unit => c
  obtain rfl : c = j (y ()) := congrFun e ()
  rw [show j (y ()) • j ∘ x = j ∘ (y () • x) from funext fun i => (map_mul j _ _).symm, w787510, w787510,
    logHeight_smul_eq_logHeight _ ((map_ne_zero j).1 h)]
theorem w320043 (y : κ → w687479) (a : ℕ) (α : ι → κ →₀ ℕ) (h : ∀ i, (α i).degree = a) :
    v156560 (fun i => eval y (monomial (α i) 1)) ≤ a * v156560 y := by
  obtain ⟨L, _, _, j, y, -, rfl, -⟩ := w597161 y y
  rw [show (fun i => eval (j ∘ y) (monomial (α i) 1)) = j ∘ fun i => eval y (monomial (α i) 1) from
    funext fun i => by simp [eval_monomial, map_finsuppProd], w787510, w787510, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (w942054 y a α h) (Nat.cast_nonneg _)
theorem w894305 {L : Type} [Field L] [NumberField L] (j : L →+* w687479) (u : L) : v154339 (j u) = logHeight₁ u / finrank ℚ L := by
  rw [logHeight₁_eq_logHeight, ← w787510 j, v154339]
  congr 1
  funext i
  fin_cases i <;> simp
theorem w709881 (u : w687479) (m : ℕ) : v154339 (u ^ m) = m * v154339 u := by
  obtain ⟨L, _, _, j, -, y, -, e⟩ := w597161 (fun _ : Unit => u) fun _ : Unit => u
  obtain rfl : u = j (y ()) := congrFun e ()
  rw [← map_pow, w894305, w894305, logHeight₁_pow, mul_div_assoc]
theorem w440273 (a : Fin N → w687479) (l) : v154339 (a l) ≤ v679732 a :=
  le_of_eq_of_le (congrArg v156560 (funext fun i => by fin_cases i <;> rfl)) (w130219 ![l.succ, 0] (v080706 a))
theorem w626808 (a : Fin N → w687479) {H : ℝ} (h : ∀ l, v154339 (a l) ≤ H) : v679732 a ≤ N * H := by
  classical
  have key : ∀ s : Finset (Fin N), v156560 (∏ l ∈ s, ![a l, 1] ∘ fun i : Fin (N + 1) => if i = l.succ then 0 else 1) ≤ s.card * H := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa [Pi.one_def] using w320043 (ι := Fin (N + 1)) a 0 0 fun _ => rfl
    | insert l s hl ih =>
      rw [prod_insert hl, card_insert_of_notMem hl, Nat.cast_succ, add_one_mul, add_comm _ H]
      exact (w697901 _ _).trans (add_le_add ((w130219 _ _).trans (h l)) ih)
  refine le_of_eq_of_le (congrArg v156560 (funext fun i => ?_)) ((key univ).trans_eq (by simp))
  simp only [Finset.prod_apply, Function.comp, apply_ite ![_, (1 : w687479)]]
  refine Fin.cases ?_ (fun l => ?_) i <;> simp [v080706, (Fin.succ_ne_zero _).symm]
theorem w192351 : w686478 := by
  refine ⟨fun L ι _ _ _ => w787510, fun N a => ⟨w652942 _, w440273 a, fun _ => w626808 a⟩, fun ι s u t H hu ht => ?_⟩
  have add : ∀ a b c : w687479, v154339 (a - b + c) ≤ v154339 a + v154339 b + v154339 c + 2 := fun a b c => by
    obtain ⟨L, _, _, j, y, -, e, -⟩ := w597161 ![a, b, c] ![a]
    obtain rfl : a = j (y 0) := congrFun e 0
    obtain rfl : b = j (y 1) := congrFun e 1
    obtain rfl : c = j (y 2) := congrFun e 2
    have d : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
    rw [← map_sub, ← map_add, w894305, w894305, w894305, w894305, ← add_div, ← add_div, div_add' _ _ _ d.ne']
    have e1 := logHeight₁_add_le (y 0 - y 1) (y 2)
    have e2 := logHeight₁_sub_le (y 0) (y 1)
    rw [totalWeight_eq_finrank] at e1 e2
    exact div_le_div_of_nonneg_right (by nlinarith [Real.log_two_lt_d9]) d.le
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (w894305 (Rat.castHom w687479) 0).le
  | insert i s hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.cast_succ]
    linarith [add u (t i) (∑ i ∈ s, (u - t i)), ih fun i h => ht i (mem_insert_of_mem h), ht i (mem_insert_self _ _)]

abbrev w682678 (N : ℕ) := (Fin N → w687479) × (Fin N → w687479)
def w206100 : w260135 N →ₐ[w687479] w682678 N → w687479 := Pi.algHom _ _ fun z => aeval (Sum.elim z.1 z.2)
def w101355 (N p q : ℕ) : Submodule w687479 (w260135 N) := Submodule.span w687479
  {G | ∃ A B : w047994 N, A.totalDegree ≤ p ∧ B.totalDegree ≤ q ∧ G = rename .inl A * rename .inr B}
abbrev w756613 (N p q : ℕ) : Submodule w687479 (w682678 N → w687479) := (w101355 N p q).map w206100.toLinearMap
variable {p q p' q' : ℕ}
theorem w369498 (h : p ≤ p') (h' : q ≤ q') : w101355 N p q ≤ w101355 N p' q' :=
  Submodule.span_mono fun _ ⟨A, B, a, b, e⟩ => ⟨A, B, a.trans h, b.trans h', e⟩
theorem w318757 {G} (h : G ∈ w101355 N p q) : G.totalDegree ≤ p + q :=
  (mem_restrictTotalDegree _ _ _).1 ((Submodule.span_le.2 (by
    rintro _ ⟨A, B, a, b, rfl⟩
    exact (mem_restrictTotalDegree _ _ _).2 ((totalDegree_mul _ _).trans (add_le_add ((totalDegree_rename_le _ _).trans a)
      ((totalDegree_rename_le _ _).trans b)))) : _ ≤ restrictTotalDegree _ _ (p + q)) h)
instance : FiniteDimensional w687479 (w101355 N p q) :=
  Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree _ _ (p + q)) fun _ h => (mem_restrictTotalDegree _ _ _).2 (w318757 h)
theorem w131601 {φ ψ} (h : φ ∈ w756613 N p q) (h' : ψ ∈ w756613 N p' q') : φ * ψ ∈ w756613 N (p + p') (q + q') := by
  obtain ⟨G, h, rfl⟩ := h
  obtain ⟨G', h', rfl⟩ := h'
  refine ⟨_, (?_ : _ ≤ w101355 N _ _) (Submodule.mul_mem_mul h h'), map_mul w206100 _ _⟩
  rw [w101355, w101355, Submodule.span_mul_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, ⟨A, B, a, b, rfl⟩, _, ⟨A', B', a', b', rfl⟩, rfl⟩
  exact ⟨A * A', B * B', (totalDegree_mul _ _).trans (add_le_add a a'), (totalDegree_mul _ _).trans (add_le_add b b'), by
    simp only [map_mul]; ring⟩
theorem w806063 {A B : w047994 N} (a : A.totalDegree ≤ p) (b : B.totalDegree ≤ q) :
    (fun z => eval z.1 A * eval z.2 B) ∈ w756613 N p q :=
  ⟨_, Submodule.subset_span ⟨A, B, a, b, rfl⟩, funext fun z => by simp [w206100, eval_rename, Function.comp_def]⟩
theorem w169479 {φ} (h : φ ∈ w756613 N p q) (e : ℕ) : φ ^ e ∈ w756613 N (e * p) (e * q) := by
  induction e with
  | zero => simpa [Pi.one_def] using w806063 (N := N) (A := 1) (B := 1) (p := 0) (q := 0) (by simp) (by simp)
  | succ e ih => rw [pow_succ, add_one_mul, add_one_mul]; exact w131601 ih h

theorem w380279 {G : v514832 w687479 N} (h : G.IsHomogeneous p) : (aeval (v080706 X) G : w047994 N).totalDegree ≤ p := by
  rw [w246949 h, map_sum]
  refine totalDegree_finsetSum_le fun α _ => le_of_le_of_eq ?_ (w463224.v957260.1 α.2)
  rw [aeval_monomial, Finsupp.prod_pow, Finsupp.degree_eq_sum]
  refine (totalDegree_mul _ _).trans ((add_le_add (totalDegree_C _).le ((totalDegree_finsetProd _ _).trans
    (sum_le_sum fun l _ => (totalDegree_pow _ _).trans (mul_le_of_le_one_right' ?_)))).trans_eq (zero_add _))
  refine Fin.cases ?_ (fun l => ?_) l <;> simp [v080706]
theorem w079632 (x : Fin N → w687479) (G : v514832 w687479 N) : eval x (aeval (v080706 X) G : w047994 N) = eval (v080706 x) G :=
  (comp_aeval_apply _ (aeval x) G).trans (congrArg (aeval · G) (funext (Fin.cases (map_one _) fun l => aeval_X _ _)))
theorem w300861 (Φ : E291425.v838904 w687479 N) (a b : ℕ) (h : a = 0 ∨ w841755 N Φ.d ≤ b) :
    ∃ g : w463224 (Fin (N + 1)) a × w463224 (Fin (N + 1)) b → w047994 N, (∀ i, (g i).totalDegree ≤ Φ.d * a + b) ∧
      (∀ A : w047994 N, A.totalDegree ≤ Φ.d * a + b → A ∈ Submodule.span w687479 (Set.range g)) ∧
      ∀ x, den Φ x ≠ 0 → v156560 (fun i => eval x (g i)) ≤ a * v679732 (v089970 Φ x) + b * v679732 x := by
  let Ψ : v838904 w687479 N Φ.d := ⟨Φ.F, Φ.hom, fun x h => by_contra fun c => Φ.w585018 c (funext h)⟩
  have sp := w415798 Ψ Φ.d_pos a h
  refine ⟨fun i => aeval (v080706 X) (gen Ψ a b i), fun i => ?_, fun A hA => ?_, fun x hx => ?_⟩
  · exact w380279 (sp.le (Submodule.subset_span ⟨i, rfl⟩))
  · obtain ⟨G, g1, g2⟩ := E291425.w926953 (rename Fin.succ A) 0 ((totalDegree_rename_le _ _).trans hA)
    have := Submodule.mem_map_of_mem (f := (aeval (v080706 X) : _ →ₐ[w687479] w047994 N).toLinearMap) (sp.ge g1)
    rwa [Submodule.map_span, ← Set.range_comp, AlgHom.toLinearMap_apply, g2 _ _ rfl, aeval_rename,
      show v080706 X ∘ Fin.succ = (X : _ → w047994 N) from rfl, aeval_X_left_apply] at this
  · skip
    have e1 : Ψ.v089970 (v080706 x) = den Φ x • v080706 (v089970 Φ x) :=
      funext (Fin.cases (mul_one _).symm fun l => (mul_div_cancel₀ _ hx).symm)
    simp only [w079632, w992526]
    refine (w697901 _ _).trans (add_le_add ((w320043 _ _ _ fun i : _ × _ => w463224.v957260.1 i.1.2).trans_eq ?_)
      (w320043 _ _ _ fun i : _ × _ => w463224.v957260.1 i.2.2))
    rw [e1, w341964 _ hx, v679732]

theorem w581994 (Φ Φ' : E291425.v838904 w687479 N) (a b a' b' : ℕ) (h : a = 0 ∨ w841755 N Φ.d ≤ b) (h' : a' = 0 ∨ w841755 N Φ'.d ≤ b') :
    ∃ g : (w463224 (Fin (N + 1)) a × w463224 (Fin (N + 1)) b) × w463224 (Fin (N + 1)) a' × w463224 (Fin (N + 1)) b' → w682678 N → w687479,
      Submodule.span w687479 (Set.range g) = w756613 N (Φ.d * a + b) (Φ'.d * a' + b') ∧ ∀ z : w682678 N, den Φ z.1 ≠ 0 → den Φ' z.2 ≠ 0 →
        v156560 (fun i => g i z) ≤ a * v679732 (v089970 Φ z.1) + b * v679732 z.1 + (a' * v679732 (v089970 Φ' z.2) + b' * v679732 z.2) := by
  obtain ⟨g, g1, g2, w731638⟩ := w300861 Φ a b h
  obtain ⟨f, f1, f2, w207706⟩ := w300861 Φ' a' b' h'
  refine ⟨fun i z => eval z.1 (g i.1) * eval z.2 (f i.2), le_antisymm (Submodule.span_le.2 ?_) ?_, fun z x y =>
    (w697901 _ _).trans (add_le_add ((w130219 Prod.fst _).trans (w731638 _ x)) ((w130219 Prod.snd _).trans (w207706 _ y)))⟩
  · rintro _ ⟨i, rfl⟩
    exact w806063 (g1 _) (f1 _)
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨A, B, hA, hB, rfl⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (g2 A hA)
  obtain ⟨c', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (f2 B hB)
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => c i.1 * c' i.2, funext fun z => ?_⟩
  rw [Fintype.sum_prod_type]
  clear * -
  simp [w206100, eval_rename, Function.comp_def, sum_mul_sum, mul_assoc, mul_left_comm, -univ_eq_attach]

variable {Ω : Type} [Field Ω] [Algebra w687479 Ω] {ξ η : Fin N → Ω}
def w323743 (ξ η : Fin N → Ω) (p q : ℕ) (Z : Finset (w682678 N)) : Prop :=
  ∀ G ∈ w101355 N p q, (∀ z ∈ Z, w206100 G z = 0) ↔ aeval (Sum.elim ξ η) G = 0
theorem w323743.le {Z} (h : w323743 ξ η p' q' Z) (a : p ≤ p') (b : q ≤ q') : w323743 ξ η p q Z := fun G g => h G (w369498 a b g)
theorem w323743.w118672 {Z Z'} (h : w323743 ξ η p q Z) (h' : w323743 ξ η p q Z') : ∀ φ ∈ w756613 N p q, (∀ z ∈ Z, φ z = 0) ↔ ∀ z ∈ Z', φ z = 0 := by
  rintro _ ⟨G, g, rfl⟩
  exact (h G g).trans (h' G g).symm
theorem w857076 {k : ℕ} {P} (h : w582796 ξ η k P) {Q : w260135 N} (hQ : aeval (Sum.elim ξ η) Q ≠ 0) (hk : p + q + Q.totalDegree ≤ k) :
    ∃ Z, w323743 ξ η p q Z ∧ ∀ z ∈ Z, P z.1 z.2 ∧ w206100 Q z ≠ 0 := by
  obtain ⟨Z, a, b⟩ := w045055 (w101355 N p q) w206100.toLinearMap
    {z | (P z.1 z.2 ∧ w206100 Q z ≠ 0) ∧ w001567 w687479 (Sum.elim ξ η) ≤ w001567 w687479 (Sum.elim z.1 z.2)}
  refine ⟨Z, fun G g => ⟨fun c => by_contra fun n => ?_, fun c z hz => (a hz).2 c⟩, fun z hz => (a hz).1⟩
  obtain ⟨x, y, e1, e2, w694113⟩ := h (G * Q) ((totalDegree_mul _ _).trans ((add_le_add (w318757 g) le_rfl).trans hk))
    (map_mul (aeval (Sum.elim ξ η)) G Q ▸ mul_ne_zero n hQ)
  rw [map_mul, mul_ne_zero_iff] at w694113
  exact w694113.1 (b G g c (x, y) ⟨⟨e1, w694113.2⟩, e2⟩)
theorem w323743.v857391 {Z} (h : w323743 ξ η p q Z) : w018216.v857391 (w756613 N p q) Z = finrank w687479 (w720778 w687479 ξ η p q) := by
  have e : w720778 w687479 ξ η p q = (w101355 N p q).map (aeval (Sum.elim ξ η)).toLinearMap := by
    rw [w101355, Submodule.map_span, w720778]
    congr 1
    ext u
    exact ⟨fun ⟨A, B, a, b, e⟩ => ⟨_, ⟨A, B, a, b, rfl⟩, by simp [e, aeval_rename]⟩,
      fun ⟨_, ⟨A, B, a, b, e⟩, f⟩ => ⟨A, B, a, b, by simp [← f, e, aeval_rename]⟩⟩
  rw [e, w018216.v857391, ← Submodule.map_comp, ← LinearMap.range_domRestrict, ← LinearMap.range_domRestrict]
  exact (LinearMap.quotKerEquivRange _).finrank_eq.symm.trans ((Submodule.quotEquivOfEq _ _
    (Submodule.ext fun G : w101355 N p q => by exact (funext_iff.trans Subtype.forall).trans (h G G.2))).finrank_eq.trans
      (LinearMap.quotKerEquivRange _).finrank_eq)

end
end w901613.X
