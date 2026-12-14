import P.M13874
import P.M06736
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w740347.w645496
open MvPolynomial IntermediateField Filter w955610 E291425 ENNReal w816080
noncomputable section

section
variable {Ω L Q ι : Type} [Field Ω] [Field L] [Field Q] [Algebra Ω L] [Algebra Ω Q] {M : ℕ}
theorem w445574 {P : w387038 M Ω} {m : ℕ} (hP : P.IsHomogeneous m) {u} (hu : u ∈ P.support) : ∑ i ∈ u.support, u i = m := by
  simpa [Finsupp.weight_apply, Finsupp.sum] using hP (mem_support_iff.mp hu)
theorem v570682 (O : ValuationSubring L) (x : Fin (M + 1) → L) {m : ℕ} {P : w387038 M Ω} (hP : P.IsHomogeneous m)
    (hO : ∀ α, algebraMap Ω L (P.coeff α) ∈ O) : O.valuation (aeval x P) ≤ w874281 O x ^ m := by
  rw [aeval_def, eval₂_eq]
  refine Valuation.map_sum_le _ fun u hu => ?_
  rw [map_mul, map_prod, ← w445574 hP hu, ← Finset.prod_pow_eq_pow_sum]
  refine (mul_le_mul' ((O.valuation_le_one_iff _).2 (hO _)) (Finset.prod_le_prod fun i _ => ?_)).trans_eq (one_mul _)
  rw [map_pow]
  exact pow_le_pow_left' (w277953 O x i) _
theorem v501751 {F : Fin (M + 1) → w387038 M Ω} {m : ℕ} (h : ∀ j, (F j).IsHomogeneous m) (c : L) (x : Fin (M + 1) → L) :
    v987712 F (c • x) = c ^ m • v987712 F x := _root_.funext fun j => by
  simp only [v987712, Pi.smul_apply, smul_eq_mul, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w445574 (h j) hu]
  ring
theorem w734370 (e : L →ₐ[Ω] Q) (z : ι → L) (P : MvPolynomial ι Ω) : e (aeval z P) = aeval (e ∘ z) P :=
  AlgHom.congr_fun (comp_aeval z e) P
theorem w758065 (e : L →ₐ[Ω] Q) (F : Fin (M + 1) → w387038 M Ω) (n : ℕ) (z : Fin (M + 1) → L) :
    e ∘ (v987712 F)^[n] z = (v987712 F)^[n] (e ∘ z) :=
  Function.Semiconj.iterate_right (f := fun z : Fin (M + 1) → L => e ∘ z) (ga := v987712 F) (gb := v987712 F)
    (fun z => _root_.funext fun j => w734370 e z (F j)) n z
theorem w713358 (E : IntermediateField Ω L) {z : ι → L} (h : ∀ j, z j ∈ E) (P : MvPolynomial ι Ω) : aeval z P ∈ E := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact E.algebraMap_mem a
  | add P Q h1 h2 => rw [map_add]; exact add_mem h1 h2
  | mul_X P i h1 => rw [map_mul, aeval_X]; exact mul_mem h1 (h i)
theorem w029557 (E : IntermediateField Ω L) (F : Fin (M + 1) → w387038 M Ω) (n : ℕ) {z : Fin (M + 1) → L} (h : ∀ j, z j ∈ E) (j) :
    (v987712 F)^[n] z j ∈ E := by
  cases n with
  | zero => exact h j
  | succ n =>
    induction n generalizing j with
    | zero => exact w713358 E h _
    | succ n ih => rw [Function.iterate_succ_apply']; exact w713358 E ih _
theorem w750255 {s : Set L} (S : Subfield L) (h1 : ∀ c, algebraMap Ω L c ∈ S) (h2 : ∀ a ∈ s, a ∈ S) {a : L}
    (ha : a ∈ adjoin Ω s) : a ∈ S := (adjoin_le_iff (T := S.toIntermediateField h1)).2 h2 ha
theorem w099437 (j : L →ₐ[Ω] Q) (s : Set L) : v159054 Ω (j '' s) = v159054 Ω s := by
  rw [v159054, v159054, ← adjoin_map]
  exact ((adjoin Ω s).equivMap j).trdeg_eq.symm
theorem w495463 (e : L →ₐ[Ω] Q) {I : Ideal (w387038 M Ω)} {κ : ℕ} {z : ι → Fin (M + 1) → L} (h : v658437 I κ fun i => e ∘ z i) :
    v658437 I κ z := by
  refine ⟨fun i => ⟨fun P hP => e.injective ((w734370 e _ P).trans (((h.1 i).1 hP).trans (map_zero e).symm)),
    (h.1 i).2.imp fun j hj => e.injective (hj.trans (map_one e).symm)⟩, fun s => ?_⟩
  rw [← h.2 s, ← w099437 e]
  refine congrArg _ (Set.ext fun a => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨i, hi, j, rfl⟩, rfl⟩; exact ⟨i, hi, j, rfl⟩
  · rintro ⟨i, hi, j, rfl⟩; exact ⟨_, ⟨i, hi, j, rfl⟩, rfl⟩
theorem w743756 {k : Type} [Field k] [Algebra k Ω] (Φ : w889322 k Ω) (O : ValuationSubring L)
    (h1 : ∀ c : k, algebraMap Ω L (algebraMap k Ω c) ∈ O) (h2 : ∀ i, algebraMap Ω L (Φ.b i) ∈ O) (n : ℕ)
    (x : Fin (Φ.M + 1) → L) (hx : Φ.I ≤ w001567 Ω x) : w874281 O ((v987712 Φ.F)^[n] x) = w874281 O x ^ Φ.δ ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (v987712 Φ.F x) fun P hP => (aeval_bind₁ x Φ.F P).symm.trans (hx (Φ.maps P hP)),
      Φ.w455305 L O x h1 h2 hx, ← pow_mul, pow_succ']
theorem w224850 [CharZero Ω] [Finite ι] {δ t : ℕ} (δ0 : δ ≠ 0) (J : Ideal (w387038 M Ω)) (F : Fin (M + 1) → w387038 M Ω)
    (G : Fin (M + 1) → Fin (M + 1) → w387038 M Ω) (hF : ∀ j, (F j).IsHomogeneous δ) (hG : ∀ i j, (G i j).IsHomogeneous t)
    (hc : ∀ i, X i ^ (t + δ) - ∑ j, G i j * F j ∈ J) (y : ι → Ω) (hy : ∀ a, a ∈ Subfield.closure (Set.range y)) :
    ∃ (s : ℕ) (b : Fin s → Ω), adjoin ℚ (Set.range b) = ⊤ ∧ ∀ (L : Type) [Field L] [Algebra Ω L] (O : ValuationSubring L)
      (x : Fin (M + 1) → L), (∀ i, algebraMap Ω L (b i) ∈ O) → J ≤ w001567 Ω x → w874281 O (v987712 F x) = w874281 O x ^ δ := by
  have fin : ∀ P : w387038 M Ω, (Set.range fun α => P.coeff α).Finite := fun P =>
    ((P.support.finite_toSet.image fun α => P.coeff α).insert 0).subset (by
      rintro _ ⟨α, rfl⟩
      by_cases h : P.coeff α = 0
      exacts [.inl h, .inr ⟨α, mem_support_iff.2 h, rfl⟩])
  obtain ⟨s, b, hb⟩ := ((Set.finite_range y).union ((Set.finite_iUnion fun j => fin (F j)).union
    (Set.finite_iUnion fun i => Set.finite_iUnion fun j => fin (G i j)))).fin_embedding
  refine ⟨s, b, eq_top_iff.2 fun a _ => (Subfield.closure_le (t := (adjoin ℚ (Set.range b)).toSubfield)).2
    (fun c h => subset_adjoin _ _ (hb.ge (.inl h))) (hy a), fun L _ _ O x hO hx => ?_⟩
  have k : ∀ a ∈ Set.range b, algebraMap Ω L a ∈ O := Set.forall_mem_range.2 hO
  refine le_antisymm (Finset.sup_le fun j _ => v570682 O x (hF j) fun α =>
    k _ (hb.ge (.inr (.inl (Set.mem_iUnion.2 ⟨j, α, rfl⟩))))) ?_
  rcases eq_or_ne (w874281 O x) 0 with h0 | h0
  · rw [h0, zero_pow δ0]; exact zero_le
  refine le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_iff.2 h0) t)
  rw [← pow_add]
  refine w432499 O x (· ^ (t + δ)) (zero_pow (by omega)) fun i => ?_
  have e : aeval x (X i ^ (t + δ) - ∑ j, G i j * F j) = 0 := hx (hc i)
  rw [map_sub, map_pow, aeval_X, sub_eq_zero, map_sum] at e
  rw [← map_pow, e]
  refine Valuation.map_sum_le _ fun j _ => ?_
  rw [map_mul, map_mul]
  exact mul_le_mul' (v570682 O x (hG i j) fun α =>
    k _ (hb.ge (.inr (.inr (Set.mem_iUnion₂.2 ⟨i, j, α, rfl⟩))))) (w277953 O (v987712 F x) j)

variable [Fintype ι]
theorem w704364 {κ : Type} [Fintype κ] (O : ValuationSubring L) (a : ι → L) (e : κ ≃ ι) : w874281 O (a ∘ e) = w874281 O a :=
  le_antisymm (Finset.sup_le fun i _ => w277953 O a (e i)) (Finset.sup_le fun i _ => by
    simpa using w277953 O (a ∘ e) (e.symm i))
theorem w275851 (O : ValuationSubring L) (a : ι → L) : w874281 O (fun o : Option ι => o.elim 1 a) = max 1 (w874281 O a) := by
  refine le_antisymm (Finset.sup_le ?_) (max_le ((map_one O.valuation).ge.trans (w277953 O (fun o : Option ι => o.elim 1 a) none))
    (Finset.sup_le fun i _ => w277953 O (fun o : Option ι => o.elim 1 a) (some i)))
  rintro (_ | i) -
  exacts [(map_one O.valuation).trans_le (le_max_left _ _), (w277953 O a i).trans (le_max_right _ _)]
theorem w513351 {e : L →+* Q} {O : ValuationSubring Q} {O' : ValuationSubring L} {φ : O'.ValueGroup →*₀ O.ValueGroup}
    (h1 : Monotone φ) (h2 : ∀ a, φ (O'.valuation a) = O.valuation (e a)) (a : ι → L) : φ (w874281 O' a) = w874281 O (e ∘ a) := by
  refine le_antisymm ?_ (Finset.sup_le fun i _ => (h2 _).ge.trans (h1 (w277953 O' a i)))
  obtain ⟨_ | i, h⟩ := w918058 O' a
  · simp [h]
  · exact (congrArg φ h).trans_le ((h2 _).trans_le (w277953 O (e ∘ a) i))
def w566471 (E : IntermediateField Ω L) (f : ∀ O : ValuationSubring L, O.ValueGroup) : Prop :=
  ∃ (l : ℕ) (s : Fin l → L), s ≠ 0 ∧ (∀ i, s i ∈ E) ∧ ∀ O, w874281 O s = f O
variable {E : IntermediateField Ω L}
theorem w566471.v376620 {a : ι → L} (h0 : a ≠ 0) (h : ∀ i, a i ∈ E) : w566471 E (w874281 · a) :=
  ⟨_, a ∘ (Fintype.equivFin ι).symm, fun e => h0 (_root_.funext fun i => by simpa using congrFun e (Fintype.equivFin ι i)),
    fun _ => h _, fun O => w704364 O a _⟩
theorem w566471.mul {f f'} (h : w566471 E f) (h' : w566471 E f') : w566471 E fun O => f O * f' O := by
  obtain ⟨_, a, a1, a2, a3⟩ := h
  obtain ⟨_, b, w747348, w583709, w462446⟩ := h'
  simpa only [w985791.w524132.w354526, a3, w462446] using w566471.v376620 (w985791.w524132.w666979 a1 w747348) fun p => mul_mem (a2 p.1) (w583709 p.2)
theorem w566471.v122109 : w566471 E fun _ => 1 := ⟨1, 1, one_ne_zero, fun _ => one_mem _, fun O => by simp [w874281]⟩
theorem w566471.pow {f} (h : w566471 E f) (n : ℕ) : w566471 E fun O => f O ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using w566471.v122109
  | succ n ih => simpa only [pow_succ] using ih.mul h
omit [Fintype ι] in
theorem w566471.v227210 {f : ι → ∀ O : ValuationSubring L, O.ValueGroup} (h : ∀ i, w566471 E (f i)) (s : Finset ι) :
    w566471 E fun O => ∏ i ∈ s, f i O := by
  induction s using Finset.cons_induction with
  | empty => exact w566471.v122109
  | cons i s hi ih => simpa only [Finset.prod_cons] using (h i).mul ih
theorem w566471.opt {a : ι → L} (h : ∀ i, a i ∈ E) : w566471 E fun O => max 1 (w874281 O a) := by
  simpa only [w275851] using w566471.v376620 (E := E) (a := fun o : Option ι => o.elim 1 a) (fun e => one_ne_zero (congrFun e none))
    (by rintro (_ | i); exacts [one_mem _, h i])
end

variable {σ : w816080} {ι : Type} [Fintype ι]
theorem w712241 (a : ι → σ.Q) : w985791.w524132.w231710 σ (fun O => max 1 (w874281 O a)) (σ.w868153 fun o : Option ι => o.elim 1 a) :=
  ⟨_, inferInstance, _, fun e => one_ne_zero (congrFun e none), fun O => w275851 O a, le_rfl⟩
theorem w589352 {O : ValuationSubring σ.Q} (h : Over w687479 O) (q : ℚ) : (q : σ.Q) ∈ O := by simpa using h q
theorem w684827 {x : ι → σ.Q} {i} (h : x i = 1) (j) : σ.w868153 ![1, x j] ≤ σ.w868153 x := by
  simpa using σ.w159508 ![1, x j] x (fun e => one_ne_zero (congrFun e 0)) 1 1 one_ne_zero fun O _ => by
    rw [map_one, one_mul, pow_one, pow_one]
    exact Finset.sup_le (Fin.forall_fin_two.2 ⟨fun _ => (congrArg O.valuation h).ge.trans (w277953 O x i),
      fun _ => w277953 O x j⟩)
theorem w994914 {x : ι → σ.Q} (h : ∀ i, ∃ q : ℚ, x i = q) : σ.w868153 x = 0 := by
  rcases eq_or_ne x 0 with rfl | x0
  · exact σ.w130340 0
  simpa using σ.w159508 x x x0 1 0 one_ne_zero fun O hO => by
    rw [map_one, one_mul, pow_one, pow_zero]
    exact Finset.sup_le fun i _ => (h i).elim fun q e => (O.valuation_le_one_iff _).2 (e ▸ w589352 hO q)
theorem v675756 {Ω : Type} [Field Ω] [CharZero Ω] [Algebra Ω σ.Q] (a : Ω) (hr : w816339 (algebraMap Ω σ.Q a)) (h : IsAlgebraic ℚ a) :
    a ∈ (⊥ : IntermediateField ℚ Ω) := by
  have h1 : IsAlgebraic w687479 (algebraMap Ω σ.Q a) :=
    h.ringHom_of_comp_eq (Rat.castHom w687479) (algebraMap Ω σ.Q) (RingHom.injective _) (RingHom.ext_rat _ _)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one _ _
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h1.isIntegral))
  obtain ⟨i, h2, q, h3⟩ := ((σ.w704601 c).and hr).exists
  refine IntermediateField.mem_bot.2 ⟨q, (algebraMap Ω σ.Q).injective ?_⟩
  rw [← hc, h2] at h3
  rw [← hc, h3]
  simp

end
end w740347.w645496
