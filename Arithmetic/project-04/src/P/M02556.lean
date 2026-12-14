import P.M99259
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace w258468.w947626.Y
open MvPolynomial Set w756626
open Function (update update_eq_self Injective comp_update)
open E291425 (w687479)
open Fintype (card)
open scoped Classical
variable {K σ τ : Type} [Field K] [Algebra w687479 K] {g : ℕ}

theorem w392549 {z z' : σ → K} (h : w943200 g z z') (o : 1 ≤ g) {f : τ → σ} (i : f.Injective) : w943200 g (z ∘ f) (z' ∘ f) := fun P p => by
  simpa only [aeval_rename] using h _ (p.w876644 o i)
theorem w099961 {S : Set (τ → K)} (h : w673381 g S) (o : 1 ≤ g) {f : τ → σ} (i : f.Injective) : w673381 g {z : σ → K | z ∘ f ∈ S} :=
  fun _ _ s m => h _ _ (w392549 s o i) m
theorem w413520 {S : Set (σ → K)} (h : w673381 g S) : w673381 g Sᶜ := fun _ _ s m n => m (h _ _ s.symm n)
def w196953 (g : ℕ) (z : σ → K) (l : σ) : Prop := ∀ P, v071449 g P → aeval z P = 0 → ∀ z' : σ → K, (∀ i ≠ l, z' i = z i) → aeval z' P = 0

theorem v852754 (z : σ → K) (l : σ) (P : MvPolynomial σ w687479) (h : aeval z P ≠ 0) : {a | aeval (update z l a) P = 0}.Finite := by
  have e : ∀ a, Polynomial.eval a (aeval (update (fun i => Polynomial.C (z i)) l Polynomial.X) P) = aeval (update z l a) P := fun a => by
    have := comp_aeval_apply (update (fun i => Polynomial.C (z i)) l Polynomial.X) ((Polynomial.aeval a : Polynomial K →ₐ[K] K).restrictScalars w687479) P
    refine Eq.trans (by simp) (this.trans (congrArg (fun w => aeval w P) (_root_.funext fun i => ?_)))
    by_cases q : i = l
    · simp [q]
    · simp [q]
  refine (Polynomial.finite_setOfPred_isRoot (p := aeval (update (fun i => Polynomial.C (z i)) l Polynomial.X) P) fun n => h ?_).subset fun a m => (e a).trans m
  rw [← update_eq_self l z, ← e, n, Polynomial.eval_zero]

theorem w196953.fin {z : σ → K} {l : σ} (h : w196953 g z l) (f : {P : MvPolynomial σ w687479 | v071449 g P}.Finite) :
    ∃ E : Set K, E.Finite ∧ ∀ z' : σ → K, (∀ i ≠ l, z' i = z i) → z' l ∉ E → w943200 g z z' :=
  ⟨_, (f.subset fun P (m : P ∈ {P | v071449 g P ∧ aeval z P ≠ 0}) => m.1).biUnion fun P m => v852754 z l P m.2, fun z' a q P p =>
    ⟨fun e => h P p e z' a, fun e => by_contra fun r => q (mem_biUnion (show P ∈ {P | v071449 g P ∧ aeval z P ≠ 0} from ⟨p, r⟩)
      ((congrArg (fun w => aeval w P) (Function.eq_update_iff.2 ⟨rfl, a⟩)).symm.trans e))⟩⟩
theorem w873941 (h : 2 ≤ g) (i j : σ) : w673381 g {z : σ → K | z i = z j} := fun z z' s m => by
  have : v071449 g (X i - X j : MvPolynomial σ w687479) := ⟨(totalDegree_sub _ _).trans (by simp; omega), fun m => by
    simp only [coeff_sub, X, coeff_monomial]
    split_ifs
    exacts [by simpa using w845910 (by omega), by simpa using w649945 h, by simpa using w431187 (q := -1) h, by simpa using w845910 (by omega)]⟩
  simpa [sub_eq_zero] using (s _ this).1 (by simpa [sub_eq_zero] using m)

theorem v939934 [Finite σ] (A : Set (σ → K)) : {p ∈ A | ∃ f : MvPolynomial σ K, eval p f ≠ 0 ∧ {x ∈ A | eval x f ≠ 0}.Finite}.Finite := by
  let J : Ideal (MvPolynomial σ K) :=
    { carrier := {f | {x ∈ A | eval x f ≠ 0}.Finite}
      zero_mem' := by simp
      add_mem' := fun {a b} p q => (p.union q).subset fun x m => by_contra fun n => m.2 (by
        rw [map_add, not_not.1 fun r => n (.inl ⟨m.1, r⟩), not_not.1 fun r => n (.inr ⟨m.1, r⟩), add_zero])
      smul_mem' := fun c f p => p.subset fun x m => ⟨m.1, fun r => m.2 (by rw [smul_eq_mul, map_mul, r, mul_zero])⟩ }
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian J
  refine (s.finite_toSet.biUnion fun f m => (hs.le (Submodule.subset_span m) : f ∈ J)).subset fun p ⟨a, f, n, m⟩ => by_contra fun q => n ?_
  have : J ≤ RingHom.ker (eval p) := hs.ge.trans (Submodule.span_le.2 fun f m => by_contra fun r => q (mem_biUnion m ⟨a, r⟩))
  exact this m

theorem v709014 [Finite σ] (A : Set (σ → K)) {B : ℕ} (h1 : (vanishingIdeal K A).minimalPrimes.ncard ≤ B) (h2 : ∀ q ∈ (vanishingIdeal K A).minimalPrimes, w009786 B q)
    {q} (hq : q ∈ (vanishingIdeal K A).minimalPrimes) : ∃ f : MvPolynomial σ K, f.totalDegree ≤ B * B ∧ (∃ p ∈ A, eval p f ≠ 0) ∧
      ∀ p ∈ A, eval p f ≠ 0 → q ≤ RingHom.ker (eval p) := by
  have fin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal K A)
  have pr : q.IsPrime := hq.1.1
  have : ∀ r ∈ (vanishingIdeal K A).minimalPrimes, ∃ f ∉ q, f.totalDegree ≤ B ∧ (r ≠ q → f ∈ r) := fun r m => by
    by_cases e : r = q
    · exact ⟨1, (Ideal.ne_top_iff_one q).1 pr.ne_top, by simp, fun n => (n e).elim⟩
    by_contra! n
    have le : r ≤ q := (le_of_eq (h2 r m)).trans (Ideal.span_le.2 fun f p => by_contra fun z => (n f z p.2).2 p.1)
    exact e (le.antisymm (hq.2 m.1 le))
  choose! f f1 f2 w207706 using this
  refine ⟨∏ r ∈ fin.toFinset, f r, (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun r m => f2 r (fin.mem_toFinset.1 m)).trans
    (Nat.mul_le_mul_right B ((ncard_eq_toFinset_card _ fin).ge.trans h1))), by_contra fun n => ?_, fun p m n => ?_⟩
  · have : ∏ r ∈ fin.toFinset, f r ∈ q := hq.1.2 (mem_vanishingIdeal_iff.2 fun p m => by_contra fun z => n ⟨p, m, z⟩)
    obtain ⟨r, m, z⟩ := Ideal.IsPrime.prod_mem_iff.1 this
    exact f1 r (fin.mem_toFinset.1 m) z
  · have := RingHom.ker_isPrime (eval p : MvPolynomial σ K →+* K)
    obtain ⟨r, a, b⟩ := Ideal.exists_minimalPrimes_le (I := vanishingIdeal K A) (J := RingHom.ker (eval p)) fun P z => mem_vanishingIdeal_iff.1 z p m
    refine by_contra fun z => n ?_
    rw [map_prod]
    exact Finset.prod_eq_zero (fin.mem_toFinset.2 a) (b (w207706 r a fun e => z (e ▸ b)))

variable [Fintype σ] [Fintype τ]
theorem v010477 {D : ℕ} {A : MvPolynomial σ K} (h : A.totalDegree ≤ D) : ∃ c : (σ → Fin (D + 1)) → K, ∀ x, eval x A = ∑ w, c w * ∏ j, x j ^ (w j : ℕ) := by
  let e : (σ → Fin (D + 1)) → σ →₀ ℕ := fun w => Finsupp.equivFunOnFinite.symm fun j => (w j : ℕ)
  have i : Function.Injective e := fun v w z => _root_.funext fun j => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective z) j)
  refine ⟨fun w => A.coeff (e w), fun x => ?_⟩
  rw [eval_eq', Finset.sum_subset (s₂ := Finset.univ.image e) (fun d m => Finset.mem_image.2 ⟨fun j => ⟨d j, Nat.lt_succ_of_le
    ((monomial_le_degreeOf j m).trans ((degreeOf_le_totalDegree A j).trans h))⟩, Finset.mem_univ _, Finsupp.ext fun _ => rfl⟩)
    (fun d _ n => by rw [notMem_support_iff.1 n, zero_mul]), Finset.sum_image i.injOn]
  rfl

theorem w623496 {N : ℕ} (f : {P : MvPolynomial (σ ⊕ τ) w687479 | v071449 g P}.encard ≤ N) (x : σ → K) : ∃ b : τ → ℕ, (∀ l, b l ≤ N * g) ∧
    ∀ l, w196953 g (Sum.elim x fun l => (b l : K)) (.inr l) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap w687479 K).injective
  have fin := finite_of_encard_le_coe f
  let R : MvPolynomial (σ ⊕ τ) w687479 → MvPolynomial τ K := aeval (Sum.elim (fun i => C (x i)) X)
  have ev : ∀ P y, eval y (R P) = aeval (Sum.elim x y) P := fun P y => by
    have := comp_aeval_apply (Sum.elim (fun i => C (x i)) X) ((aeval y : MvPolynomial τ K →ₐ[K] K).restrictScalars w687479) P
    exact this.trans (congrArg (fun w => aeval w P) (_root_.funext (by rintro (i | i) <;> simp)))
  have dg : ∀ P, (R P).totalDegree ≤ P.totalDegree := fun P => by
    simp only [R]
    rw [aeval_def, eval₂_eq']
    refine totalDegree_finsetSum_le fun m h => (totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (?_ : _ ≤ m i)) ?_)
    · rcases i with i | i <;> simp
    · exact le_trans (by rw [Finsupp.sum_fintype _ _ fun _ => rfl]) (le_totalDegree h)
  let s := fin.toFinset.filter fun P => R P ≠ 0
  have n : ∏ P ∈ s, R P ≠ 0 := Finset.prod_ne_zero_iff.2 fun P m => (Finset.mem_filter.1 m).2
  have d : (∏ P ∈ s, R P).totalDegree ≤ N * g := by
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ g fun P m =>
      (dg P).trans (fin.mem_toFinset.1 (Finset.mem_filter.1 m).1).1).trans (Nat.mul_le_mul_right g ((Finset.card_filter_le _ _).trans ?_)))
    rwa [fin.encard_eq_coe_toFinset_card, Nat.cast_le] at f
  obtain ⟨y, w223984, y2⟩ : ∃ y : τ → K, (∀ l, y l ∈ (Finset.range (N * g + 1)).image (Nat.cast : ℕ → K)) ∧ eval y (∏ P ∈ s, R P) ≠ 0 := by
    by_contra! z
    refine n (eq_zero_of_eval_zero_at_prod_finset _ _ (fun l => ?_) z)
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ l).trans d)
  choose b w747348 w583709 using fun l => Finset.mem_image.1 (w223984 l)
  refine ⟨b, fun l => Nat.lt_succ_iff.1 (Finset.mem_range.1 (w747348 l)), fun l P p e z' a => ?_⟩
  rw [_root_.funext w583709] at e
  have : R P = 0 := by_contra fun z => y2 (by
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨fin.mem_toFinset.2 p, z⟩) ((ev P y).trans e))
  rw [show z' = Sum.elim x (z' ∘ .inr) from _root_.funext (by rintro (i | i); exacts [a _ Sum.inl_ne_inr, rfl]), ← ev, this, map_zero]

variable [IsAlgClosed K]
theorem w796031 (w296653 : w126738) (c : card σ + card τ ≤ g) {S : Set (σ ⊕ τ → K)} (h : w673381 g S) : w673381 (U 9 g) {z | ∃ w, Sum.elim z w ∈ S} :=
  fun z z' s ⟨w, m⟩ => ((w296653 K σ τ g c inferInstance).1 K z z' w s).imp fun _ r => h _ _ r m
theorem w032519 (w296653 : w126738) (c : card σ + 1 ≤ g) (l : σ) : w673381 (U 9 g) {z : σ → K | w196953 g z l} := fun z z' s m P p e w a' => by
  obtain ⟨a, r⟩ := (w296653 K σ Unit g c inferInstance).1 K z' z (fun _ => w l) s.symm
  have i : Injective (update (Sum.inl : σ → σ ⊕ Unit) l (.inr ())) := fun i j q => by
    by_cases u : i = l <;> by_cases v : j = l <;> simp_all
  have := w392549 r (by omega) i P p
  rw [comp_update, comp_update] at this
  exact (congrArg (fun w => aeval w P) (Function.eq_update_iff.2 ⟨rfl, a'⟩)).trans
    (this.2 (m P p ((s P (p.mono (w187501 9 g))).2 e) _ fun i n => Function.update_of_ne n _ _))
theorem w361913 (w455305 : w316072) (c : card σ ≤ g) : {P : MvPolynomial σ w687479 | v071449 g P}.encard ≤ U 1 g := (w455305 w687479 σ Empty g (by simpa using c)).2.2.2.1

theorem v537254 (w455305 : w316072) (w296653 : w126738) (c : card σ + card τ + card τ + 2 ≤ g) {S : Set (σ ⊕ τ → K)} (h : w673381 g S) : ∃ G : Finset τ → Set ((σ ⊕ τ) ⊕ τ → K), (∀ I, w673381 (U 18 g) (G I)) ∧
    (∀ I y b p, Sum.elim (Sum.elim y b) p ∈ G I → (Sum.elim y p ∈ S ∧ ∀ l ∈ I, p l = b l) ∧ {p | Sum.elim y p ∈ S ∧ ∀ l ∈ I, p l = b l}.Finite) ∧
    ∀ y, (∃ p, Sum.elim y p ∈ S) → ∃ (I : Finset τ) (b : τ → ℕ) (p : τ → K), (∀ l, b l ≤ U 10 g * U 9 g) ∧ Sum.elim (Sum.elim y fun l => (b l : K)) p ∈ G I := by
  let T : Finset τ → Set ((σ ⊕ τ) ⊕ τ → K) := fun I => {z | z ∘ Sum.map .inl id ∈ S ∧ ∀ l ∈ I, z (.inr l) = z (.inl (.inr l))}
  have t : ∀ I y b p, Sum.elim (Sum.elim y b) p ∈ T I ↔ Sum.elim y p ∈ S ∧ ∀ l ∈ I, p l = b l := fun I y b p =>
    and_congr_left' (by rw [Sum.elim_comp_map]; rfl)
  have d : ∀ I, w673381 (U 9 g) {x | ∃ p, Sum.elim x p ∈ T I} ∧ w673381 g (T I) := fun I =>
    have : w673381 g (T I) := fun z z' s m => ⟨w099961 h (by omega) (Sum.inl_injective.sumMap Function.injective_id) z z' s m.1,
      fun l q => w873941 (by omega) _ _ z z' s (m.2 l q)⟩
    ⟨w796031 w296653 (by rw [Fintype.card_sum]; omega) this, this⟩
  have u := w187501 9 g
  have u' : U 9 (U 9 g) ≤ U 18 g := w018871 le_rfl
  have u'' := w187501 9 (U 9 g)
  have f := w361913 (σ := σ ⊕ τ) (g := U 9 g) w455305 (by rw [Fintype.card_sum]; omega)
  refine ⟨fun I => {z ∈ T I | (∀ l, w196953 (U 9 g) (z ∘ .inl) (.inr l)) ∧ ∀ l ∉ I, ¬ ∃ p, Sum.elim (z ∘ .inl) p ∈ T (insert l I)}, fun I z z' s m => ?_,
    fun I y b p m => ⟨(t I y b p).1 m.1, ?_⟩, fun y n => ?_⟩
  · have s' := w392549 s (by omega) Sum.inl_injective
    exact ⟨(d I).2 z z' (s.v034485 (by omega)) m.1, fun l => w032519 w296653 (by rw [Fintype.card_sum]; omega) _ _ _ (s'.v034485 u') (m.2.1 l),
      fun l q => w413520 (d _).1 _ _ (s'.v034485 (by omega)) (m.2.2 l q)⟩
  · choose E e1 e2 using fun l => (m.2.1 l).fin (finite_of_encard_le_coe f)
    refine (Finite.pi' fun l => (e1 l).insert (b l)).subset fun p' q l => by_contra fun n => ?_
    have o : l ∉ I := fun o => n (.inl (q.2 l o))
    refine m.2.2 l o ((d _).1 _ _ (e2 l (Sum.elim y (update b l (p' l))) ?_ (by simpa using fun r => n (.inr r))).symm ⟨p', (t _ _ _ _).2 ⟨q.1, fun i r => ?_⟩⟩)
    · rintro (i | i) r
      exacts [rfl, Function.update_of_ne (fun w => r (congrArg _ w)) _ _]
    · rcases Finset.mem_insert.1 r with rfl | r
      · rw [Function.update_self]
      · rw [Function.update_of_ne (fun w => o (by rwa [← w])), q.2 i r]
  · obtain ⟨b, w747348, w583709⟩ := w623496 f y
    obtain ⟨I, -, m⟩ := Finite.exists_le_maximal (p := fun I => ∃ p, Sum.elim (Sum.elim y fun l => (b l : K)) p ∈ T I) (a := ∅)
      (n.imp fun p q => (t _ _ _ _).2 ⟨q, by simp⟩)
    obtain ⟨p, q⟩ := m.1
    exact ⟨I, b, p, fun l => (w747348 l).trans (by rw [w647801]), q, w583709, fun l o r => o (m.2 r (Finset.subset_insert l I) (Finset.mem_insert_self l I))⟩

def w586492 (s : ℕ) : ℕ := U 1 (2 * (U 9 s * U 9 s + 1) ^ s + s * (U 9 s * U 9 s) + 2 * s + 2)
def v321794 (s : ℕ) : ℕ := U 1 (U 27 (w586492 s) + U 10 (w586492 s) * U 9 (w586492 s) + 1)

theorem v044035 (w455305 : w316072) (w296653 : w126738) (w271994 : w955294) [Uncountable K] {s : ℕ} (S : Set (σ ⊕ τ → K)) (κ : σ → K) (c : card σ + card τ ≤ s) (h : w673381 s S)
    {q} (hq : q ∈ (vanishingIdeal K {p | Sum.elim κ p ∈ S}).minimalPrimes) : ∃ p, Sum.elim κ p ∈ S ∧ q ≤ w955610.w001567 K p ∧ ∀ l,
      ∃ P : MvPolynomial (Option σ) w687479, v071449 (v321794 s) P ∧ aeval (·.elim (p l) κ) P = 0 ∧ ∃ a' : K, aeval (·.elim a' κ) P ≠ 0 := by
  have i := (w271994 K τ σ s (by omega) inferInstance).1 S κ inferInstance h
  obtain ⟨f, f1, f2, w207706⟩ := v709014 _ i.1 (fun q m => (i.2 q (.inr m)).1) hq
  obtain ⟨c₀, hc⟩ := v010477 f1
  unfold v321794 w586492
  generalize U 9 s * U 9 s = D at c₀ hc ⊢
  have k : card (τ → Fin (D + 1)) ≤ (D + 1) ^ s := by simpa using Nat.pow_le_pow_right D.succ_pos (show card τ ≤ s by omega)
  have k' := Nat.mul_le_mul_right D (show card τ ≤ s by omega)
  have w603763 := ((w455305 K ((σ ⊕ (τ → Fin (D + 1))) ⊕ τ) (τ → Fin (D + 1)) (2 * (D + 1) ^ s + s * D + 2 * s + 2) (by simp only [Fintype.card_sum]; omega)).2.1
    (fun w => monomial (Finsupp.single (.inl (.inr w)) 1 + ∑ j, Finsupp.single (.inr j) (w j : ℕ)) 1) fun w => w229669 (by omega) (w649945 (by omega)) (by
      have := Finset.sum_le_card_nsmul Finset.univ (fun j => (w j : ℕ)) D fun j _ => (w j).is_le
      simp only [map_add, map_sum, Finsupp.degree_single]
      rw [smul_eq_mul, Finset.card_univ] at this
      omega)).1
  have u := w187501 1 (2 * (D + 1) ^ s + s * D + 2 * s + 2)
  generalize U 1 (2 * (D + 1) ^ s + s * D + 2 * s + 2) = g at w603763 u ⊢
  obtain ⟨G, w979360, G2, w792351⟩ := v537254 (K := K) (σ := σ ⊕ (τ → Fin (D + 1))) (τ := τ) (g := g) w455305 w296653 (by rw [Fintype.card_sum]; omega)
    (S := {z | z ∘ Sum.map .inl id ∈ S ∧ ∑ w, z (.inl (.inr w)) * ∏ j, z (.inr j) ^ (w j : ℕ) ≠ 0}) fun z z' r m =>
      ⟨w099961 (h.mono (by omega)) (by omega) (Sum.inl_injective.sumMap Function.injective_id) z z' r m.1, fun n => m.2 (by
        have := r _ w603763
        simp only [monomial_single_add, monomial_sum_one, ← X_pow_eq_monomial, map_sum, map_mul, map_prod, map_pow, aeval_X, pow_one] at this
        exact this.2 n)⟩
  simp only [mem_ofPred_eq, Sum.elim_comp_map, Function.comp_id, Sum.elim_inl, Sum.elim_inr] at G2 w792351
  obtain ⟨I, b, p, w747348, m⟩ := w792351 (Sum.elim κ c₀) (f2.imp fun p r => ⟨r.1, (hc p).symm.trans_ne r.2⟩)
  have a := (G2 _ _ _ _ m).1.1
  refine ⟨p, a.1, w207706 p a.1 ((hc p).trans_ne a.2), fun l => ?_⟩
  have u1 := w187501 18 g
  have w780697 := w187501 27 g
  have w991243 : U 9 (U 18 g) ≤ U 27 g := w018871 le_rfl
  let e : ((σ ⊕ (τ → Fin (D + 1))) ⊕ τ) ⊕ τ → Option (σ ⊕ τ) ⊕ (τ → Fin (D + 1)) ⊕ τ :=
    Sum.elim (Sum.elim (Sum.elim (fun i => .inl (some (.inl i))) fun w => .inr (.inl w)) fun j => .inl (some (.inr j))) fun j => .inr (.inr j)
  have w070244 : Injective e := by rintro (((i | i) | i) | i) (((j | j) | j) | j) <;> simp [e]
  have w221971 : ∀ (a : K) (w : (τ → Fin (D + 1)) ⊕ τ → K), Sum.elim (fun o : Option (σ ⊕ τ) => o.elim a (Sum.elim κ fun l => (b l : K))) w ∘ e =
      Sum.elim (Sum.elim (Sum.elim κ (w ∘ .inl)) fun l => (b l : K)) (w ∘ .inr) := fun a w => _root_.funext (by rintro (((i | i) | i) | i) <;> rfl)
  have W := w796031 (K := K) (g := U 18 g) w296653 (by simp only [Fintype.card_sum, Fintype.card_option]; omega)
    (S := {z | z ∘ e ∈ G I ∧ z (.inl none) = z (.inr (.inr l))}) fun z z' r m => ⟨w099961 (w979360 I) (by omega) w070244 z z' r m.1, w873941 (by omega) _ _ z z' r m.2⟩
  have w086941 : ¬ w196953 (U 27 g) (fun o : Option (σ ⊕ τ) => o.elim (p l) (Sum.elim κ fun l => (b l : K))) none := fun n => by
    obtain ⟨E, e1, e2⟩ := n.fin (finite_of_encard_le_coe (w361913 w455305 (by simp only [Fintype.card_sum, Fintype.card_option]; omega)))
    refine infinite_univ ((e1.union ((v939934 {p | Sum.elim κ p ∈ S ∧ ∀ l ∈ I, p l = b l}).image (· l))).subset fun a _ => or_iff_not_imp_left.2 fun o => ?_)
    obtain ⟨w, w247127, w187560⟩ := W _ _ ((e2 (·.elim a (Sum.elim κ fun l => (b l : K))) (by rintro (_ | i) r; exacts [(r rfl).elim, rfl]) o).v034485 w991243)
      ⟨Sum.elim c₀ p, (w221971 _ _).symm ▸ m, rfl⟩
    obtain ⟨r1, r2⟩ := G2 _ _ _ _ (w221971 _ _ ▸ w247127)
    exact ⟨w ∘ .inr, ⟨⟨r1.1.1, r1.2⟩, ∑ v, C (w (.inl v)) * ∏ j, X j ^ (v j : ℕ), by simpa using r1.1.2,
      r2.subset fun x y => ⟨⟨y.1.1, by simpa using y.2⟩, y.1.2⟩⟩, w187560.symm⟩
  simp only [w196953, not_forall] at w086941
  obtain ⟨P, w047994, w260135, z, w617143, w020316⟩ := w086941
  let φ : Option (σ ⊕ τ) → MvPolynomial (Option σ) w687479 := (·.elim (X none) (Sum.elim (fun i => X (some i)) fun j => C (b j : w687479)))
  have ev : ∀ a : K, aeval (·.elim a κ) (bind₁ φ P) = aeval (·.elim a (Sum.elim κ fun l => (b l : K))) P := fun a => by
    rw [aeval_bind₁]
    exact congrArg (fun w => aeval w P) (_root_.funext (by rintro (_ | i | i) <;> simp [φ]))
  refine ⟨bind₁ φ P, ((w455305 K (Option (σ ⊕ τ)) (Option σ) _ (by simp only [Fintype.card_sum, Fintype.card_option]; omega)).1 P (w047994.mono (by omega))).2.2.1 φ ?_,
    (ev _).trans w260135, z none, (ev _).trans_ne fun r => w020316 ((congrArg (fun w => aeval w P) (_root_.funext ?_)).trans r)⟩
  · rintro (_ | i | i)
    exacts [w913296 (by omega) _, w913296 (by omega) _, w907492 (by omega) (by simpa using w431187 (q := b i) (by have := w747348 i; omega))]
  · rintro (_ | i)
    exacts [rfl, w617143 _ (Option.some_ne_none i)]
end w258468.w947626.Y
