import P.M43977
import P.M29818
set_option autoImplicit false

noncomputable section
namespace w258468.w379224.C
open IntermediateField Set Module Submodule w803620
open w955610 (Over)
open w740347.w196953.J (w707046)
section
variable {L S : Type} [Field L] [Field S] {O : ValuationSubring L} {φ : O →+* S} {f f' : L} {r r' : S}
def rel (φ : O →+* S) (f : L) (r : S) : Prop := ∃ h, φ ⟨f, h⟩ = r
theorem rel.add (h : rel φ f r) (h' : rel φ f' r') : rel φ (f + f') (r + r') :=
  ⟨add_mem h.1 h'.1, (φ.map_add ⟨f, h.1⟩ ⟨f', h'.1⟩).trans (by rw [h.2, h'.2])⟩
theorem rel.mul (h : rel φ f r) (h' : rel φ f' r') : rel φ (f * f') (r * r') :=
  ⟨mul_mem h.1 h'.1, (φ.map_mul ⟨f, h.1⟩ ⟨f', h'.1⟩).trans (by rw [h.2, h'.2])⟩
theorem rel.v480196 (h : rel φ f r) : rel φ (-f) (-r) := ⟨neg_mem h.1, (φ.map_neg ⟨f, h.1⟩).trans (by rw [h.2])⟩
theorem w575353 : rel φ 0 0 := ⟨zero_mem _, φ.map_zero⟩
theorem v385814 : rel φ 1 1 := ⟨one_mem _, φ.map_one⟩
theorem rel.v227210 {ι : Type} (s : Finset ι) {f : ι → L} {r : ι → S} (h : ∀ i, rel φ (f i) (r i)) : rel φ (∏ i ∈ s, f i) (∏ i ∈ s, r i) :=
  Finset.prod_hom_rel v385814 fun i _ _ => (h i).mul
theorem rel.pow (h : rel φ f r) (n : ℕ) : rel φ (f ^ n) (r ^ n) := by simpa using rel.v227210 (Finset.range n) fun _ => h
theorem rel.w145165 (h : rel φ f r) (h' : rel φ f r') : r = r' := h.2.symm.trans h'.2
theorem rel.val (l : IsLocalHom φ) (h : rel φ f r) (n : r ≠ 0) : O.valuation f = 1 :=
  (O.valuation_eq_one_iff ⟨f, h.1⟩).1 (l.map_nonunit _ (h.2.trans_ne n).isUnit)
theorem rel.v164908 (h : rel φ f r) (n : r ≠ 0) : f ≠ 0 := fun e => n (by subst e; exact h.w145165 w575353)
theorem rel.v308409 (l : IsLocalHom φ) (h : rel φ f r) (n : r ≠ 0) : rel φ f⁻¹ r⁻¹ := by
  have m : f⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h.val l n, inv_one])
  have := h.mul ⟨m, rfl⟩
  rw [mul_inv_cancel₀ (h.v164908 n)] at this
  exact ⟨m, eq_inv_of_mul_eq_one_right (this.w145165 v385814)⟩
theorem w943880 {G : Set L} : r ∈ v163401 φ G ↔ ∃ f ∈ G, rel φ f r := ⟨fun ⟨g, a, b⟩ => ⟨g, a, g.2, b⟩, fun ⟨g, a, b, c⟩ => ⟨⟨g, b⟩, a, c⟩⟩

theorem w553883 {k σ τ : Type} [Field k] [Algebra k L] [Algebra k S] (l : IsLocalHom φ) (c : ∀ c, rel φ (algebraMap k L c) (algebraMap k S c))
    {u : σ → L} {i : σ} (t : IsTranscendenceBasis k u) (v : O.valuation (u i) < 1) (ε : {j // j ≠ i} ≃ τ) {w : τ → S}
    (h : ∀ j, rel φ (u j.1) (w (ε j))) (a : AlgebraicIndependent k w) : w220459 k O u i := by
  refine ⟨t, v, fun P n m => ?_⟩
  obtain ⟨Q, rfl⟩ := P.exists_rename_eq_of_vars_subset_range (Subtype.val : {j // j ≠ i} → σ) Subtype.val_injective
    fun j p => ⟨⟨j, fun e => m (e ▸ p)⟩, rfl⟩
  rw [MvPolynomial.aeval_rename]
  refine rel.val (r := MvPolynomial.aeval (w ∘ ε) Q) l ?_ fun e => n (by
    rw [(a.comp ε ε.injective).eq_zero_of_aeval_eq_zero Q e, map_zero])
  clear n m
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using c a
  | add p q a b => simpa using a.add b
  | mul_X p j a => simpa using a.mul (h j)

theorem w802162 {ι : Type} [Fintype ι] {p q : ι → L} {γ : ι → O.ValueGroup} (n : ∀ i, q i ≠ 0)
    (h : ∀ i, O.valuation (p i) ≤ γ i ∧ O.valuation (q i) ≤ γ i) : O.valuation (∏ i, q i) * ht (fun i => p i * (q i)⁻¹) O ≤ ∏ i, γ i := by
  classical
  have z : 0 < O.valuation (∏ i, q i) := (Valuation.pos_iff _).2 (Finset.prod_ne_zero_iff.2 fun i _ => n i)
  refine (le_div_iff₀' z).1 (max_le ((le_div_iff₀' z).2 ?_) (Finset.sup_le fun i m => (le_div_iff₀' z).2 ?_))
  · rw [mul_one, map_prod]
    exact Finset.prod_le_prod' fun i _ => (h i).2
  · rw [← map_mul, ← Finset.mul_prod_erase _ _ m, ← Finset.mul_prod_erase _ _ m, mul_right_comm, mul_left_comm (q i),
      mul_inv_cancel₀ (n i), mul_one, map_mul, map_prod]
    exact mul_le_mul' (h i).1 (Finset.prod_le_prod' fun i _ => (h i).2)

def Le (𝒱 : Set (ValuationSubring L)) (I : ValuationSubring L) (y : L) (c : ℕ) (f : L) : Prop :=
  (∀ U ∈ 𝒱, f ∈ U) ∧ I.valuation f ≤ I.valuation y ^ c

theorem den (l : IsLocalHom φ) {𝒱 : Set (ValuationSubring L)} {I : ValuationSubring L} {y : L} (o : 1 ≤ I.valuation y) {ι : Type} [Fintype ι]
    {x : ι → S} (h : ∀ i, x i ∈ Subfield.closure {r | ∃ c f, Le 𝒱 I y c f ∧ rel φ f r}) : ∃ (e : ℕ) (q : L) (r : S) (z : ι → O),
      φ ∘ z = x ∧ r ≠ 0 ∧ rel φ q r ∧ ∀ c d f, (∀ U ∈ 𝒱, U.valuation f ≤ ht (fun i => (z i : L)) U ^ d) →
        I.valuation f ≤ I.valuation y ^ c * ht (fun i => (z i : L)) I ^ d → Le 𝒱 I y (e * d + c) (q ^ d * f) := by
  have w097175 : ∀ {c c' f}, Le 𝒱 I y c f → c ≤ c' → Le 𝒱 I y c' f := fun a b => ⟨a.1, a.2.trans (pow_le_pow_right' o b)⟩
  have w702372 : Le 𝒱 I y 0 0 := ⟨fun _ _ => zero_mem _, by simp⟩
  have l1 : Le 𝒱 I y 0 1 := ⟨fun _ _ => one_mem _, by simp⟩
  let A : Subring S :=
    { carrier := {r | ∃ c f, Le 𝒱 I y c f ∧ rel φ f r}
      mul_mem' := fun ⟨c, f, a, b⟩ ⟨c', f', a', b'⟩ => ⟨c + c', f * f', ⟨fun U m => mul_mem (a.1 U m) (a'.1 U m), by
        rw [map_mul, pow_add]; exact mul_le_mul' a.2 a'.2⟩, b.mul b'⟩
      one_mem' := ⟨0, 1, l1, v385814⟩
      add_mem' := fun ⟨c, f, a, b⟩ ⟨c', f', a', b'⟩ => ⟨c + c', f + f', ⟨fun U m => add_mem (a.1 U m) (a'.1 U m),
        Valuation.map_add_le _ (w097175 a le_self_add).2 (w097175 a' le_add_self).2⟩, b.add b'⟩
      zero_mem' := ⟨0, 0, w702372, w575353⟩
      neg_mem' := fun ⟨c, f, a, b⟩ => ⟨c, -f, ⟨fun U m => neg_mem (a.1 U m), by simpa using a.2⟩, b.v480196⟩ }
  have : ∀ i, ∃ c p q r, Le 𝒱 I y c p ∧ Le 𝒱 I y c q ∧ r ≠ 0 ∧ rel φ q r ∧ rel φ (p * q⁻¹) (x i) := fun i => by
    obtain ⟨s, a, t, b, e⟩ := Subfield.mem_closure_iff.1 (h i)
    obtain ⟨c, p, a, a'⟩ := A.closure_eq.le a
    obtain ⟨c', q, b, b'⟩ := A.closure_eq.le b
    by_cases z : t = 0
    · exact ⟨0, 0, 1, 1, w702372, l1, one_ne_zero, v385814, by rw [← e, z, div_zero, zero_mul]; exact w575353⟩
    · exact ⟨c + c', p, q, t, w097175 a le_self_add, w097175 b le_add_self, z, b', by rw [← e, div_eq_mul_inv]; exact a'.mul (b'.v308409 l z)⟩
  choose c p q r a b n s t using this
  have n' := fun i => (s i).v164908 (n i)
  refine ⟨∑ i, c i, ∏ i, q i, _, fun i => ⟨_, (t i).1⟩, funext fun i => (t i).2, Finset.prod_ne_zero_iff.2 fun i _ => n i,
    rel.v227210 _ s, fun c' d f g g' => ⟨fun U m => (U.valuation_le_one_iff _).1 ?_, ?_⟩⟩
  · have := w802162 (O := U) (γ := fun _ => 1) n' fun i => ⟨(U.valuation_le_one_iff _).2 ((a i).1 U m), (U.valuation_le_one_iff _).2 ((b i).1 U m)⟩
    rw [map_mul, map_pow]
    exact (mul_le_mul_right (g U m) _).trans (by rw [← mul_pow]; exact pow_le_one' (by simpa using this) d)
  · have := w802162 (O := I) n' fun i => ⟨(a i).2, (b i).2⟩
    rw [Finset.prod_pow_eq_pow_sum] at this
    rw [map_mul, map_pow, pow_add, pow_mul]
    refine (mul_le_mul_right g' _).trans ?_
    rw [mul_left_comm, ← mul_pow, mul_comm]
    exact mul_le_mul_left (pow_le_pow_left' this d) _
end

section
variable {k₀ k L M σ : Type} [Field k₀] [Field k] [Field L] [Field M] [Algebra k L] [Algebra L M] [Algebra k M] [IsScalarTower k L M]
theorem v795964 (h : v021549 k L) : ∃ t : Finset L, IsTranscendenceBasis k (Subtype.val : t → L) := by
  obtain ⟨T, e⟩ := h
  have : Algebra.IsAlgebraic (Algebra.adjoin k (T : Set L)) L := isAlgebraic_adjoin_iff_top.1
    ⟨fun x => isAlgebraic_algebraMap (⟨x, e.ge mem_top⟩ : adjoin k (T : Set L))⟩
  obtain ⟨t, a, b⟩ := exists_isTranscendenceBasis_subset (R := k) (T : Set L)
  lift t to Finset L using T.finite_toSet.subset a
  exact ⟨t, b⟩
theorem w844369 (h : v021549 k L) (h' : v021549 L M) : v021549 k M :=
  have := fg_top_iff.1 h
  have := fg_top_iff.1 h'
  fg_top_iff.2 (Algebra.EssFiniteType.comp k L M)
theorem w200422 {τ : Type} {x : σ → L} {x' : τ → L} (h : IsTranscendenceBasis k x) (e : τ ≃ σ) (a : ∀ i, x' i = x (e i)) :
    IsTranscendenceBasis k x' := funext a ▸ (isTranscendenceBasis_equiv e).2 h
theorem v439092 {y : M} (t : Transcendental L y) (a : adjoin L {y} = ⊤) {u : σ → L} (h : IsTranscendenceBasis k u) :
    v021549 L M ∧ IsTranscendenceBasis k (Option.elim · y (algebraMap L M ∘ u)) := by
  have b : IsTranscendenceBasis L fun _ : Unit => y := (algebraicIndependent_unique_type_iff.2 t).isTranscendenceBasis_iff_isAlgebraic.2
    (isAlgebraic_adjoin_iff_top.1 ⟨fun x => isAlgebraic_algebraMap (⟨x, by rw [range_const, a]; trivial⟩ : adjoin L (range fun _ : Unit => y))⟩)
  exact ⟨⟨{y}, by rw [Finset.coe_singleton, a]⟩, w200422 (h.sumElim_comp b) ((Equiv.optionEquivSumPUnit σ).trans (Equiv.sumComm _ _))
    (by rintro (_ | _) <;> rfl)⟩
omit [Algebra k L] [Algebra k M] [IsScalarTower k L M] in
theorem v081207 {y : M} (t : Transcendental L y) (a : adjoin L {y} = ⊤) {c : L} (n : c ≠ 0) :
    Transcendental L (algebraMap L M c * y) ∧ adjoin L {algebraMap L M c * y} = ⊤ := by
  have e : y = algebraMap L M c⁻¹ * (algebraMap L M c * y) := by rw [map_inv₀, inv_mul_cancel_left₀ ((map_ne_zero _).2 n)]
  refine ⟨fun h => t (e ▸ (isAlgebraic_algebraMap _).mul h), top_unique (a.ge.trans (adjoin_simple_le_iff.2 ?_))⟩
  nth_rw 2 [e]
  exact mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self _ _)
variable [Fintype σ] [DecidableEq σ]
theorem w376662 {X : M} {u : σ → M} {D : Option σ → Derivation k M M} (h : w387038 (k := k) (Option.elim · X u) D) (i : σ) :
    w707046 D (Option.elim · (u i * X) u) = u i := by
  have a : D none X = 1 := (h.dual none none).trans (if_pos rfl)
  have b : D none (u i) = 0 := (h.dual none (some i)).trans (if_neg (by simp))
  rw [w707046, show (Matrix.of fun a b => D a (Option.elim b (u i * X) u)) = Matrix.updateCol 1 none fun a => D a (u i * X) from ?_,
    ← Matrix.cramer_apply, Matrix.cramer_one]
  · simp [a, b]
  · ext a (_ | j)
    · simp
    · rw [Matrix.updateCol_ne (by simp), Matrix.one_apply]
      exact h.dual a (some j)
theorem v675756 [CharZero k] (w269440 : w866873) {u : σ → L} {E : σ → Derivation k L L} (h : w387038 (k := k) u E) {O : ValuationSubring L} {i : σ} (d : w220459 k O u i)
    (p : w369767 O (u i)) {μ a : ℕ} (z : μ = 0) {G : Set L} (hG : ∀ g ∈ G, w927134 k O → ¬ (∀ a, w588642 E O 1 a 1) → w588642 E O a (g * u i ^ (a - a ⌈/⌉ μ)) 1)
    {g : L} (m : g ∈ span k G) : u i ^ a * g ∈ O := by
  obtain ⟨r, -, -, -, s, -⟩ := w269440 k L h.fg σ O u i d
  have o := (Valuation.pos_iff O.valuation).2 p.1
  have t : ∀ a g, w588642 E O a g 1 → O.valuation g ≤ 1 := fun a g ⟨v, b, c⟩ => by
    have := p.2.2 _ ((s E h v).2 b)
    rw [map_mul, mul_le_iff_le_one_left o] at this
    exact c.trans (by rw [one_mul]; exact pow_le_one' this a)
  induction m using span_induction with
  | mem g m =>
    have := t _ _ (hG g m r fun n => p.2.1.not_ge ((inv_le_one₀ o).1 ((map_inv₀ _ _).symm.trans_le (t _ _ (n _)))))
    rwa [z, ceilDiv_zero, Nat.sub_zero, mul_comm, O.valuation_le_one_iff] at this
  | zero => simp
  | add _ _ _ _ b c => rw [mul_add]; exact add_mem b c
  | smul c _ _ b => rw [Algebra.smul_def, mul_left_comm]; exact mul_mem (r.2 c) b
omit [Fintype σ] [DecidableEq σ]
theorem w857491 {g : σ → L} (Y : M) {J : ℕ} {p : L} (h : p ∈ v657442 k g ^ J) :
    algebraMap L M p * Y ^ J ∈ span k (insert 1 (range fun j => algebraMap L M (g j) * Y)) ^ J := by
  induction h using Submodule.pow_induction_on_left' with
  | algebraMap r => rw [pow_zero, pow_zero, mul_one, ← IsScalarTower.algebraMap_apply]; exact Submodule.algebraMap_mem r
  | add x y i _ _ a b => rw [map_add, add_mul]; exact add_mem a b
  | mem_mul x m i y _ a =>
    rw [map_mul, pow_succ', pow_succ', mul_mul_mul_comm]
    have : v657442 k g ≤ Submodule.comap (LinearMap.mulRight k Y ∘ₗ (IsScalarTower.toAlgHom k L M).toLinearMap)
        (span k (insert 1 (range fun j => algebraMap L M (g j) * Y))) :=
      span_le.2 (range_subset_iff.2 fun j => subset_span (mem_insert_of_mem _ ⟨j, rfl⟩))
    exact Submodule.mul_mem_mul (this m) a
theorem gen {X : M} (t : Transcendental L X) (a : adjoin L {X} = ⊤) {b : σ → L} (n : b ≠ 0) (g : w194778 k (range b)) {c : L} (c0 : c ≠ 0) {w : ℕ}
    {F : Subfield M} (h : ∀ c, algebraMap k M c ∈ F) (h₁ : ∀ j, algebraMap L M (b j) * X ^ w ∈ F) (h₂ : algebraMap L M c * X ^ (w + 1) ∈ F) (x : M) : x ∈ F := by
  have w214124 : X ≠ 0 := fun e => t (e ▸ isAlgebraic_zero)
  have s : ∀ r, algebraMap L M r ∈ F := fun r => (g.ge.trans (adjoin_le_iff.2 ?_) : ⊤ ≤ (F.comap (algebraMap L M)).toIntermediateField
    fun c => show algebraMap L M _ ∈ F from IsScalarTower.algebraMap_apply k L M c ▸ h c) mem_top
  · obtain ⟨j, e⟩ := Function.ne_iff.1 n
    refine (a.ge.trans (adjoin_simple_le_iff.2 ?_) : ⊤ ≤ F.toIntermediateField s) mem_top
    have := (map_ne_zero (algebraMap L M)).2 c0
    have : algebraMap L M (b j) ≠ 0 := (map_ne_zero _).2 e
    show X ∈ F
    convert div_mem (mul_mem h₂ (s (b j))) (mul_mem (h₁ j) (s c)) using 1
    field_simp
    ring
  · rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨j', rfl⟩, rfl⟩
    show algebraMap L M (b j / b j') ∈ F
    rw [map_div₀, ← mul_div_mul_right _ _ (pow_ne_zero w w214124)]
    exact div_mem (h₁ j) (h₁ j')

variable {S S' τ : Type} [Field S] [Field S'] [Algebra k S] [Algebra S S'] [Algebra k S'] [IsScalarTower k S S'] {O : ValuationSubring L} {φ : O →+* S}
  {O' : ValuationSubring M} {φ' : O' →+* S'} {X : M} {X' : S'} (c : ∀ c, rel φ (algebraMap k L c) (algebraMap k S c))
  (up : ∀ f r, rel φ f r → rel φ' (algebraMap L M f) (algebraMap S S' r)) (x : rel φ' X X')
include c up
theorem v015092 (a : k) : rel φ' (algebraMap k M a) (algebraMap k S' a) := by
  rw [IsScalarTower.algebraMap_apply k L M, IsScalarTower.algebraMap_apply k S S']
  exact up _ _ (c a)
include x
omit c [Algebra k L] [Algebra k M] [IsScalarTower k L M] [Algebra k S] [Algebra k S'] [IsScalarTower k S S'] [Field k] in
theorem v454453 {π g : L} {r : S} {a : ℕ} (h : rel φ (π ^ a * g) r) : rel φ' (algebraMap L M g * (algebraMap L M π * X) ^ a) (algebraMap S S' r * X' ^ a) := by
  convert (up _ _ h).mul (x.pow a) using 1
  rw [map_mul, map_pow]
  ring
omit [Algebra k S'] [IsScalarTower k S S'] in
theorem w455305 {π : L} {R : ℕ → Submodule k L} (h : ∀ a, ∀ g ∈ R a, π ^ a * g ∈ O) {e : ℕ} {f : M}
    (m : f ∈ span k {f | ∃ a ≤ e, ∃ g ∈ R a, f = algebraMap L M g * (algebraMap L M π * X) ^ a}) :
    ∃ P : Polynomial S, rel φ' f (P.aeval X') ∧ ∀ a, ∃ g ∈ R a, rel φ (π ^ a * g) (P.coeff a) := by
  have z : ∀ a, ∃ g ∈ R a, rel φ (π ^ a * g) 0 := fun a => ⟨0, zero_mem _, by rw [mul_zero]; exact w575353⟩
  induction m using span_induction with
  | mem f m =>
    obtain ⟨a, -, g, m, rfl⟩ := m
    refine ⟨.monomial a (φ ⟨_, h a g m⟩), by rw [Polynomial.aeval_monomial]; exact v454453 up x ⟨_, rfl⟩, fun a' => ?_⟩
    rw [Polynomial.coeff_monomial]
    split_ifs with q
    · exact q ▸ ⟨g, m, _, rfl⟩
    · exact z a'
  | zero => exact ⟨0, by simpa using w575353, z⟩
  | add _ _ _ _ p q =>
    obtain ⟨P, p, p'⟩ := p
    obtain ⟨Q, q, q'⟩ := q
    refine ⟨P + Q, by rw [map_add]; exact p.add q, fun a => ?_⟩
    obtain ⟨g, m, s⟩ := p' a
    obtain ⟨g', m', s'⟩ := q' a
    exact ⟨g + g', add_mem m m', by rw [mul_add, Polynomial.coeff_add]; exact s.add s'⟩
  | smul d _ _ p =>
    obtain ⟨P, p, p'⟩ := p
    refine ⟨.C (algebraMap k S d) * P, ?_, fun a => ?_⟩
    · rw [map_mul, Polynomial.aeval_C, Algebra.smul_def, IsScalarTower.algebraMap_apply k L M]
      exact (up _ _ (c d)).mul p
    · obtain ⟨g, m, s⟩ := p' a
      exact ⟨d • g, smul_mem _ d m, by rw [Polynomial.coeff_C_mul, Algebra.smul_def, mul_left_comm]; exact (c d).mul s⟩

theorem w281695 (w676138 : w846000) (w072722 : w243048) [CharZero k₀] [CharZero k] [Algebra k₀ k] [Algebra k₀ M] [Algebra k₀ S'] [IsScalarTower k₀ k M] [IsScalarTower k₀ k S']
    [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {β : Type} [Fintype β] [DecidableEq β] {s : β → k} (g : v021549 k₀ k) (hs : IsTranscendenceBasis k₀ s)
    (l : IsLocalHom φ') (t : Transcendental L X) (a : adjoin L {X} = ⊤) (t' : Transcendental S X') (a' : adjoin S {X'} = ⊤) {u : σ → L} {i : σ}
    {E : σ → Derivation k L L} (ε : {j // j ≠ i} ≃ τ) {w : τ → S} {Δ : τ → Derivation k S S} (f : w387038 (k := k) u E) (f' : w387038 (k := k) w Δ)
    (p : w369767 O' (algebraMap L M (u i))) (h : ∀ j, rel φ (u j.1) (w (ε j))) :
    ∃ (D : _) (D' : _) (u' : β ⊕ Option σ → M) (E' : _) (Δ' : _) (ε' : {j // j ≠ Sum.inr (some i)} ≃ β ⊕ Empty ⊕ Option τ),
      let w' := Sum.elim (algebraMap k S' ∘ s) (Sum.elim Empty.elim (algebraMap S' S' ∘ (Option.elim · X' (algebraMap S S' ∘ w))))
      w387038 (k := k) (Option.elim · (algebraMap L M (u i) * X) (algebraMap L M ∘ u)) D ∧ w387038 (k := k) (Option.elim · X' (algebraMap S S' ∘ w)) D' ∧
      w387038 (k := k₀) u' E' ∧ w387038 (k := k₀) w' Δ' ∧ w220459 k₀ O' u' (.inr (some i)) ∧ u' (.inr (some i)) = algebraMap L M (u i) ∧ (∀ j, rel φ' (u' j.1) (w' (ε' j))) ∧
      ∀ U Θ, w927134 k U → (∀ g, w588642 D U 1 g 1 → U.valuation g ≤ U.valuation Θ) → w927134 k₀ U ∧ ∀ g, w588642 E' U 1 g 1 → U.valuation g ≤ U.valuation (algebraMap L M (u i) * Θ) := by
  have q := v081207 t a ((map_ne_zero _).1 p.1)
  have c1 := v439092 t a f.tb
  have c2 := v439092 q.1 q.2 f.tb
  have w915672 := v439092 t' a' f'.tb
  have g1 := w844369 f.fg c1.1
  have w731638 := w844369 f'.fg w915672.1
  have w747348 := w200422 (x' := Sum.elim (algebraMap k M ∘ s) (Option.elim · X (algebraMap L M ∘ u))) (hs.sumElim_comp c1.2) (Equiv.sumComm _ _) (by rintro (_ | _) <;> rfl)
  have w462446 := w200422 (x' := Sum.elim (algebraMap k S' ∘ s) (Sum.elim Empty.elim (algebraMap S' S' ∘ (Option.elim · X' (algebraMap S S' ∘ w)))))
    (hs.sumElim_comp w915672.2) (((Equiv.refl β).sumCongr (Equiv.emptySum _ _)).trans (Equiv.sumComm _ _)) (by rintro (_ | ⟨⟨⟩⟩ | _) <;> rfl)
  obtain ⟨D₁, d1, -⟩ := (w676138 k M g1 _ _ c1.2).1
  obtain ⟨⟨D, d, -⟩, ch⟩ := w676138 k M g1 _ _ c2.2
  obtain ⟨D', d', -⟩ := (w676138 k S' w731638 _ _ w915672.2).1
  obtain ⟨E', e', -⟩ := (w676138 k₀ M (w844369 g g1) _ _ w747348).1
  obtain ⟨Δ', δ', -⟩ := (w676138 k₀ S' (w844369 g w731638) _ _ w462446).1
  let γ : β ⊕ Empty ⊕ Option τ → {j : β ⊕ Option σ // j ≠ .inr (some i)} := Sum.elim (fun b => ⟨.inl b, by simp⟩)
    (Sum.elim Empty.elim fun o => ⟨.inr (o.map fun t => (ε.symm t).1), by cases o <;> simp [(ε.symm _).2]⟩)
  have bi : Function.Bijective γ := ⟨by rintro (_ | ⟨⟨⟩⟩ | _ | _) (_ | ⟨⟨⟩⟩ | _ | _) <;> simp [γ, Subtype.val_inj], by
    rintro ⟨b | _ | j, n⟩
    exacts [⟨.inl b, rfl⟩, ⟨.inr (.inr none), rfl⟩, ⟨.inr (.inr (some (ε ⟨j, fun e => n (e ▸ rfl)⟩))), by simp [γ]⟩]⟩
  have r : ∀ j, rel φ' (Sum.elim (algebraMap k M ∘ s) (Option.elim · X (algebraMap L M ∘ u)) j.1) (Sum.elim (algebraMap k S' ∘ s)
      (Sum.elim Empty.elim (algebraMap S' S' ∘ (Option.elim · X' (algebraMap S S' ∘ w)))) ((Equiv.ofBijective γ bi).symm j)) := fun j => by
    obtain ⟨j, rfl⟩ := bi.2 j
    rw [Equiv.ofBijective_symm_apply_apply]
    obtain (b | ⟨⟨⟩⟩ | _ | j) := j
    exacts [v015092 c up _, x, up _ _ (by simpa using h (ε.symm j))]
  refine ⟨D, D', _, E', Δ', _, d, d', e', δ', w553883 l (fun a => ?_) w747348 p.2.1 _ r w462446.1, rfl, r, fun U Θ o n => ⟨⟨o.1, fun a => ?_⟩, fun y m => ?_⟩⟩
  · rw [IsScalarTower.algebraMap_apply k₀ k M, IsScalarTower.algebraMap_apply k₀ k S']
    exact v015092 c up _
  · rw [IsScalarTower.algebraMap_apply k₀ k M]
    exact o.2 _
  obtain ⟨v, m, m'⟩ := ((w072722 k₀ k M _ _ _ E' D₁ .inr e' d1 (by rintro (b | j) n; exacts [⟨_, rfl⟩, (n ⟨j, rfl⟩).elim])).2 U o 1 y 1).1 m
  have j : w707046 D₁ (Option.elim · (algebraMap L M (u i) * X) (algebraMap L M ∘ u)) = algebraMap L M (u i) := w376662 d1 i
  rw [(ch _ D₁ d1).2 D d v, j, one_mul, pow_one, map_mul] at m'
  rw [map_mul]
  exact m'.trans (mul_le_mul_right (n _ ⟨v, m, by simp⟩) _)
end

theorem w785338 (k L : Type) [Field k] [Field L] [Algebra k L] : IsScalarTower k L (RatFunc L) ∧ Transcendental L (RatFunc.X : RatFunc L) ∧
    adjoin L {(RatFunc.X : RatFunc L)} = ⊤ := ⟨inferInstance, RatFunc.transcendental_X, RatFunc.adjoin_X⟩

theorem top {S S' : Type} [Field S] [Field S'] [Algebra S S'] {X : S'} (t : Transcendental S X) {P Q : Polynomial S} {p : S} {m J : ℕ}
    (h : P.aeval X = Q.aeval X * (algebraMap S S' p * (X ^ m) ^ J)) : Q.leadingCoeff * p = P.coeff (Q.natDegree + m * J) := by
  rw [transcendental_iff_injective.1 t (a₁ := P) (a₂ := Q * .C p * .X ^ (m * J)) (by simp [h, pow_mul, mul_assoc]),
    Polynomial.coeff_mul_X_pow, Polynomial.coeff_mul_C, Polynomial.leadingCoeff]
end w258468.w379224.C
