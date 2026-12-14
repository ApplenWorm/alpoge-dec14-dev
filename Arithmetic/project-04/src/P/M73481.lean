import P.M32657
import P.M36030
import P.M90400
import P.M99259
set_option autoImplicit false

noncomputable section
namespace w258468.w547169.Y
open MvPolynomial IntermediateField GT
open Set hiding inclusion
open w955610 (w001567)
theorem v236714 {k V R M : Type} [Field k] [AddCommGroup V] [AddCommGroup R] [AddCommGroup M] [Module k V] [Module k R] [Module k M] (f : V →ₗ[k] R) (g : V →ₗ[k] M)
    (h : LinearMap.ker f ≤ LinearMap.ker g) : ∃ e : R →ₗ[k] M, ∀ v, e (f v) = g v := by
  obtain ⟨e, q⟩ := LinearMap.exists_extend ((LinearMap.ker f).liftQ g h ∘ₗ f.quotKerEquivRange.symm.toLinearMap)
  exact ⟨e, fun v => (LinearMap.congr_fun q ⟨f v, v, rfl⟩).trans (congrArg ((LinearMap.ker f).liftQ g h) (f.quotKerEquivRange_symm_apply_image v _))⟩
variable {k K L μ σ ι : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] {N n : ℕ}
theorem w897614 [IsAlgClosed k] [Finite σ] {g : μ → MvPolynomial σ k} {P : MvPolynomial σ k} (h : ∀ x, (∀ i, eval x (g i) = 0) → eval x P = 0) {y : σ → K} (m : ∀ i, aeval y (g i) = 0) : aeval y P = 0 := by
  obtain ⟨r, q⟩ : P ∈ (Ideal.span (range g)).radical := (vanishingIdeal_zeroLocus_eq_radical (K := k) _).le fun x v => h x fun i => v _ (Ideal.subset_span ⟨i, rfl⟩)
  exact pow_eq_zero_iff'.1 ((map_pow _ P r).symm.trans ((Ideal.span_le (I := RingHom.ker (aeval y : MvPolynomial σ k →ₐ[k] K))).2 (range_subset_iff.2 m) q)) |>.1
variable (k) in
def v955376 (w : μ → L) (i : μ) : adjoin k (range w) := ⟨w i, subset_adjoin _ _ ⟨i, rfl⟩⟩
theorem top (w : μ → L) : adjoin k (range (v955376 k w)) = ⊤ := map_injective (adjoin k (range w)).val (by
  rw [adjoin_map, ← range_comp, ← AlgHom.fieldRange_eq_map, fieldRange_val]
  rfl)
theorem v704198 [Finite μ] (w : μ → L) : w803620.v021549 k (adjoin k (range w)) := (congrArg FG (top w)).mp (fg_adjoin_of_finite (finite_range _))
theorem v924429 (sub : w803620.w456900) [CharZero k] [Finite μ] [Algebra K L] [IsScalarTower k K L] {M : Type} [Field M] [Algebra k M] {v : μ → M} (t : adjoin k (range v) = ⊤) (φ : M →ₐ[k] L) (h : w909576 k M) :
    w909576 K (adjoin K (range (φ ∘ v))) := by
  have le : adjoin k (range v) ≤ ((adjoin K (range (φ ∘ v))).restrictScalars k).comap φ := adjoin_le_iff.2 (range_subset_iff.2 fun i => subset_adjoin K (range (φ ∘ v)) ⟨i, rfl⟩)
  let j : M →ₐ[k] adjoin K (range (φ ∘ v)) := φ.codRestrict ((adjoin K (range (φ ∘ v))).restrictScalars k).toSubalgebra fun x => le (t.ge mem_top)
  have e : adjoin K (range (v955376 K (φ ∘ v))) ≤ adjoin K (range j) := adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨v i, rfl⟩)
  exact sub k K _ M j h (v704198 _) ⟨fun x => isAlgebraic_algebraMap (⟨x, ((top _).ge.trans e) mem_top⟩ : adjoin K (range j))⟩
theorem w910061 (sub : w803620.w456900) (w401430 : w803620.w357598) [IsAlgClosed k] [CharZero k] [IsAlgClosed K] {g : μ → MvPolynomial (Fin N) k} (h : w803620.v893965.w685947 n {x | ∀ i, eval x (g i) = 0}) :
    w803620.v893965.w685947 n {x : Fin N → K | ∀ i, aeval x (g i) = 0} := by
  obtain ⟨L, _, _, ξ, a, b, _, e, w015032, w271599, rfl, nb, gen⟩ := h
  obtain ⟨L', _, _, _, _, j, fr⟩ := w401430.2 k _ (v704198 ξ) K
  have li := (w401430.1 k K L' _ j (v704198 ξ) (fun x q => mem_bot.2 (minpoly.mem_range_of_degree_eq_one k x (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible q.isIntegral)))) fr).2.1
  have v (P) : (aeval (v955376 k ξ) P : adjoin k (range ξ)) = aeval ξ P := comp_aeval_apply _ (adjoin k (range ξ)).val P
  have u (P) : aeval (j ∘ v955376 k ξ) (map (algebraMap k K) P) = j (aeval (v955376 k ξ) P) := (aeval_map_algebraMap K _ P).trans (comp_aeval_apply _ j P).symm
  have le : adjoin k (range fun i => aeval ξ (a i) / aeval ξ b) ≤ adjoin k (range ξ) := adjoin_le_iff.2 (range_subset_iff.2 fun i => v (a i) ▸ v b ▸ div_mem (Subtype.prop _) (Subtype.prop _))
  have w : (fun i => aeval (j ∘ v955376 k ξ) (map (algebraMap k K) (a i)) / aeval (j ∘ v955376 k ξ) (map (algebraMap k K) b)) = j.comp (inclusion le) ∘ v955376 k fun i => aeval ξ (a i) / aeval ξ b := funext fun i => by
    rw [u, u, ← map_div₀]
    exact congrArg j (Subtype.ext (congrArg₂ (· / ·) (v _) (v _)))
  have dg (P : MvPolynomial (Fin N) k) : (map (algebraMap k K) P).totalDegree ≤ P.totalDegree := Finset.sup_mono (support_map_subset _ _)
  refine ⟨L', _, _, j ∘ v955376 k ξ, fun i => map (algebraMap k K) (a i), map (algebraMap k K) b, _, fun P => ⟨fun z x m => ?_, fun z => w897614 (g := fun i => map (algebraMap k K) (g i))
    (fun x m => z x fun i => (eval_map _ _ _).symm.trans (m i)) fun i => (u _).trans ((map_eq_zero j).2 (Subtype.ext ((v _).trans ((e _).2 fun _ m => m i))))⟩,
    fun i => (dg _).trans (w015032 i), (dg _).trans w271599, rfl, fun z => nb (adjoin_eq_bot_iff.2 (range_subset_iff.2 fun i => by_contra fun o => ?_)), w ▸ v924429 sub (top _) _ gen⟩
  · obtain ⟨ε, q⟩ := v236714 (aeval (R := k) (v955376 k ξ)).toLinearMap (aeval x).toLinearMap fun Q o => w897614 ((e Q).1 ((v Q).symm.trans (congrArg Subtype.val o))) m
    let ψ := Module.Free.chooseBasis k (adjoin k (range ξ))
    obtain ⟨l, r⟩ := v236714 (Finsupp.linearCombination K (j ∘ ψ)) (Finsupp.linearCombination K (ε ∘ ψ)) ((LinearMap.ker_eq_bot.2 (li _ ψ ψ.linearIndependent)).trans_le bot_le)
    have c : l.restrictScalars k ∘ₗ j.toLinearMap = ε := ψ.ext fun i => by simpa using r (.single i 1)
    have : l ∘ₗ (aeval (j ∘ v955376 k ξ)).toLinearMap = (aeval x).toLinearMap := (basisMonomials _ K).ext fun α => by
      have o : basisMonomials (Fin N) K α = map (algebraMap k K) (monomial α 1) := by rw [map_monomial, map_one, coe_basisMonomials]
      rw [o]
      exact (congrArg l (u _)).trans ((LinearMap.congr_fun c _).trans ((q _).trans (aeval_map_algebraMap K x _).symm))
    exact (LinearMap.congr_fun this P).symm.trans ((congrArg l z).trans l.map_zero)
  · rw [w] at z
    obtain ⟨c, q⟩ := mem_bot.1 (adjoin_eq_bot_iff.1 z ⟨i, rfl⟩)
    have := li _ _ ((LinearIndependent.pair_iff' (y := inclusion le (v955376 k _ i)) one_ne_zero).2 fun r p => o (mem_bot.2 ⟨r, (Algebra.algebraMap_eq_smul_one r).trans (congrArg Subtype.val p)⟩))
    rw [show j ∘ ![1, inclusion le (v955376 k _ i)] = ![1, j (inclusion le (v955376 k _ i))] from funext (Fin.forall_fin_two.2 ⟨map_one j, rfl⟩)] at this
    exact (LinearIndependent.pair_iff' one_ne_zero).1 this c ((Algebra.algebraMap_eq_smul_one c).symm.trans q)
theorem w348245 (p q : σ → MvPolynomial μ k) (Q : MvPolynomial σ k) : ∃ H D : MvPolynomial μ k, ∀ (E : Type) [Field E] [Algebra k E] (τ : μ → E), (∀ i, aeval τ (q i) ≠ 0) →
    aeval τ D ≠ 0 ∧ aeval (fun i => aeval τ (p i) / aeval τ (q i)) Q = aeval τ H / aeval τ D := by
  induction Q using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 1, fun E _ _ τ _ => by simp⟩
  | add Q Q' a b =>
    obtain ⟨H, D, a⟩ := a
    obtain ⟨H', D', b⟩ := b
    refine ⟨H * D' + D * H', D * D', fun E _ _ τ h => ?_⟩
    simp only [map_add, map_mul, (a E τ h).2, (b E τ h).2]
    exact ⟨mul_ne_zero (a E τ h).1 (b E τ h).1, div_add_div _ _ (a E τ h).1 (b E τ h).1⟩
  | mul_X Q i a =>
    obtain ⟨H, D, a⟩ := a
    refine ⟨H * p i, D * q i, fun E _ _ τ h => ?_⟩
    simp only [map_mul, aeval_X, (a E τ h).2]
    exact ⟨mul_ne_zero (a E τ h).1 (h i), div_mul_div_comm _ _ _ _⟩
theorem v343061 [CharZero k] [CharZero K] [Algebra.IsAlgebraic ℚ k] [Fintype σ] {t : Set K} (ht : AlgebraicIndepOn ℚ id t) {y : σ → K} (m : ∀ i, y i ∈ adjoin ℚ t) {P : MvPolynomial σ k}
    (h : ∀ r : σ → ℚ, w001567 k y ≤ w001567 k (fun i => (r i : k)) → eval (fun i => (r i : k)) P = 0) : aeval y P = 0 := by
  have w465623 : AlgebraicIndependent k (Subtype.val : t → K) := AlgebraicIndependent.extendScalars k ht
  choose p q z e using fun i => show ∃ p q : MvPolynomial t ℚ, aeval (Subtype.val : t → K) (map (algebraMap ℚ k) q) ≠ 0 ∧
      y i = aeval Subtype.val (map (algebraMap ℚ k) p) / aeval Subtype.val (map (algebraMap ℚ k) q) from by
    obtain ⟨p, q, e⟩ := (mem_adjoin_iff ℚ _).1 (m i)
    simp only [aeval_map_algebraMap]
    by_cases z : aeval (Subtype.val : t → K) q = 0
    · exact ⟨0, 1, by simp, by simp [e, z]⟩
    · exact ⟨p, q, z, e⟩
  obtain rfl := funext e
  have fr := w348245 (fun i => map (algebraMap ℚ k) (p i)) fun i => map (algebraMap ℚ k) (q i)
  obtain ⟨H, D, a⟩ := fr P
  have : H * ∏ i, map (algebraMap ℚ k) (q i) = 0 := funext_set (fun _ => range (algebraMap ℚ k)) (fun _ => infinite_range_of_injective (RingHom.injective _)) fun x v => by
    choose r w using fun i => v i (mem_univ i)
    obtain rfl : algebraMap ℚ k ∘ r = x := funext w
    rw [map_zero, map_mul, map_prod, mul_eq_zero, or_iff_not_imp_right]
    intro o
    replace o (i) : aeval (algebraMap ℚ k ∘ r) (map (algebraMap ℚ k) (q i)) ≠ 0 := Finset.prod_ne_zero_iff.1 o i (Finset.mem_univ i)
    have c : (fun i => ((aeval r (p i) / aeval r (q i) : ℚ) : k)) = fun i => aeval (algebraMap ℚ k ∘ r) (map (algebraMap ℚ k) (p i)) / aeval (algebraMap ℚ k ∘ r) (map (algebraMap ℚ k) (q i)) := funext fun i => by
      rw [aeval_map_algebraMap, aeval_map_algebraMap, aeval_algebraMap_apply, aeval_algebraMap_apply, ← map_div₀ (algebraMap ℚ k)]
      rfl
    have := h (fun i => aeval r (p i) / aeval r (q i)) fun Q u => by
      obtain ⟨H, D, a⟩ := fr Q
      obtain rfl := w465623.eq_zero_of_aeval_eq_zero H ((div_eq_zero_iff.1 ((a K _ z).2.symm.trans u)).resolve_right (a K _ z).1)
      rw [c]
      exact (a k _ o).2.trans (by rw [map_zero, zero_div])
    rw [c] at this
    exact (div_eq_zero_iff.1 ((a k _ o).2.symm.trans this)).resolve_right (a k _ o).1
  rw [(a K _ z).2, (mul_eq_zero.1 this).resolve_right (Finset.prod_ne_zero_iff.2 fun i _ o => z i (by rw [o, map_zero])), map_zero, zero_div]
theorem v957260 {f : σ → MvPolynomial μ K} (h : ∀ o, (f o).totalDegree ≤ 1) (P : MvPolynomial σ k) : (aeval f P).totalDegree ≤ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun α m => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  exact ((totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun o _ => (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (h o)).trans_eq (mul_one _)))).trans (le_totalDegree m)
theorem v062926 {Ω : Set K} {S : Set (Fin N → K)} {κ : ι → K} {P : MvPolynomial (ι ⊕ Fin n × Fin N) k} {B : ℕ} (d : P.totalDegree ≤ B) {w : Fin n × Fin N → K} (m : ∀ i, (fun l => w (i, l)) ∈ S)
    (z : aeval (Sum.elim κ w) P ≠ 0) (h : ∀ x : Fin n × Fin N → K, (∀ i, (fun l => x (i, l)) ∈ w803620.v893965.v566686 Ω S) → aeval (Sum.elim κ x) P = 0) : v820467 B Ω S := by
  by_contra t
  have q (T : Finset (Fin n)) : ∀ x : Fin n × Fin N → K, (∀ i, (fun l => x (i, l)) ∈ S) → (∀ i ∉ T, ∀ l, x (i, l) ∈ Ω) → aeval (Sum.elim κ x) P = 0 := by
    induction T using Finset.induction_on with
    | empty => exact fun x a b => h x fun i => ⟨a i, b i (Finset.notMem_empty i)⟩
    | insert j T _ ih =>
      intro x a b
      have e (v : Fin N → K) : eval v (aeval (Sum.elim (C ∘ κ) fun o => if o.1 = j then X o.2 else C (x o)) P) = aeval (Sum.elim κ fun o => if o.1 = j then v o.2 else x o) P :=
        (comp_aeval_apply _ ((aeval v).restrictScalars k) P).trans (congrArg (aeval · P) (funext (Sum.rec (fun _ => aeval_C _ _) fun o => by
          simp only [Sum.elim_inr]
          split_ifs <;> simp)))
      have dg := v957260 (f := Sum.elim (C ∘ κ) fun o : Fin n × Fin N => if o.1 = j then X o.2 else C (x o)) (Sum.rec (fun _ => (totalDegree_C _).trans_le zero_le_one) fun o => by
        simp only [Sum.elim_inr]
        split_ifs <;> simp) P
      refine by_contra fun o => t ⟨_, dg.trans d, ⟨_, a j, (e _).trans_ne ?_⟩, fun v r => (e v).trans (ih _ (fun i => ?_) fun i u l => ?_)⟩
      · rwa [show (fun o : Fin n × Fin N => if o.1 = j then x (j, o.2) else x o) = x from funext fun o => ite_eq_right_iff.2 fun c => c ▸ rfl]
      · by_cases c : i = j
        · simpa only [c, ite_true] using r.1
        · simpa only [c, ite_false] using a i
      · by_cases c : i = j
        · simpa only [c, ite_true] using r.2 l
        · simpa only [c, ite_false] using b i (Finset.mem_insert.not.2 (not_or.2 ⟨c, u⟩)) l
  exact z (q Finset.univ w m fun i u => (u (Finset.mem_univ i)).elim)
theorem w546092 {s : ℕ} {A : MvPolynomial (Fin N) k} (h : A.totalDegree ≤ s) : ∃ c : (Fin N → Fin (s + 1)) → k, (∀ w, ∃ α, c w = A.coeff α) ∧ A = ∑ w, C (c w) * ∏ j, X j ^ (w j : ℕ) := by
  classical
  let e : (Fin N → Fin (s + 1)) → Fin N →₀ ℕ := fun w => Finsupp.equivFunOnFinite.symm fun j => (w j : ℕ)
  have i : Function.Injective e := fun v w z => _root_.funext fun j => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective z) j)
  refine ⟨fun w => A.coeff (e w), fun w => ⟨_, rfl⟩, (eval₂_eta A).symm.trans ?_⟩
  rw [eval₂_eq', Finset.sum_subset (s₂ := Finset.univ.image e) (fun d m => Finset.mem_image.2 ⟨fun j => ⟨d j, Nat.lt_succ_of_le
    ((monomial_le_degreeOf j m).trans ((degreeOf_le_totalDegree A j).trans h))⟩, Finset.mem_univ _, Finsupp.ext fun _ => rfl⟩)
    (fun d _ n => by rw [notMem_support_iff.1 n, C_0, zero_mul]), Finset.sum_image i.injOn]
  rfl
open w258468.W in
theorem bound {f : ℕ → ℕ} {s z c m J J' : ℕ} (g : w488775 20 6 s z) (w513829 : w488775 20 6 s J) (hJ' : w488775 20 10 s J') (hf : ∀ x, f x ≤ w199358 19 J (x + z)) (h : c ≤ z) (e : m ≤ f^[c + 1] c) : w488775 20 12 s (w199358 19 J' (m + z)) := by
  have l := w488775.v549216 (k := 19) (j := J + 1) (fun i => f^[i] c + z) (fun i => by
    rw [Function.iterate_succ_apply']
    exact w488775.add (hf _) (.v570375 (Nat.le_add_left _ _))) (c + 1)
  have a : w488775 20 8 s (f^[0] c + z) := (w488775.add (h.trans g) g).mono
  have b : w488775 20 8 s ((J + 1) * (c + 1)) := .mul (.v639272 w513829) (.v639272 (h.trans g))
  have q : w488775 20 10 s (m + z) := (Nat.add_le_add_right e _).trans (w488775.v480059 l a b)
  exact w488775.v480059 le_rfl q hJ'
open w848704 (w687479)
open w756626 (v071449 U)
theorem v537254 (w296653 : w756626.w126738) [IsAlgClosed k] [CharZero k] [Algebra w687479 k] [Algebra w687479 K] [IsScalarTower w687479 k K] [Fintype ι] {t : Set k} (ht : AlgebraicIndepOn ℚ id t) {κ : ι → k}
    (mem : ∀ i, κ i ∈ adjoin ℚ t) {T : Set (MvPolynomial (ι ⊕ Fin N) w687479)} {γ B : ℕ} (w485854 : ∀ A ∈ T, v071449 γ A) {η : ι → K} (gp : w756626.w997872 (U 9 γ) (w001567 w687479 η) fun i => algebraMap k K (κ i))
    (cd : Fintype.card ι + n * N + 1 ≤ γ) {P : MvPolynomial (ι ⊕ Fin n × Fin N) w687479} (w462872 : v071449 γ P) (d : P.totalDegree ≤ B) {x : Fin n × Fin N → K}
    (w790841 : ∀ i, ∀ A ∈ T, aeval (Sum.elim η fun l => x (i, l)) A = 0) (xz : aeval (Sum.elim η x) P ≠ 0) (w684590 : ∀ (v : ι → ℚ) (v' : Fin n × Fin N → ℚ), w001567 w687479 η ≤ w001567 w687479 (fun i => (v i : w687479)) →
      (∀ i, ∀ A ∈ T, aeval (Sum.elim (fun i => (v i : w687479)) fun l => (v' (i, l) : w687479)) A = 0) → eval (fun o => ((Sum.elim v v' o : ℚ) : w687479)) P = 0) :
    v820467 B (adjoin ℚ t) {x | ∀ A ∈ T, aeval (Sum.elim κ x) A = 0} := by
  have : Algebra.IsAlgebraic ℚ w687479 := AlgebraicClosure.isAlgebraic ℚ
  have w057762 {E : Type} [Field E] [Algebra w687479 E] (κ : ι → E) (x : Fin n × Fin N → E) (i) (A : MvPolynomial _ w687479) :
      aeval (Sum.elim κ x) (rename (Sum.map id (Prod.mk i)) A) = aeval (Sum.elim κ fun l => x (i, l)) A :=
    (aeval_rename _ _ _).trans (congrArg (aeval · A) (funext (Sum.rec (fun _ => rfl) fun _ => rfl)))
  have w072722 {E : Type} [Field E] [Algebra w687479 E] (κ : ι → E) (x : Fin n × Fin N → E) (A : MvPolynomial ι w687479) : aeval (Sum.elim κ x) (rename .inl A) = aeval κ A := aeval_rename _ _ _
  obtain ⟨w, w169351⟩ := (w296653 k ι (Fin n × Fin N) γ (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega) inferInstance).1 K η κ x
    (((w756626.w997872.self η).w942729 gp).trans (w756626.w943200.map (IsScalarTower.toAlgHom w687479 k K) κ).symm)
  refine v062926 (w := w) d (fun i A m => ?_) (fun z => xz ((w169351 P w462872).2 z)) fun y w258636 => v343061 ht (Sum.rec mem fun o => (w258636 o.1).2 o.2) fun v le => ?_
  · exact (w057762 _ _ _ _).symm.trans ((w169351 _ ((w485854 A m).w876644 (by omega) (Sum.map_injective.2 ⟨Function.injective_id, Prod.mk_right_injective i⟩))).1 ((w057762 _ _ _ _).trans (w790841 i A m)))
  · obtain ⟨v, v', rfl⟩ : ∃ v₁ v₂, v = Sum.elim v₁ v₂ := ⟨_, _, (Sum.elim_comp_inl_inr v).symm⟩
    rw [show (fun i => ((Sum.elim v v' i : ℚ) : w687479)) = Sum.elim (fun i => (v i : w687479)) fun i => (v' i : w687479) from funext (Sum.rec (fun _ => rfl) fun _ => rfl)] at le
    exact w684590 v v' (fun Q u => (w072722 _ _ Q).symm.trans (le ((w072722 _ _ Q).trans ((map_eq_zero (algebraMap k K)).1 ((comp_aeval_apply _ (IsScalarTower.toAlgHom w687479 k K) Q).trans (gp.1 u))))))
      fun i A m => (w057762 (fun i => (v i : w687479)) (fun o => (v' o : w687479)) i A).symm.trans (le ((w057762 κ y i A).trans ((w258636 i).1 A m)))
end w258468.w547169.Y
