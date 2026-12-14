import P.M72022
import P.M39456
import P.M33594
set_option autoImplicit false

namespace w740347.v514832
open MvPolynomial IntermediateField Filter w955610 E291425
noncomputable section
variable {σ : w816080} {τ τ' : Type}

def v644959 {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (a : τ → MvPolynomial τ' R) (x : τ' → L) : τ → L := fun j => aeval x (a j)
theorem w084188 {k L : Type} [Field k] [CommRing L] [Algebra k L] {a : τ → MvPolynomial τ' k} {d : ℕ} (h : ∀ j, (a j).IsHomogeneous d)
    (c : L) (x : τ' → L) : v644959 a (c • x) = c ^ d • v644959 a x := funext fun j => w982572 (h j) c x
theorem w914551 {R L : Type} [CommRing R] [CommRing L] [Algebra R L] (a : τ → MvPolynomial τ' R) (x : τ' → L) (G : MvPolynomial τ R) :
    aeval (v644959 a x) G = aeval x (bind₁ a G) := (aeval_bind₁ x a G).symm
theorem w145791 {k L : Type} [Field k] [CommRing L] [Algebra k L] {I : Ideal (MvPolynomial τ k)} (h : Hom I) {x : τ → L}
    (hx : ∀ G ∈ I, aeval x G = 0) (c : L) : ∀ G ∈ I, aeval (c • x) G = 0 := fun G g => by
  rw [← sum_homogeneousComponent G, map_sum]
  exact Finset.sum_eq_zero fun m _ => by rw [w982572 (homogeneousComponent_isHomogeneous m G), hx _ (h G g m), mul_zero]

def v512875 (p : MvPolynomial τ σ.Q) (i : σ.I) : MvPolynomial τ w687479 := ∑ α ∈ p.support, monomial α (σ.rep (p.coeff α) i)
def w460362 (x : τ → σ.Q) (i : σ.I) : τ → w687479 := fun j => σ.rep (x j) i
theorem w912581 (p : MvPolynomial τ σ.Q) (α : τ →₀ ℕ) : ∀ᶠ i in σ.U, σ.rep (p.coeff α) i = (v512875 p i).coeff α := by
  classical
  simp only [v512875, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · exact .of_forall fun _ => rfl
  · rw [notMem_support_iff.1 h]; exact σ.w647756
theorem w562419 {p : MvPolynomial τ σ.Q} {d : ℕ} (h : p.IsHomogeneous d) (i : σ.I) : (v512875 p i).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun _ a => isHomogeneous_monomial _ (by_contra fun n => mem_support_iff.1 a (h.coeff_eq_zero n))
theorem w385375 (p : MvPolynomial τ σ.Q) (x : τ → σ.Q) : ∀ᶠ i in σ.U, σ.rep (aeval x p) i = aeval (w460362 x i) (v512875 p i) := by
  have e : ∀ a : σ.Q, Germ.coeRingHom (σ.U : Filter σ.I) (σ.rep a) = a := σ.w940832
  refine (σ.w041691 (a := aeval x p) (f := ∑ α ∈ p.support, σ.rep (p.coeff α) * ∏ j ∈ α.support, σ.rep (x j) ^ α j) ?_).mono fun i h => ?_
  · change _ = Germ.coeRingHom (σ.U : Filter σ.I) _
    simp only [map_sum, map_mul, map_prod, map_pow, e]
    rw [aeval_def, eval₂_eq]; rfl
  · rw [h, v512875, map_sum]
    simp only [aeval_monomial, Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply]; rfl
theorem w943670 [Finite τ] (a : τ → MvPolynomial τ' σ.Q) (x : τ' → σ.Q) :
    ∀ᶠ i in σ.U, w460362 (v644959 a x) i = v644959 (fun j => v512875 (a j) i) (w460362 x i) :=
  (eventually_all.2 fun j => w385375 (a j) x).mono fun _ h => funext h
theorem w042183 [Finite τ] (c : σ.Q) (x : τ → σ.Q) : ∀ᶠ i in σ.U, w460362 (c • x) i = σ.rep c i • w460362 x i :=
  (eventually_all.2 fun j => σ.w554532 c (x j)).mono fun _ h => funext h
theorem w169362 (D : v930451 σ) (j) : (D.F j).IsHomogeneous D.δ := fun α h => by_contra fun n => by
  obtain ⟨i, a, b⟩ := ((D.lim j α).and (σ.w075572 ((D.F j).coeff α))).exists
  exact h (b.1 (a.trans (by_contra fun e => n (D.w691645 i j e))))
theorem v370822 (D : v930451 σ) : ∀ᶠ i in σ.U, D.f i = fun j => v512875 (D.F j) i := by
  refine (eventually_all.2 fun j => (eventually_all_finite (Finsupp.finite_of_degree_le D.δ)).2 fun α _ =>
    (D.lim j α).and (w912581 (D.F j) α)).mono fun i h => funext fun j => MvPolynomial.ext _ _ fun α => ?_
  by_cases e : α.degree = D.δ
  · exact (h j α e.le).1.symm.trans (h j α e.le).2
  · exact ((D.w691645 i j).coeff_eq_zero e).trans ((w562419 (w169362 D j) i).coeff_eq_zero e).symm
theorem w251081 (D : v930451 σ) (x : Fin (D.M + 1) → σ.Q) : ∀ᶠ i in σ.U, w460362 (v987712 D.F x) i = v987712 (D.f i) (w460362 x i) := by
  filter_upwards [v370822 D, w943670 D.F x] with i a b
  rw [a]; exact b
theorem w727909 [Finite τ] (z : σ.I → τ → w687479) : ∃ x : τ → σ.Q, ∀ᶠ i in σ.U, w460362 x i = z i :=
  ⟨fun j => ((fun i => z i j : σ.I → w687479) : σ.Q), (eventually_all.2 fun j => σ.w992459 fun i => z i j).mono fun _ h => funext h⟩
theorem w418405 [Finite τ] {Φ : σ.I → (τ → w687479) → Prop} (h : ∀ x : τ → σ.Q, ∀ᶠ i in σ.U, Φ i (w460362 x i)) : ∀ᶠ i in σ.U, ∀ z, Φ i z := by
  have : ∀ i, ∃ z, Φ i z → ∀ z', Φ i z' := fun i => by
    by_cases a : ∀ z', Φ i z'
    · exact ⟨0, fun _ => a⟩
    · obtain ⟨z, a⟩ := not_forall.1 a
      exact ⟨z, fun b => (a b).elim⟩
  choose z hz using this
  obtain ⟨x, hx⟩ := w727909 z
  filter_upwards [h x, hx] with i a b
  exact hz i (b ▸ a)
theorem w746138 [Finite τ] (I : Ideal (MvPolynomial τ σ.Q)) :
    ∃ V : σ.I → Set (τ → w687479), ∀ x : τ → σ.Q, I ≤ w001567 σ.Q x ↔ ∀ᶠ i in σ.U, w460362 x i ∈ V i := by
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian I
  refine ⟨fun i => {z | ∀ g ∈ s, aeval z (v512875 g i) = 0}, fun x => Submodule.span_le.trans
    (Iff.trans (forall₂_congr fun g _ => ?_) (eventually_all_finset s).symm)⟩
  have e : ∀ᶠ i in σ.U, aeval (w460362 x i) (v512875 g i) = 0 ↔ aeval x g = 0 := by
    filter_upwards [w385375 g x, σ.w075572 (aeval x g)] with i a b
    rwa [← a]
  exact ⟨fun h => e.mono fun _ a => a.2 h, fun h => let ⟨_, a, b⟩ := (h.and e).exists; b.1 a⟩
theorem w767405 {k : Type} [Field k] (V : Set (τ' → k)) (f' : (τ' → k) → τ' → k) (f : (τ → k) → τ → k) (a : (τ' → k) → τ → k) {δ d : ℕ}
    (hf : ∀ (c : k) y, f (c • y) = c ^ δ • f y) (ha : ∀ (c : k) x, a (c • x) = c ^ d • a x)
    (h : ∀ z ∈ V, f' z ∈ V ∧ ∃ c : k, c ≠ 0 ∧ a (f' z) = c • f (a z)) {z} (hz : z ∈ V) {m n : ℕ} {c : k}
    (e : f'^[n] z = c • f'^[m] z) : ∃ c' : k, f^[n] (a z) = c' • f^[m] (a z) := by
  have l : ∀ n, f'^[n] z ∈ V ∧ ∃ c : k, c ≠ 0 ∧ a (f'^[n] z) = c • f^[n] (a z) := fun n => by
    induction n with
    | zero => exact ⟨hz, 1, one_ne_zero, (one_smul _ _).symm⟩
    | succ n ih =>
      obtain ⟨v, c, c0, e⟩ := ih
      obtain ⟨v', c', c1, e'⟩ := h _ v
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ⟨v', c' * c ^ δ, mul_ne_zero c1 (pow_ne_zero _ c0), by rw [e', e, hf, mul_smul]⟩
  obtain ⟨-, p, p0, hp⟩ := l n
  obtain ⟨-, q, -, hq⟩ := l m
  exact ⟨p⁻¹ * (c ^ d * q), by rw [mul_smul, mul_smul, ← hq, ← ha, ← e, hp, inv_smul_smul₀ p0]⟩
theorem w474360 (D : v930451 σ) {x : Fin (D.M + 1) → σ.Q} (h : D.I ≤ w001567 σ.Q x) : D.I ≤ w001567 σ.Q (v987712 D.F x) := fun G g =>
  (w914551 D.F x G).trans (h (D.maps G g))
theorem w027120 (D D' : v930451 σ) (a : Fin (D.M + 1) → w387038 D'.M σ.Q) {d : ℕ} (ha : ∀ j, (a j).IsHomogeneous d)
    (h : ∀ x : Fin (D'.M + 1) → σ.Q, D'.I ≤ w001567 σ.Q x → ∃ c : σ.Q, c ≠ 0 ∧ v644959 a (v987712 D'.F x) = c • v987712 D.F (v644959 a x)) {x} (hx : x ∈ D'.P)
    (h0 : v644959 a x ≠ 0) (h1 : D.I ≤ w001567 σ.Q (v644959 a x)) (h2 : ∀ j, w816339 (v644959 a x j)) : v644959 a x ∈ D.P := by
  obtain ⟨V, hV⟩ := w746138 D'.I
  have E : ∀ᶠ i in σ.U, ∀ z ∈ V i, v987712 (D'.f i) z ∈ V i ∧ ∃ c : w687479, c ≠ 0 ∧
      v644959 (fun j => v512875 (a j) i) (v987712 (D'.f i) z) = c • v987712 (D.f i) (v644959 (fun j => v512875 (a j) i) z) :=
    w418405 fun x => Ultrafilter.eventually_imp.2 fun v => by
      have v := (hV x).2 v
      obtain ⟨c, c0, e⟩ := h x v
      filter_upwards [(hV _).1 (w474360 D' v), w251081 D' x, w943670 a (v987712 D'.F x), w943670 a x, w251081 D (v644959 a x),
        w042183 c (v987712 D.F (v644959 a x)), σ.w075572 c] with i e1 e2 w694113 w033666 w574061 w727708 w586233
      rw [← e2, ← w694113, ← w033666, ← w574061]
      exact ⟨e1, _, fun z => c0 (w586233.1 z), by rw [e, w727708]⟩
  refine ⟨h0, h1, h2, ?_⟩
  filter_upwards [E, (hV x).1 hx.2.1, hx.2.2.2, w943670 a x] with i e1 e2 ⟨m, n, c, w544947, w694113⟩ w033666
  obtain ⟨c', e⟩ := w767405 (V i) _ _ _ (w084188 (D.w691645 i)) (w084188 fun j => w562419 (ha j) i) e1 e2 w694113
  rw [← w033666] at e
  exact ⟨m, n, c', w544947, e⟩

theorem w920353 (q : ℚ) : w816339 (q : σ.Q) := (σ.w704601 q).mono fun _ h => ⟨q, by rwa [map_ratCast] at h⟩
theorem w412464 {a b : σ.Q} (h : w816339 a) (h' : w816339 b) : w816339 (a + b) := by
  filter_upwards [h, h', σ.w296842 a b] with i ⟨p, e⟩ ⟨q, e'⟩ e2
  exact ⟨p + q, by rw [e2, e, e', Rat.cast_add]⟩
theorem w489208 {a b : σ.Q} (h : w816339 a) (h' : w816339 b) : w816339 (a * b) := by
  filter_upwards [h, h', σ.w554532 a b] with i ⟨p, e⟩ ⟨q, e'⟩ e2
  exact ⟨p * q, by rw [e2, e, e', Rat.cast_mul]⟩
theorem w208701 {a : σ.Q} (h : w816339 a) : w816339 a⁻¹ := by
  filter_upwards [h, σ.w250863 a] with i ⟨p, e⟩ e2
  exact ⟨p⁻¹, by rw [e2, e, Rat.cast_inv]⟩
theorem w363656 {a : σ.Q} (h : w816339 a) : w816339 (-a) := by simpa using w489208 (w920353 (-1)) h
theorem w524991 (D : v930451 σ) {x} (hx : x ∈ D.P) {c : σ.Q} (c0 : c ≠ 0) (r : w816339 c) : c • x ∈ D.P := by
  have e : ∀ y : Fin (D.M + 1) → σ.Q, v644959 (fun j => C c * X j) y = c • y := fun y => funext fun j => by simp [v644959]
  have := w027120 D D (fun j => C c * X j) (fun j => (isHomogeneous_X _ j).C_mul c) (fun y _ => ⟨c * (c ^ D.δ)⁻¹,
    mul_ne_zero c0 (inv_ne_zero (pow_ne_zero _ c0)), by
      rw [e, e, mul_smul]
      exact congrArg _ ((eq_inv_smul_iff₀ (pow_ne_zero _ c0)).2 (w084188 (w169362 D) c y).symm)⟩) hx
  rw [e] at this
  exact this (smul_ne_zero c0 hx.1) (w145791 D.hom hx.2.1 c) fun j => w489208 r (hx.2.2.1 j)
theorem w893070 (D : v930451 σ) {x} (hx : x ∈ D.P) {j} (h : x j ≠ 0) : (x j)⁻¹ • x ∈ D.P ∧ ((x j)⁻¹ • x) j = 1 :=
  ⟨w524991 D hx (inv_ne_zero h) (w208701 (hx.2.2.1 j)), inv_mul_cancel₀ h⟩
theorem w569644 [Fintype τ] [Fintype τ'] (x : τ → w687479) (g : τ' → τ) : v818239 (x ∘ g) ≤ v818239 x :=
  (w466653 (v896959.gen x) fun i => ⟨x (g i), v896959.w551681 x _⟩).trans_le
    (div_le_div_of_nonneg_right (Height.logHeight_comp_le g fun i => (⟨x i, v896959.w551681 x i⟩ : (v896959.gen x).F)) (Nat.cast_nonneg _))
theorem w405061 (B : ℝ) : {a : w687479 | (∃ q : ℚ, a = q) ∧ v818239 ![1, a] ≤ B}.Finite := by_contra fun h => by
  let e := Set.Infinite.natEmbedding _ h
  obtain ⟨m, n, w544947, c, hc⟩ := w911996.w633211 ⟨⊥, inferInstance⟩ (fun n => ![1, (e n).1])
    (fun n => Fin.forall_fin_two.2 ⟨one_mem _, by obtain ⟨q, hq⟩ := (e n).2.1; exact hq ▸ SubfieldClass.ratCast_mem _ q⟩)
    (fun n z => one_ne_zero (congrFun z 0)) B fun n => (e n).2.2
  have c1 : (1 : w687479) = c * 1 := congrFun hc 0
  have c2 : (e m).1 = c * (e n).1 := congrFun hc 1
  exact w544947 (e.injective (Subtype.ext (by rw [c2, ← mul_one c, ← c1, one_mul])))

end
end w740347.v514832
