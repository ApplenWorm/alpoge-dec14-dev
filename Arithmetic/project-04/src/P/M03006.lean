import P.M82773

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610.w496948
open MvPolynomial IntermediateField E291425
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem w713358 {O : ValuationSubring Ω} (hO : Over k O) {u : ι → Ω} (hu : ∀ i, u i ∈ O) (P : MvPolynomial ι k) :
    aeval u P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [algHom_C]; exact hO c
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hu i)

theorem v526583 {m : ℕ} {P : MvPolynomial ι k} (h : P.IsHomogeneous m) (c : Ω) (x : ι → Ω) :
    aeval (fun i => c * x i) P = c ^ m * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [h.degree_eq_sum_deg_support hs, ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
  simp [mul_pow]

theorem w186760 (R : Subalgebra k Ω) {c : Ω}
    (h : ∀ O : ValuationSubring Ω, Over k O → (∀ x ∈ R, x ∈ O) → c ∈ O) : IsIntegral R c := by
  have h1 : c ∈ (integralClosure (Subring.closure (R.toSubring : Set Ω)) Ω).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    exact fun V => h V.1 (fun c => V.2 (R.algebraMap_mem c)) fun x hx => V.2 hx
  rw [Subring.closure_eq] at h1
  exact h1

variable [Fintype ι]

theorem w975473 (O : ValuationSubring Ω) (a : ι → Ω) (i : ι) : O.valuation (a i) ≤ w874281 O a :=
  Finset.le_sup (f := fun i => O.valuation (a i)) (Finset.mem_univ i)

theorem v277216 (O : ValuationSubring Ω) {a : ι → Ω} (ha : a ≠ 0) : ∃ l, a l ≠ 0 ∧ w874281 O a = O.valuation (a l) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun i => O.valuation (a i)
  refine ⟨l, fun h => hi ?_, hl⟩
  have := (w975473 O a i).trans (le_of_eq hl)
  simpa [h] using this

def B (k : Type) [Field k] [Algebra k Ω] (a : ι → Ω) (j : ℕ) : Submodule k Ω where
  carrier := {s | ∀ O : ValuationSubring Ω, Over k O → O.valuation s ≤ w874281 O a ^ j}
  zero_mem' := fun O _ => by simp
  add_mem' := fun h h' O hO => O.valuation.map_add_le (h O hO) (h' O hO)
  smul_mem' := fun c s h O hO => by
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO c))).trans (h O hO)

variable {a : ι → Ω}

theorem w845566 {i j : ℕ} {s s' : Ω} (h : s ∈ B k a i) (h' : s' ∈ B k a j) : s * s' ∈ B k a (i + j) := fun O hO => by
  rw [map_mul, pow_add]; exact mul_le_mul' (h O hO) (h' O hO)

theorem w042754 : Submodule.span k (Set.range a) ≤ B k a 1 := Submodule.span_le.2 (by
  rintro _ ⟨i, rfl⟩ O _
  rw [pow_one]; exact w975473 O a i)

theorem w738391 (i : ι) (j : ℕ) : a i ^ j ∈ B k a j := fun O _ => by
  rw [map_pow]; exact pow_le_pow_left' (w975473 O a i) j

theorem w933115 {L : Type} [Field L] [Algebra k L] (f : Ω →ₐ[k] L) (x : L) (ha : a ≠ 0) {j : ℕ} {s : Ω}
    (hs : s ∈ B k a j) : IsIntegral (Algebra.adjoin k (Set.range fun i => f (a i) * x)) (f s * x ^ j) := by
  refine w186760 _ fun O hO h => ?_
  obtain ⟨l, h1, h2⟩ := v277216 (O.comap f.toRingHom) ha
  have h3 := hs (O.comap f.toRingHom) fun c => show f _ ∈ O from f.commutes c ▸ hO c
  rw [h2, ← map_pow, ValuationSubring.valuation_le_iff] at h3
  obtain ⟨c, rfl⟩ := h3
  rw [map_mul, map_pow, mul_assoc, ← mul_pow]
  exact mul_mem c.2 (pow_mem (h _ (Algebra.subset_adjoin ⟨l, rfl⟩)) _)

theorem w718647 [Infinite k] (V : Submodule k Ω) (n : ℕ) : ∀ t : Fin n → Ω, (∀ i, t i ∈ V) →
    ∃ (n' : ℕ) (t' : Fin n' → Ω), (∀ i, t' i ∈ V) ∧
      (∀ (m : ℕ) (P : MvPolynomial (Fin n') k), P.IsHomogeneous m → aeval t' P = 0 → P = 0) ∧
      ∀ O : ValuationSubring Ω, Over k O → w874281 O t ≤ w874281 O t' := by
  induction n with
  | zero =>
    refine fun t ht => ⟨0, t, ht, fun m P _ h => ?_, fun _ _ => le_rfl⟩
    obtain ⟨c, rfl⟩ := C_surjective (Fin 0) P
    simpa using h
  | succ n ih =>
    intro t ht
    by_cases H : ∀ (m : ℕ) (P : MvPolynomial (Fin (n + 1)) k), P.IsHomogeneous m → aeval t P = 0 → P = 0
    · exact ⟨_, t, ht, H, fun _ _ => le_rfl⟩
    push Not at H
    obtain ⟨m, P, h1, h2, h3⟩ := H
    obtain ⟨c, hc⟩ : ∃ c, eval c (X 0 * P) ≠ 0 := by
      by_contra h
      push Not at h
      exact mul_ne_zero (X_ne_zero 0) h3 (MvPolynomial.funext (by simpa using h))
    rw [map_mul, eval_X] at hc
    obtain ⟨n', t', h4, h5, w911673⟩ := ih (fun i => c 0 • t i.succ - c i.succ • t 0) fun i =>
      sub_mem (V.smul_mem _ (ht _)) (V.smul_mem _ (ht _))
    refine ⟨n', t', h4, h5, fun O hO => le_trans ?_ (w911673 O hO)⟩
    set M := w874281 O fun i : Fin n => c 0 • t i.succ - c i.succ • t 0
    have h7 : ∀ i, O.valuation (c 0 • t i - c i • t 0) ≤ M := fun i =>
      Fin.cases (by simp) (fun i => w975473 O (fun i : Fin n => c 0 • t i.succ - c i.succ • t 0) i) i
    have hu : ∀ x : k, x ≠ 0 → O.valuation (algebraMap k Ω x) = 1 := fun x hx => by
      refine le_antisymm ((O.valuation_le_one_iff _).2 (hO x)) ?_
      have := (O.valuation_le_one_iff _).2 (hO x⁻¹)
      rwa [map_inv₀, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 (by simpa using hx))] at this
    have w376869 : O.valuation (t 0) ≤ M := by
      by_contra h
      have h0 : t 0 ≠ 0 := fun h0 => h (by simp [h0])
      have w004267 : ∀ i, O.valuation (algebraMap k Ω (c 0) / t 0 * t i - algebraMap k Ω (c i)) < 1 := fun i => by
        have : algebraMap k Ω (c 0) / t 0 * t i - algebraMap k Ω (c i) = (c 0 • t i - c i • t 0) / t 0 := by
          rw [Algebra.smul_def, Algebra.smul_def]; field_simp
        rw [this, map_div₀, div_lt_one₀ ((Valuation.pos_iff _).2 h0)]
        exact (h7 i).trans_lt (not_le.1 h)
      have w754179 : ∀ Q : MvPolynomial (Fin (n + 1)) k, O.valuation
          (aeval (fun i => algebraMap k Ω (c 0) / t 0 * t i) Q - algebraMap k Ω (eval c Q)) < 1 := fun Q => by
        induction Q using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq =>
          rw [map_add, map_add, map_add, add_sub_add_comm]; exact O.valuation.map_add_lt hp hq
        | mul_X p i hp =>
          rw [map_mul, map_mul, map_mul, aeval_X, eval_X, show ∀ x y z w : Ω, x * y - z * w =
            (x - z) * (y - w) + ((x - z) * w + (y - w) * z) from fun _ _ _ _ => by ring]
          refine O.valuation.map_add_lt ?_ (O.valuation.map_add_lt ?_ ?_) <;> rw [map_mul]
          · exact mul_lt_one_of_lt_of_le hp (w004267 i).le
          · exact mul_lt_one_of_lt_of_le hp ((O.valuation_le_one_iff _).2 (hO _))
          · exact mul_lt_one_of_lt_of_le (w004267 i) ((O.valuation_le_one_iff _).2 (hO _))
      have := w754179 P
      rw [v526583 h1, h2, mul_zero, zero_sub, Valuation.map_neg, hu _ (right_ne_zero_of_mul hc)] at this
      exact lt_irrefl _ this
    refine Finset.sup_le fun i _ => ?_
    have w004267 : O.valuation (c i • t 0) ≤ M := by
      rw [Algebra.smul_def, map_mul]
      exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hO _))).trans w376869
    have := O.valuation.map_add_le (h7 i) w004267
    rwa [sub_add_cancel, Algebra.smul_def, map_mul, hu _ (left_ne_zero_of_mul hc), one_mul] at this

omit [Fintype ι] in
theorem w732941 (ha : a ≠ 0) [FiniteDimensional (adjoin k (v343061 a)) Ω] : FiniteDimensional
    (adjoin k (Set.range fun i => IsScalarTower.toAlgHom k Ω (RatFunc Ω) (a i) * RatFunc.X)) (RatFunc Ω) := by
  set f := IsScalarTower.toAlgHom k Ω (RatFunc Ω)
  set E := adjoin k (Set.range fun i => f (a i) * RatFunc.X)
  have hy : ∀ i, f (a i) * RatFunc.X ∈ E := fun i => subset_adjoin _ _ ⟨i, rfl⟩
  have h1 : adjoin k (v343061 a) ≤ E.comap f := adjoin_le_iff.2 (by
    rintro _ ⟨i, j, rfl⟩
    show f _ ∈ E
    rw [map_div₀, ← mul_div_mul_right _ _ RatFunc.X_ne_zero]
    exact div_mem (hy i) (hy j))
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := adjoin k (v343061 a)) (M := Ω)
  haveI : Finite (f '' (s : Set Ω)) := (s.finite_toSet.image f).to_subtype
  haveI := finiteDimensional_adjoin (K := E) (S := f '' (s : Set Ω)) (by
    rintro _ ⟨x, -, rfl⟩
    exact (Algebra.IsIntegral.isIntegral (R := adjoin k (v343061 a)) x).map_of_comp_eq
      ((f.toRingHom.comp (algebraMap (adjoin k (v343061 a)) Ω)).codRestrict E fun c => h1 c.2) f.toRingHom rfl)
  set F := adjoin E (f '' (s : Set Ω))
  have h2 : ∀ x, f x ∈ F := fun x => by
    refine Submodule.span_induction (p := fun x _ => f x ∈ F) (fun x hx => subset_adjoin _ _ ⟨x, hx, rfl⟩)
      (by simp) (fun x y _ _ hx hy => by rw [map_add]; exact add_mem hx hy) (fun c x _ hx => ?_)
      (hs.ge (Submodule.mem_top (x := x)))
    rw [Algebra.smul_def, map_mul]
    exact mul_mem (F.algebraMap_mem ⟨_, h1 c.2⟩) hx
  have h3 : RatFunc.X ∈ F := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    have := mul_mem (inv_mem (h2 (a i))) (F.algebraMap_mem ⟨_, hy i⟩)
    rwa [IntermediateField.algebraMap_apply, inv_mul_cancel_left₀ ((map_ne_zero f).2 hi)] at this
  have h4 : ∀ p : Polynomial Ω, algebraMap _ (RatFunc Ω) p ∈ F := fun p => by
    induction p using Polynomial.induction_on with
    | C c => exact h2 c
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n c h => rw [pow_succ, ← mul_assoc, map_mul]; exact mul_mem h h3
  refine Module.Finite.of_surjective F.val.toLinearMap fun x => ⟨⟨x, ?_⟩, rfl⟩
  rw [← RatFunc.num_div_denom x]
  exact div_mem (h4 _) (h4 _)

theorem gen [CharZero k] (ha : a ≠ 0) [FiniteDimensional (adjoin k (v343061 a)) Ω] : ∃ r₀, ∀ j, (B k a j).FG ∧
    (r₀ ≤ j → B k a (j + 1) ≤ Submodule.span k (Set.range a) * B k a j) := by
  classical
  haveI := w732941 (k := k) ha
  set f := IsScalarTower.toAlgHom k Ω (RatFunc Ω)
  obtain ⟨Z, w512847⟩ := w917979 (k := k) fun i => f (a i) * RatFunc.X
  set A := Algebra.adjoin k (Set.range fun i => f (a i) * RatFunc.X)
  haveI : IsNoetherianRing A := isNoetherianRing_of_fg ⟨(Set.finite_range _).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  let g : (Σ j, B k a j) → RatFunc Ω := fun p => f p.2 * RatFunc.X ^ p.1
  have h1 : (Submodule.span A (Set.range g)).FG := Submodule.FG.of_le (Submodule.fg_span Z.finite_toSet)
    (Submodule.span_le.2 (by rintro _ ⟨p, rfl⟩; exact (w512847 _).1 (w933115 f _ ha p.2.2)))
  obtain ⟨s, hs1, w344415⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 h1
  obtain ⟨T, rfl⟩ := Finset.subset_set_image_iff.1 (Set.image_univ ▸ hs1) |>.imp fun _ h => h.2
  let G : ℕ → Submodule k Ω := fun j => Submodule.span k ((fun p : Σ j, B k a j => (p.2 : Ω)) '' {p | p ∈ T ∧ p.1 = j})
  let N : ℕ → Submodule k Ω := fun j => Nat.rec (G 0) (fun j N => Submodule.span k (Set.range a) * N ⊔ G (j + 1)) j
  have hG : ∀ j, (G j).FG ∧ G j ≤ B k a j ∧ G j ≤ N j := fun j =>
    ⟨Submodule.fg_span ((T.finite_toSet.subset fun p hp => hp.1).image _),
      Submodule.span_le.2 (by rintro _ ⟨p, ⟨-, rfl⟩, rfl⟩; exact p.2.2), by
      cases j with
      | zero => exact le_rfl
      | succ j => exact le_sup_right⟩
  have hN : ∀ j, (N j).FG ∧ N j ≤ B k a j := fun j => by
    induction j with
    | zero => exact ⟨(hG 0).1, (hG 0).2.1⟩
    | succ j ih => exact ⟨((Submodule.fg_span (Set.finite_range a)).mul ih.1).sup (hG _).1,
        sup_le (Submodule.mul_le.2 fun x hx y hy => add_comm 1 j ▸ w845566 (w042754 hx) (ih.2 hy)) (hG _).2.1⟩
  have hg : ∀ (s : Ω) (j : ℕ), algebraMap _ (RatFunc Ω) (Polynomial.monomial j s) = f s * RatFunc.X ^ j :=
    fun s j => RatFunc.algebraMap_monomial j s
  let W : Submodule A (RatFunc Ω) :=
    { carrier := {x | ∃ p : Polynomial Ω, algebraMap _ _ p = x ∧ ∀ j, p.coeff j ∈ N j}
      zero_mem' := ⟨0, map_zero _, fun j => zero_mem _⟩
      add_mem' := by
        rintro _ _ ⟨p, rfl, hp⟩ ⟨q, rfl, hq⟩
        exact ⟨p + q, map_add _ _ _, fun j => by rw [Polynomial.coeff_add]; exact add_mem (hp j) (hq j)⟩
      smul_mem' := by
        rintro ⟨c, hc⟩
        refine Algebra.adjoin_induction (p := fun c _ => ∀ {x}, (∃ p : Polynomial Ω, algebraMap _ _ p = x ∧
          ∀ j, p.coeff j ∈ N j) → ∃ p : Polynomial Ω, algebraMap _ _ p = c * x ∧ ∀ j, p.coeff j ∈ N j) ?_ ?_ ?_ ?_ hc
        · rintro _ ⟨i, rfl⟩ _ ⟨p, rfl, hp⟩
          refine ⟨Polynomial.C (a i) * (Polynomial.X * p), by rw [map_mul, map_mul, ← mul_assoc]; rfl, fun j => ?_⟩
          rw [Polynomial.coeff_C_mul]
          cases j with
          | zero => simp
          | succ j =>
            rw [Polynomial.coeff_X_mul]
            exact Submodule.mem_sup_left (Submodule.mul_mem_mul (Submodule.subset_span ⟨i, rfl⟩) (hp j))
        · rintro c _ ⟨p, rfl, hp⟩
          refine ⟨Polynomial.C (algebraMap k Ω c) * p, by rw [map_mul, ← f.commutes]; rfl, fun j => ?_⟩
          rw [Polynomial.coeff_C_mul, ← Algebra.smul_def]
          exact (N j).smul_mem _ (hp j)
        · intro c c' _ _ h h' x hx
          obtain ⟨p, h2, hp⟩ := h hx
          obtain ⟨q, h3, hq⟩ := h' hx
          exact ⟨p + q, by rw [map_add, h2, h3, add_mul], fun j => by
            rw [Polynomial.coeff_add]; exact add_mem (hp j) (hq j)⟩
        · intro c c' _ _ h h' x hx
          rw [mul_assoc]; exact h (h' hx) }
  have h2 : Submodule.span A (Set.range g) ≤ W := by
    rw [w344415, Submodule.span_le, Finset.coe_image]
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨_, hg p.2 p.1, fun j => ?_⟩
    rw [Polynomial.coeff_monomial]
    split_ifs with h
    · exact (hG j).2.2 (Submodule.subset_span ⟨p, ⟨hp, h⟩, rfl⟩)
    · exact zero_mem _
  have h3 : ∀ j, B k a j = N j := fun j => le_antisymm (fun s hs => by
    obtain ⟨p, h4, hp⟩ := h2 (Submodule.subset_span ⟨⟨j, s, hs⟩, rfl⟩)
    have := hp j
    rwa [RatFunc.algebraMap_injective Ω (h4.trans (hg s j).symm), Polynomial.coeff_monomial_same] at this) (hN j).2
  refine ⟨T.sup fun p => p.1, fun j => ⟨h3 j ▸ (hN j).1, fun hj => ?_⟩⟩
  rw [h3, h3]
  refine sup_le le_rfl (Submodule.span_le.2 ?_)
  rintro _ ⟨p, ⟨h4, h5⟩, rfl⟩
  have := (Finset.le_sup (f := fun p : Σ j, B k a j => p.1) h4).trans hj
  omega

theorem w348245 [FiniteDimensional (adjoin k (v343061 a)) Ω] (x : Ω) :
    ∃ (j : ℕ) (s : Ω), s ≠ 0 ∧ s ∈ B k a j ∧ s * x ∈ B k a j := by
  have one : (1 : Ω) ∈ B k a 0 := fun O _ => by simp
  have h1 : ∀ x ∈ adjoin k (v343061 a), ∃ (j : ℕ) (s : Ω), s ≠ 0 ∧ s ∈ B k a j ∧ s * x ∈ B k a j := fun x hx => by
    refine adjoin_induction k (p := fun x _ => ∃ (j : ℕ) (s : Ω), s ≠ 0 ∧ s ∈ B k a j ∧ s * x ∈ B k a j)
      ?_ ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, j, rfl⟩
      by_cases h : a j = 0
      · exact ⟨0, 1, one_ne_zero, one, by simp [h]⟩
      · exact ⟨1, a j, h, by simpa using w738391 j 1, by
          rw [mul_div_cancel₀ _ h]; simpa using w738391 i 1⟩
    · exact fun c => ⟨0, 1, one_ne_zero, one, by rw [mul_comm, ← Algebra.smul_def]; exact Submodule.smul_mem _ _ one⟩
    · rintro x y _ _ ⟨i, s, a1, a2, a3⟩ ⟨j, u, w747348, w583709, w462446⟩
      exact ⟨i + j, s * u, mul_ne_zero a1 w747348, w845566 a2 w583709, by
        rw [show s * u * (x + y) = s * x * u + s * (u * y) by ring]; exact add_mem (w845566 a3 w583709) (w845566 a2 w462446)⟩
    · rintro x _ ⟨i, s, a1, a2, a3⟩
      by_cases h : x = 0
      · exact ⟨0, 1, one_ne_zero, one, by simp [h]⟩
      · exact ⟨i, s * x, mul_ne_zero a1 h, a3, by rwa [mul_inv_cancel_right₀ h]⟩
    · rintro x y _ _ ⟨i, s, a1, a2, a3⟩ ⟨j, u, w747348, w583709, w462446⟩
      exact ⟨i + j, s * u, mul_ne_zero a1 w747348, w845566 a2 w583709, by rw [mul_mul_mul_comm]; exact w845566 a3 w462446⟩
  obtain ⟨p, hp, h2⟩ := Algebra.IsIntegral.isIntegral (R := adjoin k (v343061 a)) x
  have h3 : ∀ n : ℕ, ∃ (j : ℕ) (s : Ω), s ≠ 0 ∧ s ∈ B k a j ∧ ∀ i < n, s * p.coeff i ∈ B k a j := fun n => by
    induction n with
    | zero => exact ⟨0, 1, one_ne_zero, one, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ n ih =>
      obtain ⟨i, s, a1, a2, a3⟩ := ih
      obtain ⟨j, u, w747348, w583709, w462446⟩ := h1 _ (p.coeff n).2
      refine ⟨i + j, s * u, mul_ne_zero a1 w747348, w845566 a2 w583709, fun l hl => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
      · rw [mul_right_comm]; exact w845566 (a3 l hl) w583709
      · rw [mul_assoc]; exact w845566 a2 w462446
  obtain ⟨j, s, a1, a2, a3⟩ := h3 p.natDegree
  refine ⟨j, s, a1, a2, fun O hO => ?_⟩
  rcases le_or_gt (O.valuation x) 1 with h | h
  · rw [map_mul]; exact (mul_le_of_le_one_right' h).trans (a2 O hO)
  have h0 : x ≠ 0 := fun h0 => by simp [h0] at h
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul] at h2
  have h4 : s * x = -∑ i ∈ Finset.range p.natDegree, s * p.coeff i * (x ^ (i + 1) / x ^ p.natDegree) := by
    have : ∑ i ∈ Finset.range p.natDegree, s * p.coeff i * (x ^ (i + 1) / x ^ p.natDegree) = s * x / x ^ p.natDegree *
        ∑ i ∈ Finset.range p.natDegree, algebraMap (adjoin k (v343061 a)) Ω (p.coeff i) * x ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [IntermediateField.algebraMap_apply]; ring
    rw [this, eq_neg_of_add_eq_zero_left h2, mul_neg, neg_neg, div_mul_cancel₀ _ (pow_ne_zero _ h0)]
  rw [h4, Valuation.map_neg]
  refine O.valuation.map_sum_le fun i hi => ?_
  rw [map_mul]
  refine (mul_le_of_le_one_right' ?_).trans (a3 i (Finset.mem_range.1 hi) O hO)
  rw [map_div₀, map_pow, map_pow, div_le_one₀ (pow_pos (zero_lt_one.trans h) _)]
  exact pow_le_pow_right₀ h.le (Finset.mem_range.1 hi)

theorem w831843 [IsAlgClosed k] [CharZero k] (a : ι → Ω) (ha : a ≠ 0) [FiniteDimensional (adjoin k (v343061 a)) Ω] :
    ∃ r : ℕ, 0 < r ∧ ∃ (n M : ℕ) (q : Fin n ⊕ Fin M → Ω), 0 < n ∧
      (∀ s, s ∈ Submodule.span k (Set.range q) ↔ s ∈ B k a r) ∧ adjoin k (v343061 q) = ⊤ ∧
      (∀ (m : ℕ) (P : MvPolynomial (Fin n) k), P.IsHomogeneous m → aeval (q ∘ Sum.inl) P = 0 → P = 0) ∧
      (∀ O : ValuationSubring Ω, Over k O → w874281 O (q ∘ Sum.inl) = w874281 O q) ∧
      ∀ (j : ℕ) (s : Ω), s ∈ B k a (r * j) →
        ∃ P : MvPolynomial (Fin n ⊕ Fin M) k, P.IsHomogeneous j ∧ aeval q P = s := by
  obtain ⟨r, hr⟩ := gen (k := k) ha
  obtain ⟨l, hl⟩ := Function.ne_iff.1 ha
  obtain ⟨M, q₀, hq₀⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (hr (r + 1)).1
  obtain ⟨n, t, h1, h2, h3⟩ := w718647 (B k a (r + 1)) M q₀ fun i => hq₀ ▸ Submodule.subset_span ⟨i, rfl⟩
  have h4 : Submodule.span k (Set.range (Sum.elim t q₀)) = B k a (r + 1) := by
    rw [Set.Sum.elim_range, Submodule.span_union, hq₀]
    exact sup_eq_right.2 (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h1 i))
  obtain ⟨i₀, hi₀⟩ : ∃ i, q₀ i ≠ 0 := by
    by_contra h
    push Not at h
    have := w738391 (k := k) (a := a) l (r + 1)
    rw [← hq₀, Submodule.span_eq_bot.2 (by rintro _ ⟨i, rfl⟩; exact h i)] at this
    exact pow_ne_zero _ hl this
  have h5 : ∀ i j, r ≤ j → B k a (j + i) ≤ B k a i * B k a j := fun i j hj => by
    induction i with
    | zero => exact fun s hs => one_mul s ▸ Submodule.mul_mem_mul (fun O _ => by simp) hs
    | succ i ih =>
      refine ((hr (j + i)).2 (by omega)).trans ((mul_le_mul' le_rfl ih).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul' (Submodule.mul_le.2 fun x hx y hy => add_comm 1 i ▸ w845566 (w042754 hx) hy) le_rfl
  have w911673 : B k a (r + 1) ≤ (homogeneousSubmodule _ k 1).map (aeval (Sum.elim t q₀)).toLinearMap := by
    rw [← h4, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨X i, isHomogeneous_X k i, aeval_X _ i⟩
  have h7 : ∀ j, B k a ((r + 1) * j) ≤ (homogeneousSubmodule _ k j).map (aeval (Sum.elim t q₀)).toLinearMap := by
    intro j
    induction j with
    | zero =>
      intro s hs
      have := w186760 (k := k) ⊥ (c := s) fun O hO _ => by simpa using hs O hO
      obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one k s
        (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible (isIntegral_trans s this)))
      exact ⟨C c, isHomogeneous_C _ c, algHom_C (aeval (Sum.elim t q₀)) c⟩
    | succ j ih =>
      rcases j.eq_zero_or_pos with rfl | hj
      · simpa using w911673
      refine (h5 (r + 1) ((r + 1) * j) (by nlinarith)).trans (Submodule.mul_le.2 fun x hx y hy => ?_)
      obtain ⟨P, hP, rfl⟩ := w911673 hx
      obtain ⟨Q, hQ, rfl⟩ := ih hy
      exact ⟨P * Q, add_comm 1 j ▸ IsHomogeneous.mul hP hQ, map_mul (aeval _) P Q⟩
  refine ⟨r + 1, r.succ_pos, n, M, Sum.elim t q₀, Nat.pos_of_ne_zero ?_, fun s => by rw [h4],
    eq_top_iff.2 fun x _ => ?_, h2, fun O hO => le_antisymm (Finset.sup_le fun i _ => w975473 O _ (Sum.inl i))
      (Finset.sup_le ?_), fun j s hs => h7 j hs⟩
  · rintro rfl
    have := (w975473 ⊤ q₀ i₀).trans (h3 ⊤ fun _ => trivial)
    rw [w874281, Finset.univ_eq_empty, Finset.sup_empty] at this
    exact hi₀ ((Valuation.zero_iff _).1 (le_antisymm (this.trans bot_le) (by simp)))
  · obtain ⟨j, s, a1, a2, a3⟩ := w348245 (k := k) (a := a) x
    have w376869 : ∀ s ∈ B k a j, (q₀ i₀)⁻¹ ^ j * (a l ^ (r * j) * s) ∈ adjoin k (v343061 (Sum.elim t q₀)) := fun s hs => by
      obtain ⟨P, hP, w004267⟩ := h7 j ((add_one_mul r j).symm ▸ w845566 (w738391 l (r * j)) hs)
      rw [← w004267, AlgHom.toLinearMap_apply, ← v526583 hP]
      refine algebra_adjoin_le_adjoin _ _ (Algebra.adjoin_mono ?_ ((Algebra.adjoin_range_eq_range_aeval k _).ge ⟨P, rfl⟩))
      rintro _ ⟨i, rfl⟩
      exact ⟨i, .inr i₀, (div_eq_inv_mul _ _).symm⟩
    have := div_mem (w376869 _ a3) (w376869 _ a2)
    rwa [mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero hi₀)), mul_div_mul_left _ _ (pow_ne_zero _ hl),
      mul_div_cancel_left₀ _ a1] at this
  · rintro (i | i) _
    · exact w975473 O t i
    · exact (w975473 O q₀ i).trans (h3 O hO)

end
end w955610.w496948
