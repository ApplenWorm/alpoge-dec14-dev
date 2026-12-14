import P.M19671

set_option autoImplicit false
noncomputable section
namespace w258468.w248343
open MvPolynomial Set
open w803620 (ht)
open w955610 (Over w874281)

theorem w067319.v121055 {R K : Type} [CommRing R] [Field K] {φ : R →+* K} (i : Function.Injective φ) (r : R → R → Prop) (w575353 : ∀ p q, r p q → q ≠ 0) (h0 : r 0 1) (h1 : r 1 1)
    (hm : ∀ p q p' q', r p q → r p' q' → r (p * p') (q * q') ∧ r (p * q' + q * p') (q * q')) (hn : ∀ p q, r p q → r (-p) q) {u w : R} (h : r u w)
    (no : ∀ p q, r p q → p * u ≠ q * w) :
    ∃ O : ValuationSubring K, (∀ p q, r p q → O.valuation (φ p) ≤ O.valuation (φ q)) ∧ O.valuation (φ u) < O.valuation (φ w) := by
  have n : ∀ {p q}, r p q → φ q ≠ 0 := fun e => (map_ne_zero_iff φ i).2 (w575353 _ _ e)
  let A : Subring K :=
    { carrier := {x | ∃ p q, r p q ∧ x = φ p / φ q}
      mul_mem' := by
        rintro _ _ ⟨p, q, a, rfl⟩ ⟨p', q', b, rfl⟩
        exact ⟨_, _, (hm _ _ _ _ a b).1, by rw [map_mul, map_mul, div_mul_div_comm]⟩
      one_mem' := ⟨1, 1, h1, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p, q, a, rfl⟩ ⟨p', q', b, rfl⟩
        exact ⟨_, _, (hm _ _ _ _ a b).2, by rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ (n a) (n b)]⟩
      zero_mem' := ⟨0, 1, h0, by simp⟩
      neg_mem' := by
        rintro _ ⟨p, q, a, rfl⟩
        exact ⟨_, _, hn _ _ a, by rw [map_neg, neg_div]⟩ }
  let t : A := ⟨_, u, w, h, rfl⟩
  obtain ⟨O, a, b⟩ := (Ideal.span {t}).image_subset_nonunits_valuationSubring fun e => by
    obtain ⟨⟨_, p, q, c, rfl⟩, d⟩ := Ideal.mem_span_singleton'.1 ((Ideal.eq_top_iff_one _).1 e)
    have d' : φ p / φ q * (φ u / φ w) = 1 := congrArg Subtype.val d
    rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (n c) (n h)), ← map_mul, ← map_mul] at d'
    exact no p q c (i d')
  have z : ∀ {p q}, r p q → 0 < O.valuation (φ q) := fun e => zero_lt_iff.2 ((map_ne_zero _).2 (n e))
  refine ⟨O, fun p q c => ?_, ?_⟩
  · rw [← div_le_one₀ (z c), ← map_div₀]
    exact (O.valuation_le_one_iff _).2 (a ⟨p, q, c, rfl⟩)
  · rw [← div_lt_one₀ (z h), ← map_div₀]
    exact O.mem_nonunits_iff.1 (b ⟨t, Ideal.mem_span_singleton_self t, rfl⟩)

theorem w067319.w280421 {k K ι : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] {y : ι → K} {O : ValuationSubring K} {h : O.ValueGroup} (h1 : 1 ≤ h)
    (le : ∀ f : MvPolynomial ι k, O.valuation (aeval y f) ≤ h ^ f.totalDegree) (e : h = 1 ∨ ∃ i, h = O.valuation (y i))
    (ge : ∀ (τ : Type) δ (P : MvPolynomial τ (MvPolynomial ι k)), w841992 δ P → ∃ α, h ^ δ ≤ O.valuation (aeval y (P.coeff α))) : ht y O = h ∧ w915462 k y O := by
  have t : ht y O = h := le_antisymm (max_le h1 (Finset.sup_le fun i _ => by simpa using le (X i))) (e.elim (fun e => e.trans_le (le_max_left _ _))
    fun ⟨i, e⟩ => e.trans_le ((Finset.le_sup (f := fun i => O.valuation (y i)) (Finset.mem_univ i)).trans (le_max_right _ _)))
  refine ⟨t, fun c => (O.valuation_le_one_iff _).1 (by simpa using le (C c)), fun τ δ P p => le_antisymm (Finset.sup_le fun α m => ?_) ?_⟩
  · rw [w445233, coeff_map, t]
    exact (le _).trans (pow_le_pow_right₀ h1 (p.2 ▸ Finset.le_sup (f := fun α => (P.coeff α).totalDegree) (support_map_subset _ _ m)))
  · obtain ⟨α, a⟩ := ge τ δ P p
    have c : (w445233 y P).coeff α = aeval y (P.coeff α) := coeff_map _ _ _
    rw [t]
    refine a.trans (c ▸ Finset.le_sup (f := fun α => O.valuation ((w445233 y P).coeff α)) (mem_support_iff.2 fun z => ?_))
    rw [← c, z, map_zero] at a
    exact (pow_pos (lt_of_lt_of_le zero_lt_one h1) δ).not_ge a

theorem w589699 : w258468.w736967 := by
  intro k K _ _ _ _ ι _ _ y w465623 a ha a0 δ δ' h
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff _ _ _).1 ha
  have inj : Function.Injective (aeval y : MvPolynomial ι k →ₐ[k] K).toRingHom := w465623
  obtain ⟨p, q, c, co, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors' p q fun z => a0 (by rw [z, map_zero, div_zero])
  obtain ⟨p0, q0⟩ := div_ne_zero_iff.1 a0
  rw [map_mul] at p0 q0
  rw [map_mul, map_mul, mul_div_mul_left _ _ (left_ne_zero_of_mul p0)] at h a0 ⊢
  replace q0 := right_ne_zero_of_mul q0
  obtain ⟨u, hu⟩ : ∃ u, q * u = 1 := IsUnit.exists_right_inv (by_contra fun n => by
    obtain ⟨π, ir, w269440⟩ := WfDvdMonoid.exists_irreducible_factor n fun z => q0 (by rw [z, map_zero])
    have pr := ir.prime
    obtain ⟨O, a, b⟩ := w067319.v121055 inj (fun _ q => ¬ π ∣ q) (fun _ q n z => n (z ▸ dvd_zero π)) pr.not_dvd_one pr.not_dvd_one
      (fun _ _ _ _ a b => ⟨pr.not_dvd_mul a b, pr.not_dvd_mul a b⟩) (fun _ _ a => a) (u := π) (w := 1) pr.not_dvd_one
      fun p q a e => a ⟨p, by rw [← mul_one q, ← e, mul_comm]⟩
    have a1 : ∀ f : MvPolynomial ι k, O.valuation (aeval y f) ≤ 1 := fun f => by simpa using a f 1 pr.not_dvd_one
    have a2 : ∀ f : MvPolynomial ι k, ¬ π ∣ f → 1 ≤ O.valuation (aeval y f) := fun f n => by simpa using a 1 f n
    obtain ⟨t, v⟩ := w067319.w280421 (k := k) (y := y) (O := O) le_rfl (by simpa using a1) (.inl rfl) fun τ δ P s =>
      (not_forall.1 fun z => pr.not_unit (s.1 π z)).imp fun α n => (one_pow δ).trans_le (a2 _ n)
    have w := h O v
    obtain ⟨f, rfl⟩ := w269440
    rw [t, one_pow, one_pow, mul_one, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 q0)), map_mul, map_mul] at w
    have b' : O.valuation (aeval y π) < 1 := by simpa using b
    exact ((a2 p fun z => pr.not_unit (co z (dvd_mul_right π f))).trans (w.trans (mul_le_of_le_one_right' (a1 f)))).not_gt b')
  have e : aeval y p / aeval y q = aeval y (p * u) := by rw [div_eq_iff q0, ← map_mul, mul_assoc, mul_comm u, hu, mul_one]
  rw [e] at h a0 ⊢
  generalize p * u = f at h a0
  refine ⟨f, rfl, ?_⟩
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨O, a, b⟩ := w067319.v121055 inj (fun p q => q ≠ 0 ∧ p.totalDegree ≤ q.totalDegree) (fun _ _ a => a.1) (by simp) (by simp) (fun p q p' q' a b => by
      rw [totalDegree_mul_of_isDomain a.1 b.1]
      exact ⟨⟨mul_ne_zero a.1 b.1, (totalDegree_mul _ _).trans (add_le_add a.2 b.2)⟩, mul_ne_zero a.1 b.1, (totalDegree_add _ _).trans
        (max_le ((totalDegree_mul _ _).trans (add_le_add a.2 le_rfl)) ((totalDegree_mul _ _).trans (add_le_add le_rfl b.2)))⟩)
    (fun _ _ a => ⟨a.1, (totalDegree_neg _).trans_le a.2⟩) (u := 1) (w := X i) ⟨X_ne_zero i, by simp⟩ fun p q a e => by
      have := a.2
      rw [← mul_one p, e, totalDegree_mul_of_isDomain a.1 (X_ne_zero i), totalDegree_X] at this
      omega
  have b' : 1 < O.valuation (y i) := by simpa using b
  have a1 : ∀ f : MvPolynomial ι k, O.valuation (aeval y f) ≤ O.valuation (y i) ^ f.totalDegree := fun f => by
    simpa using a f (X i ^ f.totalDegree) ⟨pow_ne_zero _ (X_ne_zero i), (totalDegree_X_pow i _).ge⟩
  have a2 : ∀ f : MvPolynomial ι k, f ≠ 0 → O.valuation (y i) ^ f.totalDegree ≤ O.valuation (aeval y f) := fun f n => by
    simpa using a (X i ^ f.totalDegree) f ⟨n, (totalDegree_X_pow i _).le⟩
  obtain ⟨t, v⟩ := w067319.w280421 b'.le a1 (.inr ⟨i, rfl⟩) fun τ δ P s => by
    obtain ⟨α, m, e⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.2 fun z => not_isUnit_zero (s.1 0 fun α => by simp [z]))
      fun α => (P.coeff α).totalDegree
    exact ⟨α, by rw [← s.2, e]; exact a2 _ (mem_support_iff.1 m)⟩
  have w := (mul_le_mul_left (a2 f fun z => a0 (by rw [z, map_zero])) _).trans (h O v)
  rwa [t, ← pow_add, pow_le_pow_iff_right₀ b'] at w
end w258468.w248343
