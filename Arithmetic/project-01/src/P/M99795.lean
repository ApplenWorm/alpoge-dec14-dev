import Mathlib
import P.M57542
import P.M84410
import P.M49277

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216
open NumberField Module

namespace P

theorem w560160 : w018216.v568754.w413376 := fun K _ _ => w413376 K

theorem w593101 {L : Type} [Field L] [NumberField L] (w : FinitePlace L) (n : ℕ) :
    w (n : L) ≤ 1 := by
  simpa using w018216.P.w948628 w (n : 𝓞 L)

theorem w878007 {L : Type} [Field L] [NumberField L] (w : FinitePlace L) (n : ℤ) :
    w (n : L) ≤ 1 := by
  simpa using w018216.P.w948628 w (n : 𝓞 L)

theorem w567717 {L : Type} [Field L] [NumberField L] (w : FinitePlace L) (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hwp : w (p : L) < 1) (hwq : w (q : L) < 1) : p = q := by
  by_contra w713276
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr w713276
  have h1 : ((Nat.gcd p q : ℕ) : ℤ) = p * Nat.gcdA p q + q * Nat.gcdB p q := Nat.gcd_eq_gcd_ab p q
  rw [Nat.Coprime.gcd_eq_one hcop, Nat.cast_one] at h1
  have h2 : (1 : L) = (p : L) * (Nat.gcdA p q : L) + (q : L) * (Nat.gcdB p q : L) := by
    have h3 := congrArg (fun z : ℤ => (z : L)) h1
    push_cast at h3
    exact h3
  have h4 : w (1 : L) ≤ max (w ((p : L) * (Nat.gcdA p q : L))) (w ((q : L) * (Nat.gcdB p q : L))) := by
    rw [h2]; exact FinitePlace.add_le w _ _
  rw [map_one, map_mul, map_mul] at h4
  have ha := w878007 w (Nat.gcdA p q)
  have hb := w878007 w (Nat.gcdB p q)
  have ha' := mul_le_of_le_one_right (apply_nonneg w (p : L)) ha
  have hb' := mul_le_of_le_one_right (apply_nonneg w (q : L)) hb
  rcases le_max_iff.mp h4 with h | h <;> linarith

theorem w691508 {L : Type} [Field L] [NumberField L] (p : ℕ) :
    ∃ T : Finset (FinitePlace L), ∀ w, w ∈ T ↔ p ≠ 0 ∧ w (p : L) < 1 := by
  classical
  by_cases hp : p = 0
  · exact ⟨∅, fun w => by simp [hp]⟩
  · have hp' : (p : L) ≠ 0 := by exact_mod_cast hp
    have hfin : (Function.mulSupport fun w : FinitePlace L => w (p : L)).Finite :=
      FinitePlace.hasFiniteMulSupport hp'
    refine ⟨hfin.toFinset, fun w => ?_⟩
    rw [Set.Finite.mem_toFinset, Function.mem_mulSupport]
    exact ⟨fun h => ⟨hp, lt_of_le_of_ne (w593101 w p) h⟩, fun h => h.2.ne⟩

theorem w253947 {L : Type} [Field L] [NumberField L] (p : ℕ) (hp : p.Prime)
    (T : Finset (FinitePlace L)) (hT : ∀ w, w ∈ T ↔ w (p : L) < 1) :
    ∑ w ∈ T, -Real.log (w (p : L)) = (finrank ℚ L : ℝ) * Real.log p := by
  have hp0 : (p : L) ≠ 0 := by exact_mod_cast hp.ne_zero
  have w728137 := FinitePlace.prod_eq_inv_abs_norm hp0
  have hsub : Function.mulSupport (fun w : FinitePlace L => w (p : L)) ⊆ (T : Set (FinitePlace L)) := by
    intro w hw
    rw [Function.mem_mulSupport] at hw
    rw [Finset.mem_coe, hT]
    exact lt_of_le_of_ne (w593101 w p) hw
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub] at w728137
  have hnorm : Algebra.norm ℚ (p : L) = (p : ℚ) ^ finrank ℚ L := by
    have h1 : (p : L) = algebraMap ℚ L (p : ℚ) := by simp
    rw [h1, Algebra.norm_algebraMap]
  rw [hnorm] at w728137
  have hpos : ∀ w : FinitePlace L, 0 < w (p : L) := fun w => by
    rcases (apply_nonneg w (p : L)).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : ∏ w ∈ T, w (p : L) = 0 := by
        by_cases hw : w ∈ T
        · exact Finset.prod_eq_zero hw h.symm
        · exfalso
          rw [hT] at hw
          rw [← h] at hw
          exact hw (by norm_num)
      rw [h0] at w728137
      have w713276 : ((p : ℚ) ^ finrank ℚ L : ℚ) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
      have : (|(((p : ℚ) ^ finrank ℚ L : ℚ) : ℝ)|)⁻¹ ≠ 0 := by
        refine inv_ne_zero ?_
        rw [abs_ne_zero]; exact_mod_cast w713276
      exact this (by exact_mod_cast w728137.symm)
  rw [Finset.sum_neg_distrib, ← Real.log_prod (fun w _ => (hpos w).ne'), w728137]
  push_cast
  rw [Real.log_inv, neg_neg, abs_pow, Real.log_pow, Nat.abs_cast]

theorem w131647 (p₀ : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≤ p₀) :
    ∑ p ∈ S, Real.log (p : ℝ) ≤ 2 * p₀ := by
  classical
  have hsub : S ⊆ (Finset.range (p₀ + 1)).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hS p hp).2, (hS p hp).1⟩
  have h1 : ∑ p ∈ S, Real.log (p : ℝ) ≤ ∑ p ∈ (Finset.range (p₀ + 1)).filter Nat.Prime, Real.log (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => Real.log_natCast_nonneg p
  have h2 : ∑ p ∈ (Finset.range (p₀ + 1)).filter Nat.Prime, Real.log (p : ℝ) =
      Real.log ((primorial p₀ : ℕ) : ℝ) := by
    rw [primorial, Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
  have h3 : Real.log ((primorial p₀ : ℕ) : ℝ) ≤ Real.log ((4 : ℝ) ^ p₀) := by
    apply Real.log_le_log
    · exact_mod_cast primorial_pos p₀
    · exact_mod_cast primorial_le_four_pow p₀
  have h4 : Real.log ((4 : ℝ) ^ p₀) ≤ 2 * p₀ := by
    rw [Real.log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    have hp0 : (0 : ℝ) ≤ p₀ := Nat.cast_nonneg p₀
    push_cast
    nlinarith
  linarith

theorem w462989 (h5 : w018216.v568754.w210908) (h7 : w018216.v568754.w413376) : w018216.v568754.w921354 := by
  intro K _ _ p₀ θ hθ w223238
  classical
  have hY : ∀ q : (K →+* w340002) × (K →+* w340002), ∃ Y : Finset w340002, q.1 ≠ q.2 →
      ¬ (∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* w340002) (s s' : K →+* L),
        j.comp s = q.1 ∧ j.comp s' = q.2 ∧ (∀ y ∈ Y, y ∈ j.range) ∧
          ∃ Λ : w502244 s s' p₀, θ * finrank ℚ L ≤ Λ.wt) := by
    intro q
    by_cases hq : q.1 ≠ q.2
    · obtain ⟨Y, hY⟩ := not_forall.mp (w223238 q.1 q.2 hq)
      exact ⟨Y, fun _ => hY⟩
    · exact ⟨∅, fun h => absurd h hq⟩
  choose w702952 w179044 using hY
  let b := Module.finBasis ℚ K
  let T : Finset w340002 := Finset.univ.biUnion w702952 ∪
    Finset.univ.biUnion (fun σ : K →+* w340002 => Finset.univ.image fun i => σ (b i))
  let F : IntermediateField ℚ w340002 := IntermediateField.adjoin ℚ (T : Set w340002)
  haveI : Algebra.IsAlgebraic ℚ w340002 := by
    convert (AlgebraicClosure.isAlgebraic ℚ : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ))
    all_goals rfl
  haveI : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral)
  haveI : NumberField F := ⟨⟩
  have w920028 : ∀ y ∈ T, y ∈ F := fun y hy => IntermediateField.subset_adjoin ℚ _ (Finset.mem_coe.mpr hy)
  have w001928 : ∀ (σ : K →+* w340002) (x : K), σ x ∈ F := by
    intro σ x
    rw [← b.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_rat_smul]
    refine F.smul_mem (w920028 _ ?_)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨σ, Finset.mem_univ _, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
  let j : F →+* w340002 := algebraMap F w340002
  let w821985 : (K →+* w340002) → (K →+* F) := fun σ => σ.codRestrict F (w001928 σ)
  have hj : ∀ σ, j.comp (w821985 σ) = σ := fun σ => RingHom.ext fun x => rfl
  have w253186 : ∀ s s' : K →+* F, j.comp s = j.comp s' → s = s' := fun s s' h =>
    RingHom.ext fun x => j.injective (RingHom.congr_fun h x)
  have hsurj : ∀ σ : K →+* w340002, ∃ s : K →+* F, j.comp s = σ := fun σ => ⟨w821985 σ, hj σ⟩
  have hwt : ∀ q : (K →+* w340002) × (K →+* w340002), q.1 ≠ q.2 → ∀ s s' : K →+* F, j.comp s = q.1 →
      j.comp s' = q.2 → ∀ Λ : w502244 s s' p₀, Λ.wt < θ * finrank ℚ F := by
    intro q hq s s' h1 h2 Λ
    by_contra w112245
    push Not at w112245
    exact w179044 q hq ⟨F, inferInstance, inferInstance, j, s, s', h1, h2, fun y hy =>
      RingHom.mem_range.mpr ⟨⟨y, w920028 y (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨q, Finset.mem_univ _, hy⟩))⟩, rfl⟩, Λ, w112245⟩
  set d := finrank ℚ K with hd
  let w174202 : Finset ℕ := (discr K).natAbs.primeFactors.filter (fun p => p₀ < p)
  have hPprime : ∀ p ∈ w174202, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have w053107 : ∀ p ∈ w174202, (p : ℤ) ∣ discr K := fun p hp =>
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1))
  have w611096 : ∀ p ∈ w174202, p₀ < p := fun p hp => (Finset.mem_filter.mp hp).2
  have hWp : ∀ p : ℕ, ∃ T : Finset (FinitePlace F), ∀ w, w ∈ T ↔ p ≠ 0 ∧ w (p : F) < 1 :=
    fun p => w691508 p
  choose w043171 hWp using hWp
  let W : Finset (FinitePlace F) := w174202.biUnion w043171
  have w012153 : ∀ w ∈ W, ∃ p ∈ w174202, w (p : F) < 1 := by
    intro w hw
    obtain ⟨p, hp, hwp⟩ := Finset.mem_biUnion.mp hw
    exact ⟨p, hp, ((hWp p w).mp hwp).2⟩
  let pf : FinitePlace F → ℕ := fun w =>
    if h : ∃ p ∈ w174202, w (p : F) < 1 then h.choose else 0
  have hpf : ∀ w, ∀ p ∈ w174202, w (p : F) < 1 → pf w = p := by
    intro w p hp hw
    have h : ∃ p ∈ w174202, w (p : F) < 1 := ⟨p, hp, hw⟩
    simp only [pf, dif_pos h]
    obtain ⟨hq, hqw⟩ := h.choose_spec
    exact w567717 w _ _ (hPprime _ hq) (hPprime p hp) hqw hw
  obtain ⟨σ₀⟩ : Nonempty (K →+* w340002) := inferInstance
  have w286148 : ∀ w : FinitePlace F, ∃ q : (K →+* F) × (K →+* F), (∃ p ∈ w174202, w (p : F) < 1) →
      q.1 ≠ q.2 ∧ ∀ a : K, w (q.1 a) ≤ 1 → w (q.2 a - q.1 a) < 1 := by
    intro w
    by_cases h : ∃ p ∈ w174202, w (p : F) < 1
    · obtain ⟨p, hp, hw⟩ := h
      obtain ⟨s, s', w713276, w451795⟩ := h5 K F j hsurj w p (w053107 p hp) hw
      exact ⟨(s, s'), fun _ => ⟨w713276, w451795⟩⟩
    · exact ⟨(w821985 σ₀, w821985 σ₀), fun h' => absurd h' h⟩
  choose w814766 hqf using w286148
  let w837989 : FinitePlace F → (K →+* w340002) × (K →+* w340002) := fun w => (j.comp (w814766 w).1, j.comp (w814766 w).2)
  let w140197 : Finset ((K →+* w340002) × (K →+* w340002)) := Finset.univ.filter (fun q => q.1 ≠ q.2)
  have hmaps : ∀ w ∈ W, w837989 w ∈ w140197 := by
    intro w hw
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun h => (hqf w (w012153 w hw)).1 (w253186 _ _ h)⟩
  let l : FinitePlace F → ℝ := fun w => -Real.log (w ((pf w : ℕ) : F))
  have hA : ∑ w ∈ W, l w ≤ (d : ℝ) ^ 2 * (θ * finrank ℚ F) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps l]
    have w966771 : ∀ q ∈ w140197, ∑ w ∈ W with w837989 w = q, l w ≤ θ * finrank ℚ F := by
      intro q hq
      have hq' : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
      have hS : ∀ w ∈ W.filter (fun w => w837989 w = q), ∃ p ∈ w174202, w (p : F) < 1 ∧ pf w = p := by
        intro w hw
        obtain ⟨p, hp, hwp⟩ := w012153 w (Finset.mem_filter.mp hw).1
        exact ⟨p, hp, hwp, hpf w p hp hwp⟩
      have w789555 : ∀ w ∈ W.filter (fun w => w837989 w = q), w814766 w = (w821985 q.1, w821985 q.2) := by
        intro w hw
        have he := (Finset.mem_filter.mp hw).2
        have h1 : j.comp (w814766 w).1 = j.comp (w821985 q.1) := by rw [hj]; exact congrArg Prod.fst he
        have h2 : j.comp (w814766 w).2 = j.comp (w821985 q.2) := by rw [hj]; exact congrArg Prod.snd he
        exact Prod.ext (w253186 _ _ h1) (w253186 _ _ h2)
      let Λ : w502244 (w821985 q.1) (w821985 q.2) p₀ :=
        { S := W.filter (fun w => w837989 w = q)
          p := pf
          prime := fun w hw => by
            obtain ⟨p, hp, _, he⟩ := hS w hw
            rw [he]; exact hPprime p hp
          w641148 := fun w hw => by
            obtain ⟨p, hp, _, he⟩ := hS w hw
            rw [he]; exact w611096 p hp
          small := fun w hw => by
            obtain ⟨p, hp, hwp, he⟩ := hS w hw
            rw [he]; exact hwp
          law := fun w hw a ha => by
            have w451795 := (hqf w (w012153 w (Finset.mem_filter.mp hw).1)).2
            rw [w789555 w hw] at w451795
            exact w451795 a ha }
      exact (hwt q hq' _ _ (hj q.1) (hj q.2) Λ).le
    calc ∑ q ∈ w140197, ∑ w ∈ W with w837989 w = q, l w
        ≤ ∑ q ∈ w140197, θ * finrank ℚ F := Finset.sum_le_sum w966771
      _ = w140197.card * (θ * finrank ℚ F) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) ^ 2 * (θ * finrank ℚ F) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hθ (Nat.cast_nonneg _))
          have hc : w140197.card ≤ d ^ 2 := by
            calc w140197.card ≤ (Finset.univ : Finset ((K →+* w340002) × (K →+* w340002))).card :=
                  Finset.card_filter_le _ _
              _ = d ^ 2 := by
                  rw [Finset.card_univ, Fintype.card_prod, NumberField.Embeddings.card K w340002, sq]
          exact_mod_cast hc
  have hB : ∑ w ∈ W, l w = (finrank ℚ F : ℝ) * ∑ p ∈ w174202, Real.log (p : ℝ) := by
    have hdisj : (w174202 : Set ℕ).PairwiseDisjoint w043171 := by
      intro p hp p' hp' w713276
      show Disjoint (w043171 p) (w043171 p')
      refine Finset.disjoint_left.mpr fun w h1 h2 => w713276 ?_
      exact w567717 w p p' (hPprime p hp) (hPprime p' hp')
        ((hWp p w).mp h1).2 ((hWp p' w).mp h2).2
    rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hc : ∑ w ∈ w043171 p, l w = ∑ w ∈ w043171 p, -Real.log (w (p : F)) :=
      Finset.sum_congr rfl fun w hw => by
        simp only [l]; rw [hpf w p hp ((hWp p w).mp hw).2]
    rw [hc]
    exact w253947 p (hPprime p hp) (w043171 p) fun w =>
      ⟨fun h => ((hWp p w).mp h).2, fun h => (hWp p w).mpr ⟨(hPprime p hp).ne_zero, h⟩⟩
  have w484146 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have w657095 : ∑ p ∈ w174202, Real.log (p : ℝ) ≤ (d : ℝ) ^ 2 * θ := by
    have h := hB ▸ hA
    have h' : (finrank ℚ F : ℝ) * ∑ p ∈ w174202, Real.log (p : ℝ) ≤ (finrank ℚ F : ℝ) * ((d : ℝ) ^ 2 * θ) := by
      linarith
    exact le_of_mul_le_mul_left h' w484146
  have w740289 : ∑ p ∈ (discr K).natAbs.primeFactors.filter (fun p => ¬ p₀ < p), Real.log (p : ℝ) ≤ 2 * p₀ :=
    w131647 p₀ _ fun p hp => ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1,
      not_lt.mp (Finset.mem_filter.mp hp).2⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not (discr K).natAbs.primeFactors (fun p => p₀ < p)
    (fun p => Real.log (p : ℝ))
  have w942951 := h7 K
  have w469865 : (0 : ℝ) ≤ (d : ℝ) ^ 2 := sq_nonneg _
  calc Real.log |(discr K : ℝ)|
      ≤ (d : ℝ) ^ 2 * ∑ p ∈ (discr K).natAbs.primeFactors, Real.log (p : ℝ) := w942951
    _ ≤ (d : ℝ) ^ 2 * ((d : ℝ) ^ 2 * θ + 2 * p₀) := by
        apply mul_le_mul_of_nonneg_left _ w469865
        rw [← hsplit]
        exact add_le_add w657095 w740289

theorem w043666 : w018216.v568754.w210908 := by
  intro K L _ _ _ _ j hj w p w105227 hw
  classical
  have hinj : Function.Injective (fun s : K →+* L => j.comp s) := fun s s' h =>
    RingHom.ext fun x => j.injective (RingHom.congr_fun h x)
  have hsurj : Function.Surjective (fun s : K →+* L => j.comp s) := fun σ => hj σ
  have hL : Fintype.card (K →+* L) = Module.finrank ℚ K := by
    rw [Fintype.card_of_bijective ⟨hinj, hsurj⟩, NumberField.Embeddings.card K w340002]
  exact _root_.w018216.w210908 hL p w105227 w hw

theorem w761453 : w018216.v568754.w921354 := w462989 w043666 w560160

end P

end w018216
