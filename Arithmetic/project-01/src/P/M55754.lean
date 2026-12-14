module
public import P.M50325

@[expose] public section

namespace w439130.w611278

open Module

section Trace

variable {K N : Type*} [Field K] [Field N]

private lemma w516519 (w905981 : ValuationSubring N) (f : K →+* N) (x : K) :
    x ∈ w905981.comap f ↔ w905981.valuation (f x) ≤ 1 := by
  rw [ValuationSubring.mem_comap, ValuationSubring.valuation_le_one_iff]

private lemma w422743 (w905981 : ValuationSubring N) (f : K →+* N) (b : w905981.comap f) :
    IsUnit b ↔ w905981.valuation (f b) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := (w516519 w905981 f _).1 (u : w905981.comap f).2
    have h2 := (w516519 w905981 f _).1
      ((u⁻¹ : (w905981.comap f)ˣ) : w905981.comap f).2
    have hmul : (u : w905981.comap f) * ((u⁻¹ : (w905981.comap f)ˣ) : w905981.comap f) = 1 := u.mul_inv
    have h3 := congrArg (fun z : w905981.comap f => w905981.valuation (f (z : K))) hmul
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one, map_mul, map_one] at h3
    refine le_antisymm h1 ?_
    calc (1 : w905981.ValueGroup) = _ := h3.symm
      _ ≤ w905981.valuation (f ((u : w905981.comap f) : K)) * 1 := by gcongr
      _ = _ := mul_one _
  · intro h
    have w055743 : (b : K) ≠ 0 := by
      intro h0
      rw [h0, map_zero, map_zero] at h
      exact zero_ne_one h
    have hinv : (b : K)⁻¹ ∈ w905981.comap f := by
      rw [w516519, map_inv₀, map_inv₀, h, inv_one]
    have hm : b * ⟨_, hinv⟩ = 1 := Subtype.ext (by simp [mul_inv_cancel₀ w055743])
    exact ⟨⟨b, ⟨_, hinv⟩, hm, by rw [mul_comm]; exact hm⟩, rfl⟩

private lemma w174183 (w905981 : ValuationSubring N) (f : K →+* N)
    (hA : IsDiscreteValuationRing (w905981.comap f)) :
    ∃ p : K, p ≠ 0 ∧ w905981.valuation (f p) < 1 ∧ ∀ c : K, c ≠ 0 → w905981.valuation (f c) ≤ 1 →
      ∃ m : ℕ, w905981.valuation (f c) = w905981.valuation (f p) ^ m := by
  have := hA
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (w905981.comap f)
  refine ⟨π, fun h => hπ.ne_zero (Subtype.ext (by simpa using h)), ?_, ?_⟩
  · exact lt_of_le_of_ne ((w516519 w905981 f _).1 π.2)
      (fun h => hπ.not_isUnit ((w422743 w905981 f π).2 h))
  · intro c hc hc1
    have w970366 : c ∈ w905981.comap f := (w516519 w905981 f c).2 hc1
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (x := (⟨c, w970366⟩ : w905981.comap f)) (fun h => hc (by simpa using congrArg Subtype.val h)) hπ
    have hu1 := (w422743 w905981 f (u : w905981.comap f)).1 u.isUnit
    have h3 := congrArg (fun z : w905981.comap f => w905981.valuation (f (z : K))) hu
    simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow] at h3
    refine ⟨m, ?_⟩
    calc w905981.valuation (f c) = _ := h3
      _ = _ := by rw [hu1, one_mul]

end Trace

section Independence

variable {F N : Type*} [Field F] [Field N] [Algebra F N]

private lemma w262356 (w905981 : ValuationSubring N) {ι : Type*}
    (x : ι → N) (hx : ∀ i, x i ≠ 0)
    (hd : ∀ i j (a b : F), a ≠ 0 → b ≠ 0 →
      w905981.valuation (algebraMap F N a * x i) = w905981.valuation (algebraMap F N b * x j) → i = j) :
    LinearIndependent F x := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum i hi
  by_contra hgi
  have w220495 : ∀ j, g j • x j = algebraMap F N (g j) * x j := fun j => Algebra.smul_def _ _
  set t := s.filter (fun j => g j ≠ 0) with ht
  have w571671 : i ∈ t := Finset.mem_filter.2 ⟨hi, hgi⟩
  obtain ⟨k, w666504, w364776⟩ :=
    t.exists_max_image (fun j => w905981.valuation (algebraMap F N (g j) * x j)) ⟨i, w571671⟩
  have hk : g k ≠ 0 := (Finset.mem_filter.1 w666504).2
  have w779346 : ∑ j ∈ t, algebraMap F N (g j) * x j = 0 := by
    simp_rw [w220495] at hsum
    rw [← hsum, ht, Finset.sum_filter_of_ne]
    intro j _ hj h0
    exact hj (by rw [h0, map_zero, zero_mul])
  have w532320 : w905981.valuation (algebraMap F N (g k) * x k) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (mul_ne_zero ((map_ne_zero _).2 hk) (hx k))
  have w220781 : w905981.valuation (∑ j ∈ t.erase k, algebraMap F N (g j) * x j) <
      w905981.valuation (algebraMap F N (g k) * x k) := by
    refine Valuation.map_sum_lt _ w532320 (fun j hj => lt_of_le_of_ne ?_ ?_)
    · exact w364776 j (Finset.mem_of_mem_erase hj)
    · intro h
      exact Finset.ne_of_mem_erase hj
        (hd j k (g j) (g k) (Finset.mem_filter.1 (Finset.mem_of_mem_erase hj)).2 hk h)
  rw [← Finset.add_sum_erase t _ w666504] at w779346
  have := Valuation.map_add_eq_of_lt_left _ w220781
  rw [w779346, map_zero] at this
  exact w532320 this.symm

private lemma w660417 (w905981 : ValuationSubring N) {x : N} (hx : x ≠ 0) (a b : F)
    (hb : b ≠ 0) (i d : ℕ)
    (h : w905981.valuation (algebraMap F N a * x ^ i) = w905981.valuation (algebraMap F N b * x ^ (i + d))) :
    w905981.valuation (x ^ d) = w905981.valuation (algebraMap F N (a / b)) := by
  have hxi : w905981.valuation (x ^ i) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hx)
  have hb' : w905981.valuation (algebraMap F N b) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hb)
  simp only [pow_add, map_mul] at h
  rw [← mul_assoc, mul_right_comm (w905981.valuation (algebraMap F N b))] at h
  have h2 := mul_right_cancel₀ hxi h
  rw [map_div₀, map_div₀, h2, mul_div_cancel_left₀ _ hb']

private lemma w841283 [FiniteDimensional F N] (w905981 : ValuationSubring N) {x : N}
    (hx : x ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ ∃ a : F, a ≠ 0 ∧ w905981.valuation (x ^ k) = w905981.valuation (algebraMap F N a) := by
  by_contra hno
  push Not at hno
  have hli : LinearIndependent F (fun i : Fin (finrank F N + 1) => x ^ (i : ℕ)) := by
    refine w262356 w905981 _ (fun i => pow_ne_zero _ hx) ?_
    intro i j a b ha hb h
    by_contra hij
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with hlt | hlt
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
      rw [hd, add_assoc] at h
      exact hno (d + 1) (Nat.succ_pos d) (a / b) (div_ne_zero ha hb)
        (w660417 w905981 hx a b hb _ _ h)
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
      rw [hd, add_assoc] at h
      exact hno (d + 1) (Nat.succ_pos d) (b / a) (div_ne_zero hb ha)
        (w660417 w905981 hx b a ha _ _ h.symm)
  have := hli.fintype_card_le_finrank
  simp at this

end Independence

private theorem w993614 {L' N : Type} [Field L'] [Field N]
    [Algebra L' N] (F : IntermediateField L' N) (w905981 : ValuationSubring N) [FiniteDimensional F N]
    (hA : IsDiscreteValuationRing (w905981.comap (algebraMap F N)))
    (E : IntermediateField L' N) (hFE : F ≤ E) :
    IsDiscreteValuationRing (w905981.comap (algebraMap E N)) := by
  classical
  obtain ⟨p, hp0, hp1, w675870⟩ := w174183 w905981 (algebraMap F N) hA
  set P : N := algebraMap F N p with hP
  have hP0 : w905981.valuation P ≠ 0 := (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hp0)
  have w647901 : P ∈ E := hFE p.2
  have w203289 : ∀ c : F, c ≠ 0 → w905981.valuation (algebraMap F N c) < 1 →
      w905981.valuation (algebraMap F N c) ≤ w905981.valuation P := by
    intro c hc hc1
    obtain ⟨m, hm⟩ := w675870 c hc hc1.le
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [hm, h0, pow_zero] at hc1
      exact absurd hc1 (lt_irrefl 1)
    · rw [hm]
      calc _ ≤ w905981.valuation P ^ 1 := pow_le_pow_right_of_le_one' hp1.le hpos
        _ = _ := pow_one _
  have hsep : ∀ γ δ : w905981.ValueGroup, w905981.valuation P ≤ γ → δ < 1 → γ < δ →
      ∀ a b : F, a ≠ 0 → b ≠ 0 →
        w905981.valuation (algebraMap F N a) * γ ≠ w905981.valuation (algebraMap F N b) * δ := by
    intro γ δ hγ hδ w970137 a b ha hb h
    have hva : w905981.valuation (algebraMap F N a) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 ha)
    have hc : w905981.valuation (algebraMap F N (b / a)) * δ = γ := by
      rw [map_div₀, map_div₀, div_mul_eq_mul_div, ← h, mul_div_cancel_left₀ _ hva]
    have hc1 : w905981.valuation (algebraMap F N (b / a)) < 1 := by
      by_contra w112245
      push Not at w112245
      have : δ ≤ γ := by
        rw [← hc]
        exact le_mul_of_one_le_left' w112245
      exact absurd w970137 (not_lt.2 this)
    have hcp := w203289 _ (div_ne_zero hb ha) hc1
    have : γ < w905981.valuation P :=
      calc γ = _ := hc.symm
        _ ≤ w905981.valuation P * δ := by gcongr
        _ < w905981.valuation P := mul_lt_of_lt_one_right (zero_lt_iff.2 hP0) hδ
    exact absurd hγ (not_le.2 this)
  set T : Set w905981.ValueGroup :=
    {γ | ∃ y ∈ E, w905981.valuation y = γ ∧ w905981.valuation P ≤ γ ∧ γ < 1} with hT
  have hTfin : T.Finite := by
    by_contra hinf
    obtain ⟨s, w941848, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (finrank F N + 1)
    have hmem : ∀ γ : s, ∃ y ∈ E, w905981.valuation y = γ ∧ w905981.valuation P ≤ γ ∧
        (γ : w905981.ValueGroup) < 1 :=
      fun γ => w941848 γ.2
    choose y w716559 hyv hyp hy1 using hmem
    have hli : LinearIndependent F y := by
      refine w262356 w905981 y (fun γ h => ?_) ?_
      · have := hyv γ
        rw [h, map_zero] at this
        exact hP0 (le_antisymm (this ▸ hyp γ) zero_le)
      · intro γ δ a b ha hb h
        rw [map_mul, map_mul, hyv, hyv] at h
        rcases lt_trichotomy (γ : w905981.ValueGroup) δ with hlt | heq | hgt
        · exact absurd h (hsep _ _ (hyp γ) (hy1 δ) hlt a b ha hb)
        · exact Subtype.ext heq
        · exact absurd h.symm (hsep _ _ (hyp δ) (hy1 γ) hgt b a hb ha)
    have := hli.fintype_card_le_finrank
    simp [hcard] at this
  have w790002 : w905981.valuation P ∈ T := ⟨P, w647901, rfl, le_rfl, hp1⟩
  obtain ⟨γ₀, ⟨ϖ, w999797, w451938, w116809, w591162⟩, hmax⟩ := Set.exists_max_image T id hTfin ⟨_, w790002⟩
  have w528902 : γ₀ ≠ 0 := fun h => hP0 (le_antisymm (h ▸ w116809) zero_le)
  have w845218 : ϖ ≠ 0 := fun h => w528902 (by rw [← w451938, h, map_zero])
  have w246230 : ∀ y ∈ E, w905981.valuation y < 1 → w905981.valuation y ≤ γ₀ := by
    intro y hy hy1
    by_cases w595624 : w905981.valuation P ≤ w905981.valuation y
    · exact hmax _ ⟨y, hy, rfl, w595624, hy1⟩
    · exact (lt_of_not_ge w595624).le.trans w116809
  have w800715 : ∀ y : N, y ≠ 0 → w905981.valuation y ≤ 1 → ∃ M : ℕ, γ₀ ^ M ≤ w905981.valuation y := by
    intro y hy0 hy1
    obtain ⟨k, hk, a, ha, hya⟩ := w841283 (F := F) w905981 hy0
    rw [map_pow] at hya
    obtain ⟨m, hm⟩ := w675870 a ha (by rw [← hya]; exact pow_le_one' hy1 k)
    obtain ⟨k', hk', c, hc, w961286⟩ := w841283 (F := F) w905981 w845218
    rw [map_pow, w451938] at w961286
    have hc1 : w905981.valuation (algebraMap F N c) < 1 := by
      rw [← w961286]
      exact pow_lt_one₀ zero_le w591162 hk'.ne'
    have w860387 := w203289 c hc hc1
    refine ⟨k' * m, ?_⟩
    calc γ₀ ^ (k' * m) = (γ₀ ^ k') ^ m := pow_mul _ _ _
      _ ≤ w905981.valuation P ^ m := by rw [w961286]; gcongr
      _ = w905981.valuation y ^ k := by rw [← hm, hya]
      _ ≤ w905981.valuation y ^ 1 := pow_le_pow_right_of_le_one' hy1 hk
      _ = w905981.valuation y := pow_one _
  have w462571 : ∀ y ∈ E, y ≠ 0 → w905981.valuation y ≤ 1 → ∃ n : ℕ, w905981.valuation y = γ₀ ^ n := by
    intro y w716559 hy0 hy1
    have hex : ∃ M : ℕ, ¬ w905981.valuation y ≤ γ₀ ^ (M + 1) := by
      obtain ⟨M, hM⟩ := w800715 y hy0 hy1
      exact ⟨M, not_le.2 ((pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.2 w528902) w591162
        (Nat.lt_succ_self M)).trans_le hM)⟩
    refine ⟨Nat.find hex, ?_⟩
    set n := Nat.find hex with hn
    have w907076 : w905981.valuation y ≤ γ₀ ^ n := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · rw [h0, pow_zero]
        exact hy1
      · obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_lt hpos
        have := Nat.find_min hex (show n' < Nat.find hex by omega)
        rw [not_not] at this
        rw [hn', zero_add]
        exact this
    refine le_antisymm w907076 (not_lt.1 fun hlt => ?_)
    have w332046 : y / ϖ ^ n ∈ E := div_mem w716559 (pow_mem w999797 n)
    have hyz : w905981.valuation y = w905981.valuation (y / ϖ ^ n) * γ₀ ^ n := by
      have h5 : w905981.valuation (y / ϖ ^ n * ϖ ^ n) = w905981.valuation y := by
        rw [div_mul_cancel₀ _ (pow_ne_zero _ w845218)]
      rw [map_mul, map_pow, w451938] at h5
      exact h5.symm
    have w922698 : w905981.valuation (y / ϖ ^ n) < 1 := by
      by_contra w112245
      push Not at w112245
      have : γ₀ ^ n ≤ w905981.valuation y := by
        rw [hyz]
        exact le_mul_of_one_le_left' w112245
      exact absurd hlt (not_lt.2 this)
    have w818650 := w246230 _ w332046 w922698
    have hfin : w905981.valuation y ≤ γ₀ ^ (n + 1) := by
      rw [hyz, pow_succ']
      gcongr
    exact Nat.find_spec hex hfin
  have w222477 : (⟨ϖ, w999797⟩ : E) ∈ w905981.comap (algebraMap E N) :=
    (w516519 w905981 _ _).2 (w451938 ▸ w591162.le)
  set B := w905981.comap (algebraMap E N) with hB
  let w : B := ⟨⟨ϖ, w999797⟩, w222477⟩
  have hwv : w905981.valuation (algebraMap E N (w : E)) = γ₀ := w451938
  have w399561 : ∀ b : B, w905981.valuation (algebraMap E N (b : E)) ≤ 1 :=
    fun b => (w516519 w905981 _ _).1 b.2
  have hirr : Irreducible w := by
    refine irreducible_iff.2 ⟨fun hu => ?_, fun a b hab => ?_⟩
    · rw [w422743, hwv] at hu
      exact absurd hu w591162.ne
    · by_contra w247376
      push Not at w247376
      have w350689 : w905981.valuation (algebraMap E N (a : E)) < 1 :=
        lt_of_le_of_ne (w399561 a) (fun h => w247376.1 ((w422743 w905981 _ a).2 h))
      have hb1 : w905981.valuation (algebraMap E N (b : E)) < 1 :=
        lt_of_le_of_ne (w399561 b) (fun h => w247376.2 ((w422743 w905981 _ b).2 h))
      have w158765 := w246230 _ (a : E).2 w350689
      have hb2 := w246230 _ (b : E).2 hb1
      have h3 := congrArg (fun z : B => w905981.valuation (algebraMap E N (z : E))) hab
      simp only [MulMemClass.coe_mul, map_mul] at h3
      rw [hwv] at h3
      have : γ₀ < γ₀ :=
        calc γ₀ = _ := h3
          _ ≤ γ₀ * γ₀ := mul_le_mul' w158765 hb2
          _ < γ₀ := mul_lt_of_lt_one_right (zero_lt_iff.2 w528902) w591162
      exact lt_irrefl _ this
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨w, hirr, fun {x} hx => ?_⟩
  have hxE : ((x : E) : N) ∈ E := (x : E).2
  have hx0 : ((x : E) : N) ≠ 0 := by
    intro h
    apply hx
    ext
    simpa using h
  obtain ⟨n, hn⟩ := w462571 _ hxE hx0 (w399561 x)
  have hw0 : (w : E) ≠ 0 := by
    intro h
    apply w845218
    simpa [w] using congrArg (fun e : E => (e : N)) h
  have hn' : w905981.valuation (algebraMap E N (x : E)) = γ₀ ^ n := hn
  have w107972 : w905981.valuation (algebraMap E N ((x : E) / (w : E) ^ n)) = 1 := by
    rw [map_div₀, map_pow, map_div₀, map_pow, hwv, hn', div_self (pow_ne_zero _ w528902)]
  have huB : (x : E) / (w : E) ^ n ∈ B := (w516519 w905981 _ _).2 w107972.le
  have hu : IsUnit (⟨_, huB⟩ : B) := (w422743 w905981 _ _).2 w107972
  refine ⟨n, hu.unit, Subtype.ext ?_⟩
  simp only [IsUnit.unit_spec, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
  field_simp

theorem w063286 : w342413 := by
  intro L' N _ _ _ _ F w905981 hfin hA E hFE
  exact w993614 F w905981 hA E hFE

end w439130.w611278
