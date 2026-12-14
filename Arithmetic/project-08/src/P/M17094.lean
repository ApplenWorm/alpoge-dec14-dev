import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w907240

variable {O K : Type} [CommRing O] [Field K] [Algebra O K]

def v807956 (R : Subalgebra O K) (W : ValuationSubring K) : Subalgebra O K where
  carrier := {f | ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R}
  mul_mem' := by
    rintro f g ⟨s, hs, hs1, w827350⟩ ⟨t, ht, w038255, w111155⟩
    refine ⟨s * t, R.mul_mem hs ht, by rw [map_mul, hs1, w038255, one_mul], ?_⟩
    have e : s * t * (f * g) = (s * f) * (t * g) := by ring
    rw [e]; exact R.mul_mem w827350 w111155
  add_mem' := by
    rintro f g ⟨s, hs, hs1, w827350⟩ ⟨t, ht, w038255, w111155⟩
    refine ⟨s * t, R.mul_mem hs ht, by rw [map_mul, hs1, w038255, one_mul], ?_⟩
    have e : s * t * (f + g) = t * (s * f) + s * (t * g) := by ring
    rw [e]; exact R.add_mem (R.mul_mem ht w827350) (R.mul_mem hs w111155)
  algebraMap_mem' a := ⟨1, R.one_mem, map_one _, by rw [one_mul]; exact R.algebraMap_mem a⟩

theorem w918562 {R : Subalgebra O K} {W : ValuationSubring K} {f : K} :
    f ∈ v807956 R W ↔ ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R := Iff.rfl

theorem w399731 {W : ValuationSubring K} {s : K} (h : W.valuation s = 1) : s ≠ 0 := by
  rintro rfl; rw [map_zero] at h; exact zero_ne_one h

theorem w324938 (R : Subalgebra O K) (W : ValuationSubring K) : R ≤ v807956 R W :=
  fun f hf => ⟨1, R.one_mem, map_one _, by rw [one_mul]; exact hf⟩

theorem v400669 {R : Subalgebra O K} {W : ValuationSubring K} {s : K} (hs : s ∈ R)
    (h : W.valuation s = 1) : s⁻¹ ∈ v807956 R W :=
  ⟨s, hs, h, by rw [mul_inv_cancel₀ (w399731 h)]; exact R.one_mem⟩

theorem w033326 {R : Subalgebra O K} {W : ValuationSubring K} (hR : (R : Set K) ⊆ W) {f : K}
    (hf : f ∈ v807956 R W) : f ∈ W := by
  obtain ⟨s, hs, hs1, w827350⟩ := hf
  have h := (W.valuation_le_one_iff _).2 (hR w827350)
  rw [map_mul, hs1, one_mul] at h
  exact (W.valuation_le_one_iff _).1 h

end w907240

theorem w907240 : w542655 := by
  intro w960237 w419171 hComp w691173 w877457 w649681 M Γ Q hQ
  obtain ⟨-, W, hWV, hW⟩ := hComp M.K Γ.L Γ.V Γ.ρ Q Γ.w069986
  have w290829 : Over M.O W := fun a => ((hW ⟨_, Γ.base a⟩).1).2 (by rw [Γ.const]; exact hQ _)
  obtain ⟨c, hc, w673740⟩ := M.atlas.cover W w290829
  have w093242 : (c.1 : Set M.K) ⊆ Γ.V := fun x hx => hWV (w673740 hx)
  obtain ⟨⟨B, hB, w908729⟩, u, hu, hu1, w707981⟩ := w649681 M Γ c hc w093242
  set A := w907240.v807956 c.1 W with hA
  have w456188 : ∀ {f}, f ∈ A → f ∈ W := fun hf => w907240.w033326 w673740 hf
  have w970366 : c.1 ≤ A := w907240.w324938 c.1 W
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hinj : Function.Injective (algebraMap M.O M.K) := by
    rw [IsScalarTower.algebraMap_eq M.O M.F M.K]
    exact (algebraMap M.F M.K).injective.comp (IsFractionRing.injective M.O M.F)
  have step : ∀ f ∈ Γ.V, ϖ • f ∈ A → f ∈ A := by
    rintro f w118556 ⟨s, hs, hs1, w827350⟩
    have hρ : Γ.ρ ⟨_, w093242 w827350⟩ = 0 := by
      have e : (⟨_, w093242 w827350⟩ : Γ.V) = ⟨s, w093242 hs⟩ * ⟨_, Γ.base ϖ⟩ * ⟨f, w118556⟩ := by
        apply Subtype.ext
        show s * (ϖ • f) = s * algebraMap M.O M.K ϖ * f
        rw [Algebra.smul_def]; ring
      have hr : IsLocalRing.residue M.O ϖ = 0 :=
        (IsLocalRing.residue_eq_zero_iff ϖ).2 (hmax ▸ Ideal.mem_span_singleton_self ϖ)
      rw [e, map_mul, map_mul, Γ.const, hr, map_zero, mul_zero, zero_mul]
    obtain ⟨a', ha', b', hb', he⟩ := w707981 ⟨_, w093242 w827350⟩ w827350 hρ
    rw [hmax] at ha'
    obtain ⟨a'', rfl⟩ := Ideal.mem_span_singleton'.1 ha'
    refine ⟨u.1 * s, c.1.mul_mem hu hs, ?_, ?_⟩
    · rw [map_mul, hs1, mul_one]; exact (hW u).2.2 (by rw [hu1, map_one])
    · have w845218 : algebraMap M.O M.K ϖ ≠ 0 := (map_ne_zero_iff _ hinj).2 hϖ.ne_zero
      have e : u.1 * s * f = a'' • b' := by
        apply mul_left_cancel₀ w845218
        have w681963 : u.1 * (s * (ϖ • f)) = (a'' * ϖ) • b' := he
        simp only [Algebra.smul_def, map_mul] at w681963 ⊢
        linear_combination w681963
      rw [e]; exact c.1.smul_mem hb' a''
  have pow : ∀ n : ℕ, ∀ f ∈ Γ.V, ϖ ^ n • f ∈ A → f ∈ A := by
    intro n
    induction n with
    | zero => intro f _ h; simpa using h
    | succ n ih =>
      intro f w118556 h
      refine step f w118556 (ih _ ?_ (by rw [smul_smul, ← pow_succ]; exact h))
      rw [Algebra.smul_def]; exact Γ.V.mul_mem _ _ (Γ.base ϖ) w118556
  refine ⟨A, ⟨hQ, fun f hf => hWV (w456188 hf), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  ·
    ext q
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact (hW f).1.1 (w456188 hf)
    · intro hq
      have w898619 : ((B.toSubring : Subring Γ.L) : Set Γ.L) ⊆ Q := by
        intro x hx
        have hx' : x ∈ (B : Set Γ.L) := hx
        rw [hB] at hx'
        obtain ⟨g, hg, rfl⟩ := hx'
        exact (hW g).1.1 (w673740 hg)
      obtain ⟨-, -, hloc⟩ := w960237 Γ.L B.toSubring w908729.w535623 w908729.fraction
      obtain ⟨s', hs', w559941, w403764⟩ := (hloc Q w898619).1 q hq
      have hs'' : s' ∈ (B : Set Γ.L) := hs'
      have hsq : s' * q ∈ (B : Set Γ.L) := w403764
      rw [hB] at hs'' hsq
      obtain ⟨s, hs, rfl⟩ := hs''
      obtain ⟨b, hb, hbq⟩ := hsq
      have hs1 : W.valuation s.1 = 1 := (hW s).2.2 w559941
      have hs0 : s.1 ≠ 0 := w907240.w399731 hs1
      have hfA : b.1 * s.1⁻¹ ∈ A :=
        ⟨s.1, hs, hs1, by rw [mul_comm, mul_assoc, inv_mul_cancel₀ hs0, mul_one]; exact hb⟩
      refine ⟨⟨_, hWV (w456188 hfA)⟩, hfA, ?_⟩
      have w782775 : Γ.ρ s ≠ 0 := fun h => by rw [h, map_zero] at w559941; exact zero_ne_one w559941
      apply mul_left_cancel₀ w782775
      rw [← hbq, ← map_mul]
      congr 1
      apply Subtype.ext
      show s.1 * (b.1 * s.1⁻¹) = b.1
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
  ·
    intro f hf hf1
    have w716797 : W.valuation f.1 = 1 := (hW f).2.2 hf1
    obtain ⟨s, hs, hs1, w827350⟩ := hf
    refine ⟨s * f.1, w827350, by rw [map_mul, hs1, w716797, one_mul], ?_⟩
    rw [mul_assoc, mul_inv_cancel₀ (w907240.w399731 w716797), mul_one]; exact hs
  ·
    have hnR : IsNoetherianRing c.1 := (w419171 M.O M.K c.1 c.2 (M.atlas.w667821 c hc)).1
    let S : Submonoid c.1 :=
      { carrier := {s | W.valuation (s : M.K) = 1}
        one_mem' := by simp
        mul_mem' := by
          intro a b ha hb
          show W.valuation ((a : M.K) * b) = 1
          rw [map_mul, ha, hb, one_mul] }
    let _ : Algebra c.1 A := (Subalgebra.inclusion w970366).toRingHom.toAlgebra
    have : IsLocalization S A :=
      { map_units := fun y => by
          refine isUnit_iff_exists_inv.2 ⟨⟨_, w907240.v400669 y.1.2 y.2⟩, ?_⟩
          apply Subtype.ext
          show (y.1 : M.K) * (y.1 : M.K)⁻¹ = 1
          exact mul_inv_cancel₀ (w907240.w399731 y.2)
        surj := fun z => by
          obtain ⟨s, hs, hs1, w240261⟩ := z.2
          refine ⟨(⟨_, w240261⟩, ⟨⟨s, hs⟩, hs1⟩), ?_⟩
          apply Subtype.ext
          show (z : M.K) * s = s * z
          ring
        exists_of_eq := fun {x y} h => ⟨1, by
          have e' := congrArg (fun a : A => (a : M.K)) h
          have e : (x : M.K) = y := e'
          rw [Subtype.ext e]⟩ }
    exact IsLocalization.isNoetherianRing S A hnR
  ·
    intro f w118556 a ha haf
    obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
    refine pow n f w118556 ?_
    have h := A.smul_mem haf (↑v⁻¹ : M.O)
    rwa [smul_smul, ← mul_assoc, Units.inv_mul, one_mul] at h
  ·
    intro f hf
    obtain ⟨w776756, -, hmem⟩ := w691173 M c hc
    let C : Subring M.K :=
      { carrier := {g | ∃ a : M.O, a ≠ 0 ∧ a • g ∈ A}
        zero_mem' := ⟨1, one_ne_zero, by rw [smul_zero]; exact A.zero_mem⟩
        one_mem' := ⟨1, one_ne_zero, by rw [one_smul]; exact A.one_mem⟩
        add_mem' := by
          rintro g h ⟨a, ha, w535100⟩ ⟨b, hb, w514821⟩
          refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
          have e : (a * b) • (g + h) = b • (a • g) + a • (b • h) := by
            simp only [Algebra.smul_def, map_mul]; ring
          rw [e]; exact A.add_mem (A.smul_mem w535100 b) (A.smul_mem w514821 a)
        mul_mem' := by
          rintro g h ⟨a, ha, w535100⟩ ⟨b, hb, w514821⟩
          refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
          have e : (a * b) • (g * h) = (a • g) * (b • h) := by
            simp only [Algebra.smul_def, map_mul]; ring
          rw [e]; exact A.mul_mem w535100 w514821
        neg_mem' := by
          rintro g ⟨a, ha, w535100⟩
          exact ⟨a, ha, by rw [smul_neg]; exact A.neg_mem w535100⟩ }
    have hle : (Algebra.adjoin M.F (c.1 : Set M.K)).toSubring ≤ C := by
      intro g hg
      obtain ⟨a, ha, w535100⟩ := (hmem g).1 hg
      exact ⟨a, ha, w970366 w535100⟩
    obtain ⟨w330382, -, -⟩ :=
      w960237 M.K (Algebra.adjoin M.F (c.1 : Set M.K)).toSubring w776756.w535623 w776756.fraction
    have hfC : f ∈ C := by
      refine w330382 C hle f (fun W' hW' => hf W' (fun x => hW' ?_) (fun g hg => hW' ?_))
      · obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors M.O) x
        refine ⟨q, nonZeroDivisors.ne_zero q.2, ?_⟩
        have e : (q : M.O) • algebraMap M.F M.K x = algebraMap M.O M.K p := by
          rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K,
            IsScalarTower.algebraMap_apply M.O M.F M.K p, ← map_mul, mul_comm]
          exact congrArg _ hpq
        rw [e]; exact A.algebraMap_mem p
      · exact ⟨1, one_ne_zero, by rw [one_smul]; exact hg⟩
    exact hfC
  ·
    refine ⟨c, hc, w970366, fun f hf => ?_⟩
    obtain ⟨s, hs, hs1, w827350⟩ := hf
    exact ⟨s, hs, w907240.w399731 hs1, w907240.v400669 hs hs1, w827350⟩

end w439130.w285463
