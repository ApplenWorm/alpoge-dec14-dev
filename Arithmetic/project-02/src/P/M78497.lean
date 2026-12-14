import P.M58392

noncomputable section

namespace w439130.w285463

open w705092

namespace w873460

open IsLocalRing Polynomial


theorem transfer {M : v827334} {W W' : ValuationSubring M.K} {c c' : Subalgebra M.O M.K × M.K}
    (hc : c ∈ M.w961102) (hc' : c' ∈ M.w961102) (hW : (c.1 : Set M.K) ⊆ W)
    (hW' : (c.1 : Set M.K) ⊆ W') (w789555 : ∀ b ∈ c.1, W.valuation b < 1 ↔ W'.valuation b < 1)
    (h' : (c'.1 : Set M.K) ⊆ W') (y : M.K) (hy : y ∈ c'.1) :
    y ∈ W ∧ (W.valuation y = 1 ↔ W'.valuation y = 1) := by
  obtain ⟨s, hs, hs1, hsy⟩ := M.atlas.separated W' c hc c' hc' hW' h' y hy
  have w217322 : W.valuation s = 1 := by
    rcases ((W.valuation_le_one_iff s).2 (hW hs)).lt_or_eq with h | h
    · exact absurd ((w789555 s hs).1 h) (by rw [hs1]; exact lt_irrefl 1)
    · exact h
  have w699456 : W.valuation (s * y) ≤ 1 := (W.valuation_le_one_iff _).2 (hW hsy)
  rw [map_mul, w217322, one_mul] at w699456
  have hy' : W'.valuation y ≤ 1 := (W'.valuation_le_one_iff _).2 (h' hy)
  have key := w789555 (s * y) hsy
  rw [map_mul, map_mul, w217322, hs1, one_mul, one_mul] at key
  refine ⟨(W.valuation_le_one_iff _).1 w699456, ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · rcases hy'.lt_or_eq with h2 | h2
    · exact absurd (key.2 h2) (by rw [h1]; exact lt_irrefl 1)
    · exact h2
  · rcases w699456.lt_or_eq with h2 | h2
    · exact absurd (key.1 h2) (by rw [h1]; exact lt_irrefl 1)
    · exact h2

theorem w735511 {M : v827334} {Γ : w233111 M} {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K}
    (hA : w214054 Γ Q A) {W W' : ValuationSubring M.K} (w628636 : w685947 W' (A : Set M.K))
    {c : Subalgebra M.O M.K × M.K} (hc : c ∈ M.w961102) (hW : (c.1 : Set M.K) ⊆ W)
    (hW' : (c.1 : Set M.K) ⊆ W') (w789555 : ∀ b ∈ c.1, W.valuation b < 1 ↔ W'.valuation b < 1) :
    w685947 W (A : Set M.K) := by
  obtain ⟨c', hc', hle, hloc⟩ := hA.w667821
  have h' : (c'.1 : Set M.K) ⊆ W' := fun y hy => w628636.1 (hle hy)
  have hT := transfer hc hc' hW hW' w789555 h'
  have key : ∀ f ∈ A, W.valuation f ≤ 1 ∧ (W.valuation f = 1 → W'.valuation f = 1) := by
    intro f hf
    obtain ⟨s, hs, hs0, w585401, w827350⟩ := hloc f hf
    have w497691 : W'.valuation s = 1 :=
      (W'.valuation_eq_one_iff ⟨s, w628636.1 (hle hs)⟩).1
        (IsUnit.of_mul_eq_one ⟨s⁻¹, w628636.1 w585401⟩ (Subtype.ext (by simp [hs0])))
    have w832903 : W.valuation s = 1 := (hT s hs).2.2 w497691
    obtain ⟨w418136, w755326⟩ := hT (s * f) w827350
    have hvf : W.valuation (s * f) = W.valuation f := by rw [map_mul, w832903, one_mul]
    have w832276 : W'.valuation (s * f) = W'.valuation f := by rw [map_mul, w497691, one_mul]
    refine ⟨?_, fun h1 => ?_⟩
    · rw [← hvf]; exact (W.valuation_le_one_iff _).2 w418136
    · rw [← w832276]; exact w755326.1 (by rw [hvf]; exact h1)
  exact ⟨fun f hf => (W.valuation_le_one_iff f).1 (key f hf).1,
    fun f hf h1 => w628636.2 f hf ((key f hf).2 h1)⟩


theorem v616541 {M : v827334} (B : Subalgebra M.O M.K) (p : Ideal B)
    (hp : p ∈ (Ideal.map (algebraMap M.O B) (maximalIdeal M.O)).minimalPrimes) (z : B)
    (het : (aeval z : M.O[X] →ₐ[M.O] B).toRingHom.Etale)
    (h : M.O[X]) (hh : aeval z h ∈ p) (n : ℕ) : h.coeff n ∈ maximalIdeal M.O := by
  let _ : Algebra M.O[X] B := (aeval z : M.O[X] →ₐ[M.O] B).toRingHom.toAlgebra
  have : Module.Flat M.O[X] B := (RingHom.Etale.iff_flat_and_formallyUnramified.1 het).1
  have : Algebra.HasGoingDown M.O[X] B := Algebra.HasGoingDown.of_flat
  have : (Ideal.map (C : M.O →+* M.O[X]) (maximalIdeal M.O)).IsPrime :=
    Ideal.isPrime_map_C_of_isPrime
  have : p.IsPrime := hp.1.1
  have w775492 : ∀ a, algebraMap M.O[X] B (C a) = algebraMap M.O B a := fun a => aeval_C z a
  have hle : Ideal.map (C : M.O →+* M.O[X]) (maximalIdeal M.O) ≤ p.under M.O[X] := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    show algebraMap M.O[X] B (C a) ∈ p
    rw [w775492]
    exact hp.1.2 (Ideal.mem_map_of_mem _ ha)
  have heq : Ideal.map (C : M.O →+* M.O[X]) (maximalIdeal M.O) = p.under M.O[X] := by
    by_contra w713276
    obtain ⟨P, hPp, hP, hlo⟩ :=
      Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt p (lt_of_le_of_ne hle w713276)
    have hIP : Ideal.map (algebraMap M.O B) (maximalIdeal M.O) ≤ P := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      have h1 : C a ∈ P.under M.O[X] := by
        rw [← hlo.over]; exact Ideal.mem_map_of_mem _ ha
      show algebraMap M.O B a ∈ P
      rw [← w775492]; exact h1
    have hpP : p ≤ P := hp.2 ⟨hP, hIP⟩ hPp
    apply w713276
    rw [hlo.over, le_antisymm hPp hpP]
  have : h ∈ p.under M.O[X] := hh
  rw [← heq] at this
  exact Ideal.mem_map_C_iff.1 this n

theorem w435279 {K : Type} [Field K] (A : Subring K) (p : Ideal A) [p.IsPrime] :
    ∃ V' : ValuationSubring K, (∀ y ∈ A, y ∈ V') ∧ ∀ y : A, V'.valuation y.1 < 1 ↔ y ∈ p := by
  obtain ⟨V', hle, hloc⟩ := (LocalSubring.ofPrime A p).exists_le_valuationSubring
  have hB : ∀ y ∈ A, y ∈ V' := fun y hy => hle (LocalSubring.le_ofPrime A p hy)
  refine ⟨V', hB, fun y => ?_⟩
  rw [← not_iff_not]
  have h1 : ¬ V'.valuation y.1 < 1 ↔ IsUnit (⟨y.1, hB _ y.2⟩ : V') := by
    rw [V'.valuation_eq_one_iff]
    exact ⟨fun h => le_antisymm (V'.valuation_le_one _) (not_lt.1 h), fun h => by
      rw [show V'.valuation y.1 = 1 from h]; exact lt_irrefl 1⟩
  rw [h1, ← Ideal.mem_primeCompl_iff,
    ← IsLocalization.AtPrime.isUnit_to_map_iff (LocalSubring.ofPrime A p).toSubring p y]
  constructor
  · intro hu
    exact hloc.map_nonunit _ hu
  · intro hu
    exact hu.map (Subring.inclusion hle)

def w118672 {R K : Type} [CommRing R] [Field K] [Algebra R K] (B : Subalgebra R K) :
    B.toSubring →+* B := RingHom.id B

theorem w391240 (M : v827334) (c : Subalgebra M.O M.K × M.K) (hc : c ∈ M.w961102)
    (p : Ideal c.1) (hp : p ∈ (Ideal.map (algebraMap M.O c.1) (maximalIdeal M.O)).minimalPrimes) :
    ∃ Γ' : w233111 M, (∀ y ∈ c.1, y ∈ Γ'.V) ∧ ∀ y : c.1, Γ'.V.valuation y.1 < 1 → y ∈ p := by
  obtain ⟨_, hz, het⟩ := M.atlas.w667821 c hc
  have : p.IsPrime := hp.1.1
  have : (p.comap (w118672 c.1)).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨V', hB, w107972⟩ := w435279 c.1.toSubring (p.comap (w118672 c.1))
  have w616323 : ∀ y : c.1, V'.valuation y.1 < 1 ↔ y ∈ p := fun y => w107972 y
  let φ : M.O →+* V' :=
    (algebraMap M.O M.K).codRestrict V' (fun a => hB _ (c.1.algebraMap_mem a))
  have hφ : IsLocalHom φ := ⟨fun a ha => by
    by_contra hna
    have hp' : algebraMap M.O c.1 a ∈ p :=
      hp.1.2 (Ideal.mem_map_of_mem _ ((mem_maximalIdeal a).2 hna))
    have h1 := (w616323 (algebraMap M.O c.1 a)).2 hp'
    have h2 := (V'.valuation_eq_one_iff (φ a)).1 ha
    exact absurd h2 (ne_of_lt h1)⟩
  let _ : Algebra M.v760515 (ResidueField V') := (ResidueField.map φ).toAlgebra
  let x : V' := ⟨c.2, hB _ hz⟩
  have w208364 : Transcendental M.v760515 (residue V' x) := by
    rintro ⟨q, w190203, hq⟩
    obtain ⟨h, rfl⟩ := Polynomial.map_surjective (residue M.O) residue_surjective q
    let ι : c.1 →+* V' := (c.1.val.toRingHom).codRestrict V' (fun y => hB _ y.2)
    have e : ((aeval (residue V' x)).toRingHom.comp (mapRingHom (residue M.O)) :
        M.O[X] →+* ResidueField V') =
        (residue V').comp (ι.comp (aeval (⟨c.2, hz⟩ : c.1)).toRingHom) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · show aeval (residue V' x) (Polynomial.map (residue M.O) (C a)) =
          residue V' (ι (aeval (⟨c.2, hz⟩ : c.1) (C a)))
        rw [Polynomial.map_C, aeval_C, aeval_C]
        show ResidueField.map φ (residue M.O a) = _
        rw [ResidueField.map_residue]
        rfl
      · show aeval (residue V' x) (Polynomial.map (residue M.O) Polynomial.X) =
          residue V' (ι (aeval (⟨c.2, hz⟩ : c.1) Polynomial.X))
        rw [Polynomial.map_X, aeval_X, aeval_X]
        rfl
    have h2 : residue V' (ι (aeval (⟨c.2, hz⟩ : c.1) h)) = 0 :=
      (RingHom.congr_fun e h).symm.trans hq
    rw [residue_eq_zero_iff, V'.valuation_lt_one_iff] at h2
    have h3 := v616541 c.1 p hp _ het h ((w616323 (aeval (⟨c.2, hz⟩ : c.1) h)).1 h2)
    apply w190203
    ext n
    rw [coeff_map, coeff_zero, residue_eq_zero_iff]
    exact h3 n
  let Γ' : w233111 M :=
    { V := V'
      L := ResidueField V'
      ρ := residue V'
      w069986 := residue_surjective
      base := fun a => hB _ (c.1.algebraMap_mem a)
      const := fun a => (ResidueField.map_residue φ a).symm
      w630204 := ⟨c, hc, fun y hy => hB y hy, x, rfl, w208364⟩ }
  exact ⟨Γ', hB, fun y hy => (w616323 y).1 hy⟩

end w873460

theorem w873460 : w763374 := by
  intro b M Γ W hW
  obtain ⟨c, hc, w673740⟩ := M.atlas.cover W hW.1
  let w152798 : c.1 →+* W := (c.1.val.toRingHom).codRestrict W (fun y => w673740 y.2)
  let m : Ideal c.1 := (IsLocalRing.maximalIdeal W).comap w152798
  have hm : ∀ y : c.1, y ∈ m ↔ W.valuation y.1 < 1 := fun y => W.valuation_lt_one_iff (w152798 y)
  have : m.IsPrime := Ideal.comap_isPrime _ _
  have hIm : Ideal.map (algebraMap M.O c.1) (IsLocalRing.maximalIdeal M.O) ≤ m := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    exact (hm (algebraMap M.O c.1 a)).2 (hW.2 a ha)
  obtain ⟨p, hp, w527694⟩ := Ideal.exists_minimalPrimes_le hIm
  obtain ⟨Γ', hB', w616323⟩ := w873460.w391240 M c hc p hp
  have hV : Γ.V = Γ'.V := b.w246994 M Γ Γ'
  have w648258 : ∀ y ∈ c.1, y ∈ Γ.V := fun y hy => by rw [hV]; exact hB' y hy
  have hVW : ∀ y : c.1, Γ.V.valuation y.1 < 1 → W.valuation y.1 < 1 := fun y hy =>
    (hm y).1 (w527694 (w616323 y (by rw [← hV]; exact hy)))
  have hunit : ∀ y : c.1, ¬ W.valuation y.1 < 1 → Γ.V.valuation y.1 = 1 := fun y hy =>
    le_antisymm ((Γ.V.valuation_le_one_iff _).2 (w648258 _ y.2))
      (not_lt.1 (fun h => hy (hVW y h)))
  let m' : Ideal c.1.toSubring := m.comap (w873460.w118672 c.1)
  have : m'.IsPrime := Ideal.comap_isPrime _ _
  let w669257 := LocalSubring.ofPrime c.1.toSubring m'
  have w299906 : ∀ x : w669257.toSubring, x.1 ∈ Γ.V := by
    intro x
    obtain ⟨⟨y, s⟩, w336925⟩ := IsLocalization.surj m'.primeCompl x
    have e : x.1 * (s : c.1.toSubring).1 = y.1 := congrArg Subtype.val w336925
    have hs : ¬ W.valuation (s : c.1.toSubring).1 < 1 := fun h => s.2 ((hm _).2 h)
    have w127074 := hunit ⟨_, (s : c.1.toSubring).2⟩ hs
    have hy := (Γ.V.valuation_le_one_iff _).2 (w648258 _ y.2)
    rw [← e, map_mul, w127074, mul_one] at hy
    exact (Γ.V.valuation_le_one_iff _).1 hy
  let incl : w669257.toSubring →+* Γ.V := (w669257.toSubring.subtype).codRestrict Γ.V w299906
  let ρ' : w669257.toSubring →+* Γ.L := Γ.ρ.comp incl
  obtain ⟨Q, w227398, w669947⟩ := (LocalSubring.range ρ').exists_le_valuationSubring
  have hmem : ∀ x, ρ' x ∈ (LocalSubring.range ρ').toSubring := fun x => by
    rw [LocalSubring.range_toSubring]; exact RingHom.mem_range_self ρ' x
  let j : w669257.toSubring →+* (LocalSubring.range ρ').toSubring := ρ'.codRestrict _ hmem
  have hj : Function.Surjective j := by
    rintro ⟨u, hu⟩
    rw [LocalSubring.range_toSubring] at hu
    obtain ⟨x, rfl⟩ := hu
    exact ⟨x, rfl⟩
  have w610224 : IsLocalHom j := IsLocalHom.of_surjective j hj
  let w595790 : c.1 → w669257.toSubring := fun y => algebraMap c.1.toSubring w669257.toSubring ⟨y.1, y.2⟩
  have w321248 : ∀ y : c.1, IsUnit (w595790 y) ↔ ¬ W.valuation y.1 < 1 := fun y =>
    (IsLocalization.AtPrime.isUnit_to_map_iff w669257.toSubring m' (⟨y.1, y.2⟩ : c.1.toSubring)).trans
      (Ideal.mem_primeCompl_iff.trans (not_congr (hm y)))
  have w146387 : ∀ y : c.1, Γ.ρ ⟨y.1, w648258 _ y.2⟩ ∈ Q := fun y => w227398 (j (w595790 y)).2
  have w592612 : ∀ f : Γ.V, f.1 ∈ c.1 → Γ.ρ f ∈ Q := fun f hf => w146387 ⟨f.1, hf⟩
  have w376242 : ∀ y : c.1, Q.valuation (Γ.ρ ⟨y.1, w648258 _ y.2⟩) = 1 ↔ ¬ W.valuation y.1 < 1 := by
    intro y
    rw [← Q.valuation_eq_one_iff ⟨_, w146387 y⟩, ← w321248 y]
    constructor
    · intro hu
      exact w610224.map_nonunit _ (w669947.map_nonunit _ hu)
    · intro hu
      exact (hu.map j).map (Subring.inclusion w227398)
  obtain ⟨-, W'', -, w641503⟩ := b.w580426 M.K Γ.L Γ.V Γ.ρ Q Γ.w069986
  have w070215 : Over M.v760515 Q := by
    intro a
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective a
    rw [← Γ.const a]
    exact w592612 _ (c.1.algebraMap_mem a)
  obtain ⟨A, hA⟩ := b.w386423 M Γ Q w070215
  have w903433 : w685947 W'' (A : Set M.K) := by
    refine ⟨fun x hx => (w641503 ⟨x, hA.le hx⟩).1.2 ?_, fun x hx h1 =>
      hA.unit ⟨x, hA.le hx⟩ hx ((w641503 _).2.1 h1)⟩
    rw [← SetLike.mem_coe, ← hA.image]
    exact ⟨_, hx, rfl⟩
  have w907737 : (c.1 : Set M.K) ⊆ W'' := fun y hy => (w641503 ⟨y, w648258 y hy⟩).1.2 (w592612 _ hy)
  have w789555 : ∀ y ∈ c.1, W.valuation y < 1 ↔ W''.valuation y < 1 := by
    intro y hy
    have h1 := (w641503 ⟨y, w648258 y hy⟩).2
    have h2 := w376242 ⟨y, hy⟩
    have h3 : W''.valuation y ≤ 1 := (W''.valuation_le_one_iff _).2 (w907737 hy)
    constructor
    · intro h
      rcases h3.lt_or_eq with h4 | h4
      · exact h4
      · exact absurd h (h2.1 (h1.1 h4))
    · intro h
      by_contra h5
      exact (ne_of_lt h) (h1.2 (h2.2 h5))
  exact ⟨Q, A, hA, w873460.w735511 hA w903433 hc w673740 w907737 w789555⟩

end w439130.w285463
