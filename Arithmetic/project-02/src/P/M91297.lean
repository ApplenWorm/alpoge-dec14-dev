import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

namespace w537837

open w439130.V.w052580

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem w512850 {p m : ℕ} {S T : Set K} (h : S ⊆ T) {ω : w187923 L K p m}
    (hω : w818004 L p m S ω) : w818004 L p m T ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  exact ⟨t, c, z, fun a => h (hc a), fun a e i => h (hz a e i), rfl⟩

theorem w300993 (m p : ℕ) (a f : K) (τ : Fin p → K) :
    v532100 m (a • w172914 L p τ) f = v440608 L m τ (f * a ^ m) := by
  simp only [v532100, v440608]
  have h := (PiTensorProduct.tprod K (s := fun _ : Fin m => ⋀[K]^p Ω[K⁄L])).map_smul_univ
    (fun _ => a) (fun _ => w172914 L p τ)
  rw [h, smul_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem w087983 (X : v827334 L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.w667821 b)) :
    (X.w667821 b : Set K) ⊆ X.w461946 b q := fun y hy =>
  ⟨1, (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top, by simpa using hy⟩

theorem w063148 (X : v827334 L K) (b : Fin (X.M + 1)) {q q' : PrimeSpectrum (X.w667821 b)}
    (hle : q.asIdeal ≤ q'.asIdeal) : X.w461946 b q' ⊆ X.w461946 b q := by
  rintro y ⟨s, hs, h⟩
  exact ⟨s, fun h' => hs (hle h'), h⟩

theorem w486123 {n : ℕ} (X : v827334 L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.w667821 b))
    (z : Fin n → K) (hz : v814383 (X.w461946 b q) z = v692533 X b q) (i : Fin n) :
    z i ∈ X.w461946 b q := by
  have hmem : z i ∈ v814383 (X.w461946 b q) z := by
    refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact w087983 X b q (one_mem _)
      · exact w087983 X b q (zero_mem _)
    · simp
  rw [hz] at hmem
  obtain ⟨s, a, hs, -, h⟩ := hmem
  exact ⟨s, hs, h ▸ a.2⟩

theorem w771650 {p m : ℕ} (X : v827334 L K) (O : ValuationSubring K)
    {ω : w187923 L K p m} (hω : w818004 L p m (O : Set K) ω) :
    (w546665.empty X).v024771 O ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  set z' : Fin t → Fin m → Fin p → K := fun a e i =>
    if O.valuation (z a e i) = 1 then z a e i else z a e i + 1 with w619208
  have hz' : ∀ a e i, O.valuation (z' a e i) = 1 := by
    intro a e i
    simp only [w619208]
    split_ifs with h
    · exact h
    · have hle : O.valuation (z a e i) ≤ 1 := (O.valuation_le_one_iff _).mpr (hz a e i)
      have hlt : O.valuation (z a e i) < O.valuation (1 : K) := by
        rw [map_one]; exact lt_of_le_of_ne hle h
      rw [Valuation.map_add_eq_of_lt_right _ hlt, map_one]
  have hw : ∀ a e, w172914 L p (z' a e) = w172914 L p (z a e) := by
    intro a e
    simp only [w172914]
    congr 1
    funext i
    simp only [w619208]
    split_ifs
    · rfl
    · simp
  have w713276 : ∀ a, (∏ e, ∏ i, z' a e i) ≠ 0 := by
    intro a
    refine Finset.prod_ne_zero_iff.mpr fun e _ => Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    intro h0
    have := hz' a e i
    rw [h0, map_zero] at this
    exact zero_ne_one this
  refine ⟨t, fun a => c a * ∏ e, ∏ i, z' a e i, z', fun _ _ _ => none, ?_, ?_, ?_⟩
  · intro a e i
    exact hz' a e i
  · intro a
    have h1 : O.valuation (c a) ≤ 1 := (O.valuation_le_one_iff _).mpr (hc a)
    simp only [Option.elim, pow_zero, Finset.prod_const_one]
    show O.valuation (c a * ∏ e, ∏ i, z' a e i) ^ 1 ≤ 1
    rw [pow_one, map_mul, map_prod]
    simp only [map_prod, hz', Finset.prod_const_one, mul_one]
    exact h1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_div_cancel_right₀ _ (w713276 a)]
    congr 2
    funext e
    exact (hw a e).symm

theorem w663733 {n p m : ℕ} (X : v827334 L K) (b : Fin (X.M + 1))
    (q : PrimeSpectrum (X.w667821 b)) (z : Fin n → K)
    (ι : Fin (w546665.empty X).count → Option (Fin n))
    (ω : w187923 L K p m) (w437290 : w669663 (w546665.empty X) b q z ι)
    (ht : w126180 (w546665.empty X) (X.w461946 b q) z ι ω) :
    w818004 L p m (X.w461946 b q) ω := by
  obtain ⟨c, hc, rfl⟩ := ht
  have h1 : ∀ g : Fin (w546665.empty X).count → K, ∏ j, g j = 1 :=
    fun g => Fin.prod_univ_zero g
  let e := Fintype.equivFin (Fin m → Fin p → Fin n)
  refine ⟨Fintype.card (Fin m → Fin p → Fin n), fun k => c (e.symm k),
    fun k f i => z (e.symm k f i), fun k => hc _,
    fun k f i => w486123 X b q z w437290.parameters _, ?_⟩
  refine (e.symm.sum_comp _).symm.trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h1, div_one]
  rfl

end w537837

theorem w537837 : w856184 := by
  intro w361493 w351038 w114754 w869757 w099240 w252588 hLog L K _ _ _ _ X hX
  have : CharZero L := (algebraMap L ℂ).charZero
  have w713276 : Nonempty (w439130.V.w052580.v827334 L K) := ⟨X⟩
  obtain ⟨n, hn⟩ := w351038 L K w713276
  rw [(w099240 L K w713276).1]
  constructor
  · rintro hno ⟨p, m, ω, f, hp, hind, hreg⟩
    apply hno
    have w463900 : ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) →
        w119994 O (v532100 m ω (f i)) := by
      intro i O hO
      obtain ⟨b, q, -, hsub⟩ := w114754 L K X O hO
      exact (hLog L K p m O _).1 (w537837.w512850 hsub (hreg i b q))
    obtain ⟨a, rfl⟩ := w252588 L K p m ω f w713276 hind w463900
    refine ⟨p, m, fun i => f i.succ / f 0, fun i => f i * a ^ m, hp, ?_, ?_⟩
    · simpa only [w537837.w300993] using hind
    · intro i O hO
      obtain ⟨b, q, -, hsub⟩ := w114754 L K X O hO
      rw [← w537837.w300993]
      exact w537837.w512850 hsub (hreg i b q)
  · rintro hno ⟨p, m, τ, f, hp, hind, hreg⟩
    apply hno
    have w423081 : (w546665.empty X).w778047 m τ f :=
      ⟨hp, hind, fun i O hO => w537837.w771650 X O (hreg i O hO)⟩
    have htf := (w869757 L K X (w546665.empty X) n p m τ f (w711536 w361493 hn hX)).2 w423081
    refine ⟨p, m, w439130.V.w052580.w172914 L p τ, f, hp, hind, fun i b q => ?_⟩
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
    obtain ⟨z, ι, w437290, ht⟩ := htf.2.2 i b ⟨M, hM.isPrime⟩ hM
    exact w537837.w512850
      (w537837.w063148 X b (q' := ⟨M, hM.isPrime⟩) hle)
      (w537837.w663733 X b _ z ι _ w437290 ht)

end w439130.w691679
