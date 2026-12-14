import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

namespace w080133

theorem w123525 {L K : Type} [Field L] [Field K] [Algebra L K] (X : v827334 L K)
    {p m : ℕ} (O : ValuationSubring K) (ω : w187923 L K p m) :
    (w546665.empty X).v024771 O ω ↔ w818004 L p m (O : Set K) ω := by
  classical
  constructor
  · rintro ⟨t, c, z, w501155, w833458, hc, rfl⟩
    have hnone : ∀ a e i, w501155 a e i = none := fun a e i => by
      rcases w501155 a e i with _ | j
      · rfl
      · exact j.elim0
    have hz : ∀ a e i, O.valuation (z a e i) = 1 := fun a e i => by
      have h := w833458 a e i
      rw [hnone] at h
      exact h
    have hc' : ∀ a, O.valuation (c a) ≤ 1 := fun a => by
      have h := hc a
      simpa [hnone, w546665.empty] using h
    refine ⟨t, fun a => c a / ∏ e, ∏ i, z a e i, z, fun a => ?_, fun a e i => ?_, rfl⟩
    · rw [SetLike.mem_coe, ← ValuationSubring.valuation_le_one_iff]
      simp [map_div₀, map_prod, hz, hc']
    · rw [SetLike.mem_coe, ← ValuationSubring.valuation_le_one_iff, hz]
  · rintro ⟨t, c, z, hc, hz, rfl⟩
    let z' : Fin t → Fin m → Fin p → K := fun a e i =>
      if O.valuation (z a e i) = 1 then z a e i else 1 + z a e i
    have hz' : ∀ a e i, O.valuation (z' a e i) = 1 := by
      intro a e i
      simp only [z']
      split_ifs with h
      · exact h
      · have hle : O.valuation (z a e i) ≤ 1 :=
          (ValuationSubring.valuation_le_one_iff _ _).2 (hz a e i)
        exact Valuation.map_one_add_of_lt _ (lt_of_le_of_ne hle h)
    have hD : ∀ a e, w172914 L p (z' a e) = w172914 L p (z a e) := by
      intro a e
      unfold w172914
      congr 1
      funext i
      simp only [z']
      split_ifs <;> simp
    have w713276 : ∀ a, (∏ e, ∏ i, z' a e i) ≠ 0 := by
      intro a
      refine Finset.prod_ne_zero_iff.2 fun e _ => Finset.prod_ne_zero_iff.2 fun i _ => ?_
      intro h0
      have h1 := hz' a e i
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    have hc' : ∀ a, O.valuation (c a) ≤ 1 := fun a =>
      (ValuationSubring.valuation_le_one_iff _ _).2 (hc a)
    refine ⟨t, fun a => c a * ∏ e, ∏ i, z' a e i, z', fun _ _ _ => none, fun a e i => hz' a e i,
      fun a => ?_, ?_⟩
    · simp [w546665.empty, map_mul, map_prod, hz', hc']
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_div_assoc, div_self (w713276 a), mul_one]
      simp only [hD]

theorem w753384 {L K : Type} [Field L] [Field K] [Algebra L K] (X : v827334 L K) :
    v700469 (w546665.empty X) = 1 := by
  funext O
  simp [v700469, w546665.empty]

theorem w183734 (hP : w925924) {L K : Type} [Field L] [CharZero L] [Field K]
    [Algebra L K] (X : v827334 L K) (n : ℕ) (hn : w502629 L K n) (hX : v316879 X) :
    w466639 (w546665.empty X) n := by
  refine ⟨hn, hX, fun j => j.elim0, fun b q hq => ?_⟩
  obtain ⟨z, hz⟩ := hP L K X n b q hn hX hq
  exact ⟨z, fun j => j.elim0, ⟨hz, fun j => j.elim0, fun j => j.elim0⟩⟩

theorem w238910 (w799368 : w629893) (hP : w925924) (hT : w824050)
    (w648258 : w917984) (w806241 : w953299) (w883164 : w828675) {L K : Type} [Field L]
    [CharZero L] [Field K] [Algebra L K] (X₀ : v827334 L K) (E : IntermediateField L K)
    (hE : w579691 E) :
    ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
      w816067 L p m (fun i => v440608 L m τ (f i)) ∧ ∀ i (O : ValuationSubring K),
        (∀ a : L, algebraMap L K a ∈ O) → w818004 L p m (O : Set K) (v440608 L m τ (f i)) := by
  obtain ⟨X, hX, -⟩ := w799368 L K X₀
  obtain ⟨n, hn⟩ := hT L K ⟨X₀⟩
  have w286148 := w183734 hP X n hn hX
  have hB := w648258 L K X E hE
  obtain ⟨w132949, p, -, w655835, -⟩ := id hB
  obtain ⟨m, τ, f, w736504⟩ := ((w883164 L K X (w546665.empty X) n w286148).2 E p w132949 w655835).1 hB
  have hF := (w806241 L K X (w546665.empty X) n p m _ _ w286148).1 w736504
  exact ⟨p, m, _, _, hF.1, hF.2.1, fun i O hO => (w123525 X O _).1 (hF.2.2 i O hO)⟩

theorem w234933 (hR : w077118) (w506011 : w542570) (w842139 : w951984)
    {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K] (X₀ : v827334 L K) (p m : ℕ)
    (τ : Fin p → K) (f : Fin (p + 1) → K) (hp : 0 < p)
    (hind : w816067 L p m (fun i => v440608 L m τ (f i)))
    (hreg : ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) →
      w818004 L p m (O : Set K) (v440608 L m τ (f i))) :
    ∃ E : IntermediateField L K, w837383 E ∧ w579691 E := by
  have w423081 : ∀ X : v827334 L K, (w546665.empty X).w778047 m τ f := fun X =>
    ⟨hp, hind, fun i O hO => (w123525 X O _).2 (hreg i O hO)⟩
  obtain ⟨E, τ₀, f₀, w132949, hconn, hbasis, hτ, hf⟩ := w842139 L K X₀ (w546665.empty X₀) p m τ f (w423081 X₀)
  have e1 : (fun a => (τ₀ a : K)) = τ := funext hτ
  have e2 : (fun i => (f₀ i : K)) = f := funext hf
  refine ⟨E, hconn, w132949, p, hp, ⟨τ₀, hbasis⟩, fun X' Y _ _ _ =>
    ⟨m, fun i => v440608 L m τ₀ (f₀ i), ?_, fun i => ?_⟩⟩
  · refine (hR L K E p m τ₀ f₀ hbasis.1).2 ?_
    have w694113 : (fun i => v440608 L m (fun a => (τ₀ a : K)) (f₀ i : K)) =
        fun i => v440608 L m τ (f i) := by
      funext i
      rw [e1, hf]
    rw [w694113]
    exact hind
  · have hF : (w546665.empty X').w778047 m (fun a => (τ₀ a : K)) (fun i => (f₀ i : K)) := by
      rw [e1, e2]
      exact w423081 X'
    have h := w506011 L K X' (w546665.empty X') p m E Y τ₀ f₀ ⟨τ₀, hbasis⟩ hF i
    rw [w753384] at h
    exact h

end w080133

open w080133 in
theorem w080133 : w160415 := by
  intro w799368 hP hT hR w506011 w842139 w648258 w806241 w883164 L K _ _ _ _ w713276
  obtain ⟨X₀⟩ := w713276
  have hA := fun E hE => w238910 w799368 hP hT w648258 w806241 w883164 X₀ E hE
  have hB := fun p m τ f hp hind hreg => w234933 hR w506011 w842139 X₀ p m τ f hp hind hreg
  refine ⟨⟨fun hs hF => ?_, fun w484146 E _ hg => w484146 (hA E hg)⟩, ⟨fun hs E hg => ?_, fun h E _ => h E⟩⟩
  · obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hF
    obtain ⟨E, hc, hg⟩ := hB p m τ f hp hind hreg
    exact hs E hc hg
  · obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hA E hg
    obtain ⟨E', hc, hg'⟩ := hB p m τ f hp hind hreg
    exact hs E' hc hg'

end w439130.w633140
