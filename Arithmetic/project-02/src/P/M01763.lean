import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

namespace w180750

open MvPolynomial

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem v093008 {O : ValuationSubring K} {x : K} (hx : x ≠ 0) (h1 : x ∈ O)
    (h2 : x⁻¹ ∈ O) : O.valuation x = 1 := by
  have a1 := (O.valuation_le_one_iff x).2 h1
  have a2 := (O.valuation_le_one_iff _).2 h2
  have hm : O.valuation x * O.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  refine le_antisymm a1 ?_
  calc (1 : O.ValueGroup) = O.valuation x * O.valuation x⁻¹ := hm.symm
    _ ≤ O.valuation x := mul_le_of_le_one_right' a2

theorem w211089 {Y : v827334 L K} {b : Fin (Y.M + 1)} {w254642 : ValuationSubring K}
    {c1 : PrimeSpectrum (Y.w667821 b)} (w594065 : (w254642 : Set K) = Y.w461946 b c1)
    {α : Y.w667821 b} (hα : α ∉ c1.asIdeal) : w254642.valuation (α : K) = 1 := by
  refine v093008 (w475423 hα) ?_ ?_
  · rw [← SetLike.mem_coe, w594065]; exact w784135 c1 α.2
  · rw [← SetLike.mem_coe, w594065]; exact w085385 hα

theorem w917823 {Y : v827334 L K} {b : Fin (Y.M + 1)} {w254642 : ValuationSubring K}
    {c1 : PrimeSpectrum (Y.w667821 b)} (w594065 : (w254642 : Set K) = Y.w461946 b c1)
    {α : Y.w667821 b} (hlt : w254642.valuation (α : K) < 1) : α ∈ c1.asIdeal := by
  by_contra hn
  rw [w211089 w594065 hn] at hlt
  exact lt_irrefl _ hlt

theorem w151563 {Y : v827334 L K} {b : Fin (Y.M + 1)} {O w254642 : ValuationSubring K}
    (h : ∀ a ∈ Y.w667821 b, a ∈ O) {c1 : PrimeSpectrum (Y.w667821 b)}
    (hc1 : c1.asIdeal ≤ (v903378 O h).asIdeal) (w594065 : (w254642 : Set K) = Y.w461946 b c1)
    {x : K} (hx : x ∈ Y.w461946 b (v903378 O h)) (hlt : w254642.valuation x < 1) :
    O.valuation x < 1 := by
  obtain ⟨s, hs, hsx⟩ := hx
  have hs1 : w254642.valuation (s : K) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff, ← SetLike.mem_coe, w594065]
    exact w784135 c1 s.2
  have h1 : w254642.valuation (((⟨_, hsx⟩ : Y.w667821 b)) : K) < 1 := by
    show w254642.valuation ((s : K) * x) < 1
    rw [map_mul]; exact (mul_le_of_le_one_left' hs1).trans_lt hlt
  have h2 : O.valuation ((s : K) * x) < 1 := hc1 (w917823 w594065 h1)
  have hs' : ¬ O.valuation (s : K) < 1 := hs
  have w573381 : O.valuation (s : K) = 1 :=
    le_antisymm ((O.valuation_le_one_iff _).2 (h _ s.2)) (not_lt.1 hs')
  rwa [map_mul, w573381, one_mul] at h2

theorem w131344 {n : ℕ} (z : Fin n → K) (a : K) (P : MvPolynomial (Fin (n + 1)) L) :
    aeval (Fin.cons a z : Fin (n + 1) → K) P =
      Polynomial.eval₂ (aeval z).toRingHom a (MvPolynomial.finSuccEquiv L n P) := by
  refine MvPolynomial.induction_on (motive := fun P => aeval (Fin.cons a z : Fin (n + 1) → K) P =
      Polynomial.eval₂ (aeval z).toRingHom a (MvPolynomial.finSuccEquiv L n P)) P ?_ ?_ ?_
  · intro r
    simp [MvPolynomial.finSuccEquiv_apply]
  · intro p q hp hq
    rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  · intro p i hp
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · simp [MvPolynomial.finSuccEquiv_X_succ]

theorem eval₂_mem (S : Subalgebra L K) {n : ℕ} (z : Fin n → K) (hz : ∀ i, z i ∈ S) {a : K}
    (ha : a ∈ S) (F : Polynomial (MvPolynomial (Fin n) L)) :
    Polynomial.eval₂ (aeval z).toRingHom a F ∈ S := by
  have hG : ∀ G : MvPolynomial (Fin n) L, aeval z G ∈ S := fun G => by
    refine MvPolynomial.induction_on (motive := fun G => aeval z G ∈ S) G ?_ ?_ ?_
    · intro r; rw [aeval_C]; exact S.algebraMap_mem r
    · intro p q hp hq; rw [map_add]; exact S.add_mem hp hq
    · intro p i hp; rw [map_mul, aeval_X]; exact S.mul_mem hp (hz i)
  have e : ∀ G : MvPolynomial (Fin n) L, (aeval z).toRingHom G = aeval z G := fun _ => rfl
  rw [Polynomial.eval₂_eq_sum_range]
  refine S.sum_mem fun i _ => ?_
  rw [e]
  exact S.mul_mem (hG _) (S.pow_mem ha _)

theorem w633208 {n : ℕ} {Y : v827334 L K} {b : Fin (Y.M + 1)} {O w254642 : ValuationSubring K}
    (h : ∀ a ∈ Y.w667821 b, a ∈ O) {c1 : PrimeSpectrum (Y.w667821 b)}
    (hc1 : c1.asIdeal ≤ (v903378 O h).asIdeal) (w594065 : (w254642 : Set K) = Y.w461946 b c1)
    (z : Fin n → K) (w559697 : w026923 L O z) (hz : ∀ i, z i ∈ Y.w461946 b (v903378 O h))
    (P : MvPolynomial (Fin (n + 1)) L) (hP : P ≠ 0) (a : Y.w667821 b)
    (ha : a ∈ (v903378 O h).asIdeal)
    (hlt : w254642.valuation (aeval (Fin.cons (a : K) z : Fin (n + 1) → K) P) < 1) :
    a ∈ c1.asIdeal := by
  by_contra hac
  have hva : w254642.valuation (a : K) = 1 := w211089 w594065 hac
  set Q := MvPolynomial.finSuccEquiv L n P with w880091
  have w307765 : Q ≠ 0 := by
    rw [w880091]; exact (MvPolynomial.finSuccEquiv L n).injective.ne_iff' (map_zero _) |>.2 hP
  obtain ⟨Q', hQ'⟩ : Polynomial.X ^ Q.natTrailingDegree ∣ Q :=
    Polynomial.X_pow_dvd_iff.2 fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hc0 : Q'.coeff 0 ≠ 0 := by
    have e := Polynomial.coeff_X_pow_mul Q' Q.natTrailingDegree 0
    rw [zero_add, ← hQ'] at e
    rw [← e]
    exact mt Polynomial.trailingCoeff_eq_zero.1 w307765
  set ψ := (aeval z : MvPolynomial (Fin n) L →ₐ[L] K).toRingHom
  have hloc : ∀ F, Polynomial.eval₂ ψ (a : K) F ∈ v807956 (v903378 O h) :=
    eval₂_mem _ z hz (w784135 _ a.2)
  have hR1 : w254642.valuation (Polynomial.eval₂ ψ (a : K) Q') < 1 := by
    rw [w131344, ← w880091, hQ', Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, map_mul,
      map_pow, hva, one_pow, one_mul] at hlt
    exact hlt
  have w043364 := w151563 h hc1 w594065 (hloc Q') hR1
  have hsplit := Polynomial.divX_mul_X_add Q'
  rw [← hsplit, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at w043364
  have w022101 : O.valuation (ψ (Q'.coeff 0)) = 1 := w559697 _ hc0
  have w740289 : O.valuation (Polynomial.eval₂ ψ (a : K) Q'.divX * (a : K)) <
      O.valuation (ψ (Q'.coeff 0)) := by
    rw [w022101, map_mul]
    have hd : O.valuation (Polynomial.eval₂ ψ (a : K) Q'.divX) ≤ 1 :=
      (O.valuation_le_one_iff _).2 (w636671 O h (hloc _))
    exact (mul_le_of_le_one_left' hd).trans_lt ha
  rw [Valuation.map_add_eq_of_lt_right _ w740289, w022101] at w043364
  exact lt_irrefl _ w043364

end w180750

theorem w180750 : w615453 := by
  intro hSC w795290 w531083 L K _ _ _ _ Y p b O z hT hM hO h w559697 hz
  classical
  have hL : ∀ a : L, algebraMap L K a ∈ O := fun a => h _ ((Y.w667821 b).algebraMap_mem a)
  obtain _ | n := p
  · obtain ⟨P, i, -⟩ := w531083 L K 0 O Fin.elim0 hT hO hL (fun i => i.elim0)
    exact i.elim0
  have w890153 := hSC L K Y (n + 1) hT hM b
  have : Algebra.FiniteType L (Y.w667821 b) := (Subalgebra.fg_iff_finiteType _).1 w890153.1
  have : IsNoetherianRing (Y.w667821 b) := Algebra.FiniteType.isNoetherianRing L _
  set c := v903378 O h with w839225
  obtain ⟨a0, w221751, ha0⟩ : ∃ a0 ∈ c.asIdeal, a0 ≠ 0 := by
    by_contra! w264725
    refine hO (eq_top_iff.2 fun y _ => ?_)
    obtain ⟨α, s, hα, hs, hs0, rfl⟩ := w997823 Y b y
    refine w636671 O h ⟨⟨s, hs⟩, fun hm => hs0 ?_, ?_⟩
    · exact congrArg Subtype.val (w264725 _ hm)
    · show s * (α / s) ∈ Y.w667821 b
      rwa [mul_div_cancel₀ _ hs0]
  have : Submodule.IsPrincipal (Ideal.span {a0}) := ⟨⟨a0, rfl⟩⟩
  obtain ⟨w306810, w159613, hle⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem _).2 w221751)
  have hpr : w306810.IsPrime := w159613.1.1
  have w244452 : w306810.height = 1 := by
    refine le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ w159613)
      (Order.one_le_iff_ne_zero.2 fun h0 => ha0 ?_)
    have hb := Ideal.height_eq_zero_iff_eq_bot.1 h0
    have : a0 ∈ w306810 := w159613.1.2 (Ideal.subset_span rfl)
    rw [hb] at this
    exact (Submodule.mem_bot _).1 this
  set c1 : PrimeSpectrum (Y.w667821 b) := ⟨w306810, hpr⟩
  obtain ⟨w254642, w157548, w594065⟩ := w795290 L K (n + 1) (Y.w667821 b) w890153 hT c1 w244452
  have w574565 : (w254642 : Set K) = Y.w461946 b c1 := w594065
  have w904699 : ∀ q : PrimeSpectrum (Y.w667821 b), q.asIdeal ≤ c.asIdeal → ∀ i,
      z i ∈ Y.w461946 b q := by
    intro q hq i
    obtain ⟨g, hg, k, hk, hkv, hzi⟩ := hz i
    have w532320 : k ≠ 0 := by
      intro w532320; rw [w532320, map_zero] at hkv; exact zero_ne_one hkv
    refine ⟨⟨k, hk⟩, fun hm => ?_, ?_⟩
    · have : O.valuation k < 1 := hq hm
      rw [hkv] at this; exact lt_irrefl _ this
    · show k * z i ∈ Y.w667821 b
      rwa [hzi, mul_div_cancel₀ _ w532320]
  have w691935 : c.asIdeal ≤ w306810 := by
    intro a ha
    by_cases w485610 : a = 0
    · rw [w485610]; exact zero_mem _
    have hy : ∀ i, (Fin.cons (a : K) z : Fin (n + 1) → K) i ∈ w254642 := by
      refine Fin.cases ?_ (fun j => ?_)
      · rw [Fin.cons_zero, ← SetLike.mem_coe, w574565]; exact w784135 c1 a.2
      · rw [Fin.cons_succ, ← SetLike.mem_coe, w574565]; exact w904699 c1 hle j
    obtain ⟨P, i, hlt, w197245⟩ := w531083 L K (n + 1) w254642 _ hT w157548.2.1 w157548.1 hy
    have hP : P ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, map_zero] at w197245
      exact zero_ne_one w197245
    exact w180750.w633208 h (c1 := c1) hle w574565 z w559697 (w904699 c le_rfl) P hP a ha hlt
  have w215363 : c1 = c := PrimeSpectrum.ext (le_antisymm hle w691935)
  rw [w215363] at w574565
  refine ⟨hO, b, c, Set.ext fun x =>
    ⟨fun hx => ?_, fun hx => w636671 O h hx⟩⟩
  rw [← w574565]
  by_contra hx1
  have hx0 : x ≠ 0 := by rintro rfl; exact hx1 (zero_mem w254642)
  have hinv : x⁻¹ ∈ w254642 := (w254642.mem_or_inv_mem x).resolve_left hx1
  have w242314 : w254642.valuation x⁻¹ < 1 := by
    refine lt_of_le_of_ne ((w254642.valuation_le_one_iff _).2 hinv) fun he => hx1 ?_
    rw [map_inv₀, inv_eq_one] at he
    exact (w254642.valuation_le_one_iff _).1 he.le
  have hxl : x⁻¹ ∈ Y.w461946 b c := by rw [← w574565]; exact hinv
  have hlt := w180750.w151563 h le_rfl w574565 hxl w242314
  have w538510 : O.valuation x ≤ 1 := (O.valuation_le_one_iff _).2 hx
  have hm : O.valuation x * O.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
  have := (mul_le_of_le_one_left' w538510).trans_lt hlt
  rw [hm] at this
  exact lt_irrefl _ this

end w439130.w633140
