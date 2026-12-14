import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M02834

noncomputable section

namespace w439130.w705092.Cone

open MvPolynomial Module w439130.V w439130.V.w618655 w374723
open MvPolynomial Module w439130.V w439130.V.w618655 w374723

namespace w124769

variable (Q : System)

theorem v713420 {σ K L : Type} [Field K] [Field L] (ρ : K →+* L) (y : σ → K)
    (P : MvPolynomial σ ℤ) : aeval (ρ ∘ y) P = ρ (aeval y P) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem w024476 {K L : Type} [Field K] [Field L] (ρ : K →+* L) (μ : K) (y : Fin Q.N → K) :
    ρ ∘ Q.v563462 μ y = Q.v563462 (ρ μ) (ρ ∘ y) := by
  funext p
  simp only [Function.comp_apply, System.v563462, map_mul, map_zpow₀]

theorem w504824 {L : Type} [Field L] {μ : L} (hμ : μ ≠ 0) (y : Fin Q.N → L) :
    Q.v563462 μ (Q.v563462 μ⁻¹ y) = y := by
  funext p
  simp only [System.v563462]
  rw [← mul_assoc, ← mul_zpow, mul_inv_cancel₀ hμ, one_zpow, one_mul]

theorem w652959 {L : Type} [Field L] {μ : L} (hμ : μ ≠ 0) (y : Fin Q.N → L) :
    Q.v563462 μ⁻¹ (Q.v563462 μ y) = y := by
  funext p
  simp only [System.v563462]
  rw [← mul_assoc, ← mul_zpow, inv_mul_cancel₀ hμ, one_zpow, one_mul]

theorem w232533 {K L : Type} [Field K] [Field L] (ρ : K →+* L) (x : Fin Q.N → K)
    (hx : Q.w884527 x) : Q.w884527 (ρ ∘ x) := by
  obtain ⟨h1, l, h2⟩ := hx
  refine ⟨fun i => by rw [v713420, h1 i, map_zero], l, ?_⟩
  rw [v713420]
  exact (map_ne_zero ρ).mpr h2

theorem w250608 {K L : Type} [Field K] [Field L] (ρ : K →+* L) (y : Fin Q.N → K)
    (z : Fin Q.r × (Fin Q.N → K)) (hz : z ∈ Q.w382262 y) :
    (z.1, ρ ∘ z.2) ∈ Q.w382262 (ρ ∘ y) := by
  rw [System.w382262, Set.mem_ofPred_eq] at hz ⊢
  obtain ⟨b, hb⟩ := hz
  refine ⟨ρ ∘ b, fun i => ?_⟩
  have e : Sum.elim (ρ ∘ y) (Sum.elim (ρ ∘ z.2) (ρ ∘ b)) =
      ρ ∘ Sum.elim y (Sum.elim z.2 b) := by
    funext t
    rcases t with t | t | t <;> rfl
  show aeval (Sum.elim (ρ ∘ y) (Sum.elim (ρ ∘ z.2) (ρ ∘ b))) (Q.w333840 z.1 i) = 0
  rw [e, v713420, hb i, map_zero]

theorem w122194 {K L : Type} [Field K] [CharZero K] [Field L] (ρ : K →+* L)
    (x : Fin Q.N → K) (μ : L) (hQ : Q.v602443) (hx : Q.w884527 x) (hμ : μ ≠ 0)
    (hs : Q.v149832 x) :
    Q.w382262 (Q.v563462 μ (ρ ∘ x)) = (fun z => (z.1, Q.v563462 μ (ρ ∘ z.2))) '' Q.w382262 x := by
  have : CharZero L := (RingHom.charZero_iff ρ.injective).mp inferInstance
  have w992962 : Q.w884527 (ρ ∘ x) := w232533 Q ρ x hx
  have hp := (hQ.point L (ρ ∘ x) w992962).2.2.2
  ext z
  constructor
  · intro hz
    have h1 := ((hQ.point L _ (hp μ hμ).1).2.2.2 μ⁻¹ (inv_ne_zero hμ)).2 z hz
    rw [w652959 Q hμ] at h1
    obtain ⟨z', hz', e⟩ := hs L ρ _ h1
    refine ⟨z', hz', ?_⟩
    rw [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    show (z'.1, Q.v563462 μ (ρ ∘ z'.2)) = z
    rw [← e1, ← e2, w504824 Q hμ]
  · rintro ⟨z', hz', rfl⟩
    have h2 := (hp μ hμ).2 (z'.1, ρ ∘ z'.2) (w250608 Q ρ x z' hz')
    dsimp only at h2 ⊢
    exact h2

theorem w266082 {K L : Type} [Field K] [Field L] (ρ : K →+* L) (x : Fin Q.N → K) (μ : L)
    (hQ : Q.v602443) (p : Fin Q.N) : Q.pow (Q.v563462 μ (ρ ∘ x)) p = μ ^ Q.W * ρ (Q.pow x p) := by
  unfold System.pow System.v563462
  split_ifs with h
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, Q.wt p = t :=
      ⟨(Q.wt p).toNat, (Int.toNat_of_nonneg h.le).symm⟩
    have hdvd : t ∣ Q.W := by
      have := hQ.weights.2.1 p h.ne'
      rw [ht] at this
      exact Int.natCast_dvd_natCast.mp this
    rw [ht, Int.toNat_natCast, zpow_natCast, mul_pow, ← pow_mul, Nat.mul_div_cancel' hdvd,
      Function.comp_apply, map_pow]
  · simp

theorem w878813 {K L : Type} [Field K] [CharZero K] [Field L] (ρ : K →+* L)
    (x : Fin Q.N → K) (μ : L) (hQ : Q.v602443) (hx : Q.w884527 x) (hμ : μ ≠ 0) (hs : Q.v149832 x)
    (O : ValuationSubring L) (a : K) (hb : Q.w098372 x (O.comap ρ) a) :
    Q.w098372 (Q.v563462 μ (ρ ∘ x)) O (μ * ρ a) := by
  intro z hz
  rw [w122194 Q ρ x μ hQ hx hμ hs] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  obtain ⟨p, hp, hle⟩ := hb z' hz'
  refine ⟨p, hp, ?_⟩
  obtain ⟨c, hc⟩ := (ValuationSubring.valuation_le_iff _ _ _).mp hle
  refine (ValuationSubring.valuation_le_iff _ _ _).mpr
    ⟨⟨ρ c, ValuationSubring.mem_comap.mp c.2⟩, ?_⟩
  show ρ c * (Q.v563462 μ (ρ ∘ z'.2) p) = (μ * ρ a) ^ Q.wt p
  simp only [System.v563462, Function.comp_apply]
  rw [mul_zpow, ← map_zpow₀ ρ, ← hc, map_mul]
  ring

end w124769

theorem w124769 : w110070 := by
  intro Q K L _ _ _ ρ x μ hQ hx hμ
  have : CharZero L := (RingHom.charZero_iff ρ.injective).mp inferInstance
  have w992962 := w124769.w232533 Q ρ x hx
  refine ⟨((hQ.point L _ w992962).2.2.2 μ hμ).1, w124769.w266082 Q ρ x μ hQ,
    fun hs => ⟨?_,
    w124769.w122194 Q ρ x μ hQ hx hμ hs,
    fun O a hb => w124769.w878813 Q ρ x μ hQ hx hμ hs O a hb⟩⟩
  intro L' _ ρ' z hz
  have e : ρ' ∘ Q.v563462 μ (ρ ∘ x) = Q.v563462 (ρ' μ) ((ρ'.comp ρ) ∘ x) := by
    rw [w124769.w024476]
    rfl
  rw [e, w124769.w122194 Q (ρ'.comp ρ) x (ρ' μ) hQ hx ((map_ne_zero ρ').mpr hμ) hs]
    at hz
  obtain ⟨z', hz', rfl⟩ := hz
  refine ⟨(z'.1, Q.v563462 μ (ρ ∘ z'.2)), ?_, ?_⟩
  · rw [w124769.w122194 Q ρ x μ hQ hx hμ hs]
    exact ⟨z', hz', rfl⟩
  · show (z'.1, Q.v563462 (ρ' μ) ((ρ'.comp ρ) ∘ z'.2)) =
      (z'.1, ρ' ∘ Q.v563462 μ (ρ ∘ z'.2))
    rw [w124769.w024476]
    rfl

end w439130.w705092.Cone
