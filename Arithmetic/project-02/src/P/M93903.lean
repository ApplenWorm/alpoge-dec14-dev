import P.M84505
import P.M27544

noncomputable section
namespace w439130.v240138.w692647
open w563048.V Module IntermediateField Filter KaehlerDifferential
open w285463 w285463.v861911 w285463.v296206 w478512

namespace w043974

theorem v454471 {𝒰 : Ultrafilter ℕ} {L : ℕ → Type} [∀ k, Field (L k)] {Ω : Type} [Field Ω] {ℓ : (∀ k, L k) →+* Ω}
    (h : v146281 𝒰 ℓ) (a b : ∀ k, L k) : ℓ a / ℓ b = ℓ (a / b) := by
  by_cases z : ℓ b = 0
  · rw [z, div_zero, eq_comm, h.2]
    exact ((h.2 b).1 z).mono fun k e => by rw [Pi.div_apply, e, div_zero]
  · rw [div_eq_iff z, ← map_mul, w490561.v453672 h]
    rw [h.2, ← Ultrafilter.eventually_not] at z
    exact z.mono fun k e => (div_mul_cancel₀ _ e).symm

theorem w520211 {K Ω : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field Ω] [Algebra K Ω]
    (δ : Derivation K Ω Ω) (M : IntermediateField K Ω) [w523590 K M] (t : M) (tt : Transcendental K t) :
    ∃ d : Derivation K M M, ∀ z : M, δ z = δ t * d z := by
  have f2 := w275895 tt
  have bij := (w519636.w572472 K M ⟨t, tt, f2⟩).2.2 t ⟨tt, inferInstance⟩
  let ε := LinearEquiv.ofBijective (LinearMap.toSpanSingleton M _ (D K M t)) bij
  refine ⟨ε.symm.toLinearMap.compDer (D K M), fun z => ?_⟩
  have := congrArg (δ.compAlgebraMap M).liftKaehlerDifferential (ε.apply_symm_apply (D K M z))
  rw [show ∀ c, ε c = c • D K M t from fun _ => rfl, map_smul, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D] at this
  exact this.symm.trans (mul_comm _ _)

theorem v563462 {Ω : Type} [Field Ω] {μ ν v c a b : Ω} {k : ℕ} (m : μ ≠ 0) (n : ν ≠ 0) :
    (v / c) ^ k * b / a = (μ * v / c) ^ k * (ν * b) / (μ ^ k * ν * a) := by
  rw [← mul_div_mul_left ((v / c) ^ k * b) a (mul_ne_zero (pow_ne_zero k m) n), mul_div_assoc μ, mul_pow]
  ring

end w043974

open w043974 w490561 in
theorem w268553 (h : w432317) : w692647.w998548 := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hψ _ _ _ _ g _ M Φ d S core top
  obtain ⟨δ, hδ⟩ := h.w275877 𝒰 E L K Ω e ℓ he hl hψ d
  obtain ⟨T, lim, w563421, w144969⟩ := h.w295013 𝒰 E L K Ω e ℓ he hl hψ Φ d δ S hδ
  obtain ⟨O, u, N, w958869, hO⟩ := h.w481151 Φ _ T.smooth
  obtain ⟨x, x1, x0, -, s, w862646, w023185⟩ := hO K Ω δ T w958869
  obtain ⟨x, rfl⟩ := hl.1 x
  have xM : ℓ x ∈ M := core.bounded N x (by
    filter_upwards [(lim.1 O).1 w958869, (lim.2 _ _).1 x1] with n a b
    obtain ⟨y, w223984, y2, w501625, -⟩ := hO _ _ _ (S n) a
    obtain rfl := v584265 b w223984
    rw [w674317 (h.w015128 _ _ _ _ y2).1, Nat.cast_le]
    exact (w501625 (top n)).2)
  have := core.fn
  obtain ⟨d₀, hd⟩ := w520211 δ M ⟨_, xM⟩
    ((transcendental_algebraMap_iff (algebraMap M Ω).injective).1 (h.w015128 K Ω δ _ x0).1)
  have sM : (s : Set Ω) ⊆ M := fun z hz => core.closed z ((w023185 z hz).ringHom_of_comp_eq
    (inclusion (adjoin_simple_le_iff.2 xM)).toRingHom (RingHom.id Ω) (RingHom.injective _) rfl)
  obtain ⟨R, ν, n0, w365380, w769371⟩ := h.w715340 K Ω Φ δ T M d₀ _ (w862646.trans (adjoin_le_iff.2 sM)) hd
  refine ⟨d₀, R, fun i => ⟨?_, fun j v c v' c' w573381 hc => ?_⟩⟩
  · rw [Ultrafilter.eventually_not, ← hl.2, ← w563421, w365380]
    simp [x0, n0]
  · push_cast
    rw [v563462 x0 n0, ← hd, ← w365380, ← w769371, w563421, w144969, w573381, hc, hδ, v454471 hl, ← map_pow, ← map_mul, v454471 hl]
    rfl

end w439130.v240138.w692647
