import P.M25476

noncomputable section

namespace w439130.w691679

open w439130.w633140

theorem w809318 {L K : Type} [Field L] [Field K] [Algebra L K] {p : ℕ} (m : ℕ)
    (a f : K) (τ : Fin p → K) :
    v532100 m (a • V.w052580.w172914 L p τ) f = v440608 L m τ (f * a ^ m) := by
  have h := (PiTensorProduct.tprod K :
    MultilinearMap K (fun _ : Fin m => ⋀[K]^p Ω[K⁄L]) _).map_smul_univ
    (fun _ => a) (fun _ => V.w052580.w172914 L p τ)
  beta_reduce at h
  simp only [v532100, v440608]
  rw [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_smul]

theorem w371395 : w234595 := by
  intro centre w345302 w341147 w024736 w402511 L K _ _ _ _ X Δ n hΔ
  have : CharZero L := (algebraMap L ℂ).charZero
  rw [(w341147 L K X Δ n hΔ).1]
  apply not_congr
  constructor
  · rintro ⟨p, m, τ, f, hp, hind, w103511⟩
    exact ⟨p, m, V.w052580.w172914 L p τ, f, hp, hind, w103511⟩
  · rintro ⟨p, m, ω, f, hp, hind, w103511⟩
    have w463900 : ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) →
        w119994 O (v532100 m ω (f i)) := by
      intro i O hO
      obtain ⟨b, q, hq, hsub⟩ := centre L K X O hO
      obtain ⟨z, ι, w437290, hT⟩ := w103511 i b q hq
      exact (w402511 L K p m O _).2 X Δ hO
        (w345302 L K X Δ n p m b q z ι _ O hΔ.2.2.1 w437290 hT hsub)
    obtain ⟨a, ha⟩ := w024736 L K p m ω f ⟨X⟩ hind w463900
    have key : ∀ i, v532100 m ω (f i) = v440608 L m (fun j : Fin p => f j.succ / f 0) (f i * a ^ m) :=
      fun i => by rw [ha]; exact w809318 m a (f i) _
    have w990265 : (fun i => v440608 L m (fun j : Fin p => f j.succ / f 0) (f i * a ^ m)) =
        fun i => v532100 m ω (f i) := funext fun i => (key i).symm
    refine ⟨p, m, fun j : Fin p => f j.succ / f 0, fun i => f i * a ^ m, hp, ?_, ?_⟩
    · rw [w990265]
      exact hind
    · intro i b q hq
      obtain ⟨z, ι, w437290, hT⟩ := w103511 i b q hq
      exact ⟨z, ι, w437290, key i ▸ hT⟩

end w439130.w691679
