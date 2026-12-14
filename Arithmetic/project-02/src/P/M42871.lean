module
public import P.M97422
public import P.M98567
public import P.M23747

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

theorem w594187 {k : Type} [Field k] [NumberField k] {r : ℕ} {w316707 : Type}
    {ρ : w316707 → MvPolynomial (Fin (r + 1)) k} (ω : w352902 ρ) (o : Fin (r + 1)) (Z : v963597 k r)
    {F : Type} [Field F] [Algebra k F] {ι : Type} [Fintype ι] (T : Finset ι)
    (w528699 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : w439130.V.w618655.w991101 T w528699 x)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (w738511 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (w528699 i) = 0) (w972207 : Fin (r + 1) → ι)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (w070465 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (I₀ : Fin Z.n → Fin ω.g)
    (w365541 : ∀ a s, e (Z.v489398 ω a (Z.D s)) = algebraMap _ _ (w639837 ω o w w972207 a (ν s)))
    (w502249 : ∀ I, e (Z.v455516 ω I₀ I) = algebraMap _ _ (w094978 ω o w w972207 ν I₀ I))
    (h₀ : MvPowerSeries.constantCoeff (w030988 ω o w w972207 ν I₀) ≠ 0) {c d : ℕ}
    (R : Fin c → Fin Z.n → Fin ω.g) (C : Fin c ⊕ Fin d ≃ Fin Z.n)
    (w441061 : ∀ δ : Derivation ℚ Z.K Z.K, (∀ i, δ (Z.v455516 ω I₀ (R i)) = 0) →
      ∀ I, δ (Z.v455516 ω I₀ I) = 0)
    (hμ : MvPowerSeries.constantCoeff (Matrix.of fun i j =>
      MvPowerSeries.pderiv (ν (C (.inl j))) (w094978 ω o w w972207 ν I₀ (R i))).det ≠ 0) :
    ∃ (P : Fin d → Fin ω.g) (V : Fin d → Derivation ℚ Z.K Z.K)
      (w441057 : Fin d → T → MvPowerSeries T F),
      (∀ j t, w078076 x w (w441057 j t)) ∧
      (∀ j (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
        e (V j y) = algebraMap _ _ (∑ t, w441057 j t * MvPowerSeries.pderiv t Y)) ∧
      (∀ j I, V j (Z.v455516 ω I₀ I) = 0) ∧
      ∀ i j, Z.v489398 ω (P i) (V j) = if i = j then 1 else 0 := by
  classical
  obtain ⟨V', w321856, w144612, hV', w663071, w367615, hδ⟩ := w337074 ω o Z T w528699 x hx w hw0 w738511 hw
    w972207 e ν w070465 I₀ w365541 w502249 h₀ R C w441061 hμ
  obtain ⟨P, hP⟩ := w693691
    (fun a t => MvPowerSeries.constantCoeff (w639837 ω o w w972207 a t)) I₀ ν
    (by rw [w030988, RingHom.map_det] at h₀; exact h₀) C
    (fun j t => MvPowerSeries.constantCoeff (w321856 j t)) (fun j j' => by rw [hδ]; split_ifs <;> simp)
  refine ⟨P, w027878 ω o Z T w528699 x hx w hw0 w738511 hw w972207 e I₀ V' w321856 w144612 hV' w663071
    w367615 P ?_⟩
  rw [RingHom.map_det]
  convert hP using 2
  ext i j
  simp [map_sum]

end w387988.w607049
