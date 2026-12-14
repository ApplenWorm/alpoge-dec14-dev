module
public import P.M76091
public import P.M43141
public import P.M11334
public import P.M31834
public import P.M15202
public import P.M81440
public import P.M30264

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

theorem w724220 {k : Type} [Field k] {r : ℕ} {w316707 : Type}
    {ρ : w316707 → MvPolynomial (Fin (r + 1)) k} (ω : w352902 ρ) {F : Type} [Field F] [CharZero F]
    [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1)) (w884877 : z o = 1) {ι : Type} [Fintype ι]
    (T : Finset ι) (w528699 : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : w439130.V.w618655.w991101 T w528699 x) (w972207 : Fin (r + 1) → ι) (w178794 : ι) (hxc : ∀ l, x (w972207 l) = z l)
    (hcov : ∀ i, i = w178794 ∨ ∃ l, i = w972207 l) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (w738511 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (w528699 i) = 0) (w162378 : w w178794 = algebraMap F (MvPowerSeries T F) (x w178794))
    (hwo : w (w972207 o) = 1) (w013895 : ∀ i, aeval (fun l => w (w972207 l)) (ρ i) = 0) {c d : ℕ} (hd : 0 < d)
    (C : Fin c ⊕ Fin d ≃ T) (w441057 : Fin d → T → MvPowerSeries T F)
    (hcU : ∀ j t, w078076 x w (w441057 j t))
    (Φ : MvPowerSeries T F →ₐ[F] MvPowerSeries (Fin d) (AlgebraicClosure F))
    (w120671 : ∀ f, MvPowerSeries.constantCoeff (Φ f) =
      algebraMap F (AlgebraicClosure F) (MvPowerSeries.constantCoeff f))
    (w355875 : ∀ j f, MvPowerSeries.pderiv j (Φ f) = Φ (∑ t, w441057 j t * MvPowerSeries.pderiv t f))
    (Q : Fin c → MvPowerSeries T F) (hQ : ∀ i, w078076 x w (Q i))
    (w127002 : ∀ i j, ∑ t, w441057 j t * MvPowerSeries.pderiv t (Q i) = 0)
    (w214103 : MvPowerSeries.constantCoeff
      (Matrix.of fun i j => MvPowerSeries.pderiv (C (.inl j)) (Q i)).det ≠ 0)
    (P : Fin d → Fin ω.g)
    (hP : ∀ i j, ∑ t, w441057 j t * w639837 ω o w w972207 (P i) t = if i = j then 1 else 0)
    (hκ : ∀ i j a,
      ∑ t, w441057 i t * MvPowerSeries.pderiv t (∑ t', w441057 j t' * w639837 ω o w w972207 a t') = 0) :
    ω.w733592 fun l => algebraMap F (AlgebraicClosure F) (z l) := by
  classical
  obtain ⟨ψ, hψ⟩ := w614906 hw0 w972207 w178794 hcov w162378 Φ w120671
  obtain ⟨Θ, hΘ⟩ := w578693 hx hw0 w738511 hw w972207 w441057 hcU Φ w355875 ψ hψ
  have w477261 := w777072 ω o hx hw0 w738511 hw w972207 C w441057 hcU Φ w120671 w355875 ψ hψ
    Θ hΘ Q hQ w127002 w214103 P hP
  have w286148 := w191278 ω o hx hw0 w738511 hw w972207 w441057 hcU Φ ψ Θ hΘ
  let v : Fin ω.g → KaehlerDifferential (AlgebraicClosure F) (w753350 Φ w w972207) := fun a =>
    ∑ l, aeval (fun l => ψ ⟨w (w972207 l), w907635 (w972207 l)⟩)
        (map (algebraMap k (AlgebraicClosure F)) (ω.c a o l)) •
      KaehlerDifferential.D (AlgebraicClosure F) (w753350 Φ w w972207)
        (ψ ⟨w (w972207 l), w907635 (w972207 l)⟩)
  have hδ : ∀ i j, (Θ j).liftKaehlerDifferential (v (P i)) = if i = j then 1 else 0 := by
    intro i j
    rw [w286148]
    split_ifs with hij
    · rw [← map_one ψ]
      congr 1
      exact Subtype.ext ((hP i j).trans (by simp [hij]))
    · rw [← map_zero ψ]
      congr 1
      exact Subtype.ext ((hP i j).trans (by simp [hij]))
  have hinj := w902966 Θ w477261
  have hfin := w936229 Θ w477261 (fun i => v (P i)) hδ
  have hconst : ∀ a j, (LinearMap.pi fun j => (Θ j).liftKaehlerDifferential) (v a) j ∈
      Set.range (algebraMap (AlgebraicClosure F) (w753350 Φ w w972207)) := by
    intro a j
    rw [LinearMap.pi_apply, w286148, w820427 w972207 w441057 Φ w120671 w355875 ψ hψ
      ⟨_, w282032 (hcU j) fun t => w484064 ω o hx hw0 w738511 hw w972207 a t⟩
      fun i => hκ i j a]
    exact ⟨_, rfl⟩
  have w217862 := w057969 (E := AlgebraicClosure F) _ hinj v hconst P
    (fun i j => by rw [LinearMap.pi_apply]; exact hδ i j)
  refine ⟨o, w753350 Φ w w972207, inferInstance, inferInstance,
    fun l => ψ ⟨w (w972207 l), w907635 (w972207 l)⟩, by simp [w884877],
    w639855 w972207 o hwo Φ ψ, w528830 w972207 Φ ψ hψ,
    w763141 w972207 w013895 Φ ψ, fun G hG => ?_,
    by rw [hfin]; exact hd, w217862.trans hfin.symm⟩
  exact w688685 hw0 w972207 z o w884877 hxc Φ w120671 ψ hψ G hG

end w387988.w607049
