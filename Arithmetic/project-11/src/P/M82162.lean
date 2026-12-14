import P.M88237

section

noncomputable section

namespace w403962.w693281

open w357961 w357961.w560388.w846893 MvPolynomial

private theorem w980959 (p : ℕ) {ν : Type} {dep : ν → ℕ} (τ : ν → ℝ) (δ : ℝ) (a : v174850 dep) :
    v957260 p (fun l => τ l + δ) a = v957260 p τ a + δ * v957260 p 1 a := by
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [nsmul_eq_mul, Pi.one_apply]
  ring

private theorem w480998 {p : ℕ} {K ι S : Type} [Field K] [CommRing S] [Algebra K S] (n : ℕ)
    {z z' : w300491 p ι S} (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' :=
  MvPolynomial.algHom_ext fun v => by simpa [ev] using h v.1.1 v.1.2 v.2

private theorem w608961 {p : ℕ} [Fact p.Prime] {K ι S S' : Type} [Field K] [CommRing S]
    [Algebra K S] [CommRing S'] [Algebra K S'] (n : ℕ) (ψ : S →ₐ[K] S') (z : w300491 p ι S) :
    ψ.comp (ev K (fun _ : ι => n) z) =
      ev K (fun _ : ι => n) (fun l => WittVector.map ψ.toRingHom (z l)) :=
  MvPolynomial.algHom_ext fun v => by simp [ev]

private theorem w770624 (p : ℕ) [Fact p.Prime] {K : Type} [Field K] (κ : Type)
    (d n k : ℕ) (e : Fin d → Fin d → WittVector p K) {P : v129527 K (fun _ : κ × Fin d => n)}
    (hP : P ∈ w360719 p (fun _ : κ × Fin d => n) K 1 1 ⊓ w271546 p (fun _ : κ × Fin d => n) K 1 k) :
    w921185 p K κ d n e P ∈
      w360719 p (fun _ : κ × Fin d => n) K 1 1 ⊓ w271546 p (fun _ : κ × Fin d => n) K 1 k := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hP
  rw [← P.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hd := w363799 p K κ d n e (fun _ => 1) a
  rw [w548977, mem_restrictSupport_iff] at hd
  have w795580 : ∀ b ∈ (w921185 p K κ d n e (monomial a 1)).support,
      v957260 p (1 : κ × Fin d → ℝ) b = v957260 p 1 a := fun b hb => hd hb
  refine Submodule.mem_inf.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · change 1 ≤ v957260 p 1 b
    exact (w795580 b hb).ge.trans' (h1 ha)
  · change v957260 p 1 b ≤ k
    exact (w795580 b hb).le.trans (h2 ha)

theorem w076173 (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ν κ κ' φ : Type}
    {n k k' s : ℕ} {ψ : v129527 K (fun _ : ν => n) →ₐ[K] v129527 K (fun _ : ν => n)}
    {r : w300491 p κ (v129527 K fun _ : ν => n)} {r' : w300491 p κ' (v129527 K fun _ : ν => n)} {τ τ' : ν → ℝ}
    {γ γ' : ℕ → ℝ} {U U' : ℕ → φ → v129527 K fun _ : ν => n}
    (hD : (w271546 p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ w271546 p (fun _ : ν => n) K 1 k')
    (hB : ∀ j < s, (w271546 p (fun _ : ν => n) K 1 k ⊓ w271546 p (fun _ : ν => n) K τ (γ j)).map
      ψ.toLinearMap ≤ w271546 p (fun _ : ν => n) K 1 k' ⊓ w271546 p (fun _ : ν => n) K τ' (γ' j))
    (h0 : (w439130.w783971 p K n k r).map ψ.toLinearMap ≤ w439130.w783971 p K n k' r')
    (hU : ∀ j < s, ∀ f, ψ (U j f) ∈ Submodule.span K {U' j f}) :
    (w439130.null p K n k r τ γ U s).map ψ.toLinearMap ≤ w439130.null p K n k' r' τ' γ' U' s := by
  suffices ∀ j ≤ s,
      (w439130.null p K n k r τ γ U j).map ψ.toLinearMap ≤ w439130.null p K n k' r' τ' γ' U' j
      from
    this s le_rfl
  intro j hj
  induction j with
  | zero => simp [w439130.null]
  | succ j ih =>
    have ih := ih (Nat.le_of_succ_le hj)
    rw [w439130.null, w439130.null, Submodule.map_sup]
    refine sup_le_sup ih ((Submodule.map_inf_le _).trans (inf_le_inf (hB j hj) ?_))
    refine le_iInf fun f => (Submodule.map_mono (iInf_le _ f)).trans ?_
    rw [Submodule.map_mul, Submodule.map_sup, Submodule.map_sup]
    have w477261 : (Submodule.span K {U j f}).map ψ.toLinearMap ≤ Submodule.span K {U' j f} := by
      rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem]
      exact hU j hj f
    exact mul_le_mul' (sup_le_sup (sup_le_sup w477261 h0) ih) hD

theorem w061900 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν : Type) (n k : ℕ)
    (τ : ν → ℝ) {δ : ℝ} (γ : ℝ) (hδ : 0 ≤ δ) :
    w271546 p (fun _ : ν => n) K 1 k ⊓ w271546 p (fun _ : ν => n) K τ γ ≤
      w271546 p (fun _ : ν => n) K (fun l => τ l + δ) (γ + δ * k) := by
  intro Q hQ
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hQ
  rw [w606670] at h1 h2 ⊢
  intro a ha
  rw [w980959]
  linarith [mul_le_mul_of_nonneg_left (h1 a ha) hδ, h2 a ha]

theorem w553779 (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ν κ : Type}
    {d n : ℕ} (k : ℕ) (ψ : v129527 K (fun _ : ν => n) →ₐ[K] v129527 K (fun _ : ν => n))
    (e : Fin d → Fin d → WittVector p K) (r r' : w300491 p (κ × Fin d) (v129527 K fun _ : ν => n))
    (h : ∀ i q, ∀ j < n, (WittVector.map ψ.toRingHom (r (i, q))).coeff j =
      (∑ b : Fin d, WittVector.map (C : K →+* v129527 K (fun _ : ν => n)) (e q b) * r' (i, b)).coeff j) :
    (w439130.w783971 p K n k r).map ψ.toLinearMap ≤ w439130.w783971 p K n k r' := by
  rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
  refine ⟨w921185 p K κ d n e P, w770624 p κ d n k e hP, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [← AlgHom.comp_apply, w649550, ← AlgHom.comp_apply, w608961]
  refine DFunLike.congr_fun (w480998 n fun l j hj => ?_) P
  rw [MvPolynomial.algebraMap_eq]
  exact (h l.1 l.2 j hj).symm

end w403962.w693281
