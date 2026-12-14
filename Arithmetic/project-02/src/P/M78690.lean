module
public import P.M96116
public import P.M36186

@[expose] public section

noncomputable section

namespace w439130.V.w052580

open AlgebraicGeometry NumberField Module MvPolynomial w439130.V.w618655 w596018

private theorem w586498 {g g' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : v992012 g P)
    (hg : g ≤ g') : v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem w326829 {g g' : ℕ} {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (h : w913216 g w x) (hg : g ≤ g') : w913216 g' w x := by
  obtain ⟨a, b, ha, hb, w713276, hab⟩ := h
  exact ⟨a, b, w586498 ha hg, w586498 hb hg, w713276, hab⟩

private theorem w968506 {g g' : ℕ} {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (h : w854558 g w x) (hg : g ≤ g') : w854558 g' w x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, w586498 hb hg, hz⟩

private theorem w387994 {σ : Type} (P : MvPolynomial σ ℤ) : ∃ g, v992012 g P := by
  refine ⟨P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs, by omega, ?_⟩
  calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs :=
        Nat.le_add_left _ _
    _ ≤ 2 ^ (P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs) := Nat.lt_two_pow_self.le


private theorem w302759 {K Ω : Type*} [Field K] [AddCommGroup Ω] [Module K Ω]
    {n : ℕ} (v : Fin n → Ω) (w573381 : Submodule.span K (Set.range v) = ⊤) (ω : ⋀[K]^n Ω) :
    ∃ f : K, ω = f • exteriorPower.ιMulti K n v := by
  have w477261 := exteriorPower.ιMulti_family_span_of_span (n := n) K w573381
  have hsub : Set.range (exteriorPower.ιMulti_family K n v) ⊆
      {exteriorPower.ιMulti K n v} := by
    rintro x ⟨s, rfl⟩
    rw [Set.mem_singleton_iff, exteriorPower.ιMulti_family]
    congr 1
    have w759487 := (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono.eq_id
    rw [w759487]
    rfl
  have hmem : ω ∈ Submodule.span K {exteriorPower.ιMulti K n v} := by
    have := Submodule.span_mono (R := K) hsub
    rw [w477261, top_le_iff] at this
    rw [this]
    exact Submodule.mem_top
  obtain ⟨f, hf⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨f, hf.symm⟩


theorem w982776 : w087309 := by
  intro w883164 w205450 _ w095606 w586463 k _ _ V D hD N ω
  obtain ⟨d⟩ := w883164 k V D hD
  obtain ⟨T, hind, halg, w477261⟩ := w952173 w205450 V d.θ d.w225076
  obtain ⟨t, u, hu⟩ := w090283 w095606 w586463 V D hD
  choose gb hgb using halg
  choose w884060 hgu using fun l => w057245 d.w225076 (u l)
  choose f hf using fun i => w302759 _ w477261 (ω i)
  choose w341874 hgf using fun i => w057245 d.w225076 (f i)
  choose gp hgp using fun j => w387994 (d.g j)
  have w130187 {n : ℕ} (c : Fin n → ℕ) (i : Fin n) : c i ≤ ∑ j, c j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨(2 * V.M + 1) + d.r + N + t + ∑ b, gb b + ∑ l, w884060 l + ∑ i, w341874 i + ∑ j, gp j, d, T,
    ⟨⟨?_, hind, fun b => w968506 (hgb b) ?_, fun j => w586498 (hgp j) ?_⟩, ?_,
      ⟨t, ?_, u, fun l => w326829 (hgu l) ?_, hu⟩,
      fun i => ⟨f i, w326829 (hgf i) ?_, hf i⟩⟩⟩
  · change 2 * V.M + 1 + d.r ≤ _
    omega
  · have := w130187 gb b
    omega
  · have := w130187 gp j
    omega
  · omega
  · omega
  · have := w130187 w884060 l
    omega
  · have := w130187 w341874 i
    omega

end w439130.V.w052580
