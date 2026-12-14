module
public import P.M21337
public import P.M26066
public import P.M87878
public import P.M24892

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

open w196361 w711204 w618132 w404762 in
theorem w664599 : w404762 := by
  intro hCK w153368 hSI w393929 _ S K _ _ _ _ P hP S₀ w209012 w157548 F hF T A hA hx
  classical
  obtain ⟨o, ξ, h, w704338, hξ⟩ := id hP
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  have w863052 : ∀ (D : Derivation S.E K K) a, S.w911943 D P a = S.ω.v080867 a o ξ D := fun D a =>
    S.G.w326862 S.homogeneous a (D.restrictScalars S.k) w704338 h
  obtain ⟨⟨m, e, he⟩, C, hN, w357194⟩ := hCK S.k S.r S.ι S.ρ S.homogeneous S.ω S.spanning S.closed S.E K o ξ h hξ
  have hN' : ∀ D : Derivation S.E K K, w243684 (w594367 (E := S.E) S.ω o ξ) D ↔ ∀ f ∈ C, D f = 0 := hN
  have w681963 : ∀ t, (∃ D, w243684 (w594367 (E := S.E) S.ω o ξ) D ∧ w594367 S.ω o ξ D = t) ↔
      t ∈ Submodule.span K (Set.range fun j a => algebraMap S.E K (e j a)) := he
  intro lam w605702 D
  have w977828 : ∀ j, ∑ a, lam a * e j a = 0 := fun j => by
    obtain ⟨D₀, -, w341762⟩ := (w681963 _).2 (Submodule.subset_span ⟨j, rfl⟩)
    exact w605702 (e j) ⟨D₀, funext fun a => (w863052 D₀ a).trans (congrFun w341762 a)⟩
  have w477261 : ∀ t ∈ Submodule.span K (Set.range fun j a => algebraMap S.E K (e j a)),
      ∑ a, lam a • t a = 0 := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨j, rfl⟩ := ht
      have h1 := congrArg (algebraMap S.E K) (w977828 j)
      simpa only [map_sum, map_mul, map_zero, Algebra.smul_def] using h1
    | zero => simp
    | add t t' _ _ ht ht' => simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, ht, ht', add_zero]
    | smul c t _ ht =>
      have h1 : ∑ a, lam a • (c • t) a = c * ∑ a, lam a • t a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
        ring
      rw [h1, ht, mul_zero]
  suffices hst : w243684 (w594367 (E := S.E) S.ω o ξ) D by
    have h1 := w477261 _ ((w681963 _).1 ⟨D, hst, rfl⟩)
    simpa only [w477108, w863052] using h1
  by_contra w622033
  have w264725 : ∃ D' : Derivation S.E C C, D' ≠ 0 := by
    by_contra w264725
    push_neg at w264725
    refine w622033 ((hN' D).2 fun f hf => ?_)
    obtain ⟨c, hc⟩ := w785329 (C := C)
      (w671996.w832477 (K := C) (x := ⟨f, hf⟩) fun D' => by rw [w264725 D']; rfl)
    have hfc : f = algebraMap S.E K c := by
      rw [IsScalarTower.algebraMap_apply S.E C K, hc]
      rfl
    rw [hfc, D.map_algebraMap]
  obtain ⟨D', hD'⟩ := w264725
  have hmax : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
    intro f hf
    refine ⟨⟨f, w357194 f fun D hD => ?_⟩, rfl⟩
    obtain ⟨v, w573381⟩ := w671996.w141057 (C := C) D fun c => (hN' D).1 hD _ c.2
    rw [← w573381]
    exact hf v
  obtain ⟨w951349, w444711, w128505⟩ := w705642 e
  have w912840 : ∀ t : Fin S.ω.g → K, (∀ i, ∑ a, w444711 i a • t a = 0) →
      ∃ D, w243684 (w594367 (E := S.E) S.ω o ξ) D ∧ w594367 S.ω o ξ D = t :=
    fun t ht => (w681963 t).2 ((w128505 K t).1 ht)
  have w629422 : ∀ (v : Derivation C K K) i, ∑ a, w444711 i a • S.ω.v080867 a o ξ v = 0 := by
    intro v i
    have w974297 : w243684 (w594367 (E := S.E) S.ω o ξ) (v.restrictScalars S.E) :=
      (hN' _).2 fun f hf => v.map_algebraMap ⟨f, hf⟩
    exact (w128505 K _).2 ((w681963 _).1 ⟨_, w974297, rfl⟩) i
  have w044605 : ∀ t : Fin S.ω.g → S.E, (∀ i, ∑ a, w444711 i a * t a = 0) → t ∈ Submodule.span S.E (Set.range e) := by
    intro t ht
    have h1 := (w128505 S.E t).1 fun i => by simpa [smul_eq_mul] using ht i
    simpa using h1
  have w000881 : ∀ j, ∃ v : Derivation C K K, ∀ a, S.ω.v080867 a o ξ v = algebraMap S.E K (e j a) := by
    intro j
    obtain ⟨D, hD, w739702⟩ := (w681963 _).2 (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨v, w573381⟩ := w671996.w141057 (C := C) D fun c => (hN' D).1 hD _ c.2
    refine ⟨v, fun a => ?_⟩
    rw [show (⇑v : K → K) = ⇑D from funext w573381]
    exact (w477108 S.ω o ξ D a).symm.trans (congrFun w739702 a)
  obtain ⟨N, n, o', y, hy, hcov⟩ := w153368 S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.spanning S.closed S.E C K o ξ h hξ
    hmax m w951349 e w444711 w044605 w629422 w000881
  obtain ⟨j₀, -⟩ := hcov ⊤ (fun _ => ValuationSubring.mem_top _)
    ⟨o, h.1, by rw [h.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
  set w : Derivation S.E C C → Fin w951349 → C :=
    fun D i => (n j₀ : C)⁻¹ * ∑ a, w444711 i a • S.ω.v080867 a (o' j₀) (y j₀) D
  have hrel : ∀ (D : Derivation S.E K K) (D' : Derivation S.E C C),
      (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
      ∀ i, algebraMap C K (w D' i) = 1 • ∑ a, w444711 i a • S.ω.v080867 a o ξ D := by
    intro D D' hD i
    have h1 := (hy j₀).2.2 D D' hD i
    have w143865 : (n j₀ : K) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
    show algebraMap C K ((n j₀ : C)⁻¹ * ∑ a, w444711 i a • S.ω.v080867 a (o' j₀) (y j₀) D') = _
    rw [map_mul, map_inv₀, map_natCast, h1, one_smul, nsmul_eq_mul, inv_mul_cancel_left₀ w143865]
  have w510619 : ∀ j (D' : Derivation S.E C C) i,
      ∑ a, w444711 i a • S.ω.v080867 a (o' j) (y j) D' = n j • w D' i := by
    intro j D' i
    apply (algebraMap C K).injective
    obtain ⟨D, hD⟩ := w671996.w924966 (K := K) D'
    rw [(hy j).2.2 D D' hD i, map_nsmul, hrel D D' hD i, one_smul]
  have hY : ∀ s ∈ S₀, ∃ τ : K →ₐ[S.E] K, S.G.map S.homogeneous (τ.restrictScalars S.k) P = P + S.const K s ∧
      ∀ j l, τ (algebraMap C K (y j l)) = algebraMap C K (y j l) := by
    intro s hs
    obtain ⟨τ, hτ⟩ := w192698.v129616.w428862 S hP
    exact ⟨(τ (.ofAdd ⟨s, w209012 hs⟩) : K →ₐ[S.E] K), hτ _, fun j l =>
      w257845 S hP w209012 w157548 h w704338 C hN hs _ (hτ _) _ (y j l).2⟩
  obtain ⟨F', w687721, w035851⟩ :=
    w261728 S w704338 h.2.1 hξ (fun j l => algebraMap C K (y j l)) hY F hF
  obtain ⟨T₂, hT₂⟩ := hSI S.r N S.ω.Λ S.E K (w802733 ξ fun j l => algebraMap C K (y j l)) fun O hO hint =>
    hcov O hO hint
  obtain ⟨q, hq, w904699⟩ := w393929 S.k S.r S.ι S.ρ S.homogeneous S.ω S.E C N w951349 n o' (fun i => y i.1 i.2) w444711 w
    (fun j => ⟨(hy j).1, (hy j).2.1, w510619 j⟩) ⟨D', hD'⟩
    (fun _ h0 => w116743 (w' := w) hN' w912840 one_pos hrel S.spanning h hξ h0)
    (fun _ hs => w585561 (w' := w) hN' w912840 one_pos hrel S.spanning S.closed h hξ hs) F' w687721
    (T ∪ T₂)
  have w994600 : ∀ q₁ : MvPolynomial (Fin N × Fin (S.r + 1)) S.E,
      aeval (w802733 ξ fun j l => algebraMap C K (y j l)) (rename (fun i => (some i.1, i.2)) q₁) =
        algebraMap C K (aeval (fun i => y i.1 i.2) q₁) := by
    intro q₁
    rw [aeval_rename, ← aeval_algebraMap_apply]
    rfl
  obtain ⟨q₀, hq₀, hx₀⟩ := w035851 (rename (fun i => (some i.1, i.2)) q) (by
    rw [w994600]
    exact (map_ne_zero _).2 hq)
  obtain ⟨p, w840784, x, hpx, hxo, hxq⟩ : ∃ p ∈ A, ∃ x, p.v753664 x ∧ x o = 1 ∧ eval x q₀ ≠ 0 := by
    by_contra hno
    push_neg at hno
    exact hq₀ (w052364.w398732 S hA.2 w704338 h.2.1 q₀ fun p hp x hx hxo => by
      exact hno p hp x hx hxo)
  have w424068 : ∀ q' : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q' = 0 → eval x q' = 0 := fun q' hq' => by
    have h1 := (w473788.v294081.w486827 w704338 hpx h.2.1 hxo).1 (hA.1 w840784) q' hq'
    exact h1
  obtain ⟨x', w263966, w895565, w117079, w575199, w845003⟩ := hx₀ p x hpx hxo w424068
    (fun σ hσ => by simpa only [one_smul] using (hx p w840784).1 σ hσ) hxq
  obtain ⟨O, w903384, hnot⟩ := w904699 (fun i => x' (some i.1, i.2)) (fun i => w895565 _ _)
    (fun q₁ hq₁ => by
      have h1 := w117079 (rename (fun i => (some i.1, i.2)) q₁) (by rw [w994600, hq₁, map_zero])
      rw [aeval_rename] at h1
      exact h1)
    (by
      rw [aeval_rename] at w845003
      exact w845003)
  have hint : w737083 S.ω.Λ O x := (S.w466619 O hpx).1 (by
    simpa only [one_smul] using (hx p w840784).2 O fun t ht => w903384 t (Finset.mem_union_left _ ht))
  have hint' : w737083 S.ω.Λ O fun l => x' (none, l) := by
    have h1 : (fun l => x' (none, l)) = x := funext w263966
    rw [h1]
    exact hint
  obtain ⟨j, hj⟩ := hT₂ x' w117079 w575199 O (fun t ht => w903384 t (Finset.mem_union_right _ ht)) hint'
  exact hnot j hj

end w387988.w430892
