import Mathlib
import P.M15837
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w535089 : w416652 := by
  intro w079641 w599009 w702562 w659776 w677475 w345364 w297032 w324956 good w841755 _ germ tan least atlas fin w183657 w236704 w012194 w762808 w283685 w495588 w231419 w239670 g
  classical
  obtain ⟨M₀, w646646, w378092⟩ := atlas g
  obtain ⟨M₁, hM1, w684102⟩ := good g
  refine ⟨M₀ * M₁, Nat.mul_pos w646646 hM1, fun M hM hd r => ?_⟩
  obtain ⟨c, 𝒯, hG⟩ := w684102 M hM ((dvd_mul_left _ _).trans hd)
  have hB := w841755 g r M c 𝒯 hG
  choose L _ _ 𝒞 hfin hcov using w378092 M hM ((dvd_mul_right _ _).trans hd) r
  suffices key : ∀ c₀ (X : w122178 g r M (L c₀) c₀), ∃ 𝒥 : w007973 g r M, 𝒥.w468798 ∧ 𝒥.Ω = sym '' X.U.Ω by
    choose 𝒥 h1 h2 using key
    refine ⟨⋃ c₀, 𝒥 c₀ '' 𝒞 c₀, Set.finite_iUnion fun c₀ => (hfin c₀).image _, ?_, fun T hT => ?_⟩
    · rintro _ ⟨_, ⟨c₀, rfl⟩, X, -, rfl⟩
      exact h1 _ _
    · obtain ⟨k, hk⟩ := (hB.off T hT).2 none
      obtain ⟨X, hX, w573381⟩ := hcov (none, k) (w074208 T) (by show sym _ ∈ w982834 g r; rwa [w809892 hT.1])
        (by rwa [w809892 hT.1])
      exact ⟨_, Set.mem_iUnion.2 ⟨_, X, hX, rfl⟩, h2 _ _ ▸ ⟨_, w573381, w809892 hT.1⟩⟩
  intro c₀ X
  have hW : ∀ u ∈ X.U.Ω, u ∈ X.C.W := fun u hu => X.full.all.1 ▸ hu
  obtain ⟨𝒢, h𝒢⟩ := (isNoetherianRing_iff_ideal_fg _).1 inferInstance X.P
  choose R hR w221876 using X.C.w846424
  choose β hβ using X.full.w074208
  obtain ⟨k₀, w578897, w053627, w809222⟩ := w929026
    ((⋃ P ∈ 𝒢, Set.range fun m => P.coeff m) ∪ Set.range fun x : Fin X.n × ℕ × _ => ((R x.1).coeff x.2.1).coeff x.2.2)
    ((𝒢.countable_toSet.biUnion fun _ _ => Set.countable_range _).union (Set.countable_range _))
  have ho : ∀ P ∈ 𝒢, Over k₀ P := fun P hP m => w809222 (Or.inl (Set.mem_biUnion hP ⟨m, rfl⟩))
  let e := Fintype.equivFin (Fin X.n ⊕ (w768082 (g + r) × w768082 (g + r)) ⊕ Unit)
  let Φ : w541248 (g + r) → Fin X.n ⊕ (w768082 (g + r) × w768082 (g + r)) ⊕ Unit → ℂ := fun v =>
    Sum.elim (X.U.x v) (Sum.elim (fun q => X.C.w517287 v q.1 q.2) fun _ => (X.C.w517287 v).det⁻¹)
  have hΦ : ∀ v ∈ X.U.Ω, ∀ q, AnalyticAt ℂ (fun u => Φ u q) v := by
    rintro v w573381 (j | q | _)
    exacts [analyticAt_pi_iff.1 (X.U.w464246 v w573381) j, X.C.w681595 _ _ v w573381,
      (w431027 fun i j => X.C.w681595 i j v w573381).inv (X.C.ne _ (hW v w573381)).2]
  let 𝒥 : w007973 g r M := ⟨_, c₀, sym '' X.U.Ω, fun T => Φ (w074208 T) ∘ e.symm, k₀, ⟨w578897, w053627⟩, by
    rintro _ ⟨v, w573381, rfl⟩
    have hc : AnalyticAt ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => w074208 (of T)) (sym v) :=
      analyticAt_pi_iff.2 fun p => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) p.1.2).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => Fin (g + r) → ℂ) p.1.1)).analyticAt _
    refine ⟨X.mu.mem v w573381, (X.rat v w573381).1, ?_, fun T => Φ (w074208 (of T)) ∘ e.symm, analyticAt_pi_iff.2 fun q =>
      AnalyticAt.comp_of_eq (g := fun u => Φ u (e.symm q)) (hΦ v w573381 _) hc (w016746 v), Eventually.of_forall fun _ => rfl⟩
    have h1 : ∀ᶠ T : w300491 (g + r) in 𝓝 (sym v), w074208 T ∈ X.U.Ω :=
      hc.continuousAt.eventually (X.U.isOpen.mem_nhds (by show w074208 (sym v) ∈ _; rwa [w016746]))
    exact eventually_nhdsWithin_iff.2 (h1.mono fun T h hT => ⟨_, h, w809892 hT.1⟩)⟩
  refine ⟨𝒥, fun z ξ D K hK hk hz hrel hind => ?_, rfl⟩
  let ν : Fin X.n ⊕ (w768082 (g + r) × w768082 (g + r)) ⊕ Unit → v297605 (g + r) ⊕ w247873 g r M ⊕ Fin 𝒥.n := fun q => .inr (.inr (e q))
  have hη : ∀ v q, 𝒥.η (sym v) (ν q) = Φ v q := fun v q => by
    show Φ (w074208 (sym v)) (e.symm (e q)) = _
    rw [w016746, e.symm_apply_apply]
  have hdir : ∀ v ∈ X.U.Ω, ∀ Δ q, v680926 𝒥.η (sym v) Δ (ν q) = fderiv ℂ (fun u => Φ u q) v (w074208 Δ) := fun v w573381 Δ q => by
    rw [← w083477 (hΦ v w573381 q).differentiableAt]
    show deriv (fun t : ℂ => Φ (w074208 (sym v + t • Δ)) (e.symm (e q))) 0 = _
    rw [e.symm_apply_apply]
  have rel : ∀ P₁ P₂ : MvPolynomial (_ ⊕ _) ℤ, (∀ v ∈ X.U.Ω, ∀ Δ,
      MvPolynomial.aeval (Sum.elim (𝒥.η (sym v)) (v680926 𝒥.η (sym v) Δ)) P₁ =
        MvPolynomial.aeval (Sum.elim (𝒥.η (sym v)) (v680926 𝒥.η (sym v) Δ)) P₂) → ∀ j,
      MvPolynomial.aeval (Sum.elim ξ fun k => D j (ξ k)) P₁ = MvPolynomial.aeval (Sum.elim ξ fun k => D j (ξ k)) P₂ :=
    fun P₁ P₂ h j => by
      have := hrel (MvPolynomial.map (algebraMap ℤ ℂ) (P₁ - P₂))
        (fun m => by rw [MvPolynomial.coeff_map]; exact intCast_mem _ _) (by
          rintro _ ⟨v, w573381, rfl⟩ Δ -
          rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, map_sub, h v w573381 Δ, sub_self]) j
      rwa [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, map_sub, sub_eq_zero] at this
  obtain ⟨v, w573381, hxv⟩ : (fun j => ξ (ν (.inl j))) ∈ X.U.x '' X.U.Ω := by
    rw [← X.w131620.2, ← h𝒢, MvPolynomial.zeroLocus_span]
    intro P hP
    have := hrel (MvPolynomial.rename (fun j => Sum.inl (ν (.inl j))) P) (w807427 (ho P hP) fun i j h => by
      simpa [ν] using h) (by
        rintro _ ⟨u, hu, rfl⟩ Δ -
        rw [MvPolynomial.eval_rename]
        have h1 : X.U.x u ∈ MvPolynomial.zeroLocus ℂ X.P := X.w131620.2 ▸ ⟨u, hu, rfl⟩
        have h2 := h1 P (h𝒢 ▸ Ideal.subset_span hP)
        rw [show X.U.x u = fun j => 𝒥.η (sym u) (ν (.inl j)) from funext fun j => (hη u (.inl j)).symm] at h2
        exact h2) ⟨0, hz⟩
    rw [MvPolynomial.eval_rename] at this
    exact this
  have hx : ∀ j, ξ (ν (.inl j)) = X.U.x v j := fun j => (congrFun hxv j).symm
  have r2 : ∀ k, ξ (.inr (.inl k)) = X.U.x v (X.ι k) := fun k => by
    have := rel (MvPolynomial.X (.inl (.inr (.inl k)))) (MvPolynomial.X (.inl (ν (.inl (X.ι k))))) (fun u hu Δ => by
      simp only [MvPolynomial.aeval_X, Sum.elim_inl, hη]
      exact ((X.rat u hu).2 k).symm) ⟨0, hz⟩
    simpa only [MvPolynomial.aeval_X, Sum.elim_inl, hx] using this
  let y : v460876 (g + r) ℂ := of fun i j => ξ (ν (.inr (.inl (i, j))))
  have w080042 : y.det ≠ 0 := by
    have hd : ∀ F : _ ⊕ _ → ℂ, MvPolynomial.aeval F (of fun i j => (MvPolynomial.X (.inl (ν (.inr (.inl (i, j))))) :
        MvPolynomial (_ ⊕ (v297605 (g + r) ⊕ w247873 g r M ⊕ Fin 𝒥.n)) ℤ)).det =
        (of fun i j => F (.inl (ν (.inr (.inl (i, j)))))).det := fun F => by
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp
    have := rel ((of fun i j => MvPolynomial.X (.inl (ν (.inr (.inl (i, j)))))).det *
      MvPolynomial.X (.inl (ν (.inr (.inr ()))))) 1 (fun u hu Δ => by
        simp only [map_mul, map_one, hd, MvPolynomial.aeval_X, Sum.elim_inl, hη]
        exact mul_inv_cancel₀ (X.C.ne _ (hW u hu)).2) ⟨0, hz⟩
    simp only [map_mul, map_one, hd, Sum.elim_inl] at this
    exact left_ne_zero_of_mul_eq_one this
  have w773159 : y.toBlocks₁₂ = sym (fun p => ξ (.inl p.1)) * y.toBlocks₂₂ := by
    ext i j
    have := rel (MvPolynomial.X (.inl (ν (.inr (.inl (.inl i, .inr j))))))
      (∑ k, MvPolynomial.X (.inl (.inl (v498322 i k).1)) * MvPolynomial.X (.inl (ν (.inr (.inl (.inr k, .inr j))))))
      (fun u hu Δ => by
        simp only [map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, hη]
        refine (congrFun (congrFun (X.C.flag u hu) i) j).trans
          (Matrix.mul_apply.trans (Finset.sum_congr rfl fun k _ => ?_))
        rw [w740389, ← congrFun (w016746 u) (v498322 i k)]
        rfl) ⟨0, hz⟩
    simp only [map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl] at this
    simp only [Matrix.mul_apply, w740389]
    exact this
  have w126696 : ∀ j, y.map (D j) = y * ∑ k, D j (X.U.x v (X.C.f k)) • X.C.B k v := fun j => by
    ext a b
    have := rel (MvPolynomial.X (.inr (ν (.inr (.inl (a, b))))))
      (∑ l, MvPolynomial.X (.inl (ν (.inr (.inl (a, l))))) *
        ∑ k, MvPolynomial.X (.inr (ν (.inl (X.C.f k)))) * MvPolynomial.X (.inl (ν (.inl (β k l b)))))
      (fun u hu Δ => by
        simp only [map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, hη, hdir u hu]
        have h1 := congrFun (congrFun (X.C.conn u (hW u hu) (w074208 Δ)) a) b
        simp only [X.full.all.2, Pi.one_apply, inv_one, one_smul, Matrix.mul_apply, Matrix.sum_apply,
          Matrix.smul_apply, smul_eq_mul, hβ _ _ _ u hu] at h1
        exact h1) j
    simp only [map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, hx] at this
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hβ _ _ _ v w573381]
    exact this
  obtain ⟨K', hK', w005232, -⟩ := w324956.2 z D
  obtain rfl : K' = K := Subfield.ext fun t => (hK' t).trans (hK t).symm
  simp only [r2] at hind ⊢
  exact ⟨_, ⟨v, w573381, rfl⟩, funext fun k => ((X.rat v w573381).2 k).symm,
    w084621 w079641 w599009 w702562 w659776 w677475 w345364 w297032 germ tan least fin w183657 w236704 w012194 w762808 w283685 w495588 w231419 w239670 X
      (fun γ hγ => ((hB.mem γ).1 hγ).1) w005232 𝒢.finite_toSet (fun P hP m => hk (ho P hP m)) h𝒢
      (fun j => ⟨R j, hR j, fun n m => hk (w809222 (Or.inr ⟨(j, n, m), rfl⟩)), fun u hu => w221876 j u (hW u hu)⟩) D hK
      (fun p => ξ (.inl p)) w573381 w080042 w773159 w126696 hind⟩

end w228282.w468798
