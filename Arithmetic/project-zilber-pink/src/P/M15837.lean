import Mathlib
import P.M92753
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w084621 (w079641 : v972529) (w599009 : w997614) (w702562 : w867821) (w659776 : w008834) (w677475 : w573018) (w345364 : w149117) (w297032 : w122004) (germ : w694770)
    (tan : w856818) (least : w178629) (fin : w793860) (w183657 : w555082) (w236704 : w805234) (w012194 : w486778) (w762808 : w806635) (w283685 : v692238) (w495588 : w608831)
    (w231419 : w101526) (w239670 : w700540) {g r M L : ℕ} {c₀ : w247873 g r M} (X : w122178 g r M L c₀) (hΛ : ∀ γ ∈ w457624 g r M, w419489 γ)
    {K : Subfield ℂ} (hKc : IsAlgClosed K) {𝒢 : Set (MvPolynomial (Fin X.n) ℂ)} (h𝒢 : 𝒢.Finite)
    (w596845 : ∀ P ∈ 𝒢, Over K P) (w278017 : Ideal.span 𝒢 = X.P)
    (hR : ∀ j, ∃ R, R ≠ 0 ∧ w269166 K R ∧ ∀ v ∈ X.U.Ω, w634623 R (fun p => X.U.x v (X.C.f p)) (X.U.x v j) = 0)
    {z : ℕ} (D : Fin z → Derivation ℚ ℂ ℂ) (hK : ∀ t, t ∈ K ↔ ∀ j, D j t = 0) (σ : v297605 (g + r) → ℂ)
    {v : w541248 (g + r)} (w573381 : v ∈ X.U.Ω) {y : v460876 (g + r) ℂ} (hy : y.det ≠ 0)
    (w431676 : y.toBlocks₁₂ = sym (fun p => σ p.1) * y.toBlocks₂₂)
    (w215061 : ∀ j, y.map (D j) = y * ∑ k, D j (X.U.x v (X.C.f k)) • X.C.B k v)
    (hind : LinearIndependent ℂ fun j k => D j (X.U.x v (X.ι k))) :
    ∃ 𝔫, w228282.w496948 𝔫 (sym v) ∧
      (∀ j, ∃ Δ ∈ w481299 𝔫 (sym v), v680926 (F.v343061 (co M) c₀) (sym v) Δ = fun k => D j (X.U.x v (X.ι k))) ∧
      w228282.w457948 𝔫 (sym v) + z ≤ w836985 K σ + v857391 K (co M (sym v)) ∧
      (∃ T₀ ∈ w228282.v460018 𝔫 (sym v), ∀ c k, co M T₀ k / co M T₀ c ∈ K) ∧
      ∀ 𝔮 T₁, w228282.w668408 𝔮 T₁ → F.v807956 (w982834 g r) (co M) K (sym v) ⊆ w059429 (w457624 g r M) (w228282.v460018 𝔮 T₁) →
        ∃ γ ∈ w457624 g r M, ∃ w557982, w773707 (v886128 γ.1) 𝔫 w557982 ∧ w557982 ≤ 𝔮 ∧ w228282.w668408 𝔮 (v089970 γ.1 (sym v)) := by
  classical
  have hW : ∀ u ∈ X.U.Ω, u ∈ X.C.W := fun u hu => X.full.all.1 ▸ hu
  have w702157 : ∀ u ∈ X.U.Ω, ∀ j, AnalyticAt ℂ (fun u => X.U.x u j) u := fun u hu => analyticAt_pi_iff.1 (X.U.w464246 u hu)
  obtain ⟨n₁, n₂, a, hai, hn₁, w663329, w049769⟩ := w236704 _ _ _ K σ (fun k => co M (sym v) k / co M (sym v) c₀)
    fun q : w768082 (g + r) × w768082 (g + r) => y q.1 q.2
  obtain ⟨Q, w806956, s, w656176, hS, hsa, hga, hQ, w374197, w363338, w382248, w215382, hδ⟩ := w239670 _ _ _ _ X.U X.v1 X.C K 𝒢 a
    (fun p => σ p.1) y v w573381 X.mu.sep X.full h𝒢 w596845 (w278017 ▸ X.w131620) hai
    (fun p => w663329 _ (isAlgebraic_algebraMap (⟨σ p.1, (le_sup_right : _ ≤ K ⊔ _)
      (Subfield.subset_closure (Or.inl ⟨_, rfl⟩))⟩ : ↥(K ⊔ Subfield.closure _))))
    (fun j => w663329 _ (by
      obtain ⟨R, h1, h2, h3⟩ := hR j
      refine w532189 (sup_le_sup_left (Subfield.closure_mono ?_) K) (w012194 _ K (fun u p => X.U.x u (X.C.f p))
        (fun u => X.U.x u j) v R (analyticAt_pi_iff.2 fun p => w702157 v w573381 _) (X.C.w667821 v (hW v w573381))
        (w702157 v w573381 j).continuousAt h1 h2 (Filter.mem_of_superset (X.U.isOpen.mem_nhds w573381) h3))
      rintro _ ⟨p, rfl⟩
      obtain ⟨k, hk⟩ := X.cf p
      exact Or.inr ⟨k, by simp only [hk, (X.rat v w573381).2]; rfl⟩)) (fun i j => w049769 (i, j)) hy w431676
  obtain ⟨⟨w767005, w058356, ha⟩, ⟨hs, hg⟩, w050337, w313712⟩ := id hS
  have w976298 : ∀ w ∈ w806956, s w ∈ X.U.Ω := fun w hw => (w050337 w hw).1.2.1
  have w779249 : ∀ u ∈ X.U.Ω, (X.C.w517287 u).det ≠ 0 := fun u hu => (X.C.ne _ (hW u hu)).2
  set c0 : (Fin n₁ ⊕ Fin n₂ → ℂ) → v460876 (g + r) ℂ := fun w => w656176 w * (X.C.w517287 (s w))⁻¹ with w415115
  have hc0 : w906474 ℂ c0 w806956 := fun i j w hw => w132309 (fun i j => hg i j w hw)
    (w417481 (fun i j => AnalyticAt.comp (g := fun u => X.C.w517287 u i j) (X.C.w681595 i j _ (w976298 w hw)) (hs w hw))
      (w779249 _ (w976298 w hw))) i j
  have hcd : ∀ w ∈ w806956, (c0 w).det ≠ 0 := fun w hw => by
    simp only [c0, det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (w050337 w hw).2 (inv_ne_zero (w779249 _ (w976298 w hw)))
  have hD0 : ∀ j, w069117 ℂ c0 a (fun i => D j (a i)) = 0 := fun j => hδ (D j) (fun t ht => (hK t).1 ht j) (w215061 j)
  obtain ⟨sk, μ, w937202, hμ⟩ := w762808 _ _ K a (v407895 c0) hai w382248
  have hdn := w283685 _ _ _ K a c0 D sk μ hai hK
    (fun i j w hw => by rw [Set.mem_singleton_iff.1 hw]; exact hc0 i j a ha) (hcd a ha) w937202 hμ hD0
  obtain ⟨w148330, hom⟩ := w495588 _ _ c0 w806956 a sk μ w767005 w058356.isPreconnected ha hc0 hcd (fun i p q => by
    obtain ⟨-, P, hP, -, h⟩ := w382248 i p q
    exact ⟨_, h, P, hP, fun w hw => hw⟩) w937202 (fun i k => (hμ i k).1) hdn
  set A := X.C.w517287 v * y⁻¹ with w057948
  have w771466 : A * y = X.C.w517287 v := by rw [← hga, w313712, hsa]
  have hA : A.det ≠ 0 := fun h0 => w779249 v w573381 (by rw [← w771466, det_mul, h0, zero_mul])
  obtain ⟨e1, e2, w694113, w033666⟩ := w743381 w767005 ha hc0 hA hdn w148330 hom
  have w890221 := fin g r _ _ X.U X.v1 X.C Q w806956 a s w656176 A X.mu X.full hS
  have hc : (fun w => A * w656176 w * (X.C.w517287 (s w))⁻¹) = fun w => A * c0 w := funext fun w => Matrix.mul_assoc _ _ _
  simp only [hc] at w890221
  obtain ⟨S, Γ, 𝔩, 𝔫, hM, hn, w114966, w424745⟩ := w890221 e2 w694113 w033666
  rw [hsa] at w424745
  obtain ⟨𝒩, w610743, hKN, -, hN⟩ := w183657 _ K a hai
  have hch : ∀ j n, D j (X.U.x v n) = fderiv ℂ (fun u => X.U.x u n) v (fderiv ℂ s a fun i => D j (a i)) := fun j n => by
    have := (hN _ ((w610743 _).2 (w374197 n))).2.2.2 (D j) fun t ht => (hK t).1 ht j
    rw [fderiv_fun_comp (g := fun u => X.U.x u n) a (w702157 _ (w976298 a ha) n).differentiableAt (hs a ha).differentiableAt,
      hsa] at this
    exact this
  obtain ⟨E, hE, w000881⟩ := (w231419 _).1 _ _ z (sym v) (fun i => v407895 (fun w => A * c0 w) i a) (fun j i => D j (a i))
    (fun i => by
      rw [e1]
      exact (w231419 _).2 _ _ A y _ (w771466 ▸ w779249 v w573381) w431676 (w771466 ▸ X.C.flag v w573381) (w215382 i))
    (fun j => by rw [w749274, w650030 A fun i j => hc0 i j a ha, hD0, Matrix.mul_zero, Matrix.zero_mul])
    (Fintype.linearIndependent_iff.2 fun l hl => Fintype.linearIndependent_iff.1 hind l (funext fun k => by
      have h1 := congrArg (fderiv ℂ (fun u => X.U.x u (X.ι k)) v)
        (w363338 (∑ j, l j • fun i => D j (a i)) fun i => by simpa using congrFun hl i)
      simp only [map_sum, map_smul, map_zero, ← hch] at h1
      simpa using h1))
  obtain ⟨w504272, hsub, -⟩ := hn.w831843 _ ⟨_, w114966 a ha, congrArg sym hsa⟩
  have hws : ∀ w ∈ w806956, sym (s w) ∈ w228282.v460018 𝔩 (sym v) := fun w hw => hsub ⟨_, w114966 w hw, rfl⟩
  have w734129 : ∀ u ∈ X.U.Ω, co M (sym u) = co M (sym u) c₀ • fun k => X.U.x u (X.ι k) := fun u hu => funext fun k => by
    rw [Pi.smul_apply, (X.rat u hu).2, smul_eq_mul, F.v343061, mul_div_cancel₀ _ (X.rat u hu).1]
  refine ⟨𝔩, w504272, fun j => ⟨sym (fderiv ℂ s a fun i => D j (a i)), ?_, funext fun k => ?_⟩, ?_, ?_,
    fun 𝔮 T₁ hq hloc => ?_⟩
  · have h0 : a + (0 : ℂ) • (fun i => D j (a i)) = a := by simp
    have hl : HasDerivAt (fun t : ℂ => a + t • fun i => D j (a i)) (fun i => D j (a i)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const fun i => D j (a i)).const_add a
    have ht := hl.continuousAt.tendsto
    rw [h0] at ht
    have := tan g r 𝔩 (fun t => s (a + t • fun i => D j (a i)))
      (AnalyticAt.comp_of_eq (g := s) (f := fun t : ℂ => a + t • fun i => D j (a i)) (hs a ha)
        (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) h0) (by
        rw [h0, hsa]
        exact (ht.eventually (w767005.mem_nhds ha)).mono fun t h => hws _ h)
    rw [h0, hsa, show deriv (fun t : ℂ => s (a + t • fun i => D j (a i))) 0 = _ from
      ((hs a ha).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl h0.symm).deriv] at this
    exact this
  · set w := fderiv ℂ s a fun i => D j (a i) with hw
    have h1 := w083477 (w702157 v w573381 (X.ι k)).differentiableAt (sym w)
    rw [w016746] at h1
    rw [hch, ← h1]
    have ht : Tendsto (fun t : ℂ => v + t • w) (𝓝 0) (𝓝 v) := by
      simpa using (show Continuous fun t : ℂ => v + t • w by fun_prop).tendsto 0
    refine Filter.EventuallyEq.deriv_eq ((ht.eventually (X.U.isOpen.mem_nhds w573381)).mono fun t h => ?_)
    have h2 : sym v + t • sym w = sym (v + t • w) :=
      ((w574846.map_add v (t • w)).trans (congrArg _ (w574846.map_smul t w))).symm
    simp only [h2, w016746, (X.rat _ h).2]
  · have h1 := w424745 E w000881
    have h2 := w947510 K (co M (sym v)) c₀
    rw [Fintype.card_fin] at hE
    omega
  · obtain ⟨w, hwK, hw⟩ := (dense_pi Set.univ fun _ _ => w847383 hKc).exists_mem_open w767005 ⟨a, ha⟩
    have hxK : ∀ n, X.U.x (s w) n ∈ K := fun n => w414807 hKc (p := (Q.P (.inl n)).map (MvPolynomial.eval w))
      (fun h0 => by
        obtain ⟨t, ht⟩ := Q.lc (.inl n)
        have h1 := congrArg (fun p => p.coeff (Q.P (.inl n)).natDegree) h0
        simp only [Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at h1
        exact (w050337 w hw).1.1 (by rw [ht, map_mul, h1, zero_mul]))
      (fun k => by rw [Polynomial.coeff_map]; exact v132512 (hQ _ k) fun i => hwK i trivial) ((w050337 w hw).1.2.2 (.inl n))
    refine ⟨_, hws w hw, fun c k => ?_⟩
    rw [w734129 _ (w976298 w hw), Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ (X.rat _ (w976298 w hw)).1]
    exact div_mem (hxK _) (hxK _)
  · have := w495472 w079641 w599009 w702562 w659776 w677475 w345364 w297032 germ least hM hn hΛ
      (σ := fun w => (s w, fun x => (A * w656176 w) x.1 x.2)) w767005 w058356 ha
      (fun w hw => (hs w hw).prod (analyticAt_pi_iff.2 fun x => w132309 (f := fun _ => A)
        (fun _ _ => analyticAt_const) (fun i j => hg i j w hw) _ _)) w114966 hq fun w hw =>
      hloc ⟨X.mu.mem _ (w976298 w hw), by
        rintro _ ⟨k, P, hP, hPK, rfl⟩ h0
        let ψ : (Fin n₁ ⊕ Fin n₂ → ℂ) → ℂ := fun w => MvPolynomial.eval (fun k => X.U.x (s w) (X.ι k)) P
        have h1 : ψ ∈ 𝒩 := by
          have : ψ = ∑ m ∈ P.support, (fun _ => P.coeff m) * ∏ i, (fun w => X.U.x (s w) (X.ι i)) ^ m i := by
            funext w
            simp [ψ, MvPolynomial.eval_eq']
          rw [this]
          exact sum_mem fun m _ => mul_mem (hKN _ (hPK m)) (prod_mem fun i _ => pow_mem ((w610743 _).2 (w374197 _)) _)
        have h2 : AnalyticOnNhd ℂ ψ w806956 := fun w hw => AnalyticAt.aeval_mvPolynomial
          (fun k => AnalyticAt.comp (g := fun u => X.U.x u (X.ι k)) (w702157 _ (w976298 w hw) _) (hs w hw)) P
        beta_reduce at h0 ⊢
        rw [w734129 v w573381, w145791 hP, mul_eq_zero_iff_left (pow_ne_zero _ (X.rat v w573381).1), ← hsa] at h0
        rw [w734129 _ (w976298 w hw), w145791 hP, show MvPolynomial.eval _ P = 0 from
          h2.eqOn_zero_of_preconnected_of_eventuallyEq_zero w058356.isPreconnected ha ((hN ψ h1).2.2.1 h0) hw, mul_zero]⟩
    rwa [hsa] at this

end w228282.w468798
