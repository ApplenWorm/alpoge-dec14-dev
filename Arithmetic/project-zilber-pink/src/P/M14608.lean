import Mathlib
import P.M24072
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace w810138.w468798

section
variable {g : ℕ} {m d e : Type} [Fintype m] [Fintype d] [Fintype e]

private lemma w441907 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : Polynomial (MvPolynomial d ℂ)) {f : E → d → ℂ} {k : E → ℂ} {z : E}
    (hf : AnalyticAt ℂ f z) (hk : AnalyticAt ℂ k z) :
    AnalyticAt ℂ (fun x => w634623 P (f x) (k x)) z := by
  have hcoeff : ∀ a : MvPolynomial d ℂ, AnalyticAt ℂ (fun x => MvPolynomial.eval (f x) a) z := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.eval_C]
      exact analyticAt_const
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      exact hp.mul ((analyticAt_pi_iff.mp hf) i)
  have hsum : (fun x => w634623 P (f x) (k x)) =
      fun x => ∑ n ∈ P.support, MvPolynomial.eval (f x) (P.coeff n) * k x ^ n := by
    funext x
    simp [w634623, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rw [hsum]
  have := Finset.analyticAt_sum (𝕜 := ℂ) (c := z) P.support
    (f := fun n x => MvPolynomial.eval (f x) (P.coeff n) * k x ^ n)
    (fun n _ => (hcoeff _).mul (hk.pow n))
  rwa [Finset.sum_fn] at this

private lemma w889069 (w513829 : w490032) {γ : w467740 g} {q : v996760 g e}
    (hd : (den γ.1 (sym q.1)).det ≠ 0) : AnalyticAt ℂ (w468274 (e := e) γ) q :=
  (((w513829 g q.1).2 γ hd).1.comp analyticAt_fst).prod analyticAt_snd

omit [Fintype e] in
private lemma w959685 (w513829 : w490032) {γ : w467740 g} {q : v996760 g e}
    (hd : (den γ.1 (sym q.1)).det ≠ 0) : w468274 γ⁻¹ (w468274 γ q) = q := by
  have h := (((w513829 g q.1).2 γ hd).2.2.2 γ⁻¹).2
  rw [inv_mul_cancel, (w513829 g q.1).1] at h
  exact Prod.ext h.symm rfl

private lemma w856984 {U : w369767 g m} {Q : w273579 d (m ⊕ e)} {p : w052118 g d e}
    (hp : p ∈ w364208 U Q) : w897359 U Q p.1 p.2 := by
  obtain ⟨σ, -, hσ, w000881⟩ := hp
  simpa [hσ] using w000881.self_of_nhds

omit [Fintype d] [Fintype e] in
private lemma w937812 {U : w369767 g m} {Q : w273579 d (m ⊕ e)} {w : d → ℂ} {q : v996760 g e} {γ : w467740 g}
    (hγ : γ ∈ U.Γ) (hs : w897359 U Q w q) : w897359 U Q w (w468274 γ q) := by
  obtain ⟨hh, w976298, hP⟩ := hs
  obtain ⟨w492681, hx⟩ := U.w050415 γ hγ q.1 w976298
  exact ⟨hh, w492681, fun j => by simpa [w468274, hx] using hP j⟩

private lemma w896667 {U : w369767 g m} {Q : w273579 d (m ⊕ e)} {w579066 w247127 : d → ℂ} {r : ℝ}
    {σ : (d → ℂ) → v996760 g e} (hσ : AnalyticOnNhd ℂ σ (ball w579066 r))
    (w976298 : ∀ w ∈ ball w579066 r, (σ w).1 ∈ U.Ω) (hh : ∀ w ∈ ball w579066 r, MvPolynomial.eval w Q.h ≠ 0)
    (hw1 : w247127 ∈ ball w579066 r) (w000881 : ∀ᶠ w in 𝓝 w247127, w897359 U Q w (σ w)) :
    ∀ w ∈ ball w579066 r, w897359 U Q w (σ w) := by
  intro w hw
  refine ⟨hh w hw, w976298 w hw, fun j => ?_⟩
  have han : AnalyticOnNhd ℂ (fun w => w634623 (Q.P j) w (Sum.elim (U.x (σ w).1) (σ w).2 j))
      (ball w579066 r) := by
    intro w' hw'
    have hfst : AnalyticAt ℂ (fun w => (σ w).1) w' :=
      (analyticAt_fst (𝕜 := ℂ) (p := σ w')).comp (hσ w' hw')
    have hx : AnalyticAt ℂ (fun w => U.x (σ w).1) w' := 
      (U.w464246 _ (w976298 w' hw')).comp (f := fun w => (σ w).1) hfst
    have hsnd : AnalyticAt ℂ (fun w => (σ w).2) w' :=
      (analyticAt_snd (𝕜 := ℂ) (p := σ w')).comp (hσ w' hw')
    refine w441907 (Q.P j) analyticAt_id ?_
    cases j with
    | inl i => simpa using (analyticAt_pi_iff.mp hx) i
    | inr i => simpa using (analyticAt_pi_iff.mp hsnd) i
  have w579418 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball w579066 r).isPreconnected
    hw1 (w000881.mono fun w hw => hw.2.2 j)
  simpa using w579418 hw

end

theorem w512003 : w011384 := by
  intro w513829 _ hC g m d e _ _ _ U Q
  refine ⟨Q.ne, fun p hp => ?_, fun γ hγ p hp => ?_, fun w579066 hw0 => ?_, fun p hp => ?_⟩
  · have hs := w856984 hp
    exact ⟨hs.1, fun γ hγ => U.w795163 γ hγ _ hs.2.1⟩
  · have hs := w856984 hp
    obtain ⟨σ, w634888, hσ, w000881⟩ := hp
    have hd : (den γ.1 (sym (σ p.1).1)).det ≠ 0 := by
      rw [hσ]; exact U.w795163 γ hγ _ hs.2.1
    exact ⟨fun w => w468274 γ (σ w), (w889069 w513829 hd).comp w634888, by simp [hσ],
      w000881.mono fun w hw => w937812 hγ hw⟩
  · obtain ⟨r, hr, 𝓑, hfin, hball, hb, hcov⟩ := hC g m d e U Q w579066 hw0
    refine ⟨r, hr, (fun b => b.1) '' {b ∈ 𝓑 | ∀ w ∈ ball w579066 r, w897359 U Q w (b.1 w)},
      (hfin.subset (Set.sep_subset _ _)).image _, ?_, ?_⟩
    · rintro _ ⟨b, ⟨w747222, w050337⟩, rfl⟩
      refine ⟨(hb b w747222).1, fun w hw => ⟨b.1, (hb b w747222).1 w hw, rfl, ?_⟩⟩
      filter_upwards [isOpen_ball.mem_nhds hw] with w' hw' using w050337 w' hw'
    · intro p hp hp1
      have hs := w856984 hp
      obtain ⟨γ, hγ, b, w747222, hmem⟩ := hcov p.1 hp1 p.2 hs
      have w849889 := (hb b w747222).2.1
      have w918132 := fun w hw => ((hb b w747222).2.2 w hw).2
      obtain ⟨σ, w634888, hσ, w000881⟩ := hp
      have hd : (den γ.1 (sym (σ p.1).1)).det ≠ 0 := by
        rw [hσ]; exact U.w795163 γ hγ _ hs.2.1
      have hcont : ContinuousAt (fun w => w468274 γ (σ w)) p.1 :=
        ((w889069 w513829 hd).comp w634888).continuousAt
      have w752278 : ∀ᶠ w in 𝓝 p.1, w468274 γ (σ w) ∈ b.2 :=
        hcont.preimage_mem_nhds (w849889.mem_nhds (by simpa [hσ] using hmem))
      have w597734 : ∀ᶠ w in 𝓝 p.1, w897359 U Q w (b.1 w) := by
        filter_upwards [w752278, w000881, isOpen_ball.mem_nhds hp1] with w hwb hws hw
        have hsa := w937812 hγ hws
        rwa [← w918132 w hw _ hwb hsa]
      have w754092 := w896667 (hb b w747222).1 (fun w hw => ((hb b w747222).2.2 w hw).1) hball hp1 w597734
      refine ⟨γ⁻¹, inv_mem hγ, b.1, ⟨b, ⟨w747222, w754092⟩, rfl⟩, ?_⟩
      rw [← w918132 p.1 hp1 _ hmem (w937812 hγ hs), w959685 w513829 (U.w795163 γ hγ _ hs.2.1)]
  · have hs := w856984 hp
    obtain ⟨r, hr, 𝓑, -, -, hb, hcov⟩ := hC g m d e U Q p.1 hs.1
    obtain ⟨γ, hγ, b, w747222, hmem⟩ := hcov p.1 (mem_ball_self hr) p.2 hs
    have hcont : ContinuousAt (w468274 γ) p.2 :=
      (w889069 w513829 (U.w795163 γ hγ _ hs.2.1)).continuousAt
    refine ⟨ball p.1 r ×ˢ (w468274 γ ⁻¹' b.2),
      prod_mem_nhds (ball_mem_nhds _ hr) (hcont.preimage_mem_nhds ((hb b w747222).2.1.mem_nhds hmem)),
      ?_⟩
    rintro ⟨w, q⟩ ⟨hq, hw, hqb⟩ ⟨w', q'⟩ ⟨hq', -, w277753⟩ hww
    simp only at hww
    subst hww
    have hs1 := w856984 hq
    have w344415 := w856984 hq'
    have e1 := ((hb b w747222).2.2 w hw).2 _ hqb (w937812 hγ hs1)
    have e2 := ((hb b w747222).2.2 w hw).2 _ w277753 (w937812 hγ w344415)
    have w985840 : q = q' :=
      calc q = w468274 γ⁻¹ (w468274 γ q) := (w959685 w513829 (U.w795163 γ hγ _ hs1.2.1)).symm
        _ = w468274 γ⁻¹ (w468274 γ q') := by rw [e1, e2]
        _ = q' := w959685 w513829 (U.w795163 γ hγ _ w344415.2.1)
    rw [w985840]

end w810138.w468798
