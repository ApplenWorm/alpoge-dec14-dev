import P.M17385
import P.M71673

set_option autoImplicit false

noncomputable section
namespace w228282.w468798.P
open Matrix Complex Filter Topology Metric w810138 w810138.w468798

theorem v343061 : w198690 := fun w649652 d _ h f h0 hf hg =>
  w117377 h f (w649652 d h h0) hf fun a ha => hg a ha.1 ha.2.1 ha.2.2

theorem w339323 : w023611 := by
  intro w345179 w684294 G d e _ _ h S Γ hS f hf w713276
  have hI : I ∈ v017302 := by simp [v017302]
  have ho : IsOpen v017302 := isOpen_lt continuous_const continuous_im
  obtain ⟨r, hr, 𝓑, w747348, w583709, w462446⟩ := hS.loc (f I) (w713276 I hI)
  have := fun σ (hσ : σ ∈ 𝓑) => w684294 G d e h S Γ hS f hf w713276 I hI _ ((w583709 σ hσ).2 _ (mem_ball_self hr))
  choose! B w971503 w643057 w101995 using this
  refine ⟨B '' 𝓑, w747348.image _, ?_, fun u hu q hq => ?_⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨w971503 σ hσ, w101995 σ hσ⟩
  obtain ⟨β, c1, c2, w915672⟩ := w684294 G d e h S Γ hS f hf w713276 u hu q hq
  obtain ⟨γ, hγ, σ, hσ, e1⟩ := w462446 _ (w915672 I hI) (mem_ball_self hr)
  refine ⟨γ, hγ, B σ, ⟨σ, hσ, rfl⟩, ?_⟩
  have w464246 : AnalyticOnNhd ℂ (fun t => w468274 γ (B σ t)) v017302 := fun t ht =>
    (AnalyticAt.comp (g := w177209 γ) (f := fun t => (B σ t).1)
      ((w345179 G _).2 γ ((hS.mem _ (w101995 σ hσ t ht)).2 γ hγ)).1
      (analyticAt_fst.comp (w971503 σ hσ t ht))).prod (analyticAt_snd.comp (w971503 σ hσ t ht))
  have e2 : β I = w468274 γ (B σ I) := by rw [w643057 σ hσ]; exact e1
  obtain ⟨W, hW, hi⟩ := hS.inj _ (w915672 I hI)
  have t1 : ∀ᶠ t in 𝓝 I, (f t, β t) ∈ W := ((hf I hI).prod (c1 I hI)).continuousAt.eventually hW
  have t2 : ∀ᶠ t in 𝓝 I, (f t, w468274 γ (B σ t)) ∈ W :=
    ((hf I hI).prod (w464246 I hI)).continuousAt.eventually (by rw [e2] at hW; exact hW)
  rw [← c2]
  refine c1.eqOn_of_preconnected_of_eventuallyEq w464246 (convex_halfSpace_im_gt 0).isPreconnected hI ?_ hu
  filter_upwards [t1, t2, ho.mem_nhds hI] with t a1 a2 a3
  exact congrArg Prod.snd (hi ⟨w915672 t a3, a1⟩ ⟨hS.w050415 γ hγ _ (w101995 σ hσ t a3), a2⟩ rfl)

section
variable {G : ℕ} {d e R : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (w052118 G d e)}
  {Γ : Subgroup (w467740 G)}

def w479701 (S : Set (w052118 G d e)) (F : w052118 G d e → R) (w : d → ℂ) : Set R := {v | ∃ q, (w, q) ∈ S ∧ F (w, q) = v}

theorem w539394 (hS : w925139 h S Γ) {F : w052118 G d e → R} (hF : ∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, w468274 γ p.2) = F p)
    {w : d → ℂ} (hw : MvPolynomial.eval w h ≠ 0) : ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → v996760 G e), 𝓑.Finite ∧
      (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (ball w r) ∧ ∀ x ∈ ball w r, (x, σ x) ∈ S) ∧
      ∀ x ∈ ball w r, w479701 S F x = (fun φ => φ x) '' ((fun σ y => F (y, σ y)) '' 𝓑) := by
  obtain ⟨r, hr, 𝓑, w747348, w583709, w462446⟩ := hS.loc w hw
  refine ⟨r, hr, 𝓑, w747348, w583709, fun x hx => Set.ext fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨γ, hγ, σ, hσ, e1⟩ := w462446 _ hq hx
    have e2 : q = w468274 γ (σ x) := e1
    refine ⟨_, ⟨σ, hσ, rfl⟩, ?_⟩
    rw [e2]
    exact (hF γ hγ _ ((w583709 σ hσ).2 x hx)).symm
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    exact ⟨σ x, (w583709 σ hσ).2 x hx, rfl⟩

theorem w560639 (fl : w850570) (hS : w925139 h S Γ) {F : w052118 G d e → R}
    (hF : ∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, w468274 γ p.2) = F p) {a : ℂ → d → ℂ} (ha : w733139 h a) :
    ∃ 𝓑 : Set (ℂ → w052118 G d e), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Lift h S β) ∧
      ∀ u : ℂ, 0 < u.im → ∀ v ∈ w479701 S F (a u), ∃ β ∈ 𝓑, F (β u) = v := by
  obtain ⟨𝓑, w747348, w583709, w462446⟩ := fl G d e h S Γ hS a ha.1 ha.2.1
  refine ⟨(fun β u => (a u, β u)) '' 𝓑, w747348.image _, ?_, ?_⟩
  · rintro _ ⟨β, hβ, rfl⟩
    exact ⟨fun u hu => (ha.1 u hu).prod ((w583709 β hβ).1 u hu), (w583709 β hβ).2, ha.2.2⟩
  · rintro u hu _ ⟨q, hq, rfl⟩
    obtain ⟨γ, hγ, β, hβ, rfl⟩ := w462446 u hu q hq
    exact ⟨_, ⟨β, hβ, rfl⟩, (hF γ hγ _ ((w583709 β hβ).2 u hu)).symm⟩
end

theorem w708026 : w652244 := by
  intro _ w649652 fl _ G d e _ _ h S Γ hS F hA hF hE
  obtain ⟨P, P0, hP⟩ := w372586 h (w479701 S F) (w649652 d h hS.ne) (fun w hw => by
    obtain ⟨r, hr, 𝓑, w747348, w583709, w462446⟩ := w539394 hS hF hw
    refine ⟨r, hr, _, w747348.image _, ?_, w462446⟩
    rintro _ ⟨σ, hσ, rfl⟩ x hx
    exact AnalyticAt.comp (g := F) (f := fun y => (y, σ y)) (hA _ ((w583709 σ hσ).2 x hx))
      (analyticAt_id.prod ((w583709 σ hσ).1 x hx))) fun a ha => by
    obtain ⟨𝓑, w747348, w583709, w462446⟩ := w560639 fl hS hF ha
    choose! C hC using fun β (hβ : β ∈ 𝓑) => hE β (w583709 β hβ)
    obtain ⟨M, hM⟩ := (w747348.image C).bddAbove
    refine ⟨|M|, fun u u1 w780697 v w573381 => ?_⟩
    obtain ⟨β, hβ, rfl⟩ := w462446 u (by linarith) v w573381
    have := (hM ⟨β, hβ, rfl⟩).trans (le_abs_self M)
    exact (hC β hβ u u1 w780697).trans (mul_le_mul this (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right this (by linarith))) (Real.exp_pos _).le (abs_nonneg M))
  exact ⟨P, P0, fun p hp => hP p.1 (hS.mem p hp).1 _ ⟨p.2, hp, rfl⟩⟩

theorem w697625 : w162009 := by
  intro w258432 w519286 w475049 fl G d e _ _ h S Γ hS hc φ hA hF hL hE p₀ hp₀
  have hw := (hS.mem p₀ hp₀).1
  obtain ⟨c, w144612⟩ := w816664 w183201 w475049 h (w479701 S φ) (fun w hw => by
    obtain ⟨r, hr, 𝓑, w747348, w583709, w462446⟩ := w539394 hS hF hw
    refine ⟨r, hr, _, w747348.image _, ?_, ?_, w462446⟩
    · obtain ⟨q, hq⟩ := w258432 G d e h S Γ hS ⟨p₀, hp₀⟩ w hw
      have : φ (w, q) ∈ w479701 S φ w := ⟨q, hq, rfl⟩
      rw [w462446 w (mem_ball_self hr)] at this
      exact Set.Nonempty.of_image ⟨_, this⟩
    · rintro _ ⟨σ, hσ, rfl⟩ x z t ht
      have l1 : AnalyticAt ℂ (fun s : ℂ => x + s • z) t :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have w079641 : AnalyticAt ℂ (fun s : ℂ => (x + s • z, σ (x + s • z))) t :=
        l1.prod (AnalyticAt.comp (g := σ) (f := fun s : ℂ => x + s • z) ((w583709 σ hσ).1 _ ht) l1)
      exact ⟨AnalyticAt.comp (g := φ) (f := fun s : ℂ => (x + s • z, σ (x + s • z)))
        (hA _ ((w583709 σ hσ).2 _ ht)) (w079641.restrictScalars (𝕜 := ℝ)), hL _ t w079641
        ((l1.continuousAt.eventually (isOpen_ball.mem_nhds ht)).mono fun s hs => (w583709 σ hσ).2 _ hs)⟩)
    (fun a ha ε hε => by
      obtain ⟨𝓑, w747348, w583709, w462446⟩ := w560639 fl hS hF ha
      choose! Y hY using fun β (hβ : β ∈ 𝓑) => hE β (w583709 β hβ) ε hε
      obtain ⟨M, hM⟩ := (w747348.image Y).bddAbove
      refine ⟨max M 1, fun u u1 w780697 v w573381 => ?_⟩
      obtain ⟨β, hβ, rfl⟩ := w462446 u (lt_of_lt_of_le one_pos ((le_max_right _ _).trans w780697)) v w573381
      exact hY β hβ u u1 ((hM ⟨β, hβ, rfl⟩).trans ((le_max_left _ _).trans w780697))) _ hw
  obtain ⟨r, hr, 𝓑, w747348, w583709, w462446⟩ := w539394 hS hF hw
  have ex : ∃ σ ∈ 𝓑, ∃ x ∈ ball p₀.1 r, ∀ᶠ y in 𝓝 x, φ (y, σ y) = c := by
    by_contra hn
    have hUo : IsOpen {w | MvPolynomial.eval w h ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const
    obtain ⟨y, a1, a2, a3⟩ := ((w630204 isOpen_ball w747348.toFinset (fun σ y => φ (y, σ y) ≠ c) (fun σ hσ x hx => by
      have hσ' := w747348.mem_toFinset.1 hσ
      refine ⟨fun k => ContinuousAt.eventually_ne (ContinuousAt.comp (g := φ) (f := fun y => (y, σ y))
        (hA _ ((w583709 σ hσ').2 x hx)).continuousAt
        (continuousAt_id.prodMk ((w583709 σ hσ').1 x hx).continuousAt)) k, fun k => hn ⟨σ, hσ', x, hx, ?_⟩⟩
      simpa using k) _ (mem_ball_self hr)).and_eventually
        (Filter.Eventually.and (ball_mem_nhds _ hr) (hUo.mem_nhds hw))).exists
    have := w144612 y a3
    rw [w462446 y a2] at this
    obtain ⟨_, ⟨σ, hσ, rfl⟩, k⟩ := this
    exact a1 σ (w747348.mem_toFinset.2 hσ) k
  obtain ⟨σ, hσ, x, hx, ev⟩ := ex
  have all := w519286 G d e h S Γ hS hc (fun p => ((φ p - c : ℝ) : ℂ))
    (fun p hp => AnalyticAt.comp (g := ofRealCLM) (f := fun p => φ p - c) (ofRealCLM.analyticAt _)
      ((hA p hp).sub analyticAt_const))
    ⟨x, σ, ((w583709 σ hσ).1 x hx).continuousAt, by
      filter_upwards [ev, isOpen_ball.mem_nhds hx] with y a1 a2
      exact ⟨(w583709 σ hσ).2 y a2, by rw [a1, sub_self, ofReal_zero]⟩⟩
  intro q hq
  have e1 := ofReal_eq_zero.1 (all p₀ hp₀)
  have e2 := ofReal_eq_zero.1 (all q hq)
  linarith

end w228282.w468798.P
