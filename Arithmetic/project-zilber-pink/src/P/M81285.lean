import P.M34855
import P.M04540
import P.M53707
import P.M05415
import P.M74008
import P.M87504
import P.M15591
import P.M87772

set_option autoImplicit false
noncomputable section
namespace w581521.w399875.w497977
open Matrix Complex w581521.w063846 w581521.H Filter Topology Metric
open MvPolynomial (eval)
open w810138.w527224 (w488775 w175802 w615345 w095070 w628036 w953472 v074912 w965520 w617739 v968609 w046834 w619806 w385141 v383305 w775528 w717044 w092135 w575020 w879376 w965933 w674956 w656145 w009159 w645110 w056380)
open w810138.w468798 (v017302)
open w581521.v783488 (w207321 w052118 v996760 w925139 w468274 w177209 w467740 w541248)

def w539166 {g : w207321} {d e : Type} (S : Set (w052118 g d e)) : Prop := ∀ p ∈ S, p.2.1 ∈ g.X
theorem w055503 {g : w207321} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (w052118 g d e)} {Γ : Subgroup (w467740 g)}
    (hc : w925139 h S Γ) : w539166 S := fun p hp => (hc.mem p hp).2 1 Γ.one_mem
theorem w909598 : v783488.w451262 := v783488.H.w565554 v783488.w345179
theorem w684294 : v783488.w526187 := v783488.H.w811181 v783488.w345179 w909598
theorem w848867 {g : w207321} (γ : w467740 g) : AnalyticOnNhd ℂ (w177209 γ) g.X := fun v h => ((v783488.w345179 g v).2 γ h).1
theorem w075158 {g : w207321} (γ : w467740 g) {v : w541248 g} (h : v ∈ g.X) : w177209 γ v ∈ g.X := (((v783488.w345179 g v).2 γ h).2.2.2 1).1
theorem w230189 {g : w207321} (γ δ : w467740 g) {v : w541248 g} (h : v ∈ g.X) : w177209 (γ * δ) v = w177209 γ (w177209 δ v) :=
  (((v783488.w345179 g v).2 δ h).2.2.2 γ).2
theorem w463849 {g : w207321} (v : w541248 g) : w177209 1 v = v := (v783488.w345179 g v).1
def w312634 : Prop := ∀ (g : w207321) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 g d e))
  (Γ : Subgroup (w467740 g)), w925139 h S Γ → ∀ (Y : Type) [TopologicalSpace Y] (D : Set Y) (f : Y → d → ℂ)
  (β β' : Y → v996760 g e), IsPreconnected D → ContinuousOn f D → ContinuousOn β D → ContinuousOn β' D →
    (∀ u ∈ D, (f u, β u) ∈ S ∧ (f u, β' u) ∈ S) → ∀ u0 ∈ D, β u0 = β' u0 → Set.EqOn β β' D
def w976268 : Prop := ∀ (g : w207321) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 g d e))
  (Γ : Subgroup (w467740 g)), w925139 h S Γ → ∀ (c : ℂ) (R : ℝ) (f : ℂ → d → ℂ), 0 < R → AnalyticOnNhd ℂ f (ball c R) →
    (∀ u ∈ ball c R, eval (f u) h ≠ 0) → ∀ q, (f c, q) ∈ S →
      ∃ β : ℂ → v996760 g e, AnalyticOnNhd ℂ β (ball c R) ∧ β c = q ∧ ∀ u ∈ ball c R, (f u, β u) ∈ S
def w422311 : Prop := ∀ (g : w207321) (d e : Type) [Fintype d] [Fintype e] (h D : MvPolynomial d ℂ) (S : Set (w052118 g d e))
  (Γ : Subgroup (w467740 g)) (b o : d → ℂ), w925139 h S Γ → w539166 S → IsPreconnected S → (∀ o, eval o D ≠ 0 → w953472 h b o) →
  eval o D ≠ 0 → ∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (w628036 S b o Set.univ) (0, q) (0, q')
def w036620 : Prop := ∀ (g : w207321) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (w052118 g d e))
  (Γ : Subgroup (w467740 g)) (b o : d → ℂ), w925139 h S Γ → w539166 S → (w095070 h b o).Finite → (w095070 h b o).Nonempty →
  ∃ σ : ℂ × v996760 g e → ℂ → v996760 g e, let P := w095070 h b o
    let el : ℂ × v996760 g e → w901829 g := fun p => ⟨p.1, infDist p.1 P, fun t => (σ p t).1⟩
    let r : ℂ × v996760 g e → ℂ × v996760 g e → Prop := fun p q => w092135 P p.1 q.1 ∧ σ p q.1 = q.2
    (∀ p ∈ w628036 S b o Set.univ, r p p ∧ (∀ t ∈ ball p.1 (infDist p.1 P), (b + t • o, σ p t) ∈ S) ∧
      (∀ q, r p q → r q p ∧ v393366 (el p) (el q) ∧ ∀ γ ∈ Γ, r (p.1, w468274 γ p.2) (q.1, w468274 γ q.2)) ∧
      ∀ γ ∈ Γ, v393366 (el (p.1, w468274 γ p.2)) ((el p).v481252 γ)) ∧
    ∀ A p q, JoinedIn (w628036 S b o A) p q →
      Relation.ReflTransGen (fun x y => r x y ∧ x ∈ w628036 S b o A ∧ y ∈ w628036 S b o A) p q
def w764888 : Prop := ∃ C : ℕ, ∀ (g : w207321) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)) (b o : d → ℂ) (ρ Y : ℝ), w925139 h S Γ → w539166 S → (w095070 h b o).Finite →
  (w095070 h b o).Nonempty → w615345 (w095070 h b o) ρ → 1 ≤ Y → ((w095070 h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  w080832 Y S Γ → (∃ q, (b, q) ∈ S) →
  (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (w628036 S b o Set.univ) (0, q) (0, q')) →
  ∃ (a : w901829 g) (k : ℕ), a.v014755 ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧
    Submonoid.closure {γ : Γ | w175802 v393366 k a (a.v481252 γ.1)} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', w175802 v393366 k a a' ∧ a'.β a'.c = w177209 γ q.1

theorem v584265 : w312634 := by
  intro g d e _ _ h S Γ hc Y _ D f β β' hD hf hβ hβ' hm u0 hu0 h0 u hu
  have key := hD.induction₂ (fun x y => β x = β' x ↔ β y = β' y) (fun x hx => ?_)
    (fun x y z _ _ _ h1 h2 => h1.trans h2) (fun x y _ _ h1 => h1.symm) hu0 hu
  · exact key.1 h0
  by_cases hx0 : β x = β' x
  · obtain ⟨W, hW, hinj⟩ := hc.inj _ (hm x hx).1
    have h1 : ∀ᶠ y in 𝓝[D] x, (f y, β y) ∈ W := ((hf x hx).prodMk (hβ x hx)) hW
    have h2 : ∀ᶠ y in 𝓝[D] x, (f y, β' y) ∈ W := ((hf x hx).prodMk (hβ' x hx)) (by rw [hx0] at hW; exact hW)
    filter_upwards [h1, h2, self_mem_nhdsWithin] with y a1 a2 hy
    have := hinj ⟨(hm y hy).1, a1⟩ ⟨(hm y hy).2, a2⟩ rfl
    exact ⟨fun _ => congrArg Prod.snd this, fun _ => hx0⟩
  · have h1 : ∀ᶠ y in 𝓝[D] x, β y - β' y ≠ 0 :=
      ((hβ x hx).sub (hβ' x hx)).eventually_ne (sub_ne_zero.2 hx0)
    filter_upwards [h1] with y hy
    exact ⟨fun a => absurd a hx0, fun a => absurd a (sub_ne_zero.1 hy)⟩

theorem lift : w976268 := by
  intro g d e _ _ h S Γ hc c R f hR hf w713276 q hq
  have hI : ∀ u ∈ v017302, u + I ≠ 0 := by
    intro u hu h0
    have := congrArg Complex.im h0
    have hu' : 0 < u.im := hu
    simp at this
    linarith
  have hφ : ∀ u ∈ v017302, c + R * ((u - I) / (u + I)) ∈ ball c R := by
    intro u hu
    have hu' : 0 < u.im := hu
    have h1 : ‖u - I‖ < ‖u + I‖ := by
      rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
      simp [Complex.normSq_apply]
      nlinarith
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    have h2 : ‖u - I‖ / ‖u + I‖ < 1 := (div_lt_one (norm_pos_iff.2 (hI u hu))).2 h1
    nlinarith
  have w221876 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hden : ∀ t ∈ ball c R, (R : ℂ) - (t - c) ≠ 0 := by
    intro t ht h0
    rw [mem_ball, dist_eq_norm, ← sub_eq_zero.1 h0, Complex.norm_real, Real.norm_of_nonneg hR.le] at ht
    exact lt_irrefl _ ht
  have hψ : ∀ t ∈ ball c R, I * ((R + (t - c)) / (R - (t - c))) ∈ v017302 := by
    intro t ht
    have hd := hden t ht
    rw [mem_ball, dist_eq_norm] at ht
    generalize t - c = s at ht hd
    have h1 : s.re * s.re + s.im * s.im < R * R := by
      have := (sq_lt_sq₀ (norm_nonneg _) hR.le).2 ht
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      nlinarith
    show 0 < (I * ((R + s) / (R - s))).im
    have h2 : 0 < normSq (R - s) := normSq_pos.2 hd
    rw [I_mul_im, div_re, ← add_div]
    refine div_pos ?_ h2
    simp
    nlinarith
  have hinv : ∀ t ∈ ball c R, c + R * ((I * ((R + (t - c)) / (R - (t - c))) - I) /
      (I * ((R + (t - c)) / (R - (t - c))) + I)) = t := by
    intro t ht
    have hd := hden t ht
    have h2 := hI _ (hψ t ht)
    rw [← eq_sub_iff_add_eq', ← mul_div_assoc, div_eq_iff h2]
    field_simp
    ring
  have w213212 : I ∈ v017302 := by show 0 < I.im; simp
  obtain ⟨β, hβ, w814361, w236181⟩ := w684294 g d e h S Γ hc (fun u => f (c + R * ((u - I) / (u + I))))
    (fun u hu => (hf _ (hφ u hu)).comp_of_eq (f := fun u => c + R * ((u - I) / (u + I)))
      (analyticAt_const.add (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).div
        (analyticAt_id.add analyticAt_const) (hI u hu)))) rfl)
    (fun u hu => w713276 _ (hφ u hu)) I w213212 q (by simpa using hq)
  refine ⟨fun t => β (I * ((R + (t - c)) / (R - (t - c)))), fun t ht => ?_, by simpa [w221876] using w814361,
    fun t ht => ?_⟩
  · exact (hβ _ (hψ t ht)).comp_of_eq (f := fun t => I * ((R + (t - c)) / (R - (t - c))))
      (analyticAt_const.mul ((analyticAt_const.add (analyticAt_id.sub analyticAt_const)).div
        (analyticAt_const.sub (analyticAt_id.sub analyticAt_const)) (hden t ht))) rfl
  · have := w236181 _ (hψ t ht)
    simp only [hinv t ht] at this
    exact this

theorem w773406 {g : w207321} {e E : Type} [Fintype e] [NormedAddCommGroup E] [NormedSpace ℂ E] (γ : w467740 g)
    {σ : E → v996760 g e} {x : E} (hσ : AnalyticAt ℂ σ x) (hx : (σ x).1 ∈ g.X) :
    AnalyticAt ℂ (fun y => w468274 γ (σ y)) x :=
  ((w848867 γ _ hx).comp_of_eq (f := fun y => (σ y).1) (analyticAt_fst.comp hσ) rfl).prod
    (analyticAt_snd.comp hσ)

theorem w498258 {g : w207321} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (w052118 g d e)} {Γ : Subgroup (w467740 g)} (hc : w925139 h S Γ) (hH : w539166 S) {b : d → ℂ} (hb : eval b h ≠ 0) :
    ∃ r > 0, ∀ p ∈ S, p.1 ∈ ball b r → ∃ σ : (d → ℂ) → v996760 g e, AnalyticOnNhd ℂ σ (ball b r) ∧
      (∀ x ∈ ball b r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 := by
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hc.loc b hb
  refine ⟨r, hr, fun p hp hpb => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e1⟩ := h2 p hp hpb
  exact ⟨fun x => w468274 γ (σ x), fun x hx => w773406 γ ((h1 σ hσ).1 x hx) (hH _ ((h1 σ hσ).2 x hx)),
    fun x hx => hc.w050415 γ hγ _ ((h1 σ hσ).2 x hx), e1.symm⟩

theorem move : w810138.w527224.w042696 := w810138.w527224.w569626 w810138.w527224.w420312 w810138.w527224.w220342

theorem w954871 : w422311 := by
  have w454045 := w810138.w527224.w198872 w810138.w468798.w522830 w810138.w527224.w393352 w810138.w527224.w707637 move
  have w425815 := w810138.w527224.w104094
  have w261685 := w810138.w527224.w230948 w810138.w527224.w420312 w810138.w527224.w393352
  intro g d e _ _ h D S Γ b o hc hH hS hD ho q q' hq hq'
  have w321856 : w775528 h S := ⟨fun p hp => (hc.mem p hp).1, w909598 g d e h S Γ hc⟩
  have hb : eval b h ≠ 0 := w321856.1 (b, q) hq
  have hD0 : D ≠ 0 := by rintro rfl; simp at ho
  have sec : ∀ p ∈ S, ∃ r > 0, ∃ σ : (d → ℂ) → v996760 g e, ContinuousOn σ (ball p.1 r) ∧
      (∀ x ∈ ball p.1 r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 ∧ Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) ∧
      ∀ᶠ p' in 𝓝[S] p, σ p'.1 = p'.2 := by
    intro p hp
    obtain ⟨r, hr, H⟩ := w498258 hc hH (w321856.1 p hp)
    obtain ⟨σ, h1, h2, h3⟩ := H p hp (mem_ball_self hr)
    have ht : Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [ball_mem_nhds _ hr] using h2⟩
      have := (continuousAt_id.prodMk (h1 _ (mem_ball_self hr)).continuousAt).tendsto
      simpa [h3] using this
    refine ⟨r, hr, σ, h1.continuousOn, h2, h3, ht, ?_⟩
    obtain ⟨W, hW, hinj⟩ := hc.inj p hp
    have hW' : S ∩ W ∈ 𝓝[S] p := inter_mem_nhdsWithin S hW
    have h5 : Tendsto Prod.fst (𝓝[S] p) (𝓝 p.1) := continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hW', (ht.comp h5) hW'] with p' a1 a2
    exact congrArg Prod.snd (hinj a2 a1 rfl)
  let w972389 : w052118 g d e → v996760 g e → Prop := fun p w087246 =>
    ∀ᶠ p' in 𝓝[S] p, JoinedIn (w628036 S b (p'.1 - b) Set.univ) (1, p'.2) (0, w087246)
  have A1 : ∀ p ∈ S, ∃ w087246, w972389 p w087246 := by
    intro p hp
    obtain ⟨r, hr, σ, h1, h2, -, -, h5⟩ := sec p hp
    obtain ⟨w087246, w911673⟩ := w261685 d _ h S b p.1 r σ w321856 hb hr h1 h2
    refine ⟨w087246, ?_⟩
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually w911673] with p' a1 a2
    rwa [a1] at a2
  have w800264 : ∀ p ∈ S, ∀ w087246 w105579, w972389 p w087246 → w972389 p w105579 → JoinedIn (w628036 S b o Set.univ) (0, w087246) (0, w105579) := by
    intro p hp w087246 w105579 a1 a2
    obtain ⟨r, hr, σ, -, -, -, h4, -⟩ := sec p hp
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 ((w425815 d D b b 1 hD0).2 p.1) _ (h4.eventually (a1.and a2))
    exact w454045 d _ h D S b w087246 w105579 w321856 hb hD _ _ hx' ho (hx.1.symm.trans hx.2)
  have w029086 : ∀ q, (b, q) ∈ S → w972389 (b, q) q := by
    intro q hq
    obtain ⟨r, hr, σ, h1, h2, h3, -, h5⟩ := sec _ hq
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds _ hr)]
      with p' a1 a2
    have hs : ∀ t : v383305, b + ((t : ℝ) : ℂ) • (p'.1 - b) ∈ ball b r := fun t =>
      (convex_ball b r).add_smul_sub_mem (mem_ball_self hr) a2 t.2
    refine JoinedIn.symm ⟨⟨⟨fun t => (((t : ℝ) : ℂ), σ (b + ((t : ℝ) : ℂ) • (p'.1 - b))), ?_⟩, ?_, ?_⟩,
      fun t => ⟨trivial, h2 _ (hs t)⟩⟩
    · exact Continuous.prodMk (by fun_prop) (h1.comp_continuous (by fun_prop) hs)
    · simpa using h3
    · simpa using a1
  refine hS.induction₂ (fun p p' => ∀ w087246 w105579, w972389 p w087246 → w972389 p' w105579 → JoinedIn (w628036 S b o Set.univ) (0, w087246) (0, w105579))
    (fun x hx => ?_) (fun x y z _ hy _ h1 h2 w087246 w105579 a1 a2 => ?_) (fun x y _ _ h1 w087246 w105579 a1 a2 => (h1 _ _ a2 a1).symm)
    hq hq' q q' (w029086 q hq) (w029086 q' hq')
  · obtain ⟨q0, h0⟩ := A1 x hx
    filter_upwards [eventually_eventually_nhdsWithin.2 h0, self_mem_nhdsWithin] with y a0 hy w087246 w105579 a1 a2
    exact (w800264 x hx _ _ a1 h0).trans (w800264 y hy _ _ a0 a2)
  · obtain ⟨q0, h0⟩ := A1 y hy
    exact (h1 _ _ a1 h0).trans (h2 _ _ h0 a2)

theorem w593857 : w036620 := by
  intro g d e _ _ h S Γ b o hc hH hP hn
  have hnot : ∀ p ∈ w628036 S b o Set.univ, p.1 ∉ w095070 h b o := fun p hp h0 => (hc.mem _ hp.2).1 h0
  have hR : ∀ p ∈ w628036 S b o Set.univ, 0 < infDist p.1 (w095070 h b o) := fun p hp => w965933 hP hn (hnot p hp)
  have hf : Continuous fun t : ℂ => b + t • o := by fun_prop
  have ex : ∀ p ∈ w628036 S b o Set.univ, ∃ β : ℂ → v996760 g e, AnalyticOnNhd ℂ β (ball p.1 (infDist p.1 (w095070 h b o))) ∧
      β p.1 = p.2 ∧ ∀ u ∈ ball p.1 (infDist p.1 (w095070 h b o)), (b + u • o, β u) ∈ S := fun p hp =>
    lift g d e h S Γ hc p.1 _ (fun t => b + t • o) (hR p hp)
      (fun t _ => analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      (fun u hu h0 => ball_infDist_subset_compl hu h0) p.2 hp.2
  choose! σ h1 h2 h3 using ex
  refine ⟨σ, ?_⟩
  intro P el r
  have w039537 : ∀ p ∈ w628036 S b o Set.univ, ∀ q, r p q → q ∈ w628036 S b o Set.univ := fun p hp q hr =>
    ⟨trivial, hr.2 ▸ h3 p hp _ (hr.1.v903242 hP hn)⟩
  have agree : ∀ p ∈ w628036 S b o Set.univ, ∀ q, r p q →
      Set.EqOn (σ p) (σ q) (ball p.1 (infDist p.1 P) ∩ ball q.1 (infDist q.1 P)) := fun p hp q hr =>
    have hq := w039537 p hp q hr
    v584265 g d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      hf.continuousOn ((h1 p hp).continuousOn.mono Set.inter_subset_left)
      ((h1 q hq).continuousOn.mono Set.inter_subset_right) (fun u hu => ⟨h3 p hp u hu.1, h3 q hq u hu.2⟩) q.1
      ⟨hr.1.v903242 hP hn, mem_ball_self (hR q hq)⟩ (hr.2.trans (h2 q hq).symm)
  have w419095 : ∀ p ∈ w628036 S b o Set.univ, ∀ q, r p q → r q p := fun p hp q hr =>
    ⟨hr.1.symm _ _, (agree p hp q hr ⟨mem_ball_self (hR p hp), (hr.1.symm _ _).v903242 hP hn⟩).symm.trans (h2 p hp)⟩
  have st : ∀ p ∈ w628036 S b o Set.univ, ∀ γ ∈ Γ, (p.1, w468274 γ p.2) ∈ w628036 S b o Set.univ := fun p hp γ hγ =>
    ⟨trivial, hc.w050415 γ hγ _ hp.2⟩
  have w464246 : ∀ p ∈ w628036 S b o Set.univ, ∀ γ : w467740 g,
      AnalyticOnNhd ℂ (fun t => w468274 γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ t ht =>
    w773406 γ (h1 p hp t ht) (hH _ (h3 p hp t ht))
  have inv : ∀ p ∈ w628036 S b o Set.univ, ∀ γ ∈ Γ,
      Set.EqOn (σ (p.1, w468274 γ p.2)) (fun t => w468274 γ (σ p t)) (ball p.1 (infDist p.1 P)) := fun p hp γ hγ =>
    v584265 g d e h S Γ hc ℂ _ (fun t => b + t • o) _ _ (convex_ball _ _).isPreconnected hf.continuousOn
      (h1 _ (st p hp γ hγ)).continuousOn (w464246 p hp γ).continuousOn
      (fun u hu => ⟨h3 _ (st p hp γ hγ) u hu, hc.w050415 γ hγ _ (h3 p hp u hu)⟩) p.1 (mem_ball_self (hR p hp))
      ((h2 _ (st p hp γ hγ)).trans (congrArg (w468274 γ) (h2 p hp).symm))
  have ok : ∀ p ∈ w628036 S b o Set.univ, (el p).v014755 := fun p hp =>
    ⟨hR p hp, fun t ht => analyticAt_fst.comp (h1 p hp t ht), fun t ht => hH _ (h3 p hp t ht)⟩
  refine ⟨fun p hp => ⟨⟨w674956 hP hn (hnot p hp) ?_, h2 p hp⟩, h3 p hp, fun q hr => ⟨w419095 p hp q hr,
    ⟨ok p hp, ok q (w039537 p hp q hr), hr.1.2.2, ?_, fun t ht => congrArg Prod.fst (agree p hp q hr ht)⟩,
    fun γ hγ => ⟨hr.1, (inv p hp γ hγ (hr.1.v903242 hP hn)).trans (congrArg (w468274 γ) hr.2)⟩⟩,
    fun γ hγ => ⟨ok _ (st p hp γ hγ), ⟨hR p hp, fun t ht => analyticAt_fst.comp (w464246 p hp γ t ht),
      fun t ht => hH _ (hc.w050415 γ hγ _ (h3 p hp t ht))⟩, ?_, ?_,
      fun t ht => congrArg Prod.fst (inv p hp γ hγ ht.1)⟩⟩, ?_⟩
  · rw [sub_self, norm_zero]; exact div_nonneg infDist_nonneg (by norm_num)
  · have := (lipschitz_infDist_pt P).dist_le_mul p.1 q.1
    rwa [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at this
  · show ‖p.1 - p.1‖ ≤ min (infDist p.1 P) (infDist p.1 P) / 10
    rw [sub_self, norm_zero, min_self]; exact div_nonneg infDist_nonneg (by norm_num)
  · show |infDist p.1 P - infDist p.1 P| ≤ ‖p.1 - p.1‖
    simp
  rintro A p q ⟨c, w672386⟩
  have hu : ∀ t, c t ∈ w628036 S b o Set.univ := fun t => ⟨trivial, (w672386 t).2⟩
  have := PreconnectedSpace.induction₂' (fun s t : v383305 =>
    Relation.ReflTransGen (fun x y => r x y ∧ x ∈ w628036 S b o A ∧ y ∈ w628036 S b o A) (c s) (c t)) (fun s => ?_)
    ⟨fun _ _ _ a1 a2 => a1.trans a2⟩ 0 1
  · rwa [c.source, c.target] at this
  have c1 : Continuous fun t => (c t).1 := by fun_prop
  have a1 : ∀ᶠ t in 𝓝 s, ‖(c s).1 - (c t).1‖ < infDist (c s).1 P / 11 :=
    (continuous_const.sub c1).norm.continuousAt.eventually_lt continuousAt_const
      (by rw [Pi.sub_apply, sub_self, norm_zero]; exact div_pos (hR _ (hu s)) (by norm_num))
  obtain ⟨W, hW, hinj⟩ := hc.inj _ (hu s).2
  have c2 : Continuous fun t => (b + (c t).1 • o, (c t).2) := by fun_prop
  have w915672 : ContinuousAt (fun t => (b + (c t).1 • o, σ (c s) (c t).1)) s :=
    (hf.comp c1).continuousAt.prodMk
      (ContinuousAt.comp (f := fun t => (c t).1) (h1 _ (hu s) _ (mem_ball_self (hR _ (hu s)))).continuousAt
        c1.continuousAt)
  have a2 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, (c t).2) ∈ W := c2.continuousAt.eventually_mem hW
  have a3 : ∀ᶠ t in 𝓝 s, (b + (c t).1 • o, σ (c s) (c t).1) ∈ W :=
    w915672.eventually_mem (by rw [h2 _ (hu s)]; exact hW)
  filter_upwards [a1, a2, a3] with t w747348 w583709 w462446
  have w825371 := w674956 hP hn (hnot _ (hu s)) w747348.le
  have hr : r (c s) (c t) :=
    ⟨w825371, congrArg Prod.snd (hinj ⟨h3 _ (hu s) _ (w825371.v903242 hP hn), w462446⟩ ⟨(hu t).2, w583709⟩ rfl)⟩
  exact ⟨.single ⟨hr, w672386 s, w672386 t⟩, .single ⟨w419095 _ (hu s) _ hr, w672386 t, w672386 s⟩⟩

theorem w921153 {g : w207321} {e : Type} {q : v996760 g e} : w468274 1 q = q := by
  rw [w468274, w463849]
theorem w749674 {g : w207321} {e : Type} {q : v996760 g e} (hq : q.1 ∈ g.X) (γ δ : w467740 g) :
    w468274 (γ * δ) q = w468274 γ (w468274 δ q) := by
  rw [w468274, w468274, w468274, w230189 γ δ hq]

@[reducible] def w309913 {g : w207321} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (w052118 g d e)} {Γ : Subgroup (w467740 g)} (hc : w925139 h S Γ) (hH : w539166 S) (b o : d → ℂ) :
    MulAction Γ (w628036 S b o Set.univ) where
  smul γ x := ⟨(x.1.1, w468274 γ.1 x.1.2), trivial, hc.w050415 γ.1 γ.2 _ x.2.2⟩
  one_smul x := Subtype.ext (show (x.1.1, w468274 1 x.1.2) = x.1 by rw [w921153])
  mul_smul γ δ x := Subtype.ext (show (x.1.1, w468274 (γ.1 * δ.1) x.1.2) = (x.1.1, w468274 γ.1 (w468274 δ.1 x.1.2)) by
    rw [w749674 (q := x.1.2) (hH _ x.2.2)])

theorem v576431 : w764888 := by
  classical
  obtain ⟨C, two⟩ := w810138.w527224.w723569 w810138.w527224.w832387 w810138.w527224.w644581
  have w942729 := w810138.w527224.w905717 w810138.w527224.w832387
  refine ⟨6 * C + 10, fun g d e _ _ h S Γ b o ρ Y hc hH hP hn hsep hY w981415 hρ w168412 ⟨q₀, hq₀⟩ hj => ?_⟩
  have w321856 : w775528 h S := ⟨fun p hp => (hc.mem p hp).1, w909598 g d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := w593857 g d e h S Γ b o hc hH hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ w628036 S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [w628036]
  let act := w309913 hc hH b o
  let el : w628036 S b o Set.univ → w901829 g := fun p => ⟨p.1.1, infDist p.1.1 (w095070 h b o), fun t => (σ p.1 t).1⟩
  let r : w628036 S b o Set.univ → w628036 S b o Set.univ → Prop := fun p q =>
    w092135 (w095070 h b o) p.1.1 q.1.1 ∧ σ p.1 q.1.1 = q.1.2
  have lift : ∀ (k : ℕ) (x : w628036 S b o Set.univ) s, w175802 (w092135 (w095070 h b o)) k x.1.1 s →
      ∃ y : w628036 S b o Set.univ, y.1.1 = s ∧ w175802 r k x y := by
    intro k x
    induction k with
    | zero => exact fun s hs => ⟨x, w575020.1 hs, w575020.2 rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨s', a1, a2⟩ := w879376.1 hs
      obtain ⟨y, rfl, a3⟩ := ih s' a1
      exact ⟨⟨(s, σ y.1 s), trivial, (H1 _ y.2).2.1 s (a2.v903242 hP hn)⟩, rfl, w879376.2 ⟨y, a3, a2, rfl⟩⟩
  obtain ⟨T₀, w857782, -, w828013⟩ := w168412 b
  obtain ⟨T, hT, hT'⟩ : ∃ T : Finset (w628036 S b o Set.univ), (T.card : ℝ) ≤ Y ∧
      ∀ x : w628036 S b o Set.univ, x.1.1 = 0 → x.1.2 ∈ T₀ → x ∈ T := by
    refine ⟨(T₀.image fun q => ((0 : ℂ), q)).subtype _, le_trans (Nat.cast_le.2 ?_) w857782, fun x a1 a2 =>
      Finset.mem_subtype.2 (Finset.mem_image.2 ⟨_, a2, Prod.ext a1.symm rfl⟩)⟩
    rw [Finset.card_subtype]
    exact (Finset.card_filter_le _ _).trans Finset.card_image_le
  obtain ⟨k₀, hk₀, hk₁⟩ : ∃ k₀ : ℕ, C * Y ^ 2 ≤ k₀ ∧ k₀ ≤ C * Y ^ 2 + 1 :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  let f₀ : w628036 S b o Set.univ := ⟨(0, q₀), (fib _).2 hq₀⟩
  have key := w942729 Γ (w628036 S b o Set.univ) r {x | x.1.1 = 0} {x | x.1.1 ∈ w717044 (w095070 h b o) ρ} T k₀ f₀
    (fun x => (H1 _ x.2).1) (fun x y a => ((H1 _ x.2).2.2.1 _ a).1)
    (fun γ x y a => ((H1 _ x.2).2.2.1 _ a).2.2 γ.1 γ.2) (fun γ f hf => hf)
    (fun x hx => lift _ x 0 (two _ ρ Y _ _ hP hn hsep hY w981415 hρ hx hk₀)) ?_ ?_ rfl
  rotate_left
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0) ⟨⟨t', q'⟩, hq'⟩ (rfl : t' = 0)
    have a1 := H2 _ _ _ (move d _ h S b o o ρ q q' w321856 hP hsep (fun s _ t ht h0 => ?_)
      (hj q q' ((fib _).1 hq) ((fib _).1 hq')))
    · generalize ((0 : ℂ), q') = y at a1 hq'
      induction a1 with
      | refl => exact .refl
      | tail _ a2 ih => exact (ih ⟨trivial, a2.2.1.2⟩).tail ⟨a2.1, a2.2.1.1, a2.2.2.1⟩
    · rw [← add_smul, sub_add_cancel, one_smul] at h0
      have := ht.2 t h0
      rw [sub_self, norm_zero] at this
      linarith [hsep.1]
  · rintro ⟨⟨t, q⟩, hq⟩ (rfl : t = 0)
    obtain ⟨γ, hγ, a⟩ := w828013 q ((fib _).1 hq)
    exact ⟨⟨γ, hγ⟩, hT' _ rfl a⟩
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 ≤ (6 * C + 10) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨w979360, G2⟩ := key
  have adj : ∀ x y, r x y → v393366 (el x) (el y) := fun x y a => ((H1 _ x.2).2.2.1 _ a).2.1
  have last : ∀ k (γ : Γ) x, w175802 r k f₀ (γ • x) → w175802 v393366 (k + 1) (el f₀) ((el x).v481252 γ.1) :=
    fun k γ x a => w879376.2 ⟨_, a.map el adj, (H1 _ x.2).2.2.2 γ.1 γ.2⟩
  refine ⟨el f₀, K + 1, (adj _ _ (H1 _ f₀.2).1).1, rfl, ?_, ?_,
    fun t ht => ⟨_, (H1 _ f₀.2).2.1 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; exact hK
  · exact eq_top_iff.2 (w979360.symm.le.trans (Submonoid.closure_mono fun γ hγ => last _ γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ.1, γ.2, _, last _ γ _ a, congrArg (fun x : v996760 g e => w177209 γ.1 x.1) (H1 _ ((fib _).2 hq)).1.2⟩

theorem w590905 : w813854 := v576431.imp fun _ H g d e _ _ h Δ S Γ b o ρ Y hc hS h1 h2 a1 a2 a3 w560602 w531508 w142267 a7 w955566 =>
  H g d e h S Γ b o ρ Y hc (w055503 hc) a1 a2 a3 w560602 w531508 w142267 a7 w955566 (w954871 g d e h Δ S Γ b o hc (w055503 hc) hS h1 h2)

variable {g : w207321}
theorem w559825 {e : Type} (γ δ : w467740 g) (q : v996760 g e) (hq : q.1 ∈ g.X) : w468274 (γ * δ) q = w468274 γ (w468274 δ q) := w749674 hq γ δ
theorem w408542 {e : Type} (γ : w467740 g) (q : v996760 g e) (hq : q.1 ∈ g.X) : w468274 γ⁻¹ (w468274 γ q) = q := by
  rw [← w559825 _ _ _ hq, inv_mul_cancel, w921153]
theorem w768494 {e : Type} [Fintype e] {β : ℂ → v996760 g e} {D : Set ℂ} (h : AnalyticOnNhd ℂ β D) :
    AnalyticOnNhd ℂ (fun u => (β u).1) D := fun u hu => analyticAt_fst.comp (h u hu)

theorem w059037 : w459012 := by
  classical
  intro g d e _ _ h S Γ X r y hS hO w713276
  have hH := w055503 hS
  have hact : ∀ β, v782116 S r y β → ∀ γ ∈ Γ, v782116 S r y fun u => w468274 γ (β u) := fun β hβ γ hγ =>
    ⟨((w848867 γ).comp (w768494 hβ.1) fun u hu => hH _ (hβ.2 u hu)).prod
      fun u hu => analyticAt_snd.comp (hβ.1 u hu), fun u hu => hS.w050415 γ hγ _ (hβ.2 u hu)⟩
  have heq : ∀ β β', v782116 S r y β → v782116 S r y β' → ∀ u ∈ v017302, β u = β' u → Set.EqOn β β' v017302 :=
    fun β β' h1 h2 => v584265 g _ e h S Γ hS ℂ v017302 (w617739 r y) β β' (convex_halfSpace_im_gt 0).isPreconnected
      (w656145 r y v017302).continuousOn h1.1.continuousOn h2.1.continuousOn fun u hu => ⟨h1.2 u hu, h2.2 u hu⟩
  refine ⟨fun u hu q hq => ?_, fun β hβ => ⟨fun β' hβ' γ hγ e0 => heq _ _ hβ' (hact β hβ γ hγ) I w056380 e0, ?_⟩⟩
  · obtain ⟨β, h1, h2, h3⟩ := w684294 g _ e h S Γ hS _ (w656145 r y v017302) w713276 u hu q hq
    exact ⟨β, ⟨h1, h3⟩, h2⟩
  obtain ⟨T, hT, -, w264725⟩ := hO (w617739 r y I)
  have h1 : ∀ j : ℕ, ∃ γ ∈ Γ, w468274 γ (β (I + j)) ∈ T := fun j =>
    w264725 _ (by rw [← w009159 r y I j]; exact hβ.2 _ (w645110 _ w056380 j))
  choose γ hγ hm using h1
  have key : ∀ j m : ℕ, w468274 (γ j) (β (I + j)) = w468274 (γ (j + m)) (β (I + (j + m : ℕ))) →
      ∀ u ∈ v017302, β (u + m) = w468274 ((γ (j + m))⁻¹ * γ j) (β u) := by
    intro j m e0
    refine heq (fun u => β (u + m)) _ ⟨hβ.1.comp (analyticOnNhd_id.add analyticOnNhd_const) fun u hu => w645110 u hu m,
      fun u hu => by rw [← w009159 r y u m]; exact hβ.2 _ (w645110 u hu m)⟩
      (hact β hβ _ (Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _))) (I + j) (w645110 _ w056380 j) ?_
    rw [w559825 _ _ _ (hH _ (hβ.2 _ (w645110 _ w056380 j))), e0, w408542 _ _ (hH _ (hβ.2 _ (w645110 _ w056380 _))),
      Nat.cast_add, add_assoc]
  have fin : ∀ j k : ℕ, j < k → k < T.card + 1 → w468274 (γ j) (β (I + j)) = w468274 (γ k) (β (I + k)) →
      ∃ m : ℕ, ∃ T ∈ Γ, 0 < m ∧ (m : ℝ) ≤ X ∧ ∀ u ∈ v017302, β (u + m) = w468274 T (β u) := by
    intro j k hjk hk e0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk.le
    exact ⟨m, _, Γ.mul_mem (Γ.inv_mem (hγ _)) (hγ _), by omega,
      le_trans (Nat.cast_le.2 (by omega)) hT, key j m e0⟩
  obtain ⟨j, hj, k, hk, hjk, e0⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (T.card + 1)) (t := T) (by simp) (f := fun j : ℕ => w468274 (γ j) (β (I + j))) fun j _ => hm j
  rcases lt_or_gt_of_ne hjk with h1 | h1
  · exact fin j k h1 (Finset.mem_range.1 hk) e0
  · exact fin k j h1 (Finset.mem_range.1 hj) e0.symm

end w581521.w399875.w497977
