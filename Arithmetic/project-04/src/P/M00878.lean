import P.M17190
import P.M30795
import P.M06550
import P.M47944

noncomputable section

open Set Filter Topology

namespace w439130.w705092.v262492
open w772194 (v506607 w142498)
open w438592.w107924.w248325 w438592.w107924.w733802 w438592.w107924.w004299

private theorem w166840.w850661 (hS : w742713) {X : Type} [TopologicalSpace X] {n : ℕ} (U : w166840 X n)
    (hU : U.w169128) (w976298 : IsOpen U.Ω) {x : X} (hx : x ∈ U.Ω) {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x := by
  obtain ⟨hpc, -, w800729, w000881, -⟩ := hS n X U hU
  have hΔ : MvPolynomial.eval (U.p x) U.Δ ≠ 0 := hU.2.1 x hx
  have hopen : IsOpen {ζ : w772194.v506607 n | MvPolynomial.eval ζ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const
  obtain ⟨r, hr, w877478⟩ := Metric.isOpen_iff.mp hopen (U.p x) hΔ
  obtain ⟨σ, hσ, hbij⟩ := w800729 (Metric.ball (U.p x) r) Metric.isOpen_ball (convex_ball _ r) fun ζ hζ => w877478 hζ
  obtain ⟨i, -, hi⟩ := (hbij (U.p x) (Metric.mem_ball_self hr)).surjOn (show x ∈ U.v288850 (U.p x) from ⟨hx, rfl⟩)
  replace hi : σ i (U.p x) = x := hi
  have w617200 : ContinuousAt (σ i) (U.p x) :=
    (hσ i).2.1.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hN' : σ i ⁻¹' N ∈ 𝓝 (U.p x) := w617200.preimage_mem_nhds (by rwa [hi])
  obtain ⟨s, hs, hsN⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hN' (Metric.ball_mem_nhds (U.p x) hr))
  have hsr : Metric.ball (U.p x) s ⊆ Metric.ball (U.p x) r := fun ζ hζ => (hsN hζ).2
  have w619246 : U.w166675 (Metric.ball (U.p x) s) (σ i) :=
    ⟨Metric.isOpen_ball, (hσ i).2.1.mono hsr, fun ζ hζ => (hσ i).2.2 ζ (hsr hζ)⟩
  refine ⟨σ i '' Metric.ball (U.p x) s, ?_, (convex_ball _ s).isPreconnected.image _ w619246.2.1, ?_⟩
  · rintro _ ⟨ζ, hζ, rfl⟩
    exact (hsN hζ).1
  · have h1 := w000881 _ _ w619246 (U.p x) (Metric.mem_ball_self hs)
    rw [hi, nhdsWithin_eq_nhds.mpr (w976298.mem_nhds hx)] at h1
    have h2 : ∀ᶠ x' in 𝓝 x, U.p x' ∈ Metric.ball (U.p x) s :=
      (hpc.continuousAt (w976298.mem_nhds hx)).eventually (Metric.ball_mem_nhds _ hs)
    filter_upwards [h1, h2] with x' w860464 h2'
    exact ⟨U.p x', h2', w860464⟩

theorem w255377 : w001948 := by
  intro hL hC n d m X _ U y hU w976298 hy hm
  obtain ⟨w217862, hconn⟩ := hU
  set E := w049187 (d + 2) m hm with w730890
  obtain ⟨-, -, -, -, hE, -⟩ := hC n d X U y w217862 hy
  obtain ⟨w131366, w858714⟩ := hE E
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  obtain ⟨z₀, hz₀⟩ : ((E.proj y) ⁻¹' {x₀}).Nonempty := by
    rw [← Set.encard_pos, w858714.2 x₀ hx₀]
    exact_mod_cast E.deg_pos
  have w983301 : E.proj y z₀ ∈ U.Ω := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz₀
    rw [hz₀]; exact hx₀
  obtain ⟨e, he, hcov, hcard⟩ := w149090 (E.proj y) U.Ω E.deg w976298 hconn
    (fun x hx N hN => w166840.w850661 hL.w793227 U w217862 w976298 hx hN) w858714.1 w858714.2 z₀
    w983301
  set C := connectedComponentIn (E.proj y ⁻¹' U.Ω) z₀ with w517777
  set π : C → X := E.proj y ∘ Subtype.val with w340954
  have w684597 : Continuous π := w131366.comp continuous_subtype_val
  have w146159 : U.v372544 π e := ⟨hcov, hcard⟩
  have hsub : ∀ w : C, π w ∈ U.Ω := fun w => (connectedComponentIn_subset (E.proj y ⁻¹' U.Ω) z₀ w.2 : _)
  have hyi : ∀ i, U.w750543 fun x => y x i := fun i => (hy.2.2 i).1
  refine ⟨C, inferInstance, π, e, he, w146159, w684597, ⟨(hL.cover n X C U π e w217862 w146159).1, ?_⟩, ?_, ?_⟩
  · have : (U.pull π).Ω = Set.univ := Set.eq_univ_of_forall hsub
    rw [this]
    have : ConnectedSpace C := isConnected_iff_connectedSpace.mp
      (isConnected_connectedComponentIn_iff.mpr w983301)
    exact isConnected_univ
  · refine ⟨E, fun w => w.1.1.2, by fun_prop, fun w => w.1.2.symm, fun w w' hw => ?_⟩
    exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Prod.fst hw) (congrArg Prod.snd hw)))
  · intro i j hij
    have w432456 : ∀ w : C, (w.1.1.2 : v352400 (d + 2) m).1.2 ⟨(i, j), hij⟩ ^ m = y (π w) i - y (π w) j := by
      intro w
      have h1 := (w.1.1.2 : v352400 (d + 2) m).2 ⟨(i, j), hij⟩
      have h2 : y w.1.1.1 = E.q w.1.1.2 := w.1.2
      rw [h1]
      exact congrArg₂ (· - ·) (congrFun h2 i).symm (congrFun h2 j).symm
    have hrc : Continuous fun w : C => (w.1.1.2 : v352400 (d + 2) m).1.2 ⟨(i, j), hij⟩ :=
      (continuous_apply _).comp (continuous_snd.comp (continuous_subtype_val.comp
        (continuous_snd.comp ((continuous_subtype_val : Continuous (Subtype.val : E.Over y → X × E.E)).comp
          continuous_subtype_val))))
    have w713276 : ∀ x, y x i - y x j ≠ 0 := fun x h => hij ((hy.2.1 x).1 (sub_eq_zero.mp h))
    refine ⟨fun w => (w.1.1.2 : v352400 (d + 2) m).1.2 ⟨(i, j), hij⟩, ⟨?_, ?_⟩, fun w _ => w432456 w⟩
    · intro O σ hσ
      have hs : U.w166675 O (π ∘ σ) := ⟨hσ.1, w684597.comp_continuousOn hσ.2.1, fun ξ hξ => hσ.2.2 ξ hξ⟩
      exact w936558 hm hσ.1 (hrc.comp_continuousOn hσ.2.1)
        ((hyi i O _ hs).sub (hyi j O _ hs)) (fun ξ _ => w432456 (σ ξ)) (fun ξ _ => w713276 _)
    · obtain ⟨w724196, w633072, heq, -⟩ := hL.w998366 n X U w217862
      have hneg : U.w418478 fun _ => -1 := by simpa using w724196 (MvPolynomial.C (-1))
      have hg : U.w418478 fun x => y x i - y x j :=
        heq _ _ (w633072 _ _ (hy.2.2 i) (w633072 _ _ hneg (hy.2.2 j)).2).1 (fun x _ => by
          simp only [Pi.add_apply, Pi.mul_apply]; ring)
      obtain ⟨b, K', hK'⟩ := (w724196 U.Δ).2
      obtain ⟨a, K, hK⟩ := hg.2
      refine ⟨a, max 1 K' ^ a + K, fun w hw => ?_⟩
      have hw' : π w ∈ U.Ω := hw
      change ‖MvPolynomial.eval (U.p (π w)) U.Δ‖ ^ a * ‖_‖ ≤ _ * (1 + w142498 (U.p (π w))) ^ (a * (U.Δ.totalDegree + 1))
      set t := ‖MvPolynomial.eval (U.p (π w)) U.Δ‖ with ht
      set P := 1 + w142498 (U.p (π w)) with hP
      set D := U.Δ.totalDegree
      have hP1 : 1 ≤ P := by
        have : 0 ≤ w142498 (U.p (π w)) := Finset.sum_nonneg fun _ _ => by positivity
        linarith
      have w146387 : 1 ≤ P ^ (D + 1) := one_le_pow₀ hP1
      have w846707 : 0 ≤ t := norm_nonneg _
      have w802162 : t ^ b * t ≤ K' * P ^ (b * (D + 1)) := hK' _ hw'
      have w351318 : t ≤ max 1 K' * P ^ (D + 1) := by
        rcases le_or_gt t (P ^ (D + 1)) with h | h
        · exact h.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
        · have hQb : P ^ (b * (D + 1)) ≤ t ^ b := by
            rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) h.le b
          have w603503 : 0 < t ^ b := pow_pos (lt_of_le_of_lt (by positivity) h) b
          have w382530 : 0 ≤ K' := by
            by_contra w444464
            replace w444464 := not_le.mp w444464
            have : K' * P ^ (b * (D + 1)) < 0 := mul_neg_of_neg_of_pos w444464 (by positivity)
            nlinarith [mul_nonneg w603503.le w846707]
          have : t ≤ K' := by
            by_contra hlt
            replace hlt := not_le.mp hlt
            have := mul_lt_mul_of_pos_left hlt w603503
            nlinarith [mul_le_mul_of_nonneg_left hQb w382530]
          exact this.trans ((le_max_right 1 K').trans (le_mul_of_one_le_right (by positivity) w146387))
      have hr : ‖(w.1.1.2 : v352400 (d + 2) m).1.2 ⟨(i, j), hij⟩‖ ≤ 1 + ‖y (π w) i - y (π w) j‖ := by
        rcases le_or_gt ‖(w.1.1.2 : v352400 (d + 2) m).1.2 ⟨(i, j), hij⟩‖ 1 with h | h
        · linarith [norm_nonneg (y (π w) i - y (π w) j)]
        · have := le_self_pow₀ h.le hm.ne'
          rw [← norm_pow, w432456 w] at this
          linarith
      have w731111 : t ^ a * ‖y (π w) i - y (π w) j‖ ≤ K * P ^ (a * (D + 1)) := hK _ hw'
      have w630299 : t ^ a ≤ max 1 K' ^ a * P ^ (a * (D + 1)) := by
        rw [mul_comm a, pow_mul, ← mul_pow]; exact pow_le_pow_left₀ w846707 w351318 a
      calc t ^ a * ‖(w.1.1.2 : v352400 (d + 2) m).1.2 ⟨(i, j), hij⟩‖
          ≤ t ^ a * (1 + ‖y (π w) i - y (π w) j‖) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = t ^ a + t ^ a * ‖y (π w) i - y (π w) j‖ := by ring
        _ ≤ max 1 K' ^ a * P ^ (a * (D + 1)) + K * P ^ (a * (D + 1)) := add_le_add w630299 w731111
        _ = (max 1 K' ^ a + K) * P ^ (a * (D + 1)) := by ring

end w439130.w705092.v262492
