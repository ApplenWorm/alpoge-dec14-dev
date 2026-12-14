import P.M91589

noncomputable section

open Metric Set Topology

namespace w439130.w705092.v746865
open w772194 (v506607 w142498)

section Points
variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ]

private def w745701 {A R : Subalgebra k K} (h : A ≤ R) (φ : w703009 R) : w703009 A :=
  (show R →ₐ[k] ℂ from φ).comp (Subalgebra.inclusion h)

private lemma w134695 {A R : Subalgebra k K} (h : A ≤ R) (φ : w703009 R) {s : K} (hs : s ∈ A) :
    (w745701 h φ).val s = φ.val s := by
  simp only [w703009.val, dite_eq_left hs, dite_eq_left (h hs)]
  rfl

private lemma w084335 {R : Subalgebra k K} (φ : w703009 R) {s t : K} (hs : s ∈ R) (ht : t ∈ R) :
    φ.val (s * t) = φ.val s * φ.val t := by
  simp only [w703009.val, dite_eq_left hs, dite_eq_left ht, dite_eq_left (R.mul_mem hs ht)]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨s, hs⟩ ⟨t, ht⟩

private lemma v511997 {R : Subalgebra k K} (φ : w703009 R) : φ.val (1 : K) = 1 := by
  simp only [w703009.val, dite_eq_left R.one_mem]
  exact map_one (show R →ₐ[k] ℂ from φ)

end Points

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {n d c : ℕ} {y : Fin (d + 2) → K}

private lemma w902269 (connected : w884547) (space : w348891) (inverse : w299670)
    (finite : w023189) (extend : w839961) (projection : v717034) (A : v420879 k y n)
    (R : Subalgebra k K) (U : w166840 (w703009 R) n) (w500734 : A.w650763 c) (w117456 : A.w077896 R)
    (w207695 : w126579 U A.v932159 A.D) (b : Fin A.N) (B : ℝ) :
    ∃ (V : w166840 (w703009 R) n) (N : ℕ) (T : Fin N → v930162 (w703009 R) n), (∀ γ, (T γ).V = V) ∧
      (∀ γ, (∃ ζ ∈ (T γ).v202846, (T γ).ι ζ ∈ U.Ω) → (T γ).w892331 U ∧ A.w374000 b (T γ)) ∧
      (∃ γ, ∃ ζ ∈ (T γ).v202846, (T γ).ι ζ ∈ U.Ω) ∧
      (∀ x ∈ V.Ω, MvPolynomial.eval (V.p x) V.Δ ≠ 0) ∧
      ∀ x ∈ U.Ω, x ∈ V.Ω → (∀ i, ‖x.val (A.w i / A.σ b)‖ ≤ B) →
        ∃ γ, V.p x ∈ ball (T γ).c (T γ).r ∧ (T γ).ι (V.p x) = x := by
  have w180920 : A.ring b ≤ R := Algebra.adjoin_le (by
    rintro _ ⟨i, rfl⟩
    show A.w i / A.σ b ∈ R
    rw [div_eq_mul_inv]
    exact R.mul_mem (w117456.1 i) (w117456.2.2 b).1)
  have : IsFractionRing (A.ring b) K := (w500734.2 b).2.2.1
  have hFG : (A.ring b).FG := Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩
  have w802162 : IsTranscendenceBasis k (A.z b) := (w500734.2 b).2.1
  have w338755 : ∀ i, A.z b i ∈ A.ring b := fun i => ((A.w667821 b).2.mem i).1
  have hloc := inverse k K n (d + 2) y (A.ring b) (A.z b) (A.a b) hFG (A.w667821 b) w802162
  have : Nonempty (w703009 R) := ⟨w207695.w023062.2.nonempty.some⟩
  obtain ⟨H, e, hH, w682459, he⟩ := extend k K n (A.ring b) R (A.z b) w180920 w207695.fg w338755 w802162
  obtain ⟨V, J, hch, w691811, w674590, w534393⟩ := (projection k K n R U A.v932159 (A.z b) A.D w207695
    (fun i => w180920 (w338755 i)) (w500734.2 b).1 (w117456.2.2 b).2.2.1).2 H hH
  obtain ⟨x₀, hx₀⟩ := hch.2.1
  obtain ⟨w246726, -⟩ := space k K (Fin A.M) (A.ring b) (fun i => A.w i / A.σ b) rfl
  set w652736 := w745701 w180920 x₀
  set Q : Set (w703009 (A.ring b)) :=
    w703009.v821038 (fun i => A.w i / A.σ b) ⁻¹' univ.pi (fun _ => closedBall 0 B) ∪ {w652736} with w880091
  have hQ : IsCompact Q :=
    (w246726.isCompact_preimage (isCompact_univ_pi fun _ => isCompact_closedBall 0 B)).union isCompact_singleton
  obtain ⟨M, cc, r, Φ, hΦ, w651955⟩ := finite n _ (w703009.v821038 (A.z b)) Q hloc hQ
  have w264864 : ∀ φ ∈ V.Ω, φ ∈ U.Ω ∧ MvPolynomial.eval (φ.v821038 (A.z b)) V.Δ ≠ 0 := fun φ hφ => by
    rw [w691811] at hφ
    exact hφ
  have w855606 : ∀ ψ : w703009 (A.ring b), MvPolynomial.eval (ψ.v821038 (A.z b)) H ≠ 0 →
      ∀ s ∈ A.ring b, (e ψ).val s = ψ.val s := fun ψ h => (he ψ h (e ψ)).1 rfl
  have w619250 : ∀ ψ : w703009 (A.ring b), MvPolynomial.eval (ψ.v821038 (A.z b)) H ≠ 0 →
      (e ψ).v821038 (A.z b) = ψ.v821038 (A.z b) := fun ψ h => funext fun i => w855606 ψ h _ (w338755 i)
  have hres : ∀ φ : w703009 R, (w745701 w180920 φ).v821038 (A.z b) = φ.v821038 (A.z b) := fun φ =>
    funext fun i => w134695 w180920 φ (w338755 i)
  have huniq : ∀ φ ∈ V.Ω, e (w745701 w180920 φ) = φ := by
    intro φ hφ
    have h : MvPolynomial.eval ((w745701 w180920 φ).v821038 (A.z b)) H ≠ 0 := by
      rw [hres]
      exact w674590 _ (w264864 φ hφ).2
    exact ((he _ h φ).2 fun s hs => (w134695 w180920 φ hs).symm).symm
  let T : Fin M → v930162 (w703009 R) n := fun γ => ⟨V, J, cc γ, r γ, e ∘ Φ γ⟩
  have w457531 : ∀ γ, ∀ ζ ∈ (T γ).v202846, (Φ γ ζ).v821038 (A.z b) = ζ := fun γ ζ hζ =>
    (hΦ γ).2.2 ζ (ball_subset_closedBall hζ.1)
  have w613071 : ∀ γ, ∀ ζ ∈ (T γ).v202846, MvPolynomial.eval ((Φ γ ζ).v821038 (A.z b)) H ≠ 0 := fun γ ζ hζ => by
    rw [w457531 γ ζ hζ]
    exact w674590 ζ hζ.2
  have w813698 : ∀ γ, ∀ ζ ∈ (T γ).v202846, ((T γ).ι ζ).v821038 (A.z b) = ζ := fun γ ζ hζ => by
    show (e (Φ γ ζ)).v821038 (A.z b) = ζ
    rw [w619250 _ (w613071 γ ζ hζ), w457531 γ ζ hζ]
  have hcont : ∀ γ, ContinuousOn (T γ).ι (T γ).v202846 := fun γ =>
    w682459.comp ((hΦ γ).2.1.mono fun ζ hζ => ball_subset_closedBall hζ.1) fun ζ hζ => w613071 γ ζ hζ
  have hopen : ∀ γ, IsOpen (T γ).v202846 := fun γ =>
    isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const)
  have hpre : ∀ γ, IsPreconnected (T γ).v202846 := fun γ =>
    (connected n (ball (cc γ) (2 * r γ)) V.Δ isOpen_ball hch.1.1).2.2 (convex_ball _ _)
  have hdom : ∀ x ∈ V.Ω, ∀ γ, x.v821038 (A.z b) ∈ ball (cc γ) (r γ) → x.v821038 (A.z b) ∈ (T γ).v202846 :=
    fun x hx γ h => ⟨ball_subset_ball (by linarith [(hΦ γ).1]) h, (w264864 x hx).2⟩
  refine ⟨V, M, T, fun _ => rfl, ?_, ?_, hch.1.2.1, ?_⟩
  · rintro γ ⟨w183258, w856923, hU⟩
    have hsub : (T γ).ι '' (T γ).v202846 ⊆ U.Ω :=
      ((hpre γ).image _ (hcont γ)).subset_isClopen w207695.w823947 ⟨_, ⟨w183258, w856923, rfl⟩, hU⟩
    refine ⟨⟨hch, (hΦ γ).1, hopen γ, hcont γ, fun ζ hζ => ?_⟩,
      ⟨w534393, Φ γ, (hΦ γ).2.1, (hΦ γ).2.2, fun ζ hζ s hs => w855606 _ (w613071 γ ζ hζ) s hs⟩⟩
    have hV : (T γ).ι ζ ∈ V.Ω := by
      rw [w691811]
      exact ⟨hsub ⟨ζ, hζ, rfl⟩, by rw [w813698 γ ζ hζ]; exact hζ.2⟩
    exact ⟨hV, by rw [(w534393 _ hV).1, w813698 γ ζ hζ]⟩
  · obtain ⟨γ, hγ, w139310⟩ := w651955 w652736 (Or.inr rfl)
    rw [hres] at hγ w139310
    refine ⟨γ, _, hdom x₀ hx₀ γ hγ, ?_⟩
    show e (Φ γ (x₀.v821038 (A.z b))) ∈ U.Ω
    rw [w139310, huniq x₀ hx₀]
    exact (w264864 x₀ hx₀).1
  · intro x hx hxV hB
    have hψ : w745701 w180920 x ∈ Q := Or.inl fun i _ => by
      rw [mem_closedBall, dist_zero_right]
      show ‖(w745701 w180920 x).val (A.w i / A.σ b)‖ ≤ B
      rw [w134695 w180920 x (Algebra.subset_adjoin ⟨i, rfl⟩)]
      exact hB i
    obtain ⟨γ, hγ, w139310⟩ := w651955 _ hψ
    rw [hres] at hγ w139310
    rw [(w534393 x hxV).1]
    refine ⟨γ, hγ, ?_⟩
    show e (Φ γ (x.v821038 (A.z b))) = x
    rw [w139310, huniq x hxV]

theorem w500433 : w746768 := by
  intro connected _ space inverse finite extend projection k K _ _ _ _ n d c y A R U _ _ _ w500734 w117456 w207695
  have hbound : ∀ i, ∃ C : ℝ, ∀ φ : w703009 R, ‖φ.val (A.w i)‖ ^ 2 ≤ C * w142498 (φ.v821038 A.σ) := fun i =>
    w207695.w483221 (Fin A.N) A.σ (A.w i) (fun b' => w117456.1 (A.s b')) (w117456.1 i) (A.dom i).2
  choose C hC using hbound
  choose V N T hV w926297 w847363 hΔ hcov using fun b =>
    w902269 connected space inverse finite extend projection A R U w500734 w117456 w207695 b
      (Real.sqrt ((∑ i, |C i|) * A.N))
  classical
  let ι := {p : Σ b, Fin (N b) // ∃ ζ ∈ (T p.1 p.2).v202846, (T p.1 p.2).ι ζ ∈ U.Ω}
  let f := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun γ => (f.symm γ).1.1, fun γ => T (f.symm γ).1.1 (f.symm γ).1.2,
    ⟨fun γ => (w926297 _ _ (f.symm γ).2).1, ?_⟩, fun γ => (w926297 _ _ (f.symm γ).2).2⟩
  intro x hx w264725
  have hxV : ∀ b, x ∈ (V b).Ω := by
    intro b
    obtain ⟨γ, hγ⟩ := w847363 b
    have h := w264725 (f ⟨⟨b, γ⟩, hγ⟩)
    rw [hV, Equiv.symm_apply_apply] at h
    exact h
  have : Nonempty (Fin A.N) := by
    obtain ⟨b, -⟩ := w500734.1 ⊤ fun _ => trivial
    exact ⟨b⟩
  obtain ⟨b, -, hb⟩ :=
    Finset.exists_max_image Finset.univ (fun b => ‖x.val (A.σ b)‖) Finset.univ_nonempty
  have w289206 : A.σ b ∈ R := w117456.1 (A.s b)
  have w355918 : A.σ b ≠ 0 := A.ne b
  have hσ : x.val (A.σ b) ≠ 0 := by
    intro h0
    have h1 := w084335 x w289206 (w117456.2.2 b).1
    rw [mul_inv_cancel₀ w355918, v511997, h0, zero_mul] at h1
    exact one_ne_zero h1
  have hs : 0 < ‖x.val (A.σ b)‖ := norm_pos_iff.2 hσ
  have w502249 : ∀ i, ‖x.val (A.w i / A.σ b)‖ ≤ Real.sqrt ((∑ i, |C i|) * A.N) := by
    intro i
    have hmul : x.val (A.w i / A.σ b) * x.val (A.σ b) = x.val (A.w i) := by
      have w447218 : A.w i / A.σ b ∈ R := by
        rw [div_eq_mul_inv]
        exact R.mul_mem (w117456.1 i) (w117456.2.2 b).1
      rw [← w084335 x w447218 w289206,
        div_mul_cancel₀ _ w355918]
    have w654061 : w142498 (x.v821038 A.σ) ≤ A.N * ‖x.val (A.σ b)‖ ^ 2 := by
      calc w142498 (x.v821038 A.σ) = ∑ b', ‖x.val (A.σ b')‖ ^ 2 := rfl
        _ ≤ ∑ _b' : Fin A.N, ‖x.val (A.σ b)‖ ^ 2 :=
          Finset.sum_le_sum fun b' _ => pow_le_pow_left₀ (norm_nonneg _) (hb b' (Finset.mem_univ _)) 2
        _ = A.N * ‖x.val (A.σ b)‖ ^ 2 := by simp
    have w690237 : |C i| ≤ ∑ j, |C j| := Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)
    have hwi : ‖x.val (A.w i)‖ ^ 2 ≤ (∑ j, |C j|) * A.N * ‖x.val (A.σ b)‖ ^ 2 :=
      calc ‖x.val (A.w i)‖ ^ 2 ≤ C i * w142498 (x.v821038 A.σ) := hC i x
        _ ≤ |C i| * w142498 (x.v821038 A.σ) := mul_le_mul_of_nonneg_right (le_abs_self _) (by unfold w142498; positivity)
        _ ≤ |C i| * (A.N * ‖x.val (A.σ b)‖ ^ 2) := mul_le_mul_of_nonneg_left w654061 (abs_nonneg _)
        _ ≤ (∑ j, |C j|) * (A.N * ‖x.val (A.σ b)‖ ^ 2) := mul_le_mul_of_nonneg_right w690237 (by positivity)
        _ = (∑ j, |C j|) * A.N * ‖x.val (A.σ b)‖ ^ 2 := by ring
    apply Real.le_sqrt_of_sq_le
    rw [← hmul, norm_mul, mul_pow] at hwi
    exact le_of_mul_le_mul_right hwi (by positivity)
  obtain ⟨γ, w056674, w047907⟩ := hcov b x hx (hxV b) w502249
  have hk : ∃ ζ ∈ (T b γ).v202846, (T b γ).ι ζ ∈ U.Ω := by
    refine ⟨(V b).p x, ⟨ball_subset_ball ?_ w056674, ?_⟩, by rw [w047907]; exact hx⟩
    · linarith [pos_of_mem_ball w056674]
    · rw [hV]
      exact hΔ b x (hxV b)
  let p : ι := ⟨⟨b, γ⟩, hk⟩
  refine ⟨f p, ?_⟩
  show (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).V.p x ∈
      ball (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).c (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).r ∧
    (T (f.symm (f p)).1.1 (f.symm (f p)).1.2).ι ((T (f.symm (f p)).1.1 (f.symm (f p)).1.2).V.p x) = x
  rw [Equiv.symm_apply_apply, hV]
  exact ⟨w056674, w047907⟩

end w439130.w705092.v746865
