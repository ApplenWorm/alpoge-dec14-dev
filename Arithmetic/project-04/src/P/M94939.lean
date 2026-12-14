import P.M05259

noncomputable section

open Metric Set Topology
open scoped NNReal

namespace w439130.v518328

open w705092 w705092.Cone w705092.v746865
open w772194 (v506607)

theorem w557297 {X : Type} [TopologicalSpace X] {n : ℕ} (U : w166840 X n) : U.v372544 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' {x} : Set X) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
  refine ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ, ?_, ?_⟩
  · exact
    { toFun := fun e => (⟨e.1, mem_univ _⟩, ⟨x, rfl⟩)
      invFun := fun z => ⟨z.1.1, mem_univ _⟩
      left_inv := fun _ => rfl
      right_inv := fun z => Prod.ext rfl (Subsingleton.elim _ _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  · intro _
    rfl

variable {X : Type} [TopologicalSpace X] {n N : ℕ} {U : w166840 X n}

theorem v983619 (bound : w991409) {T : v930162 X n} {κ Λ : X → ℝ} {a : Fin n → ℕ} (hU : U.w712291)
    (hT : T.w892331 U) (hΛ : ContinuousOn Λ U.Ω) (principal : T.v137734 Λ)
    (hκ : T.v472058 κ fun ζ => T.J (T.ι ζ) / v516291 a ζ) {f : X → ℂ} (hf : f ∈ U.v179057 Λ) :
    ∃ C ≥ (0 : ℝ), ∀ ζ ∈ T.v202846, ζ ∈ ball T.c T.r → ‖f (T.ι ζ)‖ ^ 2 ≤ C * Real.exp ((κ + Λ) (T.ι ζ)) := by
  obtain ⟨C, C₀, hC⟩ := bound n X U T Λ hU hT hΛ principal
  obtain ⟨E, hE⟩ := hκ
  have hr := hT.2.1
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0, U.v296260 (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-Λ x))) ≤ M :=
    ⟨_, (ENNReal.coe_toNNReal hf.2.2.ne).ge⟩
  refine ⟨C * M * Real.exp E * ((‖T.c‖ + T.r + 1) ^ n) ^ 2 / (T.r ^ 2) ^ n, by positivity, fun ζ hζ w305471 => ?_⟩
  have w904568 : v185148 ζ (fun _ => T.r) = ball ζ T.r := by
    ext ξ
    rw [mem_ball, dist_pi_lt_iff hr]
    simp only [v185148, mem_setOf_eq, dist_eq_norm]
  have key := hC X id 1 f M ζ (fun _ => T.r) T.ι (w557297 U) hf.1 hM (fun _ => hr) hζ
    (w904568.trans_subset (ball_subset_ball' (by linarith [mem_ball.1 w305471])))
    ⟨.inter (by rw [w904568]; exact isOpen_ball) hT.2.2.1, hT.2.2.2.1.mono inter_subset_right,
      fun ξ h => hT.2.2.2.2 ξ h.2⟩ fun _ _ => rfl
  obtain ⟨ne, close⟩ := hE ζ hζ
  have w₀ : v516291 a ζ ≠ 0 := (div_ne_zero_iff.1 ne).2
  have one : 1 ≤ ‖T.c‖ + T.r + 1 := by linarith [norm_nonneg T.c]
  have hw : ‖v516291 a ζ‖ ≤ (‖T.c‖ + T.r + 1) ^ n := by
    have : ∀ i, ‖ζ i‖ ≤ ‖T.c‖ + T.r + 1 := fun i =>
      (norm_le_pi_norm ζ i).trans (by linarith [norm_sub_norm_le ζ T.c, mem_ball_iff_norm.1 w305471])
    rw [v516291, norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => this i).trans ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ one ((Finset.card_le_univ _).trans (by simp))
  have w513829 : ‖T.J (T.ι ζ)‖ ^ 2 ≤ Real.exp (κ (T.ι ζ)) * Real.exp E * ((‖T.c‖ + T.r + 1) ^ n) ^ 2 := by
    have h := (Real.log_le_iff_le_exp (pow_pos (norm_pos_iff.2 ne) 2)).1
      (show _ ≤ κ (T.ι ζ) + E by linarith [(abs_le.1 close).1])
    rw [norm_div, div_pow, div_le_iff₀ (by positivity), Real.exp_add] at h
    exact h.trans (by gcongr)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at key
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), Pi.add_apply, Real.exp_add]
  exact key.trans ((mul_le_mul_of_nonneg_left w513829 (by positivity)).trans_eq (by ring))

theorem w482098 (h : w486896) {T : Fin N → v930162 X n} {κ Λ : X → ℝ} {a : Fin N → Fin n → ℕ} (hU : U.w712291)
    (w511153 : v665085 U T) (hκ : ContinuousOn κ U.Ω) (hΛ : ContinuousOn Λ U.Ω)
    (hT : ∀ γ, (T γ).v137734 Λ ∧ (T γ).v472058 κ fun ζ => (T γ).J ((T γ).ι ζ) / v516291 (a γ) ζ) :
    U.v179057 Λ ⊆ U.v832321 (κ + Λ) := by
  intro f hf
  choose C C₀ hC using fun γ => v983619 h.w793227 hU (w511153.1 γ) hΛ (hT γ).1 (hT γ).2 hf
  refine ⟨hf.1, hf.2.1, ∑ γ, C γ, fun z hz => ?_⟩
  have hfc : ContinuousOn f U.Ω := (h.w727006.w793227 n _ U hU.1).2.2.2.2.2.1 f hf.1
  have w783857 : ContinuousOn (fun z => (∑ γ, C γ) * Real.exp ((κ + Λ) z)) U.Ω := continuousOn_const.mul (hκ.add hΛ).rexp
  have dense := (h.common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (w511153.1 γ).1).2.2 _ id _
    (w557297 U)
  refine ContinuousWithinAt.closure_le (dense hz) (((hfc.norm.pow 2) z hz).mono fun _ h => h.1)
    ((w783857 z hz).mono fun _ h => h.1) fun x hx => ?_
  obtain ⟨γ, w305471, e⟩ := w511153.2 x hx.1 hx.2
  have := hC γ _ ⟨ball_subset_ball (by linarith [(w511153.1 γ).2.1]) w305471, (w511153.1 γ).1.1.2.1 x (hx.2 γ)⟩ w305471
  rw [e] at this
  exact this.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun γ _ => C₀ γ) (Finset.mem_univ γ))
    (Real.exp_pos _).le)

theorem w533627 (h : w486896) (principal : w525041) (w150829 : w789266) :
    w824609 fun A P a U c => ∀ M j r, ContinuousOn (target A P a U c M j 0 r) U.Ω ∧
      U.v179057 (target A P a U c M j 0 r) ⊆ U.v832321 (target A P a U c (M + 1) j 0 r) := by
  intro k K _ _ _ _ n c P A a l R U w104601 glue w907786 lead w117456 unit real hm M j r
  obtain ⟨free, w641148, N, b, T, w568087, ψ, σ, a₀, -, atlas, -, -, -, -, hκ, hT⟩ :=
    w150829 k K n c P A a l R U w104601 glue w907786 lead w117456 unit real hm
  obtain ⟨-, -, -, -, -, -, hα, -, w050328⟩ := h.w727006.w998366 n (w703009 R) U real.w023062.1
  have cont : ∀ {B}, U.w026923 B → ContinuousOn B U.Ω := fun hB => (w050328 _ (Submodule.subset_span hB)).1
  have w425977 : ContinuousOn (v847804 A U c (w569275 A a)) U.Ω :=
    ((cont hκ).sub ((cont hα).const_smul (c : ℝ))).congr fun x _ => by simp
  have eq : target A P a U c M j 0 r = 0 + ((M : ℤ) : ℝ) • v847804 A U c (w569275 A a) + ((-j : ℤ) : ℝ) • P.v456095 0 +
      ((j : ℤ) : ℝ) • P.v456095 1 + ((r : ℤ) : ℝ) • P.w641148 := by
    funext x
    simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    push_cast
    ring
  have succ : target A P a U c (M + 1) j 0 r = v847804 A U c (w569275 A a) + target A P a U c M j 0 r := by
    funext x
    simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have w525304 : ContinuousOn (target A P a U c M j 0 r) U.Ω := by
    rw [eq]
    exact (((continuousOn_const.add (w425977.const_smul _)).add ((cont (free 0)).const_smul _)).add
      ((cont (free 1)).const_smul _)).add ((cont w641148).const_smul _)
  have add := fun γ φ φ' e => ((principal n _ U φ φ').2.1 (T γ) e).2
  refine ⟨w525304, ?_⟩
  rw [succ]
  refine w482098 h real.w023062 atlas.covers w425977 w525304 fun γ => ⟨?_, (hT γ).2.1⟩
  rw [eq]
  exact add γ _ _ _ (add γ _ _ _ (add γ _ _ _ (add γ _ _ _ ((principal n _ U 0 0).2.1 (T γ) 0).1 (hT γ).2.2.2.2.1)
    ((hT γ).2.2.2.2.2.2 0)) ((hT γ).2.2.2.2.2.2 1)) (hT γ).2.2.2.2.2.1

end w439130.v518328
