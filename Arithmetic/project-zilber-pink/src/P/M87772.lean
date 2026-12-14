import P.M78394
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)
variable {g : ℕ}

theorem w656145 {d : Type} [Fintype d] (r : ℝ) (y : d → ℂ) (D : Set ℂ) : AnalyticOnNhd ℂ (w617739 r y) D := by
  refine analyticOnNhd_pi_iff.2 ?_
  rintro (_ | i)
  · exact analyticOnNhd_const.mul (analyticOnNhd_const.mul analyticOnNhd_id).cexp
  · exact analyticOnNhd_const

theorem w009159 {d : Type} (r : ℝ) (y : d → ℂ) (u : ℂ) (m : ℕ) : w617739 r y (u + m) = w617739 r y u := by
  funext i
  rcases i with _ | i
  · change (r : ℂ) * ex (u + m) = r * ex u
    unfold ex
    rw [mul_add, Complex.exp_add, mul_comm _ (m : ℂ), Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  · rfl

theorem w559825 (w367541 : w468798.w153466) {e : Type} (γ δ : w467740 g) (q : v996760 g e) (hq : q.1 ∈ w624951 g) :
    w468274 (γ * δ) q = w468274 γ (w468274 δ q) := Prod.ext (((w367541 g).2.2.2 δ _ hq).2.2.2 γ) rfl

theorem w408542 (w367541 : w468798.w153466) {e : Type} (γ : w467740 g) (q : v996760 g e) (hq : q.1 ∈ w624951 g) : w468274 γ⁻¹ (w468274 γ q) = q := by
  rw [← w559825 w367541 _ _ _ hq, inv_mul_cancel]
  exact Prod.ext ((w367541 g).2.2.1 _ hq) rfl

theorem w645110 (u : ℂ) (hu : u ∈ v017302) (m : ℕ) : u + m ∈ v017302 := by simpa [v017302] using hu
theorem w056380 : I ∈ v017302 := by simp [v017302]

theorem w768494 {e : Type} [Fintype e] {β : ℂ → v996760 g e} {D : Set ℂ} (h : AnalyticOnNhd ℂ β D) :
    AnalyticOnNhd ℂ (fun u => (β u).1) D := fun u hu => analyticAt_fst.comp (h u hu)

theorem w059037 : w175945 := by
  classical
  intro w367541 w030712 w684294 uniq g d e _ _ h S Γ X r y hS hH hO w713276
  have hact : ∀ β, v782116 S r y β → ∀ γ ∈ Γ, v782116 S r y fun u => w468274 γ (β u) := fun β hβ γ hγ =>
    ⟨(((w030712 g).2.2 γ).1.comp (w768494 hβ.1) fun u hu => hH _ (hβ.2 u hu)).prod
      fun u hu => analyticAt_snd.comp (hβ.1 u hu), fun u hu => hS.w050415 γ hγ _ (hβ.2 u hu)⟩
  have heq : ∀ β β', v782116 S r y β → v782116 S r y β' → ∀ u ∈ v017302, β u = β' u → Set.EqOn β β' v017302 :=
    fun β β' h1 h2 => uniq g _ e h S Γ hS ℂ v017302 (w617739 r y) β β' (convex_halfSpace_im_gt 0).isPreconnected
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
    rw [w559825 w367541 _ _ _ (hH _ (hβ.2 _ (w645110 _ w056380 j))), e0, w408542 w367541 _ _ (hH _ (hβ.2 _ (w645110 _ w056380 _))),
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

theorem w305471 : w061495 := by
  intro _ w030712 w158765 _ g d e _ _ h S Γ b hS hH hb
  obtain ⟨r, hr, 𝓑, -, h1, h2⟩ := hS.loc b hb
  refine ⟨r / 2, by positivity, fun w hw q hq => ?_⟩
  obtain ⟨γ, hγ, σ, hσ, e0⟩ := h2 _ hq (ball_subset_ball (by linarith) hw)
  obtain ⟨han, w660186⟩ := h1 σ hσ
  have hl : ∀ t ∈ ball (0 : ℂ) 2, b + t • (w - b) ∈ ball b r := by
    intro t ht
    have a1 : ‖t‖ < 2 := by simpa using ht
    have a2 : ‖w - b‖ < r / 2 := by simpa [dist_eq_norm] using hw
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    nlinarith [norm_nonneg t, norm_nonneg (w - b)]
  have hf : AnalyticOnNhd ℂ (fun t : ℂ => σ (b + t • (w - b))) (ball 0 2) :=
    han.comp (analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)) hl
  have w112801 : w901829.v014755 ⟨0, 2, fun t => w177209 γ (σ (b + t • (w - b))).1⟩ :=
    ⟨two_pos, ((w030712 g).2.2 γ).1.comp (w768494 hf) fun t ht => hH _ (w660186 _ (hl t ht)),
      fun t ht => hH _ (hS.w050415 γ hγ _ (w660186 _ (hl t ht)))⟩
  have := w158765 g _ w112801 1 (by simp)
  simp only [sub_zero, norm_one, zero_smul, add_zero, one_smul, add_sub_cancel] at this
  refine ⟨w468274 γ (σ b), hS.w050415 γ hγ _ (w660186 b (mem_ball_self hr)), ?_⟩
  have e1 : q = w468274 γ (σ w) := e0
  rw [e1]
  norm_num at this
  exact this

end w810138.w527224
