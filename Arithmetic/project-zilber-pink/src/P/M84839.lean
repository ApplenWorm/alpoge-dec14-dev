import P.M70550
import P.M35759

set_option autoImplicit false
noncomputable section
namespace w581521.w964983.Y
open Matrix Complex Filter Topology Metric
open w810138 (ex)
open w581521.N (v298013 w165337 w781405 w722121)
open w581521.N.w019269 (w508730 w863079 w356276 w402188)
open w581521.w964983.P (w350410 w611667)

structure w151962 (D : w063846) (M : ℕ) (S : Set (w295602 D.n ℝ)) (N : ℕ) where
  K : Set (Fin N → ℂ)
  O : Set (Fin N → ℂ)
  G : Set (Fin N → ℂ)
  π : (Fin N → ℂ) → w295602 D.n ℝ
  l : (Fin N → ℂ) → ℂ
  k : ℕ
  f : w295602 D.n ℝ → ℂ
  ε : ℝ
  top : IsCompact K ∧ IsOpen O ∧ K ⊆ O ∧ O ⊆ closure G ∧ ∀ p ∈ G, l p ≠ 0 ∧ π p ∈ S
  ext : ∀ k f, D.w387038 M k f → ∃ F, AnalyticOnNhd ℂ F O ∧ (∀ p ∈ G, F p = l p ^ k * f (π p)) ∧ (w854751 D k f → ∀ p ∈ O \ G, F p = 0)
  low : 0 < k ∧ D.w387038 M k f ∧ 0 < ε ∧ ∀ p ∈ K ∩ G, ε ≤ ‖l p ^ k * f (π p)‖
variable {D : w063846} {M N : ℕ} {S : Set (w295602 D.n ℝ)}
def w151962.w310941 (c : w151962 D M S N) (x : w295602 D.n ℝ) : Prop :=
  ∃ p ∈ c.K ∩ c.G, ∃ μ : ℂ, μ ≠ 0 ∧ ∀ k f, D.w387038 M k f → f x = μ ^ k * f (c.π p)

theorem v807956 (ch : w722121) (w109143 : w781405) (w557745 : w581521.N.w943397) (w727136 : w067304) (w924829 : F.w311857) (cn : w731612) (w541791 : w383603) (M0 : 0 < M) (a : D.w498032) {U x₀}
    (h : D.w496948 U x₀) (hN : ∀ j, w684624 (a.N j) ∈ U) {k₀ f₀} (w450000 : 0 < k₀) (hf : D.w387038 M k₀ f₀) (lw : w135607 a k₀ f₀)
    (e1 : D.v460018 U x₀ = S) (e2 : D.w457948 U x₀ = N) : ∃ c : w151962 D M S N, ∀ᶠ x in 𝓝[S] x₀, x ∈ a.K → ∀ z y,
      (∀ j, 0 ≤ (z j).im) → D.w062698 (a.w366591 z) x y → c.w310941 y := by
  obtain ⟨k, ξ, s1, s2, w624511, w886459⟩ := w727136 D a U x₀ h hN
  subst e1
  obtain rfl := s1.trans e2
  have hx := h.1
  obtain ⟨η, w512593, O, w968591, x1, w838305, w862646⟩ := w541791 D M a {x₀} M0 isCompact_singleton (Set.singleton_subset_iff.2 hx)
  have sl : ∀ s : Fin k → ℂ, ∑ i, s i • ξ i ∈ D.slice U x₀ := fun s => sum_mem fun i _ => Submodule.smul_mem _ _ (s2 i)
  have pp : ∀ s : Fin k → ℂ, D.pm x₀ *ᵥ ∑ i, s i • ξ i = ∑ i, s i • ξ i := fun s => by
    obtain ⟨v, e⟩ := (sl s).2
    rw [← e, mulVecLin_apply, mulVec_mulVec]; exact congrArg (· *ᵥ v) (w581521.N.w019269.w638569 (w581521.N.w019269.w778835 hx))
  have ga : ∀ s : Fin k → ℂ, v298013 D (D.e2 (∑ i, s i • ξ i)) := fun s => (w109143 D).1 _ (((w109143 D).2.2 _ hx).2.1 _ (pp s))
  have t0 : w165337 D (D.e2 (∑ i, (0 : Fin k → ℂ) i • ξ i)) x₀ x₀ := ⟨hx, by simp [w043041]⟩
  obtain ⟨-, -, w066881⟩ := w754151 w109143 w557745 hx (w863079.e2 (D := D) (w863079.v714144 (w402188.2 (analyticAt_id (z := 0))) ξ)) ga t0
  obtain ⟨xs, hxs⟩ : ∃ xs : (Fin k → ℂ) → w295602 D.n ℝ, ∀ s, w007744 x₀ (D.e2 (∑ i, s i • ξ i)) = xs s := ⟨_, fun _ => rfl⟩
  simp only [id, hxs] at w066881
  have w894543 : ∀ᶠ s in 𝓝 0, xs s ∈ D.v460018 U x₀ ∧ w165337 D (D.e2 (∑ i, s i • ξ i)) x₀ (xs s) :=
    ((tendsto_nhdsWithin_iff.2 ⟨Continuous.tendsto' (f := fun s : Fin k → ℂ => ∑ i, s i • ξ i) (by fun_prop) 0 _
      (by simp [w598952]), Eventually.of_forall pp⟩).eventually
        ((((ch D).1 _ hx).2 _ hx).2.2.2 _ self_mem_nhdsWithin)).mono fun s ⟨x, m, e⟩ => by
      have t : w165337 D (D.e2 (∑ i, s i • ξ i)) x₀ x := e ▸ (((ch D).1 _ hx).2 _ m).2.1
      rw [← hxs, w911380 w109143 hx (ga s) t]
      exact ⟨((w924829 D U x₀ h).2.2.2.2.2.1 x m).2 (e ▸ sl s), t⟩
  obtain ⟨r, w575353, hr⟩ := eventually_nhds_iff_ball.1 (w894543.and (w066881.eventually_analyticAt.and (w066881.continuousAt.eventually_mem
    (w968591.mem_nhds (x1 ⟨_, rfl, by rw [← hxs, w911380 w109143 hx (ga 0) t0]⟩)))))
  have w288486 : Real.exp (Real.pi * (η / 2) / M) < Real.exp (Real.pi * η / M) := by
    have := Real.pi_pos
    gcongr; linarith
  have w468430 : 1 ≤ Real.exp (Real.pi * (η / 2) / M) := Real.one_le_exp (by positivity)
  have w328580 := fun q => w832570 M0 (m := a.m) (η := η) (q := q)
  have w873201 := Real.exp_pos (Real.pi * η / M)
  generalize Real.exp (Real.pi * η / M) = ρ at w862646 w288486 w328580 w873201
  obtain ⟨δ, δ0, rfl⟩ : ∃ δ : ℝ, 0 < δ ∧ r = δ * ρ := ⟨r / ρ, by positivity, by field_simp⟩
  obtain ⟨q, hq⟩ : ∃ q : (Fin (a.m + k) → ℂ) → Fin a.m → ℂ, q = fun (p : Fin (a.m + k) → ℂ) j => p (Fin.castAdd k j) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = fun (p : Fin (a.m + k) → ℂ) (j : Fin k) => (δ : ℂ) * p (Fin.natAdd a.m j) := ⟨_, rfl⟩
  have w810407 : ∀ p ∈ ball 0 ρ, q p ∈ ball 0 ρ := fun p m => mem_ball_zero_iff.2 ((pi_norm_lt_iff w873201).2 fun j =>
    hq ▸ (norm_le_pi_norm p _).trans_lt (mem_ball_zero_iff.1 m))
  have bs := fun p (m : p ∈ ball 0 ρ) => hr (s p) (mem_ball_zero_iff.2 ((pi_norm_lt_iff w575353).2 fun j => by
    rw [hs, norm_mul, norm_real, Real.norm_of_nonneg δ0.le]
    exact mul_lt_mul_of_pos_left ((norm_le_pi_norm p _).trans_lt (mem_ball_zero_iff.1 m)) δ0))
  have tr := fun p (m : p ∈ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0}) => v554185 (w838305 _ (bs p m.1).1.1.1 (bs p m.1).2.2
    (fun j => w553964 M (q p j)) fun j => w328580 _ (w810407 p m.1) (m.2 j))
  have ne := fun p (m : p ∈ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0}) =>
    ((cn D).1 _ (w038680 w109143 a _) _ (bs p m.1).1.1.1 _ (tr p m)).1
  have pj : ∀ i p, AnalyticAt ℂ (fun p : Fin (a.m + k) → ℂ => p i) p := fun i p =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt p
  have w564880 : ∀ p, AnalyticAt ℂ q p := fun p => hq ▸ analyticAt_pi_iff.2 fun j => pj _ p
  have as : ∀ p, AnalyticAt ℂ s p := fun p => hs ▸ analyticAt_pi_iff.2 fun j => analyticAt_const.mul (pj _ p)
  have ex' : ∀ k f, D.w387038 M k f → ∃ F, (AnalyticOnNhd ℂ F (ball 0 ρ) ∧ (∀ p ∈ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0}, F p =
      (D.w825404 (D.e2 (a.w366591 fun j => w553964 M (q p j))) (xs (s p)))⁻¹ ^ k * f (w007744 (xs (s p)) (D.e2 (a.w366591 fun j => w553964 M (q p j))))) ∧
      (w854751 D k f → ∀ p ∈ ball 0 ρ \ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0}, F p = 0)) ∧ ∀ p ∈ ball 0 ρ, ∀ z y, (∀ j, -η < (z j).im) →
        (q p = fun j => ex (z j / (2 * M))) → D.w062698 (a.w366591 z) (xs (s p)) y →
          F p * D.w825404 (D.e2 (a.w366591 z)) (xs (s p)) ^ k = f y := fun k f hf => by
    obtain ⟨Θ, w747348, w583709, w462446⟩ := w862646 k f hf
    refine ⟨Θ ∘ fun p => (q p, D.co D.y₀ (xs (s p))), ⟨fun p m => ?_, fun p m => ?_, fun c p m =>
      w462446 c (q p, _) ⟨w810407 p m.1, (bs p m.1).2.2⟩ (by_contra fun n => m.2 ⟨m.1, not_exists.1 n⟩)⟩, fun p m z y hz e t => ?_⟩
    · exact (w747348 _ (Set.mk_mem_prod (w810407 p m) (bs p m).2.2)).comp_of_eq ((w564880 p).prod ((bs p m).2.1.comp (as p))) rfl
    · rw [Function.comp_apply, ← w583709 _ (bs p m.1).1.1.1 (bs p m.1).2.2 (fun j => w553964 M (q p j)) _
        (fun j => w328580 _ (w810407 p m.1) (m.2 j)) (tr p m), inv_pow, mul_comm,
        mul_inv_cancel_right₀ (pow_ne_zero _ (ne p m))]
      simp only [w177193 M0 (m.2 _)]
    · rw [Function.comp_apply, e]; exact w583709 _ (bs p m).1.1.1 (bs p m).2.2 z y hz t
  obtain ⟨F₀, ⟨f1, f2, -⟩, w207706⟩ := ex' _ _ hf
  obtain ⟨ε, ε0, lw⟩ := lw
  obtain ⟨B, b, w858269, hB⟩ := w354482 a cn
  have w971503 : 0 < (B * (1 + η) ^ b + 1) ^ k₀ := by positivity
  have w246440 := closedBall_subset_ball (x := (0 : Fin (a.m + k) → ℂ)) w288486
  refine ⟨⟨closedBall 0 _ ∩ F₀ ⁻¹' {w | ε / (B * (1 + η) ^ b + 1) ^ k₀ ≤ ‖w‖}, _, _, _, _, k₀, f₀, _,
    ⟨(isCompact_closedBall _ _).of_isClosed_subset ((f1.continuousOn.mono w246440).preimage_isClosed_of_isClosed
      isClosed_closedBall (isClosed_le continuous_const continuous_norm)) Set.inter_subset_left, isOpen_ball,
      Set.inter_subset_left.trans w246440, fun p m => ?_, fun p m => ⟨inv_ne_zero (ne p m), w624511 _ _ _ (bs p m.1).1.1 (tr p m)⟩⟩,
    fun k f hf => (ex' k f hf).imp fun _ => And.left, w450000, hf, div_pos ε0 w971503, fun p m => f2 p m.2 ▸ m.1.2⟩, ?_⟩
  · have t := (v642264 p 1).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    refine mem_closure_of_tendsto t ?_
    filter_upwards [t.eventually (isOpen_ball.mem_nhds m), eventually_all.2 fun j => w504832 (p j)] with u a b
    exact ⟨a, fun j => by simpa [hq] using b _⟩
  filter_upwards [w886459 _ (ball_mem_nhds 0 (lt_min (half_pos w512593) δ0))] with x ⟨w, hw, t1⟩ w374815 z y hz t2
  obtain ⟨w247127, w187560⟩ := lt_min_iff.1 (mem_ball_zero_iff.1 hw)
  replace w247127 := (norm_fst_le w).trans_lt w247127
  have w674330 : ∀ j, -(η / 2) < ((z + w.1) j).im := fun j => by
    have := (abs_lt.1 (((abs_im_le_norm _).trans (norm_le_pi_norm w.1 j)).trans_lt w247127)).1
    rw [Pi.add_apply, add_im]; linarith [hz j]
  obtain ⟨p, hp⟩ : ∃ p, p = Fin.append (fun j => ex ((z + w.1) j / (2 * M))) fun j => w.2 j / δ := ⟨_, rfl⟩
  have p1 : q p = fun j => ex ((z + w.1) j / (2 * M)) := by simp only [hq, hp, Fin.append_left]
  have p2 : s p = w.2 := by simp only [hs, hp, Fin.append_right, mul_div_cancel₀ _ (ofReal_ne_zero.2 δ0.ne')]
  have w042049 : p ∈ closedBall 0 (Real.exp (Real.pi * (η / 2) / M)) := mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 (Fin.addCases (fun j => by
      rw [hp, Fin.append_left]; exact ((w698267 M0 _).2 (w674330 j)).le) fun j => by
      rw [hp, Fin.append_right, norm_div, norm_real, Real.norm_of_nonneg δ0.le]
      exact (div_le_one_of_le₀ (((norm_le_pi_norm w.2 j).trans (norm_snd_le w)).trans w187560.le) δ0.le).trans w468430))
  have w182631 : p ∈ {p ∈ ball 0 ρ | ∀ j, q p j ≠ 0} := ⟨w246440 w042049, fun j => by rw [p1]; exact exp_ne_zero _⟩
  obtain ⟨⟨⟨w295574, -⟩, w823203⟩, -⟩ := bs p w182631.1
  rw [← p2, ← w354353 w109143 hx (ga _) w823203 (w038680 w109143 a _)] at t1
  have w748634 : D.w062698 (a.w366591 (z + w.1)) (xs (s p)) y := by
    have := (w354353 w109143 w295574 (w038680 w109143 a _) t1 (w038680 w109143 a z)).1 t2
    rwa [← (w109143 D).2.1] at this
  have w399631 : ∀ j, -η < ((z + w.1) j).im := fun j => by linarith [w674330 j]
  refine ⟨p, ⟨⟨w042049, (div_le_iff₀ w971503).2 ?_⟩, w182631⟩, _, mul_ne_zero (inv_ne_zero (ne p w182631))
    ((cn D).1 _ (w038680 w109143 a _) _ w295574 _ w748634).1, fun k f hf => ?_⟩
  · have := lw x w374815 z y hz t2
    rw [← w207706 p w182631.1 _ y w399631 p1 w748634, (w109143 D).2.1, ((cn D).1 _ (w038680 w109143 a _) _ w295574 _ t1).2.1, norm_mul, norm_pow, norm_mul,
      mul_pow, mul_comm (_ ^ k₀), ← mul_assoc] at this
    refine (le_of_mul_le_mul_right this (pow_pos (norm_pos_iff.2 ((cn D).1 _ (w038680 w109143 a _) _ t1.1 _ t2).1) _)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((hB _ _ w295574).trans ?_) _) (norm_nonneg _))
    exact le_add_of_le_of_nonneg (by gcongr; linarith) zero_le_one
  · obtain ⟨F, ⟨-, g2, -⟩, w731638⟩ := ex' k f hf
    rw [← w731638 p w182631.1 _ y w399631 p1 w748634, g2 p w182631, mul_pow, mul_right_comm]

def w690900 (w092225 : w388141) (D : w063846) (M k : ℕ) : Submodule ℂ (w295602 D.n ℝ → ℂ) where
  carrier := {f | D.w387038 M k f}
  add_mem' a b := (w092225 D).1.elim fun 𝓜 h => ⟨(h _).1 (add_mem ((h _).2 a.1) ((h _).2 b.1)), fun γ g y m => by
    rw [Pi.add_apply, Pi.add_apply, a.2 γ g y m, b.2 γ g y m, mul_add]⟩
  zero_mem' := (w092225 D).1.elim fun 𝓜 h => ⟨(h _).1 (zero_mem _), fun _ _ _ _ => (mul_zero _).symm⟩
  smul_mem' c _ a := (w092225 D).1.elim fun 𝓜 h => ⟨(h _).1 (𝓜.smul_mem ((h _).2 a.1) c), fun γ g y m => by
    rw [Pi.smul_apply, Pi.smul_apply, a.2 γ g y m, mul_smul_comm]⟩
def w030417 (D : w063846) (k : ℕ) : Submodule ℂ (w295602 D.n ℝ → ℂ) where
  carrier := {f | ∀ γ, w323984 D.L D.y₀ γ → w854751 D k (v276258 D γ k f)}
  add_mem' a b γ g c x hx j y h := by
    simpa only [v276258, Pi.add_apply, add_div, add_zero] using (a γ g c x hx j y h).add (b γ g c x hx j y h)
  zero_mem' γ _ c x _ j y _ := by simpa only [v276258, Pi.zero_apply, zero_div] using tendsto_const_nhds
  smul_mem' r _ a γ g c x hx j y h := by
    simpa only [v276258, Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_zero] using (a γ g c x hx j y h).const_mul r
theorem w186267 (w092225 : w388141) {k k' f f'} (a : D.w387038 M k f) (b : D.w387038 M k' f') : D.w387038 M (k + k') (f * f') :=
  (w092225 D).1.elim fun 𝓜 h => ⟨(h _).1 (mul_mem ((h _).2 a.1) ((h _).2 b.1)), fun γ g y m => by
    rw [Pi.mul_apply, Pi.mul_apply, a.2 γ g y m, b.2 γ g y m, pow_add, mul_mul_mul_comm]⟩
theorem w638585 (w092225 : w388141) {k f} (a : D.w387038 M k f) (d : ℕ) : D.w387038 M (k * d) (f ^ d) :=
  (w092225 D).1.elim fun 𝓜 h => ⟨(h _).1 (pow_mem ((h _).2 a.1) d), fun γ g y m => by
    rw [Pi.pow_apply, Pi.pow_apply, a.2 γ g y m, mul_pow, pow_mul]⟩
theorem w735520 (cn : w731612) {k f} (h : f ∈ w030417 D k) : w854751 D k f := fun a x hx j y hy => by
  have i : w323984 D.L D.y₀ 1 := ⟨fun x => by simp, by rw [funext w087407]; exact Set.image_id' _⟩
  refine (h 1 i a x hx j y hy).congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
  obtain ⟨n, c, -⟩ := (cn D).1 _ (w611667 i).1 _ (hy t ht).1 _ ((w611667 i).2.2 _ (hy t ht).1)
  have := c (v930430 D 1)
  rw [show v930430 D 1 * v930430 D 1 = v930430 D 1 from (L.w283727 1 1).symm.trans (by rw [mul_one]; rfl), w087407] at this
  beta_reduce
  rw [v276258, w087407, ← mul_left_cancel₀ n ((mul_one _).trans this), one_pow, div_one]

theorem w347481 : w473800 := by
  intro red ch w109143 w557745 w727136 lv w924829 w497427 w599009 w665339 cn w092225 bp w541791 D M U y M0 _ h
  classical
  obtain ⟨𝒞, c1, c2, w915672⟩ := w290745 red w109143 lv w599009 w665339 cn w092225 bp D M U y M0 h
  have : ∀ a ∈ 𝒞, ∃ 𝒜 : Set (w151962 D M (D.v460018 U y) (D.w457948 U y)), 𝒜.Finite ∧ ∀ x ∈ a.K, ∀ z w, (∀ j, 0 ≤ (z j).im) →
      D.w062698 (a.w366591 z) x w → ∃ c ∈ 𝒜, c.w310941 w := fun a ha => by
    obtain ⟨w747348, w583709, k, f, w450000, hf, lw⟩ := w915672 a ha
    refine a.w115587.1.induction_on (p := fun T => ∃ 𝒜 : Set (w151962 D M (D.v460018 U y) (D.w457948 U y)), 𝒜.Finite ∧ ∀ x ∈ T,
      ∀ (z : Fin a.m → ℂ) w, (∀ j, 0 ≤ (z j).im) → D.w062698 (a.w366591 z) x w → ∃ c ∈ 𝒜, c.w310941 w)
      ⟨∅, Set.finite_empty, fun _ m => m.elim⟩
      (fun _ _ s ⟨𝒜, u, v⟩ => ⟨𝒜, u, fun x m => v x (s m)⟩) (fun _ _ ⟨𝒜, u, v⟩ ⟨𝒜', u', v'⟩ => ⟨_, u.union u',
        fun x m z w i t => m.elim (fun m => (v x m z w i t).imp fun _ e => ⟨.inl e.1, e.2⟩)
          fun m => (v' x m z w i t).imp fun _ e => ⟨.inr e.1, e.2⟩⟩) fun x m => ?_
    obtain ⟨n, d⟩ := (w497427 D U y h).1 x (w747348 m)
    obtain ⟨c, hc⟩ := v807956 ch w109143 w557745 w727136 w924829 cn w541791 M0 a n w583709 w450000 hf lw (S := D.v460018 U y) (Set.ext fun w => and_congr_right
      fun _ => by rw [← (w398963 U).add_mem_iff_left (w747348 m).2, sub_add_sub_cancel]) d
    exact ⟨_, (hc.filter_mono (nhdsWithin_mono _ w747348)).and self_mem_nhdsWithin, {c}, Set.finite_singleton c,
      fun x m z w i t => ⟨c, rfl, m.1 m.2 z w i t⟩⟩
  choose! 𝒜 a1 a2 using this
  have := (c1.biUnion a1).fintype
  obtain ⟨k, hk⟩ : ∃ k, k = ∏ c : ↥(⋃ a ∈ 𝒞, 𝒜 a), c.1.k := ⟨_, rfl⟩
  choose d hd using fun c : ↥(⋃ a ∈ 𝒞, 𝒜 a) => (hk ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ c) : c.1.k ∣ k)
  let e := Fintype.equivFin ↥(⋃ a ∈ 𝒞, 𝒜 a)
  let ρ := LinearMap.funLeft ℂ ℂ (Subtype.val : D.v460018 U y → _)
  obtain ⟨π, hπ⟩ : ∃ π : w151962 D M (D.v460018 U y) (D.w457948 U y) → _ → D.v460018 U y, ∀ c, ∀ p ∈ c.G, (π c p).1 = c.π p :=
    ⟨fun c p => if m : p ∈ c.G then ⟨_, (c.top.2.2.2.2 p m).2⟩ else ⟨y, h.1, by simp⟩, fun c p m => by simp only [dif_pos m]⟩
  refine ⟨k, ⟨fun j => (w690900 w092225 D M (k * j)).map ρ, fun j => (w690900 w092225 D M (k * j) ⊓ w030417 D (k * j)).map ρ, ↥(⋃ a ∈ 𝒞, 𝒜 a),
    inferInstance, fun c => c.1.K, fun c => c.1.O, fun c => c.1.G, fun c => π c.1, fun c p => c.1.l p ^ k, _,
    fun i => ρ ((e.symm i).1.f ^ d (e.symm i)), ⟨⟨_, w638585 w092225 (w690900 w092225 D M k).zero_mem 0, rfl⟩, fun i => ⟨_, ?_, rfl⟩⟩,
    fun c => ⟨c.1.top.1, c.1.top.2.1, c.1.top.2.2.1, c.1.top.2.2.2.1, fun p m => pow_ne_zero _ (c.1.top.2.2.2.2 p m).1⟩,
    fun c j φ hφ => ?_, fun x => ?_, ?_⟩, hk ▸ Finset.prod_pos fun c _ => c.1.low.1, fun j φ =>
      ⟨exists_congr fun f => and_congr_right fun _ => eq_comm, exists_congr fun f => and_assoc.trans
        (and_congr_right fun _ => and_congr_right fun _ => eq_comm)⟩⟩
  · have := w638585 w092225 (e.symm i).1.low.2.1 (d (e.symm i))
    rwa [← hd, ← mul_one k] at this
  · obtain ⟨f, f1, f2, rfl⟩ : ∃ f, D.w387038 M (k * j) f ∧ (φ ∈ (w690900 w092225 D M (k * j) ⊓ w030417 D (k * j)).map ρ →
        w854751 D (k * j) f) ∧ ρ f = φ := by
      by_cases c : φ ∈ (w690900 w092225 D M (k * j) ⊓ w030417 D (k * j)).map ρ
      · exact c.imp fun f m => ⟨m.1.1, fun _ => w735520 cn m.1.2, m.2⟩
      · exact hφ.imp fun f m => ⟨m.1, fun n => absurd n c, m.2⟩
    obtain ⟨F, g1, g2, w731638⟩ := c.1.ext _ f f1
    exact ⟨F, g1, fun p m => by rw [g2 p m.2, pow_mul, ← hπ _ p m.2]; rfl, fun m => w731638 (f2 m)⟩
  · obtain ⟨γ, g, a, ha, t, t0, x', m, tr⟩ := c2 x.1 x.2
    obtain ⟨c, hc, p, hp, μ, w310890, hμ⟩ := a2 a ha x' m _ _ (fun j => by simpa using t0 j) tr
    have i := w611667 (((lv D M).1 γ).1 g).1
    have n := ((cn D).1 _ i.1 _ x.2.1 _ (i.2.2 _ x.2.1)).1
    refine ⟨⟨c, Set.mem_biUnion ha hc⟩, p, hp, (μ / D.w825404 (v930430 D γ) x.1) ^ k, pow_ne_zero _ (div_ne_zero w310890 n), ?_⟩
    rintro j _ ⟨f, hf, rfl⟩
    change f x.1 = _ * f (π c p).1
    rw [hπ c p hp.2, ← pow_mul, div_pow, div_mul_eq_mul_div, ← hμ _ f hf, hf.2 γ g _ x.2.1]
    exact (mul_div_cancel_left₀ _ (pow_ne_zero _ n)).symm
  · obtain ⟨ε, e1, e0⟩ := (((eventually_all.2 fun c : ↥(⋃ a ∈ 𝒞, 𝒜 a) => eventually_le_nhds
      (pow_pos c.1.low.2.2.1 (d c))).filter_mono nhdsWithin_le_nhds).and
        (eventually_mem_nhdsWithin (s := Set.Ioi 0))).exists
    refine ⟨ε, e0, fun c p m => (e1 c).trans ((pow_le_pow_left₀ c.1.low.2.2.1.le (c.1.low.2.2.2 p m) _).trans
      (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (e c)) (norm_nonneg _))))⟩
    rw [← norm_pow, mul_pow, ← pow_mul, ← hd, norm_mul, ← hπ _ p m.2, e.symm_apply_apply]; rfl

theorem w226041 : w621137 := by
  intro w924829 w092225 w603763 w147498 w293545 D M U y M0 w654583 h
  obtain ⟨k, A, w450000, hA⟩ := w147498 D M U y M0 w654583 h
  obtain ⟨C, hC⟩ := w293545 _ _ A
  obtain ⟨g, O, hO, -, p⟩ := w603763 D M M0 w654583 y h.1
  obtain ⟨E, e1, e2, -⟩ := p _ (w638585 w092225 (w690900 w092225 D M 0).zero_mem 0).1
  obtain ⟨k₀, hk⟩ := eventually_atTop.1 (e1.and ((e2.tendsto_at (mem_of_mem_nhdsWithin h.1 hO)).eventually_ne one_ne_zero))
  refine ⟨C * (k₀ + 1) ^ D.w457948 U y, fun w ι _ f hf li => ?_⟩
  obtain ⟨w', e, hw⟩ : ∃ w', w + w' = k * (w + k₀) ∧ k₀ ≤ w' := by
    have := Nat.le_mul_of_pos_left (w + k₀) w450000
    exact ⟨k * (w + k₀) - w, by omega, by omega⟩
  obtain ⟨⟨w747348, -⟩, w583709⟩ := hk w' hw
  have := (hC (w + k₀)).1
  have : LinearIndependent ℂ fun i => (⟨_, (hA _ _).1.2 ⟨_, e ▸ w186267 w092225 (hf i) w747348, rfl⟩⟩ : A.R (w + k₀)) :=
    Fintype.linearIndependent_iff.2 fun c hc => Fintype.linearIndependent_iff.1 li c (funext fun x => by
      have := ((w924829 D U y h).2.2.2.2.2.2.2.1 (∑ i, c i • f i) _
        (sum_mem fun i _ => (w690900 w092225 D M w).smul_mem (c i) (hf i)).1.1 w747348.1.1 fun x hx => by
          simpa [Finset.sum_mul, mul_assoc] using congrFun (congrArg Subtype.val hc) ⟨x, hx⟩).resolve_right
        (fun z => left_ne_zero_of_mul w583709 (z y ⟨h.1, by simp⟩)) x.1 x.2
      simpa using this)
  refine this.fintype_card_le_finrank.trans ((hC _).2.1.trans ?_)
  rw [mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)

end w581521.w964983.Y
