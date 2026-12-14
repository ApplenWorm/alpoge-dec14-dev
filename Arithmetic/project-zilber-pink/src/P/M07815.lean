import P.M34713
import P.M61722
import P.M86213
import P.M84104

set_option autoImplicit false
noncomputable section
namespace w581521.w399875.w497977
open Matrix Complex w581521.w063846 w581521.H Filter Topology Metric
open MvPolynomial (eval)
open w810138.w527224 (w488775 w175802 w615345 w095070 w628036 w953472 v074912 w965520 w617739 v968609 w046834 w619806 w385141 w775528 w717044 w092135 w575020 w879376 w645110 w056380 w712394 w226910)
open w810138.w468798 (v017302)
open w581521.v783488 (w207321 w052118 v996760 w925139 w468274 w177209 w467740 w541248)
open w399838.w693945 (w236842)
variable {D : w063846} {c c₀ c₁ c₂ c₃ c₄ w319233 C : ℕ}
open Function.Periodic
def w507504 := w236842 fun h : w813854 => h
def w572122 (D : w063846) := w236842 fun h : w607295 => w755921 h D
def w416465 (D : w063846) := w236842 fun h : w660163 => h D
def w053434 (D : w063846) (c₀ : ℕ) := w236842 fun h : w076158 => h D c₀

theorem w041851 (two : w236842 (fun h : w810138.w527224.w616915 => h) C) : w236842 (fun h : w764888 => h) (6 * C + 10) := by
  classical
  have w942729 := w810138.w527224.w905717 w810138.w527224.w832387
  refine fun g d e _ _ h S Γ b o ρ Y hc hH hP hn hsep hY w981415 hρ w168412 ⟨q₀, hq₀⟩ hj => ?_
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
theorem w107418 (two : w236842 (fun h : w810138.w527224.w616915 => h) C) : w507504 (6 * C + 10) :=
  fun g d e _ _ h Δ S Γ b o ρ Y hc hS h1 h2 a1 a2 a3 w560602 w531508 w142267 a7 w955566 =>
  w041851 two g d e h S Γ b o ρ Y hc (w055503 hc) a1 a2 a3 w560602 w531508 w142267 a7 w955566 (w954871 g d e h Δ S Γ b o hc (w055503 hc) hS h1 h2)
theorem w022097 (h : w399838.H.w139887 D c) : w572122 D c := fun g R a ha t ht j => by
  have r := ha.1
  have m : Set.MapsTo (fun t => R.pt j (a.β t)) (ball a.c a.R) D.X := fun t ht => (R.mem j _ (ha.2.2 ht)).1
  have b := closedBall_subset_ball (half_lt_self r) ht
  rw [mem_closedBall_iff_norm] at ht
  exact w318824 (m (mem_ball_self r)) (m b) (pow_le_pow_left₀ (div_nonneg r.le (by linarith)) (by
    rw [div_le_iff₀ (by linarith)]; linarith) c) (h _ _ _ m ((R.w464246 j).comp ha.2.1 ha.2.2) t b)
theorem w531978 (hc : w399838.H.w139887 D c) : w416465 D (6 * c) := by
  have un := w474483
  obtain ⟨c', he⟩ := w180622 D
  refine fun m β T mp w464246 m0 w748634 p => ?_
  have ha : ∀ (Y δ κ : ℝ) t, 0 < δ → ‖t - Y * I‖ ≤ Y - δ → Y ≤ κ * δ → Eqv D (κ ^ c) (β (Y * I)) (β t) := fun Y δ κ t h1 h2 h3 => by
    have s : ball (Y * I) Y ⊆ v017302 := fun u h => by
      have := (abs_lt.1 ((abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 h))).1
      simpa [v017302] using this
    have b : t ∈ ball (Y * I) Y := mem_ball_iff_norm.2 (by linarith)
    have w279962 := pos_of_mem_ball b
    exact w318824 (mp (s (mem_ball_self w279962))) (mp (s b)) (pow_le_pow_left₀ (div_nonneg w279962.le (by linarith))
      ((div_le_div_of_nonneg_left w279962.le h1 (by linarith)).trans ((div_le_iff₀ h1).2 h3)) c) (hc β _ Y (mp.mono_left s) (w464246.mono s) t b)
  have E : ∀ x : ℕ, Eqv D ((x + 2) ^ (6 * c)) (β I) (β (I + x)) := fun x => by
    have x0 : (0 : ℝ) ≤ x := x.cast_nonneg
    have k : ∀ z : ℝ, z ^ 2 ≤ x ^ 2 → Eqv D (((x + 2) ^ 3) ^ c) (β ((x ^ 2 + 1 : ℝ) * I)) (β (I + z)) := fun z h =>
      ha _ (1 / 2) _ _ one_half_pos ((abs_le_of_sq_le_sq' (by
        rw [Complex.sq_norm, normSq_apply]
        simp only [sub_re, add_re, I_re, ofReal_re, mul_re, ofReal_im, I_im, sub_im, add_im, mul_im]
        nlinarith) (by nlinarith)).2) (by nlinarith [pow_nonneg x0 3])
    have := w149456 (by positivity) (by positivity) (w203570 (k 0 (by simp))) (k x le_rfl)
    rwa [ofReal_zero, add_zero, ofReal_natCast, ← mul_pow, ← pow_add, ← pow_mul] at this
  have w857491 : ∀ n : ℕ, ∀ u ∈ v017302, β (u + (n * m : ℕ)) = v089970 (T ^ n).1 (β u) := fun n u h => by
    induction n with
    | zero => rw [zero_mul, Nat.cast_zero, add_zero]; exact (v834731 _).symm
    | succ n ih => rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, p _ (w645110 u h _), ih, pow_succ']; exact (w963817 _ _ _).symm
  have i0 := mp w056380
  have rc : w470272 D β → T = 1 := fun ⟨B, h⟩ => by
    obtain ⟨B', w747348, w583709, w462446⟩ : ∃ B' : ℝ, 2 ≤ B' ∧ 2 ^ c ≤ B' ∧ B ≤ B' :=
      ⟨max 2 (max (2 ^ c) B), le_max_left _ _, le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _)⟩
    obtain ⟨y, ⟨γ, g1, g2⟩, w223984⟩ := (h.and_eventually (eventually_gt_atTop
      (2 * ((w717340 D.n (B' ^ c')).toFinset.card * m : ℕ) : ℝ))).exists
    have w253539 : 0 < y := lt_of_le_of_lt (by positivity) w223984
    have w096572 : (y : ℂ) * I ∈ v017302 := by simpa [v017302] using w253539
    lift γ to D.w499190 3 using g1
    obtain ⟨j, -, k, -, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (_ + 1))
      (t := (w717340 D.n (B' ^ c')).toFinset) (by rw [Finset.card_range]; exact Nat.lt_succ_self _)
      (f := fun j => (γ * T ^ j * γ⁻¹).1.1) fun j hj => by
        have l : ((j * m : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 (Nat.mul_le_mul_right m (Nat.le_of_lt_succ (Finset.mem_range.1 hj)))
        have := w829259 γ (ha y (y / 2) 2 (y * I + (j * m : ℕ)) (by positivity) (by
          rw [add_sub_cancel_left, norm_natCast]; linarith) (by linarith))
        exact (w717340 _ _).mem_toFinset.2 ((((((he _ (w893910 γ (mp w096572))).2 _ (w893910 γ (mp (w645110 _ w096572 _)))).2 _ this).2 B' w747348 w583709
          (g2.trans w462446)).2 _ (γ * T ^ j * γ⁻¹).2 (by
            rw [w857491 j _ w096572, Subgroup.coe_mul, Subgroup.coe_mul, w963817, w963817, Subgroup.coe_inv, w303234])).1)
    obtain ⟨C, hC⟩ := ((not_not.1 (mt injective_pow_iff_not_isOfFinOrder.2 fun i => ne (i (mul_left_cancel (mul_right_cancel
      (Subtype.ext (Units.ext e) : γ * T ^ j * γ⁻¹ = γ * T ^ k * γ⁻¹)))))).finite_powers.image
        fun A : D.w499190 3 => ‖fun i j => A.1.1 i j‖).bddAbove
    exact Subtype.ext (Units.ext ((un _ T.1.1 C 0 w748634 fun n i j => by
      rw [pow_zero, mul_one]
      exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => (T ^ n).1.1 i j) i)).trans (hC ⟨_, ⟨n, rfl⟩, rfl⟩)).2 rfl))
  have w855738 : T = 1 → ∃ b, w977758 D β b ∧ Eqv D ((m + 2) ^ (6 * c)) (β I) b := fun h => by
    have m1 : (0 : ℝ) < m := Nat.cast_pos.2 m0
    obtain ⟨β', a1, a2, a3, w560602⟩ := w443008 m1 mp w464246 fun u hu => (p u hu).trans (h ▸ v834731 _)
    have z := a1 (mem_ball_self one_pos)
    refine ⟨β' 0, ⟨z, (a3.tendsto.comp (((qParam_tendsto m1).mono_right nhdsWithin_le_nhds).comp (tendsto_comap_iff.2
      (tendsto_id.congr fun y => by simp)))).congr' ((eventually_gt_atTop 0).mono fun y h => w560602 _ (by simpa [v017302] using h))⟩, ?_⟩
    have w087246 := norm_qParam_lt_one m1 w056380
    have := hc β' 0 1 a1 a2 _ (mem_ball_zero_iff.2 w087246)
    rw [w560602 _ w056380, sub_zero] at this
    refine w318824 i0 z ((pow_le_pow_left₀ (div_nonneg zero_le_one (by linarith)) ?_ c).trans (pow_le_pow_right₀ (by linarith)
      (by omega))) (w203570 this)
    have k : ‖qParam m I‖ * (1 / m + 1) ≤ 1 := by
      rw [norm_qParam, I_im, mul_one]
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← add_div]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_gt_three]) m1.le)
    rw [div_add_one m1.ne', ← mul_div_assoc, div_le_one m1] at k
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine ⟨(un _ T.1.1 ((‖β I‖ + (m + 2) ^ (6 * c) + 2) ^ c') (6 * c * c') w748634 fun n => ?_).1, fun h => (w855738 h).imp fun _ h => h.1,
    rc, p I w056380 ▸ E m, fun b hb => ?_⟩
  · have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have m1 : (0 : ℝ) ≤ m := m.cast_nonneg
    have n1 : (1 : ℝ) ≤ (n + 1) ^ (6 * c) := one_le_pow₀ (by linarith)
    have w570428 : (0 : ℝ) ≤ (m + 2) ^ (6 * c) := by positivity
    have w074350 := norm_nonneg (β I)
    have w809400 := le_mul_of_one_le_right (show 0 ≤ ‖β I‖ + (m + 2) ^ (6 * c) + 2 by positivity) n1
    rw [pow_mul _ (6 * c), ← mul_pow]
    refine ((((((he _ i0).2 _ (mp (w645110 _ w056380 _))).2 _ (E (n * m))).2 _ (le_trans (by linarith) w809400) ?_
      (le_trans (by linarith) w809400)).2 _ (T ^ n).2 (w857491 n I w056380)).1 :)
    calc _ ≤ (((m : ℝ) + 2) * (n + 1)) ^ (6 * c) := pow_le_pow_left₀ (by positivity) (by push_cast; nlinarith) _
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · obtain ⟨b', h1, h2⟩ := w855738 (rc ⟨‖b‖ + 1, ((hb.2.norm.eventually_lt_const (lt_add_one _)).mono fun y h =>
      ⟨1, one_mem _, by rw [v834731]; exact h.le⟩).frequently⟩)
    exact tendsto_nhds_unique h1.2 hb.2 ▸ h2
theorem w740368 (c₁ C c₀ : ℕ) : w236842 (fun _ : True => w712394 c₁ C c₀) (3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀) := by
  refine fun X hX => ⟨?_, ?_⟩
  · have h1 : ((3 * (C + 3) : ℕ) : ℝ) ≤ X ^ (3 * (C + 3)) :=
      le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := 3 * (C + 3))).le) (pow_le_pow_left₀ zero_le_two hX _)
    push_cast at h1
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
    rw [← mul_assoc, pow_add X (3 * (C + 3)), pow_mul X (c₁ + 1)]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · refine le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have h1 : 1 ≤ X ^ c₁ := one_le_pow₀ (by linarith)
    have h2 : X + 1 ≤ X ^ 2 := by nlinarith
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (zero_le_one.trans h1)]
theorem w893495 (w258432 : v783488.w106873) (ind : w810138.w527224.w226838) (bp : w236842 (fun h : w810138.w527224.w380002 => h) c₁) (short : w507504 C) (ch : w399838.H.w047042 D c₂)
    (hf : w572122 D c₃) (w905648 : w416465 D c₄) (hc : w236842 (fun _ : True => w712394 c₁ (c₂ * (C + 1) + c₃ + 2 * c₄ + C) c₀) c) :
    w053434 D c₀ c := by
  classical
  refine fun g R d e _ _ X h S Γ hX w240261 hz hS hcon h4 hO hA => ?_
  have hH := w055503 hS
  obtain ⟨n1, w570428⟩ := hc X hX
  obtain ⟨r, ε, a, o, Δ, hr, hε, w713276, hD, ho, hfin, hnon, hcard, hsep, w775088⟩ :=
    bp d h X hX w240261 (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := w713276 a (mem_ball_self hε) I w056380
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have w722820 : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, w112801, hc0, hR, hk, w706694, hgen, hrep⟩ := short _ _ e _ Δ S Γ _ o _ (X ^ (c₁ + 1)) hS hcon.isPreconnected hD ho
    hfin hnon hsep (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg w722820))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (w258432 _ _ e _ S Γ hS hcon.nonempty _ hb)
  have w625366 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  obtain ⟨V, n1, w774620, hV2, hV4, w106164⟩ : ∃ V, 3 * V ≤ X ^ c ∧ (k : ℝ) ≤ V ∧ c₂ * ((k : ℝ) + 1) + c₃ ≤ V ∧ c₄ * (X + 1) ≤ V ∧
      X + X ^ c₁ ≤ V := by
    refine ⟨_, n1, ?_⟩
    generalize (X ^ (c₁ + 1)) ^ 3 = Z at w625366 hk
    have z : 1 ≤ Z := by linarith
    have a1 : c₂ * ((k : ℝ) + 1) ≤ c₂ * ((C + 1) * Z) := mul_le_mul_of_nonneg_left (by linarith) c₂.cast_nonneg
    have a2 : (c₃ : ℝ) ≤ c₃ * Z := le_mul_of_one_le_right c₃.cast_nonneg z
    have a3 : c₄ * (X + 1) ≤ c₄ * (2 * Z) := mul_le_mul_of_nonneg_left (by linarith) c₄.cast_nonneg
    have p1 : 0 ≤ c₂ * ((C + 1) * Z) := by positivity
    have p2 : 0 ≤ c₃ * Z := by positivity
    have w042049 : 0 ≤ c₄ * (2 * Z) := by positivity
    have w182631 : 0 ≤ C * Z := by positivity
    push_cast
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  generalize X ^ c = W at n1 w570428 ⊢
  have hV0 := (Real.exp_pos V).le
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have w657596 : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have w809222 : (2 : ℝ) ^ (c₂ * (k + 1)) * 2 ^ c₃ ≤ Real.exp V := by
    rw [← pow_add, ← one_add_one_eq_two]; exact w919658 zero_le_one (by push_cast; linarith)
  have hm : ∀ p ∈ S, ∀ j, R.pt j p.2.1 ∈ D.X := fun p hp j => (R.mem j _ (hH p hp)).1
  have hact : ∀ p ∈ S, ∀ γ j, R.pt j (w177209 γ p.2.1) = v089970 (R.ρ j γ).1 (R.pt j p.2.1) := fun p hp γ j => (R.mem j _ (hH p hp)).2 γ
  have hch : ∀ a', w175802 v393366 k a₀ a' → ∀ j, Eqv D (2 ^ (c₂ * (k + 1))) (R.pt j (a₀.β 0)) (R.pt j (a'.β a'.c)) := fun a' s j =>
    hc0 ▸ ((ch g R k a₀ w112801).1 a' s).2 _ (mem_closedBall_self (half_pos ((ch g R k a₀ w112801).1 a' s).1.1).le) j
  obtain ⟨w545084, h₀⟩ := w706694 0 (mem_ball_self w112801.1)
  obtain ⟨ε', hε', w752278⟩ := w305471 hS hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have w473951 := w713276 y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : w617739 r y I ∈ ball (w617739 r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨w285666, w751357⟩ := w059037 _ d e _ S Γ X r y hS hO w473951
  obtain ⟨T₀, hT₀, hTS, w795275⟩ := hO (w617739 r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, v782116 S r y β ∧ β I = w468274 γ (T₀.equivFin.symm i).1 ∧
      ∀ j, Eqv D (Real.exp V) (R.pt j (a₀.β 0)) (R.pt j (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', a'', hq', w747348, w583709, t, w462446, w810668⟩ := w752278 _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := w285666 I w056380 _ (hS.w050415 γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, fun j => ?_⟩
    have e2 := hch a' hst j
    have w033666 := w829259 (R.ρ j γ) (hf g R a'' w747348 t w462446 j)
    rw [w583709, w810668, ← hact _ hq', ← hact _ hq, ← e0] at w033666
    rw [e1]
    exact w318824 (hm _ h₀ j) (hm _ (hS.w050415 γ hγ _ hq) j) w809222 (w149456 (by positivity) (by positivity) e2 w033666)
  choose β γ hγ hβ w800312 w152810 using h1
  have h2 := fun i => (w751357 _ (hβ i)).2
  choose w443008 T hT hp0 hpX hper using h2
  have hM := fun i j => w905648 (w443008 i) (fun u => R.pt j (β i u).1) (R.ρ j (T i)) (fun u hu => hm _ ((hβ i).2 u hu) j)
    ((R.w464246 j).comp (w768494 (hβ i).1) fun u hu => hH _ ((hβ i).2 u hu)) (hp0 i) (h4 _ (hT i) j) fun u hu => by
      beta_reduce
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) (T i) j
  have hs₀ : ∀ j, R.pt j (a₀.β 0) ∈ D.X := hm _ h₀
  refine ⟨r, y, T₀.card, β, w443008, fun i => ⟨T i, hT i⟩, _, a₀,
    ⟨hind, hr, w473951, hT₀, hβ, fun β' hβ' => ?_, w285666, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => (hM i j).1, fun i j => (hM i j).2.1, fun i j => (hM i j).2.2.1⟩,
    ⟨by linarith, ⟨hS, hcon⟩, h4, hgen, ⟨w112801, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, fun t ht =>
      (w706694 t ht).elim fun _ h => ⟨_, h, rfl⟩⟩, ⟨k, by linarith, fun δ hδ => hδ⟩, fun δ hδ j => ?_, fun m Q hQ w710219 hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I w056380
    obtain ⟨δ, hδ, hmem⟩ := w795275 _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (w751357 _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [w800312, Equiv.symm_apply_apply, ← w559825 _ _ _ (hH _ hq), w408542 _ _ (hH _ hq)]
  · have e2 : Eqv D _ _ (R.pt j (w177209 δ.1 (a₀.β a₀.c))) := hch _ hδ j
    rw [hc0, hact _ h₀] at e2
    exact w318824 (hs₀ j) (w893910 _ (hs₀ j)) ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ one_le_two)).trans
      (w809222.trans (Real.exp_le_exp.2 (by linarith)))) e2
  · obtain ⟨ξ, hξ⟩ := w706694 ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨N, a1, a3⟩ := (hA _ (by linarith) _ hξ (w775088 m Q hQ w710219)).1
    exact ⟨N, a1, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := w775088 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, m, hα⟩ := (hA _ hx0 _ h₀ this).2
    exact ⟨⟨α, m⟩, hα.trans (Real.exp_le_exp.2 w570428)⟩
  · have w939158 := hm _ ((hβ i).2 I w056380) j
    have hp : ((w443008 i : ℝ) + 2) ^ c₄ ≤ Real.exp V := by
      rw [← one_add_one_eq_two, ← add_assoc]
      exact w919658 (by positivity) ((mul_le_mul_of_nonneg_left (by linarith [hpX i]) c₄.cast_nonneg).trans hV4)
    exact ⟨w318824 (hs₀ j) (w893910 _ (hs₀ j)) hVW (w149456 (by positivity) hV0 (w149456 hV0 hV0 (w152810 i j) (w318824 w939158
      (w893910 _ w939158) hp (hM i j).2.2.2.1)) (w829259 _ (w203570 (w152810 i j)))), fun b hb => w318824 (hs₀ j) hb.1 w657596
      (w149456 hV0 hV0 (w152810 i j) (w318824 w939158 hb.1 hp ((hM i j).2.2.2.2 b hb)))⟩
end w581521.w399875.w497977
