import P.M00774
import P.M46958
import P.M62361
import P.M53159
import P.M76014
set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex Filter Topology Metric w810138 w810138.w527224
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302)
open MvPolynomial (eval)

theorem w041851 (w266215 : w468798.w490032) (w909598 : w468798.w451262) (uniq : w312634) (w620623 : w527224.w976268) (move : w042696) (two : w300439) (w942729 : w481345) (ch : w722121)
    (R₀ : ℕ) (hR₀ : w299695.w524132 R₀) : ∃ C : ℕ, C ≤ w299695.E 2 R₀ ∧ ∀ (G G' : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
    (S : Set (w052118 G d e)) (Γ : Subgroup (w467740 G)) (b o : d → ℂ) (ρ Y R : ℝ) (f : w541248 G → w541248 G') (π : Γ →* w467740 G'),
    w925139 h S Γ → w726812 S Γ f π R → ‖b‖ + Real.exp (C * Y ^ 3) * ‖o‖ ≤ R → (w095070 h b o).Finite → (w095070 h b o).Nonempty →
    w615345 (w095070 h b o) ρ → 1 ≤ Y → ((w095070 h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → w080832 Y S Γ → (∃ q, (b, q) ∈ S) →
    (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (w628036 S b o Set.univ) (0, q) (0, q')) →
    ∃ (σ : ℂ → v996760 G e) (a : w901829 G') (k : ℕ), a.v014755 ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
      (∀ t, a.β t = f (σ t).1) ∧ (∀ t ∈ ball (0 : ℂ) a.R, (b + t • o, σ t) ∈ S ∧ ‖b + t • o‖ ≤ R) ∧
      Submonoid.closure {γ : Γ | w175802 v393366 k a (a.map (w177209 (π γ)))} = ⊤ ∧
      ∀ q, (b, q) ∈ S → ∃ γ : Γ, ∃ a', w175802 v393366 k a a' ∧ a'.β a'.c = w177209 (π γ) (f q.1) := by
  classical
  obtain ⟨C, k₁, two⟩ := two R₀ hR₀
  refine ⟨6 * C + 11, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 1) k₁)
    refine w299695.up (w299695.v791119 (k := 1) hR₀ ?_)
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun G G' d e _ _ h S Γ b o ρ Y R f π hc hf hR hP hn hsep hY w981415 hρ w168412 ⟨q₀, hq₀⟩ hj => ?_⟩
  clear k₁ hR₀
  have w321856 : w527224.w775528 h S := ⟨fun p hp => (hc.mem p hp).1, w909598 G d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := w502801 w266215 hc uniq w620623 b o hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ w628036 S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [w628036]
  let act := w992085 w266215 hc b o
  let el : w628036 S b o Set.univ → w901829 G' := fun p => ⟨p.1.1, infDist p.1.1 (w095070 h b o), fun t => f (σ p.1 t).1⟩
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
  have hK : (((2 * T.card + 1) * (2 * k₀ + 1) : ℕ) : ℝ) + 1 + Y ≤ (6 * C + 11) * Y ^ 3 := by
    have a2 : 1 ≤ Y ^ 2 := one_le_pow₀ hY
    have a3 : 1 ≤ Y ^ 3 := one_le_pow₀ hY
    have w560602 : Y ≤ Y ^ 3 := le_self_pow₀ hY three_ne_zero
    push_cast
    calc _ ≤ (3 * Y) * ((2 * C + 3) * Y ^ 2) + Y ^ 3 + Y ^ 3 := by gcongr <;> linarith
      _ = _ := by ring
  generalize (2 * T.card + 1) * (2 * k₀ + 1) = K at key hK
  obtain ⟨w979360, G2⟩ := key
  push_cast at hR ⊢
  let N : ℂ → ℝ := fun t => ‖t‖ + infDist t (w095070 h b o)
  have hM : 2 ^ K * Real.exp Y ≤ Real.exp ((6 * C + 11) * Y ^ 3) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show (K : ℝ) + Y ≤ _ by linarith))
    rw [Real.exp_add, ← Real.exp_one_pow]
    gcongr
    linarith [Real.add_one_le_exp 1]
  have w314287 : N 0 ≤ Real.exp Y := by
    obtain ⟨p, hp⟩ := hn
    have a1 := infDist_le_dist_of_mem (x := 0) hp
    rw [dist_comm, dist_zero_right] at a1
    have a2 : 1 / ρ ≤ Real.exp Y := by
      rw [div_le_iff₀ hsep.1]
      have := mul_le_mul_of_nonneg_left hρ (Real.exp_pos Y).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    simp only [N, norm_zero]
    linarith [(hsep.2.2.1 p hp).2]
  have nb : ∀ s, N s ≤ 2 ^ K * Real.exp Y → ∀ t ∈ ball s (infDist s (w095070 h b o)), ‖b + t • o‖ ≤ R := by
    intro s hs t ht
    rw [mem_ball, dist_eq_norm] at ht
    refine (norm_add_le _ _).trans (le_trans ?_ hR)
    rw [norm_smul]
    gcongr
    have := norm_sub_norm_le t s
    simp only [N] at hs
    linarith
  have ok : ∀ x : w628036 S b o Set.univ, N x.1.1 ≤ 2 ^ K * Real.exp Y → (el x).v014755 := fun x hx =>
    ⟨w965933 hP hn (H1 _ x.2).1.1.1, hf.w464246.comp (w768494 (H1 _ x.2).2.2.2.1) (Set.mapsTo_univ _ _),
      fun t ht => hf.mem _ ((H1 _ x.2).2.1 t ht) (nb _ hx t ht)⟩
  have up : ∀ k ≤ K, (2 : ℝ) ^ k * Real.exp Y ≤ 2 ^ K * Real.exp Y := fun k hk => by gcongr; exact one_le_two
  have chain : ∀ k ≤ K, ∀ y, w175802 r k f₀ y → N y.1.1 ≤ 2 ^ k * Real.exp Y ∧ w175802 v393366 k (el f₀) (el y) := by
    intro k
    induction k with
    | zero => intro _ y hy; rw [← w575020.1 hy]; exact ⟨by simpa using w314287, w575020.2 rfl⟩
    | succ k ih =>
      intro hk y hy
      obtain ⟨x, a1, a2⟩ := w879376.1 hy
      obtain ⟨a3, w560602⟩ := ih (by omega) x a1
      have w531508 := (lipschitz_infDist_pt (w095070 h b o)).dist_le_mul x.1.1 y.1.1
      rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul] at w531508
      have w142267 : N y.1.1 ≤ 2 ^ (k + 1) * Real.exp Y := by
        have w747348 := a2.1.2.2
        have w583709 := min_le_left (infDist x.1.1 (w095070 h b o)) (infDist y.1.1 (w095070 h b o))
        have w462446 := norm_sub_norm_le y.1.1 x.1.1
        rw [norm_sub_rev] at w462446
        have w810668 : 0 ≤ infDist x.1.1 (w095070 h b o) := infDist_nonneg
        simp only [N] at a3 ⊢
        rw [pow_succ]
        linarith [(abs_le.1 w531508).1, norm_nonneg x.1.1]
      exact ⟨w142267, w879376.2 ⟨_, w560602, ok x (a3.trans (up k (by omega))), ok y (w142267.trans (up _ hk)), a2.1.2.2, w531508,
        fun t ht => congrArg (fun q : v996760 G e => f q.1) (((H1 _ x.2).2.2.1 _ a2).2.1 ht)⟩⟩
  have last : ∀ (γ : Γ) x, w175802 r K f₀ (γ • x) → w175802 v393366 (K + 1) (el f₀) ((el x).map (w177209 (π γ))) := by
    intro γ x a
    obtain ⟨a1, a2⟩ := chain K le_rfl _ a
    refine w879376.2 ⟨_, a2, (ch G' 0 _ (ok _ a1)).2.1 _ rfl rfl fun t ht => ?_⟩
    have a3 := hf.w163620 γ _ ((H1 _ x.2).2.1 t ht)
    have w560602 : σ (x.1.1, w468274 γ.1 x.1.2) t = w468274 γ.1 (σ x.1 t) := (H1 _ x.2).2.2.2.2 γ.1 γ.2 ht
    show f (σ (x.1.1, w468274 γ.1 x.1.2) t).1 = w177209 (π γ) (f (σ x.1 t).1)
    rw [w560602]
    exact a3
  have w966260 : N f₀.1.1 ≤ 2 ^ K * Real.exp Y := w314287.trans (by simpa using up 0 (Nat.zero_le _))
  refine ⟨σ f₀.1, el f₀, K + 1, ok _ w966260, rfl, ?_, ?_, fun _ => rfl,
    fun t ht => ⟨(H1 _ f₀.2).2.1 t ht, nb _ w966260 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; linarith
  · exact eq_top_iff.2 (w979360.symm.le.trans (Submonoid.closure_mono fun γ hγ => last γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ, _, last γ _ a, congrArg (fun x : v996760 G e => w177209 (π γ) (f x.1)) (H1 _ ((fib _).2 hq)).1.2⟩

theorem w544529 (w266215 : w468798.w490032) (w258432 : w468798.w106873) (w909598 : w468798.w451262) (w684294 : w468798.w526187) (uniq : w312634) (w620623 : w527224.w976268)
    (move : w042696) (two : w300439) (w942729 : w481345) (w454045 : w123512) (w425815 : w613543) (w261685 : w614027) (w158765 : w758923) (w180622 : w231960) (ch : w722121)
    (ind : w226838) (bp : w667563) : w778705 := by
  classical
  intro R₀ hR₀
  obtain ⟨c₁, k₁, bp⟩ := bp R₀ hR₀
  obtain ⟨C, k₂, short⟩ := w041851 w266215 w909598 uniq w620623 move two w942729 ch R₀ hR₀
  obtain ⟨c, k₃, hc⟩ := w458856 c₁ C 0
  refine ⟨c, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 2) k₁)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 2) k₂)
    refine w299695.up (w299695.v791119 (k := 2) hR₀ ?_)
    rw [k₃]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun G G' d e _ _ X h S Γ f π hX w240261 hz hS hcon hO hf => ?_⟩
  clear k₁ k₂ k₃ hR₀
  obtain ⟨n1, -⟩ := hc X hX
  obtain ⟨r, ε, a, o, D, hr, hε, w713276, hD, ho, hfin, hnon, hcard, hsep, w775088⟩ :=
    bp d h X hX w240261 (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := w713276 a (mem_ball_self hε) I w056380
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have w722820 : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  have w625366 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have w234689 : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  generalize X ^ (c₁ + 1) = Y at hXY w722820 w625366 w234689 n1
  generalize X ^ c = W at n1 hf ⊢
  have nb : ‖w617739 r a I‖ ≤ Real.exp Y := by
    have := w073158 (w775088 0 1 one_pos zero_le_one)
    simp only [Nat.cast_zero, zero_div, zero_smul, add_zero, Nat.cast_one, Real.log_one] at this
    exact this.trans (Real.exp_le_exp.2 w722820)
  have no : ‖o‖ ≤ 2 * Real.exp Y := by
    have := w073158 (w775088 1 1 one_pos le_rfl)
    simp only [Nat.cast_one, div_one, one_smul, add_zero, Real.log_one] at this
    have a1 := norm_sub_le (w617739 r a I + o) (w617739 r a I)
    rw [add_sub_cancel_left] at a1
    linarith [Real.exp_le_exp.2 w722820]
  have w223984 : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  have y2 : 1 ≤ Real.exp (C * Y ^ 3) := Real.one_le_exp w234689
  have w501625 : 3 * (Real.exp (C * Y ^ 3) * Real.exp Y) ≤ Real.exp W := by
    refine le_trans ?_ (Real.exp_le_exp.2 (show 2 + (C * Y ^ 3 + Y) ≤ W by linarith))
    rw [Real.exp_add, Real.exp_add]
    gcongr
    linarith [Real.add_one_le_exp 2]
  have w822701 : Real.exp Y ≤ Real.exp (C * Y ^ 3) * Real.exp Y := le_mul_of_one_le_left (by linarith) y2
  have w372155 : ‖w617739 r a I‖ + 1 ≤ Real.exp W := by linarith
  obtain ⟨σ, a₀, k, w112801, hc0, hR, hk, w295981, w706694, hgen, hrep⟩ := short _ _ _ e _ S Γ _ o _ Y _ f π hS hf
    (by nlinarith [mul_le_mul_of_nonneg_left no (zero_le_one.trans y2)]) hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg w722820))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (w258432 _ _ e _ S Γ hS hcon.nonempty _ hb)
    (w581718 w266215 hS w909598 w454045 w425815 w261685 hcon.isPreconnected hD ho)
  have w186242 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have w809222 := (w943831 k 0 W (by linarith) (by simp; linarith)).1
  have h₀ : a₀.β 0 ∈ w624951 G' := w112801.2.2 (by rw [hc0]; exact mem_ball_self w112801.1)
  obtain ⟨ε', hε', w752278⟩ := w426365 w266215 hS w158765 hf hb w372155
  obtain ⟨y, hy, hind⟩ := ind d a (min ε (min ε' 1)) (lt_min hε (lt_min hε' one_pos))
  have w473951 := w713276 y (ball_subset_ball (min_le_left _ _) hy)
  have hya : dist y a < min ε' 1 := lt_of_lt_of_le hy (min_le_right _ _)
  have hyb : w617739 r y I ∈ ball (w617739 r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_left _ _))
  have w815496 : ∀ u ∈ v017302, ‖w617739 r y u‖ ≤ Real.exp W := by
    intro u hu
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos W).le).2 ?_
    rintro (_ | i)
    · have a1 : ‖(r : ℂ) * ex I‖ ≤ Real.exp Y := (norm_le_pi_norm (w617739 r a I) none).trans nb
      show ‖(r : ℂ) * ex u‖ ≤ _
      rw [norm_mul, w023310, Complex.norm_real, Real.norm_of_nonneg hr.le] at a1 ⊢
      have hu' : 0 < u.im := hu
      have a2 : Real.exp (-(2 * Real.pi * u.im)) ≤ Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8 := by
        rw [← Real.exp_add, I_im]
        exact Real.exp_le_exp.2 (by nlinarith [Real.pi_le_four, Real.pi_pos])
      calc _ ≤ r * (Real.exp (-(2 * Real.pi * I.im)) * Real.exp 8) := by gcongr
        _ ≤ Real.exp Y * Real.exp 8 := by rw [← mul_assoc]; gcongr
        _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    · have a1 : ‖a i‖ ≤ ‖w617739 r a I‖ := norm_le_pi_norm (w617739 r a I) (some i)
      have a2 := (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hya (min_le_right _ _))
      rw [dist_eq_norm] at a2
      show ‖y i‖ ≤ _
      linarith [norm_sub_norm_le (y i) (a i)]
  obtain ⟨w285666, w751357⟩ := w159904 w266215 w684294 uniq hS hO w473951
  obtain ⟨T₀, hT₀, hTS, w795275⟩ := hO (w617739 r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, v782116 S r y β ∧ β I = w468274 γ (T₀.equivFin.symm i).1 ∧
      ∀ (G'' : ℕ) (F : w541248 G' → w541248 G''), AnalyticOnNhd ℂ F (w624951 G') → Set.MapsTo F (w624951 G') (w624951 G'') →
        Eqv (Real.exp W) (sym (F (a₀.β 0))) (sym (F (f (β I).1))) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', w694113⟩ := w752278 _ hyb _ hq
    obtain ⟨γ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := w285666 I w056380 _ (hS.w050415 γ.1 γ.2 _ hq)
    refine ⟨β, γ.1, γ.2, hβ, e1, fun G'' F hF hF' => ?_⟩
    obtain ⟨_, -, E2⟩ := w180622 G''
    have m1 : f (w468274 γ.1 q').1 ∈ w624951 G' :=
      hf.mem (w617739 r a I, w468274 γ.1 q') (hS.w050415 γ.1 γ.2 _ hq') (show ‖w617739 r a I‖ ≤ _ by linarith)
    have w066881 : f (β I).1 ∈ w624951 G' := hf.mem _ (hβ.2 I w056380) (w815496 I w056380)
    obtain ⟨w802905, w538570⟩ := ((ch _ k a₀ w112801).1 a' hst).2.2 G'' F hF hF'
    have e2 : Eqv (2 ^ k) (sym (F (a₀.β a₀.c))) (sym (F (a'.β a'.c))) := ((ch _ k _ w802905).1 _ w538570).2.1
    have w727708 : f (w468274 γ.1 q').1 = w177209 (π γ) (f q'.1) := hf.w163620 γ (w617739 r a I, q') hq'
    rw [hc0, e0, ← w727708] at e2
    have w033666 := w694113 γ.1 γ.2 G'' F hF hF'
    rw [← e1] at w033666
    have w574061 := (((E2 _ (hF' h₀)).2.2.2 _ (hF' m1)).2 _ w186242 e2).2.2.1 3 _ zero_le_three w033666
    exact (((E2 _ (hF' h₀)).2.2.2 _ (hF' w066881)).2 _ (by linarith) w574061).2.1 _ w809222
  choose β γ hγ hβ w800312 w152810 using h1
  have h2 := fun i => (w751357 _ (hβ i)).2
  choose w443008 T hT hp0 hpX hper using h2
  refine ⟨r, y, T₀.card, β, w443008, fun i => ⟨T i, hT i⟩, _, _, o, σ, a₀, k,
    ⟨hind, hr, w473951, hT₀, hβ, fun β' hβ' => ?_, w285666, fun i => ⟨hp0 i, hpX i, hper i⟩⟩, w815496, by linarith, w112801, hc0,
    le_trans (Real.exp_le_exp.2 (by linarith)) hR, w295981, w706694,
    fun m Q hQ hm => w975957 (w775088 m Q hQ hm) (by linarith), hgen, by linarith, fun _ h => h, w152810⟩
  have hq := hβ'.2 I w056380
  obtain ⟨δ, hδ, hmem⟩ := w795275 _ hq
  refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
    (w751357 _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
  rw [w800312, Equiv.symm_apply_apply, ← w087965 w266215 hS _ hδ hq, w373085 w266215 hS (Γ.mul_mem (hγ _) hδ) hq]

open w810138.w954241
open w228282.w642562.w641763 (w905812 w431217 w825537)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w740191 {g r R₀ : ℕ} (hR₀ : w299695.w524132 R₀) (hg : g ≤ R₀) (hr : r ≤ R₀) : w387038 (g + g + (r + r)) (w299695.E 1 R₀) :=
  ⟨hR₀.E 1, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 hg)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 hr)
    refine w299695.up (w299695.v791119 (k := 0) hR₀ ?_)
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 hg)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 hr)
    refine w299695.up (w299695.v791119 (k := 0) hR₀ ?_)
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done))⟩

set_option maxHeartbeats 1000000 in
theorem w893495 (en : w571978) (l1 : v804937) (w079641 : v972529) (w924829 : w311857) (w367541 : w468798.w153466) (w030712 : w468798.w710860) (w266215 : w468798.w490032) (w271599 : w166321) (w437290 : w468798.w522359) (ht : w330708)
    (w824431 : w468798.w961996) (mon : w468798.w776300) (w350338 : w468798.w455217) (w180622 : w231960) (ch : w722121) (w905648 : w660163) (w066881 : w867821) (w894543 : w907858) (w258653 : w781981)
    (w021248 : w363719) (w616381 : w778705) (w866571 : w063082) (w902116 : w825537) : w299911 := by
  intro g r c₀ d _ R₀ hR₀ hg₀ hr₀ k₀ _
  have hF₀ := w740191 hR₀ hg₀ hr₀
  obtain ⟨c₁, k₁, w616381⟩ := w616381 R₀ hR₀
  obtain ⟨c₂, k₂, g2⟩ := N.w946252 l1 w079641 w066881 w894543 w258653 g r _ (hF₀.mono (by omega))
  obtain ⟨c₃, k₃, w731638⟩ := N.w946252 l1 w079641 w066881 w894543 w258653 (g + g) (r + r) _ hF₀
  obtain ⟨c₄, k₄, w902116⟩ := w902116 (g + g) (r + r) c₀ _ hF₀ (w299695.w718892 1 k₀)
  obtain ⟨C, w405401, hC, w601501⟩ := N.w846879 w079641 en (g + r) _ (hF₀.mono (by omega))
  rw [w299695.w579519] at w405401
  obtain ⟨c, w020633, hc⟩ := N.w490098 c₀ c₁ (c₂ + c₃ + 1) c₄ C (w299695.E 31 R₀) (hR₀.E 31) (w299695.w718892 31 k₀) (w299695.up k₁) (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 2) (w732858 k₂))
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 2) (w732858 k₃))
    refine w299695.up (w299695.v791119 (k := 2) hR₀ ?_)
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done))
    (w299695.up (w732858 k₄)) (zero_le_one.trans hC) (w299695.w956890 w405401)
  refine ⟨c, w299695.up (w732858 w020633), fun X e _ h S Γ ρ hX hz w321856 => ?_⟩
  clear k₀ k₁ k₂ k₃ k₄ w405401 w020633 hF₀ hg₀ hr₀ hR₀
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨⟨π, hF⟩, ⟨π₂, hπ₂, hF₂⟩, w295639⟩ := w197635 w321856 w079641 w924829 w367541 w030712 w266215 w271599 w437290 ht w824431 mon w350338 w066881 w894543 w021248 w866571
  have hW : (1 : ℝ) ≤ X ^ c₁ := one_le_pow₀ (by linarith)
  obtain ⟨lam, w605702⟩ : ∃ lam : ℝ, lam = X * X ^ c₁ := ⟨_, rfl⟩
  have w974735 := fun p (hp : p ∈ S) => w427864 w321856 w894543 w021248 hp hW
  obtain ⟨s, y, n, β, w443008, T, A, b, o, σ, a, k, P0, w815496, w300802, w112801, hc0, hR, w295981, w706694, w775088, hgen, hk, hch, hE⟩ :=
    w616381 _ _ d e X h S Γ (w166090 (g := g + g) (r := r + r) (lam + 1)) Γ.subtype hX' w321856.size hz w321856.w511153 w321856.conn w321856.w312549
      ⟨fun _ _ => analyticAt_id.add analyticAt_const, fun p hp h2 => show sym _ ∈ w499241 _ by
        rw [w408622, w605702]; exact w749539 (w321856.w683382 p hp).1 (w219098 (w974735 p hp h2).1), fun γ p hp => by
        show _ = w074208 (v089970 γ.1.1 (sym (w166090 (g := g + g) (r := r + r) (lam + 1) p.2.1)))
        rw [w408622, up, (w117055 w079641 w066881 w894543 (w680749 w321856 w021248 γ) (w321856.w683382 p hp).1).2.2 _ (w408640 _)]
        rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = _ := ⟨_, rfl⟩
  replace hc := hc X Y hX' hY
  rw [← w605702] at w974735 hY
  have w702372 : 0 ≤ lam := by rw [w605702]; positivity
  clear w605702
  generalize (X : ℝ) ^ c₁ = W at *
  have v0 : 0 ≤ (X + W) ^ c₀ := by positivity
  obtain ⟨V₀, hV⟩ : ∃ V₀ : ℝ, V₀ = (X + W) ^ c₀ + lam + 1 := ⟨_, rfl⟩
  rw [← hV] at hY
  push_cast at hY
  have v2 : 0 ≤ c₂ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have v3 : 0 ≤ c₃ * V₀ := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have w253539 : 0 ≤ Y ^ c₄ := pow_nonneg (by linarith) _
  have w583709 : 2 ≤ Real.exp V₀ := by linarith [Real.add_one_le_exp V₀]
  have w283160 : |lam + 1| ≤ Real.exp V₀ := by rw [abs_of_nonneg (by linarith)]; linarith [Real.add_one_le_exp V₀]
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Real.exp (W + 2 * X + 2) := ⟨_, rfl⟩
  have w456038 : 1 ≤ K := hK ▸ Real.one_le_exp (by linarith)
  have w450000 : 0 ≤ K := by linarith
  have w475049 : 1 ≤ K * K := one_le_mul_of_one_le_of_one_le w456038 w456038
  have w304212 : 1 ≤ K * K * (K * K) := one_le_mul_of_one_le_of_one_le w475049 w475049
  have w535527 : Real.exp W ≤ K := hK ▸ Real.exp_le_exp.2 (by linarith)
  have fin : C * Real.exp V₀ ^ c₂ * (K * K * (K * K)) ≤ 2 ^ X ^ c := by
    refine le_trans ?_ (w422105 (t := C + c₂ * V₀ + 4 * (W + 2 * X + 2)) (by push_cast; linarith))
    rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, hK, ← Real.exp_add, ← Real.exp_add]
    gcongr
    · linarith [Real.add_one_le_exp C]
    · linarith
  let F : Bool → w541248 (w354531 g r) → w541248 (g + r) := fun j v => w086876 (w899098 j) (w166090 (g := g + g) (r := r + r) (lam + 1) v)
  have sF : ∀ j v, sym (F j v) = up (lam + 1) (w210497 j v) := fun j v => by
    simp only [F]; rw [w065360, w408622, w569490]; rfl
  have cF : ∀ j v, F j v = w074208 (up (lam + 1) (w210497 j v)) := fun j v => by rw [← sF, ((w367541 _).2.1 _).1]
  have w020604 : ∀ j v, AnalyticAt ℂ (F j) v := fun j v => (w896008 _ _).comp (analyticAt_id.add analyticAt_const)
  have mF : ∀ p ∈ S, ‖p.1‖ ≤ Real.exp W → ∀ j, up (lam + 1) (w210497 j p.2.1) ∈ w499241 (g + r) := fun p hp h2 j =>
    w749539 (w863286 w321856 w021248 hp j) (w219098 ((w974735 p hp h2).2 j))
  have w772004 : ∀ p ∈ S, ∀ (γ : Γ) j, up (lam + 1) (w210497 j (w177209 γ.1 p.2.1)) = v089970 (ρ j γ).1 (up (lam + 1) (w210497 j p.2.1)) :=
    fun p hp γ j => by
      rw [w372009 w321856 w266215 w021248 γ hp, up, up, (w117055 w079641 w066881 w894543 ((w321856.grp γ).2.2 j) (w863286 w321856 w021248 hp j)).2.2 _ (w408640 _)]
  have w236181 : ∀ i, ∀ u ∈ v017302, (w617739 s y u, β i u) ∈ S := fun i => (P0.w059037 i).2
  have hM := fun i j => w905648 (g + r) (w443008 i) (fun u => F j (β i u).1) (ρ j (T i))
    (fun u hu => (w020604 j _).comp (w768494 (P0.w059037 i).1 u hu))
    (fun u hu => show sym _ ∈ w499241 _ by rw [sF]; exact mF _ (w236181 i u hu) (w815496 u hu) j) (P0.w443008 i).1 (w467776 w321856 j _)
    fun u hu => by
      rw [(P0.w443008 i).2.2 u hu, w177209, sF, cF]
      exact congrArg w074208 (w772004 _ (w236181 i u hu) (T i) j)
  obtain ⟨h₀, n₀⟩ := w706694 0 (mem_ball_self w112801.1)
  have r₀ := w775088 0 1 one_pos zero_le_one
  rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at r₀
  choose α hα w962674 using (w321856.w365333 W (by linarith) _ h₀ r₀).2
  replace w962674 : ∀ j, w488775 (Real.exp V₀) (w779923 (v089970 (α j).1 (w210497 j (σ 0).1))) := fun j =>
    w006661 (w962674 j) (Real.exp_le_exp.2 (by linarith))
  have m₀ : ∀ j, w210497 j (σ 0).1 ∈ w982834 g r := w863286 w321856 w021248 h₀
  have s₀ : ∀ j, up (lam + 1) (w210497 j (σ 0).1) ∈ w499241 (g + r) := mF _ h₀ n₀
  have f₀ := fun j => g2 _ (m₀ j) lam _ (α j) (hα j) w583709 w283160 ((w974735 _ h₀ n₀).2 j) (w962674 j)
  have w286769 : ∀ i j (κ : w467740 (g + r)), Eqv (K * K * (K * K)) (up (lam + 1) (w210497 j (σ 0).1))
      (v089970 κ.1 (up (lam + 1) (w210497 i (σ 0).1))) → w488775 (2 ^ X ^ c) (α j * κ * (α i)⁻¹).1 := fun i j κ a =>
    w006661 (w601501 _ (s₀ i) _ (s₀ j) _ _ κ _ _ w304212 (f₀ i) (f₀ j) a) fin
  have w237090 : ∀ i j, up (lam + 1) (w210497 j (β i I).1) ∈ w499241 (g + r) := fun i => mF _ (w236181 i I w056380) (w815496 I w056380)
  have e1 : ∀ i j, Eqv K (up (lam + 1) (w210497 j (σ 0).1)) (up (lam + 1) (w210497 j (β i I).1)) := fun i j => by
    have := hE i _ (w086876 (w899098 j)) (fun v _ => w896008 _ v) (w014087 (w815024 j))
    rw [w295981] at this
    refine w554892 ?_ (s₀ j) (w237090 i j) w535527
    rw [← sF, ← sF]; exact this
  have w374330 : ∀ i, (w443008 i : ℝ) ^ 2 + 4 ≤ K := fun i =>
    hK ▸ (w943831 0 (w443008 i) _ (by push_cast; linarith) (by linarith [(P0.w443008 i).2.1])).2
  have e2 : ∀ i j b, w113782 (fun u => w210497 j (β i u).1) b → up (lam + 1) b ∈ w499241 (g + r) ∧
      Eqv (K * K) (up (lam + 1) (w210497 j (σ 0).1)) (up (lam + 1) b) := fun i j b hb => by
    obtain ⟨a1, a2⟩ := w032607 lam hb fun u hu => (w974735 _ (w236181 i u hu) (w815496 u hu)).2 j
    have := (hM i j).2.2.2.2.2 (w074208 (up (lam + 1) b)) ⟨show sym _ ∈ w499241 _ by rwa [w809892 a1.1], by
      simpa only [cF] using a2⟩
    rw [sF, w809892 a1.1] at this
    exact ⟨a1, w104452 (e1 i j) (w554892 this (w237090 i j) a1
      (le_trans (by nlinarith [sq_nonneg ((w443008 i : ℝ) - 2)]) (w374330 i))) w450000 w450000⟩
  obtain ⟨δ, hδ, -, w865852⟩ := (w021248 g r g r).2.1 _ _ (hα false) (hα true)
  have w750049 : ∀ p ∈ S, v089970 δ.1 (sym p.2.1) = w228578 (v089970 (α false).1 (w210497 false p.2.1)) (v089970 (α true).1 (w210497 true p.2.1)) :=
    fun p hp => by rw [← w865852 _ (w863286 w321856 w021248 hp false) _ (w863286 w321856 w021248 hp true), ← (w321856.w683382 p hp).2]
  have sh : ∀ t, w905812 (lam + 1) (a.β t) = sym (σ t).1 := fun t => by rw [w295981, w905812, w408622, v649987]
  obtain ⟨_, ⟨p, hp, rfl⟩, N, N', n1, w570428, w074350, w809400, w888237⟩ := w902116 Γ Γ.subtype π₂ ((fun p => sym p.2.1) '' S) A a (lam + 1) Y δ
    ⟨by linarith, w283160.trans (Real.exp_le_exp.2 (by linarith)), by rintro _ ⟨p, hp, rfl⟩; exact (w321856.w683382 p hp).1,
      fun γ => ⟨w680749 w321856 w021248 γ, hπ₂ γ⟩,
      by rintro γ _ ⟨p, hp, rfl⟩; exact ⟨_, w321856.w511153.w050415 γ.1 γ.2 p hp, w638894 w321856 w266215 γ hp⟩, hF₂, by
        rintro U hU _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ x hx
        obtain ⟨n, c, γ, H⟩ := w295639 p hp q hq
        rw [H x (hU x hx).1]
        exact sum_mem fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨_, U.sub_mem ((hU x hx).2 (γ i)) hx, rfl⟩),
      hgen, ⟨w112801, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR⟩, ⟨k, by linarith, hch⟩, fun m Q hQ hm hlt => by
        obtain ⟨hξ, -⟩ := w706694 ((m : ℂ) / Q) (by
          rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
        have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
        obtain ⟨N, a1, a2⟩ := (w321856.w365333 _ (by linarith) _ hξ (w775088 m Q hQ hm)).1
        rw [sh]
        exact ⟨⟨_, hξ, rfl⟩, N, a1, a2.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩⟩ hδ (by
      have a1 := (w117055 w079641 w066881 w894543 hδ (w321856.w683382 _ h₀).1).1
      have a2 := w731638 _ (w321856.w683382 _ h₀).1 lam _ δ hδ w583709 w283160 (w974735 _ h₀ n₀).1 (by
        rw [w750049 _ h₀] at a1 ⊢
        rw [((w021248 g r g r).1 _ _).2.2 a1]
        exact w585509 (Real.exp_pos _).le (w962674 false) (w962674 true))
      show w488775 _ (w040329 (sym (w177209 δ (a.β 0))))
      rw [w635917 w367541 δ _ (w112801.2.2 (by rw [hc0]; exact mem_ball_self w112801.1)), w295981, w408622]
      refine w006661 a2 ?_
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by linarith))
  refine ⟨s, y, n, β, w443008, T, π, A, α, ⟨P0.ind, P0.pos, P0.ne, P0.card, P0.w059037, P0.all, P0.w668957, P0.w443008,
    fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => ⟨fun ⟨B, hB⟩ => ?_, fun h1 => ?_⟩⟩, hF, hgen,
    fun j => ⟨hα j, fun γ hγ => ?_⟩, fun i κ b hκ h1 h2 => w286769 _ _ κ ?_, _, ⟨p, hp, rfl⟩, ?_, ?_, ?_⟩
  · have key := (hM i j).2.2.1 ((hM i j).2.2.2.1 ⟨max B (Real.exp V₀) ^ c₂,
      (hB.and_eventually (eventually_gt_atTop 0)).mono fun t ⟨⟨γ, hγ, a1⟩, ht⟩ => ⟨γ, ?_⟩⟩)
    · obtain ⟨b, w747348, w462446⟩ := key
      refine ⟨w905812 (lam + 1) b, w541258 (w370808 w747348) (w408640 _), ?_⟩
      refine (((w090512.add continuous_const).tendsto b).comp w462446).congr fun t => ?_
      show sym (F j _) + _ = _
      rw [sF, v649987]
    · have hu : (t : ℂ) * I ∈ v017302 := by simpa [v017302] using ht
      show w488775 _ (w040329 (sym (w177209 γ (F j (β i (t * I)).1))))
      rw [w635917 w367541 γ _ (show sym _ ∈  w499241 _ by rw [sF]; exact mF _ (w236181 i _ hu) (w815496 _ hu) j), sF]
      exact g2 _ (w863286 w321856 w021248 (w236181 i _ hu) j) lam _ γ hγ (le_max_of_le_right w583709) (le_max_of_le_right w283160)
        ((w974735 _ (w236181 i _ hu) (w815496 _ hu)).2 j) (w006661 a1 (le_max_left _ _))
  · have w785456 : ∀ v : w541248 (w354531 g r), sym (w086876 (w899098 j ∘ Fin.castAdd r) v) = v918804 (w210497 j v) := fun v => w065360 _ v
    obtain ⟨b, w747348, w462446⟩ := (w905648 g (w443008 i) (fun u => w086876 (w899098 j ∘ Fin.castAdd r) (β i u).1) 1
      (fun u hu => (w896008 _ _).comp (w768494 (P0.w059037 i).1 u hu))
      (fun u hu => show sym _ ∈ w499241 _ by rw [w785456]; exact (w863286 w321856 w021248 (w236181 i u hu) j).2) (P0.w443008 i).1
      (fun _ _ => by simp) fun u hu => by
        have a1 := congrArg v918804 (w372009 w321856 w266215 w021248 (T i) (w236181 i u hu) j)
        rw [(w117055 w079641 w066881 w894543 ((w321856.grp _).2.2 j) (w863286 w321856 w021248 (w236181 i u hu) j)).2.1, h1] at a1
        rw [(P0.w443008 i).2.2 u hu, w177209, w785456]
        exact congrArg w074208 a1).2.2.1 rfl
    exact ⟨sym b, w747348, ((w090512.tendsto b).comp w462446).congr fun t => w785456 _⟩
  · have a1 : Eqv (K * K * (K * K)) (up (lam + 1) (w210497 j (σ 0).1)) (v089970 (ρ j γ).1 (up (lam + 1) (w210497 j (σ 0).1))) := by
      rcases hγ with hγ | ⟨i, rfl⟩
      · obtain ⟨w802905, w538570⟩ := ((ch _ k a w112801).1 _ (hch γ hγ)).2.2 _ (w086876 (w899098 j)) (fun v _ => w896008 _ v)
          (w014087 (w815024 j))
        have a2 : Eqv (2 ^ k) (sym (w086876 (w899098 j) (a.β a.c))) (sym (w086876 (w899098 j) (w177209 γ.1 (a.β a.c)))) :=
          ((ch _ k _ w802905).1 _ w538570).2.1
        rw [w065360, w065360, w635917 w367541 _ _ (w112801.2.2 (mem_ball_self w112801.1)), hc0, w295981, w408622, w569490] at a2
        have a3 : v089970 γ.1.1 (up (g := g + g) (r := r + r) (lam + 1) (sym (σ 0).1)) =
            up (g := g + g) (r := r + r) (lam + 1) (sym (w177209 γ.1 (σ 0).1)) := by
          rw [w638894 w321856 w266215 γ h₀]
          exact (w117055 w079641 w066881 w894543 (w680749 w321856 w021248 γ) (w321856.w683382 _ h₀).1).2.2 _ (w408640 _)
        rw [a3, w569490] at a2
        have w560602 := (w943831 k 0 (W + 2 * X + 2) (by linarith) (by push_cast; linarith)).1
        have w531508 : (0 : ℝ) ≤ 2 ^ k := by positivity
        refine w554892 (κ := 2 ^ k) ?_ (s₀ j) (w875781 w079641 _ (s₀ j)).1 (by nlinarith)
        rw [← w772004 _ h₀ γ j]; exact a2
      · have a2 := (hM i j).2.2.2.2.1
        rw [sF] at a2
        exact w104452 (w104452 (e1 i j) (w554892 a2 (w237090 i j) (w875781 w079641 _ (w237090 i j)).1 (w374330 i)) w450000 w450000)
          (w195675 w180622 (w554892 (w136838 (e1 i j)) (w237090 i j) (s₀ j) (by nlinarith)) (w237090 i j) (s₀ j) w475049 _)
          (by linarith) (by linarith)
    refine ⟨w286769 j j _ a1, w286769 j j _ (w136838 ?_)⟩
    have a2 := w195675 w180622 a1 (s₀ j) (w875781 w079641 _ (s₀ j)).1 w304212 (ρ j γ)⁻¹
    rwa [(w875781 w079641 _ (s₀ j)).2] at a2
  · obtain ⟨a1, a2⟩ := e2 i false b h1
    obtain ⟨-, a3⟩ := e2 i true _ h2
    rw [show up (lam + 1) (v089970 κ.1 b) = v089970 κ.1 (up (lam + 1) b) from
      ((w117055 w079641 w066881 w894543 hκ h1.1).2.2 _ (w408640 _)).symm] at a3
    exact w104452 a3 (w195675 w180622 (w136838 a2) a1 (s₀ false) w475049 κ) (by linarith) (by linarith)
  · have : N ≤ X ^ c := by exact_mod_cast (show (N : ℝ) ≤ X ^ c by linarith)
    obtain ⟨γ, a1, a2⟩ := w074350
    simp only [← (w321856.w683382 p hp).2]
    exact ⟨γ, a1, a2.trans (Submodule.span_mono fun _ ⟨a3, B, w560602, w531508⟩ =>
      ⟨a3, B, fun i j => (w560602 i j).trans (Nat.cast_le.2 this), w531508⟩)⟩
  · have : N' ≤ 2 ^ X ^ c := by exact_mod_cast w570428.trans (w422105 (n := X ^ c) (by push_cast; linarith))
    simp only [← w750049 p hp]
    exact le_trans w809400 (Submodule.span_mono fun _ ⟨a3, B, w560602, w531508⟩ =>
      ⟨a3, B, fun i j => (w560602 i j).trans (Nat.cast_le.2 this), w531508⟩)
  · rintro _ ⟨q, hq, rfl⟩
    simp only [← (w321856.w683382 p hp).2, ← (w321856.w683382 q hq).2]
    exact w888237 _ ⟨q, hq, rfl⟩

end w228282.w642562
