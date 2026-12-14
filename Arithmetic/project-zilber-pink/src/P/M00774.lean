import P.M37232
import P.M53675
import P.M34976
import P.M92730
import P.M15591
import P.M30243
import P.M62002
import P.M60696
set_option autoImplicit false
noncomputable section
section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)
theorem w998692 : w511574 → w300439 := by
  intro w228768 R₀ hR
  refine ⟨80804, w299695.w938564 hR (w299695.Le.v558824 (by norm_num) (w299695.Le.add (w299695.Le.v458496 le_rfl) (w299695.Le.v458496 le_rfl))), fun P ρ Y t k hP hn ⟨h0, h1, h2, _⟩ hY w981415 hρ ht hk => ?_⟩
  have w653026 : 1 ≤ 1 / ρ := by rw [le_div_iff₀ h0]; linarith
  have e2 : 2 / ρ = 2 * (1 / ρ) := by ring
  have w033666 : 4 / ρ = 4 * (1 / ρ) := by ring
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ρ / (100 * (P.ncard + 1)) := ⟨_, rfl⟩
  have w512593 : 0 < η := by rw [hη]; positivity
  have small : ∀ j : ℕ, j ≤ P.ncard → 2 * j * η ≤ ρ / 50 := fun j hj => by
    have : (j : ℝ) ≤ P.ncard := by exact_mod_cast hj
    rw [hη, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨k₁, hk₁, hk₂⟩ : ∃ k₁ : ℕ, 100 * P.ncard * Real.log (2 + 4 / ρ / η) ≤ k₁ ∧ 1 + k₁ + k₁ + 1 ≤ k := by
    refine ⟨⌈40400 * Y ^ 2⌉₊, le_trans ?_ (Nat.le_ceil _), ?_⟩
    · have a1 : 1 / ρ ≤ Real.exp Y := by
        rw [div_le_iff₀ h0]
        have := mul_le_mul_of_nonneg_left hρ (Real.exp_pos Y).le
        rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      have a2 : (P.ncard : ℝ) + 1 ≤ Real.exp Y := by linarith [Real.add_one_le_exp Y]
      have a3 : (402 : ℝ) ≤ Real.exp (401 * Y) := by linarith [Real.add_one_le_exp (401 * Y)]
      have w560602 : 1 ≤ (P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by simp) w653026) w653026
      have w531508 : Real.log (2 + 4 / ρ / η) ≤ 404 * Y := by
        rw [Real.log_le_iff_le_exp (by positivity)]
        calc 2 + 4 / ρ / η = 2 + 400 * ((P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ)) := by rw [hη]; field_simp; ring
          _ ≤ 402 * ((P.ncard + 1 : ℝ) * (1 / ρ) * (1 / ρ)) := by linarith
          _ ≤ Real.exp (401 * Y) * (Real.exp Y * Real.exp Y * Real.exp Y) := by gcongr
          _ = _ := by simp only [← Real.exp_add]; congr 1; ring
      calc _ ≤ 100 * (P.ncard : ℝ) * (404 * Y) := by gcongr
        _ ≤ 100 * Y * (404 * Y) := by gcongr
        _ = _ := by ring
    · have a1 := Nat.ceil_lt_add_one (show 0 ≤ 40400 * Y ^ 2 by positivity)
      have a2 : (1 : ℝ) + ⌈40400 * Y ^ 2⌉₊ + ⌈40400 * Y ^ 2⌉₊ + 1 ≤ k := by push_cast at hk; nlinarith
      exact_mod_cast a2
  have w820076 : ∀ (a u : ℂ) (x : ℝ), ‖u‖ = 1 → (∀ p ∈ P, η ≤ |((p - a) * (starRingEnd ℂ) u).im|) → ‖a‖ ≤ 3 * (1 / ρ) →
      |x| ≤ 4 / ρ → w175802 (w092135 P) k₁ a (a + x * u) := by
    intro a u x hu hp ha hx
    have hL : ∀ p ∈ P, ‖p - a‖ ≤ 4 / ρ := fun p hpP => by linarith [norm_sub_le p a, (h2 p hpP).2]
    rcases le_total 0 x with x0 | x0
    · exact w228768 P a u η _ x k₁ hP hn hu w512593 (fun p hpP => ⟨hp p hpP, hL p hpP⟩) x0 (abs_le.1 hx).2 hk₁
    · have := w228768 P a (-u) η _ (-x) k₁ hP hn (by rwa [norm_neg]) w512593
        (fun p hpP => ⟨by rw [map_neg, mul_neg, neg_im, abs_neg]; exact hp p hpP, hL p hpP⟩) (by linarith)
        (by linarith [(abs_le.1 hx).1]) hk₁
      simpa using this
  have w825371 : ∀ s s' : ℂ, (∀ p ∈ P, ρ / 4 ≤ ‖s - p‖) → ‖s - s'‖ ≤ ρ / 50 → w092135 P s s' := fun s s' hs hd => by
    refine w674956 hP hn (fun h => by have := hs s h; rw [sub_self, norm_zero] at this; linarith) ?_
    have : ρ / 4 ≤ infDist s P := (le_infDist hn).2 fun p hp => by rw [dist_eq_norm]; exact hs p hp
    linarith
  have w574720 : ∀ p ∈ P, ρ / 4 ≤ ‖0 - p‖ := fun p hp => by rw [zero_sub, norm_neg]; linarith [(h2 p hp).1]
  obtain ⟨j, hj, w044308⟩ := v207764 hP (fun p => p.im - t.im) η w512593
  obtain ⟨i, hi, w256073⟩ := v207764 hP (fun p => p.re) η w512593
  have hy := small j hj
  have hx := small i hi
  have w253539 : 0 ≤ 2 * j * η := by positivity
  have x0 : 0 ≤ 2 * i * η := by positivity
  generalize 2 * j * η = y at hy w253539 w044308
  generalize 2 * i * η = x at hx x0 w256073
  have ny : ‖(y : ℂ) * I‖ = y := by simp [abs_of_nonneg w253539]
  have w733626 : ‖(x : ℂ)‖ = x := by simp [abs_of_nonneg x0]
  have tr := abs_le.1 ((abs_re_le_norm t).trans ht.1)
  have w109547 := abs_le.1 ((abs_im_le_norm t).trans ht.1)
  have s1 : w092135 P t (t + y * I) := w825371 _ _ ht.2 (by rw [sub_add_cancel_left, norm_neg, ny]; exact hy)
  have s2 := w820076 (t + y * I) 1 (x - t.re) norm_one (fun p hp => by simpa [sub_sub] using w044308 p hp)
    (by linarith [norm_add_le t (y * I), ht.1]) (abs_le.2 ⟨by linarith [tr.2], by linarith [tr.1]⟩)
  have w624511 := w820076 x I (t.im + y) norm_I (fun p hp => by simpa [abs_sub_comm] using w256073 p hp)
    (by linarith) (abs_le.2 ⟨by linarith [w109547.1], by linarith [w109547.2]⟩)
  have w886459 : w092135 P 0 x := w825371 _ _ w574720 (by rw [zero_sub, norm_neg, w733626]; exact hx)
  rw [show (x : ℂ) + ((t.im + y : ℝ) : ℂ) * I = t + y * I + ((x - t.re : ℝ) : ℂ) * 1 from
    Complex.ext (by simp) (by simp)] at w624511
  exact ((((w225690.2 s1).trans s2).trans (w624511.symm w092135.symm)).trans (w225690.2 (w886459.symm _ _))).v758983 hk₂
    (w825371 _ _ w574720 (by rw [sub_self, norm_zero]; positivity))
end w810138.w527224
end

section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)
theorem w068053 : w468798.w153466 → w468798.w451262 → w042696 → w300439 → w481345 → w036620 → w976485 := by
  classical
  intro w367541 w909598 move two w942729 w593857 R₀ hR
  obtain ⟨C, w932599, two⟩ := two R₀ hR
  refine ⟨6 * C + 10, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 1) w932599)
    refine w299695.up (w299695.v791119 (k := 1) hR ?_)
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
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun g d e _ _ h S Γ b o ρ Y hc hH hP hn hsep hY w981415 hρ w168412 ⟨q₀, hq₀⟩ hj => ?_⟩
  have w321856 : w775528 h S := ⟨fun p hp => (hc.mem p hp).1, w909598 g d e h S Γ hc⟩
  obtain ⟨σ, H1, H2⟩ := w593857 g d e h S Γ b o hc hH hP hn
  have fib : ∀ q, ((0 : ℂ), q) ∈ w628036 S b o Set.univ ↔ (b, q) ∈ S := fun q => by simp [w628036]
  let act := w309913 w367541 hc hH b o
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
  have last : ∀ k (γ : Γ) x, w175802 r k f₀ (γ • x) → w175802 v393366 (k + 1) (el f₀) ((el x).map (w177209 γ.1)) :=
    fun k γ x a => w879376.2 ⟨_, a.map el adj, (H1 _ x.2).2.2.2 γ.1 γ.2⟩
  refine ⟨el f₀, K + 1, (adj _ _ (H1 _ f₀.2).1).1, rfl, ?_, ?_,
    fun t ht => ⟨_, (H1 _ f₀.2).2.1 t ht⟩, ?_, fun q hq => ?_⟩
  · exact (le_infDist hn).2 fun p hp => by rw [dist_comm]; simpa [f₀] using (hsep.2.2.1 p hp).1
  · push_cast; exact hK
  · exact eq_top_iff.2 (w979360.symm.le.trans (Submonoid.closure_mono fun γ hγ => last _ γ f₀ hγ))
  · obtain ⟨γ, a⟩ := G2 ⟨(0, q), (fib _).2 hq⟩ rfl
    exact ⟨γ.1, γ.2, _, last _ γ _ a, congrArg (fun x : v996760 g e => w177209 γ.1 x.1) (H1 _ ((fib _).2 hq)).1.2⟩
end w810138.w527224
end

section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)
variable {g : ℕ}
theorem w870356 : v804937 → v972529 → w571978 := by
  intro l1 w079641 g R₀ hR hg₀
  have hC : (1 : ℝ) ≤ g + 1 := by simp
  have hn : ∀ τ ∈ w499241 g, ∀ x, 0 ≤ v156560 τ x := fun τ hτ x =>
    ((l1 g).1 τ hτ).2.2.1.posSemidef.dotProduct_mulVec_nonneg x
  have hx : ∀ (γ : w467740 g) (x : w613553 g → ℝ), w154094 ℝ γ *ᵥ (w154094 ℝ γ⁻¹ *ᵥ x) = x := fun γ x => by
    rw [mulVec_mulVec, ← w731977, mul_inv_cancel, w081880, one_mulVec]
  have w512847 : ∀ (γ : w467740 g) (B : ℝ), w488775 B (w154094 ℝ γ) → w488775 B γ.1 := fun γ B h i j => by
    rw [← Int.norm_cast_real]
    exact h i j
  refine ⟨g + 1, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 hg₀)
    refine w299695.w956890 (w299695.w117147 (k := 0) hR ?_)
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
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), hC, fun τ hτ => ⟨fun γ x => w353516 w079641 γ τ hτ x, w916522 τ hτ, fun x => by simp, fun τ' hτ' =>
    ⟨fun B μ A hμ h h' hA => w383630 l1 τ τ' hτ' B μ A hμ h h' hA _ hC, fun κ hκ hE =>
      ⟨fun x => (hE x).symm, fun κ' hκ' x => ⟨?_, ?_⟩, fun κ' τ'' hκ' w745764 x => ⟨?_, ?_⟩, fun γ x => ?_,
        fun B h => ?_, fun B γ e h => ⟨w512847 _ _ ?_, w512847 _ _ ?_⟩⟩⟩⟩⟩
  · exact (hE x).1.trans (mul_le_mul_of_nonneg_right hκ' (hn τ hτ x))
  · exact (hE x).2.trans (mul_le_mul_of_nonneg_right hκ' (hn τ' hτ' x))
  · refine (w745764 x).1.trans ((mul_le_mul_of_nonneg_left (hE x).1 hκ').trans (le_of_eq ?_))
    ring
  · refine (hE x).2.trans ((mul_le_mul_of_nonneg_left (w745764 x).2 (by linarith)).trans (le_of_eq ?_))
    ring
  · change v156560 _ _ ≤ κ * v156560 _ _ ∧ v156560 _ _ ≤ κ * v156560 _ _
    rw [← hx γ x, w353516 w079641 γ τ hτ, w353516 w079641 γ τ' hτ']
    exact hE _
  · have e : w040329 τ' = J (Fin g) ℝ * w814766 τ' := by
      unfold w814766
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, J_squared, neg_one_mul, neg_neg]
    rw [e]
    refine w490184 _ _ (w499907 _ ((l1 g).1 τ' hτ').2.2.1 _ fun i => ?_)
    rw [← w313975]
    exact (hE _).1.trans (mul_le_mul_of_nonneg_left (w080866 τ B h i) (by linarith))
  · refine w383630 l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    have h1 : v156560 τ _ ≤ κ * v156560 τ' _ := (hE (w154094 ℝ γ *ᵥ x)).2
    rw [e, w353516 w079641 γ τ hτ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))
  · refine w383630 l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    rw [← w353516 w079641 γ τ hτ, hx, ← e]
    exact (hE x).1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))
end w810138.w527224
end

section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)
theorem w406310 : w771909 → w973852 → w411425 → w241819 → w667563 := by
  classical
  intro w739387 sep res w636460 R₀ hR
  refine ⟨14, le_trans (by norm_num) hR, fun d _ h X hX hS h0 hz => ?_⟩
  obtain ⟨a, ε, hε, ha, w713276⟩ := w636460 d h X hX hS h0
  obtain ⟨Z, w512847⟩ : ∃ Z, Z = X ^ 3 + X + 8 := ⟨_, rfl⟩
  obtain ⟨n1, w570428, w074350, w809400, w888237⟩ := w670936 X Z hX w512847
  obtain ⟨q, w094685, w423175⟩ : ∃ q : ℕ, Real.exp (X ^ 3 + 7) ≤ q ∧ (q : ℝ) ≤ Real.exp (X ^ 3 + 8) := by
    refine ⟨⌈Real.exp (X ^ 3 + 7)⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans ?_⟩
    have h1 : 1 ≤ Real.exp (X ^ 3 + 7) := Real.one_le_exp (by positivity)
    rw [show X ^ 3 + 8 = X ^ 3 + 7 + 1 by ring, Real.exp_add _ 1]
    nlinarith [Real.add_one_le_exp 1]
  have w190203 : (0 : ℝ) < q := (Real.exp_pos _).trans_le w094685
  have w516914 : 0 < q := by exact_mod_cast w190203
  have w075690 : (q : ℂ) ≠ 0 := by exact_mod_cast w516914.ne'
  have w774880 : (q : ℝ) ≤ Real.exp Z := w423175.trans (Real.exp_le_exp.2 (by linarith))
  have w081952 : 1 ≤ Real.exp Z := Real.one_le_exp (by linarith)
  have hr : 0 < Real.exp (2 * Real.pi) / q := by positivity
  have w815496 : ∀ y ∈ ball (fun i => (a i : ℂ)) ε, ∀ u ∈ v017302,
      eval (w617739 (Real.exp (2 * Real.pi) / q) y u) (w965520 h) ≠ 0 := by
    intro y hy u hu
    refine w713276 y hy _ (mul_ne_zero (by exact_mod_cast hr.ne') (Complex.exp_ne_zero _)) ?_
    have hu' : 0 < u.im := hu
    have e1 : ‖ex u‖ ≤ 1 := by
      unfold ex
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp
      positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    refine (mul_le_of_le_one_right hr.le e1).trans ?_
    rw [div_le_iff₀ w190203]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left w094685 (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [Real.pi_lt_d2])
  let A : Option d → ℤ := fun i => i.elim 1 fun j => a j * q
  have hb : w617739 (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I = fun i => (A i : ℂ) / q := by
    funext i
    rcases i with _ | i
    · change ((Real.exp (2 * Real.pi) / q : ℝ) : ℂ) * Complex.exp (2 * Real.pi * I * I) = ((1 : ℤ) : ℂ) / q
      rw [mul_assoc, I_mul_I]
      push_cast
      rw [div_mul_eq_mul_div, ← Complex.exp_add]
      simp
    · change (a i : ℂ) = ((a i * q : ℤ) : ℂ) / q
      push_cast
      rw [mul_div_cancel_right₀ _ w075690]
  have hA : ∀ i, |(A i : ℝ)| ≤ Real.exp Z := by
    rintro (_ | i)
    · simpa [A] using w081952
    · change |((a i * q : ℤ) : ℝ)| ≤ _
      push_cast
      rw [abs_mul, abs_of_pos w190203, w512847, show X ^ 3 + X + 8 = X + (X ^ 3 + 8) by ring, Real.exp_add]
      exact mul_le_mul ((ha i).trans (by linarith [Real.add_one_le_exp X])) w423175 w190203.le (Real.exp_pos _).le
  have w055743 := w815496 _ (mem_ball_self hε) I (by simp [v017302])
  obtain ⟨hfin, D, hD0, w296089, hD⟩ := w739387 _ _ _ w055743
  have w795580 : ((w965520 h).totalDegree : ℝ) ≤ X :=
    le_trans (Nat.cast_le.2 (Finset.sup_mono (MvPolynomial.support_map_subset _ _))) hS.1
  obtain ⟨o, ho, w929984⟩ := w351316 D hD0
  have w567568 : ∀ i, (o i : ℝ) ≤ Real.exp Z := by
    intro i
    have a1 : (o i : ℝ) ≤ 4 * (((w965520 h).totalDegree : ℝ) + 1) ^ 2 := by exact_mod_cast (ho i).trans w296089
    refine a1.trans (le_trans ?_ (Real.exp_le_exp.2 n1))
    rw [add_comm (2 * X), Real.exp_add, two_mul, Real.exp_add, ← sq]
    exact mul_le_mul (by linarith [Real.add_one_le_exp 3])
      (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp X]) 2) (by positivity) (by positivity)
  refine ⟨_, ε, _, fun i => (o i : ℂ), D, hr, hε, w815496, hD, w929984, (hfin _).1, ?_,
    le_trans (Nat.cast_le.2 (hfin _).2) w795580, ?_, fun m Q hQ hm => ?_⟩
  · refine Set.nonempty_of_ncard_ne_zero (lt_of_lt_of_le ?_ (hD _ w929984 (Pi.single none 1))).ne'
    refine (Set.ncard_pos (hfin _).1).2 ⟨-w617739 (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I none, ?_⟩
    obtain ⟨h', rfl⟩ := hz
    simp [w095070, w965520]
  · obtain ⟨f, hf1, hf2, w698407⟩ := res _ h X Z q A (fun i => o i) hS w516914 w774880 fun i => ⟨hA i, by simpa using w567568 i⟩
    simp only [Int.cast_natCast, ← hb] at w698407
    have w029106 : f ≠ 0 := by
      rintro rfl
      have := w698407 0
      rw [map_zero, zero_smul, add_zero] at this
      exact mul_ne_zero (pow_ne_zero _ w075690) w055743 this.symm
    have hs := sep (Polynomial.X * f) (f.natDegree + 1) _ (mul_ne_zero Polynomial.X_ne_zero w029106)
      (Polynomial.natDegree_X_mul w029106).le (fun i => by
        rcases i with _ | i
        · simpa using (Real.exp_pos (X * (2 * Z + 2))).le
        · rw [Polynomial.coeff_X_mul]; exact hf2 i)
    have hH : 1 ≤ Real.exp (X * (2 * Z + 2)) := Real.one_le_exp (by nlinarith)
    have h4 : 4 * Real.exp (X * (2 * Z + 2)) ≤ Real.exp (X ^ 9) := by
      refine le_trans ?_ (Real.exp_le_exp.2 w074350)
      rw [Real.exp_add, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 3]) (Real.exp_pos _).le
    have h5 : (4 * Real.exp (X * (2 * Z + 2))) ^ (2 * (f.natDegree + 1) ^ 2) ≤ Real.exp (X ^ 14) := by
      refine (pow_le_pow_left₀ (by positivity) h4 _).trans ?_
      rw [← Real.exp_nat_mul, show X ^ 14 = X ^ 5 * X ^ 9 by ring]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_trans ?_ w809400) (by positivity))
      push_cast
      gcongr
    have w911673 : ∀ α β : ℂ, Polynomial.aeval α (Polynomial.X * f) = 0 → Polynomial.aeval β (Polynomial.X * f) = 0 →
        α ≠ β → Real.exp (-X ^ 14) ≤ ‖α - β‖ := by
      intro α β h1 h2 h3
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      exact ((hs α h1).2 β h2 h3).trans (mul_le_mul_of_nonneg_left h5 (norm_nonneg _))
    have h7 : ∀ p ∈ w095070 (w965520 h) (w617739 (Real.exp (2 * Real.pi) / q) (fun i => (a i : ℂ)) I) (fun i => (o i : ℂ)),
        Polynomial.aeval p (Polynomial.X * f) = 0 := by
      intro p hp
      rw [map_mul, w698407, show eval _ (w965520 h) = 0 from hp, mul_zero, mul_zero]
    refine ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)), fun p hp => ⟨?_, ?_⟩,
      fun p hp p' hp' => w911673 p p' (h7 p hp) (h7 p' hp')⟩
    · have := w911673 p 0 (h7 p hp) (by simp) (by
        rintro rfl
        exact w055743 (by simpa [w095070] using hp))
      rwa [sub_zero] at this
    · rw [Real.exp_neg, one_div, inv_inv]
      exact (hs p (h7 p hp)).1.trans (le_trans (by linarith) (h4.trans (Real.exp_le_exp.2 w888237)))
  · have w307765 : (0 : ℝ) < Q := by exact_mod_cast hQ
    have w611706 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    have w710219 : (m : ℝ) ≤ Q := by exact_mod_cast hm
    have h2 : Real.exp Z * Real.exp   Z * 2 ≤ Real.exp (X ^ 14) := by
      refine le_trans ?_ (Real.exp_le_exp.2 w570428)
      rw [Real.exp_add, two_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (by positivity)
    have h3 : Real.exp Z ≤ Real.exp   Z * Real.exp Z := le_mul_of_one_le_right (by positivity) w081952
    refine ⟨q * Q, fun i => A i *     Q + q * o i * m, by positivity, ?_, fun i => ⟨?_, ?_⟩⟩
    · rw [Real.exp_add, Real.exp_log  w307765]
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) w307765.le
    · rw [Real.exp_add, Real.exp_log  w307765]
      push_cast
      refine (abs_add_le _ _).trans   ?_
      rw [abs_mul, abs_of_pos w307765, abs_of_nonneg (a := (q : ℝ) * o i * m) (by positivity)]
      have a1 := mul_le_mul_of_nonneg_right ((hA i).trans h3) w307765.le
      have a2 : (q : ℝ) * o i * m     ≤ Real.exp Z * Real.exp Z * Q :=
        mul_le_mul (mul_le_mul w774880 (w567568 i) (by positivity) (by positivity)) w710219 (by positivity) (by positivity)
      have a3 := mul_le_mul_of_nonneg_right h2 w307765.le
      linarith
    · rw [hb]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
end w810138.w527224
end

section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)
variable {g : ℕ}
theorem w458856 (c₁ C c₀ : ℕ) : ∃ c : ℕ, c = 3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀ ∧ ∀ X : ℝ, 2 ≤ X →
    3 * ((C + 3) * (X ^ (c₁ + 1)) ^ 3) ≤ X ^ c ∧ (X + X ^ c₁) ^ c₀ ≤ X ^ c := by
  refine ⟨3 * (C + 3) + (c₁ + 1) * 3 + (c₁ + 2) * c₀, rfl, fun X hX => ⟨?_, ?_⟩⟩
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
theorem w893495 : w468798.w153466 → w468798.w710860 → w468798.w106873 → w883580 → w422311 → w976485 → w231960 → w722121 → w660163 → w459012 → w472343 → w226838 → w667563 → w166321 → w328428 → w843285 := by
  classical
  intro w367541 _ w258432 w411932 w954871 short w180622 ch w905648 w059037 w305471 ind bp w708567 w002935 g c₀ R₀ hR hg₀ w497378
  obtain ⟨c₁, b₁, bp⟩ := bp R₀ hR
  obtain ⟨C, b₂, short⟩ := short R₀ hR
  obtain ⟨c, e₁, hc⟩ := w458856 c₁ C c₀
  obtain ⟨_, -, w926895⟩ := w180622 g
  obtain ⟨_, -, E2⟩ := w180622 (g + g)
  refine ⟨c, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 2) b₁)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 2) b₂)
    have w583709 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 2 w497378)
    refine w299695.up (w299695.v791119 (k := 2) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible exact w583709 _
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
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun d e _ _ X h S Γ ρ hX w240261 hz hS hH hcon hB h4 hO hA => ?_⟩
  obtain ⟨n1, w570428⟩ := hc X hX
  have hF := w002935 g _ e _ S Γ ρ hS hH hcon hB h4
  obtain ⟨r, ε, a, o, D, hr, hε, w713276, hD, ho, hfin, hnon, hcard, hsep, w775088⟩ :=
    bp d h X hX w240261 (fun h0 => hS.ne (by rw [h0]; exact map_zero _)) hz
  have hb := w713276 a (mem_ball_self hε) I w056380
  have hXY : X ≤ X ^ (c₁ + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have w722820 : X ^ c₁ ≤ X ^ (c₁ + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
  obtain ⟨a₀, k, w112801, hc0, hR, hk, w706694, hgen, hrep⟩ := short _ _ e _ S Γ _ o _ (X ^ (c₁ + 1)) hS hH hfin hnon hsep
    (by linarith) (hcard.trans hXY) (Real.exp_le_exp.2 (neg_le_neg w722820))
    (fun w => (hO w).imp fun _ hT => ⟨hT.1.trans hXY, hT.2⟩) (w258432 _ _ e _ S Γ hS hcon.nonempty _ hb)
    (w954871 _ _ e _ D S Γ _ o hS hH hcon.isPreconnected hD ho)
  have w625366 : X ^ (c₁ + 1) ≤ (X ^ (c₁ + 1)) ^ 3 := le_self_pow₀ (by linarith) three_ne_zero
  have w234689 : 0 ≤ (C : ℝ) * (X ^ (c₁ + 1)) ^ 3 := by positivity
  have hx0 : 0 ≤ X ^ c₁ := by positivity
  have w774620 : (k : ℝ) + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have w693917 : 2 * X + 2 ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  have w106164 : X + X ^ c₁ ≤ (C + 3) * (X ^ (c₁ + 1)) ^ 3 := by linarith
  generalize (C + 3) * (X ^ (c₁ + 1)) ^ 3 = V at w774620 w693917 w106164 n1
  generalize X ^ c = W at n1 w570428 ⊢
  have hV1 : 1 ≤ Real.exp V := Real.one_le_exp (by linarith)
  have hVW : Real.exp V * Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have w657596 : Real.exp V * Real.exp V ≤ Real.exp W := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have w186242 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
  have w809222 := (w943831 k 0 V w774620 (by simp; linarith)).1
  obtain ⟨hπ, -, hpr, w573381⟩ := w708567 g
  have han : ∀ j (D : Set (w541248 (g + g))), AnalyticOnNhd ℂ (w701003 j) D := fun j D => by
    obtain ⟨π, hπ⟩ := hπ j
    rw [← funext hπ]
    exact π.analyticOnNhd D
  have hd : ∀ p ∈ S, p.2.1 = w325479 fun j => w701003 j p.2.1 := fun p hp => by
    obtain ⟨v, e0⟩ := hB.1 p hp
    rw [e0, funext (w573381 v).1]
  have hm : ∀ p ∈ S, ∀ j, w701003 j p.2.1 ∈ w624951 g := fun p hp j => hpr j (hH p hp)
  have hact : ∀ p ∈ S, ∀ (γ : Γ) j, w701003 j (w177209 γ.1 p.2.1) = w177209 (ρ j γ) (w701003 j p.2.1) := fun p hp γ j => by
    have := ((w573381 _).2 (hm p hp)).2.2.1 γ.1 _ (hB.2 γ)
    rw [← hd p hp] at this
    rw [this, (w573381 _).1]
  have hE : ∀ p ∈ S, ∀ q ∈ S, ∀ κ, Eqv κ (sym p.2.1) (sym q.2.1) →
      ∀ j, Eqv κ (sym (w701003 j p.2.1)) (sym (w701003 j q.2.1)) := fun p hp q hq κ hκ =>
    ((w573381 _).2 (hm p hp)).2.2.2 κ _ (hm q hq) (by rwa [← hd p hp, ← hd q hq])
  obtain ⟨w545084, h₀⟩ := w706694 0 (mem_ball_self w112801.1)
  obtain ⟨ε', hε', w752278⟩ := w305471 _ _ e _ S Γ _ hS hH hb
  obtain ⟨y, hy, hind⟩ := ind d a (min ε ε') (lt_min hε hε')
  have w473951 := w713276 y (ball_subset_ball (min_le_left _ _) hy)
  have hyb : w617739 r y I ∈ ball (w617739 r a I) ε' := by
    refine (dist_pi_lt_iff hε').2 ?_
    rintro (_ | i)
    · exact (dist_self _).trans_lt hε'
    · exact (dist_le_pi_dist y a i).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
  obtain ⟨w285666, w751357⟩ := w059037 _ d e _ S Γ X r y hS hH hO w473951
  obtain ⟨T₀, hT₀, hTS, w795275⟩ := hO (w617739 r y I)
  have h1 : ∀ i : Fin T₀.card, ∃ β, ∃ γ ∈ Γ, v782116 S r y β ∧ β I = w468274 γ (T₀.equivFin.symm i).1 ∧
      Eqv (Real.exp V) (sym (a₀.β 0)) (sym (β I).1) := by
    intro i
    have hq := hTS _ (T₀.equivFin.symm i).2
    obtain ⟨q', hq', w694113⟩ := w752278 _ hyb _ hq
    obtain ⟨γ, hγ, a', hst, e0⟩ := hrep q' hq'
    obtain ⟨β, hβ, e1⟩ := w285666 I w056380 _ (hS.w050415 γ hγ _ hq)
    refine ⟨β, γ, hγ, hβ, e1, ?_⟩
    have e2 := ((ch _ k a₀ w112801).1 a' hst).2.1
    rw [hc0, e0] at e2
    have w033666 := (((E2 _ (hH _ hq')).2.2.2 _ (hH _ hq)).2 3 (by norm_num) w694113).2.2.2.1 γ
    rw [← w635917 w367541 γ _ (hH _ hq'), ← w635917 w367541 γ _ (hH _ hq)] at w033666
    have w574061 := (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.w050415 γ hγ _ hq'))).2 _ w186242 e2).2.2.1 3 _ zero_le_three w033666
    rw [e1]
    exact (((E2 _ (hH _ h₀)).2.2.2 _ (hH _ (hS.w050415 γ hγ _ hq))).2 _ (by linarith) w574061).2.1 _ w809222
  choose β γ hγ hβ w800312 w152810 using h1
  have h2 := fun i => (w751357 _ (hβ i)).2
  choose w443008 T hT hp0 hpX hper using h2
  have hM := fun i j => w905648 g (w443008 i) (fun u => w701003 j (β i u).1) (ρ j ⟨T i, hT i⟩)
    ((han j Set.univ).comp (w768494 (hβ i).1) (Set.mapsTo_univ _ _)) (fun u hu => hm _ ((hβ i).2 u hu) j) (hp0 i)
    (hF.four j _) fun u hu => by
      rw [hper i u hu]
      exact hact _ ((hβ i).2 u hu) ⟨T i, hT i⟩ j
  have hs₀ : ∀ j, sym (w701003 j (a₀.β 0)) ∈ w499241 g := hm _ h₀
  have hsa : ∀ v ∈ w624951 g, ∀ δ : w467740 g, v089970 δ.1 (sym v) ∈ w499241 g := fun v w573381 δ => by
    rw [← w635917 w367541 δ v w573381]
    exact ((w367541 g).2.2.2 δ v w573381).2.1
  have w501082 : (a₀.map (w701003 false)).v014755 :=
    (((ch _ 0 a₀ w112801).1 a₀ ⟨fun _ => a₀, rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩).2.2 g _ (han false _)
      (hpr false)).1
  refine ⟨r, y, T₀.card, β, w443008, fun i => ⟨T i, hT i⟩, _, a₀.map (w701003 false), fun j => sym (w701003 j (a₀.β 0)),
    ⟨hind, hr, w473951, hT₀, hβ, fun β' hβ' => ?_, w285666, fun i => ⟨hp0 i, hpX i, hper i⟩,
      fun i j => ⟨(hM i j).1, (hM i j).2.1⟩, fun i j => (hM i j).2.2.1, fun i j => (hM i j).2.2.2.1⟩,
    ⟨by linarith, hF, hgen, ⟨w501082, hc0, le_trans (Real.exp_le_exp.2 (by linarith)) hR, ⟨_, h₀, rfl⟩, rfl⟩,
      ⟨k + 1, by push_cast; linarith, fun δ hδ => ?_⟩, fun δ hδ j => ?_, fun m Q hQ w710219 hlt => ?_⟩,
    by linarith, ?_, fun i j => ?_⟩
  · have hq := hβ'.2 I w056380
    obtain ⟨δ, hδ, hmem⟩ := w795275 _ hq
    refine ⟨T₀.equivFin ⟨_, hmem⟩, _, Γ.inv_mem (Γ.mul_mem (hγ _) hδ),
      (w751357 _ (hβ _)).1 β' hβ' _ (Γ.inv_mem (Γ.mul_mem (hγ (T₀.equivFin ⟨_, hmem⟩)) hδ)) ?_⟩
    rw [w800312, Equiv.symm_apply_apply, ← w559825 w367541 _ _ _ (hH _ hq), w408542 w367541 _ _ (hH _ hq)]
  · have s1 := (((ch _ k a₀ w112801).1 _ hδ).2.2 g _ (han false _) (hpr false)).2
    have s2 := (ch g k _ ((ch g k _ w501082).1 _ s1).1).2.1 ((a₀.map (w701003 false)).map (w177209 (ρ false δ))) rfl rfl
      fun t ht => by
        obtain ⟨ξ, hξ⟩ := w706694 t (hc0 ▸ ht)
        exact hact _ hξ δ false
    exact (w411932 _ Unit v393366 (fun _ _ => True) k 1 _ _ _).2.1 s1
      ((w411932 _ Unit v393366 (fun _ _ => True) k 1 _ _ (a₀.map (w701003 false))).2.2.2.1.1 s2)
  · have e2 : Eqv (2 ^ k) (sym (a₀.β a₀.c)) (sym (w177209 δ.1 (a₀.β a₀.c))) := ((ch _ k a₀ w112801).1 _ hδ).2.1
    rw [hc0] at e2
    have w694113 : Eqv (2 ^ k) (sym (w701003 j (a₀.β 0))) (sym (w701003 j (w177209 δ.1 (a₀.β 0)))) :=
      hE _ h₀ _ (hS.w050415 δ.1 δ.2 _ h₀) _ e2 j
    rw [hact _ h₀ δ j, w635917 w367541 _ _ (hm _ h₀ j)] at w694113
    exact (((w926895 _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ w186242 w694113).2.1 _
      (le_trans (by linarith) (w809222.trans (Real.exp_le_exp.2 (by linarith))))
  · obtain ⟨ξ, hξ⟩ := w706694 ((m : ℂ) / Q) (by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_natCast, Complex.norm_natCast]; exact hlt)
    have hl : 0 ≤ Real.log Q := Real.log_natCast_nonneg Q
    obtain ⟨𝔥, N, a1, a2, a3⟩ := (hA _ (by linarith) _ hξ (w775088 m Q hQ w710219)).1
    exact ⟨_, ⟨_, hξ, rfl⟩, rfl, 𝔥, N, a1, a2, a3.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)⟩
  · have := w775088 0 1 one_pos zero_le_one
    rw [Nat.cast_zero, zero_div, Nat.cast_one, Real.log_one, add_zero] at this
    obtain ⟨α, hα⟩ := (hA _ hx0 _ h₀ this).2
    refine ⟨α, fun i j => ?_⟩
    rw [← w635917 w367541 α _ (hm _ h₀ false)]
    exact (hα i j).trans (Real.exp_le_exp.2 w570428)
  · have hI := (hβ i).2 I w056380
    have e1 : Eqv (Real.exp V) (sym (w701003 j (a₀.β 0))) (sym (w701003 j (β i I).1)) := hE _ h₀ _ hI _ (w152810 i) j
    have w939158 : sym (w701003 j (β i I).1) ∈ w499241 g := hm _ hI j
    have hp := (w943831 k (w443008 i) V w774620 (by linarith [hpX i])).2
    have hp1 : (1 : ℝ) ≤ w443008 i := by exact_mod_cast hp0 i
    obtain ⟨f1, -, f2, -⟩ := ((w926895 _ (hs₀ j)).2.2.2 _ w939158).2 _ hV1 e1
    have w528567 : 1 ≤ Real.exp V * Real.exp V := one_le_mul_of_one_le_of_one_le hV1 hV1
    refine ⟨?_, fun b hb => ?_⟩
    · have e2 := (((w926895 _ w939158).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ (by nlinarith) (hM i j).2.2.2.2.1).2.1 _ hp
      have w694113 := (((w926895 _ w939158).2.2.2 _ (hs₀ j)).2 _ hV1 f1).2.2.2.1 (ρ j ⟨T i, hT i⟩)
      have w033666 := (((w926895 _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ hI j) _)).2 _ w528567 (f2 _ _ (Real.exp_pos V).le e2)).2.2.1 _ _
        (Real.exp_pos V).le w694113
      exact (((w926895 _ (hs₀ j)).2.2.2 _ (hsa _ (hm _ h₀ j) _)).2 _ (one_le_mul_of_one_le_of_one_le w528567 hV1) w033666).2.1 _ hVW
    · have e2 := (((w926895 _ w939158).2.2.2 _ hb.1).2 _ (by linarith) ((hM i j).2.2.2.2.2 b hb)).2.1 _
        (le_trans (by nlinarith [sq_nonneg ((w443008 i : ℝ) - 2)]) hp)
      exact (((w926895 _ (hs₀ j)).2.2.2 _ hb.1).2 _ w528567 (f2 _ _ (Real.exp_pos V).le e2)).2.1 _ w657596
end w810138.w527224
end
