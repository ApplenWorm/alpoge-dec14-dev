import P.M77963
import P.M59901
import P.M57893
import P.M84293

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace w399838.w276988.w001622
open w581521 w581521.w063846 Matrix Metric K
open H (v481252)
open v783488 (w122178)
variable {D : w063846} {R a j r : ℕ} {F : ℕ → ℕ} {S : w911996}

theorem w141433 (i j R : ℕ) : A i (A j R) = A (i + j) R := (Function.iterate_add_apply _ _ _ _).symm
theorem w718058 (K : Type) [Field K] [CharZero K] {q : ℚ} (h : w123946 a q) : w123946 a (q : K) := h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, by
  have := Polynomial.aeval_algHom_apply (Rat.castHom K).toIntAlgHom q P
  rw [k.2.2.2, map_zero] at this
  exact this⟩
theorem w449559 {α : w427199 D.n ℚ} {z : w295602 D.n ℝ} (h : D.v463352 D α) (m : z ∈ D.X) (c : D.w107538 (D.v804134 z) = ⊥) :
    D.w107538 (D.v804134 (v481252 D α z)) = ⊥ := by
  have w085426 : ∀ a ∈ (D.v804134 z).map α.mulVecLin, ∀ b ∈ (D.v804134 z).map α.mulVecLin, ad D.L ℚ a *ᵥ b = 0 := by
    rintro _ ⟨a, a1, rfl⟩ _ ⟨b, w747348, rfl⟩
    have : ad D.L ℚ a *ᵥ b = 0 := c.le (Submodule.subset_span ⟨a, a1, b, w747348, rfl⟩)
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, ← h.2.2.1, ← mulVec_mulVec, this, mulVec_zero]
  have l : D.v804134 (v481252 D α z) ≤ (D.v804134 z).map α.mulVecLin := by
    refine sInf_le ⟨fun a ha b hb => ?_, ?_⟩
    · rw [w085426 a ha b hb]
      exact zero_mem _
    · rw [L.w211200]
      exact ⟨z, (L.w958473 m).2.2, rfl⟩
  exact Submodule.span_eq_bot.2 fun _ ⟨a, ha, b, hb, e⟩ => e.trans (w085426 a (l ha) b (l hb))
theorem w499379 (c : w122178 D) {θ : w295602 D.n ℝ → Fin r → ℂ} (h : ∀ i, D.w750543 (θ · i)) : DifferentiableOn ℂ (fun v => θ (c.pt v)) c.Ω := by
  have e : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v m => by rw [← (c.bij.2 _ (c.bij.1 v m).1).2.2, (c.bij.1 v m).2]
  refine differentiableOn_pi.2 fun i => ?_
  obtain ⟨φ, d, k⟩ := h i
  exact (d.comp (LinearMap.toContinuousLinearMap c.B.mulVecLin).differentiable.differentiableOn
    fun v m => ⟨_, (c.bij.1 v m).1, e v m⟩).congr fun v m => (k _ (c.bij.1 v m).1).trans (congrArg φ (e v m))

section
variable (B : w524132 R)
include B
theorem w748346 : {α : w427199 D.n ℚ | w599178 R α}.Finite :=
  Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => (((v783589.w397363 R {z | w123946 R z} B fun _ => id).1.preimage
    (Rat.cast_injective (α := ℂ)).injOn).subset (s := _) (t := {q : ℚ | w123946 R q}) fun _ => w718058 ℂ)
theorem w062780 (n : D.n ≤ R) {α : w427199 D.n ℚ} {z : w295602 D.n ℝ} (h : w599178 R α) (k : w436018 ℝ R z) : w436018 ℝ (A 9 R) (v481252 D α z) := by
  have : w219439 (w975141 B) D.n 0 := ⟨n⟩
  have : K.w779472 ℝ (w975141 B) z 0 := ⟨k⟩
  have u : K.w779472 ℝ (w975141 B) (α.map (Rat.cast : ℚ → ℝ)) 0 := ⟨fun y => w718058 ℝ (h y.1 y.2.1)⟩
  unfold v481252
  generalize α.map (Rat.cast : ℚ → ℝ) = M at u
  exact v015092 (w975141 B) 9
theorem small (l : r ≤ R) (l' : j ≤ R) {G : (Fin r → ℂ) × (Fin r → ℂ) → Prop} (h : w671894 R G) {u : Fin r → ℂ}
    (e : ∀ p, G p → ∃ s : ℂ, p.2 = s • u) {i : Fin r} (n : u i ≠ 0) (x : ∃ v, G (v, (u i)⁻¹ • u)) :
    w436018 ℂ (A 20 R) (v454453 j ((u i)⁻¹ • u)) := by
  have := v783589.w303121.w975141 B
  have : w219439 (w975141 B) r 0 := ⟨l⟩
  have : w219439 (w975141 B) j 0 := ⟨l'⟩
  have := (w673381.v376620 (s := w975141 B) h).comp
  have d : w671894 (A 12 R) fun w : Fin r → ℂ => (∃ v, G (v, w)) ∧ w i = 1 := w946645 (w975141 B) 12
  have k := ((w356777 (w693945.w641148 B) (o097893 (w975141 B) _ 12) d ⟨x, inv_mul_cancel₀ n⟩).2 ((Set.countable_singleton ((u i)⁻¹ • u)).mono
    fun w ⟨⟨v, p⟩, q⟩ => by
      obtain ⟨s, (rfl : w = _)⟩ := e _ p
      exact congrArg (· • u) (eq_inv_of_mul_eq_one_left q))).1
  rw [w141433] at k
  generalize (u i)⁻¹ • u = w at k
  have : K.w779472 ℂ (w975141 B) w 17 := ⟨k⟩
  exact fun t => v015092 (w975141 B) 20 (b := ∏ l, w (t.1 l)) (by decide) t.2
theorem v957874 {μ : Type} [Fintype μ] (l : Fintype.card μ ≤ R) {W : Set (μ → ℂ)} (h : ∀ w ∈ W, w436018 ℂ R w) {v c : μ → ℂ} {s m : ℝ}
    (w573381 : ∀ c, (∀ w ∈ W, c ⬝ᵥ w = 0) → c ⬝ᵥ v = 0) (hc : ∀ w ∈ W, ‖c ⬝ᵥ w‖ ≤ s) (hm : ∀ i, ‖v i‖ ≤ m) :
    ∃ n ≤ R, ‖c ⬝ᵥ v‖ ≤ n * (s * (Fintype.card μ * ((A 17 R + 1 : ℕ) * m))) := by
  obtain ⟨n, hn, M, w, ⟨N, e⟩, sp⟩ := v072991 W
  obtain ⟨t, rfl⟩ := sp v w573381
  have : w219439 (w975141 B) (Fintype.card μ) 0 := ⟨l⟩
  have : w219439 (w975141 B) n 0 := ⟨hn.trans l⟩
  have : K.w779472 ℂ (w975141 B) M 0 := ⟨fun y => h _ (w y.2.1) (y.1, y.2.2)⟩
  have d : w671894 (A 12 R) fun N : Matrix (Fin n) μ ℂ => N * M = 1 := w946645 (w975141 B) 12
  obtain ⟨N', e', k⟩ := (w356777 (w693945.w641148 B) (o097893 (w975141 B) _ 12) d e).1
  rw [w141433] at k
  exact ⟨n, hn.trans l, w375114 e' (fun a i => (v783589.w085240 _ _ (k (a, i, ()))).1.trans_eq (Nat.cast_succ _).symm) (fun a => hc _ (w a)) hm⟩
end

theorem v387518 (g : w265480 F) (N : w451509 F S) (cm : w296332 F) (w345994 : w176990 F) (w589918 : w832119 F) : w720146 (w733626 F) S := by
  intro D R b sd l j w915629 P s hP hs x hx y hy
  have up : ∀ {i k : ℕ}, i ≤ k → F^[i] R ≤ F^[k] R := fun h => J.w844177 g h R
  have lv : ∀ i, v080436 3 (F^[i] R) := fun i => ⟨by decide, dvd_rfl, le_trans (by decide) (w099830 g sd i).1⟩
  have nm : w536022 (S.C D) 3 (F^[1] R) := N.nm D 3 R sd (lv 0)
  have w779923 := fun z => N.w779923 D D 0 z 3 3 _ (w099830 g sd 9) (w099830 g sd 9) (lv 9) (lv 9)
    fun _ _ => (K.w779472.v665726 (K := ℚ) (s := w601798 g sd.1) (β := ℚ)).up (j := 9) (by decide) ()
  rw [← Function.iterate_succ_apply' F] at w779923
  obtain ⟨k, hk, -, -, w357546, -⟩ := nm.bs
  have hr := nm.r
  have sc := nm.sc
  generalize (S.C D).θ 3 = θ at *
  have w253539 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have one : ∀ {n : ℕ} {u v : w295602 D.n ℝ}, ‖u - v‖ ≤ 1 / n → ‖u‖ ≤ ‖v‖ + 1 := fun {n u v} h => by
    linarith [norm_sub_norm_le u v, (one_div (n : ℝ)).trans_le (Nat.cast_inv_le_one n)]
  have : ∀ i, w219439 (w601798 g sd.1) (F^[i] R) i := fun i => ⟨le_rfl⟩
  have : w219439 (w601798 g sd.1) j 0 := ⟨w915629⟩
  have : w219439 (w601798 g sd.1) k 1 := ⟨hk⟩
  have : w219439 (w601798 g sd.1) ((S.C D).r 3) 1 := ⟨hr⟩
  have w794211 : ∀ u : w295602 D.n ℝ, ‖u‖ ≤ (F^[1] R : ℕ) + 2 → v132842 (F^[2] R) u ≤ (F^[5] R : ℕ) := fun u h =>
    w931963 (a := F^[1] R + 2) (by exact_mod_cast h) (o097893 (w601798 g sd.1) _ 5)
  have r2 : ∀ {n : ℕ}, F^[2] R ≤ n → ((F^[1] R : ℕ) : ℝ) + 2 ≤ n := fun h => by
    exact_mod_cast (o097893 (w601798 g sd.1) (F^[1] R + 2) 2).trans h
  obtain ⟨z, w965372, w276667, zc⟩ := cm.at g sd 0 1
  obtain ⟨c, -, -, ch⟩ := (w589918.at g sd 0 1).1
  obtain ⟨α₁, ⟨a1, a2⟩, w382937⟩ := Set.exists_max_image {α | w630828 D (F^[2] R) α ∧ ‖v481252 D α z - z‖ ≤ 1 / (F^[1] R : ℕ)}
    (fun α => ‖θ (v481252 D α z)‖) ((w748346 (w099830 g sd 2).1).subset fun _ h => h.1.2) (by_contra fun n => by
      have := w345994.at g sd 1 2 (by decide) _ (Nat.zero_le _) _ (-1) (w240050.K.w029398 w357546 (MvPolynomial.isHomogeneous_zero _ _ 0)) z w965372
        (fun α p q => (n ⟨α, p, q⟩).elim) z w965372.1
      linarith [(norm_nonneg _).trans this, w338283 (b := F^[2] R) (y := z)])
  have w943191 : v481252 D α₁ z ∈ D.X := a1.1.2.2.2 z w965372.1
  have w127315 := w449559 a1.1 w965372.1 zc
  have w354588 : w436018 ℝ (F^[8] R) (v481252 D α₁ z) :=
    w763140 (w062780 (w099830 g sd 2).1 (w099830 g sd 2).2.1.1 a1.2 (w763140 w276667 (up (by decide)))) (w283641 g R)
  have wn : ‖v481252 D α₁ z‖ ≤ (F^[1] R : ℕ) + 1 := by linarith [one a2, w965372.2]
  have hb : ∀ u ∈ D.X, ‖θ u‖ ≤ ‖θ (v481252 D α₁ z)‖ * v132842 (F^[2] R) u := fun u m =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) w338283.le)).2 fun i => w345994.at g sd 1 2 (by decide) k hk _ _ (w357546 i) z w965372
      (fun α p q => (norm_le_pi_norm _ i).trans (w382937 α ⟨p, q⟩)) u m
  clear w382937 a2
  generalize v481252 D α₁ z = w at *
  have hb' : ∀ u ∈ D.X, ‖u‖ ≤ (F^[1] R : ℕ) + 2 → ‖θ u‖ ≤ ‖θ w‖ * (F^[5] R : ℕ) := fun u m h =>
    (hb u m).trans (mul_le_mul_of_nonneg_left (w794211 u h) (norm_nonneg _))
  have s0 : 0 < ‖θ w‖ := (mul_pos_iff_of_pos_right w338283).1 (one_pos.trans_le (sc.ge.trans (hb _ w253539)))
  obtain ⟨-, c1, c2⟩ := ch w w943191
  have w962180 : ∀ u ∈ D.X, ‖u - w‖ ≤ 1 / (F^[7] R : ℕ) → ∃ i, θ u i ≠ 0 ∧ ‖(θ u i)⁻¹‖ ≤ 4 / ‖θ w‖ := fun u m h => by
    have w682313 : v132842 (F^[1] R) w ≤ (F^[5] R : ℕ) := (w530454 (up (by decide))).trans (w794211 w (by linarith))
    have p0 := w338283.trans_le w682313
    have := w305471 (f := fun v => θ (c.pt v)) (c := c.cd w) (v := c.cd u) w159653 w682313
      ((w499379 c fun i => (w357546 i).1.1).mono fun v a => (c1 v (ball_subset_closedBall a)).1) (fun v a => by
        obtain ⟨p, q⟩ := c1 v (ball_subset_closedBall a)
        have := (q.trans (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 a).le w338283.le)).trans_eq (mul_inv_cancel₀ w338283.ne')
        rw [(c.bij.2 w w943191).2.1]
        exact hb' _ (c.bij.1 v p).1 (by linarith [norm_sub_norm_le (c.pt v) w]))
      ((c2 u m).trans (mul_le_mul_of_nonneg_left (h.trans (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast o097893 (w601798 g sd.1) (4 * F^[5] R ^ 3) 7))) w338283.le))
    rw [(c.bij.2 w w943191).2.1, (c.bij.2 u m).2.1] at this
    exact w641148 s0 this
  obtain ⟨w593578, w188036⟩ := rep hP
  obtain ⟨n, hn, fin⟩ := v957874 (w099830 g sd 13).1 (o097893 (w601798 g sd.1) _ 13) (v := v454453 j (θ y)) (c := w593578) (s := (4 / ‖θ w‖) ^ j * s)
    (W := {v | ∃ α, w630828 D (F^[8] R) α ∧ ‖v481252 D α w - w‖ ≤ 1 / (F^[7] R : ℕ) ∧ ∃ i, θ (v481252 D α w) i ≠ 0 ∧
      ‖(θ (v481252 D α w) i)⁻¹‖ ≤ 4 / ‖θ w‖ ∧ v = v454453 j ((θ (v481252 D α w) i)⁻¹ • θ (v481252 D α w))})
    (by
      rintro _ ⟨α, p, -, i, n, -, rfl⟩
      have q : w343542 (0 : w427199 D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
      have d := w779923 _ (w763140 (w062780 (w099830 g sd 8).1 (w099830 g sd 8).2.1.1 p.2 w354588) (w283641 g R))
        ⟨fun _ => by rw [zero_mul, mul_zero], ⟨by rw [q, mul_zero], w449559 p.1 w943191 w127315⟩, fun _ _ => by
          rw [q, zero_mulVec, zero_add]; exact p.1.2.2.2 w w943191⟩
      simp only [q, zero_mulVec, zero_add] at d
      exact w763140 (small (w099830 g sd 10).1 (hr.trans (up (by decide))) (w915629.trans (up (i := 0) (by decide))) d
        (fun _ ⟨_, _, _, t, _, _, e⟩ => ⟨t, congrArg Prod.snd e⟩) n ⟨_, w, w943191, 1, _, one_ne_zero, inv_ne_zero n, rfl⟩) (w283641 g R))
    (fun c' h => by
      obtain ⟨Q, hQ, w137746⟩ := w443008 c'
      have := w345994.at g sd 7 8 (by decide) _ (o097893 (w601798 g sd.1) _ 7) _ 0 (w240050.K.w029398 w357546 hQ) w
        ⟨w943191, by linarith [r2 (up (k := 7) (by decide))]⟩ (fun α p q => by
          obtain ⟨i, n, e⟩ := w962180 _ (p.1.2.2.2 w w943191) q
          have := h _ ⟨α, p, q, i, n, e, rfl⟩
          rw [w152979, dotProduct_smul, ← w137746] at this
          exact norm_le_zero_iff.2 ((smul_eq_zero.1 this).resolve_left (pow_ne_zero _ (inv_ne_zero n)))) y hy
      rwa [zero_mul, norm_le_zero_iff, w137746] at this)
    (by
      rintro _ ⟨α, p, q, i, -, e, rfl⟩
      rw [w152979, dotProduct_smul, ← w188036, norm_smul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) e j) (hs _ ⟨p.1.2.2.2 w w943191, by linarith [one q, r2 (w298627 g l)]⟩)
        (norm_nonneg _) (by positivity))
    (w507150 _)
  have : w219439 (w601798 g sd.1) n 13 := ⟨hn⟩
  have : w219439 (w601798 g sd.1) (A 17 (F^[13] R)) 15 := ⟨w283641 g R⟩
  rw [w188036]
  refine v761359 s0 ((norm_nonneg _).trans (hs z (w580305 (w298627 g l) w965372))) (norm_nonneg _) (by positivity) (Nat.cast_nonneg _) fin
    (hb' x hx.1 (by linarith [(w580305 (up (i := 0) (k := 1) (by decide)) hx).2])) ?_
  exact_mod_cast (o097893 (w601798 g sd.1) (n * (Fintype.card (Fin j → Fin ((S.C D).r 3)) * ((A 17 (F^[13] R) + 1) * (4 * F^[5] R) ^ j))) 30).trans
    (w298627 g l)

end w399838.w276988.w001622
