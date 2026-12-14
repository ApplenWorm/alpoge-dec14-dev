import P.M01950
import P.M73138
import P.M06449
import P.M79974
import P.M25579

set_option autoImplicit false
noncomputable section
namespace w399838.Z.w536213
open w581521 w581521.Z w581521.H Matrix
open w581521.w964983 (v376252)
variable {D : w063846} {R R' M M' k : ℕ} {C : D.v410370} {α : w427199 D.n ℚ}

theorem w892406 (h : w224615 D R) (l : R ≤ R') : w224615 D R' :=
  ⟨w367014 h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun i => w203318 (h.2.2 i) l⟩
theorem v182749 (h : D.v463352 D α) : w271790 D D α 0 := by
  refine ⟨h.2.2.1, ⟨by simp [ad], Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_⟩, fun y m => (add_zero (w343542 α *ᵥ y)).symm ▸ h.2.2.2 y m⟩
  have b : D.Sub ⊥ := fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _
  rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨b, zero_mem _⟩ : D.v804134 0 ≤ ⊥) u), mulVec_zero]
theorem w922323 : w249888 C M M' α = w547025 D.X (C.θ M) fun y => C.θ M' (w343542 α *ᵥ y + 0) := by
  simp only [add_zero]
  exact funext fun u => propext ⟨fun ⟨x, m, ⟨s, h, e⟩, s', h', e'⟩ => ⟨x, m, s, s', h, h', Prod.ext e e'⟩,
    fun ⟨x, m, s, s', h, h', e⟩ => ⟨x, m, ⟨s, h, congrArg Prod.fst e⟩, s', h', congrArg Prod.snd e⟩⟩
theorem v104270 (a b : w473129 D.n) (x : w295602 D.n ℝ) : v089970 (a * b) x = v089970 a (v089970 b x) := by
  unfold v089970
  rw [mulVec_mulVec, Units.val_mul]
  exact congrArg (· *ᵥ x) (Matrix.map_mul (f := Int.castRingHom ℝ))
theorem v799560 (x : w295602 D.n ℝ) : v089970 1 x = x := by
  unfold v089970
  rw [Units.val_one, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
theorem v156606 (f : ∀ i, D.w387038 M k (C.θ M · i)) {t δ : w473129 D.n} (h : δ ∈ D.w499190 M) {u} (g : w249888 C M M (w430843 t) u) : w249888 C M M (w430843 (t * δ)) u := by
  obtain ⟨x, m, ⟨s, s0, e⟩, q⟩ := g
  have m' := v080436.w308752 (inv_mem h) m
  have c : v089970 δ (v089970 δ⁻¹ x) = x := by rw [← v104270, mul_inv_cancel, v799560]
  have k : ∀ γ ∈ D.w499190 M, ∀ y ∈ D.X, ∃ s : ℂ, C.θ M (v089970 γ y) = s • C.θ M y := fun γ a y b => ⟨_, funext fun i => (f i).2 γ a y b⟩
  obtain ⟨a, ha⟩ := k δ h _ m'
  obtain ⟨b, hb⟩ := k _ (inv_mem h) x m
  rw [c] at ha
  refine ⟨_, m', ?_, by rw [v080436.w442933, v104270, c, ← v080436.w442933]; exact q⟩
  by_cases z : a = 0
  · rw [z, zero_smul] at ha
    exact ⟨1, one_ne_zero, by rw [e, hb, ha]; simp⟩
  · exact ⟨s * a, mul_ne_zero s0 z, by rw [e, mul_smul, ← ha]⟩
theorem w253539 (h : w224615 D R) : ‖D.y₀‖ ≤ R + 1 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
  have := (K.w891315.w085240 R _ (K.w891315.w174985 Complex.ofRealHom (h.2.2 (i, ())))).1
  exact (Complex.norm_real _).symm.trans_le this

theorem w413949 : w029631 := fun F S g nm red cone w589918 mult w010973 dep w172795 fin D R sd => by
  have up : ∀ {j} R, j ≤ 99 → F^[j] R ≤ w733626 F R := fun R h => w429721 g h R
  have le : ∀ R, R ≤ F R := w014652 g (Nat.zero_le 9)
  have w144888 : ∀ {a b}, a ≤ (b + 3) ^ 3 → a ≤ F b := fun h => (w069397 h).trans (w014652 g (by omega) _)
  have w905775 : ∀ b : ℕ, 4 * b + 1 ≤ (b + 3) ^ 3 := fun b => by nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 2)]
  have w166225 : ∀ {R}, w224615 D R → v080436 3 R := fun h => ⟨by omega, dvd_rfl, le_trans (by norm_num) h.1⟩
  have z0 : ∀ {R}, w224615 D R → w436018 ℝ R (0 : w295602 D.n ℝ) := fun h j => w060607.w031921 (le_trans (by norm_num) h.1)
  have u1 : F R ≤ w733626 F R := up (j := 1) R (by omega)
  have w780697 : F (F R) ≤ w733626 F R := up (j := 2) R (by omega)
  have w595790 : 65536 ≤ R := sd.1
  have lR := le R
  obtain ⟨c, hc, -⟩ := (w589918 D R _ sd le_rfl).1
  have w074350 := nm.nm D 3 R sd (w166225 sd)
  obtain ⟨k, hk, -, -, w357546, -⟩ := w074350.bs
  have my : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  refine ⟨c, ⟨w367014 sd.1 (lR.trans u1), (w144888 ?_).trans w780697, k, hk.trans u1, w357546⟩, fun y m => ⟨?_, ?_⟩, mult D R _ sd u1, ?_, fun m => ?_, fun q q0 => ?_⟩
  · have := w905775 (F R); have := w074350.r; have := sd.2.1.1; omega
  · refine ((cone D R _ sd le_rfl).1 y m).2.1.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h : F R ^ F R ≤ w733626 F R := ((w857491 (b := F R) (by omega) (by omega)).trans (w014652 g (by omega) _)).trans w780697
    rw [w276988.v132842, mul_pow]
    exact mul_le_mul (by exact_mod_cast h) (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) u1) (by positivity) (by positivity)
  · obtain ⟨γ, h, l⟩ := w010973 D R _ sd u1 k w357546 y m
    refine ⟨γ, h, le_trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)) l⟩
    have p : 0 ≤ ‖(S.C D).θ 3 y‖ ^ 2 * v376252 D y ^ k := mul_nonneg (by positivity) (pow_nonneg (norm_nonneg _) _)
    have p' := norm_nonneg (v089970 γ y)
    exact le_trans (by nlinarith [mul_nonneg p p']) (le_self_pow₀ (by nlinarith [mul_nonneg p p']) (by omega))
  · have b := c.bij.2 _ my
    have p : (0 : ℝ) < w733626 F R := Nat.cast_pos.2 (by omega)
    have l : R + 1 ≤ F R := w144888 (by have := w905775 R; omega)
    refine ⟨_, b.1, (1 / w733626 F R) ^ w733626 F R, by positivity, _, le_rfl, fun t r ht e => ?_⟩
    rw [b.2.1] at e ⊢
    obtain ⟨i₀, I, h⟩ := w172795 D (F R) _ (w892406 sd lR) w780697 c hc _ ⟨my, (w253539 sd).trans (by exact_mod_cast l)⟩ t r ht
      (by rw [e, ← mul_pow, one_div_mul_eq_div])
    exact ⟨i₀, I, h.1, h.2.1, h.2.2.1, fun v m => (h.2.2.2.1 v m).2.2, h.2.2.2.2⟩
  · obtain ⟨q, l, q0, h⟩ := dep D (w733626 F R + m) _ (w892406 sd (by omega)) (up (j := 1) _ (by omega))
    have p : (0 : ℝ) < w733626 F (w733626 F R + m) := Nat.cast_pos.2 (by omega)
    refine ⟨q, l, _, inv_pos.2 p, q0, fun y my => (h m (by omega) y my).imp fun α h => ⟨h.1, (inv_mul_le_iff₀ p).2 h.2⟩⟩
  · have s0 : w224615 D (w733626 F R + q) := w892406 sd (by omega)
    obtain ⟨M, a, 𝒜, l, o, lv, sq, h⟩ := fin D _ _ s0 le_rfl q (by omega) q0
    generalize w733626 F R + q = T at s0 l sq ⊢
    have s1 := w892406 s0 (le T)
    have s2 := w892406 s1 (le _)
    obtain ⟨q', d, dq⟩ := lv.2.1
    have w234606 : v080436 M (F T) := ⟨lv.1, (dvd_mul_right 3 _).trans d, by omega⟩
    have w872806 : v080436 M (F (F T)) := ⟨w234606.1, w234606.2.1, w234606.2.2.trans (le _)⟩
    have w830720 := nm.nm D M _ s1 w234606
    have w470857 := nm.nm D 3 _ s1 (w166225 s1)
    obtain ⟨k', -, -, -, w605472, -⟩ := w830720.bs
    refine ⟨M, a, 𝒜, w016176.mono ⟨⟨lv, o⟩, ⟨w144888 ?_, w203318 w830720.ζ (le _), w203318 w470857.ζ (le _)⟩, fun i => ?_, fun γ hγ => ?_⟩
      (show F (F (F T)) ≤ _ from up (j := 3) T (by omega)), h⟩
    · have := w905775 (F (F T)); have := w830720.r; have := w470857.r; have := s2.2.1.1; have := le (F T); omega
    · rw [w922323]
      exact w474077 (nm.w779923 D D _ 0 M 3 _ s1 s1 w234606 (w166225 s1) (sq i) (z0 s1) (v182749 (dq i).1.1)) (le _)
    · obtain ⟨t, st, t1, hδ⟩ := ((red D _ s1).2.2 M w234606.1 w234606.2.2).2 γ (v080436.w784756 hγ fun _ _ => one_dvd _)
      have e : w249888 (S.C D) M M (w430843 γ) = w249888 (S.C D) M M (w430843 t) := funext fun u => propext
        ⟨fun p => by simpa using v156606 w605472 (inv_mem hδ) p, fun p => by simpa using v156606 w605472 hδ p⟩
      rw [e, w922323]
      exact nm.w779923 D D _ 0 M M _ s2 s2 w872806 w872806 (fun i j => w060607.w511838 (st i j).1 (le_trans (by norm_num) s2.1)) (z0 s2) (v182749 (v080436.w287438 t1))

theorem w217679 : w952184 := fun sz F S g w413949 D R sd y k _ r i w425014 => by
  obtain ⟨c, h⟩ := w413949 D R sd
  obtain ⟨e, l, H⟩ := sz D _ c F _ g h
  have g1 := N.w308532 g
  have g2 := N.w603612 g1
  have w595790 : 65536 ≤ R := sd.1
  have w702372 : R ≤ w733626 F R := w014652 g1 (Nat.zero_le 9) R
  have l1 : F R ≤ v023688 (w733626 F) R := (w429721 g (j := 1) (k := 99) (by omega) R).trans (w429721 g1 (j := 1) (k := w733626 F R) (by omega) R)
  have w079641 : e ≤ w733626 (v023688 (w733626 F)) R := l.trans ((g2.mono l1).trans (w429721 g2 (j := 2) (k := 99) (by omega) R))
  obtain ⟨p, s, s0, q⟩ := H y k r i w425014
  have o : (1 : ℝ) ≤ Module.finrank ℚ k + 2 := by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]
  have m := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ o w079641) (nonneg_of_mul_nonneg_right p (by positivity))
  exact ⟨p.trans m, s, s0, fun i => ⟨(q i).1, (q i).2.1, fun σ => ((q i).2.2 σ).trans (Real.exp_le_exp.2 m)⟩⟩
end w399838.Z.w536213
