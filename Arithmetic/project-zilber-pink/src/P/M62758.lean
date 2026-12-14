import P.M37562
import P.M89270
import P.M42156
import P.M36881
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680.U
open Matrix w581521.L
open W (w093127 w039537 w921278 w739545 w409063 w056596 w467740 v699051)
open N.A (w553413 w111766 w559729 Dual w103826 w117227 w779923 w448819 w030276 w112414 w973318 w857025)
open N.w931005 (w374330 v401834 w790841 w271337 w128473 w094945)
open scoped N.w931005
theorem w618565 (w : w752216) (ι : Type) [Fintype ι] : w399838.w930260.w213904 (w399838.w930260.w943200 (Fintype.card ι)) (w399838.w930260.v836415 9) w399838.w930260.w943200 fun (c₀ : ℕ) => ∀ C : ℕ, w399838.w930260.w213904 ((w399838.w930260.w943200 (Fintype.card ι)).v873474 (w399838.w930260.w943200 C)) (w399838.w930260.v836415 9) w399838.w930260.w943200 fun (e : Fin c₀ → ℕ) => ∀ (u : ℝ) (χ : Option ι → ℝ), 1 < u →
    χ none = 1 → (∀ i, 0 < χ i) → ∃ (s : Fin c₀) (a : Option ι → ℤ) (ψ : ℤ → ℝ), 0 < e s ∧ a none = 0 ∧ ψ 0 = 0 ∧
      (∀ i, Real.exp (ψ (a i)) ^ 2 * χ i ≤ u ^ (4 * e s)) ∧
      (∀ i j k l, χ k * χ l ≤ u ^ 4 * (χ i * χ j) → a i + a j ≤ a k + a l) ∧
      (∀ i j k, a k = a i + a j → ψ (a k) = ψ (a i) + ψ (a j)) ∧
      ∀ i j, a j < a i → C * (e s * Real.log u) ≤ ψ (a i) - ψ (a j) := by
  classical
  refine (w (Option ι)).v817128 fun c₀ w C => (w (C + 7)).v817128 fun e w u χ u1 h0 p => ?_
  have τ := Real.log_pos u1
  obtain ⟨s, a, φ, e0, n, h⟩ := w _ (fun i => -Real.log (χ i) / 2) τ
  have s1 : ∀ i : Option ι, ∑ x, |(Pi.single i 1 : Option ι → ℤ) x| = 1 := fun i => by
    simp [Pi.single_apply, apply_ite abs]
  have h4 : ∀ i j k l, (a i + a j - a k - a l = 0 → φ i + φ j - φ k - φ l = 0) ∧ (0 < a i + a j - a k - a l →
      (C + 7 : ℕ) * e s * Real.log u ≤ φ i + φ j - φ k - φ l) := fun i j k l => by
    have tr : ∀ p q r s : ℤ, |p + q - r - s| ≤ |p| + |q| + |r| + |s| := fun p q r s =>
      (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    have := h (fun x => (Pi.single i 1 : Option ι → ℤ) x + (Pi.single j 1 : Option ι → ℤ) x -
      (Pi.single k 1 : Option ι → ℤ) x - (Pi.single l 1 : Option ι → ℤ) x) (by
        refine (Finset.sum_le_sum fun x _ => tr _ _ _ _).trans ?_
        simp only [Finset.sum_add_distrib, s1]
        norm_num)
    simpa only [Pi.single_apply, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Int.cast_sub,
      Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] using this
  have e1 : ∀ i, φ (Function.invFun a (a i - a none + a none)) = φ i := fun i => by
    rw [sub_add_cancel]
    have := (h4 (Function.invFun a (a i)) none i none).1 (by rw [Function.invFun_eq (f := a) ⟨i, rfl⟩]; ring)
    linarith
  have e2 : (1 : ℝ) * Real.log u ≤ e s * Real.log u := mul_le_mul_of_nonneg_right (by exact_mod_cast e0) τ.le
  have w694113 : 0 ≤ C * (e s * Real.log u) := by positivity
  have u0 : 0 < u := by linarith
  simp only [Nat.cast_add, add_mul, mul_assoc, Nat.cast_ofNat] at h4
  replace n := fun i => abs_le.1 (n i)
  refine ⟨s, fun i => a i - a none, fun b => φ (Function.invFun a (b + a none)) - φ none, e0, sub_self _,
    sub_eq_zero.2 (by simpa only [sub_self] using e1 none), fun i => ?_, fun i j k l q => le_of_not_gt fun r => ?_,
    fun i j k q => ?_, fun i j q => ?_⟩
  · have := n none
    simp only [h0, Real.log_one] at this
    simp only [e1]
    rw [← Real.exp_nat_mul, ← Real.exp_log (p i), ← Real.exp_add, ← Real.exp_log (pow_pos u0 _), Real.exp_le_exp, Real.log_pow]
    push_cast
    linarith [n i]
  · have := Real.log_le_log (mul_pos (p k) (p l)) q
    rw [Real.log_mul (pow_pos u0 4).ne' (mul_pos (p i) (p j)).ne', Real.log_mul (p k).ne' (p l).ne',
      Real.log_mul (p i).ne' (p j).ne', Real.log_pow] at this
    push_cast at this
    linarith [n i, n j, n k, n l, (h4 i j k l).2 (by linarith)]
  · simp only [e1]
    linarith [(h4 i j k none).1 (by linarith)]
  · simp only [e1]
    linarith [(h4 i none j none).2 (by linarith)]
theorem w481516 (w293067 : w399838.w930260.w883958) (w079641 : w810138.v972529) (w : w752216) : w444407 := fun n => by
  choose c w910061 c0 mk using fun m => (R.w614638 w293067 w079641 m).ex
  obtain ⟨k, hk, w601501⟩ : ∃ k : ℕ → ℕ, (∀ m, (c m)⁻¹ < (2 : ℝ) ^ k m) ∧ ∀ m, w399838.w930260.w588642 (w399838.w930260.w943200 m) (w399838.w930260.w943200 (k m)) (w399838.w930260.v836415 4) :=
    ⟨fun m => ⌈(c m)⁻¹⌉₊, fun m => (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_two_pow_self), fun m => inferInstance⟩
  choose c₀ w602661 hw using fun m => (w618565 w (Fin m)).ex
  have w942729 : ∀ (f : ℕ → ℕ), ∀ m ≤ n, f m ≤ ∑ i ∈ Finset.range (n + 1), f i := fun f m l =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le l))
  refine ⟨∑ m ∈ Finset.range (n + 1), c₀ m, fun C _ => ?_⟩
  choose e be he using fun m => (hw m (10 * C)).ex
  have w747348 : ∀ m, w399838.w930260.w588642 ((w399838.w930260.w943200 m).v873474 (w399838.w930260.w943200 C)) (w399838.w930260.w943200 (Fintype.card (Fin (c₀ m)))) (w399838.w930260.v836415 10) := fun m => inferInstance
  have w583709 : ∀ m s, w399838.w930260.w588642 ((w399838.w930260.w943200 m).v873474 (w399838.w930260.w943200 C)) (w399838.w930260.w943200 (e m s)) (w399838.w930260.v836415 10) := fun m s =>
    have h1 : w399838.w930260.w588642 ((w399838.w930260.w943200 m).v873474 (w399838.w930260.w943200 C)) ((w399838.w930260.w943200 (Fintype.card (Fin m))).v873474 (w399838.w930260.w943200 (10 * C))) (w399838.w930260.v836415 1) :=
      inferInstance
    w399838.w930260.w588642.v376620 (x := w399838.w930260.w488775.w822515 (T := w399838.w930260.w943200 (e m)) (fun _ h => h s)
      (x := w399838.w930260.w488775.v570375 (x := be m) (y := w399838.w930260.w488775.v570375 (x := h1) (y := w399838.w930260.w488775.self))))
  have bs : ∀ m, w399838.w930260.w588642 ((w399838.w930260.w943200 m).v873474 (w399838.w930260.w943200 C)) (w399838.w930260.w943200 (∑ s, e m s)) (w399838.w930260.v836415 11) := fun m =>
    have : w399838.w930260.w488775 ((w399838.w930260.w943200 m).v873474 (w399838.w930260.w943200 C)) (w399838.w930260.w889322 Finset.univ (e m)) _ :=
      w399838.w930260.w488775.w650965 (x := w399838.w930260.w488775.v570375 (x := w747348 m) (y := w399838.w930260.w488775.self)) (y := fun s => w399838.w930260.w488775.v570375 (x := w583709 m s) (y := w399838.w930260.w488775.self))
    w399838.w930260.w588642.v376620 (x := w399838.w930260.w488775.v078602 (s := Finset.univ) (f := e m))
  obtain ⟨w647542, hE, w208379⟩ : ∃ w647542 : ℕ → ℕ, (∀ m, w647542 m = ∑ s, e m s) ∧
    ∀ m, w399838.w930260.w588642 ((w399838.w930260.w943200 m).v873474 (w399838.w930260.w943200 C)) (w399838.w930260.w943200 (w647542 m)) (w399838.w930260.v836415 11) := ⟨_, fun _ => rfl, bs⟩
  have w774495 : ∀ m, w399838.w930260.w588642 ((w399838.w930260.w943200 m).v873474 (w399838.w930260.w943200 C)) (w399838.w930260.w943200 ((k m + m + 1) * (10 * w647542 m))) (w399838.w930260.v836415 12) :=
    fun m => inferInstance
  refine ⟨∑ m ∈ Finset.range (n + 1), (k m + m + 1) * (10 * w647542 m), fun D X _ _ d l =>
    ⟨Finset.univ.image fun s => ((X + 2) ^ (k D.n + D.n + 1)) ^ (10 * e D.n s),
      Finset.card_image_le.trans ((Finset.card_fin _).trans_le (w942729 c₀ _ l)), fun y m => ?_⟩⟩
  obtain ⟨P, χ, wt⟩ := mk _ _ (v286093.w716345 m)
  have Y : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (X + 2) ^ (k D.n + D.n + 1) := ⟨_, rfl⟩
  have pu : ∀ i ≤ k D.n + D.n + 1, (X + 2 : ℝ) ^ i ≤ u := fun i a => hu ▸ w487574 Y a
  have w780697 := (pow_one _).ge.trans (pu 1 (by omega))
  have u1 : 1 < u := by linarith
  obtain ⟨up, lo⟩ := w647169 (c0 _) ((hk _).le.trans ((pow_le_pow_left₀ zero_le_two Y _).trans (pu _ (by omega)))) m wt
  have p : ∀ i : Option _, 0 < i.elim 1 χ := fun o => o.rec one_pos wt.2.1
  obtain ⟨s, a, ψ, e0, a0, p0, h1, h2, h3, h4⟩ := he _ u _ u1 rfl p
  have C0 := w130284 m
  have d1 : |v231836 D| ≤ u := le_trans (by rw [v231836]; exact_mod_cast d.trans (by omega)) w780697
  obtain ⟨F, E⟩ := N.A.w726275 C0 u1.le p up lo rfl a0 h2 (fun i j => w188514 (w274503 (w386199 i) (w386199 j)))
    (fun i j => w851700 (w386199 i) (w386199 j)) (fun i => w188514 (w172850 _)) w442283 w751175 (sq_le_sq' (abs_le.1 d1).1 (abs_le.1 d1).2)
  obtain ⟨h, g1, g2⟩ := N.A.w107538 C0 F E (N.A.w759925 C0 F E) ψ (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ ⟨k, q⟩
    exact q ▸ h3 i j k q) (by
    rintro _ ⟨i, rfl⟩ ⟨j, q⟩
    have := h3 i j none (by omega)
    rw [a0, p0, q] at this
    linarith)
  have w525304 : ((((X + 2) ^ (k D.n + D.n + 1)) ^ (10 * e D.n s) : ℕ) : ℝ) = u ^ (10 * e D.n s) := by rw [hu]; norm_cast
  have S : w117227 (w374330 D) (v401834 D y) (w007793 P) a ψ h (C * Real.log (u ^ (10 * e D.n s))) := ⟨C0, F, E, g1, fun i => by
    obtain ⟨v, r, q⟩ := N.A.w996406 C0 F E _ _ (w973318 i)
    convert sub_mem (N.A.w280525 C0 F E g2 _ _ q) (Submodule.smul_mem _ (ψ (a (some i))) q) using 1
    rw [lie_sub, g2 _ v r]
    module, ⟨a0, p0, mul_nonneg C.cast_nonneg (Real.log_nonneg (one_le_pow₀ u1.le))⟩, fun i j q =>
    le_trans (le_of_eq (by rw [Real.log_pow]; push_cast; ring)) (h4 i j q)⟩
  have t2 : X + 2 ≤ u ^ (10 * e D.n s) := w780697.trans (le_self_pow₀ u1.le (by omega))
  have B : w676976 D (w790841 D (-h) y) P (u ^ (10 * e D.n s)) := ⟨(w530703 D).mem _ _ m, Y.trans t2, fun i => by
    rw [← (w530703 D).w287573 h, (w530703 D).inv]
    refine (N.A.w903869 C0 u1.le p up lo S (by positivity) h1 ?_ ((w530703 D).w648953 h) i).trans
      ((pow_add u 6 _).ge.trans (pow_le_pow_right₀ u1.le (by omega)))
    rw [Fintype.card_fin]
    exact (w968726 le_rfl Y).trans (pu _ (by omega))⟩
  rw [← w525304] at S t2 B
  have r : ∀ b ∈ insert 0 (Set.range (a ∘ some)), ∃ i, b = a i := by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨none, a0.symm⟩, ⟨some i, rfl⟩]
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ s), by exact_mod_cast t2, ?_, w790841 D (-h) y, h,
    ⟨by exact_mod_cast B.2.1, B.w717044 le_rfl, (w925571 (w915505 B.1)).2 (w137654 g1 (by rw [neg_lie, lie_self, neg_zero])),
      ((w530703 D).inv h y).symm⟩, P, a ∘ some, ψ, (w146442 (w748906 a)).2 ⟨F, E⟩, fun i => ?_, p0, fun b q c q' => ?_⟩
  · rw [← pow_mul]
    refine Nat.pow_le_pow_right (by omega) (le_trans ?_ (w942729 (fun m => (k m + m + 1) * (10 * w647542 m)) _ l))
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      ((Finset.single_le_sum (f := e D.n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans_eq (hE D.n).symm))
  · rw [w748906, ← w011331, w564210]
    exact ⟨B.2.2 i, S.w881442 i⟩
  · obtain ⟨⟨i, rfl⟩, j, rfl⟩ := And.intro (r b q) (r c q')
    exact S.w938749 i j
theorem w212381 (w293067 : w399838.w930260.w883958) (w079641 : w810138.v972529) : w815268 := fun _ => w481516 w293067 w079641
end w581521.w926680.U
