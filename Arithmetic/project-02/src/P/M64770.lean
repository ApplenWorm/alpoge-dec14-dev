import P.M98376
import P.M89658
import P.M40766
import P.M77512

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389)
open w439130.E.w816080 (v987712 v405171)
open w439130.G (w036615 w536022)

private theorem w036494 {σ : Type} [Finite σ] (Z : σ → v936915) (w512847 : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (w080701.Loc.v361912 w512847).comp f

private theorem w962568 {σ τ : Type} (g : w354531) (φ : (σ → ℤ) → τ → ℤ) (Z : σ → v936915) :
    w060389 g (v987712 φ Z) = v987712 φ (w060389 g Z) :=
  rfl

theorem w272708 : w003868 := by
  intro w803123 w265442 w460165 w086643 A n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, w419093, -, -, -, -, w970287, hComp, -, -, -, -, -, -, -, -, -, -, -, -, w607907,
    w851231, -, -, -, -, -⟩ := w439130.E.w730737
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨w778375, w656620, w546845⟩, w285893, -⟩ := w086643 K dep τ hN hS R q m hG
  have w333706 := w803123 K dep τ hN hS
  have w862524 := w265442 K dep τ hN hS
  have w512847 : ∀ α, Loc (R.Z α) := R.w024166.1
  have hπ := hN.w987722.1
  have w143018 : v405171 (fun β : w036615 dep => (Sum.inr (β, false) : w529675 K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have side : ∀ l I, I ≠ ∅ → y l I = 0 := fun l I hI => by simpa [hI] using hy l I
  have w277716 : ∀ (β : w036615 dep) (I : K.C), |((y (G.w036615.v153197 β) I : ℤ) : ℝ)| *
      Real.exp (v115716 K dep τ (.inr (β, true)) + K.w922789) ≤ Real.exp (v115716 K dep τ (.inr (β, false)) - K.v187697 I) := by
    intro β I
    by_cases hI : I = ∅
    · subst hI
      refine (mul_le_mul_of_nonneg_right (((hy _ _).trans_eq (if_pos rfl)).trans
        (Real.exp_le_exp.2 (hN.w479782 _ _))) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by simp only [v115716]; linarith [hN.w846178.1, hN.w846178.2.2.2.1])
    · simpa [side _ I hI] using (Real.exp_pos _).le
  have w544297 : (fun l I => y l I * (((q : ℕ) : ℤ) ^ m) ^ top K τ l) = fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * v153280 K τ l) := by
    funext l I
    by_cases h : top K τ l = v153280 K τ l
    · rw [h, pow_mul]
    · have h₀ : y l ∅ = 0 := hN.w579607 (c := 1) (I := ∅) (w617458 hN w333706 hG h) (by norm_num)
        (((hy l ∅).trans_eq (if_pos rfl)).trans ((le_mul_of_one_le_left (Real.exp_pos _).le
          (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)))).trans_eq (one_mul _).symm))
      rw [show y l I = 0 from if hI : I = ∅ then hI ▸ h₀ else side l I hI, zero_mul, zero_mul]
  obtain ⟨w327204, w832956⟩ := ((w460165 K hN).2 R.Z (v115716 K dep τ) R.w024166 w333706.card.1).2.2
    (fun β : w036615 dep => (Sum.inr (β, false) : w529675 K dep)) (fun β => .inr (β, true))
    (fun β => y (G.w036615.v153197 β)) w143018 (fun _ => le_rfl) w277716
  have hW : w932892 (w060389 w327204 R.Z) (v987712 (w950052 K dep y) R.Z) (K.π / 4) := w832956
  have w026338 : w932892 (w060389 w327204 (R.Z ∘ Prod.map Sum.inl id))
      (fun (x : w001217 K dep × K.C) (ω : w131897) => v987712 (w950052 K dep y) R.Z (.inl x.1, x.2) ω) (K.π / 4) :=
    w419093 _ _ _ hW fun (x : w001217 K dep × K.C) v => v (.inl x.1, x.2)
  have w823749 : (fun (x : w001217 K dep × K.C) (ω : w131897) => v987712 (w950052 K dep y) R.Z (.inl x.1, x.2) ω) =
      R.Z ∘ Prod.map Sum.inl id := by
    funext x ω
    exact w862524.w813223 y _ x.1 x.2
  rw [w823749] at w026338
  have w040182 : dist (w327204 • R.v749107 q m) (R.v749107 q m) ≤ m * (3 * K.w485201 60) :=
    w285893 w327204 (le_trans w026338 (by linarith))
  refine ⟨w778375⁻¹ * w327204 * w778375, ?_, ?_⟩
  ·
    have hdist : dist ((w778375⁻¹ * w327204 * w778375) • R.v749107 q m) (R.v749107 q m) ≤
        2 * dist (w778375 • R.v749107 q m) (R.v749107 q m) + dist (w327204 • R.v749107 q m) (R.v749107 q m) := by
      calc dist ((w778375⁻¹ * w327204 * w778375) • R.v749107 q m) (R.v749107 q m)
          = dist (w327204 • w778375 • R.v749107 q m) (w778375 • R.v749107 q m) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul w778375, smul_inv_smul]
        _ ≤ dist (w327204 • w778375 • R.v749107 q m) (w327204 • R.v749107 q m) + dist (w327204 • R.v749107 q m) (R.v749107 q m) +
            dist (R.v749107 q m) (w778375 • R.v749107 q m) := dist_triangle4 _ _ _ _
        _ = 2 * dist (w778375 • R.v749107 q m) (R.v749107 q m) + dist (w327204 • R.v749107 q m) (R.v749107 q m) := by
            rw [_root_.dist_smul, dist_comm (R.v749107 q m)]; ring
    have w463900 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have w418460 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hG.hi.trans (by linarith [hN.w846178.1])
    have w513829 := hN.w705503
    have w341140 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.w485201 11 * K.J := by
      have h1 : K.L * K.w485201 0 = K.w485201 13 * K.J := v479324.w306008.w905924 0
      have h2 : (K.Q : ℝ) ^ 2 * K.w485201 13 = K.w485201 11 := hN.w576254 rfl
      rw [v479324.w306008.w962076] at h1
      calc K.L * ((K.Q : ℝ) ^ 2 * K.lam) = (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
        _ = K.w485201 11 * K.J := by rw [h1, ← mul_assoc, h2]
    have w776187 : K.L * K.w485201 60 = K.w485201 73 * K.J := v479324.w306008.w905924 60
    have w153027 : K.w485201 73 ≤ K.w485201 11 := hN.w841343 (by norm_num)
    have w206190 : 100 * K.w485201 11 ≤ K.w485201 10 := hN.w059576 (by norm_num)
    have w863543 := hN.w317451 11
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.w485201 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hN.w955518.le 2) hN.w885716.le))
        (mul_nonneg (by norm_num) (hN.w317451 60).le)
    calc Real.log ((q : ℕ) : ℝ) * dist ((w778375⁻¹ * w327204 * w778375) • R.v749107 q m) (R.v749107 q m)
        ≤ Real.log ((q : ℕ) : ℝ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam)) + m * (3 * K.w485201 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) w463900
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.w485201 60) := by
          ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.w485201 60) := mul_le_mul_of_nonneg_right w418460 hB
      _ = (4 * K.w485201 11 + 3 * K.w485201 73) * K.J := by
          linear_combination 4 * w341140 + 3 * w776187
      _ ≤ K.w485201 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) w513829.le
  ·
    have w926895 : w932892 (w060389 w778375 R.F) (fun (x : w536022 dep × K.C) (ω : w131897) =>
        w812860 (w318681 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (v929462 K dep τ x.1, x.2))
        (K.π / 4) :=
      w419093 _ _ _ w656620 fun (x : w536022 dep × K.C) v => v (v929462 K dep τ x.1, x.2)
    have w023921 : ∀ x, Loc (w060389 w778375 R.F x) := fun x => (w512847 _).w205776 w778375
    have w983509 : ∀ x : w536022 dep × K.C, Loc (fun ω : w131897 =>
        w812860 (w318681 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (v929462 K dep τ x.1, x.2)) :=
      fun x => w036494 R.Z w512847 fun v =>
        w812860 (w318681 K dep τ (((q : ℕ) : ℤ) ^ m)) v (v929462 K dep τ x.1, x.2)
    have E2 := w970287 _ _ _ w327204 w023921 w983509 w926895
    have w608183 : w932892 (w060389 w327204 (fun (x : w536022 dep × K.C) (ω : w131897) =>
          w812860 (w318681 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (v929462 K dep τ x.1, x.2)))
        (fun (x : w536022 dep × K.C) (ω : w131897) =>
          w812860 (w318681 K dep τ (((q : ℕ) : ℤ) ^ m)) (w950052 K dep y fun α => R.Z α ω)
            (v929462 K dep τ x.1, x.2)) (K.π / 4) :=
      w419093 _ _ _ hW fun (x : w536022 dep × K.C) v =>
        w812860 (w318681 K dep τ (((q : ℕ) : ℤ) ^ m)) v (v929462 K dep τ x.1, x.2)
    have w248003 : (fun (x : w536022 dep × K.C) (ω : w131897) =>
          w812860 (w318681 K dep τ (((q : ℕ) : ℤ) ^ m)) (w950052 K dep y fun α => R.Z α ω)
            (v929462 K dep τ x.1, x.2)) =
        v987712 (w093002 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * v153280 K τ l))
          (fun (x : w536022 dep × K.C) (ω : w131897) =>
            w812860 (w318681 K dep τ (((q : ℕ) : ℤ) ^ m)) (fun α => R.Z α ω) (v929462 K dep τ x.1, x.2)) := by
      funext x ω
      exact w544297 ▸ congrFun (w862524.w598444 (((q : ℕ) : ℤ) ^ m) y (fun α => R.Z α ω) side) x
    rw [w248003] at w608183
    have E6 := w419093 _ _ _ (w607907 _ _ _ w926895) fun (x : w536022 dep × K.C) v =>
      w093002 K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * v153280 K τ l)) v x
    have T : w932892 (w060389 w327204 (w060389 w778375 R.F))
        (v987712 (w093002 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * v153280 K τ l)) (w060389 w778375 R.F))
        (K.π / 4 + K.π / 4 + K.π / 4) :=
      w851231 _ _ _ _ _ (w851231 _ _ _ _ _ E2 w608183) E6
    have w262874 : ∀ x, Loc (w060389 w327204 (w060389 w778375 R.F) x) := fun x => ((w512847 _).w205776 w778375).w205776 w327204
    have w805789 : ∀ x, Loc (v987712 (w093002 K dep fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * v153280 K τ l))
        (w060389 w778375 R.F) x) := fun x =>
      w036494 (w060389 w778375 R.F) w023921 fun v =>
        w093002 K dep (fun l I => y l I * ((q : ℕ) : ℤ) ^ (m * v153280 K τ l)) v x
    have E7 := w970287 _ _ _ w778375⁻¹ w262874 w805789 T
    have hInv : w060389 w778375⁻¹ (w060389 w778375 R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : w060389 (w778375⁻¹ * w327204 * w778375) R.F = w060389 w778375⁻¹ (w060389 w327204 (w060389 w778375 R.F)) := by
      rw [hComp, hComp]
    rw [w962568, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)

end w439130.w906888.w682013.v992012
