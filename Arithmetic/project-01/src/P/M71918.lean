import P.M37371

noncomputable section
namespace w439130.w078010
open NumberField w439130.V.v817492 w439130.w906888 w439130.v274497
open w439130.One (lead w255620)
open w351061 (ht)

namespace w561054
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem w552000 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem w186525 {γ : Type} [Fintype γ] (c : γ → F) : 1 ≤ v319926 c := by
  unfold v319926
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => w552000 (c j)]

omit [NumberField F] in
theorem w904142 (K : Type) [Field K] [NumberField K] : 0 ≤ w836812 K := by
  unfold w836812
  have hd : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg _)

omit [NumberField F] in
theorem w083531 (K : Type) [Field K] [NumberField K] : 0 ≤ w697787 K := by
  unfold w697787
  linarith [Real.log_natCast_nonneg (Module.finrank ℚ K), w904142 K]

theorem w124439 (w727006 : w575420) {g : ℕ} (hg : 0 < g) : 0 < v538031 0 2 g :=
  hg.trans_le (((w727006 0).2.2 (w522146 0) (w727006 0).1).1 0 (9 ^ 2) g g (Nat.zero_le _) le_rfl)

theorem w470778 (d : w329416 F s r) : 1 ≤ d.v563462 :=
  Nat.ceil_pos.2 (Real.exp_pos _)

theorem w217490 (d : w329416 F s r) (w513829 : 0 < d.J) (hK : 0 < d.K) (hT : 0 < d.T) :
    0 < d.w220600 := by
  unfold w329416.w220600 w329416.v563462
  apply Real.log_pos
  have h1 : (1 : ℝ) < Real.exp (d.J / (10 * d.K * d.T)) := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by positivity)
  have h2 : 1 < ⌈Real.exp (d.J / (10 * d.K * d.T))⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast h1)
  exact_mod_cast h2

theorem w290242 {x A t : ℝ} {m N : ℕ} (hx : x ≤ Real.exp A) (ht : 0 < t)
    (hN : A + m * Real.log 2 ≤ N * Real.log t) : x * t⁻¹ ^ N ≤ ((2 : ℝ) ^ m)⁻¹ := by
  have h1 : t⁻¹ ^ N = Real.exp (-(N * Real.log t)) := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos ht N), inv_pow]
  have h2 : ((2 : ℝ) ^ m)⁻¹ = Real.exp (-(m * Real.log 2)) := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
  rw [h1, h2]
  calc x * Real.exp (-(N * Real.log t)) ≤ Real.exp A * Real.exp (-(N * Real.log t)) :=
        mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
    _ = Real.exp (A - N * Real.log t) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(m * Real.log 2)) := Real.exp_le_exp.2 (by linarith)

theorem w518006 {a ℓ : ℝ} (hℓ : 0 < ℓ) : a ≤ (⌈a / ℓ⌉₊ : ℕ) * ℓ :=
  (div_le_iff₀ hℓ).1 (Nat.le_ceil _)

theorem w764874 {φ : Type} (d : w329416 F s r) (ch : w486665 s r φ)
    (w : InfinitePlace F) (hℓ : 0 < d.w220600) (hν : ∀ l a, w (d.ν l a) ≤ Real.exp (d.L a))
    {κ : v088177 (Fin s ⊕ Fin r)} (w578897 : κ.kind ≠ 1) (w688553 : κ.real = true) (w403562 : ℕ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    w (d.w326119 ch κ w403562 l k) ≤ ((2 : ℝ) ^ (s + r) ^ 2)⁻¹ := by
  rw [w329416.w326119, w633279]
  simp only [w578897, w329416.w885375, w688553, ↓reduceIte, Matrix.one_mul, Matrix.mul_diagonal]
  rw [map_mul, map_pow, map_inv₀, InfinitePlace.map_natCast]
  have w890153 : (0 : ℝ) < d.v563462 := by exact_mod_cast w470778 d
  by_cases hk : (k : ℕ) < w403562 ∧ (k : ℕ) < s
  · refine w290242 (A := max (d.L ⟨k, hk.2⟩) 0) ?_ w890153 ?_
    · simp only [w329416.v761929, hk, and_self, ↓reduceDIte]
      exact (hν l _).trans (Real.exp_le_exp.2 (le_max_left _ _))
    · simp only [w329416.size, hk, and_self, ↓reduceDIte]
      exact w518006 hℓ
  · refine w290242 (A := 0) ?_ w890153 ?_
    · simp only [w329416.v761929, hk, ↓reduceDIte, Real.exp_zero]
      split_ifs <;> simp
    · simp only [w329416.size, hk, ↓reduceDIte, zero_add]
      exact w518006 hℓ

omit [NumberField F] in
theorem w157697 (w837922 : w255620) (w635243 : v628191) {w : AbsoluteValue F ℝ}
    {M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F}
    (hM : ∀ l k, w (M l k) ≤ ((2 : ℝ) ^ (s + r) ^ 2)⁻¹) :
    (∀ l i, w ((v259879 M (w399883 w M)).1 l i) ≤ 1) ∧
      ∀ i k, w ((v259879 M (w399883 w M)).2 i k) ≤ 1 := by
  have hc : ((2 : ℝ) ^ (s + r) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  unfold v259879
  split_ifs with h
  · set τ := w399883 w M
    obtain ⟨Y, B, w881476⟩ := w635243 F _ _ M τ h
    have hF := Classical.epsilon_spec (p := fun p : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F ×
      Matrix (Fin (s + r)) (Fin (s + r)) F => v409455 M τ p.1 p.2) ⟨(Y, B), w881476⟩
    have hτ : ∀ i l, w (One.v015178 M τ i l) ≤ w (lead M τ i.succ) := by
      obtain ⟨τ', h', hp⟩ := w837922 F _ w _ M τ (h (Fin.last _))
      exact (Classical.epsilon_spec (p := fun τ : Fin (s + r) ≃ Fin s ⊕ Fin r =>
        (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.v015178 M τ i l) ≤ w (lead M τ i.succ))
        ⟨τ', h', fun i => (hp i).1⟩).2
    obtain ⟨hY, hB, -⟩ := hF.2.2.2.2.2 w hτ _ (Or.inl le_rfl)
    refine ⟨hY, fun i k => (hB k _ (fun l => hM l k) i).trans ?_⟩
    rw [mul_inv_cancel₀ (by positivity)]
  · refine ⟨fun l i => (hM l i).trans hc, fun i k => ?_⟩
    change w ((1 : Matrix (Fin (s + r)) (Fin (s + r)) F) i k) ≤ 1
    rw [Matrix.one_apply]
    split_ifs <;> simp

end w561054
open w561054

theorem w175614 : w561054 := by
  intro w727006 w837922 w635243 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j w i
  obtain ⟨-, hs, -, hsK, w432260, -, hKW, -, -, w948687, -, -, w513829, -, -, -, hK, hMin, -⟩ := hP
  obtain ⟨hu, hinf, -, -⟩ := hK
  obtain ⟨w468858, w688553, w799798, huw, w354342⟩ := hinf w
  have w407711 := (hu true).1
  obtain ⟨w353262, horder⟩ := hC.2.1 (d.w568087 w) w468858
    fun j => w399883 w.1 (d.w326119 ch (d.w568087 w) j)
  replace w353262 : ch.shape (d.w546580 ch w) = d.w568087 w := w353262
  replace horder : ch.order (d.w546580 ch w) =
      fun j : Fin (s + 1) => w399883 w.1 (d.w326119 ch (d.w568087 w) j) := horder
  have hg : 0 < g := lt_of_lt_of_le (pow_pos (Nat.succ_pos _) _) (hKW.trans w948687)
  have w378092 : (1 : ℝ) ≤ v538031 0 2 g := by exact_mod_cast w124439 w727006 hg
  have w281186 : 0 < d.J := by
    have h1 := w186525 c
    have h2 := w083531 F
    nlinarith
  have hℓ := w217490 d w281186 (by omega) (by omega)
  have w578897 : (d.w568087 w).kind ≠ 1 := by rw [w799798]; decide
  have hfac : ∀ j₀ : Fin (s + 1),
      (∀ l i, w ((d.w748518 ch (d.w546580 ch w) j₀).1 l i) ≤ 1) ∧
        ∀ i k', w ((d.w748518 ch (d.w546580 ch w) j₀).2 i k') ≤ 1 := by
    intro j₀
    rw [w329416.w748518, w353262, horder]
    dsimp only
    rw [Fin.ofNat_val_eq_self]
    exact w157697 w837922 w635243
      (w764874 d ch w hℓ (fun l a => (hMin.2.2.1 l a).2 w) w578897 w688553 j₀)
  have w316654 := hfac (j.getD 0)
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · simpa [w308973.v493246, w329416.w758493, w329416.v157218, w353262, w688553] using huw
  · simpa [w308973.v493246, w329416.w758493, w329416.v157218, w353262, w688553] using (w354342 l).1
  · simp only [w308973.v493246, w329416.w758493, w329416.v157218, w353262, w688553, w799798, Sum.elim_inl,
      Sum.elim_inr, Option.getD, ↓reduceIte]
    convert (w354342 l).2 using 2
    simp only [pow_one, zpow_add₀ w407711, zpow_one, zpow_neg, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  · simp only [w308973.v493246, w329416.w758493, w329416.v157218, w353262, w688553, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact w316654.1 _ _ | simp
  · simp only [w308973.v493246, w329416.w758493, w329416.v157218, w353262, w688553, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact w316654.1 _ _ | simp
  · simp only [w308973.v493246, w329416.w758493, w329416.v157218, w329416.w885375, w353262, w688553,
      Sum.elim_inr, Option.elim, ↓reduceIte]
    rw [map_inv₀, InfinitePlace.map_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast w470778 d)
  · simpa [w308973.v493246, w329416.w758493, w329416.v157218] using w316654.2 q.1 q.2

end w439130.w078010
