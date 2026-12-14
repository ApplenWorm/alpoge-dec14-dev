import P.M83655
import P.M58209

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

end

noncomputable section
namespace w439130.w078010
open NumberField w439130.v274497 w439130.v274497.w434779 w735159
open w439130.One (lead w255620)

namespace w220652
variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

theorem w966317 {w : FinitePlace F} {κ : v088177 (Fin s ⊕ Fin r)} {u : F} (hu : u ≠ 0)
    (huw : w u ≤ 1) (w068746 : κ.kind = 1 → κ.e κ.i₀ ≠ 0) (hwe : κ.kind = 1 → w (κ.e κ.i₀) = 1)
    (i l : Fin s ⊕ Fin r) : w (w633279 κ u i l) ≤ 1 := by
  by_cases hk : κ.kind = 1
  · have hM := w042962 (Int.cast_ne_zero.2 (w068746 hk) : (κ.e κ.i₀ : F) ≠ 0) hu
    simp only [w633279, hk, ↓reduceIte, Matrix.inv_eq_right_inv hM, w211331,
      Matrix.updateCol_apply]
    split_ifs with hl hi
    · rw [map_div₀, hwe hk, div_one]
      exact huw
    · rw [show -(κ.e i : F) = ((-κ.e i : ℤ) : F) by push_cast; rfl, map_div₀, hwe hk, div_one]
      exact w562421 w _
    · rw [Matrix.one_apply]
      split_ifs <;> simp
  · simp only [w633279, hk, ↓reduceIte, Matrix.one_apply]
    split_ifs <;> simp

omit [NumberField F] in
theorem w157697 (w837922 : w255620) (w635243 : v628191) {w : AbsoluteValue F ℝ}
    (hna : IsNonarchimedean w) {M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F}
    (hM : ∀ l k, w (M l k) ≤ 1) :
    (∀ l i, w ((v259879 M (w399883 w M)).1 l i) ≤ 1) ∧
      ∀ i k, w ((v259879 M (w399883 w M)).2 i k) ≤ 1 := by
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
    obtain ⟨hY, hB, -⟩ := hF.2.2.2.2.2 w hτ 1 (Or.inr ⟨le_rfl, hna⟩)
    exact ⟨hY, fun i k => by simpa using hB k 1 (fun l => hM l k) i⟩
  · refine ⟨hM, fun i k => ?_⟩
    change w ((1 : Matrix (Fin (s + r)) (Fin (s + r)) F) i k) ≤ 1
    rw [Matrix.one_apply]
    split_ifs <;> simp

end w220652
open w220652

theorem w234154 : w220652 := by
  intro w837922 w635243 F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j w i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hK, hMin, -⟩ := hP
  obtain ⟨hu, -, hfin, -⟩ := hK
  obtain ⟨w468858, w688553, -, huw, w354342, w313712⟩ := hfin w
  have w407711 := (hu false).1
  obtain ⟨w353262, horder⟩ := hC.2.1 (d.κ₁ w) w468858
    fun j => w399883 w.1 (d.w326119 ch (d.κ₁ w) j)
  replace w353262 : ch.shape (d.w074855 ch w) = d.κ₁ w := w353262
  replace horder : ch.order (d.w074855 ch w) =
      fun j : Fin (s + 1) => w399883 w.1 (d.w326119 ch (d.κ₁ w) j) := horder
  have hΦ : ∀ a b, w (w633279 (d.κ₁ w) (d.u false) a b) ≤ 1 :=
    w966317 w407711 huw w468858.2.2 fun h => (w313712 h).2
  have hM : ∀ (w403562 : ℕ) l w219224, w (d.w326119 ch (d.κ₁ w) w403562 l w219224) ≤ 1 := by
    intro w403562 l w219224
    simp only [w329416.w326119, w688553, w329416.w885375, Bool.false_eq_true, ↓reduceIte,
      one_pow, Matrix.diagonal_one, Matrix.mul_one]
    by_cases hk : (w219224 : ℕ) < w403562 ∧ (w219224 : ℕ) < s
    · simpa [Matrix.mul_apply, w329416.v761929, hk] using (hMin.2.2.1 l ⟨w219224, hk.2⟩).1 w
    · simpa [Matrix.mul_apply, w329416.v761929, hk] using hΦ l (ch.π w403562 w219224)
  have hfac : ∀ j₀ : Fin (s + 1),
      (∀ l i, w ((d.w748518 ch (d.w074855 ch w) j₀).1 l i) ≤ 1) ∧
        ∀ i k', w ((d.w748518 ch (d.w074855 ch w) j₀).2 i k') ≤ 1 := by
    intro j₀
    rw [w329416.w748518, w353262, horder]
    dsimp only
    rw [Fin.ofNat_val_eq_self]
    exact w157697 w837922 w635243 (fun x y => w.add_le x y) (hM j₀)
  have w316654 := hfac (j.getD 0)
  rcases i with (((_ | l) | l) | ⟨_ | l, i⟩) | _ | q
  · simpa [w308973.v493246, w329416.w758493, w329416.v157218, w353262, w688553] using huw
  · simpa [w308973.v493246, w329416.w758493, w329416.v157218, w353262, w688553] using (w354342 l).1
  · simp only [w308973.v493246, w329416.w758493, w329416.v157218, w353262, w688553, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    convert (w354342 l).2 using 2
    by_cases w053627 : (d.κ₁ w).kind = 2 <;>
      simp only [w053627, ↓reduceIte, pow_one, pow_zero, add_zero, zpow_add₀ w407711, zpow_one, zpow_neg,
        div_eq_mul_inv, mul_inv, inv_inv] <;> ring
  · simp only [w308973.v493246, w329416.w758493, w329416.v157218, w353262, w688553, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact w316654.1 _ _ | simp
  · simp only [w308973.v493246, w329416.w758493, w329416.v157218, w353262, w688553, Sum.elim_inl,
      Sum.elim_inr, Option.getD]
    split_ifs <;> first | exact w316654.1 _ _ | simp
  · simp [w308973.v493246, w329416.w758493, w329416.v157218, w329416.w885375, w353262, w688553]
  · simpa [w308973.v493246, w329416.w758493, w329416.v157218] using w316654.2 q.1 q.2

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open NumberField Module w439130.V w439130.w906888 w439130.v274497
open w351061 (ht)

namespace w483049
variable {F : Type} [Field F]

theorem w130984 (hD : v628191) {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) F)
    (τ : Fin n ≃ ι) (i : Fin n) : (v259879 M τ).2 i i ≠ 0 := by
  unfold v259879
  split_ifs with h
  · obtain ⟨Y, B, w881476⟩ := hD F ι n M τ h
    have hF : v409455 M τ _ _ := Classical.epsilon_spec
      (p := fun p : Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F => v409455 M τ p.1 p.2)
      ⟨(Y, B), w881476⟩
    intro h0
    have h1 := hF.2.2.1 i
    rw [h0, zero_mul] at h1
    exact h i.succ h1.symm
  · simp

theorem w570627 (w : AbsoluteValue F ℝ) {X P u v : F} (hX : X ≠ 0) (hP : P ≠ 0) (hu : u ≠ 0)
    (w573381 : v ≠ 0) (D N p q : ℕ) :
    Real.log (w (X ^ D * P ^ N / (u ^ p * v ^ q))) =
      D * Real.log (w X) + N * Real.log (w P) - (p * Real.log (w u) + q * Real.log (w v)) := by
  have hX' := (w.pos hX).ne'
  have hP' := (w.pos hP).ne'
  have hu' := (w.pos hu).ne'
  have hv' := (w.pos w573381).ne'
  rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    Real.log_div (mul_ne_zero (pow_ne_zero _ hX') (pow_ne_zero _ hP'))
      (mul_ne_zero (pow_ne_zero _ hu') (pow_ne_zero _ hv')),
    Real.log_mul (pow_ne_zero _ hX') (pow_ne_zero _ hP'),
    Real.log_mul (pow_ne_zero _ hu') (pow_ne_zero _ hv'),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]

theorem w880236 {ι : Type} (s : Finset ι) (f a b c m : ι → ℝ) (D N p : ℝ)
    (h : ∀ i ∈ s, f i = D * a i + N * b i - c i + p * m i) :
    ∑ i ∈ s, f i = D * ∑ i ∈ s, a i + N * ∑ i ∈ s, b i - ∑ i ∈ s, c i + p * ∑ i ∈ s, m i := by
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]

theorem w609504 [NumberField F] {y : F} {T : Finset (FinitePlace F)}
    (h : Function.mulSupport (fun w : FinitePlace F => w y) ⊆ T) {w : FinitePlace F}
    (hw : w ∉ T) : Real.log (w y) = 0 := by
  have h1 : w y = 1 := by
    by_contra h'
    exact hw (h h')
  rw [h1, Real.log_one]

theorem w088419 {a b c e : ℝ} (he : 0 < e) (h : a + e * b ≤ c) : a / e + b ≤ c / e := by
  rw [div_add' _ _ _ he.ne', div_le_div_iff_of_pos_right he]
  linarith [mul_comm b e]

theorem w372631 {e N G D R X Y : ℝ} (he : e ≠ 0) :
    e * (N * (G / e) - D * (R / e) - X - Y) = N * G - D * R - e * X - e * Y := by
  field_simp

end w483049

open w483049 in
theorem w167294 : w483049 := by
  intro _ hD hG hM hE F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC e j hj
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, w552858, -, w774704, -, -, hK, -, -, -⟩ := id hP
  obtain ⟨hu, hinf, hfin, w937357⟩ := id hK
  classical
  have hx : ∀ l, d.x l ≠ 0 := w552858.ne_zero
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hX : (∏ l, d.x l) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hx l
  have hb : ∀ f i, (d.w748518 ch f j).2 i i ≠ 0 := fun f i =>
    w130984 hD _ _ i
  have w523364 : ∀ f, (∏ i : Fin (s + r) with j.val ≤ i.val, (d.w748518 ch f j).2 i i) ≠ 0 :=
    fun f => Finset.prod_ne_zero_iff.2 fun i _ => hb f i
  have w269974 : (0 : ℕ) < d.v563462 := Nat.ceil_pos.2 (Real.exp_pos _)
  have w573381 : ∀ a, d.w885375 a ≠ 0 := by
    intro a
    cases a
    · simp [w329416.w885375]
    · simp [w329416.w885375, w269974.ne']
  have w463900 : ∀ (w : AbsoluteValue F ℝ) (f : φ), Real.log (w ((d.v157218 ch e).β (some j) f)) =
      d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.w316019 j - 1 : ℕ) : ℝ) *
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.w748518 ch f j).2 i i)) -
        ((ch.shape f).v798554 d.D d.W * Real.log (w (d.u (ch.shape f).real)) +
          d.v440608 j * Real.log (w (d.w885375 (ch.shape f).real))) := by
    intro w f
    have h1 := w570627 w hX (w523364 f) (hu (ch.shape f).real).1 (w573381 (ch.shape f).real) d.D
      (d.T - 2 * d.w316019 j - 1) ((ch.shape f).v798554 d.D d.W) (d.v440608 j)
    have h2 : Real.log (w (∏ i : Fin (s + r) with j.val ≤ i.val, (d.w748518 ch f j).2 i i)) =
        ∑ i : Fin (s + r) with j.val ≤ i.val, Real.log (w ((d.w748518 ch f j).2 i i)) := by
      rw [map_prod, Real.log_prod (fun i _ => (w.pos (hb f i)).ne')]
    rw [h2] at h1
    exact h1
  have w095974 : ∀ v, ch.shape (d.w546580 ch v) = d.w568087 v := fun v =>
    (hC.2.1 (d.w568087 v) (hinf v).1 _).1
  have w133215 : ∀ w, ch.shape (d.w074855 ch w) = d.κ₁ w := fun w =>
    (hC.2.1 (d.κ₁ w) (hfin w).1 _).1
  have w933491 : ∀ v : InfinitePlace F,
      Real.log (v ((d.v157218 ch e).β (some j) (d.w546580 ch v))) =
        d.D * Real.log (v (∏ l, d.x l)) + ((d.T - 2 * d.w316019 j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (v ((d.w748518 ch (d.w546580 ch v) j).2 i i)) -
          ((d.w568087 v).v798554 d.D d.W * Real.log (v (d.u true)) + d.v440608 j * -d.w220600) := by
    intro v
    have h1 := w463900 v.1 (d.w546580 ch v)
    have h2 : v.1 (d.w885375 true) = ((d.v563462 : ℕ) : ℝ)⁻¹ := by
      simp only [w329416.w885375, ite_true, map_inv₀]
      exact congrArg _ (InfinitePlace.map_natCast v d.v563462)
    rw [w095974 v, (hinf v).2.1, h2, Real.log_inv] at h1
    exact h1
  have w660528 : ∀ w : FinitePlace F,
      Real.log (w ((d.v157218 ch e).β (some j) (d.w074855 ch w))) =
        d.D * Real.log (w (∏ l, d.x l)) + ((d.T - 2 * d.w316019 j - 1 : ℕ) : ℝ) *
          ∑ i : Fin (s + r) with j.val ≤ i.val,
            Real.log (w ((d.w748518 ch (d.w074855 ch w) j).2 i i)) -
          (d.κ₁ w).v798554 d.D d.W * Real.log (w (d.u false)) := by
    intro w
    have h1 := w463900 w.1 (d.w074855 ch w)
    have h2 : w.1 (d.w885375 false) = 1 := by simp [w329416.w885375]
    rw [w133215 w, (hfin w).2.1, h2, Real.log_one, mul_zero, add_zero] at h1
    exact h1
  have w636690 : (Function.mulSupport fun w : FinitePlace F => w (∏ l, d.x l)).Finite :=
    FinitePlace.mulSupport_finite hX
  have hbf : ∀ f i, (Function.mulSupport fun w : FinitePlace F =>
      w ((d.w748518 ch f j).2 i i)).Finite := fun f i => FinitePlace.mulSupport_finite (hb f i)
  let T : Finset (FinitePlace F) := S ∪ w636690.toFinset ∪
    Finset.univ.biUnion fun f => Finset.univ.biUnion fun i => (hbf f i).toFinset
  have w018205 : Function.mulSupport (fun w : FinitePlace F => w (∏ l, d.x l)) ⊆ ↑T := fun w hw =>
    Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (w636690.mem_toFinset.2 hw)))
  have w789912 : ∀ f i, Function.mulSupport (fun w : FinitePlace F =>
      w ((d.w748518 ch f j).2 i i)) ⊆ ↑T := fun f i w hw =>
    Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ _,
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (hbf f i).mem_toFinset.2 hw⟩⟩))
  have hST : S ⊆ T := fun w hw => Finset.mem_union_left _ (Finset.mem_union_left _ hw)
  have w881420 : ∀ w ∉ S, (((d.κ₁ w).v798554 d.D d.W : ℕ) : ℝ) = 0 := by
    intro w hw
    simp [v088177.v798554, (hfin w).2.2.1 hw]
  have hGf : ∀ w ∉ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.w748518 ch (d.w074855 ch w) j).2 i i)) = 0 := fun w hw =>
    Finset.sum_eq_zero fun i _ => w609504 (w789912 _ i) hw
  have w495274 : ∑ᶠ w : FinitePlace F,
      Real.log (w ((d.v157218 ch e).β (some j) (d.w074855 ch w))) =
      ∑ w ∈ T, Real.log (w ((d.v157218 ch e).β (some j) (d.w074855 ch w))) := by
    refine finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun w738511 => hw ?_
    beta_reduce
    rw [w660528 w, w609504 w018205 w738511, hGf w w738511,
      w881420 w fun h => w738511 (hST h)]
    ring
  have w855198 : ∑ᶠ w : FinitePlace F, ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.w748518 ch (d.w074855 ch w) j).2 i i)) =
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.w748518 ch (d.w074855 ch w) j).2 i i)) :=
    finsum_eq_sum_of_support_subset _ fun w hw => by_contra fun w738511 => hw (hGf w w738511)
  have w926895 := w880236 Finset.univ
    (fun v : InfinitePlace F => (v.mult : ℝ) *
      Real.log (v ((d.v157218 ch e).β (some j) (d.w546580 ch v))))
    (fun v => (v.mult : ℝ) * Real.log (v (∏ l, d.x l)))
    (fun v => (v.mult : ℝ) * ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (v ((d.w748518 ch (d.w546580 ch v) j).2 i i)))
    (fun v => (v.mult : ℝ) * ((d.w568087 v).v798554 d.D d.W : ℕ) * Real.log (v (d.u true)))
    (fun v => (v.mult : ℝ)) d.D ((d.T - 2 * d.w316019 j - 1 : ℕ) : ℝ) (d.v440608 j * d.w220600)
    (fun v _ => by rw [w933491 v]; ring)
  have E2 := w880236 T
    (fun w : FinitePlace F => Real.log (w ((d.v157218 ch e).β (some j) (d.w074855 ch w))))
    (fun w => Real.log (w (∏ l, d.x l)))
    (fun w => ∑ i : Fin (s + r) with j.val ≤ i.val,
      Real.log (w ((d.w748518 ch (d.w074855 ch w) j).2 i i)))
    (fun w => ((d.κ₁ w).v798554 d.D d.W : ℕ) * Real.log (w (d.u false)))
    (fun _ => 0) d.D ((d.T - 2 * d.w316019 j - 1 : ℕ) : ℝ) 0
    (fun w _ => by rw [w660528 w]; ring)
  have w311448 : ∑ w ∈ T, ((d.κ₁ w).v798554 d.D d.W : ℕ) * Real.log (w (d.u false)) =
      ∑ w ∈ S, ((d.κ₁ w).v798554 d.D d.W : ℕ) * Real.log (w (d.u false)) :=
    (Finset.sum_subset hST fun w _ w945463 => by rw [w881420 w w945463, zero_mul]).symm
  have w209888 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (∏ l, d.x l)) +
      ∑ w ∈ T, Real.log (w (∏ l, d.x l)) = 0 := by
    have h1 := congrArg Real.log (NumberField.prod_abs_eq_one hX)
    rw [finprod_eq_prod_of_mulSupport_subset _ w018205, Real.log_one,
      Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (v.1.pos hX).ne')
        (Finset.prod_ne_zero_iff.2 fun w _ => (w.1.pos hX).ne'),
      Real.log_prod (fun v _ => pow_ne_zero _ (v.1.pos hX).ne'),
      Real.log_prod (fun w _ => (w.1.pos hX).ne')] at h1
    simpa only [Real.log_pow] using h1
  have w608183 : d.w464261 ch j = -(∑ v : InfinitePlace F, (v.mult : ℝ) *
      ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (v ((d.w748518 ch (d.w546580 ch v) j).2 i i)) +
      ∑ w ∈ T, ∑ i : Fin (s + r) with j.val ≤ i.val,
        Real.log (w ((d.w748518 ch (d.w074855 ch w) j).2 i i))) := by
    rw [w329416.w464261, w855198]
  have w248003 : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have w221876 : 0 ≤ v115335 d S / finrank ℚ F := by
    refine div_nonneg (neg_nonneg.2 (Finset.sum_nonpos fun w _ => ?_)) hd.le
    exact Real.log_nonpos (w.1.nonneg _) (hfin w).2.2.2.1
  have hR1 : v115335 d S / finrank ℚ F ≤ 2 * d.K * d.J := by
    rw [div_le_iff₀ hd]
    have h1 : v115335 d S ≤ 2 * finrank ℚ F * ∑ l, ht (d.x l) :=
      hE F (Fin s ⊕ Fin r) d.K d.D d.W d.x d.J d.u d.w568087 d.κ₁ S hx hK
    have h2 := mul_le_mul_of_nonneg_left w774704 (show (0 : ℝ) ≤ 2 * finrank ℚ F by positivity)
    linarith
  have w169087 := w088419 hd (hG ‹_› hD F s r φ d k θ g 𝓛 c V A S ch hP hC j)
  have w592248 := hM F s r φ d k θ g 𝓛 c V A S ch hP hC j hj (v115335 d S / finrank ℚ F)
    (d.w464261 ch j / finrank ℚ F) w221876 hR1 (by linarith [w169087])
  have w310593 := mul_le_mul_of_nonneg_left w592248 hd.le
  rw [w372631 hd.ne'] at w310593
  have w453659 := congrArg (fun z : ℝ => (d.D : ℝ) * z) w209888
  have w880662 := congrArg (fun z : ℝ => ((d.T - 2 * d.w316019 j - 1 : ℕ) : ℝ) * z) w608183
  simp only [mul_add, mul_zero, mul_neg] at w453659 w880662
  rw [w136331, w495274, w926895, E2, w311448, w248003]
  unfold v115335 at w310593
  linarith

end w439130.w078010

end
