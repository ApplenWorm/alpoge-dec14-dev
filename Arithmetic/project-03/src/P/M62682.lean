module
public import P.M02741
public import P.M51492

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial w439130.w056416

variable {g : ℕ}

private theorem w548793 {M : ℕ} (hM : 0 < M) : IsPrimitiveRoot (w794249 M) (8 * M ^ 2) := by
  have h := Complex.isPrimitiveRoot_exp (8 * M ^ 2) (by positivity)
  push_cast at h
  exact h

private theorem w366382 {M d : ℕ} {r : w813787 g M}
    (hr : r.IsWeightedHomogeneous (w047570 g M) d) (t : ℂ) (v : w935068 g M → ℂ) :
    w063899 (fun a => t * v a) r = t ^ d * w063899 v r := by
  induction hr using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q hp hq hp' hq' => rw [map_add, map_add, hp', hq', mul_add]
  | monomial m c hm =>
    subst hm
    simp only [w063899, aeval_monomial, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod,
      ← Finset.prod_pow_eq_pow_sum]
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun o _ => ?_
    cases o with
    | none => simp [w047570]
    | some a => simp [w047570, mul_pow]

private theorem w340045 {M : ℕ} (s : w280324 g M) (v : w935068 g M → ℂ)
    (r : w813787 g M) :
    w063899 v (w905293 s r) =
      w063899 (fun a => w794249 M ^ (s.2 a : ℕ) * v (s.1 a)) r := by
  rw [w905293, ← AlgHom.comp_apply, comp_aeval, w063899]
  refine congrArg (fun f => aeval f r) (funext fun o => ?_)
  cases o <;> simp

private theorem w474467 {M d : ℕ} (s : w280324 g M) {r : w813787 g M}
    (hr : r.IsWeightedHomogeneous (w047570 g M) d) :
    (w905293 s r).IsWeightedHomogeneous (w047570 g M) d := by
  induction hr using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _
  | add p q hp hq hp' hq' => rw [map_add]; exact hp'.add hq'
  | monomial m c hm =>
    subst hm
    have hX : ∀ o, (Option.elim o (X none) fun a =>
        (X none : w813787 g M) ^ (s.2 a : ℕ) * X (some (s.1 a))).IsWeightedHomogeneous
          (w047570 g M) (w047570 g M o) := by
      intro o
      cases o with
      | none => exact isWeightedHomogeneous_X ℚ _ none
      | some a =>
        have h := ((isWeightedHomogeneous_X ℚ (w047570 g M) none).pow (s.2 a : ℕ)).mul
          (isWeightedHomogeneous_X ℚ (w047570 g M) (some (s.1 a)))
        simpa [w047570] using h
    rw [w439130.w611278.w905293, aeval_monomial, Finsupp.weight_apply, ← zero_add (Finsupp.sum m _), algebraMap_eq]
    exact (isWeightedHomogeneous_C _ c).mul (IsWeightedHomogeneous.prod _ _ _ fun o _ => (hX o).pow _)

private theorem w116631 {M : ℕ} (q : w813787 g M) (x : w144373 g) :
    (w711769 g M q).1 x = w063899 (fun a => x.1 none * w667951 M (w144437 x.1) a) q := by
  change ((w999892.v080867 x).restrictScalars ℚ) (w711769 g M q) = _
  rw [w711769, ← AlgHom.comp_apply, comp_aeval, w063899]
  refine congrArg (fun f => aeval f q) (funext fun o => ?_)
  cases o with
  | none => exact (w999892.v080867 x).commutes _
  | some a => exact w025360 M a x

private theorem w028695 {g' M : ℕ} (j : Fin (g' + 1)) (q : w813787 (g' + 1) M) (y : w144373 g') :
    (w655594 M j q).1 y = w063899 (fun a => if (a.1 j : ℕ) = 0 then
      y.1 none * w667951 M (w144437 y.1) (a.erase j) else 0) q := by
  change ((w999892.v080867 y).restrictScalars ℚ) (w655594 M j q) = _
  rw [w655594, ← AlgHom.comp_apply, comp_aeval, w063899]
  refine congrArg (fun f => aeval f q) (funext fun o => ?_)
  cases o with
  | none => exact (w999892.v080867 y).commutes _
  | some a =>
    simp only [Option.elim_some]
    split_ifs
    · exact w025360 M _ y
    · exact map_zero _

private theorem w554461 {M d : ℕ} {q : w813787 g M}
    (hq : q.IsWeightedHomogeneous (w047570 g M) d) : w912376 d (w711769 g M q) :=
  ⟨fun τ => w063899 (w667951 M τ) q, fun x => by
    rw [w116631, w366382 hq]⟩

private theorem w912376.pow' {d : ℕ} {F : w034115 g} (hF : w912376 d F) (n : ℕ) :
    w912376 (n * d) (F ^ n) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun τ => f τ ^ n, fun x => ?_⟩
  change w999892.v080867 x (F ^ n) = _
  rw [map_pow]
  change F.1 x ^ n = _
  rw [hf, mul_pow, ← pow_mul, mul_comm d n]

private theorem w101894 {M : ℕ} (q : w813787 g M) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : w935068 g M → ℂ, ‖v‖ ≤ R → ‖w063899 v q‖ ≤ B := by
  have hc : Continuous fun v : w935068 g M → ℂ => w063899 v q := by
    have h : (fun v : w935068 g M → ℂ => w063899 v q) =
        (fun w => eval w (map (algebraMap ℚ ℂ) q)) ∘ fun v o => Option.elim o (w794249 M) v := by
      funext v
      rw [Function.comp_apply, w063899, aeval_def, eval₂_eq_eval_map]
    rw [h]
    refine (MvPolynomial.continuous_eval _).comp (continuous_pi fun o => ?_)
    cases o with
    | none => exact continuous_const
    | some a => exact continuous_apply a
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : w935068 g M → ℂ) R).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun v w573381 => (hB v (by simpa using w573381)).trans (le_max_left _ _)⟩

private theorem w709500 {g' M : ℕ} {q : w813787 (g' + 1) M} (s : w280324 (g' + 1) M)
    (j : Fin (g' + 1)) (hq : q.IsWeightedHomogeneous (w047570 (g' + 1) M) 0)
    (h : w655594 M j (w905293 s q) = 0) : w711769 (g' + 1) M q = 0 := by
  have hconst : ∀ v, w063899 v q = w063899 (fun _ => 0) q := fun v => by
    have h0 := w366382 hq 0 v
    simp only [zero_mul, pow_zero, one_mul] at h0
    exact h0.symm
  obtain ⟨t, ht⟩ := w208607 (g := g')
  have hy := congrArg (fun F : w034115 g' => F.1 ⟨fun o => o.elim 0 t, ht⟩) h
  simp only [w028695, w340045] at hy
  rw [hconst] at hy
  refine Subtype.ext (funext fun x => ?_)
  rw [w116631, hconst]
  exact hy

private def w499425 {M : ℕ} (ℓ : ℕ)
    (i : {σ : w935068 g 2 → w935068 g M // w908040 σ} × w935068 g M) :
    w813787 g M :=
  (∏ t, X (some (i.1.1 t))) * X (some i.2) ^ ℓ

private theorem w589597 {M : ℕ} (ℓ : ℕ)
    (i : {σ : w935068 g 2 → w935068 g M // w908040 σ} × w935068 g M) :
    (w499425 ℓ i).IsWeightedHomogeneous (w047570 g M) (Fintype.card (w935068 g 2) + ℓ) := by
  have h1 := IsWeightedHomogeneous.prod Finset.univ (fun t => (X (some (i.1.1 t)) : w813787 g M))
    (fun _ => 1) fun t _ => isWeightedHomogeneous_X ℚ (w047570 g M) (some (i.1.1 t))
  have h2 := (isWeightedHomogeneous_X ℚ (w047570 g M) (some i.2)).pow ℓ
  simpa [w499425, w047570] using h1.mul h2

private theorem w262468 {M : ℕ} (ℓ : ℕ)
    (i : {σ : w935068 g 2 → w935068 g M // w908040 σ} × w935068 g M)
    (v : w935068 g M → ℂ) :
    w063899 v (w499425 ℓ i) = (∏ t, v (i.1.1 t)) * v i.2 ^ ℓ := by
  simp [w499425, w063899, map_prod]

private theorem w802206 {M : ℕ} (ℓ : ℕ)
    (i : {σ : w935068 g 2 → w935068 g M // w908040 σ} × w935068 g M) :
    w711769 g M (w499425 ℓ i) = (w890875 M i.1.1).1 * w252331 M i.2 ^ ℓ := by
  rw [w890875, SubmonoidClass.coe_finsetProd]
  simp [w499425, w711769, map_prod]

private theorem w975385 {M : ℕ} [DecidableEq (w280324 g M)] {c c' C₀ : ℝ}
    (r : w280324 g M → Fin g → w813787 g M) (w779472 : w280324 g M → Fin g → ℝ)
    (B : w280324 g M → w280324 g M → Fin g → ℝ) (hB0 : ∀ s s' j, 0 ≤ B s s' j)
    (hCs : ∀ s j τ, w149763 c τ →
      ‖w063899 (w667951 M τ) (w905293 s (r s j))‖ ≤ w779472 s j * Real.exp (-c' * (τ j j).im / M ^ 2))
    (hB : ∀ s s' j (v : w935068 g M → ℂ), ‖v‖ ≤ C₀ → ‖w063899 v (w905293 s (r s' j))‖ ≤ B s s' j)
    (hC₀ : ∀ τ : Matrix (Fin g) (Fin g) ℂ, w149763 c τ → ‖w667951 M τ‖ ≤ C₀) (s : w280324 g M)
    {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w149763 c τ) :
    ‖w063899 (w667951 M τ) (w905293 s (∏ s', ∏ j, r s' j))‖ ≤
      (∑ s, (∏ j, max (w779472 s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j) *
        Real.exp (-c' * w090844 τ / M ^ 2) := by
  classical
  rw [map_prod, map_prod, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
  simp only [map_prod, norm_prod]
  have hE : 0 ≤ Real.exp (-c' * w090844 τ / M ^ 2) := (Real.exp_pos _).le
  have hA : ∀ s, 0 ≤ (∏ j, max (w779472 s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j := fun s =>
    mul_nonneg (Finset.prod_nonneg fun j _ => le_max_right _ _)
      (Finset.prod_nonneg fun s' _ => Finset.prod_nonneg fun j _ => hB0 _ _ _)
  have h1 : ∏ j, ‖w063899 (w667951 M τ) (w905293 s (r s j))‖ ≤
      (∏ j, max (w779472 s j) 0) * Real.exp (-c' * w090844 τ / M ^ 2) := by
    have w354342 : Real.exp (-c' * w090844 τ / M ^ 2) = ∏ j, Real.exp (-c' * (τ j j).im / M ^ 2) := by
      rw [← Real.exp_sum, w090844, Finset.mul_sum, Finset.sum_div]
    rw [w354342, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ =>
      (hCs s j τ hτ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have h2 : ∏ s' ∈ Finset.univ.erase s, ∏ j, ‖w063899 (w667951 M τ) (w905293 s (r s' j))‖ ≤
      ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j :=
    Finset.prod_le_prod₀ (fun s' _ => Finset.prod_nonneg fun j _ => norm_nonneg _) fun s' _ =>
      Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => hB s s' j _ (hC₀ τ hτ)
  have h3 := Finset.single_le_sum (f := fun s => (∏ j, max (w779472 s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j)
    (fun s _ => hA s) (Finset.mem_univ s)
  calc _ ≤ ((∏ j, max (w779472 s j) 0) * Real.exp (-c' * w090844 τ / M ^ 2)) *
        ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun s' _ => Finset.prod_nonneg fun j _ => norm_nonneg _)
          (mul_nonneg (Finset.prod_nonneg fun j _ => le_max_right _ _) hE)
    _ = ((∏ j, max (w779472 s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j) *
        Real.exp (-c' * w090844 τ / M ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 hE

private theorem w791355 {M : ℕ} [DecidablePred (w908040 (g := g) (M := M))]
    (hM : 0 < M) (h2 : 2 ∣ M) {c c' K C₁ A : ℝ} (hc : 0 < c) (hC₁ : 0 < C₁) (w671926 : 0 ≤ A) (w418967 : w669896 g M c)
    (w800715 : ∀ τ, w149763 c τ → ∀ s : w935068 g M, ∃ a, w319653 a s ∧
      C₁ * Real.exp (-K * w090844 τ / M ^ 2) ≤ ‖w667951 M τ a‖)
    (w117673 : ∀ τ, w149763 c τ → ∃ a : w935068 g M, 1 / 2 ≤ ‖w667951 M τ a‖)
    {p : w813787 g M} {D ℓ n₂ : ℕ} (hn₂ : Fintype.card (w935068 g 2) = n₂)
    (hp : p.IsWeightedHomogeneous (w047570 g M) D)
    (w305320 : ∀ s τ, w149763 c τ →
      ‖w063899 (w667951 M τ) (w905293 s p)‖ ≤ A * Real.exp (-c' * w090844 τ / M ^ 2))
    (w860707 : (D : ℝ) * n₂ * K ≤ ((n₂ + ℓ : ℕ) : ℝ) * c') (x : w144373 g) :
    ‖(w711769 g M p ^ (n₂ + ℓ)).1 x‖ ≤ A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D *
      ‖fun i : {σ : w935068 g 2 → w935068 g M // w908040 σ} × w935068 g M =>
        (w711769 g M (w499425 ℓ i)).1 x‖ ^ D := by
  have w432456 := w548793 hM
  have w376869 : 8 * M ^ 2 ≠ 0 := Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  have w404174 : ‖w794249 M‖ = 1 := w432456.norm'_eq_one w376869
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM h2
  obtain ⟨Γ, hΓ⟩ := w418967 (w144437 x.1) x.2
  set τ := w144437 x.1 with w357142
  set τ' := Γ.act τ with hτ'
  set w777816 := Γ.factor τ with w943123
  set κ := x.1 none with hκ
  let w800940 : w280324 g M :=
    (Γ.perm, fun a => ⟨Γ.exponent a % (8 * M ^ 2), Nat.mod_lt _ (Nat.pos_of_ne_zero w376869)⟩)
  have hθ : w667951 M τ =
      fun a => w777816 * (w794249 M ^ (w800940.2 a : ℕ) * w667951 M τ' (w800940.1 a)) := by
    funext a
    rw [Γ.w334906 τ x.2 a]
    have w462571 : w794249 M ^ Γ.exponent a = w794249 M ^ (Γ.exponent a % (8 * M ^ 2)) := by
      conv_lhs => rw [← Nat.div_add_mod (Γ.exponent a) (8 * M ^ 2), pow_add, pow_mul, w432456.pow_eq_one,
        one_pow, one_mul]
    show _ = w777816 * (w794249 M ^ (Γ.exponent a % (8 * M ^ 2)) * w667951 M τ' (Γ.perm a))
    rw [w462571]
    ring
  have hnorm : ∀ a, ‖w667951 M τ a‖ = ‖w777816‖ * ‖w667951 M τ' (Γ.perm a)‖ := by
    intro a
    simp only [hθ, norm_mul, norm_pow, w404174, one_pow, one_mul]
    rfl
  set V := w063899 (w667951 M τ') (w905293 w800940 p) with w885043
  have hPx : (w711769 g M p).1 x = κ ^ D * (w777816 ^ D * V) := by
    rw [w116631, ← w357142, ← hκ, w366382 hp, hθ, w366382 hp, w885043,
      w340045]
  have w367885 : (w711769 g M p ^ (n₂ + ℓ)).1 x = (w711769 g M p).1 x ^ (n₂ + ℓ) :=
    map_pow (w999892.v080867 x) _ _
  have hV : ‖V‖ ≤ A * Real.exp (-c' * w090844 τ' / M ^ 2) := w305320 w800940 τ' hΓ
  let lift : w935068 g 2 → w935068 g M := fun t =>
    (fun j => ⟨t.1 j, by have := (t.1 j).isLt; omega⟩, fun j => ⟨t.2 j, by have := (t.2 j).isLt; omega⟩)
  choose σ' w707375 w213113 using fun t => w800715 τ' hΓ (lift t)
  have w468078 : w908040 σ' := fun t j =>
    ⟨(w707375 t j).1.trans (Nat.mod_eq_of_lt (t.1 j).isLt), (w707375 t j).2.trans (Nat.mod_eq_of_lt (t.2 j).isLt)⟩
  obtain ⟨e, he⟩ := Γ.w908841 h2
  let σ : w935068 g 2 → w935068 g M := fun t => Γ.perm.symm (σ' (e.symm t))
  have hσ : w908040 σ := by
    rw [he σ]
    convert w468078 using 1
    funext t
    simp [σ]
  obtain ⟨a₀, ha₀⟩ := w117673 τ' hΓ
  let i₀ : {σ : w935068 g 2 → w935068 g M // w908040 σ} × w935068 g M :=
    (⟨σ, hσ⟩, Γ.perm.symm a₀)
  have w644548 : ‖(w711769 g M (w499425 ℓ i₀)).1 x‖ =
      (‖κ‖ * ‖w777816‖) ^ (n₂ + ℓ) * ((∏ t, ‖w667951 M τ' (σ' t)‖) * ‖w667951 M τ' a₀‖ ^ ℓ) := by
    rw [w116631, ← w357142, ← hκ, w366382 (w589597 ℓ i₀),
      w262468]
    simp only [norm_mul, norm_pow, norm_prod, hnorm, i₀, σ, Equiv.apply_symm_apply, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, hn₂]
    rw [Equiv.prod_comp e.symm (fun t => ‖w667951 M τ' (σ' t)‖), pow_add]
    ring
  have w728137 : (C₁ * Real.exp (-K * w090844 τ' / M ^ 2)) ^ n₂ ≤ ∏ t, ‖w667951 M τ' (σ' t)‖ := by
    calc (C₁ * Real.exp (-K * w090844 τ' / M ^ 2)) ^ n₂
        = ∏ _t : w935068 g 2, C₁ * Real.exp (-K * w090844 τ' / M ^ 2) := by
          rw [Finset.prod_const, Finset.card_univ, hn₂]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => mul_nonneg hC₁.le (Real.exp_pos _).le) fun t _ => w213113 t
  have hT : 0 ≤ w090844 τ' := Finset.sum_nonneg fun j _ => hc.le.trans (hΓ.2.2.1 j)
  have w354342 : Real.exp (-c' * w090844 τ' / M ^ 2) ^ (n₂ + ℓ) ≤ Real.exp (-K * w090844 τ' / M ^ 2) ^ (n₂ * D) := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    have hu : 0 ≤ w090844 τ' / M ^ 2 := div_nonneg hT (pow_nonneg (Nat.cast_nonneg _) _)
    have e1 : ((n₂ + ℓ : ℕ) : ℝ) * (-c' * w090844 τ' / M ^ 2) =
        -(((n₂ + ℓ : ℕ) : ℝ) * c') * (w090844 τ' / M ^ 2) := by ring
    have e2 : ((n₂ * D : ℕ) : ℝ) * (-K * w090844 τ' / M ^ 2) = -(D * n₂ * K) * (w090844 τ' / M ^ 2) := by
      push_cast
      ring
    rw [e1, e2]
    have h := mul_le_mul_of_nonneg_right w860707 hu
    linarith
  have hy : 0 ≤ ‖κ‖ * ‖w777816‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have w746502 : (0 : ℝ) ≤ (1 / 2) ^ ℓ := pow_nonneg (by norm_num) _
  have w285542 : (‖κ‖ * ‖w777816‖) ^ (n₂ + ℓ) * ((C₁ * Real.exp (-K * w090844 τ' / M ^ 2)) ^ n₂ * (1 / 2) ^ ℓ) ≤
      ‖(w711769 g M (w499425 ℓ i₀)).1 x‖ := by
    rw [w644548]
    exact mul_le_mul_of_nonneg_left (mul_le_mul w728137 (pow_le_pow_left₀ (by norm_num) ha₀ ℓ)
      w746502 (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (pow_nonneg hy _)
  have hC : 0 ≤ A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D :=
    div_nonneg (pow_nonneg w671926 _) (pow_nonneg (mul_nonneg (pow_nonneg hC₁.le _) w746502) _)
  have w970169 : 0 ≤ (‖κ‖ * ‖w777816‖) ^ (n₂ + ℓ) * ((C₁ * Real.exp (-K * w090844 τ' / M ^ 2)) ^ n₂ * (1 / 2) ^ ℓ) :=
    mul_nonneg (pow_nonneg hy _) (mul_nonneg (pow_nonneg (mul_nonneg hC₁.le (Real.exp_pos _).le) _) w746502)
  calc ‖(w711769 g M p ^ (n₂ + ℓ)).1 x‖ = ((‖κ‖ * ‖w777816‖) ^ D * ‖V‖) ^ (n₂ + ℓ) := by
        rw [w367885, hPx, norm_pow, norm_mul, norm_mul, norm_pow, norm_pow, ← mul_assoc, ← mul_pow]
    _ ≤ ((‖κ‖ * ‖w777816‖) ^ D * (A * Real.exp (-c' * w090844 τ' / M ^ 2))) ^ (n₂ + ℓ) :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg hy D) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hV (pow_nonneg hy D)) _
    _ = (‖κ‖ * ‖w777816‖) ^ (D * (n₂ + ℓ)) * A ^ (n₂ + ℓ) * Real.exp (-c' * w090844 τ' / M ^ 2) ^ (n₂ + ℓ) := by
        ring
    _ ≤ (‖κ‖ * ‖w777816‖) ^ (D * (n₂ + ℓ)) * A ^ (n₂ + ℓ) * Real.exp (-K * w090844 τ' / M ^ 2) ^ (n₂ * D) :=
        mul_le_mul_of_nonneg_left w354342 (mul_nonneg (pow_nonneg hy _) (pow_nonneg w671926 _))
    _ = A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D * ((‖κ‖ * ‖w777816‖) ^ (n₂ + ℓ) *
          ((C₁ * Real.exp (-K * w090844 τ' / M ^ 2)) ^ n₂ * (1 / 2) ^ ℓ)) ^ D := by
        field_simp
        ring
    _ ≤ A ^ (n₂ + ℓ) / (C₁ ^ n₂ * (1 / 2) ^ ℓ) ^ D * ‖(w711769 g M (w499425 ℓ i₀)).1 x‖ ^ D :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w970169 w285542 D) hC
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (norm_le_pi_norm (fun i : {σ : w935068 g 2 → w935068 g M // w908040 σ} ×
          w935068 g M => (w711769 g M (w499425 ℓ i)).1 x) i₀) D) hC

private theorem w390998 {R ι : Type*} [CommRing R] [Algebra ℚ R] (I : Ideal R) (F : ι → R)
    (hF : ∀ i, F i ∈ I) {P : R} {m T : ℕ} (hT : 0 < T) (Q : ℕ → MvPolynomial ι ℚ)
    (hQ : ∀ j, (Q j).IsHomogeneous (j * T))
    (heq : P ^ m + ∑ j ∈ Finset.range m, aeval F (Q (m - j)) * P ^ j = 0) : P ^ m ∈ I := by
  have w687786 : ∀ n, 0 < n → aeval F (Q n) ∈ I := fun n hn => by
    have hmem : Q n ∈ Ideal.span (X '' Set.univ : Set (MvPolynomial ι ℚ)) := by
      rw [mem_ideal_span_X_image]
      intro mm hmm
      by_contra w713276
      push Not at w713276
      have h0 : mm = 0 := Finsupp.ext fun i => w713276 i (Set.mem_univ i)
      have h1 := hQ n (mem_support_iff.mp hmm)
      rw [h0, map_zero] at h1
      exact Nat.mul_ne_zero hn.ne' hT.ne' h1.symm
    have h := Ideal.mem_map_of_mem (aeval F) hmem
    rw [Ideal.map_span, Set.image_image, Set.image_univ] at h
    refine Ideal.span_le.2 ?_ (by simpa only [aeval_X] using h)
    rintro _ ⟨i, rfl⟩
    exact hF i
  rw [eq_neg_of_add_eq_zero_left heq]
  exact I.neg_mem (I.sum_mem fun j hj => I.mul_mem_right _ (w687786 _ (by simp at hj; omega)))

theorem w447363 {g' M : ℕ} {c : ℝ} (hg : 1 ≤ g')
    (hL : w045875 (g' + 1) c M) (hF : ∀ g'' ≤ g' + 1, w096935 g'' M) :
    ∀ r : w280324 (g' + 1) M → Fin (g' + 1) → w813787 (g' + 1) M,
      (∀ s j, ∃ d, (r s j).IsWeightedHomogeneous (w047570 (g' + 1) M) d) →
      (∀ s j, w655594 M j (w905293 s (r s j)) = 0) →
      (⟨w711769 (g' + 1) M (∏ s, ∏ j, r s j), w074733 M _⟩ : w666587 (g' + 1) M) ∈
        (Ideal.span (Set.range fun σ : {σ : w935068 (g' + 1) 2 → w935068 (g' + 1) M //
          w908040 σ} => w890875 M σ.1)).radical := by
  classical
  have hc := hL.w219980
  have hM := hL.v585129
  have h4 := hL.w047387
  have hA := hL.w054646
  obtain ⟨-, -, -, hBI, -⟩ := hF (g' + 1) le_rfl
  obtain ⟨c', hc', w740289⟩ := w635322 g' hc
  obtain ⟨K, hK, w657095⟩ := w829815 (g' + 1) hc
  obtain ⟨C₀, hC₀⟩ := w177980 (g' + 1) hc
  intro r hhom w795580
  have h2 : 2 ∣ M := dvd_trans (by norm_num) h4
  have w376869 : 8 * M ^ 2 ≠ 0 := Nat.mul_ne_zero (by norm_num) (pow_ne_zero _ hM.ne')
  obtain ⟨C₁, hC₁, w800715⟩ := w657095 M hM hL.w224217 h2
  have w117673 := w420733 (Nat.le_of_dvd hM h2) hA
  choose d hd using hhom
  have hp : (∏ s, ∏ j, r s j).IsWeightedHomogeneous (w047570 (g' + 1) M) (∑ s, ∑ j, d s j) :=
    IsWeightedHomogeneous.prod _ _ _ fun s _ => IsWeightedHomogeneous.prod _ _ _ fun j _ => hd s j
  set Pm : w666587 (g' + 1) M := ⟨w711769 (g' + 1) M (∏ s, ∏ j, r s j), w074733 M _⟩
    with w022361
  rcases Nat.eq_zero_or_pos (∑ s, ∑ j, d s j) with hD0 | w348293
  ·
    obtain ⟨s₀⟩ : Nonempty (w280324 (g' + 1) M) := ⟨(1, fun _ => ⟨0, Nat.pos_of_ne_zero w376869⟩)⟩
    have w579870 : d s₀ 0 = 0 :=
      Finset.sum_eq_zero_iff.1 ((Finset.sum_eq_zero_iff.1 hD0) s₀ (Finset.mem_univ _)) 0 (Finset.mem_univ _)
    have hr0 := hd s₀ 0
    rw [w579870] at hr0
    have h0 : w711769 (g' + 1) M (r s₀ 0) = 0 := w709500 s₀ 0 hr0 (w795580 s₀ 0)
    have hP0 : Pm = 0 := by
      refine Subtype.ext ?_
      show w711769 (g' + 1) M (∏ s, ∏ j, r s j) = 0
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ 0) h0
    rw [hP0]
    exact Ideal.zero_mem _
  generalize hD : ∑ s, ∑ j, d s j = D at hp w348293
  generalize hn₂ : Fintype.card (w935068 (g' + 1) 2) = n₂
  have w536496 : 0 < n₂ := hn₂ ▸ Fintype.card_pos
  choose w779472 hCs using fun (s : w280324 (g' + 1) M) (j : Fin (g' + 1)) =>
    w740289 M hM j _ (d s j) (w474467 s (hd s j)) (w795580 s j)
  choose B hB0 hB using fun (s s' : w280324 (g' + 1) M) (j : Fin (g' + 1)) =>
    w101894 (w905293 s (r s' j)) C₀
  have w671926 : 0 ≤ ∑ s, (∏ j, max (w779472 s j) 0) * ∏ s' ∈ Finset.univ.erase s, ∏ j, B s s' j :=
    Finset.sum_nonneg fun s _ => mul_nonneg (Finset.prod_nonneg fun j _ => le_max_right _ _)
      (Finset.prod_nonneg fun s' _ => Finset.prod_nonneg fun j _ => hB0 _ _ _)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, (D : ℝ) * n₂ * K ≤ ((n₂ + ℓ : ℕ) : ℝ) * c' := by
    refine ⟨⌈(D : ℝ) * n₂ * K / c'⌉₊, ?_⟩
    have h := Nat.le_ceil ((D : ℝ) * n₂ * K / c')
    rw [div_le_iff₀ hc'] at h
    have : (0 : ℝ) ≤ n₂ * c' := mul_nonneg (Nat.cast_nonneg _) hc'.le
    push_cast
    nlinarith
  have hbound := w791355 hM h2 hc hC₁ w671926 (hL.w592122 le_rfl) w800715 w117673 hn₂ hp
    (fun s τ hτ => w975385 r w779472 B hB0 hCs hB (hC₀ M) s hτ) hℓ
  have w365541 : ∀ i : {σ : w935068 (g' + 1) 2 → w935068 (g' + 1) M // w908040 σ} ×
      w935068 (g' + 1) M, w912376 (n₂ + ℓ) (w711769 (g' + 1) M (w499425 ℓ i)) := by
    intro i
    rw [← hn₂]
    exact w554461 (w589597 ℓ i)
  obtain ⟨m, Q, hQ, heq⟩ := hBI _ (n₂ + ℓ) D (fun i => w711769 (g' + 1) M (w499425 ℓ i))
    (w711769 (g' + 1) M (∏ s, ∏ j, r s j) ^ (n₂ + ℓ)) (fun i => ⟨w074733 M _, w365541 i⟩)
    (by omega) (pow_mem (w074733 M _) _) ((w554461 hp).pow' _)
    ⟨_, hbound⟩
  let F' : {σ : w935068 (g' + 1) 2 → w935068 (g' + 1) M // w908040 σ} ×
      w935068 (g' + 1) M → w666587 (g' + 1) M :=
    fun i => ⟨w711769 (g' + 1) M (w499425 ℓ i), w074733 M _⟩
  have hF' : ∀ i, F' i = w890875 M i.1.1 *
      ⟨w252331 M i.2, w343485 M i.2⟩ ^ ℓ := fun i =>
    Subtype.ext (by push_cast; exact w802206 ℓ i)
  have hcoe : ∀ q : MvPolynomial ({σ : w935068 (g' + 1) 2 → w935068 (g' + 1) M //
      w908040 σ} × w935068 (g' + 1) M) ℚ,
      ((aeval F' q : w666587 (g' + 1) M) : w034115 (g' + 1)) =
        aeval (fun i => w711769 (g' + 1) M (w499425 ℓ i)) q := fun q => by
    change (w666587 (g' + 1) M).val (aeval F' q) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  have heq' : (Pm ^ (n₂ + ℓ)) ^ m + ∑ j ∈ Finset.range m, aeval F' (Q (m - j)) * (Pm ^ (n₂ + ℓ)) ^ j = 0 := by
    apply Subtype.val_injective
    push_cast [hcoe]
    exact heq
  refine ⟨(n₂ + ℓ) * m, ?_⟩
  rw [pow_mul]
  refine w390998 _ F' (fun i => ?_) w348293 Q hQ heq'
  rw [hF' i]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i.1, rfl⟩)

theorem w560601 (hr : w005582) (hf : w577392) (g' : ℕ) (hg : 1 ≤ g') :
    ∃ M₀ : ℕ, ∀ M : ℕ, 0 < M → M₀ ≤ M → 4 ∣ M →
      ∀ r : w280324 (g' + 1) M → Fin (g' + 1) → w813787 (g' + 1) M,
        (∀ s j, ∃ d, (r s j).IsWeightedHomogeneous (w047570 (g' + 1) M) d) →
        (∀ s j, w655594 M j (w905293 s (r s j)) = 0) →
        (⟨w711769 (g' + 1) M (∏ s, ∏ j, r s j), w074733 M _⟩ : w666587 (g' + 1) M) ∈
          (Ideal.span (Set.range fun σ : {σ : w935068 (g' + 1) 2 → w935068 (g' + 1) M //
            w908040 σ} => w890875 M σ.1)).radical := by
  classical
  obtain ⟨c, M₀, hL⟩ := w254651 hr (g' + 1)
  choose Mf hMf using hf
  refine ⟨M₀ + ∑ i ∈ Finset.range (g' + 2), Mf i, fun M hM w140021 h4 => ?_⟩
  refine w447363 hg (hL M (by omega) hM h4) fun g'' w988809 => ?_
  have h := Finset.single_le_sum (f := Mf) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (by omega : g'' < g' + 2))
  exact hMf g'' M hM (by omega) h4

end w439130.w611278
