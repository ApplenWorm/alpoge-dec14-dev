module
public import P.M00513
public import P.M10520
public import P.M48366
public import P.M82399
public import P.M67785
public import P.M78812
public import P.M18009

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.Base.w906649

open w883580 w357961 w357961.w080701 w903466

section w710782

def w735380 (σ : Type) (Q : ℕ) : (σ → ZMod Q) ≃ (σ × Fin 1 → ZMod Q) where
  toFun B p := B p.1
  invFun C α := C (α, 0)
  left_inv _ := rfl
  right_inv C := funext fun p => by
    obtain ⟨α, l⟩ := p
    rw [Fin.fin_one_eq_zero l]

variable {w : w883580.w178017}

theorem w140165 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : w889322 w Γ}
    {y y' : w889322 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hact : act = act') (hy : ∀ X, y.Y X = y'.Y X)
    (hδ : δ ≤ δ') : Le act' ξ y' δ' := by
  subst hact
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun A X w611673 => ?_⟩
  rw [← hy X]
  exact (h2 A X w611673).trans hδ

theorem w748242 {Γ Δ Δ' : Type} (X : w131897 → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') :
    w851296 w.A.tow058570 (fun o => f (X o)) = w851296 w.A.tow058570 (fun o => f' (X o)) := by
  unfold w851296
  congr 2
  exact Setoid.ext fun o o' => h (X o) (X o')

theorem w137782 {Γ Γ' : Type} {f : Γ → Γ'} (hf : Function.Injective f) (X : w131897 → Γ) :
    w851296 w.A.tow058570 (fun o => f (X o)) = w851296 w.A.tow058570 X :=
  w748242 X f id fun _ _ => hf.eq_iff

theorem w007040 {Γ Γ' : Type} {f : Γ → Γ'} (hf : Function.Injective f) (X : w131897 → Γ)
    (u : w.A.M.F) : w831599 (fun o => f (X o)) u = w831599 X u := by
  unfold w831599
  congr 1
  ext y
  simp only [Set.mem_setOf_eq, w357961.w080701.v050344]
  refine forall_congr' fun g => imp_congr_left ⟨fun h => funext fun o => hf ?_, fun h => funext fun o => ?_⟩
  · have := congrFun h o
    simpa [w205776] using this
  · have := congrFun h o
    simp only [w205776, Function.comp_apply] at this ⊢
    rw [this]

theorem w431993 (u : ℕ → w.A.M.F) : w381257 (Finset.range 0) u = 0 := by
  simp [w381257]

theorem w518771 {σ : Type} [Fintype σ] [DecidableEq σ] {Q Q' : ℕ} [NeZero Q] [NeZero Q']
    (y : w889322 w (σ → ZMod Q')) (X : w131897 → (σ → ZMod Q)) :
    (v477383.v663963 (w735380 σ Q) (v477383.w546029 (w735380 σ Q))
        (v173046.v493246 (r := 0) (q := fun _ : σ × Fin 1 => Q') (fun _ : σ × Fin 1 => Q) none 1
          (v477383.v663963 (w735380 σ Q').symm (v477383.w546029 (w735380 σ Q').symm) y))).Y X =
      (v477383.v243971 1 (fun _ : σ => Q) y).Y X := by
  dsimp only [v477383.v663963, w889322.v663963, v173046.v493246, v477383.v243971]
  by_cases hU : ∃ U' : w131897 → (σ → ZMod Q'), w369767 (v908891 X U')
  · obtain ⟨U', hU'⟩ := hU
    have w315701 : w369767 (v908891 (fun o => w735380 σ Q (X o)) (fun o => w735380 σ Q' (U' o))) :=
      v477383.w723595 (v477383.w546029 ((w735380 σ Q).prodCongr (w735380 σ Q'))) _ hU'
    rw [v477383.w870069 _ _ _ w315701, v477383.w870069 _ _ _ hU', w007040 (w735380 σ Q).injective]
    congr 1
    dsimp only [v173046.w822288, v173046.w667609, v477383.w690944, v477383.v663963, w889322.v663963, v908891]
    rw [w431993, w305512, w137782 (w735380 σ Q').injective U']
    congr 2
    funext o α
    simp [w735380, v173046.w177996, v173046.w927692, w920300.Filter.v070966, v173046.lift, w961946]
  · have w315701 : ¬ ∃ U : w131897 → (σ × Fin 1 → ZMod Q'), w369767 (v908891 (fun o => w735380 σ Q (X o)) U) := by
      rintro ⟨U, w015004⟩
      exact hU ⟨fun o => (w735380 σ Q').symm (U o),
        v477383.w723595 (v477383.w546029 ((w735380 σ Q).prodCongr (w735380 σ Q')).symm) _ w015004⟩
    change v477383.w085893 _ (fun o => w735380 σ Q (X o)) = v477383.w085893 _ X
    unfold v477383.w085893
    rw [dif_neg w315701, dif_neg hU]

theorem w647329 {sc : w816080} (hT : w648824.w841544 sc) {x : ℝ} (hx : 1 ≤ 5000 * x) : (10 : ℝ) ≤ sc.T ^ x := by
  have hx0 : 0 ≤ x := by linarith
  have h1 : (10 : ℝ) ^ (5000 * x) = ((10 : ℝ) ^ (5000 : ℕ)) ^ x := by
    rw [Real.rpow_mul (by norm_num)]
    norm_cast
  calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 10).symm
    _ ≤ (10 : ℝ) ^ (5000 * x) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hx
    _ = ((10 : ℝ) ^ (5000 : ℕ)) ^ x := h1
    _ ≤ sc.T ^ x := Real.rpow_le_rpow (by positivity) hT.1 hx0

theorem w926078 {sc : w816080} (hT : w648824.w841544 sc) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ sc.T ^ (1 / 1000 : ℝ)) :
    w648824.v670591 sc 5 + 2 * (w648824.v670591 sc 1 * √s) ≤ w648824.v670591 sc 6 := by
  have w735590 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have w857782 : 1 ≤ sc.T := le_trans (by norm_num) (w647329 hT (x := 1) (by norm_num) |>.trans_eq (Real.rpow_one _))
  have w574061 : w648824.v670591 sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by unfold w648824.v670591; norm_num
  have w727708 : w648824.v670591 sc 6 = sc.T ^ (2 / 729 : ℝ) * sc.T ^ (-(1 / 243 : ℝ)) := by
    unfold w648824.v670591; rw [← Real.rpow_add w735590]; norm_num
  have e1 : w648824.v670591 sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold w648824.v670591; norm_num
  have hsq : √s ≤ sc.T ^ (1 / 2000 : ℝ) := by
    calc √s ≤ √(sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hs
      _ = sc.T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul w735590.le]; norm_num
  have h13 : sc.T ^ (-(1 / 3 : ℝ)) * √s ≤ sc.T ^ (-(1 / 243 : ℝ)) := by
    calc sc.T ^ (-(1 / 3 : ℝ)) * √s ≤ sc.T ^ (-(1 / 3 : ℝ)) * sc.T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = sc.T ^ (-(1 / 3 : ℝ) + 1 / 2000) := (Real.rpow_add w735590 _ _).symm
      _ ≤ sc.T ^ (-(1 / 243 : ℝ)) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have h3 : (3 : ℝ) ≤ sc.T ^ (2 / 729 : ℝ) := le_trans (by norm_num) (w647329 hT (by norm_num))
  have hp : 0 ≤ sc.T ^ (-(1 / 243 : ℝ)) := by positivity
  rw [w574061, w727708, e1]
  nlinarith


theorem w165630 {sc : w816080} (hT : w648824.w841544 sc) {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 1000 : ℝ)) {p : σ → ℕ → ℝ → ℝ≥0} (Q Q' : ℕ) [NeZero Q]
    [NeZero Q'] (hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) / 2) (w038899 : (Q : ℝ) * sc.T ^ 10 ≤ Q')
    (w348862 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ)) (J' : ∀ α, w.w514595 sc Q' (p α))
    (J : ∀ α, w.w514595 sc Q (p α)) (t : Γ → σ → ℤ) (ht : ∀ γ α, (|t γ α| : ℝ) * sc.T ^ 4 ≤ Q)
    (ρ : ℝ≥0) (hρ : 1 ≤ ρ) :
    Le (fun (B : σ → ZMod Q) γ α => B α + ((t γ α : ℤ) : ZMod Q)) (w889322.v361912 fun α => (J α).tow223076.tow889322)
      (v173046.w968287 (w := w) ρ t) (w648824.v670591 sc 6) := by
  have w735590 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have w857782 : 1 ≤ sc.T := le_trans (by norm_num) (w647329 hT (x := 1) (by norm_num) |>.trans_eq (Real.rpow_one _))
  have ha0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  have w071735 : 0 ≤ Real.log (Q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q))
  have w668082 : 0 ≤ Real.log (Q' : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q'))
  have w227398 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hcell := fun α => w648824.w985539 hT w227398 (J α)
  choose ζ w093453 w635219 using hcell
  have w016938 : (w889322.v361912 fun α => (ζ α).tow889322) = w889322.v361912 fun α => (J α).tow223076.tow889322 := by
    congr 1
    funext α
    exact w093453 α
  have hN1 := w648824.w215428 (w := w) (sc := sc) (qs := fun _ : σ => Q) (Qs := fun _ : σ => Q')
    (fun _ => w038899) (fun _ => w348862) hT hσ J' w635219
  rw [w016938] at hN1
  have hq : Real.log (∏ _α : σ × Fin (0 + 1), (Q' : ℝ)) + Real.log (∏ _α : σ × Fin (0 + 1), (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_one,
      Real.log_pow]
    have hsq : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 500 : ℝ) := by
      rw [← Real.rpow_add w735590]; norm_num
    have hsplit : sc.T ^ (1 / 100 : ℝ) = sc.T ^ (1 / 125 : ℝ) * sc.T ^ (1 / 500 : ℝ) := by
      rw [← Real.rpow_add w735590]; norm_num
    have w754179 : (10 : ℝ) ≤ sc.T ^ (1 / 125 : ℝ) := w647329 hT (by norm_num)
    have w055743 : 0 ≤ sc.T ^ (1 / 500 : ℝ) := by positivity
    have w732630 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    have e1 : (Fintype.card σ : ℝ) * Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul hσ w348862 w668082 ha0
    have e2 : (Fintype.card σ : ℝ) * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul hσ w227398 w071735 ha0
    rw [hsplit]
    push_cast
    nlinarith
  have w994983 : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    hΓ.trans (Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num))
  have hnm : (Fintype.card (σ × Fin (0 + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simpa [Fintype.card_prod] using hσ
  have hE := v173046.w234445 (w := w) (Φ := σ) (r := 0) (q := fun _ : σ × Fin (0 + 1) => Q')
    (q' := fun _ : σ × Fin (0 + 1) => Q) (Γ := Γ) hT none 1 (by push_cast; linarith)
    (v477383.v663963 (w735380 σ Q').symm (v477383.w546029 (w735380 σ Q').symm)
      (w889322.v361912 fun α => (J' α).tow223076.tow889322))
    (fun γ p => t γ p.1) (fun γ p => ht γ p.1) hq w994983 hnm
  have hL := v477383.w522502 hE (w735380 σ Q)
  have hN2 : v477383.w623087 (v477383.v663963 (w735380 σ Q) (v477383.w546029 (w735380 σ Q))
        (v173046.v493246 (r := 0) (q := fun _ : σ × Fin 1 => Q') (fun _ : σ × Fin 1 => Q) none 1
          (v477383.v663963 (w735380 σ Q').symm (v477383.w546029 (w735380 σ Q').symm)
            (w889322.v361912 fun α => (J' α).tow223076.tow889322))))
      (w889322.v361912 fun α => (J α).tow223076.tow889322) (w648824.v670591 sc 1 * √(Fintype.card σ)) := by
    intro X hX
    rw [w518771]
    exact hN1 X hX
  have hL2 := v477383.w257263 hL hN2
  have w643367 : Le (fun (B : σ → ZMod Q) γ α => B α + ((t γ α : ℤ) : ZMod Q))
      (w889322.v361912 fun α => (J α).tow223076.tow889322) (v173046.w968287 (w := w) 1 t) (w648824.v670591 sc 6) := by
    refine w140165 hL2 ?_ ?_ ?_
    · funext B γ
      funext α
      rfl
    · intro X
      show ((((0 : ℕ) : ℝ≥0) + 1) • w851296 w.A.tow058570 fun o => (fun p : σ × Fin (0 + 1) => t (X o) p.1)) =
        (1 : ℝ≥0) • w851296 w.A.tow058570 fun o => t (X o)
      rw [w748242 X (fun γ (p : σ × Fin (0 + 1)) => t γ p.1) t fun a a' =>
        ⟨fun h => funext fun α => congrFun h (α, 0), fun h => by rw [h]⟩]
      simp
    · exact w926078 hT (Nat.cast_nonneg _) hσ
  have w229907 := v477383.v455543 w643367 (v173046.w968287 (w := w) (ρ - 1) t)
  refine w140165 w229907 rfl (fun X => ?_) le_rfl
  show (1 : ℝ≥0) • w851296 w.A.tow058570 (fun o => t (X o)) ⊞₂ (ρ - 1) • w851296 w.A.tow058570 (fun o => t (X o)) =
    ρ • w851296 w.A.tow058570 (fun o => t (X o))
  rw [w224828, add_tsub_cancel_of_le hρ]

end w710782

theorem w609272 {w : w883580.w178017} {sc : w816080} (hT : w648824.w841544 sc) {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 1000 : ℝ)) {p : σ → ℕ → ℝ → ℝ≥0} (Q : ℕ) [NeZero Q]
    (hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) / 2)
    (w082438 : Real.log Q + 11 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hex : ∀ (Q' : ℕ) [NeZero Q'], Q ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
      ∀ α, Nonempty (w.w514595 sc Q' (p α)))
    (J : ∀ α, w.w514595 sc Q (p α)) (t : Γ → σ → ℤ) (ht : ∀ γ α, (|t γ α| : ℝ) * sc.T ^ 4 ≤ Q)
    (ρ : ℝ≥0) (hρ : 1 ≤ ρ) :
    Le (fun (B : σ → ZMod Q) γ α => B α + ((t γ α : ℤ) : ZMod Q)) (w889322.v361912 fun α => (J α).tow223076.tow889322)
      (v173046.w968287 (w := w) ρ t) (w648824.v670591 sc 6) := by
  have w735590 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have w172458 : (1024 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (1024 : ℝ) ≤ 10 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have w128625 : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr w735590
  haveI : NeZero (Q * ⌈sc.T⌉₊ ^ 10) := ⟨Nat.mul_ne_zero (NeZero.ne Q) (pow_ne_zero _ w128625.ne')⟩
  have w038899 : (Q : ℝ) * sc.T ^ 10 ≤ ((Q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
    push_cast
    gcongr
    exact Nat.le_ceil _
  have hQQ' : Q ≤ Q * ⌈sc.T⌉₊ ^ 10 := Nat.le_mul_of_pos_right _ (pow_pos w128625 _)
  have w463900 : Real.log ((Q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have w332728 : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
    have w271105 : (0 : ℝ) < (⌈sc.T⌉₊ : ℝ) := Nat.cast_pos.mpr w128625
    have hN2 : Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log 2 + Real.log sc.T := by
      rw [← Real.log_mul (by norm_num) w735590.ne']
      apply Real.log_le_log w271105
      have := Nat.ceil_lt_add_one w735590.le
      linarith
    have w667311 : 10 * Real.log 2 ≤ Real.log sc.T := by
      have w890781 : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
        rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; norm_num
      rw [← w890781]
      exact Real.log_le_log (by norm_num) w172458
    push_cast
    rw [Real.log_mul w332728.ne' (by positivity), Real.log_pow]
    push_cast
    linarith
  exact w165630 hT hσ hΓ Q (Q * ⌈sc.T⌉₊ ^ 10) hQ w038899 w463900
    (fun α => Classical.choice (hex _ hQQ' w463900 α)) J t ht ρ hρ

end w920300.Base.w906649
