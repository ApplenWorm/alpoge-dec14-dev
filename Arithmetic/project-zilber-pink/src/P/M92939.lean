import P.M29571
import P.M63910
import P.M18062
set_option autoImplicit false
noncomputable section
namespace w056784.w023567
open Matrix Complex w810138 w228282
open MvPolynomial (aeval)
open w299695 (w524132 w731930 Le)
open w228282.w642562 (w870640 ht w317680 v974390 v720774)
open w228282.w642562.w231710
open w056784.H (w558988)
variable {g r M N : ℕ} {k : w870640} {X α : Type} [Fintype X] [Fintype α] {D : w632472 g r M k X α}

theorem w272155 {C : Type} (ζ : k) (u p q : C → k) (P : MvPolynomial (Option (Fin 4 × C)) ℚ) :
    ((aeval (w500984 ζ u p q) P : k) : ℂ) = aeval (w500984 (ζ : ℂ) (fun c => u c) (fun c => p c) fun c => q c) P :=
  (w124476 (algebraMap k ℂ) _ P).trans (congrArg (aeval · P) (w721746 (algebraMap k ℂ) (map_inv₀ _) ζ u p q))
theorem w972706 [NumberField k] : w877789 (2⁻¹ : k) ≤ 1 := by
  have := Height.logHeight₁_add_le (1 : k) 1
  rw [one_add_one_eq_two, Height.logHeight₁_one, NumberField.totalWeight_eq_finrank] at this
  rw [w877789, Height.logHeight₁_inv]
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  nlinarith [Real.log_le_sub_one_of_pos two_pos, Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]
namespace w632472.v364617
variable (h : D.v364617 N)
include h
theorem w749350 (c : w217210 M D.T) (o : w570889 r) : w317680 M (v918804 D.T) (c.1 o) (w226452 D.T o) ≠ 0 :=
  left_ne_zero_of_mul (w210605 h.mem.1 o (c.1 o) ▸ c.2 o)
theorem v617636 (c : w217210 M D.T) (o : w570889 r) (b : w529675 g M) :
    (D.x (c, .inl (o, b)) : ℂ) = w317680 M (v918804 D.T) b (w226452 D.T o) / w317680 M (v918804 D.T) (c.1 o) (w226452 D.T o) :=
  (h.x c _).trans (by rw [w902116, Sum.elim_inl, w210605 h.mem.1, w210605 h.mem.1, mul_div_mul_right _ _ (w994896.w714227 _)])
theorem w711489 (c : w217210 M D.T) (χ : X) : D.x (c, .inr χ) ≠ 0 := fun e =>
  Finset.prod_ne_zero_iff.2 (fun o _ => zpow_ne_zero _ (c.2 o)) ((h.x c (.inr χ)).symm.trans (congrArg Subtype.val e))
theorem w816869 {v : D.w648101 → k} {Δ} (t : D.w599387 v Δ) (o : w570889 r) (b : w529675 g M) :
    (D.w131897 v (o, b) : ℂ) = v974390 M (v918804 D.T) (D.c₀.1 none) 0 (w226452 Δ o) b := by
  rw [h.A o]
  exact (map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun c _ =>
    (map_mul _ _ _).trans (congrArg (_ * ·) ((t.2.2 D.c₀).1 (o, c))))
theorem v957874 {c : w217210 M D.T} {o : w570889 r} {A : w529675 g M → k} {b : w529675 g M} (e : ∀ w, v974390 M (v918804 D.T) (D.c₀.1 none) 0 w b =
    ∑ a, A a * v974390 M (v918804 D.T) (c.1 o) (w226452 D.T o) w a) {v : D.w648101 → k} (t : ∃ Δ, D.w599387 v Δ) :
    D.w131897 v (o, b) = ∑ a, A a * v (c, .inl (o, a)) := t.elim fun _ t => Subtype.ext ((h.w816869 t o b).trans ((e _).trans
  ((map_sum (algebraMap k ℂ) _ _).trans (Finset.sum_congr rfl fun a _ =>
    (map_mul _ _ _).trans (congrArg (_ * ·) ((t.2.2 c).1 (o, a))))).symm))
theorem w630743 (c : w217210 M D.T) (o : w570889 r) (a : w529675 g M) : ∃ J : w529675 g M → k, ∀ v : D.w648101 → k, (∃ Δ, D.w599387 v Δ) →
    v (c, .inl (o, a)) = ∑ b, J b * D.w131897 v (o, b) :=
  ⟨fun b => aeval (w500984 D.ζ D.u 0 fun e => D.x (c, .inl (o, e))) (D.𝒟 (c.1 o) a b), fun v ⟨Δ, t⟩ => Subtype.ext
    (((t.2.2 c).1 (o, a)).trans (((h.w636601 _ _ (w226452 Δ o) (h.w749350 c o)).1 a).trans ((map_sum (algebraMap k ℂ) _ _).trans
      (Finset.sum_congr rfl fun b _ => (map_mul _ _ _).trans (congrArg₂ (· * ·) ((w272155 ..).trans (by
        simp only [h.ζ, h.u, h.v617636]; rfl)) (h.w816869 t o b)))).symm))⟩
theorem w705392 (c : w217210 M D.T) (χ : X) : ∃ J : w247873 g r M → k, ∀ v : D.w648101 → k, (∃ Δ, D.w599387 v Δ) →
    D.w511031 v (c, χ) - D.w511031 v (D.c₀, χ) = ∑ p, J p * D.w131897 v p := by
  choose J w513829 using fun o => h.w630743 D.c₀ o (c.1 o)
  refine ⟨fun p => D.e χ p.1 * ((D.x (D.c₀, .inl (p.1, c.1 p.1)))⁻¹ * J p.1 p.2), fun v t => ?_⟩
  simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, ← w513829 _ v t]
  obtain ⟨Δ, t⟩ := t
  refine Subtype.ext ?_
  push_cast
  rw [(t.2.2 c).2, (t.2.2 D.c₀).2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  have := w004481 h.mem.2 (w226452 D.T o) (w226452 Δ o) (s := 0) (by rw [zero_smul, add_zero]; exact h.w749350 D.c₀ o)
    (by rw [zero_smul, add_zero]; exact h.w749350 c o)
  rw [zero_smul, add_zero] at this
  rw [← mul_sub, w169090, w169090, add_sub_add_right_eq_sub, h.v617636, (t.2.2 D.c₀).1]
  exact congrArg _ this.symm
theorem w436108 {δ : D.w648101 → k} (z : D.w131897 δ = 0) : D.v413562 δ 0 D.c₀ = 0 := funext fun χ => by
  refine sub_eq_zero.2 (Finset.sum_eq_zero fun o _ => mul_eq_zero_of_right _ (Subtype.ext ((w272155 ..).trans ?_))).symm
  have := (h.w636601 _ _ 0 (h.w749350 D.c₀ o)).2
  rw [show v974390 M (v918804 D.T) (D.c₀.1 none) 0 0 = 0 from funext fun c => by simp [v974390]] at this
  simp only [h.ζ, h.u, h.v617636, z]
  exact this.symm.trans (by simp [v720774])
theorem w814347 (v : AbsoluteValue k ℝ) : ∃ c, D.w760012 v c := by
  have : Nonempty (w529675 g M) := ⟨D.c₀.1 none⟩
  choose c hc using fun o => Finite.exists_max fun b => v (D.x (D.c₀, .inl (o, b)))
  have ne : ∀ o, w228282.co M D.T (o, c o) ≠ 0 := fun o e => by
    have a : D.x (D.c₀, .inl (o, c o)) = 0 := Subtype.ext ((h.x _ _).trans (div_eq_zero_iff.2 (.inl e)))
    have b : D.x (D.c₀, .inl (o, D.c₀.1 o)) = 1 := Subtype.ext ((h.x _ _).trans (div_self (D.c₀.2 o)))
    have := hc o (D.c₀.1 o)
    rw [a, b, map_one, map_zero] at this
    exact not_lt.2 this one_pos
  refine ⟨⟨c, ne⟩, fun p => ?_⟩
  have : D.x (⟨c, ne⟩, .inl p) = D.x (D.c₀, .inl p) / D.x (D.c₀, .inl (p.1, c p.1)) := Subtype.ext ((h.x _ _).trans
    ((map_div₀ (algebraMap k ℂ) _ _).trans ((congrArg₂ (· / ·) (h.x _ _) (h.x _ _)).trans
      (div_div_div_cancel_right₀ (D.c₀.2 p.1) _ _))).symm)
  rw [this, map_div₀]
  exact div_le_one_of_le₀ (hc p.1 p.2) (v.nonneg _)
theorem w367890 : Fintype.card (D.w648101 ⊕ D.Φ) ≤ N ∧ Fintype.card (w247873 g r M) ≤ N ∧ Fintype.card X ≤ N ∧
    Fintype.card (w570889 r × Option (Fin 4 × w529675 g M)) ≤ N ∧ Fintype.card (w570889 r) ≤ N ∧ Fintype.card (w529675 g M) ≤ N := by
  have a := h.card
  have b : Fintype.card D.Φ ≤ Fintype.card D.w648101 := Fintype.card_le_of_injective (Prod.map id Sum.inr : D.Φ → D.w648101)
    (Function.injective_id.prodMap Sum.inr_injective)
  have c : _ ≤ Fintype.card D.w648101 := Fintype.card_le_of_injective (Prod.mk D.c₀ : _ → D.w648101) (Prod.mk_right_injective _)
  have d := Fintype.card_le_of_injective (fun p : w570889 r × Option (Fin 4 × w529675 g M) =>
    (.inr (.inl (p.1, false, p.2)) : α ⊕ w550987 g r M X)) fun p q e => by simpa [Prod.ext_iff] using e
  have e : _ ≤ Fintype.card (w247873 g r M) := Fintype.card_le_of_injective (fun o : w570889 r => (o, D.c₀.1 none))
    (Prod.mk_left_injective _)
  have f : _ ≤ Fintype.card (w247873 g r M) := Fintype.card_le_of_injective (Prod.mk none) (Prod.mk_right_injective _)
  rw [Fintype.card_sum] at c ⊢
  omega
end w632472.v364617

def w691908 {ν : Type} {ρ : ℕ} (v : AbsoluteValue k ℝ) (ι : D.w648101 → ν) (x : ν → k) (w553964 : ν → Bool) (d : Fin ρ → ν → k)
    (c : w217210 M D.T) (w : Fin ρ → k) (b : ℝ) : Prop := 1 ≤ b ∧ ((∃ p, w = fun i => D.w131897 (d i ∘ ι) p) ∨
  (∃ χ, w = fun i => D.w511031 (d i ∘ ι) (c, χ)) ∨ ∃ j, w553964 j = false ∧ (w = fun i => d i j) ∧ max 1 (v (x j)) ^ 2 ≤ b)
theorem use [NumberField k] (h : D.v364617 N) {γ ν : Type} [Fintype γ] [Fintype ν] {κ : γ → k}
    (hκ : Set.range D.v760515 ⊆ Set.range κ) {W : Submodule k (ν → k)} {x : ν → k} {Y : ℝ} (fr : w146287 W x D.w757149 Y)
    (hY : ht κ + 1 ≤ Y) (hν : Fintype.card ν ≤ N) (ι : D.w648101 → ν) (hx : ∀ j, x (ι j) = D.x j) (w553964 : ν → Bool)
    (l1 : ∀ j, w553964 (ι j) = j.2.isRight) {ρ a n : ℕ} (a0 : 0 < a) (a3 : a ≤ 3) (hn : n ≤ w731930 5 N) {d : Fin ρ → ν → k}
    (hρ : ρ = Module.finrank k W) (hd : ∀ i, d i ∈ W ∧ ∃ Δ, D.w599387 (d i ∘ ι) Δ) {y y' : k} (w253539 : y' ≠ 0)
    (H : ∀ (v : AbsoluteValue k ℝ) c (E P : ℝ), D.w760012 v c → w650785 v E → v 2⁻¹ ≤ E → (∀ z ∈ Set.range κ, v z ≤ E) →
      (∀ (w : Fin ρ → Fin ρ → k) (b : Fin ρ → ℝ), (∀ j, w691908 v ι x w553964 d c (w j) (b j)) → v (of w).det ≤ P * ∏ j, b j) →
        v y ≤ E ^ n * P ^ a ∧ v y' ≤ E ^ n * P ^ a) : w877789 (y / y') ≤ w731930 8 N * Y := by
  classical
  have : Nonempty (w529675 g M) := ⟨D.c₀.1 none⟩
  have w732670 : ρ ≤ N := hρ.trans_le (W.finrank_le.trans ((Module.finrank_fintype_fun_eq_card k).trans_le hν))
  refine (fr (Option γ) ρ a (n + (Fintype.card (Fin ρ → w529675 g M) + N * ρ) * a) d w553964 (fun o => o.elim 2⁻¹ κ) y y' a0 hρ
    (fun i => (hd i).1) w253539 fun v => ?_).trans ?_
  · obtain ⟨c, hb⟩ := h.w814347 v
    refine ⟨{j | w553964 j = true → ∃ χ, j = ι (c, .inr χ)}, fun j hj e => ?_, fun E R hE ht hR hM => ?_⟩
    · obtain ⟨χ, rfl⟩ := hj e
      rw [hx]
      exact ⟨h.w711489 c χ, fun O => h.tor v c χ O hb⟩
    have t2 : ∀ z ∈ Set.range κ, v z ≤ E := by rintro _ ⟨z, rfl⟩; exact ht (some z)
    have w465394 : 1 ≤ E ^ N := one_le_pow₀ hE.1
    have w110838 : ∀ j, w553964 j = false → (w553964 j = true → ∃ χ, j = ι (c, .inr χ)) ∧ (w641249 w553964 x d j = fun i => d i j) ∧
        w895879 v w553964 x j = max 1 (v (x j)) ^ 2 := fun j e =>
      ⟨fun z => absurd (e.symm.trans z) Bool.false_ne_true, funext fun i => by simp [w641249, e], by simp [w895879, e]⟩
    have := H v c E (E ^ (Fintype.card (Fin ρ → w529675 g M) + N * ρ) * R) hb hE (ht none) t2 fun w b hr => by
      have w747348 : ∀ j, b j ≤ E ^ N * b j := fun j => le_mul_of_one_le_left (zero_le_one.trans (hr j).1) w465394
      have w277002 : ∀ j, 0 ≤ E ^ N * b j := fun j => (zero_le_one.trans (hr j).1).trans (w747348 j)
      refine (w061499 (C := w529675 g M) hE hR (fun j => (w123263 _ _ _ _).le) hM w277002 fun j => ?_).trans (le_of_eq ?_)
      · obtain ⟨a1, ⟨⟨o, e⟩, a2⟩ | ⟨χ, a2⟩ | ⟨f, a0, a2, a3⟩⟩ := hr j
        · obtain ⟨A, a3, w560602⟩ := h.om v E c o hE (ht none)
            (fun e => ⟨t2 _ (hκ ⟨.inr (some (0, e)), rfl⟩), t2 _ (hκ ⟨.inr (some (1, e)), rfl⟩)⟩) hb
          refine ⟨A e, fun c' => ι (c, .inl (o, c')), a2.trans (funext fun i => (h.v957874 (w560602 · e) (hd i).2).trans ?_),
            fun c' => ⟨(w110838 _ (l1 _)).1, mul_le_mul (a3 e c') (le_trans ?_ a1) (w123263 _ _ _ _).le (zero_le_one.trans w465394)⟩⟩
          · rw [Finset.sum_apply]
            exact Finset.sum_congr rfl fun c' _ => congrArg (A e c' * ·) (congrFun (w110838 _ (l1 _)).2.1 i).symm
          · exact ((w110838 _ (l1 (c, .inl (o, c')))).2.2.trans (by rw [hx, max_eq_left (hb _), one_pow])).le
        · exact w467740.one' (w277002 j) ⟨ι (c, .inr χ), fun _ => ⟨χ, rfl⟩, a2.trans (funext fun i => by simp [w641249, l1, hx, w632472.w511031]),
            le_trans (by simp [w895879, l1]) (a1.trans (w747348 j))⟩
        · exact w467740.one' (w277002 j) ⟨f, (w110838 f a0).1, a2.trans (w110838 f a0).2.1.symm, (w110838 f a0).2.2.trans_le (a3.trans (w747348 j))⟩
      · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
        ring
    rwa [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add] at this
  have w450000 : 0 ≤ ht κ := (w642562.w231710.w711638 κ).symm ▸ Finset.sum_nonneg fun _ _ => w307508 _
  have b : a + 2 * (n + (Fintype.card (Fin ρ → w529675 g M) + N * ρ) * a) ≤ w731930 8 N :=
    ((Le.v458496 (by omega)).add (Le.mul Le.v952775 (Le.add (fun _ => hn) ((((Le.v570375 w732670).w581959.w350092 (Le.v570375 h.w367890.2.2.2.2.2)).add
      ((Le.v570375 le_rfl).mul (Le.v570375 w732670))).mul (Le.v458496 (by omega))))) : Le 8 N _) h.w641148
  generalize n + (Fintype.card (Fin ρ → w529675 g M) + N * ρ) * a = m at b
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by linarith))
  rw [w642562.w231710.w711638, Fintype.sum_option, Nat.cast_add, add_mul, Nat.cast_mul, mul_comm _ (m : ℝ), mul_assoc]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)) _
  have := w972706 (k := k)
  change w877789 (2⁻¹ : k) + ∑ i, w877789 (κ i) + 1 ≤ _
  rw [← w642562.w231710.w711638, Nat.cast_ofNat]
  linarith
theorem w161048 [NumberField k] (hN : w524132 N) {β : Type} [Fintype β] (c : Fintype.card β ≤ N) {Y : ℝ} (w279962 : 0 ≤ Y) {y : β → k}
    (h : ∀ i, w877789 (y i) ≤ w731930 8 N * Y) : ht y ≤ w731930 9 N * Y := by
  rw [w642562.w231710.w711638]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans ?_
  rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((Le.v570375 c).mul (fun _ => le_rfl) : Le 9 N _) hN)) w279962

theorem w457624 : w296086 := by
  classical
  intro g r M k _ X α γ _ _ _ D N κ h hκ W Y ρ d φ hρ hd ⟨J, w513829⟩ w976298 hc fr hY
  obtain ⟨c1, -, w915672, w905775, w383179, -⟩ := h.w367890
  have w450000 : 0 ≤ ht κ := (w642562.w231710.w711638 κ).symm ▸ Finset.sum_nonneg fun _ _ => w307508 _
  refine w161048 h.w641148 w915672 (by linarith) fun χ => ?_
  rw [← div_one (D.v413562 _ _ _ χ)]
  refine use h hκ fr hY c1 .inl (fun _ => rfl) (Sum.elim (fun j => j.2.isRight) fun _ => false) (fun _ => rfl)
    (a := 3) (n := w731930 4 N + 1) (by norm_num) le_rfl ((Le.add (fun _ => le_rfl) Le.v952775 : Le 5 N _) h.w641148)
    (d := fun i => Sum.elim (d i) (φ i)) hρ hd one_ne_zero fun v c E R hb hE h2 ht H => ?_
  have h1 : ∀ j, w691908 v .inl (Sum.elim D.x (D.w511031 (d 0))) (Sum.elim (fun j => j.2.isRight) fun _ => false)
      (fun i => Sum.elim (d i) (φ i)) c (fun i => if j = i then 1 else 0) 1 := fun j =>
    ⟨le_rfl, .inl ⟨J j, funext fun i => (congrFun (congrFun w513829 j) i).symm⟩⟩
  have a1 := w702876 v H h1 0 (h1 0)
  have a2 := w702876 v H h1 0 ⟨le_rfl, .inr (.inl ⟨χ, rfl⟩)⟩
  have a3 := w702876 v H h1 0 ⟨one_le_pow₀ (le_max_left _ _), .inr (.inr ⟨.inr (c, χ), rfl, rfl, le_rfl⟩)⟩
  have s : w558988 (w731930 1 N) (-∑ o, D.e χ o * MvPolynomial.rename (Prod.mk o) (D.W (c.1 o))) :=
    (w056784.H.w558988.v078602 fun o _ => (w056784.H.w558988.int ((h.e χ).2 o)).mul ((h.sq _).1.w876644 _)).v480196.mono (le_trans (by
      rw [Finset.card_univ]; omega) ((Le.mul (a := 3) Le.v952775 (Le.v570375 le_rfl) : Le 1 N _) h.w641148))
  have w560602 := w056784.H.w258759 _ k v E _ (fun p : w570889 r × _ => w500984 D.ζ D.u (fun b => D.w131897 (d 0) (p.1, b))
    (fun b => D.x (c, .inl (p.1, b))) p.2) _ (h.w641148.w731930 1) (w905775.trans (w299695.w765902 1 N)) s hE h2 fun p =>
      w673593 (fun z => v z ≤ E) (ht _ (hκ ⟨.inr none, rfl⟩))
        (fun e => ⟨ht _ (hκ ⟨.inr (some (0, e)), rfl⟩), ht _ (hκ ⟨.inr (some (1, e)), rfl⟩)⟩)
        (fun e => ht _ (w976298 ⟨_, rfl⟩)) (fun e => (hb _).trans hE.1) p.2
  obtain ⟨w747348, w583709, w462446⟩ := w667671 hE.1 ((map_one v).ge.trans ((congrArg v (if_pos rfl)).ge.trans a1)) a2 a3 w560602
    (w299695.w506559 3 1 N).le
  refine ⟨?_, (map_one v).le.trans w462446⟩
  rw [← hc c, pow_succ', mul_assoc, w632472.v413562, sub_eq_add_neg]
  refine hE.add w747348 (le_trans (le_of_eq (congrArg v ?_)) w583709)
  simp only [map_neg, map_sum, map_mul, map_intCast, MvPolynomial.aeval_rename]
  rfl

theorem w938558 : w920300 := by
  classical
  intro g r M k _ X α γ _ _ _ D N κ h hκ W Y w492572 w482155 fr hY
  obtain ⟨c1, c2, -⟩ := h.w367890
  rw [Fintype.card_sum] at c1
  have w450000 : 0 ≤ ht κ := (w642562.w231710.w711638 κ).symm ▸ Finset.sum_nonneg fun _ _ => w307508 _
  have w279962 : 0 ≤ Y := by linarith
  obtain ⟨ρ, hρ⟩ := Nat.exists_eq_succ_of_ne_zero (_root_.mt Submodule.finrank_eq_zero.1 w492572)
  let B := Module.finBasisOfFinrankEq k W hρ
  obtain ⟨Ω, w976298⟩ : ∃ Ω : w247873 g r M → Fin (ρ + 1) → k, ∀ p, Ω p = fun i => D.w131897 (B i) p := ⟨_, fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : w217210 M D.T → X → Fin (ρ + 1) → k, ∀ c χ, L c χ = fun i => D.w511031 (B i) (c, χ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨w246440, m, inj, hcb⟩ : ∃ w246440 : (Fin (ρ + 1) → k) → D.w648101 → k, (∀ x, w246440 x ∈ W) ∧ (∀ x, w246440 x = 0 → x = 0) ∧
      ∀ x j, w246440 x j = ∑ i, (B i).1 j * x i := ⟨fun x => (∑ i, x i • B i).1, fun x => Subtype.property _, fun x e =>
    funext (Fintype.linearIndependent_iff.1 B.linearIndependent x (Subtype.ext e)), fun x j => by simp [mul_comm]⟩
  have w802905 : ∀ x p, D.w131897 (w246440 x) p = Ω p ⬝ᵥ x := fun x p => by
    simp only [w632472.w131897, hcb, dotProduct, w976298, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have w538570 : ∀ x c χ, D.w511031 (w246440 x) (c, χ) = L c χ ⬝ᵥ x := fun x c χ => by
    simp only [w632472.w511031, hcb, dotProduct, hL, Finset.mul_sum, mul_assoc]
  have w179563 : ∀ δ ∈ W, D.w131897 δ = 0 → ∀ c χ, D.w511031 δ (c, χ) = D.w511031 δ (D.c₀, χ) := fun δ a z c χ =>
    (h.w705392 c χ).elim fun J e => sub_eq_zero.1 ((e δ (w482155 δ a)).trans (by simp [z]))
  have rk : (of (Sum.elim Ω (L D.c₀))).rank = ρ + 1 := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x hx => inj x (funext ?_)),
      Module.finrank_fin_fun]
    have z : D.w131897 (w246440 x) = 0 := funext fun p => (w802905 x p).trans (congrFun hx (.inl p))
    rintro ⟨c, ⟨o, a⟩ | χ⟩
    · exact (h.w630743 c o a).elim fun J e => (e _ (w482155 _ (m x))).trans (by simp [z])
    · exact (mul_eq_zero.1 ((w179563 _ (m x) z c χ).trans ((w538570 x _ χ).trans (congrFun hx (.inr χ))))).resolve_left
        (inv_ne_zero (h.w711489 c χ))
  have key : ∀ I : Fin (ρ + 1) → w247873 g r M ⊕ X, (∀ j : Fin (ρ + 1), (j : ℕ) < (of Ω).rank → (I j).isLeft = true) →
      (of fun j => Sum.elim Ω (L D.c₀) (I j)).det ≠ 0 → ∀ c,
      (of fun j => Sum.elim Ω (L c) (I j)).det = (of fun j => Sum.elim Ω (L D.c₀) (I j)).det := fun I hI w713276 c => by
    refine w291956 ((rank_le_card_width (of Ω)).trans (Fintype.card_fin _).le) (Submodule.span _ (Set.range Ω))
      (rank_eq_finrank_span_row (of Ω)).symm _ _ (fun j hj => ?_) (fun j => ?_) w713276
    · obtain ⟨p, e⟩ := Sum.isLeft_iff.1 (hI j hj)
      rw [e]
      exact ⟨Submodule.subset_span ⟨p, rfl⟩, rfl⟩
    · rcases I j with p | χ
      · exact (sub_self (Ω p)).symm ▸ zero_mem _
      · obtain ⟨J, e⟩ := h.w705392 c χ
        have : L c χ - L D.c₀ χ = ∑ p, J p • Ω p := funext fun i => by
          simp only [hL, w976298, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e _ (w482155 _ (B i).2)]
        exact this.symm ▸ sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have z0 : w877789 (0 : k) ≤ w731930 8 N * Y := le_trans (by simp [w877789]) (mul_nonneg (Nat.cast_nonneg _) w279962)
  obtain ⟨x, x0, x1, w838305⟩ | ⟨Z, J, w223984, y2⟩ := w908322.w500014 k {z | w877789 z ≤ w731930 8 N * Y} (ρ + 1) _ _ _ Ω (L D.c₀) rfl rk ρ.succ_pos
    fun I I' hI => by
      by_cases n1 : (of fun j => Sum.elim Ω (L D.c₀) (I j)).det = 0
      · rw [n1, zero_div]; exact z0
      by_cases w570428 : (of fun j => Sum.elim Ω (L D.c₀) (I' j)).det = 0
      · rw [w570428, div_zero]; exact z0
      refine use h hκ fr hY ((Nat.le_add_right _ _).trans c1) id (fun _ => rfl) (fun j => j.2.isRight) (fun _ => rfl)
        (a := 1) (n := 0) one_pos (by norm_num) (Nat.zero_le _) (d := fun i => B i) hρ.symm
        (fun i => ⟨(B i).2, w482155 _ (B i).2⟩) w570428 fun v c E P _ _ _ _ H => ?_
      have fin : ∀ I : Fin (ρ + 1) → w247873 g r M ⊕ X, v (of fun j => Sum.elim Ω (L c) (I j)).det ≤ E ^ 0 * P ^ 1 := fun I => by
        refine (H _ (fun _ => 1) fun j => ⟨le_rfl, ?_⟩).trans (by simp)
        rcases I j with p | χ
        · exact .inl ⟨p, w976298 p⟩
        · exact .inr (.inl ⟨χ, hL c χ⟩)
      rw [← key I (fun j => (hI j).1.2) n1 c, ← key I' (fun j => (hI j).2.2) w570428 c]
      exact ⟨fin I, fin I'⟩
  · have z : D.w131897 (w246440 x) = 0 := funext fun p => (w802905 x p).trans (x1 p)
    exact .inl ⟨w246440 x, m x, fun e => x0 (inj x e), z, h.w436108 z, w161048 h.w641148 ((Nat.le_add_left _ _).trans c1) w279962
      fun ⟨c, χ⟩ => by rw [w179563 _ (m x) z, w538570]; exact w838305 χ⟩
  · exact .inr ⟨ρ, fun i => w246440 fun j => Z j i, hρ.symm, fun i => m _, ⟨J, Matrix.ext fun j i =>
      (w802905 _ _).trans (congrFun (congrFun w223984 j) i)⟩, w161048 h.w641148 c2 w279962 fun p => by rw [w802905]; exact y2 p 0⟩
end w056784.w023567
