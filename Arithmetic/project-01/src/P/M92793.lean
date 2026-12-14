import P.M45153

set_option autoImplicit false
noncomputable section
namespace w901613.T
open Finset Matrix
variable {L P F : Type} [Field L] [NumberField L] [Field F] [Fintype F] {m : ℕ}

theorem v537254 {c : Fin (2 * m + 3) → L} {α β : Fin (2 * m + 3) → Fin m → L} {ξ η : P → L} {κ r : ℕ} {U : ℝ} (w383021 : 1 ≤ U)
    (hκ : κ * m = r + m ^ 2) (hr : 2 * (m * (m ^ 2 + 2)) ^ 2 ≤ r) (r2 : 2 ≤ r) (e : F → P) (hn : 2 * (κ * m + 1) ≤ Fintype.card F)
    {pa pb pc pd : P} (ha : ξ pa = 0) (hb : ξ pb = η pb) (hd : η pd = 0) (h0 : ∀ p, η p = 0 → ξ p ≠ 0)
    (x0 : ∀ p, w939384 c α β ξ η p ≠ 0 ∧ w168457 (w939384 c α β ξ η p) ≤ U)
    (h1 : ∀ (τ : Fin 3 ↪ Fin (2 * m + 3)) (T : Fin (κ * m + 1) ↪ F), ∃ (ρ : Fin r ↪ Fin (κ * m + 1))
      (col : Fin r → Fin κ → Fin 3), v327689.D ⟨κ, r, fun i => e (T (ρ i)), fun j a => τ (col j a)⟩ (w939384 c α β ξ η) ≠ 0)
    (h2 : ∀ (τ : Fin 3 ↪ Fin (2 * m + 3)) (b : Bool), ∃ col : Fin 2 → Fin 1 → Fin 3,
      v327689.D ⟨1, 2, cond b ![pa, pb] ![pc, pd], fun j a => τ (col j a)⟩ (w939384 c α β ξ η) ≠ 0) :
    w168457 ![ξ pc, η pc] ≤ (2 * ((2 * m + 3) * m + 1) * ((2 * m + 3) ^ 3 * (Fintype.card F ^ 2 + 2)) * (ex m κ r + r * κ) : ℕ) * U := by
  classical
  obtain z | hc := eq_or_ne (η pc) 0
  · refine le_trans (w895634 (x := ξ pc • (0 : Unit → L) ^ 0) (by simp [z])) ?_
    rw [w406690 _ (h0 _ z), w783478, Nat.cast_zero, zero_mul]
    positivity
  obtain ⟨u⟩ : Nonempty (Fin (κ * m + 1) ↪ F) := Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; omega)
  choose ρ col h1 using fun τ (p : Fˣ × F) => h1 τ ⟨fun i => p.1 * u i + p.2, fun i j z => u.injective (by simpa using z)⟩
  choose col' h2 using h2
  have w169351 : w939384 c β α η ξ = w939384 c α β ξ η := by unfold w939384; simp only [add_comm]
  generalize hx : w939384 c α β ξ η = x at *
  let μ : (Fin 3 ↪ Fin (2 * m + 3)) × (Fˣ × F ⊕ Bool) → v327689 P (Fin (2 * m + 3)) := fun γ => γ.2.elim
    (fun p => ⟨κ, r, fun i => e (p.1 * u (ρ γ.1 p i) + p.2), fun j a => γ.1 (col γ.1 p j a)⟩)
    fun b => ⟨1, 2, cond b ![pa, pb] ![pc, pd], fun j a => γ.1 (col' γ.1 b j a)⟩
  have w525533 : 1 ≤ κ := Nat.pos_of_mul_pos_right (hκ ▸ (by omega : 0 < r + m ^ 2))
  have hμ : ∀ γ, (μ γ).D x ≠ 0 ∧ 0 < (μ γ).r ∧ (μ γ).r ≤ r ∧ (μ γ).κ ≤ κ := by
    rintro ⟨τ, p | b⟩
    exacts [⟨h1 τ p, zero_lt_two.trans_le r2, le_rfl, le_rfl⟩, ⟨h2 τ b, two_pos, r2, w525533⟩]
  obtain ⟨A, hA⟩ : ∃ A, A = 2 * ((2 * m + 3) * m + 1) := ⟨_, rfl⟩
  have key : ∀ v w, w668408 v w → ∀ θ, w < θ → θ ^ A = v (ξ pc / η pc) →
      ∃ γ, θ * v ((μ γ).D x) ≤ w ^ ex m (μ γ).κ (μ γ).r * (μ γ).B x v := fun v w h θ t ht => by
    have t1 : 1 < θ := h.1.trans_lt t
    obtain ⟨i, w674330, w399631⟩ := w938749 (fun j : _ × _ => v (α j.1 j.2)) (fun j => v (β j.1 j.2)) (fun _ => v.nonneg _) t1.le
    simp only [Fintype.card_prod, Fintype.card_fin] at w674330
    let I := fun s => univ.filter fun j => v (β s j) ≤ θ ^ (2 * i) * v (α s j)
    obtain ⟨k, hk⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
      (fun s => (⟨(I s).card, Nat.lt_succ_of_le (card_finset_fin_le _)⟩ : Fin (m + 1))) (n := 2) (by simp; omega)
    obtain ⟨τ, hτ⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 3) hk
    replace hτ : ∀ a, (I (τ a)).card = k := fun a => congrArg Fin.val (mem_filter.1 (hτ ⟨a, rfl⟩)).2
    let R := fun p => v (ξ p) ≤ θ ^ (2 * i + 1) * v (η p)
    by_contra! n
    have both : ∀ o, #{j | R ((μ (τ, o)).ρ j)} ≤ (μ (τ, o)).κ * k + 1 ∧
        #{j | ¬ R ((μ (τ, o)).ρ j)} ≤ (μ (τ, o)).κ * (m - k) + 1 := fun o => by
      have q : ∀ j a, (I ((μ (τ, o)).col j a)).card = k := by rcases o with o | o <;> exact fun _ _ => hτ _
      refine ⟨not_lt.1 fun a => (n (τ, o)).not_ge (hx ▸ v992182 h t _ I (fun j a => (q j a).le) _ a fun j b => ?_),
        not_lt.1 fun a => (n (τ, o)).not_ge (w169351 ▸ v992182 h t _ (fun s => (I s)ᶜ) (fun j a => by
          rw [card_compl, q, Fintype.card_fin]) _ a fun j b => ?_)⟩ <;> replace b := (mem_filter.1 b).2
      · refine ⟨fun z => h0 _ z (by simpa [R, z] using b), fun s l d => ?_⟩
        rw [map_mul, map_mul]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (v.nonneg _)) (by positivity)).trans
          (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right ((w399631 (s, l)).resolve_left (by simpa [I] using d))
            (v.nonneg _)))
      · refine ⟨fun z => b (show v _ ≤ _ by rw [z, map_zero]; positivity), fun s l d => ?_⟩
        rw [map_mul, map_mul]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mem_filter.1 (notMem_compl.1 d)).2 (v.nonneg _))
          (by positivity)).trans (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (not_le.1 b).le (v.nonneg _)))
    have w450000 : 0 < k.1 := Nat.pos_of_ne_zero fun z => by
      have : #{j | R (![pa, pb] j)} ≤ 1 * k + 1 := (both (.inr true)).1
      rw [z, filter_true_of_mem fun j _ => (Fin.forall_fin_two (p := fun j => R (![pa, pb] j))).2
        ⟨show v (ξ pa) ≤ _ by rw [ha, map_zero]; positivity, show v (ξ pb) ≤ _ * v (η pb) from
          hb ▸ le_mul_of_one_le_left (v.nonneg _) (one_le_pow₀ t1.le)⟩ j] at this
      exact absurd (show 2 ≤ 1 from this) (by norm_num)
    have km : k.1 < m := Nat.sub_ne_zero_iff_lt.1 fun z => by
      have : #{j | ¬ R (![pc, pd] j)} ≤ 1 * (m - k) + 1 := (both (.inr false)).2
      rw [z, filter_true_of_mem fun j _ => (Fin.forall_fin_two (p := fun j => ¬ R (![pc, pd] j))).2
        ⟨not_le.2 (show _ * v (η pc) < v (ξ pc) by
          rw [← lt_div_iff₀ (v.pos hc), ← map_div₀, ← ht]; exact pow_lt_pow_right₀ t1 (by omega)),
        not_le.2 (show _ * v (η pd) < v (ξ pd) by rw [hd, map_zero, mul_zero]; exact v.pos (h0 _ hd))⟩ j] at this
      exact absurd (show 2 ≤ 1 from this) (by norm_num)
    have w456038 : (1 : ℝ) ≤ k.1 := by exact_mod_cast w450000
    have w475049 : (k.1 + 1 : ℝ) ≤ m := by exact_mod_cast km
    have := w739387 u hn (fun y => (if R (e y) then (m : ℝ) else 0) - k.1) (fun y => by split_ifs <;> nlinarith)
      (t := (m * (m ^ 2 + 2)) ^ 2) fun a a0 b => by
        obtain ⟨w747348, w583709⟩ := both (.inl (Units.mk0 a a0, b))
        have im : ∀ (q : P → Prop) [DecidablePred q], #{j | q (e (a * u (ρ τ (Units.mk0 a a0, b) j) + b))} ≤
            #{j | q (e (a * u j + b))} := fun q _ =>
          card_le_card_of_injOn _ (fun j => by simp) (ρ τ (Units.mk0 a a0, b)).injective.injOn
        have w462446 := card_filter_add_card_filter_not (s := univ) fun j => R (e (a * u (ρ τ (Units.mk0 a a0, b) j) + b))
        have w810668 := card_filter_add_card_filter_not (s := univ) fun j => R (e (a * u j + b))
        have w623347 := im R
        have w355749 := im fun p => ¬ R p
        change #{j | R (e (a * u (ρ τ (Units.mk0 a a0, b) j) + b))} ≤ κ * k + 1 at w747348
        change #{j | ¬ R (e (a * u (ρ τ (Units.mk0 a a0, b) j) + b))} ≤ κ * (m - k) + 1 at w583709
        rw [card_fin] at w462446 w810668
        rw [Nat.mul_sub] at w583709
        have := Nat.mul_le_mul_left κ km.le
        rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_fin, nsmul_eq_mul, nsmul_eq_mul]
        generalize #{j | R (e (a * u j + b))} = y at *
        have c1 : (y : ℝ) ≤ κ * k.1 + (m ^ 2 + 2) := by exact_mod_cast (by omega : y ≤ κ * k + (m ^ 2 + 2))
        have c2 : (κ * k.1 : ℝ) ≤ y + (m ^ 2 + 1) := by exact_mod_cast (by omega : κ * k ≤ y + (m ^ 2 + 1))
        push_cast
        exact sq_le_sq' (by nlinarith) (by nlinarith)
    norm_cast at this
    omega
  clear_value μ
  have := v650697 ((∏ γ, (μ γ).D x) ^ A • ![ξ pc / η pc, 1]) (fun j : Σ γ, Fin (μ γ).r => x ((μ j.1).ρ j.2))
    (fun _ => (x0 _).1) (fun j => (μ j.1).κ * A) ((∑ γ, ex m (μ γ).κ (μ γ).r) * A) fun v w h i => by
      obtain ⟨θ, t0, ht⟩ : ∃ θ, 0 ≤ θ ∧ θ ^ A = max 1 (v (ξ pc / η pc)) :=
        ⟨_, by positivity, Real.rpow_inv_natCast_pow (by positivity) (by omega)⟩
      have l := fun γ => v327689.le (m := m) h (μ γ) (hμ γ).2.1 x
      obtain ⟨γ, hγ⟩ : ∃ γ, θ * v ((μ γ).D x) ≤ w ^ ex m (μ γ).κ (μ γ).r * (μ γ).B x v := (le_or_gt θ w).elim
        (fun t => ⟨(Fin.castLEEmb (by omega), .inr true), (mul_le_mul_of_nonneg_right t (v.nonneg _)).trans (l _)⟩)
        fun t => key v w h θ t (ht.trans ((max_choice _ _).resolve_left
          (ht ▸ (one_lt_pow₀ (h.1.trans_lt t) (by omega)).ne')))
      simp only [pow_mul, prod_pow _ A, ← mul_pow, Fintype.prod_sigma, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      refine le_trans ?_ (pow_le_pow_left₀ (a := θ * ∏ γ, v ((μ γ).D x))
        (mul_nonneg t0 (prod_nonneg fun _ _ => v.nonneg _)) ?_ A)
      · rw [Pi.smul_apply, smul_eq_mul, map_mul, map_pow, map_prod, mul_pow, mul_comm, ht]
        exact mul_le_mul_of_nonneg_right (by fin_cases i <;> simp) (pow_nonneg (prod_nonneg fun _ _ => v.nonneg _) _)
      · rw [← mul_prod_erase _ _ (mem_univ γ), ← mul_prod_erase _ _ (mem_univ γ), ← mul_assoc]
        exact mul_le_mul hγ (prod_le_prod₀ (fun _ _ => v.nonneg _) fun γ _ =>
          (le_mul_of_one_le_left (v.nonneg _) h.1).trans (l γ)) (prod_nonneg fun _ _ => v.nonneg _)
          ((mul_nonneg t0 (v.nonneg _)).trans hγ)
  rw [w406690 _ (pow_ne_zero _ (prod_ne_zero_iff.2 fun γ _ => (hμ γ).1)), ← w406690 _ hc, Fintype.sum_sigma, sum_mul,
    Nat.cast_sum, ← sum_add_distrib, show η pc • ![ξ pc / η pc, 1] = ![ξ pc, η pc] by simp [mul_div_cancel₀ _ hc]] at this
  refine this.trans ((sum_le_card_nsmul _ _ ((A * (ex m κ r + r * κ) : ℕ) * U) fun γ _ => ?_).trans ?_)
  · obtain ⟨-, -, a, b⟩ := hμ γ
    refine (add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) w383021) (sum_le_card_nsmul _ _ (((μ γ).κ * A : ℕ) * U) fun j _ =>
      mul_le_mul_of_nonneg_left (x0 _).2 (Nat.cast_nonneg _))).trans ?_
    rw [card_fin, nsmul_eq_mul, ← mul_assoc, ← add_mul, ← Nat.cast_mul, ← Nat.cast_add, ← mul_assoc, ← add_mul, mul_comm A]
    unfold ex
    gcongr
  · rw [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, ← hA, ← mul_assoc, mul_comm A, card_univ, Fintype.card_prod,
      Fintype.card_sum, Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_units, sq]
    simp only [Fintype.card_fin, Fintype.card_bool]
    gcongr
    exacts [Nat.descFactorial_le_pow _ _, Nat.sub_le _ _]

end w901613.T
