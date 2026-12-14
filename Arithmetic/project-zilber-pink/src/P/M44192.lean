import P.M56834

set_option autoImplicit false

noncomputable section
namespace w228282.B
open Matrix Complex w810138

variable {g r M : ℕ}

theorem w589000 {T T' : w300491 (g + r)} (hT : T ∈ w982834 g r) (hT' : T' ∈ w982834 g r) (h : w478944 (co M T) (co M T'))
    (o : w570889 r) : w478944 (v892529 M (v918804 T) (w340883 T *ᵥ w097175 o)) (v892529 M (v918804 T') (w340883 T' *ᵥ w097175 o)) := by
  obtain ⟨s, hs, e⟩ := h
  refine ⟨s * ex (w914363 (w833695 T) o / 2) / ex (w914363 (w833695 T') o / 2), div_ne_zero (mul_ne_zero hs (w714227 _)) (w714227 _),
    funext fun c => ?_⟩
  have := congrFun e (o, c)
  rw [Pi.smul_apply, w742262 hT, w742262 hT', smul_eq_mul] at this
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (w714227 _), this]
  ring

theorem w036590 {T T' : w300491 (g + r)} (hT : T ∈ w982834 g r) (hT' : T' ∈ w982834 g r) {s : ℂ}
    (e : co M T' = s • co M T) : w814753 M (v918804 T') = s • w814753 M (v918804 T) := funext fun c => by
  rw [Pi.smul_apply, ← w521492 hT.1, ← w521492 hT'.1, e]; rfl

theorem w972261 {τ τ' : w300491 g} (h : w478944 (w814753 M τ) (w814753 M τ')) (a : w613553 g → ℤ) :
    w478944 (v892529 M τ (w283547 a)) (v892529 M τ' (w283547 a)) := by
  obtain ⟨s, hs, e⟩ := h
  refine ⟨s, hs, funext fun c => ?_⟩
  rw [Pi.smul_apply, ← zero_add (w283547 a), v544306, v544306, w682366, w682366, e, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, mul_left_comm]

theorem w469004 (g : ℕ) : (I • 1 : w300491 g) ∈ w499241 g := by
  refine ⟨isSymm_one.smul _, ?_⟩
  have : (I • 1 : w300491 g).map im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  rw [this]; exact PosDef.one

theorem w126440 {a : ℂ} (h : ex a = 1) : ∃ n : ℤ, a = n := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  exact ⟨n, mul_left_cancel₀ two_pi_I_ne_zero (hn.trans (mul_comm _ _))⟩

namespace v479324
variable (X : v479324) {c₀ : ℝ} {𝒯 : Finset (Finset (w529675 g M))}
include X

theorem w602365 (hG : w767388 g M c₀ 𝒯) (γ : w467740 (g + r)) (hγ : γ ∈ w457624 g r M) :
    (w217070 (2 * M) (w769232 γ.1) 1 ∨ r = 0 ∧ w217070 (2 * M) (w769232 γ.1) (-1)) ∧
      ∀ i j, (M : ℤ) ∣ γ.1 (w694113 g r (.inl i)) (.inr (Fin.natAdd g j)) := by
  obtain ⟨h, hp⟩ := (X.w400932 γ).1 hγ
  obtain ⟨-, γ₀, b, c, e0, e⟩ := (X.w066881 g r).2.2.1 γ h
  have hn : ∀ τ ∈ w499241 g, w478944 (w814753 M τ) (w814753 M (v089970 γ₀.1 τ)) := fun τ hτ => by
    obtain ⟨t1, t2, -⟩ := (X.w894543 g r).2.1 τ hτ 0 0 isSymm_zero
    obtain ⟨s, hs, w410163⟩ := hp _ t1
    have := w036590 t1 (X.w893910 h t1) w410163
    rw [(X.w726765 h e t1).1, t2] at this
    exact ⟨s, hs, this⟩
  have key : ∀ (j : Fin r) (a : w613553 g → ℤ) i, (M : ℤ) ∣ (γ₀.1 *ᵥ a) i + b i j - a i := fun j a i => by
    obtain ⟨t1, t2, w823203, -⟩ := (X.w894543 g r).2.1 _ (w469004 g) (Matrix.of fun i _ => w283547 a i) 0 isSymm_zero
    have h1 := w589000 t1 (X.w893910 h t1) (hp _ t1) (v201174 j)
    rw [(X.w726765 h e t1).1, (X.w726765 h e t1).2.1, t2, w823203, w708098, mulVec_single_one, mulVec_single_one] at h1
    obtain ⟨l, hl⟩ := (X.hf g M hG.w441847.1 (dvd_trans ⟨2, rfl⟩ hG.w441847.2.1) _ (X.w640582 γ₀ (w469004 g))).2.1 _ _
      (w864450 (w203803 (w972261 (hn _ (w469004 g)) a)) h1)
    have h2 : (toR (v886128 γ₀.1) *ᵥ w283547 a) i + ((b i j : ℚ) : ℝ) = a i + M * l i := congrFun hl i
    rw [show toR (v886128 γ₀.1) *ᵥ w283547 a = _ from (w471976 γ₀.1 _).symm, w283547, Rat.cast_intCast] at h2
    have h3 : (γ₀.1 *ᵥ a) i + b i j = a i + M * l i := by exact_mod_cast h2
    exact ⟨l i, by linarith⟩
  have hb : ∀ i j, (M : ℤ) ∣ b i j := fun i j => by simpa using key j 0 i
  refine ⟨?_, fun i j => ?_⟩
  · rw [← e0]
    rcases hG.base.w602365 γ₀ (((X.a2 g M 𝒯 hG.w441847).1 γ₀).2 hn) with h1 | h1
    · exact .inl h1
    rcases r.eq_zero_or_pos with h0 | h0
    · exact .inr ⟨h0, h1⟩
    refine .inl fun i _ => False.elim ?_
    have h4 : (4 : ℤ) ∣ M := by exact_mod_cast hG.w441847.2.1
    have h5 := h4.trans (key ⟨0, h0⟩ (Pi.single i 1) i)
    have w911673 := h4.trans (hb i ⟨0, h0⟩)
    have h7 := (h4.trans (by push_cast; exact dvd_mul_left _ _)).trans (h1 i i)
    simp only [mulVec_single_one, col_apply, Pi.single_eq_same, Matrix.sub_apply, Matrix.neg_apply, one_apply_eq]
      at h5 h7
    omega
  · have h1 : ((γ.1 (w694113 g r (.inl i)) (.inr (Fin.natAdd g j)) : ℤ) : ℚ) = b i j :=
      (congrFun (congrFun e _) _).trans (w840028 _ _ _ i j)
    rw [Int.cast_injective h1]
    exact hb i j

theorem v709014 (hG : w767388 g M c₀ 𝒯) (T : w300491 (g + r)) (hT : T ∈ w982834 g r) (T' : w300491 (g + r)) (hT' : T' ∈ w982834 g r)
    (hp : w478944 (co M T) (co M T')) : ∃ γ ∈ w457624 g r M, T' = v089970 γ.1 T := by
  have hM := hG.w441847.1
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hG.w441847.2.1
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨κ, hκ, w977435⟩ := id hp
  have en := w036590 hT hT' w977435
  obtain ⟨γ₀, hc, hn, w368920⟩ : ∃ γ₀ : w467740 g, w217070 (2 * M) γ₀.1 1 ∧ (∀ τ ∈ w499241 g, w478944 (w814753 M τ) (w814753 M (v089970 γ₀.1 τ))) ∧
      v918804 T' = v089970 γ₀.1 (v918804 T) := by
    obtain ⟨γ₀, h0, w368920⟩ := hG.base.sep (v918804 T) hT.2 (v918804 T') hT'.2 ⟨κ, hκ, en⟩
    have hn := ((X.a2 g M 𝒯 hG.w441847).1 γ₀).1 h0
    rcases hG.base.w602365 γ₀ h0 with h1 | h1
    · exact ⟨γ₀, h1, hn, w368920⟩
    have ha : ∀ τ ∈ w499241 g, v089970 (-γ₀.1) τ = v089970 γ₀.1 τ := fun τ hτ => by
      have e : v886128 (-γ₀.1) = -1 * v886128 γ₀.1 := by ext i j; simp [v886128]
      rw [(X.w079641 g).1, (X.w079641 g).1, e, (((X.w079641 g).2.2.2 _ ((X.w079641 g).2.1 γ₀).1).2 τ hτ).2.2 _
        (SymplecticGroup.neg_mem (one_mem _)), ((X.w079641 g).2.2.1 _).2]
    refine ⟨⟨-γ₀.1, SymplecticGroup.neg_mem γ₀.2⟩, fun i j => ?_, fun τ hτ => (ha τ hτ).symm ▸ hn τ hτ,
      w368920.trans (ha _ hT.2).symm⟩
    rw [show (-γ₀.1 - 1) i j = -((γ₀.1 - -1) i j) by simp [sub_eq_add_neg, add_comm]]
    exact (h1 i j).neg_right
  have w596599 := w071638 X.law X.hf hM hG.w441847.2.1 hc (τ := v918804 T) hT.2 (w368920 ▸ en)
  choose l hl using fun j => (X.hf g M hM h2 _ (X.w640582 γ₀ (τ := v918804 T) hT.2)).2.1 _ _
    (w864450 (w203803 ⟨κ, hκ, w596599 _⟩) (w368920 ▸ w589000 hT hT' hp (v201174 j)))
  obtain ⟨B, hB⟩ : ∃ B : w772616 g r ℤ, w340883 T' = toR (v886128 γ₀.1) * w340883 T + w343542 (((M : ℤ) • B).map Int.cast) :=
    ⟨Matrix.of fun i j => l j i, Matrix.ext fun i j => by
      have := congrFun (hl j) i
      rw [mulVec_mulVec, w708098, mulVec_single_one, mulVec_single_one] at this
      simpa [w343542] using this⟩
  obtain ⟨D, hD⟩ : ∃ D, D = w833695 T' - w833695 T -
    v708981 ((2 : ℝ)⁻¹ • w601501 (w343542 (((M : ℤ) • B).map Int.cast)) (toR (v886128 γ₀.1) * w340883 T)) := ⟨_, rfl⟩
  have w878712 : D.IsSymm := hD ▸ (((X.w894543 g r).1 T' hT').2.1.sub ((X.w894543 g r).1 T hT).2.1).sub
    (IsSymm.map (((X.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _) ofReal)
  obtain ⟨γ, h, c, e, hx⟩ := (X.w066881 g r).2.2.2 γ₀ ((M : ℤ) • B) (-D.map re) (w878712.map _).neg
  obtain ⟨k, hk⟩ := h2
  have w734129 : ∀ S ∈ w982834 g r, ∀ t : ℂ, w814753 M (v089970 γ₀.1 (v918804 S)) = t • w814753 M (v918804 S) → ∀ o i,
      co M (v089970 γ.1 S) (o, i) = ex (w914363 (v708981 (w343542 c)) o / 2) * (t * co M S (o, i)) := fun S hS t ht o i => by
    have e1 : w524161 (((M : ℤ) • B) *ᵥ w569478 o) = M * M * w524161 (B *ᵥ w569478 o) := by
      simp only [smul_mulVec, w524161, dotProduct, Finset.mul_sum, Function.comp, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have e2 : w438876 (((M : ℤ) • B) *ᵥ w569478 o) (w899098 i) = M * w438876 (B *ᵥ w569478 o) (w899098 i) := by
      rw [smul_mulVec]; exact smul_dotProduct _ _ _
    have w694113 : (((M * M * w524161 (B *ᵥ w569478 o) : ℤ) : ℂ) / 2 + ((M * w438876 (B *ᵥ w569478 o) (w899098 i) : ℤ) : ℂ) / M) =
        ((k * M * w524161 (B *ᵥ w569478 o) + w438876 (B *ᵥ w569478 o) (w899098 i) : ℤ) : ℂ) := by
      have : (M : ℂ) = 2 * k := by exact_mod_cast hk
      push_cast
      rw [mul_div_cancel_left₀ _ hM']
      linear_combination ((M : ℂ) * w524161 (B *ᵥ w569478 o) / 2) * this
    rw [X.w795698 h e hS, w071638 X.law X.hf hM hG.w441847.2.1 hc (τ := v918804 S) hS.2 ht, e1, e2, w694113, w958366, w158689, one_mul,
      w742262 hS, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨p1, p2, w042049⟩ := X.w726765 h e hT
  have w182631 : w833695 (v089970 γ.1 T) + D = v708981 (w343542 c) + w833695 T' := by
    rw [w042049, hD]
    ext i j
    simp only [v708981, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, ofReal_add]
    ring
  have hq : ∀ o, ex (w914363 D o / 2) = 1 := fun o => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.hf g M hM ⟨k, hk⟩ (v918804 T') hT'.2).1 (w340883 T' *ᵥ w097175 o))
    have h1 := w734129 T hT κ (w368920 ▸ en) o i
    rw [show κ * co M T (o, i) = co M T' (o, i) from (congrFun w977435 _).symm, w742262 (X.w893910 h hT), w742262 hT', p1, p2,
      ← w368920, ← hB, mul_left_comm, ← w958366, ← add_div, ← w659464, ← w182631, w659464, add_div, w958366, ← mul_assoc] at h1
    exact (mul_eq_left₀ (mul_ne_zero hi (w714227 _))).1 h1.symm
  have w643909 : v708981 (w343542 c) = D := Matrix.ext fun i j => by
    choose n hn using fun o => w126440 (hq o)
    obtain ⟨a, ha⟩ : ∃ a : ℤ, D i j = a := by
      rcases v969489 w878712 i j with h1 | ⟨o, h1⟩
      · exact ⟨2 * n (v201174 i), by push_cast; linear_combination h1 + 2 * hn (v201174 i)⟩
      · exact ⟨n o - n (v201174 i) - n (v201174 j), by
          push_cast; linear_combination (1 / 2 : ℂ) * h1 + hn o - hn (v201174 i) - hn (v201174 j)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : ℤ, c i j = a' := by
      have h1 : ((γ.1 (w694113 g r (.inr (.inl i))) (w694113 g r (.inr (.inr j))) : ℤ) : ℚ) = _ :=
        (congrFun (congrFun e _) _).trans (w786860 _ _ _ i j)
      have h3 : (((M : ℤ) • B).map (Int.cast : ℤ → ℚ))ᵀ * J (Fin g) ℚ * ((M : ℤ) • B).map Int.cast =
          (((M : ℤ) • B)ᵀ * J (Fin g) ℤ * ((M : ℤ) • B)).map (Int.castRingHom ℚ) := by
        rw [Matrix.map_mul, Matrix.map_mul]
        congr 2
        ext (i | i) (j | j) <;> simp [J, one_apply]
      replace h1 := h1.trans (congrArg (fun A : w599178 r ℚ => c i j - 2⁻¹ * A i j) h3)
      rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.map_apply, Matrix.smul_apply] at h1
      generalize (Bᵀ * J (Fin g) ℤ * ((M : ℤ) • B)) i j = w at h1
      have h4 : (M : ℚ) = 2 * k := by exact_mod_cast hk
      refine ⟨γ.1 (w694113 g r (.inr (.inl i))) (w694113 g r (.inr (.inr j))) + k * w, ?_⟩
      simp only [smul_eq_mul, eq_intCast, Int.cast_mul, Int.cast_natCast, Int.cast_add] at h1 ⊢
      rw [h1, h4]; ring
    have h5 := abs_le.1 (hx i j)
    simp only [Matrix.neg_apply, Matrix.map_apply, ha, ha', intCast_re, Rat.cast_intCast] at h5
    have w911673 : a' < a + 1 := by exact_mod_cast (by linarith [h5.2] : (a' : ℝ) < a + 1)
    have h7 : a < a' + 1 := by exact_mod_cast (by linarith [h5.1] : (a : ℝ) < a' + 1)
    simp only [v708981, w343542, Matrix.map_apply, ha, ha', Rat.cast_intCast, ofReal_intCast]
    rw [show a' = a by omega]
  rw [w643909] at w734129 w182631
  refine ⟨γ, (X.w400932 γ).2 ⟨h, fun S hS => ?_⟩, ?_⟩
  · obtain ⟨t, ht, e'⟩ := hn (v918804 S) hS.2
    exact ⟨t, ht, funext fun ⟨o, i⟩ => by rw [w734129 S hS t e', hq, one_mul]; rfl⟩
  · rw [← ((X.w894543 g r).1 T' hT').1, ← ((X.w894543 g r).1 _ (X.w893910 h hT)).1, p1, p2, ← w368920, ← hB,
      add_right_cancel (w182631.trans (add_comm _ _))]

theorem w729444 (hG : w767388 g M c₀ 𝒯) (T : w300491 (g + r)) (hT : T ∈ w982834 g r) (Δ : w300491 (g + r)) (s : ℂ) (hΔ : Δ.IsSymm)
    (hd : ∀ k, deriv (fun t : ℂ => co M (T + t • Δ) k) 0 = s * co M T k) : Δ = 0 := by
  have hF := X.hf g M hG.w441847.1 (dvd_trans ⟨2, rfl⟩ hG.w441847.2.1) (v918804 T) hT.2
  have hs : ∀ t : ℂ, (T + t • Δ).IsSymm := fun t => hT.1.add (hΔ.smul t)
  have t1 : ∀ t : ℂ, v918804 (T + t • Δ) = v918804 T + t • v918804 Δ := fun _ => rfl
  have t2 : ∀ t : ℂ, w476996 (T + t • Δ) = w476996 T + t • w476996 Δ := fun _ => rfl
  have w823203 : ∀ t : ℂ, (T + t • Δ).submatrix (Fin.natAdd g) (Fin.natAdd g) =
    T.submatrix (Fin.natAdd g) (Fin.natAdd g) + t • Δ.submatrix (Fin.natAdd g) (Fin.natAdd g) := fun _ => rfl
  have h0 : ∀ c, deriv (fun t : ℂ => w814753 M (v918804 T + t • v918804 Δ) c) 0 = s * w814753 M (v918804 T) c := fun c => by
    simpa only [w521492 (hs _), w521492 hT.1, t1] using hd (none, c)
  have h1 : v918804 Δ = 0 := hG.base.w729444 (v918804 T) hT.2 _ s (hΔ.submatrix _) h0
  obtain rfl : s = 0 := by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 ((X.a2 g M 𝒯 hG.w441847).2.2.2.1 (v918804 T) hT.2)
    have := h0 c
    simp only [h1, smul_zero, add_zero, deriv_const] at this
    exact (mul_eq_zero.1 this.symm).resolve_right hc
  have h2 : ∀ k, HasDerivAt (fun t : ℂ => co M (T + t • Δ) k) 0 0 := fun k => by
    have d0 : DifferentiableAt ℂ (fun (t : ℂ) i j => T i j + t * Δ i j) 0 := by fun_prop
    have d1 := DifferentiableAt.comp (g := fun T' : Fin (g + r) → Fin (g + r) → ℂ => v956908 (Matrix.of T') (w641847 k)) 0
      (by simpa only [zero_mul, add_zero] using (((X.w747348 g r).1 T hT).2.2.1 (w641847 k)).differentiableAt) d0
    have d2 : DifferentiableAt ℂ (fun t : ℂ => co M (T + t • Δ) k) 0 := by
      simp only [w526797]; exact d1
    have := d2.hasDerivAt
    rwa [hd, zero_mul] at this
  generalize hW : T.submatrix (Fin.natAdd g) (Fin.natAdd g) = W at w823203
  have h3 : ∀ (t : ℂ) o (c : w529675 g M), co M (T + t • Δ) (o, c) = w326395 (v918804 T) (fun i => ((c i : ℕ) : ℝ) / M)
      (w476996 T *ᵥ v054026 (w097175 o) + t • w476996 Δ *ᵥ v054026 (w097175 o)) *
        ex ((w914363 W o + t * w914363 (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) o) / 2) := fun t o c => by
    rw [w912148 (hs t), t1, t2, w823203, h1, smul_zero, add_zero, w857384, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec,
      dotProduct_add, dotProduct_smul]
    rfl
  have h4 : ∀ o, w476996 Δ *ᵥ v054026 (w097175 o) = 0 := fun o => by
    obtain ⟨η, hη⟩ := w765152 (τ := v918804 T) hT.2 (w476996 Δ *ᵥ v054026 (w097175 o))
    obtain ⟨y, hy⟩ := w765152 (τ := v918804 T) hT.2 (w476996 T *ᵥ v054026 (w097175 o))
    generalize w914363 (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) = q at h3
    let G : ℂ → ℂ := fun t => ex (-((v799816 y + t • v799816 η) ⬝ᵥ (w391663 (v918804 T) y + t • w391663 (v918804 T) η)) / 2 -
      (w914363 W o + t * q o) / 2)
    have w327731 : DifferentiableAt ℂ G 0 := by unfold G ex dotProduct; fun_prop
    have e : ∀ (t : ℝ) c, v892529 M (v918804 T) (y + t • η) c = G t * co M (T + (t : ℂ) • Δ) (o, c) := fun t c => by
      rw [h3, v892529, v255247 (τ := v918804 T) hT.2.1, w552907, w533623, w707734, w308133, ← hy, ← hη, mul_left_comm, ← w958366,
        sub_add_cancel, mul_comm]
    have := hF.2.2.1 y η (deriv G 0 / G 0) fun c => by
      have d := (w327731.hasDerivAt.mul (h2 (o, c))).comp_ofReal (z := 0)
      have e0 := e 0 c
      rw [zero_smul, add_zero, ofReal_zero] at e0
      simp only [e]
      rw [e0, ← mul_assoc, div_mul_cancel₀ _ (show G 0 ≠ 0 from w714227 _)]
      rw [mul_zero, add_zero] at d
      exact d
    rw [← hη, this, ← zero_smul ℝ (0 : w613553 g → ℝ), w308133, ofReal_zero, zero_smul]
  have h5 : ∀ o, w914363 (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) o = 0 := fun o => by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 (hF.1 (w340883 T *ᵥ w097175 o))
    rw [v892529, v255247 (τ := v918804 T) hT.2.1, w893089 hT] at hc
    have d := h2 (o, c)
    simp only [h3, h4, smul_zero, add_zero] at d
    generalize w914363 (Δ.submatrix (Fin.natAdd g) (Fin.natAdd g)) o = q at d ⊢
    have d1 := ((((((hasDerivAt_id (0 : ℂ)).mul_const q).const_add (w914363 W o)).div_const 2).const_mul
      (2 * Real.pi * I)).cexp).const_mul (w326395 (v918804 T) (fun i => ((c i : ℕ) : ℝ) / M) (w476996 T *ᵥ v054026 (w097175 o)))
    have d2 := (mul_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 (d1.unique d)).resolve_left
      (right_ne_zero_of_mul hc))).resolve_left (exp_ne_zero _))).resolve_left two_pi_I_ne_zero
    linear_combination 2 * d2
  have w911673 : ∀ i j, Δ (Fin.castAdd r i) (Fin.natAdd g j) = 0 := fun i j => by
    have := congrFun (h4 (v201174 j)) i
    rwa [w723787, mulVec_single_one] at this
  ext a b
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) b
  · exact congrFun (congrFun h1 i) j
  · exact w911673 i j
  · exact (hΔ.apply _ _).trans (w911673 j i)
  · rcases v969489 (hΔ.submatrix (Fin.natAdd g)) i j with h | ⟨o, h⟩
    · exact h.trans (h5 _)
    · rw [h5, h5, h5, sub_zero, sub_zero] at h
      exact (mul_eq_zero.1 h).resolve_left two_ne_zero

end v479324

end w228282.B
