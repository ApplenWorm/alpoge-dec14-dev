module
public import P.M22348
public import P.M10906
public import P.M05162
public import P.M17621
public import P.M09482
public import P.M65651
public import P.M59044
public import P.M82860
public import P.M61436

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.w865716
open w357961 w357961.w080701 w903466 w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem w651903 (hR : w883580.Field.v690086.w327258 L) : ∃ c : ℕ, ∀ (w : w883580.Field.v690086.w178017 L) (sc sc' : w816080)
    (g : w566519) (p₀ : v921748 L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : w865716 (w.v072991 1) w.w809109)
    (C : v887503 g sc'.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc'.T))) (G₀ e₀ ε₀ : ℝ),
    G.w077896 w c sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ →
    sc'.T = sc.T ^ 20 → sc.T ^ 8 ≤ (G.N : ℝ) → (G.N : ℝ) ≤ 2 * sc.T ^ 8 → sc.T ^ 20 ≤ g.β →
    sc'.e ≤ (sc'.T ^ 2)⁻¹ → 0 < G.n →
    (Fintype.card w.D : ℝ) * Real.log (G.M 0 : ℝ) ≤ sc.T →
    ∀ (w611616 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.w223076 sc'.ω τ' (G.w990750 k) sc'.n (C.S r τ').w321324 G₀ G₀ e₀ sc'.τ ε₀)
      (w473444 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.w223076 sc'.ω τ' (G.M k) sc'.n (C.S r τ').w321324 G₀ G₀ e₀ sc'.τ ε₀),
    (∀ r k τ' (X : w131897 → w778835 w.D (G.w990750 k)), w369767 X → w225675 ((w611616 r k τ').Y X) ≤ 2 * √sc.T) →
    ∀ (N₀ : ℕ) [NeZero N₀], Nat.Coprime N₀ (G.q₀ : ℕ) → (Fintype.card w.D : ℝ) * Real.log (N₀ : ℝ) ≤ sc.T →
    (∃ A : ℝ, 0 ≤ A ∧ (Ideal.absNorm (Ideal.span {G.v641011, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card w.D ∧
      (G.N : ℝ) * w.w809109 ^ 2 * A * N₀ * sc.T ^ 40 ≤ G.M 0) →
    ∀ κ : ℝ, 0 ≤ κ → 16 * (G.n : ℝ) * (Fintype.card w.D : ℝ) * κ * sc.T ≤ 1 →
    (∀ k, 0 < k → k < G.n → ∀ τ' : L ≃ₐ[ℚ] L,
      -κ ≤ w530770 (w851296 w.W fun o => w909024 (w.v072991 1) N₀ (G.w641148 0 o))
        ((w473444 (G.n - k) k τ').Y fun o => w909024 (w.v072991 1) (G.M k) (G.w641148 k o))) →
    w530770 (w851296 w.W fun o => w909024 (w.v072991 1) N₀ (G.w641148 0 o))
             (w381257 Finset.univ fun τ' => (w473444 G.n 0 τ').Y fun o => w909024 (w.v072991 1) (G.M 0) (G.w641148 0 o)) ≤
      1 / (2 * sc.T) := by
  obtain ⟨c₁, w619423⟩ := w847816 hR
  obtain ⟨c₂, w800729⟩ := w272660 hR
  refine ⟨max (max c₁ c₂) 4, ?_⟩
  intro w sc sc' g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF hT' hN1 hN2 hβ w681963 w143865 w646646 w611616 w473444 w513829 N₀ _ hN₀ w581285 hA κ hκ w544534 hpos
  obtain ⟨A, w671926, w176468, w571516⟩ := hA
  have hF₁ : G.w077896 w c₁ sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ := hF.v374659 (by omega)
  have hF₂ : G.w077896 w c₂ sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ := hF.v374659 (by omega)
  have w893911 : G.w077896 w 4 sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ := hF.v374659 (by omega)
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w912261 : (100 : ℝ) ≤ sc'.T := sc'.w487912
  have w814361 : 0 ≤ g.β := le_trans (by positivity) hβ
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  have w110546 : (1 : ℝ) ≤ d := by
    rw [hd, w.v462080]
    exact_mod_cast Module.finrank_pos
  have w951789 : d ≤ w.w809109 := w.w284840
  have w881279 : w.w809109 ^ 10 ≤ sc'.T := hF.w654594.2.2.2
  have w336675 : (1 : ℝ) ≤ w.w809109 := le_trans w110546 w951789
  have w251034 : w.w809109 ≤ sc.T ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_
    rw [← pow_mul, show 2 * 10 = 20 by norm_num, ← hT']
    exact w881279
  have w940033 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = d := by
    rw [hd, w.v462080]
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast IsGalois.card_aut_eq_finrank ℚ L
  have w265392 : sc'.T ^ 4 ≤ (G.u : ℝ) := w893911.w990192
  have w075072 : (0 : ℝ) < G.u := lt_of_lt_of_le (by positivity) w265392
  have w741875 : (G.n : ℝ) ≤ sc'.T := by
    have := hF.card_le
    nlinarith
  have w247376 : (G.n : ℝ) / G.u ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ w075072]
    have w560937 : (sc.T ^ 40)⁻¹ * sc'.T ^ 4 = sc'.T ^ 2 := by
      rw [hT']; field_simp
    have h2 : sc'.T ≤ sc'.T ^ 2 := by nlinarith
    calc (G.n : ℝ) ≤ sc'.T ^ 2 := le_trans w741875 h2
      _ = (sc.T ^ 40)⁻¹ * sc'.T ^ 4 := w560937.symm
      _ ≤ (sc.T ^ 40)⁻¹ * G.u := mul_le_mul_of_nonneg_left w265392 (by positivity)
  have w794724 : (0 : ℝ) < (G.M 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (G.M 0))
  have w372572 : (G.N : ℝ) * w.w809109 ^ 2 * A * N₀ / G.M 0 ≤ (sc.T ^ 40)⁻¹ := by
    rw [div_le_iff₀ w794724, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact w571516
  set w000307 : ℝ := (G.n : ℝ) / G.u + G.N * w.w809109 ^ 2 * A * N₀ / G.M 0 with w242877
  have w146006 : 0 ≤ w000307 := by positivity
  have w658686 : w000307 ≤ 2 * (sc.T ^ 40)⁻¹ := by linarith
  have w462345 : 2 * (sc.T ^ 40)⁻¹ ≤ 1 / 2 := by
    have : (4 : ℝ) ≤ sc.T ^ 40 := le_trans (by norm_num) (le_trans w879478 (le_self_pow₀ w857782 (by norm_num)))
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    nlinarith
  have hu : w000307 ≤ 1 / 2 := le_trans w658686 w462345
  obtain ⟨gc, w459300, w783857, w388665, w776505⟩ := G.w235487 hN₀ w671926 w176468
  have hB := w619423 w sc' g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF₁ w611616 w473444
  have hsplit := w984036 w G C hF w143865 w473444
  have hB' : dist ((w.v485645 p₀).v885041 (g.β.toNNReal • (G.w984260 w (fun r τ' => (C.S r τ').w321324) w473444 ⊞₂
        G.w649167 w (fun r τ' => (C.S r τ').w321324) w473444)))
      ((w.v485645 p₀).v885041 (g.β.toNNReal • G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616)) ≤
      G.n * g.β / sc'.T + 20 * sc'.e * g.β := by
    have h1 : dist ((w.v485645 p₀).v885041 (g.β.toNNReal • (G.w984260 w (fun r τ' => (C.S r τ').w321324) w473444 ⊞₂
        G.w649167 w (fun r τ' => (C.S r τ').w321324) w473444)))
        ((w.v485645 p₀).v885041 (g.β.toNNReal • G.w148614 w (fun r τ' => (C.S r τ').w321324) w473444)) ≤ g.β * (20 * sc'.e) := by
      refine (((w.v485645 p₀).w453492 _ _).1.trans (w560912.w473092 (w.v485645 p₀).w136977 _ _)).trans ?_
      rw [w903466.v039638, Real.coe_toNNReal _ w814361, dist_comm]
      exact mul_le_mul_of_nonneg_left hsplit w814361
    have h2 := dist_triangle ((w.v485645 p₀).v885041 (g.β.toNNReal • (G.w984260 w (fun r τ' => (C.S r τ').w321324) w473444 ⊞₂
        G.w649167 w (fun r τ' => (C.S r τ').w321324) w473444)))
      ((w.v485645 p₀).v885041 (g.β.toNNReal • G.w148614 w (fun r τ' => (C.S r τ').w321324) w473444))
      ((w.v485645 p₀).v885041 (g.β.toNNReal • G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616))
    linarith
  have hS : ∀ j < G.N, dist ((w.v485645 p₀).v885041 (g.β.toNNReal • (gc j • G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616)))
      ((w.v485645 p₀).v885041 (g.β.toNNReal • G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616)) ≤
      2 * G.n * g.β / sc'.T + 20 * G.n * sc'.e * g.β := fun j hj =>
    w800729 w sc' g p₀ τ₀ τ₁ (G.w526444 j hj) C G₀ e₀ ε₀ (hF₂.w526444 j hj) w611616 (gc j) (fun k hk => (w783857 j hj).1 k hk)
  have hTT' : sc.T + 1 ≤ sc'.T := by
    rw [hT']
    have h2 : sc.T ^ 2 ≤ sc.T ^ 20 := pow_le_pow_right₀ w857782 (by norm_num)
    nlinarith
  have w236722 : d * Real.log (N₀ : ℝ) + Real.log 2 ≤ sc'.T := by
    have : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    linarith
  have hcop := w014695 w sc' g p₀ G C w611616 w473444 w143865 N₀ gc w459300 w776505 (fun j hj => w388665.1.comp fun x => x ⟨j, hj⟩)
    hκ hB' hS hpos w236722 hu
  have hvol := ((w.v485645 p₀).w453492
    (g.β.toNNReal • G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616) 0).2.1
  have w549995 : Real.log (Fintype.card (w778835 w.D N₀) : ℝ) ≤ sc.T := by
    show Real.log (Fintype.card (w.D → ZMod N₀) : ℝ) ≤ sc.T
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    exact w581285
  have hε : (0 : ℝ) < (sc.T ^ 3)⁻¹ := by positivity
  have w316566 : (sc.T ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ w857782)
  have hsum := w883580.Field.v690086.w153340 w p₀ _ hvol (fun (j : Fin G.N) => w459300 j) w388665 w404670.le w549995 hε w316566 (fun j => hcop j j.2)
  have hX : w225675 (G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616) ≤ (G.n * d) * (2 * √sc.T) := by
    unfold w865716.w612997
    have h0 := w883580.w778023 (X := w.W.M.F) (Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)))
    calc w225675 (w381257 (Finset.range G.n ×ˢ Finset.univ) fun w212697 => (w611616 (G.n - w212697.1) w212697.1 w212697.2).Y (G.X w212697.1))
        = dist (w381257 (Finset.range G.n ×ˢ Finset.univ) fun w212697 => (w611616 (G.n - w212697.1) w212697.1 w212697.2).Y (G.X w212697.1))
            (w381257 (Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L))) fun _ => (0 : w.W.M.F)) := by
          rw [h0]; rfl
      _ ≤ ∑ w212697 ∈ Finset.range G.n ×ˢ Finset.univ, dist ((w611616 (G.n - w212697.1) w212697.1 w212697.2).Y (G.X w212697.1)) 0 :=
          w121177 _ _ _
      _ ≤ ∑ w510558 ∈ Finset.range G.n ×ˢ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 2 * √sc.T :=
          Finset.sum_le_sum fun w212697 w648381 => w513829 _ _ _ _
            (G.w796384 (Finset.mem_range.1 (Finset.mem_product.1 w648381).1))
      _ = (G.n * d) * (2 * √sc.T) := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_univ, nsmul_eq_mul]
          push_cast
          rw [w940033]
  have hD : dist ((w.v485645 p₀).v885041 (g.β.toNNReal • G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616)) v887503.o ≤
      g.β * w225675 (G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616) := by
    rw [(w.v485645 p₀).w128974]
    calc w225675 (g.β.toNNReal • G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616).w219048
        ≤ w225675 (g.β.toNNReal • G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616) :=
          w560912.w257955 (w.v485645 p₀).w136977 _
      _ = g.β * w225675 (G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616) := by
          rw [w903466.w889675, Real.coe_toNNReal _ w814361]
  have key : ∀ a b : ℕ, a + 1 ≤ b → 2 * (sc.T ^ b)⁻¹ ≤ (sc.T ^ a)⁻¹ := by
    intro a b hab
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    calc 2 * sc.T ^ a ≤ sc.T * sc.T ^ a := by nlinarith [pow_pos w404670 a]
      _ = sc.T ^ (a + 1) := by ring
      _ ≤ sc.T ^ b := pow_le_pow_right₀ w857782 hab
  have w960813 : w176568 w000307 sc'.T ≤ 3 * (sc.T ^ 3)⁻¹ := by
    have hx : w000307 ≤ ((sc.T ^ 3)⁻¹) ^ 4 := by
      rw [inv_pow, ← pow_mul]; exact le_trans w658686 (key _ _ (by norm_num))
    have w254762 : w000307 * sc'.T ≤ ((sc.T ^ 3)⁻¹) ^ 2 := by
      rw [inv_pow, ← pow_mul]
      have h1 : 2 * (sc.T ^ 40)⁻¹ * sc'.T = 2 * (sc.T ^ 20)⁻¹ := by
        rw [hT']; field_simp; try ring
      calc w000307 * sc'.T ≤ 2 * (sc.T ^ 40)⁻¹ * sc'.T := mul_le_mul_of_nonneg_right w658686 (by linarith)
        _ = 2 * (sc.T ^ 20)⁻¹ := h1
        _ ≤ (sc.T ^ (3 * 2))⁻¹ := key _ _ (by norm_num)
    have h2 := w273069.w482231 w146006 hε.le hu hx w254762
    linarith
  have hF0 : 0 ≤ w176568 w000307 sc'.T := Real.sqrt_nonneg _
  have w772210 : (4 : ℝ) ≤ Real.log 100 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h := Real.exp_one_lt_d9
    have h0 := (Real.exp_pos 1).le
    calc Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.7182818286 ^ 4 := by gcongr
      _ ≤ 100 := by norm_num
  have w225177 : 12 ≤ Real.log (G.u : ℝ) := by
    have h1 := Real.log_le_log (by positivity) w265392
    have h3 : Real.log (sc'.T ^ 4) = 4 * Real.log sc'.T := by rw [Real.log_pow]; norm_num
    have h2 := Real.log_le_log (by norm_num) w912261
    linarith
  have w344452 : ((G.u : ℕ) : ℝ) ^ (2 * G.n) ≤ (G.M 0 : ℝ) := by
    have hB1 : (1 : ℝ) ≤ (G.B₀ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    simp only [w865716.M, w865716.u, Nat.sub_zero]
    push_cast
    rw [← pow_mul, show G.e * (2 * G.n) = 2 * G.e * G.n by ring]
    nlinarith [pow_pos (show (0 : ℝ) < ((G.q₀ : ℕ) : ℝ) by exact_mod_cast G.q₀.2.pos) (2 * G.e * G.n)]
  have w260099 : 2 * (G.n : ℝ) * Real.log (G.u : ℝ) ≤ Real.log (G.M 0 : ℝ) := by
    have h := Real.log_le_log (by positivity) w344452
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h
    linarith
  have w579870 : (0 : ℝ) ≤ d := by linarith
  have w160907 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
  have w459353 : 24 * ((G.n : ℝ) * d) ≤ sc.T := by
    have e1 : 0 ≤ (G.n : ℝ) * d * (2 * Real.log (G.u : ℝ) - 24) := mul_nonneg (mul_nonneg w160907 w579870) (by linarith)
    have e2 := mul_le_mul_of_nonneg_left w260099 w579870
    have w033666 : (G.n : ℝ) * d * (2 * Real.log (G.u : ℝ) - 24) = d * (2 * (G.n : ℝ) * Real.log (G.u : ℝ)) -
      24 * ((G.n : ℝ) * d) := by ring
    linarith
  have hnm : (G.n : ℝ) ≤ G.n * d := le_mul_of_one_le_right w160907 w110546
  have w916175 : 16 * ((G.n : ℝ) * d) * κ * sc.T ≤ 1 := by
    have e : 16 * ((G.n : ℝ) * d) * κ * sc.T = 16 * G.n * d * κ * sc.T := by ring
    rw [e]; exact w544534
  have w966046 : 0 ≤ w225675 (G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616) := dist_nonneg
  exact w225252.w597785 (T := sc.T) (T' := sc'.T) (N := (G.N : ℝ)) (β := g.β)
    (n := (G.n : ℝ)) (m := (G.n : ℝ) * d) (κ := κ) (F := w176568 w000307 sc'.T)
    (X := w225675 (G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616))
    (D := dist ((w.v485645 p₀).v885041 (g.β.toNNReal • G.w612997 w (fun r τ' => (C.S r τ').w321324) w611616)) v887503.o)
    (w399668 := G.n * g.β / sc'.T + 20 * sc'.e * g.β) (w317754 := 2 * G.n * g.β / sc'.T + 20 * G.n * sc'.e * g.β)
    (e' := sc'.e) (c := w.w809109) w879478 hT' hN1 hN2 hβ w681963 w160907 hnm w459353 hκ w916175 hF0 w960813 w966046 hX
    dist_nonneg hD le_rfl le_rfl (by linarith) w251034 hsum

end w883580.Field.w865716
