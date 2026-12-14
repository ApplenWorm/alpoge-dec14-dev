import P.M54520
import P.M11919
import P.M38581

namespace w595962

open Matrix NumberField Module w814108 w217432 w357067 w357067.w664428 w892023

variable {M β : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem w301603 (h : w528229 M C) (level : ∀ g, w586307 g ∣ M g) (b : ℕ) :
    w411605 fun _ => b := w222939 h level b

theorem w015338 {f : ℕ × ℕ → ℕ} {k : ℕ → ℕ} (hf : Computable f) (hk : Computable k) :
    ∃ m : ℕ → ℕ, Computable m ∧ ∀ n, ∀ g ≤ k n, f (n, g) ≤ m n :=
  ⟨fun n => ((List.range (k n + 1)).map fun g => f (n, g)).sum, by fun_prop, fun n _ => w312143 fun g => f (n, g)⟩

theorem w090409 (h : w313156.w547078) : w411605 id := by
  obtain ⟨M, C, hM, hC, h, level⟩ := w028967 h
  obtain ⟨S, hS, s⟩ := v343273
  have w764776 : Computable fun n => 32 * n := by fun_prop
  obtain ⟨m, cm, hm⟩ := w015338 (hM.comp .snd) w764776
  have w130284 := w571240
  have cp : Computable w401342 := by
    unfold w401342
    fun_prop
  obtain ⟨D, w930378, hD⟩ : ∃ D : ℕ → ℕ, Computable D ∧ ∀ n, w032286 (w401342 n + m n) = D n :=
    ⟨_, Computable.comp (f := w032286) (by unfold w032286; fun_prop) (w217432.w686899.add cp cm), fun _ => rfl⟩
  obtain ⟨c, cc, hc⟩ := w015338 (f := fun x => ((List.range (D x.1 + 1)).map (C x.2)).sum)
    (w217432.w686899.w980339 (w217432.w686899.map (by fun_prop) (hC.comp (Computable.snd.comp .fst) .snd))) w764776
  replace hc (n g) (l : g ≤ 32 * n) (d) (l' : d ≤ D n) : C g d ≤ c n := (w312143 _ l').trans (hc n g l)
  obtain ⟨e, ce, he⟩ := w015338
    (f := fun x => M x.2 ^ x.2 * M x.2 ^ x.2 * (M x.2 ^ x.2 * M x.2 ^ x.2)) (by fun_prop) w764776
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((w227343 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, w217432.w686899.w980339 (w217432.w686899.map w935250 (w217432.w686899.v563674 .snd)), fun _ => rfl⟩
  obtain ⟨Y, hY, y⟩ : ∃ Y : ℕ → ℕ, Computable Y ∧ ∀ n, Y n =
      w352827 (D n) * (w871670 n n * (w871670 n n).factorial + w871670 n n + 1) := by
    obtain ⟨P, w593578, p⟩ : ∃ P : ℕ → ℕ, Computable P ∧ ∀ n, w871670 n n = P n := by
      unfold w871670
      generalize w352827 = τ, w401342 = d at w130284 cp ⊢
      exact ⟨fun n => d n + n + 3 ^ (τ (d n) * (n * n.factorial + n + 1)), by fun_prop, fun _ => rfl⟩
    simp only [p]
    generalize w352827 = τ at w130284 ⊢
    exact ⟨fun n => τ (D n) * (P n * (P n).factorial + P n + 1), by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => S ((W (3 ^ (c n * (1 + Y n) + D n)) + 1) ^ e n + 16 * n) + 3 ^ (c n * (1 + Y n) + D n),
    by fun_prop, fun n K _ A σ U t u hb (hA : _ ≤ n) hK good x => ?_⟩
  specialize hm n
  specialize hD n
  specialize hc n
  specialize he n
  specialize y n
  beta_reduce
  generalize m n = m, D n = D, c n = c, e n = e, Y n = Y at hm hD hc he y ⊢
  have g₁ : 8 * w807688.dim A ≤ 32 * n := by omega
  have g₄ : 8 * w807688.dim A * 4 ≤ 32 * n := by omega
  obtain ⟨Ω, factor, own, k⟩ := w821443 n n K A σ U t u hb hA hK good x
  obtain ⟨j, w443008, pr⟩ := w974556 factor.1
  refine ⟨Ω, j, factor, ?_, w443008, ?_⟩
  · obtain ⟨M₀, w376869, θ⟩ := h (8 * w807688.dim A)
    obtain ⟨L, _, z, rfl, deg, w739387⟩ := own _ (w401342 n + m) M₀ w376869
      (le_add_right (le_add_left (by omega))) (le_add_left (hm _ g₁))
    rw [hD] at deg w739387
    have le : n ≤ w871670 n n := le_add_right le_add_self
    exact (z.w344674 M₀ w376869 (le_add_left deg) (θ.w019347 z (hc _ g₁ _ deg)
      (w739387.trans (Nat.cast_le.2 (by rw [y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, w376869, θ⟩ := h (8 * w807688.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (w611892 (b := w401342 n + m) M₀ w376869 le_self_add
    (le_add_left (hm _ g₄)))
  refine (s _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr (w443008.v440608.w211260
    (H := 3 ^ (c * (1 + Y) + D)) M₀ w376869 (level _) (le_add_right ?_) fun V ⟨hV, N, hN, w502884⟩ => ?_)).mono le_self_add
  · rw [w015496, ← w]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (he _ g₄))
  obtain ⟨L, _, z, rfl, deg, w739387⟩ := p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [w502884, ← w370119, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg w739387
  rw [← y] at w739387
  exact ⟨L, ‹_›, z, rfl, (le_add_left deg).trans (Nat.lt_pow_self (by decide)).le,
    w741426 (θ.w019347 z (hc _ g₄ _ deg) w739387)⟩

theorem w970397 (hβ : Computable β) (f : w207923) (q : w430110) (s : w411605 β) :
    w873559 β := by
  obtain ⟨F, hF, f⟩ := f
  obtain ⟨Q, hQ, q⟩ := q
  obtain ⟨S, hS, s⟩ := s
  have := w020505
  have hH : Computable fun x : ℕ × ℕ => Q (w422190 (β x.1 + 8 + x.2.factorial) + S x.1 +
      (9 * β x.1 + (F (S x.1 + 16 * β x.1 + x.2)).factorial)) := by
    generalize w422190 = p at this ⊢
    fun_prop
  refine ⟨fun n k => Q (w422190 (β n + 8 + k.factorial) + S n + (9 * β n + (F (S n + 16 * β n + k)).factorial)),
    hH, fun n k K _ A σ U t u hb hA hK good x Ω ⟨w976298, N, hN, ker, exp⟩ => ?_⟩
  obtain ⟨W, j, factor, low, w443008, span⟩ := s n K A σ U t u hb hA hK good x
  have inside := f _ _ (S n + 16 * β n + k) _ W j Ω (by omega) factor w443008 (span.mono (by omega))
    ⟨w976298, N, hN, ker, fun v w573381 => by
      obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left k (S n + 16 * β n))
      rw [ha, mul_nsmul]
      exact nsmul_mem (exp v w573381) a⟩
  have k₀ := k.factorial_ne_zero
  obtain ⟨T, out, -⟩ := w455671 K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := w235966 (A := w321856 A) (g := w807688.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ w976298 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := w360514 (n := β n + 8 + k.factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.v482476 k₀ r)
    (by omega) k₀ le_add_self fun _ => B.w384715 k₀ r
  exact eq ▸ q _ _ _ _ L z W (le_add_left (by omega)) (Nat.factorial_ne_zero _)
    (le_add_right (le_add_right (le_add_right deg))) factor.1 (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside)

end w595962
