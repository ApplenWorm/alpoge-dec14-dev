import P.M82975
import P.M74939
set_option autoImplicit false

open w341306.w561525 MvPolynomial in
theorem w341306.w337675 : w341306.w629461 → w341306.w711768 → w341306.w625984 → w341306.w001925 := by
  intro el w582664 w281353 n d r d2
  obtain ⟨e⟩ := el n d
  obtain ⟨c₁, h₁⟩ := w317477 fun l => w222038 (Fin n) (e.φ l)
  obtain ⟨c₂, h₂⟩ := w317477 fun p : Fin e.s × Fin n × Fin n => w265926 (e.G p.1 p.2.1 p.2.2)
  obtain ⟨c, c0, l₁, l₂⟩ : ∃ c, 1 ≤ c ∧ c₁ ≤ c ∧ c₂ ≤ c := ⟨c₁ + c₂ + 1, by omega, by omega, by omega⟩
  refine ⟨(n + 1) * c ^ (r + 1) + ((w276638 n d).card * d + 1) * c * (r + 1), fun L _ _ F H hr H1 hom w942729 sz => ?_⟩
  obtain ⟨b, w277002, w747348, w583709⟩ := den (by omega) hom fun α => (sz α).1
  obtain ⟨M, hM⟩ : ∃ M, M = H ^ ((w276638 n d).card * d + 1) := ⟨_, rfl⟩
  have w064955 : 1 ≤ M := hM ▸ one_le_pow₀ H1
  have w701186 : M ≤ c * M ^ c := by simpa using mono w064955 c0 c0
  have w971503 := w064955.trans w701186
  have w039685 : (c * M ^ c) ^ (r + 1) ≤ (n + 1) * (c * M ^ c) ^ (r + 1) := le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left n.cast_nonneg)
  have T := mono H1 (Nat.le_add_right ((n + 1) * c ^ (r + 1)) (((w276638 n d).card * d + 1) * c * (r + 1))) (Nat.le_add_left _ _)
  rw [pow_mul H, pow_mul H, ← hM, Nat.cast_mul, Nat.cast_succ n, Nat.cast_pow, mul_assoc, ← mul_pow] at T
  have u0 : (b : L) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 w277002.ne')
  have co : ∀ (ι : L →+* ℂ) α, ‖(map ι (C ((b : L) ^ d) * F)).coeff α‖ ≤ M := fun ι α => by
    rw [coeff_map, coeff_C_mul, map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast, hM, pow_succ, pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ b.cast_nonneg w747348 d) ((sz α).2 ι) (norm_nonneg _) (by positivity)
  have w710186 : w209013 (C ((b : L) ^ d) * F) := fun k _ φ x a g => by
    have z := (_root_.map_ne_zero φ).2 u0
    simp only [pderiv_C_mul, eval₂_mul, eval₂_C, mul_eq_zero, z, false_or] at a g
    exact w942729 k φ x a g
  have it : ∀ α, IsIntegral ℤ ((C ((b : L) ^ d) * F).coeff α) := fun α => by rw [coeff_C_mul]; exact w583709 α
  have hom' := hom.C_mul ((b : L) ^ d)
  refine ⟨b, ?_⟩
  generalize C ((b : L) ^ d) * F = F' at co w710186 it hom' ⊢
  obtain ⟨l, w579066⟩ := e.ne L F' (Nat.cast_ne_zero.2 (by omega)) hom' w710186
  have w554971 : ∀ ψ, IsIntegral ℤ (val F' ψ) := fun ψ =>
    show eval₂ (Int.castRingHom L) (fun α => F'.coeff α) ψ ∈ integralClosure ℤ L from eval₂_mem (fun _ _ => intCast_mem _ _) it
  have w951490 := fun ι : L →+* ℂ => ((w582664 n L F').2.2.2.2.2.1 ℂ ι).2.2.2.1
  have w821038 : ∀ ι : L →+* ℂ, ‖ι (val F' (e.φ l))‖ ≤ c * M ^ c := fun ι => by
    rw [← w951490 ι]
    exact (h₁ l).le l₁ _ 0 M w064955 (co ι) (by simp)
  obtain ⟨D, w109557, ⟨z, w174531, hz⟩, hD⟩ := w225675 hr (w554971 _) w579066 w971503 w821038
  refine ⟨D, w277002, w109557, ?_, it, fun O x w726451 ⟨i, hi⟩ => ?_, fun ι => ⟨fun α => (co ι α).trans (w701186.trans ((le_self_pow₀ w971503 r.succ_ne_zero).trans (w039685.trans T))),
    w466165 (fun j => (hom'.map ι).pderiv) (by omega) (by positivity) fun x i x1 w596062 => ?_⟩⟩
  · obtain ⟨ι⟩ : Nonempty (L →+* ℂ) := inferInstance
    refine (hD ι).trans (le_trans ?_ (w039685.trans T))
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (w821038 ι) (by positivity)
  · have io : ∀ y : L, IsIntegral ℤ y → y ∈ O := fun y h => (w281353.1 L 1 y one_pos).2 ⟨0, by rwa [pow_zero, one_mul]⟩ O (by rw [Nat.cast_one, map_one])
    have q := congrArg (fun P => O.valuation (eval x P)) (e.cert L F' hom' l i)
    simp only [map_mul, map_pow, eval_C, eval_X, hi, one_pow, mul_one, map_sum] at q
    by_contra g
    have s := O.valuation.map_sum_lt (s := Finset.univ) (f := fun j => eval x (map (val F') (e.G l i j)) * eval x (pderiv j F'))
      ((_root_.map_ne_zero O.valuation).2 (Nat.cast_ne_zero.2 w109557.ne' : (D : L) ≠ 0)) fun j _ => by
        rw [map_mul]
        exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (eval_mem (fun a _ => by rw [coeff_map]; exact io _ (w554971 _)) w726451))).trans_lt
          (not_le.1 fun a => g ⟨j, a⟩)
    rw [← q, hz, map_mul] at s
    exact s.not_ge (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (io z w174531)))
  · have q := congrArg (eval x) (e.cert ℂ (map ι F') (hom'.map ι) l i)
    simp only [map_mul, map_pow, eval_C, eval_X, w596062, one_pow, mul_one, map_sum, w951490] at q
    have s : ‖ι (val F' (e.φ l))‖ ≤ ∑ _j : Fin n, c * M ^ c * ‖fun j => eval x (pderiv j (map ι F'))‖ := by
      rw [q]
      refine norm_sum_le_of_le _ fun j _ => (norm_mul_le _ _).trans (mul_le_mul ((h₂ (l, i, j)).le l₂ _ x M w064955 (co ι) x1) ?_ (norm_nonneg _) (by positivity))
      exact norm_le_pi_norm (fun j => eval x (pderiv j (map ι F'))) j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
    refine le_trans ?_ (mul_le_mul_of_nonneg_right T (norm_nonneg _))
    refine (((Nat.one_le_cast (α := ℝ)).2 w109557).trans (hD ι)).trans ((mul_le_mul_of_nonneg_right s (by positivity)).trans ?_)
    have t0 := mul_nonneg (pow_nonneg (zero_le_one.trans w971503) (r + 1)) (norm_nonneg fun j => eval x (pderiv j (map ι F')))
    generalize (c : ℝ) * M ^ c = B at t0 ⊢
    rw [pow_succ] at t0 ⊢
    linarith
