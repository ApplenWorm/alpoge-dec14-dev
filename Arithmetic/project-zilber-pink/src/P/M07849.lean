import P.M20682
import P.M89270
import P.M11786
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680.R
open Matrix Complex w581521.L
open w810138 (w300491 v460876 w613553 w499241 w040329 w805591 w073643 toR v886128 w163463 w238469 w199037 w550940 w465531)
open w810138.w994896 (v708981)
open W (w134706 v413262 w409063 w093127 w039537 w739545 v699051 w921278)
open w964983 (v376252 w595371 v930430)
open w810138.w645496.T (w798397 w009280 w351777 up w343131)
variable {D : w063846} {g B : ℕ} {q : ℚ} {l : w427199 D.n ℚ} {r : Fin D.n → v460876 g ℚ} {τ : w295602 D.n ℝ → w300491 g} {x y v : w295602 D.n ℝ} {γ : w473129 D.n}
theorem w652871 (w293067 : w399838.w930260.w883958) (w398810 : w349292) (w456816 : w325972) : w705102 := fun n g q => by
  obtain ⟨c, w295977⟩ := w295977 w293067 w398810 n g q
  obtain ⟨c₁, w456816⟩ := w456816 n
  refine ⟨((2 * c₁ + 1 + 1) * c * 3 + 1 + 1 + 1 + 1) * ((n + (g + g) * (g + g) + 1) * ((g + g) * (g + g))),
    fun D l r τ B n1 s1 w456038 h l1 N w314287 => ?_⟩
  have fx : ∀ v, w093127 l *ᵥ v = v := fun v => by rw [l1, show w093127 1 = 1 from w261683, one_mulVec]
  have cm : ∀ γ, w277309 γ * l = l * w277309 γ := fun γ => by rw [l1, one_mul, mul_one]
  obtain ⟨y, hy, w512847, -⟩ := w456816 D B n1 s1 w456038 B l D.y₀ h.inv.1 h.inv.2.2.1 ⟨w964983.P.w350410, fx _⟩
  obtain ⟨m, V, R, z, w295977⟩ := w295977 D l r τ B n1 s1 w456038 h
  obtain ⟨⟨t, -, t2, -, w748634⟩, w295977⟩ := w295977 ((B + B + 2) ^ c₁)
  obtain ⟨P, -, hP, -⟩ := w295977 y hy w512847
  choose _ δ hδ using fun a : D.w499190 3 => w295977 _ (w047201 a.2 (cm _) hy) (w437244 a.2 w512847)
  obtain ⟨ζ, Z, w617143, w020316, w209388⟩ := h.w481399
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (w163463 '' Z)
  choose W w247127 w187560 using f1
  have hs := (Submodule.span ℝ (w163463 '' Z)).finrank_le
  have zc : ∀ k, ζ * w163463 (W k) = w163463 (W k) * ζ := fun k => (Commute.span_left (by
    rintro _ ⟨A', a', rfl⟩
    exact (w798397 _ _).symm.trans ((congrArg w163463 ((w020316 A' a').2.2.1 _ (w247127 k))).trans (w798397 _ _))) ζ w617143).eq
  rw [← f2, ← funext w187560] at w617143
  clear w187560 f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ (w163463 '' Z)) = s at hs W w247127 w617143 zc
  let d : D.w499190 3 → Option (Fin D.n ⊕ Fin s) → v460876 g ℤ := fun a o => o.elim (of fun i j => (δ a).1 i j % N)
    fun u => (δ a).1 * u.elim (fun i => w744206 R (a.1.1 *ᵥ P.1ᵀ i)) W * (δ a)⁻¹.1
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Subgroup (w473129 D.n), ∀ γ, γ ∈ Γ ↔ ∃ δ, (γ, δ) ∈ w682678 h N := ⟨(w682678 h N).map (MonoidHom.fst _ _), fun γ =>
    ⟨by rintro ⟨a, m, rfl⟩; exact ⟨a.2, m⟩, fun ⟨δ, m⟩ => ⟨_, m, rfl⟩⟩⟩
  have key : ∀ a b, d a = d b → a.1 * b.1⁻¹ ∈ Γ := fun a b e => by
    let φ : D.w499190 3 → v460876 g ℝ →ₗ[ℝ] v460876 g ℝ := fun a => LinearMap.mulRight ℝ (w163463 (δ a)⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (w163463 (δ a).1)
    have e1 : ∀ u : Fin D.n ⊕ Fin s, φ a (w163463 (u.elim (fun i => w744206 R (a.1.1 *ᵥ P.1ᵀ i)) W)) =
        φ b (w163463 (u.elim (fun i => w744206 R (b.1.1 *ᵥ P.1ᵀ i)) W)) := fun u => by
      have := congrArg w163463 (congrFun e (some u))
      simp only [d, Option.elim, w798397] at this
      exact this
    have e2 : φ a ζ = φ b ζ := LinearMap.eqOn_span (by rintro _ ⟨k, rfl⟩; exact e1 (.inr k)) w617143
    have w694113 : ∀ x, φ a (w258383 r (v089970 a x)) = φ b (w258383 r (v089970 b x)) := fun x => by
      obtain ⟨c, rfl⟩ := w535793 P x
      simp only [v089970, mulVec_sum, mulVec_smul, map_sum, map_smul, ← w454314]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (smul_right_injective _ (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne') ?_)
      simpa only [Sum.elim_inl, z.hR, map_smul] using e1 (.inl i)
    refine (hΓ _).2 ⟨(δ a)⁻¹ * δ b, mul_mem a.2 (inv_mem b.2), w343131.2 ?_, cm _, fun x hx => ?_⟩
    · rw [← w810138.w645496.T.v135646 (δ a), Submonoid.coe_mul, map_mul, map_mul, w343131.1 (show w810138.w217070 N (δ b).1 (δ a).1 from fun i j =>
        Int.ModEq.dvd (congrFun (congrFun (congrFun e none) i) j))]
    have f := w047201 a.2 (cm _) (w047201 (inv_mem b.2) (cm _) hx)
    have := w694113 (v089970 b.1⁻¹ x)
    rw [← w596803 b.1, mul_inv_cancel, v423653] at this
    rw [w939312 _ _ (v458770 h hx), ← (w550940 g).2.1 (w810138.w994896.w093076 w465531 (δ a) (v458770 h f)).1 (w810138.w994896.w093076 w465531 (δ b) (v458770 h hx)).1 (by
      rw [w810138.w645496.T.w982188 w465531 _ (v458770 h f), w810138.w645496.T.w982188 w465531 _ (v458770 h hx), (w209388 _ f).2, (w209388 _ hx).2]
      change φ a _ = φ b _
      rw [map_add, map_add, map_smul, map_smul, e2, w698773, w698773, this]), ← w939312 _ _ (v458770 h f), inv_mul_cancel, w835229, w596803]
  have q0 : (0 : ℝ) < q := by exact_mod_cast h.inv.2.2.2.2
  obtain ⟨w674330, w399631⟩ := v498322 (ι := Option (Fin D.n ⊕ Fin s) × w613553 g × w613553 g) _ _ (((B + (B + B + 2) ^ c₁ + 2) ^ c) ^ 3 + N)
    (fun a i => d a i.1 i.2.1 i.2.2) (fun a => by
    have f := w047201 a.2 (cm _) hy
    push_cast at t t2 w748634 hP hδ ⊢
    generalize ((B : ℝ) + (B + B + 2) ^ c₁ + 2) ^ c = T at t t2 w748634 hP hδ
    rintro ⟨_ | u, i, j⟩
    · exact le_add_of_nonneg_of_le (by positivity) (by
        exact_mod_cast (abs_of_nonneg (Int.emod_nonneg _ (by omega))).trans_le (Int.emod_lt_of_pos _ (by omega)).le)
    have k : ∀ A, w238469 (w163463 A) → v558972 (w040329 (τ (v089970 a y))) (w163463 A) ≤ T ^ 5 → |(((δ a).1 * A * (δ a)⁻¹.1) i j : ℝ)| ≤ T ^ 3 + N :=
      fun A s k => le_add_of_le_of_nonneg (w697016 t (by
        have := (hδ a).hA _ s i j
        rw [← w798397, ← w798397] at this
        exact this.trans ((mul_le_mul_of_nonneg_left k (by positivity)).trans_eq (by ring)))) N.cast_nonneg
    obtain i | i := u
    · obtain ⟨w747348, w583709⟩ := z.v558972 h f (fx (w283547 (a.1.1 *ᵥ P.1ᵀ i)))
      rw [show w770535 D (v089970 a y) (w283547 (a.1.1 *ᵥ P.1ᵀ i)) = w770535 D y (w283547 (P.1ᵀ i)) by rw [w454314]; exact w959198 a.2 y _] at w583709
      exact k _ w747348 (w583709.trans ((w023054 t (w748634.trans_eq (pow_one T).symm) (w023054 t (pow_le_pow_left₀ (Nat.cast_nonneg _) t2 2)
        ((hP i).trans_eq (pow_one T).symm) (w477217 hy.1 _)) (mul_nonneg (sq_nonneg _) (w477217 hy.1 _))).trans (w487574 t (by omega))))
    · have w747348 := w917554.2 (w020316 _ (w247127 i)).2.1
      refine k _ w747348 ((w415748 (v458770 h f) w747348 ?_).trans_le (le_trans (by exact_mod_cast (w020316 _ (w247127 i)).1)
        (le_trans (a := (B : ℝ)) (by linarith) (le_self_pow₀ (one_le_two.trans t) (by omega)))))
      rw [(w209388 _ f).2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (w020316 _ (w247127 i)).2.2.2 _ f.2, zc])
    fun a b e => key a b (funext fun o => Matrix.ext fun i j => congrFun e (o, i, j))
  replace w399631 := w399631.trans (v952775 B N c c₁ (m := (n + (g + g) * (g + g) + 1) * ((g + g) * (g + g))) (by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_sum, Fintype.card_fin] at hs
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    exact Nat.mul_le_mul_right _ (by omega)))
  generalize (B + N + 2) ^ _ = Y at w399631 ⊢
  exact ⟨Γ, ⟨fun γ m => ((hΓ γ).1 m).elim fun _ k => k.1, w674330, w399631⟩, fun γ m => ((hΓ γ).1 m).imp fun _ k =>
    ⟨k.2.1, fun y hy => k.2.2.2 y ⟨hy, fx y⟩⟩⟩
end w581521.w926680.R
