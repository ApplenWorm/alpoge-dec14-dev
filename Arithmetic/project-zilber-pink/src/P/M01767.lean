import P.M94286

set_option autoImplicit false
noncomputable section
namespace w399838.B.w105176
open Matrix w581521 w581521.L w581521.w926680 w581521.w926680.R
open w810138 (w300491 v460876 w613553 w499241 w040329 w814766 w163463 w238469 w550940 w465531)
open w299695 (E Le)
open W (w409063 w093127)
open w810138.w645496.T (w798397 w009280 w343131)

theorem w001567 (w886459 : w810138.w239677) (w407511 : w810138.w421812) : w660895 := fun D g r τ B q N R Λ ⟨b, w942729, y, hy, yR⟩ h w293067 w011638 w459012 w735801 w314287 w105562 w659821 hΛ => by
  have fx : ∀ v, w093127 (1 : w427199 D.n ℚ) *ᵥ v = v := fun v => by rw [show w093127 1 = 1 from w261683, one_mulVec]
  have w109143 : ∀ a : D.w499190 1, w323984 D.L D.y₀ a.1 := fun a => (((w229411 D 1).1 _).1 a.2).1
  have w273546 : ∀ (a : D.w499190 1) x, x ∈ D.X → v089970 a.1 x ∈ w409063 D (w093127 1) := fun a x m => ⟨(w109143 a).2.le ⟨x, m, rfl⟩, fx _⟩
  obtain ⟨m, V, S, z, hm⟩ := w084346 h
  choose δ hδ using fun a : D.w499190 1 => w375114 w886459 w407511 b w293067 w011638 _ (v458770 h (w273546 a y hy))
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
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_sum, Fintype.card_fin] at hs
  have hP := v791575 w942729 yR
  generalize (1 : w473129 D.n) = P at hP
  have m0 := Nat.cast_ne_zero (R := ℝ).2 z.m0.ne'
  let A : D.w499190 1 → Fin D.n ⊕ Fin s → v460876 g ℤ := fun a u => u.elim (fun i => w744206 S (a.1.1 *ᵥ P.1ᵀ i)) W
  let d : D.w499190 1 → Option (Fin D.n ⊕ Fin s) → v460876 g ℤ := fun a o => o.elim (of fun i j => (δ a).1 i j % N)
    fun u => (δ a).1 * A a u * (δ a)⁻¹.1
  have key : ∀ a b, d a = d b → (∀ i j, a.1.1 i j % 3 = b.1.1 i j % 3) → a.1 * b.1⁻¹ ∈ Λ := fun a b e e' => by
    let φ : D.w499190 1 → v460876 g ℝ →ₗ[ℝ] v460876 g ℝ := fun a => LinearMap.mulRight ℝ (w163463 (δ a)⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (w163463 (δ a).1)
    have e1 : ∀ u : Fin D.n ⊕ Fin s, φ a (w163463 (A a u)) = φ b (w163463 (A b u)) := fun u => by
      have := congrArg w163463 (congrFun e (some u))
      simp only [d, Option.elim, w798397] at this
      exact this
    have e2 : φ a ζ = φ b ζ := LinearMap.eqOn_span (by rintro _ ⟨k, rfl⟩; exact e1 (.inr k)) w617143
    have w694113 : ∀ x, φ a (w258383 r (v089970 a x)) = φ b (w258383 r (v089970 b x)) := fun x => by
      obtain ⟨c, rfl⟩ := w535793 P x
      simp only [v089970, mulVec_sum, mulVec_smul, map_sum, map_smul, ← w454314]
      refine Finset.sum_congr rfl fun i _ => congrArg _ (smul_right_injective _ m0 ?_)
      simpa only [A, Sum.elim_inl, z.hR, map_smul] using e1 (.inl i)
    refine hΛ _ ((δ a)⁻¹ * δ b) (w343131.2 ?_) ⟨((w229411 D 3).1 _).2 ⟨w109143 (a * b⁻¹), fun i j => ?_⟩, fun x hx => ?_⟩
    · rw [← w810138.w645496.T.v135646 (δ a), Submonoid.coe_mul, map_mul, map_mul, w343131.1 (show w810138.w217070 N (δ b).1 (δ a).1 from fun i j =>
        Int.ModEq.dvd (congrFun (congrFun (congrFun e none) i) j))]
    · rw [Units.val_mul, ← Units.mul_inv b.1, ← sub_mul, mul_apply]
      exact Finset.dvd_sum fun k _ => (Int.ModEq.dvd (e' i k).symm).mul_right _
    have f : v089970 a.1 (v089970 b.1⁻¹ x) ∈ w409063 D (w093127 1) := w273546 a _ (w273546 b⁻¹ x hx).1
    have hx : x ∈ w409063 D (w093127 1) := ⟨hx, fx x⟩
    have := w694113 (v089970 b.1⁻¹ x)
    rw [← w596803 b.1, mul_inv_cancel, v423653] at this
    rw [w939312 _ _ (v458770 h hx), ← (w550940 g).2.1 (w810138.w994896.w093076 w465531 (δ a) (v458770 h f)).1 (w810138.w994896.w093076 w465531 (δ b) (v458770 h hx)).1 (by
      rw [w810138.w645496.T.w982188 w465531 _ (v458770 h f), w810138.w645496.T.w982188 w465531 _ (v458770 h hx), (w209388 _ f).2, (w209388 _ hx).2]
      change φ a _ = φ b _
      rw [map_add, map_add, map_smul, map_smul, e2, w698773, w698773, this]), ← w939312 _ _ (v458770 h f), inv_mul_cancel, w835229, w596803]
  have w355143 : 3 ≤ R := le_trans (by omega) (show 65536 ≤ R from b)
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ, ν = (B + q) * (m ^ 2 * (R ^ 5 * (1 + 2 * R ^ 7))) + R := ⟨_, rfl⟩
  have w450665 := (Nat.le_add_right _ R).trans hν.ge
  have w948310 := (Nat.le_add_left R _).trans hν.ge
  have sp : ∀ (a : D.w499190 1) x, (m : ℝ) • w258383 r x ∈ Submodule.span ℝ (Set.range fun u => w163463 (A a u)) := fun a x => by
    obtain ⟨c, e⟩ := w535793 P (v089970 a.1⁻¹ x)
    replace e := congrArg (v089970 a.1) e
    rw [← w596803, mul_inv_cancel, v423653] at e
    rw [e]
    simp only [v089970, mulVec_sum, mulVec_smul, map_sum, map_smul, ← w454314, Finset.smul_sum]
    exact sum_mem fun k _ => by
      rw [smul_comm]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl k, z.hR _⟩)
  have sz : ∀ a u i j, |(((δ a).1 * A a u * (δ a)⁻¹.1) i j : ℝ)| ≤ E 7 R * ν := fun a => hδ a _ (A a) ν
    (Nat.cast_pos.2 (by omega)) fun u => by
      have f := w273546 a y hy
      obtain i | i := u
      · obtain ⟨w747348, w583709⟩ := z.v558972 h f (fx (w926680.w283547 (a.1.1 *ᵥ P.1ᵀ i)))
        rw [show w770535 D (v089970 a y) (w926680.w283547 (a.1.1 *ᵥ P.1ᵀ i)) = w770535 D y (w926680.w283547 (P.1ᵀ i)) by
          rw [w454314]; exact w581521.w926680.A.Is.w770535 (m := D.mem) (m' := D.mem) ⟨(w619373 a.1).1, w787498 (w109143 a)⟩ y _, Rat.cast_natCast] at w583709
        refine ⟨w747348, w583709.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hP i) (sq_nonneg _)) (by positivity)).trans
          (by exact_mod_cast w450665)), ?_⟩
        show _ * w163463 (w744206 S _) * _ ∈ _
        rw [z.hR, mul_smul_comm, smul_mul_assoc, w133764 h fx f]
        exact sp a _
      · have w747348 := w917554.2 (w020316 _ (w247127 i)).2.1
        have c : w040329 (τ (v089970 a y)) * w163463 (W i) = w163463 (W i) * w040329 (τ (v089970 a y)) := by
          rw [(w209388 _ f).2, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, (w020316 _ (w247127 i)).2.2.2 _ f.2, zc]
        refine ⟨w747348, (w415748 (v458770 h f) w747348 c).trans_le (by exact_mod_cast (w020316 _ (w247127 i)).1.trans (Nat.cast_le.2 (w459012.trans w948310))), ?_⟩
        show _ * w163463 (W i) * _ ∈ _
        rw [c, mul_assoc, ((w550940 g).1 _ (v458770 h f)).1, mul_neg_one]
        exact neg_mem (Submodule.subset_span ⟨.inr i, rfl⟩)
  have w457948 : ∀ (x : ℤ) (k : ℕ), 0 < k → k ≤ R → |((x % k : ℤ) : ℝ)| ≤ (E 7 R * ν + R : ℕ) := fun x k w450000 w456038 => by
    exact_mod_cast (abs_of_nonneg (Int.emod_nonneg x (by omega))).trans_le ((Int.emod_lt_of_pos x (by omega)).le.trans
      (Nat.cast_le.2 (w456038.trans (Nat.le_add_left R (E 7 R * ν)))))
  obtain ⟨T, t1, t2⟩ := v282031 (ι := (Option (Fin D.n ⊕ Fin s) × w613553 g × w613553 g) ⊕ Fin D.n × Fin D.n) Λ (D.w499190 1) (E 7 R * ν + R)
    (fun a => Sum.elim (fun i => d a i.1 i.2.1 i.2.2) fun i => a.1.1 i.1 i.2 % 3) (fun a => by
      rintro (⟨_ | u, i, j⟩ | ⟨i, j⟩)
      · exact w457948 _ N w314287 w105562
      · exact (sz a u i j).trans (by exact_mod_cast Nat.le_add_right _ _)
      · exact w457948 _ 3 three_pos w355143)
    fun a b e => key a b (funext fun o => Matrix.ext fun i j => congrFun e (.inl (o, i, j))) fun i j => congrFun e (.inr (i, j))
  refine ⟨w659821, T, t1.trans (w299695.up (j := 8) ?_), fun γ a => t2 γ (((w229411 D 1).1 γ).2 ⟨a, fun i j => by simp⟩)⟩
  have n1 := w942729.1
  have m1 : m ≤ E 7 R := w299695.up (hm.trans (w299695.w938564 b (Le.pow (.v570375 w459012) (Le.add (.v570375 n1) .v952775))))
  have s1 : s ≤ E 7 R := w299695.up (hs.trans (w299695.w938564 b (Le.mul (Le.add (.v570375 w011638) (.v570375 w011638)) (Le.add (.v570375 w011638) (.v570375 w011638)))))
  have a1 := w299695.w718892 7 n1
  have a2 := w299695.w718892 7 w011638
  have a3 := w299695.w718892 7 w459012
  have w560602 := w299695.w718892 7 w735801
  have w531508 := w299695.w633640 7 R
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_option, hν]
  refine w299695.v791119 b ?_
  generalize E 7 R = X at m1 s1 a1 a2 a3 w560602 w531508 ⊢
  have w142267 := le_refl X
  repeat' first | exact Le.v570375 (by with_reducible assumption) | (apply Le.v458496; decide) | apply Le.add | apply Le.mul | apply Le.pow

end w399838.B.w105176
