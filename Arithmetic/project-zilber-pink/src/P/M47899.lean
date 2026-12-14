import P.M87292
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace v805736.w418758
open Filter Topology
variable {G A : Type} [Group G] {X : Set A} {a : G → A → A} {j : G → A → ℂ} {μ t : A → ℝ} {x : A}

theorem v037641.v054060 (K : v037641 X a j μ t) (hx : x ∈ X) : ∃ (e : ℕ) (c : ℂ), 0 < e ∧ c ≠ 0 ∧ ∀ h : A → ℂ,
    (∃ (D : ℝ) (p : ℕ), ∀ y ∈ X, ‖h y‖ ≤ D * t y ^ p) → (∀ γ, μ x ≤ μ (a γ x) → a γ x ≠ x → h (a γ x) = 0) →
      Tendsto (fun m => w131407 a j (e * m) h x) atTop (𝓝 (c * h x)) := by
  classical
  let S : Subgroup G := ⟨⟨⟨{γ | a γ x = x}, fun {γ δ} u v => (K.mul γ δ x hx).1.trans ((congrArg _ v).trans u)⟩,
    K.one x hx⟩, fun {γ} u => (congrArg _ u.symm).trans (((K.mul γ⁻¹ γ x hx).1.symm.trans
      (by rw [inv_mul_cancel])).trans (K.one x hx))⟩
  have hf : {γ | a γ x = x}.Finite := (K.fin hx).subset fun γ u => (congrArg μ u).ge
  have : Finite S := hf.to_subtype
  let χ : S →* ℂˣ := MonoidHom.mk' (fun γ => Units.mk0 (j γ x) (K.w833129 _ hx)) fun γ δ =>
    Units.ext ((K.mul γ δ x hx).2.trans (by rw [show a δ x = x from δ.2]; rfl))
  have e0 : 0 < Nat.card S := Nat.card_pos
  have he : ∀ γ, a γ x = x → j γ x ^ Nat.card S = 1 := fun γ u => (Units.val_pow_eq_pow_val (χ ⟨γ, u⟩) _).symm.trans
    (congrArg Units.val ((map_pow χ ⟨γ, u⟩ _).symm.trans ((congrArg χ pow_card_eq_one').trans (map_one χ))))
  generalize Nat.card S = e at e0 he
  refine ⟨e, hf.toFinset.card, e0, Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (hf.mem_toFinset.2 (K.one x hx))),
    fun h hh hz => ?_⟩
  have p := (K.pos x hx).1
  have nm : ∀ k γ, ‖w408590 a j k h γ x‖ = ‖h (a γ x)‖ * (μ (a γ x) / μ x) ^ k := fun k γ => by
    rw [div_pow, ← mul_div_assoc, ← K.norm k γ hx, mul_div_cancel_right₀ _ (by positivity)]
  have q := fun γ => (div_pos (K.pos _ (K.mem γ x hx)).1 p).le
  obtain ⟨k, hk⟩ := (K.w569409 hh).exists
  obtain ⟨u, hu, h1⟩ := hk (t x)
  have l : Tendsto (fun m => w131407 a j (e * m) h x) atTop (𝓝 (∑' γ : G, if a γ x = x then h x else 0)) := by
    refine tendsto_tsum_of_dominated_convergence (hu.div_const (μ x ^ k)) (fun γ => ?_) ((eventually_ge_atTop k).mono
      fun m hm γ => le_trans ?_ ((le_div_iff₀ (by positivity)).2 (h1 γ x hx le_rfl)))
    · split_ifs with b
      · exact tendsto_const_nhds.congr fun m => by rw [w408590, b, pow_mul, he γ b, one_pow, div_one]
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [nm, pow_mul]
      rcases le_or_gt (μ x) (μ (a γ x)) with c | c
      · simp [hz γ c b]
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg (q γ) e)
          (pow_lt_one₀ (q γ) ((div_lt_one p).2 c) e0.ne')).const_mul ‖h (a γ x)‖
    · rw [nm, nm]
      rcases le_or_gt (μ (a γ x)) (μ x) with c | c
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (q γ) ((div_le_one p).2 c)
          (hm.trans (Nat.le_mul_of_pos_left m e0))) (norm_nonneg _)
      · simp [hz γ c.le fun b => c.ne' (congrArg μ b)]
  rwa [tsum_eq_sum (s := hf.toFinset) fun γ u => if_neg fun b : a γ x = x => u (hf.mem_toFinset.2 b),
    Finset.sum_congr rfl fun γ u => if_pos (show a γ x = x from hf.mem_toFinset.1 u), Finset.sum_const,
    nsmul_eq_mul] at l

end v805736.w418758
