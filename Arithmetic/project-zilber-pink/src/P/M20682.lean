import P.M77131
import P.M12715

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

theorem w939312 (δ δ' : w810138.w467740 g) {σ : w300491 g} (h : σ ∈ w499241 g) : w810138.v089970 (δ * δ').1 σ = w810138.v089970 δ.1 (w810138.v089970 δ'.1 σ) := by
  obtain ⟨l1, w079641, -, w285968⟩ := w465531 g
  rw [l1, l1, l1, ← ((w285968 _ (w079641 δ').1).2 σ h).2.2 _ (w079641 δ).1, ← w810138.w645496.T.w231131, Submonoid.coe_mul]
theorem w835229 (σ : w300491 g) : w810138.v089970 (1 : w810138.w467740 g).1 σ = σ := by
  rw [(w465531 g).1, Submonoid.coe_one, w810138.w645496.T.w545080, ((w465531 g).2.2.1 σ).1]
theorem w596803 (γ γ' : w473129 D.n) (y : w295602 D.n ℝ) : v089970 (γ * γ') y = v089970 γ (v089970 γ' y) :=
  (congrArg (· *ᵥ y) (w283727 γ γ')).trans (mulVec_mulVec _ _ _).symm
theorem v423653 (y : w295602 D.n ℝ) : v089970 1 y = y := (congrArg (· *ᵥ y) w533388).trans (one_mulVec y)
theorem v905798 (a : γ ∈ D.w499190 3) : w323984 D.L D.y₀ γ := (((w229411 D 3).1 γ).1 a).1
theorem w959198 (a : γ ∈ D.w499190 3) (y v : w295602 D.n ℝ) : w770535 D (v089970 γ y) (v089970 γ v) = w770535 D y v :=
  A.Is.w770535 (m := D.mem) (m' := D.mem) ⟨(w619373 γ).1, w787498 (v905798 a)⟩ y v
theorem w047201 (a : γ ∈ D.w499190 3) (c : w277309 γ * l = l * w277309 γ) (hy : y ∈ w409063 D (w093127 l)) : v089970 γ y ∈ w409063 D (w093127 l) := by
  refine ⟨(v905798 a).2.le ⟨y, hy.1, rfl⟩, ?_⟩
  have := congrArg w343542 c
  rw [w932100, w932100, show w343542 (w277309 γ) = w656176 ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _] at this
  rw [v089970, mulVec_mulVec, show w093127 l * _ = _ from this.symm, ← mulVec_mulVec, show w343542 l *ᵥ y = y from hy.2]
theorem w437244 (a : γ ∈ D.w499190 3) {Z : ℕ} (h : w739545 D Z y) : w739545 D Z (v089970 γ y) := ⟨(v905798 a).2.le ⟨y, h.1, rfl⟩, fun u u0 => by
  have e : γ.1 *ᵥ γ⁻¹.1 *ᵥ u = u := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have := h.2 (γ⁻¹.1 *ᵥ u) fun z => u0 (by rw [← e, z, mulVec_zero])
  change 1 ≤ Z * w770535 D _ (w283547 _) at this ⊢
  rwa [← w959198 a, v089970, v089970, ← w454314, e] at this⟩
def w682678 (h : w775528 D l r τ B q) (N : ℕ) : Subgroup (w473129 D.n × w810138.w467740 g) where
  carrier := {a | a.1 ∈ D.w499190 3 ∧ w810138.w217070 N a.2.1 1 ∧ w277309 a.1 * l = l * w277309 a.1 ∧ ∀ y ∈ w409063 D (w093127 l), τ (v089970 a.1 y) = w810138.v089970 a.2.1 (τ y)}
  one_mem' := ⟨one_mem _, w343131.2 rfl, show w656176 ℚ 1 * l = l * w656176 ℚ 1 by rw [w533388, one_mul, mul_one],
    fun y _ => (congrArg τ (v423653 y)).trans (w835229 _).symm⟩
  mul_mem' := fun {a b} ⟨a1, a2, a3, w560602⟩ ⟨w747348, w583709, w462446, w810668⟩ => ⟨mul_mem a1 w747348, w343131.2 ((map_mul _ a.2.1 b.2.1).trans (by
    rw [w343131.1 a2, w343131.1 w583709, ← map_mul, one_mul])), show w656176 ℚ (a.1 * b.1) * l = l * w656176 ℚ (a.1 * b.1) from
      (w283727 (R := ℚ) a.1 b.1).symm ▸ Commute.mul_left a3 w462446, fun y hy => by
        rw [Prod.fst_mul, Prod.snd_mul, w596803, w560602 _ (w047201 w747348 w462446 hy), w810668 y hy, w939312 _ _ (v458770 h hy)]⟩
  inv_mem' := fun {a} ⟨a1, a2, a3, w560602⟩ => by
    have c : w277309 a.1⁻¹ * l = l * w277309 a.1⁻¹ := by
      obtain ⟨e1, e2⟩ : w277309 a.1 * w277309 a.1⁻¹ = 1 ∧ w277309 a.1⁻¹ * w277309 a.1 = 1 := w619373 a.1
      linear_combination (norm := noncomm_ring) e2 * l * w277309 a.1⁻¹ - w277309 a.1⁻¹ * a3 * w277309 a.1⁻¹ - w277309 a.1⁻¹ * l * e1
    refine ⟨inv_mem a1, w343131.2 ?_, c, fun y hy => ?_⟩
    · rw [← w810138.w645496.T.v135646 a.2, map_mul, w343131.1 a2, map_one, mul_one, Prod.snd_inv]
    · have f := w047201 (inv_mem a1) c hy
      have := w560602 _ f
      rw [← w596803, mul_inv_cancel, v423653] at this
      rw [Prod.fst_inv, Prod.snd_inv, this, ← w939312 _ _ (v458770 h f), inv_mul_cancel, w835229]

theorem v498322 {G ι : Type} [Group G] [Fintype ι] (H K : Subgroup G) (P : ℕ) (d : K → ι → ℤ) (b : ∀ a i, |(d a i : ℝ)| ≤ P)
    (k : ∀ a b, d a = d b → a.1 * b.1⁻¹ ∈ H) : 0 < H.relIndex K ∧ H.relIndex K ≤ (2 * P + 1) ^ Fintype.card ι := by
  obtain ⟨S, s1, s2⟩ := w810138.w645496.T.v655071 P (fun e (p : K ⧸ H.subgroupOf K) => ∃ a : K, a = p ∧ e = d a⁻¹) (by
    rintro _ _ _ ⟨a, rfl, rfl⟩ ⟨b, rfl, e⟩
    have := k a⁻¹ b⁻¹ e
    rw [Subgroup.coe_inv _ b, inv_inv] at this
    exact QuotientGroup.eq.2 this)
  let _ : Fintype (K ⧸ H.subgroupOf K) := ⟨S, fun p => s2 _ p (b _) ⟨_, p.out_eq, rfl⟩⟩
  exact ⟨Nat.card_pos, Nat.card_eq_fintype_card.trans_le s1⟩
theorem v952775 (B N c c₁ : ℕ) {k m : ℕ} (l : k ≤ m) : (2 * (((B + (B + B + 2) ^ c₁ + 2) ^ c) ^ 3 + N) + 1) ^ k ≤
    (B + N + 2) ^ (((2 * c₁ + 1 + 1) * c * 3 + 1 + 1 + 1 + 1) * m) := by
  rw [pow_mul (B + N + 2)]
  refine (Nat.pow_le_pow_left (Nat.cast_le (α := ℝ).1 ?_) _).trans (Nat.pow_le_pow_right (by positivity) l)
  have w858269 : (0 : ℝ) ≤ B := B.cast_nonneg
  have w966260 : (0 : ℝ) ≤ N := N.cast_nonneg
  push_cast
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = B + N + 2 := ⟨_, rfl⟩
  have w838305 : 2 ≤ x := by linarith
  have x1 : ∀ k, x ≤ x ^ (k + 1) := fun k => le_self_pow₀ (by linarith) k.add_one_ne_zero
  have w223984 : ((B : ℝ) + B + 2) ^ c₁ ≤ x ^ (2 * c₁ + 1) := (pow_le_pow_left₀ (by positivity) (by nlinarith) c₁).trans
    ((pow_mul x 2 c₁).ge.trans (w487574 w838305 (Nat.le_succ _)))
  have y2 : (((B : ℝ) + (B + B + 2) ^ c₁ + 2) ^ c) ^ 3 ≤ x ^ ((2 * c₁ + 1 + 1) * c * 3 + 1) := by
    refine le_trans ?_ (w487574 w838305 (Nat.le_succ _))
    rw [pow_mul, pow_mul]
    gcongr
    linarith [v638756 w838305 (2 * c₁ + 1), x1 (2 * c₁)]
  rw [← hx]
  generalize (2 * c₁ + 1 + 1) * c * 3 = k at y2
  linarith [v638756 w838305 (k + 1), v638756 w838305 (k + 1 + 1), v638756 w838305 (k + 1 + 1 + 1), x1 k]
theorem w007433 (w293067 : w810138.w883958) (w398810 : w264673) (w456816 : w335350) : w662510 := fun n g q => by
  obtain ⟨c, w420966⟩ := w420966 w293067 w398810 n g q
  obtain ⟨c₁, w456816⟩ := w456816 n
  refine ⟨((2 * c₁ + 1 + 1) * c * 3 + 1 + 1 + 1 + 1) * ((n + (g + g) * (g + g) + 1) * ((g + g) * (g + g))),
    fun D l r τ B n1 s1 w456038 h l1 N w314287 => ?_⟩
  have fx : ∀ v, w093127 l *ᵥ v = v := fun v => by rw [l1, show w093127 1 = 1 from w261683, one_mulVec]
  have cm : ∀ γ, w277309 γ * l = l * w277309 γ := fun γ => by rw [l1, one_mul, mul_one]
  obtain ⟨y, hy, w512847, -⟩ := w456816 D B n1 s1 w456038 B l D.y₀ h.inv.1 h.inv.2.2.1 ⟨w964983.P.w350410, fx _⟩
  obtain ⟨m, V, R, z, w420966⟩ := w420966 D l r τ B n1 s1 w456038 h
  obtain ⟨⟨t, -, t2, -, w748634⟩, w420966⟩ := w420966 ((B + B + 2) ^ c₁)
  obtain ⟨P, -, hP, -⟩ := w420966 y hy w512847
  choose _ δ hδ using fun a : D.w499190 3 => w420966 _ (w047201 a.2 (cm _) hy) (w437244 a.2 w512847)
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
