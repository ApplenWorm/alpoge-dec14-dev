import P.M82912
import P.M81176
import P.M06476

namespace w595962

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Module w357067 w357067.w664428 w814108

variable {K M : w870640} [NumberField K] [NumberField M] {e : w340002 →+* ℂ} {ε : ℚ → w340002} {g : ℕ}

private theorem w577414 {A : w589644 K} {X : Ab M e ε (Fin g)} {π : w811617 (Fin g) →+ v790910.w207321 A} {n : Type}
    [Fintype n] [DecidableEq n] (h : w269095 A X π) (q : n ≃ w634662 (Fin g)) :
    ∃ (W : Matrix n n ℂ) (φ : Fin 8 → w811617 n →ₗ[ℚ] _) (l : ℕ) (ψ : w811617 (Fin g) →ₗ[ℚ] _), w265173 X π W φ l ∧
      (∀ γ, w409063 A ε γ → w925012 ε π φ γ) ∧ (∀ i a, φ i (ψ a) = a ∨ φ i (ψ a) = 0) ∧ ∀ a, ψ a ∈ w123946.w829584 _ → π a = 0 := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨T, l, z, i₀, sl⟩ := w531280 h.ker.1 m0 hm
  obtain ⟨W, w, lin⟩ : ∃ W, w421579 W ∧ w270328 W (blockDiagonal' fun _ : Fin 8 => X.Ω) T := by
    obtain ⟨T', e₁, e₂⟩ := w716444 z.sp
    obtain ⟨-, s, w₂⟩ := w442675 (w661076 fun _ : Fin 8 => X.w457948.sg) (T₀ := T'.toLinearMap) e₂
    exact ⟨_, s, _, fun a => (e₁ a ▸ w₂ (v382633 a) :)⟩
  have rr : ∀ a, w039537 q.symm (w039537 q a) = a := w536091 q.symm
  let φ (i : Fin 8) := (w314679 i ∘ₗ T.toLinearMap) ∘ₗ w039537 q.symm
  have pi : ∀ i a, φ i (w039537 q (T.symm a)) = w314679 i a := fun i a => by
    simp only [φ, LinearMap.comp_apply, rr, LinearEquiv.coe_coe, T.apply_symm_apply]
  have low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ w123946.w829584 _ := fun a o => by
    simpa only [w536091] using w343051 q (z.low (w039537 q.symm a) o)
  have up : ∀ a ∈ w123946.w829584 _, ∀ i, π (l • φ i a) = 0 := fun a k i => z.up _ (w343051 q.symm k) i
  have l1 : w270328 (W.submatrix q q) W (w039537 q.symm) := by
    simpa using w889145 q.symm (W.submatrix q q)
  have iso : v463352 (W.submatrix q q) X.Ω φ l := ⟨fun i => w387953 l1 (w387953 lin (w931678 i)),
    fun a b => ((w203326 _ _).symm.trans (z.sp _ _)).trans (w037596 q.symm a b), z.ne,
    fun i a k => h.ker.1 (up a k i)⟩
  refine ⟨W.submatrix q q, φ, l, w039537 q ∘ₗ T.symm.toLinearMap ∘ₗ inj (m := fun _ : Fin 8 => Fin g) i₀,
    ⟨h, w412487 q w, iso, fun x => ⟨_, fun i => pi i (v569708 x)⟩, low, up⟩, fun γ f => ⟨f, ?_⟩,
    fun i a => ?_, fun a o => sl a ?_⟩
  · obtain ⟨c, c0, k⟩ := z.lift h f
    refine ⟨c, c0, fun N U d u => ⟨w039537 q ∘ₗ T.symm.toLinearMap ∘ₗ w259928 (fun _ : Fin 8 => U) ∘ₗ
      T.toLinearMap ∘ₗ w039537 q.symm, fun i a => ?_, fun a o => ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, w592463]
      rfl
    · have := w343051 q (k N U d u (w039537 q.symm a) (by rw [← map_nsmul]; exact w343051 q.symm o))
      rwa [map_sub, w536091] at this
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, pi, w706640, Pi.single_apply]
    exact ite_eq_or_eq _ _ _
  · simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, rr] using w343051 q.symm o

private theorem w254733 (Y : Ab K e ε (Fin g)) : ∃ X : w544855 g 1 (w807688.v050344 (e '' K)),
    X.lattice = w829584 _ ∧ ∀ a : w811617 (Fin g), (∀ γ, Y.Φ γ a = a) → (a : w811617 (Fin g) ⧸ X.lattice) ∈ X.v144756 := by
  choose s hs using fun σ : w807688.v050344 (e '' K) => w488465 e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  let res : w807688.v050344 (e '' K) →* v419327 K := .mk' s fun σ τ => Subtype.ext (RingEquiv.ext fun z =>
    e.injective ((hs _ z).symm.trans ((congrArg σ.1 (hs τ z)).trans (hs σ _))))
  have law (σ) {N : ℕ} (N₀ : N ≠ 0) : ∃ U, w239205.w140551 ε Y.θ (s σ).1 (N * (2 * N)) U ∧ ∀ a a', N • a ∈ w829584 _ →
      w492574 (Y.Φ (s σ)) (2 * N) a a' → N • U a ∈ w829584 _ ∧ ∃ l ∈ w829584 _, a' = U a + (2 * N) • l := by
    obtain ⟨U, h₁, h₂⟩ := Y.w691979.law (s σ) (N * (2 * N)) (by positivity)
    have div (a : w811617 (Fin g)) : (2 * N) • ((2 * N : ℕ) : ℚ)⁻¹ • a = a := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by positivity)]
    exact ⟨U, h₁, fun a a' ha h => ⟨map_nsmul U N a ▸ h₁.1 _ ha, _, QuotientAddGroup.eq_iff_sub_mem.1
      (h.symm.trans (h₂ _ (by rwa [mul_smul, div]))), by rw [smul_sub, ← map_nsmul, div, div, add_sub_cancel]⟩⟩
  have c₀ : Y.c ≠ 0 := (w335630 Y.w457948 0).elim fun _ => left_ne_zero_of_mul
  let F (a : V (Fin g)) := Y.c⁻¹ * w385834 Y.Ω ((2 : ℝ) • a)
  have value (a) : F (v382633 a) = e (Y.θ (2 • a)) := by
    rw [← inv_mul_cancel_left₀ c₀ (e _), ← Y.w457948.w456816, w187678]
    rfl
  have form : w463289 Y.Ω (w829584 _) (2 ^ 2) F := by
    obtain ⟨f, hf, h⟩ := Y.w457948.sg.w499379
    refine ⟨⟨fun z => Y.c⁻¹ * f ((2 : ℂ) • z), by fun_prop, fun a => ?_⟩,
      fun l hl => funext fun a => ?_⟩
    · simp only [F, h, Prod.smul_fst, w024670, w371225, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [mul_left_comm]
      congr 2
      push_cast
      ring
    obtain ⟨m, hm⟩ := w663529.w495393.1 hl
    have := congrFun (w145312 Y.w457948.sg m) ((2 : ℝ) • a)
    simp only [F, v159054, hm, smul_add, w561525.w370283, w561525.w542873] at this ⊢
    rw [← this, mul_left_comm]
    congr 3
    push_cast
    ring
  refine ⟨⟨Y.Ω, w829584 _, Y.Φ.comp res, Y.w457948.sg, one_ne_zero, le_rfl, fun l hl => nsmul_mem hl 1, fun σ a b => ?_,
    fun σ => ⟨2, two_ne_zero, F, fun z => ?_, F, form, form, fun a => ?_⟩⟩, rfl, fun a h σ => h _⟩
  · obtain ⟨m, m₀, hm⟩ := w663529.w876982 a
    obtain ⟨n, n₀, hn⟩ := w663529.w876982 b
    replace hm := w234642 (dvd_mul_right m n) hm
    replace hn := w234642 (dvd_mul_left n m) hn
    obtain ⟨U, act, h⟩ := law σ (mul_ne_zero m₀ n₀)
    refine ⟨2 * (m * n), by positivity, fun a' b' ha hb => ?_⟩
    obtain ⟨w026888, l, hl, rfl⟩ := h _ _ hm ha
    obtain ⟨ub, l', hl', rfl⟩ := h _ _ hn hb
    obtain ⟨x, hx⟩ := w165144 hl ub
    obtain ⟨y, hy⟩ := w165144 w026888 hl'
    obtain ⟨z, hz⟩ := w165144 hl hl'
    rw [← Y.w457948.ex, hs, (act.2 a (w234642 (dvd_mul_right _ _) hm)).2 b (w234642 (dvd_mul_right _ _) hn), Y.w457948.ex]
    generalize m * n = N at hx hy
    refine (w561525.w001669 (x + y + 2 * N ^ 2 * z) ?_).symm
    simp only [w419095, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul] at hx hy hz ⊢
    norm_cast
    simp only [nsmul_eq_mul] at hx hy ⊢
    push_cast
    linear_combination 2 * hx + 2 * hy + 4 * N ^ 2 * hz
  · obtain ⟨b, hb⟩ := w335630 Y.w457948 0
    obtain ⟨a, ha⟩ := w547089 two_ne_zero (w837989 b)
    exact hb (by rw [ha]; simp [w743585, (map_eq_zero e).1 ((value a).symm.trans (congrFun z _)), -nsmul_eq_mul])
  obtain ⟨N, N₀, hN⟩ := w663529.w876982 a
  obtain ⟨U, act, h⟩ := law σ N₀
  refine ⟨2 * N, by positivity, fun a' ha => ?_⟩
  obtain ⟨w026888, l, hl, rfl⟩ := h _ _ hN ha
  obtain ⟨x, hx⟩ := w165144 hl w026888
  rw [value, hs, (act.2 _ (w234642 (dvd_mul_right _ _) (smul_comm 2 N a ▸ nsmul_mem hN 2))).1, map_nsmul, ← value,
    ← congrFun (form.2 _ (nsmul_mem hl (2 * N))) (v382633 (U a)), v159054, w715514, w561525.w001669 (t := 0) (4 * x), w561525.w287139,
    one_mul]
  replace hx := (w134848 _ _).trans (congrArg _ hx)
  rw [w187678, w561525.w542873] at hx
  rw [w187678, w561525.w370283]
  norm_cast
  push_cast at hx ⊢
  linear_combination 8 * hx

theorem w560821 :
    (w807688.v050344 (e '' K)).index ≠ 0 ∧ (w807688.v050344 (e '' K)).index ≤ Module.finrank ℚ K := by
  have inj : Function.Injective fun q : RingAut ℂ ⧸ w807688.v050344 (e '' K) =>
      (q.out : ℂ →+* ℂ).comp (e.comp (algebraMap K w340002)) := fun q q' h => by
    rw [← q.out_eq, ← q'.out_eq]
    refine QuotientGroup.eq.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact q.out.symm_apply_eq.2 (RingHom.congr_fun h ⟨z, hz⟩).symm
  have := Finite.of_injective _ inj
  exact ⟨Subgroup.index_ne_zero_of_finite, (Nat.card_le_card_of_injective _ inj).trans_eq
    (Nat.card_eq_fintype_card.trans (NumberField.Embeddings.card K ℂ))⟩

theorem w388863 : w941755 := by
  refine ⟨fun t => (8 ^ (2 * t)).factorial * (t * 16), by fun_prop, fun t K _ A ht => ?_⟩
  have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
  let e := (IsAlgClosed.lift : w340002 →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨ε, hε⟩ := w357067.K.w286251 e
  obtain ⟨_, _, X, π, k⟩ := w043553 (g := w807688.dim A) (w321856 A) hε rfl
  obtain ⟨W, φ, l, ψ, z, lift, factor, inj⟩ := w577414 (n := Fin (8 * w807688.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨K₁, _, le₁, hζ, w273849, -⟩ := w512005 (K := K) (ζ := ε (1 / 8)) (N := 16) (by norm_num)
    (e.injective (by
      rw [map_pow, hε, map_one, ex, ← Complex.exp_nat_mul]
      exact (congrArg _ (by push_cast; ring)).trans Complex.exp_two_pi_mul_I))
  have w376869 : (8 : ℕ) ≠ 0 := by norm_num
  have fin := w209888.w115726 w123946.v490912 (w321856 A) w376869
  obtain ⟨L, _, le₂, w468718, fix⟩ := w235671
    ((DistribMulAction.toAddMonoidEnd (v419327 K) (v790910.w207321 (w321856 A))).comp (w217432.v163401 le₁)) fin
    ((w123946.v490912 _ (w321856 A) _ w376869).2.le.trans (Nat.pow_le_pow_right w376869.bot_lt
      (Nat.mul_le_mul_left 2 (le_self_add.trans ht)))) ((w209888.w962414 fin).imp fun S k γ => k (w217432.v163401 le₁ γ))
  obtain ⟨Y, -, hY, -⟩ := z.v452872 (le₁.trans le₂) fun γ => lift _ ⟨(fix (w217432.v163401 le₂ γ)).1 γ.2, γ.2 _ (le₂ hζ)⟩
  obtain ⟨Z, w502884, w512847⟩ := w254733 Y
  choose! a ha using k.w069986
  refine ⟨_, Z, w560821.1, w560821.2.trans (w468718.trans (Nat.mul_le_mul_left _ (w273849.trans
    (Nat.mul_le_mul_right _ (le_add_self.trans ht))))), Set.encard_le_encard_of_injOn (f := fun P => ψ (a P))
      (fun P hP => w512847 _ fun γ => hY γ _ _ fun i => ?_) fun P hP Q hQ h => ?_⟩
  · rcases factor i (a P) with h | h <;> rw [h]
    exacts [by rw [ha P hP.1]; exact hP.2 _, by rw [map_zero, smul_zero]]
  rw [QuotientAddGroup.eq_iff_sub_mem, w502884, ← map_sub] at h
  replace h := inj _ h
  rwa [map_sub, sub_eq_zero, ha P hP.1, ha Q hQ.1] at h

end w595962
