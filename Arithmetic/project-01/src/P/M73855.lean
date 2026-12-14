import P.M49641
import P.M39338
import P.M04784
import P.M66335

namespace w892023.J

open Matrix w217432 w239205 w239205.T w123946 w242173.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : w870640}
  {e : w340002 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}

theorem w573300 {j : V (Fin g) →+ A} {φ : w217432.v050344 (e '' M) →* Module.End ℤ A} (h : w950745 Ω j φ)
    {n : ℕ} (hn : n ≠ 0) : ∃ S : Finset w340002, ∀ σ : w217432.v050344 (e '' M), (∀ z ∈ S, σ.1 (e z) = e z) →
      ∀ a : w811617 (Fin g), n • a ∈ w829584 _ → φ σ (j (v382633 a)) = j (v382633 a) := by
  classical
  obtain ⟨-, m, m0, k₂⟩ := h.ker
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  let f : ((Fin g → ℤ) × (Fin g → ℤ)) →+ A := AddMonoidHom.mk' (fun l => j ((n : ℝ)⁻¹ • w502884 l))
    fun a b => by
      rw [← map_add, ← smul_add]
      congr 2
      ext <;> simp [w502884]
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  choose S hS using fun l => h.tor (m * n) (f l) (mul_ne_zero m0 hn) (by
    change (m * n) • j _ = 0
    rw [← map_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℝ n, smul_inv_smul₀ n0]
    exact k₂ _ (w118873.2 ⟨l, rfl⟩))
  refine ⟨s.biUnion S, fun σ hσ a ha => ?_⟩
  obtain ⟨l, hl⟩ := w118873.1 (w871522.2 ha)
  have e₁ : (φ σ).comp f.toIntLinearMap = f.toIntLinearMap := LinearMap.ext_on hs fun x hx =>
    hS x σ fun z hz => hσ z (Finset.mem_biUnion.2 ⟨x, hx, hz⟩)
  have e₂ : f l = j (v382633 a) := by
    change j _ = _
    rw [← hl, ← Nat.cast_smul_eq_nsmul ℝ n, inv_smul_smul₀ n0]
  rw [← e₂]
  exact LinearMap.congr_fun e₁ l

theorem w950745.v714144 [NumberField M] {j : V (Fin g) →+ A} {φ : w217432.v050344 (e '' M) →* Module.End ℤ A}
    (h : w950745 Ω j φ) : ∃ (c : ℂ) (E θ : _) (M' : w870640) (_ : NumberField M')
      (Φ : v419327 M' →* AddMonoid.End (w811617 (Fin g) ⧸ w829584 (Fin g))), M ≤ M' ∧ c ≠ 0 ∧ w558391 e Ω c E θ ∧
      w859874 E θ Φ ∧ ∀ (γ : v419327 M') (σ : w217432.v050344 (e '' M)), (∀ z, σ.1 (e z) = e (γ.1 z)) →
        ∀ a a' : w811617 (Fin g), φ σ (j (v382633 a)) = j (v382633 a') → Φ γ a = a' := by
  classical
  have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨S₀, law⟩ := h.v008408
  have k₁ := h.ker.1
  let π : w811617 (Fin g) →+ A := j.comp (w598374 g)
  have hπ : ∀ a, π a = j (v382633 a) := fun _ => rfl
  have w081994 : ∀ a b : w811617 (Fin g), (sym (v382633 a) (v382633 b) : ℂ) = (w419095 a b : ℚ) := fun a b => by
    simp [sym, w419095, v382633, dotProduct]
  have key : ∀ σ : w217432.v050344 (e '' M), (∀ z ∈ S₀, σ.1 (e z) = e z) →
      ∀ K n : ℕ, K ≠ 0 → n ≠ 0 → (∀ b, (2 * K ^ 2) • b ∈ w829584 _ → φ σ (π b) = π b) →
      ∃ (U : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin g)) (d : ℂ), (∀ l ∈ w829584 _, U l ∈ w829584 _) ∧
        (∀ a, K • a ∈ w829584 _ → σ.1 (w385834 Ω (v382633 a)) = d * w385834 Ω (v382633 a)) ∧ ∀ a, n • a ∈ w829584 _ →
          φ σ (π a) = π (U a) ∧ σ.1 (w385834 Ω (v382633 a)) = d * w385834 Ω (v382633 (U a)) ∧
            ∀ b, n • b ∈ w829584 _ → σ.1 (ex (w419095 a b)) = ex (w419095 (U a) (U b)) := fun σ h₁ K n K0 n0 h₃ => by
    obtain ⟨U, d, u₁, w188269⟩ := law σ h₁ (n * (2 * K ^ 2)) (by positivity)
    obtain ⟨U', v₁, v₂⟩ := w681900 u₁
    have u₃ : ∀ a, (n * (2 * K ^ 2)) • a ∈ w829584 _ → φ σ (π a) = π (U' a) := fun a ha => by
      rw [hπ, hπ, v₁, (w188269 _ (w871522.2 ha)).1]
    have up : ∀ {c : ℕ} {a : w811617 (Fin g)}, c ∣ n * (2 * K ^ 2) → c • a ∈ w829584 _ →
        (n * (2 * K ^ 2)) • a ∈ w829584 _ := fun ⟨x, hx⟩ ha => by
      rw [hx, mul_comm, mul_smul]
      exact nsmul_mem ha _
    refine ⟨U', d, v₂, fun a ha => ?_, fun a ha => ⟨u₃ a (up (dvd_mul_right _ _) ha),
      v₁ a ▸ (w188269 _ (w871522.2 (up (dvd_mul_right _ _) ha))).2.1, fun b hb => ?_⟩⟩
    · rw [(w188269 _ (w871522.2 (up ⟨n * 2 * K, by ring⟩ ha))).2.1, ← v₁,
        w709260 h.sg K0 (fun b hb => ?_) ha]
      refine w959501.1 (k₁ (AddMonoidHom.mem_ker.2 ?_))
      rw [← hπ, map_sub, ← u₃ b (up (dvd_mul_left _ _) hb), h₃ b hb, sub_self]
    · rw [← w081994, ← w081994, v₁, v₁]
      exact (w188269 _ (w871522.2 (up (dvd_mul_right _ _) ha))).2.2 _
        (w871522.2 (up (dvd_mul_right _ _) hb))
  have triv : ∀ σ : w217432.v050344 (e '' M), (∀ z, σ.1 (e z) = e z) → ∀ a, φ σ (π a) = π a :=
    fun σ hσ a => by
      obtain ⟨n, n0, hn⟩ := w663529.w876982 a
      obtain ⟨S, hS⟩ := w573300 h n0
      exact hS σ (fun z _ => hσ z) a hn
  obtain ⟨x₀, x1, w838305⟩ := w602049.exists_mem_open (isOpen_ne_fun h.sg.w499379.v887515
    continuous_const) (Function.ne_iff.1 h.sg.w202960)
  obtain ⟨a₀, rfl⟩ := w663529.w831424 x1
  replace w838305 : w385834 Ω (v382633 a₀) ≠ 0 := w838305
  obtain ⟨n₀, n0, hn⟩ := w663529.w876982 a₀
  choose θ hθ using fun a : w811617 (Fin g) => w480347 e (x := w385834 Ω (v382633 a) / w385834 Ω (v382633 a₀)) fun σ hσ => by
    obtain ⟨k, w450000, hk⟩ := w663529.w876982 a
    let σ' : w217432.v050344 (e '' M) := ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ z⟩
    obtain ⟨U, d, -, u, -⟩ := key σ' (fun z _ => hσ z) (k * n₀) 1 (mul_ne_zero w450000 n0) one_ne_zero
      fun b _ => triv σ' hσ b
    have w456038 : σ _ = _ := u a (by rw [mul_comm, mul_smul]; exact nsmul_mem hk _)
    have w475049 : σ _ = _ := u a₀ (by rw [mul_smul]; exact nsmul_mem hn _)
    have d0 : d ≠ 0 := fun c => (map_ne_zero σ).2 w838305 (by rw [w475049, c, zero_mul])
    rw [map_div₀, w456038, w475049, mul_div_mul_left _ _ d0]
  choose E hE using fun t : ℚ => w730007 e (x := ex t)
    (let _ := e.toAlgebra; (w561525.w683075 t).tower_top w340002)
  obtain ⟨S, hS⟩ := w573300 h (n := 2 * n₀ ^ 2) (by positivity)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ((S₀ ∪ S : Finset w340002) : Set w340002)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨M', _, le, hM⟩ : ∃ (M' : w870640) (_ : NumberField M'), M ≤ M' ∧ ∀ z ∈ S₀ ∪ S, z ∈ M' :=
    ⟨M ⊔ IntermediateField.adjoin ℚ ((S₀ ∪ S : Finset w340002) : Set w340002), ⟨⟩, le_sup_left, fun z hz =>
      (le_sup_right : _ ≤ M ⊔ _) (IntermediateField.subset_adjoin _ _ hz)⟩
  choose s hs using fun γ : v419327 M' => show ∃ σ : w217432.v050344 (e '' M), ∀ z, σ.1 (e z) = e (γ.1 z) by
    obtain ⟨σ, hσ⟩ := w944604 e γ.1
    exact ⟨⟨σ, by rintro _ ⟨z, hz, rfl⟩; rw [hσ, γ.2 z (le hz)]⟩, hσ⟩
  have ind : ∀ (σ σ' : w217432.v050344 (e '' M)), (∀ z, σ.1 (e z) = σ'.1 (e z)) →
      ∀ a, φ σ (π a) = φ σ' (π a) := fun σ σ' q a => by
    have := triv (σ'⁻¹ * σ) (fun z => by
      change σ'.1.symm (σ.1 (e z)) = _
      rw [q, RingEquiv.symm_apply_apply]) a
    conv_rhs => rw [← this, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  have lw : ∀ (γ : v419327 M') (N : ℕ), N ≠ 0 → ∃ U, w140551 E θ γ.1 N U ∧
      ∀ a : w811617 (Fin g), N • a ∈ w829584 _ → φ (s γ) (π a) = π (U a) := fun γ N w314287 => by
    obtain ⟨U, d, u₁, w188269, u₃⟩ := key (s γ)
      (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_left _ hz))]) n₀ N n0 w314287
      fun b hb => hS _ (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_right _ hz))]) b hb
    have d0 : d ≠ 0 := fun c => (map_ne_zero (s γ).1).2 w838305 (by rw [w188269 a₀ hn, c, zero_mul])
    refine ⟨U, ⟨u₁, fun a ha => ⟨e.injective ?_, fun b hb => e.injective ?_⟩⟩,
      fun a ha => (u₃ a ha).1⟩
    · rw [← hs, hθ, hθ, map_div₀, (u₃ a ha).2.1, w188269 a₀ hn, mul_div_mul_left _ _ d0]
    · rw [← hs, hE, hE]
      exact (u₃ a ha).2.2 b hb
  have ex' : ∀ (γ : v419327 M') a, ∃ a', φ (s γ) (π a) = π a' ∧ (a ∈ w829584 _ → a' ∈ w829584 _) := fun γ a => by
    obtain ⟨N, w314287, hN⟩ := w663529.w876982 a
    obtain ⟨U, u1, w780697⟩ := lw γ N w314287
    exact ⟨U a, w780697 a hN, u1.1 a⟩
  let α : v419327 M' → π.range →+ π.range := fun γ =>
    ((φ (s γ)).toAddMonoidHom.comp π.range.subtype).codRestrict _ (by
      rintro ⟨_, a, rfl⟩
      obtain ⟨a', q, -⟩ := ex' γ a
      exact ⟨a', q.symm⟩)
  obtain ⟨Φ, hΦ⟩ := w673792 (L := w829584 (Fin g)) π.rangeRestrict
    (fun a ha => w959501.1 (k₁ (congrArg Subtype.val ha :))) α
    (by
      rintro ⟨_, a, rfl⟩
      exact Subtype.ext (triv _ (hs 1) a))
    (by
      rintro γ γ' ⟨_, a, rfl⟩
      refine Subtype.ext ((ind _ (s γ * s γ') (fun z => ?_) a).trans (by rw [map_mul]; rfl))
      change _ = (s γ).1 ((s γ').1 _)
      rw [hs, hs, hs]
      rfl)
    fun γ a => (ex' γ a).imp fun a' q => ⟨Subtype.ext q.1, q.2⟩
  replace hΦ : ∀ γ (a a' : w811617 (Fin g)), φ (s γ) (π a) = π a' → Φ γ a = a' :=
    fun γ a a' q => hΦ γ a a' (Subtype.ext q)
  refine ⟨_, E, θ, M', inferInstance, Φ, le, w838305, ⟨h.sg, hE, fun a => by
    rw [hθ, mul_div_cancel₀ _ w838305]⟩, ⟨fun γ N w314287 => (lw γ N w314287).imp fun U u =>
      ⟨u.1, fun a ha => hΦ γ a _ (u.2 a ha)⟩, fun N w314287 => ?_⟩, fun γ σ q a a' c =>
      hΦ γ a a' ((ind _ σ (fun z => by rw [hs, q]) a).trans c)⟩
  obtain ⟨Z, w512847⟩ := w573300 h w314287
  refine ⟨Z, fun γ q y hy => ?_⟩
  induction y using QuotientAddGroup.induction_on with | H a => ?_
  exact hΦ γ a a (w512847 _ (fun z hz => by rw [hs, q z hz]) a
    ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy))

end w892023.J
