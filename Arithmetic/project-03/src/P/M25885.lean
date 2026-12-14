module
public import P.M13433
public import P.M54223

@[expose] public section

noncomputable section

open NumberField Module
open w439130.V.w618655

namespace w439130.w250134.w453766

private theorem w185783 {d c : ℕ} (hc : 1 ≤ c) : w899883 0 d c := by
  intro K _ _ _ E _ _ _ _ _ hE N M _ _
  have hD := w549026 K
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hp : (1 : ℝ) ≤ ((discr K).natAbs : ℝ) ^ c := one_le_pow₀ hD
  have h1 : (1 : ℝ) ≤ c * ((discr K).natAbs : ℝ) ^ c := by nlinarith
  refine ⟨Fin 0, inferInstance, Module.finBasisOfFinrankEq K E hE, fun _ => 1, 1, 1,
    ⟨fun a => a.elim0, fun a => a.elim0, le_rfl, fun _ _ a => a.elim0, fun a => a.elim0,
      fun a => a.elim0⟩, le_rfl, ?_, h1⟩
  simpa using h1

private theorem w872842 {G : ℕ → ℕ} (hG : w767388 G) {b d : ℕ} (hd : d ≤ b) :
    ∀ m, m ≤ b → w899883 m d (G^[18 * m + 1] b) := by
  intro m
  induction m with
  | zero => intro _; exact w185783 (hG.v207317 (i := 0))
  | succ m ih =>
    intro hm
    have h := ih (by omega)
    have h' := h.v639272 hG (hG.v558824 _ (by omega)) (hG.v558824 _ hd)
    have he : 18 * (m + 1) + 1 = 18 + (18 * m + 1) := by ring
    rwa [he, Function.iterate_add_apply]

private theorem w483371 {D : ℝ} (hD : 1 ≤ D) {a c : ℕ} (h : a ≤ c) :
    (a : ℝ) * D ^ a ≤ (c : ℝ) * D ^ c :=
  mul_le_mul (by exact_mod_cast h) (pow_le_pow_right₀ hD h) (by positivity) (by positivity)

private theorem w712023 {G : ℕ → ℕ} (hG : w767388 G) {b m : ℕ} (hm : m ≤ b) :
    (G^[18 * m + 1] b) ^ 2 + 2 * G^[18 * m + 1] b ≤ w126701 G b := by
  set c₀ := G^[18 * m + 1] b
  have h1 : (c₀ + 1) ^ 2 ≤ G^[0 + 1] c₀ :=
    hG.w738684 (by simp) (by simp)
  have h2 : (c₀ + 1) ^ 2 ≤ G^[18 * m + 2] b := by
    have := hG.w274797 (j := 1) (i := 18 * m + 1) (b := b) h1
    rwa [show 1 + (18 * m + 1) = 18 * m + 2 by ring] at this
  have w643135 : 18 ≤ G^[2] b := hG.v764192 (i := 0) (by norm_num)
  have w304552 : m ≤ G^[2] b := hG.v558824 2 hm
  have h3 : 18 * m ≤ G^[3] b := hG.v904578 w643135 w304552
  have h4 : 18 * m + 2 ≤ G^[4] b := hG.v707039 (hG.up h3 (by omega)) (hG.v764192 (i := 1) (by norm_num))
  have h5 : G^[18 * m + 2] b ≤ w126701 G b := hG.w519721 (hG.up h4 (by omega))
  nlinarith
theorem w453585 {G : ℕ → ℕ} (hG : w767388 G) {b : ℕ} {K : Type} [Field K] [NumberField K] {E : Type}
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Module (𝓞 K) E] [IsScalarTower (𝓞 K) K E]
    (hd : finrank ℚ K ≤ b) (hm : finrank K E ≤ b) (N : w613020 K E) {M : Submodule (𝓞 K) E} (hM : M.FG)
    (w477261 : Submodule.span K (M : Set E) = ⊤) :
    ∃ (u : Basis (Fin (finrank K E)) K E) (lam : Fin (finrank K E) → ℝ) (N₀ : ℕ) (C : ℝ),
      (∀ a, u a ∈ M) ∧ 0 < N₀ ∧ (∀ s ∈ M, ∀ a, IsIntegral ℤ ((N₀ : K) * u.repr s a)) ∧
      (∀ a w, N.toFun w (u a) ≤ lam a) ∧ (∀ a w s, w (u.repr s a) * lam a ≤ C * N.toFun w s) ∧
      (N₀ : ℝ) ≤ (w126701 G b : ℕ) * ((discr K).natAbs : ℝ) ^ w126701 G b ∧
      C ≤ (w126701 G b : ℕ) * ((discr K).natAbs : ℝ) ^ w126701 G b := by
  have hD := w549026 K
  obtain ⟨ι, hι, v, lam, N₀, C, w418967, w821773, hN₀, hC⟩ :=
    w872842 hG hd (finrank K E) hm K rfl E rfl N M hM w477261
  obtain ⟨w230514, w605702, w882835, hint, w700477, w637352⟩ := w418967
  have hcard : Fintype.card ι = finrank K E := (Module.finrank_eq_card_basis v).symm
  let e : ι ≃ Fin (finrank K E) := Fintype.equivFinOfCardEq hcard
  set c₀ := G^[18 * finrank K E + 1] b
  set D : ℝ := ((discr K).natAbs : ℝ)
  have w513829 := w712023 hG hm
  have w619423 : ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) * D ^ (c₀ ^ 2 + 2 * c₀) ≤ (w126701 G b : ℕ) * D ^ w126701 G b :=
    w483371 hD w513829
  have w740289 : (c₀ : ℝ) * D ^ c₀ ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) * D ^ (c₀ ^ 2 + 2 * c₀) :=
    w483371 hD (by nlinarith)
  have w819175 : (0 : ℝ) ≤ C := by linarith
  refine ⟨v.reindex e, fun a => C * lam (e.symm a), N₀, C ^ 2, fun a => ?_, by omega, fun s hs a => ?_,
    fun a w => ?_, fun a w s => ?_, le_trans hN₀ (w740289.trans w619423), ?_⟩
  · rw [Basis.reindex_apply]; exact w230514 _
  · rw [Basis.repr_reindex_apply]; exact hint s hs _
  · rw [Basis.reindex_apply]; exact (w700477 _ w).2
  · rw [Basis.repr_reindex_apply]
    have h := w637352 (e.symm a) w s
    rw [le_div_iff₀ (w605702 (e.symm a))] at h
    calc w (v.repr s (e.symm a)) * (C * lam (e.symm a))
        = C * (w (v.repr s (e.symm a)) * lam (e.symm a)) := by ring
      _ ≤ C * (C * N.toFun w s) := mul_le_mul_of_nonneg_left h w819175
      _ = C ^ 2 * N.toFun w s := by ring
  · have h1 : C ^ 2 ≤ ((c₀ : ℝ) * D ^ c₀) ^ 2 := pow_le_pow_left₀ w819175 hC 2
    have h2 : ((c₀ : ℝ) * D ^ c₀) ^ 2 ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) * D ^ (c₀ ^ 2 + 2 * c₀) := by
      rw [mul_pow, ← pow_mul]
      have h3 : (c₀ : ℝ) ^ 2 ≤ ((c₀ ^ 2 + 2 * c₀ : ℕ) : ℝ) := by push_cast; nlinarith
      have h4 : D ^ (c₀ * 2) ≤ D ^ (c₀ ^ 2 + 2 * c₀) := pow_le_pow_right₀ hD (by nlinarith)
      exact mul_le_mul h3 h4 (by positivity) (by positivity)
    exact h1.trans (h2.trans w619423)

end w439130.w250134.w453766
