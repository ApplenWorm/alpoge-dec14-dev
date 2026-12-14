import P.M41490
set_option autoImplicit false

namespace w258468.w242230.C
open w803620 w803620.w400944 IntermediateField Set w740347.w196953.J w955610 Submodule Filter w803620.w013702.v155653
open w740347.w821864 (w682062 w696482 v035323)
open w848704 (w687479)
theorem w642595 (w102785 : w803620.w866873) (w840570 : w803620.w931621) (lim : w803620.w719631) (hres : w803620.w411425) {L S σ σ' : Type} [Field L] [Field S] [Algebra w687479 L]
    [Algebra w687479 S] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {O : ValuationSubring L} {φ : O →+* S} {i : σ}
    (ε : {j // j ≠ i} ≃ σ') {u : σ → L} {E : σ → Derivation w687479 L L} {w : σ' → S} {Δ : σ' → Derivation w687479 S S} (w592866 : Function.Surjective φ)
    (lo : IsLocalHom φ) (cs : ∀ c : w687479, w583508 φ (algebraMap w687479 L c) (algebraMap w687479 S c)) (f : w387038 u E) (w269440 : w220459 w687479 O u i) (un : w369767 O (u i))
    (hw : ∀ j, w583508 φ (u j.1) (w (ε j))) (f' : w387038 w Δ) {v : σ' → S} {P : MvPolynomial σ' w687479} {A : S} {n r : ℕ} {g η : L} (z : w707046 Δ v ≠ 0)
    (n0 : 0 < n) (w057762 : r % n = 1 % n) {γ : σ' →₀ ℕ} (hγ : γ ∈ P.support) (hg : w583508 φ g ((A * ∏ i, v i) ^ n))
    (hη : w583508 φ (u i * η) ((A * ∏ i, v i) ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ (γ i + 1)) * w707046 Δ v)) :
    ∃ m, w583508 φ (u i * m) (A * w707046 Δ v) ∧ ∀ U, w927134 w687479 U → ∀ β ≠ (0 : L), U.valuation g < U.valuation β ^ n ∨
      U.valuation g ≤ U.valuation β ^ n ∧ w588642 E U 1 η (U.valuation β ^ r) → w588642 E U 1 m (U.valuation β) := by
  obtain ⟨W, red⟩ := w740347.w821864.v144078 (k := w687479)
  have := w510753 f.fg
  have := w510753 f'.fg
  obtain ⟨M, w524152, w113447, -, l⟩ := lim W red L σ u n r _ _ n0 (fg_span_singleton g) (fg_span_singleton η) E f
  obtain ⟨d, w736026, -⟩ := w102785 w687479 L f.fg σ O u i w269440
  have w232236 : ∀ a b, a * b ∈ O → ∀ b' ∈ span w687479 {b}, a * b' ∈ O := fun a b m b' q => by
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 q
    rw [mul_smul_comm, Algebra.smul_def]
    exact mul_mem (d.2 c) m
  have w958869 : ∀ m ∈ M, u i * m ∈ O := fun m q => v798554 w840570 f d w269440 un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [map_inv₀]
    exact one_lt_pow₀ ((one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1) n0.ne', w395834 ⟨u, w736026, ((O.valuation_le_one_iff g).2 hg.1).trans_eq
      (by rw [mul_zero, pow_zero, one_mul])⟩ d.2⟩) m q)
  obtain ⟨N, fN, hN⟩ := w373349 cs w524152 w958869
  have w726247 := hres W red L σ u n r _ _ n0 (fg_span_singleton g) (fg_span_singleton η) S O i φ (w ∘ ε) M w269440 un w592866 lo cs hw w524152
      (fun b q => one_mul b ▸ w232236 1 g (mul_mem (one_mem O) hg.1) b q) (fun b q => by
        obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
        rw [mul_add]
        exact add_mem (w232236 _ _ hη.1 a p) (w958869 a' p')) w113447
  obtain ⟨m, q, e⟩ := (hN _).1 (w129134 (A := A) (h := v) (U := v825352 φ ((u i * ·) '' M)) (G := span w687479 (v825352 φ (span w687479 {g} : Submodule w687479 L)))
    (H := span w687479 (v825352 φ ((u i * ·) '' (span w687479 {η} : Submodule w687479 L)))) red f' fN
    (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, w958869 m q, (congrArg φ (Subtype.ext e)).trans e'⟩)
    (w596916 ε w726247) z n0 w057762 hγ (subset_span ⟨⟨g, hg.1⟩, mem_span_singleton_self g, hg.2⟩)
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩))
  have z0 : ∀ (U : ValuationSubring L) (γ : U.ValueGroup), U.valuation g ≤ γ → w588642 E U (n * 0) g γ := fun U γ x =>
    ⟨0, fun _ => zero_mem U, by rwa [mul_zero, pow_zero, mul_one]⟩
  exact ⟨m, e, fun U w116464 β w564077 x => l U w116464 0 β w564077 (x.imp (fun x => ⟨_, x, w395834 (z0 U _ le_rfl) w116464.2⟩)
    fun x => ⟨w395834 (z0 U _ x.1) w116464.2, w395834 x.2 w116464.2⟩) m q⟩

end w258468.w242230.C
