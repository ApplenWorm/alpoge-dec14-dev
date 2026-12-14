import P.M11232
import P.M06740

set_option autoImplicit false
noncomputable section
open IntermediateField GT w955610 w740347.w196953.J Submodule Set w803620 w803620.w603980
open w848704 (w687479)

namespace w675311.K.w149378

theorem v036057 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {s w b J x p : Γ} {j m : ℕ} (w579066 : 0 < w) (w247127 : w ≤ 1) (l : j ≤ m)
    (q : s * w ^ j ≤ b * (J * x) ^ m) (h : x * p ≤ w) : s * p ^ m ≤ b * J ^ m := by
  refine le_of_mul_le_mul_right ?_ (pow_pos w579066 m)
  calc s * p ^ m * w ^ m ≤ s * p ^ m * w ^ j := mul_le_mul' le_rfl (pow_le_pow_right_of_le_one' w247127 l)
    _ = s * w ^ j * p ^ m := mul_right_comm _ _ _
    _ ≤ b * (J * x) ^ m * p ^ m := mul_le_mul' q le_rfl
    _ = b * J ^ m * (x * p) ^ m := by simp only [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul' le_rfl (pow_le_pow_left' h m)

variable {k Ω R L τ κ : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] {t : τ → Ω} {D₀ : τ → Derivation k Ω Ω} {y : κ → R} {D : κ → Derivation Ω R R}

theorem w596958 (w676138 : w803620.w846000) (w102785 : w803620.w866873) (rel : w803620.w243048) (pow : w803620.w896348) (diag : w966937) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
    (w442252 : w387038 t D₀) (w971688 : w387038 y D) (w281695 : v775441 Ω R) {O : ValuationSubring R} {u : τ → Ω} {w : κ → R} {i₀ : τ}
    (hd : w220459 k O (Sum.elim (algebraMap Ω R ∘ u) w) (.inl i₀)) (w753228 : IsTranscendenceBasis k u) (w731930 : IsTranscendenceBasis Ω w) {n : ℕ}
    {ι : Fin (n + 1) → R →ₐ[Ω] L} (P : v499093 ι) {A : Type} [Fintype A] {a : A → Ω} {φ : A → Fin (n + 1) → R} {m c l : ℕ} {b : Fin l → Ω}
    {ν : w236054 Ω R} (good : w122644 k ν t y ι m c b (∑ J, a J • ∏ i, ι i (φ J i))) {β p : Ω}
    (hβ : ht b (O.comap (algebraMap Ω R)) ≤ (O.comap (algebraMap Ω R)).valuation β) (hp : p = u i₀) :
    (∑ J, a J • ∏ i, φ J i) * algebraMap Ω R p ^ m / (algebraMap Ω R β ^ c * (algebraMap Ω R (w707046 D₀ u) * w707046 D w ^ (n + 1)) ^ m) ∈ O := by
  have := w684624 k Ω
  obtain ⟨w015127, w338389⟩ := v099498 w676138 w442252.fg w753228
  obtain ⟨w601201, w665339⟩ := v099498 w676138 w971688.fg w731930
  have w271445 := (w874362 w676138 w442252 w338389).1
  have w630743 := (w874362 w676138 w971688 w665339).1
  obtain ⟨fL, -, -, tb, -⟩ := pow.2 Ω R w971688.fg w281695 L _ ι P
  have w331580 := v021549.trans w442252.fg fL
  obtain ⟨E, w864189⟩ := v099498 w676138 fL (tb κ y w971688.tb)
  obtain ⟨w764856, w900527⟩ := v099498 w676138 w331580 (w398686 w442252.tb w864189.tb)
  obtain ⟨D₁, f₁⟩ := v099498 w676138 w331580 (w398686 w753228 (tb κ w w731930))
  obtain ⟨d1, -⟩ := diag k Ω R τ κ u w w601201 w442252.fg w753228 w665339 w281695 O i₀ hd n L ι P
  have e := w883369 (fun _ => AlgHom.id Ω R) a φ p β (w707046 D₀ u) (w707046 D w) m c
  simp only [AlgHom.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [← e]
  refine d1 A _ fun O' w494166 => ?_
  obtain ⟨w726233, -, ⟨ϖ, un⟩, -, le, -⟩ := w102785 k L w331580 _ O' _ _ w494166.1
  obtain ⟨x, hx, q⟩ := good w764856 w900527 O' w726233 ϖ un
  have hb := w373444 (algebraMap Ω L) (O' := O') (by
    ext s
    rw [← w494166.2 0]
    simp) hβ
  have w277002 : algebraMap Ω L β ≠ 0 := O'.valuation.pos_iff.1 ((w414510 _ _).trans_le hb)
  have hx1 : O'.valuation (w707046 D₁ x * algebraMap Ω L p) ≤ O'.valuation ϖ := un.2.2 _ (hp ▸ (le D₁ f₁ x).2 hx)
  rw [(w874362 w676138 w900527 f₁).2 x, w683382 rel w442252 w864189 w900527, w857491 w971688 ι w864189, map_mul, map_pow, map_mul] at q
  rw [w883369, w093269 _ (mul_ne_zero (pow_ne_zero _ w277002) (pow_ne_zero _ (mul_ne_zero ((map_ne_zero _).2 w271445)
    (Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero _).2 w630743)))), map_mul, map_mul, map_pow, map_pow, map_pow]
  rw [map_mul] at hx1
  exact v036057 (O'.valuation.pos_iff.2 un.1) un.2.1.le (Nat.sub_le _ _)
    (q.trans (mul_le_mul' (pow_le_pow_left' hb c) le_rfl)) hx1

omit [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [CharZero k] in
theorem v048702 {O : ValuationSubring R} {u : κ → R} {i : κ} (h : w220459 k O u i) (e : τ ≃ κ) : w220459 k O (u ∘ e) (e.symm i) :=
  ⟨h.1.comp_equiv e, by simpa using h.2.1, fun P n v => by
    classical
    rw [← MvPolynomial.aeval_rename]
    refine h.2.2 _ (fun z => n (MvPolynomial.rename_injective _ e.injective (z.trans (map_zero _).symm))) fun m => v ?_
    obtain ⟨j, a, rfl⟩ := MvPolynomial.mem_vars_rename _ _ m
    simpa using a⟩

end w675311.K.w149378

namespace w675311.K
open w149378

theorem w429250 : w914356 → w604403 → w271666 → w966937 → v810778 := by
  intro o w415444 dg w015032 Ω R _ _ _ _ _ _ d r q t z D y μ fg tb w357546 ge w557745 w774495
  classical
  have := w684624 w687479 Ω
  obtain ⟨ν, w419095, n1, w570428⟩ := w415444 Ω R d r q t z D y μ fg tb w357546 ge w557745 w774495
  obtain ⟨m, m0, c, l, r', b, ψ, hψ, H⟩ := o.w368393 Ω R _ _ t z D ν fg tb w357546 ge w419095
  obtain ⟨l', b', hb'⟩ := dg Ω R d r q t z D y μ fg tb w357546 ge w557745 w774495 l r' b ψ
  obtain ⟨D₀, f₀⟩ := v099498 o.w676138 fg tb
  have w331580 := v021549.trans fg w357546.fg
  have key : ∀ O : ValuationSubring R, ∃ γ ≠ (0 : R), ∀ (n : ℕ) (u : Fin n → R) i, w220459 w687479 O u i → ¬ Over Ω O →
      ∀ s, w225957 w687479 Ω R (Fin (s + 1)) fun _ _ _ _ _ ι => ∀ a : (Fin (s + 1) → Fin r') → Ω,
        w122644 w687479 ν t z ι m c b (∑ J, a J • ∏ i, ι i (ψ (J i))) →
          w588642 D O (m * (s + 1)) (∑ J, a J • ∏ i, ψ (J i)) (O.valuation γ) := fun O => by
    by_cases h : (∃ (n : ℕ) (u : Fin n → R) (i : Fin n), w220459 w687479 O u i) ∧ ¬ Over Ω O
    swap
    · exact ⟨1, one_ne_zero, fun n u i a b => (h ⟨⟨n, u, i, a⟩, b⟩).elim⟩
    obtain ⟨⟨n, v, i, w573381⟩, no⟩ := h
    obtain ⟨e⟩ := Cardinal.eq.1 ((w398686 tb w357546.tb).cardinalMk_eq w573381.1)
    obtain ⟨u, w, i₀, hd, hd₀, w411366, w731930⟩ := (o.w410916 w687479 Ω R w331580 _ _ t _ O _ tb (v048702 w573381 e)).resolve_left no
    obtain ⟨β, -, w277002, eβ⟩ := w549013 b (O.comap (algebraMap Ω R))
    obtain ⟨w015127, w338389⟩ := v099498 o.w676138 fg hd₀.1
    obtain ⟨w601201, w665339⟩ := v099498 o.w676138 w357546.fg w731930
    have w271445 := (map_ne_zero (algebraMap Ω R)).2 (w874362 o.w676138 f₀ w338389).1
    have w630743 := (w874362 o.w676138 w357546 w665339).1
    have w747348 := (map_ne_zero (algebraMap Ω R)).2 w277002
    have p0 := (map_ne_zero (algebraMap Ω R)).2 w411366.1
    refine ⟨algebraMap Ω R β ^ c * algebraMap Ω R (w707046 D₀ u) ^ m / algebraMap Ω R (u i₀) ^ m, by positivity,
      fun _ _ _ _ _ s L _ _ _ _ ι P a g => ⟨w, fun j => (o.w102785 w687479 R w331580 _ O _ _ hd).2.1 (.inr j), ?_⟩⟩
    have := w596958 o.w676138 o.w102785 o.rel o.pow w015032 f₀ w357546 ge hd hd₀.1 w731930 P g eβ.ge rfl
    rw [← map_pow O.valuation, ← map_mul, ← w093269 _ (by positivity)]
    convert this using 1
    rw [mul_pow, ← pow_mul, mul_comm (s + 1)]
    field_simp
  choose γ w586492 hγ using key
  refine ⟨m, m0, l' + r, Fin.append b' z, fun O => if ∀ i, Fin.append b' z i ∈ O then 1 else γ O, fun O => ⟨?_, fun h => ite_eq_left h⟩,
    fun s => ?_⟩
  · beta_reduce
    split_ifs
    exacts [one_ne_zero, w586492 O]
  obtain ⟨L, _, _, ι, P⟩ := o.pow.1 Ω R w357546.fg (Fin (s + 1))
  let _ : Algebra w687479 L := ((algebraMap Ω L).comp (algebraMap w687479 Ω)).toAlgebra
  have : IsScalarTower w687479 Ω L := .of_algebraMap_eq' rfl
  obtain ⟨a, good, ne⟩ := H _ L ι P
  refine ⟨_, ne, ?_, fun O n u i hd no => ?_⟩
  · have w320304 := o.w706332 Ω R w357546.fg _ z D w357546 μ
    obtain ⟨U, hU⟩ := (w320304 (m * (s + 1)) fun _ => 1).1
    have pr : ∀ (n : ℕ) (J : Fin (n + 1) → Fin r'), w141995 D μ (m * (n + 1)) (fun _ => 1) (∏ i, ψ (J i)) := fun n => by
      have one : ∀ j, w141995 D μ m (fun _ => 1) (ψ j) := fun j O w726233 => n1 O w726233 ▸ hψ j O w726233
      induction n with
      | zero => exact fun J => by simpa using one (J 0)
      | succ n ih =>
        intro J
        rw [Fin.prod_univ_castSucc, mul_add_one]
        simpa only [mul_one] using ((w320304 _ _).2.2 _ (ih fun i => J i.castSucc)).1 _ _ _ (one (J (Fin.last _)))
    exact (hU _).1 (sum_mem fun J _ => U.smul_mem _ ((hU _).2 (pr s J)))
  beta_reduce
  split_ifs with h
  swap
  · exact hγ O n u i hd no s L ι P a good
  obtain ⟨fL, -, -, w995763, -⟩ := o.pow.2 Ω R w357546.fg ge L _ ι P
  obtain ⟨w764856, w900527⟩ := v099498 o.w676138 (v021549.trans fg fL) (w398686 tb (w995763 _ z w357546.tb))
  have mem := hb' m s L ι P a w764856 w900527 (fun O' w726233 h1 h2 => by
    have := w726233.1
    obtain ⟨ϖ, ir⟩ := IsDiscreteValuationRing.exists_irreducible O'
    have un : w369767 O' ϖ := ⟨fun e => ir.ne_zero (Subtype.ext e), (O'.valuation_lt_one_iff ϖ).1 ir.not_isUnit, fun x hx => by
      have m := (O'.valuation_lt_one_iff ⟨x, (O'.valuation_le_one_iff x).1 hx.le⟩).2 hx
      rw [ir.maximalIdeal_eq, Ideal.mem_span_singleton'] at m
      exact (O'.valuation_le_iff _ _).2 (m.imp fun _ e => congrArg Subtype.val e)⟩
    have := good w764856 w900527 O' w726233 ϖ un
    rw [w570428 _ L ι O' h2, ceilDiv_one, Nat.sub_self, pow_zero, mul_one] at this
    exact this.mono (pow_le_one' (w161048 le_rfl fun i => (O'.valuation_le_one_iff _).2 (h1 i)) c)) O
    (o.w102785 w687479 R w331580 _ O _ _ hd).1.2 fun i => by simpa using h (Fin.castAdd r i)
  have w630743 : w707046 D z = 1 := by
    rw [w707046, ← Matrix.det_one (n := Fin r)]
    exact congrArg _ (Matrix.ext fun a b => (w357546.dual a b).trans Matrix.one_apply.symm)
  exact ⟨z, fun i => by simpa using h (Fin.natAdd l' i), by simpa [w630743] using mem⟩

end w675311.K
