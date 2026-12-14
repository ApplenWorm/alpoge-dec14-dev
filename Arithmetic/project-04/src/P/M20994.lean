import P.M63038
import P.M26024
import P.M31416
import P.M99418
set_option autoImplicit false
namespace w258468.w329800.S
open MvPolynomial Set
theorem w039537 {k L W σ : Type} [Field k] [Field L] [Field W] [Algebra k L] [Algebra k W] {w : Option σ → W} {r : Option σ → L} {R : MvPolynomial (Option σ) k}
    (h : ∀ P, aeval w P = 0 ↔ R ∣ P) (p : Prime R) (i : AlgebraicIndependent k fun s => r (some s)) (y : aeval r R = 0) (P : MvPolynomial (Option σ) k) : aeval r P = 0 ↔ aeval w P = 0 := by
  obtain ⟨Q, -, -, w087246, w105579⟩ := w803620.w465195.w596128 r i R p.ne_zero y
  refine ⟨fun u => (h P).2 (((p.irreducible.dvd_iff.1 (w105579 R y)).resolve_left fun v => (v.map (aeval r)).ne_zero w087246).dvd.trans (w105579 P u)), fun u => ?_⟩
  obtain ⟨S, rfl⟩ := (h P).1 u
  rw [map_mul, y, zero_mul]
theorem v401834 (w534013 : w258468.S.w465822) (w613083 : w258468.S.w665212) (w471864 : w258468.S.w803537) (w676138 : w803620.w846000) : w258468.S.TM := by
  intro va mp w684822 k L _ _ _ _ _ N δ X ξ w144888 id top
  refine ⟨w684822 va k L N δ X ξ w144888 id top, fun W _ _ gt => ?_⟩
  classical
  obtain e | ⟨⟨j₀⟩⟩ := isEmpty_or_nonempty (W →ₐ[k] L)
  · exact ((ENat.card_eq_zero_iff_empty _).2 e).trans_le zero_le
  have fg := w803620.w023148.v704198 top
  have := mp k L W fg gt
  obtain ⟨d, w225860, w, tb, w731930, h⟩ := w471864 va k L N δ X ξ w144888 id top W gt ⟨j₀⟩
  obtain ⟨c, w382967⟩ : ∃ c, (δ + 2) ^ 2 ^ (N + 16) = c := ⟨_, rfl⟩
  obtain ⟨n1, w570428⟩ := v558972 w225860 w382967
  refine le_trans ?_ (Nat.cast_le.2 w570428)
  rw [w382967] at h
  clear w570428 w382967
  choose a b a1 w747348 w277002 e using h
  have w626790 : ∀ (j : W →ₐ[k] L) (P : MvPolynomial (Option (Fin d)) k), aeval (fun o => j (w o)) P = 0 ↔ aeval w P = 0 := fun j P => by rw [← comp_aeval_apply, map_eq_zero]
  have w173738 : ¬ AlgebraicIndependent k w := fun q => (AlgebraicIndependent.option_iff.1
    ((_root_.funext fun o => by cases o <;> rfl : w = fun o : Option (Fin d) => o.elim (w none) (w ∘ some)) ▸ q :)).2 (tb.isAlgebraic.1 _)
  have w465623 : ∀ j : W →ₐ[k] L, AlgebraicIndependent k fun s => j (w (some s)) := fun j => tb.1.map' j.injective
  have r := w613083 k L N δ X ξ w144888 id top c n1 (Fin d) (a j₀) (b j₀) (a1 j₀) (w747348 j₀)
  rw [← (_root_.funext (e j₀) : (fun o => j₀ (w o)) = _)] at r
  obtain ⟨R, r1, -, r2⟩ := r (w465623 j₀) fun q => w173738 (.of_comp j₀ q)
  have w080042 : ∀ P, aeval w P = 0 ↔ R ∣ P := fun P => (w626790 j₀ P).symm.trans ((SetLike.ext_iff.1 r1 P).trans Ideal.mem_span_singleton)
  have w575353 : R ≠ 0 := fun q => w173738 (algebraicIndependent_iff.2 fun P z => zero_dvd_iff.1 (q ▸ (w080042 P).1 z))
  have w460362 : Prime R := (Ideal.span_singleton_prime w575353).1 (r1 ▸ (RingHom.ker_isPrime _ : (w955610.w001567 k fun o => j₀ (w o)).IsPrime))
  obtain ⟨β, hβ⟩ : ∃ β : (Fin N → Fin (c + 1)) → L, ∀ a : MvPolynomial (Fin N) k, a.totalDegree ≤ c → ∃ t : _ → k, ∑ l, t l • β l = aeval ξ a := ⟨_, v454453 ξ⟩
  have : ∀ j : W →ₐ[k] L, ∃ p : Option (Option (Fin d)) × (Fin N → Fin (c + 1)) → k, ev p (w384715 β none) ≠ 0 ∧ ∀ o, ev p (w384715 β (some o)) / ev p (w384715 β none) = j (w o) := fun j => by
    choose t ht using fun o => hβ _ (a1 j o)
    obtain ⟨u, hu⟩ := hβ _ (w747348 j)
    refine ⟨fun q => q.1.elim u t q.2, ?_, fun o => ?_⟩
    · rw [w889090]
      exact hu.trans_ne (w277002 j)
    · rw [w889090, w889090, e, ← ht, ← hu]
      rfl
  choose p p0 hp using this
  obtain ⟨H, h1, h2⟩ := hom R r2 (w384715 β) (w845960 β)
  obtain ⟨T, t1, t2⟩ := w884758 k fun _ : Unit => H
  obtain ⟨𝒵, w617143, w020316, w209388⟩ := w534013 k _ _ T fun A m => (t1 A m).elim fun _ l => l.trans h1
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Fintype.card_fin] at w617143
  choose Z m1 w066881 using fun j => mem_sUnion.1 (w020316.ge ((t2 (p j)).1 fun _ => (h2 _ (p0 j)).2 (by
    rw [_root_.funext (hp j)]
    exact (w626790 j R).2 ((w080042 R).2 dvd_rfl))))
  refine (ENat.card_le_card_of_injective (f := fun j => (⟨Z j, m1 j⟩ : 𝒵)) fun j j' q => ?_).trans w617143
  obtain ⟨κ, _, z, w317680⟩ := w410187 fg (w465623 j)
  obtain ⟨D, w357546, -⟩ := (w676138 k L fg _ _ w317680).1
  obtain ⟨g, hg⟩ := v122109 β (w := w) (w209388 _ (m1 j)) (fun x m n i => w620623 w w731930 _
    (w039537 (r := fun o => ev x (w384715 β (some o)) / ev x (w384715 β none)) w080042 w460362 i ((h2 _ n).1 ((t2 x).2 (w020316.le (mem_sUnion.2 ⟨_, m1 j, m⟩)) ())))) (w066881 j) (p0 j) (fun s => D (.inl s)) fun s t => by
      rw [hp]
      exact (w357546.dual (.inl s) (.inl t)).trans (if_congr Sum.inl_injective.eq_iff rfl rfl)
  have u : ∀ i : W →ₐ[k] L, p i ∈ Z j → ∀ o, i (w o) = g (w o) := fun i m o => by rw [← hp, hg _ m, mul_div_cancel_right₀ _ (p0 i)]
  refine AlgHom.ext fun x => ?_
  obtain ⟨s, t, rfl⟩ := (IntermediateField.mem_adjoin_range_iff k w x).1 (w731930.ge trivial)
  rw [map_div₀, map_div₀, comp_aeval_apply, comp_aeval_apply, comp_aeval_apply, comp_aeval_apply, _root_.funext (u j (w066881 j)),
    _root_.funext (u j' ((congrArg Subtype.val q : Z j = Z j').ge (w066881 j')))]
end w258468.w329800.S
