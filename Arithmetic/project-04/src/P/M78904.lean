import P.M61470
import P.M10301
import P.M88234
set_option autoImplicit false

noncomputable section
namespace w258468.w103225.C
open IntermediateField Set w803620 w258468.C
open w848704 (w687479)
variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {n w m : ℕ} {z : Fin n → K} {D : Fin n → Derivation k K K} {μ : ValuationSubring K → ℕ}

theorem w262274 {U V : Set K} (h : U ⊆ V) (a : w194778 k U) : w194778 k V := w648632.w443571 one_ne_zero (fun g q => (one_mul g).symm ▸ h q) a

theorem mid (w676138 : w803620.w846000) (w988774 : w258468.C.w605964) (w297448 : w258468.C.w364420) (all : w258468.C.w866334) (w323042 : w258468.C.w026154) [Algebra w687479 k] (w357546 : w387038 z D) (w281695 : v775441 k K) (p : ∀ O, 0 < μ O)
    (lw : Lw D μ w) (hm : 2 ^ 2 ^ (n + 12) ≤ m) : w194778 k (w608293 D μ m : Set K) := by
  obtain ⟨w579066, y, g, ty, w586492, h⟩ := lw
  obtain ⟨k₁, K₁, A, fr, f₁, f₂, w815761⟩ := v452872 w687479 w357546.fg w281695 (((finite_range z).union (finite_range y)).insert g)
  have := w684624 w687479 k₁
  obtain ⟨z₁, rfl⟩ : ∃ z₁ : Fin n → K₁, K₁.val ∘ z₁ = z := ⟨fun i => ⟨z i, A _ (.inr (.inl ⟨i, rfl⟩))⟩, rfl⟩
  obtain ⟨y₁, rfl⟩ : ∃ y₁ : Fin n → K₁, K₁.val ∘ y₁ = y := ⟨fun i => ⟨y i, A _ (.inr (.inr ⟨i, rfl⟩))⟩, rfl⟩
  obtain ⟨g₁, rfl⟩ : ∃ g₁ : K₁, K₁.val g₁ = g := ⟨⟨g, A _ (.inl rfl)⟩, rfl⟩
  obtain ⟨D₁, w067913, -⟩ := (w676138 k₁ K₁ f₂ (Fin n) z₁ ((v042171 fr z₁).2 w357546.tb)).1
  obtain ⟨b, w277002, w747348⟩ : ∃ b : Option (Fin n) → K₁, b none = g₁ * 1 ∧ ∀ i, b (some i) = g₁ * y₁ i := ⟨fun o => g₁ * o.elim 1 y₁, rfl, fun _ => rfl⟩
  obtain ⟨kl, up⟩ := (w297448 k₁ k K K₁ K₁.val w815761 fr (Fin n) z₁ D₁ D w067913 w357546).2 _ b μ w w579066 p (by
    rintro (_ | i)
    · rw [w277002, map_mul, map_one]
      exact h 1 (.inl rfl)
    · rw [w747348, map_mul]
      exact h _ (.inr ⟨i, rfl⟩))
  obtain ⟨w379032, mem⟩ := (w988774 k₁ K₁ f₂ (Fin n) z₁ D₁ w067913).2.1 _ b w w579066
  have p₁ : ∀ O, 0 < w841755 D₁ w b O := fun O => one_pos.trans_le (le_max_left _ _)
  obtain ⟨l, w635617, w577564⟩ := all n k₁ K₁ f₂ (Fin n) z₁ D₁ w067913 _ w f₁ False.elim (Fintype.card_fin n) p₁ w379032 ⟨w579066, y₁, g₁, (v042171 fr y₁).2 ty, fun e => w586492 (by rw [e, map_zero]), by
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact w277002 ▸ mem kl none
    · exact w747348 i ▸ mem kl (some i)⟩
  refine w262274 (Submodule.span_le.2 ?_) (w648632.up K₁.val fr.1 (w323042 k₁ K₁ f₂ (Fin n) z₁ D₁ w067913 _ l f₁ p₁ w577564 m (by rw [Fintype.card_fin]; exact v952775 n _ m l rfl w635617 hm)))
  rintro _ ⟨a, q, rfl⟩
  exact up m a q

theorem top (w676138 : w803620.w846000) (w401430 : w803620.w357598) (w988774 : w258468.C.w605964) (w297448 : w258468.C.w364420) (all : w258468.C.w866334) (w323042 : w258468.C.w026154) (w357546 : w387038 z D) (w281695 : v775441 k K) (p : ∀ O, 0 < μ O)
    (w379032 : w049370 k μ) (lw : Lw D μ w) (hm : 2 ^ 2 ^ (n + 12) ≤ m) : w194778 k (w608293 D μ m : Set K) := by
  obtain ⟨w579066, y, G, ty, w400965, hG⟩ := lw
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra w687479 F) := by
    have : Algebra.IsAlgebraic ℚ w687479 := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance, ⟨(IsAlgClosed.lift : w687479 →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := w684624 k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := w401430.2 k K w357546.fg F
  obtain ⟨D', w605472, -⟩ := (w676138 F L (w465195.w077518 j fr.1 w357546.fg) (Fin n) _ ((v042171 fr z).1 w357546.tb)).1
  obtain ⟨ν, p', u⟩ : ∃ ν : ValuationSubring L → ℕ, (∀ O, 0 < ν O) ∧ ∀ m, w608293 D' ν m = Submodule.span F (j '' w608293 D μ m) :=
    ⟨pull μ j.toRingHom, fun O => by
      unfold pull
      split_ifs
      exacts [one_pos, p _], fun m => (w297448 k F L K j w281695 fr (Fin n) z D D' w357546 w605472).1 μ m w379032⟩
  have t := mid (w := w) w676138 w988774 w297448 all w323042 w605472 (w401430.1 k F L K j w357546.fg w281695 fr).1 p' ⟨w579066, j ∘ y, j G, (v042171 fr y).1 ty, (map_ne_zero j).2 w400965, by
      rw [u]
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact Submodule.subset_span ⟨_, hG 1 (.inl rfl), by rw [mul_one, mul_one]⟩
      · exact Submodule.subset_span ⟨_, hG _ (.inr ⟨i, rfl⟩), map_mul j G (y i)⟩⟩ hm
  rw [u] at t
  exact w648632.v105279 j (w401430.1 k F L K j w357546.fg w281695 fr).2.1 t

attribute [local irreducible] w608293
theorem v509008 (w988774 : w258468.C.w605964) (w357546 : w387038 z D) {g : K} : g ∈ w608293 D μ m ↔ w141995 D μ m (fun _ => 1) g := ((w988774 k K w357546.fg (Fin n) z D w357546).1 μ m).1 g

theorem v343061 (w988774 : w258468.C.w605964) (w357546 : w387038 z D) : w258468.w872511.w546738 D μ m = adjoin k {a | ∃ g ∈ w608293 D μ m, ∃ g' ∈ w608293 D μ m, a = g / g'} := by
  simp only [w258468.w872511.w546738, v762676, v509008 w988774 w357546, exists_and_left]

theorem w061407 (w706332 : w803620.w015025) (w357546 : w387038 z D) {a b : K} (p : w141995 D μ 0 (fun _ => 1) a) (q : w141995 D μ 0 (fun _ => 1) b) : w141995 D μ 0 (fun _ => 1) (a * b) := by
  have := ((w706332 k K w357546.fg (Fin n) z D w357546 μ 0 fun _ => 1).2.2 a p).1 0 (fun _ => 1) b q
  rw [add_zero] at this
  exact fun O o π u => (this O o π u).mono (mul_one 1).le

theorem v040221 (w499190 : w803620.w681056) (w706332 : w803620.w015025) (w988774 : w258468.C.w605964) (w357546 : w387038 z D) {T : Finset K} (hT : ∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) (lw : Lw D μ w) :
    ∃ ν v, (∀ O, 0 < ν O) ∧ w049370 k ν ∧ Lw D ν v ∧ ∀ m, w608293 D ν m ≤ w608293 D μ m := by
  obtain ⟨w702372, y, g, ty, w586492, h⟩ := lw
  obtain ⟨v, w579066, G, w400965, hG⟩ := v062926 w706332 w499190 w357546 hT w702372 ty w586492 fun a q => (v509008 w988774 w357546).1 (h a q)
  obtain ⟨ν, w475920⟩ : ∃ ν : ValuationSubring K → ℕ, (fun O => if μ O = 0 then v else μ O) = ν := ⟨_, rfl⟩
  have w456038 : ∀ O, 0 < ν O ∧ (μ O = 0 ∨ ν O = μ O) := fun O => by
    rw [← w475920]
    beta_reduce
    split_ifs with c
    exacts [⟨w579066, .inl c⟩, ⟨Nat.pos_of_ne_zero c, .inr rfl⟩]
  rw [w475920] at hG
  exact ⟨ν, v, fun O => (w456038 O).1, ⟨T, fun O _ c => ((w456038 O).2.resolve_left ((hT O c).trans_ne one_ne_zero)).trans (hT O c)⟩, ⟨w579066, y, G, ty, w400965, fun a q => (v509008 w988774 w357546).2 (hG a q)⟩,
    fun m a q => (v509008 w988774 w357546).2 (((w706332 k K w357546.fg (Fin n) z D w357546 ν m fun _ => 1).2.2 a ((v509008 w988774 w357546).1 q)).2.1 (fun _ => 1) μ
      fun O => ⟨le_rfl, (w456038 O).2.imp_right fun c => ⟨(w456038 O).1, c.le⟩⟩)⟩

theorem low (w706332 : w803620.w015025) (w988774 : w258468.C.w605964) (w357546 : w387038 z D) (w281695 : v775441 k K) (w379032 : w049370 k μ) (al : Algebra.IsAlgebraic (w258468.w872511.w546738 D μ w) K) :
    Lw D μ w ∨ ∀ E : IntermediateField k K, E = ⊤ := by
  rw [v343061 w988774 w357546] at al
  obtain ⟨-, a, -, c⟩ := (w988774 k K w357546.fg (Fin n) z D w357546).1 μ w
  rcases w.eq_zero_or_pos with rfl | w702372
  · exact .inr (triv w281695 al (.inr ⟨a w379032, fun a p b q => (v509008 w988774 w357546).2 (w061407 w706332 w357546 ((v509008 w988774 w357546).1 p) ((v509008 w988774 w357546).1 q))⟩))
  · exact (Classical.em (w608293 D μ w = ⊥)).elim (fun n0 => .inr (triv w281695 al (.inl n0))) fun n0 => .inl (c w702372 n0 al)

theorem w283281 (w676138 : w803620.w846000) (w499190 : w803620.w681056) (w401430 : w803620.w357598) (w706332 : w803620.w015025) (w988774 : w258468.C.w605964) (w297448 : w258468.C.w364420) (all : w258468.C.w866334) (w323042 : w258468.C.w026154) (w357546 : w387038 z D) (w281695 : v775441 k K)
    {T : Finset K} (hT : ∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) (al : Algebra.IsAlgebraic (w258468.w872511.w546738 D μ w) K) (hm : 2 ^ 2 ^ (n + 12) ≤ m) : w258468.w872511.w546738 D μ m = ⊤ := by
  rcases low w706332 w988774 w357546 w281695 ⟨T, fun O _ => hT O⟩ al with lw | t
  · obtain ⟨ν, v, a, b, c, d⟩ := v040221 w499190 w706332 w988774 w357546 hT lw
    have g := w262274 (SetLike.coe_subset_coe.2 (d m)) (top w676138 w401430 w988774 w297448 all w323042 w357546 w281695 a b c hm)
    rw [v343061 w988774 w357546]
    simpa only [w194778, SetLike.mem_coe] using g
  · exact t _

omit [CharZero k] in
theorem v761929 (fg : (⊤ : IntermediateField k K).FG) (w317680 : IsTranscendenceBasis k z) (du : (Matrix.of fun i j => D i (z j)) = 1) : w387038 z D :=
  ⟨fg, w317680, fun a b => by rw [← Matrix.one_apply, ← du, Matrix.of_apply]⟩

theorem w504903 (w676138 : w803620.w846000) (w499190 : w803620.w681056) (w401430 : w803620.w357598) (w706332 : w803620.w015025) (w988774 : w258468.C.w605964) (w297448 : w258468.C.w364420) (all : w258468.C.w866334) (w323042 : w258468.C.w026154) : w258468.C.w566471 := by
  intro n k K _ _ _ _ z D fg w281695 w317680 du μ T hT hl m hm
  obtain ⟨l, al⟩ := hl
  refine w283281 w676138 w499190 w401430 w706332 w988774 w297448 all w323042 (v761929 fg w317680 du) w281695 hT al (le_of_eq_of_le ?_ (ge_iff_le.1 hm))
  with_reducible_and_instances rfl

end w258468.w103225.C
