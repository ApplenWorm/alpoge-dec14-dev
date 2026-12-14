import P.M00962
import P.M38350

namespace w595962

open w807688 w823596 w823596.w686899

theorem w356384 {b : ℕ} {δ u : w807688.w340002} {l : List w807688.w340002} (h : ∀ z ∈ l, z / u ∈ w199237 b) :
    w500549 δ u {z | z ∈ l} ↔ δ = 0 ∨ (∃ z ∈ l, ¬ z = 0) ∧ (u = 0 ∨ ∀ p ∈ List.range (b + 1),
      ¬ ∃ (_ : Fact p.Prime) (ι : w807688.w340002 →+* PadicAlgCl p), ‖ι δ‖ = 1 ∧ ∀ z ∈ l, ‖ι (z / u)‖ < 1) := by
  have key {p} [Fact p.Prime] (ι : w807688.w340002 →+* PadicAlgCl p) (u₀ : u ≠ 0) (z) :
      1 ≤ ‖ι (z / u)‖ ↔ ‖ι u‖ ≤ ‖ι z‖ := by
    rw [map_div₀, norm_div, one_le_div (norm_pos_iff.2 ((map_ne_zero ι).2 u₀))]
  obtain rfl | δ₀ := eq_or_ne δ 0
  · exact iff_of_true (fun p _ ι e => by simp at e) (.inl rfl)
  rw [or_iff_right δ₀]
  refine ⟨fun d => ⟨?_, or_iff_not_imp_left.2 fun u₀ p _ ⟨_, ι, e, k⟩ => ?_⟩, fun ⟨⟨z, hz, z₀⟩, d⟩ p _ ι e => ?_⟩
  · obtain ⟨c, hc⟩ := w454763.w938724 [δ, δ⁻¹]
    obtain ⟨p, hp, pr⟩ := Nat.exists_infinite_primes (c + 1)
    have := Fact.mk pr
    have := AlgebraicClosure.isAlgebraic ℚ
    let ι : w807688.w340002 →+* PadicAlgCl p := (IsAlgClosed.lift : w807688.w340002 →ₐ[ℚ] PadicAlgCl p)
    have h₁ := w873333 ι (hc δ (by simp)) δ₀ hp
    have h₂ := w873333 ι (hc δ⁻¹ (by simp)) (inv_ne_zero δ₀) hp
    rw [map_inv₀, norm_inv, one_le_inv₀ (zero_lt_one.trans_le h₁)] at h₂
    exact (d p ι (h₂.antisymm h₁)).imp fun z k => ⟨k.1, k.2.1⟩
  · obtain ⟨z, hz, -, le⟩ := d p ι e
    exact (k z hz).not_ge ((key ι u₀ z).2 le)
  obtain rfl | u₀ := eq_or_ne u 0
  · exact ⟨z, hz, z₀, by simp⟩
  obtain lt | le := lt_or_ge b p
  · exact ⟨z, hz, z₀, (key ι u₀ z).1 (w873333 ι (h z hz) (div_ne_zero z₀ u₀) lt)⟩
  by_contra! o
  refine d.resolve_left u₀ p (List.mem_range.2 (by omega)) ⟨_, ι, e, fun w hw => ?_⟩
  obtain rfl | w₀ := eq_or_ne w 0
  · simp
  · exact not_le.1 (mt (key ι u₀ w).1 (o w hw w₀).not_ge)

theorem w103466 [Primcodable w807688.w340002] [w064767] :
    ComputablePred fun x : ℕ × w807688.w340002 × List w807688.w340002 =>
      ∃ (_ : Fact x.1.Prime) (ι : w807688.w340002 →+* PadicAlgCl x.1), ‖ι x.2.1‖ = 1 ∧ ∀ z ∈ x.2.2, ‖ι z‖ < 1 := by
  obtain ⟨S, s₁, s₂⟩ := w046291.w604295
  have r : Computable fun a : w807688.w340002 × List w807688.w340002 => a.1 :: a.1⁻¹ :: a.2 := by fun_prop
  have D := w462373.comp
    (g := fun y : (w807688.w340002 × List w807688.w340002) × ℕ => ((S (y.1.1 :: y.1.1⁻¹ :: y.1.2)).2, 0))
    ((Computable.snd.comp (s₁.comp (r.comp .fst))).pair (.const 0)) (l := fun y => [y.2]) (by fun_prop)
  refine (w946637.w210814 w597271 w779189
    ((D.index (g := fun a => (a, 0)) (by fun_prop)).v560486.v873474 ((D.index (g := fun a => (a, 1)) (by fun_prop)).v560486.v873474
      (v750849.w242823 (n := fun a => a.2.length)
        (D.index (g := fun y : (w807688.w340002 × List w807688.w340002) × ℕ => (y.1, y.2 + 2)) (by fun_prop)) (by fun_prop))))
    r).of_eq fun x => exists₂_congr fun _ ι => ?_
  have deg : ∀ z ∈ x.2.1 :: x.2.1⁻¹ :: x.2.2,
      (minpoly ℚ_[x.1] (ι z)).natDegree ≤ (S (x.2.1 :: x.2.1⁻¹ :: x.2.2)).2 :=
    fun z hz => w345464 ι (((s₂ _).2 _).1 ((s₂ _).1 _ hz))
  simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, List.forall_mem_iff_getElem]
  rw [and_iff_right (deg _ (by simp)), and_iff_right (deg _ (by simp)), ← and_assoc]
  refine and_congr ?_ (forall₂_congr fun i hi => ?_)
  · rw [not_lt, not_lt, map_inv₀, norm_inv]
    refine ⟨fun k => le_antisymm ((one_le_inv₀ (zero_lt_one.trans_le k.1)).1 k.2) k.1, fun k => ?_⟩
    simp [k]
  · rw [List.getD_eq_getElem _ _ hi]
    exact and_iff_right (deg _ (by simp))

theorem w626293 [Primcodable w807688.w340002] [w064767] :
    ComputablePred fun x : w807688.w340002 × w807688.w340002 × List w807688.w340002 => w500549 x.1 x.2.1 {z | z ∈ x.2.2} := by
  obtain ⟨S, s₁, s₂⟩ := w046291.w604295
  have r : Computable fun x : w807688.w340002 × w807688.w340002 × List w807688.w340002 => x.2.2.map (· / x.2.1) := by fun_prop
  refine ComputablePred.of_eq ?_ fun x => (w356384 (b := (S (x.2.2.map (· / x.2.1))).2) fun z hz =>
    ((s₂ _).2 _).1 ((s₂ _).1 _ (List.mem_map_of_mem hz))).symm
  refine w639121 (w432057 .fst (.const 0)) (w912576 (w288997 (w432057 .snd (.const 0)).not (by fun_prop))
    (w639121 (w432057 (by fun_prop) (.const 0))
      (w409585 (ComputablePred.not ?_) (v377363 (add (Computable.snd.comp (s₁.comp r)) (.const 1))))))
  exact (w536098 w103466
    (Computable.snd.pair ((Computable.fst.comp .fst).pair (r.comp .fst)))).of_eq fun x => by
      simp only [List.forall_mem_map]

end w595962
