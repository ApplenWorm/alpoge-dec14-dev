import P.M61470
import P.M86264
import P.M82783
import P.M06717
import P.M04045
set_option autoImplicit false

noncomputable section
namespace w258468.w712138.C
open Set w803620 w258468.C
theorem v674267 {k F M σ τ ι ι' κ κ' : Type} [Field k] [Field F] [Field M] [Algebra k M] [Algebra F M] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {E : σ → Derivation k M M}
    {E' : τ → Derivation F M M} {Θ w223361 : M} {b : ι → M} {b' : ι' → M} {m : ℕ} {f : κ → M} (ε : κ' → κ) (h : w391041 E' F w223361 b' m f) (a : ∀ O, w927134 F O → ∀ x, w588642 E' O m (x * w223361 ^ m) 1 → w588642 E O m (x * Θ ^ m) 1)
    (c : ∀ O, w927134 F O → (∀ i, b i ∈ O) → ∀ i, b' i ∈ O) : w391041 E F Θ b m (f ∘ ε) := fun O d j l => ⟨fun π u => by
  have := (h O d (ε j) l).1 π u
  rw [mul_right_comm] at this ⊢
  exact a O d _ this, fun n => a O d _ ((h O d (ε j) l).2 (c O d n))⟩
theorem v892529 (flt : w258468.C.v003300) (w621878 : w258468.C.w031809) (w988774 : w258468.C.w605964) (w676138 : w803620.w846000) (rel : w803620.w243048) (w840570 : w803620.w931621) : w258468.C.w811979 := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E w001209 gen w864189 _ μ l F _ _ _ _ w733864 _ p _ ⟨w702372, v, g, tb, w586492, hg⟩ d B hp _ w627172
  have w568829 := w699707.C.w568829 w001209 w864189
  have tr := w699707.C.v159054 w001209 w864189
  have w253539 := w699707.C.w253539 w001209 w864189
  have w484751 (w : M) (h : σ → K) : w740347.w196953.J.w707046 E (Option.elim · w (algebraMap K M ∘ h)) = E none w * algebraMap K M (w740347.w196953.J.w707046 D h) := by
    rw [w740347.w196953.J.w707046, w699707.C.w838509 _ fun b => (w568829 none (h b)).trans (map_zero _), w740347.w196953.J.w707046, RingHom.map_det]
    exact congrArg (_ * Matrix.det ·) (Matrix.ext fun a b => w568829 (some a) (h b))
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨w461042, _, w268104⟩ := w796661 (F := F) w848704.w687479 w733864 w864189.fg (GT.w283778.w642101 le_top w864189.fg)
  have w566685 (o : Option σ) : g * o.elim 1 v ∈ w608293 D μ l := hg _ (by cases o <;> simp)
  have kl (o : Option σ) : w345036 D l (g * o.elim 1 v) := ((w988774 k K w001209.fg σ z D w001209).1 μ l).2.2.1 p _ (w566685 o)
  suffices s : ∃ (f : Fin (d + 1) → M) (m : ℕ), 0 < m ∧ m ≤ (d + 4) * B ∧ IsTranscendenceBasis F f ∧ w391041 E F (y ^ 2)⁻¹ (fun o : Option σ => algebraMap K M (g * o.elim 1 v) * y ^ l) m f by
    obtain ⟨f, m, m0, le, w296653, h⟩ := s
    refine ⟨l, _, (fun o : Option σ => algebraMap K M (g * o.elim 1 v) * y ^ l) ∘ (Fintype.equivFin (Option σ)).symm, f, m, m0, le, fun i => Submodule.subset_span ⟨l, le_rfl, _, w566685 _, rfl⟩, w296653,
      fun O o j q => ⟨(h O o j q).1, fun n => (h O o j q).2 fun i => ?_⟩⟩
    simpa using n (Fintype.equivFin (Option σ) i)
  by_cases ins : ∀ a, algebraMap F M a ∈ range (algebraMap K M)
  · obtain ⟨_, _, _⟩ := w995028 (k := k) ins
    obtain ⟨e, be⟩ := v918387 (w057683 (F := F) tb.isAlgebraic (IntermediateField.subset_adjoin F (range v))) (w604709 w001209.tb w864189.tb w627172)
    obtain ⟨v', e', w995763, q, h⟩ := w949994.C.ext w001209.tb be
    have t1 : Algebra.trdeg F M = Cardinal.mk (Option (Fin d)) := w627172.trans (by simp)
    obtain ⟨J, D', E', w847787, f', g', a, a'⟩ := v224196 w001209 w864189 w568829 tr w484751 w676138 rel w995763 e' (q ▸ be) h t1
    have w585370 : algebraMap K M J ≠ 0 := (map_ne_zero _).2 w847787
    have c0 : g / J ^ l ≠ 0 := div_ne_zero w586492 (pow_ne_zero _ w847787)
    have w844255 (o : Option (Fin d)) : w345036 D' l (g / J ^ l * (o.map e).elim 1 v) := fun O o' π u => (a O o' _ _).1 (by
      rw [mul_right_comm, mul_right_comm (g / J ^ l), div_mul_cancel₀ _ (pow_ne_zero _ w847787)]
      exact kl _ O (w368547 o') π u)
    obtain ⟨w379032, mb'⟩ := (w988774 F K f'.fg _ _ D' f').2.1 _ (fun o : Option (Fin d) => g / J ^ l * (o.map e).elim 1 v) l w702372
    obtain ⟨m, le, m0, u, c, bu, c1, hc⟩ := hp F K f'.fg _ _ D' f' _ l w268104 False.elim (Fintype.card_fin d) (fun _ => lt_max_of_lt_left one_pos) w379032 ⟨w702372, v ∘ e, _, be, c0, by
      rintro _ (rfl | ⟨i, rfl⟩)
      exacts [mb' w844255 none, mb' w844255 (some i)]⟩
    refine ⟨_, m, m0, le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)), (w156263 bu.1 c1 ((mul_comm y _ ▸ v274435 tr w847787 : Transcendental K (y * algebraMap K M J)).pow m0) t1).comp_equiv (finSuccEquiv d),
      v674267 _ ((w621878 F K M _ _ D' _ E' f' (w596803 gen w847787) g' l w702372).2 _ _ _ (fun o : Option (Fin d) => c * o.elim 1 u) m m0 (Function.ne_iff.2 ⟨none, mul_ne_zero c0 one_ne_zero⟩) w844255
        fun o => hc _ (by cases o <;> simp)) (fun O o x w => ?_) fun O _ n o => ?_⟩
    · have := (a' O o _ _).2 w
      rwa [mul_assoc, ← mul_pow, mul_pow y, mul_inv, inv_mul_cancel_right₀ (pow_ne_zero 2 w585370)] at this
    · refine mem_of_eq_of_mem ?_ (n (o.map e))
      simp only [map_mul, map_div₀, map_pow, mul_pow]
      field_simp
  obtain ⟨t, w408590⟩ := not_forall.1 ins
  have tt := w902978 gen tr w408590
  obtain ⟨e, be⟩ := v918387 (Y := algebraMap K M ∘ v) (w057683 (F := F) (w705500 tb.1 tt w864189.tb.cardinalMk_eq_trdeg.ge).isAlgebraic
    (range_subset_iff.2 (Option.forall.2 ⟨IntermediateField.algebraMap_mem _ t, fun i => IntermediateField.subset_adjoin F _ (mem_range_self i)⟩))) w627172
  obtain ⟨D', f', -⟩ := (w676138 F M w461042 _ _ be).1
  obtain ⟨c, c0, hc⟩ := (w988774 k M w864189.fg _ _ E w864189).2.2 F _ _ D' f'
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w702372.ne'
  obtain ⟨W, ψ, w155750, hψ⟩ := w360882 w001209 gen w864189 tr w484751 w840570 tb tt w586492 l fun o O d n π u => by
    have := (w621878 k K M σ z D y E w001209 gen w864189 _ w702372).1 _ (kl o) O d n π u
    simpa only [v811181 w702372, Nat.add_sub_cancel] using this
  have w400965 : algebraMap K M g ≠ 0 := (map_ne_zero _).2 w586492
  obtain ⟨m, m0, le, f, w296653, h⟩ := flt d B hp F M w461042 _ _ D' f' ((y ^ 2)⁻¹ * c) (fun o => algebraMap K M (g * (o.map e).elim 1 v) * y ^ (l + 1) * ψ) (W + 1) W.succ_pos w268104 (Fintype.card_fin _)
    (mul_ne_zero (inv_ne_zero (pow_ne_zero _ w253539)) c0) (fun o O d π u => by
      simp only [v811181 W.succ_pos, Nat.add_sub_cancel]
      rw [mul_pow, ← mul_assoc, mul_right_comm]
      exact (hc O d _ _ _).2 ((hψ O d).2 _ π u)) (by
      convert be using 1
      funext i
      simp only [Option.map, Option.elim, map_mul, map_one, Function.comp]
      field_simp)
  exact ⟨f, m, m0, le, w296653, v674267 id h (fun O o x w => (hc O o _ _ _).1 (by rwa [mul_pow, ← mul_assoc] at w)) fun O o n i => mul_mem (n _) ((hψ O o).1 n)⟩
end w258468.w712138.C
