import P.M61470
import P.M71183
import P.M95360
import P.M37117
set_option autoImplicit false

namespace w258468.w909347.C
open Set Submodule IntermediateField w803620 w258468.C w740347.w196953.J

variable {k F L K σ : Type} [Field k] [Field F] [Field L] [Field K] [Algebra F L] [Algebra k K] {μ : ValuationSubring K → ℕ}
omit [Algebra F L] in
theorem pp (φ : K →+* L) (ψ : L →+* F) : pull (pull μ φ) ψ = pull μ (ψ.comp φ) := funext fun O => by
  by_cases h : ∀ a, ψ a ∈ O
  · exact (if_pos h).trans (if_pos fun a => h (φ a)).symm
  · exact if_neg h
section
variable (φ : K →+* L) (hc : ∀ c, ∃ c', φ (algebraMap k K c) = algebraMap F L c')
include hc
theorem w428124 {O : ValuationSubring L} (w726233 : w927134 F O) (n : ¬ ∀ a, φ a ∈ O) : w927134 k (O.comap φ) :=
  have := w726233.1
  ⟨(w657534.w433116 φ O).resolve_left n, fun c => (hc c).elim fun c' e => show φ _ ∈ O from e ▸ w726233.2 c'⟩
theorem w379032 (h : w049370 k μ) : w049370 F (pull μ φ) := h.elim fun T h => ⟨T.map ⟨φ, φ.injective⟩, fun O w726233 q => by
  by_cases t : ∀ a, φ a ∈ O
  · exact if_pos t
  · exact (if_neg t).trans (h _ (w428124 φ hc w726233 t) fun a m => q _ (Finset.mem_map_of_mem _ m))⟩
end

variable [CharZero k] [CharZero F] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} {D' : σ → Derivation F L L} {m : ℕ}
  (w676138 : w803620.w846000) (w824676 : w803620.w999701) (w102785 : w803620.w866873)
include w676138 w824676 w102785 in
theorem w529478 (w840570 : w803620.w931621) (w988774 : w605964) {z' : σ → L} (f : w387038 z D) (f' : w387038 z' D') (φ : K →+* L)
    (hc : ∀ c, ∃ c', φ (algebraMap k K c) = algebraMap F L c') (cm : ∀ a x, D' a (φ x) = φ (D a x)) {g : K} (h : g ∈ w608293 D μ m) :
    φ g ∈ w608293 D' (pull μ φ) m := subset_span fun O w726233 π un => by
  by_cases t : ∀ a, φ a ∈ O
  · exact triv f φ (w657534.w874362 φ cm) t un.2.1 g _
  · rw [show pull μ φ O = μ (O.comap φ) from if_neg t]
    exact up w676138 w824676 w102785 w840570 f f' φ (w657534.w874362 φ cm) w726233 un (w428124 φ hc w726233 t) le_rfl (v510590 _ _)
      ((((w988774 k K f.fg σ z D f).1 μ m).1 g).1 h _ (w428124 φ hc w726233 t))

variable [Algebra k F] [Algebra k L] [IsScalarTower k F L] {j : K →ₐ[k] L} (w130284 : w657534.w825489) (w401430 : w803620.w357598) (ge : v775441 k K)
  (fr : v810589 F j) (f : w387038 z D) (f' : w387038 (j ∘ z) D')
include w130284 w401430 ge fr f f'
omit [CharZero F] in
theorem v417229 [IsAlgClosed F] {V : Submodule F L} (w249025 : V.FG) (hV : ∀ α : L →+* L, (∀ a, α (j a) = j a) →
    (∀ c, ∃ c', α (algebraMap F L c) = algebraMap F L c') → (∀ b x, D' b (α x) = α (D' b x)) → ∀ w ∈ V, α w ∈ V) {g : L} (h : g ∈ V) :
    g ∈ span F (j '' {a | j a ∈ V}) := by
  have cF := w684624 k F
  obtain ⟨-, -, ex⟩ := w401430.1 k F L K j f.fg ge fr
  have cm := (w130284 k F L K j σ z f.tb).2 D D' f f'
  choose α a1 a2 using fun s : F ≃ₐ[k] F => ex F L j s fr
  have ind : ∀ p : L → Prop, (∀ a, p (j a)) → (∀ c, p (algebraMap F L c)) → (∀ x y, p x → p y → p (x + y) ∧ p (x * y) ∧ p x⁻¹) → ∀ x, p x := fun p a b c x =>
    adjoin_induction F (s := range j) (p := fun x _ => p x) (fun _ ⟨y, e⟩ => e ▸ a y) b (fun x y _ _ q r => (c x y q r).1) (fun x _ q => (c x x q q).2.2) (fun x y _ _ q r => (c x y q r).2.1)
      (fr.1.ge (IntermediateField.mem_top (x := x)))
  have st : ∀ s, ∀ w ∈ V, α s w ∈ V := fun s => hV (α s : L →+* L) (a1 s) (fun c => ⟨_, a2 s c⟩) fun b =>
    ind (fun x => D' b (α s x) = α s (D' b x)) (fun a => by rw [cm, a1, a1, cm]) (fun c => by simp [a2]) fun x y p q => by
      simp [p, q, Derivation.leibniz_inv]
  have w136914 : ∀ s x, α s (α s.symm x) = x := fun s => ind _ (fun a => by rw [a1, a1]) (fun c => by simp [a2]) fun x y p q => by simp [p, q]
  have w975141 : ∀ s, ∀ x ∈ Algebra.adjoin F (range j), α s x ∈ Algebra.adjoin F (range j) := fun s x q => by
    induction q using Algebra.adjoin_induction with
    | mem _ q => exact q.elim fun a e => Algebra.subset_adjoin ⟨a, by rw [← e, a1]⟩
    | algebraMap c => rw [a2]; exact Subalgebra.algebraMap_mem _ _
    | add _ _ _ _ p q => rw [map_add]; exact add_mem p q
    | mul _ _ _ _ p q => rw [map_mul]; exact mul_mem p q
  have w398810 : ∀ U : Submodule F L, (∀ s, ∀ u ∈ U, α s u ∈ U) → ∀ u ∈ U, u ∈ Algebra.adjoin F (range j) → u ∈ span F (j '' {a | j a ∈ U}) := fun U H u p q =>
    w657534.v467982 j U (fun c n => (w657534.v905798 c n).elim fun s e => ⟨s, α s, e, fun c a => by
      show α s (c • j a) = s c • j a
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, a1, a2]
      rfl, H s⟩) p (by
      rw [← image_univ] at q ⊢
      exact w657534.v179057 j ⊤ q)
  have den : ∀ S : Finset L, ∃ r ∈ Algebra.adjoin F (range j), r ≠ 0 ∧ ∀ x ∈ S, r * x ∈ Algebra.adjoin F (range j) := fun S => by
    classical
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, one_ne_zero, by simp⟩
    | insert x S _ ih =>
      obtain ⟨r, p, n, q⟩ := ih
      obtain ⟨a, pa, b, pb, rfl⟩ := mem_adjoin_iff_div.1 (fr.1.ge (IntermediateField.mem_top (x := x)))
      by_cases z : b = 0
      · exact ⟨r, p, n, (Finset.forall_mem_insert _ _ _).2 ⟨by simp [z], q⟩⟩
      · exact ⟨r * b, mul_mem p pb, mul_ne_zero n z, (Finset.forall_mem_insert _ _ _).2 ⟨by rw [mul_assoc, mul_div_cancel₀ _ z]; exact mul_mem p pa,
          fun y w => mul_right_comm r y b ▸ mul_mem (q y w) pb⟩⟩
  obtain ⟨S, e⟩ := w249025
  obtain ⟨r, p, n, q⟩ := den S
  have := w398810 ((Algebra.adjoin F (range j)).toSubmodule / V) (fun s u t => mem_div_iff_forall_mul_mem.2 fun w v => by
    rw [← w136914 s w, ← map_mul]
    exact w975141 s _ (mem_div_iff_forall_mul_mem.1 t _ (st _ w v))) r (mem_div_iff_forall_mul_mem.2 fun w v =>
      (span_le (p := (Algebra.adjoin F (range j)).toSubmodule.comap (LinearMap.mulLeft F r))).2 q (e.ge v)) p
  obtain ⟨x, hx⟩ := not_forall.1 fun t => n ((span_eq_bot.2 t).le this)
  obtain ⟨⟨a, t, rfl⟩, z⟩ := Classical.not_imp.1 hx
  refine w398810 _ st g h ?_
  rw [← inv_mul_cancel_left₀ z g, ← map_inv₀]
  exact mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (mem_div_iff_forall_mul_mem.1 t g h)

include w676138 w824676 w102785
theorem v105279 (eta : w803620.w584885) (w420516 : w803620.w494866) (m0 : 0 < m) {μ' : ValuationSubring L → ℕ}
    (hμ : ∀ O, (¬ ∀ a, j a ∈ O) → μ' O = μ (O.comap (j : K →+* L))) {a : K} (h : w141995 D' μ' m (fun _ => 1) (j a)) :
    w141995 D μ m (fun _ => 1) a := fun w848696 w726233 π pu => by
  obtain ⟨-, li, -⟩ := w401430.1 k F L K j f.fg ge fr
  rcases w824676 k K f.fg σ z D f w848696 w726233 with t | ⟨u, i, w269440, un⟩
  · exact all t m0 _
  have tb := (w130284 k F L K j σ u w269440.1).1 fr
  obtain ⟨O, w802905, w444354, o⟩ := w657534.lift li w726233.2 w269440 un tb
  obtain rfl : O.comap (j : K →+* L) = w848696 := ValuationSubring.ext _ _ fun b => ⟨o b, w802905 b⟩
  obtain ⟨w741447, -, ⟨ϖ, w041711⟩, -⟩ := w102785 F L f'.fg σ O _ i w444354
  have h1 := swap (j : K →+* L) w041711 pu (h O w741447 ϖ w041711)
  rw [hμ O (w408590 _ pu).2] at h1
  generalize a * π ^ (m - m ⌈/⌉ μ (O.comap (j : K →+* L))) = a at h1 ⊢
  obtain ⟨y, w258636, hy⟩ := h1
  obtain ⟨⟨D₂, f₂, -⟩, ch⟩ := w676138 F L f'.fg σ _ tb
  obtain ⟨θ, χ, top, w368920⟩ := (w420516 k K f.fg σ (O.comap (j : K →+* L)) u i w269440).2 un
  have mm : ∀ x ∈ adjoin k (range u), j x ∈ adjoin F (range (j ∘ u)) := fun x q =>
    (adjoin_le_iff (T := ((adjoin F (range (j ∘ u))).restrictScalars k).comap j)).2 (range_subset_iff.2 fun i => subset_adjoin F _ ⟨i, rfl⟩) q
  obtain ⟨all, χ', et'⟩ := w657534.v508129 w802905 fr.1 _ _ mm top w368920
  have l1 := w657534.w374330 eta w444354 f₂ all et' w258636
  have e : w707046 D' (j ∘ u) = j (w707046 D u) := w657534.w874362 (j : K →+* L) ((w130284 k F L K j σ z f.tb).2 D D' f f') u
  have n := pow_ne_zero m ((w676138 k K f.fg σ u w269440.1).2 z D f).1
  rw [(ch _ D' f').2 D₂ f₂ y, e, map_mul, one_mul] at hy
  refine ⟨u, (w102785 k K f.fg σ (O.comap (j : K →+* L)) u i w269440).2.1, ?_⟩
  rw [one_mul, ← map_pow]
  refine ((O.comap (j : K →+* L)).valuation_le_iff _ _).2 ⟨⟨a / w707046 D u ^ m, o _ ((O.valuation_le_one_iff _).1 ?_)⟩, div_mul_cancel₀ _ n⟩
  rw [map_div₀, map_div₀, map_pow, map_pow]
  exact div_le_one_of_le₀ (hy.trans (pow_le_pow_left' (mul_le_of_le_one_right' l1) m)) zero_le

theorem v044035 (eta : w803620.w584885) (w420516 : w803620.w494866) (w840570 : w803620.w931621) (w988774 : w605964) (m0 : 0 < m) (hf : w049370 k μ) {g : L}
    (h : g ∈ w608293 D' (pull μ (j : K →+* L)) m) : g ∈ span F (j '' w608293 D μ m) := by
  have w823501 := w684624 F (AlgebraicClosure F)
  obtain ⟨L', _, _, _, _, j', fr'⟩ := w401430.2 F L f'.fg (AlgebraicClosure F)
  let _ : Algebra k L' := ((algebraMap F L').comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F L' := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k (AlgebraicClosure F) L' := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F (AlgebraicClosure F) L' (algebraMap k F c)
  have gen : ∀ T : Set L, adjoin F T = ⊤ → adjoin (AlgebraicClosure F) (j' '' T) = ⊤ := fun T e => top_le_iff.1 (fr'.1.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun x =>
    (e.ge.trans ((adjoin_le_iff (T := ((adjoin (AlgebraicClosure F) (j' '' T)).restrictScalars F).comap j')).2 fun y q => subset_adjoin _ _ ⟨y, q, rfl⟩)) trivial)))
  have w602983 : v810589 (AlgebraicClosure F) ((j'.restrictScalars k).comp j) := ⟨(congrArg _ (range_comp j' j)).trans (gen _ fr.1), fr'.2.trans fr.2⟩
  obtain ⟨T, hT⟩ := f'.fg
  obtain ⟨D'', f'', -⟩ := (w676138 _ L' ((congrArg IntermediateField.FG (gen _ hT)).mp (fg_adjoin_of_finite (T.finite_toSet.image j'))) σ _ ((w130284 F _ L' L j' σ _ f'.tb).1 fr')).1
  have u := w529478 w676138 w824676 w102785 w840570 w988774 f' f'' (j' : L →+* L') (fun c => ⟨_, (j'.commutes c).trans
    (IsScalarTower.algebraMap_apply F (AlgebraicClosure F) L' c)⟩) ((w130284 F _ L' L j' σ _ f'.tb).2 D' D'' f' f'') h
  rw [pp] at u
  have r := (w988774 _ L' f''.fg σ _ D'' f'').1 (pull μ ((j' : L →+* L').comp (j : K →+* L))) m
  refine w657534.v037707 (w401430.1 F _ L' L j' f'.fg (w401430.1 k F L K j f.fg ge fr).1 fr').2.1 (span_mono ?_ (v417229 w130284 w401430 ge w602983 f f''
    (r.2.1 (w379032 _ (fun c => ⟨_, (((j'.restrictScalars k).comp j).commutes c).trans
      (IsScalarTower.algebraMap_apply k (AlgebraicClosure F) L' c)⟩) hf)) (fun α a b c w p => ?_) u))
  · rintro _ ⟨a, q, rfl⟩
    exact ⟨j a, subset_span ⟨a, subset_span (v105279 w676138 w824676 w102785 w130284 w401430 ge w602983 f f'' eta w420516 m0 (fun O n => if_neg n) ((r.1 _).1 q)), rfl⟩, rfl⟩
  · have := w529478 w676138 w824676 w102785 w840570 w988774 f'' f'' α b c p
    rwa [pp, show α.comp ((j' : L →+* L').comp (j : K →+* L)) = (j' : L →+* L').comp (j : K →+* L) from RingHom.ext a] at this
end w258468.w909347.C

open w803620 w258468.C in
theorem w258468.w909347.C.w297448 (w988774 : w258468.C.w605964) (w790521 : w803620.w992987) (w676138 : w803620.w846000) (w102785 : w803620.w866873) (w824676 : w803620.w999701) (w840570 : w803620.w931621) (eta : w803620.w584885)
    (w420516 : w803620.w494866) (w401430 : w803620.w357598) : w258468.C.w364420 := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j ge fr σ _ _ z D D' f f'
  have w130284 : w657534.w825489 := fun k F L _ _ _ _ _ _ _ _ K _ _ j σ _ _ z t =>
    ⟨fun r => w013702.v042171 r.1 r.2 t, fun _ _ d d' => w013702.v387518 j t d.dual d'.dual⟩
  have cF := w684624 k F
  have hc : ∀ c, ∃ c', (j : K →+* L) (algebraMap k K c) = algebraMap F L c' := fun c =>
    ⟨_, (j.commutes c).trans (IsScalarTower.algebraMap_apply k F L c)⟩
  have cm := (w130284 k F L K j σ z f.tb).2 D D' f f'
  have r := (w988774 k K f.fg σ z D f).1
  have r' := (w988774 F L f'.fg σ _ D' f').1
  refine ⟨fun μ m hf => le_antisymm (fun g h => ?_) (Submodule.span_le.2 ?_), fun ι _ b μ' w w579066 p hb =>
    ⟨fun i => v105279 w676138 w824676 w102785 w130284 w401430 ge fr f f' eta w420516 w579066 (fun _ _ => rfl) ((r' μ' w).2.2.1 p _ (hb i)),
      fun m g h => Submodule.subset_span fun O w726233 π un => ?_⟩⟩
  · rcases m.eq_zero_or_pos with rfl | m0
    · refine Submodule.span_mono (Set.image_mono fun a q => Submodule.subset_span fun O w726233 π _ => ?_)
        ((w790521 k F L K j ge fr σ z D D' 0 f f').le (w106561.2 fun O w726233 => (w630540 w726233.1).elim fun π u => ?_))
      · rw [Nat.zero_sub, pow_zero, mul_one]
        exact w106561.1 q O w726233
      · simpa only [Nat.zero_sub, pow_zero, mul_one] using ((r' _ 0).1 g).1 h O w726233 π u.1
    · exact v044035 w676138 w824676 w102785 w130284 w401430 ge fr f f' eta w420516 w840570 w988774 m0 hf h
  · rintro _ ⟨g, h, rfl⟩
    exact w529478 w676138 w824676 w102785 w840570 w988774 f f' (j : K →+* L) hc cm h
  have w874362 := w657534.w874362 (j : K →+* L) cm
  by_cases t : ∀ a, (j : K →+* L) a ∈ O
  · exact triv f _ w874362 t un.2.1 g _
  have d := w428124 _ hc w726233 t
  have q := ((r _ m).1 g).1 h _ d
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (n := w841755 D w b (O.comap (j : K →+* L))) (Nat.one_le_iff_ne_zero.1 (le_max_left _ _))
  rw [hs] at q
  rcases s.eq_zero_or_pos with rfl | s0
  · exact up w676138 w824676 w102785 w840570 f f' _ w874362 w726233 un d ((v510590 _ _).trans_eq (ceilDiv_one m).symm) (v510590 _ _) q
  have n := Nat.notMem_of_lt_sInf ((lt_max_iff.1 (s.lt_succ_self.trans_eq hs.symm)).resolve_left (not_lt.2 s0))
  obtain ⟨i, n⟩ := not_forall.1 (not_and.1 n s0)
  obtain ⟨ϖ, n⟩ := not_forall.1 n
  exact v761359 w676138 w824676 w102785 w840570 f f' _ w874362 w726233 un d s0 (p O) w579066 q (Classical.not_imp.1 n).1 (Classical.not_imp.1 n).2
    (((r' μ' w).1 _).1 (hb i) O w726233 π un)
