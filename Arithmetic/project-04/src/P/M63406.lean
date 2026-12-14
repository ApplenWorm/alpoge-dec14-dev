import P.M89480
import P.M25756
import P.M54753
import P.M03087

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w803620.w603980
open IntermediateField GT w955610 w740347.w196953.J Submodule Set Module
variable {k F K L M σ τ ι : Type} [Field k] [CharZero k] [Field F] [Field K] [Field L] [Field M] [Algebra k K] [Algebra k L] [Fintype σ] [DecidableEq σ] {z : σ → K} {φ : K →ₐ[k] L}
theorem v407508 (w676138 : w803620.w846000) (w413455 : v021549 k K) (w317680 : IsTranscendenceBasis k z) (θ : Derivation k L L) (h : ∀ b, θ (φ (z b)) = 0) (a : K) : θ (φ a) = 0 := by
  obtain ⟨D, f⟩ := v099498 w676138 w413455 w317680
  have := f.v709014
  simp [v113546 f.dual φ θ a, h]
variable [Algebra k F] [Algebra F L] [IsScalarTower k F L] [Fintype τ] [DecidableEq τ] {t : τ → F} {D₀ : τ → Derivation k F F} {D : σ → Derivation F L L}
  {m c l r : ℕ} {b : Fin l → F} {x : Fin r → L}
variable (φ z t m c b x) in
def w117227 : Prop := ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : F), ∃ e : ℕ, w225957 k F L (Λ × Fin r) fun M _ _ _ _ j => ∀ w026565, w387038 (k := k) (Z t (φ ∘ z) j) w026565 →
  w161820 w026565 m (fun O => ht (algebraMap F M ∘ b) O ^ c * ht (fun p : (Λ × Fin r) × σ => j p.1 (φ (z p.2))) O ^ e) (g • w059037 x j)
variable (w676138 : w803620.w846000) (w102785 : w803620.w866873) (w824676 : w803620.w999701) (w840570 : w803620.w931621) (pow : w803620.w896348) (w500014 : w803620.w485410) (f₀ : w387038 t D₀) (w001209 : w387038 (φ ∘ z) D) (w281695 : v775441 F L)
  (w413455 : v021549 k K) (w763547 : v775441 k K) (w621253 : v810589 F φ) (w317680 : IsTranscendenceBasis k z) (m0 : 0 < m) (sz : w117227 z φ t m c b x)
include w676138 w102785 w824676 w840570 pow w500014 f₀ w001209 w281695 w413455 w763547 w621253 w317680 m0 sz
theorem v896483 [Algebra F M] [Algebra k M] [IsScalarTower k F M] {j : Unit × Fin r → L →ₐ[F] M} (P : v499093 j) [Fintype ι] {p : ι → F} {κ : ι → w216463 φ j} (li : LinearIndependent k κ)
    (eq : ∑ a, p a • (w216463 φ j).val (κ a) = w059037 x j) (N : ℕ) : ∃ g ≠ (0 : F), ∀ a a' i i', i + i' = N → w161820 D₀ m (fun O => ht b O ^ c) (g * (p a ^ i * p a' ^ i')) := by
  have := w684624 k F
  obtain ⟨M', _, _, j', P'⟩ := pow.1 F L w001209.fg (Fin N × Fin r)
  letI : Algebra k M' := ((algebraMap F M').comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F M' := .of_algebraMap_eq' rfl
  obtain ⟨w524152, -, -, tb, -⟩ := pow.2 F L w001209.fg w281695 M' _ j' P'
  obtain ⟨-, -, -, -, -, -, emb⟩ := pow.2 F L w001209.fg w281695 M _ j P
  have t1 := tb _ _ w001209.tb
  obtain ⟨fK', w213522, w202723, w604042⟩ := w219224 pow w413455 w763547 w621253 P' w317680 t1.1
  obtain ⟨w026565, w900527⟩ := v099498 w676138 (v021549.trans f₀.fg w524152) (w398686 f₀.tb t1)
  obtain ⟨g, w586492, e, H⟩ := sz (Fin N)
  refine ⟨g, w586492, fun a a' i i' hi w848696 w899273 => ?_⟩
  rcases w824676 k F f₀.fg τ t D₀ f₀ w848696 w899273 with h | ⟨u, i₀, hd₀, w411366⟩
  · exact (w213669 h m0 _).mono (one_le_pow₀ (w017923 _ _))
  obtain ⟨O, cp, hd, un, w161593⟩ := w500014 k F M' _ _ fK' f₀.fg w213522 w202723 τ _ w848696 u i₀ _ hd₀ w411366 w604042
  obtain ⟨w726233, mem, -⟩ := w102785 k M' w900527.fg _ O _ _ hd
  have q := ((w840570 k M' w900527.fg _ _ w026565 w900527 O w726233).2.1 (Sum.elim (algebraMap F M' ∘ u) fun p => j' p.1 ((φ ∘ z) p.2)) (.inl i₀) m _ _ hd un).1 (H M' j' P' w026565 w900527 O w726233)
  rw [w812347 f₀ w900527, w132479 (D := w026565 ∘ .inr) (v231836 w900527), mul_one] at q
  have v : O.valuation (w059037 x j') = w874281 O (algebraMap F M' ∘ p) ^ N := by
    rw [w059037, map_prod]
    refine (Finset.prod_congr rfl fun n _ => ?_).trans (Fin.prod_const _ _)
    obtain ⟨α, hα⟩ := emb M' _ j' ⟨fun p => (n, p.2), fun _ _ h => Prod.ext rfl (Prod.ext_iff.1 h).2⟩ P'
    have le : w216463 φ j ≤ (w216463 φ j').comap (α.restrictScalars k) := iSup_le fun s => by
      rintro _ ⟨y, rfl⟩
      exact show α (j s (φ y)) ∈ w216463 φ j' from (hα s _).symm ▸ w280120 φ j' _ y
    let ρ : w216463 φ j →ₐ[k] w216463 φ j' := ((α.restrictScalars k).comp (w216463 φ j).val).codRestrict (w216463 φ j').toSubalgebra fun y => le y.2
    rw [← w161593 ι p _ (li.map' ρ.toLinearMap (LinearMap.ker_eq_bot.2 ρ.toRingHom.injective))]
    have : α (w059037 x j) = _ := w608453 (fun p : Unit × Fin r => j' (n, p.2)) α.toRingHom j (ψ := x) (x := x) fun s _ => hα s _
    rw [← eq, map_sum, w059037, Fintype.prod_unique] at this
    exact congrArg _ (this.symm.trans (Finset.sum_congr rfl fun a _ => map_smul α _ _))
  obtain ⟨β, -, w277002, eβ⟩ := w549013 b w848696
  obtain ⟨w015127, w338389⟩ := v099498 w676138 f₀.fg hd₀.1
  refine ⟨u, (w102785 k F f₀.fg τ w848696 u i₀ hd₀).2.1, ?_⟩
  beta_reduce
  rw [← eβ, ← map_pow, ← map_pow, ← map_mul]
  refine w738687 _ cp (mul_ne_zero (pow_ne_zero _ w277002) (pow_ne_zero _ (w874362 w676138 f₀ w338389).1)) ?_
  rw [Algebra.smul_def, map_mul, v.trans ((congrArg _ hi.symm).trans (pow_add _ _ _))] at q
  simp only [map_mul, map_pow]
  exact ((mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left' (w975473 O (algebraMap F M' ∘ p) a) _) (pow_le_pow_left' (w975473 O (algebraMap F M' ∘ p) a') _))).trans q).trans
    (mul_le_mul' ((mul_le_of_le_one_right' (pow_le_one' (w161048 le_rfl fun s => (O.valuation_le_one_iff _).2 (mem (.inr s))) _)).trans (pow_le_pow_left' (w373444 _ cp eβ.ge) c)) le_rfl)
theorem flat (rel : w803620.w243048) (fin : w803620.w383877) (den : w803620.w277387) (w983202 : v775441 k F) (li : LinearIndependent F x) {w764856 : τ ⊕ σ → Derivation k L L}
    (fL : w387038 (Sum.elim (algebraMap F L ∘ t) (φ ∘ z)) w764856) (i : τ) (a : Fin r) : w764856 (.inl i) (x a) ∈ span F (range x) := by
  have := w684624 k F
  obtain ⟨M, _, _, j, P⟩ := pow.1 F L w001209.fg (Unit × Fin r)
  letI : Algebra k M := ((algebraMap F M).comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F M := .of_algebraMap_eq' rfl
  obtain ⟨w524152, -, -, tb, ind, -⟩ := pow.2 F L w001209.fg w281695 M _ j P
  have t1 := tb _ _ w001209.tb
  obtain ⟨fK', w213522, w202723, w604042⟩ := w219224 pow w413455 w763547 w621253 P w317680 t1.1
  obtain ⟨E, w864189⟩ := v099498 w676138 w524152 t1
  obtain ⟨w026565, w900527⟩ := v099498 w676138 (v021549.trans f₀.fg w524152) (w398686 f₀.tb t1)
  obtain ⟨g, w586492, e, H⟩ := sz Unit
  obtain ⟨ι, _, p, κ, w265582, p0, eq⟩ := w044662 _ ((smul_mem_iff _ w586492).1 (den k F M _ _ w213522 w202723 _ _ (fun p : (Unit × Fin r) × σ => ⟨_, w280120 φ j p.1 (z p.2)⟩) E
    (fun p : (Unit × Fin r) × σ => ⟨_, w280120 φ j p.1 (z p.2)⟩) m e _ fK' w864189 fun O w726233 => ((w072722 rel w864189 w900527).2 O w726233 _ _ _).1 ((H M j P w026565 w900527 O w726233.v105279).mono
      (mul_le_of_le_one_left' (pow_le_one' (w161048 le_rfl fun i => (O.valuation_le_one_iff _).2 (w726233.2 _)) c)))))
  obtain ⟨μ, hμ⟩ : ∃ μ, ∀ a, D₀ i (p a) = μ * p a := by
    rcases isEmpty_or_nonempty ι with h | ⟨⟨a'⟩⟩
    · exact ⟨0, h.elim⟩
    refine ⟨D₀ i (p a') / p a', fun a => ?_⟩
    obtain ⟨δ, d0, c', n, ν, hδ⟩ := fin k F f₀.fg τ t D₀ f₀ _ b
    obtain ⟨g', w606692, h⟩ := v896483 w676138 w102785 w824676 w840570 pow w500014 f₀ w001209 w281695 w413455 w763547 w621253 w317680 m0 sz P w265582 eq (finrank k (span k (insert 1 (range t)) ^ (c' * (m + c + 1)) * v657442 k ν :))
    have n0 := p0 a'
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 (w983202 (p a / p a') (w312980 (((fg_span ((finite_range t).insert 1)).pow _).mul (w346913 ν))
      (mul_ne_zero (pow_ne_zero (m + c + 1) d0) (mul_ne_zero w606692 (pow_ne_zero (finrank k (span k (insert 1 (range t)) ^ (c' * (m + c + 1)) * v657442 k ν :)) n0))) fun s hs => by
        obtain ⟨s', e⟩ := Nat.exists_eq_add_of_le hs
        convert hδ m c _ (h a a' s s' e.symm) using 1
        rw [e, pow_add (p a'), div_pow]
        field_simp))
    rw [← (eq_div_iff n0).1 hq, ← Algebra.smul_def, Derivation.map_smul, mul_smul_comm, div_mul_cancel₀ _ n0]
  have d1 : ∀ s y, w026565 (.inl i) (j s (φ (z y))) = 0 := fun s y => (w900527.dual (.inl i) (.inr (s, y))).trans (by simp)
  refine w006465 (j := fun a => j ((), a)) (θ := w026565 (.inl i)) (μ := μ) (fun f => (w284116 ind fun s => f s.2).imp fun Φ h y => by
    simpa [Fintype.prod_prod_type] using h fun s => y s.2) (fun s y => ?_) li ?_ a
  · have := fL.v709014
    have d2 : ∀ y, w026565 (.inl i) (algebraMap F M (t y)) = if i = y then 1 else 0 := fun y => (w900527.dual (.inl i) (.inl y)).trans (by simp)
    exact (v113546 fL.dual ((j ((), s)).restrictScalars k) (w026565 (.inl i)) y).trans (by simp [d1, d2])
  · rw [w059037, Fintype.prod_unique] at eq
    refine (congrArg (w026565 (.inl i)) eq.symm).trans (Eq.trans ?_ (congrArg (μ • ·) eq))
    beta_reduce
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, v407508 (φ := (w216463 φ j).val) w676138 fK' w604042 (w026565 (.inl i)) (fun s => d1 s.1 s.2), (f₀.v929462 w900527 _).1, hμ, smul_zero, zero_add, smul_eq_mul, mul_comm]
end w803620.w603980

open IntermediateField GT w955610 w740347.w196953.J Submodule Set w803620 in
theorem w803620.w603980.w413390 (w102785 : w803620.w866873) : w803620.w590251 := by
  intro w676138 w824676 w840570 rel w401430 pow fin den w500014 wp k F L _ _ _ _ _ _ _ _ K _ _ φ _ w331580 w461042 w983202 w413455 w763547 w621253 W gt
  classical
  have := w684624 k F
  have := w684624 k K
  obtain ⟨w281695, -⟩ := w401430.1 k F L K φ w413455 w763547 w621253
  obtain ⟨τ, _, t, tt⟩ := w897264.w163539 w461042
  obtain ⟨κ, _, y, ty⟩ := w897264.w163539 gt.1
  obtain ⟨σ, _, z, w317680⟩ := w897264.w163539 w413455
  have t' := (w897264.w774972 φ w317680 w621253.1 w621253.2).isTranscendenceBasis_iff_isAlgebraic.2 (w897264.v784864 φ w317680 w621253.1)
  have := w897264.v784864 (F := W) (AlgHom.id F L) t' (top_unique fun a _ => subset_adjoin _ _ ⟨a, rfl⟩)
  obtain ⟨s, hs, w684822⟩ := exists_isTranscendenceBasis_subset (R := W) (range (AlgHom.id F L ∘ φ ∘ z))
  have := ((finite_range _).subset hs).fintype
  have := Fintype.ofFinite τ
  have := Fintype.ofFinite κ
  obtain ⟨ε⟩ := Cardinal.eq.1 ((w398686 ty w684822).cardinalMk_eq_trdeg.trans t'.cardinalMk_eq_trdeg.symm)
  have fL : v021549 F L := by
    obtain ⟨T, e⟩ := w413455
    have e' : adjoin F (φ '' T) = ⊤ := top_unique (w621253.1.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun a => w465195.v797687 φ T a (e.ge trivial))))
    exact show (⊤ : IntermediateField F L).FG from e' ▸ fg_adjoin_of_finite (F := F) (T.finite_toSet.image φ)
  have w327204 : v775441 F W := fun a h => IntermediateField.mem_bot.2 ((IntermediateField.mem_bot.1 (w281695 a h.algebraMap)).imp fun _ => Subtype.ext)
  obtain ⟨D₀, f₀⟩ := v099498 w676138 w461042 tt
  obtain ⟨w157196, w971534⟩ := v099498 w676138 gt.1 ty
  obtain ⟨D, w001209⟩ := v099498 w676138 fL (show IsTranscendenceBasis F (φ ∘ z ∘ ε) from t'.comp_equiv ε)
  obtain ⟨D', f'⟩ := v099498 w676138 fL (w398686 ty w684822)
  obtain ⟨w764856, w900527⟩ := v099498 w676138 (v021549.trans w461042 fL) (w398686 tt w001209.tb)
  obtain ⟨m, m0, c, l, r, b, ψ, ⟨-, li, top⟩, H⟩ := w162415 w676138 rel wp w331580 F W τ κ t y w157196 w461042 tt w971534 w327204 gt
  have w847787 := pow_ne_zero m (w874362 w676138 w001209 f').1
  have hW := fun i => v959090 (w764856 (.inl i)) (fun c => ((f₀.v929462 w900527 c).1 i).symm ▸ W.algebraMap_mem _) w847787 top (flat (b := b) (c := c) w676138 w102785 w824676 w840570 pow w500014 f₀ w001209 w281695 w413455 w763547 w621253 (w317680.comp_equiv ε) m0
    (fun Λ _ _ => (H Λ).imp fun g h => ⟨h.1, _, fun M _ _ _ _ j P w026565 f O w726233 => size f₀ w676138 rel pow gt.1 w327204 w281695 ty w684822 w001209 (by
      rintro _ ⟨a, rfl⟩
      obtain ⟨i, e⟩ := hs a.2
      exact ⟨ε.symm i, by simpa using e⟩) h.2 P f w726233 fun _ _ => w695254.w271831 O w726233.1⟩) rel fin den w983202
    ((li.map' W.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)).map' (LinearMap.mulLeft F _) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ w847787))) w900527 i)
  have w573381 : ∀ i a, w764856 (.inl i) (φ a) = 0 := fun i => v407508 w676138 w413455 (w317680.comp_equiv ε) _ fun a => (w900527.dual (.inl i) (.inr a)).trans (by simp)
  have le : adjoin F (φ '' (W.restrictScalars k).comap φ) ≤ W := adjoin_le_iff.2 (image_preimage_subset _ _)
  refine ⟨(W.restrictScalars k).comap φ, le.antisymm' fun w hw => ?_⟩
  obtain ⟨T, p, q, e, n⟩ := w465195.rep φ w621253.1 w
  refine w687319 hW w573381 le (fun a ha h => ?_) hw T _ _ (fun _ _ => ⟨IntermediateField.algebraMap_mem _ _, IntermediateField.algebraMap_mem _ _⟩) e n
  letI := φ.toRingHom.toAlgebra
  have : IsScalarTower k K L := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have w504903 : adjoin K (range (IsScalarTower.toAlgHom k F L)) = ⊤ := top_unique fun v _ => (w621253.1.ge.trans ((adjoin_le_iff (T := (adjoin K (range (IsScalarTower.toAlgHom k F L))).toSubfield.toIntermediateField
    fun c => subset_adjoin K _ ⟨c, rfl⟩)).2 (range_subset_iff.2 fun a => (adjoin K (range (IsScalarTower.toAlgHom k F L))).algebraMap_mem a))) trivial
  have w975244 : IsTranscendenceBasis K (algebraMap F L ∘ t) := (w897264.w091615 w317680 t'.1 tt.1).isTranscendenceBasis_iff_isAlgebraic.2 (w897264.v784864 (IsScalarTower.toAlgHom k F L) tt w504903)
  obtain ⟨E, w864189⟩ := v099498 w676138 (v021549.top K w900527.fg) w975244
  have rr := (rel k K L _ τ _ w764856 E Function.Embedding.inl w900527 w864189 (by
    rintro (i | i) h
    exacts [(h ⟨i, rfl⟩).elim, ⟨_, rfl⟩])).1
  obtain ⟨a', rfl⟩ := IntermediateField.mem_bot.1 ((w401430.1 k K L F _ w461042 w983202 ⟨w504903, w975244.cardinalMk_eq_trdeg.symm.trans tt.cardinalMk_eq_trdeg⟩).1 a (w669288.w220534 w864189 fun i => (rr i a).symm.trans (h i)))
  exact subset_adjoin F _ ⟨a', ha, rfl⟩
