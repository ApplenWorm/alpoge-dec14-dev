module
public import P.M35733

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace w563048.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]
open w094055 WithZero

theorem w369025 : ∃ t : F, w628217 k t := (w523590.ex (k := k) (F := F)).imp fun _ h => ⟨h.1⟩

theorem w042603 (f : F) (P : v921748 k F) : w269440 k f P = P.v121985 f := by
  have : (Function.support fun P : v921748 k F => P.v121985 f).Finite := by
    rcases eq_or_ne f 0 with rfl | hf
    · simp [v921748.v121985]
    obtain ⟨t, h⟩ := w369025 (k := k) (F := F)
    obtain ⟨D, hD⟩ := h.w997823 hf
    exact D.hasFiniteSupport.subset fun P hP e => hP (by simp [v921748.v121985, hD P, e])
  rw [w269440, dif_pos this]
  rfl

theorem w137510 {f : F} (hf : f ≠ 0) : w013567 f (w269440 k f) := fun P => by rw [w042603, P.w719894 hf]

theorem w955982 : w269440 k (0 : F) = 0 := Finsupp.ext fun P => by simp [w042603, v921748.v121985]

theorem w788797 {f : F} (hf : f ≠ 0) : w127529 f (w269440 k f)⁻ := w965486 (w137510 hf)

theorem w616513 {X : Type} {D E : X →₀ ℤ} (h : D ≤ E) (hd : E.degree ≤ D.degree) : D = E := by
  obtain ⟨y, e⟩ := w094055.w043636 (sub_nonneg.2 h) (N := 0) (le_antisymm (by
    rw [map_sub]; simpa using hd) (w073840 (sub_nonneg.2 h)))
  exact (sub_eq_zero.1 (by simpa using e)).symm

theorem w837436 {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) : w269440 k (f * g) = w269440 k f + w269440 k g := Finsupp.ext fun P => by
  simp only [Finsupp.add_apply, w042603, P.v232594 hf hg]

theorem w282975 (f : F) (n : ℤ) : w269440 k (f ^ n) = n • w269440 k f := Finsupp.ext fun P => by
  simp only [Finsupp.smul_apply, w042603, P.w674486, smul_eq_mul]

theorem w823434 {f : F} : w269440 k f = 0 ↔ f ∈ Set.range (algebraMap k F) := by
  refine ⟨fun h => by_contra fun c => ?_, by
    rintro ⟨a, rfl⟩; exact Finsupp.ext fun P => by simp [w042603, P.w621130]⟩
  obtain ⟨P, hP⟩ := w141057 (w148549.2 c) 0
  rw [map_zero, sub_zero, w137510 (fun e => c ⟨0, by simp [e]⟩) P, h] at hP
  simp at hP

theorem w978816 {t : F} (ht : Transcendental k t) : (w269440 k t)⁺.degree = finrank k⟮t⟯ F := by
  have h := (w628217.mk ht).v308409
  rw [v179057 (y := t⁻¹) (by simpa using inv_mem (mem_adjoin_simple_self k t⁻¹))
    (inv_mem (mem_adjoin_simple_self k t)), ← h.w674317 (w965486 (v439806
      (w137510 fun e : t = 0 => ht (e ▸ isAlgebraic_zero)))), neg_neg]
  rfl

theorem w674317 {t : F} (ht : Transcendental k t) : (w269440 k t)⁻.degree = finrank k⟮t⟯ F := (w628217.mk ht).w674317 (w788797 fun e => ht (e ▸ isAlgebraic_zero))

theorem w559978 (f : F) : (w269440 k f).degree = 0 := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [w955982, map_zero]
  · exact w369025.elim fun _ h => h.w789427 (w137510 hf)

theorem w275805 {D : w385141 k F} : D ∈ w279957 k F ↔ ∃ f : F, f ≠ 0 ∧ w269440 k f = D := by
  have one : w269440 k (1 : F) = 0 := w823434.2 ⟨1, map_one _⟩
  refine ⟨fun h => ?_, fun ⟨f, _, h⟩ => Submodule.subset_span ⟨f, h⟩⟩
  induction h using Submodule.span_induction with
  | mem D h =>
    obtain ⟨f, rfl⟩ := h
    rcases eq_or_ne f 0 with rfl | e
    exacts [⟨1, one_ne_zero, one.trans w955982.symm⟩, ⟨f, e, rfl⟩]
  | zero => exact ⟨1, one_ne_zero, one⟩
  | add D E _ _ h h' =>
    obtain ⟨f, w085608, rfl⟩ := h
    obtain ⟨g, w586492, rfl⟩ := h'
    exact ⟨f * g, mul_ne_zero w085608 w586492, w837436 w085608 w586492⟩
  | smul n D _ h =>
    obtain ⟨f, w085608, rfl⟩ := h
    exact ⟨f ^ n, zpow_ne_zero _ w085608, w282975 f n⟩

theorem w756711 {D : w385141 k F} {f : F} (hf : f ≠ 0) : f ∈ w169090 D ↔ 0 ≤ w269440 k f + D := by
  rw [w904456 hf, Finsupp.le_def]
  exact forall_congr' fun P => by
    rw [Finsupp.add_apply, w042603, Finsupp.zero_apply, neg_le_iff_add_nonneg', add_comm]

instance w672932 (D : w385141 k F) : FiniteDimensional k (w169090 D) := w369025.elim fun _ h => h.v245173 D

theorem w947708 {D : w385141 k F} (hD : D.degree < 0) : w169090 D = ⊥ := w369025.elim fun _ h => h.w947708 hD

theorem w629958 : v750528 (0 : w385141 k F) = 1 := by
  obtain ⟨t, h⟩ := w369025 (k := k) (F := F)
  have a := h.w087556 (D := 0) (by simp)
  have b := v728609 (D := (0 : w385141 k F)) (s := fun _ : Unit => (1 : F))
    (linearIndependent_unique_iff.2 one_ne_zero) fun _ => w459524.2 fun P => by simp
  simp only [map_zero, zero_add, Fintype.card_unique] at a b
  omega

theorem w087556 {D : w385141 k F} (hD : -1 ≤ D.degree) : (v750528 D : ℤ) ≤ D.degree + 1 := w369025.elim fun _ h => h.w087556 hD

theorem w456616 (D : w385141 k F) (P : v921748 k F) :
    v750528 (D - v749107 P) ≤ v750528 D ∧ v750528 D ≤ v750528 (D - v749107 P) + 1 := w369025.elim fun _ h => h.w456616 D P

theorem w538817 (D : w385141 k F) {E : w385141 k F} (hE : 0 ≤ E) :
    (v750528 D : ℤ) ≤ v750528 (D - E) + E.degree := w369025.elim fun _ h => h.w538817 D hE

theorem w099364 {D : w385141 k F} (hD : D ∈ w279957 k F) (E : w385141 k F) : v750528 (E + D) = v750528 E := by
  obtain ⟨f, w085608, rfl⟩ := w275805.1 hD
  rw [← sub_neg_eq_add, v750528, w513776 (inv_ne_zero w085608) (v439806 (w137510 w085608))]
  exact (Submodule.equivMapOfInjective _ (mul_right_injective₀ (inv_ne_zero w085608)) _).finrank_eq.symm

theorem w569916 {D : w385141 k F} (hD : D.degree = 0) (h : 0 < v750528 D) : D ∈ w279957 k F := by
  obtain ⟨f, hf, w085608⟩ := (Submodule.ne_bot_iff (w169090 D)).1 fun e => by
    rw [v750528, e, finrank_bot] at h; exact h.false
  have := w616513 ((w756711 w085608).1 hf) (by rw [map_add, w559978, hD, map_zero, add_zero])
  rw [eq_neg_of_add_eq_zero_right this.symm]
  exact neg_mem (Submodule.subset_span ⟨f, rfl⟩)

theorem w043636 {X : Type} {D : X →₀ ℤ} (hD : 0 ≤ D) {N : ℕ} (hN : D.degree = N) :
    ∃ y : Fin N → X, D = ∑ j, Finsupp.single (y j) 1 := w094055.w043636 hD hN

theorem w819055 {X : Type} {D E : X →₀ ℤ} (h : D ≤ E) (hd : E.degree ≤ D.degree) :
    D = E := w616513 h hd

theorem w178913 {t : F} (ht : Transcendental k t) {S : Set k} (hS : S.Finite) :
    {P : v921748 k F | P.ev t ∈ S}.Finite := (w628217.mk ht).w178913 hS

theorem v926655 {f : F} (hf : f ≠ 0) : {P : v921748 k F | P.1 f ≠ 1}.Finite := (w269440 k f).hasFiniteSupport.subset fun P hP e => hP (by rw [w137510 hf P, e]; rfl)

theorem w522970 {t : F} (ht : k⟮t⟯ = ⊤) : ∃ e : Option k ≃ v921748 k F, (e none).v121985 t = -1 ∧
    ∀ a, w269440 k (t - algebraMap k F a) = v749107 (e (some a)) - v749107 (e none) := by
  classical
  have tr : Transcendental k t := fun c => by
    obtain ⟨u, h, -⟩ := w523590.ex (k := k) (F := F)
    have : k⟮t⟯ ≤ algebraicClosure k F := adjoin_simple_le_iff.2 (mem_algebraicClosure_iff.2 c)
    exact h (mem_algebraicClosure_iff.1 (this (ht ▸ mem_top)))
  have one : ∀ a : k, finrank k⟮t - algebraMap k F a⟯ F = 1 := fun a => by
    rw [v179057 (y := t) (sub_mem (mem_adjoin_simple_self k t) (IntermediateField.algebraMap_mem _ a)) (by
      simpa using add_mem (mem_adjoin_simple_self k (t - algebraMap k F a)) (IntermediateField.algebraMap_mem _ a)),
      ht, IntermediateField.finrank_top]
  have sg : ∀ D : w385141 k F, 0 ≤ D → D.degree = (1 : ℕ) → ∃ P, D = v749107 P := fun D h1 h2 =>
    (w043636 h1 h2).elim fun y e => ⟨y 0, by simpa using e⟩
  have ta := fun a => (w322848 ⟨tr⟩ a).tr
  have n0 : ∀ a, t - algebraMap k F a ≠ 0 := fun a e => ta a (e ▸ isAlgebraic_zero)
  choose z hz using fun a => sg _ (posPart_nonneg _) ((w978816 (ta a)).trans (congrArg _ (one a)))
  choose w hw using fun a => sg _ (negPart_nonneg _) ((w674317 (ta a)).trans (congrArg _ (one a)))
  have w044465 : ∀ a P, P = z a ↔ P.1 (t - algebraMap k F a) < 1 := fun a P => by
    have := DFunLike.congr_fun (hz a) P
    rw [← P.v456744 (n0 a), ← w042603]
    change max (w269440 k _ P) 0 = _ at this
    rw [Finsupp.single_apply] at this
    rw [eq_comm]
    split_ifs at this with c <;> simp only [c, true_iff, false_iff] <;> omega
  have w857491 : ∀ a P, P = w a ↔ 1 < P.1 t := fun a P => by
    have := DFunLike.congr_fun (hw a) P
    rw [show 1 < P.1 t ↔ 1 < P.1 (t - algebraMap k F a) from ⟨fun e => by
      rwa [P.1.map_sub_eq_of_lt_left ((w494408 P a).trans_lt e)], fun e => not_le.1 fun c =>
        e.not_ge (P.1.map_sub_le c (w494408 P a))⟩, ← not_le, ← P.w866371, ← w042603, not_le]
    change max (-w269440 k _ P) 0 = _ at this
    rw [Finsupp.single_apply] at this
    rw [eq_comm]
    split_ifs at this with c <;> simp only [c, true_iff, false_iff] <;> omega
  have le : ∀ a, (z a).1 t ≤ 1 := fun a => by
    simpa using (z a).1.map_add_le ((w044465 a _).1 rfl).le (w494408 _ a)
  have w396367 : ∀ a, w269440 k (t - algebraMap k F a) = v749107 (z a) - v749107 (w 0) := fun a => by
    rw [(w857491 a _).2 ((w857491 0 _).1 rfl), ← hz, ← hw, posPart_sub_negPart]
  refine ⟨Equiv.ofBijective (fun o => o.elim (w 0) z) ⟨?_, fun P => ?_⟩, ?_, w396367⟩
  · rintro (_ | a) (_ | b) e
    · rfl
    · exact absurd ((w857491 0 _).1 e.symm) (le b).not_gt
    · exact absurd ((w857491 0 _).1 e) (le a).not_gt
    · exact congrArg _ (((z b).w362701 ((w044465 a _).1 e.symm)).symm.trans ((z b).w362701 ((w044465 b _).1 rfl)))
  · rcases le_or_gt (P.1 t) 1 with c | c
    exacts [⟨some _, ((w044465 _ P).2 (P.w350113 c)).symm⟩, ⟨none, ((w857491 0 P).2 c).symm⟩]
  · have := DFunLike.congr_fun (w396367 0) (w 0)
    have ne : z 0 ≠ w 0 := fun e => (le 0).not_gt ((w857491 0 _).1 e)
    change (w 0).v121985 t = -1
    simpa [w042603, ne] using this

end w563048.V

end
