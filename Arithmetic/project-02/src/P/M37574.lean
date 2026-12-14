import P.M49613

noncomputable section

namespace w439130.w902588.w189345

open IntermediateField Module
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} [AddCommGroup V] [Module Ω V]

theorem w143534 {N : v752461 L t} {ν : w267866 L t → V → ℝ≥0} {n : ℕ} {e : Fin (n + 1) → V}
    (h : v801307 N ν e) : v801307 N ν (fun i => e i.castSucc) := by
  intro γ b b' hm a
  have h1 := h γ b b' hm (Fin.snoc a 0)
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, map_zero, zero_smul,
    add_zero] at h1
  exact h1

theorem w821394 {N : v752461 L t} {b b' : w267866 L t} (h : w267866.w694117 N b b') :
    b.v791575 N = b'.v791575 N := by
  unfold w267866.v791575
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact hl⟩
  · rintro ⟨hs, w, hw, hl⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact hl⟩

theorem w877073 (w912555 : w041818) (hC : w325526) (hS : w926366) (hB : w318912) (hb : v696127 L t)
    (hM : w476863 L t) (N : v752461 L t) (ν : w267866 L t → V → ℝ≥0) {n : ℕ} (e : Fin (n + 1) → V)
    (he : LinearIndependent Ω e) (hr : v801307 N ν e) (ha : w092911 ν (.span Ω (Set.range e)))
    (h1 : ∀ b j, ν b (e j) ≤ 1) :
    ∃ D : v211053 L N.1, 0 ≤ D.v957260 ∧
      (D.v957260 : ℝ) ≤ finrank L⟮t⟯ N.1 * (w180682 ν (.span Ω (Set.range e)) -
        w180682 ν (.span Ω (Set.range fun i : Fin n => e i.castSucc))) ∧
      ∀ x : N.1, (∃ y : Fin n → Ω, ∀ b, ν b (∑ i, y i • e i.castSucc + (x : Ω) • e (Fin.last n)) ≤ 1) →
        x ∈ w169090 L D := by
  classical
  set e' : Fin n → V := fun i => e i.castSucc with w707836
  obtain ⟨w539097, π, hsurj, w789555, w472461, hsum, -⟩ := hM.w683356 N
  have := w539097
  have hloc : ∀ b : w267866 L t, ∃ β : ℝ≥0, 0 < β ∧ 0 < w907786 Ω (ν b) e' ∧
      w907786 Ω (ν b) e = w907786 Ω (ν b) e' * β ∧
      (∀ (a : Fin n → Ω) (y : Ω), β * b.1 y ≤ ν b (∑ i, a i • e' i + y • e (Fin.last n))) ∧
      ∃ a : Fin n → Ω, ν b (∑ i, a i • e' i + e (Fin.last n)) = β := fun b =>
    w384469 (w912555 Ω V V b.1).sub (w912555 Ω V V b.1).w267048 e he (ha.1 b)
  choose β w869705 w598398 hvol w800715 w342299 using hloc
  have w054397 : ∀ b b', w267866.w694117 N b b' → β b ≤ β b' := by
    intro b b' hs
    obtain ⟨γ, hγ⟩ := hM.conj N b b' hs
    obtain ⟨a, ha'⟩ := w342299 b'
    have h2 := hr γ b b' hγ (Fin.snoc a 1)
    have h4 : ∑ i, γ ((Fin.snoc a 1 : Fin (n + 1) → Ω) i) • e i =
        ∑ i, γ (a i) • e' i + (1 : Ω) • e (Fin.last n) := by
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, w707836]
    rw [w560524, h4, one_smul] at h2
    have h5 := w800715 b (fun i => γ (a i)) 1
    rw [map_one, mul_one, one_smul] at h5
    rw [← ha', h2]
    exact h5
  have w168702 : ∀ b b', w267866.w694117 N b b' → β b = β b' := fun b b' hs =>
    le_antisymm (w054397 b b' hs) (w054397 b' b fun a ha => (hs a ha).symm)
  have w195375 : ∀ b, β b ≤ 1 := by
    intro b
    have h := w800715 b 0 1
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, one_smul, map_one,
      mul_one] at h
    exact h.trans (h1 b _)
  have w893652 : ∀ b, 0 ≤ w553964 (β b) := fun b => by
    rw [← w094607]
    exact w599189 (w869705 b) (w195375 b)
  have hκ : ∀ b, w553964 (β b) = w553964 (w907786 Ω (ν b) e) - w553964 (w907786 Ω (ν b) e') := by
    intro b
    rw [hvol b, w309752 (w598398 b).ne' (w869705 b).ne']
    ring
  have hle : Submodule.span Ω (Set.range e') ≤ Submodule.span Ω (Set.range e) :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩)
  have ha' : w092911 ν (Submodule.span Ω (Set.range e')) := hS L Ω t hb V V V ν _ _ ha hle
  have w681963 : LinearIndependent Ω e' := he.comp Fin.castSucc (Fin.castSucc_injective n)
  have hBe := hB L Ω t hb V V V ν (n + 1) e ha he
  have w492388 := hB L Ω t hb V V V ν n e' ha' w681963
  have w585416 : v114827 fun b => w553964 (β b) := by
    rw [funext hκ]
    exact v114827.map₂ hM.both (fun x y => x - y) (by simp) hBe.1 w492388.1
  have w850081 : v463997 (fun b => w553964 (β b)) =
      w180682 ν (Submodule.span Ω (Set.range e)) - w180682 ν (Submodule.span Ω (Set.range e')) := by
    rw [funext hκ, hBe.2.1, w492388.2.1]
    exact hM.w327158.v121055 hM.both hBe.1 w492388.1
  set w858668 := Function.surjInv hsurj with w674181
  have w523364 : ∀ P, π (w858668 P) = P := Function.surjInv_eq hsurj
  set w717434 : w877358 L N.1 → ℝ := fun P => w553964 (β (w858668 P)) / (w858668 P).v791575 N with w488883
  have hfin : (Function.support w717434).Finite := by
    obtain ⟨-, w789970⟩ := w585416
    obtain ⟨s, hs⟩ := hM.finite N _ w789970
    refine (s.image π).finite_toSet.subset fun P hP => ?_
    have w713276 : w553964 (β (w858668 P)) ≠ 0 := fun h0 => hP (by simp [w488883, h0])
    rcases hs (w858668 P) with h0 | ⟨b', hb', w718680⟩
    · exact absurd h0 w713276
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨b', hb', ((w789555 _ _).2 w718680).symm.trans (w523364 P)⟩
  set ψ : w877358 L N.1 →₀ ℝ := Finsupp.ofSupportFinite w717434 hfin with w712321
  have hψ : ∀ P, ψ P = w553964 (β (w858668 P)) / (w858668 P).v791575 N := fun P => rfl
  have hu : ∀ b : w267866 L t, 0 < b.v791575 N := fun b => (hM.w405995 N b).1
  have w225751 : ∀ P, 0 ≤ ψ P := fun P => by
    rw [hψ]
    exact div_nonneg (w893652 _) (hu _).le
  have w423081 : ∀ b, w553964 (β b) = ψ (π b) * b.v791575 N := by
    intro b
    have hs' : w267866.w694117 N (w858668 (π b)) b := (w789555 _ _).1 (w523364 (π b))
    rw [hψ, w168702 _ _ hs', w821394 hs', div_mul_cancel₀ _ (hu b).ne']
  have w509723 : ψ.sum (fun _ x => x) = finrank L⟮t⟯ N.1 *
      (w180682 ν (Submodule.span Ω (Set.range e)) - w180682 ν (Submodule.span Ω (Set.range e'))) := by
    have h := (hsum ψ).2
    have hf : (fun b => ψ (π b) * b.v791575 N) = fun b => w553964 (β b) := funext fun b => (w423081 b).symm
    have := N.2
    have hF : (0 : ℝ) < finrank L⟮t⟯ N.1 := by exact_mod_cast Module.finrank_pos
    rw [hf, w850081] at h
    rw [h]
    field_simp
  set D : v211053 L N.1 := Finsupp.mapRange (fun x : ℝ => ⌊x⌋) Int.floor_zero ψ with w134855
  refine ⟨D, ?_, ?_, ?_⟩
  · unfold v211053.v957260
    rw [w134855, Finsupp.sum_mapRange_index (fun _ => rfl)]
    exact Finset.sum_nonneg fun P _ => Int.floor_nonneg.mpr (w225751 P)
  · unfold v211053.v957260
    rw [w134855, Finsupp.sum_mapRange_index (fun _ => rfl), ← w509723]
    unfold Finsupp.sum
    push_cast
    exact Finset.sum_le_sum fun P _ => Int.floor_le _
  · rintro x ⟨y, hy⟩
    rw [hC.w335429 L N.1 D x]
    intro P
    simp only [w134855, Finsupp.mapRange_apply]
    by_cases hx : x = 0
    · exact Or.inl hx
    right
    have hxb : 0 < (w858668 P).1 (x : Ω) := (Valuation.pos_iff _).mpr (by simpa using hx)
    have hlb := (w800715 (w858668 P) y x).trans (hy (w858668 P))
    have h0 : 0 ≤ w553964 (β (w858668 P)) + w553964 ((w858668 P).1 (x : Ω)) := by
      rw [← w309752 (w869705 _).ne' hxb.ne', ← w094607]
      exact w599189 (mul_pos (w869705 _) hxb) hlb
    have ho := w472461 (w858668 P) x
    rw [w523364 P] at ho
    rw [ho] at h0
    rw [neg_le, Int.le_floor]
    push_cast
    rw [hψ, le_div_iff₀ (hu _)]
    linarith

end w439130.w902588.w189345
