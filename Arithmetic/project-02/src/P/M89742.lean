import P.M92955
import P.M03498

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem w042895.w144359 (hC : w325526) (hL : w533583) {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F] {u : F}
    (hu : u ≠ 0) (P : w877358 Ω F) : w269440 Ω {1, u} P = max 0 (-P.v121985 u) := by
  obtain ⟨h1, -, h2⟩ := (hL Ω F).1 {1, u} (w556082 u)
  have a1 := (P.w428718 one_ne_zero).1 ((hC.w335429 Ω F _ _).1 (h1 1 (by simp)) P)
  have a2 := (P.w428718 hu).1 ((hC.w335429 Ω F _ _).1 (h1 u (by simp)) P)
  have a3 := P.v976526 hC.w633397
  obtain ⟨-, s, hs, -, e⟩ := h2 P
  rcases Finset.mem_insert.1 hs with rfl | hs
  · omega
  · rw [Finset.mem_singleton.1 hs] at e
    omega

theorem w596710 : w675147 := by
  intro ⟨hC, _⟩ hV hL L Ω K _ _ _ _ _ t x ht hx B hB
  have := hx.closed
  have w511153 : ∀ S : Finset K, ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : Algebra F K) (_ : IsScalarTower Ω F K)
      (_ : w030724 Ω F) (y : F), algebraMap F K y = x ∧ ∀ s : S, ∃ a, algebraMap F K a = s := fun S =>
    let ⟨F, hF, h, hS⟩ := hV L Ω K t x ht hx S
    ⟨F, _, _, _, inferInstance, hF, ⟨x, h⟩, rfl, fun s => ⟨⟨s, hS s s.2⟩, rfl⟩⟩
  obtain ⟨F, _, _, _, _, _, y, h, -⟩ := w511153 ∅
  have key : ∀ S : Finset F, w534867 S → finrank Ω⟮y⟯ F * B (v892529 K t) (v510590 K S) = (w269440 Ω S).v957260 := fun S hS =>
    (hB.w482450 F y h S _ hS.v164908).fibre
  have d0 := (zero_lt_one.trans_le (v625252 hC hx h)).ne'
  have s1 : w694117 L Ω (v892529 K t) (v510590 K ({1, algebraMap Ω F t} : Finset F)) := fun V _ => by
    rw [w577806, w538253, ← IsScalarTower.algebraMap_apply]
  have t0 : t ≠ 0 := fun e => ht.trans (e ▸ isAlgebraic_zero)
  refine ⟨mul_left_cancel₀ d0 ?_, fun D => ?_, mul_left_cancel₀ d0 ?_, s1.v957874.w243037 (w583926 (w556082 _)), fun D hD => ?_⟩
  · have : w269440 Ω ({1, algebraMap Ω F t} : Finset F) = 0 := Finsupp.ext fun P => by
      rw [w042895.w144359 hC hL (by simpa using t0), hC.w041664 Ω F P t t0]
      simp
    rw [s1.v957874.right hB, key _ (w556082 _), this]
    simp [v211053.v957260]
  · induction D using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add D D' h h' =>
      obtain ⟨q, h⟩ := h
      obtain ⟨q', h'⟩ := h'
      exact ⟨q + q', by simp [h, h']⟩
    | single S q =>
      obtain ⟨F, _, _, _, _, _, y, h, hS⟩ := w511153 S.1
      choose a ha using hS
      have d0 := (zero_lt_one.trans_le (v625252 hC hx h)).ne'
      obtain ⟨s, hs, s0⟩ := S.2
      have a0 : algebraMap F K ∘ a ≠ 0 := Function.ne_iff.2 ⟨⟨s, hs⟩, by simpa [ha] using s0⟩
      have s2 : w694117 L Ω (Finsupp.single S 1) (v500975 (algebraMap F K ∘ a)) := fun V _ => by
        simp only [w016847, w546479 a0, Function.comp, ha]
        exact (Finset.sup_attach _ _).symm
      refine ⟨q * ((w574403 Ω a).v957260 / finrank Ω⟮y⟯ F), ?_⟩
      rw [← Finsupp.smul_single_one, map_smul, s2.v957874.right hB, Rat.smul_def]
      push_cast
      rw [← (hB.w482450 F y h _ a fun e => a0 (by simp [e])).fibre, mul_div_cancel_left₀ _ d0]
  · have s2 : w694117 L Ω (v510590 K ({1, x} : Finset K)) (v510590 K ({1, y} : Finset F)) := fun V _ => by
      rw [w538253, w538253, h]
      rfl
    have mv := w581554 hx h _ (List.mem_singleton_self _)
    have w253539 : y ≠ 0 := by simpa only [map_zero] using mv 0
    have : w269440 Ω ({1, y} : Finset F) = (v964276 Ω y).mapRange (fun n => max 0 (-n)) (by simp) :=
      Finsupp.ext fun P => by rw [w042895.w144359 hC hL w253539, Finsupp.mapRange_apply, v432712 hC.w907986 w253539]
    rw [s2.v957874.right hB, key _ (w556082 _), this, v211053.v957260, Finsupp.sum_mapRange_index fun _ => rfl, mul_one]
    exact_mod_cast (hC.w438562 Ω F _ mv).2
  · rw [s1.v957874.both hB w900565.rfl]
    exact w613959 hB (w556082 _) hD

end w439130.w893729.w657597
