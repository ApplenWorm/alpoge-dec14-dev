import P.M72494
import P.M14953
import P.M67678
import P.M81831

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open w357961 w357961.w075803 w903466 w357961.w560388 w357961.w080701

namespace w439130.w906888.w565755.w569116.w843187

variable {p : ℕ} [Fact p.Prime]

theorem w161759 {M M' : w322504.{0} (w702044 p)} {Λ : w904492.w143928 (w702044 p)} (φ : M.tov747052.Hom M'.tov747052) (hφ : w322504.w289513 φ)
    (c : w904492.w628217 Λ M) : (c.hom φ (hφ Unit)).v593690 ≤ c.v593690 :=
  MeasureTheory.lintegral_mono fun a => by
    simp only [w904492.w628217.hom, w560912.w040377]
    exact w904492.w775528.w642733 _ _ _

theorem w264557 (k : ℕ) (u : w702044 p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p u) = WittVector.teichmuller p (u ^ p ^ k) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i
    rw [WittVector.coeff_frobenius_charP]
    rcases i with _ | i
    · rw [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_zero, ← pow_mul, ← pow_succ]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos, WittVector.teichmuller_coeff_pos _ _ _ i.succ_pos,
        zero_pow (Fact.out : p.Prime).ne_zero]

theorem w209022 (k : ℕ) (t : w702044 p) :
    (WittVector.frobenius)^[k] (WittVector.teichmuller p (w945090 k t)) = WittVector.teichmuller p t := by
  rw [w264557, w945090, ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply,
    RingEquiv.apply_symm_apply]

theorem w666648 (lim : w521680) {M : w322504.{0} (w702044 p)} {x y : M.F} (h : w775657 p (fun _ => x) y) :
    x = y :=
  (lim p M fun _ => x).2.1 x y ⟨0, Eventually.of_forall fun _ => by simpa using w623087.v419109 x le_rfl⟩ h

end w439130.w906888.w565755.w569116.w843187

namespace w439130.w906888.w565755.w569116
open w843187 w292320 w235018 w639570

open Classical in
theorem w234117 : w843187 := by
  intro lim w059429 p _ _ W n ζ ξ κ hn hp ex rule tr fr act A _ _ Z α γ j F hαγ w512847
  obtain ⟨b, hb⟩ := act (fun _ : Unit => (j : ℕ)) (fun _ => j.2) (w701434 Z α γ) (w590648 w512847 hαγ)
  set X := b.X ()
  have hX : w560354 X := w059429 p _ _ _ X hp
  have w718892 : ((X.w284285 0).map (b.w553964 ())).up = w169362 (b.w553964 ()) (X.ζ (v657442 (v663444 0))) := by
    simp [w816164.map, w248723.w744189, w560388.v642264]
  have fibre : ∀ t : w702044 p, w169362 (b.w553964 ()) (w912045.v004607 X 0 1 (t : OnePoint (w702044 p))) =
      ξ Z (w470101 α γ (WittVector.teichmuller p t) 1) (w646265 α γ j) := by
    intro t
    rw [w334709 fr w512847 hαγ, ← w662368 b fr w512847]
    obtain ⟨c₂, hc₂⟩ := hb () (WittVector.teichmuller p t)
    by_cases ht : t = 0
    · subst ht
      have h0 : w169362 (b.w553964 ()) (X.ζ (v657442 (v663444 0))) =
          ξ (w701434 Z α γ) (w442346 () (WittVector.teichmuller p 0)) (Pi.single ((), j) 1) := by
        refine w666648 lim ⟨c₂, hc₂.mono fun D hD => ?_⟩
        have := hD 0 (by rw [WittVector.teichmuller_zero]; exact Function.iterate_fixed (map_zero _) _)
        rwa [w841286, map_one, one_smul, w718892] at this
      rw [w660138, w169362, w322504.w127528, ← w169362, ← w169362, h0]
    · obtain ⟨c₁, hc₁⟩ := w539500 X hp hX (Units.mk0 t ht)
      refine (w666648 lim ⟨c₂ + c₁, (hc₂.and hc₁).mono fun D ⟨h₂, h₁⟩ => ?_⟩).symm
      have e₂ := (h₂ _ (w209022 (D + j) t)).symm.box (w623087.v419109 (w169362 (b.w553964 ())
        ((b.X ()).ζ (v657442 ((p : ZMod (p ^ ((j : ℕ) + 1))) • v663444 1)))) le_rfl)
      have e₁ := (w088271 (b.w553964 ())).2 h₁
      rw [w169362, w322504.w127528, ← w169362, ← w169362, w338355, ← w718892] at e₁
      refine (e₂.trans e₁).mono (le_of_eq ?_)
      ring
  have w832098 : w470101 α γ (WittVector.teichmuller p (0 : w702044 p)) (1 : Matrix A A (v608917 p)) = 1 := by
    ext x l
    simp [w470101, w771942, WittVector.teichmuller_zero]
  have w348061 : w169362 (b.w553964 ()) (w912045.v004607 X 0 1 ((0 : w702044 p) : OnePoint (w702044 p))) = ξ Z 1 (w646265 α γ j) := by
    rw [fibre, w832098]
  have w232419 : w225675 (w235018.w482450 X) = w225675 (ξ Z 1 (w646265 α γ j)) := by
    rw [← w348061, w169362, w134785, ← w235018.w406790, w904492.w628217.w528274]
  have w804380 : ∀ x y : (b.Ω ()).F, w530770 x y = w530770 (w169362 (b.w553964 ()) x) (w169362 (b.w553964 ()) y) := fun x y =>
    (w322504.w948989 _ _ x y).symm
  obtain ⟨g₁, g₂, g₃⟩ := w011121 (j := j) fr w512847 hαγ
  have hsum : w530770 (X.w110838 0).up (w912045.v004607 X 0 1 ((0 : w702044 p) : OnePoint (w702044 p))) +
      w530770 (X.w110838 0).w807418 (w912045.v004607 X 0 1 ∞) ≤ κ := by
    have w224517 : w530770 (w912045.v004607 X 0 1 ∞) (X.w110838 0).up + w530770 (w912045.v004607 X 0 1 ∞) (X.w110838 0).w807418 ≤ 0 := by
      have := w828581 (w912045.v004607 X 0 1 ∞) (X.w110838 0).up (X.w110838 0).w807418
      rwa [(X.w110838 0).w224517, w087532] at this
    rw [w044525 (X.w110838 0).w807418, w804380, w248723.w778701, w126339 b fr w512847, w348061, g₁]
    rw [w044525, w804380 (X.w110838 0).up, w248723.w778701, w126339 b fr w512847, w175757, w735376 b fr w512847, g₂] at w224517
    rw [w175757]
    linarith
  have hgen : ∃ a c : w702044 p, a ≠ c ∧ a ≠ 0 ∧ a ≠ 1 ∧ c ≠ 0 ∧ c ≠ 1 ∧
      κ ≤ w225675 (w235018.w482450 X) ^ 2 - w530770 (w912045.v004607 X 0 1 (a : w702044 p)) (w912045.v004607 X 0 1 (c : w702044 p)) := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (w702044 p))
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({0, 1, a} : Finset (w702044 p))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha hc
    refine ⟨a, c, Ne.symm hc.2.2, ha.1, ha.2, hc.1, hc.2.1, ?_⟩
    rw [w804380, fibre, fibre, w347626 fr w512847 hαγ (Ne.symm hc.2.2), w232419, g₃]
    linarith
  obtain ⟨fin, dg, con⟩ := w235018.w542394 X (w175757 X) hsum hgen
  have w105040 := w161759 (b.φ ()) (b.w553964 ()) (w235018.w482450 X)
  refine ⟨(w235018.w482450 X).hom (b.φ ()) (b.w553964 () Unit), ne_top_of_le_ne_top fin w105040, ?_, ∅, Finset.disjoint_empty_left F,
    fun t _ t' ht' => ?_⟩
  · rw [w272623 hαγ]
    exact (ENNReal.toReal_mono fin w105040).trans dg
  · have hf : ((w235018.w482450 X).hom (b.φ ()) (b.w553964 () Unit)).v892529 (t : OnePoint (w702044 p)) =
        ξ Z (w470101 α γ t' 1) (w646265 α γ j) := by
      rw [w904492.w628217.w884748, w235018.w406790, ← w169362, fibre, w631988 fr w512847 hαγ t', ht']
    refine ⟨hf, ?_⟩
    have key : w225675 (w235018.w482450 X) ^ 2 ≤
        ((w235018.w482450 X).hom (b.φ ()) (b.w553964 () Unit)).v748064 t (((w235018.w482450 X).hom (b.φ ()) (b.w553964 () Unit)).v892529 t) := by
      rw [w904492.w628217.w884748, w904492.w628217.w199524]
      exact con t
    rw [hf, w232419] at key
    exact key

end w439130.w906888.w565755.w569116
