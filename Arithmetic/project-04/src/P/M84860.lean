import P.M32608
import P.M19154
import P.M92380
import P.M83412
import P.M75435

set_option autoImplicit false
noncomputable section
namespace w803620.w417437
open Filter Submodule Set w043171
open w740347.w196953 (w727035 w452652 w398963 w878349 w199037)
open w740347.w821864 (w682062 w696482 v035323)
open w848704 (w687479)

theorem w711833 {K : Type} [Field K] [Algebra w687479 K] (h : v021549 w687479 K) : w682062 w687479 K :=
  have := w684624 w687479 K
  ⟨h, v675756⟩

theorem w882095 : w803620.w941574 := by
  intro pow w395834 Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D w442252 tb w357546 w281695 gt
  obtain ⟨W, hW⟩ := w740347.w821864.v144078 (k := w687479)
  obtain ⟨m, m1, c, l, b, E, V, F, w249025, w465394, w537404, -, w113447, hF, h⟩ := w395834 Ω R τ κ t y D w442252 tb w357546 w281695 gt W hW
  obtain ⟨r, ψ, li, rfl⟩ := v072991 w249025
  refine ⟨m, by omega, c, l, r, b, ψ, fun i => w113447 _ (subset_span ⟨i, rfl⟩), fun n L _ _ _ _ ι hι => ?_⟩
  obtain ⟨M, w524152, hM, ev⟩ := h (Fin n) L ι hι
  have r1 := w711833 w442252
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R w357546.fg w281695 L (Fin n) ι hι
  have r2 : w682062 w687479 R := w711833 (w442252.trans w357546.fg)
  have w080042 : w682062 w687479 L := w711833 (w442252.trans fL)
  obtain ⟨e, w038366, e0⟩ := (Submodule.ne_bot_iff E).1 w465394
  have mem : ∏ i, ι i e ∈ span Ω (M : Set L) := by
    obtain ⟨w456038, -, w303567, w824431⟩ := w740347.w821864.w537204 W hW Ω L
    have fr : ∃ᶠ p in w727035, p % m = 1 := w473136 m1
    obtain ⟨p, p1, ⟨⟨o⟩, -⟩, w042049, w182631, w682313, w734003⟩ := (fr.and_eventually (w456038.and ((w303567 _ (finite_singleton (∏ i, ι i e))).and
      ((w824431 _ _ (fg_span (finite_singleton (∏ i, ι i e))) (w077518 w524152)).1.and ((hW.mem R e).and ev))))).exists
    refine w182631.2.2 ?_ (mem_span_singleton_self _)
    rw [w042049.1, image_singleton, span_singleton_le_iff_mem]
    have := w734003 p1 _ rfl (subset_span ⟨fun _ => e, fun _ => (hF p e).1 w038366 w682313, rfl⟩)
    refine span_mono ?_ this
    rintro a ⟨-, g, w285131, rfl⟩
    exact ⟨g, subset_span w285131, rfl⟩
  obtain ⟨a, w243174, a0⟩ := v233583 ψ ι (ind _ ψ li) (w537404 w038366) e0 M (fun g hg => (hM g hg).2) mem
  exact ⟨a, (hM _ w243174).1, a0⟩

end w803620.w417437
