module
public import P.M71243
public import P.M17281
public import P.M79224
public import P.M12131
import P.M54361
import P.M03688

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [w523590 k K]

theorem w185055 {t : K} (ht : w903725 k t) :
    ∃ res : k → k⟮t⟯ →ₗ[k] k, (∀ a, v370472.w392644 k (res a) (AdjoinSimple.gen k t) {a}) ∧
      ∀ (a : k) (g : K), w081683 k t (w222366 t a g) = res a (Algebra.trace k⟮t⟯ K g) := by
  classical
  let := w610369 (k := k) ht
  have hg := w012463 (k := k) ht
  set ξ := AdjoinSimple.gen k t with hξ
  have hB : ∀ a : k, ∃ b : v921748 k k⟮t⟯, 0 < b.v121985 (ξ - algebraMap k k⟮t⟯ a) ∧
      b.v121985 (ξ - algebraMap k k⟮t⟯ a) = 1 := fun a => (w254464 ht a).exists
  choose B hB using hB
  let res : k → k⟮t⟯ →ₗ[k] k := fun a =>
    { toFun := v711957 k ξ (B a)
      map_add' := w484795 hg (B a)
      map_smul' := fun c h => by
        rw [Algebra.smul_def, w544606 hg, RingHom.id_apply, smul_eq_mul] }
  refine ⟨res, fun a => ?_, fun a g => ?_⟩
  · have hlt : (B a).1 (ξ - algebraMap k k⟮t⟯ a) < 1 := by
      have w713276 : ξ - algebraMap k k⟮t⟯ a ≠ 0 := fun e => hg.1 (by
        rw [sub_eq_zero.1 e]
        exact isAlgebraic_algebraMap _)
      exact ((B a).v456744 w713276).1 (hB a).1
    have w074061 : (B a).1 ξ ≤ 1 := by
      rw [show ξ = (ξ - algebraMap k k⟮t⟯ a) + algebraMap k k⟮t⟯ a by ring]
      exact (B a).1.map_add_le hlt.le (w425345 _ a)
    refine ⟨hg.1, fun G D hD => ?_, fun b hb => ?_, fun b hb n hn => ?_⟩
    · have w838079 := hD a rfl
      have hdiff : (B a).1 (aeval ξ D - algebraMap k k⟮t⟯ (D.eval a)) < 1 := by
        have e : aeval ξ D - algebraMap k k⟮t⟯ (D.eval a) =
            (ξ - algebraMap k k⟮t⟯ a) * aeval ξ (D /ₘ (X - C a)) := by
          conv_lhs => rw [← modByMonic_add_div D (X - C a), modByMonic_X_sub_C_eq_C_eval]
          simp
        rw [e, map_mul]
        exact mul_lt_one_of_lt_of_le hlt (w814209 _ w074061 _)
      have w348618 : (B a).1 (aeval ξ D) ≤ 1 := w814209 _ w074061 _
      have w440798 : 1 ≤ (B a).1 (aeval ξ D) := by
        refine le_of_not_gt fun h => w838079 ?_
        rw [← (B a).w362701 hdiff]
        exact ((B a).w406644 w348618).2 h
      refine w694222 hg (B a) ?_
      rw [map_mul, map_div₀]
      refine mul_le_one' ?_ (w182509 (B a) w074061)
      exact div_le_one_of_le₀ ((w814209 _ w074061 _).trans w440798) zero_le
    · rw [Set.mem_singleton_iff.1 hb]
      change v711957 k ξ (B a) _ = 1
      have := w972126 hg a 1 (B a) (hB a).1
      rw [pow_one] at this
      rw [this, (hB a).2]
      simp
    · rw [Set.mem_singleton_iff.1 hb]
      change v711957 k ξ (B a) _ = 0
      rw [w972126 hg a n (B a) (hB a).1]
      simp only [show n ≠ 1 by omega, ↓reduceIte]
  · have w846707 : t - algebraMap k K a ≠ 0 := fun e => ht.1 (by
      rw [sub_eq_zero.1 e]
      exact isAlgebraic_algebraMap _)
    change _ = v711957 k ξ (B a) _
    rw [← w660123 ht g (B a), w081683]
    refine finsum_congr fun Q => ?_
    rw [finsum_eq_if]
    have hiff : (w334683 t).v163401 Q = B a ↔ Q.1 (t - algebraMap k K a) < 1 :=
      (w412602 ht a Q (B a) (hB a).1).trans (Q.v456744 w846707)
    by_cases h : Q.1 (t - algebraMap k K a) < 1
    · simp only [w222366, h, hiff.2 h, ↓reduceIte]
    · simp only [w222366, h, mt hiff.1 h, ↓reduceIte]
      simpa using w544606 ht Q 0 0

end w439130.w250134
