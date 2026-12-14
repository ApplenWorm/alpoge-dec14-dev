module

public import P.M57794
public import P.M62502

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace w920300.v493898.w704916.w291986

open w357961 w883580 w883580.Field w903466 w920300.v493898.w704916
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w271979 {k : ℕ} (E : h.w555175 k) (h₀ : E.w932892 (0, 1)) : v231836 h E (fun _ => (0 : h.W.M.F)) 1 = 0 := by
  classical
  have hV : v515891 h (fun _ => (0 : h.W.M.F)) 1 =
      w904492.w264436 fun p : Fin k × Fin (2 * 1) => if (p.2 : ℕ) = 0 then ⊥ else ⊤ := by
    unfold v515891
    congr 1
    funext p
    rw [w560912.w767154]
    have := p.2.isLt
    rcases Nat.lt_or_ge (p.2 : ℕ) 1 with h1 | h1
    · have h2 : (p.2 : ℕ) = 0 := by omega
      rw [if_pos h2, if_neg]
      rw [h2]; norm_num
    · have h2 : (p.2 : ℕ) = 1 := by omega
      rw [if_neg (show ¬ ((p.2 : ℕ) = 0) by omega), if_pos]
      rw [h2]; norm_num
  have hG : w528054 h E (fun _ => (0 : h.W.M.F)) 1 =
      w904492.w264436 fun m : Fin (w779527 k 1) => if (m : ℕ) < k then ⊤ else ⊥ := by
    apply v747052.Sub.ext
    intro x
    rw [w528054, w868153, v747052.Sub.v205885, v747052.Sub.v205885, w240270, hV, w904492.w380618, w904492.w380618]
    constructor
    · intro hx m
      split_ifs with hm
      · exact v747052.Sub.v900321 _
      · rw [v747052.Sub.v860310]
        funext u
        refine w681157.w255224 E h₀ x (fun v => ?_) m (not_lt.1 hm)
        have h0 := hx (v, ⟨0, by omega⟩)
        rw [if_pos rfl, v747052.Sub.v860310] at h0
        have w918091 := congrFun h0 ()
        rw [w830422, Pi.zero_apply] at w918091
        refine Eq.trans (Finset.sum_congr rfl fun m' _ => ?_) w918091
        split_ifs with h1
        · rw [w681157.w023346 E v _ rfl m' h1]
        · rw [w681157.w175578 E v _ rfl m' (not_lt.1 h1)]
    · intro hx p
      obtain ⟨v, i⟩ := p
      split_ifs with hp
      · rw [v747052.Sub.v860310]
        funext u
        rw [w830422]
        refine Finset.sum_eq_zero fun m' _ => ?_
        by_cases h1 : (m' : ℕ) < k
        · rw [w681157.w023346 E v i hp m' h1, _root_.zero_smul]
        · have hm' := hx m'
          rw [if_neg h1, v747052.Sub.v860310] at hm'
          rw [congrFun hm' (), Pi.zero_apply, _root_.smul_zero]
      · exact v747052.Sub.v900321 _
  have w448513 : h.W.v968609 (⊤ : h.W.M.Sub Unit) := v747052.v968609.gen h.W.w558743
  have w703229 : h.W.v968609 (⊥ : h.W.M.Sub Unit) := v747052.v968609.bot Unit
  unfold v231836
  rw [hG, hV, h.w488049 _ (fun m => by split_ifs; exacts [w448513, w703229]),
    h.w488049 _ (fun p => by split_ifs; exacts [w703229, w448513])]
  simp only [apply_ite h.w445346, h.w415814, h.w896942, ite_self, Finset.sum_const_zero, sub_zero]

end w920300.v493898.w704916.w291986
