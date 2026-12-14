import P.M25068
import P.M14851

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w517416
variable {p : ℕ} [Fact p.Prime]

theorem w176953 [NeZero p] (y : v608917 p) : w012146 (w306335 y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [w306335] at this

end w517416

open w517416 in
theorem w240513 : w517416 := by
  intro lim w581994 levels w394080 p _ _ W _ D S U lam m hU hI ok o ho ξ w005195 ι w920358 c t hξ w474137 w418967 hunif
  by_cases hc : o + 1 ≤ c ∨ t = 0
  · refine w581994 p W D S U lam m hU hI ok o ho ξ w005195 hξ w474137 _ _ hunif (w176953 _) fun k => ?_
    cases k
    · exact ⟨1, by simp [w306335]⟩
    · refine ⟨0, ?_⟩
      simp only [w306335, Matrix.of_apply, ite_true, Int.cast_zero, sub_zero]
      rcases hc with hc | hc
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hc) _
      · simp [hc]
  push Not at hc
  obtain ⟨hc, ht⟩ := hc
  have w734129 : c ≤ o := Nat.lt_succ_iff.1 hc
  set u : (w702044 p)ˣ := Units.mk0 t ht
  set X := w357546 ι (v663444 1 : w617383 p m)
  set V := w523928 w920358 X 0 with hV
  set V' : Bool → w131897 → ZMod (p ^ (o + 1)) := fun b ω => w080701.v040221 p (o + 1) (V b ω) with hV'
  set e : Unit × Fin (m + 1) → ℝ≥0 := Pi.single ((), ⟨o, ho⟩) 1
  set e' : Unit × Fin (o + 1) → ℝ≥0 := Pi.single ((), Fin.last o) 1 with w681963
  set w579066 : Matrix Unit Bool (v608917 p) := w306335 ((p : v608917 p) ^ c) with hw0
  have w932893 : w369767 fun ω b => V' b ω := w095198 hunif (k := fun _ => o + 1) fun _ => by omega
  obtain ⟨⟨N, hN, w070485, w070265⟩, N', hN', w435227, w516984⟩ :=
    levels p W D S U lam m hU hI ok o ho ξ w005195 ι w920358 hξ w474137 w418967 hunif
  obtain ⟨C, hC⟩ := w394080 p W D S U lam m hU hI ok o ho ι c u w920358 N N' w734129 w418967 hunif w070485 w070265 w435227 w516984
  have hint : w005195 V' w579066 e' = ξ V w579066 e :=
    w581994 p W D S U lam m hU hI ok o ho ξ w005195 hξ w474137 V w579066 hunif (w176953 _) fun k => by
      cases k
      · exact ⟨1, by simp [hw0, w306335]⟩
      · exact ⟨(p : ℤ) ^ c, by simp [hw0, w306335]⟩
  have hy : w005195 V' w579066 e' = S.G (w868153 U) (o + 1) (o + 1)
      (fun ω => w080701.v040221 p (o + 1) (w920358 ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)) := by
    set L : Bool → ℤ := fun b => if b then (p : ℤ) ^ c else 1 with hL
    have w831488 : L false = 1 := rfl
    have w908846 : (Matrix.of fun (_ : Unit) β => ((L β : ℤ) : v608917 p)) = w579066 := by
      ext _ b
      cases b <;> simp [hL, hw0, w306335]
    have hY := w248249.w773667 w932893 L w831488
    rw [← w908846, w248249.w571412 w474137.2 w932893 L w831488, w681963, S.w092956 ok.pf hY, Fin.val_last]
    congr 1
    funext ω
    have hle : o + 1 ≤ m + 1 := by omega
    simp only [Fintype.sum_bool, hL, hV', hV, w523928, ite_true, Bool.false_eq_true, ite_false, zero_mul, add_zero,
      Int.cast_one, one_mul, Int.cast_pow, Int.cast_natCast]
    rw [w080701.w315292 hle, w080701.w574632 hle, w080701.w659106 hle (_ ^ c), map_pow, map_natCast]
    ring
  have htu : ((u : (w702044 p)ˣ) : w702044 p) = t := rfl
  have hx : w775657 p (fun D => w287216 (N.tor p D (w717125 D u)) • S.G (w868153 U) (o + 1) (o + 1)
      (fun ω => w080701.v040221 p (o + 1) (w920358 ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (ξ V (w306335 ((p : v608917 p) ^ c * WittVector.teichmuller p t)) e) := by
    have h : w775657 p (fun D => w287216 (N.tor p D (w717125 D u)) • ξ V w579066 e) (ξ V (w419834 true u w579066) e) :=
      hN.2 w579066 e u (w176953 _)
    have w890153 : w419834 true u w579066 = w306335 ((p : v608917 p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b <;> simp [w419834, hw0, w306335, htu, mul_comm]
    rw [w890153, ← hint, hy] at h
    exact h
  have hx' : w775657 p (fun D => w287216 (N'.tor p D (w717125 D u⁻¹)) • S.G (w868153 U) (o + 1) (o + 1)
      (fun ω => w080701.v040221 p (o + 1) (w920358 ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (w005195 V' (w306335 ((p : v608917 p) ^ c * WittVector.teichmuller p t)) e') := by
    have h : w775657 p (fun D => w287216 (N'.tor p D (w717125 D u⁻¹)) • w005195 V' w579066 e')
        (w005195 V' (w419834 false u⁻¹ w579066) e') :=
      hN'.2 w579066 e' u⁻¹ (w176953 _)
    have hfr : w012146 (w419834 false u⁻¹ w579066) := by
      refine linearIndependent_unique_iff.2 fun h0 => ?_
      have := congrFun h0 false
      simp [w419834, hw0, w306335, htu, ht] at this
    have hunit : w005195 V' (Matrix.of fun α l => WittVector.teichmuller p t * w419834 false u⁻¹ w579066 α l) e' =
        w005195 V' (w419834 false u⁻¹ w579066) e' := w474137.2.unit V' (w419834 false u⁻¹ w579066) e' (fun _ => WittVector.teichmuller p t) w932893 hfr
      fun _ => (Ne.isUnit ht).map (WittVector.teichmuller p)
    have w908846 : (Matrix.of fun α l => WittVector.teichmuller p t * w419834 false u⁻¹ w579066 α l) =
        w306335 ((p : v608917 p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b
      · simp [w419834, hw0, w306335, htu, ← map_mul, mul_inv_cancel₀ ht]
      · simp [w419834, hw0, w306335, mul_comm]
    rw [← hunit, w908846, hy] at h
    exact h
  exact w248249.w666648 lim hx' hx ⟨C, hC⟩

end w439130.w906888.w565755
