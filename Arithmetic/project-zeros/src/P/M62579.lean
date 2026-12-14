module

public import P.M00506
import Q.M09019

@[expose] public section


open Finset

namespace w357961.v816579.w261637

theorem w282220 {O : w724855} (h : ¬ w219943 O) {V : Type} {F : v412880 V} (hF : F.v974137 O)
    (a b c e : V) :
    F.d a c + F.d b e ≤ max (F.d a b + F.d c e) (F.d a e + F.d b c) := by
  by_contra hc
  exact h ⟨F.v663963 ![a, b, c, e], hF.v663963 _, by simpa using not_le.1 hc⟩

def w740776 {V E E' : Type} [Fintype E] [Fintype E'] (en : E → Bool → V) (en' : E' → Bool → V)
    (a : E → ℝ) (a' : E' → ℝ) : (V → V → ℝ) →ₗ[ℝ] ℝ where
  toFun D := ∑ e, a' e * D (en' e false) (en' e true) - ∑ e, a e * D (en e false) (en e true)
  map_add' D D' := by
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
    ring
  map_smul' c D := by simp [mul_sub, mul_sum, mul_left_comm c]

private theorem w753953 {V E : Type} [Fintype E] (en : E → Bool → V) (a : E → ℝ) (S : V → Prop)
    [DecidablePred S] :
    ∑ e, a e * (if S (en e false) ↔ S (en e true) then 0 else 1) =
      ∑ e with ¬ (S (en e false) ↔ S (en e true)), a e := by
  rw [sum_filter]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp_all

theorem w339082 {O : w724855} (h : ¬ w219943 O) {V E E' : Type} [Fintype V] [Fintype E]
    [Fintype E'] (en : E → Bool → V) (en' : E' → Bool → V) (a : E → ℝ) (a' : E' → ℝ)
    (hc : ∀ (S : V → Prop) [DecidablePred S], ∑ e with ¬ (S (en e false) ↔ S (en e true)), a e ≤
      ∑ e with ¬ (S (en' e false) ↔ S (en' e true)), a' e) (F : v412880 V) (hF : F.v974137 O) :
    ∑ e, a e * F.d (en e false) (en e true) ≤ ∑ e, a' e * F.d (en' e false) (en' e true) := by
  classical
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · have : IsEmpty E := ⟨fun e => hV.false (en e false)⟩
    have : IsEmpty E' := ⟨fun e => hV.false (en' e false)⟩
    simp
  have : Inhabited V := ⟨o⟩
  set G : V → V → ℝ := fun u v => (F.d u o + F.d v o - F.d u v) / 2 with hG
  have key := w552359.w867326 (w740776 en en' a a') (fun S => by
      simp only [w740776, LinearMap.coe_mk, AddHom.coe_mk]
      rw [w753953, w753953]
      exact sub_nonneg.2 (hc S)) _ G rfl
    (fun u v => by have := F.w707229 u o v; rw [F.v866139 o v] at this; simp only [hG]; linarith)
    (fun u v => by simp only [hG, F.v866139 u v]; ring)
    (fun u v w => by
      rcases le_max_iff.1 (w282220 h hF u v w o) with h1 | h1
      · exact (min_le_left _ _).trans (by simp only [hG]; linarith)
      · exact (min_le_right _ _).trans (by simp only [hG]; linarith))
  have hd : (fun u v => G u u + G v v - 2 * G u v) = F.d := by
    funext u v
    simp only [hG, v412880.w471543]
    ring
  rw [hd] at key
  simpa [w740776, sub_nonneg] using key

end w357961.v816579.w261637
