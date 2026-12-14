import P.M55909

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w731238.w151598
open w357961 w357961.w075803 w357961.w560388 w357961.w560388.w779380 w439130.w906888 w903466

namespace w472802
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ζ : w745122 W n} {κ : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → w131897 → ZMod (p ^ n)}

omit [Fintype σ] in
theorem w028212 {β : σ} {T : Finset σ} (h : β ∉ T) : w344779 (insert β T) = Pi.single β 1 + w344779 T := by
  ext β' : 1
  by_cases e : β' = β
  · simp [w344779, e, h]
  · simp [w344779, e]

omit [Fintype σ] in
theorem w682781 : w344779 (∅ : Finset σ) = 0 := by
  ext β : 1
  simp [w344779]

theorem w361772 (d : w704127 ζ κ j E) : w616670 ζ j E 0 0 0 = 0 := by
  obtain ⟨_, _, zeta⟩ := d.ex.zeta
  have h := zeta.smul (w436391 0 E) 0 (w304597 n j 0 0) (d.w303764 0)
  have w : w304597 n j (0 : σ → ℝ≥0) 0 = 0 := funext fun q => by simp [w304597]
  simp only [zero_smul, w903466.v720974] at h
  change ζ (w436391 0 E) (w304597 n j 0 0) = 0
  rw [w]
  exact h

theorem w219078 (d : w704127 ζ κ j E) {β : σ} {T : Finset σ} (h : β ∉ T) :
    w616670 ζ j E 0 (w344779 (insert β T)) 0 = (d.v663616 β 0).up ⊞₂ w616670 ζ j E 0 (w344779 T) 0 := by
  have single := d.w622778 0 β
  simp only [Pi.zero_apply, Int.cast_zero] at single
  rw [← single, ← d.w657668, w028212 h, add_zero]

theorem w707426 {K : Type} [Field K] {M : w322504.{0} K} (φ : v879065 M) : w633124 φ 0 0 0 := fun a => by
  rw [sub_zero, w560912.w767154]
  split_ifs
  · exact le_top
  · exact (v747052.Sub.w257148 φ).le

theorem w974234 (d : w704127 ζ κ j E) {D : ℕ} {c : ℝ} (u : ∀ β, w891323 (d.v663616 β) D c)
    (ξ : w846893.w300491 p σ (w646443 p)) (β : σ) {y : W.M.F} {ε : ℝ}
    (h : w633124 ((u β).U (ξ β)).1 (d.v663616 β 0).up y ε) :
    w633124 (w836132 fun β => ((u β).U (ξ β)).1) (d.v663616 β 0).up y ε := by
  set f : σ → v879065 W.M := fun β => ((u β).U (ξ β)).1
  have w067924 : ∀ a b, Commute (f a) (f b) := fun a b => by
    rcases eq_or_ne a b with rfl | ne
    · exact Commute.refl _
    · exact ((u a).over (ξ a)).v796371 (d.w928108 ne) ((u b).over (ξ b))
  have mem : β ∈ (Finset.univ : Finset σ).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  have nd := Finset.nodup_toList (Finset.univ : Finset σ)
  have split : w836132 f = f β * ((Finset.univ.toList.erase β).map f).prod := by
    rw [w836132, ← List.prod_cons, ← List.map_cons]
    exact ((List.perm_cons_erase mem).map f).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun a b => w067924 a b))
  have w006465 : ∀ a, w080701.Stab ((Finset.univ.toList.erase β).map f).prod ((d.v663616 β 0).up.step a) := fun a =>
    List.prod_induction (fun φ => w080701.Stab φ _) (fun _ _ h h' => h.mul h') (w080701.Stab.v122109 _) fun x hx => by
      obtain ⟨β', hβ', rfl⟩ := List.mem_map.1 hx
      have ne : β' ≠ β := (nd.mem_erase_iff.1 hβ').1
      exact (u β').w809559 (ξ β') fun z => (d.w928108 ne z 0).1 a
  rw [split]
  simpa using h.mul (w633124.w480367 w006465)

end w472802

open w472802 in
theorem w219512 : w472802 := by
  intro p _ _ W n ζ κ σ _ _ j E d D c u ξ t cone ε w162960 w527712 shift T
  induction T using Finset.induction_on with
  | empty =>
    rw [w682781, w361772 d, w162960, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact w707426 _
  | insert β T hβ ih =>
    rw [w219078 d hβ, w527712 β T hβ, Finset.card_insert_of_notMem hβ, Nat.cast_succ, add_one_mul]
    exact ((w974234 d u ξ β (shift β)).box ih).mono (add_comm _ _).le

end w439130.w906888.w731238.w151598
