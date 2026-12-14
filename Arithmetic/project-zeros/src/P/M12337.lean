module
public import P.M78876
public import P.M57117

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace w883580.Field
open w357961

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

section w637795
variable {R : Type} [CommRing R] {M : w924590.{0} R} {ι : Type} [Fintype ι]

theorem w100135 (A B : M.tov747052.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  have h := M.rel_map (1 : Matrix ι ι R) A B
  simpa only [v747052.Sub.v117787, v747052.Sub.w814341] using h

theorem w610480 {A A' : M.tov747052.Sub ι} (h : A ≤ A') (B : M.tov747052.Sub ι) : M.rel A B ≤ M.rel A' B := by
  calc M.rel A B ≤ M.rel A A' + M.rel A' B := M.w668624 A A' B
    _ = M.rel A' B := by rw [M.w644840 h, zero_add]

theorem w292405 (A : M.tov747052.Sub ι) {B B' : M.tov747052.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  calc M.rel A B' ≤ M.rel A B + M.rel B B' := M.w668624 A B B'
    _ = M.rel A B := by rw [M.w644840 h, add_zero]

theorem w338162 (A A' B : M.tov747052.Sub ι) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B := by
  rw [← w100135 (A ⊔ A') B, sup_assoc, M.rel_add (le_sup_right : B ≤ A' ⊔ B) le_sup_right,
    w100135, w100135]
  exact add_le_add (w292405 A le_sup_right) le_rfl

theorem w632762 (A B B' : M.tov747052.Sub ι) : M.rel A (B ⊓ B') ≤ M.rel A B + M.rel A B' := by
  rw [← M.w961613 A (B ⊓ B')]
  calc M.rel A (A ⊓ (B ⊓ B')) ≤ M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ (B ⊓ B')) := M.w668624 _ _ _
    _ = M.rel A B + M.rel (A ⊓ B) B' := by rw [M.w961613, ← inf_assoc, M.w961613]
    _ ≤ M.rel A B + M.rel A B' := add_le_add le_rfl (w610480 inf_le_left B')

theorem w722360 (A : M.tov747052.Sub ι) {B C : M.tov747052.Sub ι} (h : B ≤ C) : M.rel (A ⊔ B) C = M.rel A C := by
  rw [← w100135 (A ⊔ B) C, sup_assoc, sup_eq_right.2 h, w100135]

end w637795

theorem w773985 {R : Type} [CommRing R] {M : v747052.{0} R} {ι : Type} [Fintype ι] {a c : M.Sub ι} (b : M.Sub ι)
    (h : a ≤ c) : (a ⊔ b) ⊓ c = a ⊔ b ⊓ c := by
  apply Subtype.ext
  simp only [v747052.Sub.v105341, v747052.Sub.v836936]
  exact sup_inf_assoc_of_le _ (v747052.Sub.v186788.1 h)

section Stable
variable (T : v556251) (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ]

theorem w774424 {S S' : T.Sub (κ × D)} (h : w937777 T ω S) (h' : w937777 T ω S') :
    w937777 T ω (S ⊔ S') := fun a => by
  unfold w711097 w796711 at *
  rw [v747052.Sub.v732127]
  exact sup_le_sup (h a) (h' a)

theorem w655325 {S S' : T.Sub (κ × D)} (h : w937777 T ω S) (h' : w937777 T ω S') :
    w937777 T ω (S ⊓ S') := fun a => by
  unfold w711097 w796711 at *
  exact le_inf ((v747052.Sub.v146988 _ inf_le_left).trans (h a)) ((v747052.Sub.v146988 _ inf_le_right).trans (h' a))

theorem w719399 : w937777 T ω (⊥ : T.Sub (κ × D)) := fun a => by
  unfold w711097 w796711; rw [v747052.Sub.v985778]

end Stable

namespace w823327
variable {T : v556251} {ω : Module.Basis D ℤ O} {f : ℕ} (w382319 : w823327 T ω f) {κ : Type} [Fintype κ]

theorem w899903 [DecidableEq κ] (A : w382319.Q.tov747052.Sub κ) : w937777 T ω (w382319.J κ A) :=
  (w382319.w471810 (w382319.J κ A)).1 ⟨A, rfl⟩

theorem w789769 [DecidableEq κ] {S : T.Sub (κ × D)} (h : w937777 T ω S) : ∃ A, w382319.J κ A = S :=
  (w382319.w471810 S).2 h

theorem w013170 (A B : w382319.Q.tov747052.Sub κ) : w382319.J κ (A ⊔ B) = w382319.J κ A ⊔ w382319.J κ B := by
  classical
  obtain ⟨X, hX⟩ := w382319.w789769 (w774424 T ω (w382319.w899903 A) (w382319.w899903 B))
  apply le_antisymm
  · rw [← hX]
    refine (w382319.J κ).le_iff_le.2 (sup_le ((w382319.J κ).le_iff_le.1 ?_) ((w382319.J κ).le_iff_le.1 ?_)) <;> rw [hX]
    exacts [le_sup_left, le_sup_right]
  · exact sup_le ((w382319.J κ).monotone le_sup_left) ((w382319.J κ).monotone le_sup_right)

theorem w654963 (A B : w382319.Q.tov747052.Sub κ) : w382319.J κ (A ⊓ B) = w382319.J κ A ⊓ w382319.J κ B := by
  classical
  obtain ⟨X, hX⟩ := w382319.w789769 (w655325 T ω (w382319.w899903 A) (w382319.w899903 B))
  apply le_antisymm
  · exact le_inf ((w382319.J κ).monotone inf_le_left) ((w382319.J κ).monotone inf_le_right)
  · rw [← hX]
    refine (w382319.J κ).le_iff_le.2 (le_inf ((w382319.J κ).le_iff_le.1 ?_) ((w382319.J κ).le_iff_le.1 ?_)) <;> rw [hX]
    exacts [inf_le_left, inf_le_right]

theorem w002269 : w382319.J κ ⊥ = ⊥ := by
  classical
  obtain ⟨X, hX⟩ := w382319.w789769 (w719399 T ω (κ := κ))
  exact le_antisymm (((w382319.J κ).monotone bot_le).trans hX.le) bot_le

open Classical in
def w958161 (S : T.Sub (κ × D)) : w382319.Q.tov747052.Sub κ := if h : ∃ A, w382319.J κ A = S then h.choose else ⊥

theorem w112363 [DecidableEq κ] {S : T.Sub (κ × D)} (h : w937777 T ω S) : w382319.J κ (w382319.w958161 S) = S := by
  have h' := w382319.w789769 h
  unfold w958161
  rw [dif_pos h']
  exact h'.choose_spec

theorem v557380 (hf : 0 < f) (A B : w382319.Q.tov747052.Sub κ) :
    w382319.Q.rel A B = (f : ℝ≥0∞)⁻¹ * T.rel (w382319.J κ A) (w382319.J κ B) := by
  have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
  rw [w382319.w549798, ← mul_assoc, ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top f), one_mul]

theorem w142723 (hf : 0 < f) (A B : w382319.Q.tov747052.Sub κ) :
    w382319.Q.rel A B ≠ ∞ ↔ T.rel (w382319.J κ A) (w382319.J κ B) ≠ ∞ := by
  have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
  rw [w382319.w549798]
  constructor
  · intro h
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top f) h
  · intro h h'
    exact h (by rw [h', ENNReal.mul_top h0])

theorem w670453 {α : Type} {l : Filter α} (hf : 0 < f) (A B : α → w382319.Q.tov747052.Sub κ)
    (h : Tendsto (fun a => T.rel (w382319.J κ (A a)) (w382319.J κ (B a))) l (𝓝 0)) :
    Tendsto (fun a => w382319.Q.rel (A a) (B a)) l (𝓝 0) := by
  simp_rw [w382319.v557380 hf]
  have := ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.inv_ne_top.2 (show (f : ℝ≥0∞) ≠ 0 by exact_mod_cast hf.ne')))
  simpa using this

end w823327

end w883580.Field
