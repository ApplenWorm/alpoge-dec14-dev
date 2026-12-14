module
public import P.M02168
public import P.M59365
public import P.M88703
public import P.M70893
public import P.M73837
public import P.M52114
public import P.M07574
public import P.M68071
public import P.M67268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w058697.w964673

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

section Origin

variable {w : w883580.w178017}

private lemma w580488 (p : w.A.M.F) : w225675 p = dist p 0 := by
  rw [← w809199 (0 : w.A.M.F) p, w305512, dist_comm]

private lemma w149028 : H (w886509 (∅ : Finset v642603)) = 0 := by
  unfold H
  have hs : ∀ c : ((n : ↥(∅ : Finset v642603)) → Fin (w855532.size (n : v642603))),
      (v780494 fun ω => w886509 (∅ : Finset v642603) ω = c) = 1 := by
    intro c
    have : (fun ω => w886509 (∅ : Finset v642603) ω = c) = fun _ => True :=
      funext fun ω => propext ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
    rw [this]
    simp [v780494]
  simp [hs]

private lemma w813119 {Γ : Type} (Z : w131897 → Γ) : v050344 Z (0 : w.A.M.F) := w357961.w080701.v887503.w918122 Z

private lemma w027408 (θ : ℝ≥0) : w225675 (v036057 w.A.tow058570 θ (0 : w.A.M.F)) = 0 := by
  have hB : (w036615.v114596 (∅ : Finset v642603)).Is (w886509 (∅ : Finset v642603)) := by
    rw [w063112.w420725]
    ext a b
    unfold w357961.w253013
    exact Iff.rfl
  rw [w705388 hB (w813119 _) θ]
  have hneg : w225675 (w457746 w.A.tow058570 (∅ : Finset v642603)) = 0 := by
    have h2 := (w222774 (W := w.A.tow058570) (∅ : Finset v642603)).2
    rw [w149028] at h2
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  have hB' : w036615.v480196 w.A.tow058570 (w036615.v114596 (∅ : Finset v642603)) = w457746 w.A.tow058570 ∅ := by
    simp [w036615.v480196, w036615.v114596]
  refine le_antisymm ?_ (w603083 _)
  calc w225675 (w831599 (w886509 ∅) (0 ⊞₂ θ • w036615.v480196 w.A.tow058570 (w036615.v114596 ∅)))
      ≤ w225675 (0 ⊞₂ θ • w036615.v480196 w.A.tow058570 (w036615.v114596 (∅ : Finset v642603))) := Lift.w775217 _ _
    _ ≤ w225675 (0 : w.A.M.F) + w225675 (θ • w036615.v480196 w.A.tow058570 (w036615.v114596 (∅ : Finset v642603))) :=
        w357961.w080701.v887503.w342624 _ _
    _ = 0 := by rw [w986523, w889675, hB', hneg]; simp

private lemma w815334 (R : ℝ) (hR : 0 ≤ R) : w032032 (0 : w.A.M.F) R := by
  refine ⟨?_, ?_⟩
  · simp [w560912.w767154, show -R ≤ 0 by linarith]
  · intro a ha
    simp [w560912.w767154, show ¬ a ≤ 0 by intro h; linarith]

private lemma w288101 : v477383.w318935 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

private lemma w597045 {Γ : Type} [Fintype Γ] {y y' : w889322 w Γ} (h : y.Y = y'.Y) : y = y' := by
  cases y
  cases y'
  cases h
  rfl

private lemma w620156 {Γ Φ : Type} [Fintype Γ] (c : ℝ≥0) (v : v617641)
    (T : Γ → Φ × Fin (0 + 1) → ℤ) : w889322.smul c (v211162 (w := w) 0 v T) = v477383.v665726 := by
  apply w597045
  funext X
  show c • w184575 (w := w) v T X = 0
  simp [w184575, w381257]

end Origin

section w166840

variable {w : w883580.w178017} {κ w990750 : ℕ} [NeZero w990750] {ϖ : ℝ≥0} {R : ℕ}

private lemma w656187 (hϖ : 0 < ϖ) (X : w131897 → w799124 ({0} : Finset (w536022 κ 0 → ℤ)) w990750) (hX : w369767 X) :
    dist ((w954675 (w := w) ({0} : Finset (w536022 κ 0 → ℤ)) w990750 ϖ R).Y X) 0 ≤ 66 / ϖ := by
  have hl : (fun i : Fin 3 => w889322.smul (w364621 (w071925 i))
      (v211162 (w := w) 0 (w071925 i) (w877402 ({0} : Finset (w536022 κ 0 → ℤ)) w990750))) =
      fun _ => (v477383.v665726 : w889322 w (w799124 ({0} : Finset (w536022 κ 0 → ℤ)) w990750)) :=
    funext fun i => w620156 _ _ _
  have h2 : v477383.w623087 (v477383.w482450 w999859 (1, 0) ϖ R
      fun _ => (v477383.v665726 : w889322 w (w799124 ({0} : Finset (w536022 κ 0 → ℤ)) w990750))) v477383.v665726 (2 * 0 + 22 / ϖ) := by
    refine v477383.w914079 w999859 w288101 (by norm_num) hϖ v477383.v665726 (fun Y hY => ?_)
    exact ⟨0, w815334 _ (by positivity), by simp [v477383.v665726]⟩
  have e2 := h2 X hX
  have hz : (v477383.v665726 : w889322 w (w799124 ({0} : Finset (w536022 κ 0 → ℤ)) w990750)).Y X = 0 := rfl
  rw [hz] at e2
  show dist ((3 : ℝ≥0) • (v477383.w482450 w999859 (1, 0) ϖ R fun i => w889322.smul (w364621 (w071925 i))
      (v211162 (w := w) 0 (w071925 i) (w877402 ({0} : Finset (w536022 κ 0 → ℤ)) w990750))).Y X) 0 ≤ _
  rw [hl, ← w580488, w889675, w580488]
  have w694113 : (66 : ℝ) / ϖ = 3 * (22 / ϖ) := by ring
  rw [w694113]
  push_cast
  linarith

private lemma w329811 (hϖ : 0 < ϖ) :
    v477383.w623087 (w954675 (w := w) ({0} : Finset (w536022 κ 0 → ℤ)) w990750 ϖ R) v477383.v665726 (66 / ϖ) :=
  fun X hX => w656187 hϖ X hX

private lemma w150874 (hϖ : 0 < ϖ) (X : w131897 → w799124 ({0} : Finset (w536022 κ 0 → ℤ)) w990750) (hX : w369767 X) :
    dist ((w204465 (w := w) ({0} : Finset (w536022 κ 0 → ℤ)) w990750 ϖ R).Y X) 0 ≤ 66 / ϖ := by
  have h1 : dist ((w204465 (w := w) ({0} : Finset (w536022 κ 0 → ℤ)) w990750 ϖ R).Y X)
      ((v477383.w145985 (5 * ((0 : ℕ) : ℝ≥0)) (v477383.v665726 : w889322 w (w799124 ({0} : Finset (w536022 κ 0 → ℤ)) w990750))).Y X) ≤
      66 / ϖ :=
    v477383.w623087.w145985 _ (w329811 hϖ) X hX
  have h0 : dist ((v477383.w145985 (5 * ((0 : ℕ) : ℝ≥0))
      (v477383.v665726 : w889322 w (w799124 ({0} : Finset (w536022 κ 0 → ℤ)) w990750))).Y X) 0 = 0 := by
    show dist (v036057 w.A.tow058570 _ 0) 0 = 0
    rw [← w580488]
    exact w027408 _
  have h3 := dist_triangle ((w204465 (w := w) ({0} : Finset (w536022 κ 0 → ℤ)) w990750 ϖ R).Y X)
    ((v477383.w145985 (5 * ((0 : ℕ) : ℝ≥0)) (v477383.v665726 : w889322 w (w799124 ({0} : Finset (w536022 κ 0 → ℤ)) w990750))).Y X) 0
  exact (le_trans h3 (add_le_add h1 h0.le)).trans_eq (add_zero _)

private lemma w101127 {N₁ : ℕ} (D : w536022 κ 0 → ZMod N₁) :
    Function.Bijective fun a : w799124 ({0} : Finset (w536022 κ 0 → ℤ)) w990750 => w137588 a D := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun b => (b.1, fun α => b.2 α - ((D α).val : ZMod w990750)), fun a => ?_, fun b => ?_⟩
  · simp [w137588, w961946]
  · refine Prod.ext rfl (funext fun α => ?_)
    show b.2 α - ((D α).val : ZMod w990750) + ((D α).val : ZMod w990750) = b.2 α
    ring

private lemma w138493 {N₁ : ℕ} [NeZero N₁] :
    v527728 fun p : w799124 ({0} : Finset (w536022 κ 0 → ℤ)) w990750 × (w536022 κ 0 → ZMod N₁) => w137588 p.1 p.2 := by
  intro c
  have e : {p : w799124 ({0} : Finset (w536022 κ 0 → ℤ)) w990750 × (w536022 κ 0 → ZMod N₁) // w137588 p.1 p.2 = c} ≃
      (w536022 κ 0 → ZMod N₁) :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨((c.1, fun α => c.2 α - ((d α).val : ZMod w990750)), d),
        Prod.ext rfl (funext fun α => by
          show c.2 α - ((d α).val : ZMod w990750) + ((d α).val : ZMod w990750) = c.2 α
          ring)⟩
      left_inv := fun p => by
        obtain ⟨⟨x, d⟩, h⟩ := p
        subst h
        apply Subtype.ext
        simp [w137588, w961946]
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, mul_comm]
  exact (Fintype.card_prod _ _).symm

end w166840

theorem w762728 {w : w883580.w178017} {sc : w816080} {g : w566519} {κ w990750 N₁ : ℕ} [NeZero w990750] [NeZero N₁] {ϖ : ℝ≥0}
    {R i₀ kl w202795 : ℕ} {o : ℝ} (hϖ : 0 < ϖ) (ho : 1000 / (ϖ : ℝ) ≤ o) :
    v477383.w623087 (w954675 (w := w) ({0} : Finset (w536022 κ 0 → ℤ)) w990750 ϖ R)
        (v477383.w062687 (5 * ((0 : ℕ) : ℝ≥0)) id (w204465 ({0} : Finset (w536022 κ 0 → ℤ)) w990750 ϖ R)) o ∧
    ∀ ζ : ∀ α : w536022 κ 0, w551197 w sc N₁ (w437361 g i₀ kl w202795 α),
      Le (w137588 (𝓔 := ({0} : Finset (w536022 κ 0 → ℤ))) (N₁ := N₁)) (w204465 (w := w) ({0} : Finset (w536022 κ 0 → ℤ)) w990750 ϖ R)
        (w889322.smul (5 * ((0 : ℕ) : ℝ≥0)) (w889322.v361912 fun α => (ζ α).tow889322)) o := by
  have hp : (0 : ℝ) ≤ 1 / (ϖ : ℝ) := by positivity
  have w718060 : (66 : ℝ) / ϖ = 66 * (1 / ϖ) := by ring
  have w159945 : (1000 : ℝ) / ϖ = 1000 * (1 / ϖ) := by ring
  have h5 : (5 * ((0 : ℕ) : ℝ≥0)) = 0 := by simp
  refine ⟨fun X hX => ?_, fun ζ => ⟨fun D => w101127 D, fun A X w611673 => ?_⟩⟩
  · show dist ((w954675 (w := w) ({0} : Finset (w536022 κ 0 → ℤ)) w990750 ϖ R).Y X)
      ((w204465 (w := w) ({0} : Finset (w536022 κ 0 → ℤ)) w990750 ϖ R).Y X ⊞₂
        (5 * ((0 : ℕ) : ℝ≥0)) • w851296 w.A.tow058570 fun o => id (X o)) ≤ o
    rw [h5, w903466.v720974, w360789]
    have h1 := w656187 (w := w) (R := R) hϖ X hX
    have h2 := w150874 (w := w) (R := R) hϖ X hX
    have h3 := dist_triangle ((w954675 (w := w) ({0} : Finset (w536022 κ 0 → ℤ)) w990750 ϖ R).Y X) 0
      ((w204465 (w := w) ({0} : Finset (w536022 κ 0 → ℤ)) w990750 ϖ R).Y X)
    rw [dist_comm (0 : w.A.M.F)] at h3
    rw [w718060] at h1 h2
    rw [w159945] at ho
    linarith
  · have hy : ∀ Z, (w889322.smul (5 * ((0 : ℕ) : ℝ≥0)) (w889322.v361912 fun α => (ζ α).tow889322)).Y Z = 0 := fun Z => by
      show (5 * ((0 : ℕ) : ℝ≥0)) • _ = 0
      rw [h5, w903466.v720974]
    rw [hy, w360789, w360789]
    have hA : w369767 A := v477383.w723595 v477383.w668252 _ w611673
    have hA' : w369767 fun o => w137588 (A o) (X o) :=
      v477383.w723595 (f := fun p : w799124 ({0} : Finset (w536022 κ 0 → ℤ)) w990750 × (w536022 κ 0 → ZMod N₁) =>
        w137588 p.1 p.2) w138493 _ w611673
    have h1 := w150874 (w := w) (R := R) hϖ A hA
    have h2 := w150874 (w := w) (R := R) hϖ _ hA'
    have h3 := dist_triangle ((w204465 (w := w) ({0} : Finset (w536022 κ 0 → ℤ)) w990750 ϖ R).Y A) 0
      ((w204465 (w := w) ({0} : Finset (w536022 κ 0 → ℤ)) w990750 ϖ R).Y fun o => w137588 (A o) (X o))
    rw [dist_comm (0 : w.A.M.F)] at h3
    rw [w718060] at h1 h2
    rw [w159945] at ho
    linarith

end w920300.v193216.w058697.w964673

