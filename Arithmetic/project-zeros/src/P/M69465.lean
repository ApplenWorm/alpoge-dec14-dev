module

public import P.M53543

@[expose] public section

open Finset

namespace w357961.w417094.v232698
open v651840

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  (D : v232698 P Z Ω) {X : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

def w240394 (U : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (X : P → Type) (_ : ∀ p, Fintype (X p)) (B : (∀ p, X p) → ℚ) (Y' : P ⊕ Z → Type)
    (_ : ∀ v, Fintype (Y' v)) (T : (∀ v, Y' v) → ℚ),
    Integral B ∧ B ≠ 0 ∧ w451035 D.O (w595371 (push Sum.inl B) U) T ∧ D.w179684 T (r * D.φ B)

variable {D} {U U' : (∀ v, Y v) → ℚ} {r r' : ℝ}

omit [∀ v, Fintype (Y v)] in
theorem w240394.mono (h : D.w240394 U r) (hr : r ≤ r') : D.w240394 U r' := by
  obtain ⟨X, _, B, Y', _, T, hB, h0, hT, hP⟩ := h
  exact ⟨X, inferInstance, B, Y', inferInstance, T, hB, h0, hT, hP.mono (by nlinarith [D.w686069 B])⟩

omit [∀ v, Fintype (Y v)] in
theorem w240394.v479103 (h : D.w240394 U r) : 0 ≤ r := by
  obtain ⟨X, _, B, Y', _, T, -, -, -, hP⟩ := h
  exact (mul_nonneg_iff_of_pos_right (D.w686069 B)).1 hP.v479103

variable [Nonempty P]

theorem w240394.v163401 {W : (∀ v, Y' v) → ℚ} (h : D.w240394 U r) (hW : v949032 W U) : D.w240394 W r := by
  obtain ⟨X, _, B, Y', _, T, hB, h0, hT, hP⟩ := h
  exact ⟨X, inferInstance, B, Y', inferInstance, T, hB, h0,
    w451035.w448415 hP.v950772 ((v949032.v419109 _).w595371 hW) hT, hP⟩

theorem v916802 {V : Type} {A : V → Type} [Fintype V] [DecidableEq V]
    [Nonempty V] [∀ v, Fintype (A v)] (T : (∀ v, A v) → ℚ) :
    ∃ T' : (∀ v, A v) → ℚ, Integral T' ∧ v949032 T T' ∧ v949032 T' T := by
  obtain ⟨q, hq, hT⟩ := w078311 T
  refine ⟨_, hT, ?_, v949032.smul _ T⟩
  simpa [hq.ne'] using v949032.smul (q : ℚ)⁻¹ ((q : ℚ) • T)

theorem w240394.self (U : (∀ v, Y v) → ℚ) : D.w240394 U (D.u U) := by
  obtain ⟨U', hU', h, h'⟩ := v916802 U
  have hB : Integral (1 : (P → Unit) → ℚ) := fun _ => ⟨1, by simp⟩
  have hI := (hB.push Sum.inl).w595371 hU'
  refine ⟨fun _ => Unit, inferInstance, 1, _, _, _, hB, one_ne_zero,
    w451035.w725465 hI ((v949032.v419109 _).w595371 h),
    (w179684.self hI).mono (le_of_eq ?_)⟩
  rw [D.w726060, D.w881140 one_ne_zero, (D.w817940 h').antisymm (D.w817940 h), mul_comm]

theorem w240394.add (h : D.w240394 U r) (h' : D.w240394 U' r') : D.w240394 (U + U') (r + r') := by
  rcases eq_or_ne U 0 with rfl | hU
  · simpa using h'.mono (le_add_of_nonneg_left h.v479103)
  rcases eq_or_ne U' 0 with rfl | hU'
  · simpa using h.mono (le_add_of_nonneg_right h'.v479103)
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hT, hP⟩ := h
  obtain ⟨X', _, B', Y₂, _, T', hB', w918091, hT', hP'⟩ := h'
  have w404670 : T ≠ 0 := fun e => w085598 (w081962 h0 _) hU (w904600 (e ▸ hT))
  have w348468 : T' ≠ 0 := fun e => w085598 (w081962 w918091 _) hU' (w904600 (e ▸ hT'))
  obtain ⟨V, hV, w161318⟩ := (hP.w595371 (hB'.push Sum.inl)).w260364 (hP'.w595371 (hB.push Sum.inl))
    (w085598 w404670 (w081962 w918091 _)) (w085598 w348468 (w081962 h0 _))
    (S := w595371 (push Sum.inl (w595371 B B')) U) (S' := w595371 (push Sum.inl (w595371 B B')) U')
    (w451035.w448415 (hP.v950772.w595371 (hB'.push _)) (v949032.sub'
      (fun _ z => ((fun p => (z.1 p).1, z.2), fun p => (z.1 p).2)) fun _ => mul_right_comm _ _ _)
      (hT.w595371 _ (hB'.push Sum.inl)))
    (w451035.w448415 (hP'.v950772.w595371 (hB.push _)) (v949032.sub'
      (fun _ z => ((fun p => (z.1 p).2, z.2), fun p => (z.1 p).1)) fun _ => mul_rotate _ _ _)
      (hT'.w595371 _ (hB.push Sum.inl)))
  refine ⟨fun p => X p × X' p, inferInstance, w595371 B B', _, inferInstance, V, hB.w595371 hB',
    w085598 h0 w918091, ?_, w161318.mono (le_of_eq ?_)⟩
  · convert hV using 1; ext; simp [w595371, mul_add]
  · rw [D.w881140 h0, D.w881140 w918091, D.w748532 h0 w918091]; ring

theorem w240394.w336493 (h : D.w240394 U r) (W : (∀ v, Y' v) → ℚ) :
    D.w240394 (w595371 W U) (D.u W * r) := by
  obtain ⟨W', hW', hWW', w604065⟩ := v916802 W
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hT, hP⟩ := h
  refine ⟨X, inferInstance, B, _, inferInstance, _, hB, h0,
    w451035.w448415 (hP.v950772.w595371 hW') ((v949032.sub'
    (fun _ z => ((z.1, z.2.2), z.2.1)) fun _ => by unfold w595371; ring).trans
    ((v949032.v419109 _).w595371 hWW')) (hT.w595371 _ hW'), (hP.w595371 hW').mono (le_of_eq ?_)⟩
  rw [(D.w817940 w604065).antisymm (D.w817940 hWW')]; ring

theorem w240394.w912820 {T : (∀ p, X p) → ℚ} (h0 : T ≠ 0)
    (h : D.w240394 (w595371 (push Sum.inl T) U) r) : D.w240394 U ((D.φ T)⁻¹ * r) := by
  obtain ⟨T', hT', hTT', w933929⟩ := v916802 T
  obtain ⟨X₁, _, B, Y₁, _, S, hB, hB0, hS, hP⟩ := h
  have w918091 : T' ≠ 0 := hTT'.v915263 h0
  have hφ : D.φ T' = D.φ T := by
    rw [← D.w881140 w918091, ← D.w881140 h0,
      (D.w817940 (w933929.push _)).antisymm (D.w817940 (hTT'.push _))]
  refine ⟨fun p => X₁ p × X p, inferInstance, w595371 B T', _, inferInstance, S, hB.w595371 hT',
    w085598 hB0 w918091, w451035.w448415 hP.v950772
    ((v949032.sub' (fun _ z => (fun p => (z.1 p).1, (fun p => (z.1 p).2, z.2)))
    fun _ => mul_assoc _ _ _).trans ((v949032.v419109 _).w595371 ((w933929.push _).w595371 (v949032.v419109 _)))) hS,
    hP.mono (le_of_eq ?_)⟩
  rw [D.w748532 hB0 w918091, hφ]; field_simp [(D.w686069 T).ne']

theorem w240394.w982525 {S : (∀ v, Y' v) → ℚ} {T : (∀ v, Y'' v) → ℚ} (hST : w451035 D.O S T)
    (h : D.w240394 (w595371 T U) r) : D.w240394 (w595371 S U) r := by
  obtain ⟨U₁, hU₁, w441480, w695467⟩ := v916802 U
  obtain ⟨X, _, B, Y₁, _, R, hB, h0, hR, hP⟩ := h
  have h2 := w451035.w448415 hP.v950772 (((v949032.v419109 T).w595371 ((v949032.v419109 _).w595371 w695467)).trans
    (v949032.sub' (fun _ z => (z.2.1, (z.1, z.2.2))) fun _ => mul_left_comm _ _ _)) hR
  refine ⟨X, inferInstance, B, _, inferInstance, R, hB, h0, w451035.w448415 hP.v950772 ((v949032.sub'
    (fun _ z => (z.2.1, (z.1, z.2.2))) fun _ => mul_left_comm _ _ _).trans
    ((v949032.v419109 S).w595371 ((v949032.v419109 _).w595371 w441480)))
    ((hST.w595371 _ ((hB.push Sum.inl).w595371 hU₁)).trans hP.v950772 h2), hP⟩

theorem w240394.v207317 (h : D.w240394 (fun _ : P ⊕ Z → Unit => 1) r) : 1 ≤ r := by
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hT, hP⟩ := h
  refine (le_mul_iff_one_le_left (D.w686069 B)).1 (hP.le h0 (w451035.w448415 hP.v950772
    (v949032.sub' (fun _ x => (x, ())) fun _ => (mul_one _).symm) hT))

variable (D)

noncomputable def ν (U : w552359.w662671 ℚ (P ⊕ Z)) : ℝ := sInf {r | D.w240394 U.f r}

variable {D} {A A' : w552359.w662671 ℚ (P ⊕ Z)}

omit [Nonempty P] in
theorem w458584 (h : D.w240394 A.f r) : D.ν A ≤ r :=
  csInf_le ⟨0, fun _ hr => w240394.v479103 hr⟩ h

theorem w676306 (h : ∀ r', D.w240394 A.f r' → r ≤ r') : r ≤ D.ν A :=
  le_csInf ⟨_, w240394.self A.f⟩ h

theorem w271060 {c : ℝ} (hc : 0 < c) (h : ∀ r, D.w240394 A.f r → D.w240394 A'.f (c * r)) :
    D.ν A' ≤ c * D.ν A :=
  (div_le_iff₀' hc).1 (w676306 fun r hr => (div_le_iff₀' hc).2 (w458584 (h r hr)))

theorem w028164 : w552359.v100803 D.ν where
  mono S T H := w676306 fun r hr => w458584 (hr.v163401 H)
  add X _ F G := sub_le_iff_le_add.1 (w676306 fun r hr =>
    sub_le_comm.1 (w676306 fun r' hr' => sub_le_iff_le_add'.2 (w458584 (hr.add hr'))))
  zero X _ := le_antisymm (w458584 ((w240394.self 0).mono D.w886436.le)) (w676306 fun _ hr => hr.v479103)

theorem w028058 : D.ν 1 = 1 := by
  have hu : D.u (fun _ : P ⊕ Z → Unit => (1 : ℚ)) = 1 := by
    rw [D.w808136 (by exact one_ne_zero), w812619]; simp
  exact le_antisymm (w458584 (hu ▸ w240394.self _)) (w676306 fun _ hr => hr.v207317)

end w357961.w417094.v232698
