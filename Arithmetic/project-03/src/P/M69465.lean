module

public import P.M53543

@[expose] public section

open Finset

namespace w357961.w417094.v232698
open v651840

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] (D : v232698 P Z Ω)
  {X : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)] [∀ v, Fintype (Y v)] [∀ v, Fintype (Y' v)]
  [∀ v, Fintype (Y'' v)]

def w240394 (U : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (X : P → Type) (_ : ∀ p, Fintype (X p)) (B : (∀ p, X p) → ℚ) (Y' : P ⊕ Z → Type) (_ : ∀ v, Fintype (Y' v))
    (T : (∀ v, Y' v) → ℚ), Integral B ∧ B ≠ 0 ∧ w451035 D.O (w595371 (push Sum.inl B) U) T ∧ D.w179684 T (r * D.φ B)

variable {D} {U U' : (∀ v, Y v) → ℚ} {r r' : ℝ}

omit [∀ v, Fintype (Y v)] in
theorem w240394.mono (h : D.w240394 U r) (hr : r ≤ r') : D.w240394 U r' :=
  let ⟨X, _, B, Y', _, T, hB, h0, hle, hT⟩ := h
  ⟨X, _, B, Y', _, T, hB, h0, hle, hT.mono (mul_le_mul_of_nonneg_right hr (D.w686069 B).le)⟩

omit [∀ v, Fintype (Y v)] in
theorem w240394.v479103 (h : D.w240394 U r) : 0 ≤ r :=
  let ⟨_, _, B, _, _, _, _, _, _, hT⟩ := h
  nonneg_of_mul_nonneg_left hT.v479103 (D.w686069 B)

variable [Nonempty P]

theorem w240394.v163401 {W : (∀ v, Y' v) → ℚ} (h : D.w240394 U r) (hW : v949032 W U) : D.w240394 W r :=
  let ⟨X, _, B, Y', _, T, hB, h0, hle, hT⟩ := h
  ⟨X, _, B, Y', _, T, hB, h0, hle.w448415 hT.v950772 ((v949032.v419109 _).w595371 hW), hT⟩

theorem v916802 {V : Type} {A : V → Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ v, Fintype (A v)] (T : (∀ v, A v) → ℚ) : ∃ T' : (∀ v, A v) → ℚ, Integral T' ∧ v949032 T T' ∧ v949032 T' T := by
  obtain ⟨q, hq, hT⟩ := w078311 T
  have := v949032.smul (q : ℚ)⁻¹ ((q : ℚ) • T)
  rw [inv_smul_smul₀ (by exact_mod_cast hq.ne')] at this
  exact ⟨_, hT, this, v949032.smul _ T⟩

theorem w240394.self (U : (∀ v, Y v) → ℚ) : D.w240394 U (D.u U) := by
  obtain ⟨T, hT, h₁, h₂⟩ := v916802 U
  refine ⟨fun _ => Unit, inferInstance, w472680 univ, Y, inferInstance, T, w376850 _, w842208 _,
    w451035.w725465 hT (v949032.trans ?_ h₁), (w179684.self hT).mono ?_⟩
  · exact v949032.sub' (fun _ => Prod.snd) fun x => by simp [w595371, push, w472680]
  · rw [φ, D.F.v791575]
    simpa using D.w817940 h₂

theorem w240394.add (h : D.w240394 U r) (h' : D.w240394 U' r') : D.w240394 (U + U') (r + r') := by
  rcases eq_or_ne U 0 with rfl | hU
  · simpa using h'.mono (le_add_of_nonneg_left h.v479103)
  rcases eq_or_ne U' 0 with rfl | hU'
  · simpa using h.mono (le_add_of_nonneg_right h'.v479103)
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  obtain ⟨X', _, B', Y₂, _, T', hB', w918091, hle', hT'⟩ := h'
  have w713276 : T ≠ 0 := fun e => w085598 (w081962 h0 _) hU (w904600 (e ▸ hle))
  have hne' : T' ≠ 0 := fun e => w085598 (w081962 w918091 _) hU' (w904600 (e ▸ hle'))
  have p₁ := hT.w595371 (hB'.push Sum.inl)
  have p₂ := hT'.w595371 (hB.push Sum.inl)
  have l₁ : w451035 D.O (w595371 (push Sum.inl (w595371 B B')) U) (w595371 T (push Sum.inl B')) :=
    (hle.w595371 _ (hB'.push _)).w448415 p₁.v950772 <| v949032.sub'
      (fun _ a => ((fun p => (a.1 p).1, a.2), fun p => (a.1 p).2)) fun x => mul_right_comm ..
  have l₂ : w451035 D.O (w595371 (push Sum.inl (w595371 B B')) U') (w595371 T' (push Sum.inl B)) :=
    (hle'.w595371 _ (hB.push _)).w448415 p₂.v950772 <| v949032.sub'
      (fun _ a => ((fun p => (a.1 p).2, a.2), fun p => (a.1 p).1)) fun x => by simp only [w595371, push]; ring
  obtain ⟨R, hR, w391192⟩ := p₁.w260364 p₂ (w085598 w713276 (w081962 w918091 _)) (w085598 hne' (w081962 h0 _)) l₁ l₂
  refine ⟨_, inferInstance, w595371 B B', _, inferInstance, R, hB.w595371 hB', w085598 h0 w918091, ?_, w391192.mono (le_of_eq ?_)⟩
  · rwa [show w595371 (push Sum.inl (w595371 B B')) (U + U') = _ + _ from funext fun _ => mul_add ..]
  · rw [D.w881140 h0, D.w881140 w918091, D.w748532 h0 w918091]
    ring

theorem w240394.w336493 (h : D.w240394 U r) (W : (∀ v, Y' v) → ℚ) : D.w240394 (w595371 W U) (D.u W * r) := by
  obtain ⟨W', hW, h₁, h₂⟩ := v916802 W
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  have p := hT.w595371 hW
  refine w240394.v163401 (U := w595371 W' U)
    ⟨X, inferInstance, B, _, _, _, hB, h0, (hle.w595371 _ hW).w448415 p.v950772 ?_, p.mono ?_⟩ (h₁.w595371 (v949032.v419109 U))
  · exact v949032.sub' (fun _ a => ((a.1, a.2.2), a.2.1)) fun x => by simp only [w595371]; ring
  · calc r * D.φ B * D.u W' ≤ r * D.φ B * D.u W := mul_le_mul_of_nonneg_left (D.w817940 h₂) hT.v479103
      _ = _ := by ring

theorem w240394.w912820 {T : (∀ p, X p) → ℚ} (h0 : T ≠ 0) (h : D.w240394 (w595371 (push Sum.inl T) U) r) :
    D.w240394 U ((D.φ T)⁻¹ * r) := by
  obtain ⟨T', hT', h₁, h₂⟩ := v916802 T
  obtain ⟨X', _, B, Y₁, _, R, hB, hB0, hle, hR⟩ := h.v163401 ((h₂.push Sum.inl).w595371 (v949032.v419109 U))
  have hφ : D.φ T' = D.φ T := by rw [φ, φ, le_antisymm (D.F.v163401 h₂ id) (D.F.v163401 h₁ id)]
  refine ⟨_, inferInstance, w595371 B T', Y₁, _, R, hB.w595371 hT', w085598 hB0 (h₁.v915263 h0),
    hle.w448415 hR.v950772 ?_, hR.mono (le_of_eq ?_)⟩
  · exact v949032.sub' (fun _ a => (fun p => (a.1 p).1, fun p => (a.1 p).2, a.2)) fun x => mul_assoc ..
  · rw [D.w748532 hB0 (h₁.v915263 h0), hφ]
    field_simp [(D.w686069 T).ne']

theorem w240394.w982525 {S : (∀ v, Y' v) → ℚ} {T : (∀ v, Y'' v) → ℚ} (hST : w451035 D.O S T) (h : D.w240394 (w595371 T U) r) :
    D.w240394 (w595371 S U) r := by
  obtain ⟨U', hU', h₁, h₂⟩ := v916802 U
  obtain ⟨X, _, B, Y₁, _, R, hB, h0, hle, hR⟩ := h.v163401 ((v949032.v419109 T).w595371 h₂)
  refine w240394.v163401 (U := w595371 S U') ⟨X, inferInstance, B, Y₁, _, R, hB, h0, ?_, hR⟩ ((v949032.v419109 S).w595371 h₁)
  have step := (hST.w595371 _ ((hB.push Sum.inl).w595371 hU')).trans hR.v950772 (hle.w448415 hR.v950772
    (v949032.sub' (fun _ a => (a.2.1, a.1, a.2.2)) fun x => mul_left_comm ..))
  exact step.w448415 hR.v950772 (v949032.sub' (fun _ a => (a.2.1, a.1, a.2.2)) fun x => mul_left_comm ..)

theorem w240394.v207317 (h : D.w240394 (fun _ : P ⊕ Z → Unit => 1) r) : 1 ≤ r := by
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  have := hT.le h0 (hle.w448415 hT.v950772 (v949032.sub' (fun _ a => (a, ())) fun x => (mul_one _).symm))
  exact (le_mul_iff_one_le_left (D.w686069 B)).1 this

variable (D)

noncomputable def ν (U : w552359.w662671 ℚ (P ⊕ Z)) : ℝ := sInf {r | D.w240394 U.f r}

variable {D} {A A' : w552359.w662671 ℚ (P ⊕ Z)}

omit [Nonempty P] in
theorem w458584 (h : D.w240394 A.f r) : D.ν A ≤ r := csInf_le ⟨0, fun _ h => w240394.v479103 h⟩ h

theorem w676306 (h : ∀ r', D.w240394 A.f r' → r ≤ r') : r ≤ D.ν A := le_csInf ⟨_, w240394.self A.f⟩ h

theorem w271060 {c : ℝ} (hc : 0 < c) (h : ∀ r, D.w240394 A.f r → D.w240394 A'.f (c * r)) : D.ν A' ≤ c * D.ν A := by
  rw [← div_le_iff₀' hc]
  exact w676306 fun r hr => (div_le_iff₀' hc).2 (w458584 (h r hr))

theorem w028164 : w552359.v100803 D.ν where
  mono S T h := w676306 fun _ hr => w458584 (hr.v163401 h)
  add X _ S T := by
    rw [← sub_le_iff_le_add]
    refine w676306 fun r hr => ?_
    rw [sub_le_comm]
    exact w676306 fun r' hr' => sub_le_iff_le_add'.2 (w458584 (hr.add hr'))
  zero X _ := le_antisymm ((w458584 (w240394.self _)).trans_eq D.w886436) (w676306 fun _ h => h.v479103)

theorem w028058 : D.ν 1 = 1 := by
  refine le_antisymm ((w458584 (w240394.self _)).trans_eq ?_) (w676306 fun _ h => h.v207317)
  have h1 : (fun _ : P ⊕ Z → Unit => (1 : ℚ)) ≠ 0 := fun e => one_ne_zero (congrFun e fun _ => ())
  exact (D.w808136 h1).trans (by rw [w812619, zero_div, Real.exp_zero])

end w357961.w417094.v232698
