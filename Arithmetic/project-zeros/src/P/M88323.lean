module

public import P.M21785
public import P.M75384

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w918413
set_option linter.unusedSectionVars false
variable {B P₀ J : Type} [Fintype B] [DecidableEq B] [Fintype J] {G : ℝ}

def v602423 (B J : Type) (R : w048932 P₀) : v011500 (P₀ ⊕ J) B :=
  ⟨Unit, Unit, R.V, R.X, w889322.w842520 B R.T, Sum.inl ∘ R.y⟩

structure v798222 (F : v412880 P₀) (𝒲 : Set (v011500 (P₀ ⊕ J) B × ℝ)) : Prop where
  one : ∃ w ∈ 𝒲, w.1.T ≠ 0 ∧ w.2 ≤ 0
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, ∃ w'' ∈ 𝒲, (w.1 * w'.1).Le w''.1 ∧ w''.2 ≤ w.2 + w'.2
  bound : ∀ w ∈ 𝒲, ∀ R : w048932 P₀, R.T ≠ 0 → (v602423 B J R).Le w.1 → F.val R ≤ w.2

def w479701 (F : v412880 P₀) (G : ℝ) (𝒲 : Set (v011500 (P₀ ⊕ J) B × ℝ)) (U : v011500 (P₀ ⊕ J) B) : Set ℝ :=
  {r | ∃ R : w048932 P₀, ∃ w ∈ 𝒲, R.T ≠ 0 ∧ (v602423 B J R).Le (U * w.1) ∧
    r = Real.exp (F.val R / G) * Real.exp (-w.2 / G)}

def v317341 (F : v412880 P₀) (G : ℝ) (𝒲 : Set (v011500 (P₀ ⊕ J) B × ℝ)) (U : v011500 (P₀ ⊕ J) B) : ℝ :=
  sSup (w479701 F G 𝒲 U)

theorem w075474 {V : Type} {X : V → Type} (T : w889322 B Unit Unit V X) :
    T = w889322.w842520 B (T default default) := by
  funext z w
  rw [Subsingleton.elim z default, Subsingleton.elim w default]
  rfl

theorem w757322 {Z W V Z' W' V' ι : Type} {X : V → Type} {X' : V' → Type} (s : Finset ι)
    (T : ι → w889322 B Z W V X) (U : w889322 B Z' W' V' X') :
    w661838 (∑ i ∈ s, T i) U = ∑ i ∈ s, w661838 (T i) U := by
  funext z w x; simp only [w661838, w668941, Finset.sum_apply, sum_mul]

theorem w096597 {Z W V Z' W' V' : Type} {X : V → Type} {X' : V' → Type} (S T : w889322 B Z W V X)
    (U : w889322 B Z' W' V' X') : w661838 (S + T) U = w661838 S U + w661838 T U := by
  funext z w x; simp only [w661838, w668941, Pi.add_apply, add_mul]

variable {F : v412880 P₀} {𝒲 : Set (v011500 (P₀ ⊕ J) B × ℝ)} (p₀ : P₀) (w736210 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G) (w222601 : v798222 F 𝒲)

theorem w072499 (U : v011500 (P₀ ⊕ J) B) : 0 ≤ v317341 F G 𝒲 U :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, h⟩ => h ▸ by positivity

theorem w944765 {U : v011500 (P₀ ⊕ J) B} {a : ℝ} (ha : 0 ≤ a) (h : ∀ R : w048932 P₀, ∀ w ∈ 𝒲, R.T ≠ 0 →
    (v602423 B J R).Le (U * w.1) → Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ a) :
    v317341 F G 𝒲 U ≤ a :=
  Real.sSup_le (by rintro _ ⟨R, w, hw, h0, H, rfl⟩; exact h R w hw h0 H) ha

include p₀ w736210 hG w222601

theorem w474367 (U : v011500 (P₀ ⊕ J) B) : BddAbove (w479701 F G 𝒲 U) := by
  haveI : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine ⟨Real.exp (Real.log U.size), ?_⟩
  rintro _ ⟨R, w, hw, h0, H, rfl⟩
  have H' : w671985 (w889322.w842520 B R.T) (Sum.inl ∘ R.y) (w661838 U.T w.1.T) (Sum.elim U.y w.1.y) := H
  rw [w478610 U.T, w757322] at H'
  obtain ⟨R', hR, hR'⟩ := w671985.w845182 _ H'
  have hs : R.T = ∑ i, R' i default default := by
    simpa only [w889322.w842520, Finset.sum_apply] using congrFun (congrFun hR default) default
  have key := F.v812981 (fun i => R' i default default) R.y (s := w.2) (fun i hi => by
      have h := hR' i
      rw [w075474 (R' i)] at h
      exact w222601.bound w hw _ hi
        ((show (v602423 B J (w156992 _ R.y)).Le (U.v382633 (v493246 i _) * w.1) from h).trans
        (((U.w802486 i _).v229617 _).trans (v011500.w536330 _)))) (hs ▸ h0)
  rw [← hs] at key
  have hl := mul_le_mul_of_nonneg_right (hG _ R.y) (Real.log_natCast_nonneg U.size)
  rw [← Real.exp_add, Real.exp_le_exp, ← add_div, div_le_iff₀ w736210]
  change F.val R ≤ w.2 + F.g R.y * Real.log U.size at key
  linarith

theorem w609178 {U : v011500 (P₀ ⊕ J) B} (R : w048932 P₀) {w} (hw : w ∈ 𝒲) (h0 : R.T ≠ 0)
    (H : (v602423 B J R).Le (U * w.1)) :
    Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ v317341 F G 𝒲 U :=
  le_csSup (w474367 p₀ w736210 hG w222601 U) ⟨R, w, hw, h0, H, rfl⟩

theorem w663129 : v858877 (v317341 F G 𝒲) where
  nonneg := w072499
  mono S T h := w944765 (w072499 _) fun R w hw h0 H =>
    w609178 p₀ w736210 hG w222601 R hw h0 (H.trans (h.v229617 w.1))
  add S T T' := w944765 (add_nonneg (w072499 _) (w072499 _)) fun R w hw h0 H => by
    have H' : w671985 (w889322.w842520 B R.T) (Sum.inl ∘ R.y) (w661838 T w.1.T + w661838 T' w.1.T)
        (Sum.elim S.y w.1.y) := by rw [← w096597]; exact H
    obtain ⟨R₁, R₂, hR, h₁, h₂⟩ := w671985.w563780 H'
    rw [w075474 R₁] at h₁; rw [w075474 R₂] at h₂
    have hs : R.T = R₁ default default + R₂ default default :=
      congrFun (congrFun hR default) default
    rcases eq_or_ne (R₁ default default) 0 with e₁ | e₁
    · rw [e₁, zero_add] at hs; rw [← hs] at h₂
      exact (w609178 p₀ w736210 hG w222601 (U := S.v382633 T') R hw h0 h₂).trans
        (le_add_of_nonneg_left (w072499 _))
    rcases eq_or_ne (R₂ default default) 0 with e₂ | e₂
    · rw [e₂, add_zero] at hs; rw [← hs] at h₁
      exact (w609178 p₀ w736210 hG w222601 (U := S.v382633 T) R hw h0 h₁).trans
        (le_add_of_nonneg_right (w072499 _))
    have h := F.w705154 _ _ R.y (hG _ R.y) w736210 e₁ e₂
    rw [← hs] at h
    exact (mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-w.2 / G))).trans
      ((add_mul ..).le.trans (add_le_add (w609178 p₀ w736210 hG w222601 (U := S.v382633 T) (w156992 _ R.y) hw e₁ h₁)
      (w609178 p₀ w736210 hG w222601 (U := S.v382633 T') (w156992 _ R.y) hw e₂ h₂)))

theorem w452061 : v317341 F G 𝒲 1 = 1 := by
  haveI : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine le_antisymm (w944765 zero_le_one fun R w hw h0 H => ?_) ?_
  · rw [← Real.exp_add, Real.exp_le_one_iff, ← add_div, div_le_iff₀ w736210, zero_mul]
    linarith [w222601.bound w hw R h0 (H.trans (v011500.w536330 _))]
  obtain ⟨w, hw, h0, h2⟩ := w222601.one
  let R := w156992 (fun _ : (∀ _ : Empty, Unit) => (1 : ℚ)) (Empty.elim : Empty → P₀)
  have H : (v602423 B J R).Le (1 * w.1) :=
    (show (v602423 B J R).Le 1 from w555434 (w443571 B 1) Empty.elim _ default default
      fun e => e.elim).trans ((v011500.v207317 h0).trans (v011500.w315041 w.1))
  refine le_trans ?_
    (w609178 p₀ w736210 hG w222601 R hw (fun h => one_ne_zero (congrFun h fun e => e.elim)) H)
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (div_nonneg (F.v479103 _) w736210.le))
    (Real.one_le_exp (div_nonneg (by linarith) w736210.le))

theorem w642309 (A : w048932 P₀) (U : v011500 (P₀ ⊕ J) B) :
    v317341 F G 𝒲 (v602423 B J A * U) ≤ Real.exp (F.val A / G) * v317341 F G 𝒲 U :=
  w944765 (mul_nonneg (Real.exp_nonneg _) (w072499 _)) fun R w hw h0 H => by
    obtain ⟨R', w918091, hR', hle⟩ := w793684 F p₀ (H.trans (v011500.w206140 _ _ _)) h0
    have e := Real.exp_le_exp.2 (div_le_div_of_nonneg_right hle w736210.le)
    rw [add_div, Real.exp_add] at e
    exact (mul_le_mul_of_nonneg_right e (Real.exp_nonneg _)).trans ((mul_assoc ..).le.trans
      (mul_le_mul_of_nonneg_left (w609178 p₀ w736210 hG w222601 (U := U) _ hw w918091 hR') (Real.exp_nonneg _)))

theorem w431052 (A : w048932 P₀) (hA : A.T ≠ 0) (U : v011500 (P₀ ⊕ J) B) :
    Real.exp (F.val A / G) * v317341 F G 𝒲 U ≤ v317341 F G 𝒲 (v602423 B J A * U) := by
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine w944765 (div_nonneg (w072499 _) (Real.exp_nonneg _)) fun R w hw h0 H => ?_
  rw [le_div_iff₀' (Real.exp_pos _)]
  have w699189 : (v602423 B J (w156992 (w668941 A.T R.T) (Sum.elim A.y R.y))).Le (v602423 B J A * v602423 B J R) :=
    w671985.w030617 (Equiv.punitProd _).symm (fun _ => ((), ())) (g := id)
      (fun v _ _ h => h v (by cases v <;> rfl)) fun _ _ _ => rfl
  have h := w609178 p₀ w736210 hG w222601 (U := v602423 B J A * U) _ hw (w042888 hA h0)
    (w699189.trans ((H.v731108 _).trans (v011500.w623034 _ _ _)))
  rwa [w217821 F hA h0, add_div, Real.exp_add, mul_assoc] at h

theorem w125406 {w} (hw : w ∈ 𝒲) (U : v011500 (P₀ ⊕ J) B) :
    v317341 F G 𝒲 (w.1 * U) ≤ Real.exp (w.2 / G) * v317341 F G 𝒲 U :=
  w944765 (mul_nonneg (Real.exp_nonneg _) (w072499 _)) fun R w' hw' h0 H => by
    obtain ⟨w'', hw'', hle, h2⟩ := w222601.mul w hw w' hw'
    have h := w609178 p₀ w736210 hG w222601 R hw'' h0
      (((H.trans (v011500.w206140 _ _ _)).trans (v011500.w334067 _ _ _)).trans (hle.v731108 U))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _))
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have := div_le_div_of_nonneg_right (show -w'.2 ≤ w.2 + -w''.2 by linarith) w736210.le
    rw [add_div] at this
    linarith

theorem w599980 : ∃ ψ : w838692 (P₀ ⊕ J) B G, ψ.w024565 F id Sum.inl ∧ ∀ w ∈ 𝒲, w.1.T ≠ 0 →
    ψ.val w.1.T w.1.y ≤ w.2 := by
  haveI : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  have hm := w663129 p₀ w736210 hG w222601
  obtain ⟨g, ⟨hg, hR⟩, g1, w656176⟩ := (w823703.v036057 {r |
      (∃ A : w048932 P₀, r = (1, v602423 B J A, Real.exp (F.val A / G), 1)) ∨
      (∃ A : w048932 P₀, A.T ≠ 0 ∧ r = (Real.exp (F.val A / G), 1, 1, v602423 B J A)) ∨
      ∃ w ∈ 𝒲, r = (1, w.1, Real.exp (w.2 / G), 1)}).v490912 (f := v317341 F G 𝒲) ⟨hm, by
    rintro r (⟨A, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨w, hw, rfl⟩) U <;>
      simp only [one_mul, hm.congr (v011500.w536330 _) (v011500.w315041 _)]
    exacts [w642309 p₀ w736210 hG w222601 A U, w431052 p₀ w736210 hG w222601 A hA U,
      w125406 p₀ w736210 hG w222601 hw U]⟩ (w452061 p₀ w736210 hG w222601)
  obtain ⟨ψ, hψ⟩ := w052505 w736210 hg g1 w656176
  refine ⟨ψ, fun T y => ?_, fun w hw hT => ?_⟩
  · rcases eq_or_ne T 0 with rfl | hT
    · rw [w420175, ψ.zero, F.zero]
    have w974735 := hR _ (Or.inl ⟨w156992 T y, rfl⟩) 1
    have hlo := hR _ (Or.inr (Or.inl ⟨w156992 T y, hT, rfl⟩)) 1
    simp only [w656176, g1, one_mul, mul_one] at w974735 hlo
    refine (hψ (v602423 B J (w156992 T y)) (w450974.2 hT)).trans ?_
    rw [le_antisymm w974735 hlo, Real.log_exp, mul_div_cancel₀ _ w736210.ne']
    rfl
  · have h := hR _ (Or.inr (Or.inr ⟨w, hw, rfl⟩)) 1
    simp only [w656176, g1, one_mul, mul_one] at h
    rw [hψ w.1 hT, ← le_div_iff₀' w736210, Real.log_le_iff_le_exp
      (zero_lt_one.trans_le (g1 ▸ hg.mono _ _ (v011500.v207317 hT)))]
    exact h

end w357961.v174784.w918413
