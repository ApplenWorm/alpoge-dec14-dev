module

public import P.M21785
public import P.M75384

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w918413
set_option linter.unusedSectionVars false
variable {B P₀ J : Type} [Fintype B] [DecidableEq B] [Fintype J] {G : ℝ}

def v602423 (B J : Type) (R : w048932 P₀) : v011500 (P₀ ⊕ J) B := ⟨Unit, Unit, R.V, R.X, w889322.w842520 B R.T, Sum.inl ∘ R.y⟩

structure v798222 (F : v412880 P₀) (𝒲 : Set (v011500 (P₀ ⊕ J) B × ℝ)) : Prop where
  one : ∃ w ∈ 𝒲, w.1.T ≠ 0 ∧ w.2 ≤ 0
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, ∃ w'' ∈ 𝒲, (w.1 * w'.1).Le w''.1 ∧ w''.2 ≤ w.2 + w'.2
  bound : ∀ w ∈ 𝒲, ∀ R : w048932 P₀, R.T ≠ 0 → (v602423 B J R).Le w.1 → F.val R ≤ w.2

def w479701 (F : v412880 P₀) (G : ℝ) (𝒲 : Set (v011500 (P₀ ⊕ J) B × ℝ)) (U : v011500 (P₀ ⊕ J) B) : Set ℝ :=
  {r | ∃ R : w048932 P₀, ∃ w ∈ 𝒲, R.T ≠ 0 ∧ (v602423 B J R).Le (U * w.1) ∧
    r = Real.exp (F.val R / G) * Real.exp (-w.2 / G)}

def v317341 (F : v412880 P₀) (G : ℝ) (𝒲 : Set (v011500 (P₀ ⊕ J) B × ℝ)) (U : v011500 (P₀ ⊕ J) B) : ℝ := sSup (w479701 F G 𝒲 U)

theorem w075474 {V : Type} {X : V → Type} (T : w889322 B Unit Unit V X) : T = w889322.w842520 B (T default default) :=
  funext fun z => funext fun w => by rw [Subsingleton.elim z default, Subsingleton.elim w default]; rfl

theorem w757322 {Z W V Z' W' V' ι : Type} {X : V → Type} {X' : V' → Type} (s : Finset ι)
    (T : ι → w889322 B Z W V X) (U : w889322 B Z' W' V' X') : w661838 (∑ i ∈ s, T i) U = ∑ i ∈ s, w661838 (T i) U := by
  funext z w x; simp only [w661838, w668941, Finset.sum_apply, sum_mul]

theorem w096597 {Z W V Z' W' V' : Type} {X : V → Type} {X' : V' → Type} (S T : w889322 B Z W V X)
    (U : w889322 B Z' W' V' X') : w661838 (S + T) U = w661838 S U + w661838 T U := by
  funext z w x; simp only [w661838, w668941, Pi.add_apply, add_mul]

variable {F : v412880 P₀} {𝒲 : Set (v011500 (P₀ ⊕ J) B × ℝ)} (p₀ : P₀) (w736210 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G) (w222601 : v798222 F 𝒲)

theorem w072499 (U : v011500 (P₀ ⊕ J) B) : 0 ≤ v317341 F G 𝒲 U :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, h⟩ => h ▸ by positivity

theorem w944765 {U : v011500 (P₀ ⊕ J) B} {a : ℝ} (ha : 0 ≤ a) (h : ∀ R : w048932 P₀, ∀ w ∈ 𝒲, R.T ≠ 0 →
    (v602423 B J R).Le (U * w.1) → Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ a) : v317341 F G 𝒲 U ≤ a :=
  Real.sSup_le (fun _ ⟨R, w, hw, h0, H, e⟩ => e ▸ h R w hw h0 H) ha

include p₀ w736210 hG w222601

theorem w474367 (U : v011500 (P₀ ⊕ J) B) : BddAbove (w479701 F G 𝒲 U) := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine ⟨Real.exp (Real.log U.size), ?_⟩
  rintro _ ⟨R, w, hw, h0, H, rfl⟩
  have H' : w671985 (w889322.w842520 B R.T) (Sum.inl ∘ R.y) (w661838 U.T w.1.T) (Sum.elim U.y w.1.y) := H
  rw [w478610 U.T, w757322] at H'
  obtain ⟨S, hS, H'⟩ := H'.w845182
  have hR : R.T = ∑ i, S i default default :=
    (congrFun (congrFun hS default) default).trans (by simp only [Finset.sum_apply])
  have key := F.v812981 (fun i => S i default default) R.y (s := w.2) (fun i hi => w222601.bound w hw
    (w156992 (S i default default) R.y) hi (v011500.Le.trans (T := U.v382633 (v493246 i _) * w.1) (by
      have := H' i
      rwa [w075474 (S i)] at this) (((U.w802486 i _).v229617 _).trans w.1.w536330))) (hR ▸ h0)
  rw [← hR] at key
  rw [← Real.exp_add, Real.exp_le_exp, ← add_div, div_le_iff₀ w736210]
  have := mul_le_mul_of_nonneg_right (hG _ R.y) (Real.log_natCast_nonneg U.size)
  have e : F.val R ≤ w.2 + F.g R.y * Real.log U.size := key
  linarith

theorem w609178 {U : v011500 (P₀ ⊕ J) B} (R : w048932 P₀) {w} (hw : w ∈ 𝒲) (h0 : R.T ≠ 0) (H : (v602423 B J R).Le (U * w.1)) :
    Real.exp (F.val R / G) * Real.exp (-w.2 / G) ≤ v317341 F G 𝒲 U :=
  le_csSup (w474367 p₀ w736210 hG w222601 U) ⟨R, w, hw, h0, H, rfl⟩

theorem w663129 : v858877 (v317341 F G 𝒲) where
  nonneg := w072499
  mono S T h := w944765 (w072499 T) fun R w hw h0 H => w609178 p₀ w736210 hG w222601 R hw h0 (H.trans (h.v229617 _))
  add S T T' := by
    refine w944765 (add_nonneg (w072499 _) (w072499 _)) fun R w hw h0 H => ?_
    have H' : w671985 (w889322.w842520 B R.T) (Sum.inl ∘ R.y) (w661838 (T + T') w.1.T) (Sum.elim S.y w.1.y) := H
    rw [w096597] at H'
    obtain ⟨R₁, R₂, hR, H₁, H₂⟩ := H'.w563780
    rw [w075474 R₁] at H₁
    rw [w075474 R₂] at H₂
    have hR' : R.T = R₁ default default + R₂ default default := congrFun (congrFun hR default) default
    have b₁ := fun h => w609178 p₀ w736210 hG w222601 (U := S.v382633 T) (w156992 (R₁ default default) R.y) hw h H₁
    have b₂ := fun h => w609178 p₀ w736210 hG w222601 (U := S.v382633 T') (w156992 (R₂ default default) R.y) hw h H₂
    have e : F.val R = F.val (w156992 (R₁ default default + R₂ default default) R.y) :=
      congrArg (fun T => F.val (w156992 T R.y)) hR'
    rw [e]
    by_cases h₁ : R₁ default default = 0
    · rw [h₁, zero_add] at hR' ⊢
      exact le_add_of_nonneg_of_le (w072499 _) (b₂ (hR' ▸ h0))
    by_cases h₂ : R₂ default default = 0
    · rw [h₂, add_zero]
      exact le_add_of_le_of_nonneg (b₁ h₁) (w072499 _)
    have := mul_le_mul_of_nonneg_right (F.w705154 _ _ R.y (hG _ _) w736210 h₁ h₂) (Real.exp_pos (-w.2 / G)).le
    linarith [b₁ h₁, b₂ h₂]

theorem w452061 : v317341 F G 𝒲 1 = 1 := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  refine le_antisymm (w944765 zero_le_one fun R w hw h0 H => ?_) ?_
  · rw [← Real.exp_add, Real.exp_le_one_iff, ← add_div]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [w222601.bound w hw R h0 (H.trans w.1.w536330)]) w736210.le
  · obtain ⟨w, hw, h0, hs⟩ := w222601.one
    have H := (v011500.v207317 h0).trans w.1.w315041
    refine le_trans ?_ (w609178 p₀ w736210 hG w222601 (w156992 (X := fun _ => Unit) (fun _ => 1) Empty.elim) hw
      (fun h => one_ne_zero (congrFun h default)) (w671985.trans
        (w671985.w030617 (.refl _) id (g := id) (fun v => v.elim) fun _ _ _ => rfl) H))
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (div_nonneg (F.v479103 _) w736210.le))
      (Real.one_le_exp (div_nonneg (neg_nonneg.2 hs) w736210.le))

theorem w642309 (A : w048932 P₀) (U : v011500 (P₀ ⊕ J) B) :
    v317341 F G 𝒲 (v602423 B J A * U) ≤ Real.exp (F.val A / G) * v317341 F G 𝒲 U := by
  refine w944765 (mul_nonneg (Real.exp_pos _).le (w072499 _)) fun R w hw h0 H => ?_
  obtain ⟨R', w918091, H', hle⟩ := w793684 F p₀ (H.trans (v011500.w206140 ..)) h0
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (w609178 p₀ w736210 hG w222601 (w156992 R' _) hw w918091 H') (Real.exp_pos _).le)
  rw [← mul_assoc, ← Real.exp_add (F.val A / G), ← add_div]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (div_le_div_of_nonneg_right hle w736210.le)) (Real.exp_pos _).le

theorem w431052 (A : w048932 P₀) (hA : A.T ≠ 0) (U : v011500 (P₀ ⊕ J) B) :
    Real.exp (F.val A / G) * v317341 F G 𝒲 U ≤ v317341 F G 𝒲 (v602423 B J A * U) := by
  rw [← le_div_iff₀' (Real.exp_pos _)]
  refine w944765 (div_nonneg (w072499 _) (Real.exp_pos _).le) fun R w hw h0 H => ?_
  have H' : (v602423 B J (w156992 (w668941 A.T R.T) (Sum.elim A.y R.y))).Le (v602423 B J A * v602423 B J R) :=
    w671985.w030617 (Equiv.prodPUnit _).symm (fun _ => ((), ())) (g := id) (fun v _ _ h => h v (by cases v <;> rfl))
      fun _ _ _ => rfl
  have := w609178 p₀ w736210 hG w222601 _ hw (w042888 hA h0) (H'.trans ((H.v731108 _).trans (v011500.w623034 ..)))
  rwa [w217821 F hA h0, add_div, Real.exp_add, mul_assoc, ← le_div_iff₀' (Real.exp_pos _)] at this

theorem w125406 {w} (hw : w ∈ 𝒲) (U : v011500 (P₀ ⊕ J) B) :
    v317341 F G 𝒲 (w.1 * U) ≤ Real.exp (w.2 / G) * v317341 F G 𝒲 U := by
  refine w944765 (mul_nonneg (Real.exp_pos _).le (w072499 _)) fun R w' hw' h0 H => ?_
  obtain ⟨w'', hw'', H', hs⟩ := w222601.mul w hw w' hw'
  have := w609178 p₀ w736210 hG w222601 R hw'' h0
    (H.trans ((v011500.w206140 ..).trans ((v011500.w334067 ..).trans (H'.v731108 U))))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left this (Real.exp_pos _).le)
  rw [mul_left_comm, ← Real.exp_add (w.2 / G), ← add_div]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) w736210.le))
    (Real.exp_pos _).le

theorem w599980 : ∃ ψ : w838692 (P₀ ⊕ J) B G, ψ.w024565 F id Sum.inl ∧ ∀ w ∈ 𝒲, w.1.T ≠ 0 →
    ψ.val w.1.T w.1.y ≤ w.2 := by
  have : Nonempty (P₀ ⊕ J) := ⟨.inl p₀⟩
  have hm := w663129 p₀ w736210 hG w222601
  have h1 : ∀ U, v317341 F G 𝒲 (1 * U) = v317341 F G 𝒲 U := fun U => hm.congr U.w536330 U.w315041
  let R : Set (ℝ × v011500 (P₀ ⊕ J) B × ℝ × v011500 (P₀ ⊕ J) B) := {r |
    (∃ A : w048932 P₀, r = (1, v602423 B J A, Real.exp (F.val A / G), 1)) ∨
    (∃ A : w048932 P₀, A.T ≠ 0 ∧ r = (Real.exp (F.val A / G), 1, 1, v602423 B J A)) ∨
    ∃ w ∈ 𝒲, r = (1, w.1, Real.exp (w.2 / G), 1)}
  obtain ⟨g, ⟨hg, hR⟩, g1, w656176⟩ := (w823703.v036057 R).v490912 (f := v317341 F G 𝒲) ⟨hm, by
    rintro _ (⟨A, rfl⟩ | ⟨A, hA, rfl⟩ | ⟨w, hw, rfl⟩) U <;> simp only [one_mul, h1]
    exacts [w642309 p₀ w736210 hG w222601 A U, w431052 p₀ w736210 hG w222601 A hA U, w125406 p₀ w736210 hG w222601 hw U]⟩
    (w452061 p₀ w736210 hG w222601)
  obtain ⟨ψ, hψ⟩ := w052505 w736210 hg g1 w656176
  refine ⟨ψ, fun T y => ?_, fun w hw h0 => ?_⟩
  · by_cases h0 : T = 0
    · rw [h0, w420175, ψ.zero, F.zero]
    have a := hR _ (.inl ⟨w156992 T y, rfl⟩) 1
    have b := hR _ (.inr (.inl ⟨w156992 T y, h0, rfl⟩)) 1
    simp only [w656176, g1, one_mul, mul_one] at a b
    refine (hψ (v602423 B J (w156992 T y)) (w450974.2 h0)).trans ?_
    rw [le_antisymm a b, Real.log_exp, mul_div_cancel₀ _ w736210.ne']
    rfl
  · have a := hR _ (.inr (.inr ⟨w, hw, rfl⟩)) 1
    simp only [w656176, g1, one_mul, mul_one] at a
    have hp : 0 < g w.1 := zero_lt_one.trans_le (g1 ▸ v858877.mono hg _ _ (v011500.v207317 h0))
    rw [hψ _ h0, ← le_div_iff₀' w736210, Real.log_le_iff_le_exp hp]
    exact a

end w357961.v174784.w918413
