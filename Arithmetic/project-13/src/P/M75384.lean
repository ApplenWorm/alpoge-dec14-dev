module

public import P.M13000

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w918413
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable {P₀ J : Type} [Fintype J]

def w570199 (p₀ : P₀) (y : V → P₀ ⊕ J) (v : V) : P₀ := (y v).elim id fun _ => p₀

theorem w336087 (p₀ : P₀) {y : V → P₀ ⊕ J} {v : V} {p : P₀} (h : y v = .inl p) : w570199 p₀ y v = p := by
  rw [w570199, h]; rfl

open Classical in
theorem w399285 (y : V → P₀ ⊕ J) (φ : J → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    w699384 y φ S = w142603 (fun x x' => (∏ v, if (y v).isLeft → x' v = x v then 1 else 0) * ∏ j, φ j x') S := by
  funext x
  refine sum_congr rfl fun x' _ => ?_
  simp only [prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_mul, one_mul, zero_mul]

theorem w462577 (p₀ : P₀) {y : V → P₀ ⊕ J} {φ : J → (∀ v, X v) → ℚ} (hφ : w320931 y φ)
    (S : (∀ v, X v) → ℚ) :
    w671985 (w889322.w842520 B (w699384 y φ S)) (Sum.inl ∘ w570199 p₀ y) (w889322.w842520 B S) y := by
  classical
  rw [w399285]
  refine w671985.w300831 (T := w889322.w842520 B S) (Loc.mul (Loc.v227210 _ fun v _ => w509897.v807956 (p := y v) ?_)
    (Loc.v227210 _ fun j _ => w509897.v807956 (p := .inr j) fun _ _ b b' _ hb => hφ j b b' hb))
  intro a a' b b' ha hb
  refine w229764 (imp_congr_right fun w573381 => ?_)
  obtain ⟨p, hp⟩ := Sum.isLeft_iff.1 w573381
  rw [hb v rfl, ha v (by rw [Function.comp, w336087 p₀ hp, hp])]

theorem w947141 (p₀ : P₀) {y' : V' → P₀} {y : V → P₀ ⊕ J} {K : (∀ v, X' v) → (∀ v, X v) → ℚ}
    (hK : Loc (Sum.inl ∘ y') y K) (a₀ : ∀ v, X' v) (x₀ : ∀ v, X v) :
    ∃ φ K', w320931 y φ ∧ Loc y' (w570199 p₀ y) K' ∧ ∀ S, w142603 K S = w142603 K' (w699384 y φ S) := by
  classical
  obtain ⟨s, k, hs, hk, hK⟩ := hK.v266326 (univ.image Sum.inr)
  have hr : s.toRight = univ := eq_univ_of_forall fun j => mem_toRight.2 (hs (mem_image_of_mem _ (mem_univ j)))
  refine ⟨fun j => k (.inr j) a₀, fun a b => (∏ p ∈ s.toLeft, k (.inl p) a b) *
    ∏ v, if ¬(y v).isLeft → b v = x₀ v then 1 else 0, fun j x x' h => hk _ _ _ _ _ (fun _ _ => rfl) h,
    Loc.mul (Loc.v227210 _ fun p _ => w509897.v807956 (p := p) fun a a' b b' ha hb => ?_)
      (Loc.v227210 _ fun v _ => w509897.v807956 (p := w570199 p₀ y v) fun _ _ b b' _ hb => by simp only [hb v rfl]),
    fun S => funext fun a => ?_⟩
  · exact hk _ _ _ _ _ (fun v w573381 => ha v (Sum.inl_injective w573381)) fun v w573381 => hb v (w336087 p₀ w573381)
  simp only [w142603, w699384, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (fun v => if (y v).isLeft then x v else x₀ v) (fun b _ hb => ?_) (by simp)]
  · rw [ite_eq_left fun v w573381 => (ite_eq_left w573381).symm, prod_eq_one (s := univ) fun v _ =>
      ite_eq_left fun w573381 => ite_eq_right w573381, mul_one, hK s subset_rfl,
      prod_sum_eq_prod_toLeft_mul_prod_toRight, hr, mul_assoc]
    congr 1
    · exact prod_congr rfl fun p _ => hk _ _ _ _ _ (fun _ _ => rfl) fun v w573381 => by simp [w573381]
    · congr 1
      exact prod_congr rfl fun j _ => hk _ _ _ _ _ (fun v w573381 => absurd w573381 Sum.inl_ne_inr) fun _ _ => rfl
  · obtain ⟨v, w573381⟩ := Function.ne_iff.1 hb
    by_cases h : (y v).isLeft
    · rw [ite_eq_right fun H => w573381 (by rw [ite_eq_left h, H v h]), mul_zero]
    · rw [prod_eq_zero (mem_univ v) (ite_eq_right fun H => w573381 (by rw [ite_eq_right h, H h])), mul_zero, zero_mul]

theorem w841625 (F : v412880 P₀) (p₀ : P₀) {R : (∀ v, X' v) → ℚ} {y' : V' → P₀} {T : w889322 B Z W V X}
    {y : V → P₀ ⊕ J} (h : w671985 (w889322.w842520 B R) (Sum.inl ∘ y') T y) (h0 : R ≠ 0) :
    ∃ u θ φ, w320931 y φ ∧ w699384 y φ (T.v038025 u θ) ≠ 0 ∧
      F.val (w156992 R y') ≤ F.val (w156992 (w699384 y φ (T.v038025 u θ)) (w570199 p₀ y)) := by
  obtain ⟨-, -, x₀, -⟩ := w198727.1 (h.v915263 (w450974.2 h0))
  obtain ⟨a₀, -⟩ := Function.ne_iff.1 h0
  obtain ⟨f, κ, c, K, hK, h⟩ := h.resolve_left (w450974.2 h0)
  obtain ⟨φ, K', hφ, hK', H⟩ := w947141 p₀ hK a₀ x₀
  rw [w707299] at h
  have hR : R = _ := (congrFun (congrFun h default) default).trans (H _)
  refine ⟨_, _, φ, hφ, fun hz => h0 ?_, (congrArg (fun R => F.val (w156992 R y')) hR).trans_le (w003257 F hK' _)⟩
  rw [hR]
  exact (congrArg (w142603 K') hz).trans (w902425 _)

theorem w005028 {w349486 : V' → P₀} {y : V → P₀ ⊕ J} {φ : J → (∀ p, w933840 X' X p) → ℚ}
    (hφ : w320931 (Sum.elim (Sum.inl ∘ w349486) y) φ) (a₀ : ∀ v, X' v) (U : (∀ v, X' v) → ℚ) (S : (∀ v, X v) → ℚ) :
    w699384 (Sum.elim (Sum.inl ∘ w349486) y) φ (w668941 U S) = w668941 U (w699384 y (fun j x => φ j (v569708 a₀ x)) S) := by
  classical
  funext x
  simp only [w699384, w668941, w900067, mul_sum]
  rw [sum_eq_single (fun v => x (.inl v)) (fun a _ ha => sum_eq_zero fun b _ => ?_) (by simp)]
  · refine sum_congr rfl fun b _ => ?_
    have e : ∀ j, φ j (v569708 (fun v => x (.inl v)) b) = φ j (v569708 a₀ b) := fun j => hφ j _ _ fun v w573381 => by
      rcases v with v | v
      exacts [absurd w573381 Sum.inl_ne_inr, rfl]
    simp only [e, w182072, w460323, Sum.forall, implies_true, true_and, Sum.elim_inr, mul_ite, mul_zero]
    rw [mul_left_comm]
  · exact ite_eq_right fun h => ha (funext fun v => h (.inl v) rfl)

theorem w217821 (F : v412880 P) {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (y : V → P)
    (y' : V' → P) : F.val (w156992 (w668941 S T) (Sum.elim y y')) = F.val (w156992 S y) + F.val (w156992 T y') :=
  F.v542605 (W := w933840 X X') S T hS hT (fun _ => .refl _) (fun _ => .refl _) (Sum.elim y y')

theorem w793684 (F : v412880 P₀) (p₀ : P₀) {E : Type} {Y : E → Type} [Fintype E] [DecidableEq E]
    [∀ v, Fintype (Y v)] {R : (∀ v, Y v) → ℚ} {yR : E → P₀} {U : (∀ v, X' v) → ℚ} {w349486 : V' → P₀}
    {T : w889322 B Z W V X} {y : V → P₀ ⊕ J}
    (h : w671985 (w889322.w842520 B R) (Sum.inl ∘ yR) (w661838 (w889322.w842520 B U) T) (Sum.elim (Sum.inl ∘ w349486) y)) (h0 : R ≠ 0) :
    ∃ R' : (∀ v, X v) → ℚ, R' ≠ 0 ∧ w671985 (w889322.w842520 B R') (Sum.inl ∘ w570199 p₀ y) T y ∧
      F.val (w156992 R yR) ≤ F.val (w156992 U w349486) + F.val (w156992 R' (w570199 p₀ y)) := by
  have h' : w671985 (w661838 (w889322.w842520 B U) T) (Sum.elim (Sum.inl ∘ w349486) y)
      (fun z w => w668941 U (T z w) : w889322 B Z W _ _) (Sum.elim (Sum.inl ∘ w349486) y) :=
    w671985.w030617 (Equiv.punitProd Z) Prod.snd (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl
  obtain ⟨u, θ, φ, hφ, w713276, hle⟩ := w841625 F p₀ (h.trans h') h0
  have hc : w889322.v038025 (fun z w => w668941 U (T z w) : w889322 B Z W _ _) u θ = w668941 U (T.v038025 u θ) := by
    funext x
    simp only [w889322.v038025, w668941, mul_sum, mul_left_comm]
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 w713276
  rw [hc, w005028 hφ fun v => x₀ (.inl v)] at w713276 hle
  have hU : U ≠ 0 := fun hz => w713276 (by funext x; simp [w668941, hz])
  have hR' : w699384 y (fun j x => φ j (v569708 (fun v => x₀ (.inl v)) x)) (T.v038025 u θ) ≠ 0 :=
    fun hz => w713276 (by funext x; simp [w668941, hz])
  refine ⟨_, hR', (w462577 p₀ (fun j x x' H => hφ j _ _ fun v w573381 => ?_) _).trans (w671985.v038025 u θ), ?_⟩
  · rcases v with v | v
    exacts [rfl, H v w573381]
  · rw [← w217821 F hU hR']
    refine hle.trans_eq (congrArg (fun y => F.val (w156992 _ y)) (funext fun v => ?_))
    rcases v with v | v <;> rfl

end w357961.v174784.w918413
