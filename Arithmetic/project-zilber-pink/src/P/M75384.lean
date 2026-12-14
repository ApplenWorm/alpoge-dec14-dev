module

public import P.M13000

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w918413
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable {P₀ J : Type} [Fintype J]

def w570199 (p₀ : P₀) (y : V → P₀ ⊕ J) (v : V) : P₀ := (y v).elim id fun _ => p₀

theorem w336087 (p₀ : P₀) {y : V → P₀ ⊕ J} {v : V} {p : P₀} (h : y v = .inl p) :
    w570199 p₀ y v = p := by
  simp [w570199, h]

open Classical in
theorem w399285 (y : V → P₀ ⊕ J) (φ : J → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    w699384 y φ S =
      w142603 (fun x x' => (∏ v, if (y v).isLeft → x' v = x v then 1 else 0) * ∏ j, φ j x') S := by
  funext x
  simp only [w699384, w142603, prod_ite_zero, prod_const_one, mem_univ, forall_const]
  refine sum_congr rfl fun x' _ => ?_
  split_ifs <;> simp

theorem w462577 (p₀ : P₀) {y : V → P₀ ⊕ J} {φ : J → (∀ v, X v) → ℚ} (hφ : w320931 y φ)
    (S : (∀ v, X v) → ℚ) :
    w671985 (w889322.w842520 B (w699384 y φ S)) (Sum.inl ∘ w570199 p₀ y) (w889322.w842520 B S) y := by
  classical
  rw [w399285]
  refine w671985.w300831 (T := w889322.w842520 B S) (Loc.mul (Loc.v227210 univ fun v _ =>
    w509897.v807956 (p := y v) fun a a' b b' ha hb => ?_) (Loc.v227210 univ fun j _ =>
    w509897.v807956 (p := .inr j) fun _ _ b b' _ => hφ j b b'))
  rcases w573381 : y v with p | j
  · simp [w573381, ha v (by simp [w570199, w573381]), hb v rfl]
  · simp [w573381]

theorem w947141 (p₀ : P₀) {y' : V' → P₀} {y : V → P₀ ⊕ J} {K : (∀ v, X' v) → (∀ v, X v) → ℚ}
    (hK : Loc (Sum.inl ∘ y') y K) (a₀ : ∀ v, X' v) (x₀ : ∀ v, X v) :
    ∃ φ K', w320931 y φ ∧ Loc y' (w570199 p₀ y) K' ∧ ∀ S, w142603 K S = w142603 K' (w699384 y φ S) := by
  classical
  obtain ⟨s, k, w082701, hk, hK'⟩ := hK.v266326 (univ.image Sum.inr)
  refine ⟨fun j => k (.inr j) a₀, fun a b => (∏ p ∈ s.toLeft, k (.inl p) a b) *
    if ∀ v, (y v).isRight → b v = x₀ v then 1 else 0, fun j b b' => hk _ a₀ a₀ b b' fun _ _ => rfl,
    Loc.mul (Loc.v227210 _ fun p _ => w509897.v807956 (p := p) fun a a' b b' ha hb =>
      hk _ a a' b b' (fun u hu => ha u (Sum.inl_injective hu)) fun v w573381 => hb v (w336087 p₀ w573381))
    (w509897.v807956 (p := p₀) fun a a' b b' _ hb => if_congr (forall_congr' fun v =>
      imp_congr_right fun w573381 => by
        obtain ⟨j, hj⟩ := Sum.isRight_iff.1 w573381; rw [hb v (by simp [w570199, hj])]) rfl rfl),
    fun S => funext fun a => ?_⟩
  simp only [w142603, w699384, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x' _ => ?_
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ∀ v, X v, ∀ v, b₀ v = if (y v).isLeft then x' v else x₀ v :=
    ⟨_, fun _ => rfl⟩
  rw [Fintype.sum_eq_single b₀ fun b hb => ?_]
  · have hc : ∀ v, (y v).isLeft → x' v = b₀ v := fun v w573381 => by simp [hb₀, w573381]
    have hx : ∀ v, (y v).isRight → b₀ v = x₀ v := fun v w573381 => by
      simp [hb₀, Sum.not_isLeft.2 w573381]
    rw [if_pos hc, if_pos hx, hK' s subset_rfl, prod_sum_eq_prod_toLeft_mul_prod_toRight,
      eq_univ_of_forall fun j => mem_toRight.2 (w082701 (by simp))]
    simp only [fun p => hk (.inl p) a a b₀ x' (fun _ _ => rfl) fun v w573381 => by simp [hb₀, w573381],
      fun j => hk (.inr j) a₀ a x' x' (fun u hu => by simp at hu) fun _ _ => rfl]
    ring
  beta_reduce
  split_ifs with h₁ h₂ <;> try simp only [mul_zero, zero_mul]
  refine absurd (funext fun v => ?_) hb
  rw [hb₀]; split_ifs with hl
  exacts [(h₂ v hl).symm, h₁ v (by simpa using hl)]

theorem w841625 (F : v412880 P₀) (p₀ : P₀) {R : (∀ v, X' v) → ℚ} {y' : V' → P₀} {T : w889322 B Z W V X}
    {y : V → P₀ ⊕ J} (h : w671985 (w889322.w842520 B R) (Sum.inl ∘ y') T y) (h0 : R ≠ 0) :
    ∃ u θ φ, w320931 y φ ∧ w699384 y φ (T.v038025 u θ) ≠ 0 ∧
      F.val (w156992 R y') ≤ F.val (w156992 (w699384 y φ (T.v038025 u θ)) (w570199 p₀ y)) := by
  obtain ⟨f, κ, c, K, hK, hR⟩ := h.resolve_left (w450974.2 h0)
  have hR' := congrFun (congrFun hR 1) 1
  simp only [w889322.w842520, w384863, w707299] at hR'
  subst hR'
  obtain ⟨a₀, ha⟩ := Function.ne_iff.1 h0
  obtain ⟨x₀, -⟩ := exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨φ, K', hφ, hK', w854993⟩ := w947141 p₀ hK a₀ x₀
  rw [w854993] at h0 ⊢
  exact ⟨_, _, φ, hφ, fun h => h0 (by rw [h, w902425]), w003257 F hK' _⟩

theorem w005028 {w349486 : V' → P₀} {y : V → P₀ ⊕ J} {φ : J → (∀ p, w933840 X' X p) → ℚ}
    (hφ : w320931 (Sum.elim (Sum.inl ∘ w349486) y) φ) (a₀ : ∀ v, X' v) (U : (∀ v, X' v) → ℚ)
    (S : (∀ v, X v) → ℚ) : w699384 (Sum.elim (Sum.inl ∘ w349486) y) φ (w668941 U S) =
      w668941 U (w699384 y (fun j x => φ j (v569708 a₀ x)) S) := by
  funext x
  simp only [w699384, w668941]
  rw [w900067, Fintype.sum_eq_single (fun v => x (.inl v)) fun a ha => ?_, mul_sum]
  · refine sum_congr rfl fun b _ => ?_
    have hφ' : ∀ j, φ j (v569708 (fun v => x (.inl v)) b) = φ j (v569708 a₀ b) := fun j =>
      hφ j _ _ fun | .inl _, hp => by simp at hp | .inr _, _ => rfl
    split_ifs with h₁ h₂ h₂
    · simp only [w182072, w460323, hφ']; ring
    · exact (h₂ fun v => h₁ (.inr v)).elim
    · exact (h₁ fun | .inl _, _ => rfl | .inr v, hp => h₂ v hp).elim
    · simp
  · exact sum_eq_zero fun b _ => if_neg fun h => ha (funext fun v => h (.inl v) rfl)

theorem w217821 (F : v412880 P) {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0)
    (y : V → P) (y' : V' → P) :
    F.val (w156992 (w668941 S T) (Sum.elim y y')) = F.val (w156992 S y) + F.val (w156992 T y') := by
  exact F.v542605 (W := w933840 X X') S T hS hT (fun _ => .refl _) (fun _ => .refl _) (Sum.elim y y')

theorem w793684 (F : v412880 P₀) (p₀ : P₀) {E : Type} {Y : E → Type} [Fintype E] [DecidableEq E]
    [∀ v, Fintype (Y v)] {R : (∀ v, Y v) → ℚ} {yR : E → P₀} {U : (∀ v, X' v) → ℚ} {w349486 : V' → P₀}
    {T : w889322 B Z W V X} {y : V → P₀ ⊕ J}
    (h : w671985 (w889322.w842520 B R) (Sum.inl ∘ yR) (w661838 (w889322.w842520 B U) T) (Sum.elim (Sum.inl ∘ w349486) y))
    (h0 : R ≠ 0) :
    ∃ R' : (∀ v, X v) → ℚ, R' ≠ 0 ∧ w671985 (w889322.w842520 B R') (Sum.inl ∘ w570199 p₀ y) T y ∧
      F.val (w156992 R yR) ≤ F.val (w156992 U w349486) + F.val (w156992 R' (w570199 p₀ y)) := by
  have h1 := h.trans (w671985.w030617 (T := fun z w => w668941 U (T z w)) (Equiv.punitProd Z) Prod.snd
    (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl)
  obtain ⟨z, w, x, hx⟩ := w198727.1 (h1.v915263 (w450974.2 h0))
  have hU : U ≠ 0 := fun hU => hx (by simp [w668941, hU])
  obtain ⟨u, θ, φ, hφ, hE, hle⟩ := w841625 F p₀ h1 h0
  have hc : w889322.v038025 (fun z w => w668941 U (T z w)) u θ = w668941 U (T.v038025 u θ) := by
    funext x; simp only [w889322.v038025, w668941, mul_sum, mul_left_comm]
  rw [hc, w005028 hφ (fun v => x (.inl v))] at hE hle
  have hR : w699384 y (fun j x' => φ j (v569708 (fun v => x (.inl v)) x')) (T.v038025 u θ) ≠ 0 :=
    fun h => hE (by rw [h]; funext; simp [w668941])
  refine ⟨_, hR, (w462577 p₀ (fun j a b hab => hφ j _ _ fun
    | .inl _, _ => rfl | .inr v, hp => hab v hp) _).trans (w671985.v038025 u θ), ?_⟩
  rw [← w217821 F hU hR]
  convert hle using 3
  ext (_ | _) <;> rfl

end w357961.v174784.w918413
