import P.M34291
import P.M78394
import P.M30243
import P.M33608
import P.M14916
set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open Matrix Complex Filter Topology Metric w810138 w810138.w527224
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302)
open MvPolynomial (eval)
open w228282.w642562.w641763 (w905812 w101995 w675701)
variable {g r : ℕ}

def up (lam : ℝ) (T : w300491 (g + r)) : w300491 (g + r) := T + v394629 g (((lam : ℂ) * I) • (1 : w300491 r))
@[simp] theorem w605791 (S : w300491 r) (i : Fin g) (b : Fin (g + r)) : v394629 g S (Fin.castAdd r i) b = 0 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) b <;> simp [v394629]
@[simp] theorem w679504 (S : w300491 r) (i : Fin g) (b : Fin (g + r)) : v394629 g S b (Fin.castAdd r i) = 0 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) b <;> simp [v394629]
@[simp] theorem w521975 (S : w300491 r) (i j : Fin r) : v394629 g S (Fin.natAdd g i) (Fin.natAdd g j) = S i j := by simp [v394629]
theorem w839497 {R : Type} {A B : Matrix (Fin (g + r)) (Fin (g + r)) R}
    (h1 : ∀ i b, A (Fin.castAdd r i) b = B (Fin.castAdd r i) b) (h2 : ∀ i b, A b (Fin.castAdd r i) = B b (Fin.castAdd r i))
    (h3 : ∀ i j, A (Fin.natAdd g i) (Fin.natAdd g j) = B (Fin.natAdd g i) (Fin.natAdd g j)) : A = B := by
  ext a b
  refine Fin.addCases (fun i => h1 i b) (fun i => ?_) a
  exact Fin.addCases (fun j => h2 j _) (fun j => h3 i j) b
theorem w146377 (S S' : w300491 r) : v394629 g S + v394629 g S' = v394629 g (S + S') := w839497 (by simp) (by simp) (by simp)
theorem w924787 : v394629 g (0 : w300491 r) = 0 := w839497 (by simp) (by simp) (by simp)
theorem w618685 {S : w300491 r} (h : S.IsSymm) : (v394629 g S).IsSymm :=
  w839497 (by simp) (by simp) fun i j => by simp [h.apply]
theorem w408640 (c : ℂ) : (c • (1 : w300491 r)).IsSymm := isSymm_one.smul c
theorem w197813 (T : w300491 (g + r)) (S : w300491 r) : v918804 (T + v394629 g S) = v918804 T := by ext i j; simp [v918804]
theorem w541258 {T : w300491 (g + r)} (h : T ∈ w982834 g r) {S : w300491 r} (hS : S.IsSymm) : T + v394629 g S ∈ w982834 g r :=
  ⟨h.1.add (w618685 hS), by have := w197813 T S; unfold v918804 at this; rw [this]; exact h.2⟩
theorem w906444 {G G' : ℕ} {ι : Fin G' → Fin G} (hι : Function.Injective ι) {τ : w300491 G} (h : τ ∈ w499241 G) :
    τ.submatrix ι ι ∈ w499241 G' := ⟨h.1.submatrix ι, h.2.submatrix hι⟩
theorem w370808 {T : w300491 (g + r)} (h : T ∈ w499241 (g + r)) : T ∈ w982834 g r :=
  ⟨h.1, w906444 (Fin.castAdd_injective _ _) h⟩
theorem w580322 {T : w300491 (g + r)} (h : T ∈ w982834 g r) (lam : ℝ) : up lam T ∈ w982834 g r := w541258 h (w408640 _)
theorem v649987 (lam : ℝ) (T : w300491 (g + r)) : up lam T + v394629 g (-((lam : ℂ) * I) • (1 : w300491 r)) = T := by
  rw [up, add_assoc, w146377, neg_smul, add_neg_cancel, w924787, add_zero]

theorem w117055 (w079641 : v972529) (w066881 : w867821) (w894543 : w907858) {γ : w467740 (g + r)} (hγ : w419489 γ) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) :
    v089970 γ.1 T ∈ w982834 g r ∧ v918804 (v089970 γ.1 T) = v089970 (w769232 γ.1) (v918804 T) ∧
      ∀ S : w300491 r, S.IsSymm → v089970 γ.1 (T + v394629 g S) = v089970 γ.1 T + v394629 g S := by
  obtain ⟨γ₀, h0, b, c, hc, e⟩ := (((w066881 g r).1 ℚ).1 _).1 ((w066881 g r).2.2.1 γ hγ).1
  have e0 : v886128 (w769232 γ.1) = γ₀ := (congrArg w769232 e).trans (((w066881 g r).1 ℚ).2.2 γ₀ h0 b c).1
  obtain ⟨t1, t2, -, w748634⟩ := (w894543 g r).1 T hT
  have w416359 : w913766 γ₀ (v918804 T) ∈ w499241 g := (((w079641 g).2.2.2 γ₀ h0).2 _ hT.2).1
  have s0 : (v708981 (w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 b) (toR γ₀ * w340883 T))).IsSymm := by
    refine IsSymm.map (IsSymm.add (hc.map _) (IsSymm.smul ?_ _)) _
    simp only [IsSymm, w601501, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
    abel
  have key : ∀ s : w300491 r, s.IsSymm → v089970 γ.1 (v749107 (v918804 T) (w340883 T) s) = v749107 (w913766 γ₀ (v918804 T)) (toR γ₀ * w340883 T + w343542 b)
      (s + v708981 (w343542 c + (2 : ℝ)⁻¹ • w601501 (w343542 b) (toR γ₀ * w340883 T))) := fun s hs => by
    rw [(w079641 _).1, e]; exact ((w894543 g r).2.1 _ hT.2 _ s hs).2.2.2.2 γ₀ h0 b c hc
  have w456038 := key _ t2
  rw [t1] at w456038
  obtain ⟨u1, w780697, w991243, u4, -⟩ := (w894543 g r).2.1 _ w416359 (toR γ₀ * w340883 T + w343542 b) _ (t2.add s0)
  rw [← w456038] at u1 w780697 w991243 u4
  refine ⟨u1, by rw [w780697, (w079641 g).1, e0], fun S hS => ?_⟩
  rw [w748634, key _ (t2.add hS), ((w894543 g r).1 _ u1).2.2.2, w780697, w991243, u4, add_right_comm]

theorem w851398 (w066881 : w867821) {Γ : Type} [Group Γ] (ρ : Γ →* w467740 (g + r)) (h : ∀ γ, w419489 (ρ γ)) :
    ∃ π : Γ →* w467740 g, ∀ γ, (π γ).1 = w769232 (ρ γ).1 := by
  choose π b c h1 h2 using fun γ => ((w066881 g r).2.2.1 _ (h γ)).2
  have tm : ∀ {G : ℕ} (A B : v460876 G ℤ), v886128 (A * B) = v886128 A * v886128 B := fun _ _ => Matrix.map_mul (f := Int.castRingHom ℚ)
  have sp : ∀ δ : w467740 g, v886128 δ.1 ∈ symplecticGroup (Fin g) ℚ := fun δ => SymplecticGroup.map_mem δ.2 (Int.castRingHom ℚ)
  refine ⟨MonoidHom.mk' π fun γ δ => Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_), h1⟩
  have e1 : v886128 (ρ (γ * δ)).1 = v886128 (ρ γ).1 * v886128 (ρ δ).1 := by rw [map_mul]; exact tm _ _
  rw [h2, h2, h2, (((w066881 g r).1 ℚ).2.2 _ (sp _) _ _).2.1] at e1
  have e2 := congrArg w769232 e1
  rw [(((w066881 g r).1 ℚ).2.2 _ (sp _) _ _).1, (((w066881 g r).1 ℚ).2.2 _ (mul_mem (sp _) (sp _)) _ _).1, ← tm] at e2
  exact e2

theorem w171840 (w894543 : w907858) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) (lam : ℝ) :
    up lam T ∈ w499241 (g + r) ↔ ((w833695 T).map im + lam • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  obtain ⟨-, t2, -, w748634⟩ := (w894543 g r).1 T hT
  rw [((w894543 g r).1 _ (w580322 hT lam)).2.2.1, up, w748634, ((w894543 g r).2.1 (v918804 T) hT.2 _ _ (t2.add (w408640 _))).2.2.2.1]
  congr! 1
  ext i j
  by_cases e : i = j <;> simp [e]

theorem w769893 (l1 : v804937) {τ : w300491 g} (h : τ ∈ w499241 g) {B : ℝ} (hB : w488775 B (w040329 τ)) (x : Fin g → ℝ) (a : Fin g) :
    x a ^ 2 ≤ B * (x ⬝ᵥ τ.map im *ᵥ x) := by
  have := (w693528 l1 τ h B hB (Sum.elim (τ.map re *ᵥ x) x) (.inr a)).2
  rwa [w056436 τ h.1, sub_self, zero_dotProduct, zero_add] at this
theorem w088417 (T : w300491 (g + r)) (x : Fin g → ℝ) :
    Fin.append x (0 : Fin r → ℝ) ⬝ᵥ T.map im *ᵥ Fin.append x 0 = x ⬝ᵥ (v918804 T).map im *ᵥ x := by
  simp [dotProduct, mulVec, Fin.sum_univ_add, v918804]
theorem w608157 (lam : ℝ) (T : w300491 (g + r)) (x : Fin (g + r) → ℝ) : x ⬝ᵥ (up (lam + 1) T).map im *ᵥ x =
    x ⬝ᵥ (up lam T).map im *ᵥ x + ∑ j, x (Fin.natAdd g j) ^ 2 := by
  have : (up (lam + 1) T).map im = (up lam T).map im + diagonal (Fin.append (0 : Fin g → ℝ) fun _ => 1) := by
    refine w839497 (fun i b => by simp [up, diagonal_apply]) (fun i b => ?_) fun i j => ?_
    · by_cases e : b = Fin.castAdd r i <;> simp [up, diagonal_apply, e]
    · by_cases e : i = j <;> simp [up, diagonal_apply, e, add_assoc]
  rw [this, add_mulVec, dotProduct_add]
  simp [dotProduct, mulVec_diagonal, Fin.sum_univ_add, sq]
def w132934 (lam : ℝ) (T : w300491 (g + r)) : Prop := ∀ x : Fin (g + r) → ℝ, 0 ≤ x ⬝ᵥ (up lam T).map im *ᵥ x
theorem w219098 {lam : ℝ} {T : w300491 (g + r)} (h : up lam T ∈ w499241 (g + r)) : w132934 lam T := fun x => by
  simpa using h.2.posSemidef.dotProduct_mulVec_nonneg x
theorem w238279 (x : Fin (g + r) → ℝ) : Fin.append (fun i => x (Fin.castAdd r i)) (0 : Fin r → ℝ) =
    x - Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j) := by
  funext a
  refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> simp
theorem w749539 {lam : ℝ} {T : w300491 (g + r)} (hT : T ∈ w982834 g r) (h : w132934 lam T) : up (lam + 1) T ∈ w499241 (g + r) := by
  have hs := (w580322 hT (lam + 1)).1
  refine ⟨hs, .of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.2 (hs.map im)) fun x hx => ?_⟩
  rw [star_trivial]
  by_cases e : ∀ j, x (Fin.natAdd g j) = 0
  · have e1 : Fin.append (fun i => x (Fin.castAdd r i)) (0 : Fin r → ℝ) = x := by
      funext a
      refine Fin.addCases (fun i => ?_) (fun i => ?_) a <;> simp [e]
    rw [← e1, w088417, up, w197813]
    have := hT.2.2.dotProduct_mulVec_pos (x := fun i => x (Fin.castAdd r i)) fun e2 => hx (by
      funext a
      exact Fin.addCases (fun i => congrFun e2 i) (fun i => e i) a)
    rwa [star_trivial] at this
  · push Not at e
    obtain ⟨j, hj⟩ := e
    rw [w608157]
    exact add_pos_of_nonneg_of_pos (h x)
      (Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, by positivity⟩)
theorem w800970 (l1 : v804937) {lam B M : ℝ} {T : w300491 (g + r)} (hT : T ∈ w982834 g r) (h : w132934 lam T) (h0 : 0 ≤ B) (h1 : 0 ≤ M)
    (hB : w488775 B (w040329 (v918804 T))) (hM : w488775 M ((up (lam + 1) T).map im)) :
    w488775 (1 + B * (2 + 2 * ((g + r : ℕ) * ((g + r : ℕ) * M)))) ((up (lam + 1) T).map im)⁻¹ := by
  have hQ := w749539 hT h
  refine w365147 hQ.2 (by positivity) fun x a => ?_
  have q0 := w219098 hQ
  have a1 : ∀ j, x (Fin.natAdd g j) ^ 2 ≤ x ⬝ᵥ (up (lam + 1) T).map im *ᵥ x := fun j => by
    rw [w608157]
    exact le_add_of_nonneg_of_le (h x)
      (Finset.single_le_sum (f := fun j => x (Fin.natAdd g j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  have a2 := w000174 hM (x := Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j)) fun b =>
    Fin.addCases (fun i => by simpa using q0 x) (fun j => by simpa using a1 j) b
  have a3 := w088417 (up (lam + 1) T) fun i => x (Fin.castAdd r i)
  have w560602 := q0 (x + Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j))
  have w531508 := q0 x
  rw [w238279, show v918804 (up (lam + 1) T) = v918804 T from w197813 _ _] at a3
  rw [Fintype.card_fin] at a2
  generalize (up (lam + 1) T).map im = Q at a1 a2 a3 w560602 w531508 ⊢
  generalize (Fin.append (0 : Fin g → ℝ) fun j => x (Fin.natAdd g j)) = y at a2 a3 w560602
  simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub] at a3 w560602
  have w142267 : 0 ≤ B * (2 + 2 * ((g + r : ℕ) * ((g + r : ℕ) * M))) * (x ⬝ᵥ Q *ᵥ x) := by positivity
  refine Fin.addCases (fun i => ?_) (fun j => by linarith [a1 j]) a
  have a7 := w769893 l1 (show v918804 T ∈ w499241 g from hT.2) hB (fun i => x (Fin.castAdd r i)) i
  have w955566 := mul_le_mul_of_nonneg_left (show (fun i => x (Fin.castAdd r i)) ⬝ᵥ (v918804 T).map im *ᵥ (fun i => x (Fin.castAdd r i))
    ≤ (2 + 2 * ((g + r : ℕ) * ((g + r : ℕ) * M))) * (x ⬝ᵥ Q *ᵥ x) by linarith) h0
  linarith

section
variable {ι : Type} {B : ι → ℝ} (hB : ∀ i, 2 ≤ B i)
theorem w508730.w068695 {m n E : Type} [NormedRing E] {F : ι → Matrix m n E} {K : ι → ℝ} (h : v505362 B K) (e : ∀ i, w488775 (K i) (F i)) :
    w508730 B F := fun p q => h.v558824 fun i => (e i p q).trans (le_abs_self _)
theorem w508730.v382633 {m n : Type} {F : ι → Matrix m n ℂ} (h : w508730 B F) : w508730 B fun i => (F i).map re := h.map abs_re_le_norm
theorem w508730.v825352 {m n : Type} {F : ι → Matrix m n ℂ} (h : w508730 B F) : w508730 B fun i => (F i).map im := h.map abs_im_le_norm
theorem w508730.v708981 {m n : Type} {F : ι → Matrix m n ℝ} (h : w508730 B F) : w508730 B fun i => v708981 (F i) := h.map fun x => (norm_real x).le
include hB
theorem v505362.v011996 : v505362 B B := v505362.self fun i => (Real.norm_of_nonneg (zero_le_two.trans (hB i))).le
theorem w508730.w040329 {τ : ι → w300491 g} (h : w508730 B τ) (h' : w508730 B fun i => ((τ i).map Complex.im)⁻¹) : w508730 B fun i => w040329 (τ i) :=
  w508730.v208223 (h.v382633.mul hB h') (h.v825352.add hB ((h.v382633.mul hB h').mul hB h.v382633)).v480196 h' (h'.mul hB h.v382633).v480196
theorem w508730.w255345 {c : ι → ℂ} (h : v505362 B c) : w508730 B fun i => v394629 g (c i • (1 : w300491 r)) :=
  (w508730.v208223 (w508730.const hB 0) (w508730.const hB 0) (w508730.const hB 0) fun p q => h.mul (v505362.const hB ((1 : w300491 r) p q))).sub' _ _
theorem w508730.w421220 {τ : ι → w300491 g} (h : ∀ i, τ i ∈ w499241 g ∧ w488775 (B i) (w810138.w040329 (τ i))) : w508730 B τ :=
  w508730.w068695 ((v505362.const hB ((g : ℝ) + 1)).mul ((v505362.v011996 hB).pow hB 2)) fun i =>
    w916522 _ (h i).1 _ (one_le_two.trans (hB i)) (h i).2
end

theorem w375114 (l1 : v804937) (w079641 : v972529) (w367541 : w468798.w153466) (w066881 : w867821) (w894543 : w907858) : w675701 := by
  intro g r
  let ι := {x : ℝ × w541248 (g + r) × ℝ // x.2.1 ∈ w624951 (g + r) ∧ 2 ≤ x.2.2 ∧ |x.1| ≤ x.2.2 ∧ w488775 x.2.2 (w990159 x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : ∀ i, 2 ≤ B i := fun i => i.2.2.1
  let T : ι → w300491 (g + r) := fun i => w905812 i.1.1 i.1.2.1
  have p1 : w508730 B T := (w508730.w421220 hB fun i : ι => ⟨i.2.1, i.2.2.2.2⟩).add hB
    (w508730.w255345 hB (v505362.self fun i => by simpa using i.2.2.2.1))
  have p2 : w508730 B fun i => v918804 (T i) := p1.sub' _ _
  have w042049 : w508730 B fun i => ((v918804 (T i)).map im)⁻¹ := w508730.w068695 (v505362.v011996 hB) fun i => by
    rw [show v918804 (T i) = v918804 (sym i.1.2.1) from w197813 _ _]
    refine w365147 (w370808 i.2.1).2.2 (zero_le_two.trans (hB i)) fun x a => ?_
    have := w769893 l1 i.2.1 i.2.2.2.2 (Fin.append x 0) (Fin.castAdd r a)
    rwa [w088417, Fin.append_left] at this
  have w182631 : w508730 B fun i => w476996 (T i) := p1.sub' _ _
  have w682313 : w508730 B fun i => w340883 (T i) := by
    rintro (p | p) q
    exacts [(w182631.v382633.v121055 hB (p2.v382633.mul hB (w042049.mul hB w182631.v825352))) p q, (w042049.mul hB w182631.v825352).v480196 p q]
  have w734003 : w508730 B fun i => v708981 (w340883 (T i)).toRows₂ := w508730.v708981 fun p q => w682313 (.inr p) q
  have w868376 : w508730 B fun i => w833695 (T i) := (p1.sub' _ _).add hB (((w734003.v159054.mul hB w182631).add hB (w182631.v159054.mul hB w734003)).smul hB _)
  obtain ⟨c, hc⟩ := (w508730.v208223 (w508730.v208223 p1 (w508730.const hB 0) (w508730.const hB 0) w868376) (w508730.const hB 0) (w508730.const hB 0)
    (w508730.w270753 (p2.w040329 hB w042049).v708981 w682313.v708981)).w236842 hB
  refine ⟨c, fun lam w hw => ⟨w541258 (w370808 hw) (w408640 _), fun γ hγ => ?_, fun B h1 h2 h3 => ?_⟩⟩
  · rw [w905812, w905812, w635917 w367541 γ w hw, (w117055 w079641 w066881 w894543 hγ (w370808 hw)).2.2 _ (w408640 _)]
  · have := hc ⟨(lam, w, B), hw, h1, h2, h3⟩
    exact ⟨fun p q => this (.inl (.inl p)) (.inl (.inl q)), fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inl q))),
      fun p q => (norm_real _).ge.trans (this (.inr p) (.inr (.inr q))), fun p q => this (.inl (.inr p)) (.inl (.inr q))⟩

theorem w410453 {R : Type} [Field R] (c : R) (a : v460876 g R) (v : w228282.w772616 g r R) (S : w599178 r R) :
    (∀ p q, v602622 c a v S (w694113 g r (.inl p)) (w694113 g r (.inl q)) = a p q) ∧
    (∀ p q, v602622 c a v S (w694113 g r (.inl p)) (w694113 g r (.inr (.inr q))) = v p q) ∧
    ∀ p q, v602622 c a v S (w694113 g r (.inr (.inl p))) (w694113 g r (.inr (.inr q))) = S p q := by
  refine ⟨fun p q => ?_, fun p q => ?_, fun p q => ?_⟩ <;> simp [v602622, w683382]

theorem w705532 (l1 : v804937) (w894543 : w907858) (w258653 : w781981) (g r : ℕ) : ∃ c : ℕ, ∀ T ∈ w982834 g r, ∀ lam B : ℝ, 2 ≤ B → |lam + 1| ≤ B →
    w132934 lam T → w488775 B (w779923 T) → w488775 (B ^ c) (w040329 (up (lam + 1) T)) := by
  let ι := {x : ℝ × w300491 (g + r) × ℝ // x.2.1 ∈ w982834 g r ∧ 2 ≤ x.2.2 ∧ |x.1 + 1| ≤ x.2.2 ∧ w132934 x.1 x.2.1 ∧ w488775 x.2.2 (w779923 x.2.1)}
  let B : ι → ℝ := fun i => i.1.2.2
  have hB : ∀ i, 2 ≤ B i := fun i => i.2.2.1
  let T : ι → w300491 (g + r) := fun i => i.1.2.1
  have hg : ∀ i : ι, w488775 (B i) (v602622 I (v708981 (w040329 (v918804 (T i)))) (I • v708981 (w340883 (T i)) - v708981 (w040329 (v918804 (T i)) * w340883 (T i)))
      ((2 * I) • w833695 (T i) - (2 : ℂ)⁻¹ • v708981 (w601501 (w340883 (T i)) (w040329 (v918804 (T i)) * w340883 (T i))))) := fun i =>
    (w258653 g r _ i.2.1).2.2.1 ▸ i.2.2.2.2.2
  have w747348 : ∀ i, w488775 (B i) (w040329 (v918804 (T i))) := fun i p q => by
    have := hg i (w694113 g r (.inl p)) (w694113 g r (.inl q))
    rw [(w410453 _ _ _ _).1] at this
    exact (norm_real _).ge.trans this
  have p1 : w508730 B fun i => w040329 (v918804 (T i)) := w508730.w068695 (v505362.v011996 hB) w747348
  have p2 : w508730 B fun i => v918804 (T i) := w508730.w421220 hB fun i => ⟨i.2.1.2, w747348 i⟩
  have w042049 : w508730 B fun i => w340883 (T i) := w508730.w068695 (v505362.v011996 hB) fun i p q => by
    have := (abs_im_le_norm _).trans (hg i (w694113 g r (.inl p)) (w694113 g r (.inr (.inr q))))
    rw [(w410453 _ _ _ _).2.1] at this
    simpa [v708981] using this
  have w182631 : w508730 B fun i => (2 * I) • w833695 (T i) - (2 : ℂ)⁻¹ • v708981 (w601501 (w340883 (T i)) (w040329 (v918804 (T i)) * w340883 (T i))) :=
    w508730.w068695 (v505362.v011996 hB) fun i p q => by
      have := hg i (w694113 g r (.inr (.inl p))) (w694113 g r (.inr (.inr q)))
      rwa [(w410453 _ _ _ _).2.2] at this
  have w682313 := p1.mul hB w042049
  have w734003 : w508730 B fun i => w601501 (w340883 (T i)) (w040329 (v918804 (T i)) * w340883 (T i)) :=
    ((w682313.v159054.mul hB (w508730.const hB _)).mul hB w042049).v121055 hB ((w042049.v159054.mul hB (w508730.const hB _)).mul hB w682313)
  have w868376 : w508730 B fun i => w833695 (T i) := ((w182631.add hB (w734003.v708981.smul hB (2 : ℂ)⁻¹)).smul hB (2 * I)⁻¹).congr fun i => by
    rw [sub_add_cancel, inv_smul_smul₀ (mul_ne_zero two_ne_zero I_ne_zero)]
  have w849435 : w508730 B fun i => w805591 (v918804 (T i)) * v708981 (w340883 (T i)) := (w508730.w270753 (w508730.const hB 1) p2.v480196).mul hB w042049.v708981
  have w268965 : w508730 B fun i => v708981 (w340883 (T i)).toRows₂ := w508730.v708981 fun p q => w042049 (.inr p) q
  have w087246 : w508730 B fun i => v749107 (v918804 (T i)) (w340883 (T i)) (w833695 (T i)) :=
    (w508730.v208223 p2 w849435 w849435.v159054 (w868376.v121055 hB (((w268965.v159054.mul hB w849435).add hB (w849435.v159054.mul hB w268965)).smul hB _))).sub' _ _
  have w105579 : w508730 B fun i => up (i.1.1 + 1) (T i) := (w087246.congr fun i => ((w894543 g r).1 _ i.2.1).1.symm).add hB
    (w508730.w255345 hB (v505362.self fun i => by rw [norm_mul, norm_I, mul_one, norm_real]; exact i.2.2.2.1))
  obtain ⟨c, hc⟩ := w105579.v825352.w236842 hB
  have w358612 : w508730 B fun i => ((up (i.1.1 + 1) (T i)).map im)⁻¹ := w508730.w068695
    ((v505362.const hB 1).add hB ((v505362.v011996 hB).mul ((v505362.const hB 2).add hB ((v505362.const hB 2).mul ((v505362.const hB _).mul
      ((v505362.const hB _).mul ((v505362.v011996 hB).pow hB c))))))) fun i =>
    w800970 l1 i.2.1 i.2.2.2.2.1 (zero_le_two.trans (hB i)) (pow_nonneg (zero_le_two.trans (hB i)) c) (w747348 i) (hc i)
  obtain ⟨c', hc'⟩ := (w105579.w040329 hB w358612).w236842 hB
  exact ⟨c', fun T h1 lam B h2 h3 h4 h5 => hc' ⟨(lam, T, B), h1, h2, h3, h4, h5⟩⟩

end w228282.w642562
