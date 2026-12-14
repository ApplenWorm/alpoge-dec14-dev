import P.M71731
import P.M66587
import P.M29557
import P.M24816

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w581521.w975152.K
open Matrix Polynomial w581521.L
open Lie (w059037 v298013)
open NormedSpace (exp)
open Lie Top Top.U
variable {D G H : w063846}

theorem w859012 {α : Matrix (Fin G.n) (Fin D.n) ℂ} {β : Matrix (Fin D.n) (Fin G.n) ℂ} (e : β * α = 1) {x y}
    (h : ad G.L ℂ y * α = α * ad D.L ℂ x) (a : w792351 G.L y) : w792351 D.L x := by
  simpa only [← Matrix.mul_assoc, e, one_mul, w792351] using congrArg (β * ·) ((w119670 h 3).symm.trans ((congrArg (· * α) a).trans h))
theorem w377429 {β : Matrix (Fin D.n) (Fin G.n) ℂ} (h : w949582 G.L D.L β) {x y} (c : w773707 (w059037 G.L ℂ) x y) : w773707 (w059037 D.L ℂ) (β *ᵥ x) (β *ᵥ y) :=
  w881288 _ _ (fun _ _ => (mulVec_sub _ _ _).symm) (fun _ _ => (h.w059037 _ _).symm) c
theorem w163596 {K : Submodule ℂ (w295602 D.n ℂ)} (h : ∀ x, ∀ y ∈ K, w059037 D.L ℂ x y ∈ K) {x y} (c : w773707 (w059037 D.L ℂ) x y) (m : y ∈ K) : x ∈ K := by
  induction c with
  | refl => exact m
  | tail _ e i => exact i (e.elim (fun e => (K.sub_mem_iff_right m).1 (e ▸ h _ _ m)) fun e => (K.sub_mem_iff_left m).1 (e ▸ h _ _ m))
theorem v419109 {x e f h : w295602 D.n ℂ} (a : w059037 D.L ℂ x e = e) (b : w059037 D.L ℂ x f = -f) (c : w059037 D.L ℂ x h = 0) (d : w059037 D.L ℂ e f = h)
    (p : w059037 D.L ℂ h e = 2 • e) (q : w059037 D.L ℂ h f = -(2 • f)) : w773707 (w059037 D.L ℂ) x (x - h) := by
  refine ((Relation.ReflTransGen.single (b := x + e) (.inl ?_)).tail (c := x - h + f) (.inr ?_)).tail (.inl ?_) <;>
    unfold w059037 at * <;> simp only [w512220, w550753, add_mulVec, sub_mulVec, mulVec_add, mulVec_sub, w567354, w605519 e x, w605519 e h,
      w605519 f x, w605519 f h, w605519 h x, a, b, c, d, p, q] <;> module
theorem w881442 {c : ℂ} {x y : w295602 D.n ℂ} (a : w792351 D.L x) (z : y ≠ 0) (h : w059037 D.L ℂ x y = c • y) : c = 0 ∨ c = 1 ∨ c = -1 := by
  have := congrArg (· *ᵥ y) a
  simp only [pow_three, ← mulVec_mulVec, show ad D.L ℂ x *ᵥ y = _ from h, mulVec_smul, smul_smul] at this
  simpa only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] using
    (by linear_combination smul_left_injective ℂ z this : c * ((c - 1) * (c + 1)) = 0)

theorem w317477 : w945320 := fun w358394 _ w520274 D E r A P n x x' a a' s => by
  obtain ⟨μ₀, u⟩ := w520274 r A P.w133764.1 n
  obtain ⟨𝔤, _, _, _, _, _, H, b, j, p, rfl, w828903, w630743, w367541, w030712, p1, p2⟩ := v024928 P D.mem
  replace w630743 : ∀ x y, w059037 D.L ℂ (j x) (j y) = j ⁅x, y⁆ := fun x y => (w630743 x y).symm
  have pr : ∀ x y, w059037 D.L ℂ x (p *ᵥ y) = p *ᵥ w059037 D.L ℂ x y := fun x y => by rw [w059037, w059037, mulVec_mulVec, mulVec_mulVec, (p1 x).2]
  have pl : ∀ x y, w059037 D.L ℂ (p *ᵥ x) y = p *ᵥ w059037 D.L ℂ x y := fun x y =>
    (w605519 _ _).trans ((congrArg _ (pr y x)).trans (by rw [w059037, w605519, mulVec_neg, neg_neg, w059037]))
  have pp : ∀ x, p *ᵥ p *ᵥ x = p *ᵥ x := fun x => p2 _ (p1 x).1
  have w846178 : ∀ d, (∀ i, w059037 D.L ℂ d (P.e i) = 0 ∧ w059037 D.L ℂ d (P.f i) = 0) ↔ p *ᵥ d = 0 := fun d => ⟨fun h => w128633 D.mem
    (ext_iff_mulVec.2 fun v => (pl d v).trans ((pr d v).symm.trans ((LT.A.w418082 (W := LinearMap.ker (ad D.L ℂ d).mulVecLin)
      (fun y k z l => (v511422 d y z).trans (by
        rw [show _ *ᵥ y = 0 from k, show ad D.L ℂ d *ᵥ z = 0 from l, w611040, zero_mulVec, mulVec_zero, add_zero])) h (p1 v).1).trans
          (zero_mulVec v).symm))), fun h i => by
    rw [← p2 _ (LT.A.w706950 i), ← p2 _ (LT.A.w582439 i), pr, pr, ← pl, ← pl, h, w059037, w059037, w611040]; simp⟩
  have he : ∀ (z : H) i, w059037 D.L ℂ (j z) (P.e i) = b.baseSupp i z • P.e i ∧ w059037 D.L ℂ (j z) (P.f i) = -b.baseSupp i z • P.f i :=
    fun z i => by
      rw [← (w367541 i).1, ← (w367541 i).2, w630743, w630743, neg_smul, ← map_smul, ← map_smul, b.baseSupp_apply_smul_e, b.baseSupp_apply_smul_f, map_neg,
        neg_neg]
      exact ⟨rfl, rfl⟩
  have h0 : ∀ z : H, (∀ i, b.baseSupp i z = 0) → j z = 0 := fun z h =>
    (p2 _ (w030712.le ⟨z, rfl⟩)).symm.trans ((w846178 _).1 fun i => by simpa [h] using he z i)
  have w739279 : ∀ a : 𝔤, w792351 D.L (j a) → j a ≠ 0 → ∃ z : H, w773707 (w059037 D.L ℂ) (j a) (j z) ∧ ∀ i, b.baseSupp i z = μ₀ i := fun a g a0 => by
    let := b.isCartanSubalgebra
    have jp : ∀ (e : 𝔤) (i : ℕ) y, ad D.L ℂ (j e) ^ i *ᵥ j y = j ((LieAlgebra.ad ℂ 𝔤 e ^ i) y) := fun e i => i.rec (by simp) fun i h y => by
      rw [pow_succ, pow_succ, ← mulVec_mulVec, show _ *ᵥ j y = _ from w630743 e y, h]; rfl
    obtain ⟨w, w247127, w187560⟩ := w358394 𝔤 H a (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := X ^ 3 - X) w415079
      (LinearMap.ext fun y => w828903 (by simp [← jp, show ad D.L ℂ (j a) ^ 3 = _ from g, ← w630743, w059037])))
    have c : w773707 (w059037 D.L ℂ) (j a) (j (⟨_, w187560⟩ : H)) := by
      dsimp only
      clear w187560
      induction w with
      | nil => exact .refl
      | cons e w i =>
        replace i := i fun e m => w247127 e (.tail _ m)
        refine i.trans ((congrArg _ ?_).mp (w065708 (w403913 i g).1 (j e)))
        rw [w634777 (N := Module.finrank ℂ 𝔤) (by
          rw [jp, ← aeval_X_pow (R := ℂ), ← (w247127 e (.head _)).charpoly_eq_X_pow_finrank, LinearMap.aeval_self_charpoly]; simp)]
        simp [jp]
    generalize (⟨_, w187560⟩ : H) = z at c
    choose μ m using fun i => show ∃ k : ℤ, b.baseSupp i z = k from (w881442 (w403913 c g).1 (P.mem i).1 (he z i).1).elim
      (⟨0, by simpa using ·⟩) (·.elim (⟨1, by simpa using ·⟩) (⟨-1, by simpa using ·⟩))
    obtain ⟨s, o, rfl⟩ := u μ (fun v r => by
      obtain ⟨y, w253539, e⟩ := LT.w485869 b id r
      have := w881442 (w403913 c g).1 ((map_ne_zero_iff j w828903).2 w253539) ((w630743 _ _).trans ((congrArg j (e z)).trans (map_smul _ _ _)))
      rw [show ∑ k, v k * b.baseSupp (id k) z = (v ⬝ᵥ μ : ℤ) by simp [m, dotProduct]] at this
      norm_cast at this
      rcases this with e | e | e <;> simp [e]) fun e => a0 (w163596 (K := ⊥) (fun x y k => by rw [show y = 0 from k]; exact mulVec_zero _)
        c (h0 z (by simp [m, e])))
    clear u
    induction o with
    | z => exact ⟨z, c, by simpa using m⟩
    | s s i _ h =>
      obtain ⟨y, c, m⟩ := h
      refine ⟨y - b.baseSupp i y • b.h' i, c.trans ?_, fun k => by
        simp [m, b.baseSupp_apply_h', vecMul_transpose, mulVec_add, sub_sub, mul_comm]⟩
      have q := he y i
      have q0 : w059037 D.L ℂ (j y) (j (b.h i)) = 0 := (w630743 _ _).trans ((congrArg j (congrArg Subtype.val
        (b.isLieAbelian_cartan.trivial y (b.h' i)))).trans (map_zero j))
      have w087246 := (w630743 _ _).trans (congrArg j (b.sl2 i).lie_e_f)
      have w105579 := (w630743 _ _).trans ((congrArg j (b.sl2 i).lie_h_e_nsmul).trans (map_nsmul _ _ _))
      have w358612 := (w630743 _ _).trans ((congrArg j (b.sl2 i).lie_h_f_nsmul).trans ((map_neg _ _).trans (congrArg _ (map_nsmul _ _ _))))
      simp only [w367541] at w087246 w105579 w358612
      change w773707 _ _ (j (y - _ • b.h i))
      rcases w881442 (w403913 c g).1 (P.mem i).1 q.1 with e | e | e <;>
        simp only [e, zero_smul, sub_zero, neg_smul, one_smul, neg_neg, map_sub, map_neg] at q ⊢
      exacts [.refl, v419109 q.1 q.2 q0 w087246 w105579 w358612, v419109 q.2 q.1 ((mulVec_neg _ _).trans (neg_eq_zero.2 q0)) ((w605519 _ _).trans
        (congrArg _ w087246)) (by rw [w059037, w846479, neg_mulVec]; exact neg_eq_iff_eq_neg.2 w358612) (by
          rw [w059037, w846479, neg_mulVec]; exact congrArg _ w105579)]
  have one : ∀ x x', w792351 D.L x → w792351 D.L x' → (p *ᵥ x = 0 ↔ p *ᵥ x' = 0) → w773707 (w059037 D.L ℂ) x (p *ᵥ x' + (x - p *ᵥ x)) := fun x x' a a' s => by
    have g : ∀ x, w792351 D.L x → ∃ y, j y = p *ᵥ x ∧ w792351 D.L (j y) := fun x a => (w030712.ge (p1 x).1).imp fun y e => ⟨e, ext_iff_mulVec.2 fun v => by
      simpa only [e, pow_three, ← mulVec_mulVec, ← w059037.eq_1, pl, pr, pp] using congrArg (p *ᵥ · *ᵥ v) a⟩
    simpa only [pp, add_sub_cancel] using w881288 (B' := w059037 D.L ℂ) (p *ᵥ · + (x - p *ᵥ x)) (p *ᵥ ·) (fun _ _ => by
      rw [add_sub_add_right_eq_sub, mulVec_sub]) (fun c d => by
        have : p *ᵥ (x - p *ᵥ x) = 0 := by rw [mulVec_sub, pp, sub_self]
        rw [w059037, w512220, add_mulVec, mulVec_add, mulVec_add, w567354, w605519 (x - _)]
        have k : ∀ c, w059037 D.L ℂ (p *ᵥ c) (x - p *ᵥ x) = 0 := fun c => by rw [pl, ← pr, this, w059037, mulVec_zero]
        simp only [← w059037.eq_1, k, pl c (p *ᵥ d), pr c d, pp, neg_zero, add_zero]) (show w773707 (w059037 D.L ℂ) (p *ᵥ x) (p *ᵥ x') from by
      by_cases z : p *ᵥ x = 0
      · rw [z, s.1 z]; exact .refl
      obtain ⟨⟨y, e, c⟩, y', e', c'⟩ := g x a, g x' a'
      obtain ⟨⟨w, d, f⟩, w', d', f'⟩ := w739279 y c (e ▸ z), w739279 y' c' (e' ▸ mt s.2 z)
      exact e ▸ e' ▸ d.trans ((sub_eq_zero.1 ((map_sub j _ _).symm.trans (h0 (w' - w) (by simp [f, f']))) :) ▸ w066414 d'))
  have w582664 : ∀ (σ : ℂ ≃+* ℂ) y z, w059037 D.L ℂ (σ ∘ y) (σ ∘ z) = σ ∘ w059037 D.L ℂ y z := fun σ y z => funext fun i => by
    simp [w059037, ad, mulVec, dotProduct, Matrix.sum_apply]
  have w833695 : ∀ (σ : ℂ ≃+* ℂ) (y : w295602 D.n ℂ), σ ∘ σ.symm ∘ y = y := fun σ y => funext fun _ => σ.apply_symm_apply _
  have s0 : ∀ (σ : ℂ ≃+* ℂ) (y : w295602 D.n ℂ), σ ∘ y = 0 ↔ y = 0 := fun σ y => by simp [funext_iff]
  have w592866 : ∀ (σ : ℂ ≃+* ℂ) (y z : w295602 D.n ℂ), σ ∘ y - σ ∘ z = σ ∘ (y - z) := fun σ y z => funext fun _ => (map_sub σ _ _).symm
  have w648733 : ∀ (σ : ℂ ≃+* ℂ) y, w792351 D.L y → w792351 D.L (σ ∘ y) := fun σ y a => ext_iff_mulVec.2 fun v => by
    rw [← w833695 σ v]
    simpa only [pow_three, ← mulVec_mulVec, ← w059037.eq_1, w582664] using congrArg (fun M => σ ∘ (M *ᵥ σ.symm ∘ v)) a
  have w006847 : ∀ (σ : ℂ ≃+* ℂ) d, w381933 D.L P.e P.f σ d ↔ p *ᵥ σ.symm ∘ d = 0 := fun σ d => by
    rw [← w846178, ← congrArg (w381933 D.L P.e P.f σ) (w833695 σ d)]; simp only [w381933, w582664, s0]
  obtain ⟨y, c, w382937⟩ := exists_maximalFor_of_wellFoundedGT (w773707 (w059037 D.L ℂ) x) (fun y => LinearMap.ker (ad D.L ℂ (y - x')).mulVecLin)
    ⟨x, .refl⟩
  refine sub_eq_zero.1 (w105234 P D.mem (x := y - x') fun σ i => ?_) ▸ c
  have k := w881288 (σ.symm ∘ ·) _ (w592866 _) (w582664 _) c
  have id : ∀ x, ∀ y ∈ LinearMap.ker p.mulVecLin, w059037 D.L ℂ x y ∈ LinearMap.ker p.mulVecLin := fun x y h =>
    (pr x y).symm.trans (by rw [show p *ᵥ y = 0 from h, w059037, mulVec_zero])
  have c' := w881288 (σ ∘ ·) _ (w592866 _) (w582664 _) (one _ _ (w648733 σ.symm _ (w403913 c a).1) (w648733 _ _ a') (Iff.trans ⟨w163596 id k,
    w163596 id (w066414 k)⟩ ((w006847 σ x).symm.trans ((s σ).trans (w006847 σ x')))))
  have e : ∀ v, ad D.L ℂ (σ ∘ (p *ᵥ σ.symm ∘ x' + (σ.symm ∘ y - p *ᵥ σ.symm ∘ y)) - x') *ᵥ σ ∘ v =
      σ ∘ (w059037 D.L ℂ (σ.symm ∘ (y - x')) v - p *ᵥ w059037 D.L ℂ (σ.symm ∘ (y - x')) v) := fun v => by
    rw [← pl, w059037, w059037, ← sub_mulVec, ← w550753, ← w059037.eq_1, ← w059037.eq_1, ← w582664, ← w592866 σ.symm, mulVec_sub]
    exact congrArg (w059037 D.L ℂ · _) (funext fun i => by simp; ring)
  refine w382937 (c.trans (w833695 σ y ▸ c' :)) (fun v h => ?_) ((e _).trans ((s0 _ _).2 ?_))
  · rw [← w833695 σ v]
    exact (e _).trans (by rw [w582664, show w059037 D.L ℂ _ v = 0 from h, (s0 _ _).2 rfl, mulVec_zero, sub_zero, s0])
  rw [← pr, p2 _ (LT.A.w706950 i), sub_self]

end w581521.w975152.K
