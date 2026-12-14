module

public import P.M00243

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace w357961

variable {N : Type} [w855532 N] {Q : w142571 N → Prop} {J f : w473935 N} {Δ : ℕ → w473935 N} {ρ κ ρ' κ' : Type}

structure w757818 (Q : w142571 N → Prop) where
  x : w142571 N
  mem : Q x
  β : ℝ

namespace w757818
instance : Preorder (w757818 Q) where
  le l l' := l.x = l'.x ∧ l.β ≤ l'.β
  le_refl _ := ⟨rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
def v156606 (ϑ : ℝ) (l : w757818 Q) : w757818 Q := ⟨l.x, l.mem, l.β + ϑ⟩
def v956908 (v : Matrix ρ κ ℤ) (l : κ → w757818 Q) : w911996 N ρ κ := ⟨v, fun i => (l i).x, fun i => (l i).β⟩

open Classical in
def v301926 (f : w473935 N) (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ → w757818 Q) : ℝ :=
  f ((v956908 v l).w247121 φ) + Fintype.card ρ * φ

variable [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
theorem v241270 [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → w757818 Q) :
    v301926 f φ v l = f ((v956908 v l).w247121 φ) + Fintype.card ρ * φ := by
  unfold v301926
  congr!

variable (hz : Q w142571.v665726) (h : v602443 Q f)
include hz
omit [Fintype ρ] [Fintype κ] in
theorem w787952 [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → w757818 Q) : ((v956908 v l).w247121 φ).v225906 Q :=
  w911996.w787952 hz (fun i => (l i).mem) φ
include h

theorem v410280 [DecidableEq ρ] (φ : ℝ) :
    f (w911996.v930599 (fun _ : ρ => w142571.v665726) fun _ => -φ) = -(Fintype.card ρ * φ) := by
  simp [h.diag _ _ fun _ => hz]

theorem w469113 (φ : ℝ) [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → w757818 Q) : v301926 f φ v l = 0 := by
  classical
  have hd : (w911996.v930599 (fun _ : ρ => w142571.v665726) fun _ => -φ).v225906 Q := w911996.w120854 (fun _ => hz) _
  rw [v241270, ← h.w989294 (w787952 hz φ v l) hd (.refl _)
    (Equiv.emptySum κ ρ).symm (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl, v410280 hz h, neg_add_cancel]

theorem w859505 {φ φ' : ℝ} (hφ : φ ≤ φ') [DecidableEq ρ] (v : Matrix ρ κ ℤ) (l : κ → w757818 Q) :
    v301926 f φ' (fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => v156606 (-φ) ⟨w142571.v665726, hz, 0⟩) =
      v301926 f φ v l + Fintype.card ρ * (φ' - φ) := by
  rw [v241270, v241270, le_antisymm
    (h.w387134 (w787952 hz φ v l) (w787952 hz φ' _ _) (.refl _) (Sum.elim id .inr) ?_ ?_ ?_)
    (h.w387134 (w787952 hz φ' _ _) (w787952 hz φ v l) (.refl _) .inl ?_ ?_ ?_)]
  · ring
  · rintro j ((i | i) | i) <;> rfl
  · rintro ((i | i) | i) <;> rfl
  · rintro ((i | i) | i) <;> simp [w911996.w247121, v956908, v156606, hφ]
  · rintro j (i | i) <;> rfl
  · rintro (i | i) <;> rfl
  · rintro (i | i) <;> simp [w911996.w247121, v956908, v156606]

theorem w243488 (φ ϑ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → w757818 Q) :
    v301926 f (φ - ϑ) v (fun i => v156606 ϑ (l i)) = v301926 f φ v l := by
  classical
  have e : (v956908 v fun i => v156606 ϑ (l i)).w247121 (φ - ϑ) =
      ((v956908 v l).w247121 φ).w232864 fun i => ((v956908 v l).w247121 φ).β i + ϑ := by
    simp only [w911996.w247121, w911996.w232864, v956908, v156606]
    congr 1
    funext i
    rcases i with i | i
    · rfl
    · simp [neg_add_eq_sub]
  rw [v241270, v241270, e, h.raise _ _ (w787952 hz φ v l)]
  ring

theorem w274863 [DecidableEq ρ] [DecidableEq ρ'] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → w757818 Q)
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → w757818 Q) :
    (((v956908 v l).w247121 φ).v108763 (fromCols w 0) ((v956908 v' l').w247121 φ)).v225906 Q ∧
    f ((v956908 (fromBlocks v w 0 v') (Sum.elim l l')).w247121 φ) =
      f (((v956908 v l).w247121 φ).v108763 (fromCols w 0) ((v956908 v' l').w247121 φ)) := by
  have hb : (((v956908 v l).w247121 φ).v108763 (fromCols w 0) ((v956908 v' l').w247121 φ)).v225906 Q :=
    (w787952 hz φ v l).v108763 (w787952 hz φ v' l').1 fun j =>
      ⟨.inr j, fun j' => by simp [w911996.w247121, one_apply], fun _ => rfl⟩
  refine ⟨hb, h.w989294 hb (w787952 hz φ _ _) (.refl _) (Equiv.sumSumSumComm _ _ _ _) ?_ ?_ ?_⟩
  · rintro (j | j) ((i | i) | (i | i)) <;> simp [w911996.w247121, w911996.v108763, v956908, one_apply]
  · rintro ((i | i) | (i | i)) <;> rfl
  · rintro ((i | i) | (i | i)) <;> rfl

theorem w622253 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → w757818 Q) (v' : Matrix ρ' κ' ℤ) (l' : κ' → w757818 Q) :
    v301926 f φ (fromBlocks v 0 0 v') (Sum.elim l l') = v301926 f φ v l + v301926 f φ v' l' := by
  classical
  have e := h.add _ _ (w787952 hz φ v l) (w787952 hz φ v' l')
  rw [v241270, v241270, v241270, (w274863 hz h φ v l 0 v' l').2, fromCols_zero, ← w911996.v078602, e]
  simp only [Fintype.card_sum, Nat.cast_add]
  ring

theorem w524226 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → w757818 Q) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
    (l' : κ' → w757818 Q) : v301926 f φ v l + v301926 f φ v' l' ≤ v301926 f φ (fromBlocks v w 0 v') (Sum.elim l l') := by
  classical
  obtain ⟨hb, e⟩ := w274863 hz h φ v l w v' l'
  have := h.w881442 _ _ _ (w787952 hz φ v l) (w787952 hz φ v' l') hb
  rw [h.add _ _ (w787952 hz φ v l) (w787952 hz φ v' l')] at this
  rw [v241270, v241270, v241270, e, Fintype.card_sum, Nat.cast_add]
  linarith

theorem w376597 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → w757818 Q) (q : Matrix κ κ' ℤ) (l' : κ' → w757818 Q)
    (hq : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) : v301926 f φ (v * q) l' ≤ v301926 f φ v l := by
  classical
  rw [v241270, v241270, add_le_add_iff_right]
  refine h.mono _ _ 1 1 (fromBlocks q 0 0 1) (w787952 hz φ v l) (w787952 hz φ _ l') (by simp) (by simp) ?_ ?_
  · simp [w911996.w247121, v956908, fromCols_mul_fromBlocks]
  · rintro (i | i) (i' | i') hi
    · exact ⟨(hq i i' hi).1.symm, (hq i i' hi).2⟩
    · exact (hi rfl).elim
    · exact (hi rfl).elim
    · exact ⟨rfl, le_rfl⟩

theorem w356993 (φ : ℝ) (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (l : κ → w757818 Q) :
    v301926 f φ (p * v) l ≤ v301926 f φ v l := by
  classical
  have hd : (w911996.v930599 (fun _ : ρ => w142571.v665726) fun _ => -φ).v225906 Q := w911996.w120854 (fun _ => hz) _
  have hd' : (w911996.v930599 (fun _ : ρ' => w142571.v665726) fun _ => -φ).v225906 Q := w911996.w120854 (fun _ => hz) _
  have hb := hd.v108763 (u := fromCols v 0) (w787952 hz φ (p * v) l).1 fun j =>
    ⟨.inr j, fun j' => by simp [w911996.w247121, one_apply], fun _ => rfl⟩
  have h₁ := h.w881442 _ _ _ hd (w787952 hz φ (p * v) l) hb
  have h₂ := h.mono _ _ (fromBlocks 1 0 p 1) (fromBlocks 1 0 (-p) 1)
    (fromBlocks (fromRows 0 1) (fromBlocks 1 0 0 0) (-p) (fromCols 0 1)) ((w787952 hz φ v l).v078602 hd') hb
    (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply])
    (by
      simp only [w911996.v108763, w911996.v078602, w911996.v930599, w911996.w247121, v956908, fromBlocks_multiply, mul_fromCols, Matrix.one_mul,
        Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, fromCols_mul_fromBlocks,
        fromCols_mul_fromRows]
      ext (j | j) (i | i | i) <;> simp)
    (by rintro ((i | i) | i) (i' | i' | i') <;>
      simp +contextual [w911996.v108763, w911996.v078602, w911996.v930599, w911996.w247121, v956908, one_apply])
  rw [h.add _ _ hd (w787952 hz φ _ l), v410280 hz h] at h₁
  rw [h.add _ _ (w787952 hz φ v l) hd', v410280 hz h] at h₂
  rw [v241270, v241270]
  linarith

theorem v322997 (φ : ℝ) (l : w757818 Q) :
    v301926 f φ (of fun _ _ : Unit => 1) (fun _ => l) = f (w911996.v908891 l.x w142571.v665726 (-φ - l.β)) - (-φ - l.β) := by
  rw [v241270, ← h.w989294 (w787952 hz φ _ fun _ => l) (w911996.w372783 l.mem hz l.β (-φ)) (.refl _)
    Equiv.boolEquivPUnitSumPUnit, h.w893381 l.mem hz]
  · simp; ring
  · rintro _ (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
  · rintro (_ | _) <;> rfl
end w757818

theorem v602443.w848903 (h : v602443 Q f) {x x' : w142571 N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : ϑ ≤ f (w911996.v908891 x x' ϑ) := by
  have e := h.diag (fun _ : Unit => x') (fun _ => ϑ) fun _ => hx'
  rw [Fintype.sum_unique] at e
  exact e.ge.trans (h.w387134 (w911996.w372783 hx hx' 0 ϑ) (w911996.w120854 (fun _ => hx') _) (.refl _)
    (fun _ => true) (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl)

variable [DecidableEq N]
theorem v354363.w661447 (hQ : w518198 Q) (h : w887255 Q J Δ) (hf : v354363 Q J f) (l : w757818 Q) :
    Tendsto (fun φ => w757818.v301926 f φ (fun _ _ : Unit => 1) fun _ => l) atBot (𝓝 0) := by
  refine Tendsto.congr (fun φ => (w757818.v322997 hQ.zero hf.w727006 φ l).symm) ?_
  refine squeeze_zero (fun φ => sub_nonneg.2 (hf.w727006.w848903 l.mem hQ.zero _))
    (fun φ => (hf.w762187 hQ h l.mem _).1) ((w427835 _).comp ?_)
  exact tendsto_atTop_add_const_right _ _ tendsto_neg_atBot_atTop

def v354363.w412887 (hQ : w518198 Q) (h : w887255 Q J Δ) (hf : v354363 Q J f) : w791443 (w757818 Q) where
  o := ⟨w142571.v665726, hQ.zero, 0⟩
  sh := w757818.v156606
  w005267 _ _ _ h := ⟨h.1, add_le_add_left h.2 _⟩
  w806064 _ _ _ := ⟨⟨rfl, (add_assoc _ _ _).le⟩, rfl, (add_assoc _ _ _).ge⟩
  w842307 _ := ⟨rfl, (add_zero _).le⟩
  w836975 _ h _ := ⟨rfl, le_add_of_nonneg_right h⟩
  r := w757818.v301926 f
  w469113 φ := w757818.w469113 hQ.zero hf.w727006 φ
  w859505 _ _ hφ := w757818.w859505 hQ.zero hf.w727006 hφ
  w243488 φ ϑ := w757818.w243488 hQ.zero hf.w727006 φ ϑ
  w622253 φ := w757818.w622253 hQ.zero hf.w727006 φ
  w376597 φ := w757818.w376597 hQ.zero hf.w727006 φ
  w356993 φ := w757818.w356993 hQ.zero hf.w727006 φ
  w524226 φ := w757818.w524226 hQ.zero hf.w727006 φ
  w661447 := hf.w661447 hQ h

end w357961
