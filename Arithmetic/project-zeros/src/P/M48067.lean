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
  unfold v301926; congr!

variable (hz : Q w142571.v665726) (h : v602443 Q f)
include hz
omit [Fintype ρ] [Fintype κ] in
theorem w787952 [DecidableEq ρ] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → w757818 Q) : ((v956908 v l).w247121 φ).v225906 Q :=
  w911996.w787952 hz (fun i => (l i).mem) φ
include h

theorem v410280 [DecidableEq ρ] (φ : ℝ) :
    f (w911996.v930599 (fun _ : ρ => w142571.v665726) fun _ => -φ) = -(Fintype.card ρ * φ) := by
  rw [h.diag _ _ fun _ => hz]; simp

theorem w469113 (φ : ℝ) [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ → w757818 Q) : v301926 f φ v l = 0 := by
  classical
  rw [v241270, ← h.w989294 (w787952 hz φ v l) (w911996.w120854 (fun _ => hz) fun _ : ρ => -φ)
    (Equiv.refl ρ) (Equiv.emptySum κ ρ).symm (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl),
    v410280 hz h]
  ring

theorem w859505 {φ φ' : ℝ} (hφ : φ ≤ φ') [DecidableEq ρ] (v : Matrix ρ κ ℤ) (l : κ → w757818 Q) :
    v301926 f φ' (fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ => v156606 (-φ) ⟨w142571.v665726, hz, 0⟩) =
      v301926 f φ v l + Fintype.card ρ * (φ' - φ) := by
  have hs := w787952 hz φ v l
  have hs' := w787952 hz φ' (fromCols v (1 : Matrix ρ ρ ℤ))
    (Sum.elim l fun _ => v156606 (-φ) ⟨w142571.v665726, hz, 0⟩)
  have h₁ := h.w387134 hs' hs (Equiv.refl ρ) Sum.inl (fun _ i => by rcases i with i | i <;> rfl)
    (fun i => by rcases i with i | i <;> rfl)
    (fun i => by rcases i with i | i <;> simp [w911996.w247121, v956908, v156606])
  have h₂ := h.w387134 hs hs' (Equiv.refl ρ) (Sum.elim id Sum.inr)
    (fun _ i => by rcases i with (i | i) | i <;> rfl)
    (fun i => by rcases i with (i | i) | i <;> rfl)
    (fun i => by rcases i with (i | i) | i <;> simp [w911996.w247121, v956908, v156606, hφ])
  rw [v241270, v241270, le_antisymm h₂ h₁]; ring

theorem w243488 (φ ϑ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → w757818 Q) :
    v301926 f (φ - ϑ) v (fun i => v156606 ϑ (l i)) = v301926 f φ v l := by
  classical
  have e : (v956908 v fun i => v156606 ϑ (l i)).w247121 (φ - ϑ) =
      ((v956908 v l).w247121 φ).w232864 fun i => ((v956908 v l).w247121 φ).β i + ϑ := by
    simp only [w911996.w247121, v956908, v156606, w911996.w232864, w911996.mk.injEq, true_and]
    funext i
    rcases i with i | i <;> simp
    ring
  rw [v241270, v241270, e, h.raise _ ϑ (w787952 hz φ v l)]; ring

theorem w274863 [DecidableEq ρ] [DecidableEq ρ'] (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → w757818 Q)
    (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → w757818 Q) :
    (((v956908 v l).w247121 φ).v108763 (fromCols w 0) ((v956908 v' l').w247121 φ)).v225906 Q ∧
    f ((v956908 (fromBlocks v w 0 v') (Sum.elim l l')).w247121 φ) =
      f (((v956908 v l).w247121 φ).v108763 (fromCols w 0) ((v956908 v' l').w247121 φ)) := by
  have hb : (((v956908 v l).w247121 φ).v108763 (fromCols w 0) ((v956908 v' l').w247121 φ)).v225906 Q :=
    (w787952 hz φ v l).v108763 (w787952 hz φ v' l').1
      fun j => ⟨Sum.inr j, fun j' => by simp [w911996.w247121, one_apply], fun k => by simp⟩
  refine ⟨hb, h.w989294 hb (w787952 hz φ _ _) (Equiv.refl _)
    (Equiv.sumSumSumComm κ κ' ρ ρ') ?_ ?_ ?_⟩
  · rintro (j | j) ((i | i) | i | i) <;> simp [w911996.w247121, w911996.v108763, v956908, one_apply]
  · rintro ((i | i) | i | i) <;> rfl
  · rintro ((i | i) | i | i) <;> rfl

theorem w622253 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → w757818 Q) (v' : Matrix ρ' κ' ℤ) (l' : κ' → w757818 Q) :
    v301926 f φ (fromBlocks v 0 0 v') (Sum.elim l l') = v301926 f φ v l + v301926 f φ v' l' := by
  classical
  have ha := h.add _ _ (w787952 hz φ v l) (w787952 hz φ v' l')
  rw [w911996.v078602, ← fromCols_zero] at ha
  rw [v241270, v241270, v241270, (w274863 hz h φ v l 0 v' l').2, ha, Fintype.card_sum]
  push_cast
  ring

theorem w524226 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → w757818 Q) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ)
    (l' : κ' → w757818 Q) : v301926 f φ v l + v301926 f φ v' l' ≤ v301926 f φ (fromBlocks v w 0 v') (Sum.elim l l') := by
  classical
  obtain ⟨hb, hw⟩ := w274863 hz h φ v l w v' l'
  have ht := (h.add _ _ (w787952 hz φ v l) (w787952 hz φ v' l')).symm.trans_le
    (h.w881442 _ (fromCols w 0) _ (w787952 hz φ v l) (w787952 hz φ v' l') hb)
  rw [v241270, v241270, v241270, hw, Fintype.card_sum]
  push_cast
  linarith

theorem w376597 (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → w757818 Q) (q : Matrix κ κ' ℤ) (l' : κ' → w757818 Q)
    (hq : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) : v301926 f φ (v * q) l' ≤ v301926 f φ v l := by
  classical
  have := h.mono ((v956908 v l).w247121 φ) ((v956908 (v * q) l').w247121 φ) 1 1 (fromBlocks q 0 0 1)
    (w787952 hz φ v l) (w787952 hz φ _ _) (one_mul 1) (one_mul 1)
    (by simp [w911996.w247121, v956908, fromCols_mul_fromBlocks]) ?_
  · rw [v241270, v241270]; linarith
  rintro (i | i) (i' | i') w713276
  · obtain ⟨hx, hβ⟩ := hq i i' w713276; exact ⟨hx.symm, hβ⟩
  · exact (w713276 rfl).elim
  · exact (w713276 rfl).elim
  · exact ⟨rfl, le_rfl⟩

theorem w356993 (φ : ℝ) (p : Matrix ρ' ρ ℤ) (v : Matrix ρ κ ℤ) (l : κ → w757818 Q) :
    v301926 f φ (p * v) l ≤ v301926 f φ v l := by
  classical
  have hd := w911996.w120854 (Q := Q) (fun _ : ρ' => hz) fun _ => -φ
  have hd₀ := w911996.w120854 (Q := Q) (fun _ : ρ => hz) fun _ => -φ
  have hs := w787952 hz φ v l
  have hs' := w787952 hz φ (p * v) l
  have hb : ((w911996.v930599 (fun _ : ρ => w142571.v665726) fun _ => -φ).v108763 (fromCols v 0)
      ((v956908 (p * v) l).w247121 φ)).v225906 Q :=
    hd₀.v108763 hs'.1 fun j => ⟨Sum.inr j, fun j' => by simp [w911996.w247121, one_apply], fun k => by simp⟩
  have h₁ := h.mono _ _ (fromBlocks 1 0 p 1) (fromBlocks 1 0 (-p) 1)
    (fromBlocks (fromRows 0 1) (fromRows (fromCols 1 0) 0) (-p) (fromCols 0 1)) (hs.v078602 hd) hb
    (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply]) ?_ ?_
  · have h₂ := h.w881442 _ (fromCols v 0) _ hd₀ hs' hb
    rw [w911996.v078602] at h₁ h₂
    rw [← w911996.v078602, h.add _ _ hs hd, v410280 hz h] at h₁
    rw [← w911996.v078602, h.add _ _ hd₀ hs', v410280 hz h] at h₂
    rw [v241270, v241270]; linarith
  · simp only [w911996.v078602, w911996.v108763, w911996.w247121, w911996.v930599, v956908, fromBlocks_multiply]
    ext (j | j) (j' | j' | j') <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, one_apply]
  · rintro ((k | j) | k) (j' | k' | k') w713276
    all_goals first | exact ⟨rfl, le_rfl⟩ | exact (w713276 rfl).elim | skip
    rcases eq_or_ne k k' with rfl | hk
    · exact ⟨rfl, le_rfl⟩
    · simp [one_apply_ne hk] at w713276

theorem v322997 (φ : ℝ) (l : w757818 Q) :
    v301926 f φ (of fun _ _ : Unit => 1) (fun _ => l) = f (w911996.v908891 l.x w142571.v665726 (-φ - l.β)) - (-φ - l.β) := by
  have e := h.w989294 (w911996.w372783 l.mem hz l.β (-φ))
    (w787952 hz φ (of fun _ _ : Unit => 1) fun _ => l) (Equiv.refl Unit)
    Equiv.boolEquivPUnitSumPUnit.symm (fun _ i => by rcases i with ⟨⟩ | ⟨⟩ <;> rfl)
    (fun i => by rcases i with ⟨⟩ | ⟨⟩ <;> rfl) (fun i => by rcases i with ⟨⟩ | ⟨⟩ <;> rfl)
  rw [v241270, e, h.w893381 l.mem hz]
  simp
  ring
end w757818

theorem v602443.w848903 (h : v602443 Q f) {x x' : w142571 N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : ϑ ≤ f (w911996.v908891 x x' ϑ) := by
  have hp : (w911996.v908891 x x' ϑ).v225906 Q :=
    ⟨fun b => by cases b <;> simpa [w911996.v908891], fun _ => ⟨true, fun _ => by simp [w911996.v908891]⟩⟩
  have := h.w387134 hp (w911996.w120854 (fun _ : Unit => hx') fun _ => ϑ) (Equiv.refl Unit)
    (fun _ => true)
    (fun _ _ => by simp [w911996.v908891, w911996.v930599]) (fun _ => by simp [w911996.v908891, w911996.v930599])
    (fun _ => by simp [w911996.v908891, w911996.v930599])
  simpa [h.diag _ _ fun _ => hx'] using this

variable [DecidableEq N]
theorem v354363.w661447 (hQ : w518198 Q) (h : w887255 Q J Δ) (hf : v354363 Q J f) (l : w757818 Q) :
    Tendsto (fun φ => w757818.v301926 f φ (fun _ _ : Unit => 1) fun _ => l) atBot (𝓝 0) := by
  have hg : Tendsto (fun φ : ℝ => -φ - l.β) atBot atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-l.β) tendsto_neg_atBot_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((w427835 l.x.norm).comp hg) (fun φ => ?_) (fun φ => ?_) <;>
    simp only [Function.comp_apply]
  · exact (sub_nonneg.2 (hf.w727006.w848903 l.mem hQ.zero _)).trans_eq
      (w757818.v322997 hQ.zero hf.w727006 φ l).symm
  · exact (w757818.v322997 hQ.zero hf.w727006 φ l).trans_le (v354363.w762187 hQ h hf l.mem _).1

def v354363.w412887 (hQ : w518198 Q) (h : w887255 Q J Δ) (hf : v354363 Q J f) : w791443 (w757818 Q) where
  o := ⟨w142571.v665726, hQ.zero, 0⟩
  sh := w757818.v156606
  w005267 _ _ _ h := by
    obtain ⟨h₁, h₂⟩ := h
    exact And.intro h₁ (by simp only [w757818.v156606]; linarith)
  w806064 _ _ _ := ⟨And.intro rfl (add_assoc _ _ _).le, And.intro rfl (add_assoc _ _ _).ge⟩
  w842307 _ := And.intro rfl (add_zero _).le
  w836975 _ h _ := And.intro rfl (le_add_of_nonneg_right h)
  r := w757818.v301926 f
  w469113 φ := w757818.w469113 hQ.zero hf.w727006 φ
  w859505 _ _ hφ := w757818.w859505 hQ.zero hf.w727006 hφ
  w243488 φ ϑ := w757818.w243488 hQ.zero hf.w727006 φ ϑ
  w622253 φ := w757818.w622253 hQ.zero hf.w727006 φ
  w376597 φ := w757818.w376597 hQ.zero hf.w727006 φ
  w356993 φ := w757818.w356993 hQ.zero hf.w727006 φ
  w524226 φ := w757818.w524226 hQ.zero hf.w727006 φ
  w661447 := v354363.w661447 hQ h hf

end w357961
