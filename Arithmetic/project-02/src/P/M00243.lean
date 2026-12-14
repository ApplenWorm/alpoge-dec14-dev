module

public import P.M21843
public import P.M52437

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace w357961

variable {N : Type} [w855532 N] {Q : w142571 N → Prop} {J f : w473935 N} {Δ : ℕ → w473935 N}
  {ρ κ ρ' κ' : Type}

namespace w911996
def w247121 [DecidableEq ρ] (s : w911996 N ρ κ) (φ : ℝ) : w911996 N ρ (κ ⊕ ρ) :=
  ⟨fromCols s.v 1, Sum.elim s.x fun _ => w142571.v665726, Sum.elim s.β fun _ => -φ⟩
def v224196 (x : w142571 N) (β : ℝ) (x' : w142571 N) (β' : ℝ) : w911996 N Unit Bool :=
  ⟨of fun _ _ => 1, fun b => if b then x' else x, fun b => if b then β' else β⟩

theorem w787952 [DecidableEq ρ] {s : w911996 N ρ κ} (hz : Q w142571.v665726) (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    (s.w247121 φ).v225906 Q :=
  ⟨by rintro (i | j); exacts [hx i, hz], fun j => ⟨.inr j, fun j' => by simp [w247121, one_apply]⟩⟩
theorem w372783 {x x' : w142571 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) : (v224196 x β x' β').v225906 Q :=
  ⟨by rintro (_ | _); exacts [hx, hx'], fun _ => ⟨false, fun _ => rfl⟩⟩
theorem w120854 [DecidableEq ρ] {x : ρ → w142571 N} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (v930599 x β).v225906 Q :=
  ⟨hx, fun j => ⟨j, fun j' => by simp [v930599, one_apply]⟩⟩
theorem v225906.v078602 [DecidableEq ρ] [DecidableEq ρ'] {s : w911996 N ρ κ} {s' : w911996 N ρ' κ'} (h : s.v225906 Q)
    (h' : s'.v225906 Q) : (s.v078602 s').v225906 Q := by
  refine ⟨by rintro (i | i); exacts [h.1 i, h'.1 i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [w911996.v078602, v108763, hi]⟩
  · obtain ⟨i, hi⟩ := h'.2 j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [w911996.v078602, v108763, hi]⟩
theorem v225906.v108763 [DecidableEq ρ] [DecidableEq ρ'] {s : w911996 N ρ κ} {s' : w911996 N ρ' κ'} (h : s.v225906 Q)
    (h' : ∀ i, Q (s'.x i)) {u : Matrix ρ κ' ℤ}
    (hu : ∀ j, ∃ i, (∀ j', s'.v j' i = if j' = j then 1 else 0) ∧ ∀ k, u k i = 0) : (s.v108763 u s').v225906 Q := by
  refine ⟨by rintro (i | i); exacts [h.1 i, h' i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [w911996.v108763, hi]⟩
  · obtain ⟨i, hi, hi'⟩ := hu j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [w911996.v108763, hi, hi']⟩
end w911996

namespace v602443
variable (h : v602443 Q f) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include h

theorem w387134 {s : w911996 N ρ κ} {s' : w911996 N ρ' κ'} (hs : s.v225906 Q) (hs' : s'.v225906 Q) (e : ρ' ≃ ρ)
    (c : κ' → κ) (w573381 : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i ≤ s.β (c i)) : f s' ≤ f s := by
  refine h.mono s s' (w996693 ℤ e) (w996693 ℤ e.symm) (w996693 ℤ c)ᵀ hs hs' ?_ ?_ ?_ fun i i' hq => ?_
  · rw [w970506, e.symm_comp_self, w382120]
  · rw [w970506, e.self_comp_symm, w382120]
  · classical
    ext j i
    simp [mul_apply, w996693, w573381]
  · obtain rfl : i = c i' := by simpa [w996693] using hq
    exact ⟨(hx i').symm, hβ i'⟩

theorem w989294 {s : w911996 N ρ κ} {s' : w911996 N ρ' κ'} (hs : s.v225906 Q) (hs' : s'.v225906 Q) (e : ρ' ≃ ρ)
    (c : κ' ≃ κ) (w573381 : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i = s.β (c i)) : f s' = f s :=
  le_antisymm (h.w387134 hs hs' e c w573381 hx fun i => (hβ i).le)
    (h.w387134 hs' hs e.symm c.symm (by simp [w573381]) (by simp [hx]) (by simp [hβ]))

theorem w893381 {x x' : w142571 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (w911996.v224196 x β x' β') = f (w911996.v908891 x x' (β' - β)) + β := by
  have e := h.raise (w911996.v224196 x 0 x' (β' - β)) β (w911996.w372783 hx hx' _ _)
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at e
  refine Eq.trans ?_ e
  simp only [w911996.v224196, w911996.w232864]
  congr 2
  funext b
  cases b <;> simp

theorem w292087 {x x' : w142571 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (w911996.v224196 x β x' β') = f (w911996.v224196 x' β' x β) :=
  h.w989294 (w911996.w372783 hx' hx _ _) (w911996.w372783 hx hx' _ _) (.refl _) Equiv.boolNot (fun _ _ => rfl)
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)

theorem w780091 {x : w142571 N} (hx : Q x) (β : ℝ) : f (w911996.v224196 x β x β) = β := by
  have e := h.diag (fun _ : Unit => x) (fun _ => β) fun _ => hx
  rw [Fintype.sum_unique] at e
  have hd := w911996.w120854 (fun _ : Unit => hx) fun _ => β
  have ht := w911996.w372783 hx hx β β
  refine le_antisymm ?_ ?_
  · exact (h.w387134 hd ht (.refl _) (fun _ => ()) (fun _ _ => rfl) (by rintro (_ | _) <;> rfl)
      (by rintro (_ | _) <;> rfl)).trans e.le
  · exact e.ge.trans (h.w387134 ht hd (.refl _) (fun _ => false) (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl)

theorem w457246 {s : w911996 N ρ κ} (hs : s.v225906 Q) [DecidableEq κ] (i : κ) {x' : w142571 N} (hx' : Q x') (β' : ℝ) :
    f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ + s.β i ≤
      f s + f (w911996.v224196 (s.x i) (s.β i) x' β') := by
  let a : w911996 N ρ (κ ⊕ Unit) :=
    ⟨fromCols s.v (replicateCol Unit fun j => s.v j i), Sum.elim s.x fun _ => x', Sum.elim s.β fun _ => β'⟩
  have hax : ∀ k, Q (a.x k) := by rintro (k | k); exacts [hs.1 k, hx']
  have ha : a.v225906 Q := ⟨hax, fun j => (hs.2 j).elim fun k hk => ⟨.inl k, hk⟩⟩
  let d : w911996 N Unit Unit := w911996.v930599 (fun _ => s.x i) fun _ => s.β i
  have hd : d.v225906 Q := w911996.w120854 (fun _ => hs.1 i) _
  have ht := w911996.w372783 (hs.1 i) hx' (s.β i) β'
  have hb : (d.v108763 (fromCols 0 1) a).v225906 Q :=
    hd.v108763 hax fun j => (hs.2 j).elim fun k hk => ⟨.inl k, hk, fun _ => rfl⟩
  have h₁ : f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ ≤ f a := by
    refine h.w387134 ha ⟨fun k => ?_, hs.2⟩ (.refl _) (fun k => if k = i then .inr () else .inl k) ?_ ?_ ?_
    · rcases eq_or_ne k i with rfl | hk
      · simpa using hx'
      · simpa [hk] using hs.1 k
    all_goals intros; split_ifs with hk <;> simp [a, hk]
  have h₂ := h.w881442 d (fromCols 0 1) a hd ha hb
  have h₃ : f (d.v108763 (fromCols 0 1) a) ≤ f ((w911996.v224196 (s.x i) (s.β i) x' β').v078602 s) := by
    refine h.mono _ _ (fromBlocks 1 0 (replicateCol Unit fun j => s.v j i) 1)
      (fromBlocks 1 0 (-replicateCol Unit fun j => s.v j i) 1)
      (fromBlocks (of fun b _ => if b then 0 else 1) (fromCols 0 (of fun b _ => if b then 1 else 0))
        (of fun k _ => if k = i then -1 else 0) (fromCols 1 0)) (ht.v078602 hs) hb ?_ ?_ ?_ ?_
    · simp [fromBlocks_multiply]
    · simp [fromBlocks_multiply]
    · ext (j | j) (k | k | k) <;>
        simp [w911996.v108763, w911996.v078602, w911996.v224196, d, a, w911996.v930599, mul_apply, one_apply]
    · rintro ((_ | _) | k) (k' | k' | k') <;>
        simp +contextual [w911996.v108763, w911996.v078602, w911996.v224196, d, a, w911996.v930599, one_apply]
  rw [h.add _ _ hd ha, h.diag _ _ fun _ => hs.1 i, Fintype.sum_unique] at h₂
  rw [h.add _ _ ht hs] at h₃
  linarith

theorem w678351 {s : w911996 N ρ κ} (hs : s.v225906 Q) {x' : κ → w142571 N} (hx' : ∀ i, Q (x' i)) (β' : κ → ℝ) :
    f ⟨s.v, x', β'⟩ ≤ f s + ∑ i, (f (w911996.v224196 (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := by
  classical
  have key : ∀ A : Finset κ, f ⟨s.v, A.piecewise x' s.x, A.piecewise β' s.β⟩ ≤
      f s + ∑ i ∈ A, (f (w911996.v224196 (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := fun A => by
    induction A using Finset.induction_on with
    | empty => simp
    | insert i A hi ih =>
      have hA : (⟨s.v, A.piecewise x' s.x, A.piecewise β' s.β⟩ : w911996 N ρ κ).v225906 Q :=
        ⟨fun k => by by_cases hk : k ∈ A <;> simp [hk, hx', hs.1], hs.2⟩
      have := h.w457246 hA i (hx' i) (β' i)
      simp only [Finset.piecewise_eq_of_notMem _ _ _ hi] at this
      rw [Finset.piecewise_insert, Finset.piecewise_insert, Finset.sum_insert hi]
      linarith
  simpa using key Finset.univ

theorem w460724 {s : w911996 N ρ κ} (hz : Q w142571.v665726) (hs : s.v225906 Q) (φ : ℝ) : f s ≤ f (s.w247121 φ) :=
  h.w387134 (w911996.w787952 hz hs.1 φ) hs (.refl _) .inl (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl
end v602443

section Model
variable [DecidableEq N] (hQ : w518198 Q)
include hQ

theorem w518198.w762187 (hp : ∀ I x x' ϑ, Q x → Q x' → w142571.w882850 I x x' →
      f (w911996.v908891 x x' ϑ) ≤ ϑ + w480239 (w142571.w368385 I x x') ϑ) {x : w142571 N} (hx : Q x) (ϑ : ℝ) :
    f (w911996.v908891 x w142571.v665726 ϑ) - ϑ ≤ w480239 x.norm ϑ ∧
      f (w911996.v908891 w142571.v665726 x ϑ) - ϑ ≤ w480239 x.norm ϑ := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have e : w142571.w368385 I w142571.v665726 x = w142571.w368385 I x w142571.v665726 := by simp only [w142571.w368385, sub_sq_comm]
  have h₁ := hp I x _ ϑ hx hQ.zero hI.w742381
  have h₂ := hp I _ x ϑ hQ.zero hx hI.w742381.symm
  rw [e] at h₂
  rw [hI.w262073] at h₁ h₂
  constructor <;> linarith

variable (h : w887255 Q J Δ) (hf : v354363 Q J f)
include h hf
omit hQ in
theorem v354363.w164370 (I : Finset N) (x x' : w142571 N) (ϑ : ℝ) (hx : Q x) (hx' : Q x') (hc : w142571.w882850 I x x') :
    f (w911996.v908891 x x' ϑ) ≤ ϑ + w480239 (w142571.w368385 I x x') ϑ :=
  (hf.le _ (w911996.w372783 hx hx' 0 ϑ)).trans (h.pair I x x' ϑ hx hx' hc).le

theorem v354363.w762187 {x : w142571 N} (hx : Q x) (ϑ : ℝ) :
    f (w911996.v908891 x w142571.v665726 ϑ) - ϑ ≤ w480239 x.norm ϑ ∧
      f (w911996.v908891 w142571.v665726 x ϑ) - ϑ ≤ w480239 x.norm ϑ := hQ.w762187 (hf.w164370 h) hx ϑ

theorem v354363.w223312 [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : w911996 N ρ κ} (hs : s.v225906 Q) :
    Tendsto (fun φ => f (s.w247121 φ)) atTop (𝓝 (f s)) := by
  choose c hc using hs.2
  have hs' : s.v225906 Q := ⟨hs.1, fun j => ⟨c j, hc j⟩⟩
  let d : w911996 N ρ (κ ⊕ ρ) := ⟨fromCols s.v 1, Sum.elim s.x (s.x ∘ c), Sum.elim s.β (s.β ∘ c)⟩
  have hd : d.v225906 Q :=
    ⟨by rintro (i | j); exacts [hs.1 i, hs.1 _], fun j => ⟨.inl (c j), hc j⟩⟩
  have h₁ : f d ≤ f s := hf.w727006.w387134 hs' hd (.refl _) (Sum.elim id c)
    (by rintro j (i | i) <;> simp [d, hc, one_apply]) (by rintro (i | i) <;> rfl) (by rintro (i | i) <;> rfl)
  have h₂ : ∀ φ, f (s.w247121 φ) ≤ f s + ∑ j, w480239 (s.x (c j)).norm (s.β (c j) + φ) := fun φ => by
    refine (hf.w727006.w678351 hd (w911996.w787952 hQ.zero hs.1 φ).1 (s.w247121 φ).β).trans (add_le_add h₁ ?_)
    rw [Fintype.sum_sum_type]
    simp only [d, w911996.w247121, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, hf.w727006.w780091 (hs.1 _), sub_self,
      Finset.sum_const_zero, zero_add]
    refine Finset.sum_le_sum fun j _ => ?_
    have := (hf.w762187 hQ h (hs.1 (c j)) (s.β (c j) + φ)).2
    rw [hf.w727006.w292087 (hs.1 _) hQ.zero, hf.w727006.w893381 hQ.zero (hs.1 _), sub_neg_eq_add]
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (hf.w727006.w460724 hQ.zero hs') h₂
  simpa using (tendsto_finsetSum _ fun j _ => (w427835 (s.x (c j)).norm).comp
    (tendsto_atTop_add_const_left atTop (s.β (c j)) tendsto_id)).const_add (f s)
end Model

end w357961
