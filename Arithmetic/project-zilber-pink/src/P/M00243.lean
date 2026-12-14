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

private def w212365 (s : w911996 N ρ κ) (i : κ) (x' : w142571 N) (β' : ℝ) : w911996 N ρ (κ ⊕ Unit) :=
  ⟨fromCols s.v (of fun j _ => s.v j i), Sum.elim s.x fun _ => x', Sum.elim s.β fun _ => β'⟩

theorem w787952 [DecidableEq ρ] {s : w911996 N ρ κ} (hz : Q w142571.v665726) (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    (s.w247121 φ).v225906 Q :=
  ⟨fun i => Sum.rec hx (fun _ => hz) i, fun j => ⟨.inr j, fun j' => by simp [w247121, Matrix.one_apply]⟩⟩
theorem w372783 {x x' : w142571 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) : (v224196 x β x' β').v225906 Q :=
  ⟨fun b => by cases b <;> simp [v224196, hx, hx'], fun _ => ⟨false, fun _ => by simp [v224196]⟩⟩
private theorem w962907 {x x' : w142571 N} (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (v908891 x x' ϑ).v225906 Q :=
  ⟨fun b => by cases b <;> simp [v908891, hx, hx'], fun _ => ⟨false, fun _ => by simp [v908891]⟩⟩
theorem w120854 [DecidableEq ρ] {x : ρ → w142571 N} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (v930599 x β).v225906 Q :=
  ⟨hx, fun j => ⟨j, fun j' => by simp [v930599, Matrix.one_apply]⟩⟩
theorem v225906.v108763 [DecidableEq ρ] [DecidableEq ρ'] {s : w911996 N ρ κ} {s' : w911996 N ρ' κ'} (h : s.v225906 Q)
    (h' : ∀ i, Q (s'.x i)) {u : Matrix ρ κ' ℤ}
    (hu : ∀ j, ∃ i, (∀ j', s'.v j' i = if j' = j then 1 else 0) ∧ ∀ k, u k i = 0) : (s.v108763 u s').v225906 Q := by
  refine ⟨fun i => ?_, fun j => ?_⟩
  · exact Sum.rec h.1 h' i
  · rcases j with j | j
    · obtain ⟨i, hi⟩ := h.2 j
      exact ⟨.inl i, fun j' => by rcases j' with j' | j' <;> simp [w911996.v108763, hi]⟩
    · obtain ⟨i, hi, hu0⟩ := hu j
      exact ⟨.inr i, fun j' => by rcases j' with j' | j' <;> simp [w911996.v108763, hi, hu0]⟩
theorem v225906.v078602 [DecidableEq ρ] [DecidableEq ρ'] {s : w911996 N ρ κ} {s' : w911996 N ρ' κ'} (h : s.v225906 Q)
    (h' : s'.v225906 Q) : (s.v078602 s').v225906 Q :=
  h.v108763 h'.1 fun j => let ⟨i, hi⟩ := h'.2 j; ⟨i, hi, fun _ => rfl⟩
end w911996

namespace v602443
variable (h : v602443 Q f) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include h

theorem w387134 {s : w911996 N ρ κ} {s' : w911996 N ρ' κ'} (hs : s.v225906 Q) (hs' : s'.v225906 Q) (e : ρ' ≃ ρ)
    (c : κ' → κ) (w573381 : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i ≤ s.β (c i)) : f s' ≤ f s := by
  classical
  refine h.mono s s' ((1 : Matrix ρ ρ ℤ).submatrix e (Equiv.refl ρ))
    ((1 : Matrix ρ ρ ℤ).submatrix (Equiv.refl ρ) e) (of fun k i => if c i = k then 1 else 0) hs hs'
        ?_ ?_ ?_ ?_
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv, Matrix.mul_one]; exact Matrix.submatrix_one_equiv _
  · ext j i; simp [Matrix.mul_apply, Matrix.one_apply, w573381]
  · intro k i hq
    obtain rfl : c i = k := by by_contra w713276; simp [w713276] at hq
    exact ⟨(hx i).symm, hβ i⟩

theorem w989294 {s : w911996 N ρ κ} {s' : w911996 N ρ' κ'} (hs : s.v225906 Q) (hs' : s'.v225906 Q) (e : ρ' ≃ ρ)
    (c : κ' ≃ κ) (w573381 : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i = s.β (c i)) : f s' = f s :=
  le_antisymm (h.w387134 hs hs' e c w573381 hx fun i => (hβ i).le)
    (h.w387134 hs' hs e.symm c.symm (fun j i => by simpa using (w573381 (e.symm j) (c.symm i)).symm)
      (fun i => by simpa using (hx (c.symm i)).symm) fun i => by simpa using (hβ (c.symm i)).ge)

theorem w893381 {x x' : w142571 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (w911996.v224196 x β x' β') = f (w911996.v908891 x x' (β' - β)) + β := by
  have e : w911996.v224196 x β x' β' = (w911996.v908891 x x' (β' - β)).w232864 fun i => (w911996.v908891 x x' (β' - β)).β i
      + β := by
    simp only [w911996.v224196, w911996.v908891, w911996.w232864]
    congr 1
    funext b
    cases b <;> simp
  rw [e, h.raise _ β (w911996.w962907 hx hx' _)]
  simp

theorem w292087 {x x' : w142571 N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (w911996.v224196 x β x' β') = f (w911996.v224196 x' β' x β) :=
  h.w989294 (w911996.w372783 hx' hx β' β) (w911996.w372783 hx hx' β β') (Equiv.refl Unit)
    (Function.Involutive.toPerm _ Bool.not_not) (fun _ _ => rfl) (fun b => by cases b <;> rfl)
    fun b => by cases b <;> rfl

theorem w780091 {x : w142571 N} (hx : Q x) (β : ℝ) : f (w911996.v224196 x β x β) = β := by
  have hd : (w911996.v930599 (fun _ : Unit => x) fun _ => β).v225906 Q := w911996.w120854 (fun _ => hx) _
  have ht := w911996.w372783 hx hx β β
  have w672845 : f (w911996.v930599 (fun _ : Unit => x) fun _ => β) = β := by rw [h.diag _ _ fun _ => hx]; simp
  refine (le_antisymm ?_ ?_).trans w672845
  · exact h.w387134 hd ht (Equiv.refl Unit) (fun _ => ()) (fun _ _ => by simp [w911996.v224196, w911996.v930599])
      (fun _ => by simp [w911996.v224196, w911996.v930599]) fun _ => by simp [w911996.v224196, w911996.v930599]
  · exact h.w387134 ht hd (Equiv.refl Unit) (fun _ => false) (fun _ _ => by simp [w911996.v224196, w911996.v930599])
      (fun _ => by simp [w911996.v224196, w911996.v930599]) fun _ => by simp [w911996.v224196, w911996.v930599]

theorem w457246 {s : w911996 N ρ κ} (hs : s.v225906 Q) [DecidableEq κ] (i : κ) {x' : w142571 N} (hx' : Q x') (β' : ℝ) :
    f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ + s.β i ≤
      f s + f (w911996.v224196 (s.x i) (s.β i) x' β') := by
  have hS : (s.w212365 i x' β').v225906 Q :=
    ⟨fun c => Sum.rec hs.1 (fun _ => hx') c, fun j =>
      let ⟨k, hk⟩ := hs.2 j; ⟨.inl k, by simpa [w911996.w212365] using hk⟩⟩
  have h1 : f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ ≤ f (s.w212365 i x' β') := by
    refine h.w387134 hS ⟨fun c => ?_, hs.2⟩ (Equiv.refl ρ) (fun k => if k = i then .inr () else
        .inl k)
      (fun j k => ?_) (fun k => ?_) (fun k => ?_)
    · by_cases hc : c = i <;> simp [hc, hx', hs.1 c]
    all_goals by_cases hk : k = i <;> simp [w911996.w212365, hk]
  set D : w911996 N Unit Unit := w911996.v930599 (fun _ => s.x i) fun _ => s.β i with hD
  set T := w911996.v224196 (s.x i) (s.β i) x' β' with hT
  set u : Matrix Unit (κ ⊕ Unit) ℤ := of fun _ c => Sum.elim (fun _ => 0) (fun _ => 1) c with hu
  set c0 : Matrix ρ Unit ℤ := of fun j _ => s.v j i with hc0
  set q : Matrix (Bool ⊕ κ) (Unit ⊕ (κ ⊕ Unit)) ℤ := of fun a b => Sum.elim
    (fun _ => (if a = .inl false then 1 else 0) - if a = .inr i then 1 else 0)
    (Sum.elim (fun k => if a = .inr k then 1 else 0) fun _ => if a = .inl true then 1 else 0) b with
        hq
  have w675665 : D.v225906 Q := w911996.w120854 (fun _ => hs.1 i) _
  have w933533 : T.v225906 Q := w911996.w372783 (hs.1 i) hx' _ _
  have hB : (D.v108763 u (s.w212365 i x' β')).v225906 Q := w675665.v108763 hS.1 fun j =>
    let ⟨k, hk⟩ := hs.2 j; ⟨.inl k, by simpa [w911996.w212365] using hk, fun _ => by simp [hu]⟩
  have w162464 : f D = s.β i := by rw [hD, h.diag _ _ fun _ => hs.1 i]; simp
  have h2 := h.w881442 D u _ w675665 hS hB
  have h3 := h.add D _ w675665 hS
  have h4 := h.add T s w933533 hs
  have h5 : f (D.v108763 u (s.w212365 i x' β')) ≤ f (T.v078602 s) := by
    refine h.mono (T.v078602 s) _ (fromBlocks 1 0 c0 1) (fromBlocks 1 0 (-c0) 1) q (w933533.v078602 hs) hB
      (by simp [fromBlocks_multiply]) (by simp [fromBlocks_multiply]) ?_ ?_
    · ext r b
      rcases r with r | r <;> rcases b with b | b | b <;>
        simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, hq, hc0, hu, hD, hT,
            w911996.v078602, w911996.v108763, w911996.v930599,
          w911996.v224196, w911996.w212365]
    · intro a b hab
      rcases a with (⟨⟩ | ⟨⟩) | k <;> rcases b with ⟨⟩ | k' | ⟨⟩ <;>
        simp [hq, hD, hT, w911996.v078602, w911996.v108763, w911996.v930599, w911996.v224196, w911996.w212365] at hab ⊢
      all_goals subst hab; simp
  linarith

theorem w678351 {s : w911996 N ρ κ} (hs : s.v225906 Q) {x' : κ → w142571 N} (hx' : ∀ i, Q (x' i)) (β' : κ → ℝ) :
    f ⟨s.v, x', β'⟩ ≤ f s + ∑ i, (f (w911996.v224196 (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := by
  classical
  suffices H : ∀ A : Finset κ, f ⟨s.v, fun i => if i ∈ A then x' i else s.x i,
      fun i => if i ∈ A then β' i else s.β i⟩ ≤ f s + ∑ i ∈ A, (f (w911996.v224196 (s.x i) (s.β i) (x' i)
          (β' i)) - s.β i) by
    simpa using H Finset.univ
  intro A
  refine Finset.induction_on A ?_ ?_
  · simp
  · intro a A ha ih
    set w975141 : w911996 N ρ κ := ⟨s.v, fun i => if i ∈ A then x' i else s.x i, fun i => if i ∈ A then β' i
        else s.β i⟩
      with hsA
    have w573381 : w975141.v225906 Q := ⟨fun i => by simp only [hsA]; split_ifs; exacts [hx' i, hs.1 i], hs.2⟩
    have key := h.w457246 w573381 a (hx' a) (β' a)
    rw [show w975141.x a = s.x a by simp [hsA, ha], show w975141.β a = s.β a by simp [hsA, ha]] at key
    have w974735 : (⟨s.v, fun i => if i ∈ insert a A then x' i else s.x i,
        fun i => if i ∈ insert a A then β' i else s.β i⟩ : w911996 N ρ κ) =
        ⟨w975141.v, Function.update w975141.x a (x' a), Function.update w975141.β a (β' a)⟩ := by
      simp only [hsA, w911996.mk.injEq, true_and]
      constructor <;> funext j <;> by_cases hj : j = a <;> simp [hj]
    rw [w974735, Finset.sum_insert ha]
    linarith

theorem w460724 {s : w911996 N ρ κ} (hz : Q w142571.v665726) (hs : s.v225906 Q) (φ : ℝ) : f s ≤ f (s.w247121 φ) :=
  h.w387134 (w911996.w787952 hz hs.1 φ) hs (Equiv.refl ρ) Sum.inl (fun _ _ => by simp [w911996.w247121])
    (fun _ => rfl) fun _ => le_rfl
end v602443

section Model
variable [DecidableEq N] (hQ : w518198 Q)
include hQ

theorem w518198.w762187 (hp : ∀ I x x' ϑ, Q x → Q x' → w142571.w882850 I x x' →
      f (w911996.v908891 x x' ϑ) ≤ ϑ + w480239 (w142571.w368385 I x x') ϑ) {x : w142571 N} (hx : Q x) (ϑ : ℝ) :
    f (w911996.v908891 x w142571.v665726 ϑ) - ϑ ≤ w480239 x.norm ϑ ∧
      f (w911996.v908891 w142571.v665726 x ϑ) - ϑ ≤ w480239 x.norm ϑ := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have hd : w142571.w368385 I x w142571.v665726 = x.norm := hI.w262073
  have hd' : w142571.w368385 I w142571.v665726 x = x.norm := by
    rw [← hd]; unfold w142571.w368385; congr 1
    exact intervalIntegral.integral_congr fun t _ => by ring
  constructor
  · have := hp I x w142571.v665726 ϑ hx hQ.zero hI.w742381
    rw [hd] at this; linarith
  · have := hp I w142571.v665726 x ϑ hQ.zero hx hI.w742381.symm
    rw [hd'] at this; linarith

variable (h : w887255 Q J Δ) (hf : v354363 Q J f)
include h hf
omit hQ in
theorem v354363.w164370 (I : Finset N) (x x' : w142571 N) (ϑ : ℝ) (hx : Q x) (hx' : Q x') (hc : w142571.w882850 I x x') :
    f (w911996.v908891 x x' ϑ) ≤ ϑ + w480239 (w142571.w368385 I x x') ϑ :=
  (hf.le _ (w911996.w962907 hx hx' ϑ)).trans_eq (h.pair I x x' ϑ hx hx' hc)

theorem v354363.w762187 {x : w142571 N} (hx : Q x) (ϑ : ℝ) :
    f (w911996.v908891 x w142571.v665726 ϑ) - ϑ ≤ w480239 x.norm ϑ ∧
      f (w911996.v908891 w142571.v665726 x ϑ) - ϑ ≤ w480239 x.norm ϑ :=
  hQ.w762187 (fun I _ _ ϑ hx hx' hc => v354363.w164370 h hf I _ _ ϑ hx hx' hc) hx ϑ

theorem v354363.w223312 [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : w911996 N ρ κ} (hs : s.v225906 Q) :
    Tendsto (fun φ => f (s.w247121 φ)) atTop (𝓝 (f s)) := by
  classical
  choose k hk using hs.2
  set D : w911996 N ρ (κ ⊕ ρ) := ⟨fromCols s.v 1, Sum.elim s.x (s.x ∘ k), Sum.elim s.β (s.β ∘ k)⟩ with
      hD
  have w675665 : D.v225906 Q :=
    ⟨fun c => Sum.rec hs.1 (fun c => hs.1 (k c)) c, fun j => ⟨.inr j, fun j' => by simp [hD, Matrix.one_apply]⟩⟩
  have hDf : f D ≤ f s := hf.w727006.w387134 hs w675665 (Equiv.refl ρ) (Sum.elim id k)
    (fun j c => by rcases c with c | c <;> simp [hD, hk, Matrix.one_apply])
    (fun c => by rcases c with c | c <;> rfl) fun c => by rcases c with c | c <;> exact le_rfl
  have w305320 : ∀ φ, f (s.w247121 φ) ≤ f s + ∑ j, w480239 (s.x (k j)).norm (s.β (k j) - -φ) := by
    intro φ
    have hr := hf.w727006.w678351 w675665 (x' := Sum.elim s.x fun _ => w142571.v665726)
      (fun c => Sum.rec hs.1 (fun _ => hQ.zero) c) (Sum.elim s.β fun _ => -φ)
    have h1 : ∀ j, f (w911996.v224196 (s.x (k j)) (s.β (k j)) w142571.v665726 (-φ)) - s.β (k j) ≤
        w480239 (s.x (k j)).norm (s.β (k j) - -φ) := fun j => by
      rw [hf.w727006.w292087 (hs.1 _) hQ.zero, hf.w727006.w893381 hQ.zero (hs.1 _)]
      have := (v354363.w762187 hQ h hf (hs.1 (k j)) (s.β (k j) - -φ)).2
      linarith
    have hsum : ∑ c : κ ⊕ ρ, (f (w911996.v224196 (D.x c) (D.β c) (Sum.elim s.x (fun _ => w142571.v665726) c)
        (Sum.elim s.β (fun _ => -φ) c)) - D.β c) ≤ ∑ j, w480239 (s.x (k j)).norm (s.β (k j) -
            -φ) := by
      simpa [Fintype.sum_sum_type, hD, hf.w727006.w780091 (hs.1 _)] using Finset.sum_le_sum fun j _ => h1 j
    exact hr.trans (by linarith)
  have w974735 : Tendsto (fun φ => f s + ∑ j, w480239 (s.x (k j)).norm (s.β (k j) - -φ)) atTop
      (𝓝 (f s)) := by
    simpa using tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun j _ =>
      (w427835 _).comp (tendsto_atTop_add_const_left atTop (s.β (k j)) tendsto_id))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds w974735
    (fun φ => hf.w727006.w460724 hQ.zero hs φ) w305320
end Model

end w357961
