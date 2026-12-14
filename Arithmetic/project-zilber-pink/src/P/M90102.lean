module

public import P.M80661

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w080701

open w903466 v767560

namespace w703576

section Flat

variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ τ : Type} {s t : Finset σ}
  {u v : σ → X}

def w517465 (s : Finset σ) (u : σ → X) : Prop := ∃ 𝒦 : Set X, w062227 𝒦 ∧ ∀ i ∈ s, u i ∈ 𝒦

theorem w715694 (u : σ → X) : w381257 ∅ u = 0 := by
  simp [w381257]

theorem w068635 (a : σ) (u : σ → X) : w381257 {a} u = u a := by
  simp [w381257, w360789]

theorem w660159 (h : ∀ i ∈ s, u i = v i) : w381257 s u = w381257 s v := by
  exact congrArg (List.foldr box 0) (List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi))

theorem w517465.mono (h : w517465 s u) (ht : t ⊆ s) : w517465 t u := by
  obtain ⟨K, hK, hu⟩ := h; exact ⟨K, hK, fun i hi => hu i (ht hi)⟩

theorem w517465.v354434 [DecidableEq σ] {a : σ} (h : w517465 (insert a s) u) (ha : a ∉ s) :
    w381257 (insert a s) u = u a ⊞₂ w381257 s u := by
  obtain ⟨_, hK, hu⟩ := h; exact w665105 hK ha hu

theorem w517465.erase [DecidableEq σ] {a : σ} (h : w517465 s u) (ha : a ∈ s) :
    w381257 s u = u a ⊞₂ w381257 (s.erase a) u := by
  have hs := Finset.insert_erase ha
  rw [← w517465.v354434 (hs.symm ▸ h) (Finset.notMem_erase a s), hs]

theorem w517465.w431323 [DecidableEq σ] {a b : σ} (h : w517465 s u) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) : w381257 s u = (u a ⊞₂ u b) ⊞₂ w381257 ((s.erase a).erase b) u := by
  rw [h.erase ha, (h.mono (s.erase_subset a)).erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩)]
  obtain ⟨K, hK, hu⟩ := h
  exact (hK.v084743 (hu a ha) (hu b hb) (w848504.w381257 ⟨hK.zero, hK.smul, hK.box⟩ fun i hi =>
    hu i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))).symm

theorem w517465.map {s : Finset τ} (e : τ ↪ σ) (h : w517465 (s.map e) u) :
    w381257 (s.map e) u = w381257 s (u ∘ e) := by
  classical
  obtain ⟨K, hK, hu⟩ := h
  induction s using Finset.induction_on with
  | empty => simp [w381257]
  | insert a s ha ih =>
    simp only [Finset.map_insert, Finset.mem_insert, forall_eq_or_imp] at hu ⊢
    rw [w665105 hK (by simpa using ha) (by simpa using hu), ih hu.2,
      w665105 hK ha (by simpa using hu)]; rfl

theorem w517465.coe (h : w517465 s u) : w381257 s u = w381257 Finset.univ fun i : s => u i := by
  have e : (Finset.univ : Finset s).map (.subtype (· ∈ s)) = s := by ext; simp
  have := w517465.map (.subtype (· ∈ s)) (s := Finset.univ) (u := u) (by rwa [e])
  rwa [e] at this

theorem w191323 [DecidableEq σ] {a : σ} (ha : a ∈ s) (y : X) :
    w381257 s (fun i => if i = a then y else 0) = y := by
  suffices ∀ l : List σ, l.Nodup →
      (l.map fun i => if i = a then y else 0).foldr (· ⊞₂ ·) 0 = if a ∈ l then y else 0 by
    simp [w381257, this _ s.nodup_toList, ha]
  intro l hl
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons, ih (List.nodup_cons.mp hl).2]
    by_cases hi : i = a <;> simp_all [w360789, w305512, eq_comm]

end Flat

variable {K : Type} [Field K] {W : w058570 K} {σ Γ : Type} {Z : σ → w131897 → Γ} {s : Finset σ}
  {x x' : σ → W.M.F}

theorem w019281 : w521195 (0 : W.M.F) := fun p _ => by rw [w468558]

structure w227749 (E : w131897 → Γ) (x x' : W.M.F) : Prop where
  w252960 : w521195 x
  w350471 : w521195 x'
  box : w521195 (x ⊞₂ x')
  fix : v050344 E x
  fix' : v050344 E x'

theorem w227749.symm {E : w131897 → Γ} {x x' : W.M.F} (h : w227749 E x x') : w227749 E x' x :=
  ⟨h.w350471, h.w252960, w661912 x x' ▸ h.box, h.fix', h.fix⟩

theorem w977376 {E : w131897 → Γ} {x : W.M.F} (h : w521195 x) (hx : v050344 E x) : w227749 E x 0 :=
  ⟨h, w019281, by rwa [w360789], hx, fun g _ => w834850 g⟩

theorem w868448 {E : w131897 → Γ} {x : W.M.F} (h : w521195 x) (hx : v050344 E x) : w227749 E x x := by
  refine ⟨h, h, fun p hp => ?_, hx, hx⟩
  rw [← one_smul NNReal x, w224828, one_add_one_eq_two, w126598]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (h p hp)

variable [W.IsDense]

theorem w526740 (w512847 : w380137 fun i : s => Z i)
    (hx : ∀ i ∈ s, w521195 (x i) ∧ v050344 (Z i) (x i)) : w517465 s x := by
  obtain ⟨C, hC, hmem, -⟩ := w525773 w512847 (x := fun i : s => x i) fun i => hx i i.2
  exact ⟨C, hC, fun i hi => hmem ⟨i, hi⟩⟩

private theorem w136622 [DecidableEq σ] {Z : σ → w131897 → Γ} {s t : Finset σ} {a : σ}
    (w512847 : w380137 fun i : s => Z i) (w082701 : t ⊆ s) (ha : a ∈ s) (hat : a ∉ t) :
    Indep (Z a) (fun ω (i : t) => Z i ω) := by
  obtain ⟨g, I, hI, w578199⟩ := w512847.w731748
  have e : ∀ {Δ : Type} (Y : w131897 → Δ), w205776 g⁻¹ (w205776 g Y) = Y := fun Y => by
    simpa using w063112.w099624 g⁻¹ Y
  have h := (w188743 (w578199 ⟨a, ha⟩) (Z' := w205776 g fun ω (i : t) => Z i ω)
    (I' := t.attach.biUnion fun i => I ⟨i, w082701 i.2⟩) (fun x y hxy => funext fun i =>
      w578199 ⟨i, w082701 i.2⟩ fun n hn => hxy n (by
        simp only [Finset.coe_biUnion, Set.mem_iUnion]; exact ⟨i, by simp, hn⟩))
    ((Finset.disjoint_biUnion_right _ _ _).2 fun i _ => hI fun h => hat (by
      have := congrArg Subtype.val h; simp only at this; exact this ▸ i.2))).w205776 g⁻¹
  rwa [e, e] at h

omit [W.IsDense] in
private theorem w185167 {t : Finset σ} {x : σ → W.M.F} (hx : ∀ i ∈ t, v050344 (Z i) (x i)) :
    v050344 (fun ω (i : t) => Z i ω) (w381257 t x) := fun g hg => by
  rw [w093033]
  exact w660159 fun i hi => hx i hi g (funext fun ω => congrFun (congrFun hg ω) ⟨i, hi⟩)

theorem w343035 (w512847 : w380137 fun i : s => Z i) (hx : ∀ i ∈ s, w227749 (Z i) (x i) (x' i)) :
    w521195 (w381257 s x) ∧ w530770 (w381257 s x) (w381257 s x') = ∑ i ∈ s, w530770 (x i) (x' i) ∧
      w381257 s x ⊞₂ w381257 s x' = w381257 s fun i => x i ⊞₂ x' i := by
  classical
  have F := fun (y : σ → W.M.F) (hy : ∀ i ∈ s, w521195 (y i) ∧ v050344 (Z i) (y i)) =>
    w526740 w512847 hy
  have F₁ := F x fun i hi => ⟨(hx i hi).w252960, (hx i hi).fix⟩
  have F₂ := F x' fun i hi => ⟨(hx i hi).w350471, (hx i hi).fix'⟩
  have F₃ := F (fun i => x i ⊞₂ x' i) fun i hi => ⟨(hx i hi).box, fun g hg => by
    rw [w497732, (hx i hi).fix g hg, (hx i hi).fix' g hg]⟩
  suffices h : ∀ t ⊆ s, w521195 (w381257 t x) ∧ w530770 (w381257 t x) (w381257 t x') = ∑ i ∈ t, w530770 (x i) (x' i) ∧
      w381257 t x ⊞₂ w381257 t x' = w381257 t fun i => x i ⊞₂ x' i from h s subset_rfl
  intro t
  induction t using Finset.induction_on with
  | empty => simpa [w715694, w087532, w360789] using w019281 (W := W)
  | insert a t hat ih =>
    intro hsub
    have w082701 := (Finset.subset_insert a t).trans hsub
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hx a (hsub (Finset.mem_insert_self a t))
    obtain ⟨w660186, hip, w046396⟩ := ih w082701
    have hind := w136622 w512847 w082701 (hsub (Finset.mem_insert_self a t)) hat
    have hfix := w185167 (Z := Z) fun i hi => (hx i (w082701 hi)).fix
    obtain ⟨-, w865522, w128516⟩ := w986775 hind h₁ h₂ h₃ h₄ h₅ hfix
      (w185167 (Z := Z) fun i hi => (hx i (w082701 hi)).fix')
    rw [(F₁.mono hsub).v354434 hat, (F₂.mono hsub).v354434 hat, (F₃.mono hsub).v354434 hat,
      Finset.sum_insert hat, w865522, w128516, hip, w046396]
    exact ⟨(w025576 hind h₁ h₄ hfix).2 w660186, rfl, rfl⟩

theorem w782485 [DecidableEq σ] (w512847 : w380137 fun i : s => Z i)
    (hx : ∀ i ∈ s, w521195 (x i) ∧ v050344 (Z i) (x i)) {a : σ} (ha : a ∈ s) {y : W.M.F}
    (hy : w227749 (Z a) (x a) y) : w530770 (w381257 s x) y = w530770 (x a) y ∧
      w381257 s x ⊞₂ y = w381257 s fun i => if i = a then x a ⊞₂ y else x i := by
  obtain ⟨-, hip, w046396⟩ := w343035 w512847 (x' := fun i => if i = a then y else 0) fun i hi => by
    by_cases h : i = a
    · subst h; simpa using hy
    · simpa [h] using w977376 (E := Z i) (hx i hi).1 (hx i hi).2
  rw [w191323 ha y] at hip w046396
  refine ⟨hip.trans ?_, w046396.trans ?_⟩
  · simp [apply_ite, w087532, ha]
  · congr 1
    funext i
    by_cases h : i = a <;> simp [h, w360789]

end w703576

end w357961.w080701
