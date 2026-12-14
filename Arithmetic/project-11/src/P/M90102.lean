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
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ τ : Type} {s t : Finset σ} {u v : σ → X}

def w517465 (s : Finset σ) (u : σ → X) : Prop := ∃ 𝒦 : Set X, w062227 𝒦 ∧ ∀ i ∈ s, u i ∈ 𝒦

theorem w715694 (u : σ → X) : w381257 ∅ u = 0 := by simp [w381257]
theorem w068635 (a : σ) (u : σ → X) : w381257 {a} u = u a := by simp [w381257]
theorem w660159 (h : ∀ i ∈ s, u i = v i) : w381257 s u = w381257 s v := by
  rw [w381257, w381257, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem w517465.mono (h : w517465 s u) (ht : t ⊆ s) : w517465 t u := h.imp fun _ h => ⟨h.1, fun i hi => h.2 i (ht hi)⟩
theorem w517465.v354434 [DecidableEq σ] {a : σ} (h : w517465 (insert a s) u) (ha : a ∉ s) :
    w381257 (insert a s) u = u a ⊞₂ w381257 s u := h.elim fun _ h => w665105 h.1 ha h.2
theorem w517465.erase [DecidableEq σ] {a : σ} (h : w517465 s u) (ha : a ∈ s) :
    w381257 s u = u a ⊞₂ w381257 (s.erase a) u := by
  rw [← w517465.v354434 (by rwa [Finset.insert_erase ha]) (Finset.notMem_erase a s), Finset.insert_erase ha]
theorem w517465.w431323 [DecidableEq σ] {a b : σ} (h : w517465 s u) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    w381257 s u = (u a ⊞₂ u b) ⊞₂ w381257 ((s.erase a).erase b) u := by
  rw [h.erase ha, (h.mono (Finset.erase_subset a s)).erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩)]
  obtain ⟨𝒦, flat, mem⟩ := h
  exact (flat.v084743 (mem a ha) (mem b hb) (w848504.w381257 ⟨flat.zero, flat.smul, flat.box⟩ fun i hi =>
    mem i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))).symm
theorem w517465.map {s : Finset τ} (e : τ ↪ σ) (h : w517465 (s.map e) u) : w381257 (s.map e) u = w381257 s (u ∘ e) := by
  classical
  obtain ⟨𝒦, flat, mem⟩ := h
  induction s using Finset.induction_on with
  | empty => rw [Finset.map_empty, w715694, w715694]
  | insert a s ha ih =>
    rw [Finset.map_insert] at mem ⊢
    rw [w665105 flat (by simpa using ha) mem, ih fun i hi => mem i (Finset.mem_insert_of_mem hi),
      w665105 (u := u ∘ e) flat ha fun i hi => mem (e i) (by simpa using hi), Function.comp_apply]
theorem w517465.coe (h : w517465 s u) : w381257 s u = w381257 Finset.univ fun i : s => u i := by
  have e : (Finset.univ : Finset s).map (Function.Embedding.subtype _) = s := Finset.attach_map_val
  conv_lhs => rw [← e]
  exact w517465.map _ (e.symm ▸ h)
theorem w191323 [DecidableEq σ] {a : σ} (ha : a ∈ s) (y : X) : w381257 s (fun i => if i = a then y else 0) = y := by
  have zero : ∀ l : List σ, a ∉ l → (l.map fun i => if i = a then y else 0).foldr (· ⊞₂ ·) 0 = 0 := fun l hl => by
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.map_cons, List.foldr_cons, ite_eq_right fun e : b = a => hl (e ▸ List.mem_cons_self), w305512,
        ih fun h => hl (List.mem_cons_of_mem b h)]
  have one : ∀ l : List σ, l.Nodup → a ∈ l → (l.map fun i => if i = a then y else 0).foldr (· ⊞₂ ·) 0 = y := by
    intro l hl ha
    induction l with
    | nil => simp at ha
    | cons b l ih =>
      obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
      rcases eq_or_ne b a with rfl | w713276
      · rw [List.map_cons, List.foldr_cons, zero l hb, w360789, ite_eq_left rfl]
      · rw [List.map_cons, List.foldr_cons, ite_eq_right w713276, w305512, ih hl (by simpa [w713276.symm] using ha)]
  exact one _ s.nodup_toList (Finset.mem_toList.2 ha)
end Flat

variable {K : Type} [Field K] {W : w058570 K} {σ Γ : Type} {Z : σ → w131897 → Γ} {s : Finset σ} {x x' : σ → W.M.F}

theorem w019281 : w521195 (0 : W.M.F) := fun p _ => (w468558 p).le
structure w227749 (E : w131897 → Γ) (x x' : W.M.F) : Prop where
  w252960 : w521195 x
  w350471 : w521195 x'
  box : w521195 (x ⊞₂ x')
  fix : v050344 E x
  fix' : v050344 E x'
theorem w227749.symm {E : w131897 → Γ} {x x' : W.M.F} (h : w227749 E x x') : w227749 E x' x :=
  ⟨h.w350471, h.w252960, w661912 x x' ▸ h.box, h.fix', h.fix⟩
theorem w977376 {E : w131897 → Γ} {x : W.M.F} (h : w521195 x) (hx : v050344 E x) : w227749 E x 0 :=
  ⟨h, w019281, by rwa [w360789], hx, (w140289 E).1.zero⟩
theorem w868448 {E : w131897 → Γ} {x : W.M.F} (h : w521195 x) (hx : v050344 E x) : w227749 E x x :=
  ⟨h, h, by simpa [← w224828] using h.smul (1 + 1), hx, hx⟩

variable [W.IsDense]
theorem w526740 (w512847 : w380137 fun i : s => Z i) (hx : ∀ i ∈ s, w521195 (x i) ∧ v050344 (Z i) (x i)) : w517465 s x :=
  let ⟨𝒦, flat, mem, _⟩ := w525773 w512847 (x := fun i : s => x i) fun i => hx i i.2
  ⟨𝒦, flat, fun i hi => mem ⟨i, hi⟩⟩

theorem w343035 (w512847 : w380137 fun i : s => Z i) (hx : ∀ i ∈ s, w227749 (Z i) (x i) (x' i)) :
    w521195 (w381257 s x) ∧ w530770 (w381257 s x) (w381257 s x') = ∑ i ∈ s, w530770 (x i) (x' i) ∧
      w381257 s x ⊞₂ w381257 s x' = w381257 s fun i => x i ⊞₂ x' i := by
  have loc : Loc fun ω (i : s) => Z i ω := Loc.v361912 w512847.1
  obtain ⟨E, -, ind⟩ := w264918 Unit loc
  have flat := fun i : s => w717349 (x i) (x' i)
  have mem : ∀ i : s, ∀ y ∈ {y | ∃ a b : ℝ≥0, y = a • x i ⊞₂ b • x' i}, w521195 y ∧ v050344 (Z i) y := by
    rintro i _ ⟨a, b, rfl⟩
    obtain ⟨n, n', n'', f, f'⟩ := hx i i.2
    exact ⟨w038301 n n' n'' (fun p hp => ⟨n.w520991 (f.w590214 (w512847.1 i)) hp, n'.w520991 (f'.w590214 (w512847.1 i)) hp⟩) a b,
      (w140289 _).1.box _ ((w140289 _).1.smul a _ f) _ ((w140289 _).1.smul b _ f')⟩
  obtain ⟨h₁, -, h₂, h₃⟩ := w890687 w512847 ind.symm (fun i => ⟨(flat i).zero, (flat i).smul, (flat i).box⟩) mem
    (x := fun i => x i) (x' := fun i => x' i) (fun i => ⟨1, 0, by simp⟩) (fun i => ⟨0, 1, by simp⟩)
    (w140289 E).1.zero (w140289 E).1.zero
  rw [(w526740 w512847 fun i hi => ⟨(hx i hi).w252960, (hx i hi).fix⟩).coe,
    (w526740 w512847 fun i hi => ⟨(hx i hi).w350471, (hx i hi).fix'⟩).coe,
    (w526740 w512847 (x := fun i => x i ⊞₂ x' i) fun i hi =>
      ⟨(hx i hi).box, (w140289 _).1.box _ (hx i hi).fix _ (hx i hi).fix'⟩).coe, ← Finset.sum_coe_sort]
  exact ⟨h₁, by simpa using h₂, h₃⟩

theorem w782485 [DecidableEq σ] (w512847 : w380137 fun i : s => Z i) (hx : ∀ i ∈ s, w521195 (x i) ∧ v050344 (Z i) (x i))
    {a : σ} (ha : a ∈ s) {y : W.M.F} (hy : w227749 (Z a) (x a) y) : w530770 (w381257 s x) y = w530770 (x a) y ∧
      w381257 s x ⊞₂ y = w381257 s fun i => if i = a then x a ⊞₂ y else x i := by
  obtain ⟨-, h₁, h₂⟩ := w343035 w512847 (x := x) (x' := fun i => if i = a then y else 0) fun i hi => by
    split_ifs with e
    exacts [e ▸ hy, w977376 (hx i hi).1 (hx i hi).2]
  rw [w191323 ha] at h₁ h₂
  refine ⟨h₁.trans ?_, h₂.trans (w660159 fun i _ => ?_)⟩
  · rw [Finset.sum_eq_single_of_mem a ha fun i _ hi => by rw [ite_eq_right hi, w087532], ite_eq_left rfl]
  · split_ifs with e
    exacts [by rw [e], w360789 _]

end w703576
end w357961.w080701
