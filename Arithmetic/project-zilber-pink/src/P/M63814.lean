module
public import P.M90789
public import P.M46939
public import P.M50030

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.Order
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w080701.w352282

section Flat
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {𝒦 : Set X}

theorem w517659 (h : w062227 𝒦) {σ : Type} {s : Finset σ} {u : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    w381257 s u ∈ 𝒦 := by
  have key : ∀ l : List σ, (∀ i ∈ l, u i ∈ 𝒦) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ 𝒦 := by
    intro l
    induction l with
    | nil => intro _; exact h.zero
    | cons x l ih =>
      intro hl
      exact h.box _ (hl x (List.mem_cons_self ..)) _ (ih fun i hi => hl i (List.mem_cons_of_mem _ hi))
  exact key s.toList fun i hi => hu i (Finset.mem_toList.1 hi)

theorem w179350 (h : w062227 𝒦) {g : ℕ → X} (n : ℕ) (hg : ∀ i, i ≤ n → g i ∈ 𝒦) :
    w381257 (Finset.range (n + 1)) g = g 0 ⊞₂ w381257 (Finset.range n) fun m => g (m + 1) := by
  induction n with
  | zero => simp [w381257]
  | succ n ih =>
    have hB : w381257 (Finset.range n) (fun m => g (m + 1)) ∈ 𝒦 :=
      w517659 h fun i hi => hg _ (by simp at hi; omega)
    have h0 := hg 0 (by omega)
    have hn := hg (n + 1) le_rfl
    rw [Finset.range_add_one, w665105 h (by simp) fun i hi => hg i (by simp at hi; omega),
      ih fun i hi => hg i (by omega), Finset.range_add_one,
      w665105 h (by simp) fun i hi => hg _ (by simp at hi; omega), ← h.v084743 hn h0 hB, w661912 (g (n + 1)) (g 0),
      h.v084743 h0 hn hB]

theorem w814369 (h : w062227 𝒦) {ι κ : Type} [DecidableEq ι] (s : Finset ι) (t : Finset κ)
    {f : ι → κ → X} (hf : ∀ i ∈ s, ∀ j ∈ t, f i j ∈ 𝒦) :
    (w381257 s fun i => w381257 t (f i)) = w381257 t fun j => w381257 s fun i => f i j := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [w381257, Finset.toList_empty, List.map_nil, List.foldr_nil]
    exact (w352282.w131576 fun _ _ => rfl).symm
  | insert a s ha ih =>
    have hf' : ∀ i ∈ s, ∀ j ∈ t, f i j ∈ 𝒦 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a s)
    rw [w665105 h ha fun i hi => w517659 h fun j hj => hf i hi j hj, ih hf',
      w352282.w761187 h ha' fun j hj => w517659 h fun i hi => hf' i hi j hj]
    exact w080701.w660159 fun j hj => (w665105 h ha fun i hi => hf i hi j hj).symm

end Flat

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}

theorem w740561 {A B : w131897 → ZMod (p ^ n)} (h : w369767 (v908891 A B)) :
    ∃ ℒ : Set W.M.F, w062227 ℒ ∧ (∀ x, Cone (S.w083519 n A) x → x ∈ ℒ) ∧ ∀ x, Cone (S.w083519 n B) x → x ∈ ℒ := by
  obtain ⟨ℒ, w900957, hmem, -⟩ := S.w500293 (w369767.w224264 h)
  exact ⟨ℒ, w900957, fun x hx => hmem 0 x hx, fun x hx => hmem 1 x hx⟩

theorem w048162 {κ : ZMod (p ^ n)} {x x' y y' : w583508 W n} (hx : ∀ E, w369767 E → Cone (S.w083519 n E) (x E))
    (hx' : ∀ E, w369767 E → Cone (S.w083519 n E) (x' E)) (hy : ∀ E, w369767 E → Cone (S.w083519 n E) (y E))
    (hy' : ∀ E, w369767 E → Cone (S.w083519 n E) (y' E)) (h : w695525.w681938 κ x y) (h' : w695525.w681938 κ x' y') :
    w695525.w681938 κ (fun E => x E ⊞₂ x' E) fun E => y E ⊞₂ y' E := by
  intro E E' hE
  have hK := w695525.w089268 hE κ
  obtain ⟨ℒ, w900957, h₁, h₂⟩ := w740561 S hK
  obtain ⟨ℒ', w312156, h₁', h₂'⟩ := w740561 S hE
  have hA := hK.v206528
  have hB := hE.v206528
  have hC := hE.snd
  simp only
  rw [w352282.w062227.w573246 w900957 (h₁ _ (hx _ hA)) (h₁ _ (hx' _ hA)) (h₂ _ (hy _ hC)) (h₂ _ (hy' _ hC)), h E E' hE, h' E E' hE,
    w352282.w062227.w573246 w312156 (h₁' _ (hx _ hB)) (h₂' _ (hy _ hC)) (h₁' _ (hx' _ hB)) (h₂' _ (hy' _ hC))]

theorem w743488 {κ : ZMod (p ^ n)} {ι : Type} [DecidableEq ι] (s : Finset ι) {x y : ι → w583508 W n}
    (hx : ∀ i ∈ s, ∀ E, w369767 E → Cone (S.w083519 n E) (x i E)) (hy : ∀ i ∈ s, ∀ E, w369767 E → Cone (S.w083519 n E) (y i E))
    (h : ∀ i ∈ s, w695525.w681938 κ (x i) (y i)) :
    w695525.w681938 κ (fun E => w381257 s fun i => x i E) fun E => w381257 s fun i => y i E := by
  induction s using Finset.induction_on with
  | empty => intro E E' _; simp [w381257]
  | insert a s ha ih =>
    have hx₁ := fun i (hi : i ∈ s) => hx i (Finset.mem_insert_of_mem hi)
    have hy₁ := fun i (hi : i ∈ s) => hy i (Finset.mem_insert_of_mem hi)
    refine w695525.w681938.congr (w048162 S (hx a (Finset.mem_insert_self a s)) (fun E hE => w517659
      (S.w152097 hE).1 fun i hi => hx₁ i hi E hE) (hy a (Finset.mem_insert_self a s)) (fun E hE => w517659
      (S.w152097 hE).1 fun i hi => hy₁ i hi E hE) (h a (Finset.mem_insert_self a s))
      (ih hx₁ hy₁ fun i hi => h i (Finset.mem_insert_of_mem hi))) ?_ ?_
    · intro E hE
      exact w665105 (S.w152097 hE).1 ha fun i hi => hx i hi E hE
    · intro E hE
      exact w665105 (S.w152097 hE).1 ha fun i hi => hy i hi E hE

end w883580.Cone.Order
