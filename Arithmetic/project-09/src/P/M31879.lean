module

public import P.M81169
public import P.M07926
public import P.M80661

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w368836
open w903466 v767560

section Var
variable {Γ Δ Γ' Δ' : Type}
theorem w733382 (f : Γ → Δ) (Z : w131897 → Γ) : w704569 (f ∘ Z) Z := fun _ _ e => congrArg f e
theorem w918754 (Z : w131897 → Γ) (Z' : w131897 → Δ) : w704569 Z (v908891 Z Z') := fun _ _ e => congrArg Prod.fst e
theorem w240671 (Z : w131897 → Γ) (Z' : w131897 → Δ) : w704569 Z' (v908891 Z Z') := fun _ _ e => congrArg Prod.snd e
variable [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
theorem w879404 {E : w131897 → Γ} (h : w369767 E) {f : Γ → Δ} (hf : Function.Bijective f) : w369767 (f ∘ E) :=
  h.comp (w546029 (Equiv.ofBijective f hf))
theorem w536229 {E : w131897 → Γ} {E' : w131897 → Δ} (h : w369767 (v908891 E E')) {f : Γ → Γ'} {f' : Δ → Δ'}
    (hf : v527728 f) (hf' : v527728 f') : w369767 (v908891 (f ∘ E) (f' ∘ E')) :=
  let ⟨u, u', ind⟩ := w250976.1 h
  w250976.2 ⟨u.comp hf, u'.comp hf', ind.mono (w733382 f E) (w733382 f' E')⟩
theorem w082672 [AddCommGroup Γ] {E E' : w131897 → Γ} (h : w369767 (v908891 E E')) :
    w369767 (v908891 (fun ω => E ω + E' ω) E') :=
  let ⟨u, u', ind⟩ := w250976.1 h
  let ⟨v, w545244⟩ := ind.w381272 u fun c => Equiv.addRight c
  w250976.2 ⟨v, u', w545244⟩
theorem w763413 {E : w131897 → Γ} (h : w369767 E) : ∃ B : w036615, B.Is E :=
  let ⟨_, _, ind⟩ := w264918 Unit h.1
  (h.w503276 ind.symm).imp fun _ hB => hB.1
end Var

variable {p : ℕ} [Fact p.Prime] {j : ℕ}
variable (p) in
def w697364 (s : Finset ℕ) {q : ℕ} (E : w131897 → ZMod q) : w131897 → s → ZMod p := fun ω i => w117678 p i (E ω)

theorem w770522 {x y : ZMod (p ^ j)} (h : ∀ i < j, w117678 p i x = w117678 p i y) : x = y :=
  (w510632 j).1 (funext fun i => h i i.2)
theorem w925359 {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    v040221 p i x = v040221 p i y ↔ ∀ l < i, w117678 p l x = w117678 p l y :=
  ⟨fun e l hl => by rw [← w480008 hl hi, e, w480008 hl hi],
    fun e => w770522 fun l hl => by rw [w480008 hl hi, w480008 hl hi, e l hl]⟩
theorem w478109 {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    x.val / p ^ i = y.val / p ^ i ↔ ∀ l, i ≤ l → l < j → w117678 p l x = w117678 p l y := by
  have pos : ∀ n, 0 < p ^ n := fun n => pow_pos (Fact.out : p.Prime).pos n
  have high : ∀ (l : ℕ) (z : ZMod (p ^ j)), w117678 p (i + l) z = ((z.val / p ^ i / p ^ l : ℕ) : ZMod p) := fun l z => by
    rw [w117678, Nat.div_div_eq_div_mul, pow_add]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  have val : ∀ z : ZMod (p ^ (i + k)), ((z.val / p ^ i : ℕ) : ZMod (p ^ k)).val = z.val / p ^ i := fun z =>
    ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (pow_add p i k ▸ z.val_lt))
  refine ⟨fun e l hl _ => ?_, fun e => ?_⟩
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [high, high, e]
  · rw [← val x, ← val y]
    refine congrArg ZMod.val (w770522 fun l hl => ?_)
    rw [w117678, w117678, val, val, ← high, ← high, e _ (Nat.le_add_right i l) (by omega)]
theorem w612643 {n : ℕ} (h : j ≤ n) (x : ZMod (p ^ (n + 1))) :
    v040221 p j (w467582 p n x) = w467582 p j (v040221 p (j + 1) x) := w770522 fun i hi => by
  rw [w480008 hi h, w935323, w935323, w480008 (by omega) (by omega)]

variable {E : w131897 → ZMod (p ^ j)} {s t : Finset ℕ}
omit [Fact p.Prime] in
theorem w143986 {Γ : Type} {Z : w131897 → Γ} : w704569 (w697364 p s E) Z ↔
    ∀ ω ω', Z ω = Z ω' → ∀ i ∈ s, w117678 p i (E ω) = w117678 p i (E ω') :=
  forall₃_congr fun _ _ _ => funext_iff.trans Subtype.forall
omit [Fact p.Prime] in
theorem w800284 {Γ : Type} {Z : w131897 → Γ}
    (h : ∀ ω ω', (∀ i ∈ s, w117678 p i (E ω) = w117678 p i (E ω')) → Z ω = Z ω') : w704569 Z (w697364 p s E) :=
  fun ω ω' e => h ω ω' fun i hi => congrFun e ⟨i, hi⟩
omit [Fact p.Prime] in
theorem w872262 (h : s ⊆ t) : w704569 (w697364 p s E) (w697364 p t E) :=
  w800284 fun _ _ e => funext fun i => e i (h i.2)
omit [Fact p.Prime] in
theorem w773052 {i : ℕ} (h : i ∈ s) : w704569 (w117678 p i ∘ E) (w697364 p s E) := w800284 fun _ _ e => e i h

theorem w775807 (hE : w369767 E) : w369767 fun ω (i : Fin j) => (w117678 p i ∘ E) ω := w879404 hE (w510632 j)
theorem w143573 (hE : w369767 E) {i : ℕ} (hi : i < j) : w369767 (w117678 p i ∘ E) := hE.comp (w898873 hi)
theorem w261625 (hE : w369767 E) (hs : s ⊆ Finset.range j) :
    w369767 (v908891 (w697364 p s E) (w697364 p (Finset.range j \ s) E)) := by
  refine w879404 hE (f := fun x => (fun i : s => w117678 p i x, fun i : ↥(Finset.range j \ s) => w117678 p i x)) ?_
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => w770522 fun i hi => ?_, ?_⟩
  · by_cases h : i ∈ s
    exacts [congrFun (congrArg Prod.fst e) ⟨i, h⟩, congrFun (congrArg Prod.snd e) ⟨i, by simp [h, hi]⟩]
  · simp only [ZMod.card, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [← pow_add, add_comm, Finset.card_sdiff_add_card_eq_card hs, Finset.card_range]
theorem w099685 (hE : w369767 E) (hs : s ⊆ Finset.range j) (ht : t ⊆ Finset.range j) (hd : Disjoint s t) :
    Indep (w697364 p s E) (w697364 p t E) :=
  (w250976.1 (w261625 hE hs)).2.2.mono (fun _ _ e => e) (w872262 (Finset.subset_sdiff.2 ⟨ht, hd.symm⟩))
theorem w417161 (hE : w369767 E) {i l : ℕ} (hi : i < j) (hl : l < j) (h : i ≠ l) : Indep (w117678 p i ∘ E) (w117678 p l ∘ E) :=
  (w099685 hE (s := {i}) (t := {l}) (by simpa) (by simpa) (by simpa)).mono (w773052 (by simp))
    (w773052 (by simp))

variable {K : Type} [Field K] {W : w058570 K}
theorem w788366 {i : ℕ} (hi : i ≤ j) : w851296 W (v040221 p i ∘ E) = w851296 W (w697364 p (Finset.range i) E) :=
  w715882 (w800284 fun _ _ e => (w925359 hi).2 (by simpa using e))
    (w143986.2 fun _ _ e => by simpa using (w925359 hi).1 e)
theorem w807515 {i : ℕ} (hi : i ≤ j) :
    w851296 W (fun ω => (E ω).val / p ^ i) = w851296 W (w697364 p (Finset.range j \ Finset.range i) E) :=
  w715882 (w800284 fun _ _ e => (w478109 hi).2 fun l h h' => e l (by simp [h, h']))
    (w143986.2 fun _ _ e l hl => (w478109 hi).1 e l (by simpa using (Finset.mem_sdiff.1 hl).2)
      (by simpa using (Finset.mem_sdiff.1 hl).1))
theorem w477284 (hE : w369767 E) {a : ℕ} (ha : a ∉ s) (hs : insert a s ⊆ Finset.range j) :
    w851296 W (w697364 p (insert a s) E) = w851296 W (w117678 p a ∘ E) ⊞₂ w851296 W (w697364 p s E) := by
  obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.1 hs
  have ind := (w099685 hE (s := {a}) (by simpa using ha') hs' (by simpa)).mono (w773052 (i := a) (by simp))
    fun _ _ e => e
  rw [← (w878789 ind).1]
  refine w715882 (w143986.2 fun _ _ e i hi => ?_) (w800284 fun _ _ e =>
    Prod.ext (e a (by simp)) (funext fun i => e i (by simp)))
  rcases Finset.mem_insert.1 hi with rfl | hi
  exacts [congrArg Prod.fst e, congrFun (congrArg Prod.snd e) ⟨i, hi⟩]
omit [Fact p.Prime] in
theorem w703353 : w851296 W (w697364 p ∅ E) = 0 := by
  rw [← w246748 (W := W) ()]
  exact w715882 (w143986.2 (by simp)) fun _ _ _ => rfl
theorem w981935 (hE : w369767 E) {𝒦 : Set W.M.F} (h : w848504 𝒦) (hd : ∀ i < j, w851296 W (w117678 p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : w851296 W (w697364 p s E) ∈ 𝒦 := by
  induction s using Finset.induction_on with
  | empty => exact w703353 (W := W) (E := E) ▸ h.zero
  | insert a s ha ih =>
    obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.1 hs
    rw [w477284 hE ha hs]
    exact h.box _ (hd a (by simpa using ha')) _ (ih hs')
theorem w066704 (hE : w369767 E) {𝒦 : Set W.M.F} (h : w062227 𝒦) (hd : ∀ i < j, w851296 W (w117678 p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : w851296 W (w697364 p s E) = w381257 s fun i => w851296 W (w117678 p i ∘ E) := by
  induction s using Finset.induction_on with
  | empty => exact w703353.trans (w715694 _).symm
  | insert a s ha ih =>
    rw [w477284 hE ha hs, ih (Finset.insert_subset_iff.1 hs).2,
      w665105 h ha fun i hi => hd i (by simpa using hs hi)]
theorem w982088 : w851296 W E = w851296 W (w697364 p (Finset.range j) E) := by
  rw [← w788366 le_rfl]
  exact congrArg _ (funext fun ω => (w517652 _).symm)
theorem w097402 (hE : w369767 E) {B : w036615} (hB : B.Is E) (hs : s ⊆ Finset.range j) :
    ∃ B₁ B₂, B.v265048 B₁ B₂ ∧ B₁.Is (w697364 p s E) ∧ B₂.Is (w697364 p (Finset.range j \ s) E) := by
  refine w036615.w528022 ?_ (w261625 hE hs)
  rw [w036615.Is, ← hB]
  refine le_antisymm (w032979 fun _ _ e => w770522 fun i hi => ?_) (w032979 fun _ _ e =>
    Prod.ext (funext fun i => congrArg (w117678 p i) e) (funext fun i => congrArg (w117678 p i) e))
  by_cases h : i ∈ s
  exacts [congrFun (congrArg Prod.fst e) ⟨i, h⟩, congrFun (congrArg Prod.snd e) ⟨i, by simp [h, hi]⟩]

variable [W.IsDense]
theorem w669390 (hE : w369767 E) : ∃ 𝒦 : Set W.M.F, w062227 𝒦 ∧ ∀ i < j, w851296 W (w117678 p i ∘ E) ∈ 𝒦 :=
  let ⟨𝒦, flat, mem, _⟩ := w525773 (w834876.1 (w775807 hE)).2 (x := fun i : Fin j => w851296 W (w117678 p i ∘ E))
    fun i => ⟨w386961 (w143573 hE i.2).1, w866599 (w143573 hE i.2).1⟩
  ⟨𝒦, flat, fun i hi => mem ⟨i, hi⟩⟩
theorem w650511 (hE : w369767 E) {B : w036615} (hB : B.Is E) (hs : s ⊆ Finset.range j) {n n' : W.M.F}
    (hn : n = w851296 W (w697364 p s E)) (hn' : n' = w851296 W (w697364 p (Finset.range j \ s) E) ⊞₂ B.v480196 W) :
    n ⊞₂ n' = 0 ∧ (w521195 n ∧ w748083 n) ∧ (w521195 n' ∧ w748083 n') ∧ (∀ i < j, ∀ y, v050344 (w117678 p i ∘ E) y → w478944 n n' y) ∧
      w478944 n n' (B.v480196 W) ∧ ∀ y, B.w932892 W y → w478944 n n' y := by
  obtain ⟨B₁, B₂, split, h₁, h₂⟩ := w097402 hE hB hs
  obtain ⟨-, neg, w068876⟩ := split.w076362 (W := W)
  rw [← h₁.top] at hn
  rw [← h₂.top, ← w068876] at hn'
  subst hn hn'
  have w123209 : ∀ y : W.M.F, B₁.w662836 y → w478944 (B₁.top W) (B₁.v480196 W) y := fun y hy =>
    (B₁.w224517.w584887 y).1 (w036615.w626181 hy)
  have w916795 : ∀ y : W.M.F, B₁.w932892 W y → w478944 (B₁.top W) (B₁.v480196 W) y := fun y hy =>
    (B₁.w224517.w584887 y).1 (w036615.w043260 hy)
  refine ⟨B₁.w224517, ⟨B₁.w252960.1, B₁.w208856.1.w590214⟩, ⟨B₁.w252960.2, B₁.w208856.2.w590214⟩, fun i hi y hy => ?_, ?_,
    fun y hy => w916795 y (split.v187697 hy)⟩
  · by_cases h : i ∈ s
    · exact w123209 y ((hy.mono (w773052 h)).on h₁.ge)
    · exact w916795 y (split.w334061 ((hy.mono (w773052 (by simp [h, hi]))).on h₂.ge))
  · rw [neg]
    exact w478944.box B₁.w224517 (w123209 _ B₁.w208856.2) (w916795 _ (split.w334061 B₂.w208856.2))

section Order
variable {Γ Δ Θ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] [AddCommGroup Δ] {x y x' y' : (w131897 → Γ) → W.M.F}
omit [W.IsDense] in
theorem w995287 (h : Le x y) (hx : ∀ E, w369767 E → x E = x' E) (hy : ∀ E, w369767 E → y E = y' E) : Le x' y' :=
  fun E E' hE => by
    obtain ⟨u, u', -⟩ := w250976.1 hE
    rw [← hx _ (w250976.1 (w082672 hE)).1, ← hx _ u, ← hy _ u', h E E' hE]
omit [W.IsDense] in
theorem w172352 (h : Le x y) {f : Δ → Γ} (hf : v527728 f) (add : ∀ a b, f (a + b) = f a + f b) :
    Le (fun E => x (f ∘ E)) fun E => y (f ∘ E) := fun E E' hE => by
  have := h _ _ (w536229 hE hf hf)
  simpa only [Function.comp_def, add] using this
omit [W.IsDense] [AddCommGroup Γ] [AddCommGroup Δ] in
theorem w598051 (h : w762319 x) {f : Δ → Γ} (hf : v527728 f) : w762319 fun E => x (f ∘ E) :=
  ⟨h.eqv.comp hf, fun _ hE => h.w252960 _ (hE.comp hf)⟩
omit [W.IsDense] in
theorem w926649 (h : Le x y) {E : w131897 → Γ} (hE : w369767 E) : w074979 0 x E id (y E) :=
  w405072.1 (v171196.1 h) E hE
theorem w503721 (hx : w762319 x) (hy : Eqv y) (hy' : Eqv y') (h : Le x y) : Le x fun E => y E ⊞₂ y' E :=
  v171196.2 (w405072.2 fun _ hE => (w926649 h hE).box hx (hy.v062926 hE) (hy'.v062926 hE))
theorem w411522 (hx : Eqv x) (h : Le x (w851296 W)) {E : w131897 → Γ} {Z : w131897 → Θ} (hE : w369767 E) (hi : Indep E Z) (κ : Θ → Γ) :
    w851296 W Z ⊞₂ x (fun ω => E ω + κ (Z ω)) = w851296 W Z ⊞₂ x E := by
  have := w548543 hx (ϱ := 1) (by simpa only [one_smul] using h) hE hi κ
  rwa [one_smul, w661912, w661912 (x E)] at this
end Order

end w357961.w080701.w368836
