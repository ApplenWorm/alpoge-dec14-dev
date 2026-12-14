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
theorem w918754 (Z : w131897 → Γ) (Z' : w131897 → Δ) : w704569 Z (v908891 Z Z') :=
  fun _ _ e => congrArg Prod.fst e
theorem w240671 (Z : w131897 → Γ) (Z' : w131897 → Δ) : w704569 Z' (v908891 Z Z') :=
  fun _ _ e => congrArg Prod.snd e
variable [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
theorem w879404 {E : w131897 → Γ} (h : w369767 E) {f : Γ → Δ} (hf : Function.Bijective f) : w369767 (f ∘ E) :=
  h.comp (w546029 (Equiv.ofBijective f hf))
theorem w536229 {E : w131897 → Γ} {E' : w131897 → Δ} (h : w369767 (v908891 E E')) {f : Γ → Γ'} {f' : Δ → Δ'}
    (hf : v527728 f) (hf' : v527728 f') : w369767 (v908891 (f ∘ E) (f' ∘ E')) := by
  obtain ⟨u, u', i⟩ := w250976.1 h
  exact w250976.2 ⟨u.comp hf, u'.comp hf', i.mono (w733382 f E) (w733382 f' E')⟩
theorem w082672 [AddCommGroup Γ] {E E' : w131897 → Γ} (h : w369767 (v908891 E E')) :
    w369767 (v908891 (fun ω => E ω + E' ω) E') := w879404 h (f := fun x => (x.1 + x.2, x.2))
    (Function.bijective_iff_has_inverse.2
      ⟨fun x => (x.1 - x.2, x.2), fun x => by simp, fun x => by simp⟩)
theorem w763413 {E : w131897 → Γ} (h : w369767 E) : ∃ B : w036615, B.Is E :=
  (w369767.w503276 h (w264918 Unit h.1).choose_spec.2.symm).imp fun _ hB => hB.1
end Var

variable {p : ℕ} [Fact p.Prime] {j : ℕ}
variable (p) in
def w697364 (s : Finset ℕ) {q : ℕ} (E : w131897 → ZMod q) : w131897 → s → ZMod p := fun ω i => w117678 p i (E ω)
theorem w770522 {x y : ZMod (p ^ j)} (h : ∀ i < j, w117678 p i x = w117678 p i y) : x = y :=
  (w510632 _).1 (funext fun i => h i i.2)
theorem w925359 {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    v040221 p i x = v040221 p i y ↔ ∀ l < i, w117678 p l x = w117678 p l y := by
  refine ⟨fun e l hl => ?_, fun h => w770522 fun l hl => ?_⟩
  · rw [← w480008 hl hi x, e, w480008 hl hi y]
  · rw [w480008 hl hi, w480008 hl hi]; exact h l hl
theorem w478109 {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    x.val / p ^ i = y.val / p ^ i ↔ ∀ l, i ≤ l → l < j → w117678 p l x = w117678 p l y := by
  have hp := (Fact.out : p.Prime).pos
  refine ⟨fun h l hl _ => by
    rw [← Nat.add_sub_cancel' hl]
    simp only [w117678, pow_add, ← Nat.div_div_eq_div_mul, h], fun h => ?_⟩
  have val : ∀ z : ZMod (p ^ j), ((z.val / p ^ i : ℕ) : ZMod (p ^ (j - i))).val = z.val / p ^ i :=
    fun z => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (pow_pos hp _)).2
      (by rw [← pow_add, Nat.sub_add_cancel hi]; exact z.val_lt))]
  rw [← val x, ← val y]
  refine congrArg ZMod.val (w770522 fun m hm => ?_)
  simpa only [w117678, val, Nat.div_div_eq_div_mul, ← pow_add] using h (i + m) (by omega) (by omega)
theorem w612643 {n : ℕ} (h : j ≤ n) (x : ZMod (p ^ (n + 1))) :
    v040221 p j (w467582 p n x) = w467582 p j (v040221 p (j + 1) x) := w770522 fun l hl => by
  rw [w480008 hl h, w935323, w935323, w480008 (by omega : l + 1 < j + 1) (by omega)]
variable {E : w131897 → ZMod (p ^ j)} {s t : Finset ℕ}
omit [Fact p.Prime] in
theorem w143986 {Γ : Type} {Z : w131897 → Γ} : w704569 (w697364 p s E) Z ↔
    ∀ ω ω', Z ω = Z ω' → ∀ i ∈ s, w117678 p i (E ω) = w117678 p i (E ω') :=
      ⟨fun h ω ω' e i hi => congrFun (h ω ω' e) ⟨i, hi⟩,
        fun h ω ω' e => funext fun i => h ω ω' e i i.2⟩
omit [Fact p.Prime] in
theorem w800284 {Γ : Type} {Z : w131897 → Γ}
    (h : ∀ ω ω', (∀ i ∈ s, w117678 p i (E ω) = w117678 p i (E ω')) → Z ω = Z ω') : w704569 Z (w697364 p s E) :=
      fun ω ω' e => h ω ω' fun i hi => congrFun e ⟨i, hi⟩
omit [Fact p.Prime] in
theorem w872262 (h : s ⊆ t) : w704569 (w697364 p s E) (w697364 p t E) :=
  w143986.2 fun _ _ e i hi => congrFun e ⟨i, h hi⟩
omit [Fact p.Prime] in
theorem w773052 {i : ℕ} (h : i ∈ s) : w704569 (w117678 p i ∘ E) (w697364 p s E) :=
  fun _ _ e => congrFun e ⟨i, h⟩
private theorem w433046 {x y : ZMod (p ^ j)} (h : ∀ i ∈ s, w117678 p i x = w117678 p i y)
    (h' : ∀ i ∈ Finset.range j \ s, w117678 p i x = w117678 p i y) : x = y :=
  w770522 fun i hi => if m : i ∈ s then h i m else h' i (by simp [m, hi])
theorem w775807 (hE : w369767 E) : w369767 fun ω (i : Fin j) => (w117678 p i ∘ E) ω :=
  w879404 hE (w510632 _)
theorem w143573 (hE : w369767 E) {i : ℕ} (hi : i < j) : w369767 (w117678 p i ∘ E) :=
  hE.comp (w898873 hi)
theorem w261625 (hE : w369767 E) (hs : s ⊆ Finset.range j) :
    w369767 (v908891 (w697364 p s E) (w697364 p (Finset.range j \ s) E)) := by
  refine w879404 hE (f :=
    fun x => (fun i : s => w117678 p i x, fun i : ↥(Finset.range j \ s) => w117678 p i x))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y e => w433046 (fun i hi => congrFun (congrArg Prod.fst e) ⟨i, hi⟩)
    fun i hi => congrFun (congrArg Prod.snd e) ⟨i, hi⟩, ?_⟩)
  have := Finset.card_le_card hs
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, ZMod.card,
    Finset.card_sdiff_of_subset hs, Finset.card_range, ← pow_add] at this ⊢
  rw [Nat.add_sub_cancel' this]
theorem w099685 (hE : w369767 E) (hs : s ⊆ Finset.range j) (ht : t ⊆ Finset.range j)
    (hd : Disjoint s t) :
    Indep (w697364 p s E) (w697364 p t E) :=
      ((w250976.1 (w261625 hE hs)).2.2).mono (fun _ _ e => e)
    (w872262 fun _ hl => Finset.mem_sdiff.2 ⟨ht hl, Finset.disjoint_right.1 hd hl⟩)
theorem w417161 (hE : w369767 E) {i l : ℕ} (hi : i < j) (hl : l < j) (h : i ≠ l) :
    Indep (w117678 p i ∘ E) (w117678 p l ∘ E) :=
  (w099685 hE (s := {i}) (t := {l}) (by simpa using hi) (by simpa using hl)
    (Finset.disjoint_singleton.2 h)).mono (w773052 (Finset.mem_singleton_self i))
    (w773052 (Finset.mem_singleton_self l))
variable {K : Type} [Field K] {W : w058570 K}
theorem w788366 {i : ℕ} (hi : i ≤ j) : w851296 W (v040221 p i ∘ E) = w851296 W (w697364 p (Finset.range i) E) :=
  w715882 (w800284 fun _ _ e => (w925359 hi).2 fun l hl => e l (Finset.mem_range.2 hl))
    (w143986.2 fun _ _ e l hl => (w925359 hi).1 e l (Finset.mem_range.1 hl))
theorem w807515 {i : ℕ} (hi : i ≤ j) :
    w851296 W (fun ω => (E ω).val / p ^ i) = w851296 W (w697364 p (Finset.range j \ Finset.range i) E) :=
      w715882 (w800284 fun _ _ e => (w478109 hi).2 fun l h h' => e l (by simp; omega))
    (w143986.2 fun _ _ e l hl => by
      simp at hl; exact (w478109 hi).1 e l (by omega) (by omega))
theorem w477284 (hE : w369767 E) {a : ℕ} (ha : a ∉ s) (hs : insert a s ⊆ Finset.range j) :
    w851296 W (w697364 p (insert a s) E) = w851296 W (w117678 p a ∘ E) ⊞₂ w851296 W (w697364 p s E) := by
  have ind : Indep (w117678 p a ∘ E) (w697364 p s E) :=
    (w099685 hE (s := {a}) (Finset.singleton_subset_iff.2 (hs (Finset.mem_insert_self a s)))
      ((Finset.subset_insert a s).trans hs) (Finset.disjoint_singleton_left.2 ha)).mono
      (w773052 (Finset.mem_singleton_self a)) (fun _ _ e => e)
  rw [← (w878789 ind).1]
  exact w715882 (w143986.2 fun _ _ e => Finset.forall_mem_insert _ _ _ |>.2
    ⟨congrArg Prod.fst e, fun l hl => congrFun (congrArg Prod.snd e) ⟨l, hl⟩⟩) fun _ _ e =>
    Prod.ext (w773052 (Finset.mem_insert_self a s) _ _ e)
      (w872262 (Finset.subset_insert a s) _ _ e)
omit [Fact p.Prime] in
theorem w703353 : w851296 W (w697364 p ∅ E) = 0 := by
  rw [show w697364 p ∅ E = fun _ => w697364 p ∅ E 0 from funext fun _ => Subsingleton.elim _ _, w246748]
theorem w981935 (hE : w369767 E) {𝒦 : Set W.M.F} (h : w848504 𝒦)
    (hd : ∀ i < j, w851296 W (w117678 p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : w851296 W (w697364 p s E) ∈ 𝒦 := by
  induction s using Finset.induction_on with
  | empty => exact w703353 (W := W) ▸ h.zero
  | insert a s ha ih =>
    rw [w477284 hE ha hs]
    exact h.box _ (hd a (Finset.mem_range.1 (hs (Finset.mem_insert_self a s))))
      _ (ih ((Finset.subset_insert a s).trans hs))
theorem w066704 (hE : w369767 E) {𝒦 : Set W.M.F} (h : w062227 𝒦)
    (hd : ∀ i < j, w851296 W (w117678 p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : w851296 W (w697364 p s E) = w381257 s fun i => w851296 W (w117678 p i ∘ E) := by
  induction s using Finset.induction_on with
  | empty => rw [w703353]; simp [w381257]
  | insert a s ha ih =>
    have mem : ∀ l ∈ insert a s, w851296 W (w117678 p l ∘ E) ∈ 𝒦 := fun l hl =>
      hd l (Finset.mem_range.1 (hs hl))
    rw [w477284 hE ha hs, w665105 h ha mem, ih ((Finset.subset_insert a s).trans hs)]
theorem w982088 : w851296 W E = w851296 W (w697364 p (Finset.range j) E) :=
  w715882 (w800284 fun _ _ e => w770522 fun l hl => e l (Finset.mem_range.2 hl))
    (w143986.2 fun _ _ e _ _ => congrArg _ e)
theorem w097402 (hE : w369767 E) {B : w036615} (hB : B.Is E) (hs : s ⊆ Finset.range j) :
    ∃ B₁ B₂, B.v265048 B₁ B₂ ∧ B₁.Is (w697364 p s E) ∧ B₂.Is (w697364 p (Finset.range j \ s) E) := by
  refine w036615.w528022 ((Setoid.ext fun ω ω' => ?_).trans hB) (w261625 hE hs)
  exact ⟨fun e => w433046 (fun i hi => congrFun (congrArg Prod.fst e) ⟨i, hi⟩)
    fun i hi => congrFun (congrArg Prod.snd e) ⟨i, hi⟩,
    fun e => Prod.ext (funext fun i => congrArg (w117678 p (i : ℕ)) e)
    (funext fun i => congrArg (w117678 p (i : ℕ)) e)⟩
variable [W.IsDense]
theorem w669390 (hE : w369767 E) :
    ∃ 𝒦 : Set W.M.F, w062227 𝒦 ∧ ∀ i < j, w851296 W (w117678 p i ∘ E) ∈ 𝒦 := by
  obtain ⟨𝒦, w209780, hx, -⟩ := w525773 (W := W) (w834876.1 (w775807 hE)).2
    fun _ => ⟨w386961 (hE.1.comp _), w866599 (hE.1.comp _)⟩
  exact ⟨𝒦, w209780, fun i hi => hx ⟨i, hi⟩⟩
theorem w650511 (hE : w369767 E) {B : w036615} (hB : B.Is E) (hs : s ⊆ Finset.range j) {n n' : W.M.F}
    (hn : n = w851296 W (w697364 p s E)) (hn' : n' = w851296 W (w697364 p (Finset.range j \ s) E) ⊞₂ B.v480196 W) :
    n ⊞₂ n' = 0 ∧ (w521195 n ∧ w748083 n) ∧ (w521195 n' ∧ w748083 n') ∧
      (∀ i < j, ∀ y, v050344 (w117678 p i ∘ E) y → w478944 n n' y) ∧
      w478944 n n' (B.v480196 W) ∧ ∀ y, B.w932892 W y → w478944 n n' y := by
  obtain ⟨B₁, B₂, sp, h₁, h₂⟩ := w097402 hE hB hs
  obtain ⟨-, w509085, w068876⟩ := sp.w076362 (W := W)
  subst hn hn'
  rw [← h₁.top, ← h₂.top, ← w068876]
  have par : ∀ y, B₁.w662836 y ∨ B₁.w932892 W y → w478944 (B₁.top W) (B₁.v480196 W) y := fun y hy =>
    (B₁.w224517.w584887 y).1 (hy.elim w036615.w626181 w036615.w043260)
  refine ⟨B₁.w224517, ⟨B₁.w252960.1, B₁.w208856.1.w590214⟩, ⟨B₁.w252960.2, B₁.w208856.2.w590214⟩,
    fun i hi y hy => par y ?_, ?_,
    fun y hy => par y (.inr (sp.v187697 hy))⟩
  · by_cases h : i ∈ s
    · exact .inl ((hy.mono (w773052 h)).on h₁.ge)
    · exact .inr (sp.w334061 ((hy.mono (w773052 (by simp [h, hi]))).on h₂.ge))
  · rw [w509085]
    exact w478944.box B₁.w224517 (par _ (.inl B₁.w208856.2)) (par _ (.inr (sp.w334061 B₂.w208856.2)))

section Order
variable {Γ Δ Θ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] [AddCommGroup Δ]
  {x y x' y' : (w131897 → Γ) → W.M.F}
omit [W.IsDense] in
theorem w995287 (h : Le x y) (hx : ∀ E, w369767 E → x E = x' E) (hy : ∀ E, w369767 E → y E = y' E) :
    Le x' y' :=
  fun E E' hu => by
  rw [← hx _ (w063112.w812984 (w082672 hu)), ← hy _ (w063112.w949131 hu),
    ← hx _ (w063112.w812984 hu)]
  exact h E E' hu
omit [W.IsDense] in
theorem w172352 (h : Le x y) {f : Δ → Γ} (hf : v527728 f) (add : ∀ a b, f (a + b) = f a + f b) :
    Le (fun E => x (f ∘ E)) fun E => y (f ∘ E) := fun _ _ hu => by
  simpa only [Function.comp_def, add] using h _ _ (w536229 hu hf hf)
omit [W.IsDense] [AddCommGroup Γ] [AddCommGroup Δ] in
theorem w598051 (h : w762319 x) {f : Δ → Γ} (hf : v527728 f) : w762319 fun E => x (f ∘ E) :=
  ⟨h.eqv.comp hf, fun _ hE => h.w252960 _ (hE.comp hf)⟩
omit [W.IsDense] in
theorem w926649 (h : Le x y) {E : w131897 → Γ} (hE : w369767 E) : w074979 0 x E id (y E) :=
  fun E' w745764 hi => (dist_eq_zero.2 (h E' E (w250976.2 ⟨w745764, hE, hi⟩))).le
theorem w503721 (hx : w762319 x) (hy : Eqv y) (hy' : Eqv y') (h : Le x y) : Le x fun E => y E ⊞₂ y' E :=
  v171196.2 (w405072.2 fun E' w745764 =>
    (w405072.1 (v171196.1 h) E' w745764).box hx (hy.v062926 w745764) (hy'.v062926 w745764))
theorem w411522 (hx : Eqv x) (h : Le x (w851296 W)) {E : w131897 → Γ} {Z : w131897 → Θ} (hE : w369767 E)
    (hi : Indep E Z) (κ : Θ → Γ) :
    w851296 W Z ⊞₂ x (fun ω => E ω + κ (Z ω)) = w851296 W Z ⊞₂ x E := by
  have loc := hi.2.1
  have w499923 : w074979 0 (w851296 W) Z κ (w851296 W Z) := fun E' w745764 hi' => by
    have ind : Indep (fun ω => E' ω + κ (Z ω)) Z :=
      (Indep.w381272 w745764 hi' fun z => Equiv.addRight (κ z)).2
    refine (dist_eq_zero.2 ?_).le
    rw [← (w878789 ind).1, ← (w878789 hi').1]
    refine w715882 (w733382 (fun v => (v.1 + κ v.2, v.2)) (v908891 E' Z)) fun _ _ e => ?_
    simp only [Prod.mk.injEq] at e ⊢
    simpa [e.2] using e
  have := dist_le_zero.1 (w062698 hx w236607 h loc (w866599 loc) w499923 E hE hi)
  rw [w661912, this, w661912]
end Order

end w357961.w080701.w368836
