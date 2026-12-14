module

public import P.M11015

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784

open Classical in
def w344779 (p : Prop) : ℚ := if p then 1 else 0

theorem w784055 {p : Prop} (h : p) : w344779 p = 1 := ite_eq_left h
theorem w656982 {p : Prop} (h : ¬p) : w344779 p = 0 := ite_eq_right h
theorem w154526 {p : Prop} : w344779 p ≠ 0 ↔ p := by simp [w344779]
theorem w184558 {p : Prop} {_ : Decidable p} (c : ℚ) : (if p then c else 0) = w344779 p * c := by
  by_cases h : p <;> simp [w344779, h]
theorem w171781 (p q : Prop) : w344779 (p ∧ q) = w344779 p * w344779 q := by
  by_cases h : p <;> by_cases h' : q <;> simp [w344779, h, h']
theorem w091010 {J : Type} [Fintype J] (p : J → Prop) : w344779 (∀ j, p j) = ∏ j, w344779 (p j) := by
  classical
  simp only [w344779, Fintype.prod_boole]
  congr
theorem w013819 {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) : ∑ j, w344779 (j = a) * f j = f a := by
  classical
  simp [w344779]
theorem w902014 {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) : ∑ j, w344779 (a = j) * f j = f a := by
  classical
  simp [w344779]

section kernels
variable {V V' W W' C : Type} {X : V → Type} {X' : V' → Type} {Y : W → Type} {Y' : W' → Type}
  {y : V → v297605} {y' : V' → v297605}

def w509897 (y : V → v297605) (y' : V' → v297605) (z : v297605) (K : (∀ v, X v) → (∀ v, X' v) → C) : Prop :=
  ∀ x₁ x₂ x₁' x₂', (∀ v, y v = z → x₁ v = x₂ v) → (∀ v, y' v = z → x₁' v = x₂' v) → K x₁ x₁' = K x₂ x₂'

def w240258 (X : V → Type) (X' : V' → Type) (y : V → v297605) (y' : V' → v297605) :
    Submonoid ((∀ v, X v) → (∀ v, X' v) → ℚ) := Submonoid.closure {K | ∃ z, w509897 y y' z K}

theorem w509897.v509008 {z : v297605} {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : w509897 y y' z K) : K ∈ w240258 X X' y y' :=
  Submonoid.subset_closure ⟨z, h⟩

theorem w118756 {K K' : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ w240258 X X' y y') (h' : K' ∈ w240258 X X' y y') :
    (fun x x' => K x x' * K' x x') ∈ w240258 X X' y y' := mul_mem h h'

theorem w346333 {J : Type} (s : Finset J) {K : J → (∀ v, X v) → (∀ v, X' v) → ℚ}
    (h : ∀ j ∈ s, K j ∈ w240258 X X' y y') : (fun x x' => ∏ j ∈ s, K j x x') ∈ w240258 X X' y y' := by
  have e : (fun x x' => ∏ j ∈ s, K j x x') = ∏ j ∈ s, K j := by
    funext x x'
    simp only [Finset.prod_apply]
  exact e ▸ prod_mem h

theorem w618816 (c : ℚ) : (fun _ _ => c) ∈ w240258 X X' y y' :=
  w509897.v509008 (z := 0) fun _ _ _ _ _ _ => rfl

theorem w801482 {J : Type} [Finite J] (z : J → v297605) (R : J → (∀ v, X v) → (∀ v, X' v) → Prop)
    (h : ∀ j, w509897 y y' (z j) (R j)) {P : (∀ v, X v) → (∀ v, X' v) → Prop}
    (hP : ∀ x x', P x x' ↔ ∀ j, R j x x') : (fun x x' => w344779 (P x x')) ∈ w240258 X X' y y' := by
  have := Fintype.ofFinite J
  simp only [hP, w091010]
  exact w346333 _ fun j _ => w509897.v509008 (z := z j) fun _ _ _ _ h₁ h₂ => by simp only [h j _ _ _ _ h₁ h₂]

theorem w948785 {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ w240258 X X' y y') {w : W → v297605} {w' : W' → v297605}
    (σ : v297605 → v297605) (φ : (∀ v, Y v) → ∀ v, X v) (φ' : (∀ v, Y' v) → ∀ v, X' v)
    (hφ : ∀ v x₁ x₂, (∀ u, w u = σ (y v) → x₁ u = x₂ u) → φ x₁ v = φ x₂ v)
    (hφ' : ∀ v x₁ x₂, (∀ u, w' u = σ (y' v) → x₁ u = x₂ u) → φ' x₁ v = φ' x₂ v) :
    (fun x x' => K (φ x) (φ' x')) ∈ w240258 Y Y' w w' := by
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact w509897.v509008 (z := σ z) fun _ _ _ _ h₁ h₂ =>
      hz _ _ _ _ (fun v w573381 => hφ v _ _ (w573381 ▸ h₁)) fun v w573381 => hφ' v _ _ (w573381 ▸ h₂)
  | one => exact one_mem _
  | mul K K' _ _ h h' => exact w118756 h h'

theorem w647242 {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ w240258 X X' y y') :
    (fun x' x => K x x') ∈ w240258 X' X y' y := by
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact w509897.v509008 (z := z) fun _ _ _ _ h₁ h₂ => hz _ _ _ _ h₂ h₁
  | one => exact one_mem _
  | mul K K' _ _ h h' => exact w118756 h h'

theorem w322012 {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ w240258 X X' y y') (Z : Finset v297605) {z₀ : v297605}
    (h₀ : z₀ ∈ Z) (hy : ∀ v, y v ∈ Z) (hy' : ∀ v, y' v ∈ Z) :
    ∃ A : v297605 → (∀ v, X v) → (∀ v, X' v) → ℚ, (∀ z, w509897 y y' z (A z)) ∧ ∀ x x', K x x' = ∏ z ∈ Z, A z x x' := by
  classical
  have single : ∀ K : (∀ v, X v) → (∀ v, X' v) → ℚ, ∀ z ∈ Z, w509897 y y' z K →
      ∃ A : v297605 → (∀ v, X v) → (∀ v, X' v) → ℚ, (∀ z, w509897 y y' z (A z)) ∧ ∀ x x', K x x' = ∏ z ∈ Z, A z x x' := by
    refine fun K z hz hK => ⟨fun z' x x' => if z' = z then K x x' else 1, fun z' _ _ _ _ h₁ h₂ => ?_, fun x x' => ?_⟩
    · beta_reduce
      split_ifs with e
      · exact hK _ _ _ _ (e ▸ h₁) (e ▸ h₂)
      · rfl
    · rw [prod_ite_eq', ite_eq_left hz]
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    by_cases w512847 : z ∈ Z
    · exact single K z w512847 hz
    · exact single K z₀ h₀ fun _ _ _ _ _ _ =>
        hz _ _ _ _ (fun v w573381 => absurd (w573381 ▸ hy v) w512847) fun v w573381 => absurd (w573381 ▸ hy' v) w512847
  | one => exact ⟨1, fun _ _ _ _ _ _ _ => rfl, fun _ _ => by simp⟩
  | mul K K' _ _ h h' =>
    obtain ⟨A, hA, e⟩ := h
    obtain ⟨A', hA', e'⟩ := h'
    refine ⟨A * A', fun z _ _ _ _ h₁ h₂ => ?_, fun x x' => ?_⟩
    · simp only [Pi.mul_apply, hA z _ _ _ _ h₁ h₂, hA' z _ _ _ _ h₁ h₂]
    · simp only [Pi.mul_apply, e, e', prod_mul_distrib]

theorem w060529 [Fintype V] [Fintype V'] {K : (∀ v, X v) → (∀ v, X' v) → ℚ} :
    K ∈ w240258 X X' y y' ↔ ∃ S : v324924 ℚ X X' y y', ∀ x x', K x x' = ∏ z, S.A z x x' := by
  classical
  constructor
  · intro h
    obtain ⟨A, hA, e⟩ := w322012 h (insert 0 (univ.image y ∪ univ.image y')) (mem_insert_self _ _)
      (fun v => by simp) fun v => by simp
    refine ⟨{ Z := (insert 0 (univ.image y ∪ univ.image y') : Finset v297605), place := Subtype.val
              p := fun v => ⟨y v, by simp⟩, p' := fun v => ⟨y' v, by simp⟩, hp := fun _ => rfl, hp' := fun _ => rfl
              A := fun z => A z
              loc := fun z _ _ _ _ h₁ h₂ => hA z _ _ _ _ (fun v w573381 => h₁ v (Subtype.ext w573381))
                fun v w573381 => h₂ v (Subtype.ext w573381) }, fun x x' => ?_⟩
    exact (e x x').trans (prod_coe_sort _ fun z => A z x x').symm
  · rintro ⟨S, hS⟩
    rw [show K = fun x x' => ∏ z, S.A z x x' from funext₂ hS]
    exact w346333 _ fun z _ => w509897.v509008 (z := S.place z) fun _ _ _ _ h₁ h₂ =>
      S.loc z _ _ _ _ (fun v w573381 => h₁ v (w573381 ▸ S.hp v)) fun v w573381 => h₂ v (w573381 ▸ S.hp' v)

theorem w527671 [Fintype V] [Fintype V'] [Fintype (∀ v, X' v)] {A : Type} (T : A → (∀ v, X v) → ℚ)
    (T' : A → (∀ v, X' v) → ℚ) (P : (∀ v, X v) → (∀ v, X' v) → Prop) :
    (∃ S : v324924 ℚ X X' y y', (∀ ω x, T ω x = ∑ x', (∏ z, S.A z x x') * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → P x x') ↔
    ∃ K ∈ w240258 X X' y y', (∀ ω x, T ω x = ∑ x', K x x' * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → K x x' ≠ 0 → P x x' := by
  constructor
  · rintro ⟨S, hT, hw⟩
    exact ⟨_, w060529.2 ⟨S, fun _ _ => rfl⟩, hT, fun ω x x' h h' =>
      hw ω x x' h fun z => prod_ne_zero_iff.1 h' z (mem_univ z)⟩
  · rintro ⟨K, hK, hT, hw⟩
    obtain ⟨S, hS⟩ := w060529.1 hK
    exact ⟨S, fun ω x => by simp only [← hS, hT], fun ω x x' h h' =>
      hw ω x x' h (hS x x' ▸ prod_ne_zero_iff.2 fun z _ => h' z)⟩

end kernels

theorem w930260.w025644 {a b : w930260} {K : (∀ v, a.X v) → (∀ v, b.X v) → ℚ} (hK : K ∈ w240258 a.X b.X a.y b.y)
    (hT : ∀ x, a.T x = ∑ x', K x x' * b.T x') (hw : ∀ x x', b.T x' ≠ 0 → K x x' ≠ 0 → a.v764731 x ≤ b.v764731 x') :
    a.v155653 b := by
  obtain ⟨S, h, h'⟩ := (w527671 (fun _ : Unit => a.T) (fun _ => b.T) fun x x' => a.v764731 x ≤ b.v764731 x').2
    ⟨K, hK, fun _ => hT, fun _ => hw⟩
  exact ⟨S, h (), h' ()⟩

theorem w930260.w671985.v915263 {a b : w930260} (h : a.w671985 b) (h0 : a.T ≠ 0) : b.T ≠ 0 := by
  induction h with
  | refl => exact h0
  | tail _ hs ih =>
    obtain ⟨S, hT, -⟩ := hs
    exact fun hc => ih (funext fun x => by simp [hT, hc])

theorem w930260.w380113 (F : Flat) (G : ℝ) {a b : w930260} (h : a.w671985 b) (h' : b.w671985 a) : a.ex F G = b.ex F G := by
  by_cases h0 : a.T = 0
  · have hb : b.T = 0 := not_not.1 fun hb => h'.v915263 hb h0
    simp only [w930260.ex, h0, hb, ite_true]
  · have hb := h.v915263 h0
    simp only [w930260.ex, h0, hb, ite_false, le_antisymm (h.w015842 F h0) (h'.w015842 F hb)]

theorem w334755 {P : Type} [Finite P] {α : P → Type 1} {r : ∀ p, α p → α p → Prop} (hr : ∀ p a, r p a a)
    {a b : ∀ p, α p} (h : ∀ p, Relation.ReflTransGen (r p) (a p) (b p)) :
    Relation.ReflTransGen (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p)) a b := by
  classical
  have := Fintype.ofFinite P
  suffices H : ∀ s : Finset P, Relation.ReflTransGen (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p)) a
      (s.piecewise b a) by simpa using H univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Relation.ReflTransGen.refl
  | insert p s hp ih =>
    refine ih.trans ?_
    have e : s.piecewise b a = Function.update (s.piecewise b a) p (a p) := by
      rw [← piecewise_eq_of_notMem s b a hp, Function.update_eq_self]
    rw [piecewise_insert, e, Function.update_idem]
    refine (h p).lift (Function.update (s.piecewise b a) p) fun c c' hc q => ?_
    by_cases hq : q = p
    · subst hq
      simpa using hc
    · simpa [Function.update_of_ne hq] using hr q _

end w357961.v174784
