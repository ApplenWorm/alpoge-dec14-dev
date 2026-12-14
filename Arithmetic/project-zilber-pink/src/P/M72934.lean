module

public import P.M11015

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784

open Classical in
def w344779 (p : Prop) : ℚ := if p then 1 else 0

theorem w784055 {p : Prop} (h : p) : w344779 p = 1 := by simp [w344779, h]
theorem w656982 {p : Prop} (h : ¬p) : w344779 p = 0 := by simp [w344779, h]
theorem w154526 {p : Prop} : w344779 p ≠ 0 ↔ p := by
  by_cases h : p <;> simp [w344779, h]
theorem w184558 {p : Prop} {_ : Decidable p} (c : ℚ) :
    (if p then c else 0) = w344779 p * c := by
  by_cases h : p <;> simp [w344779, h]
theorem w171781 (p q : Prop) : w344779 (p ∧ q) = w344779 p * w344779 q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [w344779, hp, hq]
theorem w091010 {J : Type} [Fintype J] (p : J → Prop) : w344779 (∀ j, p j) = ∏ j, w344779 (p j) := by
  by_cases h : ∀ j, p j
  · simp [w784055 h, w784055 (h _)]
  · obtain ⟨j, hj⟩ := not_forall.1 h
    rw [w656982 h, Finset.prod_eq_zero (mem_univ j) (w656982 hj)]
theorem w013819 {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) :
    ∑ j, w344779 (j = a) * f j = f a := by
  rw [Finset.sum_eq_single a (fun j _ hj => by rw [w656982 hj, zero_mul]) (by simp),
    w784055 rfl, one_mul]
theorem w902014 {J : Type} {_ : Fintype J} (a : J) (f : J → ℚ) :
    ∑ j, w344779 (a = j) * f j = f a := by
  rw [Finset.sum_eq_single a (fun j _ hj => by rw [w656982 (Ne.symm hj), zero_mul]) (by simp),
    w784055 rfl, one_mul]

section kernels
variable {V V' W W' C : Type} {X : V → Type} {X' : V' → Type} {Y : W → Type} {Y' : W' → Type}
  {y : V → v297605} {y' : V' → v297605}

def w509897 (y : V → v297605) (y' : V' → v297605) (z : v297605) (K : (∀ v, X v) → (∀ v, X' v) → C) : Prop :=
  ∀ x₁ x₂ x₁' x₂', (∀ v, y v = z → x₁ v = x₂ v) → (∀ v, y' v = z → x₁' v = x₂' v) →
    K x₁ x₁' = K x₂ x₂'

def w240258 (X : V → Type) (X' : V' → Type) (y : V → v297605) (y' : V' → v297605) :
    Submonoid ((∀ v, X v) → (∀ v, X' v) → ℚ) := Submonoid.closure {K | ∃ z, w509897 y y' z K}

theorem w509897.v509008 {z : v297605} {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : w509897 y y' z K) :
    K ∈ w240258 X X' y y' :=
  Submonoid.subset_closure ⟨z, h⟩

theorem w118756 {K K' : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ w240258 X X' y y')
    (h' : K' ∈ w240258 X X' y y') : (fun x x' => K x x' * K' x x') ∈ w240258 X X' y y' :=
  Submonoid.mul_mem _ h h'

theorem w346333 {J : Type} (s : Finset J) {K : J → (∀ v, X v) → (∀ v, X' v) → ℚ}
    (h : ∀ j ∈ s, K j ∈ w240258 X X' y y') : (fun x x' => ∏ j ∈ s, K j x x') ∈ w240258 X X' y y' := by
  rw [show (fun x x' => ∏ j ∈ s, K j x x') = ∏ j ∈ s, K j by funext; simp [Finset.prod_apply]]
  exact Submonoid.prod_mem _ h

theorem w618816 (c : ℚ) : (fun _ _ => c) ∈ w240258 X X' y y' :=
  w509897.v509008 (z := 0) fun _ _ _ _ _ _ => rfl

theorem w801482 {J : Type} [Finite J] (z : J → v297605) (R : J → (∀ v, X v) → (∀ v, X' v) → Prop)
    (h : ∀ j, w509897 y y' (z j) (R j)) {P : (∀ v, X v) → (∀ v, X' v) → Prop}
    (hP : ∀ x x', P x x' ↔ ∀ j, R j x x') : (fun x x' => w344779 (P x x')) ∈ w240258 X X' y y' := by
  have := Fintype.ofFinite J
  rw [show (fun x x' => w344779 (P x x')) = fun x x' => ∏ j ∈ univ, w344779 (R j x x') by
    funext x x'; rw [← w091010, hP]]
  exact w346333 _ fun j _ =>
    w509897.v509008 fun x₁ x₂ x₁' x₂' h₁ h₂ => congrArg w344779 (h j x₁ x₂ x₁' x₂' h₁ h₂)

theorem w948785 {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ w240258 X X' y y')
    {w : W → v297605} {w' : W' → v297605}
    (σ : v297605 → v297605) (φ : (∀ v, Y v) → ∀ v, X v) (φ' : (∀ v, Y' v) → ∀ v, X' v)
    (hφ : ∀ v x₁ x₂, (∀ u, w u = σ (y v) → x₁ u = x₂ u) → φ x₁ v = φ x₂ v)
    (hφ' : ∀ v x₁ x₂, (∀ u, w' u = σ (y' v) → x₁ u = x₂ u) → φ' x₁ v = φ' x₂ v) :
    (fun x x' => K (φ x) (φ' x')) ∈ w240258 Y Y' w w' := by
  unfold w240258 at h
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact w509897.v509008 (z := σ z) fun x₁ x₂ x₁' x₂' h₁ h₂ => hz _ _ _ _
      (fun v w573381 => hφ v x₁ x₂ fun u hu => h₁ u (by rw [hu, w573381]))
      (fun v w573381 => hφ' v x₁' x₂' fun u hu => h₂ u (by rw [hu, w573381]))
  | one => exact w618816 1
  | mul K K' _ _ ih ih' => exact w118756 ih ih'

theorem w647242 {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ w240258 X X' y y') :
    (fun x' x => K x x') ∈ w240258 X' X y' y := by
  unfold w240258 at h
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    exact w509897.v509008 (z := z) fun x₁ x₂ x₁' x₂' h₁ h₂ => hz _ _ _ _ h₂ h₁
  | one => exact w618816 1
  | mul K K' _ _ ih ih' => exact w118756 ih ih'

theorem w322012 {K : (∀ v, X v) → (∀ v, X' v) → ℚ} (h : K ∈ w240258 X X' y y')
    (Z : Finset v297605) {z₀ : v297605} (h₀ : z₀ ∈ Z) (hy : ∀ v, y v ∈ Z) (hy' : ∀ v, y' v ∈ Z) :
    ∃ A : v297605 → (∀ v, X v) → (∀ v, X' v) → ℚ, (∀ z, w509897 y y' z (A z)) ∧
      ∀ x x', K x x' = ∏ z ∈ Z, A z x x' := by
  classical
  unfold w240258 at h
  induction h using Submonoid.closure_induction with
  | mem K hK =>
    obtain ⟨z, hz⟩ := hK
    obtain ⟨z₁, hz₁, hK⟩ : ∃ z₁ ∈ Z, w509897 y y' z₁ K := by
      by_cases w023101 : z ∈ Z
      · exact ⟨z, w023101, hz⟩
      · exact ⟨z₀, h₀, fun _ _ _ _ _ _ => hz _ _ _ _ (fun v w573381 => absurd (w573381 ▸ hy v) w023101)
          fun v w573381 => absurd (w573381 ▸ hy' v) w023101⟩
    refine ⟨fun z x x' => if z = z₁ then K x x' else 1, fun z => ?_, fun x x' => ?_⟩
    · by_cases e : z = z₁
      · subst e
        exact fun x₁ x₂ x₁' x₂' h₁ h₂ => by simpa using hK _ _ _ _ h₁ h₂
      · exact fun _ _ _ _ _ _ => by simp [e]
    · simp [Finset.prod_ite_eq', hz₁]
  | one => exact ⟨fun _ _ _ => 1, fun _ _ _ _ _ _ _ => rfl, fun _ _ => by simp⟩
  | mul K K' _ _ ih ih' =>
    obtain ⟨A, hA, hK⟩ := ih
    obtain ⟨A', hA', hK'⟩ := ih'
    refine ⟨fun z x x' => A z x x' * A' z x x', fun z x₁ x₂ x₁' x₂' h₁ h₂ => ?_, fun x x' => ?_⟩
    · simp only [hA z _ _ _ _ h₁ h₂, hA' z _ _ _ _ h₁ h₂]
    · simp [hK, hK', Finset.prod_mul_distrib]

theorem w060529 [Fintype V] [Fintype V'] {K : (∀ v, X v) → (∀ v, X' v) → ℚ} :
    K ∈ w240258 X X' y y' ↔ ∃ S : v324924 ℚ X X' y y', ∀ x x', K x x' = ∏ z, S.A z x x' := by
  classical
  constructor
  · intro h
    set w381933 : Finset v297605 := insert 0 (univ.image y ∪ univ.image y')
    obtain ⟨A, hA, hK⟩ := w322012 h w381933 (mem_insert_self _ _) (fun v => by simp [w381933])
      (fun v => by simp [w381933])
    refine ⟨v324924.mk {z // z ∈ w381933} Subtype.val (fun v => ⟨y v, by simp [w381933]⟩)
      (fun v => ⟨y' v, by simp [w381933]⟩) (fun _ => rfl) (fun _ => rfl) (fun z => A z.1)
      (fun z x₁ x₂ x₁' x₂' h₁ h₂ => hA z.1 _ _ _ _ (fun v w573381 => h₁ v (Subtype.ext w573381))
        (fun v w573381 => h₂ v (Subtype.ext w573381))), fun x x' => ?_⟩
    rw [hK x x', ← Finset.prod_coe_sort]
  · rintro ⟨S, hS⟩
    rw [show K = fun x x' => ∏ z ∈ univ, S.A z x x' from funext₂ hS]
    exact w346333 _ fun z _ => w509897.v509008 (z := S.place z) fun x₁ x₂ x₁' x₂' h₁ h₂ =>
      S.loc z _ _ _ _ (fun v w573381 => h₁ v ((S.hp v).trans (congrArg S.place w573381)))
        (fun v w573381 => h₂ v ((S.hp' v).trans (congrArg S.place w573381)))

theorem w527671 [Fintype V] [Fintype V'] [Fintype (∀ v, X' v)] {A : Type}
    (T : A → (∀ v, X v) → ℚ) (T' : A → (∀ v, X' v) → ℚ) (P : (∀ v, X v) → (∀ v, X' v) → Prop) :
    (∃ S : v324924 ℚ X X' y y', (∀ ω x, T ω x = ∑ x', (∏ z, S.A z x x') * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → (∀ z, S.A z x x' ≠ 0) → P x x') ↔
    ∃ K ∈ w240258 X X' y y', (∀ ω x, T ω x = ∑ x', K x x' * T' ω x') ∧
      ∀ ω x x', T' ω x' ≠ 0 → K x x' ≠ 0 → P x x' := by
  constructor
  · rintro ⟨S, hT, hw⟩
    exact ⟨fun x x' => ∏ z, S.A z x x', w060529.2 ⟨S, fun _ _ => rfl⟩, hT,
      fun ω x x' h0 hK => hw ω x x' h0 fun z => Finset.prod_ne_zero_iff.1 hK z (mem_univ z)⟩
  · rintro ⟨K, hK, hT, hw⟩
    obtain ⟨S, hS⟩ := w060529.1 hK
    refine ⟨S, fun ω x => by rw [hT]; simp only [hS], fun ω x x' h0 hA => hw ω x x' h0 ?_⟩
    rw [hS]
    exact Finset.prod_ne_zero_iff.2 fun z _ => hA z

end kernels

theorem w930260.w025644 {a b : w930260} {K : (∀ v, a.X v) → (∀ v, b.X v) → ℚ}
    (hK : K ∈ w240258 a.X b.X a.y b.y) (hT : ∀ x, a.T x = ∑ x', K x x' * b.T x')
    (hw : ∀ x x', b.T x' ≠ 0 → K x x' ≠ 0 → a.v764731 x ≤ b.v764731 x') : a.v155653 b := by
  obtain ⟨S, hS, hw'⟩ := (w527671 (A := Unit) (fun _ => a.T) (fun _ => b.T)
    fun x x' => a.v764731 x ≤ b.v764731 x').2 ⟨K, hK, fun _ => hT, fun _ => hw⟩
  exact ⟨S, hS (), hw' ()⟩

theorem w930260.w671985.v915263 {a b : w930260} (h : a.w671985 b) (h0 : a.T ≠ 0) : b.T ≠ 0 := by
  change Relation.ReflTransGen w930260.v155653 a b at h
  induction h with
  | refl => exact h0
  | tail _ hs ih =>
    obtain ⟨S, hS, -⟩ := hs
    intro hc
    apply ih
    funext x
    simp [hS x, hc]

theorem w930260.w380113 (F : Flat) (G : ℝ) {a b : w930260} (h : a.w671985 b) (h' : b.w671985 a) :
    a.ex F G = b.ex F G := by
  by_cases h0 : a.T = 0
  · have hb : b.T = 0 := by_contra fun hb => h'.v915263 hb h0
    simp [w930260.ex, h0, hb]
  · have hb := h.v915263 h0
    simp [w930260.ex, h0, hb, le_antisymm (w930260.w671985.w015842 F h h0) (w930260.w671985.w015842 F h' hb)]

theorem w334755 {P : Type} [Finite P] {α : P → Type 1} {r : ∀ p, α p → α p → Prop}
    (hr : ∀ p a, r p a a) {a b : ∀ p, α p} (h : ∀ p, Relation.ReflTransGen (r p) (a p) (b p)) :
    Relation.ReflTransGen (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p)) a b := by
  classical
  have := Fintype.ofFinite P
  suffices H : ∀ s : Finset P, Relation.ReflTransGen (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p))
      a (s.piecewise b a) by simpa using H univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using Relation.ReflTransGen.refl
  | @insert p s hp ih =>
    rw [Finset.piecewise_insert]
    refine ih.trans ?_
    have hc : s.piecewise b a p = a p := Finset.piecewise_eq_of_notMem _ _ _ hp
    have key : ∀ t, Relation.ReflTransGen (r p) (a p) t → Relation.ReflTransGen
        (fun a b : ∀ p, α p => ∀ p, r p (a p) (b p)) (s.piecewise b a)
        (Function.update (s.piecewise b a) p t) := by
      intro t ht
      induction ht with
      | refl => rw [← hc, Function.update_eq_self]
      | tail _ hst ih =>
        refine ih.tail fun q => ?_
        by_cases hq : q = p
        · subst hq; simpa using hst
        · simpa [Function.update_of_ne hq] using hr q _
    exact key _ (h p)

end w357961.v174784
