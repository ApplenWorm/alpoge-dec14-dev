module

public import P.M22871

@[expose] public section

open Finset Filter Topology

namespace w357961

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {R : Subring ℚ}

def w716417 (R : Subring ℚ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ A : ∀ v, X v → Y v → ℚ, (∀ v x y, A v x y ∈ R) ∧ S = w488702 A T

theorem w535219 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} : v949032 S T ↔ w716417 ⊤ S T :=
  ⟨fun ⟨A, h⟩ => ⟨A, fun _ _ _ => Subring.mem_top _, funext h⟩, fun ⟨A, _, h⟩ => ⟨A, congrFun h⟩⟩

theorem w702957 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} : w356815 S T ↔ w716417 ⊥ S T := by
  refine ⟨fun ⟨A, h⟩ => ⟨fun v a b => A v a b, fun _ _ _ => intCast_mem _ _, funext h⟩,
    fun ⟨A, hA, h⟩ => ?_⟩
  choose B hB using fun v x y => Subring.mem_bot.1 (hA v x y)
  exact ⟨B, fun x => by simp only [h, hB]⟩

theorem w055783 {T : (∀ v, X v) → ℚ} : Integral T ↔ ∀ x, T x ∈ (⊥ : Subring ℚ) :=
  forall_congr' fun _ => by rw [Subring.mem_bot]; exact exists_congr fun _ => eq_comm

theorem w021805 {p : Prop} [Decidable p] {a b : ℚ} (ha : a ∈ R) (hb : b ∈ R) :
    (if p then a else b) ∈ R := by
  split_ifs <;> assumption

namespace w716417

variable [∀ v, Fintype (X v)]

protected theorem trans {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}
    (h : w716417 R S T) (h' : w716417 R T U) : w716417 R S U := by
  obtain ⟨⟨A, hA, rfl⟩, ⟨B, hB, rfl⟩⟩ := And.intro h h'
  exact ⟨_, fun v x z => sum_mem fun y _ => mul_mem (hA v x y) (hB v y z), w700064 A B U⟩

protected theorem v121055 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (a : ∀ v, X v → ℚ)
    (ha : ∀ v x, a v x ∈ R) (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = (∏ v, a v (x v)) * T fun v => g v (x v)) : w716417 R S T := by
  classical
  exact ⟨fun v x y => if y = g v x then a v x else 0,
    fun v x _ => w021805 (ha v x) R.zero_mem,
    funext fun x => (h x).trans (w713528 a g T x).symm⟩

theorem sub' {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (g : ∀ v, X v → Y v)
    (h : ∀ x, S x = T fun v => g v (x v)) : w716417 R S T :=
  w716417.v121055 (fun _ _ => 1) (fun _ _ => R.one_mem) g fun x => by simp [h x]

theorem v973109 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (e : ∀ v, Y v → X v)
    (he : ∀ v, Function.Injective (e v)) (h : ∀ y, S (fun v => e v (y v)) = T y)
    (h0 : ∀ x, S x ≠ 0 → ∀ v, x v ∈ Set.range (e v)) : w716417 R S T := by
  obtain ⟨A, hA, hS⟩ : w716417 R S S := sub' (fun _ x => x) fun _ => rfl
  exact ⟨_, fun v x y => hA v x (e v y),
    hS.trans ((w153710 A e he h0).trans (congrArg _ (funext h)))⟩

protected theorem w595371 {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : w716417 R S T)
    (h' : w716417 R S' T') : w716417 R (w595371 S S') (w595371 T T') := by
  obtain ⟨⟨A, hA, rfl⟩, ⟨B, hB, rfl⟩⟩ := And.intro h h'
  exact ⟨_, fun v x y => mul_mem (hA v x.1 y.1) (hB v x.2 y.2), w521218 A B T T'⟩

protected theorem w127807 {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type}
    [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ}
    (h : ∀ i, w716417 R (S i) (T i)) : w716417 R (w127807 S) (w127807 T) := by
  choose A hA hS using h
  exact ⟨_, fun v x y => prod_mem fun i _ => hA i v (x i) (y i),
    (congrArg w127807 (funext hS)).trans (w967469 A T)⟩

protected theorem push [Fintype V'] [DecidableEq V'] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : w716417 R S T) (f : V → V') : w716417 R (push f S) (push f T) := by
  classical
  obtain ⟨A, hA, rfl⟩ := h
  by_cases hT : T = 0
  · exact ⟨0, fun _ _ _ => R.zero_mem, funext fun z => by simp [hT, push, w488702]⟩
  obtain ⟨y₀, -⟩ := Function.ne_iff.1 hT
  let φ : (∀ v, Y v) → V' → ∀ v, Y v := fun y v' v => if f v = v' then y v else y₀ v
  have hφ : ∀ y v, φ y (f v) v = y v := fun _ _ => if_pos rfl
  refine ⟨fun v' x y => ∏ v, if f v = v' then A v (x v) (y v) else if y v = y₀ v then 1 else 0,
    fun v' x y => prod_mem fun v _ => by split_ifs <;> simp [hA], funext fun z => ?_⟩
  rw [w245127 _ _ z φ (fun y y' hy => funext fun v => by
    simpa [hφ] using congrFun (congrFun hy (f v)) v) fun w hw _ => ?supp]
  · refine sum_congr rfl fun y _ => ?_
    rw [Finset.prod_comm]
    refine congr_arg₂ _ (prod_congr rfl fun v _ => ?_) (congrArg T (funext (hφ y)).symm)
    rw [Fintype.prod_eq_single (f v) fun v' hv' => by simp [φ, Ne.symm hv'], if_pos rfl, hφ]
  case supp =>
    refine ⟨fun v => w (f v) v, funext fun v' => funext fun v => ?_⟩
    dsimp only [φ]
    split_ifs with w573381
    · subst w573381; rfl
    by_contra w713276
    exact prod_ne_zero_iff.1 (hw v') v (mem_univ v) (by simp [w573381, Ne.symm w713276])

theorem v509008 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h : w716417 R S T) (hT : ∀ y, T y ∈ R)
    (x) : S x ∈ R := by
  obtain ⟨A, hA, rfl⟩ := h
  exact sum_mem fun y _ => mul_mem (prod_mem fun v _ => hA _ _ _) (hT y)

theorem w482530 {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type}
    [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ}
    (h : ∀ i, w716417 R (S i) (T i)) : w716417 R (∑ i, S i) (w264436 T) := by
  choose A hA hS using h
  refine ⟨_, fun v x z => hA z.1 v x z.2, ?_⟩
  rw [w332335]
  exact sum_congr rfl fun i _ => hS i

theorem w389757 [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] (T : (∀ v, Y v) → ℚ) :
    w716417 R (w264436 (X := fun _ : ι => Y) fun _ => T) (w357961.w595371 (w472680 (A := ι) univ) T) := by
  refine sub' (fun _ z => (z.1, z.2)) fun z => ?_
  simp only [w357961.w595371, w472680]
  split_ifs with hz
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    have hzi : z = fun v => ⟨(z v₀).1, (z v).2⟩ :=
      funext fun v => Sigma.ext (hz v (mem_univ _) v₀ (mem_univ _)) HEq.rfl
    rw [hzi, w492503, one_mul]
  rw [zero_mul]
  by_contra w713276
  obtain ⟨i, x, rfl⟩ := w321852 w713276
  exact hz fun _ _ _ _ => rfl

protected theorem v078602 [Nonempty V] {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : ∀ i, w716417 R (S i) T) :
    w716417 R (∑ i, S i) (w357961.w595371 (w472680 (A := ι) univ) T) :=
  (w482530 h).trans (w389757 T)

theorem w216074 {A : Type} [Fintype A] (u : V) (a : X u → A → ℚ) (ha : ∀ x t, a x t ∈ R)
    (G : A → (∀ v, X v) → ℚ) : w716417 R (fun z => ∑ t, a (z u) t * G t z) (w795022 u G) := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨t₀⟩⟩
  · have : IsEmpty (∀ v, X v × A) := ⟨fun y => isEmptyElim (y u).2⟩
    exact ⟨0, fun _ _ _ => R.zero_mem, funext fun z => by simp [w488702]⟩
  refine ⟨fun v x y => if y.1 = x then
      if h : v = u then a (h ▸ x) y.2 else if y.2 = t₀ then 1 else 0 else 0,
    fun v x y => by dsimp only; split_ifs <;> simp [ha], funext fun z => ?_⟩
  let φ : A → ∀ v, X v × A := fun t v => (z v, if v = u then t else t₀)
  rw [w245127 _ _ z φ (fun t t' h => by
    simpa [φ] using congrArg Prod.snd (congrFun h u)) fun y hy _ => ?supp]
  · refine sum_congr rfl fun t _ => ?_
    rw [Fintype.prod_eq_single u fun v w573381 => by simp [φ, w573381]]
    simp [φ, w795022]
  case supp =>
    refine ⟨(y u).2, funext fun v => Prod.ext ?_ ?_⟩
    · dsimp only [φ]
      by_contra w713276
      exact hy v (by simp [Ne.symm w713276])
    dsimp only [φ]
    split_ifs with hvu
    · subst hvu; rfl
    by_contra w713276
    exact hy v (by simp [hvu, Ne.symm w713276])

end w716417

end w357961
