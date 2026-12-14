module

public import P.M96691

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w283413
set_option linter.unusedSectionVars false
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
  {D : w974874 B}

theorem w502882 (t : w771790 D Z' W') {S : w889322 B Z' W' V X'} {T : w889322 B Z W V X} (e : Z' ≃ Z)
    (k : W' → W) (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v)) :
    ∃ t' : w771790 D Z W, (∀ b, t'.v125779 b = t.v125779 b) ∧ (∀ i, t'.w542240 i = t.w542240 i) ∧
      v949032 (t.w088085 S) (t'.w088085 T) := by
  let t' : w771790 D Z W :=
    { w084172 := t.w084172, w806956 := t.w806956, Dc := t.Dc, η := t.η
      u := fun b l z => k (t.u b l (e.symm z))
      θ := fun b l z => t.θ b l (e.symm z) }
  let r : ∀ p, w933840 X' t.w430632 p → w933840 X t'.w430632 p := fun p => match p with
    | .inl v => g v
    | .inr _ => id
  refine ⟨t', fun _ => rfl, fun _ => rfl, v949032.sub' r fun x => ?_⟩
  refine sum_congr rfl fun l _ => if_congr Iff.rfl (congrArg _ ?_) rfl
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun z => ?_
  simp only [h, t', r, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply]
  rfl

variable {w084172 w806956 : Type} {Dc : D.J → Type} [Fintype w084172] [Nonempty w084172] [Fintype w806956] [Nonempty w806956]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)] {n : ℕ}

def v169393 (l : B → Fin n → w084172) (x : ∀ p, Fin n → w701001 D w084172 w806956 Dc X p) : ∀ p, Fin n → w701001 D w084172 w806956 Dc X p
  | .inl p => x (.inl p)
  | .inr j => fun i => (l (D.w860584 j) i, x (.inl (.inr (.inr (.inl j)))) i, x (.inl (.inr (.inr (.inr j)))) i)

open Classical in
theorem w999675 (T : w889322 B Z W V X) (z : B → Fin n → Z × w084172) (w : B → Fin n → W)
    (x : ∀ p, Fin n → w701001 D w084172 w806956 Dc X p) : (v482225 D w084172 w806956 Dc T).w857491 n z w x =
      if x = v169393 (fun b i => (z b i).2) x ∧
          ∀ a, D.w263723 a = none → x (.inl (.inr (.inl a))) = fun i => (z (D.node a) i).2 then
        T.w857491 n (fun b i => (z b i).1) w fun v => x (.inl (.inl v)) else 0 := by
  simp only [w889322.w857491, v482225, Fintype.prod_ite_zero]
  refine ite_congr (propext ⟨fun h => ⟨funext ?_, fun a ha => funext fun i => (h i).1 a ha⟩,
    fun h i => ⟨fun a ha => congrFun (h.2 a ha) i, fun j => congrFun (congrFun h.1 (.inr j)) i⟩⟩)
    (fun _ => rfl) fun _ => rfl
  rintro (p | j)
  · rfl
  · exact funext fun i => (h i).2 j

open Classical in
def w477324 (u : B → (Fin n → Z × w084172) → Fin n → W) (θ : B → (Fin n → Z × w084172) → ℚ)
    (φ : D.J → (∀ p, Fin n → w701001 D w084172 w806956 Dc X p) → ℚ) (x₀ : ∀ p, Fin n → w701001 D w084172 w806956 Dc X p) :
    w771790 D (Fin n → Z) (Fin n → W) where
  w084172 := Fin n → w084172
  w806956 := Fin n → w806956
  Dc j := Fin n → Dc j
  u b l z := u b fun i => (z i, l i)
  θ b l z := θ b fun i => (z i, l i)
  η j l c m := φ j (Function.update x₀ (.inr j) fun i => (l i, c i, m i))

def w487444 (u : B → (Fin n → Z × w084172) → Fin n → W) (θ : B → (Fin n → Z × w084172) → ℚ)
    (φ : D.J → (∀ p, Fin n → w701001 D w084172 w806956 Dc X p) → ℚ) (x₀ : ∀ p, Fin n → w701001 D w084172 w806956 Dc X p) :
    ∀ p, (Fin n → w701001 D w084172 w806956 Dc X (.inl p)) → w933840 (fun v => Fin n → X v) (w477324 u θ φ x₀).w430632 p
  | .inl _ => id
  | .inr (.inl _) => id
  | .inr (.inr (.inl _)) => id
  | .inr (.inr (.inr _)) => id

def w578598 : (B → Fin n → w084172) × (B → Fin n → Z) ≃ (B → Fin n → Z × w084172) where
  toFun p b i := (p.2 b i, p.1 b i)
  invFun z := (fun b i => (z b i).2, fun b i => (z b i).1)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem v430023 {ι : Type} [Fintype ι] (c : Prop) [Decidable c] (f : ι → ℚ) :
    (if c then ∑ z, f z else 0) = ∑ z, if c then f z else 0 := by
  split_ifs <;> simp

theorem w432989 {P₀ : Type} (T : w889322 B Z W V X) (pl : V ⊕ D.A ⊕ D.J ⊕ D.J → P₀)
    (u : B → (Fin n → Z × w084172) → Fin n → W) (θ : B → (Fin n → Z × w084172) → ℚ)
    {φ : D.J → (∀ p, Fin n → w701001 D w084172 w806956 Dc X p) → ℚ} (hφ : w320931 (Sum.map pl id) φ)
    (x₀ x : ∀ p, Fin n → w701001 D w084172 w806956 Dc X p) :
    w699384 (Sum.map pl id) φ (((v482225 D w084172 w806956 Dc T).w857491 n).v038025 u θ) x =
      (w477324 u θ φ x₀).w088085 (T.w857491 n) fun p => w487444 u θ φ x₀ p (x (.inl p)) := by
  classical
  have w536946 : ∀ (l : B → Fin n → w084172) (x' : ∀ p, Fin n → w701001 D w084172 w806956 Dc X p),
      (∀ p, (Sum.map pl id p).isLeft → x' p = x p) → x' = v169393 l x' → x' = v169393 l x := fun l x' h1 h2 => by
    have h3 : ∀ p, x' (.inl p) = x (.inl p) := fun p => h1 _ rfl
    rw [h2]
    funext p
    rcases p with p | j
    · exact h3 p
    · simp only [v169393, h3]
  have hnew : ∀ (l : B → Fin n → w084172) p, (Sum.map pl id p).isLeft → v169393 l x p = x p := fun l p hp => by
    rcases p with p | j
    · rfl
    · simp at hp
  have hφ' : ∀ (l : B → Fin n → w084172) j, φ j (v169393 l x) = (w477324 u θ φ x₀).η j (l (D.w860584 j))
      (x (.inl (.inr (.inr (.inl j))))) (x (.inl (.inr (.inr (.inr j))))) := fun l j => hφ j _ _ fun p hp => by
    rcases p with p | j'
    · simp at hp
    · obtain rfl : j' = j := by simpa using hp
      rw [Function.update_self]
      rfl
  simp only [w699384, w889322.v038025, mul_sum, w771790.w088085]
  simp only [v430023]
  rw [sum_comm, ← (w578598 (B := B) (Z := Z) (w084172 := w084172) (n := n)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun l _ => sum_congr rfl fun z _ => ?_
  rw [sum_eq_single (v169393 l x) _ (by simp), ite_eq_left (hnew l), w999675, mul_ite, mul_ite, mul_zero, mul_zero]
  · refine @if_ctx_congr _ _ _ _ (_) _ _ _ _ ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩ (fun _ => ?_) fun _ => rfl
    · funext p
      rcases p with p | j <;> rfl
    · rw [prod_congr rfl fun j _ => hφ' l j]
      rfl
  · intro x' _ hx
    split_ifs with h1
    · rw [w999675, ite_eq_right fun h => hx (w536946 l x' h1 h.1), mul_zero, mul_zero]
    · rfl

end w357961.v174784.w283413
