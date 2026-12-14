module

public import P.M96691

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w283413
set_option linter.unusedSectionVars false
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B]
  [Fintype Z] [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [∀ v, Fintype (X' v)]
  {D : w974874 B}

theorem w502882 (t : w771790 D Z' W') {S : w889322 B Z' W' V X'} {T : w889322 B Z W V X}
    (e : Z' ≃ Z) (k : W' → W) (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v)) :
    ∃ t' : w771790 D Z W, (∀ b, t'.v125779 b = t.v125779 b) ∧ (∀ i, t'.w542240 i = t.w542240 i) ∧
      v949032 (t.w088085 S) (t'.w088085 T) := by
  classical
  refine ⟨⟨t.w084172, t.w806956, t.Dc, fun b l z => k (t.u b l (e.symm z)),
    fun b l z => t.θ b l (e.symm z), t.η⟩, fun _ => rfl, fun _ => rfl,
    v949032.sub' (fun | .inl v => g v | .inr _ => id) fun x => ?_⟩
  refine sum_congr rfl fun l _ => if_congr Iff.rfl (congrArg (_ * ·) ?_) rfl
  refine (Fintype.sum_equiv (.piCongrRight fun _ => e.symm) _ _ fun z => ?_).symm
  simp only [h, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.apply_symm_apply] <;> rfl

variable {w084172 w806956 : Type} {Dc : D.J → Type} [Fintype w084172] [Nonempty w084172] [Fintype w806956] [Nonempty w806956]
  [∀ j, Fintype (Dc j)] [∀ j, Nonempty (Dc j)] {n : ℕ}

def v169393 (l : B → Fin n → w084172) (x : ∀ p, Fin n → w701001 D w084172 w806956 Dc X p) :
    ∀ p, Fin n → w701001 D w084172 w806956 Dc X p
  | .inl p => x (.inl p)
  | .inr j => fun i =>
    (l (D.w860584 j) i, x (.inl (.inr (.inr (.inl j)))) i, x (.inl (.inr (.inr (.inr j)))) i)

open Classical in
theorem w999675 (T : w889322 B Z W V X) (z : B → Fin n → Z × w084172) (w : B → Fin n → W)
    (x : ∀ p, Fin n → w701001 D w084172 w806956 Dc X p) : (v482225 D w084172 w806956 Dc T).w857491 n z w x =
      if x = v169393 (fun b i => (z b i).2) x ∧
          ∀ a, D.w263723 a = none → x (.inl (.inr (.inl a))) = fun i => (z (D.node a) i).2 then
        T.w857491 n (fun b i => (z b i).1) w fun v => x (.inl (.inl v)) else 0 := by
  classical
  simp only [w889322.w857491, v482225]
  rw [Fintype.prod_ite_zero]
  congr 1
  refine propext ⟨fun h => ⟨funext fun p => ?_, fun a ha => funext fun i => (h i).1 a ha⟩,
    fun h i => ⟨fun a ha => congrFun (h.2 a ha) i, fun j => congrFun (congrFun h.1 (.inr j)) i⟩⟩
  rcases p with p | j
  exacts [rfl, funext fun i => (h i).2 j]

open Classical in
def w477324 (u : B → (Fin n → Z × w084172) → Fin n → W) (θ : B → (Fin n → Z × w084172) → ℚ)
    (φ : D.J → (∀ p, Fin n → w701001 D w084172 w806956 Dc X p) → ℚ)
    (x₀ : ∀ p, Fin n → w701001 D w084172 w806956 Dc X p) :
    w771790 D (Fin n → Z) (Fin n → W) where
  w084172 := Fin n → w084172
  w806956 := Fin n → w806956
  Dc j := Fin n → Dc j
  u b l z := u b fun i => (z i, l i)
  θ b l z := θ b fun i => (z i, l i)
  η j l c m := φ j (Function.update x₀ (.inr j) fun i => (l i, c i, m i))

def w487444 (u : B → (Fin n → Z × w084172) → Fin n → W) (θ : B → (Fin n → Z × w084172) → ℚ)
    (φ : D.J → (∀ p, Fin n → w701001 D w084172 w806956 Dc X p) → ℚ)
    (x₀ : ∀ p, Fin n → w701001 D w084172 w806956 Dc X p) :
    ∀ p, (Fin n → w701001 D w084172 w806956 Dc X (.inl p)) →
      w933840 (fun v => Fin n → X v) (w477324 u θ φ x₀).w430632 p
  | .inl _ => id
  | .inr (.inl _) => id
  | .inr (.inr (.inl _)) => id
  | .inr (.inr (.inr _)) => id

def w578598 : (B → Fin n → w084172) × (B → Fin n → Z) ≃ (B → Fin n → Z × w084172) where
  toFun p b i := (p.2 b i, p.1 b i)
  invFun z := (fun b i => (z b i).2, fun b i => (z b i).1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem w432989 {P₀ : Type} (T : w889322 B Z W V X) (pl : V ⊕ D.A ⊕ D.J ⊕ D.J → P₀)
    (u : B → (Fin n → Z × w084172) → Fin n → W) (θ : B → (Fin n → Z × w084172) → ℚ)
    {φ : D.J → (∀ p, Fin n → w701001 D w084172 w806956 Dc X p) → ℚ} (hφ : w320931 (Sum.map pl id) φ)
    (x₀ x : ∀ p, Fin n → w701001 D w084172 w806956 Dc X p) :
    w699384 (Sum.map pl id) φ (((v482225 D w084172 w806956 Dc T).w857491 n).v038025 u θ) x =
      (w477324 u θ φ x₀).w088085 (T.w857491 n) fun p => w487444 u θ φ x₀ p (x (.inl p)) := by
  classical
  have hf : ∀ (l : B → Fin n → w084172) (x' : ∀ p, Fin n → w701001 D w084172 w806956 Dc X p),
      (∀ p, x' (.inl p) = x (.inl p)) → v169393 l x' = v169393 l x := fun l x' h =>
    funext fun p => by rcases p with p | j <;> simp [v169393, h]
  have hη : ∀ (l : B → Fin n → w084172) j, (w477324 u θ φ x₀).η j (l (D.w860584 j))
      (x (.inl (.inr (.inr (.inl j))))) (x (.inl (.inr (.inr (.inr j))))) = φ j (v169393 l x) := by
    refine fun l j => hφ j _ _ fun p hp => ?_
    rcases p with p | j'
    · simp at hp
    · simp at hp
      subst hp
      simp [v169393]
  simp only [w699384, w889322.v038025, w771790.w088085, mul_sum, Finset.ite_sum_zero]
  rw [sum_comm]
  refine Eq.trans ?_ (Fintype.sum_prod_type' _)
  refine Fintype.sum_equiv w578598.symm _ _ fun z => ?_
  have h1 : ∀ p, (Sum.map pl id p).isLeft → v169393 (fun b i => (z b i).2) x p = x p := by
    rintro (p | j) hp
    exacts [rfl, by simp at hp]
  rw [sum_eq_single (v169393 (fun b i => (z b i).2) x), ite_cond_eq_true _ _ (eq_true h1), w999675]
  · by_cases hc : ∀ a, D.w263723 a = none → x (.inl (.inr (.inl a))) = fun i => (z (D.node a) i).2
    · rw [ite_cond_eq_true, ite_cond_eq_true]
      · refine congrArg₂ (· * ·) (prod_congr rfl fun j _ => ?_) ?_
        · exact (hη (fun b i => (z b i).2) j).symm
        · rfl
      all_goals first | exact eq_true hc | (apply eq_true; exact ⟨(hf _ _ fun _ => rfl).symm, hc⟩)
    · rw [ite_cond_eq_false, ite_cond_eq_false, mul_zero, mul_zero]
      all_goals first | exact eq_false hc | (apply eq_false; exact fun h => hc h.2)
  · intro x' _ hx'
    by_cases hC : ∀ p, (Sum.map pl id p).isLeft → x' p = x p
    · rw [ite_cond_eq_true _ _ (eq_true hC), w999675, ite_cond_eq_false, mul_zero, mul_zero]
      apply eq_false
      exact fun h => hx' (h.1.trans (hf _ _ fun p => hC (.inl p) rfl))
    · exact ite_cond_eq_false _ _ (eq_false hC)
  · simp

end w357961.v174784.w283413
