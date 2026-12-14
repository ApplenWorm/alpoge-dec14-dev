module
public import P.M49770

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.V.w618655.v477383.w606065
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w966260.w249689 w439130.V.v801307
  w439130.V.v801307.w468141

def w627607 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ}
    (den : Fin d → MvPolynomial α (WittVector p K))
    (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) :
    w300491 p ((β ⊕ Bool ⊕ μ × μ) × Fin d) (v129527 K fun _ : v409706 α β μ × Fin d => n) :=
  fun q => eval₂ (WittVector.map C)
    (fun l => w317477 p (fun _ : v409706 α β μ × Fin d => n) K (l, q.2))
    (w101214 (den q.2) (num q.2) e u a E mon q.1)

def w590413 {α β μ : Type} {d : ℕ} (i : Fin d) : α ⊕ β → v409706 α β μ × Fin d :=
  fun l => (.inl l, i)

theorem w457772 {α β μ : Type} {d : ℕ} (i : Fin d) :
    Function.Injective (w590413 (μ := μ) (α := α) (β := β) i) :=
  fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1

section relations
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β σ μ : Type} {d : ℕ}
  (den : Fin d → MvPolynomial α (WittVector p K))
  (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (a E : ℕ)
  (mon : μ → σ →₀ ℕ)

theorem w777754 (m k : ℕ) (hk : 1 ≤ k) (q : (β ⊕ Bool ⊕ μ × μ) × Fin d) :
    w199037 p (fun _ : v409706 α β μ × Fin d => m + 1) K
            (rename (fun l => (l, q.2))
                (map (w280455 K m) (w101214 (den q.2) (num q.2) e u a E mon q.1))) ∈
      w783971 p K (m + 1) k (w627607 p K (m + 1) den num e u a E mon) := by
  have he : (w627607 p K (m + 1) den num e u a E mon q).coeff 0 ^ p ^ m =
      w199037 p (fun _ : v409706 α β μ × Fin d => m + 1) K
        (rename (fun l => (l, q.2))
            (map (w280455 K m) (w101214 (den q.2) (num q.2) e u a E mon q.1))) := by
    rw [← w567809]
    exact w244309 m (fun l => (l, q.2)) _
  rw [← he]
  exact w125452 m _ k q hk

theorem w823502 (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    w199037 p (fun _ : v409706 α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) -
            w199037 p (fun _ : v409706 α β μ × Fin d => m + 1) K (X (.inr (.inl 0), i)) *
              w199037 p (fun _ : v409706 α β μ × Fin d => m + 1) K
                (rename (fun l => w590413 (μ := μ) i (Sum.inl l)) (map (w280455 K m) (den i))) ∈
      w783971 p K (m + 1) k (w627607 p K (m + 1) den num e u a E mon) := by
  have h := w777754 den num e u a E mon m k hk (.inr (.inl false), i)
  simpa only [w101214, map_sub, map_mul, map_X, map_rename, rename_rename, rename_X,
    Function.comp_def, w590413] using h

theorem w769587 (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    w199037 p (fun _ : v409706 α β μ × Fin d => m + 1) K (X (.inr (.inl 2), i)) -
            w199037 p (fun _ : v409706 α β μ × Fin d => m + 1) K (X (.inl (.inl u), i)) ^ a *
              w199037 p (fun _ : v409706 α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) ^ E ∈
      w783971 p K (m + 1) k (w627607 p K (m + 1) den num e u a E mon) := by
  have h := w777754 den num e u a E mon m k hk (.inr (.inl true), i)
  simpa only [w101214, map_sub, map_mul, map_pow, map_X, rename_X] using h

theorem w282111 (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) (b j : μ) :
    w199037 p (fun _ : v409706 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inr (b, j, true))), i)) -
            (w199037 p (fun _ : v409706 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inl b)), i)) *
                w199037 p (fun _ : v409706 α β μ × Fin d => m + 1) K
                  (rename (fun s => w590413 (μ := μ) i (Sum.inl (e s))) (monomial (mon j) (1 : K))) +
              w199037 p (fun _ : v409706 α β μ × Fin d => m + 1) K (X (.inr (.inl 3), i)) *
                w199037 p (fun _ : v409706 α β μ × Fin d => m + 1) K
                        (X (.inr (.inr (.inr (b, j, false))), i))) ∈
      w783971 p K (m + 1) k (w627607 p K (m + 1) den num e u a E mon) := by
  have h := w777754 den num e u a E mon m k hk (.inr (.inr (b, j)), i)
  simpa only [w101214, map_sub, map_mul, map_add, map_X, map_rename, map_monomial, map_one,
    rename_rename, rename_X, Function.comp_def, w590413] using h

omit [CharP K p] in
theorem w341184 (n : ℕ) (i : Fin d) (l : β) :
    WittVector.map (pull p K n (w590413 (μ := μ) i)).toRingHom (rel p K n (den i) (num i) l) =
      w627607 p K n den num e u a E mon (.inl l, i) := by
  simp only [rel, w627607, w092630, MvPolynomial.algebraMap_eq, coe_eval₂Hom, map_sub, map_mul,
    w003238, w634049, w101214, eval₂_sub, eval₂_mul, eval₂_rename, eval₂_X,
    Function.comp_def, w590413]

variable [Finite α] [Finite β] [Finite μ]

omit [CharP K p] in
theorem w376706 (n k : ℕ) (w887421 : w455595 p K n) (i : Fin d) :
    (w783971 p K n k (rel p K n (den i) (num i))).map (pull p K n (w590413 (μ := μ) i)).toLinearMap ≤
      w783971 p K n k (w627607 p K n den num e u a E mon) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  exact (w887421 (w590413 i) (w457772 i)).2.2.2.2 (fun l => ((Sum.inl l : β ⊕ Bool ⊕ μ × μ), i))
    _ _ k (fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1) fun l j _ => by
      rw [w341184 den num e u a E mon n i l]

omit [CharP K p] in
theorem w161766 (n : ℕ) (w887421 : w455595 p K n) (i : Fin d) {γ : Type} (g : γ → α ⊕ β)
    (P : MvPolynomial γ K) :
    pull p K n (w590413 (μ := μ) i) (w199037 p _ K (rename g P)) =
      w199037 p _ K (rename (fun x => w590413 (μ := μ) i (g x)) P) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  rw [(w887421 (w590413 i) (w457772 i)).2.2.2.1, rename_rename]
  rfl
end relations

section values
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

omit [CharP K p] in
theorem w666800 (m : ℕ) {ι : Type} (x : w300491 p ι K) (P : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) x (w199037 p (fun _ : ι => m + 1) K P) =
      eval (fun l => (x l).coeff 0 ^ p ^ m) P := by
  have h : (ev K (fun _ : ι => m + 1) x).comp (w199037 p (fun _ : ι => m + 1) K) =
      aeval fun l => (x l).coeff 0 ^ p ^ m := by
    refine MvPolynomial.algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, w075015, map_pow, aeval_X]
    exact congrArg (· ^ p ^ m) (w695311 _ _)
  rw [← coe_aeval_eq_eval, ← h]
  rfl

theorem w233588 (m : ℕ) {γ : Type} (z : γ → WittVector p K)
    (P : MvPolynomial γ (WittVector p K)) :
    (eval z P).coeff 0 ^ p ^ m = eval (fun l => (z l).coeff 0 ^ p ^ m) (map (w280455 K m) P) := by
  have h : eval z P = eval₂ (RingHom.id _) z P := rfl
  rw [← w567809, h, eval₂_comp_left, eval_map]
  rfl

theorem w444929 {σ μ : Type} [Fintype μ] {h : MvPolynomial σ K} {κ : ℕ}
    (mon : μ → σ →₀ ℕ)
    (w295639 : Function.Injective mon) (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon)
    (hh : h.IsHomogeneous κ) : h = ∑ j, h.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  ext s
  rw [coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : s ∈ Set.range mon
  · obtain ⟨j₀, rfl⟩ := hs
    rw [Finset.sum_eq_single j₀ (fun j _ hj => ite_eq_right fun h' => hj (w295639 h'))
      (fun h' => absurd (Finset.mem_univ j₀) h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => hs ⟨j, h'⟩]
    by_contra h0
    exact hs (hsurj s (by rw [Finsupp.degree_eq_weight_one]; exact hh h0))
end values

end w439130.V.w618655.v477383.w606065
