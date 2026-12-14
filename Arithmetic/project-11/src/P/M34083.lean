import P.M27940
import P.M70909
import P.M76741
import P.M21827
import P.M23914

noncomputable section
namespace w403962.w003258.w606065

open w357961 w357961.w560388.w846893 MvPolynomial
open w403962.w487073.v801307 (w195809 w101214 w479697 w708696 w601720)

def w627607 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ}
    (den : Fin d → MvPolynomial α (WittVector p K))
    (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (a E : ℕ)
    (mon : μ → σ →₀ ℕ) :
    w300491 p ((β ⊕ Bool ⊕ μ × μ) × Fin d) (v129527 K fun _ : w195809 α β μ × Fin d => n) :=
  fun q => eval₂ (WittVector.map C)
    (fun l => w317477 p (fun _ : w195809 α β μ × Fin d => n) K (l, q.2))
    (w101214 (den q.2) (num q.2) e u a E mon q.1)

def w590413 {α β μ : Type} {d : ℕ} (i : Fin d) : α ⊕ β → w195809 α β μ × Fin d :=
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
    w199037 p (fun _ : w195809 α β μ × Fin d => m + 1) K
            (rename (fun l => (l, q.2))
                (map (w479697 K m) (w101214 (den q.2) (num q.2) e u a E mon q.1))) ∈
      w439130.w783971 p K (m + 1) k (w627607 p K (m + 1) den num e u a E mon) := by
  have he : (w627607 p K (m + 1) den num e u a E mon q).coeff 0 ^ p ^ m =
      w199037 p (fun _ : w195809 α β μ × Fin d => m + 1) K
        (rename (fun l => (l, q.2))
            (map (w479697 K m) (w101214 (den q.2) (num q.2) e u a E mon q.1))) := by
    rw [← w708696]
    exact w601720 m (fun l => (l, q.2)) _
  rw [← he]
  exact w564828.w125452 m _ k q hk

theorem w823502 (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    w199037 p (fun _ : w195809 α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) -
            w199037 p (fun _ : w195809 α β μ × Fin d => m + 1) K (X (.inr (.inl 0), i)) *
              w199037 p (fun _ : w195809 α β μ × Fin d => m + 1) K
                (rename (fun l => w590413 (μ := μ) i (Sum.inl l)) (map (w479697 K m) (den i))) ∈
      w439130.w783971 p K (m + 1) k (w627607 p K (m + 1) den num e u a E mon) := by
  simpa only [w101214, map_sub, map_mul, map_X, map_rename, rename_rename, rename_X,
    Function.comp_def, w590413] using
    w777754 den num e u a E mon m k hk (.inr (.inl false), i)

theorem w769587 (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) :
    w199037 p (fun _ : w195809 α β μ × Fin d => m + 1) K (X (.inr (.inl 2), i)) -
            w199037 p (fun _ : w195809 α β μ × Fin d => m + 1) K (X (.inl (.inl u), i)) ^ a *
              w199037 p (fun _ : w195809 α β μ × Fin d => m + 1) K (X (.inr (.inl 1), i)) ^ E ∈
      w439130.w783971 p K (m + 1) k (w627607 p K (m + 1) den num e u a E mon) := by
  simpa only [w101214, map_sub, map_mul, map_pow, map_X, rename_X] using
    w777754 den num e u a E mon m k hk (.inr (.inl true), i)

theorem w282111 (m k : ℕ) (hk : 1 ≤ k) (i : Fin d) (b j : μ) :
    w199037 p (fun _ : w195809 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inr (b, j, true))), i)) -
            (w199037 p (fun _ : w195809 α β μ × Fin d => m + 1) K (X (.inr (.inr (.inl b)), i)) *
                w199037 p (fun _ : w195809 α β μ × Fin d => m + 1) K
                  (rename (fun s => w590413 (μ := μ) i (Sum.inl (e s))) (monomial (mon j) (1 : K))) +
              w199037 p (fun _ : w195809 α β μ × Fin d => m + 1) K (X (.inr (.inl 3), i)) *
                w199037 p (fun _ : w195809 α β μ × Fin d => m + 1) K
                        (X (.inr (.inr (.inr (b, j, false))), i))) ∈
      w439130.w783971 p K (m + 1) k (w627607 p K (m + 1) den num e u a E mon) := by
  simpa only [w101214, map_sub, map_mul, map_add, map_X, map_rename, map_monomial, map_one,
    rename_rename, rename_X, Function.comp_def, w590413] using
    w777754 den num e u a E mon m k hk (.inr (.inr (b, j)), i)

omit [CharP K p] in
private theorem w677341 {σ ι : Type} (n : ℕ) (e : σ → ι) (s : σ) :
    WittVector.map (w759676.v576004 p K n e).toRingHom (w317477 p (fun _ : σ => n) K s) =
      w317477 p (fun _ : ι => n) K (e s) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · simp only [w317477, w759676.v576004, ev, WittVector.coeff_mk, h, ↓reduceDIte]
    exact (aeval_X _ _).trans (by simp [h])
  · simp [w317477, h]

omit [CharP K p] in
private theorem w550715 {σ ι γ : Type} (n : ℕ) (e : σ → ι) (y : γ → σ)
    (P : MvPolynomial γ (WittVector p K)) :
    WittVector.map (w759676.v576004 p K n e).toRingHom
        (eval₂ (WittVector.map C) (fun l => w317477 p (fun _ : σ => n) K (y l)) P) =
      eval₂ (WittVector.map C) (fun l => w317477 p (fun _ : ι => n) K (e (y l))) P := by
  rw [eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun w => ?_
    ext j
    simp only [RingHom.coe_comp, Function.comp_apply, WittVector.map_coeff,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, ← MvPolynomial.algebraMap_eq,
      AlgHom.commutes]
  · funext l
    exact w677341 n e (y l)

omit [CharP K p] in
theorem w341184 (n : ℕ) (i : Fin d) (l : β) :
    WittVector.map (w759676.v576004 p K n (w590413 (μ := μ) i)).toRingHom
        (w759676.w008463 p K n (den i) (num i) l) =
      w627607 p K n den num e u a E mon (.inl l, i) := by
  simp only [w759676.w008463, w627607, w759676.w092630, MvPolynomial.algebraMap_eq,
    coe_eval₂Hom, map_sub, map_mul, w550715, w677341, w101214, eval₂_sub,
    eval₂_mul, eval₂_rename, eval₂_X, Function.comp_def, w590413]

variable [Finite α] [Finite β] [Finite μ]

omit [CharP K p] in
theorem w376706 (n k : ℕ) (w887421 : w759676.w465536 p K n) (i : Fin d) :
    (w439130.w783971 p K n k (w759676.w008463 p K n (den i) (num i))).map
        (w759676.v576004 p K n (w590413 (μ := μ) i)).toLinearMap ≤
      w439130.w783971 p K n k (w627607 p K n den num e u a E mon) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  exact (w887421 (w590413 i) (w457772 i)).2.2.2.2
    (fun l => ((Sum.inl l : β ⊕ Bool ⊕ μ × μ), i)) _ _ k
    (fun _ _ h => Sum.inl_injective (Prod.mk.inj h).1) fun l _ _ => by
      rw [w341184 den num e u a E mon n i l]

omit [CharP K p] in
theorem w161766 (n : ℕ) (w887421 : w759676.w465536 p K n) (i : Fin d) {γ : Type}
    (g : γ → α ⊕ β) (P : MvPolynomial γ K) :
    w759676.v576004 p K n (w590413 (μ := μ) i) (w199037 p _ K (rename g P)) =
      w199037 p _ K (rename (fun x => w590413 (μ := μ) i (g x)) P) := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  have := Fintype.ofFinite μ
  rw [(w887421 (w590413 i) (w457772 i)).2.2.2.1, rename_rename]
  rfl

end relations

section values
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
theorem w666800 (m : ℕ) {ι : Type} (x : w300491 p ι K) (P : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) x (w199037 p (fun _ : ι => m + 1) K P) =
      eval (fun l => (x l).coeff 0 ^ p ^ m) P := by
  have h : (ev K (fun _ : ι => m + 1) x).comp (w199037 p (fun _ : ι => m + 1) K) =
      aeval fun l => (x l).coeff 0 ^ p ^ m := by
    refine MvPolynomial.algHom_ext fun l => ?_
    have hX : w199037 p (fun _ : ι => m + 1) K (X l) = X ⟨(l, 0), Nat.succ_pos m⟩ ^ p ^ m := by
      rw [w199037, aeval_X]
      simp only [w317477, WittVector.coeff_mk, Nat.succ_pos m, Nat.add_sub_cancel]
      rfl
    rw [AlgHom.comp_apply, hX, map_pow, aeval_X, ev]
    exact congrArg (· ^ p ^ m) (aeval_X _ _)
  rw [← coe_aeval_eq_eval, ← h]
  rfl

theorem w233588 (m : ℕ) {γ : Type} (z : γ → WittVector p K)
    (P : MvPolynomial γ (WittVector p K)) :
    (eval z P).coeff 0 ^ p ^ m = eval (fun l => (z l).coeff 0 ^ p ^ m) (map (w479697 K m) P) := by
  rw [← w708696, ← eval₂_id, eval₂_comp_left, eval_map]
  rfl

theorem w444929 {σ μ : Type} [Fintype μ] {h : MvPolynomial σ K} {κ : ℕ}
    (mon : μ → σ →₀ ℕ)
    (w295639 : Function.Injective mon) (hsurj : ∀ b, Finsupp.degree b = κ → b ∈ Set.range mon)
    (hh : h.IsHomogeneous κ) : h = ∑ j, h.coeff (mon j) • monomial (mon j) (1 : K) := by
  classical
  ext s
  simp only [coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hs : s ∈ Set.range mon
  · obtain ⟨j₀, rfl⟩ := hs
    rw [Finset.sum_eq_single j₀ (fun j _ hj => ite_eq_right fun h' => hj (w295639 h'))
      (fun h' => absurd (Finset.mem_univ j₀) h'), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h' => hs ⟨j, h'⟩]
    by_contra h0
    exact hs (hsurj s (by rw [Finsupp.degree_eq_weight_one]; exact hh h0))

end values

end w403962.w003258.w606065
