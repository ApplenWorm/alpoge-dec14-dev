module
public import P.M33392

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace v746865
namespace w674267
variable {A : v746865} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem w208474 {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := v747052.Sub.ext h

omit [Fintype κ] in
theorem w830422 (t : Matrix κ ι ℚ) (x : ι → A.M.W) (k : κ) : v089970 A.M.W t x k = ∑ i, t k i • x i := rfl

theorem v501117 (t : Matrix κ ι ℚ) (S : A.M.Sub ι) (x : κ → A.M.W) :
    x ∈ (v747052.Sub.map t S).1 ↔ ∃ y ∈ S.1, v089970 A.M.W t y = x := Iff.rfl

theorem v205885 (t : Matrix κ ι ℚ) (S : A.M.Sub κ) (x : ι → A.M.W) :
    x ∈ (v747052.Sub.v663963 t S).1 ↔ v089970 A.M.W t x ∈ S.1 := Iff.rfl

theorem w081799 (S : A.M.Sub ι) (S' : A.M.Sub κ) (x : ι ⊕ κ → A.M.W) :
    x ∈ (w550236 S S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

theorem v089462 {J : Type} [Fintype J] (S : J → A.M.Sub ι) (x : ι × J → A.M.W) :
    x ∈ (v747052.Sub.v361912 S : A.M.Sub (ι × J)).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (S j).1 :=
  v747052.Sub.v089462

theorem v860310 (x : ι → A.M.W) : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot _

theorem v695908 (S S' : A.M.Sub ι) (x : ι → A.M.W) : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Iff.rfl

omit [Fintype κ] in
theorem w536719 (e : ι ≃ κ) (x : ι → A.M.W) : v089970 A.M.W (w223589 ℚ e) x = fun k => x (e.symm k) := by
  funext k
  rw [w830422, Finset.sum_eq_single (e.symm k)]
  · simp [w223589]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp [w223589, this]
  · simp

theorem w655294 (x : ι ⊕ κ → A.M.W) : v089970 A.M.W (w837720 ℚ (w179921 ι κ)) x = fun i => x (.inl i) := by
  funext i
  simp [w830422, w837720, w179921]

omit [Fintype ι] in
theorem w830084 (x : κ → A.M.W) : v089970 A.M.W (w837720 ℚ (w788089 ι κ)) x = Sum.elim (fun _ => 0) x := by
  funext j
  cases j with
  | inl i => simp [w830422, w837720, w788089]
  | inr k =>
    rw [w830422, Finset.sum_eq_single k]
    · simp [w837720, w788089]
    · intro i _ hik
      have : (Sum.inr k : ι ⊕ κ) ≠ .inr i := fun h => hik (Sum.inr_injective h).symm
      simp [w837720, w788089, this]
    · simp

theorem w805911 (e : ι ≃ κ) (S : A.M.Sub ι) (x : κ → A.M.W) : x ∈ (v639631 e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  change (∃ y ∈ S.1, v089970 A.M.W (w223589 ℚ e) y = x) ↔ _
  simp only [w536719]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨_, h, funext fun k => by simp⟩

theorem w113936 (S : A.M.Sub (ι ⊕ κ)) (x : ι → A.M.W) : x ∈ (w771921 S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  change (∃ y ∈ S.1, v089970 A.M.W (w837720 ℚ (w179921 ι κ)) y = x) ↔ _
  simp only [w655294]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun k => y (.inr k), ?_⟩
    convert hy using 1
    funext j; cases j <;> rfl
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, rfl⟩

theorem w799330 (S : A.M.Sub (ι ⊕ κ)) (x : κ → A.M.W) : x ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) x ∈ S.1 := by
  change v089970 A.M.W (w837720 ℚ (w788089 ι κ)) x ∈ S.1 ↔ _
  rw [w830084]

open Classical in
theorem w617170 (j : ι) (x : ι → A.M.W) :
    v089970 A.M.W (fun (_ : Unit) i => if i = j then (1 : ℚ) else 0) x = fun _ => x j := by
  funext u
  show (∑ i, (if i = j then (1 : ℚ) else 0) • x i) = x j
  simp

theorem w286086 (U : ι → A.M.Sub Unit) : w904492.w264436 U = v639631 (Equiv.uniqueProd ι Unit) (v747052.Sub.v361912 U) := by
  refine le_antisymm (v747052.Sub.v186788.2 fun x hx => ?_) ?_
  · rw [w805911, v089462]
    intro j
    have hle : w904492.w264436 U ≤ _ := iInf_le _ j
    have hj := v747052.Sub.v186788.1 hle hx
    change v089970 A.M.W _ x ∈ (U j).1 at hj
    rw [w617170] at hj
    simpa using hj
  · unfold w904492.w264436
    refine le_iInf fun j => v747052.Sub.v186788.2 fun x hx => ?_
    change v089970 A.M.W _ x ∈ (U j).1
    rw [w617170]
    rw [w805911, v089462] at hx
    simpa using hx j

theorem w380618 (U : ι → A.M.Sub Unit) (x : ι → A.M.W) : x ∈ (w904492.w264436 U).1 ↔ ∀ j, (fun _ => x j) ∈ (U j).1 := by
  rw [w286086, w805911, v089462]
  simp

end w674267
end v746865
end w357961
