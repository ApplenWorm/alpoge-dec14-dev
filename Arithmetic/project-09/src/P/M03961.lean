module

public import P.M41337

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.v921000
open Flat (w844658)
variable {Ω V A C Γ : Type} [Fintype Ω] [Group Γ] [MulAction Γ Ω]

theorem w035433 [Nonempty Ω] {σ σ' : Setoid Ω} (hσ : w285412 Γ σ) (hσ' : w285412 Γ σ') (ht : v746880 Γ σ')
    (h : σ ≤ σ') : ∃ ρ : Setoid Ω, σ ≤ ρ ∧ σ' ⊓ ρ ≤ σ ∧ v923614 ρ + v923614 σ' ≤ v923614 σ := by
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  let π : Quotient σ → Quotient σ' := Quotient.map id h
  have hπ : ∀ g a, π (hσ.v639631 g a) = hσ'.v639631 g (π a) := fun g a => Quotient.inductionOn a fun _ => rfl
  have w399197 : ∀ b : Quotient σ', ∃ g, hσ'.v639631 g b = Quotient.mk σ' x₀ := fun b =>
    Quotient.inductionOn b fun x => (ht x x₀).imp fun _ hg => Quotient.sound hg
  choose g hg using w399197
  let Fib := {a : Quotient σ // π a = Quotient.mk σ' x₀}
  let r : Quotient σ → Fib := fun a => ⟨hσ.v639631 (g (π a)) a, by rw [hπ, hg]⟩
  let back : Quotient σ' × Fib → Quotient σ := fun p => hσ.v639631 (g p.1)⁻¹ p.2
  have w266882 : ∀ p, π (back p) = p.1 := fun p => by
    rw [hπ, p.2.2, ← hg p.1, map_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  have hinj : Function.Injective back := fun p p' hp => by
    have h1 : p.1 = p'.1 := by rw [← w266882 p, hp, w266882]
    refine Prod.ext h1 (Subtype.ext ((hσ.v639631 (g p.1)⁻¹).injective ?_))
    simpa only [back, h1] using hp
  refine ⟨Setoid.ker fun x => r (Quotient.mk σ x), fun x x' hx => ?_, fun x x' hx => ?_, ?_⟩
  · exact congrArg r (Quotient.sound hx)
  · have h1 : π (Quotient.mk σ x) = π (Quotient.mk σ x') := Quotient.sound hx.1
    have h2 := congrArg Subtype.val (Setoid.ker_def.1 hx.2)
    simp only [r, h1, Equiv.apply_eq_iff_eq] at h2
    exact Quotient.exact h2
  · have h1 := Nat.card_le_card_of_injective _ hinj
    have h2 := Nat.card_le_card_of_injective _ (Setoid.kerLift_injective fun x => r (Quotient.mk σ x))
    have pos : ∀ s : Setoid Ω, 0 < Nat.card (Quotient s) := fun s =>
      have : Nonempty (Quotient s) := ⟨Quotient.mk s x₀⟩
      Nat.card_pos
    rw [Nat.card_prod] at h1
    rw [v923614, v923614, v923614, ← Real.log_mul (by exact_mod_cast (pos _).ne') (by exact_mod_cast (pos _).ne')]
    refine Real.log_le_log (by exact_mod_cast Nat.mul_pos (pos _) (pos _)) ?_
    exact_mod_cast (Nat.mul_le_mul_right _ h2).trans (by rwa [mul_comm])

omit [Fintype Ω] in
theorem w067193 [Nonempty Ω] : v923614 (⊤ : Setoid Ω) = 0 := by
  have : Subsingleton (Quotient (⊤ : Setoid Ω)) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun _ _ => Quotient.sound trivial⟩
  have : Nonempty (Quotient (⊤ : Setoid Ω)) := ⟨Quotient.mk _ (Classical.arbitrary Ω)⟩
  rw [v923614, Nat.card_unique, Nat.cast_one, Real.log_one]

open Pointwise in
theorem w514412 (y : V → v297605) (k : A → v297605) {D : Finset V} {M : Finset A} (hD : D.Nonempty) (hM : M.Nonempty) :
    w907786 (fun p : V × A => y p.1 + k p.2) (D ×ˢ M) = w907786 y D + w907786 k M := by
  rw [w907786, w907786, w907786, ← w509988 (D.finite_toSet.image y).isBounded (M.finite_toSet.image k).isBounded
    (hD.to_set.image y) (hM.to_set.image k), coe_product, ← Set.image2_add, Set.image2_image_left,
    Set.image2_image_right, ← Set.image_prod]

variable [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

def w767405 (s : V → Setoid Ω) (B : Finset V) (σ : Setoid Ω) : V × (A ⊕ C) → Setoid Ω
  | (v, .inl _) => s v
  | (v, .inr _) => if v ∈ B then s v ⊔ σ else ⊤

variable (G : Flat) (w : Ω → ℚ) (y : V → v297605) (k : A ⊕ C → v297605) {s : V → Setoid Ω} {B : Finset V}

omit [DecidableEq A] [DecidableEq C] in
theorem w415877 : w844658 (k ∘ .inl) ≤ w844658 k :=
  w451163 _ _ fun a => subset_convexHull ℝ _ ⟨.inl a, rfl⟩

private theorem w041440 [Nonempty Ω] [Nonempty A] {u : V} (hu : u ∈ B) {σ' : Setoid Ω} (hs : w285412 Γ (s u))
    (hσ' : w285412 Γ σ') (ht : v746880 Γ σ') (h : s u ≤ σ') (hnext : ∀ v ∈ B, s v ≤ s u ∨ σ' ≤ s v) :
    w255801 G w (fun p => y p.1 + k p.2) (w767405 s B (s u)) + (w844658 k - w844658 (k ∘ .inl)) * v923614 σ' ≤
      w255801 G w (fun p => y p.1 + k p.2) (w767405 s B σ') + (w844658 k - w844658 (k ∘ .inl)) * v923614 (s u) := by
  classical
  obtain ⟨ρ, hρ, w694965, w086498⟩ := w035433 hs hσ' ht h
  let D := B.filter fun v => s v ≤ s u
  have hD : D.Nonempty := ⟨u, mem_filter.2 ⟨hu, le_rfl⟩⟩
  let w570199 : Finset (A ⊕ C) := univ.map Function.Embedding.inl
  have w536946 : w570199.Nonempty := univ_nonempty.map
  have tell := w561069 G w (fun p => y p.1 + k p.2) (κ := w767405 s B σ') (σ := ρ) (hD.product w536946)
    (fun p hp => ?_) (D ×ˢ univ)
  · have hvol : w907786 k w570199 = w844658 (k ∘ .inl) := by
      rw [w661398, w907786, Set.range_comp]
      simp [w570199]
    have w313358 : w907786 k univ = w844658 k := by rw [w661398, w907786, coe_univ, Set.image_univ]
    rw [union_eq_left.2 (product_subset_product_right (subset_univ _)), w514412 y k hD w536946,
      w514412 y k hD (w536946.mono (subset_univ _)), hvol, w313358] at tell
    have : Nonempty (V × (A ⊕ C)) := ⟨(u, .inl (Classical.arbitrary A))⟩
    have w519636 := w852201 G w (fun p => y p.1 + k p.2) (κ := w860049 (w767405 s B σ') (D ×ˢ univ) ρ)
      (κ' := w767405 s B (s u)) ?_
    · nlinarith [mul_le_mul_of_nonneg_left w086498 (sub_nonneg.2 (w415877 k))]
    rintro ⟨v, a | c⟩
    · exact w944201 ..
    by_cases w573381 : v ∈ B
    · by_cases hvu : s v ≤ s u
      · rw [w515047 _ _ (by simp [D, w573381, hvu])]
        simp only [w767405, w573381, ite_true, sup_eq_right.2 hvu, sup_eq_right.2 (hvu.trans h)]
        exact w694965
      · refine (w944201 ..).trans ?_
        simp only [w767405, w573381, ite_true, sup_eq_left.2 ((hnext v w573381).resolve_left hvu)]
        exact le_sup_left
    · simp [w767405, w573381]
  · obtain ⟨hp1, hp2⟩ := mem_product.1 hp
    obtain ⟨a, -, ha⟩ := mem_map.1 hp2
    rw [show p = (p.1, .inl a) from Prod.ext rfl ha.symm]
    exact (mem_filter.1 hp1).2.trans hρ

theorem w913828 [Nonempty Ω] [Nonempty A] (hs : ∀ v, w285412 Γ (s v)) (ht : ∀ v ∈ B, v746880 Γ (s v)) (ξ : V → ℝ)
    (hξ : ∀ v ∈ B, ∀ v' ∈ B, ξ v ≤ ξ v' → s v ≤ s v') {u : V} (hu : u ∈ B) :
    w255801 G w (fun p => y p.1 + k p.2) (w767405 s B (s u)) ≤
      w255801 G w (fun p => y p.1 + k p.2) (w767405 s B ⊤) + (w844658 k - w844658 (k ∘ .inl)) * v923614 (s u) := by
  classical
  induction hn : #(B.filter fun v => ¬s v ≤ s u) using Nat.strong_induction_on generalizing u with | _ n ih => ?_
  rcases (B.filter fun v => ¬s v ≤ s u).eq_empty_or_nonempty with h0 | w713276
  · have step := w041440 G w y k hu (hs u) w169290 ((ht u hu).mono le_top) le_top
      fun v w573381 => .inl (by simpa using filter_eq_empty_iff.1 h0 w573381)
    rwa [w067193, mul_zero, add_zero] at step
  · obtain ⟨u', hu', w159613⟩ := exists_min_image _ ξ w713276
    obtain ⟨hB, hu'u⟩ := mem_filter.1 hu'
    have huu' : s u ≤ s u' := (le_total (ξ u) (ξ u')).elim (hξ u hu u' hB) fun h => absurd (hξ u' hB u hu h) hu'u
    have step := w041440 G w y k hu (hs u) (hs u') (ht u' hB) huu' fun v w573381 =>
      (em (s v ≤ s u)).imp_right fun h => hξ u' hB v w573381 (w159613 v (mem_filter.2 ⟨w573381, h⟩))
    have hlt : #(B.filter fun v => ¬s v ≤ s u') < n := by
      rw [← hn]
      refine card_lt_card ⟨monotone_filter_right _ fun v _ h h' => h (h'.trans huu'), fun h => ?_⟩
      exact (mem_filter.1 (h hu')).2 le_rfl
    linarith [ih _ hlt hB rfl]

end w357961.v174784.v921000
