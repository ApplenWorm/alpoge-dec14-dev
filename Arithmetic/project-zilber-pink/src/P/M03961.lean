module

public import P.M41337

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.v921000
open Flat (w844658)
variable {Ω V A C Γ : Type} [Fintype Ω] [Group Γ] [MulAction Γ Ω]

theorem w035433 [Nonempty Ω] {σ σ' : Setoid Ω} (hσ : w285412 Γ σ) (hσ' : w285412 Γ σ')
    (ht : v746880 Γ σ') (h : σ ≤ σ') :
    ∃ ρ : Setoid Ω, σ ≤ ρ ∧ σ' ⊓ ρ ≤ σ ∧ v923614 ρ + v923614 σ' ≤ v923614 σ := by
  obtain ⟨x₀⟩ : Nonempty Ω := inferInstance
  let π : Quotient σ → Quotient σ' := Quotient.map id h
  have hπ : ∀ (g : Γ) a, π (hσ.v639631 g a) = hσ'.v639631 g (π a) := fun g a =>
    Quotient.inductionOn a fun _ => rfl
  have hg : ∀ b : Quotient σ', ∃ g : Γ, hσ'.v639631 g b = ⟦x₀⟧ := fun b =>
    Quotient.inductionOn b fun x => (ht x x₀).imp fun _ => Quotient.sound
  choose g hg using hg
  let Fib := {a // π a = ⟦x₀⟧}
  let r : Quotient σ → Fib := fun a => ⟨hσ.v639631 (g (π a)) a, by rw [hπ, hg]⟩
  let f : Ω → Fib := fun x => r ⟦x⟧
  refine ⟨Setoid.ker f, fun x x' hx => congrArg r (Quotient.sound hx), fun x x' hx => ?_, ?_⟩
  · have e := congrArg Subtype.val hx.2
    change hσ.v639631 (g (π ⟦x⟧)) ⟦x⟧ = hσ.v639631 (g (π ⟦x'⟧)) ⟦x'⟧ at e
    rw [show π ⟦x⟧ = π ⟦x'⟧ from Quotient.sound hx.1] at e
    exact Quotient.exact ((hσ.v639631 _).injective e)
  have hb : ∀ b (a : Fib), π (hσ.v639631 (g b)⁻¹ a) = b := fun b a => by
    rw [hπ, a.2, ← hg b, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Equiv.Perm.one_apply]
  have hinj : Function.Injective fun p : Quotient σ' × Quotient (Setoid.ker f) =>
      hσ.v639631 (g p.1)⁻¹ (Setoid.kerLift f p.2).1 := by
    rintro ⟨b, a⟩ ⟨b', a'⟩ e
    obtain rfl : b = b' := (hb b _).symm.trans ((congrArg π e).trans (hb b' _))
    exact Prod.ext rfl (Setoid.kerLift_injective f (Subtype.ext ((hσ.v639631 _).injective e)))
  have hC := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_prod] at hC
  haveI : Nonempty (Quotient σ') := ⟨⟦x₀⟧⟩
  haveI : Nonempty (Quotient (Setoid.ker f)) := ⟨⟦x₀⟧⟩
  have h1 : (0 : ℝ) < Nat.card (Quotient (Setoid.ker f)) := Nat.cast_pos.2 Nat.card_pos
  have h2 : (0 : ℝ) < Nat.card (Quotient σ') := Nat.cast_pos.2 Nat.card_pos
  rw [v923614, v923614, v923614, ← Real.log_mul h1.ne' h2.ne']
  exact Real.log_le_log (mul_pos h1 h2) (by rw [mul_comm]; exact_mod_cast hC)

omit [Fintype Ω] in
theorem w067193 [Nonempty Ω] : v923614 (⊤ : Setoid Ω) = 0 := by
  rw [v923614, Nat.card_eq_one_iff_unique.2
    ⟨Quotient.subsingleton_iff.2 rfl, ⟨⟦Classical.arbitrary Ω⟧⟩⟩]
  simp

open Pointwise in
theorem w514412 (y : V → v297605) (k : A → v297605) {D : Finset V} {M : Finset A} (hD : D.Nonempty)
    (hM : M.Nonempty) :
    w907786 (fun p : V × A => y p.1 + k p.2) (D ×ˢ M) = w907786 y D + w907786 k M := by
  rw [w907786, w907786, w907786, ← w509988 (D.finite_toSet.image y).isBounded (M.finite_toSet.image k).isBounded
    (hD.to_set.image y) (hM.to_set.image k), coe_product, ← Set.image2_add, Set.image2_image_left,
    Set.image2_image_right, ← Set.image_prod]

variable [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

def w767405 (s : V → Setoid Ω) (B : Finset V) (σ : Setoid Ω) : V × (A ⊕ C) → Setoid Ω
  | (v, .inl _) => s v
  | (v, .inr _) => if v ∈ B then s v ⊔ σ else ⊤

variable (G : Flat) (w : Ω → ℚ) (y : V → v297605) (k : A ⊕ C → v297605) {s : V → Setoid Ω}
  {B : Finset V}

private theorem w041440 [Nonempty Ω] [Nonempty A] {u : V} (hu : u ∈ B) {σ' : Setoid Ω}
    (hs : w285412 Γ (s u)) (hσ' : w285412 Γ σ') (ht : v746880 Γ σ') (h : s u ≤ σ')
    (hnext : ∀ v ∈ B, s v ≤ s u ∨ σ' ≤ s v) :
    w255801 G w (fun p => y p.1 + k p.2) (w767405 s B (s u)) + (w844658 k - w844658 (k ∘ .inl)) * v923614 σ' ≤
      w255801 G w (fun p => y p.1 + k p.2) (w767405 s B σ') + (w844658 k - w844658 (k ∘ .inl)) * v923614 (s u) := by
  classical
  haveI : Nonempty V := ⟨u⟩
  obtain ⟨ρ, w054901, hρ, w086498⟩ := w035433 hs hσ' ht h
  let D := B.filter fun v => s v ≤ s u
  let M : Finset (A ⊕ C) := univ.image Sum.inl
  have w913254 : u ∈ D := mem_filter.2 ⟨hu, le_rfl⟩
  have hM : M.Nonempty := univ_nonempty.image _
  have hle : ∀ p ∈ D ×ˢ M, w767405 s B σ' p ≤ ρ := by
    simp only [M, mem_product, mem_image]
    rintro ⟨v, c⟩ ⟨w573381, a, -, rfl⟩
    exact (mem_filter.1 w573381).2.trans w054901
  have tell := w561069 G w (fun p => y p.1 + k p.2)
    ⟨(u, hM.choose), mem_product.2 ⟨w913254, hM.choose_spec⟩⟩ hle (D ×ˢ univ)
  rw [union_eq_left.2 (product_subset_product_right (subset_univ _)), w514412 y k ⟨u, w913254⟩
    univ_nonempty, w514412 y k ⟨u, w913254⟩ hM] at tell
  have e1 : w907786 k univ = w844658 k := by rw [w661398, w907786, coe_univ, Set.image_univ]
  have e2 : w907786 k M = w844658 (k ∘ (Sum.inl : A → A ⊕ C)) := by
    show w907786 k (univ.image Sum.inl) = _
    rw [w661398, w907786, coe_image, coe_univ, Set.image_image, Set.image_univ]; try rfl
  have hc : w844658 (k ∘ (Sum.inl : A → A ⊕ C)) ≤ w844658 k :=
    w451163 _ _ fun a => subset_convexHull ℝ _ ⟨_, rfl⟩
  have hk : ∀ p : V × (A ⊕ C), w860049 (w767405 s B σ') (D ×ˢ univ) ρ p ≤ w767405 s B (s u) p := by
    rintro ⟨v, c | c⟩
    · exact w944201 _ _ _ _
    by_cases w573381 : v ∈ B
    swap
    · simp [w767405, w573381]
    by_cases hvu : s v ≤ s u
    · simpa [w860049, D, w767405, w573381, hvu, sup_eq_right.2 (hvu.trans h)] using hρ
    have h' := (hnext v w573381).resolve_left hvu
    simp [w860049, D, w767405, w573381, hvu, sup_eq_left.2 h', sup_eq_left.2 (h.trans h')]
  have anti := w852201 G w (fun p => y p.1 + k p.2) hk
  have hcb := mul_le_mul_of_nonneg_left w086498 (sub_nonneg.2 hc)
  rw [e1, e2] at tell
  linarith

theorem w913828 [Nonempty Ω] [Nonempty A] (hs : ∀ v, w285412 Γ (s v)) (ht : ∀ v ∈ B, v746880 Γ (s v))
    (ξ : V → ℝ) (hξ : ∀ v ∈ B, ∀ v' ∈ B, ξ v ≤ ξ v' → s v ≤ s v') {u : V} (hu : u ∈ B) :
    w255801 G w (fun p => y p.1 + k p.2) (w767405 s B (s u)) ≤
      w255801 G w (fun p => y p.1 + k p.2) (w767405 s B ⊤) + (w844658 k - w844658 (k ∘ .inl)) * v923614 (s u) := by
  classical
  induction hn : (B.filter fun v => ¬ s v ≤ s u).card using Nat.strong_induction_on
    generalizing u with
  | _ n ih =>
    rcases (B.filter fun v => ¬ s v ≤ s u).eq_empty_or_nonempty with hE | hE
    · have := w041440 G w y k hu (hs u) w169290 ((ht u hu).mono le_top) le_top fun v w573381 =>
        .inl (not_not.1 (filter_eq_empty_iff.1 hE w573381))
      rw [w067193] at this
      linarith
    obtain ⟨u', w853539, w159613⟩ := exists_min_image _ ξ hE
    obtain ⟨w487988, hu'⟩ := mem_filter.1 w853539
    have hle : s u ≤ s u' := (le_total (ξ u) (ξ u')).elim (hξ u hu u' w487988) fun h' =>
      absurd (hξ u' w487988 u hu h') hu'
    have hlt : (B.filter fun v => ¬ s v ≤ s u').card < n := hn ▸ card_lt_card
      ⟨fun v w573381 => mem_filter.2 ⟨(mem_filter.1 w573381).1, fun h' => (mem_filter.1 w573381).2 (h'.trans hle)⟩,
        fun h' => (mem_filter.1 (h' w853539)).2 le_rfl⟩
    have ih' := ih _ hlt (u := u') w487988 rfl
    have step := w041440 G w y k hu (hs u) (hs u') (ht u' w487988) hle fun v w573381 => by
      by_cases hc : s v ≤ s u
      · exact .inl hc
      · exact .inr (hξ u' w487988 v w573381 (w159613 v (mem_filter.2 ⟨w573381, hc⟩)))
    linarith

end w357961.v174784.v921000
