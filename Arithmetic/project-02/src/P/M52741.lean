import P.M74189
noncomputable section
namespace w439130.w618655
open scoped Classical

namespace w361217
variable {P : Type} [v074912 P]

def w428709 {P' : Type} [v074912 P'] (V : P → Type) (ρ : P' → P) (h : w733139 ρ) :
    Hom ((w289150.v929462 P').v952775 fun π => V (ρ π)) ((w289150.v929462 P).v952775 V) :=
  ⟨ρ, h, fun x => x, fun _ v => v, fun _ _ _ r => r⟩

def w361496 {Γ' : w289150} {V I : P → Type} (ρ : Hom Γ' ((w289150.v929462 P).v952775 V)) (j : ∀ π, I (ρ.par π)) :
    Hom Γ' ((w289150.v929462 (Σ π, I π)).v952775 fun p => V p.1) :=
  ⟨fun π => ⟨ρ.par π, j π⟩, ρ.w050328.w734068 j, fun x => ρ.pt x, ρ.var, ρ.rep⟩

theorem congr' {V : P → Type} {φ ψ : ∀ π (τ : v359570 (V π)), τ.k} (h : w851393 V φ) (e : ∀ π τ, ψ π τ = φ π τ) :
    w851393 V ψ := by
  have : ψ = φ := funext fun π => funext fun τ => e π τ
  subst this
  exact h

theorem w612716 {P' : Type} [v074912 P'] {V : P → Type} {φ : ∀ π (τ : v359570 (V π)), τ.k} {ρ : P' → P} (h : w851393 V φ)
    (t : w733139 ρ) : w851393 (fun π => V (ρ π)) fun π => φ (ρ π) :=
  ⟨fun π τ τ' σ e => h.map (ρ π) τ τ' σ e, h.w780666.pull (w428709 V ρ t)⟩

theorem v541608 {α β : Type} (x : α ⊕ β) (h : ¬∃ a, x = .inl a) : ∃ b, x = .inr b := by
  cases x with
  | inl a => exact absurd ⟨a, rfl⟩ h
  | inr b => exact ⟨b, rfl⟩

theorem w810449 (p : P → Prop) {c₁ : {π // p π} → ℕ} {c₂ : {π // ¬p π} → ℕ} (t₁ : w733139 c₁) (t₂ : w733139 c₂) :
    w733139 fun π => if h : p π then c₁ ⟨π, h⟩ else c₂ ⟨π, h⟩ := by
  obtain ⟨B₁, k₁, m₁, b₁⟩ := t₁
  obtain ⟨B₂, k₂, m₂, b₂⟩ := t₂
  refine ⟨fun n => B₁ n + B₂ n, Primrec.nat_add.to_comp.comp k₁ k₂, m₁.add m₂, fun π => ?_⟩
  dsimp only
  by_cases h : p π
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    exact (b₁ ⟨π, h⟩).trans (Nat.le_add_right _ _)
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    exact (b₂ ⟨π, h⟩).trans (Nat.le_add_left _ _)

theorem cases' {V : P → Type} {f : ∀ π (τ : v359570 (V π)), τ.k} (p : P → Prop)
    (h₁ : w851393 (fun π : {π // p π} => V π.1) fun π => f π.1)
    (h₂ : w851393 (fun π : {π // ¬p π} => V π.1) fun π => f π.1) : w851393 V f := by
  refine ⟨fun π τ τ' σ e => ?_, ?_⟩
  · by_cases hp : p π
    · exact h₁.map ⟨π, hp⟩ τ τ' σ e
    · exact h₂.map ⟨π, hp⟩ τ τ' σ e
  obtain ⟨c₁, t₁, d₁⟩ := h₁.w780666
  obtain ⟨c₂, t₂, d₂⟩ := h₂.w780666
  refine ⟨_, w810449 p t₁ t₂, fun π => ?_⟩
  by_cases hp : p π
  · obtain ⟨R, d, e⟩ := d₁ ⟨π, hp⟩
    refine ⟨R, ?_, e⟩
    rw [dite_eq_left_of_eq_true (eq_true hp)]
    exact d
  · obtain ⟨R, d, e⟩ := d₂ ⟨π, hp⟩
    refine ⟨R, ?_, e⟩
    rw [dite_eq_right_of_eq_false (eq_false hp)]
    exact d

theorem w189671 (hd : w081967) {V : P → Type} (a : ∀ π, V π) :
    w537421 ((w289150.v929462 P).v952775 V) fun π x => x.2 (a π) :=
  (hd.var (Γ := w289150.v929462 P) V).v601682 (Hom.v419109 _) a

end w361217

open w361217 in
theorem w346374 : w850319 := by
  intro hd ht
  refine
    { pull := fun h t => w612716 h t
      atom := fun a => ⟨fun π τ τ' σ e => by rw [e]; rfl, w189671 hd a⟩
      nat := fun hn => ⟨fun π τ τ' σ _ => (map_natCast σ _).symm, ht.nat hn⟩
      zero := ⟨fun π τ τ' σ _ => (map_zero σ).symm, ht.zero⟩
      one := ⟨fun π τ τ' σ _ => (map_one σ).symm, ht.one⟩
      add := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_add, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.add hf.w780666 hg.w780666⟩
      sub := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_sub, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.sub hf.w780666 hg.w780666⟩
      mul := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_mul, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.mul hf.w780666 hg.w780666⟩
      div := fun hf hg => ⟨fun π τ τ' σ e => by rw [map_div₀, hf.map π τ τ' σ e, hg.map π τ τ' σ e],
        ht.div hf.w780666 hg.w780666⟩
      pow := fun hf hn => ⟨fun π τ τ' σ e => by rw [map_pow, hf.map π τ τ' σ e], ht.pow hf.w780666 hn⟩
      cases := fun p h₁ h₂ => cases' p h₁ h₂
      elim := ?_
      ite := ?_
      prod := ?_
      det := ?_ }
  · intro P _ V I J f j hI w513829
    refine cases' (fun π => ∃ a, j π = .inl a) ?_ ?_
    · refine congr' (hI _ Subtype.val (w733139.val .id') fun π => Classical.choose π.2) fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec π.2)
    · refine congr' (w513829 _ Subtype.val (w733139.val .id') fun π => Classical.choose (v541608 _ π.2)) fun π τ => ?_
      exact congrArg (f π.1 τ) (Classical.choose_spec (v541608 _ π.2))
  · intro P _ V I S f g hS hf hg
    refine ⟨fun π τ τ' σ e => ?_, ?_⟩
    · have hs : S π τ' = σ ∘ S π τ := funext fun i => hS.2.map ⟨π, i⟩ τ τ' σ e
      by_cases h0 : S π τ = 0
      · have h1 : S π τ' = 0 := by
          rw [hs, h0]
          funext i
          simp
        rw [if_pos h1, if_pos h0]
        exact hf.map π τ τ' σ e
      · have h1 : ¬S π τ' = 0 := fun h => h0 (funext fun i => by simpa [hs] using congrFun h i)
        rw [if_neg h1, if_neg h0]
        exact hg.map π τ τ' σ e
    · refine ht.ite ?_ hf.w780666 hg.w780666
      exact v282432.congr (e := fun π x => funext_iff)
        (hd.w342952 hS.1 fun Γ' ρ j => ht.eq (hS.2.w780666.pull (w361496 ρ j)) ht.zero)
  · intro P _ V I _ S hS
    refine ⟨fun π τ τ' σ e => ?_, ?_⟩
    · rw [map_prod]
      exact Finset.prod_congr rfl fun i _ => hS.2.map ⟨π, i⟩ τ τ' σ e
    · refine ht.prod ?_ fun Γ' ρ j _ => hS.2.w780666.pull (w361496 ρ j)
      exact hS.1.2.v558824 fun π => by rw [Finset.card_univ, Nat.card_eq_fintype_card]
  · intro P _ V n M hn hM
    have A := hM (Σ π, Fin (n π) × Fin (n π)) Sigma.fst (w733139.v754757 .id') Sigma.snd
    refine ⟨fun π τ τ' σ e => ?_, ?_⟩
    · rw [RingHom.map_det]
      congr 1
      ext a b
      exact A.map ⟨π, (a, b)⟩ τ τ' σ e
    · exact ht.det hn (w431947.intro fun Γ' ρ j => A.w780666.pull (w361496 ρ j))

end w439130.w618655
