module

public import P.M93018

@[expose] public section

namespace w357961.v810778.w877358
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.v509967

variable {J J' : Type} [Fintype J] {n b T : ℕ}

lemma w248751 {O G P C : Type} [Fintype O] {Ψ : O → Option (G × (J ⊕ P))} (h : w356089 Ψ) (c : O → C → F) {o : O}
    {p : G × J} (e : w620623 Ψ o = some p) : w319538 Ψ c p = c o := funext fun _ => w252973 h.w620623 e
lemma w564150 {O G P C : Type} [Fintype O] {Ψ : O → Option (G × (J ⊕ P))} {c : O → C → F} {p : G × J} {t : C}
    (e : w319538 Ψ c p t = 1) : ∃ o, w620623 Ψ o = some p := w641808 e

lemma w328781.w674535 {R : Type} {e : J ≃ Fin n} {k : J → R} (h : w328781 e k) (r : R) (m j : ℕ) :
    m * v990159 (fun s => k s = r ∧ (e s : ℕ) % m = j) ≤ v990159 (k · = r) + m := by
  have hi : Function.Injective fun s => (e s : ℕ) := Fin.val_injective.comp e.injective
  have := Comp.w674535 (q := m) (j := j) (({s | k s = r} : Finset J).image fun s => (e s : ℕ)) (by
    simp only [mem_image, mem_filter, mem_univ, true_and]
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s'', hs'', rfl⟩ i l l'
    have hi : i < n := l'.trans_lt (e s'').2
    exact ⟨e.symm ⟨i, hi⟩, (h s _ s'' (by simpa [Fin.le_def] using l) (by simpa [Fin.le_def] using l')
      (hs.trans hs''.symm)).trans hs, by simp⟩)
  rwa [filter_image, card_image_of_injective _ hi, card_image_of_injective _ hi, filter_filter, w894181, w894181,
    mul_comm] at this

def shift (e : J ≃ Fin n) (m : ℕ) (ι : ℕ → v188849 T) : J ⊕ J' → v188849 T := Sum.elim (fun s => ι (e s % m)) 0

lemma w797732 (e : J ≃ Fin n) {m : ℕ} (hm : 0 < m) (ι : ℕ → v188849 T) (c : v188849 T × J → Option (Fin b) → F)
    (k : v188849 T → J → Option (Fin b) → F) (φ : v188849 T → J → Option (J ⊕ J'))
    (hφ : ∀ g, w492574 (k g) (fun a => c (g, a)) (φ g)) (hk : ∀ g, w328781 e (k g)) (γ : Fin b → F) (g : v188849 T) :
    m * v990159 (fun s => w319538 (w672876 (shift e m ι) φ) c (g, s) = v089970 γ) ≤
      ∑ j ∈ range m, v990159 (k (g - ι j) · = v089970 γ) + m * m := by
  have h1 : v990159 (fun s => w319538 (w672876 (shift e m ι) φ) c (g, s) = v089970 γ) ≤
      ∑ j ∈ range m, v990159 fun s => k (g - ι j) s = v089970 γ ∧ (e s : ℕ) % m = j := by
    simp only [← w894181]
    refine (card_le_card fun s hs => ?_).trans card_biUnion_le
    have hs := (mem_filter.1 hs).2
    obtain ⟨o, ho⟩ := w564150 (w551054.1 hs).1
    rw [w248751 (w356089.w672876 fun g => (hφ g).inj) c ho] at hs
    obtain ⟨e1, e2⟩ := w155664.1 (w217403.1 ho)
    refine mem_biUnion.2 ⟨e s % m, mem_range.2 (Nat.mod_lt _ hm), mem_filter.2 ⟨mem_univ _, ?_, rfl⟩⟩
    rw [show g - ι (e s % m) = o.1 from (eq_sub_of_add_eq e2).symm, ← ((hφ o.1).key _ _ e1).1, hs]
  refine (Nat.mul_le_mul_left m h1).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun j _ => (hk (g - ι j)).w674535 (v089970 γ) m j).trans (by simp [sum_add_distrib])

lemma w248465 {G : Type} [Fintype G] [AddCommGroup G] {m₁ m₂ p : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (ι₁ ι₂ : ℕ → G)
    (hι : ∀ i < m₁, ∀ j < m₂, ∀ i' < m₁, ∀ j' < m₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j')
    (a₀ a₁ a₂ : G → ℕ) (e₀ : ∑ g, a₀ g ≤ p * (m₁ * m₂))
    (e₁ : ∀ g, m₁ * a₁ g ≤ ∑ i ∈ range m₁, a₀ (g - ι₁ i) + m₁ * m₁)
    (e₂ : ∀ g, m₂ * a₂ g ≤ ∑ j ∈ range m₂, a₁ (g - ι₂ j) + m₂ * m₂) (g : G) : a₂ g ≤ p + m₁ + m₂ := by
  have h3 : ∑ j ∈ range m₂, ∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) ≤ ∑ g, a₀ g := by
    rw [← sum_product', ← sum_image (g := fun x : ℕ × ℕ => g - ι₂ x.1 - ι₁ x.2) fun x hx y hy e => ?_]
    · exact sum_le_sum_of_subset (subset_univ _)
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [sub_sub, sub_right_inj, add_comm (ι₂ _)] at e
    exact Prod.ext (hι _ hx.2 _ hx.1 _ hy.2 _ hy.1 e).2 (hι _ hx.2 _ hx.1 _ hy.2 _ hy.1 e).1
  have h4 := sum_le_sum fun j (_ : j ∈ range m₂) => e₁ (g - ι₂ j)
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum] at h4
  refine Nat.le_of_mul_le_mul_left (c := m₁ * m₂) ?_ (Nat.mul_pos h₁ h₂)
  nlinarith [Nat.mul_le_mul_left m₁ (e₂ g)]

lemma w394379 {T₁ T₂ : ℕ} (h : T₁ + T₂ = T) : ∃ ι₁ ι₂ : ℕ → v188849 T, ∀ i < 2 ^ T₁, ∀ j < 2 ^ T₂, ∀ i' < 2 ^ T₁,
    ∀ j' < 2 ^ T₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j' := by
  subst h
  refine ⟨fun i => Fin.append (w687516 T₁ i) 0, fun j => Fin.append 0 (w687516 T₂ j), fun i hi j hj i' hi' j' hj' e => ⟨?_, ?_⟩⟩
  · rw [← w042790 hi, ← w042790 hi']
    exact congrArg w733006 (funext fun t => by simpa using congrFun e (t.castAdd T₂))
  · rw [← w042790 hj, ← w042790 hj']
    exact congrArg w733006 (funext fun t => by simpa using congrFun e (t.natAdd T₁))

end
end w357961.v810778.w877358
