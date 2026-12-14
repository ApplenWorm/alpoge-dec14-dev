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
    {p : G × J} (e : w620623 Ψ o = some p) : w319538 Ψ c p = c o := by
  funext t
  exact w252973 h.w620623 e
lemma w564150 {O G P C : Type} [Fintype O] {Ψ : O → Option (G × (J ⊕ P))} {c : O → C → F} {p : G × J} {t : C}
    (e : w319538 Ψ c p t = 1) : ∃ o, w620623 Ψ o = some p := by
  exact w641808 e

lemma w328781.w674535 {R : Type} {e : J ≃ Fin n} {k : J → R} (h : w328781 e k) (r : R) (m j : ℕ) :
    m * v990159 (fun s => k s = r ∧ (e s : ℕ) % m = j) ≤ v990159 (k · = r) + m := by
  set f : J → ℕ := fun s => (e s : ℕ) with hf
  have hi : Function.Injective f := fun a b hab => e.injective (Fin.ext hab)
  have key := Comp.w674535 (q := m) (j := j) ((univ.filter (k · = r)).image f) ?_
  · rw [Finset.filter_image, card_image_of_injective _ hi, card_image_of_injective _ hi, filter_filter] at key
    unfold v990159
    simpa [mul_comm, f] using key
  · intro a ha c hc x hax hxc
    simp only [mem_image, mem_filter, mem_univ, true_and] at ha hc ⊢
    obtain ⟨w537118, ha, rfl⟩ := ha
    obtain ⟨sc, hc, rfl⟩ := hc
    have hx : x < n := lt_of_le_of_lt hxc (e sc).2
    refine ⟨e.symm ⟨x, hx⟩, ?_, by simp [f]⟩
    rw [h w537118 (e.symm ⟨x, hx⟩) sc (by simpa [f, Fin.le_def] using hax) (by simpa [f, Fin.le_def] using hxc)
      (ha.trans hc.symm), ha]

def shift (e : J ≃ Fin n) (m : ℕ) (ι : ℕ → v188849 T) : J ⊕ J' → v188849 T := Sum.elim (fun s => ι (e s % m)) 0

lemma w797732 (e : J ≃ Fin n) {m : ℕ} (hm : 0 < m) (ι : ℕ → v188849 T) (c : v188849 T × J → Option (Fin b) → F)
    (k : v188849 T → J → Option (Fin b) → F) (φ : v188849 T → J → Option (J ⊕ J'))
    (hφ : ∀ g, w492574 (k g) (fun a => c (g, a)) (φ g)) (hk : ∀ g, w328781 e (k g)) (γ : Fin b → F) (g : v188849 T) :
    m * v990159 (fun s => w319538 (w672876 (shift e m ι) φ) c (g, s) = v089970 γ) ≤
      ∑ j ∈ range m, v990159 (k (g - ι j) · = v089970 γ) + m * m := by
  have hΨ : w356089 (w672876 (shift e m ι) φ) := w356089.w672876 fun g => (hφ g).inj
  have sub : (univ.filter fun s => w319538 (w672876 (shift e m ι) φ) c (g, s) = v089970 γ) ⊆
      (range m).biUnion fun j => univ.filter fun s => k (g - ι j) s = v089970 γ ∧ (e s : ℕ) % m = j := by
    intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    have h1 : w319538 (w672876 (shift e m ι) φ) c (g, s) none = 1 := by rw [hs]; rfl
    obtain ⟨o, ho⟩ := w564150 h1
    have hc := w248751 hΨ c ho
    rw [w217403, w155664] at ho
    obtain ⟨hm1, w304552⟩ := ho
    have w122121 : o.1 = g - ι ((e s : ℕ) % m) := eq_sub_of_add_eq w304552
    have w036682 := ((hφ o.1).key o.2 s hm1).1
    simp only [mem_biUnion, mem_range, mem_filter, mem_univ, true_and]
    refine ⟨(e s : ℕ) % m, Nat.mod_lt _ hm, ?_, rfl⟩
    rw [← w122121, ← w036682, ← hs, hc]
  calc m * v990159 (fun s => w319538 (w672876 (shift e m ι) φ) c (g, s) = v089970 γ)
      ≤ m * ∑ j ∈ range m, v990159 (fun s => k (g - ι j) s = v089970 γ ∧ (e s : ℕ) % m = j) :=
        Nat.mul_le_mul_left _ (by unfold v990159; convert (card_le_card sub).trans card_biUnion_le)
    _ = ∑ j ∈ range m, m * v990159 (fun s => k (g - ι j) s = v089970 γ ∧ (e s : ℕ) % m = j) := mul_sum _ _ _
    _ ≤ ∑ j ∈ range m, (v990159 (k (g - ι j) · = v089970 γ) + m) := sum_le_sum fun j _ => (hk _).w674535 _ _ _
    _ = _ := by rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]

lemma w248465 {G : Type} [Fintype G] [AddCommGroup G] {m₁ m₂ p : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (ι₁ ι₂ : ℕ → G)
    (hι : ∀ i < m₁, ∀ j < m₂, ∀ i' < m₁, ∀ j' < m₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j')
    (a₀ a₁ a₂ : G → ℕ) (e₀ : ∑ g, a₀ g ≤ p * (m₁ * m₂))
    (e₁ : ∀ g, m₁ * a₁ g ≤ ∑ i ∈ range m₁, a₀ (g - ι₁ i) + m₁ * m₁)
    (e₂ : ∀ g, m₂ * a₂ g ≤ ∑ j ∈ range m₂, a₁ (g - ι₂ j) + m₂ * m₂) (g : G) : a₂ g ≤ p + m₁ + m₂ := by
  have inj : ∑ j ∈ range m₂, ∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) ≤ ∑ g, a₀ g := by
    rw [← sum_product', ← sum_image (f := a₀) (g := fun x : ℕ × ℕ => g - ι₂ x.1 - ι₁ x.2)]
    · exact sum_le_sum_of_subset (subset_univ _)
    · intro x hx y hy hxy
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hx hy
      have h' : ι₁ x.2 + ι₂ x.1 = ι₁ y.2 + ι₂ y.1 := by
        simp only at hxy; rw [sub_sub, sub_sub, sub_right_inj] at hxy; rw [add_comm, hxy, add_comm]
      obtain ⟨a, b⟩ := hι x.2 hx.2 x.1 hx.1 y.2 hy.2 y.1 hy.1 h'
      exact Prod.ext b a
  have s1 : m₁ * (m₂ * a₂ g) ≤ m₁ * ∑ j ∈ range m₂, a₁ (g - ι₂ j) + m₁ * (m₂ * m₂) := by
    rw [← mul_add]; exact Nat.mul_le_mul_left _ (e₂ g)
  have s2 : m₁ * ∑ j ∈ range m₂, a₁ (g - ι₂ j) ≤
      ∑ j ∈ range m₂, ∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) + m₂ * (m₁ * m₁) := by
    rw [mul_sum]
    calc ∑ j ∈ range m₂, m₁ * a₁ (g - ι₂ j) ≤ ∑ j ∈ range m₂, (∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) + m₁ * m₁) :=
          sum_le_sum fun j _ => e₁ _
      _ = _ := by rw [sum_add_distrib, sum_const, card_range, smul_eq_mul]
  have : m₁ * m₂ * a₂ g ≤ m₁ * m₂ * (p + m₁ + m₂) := by nlinarith
  exact le_of_mul_le_mul_left this (by positivity)

lemma w394379 {T₁ T₂ : ℕ} (h : T₁ + T₂ = T) : ∃ ι₁ ι₂ : ℕ → v188849 T, ∀ i < 2 ^ T₁, ∀ j < 2 ^ T₂, ∀ i' < 2 ^ T₁,
    ∀ j' < 2 ^ T₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j' := by
  subst h
  refine ⟨fun i => Fin.append (w687516 T₁ i) 0, fun j => Fin.append 0 (w687516 T₂ j), ?_⟩
  intro i hi j hj i' hi' j' hj' e
  have e1 : w687516 T₁ i = w687516 T₁ i' := funext fun x => by simpa using congrFun e (Fin.castAdd T₂ x)
  have e2 : w687516 T₂ j = w687516 T₂ j' := funext fun x => by simpa using congrFun e (Fin.natAdd T₁ x)
  exact ⟨by rw [← w042790 hi, e1, w042790 hi'], by rw [← w042790 hj, e2, w042790 hj']⟩

end
end w357961.v810778.w877358
