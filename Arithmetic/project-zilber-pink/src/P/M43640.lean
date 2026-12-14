import Mathlib
import P.M61624
import P.M15043
import P.M81667
import P.M78181
import P.M82089
import P.M76645

set_option autoImplicit false

namespace w581521.w608183
open Matrix
open L (w954675)

section w551107
variable {Γ : Type} [Group Γ]

theorem w601358 (H H₀ L : Subgroup Γ) (s : Finset Γ)
    (hcov : ∀ g ∈ L, ∃ a ∈ s, a⁻¹ * g ∈ H₀) (hH : ∀ g ∈ L, ∀ g' ∈ L, g⁻¹ * g' ∈ H₀ → g⁻¹ * g' ∈ H) :
    H.relIndex L ≠ 0 ∧ H.relIndex L ≤ s.card := by
  classical
  let f : L ⧸ H.subgroupOf L → s := fun q =>
    ⟨(hcov _ (Quotient.out q).2).choose, (hcov _ (Quotient.out q).2).choose_spec.1⟩
  have hf : Function.Injective f := by
    intro q₁ q₂ h
    have e : (hcov _ (Quotient.out q₁).2).choose = (hcov _ (Quotient.out q₂).2).choose := congrArg Subtype.val h
    have h1 := (hcov _ (Quotient.out q₁).2).choose_spec.2
    have h2 := (hcov _ (Quotient.out q₂).2).choose_spec.2
    rw [e] at h1
    have h3 : ((Quotient.out q₁ : L) : Γ)⁻¹ * (Quotient.out q₂ : L) ∈ H₀ := by
      have := H₀.mul_mem (H₀.inv_mem h1) h2
      simpa [mul_assoc] using this
    have h4 := hH _ (Quotient.out q₁).2 _ (Quotient.out q₂).2 h3
    rw [← QuotientGroup.out_eq' q₁, ← QuotientGroup.out_eq' q₂]
    exact QuotientGroup.eq.2 (by simpa [Subgroup.mem_subgroupOf] using h4)
  haveI : Finite (L ⧸ H.subgroupOf L) := Finite.of_injective f hf
  refine ⟨Subgroup.index_ne_zero_of_finite, ?_⟩
  have := Nat.card_le_card_of_injective f hf
  simpa [Subgroup.relIndex, Subgroup.index] using this

theorem w454516 {X ι : Type} (A : Set X) (s : Finset ι) (F : ι → X) (h : ∀ y ∈ A, ∃ a ∈ s, F a = y) :
    A.Finite ∧ A.ncard ≤ s.card := by
  classical
  have sub : A ⊆ F '' (s : Set ι) := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := h y hy
    exact ⟨a, ha, rfl⟩
  have fin : (F '' (s : Set ι)).Finite := s.finite_toSet.image F
  refine ⟨fin.subset sub, ?_⟩
  calc A.ncard ≤ (F '' (s : Set ι)).ncard := Set.ncard_le_ncard sub fin
    _ ≤ (s : Set ι).ncard := Set.ncard_image_le s.finite_toSet
    _ = s.card := Set.ncard_coe_finset s

def w586242 {X : Type} [MulAction Γ X] (Q : Subgroup Γ) (x : X) : Set X := {y | ∃ q ∈ Q, q • x = y}

theorem w126913 {X : Type} [MulAction Γ X] (Q : Subgroup Γ) (x : X) :
    (w586242 Q x).ncard = (MulAction.stabilizer Γ x).relIndex Q := by
  have e1 : MulAction.stabilizer Q x = (MulAction.stabilizer Γ x).subgroupOf Q := by
    ext q
    simp [Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff, Subgroup.smul_def]
  have e2 : MulAction.orbit Q x = w586242 Q x := by
    ext y
    simp only [MulAction.mem_orbit_iff, w586242, Set.mem_setOf_eq]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨q, q.2, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, rfl⟩
  rw [← e2, ← MulAction.index_stabilizer, e1]
  rfl

theorem w438094 {X α : Type} (P : Set α) (Y : Finset X) (φ : α → X) (hφ : ∀ k ∈ P, φ k ∈ Y)
    (R : α → α → Prop) (hrefl : ∀ k ∈ P, R k k) (hsymm : ∀ k ∈ P, ∀ k' ∈ P, R k k' → R k' k)
    (hsep : ∀ k ∈ P, ∀ k' ∈ P, φ k = φ k' → R k k') (N : ℕ)
    (hN : ∀ k' ∈ P, ∃ T : Finset X, T.card ≤ N ∧ ∀ k ∈ P, R k k' → φ k ∈ T)
    (hY : ∀ y ∈ Y, ∃ k ∈ P, φ k = y) :
    ∃ S : Finset α, (∀ k ∈ S, k ∈ P) ∧ (∀ k ∈ S, ∀ k' ∈ S, R k k' → k = k') ∧ Y.card ≤ N * S.card := by
  classical
  let Ind : Finset α → Prop := fun S => (∀ k ∈ S, k ∈ P) ∧ (∀ k ∈ S, ∀ k' ∈ S, R k k' → k = k')
  have bound : ∀ S, Ind S → S.card ≤ Y.card := by
    intro S hS
    refine Finset.card_le_card_of_injOn φ (fun k hk => hφ k (hS.1 k hk)) ?_
    intro k hk k' hk' h
    exact hS.2 k hk k' hk' (hsep k (hS.1 k hk) k' (hS.1 k' hk') h)
  let p : ℕ → Prop := fun m => ∃ S, Ind S ∧ S.card = m
  have p0 : p 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨S, hS, hc⟩ : ∃ S, Ind S ∧ S.card = Nat.findGreatest p Y.card :=
    Nat.findGreatest_spec (P := p) (Nat.zero_le _) p0
  refine ⟨S, hS.1, hS.2, ?_⟩
  have cover : ∀ k ∈ P, ∃ k' ∈ S, R k k' := by
    intro k hk
    by_contra hno
    push_neg at hno
    have w302204 : k ∉ S := fun h => hno k h (hrefl k hk)
    have hI : Ind (insert k S) := by
      refine ⟨?_, ?_⟩
      · intro k₁ h₁
        rcases Finset.mem_insert.1 h₁ with rfl | h₁
        · exact hk
        · exact hS.1 k₁ h₁
      · intro k₁ h₁ k₂ h₂ hr
        rcases Finset.mem_insert.1 h₁ with e₁ | m₁ <;> rcases Finset.mem_insert.1 h₂ with e₂ | m₂
        · rw [e₁, e₂]
        · subst e₁; exact absurd hr (hno k₂ m₂)
        · subst e₂; exact absurd (hsymm k₁ (hS.1 k₁ m₁) k₂ hk hr) (hno k₁ m₁)
        · exact hS.2 k₁ m₁ k₂ m₂ hr
    have h1 : (insert k S).card = S.card + 1 := Finset.card_insert_of_notMem w302204
    have h2 : S.card + 1 ≤ Nat.findGreatest p Y.card := by
      apply Nat.le_findGreatest
      · rw [← h1]; exact bound _ hI
      · exact ⟨_, hI, h1⟩
    rw [← hc] at h2
    omega
  let T : α → Finset X := fun k' => if h : k' ∈ P then (hN k' h).choose else ∅
  have hT : ∀ k' ∈ S, (T k').card ≤ N := by
    intro k' hk'
    simp only [T, dif_pos (hS.1 k' hk')]
    exact (hN k' (hS.1 k' hk')).choose_spec.1
  have sub : Y ⊆ S.biUnion T := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := hY y hy
    obtain ⟨k', hk', hr⟩ := cover k hk
    refine Finset.mem_biUnion.2 ⟨k', hk', ?_⟩
    simp only [T, dif_pos (hS.1 k' hk')]
    exact (hN k' (hS.1 k' hk')).choose_spec.2 k hk hr
  calc Y.card ≤ (S.biUnion T).card := Finset.card_le_card sub
    _ ≤ ∑ k' ∈ S, (T k').card := Finset.card_biUnion_le
    _ ≤ ∑ w748409 ∈ S, N := Finset.sum_le_sum hT
    _ = N * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem w465373 {X : Type} [DecidableEq X] (W : Finset X) (O : X → Finset X) (hO : ∀ y ∈ W, y ∈ O y ∧ O y ⊆ W)
    (hdis : ∀ y ∈ W, ∀ y' ∈ W, O y = O y' ∨ Disjoint (O y) (O y')) :
    ∑ o ∈ W.image O, o.card = W.card := by
  have e : (W.image O).biUnion id = W := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_image, id]
    constructor
    · rintro ⟨o, ⟨y', hy', rfl⟩, hy⟩
      exact (hO y' hy').2 hy
    · intro hy
      exact ⟨O y, ⟨y, hy, rfl⟩, (hO y hy).1⟩
  rw [← Finset.card_biUnion]
  · exact congrArg Finset.card e
  · intro o₁ h₁ o₂ h₂ w713276
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.1 h₂
    rcases hdis y₁ hy₁ y₂ hy₂ with h | h
    · exact absurd h w713276
    · exact h

end w551107

section w609556
open Matrix

theorem w839140 {l : ℕ} [Fact l.Prime] (m : ℕ) (h3 : l = 3 → 0 < m) : ((l : ℝ) ^ m)⁻¹ ≤ ‖(3 : ℚ_[l])‖ := by
  have w239942 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  by_cases hl : l = 3
  · subst hl
    have hm := h3 rfl
    have e : ‖(3 : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
      have := Padic.norm_p (p := 3)
      simpa using this
    rw [e]
    push_cast
    exact inv_anti₀ (by norm_num) (le_self_pow₀ (by norm_num) hm.ne')
  · have hnd : ¬ ((l : ℤ) ∣ 3) := by
      intro hd
      have : l ∣ 3 := by exact_mod_cast hd
      rcases (Nat.dvd_prime Nat.prime_three).1 this with h | h
      · exact (Fact.out : l.Prime).one_lt.ne' h
      · exact hl h
    have h1 : ¬ ‖((3 : ℤ) : ℚ_[l])‖ < 1 := fun h => hnd (Padic.norm_intCast_lt_one_iff.1 h)
    have h2 : (1 : ℝ) ≤ ‖(3 : ℚ_[l])‖ := by
      push_cast at h1
      exact not_lt.1 h1
    exact (inv_le_one_of_one_le₀ (one_le_pow₀ w239942)).trans h2

theorem w014765 {n : ℕ} (L : w148367 n) {l : ℕ} [Fact l.Prime] {c β : ℕ} (h : v364617 L (w972854 l) c ((l : ℝ) ^ β)) :
    l = 3 → 0 < β := by
  intro hl
  subst hl
  rcases Nat.eq_zero_or_pos β with h0 | h0
  · exfalso
    subst h0
    obtain ⟨hc, h1⟩ := h
    have w514565 : (w825663 L ℚ_[3]).det =
        Int.castRingHom ℚ_[3] ((Matrix.of fun i j => (L.c i * L.c j).trace : Matrix (Fin n) (Fin n) ℤ).det) := by
      rw [RingHom.map_det]
      congr 1
    have hd : ‖(w825663 L ℚ_[3]).det‖ ≤ 1 := by
      rw [w514565]
      exact Padic.norm_int_le_one _
    have w672845 : ((3 : ℕ) : ℤ) ^ 1 ∣ (((2 * c).factorial : ℕ) : ℤ) := by
      rw [pow_one]
      exact_mod_cast Nat.dvd_factorial (by norm_num) (by omega : 3 ≤ 2 * c)
    have hf := (Padic.norm_int_le_pow_iff_dvd (p := 3) (((2 * c).factorial : ℕ) : ℤ) 1).2 w672845
    have hf' : ‖(((2 * c).factorial : ℕ) : ℚ_[3])‖ ≤ (3 : ℝ)⁻¹ := by
      simpa using hf
    have w573381 : (w972854 3).ν (((2 * c).factorial : ℚ_[3]) * (w825663 L ℚ_[3]).det) ≤ (3 : ℝ)⁻¹ := by
      show ‖(((2 * c).factorial : ℚ_[3]) * (w825663 L ℚ_[3]).det)‖ ≤ (3 : ℝ)⁻¹
      rw [norm_mul]
      calc _ ≤ (3 : ℝ)⁻¹ * 1 := mul_le_mul hf' hd (norm_nonneg _) (by norm_num)
        _ = _ := mul_one _
    have : (1 : ℝ) ≤ (3 : ℝ)⁻¹ := by
      have w860464 : (1 : ℝ) ≤ (w972854 3).ν (((2 * c).factorial : ℚ_[3]) * (w825663 L ℚ_[3]).det) := by
        simpa using h1
      exact w860464.trans w573381
    norm_num at this
  · exact h0

theorem w472014 {n : ℕ} {K : Type} [Field K] {v : Val K} {r r' : ℝ} {A : Matrix (Fin n) (Fin n) K}
    (h : w779333 v r A) (hr : r ≤ r') : w779333 v r' A := fun i j => (h i j).trans hr

theorem w177617 {n : ℕ} {K : Type} [Field K] {v : Val K} {r r' : ℝ} {x : w295602 n K}
    (h : v080436 v r x) (hr : r ≤ r') : v080436 v r' x := fun i => (h i).trans hr

theorem w265564 {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} {x : w295602 n K}
    (h : v080436 v r x) : v080436 v r (-x) := fun i => by rw [Pi.neg_apply, AbsoluteValue.map_neg]; exact h i

theorem w048666 {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} {x y : w295602 n K}
    (h : v080436 v r x) (h' : v080436 v r y) : v080436 v r (x - y) := by
  rw [sub_eq_add_neg]; exact h.add (w265564 h')

theorem w916165 {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} {A B : Matrix (Fin n) (Fin n) K}
    (h : w779333 v r A) (h' : w779333 v r B) : w779333 v r (A - B) := fun i => w048666 (h i) (h' i)

theorem w575549 {n : ℕ} {K : Type} [Field K] {v : Val K} {r : ℝ} (hr : 0 ≤ r) : v080436 v r (0 : w295602 n K) :=
  fun i => by rw [Pi.zero_apply, map_zero]; exact hr

theorem w704461 {n : ℕ} (L : w148367 n) {l : ℕ} [Fact l.Prime] {r r' : ℝ} (h : |r| ≤ |r'|) :
    w943703 L (w972854 l) r ≤ w943703 L (w972854 l) r' := by
  intro g hg
  obtain ⟨hG, hu⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨⟨a1, a2⟩, ⟨w747348, w583709⟩⟩ := (Submonoid.mem_units_iff _ _).1 hu
  exact Subgroup.mem_inf.2 ⟨hG, (Submonoid.mem_units_iff _ _).2 ⟨⟨a1, w472014 a2 h⟩, ⟨w747348, w472014 w583709 h⟩⟩⟩

theorem w391601 {n : ℕ} (L : w148367 n) {l : ℕ} [Fact l.Prime] (h' : w295602 n ℚ_[l]) {r r' : ℝ} (h : |r| ≤ |r'|) :
    w646443 L (w972854 l) h' r ≤ w646443 L (w972854 l) h' r' := by
  intro g hg
  obtain ⟨⟨a1, a2⟩, ⟨w747348, w583709⟩⟩ := (Submonoid.mem_units_iff _ _).1 hg
  refine (Submonoid.mem_units_iff _ _).2 ⟨⟨a1, fun i x m s p q => ?_⟩, ⟨w747348, fun i x m s p q => ?_⟩⟩
  · obtain ⟨y, w223984, y2, w501625⟩ := a2 i x m s p q
    exact ⟨y, w223984, y2, w177617 w501625 (mul_le_mul_of_nonneg_right h p)⟩
  · obtain ⟨y, w223984, y2, w501625⟩ := w583709 i x m s p q
    exact ⟨y, w223984, y2, w177617 w501625 (mul_le_mul_of_nonneg_right h p)⟩

theorem w060081 {n : ℕ} (L : w148367 n) {K : Type} [Field K] {g : w427199 n K} {h : w295602 n K}
    (hc : g * ad L K h = ad L K h * g) (i : ℤ) : ∀ x ∈ lo L h i, g *ᵥ x ∈ lo L h i := by
  have hw : ∀ j, ∀ y ∈ wt L h j, g *ᵥ y ∈ wt L h j := by
    intro j y hy
    rw [wt, Module.End.mem_eigenspace_iff] at hy ⊢
    simp only [Matrix.mulVecLin_apply] at hy ⊢
    rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_smul]
  intro x hx
  have : lo L h i ≤ (lo L h i).comap g.mulVecLin := by
    refine iSup₂_le fun j hj => ?_
    intro y hy
    exact (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j hj) (hw j y hy)
  exact this hx

theorem w576911 {n : ℕ} (L : w148367 n) {K : Type} [Field K] {g : w427199 n K} (hg : w954675 L g) {h : w295602 n K}
    (hh : g *ᵥ h = h) (i : ℤ) : ∀ x ∈ lo L h i, g *ᵥ x ∈ lo L h i := by
  have hc : g * ad L K h = ad L K h * g := by
    have := hg h
    rwa [hh] at this
  exact w060081 L hc i

theorem w100422 {n : ℕ} (L : w148367 n) {l : ℕ} [Fact l.Prime] (h : w295602 n ℚ_[l]) (r : ℝ)
    (g : w872068 n l) (hG : g ∈ G L ℚ_[l]) (hf : g ∈ v817048 h) (w674330 : w779333 (w972854 l) 1 g.1) (w399631 : w779333 (w972854 l) 1 (g⁻¹).1) :
    g ∈ w646443 L (w972854 l) h r := by
  obtain ⟨hH, _⟩ := Subgroup.mem_inf.1 hG
  obtain ⟨h1, h2⟩ := (Submonoid.mem_units_iff _ _).1 hH
  obtain ⟨f1, f2⟩ := (Submonoid.mem_units_iff _ _).1 hf
  refine (Submonoid.mem_units_iff _ _).2 ⟨⟨w674330, fun i x m s p q => ?_⟩, ⟨w399631, fun i x m s p q => ?_⟩⟩
  · refine ⟨g.1 *ᵥ x, w576911 L h1 f1 i x m, ?_, ?_⟩
    · simpa using w674330.v821038 q zero_le_one p
    · rw [sub_self]; exact w575549 (by positivity)
  · refine ⟨(g⁻¹).1 *ᵥ x, w576911 L h2 f2 i x m, ?_, ?_⟩
    · simpa using w399631.v821038 q zero_le_one p
    · rw [sub_self]; exact w575549 (by positivity)

theorem w432574 {n : ℕ} {K : Type} [Field K] {S T : Set (w427199 n K)} (hST : T ⊆ S) {g : GL (Fin n) K}
    (hg : g ∈ v888293 S) : g ∈ v888293 T := by
  obtain ⟨a, b⟩ := (Submonoid.mem_units_iff _ _).1 hg
  exact (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.centralizer_le hST a, Submonoid.centralizer_le hST b⟩

theorem w571136 {n : ℕ} {K : Type} [Field K] {p q : w427199 n K} {g : GL (Fin n) K}
    (hp : g ∈ v888293 {p}) (hq : g ∈ v888293 {q}) : g ∈ v888293 {p, q} := by
  obtain ⟨a, b⟩ := (Submonoid.mem_units_iff _ _).1 hp
  obtain ⟨c, d⟩ := (Submonoid.mem_units_iff _ _).1 hq
  rw [Submonoid.mem_centralizer_iff] at a b c d
  refine (Submonoid.mem_units_iff _ _).2 ⟨?_, ?_⟩ <;> rw [Submonoid.mem_centralizer_iff] <;> intro z hz <;>
    rcases hz with rfl | rfl
  · exact a _ rfl
  · exact c _ rfl
  · exact b _ rfl
  · exact d _ rfl

theorem w220316 {n : ℕ} (L : w148367 n) {l : ℕ} [Fact l.Prime] {g : w872068 n l} (hg : g ∈ w513889 L l) :
    g ∈ G L ℚ_[l] ∧ w779333 (w972854 l) 1 g.1 ∧ w779333 (w972854 l) 1 (g⁻¹).1 := by
  obtain ⟨hG, hu⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨⟨a1, _⟩, ⟨w747348, _⟩⟩ := (Submonoid.mem_units_iff _ _).1 hu
  exact ⟨hG, a1, w747348⟩

theorem w580587 {n : ℕ} (L : w148367 n) {l : ℕ} [Fact l.Prime] {r : ℝ} {g : w872068 n l} (hg : g ∈ w943703 L (w972854 l) r) :
    g ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hg).1

variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l}

theorem w567348 (d : w449706 L l c a β B δ w t) (C : ℕ) (hC : 1 ≤ C) : d.P C ≤ d.K' := by
  have hβ := w014765 L d.ok.1
  have w308160 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have w239942 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  intro g hg
  obtain ⟨h1, w270239⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
  obtain ⟨h3, _⟩ := Subgroup.mem_inf.1 h2
  obtain ⟨hKr, _⟩ := Subgroup.mem_inf.1 h3
  refine Subgroup.mem_inf.2 ⟨w704461 L ?_ hKr, w391601 L _ ?_ w270239⟩
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
    exact w839140 _ fun h => Nat.mul_pos (by omega) (hβ h)
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w239942 (by omega))

theorem w402687 (d : w449706 L l c a β B δ w t) (m : ℕ) (hm : a ≤ m) :
    w943703 L (w972854 l) ((l : ℝ) ^ m)⁻¹ ≤ d.K' := by
  have w308160 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have w239942 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have ha := d.ok.2
  have w425014 : |((l : ℝ) ^ m)⁻¹| ≤ |((l : ℝ) ^ a)⁻¹| := by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ w239942 hm)
  intro g hg
  refine Subgroup.mem_inf.2 ⟨w704461 L ?_ hg, ?_⟩
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
    exact w839140 _ fun _ => by omega
  · obtain ⟨_, hu⟩ := Subgroup.mem_inf.1 hg
    obtain ⟨⟨a1, a2⟩, ⟨w747348, w583709⟩⟩ := (Submonoid.mem_units_iff _ _).1 hu
    refine (Submonoid.mem_units_iff _ _).2 ⟨⟨a1, fun i x w382937 s p q => ⟨x, w382937, q, ?_⟩⟩, ⟨w747348, fun i x w382937 s p q => ⟨x, w382937, q, ?_⟩⟩⟩
    · have := a2.v821038 q (abs_nonneg _) p
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at this
      exact w177617 this (mul_le_mul_of_nonneg_right w425014 p)
    · have := w583709.v821038 q (abs_nonneg _) p
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at this
      exact w177617 this (mul_le_mul_of_nonneg_right w425014 p)

theorem w740296 (d : w449706 L l c a β B δ w t) (hB : B) (C : ℕ) (k : w872068 n l) (w809222 : k ∈ w513889 L l)
    (w860707 : k ∈ v888293 {δ.1, w.1}) (w370123 : k ∈ w943703 L (w972854 l) ((l : ℝ) ^ (C * β))⁻¹) : k ∈ d.P C := by
  obtain ⟨w009056, w674330, w399631⟩ := w220316 L w809222
  have hd : k ∈ v888293 {δ.1} := w432574 (by simp) w860707
  have hw : k ∈ v888293 {w.1} := w432574 (by simp) w860707
  obtain ⟨_, w503105, w466624⟩ := d.ww.2.2 k w009056
  obtain ⟨w941228, w680330⟩ := Subgroup.mem_inf.1 (w503105 hd)
  have he : k ∈ v888293 {d.e} := w466624 hB (Subgroup.mem_inf.2 ⟨hw, w941228⟩)
  have hx : d.x - d.e *ᵥ d.x = 0 := by rw [(d.ty.1.two hB).1, sub_self]
  refine Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2
    ⟨w370123, w571136 he hw⟩, ?_⟩, w100422 L _ _ k w009056 w941228 w674330 w399631⟩, w100422 L _ _ k w009056 w680330 w674330 w399631⟩
  rw [hx]
  exact (Submonoid.mem_units_iff _ _).2 ⟨Matrix.mulVec_zero _, Matrix.mulVec_zero _⟩

end w609556

section w967946
open Matrix

theorem w793671 {n : ℕ} {K : Type} [Field K] {A B : w427199 n K} (h : ∀ u, A *ᵥ u = B *ᵥ u) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun u => by simpa [Matrix.toLin'_apply] using h u)

theorem w992831 {n : ℕ} (L : w148367 n) {K : Type} [Field K] (x y : w295602 n K) :
    ad L K (x - y) = ad L K x - ad L K y := by
  simp only [ad, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

theorem w889517 {n : ℕ} (L : w148367 n) {K : Type} [Field K] : ad L K (0 : w295602 n K) = 0 := by
  simp [ad]

theorem w850076 {n : ℕ} (L : w148367 n) {K : Type} [Field K] {z : w427199 n K} (hz : z ∈ w481399 L K) (y : w295602 n K) :
    ad L K (z *ᵥ y) = z * ad L K y := by
  apply w793671
  intro u
  calc ad L K (z *ᵥ y) *ᵥ u = -(ad L K u *ᵥ (z *ᵥ y)) := w581521.L.w605519 (L := L) _ _
    _ = -((ad L K u * z) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
    _ = -((z * ad L K u) *ᵥ y) := by rw [hz u]
    _ = -(z *ᵥ (ad L K u *ᵥ y)) := by rw [Matrix.mulVec_mulVec]
    _ = -(z *ᵥ (-(ad L K y *ᵥ u))) := by rw [w581521.L.w605519 (L := L) u y]
    _ = (z * ad L K y) *ᵥ u := by rw [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec]

theorem w040722 {n : ℕ} (L : w148367 n) {l : ℕ} [Fact l.Prime] (h : w295602 n ℚ_[l]) {i : ℤ} (hi : i < 0) :
    Disjoint (wt L h 0) (lo L h i) := by
  have ind := Module.End.eigenspaces_iSupIndep (ad L ℚ_[l] h).mulVecLin
  have d0 := ind.disjoint_biSup (x := (0 : ℚ_[l])) (y := {μ | μ ≠ 0}) (by simp)
  have e0 : wt L h 0 = Module.End.eigenspace (ad L ℚ_[l] h).mulVecLin (0 : ℚ_[l]) := by
    simp [wt]
  rw [e0]
  refine d0.mono_right (iSup₂_le fun j hj => ?_)
  have hj0 : ((j : ℤ) : ℚ_[l]) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  exact le_iSup₂ (f := fun μ (_ : μ ∈ {μ : ℚ_[l] | μ ≠ 0}) => Module.End.eigenspace (ad L ℚ_[l] h).mulVecLin μ) _ hj0

theorem w874311 {n : ℕ} (L : w148367 n) {K : Type} [Field K] {g : GL (Fin n) K} (hg : g ∈ G L K)
    {z : w427199 n K} (hz : z ∈ w481399 L K) : g.1 * z = z * g.1 ∧ (g⁻¹).1 * z = z * (g⁻¹).1 := by
  obtain ⟨_, hc⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨a, b⟩ := (Submonoid.mem_units_iff _ _).1 hc
  rw [Submonoid.mem_centralizer_iff] at a b
  exact ⟨(a z hz).symm, (b z hz).symm⟩

variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l}

theorem w381988 (d : w449706 L l c a β B δ w t) :
    ad L ℚ_[l] d.x * (1 - d.e₁) = 0 ∧ ad L ℚ_[l] d.h' * d.e₁ = 0 ∧ d.e₁ * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * d.e₁ := by
  obtain ⟨ce, w221971, _, ex, w766643⟩ := d.cut
  have c1 : ad L ℚ_[l] d.x = d.e₁ * ad L ℚ_[l] d.x := by
    conv_lhs => rw [← ex]
    exact w850076 L ce _
  have c2 : d.e₁ * ad L ℚ_[l] d.h' = 0 := by
    rw [← w850076 L ce, w766643, w889517]
  refine ⟨?_, ?_, ce _⟩
  · rw [c1, ce, mul_assoc, mul_sub, mul_one, w221971, sub_self, mul_zero]
  · rw [← ce, c2]

theorem w353254 (d : w449706 L l c a β B δ w t) (hB : B) :
    t.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (t⁻¹).1 * (1 - d.e₁) = 1 - d.e₁ := by
  have h1 : t.1 * (1 - d.e₁) = 1 - d.e₁ := by
    apply w793671
    intro u
    rw [← Matrix.mulVec_mulVec, show (t : w427199 n ℚ_[l]) = d.t₀.1 from congrArg Units.val (d.tt.2.1 hB)]
    have hw : (1 - d.e₁) *ᵥ u ∈ wt L d.x 0 := by
      rw [wt, Module.End.mem_eigenspace_iff]
      simp only [Matrix.mulVecLin_apply, Int.cast_zero, zero_smul]
      rw [Matrix.mulVec_mulVec, (w381988 d).1, Matrix.zero_mulVec]
    rw [d.tt.2.2 0 _ hw]
    simp
  refine ⟨h1, ?_⟩
  calc (t⁻¹).1 * (1 - d.e₁) = (t⁻¹).1 * (t.1 * (1 - d.e₁)) := by rw [h1]
    _ = 1 - d.e₁ := by rw [← mul_assoc, Units.inv_mul, one_mul]

theorem w820387 (d : w449706 L l c a β B δ w t) (C : ℕ) (hC : 1 ≤ C) (q p : w427199 n ℚ_[l])
    (hpe : p * d.e₁ = d.e₁ * p) (hpq : p * (1 - d.e₁) = q * (1 - d.e₁)) (hp1 : w779333 (w972854 l) 1 p)
    (hq : ∀ i, ∀ x ∈ lo L d.h' i, ∀ s, 0 ≤ s → v080436 (w972854 l) s x →
      ∃ y ∈ lo L d.h' i, v080436 (w972854 l) s y ∧ v080436 (w972854 l) (|((l : ℝ) ^ (a + C * β))⁻¹| * s) (q *ᵥ x - y)) :
    ∀ i, ∀ x ∈ lo L d.h' i, ∀ s, 0 ≤ s → v080436 (w972854 l) s x →
      ∃ y ∈ lo L d.h' i, v080436 (w972854 l) s y ∧ v080436 (w972854 l) (|((l : ℝ) ^ a)⁻¹| * s) (p *ᵥ x - y) := by
  intro i x hx s hs hxs
  have w308160 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have w239942 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  obtain ⟨_, w142725, ce⟩ := w381988 d
  have w926895 : w779333 (w972854 l) ((l : ℝ) ^ β) (1 - d.e₁) := w916165 (w472014 w770000 (one_le_pow₀ w239942)) d.w236842.2.2.1
  have c1 : (1 - d.e₁) * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * (1 - d.e₁) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, ce]
  have hx₁ : (1 - d.e₁) *ᵥ x ∈ lo L d.h' i := w060081 L c1 i x hx
  have w990175 : v080436 (w972854 l) ((l : ℝ) ^ β * s) ((1 - d.e₁) *ᵥ x) := w926895.v821038 hxs (by positivity) hs
  obtain ⟨y₁, hy₁, _, w142222⟩ := hq i _ hx₁ _ (by positivity) w990175
  have key : |((l : ℝ) ^ (a + C * β))⁻¹| * ((l : ℝ) ^ β * s) ≤ ((l : ℝ) ^ a)⁻¹ * s := by
    rw [abs_of_nonneg (by positivity), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hs
    rw [pow_add, mul_inv, mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact pow_le_pow_right₀ w239942 (by nlinarith)
  have hq₁ : q *ᵥ ((1 - d.e₁) *ᵥ x) = p *ᵥ x - d.e₁ *ᵥ (p *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, ← hpq, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_sub]
    congr 1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hpe]
  refine ⟨p *ᵥ x - (q *ᵥ ((1 - d.e₁) *ᵥ x) - y₁), ?_, ?_, ?_⟩
  · have e : p *ᵥ x - (q *ᵥ ((1 - d.e₁) *ᵥ x) - y₁) = d.e₁ *ᵥ (p *ᵥ x) + y₁ := by
      rw [hq₁]; abel
    rw [e]
    refine add_mem ?_ hy₁
    have w579066 : ∀ z, d.e₁ *ᵥ z ∈ wt L d.h' 0 := by
      intro z
      rw [wt, Module.End.mem_eigenspace_iff]
      simp only [Matrix.mulVecLin_apply, Int.cast_zero, zero_smul]
      rw [Matrix.mulVec_mulVec, w142725, Matrix.zero_mulVec]
    by_cases hi : 0 ≤ i
    · exact (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L d.h' j) 0 hi) (w579066 _)
    · have m1 : d.e₁ *ᵥ x ∈ lo L d.h' i := w060081 L ce i x hx
      have h0 : d.e₁ *ᵥ x = 0 :=
        (Submodule.disjoint_def.1 (w040722 L d.h' (by omega : i < 0))) _ (w579066 x) m1
      have : d.e₁ *ᵥ (p *ᵥ x) = 0 := by
        rw [Matrix.mulVec_mulVec, ← hpe, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      rw [this]
      exact zero_mem _
  · refine w048666 (by simpa using hp1.v821038 hxs zero_le_one hs) (w177617 w142222 (key.trans ?_))
    exact mul_le_of_le_one_left hs (inv_le_one_of_one_le₀ (one_le_pow₀ w239942))
  · rw [sub_sub_cancel]
    refine w177617 w142222 (key.trans ?_)
    rw [abs_of_nonneg (by positivity)]

theorem w079784 (d : w449706 L l c a β B δ w t) (hB : B) (C : ℕ) (hC : 1 ≤ C) (q : w872068 n l) (hq : q ∈ d.P C)
    (h3 : t⁻¹ * q * t ∈ w513889 L l) : t⁻¹ * q * t ∈ d.K' := by
  obtain ⟨w139292, w674330, w399631⟩ := w220316 L h3
  have w449538 : t ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 d.tt.1).1
  obtain ⟨h1, w344882⟩ := Subgroup.mem_inf.1 hq
  have w074307 : q ∈ G L ℚ_[l] := by
    obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
    obtain ⟨w977972, _⟩ := Subgroup.mem_inf.1 h2
    obtain ⟨h4, _⟩ := Subgroup.mem_inf.1 w977972
    exact w580587 L h4
  obtain ⟨⟨_, w105579⟩, ⟨_, w358612⟩⟩ := (Submonoid.mem_units_iff _ _).1 w344882
  obtain ⟨w407951, w284370⟩ := w353254 d hB
  obtain ⟨w395431, w766942⟩ := w874311 L w074307 d.cut.1
  obtain ⟨w263186, w175483⟩ := w874311 L w139292 d.cut.1
  have w067924 : ∀ M : w427199 n ℚ_[l], M * d.e₁ = d.e₁ * M → M * (1 - d.e₁) = (1 - d.e₁) * M := by
    intro M hM
    rw [mul_sub, sub_mul, mul_one, one_mul, hM]
  refine Subgroup.mem_inf.2 ⟨h3, (Submonoid.mem_units_iff _ _).2 ⟨⟨w674330, ?_⟩, ⟨w399631, ?_⟩⟩⟩
  · refine w820387 d C hC q.1 _ w263186 ?_ w674330 w105579
    rw [Units.val_mul, Units.val_mul, mul_assoc, w407951, mul_assoc, w067924 _ w395431, ← mul_assoc, w284370]
  · have e : (t⁻¹ * q * t)⁻¹ = t⁻¹ * q⁻¹ * t := by group
    rw [e] at w399631 w175483 ⊢
    refine w820387 d C hC (q⁻¹).1 _ w175483 ?_ w399631 w358612
    rw [Units.val_mul, Units.val_mul, mul_assoc, w407951, mul_assoc, w067924 _ w766942, ← mul_assoc, w284370]

end w967946

section w151987
open Matrix

theorem w110689 {n : ℕ} (L : w148367 n) {l : ℕ} [Fact l.Prime] (x : w295602 n ℚ_[l]) (hx : w873665 L 2 x)
    (M : w427199 n ℚ_[l]) (lam : ℤ → ℚ_[l]) (hM : ∀ i, ∀ y ∈ wt L x i, M *ᵥ y = lam i • y)
    (π : ℤ → w427199 n ℚ_[l])
    (hπ : ∀ i j, ∀ y ∈ wt L x j, (j ∈ ({i} : Set ℤ) → π i *ᵥ y = y) ∧ (j ∉ ({i} : Set ℤ) → π i *ᵥ y = 0))
    (R B₀ : ℝ) (hR : ∀ i : ℤ, -2 ≤ i → i ≤ 2 → ‖lam i‖ ≤ R) (hB : ∀ i, w779333 (w972854 l) B₀ (π i))
    (w221876 : 0 ≤ R) (hB0 : 0 ≤ B₀) : w779333 (w972854 l) (R * B₀) M := by
  have hx' : (⨆ i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L x i) = ⊤ := hx
  let T : w427199 n ℚ_[l] := ∑ i ∈ Finset.Icc (-2 : ℤ) 2, lam i • π i
  have hT : ∀ j ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), ∀ y ∈ wt L x j, T *ᵥ y = lam j • y := by
    intro j hj y hy
    simp only [T, Matrix.sum_mulVec, Matrix.smul_mulVec]
    rw [Finset.sum_eq_single j]
    · rw [(hπ j j y hy).1 rfl]
    · intro i _ hij
      rw [(hπ i j y hy).2 (by simpa using fun h => hij h.symm), smul_zero]
    · intro hj'
      exfalso
      apply hj'
      simp only [Set.mem_Icc] at hj
      simp only [Finset.mem_Icc]
      push_cast at hj
      omega
  have key : ∀ j ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L x j ≤ LinearMap.ker (M.mulVecLin - T.mulVecLin) := by
    intro j hj y hy
    simp [LinearMap.mem_ker, hM j y hy, hT j hj y hy]
  have hle := iSup₂_le key
  rw [hx'] at hle
  have w264725 : M = T := w793671 fun y => by
    have := hle (Submodule.mem_top (x := y))
    simpa [LinearMap.mem_ker, sub_eq_zero] using this
  rw [w264725]
  intro p q
  show (w972854 l).ν ((∑ i ∈ Finset.Icc (-2 : ℤ) 2, lam i • π i) p q) ≤ R * B₀
  rw [Matrix.sum_apply]
  refine v660036 _ (mul_nonneg w221876 hB0) fun i hi => ?_
  rw [Matrix.smul_apply, smul_eq_mul, map_mul]
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hi
  exact mul_le_mul (hR i h1 h2) (hB i p q) (AbsoluteValue.nonneg _ _) w221876

theorem w323030 {n : ℕ} {K : Type} [Field K] {M : GL (Fin n) K} {y : w295602 n K} {lam : K} (w605702 : lam ≠ 0)
    (h : M.1 *ᵥ y = lam • y) : (M⁻¹).1 *ᵥ y = lam⁻¹ • y := by
  have e : (M⁻¹).1 *ᵥ (M.1 *ᵥ y) = y := by rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  rw [h, Matrix.mulVec_smul] at e
  calc (M⁻¹).1 *ᵥ y = lam⁻¹ • (lam • ((M⁻¹).1 *ᵥ y)) := by rw [smul_smul, inv_mul_cancel₀ w605702, one_smul]
    _ = lam⁻¹ • y := by rw [e]

theorem w574232 (w446521 : w681509) (c : ℕ) : ∃ w661683 : ℕ, ∀ (n : ℕ) (L : w148367 n) (l : ℕ) [Fact l.Prime] (a β : ℕ) (B : Prop)
    (δ w t : w872068 n l) (d : w449706 L l c a β B δ w t), B → w488775 (w972854 l) ((l : ℝ) ^ (2 * a + w661683 * β)) t := by
  obtain ⟨w661683, hG⟩ := w446521 c
  refine ⟨w661683, fun n L l _ a β B δ w t d hB => ?_⟩
  have w308160 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have w239942 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
  have hlq : (l : ℚ_[l]) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have w009678 : 2 ≤ c := by have := d.ok.1.1; omega
  have w471626 := hG n L ℚ_[l] (w972854 l) ((l : ℝ) ^ β) d.ok.1
  have hx2 : w873665 L 2 d.x := d.ty.1.w084346.2.1
  have hxc : w873665 L c d.x := by
    have h2 : (⨆ i ∈ Set.Icc (-((2 : ℕ) : ℤ)) ((2 : ℕ) : ℤ), wt L d.x i) = ⊤ := hx2
    show (⨆ i ∈ Set.Icc (-(c : ℤ)) (c : ℤ), wt L d.x i) = ⊤
    refine eq_top_iff.2 (h2.symm.le.trans (biSup_mono fun i hi => ?_))
    simp only [Set.mem_Icc] at hi ⊢
    push_cast at hi
    omega
  have hxb : v080436 (w972854 l) ((l : ℝ) ^ β) d.x := d.w236842.1 d.x (by simp)
  choose π _ w429795 hπ using fun i : ℤ => w471626 d.x hxc hxb {i}
  have hB0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ w661683 := by positivity
  have w221876 : (0 : ℝ) ≤ (l : ℝ) ^ (2 * a) := by positivity
  have e2 : ((l : ℝ) ^ (2 * a + w661683 * β)) = (l : ℝ) ^ (2 * a) * ((l : ℝ) ^ β) ^ w661683 := by
    rw [← pow_mul, ← pow_add, mul_comm β w661683]
  rw [d.tt.2.1 hB, e2]
  refine ⟨w110689 L d.x hx2 d.t₀.1 (fun i => (l : ℚ_[l]) ^ ((a : ℤ) * i)) d.tt.2.2 π hπ _ _ ?_ w429795 w221876 hB0,
    w110689 L d.x hx2 (d.t₀⁻¹).1 (fun i => ((l : ℚ_[l]) ^ ((a : ℤ) * i))⁻¹) ?_ π hπ _ _ ?_ w429795 w221876 hB0⟩
  · intro i h1 _
    rw [Padic.norm_p_zpow, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ w239942 (by push_cast; nlinarith)
  · intro i y hy
    exact w323030 (zpow_ne_zero _ hlq) (d.tt.2.2 i y hy)
  · intro i _ h2
    rw [norm_inv, Padic.norm_p_zpow, ← _root_.zpow_neg, neg_neg, ← _root_.zpow_natCast]
    exact zpow_le_zpow_right₀ w239942 (by push_cast; nlinarith)

end w151987

section w147564
open Matrix

theorem w287066 {n : ℕ} (L : w148367 n) {K : Type} [Field K] [CharZero K] (v : Val K) {c : ℕ}
    {V : Submodule K (w295602 n K)} {h : w295602 n K} {r : ℝ} {u : GL (Fin n) K} (hu : w265173 L v c V h r u) : u ∈ w896646 L K := by
  obtain ⟨s, _, rfl, hs⟩ := hu
  refine (w896646 L K).list_prod_mem fun g hg => Subgroup.subset_closure ?_
  obtain ⟨y, _, _, hy⟩ := hs g hg
  exact ⟨y, hy⟩

theorem w406940 {n : ℕ} (L : w148367 n) {K : Type} [Field K] [CharZero K]
    (hE : ∀ y g (k : GL (Fin n) K), w213904 L y g → w954675 L k.1 → w213904 L (k.1 *ᵥ y) (k * g * k⁻¹))
    (m : GL (Fin n) K) (hm : w954675 L m.1) : ∀ g ∈ w896646 L K, m * g * m⁻¹ ∈ w896646 L K := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨y, hy⟩ := hx
    exact Subgroup.subset_closure ⟨_, hE y x m hy hm⟩
  | one => simp only [mul_one, mul_inv_cancel]; exact one_mem _
  | mul x y _ _ hx hy =>
    have e : m * (x * y) * m⁻¹ = (m * x * m⁻¹) * (m * y * m⁻¹) := by group
    rw [e]
    exact mul_mem hx hy
  | inv x _ hx =>
    have e : m * x⁻¹ * m⁻¹ = (m * x * m⁻¹)⁻¹ := by group
    rw [e]
    exact inv_mem hx

theorem w443620 {n : ℕ} (L : w148367 n) {K : Type} [Field K] {g : GL (Fin n) K} (hg : g ∈ G L K) : w954675 L g.1 :=
  ((Submonoid.mem_units_iff _ _).1 (Subgroup.mem_inf.1 hg).1).1

end w147564

section w315976
variable {Γ : Type} [Group Γ]

theorem w431444 (A w053045 L : Subgroup Γ) (hL : L ≤ A) : (A ⊓ w053045).relIndex L = w053045.relIndex L := by
  rw [← Subgroup.relIndex_inf_mul_relIndex A w053045 L, Subgroup.relIndex_eq_one.2 (inf_le_right.trans hL), one_mul]

theorem w118445 {X : Type} [MulAction Γ X] (Q : Subgroup Γ) {y z : X} (h : z ∈ w586242 Q y) :
    ∀ w, w ∈ w586242 Q z ↔ w ∈ w586242 Q y := by
  obtain ⟨q, hq, rfl⟩ := h
  intro w
  constructor
  · rintro ⟨q', hq', rfl⟩
    exact ⟨q' * q, Q.mul_mem hq' hq, by rw [mul_smul]⟩
  · rintro ⟨q', hq', rfl⟩
    exact ⟨q' * q⁻¹, Q.mul_mem hq' (Q.inv_mem hq), by rw [mul_smul, inv_smul_smul]⟩

theorem w489407 {X : Type} [MulAction Γ X] (Q : Subgroup Γ) (y : X) : y ∈ w586242 Q y :=
  ⟨1, Q.one_mem, one_smul _ _⟩

theorem w838676 (H w513889 w381933 w682326 P w837054 : Subgroup Γ) (t : Γ) (w767388 : Γ → Prop) (R : Γ → Γ → Prop)
    (A w645653 w375998 w677466 w966260 : ℕ) (hA : 0 < A)
    (hHK : H ≤ w513889) (w550723 : P ≤ H) (w400802 : t ∈ w381933) (w911907 : w682326 ≤ w513889) (w396134 : w682326 ≤ w381933)
    (w081928 : ∀ g ∈ w513889, g ∈ w381933 → g ∈ w682326)
    (w554030 : ∀ k ∈ P, ∃ m ∈ w682326, ∃ u, w767388 u ∧ (m * u * t)⁻¹ * (k * t) ∈ H)
    (hgu : ∀ u, w767388 u → u ∈ w837054) (hconj : ∀ m ∈ w682326, ∀ g ∈ w837054, m * g * m⁻¹ ∈ w837054)
    (w633752 : ∀ u, w767388 u →
      A ≤ w645653 * w513889.relIndex (w381933 ⊓ MulAction.stabilizer Γ ((u * t : Γ) : Γ ⧸ H)) ∧
      (w682326.map (MulAut.conj t).toMonoidHom).relIndex (w381933 ⊓ MulAction.stabilizer Γ ((u * t : Γ) : Γ ⧸ H)) ≤ w375998)
    (w877618 : ∀ S : Subgroup Γ, S ≤ w381933 → w682326.relIndex S ≠ 0 → S.relIndex w682326 ≠ 0 →
      S.relIndex (w682326.map (MulAut.conj t).toMonoidHom) ≠ 0 ∧
      S.relIndex (w682326.map (MulAut.conj t).toMonoidHom) * w682326.relIndex S =
        S.relIndex w682326 * (w682326.map (MulAut.conj t).toMonoidHom).relIndex S)
    (Y : Finset (Γ ⧸ H)) (hY : ∀ y, y ∈ Y ↔ ∃ k ∈ P, ((k * t : Γ) : Γ ⧸ H) = y)
    (w886459 : Finset Γ) (w300637 : w886459.card ≤ w677466) (w122819 : ∀ a ∈ w886459, a ∈ w682326) (w227108 : ∀ m ∈ w682326, ∃ a ∈ w886459, a⁻¹ * m ∈ P)
    (hrefl : ∀ k ∈ P, R k k) (hsymm : ∀ k ∈ P, ∀ k' ∈ P, R k k' → R k' k)
    (hsep : ∀ k ∈ P, ∀ k' ∈ P, ((k * t : Γ) : Γ ⧸ H) = ((k' * t : Γ) : Γ ⧸ H) → R k k')
    (hN1 : ∀ k' ∈ P, ∃ T : Finset (Γ ⧸ H), T.card ≤ w966260 ∧ ∀ k ∈ P, R k k' → ((k * t : Γ) : Γ ⧸ H) ∈ T)
    (w217862 : ∀ k ∈ P, ∃ g ∈ w837054, t⁻¹ * g * k * t ∈ H) :
    ∃ V : Finset (Γ ⧸ H), ∃ S : Finset Γ, (∀ k ∈ w682326, ∀ o ∈ V, k • o ∈ V) ∧
      (∀ k ∈ P, ∃ z ∈ w381933, ((z⁻¹ * k * t : Γ) : Γ ⧸ H) ∈ V ∧ ∃ g ∈ w837054, z⁻¹ * g * k * t ∈ w513889) ∧
      (∀ k ∈ S, k ∈ P ∧ (∃ g ∈ w837054, t⁻¹ * g * k * t ∈ H) ∧ ∀ k' ∈ S, R k k' → k = k') ∧
      V.card * A ≤ w645653 * w375998 * w677466 * w966260 * S.card := by
  classical
  obtain ⟨S, hSP, w324016, w052208⟩ := w438094 (P : Set Γ) Y (fun k => ((k * t : Γ) : Γ ⧸ H))
    (fun k hk => (hY _).2 ⟨k, hk, rfl⟩) R hrefl hsymm hsep w966260 hN1 (fun y hy => (hY y).1 hy)
  let W : Finset (Γ ⧸ H) := (w886459 ×ˢ Y).image (fun p => p.1 • p.2)
  have w292249 : W.card ≤ w677466 * Y.card := by
    calc W.card ≤ (w886459 ×ˢ Y).card := Finset.card_image_le
      _ = w886459.card * Y.card := Finset.card_product _ _
      _ ≤ w677466 * Y.card := Nat.mul_le_mul_right _ w300637
  have w963768 : ∀ m ∈ w682326, ∀ y ∈ W, m • y ∈ W := by
    intro m hm y hy
    obtain ⟨⟨a, y₀⟩, hp, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨ha, hy₀⟩ := Finset.mem_product.1 hp
    obtain ⟨k, hk, rfl⟩ := (hY y₀).1 hy₀
    obtain ⟨a', ha', hp'⟩ := w227108 (m * a) (w682326.mul_mem hm (w122819 a ha))
    refine Finset.mem_image.2 ⟨(a', ((a'⁻¹ * (m * a) * k * t : Γ) : Γ ⧸ H)), Finset.mem_product.2 ⟨ha', ?_⟩, ?_⟩
    · exact (hY _).2 ⟨a'⁻¹ * (m * a) * k, P.mul_mem hp' hk, by rw [mul_assoc]⟩
    · simp only [MulAction.Quotient.smul_mk, smul_eq_mul]
      congr 1
      group
  have hYW : ∀ y ∈ Y, y ∈ W := by
    intro y hy
    obtain ⟨a', ha', hp'⟩ := w227108 1 w682326.one_mem
    obtain ⟨k, hk, rfl⟩ := (hY y).1 hy
    refine Finset.mem_image.2 ⟨(a', ((a'⁻¹ * 1 * k * t : Γ) : Γ ⧸ H)), Finset.mem_product.2 ⟨ha', ?_⟩, ?_⟩
    · exact (hY _).2 ⟨a'⁻¹ * 1 * k, P.mul_mem hp' hk, by rw [mul_assoc]⟩
    · simp only [MulAction.Quotient.smul_mk, smul_eq_mul]
      congr 1
      group
  let w300739 : Γ ⧸ H → Finset (Γ ⧸ H) := fun y => W.filter (· ∈ w586242 w682326 y)
  have w971379 : ∀ y ∈ W, (w300739 y : Set (Γ ⧸ H)) = w586242 w682326 y := by
    intro y hy
    ext z
    rw [Finset.mem_coe, Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      obtain ⟨q, hq, rfl⟩ := h
      exact w963768 q hq y hy
  have w888335 : ∀ y ∈ W, (w300739 y).card = (MulAction.stabilizer Γ y).relIndex w682326 := by
    intro y hy
    rw [← w126913, ← w971379 y hy, Set.ncard_coe_finset]
  have w796522 : ∀ y ∈ W, y ∈ w300739 y ∧ w300739 y ⊆ W := fun y hy =>
    ⟨Finset.mem_filter.2 ⟨hy, w489407 w682326 y⟩, Finset.filter_subset _ _⟩
  have w062009 : ∀ y z, z ∈ w586242 w682326 y → w300739 z = w300739 y := by
    intro y z h
    ext w
    simp only [w300739, Finset.mem_filter, w118445 w682326 h w]
  have w790703 : ∀ y ∈ W, ∀ y' ∈ W, w300739 y = w300739 y' ∨ Disjoint (w300739 y) (w300739 y') := by
    intro y _ y' _
    by_cases h : ∃ z, z ∈ w300739 y ∧ z ∈ w300739 y'
    · obtain ⟨z, h1, h2⟩ := h
      left
      rw [← w062009 y z (Finset.mem_filter.1 h1).2, ← w062009 y' z (Finset.mem_filter.1 h2).2]
    · right
      rw [Finset.disjoint_left]
      intro z h1 h2
      exact h ⟨z, h1, h2⟩
  have hsum := w465373 W w300739 w796522 w790703
  have hY' : ∀ y ∈ Y, ∃ m ∈ w682326, ∃ u, w767388 u ∧ ((m * u * t : Γ) : Γ ⧸ H) = y := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := (hY y).1 hy
    obtain ⟨m, hm, u, hu, w952903⟩ := w554030 k hk
    exact ⟨m, hm, u, hu, QuotientGroup.eq.2 w952903⟩
  choose! Mf hMf w931262 hUf hMU using hY'
  let rep : Finset (Γ ⧸ H) → Γ ⧸ H := fun o => if h : ∃ y ∈ Y, y ∈ o then h.choose else ((1 : Γ) : Γ ⧸ H)
  have hrep : ∀ y ∈ W, (∃ y₀ ∈ Y, y₀ ∈ w300739 y) → rep (w300739 y) ∈ Y ∧ rep (w300739 y) ∈ w300739 y := by
    intro y _ h
    simp only [rep, dif_pos h]
    exact h.choose_spec
  have w500379 : ∀ y ∈ W, ∃ y₀ ∈ Y, y₀ ∈ w300739 y := by
    intro y hy
    obtain ⟨⟨a, y₀⟩, hp, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨ha, hy₀⟩ := Finset.mem_product.1 hp
    refine ⟨y₀, hy₀, Finset.mem_filter.2 ⟨hYW y₀ hy₀, a⁻¹, w682326.inv_mem (w122819 a ha), ?_⟩⟩
    simp only [smul_smul, inv_mul_cancel, one_smul]
  let pt : Finset (Γ ⧸ H) → Γ ⧸ H := fun o => ((t⁻¹ * w931262 (rep o) * t : Γ) : Γ ⧸ H)
  let Op : Finset (Γ ⧸ H) → Finset (Γ ⧸ H) := fun o =>
    if h : (w586242 w682326 (pt o)).Finite then h.toFinset else ∅
  set K₂ := w682326.map (MulAut.conj t).toMonoidHom with w505367
  have w940218 : K₂ ≤ w381933 := by
    rintro _ ⟨y, hy, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact w381933.mul_mem (w381933.mul_mem w400802 (w396134 hy)) (w381933.inv_mem w400802)
  have w168412 : ∀ y ∈ W, (Op (w300739 y)).card * A ≤ w645653 * w375998 * (w300739 y).card ∧
      pt (w300739 y) ∈ w586242 w682326 (pt (w300739 y)) ∧ (Op (w300739 y) : Set (Γ ⧸ H)) = w586242 w682326 (pt (w300739 y)) := by
    intro y hy
    obtain ⟨w239594, w292414⟩ := hrep y hy (w500379 y hy)
    set y₀ := rep (w300739 y) with hy₀
    set u := w931262 y₀
    have w926297 : w767388 u := hUf y₀ w239594
    set y' : Γ ⧸ H := ((u * t : Γ) : Γ ⧸ H)
    have w540287 : y₀ = Mf y₀ • y' := by
      calc y₀ = ((Mf y₀ * u * t : Γ) : Γ ⧸ H) := (hMU y₀ w239594).symm
        _ = Mf y₀ • y' := by simp only [y', MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]
    have w289414 : y' ∈ w586242 w682326 y := by
      have h1 : y' ∈ w586242 w682326 y₀ :=
        ⟨(Mf y₀)⁻¹, w682326.inv_mem (hMf y₀ w239594), (congrArg (fun z => (Mf y₀)⁻¹ • z) w540287).trans (inv_smul_smul _ _)⟩
      exact (w118445 w682326 (Finset.mem_filter.1 w292414).2 y').1 h1
    have w890017 : (w300739 y).card = (MulAction.stabilizer Γ y').relIndex w682326 := by
      rw [w888335 y hy, ← w126913, ← w126913]
      congr 1
      ext w
      exact (w118445 w682326 w289414 w).symm
    set S : Subgroup Γ := w381933 ⊓ MulAction.stabilizer Γ y' with w677583
    have w329909 : S ≤ w381933 := inf_le_left
    obtain ⟨w508644, w216564⟩ := w633752 u w926297
    have w694113 : w513889.relIndex S = w682326.relIndex S := by
      have e1 : w513889 ⊓ S = w682326 ⊓ S := by
        ext g
        simp only [Subgroup.mem_inf]
        exact ⟨fun h => ⟨w081928 g h.1 (w329909 h.2), h.2⟩, fun h => ⟨w911907 h.1, h.2⟩⟩
      rw [← Subgroup.inf_relIndex_right w513889 S, ← Subgroup.inf_relIndex_right w682326 S, e1]
    have hSK : w682326.relIndex S ≠ 0 := by
      intro h0
      rw [w694113, h0, mul_zero] at w508644
      omega
    have w825365 : S.relIndex w682326 ≠ 0 := by
      rw [w431444 w381933 _ w682326 w396134, ← w890017]
      exact Finset.card_ne_zero.2 ⟨y, (w796522 y hy).1⟩
    obtain ⟨hm1, w304552⟩ := w877618 S w329909 hSK w825365
    have w167635 : pt (w300739 y) = t⁻¹ • y' := by
      show ((t⁻¹ * u * t : Γ) : Γ ⧸ H) = t⁻¹ • ((u * t : Γ) : Γ ⧸ H)
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]
    have hstab : (MulAction.stabilizer Γ (pt (w300739 y))).relIndex w682326 = S.relIndex K₂ := by
      have w759487 : (MulAut.conj t).toMonoidHom.comp (MulAut.conj t⁻¹).toMonoidHom = MonoidHom.id Γ := by
        ext x
        simp [MulAut.conj_apply, mul_assoc]
      rw [w167635, MulAction.stabilizer_smul_eq_stabilizer_map_conj, w677583, w431444 w381933 _ K₂ w940218,
        ← Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj t).toMonoidHom) _ w682326 (MulAut.conj t).injective, Subgroup.map_map, w759487,
        Subgroup.map_id]
    have hfin : (w586242 w682326 (pt (w300739 y))).Finite := by
      apply Set.finite_of_ncard_ne_zero
      rw [w126913, hstab]
      exact hm1
    have w140321 : (Op (w300739 y) : Set (Γ ⧸ H)) = w586242 w682326 (pt (w300739 y)) := by
      simp only [Op, dif_pos hfin, Set.Finite.coe_toFinset]
    have w546681 : (Op (w300739 y)).card = S.relIndex K₂ := by
      rw [← hstab, ← w126913, ← w140321, Set.ncard_coe_finset]
    refine ⟨?_, w489407 w682326 _, w140321⟩
    rw [w546681, w890017, ← w431444 w381933 _ w682326 w396134]
    have w347809 : K₂.relIndex S ≤ w375998 := w216564
    calc S.relIndex K₂ * A ≤ S.relIndex K₂ * (w645653 * w682326.relIndex S) := by
          rw [← w694113]; exact Nat.mul_le_mul_left _ w508644
      _ = w645653 * (S.relIndex K₂ * w682326.relIndex S) := by ring
      _ = w645653 * (S.relIndex w682326 * K₂.relIndex S) := by rw [w304552]
      _ ≤ w645653 * (S.relIndex w682326 * w375998) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ w347809)
      _ = w645653 * w375998 * S.relIndex w682326 := by ring
  let V : Finset (Γ ⧸ H) := (W.image w300739).biUnion Op
  refine ⟨V, S, ?_, ?_, ?_, ?_⟩
  · intro k hk o ho
    obtain ⟨o', ho', w882716⟩ := Finset.mem_biUnion.1 ho
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ho'
    refine Finset.mem_biUnion.2 ⟨w300739 y, ho', ?_⟩
    have hO := (w168412 y hy).2.2
    have h1 : o ∈ w586242 w682326 (pt (w300739 y)) := by rw [← hO]; exact w882716
    have h2 : k • o ∈ w586242 w682326 (pt (w300739 y)) := by
      obtain ⟨q, hq, rfl⟩ := h1
      exact ⟨k * q, w682326.mul_mem hk hq, mul_smul _ _ _⟩
    rw [← Finset.mem_coe, hO]
    exact h2
  · intro k hk
    have w315501 : ((k * t : Γ) : Γ ⧸ H) ∈ Y := (hY _).2 ⟨k, hk, rfl⟩
    set y : Γ ⧸ H := ((k * t : Γ) : Γ ⧸ H)
    have hy : y ∈ W := hYW y w315501
    obtain ⟨w239594, w292414⟩ := hrep y hy (w500379 y hy)
    set y₀ := rep (w300739 y) with hy₀
    obtain ⟨a, ha, hay⟩ := (Finset.mem_filter.1 w292414).2
    have hM := hMf y₀ w239594
    have hU := hUf y₀ w239594
    have w772525 := hMU y₀ w239594
    set m := a⁻¹ * Mf y₀
    have hm : m ∈ w682326 := w682326.mul_mem (w682326.inv_mem ha) hM
    have w666504 : ((k * t : Γ) : Γ ⧸ H) = ((m * w931262 y₀ * t : Γ) : Γ ⧸ H) := by
      have : y = a⁻¹ • y₀ := by rw [← hay, inv_smul_smul]
      calc ((k * t : Γ) : Γ ⧸ H) = a⁻¹ • y₀ := this
        _ = a⁻¹ • ((Mf y₀ * w931262 y₀ * t : Γ) : Γ ⧸ H) := by rw [w772525]
        _ = ((m * w931262 y₀ * t : Γ) : Γ ⧸ H) := by simp only [m, MulAction.Quotient.smul_mk, smul_eq_mul, mul_assoc]
    have hH : (m * w931262 y₀ * t)⁻¹ * (k * t) ∈ H := QuotientGroup.eq.1 w666504.symm
    refine ⟨m * t, w381933.mul_mem (w396134 hm) w400802, ?_, m * (w931262 y₀)⁻¹ * m⁻¹, hconj m hm _ (w837054.inv_mem (hgu _ hU)), ?_⟩
    · refine Finset.mem_biUnion.2 ⟨w300739 y, Finset.mem_image.2 ⟨y, hy, rfl⟩, ?_⟩
      rw [← Finset.mem_coe, (w168412 y hy).2.2]
      have e : (((m * t)⁻¹ * k * t : Γ) : Γ ⧸ H) = pt (w300739 y) := by
        show (((m * t)⁻¹ * k * t : Γ) : Γ ⧸ H) = ((t⁻¹ * w931262 y₀ * t : Γ) : Γ ⧸ H)
        apply QuotientGroup.eq.2
        have : ((m * t)⁻¹ * k * t)⁻¹ * (t⁻¹ * w931262 y₀ * t) = ((m * w931262 y₀ * t)⁻¹ * (k * t))⁻¹ := by group
        rw [this]
        exact H.inv_mem hH
      rw [e]
      exact (w168412 y hy).2.1
    · have : (m * t)⁻¹ * (m * (w931262 y₀)⁻¹ * m⁻¹) * k * t = (m * w931262 y₀ * t)⁻¹ * (k * t) := by group
      rw [this]
      exact hHK hH
  · intro k hk
    exact ⟨hSP k hk, w217862 k (hSP k hk), fun k' hk' hr => w324016 k hk k' hk' hr⟩
  · calc V.card * A ≤ (∑ o ∈ W.image w300739, (Op o).card) * A :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ o ∈ W.image w300739, (Op o).card * A := Finset.sum_mul _ _ _
      _ ≤ ∑ o ∈ W.image w300739, w645653 * w375998 * o.card := by
          refine Finset.sum_le_sum fun o ho => ?_
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ho
          exact (w168412 y hy).1
      _ = w645653 * w375998 * W.card := by rw [← Finset.mul_sum, hsum]
      _ ≤ w645653 * w375998 * (w677466 * Y.card) := Nat.mul_le_mul_left _ w292249
      _ ≤ w645653 * w375998 * (w677466 * (w966260 * S.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ w052208)
      _ = w645653 * w375998 * w677466 * w966260 * S.card := by ring

end w315976

section w105872
variable {Γ : Type} [Group Γ]

theorem w457207 (w381933 w682326 : Subgroup Γ) (w911907 : w682326 ≤ w381933) (z : w381933) :
    (w682326.subgroupOf w381933).map (MulAut.conj z).toMonoidHom =
      (w682326.map (MulAut.conj (z : Γ)).toMonoidHom).subgroupOf w381933 := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, by simp⟩
  · rintro ⟨y, hy, hyx⟩
    refine ⟨⟨y, w911907 hy⟩, hy, ?_⟩
    apply Subtype.ext
    simpa using hyx

theorem w628935 (w381933 w682326 : Subgroup Γ) (w911907 : w682326 ≤ w381933) {z : Γ} (hz : z ∈ w381933) :
    w682326.map (MulAut.conj z).toMonoidHom ≤ w381933 := by
  rintro _ ⟨y, hy, rfl⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact w381933.mul_mem (w381933.mul_mem hz (w911907 hy)) (w381933.inv_mem hz)

theorem w916895 (hM : w330313) (w381933 w682326 S : Subgroup Γ) (t s : Γ) (w400802 : t ∈ w381933) (w862527 : s ∈ w381933)
    (hst : s * t * s⁻¹ = t⁻¹) (w911907 : w682326 ≤ w381933) (w329909 : S ≤ w381933)
    (hcomm : ∀ z ∈ w381933, w682326.relIndex (w682326.map (MulAut.conj z).toMonoidHom) ≠ 0)
    (h1 : w682326.relIndex S ≠ 0) (h2 : S.relIndex w682326 ≠ 0) :
    S.relIndex (w682326.map (MulAut.conj t).toMonoidHom) ≠ 0 ∧
      S.relIndex (w682326.map (MulAut.conj t).toMonoidHom) * w682326.relIndex S =
        S.relIndex w682326 * (w682326.map (MulAut.conj t).toMonoidHom).relIndex S := by
  have tr := w457207 w381933 w682326 w911907
  have hw : (⟨s, w862527⟩ : w381933) * ⟨t, w400802⟩ * (⟨s, w862527⟩ : w381933)⁻¹ = (⟨t, w400802⟩ : w381933)⁻¹ :=
    Subtype.ext (by simpa using hst)
  have hc : ∀ z : w381933, (w682326.subgroupOf w381933).relIndex ((w682326.subgroupOf w381933).map (MulAut.conj z).toMonoidHom) ≠ 0 := by
    intro z
    rw [tr z, Subgroup.relIndex_subgroupOf (w628935 w381933 w682326 w911907 z.2)]
    exact hcomm z z.2
  have w860464 : (w682326.subgroupOf w381933).relIndex (S.subgroupOf w381933) ≠ 0 := by
    rw [Subgroup.relIndex_subgroupOf w329909]; exact h1
  have h2' : (S.subgroupOf w381933).relIndex (w682326.subgroupOf w381933) ≠ 0 := by
    rw [Subgroup.relIndex_subgroupOf w911907]; exact h2
  obtain ⟨a1, a2⟩ := hM w381933 (w682326.subgroupOf w381933) (S.subgroupOf w381933) ⟨t, w400802⟩ ⟨s, w862527⟩ hw hc w860464 h2'
  have hle : w682326.map (MulAut.conj t).toMonoidHom ≤ w381933 := w628935 w381933 w682326 w911907 w400802
  rw [tr ⟨t, w400802⟩] at a1 a2
  rw [Subgroup.relIndex_subgroupOf hle] at a1
  rw [Subgroup.relIndex_subgroupOf hle, Subgroup.relIndex_subgroupOf w329909, Subgroup.relIndex_subgroupOf w911907,
    Subgroup.relIndex_subgroupOf w329909] at a2
  exact ⟨a1, a2⟩

end w105872

section w852901
open Matrix

variable {n : ℕ} {l : ℕ} [Fact l.Prime]

theorem w948159 (hC : w618805) (L : w148367 n) (i j : ℕ) (hj : l = 3 → 0 < j) :
    ∃ s : Finset (w872068 n l), s.card ≤ l ^ ((2 * i + j) * n ^ 2) ∧
      ∀ g ∈ G L ℚ_[l], w488775 (w972854 l) ((l : ℝ) ^ i) g → ∃ a ∈ s, a⁻¹ * g ∈ w513889 L l := by
  have w308160 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  obtain ⟨s, hs, h⟩ := hC n L l i j
  refine ⟨s, hs, fun g hg hb => ?_⟩
  obtain ⟨a, ha, h'⟩ := h g hg hb
  refine ⟨a, ha, w704461 L ?_ h'⟩
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (norm_nonneg _)]
  exact w839140 j hj

theorem w269135 (z : w872068 n l) : ∃ N : ℕ, w488775 (w972854 l) ((l : ℝ) ^ N) z := by
  let R : ℝ := ∑ i, ∑ j, (‖z.1 i j‖ + ‖(z⁻¹).1 i j‖)
  have w239942 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt R w239942
  have hle : ∀ i j, ‖z.1 i j‖ + ‖(z⁻¹).1 i j‖ ≤ R := fun i j =>
    (Finset.single_le_sum (f := fun j => ‖z.1 i j‖ + ‖(z⁻¹).1 i j‖) (fun _ _ => by positivity)
      (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, (‖z.1 i j‖ + ‖(z⁻¹).1 i j‖)) (fun _ _ => by positivity)
      (Finset.mem_univ i))
  refine ⟨N, fun i j => ?_, fun i j => ?_⟩
  · show ‖z.1 i j‖ ≤ _
    linarith [hle i j, norm_nonneg ((z⁻¹).1 i j)]
  · show ‖(z⁻¹).1 i j‖ ≤ _
    linarith [hle i j, norm_nonneg (z.1 i j)]

theorem w295203 {b : ℝ} {z : w872068 n l} (h : w488775 (w972854 l) b z) : w488775 (w972854 l) b z⁻¹ :=
  ⟨h.2, by rw [inv_inv]; exact h.1⟩

theorem w909464 {N : ℕ} {z k : w872068 n l} (hz : w488775 (w972854 l) ((l : ℝ) ^ N) z) (w578897 : w779333 (w972854 l) 1 k.1)
    (w053627 : w779333 (w972854 l) 1 (k⁻¹).1) : w488775 (w972854 l) ((l : ℝ) ^ (2 * N)) (z * k * z⁻¹) := by
  have e : ((l : ℝ) ^ (2 * N)) = (l : ℝ) ^ N * 1 * (l : ℝ) ^ N := by ring
  rw [e]
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul]
    exact (hz.1.mul w578897 (by positivity) zero_le_one).mul hz.2 (by positivity) (by positivity)
  · rw [show (z * k * z⁻¹)⁻¹ = z * k⁻¹ * z⁻¹ by group, Units.val_mul, Units.val_mul]
    exact (hz.1.mul w053627 (by positivity) zero_le_one).mul hz.2 (by positivity) (by positivity)

theorem w470802 {b b' : ℝ} {z : w872068 n l} (h : w488775 (w972854 l) b z) (hb : b ≤ b') : w488775 (w972854 l) b' z :=
  ⟨w472014 h.1 hb, w472014 h.2 hb⟩

end w852901

section w937056
open Matrix

theorem w470021 (w914964 : w024916) (w504600 : w700140) (w612500 : w851379) (w565575 : w296086) (w048529 : w330313) (w797025 : w618805)
    (w277366 : w643235) (w446521 : w681509) : w641812 := by
  intro c
  obtain ⟨w359147, hD⟩ := w914964 c
  obtain ⟨w825489, hT⟩ := w504600 c
  obtain ⟨w296332, hM⟩ := w612500 c
  obtain ⟨w176785, hS⟩ := w565575 c
  obtain ⟨w110973, hE⟩ := w277366 c
  obtain ⟨w661683, hG⟩ := w574232 w446521 c
  refine ⟨max (max w359147 w825489) (max (max w296332 w176785) 1), fun C hC => ?_⟩
  simp only [max_le_iff] at hC
  obtain ⟨⟨hCD, w364377⟩, ⟨w624850, hCS⟩, w821773⟩ := hC
  obtain ⟨CD', hD'⟩ := hD C hCD
  obtain ⟨w672928, hT'⟩ := hT C w364377
  obtain ⟨w941427, hM'⟩ := hM C w624850
  obtain ⟨w997517, hS'⟩ := hS C hCS
  refine ⟨w661683 + w997517 + (2 * w997517 + 1) * c ^ 2 + C * c ^ 2 + (2 * w941427 + 1) * c ^ 2, ?_⟩
  intro n L l _ a β B δ w t d hB
  classical
  have w159769 : l.Prime := Fact.out
  have w377836 : 0 < l := w159769.pos
  have w239942 : (1 : ℝ) ≤ l := by exact_mod_cast w159769.one_lt.le
  have hβ := w014765 L d.ok.1
  have hnc : n ≤ c := by have := d.ok.1.1; omega
  have hn2 : n ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hnc 2
  set w682326 := w513889 L l ⊓ v888293 {δ.1, w.1} with w835499
  set w381933 := G L ℚ_[l] ⊓ v888293 {δ.1, w.1} with w496436
  have w400802 : t ∈ w381933 := d.tt.1
  have w449538 : t ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 w400802).1
  obtain ⟨w770321, s, w862527, hst⟩ := hT' n L l a β B δ w t d hB
  have w238992 := (hE n L ℚ_[l] (w972854 l) ((l : ℝ) ^ β) d.ok.1).2.1
  have w802162 := hG n L l a β B δ w t d hB
  have w396134 : w682326 ≤ w381933 := fun g hg =>
    Subgroup.mem_inf.2 ⟨(w220316 L (Subgroup.mem_inf.1 hg).1).1, (Subgroup.mem_inf.1 hg).2⟩
  have w864821 : w682326 ≤ w513889 L l := inf_le_left
  have w081928 : ∀ g ∈ w513889 L l, g ∈ w381933 → g ∈ w682326 := fun g h1 h2 => Subgroup.mem_inf.2 ⟨h1, (Subgroup.mem_inf.1 h2).2⟩
  have w246266 := w567348 d C w821773
  have w303822 : d.P C ≤ w513889 L l := w246266.trans inf_le_left
  have hPG : ∀ k ∈ d.P C, k ∈ G L ℚ_[l] := fun k hk => (w220316 L (w303822 hk)).1
  have hPe : ∀ k ∈ d.P C, k ∈ v888293 {d.e} := fun k hk => by
    obtain ⟨h1, _⟩ := Subgroup.mem_inf.1 hk
    obtain ⟨h2, _⟩ := Subgroup.mem_inf.1 h1
    obtain ⟨h3, _⟩ := Subgroup.mem_inf.1 h2
    obtain ⟨_, h5⟩ := Subgroup.mem_inf.1 h3
    exact w432574 (by simp) h5
  have w920129 : ∀ x y z : w872068 n l, x ∈ G L ℚ_[l] → y ∈ G L ℚ_[l] → z ∈ G L ℚ_[l] → x * y * z ∈ G L ℚ_[l] :=
    fun x y z hx hy hz => (G L ℚ_[l]).mul_mem ((G L ℚ_[l]).mul_mem hx hy) hz
  have hcomm : ∀ z ∈ w381933, w682326.relIndex (w682326.map (MulAut.conj z).toMonoidHom) ≠ 0 := by
    intro z hz
    obtain ⟨N, hN⟩ := w269135 z
    obtain ⟨s', _, hs'⟩ := w948159 w797025 L (2 * N) β hβ
    refine (w601358 w682326 (w513889 L l) _ s' ?_ ?_).1
    · intro g hg
      obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hg
      obtain ⟨w009056, w674330, w399631⟩ := w220316 L (w864821 hk)
      have w382856 : z ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 hz).1
      have e : (MulAut.conj z).toMonoidHom k = z * k * z⁻¹ := by simp [MulAut.conj_apply]
      rw [e]
      exact hs' _ (w920129 _ _ _ w382856 w009056 ((G L ℚ_[l]).inv_mem w382856)) (w909464 hN w674330 w399631)
    · intro g hg g' hg' h3
      have hle := w628935 w381933 w682326 w396134 hz
      exact w081928 _ h3 (w381933.mul_mem (w381933.inv_mem (hle hg)) (hle hg'))
  have w036682 := w079784 d hB C w821773
  obtain ⟨sY, _, hsY⟩ := w948159 w797025 L (2 * (2 * a + w661683 * β)) β hβ
  have w348551 : {y : w872068 n l ⧸ d.K' | ∃ k ∈ d.P C, ((k * t : w872068 n l) : w872068 n l ⧸ d.K') = y}.Finite := by
    refine (w454516 _ sY (fun a' => if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ w513889 L l then
      ((h.choose * t : w872068 n l) : w872068 n l ⧸ d.K') else ((1 : w872068 n l) : w872068 n l ⧸ d.K')) ?_).1
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨w009056, w674330, w399631⟩ := w220316 L (w303822 hk)
    have hb : w488775 (w972854 l) ((l : ℝ) ^ (2 * (2 * a + w661683 * β))) (t⁻¹ * k * t) := by
      have := w909464 (w295203 w802162) w674330 w399631
      rwa [inv_inv] at this
    obtain ⟨a', ha', h3⟩ := hsY _ (w920129 _ _ _ ((G L ℚ_[l]).inv_mem w449538) w009056 w449538) hb
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * k * t) ∈ w513889 L l := ⟨k, hk, h3⟩
    refine ⟨a', ha', ?_⟩
    simp only [dif_pos hex]
    obtain ⟨w532320, w687945⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine w036682 _ ((d.P C).mul_mem ((d.P C).inv_mem w532320) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * hex.choose * t))⁻¹ * (a'⁻¹ * (t⁻¹ * k * t)) := by group
    rw [e2]
    exact (w513889 L l).mul_mem ((w513889 L l).inv_mem w687945) h3
  obtain ⟨s0, w167714, hs0⟩ := w797025 n L l 0 (C * β)
  let w816711 : w872068 n l → w872068 n l := fun a' =>
    if h : ∃ m ∈ w682326, a'⁻¹ * m ∈ w943703 L (w972854 l) ((l : ℝ) ^ (C * β))⁻¹ then h.choose else 1
  let w886459 := (s0.filter (fun a' => ∃ m ∈ w682326, a'⁻¹ * m ∈ w943703 L (w972854 l) ((l : ℝ) ^ (C * β))⁻¹)).image w816711
  have w300637 : w886459.card ≤ l ^ ((2 * 0 + C * β) * n ^ 2) :=
    (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans w167714
  have w122819 : ∀ a' ∈ w886459, a' ∈ w682326 := by
    intro a' ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha'
    have hb' := (Finset.mem_filter.1 hb).2
    simp only [w816711, dif_pos hb']
    exact hb'.choose_spec.1
  have w227108 : ∀ m ∈ w682326, ∃ a' ∈ w886459, a'⁻¹ * m ∈ d.P C := by
    intro m hm
    obtain ⟨w763151, w674330, w399631⟩ := w220316 L (w864821 hm)
    obtain ⟨b, hb, w367314⟩ := hs0 m w763151 ⟨by simpa using w674330, by simpa using w399631⟩
    have hex : ∃ m ∈ w682326, b⁻¹ * m ∈ w943703 L (w972854 l) ((l : ℝ) ^ (C * β))⁻¹ := ⟨m, hm, w367314⟩
    refine ⟨w816711 b, Finset.mem_image.2 ⟨b, Finset.mem_filter.2 ⟨hb, hex⟩, rfl⟩, ?_⟩
    simp only [w816711, dif_pos hex]
    obtain ⟨hm0, w259467⟩ := hex.choose_spec
    have hmem : hex.choose⁻¹ * m ∈ w682326 := w682326.mul_mem (w682326.inv_mem hm0) hm
    have w370123 : hex.choose⁻¹ * m ∈ w943703 L (w972854 l) ((l : ℝ) ^ (C * β))⁻¹ := by
      have e : hex.choose⁻¹ * m = (b⁻¹ * hex.choose)⁻¹ * (b⁻¹ * m) := by group
      rw [e]
      exact (w943703 L (w972854 l) _).mul_mem ((w943703 L (w972854 l) _).inv_mem w259467) w367314
    exact w740296 d hB C _ (w864821 hmem) (Subgroup.mem_inf.1 hmem).2 w370123
  have hN1 : ∀ k' ∈ d.P C, ∃ T : Finset (w872068 n l ⧸ d.K'), T.card ≤ l ^ ((2 * (w941427 * β) + β) * n ^ 2) ∧
      ∀ k ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ w513889 L l) →
        ((k * t : w872068 n l) : w872068 n l ⧸ d.K') ∈ T := by
    intro k' hk'
    obtain ⟨s1, w796010, hs1⟩ := w948159 w797025 L (w941427 * β) β hβ
    let F : w872068 n l → w872068 n l ⧸ d.K' := fun a' =>
      if h : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ w513889 L l then
        ((h.choose * t : w872068 n l) : w872068 n l ⧸ d.K') else ((1 : w872068 n l) : w872068 n l ⧸ d.K')
    refine ⟨s1.image F, Finset.card_image_le.trans w796010, ?_⟩
    rintro k hk ⟨g, hg, w112245, h3⟩
    have hq : k'⁻¹ * k ∈ d.P C := (d.P C).mul_mem ((d.P C).inv_mem hk') hk
    have w536161 := hPG k' hk'
    have hg' : k'⁻¹ * g * k' ∈ G L ℚ_[l] := w920129 _ _ _ ((G L ℚ_[l]).inv_mem w536161) hg w536161
    have w718143 : (k'⁻¹ * g * k').1 * d.e = d.e := by
      obtain ⟨c1, c2⟩ := (Submonoid.mem_units_iff _ _).1 (hPe k' hk')
      rw [Submonoid.mem_centralizer_iff] at c1 c2
      have e1 := c1 d.e (Set.mem_singleton _)
      have e2 := c2 d.e (Set.mem_singleton _)
      rw [Units.val_mul, Units.val_mul, mul_assoc, ← e1, ← mul_assoc, mul_assoc ((k'⁻¹ : w872068 n l) : w427199 n ℚ_[l]), w112245,
        ← e2, mul_assoc, Units.inv_mul, mul_one]
    have w977972 : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t ∈ w513889 L l := by
      have e : t⁻¹ * (k'⁻¹ * g * k') * (k'⁻¹ * k) * t = (k' * t)⁻¹ * g * (k * t) := by group
      rw [e]
      exact h3
    have w700477 := hM' n L l a β B δ w t d hB (k'⁻¹ * k) hq _ hg' w718143 w977972
    have w139292 : t⁻¹ * (k'⁻¹ * k) * t ∈ G L ℚ_[l] := w920129 _ _ _ ((G L ℚ_[l]).inv_mem w449538) (hPG _ hq) w449538
    obtain ⟨a', ha', h4⟩ := hs1 _ w139292 w700477
    have hex : ∃ k ∈ d.P C, a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t) ∈ w513889 L l := ⟨k, hk, h4⟩
    refine Finset.mem_image.2 ⟨a', ha', ?_⟩
    simp only [F, dif_pos hex]
    obtain ⟨w532320, w560937⟩ := hex.choose_spec
    apply QuotientGroup.eq.2
    have e : (hex.choose * t)⁻¹ * (k * t) = t⁻¹ * (hex.choose⁻¹ * k) * t := by group
    rw [e]
    refine w036682 _ ((d.P C).mul_mem ((d.P C).inv_mem w532320) hk) ?_
    have e2 : t⁻¹ * (hex.choose⁻¹ * k) * t =
        (a'⁻¹ * (t⁻¹ * (k'⁻¹ * hex.choose) * t))⁻¹ * (a'⁻¹ * (t⁻¹ * (k'⁻¹ * k) * t)) := by group
    rw [e2]
    exact (w513889 L l).mul_mem ((w513889 L l).inv_mem w560937) h4
  have w633752 : ∀ u, w265173 L (w972854 l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u →
      l ^ a ≤ l ^ (w997517 * β) * (w513889 L l).relIndex (w381933 ⊓ MulAction.stabilizer (w872068 n l) ((u * t : w872068 n l) : w872068 n l ⧸ d.K')) ∧
      (w682326.map (MulAut.conj t).toMonoidHom).relIndex
        (w381933 ⊓ MulAction.stabilizer (w872068 n l) ((u * t : w872068 n l) : w872068 n l ⧸ d.K')) ≤ l ^ ((2 * (w997517 * β) + β) * n ^ 2) := by
    intro u hu
    obtain ⟨w084595, w783067⟩ := hS' n L l a β B δ w t d hB u hu
    refine ⟨w084595, ?_⟩
    obtain ⟨s2, w759313, w344415⟩ := w948159 w797025 L (w997517 * β) β hβ
    refine ((w601358 (w682326.map (MulAut.conj t).toMonoidHom) ((w513889 L l).map (MulAut.conj t).toMonoidHom)
      (w381933 ⊓ MulAction.stabilizer (w872068 n l) ((u * t : w872068 n l) : w872068 n l ⧸ d.K')) (s2.image fun a' => t * a' * t⁻¹)
      ?_ ?_).2).trans (Finset.card_image_le.trans w759313)
    · intro g hg
      have w455624 : g ∈ w381933 := (Subgroup.mem_inf.1 hg).1
      have w839725 : g ∈ G L ℚ_[l] := (Subgroup.mem_inf.1 w455624).1
      obtain ⟨a', ha', h4⟩ := w344415 _ (w920129 _ _ _ ((G L ℚ_[l]).inv_mem w449538) w839725 w449538) (w783067 g hg)
      refine ⟨t * a' * t⁻¹, Finset.mem_image.2 ⟨a', ha', rfl⟩, Subgroup.mem_map.2 ⟨a'⁻¹ * (t⁻¹ * g * t), h4, ?_⟩⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    · intro g hg g' hg' h3
      obtain ⟨k, hk, w105152⟩ := Subgroup.mem_map.1 h3
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at w105152
      have hk' : k = t⁻¹ * (g⁻¹ * g') * t := by rw [← w105152]; group
      have w759933 : k ∈ w381933 := by
        rw [hk']
        exact w381933.mul_mem (w381933.mul_mem (w381933.inv_mem w400802)
          (w381933.mul_mem (w381933.inv_mem (Subgroup.mem_inf.1 hg).1) (Subgroup.mem_inf.1 hg').1)) w400802
      refine Subgroup.mem_map.2 ⟨k, w081928 k hk w759933, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact w105152
  have w217862 : ∀ k ∈ d.P C, ∃ g ∈ w896646 L ℚ_[l], t⁻¹ * g * k * t ∈ d.K' := by
    intro k hk
    refine ⟨t * (k * t⁻¹ * k⁻¹), (w896646 L ℚ_[l]).mul_mem w770321
      (w406940 L w238992 k (w443620 L (hPG k hk)) _ ((w896646 L ℚ_[l]).inv_mem w770321)), ?_⟩
    have e : t⁻¹ * (t * (k * t⁻¹ * k⁻¹)) * k * t = k := by group
    rw [e]
    exact w246266 hk
  have hrefl : ∀ k ∈ d.P C, ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k * t) ∈ w513889 L l :=
    fun k _ => ⟨1, (G L ℚ_[l]).one_mem, by simp, by simp⟩
  have hsymm : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, (∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ w513889 L l) →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k * t)⁻¹ * g * (k' * t) ∈ w513889 L l := by
    rintro k _ k' _ ⟨g, hg, w112245, h3⟩
    refine ⟨g⁻¹, (G L ℚ_[l]).inv_mem hg, ?_, ?_⟩
    · calc (g⁻¹).1 * d.e = (g⁻¹).1 * (g.1 * d.e) := by rw [w112245]
        _ = d.e := by rw [← mul_assoc, Units.inv_mul, one_mul]
    · have e : (k * t)⁻¹ * g⁻¹ * (k' * t) = ((k' * t)⁻¹ * g * (k * t))⁻¹ := by group
      rw [e]
      exact (w513889 L l).inv_mem h3
  have hsep : ∀ k ∈ d.P C, ∀ k' ∈ d.P C, ((k * t : w872068 n l) : w872068 n l ⧸ d.K') = ((k' * t : w872068 n l) : w872068 n l ⧸ d.K') →
      ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ w513889 L l := by
    intro k _ k' _ h
    refine ⟨1, (G L ℚ_[l]).one_mem, by simp, ?_⟩
    rw [mul_one]
    exact (Subgroup.mem_inf.1 (QuotientGroup.eq.1 h.symm)).1
  obtain ⟨V, S, hV1, hV2, w962639, w810971⟩ := w838676 d.K' (w513889 L l) w381933 w682326 (d.P C) (w896646 L ℚ_[l]) t
    (fun u => w265173 L (w972854 l) c (LinearMap.range d.e.mulVecLin) (-d.h) ((l : ℝ) ^ (C / 2 * β))⁻¹ u)
    (fun k k' => ∃ g ∈ G L ℚ_[l], g.1 * d.e = d.e ∧ (k' * t)⁻¹ * g * (k * t) ∈ w513889 L l)
    (l ^ a) (l ^ (w997517 * β)) (l ^ ((2 * (w997517 * β) + β) * n ^ 2)) (l ^ ((2 * 0 + C * β) * n ^ 2))
    (l ^ ((2 * (w941427 * β) + β) * n ^ 2))
    (pow_pos w377836 a) inf_le_left w246266 w400802 w864821 w396134 w081928
    (hD' n L l a β B δ w t d)
    (fun u hu => w287066 L (w972854 l) hu)
    (fun m hm g hg => w406940 L w238992 m (w443620 L (w220316 L (w864821 hm)).1) g hg)
    w633752
    (fun S' w359282 h1 h2 => w916895 w048529 w381933 w682326 S' t s w400802 w862527 hst w396134 w359282 hcomm h1 h2)
    w348551.toFinset (fun y => w348551.mem_toFinset)
    w886459 w300637 w122819 w227108
    hrefl hsymm hsep hN1 w217862
  have w868705 : w661683 ≤ w661683 + w997517 + (2 * w997517 + 1) * c ^ 2 + C * c ^ 2 + (2 * w941427 + 1) * c ^ 2 := by
    simp only [add_assoc]; exact Nat.le_add_right _ _
  refine ⟨V.card, S.card, ⟨⟨inf_le_left, w303822, w402687 d _ (by omega), w449538,
    w470802 w802162 (pow_le_pow_right₀ w239942 (Nat.add_le_add_left (Nat.mul_le_mul w868705 le_rfl) _))⟩,
    ⟨V, le_rfl, hV1, hV2⟩,
    ⟨S, rfl, fun k hk => ⟨(w962639 k hk).1, (w962639 k hk).2.1,
      fun k' hk' g hg w112245 h3 => (w962639 k hk).2.2 k' hk' ⟨g, hg, w112245, h3⟩⟩⟩⟩, ?_⟩
  have h1 : (2 * (w997517 * β) + β) * n ^ 2 ≤ (2 * w997517 + 1) * c ^ 2 * β := by
    calc (2 * (w997517 * β) + β) * n ^ 2 = ((2 * w997517 + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * w997517 + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * w997517 + 1) * c ^ 2 * β := by ring
  have h2 : (2 * 0 + C * β) * n ^ 2 ≤ C * c ^ 2 * β := by
    calc (2 * 0 + C * β) * n ^ 2 = (C * β) * n ^ 2 := by ring
      _ ≤ (C * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = C * c ^ 2 * β := by ring
  have h3 : (2 * (w941427 * β) + β) * n ^ 2 ≤ (2 * w941427 + 1) * c ^ 2 * β := by
    calc (2 * (w941427 * β) + β) * n ^ 2 = ((2 * w941427 + 1) * β) * n ^ 2 := by ring
      _ ≤ ((2 * w941427 + 1) * β) * c ^ 2 := Nat.mul_le_mul le_rfl hn2
      _ = (2 * w941427 + 1) * c ^ 2 * β := by ring
  have w354342 : w997517 * β + (2 * (w997517 * β) + β) * n ^ 2 + (2 * 0 + C * β) * n ^ 2 + (2 * (w941427 * β) + β) * n ^ 2 ≤
      (w661683 + w997517 + (2 * w997517 + 1) * c ^ 2 + C * c ^ 2 + (2 * w941427 + 1) * c ^ 2) * β := by
    have e : (w661683 + w997517 + (2 * w997517 + 1) * c ^ 2 + C * c ^ 2 + (2 * w941427 + 1) * c ^ 2) * β =
        w661683 * β + (w997517 * β + (2 * w997517 + 1) * c ^ 2 * β + C * c ^ 2 * β + (2 * w941427 + 1) * c ^ 2 * β) := by ring
    rw [e]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl h1) h2) h3
  have w462571 : l ^ (w997517 * β) * l ^ ((2 * (w997517 * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
      l ^ ((2 * (w941427 * β) + β) * n ^ 2) ≤
      l ^ ((w661683 + w997517 + (2 * w997517 + 1) * c ^ 2 + C * c ^ 2 + (2 * w941427 + 1) * c ^ 2) * β) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right w377836 w354342
  calc V.card * l ^ a ≤ l ^ (w997517 * β) * l ^ ((2 * (w997517 * β) + β) * n ^ 2) * l ^ ((2 * 0 + C * β) * n ^ 2) *
        l ^ ((2 * (w941427 * β) + β) * n ^ 2) * S.card := w810971
    _ ≤ _ := Nat.mul_le_mul_right _ w462571

end w937056

theorem w383108 (w914964 : w024916) (w612500 : w851379) (w565575 : w296086) : w641812 :=
  w470021 w914964 (w448008 w014201) w612500 w565575 w776085 w968592 w014201 w214379

end w581521.w608183
