module
public import P.M48802

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497
open _root_.w439130.w611278.Dual _root_.w439130.w611278.w561494 IntermediateField

namespace w244055

theorem w531857 [Algebra w687479 ℂ] {X Y : Set ℂ} (h : X ⊆ Y) {y : ℂ}
    (hy : IsAlgebraic (adjoin w687479 X) y) : IsAlgebraic (adjoin w687479 Y) y := by
  have hle : adjoin w687479 X ≤ adjoin w687479 Y := adjoin.mono _ _ _ h
  let : Algebra (adjoin w687479 X) (adjoin w687479 Y) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (adjoin w687479 X) (adjoin w687479 Y) ℂ := .of_algebraMap_eq fun _ => rfl
  exact hy.extendScalars (IntermediateField.inclusion hle).injective

theorem w200843 [Algebra w687479 ℂ] {X S : Set ℂ} (h : ∀ s ∈ S, IsAlgebraic (adjoin w687479 X) s)
    {y : ℂ} (hy : y ∈ adjoin w687479 S) : IsAlgebraic (adjoin w687479 X) y := by
  have hle : adjoin w687479 S ≤ (algebraicClosure (adjoin w687479 X) ℂ).restrictScalars w687479 :=
    adjoin_le_iff.2 fun s hs => (mem_restrictScalars _).2 (mem_algebraicClosure_iff.2 (h s hs))
  exact mem_algebraicClosure_iff.1 ((mem_restrictScalars _).1 (hle hy))

theorem w911216 [Algebra w687479 ℂ] (k : w997902) {K : w186652} {A : w864268 K} {g : ℕ}
    {x : Fin g → A.v777681} (hx : v359387 K x) {P : A.v566686 (v929462 K)} {χ : A.v777681 →+* ℂ}
    (hP : w405265 P χ) : AlgebraicIndependent w687479 (χ ∘ x) := by
  have hc : χ.comp (algebraMap K A.v777681) = v929462 K := ((k.w158682 K ℂ A (v929462 K)).2.1 P χ hP).1
  let χ' : A.v777681 →ₐ[K] ℂ := { χ with commutes' := fun c => RingHom.congr_fun hc c }
  have h1 : AlgebraicIndependent K (χ' ∘ x) := hx.1.map' χ'.toRingHom.injective
  exact h1.extendScalars w687479

end w244055

public theorem w075777 : w997902 → w603376 → w727860 → w376048 := by
  intro k w197245 hex _ K _ A g φ x R I _ _ t P χ hx w592256 hind hP
  classical
  have key : ∀ s : Finset R, ∃ ζ : A.v777681 →+* ℂ, w405265 (P none + ∑ r ∈ s, P (some r)) ζ ∧
      (∀ y, w779523 (fun p : {p : Option R × I // p.1 = none ∨ ∃ r ∈ s, p.1 = some r} => t p.1.1 p.1.2)
        (ζ y)) ∧ ∀ D : Fin g → Derivation w687479 ℂ ℂ, (∀ k, ∀ r ∈ s, ∀ i, D k (t (some r) i) = 0) →
          v080867 φ x ζ D = v080867 φ x (χ none) D ∨ v080867 φ x ζ D = -v080867 φ x (χ none) D := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨χ none, by simpa using (hP none).1, fun y => ?_, fun D _ => Or.inl rfl⟩
      refine w244055.w531857 ?_ ((hP none).2 y)
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨(none, i), Or.inl rfl⟩, rfl⟩
    | insert r₀ s hr₀ ih =>
      obtain ⟨ζ, w355561, w953377, w193422⟩ := ih
      have hB : ∀ y ∈ adjoin w687479 (Set.range (χ (some r₀))), w779523 (t (some r₀)) y := fun y hy =>
        w244055.w200843 (by rintro _ ⟨z, rfl⟩; exact (hP (some r₀)).2 z) hy
      have hinj : Function.Injective (Sum.elim (fun i : I => (some r₀, i))
          (fun p : {p : Option R × I // p.1 = none ∨ ∃ r ∈ s, p.1 = some r} => p.1)) := by
        have hout : ∀ i : I, ¬((some r₀, i).1 = none ∨ ∃ r ∈ s, (some r₀, i).1 = some r) := by
          rintro i (hq | ⟨r, hr, hq⟩)
          · simp at hq
          · simp only [Option.some.injEq] at hq
            subst hq
            exact hr₀ hr
        rintro (i | ⟨p, hp⟩) (j | ⟨q, hq⟩) h
        · simp only [Sum.elim_inl, Prod.mk.injEq, true_and] at h
          rw [h]
        · simp only [Sum.elim_inl, Sum.elim_inr] at h
          subst h
          exact absurd hq (hout i)
        · simp only [Sum.elim_inl, Sum.elim_inr] at h
          subst h
          exact absurd hp (hout j)
        · simp only [Sum.elim_inr] at h
          subst h
          rfl
      have hsum : AlgebraicIndependent w687479 (Sum.elim (t (some r₀))
          (fun p : {p : Option R × I // p.1 = none ∨ ∃ r ∈ s, p.1 = some r} => t p.1.1 p.1.2)) := by
        convert hind.comp _ hinj using 1
        funext z
        cases z <;> rfl
      have w559697 : AlgebraicIndependent (adjoin w687479 (Set.range (χ (some r₀)))) (ζ ∘ x) :=
        (hex I _ (t (some r₀)) _ _ hsum).1 hB (Fin g) (ζ ∘ x)
          (w244055.w911216 k hx w355561) fun j => w953377 (x j)
      obtain ⟨ζ', w443957, w914470, w158600⟩ := w592256.2 _ _ ζ (χ (some r₀)) (adjoin w687479 (Set.range (χ (some r₀)))) w355561 (hP (some r₀)).1
        (fun y => subset_adjoin _ _ ⟨y, rfl⟩) w559697
      refine ⟨ζ', ?_, fun y => ?_, fun D hD => ?_⟩
      · rw [Finset.sum_insert hr₀]
        convert w443957 using 1
        abel
      · refine w244055.w200843 ?_ (w914470 y)
        rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
        · refine w244055.w531857 ?_ (w953377 z)
          rintro _ ⟨⟨p, hp⟩, rfl⟩
          exact ⟨⟨p, hp.imp id fun ⟨r, hr, h⟩ => ⟨r, Finset.mem_insert_of_mem hr, h⟩⟩, rfl⟩
        · refine w244055.w531857 ?_ ((hP (some r₀)).2 z)
          rintro _ ⟨i, rfl⟩
          exact ⟨⟨(some r₀, i), Or.inr ⟨r₀, Finset.mem_insert_self _ _, rfl⟩⟩, rfl⟩
      · have h1 : ∀ k y, D k (χ (some r₀) y) = 0 := fun k y =>
          ((w197245 I (t (some r₀))).2 (D k) _ ((hP (some r₀)).2 y)).1 (hD k r₀ (Finset.mem_insert_self _ _))
        rcases w158600 D h1 with h | h <;>
          rcases w193422 D (fun k r hr i => hD k r (Finset.mem_insert_of_mem hr) i) with h' | h' <;>
          simp [h, h']
  obtain ⟨ζ, w355561, -, w193422⟩ := key Finset.univ
  exact ⟨ζ, by rwa [Fintype.sum_option], fun D hD => w193422 D fun k r _ i => hD k r i⟩

end w439130.w611278.v274497
