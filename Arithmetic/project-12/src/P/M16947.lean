module

public import P.M49636
public import P.M87619
public import P.M20270

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560912.w575358
variable {L : Type*} [w694147 L]

theorem w213192 {ι : Type*} [DecidableEq ι] [Fintype ι] {deg : L → ℝ} {F : Finset ι → L} (h0 : deg (F ∅) = 0)
    (top : F Finset.univ = ⊤) {z : w560912 L} {f : ι → ℝ} (step : ∀ a, z.step a = F (Finset.univ.filter (a ≤ f ·))) :
    w615686 deg z = ∫ a, w398375 (fun D => deg (F D)) f a := by
  have e : w398375 (fun D => deg (F D)) f = fun a => deg (z.step a) - if a ≤ 0 then deg ⊤ else 0 := by
    funext a
    rw [w398375, step, top]
  have int := w776897 (g := fun D => deg (F D)) h0 f
  rw [e] at int ⊢
  exact w626992 int

section w566519
variable {x y : w560912 L} {n m : ℕ} {β : Fin (n + 1) → ℝ} {γ : Fin (m + 1) → ℝ}

def v205952 (x y : w560912 L) (β : Fin (n + 1) → ℝ) (γ : Fin (m + 1) → ℝ) (D : Finset (Fin (n + 1) × Fin (m + 1))) : L :=
  D.sup fun p => x.step (β p.1) ⊓ y.step (γ p.2)

theorem w110392 {D : Finset (Fin (n + 1) × Fin (m + 1))} {p : Fin (n + 1) × Fin (m + 1)} (hp : p ∈ D) :
    x.step (β p.1) ⊓ y.step (γ p.2) ≤ v205952 x y β γ D :=
  Finset.le_sup (f := fun p : Fin (n + 1) × Fin (m + 1) => x.step (β p.1) ⊓ y.step (γ p.2)) hp

theorem w959338 (D E : Finset (Fin (n + 1) × Fin (m + 1))) :
    v205952 x y β γ (D ∪ E) = v205952 x y β γ D ⊔ v205952 x y β γ E := Finset.sup_union

theorem w103473 (hx : w057328 x β) (hy : w057328 y γ) {D E : Finset (Fin (n + 1) × Fin (m + 1))}
    (hD : IsUpperSet (D : Set (Fin (n + 1) × Fin (m + 1)))) (hE : IsUpperSet (E : Set (Fin (n + 1) × Fin (m + 1)))) :
    v205952 x y β γ (D ∩ E) = v205952 x y β γ D ⊓ v205952 x y β γ E := by
  refine le_antisymm (le_inf (Finset.sup_mono Finset.inter_subset_left) (Finset.sup_mono Finset.inter_subset_right))
    ((w526293 (x.anti.comp_monotone hx.strict.monotone) (y.anti.comp_monotone hy.strict.monotone) D E).trans_le
      (Finset.sup_le fun q hq => w110392 (p := q.1 ⊔ q.2) ?_))
  exact Finset.mem_inter.2 ⟨hD le_sup_left (Finset.mem_product.1 hq).1, hE le_sup_right (Finset.mem_product.1 hq).2⟩

theorem w740032 (hx : w057328 x β) (hy : w057328 y γ) : v205952 x y β γ Finset.univ = ⊤ :=
  top_le_iff.1 (by simpa [hx.top, hy.top] using w110392 (x := x) (y := y) (β := β) (γ := γ) (Finset.mem_univ (0, 0)))

theorem w488038 (hx : w057328 x β) (hy : w057328 y γ) (a : ℝ) :
    x.step a = v205952 x y β γ (Finset.univ.filter fun p => a ≤ β p.1) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_left.trans (x.anti (Finset.mem_filter.1 hp).2))
  rcases hx.next a with e | ⟨i, hi, e⟩
  · simp [e]
  · exact le_trans (by simp [e, hy.top]) (w110392 (p := (i, 0)) (by simpa using hi))

theorem w263656 (hx : w057328 x β) (hy : w057328 y γ) (a : ℝ) :
    y.step a = v205952 x y β γ (Finset.univ.filter fun p => a ≤ γ p.2) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_right.trans (y.anti (Finset.mem_filter.1 hp).2))
  rcases hy.next a with e | ⟨j, hj, e⟩
  · simp [e]
  · exact le_trans (by simp [e, hx.top]) (w110392 (p := (0, j)) (by simpa using hj))

theorem w360029 (fin : (range x.step).Finite) (hx : w057328 x β) (hy : w057328 y γ) (c : ℝ) :
    (v078602 x y).step c = v205952 x y β γ (Finset.univ.filter fun p => c ≤ β p.1 + γ p.2) := by
  rw [w552407 fin, hx.w764027]
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun p hp => ?_)
  · rcases hy.next (c - β i) with e | ⟨j, hj, e⟩
    · simp [e]
    · exact e ▸ w110392 (p := (i, j)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, sub_le_iff_le_add'.1 hj⟩)
  · exact (inf_le_inf_left _ (y.anti (sub_le_iff_le_add'.2 (Finset.mem_filter.1 hp).2))).trans
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c - β i)) (Finset.mem_univ p.1))

theorem w545238 {S : Sublattice L} (hx : w057328 x β) (hxS : ∀ a, x.step a ∈ S) (hyS : ∀ a, y.step a ∈ S)
    (D : Finset (Fin (n + 1) × Fin (m + 1))) : v205952 x y β γ D ∈ S := by
  obtain ⟨a, ha⟩ := hx.v906890
  exact Finset.sup_induction (ha ▸ hxS a) (fun _ h₁ _ h₂ => S.supClosed h₁ h₂)
    fun i _ => S.infClosed (hxS _) (hyS _)
end w566519

theorem w577358 (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : w560912 L}
    (hx : (range x.step).Finite) (hy : (range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : w615686 deg x + w615686 deg y ≤ w615686 deg (v078602 x y) := by
  obtain ⟨n, β, hβ⟩ := w481693 hx
  obtain ⟨m, γ, hγ⟩ := w481693 hy
  have bot : deg (v205952 x y β γ ∅) = 0 := h0
  rw [w213192 bot (w740032 hβ hγ) (w488038 hβ hγ), w213192 bot (w740032 hβ hγ) (w263656 hβ hγ),
    w213192 bot (w740032 hβ hγ) (w360029 hx hβ hγ)]
  refine w159592 bot (fun D E hD hE => ?_) (hβ.strict.monotone.comp monotone_fst)
    (hγ.strict.monotone.comp monotone_snd) fun p q h => ?_
  · rw [w959338, w103473 hβ hγ hD hE]
    exact sup _ (w545238 hβ hxS hyS D) _ (w545238 hβ hxS hyS E)
  · rcases Prod.lt_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact add_lt_add_of_lt_of_le (hβ.strict h₁) (hγ.strict.monotone h₂)
    · exact add_lt_add_of_le_of_lt (hβ.strict.monotone h₁) (hγ.strict h₂)

end w357961.w560912.w575358
