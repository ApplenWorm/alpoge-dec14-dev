module
public import P.M02457

@[expose] public section

noncomputable section
namespace w387988.w430892.w785084
open MvPolynomial
open scoped WithZero

theorem w950047 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (hρ : v178736 ρ) (ω : w473788 ρ) {K : Type} [Field K] [Algebra k K] (w : Valuation K ℤᵐ⁰)
    (hk : ∀ c : k, w (algebraMap k K c) ≤ 1) (δ : Derivation k K K) (w550570 : ∀ x, w x ≤ 1 → w (δ x) ≤ 1)
    (w941878 : ∀ x, w x ≤ 1 → x ≠ 0 → w (δ x / x) ≤ 1) {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (ho : ω.w402805 o ξ) (a : Fin ω.g) : w (ω.v080867 a o ξ δ) ≤ 1 := by
  obtain ⟨b, hb⟩ := Finite.exists_max fun l => w (ξ l)
  have w055743 : ξ b ≠ 0 := fun h => by
    have := hb o
    rw [ho.2.1, h, map_one, map_zero] at this
    exact one_ne_zero (le_antisymm this zero_le')
  have hint : w728480 ω.Λ ξ := ⟨o, ho.1, by rw [ho.2.1]; exact one_ne_zero⟩
  have hx : ∀ l, w (ξ l / ξ b) ≤ 1 := fun l => by
    rw [map_div₀]
    exact (div_le_one₀ (by simpa [pos_iff_ne_zero] using w055743)).mpr (hb l)
  rw [w473788.w741879 hρ ho w055743 a δ]
  refine w.map_sum_le fun l _ => ?_
  rw [map_mul]
  refine mul_le_one' (w126703.w034843 w hk _ hx _) ?_
  split_ifs with hl
  · exact w941878 _ (hx l) (div_ne_zero (ω.unit K ξ ho.2.2 hint b w055743 l hl) w055743)
  · exact w550570 _ (hx l)

theorem w738118 {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : v178736 ρ) (ω : w473788 ρ) {E L : Type} [Field E] [Field L]
    [Algebra k E] [Algebra E L] [Algebra k L] [IsScalarTower k E L] {n : ℕ} (o : Fin n → Fin (r + 1))
    (x : Fin n → Fin (r + 1) → L) (hx : ∀ j, ω.w402805 (o j) (x j)) (s : L) (μ : Fin n → Fin ω.g → E)
    (hs : ∀ v : Derivation E L L, v s = ∑ j, ∑ a, μ j a • ω.v080867 a (o j) (x j) v) (v : Derivation E L L) :
    v s = 0 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  by_cases halg : IsAlgebraic E s
  · exact w671996.w787316 (C := L) v halg
  exfalso
  let g : Option (Fin n × Fin (r + 1)) → L := fun t => t.elim s fun p => x p.1 p.2
  let K := IntermediateField.adjoin E (Set.range g)
  haveI : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let w763547 : Option (Fin n × Fin (r + 1)) → K := fun t => ⟨g t, IntermediateField.subset_adjoin E _ ⟨t, rfl⟩⟩
  have hgen : IntermediateField.adjoin E (Set.range w763547) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  let w821985 : K := w763547 none
  let w374815 : Fin n → Fin (r + 1) → K := fun j l => w763547 (some (j, l))
  have hxK : ∀ j, x j = algebraMap K L ∘ w374815 j := fun j => rfl
  have hsK : Transcendental E w821985 := fun h => halg (h.algebraMap (A := L))
  have w065551 : ∀ j, ω.w402805 (o j) (w374815 j) := fun j => by
    refine ⟨(hx j).1, (algebraMap K L).injective ?_, fun i => (algebraMap K L).injective ?_⟩
    · rw [map_one]; exact (hx j).2.1
    · rw [map_zero, ← aeval_algebraMap_apply, ← hxK]; exact (hx j).2.2 i
  obtain ⟨E', w, π, D, c, hπ, w745764, hws, hres, hD, hc, w058356⟩ :=
    w126703.w513688 hgen hsK
  have : CharZero E' := charZero_of_injective_algebraMap (algebraMap E E').injective
  obtain ⟨δ, w550570, w941878, w006139⟩ := w126703.w695823 w hπ w745764 hres hD hc w058356
  let w250982 : Derivation E K K := δ.restrictScalars E
  obtain ⟨w407988, w785565⟩ := w671996.w924966 (K := L) w250982
  have w950536 : ∀ e : E, w (algebraMap E K e) ≤ 1 := fun e => w745764 (algebraMap E E' e)
  have hk : ∀ a : k, w (algebraMap k K a) ≤ 1 := fun a => by
    rw [IsScalarTower.algebraMap_apply k E K]
    exact w950536 _
  have w592256 : ∀ j a, ω.v080867 a (o j) (x j) w407988 = algebraMap K L (ω.v080867 a (o j) (w374815 j) w250982) := fun j a => by
    simp only [w473788.v080867, map_sum, map_mul, hxK, Function.comp_apply, w785565, aeval_algebraMap_apply]
  have hsum : w250982 w821985 = ∑ j, ∑ a, μ j a • ω.v080867 a (o j) (w374815 j) w250982 := by
    apply (algebraMap K L).injective
    have h1 : w407988 (algebraMap K L w821985) = ∑ j, ∑ a, μ j a • ω.v080867 a (o j) (x j) w407988 := hs w407988
    rw [w785565] at h1
    rw [h1]
    simp only [w592256, map_sum, ← IsScalarTower.coe_toAlgHom' E K L, map_smul]
  let w161881 : Derivation k K K := w250982.restrictScalars k
  have w107972 : ∀ j a, w (ω.v080867 a (o j) (w374815 j) w250982) ≤ 1 := fun j a =>
    w950047 hρ ω w hk w161881 w550570 w941878 (w065551 j) a
  have hle : w (w250982 w821985) ≤ 1 := by
    rw [hsum]
    refine w.map_sum_le fun j _ => w.map_sum_le fun a _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact mul_le_one' (w950536 _) (w107972 j a)
  exact (w006139 w821985 hws).not_ge hle

end w387988.w430892.w785084
