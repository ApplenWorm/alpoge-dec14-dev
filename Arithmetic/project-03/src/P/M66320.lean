module
public import P.M18511

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField

private theorem w908964 {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]
    {m n : w219925 L K g} (hc : ∀ j, (n.coord j : K) = m.coord j)
    (hf : (n.coeff : K) = m.coeff) : n.v489398 = m.v489398 := by
  simp only [w219925.v489398, hc, hf]

private theorem w759662 {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]
    {m n : w219925 L K g} (b : K) (hc : ∀ j, (n.coord j : K) = m.coord j)
    (hf : (n.coeff : K) = b * m.coeff) : n.v489398 = b • m.v489398 := by
  simp only [w219925.v489398, hc, hf, mul_smul]

private theorem w639186 {L : Type} [Field L] [NumberField L] (f : L →+* L) :
    Function.Bijective f :=
  AlgHom.bijective f.toRatAlgHom

private theorem w520211 {L E' : Type} [Field L] [NumberField L] [Field E'] [Algebra L E']
    (Γ : E' ≃+* E') (hΓ : ∀ a : L, Γ (algebraMap L E' a) ∈ Set.range (algebraMap L E')) :
    ∃ γ : L ≃+* L, ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a) := by
  choose f hf using hΓ
  have inj := (algebraMap L E').injective
  let F : L →+* L :=
    { toFun := f
      map_one' := inj (by rw [hf, map_one, map_one])
      map_mul' := fun a b => inj (by rw [hf, map_mul, map_mul, map_mul, hf, hf])
      map_zero' := inj (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => inj (by rw [hf, map_add, map_add, map_add, hf, hf]) }
  exact ⟨RingEquiv.ofBijective F (w639186 F), fun a => (hf a).symm⟩

private theorem v230108 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (t : K →+* ℂ) : ∃ s : L →+* ℂ, s.comp (algebraMap K L) = t := by
  let : Algebra K ℂ := t.toAlgebra
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let s : L →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨s.toRingHom, s.comp_algebraMap⟩

private def w360537 {g : ℕ} {K E : Type} [Field K] [Field E] [Algebra K E]
    (m : w219925 K E g) (b : E) (hb : b ≠ 0) : w219925 K E g where
  ring := m.ring ⊔ Algebra.adjoin K {b}
  w045900 := m.w045900.sup ⟨{b}, by rw [Finset.coe_singleton]⟩
  isFractionRing := by
    have := m.isFractionRing
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective (A := m.ring) z
    exact ⟨Subalgebra.inclusion le_sup_left x, Subalgebra.inclusion le_sup_left y, rfl⟩
  coord j := Subalgebra.inclusion le_sup_left (m.coord j)
  isTranscendenceBasis := m.isTranscendenceBasis
  coeff := ⟨b * m.coeff, mul_mem (le_sup_right (a := m.ring)
    (Algebra.subset_adjoin (Set.mem_singleton b))) (le_sup_left (b := Algebra.adjoin K {b})
    m.coeff.2)⟩
  coeff_ne_zero := by
    intro h
    have h' : b * (m.coeff : E) = 0 := congrArg Subtype.val h
    rcases mul_eq_zero.1 h' with h'' | h''
    · exact hb h''
    · exact m.coeff_ne_zero (Subtype.ext h'')

private theorem w584718 {g : ℕ} {K L E E' : Type} [Field K] [Field L] [NumberField L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (φ : E →+* E')
    (w006444 : w536922) (w807590 : w112911)
    (w706694 : ∀ m m' : w219925 L E' g, m.v703907 → m'.v703907 →
      ∃ a : L, a ≠ 0 ∧ m.v489398 = algebraMap L E' a • m'.v489398)
    (m₀ : w219925 K E g) (m₀' m₁ : w219925 L E' g) (hm₁ : m₁.v703907)
    (hc : ∀ j, (m₀'.coord j : E') = φ (m₀.coord j)) (hf : (m₀'.coeff : E') = φ m₀.coeff)
    (e : E') (he : e ≠ 0) (h1 : m₁.v489398 ≠ 0) (w365541 : m₀'.v489398 = e • m₁.v489398)
    (Γ : E' ≃+* E') (hΓ : w187704 (L := L) φ Γ) :
    ∃ c : L, Γ e⁻¹ = algebraMap L E' c * e⁻¹ := by
  obtain ⟨γ, hγ⟩ := w520211 Γ hΓ.2
  obtain ⟨n₀, w240377, w503811, -⟩ := w006444 g L E' γ Γ hγ m₀'
  obtain ⟨n₁, w357614, w424348, w702064⟩ := w006444 g L E' γ Γ hγ m₁
  have hn₀ : n₀.v489398 = m₀'.v489398 :=
    w908964 (fun j => by rw [w240377, hc, hΓ.1]) (by rw [w503811, hf, hΓ.1])
  have hreg : n₁.v703907 := fun s => by rw [w702064]; exact hm₁ _
  obtain ⟨κ, hκ, w393450⟩ := w706694 n₁ m₁ hreg hm₁
  have hconj := w807590 g L E' γ Γ hγ m₀' m₁ n₀ n₁ e w240377 w503811 w357614 w424348 w365541
  rw [hn₀, w365541, w393450, smul_smul] at hconj
  have heq : e = Γ e * algebraMap L E' κ := smul_left_injective E' h1 hconj
  have hκ' : algebraMap L E' κ ≠ 0 := (map_ne_zero _).2 hκ
  refine ⟨κ, ?_⟩
  rw [map_inv₀]
  have w781840 : Γ e ≠ 0 := (map_ne_zero Γ).2 he
  field_simp
  linear_combination heq

theorem w438394 : w774688 := by
  intro hBC hCD w006444 w770463 w807590 g K L E E' _ _ _ _ _ _ _ _ _ _ φ hcomp w706694 w860074 ⟨m₁, hm₁⟩ ⟨m₀⟩
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  obtain ⟨m₀', hc₀, hf₀, -⟩ := hBC g K L E E' φ hcomp m₀
  obtain ⟨-, e, he, w365541⟩ := w770463 g L E' m₀' m₁
  have h1 : m₁.v489398 ≠ 0 := (w770463 g L E' m₁ m₀').1
  obtain ⟨l, hl, b, hb⟩ := hCD K L E E' φ hcomp e⁻¹ (inv_ne_zero he)
    (w584718 φ w006444 w807590 w706694 m₀ m₀' m₁ hm₁ hc₀ hf₀ e he h1 w365541)
  have w055743 : b ≠ 0 := by
    intro h
    rw [h, map_zero, eq_comm, mul_eq_zero] at hb
    rcases hb with h' | h'
    · exact hl ((map_eq_zero _).1 h')
    · exact inv_ne_zero he h'
  let m := w360537 m₀ b w055743
  obtain ⟨m', hc', hf', hs'⟩ := hBC g K L E E' φ hcomp m
  have w249287 : m'.v489398 = algebraMap L E' l • m₁.v489398 := by
    have h2 : m'.v489398 = φ b • m₀'.v489398 :=
      w759662 (φ b) (fun j => by rw [hc', hc₀]; rfl)
        (by rw [hf', hf₀]; exact map_mul φ b m₀.coeff)
    rw [h2, hb, w365541, smul_smul, mul_assoc, inv_mul_cancel₀ he, mul_one]
  have hm' : m'.v703907 := w860074 m' m₁ l hl w249287 hm₁
  refine ⟨m, fun t => ?_, m', hm', hc', hf', hs'⟩
  obtain ⟨s, rfl⟩ := v230108 (L := L) t
  rw [← hs']
  exact hm' s

end w439130.w611278
