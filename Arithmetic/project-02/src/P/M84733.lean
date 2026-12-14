import P.M21824

noncomputable section
namespace w439130.v240138.w478512
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open w285463 w285463.v861911 w285463.v296206
open w919802

namespace w311260

theorem w599872 {A B L : Type} [CommRing A] [CommRing B] [Algebra A B] [Field L] (δ : Derivation A B B)
    (h : w251316 δ) (h' : w300133 δ) (U : ValuationSubring L) (ρ : B →+* L) (m : ∀ b, ρ b ∈ U) (a : B)
    (ha : ρ (δ a) ≠ 0) : ∃ u, ρ (δ u) ≠ 0 ∧ U.valuation (ρ u) ≤ U.valuation (ρ (δ u)) := by
  obtain ⟨_, P, -⟩ := h
  obtain ⟨n, u, hu, e⟩ := w519636.w850687 A B δ P.toGenerators.finiteType h'
  have key : ∀ c, (∀ l, U.valuation (ρ (δ (u l))) ≤ c) → ∀ b ∈ Ideal.span (Set.range δ), U.valuation (ρ b) ≤ c := by
    intro c hc b hb
    rw [← e] at hb
    induction hb using Submodule.span_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact hc l
    | zero => simp
    | add x y _ _ p q => rw [map_add]; exact U.valuation.map_add_le p q
    | smul r x _ p =>
      rw [smul_eq_mul, map_mul, map_mul]
      exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (m r))).trans p
  have k := fun c hc => key c hc _ (Ideal.subset_span ⟨a, rfl⟩)
  cases isEmpty_or_nonempty (Fin n) with
  | inl i => exact (ha (by simpa using k 0 i.elim)).elim
  | inr i =>
    obtain ⟨l, hl⟩ := Finite.exists_max fun l => U.valuation (ρ (δ (u l)))
    exact ⟨u l, fun z => ha (by simpa [z] using k _ hl), key _ hl _ (hu l)⟩

end w311260

theorem w389995 (h : w014425) : v795747 := by
  intro K L _ _ _ _ Φ d S U hU
  obtain ⟨γ, g⟩ := h.w762991 K L Φ d S
  obtain ⟨y, n⟩ := v903378 S hU
  obtain ⟨ν, O, P, a, top, r⟩ := w572503 w519636 w727006 (w472446 w519636 (w096806 w519636) w727006)
    Φ.tow945100
  obtain ⟨j, w983405⟩ := TopologicalSpace.Opens.mem_iSup.1 (top.ge (Set.mem_univ y))
  obtain ⟨-, sub, w026888, alt⟩ := r j
  have w726451 := n.1.mem_open (O j).2 w983405
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (P j).B →+* L, ∀ s, v230335 S.q ((P j).ι s) (ρ s) := hom (P j).U (P j).mem (sub w726451)
  have ul := (w519636.w546907 Φ.X).2.2 (P j).U (P j).mem
  have m : ∀ b, ρ b ∈ U := fun b => v049065 (n.2 _ (ul b y (sub w983405)).1) (hρ b)
  have w585824 := v231634 ((P j).unit y (sub w983405)) (w457840 (w026888 y w983405))
  obtain ⟨w, hw⟩ := ex (w841299 n.1 w585824).2.1
  have w093729 := v231634 (w026888 _ w726451) (((w727006 Φ.tow945100).2.2 _).2.2 S.off)
  rw [div_mul_cancel₀ _ (w248437 (w727006 _).1 _)] at w093729
  have a0 := (v050325 (hρ (a j))).2 w093729
  have key : ∀ u, U.valuation (d (ρ u)) = U.valuation (ρ ((P j).δ u)) * U.valuation (ρ (a j)) * U.valuation (γ y) := by
    intro u
    rw [v739766 g n.1 (((P j).slope u).trans ?_) (hρ u) (mul (mul (hρ ((P j).δ u)) (hρ (a j))) hw) U, map_mul, map_mul,
      w401672 n w585824 hw, mul_one]
    have := w093729.1
    have := w248437 (w727006 Φ.tow945100).1 y
    have := (w519636.w859975 Φ.tow919280 y).1
    congr 1
    rw [w945100.v222264]
    field_simp
  rcases alt with c | c
  · obtain ⟨b, hb⟩ := ((w519636.w237478 Φ.tow919280).2.2 (P j).tow289150 _ (sub w726451)).1 S.smooth
    obtain ⟨u, u0, w573261⟩ := w311260.w599872 (P j).δ (P j).w829620 (P j).nodal U ρ m b
      ((v050325 (hρ _)).2 ((ul _ _ (sub w726451)).2.2 hb))
    have k := key u
    rw [w401672 n (c y w983405) (hρ _), mul_one] at k
    have : ρ u ≠ 0 := fun z => by simp [z, u0, (g y n.1).1] at k
    refine ⟨γ y, ρ u, size g n, ?_⟩
    rw [map_div₀, le_div_iff₀ (zero_lt_iff.2 (by simpa using this)), k, mul_comm]
    gcongr
  · refine ⟨γ y, ρ (a j), size g n, ?_⟩
    rw [map_div₀, key, w401672 n (c y w983405) (hρ _), one_mul, mul_div_cancel_left₀ _ (by simpa using a0)]

end w439130.v240138.w478512
