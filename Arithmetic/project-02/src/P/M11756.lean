import P.M38506
import P.M82260
import P.M60378
import P.M26525
import P.M16696
import P.M18070

namespace w630365.w167906.w730583

open w387988.w430892 MvPolynomial

theorem w115223 (w058790 : w366495) {K : w186652} [NumberField K] {r n : ℕ}
    {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} (hρ : v178736 ρ) {ω : w473788 ρ} (H : ω.w606158)
    (span : ω.v862333) (closed : ω.v556251) (w157548 : ∀ m : ℕ, m ≠ 0 → ∀ p : H.v294081 v864631, ∃ q, m • q = p) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (o : Fin (r + 1)) (ζ : Fin (r + 1) → L), ω.v079265 o ζ := by
  classical
  have : IsAlgClosure K v864631 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  let S : w192698 := ⟨K, r, Fin n, ρ, hρ, ω, H, span, closed, v864631⟩
  obtain ⟨H₀, hc⟩ := w058790 S ⊤ fun _ _ => trivial
  obtain ⟨N, hN, w217408⟩ := w192698.w448409.w385762 S hc
  obtain ⟨-, -, -, K₀, _, _, _, _, Z, ⟨o, ξ, w660186, w512847, -⟩, hloc⟩ := hc
  have w264725 : ∀ p : S.G.v294081 S.E, Z.w440010 S.E p := fun p => by
    obtain ⟨q, rfl⟩ := w157548 N hN p
    change N • q ∈ S.w213036 Z
    rw [hloc]
    exact w217408 q trivial
  let L := IntermediateField.adjoin K (Set.range ξ)
  let ζ : Fin (r + 1) → L := fun l => ⟨ξ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  have w107972 : ∀ q : MvPolynomial (Fin (r + 1)) K, aeval ξ q = L.val (aeval ζ q) := fun q =>
    w806713.v713420 L.val ζ q
  refine ⟨L, inferInstance, inferInstance, o, ζ, ⟨w660186.1, Subtype.ext w660186.2.1, fun i => ?_⟩, ?_, ?_⟩
  · exact L.val.injective (show L.val (aeval ζ (ρ i)) = L.val 0 by rw [map_zero, ← w107972]; exact w660186.2.2 i)
  · apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  intro L' _ _ P q m hq h0
  have w219096 : aeval ξ q = 0 := by rw [w107972, h0, map_zero]
  have hE : ∀ p : S.G.v294081 S.E, aeval p.1.rep q = 0 := by
    intro p
    have w880555 := w264725 p (q.map (algebraMap K v864631)) m (hq.map _) (by
      obtain ⟨u, -, hu⟩ := w473788.v294081.v753664.w317189 w512847 (w473788.v294081.w627354 Z)
      rw [hu, w806713.w465852 (hq.map _), aeval_map_algebraMap, w219096, mul_zero])
    rwa [aeval_map_algebraMap] at w880555
  obtain ⟨o', x, hx, hPx⟩ := w473788.v294081.w940428 hρ P
  have hxq : aeval x q = 0 := by
    refine w743285.w672966 (E := v864631) (Set.range ρ ∪ {X o' - 1}) x ?_ q fun y hy => ?_
    · rintro _ (⟨i, rfl⟩ | h)
      · exact hx.2.2 i
      · rw [Set.mem_singleton_iff.1 h, map_sub, aeval_X, hx.2.1, map_one, sub_self]
    · have hyo : y o' = 1 := by
        have := hy (X o' - 1) (.inr rfl)
        rwa [map_sub, aeval_X, map_one, sub_eq_zero] at this
      obtain ⟨p, hp⟩ := w473788.v294081.w345183 (ω := ω) hρ (fun i => hy _ (.inl ⟨i, rfl⟩))
        ⟨o', hx.1, by rw [hyo]; exact one_ne_zero⟩
      obtain ⟨u, hu0, hu⟩ := w473788.v294081.v753664.w317189 hp (w473788.v294081.w627354 p)
      have := hE p
      rw [hu, w806713.w465852 hq] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hu0)
  obtain ⟨u, -, hu⟩ := w473788.v294081.v753664.w317189 hPx (w473788.v294081.w627354 P)
  rw [hu, w806713.w465852 hq, hxq, mul_zero]

end w630365.w167906.w730583
