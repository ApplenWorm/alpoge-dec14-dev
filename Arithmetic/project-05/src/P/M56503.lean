import P.M67900
import P.M11774
import P.M18070
import P.M14823

namespace w630365

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial w387988.w430892

namespace w743285

variable {K : w186652} {A : w864268 K} {r n : ℕ} {c : A.w874488 (r + 1)}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) K} {ω : w473788 ρ} {G : ω.w606158}
  {f : Additive (A.v294081 (algebraMap K v864631)) ≃+ G.v294081 v864631}

theorem w994200 (hρ : v178736 ρ) (hΛ : ∀ b, ω.Λ b = ∅) {w871030 : Type} [Field w871030] [Algebra K w871030]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → w871030} (w938824 : ξ o = 1) (w117854 : ∀ i, aeval ξ (ρ i) = 0)
    (hadj : IntermediateField.adjoin K (Set.range ξ) = ⊤)
    (w219096 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → v864631, v915932 ρ y → aeval y q = 0)) :
    ω.v079265 o ξ := by
  refine ⟨⟨hΛ o, w938824, w117854⟩, hadj, fun L _ _ P q m hq h0 => ?_⟩
  obtain ⟨o', x, hx, hPx⟩ := w473788.v294081.w940428 hρ P
  have hxq : aeval x q = 0 := by
    refine w672966 (E := v864631) (Set.range ρ ∪ {X o' - 1}) x ?_ q fun y hy => ?_
    · rintro _ (⟨i, rfl⟩ | h)
      · exact hx.2.2 i
      · rw [Set.mem_singleton_iff.1 h, map_sub, aeval_X, hx.2.1, map_one, sub_self]
    · have hyo : y o' = 1 := by
        have := hy (X o' - 1) (.inr rfl)
        rwa [map_sub, aeval_X, map_one, sub_eq_zero] at this
      refine (w219096 q m hq).1 h0 y ⟨fun h => ?_, fun i => hy _ (.inl ⟨i, rfl⟩)⟩
      simp [h] at hyo
  obtain ⟨u, -, hu⟩ := hPx.w317189 (w473788.v294081.w627354 P)
  rw [hu, w465852 hq, hxq, mul_zero]

end w743285

open w827606 w743285 in
theorem w928801 : w743285 := by
  intro w290048 presentation w634787 w574981 w771921 K _ A r c s e hs w713276 w418967 ε hε
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := w398425 w290048 presentation c
  have hirr := w539528 w634787 hρ hΛ hf
  obtain ⟨w871030, _, _, o, ξ, w938824, w117854, hadj, hξ⟩ := w278811 (E := v864631) hρ hirr
  have w219096 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → v864631, v915932 ρ y → aeval y q = 0) :=
    fun q m hq => w537941 hρ hirr w938824 hξ hq
  have hgen := w994200 (ω := ω) hρ hΛ w938824 w117854 hadj w219096
  have w734129 := w288385 hρ hΛ hf
  have w677388 : aeval ξ s ≠ 0 := by
    obtain ⟨P, y, hy, hsy⟩ := w713276
    exact fun h => hsy ((w219096 s e hs).1 h y ((w734129 y).1 ⟨P, hy⟩))
  have w238149 : ω.v354052 ξ s := fun b _ hb => v254144 hρ (hξ b hb) hs fun g m hg hgs j => by
    obtain ⟨t, ht⟩ := w418967 g m hg (fun P y hy hsy => hgs y ((w734129 y).1 ⟨P, hy⟩) hsy) j
    exact ⟨t, fun y hy w931535 => by obtain ⟨P, hP⟩ := (w734129 y).2 hy; exact ht P y hP w931535⟩
  have w127619 := w574981 K r (Fin n) ρ hρ ω G span closed w871030 o ξ hgen hΛ Unit (fun _ => s) (fun _ => ⟨e, hs⟩)
    ⟨(), w677388⟩
  obtain ⟨q, m, A₀, B₀, hq, w401847, h⟩ := w771921 K r (Fin n) ρ hρ ω G span closed w871030 o ξ hgen s e hs w238149 w127619 ε hε
  obtain ⟨Z, w512847, w921384⟩ := (w634787 K A r c).1 q m hq
  refine ⟨Z, B₀, w512847, fun w336062 => w401847 ((w219096 q m hq).2 fun y hy => ?_), fun F _ w345919 P z hz => ?_⟩
  · obtain ⟨P, hP⟩ := (w734129 y).2 hy
    exact (w921384 P y hP).1 (w336062 ▸ Set.subset_univ _)
  letI : Algebra K F := (IntermediateField.inclusion w345919).toRingHom.toAlgebra
  haveI : IsScalarTower K F v864631 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F v864631 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F v864631 z (f (.ofMul P)) ((hf P _).2 hz) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨v576004 f H, ?_, fun b hb' => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [w901920, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · have hPb := hb _ ((w901920 f H b).1 hb')
      rw [← map_add, ← ofMul_mul] at hPb
      exact (w921384 _ _ ((hf _ _).1 (w473788.v294081.w627354 _))).2 (hPb ())
  · rw [w767303 hΛ, mul_zero, add_zero] at hz'
    exact .inr hz'

end w630365
