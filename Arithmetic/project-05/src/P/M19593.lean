import P.M76610
import P.M90573

namespace w630365

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial w387988.w430892
  w439130.V.w618655

open w827606 w743285 w493976 w514148 w838756 in
theorem w904950 : w487500 := by
  intro w290048 cut presentation w634787 w574981 w635701 G G' w513829 resize w771921 g K _ θ A r c hc n' σ e hn' hσ w413779
    W hW w455493 w292249
  obtain ⟨n, ρ, ω, G₁, f, _, _, _, _, _, hρ, span, closed, hΛ, w270241, _, _, hf⟩ :=
    v028541 w290048 presentation w634787 resize hc
  have hirr := w539528 w634787 hρ hΛ hf
  obtain ⟨w871030, _, _, o, ξ, w938824, w117854, hadj, hξ⟩ := w278811 (E := v864631) hρ hirr
  have w219096 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → v864631, v915932 ρ y → aeval y q = 0) :=
    fun q m hq => w537941 hρ hirr w938824 hξ hq
  have hgen := w994200 (ω := ω) hρ hΛ w938824 w117854 hadj w219096
  have w734129 := w288385 hρ hΛ hf
  have w845741 : v178736 σ := fun i => ⟨e, hσ i⟩
  have w786965 : ∃ i, aeval ξ (σ i) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have w527015 : Set.univ ⊆ W := (w634787 K A r c).2 _ W isClosed_univ hW fun P _ => by
      obtain ⟨y, hy⟩ := w887413 hf P
      exact w455493 P y hy fun i => (w219096 (σ i) e (hσ i)).1 (hno i) y ((w734129 y).1 ⟨P, hy⟩)
    obtain ⟨Y', -, -, hY', -⟩ := w292249 Set.univ w527015 isClosed_univ (v874040 A)
    exact hY'.2 (Set.subset_univ _)
  have w127619 := w574981 K r (Fin n) ρ hρ ω G₁ span closed w871030 o ξ hgen hΛ (Fin n') σ w845741 w786965
  have w779375 : ω.w289368 w871030 σ := fun L _ _ b x hx w689345 =>
    w083411 (E := v864631) hρ hirr w117854 hξ w219096 σ w845741
      (fun S hS w691372 w693242 => w741669 cut w634787 hρ hΛ hf σ hW w455493 w292249 S hS w691372 w693242) L b x hx.2.1 hx.2.2 w689345
  have w513845 := w635701 K r (Fin n) ρ hρ ω G₁ span closed w871030 o ξ hgen hΛ
  have hcard : Fintype.card (Fin n') ≤ G g := by
    rw [Fintype.card_fin]
    exact hn'.trans (w513829.1.v269580 g).le
  obtain ⟨q, m, w569101, hq, w401847, h⟩ := w771921 (G g) K θ r (Fin n) ρ hρ ω G₁ span closed w270241 w871030 o ξ hgen w513845 (Fin n')
    σ e hσ hcard (fun i => w587752 (w513829.1.v269580 g).le (w413779 i)) w779375 w127619
  refine ⟨q, m, w587752 (v022012 w513829 g) w569101, hq, ?_, fun F _ w345919 P z hz => ?_⟩
  · by_contra hno
    push_neg at hno
    exact w401847 ((w219096 q m hq).2 fun y hy => by obtain ⟨P, hP⟩ := (w734129 y).2 hy; exact hno P y hP)
  letI : Algebra K F := (IntermediateField.inclusion w345919).toRingHom.toAlgebra
  haveI : IsScalarTower K F v864631 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F v864631 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F v864631 z (f (.ofMul P)) ((hf P _).2 hz) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨v576004 f H, ?_, fun b hb' y hy => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [w901920, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · have hPb := hb _ ((w901920 f H b).1 hb')
      rw [← map_add, ← ofMul_mul] at hPb
      exact (w321208 ((hf _ _).2 hy) hq).1 (hPb ())
  · rw [w767303 hΛ, mul_zero, add_zero] at hz'
    exact .inr (w014367 w513829 (logHeight_nonneg z) (w456594 F) hz')

end w630365
