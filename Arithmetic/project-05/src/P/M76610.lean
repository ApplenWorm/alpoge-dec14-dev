import P.M46707
import P.M90605
import P.M56503
import P.M35996

namespace w630365

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial w387988.w430892
  w439130.V.w618655

namespace w514148

theorem v022012 {G G' : ℕ → ℕ} (w513829 : v383889 1 G G') (g : ℕ) : G (G g) ≤ G' g :=
  w513829.lift.le (i := 2) le_rfl (by norm_num)

theorem w014367 {G G' : ℕ → ℕ} (w513829 : v383889 1 G G') {g d e : ℕ} {h Z L : ℝ} (hh : 0 ≤ h) (hL : 1 ≤ L)
    (hz : ((e : ℝ) - 1 / ((G g : ℕ) + 1 : ℝ)) * h ≤ Z + (w300917 G (G g) d : ℝ) * L) :
    ((e : ℝ) - 1 / (g + 1 : ℝ)) * h ≤ Z + (G' (g + d) : ℝ) * L := by
  have hG := w513829.1
  have w839725 : (g : ℝ) ≤ (G g : ℕ) := by exact_mod_cast (hG.v269580 g).le
  have hε : 1 / ((G g : ℕ) + 1 : ℝ) ≤ 1 / (g + 1 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hc : w300917 G (G g) d ≤ G' (g + d) := by
    have h1 : G g ≤ G^[1] (g + d) := hG.1 (by omega)
    have h2 : d ≤ G^[1] (g + d) := (hG.w016201 1 (g + d)).trans' (by omega)
    have h3 : G (G g + d) ≤ G^[3] (g + d) := hG.v073861 (hG.v707039 h1 h2)
    exact w513829.lift.le h3 (by norm_num)
  have hc' : (w300917 G (G g) d : ℝ) ≤ G' (g + d) := by exact_mod_cast hc
  calc ((e : ℝ) - 1 / (g + 1 : ℝ)) * h ≤ ((e : ℝ) - 1 / ((G g : ℕ) + 1 : ℝ)) * h :=
        mul_le_mul_of_nonneg_right (by linarith) hh
    _ ≤ Z + (w300917 G (G g) d : ℝ) * L := hz
    _ ≤ Z + (G' (g + d) : ℝ) * L := by gcongr

theorem w456594 (F : Type) [Field F] [NumberField F] : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  linarith

end w514148

open w827606 w743285 w514148 w838756 in
theorem w921646 : w514148 := by
  intro w290048 presentation w634787 w574981 w635701 G G' w513829 resize w771921 g K _ θ A r c hc s e hs hsS w713276 w418967
  obtain ⟨n, ρ, ω, G₁, f, _, _, _, _, _, hρ, span, closed, hΛ, w270241, _, _, hf⟩ :=
    v028541 w290048 presentation w634787 resize hc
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
  have w127619 := w574981 K r (Fin n) ρ hρ ω G₁ span closed w871030 o ξ hgen hΛ Unit (fun _ => s) (fun _ => ⟨e, hs⟩)
    ⟨(), w677388⟩
  have w513845 := w635701 K r (Fin n) ρ hρ ω G₁ span closed w871030 o ξ hgen hΛ
  obtain ⟨q, m, w569101, hq, w401847, h⟩ := w771921 (G g) K θ r (Fin n) ρ hρ ω G₁ span closed w270241 w871030 o ξ hgen w513845 s e hs
    (w587752 (w513829.1.v269580 g).le hsS) w238149 w127619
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
