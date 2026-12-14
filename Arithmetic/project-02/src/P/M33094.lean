import P.M58238

noncomputable section

namespace w439130.w285463.v861911



theorem w307096 {X : AlgebraicGeometry.Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    {z : X} {a b : X.functionField} (ha : w784698 z a) (hb : w784698 z b) :
    w784698 z (a / b) := by
  refine ⟨div_ne_zero ha.1 hb.1, ?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact mul_mem ha.2.1 hb.2.2
  · rw [inv_div, div_eq_mul_inv]
    exact mul_mem hb.2.1 ha.2.2

theorem w839723 : w734175 := by
  intro hG hU Φ y
  obtain ⟨U, e, hyU, ⟨V, hle, g, w639430, w814983, δ, -, -, hδ⟩, hu⟩ := Φ.w667821 y
  have w681325 : w784698 y (e / Φ.c y) := hu y hyU
  have w924030 : Φ.c y ≠ 0 := fun h => w681325.1 (by rw [h, div_zero])
  have he : e ≠ 0 := fun h => w681325.1 (by rw [h, zero_div])
  have hO : IsOpen ((U : Set Φ.X) ∩ {z | w784698 z (e / Φ.c y)}) :=
    U.isOpen.inter ((hU Φ.X).1 (e / Φ.c y)).2.1
  have w598112 : y ∈ (U : Set Φ.X) ∩ {z | w784698 z (e / Φ.c y)} := ⟨hyU, w681325⟩
  have key : ∀ z ∈ (U : Set Φ.X) ∩ {z | w784698 z (e / Φ.c y)},
      w784698 z (Φ.c y / Φ.c z) := by
    rintro z ⟨w453528, hz⟩
    have w134867 : w784698 z (e / Φ.c z) := hu z w453528
    have hcz : Φ.c z ≠ 0 := fun h => w134867.1 (by rw [h, div_zero])
    have hq : Φ.c y / Φ.c z = e / Φ.c z / (e / Φ.c y) := by
      field_simp
    rw [hq]
    exact w307096 w134867 hz
  refine ⟨w924030, Filter.mem_of_superset (hO.mem_nhds w598112) key,
    fun z hz => key z (hz.mem_open hO w598112), ?_⟩
  intro f hf
  obtain ⟨-, -, hS⟩ := hG.sections' ℚ Φ.X (CategoryTheory.CategoryStruct.comp Φ.π Φ.b) U g
  obtain ⟨s, ⟨w648733, S, hsS⟩, hs0, w585401, ⟨w129223, A, hA⟩⟩ := (hS w639430).1 y hyU f hf
  have hA' : (Φ.X.presheaf.germ U _ g A : Φ.K) = s * f := hA
  have w052015 : (Φ.X.presheaf.germ U _ g S : Φ.K) = s := hsS
  have w934791 : (Φ.X.presheaf.germ U _ g (δ A) : Φ.K) ∈ w461946 y :=
    ((hU Φ.X).2.2 U g (δ A) y hyU).1
  have w351207 : (Φ.X.presheaf.germ U _ g (δ S) : Φ.K) ∈ w461946 y :=
    ((hU Φ.X).2.2 U g (δ S) y hyU).1
  have hDA := hδ A
  have w868476 := hδ S
  rw [hA'] at hDA
  rw [w052015] at w868476
  refine ⟨s⁻¹ * ((Φ.X.presheaf.germ U _ g (δ A) : Φ.K) -
    f * Φ.X.presheaf.germ U _ g (δ S)) * (e / Φ.c y),
    mul_mem (mul_mem w585401 (sub_mem w934791 (mul_mem hf w351207))) w681325.2.1, ?_⟩
  have hl := (KaehlerDifferential.D (Base Φ.π) Φ.K).leibniz s f
  rw [hDA, w868476] at hl
  unfold w919280.v494048
  rw [mul_assoc _ (e / Φ.c y), div_mul_cancel₀ _ w924030]
  calc KaehlerDifferential.D (Base Φ.π) Φ.K f
      = s⁻¹ • (s • KaehlerDifferential.D (Base Φ.π) Φ.K f) :=
        (inv_smul_smul₀ hs0 _).symm
    _ = s⁻¹ • ((Φ.X.presheaf.germ U _ g (δ A) : Φ.K) • e • Φ.θ -
          f • (Φ.X.presheaf.germ U _ g (δ S) : Φ.K) • e • Φ.θ) := by
        rw [hl, add_sub_cancel_right]
    _ = _ := by
        simp only [smul_smul, ← sub_smul]
        congr 1
        ring

end w439130.w285463.v861911
