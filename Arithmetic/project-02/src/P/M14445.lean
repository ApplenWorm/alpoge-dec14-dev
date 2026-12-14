module

public import P.M26425

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry

attribute [-instance] w596018.v398430

private lemma w256898 {A : Type*} [CommRing A] [Algebra ℚ A]
    (f : Fin 2 → A) :
    MvPolynomial.aeval f
        (w356589.map (algebraMap (NumberField.RingOfIntegers ℚ) ℚ)) =
      f 0 * f 1 * (f 1 - f 0) := by
  simp [w356589]

private lemma w144300 :
    w673851 0 = w144015 * (w144015 - 1) := by
  refine (w256898 (A := w481650.K)
    (fun i => w793116 i / w793116 0)).trans ?_
  change (1 : w481650.K) / 1 * (w144015 / 1) * (w144015 / 1 - 1 / 1) = _
  ring

private lemma w657317 (w214820 : w396210)
    (y : w256029) (hy : y ∈ w380778.support)
    (s : w256029.presheaf.stalk y)
    (hs : algebraMap (w256029.presheaf.stalk y) w256029.functionField s =
      w097255) :
    (w256029.residue y).hom s * ((w256029.residue y).hom s - 1) = 0 := by
  have w003287 : y ∈ w702092 0 := (w484017 y).1.2 ⟨s, hs⟩
  obtain ⟨h, w477261, w732136⟩ := w214820 0
  have hh : h ∈ w380778.ideal (w337898 0) := by
    rw [w477261]
    exact Ideal.subset_span rfl
  have w579418 := (Scheme.IdealSheafData.mem_support_iff_of_mem
    (U := w337898 0) w003287).1 hy
  have w247376 : ¬ IsUnit (w256029.presheaf.germ (w702092 0) y w003287 h) :=
    fun hu => (Scheme.mem_zeroLocus_iff _ _ _).1 w579418 h hh
      ((Scheme.mem_basicOpen w256029 h y w003287).2 hu)
  have hg : w256029.presheaf.germ (w702092 0) y w003287 h = s * (s - 1) := by
    apply IsFractionRing.injective (w256029.presheaf.stalk y)
      w256029.functionField
    rw [w732136, w144300, map_mul, map_sub, map_one, hs]
    rfl
  rw [← map_one (w256029.residue y).hom, ← map_sub, ← map_mul, ← hg]
  exact (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 w247376)

theorem w093634 : w188915 := by
  intro w214820 F _ _ P s x hs hx hx0 hx1 hmem
  have hres : (w481650.X.residue P.pt).hom s *
      ((w481650.X.residue P.pt).hom s - 1) = 0 :=
    w657317 w214820 P.pt hmem s hs
  have w107972 := congrArg P.iso hres
  rw [map_mul, map_sub, map_one, hx, map_zero] at w107972
  rcases mul_eq_zero.1 w107972 with h0 | h1
  · exact hx0 h0
  · exact hx1 (sub_eq_zero.1 h1)

end w439130.V.w052580
