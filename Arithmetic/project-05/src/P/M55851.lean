module

public import P.M89310
public import P.M81963
public import P.M72708
public import P.M60472
public import P.M43464

@[expose] public section

namespace w387988.w206840

open Polynomial w439130.V.w618655

private theorem w934870 {c a b m : ℤ} (h : w711968 c m) :
    w711968 (c * a * b) m := fun p hp w527694 w105227 =>
  h p hp w527694 fun hpc => w105227 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpc _) _)

private theorem w326739 {K : Type*} [Field K] {g : K[X]} (hg : g.Separable)
    (a : K) {b : K} (hb : b ≠ 0) : (g.comp (C a + C b * X)).Separable := by
  rw [Polynomial.Separable, derivative_comp]
  have h : IsCoprime (g.comp (C a + C b * X)) ((derivative g).comp (C a + C b * X)) :=
    IsCoprime.map hg (compRingHom (C a + C b * X))
  have hu : IsUnit (derivative (C a + C b * X)) := by simpa using hb
  exact ((isCoprime_mul_unit_left_left hu _ _).2 h.symm).symm

private theorem w393678 {G G' : ℕ → ℕ} (hG : Lift G G') (w907166 : w300285 G) :
    w792980 G' := by
  intro r hr f w596599 hfd hsq
  have w633919 : G r ≤ G' r := hG.le (i := 1) (by simp) (by norm_num)
  have w422802 : r < G' r := (hG.1.v269580 r).trans_le w633919
  have w029106 : f ≠ 0 := by
    rintro rfl
    rw [natDegree_zero] at hfd
    omega
  obtain ⟨c, s, g, hc, hs, hg, rfl⟩ := w514921.w089477 f w029106
  have hc0 : c ≠ 0 := hc.ne_zero
  have hu : (c : ℚ) * s ^ 2 ≠ 0 := mul_ne_zero (by exact_mod_cast hc0) (pow_ne_zero _ hs)
  have hgd : g.natDegree = r := by
    rwa [natDegree_C_mul hu, natDegree_map_eq_of_injective (RingHom.injective_int _)] at hfd
  have hgs : (g.map (Int.castRingHom ℚ)).Separable := w596599.of_mul_right
  have w255363 (n : ℕ) (hn : n < G' r) : IsSquare (c * g.eval (n : ℤ)) := by
    obtain ⟨y, hy⟩ := hsq n hn
    rw [← Rat.isSquare_intCast_iff]
    refine ⟨y / s, ?_⟩
    rw [eval_mul, eval_C, ← Int.cast_natCast, eval_intCast_map, eq_intCast] at hy
    push_cast
    field_simp
    linear_combination hy
  have w652731 : c ∣ (r.factorial : ℤ) :=
    w514921.w922276 r (G' r) c g hc hg hgd.le w422802 w255363
  refine w907166 r g c hg (by omega) hgd.le
    (w514921.w148352 g (by omega) hgs) hc0 w652731 fun i hi => ?_
  by_cases hgi : g.eval (i : ℤ) = 0
  · exact Or.inl hgi
  · exact Or.inr (w934870
      (w514921.w486766 c _ hgi (w255363 i (by omega))))

theorem w146463 : w628072 := by
  intro G G' hG w907166
  have hsq := w393678 hG w907166
  refine ⟨hsq, fun g hg w795580 a b hb w107972 => hsq 3 (by norm_num) _ (w326739 hg a hb)
    ?_ fun i hi => by simpa [eval_comp] using w107972 i hi⟩
  rw [natDegree_comp, w795580, mul_eq_left₀ (by norm_num)]
  compute_degree!

end w387988.w206840
