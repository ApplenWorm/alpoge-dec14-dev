module
public import P.M32287
public import P.M10757
public import P.M93060
public import P.M22073
public import P.M07097
public import P.M76341
public import P.M81303
public import P.M31527

@[expose] public section

noncomputable section
namespace w883580.Field
open w357961 w903466 w904492

namespace w507421
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}
  (Z : w507421 B ι R)

theorem w117539 {𝔟 : w657597 M} (h : 𝔟.w015542) {y : M.F} {n : ℕ} (hy : w327685 y n) (V : Finset (OnePoint (w637941 P)))
    (hV : OnePoint.infty ∉ V) (q : ℕ) {p : w637941 P × w637941 P} (hp : p ≠ 0) :
    𝔟.w625229 (w004295 OnePoint.infty) y n - 𝔟.v201174 + ∑ x ∈ V, Z.v121985 𝔟 x q ≤
      w530770 (w560912.v777704 ((Z.w692982 𝔟).v892529 p)) (Z.w420401 y) := by
  obtain ⟨hfd, -, -, -⟩ := Z.w516638 h
  set g : Matrix (Fin 2) (Fin 2) O := !![0, 1; -1, 0] with w799495
  have hg : g.det = 1 := by simp [w799495, Matrix.det_fin_two]
  have hgx : g.map ι = w004295 OnePoint.infty := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [w799495, w004295]
  have w295084 : toF g = w004295 (OnePoint.infty : OnePoint 𝔽) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [w799495, w004295, toF]
  set q' := max q (2 * n) with hq'
  have hG := Z.w766306 h hg hgx hy (q := q') (le_max_right _ _)
  rw [w295084] at hG
  classical
  have hB := Z.w319290 h (insert OnePoint.infty V) q'
  rw [Finset.sum_insert hV] at hB
  have hO : ∑ x ∈ V, Z.v121985 𝔟 x q ≤ ∑ x ∈ V, Z.v121985 𝔟 x q' :=
    Finset.sum_le_sum fun x _ => Z.v289214 h x (le_max_left _ _)
  have w401108 : (w004295 (OnePoint.infty : OnePoint (w637941 P))).det ≠ 0 := by
    rw [w554659]; exact one_ne_zero
  let D : v999155 R 1 :=
    { g := fun _ => w004295 OnePoint.infty
      det := fun _ => w401108
      w560302 := fun v w hvw => absurd (Subsingleton.elim v w) hvw
      z := fun _ => Z.w420401 y
      R := fun _ => n
      int := fun _ => Z.w584141 hy }
  have hD := D.w597048 hfd hp
  rw [w781495 D p hp] at hD
  have w795580 : D.w850399 (Z.w692982 𝔟) =
      (Z.w692982 𝔟).w625229 (w004295 OnePoint.infty) (Z.w420401 y) n - (Z.w692982 𝔟).v201174 := by
    simp [v999155.w850399, D]
  rw [w795580] at hD
  linarith

theorem w500242 (c : w569116 M) {y : M.F} {n : ℕ} (hy : w327685 y n) (V : Finset (OnePoint (w637941 P)))
    (hV : OnePoint.infty ∉ V) (q : ℕ) {p : w637941 P × w637941 P} (hp : p ≠ 0) :
    c.w625229 (w004295 OnePoint.infty) y n - c.v201174 + ∑ x ∈ V, Z.v166931 c x q ≤ w530770 (Z.w420401 y) (Z.w520393 c p) := by
  have hg : (w004295 (OnePoint.infty : OnePoint 𝔽)).det ≠ 0 := by rw [w554659]; exact one_ne_zero
  have hF : MeasureTheory.Integrable fun a =>
      (c.step a).w625229 (w004295 OnePoint.infty) y n - if a < 0 then y.v463997 else 0 :=
    w043232.w855786 c (fun 𝔟 => 𝔟.w625229 (w004295 OnePoint.infty) y n)
      (by rw [w043232.w968896 hg hy, w925553.w510089])
      (by rw [w043232.w968896 hg hy, w560912.w259590])
  have hD : MeasureTheory.Integrable fun a => (c.step a).v201174 := w912438.w089183 c
  have hO : ∀ x ∈ V, MeasureTheory.Integrable fun a => Z.v121985 (c.step a) x q :=
    fun x _ => Z.w899436 c x q
  obtain ⟨hG, hip⟩ := w043232.w447700 (Z.w520393 c p) (Z.w420401 y)
  have hm : (Z.w420401 y).v463997 = y.v463997 := (Z.w194888 y).1
  have w424931 : ∀ a, (Z.w520393 c p).step a = (Z.w692982 (c.step a)).v892529 p := fun a => by
    simp only [w520393, w569116.v892529, w023178.w120855, w369857]
  have w167635 : ∀ a, ((c.step a).w625229 (w004295 OnePoint.infty) y n - if a < 0 then y.v463997 else 0) -
      (c.step a).v201174 + ∑ x ∈ V, Z.v121985 (c.step a) x q ≤
      w530770 (w560912.v777704 ((Z.w520393 c p).step a)) (Z.w420401 y) - if a < 0 then (Z.w420401 y).v463997 else 0 := by
    intro a
    have h := Z.w117539 (c.deg a) hy V hV q hp
    rw [w424931 a, hm]
    split_ifs <;> linarith
  have hsum : ∫ a, ∑ x ∈ V, Z.v121985 (c.step a) x q = ∑ x ∈ V, Z.v166931 c x q :=
    MeasureTheory.integral_finsetSum _ hO
  rw [w044525]
  calc c.w625229 (w004295 OnePoint.infty) y n - c.v201174 + ∑ x ∈ V, Z.v166931 c x q
      = ∫ a, (((c.step a).w625229 (w004295 OnePoint.infty) y n - if a < 0 then y.v463997 else 0) -
          (c.step a).v201174 + ∑ x ∈ V, Z.v121985 (c.step a) x q) := by
        have e1 := MeasureTheory.integral_add (hF.sub hD) (MeasureTheory.integrable_finsetSum V hO)
        have e2 := MeasureTheory.integral_sub hF hD
        simp only [Pi.sub_apply] at e1
        have w694113 : c.w625229 (w004295 OnePoint.infty) y n =
            ∫ a, ((c.step a).w625229 (w004295 OnePoint.infty) y n - if a < 0 then y.v463997 else 0) := rfl
        have w033666 : c.v201174 = ∫ a, (c.step a).v201174 := rfl
        rw [e1, e2, hsum, w694113, w033666]
    _ ≤ ∫ a, (w530770 (w560912.v777704 ((Z.w520393 c p).step a)) (Z.w420401 y) - if a < 0 then (Z.w420401 y).v463997 else 0) :=
        MeasureTheory.integral_mono ((hF.sub hD).add (MeasureTheory.integrable_finsetSum V hO)) hG w167635
    _ = w530770 (Z.w520393 c p) (Z.w420401 y) := hip.symm

end w507421

end w883580.Field
