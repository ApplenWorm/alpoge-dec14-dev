module
public import P.M05418
public import P.M55056

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial TrivSqZeroExt w732178 w277221

namespace w424533
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : w424533 ρ)
  {L : Type} [Field L] [Algebra k L] {o : Fin (r + 1)} {e : Fin (r + 1) → k}
  {c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}


theorem w348601 (hρ : v178736 ρ) (w248070 : T.w565239 o e c)
    {x y : Fin (r + 1) → L} (hxy : w439130.w408040.v732650 ρ x y) {b b' : Fin (r + 1)} (hb : x b ≠ 0)
    (hb' : x b' ≠ 0) (hc : T.w449565 b) (hc' : T.w449565 b') (a : Fin (r + 1)) :
    ∑ l, aeval ((x b)⁻¹ • x) (c a b l) * ((y l * x b - x l * y b) / x b ^ 2) =
      ∑ l, aeval ((x b')⁻¹ • x) (c a b' l) * ((y l * x b' - x l * y b') / x b' ^ 2) := by
  obtain ⟨-, w469928⟩ := hxy
  let Z : Fin (r + 1) → DualNumber L := fun l => inl (x l) + inr (y l)
  have w512847 : ∀ i, aeval Z (ρ i) = 0 := fun i => by
    rw [w391095, (w469928 i).1, (w469928 i).2]
    simp
  let s : Fin (r + 1) → DualNumber L := fun j => inl (x j)⁻¹ + inr (-y j / x j ^ 2)
  have hs : ∀ j, x j ≠ 0 → s j * Z j = 1 := fun j hj => by
    ext
    · simp [s, Z, hj]
    · simp only [s, Z, snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, smul_eq_mul, op_smul_eq_mul,
        snd_one]
      field_simp
      ring
  have w862527 : ∀ j, x j ≠ 0 →
      s j • Z = fun l => inl (((x j)⁻¹ • x) l) + inr ((y l * x j - x l * y j) / x j ^ 2) := fun j hj => by
    funext l
    ext
    · simp [s, Z]
    · simp only [s, Z, Pi.smul_apply, smul_eq_mul, snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr,
        op_smul_eq_mul, snd_inl, snd_inr]
      field_simp
      ring
  have w691115 : ∀ j i, aeval (s j • Z) (ρ i) = 0 := fun j i => by
    obtain ⟨d, hd⟩ := hρ i
    rw [w465852 hd, w512847, mul_zero]
  obtain ⟨P, hP⟩ := T.w360555 (x := s b • Z) (hc) (by simpa using hs b hb) (w691115 b)
  have hw : (s b' * Z b) * (s b • Z) b' = 1 := by
    calc (s b' * Z b) * (s b • Z) b' = (s b * Z b) * (s b' * Z b') := by simp only [Pi.smul_apply, smul_eq_mul]; ring
      _ = 1 := by rw [hs b hb, hs b' hb', one_mul]
  have hP' : T.w588642 P b' (s b' • Z) := by
    have h := T.smul (hc') hP hw
    have w865760 : (s b' * Z b) • s b • Z = s b' • Z := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination (s b' * Z l) * hs b hb
    rwa [w865760] at h
  have hu : ∀ i, aeval ((x b)⁻¹ • x) (ρ i) = 0 := fun i => by
    obtain ⟨d, hd⟩ := hρ i
    rw [w465852 hd, (w469928 i).1, mul_zero]
  obtain ⟨Q, hQ⟩ := T.w360555 (x := (x b)⁻¹ • x) (hc) (by simp [hb]) hu
  have hQx : T.v753664 Q x := by simpa [smul_smul, hb] using w807959 T (w125448 T hQ) hb
  have hQ' := w816072.w273894 T hQx (hc') hb'
  have e1 := w248070 L b ((x b)⁻¹ • x) (fun l => (y l * x b - x l * y b) / x b ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← w862527 b hb]; exact hP) (T.w787525 _ hQ)
  have e2 := w248070 L b' ((x b')⁻¹ • x) (fun l => (y l * x b' - x l * y b') / x b' ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← w862527 b' hb']; exact hP') (T.w787525 _ hQ')
  simpa using congrArg TrivSqZeroExt.snd (congrFun (w481810 T e1 e2) a)


end w424533
end w387988.w430892
