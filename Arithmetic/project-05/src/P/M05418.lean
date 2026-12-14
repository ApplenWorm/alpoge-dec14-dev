module
public import P.M11592
public import P.M82058

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial TrivSqZeroExt w732178

namespace w277221
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : w424533 ρ)
  {L : Type} [Field L] [Algebra k L] {o : Fin (r + 1)} {e : Fin (r + 1) → k}
  {c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}

theorem w682091 (w248070 : T.w565239 o e c) {P : T.w300491 L} {b : Fin (r + 1)} {x : Fin (r + 1) → L}
    (hP : T.w588642 P b x) (D : Derivation k L L) :
    T.w588642 (T.map (w965472 D) P - T.map (inlAlgHom k L L) P) o
      fun a => inl (algebraMap k L (e a)) + inr (∑ l, aeval x (c a b l) * D (x l)) :=
  w248070 L b x (fun l => D (x l)) _ _ (T.w787525 _ hP) (T.w787525 _ hP)

theorem w325784 (h0 : T.w588642 (0 : T.w300491 k) o e) (ht : T.w764349 o e) (w248070 : T.w565239 o e c)
    {P Q : T.w300491 L} {b₁ b₂ b₃ : Fin (r + 1)} {x y z : Fin (r + 1) → L} (hx : T.w588642 P b₁ x) (hy : T.w588642 Q b₂ y)
    (hz : T.w588642 (P - Q) b₃ z) (a : Fin (r + 1)) (D : Derivation k L L) :
    ∑ l, aeval z (c a b₃ l) * D (z l) =
      ∑ l, aeval x (c a b₁ l) * D (x l) - ∑ l, aeval y (c a b₂ l) * D (y l) := by
  have h1 := w990043 T h0 ht (w682091 T w248070 hx D) (w682091 T w248070 hy D)
  have h2 := w682091 T w248070 hz D
  have h3 : T.map (w965472 D) (P - Q) - T.map (inlAlgHom k L L) (P - Q) =
      T.map (w965472 D) P - T.map (inlAlgHom k L L) P - (T.map (w965472 D) Q - T.map (inlAlgHom k L L) Q) := by
    rw [map_sub, map_sub]
    abel
  rw [h3] at h2
  simpa using congrArg TrivSqZeroExt.snd (congrFun (w481810 T h2 h1) a)

theorem w181630 (h0 : T.w588642 (0 : T.w300491 k) o e) (w248070 : T.w565239 o e c) {P : T.w300491 L}
    {b : Fin (r + 1)} {x : Fin (r + 1) → L} (hP : T.w588642 P b x) (D : Derivation k L L)
    (hD : ∀ a, ∑ l, aeval x (c a b l) * D (x l) = 0) (l : Fin (r + 1)) : D (x l) = 0 := by
  have h1 := w682091 T w248070 hP D
  have h2 : T.map (w965472 D) P - T.map (inlAlgHom k L L) P = 0 :=
    w666783 T h1 (w141892 T h0 (DualNumber L)) (by funext a; simp [hD, algebraMap_eq_inl'])
  rw [sub_eq_zero] at h2
  have h4 := T.w787525 (inlAlgHom k L L) hP
  rw [← h2] at h4
  have h3 := w481810 T (T.w787525 (w965472 D) hP) h4
  simpa [w198585] using congrArg TrivSqZeroExt.snd (congrFun h3 l)

theorem v569708 (hρ : v178736 ρ) (hT : ∀ j, T.w449565 j) (w248070 : T.w565239 o e c)
    {x y : Fin (r + 1) → L} (hxy : w439130.w408040.v732650 ρ x y) {b b' : Fin (r + 1)} (hb : x b ≠ 0)
    (hb' : x b' ≠ 0) (a : Fin (r + 1)) :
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
  obtain ⟨P, hP⟩ := T.w360555 (x := s b • Z) (hT b) (by simpa using hs b hb) (w691115 b)
  have hw : (s b' * Z b) * (s b • Z) b' = 1 := by
    calc (s b' * Z b) * (s b • Z) b' = (s b * Z b) * (s b' * Z b') := by simp only [Pi.smul_apply, smul_eq_mul]; ring
      _ = 1 := by rw [hs b hb, hs b' hb', one_mul]
  have hP' : T.w588642 P b' (s b' • Z) := by
    have h := T.smul (hT b') hP hw
    have w865760 : (s b' * Z b) • s b • Z = s b' • Z := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination (s b' * Z l) * hs b hb
    rwa [w865760] at h
  have hu : ∀ i, aeval ((x b)⁻¹ • x) (ρ i) = 0 := fun i => by
    obtain ⟨d, hd⟩ := hρ i
    rw [w465852 hd, (w469928 i).1, mul_zero]
  obtain ⟨Q, hQ⟩ := T.w360555 (x := (x b)⁻¹ • x) (hT b) (by simp [hb]) hu
  have hQx : T.v753664 Q x := by simpa [smul_smul, hb] using w807959 T (w125448 T hQ) hb
  have hQ' := w816072.w273894 T hQx (hT b') hb'
  have e1 := w248070 L b ((x b)⁻¹ • x) (fun l => (y l * x b - x l * y b) / x b ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← w862527 b hb]; exact hP) (T.w787525 _ hQ)
  have e2 := w248070 L b' ((x b')⁻¹ • x) (fun l => (y l * x b' - x l * y b') / x b' ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← w862527 b' hb']; exact hP') (T.w787525 _ hQ')
  simpa using congrArg TrivSqZeroExt.snd (congrFun (w481810 T e1 e2) a)

theorem w270494 {M : ℕ} {w246440 : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hc : ∀ l, (w246440 l).IsHomogeneous M) (w062432 : ∑ l, w246440 l * X l = 0) {x y : Fin (r + 1) → L} {b : Fin (r + 1)}
    (hb : x b ≠ 0) :
    ∑ l, aeval ((x b)⁻¹ • x) (w246440 l) * ((y l * x b - x l * y b) / x b ^ 2) = w398704 M w246440 ∅ b x y := by
  have h1 : ∑ l, aeval x (w246440 l) * x l = 0 := by simpa using congrArg (aeval x) w062432
  have h2 : ∀ l, aeval ((x b)⁻¹ • x) (w246440 l) * ((y l * x b - x l * y b) / x b ^ 2) =
      aeval x (w246440 l) * y l / x b ^ (M + 1) - y b / x b ^ (M + 2) * (aeval x (w246440 l) * x l) := fun l => by
    rw [w465852 (hc l), inv_pow]
    field_simp
    ring
  simp only [h2, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, mul_zero, sub_zero, ← Finset.sum_div, w398704]
  simp

end w277221
end w387988.w430892
