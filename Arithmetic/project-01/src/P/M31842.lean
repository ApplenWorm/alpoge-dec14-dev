import P.M00625
import P.M61778
import P.M36367
import P.M83044
import P.M85027
import P.M01825

namespace w595962

open w242173.K Matrix w807688

theorem w838412.w012522.w563291 {K : w870640} {g k m : ℕ} {c : w838412 g k m} {A B : w589644 K}
    (h : c.w012522 A) (h' : c.w012522 B) : w926949 A B :=
  have ⟨a, a₀, ha⟩ := h
  have ⟨b, b₀, hb⟩ := h'
  w297701 a b (fun y => (ha y).trans (hb y).symm) a₀ b₀

theorem w247456 : w710810 := by
  rintro K _ n n' g k m m' q d ζ c c' A B v v' w253013 w746456 a b ⟨S, link⟩
  obtain ⟨e, -, -, he, -⟩ := w253013.table
  obtain ⟨A₀, F, Y, a₀, s, t⟩ := v.w195284 w253013 he
  obtain ⟨B₀, F', Y', b₀, s', t'⟩ := v'.w195284 w746456 he
  obtain ⟨U, u, u'⟩ := (link.w465498 v w253013.dvd t t').w867373 (by
    convert link.symm.w465498 v' w253013.dvd t' t using 1
    ext ⟨P, Q⟩
    exact ⟨fun ⟨p, hp, r⟩ => ⟨p.swap, hp, congrArg Prod.swap r⟩, fun ⟨p, hp, r⟩ => ⟨p.swap, hp, congrArg Prod.swap r⟩⟩)
  exact ((b₀.w206666 (s.w563291 s' u u')).w206666 (a.w563291 a₀)).w563291 b

theorem w350811.w572609 {β : ℕ → ℕ} {H : ℕ → ℕ → ℕ} (h : w350811 β H) :
    w073910 β fun n q => 4 ^ H n (q * q) := by
  intro K _ n r r' g k m m' q R ζ c c' A B deg w739387 hg good v v' w253013 w746456 a b iso
  obtain ⟨e, -, -, he, -⟩ := w253013.table
  obtain ⟨A₀, F, Y, a₀, s, t⟩ := v.w195284 w253013 he
  obtain ⟨B₀, F', Y', b₀, s', t'⟩ := v'.w195284 w746456 he
  obtain ⟨χ, hχ⟩ := w993061 K
  obtain ⟨N, hN, map⟩ := s.1
  obtain ⟨N', hN', map'⟩ := s'.1
  obtain ⟨T, E, form, hE⟩ := F.w789526 Y.cover hN map
  obtain ⟨T', E', w628307, w745764⟩ := F'.w789526 Y'.cover hN' map'
  obtain ⟨_, ⟨x, rfl⟩, linear, conjugate, small, w582571⟩ := h n (q * q) K A₀ e g F (deg.trans (min_le_left _ _)) hg
    ⟨deg.trans (min_le_right _ _), w739387⟩ (fun w D lt => (a₀.w563291 a).w916235 (good.2 w D lt)) B₀ F' χ E E' hχ hE w745764
    (s.w374067 map form hχ) (s'.w374067 map' w628307 hχ)
    (((b.w206666 iso).w206666 (a₀.w563291 a)).w563291 b₀)
  have mul (S : Type) [CommRing S] (y z : Matrix (v589840 g) (v589840 g) ℤ) :
      (y * z).map ((↑) : ℤ → S) = y.map (↑) * z.map (↑) := Matrix.map_mul (f := Int.castRingHom S)
  have one (S : Type) [CommRing S] (y : (Matrix (v589840 g) (v589840 g) ℤ)ˣ) :
      y.1.map ((↑) : ℤ → S) * y⁻¹.1.map (↑) = 1 := by
    rw [← mul, Units.mul_inv, Matrix.map_one _ Int.cast_zero Int.cast_one]
  have swap {S : Type} [CommRing S] {y z : Matrix (v589840 g) (v589840 g) S} (p : x.1.map (↑) * y = z * x.1.map (↑)) :
      x⁻¹.1.map (↑) * z = y * x⁻¹.1.map (↑) := by
    rw [← Matrix.mul_one (_ * z), ← one S x, ← Matrix.mul_assoc, Matrix.mul_assoc _ z, ← p, ← Matrix.mul_assoc,
      show _ * x.1.map _ = 1 from one S x⁻¹, Matrix.one_mul]
  let U := T.symm ≪≫ₗ toLin'OfInv (one ℝ x⁻¹) (one ℝ x) ≪≫ₗ T'
  have hU (y) : U.toLinearMap (T y) = T' (x.1.map (↑) *ᵥ y) :=
    congrArg (fun z => T' (x.1.map (↑) *ᵥ z)) (T.symm_apply_apply y)
  have hU' (y) : U.symm.toLinearMap (T' y) = T (x⁻¹.1.map (↑) *ᵥ y) :=
    congrArg (fun z => T (x⁻¹.1.map (↑) *ᵥ z)) (T'.symm_apply_apply y)
  have u := s.w126995 s' hN hN' map map' form w628307 linear conjugate hU
  have u' := s'.w126995 s hN' hN map' map w628307 form (swap linear) (fun γ => (swap (conjugate γ).symm).symm) hU'
  refine w838412.w085877 v v' (((dvd_mul_right q q).mul_right _).trans w253013.dvd) t t' u u'
    (u.w134859 hN map form w628307 hE w745764.alternating hU small)
    (u'.w134859 hN' map' w628307 form w745764 hE.alternating hU' ?_)
  convert w582571.conjTranspose_mul_mul_same (x⁻¹.1.map (↑)) using 1
  rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← transpose_mul, ← swap linear, transpose_mul,
    ← transpose_map, Matrix.mul_assoc F'.complexᵀ, Matrix.mul_assoc F'.complexᵀ, ← mul, ← mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul,
    Matrix.mul_assoc _ x.1, Units.mul_inv, transpose_one, Matrix.one_mul, Matrix.mul_one]

end w595962
