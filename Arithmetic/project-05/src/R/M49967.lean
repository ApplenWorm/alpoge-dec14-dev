import Mathlib
import R.M92452
import R.M66304
import R.M97060
import R.M29553
import R.M66133
import R.M17658
import R.M88987
import R.M19847
import R.M99152
import R.M95436
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

noncomputable def w389887.w152738 {X : Scheme.{u}} (d : w389887 X)
    (I : X.IdealSheafData) (m : ℕ) : ∀ i : ℕ, (d.obj i).IdealSheafData
  | 0 => I.comap d.isoZero.hom
  | (i + 1) =>
      v224228 ((d.w152738 I m i).comap (d.map i))
        (w642662 (d.map i) (d.center i)) m

@[simp]
theorem w389887.w987355 {X : Scheme.{u}} (d : w389887 X)
    (I : X.IdealSheafData) (m : ℕ) :
    d.w152738 I m 0 = I.comap d.isoZero.hom := rfl

@[simp]
theorem w389887.w865336 {X : Scheme.{u}} (d : w389887 X)
    (I : X.IdealSheafData) (m : ℕ) (i : ℕ) :
    d.w152738 I m (i + 1) =
      v224228 ((d.w152738 I m i).comap (d.map i))
        (w642662 (d.map i) (d.center i)) m := rfl

theorem w389887.w212573 {X : Scheme.{u}} (d : w389887 X)
    (I : X.IdealSheafData) (m : ℕ) (i : ℕ)
    (h : ∃ B : (d.obj (i + 1)).IdealSheafData,
      w642662 (d.map i) (d.center i) ^ m * B =
        (d.w152738 I m i).comap (d.map i)) :
    w642662 (d.map i) (d.center i) ^ m * d.w152738 I m (i + 1) =
      (d.w152738 I m i).comap (d.map i) := by
  rw [d.w865336 I m i]
  exact w925659 _ _ m h

noncomputable def w389887.w512112 {X : Scheme.{u}} (d : w389887 X)
    (E : List X.IdealSheafData) : ∀ i : ℕ, List (d.obj i).IdealSheafData
  | 0 => E.map (fun D => D.comap d.isoZero.hom)
  | (i + 1) =>
      (d.w512112 E i).map (w138317 (d.map i) (d.center i)) ++
        [w642662 (d.map i) (d.center i)]

@[simp]
theorem w389887.w388749 {X : Scheme.{u}} (d : w389887 X)
    (E : List X.IdealSheafData) :
    d.w512112 E 0 = E.map (fun D => D.comap d.isoZero.hom) := rfl

@[simp]
theorem w389887.w107889 {X : Scheme.{u}} (d : w389887 X)
    (E : List X.IdealSheafData) (i : ℕ) :
    d.w512112 E (i + 1) =
      (d.w512112 E i).map (w138317 (d.map i) (d.center i)) ++
        [w642662 (d.map i) (d.center i)] := rfl

theorem w389887.w190400 {X : Scheme.{u}} (d : w389887 X)
    (E : List X.IdealSheafData) (i : ℕ) :
    (d.w512112 E i).length = E.length + i := by
  induction i with
  | zero =>
      rw [d.w388749 E, List.length_map]
      omega
  | succ j ih =>
      rw [d.w107889 E j, List.length_append, List.length_map, ih,
        List.length_cons, List.length_nil]
      omega

structure w389887.w817765 {k : Type u} [Field k] {X : Scheme.{u}} (d : w389887 X)
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) : Prop where
  w133838 : ∀ i < d.length, ∃ B : (d.obj (i + 1)).IdealSheafData,
    w642662 (d.map i) (d.center i) ^ m * B =
      (d.w152738 I m i).comap (d.map i)
  w425098 : ∀ i < d.length,
    ((d.center i).support : Set ↥(d.obj i)) ⊆ w185976 (d.w152738 I m i) m
  w402044 : ∀ i < d.length,
    AlgebraicGeometry.Smooth ((d.center i).subschemeι ≫ d.proj i ≫ p)
  w164846 : ∀ i < d.length,
    w537593 (d.proj i ≫ p) (d.center i) (d.w512112 E i)

noncomputable def w389887.w796055 {k : Type u} [Field k] {X : Scheme.{u}}
    (d : w389887 X) (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (h : d.w817765 p I m E) : w519411 p I m E where
  tow389887 := d
  proj := d.proj
  proj_zero := d.v161519
  w375097 := d.w375097
  ideal := d.w152738 I m
  boundary := d.w512112 E
  w263128 := rfl
  boundary_zero := rfl
  w425098 := h.w425098
  w402044 := h.w402044
  w164846 := h.w164846
  w723795 := fun i hi => d.w212573 I m i (h.w133838 i hi)
  w014886 := fun i _ => d.w107889 E i

section w202414

variable {k : Type u} [Field k] {X : Scheme.{u}} (d : w389887 X)
  (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
  (E : List X.IdealSheafData) (h : d.w817765 p I m E)

@[simp]
theorem w389887.w769423 :
    (d.w796055 p I m E h).tow389887 = d := rfl

@[simp]
theorem w389887.w814837 :
    (d.w796055 p I m E h).length = d.length := rfl

theorem w389887.w192352 (i : ℕ) :
    (d.w796055 p I m E h).obj i = d.obj i := rfl

@[simp]
theorem w389887.w802168 (i : ℕ) :
    (d.w796055 p I m E h).center i = d.center i := rfl

@[simp]
theorem w389887.w546195 (i : ℕ) :
    (d.w796055 p I m E h).map i = d.map i := rfl

@[simp]
theorem w389887.w304725 (i : ℕ) :
    (d.w796055 p I m E h).proj i = d.proj i := rfl

@[simp]
theorem w389887.w856011 (i : ℕ) :
    (d.w796055 p I m E h).ideal i = d.w152738 I m i := rfl

@[simp]
theorem w389887.w660008 (i : ℕ) :
    (d.w796055 p I m E h).boundary i = d.w512112 E i := rfl

@[simp]
theorem w389887.w053695 :
    (d.w796055 p I m E h).w134221.tow129261 = d.v751272 :=
  w519411.w083339 _

end w202414

private theorem w296765 {R : Type u} [CommRing R] {f : R}
    (hf : f ∈ nonZeroDivisors R) {I J : Ideal R}
    (h : Ideal.span ({f} : Set R) * I = Ideal.span ({f} : Set R) * J) : I ≤ J := by
  intro a ha
  have h1 : f * a ∈ Ideal.span ({f} : Set R) * J := by
    rw [← h]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self f) ha
  obtain ⟨z, hz, hfz⟩ := Ideal.mem_span_singleton_mul.mp h1
  have hza : a = z := ((mul_cancel_left_mem_nonZeroDivisors hf).mp hfz).symm
  rw [hza]
  exact hz

private theorem w219824 {R : Type u} [CommRing R] {f : R}
    (hf : f ∈ nonZeroDivisors R) {I J : Ideal R}
    (h : Ideal.span ({f} : Set R) * I = Ideal.span ({f} : Set R) * J) : I = J :=
  le_antisymm (w296765 hf h) (w296765 hf h.symm)

private theorem w976675 {Y : Scheme.{u}} {F A B : Y.IdealSheafData}
    (hF : w700544 F) (h : F * A = F * B) (x : ↥Y) :
    w787969 A x = w787969 B x := by
  obtain ⟨U, f, hxU, hf, w963781⟩ := hF x
  let _ : Algebra ↑(Y.presheaf.obj (Opposite.op (U : Y.Opens))) ↑(Y.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨x, hxU⟩ : ↥(U : Y.Opens))
  have : IsLocalization
      (IsAffineOpen.primeIdealOf U.2 (⟨x, hxU⟩ : ↥(U : Y.Opens))).asIdeal.primeCompl
      ↑(Y.presheaf.stalk x) :=
    IsAffineOpen.isLocalization_stalk U.2 (⟨x, hxU⟩ : ↥(U : Y.Opens))
  have hnzd : (CommRingCat.Hom.hom (Y.presheaf.germ (U : Y.Opens) x hxU)) f ∈
      nonZeroDivisors ↑(Y.presheaf.stalk x) :=
    IsLocalization.map_nonZeroDivisors_le
      (IsAffineOpen.primeIdealOf U.2 (⟨x, hxU⟩ : ↥(U : Y.Opens))).asIdeal.primeCompl
      ↑(Y.presheaf.stalk x) ⟨f, hf, rfl⟩
  have w644548 : w787969 F x =
      Ideal.span ({(CommRingCat.Hom.hom (Y.presheaf.germ (U : Y.Opens) x hxU)) f} :
        Set ↑(Y.presheaf.stalk x)) := by
    rw [w259104 F x U hxU, w963781, Ideal.map_span, Set.image_singleton]
  have hmul : w787969 F x * w787969 A x = w787969 F x * w787969 B x := by
    rw [← w826513, ← w826513, h]
  rw [w644548] at hmul
  exact w219824 hnzd hmul

private theorem w618083 {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (h : ∀ x : ↥Y, w787969 A x = w787969 B x) : A = B := by
  apply Scheme.IdealSheafData.ext
  funext V
  apply Ideal.eq_of_localization_maximal
  intro P hP
  have : P.IsPrime := hP.isPrime
  have hx : IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _) ∈ (V : Y.Opens) := by
    have hr : IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _) ∈
        Set.range (IsAffineOpen.fromSpec V.2) := Set.mem_range_self _
    rw [IsAffineOpen.range_fromSpec V.2] at hr
    exact hr
  let _ : Algebra ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))
      ↑(Y.presheaf.stalk (IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _))) :=
    TopCat.Presheaf.algebra_section_stalk Y.presheaf
      (⟨IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _), hx⟩ : ↥(V : Y.Opens))
  have : IsLocalization P.primeCompl
      ↑(Y.presheaf.stalk (IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _))) :=
    IsAffineOpen.isLocalization_stalk' V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _) hx
  have key := h (IsAffineOpen.fromSpec V.2 (⟨P, hP.isPrime⟩ : PrimeSpectrum _))
  rw [w259104 A _ V hx, w259104 B _ V hx] at key
  exact IsLocalization.w140646 P.primeCompl key

theorem w861720 {X' X : Scheme.{u}} {f : X' ⟶ X}
    {Z : X.IdealSheafData} (h : w718279 f Z) :
    w700544 (w642662 f Z) := by
  rw [w319826]
  exact w718279.w925933 h

theorem w229586 {Y : Scheme.{u}} {F : Y.IdealSheafData}
    (hF : w700544 F) (m : ℕ) : w700544 (F ^ m) := by
  intro x
  obtain ⟨U, f, hxU, hf, w963781⟩ := hF x
  refine ⟨U, f ^ m, hxU, pow_mem hf m, ?_⟩
  rw [Scheme.IdealSheafData.ideal_pow]
  show F.ideal U ^ m = _
  rw [w963781, Ideal.span_singleton_pow]

theorem w184119 {Y : Scheme.{u}} {F A B : Y.IdealSheafData}
    (hF : w700544 F) (h : F * A = F * B) : A = B :=
  w618083 (w976675 hF h)

theorem w919331 {Y : Scheme.{u}} {F A B : Y.IdealSheafData}
    (hF : w700544 F) (m : ℕ) (h : F ^ m * A = F ^ m * B) : A = B :=
  w184119 (w229586 hF m) h

theorem w389887.w207905 {X : Scheme.{u}} (d : w389887 X)
    {i : ℕ} (hi : i < d.length) (m : ℕ) (A B : (d.obj (i + 1)).IdealSheafData)
    (h : w642662 (d.map i) (d.center i) ^ m * A =
      w642662 (d.map i) (d.center i) ^ m * B) : A = B :=
  w919331
    (w861720 (d.w422292 i hi)) m h

theorem w357891 {Y : Scheme.{u}} (F M N : Y.IdealSheafData) (m s e : ℕ)
    (w049095 : m ≤ e + s) (h : F ^ e * M = N) :
    ∃ C : Y.IdealSheafData, F ^ m * C = N * F ^ s := by
  refine ⟨M * F ^ (e + s - m), ?_⟩
  have w354342 : m + (e + s - m) = e + s := by omega
  rw [← mul_assoc, mul_comm (F ^ m) M, mul_assoc, ← pow_add, w354342, pow_add, ← mul_assoc,
    mul_comm M (F ^ e), h]

theorem w141347 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z Mon : X.IdealSheafData) (M : X'.IdealSheafData) (m s e : ℕ) (w049095 : m ≤ e + s)
    (h : w642662 π Z ^ e * M = Mon.comap π) :
    ∃ C : X'.IdealSheafData,
      w642662 π Z ^ m * C = Mon.comap π * w642662 π Z ^ s :=
  w357891 (w642662 π Z) M (Mon.comap π) m s e w049095 h

theorem w197603 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z Mon A B : X.IdealSheafData) (m s : ℕ) (A' B' C : X'.IdealSheafData)
    (hF : w700544 (w642662 π Z))
    (hB : B = Mon * A)
    (hB' : w642662 π Z ^ m * B' = B.comap π)
    (hA' : w642662 π Z ^ s * A' = A.comap π)
    (hC : w642662 π Z ^ m * C = Mon.comap π * w642662 π Z ^ s) :
    B' = C * A' := by
  refine w919331 hF m ?_
  rw [hB', hB, Scheme.IdealSheafData.w918994, ← mul_assoc, hC, mul_assoc, hA']

namespace w519411

theorem w046400 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : w519411 p I m E) (i : ℕ) :
    s.proj i = s.tow389887.proj i := by
  induction i with
  | zero => rw [s.proj_zero, s.tow389887.v161519]
  | succ j ih => rw [s.w375097 j, s.tow389887.w375097 j, ih]

theorem w496238 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : w519411 p I m E)
    (huniq : ∀ i < s.length, ∀ A B : (s.obj (i + 1)).IdealSheafData,
      w642662 (s.map i) (s.center i) ^ m * A = (s.ideal i).comap (s.map i) →
      w642662 (s.map i) (s.center i) ^ m * B = (s.ideal i).comap (s.map i) →
      A = B)
    (i : ℕ) (hi : i ≤ s.length) :
    s.tow389887.w152738 I m i = s.ideal i ∧
      s.tow389887.w512112 E i = s.boundary i := by
  revert hi
  induction i with
  | zero =>
      intro _
      refine ⟨?_, ?_⟩
      · rw [w389887.w987355]
        exact s.w263128.symm
      · rw [w389887.w388749]
        exact s.boundary_zero.symm
  | succ j ih =>
      intro hi
      have hj : j < s.length := hi
      obtain ⟨ih1, ih2⟩ := ih (le_of_lt hj)
      refine ⟨?_, ?_⟩
      · rw [w389887.w865336, ih1]
        have hex : ∃ B : (s.obj (j + 1)).IdealSheafData,
            w642662 (s.map j) (s.center j) ^ m * B =
              (s.ideal j).comap (s.map j) :=
          ⟨s.ideal (j + 1), s.w723795 j hj⟩
        exact huniq j hj _ _ (w925659 _ _ m hex) (s.w723795 j hj)
      · rw [w389887.w107889, ih2]
        exact (s.w014886 j hj).symm

theorem w753156 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : w519411 p I m E)
    (i : ℕ) (hi : i ≤ s.length) :
    s.tow389887.w152738 I m i = s.ideal i ∧
      s.tow389887.w512112 E i = s.boundary i :=
  s.w496238
    (fun _j hj A B hA hB =>
      s.tow389887.w207905 hj m A B (hA.trans hB.symm))
    i hi

theorem w512469 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : w519411 p I m E)
    (i : ℕ) (hi : i ≤ s.length) :
    s.tow389887.w152738 I m i = s.ideal i :=
  (s.w753156 i hi).1

theorem w660809 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : w519411 p I m E)
    (i : ℕ) (hi : i ≤ s.length) :
    s.tow389887.w512112 E i = s.boundary i :=
  (s.w753156 i hi).2

theorem w832926 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : w519411 p I m E) :
    s.tow389887.w817765 p I m E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨s.ideal (i + 1), ?_⟩
    rw [s.w512469 i (le_of_lt hi)]
    exact s.w723795 i hi
  · intro i hi
    rw [s.w512469 i (le_of_lt hi)]
    exact s.w425098 i hi
  · intro i hi
    have h := s.w402044 i hi
    rw [s.w046400 i] at h
    exact h
  · intro i hi
    have h := s.w164846 i hi
    rw [s.w046400 i] at h
    rw [s.w660809 i (le_of_lt hi)]
    exact h

theorem w052008 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : w570236 p I m E)
    (i : ℕ) (hi : i ≤ s.tow129261.length) :
    (w519411.w673309 s).tow389887.w152738 I m i = s.ideal i :=
  (w519411.w673309 s).w512469 i hi

theorem w728476 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : w570236 p I m E)
    (i : ℕ) (hi : i ≤ s.tow129261.length) :
    (w519411.w673309 s).tow389887.w512112 E i = s.boundary i :=
  (w519411.w673309 s).w660809 i hi

theorem w780558 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : w570236 p I m E) :
    (w519411.w673309 s).tow389887.w817765 p I m E :=
  (w519411.w673309 s).w832926

end w519411

end w947660
