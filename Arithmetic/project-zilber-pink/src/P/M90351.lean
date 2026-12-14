module

public import P.M62968
public import P.M71116
import P.M22993

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701
variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ) {ι : Type}

private theorem w214202 (hp : p ≠ 2) (n : ℕ) : ∃ h : ℤ, 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n] := by
  obtain ⟨k, hk⟩ := ((Fact.out : p.Prime).odd_of_ne_two hp).pow (n := n)
  refine ⟨k + 1, Int.modEq_iff_dvd.2 ⟨-1, ?_⟩⟩
  have e := congrArg (Nat.cast : ℕ → ℤ) hk
  push_cast at e
  rw [e]
  ring

omit [Fact p.Prime] in
private theorem w048487 {n : ℕ} {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n]) :
    (2⁻¹ : ZMod (p ^ n)) = (h : ZMod (p ^ n)) := by
  have e := (ZMod.intCast_eq_intCast_iff _ _ (p ^ n)).2 (by simpa using hh)
  push_cast at e
  exact ZMod.inv_eq_of_mul_eq_one _ _ _ e

private theorem w053912 (ι : Type) : PerfectRing (ι → w702044 p) p := by
  first | infer_instance | exact ⟨(PerfectRing.bijective_frobenius (R := w702044 p) (p := p)).comp_left⟩

private theorem w837866 {n : ℕ} {z r : ℤ} 
    (h : (z : ZMod (p ^ n)) = (r : ZMod (p ^ n))) :
    ∀ j < n, (z : WittVector p (w702044 p)).coeff j = (r : WittVector p (w702044 p)).coeff j := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h.symm
  refine WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero.2 fun j hj => ?_
  rw [← Int.cast_sub, hk, Int.cast_mul, mul_comm, Int.cast_natCast, Nat.cast_pow]
  exact WittVector.mul_pow_charP_coeff_zero _ hj

private abbrev w059637 (ξ : WittVector p (ι → w702044 p)) (i : ι) : WittVector p (w702044 p) :=
  WittVector.map (Pi.evalRingHom (fun _ => w702044 p) i) ξ

private def w189910 (p m : ℕ) [Fact p.Prime] (c : ℤ) (τ : ι → w702044 p)  : w351584 p m ι :=
  [(c • v663444 1, τ), (-(c • v663444 1), -τ)]

private def w540755 (m : ℕ) (h : ℤ) (ξ : WittVector p (ι → w702044 p)) : w351584 p m ι :=
  (List.ofFn fun j : Fin (m + 1) =>
    w189910 p m ((p : ℤ) ^ (j : ℕ) * h) (ξ.coeff j ^ p ^ (m + 1 - 1 - j))).flatten

private theorem w515771 (c : ℤ) (τ : ι → w702044 p) :
    v208596 (w189910 p m c τ) = w942729 (c • (w059037 τ - w059037 (-τ))) (v663444 1) := by
  rw [smul_sub, sub_eq_add_neg, w193066, w571704, w614168, w614168]
  simp [v208596, w189910]

private theorem w232690 (l : List (w351584 p m ι)) : v208596 l.flatten = (l.map v208596).sum := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [w472652, ih]

private theorem w498255 [CharP (ι → w702044 p) p] [PerfectRing (ι → w702044 p) p] (h : ℤ)
    (ξ : WittVector p (ι → w702044 p)) :
    v208596 (w540755 m h ξ) = w942729 (w998337 (m + 1) h ξ) (v663444 1) := by
  rw [w540755, w232690, List.map_ofFn, List.sum_ofFn, w998337]
  refine (Finset.sum_congr rfl fun j _ => w515771 _ _).trans ?_
  exact (map_sum (AddMonoidHom.mk' (w942729 · (v663444 1 : w617383 p m)) (w193066 · · _)) (fun j : Fin (m + 1) =>
    ((p : ℤ) ^ (j : ℕ) * h) •
      (w059037 (ξ.coeff j ^ p ^ (m + 1 - 1 - j)) - w059037 (-ξ.coeff j ^ p ^ (m + 1 - 1 - j))))
    _).symm

namespace w248723
private theorem w999774 : X.w284285 0 = X.w110838 0 := by
  rw [w248723.w284285, zero_smul, X.w571133]

private theorem w954964 (u : w617383 p m) (D : ℕ) (t : (w702044 p)ˣ) :
    X.a (w519805 0 u) * w287216 ((X.w110838 0).tor p D t) * X.a (w519805 0 (-u)) =
      w287216 ((X.v836415 u).tor p D t) := by
  rw [X.w434651, X.w991724, mul_assoc, ← map_mul, ← w030014, add_neg_cancel, w222168, map_one,
    mul_one]

theorem w388491 (D : ℕ) (w : ZMod (p ^ (m + 1))) (τ : w702044 p) : w287216 (w506758 X.w284285 D w τ) =
    X.w868153 0 ((w * 2⁻¹) • v663444 1) D τ * X.w868153 0 (-((w * 2⁻¹) • v663444 1)) D (-τ) := by
  rcases GroupWithZero.eq_zero_or_unit τ with rfl | ⟨t, rfl⟩
  · simp [w229724, w951076]
  have hn : -(t : w702044 p) = ((-1 * t : (w702044 p)ˣ) : w702044 p) := by simp
  have key : X.a (w519805 0 ((w * 2⁻¹) • v663444 1)) * (w287216 ((X.w110838 0).tor p D (-1)))⁻¹ *
      X.a (w519805 0 (-((w * 2⁻¹) • v663444 1))) = w287216 ((X.w284285 (w * 2⁻¹)).tor p D (-1)) := by
    rw [← map_inv, ← map_inv, inv_neg_one]
    exact X.w954964 _ D (-1)
  rw [hn, w868153, w868153, dite_eq_right t.ne_zero, dite_eq_right (Units.ne_zero _),
    Units.mk0_val, Units.mk0_val,
    w506758, dite_eq_right t.ne_zero, Units.mk0_val, w585824, X.w999774]
  simp only [map_mul, map_inv, ← key]
  group

private theorem w152321 {c : ℤ} {w : ZMod (p ^ (m + 1))} (hc : w * 2⁻¹ = c)
    (τ : ι → w702044 p) (D : ℕ) (i : ι) :
    X.w341874 (w189910 p m c τ) D i = w287216 (w506758 X.w284285 D w (τ i)) := by
  rw [w388491, hc, Int.cast_smul_eq_zsmul]
  simp [w341874, w942977, w351584.at, w189910]

private theorem w543852 (l : List (w351584 p m ι)) (D : ℕ) (i : ι) :
    X.w341874 l.flatten D i = (l.map fun 𝔴 => X.w341874 𝔴 D i).prod := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [w765991, ih]

variable {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ (m + 1)])

include hh in
private theorem w010888 (ξ : WittVector p (ι → w702044 p)) (D : ℕ) (i : ι) :
    X.w341874 (w540755 m h ξ) D i = w287216 (w472139 X.w284285 D (w059637 ξ i)) := by
  rw [w540755, w543852, w472139, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun j => ?_)
  simp only [Function.comp_apply]
  rw [X.w152321 (w := (p : ZMod (p ^ (m + 1))) ^ (j : ℕ)) (by rw [w048487 hh]; push_cast; rfl)]
  simp [w059637]

section w116301
variable [CharP (ι → w702044 p) p] [PerfectRing (ι → w702044 p) p]
include hh

private theorem w386299 (ξ : WittVector p (ι → w702044 p)) (χ : w335606 (ι → w702044 p)) :
    w249114 p (fun D i => w287216 (w472139 X.w284285 D (w059637 ξ i)) • X.w322294 (w942729 χ (v663444 1)) D i)
      (X.w322294 (w942729 (w998337 (m + 1) h ξ + χ) (v663444 1))) := by
  simpa only [X.w010888 hh, w498255, w193066] using X.w353688 (w540755 m h ξ) (w942729 χ (v663444 1))

private theorem w386461 (ξ : WittVector p (ι → w702044 p)) :
    w249114 p (fun D i => w287216 (w472139 X.w284285 D (w059637 ξ i)) • (X.w284285 0).up)
      (X.w322294 (w942729 (w998337 (m + 1) h ξ) (v663444 1))) := by
  simpa [w552403, w370876, X.w999774, w778701] using X.w386299 hh ξ 0

private theorem w735121 (hp : p ≠ 2) (ξ ε : WittVector p (ι → w702044 p)) :
    w249114 p (fun D i => w287216 (w472139 X.w284285 D (w059637 (ξ + ε) i)) • (X.w284285 0).up)
      fun D i => w287216 (w472139 X.w284285 D (w059637 ξ i)) • w287216 (w472139 X.w284285 D (w059637 ε i)) •
        (X.w284285 0).up := by
  exact (X.w386461 hh (ξ + ε)).trans <| (X.w371310 (w828810 hp hh ξ ε)).trans <|
    (X.w386299 hh ξ _).symm.trans
      ((X.w386461 hh ε).smul fun D i => w287216 (w472139 X.w284285 D (w059637 ξ i))).symm
end w116301

variable (hp : p ≠ 2)
include hp
theorem w139080 : w249114 p (ι := WittVector p (w702044 p) × WittVector p (w702044 p))
    (fun D q => w287216 ((w472139 X.w284285 D q.2)⁻¹ * (w472139 X.w284285 D q.1)⁻¹ * w472139 X.w284285 D (q.1 + q.2)) •
      (X.w284285 0).up)
    fun _ _ => (X.w284285 0).up := by
  obtain ⟨h, hh⟩ := w214202 hp (m + 1)
  haveI := w053912 (p := p) (WittVector p (w702044 p) × WittVector p (w702044 p))
  let ξ : WittVector p (WittVector p (w702044 p) × WittVector p (w702044 p) → w702044 p) :=
    WittVector.mk p fun n q => q.1.coeff n
  let ε : WittVector p (WittVector p (w702044 p) × WittVector p (w702044 p) → w702044 p) :=
    WittVector.mk p fun n q => q.2.coeff n
  have e1 : ∀ q, w059637 ξ q = q.1 := fun q => WittVector.ext fun n => rfl
  have e2 : ∀ q, w059637 ε q = q.2 := fun q => WittVector.ext fun n => rfl
  have w694113 : ∀ q, w059637 (ξ + ε) q = q.1 + q.2 := fun q =>
    (map_add (WittVector.map _) ξ ε).trans (by rw [← w059637, ← w059637, e1, e2])
  refine (w249114.v712382 fun D q => ?_).trans ((((X.w735121 hh hp ξ ε).smul fun D q =>
    w287216 ((w472139 X.w284285 D q.2)⁻¹ * (w472139 X.w284285 D q.1)⁻¹))).trans (w249114.v712382 fun D q => ?_))
  · simp only [w694113, map_mul, mul_smul]
  · simp only [e1, e2, map_mul, map_inv, mul_smul, inv_smul_smul]

private theorem w640040 (r : ℤ) :
    w249114 p (ι := Unit) (fun D _ => w287216 (w472139 X.w284285 D r) • (X.w284285 0).up)
      fun _ _ => (X.w284285 r).up := by
  obtain ⟨h, hh⟩ := w214202 hp (m + 1)
  haveI := w053912 (p := p) Unit
  have e : ∀ i : Unit, w059637 (r : WittVector p (Unit → w702044 p)) i = r := fun _ => map_intCast _ _
  have w694113 : w249114 p (X.w322294 (w942729 (r • w059037 1) (v663444 1))) fun _ (_ : Unit) => (X.w284285 r).up := by
    rw [w614168]
    exact (X.w835007 _).trans (w249114.v712382 fun _ _ => by rw [w248723.w284285, Int.cast_smul_eq_zsmul])
  simpa only [e] using (X.w386461 hh _).trans ((X.w371310 (w771015 hp hh r)).trans w694113)

theorem w140472 : w249114 p (ι := ℤ) (fun D z => w287216 (w472139 X.w284285 D z) • (X.w284285 0).up)
    fun _ z => (X.w284285 z).up := by
  haveI : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine w249114.w932081 (fun z : ℤ => (z : ZMod (p ^ (m + 1)))) fun j => ?_
  have hj : ((j.val : ℤ) : ZMod (p ^ (m + 1))) = j := by simp
  refine (w249114.v712382 fun D z => ?_).trans (((X.w640040 hp j.val).comp fun _ _ => ()).trans
    (w249114.v712382 fun D z => ?_)) <;> have hz : ((z : ℤ) : ZMod (p ^ (m + 1))) = j := z.2
  · rw [w951938 _ _ (w837866 (hz.trans hj.symm))]
  · exact congrArg (fun w => (X.w284285 w).up) (hj.trans hz.symm)
end w248723

end w357961.w560388
