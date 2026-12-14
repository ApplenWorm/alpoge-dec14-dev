module

public import P.M62968
public import P.M71116

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701
variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ) {ι : Type}

private theorem w214202 (hp : p ≠ 2) (n : ℕ) : ∃ h : ℤ, 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n] := by
  obtain ⟨k, hk⟩ : Odd ((p : ℤ) ^ n) := ((Fact.out : p.Prime).odd_of_ne_two hp).natCast.pow
  refine ⟨k + 1, (Int.modEq_iff_dvd.2 ⟨-1, ?_⟩)⟩
  rw [hk]; ring

omit [Fact p.Prime] in
private theorem w048487 {n : ℕ} {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n]) :
    (2⁻¹ : ZMod (p ^ n)) = (h : ZMod (p ^ n)) := by
  have e : ((2 * h : ℤ) : ZMod (p ^ n)) = ((1 : ℤ) : ZMod (p ^ n)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).2 (by exact_mod_cast hh)
  exact ZMod.inv_eq_of_mul_eq_one _ _ _ (by exact_mod_cast e)

private theorem w053912 (ι : Type) : PerfectRing (ι → w702044 p) p :=
  ⟨(PerfectRing.bijective_frobenius (R := w702044 p) (p := p)).comp_left⟩

private theorem w837866 {n : ℕ} {z r : ℤ} (h : (z : ZMod (p ^ n)) = (r : ZMod (p ^ n))) :
    ∀ j < n, (z : WittVector p (w702044 p)).coeff j = (r : WittVector p (w702044 p)).coeff j := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h.symm
  have e : (z : WittVector p (w702044 p)) - r = (k : WittVector p (w702044 p)) * (p : WittVector p (w702044 p)) ^ n := by
    rw [← Int.cast_sub, hk]; push_cast; ring
  rw [WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero, e]
  exact fun j hj => WittVector.mul_pow_charP_coeff_zero _ hj

omit [Fact p.Prime] in
private theorem w105072 (a : ℕ) (u : w617383 p m) : v481252 (w519805 a u) (hyp 1 a) = hyp 1 a := by
  have fix : ∀ v ∈ hyp (1 : w234091 p m) a, (w519805 a u).1 v = v := fun v w573381 => by
    rw [w892202, w705900.1 w573381, zero_smul, add_zero]
  refine le_antisymm ?_ fun v w573381 => ⟨v, w573381, fix v w573381⟩
  rintro _ ⟨v, w573381, rfl⟩
  exact (fix v w573381).symm ▸ w573381

private abbrev w059637 (ξ : WittVector p (ι → w702044 p)) (i : ι) : WittVector p (w702044 p) :=
  WittVector.map (Pi.evalRingHom (fun _ => w702044 p) i) ξ

private def w189910 (p m : ℕ) [Fact p.Prime] (c : ℤ) (τ : ι → w702044 p) : w351584 p m ι := [(c • v663444 1, τ), (-(c • v663444 1), -τ)]

private def w540755 (m : ℕ) (h : ℤ) (ξ : WittVector p (ι → w702044 p)) : w351584 p m ι :=
  (List.ofFn fun j : Fin (m + 1) => w189910 p m ((p : ℤ) ^ (j : ℕ) * h) (ξ.coeff j ^ p ^ (m + 1 - 1 - j))).flatten

private theorem w515771 (c : ℤ) (τ : ι → w702044 p) : v208596 (w189910 p m c τ) = w942729 (c • (w059037 τ - w059037 (-τ))) (v663444 1) := by
  rw [smul_sub, sub_eq_add_neg, ← neg_smul, w193066, w614168, w614168, neg_smul]
  simp [v208596, w189910]

private theorem w232690 (l : List (w351584 p m ι)) : v208596 l.flatten = (l.map v208596).sum := by
  induction l with
  | nil => simp [v208596]
  | cons 𝔴 l ih => rw [List.flatten_cons, w472652, ih, List.map_cons, List.sum_cons]

private theorem w464795 {J : Type} (s : Finset J) (χ : J → w335606 (ι → w702044 p)) (w : w617383 p m) :
    w942729 (∑ j ∈ s, χ j) w = ∑ j ∈ s, w942729 (χ j) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w552403 w
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, w193066, ih]

private theorem w498255 [CharP (ι → w702044 p) p] [PerfectRing (ι → w702044 p) p] (h : ℤ) (ξ : WittVector p (ι → w702044 p)) :
    v208596 (w540755 m h ξ) = w942729 (w998337 (m + 1) h ξ) (v663444 1) := by
  rw [w540755, w232690, List.map_ofFn, List.sum_ofFn, w998337, w464795]
  exact Finset.sum_congr rfl fun j _ => w515771 _ _

namespace w248723
private theorem w999774 : X.w284285 0 = X.w110838 0 := by rw [w284285, zero_smul, w571133]

private theorem w954964 (u : w617383 p m) (D : ℕ) (t : (w702044 p)ˣ) :
    X.a (w519805 0 u) * w287216 ((X.w110838 0).tor p D t) * X.a (w519805 0 (-u)) = w287216 ((X.v836415 u).tor p D t) := by
  have lv : X.w677758 (w519805 0 u) (X.v836415 0) = X.v836415 u := by
    rw [X.w456032 (w105072 0 u) (u := u) (by rw [w892202]; simp)]
    simp
  rw [w434651, ← w571133, lv, mul_assoc, ← map_mul, ← w030014, add_neg_cancel, w222168, map_one, mul_one]

theorem w388491 (D : ℕ) (w : ZMod (p ^ (m + 1))) (τ : w702044 p) : w287216 (w506758 X.w284285 D w τ) =
    X.w868153 0 ((w * 2⁻¹) • v663444 1) D τ * X.w868153 0 (-((w * 2⁻¹) • v663444 1)) D (-τ) := by
  by_cases h : τ = 0
  · simp [w506758, h, w951076]
  have h' : -τ ≠ 0 := neg_ne_zero.2 h
  have neg : Units.mk0 (-τ) h' = -1 * Units.mk0 τ h := by ext; simp
  have quot : w287216 ((X.w110838 0).tor p D (Units.mk0 τ h)) * w287216 ((X.w110838 0).tor p D (Units.mk0 (-τ) h'))⁻¹ =
      w287216 ((X.w110838 0).tor p D (-1)) := by
    rw [← map_mul, ← map_inv, ← map_mul]
    congr 2
    ext; simp [h]
  have prod : w287216 ((X.w110838 0).tor p D (Units.mk0 (-τ) h')) =
      w287216 ((X.w110838 0).tor p D (-1)) * w287216 ((X.w110838 0).tor p D (Units.mk0 τ h)) := by
    rw [neg, map_mul, map_mul]
  rw [w506758, dite_eq_right h, w585824, w999774, w284285, w868153, w868153, dite_eq_right h, dite_eq_right h', prod, map_mul,
    map_mul, map_mul, ← w954964]
  simp only [mul_assoc]
  rw [← mul_assoc (w287216 ((X.w110838 0).tor p D (Units.mk0 τ h))), quot]

private theorem w152321 {c : ℤ} {w : ZMod (p ^ (m + 1))} (hc : w * 2⁻¹ = c) (τ : ι → w702044 p) (D : ℕ) (i : ι) :
    X.w341874 (w189910 p m c τ) D i = w287216 (w506758 X.w284285 D w (τ i)) := by
  rw [w388491, hc, Int.cast_smul_eq_zsmul]
  simp [w341874, w942977, w351584.at, w189910]

private theorem w543852 (l : List (w351584 p m ι)) (D : ℕ) (i : ι) :
    X.w341874 l.flatten D i = (l.map fun 𝔴 => X.w341874 𝔴 D i).prod := by
  induction l with
  | nil => simp [w341874, w942977, w351584.at]
  | cons 𝔴 l ih => rw [List.flatten_cons, w765991, ih, List.map_cons, List.prod_cons]

variable {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ (m + 1)])

include hh in
private theorem w010888 (ξ : WittVector p (ι → w702044 p)) (D : ℕ) (i : ι) :
    X.w341874 (w540755 m h ξ) D i = w287216 (w472139 X.w284285 D (w059637 ξ i)) := by
  rw [w540755, w543852, w472139, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun j => ?_)
  exact X.w152321 (w := (p : ZMod (p ^ (m + 1))) ^ (j : ℕ)) (by rw [w048487 hh]; push_cast; rfl) _ D i

section w116301
variable [CharP (ι → w702044 p) p] [PerfectRing (ι → w702044 p) p]
include hh

private theorem w386299 (ξ : WittVector p (ι → w702044 p)) (χ : w335606 (ι → w702044 p)) :
    w249114 p (fun D i => w287216 (w472139 X.w284285 D (w059637 ξ i)) • X.w322294 (w942729 χ (v663444 1)) D i)
      (X.w322294 (w942729 (w998337 (m + 1) h ξ + χ) (v663444 1))) := by
  simpa only [X.w010888 hh, w498255, w193066] using X.w353688 (w540755 m h ξ) (w942729 χ (v663444 1))

private theorem w386461 (ξ : WittVector p (ι → w702044 p)) :
    w249114 p (fun D i => w287216 (w472139 X.w284285 D (w059637 ξ i)) • (X.w284285 0).up) (X.w322294 (w942729 (w998337 (m + 1) h ξ) (v663444 1))) := by
  simpa only [w552403, w370876, add_zero, w999774, w778701] using X.w386299 hh ξ 0

private theorem w735121 (hp : p ≠ 2) (ξ ε : WittVector p (ι → w702044 p)) :
    w249114 p (fun D i => w287216 (w472139 X.w284285 D (w059637 (ξ + ε) i)) • (X.w284285 0).up)
      fun D i => w287216 (w472139 X.w284285 D (w059637 ξ i)) • w287216 (w472139 X.w284285 D (w059637 ε i)) • (X.w284285 0).up :=
  ((X.w386461 hh (ξ + ε)).trans (X.w371310 (w828810 hp hh ξ ε))).trans
    ((((X.w386461 hh ε).smul _).trans (X.w386299 hh ξ _)).symm)
end w116301

variable (hp : p ≠ 2)
include hp
theorem w139080 : w249114 p (ι := WittVector p (w702044 p) × WittVector p (w702044 p))
    (fun D q => w287216 ((w472139 X.w284285 D q.2)⁻¹ * (w472139 X.w284285 D q.1)⁻¹ * w472139 X.w284285 D (q.1 + q.2)) • (X.w284285 0).up)
    fun _ _ => (X.w284285 0).up := by
  obtain ⟨h, hh⟩ := w214202 hp (m + 1)
  have := w053912 (p := p) (WittVector p (w702044 p) × WittVector p (w702044 p))
  let ξ : WittVector p (WittVector p (w702044 p) × WittVector p (w702044 p) → w702044 p) := WittVector.mk p fun j q => q.1.coeff j
  let ε : WittVector p (WittVector p (w702044 p) × WittVector p (w702044 p) → w702044 p) := WittVector.mk p fun j q => q.2.coeff j
  have hξ : ∀ q, w059637 ξ q = q.1 := fun q => WittVector.ext fun _ => rfl
  have hε : ∀ q, w059637 ε q = q.2 := fun q => WittVector.ext fun _ => rfl
  have w081924 : ∀ q, w059637 (ξ + ε) q = q.1 + q.2 := fun q => by rw [← hξ, ← hε]; exact map_add _ _ _
  have key := (X.w735121 hh hp ξ ε).smul fun D q => w287216 ((w472139 X.w284285 D q.2)⁻¹ * (w472139 X.w284285 D q.1)⁻¹)
  simp only [hξ, hε, w081924, ← mul_smul, ← map_mul] at key
  simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, map_one, one_smul] using key

private theorem w640040 (r : ℤ) :
    w249114 p (ι := Unit) (fun D _ => w287216 (w472139 X.w284285 D r) • (X.w284285 0).up) fun _ _ => (X.w284285 r).up := by
  obtain ⟨h, hh⟩ := w214202 hp (m + 1)
  have := w053912 (p := p) Unit
  have key := (X.w386461 hh (r : WittVector p (Unit → w702044 p))).trans (X.w371310 (w771015 hp hh r))
  rw [w614168] at key
  simpa only [map_intCast, w284285, Int.cast_smul_eq_zsmul] using key.trans (X.w835007 _)

theorem w140472 : w249114 p (ι := ℤ) (fun D z => w287216 (w472139 X.w284285 D z) • (X.w284285 0).up) fun _ z => (X.w284285 z).up := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  refine w249114.w932081 (fun z : ℤ => (z : ZMod (p ^ (m + 1)))) fun j => ?_
  have res : ∀ z : {z : ℤ // (z : ZMod (p ^ (m + 1))) = j},
      ((z : ℤ) : ZMod (p ^ (m + 1))) = ((j.val : ℤ) : ZMod (p ^ (m + 1))) := fun z => by simp [z.2]
  refine (w249114.v712382 fun D z => ?_).trans (((X.w640040 hp j.val).comp fun _ _ => ()).trans (w249114.v712382 fun D z => ?_))
  · rw [w951938 X.w284285 D (w837866 (res z))]
  · rw [res z]
end w248723

end w357961.w560388
