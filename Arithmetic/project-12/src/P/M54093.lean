import P.M21207

noncomputable section
namespace w439130.w208215.v479324
open Classical w439130.w469703 w439130.w057554
variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [w972389 K t]
local notation "A" => w321541 K t
local notation "T" => v594492 K t

theorem w579619 (C : v479324 K t) {ev w626790 w219224 w449888 : A} (w321856 : w915899 ev) (w391106 : w915899 w626790) (w292559 : w915899 w219224) (w452164 : w915899 w449888) {m : ℝ}
    (v0 : ev ≠ 0) (hj : o153732 w626790 ≤ o153732 ev) (hm : 0 ≤ m)
    (hA : o153732 ((C.z - 1) ^ 2 + w626790 * (C.z - 1) - (ev * (1 + T)) ^ 2) < o153732 ev ^ 2)
    (hB : o153732 ((C.x - T) ^ 2 + w626790 * (C.x - T) * T - (ev * (1 + T)) ^ 2) < o153732 ev ^ 2)
    (h12 : o153732 (T * C.x' - C.x * C.t' - w219224 * C.x * T) ≤ m)
    (w341115 : o153732 (C.z' - w449888 * C.z) ≤ m) :
    ∃ γ, w915899 γ ∧ o153732 (C.p - (γ + w219224 - w449888) * C.x * C.z) ≤ m / o153732 ev := by
  have vp : 0 < o153732 ev := w949011 v0
  have hT : ∀ (R : v035323 K t) v, R.ρ v T ≠ 0 := fun R v e => R.w225942 v (by rw [e]; exact (R.G v).C.zero_mem)
  have w503105 : o153732 ((ev * (1 + T)) ^ 2) ≤ o153732 ev ^ 2 := by
    rw [w627039]; exact pow_le_pow_left₀ (w267802 _) (w597236 _ _) 2
  have w507285 := C.w507285
  have w858857 := C.w858857
  have w648733 : w354531 1 (C.z - 1) := by gg
  have gs' : w354531 1 (C.x - T) := by gg
  obtain ⟨S, w459056, -, w332101⟩ := w321856.v375454 (w363264 hj w503105 hA (w267802 _))
  obtain ⟨S', w526586, -, w502254⟩ := w321856.v375454 (w363264 (f := C.x - T) (c := w626790 * T) (w := (ev * (1 + T)) ^ 2)
    ((w597236 _ _).trans hj) w503105 ((congrArg o153732 (by ring)).trans_lt hB) (w267802 _))
  obtain ⟨J, w683407, w175595, -⟩ := w321856.v375454 hj
  have w175595 := w175595 w391106
  have w153447 := w332101 1 w648733
  have w146052 := w502254 1 gs'
  have c1 : o153732 (S ^ 2 + J * S - (1 + T) ^ 2) < 1 := (w321856.pow 2).w815567 (by
    rw [w627039]; refine (congrArg o153732 ?_).trans_lt hA; rw [w459056, w683407]; ring)
  have c2 : o153732 (S' ^ 2 + J * S' * T - (1 + T) ^ 2) < 1 := (w321856.pow 2).w815567 (by
    rw [w627039]; refine (congrArg o153732 ?_).trans_lt hB; rw [w526586, w683407]; ring)
  have gt' := C.gt'
  obtain ⟨γ, w289069, -, w808703⟩ := C.w089312 (k := 2) (f := T) (g := C.t') (w354531.mono w354531.v594492 (by norm_num)) hT gt'
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = C.t' - γ * T := ⟨_, rfl⟩
  have w045403 : w354531 2 Q := by rw [hQ]; gg
  have w769206 : T * (C.x' - (γ + w219224) * C.x - Q) = (C.x - T) * Q + (T * C.x' - C.x * C.t' - w219224 * C.x * T) := by
    linear_combination (-C.x) * hQ
  have w680519 : (C.z * C.t' - T * C.z') - (γ - w449888) * T * C.z - Q = (C.z - 1) * Q - T * (C.z' - w449888 * C.z) := by
    linear_combination (-C.z) * hQ
  have hN : o153732 Q * o153732 ev ≤ m := by
    by_contra hN
    push_neg at hN
    obtain ⟨c0, w321531, w058887⟩ := w407853 Q
    have w828684 : 0 < o153732 Q := by nlinarith [w267802 Q]
    have w196225 : c0 ≠ 0 := w731569 (by rw [w058887]; exact w828684)
    obtain ⟨q, w190203, -, w430843⟩ := w321531.v375454 w058887.ge
    have w330834 := w430843 2 w045403
    have w770535 : o153732 q = 1 := by
      have h := w321531.w922447 q
      rw [← w190203, w058887] at h
      exact mul_left_cancel₀ w828684.ne' (h.symm.trans (mul_one _).symm)
    have w283166 : w915899 (c0 * ev) := w321531.mul w321856
    have w145995 : o153732 (c0 * ev) = o153732 Q * o153732 ev := by rw [w321531.w922447, w058887]
    have w281712 : m < o153732 (c0 * ev) := by rw [w145995]; exact hN
    have w438494 := C.w438494
    have w495287 : w354531 2 ((C.z * C.t' - T * C.z') - (γ - w449888) * T * C.z - Q) := by gg
    have w811598 : o153732 ((C.z * C.t' - T * C.z') - (γ - w449888) * T * C.z - Q) ≤ o153732 (c0 * ev) := by
      rw [w680519, w459056, w190203]
      exact w761099 ((congrArg o153732 (by ring : ev * S * (c0 * q) = (c0 * ev) * (S * q))).trans_le (w597236 _ _))
        ((w553154 _ _).trans (w341115.trans w281712.le))
    obtain ⟨e', ee', -, ge'⟩ := w283166.v375454 w811598
    have w427244 := ge' 2 w495287
    have r1 : o153732 (e' - S * q) < 1 := w283166.w815567 ((congrArg o153732 (show (c0 * ev) * (e' - S * q) =
        -(T * (C.z' - w449888 * C.z)) by linear_combination w680519 - ee' + Q * w459056 + ev * S * w190203)).trans_lt
      (by rw [w534527]; exact ((w553154 _ _).trans w341115).trans_lt w281712))
    have w002764 := C.w002764
    have w269027 : w354531 2 (C.x' - (γ + w219224) * C.x - Q) := by gg
    have w208379 : o153732 (C.x' - (γ + w219224) * C.x - Q) ≤ o153732 (c0 * ev) := by
      rw [← C.v959090 hT, w769206, w526586, w190203]
      exact w317951 ((congrArg o153732 (by ring : ev * S' * (c0 * q) = (c0 * ev) * (S' * q))).trans_le (w597236 _ _))
        (h12.trans w281712.le)
    obtain ⟨e, w221971, -, ge⟩ := w283166.v375454 w208379
    have w661242 := ge 2 w269027
    have r2 : o153732 (T * e - S' * q) < 1 := w283166.w815567 ((congrArg o153732 (show (c0 * ev) * (T * e - S' * q) =
        T * C.x' - C.x * C.t' - w219224 * C.x * T by linear_combination (-T) * w221971 + w769206 + Q * w526586 + ev * S' * w190203)).trans_lt
      (h12.trans_lt w281712))
    obtain ⟨w, hw⟩ : ∃ w, w = e * (S' + J * T) + e' * (S + J) := ⟨_, rfl⟩
    have w942977 : w354531 3 w := by rw [hw]; gg
    obtain ⟨R, ⟨o, w163234, hq, w466624, he, w681963, hS, hS'⟩⟩ := C.red [(2, q), (3, w), (2, e), (2, e'), (1, S), (1, S')]
      ⟨w330834, w942977, w661242, w427244, w153447, w146052⟩
    have hq : R.w767388 2 fun x => R.ρ x q := hq
    have w466624 : R.w767388 3 fun x => R.ρ x w := w466624
    have he : R.w767388 2 fun x => R.ρ x e := he
    have w681963 : R.w767388 2 fun x => R.ρ x e' := w681963
    have hS : R.w767388 1 fun x => R.ρ x S := hS
    have hS' : R.w767388 1 fun x => R.ρ x S' := hS'
    have key : ∀ x, ∃ c ∈ (R.G x).C, R.ρ x q = c * R.T x ∧ R.ρ x e = c * R.ρ x S' := fun x => by
      have a1 := R.z r1 x
      have a2 := R.z r2 x
      have a3 := R.z c1 x
      have w560602 := R.z c2 x
      simp only [map_add, map_sub, map_mul, map_pow, map_one] at a1 a2 a3 w560602
      exact w265480.w229213 (R.w225942 x) (v035323.v337716 w175595 x) (hS.1 x) (hS'.1 x) (hq.1 x) (he.1 x) (w681963.1 x)
        (sub_eq_zero.1 a1) (sub_eq_zero.1 a2) (sub_eq_zero.1 a3) (sub_eq_zero.1 w560602)
    choose κ w131130 hκ using key
    have hwx : ∀ x, R.ρ x w = κ x * (1 + R.T x) ^ 3 := fun x => by
      have a1 := R.z r1 x
      have a3 := R.z c1 x
      have w560602 := R.z c2 x
      simp only [map_add, map_sub, map_mul, map_pow, map_one] at a1 a3 w560602
      rw [hw]
      simp only [map_add, map_mul]
      linear_combination (R.ρ x S' + R.ρ x J * R.T x) * (hκ x).2 + (R.ρ x S + R.ρ x J) * a1 +
        R.ρ x S * (R.ρ x S + R.ρ x J) * (hκ x).1 + κ x * w560602 + κ x * R.T x * a3
    obtain ⟨g, cg, hg⟩ := v035323.w064746 (j := 2) (k := 3) (y := fun x => R.T x) o w163234 w131130 0 0
      (v035323.w767388.up o w163234 (by norm_num))
      (fun x d h => by
        refine le_antisymm ?_ ?_
        · have := ((R.G x).v d).map_sub (1 + R.T x) 1
          rw [add_sub_cancel_left, map_one] at this
          exact this.trans (max_le h.le le_rfl)
        · have := ((R.G x).v d).map_sub (1 + R.T x) (R.T x)
          rw [add_sub_cancel_right, map_one] at this
          exact (le_max_iff.1 this).resolve_left (not_le.2 h))
      (hq.congr fun x => by rw [(hκ x).1]; ring)
      (w466624.congr fun x => by rw [hwx x]; ring)
    have w617143 : o153732 (q - g * T) < 1 := (R.ker _).2 fun x => by
      rw [map_sub, map_mul, (hκ x).1, ← hg x]; exact sub_self _
    exact (w808703 c0 q g w321531 w196225 (by rw [← hQ, w190203]) cg w617143).ne w770535
  have mm : m ≤ m / o153732 ev := by rw [le_div_iff₀ vp]; nlinarith [w240676 ev]
  have hQb : o153732 Q ≤ m / o153732 ev := by rw [le_div_iff₀ vp]; exact hN
  have w148147 : o153732 (C.x' - (γ + w219224) * C.x - Q) ≤ m / o153732 ev := by
    rw [← C.v959090 hT, w769206, w526586]
    refine w317951 ?_ (h12.trans mm)
    calc o153732 (ev * S' * Q) ≤ o153732 ev * o153732 Q := (w922447 _ _).trans (mul_le_mul_of_nonneg_right (w597236 _ _) (w267802 _))
      _ ≤ m := by rw [mul_comm]; exact hN
      _ ≤ m / o153732 ev := mm
  refine ⟨γ, w289069, ?_⟩
  have w370917 : C.p - (γ + w219224 - w449888) * C.x * C.z =
      C.z * (Q + (C.x' - (γ + w219224) * C.x - Q)) - C.x * (C.z' - w449888 * C.z) := by
    rw [C.hp]; ring
  rw [w370917]
  exact w761099 ((w553154 _ _).trans (w317951 hQb w148147)) ((w553154 _ _).trans (w341115.trans mm))

end w439130.w208215.v479324
