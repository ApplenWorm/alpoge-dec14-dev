module
public import P.M54281

@[expose] public section

namespace w439130.v262029.v131027

open Matrix

namespace w701901

variable {p : ℕ} [Fact p.Prime]

def w273505 (a b t : ZMod p) : Fin 3 → ZMod p :=
  ![(1 + t ^ 2) * a - 2 * (a + b * t), (1 + t ^ 2) * b - 2 * t * (a + b * t), 1 + t ^ 2]

theorem w991264 (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 :=
  Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp)

theorem w718409 {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1) (t : ZMod p) :
    w273505 a b t ⬝ᵥ w273505 a b t = 0 := by
  simp only [w273505, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
    cons_val_two, head_cons, tail_cons]
  linear_combination (1 + t ^ 2) ^ 2 * hab

theorem w135019 {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1) {t : ZMod p}
    (hm : a + b * t = 0) (hs : 1 + t ^ 2 = 0) : False := by
  have h : (-1 : ZMod p) = 0 := by linear_combination -hab + (a - b * t) * hm + b ^ 2 * hs
  exact neg_ne_zero.mpr one_ne_zero h

theorem w955450 (hp : p ≠ 2) {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1) (t : ZMod p) :
    w273505 a b t ≠ 0 := by
  intro h
  have h0 : (1 + t ^ 2) * a - 2 * (a + b * t) = 0 := by simpa [w273505] using congrFun h 0
  have h2 : 1 + t ^ 2 = 0 := by simpa [w273505] using congrFun h 2
  have w271595 : 2 * (a + b * t) = 0 := by linear_combination -h0 + a * h2
  exact w135019 hab ((mul_eq_zero.mp w271595).resolve_left (w991264 hp)) h2

theorem w864341 (hp : p ≠ 2) {a b : ZMod p} (hab : a ^ 2 + b ^ 2 = -1)
    {t t' : ZMod p} (w654578 : t ≠ t') (c : ZMod p) : w273505 a b t' ≠ c • w273505 a b t := by
  intro h
  have h0 : (1 + t' ^ 2) * a - 2 * (a + b * t') = c * ((1 + t ^ 2) * a - 2 * (a + b * t)) := by
    simpa [w273505] using congrFun h 0
  have h1 : (1 + t' ^ 2) * b - 2 * t' * (a + b * t') =
      c * ((1 + t ^ 2) * b - 2 * t * (a + b * t)) := by
    simpa [w273505] using congrFun h 1
  have h2 : 1 + t' ^ 2 = c * (1 + t ^ 2) := by simpa [w273505] using congrFun h 2
  have htwo := w991264 hp
  have hm : a + b * t' = c * (a + b * t) := by
    have w271595 : 2 * (a + b * t' - c * (a + b * t)) = 0 := by linear_combination -h0 + a * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp w271595).resolve_left htwo)
  have w672386 : c * (a + b * t) = 0 := by
    have w957186 : 2 * (c * (a + b * t)) * (t' - t) = 0 := by
      linear_combination -h1 + b * h2 - 2 * t' * hm
    have w432847 : 2 * (c * (a + b * t)) = 0 :=
      (mul_eq_zero.mp w957186).resolve_right (sub_ne_zero.mpr w654578.symm)
    exact (mul_eq_zero.mp w432847).resolve_left htwo
  rcases mul_eq_zero.mp w672386 with hc | hm0
  · exact w955450 hp hab t' (by rw [h, hc, zero_smul])
  · have hm' : a + b * t' = 0 := by rw [hm, w672386]
    have hb : b * (t' - t) = 0 := by linear_combination hm' - hm0
    have w055743 : b = 0 := (mul_eq_zero.mp hb).resolve_right (sub_ne_zero.mpr w654578.symm)
    have ha0 : a = 0 := by linear_combination hm0 - t * w055743
    have h : (-1 : ZMod p) = 0 := by linear_combination -hab + a * ha0 + b * w055743
    exact neg_ne_zero.mpr one_ne_zero h

end w701901

theorem w400117 : w701901 := by
  intro p _ hp
  obtain ⟨a, b, hab⟩ := ZMod.sq_add_sq p (-1)
  exact ⟨w701901.w273505 a b,
    fun t => ⟨w701901.w955450 hp hab t, w701901.w718409 hab t⟩,
    fun t t' c w654578 => w701901.w864341 hp hab w654578 c⟩

end w439130.v262029.v131027
