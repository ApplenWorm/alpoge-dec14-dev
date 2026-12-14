import P.M16281

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

namespace w265480
variable {κ : Type} [Field κ] {G : w265480 κ}

theorem w229213 {t S S' J q e e' : κ} (ht : t ∉ G.C) (w513829 : J ∈ G.C) (hS : G.H t 1 S) (hS' : G.H t 1 S')
    (hq : G.H t 2 q) (he : G.H t 2 e) (w681963 : G.H t 2 e') (r1 : e' = S * q) (r2 : t * e = S' * q)
    (c1 : S ^ 2 + J * S = (1 + t) ^ 2) (c2 : S' ^ 2 + J * S' * t = (1 + t) ^ 2) :
    ∃ c ∈ G.C, q = c * t ∧ e = c * S' := by
  have t0 : t ≠ 0 := w108912 ht
  have h1 : G.H t 1 q := v193183 (w548027 2) hq (j := 1) (y := e' * (S + J))
    ((w681963.mul (hS.add (H.v337716 w513829))).mono (by norm_num)) (by linear_combination (S + J) * r1 + q * c1)
  obtain ⟨r, rfl⟩ : ∃ r, q = r * t := ⟨q / t, (div_mul_cancel₀ q t0).symm⟩
  have key : r * (1 + t) ^ 2 = e * (S' + J * t) := by
    refine mul_left_cancel₀ t0 ?_
    linear_combination (-(S' + J * t)) * r2 - r * t * c2
  have hr : G.H t 0 r := fun d => by
    rw [pow_zero]
    rcases lt_or_ge 1 (G.v d t) with b | b
    · have a := h1 d
      rw [max_eq_right b.le, pow_one] at a
      have w579078 : G.v d t ≠ 0 := (zero_lt_one.trans b).ne'
      calc G.v d r = G.v d (r * t) * (G.v d t)⁻¹ := by rw [map_mul, mul_assoc, mul_inv_cancel₀ w579078, mul_one]
        _ ≤ G.v d t * (G.v d t)⁻¹ := mul_le_mul' a le_rfl
        _ = 1 := mul_inv_cancel₀ w579078
    · rcases lt_or_ge (G.v d (1 + t)) 1 with c | c
      · have w514042 : G.v d t = 1 := by
          refine le_antisymm b ?_
          have := (G.v d).map_sub (1 + t) t
          rw [add_sub_cancel_right, map_one] at this
          exact (le_max_iff.1 this).resolve_left (not_le.2 c)
        have a := h1 d
        rw [w514042, max_self, pow_one, map_mul, w514042, mul_one] at a
        exact a
      · have a := congrArg (G.v d) key
        rw [map_mul, map_mul, map_pow] at a
        have e1 : G.v d e ≤ 1 := by simpa [max_eq_left b] using he d
        have s1 : G.v d (S' + J * t) ≤ 1 := by
          refine (G.v d).map_add_le ?_ ?_
          · simpa [max_eq_left b] using hS' d
          · rw [map_mul]; exact mul_le_one' (G.const d J w513829) b
        calc G.v d r = G.v d r * 1 := (mul_one _).symm
          _ ≤ G.v d r * G.v d (1 + t) ^ 2 := mul_le_mul' le_rfl (by rw [pow_two]; simpa using mul_le_mul' c c)
          _ = G.v d e * G.v d (S' + J * t) := a
          _ ≤ 1 := mul_le_one' e1 s1
  refine ⟨r, H.toC hr, rfl, mul_left_cancel₀ t0 ?_⟩
  linear_combination r2
end w265480

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [w972389 K t]
local notation "A" => w321541 K t
local notation "T" => v594492 K t

theorem w503639 {c : K} {h : ‖c‖ ≤ 1} : ((w484959 c h : A) : F) = algebraMap K F c := rfl
theorem w285130 : ((T : A) : F) = t := rfl

theorem w363264 {f c w : A} {r : ℝ} (hc : o153732 c ≤ r) (hw : o153732 w ≤ r ^ 2) (h : o153732 (f ^ 2 + c * f - w) < r ^ 2)
    (hr : 0 ≤ r) : o153732 f ≤ r := by
  by_contra b
  push_neg at b
  have w086941 : o153732 (f ^ 2) = o153732 f ^ 2 := w627039 f 2
  have w583709 : r ^ 2 < o153732 (f ^ 2) := by rw [w086941]; nlinarith
  have e2 : o153732 (f ^ 2 + c * f - w) = o153732 (f ^ 2) := w369974 (by
    have w694113 : f ^ 2 + c * f - w - f ^ 2 = c * f - w := by ring
    rw [w694113]
    refine w376164 (lt_of_le_of_lt (w922447 c f) ?_) (lt_of_le_of_lt hw w583709)
    rw [w086941]; nlinarith [w267802 f, w267802 c])
  linarith

end w439130.w208215
