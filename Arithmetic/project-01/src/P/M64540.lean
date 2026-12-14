import P.M98133
import P.M50280

namespace w595962

open w242173.K w242173.K.w561525 Matrix

variable {h r : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ} {x z : V (Fin h)}

section
variable {F ι : Type} [Field F] {R : Subring F} {x : ι → F} {ν ν' : F}

private theorem v129616.v863220 (h : v129616 R x ν) (h' : ∀ i, x i / ν' ∈ R) : ν / ν' ∈ R :=
  h.2.2.elim fun j k => div_mul_div_cancel₀ k.1 ▸ mul_mem k.2 (h' j)

private theorem v129616.congr (h : v129616 R x ν) (ne : ν' ≠ 0) (h₁ : ν / ν' ∈ R) (h₂ : ν' / ν ∈ R) : v129616 R x ν' :=
  ⟨ne, fun i => div_mul_div_cancel₀ h.1 ▸ mul_mem (h.2.1 i) h₁,
    h.2.2.imp fun _ k => ⟨k.1, div_mul_div_cancel₀ h.1 ▸ mul_mem h₂ k.2⟩⟩

private theorem w339712 [Fintype ι] (h : ν = ∑ i, x i) (ν' : F) (k : ∀ i, x i / ν' ∈ R) : ν / ν' ∈ R := by
  rw [h, Finset.sum_div]
  exact sum_mem fun i _ => k i

end

namespace v377743

theorem w548241 (b : v377743 r W κ R) (r₀ : r ≠ 0) : v129616 R (w512159 W κ (r ^ 2) 0) 1 := by
  obtain ⟨p, u, hu, e⟩ := b.v020430 r₀ r₀ 0
  refine ⟨one_ne_zero, fun l => by simpa using b.w873625 (pow_ne_zero 2 r₀) (w488219 ▸ w103710 0) l,
    0 + r • p, sq r ▸ right_ne_zero_of_mul_eq_one e, ?_⟩
  rwa [sq, one_div, ← eq_inv_of_mul_eq_one_left e]

theorem w989169 (b : v377743 r W κ R) (hW : w421579 W) (hr : 2 ≤ r)
    (hx : v129616 R (w512159 W κ (r ^ 2) x) ν) (hz : ∀ l, w512159 W κ (r ^ 2) z l / ν' ∈ R) (l l') :
    w512159 W κ (r ^ 2) (x + z) l * w512159 W κ (r ^ 2) (x - z) l' / (ν ^ 2 * ν' ^ 2) ∈ R := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
  have r₀ : s + 2 ≠ 0 := by omega
  have null := (b.w548241 r₀).2.1
  rw [sq (s + 2)] at *
  obtain ⟨w366876, hx, l₀, ne, inv⟩ := hx
  obtain ⟨p, u, hu, e⟩ := b.v020430 r₀ r₀ (-(l + l' + s • l₀))
  obtain ⟨p', u', hu', e'⟩ := b.v020430 r₀ r₀ 0
  obtain ⟨c, hc, sum⟩ := b.w076282 hW r₀ r₀ ![1, 1, s, 1, s + 1]
    ![x + z, x - z, x, 0, 0] ![l, l', l₀, -(l + l' + s • l₀) + (s + 2) • p, 0 + (s + 2) • p'] x (p + (s + 1) • p')
    (by simp only [Fin.sum_univ_five, cons_val]; ring) (by simp only [Fin.sum_univ_five, cons_val]; module)
    (by simp only [Fin.sum_univ_five, cons_val]; module)
  simp only [Fin.prod_univ_five, cons_val, pow_one, add_sub_cancel_left, sub_sub_cancel_left, sub_self, zero_sub,
    w485437] at sum
  have := mul_mem (mul_mem (mul_mem (w339712 sum (ν' * ν' * 1 ^ s * ν * ν ^ (s + 1)) fun a => by
    simp only [mul_div_assoc (c a), ← div_mul_div_comm, ← div_pow]
    exact mul_mem (hc a) (mul_mem (mul_mem (mul_mem (mul_mem (hz _) (hz _)) (pow_mem (null _) _)) (hx _))
      (pow_mem (hx _) _))) (pow_mem inv s)) hu) (pow_mem hu' (s + 1))
  rw [eq_inv_of_mul_eq_one_left e, eq_inv_of_mul_eq_one_left e'] at this
  replace e := right_ne_zero_of_mul_eq_one e
  replace e' := right_ne_zero_of_mul_eq_one e'
  convert this using 1
  rw [div_pow, inv_pow, one_pow]
  rcases eq_or_ne ν' 0 with rfl | ν₁
  · simp
  field_simp
  ring

variable [IsLocalRing R]

theorem w049130 (b : v377743 r W κ R) (hW : w421579 W) (hr : 2 ≤ r)
    (hx : v129616 R (w512159 W κ (r ^ 2) x) ν) (hz : v129616 R (w512159 W κ (r ^ 2) z) ν') :
    ∃ ξ w005195, v129616 R (w512159 W κ (r ^ 2) (x + z)) ξ ∧ v129616 R (w512159 W κ (r ^ 2) (x - z)) w005195 ∧
      ξ * w005195 = ν ^ 2 * ν' ^ 2 := by
  have mem := b.w989169 hW hr hx hz.2.1
  obtain ⟨l, l', ne, inv⟩ : ∃ l l', w512159 W κ (r ^ 2) (x + z) l * w512159 W κ (r ^ 2) (x - z) l' /
      (ν ^ 2 * ν' ^ 2) ≠ 0 ∧ (w512159 W κ (r ^ 2) (x + z) l * w512159 W κ (r ^ 2) (x - z) l' /
        (ν ^ 2 * ν' ^ 2))⁻¹ ∈ R := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hr
    have r₀ : s + 2 ≠ 0 := by omega
    have null := (b.w548241 r₀).2.1
    rw [sq (s + 2)] at *
    obtain ⟨w366876, hx, l₀, ne, inv⟩ := hx
    obtain ⟨ν₁, -, l₁, ne', inv'⟩ := hz
    obtain ⟨p, u, hu, e⟩ := b.v020430 r₀ r₀ 0
    obtain ⟨c, hc, sum⟩ := b.w076282 hW r₀ r₀ ![1, 1, s, s + 2]
      ![z, -z, 0, -x] ![l₁, -l₁, 0 + (s + 2) • p, -l₀] (-x) (s • p - l₀)
      (by simp only [Fin.sum_univ_four, cons_val]; ring) (by simp only [Fin.sum_univ_four, cons_val]; module)
      (by simp only [Fin.sum_univ_four, cons_val]; module)
    simp only [Fin.prod_univ_four, cons_val, pow_one, sub_neg_eq_add, zero_add x, neg_add_cancel, add_comm z,
      neg_add_eq_sub z, w485437, neg_neg] at sum
    have shape (a b c d e : ℂ) : a * (b * c * d ^ s * e ^ (s + 2)) / (ν ^ 2 * ν' ^ 2 * ν ^ s) =
        a * (d / ν) ^ s * (e / 1) ^ (s + 2) * (b * c / (ν ^ 2 * ν' ^ 2)) := by ring
    replace sum := congrArg (· / (ν ^ 2 * ν' ^ 2 * ν ^ s)) sum
    simp only [Finset.sum_div, shape] at sum
    have e₀ := right_ne_zero_of_mul_eq_one e
    obtain ⟨a, k⟩ := v703951 (fun a => mul_mem (mul_mem (hc a) (pow_mem (hx _) s)) (pow_mem (null _) (s + 2)))
      (fun a => mem _ _) (sum.symm.trans_ne (by simp only [ne_eq, div_eq_zero_iff, mul_eq_zero, pow_eq_zero_iff', w366876, ν₁, ne,
        ne', e₀, false_and, or_self, not_false_eq_true])) (by
        rw [← sum]
        convert mul_mem (mul_mem (pow_mem inv' 2) (pow_mem hu s)) (pow_mem inv (s + 2)) using 1
        rw [eq_inv_of_mul_eq_one_left e, div_pow, div_pow, inv_pow]
        field_simp
        ring)
    exact ⟨_, _, k⟩
  obtain ⟨ne, μ₀⟩ := div_ne_zero_iff.1 ne
  obtain ⟨n₁, n₂⟩ := mul_ne_zero_iff.1 ne
  generalize ν ^ 2 * ν' ^ 2 = μ at *
  refine ⟨_, _, ⟨n₁, fun i => ?_, l, n₁, (div_self n₁).symm ▸ one_mem R⟩, ⟨div_ne_zero μ₀ n₁, fun i => ?_, l', n₂, ?_⟩,
    mul_div_cancel₀ μ n₁⟩
  · convert mul_mem (mem i l') inv using 1
    field_simp
  · convert mem l i using 1
    field_simp
  · convert inv using 1
    field_simp

theorem w282636 (b : v377743 r W κ R) (hW : w421579 W) (hr : 2 ≤ r)
    (hz : v129616 R (w512159 W κ (r ^ 2) z) ν) (n : ℕ) :
    v129616 R (w512159 W κ (r ^ 2) (n • z)) (ν ^ n ^ 2) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa using b.w548241 (by omega)
  | one => simpa using hz
  | more n h₀ h₁ =>
    obtain ⟨ξ, w005195, g, g', e⟩ := b.w049130 hW hr h₁ hz
    rw [← succ_nsmul] at g
    rw [succ_nsmul, add_sub_cancel_right] at g'
    have w366876 := pow_ne_zero ((n + 2) ^ 2) hz.1
    have : ξ / ν ^ (n + 2) ^ 2 = ν ^ n ^ 2 / w005195 := by
      rw [div_eq_div_iff w366876 g'.1, e]
      ring
    exact g.congr w366876 (this ▸ h₀.v863220 g'.2.1) (by rw [← inv_div, this, inv_div]; exact g'.v863220 h₀.2.1)

theorem w648556 (b : v377743 r W κ R) (hW : w421579 W) (hr : 2 ≤ r)
    (hz : v129616 R (w512159 W κ (r ^ 2) z) ν) (j : ℕ) (l) :
    w512159 W κ (r ^ 2 * r ^ j) (r ^ j • z) l / ν ^ (r ^ j) ^ 2 ∈ R := by
  induction j generalizing z ν l with
  | zero => simpa using hz.2.1 l
  | succ j ih =>
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' (one_le_two.trans hr)
    have h₁ := ih hz
    have h₂ := ih (b.w282636 hW hr hz s)
    rw [pow_succ' (s + 1) j, mul_left_comm, mul_smul]
    rw [smul_comm] at h₂
    have t₀ : (s + 1) ^ j ≠ 0 := by positivity
    generalize (s + 1) ^ j = t at *
    generalize t • z = y at *
    have k₀ : (s + 1) ^ 2 * t ≠ 0 := by positivity
    obtain ⟨p, u, hu, e⟩ := b.v020430 s.add_one_ne_zero k₀ (-(s • l))
    obtain ⟨p', u', hu', e'⟩ := b.v020430 s.add_one_ne_zero k₀ l
    obtain ⟨c, hc, sum⟩ := b.w076282 hW s.add_one_ne_zero k₀ ![1, 1, 2 * s] ![(s + 1) • y, 0, 0]
      ![l, -(s • l) + ((s + 1) ^ 2 * t) • p, l + ((s + 1) ^ 2 * t) • p'] y (l + ((s + 1) * t) • (p + (2 * s) • p'))
      (by simp only [Fin.sum_univ_three, cons_val]; ring) (by simp only [Fin.sum_univ_three, cons_val]; module)
      (by simp only [Fin.sum_univ_three, cons_val]; module)
    have down (x) {m} (m') (e : m = (s + 1) • m') : w512159 W κ ((s + 1) * ((s + 1) ^ 2 * t)) x m =
        w512159 W κ ((s + 1) ^ 2 * t) x m' := by
      rw [e, w512159, mul_comm (s + 1), w414211 s.add_one_ne_zero, w512159]
    simp only [Fin.prod_univ_three, cons_val, pow_one, zero_sub, show (s + 1) • y - y = s • y by module] at sum
    have := mul_mem (mul_mem (w339712 sum ((ν ^ s ^ 2) ^ t ^ 2 * ν ^ t ^ 2 * (ν ^ t ^ 2) ^ (2 * s)) fun a => by
      rw [mul_div_assoc, ← div_mul_div_comm, ← div_mul_div_comm, ← div_pow,
        down _ (t • ((s + 1) • up a - (p + (2 * s) • p'))) (by module),
        down _ (t • ((s + 1) • (up a + p) - (p + (2 * s) • p')) - l) (by module),
        down _ (t • ((s + 1) • (up a + p') - (p + (2 * s) • p'))) (by module), w485437, w485437]
      exact mul_mem (hc a) (mul_mem (mul_mem (h₂ _) (h₁ _)) (pow_mem (h₁ _) _))) hu) (pow_mem hu' (2 * s))
    rw [eq_inv_of_mul_eq_one_left e, eq_inv_of_mul_eq_one_left e'] at this
    replace e := right_ne_zero_of_mul_eq_one e
    replace e' := right_ne_zero_of_mul_eq_one e'
    have w366876 := hz.1
    convert this using 1
    rw [inv_pow]
    field_simp
    ring

omit [IsLocalRing R] in
theorem v257294 (b : v377743 r W κ R) (hW : w421579 W) (hr : 2 ≤ r) (z) :
    ∃ l, w512159 W κ (r ^ 2) z l ≠ 0 := by
  have : IsLocalRing (⊤ : Subring ℂ) := Subring.topEquiv.symm.isLocalRing
  obtain ⟨a, ha⟩ := Function.ne_iff.1 (hW.w499379.v930846 hW (hW.w499379.v159054 hW z) hW.w202960 fun e => hW.w202960 (funext fun y =>
    by simpa [v159054, w714227] using congrFun e (y - z)))
  have w568087 : κ ≠ 0 := (b.2.2 0).2.2.elim fun _ k => left_ne_zero_of_mul k.1
  have one {y} (hy : w385834 W y ≠ 0) : v129616 ⊤ (w512159 W κ (r ^ 2) y) 1 := ⟨one_ne_zero, fun _ => trivial, 0,
    mul_ne_zero w568087 (by rwa [v422919, w488219, smul_zero, w540329]), trivial⟩
  obtain ⟨_, _, -, g, -⟩ := (b.mono le_top).w049130 hW hr
    (one (right_ne_zero_of_mul (right_ne_zero_of_mul ha))) (one (left_ne_zero_of_mul ha))
  exact add_sub_cancel_left a z ▸ g.2.2.imp fun _ k => k.1

end v377743

end w595962
