module
public import P.M19231
public import P.M86919
public import P.M33268

@[expose] public section

noncomputable section

open NumberField Polynomial
open w439130.V.w618655
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : w767388 G) {i b : ℕ}
include hG

theorem w633855 {p : F[X]} {r : ℕ} (hr : r ≤ G^[i] b) (hp : (w438057 F J).v185148.size p ≤ G^[i] b) :
    (w438057 F J).v185148.size (w038230 r p) ≤ G^[i + 8] b := by
  unfold w038230
  have hc : (w438057 F J).size p.leadingCoeff⁻¹ ≤ G^[i + 1] b := by
    rw [w190876]
    exact (w438057 F J).w940624 hG hp _
  have h1 : (w438057 F J).v185148.size (p * C p.leadingCoeff⁻¹) ≤ G^[i + 2] b :=
    (w438057 F J).v185148.v904578 hG (hG.up hp (by omega)) ((w438057 F J).w655083 hG hc)
  have h2 : (w438057 F J).v185148.size ((X : F[X]) ^ (r - p.natDegree)) ≤ G^[i + 2] b :=
    (w438057 F J).v185148.v049081 hG ((w438057 F J).w610292 hG)
      (hG.up ((Nat.sub_le _ _).trans hr) (by omega))
  exact hG.up ((w438057 F J).v185148.v904578 hG h2 h1) (by omega)

theorem w431809 {p q D : F[X]} (hD : D ≠ 0) (h : q * D = p)
    (hp : (w438057 F J).v185148.size p ≤ G^[i] b) (hD' : (w438057 F J).v185148.size D ≤ G^[i] b) :
    (w438057 F J).v185148.size q ≤ G^[i + 16] b := by
  have w295639 := monic_mul_leadingCoeff_inv hD
  have hq : q = (p * C D.leadingCoeff⁻¹) /ₘ (D * C D.leadingCoeff⁻¹) := by
    rw [← h, mul_assoc, mul_comm q, mul_divByMonic_cancel_left q w295639]
  have hc : (w438057 F J).size D.leadingCoeff⁻¹ ≤ G^[i + 1] b := by
    rw [w190876]
    exact (w438057 F J).w940624 hG hD' _
  have h1 : (w438057 F J).v185148.size (p * C D.leadingCoeff⁻¹) ≤ G^[i + 2] b :=
    (w438057 F J).v185148.v904578 hG (hG.up hp (by omega)) ((w438057 F J).w655083 hG hc)
  have h2 : (w438057 F J).v185148.size (D * C D.leadingCoeff⁻¹) ≤ G^[i + 2] b :=
    (w438057 F J).v185148.v904578 hG (hG.up hD' (by omega)) ((w438057 F J).w655083 hG hc)
  rw [hq]
  exact hG.up ((w438057 F J).w200248 hG h1 h2) (by omega)

theorem w947560 {m n a : F[X]} (hm : m.Monic) (w795580 : a.degree < m.degree) (h : m ∣ 1 - a * n)
    (hm' : (w438057 F J).v185148.size m ≤ G^[i] b) (hn : (w438057 F J).v185148.size n ≤ G^[i] b) :
    (w438057 F J).v185148.size a ≤ G^[i + 16] b := by
  by_cases hd : m.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hm hd, degree_one] at w795580
    have ha : a = 0 := by
      by_contra ha
      exact absurd (zero_le_degree_iff.mpr ha) (not_le.mpr w795580)
    rw [ha]
    exact (w438057 F J).v185148.v827238 hG
  obtain ⟨k, hk⟩ := h
  have hcop : IsCoprime m n := ⟨k, a, by linear_combination -hk⟩
  obtain ⟨u, v, -, w573381, huv, -, hvs⟩ := (w438057 F J).w677506 hG hm' hn
    ((w438057 F J).v951357 hG hm') ((w438057 F J).v951357 hG hn) le_rfl le_rfl (Or.inl hd)
  have hres : resultant m n m.natDegree n.natDegree ≠ 0 := resultant_ne_zero m n hcop
  set r := resultant m n m.natDegree n.natDegree with hr
  have w227885 : C r⁻¹ * C r = 1 := by rw [← C_mul, inv_mul_cancel₀ hres, C_1]
  have hw : m ∣ (a - C r⁻¹ * v) * n :=
    ⟨-k + C r⁻¹ * u, by linear_combination -hk - C r⁻¹ * huv - w227885⟩
  have w959680 : (a - C r⁻¹ * v).degree < m.degree := by
    refine (degree_sub_le _ _).trans_lt (max_lt w795580 ?_)
    rw [degree_C_mul (inv_ne_zero hres), degree_eq_natDegree hm.ne_zero]
    exact w573381
  have ha : a = C r⁻¹ * v :=
    sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt (hcop.dvd_of_dvd_mul_right hw) w959680)
  have hrs : (w438057 F J).size r⁻¹ ≤ G^[i + 9] b := by
    rw [w190876]
    exact hG.up ((w438057 F J).w014122 hG hm' hn ((w438057 F J).v951357 hG hm')
      ((w438057 F J).v951357 hG hn)) (by omega)
  rw [ha]
  exact hG.up ((w438057 F J).v185148.v904578 hG ((w438057 F J).w655083 hG hrs) hvs) (by omega)

end w439130.w250134
