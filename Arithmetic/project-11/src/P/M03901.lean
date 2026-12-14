import P.M46214
import P.M44118

open MvPolynomial

namespace w403962.w233010.w854193
open w439130
open w357961.w560388.w846893

private theorem w636162 {ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (m : ℕ) (z : ι → ℤ)
    (f : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) (w664217 p K z) (w199037 p _ K f) = aeval (fun l => (z l : K) ^ p ^ m) f := by
  have h : (ev K (fun _ : ι => m + 1) (w664217 p K z)).comp (w199037 p _ K) = aeval
      (fun l => (z l : K) ^ p ^ m) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, w199037, aeval_X, aeval_X, map_pow, Nat.add_sub_cancel]
    congr 1
    simp only [w317477, WittVector.coeff_mk, Nat.zero_lt_succ, ↓reduceDIte]
    exact (w695311 (w664217 p K z) _).trans (w657135 z l)
  exact DFunLike.congr_fun h f

private theorem w986210 (hS : w881079) (hT : w177155) (w743437 : w747859)
    {j r m D N κ k B a b c : ℕ} (hj : 0 < j) (hr : 0 < r) (hm : 1 ≤ m) (hDN : 2 * D ≤ N)
        (hG : w551207 j r m D N)
    (hk : w391297 r N κ ≤ k) (hB : 2 ≤ B) (hC : w838412 r m D N κ)
    (w170365 : v285448 (w937576 r) (Fin 3) (w877358 r) (m + 1) 2 k B B)
    (ha : 0 < a) (hab : a ≤ b) (w734129 : a.Coprime b) (hc : a + b = c) (hBc : (B : ℝ) ≤ Real.log c)
    (w062432 : Real.log (w351061.w856042 (a * b * c)) ≤ (1 - 1 / j) * Real.log c) : False := by
  have hL : 2 ≤ Real.log c := le_trans (by exact_mod_cast hB) hBc
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have w148024 : 4 ≤ c := by
    have h1 : Real.exp 2 ≤ c := by
      rw [← Real.exp_log hc0]
      exact Real.exp_le_exp.2 hL
    have h2 : (2 : ℝ) + 1 < Real.exp 2 := Real.add_one_lt_exp (by norm_num)
    have h3 : (3 : ℝ) < c := by linarith
    have h4 : 3 < c := by exact_mod_cast h3
    omega
  obtain ⟨z, τ, hza, hzb, hτ, hrel, hst⟩ := hT j r m D N κ k a b c hj hr hDN hG hk ha hab
      w734129 hc w148024 w062432
  have w578897 : r ^ 2 + 1 ≤ k := by
    have h1 : r ^ 2 + 1 ≤ (r + 2) ^ 3 := by nlinarith [Nat.zero_le r]
    have h2 : (r + 2) ^ 3 ≤ (r + 2) ^ 3 * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    unfold w391297 at hk
    linarith
  have w942730 : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (Nat.le_add_left 1 _) w578897
  have w285604 := hS r k B (4 * Real.log c) w578897 (by linarith)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hbc : (b : ℝ) ≤ c := by exact_mod_cast (show b ≤ c by omega)
  have w646646 : ((b : ℤ) * c) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show b ≠ 0 by omega)) (by exact_mod_cast (show c ≠ 0 by omega))
  have w840199 : w439130.v023688 ((b : ℤ) * c) ≤ k * (4 * Real.log c) := by
    have e : max 1 |(((b : ℤ) * c : ℤ) : ℝ)| = (b : ℝ) * c := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact max_eq_right (by nlinarith)
    have hlb : Real.log b ≤ Real.log c := Real.log_le_log (by linarith) hbc
    unfold w439130.v023688
    rw [e, Real.log_mul (by positivity) (by positivity)]
    nlinarith
  obtain ⟨p, hp, w729626, hkp, hF⟩ := w170365 (4 * Real.log c) z (v748800 r) (v485645 r)
      (v495401 r m D κ) τ
    (w911179 D N κ τ) ((b : ℤ) * c) (by linarith) (fun l => ⟨(hτ l).2.1, (hτ l).2.2⟩)
    (fun i => ⟨w285604.1 i, hrel i⟩)
    (fun s hs => by
      obtain ⟨h1, h2, h3, h4⟩ := hst s hs
      exact ⟨fun f => ⟨w285604.2 s f, (h1 f).1, (h1 f).2.1, by linarith [(h1 f).2.2]⟩, h2, h3, h4⟩)
    w646646 w840199
  have hK := w743437 p r m D N κ k τ hC hm hDN hk hkp (fun l => ⟨(hτ l).1, (hτ l).2.2⟩)
  have h0 := hF _ hK
  rw [w636162] at h0
  simp only [map_pow, map_mul, map_add, aeval_X, hza, hzb] at h0
  have hpb : ¬ (p : ℤ) ∣ b := fun h => w729626 (dvd_mul_of_dvd_left h _)
  have hpc : ¬ (p : ℤ) ∣ c := fun h => w729626 (dvd_mul_of_dvd_right h _)
  have w791419 : ((b : ℤ) : w357961.w080701.w702044 p) ≠ 0 := mt
      (CharP.intCast_eq_zero_iff (w357961.w080701.w702044 p) p _).1 hpb
  have w982931 : ((a : ℤ) : w357961.w080701.w702044 p) ^ p ^ m +
      ((b : ℤ) : w357961.w080701.w702044 p) ^ p ^ m ≠ 0 := by
    have e : (a : ℤ) + b = c := by exact_mod_cast hc
    rw [← add_pow_char_pow, ← Int.cast_add, e]
    exact pow_ne_zero _ (mt (CharP.intCast_eq_zero_iff (w357961.w080701.w702044 p) p _).1 hpc)
  exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ w791419) w982931) h0

theorem w378110 : w001040 := by
  intro hS hT w743437 j r m D N κ k B hj hr hm hDN hG hk hB hC w170365 a b c ha hb w734129 hc hBc
  by_contra w306385
  have w062432 := not_lt.1 w306385
  rcases le_total a b with hab | hba
  · exact w986210 hS hT w743437 hj hr hm hDN hG hk hB hC w170365 ha hab w734129 hc hBc w062432
  · refine w986210 hS hT w743437 hj hr hm hDN hG hk hB hC w170365 hb hba w734129.symm (by omega) hBc ?_
    rwa [mul_comm b a]

end w403962.w233010.w854193
