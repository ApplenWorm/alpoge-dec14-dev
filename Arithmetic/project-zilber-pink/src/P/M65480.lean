import P.M12611
import P.M04895

set_option autoImplicit false
noncomputable section
open w399838.F
namespace w581521.w747705.M
open Matrix Complex w581521.w063846 Metric Filter
open w810138 (w890648 w536605 w478944)

theorem v952775 {s b C n T : ℕ} (w277002 : 0 < b) (n0 : 0 < n) (h : (b * C * b) ^ n * T < s ^ n) :
    (b : ℝ) * (C * ((b : ℝ) * T ^ 2) ^ (1 / ((2 * n : ℕ) : ℝ))) < s := by
  refine lt_of_pow_lt_pow_left₀ (2 * n) s.cast_nonneg ?_
  rw [← mul_assoc, mul_pow, one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
  have : (b * C) ^ (2 * n) * (b * T ^ 2) ≤ ((b * C * b) ^ n * T) ^ 2 := by
    rw [mul_pow _ T, ← pow_mul', mul_pow _ b, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) b))
  exact_mod_cast this.trans_lt ((Nat.pow_lt_pow_left h two_ne_zero).trans_eq (pow_mul' _ _ _).symm)
theorem w788571 (w924829 : F.w311857) (w497427 : F.w973823) (w811016 : F.w753698) (al : w655437) (t0 : w460991) (t2 : w222011) : w559914 := by
  rintro D M κ _ θ 𝒯 M0 w654583 B b C δ n ⟨w277002, PP, c, pb, re, h⟩ n0 V cut r T S T1 hS hp hj
  classical
  have hV : w810138.F.v556251 D.X (w810138.F.w357546 θ) V := cut.v417229 subset_rfl
  replace t0 := t0 D M κ θ 𝒯 M0 w654583 B
  have sp : ∀ p ∈ D.X, ∀ q ∈ D.X, w478944 (θ p) (θ q) → w862013 D M q ⊆ w862013 D M p := fun p a q b e => by
    obtain ⟨u, w⟩ := (t0.2 p a).1.1
    obtain ⟨U, x, c, d⟩ := (t0.1 _).1 u
    exact (t0.2 q b).1.2 ⟨u, w418514 (d ▸ (al D M κ θ 𝒯 M0 w654583 B U x (w405687 c)).1.1) w b e⟩
  by_contra! hc
  have w074002 : (1 : ℝ) ≤ T := Nat.one_le_cast.2 T1
  have w747348 : (1 : ℝ) ≤ b := Nat.one_le_cast.2 w277002
  choose! q w087246 w105579 w358612 using fun p (u : p ∈ S) => show ∃ q, w478944 (θ p) (θ q) ∧ w862013 D M q = w862013 D M p ∧
      ∃ P ∈ PP, D.v035323 P c q by
    have a := w877770 hV (hS p u).1
    obtain ⟨γ, b, P, d, e⟩ := re p a
    have f := (B.sep _ a _ e.1).2 ⟨γ, b, rfl⟩
    exact ⟨_, f, (sp _ a _ e.1 f).antisymm (sp _ e.1 _ a (w203803 f)), P, d, e⟩
  choose! v w573381 using fun x (u : x ∈ S.image q) => show ∃ v : w427199 D.n ℤ, (x ∈ V ∧ D.sd x = r ∧ ∃ P ∈ PP, D.v035323 P c x) ∧
      (∀ i j, |(v i j : ℝ)| ≤ b * T ^ 2) ∧ ∃ U N, D.w668408 U x ∧ D.w457948 U x = D.sd x ∧ D.v547096 U N v by
    obtain ⟨p, u', rfl⟩ := Finset.mem_image.1 u
    replace u := u'
    obtain ⟨a1, a2, N, a3, w560602⟩ := hS p u
    obtain ⟨P, w747348, w583709⟩ := w358612 p u
    rw [← w105579 p u] at a2 w560602
    obtain ⟨U, c1, c2, w915672⟩ := ((t0.2 _ w583709.1).2.2 N).1 w560602
    obtain ⟨v, d1, d2⟩ := (h P w747348).1 U _ N w583709 (w405687 c1) w915672
    exact ⟨v, ⟨w418514 hV a1 w583709.1 (w087246 p u), (t0.2 _ w583709.1).2.1.symm.trans a2, P, w747348, w583709⟩,
      fun i j => (d1 i j).trans (by gcongr), U, N, c1, c2, w915672.1, d2⟩
  obtain ⟨P, hP, ha⟩ := Finset.exists_lt_of_sum_lt (s := PP) (f := fun _ => C δ (2 * n) * ((b : ℝ) * T ^ 2) ^ (1 / ((2 * n : ℕ) : ℝ)))
    (g := fun P => (((S.image q).filter (D.v035323 P c)).card : ℝ)) (by
      rw [Finset.sum_const, nsmul_eq_mul]
      refine ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 pb) (by positivity)).trans_lt (v952775 w277002 n0 hc)).trans_le ?_
      rw [← Finset.card_image_of_injOn (f := q) fun p u p' u' e => hp p u p' u' (by
        obtain ⟨s, a, b⟩ := w087246 p u
        obtain ⟨s', a', b'⟩ := w203803 (w087246 p' u')
        exact ⟨s' * s, mul_ne_zero a' a, by rw [b', ← e, b, smul_smul]⟩)]
      exact_mod_cast (Finset.card_le_card fun x u => Finset.mem_biUnion.2 ((w573381 x u).1.2.2.imp fun a w =>
        ⟨w.1, Finset.mem_filter.2 ⟨u, w.2⟩⟩)).trans Finset.card_biUnion_le)
  obtain ⟨x, x1, x', w838305, y, w, w223984, y2, rfl, w501625, w822701, w372155⟩ := (h P hP).2 δ (2 * n) V (by omega) cut _ _ v (by nlinarith) (fun x u => by
    obtain ⟨a1, a2, U, N, a3, -, w560602⟩ := w573381 x (Finset.mem_filter.1 u).1
    exact ⟨a1.1, (Finset.mem_filter.1 u).2, ((w924829 D U x (w405687 a3)).2.2.2.2.2.2.2.2 N _ w560602 x a3.1).2 (w405687 a3), a2⟩) ha
  replace x1 := (Finset.mem_filter.1 x1).1
  obtain ⟨a1, -, U, N, a3, w560602, w531508⟩ := w573381 x' (Finset.mem_filter.1 w838305).1
  have w277002 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have w747348 := w784722 w924829 w497427 a3 (((w924829 D U _ (w405687 a3)).2.2.2.2.2.2.2.2 N _ w531508 _ (w223984.2.1 0 w277002)).1 (w501625 ▸ (w372155 0 w277002).2))
  obtain ⟨W, w630743, w367541, w030712⟩ := t2 D M κ θ 𝒯 M0 w654583 B V U N _ y w hV w223984 y2 w822701 w501625 w531508 (((w811016 D U _).1 a3).1 _ w747348)
    (((w497427 D U _ (w405687 a3)).1 _ w747348).2.trans (w560602.trans (a1.2.1.trans (w573381 _ x1).1.2.1.symm))) w372155
  obtain ⟨p, u, e⟩ := Finset.mem_image.1 x1
  rw [← e] at w367541 w030712
  exact hj p u ⟨W, w630743, w418514 w630743.1 w367541 (w877770 hV (hS p u).1) (w203803 (w087246 p u)), w105579 p u ▸ w030712⟩

end w581521.w747705.M
