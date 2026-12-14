import P.M74363
import P.M12005
import P.M48609
import P.M44545
import P.M90761
import P.M89004
import P.M67484

noncomputable section
namespace w439130.w660845
open NumberField Polynomial w768123
open w357961.w080701 (w702044)

namespace w647871

theorem w867274 {K : Type} [CommRing K] {a N : ℕ} {G : K[X][X]} (hG : v088177 a N G) : D.w759515 N (a * N) G :=
  ⟨hG.deg.le, fun i => (hG.wt i).trans (Nat.mul_le_mul_left a (Nat.sub_le N i))⟩

theorem w009386 {K : Type} [Field K] {a N : ℕ} {G : K[X][X]} (hG : v088177 a N G) : D.w654877 a ((a * N : ℕ) : ℤ) G := by
  intro i hi
  have w999028 : i ≤ N := by
    by_contra h
    exact hi (coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega))
  have h1 := hG.wt i
  have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel w999028]
  have h3 : (G.coeff i).natDegree + a * i ≤ a * N := by omega
  exact_mod_cast h3

theorem w234677 {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    D.w450743 a N d ≤ (30 * a * N ^ 2 * d) ^ 10 := by
  have hw : 1 ≤ a * N ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
  have w226332 : N ≤ a * N ^ 2 := hNN.trans (Nat.le_mul_of_pos_left _ (by omega))
  have haN : a * N ≤ a * N ^ 2 := Nat.mul_le_mul_left a hNN
  have w781814 : N ^ 2 ≤ a * N ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have w580543 : 1 ≤ a * N := Nat.mul_pos (by omega) (by omega)
  have e1 : N - 1 + 1 = N := by omega
  have hS : D.w392837 a N ≤ 65536 * (a * N ^ 2) ^ 5 := by
    calc D.w392837 a N = 64 * (N + 1) ^ 6 * (a * N + 1) ^ 4 := rfl
      _ ≤ 64 * (2 * N) ^ 6 * (2 * (a * N)) ^ 4 := by gcongr <;> omega
      _ = 65536 * ((a * N ^ 2) ^ 4 * N ^ 2) := by ring
      _ ≤ 65536 * ((a * N ^ 2) ^ 4 * (a * N ^ 2)) := by gcongr
      _ = 65536 * (a * N ^ 2) ^ 5 := by ring
  have hR : D.w561450 a N ≤ 11 * (a * N ^ 2) := by
    unfold D.w561450; rw [e1]; nlinarith
  have w047883 : D.w843190 a N ≤ 4 * (a * N ^ 2) := by
    unfold D.w843190; rw [e1]; nlinarith
  have hA : (3 * N + 1) * (3 * a * N + 1) ≤ 16 * (a * N ^ 2) := by nlinarith
  have hB : (2 * N + 1) * (2 * a * N + 1) ≤ 9 * (a * N ^ 2) := by nlinarith
  have w329988 : a * N ^ 2 ≤ (a * N ^ 2) ^ 5 := Nat.le_self_pow (by norm_num) _
  have w278544 : 1 ≤ (a * N ^ 2) ^ 5 := Nat.one_le_pow _ _ hw
  calc D.w450743 a N d
      = d * ((3 * N + 1) * (3 * a * N + 1) + D.w561450 a N) *
          (D.w392837 a N + (3 * N + 1) * (3 * a * N + 1) + D.w561450 a N + 3) +
        d * ((2 * N + 1) * (2 * a * N + 1) + D.w843190 a N) *
          (D.w392837 a N + (2 * N + 1) * (2 * a * N + 1) + D.w843190 a N + 3) := rfl
    _ ≤ d * (27 * (a * N ^ 2)) * (65566 * (a * N ^ 2) ^ 5) +
        d * (13 * (a * N ^ 2)) * (65552 * (a * N ^ 2) ^ 5) :=
      add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left d (by omega)) (by omega))
        (Nat.mul_le_mul (Nat.mul_le_mul_left d (by omega)) (by omega))
    _ = 2622458 * (d * (a * N ^ 2) ^ 6) := by ring
    _ ≤ 30 ^ 10 * (d ^ 10 * (a * N ^ 2) ^ 10) :=
      Nat.mul_le_mul (by norm_num) (Nat.mul_le_mul (Nat.le_self_pow (by norm_num) d) (Nat.pow_le_pow_right hw (by norm_num)))
    _ = (30 * a * N ^ 2 * d) ^ 10 := by ring

end w647871

open w647871 in
theorem w298239 : w647871 := by
  have h0 := D.w198499
  have hp := D.w133196
  intro a N d F _ _ w452882 Λ hd ha hN w498175 hB hirr
  have hΛ : 0 ≤ Λ := hB.v479103
  have hN1 : 1 ≤ N := by omega
  have hC : 1 ≤ D.w392837 a N := Nat.succ_le_of_lt (by unfold D.w392837; positivity)
  have hl : 0 ≤ 2 * Λ + Real.log (D.w392837 a N) := by
    have := Real.log_nonneg (by exact_mod_cast hC : (1 : ℝ) ≤ D.w392837 a N); linarith
  have w107109 : D.w710569 (w768123.w475112 a N w452882) = w452882 := w945620 w498175.deg.le w498175.wt
  obtain ⟨w628797, w201918⟩ := D.w881104 a N F (w768123.w475112 a N w452882) Λ hΛ (w277704 w498175) (hB.w475112 a N)
  rw [w107109] at w628797 w201918
  obtain ⟨w126865, w683021, w533960, w625679⟩ := D.w864435 d F hd _ _ (D.w343343 a N w452882) _ hl w628797
  obtain ⟨w334846, w352820, w517069, w842186⟩ := D.w864435 d F hd _ _ (D.w477402 a N w452882) _ hl w201918
  have w927910 := w498175.map (algebraMap (𝓞 F) F)
  obtain ⟨w367873, w638925⟩ := h0 D.w693549 F N (up w452882) w927910.monic w927910.deg hN1 hirr
  obtain ⟨w254865, -, w328797, -⟩ := D.w560150 a N (𝓞 F) w452882 F (algebraMap (𝓞 F) F) hN1 (w867274 w927910)
  have w407006 := w254865 fun u w hu _ hR => w367873 u w hu.1 hR
  have w315194 := w328797 fun x y _ hy hxy => w638925 x y (lt_of_le_of_lt hy.1 (by omega)) hxy
  refine ⟨w126865 * w334846, mul_ne_zero w683021 w352820, ?_, ?_⟩
  · calc v023688 (w126865 * w334846) ≤ v023688 w126865 + v023688 w334846 := v896959.w291279 _ _
      _ ≤ _ := add_le_add (w533960.trans (D.w692637 _ _ _ _ Λ hΛ hC))
          (w517069.trans (D.w692637 _ _ _ _ Λ hΛ hC))
      _ = (D.w450743 a N d : ℝ) * (1 + Λ) := by unfold D.w450743; push_cast; ring
      _ ≤ v929462 a N d ^ 10 * (1 + Λ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          unfold v929462
          exact_mod_cast w234677 ha hN
  · intro p _ φ w772245 w291740
    have w152082 : ∀ E : ℤ, ¬ (p : ℤ) ∣ E → (E : w702044 p) ≠ 0 := fun E hE h =>
      hE ((CharP.intCast_eq_zero_iff (w702044 p) p E).mp h)
    have rR := w625679 (w702044 p) φ (w152082 w126865 fun h => w772245 (dvd_mul_of_dvd_left h w334846))
    have w810203 := w842186 (w702044 p) φ (w152082 w334846 fun h => w772245 (dvd_mul_of_dvd_right h w126865))
    have w268925 := w498175.map φ
    obtain ⟨-, w378348, -, w286958⟩ := D.w560150 a N (𝓞 F) w452882 (w702044 p) φ hN1 (w867274 w268925)
    by_contra hni
    rw [w268925.monic.irreducible_iff_natDegree] at hni
    push Not at hni
    obtain ⟨f, g, hf, hg, hfg, w029106, hg0⟩ := hni fun h1 => by
      have := w268925.deg; rw [h1, natDegree_one] at this; omega
    obtain ⟨w229887, w869464⟩ := hp D.w202688 (w702044 p) p a N _ f g hfg.symm hf hg (by omega) (by omega)
      w268925.deg w291740 (w009386 w268925)
    rcases w869464 with ⟨u, w, hu, hw', hR, w713276⟩ | ⟨x, y, hx, hy, hxy, w713276⟩
    · have := w378348 w229887 u w hu hw' hR w713276; omega
    · have := w286958 x y hx hy hxy w713276; omega

end w439130.w660845
