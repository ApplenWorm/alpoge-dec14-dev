module

public import P.M29847
import P.M88110
import P.M76341
import P.M07097
import P.M74262
import P.M72865
import P.M78848
import P.M71103
import P.M17602
import P.M31527
import P.M10674
import P.M87874
import P.M96269

@[expose] public section

noncomputable section

namespace w920300.w403676

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466 MeasureTheory

private theorem w273490 {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} {k : ℕ}
    (D : w904492.v999155 M k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ}
    (hz : w327685 z R) (w181890 : 1 ≤ D.w492462) :
    ∑ e ∈ Finset.range (2 * D.w492462), (D.w629235 (e + 1)).w625229 g z R = D.v565840.w625229 g z R + D.w492462 * z.v463997 := by
  set f : ℝ → ℝ := fun a => (D.v565840.step a).w625229 g z R - if a < 0 then z.v463997 else 0 with hf
  have hint : Integrable f :=
    w043232.w855786 D.v565840 (fun b => b.w625229 g z R)
      (by
        show (w657597.const (⊥ : M.Sub Unit)).w625229 g z R = 0
        rw [w043232.w968896 hg hz]; exact w925553.w510089 _)
      (by
        show (w657597.const (⊤ : M.Sub Unit)).w625229 g z R = z.v463997
        rw [w043232.w968896 hg hz]; exact w560912.w259590 _)
  have w406342 : (1 : ℝ) ≤ D.w492462 := by exact_mod_cast w181890
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((D.w492462 : ℝ) - j - 1) (D.w492462 - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * D.w492462)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    simp only [hs, Set.mem_Ioc] at hx hy
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
  have hidx : ∀ j a, a ∈ s j → D.v498322 a = j + 1 := by
    intro j a ha
    simp only [hs, Set.mem_Ioc] at ha
    have hc : ⌈a⌉ = (D.w492462 : ℤ) - j := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith [ha.1, ha.2]
    simp only [w904492.v999155.v498322, hc]; omega
  have hae : ∀ᵐ a : ℝ, a ≠ 0 := by
    rw [ae_iff]; simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]; exact measure_singleton 0
  have w107972 : ∀ j, ∫ a in s j, f a = (D.w629235 (j + 1)).w625229 g z R - if D.w492462 ≤ j then z.v463997 else 0 := by
    intro j
    rw [setIntegral_congr_ae measurableSet_Ioc
      (g := fun _ => (D.w629235 (j + 1)).w625229 g z R - if D.w492462 ≤ j then z.v463997 else 0) ?_]
    · simp [setIntegral_const, Real.volume_real_Ioc]
    · filter_upwards [hae] with a ha0 ha
      have ha' := ha
      simp only [hs, Set.mem_Ioc] at ha'
      simp only [hf]
      rw [show D.v565840.step a = D.w629235 (D.v498322 a) from rfl, hidx j a ha]
      by_cases hj : D.w492462 ≤ j
      · have : (D.w492462 : ℝ) ≤ j := by exact_mod_cast hj
        rw [if_pos (lt_of_le_of_ne (by    linarith [ha'.2]) ha0), if_pos hj]
      · have : (j : ℝ) + 1 ≤ D.w492462 := by exact_mod_cast (Nat.lt_of_not_le hj)
        rw [if_neg (by linarith [ha'.1]),     if_neg hj]
  have hout : ∀ a, a ∉ ⋃ j ∈ Finset.range (2 * D.w492462), s j → f a = 0 := by
    intro a ha
    simp only [Set.mem_iUnion, Finset.mem_range, not_exists, not_and] at ha
    simp only [hf]
    rw [show D.v565840.step a = D.w629235 (D.v498322 a) from rfl]
    by_cases hlo : a ≤ -(D.w492462 : ℝ)
    · have hc : ⌈a⌉ ≤ -(D.w492462 : ℤ) := Int.ceil_le.2 (by push_cast; exact hlo)
      have he : 2 * D.w492462 < D.v498322 a := by simp only [w904492.v999155.v498322]; omega
      rw [w043232.w759288 D he, w043232.w968896 hg hz, w560912.w259590,
        if_pos (by linarith), sub_self]
    · by_cases hhi : (D.w492462 : ℝ) < a
      · have hc : (D.w492462 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast hhi)
        have he : D.v498322 a = 0 := by simp only [w904492.v999155.v498322]; omega
        rw [he, w043232.w155779 D, w043232.w968896 hg hz, w925553.w510089,
          if_neg (by linarith), sub_self]
      · exfalso
        rw [not_le] at hlo
        rw [not_lt] at hhi
        have hc1 : -(D.w492462 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by push_cast; exact hlo)
        have w009678 : ⌈a⌉ ≤ (D.w492462 : ℤ) := Int.ceil_le.2 (by exact_mod_cast hhi)
        have w261566 : (((D.w492462 : ℤ) - ⌈a⌉).toNat : ℤ) = D.w492462 - ⌈a⌉ := by omega
        have w693883 : ((((D.w492462 : ℤ) - ⌈a⌉).toNat : ℕ) : ℝ) = D.w492462 - ⌈a⌉ := by exact_mod_cast w261566
        apply ha (((D.w492462 : ℤ) - ⌈a⌉).toNat) (by omega)
        simp only [hs, Set.mem_Ioc]
        rw [w693883]
        constructor
        · linarith [Int.ceil_lt_add_one a]
        · linarith [Int.le_ceil a]
  have hU : ∫ a in ⋃ j ∈ Finset.range (2 * D.w492462), s j, f a = ∫ a, f a :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hout
  have hsplit : ∫ a in ⋃ j ∈ Finset.range (2 * D.w492462), s j, f a =
      ∑ j ∈ Finset.range (2 * D.w492462), ∫ a in s j, f a :=
    integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn
  have w810971 : ∑ j ∈ Finset.range (2 * D.w492462), (if D.w492462 ≤ j then z.v463997 else 0) = D.w492462 * z.v463997 := by
    rw [two_mul, Finset.sum_range_add,
      Finset.sum_eq_zero fun j hj => if_neg (by rw [Finset.mem_range] at hj; omega)]
    simp
  have w137697 : D.v565840.w625229 g z R = ∫ a, f a := rfl
  rw [w137697, ← hU, hsplit, Finset.sum_congr rfl fun j _ => w107972 j, Finset.sum_sub_distrib, w810971]
  ring

namespace w831772

variable {A : v746865} {k : ℕ} (F : w831772 A k)

def w927159 (v : Fin k) (n : ℕ) : ℝ :=
  F.w669257 * (F.E.w629235 ((k * (2 * F.w669257)) - n)).v857391 + (F.E.w629235 ((k * (2 * F.w669257)) - n)).w625229 (F.E.g v) (F.E.z v) F.w669257

private theorem w712040 : F.E.w492462 = k * F.w669257 := by
  simp only [w904492.v999155.w492462, F.w282092, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private theorem w769312 (v : Fin k) : w327685 (F.E.z v) F.w669257 := by
  have h := F.E.int v
  rwa [F.w282092 v] at h

private theorem w890710 : w357961.v296260 (A.M.Sub Unit) = 1 := by
  rw [w322504.w948958]; exact A.mass

private theorem w838332 (v : Fin k) : ((F.node v : ℚ), (1 : ℚ)) ≠ 0 :=
  fun h => one_ne_zero (congrArg Prod.snd h)

theorem w263417 (v : Fin k) (n : ℕ) : 0 ≤ F.w927159 v n := by
  have h := w322504.w847496 (M := A.M)
    ((F.E.w629235 ((k * (2 * F.w669257)) - n)).w324956 (F.E.g v) (2 * F.w669257) ⊓ w022620 (F.E.z v) F.w669257)
  simp only [w927159, w657597.w625229]
  linarith

theorem w088193 (v : Fin k) :
    ∑ n : Fin (k * (2 * F.w669257)), F.w927159 v n ≤ w530770 (F.w846178 v) ((F.E.v565840.v892529 ((F.node v : ℚ), 1)).v933416 F.E.w492462) := by
  have w181890 := w712040 F
  have w221479 : 1 ≤ F.E.w492462 := by rw [w181890]; have := F.two_le; have := F.w992836; nlinarith
  have hN : k * (2 * F.w669257) = 2 * F.E.w492462 := by rw [w181890]; ring
  have hz := w769312 F v
  have hg : (F.E.g v).det ≠ 0 := F.E.det v
  set G : ℕ → ℝ := fun e => (F.w669257 : ℝ) * (F.E.w629235 e).v857391 + (F.E.w629235 e).w625229 (F.E.g v) (F.E.z v) F.w669257
    with hG
  have w795422 : ∑ n : Fin (k * (2 * F.w669257)), F.w927159 v n = ∑ e ∈ Finset.range (2 * F.E.w492462), G (e + 1) := by
    rw [Fin.sum_univ_eq_sum_range (F.w927159 v), ← hN,
      ← Finset.sum_range_reflect (fun e => G (e + 1)) (k * (2 * F.w669257))]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    show F.w927159 v j = G (k * (2 * F.w669257) - 1 - j + 1)
    rw [show k * (2 * F.w669257) - 1 - j + 1 = k * (2 * F.w669257) - j by omega]
    rfl
  have hrk : ∑ e ∈ Finset.range (2 * F.E.w492462), (F.E.w629235 (e + 1)).v857391 = F.E.w492462 + ∑ w, (F.E.z w).v463997 := by
    simp only [w904492.v999155.w541162]; exact w357961.w645948.w772897 F.E
  have hcon := w273490 F.E.tov999155 hg hz w221479
  have w167635 : (-(F.E.g v 0 1), F.E.g v 0 0) = ((F.node v : ℚ), (1 : ℚ)) := by
    rw [F.E.cast v, F.w448376 v]; simp [w320320, w837720]
  have w108786 := (w904492.w072233 hg F.E.v565840 (F.E.z v) F.w669257 hz).2
  rw [w167635] at w108786
  have w850081 := w904492.v999155.w818702 F.E.tov999155 (w838332 F v)
  rw [w795422]
  simp only [hG, Finset.sum_add_distrib, ← Finset.mul_sum, hrk, hcon]
  unfold w846178
  rw [w560912.w129695, w560912.w744319, w560912.w669734, w850081, w890710]
  linarith

theorem w102367 (v : Fin k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    w530770 (F.w846178 v) ((F.E.v565840.v892529 ((F.node v : ℚ), 1)).v933416 F.E.w492462) ≤
             w225675 (F.w846178 v) * w225675 ((F.E.v565840.v892529 p).v933416 F.E.w492462) ∧
      w530770 (F.w846178 v) ((F.E.v565840.v892529 ((F.node v : ℚ), 1)).v933416 F.E.w492462) ≤ (2 * F.w669257 : ℕ) * ((k * (2 * F.w669257)) : ℕ) := by
  have w181890 := w712040 F
  have hz := w769312 F v
  have hp0 := w838332 F v
  have hnn : ∀ x : A.M.F, 0 ≤ w225675 x := fun x => dist_nonneg
  have hsq : ∀ (y : A.M.F) (c : ℝ), w225675 (y.v933416 c) ^ 2 = w225675 y ^ 2 + 2 * c * y.v463997 + c ^ 2 := by
    intro y c
    rw [← w903466.w206583, ← w903466.w206583, w560912.w129695, w560912.w744319, w560912.w669734,
      w890710]
    ring
  have w658205 : ∀ x b : ℝ, 0 ≤ x → 0 ≤ b → x ^ 2 ≤ b ^ 2 → x ≤ b := fun x b hx hb h => by nlinarith
  set w085608 := F.E.v565840.v892529 ((F.node v : ℚ), 1) with w029106
  have w143865 : w225675 w085608 ^ 2 = w225675 (F.E.v565840.v892529 p) ^ 2 := by
    rw [← F.E.v565840.w439138 hp0, ← F.E.v565840.w439138 hp]
  have hm0 : w085608.v463997 = (F.E.v565840.v892529 p).v463997 := by
    rw [w904492.v999155.w818702 F.E.tov999155 hp0, w904492.v999155.w818702 F.E.tov999155 hp]
  have w254702 : w225675 (w085608.v933416 F.E.w492462) = w225675 ((F.E.v565840.v892529 p).v933416 F.E.w492462) := by
    rw [← Real.sqrt_sq (hnn (w085608.v933416 F.E.w492462)), ← Real.sqrt_sq (hnn ((F.E.v565840.v892529 p).v933416 F.E.w492462)),
      hsq, hsq, w143865, hm0]
  have hip : w530770 (F.w846178 v) (w085608.v933416 F.E.w492462) ≤ w225675 (F.w846178 v) * w225675 (w085608.v933416 F.E.w492462) :=
    (le_abs_self _).trans (w903466.w248048 _ _)
  refine ⟨by rw [← w254702]; exact hip, ?_⟩
  have w221876 : (0 : ℝ) ≤ F.w669257 := Nat.cast_nonneg _
  have w835017 : (0 : ℝ) ≤ F.E.w492462 := Nat.cast_nonneg _
  have w922698 := w339620.w847700 hz
  have hz2 := abs_le.1 (w339620.w491130 hz)
  have hf := w904492.v999155.w093978 F.E.tov999155 hp0
  rw [← w029106] at hf
  have hf1 := w339620.w847700 hf
  have hf2 := abs_le.1 (w339620.w491130 hf)
  have hzs : w225675 (F.w846178 v) ≤ 2 * F.w669257 := by
    refine w658205 _ _ (hnn _) (by positivity) ?_
    rw [show F.w846178 v = (F.E.z v).v933416 F.w669257 from rfl, hsq]
    nlinarith [mul_le_mul w922698 w922698 (hnn _) w221876, mul_le_mul_of_nonneg_left hz2.2 w221876]
  have w596599 : w225675 (w085608.v933416 F.E.w492462) ≤ 2 * F.E.w492462 := by
    refine w658205 _ _ (hnn _) (by positivity) ?_
    rw [hsq]
    nlinarith [mul_le_mul hf1 hf1 (hnn _) w835017, mul_le_mul_of_nonneg_left hf2.2 w835017]
  calc w530770 (F.w846178 v) (w085608.v933416 F.E.w492462) ≤ w225675 (F.w846178 v) * w225675 (w085608.v933416 F.E.w492462) := hip
    _ ≤ (2 * F.w669257) * (2 * F.E.w492462) := mul_le_mul hzs w596599 (hnn _) (by positivity)
    _ = ((2 * F.w669257 : ℕ) : ℝ) * ((k * (2 * F.w669257) : ℕ) : ℝ) := by rw [w181890]; push_cast; ring

end w831772

end w920300.w403676
