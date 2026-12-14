import P.M32193
import P.M70215
import P.M86499
import P.M39810
import P.M79145
import P.M63142

noncomputable section
namespace w403962
open w357961 w357961.w075803 w357961.w075803.w700974 w903466

def w999524 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (W : w453574 d n)
  (𝔖 : Finset ℝ), (∀ z ∈ 𝔖, W.w954426 ^ 2 ≤ z ∧ z ≤ 2 * W.scale) →
  100 * (n : ℝ) * 𝔖.card ≤ W.w954426 ^ 3 →
  ∃ S : w361980 d n, w222001 S W.w156421 W.scale W.w954426 ∧ S.sizes = 𝔖 ∧
    S.w888671 = W.w888671 ∧ S.w515110 = W.w515110 ∧ S.w530544 = W.w530544

def w453849 : Prop := w134399 → w770491 → w583269 →
  w794677 → w652722 → w999524

private theorem w333123 {t X Y J c L : ℝ} (ht : 1 ≤ t) (hX : 4 * t ^ 19 ≤ X) (w597482 : 0 ≤ Y)
    (hY : Y ≤ J) (w513829 : 8 * t ^ 31 ≤ J) (hc : c ≤ t ^ 2) (hL : X ≤ L) :
    2 * t ^ 2 * (X * Y + 2 * c * (X ^ 2 * t ^ 10)) ≤ L ^ 2 * J / t ^ 17 := by
  have w966046 : 0 ≤ X := le_trans (by positivity) hX
  have w632629 : 0 ≤ J := le_trans (by positivity) w513829
  rw [le_div_iff₀ (by positivity)]
  have h1 : 2 * t ^ 19 * Y ≤ X / 2 * J := mul_le_mul (by linarith) hY w597482 (by linarith)
  have h2 : 4 * c * t ^ 29 ≤ J / 2 := by
    have : c * t ^ 29 ≤ t ^ 2 * t ^ 29 := mul_le_mul_of_nonneg_right hc (by positivity)
    linarith [show t ^ 2 * t ^ 29 = t ^ 31 by ring]
  have h3 : X ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ w966046 hL 2
  calc 2 * t ^ 2 * (X * Y + 2 * c * (X ^ 2 * t ^ 10)) * t ^ 17
        = X * (2 * t ^ 19 * Y) + X ^ 2 * (4 * c * t ^ 29) := by ring
    _ ≤ X * (X / 2 * J) + X ^ 2 * (J / 2) := by gcongr
    _ = X ^ 2 * J := by ring
    _ ≤ L ^ 2 * J := mul_le_mul_of_nonneg_right h3 w632629

private theorem w687495 {t L : ℝ} {k : ℕ} (ht : 20 ≤ t) (hk : 15 ≤ k)
    (hL : t ^ k * t ^ 5 ≤ L) :
    2 * t ^ 2 * (3 + 2 * t ^ k) ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by
  have w846707 : 0 < t := by linarith
  have h3 : t ^ 3 ≤ t ^ k := pow_le_pow_right₀ (by linarith) (by omega)
  have w911673 : 6 * t ^ 2 ≤ t ^ k := by nlinarith [show t ^ 3 = t * t ^ 2 by ring, sq_nonneg t]
  calc 2 * t ^ 2 * (3 + 2 * t ^ k) ≤ 4 * t ^ 2 * t ^ k + t ^ k := by nlinarith
    _ = t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) := by field_simp
    _ ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by gcongr

theorem w704105 : w453849 := by
  intro w685318 w238217 w941219 w080602 w925278 A d n W 𝔖 h𝔖 hcard
  have hL : w799988 n W.w156421 W.w108272 W.w888671 W.scale W.w954426 :=
    W.w865349
  have ht : (20 : ℝ) ≤ W.w954426 := by linarith [hL.w959163.2.1, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have w038255 : 1 ≤ W.w954426 := by linarith
  have htJ : ∀ i ≤ 500, W.w954426 ^ i ≤ W.scale := fun i hi =>
    (pow_le_pow_right₀ w038255 (by have := hL.w376248; omega)).trans hL.w845750
  have w513829 : (361 : ℝ) ^ 2 ≤ W.scale := by
    nlinarith [pow_le_pow_left₀ (by norm_num) ht 4, htJ 4 (by norm_num)]
  have w632629 : 0 < W.scale := by linarith
  choose! y B hy using fun z (hz : z ∈ 𝔖) (j : Fin n) => w238217 W j z (h𝔖 z hz).1 (h𝔖 z hz).2
  set w757149 := 𝔖.biUnion fun z => Finset.univ.biUnion fun j => B z j
  have w453450 : (w757149.card : ℝ) ≤ (w473136 W.scale : ℝ) / 50 + W.scale ^ 5 := by
    set X := 2 * W.w954426⁻¹ ^ 3 * w473136 W.scale + 2 * W.scale ^ 4
    have h1 : (w757149.card : ℝ) ≤ 𝔖.card * n * X := by
      calc (w757149.card : ℝ) ≤ ∑ z ∈ 𝔖, ∑ j, ((B z j).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
        _ ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, X :=
            Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => (hy z hz j).2.2.2.1
        _ = 𝔖.card * n * X := by simp [mul_assoc]
    have hm : (n : ℝ) * 𝔖.card * W.w954426⁻¹ ^ 3 ≤ 1 / 100 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    have w430291 : (n : ℝ) * 𝔖.card ≤ W.scale / 100 := by linarith [htJ 3 (by norm_num)]
    have hP : (0 : ℝ) ≤ w473136 W.scale := Nat.cast_nonneg _
    calc (w757149.card : ℝ) ≤ 𝔖.card * n * X := h1
      _ = 2 * ((n * 𝔖.card * W.w954426⁻¹ ^ 3) * w473136 W.scale) +
          2 * ((n * 𝔖.card) * W.scale ^ 4) := by ring
      _ ≤ 2 * (1 / 100 * w473136 W.scale) + 2 * (W.scale / 100 * W.scale ^ 4) := by gcongr
      _ ≤ (w473136 W.scale : ℝ) / 50 + W.scale ^ 5 := by nlinarith [pow_pos w632629 5]
  obtain ⟨w117508, w054873⟩ := w685318 W.scale w513829 w757149 w453450
  have mem : ∀ P ∈ w515762 W.scale \ w757149, P ∈ w515762 W.scale :=
    fun P hP => (Finset.mem_sdiff.1 hP).1
  have hK := w925278 W
  have w605702 : W.w954426 ^ W.w156421 ≤ (w682037 W.w156421 W.scale : ℝ) := Nat.le_ceil _
  refine ⟨{
    w888671 := W.w888671
    w872210 := W.w872210
    w473136 := w515762 W.scale \ w757149
    w475238 := ⌈W.scale ^ 10⌉₊
    w768481 := 11 * W.w954426
    w535101 := fun P hP => ⟨(w054873 P (mem P hP)).2.2.1, (w054873 P (mem P hP)).2.2.2⟩
    lam := w682037 W.w156421 W.scale
    κ := w927159 W.scale W.w847019
    κ₁ := w394330 W.scale W.w847019
    κ' := w560388.w262536 (v066965 W.scale) W.w847019
    w963999 := le_trans (by positivity) hK.1
    w199728 := W.w199728
    w515110 := W.w515110
    w530544 := W.w530544
    w026591 := fun P hP => (w080602 W P (mem P hP)).1
    w934632 := fun P hP => (w080602 W P (mem P hP)).2.2.2
    isExact := fun P hP => (w080602 W P (mem P hP)).2.1
    w716270 := fun P hP => (w080602 W P (mem P hP)).2.2.1
    w249695 := W.w249695
    w305037 := fun P hP => (w941219 W).1 P (mem P hP)
    sizes := 𝔖
    w261875 := fun z hz => (sq_nonneg _).trans (h𝔖 z hz).1
    w854715 := W.w854715
    w355152 := W.w355152
    w192396 := W.w192396
    w262189 := W.w262189
    w954447 := W.scale⁻¹ ^ 4
    lift := y
    lift_spec := fun z hz j => by
      obtain ⟨h1, h2, h3, -, h5⟩ := hy z hz j
      refine ⟨h1, h2, h3, fun P hP => h5 P (mem P hP) fun w982678 => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, w982678⟩⟩
    w128037 := ⌊W.scale ^ (1 / 4 : ℝ)⌋₊
    w710886 := W.scale ^ 3
    η := W.scale⁻¹ ^ 2
    w366885 := Nat.le_floor <| by
      rw [Nat.cast_one]; exact Real.one_le_rpow (by linarith) (by norm_num)
    w890138 := by positivity }, ?_, rfl, rfl, rfl, rfl⟩
  refine
    { w300989 := w117508
      w110781 := fun P hP => ⟨(w054873 P (mem P hP)).1, (w054873 P (mem P hP)).2.1⟩
      w475238 := Nat.le_ceil _
      w768481 := rfl
      w888671 := hL.w959163.2.2
      lam := NNReal.coe_natCast _
      w001460 := by dsimp only; exact_mod_cast hK
      w199728 := ?_
      w249695 := fun k s hk hs0 hs => by dsimp only; exact_mod_cast (w941219 W).2 k s hk hs0 hs
      w854715 := Nat.floor_le (by positivity)
      w355152 := rfl
      w192396 := ?_
      w262189 := ?_
      w954447 := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      w128037 := rfl
      w710886 := rfl
      η := rfl }
  · simp only [w453574.w199728, v066965, NNReal.coe_natCast, w453574.w954426]
    exact ⟨by positivity, le_of_eq (by ring)⟩
  · simp only [w453574.w192396, NNReal.coe_natCast]
    have h0 := W.w872210.nonneg
    refine ⟨by positivity, ?_⟩
    have hX : 4 * W.w954426 ^ 19 ≤ W.w954426 ^ W.w156421 := by
      calc 4 * W.w954426 ^ 19 ≤ W.w954426 * W.w954426 ^ 19 := by gcongr; linarith
        _ = W.w954426 ^ 20 := by ring
        _ ≤ W.w954426 ^ W.w156421 := pow_le_pow_right₀ w038255 hL.w376248
    have w376869 : 8 * W.w954426 ^ 31 ≤ W.scale := by
      calc 8 * W.w954426 ^ 31 ≤ W.w954426 * W.w954426 ^ 31 := by gcongr; linarith
        _ = W.w954426 ^ 32 := by ring
        _ ≤ W.scale := htJ 32 (by norm_num)
    convert w333123 w038255 hX (by positivity) hL.w972475 w376869 hL.w959163.2.2 w605702
      using 2
    ring
  · simp only [w453574.w262189, NNReal.coe_natCast]
    have hb := hL.w376248
    refine w687495 ht (by omega) ?_
    rwa [← pow_add, Nat.sub_add_cancel (by omega)]

theorem w529181 : w999524 :=
  w704105 (w017515 w071703)
    (w564563 w164016) (w854637 w829716)
    w751418 w414353

end w403962
