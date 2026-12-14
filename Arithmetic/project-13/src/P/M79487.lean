import P.M81933
import P.M33132
import P.M14948
import P.M83655

namespace w439130.w078010.w367455
open Fintype (card)

abbrev w582073 (s r W : ℕ) : Type :=
  Fin 3 × Bool × ((Fin s ⊕ Fin r) → Fin (2 * W + 1)) × (Fin s ⊕ Fin r) ×
      (Fin (s + 1) → Equiv.Perm (Fin (s + r)))

def w582073.v495401 {s r W : ℕ} (c : w582073 s r W) (l : Fin s ⊕ Fin r) : ℤ :=
  if c.1 = 0 then 0 else ((c.2.2.1 l : ℕ) : ℤ) - W

def w582073.kind {s r W : ℕ} (c : w582073 s r W) : Fin 3 :=
  if c.1 = 1 ∧ c.v495401 c.2.2.2.1 = 0 then 2 else c.1

def w582073.v022429 {s r W : ℕ} (c : w582073 s r W) : v088177 (Fin s ⊕ Fin r) :=
  ⟨c.kind, c.2.1, c.v495401, c.2.2.2.1⟩

theorem w582073.w981148 {s r W : ℕ} (c : w582073 s r W) : c.v022429.w225876 W := by
  refine ⟨fun l => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [v022429, v495401]
    split_ifs
    · simp
    · have := (c.2.2.1 l).isLt
      omega
  · funext l
    simp only [v022429, kind] at h ⊢
    split_ifs at h with h'
    · exact absurd h (by decide)
    · simp [v495401, h]
  · simp only [v022429, kind] at h ⊢
    split_ifs at h with h'
    · exact absurd h (by decide)
    · intro h0
      exact h' ⟨h, h0⟩

theorem w746592 (s r W : ℕ) :
    card (w582073 s r W) = 3 * (2 * ((2 * W + 1) ^ (s + r) *
        ((s + r) * (s + r).factorial ^ (s + 1)))) := by
  simp only [w582073, Fintype.card_prod, Fintype.card_fun, Fintype.card_perm, Fintype.card_fin,
    Fintype.card_bool, Fintype.card_sum]

private theorem w050085 (K : ℕ) (hK : 2 ≤ K) : 6 * K ≤ 4 ^ (2 * K - 2) := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : 2 * (n + 1) - 2 = (2 * n - 2) + 2 := by omega
    rw [h, pow_add]
    omega

theorem w399036 {K s r W : ℕ} (hs : 0 < s) (hK : s + r ≤ K) (hW : (K + 1) ^ K ≤ W) :
    card (w582073 s r W) ≤ (W + 2) ^ (4 * K) := by
  rw [w746592]
  rcases Nat.lt_or_ge K 2 with h1 | h2
  · obtain rfl : s = 1 := by omega
    obtain rfl : r = 0 := by omega
    obtain rfl : K = 1 := by omega
    norm_num
    nlinarith [Nat.zero_le W, sq_nonneg (W + 2), Nat.zero_le (W * W), Nat.zero_le (W * W * W)]
  · set n := s + r
    set A := W + 2
    have hA1 : 1 ≤ A := by omega
    have hKA : (K + 1) ^ K ≤ A := by omega
    have hfac : n.factorial ≤ A :=
      (Nat.factorial_le hK).trans ((Nat.factorial_le_pow K).trans
        ((Nat.pow_le_pow_left (by omega) K).trans hKA))
    have htwo : 2 ^ K ≤ A := (Nat.pow_le_pow_left (by omega) K).trans hKA
    have hbase : (2 * W + 1) ^ n ≤ A ^ (K + 1) := by
      calc (2 * W + 1) ^ n ≤ (2 * A) ^ n := Nat.pow_le_pow_left (by omega) n
        _ ≤ (2 * A) ^ K := Nat.pow_le_pow_right (by omega) hK
        _ = 2 ^ K * A ^ K := mul_pow 2 A K
        _ ≤ A * A ^ K := Nat.mul_le_mul_right _ htwo
        _ = A ^ (K + 1) := by ring
    have w063764 : n.factorial ^ (s + 1) ≤ A ^ (K + 1) :=
      (Nat.pow_le_pow_left hfac _).trans (Nat.pow_le_pow_right hA1 (by omega))
    have w911673 : 6 * K ≤ A ^ (2 * K - 2) :=
      (w050085 K h2).trans (Nat.pow_le_pow_left
          ((Nat.pow_le_pow_right (by norm_num) h2).trans htwo) _)
    calc 3 * (2 * ((2 * W + 1) ^ n * (n * n.factorial ^ (s + 1))))
        = 6 * n * ((2 * W + 1) ^ n * n.factorial ^ (s + 1)) := by ring
      _ ≤ 6 * K * (A ^ (K + 1) * A ^ (K + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 6 hK) (Nat.mul_le_mul hbase w063764)
      _ ≤ A ^ (2 * K - 2) * (A ^ (K + 1) * A ^ (K + 1)) := Nat.mul_le_mul_right _ w911673
      _ = A ^ (4 * K) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega

end w439130.w078010.w367455

namespace w439130.w078010
open Fintype (card)

namespace w790334

private def w308158 {s r W : ℕ} (c : w367455.w582073 s r W) :
    Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r) :=
  fun j => (c.2.2.2.2 j).trans finSumFinEquiv.symm

private theorem w841282 {s r W : ℕ} (κ : v088177 (Fin s ⊕ Fin r)) (hκ : κ.w225876 W)
    (τ : Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) :
    ∃ c : w367455.w582073 s r W, c.v022429 = κ ∧ w308158 c = τ := by
  obtain ⟨hb, h0, h1⟩ := hκ
  have hlt : ∀ l, (κ.e l + W).toNat < 2 * W + 1 := fun l => by
    have := hb l
    omega
  refine ⟨(κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
    fun j => (τ j).trans finSumFinEquiv), ?_, ?_⟩
  · have w354342 : w367455.w582073.v495401
        ((κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
          fun j => (τ j).trans finSumFinEquiv) : w367455.w582073 s r W) = κ.e := by
      funext l
      simp only [w367455.w582073.v495401]
      split_ifs with hk
      · rw [h0 hk]
        rfl
      · have := hb l
        show (((κ.e l + W).toNat : ℕ) : ℤ) - W = κ.e l
        omega
    obtain ⟨k, b, e, i⟩ := κ
    simp only [w367455.w582073.v022429, w367455.w582073.kind, w354342]
    congr 1
    simp only at h1 ⊢
    split_ifs with h
    · exact absurd h.2 (h1 h.1)
    · rfl
  · funext j
    ext x
    simp [w308158]

end w790334

theorem w429348 : w790334 := by
  intro s r K W hs hK hW
  refine ⟨w367455.w582073 s r W, inferInstance, w367455.w582073.v022429,
    w790334.w308158, w367455.w399036 hs hK hW,
    w367455.w582073.w981148, fun κ hκ τ => ?_⟩
  obtain ⟨c, hc, hτ⟩ := w790334.w841282 κ hκ τ
  exact ⟨c, hc, hτ⟩

end w439130.w078010

namespace w439130.w078010
open w439130.V.v817492 w439130.w906888 w439130.v274497 NumberField Module
open w351061 (ht)

private theorem w083531 (F : Type) [Field F] [NumberField F] : 0 ≤ w697787 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ w836812 F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold w697787
  positivity

private theorem w488754 {F : Type} [Field F] [NumberField F] {γ : Type} [Fintype γ]
    (c : γ → F) : 0 ≤ v319926 c := by
  have h : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ =>
    div_nonneg (Height.zero_le_logHeight₁ (c k)) (Nat.cast_nonneg _)
  unfold v319926
  linarith

private theorem w588832 (b : ℕ) : 100 * (b + 1) ^ 3 ≤ w522146 0 b := by
  have h1 : (b + 1) ^ 3 ≤ (b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 100 ≤ (b + 2) ^ 97 :=
    calc 100 ≤ 2 ^ 97 := by norm_num
      _ ≤ (b + 2) ^ 97 := Nat.pow_le_pow_left (by omega) 97
  calc 100 * (b + 1) ^ 3 ≤ (b + 2) ^ 97 * (b + 2) ^ 3 := Nat.mul_le_mul h2 h1
    _ = w522146 0 b := by simp only [w522146]; ring

private theorem w531116 (hF : w575420) (b : ℕ) : w522146 0 b ≤ v538031 0 2 b := by
  have h := ((hF 0).2.2 (w522146 0) (hF 0).1).1 1 (9 ^ 2) b b (by norm_num) le_rfl
  rw [Function.iterate_one] at h
  exact h

private theorem w886671 (hF : w575420) {K W g : ℕ} (hK : K ≤ W) (hW : W ≤ g) :
    100 * (K + 1) * (W + 1) ^ 2 ≤ v538031 0 2 g := by
  have hK' : K + 1 ≤ g + 1 := by omega
  have hW' : (W + 1) ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 100 * (K + 1) * (W + 1) ^ 2 ≤ 100 * (g + 1) * (g + 1) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 100 hK') hW'
    _ = 100 * (g + 1) ^ 3 := by ring
    _ ≤ w522146 0 g := w588832 g
    _ ≤ v538031 0 2 g := w531116 hF g

theorem w378684 : w511836 := by
  intro hF F _ _ K W g γ _ c J hK hW w513829
  have hN : ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) ≤ (v538031 0 2 g : ℝ) := by
    exact_mod_cast w886671 hF hK hW
  have he := w083531 F
  have hh := w488754 c
  have hL : (0 : ℝ) ≤ (v538031 0 2 g : ℝ) := Nat.cast_nonneg _
  calc ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) * w697787 F
      ≤ (v538031 0 2 g : ℝ) * w697787 F := mul_le_mul_of_nonneg_right hN he
    _ ≤ (v538031 0 2 g : ℝ) * (v319926 c + w697787 F) :=
        mul_le_mul_of_nonneg_left (by linarith) hL
    _ ≤ J := w513829

end w439130.w078010

namespace w439130.w078010

theorem w041618 : w199031 :=
  fun _ _ _ _ _ _ _ hs hX hx hV => w973124.w262670.w230933 hs hx hV hX

end w439130.w078010

noncomputable section
namespace w439130.w078010
open MvPolynomial w439130.V w439130.V.v817492 w439130.v274497
open w439130.V.w214750.v126221 (subst)

namespace w315998

theorem w891166 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (q : MvPolynomial (γ ⊕ ι) ℤ) : eval x (subst c q) = w021680 c x q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst, w021680]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst, map_mul] at hq ⊢
    rw [hq]
    rcases n with j | l <;> simp [w021680]

theorem w021125 {γ ι S : Type} [CommRing S] (c : γ → S) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (subst c q) = subst c (pderiv (Sum.inr l) q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add q q' hq hq' => simp only [subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

end w315998

open w315998 in
theorem w494754 : w315998 := by
  intro F _ _ s r φ _ d k θ g 𝓛 c V A S ch h _ e i
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, w552858, -, -, -, -, -, hM, -⟩ := h
  obtain ⟨⟨C, -, hν⟩, -⟩ := hM
  rcases i with ⟨i, _ | a⟩
  · simp only [v064536, Option.elim]
    rw [w891166]
    exact w552858.zero i
  · simp only [v064536, Option.elim]
    change ∑ l, eval d.x (pderiv l (subst c (𝓛.ρ i))) * (d.x l * d.ν l a) = 0
    have hcol : ∀ l, d.x l * d.ν l a = ∑ b, V b l * C b a := fun l => by
      rw [hν, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [w587613]
      field_simp [w552858.ne_zero l]
    simp_rw [hcol, w021125, w891166, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have ht := w552858.tangent b i
    calc ∑ l, w021680 c d.x (pderiv (Sum.inr l) (𝓛.ρ i)) * (V b l * C b a)
        = (∑ l, w021680 c d.x (pderiv (Sum.inr l) (𝓛.ρ i)) * V b l) * C b a := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = 0 := by rw [ht, zero_mul]

end w439130.w078010

end

namespace w439130.w078010

private theorem w549464 {a b : ℕ} (h : a ≤ b) : 2 ^ 2 ^ a ≤ 2 ^ 2 ^ b :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem w811752 (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    w821661 d n L ≤ w821661 d n L' := by
  unfold w821661 w281435
  exact Nat.mul_le_mul_left _ (by omega)

private theorem w944593 (d n L : ℕ) : L < w821661 d n L := by
  unfold w821661 w281435
  calc L < L + 8 * (d + 3) + 1 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

private theorem w363474 (w878374 : w312853) (d L : ℕ) :
    (w903182 d L + 1) ^ (d + 1) ≤ 2 ^ 2 ^ (L + w694436 d) :=
  ((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (w878374 d L)

private theorem w125551 (w855251 : w012988) (w878374 : w312853) (n d L : ℕ) :
    w057651 d n 0 L ≤ 2 ^ 2 ^ (L + w694436 d) := by
  have h : w057651 d n 0 L ≤ w903182 d L := by
    rw [w057651]
    exact w855251 d _ _ (w549464 (Nat.le_add_right L (8 * (d + 3))))
  calc w057651 d n 0 L ≤ w903182 d L + 2 := by omega
    _ ≤ (w903182 d L + 2) ^ (d + 3) := Nat.le_self_pow (by omega) _
    _ ≤ _ := w878374 d L

private theorem w039086 {a b c A s : ℕ} (ha : a ≤ 2 ^ 2 ^ A) (hb : b ≤ 2 ^ 2 ^ A)
    (hc : c ≤ 2 ^ 2 ^ (A + s + 2)) : a * b * c ≤ 2 ^ 2 ^ (A + (s + 1) + 2) := by
  have w105017 : 2 ^ A + 2 ^ A ≤ 2 ^ (A + s + 2) := by
    rw [← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hTop : 2 ^ (A + (s + 1) + 2) = 2 ^ (A + s + 2) + 2 ^ (A + s + 2) := by
    rw [show A + (s + 1) + 2 = A + s + 2 + 1 by omega, pow_succ]
    ring
  calc a * b * c ≤ 2 ^ 2 ^ A * 2 ^ 2 ^ A * 2 ^ 2 ^ (A + s + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    _ = 2 ^ (2 ^ A + 2 ^ A + 2 ^ (A + s + 2)) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem w051541 : w355583 := by
  intro w855251 w878374 d n s
  induction s with
  | zero =>
    intro L
    have h := w944593 d n (L + (0 + 1) * w694436 d)
    exact (w125551 w855251 w878374 n d L).trans (w549464 (by omega))
  | succ s ih =>
    intro L
    have w099327 : L + w694436 d + (s + 1) * w694436 d = L + (s + 1 + 1) * w694436 d := by
      ring
    have w307059 := ih (L + w694436 d)
    rw [w099327] at w307059
    have w060308 : L + w694436 d ≤ L + (s + 1 + 1) * w694436 d := by nlinarith
    have w589554 := w944593 d n (L + (s + 1 + 1) * w694436 d)
    rw [w057651]
    exact w039086 (w549464 (w811752 d n (by omega)))
      ((w363474 w878374 d L).trans (w549464 (by omega))) w307059

end w439130.w078010

namespace w439130.w078010

private theorem w402544 (d : ℕ) : 2 ^ d ≤ (d + 1).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.factorial_succ, pow_succ]
    have h2 : 2 ≤ d + 1 + 1 := by omega
    calc 2 ^ d * 2 ≤ (d + 1).factorial * (d + 1 + 1) := Nat.mul_le_mul ih h2
      _ = (d + 1 + 1) * (d + 1).factorial := Nat.mul_comm _ _

private theorem w886114 (f : ℕ) (hf : 1 ≤ f) : ((f ^ 6) ^ 3 + 1) ^ 7 ≤ 128 * f ^ 126 := by
  have h1 : 1 ≤ f ^ 18 := Nat.one_le_pow _ _ hf
  have h2 : (f ^ 6) ^ 3 + 1 ≤ 2 * f ^ 18 := by
    rw [show (f ^ 6) ^ 3 = f ^ 18 by ring]; omega
  calc ((f ^ 6) ^ 3 + 1) ^ 7 ≤ (2 * f ^ 18) ^ 7 := Nat.pow_le_pow_left h2 7
    _ = 128 * f ^ 126 := by ring

private theorem w275916 (d n : ℕ) :
    d + n + 2 + (d + 1) * (8 * (d + 3) + 1460 * (d + 11)) + 8 * (d + 3) + 1 ≤
      (n + 2) * (6010 * (d + 3) ^ 2) := by
  ring_nf
  nlinarith [Nat.zero_le (n * d), Nat.zero_le (n * d ^ 2), Nat.zero_le d, Nat.zero_le n]

private theorem w626742 (d n f A B C : ℕ) (hf : 24 ≤ f) (hd : d + 3 ≤ f)
    (hA : A ≤ 128 * f ^ 126) (hB : B ≤ f ^ 2) (hC : C ≤ (n + 2) * (6010 * f ^ 2)) :
    10 ^ 25 * (2 * (n + 2)) * A * B * C + d + 3 ≤ f ^ 160 * (n + 2) ^ 2 := by
  have h1 : 10 ^ 25 * (2 * (n + 2)) * A * B * C ≤
      10 ^ 25 * (2 * (n + 2)) * (128 * f ^ 126) * f ^ 2 * ((n + 2) * (6010 * f ^ 2)) := by
    gcongr
  have h2 : 10 ^ 25 * (2 * (n + 2)) * (128 * f ^ 126) * f ^ 2 * ((n + 2) * (6010 * f ^ 2)) =
      (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2 := by ring
  have hK : 10 ^ 25 * 2 * 128 * 6010 ≤ f ^ 29 :=
    calc 10 ^ 25 * 2 * 128 * 6010 ≤ 24 ^ 29 := by norm_num
      _ ≤ f ^ 29 := Nat.pow_le_pow_left hf 29
  have h3 : (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2 ≤ f ^ 159 * (n + 2) ^ 2 := by
    calc (10 ^ 25 * 2 * 128 * 6010) * f ^ 130 * (n + 2) ^ 2
        ≤ f ^ 29 * f ^ 130 * (n + 2) ^ 2 := by gcongr
      _ = f ^ 159 * (n + 2) ^ 2 := by ring
  have hf1 : 1 ≤ f := by omega
  have h4 : f ≤ f ^ 159 * (n + 2) ^ 2 := by
    calc f = f ^ 1 * 1 := by ring
      _ ≤ f ^ 159 * (n + 2) ^ 2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hf1 (by norm_num)) (Nat.one_le_pow _ _ (by omega))
  have h5 : 2 * (f ^ 159 * (n + 2) ^ 2) ≤ f ^ 160 * (n + 2) ^ 2 := by
    calc 2 * (f ^ 159 * (n + 2) ^ 2) ≤ f * (f ^ 159 * (n + 2) ^ 2) := by gcongr; omega
      _ = f ^ 160 * (n + 2) ^ 2 := by ring
  omega

theorem w994579 : w637763 := by
  intro d n hd
  unfold w821661 w281435 w439130.One.w006416 w694436
  have hf : 24 ≤ (d + 3).factorial := by
    have : (3 + 1).factorial ≤ (d + 3).factorial := Nat.factorial_le (by omega)
    simpa [Nat.factorial] using this
  have w999239 : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
  have hB : 2 ^ d * (d + 2).factorial ≤ (d + 3).factorial ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul ((w402544 d).trans (Nat.factorial_le (by omega)))
      (Nat.factorial_le (by omega))
  have hC : d + n + 2 + (d + 1) * (8 * (d + 3) + 1460 * (d + 11)) + 8 * (d + 3) + 1 ≤
      (n + 2) * (6010 * (d + 3).factorial ^ 2) :=
    (w275916 d n).trans (by gcongr)
  exact w626742 d n _ _ _ _ hf w999239 (w886114 _ (by omega)) hB hC

end w439130.w078010

namespace w439130.w078010
open w439130.V w439130.V.v817492 w439130.V.w618655

namespace w700055

theorem w586498 {τ : Type} {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial τ ℤ}
    (hP : v992012 g P) : v992012 g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

end w700055

theorem w054179 : w700055 := by
  intro σ r 𝓛 g g' hg h
  exact ⟨h.1.trans hg, fun i => w700055.w586498 hg (h.2.1 i),
    fun i => w700055.w586498 hg (h.2.2 i)⟩

end w439130.w078010
