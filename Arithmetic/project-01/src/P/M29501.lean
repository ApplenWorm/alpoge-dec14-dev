import P.M00409
import P.M87647

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w178017
open w357961 w357961.w075803 w357961.w075803.w700974 w903466

theorem w734501 : w469415 := by
  intro n σ _ _ α γ w713276 a ha k p _ _ W η Λ 𝒥 l hK hη w018422 hl hp E N β χ s hE hN hβ hs
  obtain ⟨b, c, hc, hb, w749115, parts⟩ := w550942.w607179 w713276 ha
  have dep : ∀ (l : Λ) m, w499190 (fun j => w550942.w946033 η Λ a (α, l, j)) (m + 1) ≤
      w499190 (fun j => w550942.w946033 η Λ a (γ, l, j)) m := fun l m => by
    rw [w550942.w389800, w550942.w389800]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, w158275 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (w550942.v532100 E α γ (w342176 (N v))) (w550942.w946033 η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := w550942.w950199 (N v)
    simpa only [one_mul, w550942.w172087] using w550942.w949576 hE w713276 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := w550942.v768555 hs
  simp only [label]
  rw [w550942.w172087, w550942.w172087, w550942.w949576 hE w713276 𝒥 hβ hχ dep, w550942.w232714 𝒥 hE, w749115,
    w550942.w436899 hN fun t => 𝒥.comb (w550942.v532100 E α γ t) (w550942.w946033 η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := w550942.w871798 𝒥 hE w713276 hK hη w018422 hl (b := w550942.w946033 η Λ b)
    (fun l m => by simp only [w550942.w938749, w550942.w389800, hb, sub_self]) hc (parts η Λ) (card.symm ▸ hp) s
  have size := (w550942.w857473 (Finset.univ.map ⟨_, hN⟩) _ s).trans (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
    w550942.w252958 𝒥 (w550942.w418397 hE w713276 t) hη w018422 hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, w080701.lo η x ^ 2 * w080701.v489123 η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (w550942.w837667 hη w018422)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := w550942.w266498 (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (w550942.w281221 hη w018422 hl) (size.trans_eq (nsmul_eq_mul _ _))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]

theorem w208631 (n k t J lam L w927159 card s P : ℝ) (hn : 0 ≤ n) (hnt : n ≤ t) (ht : 20 ≤ t) (w513829 : 20 ≤ J)
    (w400511 : t ^ 7 ≤ J) (hL : 0 ≤ L) (w039229 : L ≤ lam)
    (w528198 : |w927159 - (1 - (1 / 2 : ℝ) ^ 2) / 2 * L ^ 2| ≤ 3 * (t⁻¹ ^ 2) * L ^ 2)
    (hc0 : 0 ≤ card) (hc : card ≤ 2 * t ^ 2) (w532320 : 0 ≤ k) (hk : k ≤ J) (hs0 : 0 ≤ s) (hs : s ≤ J)
    (hP : J ^ 10 ≤ P) :
    0 ≤ t⁻¹ ^ 2 * (n * w927159) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ∧
    t⁻¹ ^ 2 * (n * w927159) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ≤ n * lam ^ 2 / (2 * t ^ 2) := by
  have t0 : 0 < t := by linarith
  have w847787 : 0 < J := by linarith
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have w512593 : 0 ≤ t⁻¹ ^ 2 := by positivity
  have w305028 : t⁻¹ ^ 2 ≤ 1 / 400 := by
    rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have L2 : L ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hL w039229 2
  rw [abs_le] at w528198
  have w794970 : t⁻¹ ^ 2 * L ^ 2 ≤ 1 / 400 * L ^ 2 := mul_le_mul_of_nonneg_right w305028 (sq_nonneg L)
  have w417255 : 0 ≤ w927159 := by nlinarith [sq_nonneg L]
  have w776694 : w927159 ≤ 2 / 5 * lam ^ 2 := by nlinarith [sq_nonneg L]
  have w214124 : 0 ≤ 2 + 2 * n + n * s := by positivity
  have hX : 2 + 2 * n + n * s ≤ 3 * t * J := by
    have : n * s ≤ t * J := mul_le_mul hnt hs hs0 t0.le
    nlinarith
  have w821773 : card + 1 ≤ 3 * t ^ 2 := by nlinarith
  have hC : (card + 1) ^ 2 ≤ (3 * t ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) w821773 2
  set Q := 2 * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 with w880091
  have w828684 : 0 ≤ Q := by positivity
  have hQ : Q ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 := by
    have a1 : 2 * k ≤ 2 * J := by linarith
    have a2 : 2 * k * (2 + 2 * n + n * s) ≤ 2 * J * (3 * t * J) := mul_le_mul a1 hX w214124 (by linarith)
    exact mul_le_mul a2 hC (by positivity) (by positivity)
  have w042829 : (1080 : ℝ) ≤ J ^ 7 := by
    have : (20 : ℝ) ^ 7 ≤ J ^ 7 := pow_le_pow_left₀ (by norm_num) w513829 7
    norm_num at this ⊢
    linarith
  have hQP : Q * (10 * t ^ 2) ≤ P := by
    have e1 : Q * (10 * t ^ 2) ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) :=
      mul_le_mul_of_nonneg_right hQ (by positivity)
    have e2 : 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) = 540 * t ^ 7 * J ^ 2 := by ring
    have w694113 : 540 * t ^ 7 * J ^ 2 ≤ 540 * J * J ^ 2 := by
      have := mul_le_mul_of_nonneg_right w400511 (sq_nonneg J)
      nlinarith
    have w033666 : 540 * J * J ^ 2 ≤ J ^ 10 := by
      have : J ^ 10 = J ^ 7 * J ^ 3 := by ring
      rw [this]
      have h3 : 0 ≤ J ^ 3 := by positivity
      nlinarith
    linarith
  have w160042 : 0 ≤ n * lam ^ 2 := by positivity
  have w979439 : 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P = n * lam ^ 2 * (Q / P) := by
    rw [w880091]; ring
  have w989620 : Q / P ≤ 1 / (10 * t ^ 2) := by
    rw [div_le_div_iff₀ P0 (by positivity)]
    linarith
  have w074002 : n * lam ^ 2 * (Q / P) ≤ n * lam ^ 2 * (1 / (10 * t ^ 2)) := mul_le_mul_of_nonneg_left w989620 w160042
  have T1 : t⁻¹ ^ 2 * (n * w927159) ≤ t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w776694 hn) w512593
  have hsum : t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) + n * lam ^ 2 * (1 / (10 * t ^ 2)) = n * lam ^ 2 / (2 * t ^ 2) := by
    field_simp
    ring
  have w900969 : 0 ≤ n * lam ^ 2 * (Q / P) := mul_nonneg w160042 (div_nonneg w828684 P0.le)
  rw [w979439]
  constructor
  · have : 0 ≤ t⁻¹ ^ 2 * (n * w927159) := mul_nonneg w512593 (mul_nonneg hn w417255)
    linarith
  · linarith

theorem w810696 : w348057 := by
  intro w364377 A d n W
  have hB := W.w886819
  have hT := W.w647818
  have w513829 : (0 : ℝ) ≤ W.J := by linarith [hB.w144903]
  have hη := w684300 hT.w865349
  obtain ⟨𝒥, w117811, -⟩ := hT.w515110
  have hl : ∀ x ∈ W.Λ, 0 < x ∧ w080701.v579514 (v066965 W.J) x ≤ ((w682037 W.b W.J : ℕ) : ℝ) := fun x hx =>
    ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans (by exact_mod_cast w894491)⟩
  refine ⟨?_, ?_⟩
  · intro P hP σ _ _ α γ a k w713276 ha hk
    obtain ⟨hc, h1, h2⟩ := w387030 w513829 hP
    obtain ⟨w226095, hζ⟩ := w117811 P h1 h2
    have w967363 : 2 * k + 8 ≤ (P : ℕ) := hk.trans hc
    have key := w364377 w713276 a ha k (P : ℕ) (A.res P) (v066965 W.J) W.Λ (𝒥 P h1 h2) ((w682037 W.b W.J : ℕ) : ℝ) w226095 hη.1 hη.2
      hl w967363
    rw [hζ]
    intro E N β χ s hE hN hβ hs
    refine le_trans ?_ (key E N β χ s hE hN hβ hs)
    have hpos : (0 : ℝ) < (⌈W.J ^ 10⌉₊ : ℝ) := by
      have : (0 : ℝ) < W.J ^ 10 := by have := hB.w144903; positivity
      exact this.trans_le (Nat.le_ceil _)
    have hnum : 0 ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((w682037 W.b W.J : ℕ) : ℝ) ^ 2 := by positivity
    have w157548 : 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((w682037 W.b W.J : ℕ) : ℝ) ^ 2 / ((P : ℕ) : ℝ) ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) *
        (W.Λ.card + 1) ^ 2 * ((w682037 W.b W.J : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) :=
      div_le_div_of_nonneg_left hnum hpos (by exact_mod_cast hc)
    have e : W.w832852 k (∑ q, (a q : ℝ)) = v066965 W.J * (n * w927159 W.J W.Λ) + 2 * (n : ℝ) * k *
        (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 * ((w682037 W.b W.J : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) := rfl
    rw [e]
    exact sub_le_sub_left (add_le_add le_rfl w157548) _
  · intro k s hk hs0 hs
    have ht : 11 * (n : ℝ) + 20 ≤ Real.log W.J := hB.w115822.2.1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have w579674 : (20 : ℝ) ≤ Real.log W.J := by linarith
    have w400511 : Real.log W.J ^ 7 ≤ W.J :=
      le_trans (pow_le_pow_right₀ (by linarith) (by have := hB.w233750; omega)) hB.w006057
    have hL : 0 < Real.log W.J ^ W.b := by positivity
    have hsq := w608784 (θ := 1 / 2) (by norm_num) (by norm_num) hη.1 hη.2 hL
    have hcard : (W.Λ.card : ℝ) ≤ 2 * Real.log W.J ^ 2 := hT.card
    have hP : W.J ^ 10 ≤ (⌈W.J ^ 10⌉₊ : ℝ) := Nat.le_ceil _
    have := w208631 n k (Real.log W.J) W.J ((w682037 W.b W.J : ℕ) : ℝ) (Real.log W.J ^ W.b) (w927159 W.J W.Λ) W.Λ.card s
      (⌈W.J ^ 10⌉₊ : ℝ) hn (by linarith) w579674 hB.w144903 w400511 hL.le w894491 hsq (Nat.cast_nonneg _) hcard
      (Nat.cast_nonneg _) hk hs0 hs hP
    exact this

end w439130.E.w178017
