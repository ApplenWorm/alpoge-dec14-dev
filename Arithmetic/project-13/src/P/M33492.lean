import P.M56355
import P.M40798

noncomputable section
namespace w439130.v274497
open NumberField Module w439130.V w439130.V.v817492 w439130.w906888.w487073 w836271
open w439130.V.w618655 (v992012)
open w439130.V.w618655.v477383.w454415 (w803328 w386268)
open Fintype (card)

def w836271.v354363 (Q z i x : ℕ) : Prop := x ≤ (Q + 2) ^ (z + 2) ^ i

namespace w836271.v354363
variable {Q z i j x x' : ℕ}

theorem mono (h : v354363 Q z i x) (hij : i ≤ j) : v354363 Q z j x :=
  le_trans h (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) hij))

theorem v558824 (h : x ≤ z + 2) : v354363 Q z 1 x :=
  (Nat.lt_pow_self (by omega : 1 < Q + 2)).le.trans
      (Nat.pow_le_pow_right (by omega) (by rwa [pow_one]))

theorem pow (h : v354363 Q z i x) {e : ℕ} (he : e ≤ z + 2) : v354363 Q z (i + 1) (x ^ e) :=
  (Nat.pow_le_pow_left h e).trans ((pow_mul _ _ _).ge.trans
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ he)))

theorem mul (h : v354363 Q z i x) (h' : v354363 Q z j x') : v354363 Q z (max i j + 1) (x * x') :=
  (Nat.mul_le_mul (h.mono (le_max_left i j)) (h'.mono (le_max_right i j))).trans
    ((sq _).ge.trans (pow (i := max i j) le_rfl (by omega)))

theorem add (h : v354363 Q z i x) (h' : v354363 Q z j x') : v354363 Q z (max i j + 1) (x + x') :=
  (Nat.add_le_add (h.mono (le_max_left i j)) (h'.mono (le_max_right i j))).trans
      ((two_mul _).ge.trans
    ((Nat.mul_le_mul_right _ ((Nat.le_add_left 2 Q).trans
        (Nat.le_self_pow (by positivity) _))).trans
      ((sq _).ge.trans (pow (i := max i j) le_rfl (by omega)))))

theorem v996365 {G : ℕ → ℕ} {g₀ g n k b a' κ E m c₀ W Γ h k' y : ℕ}
    (w609506 : ∀ x, G x ≤ (x + 2) ^ G 0) (h₀ : G 0 ≤ z)
    (h₁ : 2 ≤ z) (h₂ : g₀ ≤ z) (h₃ : n + k + b + a' + κ + E ≤ g₀) (h₄ : m ≤ z) (h₅ : y ≤ z)
    (hg : g = g₀ + (Q + 1))
    (hc : c₀ ≤ G (g + n + k + b + a' + κ + E)) (hW : W = κ * k + G m + 2)
    (hΓ : Γ = 2 * g * (c₀ * k + a' * (W + 1) + 1))
    (hh : h = g * g + g + 4) (hk : k' = G (g + n + k + b + a' + κ + E + Γ) +
        (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W +
      G m + k + G g * (k + 1) + m * (W + G m) + m.factorial + h)) :
    v354363 Q z 100 (2 * g * (G m + 1)) ∧ v354363 Q z 100 (G h * (k' + 2) ^ y) := by
  have o : ∀ x, (h : x ≤ z + 2 := by omega) → v354363 Q z 1 x := fun _ => v558824
  have app : ∀ {i x}, v354363 Q z i x → v354363 Q z (max i 1 + 1 + 1) (G x) := fun h =>
    le_trans (w609506 _) ((h.add (o 2)).pow (by omega))
  have w553964 : v354363 Q z 2 g := hg ▸ ((o g₀).add (j := 0) ((Nat.le_succ _).trans (pow_one _).ge)).mono
      (by decide)
  have lm := (app (o m)).mono (j := 3) (by decide)
  have w697152 := ((((((w553964.add (o n)).add (o k)).add (o b)).add (o a')).add (o κ)).add (o E)).mono
      (j := 8) (by decide)
  have lc := (mul (le_trans hc (app w697152)) (o k)).mono (j := 11) (by decide)
  have w271016 : v354363 Q z 5 W := hW ▸ ((((o κ).mul (o k)).add lm).add (o 2)).mono (by decide)
  have w599050 : v354363 Q z 14 Γ := hΓ ▸ (((o 2).mul w553964).mul
      ((lc.add ((o a').mul (w271016.add (o 1)))).add (o 1))).mono (by decide)
  have w265582 := ((app w553964).mul (o (k + 1))).mono (j := 5) (by decide)
  have w168457 : v354363 Q z 5 h := hh ▸ (((w553964.mul w553964).add w553964).add (o 4)).mono (by decide)
  have w384715 : v354363 Q z 2 m.factorial := (Nat.factorial_le_pow m).trans ((o m).pow (by omega))
  have l₁ := ((((lc.add (o 4)).add ((o E).mul w265582)).add ((o 2).mul w271016)).add lm).mono (j := 15)
      (by decide)
  have l₂ := (((((l₁.add (o k)).add w265582).add ((o m).mul (w271016.add lm))).add w384715).add w168457).mono (j := 20)
      (by decide)
  have w426998 : v354363 Q z 21 k' := hk ▸ ((app (w697152.add w599050)).add l₂).mono (by decide)
  exact ⟨(((o 2).mul w553964).mul (lm.add (o 1))).mono (by decide),
    ((app w168457).mul ((w426998.add (o 2)).pow (by omega))).mono (by decide)⟩

end w836271.v354363

set_option maxHeartbeats 800000 in
theorem w131253 : w544675 := by
  intro w727006 cancel a G G' step w609506 wide algebra short bound γ α β σ _ _ _ _ den num e u n k b a' κ
      E g₀ Q r hσ hn hsize
    hden hnum w669174
  classical
  have poly : ∀ x c, c ≤ (a + 10) ^ 2 → (x + 2) ^ c ≤ G x := fun x c hc => le_trans
    ((Nat.pow_le_pow_left (by omega) c).trans (Nat.pow_le_pow_right (by omega) hc)) (step.1.2 x)
  have hundred : 100 ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
  have up : ∀ x, x ≤ G x := fun x => le_trans (by omega)
      ((pow_one _).ge.trans (poly x 1 (by omega)))
  obtain ⟨g, w799495⟩ : ∃ g, g = g₀ + (Q + 1) := ⟨_, rfl⟩
  have hg : 1 ≤ g := by omega
  have w939040 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (0 : ℝ) < g := by linarith
  have hgr : 1 ≤ g * r := w669174.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : Q + 1 ≤ g))
    (pos_of_mul_pos_right (one_pos.trans_le w669174) (by positivity)).le)
  have w236842 : ∀ {P : MvPolynomial (γ ⊕ α) ℤ}, v992012 g₀ P → v992012 g P := fun h =>
    ⟨h.1.trans (by omega), h.2.trans (Nat.pow_le_pow_right two_pos (by omega))⟩
  set μ := w803328 σ κ with hμ
  obtain ⟨c₀, w563920, hc₀⟩ := algebra g n k b a' κ E hn
  set m := card μ with hm
  set cs := G m with hcs
  set W := κ * k + cs + 2 with hW
  set Γ := 2 * g * (c₀ * k + a' * (W + 1) + 1) with hΓ
  set h := g * g + g + 4 with hh
  set k' := G (g + n + k + b + a' + κ + E + Γ) +
      (c₀ * k + 4 + E * (G g * (k + 1)) + 2 * W + cs + k +
    G g * (k + 1) + m * (W + cs) + m.factorial + h) with hk'
  obtain ⟨ρ', w659815, w694965⟩ := wide (v409706 α β μ) (β ⊕ Unit ⊕ μ × μ) n 3 k' hn (by omega)
  set N := card (v409706 α β μ) + card (β ⊕ Unit ⊕ μ × μ) + n + 3 with hN
  have lm : m ≤ G g₀ := (w386268 σ κ).trans
      (((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) hσ)).trans
    (poly g₀ a ((Nat.le_add_right a 10).trans (Nat.le_self_pow two_ne_zero _))))
  have w900349 : N ≤ G (G g₀) := by
    refine le_trans ?_ (poly _ 3 (by omega))
    have := up g₀
    have := Nat.mul_le_mul lm lm
    simp only [hN, v409706, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, Fintype.card_unit,
      ← hm]
    rw [show (G g₀ + 2) ^ 3 = G g₀ ^ 3 + 6 * (G g₀ * G g₀) + 12 * G g₀ + 8 by ring, ← mul_assoc]
    omega
  obtain ⟨z, hz⟩ : ∃ z, z = G (G (G g₀)) := ⟨_, rfl⟩
  have w398274 : G N ≤ z := hz ▸ step.1.1 w900349
  have z₁ : G g₀ ≤ z := hz ▸ (up _).trans (up _)
  have z₀ := up g₀
  have z₂ : 2 ≤ G g₀ := le_trans (by omega) ((pow_one _).ge.trans (poly g₀ 1 (by omega)))
  have top : G z ≤ G' g₀ := hz ▸ (Function.id_le_iterate_of_id_le up 5 _).trans (step.2 g₀)
  have w886819 : G N ≤ G' g₀ := w398274.trans ((up z).trans top)
  have fin : ∀ {x}, v354363 Q z 100 x → x ≤ (Q + 2) ^ G' g₀ := fun h =>
    le_trans h (Nat.pow_le_pow_right (Nat.succ_pos _) ((poly z 100 hundred).trans top))
  obtain ⟨w831488, hL2⟩ := (v354363.v996365 (fun x => by simpa using w609506 0 x)
      ((step.1.1 (Nat.zero_le g₀)).trans z₁) (z₂.trans z₁)
    (z₀.trans z₁) (show n + k + b + a' + κ + E ≤ g₀ by omega)
        (lm.trans z₁) w398274 w799495 w563920 hW hΓ hh hk').imp fin fin
  clear hW hΓ hh hk' hN hcs
  have one : 1 ≤ G' g₀ := by
    have := up z
    omega
  have w236921 : 1 ≤ G h := (up h).trans' (Nat.succ_pos _)
  have w802957 : (0 : ℝ) ≤ ((k' : ℝ) + 2) ^ G N := by positivity
  have w953708 : 0 < ρ' := by
    by_contra hle
    have := mul_nonpos_of_nonneg_of_nonpos w802957 (not_lt.1 hle)
    linarith
  have w332859 : (1 : ℝ) ≤ G h := by exact_mod_cast w236921
  have w635183 : (0 : ℝ) < 2 * g * (cs + 1) := by positivity
  set ρ : ℝ := min (min 1 (1 / (2 * g * (cs + 1)))) (ρ' / G h) with hρ
  have w401770 : 0 < ρ := lt_min (lt_min one_pos (by positivity)) (div_pos w953708 (by linarith))
  have w653026 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have w318309 : ρ * (2 * g * (cs + 1)) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _) : ρ ≤
        1 / (2 * g * (cs + 1)))
      w635183.le
    rwa [one_div_mul_cancel w635183.ne'] at this
  have w178376 : ρ * G h ≤ ρ' := by
    have := mul_le_mul_of_nonneg_right (min_le_right _ _ : ρ ≤ ρ' / G h)
        (by linarith : (0 : ℝ) ≤ G h)
    rwa [div_mul_cancel₀ _ (by linarith)] at this
  have w052486 : ρ ≤ ρ' := by nlinarith
  have w732275 : (1 : ℝ) ≤ ((Q : ℝ) + 2) ^ G' g₀ := one_le_pow₀ (by linarith [Q.cast_nonneg (α := ℝ)])
  refine ⟨ρ, ?_, ?_⟩
  · have w369139 : (0 : ℝ) ≤ ((Q : ℝ) + 2) ^ G' g₀ := by linarith
    rw [hρ, mul_min_of_nonneg _ _ w369139, mul_min_of_nonneg _ _ w369139]
    refine le_min (le_min (by linarith) ?_) ?_
    · rw [mul_one_div, le_div_iff₀ w635183, one_mul]
      exact_mod_cast w831488
    · rw [← mul_div_assoc, le_div_iff₀ (by linarith), one_mul]
      have h1 : ((G h * (k' + 2) ^ G N : ℕ) : ℝ) ≤ ((Q    + 2) ^ G' g₀ : ℕ) := Nat.cast_le.2 hL2
      push_cast at h1
      have h2 := mul_le_mul_of_nonneg_left w659815 (by linarith : (0 : ℝ) ≤ G h)
      nlinarith
  intro F _ _ J γ' c z τ M hP hγ' w619423 w225853
  have w632629 : 0 ≤ J := by
    have h1 := ((w727006 F).2 (G' g₀)).1
    exact (pos_of_mul_pos_right (lt_of_lt_of_le one_pos (h1.trans hP.w630835)) w401770.le).le
  have hr₀ : (1 / g : ℝ) * g = 1 := one_div_mul_cancel hg0.ne'
  have hr₀r : (1 / g : ℝ) ≤ r := by rw [div_le_iff₀ hg0]; linarith [mul_comm (g : ℝ) r]
  obtain ⟨H, hH, hhom, w734129, w000881⟩ := w878331 w727006 cancel up bound short den num e u n k
      b a' κ E g c₀ W Γ
    k' (G' g₀) (1 / g) ρ ρ' hn hg (w236842 hden) (fun l => w236842 (hnum l)) (by omega)
        (by omega) hc₀ rfl rfl le_rfl w694965
    (by omega) w886819 w401770 w653026 w318309 w178376 w052486 hr₀ F J γ' c z τ M hP hγ' w619423 w225853
  exact ⟨H, hH, hhom, fun i => (w734129 i).trans (mul_le_mul_of_nonneg_right hr₀r w632629), w000881⟩

end w439130.v274497
