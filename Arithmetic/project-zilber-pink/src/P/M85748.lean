module
public import P.M02841
import P.M83253

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical w152346
open Fintype (card)
noncomputable section

structure w036615 (X : Type) (J z : ℕ) where
  t : Fin J → X → ℤ
  h : Fin J → ℤ
  dg : Bool → Fin (z + 1) → X → SignType

abbrev w053045 (J z : ℕ) := Fin J ⊕ Option (Fin 3 × Fin (z + 1))

variable {X w865836 : Type} {J z : ℕ}
def w036615.v219170 (B : w036615 X J z) (lo hi : ℕ) (c : Fin 3) (k : Fin (z + 1)) (x : X) : SignType × ℤ :=
  ![(B.dg false k x, (lo : ℤ) - k.1), (B.dg true k x, -((hi : ℤ) + k.1)), (-B.dg false k x, (lo : ℤ) - k.1)] c
def w036615.term (B : w036615 X J z) (lo hi i : ℕ) (I : X → Prop) (x : X) : w053045 J z → w654877 :=
  Sum.elim (fun j => (B.t j x : w654877) * mono i (1, -B.h j)) fun o =>
    o.elim (v777704 (I x)) fun d => mono i (B.v219170 lo hi d.1 d.2 x)
def w036615.Spec (B : w036615 X J z) (lo hi acc : ℕ) (I : X → Prop) : Prop :=
  (∀ j, -(lo : ℤ) ≤ B.h j ∧ B.h j < hi) ∧ ∀ x, (v777704 (I x) : ℚ) = ∑ j, (2 : ℚ) ^ B.h j * B.t j x +
      ∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) + ∑ k, ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) ∧
    |∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)| ≤ 1 / 2 ^ acc

private lemma w388519 {E : ℤ} {lo acc : ℕ} (h : |(E : ℚ) / 2 ^ lo| ≤ 1 / 2 ^ acc) (hz : lo ≤ acc + z) :
    |E| ≤ 2 ^ z := by
  have h2 : (0 : ℚ) < 2 ^ acc := by positivity
  rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ lo), div_le_div_iff₀ (by positivity) h2, one_mul] at h
  have h3 : (2 : ℚ) ^ lo ≤ 2 ^ z * 2 ^ acc := by
    rw [← pow_add, add_comm]; exact pow_le_pow_right₀ one_le_two hz
  have : |(E : ℚ)| ≤ 2 ^ z := le_of_mul_le_mul_right (h.trans h3) h2
  exact_mod_cast this

theorem w279090 {I : X → Prop} {_ : DecidablePred I} {w767388 : (X → ℤ) → Prop} {lo hi acc : ℕ}
    (h : v092584 (fun x => if I x then 1 else 0) w767388 J lo hi acc z) (hz : lo ≤ acc + z) :
    ∃ B : w036615 X J z, (∀ j, w767388 (B.t j)) ∧ B.Spec lo hi acc I := by
  obtain ⟨t, e, E, Z, h1, h2⟩ := h
  choose w544493 w177687 using fun x => w480219 (w388519 (h2 x).2.1 hz)
  choose w517678 w522437 using fun x => w480219 (h2 x).2.2
  have w392112 : ∀ x, ∑ k : Fin (z + 1), ((w544493 x k : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) = (E x : ℚ) / 2 ^ lo := by
    intro x; rw [w177687 x]; push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, mul_div_assoc]
  have sZ : ∀ x, ∑ k : Fin (z + 1), ((w517678 x k : ℤ) : ℚ) * 2 ^ (hi + k.1) = 2 ^ hi * (Z x : ℚ) := by
    intro x; rw [w522437 x]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add]; ring
  refine ⟨⟨t, e, fun c k x => cond c (w517678 x k) (w544493 x k)⟩, fun j => (h1 j).1, fun j => (h1 j).2, fun x => ?_⟩
  dsimp only
  simp only [Bool.cond_false, Bool.cond_true, w392112, sZ]
  refine ⟨?_, (h2 x).2.1⟩
  rw [← (h2 x).1]; by_cases hx : I x <;> simp [v777704, hx]

def v253188 [Fintype w865836] (st : w865836 → w053045 J z) (c : Fin 3) : ℕ := #{b | ∃ k, st b = .inr (some (c, k))}
def w806907 [Fintype w865836] (κ : ℕ) (s : w599270) (st : w865836 → w053045 J z) : Prop :=
  s.elim ((∀ b, st b ≠ .inr none) ∧ v253188 st 2 = 0 ∧ v253188 st 0 ≤ κ ∧ v253188 st 1 ≤ κ) fun c =>
    cond c ((∀ b, st b ≠ .inr none) ∧ v253188 st 2 = 0 ∧ v253188 st 0 ≤ κ ∧ κ < v253188 st 1)
      ((∀ b j, st b ≠ .inl j) ∧ v253188 st 1 = 0 ∧ κ < v253188 st 0)
def w036615.v333374 [Fintype w865836] (B : w036615 X J z) (lo hi i κ : ℕ) (I : X → Prop) (x : w865836 → X) (s : w599270) : w654877 :=
  ∑ st : w865836 → w053045 J z, v777704 (w806907 κ s st) * ∏ b, B.term lo hi i I (x b) (st b)

private def w673439 (c : Fin 3) (s : w053045 J z) : Prop := ∃ k, s = .inr (some (c, k))
private def w352438 (s : w053045 J z) : Prop := (∀ j, s ≠ .inl j) ∧ ¬ w673439 1 s
private def w491260 (s : w053045 J z) : Prop := s ≠ .inr none ∧ ¬ w673439 2 s

section values
variable {B : w036615 X J z} {lo hi acc i : ℕ} {I : X → Prop}

private def w036615.v670591 (B : w036615 X J z) (lo : ℕ) (x : X) : ℚ := ∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)

private lemma w313903 (x : X) (j : Fin J) : ev (B.term lo hi i I x (.inl j)) = 2 ^ B.h j * B.t j x := by
  simp [w036615.term, w254328, w259485, w908509, mul_comm]
private lemma w052377 (x : X) : ev (B.term lo hi i I x (.inr none)) = v777704 (I x) := by
  simp [w036615.term, w154589]
private lemma w016007 (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (0, k)))) = ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) := by
  simp [w036615.term, w036615.v219170, w259485]
private lemma w373186 (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (1, k)))) = ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) := by
  simp [w036615.term, w036615.v219170, w259485, ← zpow_natCast]
private lemma w547200 (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (2, k)))) = -(((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := by
  simp [w036615.term, w036615.v219170, w259485]

private lemma w085497 (f : w053045 J z → ℚ) : ∑ s, f s = ∑ j, f (.inl j) + (f (.inr none) +
    (∑ k, f (.inr (some (0, k))) + ∑ k, f (.inr (some (1, k))) + ∑ k, f (.inr (some (2, k))))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three]

private lemma w810832 (x : X) (v : Bool) :
    ∑ s, v777704 (v = decide (w673439 0 s)) * (v777704 (w352438 s) * ev (B.term lo hi i I x s)) =
      cond v (B.v670591 lo x) (v777704 (I x) - B.v670591 lo x) := by
  rw [w085497]
  simp only [w313903, w052377, w016007, w373186, w547200]
  cases v <;> simp [w673439, w352438, w036615.v670591, v777704]
  ring

private lemma w889776 (h : B.Spec lo hi acc I) (x : X) (v : Bool) :
    ∑ s, v777704 (v = decide (w673439 0 s)) * (v777704 (w491260 s) * ev (B.term lo hi i I x s)) =
      cond v (B.v670591 lo x) (v777704 (I x) - B.v670591 lo x) := by
  rw [w085497]
  simp only [w313903, w052377, w016007, w373186, w547200]
  cases v
  · have e := (h.2 x).1
    simp only [v777704] at e
    simp at e
    simp [w673439, w491260, w036615.v670591, v777704]
    linarith
  · simp [w673439, w491260, w036615.v670591, v777704]

private lemma w588392 (x : X) {s : w053045 J z} (hs : w673439 1 s) : w160857 hi (ev (B.term lo hi i I x s)) := by
  obtain ⟨k, rfl⟩ := hs
  rw [w373186]
  refine ⟨(B.dg true k x : ℤ) * 2 ^ k.1, ?_⟩
  push_cast; rw [zpow_natCast, pow_add]; ring

private lemma w167293 (h : B.Spec lo hi acc I) (x : X) (s : w053045 J z) :
    w160857 (-lo) (ev (B.term lo hi i I x s)) := by
  have hE : ∀ k : Fin (z + 1), w160857 (-lo) (((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := fun k =>
    ⟨(B.dg false k x : ℤ) * 2 ^ k.1, by push_cast; rw [zpow_sub₀ two_ne_zero, zpow_neg, zpow_natCast, zpow_natCast]; ring⟩
  rcases s with j | _ | ⟨c, k⟩
  · rw [w313903]
    refine ⟨2 ^ (B.h j + lo).toNat * B.t j x, ?_⟩
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by linarith [(h.1 j).1]), ← mul_assoc, ← zpow_add₀ two_ne_zero]
    ring_nf
  · rw [w052377]; exact w747128 (w164641 _) (by simp)
  · fin_cases c
    · show w160857 _ (ev (B.term lo hi i I x (.inr (some (0, k)))))
      exact (w016007 x k).symm ▸ hE k
    · show w160857 _ (ev (B.term lo hi i I x (.inr (some (1, k)))))
      exact w747128 (w588392 x ⟨k, rfl⟩) (by omega)
    · show w160857 _ (ev (B.term lo hi i I x (.inr (some (2, k)))))
      rw [w547200]
      have := w708416 w760507 (hE k)
      rwa [zero_sub] at this

private lemma w120262 (x : X) (s : w053045 J z) : w988864 i (i + 1) (B.term lo hi i I x s) := by
  rcases s with j | _ | d
  · exact (w988864.v456241 _).mul (w468855 _ le_rfl (Nat.lt_succ_self i))
  · exact (w849728.v777704 _).f670928
  · exact w468855 _ le_rfl (Nat.lt_succ_self i)

variable [Fintype w865836] {κ : ℕ}

private lemma w249547 (x : w865836 → X) (s : w599270) : ev (B.v333374 lo hi i κ I x s) =
    ∑ st : w865836 → w053045 J z, v777704 (w806907 κ s st) * ∏ b, ev (B.term lo hi i I (x b) (st b)) := by
  rw [w036615.v333374, ev, w009241]
  refine Finset.sum_congr rfl fun st _ => ?_
  change ev _ = _
  rw [w254328, w154589, w336985]

private lemma w385198 (st : w865836 → w053045 J z) (c : Fin 3) : v253188 st c = #{b | w673439 c (st b)} := by
  unfold v253188 w673439; convert rfl

private lemma w427956 (w : ℕ → Prop) (L : w053045 J z → Prop) (g : w865836 → w053045 J z → ℚ) :
    ∑ st : w865836 → w053045 J z, v777704 ((∀ b, L (st b)) ∧ w (v253188 st 0)) * ∏ b, g b (st b) =
      ∑ S : w865836 → Bool, v777704 (w #{b | S b = true}) *
        ∏ b, ∑ s, v777704 (S b = decide (w673439 0 s)) * (v777704 (L s) * g b s) := by
  simp_rw [← w763400, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun st _ => ?_
  simp_rw [Finset.prod_mul_distrib, w781523]
  have e : ∀ S : w865836 → Bool, (∀ b, S b = decide (w673439 0 (st b))) ↔ S = fun b => decide (w673439 0 (st b)) :=
    fun S => funext_iff.symm
  simp_rw [w279204 (e _), mul_left_comm _ (v777704 (_ = _)), w967944, ← mul_assoc, w123454, w385198]
  simp [and_comm]

private lemma w185243 {st : w865836 → w053045 J z} {c : Fin 3} : v253188 st c = 0 ↔ ∀ b, ¬ w673439 c (st b) := by
  rw [w385198, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp

private lemma w969524 (x : w865836 → X) : ev (B.v333374 lo hi i κ I x (some false)) =
    ∑ S : w865836 → Bool, v777704 (κ < #{b | S b = true}) *
      ∏ b, cond (S b) (B.v670591 lo (x b)) (v777704 (I (x b)) - B.v670591 lo (x b)) := by
  rw [w249547]
  have e : ∀ st : w865836 → w053045 J z, w806907 κ (some false) st ↔ (∀ b, w352438 (st b)) ∧ κ < v253188 st 0 := by
    intro st
    simp only [w806907, Option.elim_some, Bool.cond_false, w352438, w185243, forall_and, and_assoc]
  simp_rw [w279204 (e _)]
  rw [w427956 (κ < ·) w352438 fun b s => ev (B.term lo hi i I (x b) s)]
  simp_rw [w810832]

private lemma w893337 (h : B.Spec lo hi acc I) (x : w865836 → X) :
    ev (B.v333374 lo hi i κ I x none) + ev (B.v333374 lo hi i κ I x (some true)) =
    ∑ S : w865836 → Bool, v777704 (#{b | S b = true} ≤ κ) *
      ∏ b, cond (S b) (B.v670591 lo (x b)) (v777704 (I (x b)) - B.v670591 lo (x b)) := by
  rw [w249547, w249547, ← Finset.sum_add_distrib]
  have e : ∀ st : w865836 → w053045 J z, (v777704 (w806907 κ none st) : ℚ) + v777704 (w806907 κ (some true) st) =
      v777704 ((∀ b, w491260 (st b)) ∧ v253188 st 0 ≤ κ) := by
    intro st
    by_cases hc : v253188 st 1 ≤ κ
    · rw [w689352 (p := w806907 κ (some true) st) fun ha => absurd ha.2.2.2 (not_lt.mpr hc), add_zero]
      exact w279204 (by simp [w806907, w491260, hc, w185243, forall_and, and_assoc])
    · rw [w689352 (p := w806907 κ none st) fun ha => hc ha.2.2.2, zero_add]
      exact w279204 (by simp [w806907, w491260, not_le.mp hc, w185243, forall_and, and_assoc])
  simp_rw [← add_mul, e]
  rw [w427956 (· ≤ κ) w491260 fun b s => ev (B.term lo hi i I (x b) s)]
  simp_rw [w889776 h]

private lemma w479556 (h : B.Spec lo hi acc I) (x : w865836 → X) :
    ∑ s, ev (B.v333374 lo hi i κ I x s) = v777704 (∀ b, I (x b)) := by
  rw [w010025, ← add_assoc, w893337 h, w969524, ← Finset.sum_add_distrib]
  have e : ∀ n : ℕ, (v777704 (n ≤ κ) : ℚ) + v777704 (κ < n) = 1 := fun n => by
    rcases le_or_gt n κ with hn | hn
    · simp [v777704, hn, hn.not_gt]
    · simp [v777704, hn, hn.not_ge]
  simp_rw [← add_mul, e, one_mul]
  rw [w763400 (fun b v => cond v (B.v670591 lo (x b)) (v777704 (I (x b)) - B.v670591 lo (x b)))]
  simp [w781523]

private lemma w533457 (h : B.Spec lo hi acc I) (x : w865836 → X) :
    |ev (B.v333374 lo hi i κ I x (some false))| ≤ 2 ^ (2 * card w865836) / 2 ^ (acc * κ) := by
  set g : w865836 → w599270 → ℚ := fun b t => t.elim (v777704 (I (x b)) - B.v670591 lo (x b)) fun c => cond c 0 (B.v670591 lo (x b))
  have hs : ∀ b, ∑ t, g b t = v777704 (I (x b)) := fun b => by simp [g]
  have e := w283562 (fun S : w865836 → Bool => (v777704 (κ < #{b | S b = true}) : ℚ)) g
  simp only [hs, decide_eq_true_eq] at e
  rw [w969524]
  refine (congrArg abs e).symm.le.trans (w887071 g (fun b => ?_) fun b => (h.2 (x b)).2)
  rw [hs]; unfold v777704; split_ifs <;> simp

private lemma w225822 (h : B.Spec lo hi acc I) (x : w865836 → X) (s : w599270) {n : ℕ}
    (hn : ∀ st : w865836 → w053045 J z, w806907 κ s st → n ≤ v253188 st 1) :
    w160857 (hi * n - lo * card w865836) (ev (B.v333374 lo hi i κ I x s)) := by
  rw [w249547]
  refine w156430 fun st _ => ?_
  by_cases ha : w806907 κ s st
  · rw [w147641 ha, one_mul]
    have hk : ∀ b, w160857 ((if w673439 1 (st b) then (hi : ℤ) else 0) - lo) (ev (B.term lo hi i I (x b) (st b))) := by
      intro b
      split_ifs with hb
      · exact w747128 (w588392 _ hb) (by omega)
      · rw [zero_sub]; exact w167293 h _ _
    refine w747128 (w242342 _ hk) ?_
    have hn' := hn st ha
    rw [w385198] at hn'
    rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
    have : (hi : ℤ) * n ≤ #{b | w673439 1 (st b)} * hi := by rw [mul_comm]; gcongr
    linarith
  · rw [w689352 ha, zero_mul]; exact w760507
end values

theorem w344239 [Fintype w865836] {B : w036615 X J z} {lo hi acc D i κ : ℕ} {I : X → Prop} (h : B.Spec lo hi acc I)
    {p : w049791} (h1 : p.e + 2 * card w865836 ≤ acc * κ) (h2 : lo * card w865836 ≤ p.b) (h3 : p.ζ + lo * card w865836 ≤ hi * κ)
    (x : w865836 → X) (h4 : ∀ s, w225675 D (B.v333374 lo hi i κ I x s) ≤ 2 ^ p.m) :
    w279396 D i p (∀ b, I (x b)) (B.v333374 lo hi i κ I x) := by
  have h2' : (lo : ℤ) * card w865836 ≤ p.b := by exact_mod_cast h2
  have w977972 : (p.ζ : ℤ) + lo * card w865836 ≤ hi * κ := by exact_mod_cast h3
  refine ⟨fun s => w988864.v078602 fun st _ => (w849728.v777704 _).f670928.mul (w988864.v227210 fun b _ => w120262 _ _),
    by rw [w479556 h x]; rfl, (w533457 h x).trans ?_,
    w747128 (w225822 h x _ fun _ _ => Nat.zero_le _) (by push_cast; linarith),
    w747128 (w225822 h x _ fun st hst => hst.2.2.2.le) (by linarith), h4⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

end
end w357961.v810778
