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
  rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ lo), div_le_div_iff₀ (by positivity) (by positivity),
    one_mul] at h
  have h' : |(E : ℚ)| * 2 ^ acc ≤ 2 ^ z * 2 ^ acc :=
    h.trans (by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega))
  exact_mod_cast le_of_mul_le_mul_right h' (by positivity)

theorem w279090 {I : X → Prop} {_ : DecidablePred I} {w767388 : (X → ℤ) → Prop} {lo hi acc : ℕ}
    (h : v092584 (fun x => if I x then 1 else 0) w767388 J lo hi acc z) (hz : lo ≤ acc + z) :
    ∃ B : w036615 X J z, (∀ j, w767388 (B.t j)) ∧ B.Spec lo hi acc I := by
  obtain ⟨t, h, E, Z, ht, hx⟩ := h
  choose w544493 hE using fun x => w480219 (w388519 (hx x).2.1 hz)
  choose w517678 w512847 using fun x => w480219 (hx x).2.2
  have w745764 : ∀ x, ∑ k, ((w544493 x k : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) = E x / 2 ^ lo := fun x => by
    rw [hE x, Int.cast_sum, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_div_assoc]
  have hZ' : ∀ x, ∑ k, ((w517678 x k : ℤ) : ℚ) * 2 ^ (hi + k.1) = 2 ^ hi * Z x := fun x => by
    rw [w512847 x, Int.cast_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [pow_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_left_comm]
  refine ⟨⟨t, h, fun c k x => cond c (w517678 x k) (w544493 x k)⟩, fun j => (ht j).1, fun j => (ht j).2, fun x => ?_⟩
  simp only [Bool.cond_true, Bool.cond_false, w745764, hZ']
  refine ⟨?_, (hx x).2.1⟩
  rw [← (hx x).1, w077934]
  split_ifs with hI <;> simp [hI]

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
private lemma w052377 (x : X) : ev (B.term lo hi i I x (.inr none)) = v777704 (I x) := w154589 _
private lemma w016007 (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (0, k)))) = ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) := by
  simp [w036615.term, w036615.v219170, w259485]
private lemma w373186 (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (1, k)))) = ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) := by
  rw [← zpow_natCast, Nat.cast_add, ← neg_neg ((hi : ℤ) + k.1)]
  exact w259485 _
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
  cases v <;> simp [w673439, w352438, w036615.v670591, sub_eq_add_neg]

private lemma w889776 (h : B.Spec lo hi acc I) (x : X) (v : Bool) :
    ∑ s, v777704 (v = decide (w673439 0 s)) * (v777704 (w491260 s) * ev (B.term lo hi i I x s)) =
      cond v (B.v670591 lo x) (v777704 (I x) - B.v670591 lo x) := by
  rw [w085497, (h.2 x).1, add_right_comm (∑ j, (2 : ℚ) ^ B.h j * B.t j x)]
  simp only [w313903, w052377, w016007, w373186, w547200]
  cases v <;> simp [w673439, w491260, w036615.v670591]

private lemma w588392 (x : X) {s : w053045 J z} (hs : w673439 1 s) : w160857 hi (ev (B.term lo hi i I x s)) := by
  obtain ⟨k, rfl⟩ := hs
  exact ⟨B.dg true k x * 2 ^ k.1, by rw [w373186, zpow_natCast, pow_add]; push_cast; ring⟩

private lemma w167293 (h : B.Spec lo hi acc I) (x : X) (s : w053045 J z) :
    w160857 (-lo) (ev (B.term lo hi i I x s)) := by
  have hE : ∀ k : Fin (z + 1), w160857 (-lo) (((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := fun k =>
    w747128 ⟨B.dg false k x, mul_comm _ _⟩ (by omega)
  rcases s with j | _ | ⟨c, k⟩
  · exact w747128 ⟨_, w313903 x j⟩ (h.1 j).1
  · exact w052377 (B := B) x ▸ w747128 (w164641 _) (by omega)
  · fin_cases c
    · exact w016007 (B := B) x k ▸ hE k
    · exact w747128 (w588392 x ⟨k, rfl⟩) (by omega)
    · simpa [w547200] using w708416 w760507 (hE k)

private lemma w120262 (x : X) (s : w053045 J z) : w988864 i (i + 1) (B.term lo hi i I x s) := by
  rcases s with j | _ | d
  · exact (w988864.v456241 _).mul (w468855 _ le_rfl i.lt_succ_self)
  · exact (w849728.v777704 _).f670928
  · exact w468855 _ le_rfl i.lt_succ_self

variable [Fintype w865836] {κ : ℕ}

private lemma w249547 (x : w865836 → X) (s : w599270) : ev (B.v333374 lo hi i κ I x s) =
    ∑ st : w865836 → w053045 J z, v777704 (w806907 κ s st) * ∏ b, ev (B.term lo hi i I (x b) (st b)) :=
  (w009241 _ _).trans (sum_congr rfl fun st _ => by rw [← ev, w254328, w154589, w336985])

private lemma w385198 (st : w865836 → w053045 J z) (c : Fin 3) : v253188 st c = #{b | w673439 c (st b)} := by
  unfold v253188 w673439
  congr

private lemma w427956 (w : ℕ → Prop) (L : w053045 J z → Prop) (g : w865836 → w053045 J z → ℚ) :
    ∑ st : w865836 → w053045 J z, v777704 ((∀ b, L (st b)) ∧ w (v253188 st 0)) * ∏ b, g b (st b) =
      ∑ S : w865836 → Bool, v777704 (w #{b | S b = true}) *
        ∏ b, ∑ s, v777704 (S b = decide (w673439 0 s)) * (v777704 (L s) * g b s) := by
  simp only [← w763400, prod_mul_distrib, w781523, ← funext_iff, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp only [mul_left_comm (v777704 (w _) : ℚ), w967944, decide_eq_true_eq]
  rw [← w123454, mul_assoc, w385198]

private lemma w185243 {st : w865836 → w053045 J z} {c : Fin 3} : v253188 st c = 0 ↔ ∀ b, ¬ w673439 c (st b) := by
  simp [v253188, w673439]

private lemma w969524 (x : w865836 → X) : ev (B.v333374 lo hi i κ I x (some false)) =
    ∑ S : w865836 → Bool, v777704 (κ < #{b | S b = true}) *
      ∏ b, cond (S b) (B.v670591 lo (x b)) (v777704 (I (x b)) - B.v670591 lo (x b)) := by
  simp only [← w810832 (hi := hi) (i := i)]
  rw [w249547, ← w427956 (κ < ·) w352438 fun b => fun s => ev (B.term lo hi i I (x b) s)]
  refine sum_congr rfl fun st _ => congrArg (· * _) (w279204 ?_)
  simp only [w806907, Option.elim, Bool.cond_false, w185243, w352438, forall_and, and_assoc]

private lemma w893337 (h : B.Spec lo hi acc I) (x : w865836 → X) :
    ev (B.v333374 lo hi i κ I x none) + ev (B.v333374 lo hi i κ I x (some true)) =
    ∑ S : w865836 → Bool, v777704 (#{b | S b = true} ≤ κ) *
      ∏ b, cond (S b) (B.v670591 lo (x b)) (v777704 (I (x b)) - B.v670591 lo (x b)) := by
  simp only [← w889776 (i := i) h]
  rw [w249547, w249547, ← w427956 (· ≤ κ) w491260 fun b => fun s => ev (B.term lo hi i I (x b) s),
    ← sum_add_distrib]
  refine sum_congr rfl fun st _ => ?_
  rw [← add_mul]
  congr 1
  simp only [w806907, Option.elim, Bool.cond_true, w185243, w491260, forall_and, and_assoc, ← not_le]
  by_cases h1 : v253188 st 1 ≤ κ <;> simp [h1, -not_le]

private lemma w479556 (h : B.Spec lo hi acc I) (x : w865836 → X) :
    ∑ s, ev (B.v333374 lo hi i κ I x s) = v777704 (∀ b, I (x b)) := by
  rw [w010025, ← add_assoc, w893337 h, w969524, ← sum_add_distrib]
  have w313712 : ∀ n : ℕ, (v777704 (n ≤ κ) + v777704 (κ < n) : ℚ) = 1 := fun n => by
    by_cases hn : n ≤ κ <;> simp [hn, ← not_le]
  simp only [← add_mul, w313712, one_mul]
  rw [w763400 fun b v => cond v (B.v670591 lo (x b)) (v777704 (I (x b)) - B.v670591 lo (x b)), ← w781523]
  simp

private lemma w533457 (h : B.Spec lo hi acc I) (x : w865836 → X) :
    |ev (B.v333374 lo hi i κ I x (some false))| ≤ 2 ^ (2 * card w865836) / 2 ^ (acc * κ) := by
  let g : w865836 → w599270 → ℚ := fun b s => s.elim (v777704 (I (x b)) - B.v670591 lo (x b)) fun c => cond c 0 (B.v670591 lo (x b))
  have hg : ∀ b, ∑ t, g b t = v777704 (I (x b)) := fun b => by simp [g]
  have hS := w283562 (fun S => v777704 (κ < #{b | S b = true})) g
  simp only [decide_eq_true_eq, hg] at hS
  rw [w969524]
  refine (hS.symm ▸ w887071 g (fun b => ?_) fun b => (h.2 (x b)).2 :)
  rw [hg]
  by_cases hI : I (x b) <;> simp [hI]

private lemma w225822 (h : B.Spec lo hi acc I) (x : w865836 → X) (s : w599270) {n : ℕ}
    (hn : ∀ st : w865836 → w053045 J z, w806907 κ s st → n ≤ v253188 st 1) :
    w160857 (hi * n - lo * card w865836) (ev (B.v333374 lo hi i κ I x s)) := by
  rw [w249547]
  refine w156430 fun st _ => ?_
  by_cases hst : w806907 κ s st
  swap
  · rw [w689352 hst, zero_mul]
    exact w760507
  have hfac : ∀ b, w160857 ((if w673439 1 (st b) then (hi : ℤ) else 0) - lo) (ev (B.term lo hi i I (x b) (st b))) := by
    intro b
    split_ifs with hb
    · exact w747128 (w588392 _ hb) (by omega)
    · exact zero_sub (lo : ℤ) ▸ w167293 h _ _
  rw [w147641 hst, one_mul]
  refine w747128 (w242342 univ hfac) ?_
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul,
    mul_comm _ (lo : ℤ), mul_comm _ (hi : ℤ)]
  gcongr
  exact w385198 st 1 ▸ hn st hst
end values

theorem w344239 [Fintype w865836] {B : w036615 X J z} {lo hi acc D i κ : ℕ} {I : X → Prop} (h : B.Spec lo hi acc I)
    {p : w049791} (h1 : p.e + 2 * card w865836 ≤ acc * κ) (h2 : lo * card w865836 ≤ p.b) (h3 : p.ζ + lo * card w865836 ≤ hi * κ)
    (x : w865836 → X) (h4 : ∀ s, w225675 D (B.v333374 lo hi i κ I x s) ≤ 2 ^ p.m) :
    w279396 D i p (∀ b, I (x b)) (B.v333374 lo hi i κ I x) where
  f670928 _ := w988864.v078602 fun _ _ => (w849728.v777704 _).f670928.mul (w988864.v227210 fun _ _ => w120262 _ _)
  sum := w479556 h x
  small := (w533457 h x).trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul, add_comm]
    exact pow_le_pow_right₀ one_le_two h1)
  pole := by
    have : (lo : ℤ) * card w865836 ≤ p.b := by exact_mod_cast h2
    exact w747128 (w225822 h x _ fun _ _ => Nat.zero_le _) (by push_cast; linarith)
  div := by
    have : (p.ζ : ℤ) + lo * card w865836 ≤ hi * κ := by exact_mod_cast h3
    exact w747128 (w225822 h x _ fun _ hst => hst.2.2.2.le) (by linarith)
  norm := h4

end
end w357961.v810778
