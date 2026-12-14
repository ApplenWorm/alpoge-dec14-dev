module

public import P.M80103

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w534253.w357961.w080701.w695525
open _root_.w357961 _root_.w357961.w080701

open w903466

section w206550

variable {ι : Type} {n : ℕ}

def v440542 (A : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) : ℝ≥0 :=
  ∑ j : Fin n, if m ≤ (j : ℕ) then A (l, j) else 0

theorem w562762 (A B : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) :
    v440542 (A + B) l m = v440542 A l m + v440542 B l m := by
  simp only [v440542, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

theorem w297690 (A : ι × Fin n → ℝ≥0) (l : ι) {m : ℕ} {j : Fin n} (h : m ≤ j) :
    A (l, j) ≤ v440542 A l m := by
  simpa [h, v440542] using Finset.single_le_sum (f := fun j : Fin n => if m ≤ (j : ℕ) then A (l, j)
    else 0) (fun _ _ => zero_le) (Finset.mem_univ j)

theorem w319529 {A : ι × Fin n → ℝ≥0} {l : ι} {m : ℕ}
    (h : ∀ j : Fin n, m ≤ j → A (l, j) = 0) : v440542 A l m = 0 :=
  Finset.sum_eq_zero fun j _ => by split_ifs with hj; exacts [h j hj, rfl]

variable [DecidableEq ι]

theorem w050630 (l₀ : ι) (j₀ : Fin n) (t : ℝ≥0) (l : ι) (m : ℕ) :
    v440542 (Pi.single (l₀, j₀) t) l m = if l = l₀ ∧ m ≤ j₀ then t else 0 := by
  rw [v440542, Finset.sum_eq_single j₀ (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
  by_cases hl : l = l₀ <;> by_cases hm : m ≤ (j₀ : ℕ) <;> simp [Pi.single_apply, hl, hm]

variable [Fintype ι]

private def size (A : ι × Fin n → ℝ≥0) : ℕ := (Finset.univ.filter fun q => A q ≠ 0).card

private theorem split (C : ι × Fin n → ℝ≥0) (q : ι × Fin n) {t : ℝ≥0} (ht : t ≤ C q) :
    C = Pi.single q t + (C - Pi.single q t) ∧ size (C - Pi.single q t) ≤ size C ∧
      (t = C q → C q ≠ 0 → size (C - Pi.single q t) < size C) := by
  have sub : (Finset.univ.filter fun r => (C - Pi.single q t : ι × Fin n → ℝ≥0) r ≠ 0) ⊆
      Finset.univ.filter fun r => C r ≠ 0 := fun r => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fun h h0 => h (by simp [h0])
  refine ⟨funext fun r => ?_, Finset.card_le_card sub, fun e h0 =>
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).2 ⟨q, by simpa using h0, by simp [e]⟩)⟩
  by_cases hr : r = q
  · subst hr; simp [add_tsub_cancel_of_le ht]
  · simp [Pi.single_apply, hr]

theorem w576666 (i : ℕ) {P : (ι × Fin n → ℝ≥0) → (ι × Fin n → ℝ≥0) → Prop}
    (add : ∀ A B A' B', P A B → P A' B' → P (A + A') (B + B')) (zero : ∀ B, P 0 B)
    (low : ∀ l (j : Fin n) t, (j : ℕ) < i → P (Pi.single (l, j) t) 0)
    (pair : ∀ l (j j' : Fin n) t, (j : ℕ) ≤ j' + i → P (Pi.single (l, j) t) (Pi.single (l, j') t))
    {A B : ι × Fin n → ℝ≥0} (h : ∀ l m, v440542 A l (m + i) ≤ v440542 B l m) : P A B := by
  induction hs : size A + size B using Nat.strong_induction_on generalizing A B with
  | _ s ih =>
  by_cases hA : A = 0
  · exact hA ▸ zero B
  obtain ⟨⟨l, j⟩, hq⟩ : ∃ q, A q ≠ 0 := by by_contra! c; exact hA (funext c)
  obtain ⟨k, hk, top⟩ := Finset.exists_max_image (Finset.univ.filter fun k : Fin n => A (l, k) ≠ 0)
    (fun k => (k : ℕ)) ⟨j, by simpa using hq⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk top
  have top' : ∀ k' : Fin n, (k : ℕ) < k' → A (l, k') = 0 := fun k' hk' => by_contra fun c => by
    have := top k' c; omega
  rcases lt_or_ge (k : ℕ) i with hki | hki
  · obtain ⟨e, -, lt⟩ := split A (l, k) le_rfl
    have key := add _ _ _ _ (low l k (A (l, k)) hki) (ih _ (hs ▸ Nat.add_lt_add_right (lt rfl hk) _)
      (B := B) (fun l' m => le_add_self.trans ((w562762 _ _ _ _).symm.trans_le (e ▸ h l' m))) rfl)
    rwa [← e, zero_add] at key
  obtain ⟨k', hk', hB⟩ : ∃ k' : Fin n, (k : ℕ) - i ≤ k' ∧ B (l, k') ≠ 0 := by
    by_contra! c
    have := (w297690 A l (le_refl (k : ℕ))).trans (Nat.sub_add_cancel hki ▸ h l ((k : ℕ) - i))
    exact hk (le_antisymm (w319529 (fun j hj => c j hj) ▸ this) zero_le)
  obtain ⟨eA, w975141, w374557⟩ := split A (l, k) (min_le_left (A (l, k)) (B (l, k')))
  obtain ⟨eB, w131807, w864618⟩ := split B (l, k') (min_le_right (A (l, k)) (B (l, k')))
  set t := min (A (l, k)) (B (l, k'))
  have key := add _ _ _ _ (pair l k k' t (by omega)) (ih _ ?_ (A := A - Pi.single (l, k) t)
    (B := B - Pi.single (l, k') t) (fun l' m => ?_) rfl)
  · rwa [← eA, ← eB] at key
  · rcases min_choice (A (l, k)) (B (l, k')) with e | e
    · exact hs ▸ Nat.add_lt_add_of_lt_of_le (w374557 e hk) w131807
    · exact hs ▸ Nat.add_lt_add_of_le_of_lt w975141 (w864618 e hB)
  have hm := h l' m
  rw [eA, eB, w562762, w562762, w050630, w050630] at hm
  by_cases c1 : l' = l ∧ m + i ≤ k <;> by_cases c2 : l' = l ∧ m ≤ k'
  · rw [if_pos c1, if_pos c2] at hm; exact (add_le_add_iff_left t).1 hm
  · exact absurd ⟨c1.1, by omega⟩ c2
  · have : ¬m + i ≤ k := fun hh => c1 ⟨c2.1, hh⟩
    obtain rfl := c2.1
    rw [w319529 fun j' hj' => by simp [top' j' (by omega)]]; exact zero_le
  · rwa [if_neg c1, if_neg c2, zero_add, zero_add] at hm

end w206550

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def w681938 (κ : ZMod (p ^ n)) (x y : w583508 W n) : Prop :=
  ∀ E E', w369767 (v908891 E E') → x (fun ω => E ω + κ * E' ω) ⊞₂ y E' = x E ⊞₂ y E'

theorem w440379 {E E' : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E E')) (β : (ZMod (p ^ n))ˣ)
    (κ : ZMod (p ^ n)) : w369767 (v908891 (fun ω => β * E ω + κ * E' ω) E') :=
  hE.w381272 fun c => (Units.mulLeft β).trans (Equiv.addRight (κ * c))

theorem w089268 {E E' : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E E')) (κ : ZMod (p ^ n)) :
    w369767 (v908891 (fun ω => E ω + κ * E' ω) E') :=
  hE.w153800 fun c => κ * c

theorem w681938.smul {κ : ZMod (p ^ n)} {x y : w583508 W n} (h : w681938 κ x y) (t : ℝ≥0) :
    w681938 κ (fun E => t • x E) fun E => t • y E :=
  fun E E' hE => by rw [← w658576, ← w658576, h E E' hE]

theorem w681938.mul {κ : ZMod (p ^ n)} {x y : w583508 W n} (h : w681938 κ x y) (χ : ZMod (p ^ n)) :
    w681938 (κ * χ) x y := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have key : ∀ m : ℕ, w681938 (κ * (m : ZMod (p ^ n))) x y := fun m => by
    induction m with
    | zero => intro E E' _; simp
    | succ m ih =>
      intro E E' hE
      have e : (fun ω => E ω + κ * ((m + 1 : ℕ) : ZMod (p ^ n)) * E' ω) =
          fun ω => E ω + κ * m * E' ω + κ * E' ω := by funext ω; push_cast; ring
      rw [e, h _ _ (w089268 hE (κ * m)), ih E E' hE]
  simpa using key χ.val

theorem w681938.congr {κ : ZMod (p ^ n)} {x y x' y' : w583508 W n} (h : w681938 κ x y)
    (hx : ∀ E, w369767 E → x' E = x E) (hy : ∀ E, w369767 E → y' E = y E) :
    w681938 κ x' y' := fun E E' hE => by
  rw [hx _ (w089268 hE κ).v206528, hx _ hE.v206528, hy _ hE.snd]; exact h E E' hE

theorem w860638 {x y : w583508 W n} : w681938 1 x y ↔ Le x y := by simp only [w681938, Le, one_mul]

theorem w483393 {l : ℝ} (T : v501792 D n η l) (i : Fin 2) (χ : ZMod (p ^ n)) {j j' : ℕ}
    (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) :
    w681938 ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (T.G j) (T.G j') := by
  have := i.2
  rcases le_or_gt j j' with w610183 | w610183
  · rw [← one_mul ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)]
    exact (w860638.2 (T.w515524 j j' w610183 hj')).mul _
  · obtain rfl : j = j' + 1 := by omega
    rw [show (i : ℕ) = 1 by omega, pow_one]
    exact w681938.mul (fun L L' hL => T.w284158 j' (by omega) L L' hL) χ

variable [W.IsDense] (T : ∀ l : Λ, v501792 D n η l) (h : w733118 p η Λ)

include h

omit T in
theorem w703333 {T : ∀ l : Λ, v501792 D n η l} {E E' : w131897 → ZMod (p ^ n)} (hE : w369767 (v908891 E E'))
    {x x' y y' : W.M.F} (hx : x ∈ v439092 T E) (hx' : x' ∈ v439092 T E) (hy : y ∈ v439092 T E')
    (hy' : y' ∈ v439092 T E') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  have c := fun {E₀ : w131897 → ZMod (p ^ n)} (h₀ : w369767 E₀) {z} (hz : z ∈ v439092 T E₀) => w768998 h₀ h hz
  exact (w986775 hE.v255836 (c hE.v206528 hx).1 (c hE.v206528 hx').1
    (c hE.v206528 ((w031901 T hE.v206528 h).box _ hx _ hx')).1
    (c hE.v206528 hx).2 (c hE.v206528 hx').2 (c hE.snd hy).2 (c hE.snd hy').2).2.2.symm

open Classical in
theorem w870422 (i : Fin 2) (χ : ZMod (p ^ n)) {A B : Λ × Fin n → ℝ≥0}
    (hAB : ∀ l m, v440542 A l (m + i) ≤ v440542 B l m) :
    w681938 ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (w691392 T A) (w691392 T B) := by
  refine w576666 (i : ℕ)
    (P := fun A B => w681938 ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (w691392 T A) (w691392 T B)) ?_ ?_ ?_ ?_ hAB
  · intro A B A' B' hA hA' E E' hE
    have h1 := w089268 hE ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)
    rw [w952185 T h1.v206528 h, w952185 T hE.snd h, w952185 T hE.v206528 h,
      w703333 h h1 (w005155 T _ A) (w005155 T _ A') (w005155 T _ B) (w005155 T _ B'),
      hA E E' hE, hA' E E' hE,
      ← w703333 h hE (w005155 T _ A) (w005155 T _ A') (w005155 T _ B) (w005155 T _ B')]
  · intro B E E' _; rw [w551830, w551830]
  · intro l j t hj E E' _
    rw [w335628 T _ (E' := E) fun l' j' w713276 ω => ?_]
    obtain ⟨-, rfl⟩ : l' = l ∧ j' = j :=
      Prod.mk.inj (by by_contra c; exact w713276 (by simp [Pi.single_apply, c]))
    rw [show E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω - E ω =
      (p : ZMod (p ^ n)) ^ (i : ℕ) * (χ * E' ω) by ring]
    exact (pow_dvd_pow _ (by omega)).mul_right _
  · intro l j j' t hj
    have := j.2; have := j'.2
    refine ((w483393 (T l) i χ (j := j + 1) (j' := j' + 1) (by omega) (by omega) (by omega)).smul
      t).congr (fun E hE => ?_) fun E hE => ?_
    · rw [w092956 T hE h (l, j) fun q hq => by simp [Pi.single_apply, hq]]; simp
    · rw [w092956 T hE h (l, j') fun q hq => by simp [Pi.single_apply, hq]]; simp

theorem w445797 (a : Λ × Fin n → ℝ≥0) : Le (w691392 T a) (w691392 T a) :=
  w860638.1 (by simpa using w870422 T h 0 1 (A := a) (B := a) fun _ _ => le_rfl)

private def w345198 (Λ : Finset ℝ) (n : ℕ) (ϱ : ℝ≥0) : Λ × Fin n → ℝ≥0 :=
  fun q => if (q.2 : ℕ) + 1 = n then ϱ else 0

theorem w410997 (a : Λ × Fin n → ℝ≥0) {ϱ : ℝ≥0} (ha : ∀ l, ∑ j, a (l, j) ≤ ϱ) :
    Le (w691392 T a) fun E => ϱ • w851296 W E := by
  rcases n with _ | k
  · intro E E' _; simp only [show a = 0 from funext fun q => q.2.elim0, w551830]
  have hL : Le (w691392 T a) (w691392 T (w345198 Λ (k + 1) ϱ)) := w860638.1 (by
    simpa using w870422 T h 0 1 (A := a) (B := w345198 Λ (k + 1) ϱ) fun l m => by
      by_cases hm : m ≤ k
      · refine (Finset.sum_le_sum fun j _ => ?_).trans ((ha l).trans ?_)
        · split_ifs <;> simp
        · simpa [w345198] using w297690 (w345198 Λ (k + 1) ϱ) l (j := Fin.last k) hm
      · rw [w319529 fun j hj => absurd j.2 (by omega)]; exact zero_le)
  intro E E' hE
  have w400209 : w369767 (v908891 (fun ω => E ω + E' ω) E') := hE.w153800 fun c => c
  have K := w031901 T hE.snd h
  have hc : w691392 T (w345198 Λ (k + 1) ϱ) E' = w381257 Finset.univ fun l => ϱ • (T l).G (k + 1) E' := by
    show w381257 Finset.univ
      (fun q : Λ × Fin (k + 1) => w345198 Λ (k + 1) ϱ q • (T q.1).G (q.2 + 1) E') = _
    refine (K.w909269 ⟨fun l => (l, Fin.last k), by intro _ _ e; exact (Prod.mk.inj e).1⟩
      (fun q => K.smul _ _ (w951780 T _ _ (by have := q.2.2; omega))) fun q hq => ?_).trans
      (w660159 fun l _ => ?_)
    · have : (q.2 : ℕ) ≠ k := fun e => hq ⟨q.1, Prod.ext rfl (Fin.ext e.symm)⟩
      simp [w345198, this]
    · show (if ((Fin.last k : Fin (k + 1)) : ℕ) + 1 = k + 1 then ϱ else 0) • _ = _
      rw [if_pos (by simp)]; rfl
  have hF : ϱ • w851296 W E' = w691392 T (w345198 Λ (k + 1) ϱ) E' ⊞₂ ϱ • w647302 D (k + 1) η Λ E' := by
    rw [hc, ← w771580 T hE.snd h, w658576, w024786]
  have hr : ϱ • w647302 D (k + 1) η Λ E' ∈ v439092 T E' := K.smul _ _ ⟨_, .gen .w433116⟩
  have w747348 := w703333 h w400209 (w005155 T _ a) (w031901 T w400209.v206528 h).zero
    (w005155 T E' (w345198 Λ (k + 1) ϱ)) hr
  have w583709 := w703333 h hE (w005155 T _ a) (w031901 T hE.v206528 h).zero
    (w005155 T E' (w345198 Λ (k + 1) ϱ)) hr
  simp only [w360789, w305512] at w747348 w583709
  beta_reduce; rw [hF, w747348, hL E E' hE, ← w583709]

end w357961.w534253.w357961.w080701.w695525
