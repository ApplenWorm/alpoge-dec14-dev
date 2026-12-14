module

public import P.M11481

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w357961.w080701.v724198
open w063112 (w733382 w918754 w656511 w880111 w664926 w266787
  w812984 w949131)

variable {Δ : Type} {q r m k : ℕ} [NeZero q] [NeZero r] [NeZero m] [NeZero k]

theorem w401992 {X : w131897 → ZMod q} {V : w131897 → ℤ} (hX : w369767 X) (hi : Indep X V) {b : ℝ}
    (hb : ∀ ω, |(V ω : ℝ)| ≤ b) :
    v780494 (fun ω => (((X ω + V ω).val : ℕ) : ℤ) ≠ (X ω).val + V ω) ≤ b / q := by
  classical
  refine (w950119 hX hi (fun (v : ℤ) (x : ZMod q) => ((x + v).val : ℤ) ≠ x.val + v)
    fun ω => ?_).trans_eq (by rw [ZMod.card])
  convert (w043525 q (V ω)).trans (hb ω)

theorem w832242 {X : w131897 → ZMod q} {Z : w131897 → Δ} (hX : w369767 X) (hi : Indep X Z) (c : ℤ)
    (P : Δ → ℤ → Prop) : v780494 (fun ω => P (Z ω) ((X ω).val + c)) =
      𝔼 a ∈ Finset.Ico c (c + q), v780494 fun ω => P (Z ω) a :=
  (w841384 hX hi fun z (x : ZMod q) => P z (x.val + c)).trans
    (w485665 q c fun a => v780494 fun ω => P (Z ω) a)

theorem w513994 {E : w131897 → ZMod m} {K : w131897 → ZMod k} {Z : w131897 → Δ} (hE : w369767 (v908891 E K))
    (hi : Indep (v908891 E K) Z) (c : ℤ) (P : Δ → ℤ → Prop) :
    v780494 (fun ω => P (Z ω) ((E ω).val + m * (K ω).val + c)) =
      𝔼 a ∈ Finset.Ico c (c + m * k), v780494 fun ω => P (Z ω) a :=
  (w841384 hE hi fun z (x : ZMod m × ZMod k) => P z (x.1.val + m * x.2.val + c)).trans
    (w424424 m k c fun a => v780494 fun ω => P (Z ω) a)

theorem w480219 (hk : q / m = k) {X : w131897 → ZMod q} {Z : w131897 → Δ} (hX : w369767 X)
    (hi : Indep X Z) : ∃ (E : w131897 → ZMod m) (K : w131897 → ZMod k), w369767 (v908891 E K) ∧
      Indep (v908891 E K) Z ∧ v780494 (fun ω => ((X ω).val : ℤ) ≠ (E ω).val + m * (K ω).val) ≤ m / q := by
  classical
  have hN : m * k ≤ q := hk ▸ Nat.mul_div_le q m
  have hm := NeZero.pos m
  have := NeZero.ne (q : ℝ); have := NeZero.ne (m : ℝ); have := NeZero.ne (k : ℝ)
  let d : ℕ → ZMod m × ZMod k := fun n => (n, (n / m : ℕ))
  have hd : ∀ n < m * k, (d n).1.val + m * (d n).2.val = n := fun n hn => by
    simp [d, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hn), Nat.mod_add_div]
  have hc : ∀ c : ZMod m × ZMod k, c.1.val + m * c.2.val < m * k ∧ d (c.1.val + m * c.2.val) = c :=
    fun c => ⟨by nlinarith [ZMod.val_lt c.1, ZMod.val_lt c.2], by
      simp [d, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ZMod.val_lt c.1)]⟩
  obtain ⟨U, hU, w969483⟩ := w264918 (ZMod m × ZMod k) (hX.1.v908891 hi.2.1)
  let W : w131897 → ZMod m × ZMod k := fun ω => if (X ω).val < m * k then d (X ω).val else U ω
  have hS : Loc fun ω => (X ω).val < m * k := hX.1.comp fun x => x.val < m * k
  have hW : Loc W := (hX.1.v908891 hU.1).comp fun p => if p.1.val < m * k then d p.1.val else p.2
  have hcard : (Fintype.card (ZMod m × ZMod k) : ℝ) = m * k := by simp
  have h₁ : ∀ (B : Δ → Prop) c, v780494 (fun ω => W ω = c ∧ B (Z ω) ∧ (X ω).val < m * k) =
      v780494 (fun ω => B (Z ω)) / q := fun B c => by
    rw [w262259 (B := fun ω => X ω = ((c.1.val + m * c.2.val : ℕ) : ZMod q) ∧ B (Z ω)) fun ω => ?_,
      w880111 hi (· = _) B, hX.2, ZMod.card, one_div_mul_eq_div]
    have e := ZMod.val_natCast_of_lt (n := q) ((hc c).1.trans_le hN)
    constructor
    · rintro ⟨rfl, hB, h⟩
      simp only [W, h, ite_true, hd _ h, ZMod.natCast_zmod_val, hB, and_self]
    · rintro ⟨e', hB⟩
      simp only [W, e', e, (hc c).1, ite_true, (hc c).2, hB, and_self]
  have h₂ : ∀ (B : Δ → Prop) c, v780494 (fun ω => W ω = c ∧ B (Z ω) ∧ ¬(X ω).val < m * k) =
      v780494 (fun ω => B (Z ω) ∧ ¬(X ω).val < m * k) / (m * k) := fun B c => by
    rw [w262259 (B := fun ω => U ω = c ∧ B (v908891 X Z ω).2 ∧ ¬(v908891 X Z ω).1.val < m * k)
      fun ω => by by_cases h : (X ω).val < m * k <;> simp [W, h],
      w880111 w969483 (· = c) fun p => B p.2 ∧ ¬p.1.val < m * k, hU.2, hcard, one_div_mul_eq_div]
  have h₃ : ∀ B : Δ → Prop, v780494 (fun ω => B (Z ω) ∧ (X ω).val < m * k) =
      m * k * (v780494 (fun ω => B (Z ω)) / q) := fun B => by
    rw [← w266787 (A := fun ω => B (Z ω) ∧ (X ω).val < m * k) hW
      ((hi.2.1.v908891 hX.1).comp fun p => B p.1 ∧ p.2.val < m * k) (s := .univ)
      fun _ _ => Finset.mem_univ _]
    simp only [h₁, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have key : ∀ (B : Δ → Prop) c, v780494 (fun ω => W ω = c ∧ B (Z ω)) =
      v780494 (fun ω => B (Z ω)) / (m * k) := fun B c => by
    have e := w378899 (fun ω => B (Z ω)) hS
    rw [w378899 _ hS]
    simp only [and_assoc, h₁, h₂]
    rw [show v780494 (fun ω => B (Z ω) ∧ ¬(X ω).val < m * k) =
      v780494 (fun ω => B (Z ω)) - m * k * (v780494 (fun ω => B (Z ω)) / q) by linarith [h₃ B]]
    field_simp
    ring
  have hu : ∀ c, v780494 (fun ω => W ω = c) = 1 / (m * k) := fun c => by
    simpa [w663582] using key (fun _ => True) c
  refine ⟨fun ω => (W ω).1, fun ω => (W ω).2, ⟨hW, fun c => (hu c).trans (by rw [hcard])⟩,
    ⟨hW, hi.2.1, fun c z => (key (· = z) c).trans (by rw [hu c]; ring)⟩, ?_⟩
  have e := w378899 (fun _ => True) hS
  have h₄ := h₃ fun _ => True
  simp only [true_and, w663582] at e h₄
  have hq' : (q : ℝ) ≤ m * k + m := by
    exact_mod_cast (hk ▸ Nat.lt_mul_div_succ q hm).le.trans_eq (by ring)
  refine (w344807 (B := fun ω => ¬(X ω).val < m * k) fun ω hb h => hb (by
    simp only [W, h, ite_true]; exact_mod_cast (hd _ h).symm)).trans ?_
  calc _ = (1 : ℝ) - m * k * (1 / q) := by linarith
    _ = ((q : ℝ) - m * k) / q := by field_simp
    _ ≤ m / q := by gcongr; linarith

theorem w242266 (hm : m ≤ q) {X : w131897 → ZMod q} {Z : w131897 → Δ} (hX : w369767 X) (hi : Indep X Z) :
    ∃ E : w131897 → ZMod m, w369767 E ∧ Indep E Z ∧ v780494 (fun ω => E ω ≠ (X ω).val) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hu, hi', h⟩ := w480219 (k := q / m) rfl hX hi
  refine ⟨E, w812984 hu, hi'.mono (w918754 E K) (w656511 Z),
    h.trans' (w344807 fun ω hE e => hE ?_)⟩
  simpa using (congrArg (Int.cast : ℤ → ZMod m) e).symm

theorem w918788 {Q : ℕ} [NeZero Q] (hk : q / Q = k) {X : w131897 → ZMod q} {Y : w131897 → ZMod r}
    (h : w369767 (v908891 X Y)) : ∃ (E : w131897 → ZMod Q) (Y' : w131897 → ZMod r) (K : w131897 → ZMod k),
      w369767 (v908891 E Y') ∧ w369767 K ∧ Indep K (v908891 E Y') ∧
      v780494 (fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E ω).val + Q * (Y' ω).val) ≤
        Q / q + k / r ∧
      v780494 (fun ω => ((Y' ω).val : ℤ) ≠ (Y ω).val + (K ω).val) ≤ k / r := by
  obtain ⟨-, hY, hXY⟩ := w250976.1 h
  obtain ⟨E, K, hu, hi, h₁⟩ := w480219 hk (w812984 h) hXY
  obtain ⟨hE, hK, w152082⟩ := w250976.1 hu
  obtain ⟨hY', hi'⟩ := hi.symm.w381272 hY fun p => Equiv.addRight (((p.2.val : ℤ)) : ZMod r)
  have w169351 : ∀ {Γ Θ : Type} (Z : w131897 → Γ) (Z' : w131897 → Θ), w704569 (v908891 Z Z') (v908891 Z' Z) :=
    fun _ _ _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  have h₂ := w401992 hY (hi.symm.mono (w656511 Y) (w733382 _ fun p => (p.2.val : ℤ)))
    (b := k) fun ω => by rw [Int.cast_natCast, Nat.abs_cast]; exact_mod_cast (ZMod.val_lt _).le
  refine ⟨E, _, K, w250976.2 ⟨hE, hY', (hi'.mono (w656511 _) (w918754 E K)).symm⟩, hK,
    ((hi'.mono (w656511 _) (w169351 _ _)).v084743 w152082.symm).2.mono (w656511 K) (w169351 _ _),
    (w268309 fun ω hB hC e => e (by
      rw [not_not] at hB hC; simp only [Equiv.coe_addRight] at hC ⊢
      linear_combination hB - (Q : ℤ) * hC)).trans (add_le_add h₁ h₂), h₂⟩

section w629898
variable {A B Q : ℕ} [NeZero Q] {X : w131897 → ZMod (2 * A + 1)} {Y : w131897 → ZMod (2 * B + 1)}

open Classical in
theorem w798835 (hk : (2 * A + 1) / Q = k) (h : w369767 (v908891 X Y)) {M : ℕ} (h₁ : Q * B ≤ M)
    (h₂ : M ≤ Q * B + Q) (S : Set ℤ) :
    |v780494 (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ∈ S) -
      𝔼 a ∈ Finset.Icc (-M : ℤ) M, if a ∈ S then (1 : ℝ) else 0| ≤
      Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ) + (2 * A + 3 * Q + 1) / (M + 1) := by
  obtain ⟨E, Y', K, hu, -, -, h₃, -⟩ := w918788 hk h
  have e := w513994 hu (w873154 hu.1) (-(A + Q * B) : ℤ) fun _ a => a ∈ S
  have hb := w151519 (A := A) (f := fun a => if a ∈ S then (1 : ℝ) else 0)
    (NeZero.pos Q) h₁ h₂ (fun a => by split_ifs <;> norm_num) fun a => by split_ifs <;> norm_num
  rw [← Finset.expect_congr rfl fun a _ => show v780494 (fun _ => a ∈ S) = _ from by
    split_ifs with ha <;> simp [ha, w663582, w206529], ← e] at hb
  have := w672579 (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ))
    (fun ω => (E ω).val + Q * (Y' ω).val + (-(A + Q * B) : ℤ)) (· ∈ S)
  rw [w262259 (B := fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E ω).val + Q * (Y' ω).val)
    fun ω => not_congr ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩] at this
  exact (abs_sub_le _ _ _).trans (add_le_add (this.trans h₃) hb)

theorem w176550 (hk : (2 * A + 1) / Q = k) (hm : m ≤ k) (h : w369767 (v908891 X Y)) :
    ∃ E : w131897 → ZMod m, w369767 E ∧ Indep E (fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ)) ∧
      v780494 (fun ω => E ω ≠ (((Y ω).val - B : ℤ) : ZMod m)) ≤
        m / k + k / (2 * B + 1 : ℕ) + 2 * (Q / (2 * A + 1 : ℕ) + k / (2 * B + 1 : ℕ)) := by
  obtain ⟨E₀, Y', K, -, hK, hi, h₁, h₂⟩ := w918788 hk h
  obtain ⟨E₁, w371426, hi₁, h₃⟩ := w242266 hm hK hi
  obtain ⟨hE, w640915⟩ := hi₁.w381272 w371426 fun p => Equiv.subLeft (((p.2.val : ℤ) - B : ℤ) : ZMod m)
  obtain ⟨E, w745764, w216619, h₄⟩ := w791069
    (L := fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ))
    (L' := fun ω => (E₀ ω).val + Q * (Y' ω).val + (-(A + Q * B) : ℤ))
    (V := fun ω => (((Y ω).val - B : ℤ) : ZMod m))
    (h.1.comp fun p : ZMod (2 * A + 1) × ZMod (2 * B + 1) =>
      ((p.1.val : ℤ) - A + Q * ((p.2.val : ℤ) - B)))
    ((w949131 h).1.comp fun y : ZMod (2 * B + 1) =>
      (((y.val : ℤ) - B : ℤ) : ZMod m)) hE
    (w640915.mono (w656511 _) (w733382 _
      fun p : ZMod Q × ZMod (2 * B + 1) => (p.1.val + Q * p.2.val + (-(A + Q * B)) : ℤ)))
  have h₅ := (w268309 (A := fun ω => Equiv.subLeft
    ((((v908891 E₀ Y' ω).2.val : ℤ) - B : ℤ) : ZMod m) (E₁ ω) ≠ (((Y ω).val - B : ℤ) : ZMod m))
    fun ω hB hC e => e (by
      rw [not_not] at hB hC; simp only [Equiv.subLeft_apply, hB, hC]
      push_cast; ring)).trans (add_le_add h₃ h₂)
  have hL := (w262259 (A := fun ω => ((X ω).val - A + Q * ((Y ω).val - B) : ℤ) ≠
      (E₀ ω).val + Q * (Y' ω).val + (-(A + Q * B) : ℤ))
    (B := fun ω => ((X ω).val + Q * (Y ω).val : ℤ) ≠ (E₀ ω).val + Q * (Y' ω).val) fun ω =>
    not_congr ⟨fun e => by linear_combination e, fun e => by linear_combination e⟩).trans_le h₁
  exact ⟨E, w745764, w216619, by linarith⟩

theorem w636818 (h : w369767 (v908891 X Y)) (v : ℤ) : ∃ g : w328301,
    v780494 (fun ω => w205776 g (fun ω => (((X ω).val - A : ℤ), ((Y ω).val - B : ℤ))) ω ≠
      (((X ω).val - A + v * ((Y ω).val - B) : ℤ), ((Y ω).val - B : ℤ))) ≤
        |(v : ℝ)| * B / (2 * A + 1 : ℕ) := by
  obtain ⟨hX, hY, hi⟩ := w250976.1 h
  obtain ⟨hX', hi'⟩ := hi.w381272 hX fun y => Equiv.addRight (((v * ((y.val : ℤ) - B)) : ℤ) : ZMod _)
  have hu := w250976.2 ⟨hX', hY, hi'⟩
  obtain ⟨g, hg⟩ := conj' h.1 hu.1 (w664926 h hu)
  refine ⟨g, (w401992 hX (V := fun ω => v * ((Y ω).val - B))
    (hi.mono (w656511 X) (w733382 Y fun y => v * ((y.val : ℤ) - B))) fun ω => ?_).trans'
    (w344807 fun ω hω e => hω ?_)⟩
  · have hy : ((Y ω).val : ℝ) ≤ 2 * B := by exact_mod_cast Nat.lt_succ_iff.1 (ZMod.val_lt (Y ω))
    push_cast; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [(Y ω).val.cast_nonneg (α := ℝ)],
      by linarith⟩) (abs_nonneg _)
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj (congrFun hg _)
    simp only [w205776, Function.comp_apply] at e₁ e₂ ⊢; rw [e₁, e₂, Equiv.coe_addRight]
    exact Prod.ext (by linear_combination e) rfl

end w629898

end w357961.w080701.v724198
