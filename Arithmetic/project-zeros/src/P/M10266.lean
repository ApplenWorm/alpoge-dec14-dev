module

public import P.M98809
public import P.M72348
public import P.M29235
public import P.M43869
public import P.M21828
public import P.M72875
public import P.M30734

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.v493898.w707759

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {Dg : v873289 W}

theorem w720570 (w886607 : w911996 Dg) {n r : ℕ} [NeZero (p ^ n)] {ν Θ Λ D : Type} [Fintype ν]
    [DecidableEq ν] [Fintype Θ] [Fintype Λ] [DecidableEq Λ] [Fintype D] [DecidableEq D] {S : ℝ}
    (hS : 100 ≤ S) {q₁ : ℕ} [NeZero q₁] (hq₁ : (p : ℝ) ^ n * S ^ 80 ≤ q₁)
    (hcard : (Fintype.card ((Fin (r + 1) × ν) × Λ) : ℝ) ≤ S) (X : Fin (r + 1) × ν → w131897 → D → ZMod q₁)
    {T : w131897 → Θ} (hU : w369767 (v908891 (fun o x => X x o) T)) (hH : H (v908891 (fun o x => X x o) T) ≤ S ^ 2)
    (B : Fin (r + 1) → w036615)
    (hB : ∀ l, (B l).Is (v908891 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o))
    (hoff : ∀ l, (B l).w490609 fun o (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => X x o)
    (F₀ : Fin (r + 1) × ν → w131897 → D → ZMod (p ^ n)) (Q : Fin (r + 1) × ν → w131897 → D → Fin (q₁ / p ^ n))
    (w133356 : w369767 (v908891 (v908891 (fun o x => F₀ x o) fun o x => Q x o) T))
    (hX : ∀ x j, v780494 (fun o => (((X x o j).val : ℕ) : ℤ) ≠
      (((F₀ x o j).val : ℕ) : ℤ) + ((p ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ ((p ^ n : ℕ) : ℝ) / q₁)
    (R : (D → ZMod (p ^ n)) ≃ (Λ → ZMod (p ^ n))) (A : (Fin (r + 1) × ν) × Λ → ℕ → ℝ → ℝ≥0)
    (hA : ∀ i, w883580.w849085 n (A i)) (ϱ : ℝ≥0) (w033741 : (ϱ : ℝ) ≤ S) (w041845 : ∀ i, ∀ μ ∈ v383305 p, A i 0 μ ≤ ϱ)
    (u : (Fin (r + 1) × ν) × Λ → (ZMod (p ^ n))ˣ)
    (φ : (Fin (r + 1) × ν) × Λ → Θ → ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) →
      (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ i t (Y Y' : (Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) (w987681 w000507 : Fin (r + 1) × ν → D → Fin (q₁ / p ^ n)),
      (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → (∀ x, x.1 < i.1.1 → w987681 x = w000507 x) → φ i t Y w987681 = φ i t Y' w000507) :
    dist (w444045 W B ϱ (w883580.Cone.v896483 w886607 n A fun o i =>
        (u i : ZMod (p ^ n)) * R (F₀ i.1 o) i.2 + φ i (T o) (fun j => R (F₀ j.1 o) j.2) fun x => Q x o))
      (w883580.Cone.v896483 w886607 n A fun o i => R (F₀ i.1 o) i.2) ≤ 6 * (r + 1) * S ^ (-13 : ℝ) := by
  classical
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have w463900 := w571668 X hU hH
  have w181649 : ((p ^ n : ℕ) : ℝ) ≤ q₁ := by
    have h80 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ hS1
    have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
    push_cast
    nlinarith
  have hpq : p ^ n ≤ q₁ := by exact_mod_cast w181649
  have hpos : 0 < q₁ / p ^ n := Nat.div_pos hpq (Nat.pos_of_ne_zero (NeZero.ne _))
  have hpr := w060099 hS hq₁ X hU hH F₀ Q w133356 hX
  have w700731 := w852749 hpq X hU hH R
  have w501656 : S ^ (-78 : ℝ) ≤ S ^ (-77 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  set w409063 : Fin (r + 1) × ν → w131897 → D → ZMod (p ^ n) := fun x o j => (((X x o j).val : ℕ) : ZMod (p ^ n))
    with w644548
  set w430436 : Fin (r + 1) × ν → w131897 → D → Fin (q₁ / p ^ n) :=
    fun x o j => ⟨(X x o j).val / p ^ n % (q₁ / p ^ n), Nat.mod_lt _ hpos⟩ with hQx
  have w561876 : ∀ o, (∀ x j, X x o j = v989340 (p ^ n) q₁ (F₀ x o j) (Q x o j)) → ∀ x, w409063 x o = F₀ x o ∧ w430436 x o = Q x o := by
    intro o h x
    have hlt : ∀ j, (F₀ x o j).val + p ^ n * (Q x o j : ℕ) < q₁ := by
      intro j
      have h1 : (F₀ x o j).val < p ^ n := ZMod.val_lt _
      have h2 : (Q x o j : ℕ) + 1 ≤ q₁ / p ^ n := (Q x o j).isLt
      have h3 : p ^ n * (q₁ / p ^ n) ≤ q₁ := Nat.mul_div_le q₁ (p ^ n)
      nlinarith
    have w107972 : ∀ j, (X x o j).val = (F₀ x o j).val + p ^ n * (Q x o j : ℕ) := by
      intro j
      rw [h x j, v989340, ZMod.val_natCast_of_lt (hlt j)]
    refine ⟨funext fun j => ?_, funext fun j => ?_⟩
    · show (((X x o j).val : ℕ) : ZMod (p ^ n)) = F₀ x o j
      rw [w107972 j, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    · apply Fin.ext
      simp only [hQx, w107972 j]
      have hp : 0 < p ^ n := Nat.pos_of_ne_zero (NeZero.ne _)
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add,
        Nat.mod_eq_of_lt (Q x o j).isLt]
  have key := w707759.w496391 (W := W) w886607 (rk := fun i : (Fin (r + 1) × ν) × Λ => i.1.1)
    hA w041845 B (fun l => v908891 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o) hB
    (fun l => v908891 T (v908891 (fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => F₀ x o)
      fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => Q x o))
    (fun _ => S ^ (-14 : ℝ)) (fun _ => S ^ (-13 : ℝ))
    (fun l => w296800 hS hq₁ X hU w463900 F₀ Q w133356 hpr l)
    (V := fun o => (T o, fun x j => Q x o j)) (E := fun o i => R (F₀ i.1 o) i.2)
    (w898399 F₀ Q w133356 R)
    (fun l o o' h => by
      funext x
      have h2 := congrFun (congrArg (fun z => z.2.1) h) ⟨x.1.1, x.2⟩
      simp only at h2
      simp only [h2])
    (fun l => w515610 F₀ Q w133356 R l) u (fun i w150603 Y => φ i w150603.1 Y w150603.2)
    (fun x t Y Y' h => hφ x t.1 Y Y' t.2 t.2 h fun _ _ => rfl)
    (fun l x hx o o' h => by
      have hT : T o = T o' := congrArg Prod.fst h
      have hF : ∀ y : {y : Fin (r + 1) × ν // y.1 < l}, F₀ y o = F₀ y o' := fun y =>
        congrFun (congrArg (fun z => z.2.1) h) y
      have hQ : ∀ y : {y : Fin (r + 1) × ν // y.1 < l}, Q y o = Q y o' := fun y =>
        congrFun (congrArg (fun z => z.2.2) h) y
      simp only
      rw [hT]
      apply hφ
      · intro j hj
        simp only [hF ⟨j.1, lt_of_lt_of_le hj hx⟩]
      · intro y hy
        exact hQ ⟨y, lt_of_lt_of_le hy hx⟩)
    (fun l => by
      obtain ⟨y₀, hfix, hd⟩ := w865409 (W := W) w886607 (σ := {i : (Fin (r + 1) × ν) × Λ // i.1.1 < l})
        (fun α => hA α) (fun α => w041845 α) hS w033741 (w516234 F₀ Q w133356 R u φ hφ l)
        (V := v908891 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o)
        (f := fun o (i : {i : (Fin (r + 1) × ν) × Λ // i.1.1 < l}) =>
          (u i : ZMod (p ^ n)) * R (w409063 i.1.1 o) i.1.2 +
            φ i (T o) (fun j => if j.1.1 < l then R (w409063 j.1 o) j.2 else 0)
              fun x => if x.1 < l then w430436 x o else fun _ => ⟨0, hpos⟩)
        (hU.1.comp fun z => (z.2, fun x : {x : Fin (r + 1) × ν // x.1 < l} => z.1 x.1))
        (by
          intro o o' h
          have hT : T o = T o' := congrArg Prod.fst h
          have hX' : ∀ y : Fin (r + 1) × ν, y.1 < l → X y o = X y o' := fun y hy =>
            congrFun (congrArg Prod.snd h) ⟨y, hy⟩
          have e1 : ∀ y : Fin (r + 1) × ν, y.1 < l → w409063 y o = w409063 y o' := fun y hy => by
            simp only [w644548, hX' y hy]
          have e2 : ∀ y : Fin (r + 1) × ν, y.1 < l → w430436 y o = w430436 y o' := fun y hy => by
            simp only [hQx, hX' y hy]
          have hY : (fun j : (Fin (r + 1) × ν) × Λ => if j.1.1 < l then R (w409063 j.1 o) j.2 else 0) =
              fun j => if j.1.1 < l then R (w409063 j.1 o') j.2 else 0 := by
            funext j
            split_ifs with hj
            · rw [e1 j.1 hj]
            · rfl
          have hQ' : (fun x : Fin (r + 1) × ν => if x.1 < l then w430436 x o else fun _ => (⟨0, hpos⟩ : Fin (q₁ / p ^ n))) =
              fun x => if x.1 < l then w430436 x o' else fun _ => ⟨0, hpos⟩ := by
            funext x
            split_ifs with hx
            · rw [e2 x hx]
            · rfl
          funext i
          simp only [hT, e1 i.1.1 i.2, hY, hQ'])
        ((Real.log_le_log (by exact_mod_cast Fintype.card_pos)
          (by
            rw [Fintype.card_fun, Fintype.card_fun]
            exact_mod_cast Nat.pow_le_pow_right Fintype.card_pos (Fintype.card_subtype_le _))).trans w700731)
        (le_trans (w181844.w344807 fun o ho => by
          by_contra hc
          push_neg at hc
          apply ho
          funext i
          have hr := fun x => w561876 o hc x
          simp only [(hr i.1.1).1]
          congr 1
          apply hφ
          · intro j hj
            simp only [if_pos (lt_trans hj i.2), (hr j.1).1]
          · intro x hx
            simp only [if_pos (lt_trans hx i.2), (hr x).2]) (hpr.trans w501656))
      exact ⟨y₀, w352282.w576648 (hB l) hfix, hd⟩)
    (fun l => by
      obtain ⟨z₀, hfix, hd⟩ := w865409 (W := W) w886607 (σ := {i : (Fin (r + 1) × ν) × Λ // l ≤ i.1.1})
        (fun α => hA α) (fun α => w041845 α) hS w033741 (w369767.v206528 (w515610 F₀ Q w133356 R l))
        (V := fun o (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => X x o)
        (f := fun o (i : {i : (Fin (r + 1) × ν) × Λ // l ≤ i.1.1}) => R (w409063 i.1.1 o) i.1.2)
        (hU.1.comp fun z (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => z.1 x.1)
        (by
          intro o o' h
          funext i
          have hX' := congrFun h ⟨i.1.1, i.2⟩
          simp only at hX'
          simp only [w644548, hX'])
        ((Real.log_le_log (by exact_mod_cast Fintype.card_pos)
          (by
            rw [Fintype.card_fun, Fintype.card_fun]
            exact_mod_cast Nat.pow_le_pow_right Fintype.card_pos (Fintype.card_subtype_le _))).trans w700731)
        (le_trans (w181844.w344807 fun o ho => by
          by_contra hc
          push_neg at hc
          apply ho
          funext i
          simp only [(w561876 o hc i.1.1).1]) (hpr.trans w501656))
      exact ⟨z₀, v050344.v187697 hfix (hoff l), hd⟩)
  refine key.trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have w428469 : (ϱ : ℝ) * S ^ (-14 : ℝ) ≤ S ^ (-13 : ℝ) := by
    have : S ^ (-13 : ℝ) = S * S ^ (-14 : ℝ) := by
      rw [show (-13 : ℝ) = 1 + (-14) by norm_num, Real.rpow_add hS0, Real.rpow_one]
    rw [this]
    exact mul_le_mul_of_nonneg_right w033741 (by positivity)
  push_cast
  nlinarith [Real.rpow_nonneg hS0.le (-13 : ℝ)]

end w920300.v493898
