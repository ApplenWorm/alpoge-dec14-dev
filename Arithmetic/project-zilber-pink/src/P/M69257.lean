module
public import P.M51849

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580
open w357961 w357961.w080701

variable {p n H N' : ℕ} {v : ℤ}

def w354000 (p n : ℕ) (e : ZMod (p ^ (n + 1))) (R : ℕ) : ℤ :=
  ((e.val : ℕ) : ℤ) + ((p ^ (n + 1) : ℕ) : ℤ) * (R : ℤ)

def w070778 (p n : ℕ) (e : ZMod (p ^ (n + 1))) (y : ZMod (p ^ n)) (R R' : ℕ) : ℤ :=
  (w354000 p n (e + (p : ZMod (p ^ (n + 1))) * ((y.val : ℕ) : ZMod (p ^ (n + 1)))) R' - w354000 p n e R) / p

def w972989 (p n : ℕ) (v : ℤ) (e : ZMod (p ^ (n + 1))) (y : ZMod (p ^ n)) (R R' : ℕ) : ℤ :=
  w354000 p n e R - v * w070778 p n e y R R'

def w980063 (p n H N' : ℕ) (v : ℤ)
    (t : ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1))) :
    w647231 H N' :=
  w912386 H N' (w972989 p n v t.1 t.2.1 t.2.2.1 t.2.2.2 % H) (w972989 p n v t.1 t.2.1 t.2.2.1 t.2.2.2 / H)
    (w972989 p n v t.1 t.2.1 t.2.2.1 t.2.2.2 / H + w070778 p n t.1 t.2.1 t.2.2.1 t.2.2.2)

def w851014 (p n H N' : ℕ) (v : ℤ) [NeZero (H * N' / p ^ (n + 1))] (x : w647231 H N') :
    ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)) :=
  ((w158220 v x : ZMod (p ^ (n + 1))), (w430884 x : ZMod (p ^ n)),
    w721729 _ ((w158220 v x).toNat / p ^ (n + 1)), w721729 _ ((w158220 (v + p) x).toNat / p ^ (n + 1)))

def w675726 (p n H N' : ℕ) (v : ℤ) (x : w647231 H N') : Prop :=
  0 ≤ w158220 v x ∧ w158220 v x < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ) ∧
    0 ≤ w158220 (v + p) x ∧ w158220 (v + p) x < ((H * N' / p ^ (n + 1) * p ^ (n + 1) : ℕ) : ℤ)

theorem w328582 (x : w647231 H N') : w158220 (v + p) x = w158220 v x + p * w430884 x := by
  unfold w158220
  ring

theorem w414889 [NeZero p] (x : w647231 H N') :
    ((w158220 v x : ZMod (p ^ (n + 1))) + (p : ZMod (p ^ (n + 1))) *
      ((((w430884 x : ZMod (p ^ n))).val : ℕ) : ZMod (p ^ (n + 1)))) = (w158220 (v + p) x : ZMod (p ^ (n + 1))) := by
  rw [w916507 rfl, w328582]
  push_cast
  ring

theorem w242415 [NeZero p] [NeZero (H * N' / p ^ (n + 1))] (hH : 2 ≤ H) {x : w647231 H N'}
    (hx : w675726 p n H N' v x) : w980063 p n H N' v (w851014 p n H N' v x) = x := by
  obtain ⟨h0, h1, h2, h3⟩ := hx
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have e1 : w354000 p n (w158220 v x : ZMod (p ^ (n + 1)))
      (w721729 (H * N' / p ^ (n + 1)) ((w158220 v x).toNat / p ^ (n + 1))).val = w158220 v x :=
    w892430 h0 h1
  have e2 : w354000 p n ((w158220 v x : ZMod (p ^ (n + 1))) + (p : ZMod (p ^ (n + 1))) *
      ((((w430884 x : ZMod (p ^ n))).val : ℕ) : ZMod (p ^ (n + 1))))
      (w721729 (H * N' / p ^ (n + 1)) ((w158220 (v + p) x).toNat / p ^ (n + 1))).val = w158220 (v + p) x := by
    rw [w414889]
    exact w892430 h2 h3
  have hY : w070778 p n (w158220 v x : ZMod (p ^ (n + 1))) (w430884 x : ZMod (p ^ n))
      (w721729 (H * N' / p ^ (n + 1)) ((w158220 v x).toNat / p ^ (n + 1))).val
      (w721729 (H * N' / p ^ (n + 1)) ((w158220 (v + p) x).toNat / p ^ (n + 1))).val = w430884 x := by
    unfold w070778
    rw [e1, e2, w328582, add_sub_cancel_left, Int.mul_ediv_cancel_left _ hp0]
  have hU : w972989 p n v (w158220 v x : ZMod (p ^ (n + 1))) (w430884 x : ZMod (p ^ n))
      (w721729 (H * N' / p ^ (n + 1)) ((w158220 v x).toNat / p ^ (n + 1))).val
      (w721729 (H * N' / p ^ (n + 1)) ((w158220 (v + p) x).toNat / p ^ (n + 1))).val = w379500 x := by
    unfold w972989
    rw [hY, e1]
    unfold w158220
    ring
  unfold w980063 w851014
  dsimp only
  rw [hU, hY]
  exact w400044 hH x

theorem w917421 [NeZero p] {L : ℤ} (h0 : 0 ≤ L) :
    w791235 p n (L : ZMod (p ^ n)) ((L.toNat / p ^ n : ℕ) : ZMod p) = (L : ZMod (p ^ (n + 1))) := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  simpa using w479741 (p := p) (n := n) m

def w763532 (p n H N' : ℕ) (v : ℤ) [NeZero (H * N' / p ^ (n + 1))] (x : w647231 H N') :
    (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1))) :=
  (((w158220 v x : ZMod (p ^ n)), (w430884 x : ZMod (p ^ n))), (((w158220 v x).toNat / p ^ n : ℕ) : ZMod p),
    w721729 _ ((w158220 v x).toNat / p ^ (n + 1)), w721729 _ ((w158220 (v + p) x).toNat / p ^ (n + 1)))

theorem w606857 [NeZero p] [NeZero (H * N' / p ^ (n + 1))] {x : w647231 H N'} (h0 : 0 ≤ w158220 v x) :
    w791235 p n (w763532 p n H N' v x).1.1 (w763532 p n H N' v x).2.1 = (w158220 v x : ZMod (p ^ (n + 1))) :=
  w917421 h0

theorem w261832 [NeZero p] [NeZero (H * N' / p ^ (n + 1))] (hH : 2 ≤ H) :
    Set.InjOn (w763532 p n H N' v) {x | w675726 p n H N' v x} := by
  have key : ∀ x, w675726 p n H N' v x → w980063 p n H N' v
      (w791235 p n (w763532 p n H N' v x).1.1 (w763532 p n H N' v x).2.1, (w763532 p n H N' v x).1.2,
        (w763532 p n H N' v x).2.2.1, (w763532 p n H N' v x).2.2.2) = x := by
    intro x hx
    rw [w606857 hx.1]
    exact w242415 hH hx
  intro x hx y hy h
  rw [← key x hx, ← key y hy, h]

theorem w217176 {q q' l l' : ℕ} (h : l ≠ l') : v558972 q l ≠ v558972 q' l' := by
  intro e
  have e' := congrArg (fun m : v642603 => m.2) e
  simp only [v558972] at e'
  exact h e'

theorem w541238 (hH : 2 ≤ H) (hN : 2 ≤ N') : Fintype.card (w647231 H N') = H * (N' * N') := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort (w627510 H N') (fun m => w855532.size m)]
  rw [Finset.prod_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨w217176 (by omega), w217176 (by omega)⟩),
    Finset.prod_insert (by
      simp only [Finset.mem_singleton]
      exact w217176 (by omega)),
    Finset.prod_singleton, w613107 hH, w613107 hN, w613107 hN]

theorem w290772 [NeZero p] (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) :
    Fintype.card ((ZMod (p ^ n) × ZMod (p ^ n)) ×
      (ZMod p × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)))) ≤ Fintype.card (w647231 H N') := by
  rw [w541238 hH hN]
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have w645461 : H * N' / p ^ (n + 1) * p ^ (n + 1) ≤ H * N' := Nat.div_mul_le_self _ _
  have h1 : (H * N' / p ^ (n + 1) * p ^ (n + 1)) ^ 2 ≤ (H * N') ^ 2 := Nat.pow_le_pow_left w645461 2
  have h2 : H * (H * (N' * N')) ≤ p * (H * (N' * N')) := Nat.mul_le_mul_right _ hHp
  apply Nat.le_of_mul_le_mul_left _ hp
  calc p * (p ^ n * p ^ n * (p * (H * N' / p ^ (n + 1) * (H * N' / p ^ (n + 1)))))
      = (H * N' / p ^ (n + 1) * p ^ (n + 1)) ^ 2 := by ring
    _ ≤ (H * N') ^ 2 := h1
    _ = H * (H * (N' * N')) := by ring
    _ ≤ p * (H * (N' * N')) := h2

end w883580
