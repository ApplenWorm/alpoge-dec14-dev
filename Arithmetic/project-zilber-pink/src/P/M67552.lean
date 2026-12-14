module
public import P.M05497
public import P.M08076
public import P.M77173

@[expose] public section

namespace w357961.v810778.v335278
open Finset w933934 Classical
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
noncomputable section
attribute [local instance] Val.v509967

variable {J w613442 Kg : Type} [Fintype J]

def w765907 (d : J → Bool ⊕ w613442 → F) (π : J → J) (z : J × Bool) : J × Bool :=
  if d z.1 (.inl true) = 1 then (π z.1, z.2) else (z.1, !z.2)
def w616463 (d : J → Bool ⊕ w613442 → F) (z : J × Bool) : F :=
  if d z.1 (.inl true) = 1 then d z.1 (.inl false) else cond z.2 1 0
def w724675 (w : ℕ) (d : J → Bool ⊕ w613442 → F) (z : J × Bool) : w613442 ⊕ Fin w → F :=
  Sum.elim (fun k => d z.1 (.inr k)) fun i =>
    if d z.1 (.inl true) = 1 then w687516 w (cond z.2 1 0) i else w687516 w (w899098 z.1 + 2) i

lemma w365695 {w : ℕ} (hw : card J + 2 ≤ 2 ^ w) {d : J → Bool ⊕ w613442 → F} {π : J → J} (h : v601406 d π) :
    w427199 (w724675 w d) (w616463 d) (w765907 d π) := by
  obtain ⟨w514042, htv⟩ : ∃ w514042 : J × Bool → ℕ,
      ∀ z, w514042 z = if d z.1 (.inl true) = 1 then cond z.2 1 0 else w899098 z.1 + 2 := ⟨_, fun _ => rfl⟩
  have hlt : ∀ z, w514042 z < 2 ^ w := by
    intro z
    have := w572574 z.1
    rw [htv]
    split_ifs
    · cases z.2 <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
    · omega
  have hdt : ∀ z, w724675 w d z = Sum.elim (fun k => d z.1 (.inr k)) (w687516 w (w514042 z)) := by
    intro z
    funext u
    rcases u with k | i
    · rfl
    · simp only [w724675, htv, Sum.elim_inr]
      split_ifs <;> rfl
  have w041532 : ∀ x y, w724675 w d x = w724675 w d y ↔ (∀ k, d x.1 (.inr k) = d y.1 (.inr k)) ∧ w514042 x = w514042 y := by
    intro x y
    rw [hdt, hdt]
    constructor
    · intro e
      refine ⟨fun k => congrFun e (.inl k), ?_⟩
      rw [← w042790 (hlt x), ← w042790 (hlt y)]
      exact congrArg w733006 (funext fun i => congrFun e (.inr i))
    · rintro ⟨h1, h2⟩
      rw [h2]
      funext u
      rcases u with k | i
      · exact h1 k
      · rfl
  unfold w427199
  rintro ⟨i, a⟩ ⟨j, b⟩
  rw [w041532, htv, htv]
  obtain ⟨-, -, hact⟩ := h i
  by_cases w465623 : d i (.inl true) = 1 <;> by_cases w934057 : d j (.inl true) = 1 <;>
    simp only [w616463, w765907, w465623, w934057, ↓reduceIte]
  · obtain ⟨hr, hm⟩ := hact w465623
    have hc : cond a 1 0 = cond b 1 0 ↔ a = b := by cases a <;> cases b <;> decide
    rw [hc, Prod.mk.injEq]
    have w242643 := hm j
    simp only [v244647, w465623, w934057, true_and] at w242643
    constructor
    · rintro ⟨⟨ht, rfl⟩, w713276⟩
      rcases w242643.1 ht with rfl | rfl
      · exact absurd rfl w713276
      · exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨w242643.2 (Or.inr rfl), rfl⟩, hr⟩
  · have hpi : d (π i) (.inl true) = 1 := (((hact w465623).2 (π i)).2 (Or.inr rfl)).2.1
    constructor
    · rintro ⟨⟨-, hc⟩, -⟩
      cases a <;> simp only [Bool.cond_true, Bool.cond_false] at hc <;> omega
    · intro e
      rw [Prod.mk.injEq] at e
      rw [e.1] at w934057
      exact absurd hpi w934057
  · constructor
    · rintro ⟨⟨-, hc⟩, -⟩
      cases b <;> simp only [Bool.cond_true, Bool.cond_false] at hc <;> omega
    · intro e
      rw [Prod.mk.injEq] at e
      rw [e.1] at w934057
      exact absurd w934057 w465623
  · constructor
    · rintro ⟨⟨-, hix⟩, hr⟩
      obtain rfl := w815024 (by omega : w899098 i = w899098 j)
      refine Prod.ext rfl ?_
      cases a <;> cases b <;> simp_all
    · intro e
      rw [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨⟨fun _ => rfl, rfl⟩, ?_⟩
      cases a <;> decide

omit [Fintype J] in
lemma w507034 {X : Type} {w : ℕ} {p : X → Fin (w + 1) → F} {n : X → ℕ} {σ : X → X} (hp : ∀ z, w733006 (p z) = n z)
    (h : ∀ x y, n x / 2 = n y / 2 ∧ n x % 2 ≠ n y % 2 ↔ y = σ x) :
    w427199 (fun z (i : Fin w) => p z i.succ) (fun z => p z 0) σ := by
  unfold w427199
  intro x y
  show (fun i : Fin w => p x i.succ) = (fun i => p y i.succ) ∧ p x 0 ≠ p y 0 ↔ y = σ x
  have e1 : (fun i : Fin w => p x i.succ) = (fun i => p y i.succ) ↔
      w733006 (fun i : Fin w => p x i.succ) = w733006 (fun i => p y i.succ) := w323031.eq_iff.symm
  have e2 : p x 0 ≠ p y 0 ↔ (p x 0).val ≠ (p y 0).val := (ZMod.val_injective 2).ne_iff.symm
  have hx := w971025 (p x)
  have hy := w971025 (p y)
  rw [hp] at hx hy
  have w273546 := ZMod.val_lt (p x 0)
  have ay := ZMod.val_lt (p y 0)
  rw [e1, e2, ← h x y]
  omega

omit [Fintype J] in
lemma w351926 {A C : Finset J} {σ : J × Bool → J × Bool} {s : J × Bool → F} {v : F} (hσ : σ.Injective)
    (hs : ∀ z, s (σ z) = s z + 1) (hC : ∀ j ∈ C, (σ (j, false)).1 ∈ C)
    (h1 : ∀ i ∈ C, ∀ j ∈ C, (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j)
    (hA : ∀ j ∈ A, j ∈ C ∧ s (j, false) = v) : 2 * #A ≤ #C + 1 := by
  have w713276 : ∀ a : F, a + 1 ≠ a := by decide
  have hsub : A ⊆ C := fun j hj => (hA j hj).1
  have ht : #(A.filter fun j => (σ (j, false)).2 = true) ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [Finset.mem_filter] at hi hj
    exact h1 i (hA i hi.1).1 j (hA j hj.1).1 hi.2 hj.2
  have hf : #(A.filter fun j => ¬ (σ (j, false)).2 = true) ≤ #(C \ A) := by
    refine Finset.card_le_card_of_injOn (fun j => (σ (j, false)).1) ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter] at hj
      have e : σ (j, false) = ((σ (j, false)).1, false) := Prod.ext rfl (Bool.eq_false_iff.2 hj.2)
      refine Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hC j (hA j hj.1).1, fun hm => w713276 v ?_⟩)
      have := hs (j, false)
      rw [e, (hA _ hm).2, (hA j hj.1).2] at this
      exact this.symm
    · intro i hi j hj hij
      simp only [Finset.mem_coe, Finset.mem_filter] at hi hj
      have e : σ (i, false) = σ (j, false) :=
        Prod.ext hij ((Bool.eq_false_iff.2 hi.2).trans (Bool.eq_false_iff.2 hj.2).symm)
      exact (Prod.mk.inj (hσ e)).1
  have e1 := Finset.card_sdiff_add_card_eq_card hsub
  have e2 := Finset.card_filter_add_card_filter_not (s := A) (fun j => (σ (j, false)).2 = true)
  omega

variable [Fintype w613442] [Fintype Kg]

def v233583 (c : J × ((Bool ⊕ w613442) ⊕ Kg) → F) (j : J) (i : Fin (card (Bool ⊕ Kg))) : F :=
  c (j, Sum.map .inl id ((Fintype.equivFin _).symm i))
omit [Fintype J] [Fintype w613442] in
lemma w370395 (c : J × ((Bool ⊕ w613442) ⊕ Kg) → F) (i j : J) : w733006 (v233583 c i) = w733006 (v233583 c j) ↔
    (∀ b, c (i, .inl (.inl b)) = c (j, .inl (.inl b))) ∧ ∀ t, c (i, .inr t) = c (j, .inr t) := by
  rw [w323031.eq_iff]
  constructor
  · intro h
    refine ⟨fun b => ?_, fun t => ?_⟩
    · simpa [v233583] using congrFun h (Fintype.equivFin _ (.inl b))
    · simpa [v233583] using congrFun h (Fintype.equivFin _ (.inr t))
  · rintro ⟨h1, h2⟩
    funext u
    obtain ⟨v, rfl⟩ := (Fintype.equivFin (Bool ⊕ Kg)).surjective u
    rcases v with b | t <;> simp [v233583, h1, h2]

def w595419 (z : J × Bool) : ℕ := cond z.2 (card J) 0 + w899098 z.1
lemma w746707 : (w595419 : J × Bool → ℕ).Injective := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hi := w572574 i
  have hj := w572574 j
  cases a <;> cases b <;> simp only [w595419, Bool.cond_true, Bool.cond_false] at h
  · rw [w815024 (by omega : w899098 i = w899098 j)]
  · omega
  · omega
  · rw [w815024 (by omega : w899098 i = w899098 j)]
lemma w402682 (z : J × Bool) : w595419 z < 2 * card J := by
  have := w572574 z.1
  cases h : z.2 <;> simp [w595419, h] <;> omega

lemma w654594 {n σ : ℕ} (h : n ≤ 2 ^ σ) : 2 * n < 2 ^ (σ + 2) ∧ n + 2 ≤ 2 ^ (σ + 2) := by
  have h1 := Nat.one_le_two_pow (n := σ)
  rw [pow_add]
  generalize 2 ^ σ = m at *
  norm_num
  omega

lemma w807663 {σ : ℕ} (w513829 : card J ≤ 2 ^ σ) (π : (J × ((Bool ⊕ w613442) ⊕ Kg) → F) → J → J)
    (ν : (J × ((Bool ⊕ w613442) ⊕ Kg) → F) → J × Bool → J × Bool)
    (hν : ∀ c x y, v585129 (fun z => w733006 (v233583 c z.1) * 2 ^ (σ + 2) + w595419 z) x / 2 =
      v585129 (fun z => w733006 (v233583 c z.1) * 2 ^ (σ + 2) + w595419 z) y / 2 ∧
      v585129 (fun z => w733006 (v233583 c z.1) * 2 ^ (σ + 2) + w595419 z) x % 2 ≠
      v585129 (fun z => w733006 (v233583 c z.1) * 2 ^ (σ + 2) + w595419 z) y % 2 ↔ y = ν c x) :
    v747052 (fun x : J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J → F => v601406 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
      (5 * 10 ^ 6 * card J * (card w613442 + card Kg + σ + 1) ^ 3) fun x => (fun j => x (.inr j)) = fun j =>
      v992182 (w765907 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i))) (ν fun i => x (.inl i)) (j, false) +
        x (.inl (j, .inl (.inl false))) := by
  have hr := w654594 w513829
  have hX : card (J × Bool) < 2 ^ (σ + 2) := by
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm]; exact hr.1
  have hdl : ∀ y : J × Bool, w595419 y < 2 ^ (σ + 2) := fun y => (w402682 y).trans hr.1
  have h1 := w624417 (ι := (J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (p := fun (y : J × Bool) (z : ((J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inr (y, .inl false)) =
      w616463 (fun j k => z (.inl (.inl (j, .inl k)))) y) fun y =>
    w722664 (f := fun (z : ((J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inr (y, .inl false))) (g := fun (z : ((J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inl (y.1, .inl (.inl true)))))
      (k := fun (z : ((J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inl (y.1, .inl (.inl false))))) ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩
      ⟨_, id, fun _ => rfl⟩ fun a g k => a = if g = 1 then k else cond y.2 1 0
  have h2 := w596141 (ι := (J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (h := card (Bool ⊕ Kg)) hX w746707 hdl (k := fun (z : ((J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => v233583 (fun i => z (.inl (.inl i))) y.1)
    (p := fun (z : ((J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y t => z (.inr (y, .inr t))) (fun _ _ => ⟨_, id, fun _ => rfl⟩) (fun _ _ => ⟨_, id, fun _ => rfl⟩)
  have h3 := w118530 (ι := (J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (w613442 := w613442 ⊕ Fin (σ + 2)) (w881715 := Fin (σ + 1)) hX
    (T := fun (z : ((J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => w724675 (σ + 2) (fun j k => z (.inl (.inl (j, .inl k)))) y)
    (S := fun (z : ((J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y i => z (.inr (y, .inr i.succ))) (r := fun (z : ((J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => z (.inr (y, .inl false)))
    (r' := fun (z : ((J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => z (.inr (y, .inr 0))) (o := fun (z : ((J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) y => z (.inr (y, .inl true)))
    (fun y k => by
      rcases k with k | i
      · exact ⟨_, id, fun _ => rfl⟩
      · exact ⟨_, fun a => if a = 1 then w687516 (σ + 2) (cond y.2 1 0) i else w687516 (σ + 2) (w899098 y.1 + 2) i,
          fun _ => rfl⟩)
    (fun _ _ => ⟨_, id, fun _ => rfl⟩) (fun _ => ⟨_, id, fun _ => rfl⟩) (fun _ => ⟨_, id, fun _ => rfl⟩)
    (fun _ => ⟨_, id, fun _ => rfl⟩)
    (fun (z : ((J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => w765907 (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))))
    (fun (z : ((J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => ν fun i => z (.inl (.inl i)))
  have h4 := w624417 (ι := (J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)))
    (p := fun (j : J) (z : ((J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inr j)) = z (.inr ((j, false), .inl true)) +
      z (.inl (.inl (j, .inl (.inl false))))) fun j =>
    w722664 (f := fun (z : ((J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inr j))) (g := fun (z : ((J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inr ((j, false), .inl true)))
      (k := fun (z : ((J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => z (.inl (.inl (j, .inl (.inl false))))) ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩
      ⟨_, id, fun _ => rfl⟩ fun a b c => a = b + c
  have w256058 := v747052.v376620 (P := fun (z : ((J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => v601406 (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))))
    (w782360 h1 h2) fun _ _ => Iff.rfl
  have w800264 := h3.mono le_rfl (P' := fun (z : ((J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => v601406 (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))) ∧
      ((∀ y : J × Bool, z (.inr (y, .inl false)) = w616463 (fun j k => z (.inl (.inl (j, .inl k)))) y) ∧
      ∀ y, w733006 (fun t => z (.inr (y, .inr t))) = v585129 (fun y => w733006 (v233583 (fun i => z (.inl (.inl i))) y.1) * 2 ^ (σ + 2) + w595419 y) y))
    (fun z hz => by
      refine ⟨?_, w507034 (fun y => hz.2.2 y) (hν _)⟩
      have e : (fun y => z (.inr (y, .inl false))) = w616463 (fun j k => z (.inl (.inl (j, .inl k)))) := funext hz.2.1
      simp only [e]
      exact w365695 hr.2 hz.1) fun _ _ => Iff.rfl
  have w029086 := v747052.v376620 (P := fun (z : ((J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J) ⊕ (J × Bool) × (Bool ⊕ Fin (σ + 2)) → F)) => (v601406 (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))) ∧
      ((∀ y : J × Bool, z (.inr (y, .inl false)) = w616463 (fun j k => z (.inl (.inl (j, .inl k)))) y) ∧
      ∀ y, w733006 (fun t => z (.inr (y, .inr t))) = v585129 (fun y => w733006 (v233583 (fun i => z (.inl (.inl i))) y.1) * 2 ^ (σ + 2) + w595419 y) y)) ∧
      ∀ y, z (.inr (y, .inl true)) = v992182 (w765907 (fun j k => z (.inl (.inl (j, .inl k)))) (π fun i => z (.inl (.inl i))))
        (ν fun i => z (.inl (.inl i))) y) h4 fun _ _ => Iff.rfl
  have A := v747052.v873474 w256058 (v747052.v873474 w800264 w029086)
  have E := v747052.elim (P := fun x : J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J → F => v601406 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
    (B := (J × Bool) × (Bool ⊕ Fin (σ + 2))) (q := fun x : J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J → F => (fun j => x (.inr j)) = fun j =>
      v992182 (w765907 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i))) (ν fun i => x (.inl i)) (j, false) +
        x (.inl (j, .inl (.inl false)))) A
    (fun (x : J × ((Bool ⊕ w613442) ⊕ Kg) ⊕ J → F) (u : (J × Bool) × (Bool ⊕ Fin (σ + 2))) => Sum.elim (fun b => cond b (v992182 (w765907 (fun j k => x (.inl (j, .inl k))) (π fun i => x (.inl i)))
        (ν fun i => x (.inl i)) u.1) (w616463 (fun j k => x (.inl (j, .inl k))) u.1))
      (fun t => w687516 (σ + 2) (v585129 (fun y => w733006 (v233583 (fun i => x (.inl i)) y.1) * 2 ^ (σ + 2) + w595419 y) u.1) t) u.2)
    (by
      intro x b hx
      constructor
      · rintro ⟨⟨e1, e2⟩, w694113, w033666⟩
        refine ⟨funext fun w619415 => ?_, funext fun j => ?_⟩
        · obtain ⟨y, (_ | _) | t⟩ := w619415
          · exact e1 y
          · exact w694113 y
          · exact congrFun (w348184 (e2 y)) t
        · exact (w033666 j).trans (congrArg (· + x (.inl (j, .inl (.inl false)))) (w694113 (j, false)))
      · rintro ⟨rfl, hq⟩
        exact ⟨⟨fun y => rfl, fun y => w042790 ((w606565 _ _).trans_lt hX)⟩, fun y => rfl,
          fun j => congrFun hq j⟩)
  refine E.mono ?_ (fun _ h => h) fun _ _ => Iff.rfl
  have key : ∀ a g s : ℕ, 2 * (s + 4) + 3 + 6000 * (g + 2 * s + 7) * (s + 4) ^ 2 +
      40000 * (a + 3 * s + 6) * (s + 4) ^ 2 ≤ 5 * 10 ^ 6 * (a + g + s + 1) ^ 3 := by
    intro a g s
    have hb : 1 ≤ a + g + s + 1 := by omega
    have h4 : s + 4 ≤ 4 * (a + g + s + 1) := by omega
    have h7 : g + 2 * s + 7 ≤ 7 * (a + g + s + 1) := by omega
    have w911673 : a + 3 * s + 6 ≤ 6 * (a + g + s + 1) := by omega
    generalize a + g + s + 1 = β at *
    have hq : (s + 4) ^ 2 ≤ 16 * β ^ 2 := by nlinarith
    have w586233 := Nat.mul_le_mul h7 hq
    have w727708 := Nat.mul_le_mul w911673 hq
    have hb2 : β ≤ β ^ 3 := by nlinarith
    nlinarith
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]
  have := Nat.mul_le_mul_left (card J) (key (card w613442) (card Kg) σ)
  nlinarith

lemma v189190 {σ : ℕ} (w513829 : card J ≤ 2 ^ σ) : ∃ t : (J × ((Bool ⊕ w613442) ⊕ Kg) → F) → J → F,
    w523590 (10 ^ 8 * card J * (card w613442 + card Kg + σ + 1) ^ 3) t ∧ ∀ c, w071100 (fun j k => c (j, .inl k)) →
      (∀ i j, v244647 (fun j k => c (j, .inl k)) i j → t c i = t c j) ∧ ∀ (γ : Kg → F) (ρ v : F),
        2 * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k) ∧ t c j = v} ≤
        #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k} + 1 := by
  rcases Nat.eq_zero_or_pos (card J) with h0 | hpos
  · have : IsEmpty J := Fintype.card_eq_zero_iff.1 h0
    refine ⟨fun _ _ => 0, ?_, fun c _ => ⟨fun i => isEmptyElim i, fun γ ρ v => by simp⟩⟩
    unfold w523590
    refine w401149.2 ⟨Empty, Empty, inferInstance, inferInstance, Empty.elim, Empty.elim, by simp, by simp,
      fun x => ?_⟩
    simp [v777704, funext_iff]
  have hr := w654594 w513829
  choose π hπ using fun c : J × ((Bool ⊕ w613442) ⊕ Kg) → F => v308409 (fun j k => c (j, .inl k))
  have hdl : ∀ y : J × Bool, w595419 y < 2 ^ (σ + 2) := fun y => (w402682 y).trans hr.1
  have hb : ∀ i j : J, w595419 (i, false) < w595419 (j, true) := by
    intro i j
    have := w572574 i
    simp only [w595419, Bool.cond_true, Bool.cond_false]
    omega
  choose ν w563615 w678936 w228033 using fun c : J × ((Bool ⊕ w613442) ⊕ Kg) → F =>
    w372563 (fun j => w733006 (v233583 c j)) w746707 hdl hb
  have hpp := w807663 w513829 π ν w563615
  have w624778 : w646382 (1002 * (card J * (card w613442 + card Empty + 2 * σ + 4) * (σ + 1) ^ 2))
      fun c : J × ((Bool ⊕ w613442) ⊕ Kg) → F => v777704 (w071100 fun j k => c (j, .inl k)) := by
    refine w987486 (w609473 (w043679 (J := J) (w613442 := w613442) (Kv := Empty) le_rfl w513829 le_rfl)
      fun p => (p.1, Sum.elim Sum.inl Empty.elim p.2)) fun c => ?_
    simp only [w682678]
    congr 1
    exact propext ⟨fun h => ⟨h, fun _ _ _ k => k.elim⟩, And.left⟩
  have w446516 := v747052.v333875 (P := fun c : J × ((Bool ⊕ w613442) ⊕ Kg) → F => w071100 fun j k => c (j, .inl k))
    (g := fun c j => v992182 (w765907 (fun j k => c (j, .inl k)) (π c)) (ν c) (j, false) + c (j, .inl (.inl false)))
    w624778 (hpp.mono le_rfl (fun z hz => hπ _ hz) fun _ _ => Iff.rfl)
  refine ⟨_, w512910 w446516 ?_, fun c w573381 => ?_⟩
  · have key : ∀ n a g s : ℕ, 1 ≤ n → 10 * (1002 * (n * (a + 0 + 2 * s + 4) * (s + 1) ^ 2) +
        5 * 10 ^ 6 * n * (a + g + s + 1) ^ 3 + n) + 3 ≤ 10 ^ 8 * n * (a + g + s + 1) ^ 3 := by
      intro n a g s hn
      have h4 : a + 0 + 2 * s + 4 ≤ 4 * (a + g + s + 1) := by omega
      have h1 : s + 1 ≤ a + g + s + 1 := by omega
      have hb : 1 ≤ a + g + s + 1 := by omega
      generalize a + g + s + 1 = β at *
      have hq : (s + 1) ^ 2 ≤ β ^ 2 := Nat.pow_le_pow_left h1 2
      have e := Nat.mul_le_mul h4 hq
      have w924906 : 1 ≤ β ^ 3 := Nat.one_le_pow _ _ hb
      have hnb : n ≤ n * β ^ 3 := Nat.le_mul_of_pos_right n w924906
      have e2 : n * (a + 0 + 2 * s + 4) * (s + 1) ^ 2 ≤ n * (4 * β ^ 3) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left n (by nlinarith)
      nlinarith
    rw [Fintype.card_empty]
    exact key _ _ _ _ hpos
  simp only [w573381, ↓reduceIte]
  have hI := hπ c w573381
  have hmt := w365695 hr.2 hI
  have w847432 : ∀ z, ν c z ≠ z := fun z e => ((w563615 c z (ν c z)).2 rfl).2 (by rw [e])
  have w149773 : Function.Involutive (ν c) := fun x =>
    ((w563615 c (ν c x) x).1 (let h := (w563615 c x (ν c x)).2 rfl; ⟨h.1.symm, Ne.symm h.2⟩)).symm
  have w702202 := w853784 (fun x => hmt.w236211 x) hmt.v164908 w149773 w847432
  refine ⟨fun i j hij => ?_, fun γ ρ v => ?_⟩
  · obtain ⟨-, -, hact⟩ := hI i
    rcases ((hact hij.1).2 j).1 hij with rfl | rfl
    · rfl
    · have hd : w765907 (fun j k => c (j, .inl k)) (π c) (i, false) = (π c i, false) := by
        simp [w765907, hij.1]
      have hs := (w702202 (i, false)).1
      rw [hd] at hs
      have two : ∀ a b : F, a ≠ b → b = a + 1 := by decide
      have w379490 := two _ _ (hact hij.1).1
      have w352388 : ∀ a b : F, a + b = a + 1 + (b + 1) := by decide
      rw [hs]
      exact (w352388 _ _).trans (congrArg _ w379490.symm)
  · have w593734 : ∀ i j, (c (i, .inl (.inl true)) = 1 ∧ c (i, .inl (.inl false)) = ρ ∧ ∀ k, c (i, .inr k) = γ k) →
        (w733006 (v233583 c i) = w733006 (v233583 c j) ↔
          c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ k, c (j, .inr k) = γ k) := by
      rintro i j ⟨a, r, g⟩
      rw [w370395]
      constructor
      · rintro ⟨hb, ht⟩
        exact ⟨(hb true).symm.trans a, (hb false).symm.trans r, fun k => (ht k).symm.trans (g k)⟩
      · rintro ⟨a', r', g'⟩
        refine ⟨fun b => ?_, fun k => (g k).trans (g' k).symm⟩
        cases b
        · exact r.trans r'.symm
        · exact a.trans a'.symm
    refine w351926 (σ := ν c) (s := v992182 (w765907 (fun j k => c (j, .inl k)) (π c)) (ν c)) (v := v - ρ)
      w149773.injective (fun z => (w702202 z).2) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (w593734 j _ hj).1 (w678936 c (j, false)).symm
    · intro i hi j hj hti w271128
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact w228033 c i j ((w593734 i j hi).2 hj) hti w271128
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨hj.1, ?_⟩
      rw [← hj.2, hj.1.2.1]
      ring

end
end w357961.v810778.v335278
