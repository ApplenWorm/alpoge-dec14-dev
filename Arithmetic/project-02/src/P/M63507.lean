import P.M72197

open Equiv Equiv.Perm Function Finset w439130.w705092.Order w439130.w705092.v256363

namespace w439130.w705092.v256363.w438592.v050344.w178073

section Basic
variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

theorem w706852 (hW : w014962) (ε : Fin (d + 2) → Sym2 V) (w : V) (g h : Order.v895175 (d + 2)) :
    v380217 ε w (g * h) = v380217 ε (v380217 ε w g) h := (((hW d V ε w).2.2.2.2 g).1 h).1

theorem w506099 (hW : w014962) (ε : Fin (d + 2) → Sym2 V) (w : V) (g h : Order.v895175 (d + 2)) :
    v809484 ε w (g * h) = v809484 ε w g * v809484 ε (v380217 ε w g) h := (((hW d V ε w).2.2.2.2 g).1 h).2

theorem w009401 (hW : w014962) (ε : Fin (d + 2) → Sym2 V) (w : V) : v380217 ε w 1 = w := (hW d V ε w).2.1

theorem w382289 (hW : w014962) (ε : Fin (d + 2) → Sym2 V) (w : V) : v809484 ε w 1 = 1 := (hW d V ε w).2.2.1

theorem w820642 (hW : w014962) (ε : Fin (d + 2) → Sym2 V) (w : V) (g : Order.v895175 (d + 2)) :
    v380217 ε w (v809484 ε w g) = v380217 ε w g := ((hW d V ε w).2.2.2.2 g).2.1

noncomputable def w075462 (hW : w014962) (ε : Fin (d + 2) → Sym2 V) (g : Order.v895175 (d + 2)) : Perm V where
  toFun w := v380217 ε w g
  invFun w := v380217 ε w g⁻¹
  left_inv w := by
    show v380217 ε (v380217 ε w g) g⁻¹ = w
    rw [← w706852 hW, mul_inv_cancel, w009401 hW]
  right_inv w := by
    show v380217 ε (v380217 ε w g⁻¹) g = w
    rw [← w706852 hW, inv_mul_cancel, w009401 hW]

theorem w476385 (hW : w014962) (ε : Fin (d + 2) → Sym2 V) (g : Order.v895175 (d + 2)) (w : V) :
    w075462 hW ε g w = v380217 ε w g := rfl

theorem w099012 (hW : w014962) (ε : Fin (d + 2) → Sym2 V) (g : Order.v895175 (d + 2)) (n : ℕ) (w : V) :
    (w075462 hW ε g ^ n) w = v380217 ε w (g ^ n) := by
  induction n generalizing w with
  | zero => simp [w009401 hW]
  | succ n ih => rw [pow_succ, Perm.mul_apply, ih, w476385, ← w706852 hW, ← pow_succ']

theorem w108522 (hW : w014962) (ε : Fin (d + 2) → Sym2 V) (g : Order.v895175 (d + 2)) (n : ℕ)
    (w : V) : (w075462 hW ε g)^[n] w = v380217 ε w (g ^ n) := by
  rw [Equiv.Perm.iterate_eq_pow, w099012]

theorem w211154 (hW : w014962) (ε : Fin (d + 2) → Sym2 V) (g : Order.v895175 (d + 2)) (n : ℤ) (w : V) :
    (w075462 hW ε g ^ n) w = v380217 ε w (g ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, w099012]
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, Perm.inv_eq_iff_eq, w099012, ← w706852 hW, inv_mul_cancel,
      w009401 hW]

theorem w543914 (hW : w014962) (ε : Fin (d + 2) → Sym2 V) (g : Order.v895175 (d + 2)) (w : V)
    (h : v380217 ε w g = w) (n : ℕ) : v809484 ε w (g ^ n) = v809484 ε w g ^ n := by
  induction n with
  | zero => simp [w382289 hW]
  | succ n ih =>
    have hd : v380217 ε w (g ^ n) = w := by
      rw [← w099012 hW]
      exact Perm.pow_apply_eq_self_of_apply_eq_self h n
    rw [pow_succ, w506099 hW, ih, hd, pow_succ]

theorem w277734 : v394181 (∅ : Finset (Fin (d + 2))) = 1 := by
  simp [v394181, v333374]

theorem w655818 {col : Fin (d + 2) → ℕ} (hcol : Monotone col) (t : ℕ) :
    ∀ l : List (Fin (d + 2)), l.Pairwise (· ≤ ·) →
      l.filter (· ∈ ({j | col j < t + 1} : Finset (Fin (d + 2)))) =
        l.filter (· ∈ ({j | col j < t} : Finset (Fin (d + 2)))) ++
          l.filter (· ∈ ({j | col j = t} : Finset (Fin (d + 2)))) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro hp
    rw [List.pairwise_cons] at hp
    have w112245 : ∀ b ∈ l, col a ≤ col b := fun b hb => hcol (hp.1 b hb)
    have ih := ih hp.2
    simp only [List.filter_cons, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Nat.lt_succ_iff] at ih ⊢
    by_cases h1 : col a < t
    · simp [h1, h1.le, Nat.ne_of_lt h1, ih]
    · by_cases h2 : col a = t
      · have hnil : l.filter (fun j => decide (col j < t)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb
          have := w112245 b hb
          simp
          omega
        simp [h2, ih, hnil]
      · have h3 : ¬col a ≤ t := by omega
        simp [h1, h2, h3, ih]

theorem w752731 {col : Fin (d + 2) → ℕ} (hcol : Monotone col) (t : ℕ) :
    v394181 ({j | col j < t + 1} : Finset (Fin (d + 2))) =
      v394181 ({j | col j < t} : Finset (Fin (d + 2))) * v394181 ({j | col j = t} : Finset (Fin (d + 2))) := by
  unfold v394181
  rw [w655818 hcol t _ (List.pairwise_le_finRange _)]
  simp [v333374]

theorem w398382 {col : Fin (d + 2) → ℕ} {T : ℕ} (hT : ∀ j, col j < T) :
    v394181 ({j | col j < T} : Finset (Fin (d + 2))) = v394181 univ := by
  have h : ({j | col j < T} : Finset (Fin (d + 2))) = univ := by
    ext j
    simp [hT j]
  rw [h]

theorem w100721 (hW : w014962) {ε : Fin (d + 2) → Sym2 V} (hr : w141930 ε) (u : V) (n : ℕ)
    (hn : 0 < n) (h : v380217 ε u (v394181 univ ^ n) = u) : Fintype.card V ≤ n := by
  classical
  have hp : IsPeriodicPt (w075462 hW ε (v394181 univ)) n u := by
    show _ = _
    rw [w108522]
    exact h
  have hsub : (univ : Finset V) ⊆ (range n).image (fun m => (w075462 hW ε (v394181 univ))^[m] u) := by
    intro x _
    obtain ⟨m, hm⟩ := hr.2 u x
    rw [mem_image]
    exact ⟨m % n, mem_range.2 (Nat.mod_lt _ hn), by rw [hp.iterate_mod_apply, w108522, hm]⟩
  rw [← card_univ]
  exact (card_le_card hsub).trans (card_image_le.trans (card_range n).le)

theorem w794508 (hW : w014962) {ε : Fin (d + 2) → Sym2 V} (hr : w141930 ε) {v : V}
    (w573381 : ¬v556251 ε univ v) (w : V) : ¬v556251 ε univ w := by
  rintro ⟨m, hm, w450383⟩
  obtain ⟨n, rfl⟩ := hr.2 v w
  set δ : Order.v895175 (d + 2) := v394181 univ
  set τ := w075462 hW ε δ
  have hw : v380217 ε (v380217 ε v (δ ^ n)) (δ ^ m) = v380217 ε v (δ ^ n) := by
    rw [← w820642 hW, w450383, w009401 hW]
  have hv' : v380217 ε v (δ ^ m) = v := by
    rw [← w099012 hW, ← w099012 hW, ← Perm.mul_apply, ← pow_add, Nat.add_comm m n, pow_add,
      Perm.mul_apply] at hw
    rw [← w099012 hW]
    exact (τ ^ n).injective hw
  have h1 : v809484 ε v (δ ^ (n + m)) = v809484 ε v (δ ^ n) := by
    rw [pow_add, w506099 hW, w450383, mul_one]
  have h2 : v809484 ε v (δ ^ (n + m)) = v809484 ε v (δ ^ m) * v809484 ε v (δ ^ n) := by
    rw [Nat.add_comm n m, pow_add, w506099 hW, hv']
  have h3 : v809484 ε v (δ ^ m) = 1 := mul_right_cancel ((h2.symm.trans h1).trans (one_mul _).symm)
  exact w573381 ⟨m, hm, h3⟩

theorem w102638 (hW : w014962) (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (w : V)
    (h : v556251 ε S w) : v556251 ε S (v380217 ε w (v394181 S)) := by
  obtain ⟨n, hn, w450383⟩ := h
  refine ⟨n, hn, ?_⟩
  have hd : v380217 ε w (v394181 S ^ n) = w := by rw [← w820642 hW, w450383, w009401 hW]
  have h1 : v809484 ε w (v394181 S ^ (n + 1)) = v809484 ε w (v394181 S) := by
    rw [pow_succ, w506099 hW, w450383, hd, one_mul]
  have h2 : v809484 ε w (v394181 S ^ (n + 1)) = v809484 ε w (v394181 S) * v809484 ε (v380217 ε w (v394181 S)) (v394181 S ^ n) := by
    rw [pow_succ', w506099 hW]
  exact mul_left_cancel ((h2.symm.trans h1).trans (mul_one _).symm)

end Basic

end w439130.w705092.v256363.w438592.v050344.w178073
