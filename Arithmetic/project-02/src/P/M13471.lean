import P.M72197

open Filter w439130.w705092.Order

namespace w439130.w705092.v256363

section Orientation

variable {Γ : Type} [Group Γ] {W : Γ → ℤ}

private theorem w193527 (hinv : ∀ g, W g⁻¹ = -W g) : W 1 = 0 := by
  have h := hinv 1
  rw [inv_one] at h
  omega

private theorem w355808 (hinv : ∀ g, W g⁻¹ = -W g) (g h : Γ) :
    w939607 W h g = -w939607 W g h := by
  have h1 := hinv (g⁻¹ * h)
  rw [mul_inv_rev, inv_inv] at h1
  unfold w939607
  omega

private theorem w097058 (hinv : ∀ g, W g⁻¹ = -W g) (g : Γ) : w939607 W g g = 0 := by
  unfold w939607
  rw [inv_mul_cancel, w193527 hinv]
  ring

private theorem w887416 (hinv : ∀ g, W g⁻¹ = -W g) (g : Γ) : w939607 W 1 g = 0 := by
  unfold w939607
  rw [inv_one, one_mul, w193527 hinv]
  ring

private theorem w651435 (g h k : Γ) :
    w939607 W g h + w939607 W h k - w939607 W g k = w939607 W (g⁻¹ * h) (g⁻¹ * k) := by
  have e : (g⁻¹ * h)⁻¹ * (g⁻¹ * k) = h⁻¹ * k := by group
  unfold w939607
  rw [e]
  ring

private theorem w628319 (hinv : ∀ g, W g⁻¹ = -W g) (a b : Γ) :
    w939607 W a⁻¹ (a⁻¹ * b) = -w939607 W a b := by
  unfold w939607
  rw [inv_inv, mul_inv_cancel_left, hinv]
  ring

private theorem w122704 {e : Γ} (hC : w984691 W e) (a b : Γ) : w939607 W a b ≤ 1 := by
  by_cases ha : a = 1
  · subst ha
    rw [w887416 hC.inv]
    omega
  by_cases hb : b = 1
  · subst hb
    unfold w939607
    rw [mul_one, hC.inv, w193527 hC.inv]
    omega
  by_cases hab : a = b
  · subst hab
    rw [w097058 hC.inv]
    omega
  rcases hC.unit a b ha hb hab with h | h <;> omega

end Orientation

section w731238

variable {d : ℕ}

private theorem w778200 (l l' : List (Fin d)) : v333374 (l ++ l') = v333374 l * v333374 l' := by
  simp [v333374]

private theorem w394143 (a : Fin d) : gen a * gen a = 1 := by
  rw [gen, PresentedGroup.of, ← map_mul]
  exact PresentedGroup.one_of_mem ⟨a, rfl⟩

private theorem w916671 (y : List (Fin d)) : ∀ x : List (Fin d), v035323 x → v035323 y →
    ∃ x₁ x₂ y₂, x = x₁ ++ x₂ ∧ x₂.length ≤ y.length ∧ v035323 (x₁ ++ y₂) ∧
      v333374 (x₁ ++ y₂) = v333374 x * v333374 y := by
  induction y with
  | nil => intro x hx _; exact ⟨x, [], [], by simp, by simp, by simpa using hx, by simp [v333374]⟩
  | cons a y ih =>
    intro x hx hy
    have hy' : v035323 y := hy.tail
    by_cases hl : x.getLast? = some a
    · obtain ⟨x₀, rfl⟩ := List.getLast?_eq_some_iff.1 hl
      have hx₀ : v035323 x₀ := (List.isChain_append.1 hx).1
      obtain ⟨x₁, x₂, y₂, h1, h2, h3, h4⟩ := ih x₀ hx₀ hy'
      refine ⟨x₁, x₂ ++ [a], y₂, by simp [h1], by simp; omega, h3, ?_⟩
      rw [h4, w778200, show a :: y = [a] ++ y from rfl, w778200]
      simp only [v333374, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [mul_assoc, ← mul_assoc (gen a), w394143, one_mul]
    · refine ⟨x, [], a :: y, by simp, by simp, ?_, by simp [w778200]⟩
      rw [v035323, List.isChain_append]
      refine ⟨hx, hy, ?_⟩
      intro u hu v w573381 w713276
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at w573381
      subst w573381 w713276
      exact hl hu

private theorem w063889 (hN : v092584) (hB : v782116) (P x : ℕ → Order.v895175 (d + 2))
    (H : Order.v895175 (d + 2)) (L : ℕ) (hP : Function.Injective P)
    (w550723 : ∀ n, 0 < n → w939607 w077945 (P n) H = 1) (hx : ∀ n, (w086941 (x n)).length ≤ L) :
    ∀ᶠ n in atTop, w939607 w077945 (P n * x n) H = 1 := by
  have w581550 : ∀ g : Order.v895175 (d + 2), v035323 (w086941 g) ∧ v333374 (w086941 g) = g := fun g =>
    Classical.epsilon_spec (p := fun l => v035323 l ∧ v333374 l = g) (hN (d + 2) g).exists
  have hlen : ∀ᶠ n in atTop, (w086941 H).length + L < (w086941 (P n)).length := by
    have hinj : Function.Injective fun n => w086941 (P n) := fun a b e => hP (by
      rw [← (w581550 (P a)).2, ← (w581550 (P b)).2]
      exact congrArg v333374 e)
    have hfin : {n | (w086941 (P n)).length ≤ (w086941 H).length + L}.Finite :=
      (List.finite_length_le (Fin (d + 2)) _).preimage hinj.injOn
    rw [← Nat.cofinite_eq_atTop]
    filter_upwards [hfin.eventually_cofinite_notMem] with n hn
    simp only [not_le] at hn
    exact hn
  filter_upwards [hlen, eventually_gt_atTop 0] with n hn hpos
  obtain ⟨w718960, hpW⟩ := w581550 (P n)
  obtain ⟨w944736, w209920⟩ := w581550 H
  obtain ⟨w255358, hqW⟩ := w581550 (x n)
  obtain ⟨-, -, -, hsplit, w574403⟩ := hB (d + 2)
  obtain ⟨x₁, x₂, y₂, hx12, hx2, w418967, hw⟩ := w916671 (w086941 (x n)) (w086941 (P n)) w718960 w255358
  obtain ⟨u, v', w', hp, hm, hhead⟩ := hsplit (w086941 (P n)) (w086941 H)
  have l1 := congrArg List.length hx12
  have w079641 := congrArg List.length hm
  have w166225 := congrArg List.length hp
  have hxn := hx n
  simp only [List.length_append] at l1 w079641 w166225
  obtain ⟨a, v'', rfl⟩ : ∃ a v'', v' = a :: v'' := by
    cases v' with
    | nil => simp at w166225; omega
    | cons a v'' => exact ⟨a, v'', rfl⟩
  have hpre : (u ++ [a]) <+: x₁ := by
    apply List.prefix_of_prefix_length_le (l₃ := w086941 (P n))
    · rw [hp]
      exact ⟨v'', by simp⟩
    · rw [hx12]
      exact List.prefix_append _ _
    · simp only [List.length_append, List.length_singleton]
      omega
  obtain ⟨t, ht⟩ := hpre
  have hxy : x₁ ++ y₂ = u ++ a :: (t ++ y₂) := by
    rw [← ht]
    simp
  have e1 := w574403 u (a :: v'') w' (hp ▸ w718960) (hm ▸ w944736) hhead
  have e2 := w574403 u (a :: (t ++ y₂)) w' (hxy ▸ w418967) (hm ▸ w944736) fun b hb => hhead b (by simpa using hb)
  have hX : v333374 (u ++ a :: (t ++ y₂)) = P n * x n := by
    rw [← hxy, hw, hpW, hqW]
  calc w939607 w077945 (P n * x n) H = w939607 w077945 (v333374 (u ++ a :: (t ++ y₂))) (v333374 (u ++ w')) := by
        rw [hX, ← hm, w209920]
    _ = w939607 w077945 (v333374 (u ++ a :: v'')) (v333374 (u ++ w')) := by
        rw [e2, e1]
        rfl
    _ = w939607 w077945 (P n) H := by rw [← hp, hpW, ← hm, w209920]
    _ = 1 := w550723 n hpos

end w731238

section Walks

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V}
  {S : Finset (Fin (d + 2))}

private theorem w784523 (hW : w014962) (v : V) (g h : Order.v895175 (d + 2)) :
    v380217 ε v (g * h) = v380217 ε (v380217 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).1

private theorem w033457 (hW : w014962) (v : V) (g h : Order.v895175 (d + 2)) :
    v809484 ε v (g * h) = v809484 ε v g * v809484 ε (v380217 ε v g) h :=
  (((hW d V ε v).2.2.2.2 g).1 h).2

private theorem w413248 (hW : w014962) (v : V) : v380217 ε v 1 = v := (hW d V ε v).2.1

private theorem w240869 (hW : w014962) (v : V) : v809484 ε v 1 = 1 := (hW d V ε v).2.2.1

private theorem w944533 (hW : w014962) (v : V) (g : Order.v895175 (d + 2)) :
    v380217 ε v (v809484 ε v g) = v380217 ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.1

private theorem w787622 (hW : w014962) (v : V) (g : Order.v895175 (d + 2)) :
    v380217 ε v (g ^ (Fintype.card V).factorial) = v :=
  ((hW d V ε v).2.2.2.2 g).2.2.2.2.1

private theorem w042990 (hW : w014962) (u : V) (g : Order.v895175 (d + 2)) :
    v380217 ε (v380217 ε u g) g⁻¹ = u := by
  rw [← w784523 hW, mul_inv_cancel, w413248 hW]

private theorem w624167 (hW : w014962) (u : V) (g : Order.v895175 (d + 2)) :
    v809484 ε (v380217 ε u g) g⁻¹ = (v809484 ε u g)⁻¹ := by
  have h := w033457 hW (ε := ε) u g g⁻¹
  rw [mul_inv_cancel, w240869 hW] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem w405045 (hW : w014962) (v : V) (g : Order.v895175 (d + 2)) (m n : ℤ) :
    v809484 ε v (g ^ (m + n)) = v809484 ε v (g ^ m) * v809484 ε (v380217 ε v (g ^ m)) (g ^ n) := by
  rw [zpow_add, w033457 hW]

private theorem w481939 (S : Finset (Fin d)) : v394181 S ∈ v121055 S := by
  unfold v394181 v333374
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using (List.mem_filter.1 hi).2, rfl⟩

private theorem w102638 (hW : w014962) {u : V} (hu : v556251 ε S u) :
    v556251 ε S (v380217 ε u (v394181 S)) := by
  obtain ⟨N, hN, h1⟩ := hu
  refine ⟨N, hN, ?_⟩
  have hd : v380217 ε u (v394181 S ^ N) = u := by rw [← w944533 hW, h1, w413248 hW]
  have e : v809484 ε u (v394181 S) * v809484 ε (v380217 ε u (v394181 S)) (v394181 S ^ N) = v809484 ε u (v394181 S) * 1 := by
    rw [← w033457 hW, ← pow_succ', pow_succ, w033457 hW, h1, hd, one_mul, mul_one]
  exact mul_left_cancel e

private theorem w807325 (hW : w014962) {u : V} (hu : v556251 ε S u) (k : ℕ) :
    v556251 ε S (v380217 ε u (v394181 S ^ k)) := by
  induction k with
  | zero => rwa [pow_zero, w413248 hW]
  | succ k ih =>
    rw [pow_succ, w784523 hW]
    exact w102638 hW ih

private theorem w307935 (hW : w014962) {v : V} (m : ℤ)
    (h : v556251 ε S (v380217 ε v (v394181 S ^ m))) : v556251 ε S v := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · rw [zpow_natCast] at h
    have hK := Nat.factorial_pos (Fintype.card V)
    have hle : k ≤ k * (Fintype.card V).factorial := Nat.le_mul_of_pos_right k hK
    have e : v380217 ε (v380217 ε v (v394181 S ^ k)) (v394181 S ^ (k * (Fintype.card V).factorial - k)) = v := by
      rw [← w784523 hW, ← pow_add, Nat.add_sub_cancel' hle, pow_mul, w787622 hW]
    have := w807325 hW h (k * (Fintype.card V).factorial - k)
    rwa [e] at this
  · have e : v380217 ε (v380217 ε v (v394181 S ^ (-(k : ℤ)))) (v394181 S ^ k) = v := by
      rw [← w784523 hW, ← zpow_natCast, ← zpow_add, neg_add_cancel, zpow_zero, w413248 hW]
    have := w807325 hW h k
    rwa [e] at this

private theorem w537309 (hW : w014962) {v : V} (w573381 : ¬v556251 ε S v) {m n : ℤ} (hmn : m < n) :
    v809484 ε v (v394181 S ^ n) ≠ v809484 ε v (v394181 S ^ m) := by
  intro h'
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hmn.le)
  have e : v809484 ε v (v394181 S ^ m) * v809484 ε (v380217 ε v (v394181 S ^ m)) (v394181 S ^ k) =
      v809484 ε v (v394181 S ^ n) := by
    rw [← w033457 hW, ← zpow_natCast, ← hk, ← zpow_add, show m + (n - m) = n by ring]
  apply w573381
  apply w307935 hW m
  exact ⟨k, by omega, mul_left_cancel (e.trans (h'.trans (mul_one _).symm))⟩

private theorem w842929 (hW : w014962) {v : V} (w573381 : ¬v556251 ε S v) {j b : ℕ} (w246939 : j < b) :
    v809484 ε v (v394181 S ^ b) ≠ v809484 ε v (v394181 S ^ j) := by
  have := w537309 hW w573381 (m := j) (n := b) (by exact_mod_cast w246939)
  rwa [zpow_natCast, zpow_natCast] at this

private theorem w449876 (hC : v635669) (hL : w533583) (hW : w014962) {w : V}
    {h : Order.v895175 (d + 2)} (hh : h ∈ v121055 S) (N : ℕ)
    (w713276 : ∀ j ≤ N, v809484 ε w h ≠ v809484 ε w (v394181 S ^ j)) :
    ∀ n, 0 < n → n ≤ N → w939607 w077945 (v809484 ε w (v394181 S ^ n)) (v809484 ε w h) = 1 := by
  intro n
  induction n with
  | zero => intro h0; omega
  | succ n ih =>
    intro _ hnN
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [zero_add, pow_one]
      refine hL d V ε S w h hh ?_ ?_
      · have := w713276 0 (by omega)
        rwa [pow_zero, w240869 hW] at this
      · have := w713276 1 (by omega)
        rwa [pow_one] at this
    · have ihn := ih hpos (by omega)
      have hB : v809484 ε w (v394181 S ^ (n + 1)) =
          v809484 ε w (v394181 S ^ n) * v809484 ε (v380217 ε w (v394181 S ^ n)) (v394181 S) := by
        rw [pow_succ, w033457 hW]
      have hH : v809484 ε w h =
          v809484 ε w (v394181 S ^ n) * v809484 ε (v380217 ε w (v394181 S ^ n)) ((v394181 S ^ n)⁻¹ * h) := by
        rw [← w033457 hW, mul_inv_cancel_left]
      have hh' : (v394181 S ^ n)⁻¹ * h ∈ v121055 S :=
        Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (w481939 S) n)) hh
      have w464930 := hL d V ε S (v380217 ε w (v394181 S ^ n)) _ hh'
        (fun e => w713276 n (by omega) (by rw [hH, e, mul_one]))
        (fun e => w713276 (n + 1) hnN (by rw [hH, hB, e]))
      have w812574 := w651435 (W := w077945) (v809484 ε w (v394181 S ^ n))
        (v809484 ε w (v394181 S ^ (n + 1))) (v809484 ε w h)
      have e1 : (v809484 ε w (v394181 S ^ n))⁻¹ * v809484 ε w (v394181 S ^ (n + 1)) =
          v809484 ε (v380217 ε w (v394181 S ^ n)) (v394181 S) := by
        rw [hB, inv_mul_cancel_left]
      have e2 : (v809484 ε w (v394181 S ^ n))⁻¹ * v809484 ε w h =
          v809484 ε (v380217 ε w (v394181 S ^ n)) ((v394181 S ^ n)⁻¹ * h) := by
        rw [← hH.symm, inv_mul_cancel_left]
      rw [e1, e2, w464930, ihn] at w812574
      have h1 := w122704 (hC d) (v809484 ε w (v394181 S ^ n)) (v809484 ε w (v394181 S ^ (n + 1)))
      have h2 := w122704 (hC d) (v809484 ε w (v394181 S ^ (n + 1))) (v809484 ε w h)
      omega

private theorem w293863 (hC : v635669) (hL : w533583) (hW : w014962) {w : V}
    {h : Order.v895175 (d + 2)} (hh : h ∈ v121055 S) (hoff : w932892 ε S w h) {n : ℕ} (hn : 0 < n) :
    w939607 w077945 (v809484 ε w (v394181 S ^ n)) (v809484 ε w h) = 1 :=
  w449876 hC hL hW hh n (fun j _ e => hoff j (by rw [e, zpow_natCast])) n hn le_rfl

private theorem w602166 (hC : v635669) (hL : w533583) (hW : w014962) {v : V}
    {h : Order.v895175 (d + 2)} (hh : h ∈ v121055 S) (hoff : w932892 ε S v h) (m : ℤ) :
    w939607 w077945 (v809484 ε v (v394181 S ^ m)) (v809484 ε v h) = if 0 < m then 1 else if m = 0 then 0 else -1 := by
  split_ifs with hm hm0
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
    rw [zpow_natCast]
    exact w293863 hC hL hW hh hoff (by omega)
  · subst hm0
    simp [w240869 hW, w887416 (hC d).inv]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
    have hdu : v380217 ε (v380217 ε v (v394181 S ^ m)) (v394181 S ^ (-m)) = v := by
      rw [← w784523 hW, ← zpow_add, add_neg_cancel, zpow_zero, w413248 hW]
    have w628194 : v809484 ε (v380217 ε v (v394181 S ^ m)) (v394181 S ^ (-m)) = (v809484 ε v (v394181 S ^ m))⁻¹ := by
      rw [zpow_neg]
      exact w624167 hW v _
    have hh' : v394181 S ^ (-m) * h ∈ v121055 S :=
      Subgroup.mul_mem _ (Subgroup.zpow_mem _ (w481939 S) _) hh
    have w450383 : v809484 ε (v380217 ε v (v394181 S ^ m)) (v394181 S ^ (-m) * h) =
        (v809484 ε v (v394181 S ^ m))⁻¹ * v809484 ε v h := by
      rw [w033457 hW, w628194, hdu]
    have w325487 : w932892 ε S (v380217 ε v (v394181 S ^ m)) (v394181 S ^ (-m) * h) := by
      intro j e
      apply hoff (m + j)
      rw [w405045 hW, ← e, w450383, mul_inv_cancel_left]
    have := w293863 hC hL hW hh' w325487 (n := k) (by omega)
    rw [w450383, ← zpow_natCast, ← hk, w628194, w628319 (hC d).inv] at this
    omega

private theorem w950355 (hW : w014962) {v : V} {h : Order.v895175 (d + 2)} (hoff : w932892 ε S v h) :
    w932892 ε S (v380217 ε v h) h⁻¹ := by
  intro k e
  have hinv : v809484 ε (v380217 ε v h) h⁻¹ = (v809484 ε v h)⁻¹ := w624167 hW v h
  have hd : v380217 ε (v380217 ε v h) (v394181 S ^ k) = v := by
    rw [← w944533 hW _ (v394181 S ^ k), ← e, w944533 hW, w042990 hW]
  have := w033457 hW (ε := ε) (v380217 ε v h) (v394181 S ^ k) (v394181 S ^ (-k))
  rw [← zpow_add, add_neg_cancel, zpow_zero, w240869 hW, hd, ← e, hinv] at this
  exact hoff (-k) (inv_mul_eq_one.mp this.symm)

private theorem w210514 (hC : v635669) (hL : w533583) (hW : w014962) {w : V}
    (hw : ¬v556251 ε S w) {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    w939607 w077945 (v809484 ε w (v394181 S ^ a)) (v809484 ε w (v394181 S ^ b)) = 1 :=
  w449876 hC hL hW (Subgroup.pow_mem _ (w481939 S) b) (b - 1)
    (fun j hj => w842929 hW hw (by omega)) a ha (by omega)

private theorem w299891 (hC : v635669) (hL : w533583) (hW : w014962) {v : V}
    (w573381 : ¬v556251 ε S v) {m n : ℤ} (hmn : m < n) (hs : 0 < m ∨ n < 0) :
    w939607 w077945 (v809484 ε v (v394181 S ^ m)) (v809484 ε v (v394181 S ^ n)) = 1 := by
  rcases hs with hm | hn
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hm.le
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (hm.trans hmn).le
    rw [zpow_natCast, zpow_natCast]
    exact w210514 hC hL hW w573381 (by omega) (by omega)
  · have hu : ¬v556251 ε S (v380217 ε v (v394181 S ^ m)) := fun h => w573381 (w307935 hW m h)
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hmn.le)
    obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m)
    have e1 : v809484 ε v (v394181 S ^ m) * v809484 ε (v380217 ε v (v394181 S ^ m)) (v394181 S ^ a) =
        v809484 ε v (v394181 S ^ n) := by
      rw [← w033457 hW, ← zpow_natCast, ← ha, ← zpow_add, show m + (n - m) = n by ring]
    have e2 : v809484 ε (v380217 ε v (v394181 S ^ m)) (v394181 S ^ b) = (v809484 ε v (v394181 S ^ m))⁻¹ := by
      rw [← zpow_natCast, ← hb, zpow_neg]
      exact w624167 hW v _
    have h1 := w210514 hC hL hW hu (a := a) (b := b) (by omega) (by omega)
    rw [e2] at h1
    have h2 := w628319 (hC d).inv (v809484 ε v (v394181 S ^ m))⁻¹
      (v809484 ε (v380217 ε v (v394181 S ^ m)) (v394181 S ^ a))
    rw [inv_inv, e1] at h2
    have h3 := w355808 (hC d).inv (v809484 ε (v380217 ε v (v394181 S ^ m)) (v394181 S ^ a))
      (v809484 ε v (v394181 S ^ m))⁻¹
    omega

end Walks

theorem w126372 : w304553 := by
  intro hN hB hC hW hL d V _ _ ε S v
  refine ⟨fun w573381 => ⟨fun m n e => ?_, fun m n hmn hs => w299891 hC hL hW w573381 hmn hs⟩,
    fun h hh hoff => ?_⟩
  · by_contra w713276
    rcases lt_or_gt_of_ne w713276 with hlt | hlt
    · exact w537309 hW w573381 hlt e.symm
    · exact w537309 hW w573381 hlt e
  have w440319 := w950355 hW hoff
  have w691946 : h⁻¹ ∈ v121055 S := Subgroup.inv_mem _ hh
  have hinv : v809484 ε (v380217 ε v h) h⁻¹ = (v809484 ε v h)⁻¹ := w624167 hW v h
  have w573381 : ¬v556251 ε S v := by
    rintro ⟨N, w595136, h1⟩
    have := w293863 hC hL hW hh hoff w595136
    rw [h1, w887416 (hC d).inv] at this
    omega
  have hright : ∀ n : ℕ, 0 < n → w939607 w077945 (v809484 ε v h) (v809484 ε v (h * v394181 S ^ n)) = 1 := by
    intro n hn
    have h1 := w293863 hC hL hW w691946 w440319 hn
    have h2 := w628319 (hC d).inv (v809484 ε v h)⁻¹ (v809484 ε (v380217 ε v h) (v394181 S ^ n))
    rw [inv_inv, hinv, w355808 (hC d).inv] at *
    rw [w033457 hW]
    omega
  refine ⟨w573381, ?_, fun n hn => ⟨w293863 hC hL hW hh hoff hn, hright n hn⟩, fun g => ?_,
    fun g hg w063454 n w hw => ?_⟩
  · rintro ⟨N, w595136, h1⟩
    have := w293863 hC hL hW w691946 w440319 w595136
    rw [h1, w887416 (hC d).inv] at this
    omega
  · have w027417 : Function.Injective fun n : ℕ => v809484 ε v (v394181 S ^ n) := by
      intro a b e
      by_contra w713276
      rcases lt_or_gt_of_ne w713276 with hlt | hlt
      · exact w842929 hW w573381 hlt e.symm
      · exact w842929 hW w573381 hlt e
    have := w063889 hN hB (fun n => v809484 ε v (v394181 S ^ n))
      (fun n => v809484 ε (v380217 ε v (v394181 S ^ n)) g) (v809484 ε v h)
      (Finset.univ.sup fun w => (w086941 (v809484 ε w g)).length) w027417
      (fun n hn => w293863 hC hL hW hh hoff hn)
      (fun n => Finset.le_sup (f := fun w => (w086941 (v809484 ε w g)).length) (Finset.mem_univ _))
    filter_upwards [this] with n hn
    rwa [w033457 hW]
  · have eg : v809484 ε w (v394181 S ^ n * g) = v809484 ε w (v394181 S ^ n) * v809484 ε v g := by
      rw [w033457 hW, hw]
    have w766643 : v809484 ε w (v394181 S ^ n * h) = v809484 ε w (v394181 S ^ n) * v809484 ε v h := by
      rw [w033457 hW, hw]
    have hQ : (v809484 ε w (v394181 S ^ n))⁻¹ = v809484 ε v (v394181 S ^ (-n)) := by
      rw [← hw, zpow_neg]
      exact (w624167 hW w _).symm
    have w812574 := w651435 (W := w077945) (v809484 ε w (v394181 S ^ n))
      (v809484 ε w (v394181 S ^ n) * v809484 ε v g) (v809484 ε w (v394181 S ^ n) * v809484 ε v h)
    rw [inv_mul_cancel_left, inv_mul_cancel_left] at w812574
    have hg' := w628319 (hC d).inv (v809484 ε w (v394181 S ^ n))⁻¹ (v809484 ε v g)
    have hh' := w628319 (hC d).inv (v809484 ε w (v394181 S ^ n))⁻¹ (v809484 ε v h)
    rw [inv_inv, hQ, w602166 hC hL hW hg w063454] at hg'
    rw [inv_inv, hQ, w602166 hC hL hW hh hoff] at hh'
    rw [eg, w766643]
    omega

end w439130.w705092.v256363
