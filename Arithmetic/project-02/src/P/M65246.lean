import P.M94889

namespace w439130.w705092.w494574.w459383
open w439130.w705092.Order w439130.w705092.v256363
open w439130.w705092.Order

local notation "δ" => v394181 Finset.univ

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

private theorem w672049 {e : Γ} (hC : w984691 W e) {a b : Γ} (ha : a ≠ 1) (hb : b ≠ 1)
    (hab : a ≠ b) : w939607 W a b = 1 ∨ w939607 W b a = 1 := by
  rcases hC.unit a b ha hb hab with h | h
  · exact Or.inl h
  · right
    rw [w355808 hC.inv]
    omega

private theorem w480048 {e : Γ} (hC : w984691 W e) {a b c : Γ} (ha : a ≠ 1) (hc : c ≠ 1)
    (hab : w939607 W a b = 1) (hbc : w939607 W b c = 1) : w939607 W a c = 1 := by
  have hcyc := w651435 (W := W) a b c
  have hac : a ≠ c := by
    rintro rfl
    rw [w355808 hC.inv] at hbc
    omega
  have hab' : a ≠ b := by
    rintro rfl
    rw [w097058 hC.inv] at hab
    omega
  have hbc' : b ≠ c := by
    rintro rfl
    rw [w097058 hC.inv] at hbc
    omega
  have hu := hC.unit (a⁻¹ * b) (a⁻¹ * c) (fun h => hab' (inv_mul_eq_one.mp h))
    (fun h => hac (inv_mul_eq_one.mp h)) (fun h => hbc' (mul_left_cancel h))
  have w573381 := hC.unit a c ha hc hac
  omega

end Orientation

section Walks

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V}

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

private theorem w871390 (hW : w014962) (v : V) (g : Order.v895175 (d + 2)) :
    v809484 ε v (v809484 ε v g) = v809484 ε v g :=
  ((hW d V ε v).2.2.2.2 g).2.2.1

private theorem w844073 (g : Order.v895175 (d + 2)) : g ∈ v121055 Finset.univ := by
  unfold v121055
  rw [Finset.coe_univ, Set.image_univ]
  have h : Set.range (gen : Fin (d + 2) → Order.v895175 (d + 2)) =
      Set.range (PresentedGroup.of : Fin (d + 2) → Order.v895175 (d + 2)) := rfl
  rw [h, PresentedGroup.closure_range_of]
  exact Subgroup.mem_top g

private theorem w042990 (hW : w014962) (u : V) (g : Order.v895175 (d + 2)) :
    v380217 ε (v380217 ε u g) g⁻¹ = u := by
  rw [← w784523 hW, mul_inv_cancel, w413248 hW]

private theorem w624167 (hW : w014962) (u : V) (g : Order.v895175 (d + 2)) :
    v809484 ε (v380217 ε u g) g⁻¹ = (v809484 ε u g)⁻¹ := by
  have h := w033457 hW (ε := ε) u g g⁻¹
  rw [mul_inv_cancel, w240869 hW] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem w858358 (hW : w014962) (v : V) (g h : Order.v895175 (d + 2)) :
    v809484 ε v (v809484 ε v g * h) = v809484 ε v (g * h) := by
  rw [w033457 hW, w033457 hW v g, w944533 hW, w871390 hW]

private theorem w753269 (hW : w014962) {v : V} {g : Order.v895175 (d + 2)}
    (hg : v380217 ε v g = v) (h : Order.v895175 (d + 2)) : v809484 ε v (g * h) = v809484 ε v g * v809484 ε v h := by
  rw [w033457 hW, hg]

private theorem w541404 (hW : w014962) {v : V} {x : Order.v895175 (d + 2)}
    (hx : v380217 ε v x = v) (y z : Order.v895175 (d + 2)) :
    v809484 ε v (x * v809484 ε v y * z) = v809484 ε v (x * y * z) := by
  rw [mul_assoc, mul_assoc, w753269 hW hx, w753269 hW hx, w858358 hW]

private theorem w647405 (hW : w014962) {v : V} {x y g : Order.v895175 (d + 2)}
    (h : v809484 ε v (x * g) = v809484 ε v (y * g)) : v809484 ε v x = v809484 ε v y := by
  have h1 : v380217 ε (v380217 ε v x) g = v380217 ε (v380217 ε v y) g := by
    rw [← w784523 hW, ← w784523 hW, ← w944533 hW v (x * g), h, w944533 hW]
  have hd : v380217 ε v x = v380217 ε v y :=
    calc v380217 ε v x = v380217 ε (v380217 ε (v380217 ε v x) g) g⁻¹ := (w042990 hW _ g).symm
      _ = v380217 ε (v380217 ε (v380217 ε v y) g) g⁻¹ := by rw [h1]
      _ = v380217 ε v y := w042990 hW _ g
  rw [w033457 hW, w033457 hW, hd] at h
  exact mul_right_cancel h

private theorem w861127 (hW : w014962) {v : V} {g : Order.v895175 (d + 2)} :
    w932892 ε .univ v (v809484 ε v g) ↔ w932892 ε .univ v g := by
  simp only [w932892, w871390 hW]

private theorem w998006 (hW : w014962) {v : V} {x : Order.v895175 (d + 2)}
    (hx : w932892 ε .univ v x) (m : ℤ) : w932892 ε .univ v (x * δ ^ m) := by
  intro n hn
  apply hx (n - m)
  apply w647405 hW (g := δ ^ m)
  rw [hn, ← zpow_add, sub_add_cancel]

private theorem w848257 (hW : w014962) {v : V} {x : Order.v895175 (d + 2)}
    (hx : w932892 ε .univ v x) {m : ℤ} (hm : v380217 ε v (δ ^ m) = v) : w932892 ε .univ v (δ ^ m * x) := by
  intro n hn
  apply hx (n - m)
  have e : v809484 ε v (δ ^ n) = v809484 ε v (δ ^ m) * v809484 ε v (δ ^ (n - m)) := by
    rw [← w753269 hW hm, ← zpow_add]
    congr 2
    omega
  rw [w753269 hW hm, e] at hn
  exact mul_left_cancel hn

private theorem w515172 (hW : w014962) {g : Order.v895175 (d + 2)}
    (hg : ∀ u : V, v380217 ε u g = u) (m : ℤ) (u : V) : v380217 ε u (g ^ m) = u := by
  have w549444 : v380217 ε u g⁻¹ = u := by
    have h := w042990 hW (ε := ε) u g
    rwa [hg] at h
  induction m with
  | zero => rw [zpow_zero, w413248 hW]
  | succ n ih => rw [zpow_add_one, w784523 hW, ih, hg]
  | pred n ih => rw [zpow_sub_one, w784523 hW, ih, w549444]

private theorem w190786 (hW : w014962) (hR : w447035 ε) (u : V) :
    v380217 ε u (δ ^ Fintype.card V) = u := by
  classical
  let σ : Equiv.Perm V :=
    { toFun := fun w => v380217 ε w δ
      invFun := fun w => v380217 ε w δ⁻¹
      left_inv := fun w => w042990 hW w _
      right_inv := fun w => by simpa using w042990 hW (ε := ε) w δ⁻¹ }
  have w462571 : ∀ (n : ℕ) (w : V), v380217 ε w (δ ^ n) = (σ ^ n) w := by
    intro n
    induction n with
    | zero => intro w; rw [pow_zero, pow_zero, w413248 hW]; rfl
    | succ n ih =>
      intro w
      rw [show (δ : Order.v895175 (d + 2)) ^ (n + 1) = δ * δ ^ n from pow_succ' _ _,
        show σ ^ (n + 1) = σ ^ n * σ from pow_succ _ _, w784523 hW, ih, Equiv.Perm.mul_apply]
      rfl
  have w168412 : MulAction.orbit (Subgroup.zpowers σ) u = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    obtain ⟨n, hn⟩ := hR u w
    exact ⟨⟨σ ^ n, Subgroup.pow_mem _ (Subgroup.mem_zpowers σ) n⟩, by rw [← hn, w462571]; rfl⟩
  have w431522 : Fintype.card (MulAction.orbit (Subgroup.zpowers σ) u) = Fintype.card V :=
    Fintype.card_congr ((Set.equivOfEq w168412).trans (Equiv.Set.univ V))
  have w159613 : Function.minimalPeriod (σ • ·) u = Fintype.card V := by
    rw [MulAction.minimalPeriod_eq_card, w431522]
  have h := (MulAction.pow_smul_eq_iff_minimalPeriod_dvd (a := σ) (b := u)
    (n := Fintype.card V)).mpr (by rw [w159613])
  rw [w462571]
  exact h

private theorem w047775 (w696288 : v887503) {u : V} {h : Order.v895175 (d + 2)}
    (hh : w932892 ε .univ u h) {m : ℤ} (hm : 0 < m) :
    w939607 w077945 (v809484 ε u h) (v809484 ε u (h * δ ^ m)) = 1 := by
  lift m to ℕ using hm.le
  rw [zpow_natCast]
  exact (((w696288 d V ε Finset.univ u).2 h (w844073 h) hh).2.2.1 m (by exact_mod_cast hm)).2

private theorem w068785 (w696288 : v887503) {u : V} {h : Order.v895175 (d + 2)}
    (hh : w932892 ε .univ u h) (g : Order.v895175 (d + 2)) :
    ∀ᶠ n : ℕ in Filter.atTop, w939607 w077945 (v809484 ε u (δ ^ n * g)) (v809484 ε u h) = 1 :=
  ((w696288 d V ε Finset.univ u).2 h (w844073 h) hh).2.2.2.1 g

private theorem w446200 (w696288 : v887503) {u : V} {g h : Order.v895175 (d + 2)}
    (hg : w932892 ε .univ u g) (hh : w932892 ε .univ u h) (n : ℤ) {w : V} (hw : v380217 ε w (δ ^ n) = u) :
    w939607 w077945 (v809484 ε w (δ ^ n * g)) (v809484 ε w (δ ^ n * h)) =
      w939607 w077945 (v809484 ε u g) (v809484 ε u h) :=
  ((w696288 d V ε Finset.univ u).2 h (w844073 h) hh).2.2.2.2 g (w844073 g) hg n w hw

private theorem w052366 (hW : w014962) (w696288 : v887503)
    (hinv : ∀ g : Order.v895175 (d + 2), w077945 g⁻¹ = -w077945 g) {k : ℤ}
    (hk : ∀ u : V, v380217 ε u (δ ^ k) = u) {v : V} {a b : Order.v895175 (d + 2)}
    (ha : v809484 ε v a = a) (hao : w932892 ε .univ v a) (hb : v809484 ε v b = b)
    (hab : ∀ m : ℤ, b ≠ v809484 ε v (a * δ ^ m)) :
    w939607 w077945 (v809484 ε v (a * δ ^ k)) b = w939607 w077945 a b := by
  obtain ⟨w, hw⟩ : ∃ w, v380217 ε v a = w := ⟨_, rfl⟩
  have hk' : v380217 ε w (δ ^ (-k)) = w := by
    have h := w042990 hW (ε := ε) w (δ ^ k)
    rwa [hk, ← zpow_neg] at h
  have hneg : v809484 ε w (δ ^ (-k)) = (v809484 ε w (δ ^ k))⁻¹ := by
    have h := w624167 hW (ε := ε) w (δ ^ k)
    rwa [hk, ← zpow_neg] at h
  have w457028 : v809484 ε w a⁻¹ = a⁻¹ := by rw [← hw, w624167 hW, ha]
  have w959680 : v380217 ε w a⁻¹ = v := by rw [← hw, w042990 hW]
  have hab' : v809484 ε w (a⁻¹ * b) = a⁻¹ * b := by rw [w033457 hW, w457028, w959680, hb]
  have e1 : (v809484 ε v (a * δ ^ k))⁻¹ = v809484 ε w (δ ^ (-k) * a⁻¹) := by
    rw [w753269 hW hk', hneg, w457028, w033457 hW, ha, hw, mul_inv_rev]
  have e2 : (v809484 ε v (a * δ ^ k))⁻¹ * b = v809484 ε w (δ ^ (-k) * (a⁻¹ * b)) := by
    rw [e1, w753269 hW hk', w753269 hW hk', w457028, hab', mul_assoc]
  have w122121 : w932892 ε .univ w a⁻¹ := by
    intro n hn
    rw [w457028] at hn
    have hd : v380217 ε w (δ ^ n) = v := by rw [← w944533 hW w (δ ^ n), ← hn, w959680]
    have h2 := w624167 hW (ε := ε) w (δ ^ n)
    rw [hd, ← zpow_neg, ← hn, inv_inv] at h2
    exact hao (-n) (by rw [ha, h2])
  have w687105 : w932892 ε .univ w (a⁻¹ * b) := by
    intro n hn
    rw [hab'] at hn
    apply hab n
    rw [w033457 hW, ha, hw, ← hn, mul_inv_cancel_left]
  have step := w446200 w696288 w122121 w687105 (-k) hk'
  rw [w457028, hab', w628319 hinv] at step
  have h3 := w628319 hinv (v809484 ε v (a * δ ^ k)) b
  rw [e2, e1, step] at h3
  omega

private theorem w780353 (hW : w014962) (w696288 : v887503) {e : Order.v895175 (d + 2)}
    (hC : w984691 w077945 e) {k : ℤ} (hk : ∀ u : V, v380217 ε u (δ ^ k) = u)
    {v : V} {a b : Order.v895175 (d + 2)} (ha : v809484 ε v a = a) (hao : w932892 ε .univ v a)
    (hb : v809484 ε v b = b) (hbo : w932892 ε .univ v b) (hab : w939607 w077945 a b = 1) :
    w939607 w077945 (v809484 ε v (a * δ ^ k)) (v809484 ε v (b * δ ^ k)) = 1 := by
  by_cases hrel : ∃ m : ℤ, b = v809484 ε v (a * δ ^ m)
  · obtain ⟨m, hm⟩ := hrel
    have hm0 : 0 < m := by
      rcases lt_trichotomy m 0 with h | h | h
      · exfalso
        have hba : a = v809484 ε v (b * δ ^ (-m)) := by
          rw [hm, w858358 hW, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one, ha]
        have h4 := w047775 w696288 hbo (neg_pos.mpr h)
        rw [hb, ← hba, w355808 hC.inv] at h4
        omega
      · subst h
        rw [zpow_zero, mul_one, ha] at hm
        subst hm
        rw [w097058 hC.inv] at hab
        omega
      · exact h
    have h4 := w047775 w696288 (w998006 hW hao k) hm0
    have e : v809484 ε v (a * δ ^ k * δ ^ m) = v809484 ε v (b * δ ^ k) := by
      rw [hm, w858358 hW]
      congr 1
      rw [mul_assoc, mul_assoc, ← zpow_add, ← zpow_add, add_comm k m]
    rwa [e] at h4
  · simp only [not_exists] at hrel
    have h1 : ∀ m : ℤ, v809484 ε v (b * δ ^ k) ≠ v809484 ε v (a * δ ^ m) := by
      intro m hm
      apply hrel (m - k)
      rw [← hb]
      apply w647405 hW (g := δ ^ k)
      rw [hm, mul_assoc, ← zpow_add, sub_add_cancel]
    have h2 : ∀ m : ℤ, a ≠ v809484 ε v (b * δ ^ m) := by
      intro m hm
      apply hrel (-m)
      rw [hm, w858358 hW, mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one, hb]
    rw [w052366 hW w696288 hC.inv hk ha hao (w871390 hW v _) h1,
      w355808 hC.inv, w052366 hW w696288 hC.inv hk hb hbo ha h2,
      w355808 hC.inv, neg_neg, hab]

end Walks

private abbrev w328635 {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin (d + 2) → Sym2 V) (v : V) :
    Type :=
  {t : Order.v895175 (d + 2) // v809484 ε v t = t ∧ w932892 ε .univ v t}

theorem w604865 : w759255 := by
  intro w395860 d V _ _ ε v hR
  have w230038 := w395860.w871658
  have w175921 := w395860.w957958
  have hW := w395860.w631696
  have w418798 := w395860.w940264
  have w696288 := w395860.chain
  classical
  have hC : w984691 (w077945 (d := d + 2)) δ := w175921 d
  obtain ⟨k, w082246⟩ : ∃ k : ℤ, (Fintype.card V : ℤ) = k := ⟨_, rfl⟩
  have hfix : ∀ (m : ℤ) (u : V), v380217 ε u (δ ^ (k * m)) = u := by
    intro m u
    rw [← w082246, zpow_mul, zpow_natCast]
    exact w515172 hW (w190786 hW hR) m u
  have hk : ∀ u : V, v380217 ε u (δ ^ k) = u := fun u => by simpa using hfix 1 u
  have hk' : ∀ u : V, v380217 ε u (δ ^ (-k)) = u := fun u => by simpa using hfix (-1) u
  have w306636 : 0 < k := by
    rw [← w082246]
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨v⟩
  have w713276 : ∀ t : w328635 ε v, t.1 ≠ 1 := fun t h => t.2.2 0 (by rw [h, zpow_zero])
  have w675577 : IsStrictTotalOrder (w328635 ε v) (fun a b => w939607 w077945 a.1 b.1 = 1) :=
    { trichotomous := fun a b hab hba => by
        by_contra hab'
        rcases w672049 hC (w713276 a) (w713276 b) (fun h => hab' (Subtype.ext h)) with h | h
        · exact hab h
        · exact hba h
      irrefl := fun a h => by
        rw [w097058 hC.inv] at h
        omega
      trans := fun a b c hab hbc => w480048 hC (w713276 a) (w713276 c) hab hbc }
  let _ : LinearOrder (w328635 ε v) :=
    linearOrderOfSTO (fun a b : w328635 ε v => w939607 w077945 a.1 b.1 = 1)
  have hlt : ∀ a b : w328635 ε v, a < b ↔ w939607 w077945 a.1 b.1 = 1 := fun _ _ => Iff.rfl
  have w227709 : ∀ t : w328635 ε v, w932892 ε .univ v (δ ^ (-k) * t.1 * δ ^ k) := fun t => by
    rw [mul_assoc]
    exact w848257 hW (w998006 hW t.2.2 k) (hk' v)
  let w733844 : w328635 ε v → w328635 ε v := fun t =>
    ⟨v809484 ε v (δ ^ (-k) * t.1 * δ ^ k), w871390 hW _ _, (w861127 hW).mpr (w227709 t)⟩
  have w892671 : ∀ t, (w733844 t).1 = v809484 ε v (δ ^ (-k) * t.1 * δ ^ k) := fun _ => rfl
  have hsplit : ∀ t : w328635 ε v,
      v809484 ε v (δ ^ (-k) * t.1 * δ ^ k) = v809484 ε v (δ ^ (-k) * v809484 ε v (t.1 * δ ^ k)) := fun t => by
    rw [mul_assoc, w753269 hW (hk' v), w753269 hW (hk' v), w871390 hW]
  have w307618 : StrictMono w733844 := by
    intro a b hab
    rw [hlt] at hab ⊢
    rw [w892671, w892671, hsplit, hsplit, w446200 w696288 ((w861127 hW).mpr (w998006 hW a.2.2 k))
      ((w861127 hW).mpr (w998006 hW b.2.2 k)) (-k) (hk' v), w871390 hW, w871390 hW]
    exact w780353 hW w696288 hC hk a.2.1 a.2.2 b.2.1 b.2.2 hab
  have w354070 : Function.Surjective w733844 := by
    intro t
    have hoff : w932892 ε .univ v (δ ^ k * t.1 * δ ^ (-k)) := by
      rw [mul_assoc]
      exact w848257 hW (w998006 hW t.2.2 (-k)) (hk v)
    refine ⟨⟨v809484 ε v (δ ^ k * t.1 * δ ^ (-k)), w871390 hW _ _, (w861127 hW).mpr hoff⟩,
      Subtype.ext ?_⟩
    show v809484 ε v (δ ^ (-k) * v809484 ε v (δ ^ k * t.1 * δ ^ (-k)) * δ ^ k) = t.1
    rw [w541404 hW (hk' v)]
    have e : (δ : Order.v895175 (d + 2)) ^ (-k) * (δ ^ k * t.1 * δ ^ (-k)) * δ ^ k = t.1 := by group
    rw [e, t.2.1]
  have w453135 : ∀ (n : ℕ) (t : w328635 ε v),
      (w733844^[n] t).1 = v809484 ε v (δ ^ (k * -(n : ℤ)) * t.1 * δ ^ (k * n)) := by
    intro n
    induction n with
    | zero => intro t; simp [t.2.1]
    | succ n ih =>
      intro t
      rw [Function.iterate_succ_apply', w892671, ih, w541404 hW (hk' v)]
      congr 1
      push_cast
      group
  have w473490 : ∀ s t : w328635 ε v, ∃ n : ℕ, t < w733844^[n] s := by
    intro s t
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (w068785 w696288 s.2.2 t.1)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = K + 1 := ⟨_, rfl⟩
    refine ⟨n, ?_⟩
    have hp : v380217 ε v (δ ^ (k * (n : ℤ))) = v := hfix _ v
    have hq : v380217 ε v (δ ^ (k * -(n : ℤ))) = v := hfix _ v
    have w204977 : w932892 ε .univ v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))) := by
      rw [mul_assoc]
      exact w848257 hW (w998006 hW t.2.2 _) hp
    let t₀ : w328635 ε v := ⟨v809484 ε v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))),
      w871390 hW _ _, (w861127 hW).mpr w204977⟩
    let a : w328635 ε v := ⟨v809484 ε v (δ ^ (k * (n : ℤ)) * t.1), w871390 hW _ _,
      (w861127 hW).mpr (w848257 hW t.2.2 hp)⟩
    have hpos : 0 < k * (n : ℤ) := mul_pos w306636 (by omega)
    have h1 : t₀ < a := by
      rw [hlt]
      have h4 := w047775 w696288 ((w861127 hW).mpr w204977) hpos
      rw [w871390 hW, w858358 hW] at h4
      have e : v809484 ε v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ)) * δ ^ (k * (n : ℤ))) =
          v809484 ε v (δ ^ (k * (n : ℤ)) * t.1) := by
        congr 1
        group
      rw [e] at h4
      exact h4
    have h2 : a < s := by
      rw [hlt]
      have hle : K ≤ Fintype.card V * n := by
        have := Fintype.card_pos_iff.mpr ⟨v⟩
        rw [hn]
        nlinarith
      have h4 := hK _ hle
      have e : (δ : Order.v895175 (d + 2)) ^ (k * (n : ℤ)) = δ ^ (Fintype.card V * n) := by
        rw [← w082246, ← Nat.cast_mul, zpow_natCast]
      rw [s.2.1] at h4
      show w939607 w077945 (v809484 ε v (δ ^ (k * (n : ℤ)) * t.1)) s.1 = 1
      rw [e]
      exact h4
    have h3 : w733844^[n] t₀ = t := by
      apply Subtype.ext
      rw [w453135]
      show v809484 ε v (δ ^ (k * -(n : ℤ)) * v809484 ε v (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))) *
        δ ^ (k * (n : ℤ))) = t.1
      rw [w541404 hW hq]
      have e : (δ : Order.v895175 (d + 2)) ^ (k * -(n : ℤ)) *
          (δ ^ (k * (n : ℤ)) * t.1 * δ ^ (k * -(n : ℤ))) * δ ^ (k * (n : ℤ)) = t.1 := by
        group
      rw [e, t.2.1]
    rw [← h3]
    exact (w307618.iterate n) (h1.trans h2)
  let w979232 : w328635 ε v ≃o w328635 ε v := StrictMono.orderIsoOfSurjective w733844 w307618 w354070
  obtain ⟨c, hc, hcz, hcg⟩ := w230038 (w328635 ε v) w979232 w473490
  refine ⟨c, hc, fun s t t' ht => ?_, fun φ hφ s t s' t' hs ht => ?_⟩
  · have e : t' = w979232 t := by
      apply Subtype.ext
      rw [ht]
      show _ = v809484 ε v (δ ^ (-k) * t.1 * δ ^ k)
      rw [← w082246, zpow_neg, zpow_natCast]
    rw [e, hcz]
  · have w005232 := (w418798 d V ε).2.1 φ ε hφ
    have w804107 : ∀ u : w328635 ε v, w932892 ε .univ v (v809484 ε v (φ u.1)) := fun u =>
      (w861127 hW).mpr ((w005232.2.2 v u.1).2.mpr u.2.2)
    let f : w328635 ε v → w328635 ε v := fun u => ⟨v809484 ε v (φ u.1), w871390 hW _ _, w804107 u⟩
    have hf : StrictMono f := by
      intro a b hab
      rw [hlt] at hab ⊢
      show w939607 w077945 (v809484 ε v (φ a.1)) (v809484 ε v (φ b.1)) = 1
      rw [(hφ.2 v a.1).2.2 b.1, a.2.1, b.2.1]
      exact hab
    have w792448 : ∀ m : ℤ, φ (δ ^ m) = δ ^ m := fun m => by rw [map_zpow, hφ.1]
    have hfz : ∀ u, f (w979232 u) = w979232 (f u) := by
      intro u
      apply Subtype.ext
      show v809484 ε v (φ (v809484 ε v (δ ^ (-k) * u.1 * δ ^ k))) =
        v809484 ε v (δ ^ (-k) * v809484 ε v (φ u.1) * δ ^ k)
      rw [w541404 hW (hk' v),
        ((w005232.2.2 v (v809484 ε v (δ ^ (-k) * u.1 * δ ^ k))).1 (δ ^ (-k) * u.1 * δ ^ k)).mpr
          (w871390 hW _ _), map_mul, map_mul, w792448, w792448]
    have w410163 : s' = f s := Subtype.ext hs
    have w368920 : t' = f t := Subtype.ext ht
    rw [w410163, w368920]
    exact hcg f hf hfz s t

end w439130.w705092.w494574.w459383
