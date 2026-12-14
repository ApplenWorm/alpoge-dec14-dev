import P.M40020

namespace w439130.w705092.Order

variable {Γ : Type} [Group Γ] {W : Γ → ℤ} {δ : Γ}

private abbrev w704805 (δ : Γ) : Type := {g : Γ // g ∉ Subgroup.zpowers δ}

private theorem w193527 (hC : w984691 W δ) : W 1 = 0 := by
  have h := hC.inv 1
  rw [inv_one] at h
  omega

private theorem w355808 (hC : w984691 W δ) (g h : Γ) : w939607 W h g = -w939607 W g h := by
  have h1 := hC.inv (g⁻¹ * h)
  rw [mul_inv_rev, inv_inv] at h1
  unfold w939607
  omega

private theorem w097058 (hC : w984691 W δ) (g : Γ) : w939607 W g g = 0 := by
  unfold w939607
  rw [inv_mul_cancel, w193527 hC]
  ring

private theorem w651435 (g h k : Γ) :
    w939607 W g h + w939607 W h k - w939607 W g k = w939607 W (g⁻¹ * h) (g⁻¹ * k) := by
  have e : (g⁻¹ * h)⁻¹ * (g⁻¹ * k) = h⁻¹ * k := by group
  unfold w939607
  rw [e]
  ring

private theorem w995318 {g : Γ} (hg : g ∉ Subgroup.zpowers δ) : g ≠ 1 :=
  fun h => hg (h ▸ one_mem _)

private theorem w855881 {g : Γ} (hg : g ∉ Subgroup.zpowers δ) : g ≠ δ⁻¹ :=
  fun h => hg (h ▸ inv_mem (Subgroup.mem_zpowers δ))

private theorem w318827 (hC : w984691 W δ) (g : Γ) : W (δ⁻¹ * g * δ) = W g := by
  by_cases h1 : g = 1
  · subst h1; simp
  by_cases h2 : g = δ⁻¹
  · subst h2; simp
  have ha := hC.least (g * δ) (fun h => h2 (eq_inv_of_mul_eq_one_left h))
    (fun h => h1 (by simpa using h))
  have hb := hC.least g⁻¹ (inv_ne_one.mpr h1) (fun h => h2 (by rw [← h, inv_inv]))
  have hc := hC.inv (g * δ)
  have hd := hC.inv g
  rw [mul_inv_rev] at hc
  unfold w939607 at ha hb
  rw [← mul_assoc] at ha
  omega

private theorem w327232 (hC : w984691 W δ) (g h : Γ) :
    w939607 W (δ⁻¹ * g * δ) (δ⁻¹ * h * δ) = w939607 W g h := by
  have e : (δ⁻¹ * g * δ)⁻¹ * (δ⁻¹ * h * δ) = δ⁻¹ * (g⁻¹ * h) * δ := by group
  unfold w939607
  rw [e, w318827 hC, w318827 hC, w318827 hC]

private theorem w870011 (hC : w984691 W δ) {g : Γ} (hg : g ∉ Subgroup.zpowers δ) :
    w939607 W g (g * δ) = 1 := by
  have h1 := w995318 hg
  have h2 := w855881 hg
  have hb := hC.least g⁻¹ (inv_ne_one.mpr h1) (fun h => h2 (by rw [← h, inv_inv]))
  have hc := hC.inv (g * δ)
  have hd := hC.inv g
  rw [mul_inv_rev] at hc
  unfold w939607 at hb ⊢
  rw [← mul_assoc, inv_mul_cancel, one_mul]
  omega

private theorem w465939 {g : Γ} (hg : g ∉ Subgroup.zpowers δ) :
    δ⁻¹ * g * δ ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_left (inv_mem (Subgroup.mem_zpowers δ))).mp
    ((mul_mem_cancel_right (Subgroup.mem_zpowers δ)).mp h))

private theorem w907769 {g : Γ} (hg : g ∉ Subgroup.zpowers δ) :
    δ * g * δ⁻¹ ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_left (Subgroup.mem_zpowers δ)).mp
    ((mul_mem_cancel_right (inv_mem (Subgroup.mem_zpowers δ))).mp h))

private theorem w779188 {g : Γ} (hg : g ∉ Subgroup.zpowers δ) (n : ℕ) :
    δ ^ n * g ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_left (Subgroup.pow_mem _ (Subgroup.mem_zpowers δ) n)).mp h)

private theorem w291230 {g : Γ} (hg : g ∉ Subgroup.zpowers δ) (n : ℕ) :
    g * (δ ^ n)⁻¹ ∉ Subgroup.zpowers δ := fun h =>
  hg ((mul_mem_cancel_right
    (inv_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers δ) n))).mp h)

private theorem w249088 (hC : w984691 W δ) :
    IsStrictTotalOrder (w704805 δ) (fun a b => w939607 W a.1 b.1 = 1) where
  trichotomous a b hab hba := by
    by_contra w713276
    rcases hC.unit a.1 b.1 (w995318 a.2) (w995318 b.2)
      (fun h => w713276 (Subtype.ext h)) with h | h
    · exact hab h
    · exact hba (by rw [w355808 hC, h]; rfl)
  irrefl a := by
    simp [w097058 hC]
  trans a b e hab hbe := by
    have hcyc := w651435 (W := W) a.1 b.1 e.1
    have hae : a.1 ≠ e.1 := by
      intro h
      rw [← h, w355808 hC] at hbe
      omega
    have hab' : a.1 ≠ b.1 := by
      intro h
      rw [← h, w097058 hC] at hab
      omega
    have w729057 : b.1 ≠ e.1 := by
      intro h
      rw [← h, w097058 hC] at hbe
      omega
    have hu := hC.unit (a.1⁻¹ * b.1) (a.1⁻¹ * e.1)
      (fun h => hab' (inv_mul_eq_one.mp h)) (fun h => hae (inv_mul_eq_one.mp h))
      (fun h => w729057 (mul_left_cancel h))
    have w573381 := hC.unit a.1 e.1 (w995318 a.2) (w995318 e.2) hae
    omega

theorem w773546 : w260427 := by
  intro w230038 Γ _ W δ hC
  classical
  have := w249088 hC
  let _ : LinearOrder (w704805 δ) := linearOrderOfSTO (fun a b => w939607 W a.1 b.1 = 1)
  have hlt : ∀ a b : w704805 δ, a < b ↔ w939607 W a.1 b.1 = 1 := fun _ _ => Iff.rfl
  let z₀ : w704805 δ → w704805 δ := fun t => ⟨δ⁻¹ * t.1 * δ, w465939 t.2⟩
  have hz₀ : StrictMono z₀ := fun a b h => by
    rw [hlt] at h ⊢
    exact (w327232 hC a.1 b.1).trans h
  have hsurj : Function.Surjective z₀ := fun t =>
    ⟨⟨δ * t.1 * δ⁻¹, w907769 t.2⟩, Subtype.ext (by simp only [z₀]; group)⟩
  let z : w704805 δ ≃o w704805 δ := StrictMono.orderIsoOfSurjective z₀ hz₀ hsurj
  have w892671 : ∀ t, (z t).1 = δ⁻¹ * t.1 * δ := fun _ => rfl
  have w453135 : ∀ (n : ℕ) (t : w704805 δ), ((⇑z)^[n] t).1 = (δ ^ n)⁻¹ * t.1 * δ ^ n := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [Function.iterate_succ_apply', w892671, ih, pow_succ]
      group
  have w127870 : ∀ (x : w704805 δ) (n : ℕ),
      (⟨x.1 * (δ ^ n)⁻¹, w291230 x.2 n⟩ : w704805 δ) ≤ x := by
    intro x n
    induction n with
    | zero => exact le_of_eq (Subtype.ext (by simp))
    | succ n ih =>
      refine le_trans (le_of_lt ?_) ih
      rw [hlt]
      have e : x.1 * (δ ^ n)⁻¹ = x.1 * (δ ^ (n + 1))⁻¹ * δ := by rw [pow_succ]; group
      show w939607 W (x.1 * (δ ^ (n + 1))⁻¹) (x.1 * (δ ^ n)⁻¹) = 1
      rw [e]
      exact w870011 hC (w291230 x.2 (n + 1))
  have w473490 : ∀ s t : w704805 δ, ∃ n : ℕ, t < (⇑z)^[n] s := by
    intro s t
    obtain ⟨n, hn⟩ := hC.w850812 t.1 t.2 s.1 s.2
    refine ⟨n, ?_⟩
    let v : w704805 δ := ⟨δ ^ n * t.1, w779188 t.2 n⟩
    let u : w704805 δ := ⟨v.1 * (δ ^ n)⁻¹, w291230 v.2 n⟩
    have hus : u < s := lt_of_le_of_lt (w127870 v n) ((hlt v s).mpr hn)
    have hu : (⇑z)^[n] u = t := Subtype.ext (by rw [w453135]; simp only [u, v]; group)
    rw [← hu]
    exact z.strictMono.iterate n hus
  obtain ⟨c, hc, hcz, hcg⟩ := w230038 (w704805 δ) z w473490
  refine ⟨c, hc, ?_, ?_⟩
  · intro s t t' ht
    have e : t' = z t := Subtype.ext (by rw [w892671, ht])
    rw [e, hcz]
  · intro φ w792448 w514009 s t s' t' hs ht
    have hmem : ∀ u : w704805 δ, φ u.1 ∉ Subgroup.zpowers δ := by
      intro u h
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
      exact u.2 (Subgroup.mem_zpowers_iff.mpr ⟨k, φ.injective (by rw [map_zpow, w792448, hk])⟩)
    let f : w704805 δ → w704805 δ := fun u => ⟨φ u.1, hmem u⟩
    have hf : StrictMono f := by
      intro a b h
      rw [hlt] at h ⊢
      show w939607 W (φ a.1) (φ b.1) = 1
      unfold w939607 at h ⊢
      rw [← map_inv, ← map_mul, w514009, w514009, w514009]
      exact h
    have hfz : ∀ u, f (z u) = z (f u) := by
      intro u
      apply Subtype.ext
      show φ (δ⁻¹ * u.1 * δ) = δ⁻¹ * φ u.1 * δ
      rw [map_mul, map_mul, map_inv, w792448]
    rw [show s' = f s from Subtype.ext hs, show t' = f t from Subtype.ext ht]
    exact hcg f hf hfz s t

end w439130.w705092.Order
