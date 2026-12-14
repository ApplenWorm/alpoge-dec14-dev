module
public import P.M61682

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual.w703637
open Module
open scoped NNReal

variable {F : Type} [Field F]

theorem w178522 (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : x = y) :
    w915798 v x hx = w915798 v y hy := by
  subst h
  rfl

theorem w647733 (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : v (x + y) ≤ 1) :
    w915798 v (x + y) h = w915798 v x hx + w915798 v y hy := by
  rw [w915798, w915798, w915798, ← map_add]
  rfl

theorem w254159 (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : v (x - y) ≤ 1) :
    w915798 v (x - y) h = w915798 v x hx - w915798 v y hy := by
  rw [w915798, w915798, w915798, ← map_sub]
  rfl

theorem w539692 (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : v (x * y) ≤ 1) :
    w915798 v (x * y) h = w915798 v x hx * w915798 v y hy := by
  rw [w915798, w915798, w915798, ← map_mul]
  rfl

theorem w552920 (v : Valuation F ℝ≥0) (h : v 1 ≤ 1) : w915798 v 1 h = 1 :=
  map_one (IsLocalRing.residue v.valuationSubring)

theorem w254696 (v : Valuation F ℝ≥0) (h : v 0 ≤ 1) : w915798 v 0 h = 0 :=
  map_zero (IsLocalRing.residue v.valuationSubring)

theorem w160240 (v : Valuation F ℝ≥0) (y : w507421 v) : ∃ x, ∃ hx : v x ≤ 1, w915798 v x hx = y := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective y
  exact ⟨x, hx, rfl⟩

theorem w134526 (v : Valuation F ℝ≥0) {R : Type} [CommRing R] [Algebra R F] (δ : Derivation R F F)
    (hO : ∀ x, v x ≤ 1 → v (δ x) ≤ 1) (hM : ∀ x, v x < 1 → v (δ x) < 1) :
    ∃ δ' : Derivation ℤ (w507421 v) (w507421 v),
      ∀ x (hx : v x ≤ 1), δ' (w915798 v x hx) = w915798 v (δ x) (hO x hx) := by
  classical
  let lift : w507421 v → F := fun y => (w160240 v y).choose
  have hlift : ∀ y, v (lift y) ≤ 1 := fun y => (w160240 v y).choose_spec.choose
  have hres : ∀ y, w915798 v (lift y) (hlift y) = y := fun y => (w160240 v y).choose_spec.choose_spec
  let f : w507421 v → w507421 v := fun y => w915798 v (δ (lift y)) (hO _ (hlift y))
  have key : ∀ x (hx : v x ≤ 1), f (w915798 v x hx) = w915798 v (δ x) (hO x hx) := by
    intro x hx
    have hd : v (lift (w915798 v x hx) - x) ≤ 1 :=
      (Valuation.map_sub v _ _).trans (max_le (hlift _) hx)
    have h0 : v (lift (w915798 v x hx) - x) < 1 := by
      rw [← w688505 v _ hd, w254159 v (hlift _) hx, hres, sub_self]
    have hδ : v (δ (lift (w915798 v x hx)) - δ x) ≤ 1 :=
      (Valuation.map_sub v _ _).trans (max_le (hO _ (hlift _)) (hO _ hx))
    have h1 : v (δ (lift (w915798 v x hx)) - δ x) < 1 := by
      rw [← map_sub]
      exact hM _ h0
    rw [← sub_eq_zero, ← w254159 v _ _ hδ, w688505]
    exact h1
  have w081924 : ∀ a b, f (a + b) = f a + f b := by
    intro a b
    obtain ⟨x, hx, rfl⟩ := w160240 v a
    obtain ⟨y, hy, rfl⟩ := w160240 v b
    have hxy : v (x + y) ≤ 1 := (Valuation.map_add v _ _).trans (max_le hx hy)
    rw [← w647733 v hx hy hxy, key, key, key, ← w647733 v (hO x hx) (hO y hy)
      ((Valuation.map_add v _ _).trans (max_le (hO x hx) (hO y hy)))]
    exact w178522 v _ _ (map_add δ x y)
  refine ⟨Derivation.mk' (AddMonoidHom.mk' f w081924).toIntLinearMap fun a b => ?_, fun x hx => key x hx⟩
  obtain ⟨x, hx, rfl⟩ := w160240 v a
  obtain ⟨y, hy, rfl⟩ := w160240 v b
  have hxy : v (x * y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx hy
  have h1 : v (x * δ y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx (hO y hy)
  have h2 : v (y * δ x) ≤ 1 := by rw [map_mul]; exact mul_le_one' hy (hO x hx)
  have h3 : v (x * δ y + y * δ x) ≤ 1 := (Valuation.map_add v _ _).trans (max_le h1 h2)
  change f (w915798 v x hx * w915798 v y hy) =
    w915798 v x hx * f (w915798 v y hy) + w915798 v y hy * f (w915798 v x hx)
  rw [← w539692 v hx hy hxy, key, key, key, ← w539692 v hx (hO y hy) h1,
    ← w539692 v hy (hO x hx) h2, ← w647733 v h1 h2 h3]
  refine w178522 v _ _ ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

variable [Algebra w687479 F] {g : ℕ}

theorem w151563 {s : w267866} {v : Valuation F ℝ≥0} (hP : w399005 s v) (δ : Derivation w687479 F F)
    (hO : ∀ x, v x ≤ 1 → v (δ x) ≤ 1) {x : F} (hx : v x < 1) : v (δ x) < 1 := by
  classical
  by_cases hx0 : x = 0
  · simp [hx0]
  obtain ⟨K, π, hS, -, w452736, w237831, w107972⟩ := hP.level {x}
  obtain ⟨n, hn⟩ := w107972 x (hS (by simp)) hx0
  have w133449 : 0 < s.v π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 w452736)
  have hn1 : 1 ≤ n := by
    by_contra h
    have h' : 1 ≤ s.v π ^ n := one_le_zpow_of_nonpos₀ w133449 w237831.le (by omega)
    rw [← hn] at h'
    exact absurd hx (not_lt.2 h')
  have w236690 : v (algebraMap w687479 F π) = s.v π := hP.const π
  have w260178 : algebraMap w687479 F π ≠ 0 := (map_ne_zero _).2 w452736
  have hle : v (x / algebraMap w687479 F π) ≤ 1 := by
    rw [map_div₀, w236690, hn, div_le_one₀ w133449]
    calc s.v π ^ n ≤ s.v π ^ (1 : ℤ) := zpow_le_zpow_right_of_le_one₀ w133449 w237831.le hn1
      _ = s.v π := zpow_one _
  have ex : algebraMap w687479 F π * (x / algebraMap w687479 F π) = x := by field_simp
  have e : δ x = algebraMap w687479 F π * δ (x / algebraMap w687479 F π) := by
    conv_lhs => rw [← ex]
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  rw [e, map_mul, w236690]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (hO _ hle)) w237831

public theorem w228087 : w798147 := by
  intro w768197 F _ _ s v g T hT hP
  classical
  have w883389 := w768197 w687479 F g T
  obtain ⟨D₀, hD⟩ := ((w883389.2.2 hT.basis).2.2)
  have hli : LinearIndependent F fun j => KaehlerDifferential.D w687479 F (T j) := by
    by_contra h
    apply w883389.2.1.1 hT.basis.1
    simp only [v489398, one_smul]
    exact AlternatingMap.map_linearDependent _ _ h
  have huniq : ∀ (f : F) (a : Fin g → F),
      KaehlerDifferential.D w687479 F f = ∑ j, a j • KaehlerDifferential.D w687479 F (T j) → ∀ j, D₀ j f = a j := by
    intro f a h j
    have h0 := Fintype.linearIndependent_iff.1 hli (fun k => D₀ k f - a k)
      (by simp only [sub_smul, Finset.sum_sub_distrib, ← hD, ← h, sub_self])
    exact sub_eq_zero.1 (h0 j)
  have hO : ∀ j x, v x ≤ 1 → v (D₀ j x) ≤ 1 := by
    intro j x hx
    obtain ⟨b, hb, hdx⟩ := hT.span x hx
    rw [huniq x b hdx j]
    exact hb j
  have hdesc := fun j => w134526 v (D₀ j) (hO j) fun x hx => w151563 hP (D₀ j) (hO j) hx
  refine ⟨fun j => (hdesc j).choose, fun i j => ?_, fun f hf a ha w641150 j => ?_⟩
  · rw [(hdesc i).choose_spec]
    have hT' : KaehlerDifferential.D w687479 F (T j) =
        ∑ k, (if k = j then (1 : F) else 0) • KaehlerDifferential.D w687479 F (T k) := by
      simp
    have e := huniq (T j) _ hT' i
    split_ifs with hij
    · subst hij
      rw [w178522 v _ (by simp) (e.trans (if_pos rfl)), w552920]
    · rw [w178522 v _ (by simp) (e.trans (if_neg hij)), w254696]
  · rw [(hdesc j).choose_spec]
    exact w178522 v _ _ (huniq f a w641150 j)

end w439130.w611278.Dual.w703637
