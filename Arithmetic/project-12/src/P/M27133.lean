import P.M60413

noncomputable section

namespace w439130.w559789

open w439130.w469703 w439130.w057554 Polynomial Equiv
open Classical

namespace w092160

theorem w127348 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    w875373 (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [w875373]

theorem w802239 : w875373 (0 : Γ) = 0 := by simp [w875373]

theorem w291038 : w875373 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, w127348]; simp

theorem w295601 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : w875373 (a * b) = w875373 a + w875373 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, w127348, w127348, w127348, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem w234412 (a : Γ) : w875373 a⁻¹ = -w875373 a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [w802239]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  rw [← WithZero.coe_inv, w127348, w127348]
  simp

theorem w922447 {a b : Γ} (ha : 0 ≤ w875373 a) (hb : 0 ≤ w875373 b) : 0 ≤ w875373 (a * b) := by
  rcases eq_or_ne a 0 with rfl | h1
  · simp [w802239]
  rcases eq_or_ne b 0 with rfl | h2
  · simp [w802239]
  rw [w295601 h1 h2]; omega

theorem w780124 {a b : Γ} (ha : w875373 a ≤ 0) (hb : w875373 b ≤ 0) : w875373 (a * b) ≤ 0 := by
  rcases eq_or_ne a 0 with rfl | h1
  · simp [w802239]
  rcases eq_or_ne b 0 with rfl | h2
  · simp [w802239]
  rw [w295601 h1 h2]; omega

theorem w627039 {a : Γ} (ha : 0 ≤ w875373 a) (n : ℕ) : 0 ≤ w875373 (a ^ n) := by
  induction n with
  | zero => simp [w291038]
  | succ n ih => rw [pow_succ]; exact w922447 ih ha

theorem w800397 {a : Γ} (ha : w875373 a ≤ 0) (n : ℕ) : w875373 (a ^ n) ≤ 0 := by
  induction n with
  | zero => simp [w291038]
  | succ n ih => rw [pow_succ]; exact w780124 ih ha

theorem w892164 {a b : Γ} (ha : 0 ≤ w875373 a) (hb : w875373 b ≤ 0) : 0 ≤ w875373 (a / b) := by
  rw [div_eq_mul_inv]; exact w922447 ha (by rw [w234412]; omega)

theorem w897151 {a b : Γ} (ha : w875373 a ≤ 0) (hb : 0 ≤ w875373 b) : w875373 (a / b) ≤ 0 := by
  rw [div_eq_mul_inv]; exact w780124 ha (by rw [w234412]; omega)

theorem w334567 {a b : Γ} (ha : 0 ≤ w875373 a) (hb : 0 ≤ w875373 b) : 0 ≤ w875373 (max a b) := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem w407611 {a b : Γ} (ha : w875373 a ≤ 0) (hb : w875373 b ≤ 0) : w875373 (max a b) ≤ 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem w477055 {a b : Γ} (ha : 0 ≤ w875373 a) (hb : 0 ≤ w875373 b) : 0 ≤ w875373 (min a b) := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem w173884 {a b : Γ} (ha : w875373 a ≤ 0) (hb : w875373 b ≤ 0) : w875373 (min a b) ≤ 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem w032758 : (⊥ : Γ) = 0 := le_antisymm bot_le zero_le

theorem w304720 {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, 0 ≤ w875373 (f i)) :
    0 ≤ w875373 (s.sup f) :=
  Finset.sup_induction (p := fun a => 0 ≤ w875373 a) (by rw [w032758]; simp [w802239])
    (fun _ ha _ hb => w334567 ha hb) (fun i _ => h i)

theorem w756204 {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, w875373 (f i) ≤ 0) :
    w875373 (s.sup f) ≤ 0 :=
  Finset.sup_induction (p := fun a => w875373 a ≤ 0) (by rw [w032758]; simp [w802239])
    (fun _ ha _ hb => w407611 ha hb) (fun i _ => h i)

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def U (R : Subalgebra K F) (x : F) : Prop := x ∈ R ∧ x⁻¹ ∈ R

variable {R : Subalgebra K F}

theorem w342495 {x y : F} (hx : U R x) (hy : U R y) : U R (x * y) :=
  ⟨mul_mem hx.1 hy.1, by rw [mul_inv]; exact mul_mem hx.2 hy.2⟩

theorem w340419 {x : F} (hx : U R x) : U R x⁻¹ := ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

theorem w247233 {x y : F} (hx : U R x) (hy : U R y) : U R (x / y) := by
  rw [div_eq_mul_inv]; exact w342495 hx (w340419 hy)

theorem w636853 {x : F} (hx : U R x) : U R (-x) :=
  ⟨neg_mem hx.1, by rw [inv_neg]; exact neg_mem hx.2⟩

theorem w375990 {x : F} (hx : U R x) (n : ℕ) : U R (x ^ n) :=
  ⟨pow_mem hx.1 n, by rw [← inv_pow]; exact pow_mem hx.2 n⟩

theorem w773510 : U R (2 : F) :=
  ⟨by have := R.algebraMap_mem (2 : K); rwa [map_ofNat] at this,
    by have := R.algebraMap_mem (2⁻¹ : K); rwa [map_inv₀, map_ofNat] at this⟩

def w996845 (R : Subalgebra K F) (v : Fin 4 → F) : Prop := ∀ i j, U R (v i) ∧ U R (v i + v j)

theorem w938622 {v : Fin 4 → F} (h : w996845 R v) (σ : Equiv.Perm (Fin 4)) : w996845 R (v ∘ σ) :=
  fun i j => h (σ i) (σ j)

theorem w839756 {v : Fin 4 → F} (h : w996845 R v) (i : Fin 3) : w996845 R (w694462 i v) :=
  w938622 h _

theorem w475477 {v : Fin 4 → F} (h : w996845 R v) : w996845 R (w023256 v) := by
  have key : ∀ i, ∃ j, w023256 v i = v j := by
    intro i; fin_cases i
    exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  intro i j
  obtain ⟨a, ha⟩ := key i
  obtain ⟨b, hb⟩ := key j
  rw [ha, hb]; exact h a b

variable {D : Derivation K F F} {δ q : F → F}

theorem w844179 (hD : ∀ g ∈ R, D g ∈ R) {g : F} (hg : U R g) : w439130.w559789.v407895 D g ∈ R := by
  unfold w439130.w559789.v407895; rw [div_eq_mul_inv]; exact mul_mem (hD g hg.1) hg.2

theorem w645524 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) {g h : F} (hg : U R g)
    (hh : U R h) : w439130.w559789.w403562 D δ g h ∈ R := by
  unfold w439130.w559789.w403562 w439130.w469703.symbol
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_mem (mul_mem (sub_mem (mul_mem (hδ g hg.1) (hD h hh.1))
    (mul_mem (hδ h hh.1) (hD g hg.1))) (w342495 hg hh).2) w773510.2

theorem w001952 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    {g h : F} (hg : U R g) (hh : U R h) : w439130.w559789.v489398 D δ q g h ∈ R := by
  unfold w439130.w559789.v489398
  have e1 : q g / g ^ 2 ∈ R := by rw [div_eq_mul_inv]; exact mul_mem (hq g hg.1) (w375990 hg 2).2
  have e2 : q h / h ^ 2 ∈ R := by rw [div_eq_mul_inv]; exact mul_mem (hq h hh.1) (w375990 hh 2).2
  have a := w645524 hD hδ hg hh
  have b := w844179 hD hg
  have c := w844179 hD hh
  exact add_mem (add_mem (add_mem (pow_mem a 2) (mul_mem e1 (pow_mem c 2)))
    (mul_mem e2 (pow_mem b 2))) (mul_mem b c)

variable {w : Valuation F Γ}

theorem w972448 (hw : ∀ g ∈ R, 0 ≤ w875373 (w g)) {x : F} (hx : U R x) : w875373 (w x) = 0 := by
  have h1 := hw x hx.1
  have h2 := hw _ hx.2
  rw [map_inv₀, w234412] at h2; omega

end

end w092160

namespace w092160

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {R : Subalgebra K F}
  {D : Derivation K F F} {δ q : F → F} {w : Valuation F Γ} {v : Fin 4 → F}

theorem w919318 {x y : F} (hx : x ∈ R) (hy : U R y) : x / y ∈ R := by
  rw [div_eq_mul_inv]; exact mul_mem hx hy.2

theorem w898658 (hw : ∀ g ∈ R, 0 ≤ w875373 (w g)) (w573381 : w996845 R v) : w875373 (n746359 w v) = 0 := by
  unfold w439130.w469703.n746359
  have h1 := w304720 Finset.univ (fun i => w (v i)) fun i => (w972448 hw (w573381 i i).1).ge
  have h2 := w756204 Finset.univ (fun i => w (v i)) fun i => (w972448 hw (w573381 i i).1).le
  omega

theorem w209115 (hw : ∀ g ∈ R, 0 ≤ w875373 (w g)) (w573381 : w996845 R v) : w875373 (v081207 w v) = 0 := by
  unfold w439130.w469703.v081207
  have a : ∀ i, w875373 (w (v i)) = 0 := fun i => w972448 hw (w573381 i i).1
  have n := w898658 hw w573381
  have h1 := w892164 (w477055 (w334567 (a 0).ge (a 1).ge) (w334567 (a 2).ge (a 3).ge)) n.le
  have h2 := w897151 (w173884 (w407611 (a 0).le (a 1).le) (w407611 (a 2).le (a 3).le)) n.ge
  omega

theorem w985541 (hD : ∀ g ∈ R, D g ∈ R) (hw : ∀ g ∈ R, 0 ≤ w875373 (w g)) (w573381 : w996845 R v) (i j : Fin 4) :
    0 ≤ w875373 (w439130.w559789.pp D w v i j) := by
  unfold w439130.w559789.pp
  exact w892164 (hw _ (mul_mem (mul_mem (w573381 i i).1.1 (w573381 j j).1.1)
    (pow_mem (w844179 hD (w247233 (w573381 i i).1 (w573381 j j).1)) 7))) (w800397 (w898658 hw w573381).le 2)

theorem w174361 (hD : ∀ g ∈ R, D g ∈ R) (hw : ∀ g ∈ R, 0 ≤ w875373 (w g)) (w573381 : w996845 R v) :
    0 ≤ w875373 (w439130.w559789.f670928 D w v) := by
  unfold w439130.w559789.f670928
  exact w304720 _ _ fun c => w985541 hD hw w573381 c.1 c.2

theorem w520858 (hD : ∀ g ∈ R, D g ∈ R) (hw : ∀ g ∈ R, 0 ≤ w875373 (w g)) (w573381 : w996845 R v) :
    0 ≤ w875373 (w439130.w559789.o153732 D w v) := by
  unfold w439130.w559789.o153732
  exact w334567 (w985541 hD hw w573381 0 1) (w985541 hD hw w573381 2 3)

theorem w380816 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ w875373 (w g))
    (w573381 : w996845 R v) : 0 ≤ w875373 (w439130.w559789.w648164 D w δ v) := by
  unfold w439130.w559789.w648164
  exact w892164 (hw _ (mul_mem (prod_mem fun i _ => (w573381 i i).1.1)
    (pow_mem (w645524 hD hδ (w247233 (w573381 1 1).1 (w573381 3 3).1) (w247233 (w573381 2 2).1 (w573381 3 3).1)) 7)))
    (w800397 (w898658 hw w573381).le 4)

theorem w826639 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (w573381 : w996845 R v) :
    w439130.w559789.w793085 D δ v ∈ R := by
  unfold w439130.w559789.w793085
  exact w919318 (mul_mem (w573381 0 1).2.1
    (w645524 hD hδ (w247233 (w573381 1 1).1 (w573381 3 3).1) (w247233 (w573381 0 1).2 (w573381 3 3).1)))
    (w342495 (w573381 1 1).1 (w573381 3 3).1)

theorem w076376 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ w875373 (w g))
    (w573381 : w996845 R v) : 0 ≤ w875373 (w439130.w559789.w541482 D w δ v) := by
  unfold w439130.w559789.w541482
  split_ifs
  · exact w922447 (hw _ (mul_mem (prod_mem fun i _ => (w573381 i i).1.1)
      (pow_mem (w826639 hD hδ w573381) 7))) (w627039 (w898658 hw w573381).ge 3)
  · exact w380816 hD hδ hw w573381
  · exact w380816 hD hδ hw (w475477 w573381)

theorem w843577 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ w875373 (w g))
    (w573381 : w996845 R v) : 0 ≤ w875373 (w439130.w559789.w450672 D w δ v) := by
  unfold w439130.w559789.w450672
  have e := w174361 hD hw w573381
  have n := w520858 hD hw w573381
  have s := w209115 hw w573381
  have j := w076376 hD hδ hw w573381
  have a : w875373 (w (v 0 + v 1)) = 0 := w972448 hw (w573381 0 1).2
  have m := w898658 hw w573381
  exact w334567 (w334567 (w627039 (w922447 e n) 7)
    (w627039 (w892164 (w922447 (w627039 (w892164 a.ge m.le) 7) (w627039 e 2)) (w800397 s.le 5)) 7))
    (w334567 (w922447 (w627039 (w922447 s.ge e) 6) (w627039 j 8)) (w627039 j 14))

theorem w655031 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ w875373 (w g))
    (w573381 : w996845 R v) : 0 ≤ w875373 (w439130.w559789.w492462 D w δ v) := by
  unfold w439130.w559789.w492462
  split_ifs
  · exact w843577 hD hδ hw (w839756 w573381 _)
  · exact w627039 (w334567 (w174361 hD hw w573381) (w304720 _ _ fun _ => w380816 hD hδ hw (w938622 w573381 _))) 14

theorem w705612 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (w573381 : w996845 R v) : w439130.w559789.v674267 D δ q v ∈ R := by
  unfold w439130.w559789.v674267
  exact w001952 hD hδ hq (w247233 (w636853 (w573381 1 1).1) (w573381 3 3).1)
    (w247233 (w636853 (w573381 2 2).1) (w573381 3 3).1)

theorem w441541 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (w573381 : w996845 R v) (hs : v 0 + v 1 + v 2 + v 3 = 0) (h3 : v 3 ≠ 0) :
    w439130.w559789.w057948 D δ q v ∈ R := by
  have hb : U R ((v 0 + v 1) / v 3) := w247233 (w573381 0 1).2 (w573381 3 3).1
  have hU : U R (-v 1 / v 3) := w247233 (w636853 (w573381 1 1).1) (w573381 3 3).1
  have e : 1 + (v 0 + v 1) / v 3 = -(v 2 / v 3) := by
    field_simp
    linear_combination hs
  have h1 : U R ((1 + (v 0 + v 1) / v 3) ^ 2) := by
    rw [e]; exact w375990 (w636853 (w247233 (w573381 2 2).1 (w573381 3 3).1)) 2
  dsimp only [w439130.w559789.w057948]
  exact w919318 (add_mem (mul_mem (pow_mem hb.1 2) (w001952 hD hδ hq hU hb))
    (mul_mem (mul_mem hb.1 (w844179 hD hU)) (sub_mem (w844179 hD hb) (w844179 hD hU)))) h1

theorem w074196 (hD : ∀ g ∈ R, D g ∈ R) (w573381 : w996845 R v) : w439130.w559789.w868153 D v ∈ R := by
  unfold w439130.w559789.w868153
  exact add_mem (w844179 hD (w247233 (w573381 0 0).1 (w573381 1 1).1)) (w844179 hD (w247233 (w573381 2 2).1 (w573381 3 3).1))

theorem w400871 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (w573381 : w996845 R v) (hs : v 0 + v 1 + v 2 + v 3 = 0) (h3 : v 3 ≠ 0) {E : F}
    (hE : w439130.w559789.w293445 D w δ q v E) : E ∈ R := by
  rcases hE with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩
  · exact w919318 (w441541 hD hδ hq w573381 hs h3) (w573381 0 0).1
  · exact w919318 (w705612 hD hδ hq w573381) (w573381 0 0).1
  · exact add_mem (w919318 (mul_mem (w573381 0 0).1.1 (w705612 hD hδ hq (w938622 w573381 _)))
      (w375990 (w573381 2 2).1 2))
      (w919318 (mul_mem (w844179 hD (w247233 (w573381 1 1).1 (w573381 3 3).1)) (w074196 hD w573381)) (w573381 2 2).1)

theorem w087916 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (hw : ∀ g ∈ R, 0 ≤ w875373 (w g)) {u : Fin 4 → F} (hu : w996845 R u) (hs : ∑ i, u i = 0)
    (w713276 : ∀ i, u i ≠ 0) (k : Fin 4) : 0 ≤ w875373 (w439130.w559789.w733006 D w δ q u k) := by
  unfold w439130.w559789.w733006
  split_ifs with h
  · obtain ⟨_, hc⟩ := h.choose_spec
    have w573381 := w938622 hu h.choose.1
    have hs' : (u ∘ h.choose.1) 0 + (u ∘ h.choose.1) 1 + (u ∘ h.choose.1) 2
        + (u ∘ h.choose.1) 3 = 0 := by
      rw [← Fin.sum_univ_four, ← hs]; exact Equiv.sum_comp h.choose.1 u
    have hE := w400871 hD hδ hq w573381 hs' (w713276 _) hc
    unfold w439130.w559789.v885041
    exact w627039 (hw _ (w919318 (mul_mem (pow_mem (prod_mem fun i _ => (w573381 i i).1.1) 2)
      (pow_mem hE 7)) (w573381 0 0).1)) 7
  · simp [w802239]

end

end w092160

theorem w092160 : w825791 := by
  intro K F _ _ _ _ _ D u w050337 S q0 q _ _ _ d B hB
  have hu : ∀ R : Subalgebra K F, (∀ g ∈ B, g ∈ R ∧ g⁻¹ ∈ R) → w092160.w996845 R u :=
    fun R hR i j => ⟨hR _ (hB (Or.inl ⟨i, rfl⟩)), hR _ (hB (Or.inr ⟨i, j, rfl⟩))⟩
  refine ⟨fun hF => ?_, fun hF k => ?_⟩
  · obtain ⟨R, w544230, hR⟩ := hF
    exact w092160.w655031 (fun g hg => (hR g hg).1) (fun g hg => (hR g hg).2.1)
      (fun g hg => (hR g hg).2.2) (hu R w544230)
  · obtain ⟨R, w544230, hR⟩ := hF
    exact w092160.w087916 (fun g hg => (hR g hg).1) (fun g hg => (hR g hg).2.1)
      (fun g hg => (hR g hg).2.2.1) (fun g hg => (hR g hg).2.2.2) (hu R w544230) w050337.eq w050337.ne k

end w439130.w559789
