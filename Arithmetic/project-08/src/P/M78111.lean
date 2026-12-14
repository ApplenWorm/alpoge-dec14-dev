module
public import P.M69495
import P.M62974

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical
open w387988.w746454

variable {p : ℕ} [Fact p.Prime]

private def w431070 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma w043358 : w336002 = w431070 160 := rfl

private lemma w614864 (k : ℕ) (hk : 3 ≤ k) : 100 ≤ w431070 k := by
  unfold w431070
  have h1 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 2 ^ 2 ^ 3 ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h1
  calc 100 ≤ 2 ^ 2 ^ 3 := by norm_num
    _ ≤ 2 ^ 2 ^ k := h2

omit [Fact p.Prime] in
private lemma w880113 (h : w336002 ≤ p) : 100 ≤ p := by
  rw [w043358] at h
  have := w614864 160 (by norm_num)
  omega

private lemma w116998 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (φ : F →+* ℂ) (τ : ℍ) (μ : ℂ) (h : w556194 (φ W.c₄) (φ W.c₆) τ μ) :
    φ (w420111 W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 := by
  obtain ⟨hμ, h4, w911673⟩ := h
  have hrel := congrArg φ W.c_relation
  simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
  rw [h4, w911673] at hrel
  have hD := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ
  have w579870 : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  have w088145 : φ W.Δ = μ ^ 12 * ModularForm.discriminant τ := by
    rw [hD]; linear_combination hrel / 1728
  unfold w420111
  rw [map_div₀, map_pow, w088145, h4]
  field_simp

private def w049276 (g : SL(2, ZMod p)) : Prop :=
  (g 1 0).val < (-g 1 0).val ∨ g 1 0 = 0 ∧ (g 0 0).val < (-g 0 0).val

private noncomputable def w982439 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Finset SL(2, ZMod p) :=
  (w808351 J).filter w049276

private lemma w482280 {t : ZMod p} (hp : 3 ≤ p) (ht : t ≠ 0) :
    t.val < (-t).val ↔ ¬ (-t).val < t.val := by
  have : NeZero t := ⟨ht⟩
  have w573381 : (-t).val = p - t.val := ZMod.val_neg_of_ne_zero t
  have hlt : t.val < p := ZMod.val_lt t
  have hpos : 0 < t.val := by
    rcases Nat.eq_zero_or_pos t.val with h | h
    · exact absurd ((ZMod.val_eq_zero t).mp h) ht
    · exact h
  have hodd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h | h
    · omega
    · exact h
  rw [w573381]
  omega

private lemma w656943 (hp : 3 ≤ p) (g : SL(2, ZMod p)) :
    w049276 (-g) ↔ ¬ w049276 g := by
  have hneg : ∀ i j, (-g) i j = -(g i j) := fun i j => by
    simp [SpecialLinearGroup.coe_neg]
  unfold w049276
  rw [hneg, hneg, neg_neg, neg_neg]
  by_cases w754179 : g 1 0 = 0
  · have w783849 : g 0 0 ≠ 0 := by
      intro h0
      have hd := g.2
      rw [Matrix.det_fin_two] at hd
      have : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = 0 := h0
      have h' : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0 := w754179
      rw [this, h'] at hd
      simp at hd
    simp only [w754179, neg_zero, lt_self_iff_false, false_or, true_and]
    have := w482280 hp w783849
    tauto
  · have := w482280 hp w754179
    have hn : -g 1 0 ≠ 0 := neg_ne_zero.mpr w754179
    simp only [w754179, hn, false_and, or_false]
    tauto

private lemma w747392 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ w808351 J) : -g ∈ w808351 J := by
  unfold w808351 at hg ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  rw [SpecialLinearGroup.coe_neg]
  rcases hg with h | h
  · left
    rw [Matrix.neg_mul, Matrix.mul_neg, h]
  · right
    rw [Matrix.neg_mul, Matrix.mul_neg, h]

private lemma w375257 (hp : 3 ≤ p) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (f : (Fin 3 → ZMod p) → ℂ)
    (hf : w849359 ρ (-1) f = f) :
    w242384 ρ J f = 2 • ∑ g ∈ w982439 J, w849359 ρ g f := by
  have hF : ∀ g : SL(2, ZMod p), w849359 ρ (-g) f = w849359 ρ g f := fun g => by
    rw [← mul_neg_one, w155157, hf]
  unfold w242384 w982439
  rw [← Finset.sum_filter_add_sum_filter_not (w808351 J) w049276, two_nsmul]
  congr 1
  refine Finset.sum_nbij' (fun g => -g) (fun g => -g) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter] at hg ⊢
    exact ⟨w747392 hg.1, (w656943 hp g).mpr hg.2⟩
  · intro g hg
    simp only [Finset.mem_filter] at hg ⊢
    refine ⟨w747392 hg.1, ?_⟩
    rw [w656943 hp]
    exact not_not.mpr hg.2
  · intro g _
    simp
  · intro g _
    simp
  · intro g _
    exact (hF g).symm

private lemma w150792 (w171548 : w308295) {n s k : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hp : 20 ≤ p) (hT : w629690 p n s k)
    (hκ : w787283 n κ) (hρ : w106290 ρ) (τ : ℍ) :
    w849359 ρ (-1) (w453003 κ τ) = w453003 κ τ := by
  have hk : Even k := by
    rcases hT with ⟨_, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ <;> decide
  have w428092 : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have he : ModularForm.eta (τ : ℂ) ^ s ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero τ.im_pos)
  funext x
  have h := (w171548 p n s k κ ρ hp hT hκ hρ).1 (-1) τ x
  rw [ModularForm.SL_slash_apply, w428092, ModularGroup.SL_neg_smul, one_smul] at h
  have hden : UpperHalfPlane.denom (SpecialLinearGroup.toGL
      ((SpecialLinearGroup.map (Int.castRingHom ℝ)) (-1 : SL(2, ℤ)))) (τ : ℂ) = -1 := by
    simp [UpperHalfPlane.denom]
  have hz : ((-1 : ℂ)) ^ (-(k : ℤ)) = 1 := Even.neg_one_zpow ((Int.even_coe_nat k).2 hk).neg
  rw [hden, hz, mul_one] at h
  simp only [w349535, w849359] at h ⊢
  have h' : (∑ y, (∏ i, ρ (-1) (x i) (y i)) * w453003 κ τ y) * ModularForm.eta τ ^ s =
      w453003 κ τ x * ModularForm.eta τ ^ s := by
    rw [Finset.sum_mul, h]
    exact Finset.sum_congr rfl fun y _ => by ring
  exact mul_right_cancel₀ he h'

private lemma w186921 (w634210 : w531076) {n s k : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hp : w336002 ≤ p) (hT : w629690 p n s k)
    (hκ : w787283 n κ) (hρ : w106290 ρ) (hc : c ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (haJ : a ᵥ* J = c • a) (w841186 : b ᵥ* J = -c • b) (γ : SL(2, ZMod p))
    (hγ : ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0) (K : Type) [Field K]
    (χ : w012249 p →+* K) (u : (Fin 3 → ZMod p) → w012249 p) (hχ : χ p ≠ 0)
    (hu : ∀ z, (u z : ℂ) = p ^ 6 *
      ∑ g ∈ w982439 J, w849359 ρ (g * γ) (fun y => (w267104 n κ y : ℂ)) z) :
    ∃ z, χ (u z) ≠ 0 := by
  classical
  have w142671 := w880113 hp
  have hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 := hT.1
  have w160491 : n ≤ 19 := by omega
  have w310665 : (48 : ZMod p) ≠ 0 := by
    exact_mod_cast w363178 (p := p) (m := 48) (by omega) (by omega)
  have w859421 : (p : K) ≠ 0 := by simpa using hχ
  obtain ⟨w592256, w557112⟩ := w615021 (by omega) hc ha hb haJ w841186
  have w083891 : γ.1 * (γ⁻¹ : SL(2, ZMod p)).1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have w011857 : (γ⁻¹ : SL(2, ZMod p)).1 * γ.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  set J' : Matrix (Fin 2) (Fin 2) (ZMod p) := (γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1 with hJ'
  have w046262 : J'.trace = 0 := by
    rw [hJ', Matrix.trace_mul_comm, ← Matrix.mul_assoc, w083891, Matrix.one_mul, w592256]
  have hdet' : J'.det = -c ^ 2 := by
    rw [hJ', Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, w557112]
    ring
  have hsplit : w673314 J' :=
    ⟨w046262, by rw [hdet']; exact neg_ne_zero.2 (pow_ne_zero 2 hc), c, by rw [hdet']; ring⟩
  have w015837 : ∀ g ∈ w808351 J,
      (γ⁻¹ * g * γ : SL(2, ZMod p)) ∈ w808351 J' := fun g hg =>
    w030564 γ hg
  set R' : Finset SL(2, ZMod p) := (w982439 J).image fun g => γ⁻¹ * g * γ with hR'
  have w772292 : R' ⊆ w808351 J' := fun g hg => by
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 hg
    exact w015837 g₀ (Finset.mem_filter.1 hg₀).1
  have w155916 : ∀ g ∈ w808351 J', g ∈ R' ∨ -g ∈ R' := by
    intro g hg
    have h0 := w030564 γ⁻¹ hg
    have w303204 : ((γ⁻¹ : SL(2, ZMod p))⁻¹ : SL(2, ZMod p)).1 * J' * (γ⁻¹ : SL(2, ZMod p)).1 = J := by
      rw [inv_inv, hJ']
      rw [show γ.1 * ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) * (γ⁻¹ : SL(2, ZMod p)).1 =
        (γ.1 * (γ⁻¹ : SL(2, ZMod p)).1) * J * (γ.1 * (γ⁻¹ : SL(2, ZMod p)).1) by
          simp only [Matrix.mul_assoc], w083891, Matrix.one_mul, Matrix.mul_one]
    rw [w303204, inv_inv] at h0
    by_cases hf : w049276 (γ * g * γ⁻¹)
    · left
      refine Finset.mem_image.2 ⟨γ * g * γ⁻¹, Finset.mem_filter.2 ⟨h0, hf⟩, ?_⟩
      simp [mul_assoc]
    · right
      have hf' : w049276 (-(γ * g * γ⁻¹)) := (w656943 (by omega) _).2 hf
      refine Finset.mem_image.2 ⟨-(γ * g * γ⁻¹),
        Finset.mem_filter.2 ⟨w747392 h0, hf'⟩, ?_⟩
      simp [mul_assoc]
  have w303524 : ∀ g ∈ R', -g ∉ R' := by
    intro g hg hng
    obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨g₂, hg₂, he₂⟩ := Finset.mem_image.1 hng
    have h12 : g₂ = -g₁ := by
      have h' : γ⁻¹ * g₂ * γ = γ⁻¹ * (-g₁) * γ := by rw [he₂]; simp
      exact mul_left_cancel (mul_right_cancel h')
    rw [h12] at hg₂
    exact ((w656943 (by omega) g₁).1 (Finset.mem_filter.1 hg₂).2)
      (Finset.mem_filter.1 hg₁).2
  set e : (Fin 3 → ZMod p) → ℂ := fun y => ((w267104 n κ y : ℤ) : ℂ) with he
  set V : Finset (Fin 3 → ZMod p) := (w196306 n).image fun w i => (w i : ZMod p) with hV
  have w497870 : ∀ x, e x ∈ w012249 p := fun x => intCast_mem _ _
  have w210246 : ∀ x ∉ V, e x = 0 := fun x hx => by
    simp only [he, w277271 w160491 hκ x, Int.cast_eq_zero]
    exact Finset.sum_eq_zero fun w hw =>
      ite_eq_right_iff.2 fun hwx => absurd (Finset.mem_image.2 ⟨w, hw, hwx⟩) hx
  have w669993 : ∀ x ∈ V, w915798 χ (e x) ≠ 0 := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    have w107972 : w267104 n κ (fun i => (w i : ZMod p)) = κ w := by
      rw [w277271 w160491 hκ, Finset.sum_eq_single w]
      · simp
      · intro w' hw' w713276
        exact ite_eq_right_iff.2 fun hc' => absurd (w445131 (by omega) hw' hw hc') w713276
      · intro hw'
        exact absurd hw hw'
    simp only [he, w107972, w071696]
    rcases w418503 hκ hw with h1 | h1 <;> simp [h1]
  have w599953 : V.card ≤ 36 := Finset.card_image_le.trans (w214643 hn).1
  have w536982 : V.Nonempty := (Finset.card_pos.1 (w214643 hn).2).image _
  set ν : ZMod p := 2 * n with w132548
  have w306409 : ∀ y ∈ V, y ⬝ᵥ y = ν := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
    have h1 := congrArg (Int.cast : ℤ → ZMod p) (w413723.1 hw).2.1
    push_cast at h1
    simp only [dotProduct, Fin.sum_univ_three]
    exact h1
  have hν : ν ≠ 0 := by
    have h1 := w363178 (p := p) (m := 2 * n) (by omega) (by omega)
    push_cast at h1
    exact h1
  let ψ : AddChar (ZMod p) K :=
    { toFun := fun t => w915798 χ (w341795 t)
      map_zero_eq_one' := by simp only [w494699, w552920]
      map_add_eq_mul' := fun a b => by
        simp only [w020658, w539692 χ (w980348 a) (w980348 b)] }
  have w842749 : ∀ t, ψ t = w915798 χ (w341795 t) := fun t => rfl
  have hψ : ψ ≠ 1 := by
    intro h1
    have w264725 : ∀ t : ZMod p, w915798 χ (w341795 t) = 1 := fun t => by
      rw [← w842749, h1, AddChar.one_apply]
    have hsum := congrArg (w915798 χ) (w548617 w310665)
    rw [w037551 χ _ _ fun t _ => w980348 t, w254696] at hsum
    simp only [w264725, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hsum
    exact w859421 hsum
  have w142270 : ∀ t : ZMod p, w915798 χ (w341795 t) ≠ 0 := fun t h0 => by
    have h : w915798 χ (w341795 t * w341795 (-t)) = w915798 χ 1 := by rw [w477948]
    rw [w539692 χ (w980348 t) (w980348 (-t)), h0, zero_mul, w552920] at h
    exact zero_ne_one h
  have hE : ∀ g x y, (p : ℂ) ^ 2 * ρ g x y ∈ w012249 p := hρ.2.1
  have w085086 : ∀ g : SL(2, ZMod p), g 1 0 ≠ 0 → w915798 χ ((p : ℂ) ^ 2 * ρ g 0 0) ≠ 0 :=
    fun g hg h0 => by
    have hc' := w614123 hρ hg
    have hm : ((p : ℂ) ^ 2 * ρ g 0 0) * ((p : ℂ) ^ 2 * starRingEnd ℂ (ρ g 0 0)) =
        ((p ^ 3 : ℕ) : ℂ) := by
      push_cast
      linear_combination (p : ℂ) ^ 3 * hc'
    have w145499 : (p : ℂ) ^ 2 * starRingEnd ℂ (ρ g 0 0) ∈ w012249 p := by
      have := v310393 (hE g 0 0)
      simpa using this
    have h := congrArg (w915798 χ) hm
    rw [w539692 χ (hE g 0 0) w145499, h0, zero_mul, w548130] at h
    push_cast at h
    exact pow_ne_zero 3 w859421 h.symm
  set s' := R'.filter fun g => g 1 0 ≠ 0 with w039754
  set Z := ((R'.filter fun g => g 1 0 = 0) ×ˢ V).image fun q => (q.1 0 0)⁻¹ • q.2 with w508491
  have w512847 : Z.card ≤ 200 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    have h4 := w123817 hγ w772292
    nlinarith
  have w848779 : s'.Nonempty := by
    obtain ⟨g, hg, hg10⟩ := w824293 (by omega) w046262 hγ
    rcases w155916 g hg with w939040 | w939040
    · exact ⟨g, Finset.mem_filter.2 ⟨w939040, hg10⟩⟩
    · refine ⟨-g, Finset.mem_filter.2 ⟨w939040, ?_⟩⟩
      simpa [Matrix.SpecialLinearGroup.coe_neg] using hg10
  have w855195 : ∀ g ∈ s', g 1 0 ≠ 0 ∧ -g ∉ s' := fun g hg => by
    rw [Finset.mem_filter] at hg
    exact ⟨hg.2, fun hng => w303524 g hg.1 (Finset.mem_filter.1 hng).1⟩
  have hA : ∀ g y, (p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * w341795 (g 1 1 * ν / g 1 0) * e y ∈
      w012249 p := fun g y => by
    have h : (p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * w341795 (g 1 1 * ν / g 1 0) * e y =
        (p : ℂ) ^ 6 * ((p : ℂ) ^ 2 * ρ g 0 0) ^ 3 * w341795 (g 1 1 * ν / g 1 0) * e y := by ring
    rw [h]
    exact mul_mem (mul_mem (mul_mem (pow_mem (natCast_mem _ p) 6) (pow_mem (hE g 0 0) 3))
      (w980348 _)) (w497870 y)
  set cc : SL(2, ZMod p) → (Fin 3 → ZMod p) → K :=
    fun g y => w915798 χ ((p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * w341795 (g 1 1 * ν / g 1 0) * e y)
    with w801675
  have hcc : ∀ g ∈ s', ∀ y ∈ V, cc g y ≠ 0 := fun g hg y hy => by
    have hg10 := (Finset.mem_filter.1 hg).2
    have h : (p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * w341795 (g 1 1 * ν / g 1 0) * e y =
        (p : ℂ) ^ 6 * ((p : ℂ) ^ 2 * ρ g 0 0) ^ 3 * w341795 (g 1 1 * ν / g 1 0) * e y := by ring
    simp only [w801675, h]
    rw [w539692 χ (mul_mem (mul_mem (pow_mem (natCast_mem _ p) 6) (pow_mem (hE g 0 0) 3))
      (w980348 _)) (w497870 y), w539692 χ (mul_mem (pow_mem (natCast_mem _ p) 6)
      (pow_mem (hE g 0 0) 3)) (w980348 _), w539692 χ (pow_mem (natCast_mem _ p) 6)
      (pow_mem (hE g 0 0) 3)]
    have w911673 : w915798 χ ((p : ℂ) ^ 6) = (p : K) ^ 6 := by
      have := w548130 χ (p ^ 6)
      push_cast at this
      exact this
    have h3 : w915798 χ (((p : ℂ) ^ 2 * ρ g 0 0) ^ 3) =
        w915798 χ ((p : ℂ) ^ 2 * ρ g 0 0) ^ 3 := by
      rw [pow_succ, pow_succ, pow_one, w539692 χ (mul_mem (hE g 0 0) (hE g 0 0)) (hE g 0 0),
        w539692 χ (hE g 0 0) (hE g 0 0)]
      ring
    rw [w911673, h3]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 w859421)
      (pow_ne_zero 3 (w085086 g hg10))) (w142270 _)) (w669993 y hy)
  obtain ⟨x, w859824, hx⟩ := w634210 p K ψ J' s' V Z ν cc hψ hp hsplit hγ
    ((Finset.filter_subset _ _).trans w772292) w848779 w855195 w536982 w599953 hν w306409 w512847 hcc
  have w570746 : ∀ g (φ : (Fin 3 → ZMod p) → ℂ), (∀ y, φ y ∈ w012249 p) →
      ∀ x, (p : ℂ) ^ 6 * w849359 ρ g φ x ∈ w012249 p := fun g φ hφ x => by
    unfold w849359
    rw [Finset.mul_sum]
    refine sum_mem fun y _ => ?_
    have h : (p : ℂ) ^ 6 * ((∏ i, ρ g (x i) (y i)) * φ y) =
        (∏ i, (p : ℂ) ^ 2 * ρ g (x i) (y i)) * φ y := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [h]
    exact mul_mem (prod_mem fun i _ => hE g _ _) (hφ y)
  set M : (Fin 3 → ZMod p) → ℂ := fun y => ∑ g ∈ R', w849359 ρ g e y with w357003
  have w006910 : w915798 χ ((p : ℂ) ^ 12 * M x) ≠ 0 := by
    have w259214 : M x = ∑ g ∈ s', w849359 ρ g e x := by
      rw [w357003, w039754, Finset.sum_filter_of_ne]
      intro g hg w713276 hg10
      apply w713276
      refine w507047 hρ hg10 e x (w210246 _ fun hmem => w859824 ?_)
      have w779381 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
        have h1 := g.2
        rwa [Matrix.det_fin_two] at h1
      have w783849 : g 0 0 ≠ 0 := by
        intro h0
        rw [h0, hg10] at w779381
        simp at w779381
      refine Finset.mem_image.2 ⟨(g, fun i => g 0 0 * x i),
        Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hg, hg10⟩, hmem⟩, ?_⟩
      funext i
      simp [← mul_assoc, inv_mul_cancel₀ w783849]
    have w220495 : ∀ g ∈ s', (p : ℂ) ^ 12 * w849359 ρ g e x = ∑ y ∈ V,
        ((p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * w341795 (g 1 1 * ν / g 1 0) * e y) *
          w341795 ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := fun g hg => by
      rw [w224412 hρ (Finset.mem_filter.1 hg).2 V ν e w210246 w306409 x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [w259214, Finset.mul_sum, Finset.sum_congr rfl w220495,
      w037551 χ _ _ fun g _ => sum_mem fun y _ => mul_mem (hA g y) (w980348 _)]
    convert hx using 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [w037551 χ _ _ fun y _ => mul_mem (hA g y) (w980348 _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [w539692 χ (hA g y) (w980348 _)]
    rfl
  have w344452 : (p : ℂ) ^ 12 * M x =
      ∑ y, (∏ i, (p : ℂ) ^ 2 * ρ γ⁻¹ (x i) (y i)) * (u y : ℂ) := by
    have hinj : Set.InjOn (fun g : SL(2, ZMod p) => γ⁻¹ * g * γ) (w982439 J) :=
      fun g _ h _ e => by simpa using e
    set G : (Fin 3 → ZMod p) → ℂ :=
      fun y => ∑ g ∈ w982439 J, w849359 ρ (g * γ) e y with hG
    have hM' : M x = w849359 ρ γ⁻¹ G x := by
      rw [hG, w175343, w357003]
      simp only [hR']
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← w155157, mul_assoc]
    have hW : w849359 ρ γ⁻¹ G x = ∑ y, (∏ i, ρ γ⁻¹ (x i) (y i)) * G y := rfl
    rw [hM', hW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hu y, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  by_contra hno
  push Not at hno
  apply w006910
  rw [w344452, w037551 χ _ _ fun y _ => mul_mem (prod_mem fun i _ => hE _ _ _) (u y).2]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [w539692 χ (prod_mem fun i _ => hE _ _ _) (u y).2, w807353 χ (u y).2]
  simp [hno y]

theorem w274657 : w013480 := by
  intro hA w634210 w171548 p n s k _ κ ρ J a b c F _ _ W φ τ μ x y w hp hT hκ hρ _ hc ha hb haJ w841186 w245098
    hx hy hj hwp hwx hwy
  have w715732 := w880113 hp
  have w117673 := hA p n s k κ ρ (w982439 J) J a b c F φ (w420111 W) x y τ w (by omega) hT hκ hρ
    hc ha hb haJ w841186
    (fun γ hγ K _ χ u hχ hu => w186921 w634210 hp hT hκ hρ hc ha hb haJ w841186 γ hγ K χ u hχ hu)
    (w116998 W φ τ μ w245098) hx hy hj hwp hwx hwy
  rw [w375257 (by omega) ρ J _ (w150792 w171548 (by omega) hT hκ hρ τ)]
  intro h
  apply w117673
  funext z
  have := congrFun h z
  simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at this
  simpa using this

end w387988
