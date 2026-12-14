module
public import P.M95476
public import P.M43648

@[expose] public section

open w387988 UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace w461327.w926895
noncomputable section

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def v463352 : Subgroup (w892617 p ≃ₗ[ZMod p] w892617 p) where
  carrier := {κ | ∀ X, (κ X).det = X.det}
  mul_mem' := fun {a b} ha hb X => (ha (b X)).trans (hb X)
  one_mem' := fun _ => rfl
  inv_mem' := fun {a} ha X => by
    have := ha (a.symm X)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm

instance : Fintype (v463352 p) :=
  haveI : Finite (w892617 p ≃ₗ[ZMod p] w892617 p) := Finite.of_injective _ DFunLike.coe_injective
  Fintype.ofFinite _

def v825352 (κ : v463352 p) (U : Sub p) : Sub p := U.map (κ.1 : w892617 p →ₗ[ZMod p] w892617 p)

theorem w658866 (κ : v463352 p) (X : w892617 p) : (κ.1 X).det = X.det := κ.2 X

theorem w653552 (κ : v463352 p) (X Y : w892617 p) : w624301 (κ.1 X) (κ.1 Y) = w624301 X Y := by
  rw [w845403, w845403, ← map_add, w658866, w658866, w658866]

theorem w079738 (κ : v463352 p) (U : Sub p) (X : w892617 p) : κ.1 X ∈ v825352 κ U ↔ X ∈ U := by
  simp [v825352]

theorem w011052 (κ : v463352 p) (U : Sub p) (X : w892617 p) : w280460 (v825352 κ U) (κ.1 X) ↔ w280460 U X := by
  refine ⟨fun h Y hY => ?_, fun h Y hY => ?_⟩
  · rw [← w653552 κ]
    exact h _ ((w079738 κ U Y).2 hY)
  · obtain ⟨Z, rfl⟩ := κ.1.surjective Y
    rw [w653552]
    exact h _ ((w079738 κ U Z).1 hY)

theorem w306276 (κ : v463352 p) (U : Sub p) : finrank (ZMod p) (v825352 κ U) = finrank (ZMod p) U :=
  LinearEquiv.finrank_map_eq _ _

theorem w613999 (κ σ : v463352 p) (U : Sub p) : v825352 (κ * σ) U = v825352 κ (v825352 σ U) := by
  ext X
  obtain ⟨Z, rfl⟩ := (κ * σ).1.surjective X
  rw [w079738]
  change _ ↔ κ.1 (σ.1 Z) ∈ _
  rw [w079738, w079738]

theorem w978802 {R : Type*} [AddCommMonoid R] (σ : v463352 p) (f : Sub p → w892617 p → R) (U : Sub p) (X : w892617 p) :
    ∑ κ : v463352 p, f (v825352 κ (v825352 σ U)) (κ.1 (σ.1 X)) = ∑ κ : v463352 p, f (v825352 κ U) (κ.1 X) := by
  rw [← Equiv.sum_comp (Equiv.mulRight σ) fun κ : v463352 p => f (v825352 κ U) (κ.1 X)]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [← w613999]
  rfl

theorem w332316 (f : w892617 p →ₗ[ZMod p] w892617 p) (hinj : Function.Injective f)
    (hf : ∀ X, (f X).det = X.det) : ∃ σ : v463352 p, (∀ X, σ.1 X = f X) ∧ ∀ U, v825352 σ U = U.map f :=
  ⟨⟨LinearEquiv.ofInjectiveEndo f hinj, hf⟩, fun _ => rfl, fun _ => rfl⟩

theorem w982000 {g h : w892617 p} (hgh : g.det * h.det = 1) :
    ∃ σ : v463352 p, (∀ X, σ.1 X = g * X * h) ∧ ∀ U, v825352 σ U = v481252 g h U := by
  have hg : IsUnit g := (isUnit_iff_isUnit_det g).2 (IsUnit.of_mul_eq_one _ hgh)
  have hh : IsUnit h := (isUnit_iff_isUnit_det h).2 (IsUnit.of_mul_eq_one_right _ hgh)
  refine w332316 (LinearMap.mulLeftRight (ZMod p) (g, h))
    (fun X Y e => hg.mul_left_cancel (hh.mul_right_cancel e)) fun X => ?_
  rw [LinearMap.mulLeftRight_apply, det_mul, det_mul]
  linear_combination X.det * hgh

theorem w397085 : ∃ σ : v463352 p, ∀ X, σ.1 X = X.adjugate := by
  have hinv : Function.Involutive fun X : w892617 p => X.adjugate := by
    intro X
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  obtain ⟨σ, h, -⟩ := w332316 (p := p) ⟨⟨fun X => X.adjugate, fun X Y => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, add_comm]⟩, fun k X => by simp [adjugate_smul]⟩
    hinv.injective fun X => by simp [det_adjugate]
  exact ⟨σ, h⟩

theorem w672182 {a : ℤ → ℂ} {q s : ℂ} (hq : q ≠ 0) {M : ℕ} (B : ℕ)
    (ha : ∀ m : ℤ, m < -(M : ℤ) → a m = 0) :
    HasSum (fun n : ℕ => a ((n : ℤ) - (M + B : ℕ)) * q ^ n) (q ^ (M + B) * s) ↔
      HasSum (fun n : ℕ => a ((n : ℤ) - M) * q ^ n) (q ^ M * s) := by
  have hz : ∑ i ∈ Finset.range B, a ((i : ℤ) - (M + B : ℕ)) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [ha _ (by simp only [Finset.mem_range] at hi; push_cast; omega), zero_mul]
  rw [← hasSum_nat_add_iff' B, hz, sub_zero, ← hasSum_mul_left_iff (pow_ne_zero B hq)
    (f := fun n : ℕ => a ((n : ℤ) - M) * q ^ n)]
  have e : (fun n : ℕ => a (((n + B : ℕ) : ℤ) - (M + B : ℕ)) * q ^ (n + B)) =
      fun n : ℕ => q ^ B * (a ((n : ℤ) - M) * q ^ n) := by
    funext n
    rw [show ((n + B : ℕ) : ℤ) - (M + B : ℕ) = (n : ℤ) - M by push_cast; ring, pow_add]
    ring
  rw [e, show q ^ (M + B) * s = q ^ B * (q ^ M * s) by ring]

theorem w601628 {F : w892617 p → ℍ → ℂ} {A M : ℕ} {c : ℤ → w892617 p → ℂ} (h : w016627 F A c)
    (hM : ∀ (m : ℤ) X, m < -(M : ℤ) → c m X = 0) : w016627 F M c := by
  intro X
  obtain ⟨⟨hd, hs⟩, w800715, hcong⟩ := h X
  refine ⟨⟨hd, fun τ => ?_⟩, fun m => hM m X, hcong⟩
  have hq : Function.Periodic.qParam (p : ℝ) τ ≠ 0 := Complex.exp_ne_zero _
  have h1 := (w672182 (a := fun m => c m X) hq M w800715).2 (hs τ)
  rw [Nat.add_comm] at h1
  exact (w672182 (a := fun m => c m X) hq A fun m => hM m X).1 h1

theorem w181075 {i M : ℕ} {a b : ℕ → ℚ} (h0 : ∀ m, M < m → a m = 0 ∧ b m = 0)
    (h : ∀ U : Sub p, finrank (ZMod p) U = i → ∃ F P, w935269 F ∧ w288755 F P ∧
      ∀ (m : ℕ) X, (m : ZMod p) = X.det →
        P (m, X) = (if X ∈ U then a m else 0) + if w280460 U X then b m else 0) :
    ∃ (d : ℕ) (F : Sub p → w892617 p → ℍ → ℂ) (z : Sub p → ℤ → w892617 p → ℤ), 0 < d ∧
      ∀ U : Sub p, finrank (ZMod p) U = i → w016627 (F U) M (fun m X => z U m X / d) ∧
        (∀ X τ, F U X (ModularGroup.S • τ) = w390277 (fun Y => F U Y τ) X) ∧
        ∀ (m : ℕ) X, (m : ZMod p) = X.det → (z U (-(m : ℤ)) X : ℝ) =
          d * ((if X ∈ U then (a m : ℝ) else 0) + if w280460 U X then (b m : ℝ) else 0) := by
  have : Finite (Sub p) := Finite.of_injective _ SetLike.coe_injective
  have : Fintype (Sub p) := Fintype.ofFinite _
  have h' : ∀ U : Sub p, ∃ (d : ℕ) (F : w892617 p → ℍ → ℂ) (z : ℤ → w892617 p → ℤ), 0 < d ∧
      (finrank (ZMod p) U = i → w016627 F M (fun m X => z m X / d) ∧
        (∀ X τ, F X (ModularGroup.S • τ) = w390277 (fun Y => F Y τ) X) ∧
        ∀ (m : ℕ) X, (m : ZMod p) = X.det → (z (-(m : ℤ)) X : ℝ) =
          d * ((if X ∈ U then (a m : ℝ) else 0) + if w280460 U X then (b m : ℝ) else 0)) := fun U => by
    by_cases hU : finrank (ZMod p) U = i
    swap
    · exact ⟨1, 0, 0, one_pos, fun h => absurd h hU⟩
    obtain ⟨F, P, ⟨⟨-, hS⟩, A, d, c, hd, hc, hq⟩, ⟨A', c', hc', w860387⟩, hP⟩ := h U hU
    obtain rfl := hc.v525716 hc'
    choose z hz using hq
    obtain rfl : c = fun m X => (z m X : ℂ) / d := by funext m X; exact hz m X
    refine ⟨d, F, z, hd, fun _ => ⟨w601628 hc fun m X hm => ?_, hS, fun m X hX => ?_⟩⟩
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n : ℤ) := ⟨(-m).toNat, by omega⟩
      by_cases hX : (n : ZMod p) = X.det
      · have := w860387 n X
        rw [hP n X hX, (h0 n (by omega)).1, (h0 n (by omega)).2] at this
        simpa using this
      · exact (hc X).2.2 _ (by simpa using hX)
    · have h1 := w860387 m X
      have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      rw [hP m X hX, div_eq_iff hd', mul_comm] at h1
      apply Complex.ofReal_injective
      rw [Complex.ofReal_intCast, h1]
      split_ifs <;> simp
  choose d F z hd hF using h'
  refine ⟨∏ U, d U, F, fun U m X => (∏ V ∈ Finset.univ.erase U, d V : ℕ) * z U m X,
    Finset.prod_pos fun U _ => hd U, fun U hU => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF U hU
  have hpos : 0 < ∏ V ∈ Finset.univ.erase U, d V := Finset.prod_pos fun V _ => hd V
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ U)]
  beta_reduce
  generalize ∏ V ∈ Finset.univ.erase U, d V = e at hpos ⊢
  refine ⟨?_, h2, fun m X hX => ?_⟩
  · convert h1 using 3 with m X
    push_cast
    exact mul_div_mul_left _ _ (by exact_mod_cast hpos.ne')
  · push_cast
    rw [h3 m X hX, mul_assoc]

theorem w639436 {i y M d : ℕ} {a b : ℕ → ℚ} (ha : a 0 = 1) (hb : b 0 = y / p ^ (4 - i))
    (hab : ∀ m, 0 < m → m ≤ M → (w354588 y m / 2 ≤ a m ∧ a m ≤ 2 * w354588 y m) ∧
      w821038 p i y m / 2 ≤ b m ∧ b m ≤ 2 * w821038 p i y m)
    {F : Sub p → w892617 p → ℍ → ℂ} {z : Sub p → ℤ → w892617 p → ℤ} (hd : 0 < d)
    (h : ∀ U : Sub p, finrank (ZMod p) U = i → w016627 (F U) M (fun m X => z U m X / d) ∧
      (∀ X τ, F U X (ModularGroup.S • τ) = w390277 (fun Y => F U Y τ) X) ∧
      ∀ (m : ℕ) X, (m : ZMod p) = X.det → (z U (-(m : ℤ)) X : ℝ) =
        d * ((if X ∈ U then (a m : ℝ) else 0) + if w280460 U X then (b m : ℝ) else 0))
    {U : Sub p} (hU : finrank (ZMod p) U = i) :
    w459807 i y (2 * p * d * Fintype.card (v463352 p)) M
      (fun U m X => (2 * p : ℤ) * ∑ κ : v463352 p, z (v825352 κ U) m (κ.1 X))
      (fun U X τ => 2 * p * d * ∑ κ : v463352 p, F (v825352 κ U) (κ.1 X) τ) U := by
  have hκ := fun κ : v463352 p => h (v825352 κ U) ((w306276 κ U).trans hU)
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have w333658 : ∀ n : ℤ, (n : ℂ) / d = 0 → n = 0 := fun n hn => by simpa [hd.ne'] using hn
  have w107972 : ∀ (m : ℕ) X, (m : ZMod p) = X.det →
      (((2 * p : ℤ) * ∑ κ : v463352 p, z (v825352 κ U) (-(m : ℤ)) (κ.1 X) : ℤ) : ℝ) =
        (2 * p * d * Fintype.card (v463352 p) : ℕ) *
          ((if X ∈ U then (a m : ℝ) else 0) + if w280460 U X then (b m : ℝ) else 0) := fun m X hX => by
    push_cast
    rw [Finset.sum_congr rfl fun κ _ => (hκ κ).2.2 m (κ.1 X) (by rwa [w658866])]
    simp only [w079738, w011052, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    ring
  refine ⟨fun X => ⟨?_, fun τ => ?_⟩, fun X τ => ?_, fun m X => dvd_mul_right _ _,
    fun m X hm => ?_, fun m X hm => ?_, fun X hX w966046 => ?_, fun m X hm hmM hX => ?_,
    fun g h hgh m X => ?_, fun U' hU' m X => ?_⟩
  · refine mdifferentiable_const.mul ?_
    have := MDifferentiable.sum (t := Finset.univ) fun κ _ => ((hκ κ).1 (κ.1 X)).1.1
    convert this using 1
    ext τ
    simp
  · have := (hasSum_sum (s := Finset.univ) fun κ _ => ((hκ κ).1 (κ.1 X)).1.2 τ).mul_left (2 * p * d : ℂ)
    convert this using 1
    · funext n
      push_cast
      simp only [← Finset.sum_mul, ← Finset.sum_div]
      field_simp
    · rw [← Finset.mul_sum]
      ring
  · have e : ∀ κ : v463352 p, F (v825352 κ U) (κ.1 X) (ModularGroup.S • τ) =
        ∑ Y, ((p : ℂ) ^ 2)⁻¹ * (ZMod.stdAddChar (w624301 X Y) * F (v825352 κ U) (κ.1 Y) τ) := fun κ => by
      rw [(hκ κ).2.1, w390277, ← Equiv.sum_comp κ.1.toEquiv, Finset.mul_sum]
      simp only [LinearEquiv.coe_toEquiv, w653552]
    simp only [e]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun κ _ => ?_
    ring
  · rw [Finset.sum_eq_zero fun κ _ => w333658 _ (((hκ κ).1 (κ.1 X)).2.1 m hm), mul_zero]
  · rw [Finset.sum_eq_zero fun κ _ => w333658 _ (((hκ κ).1 (κ.1 X)).2.2 m (by rwa [w658866])), mul_zero]
  · have := w107972 0 X (by simp [hX])
    rw [Nat.cast_zero, neg_zero] at this
    rw [this, ha, hb]
    simp [wt]
  · rw [w107972 m X hX]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hab m hm hmM
    generalize (2 * p * d * Fintype.card (v463352 p) : ℕ) = N
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    have e : wt i y U X m = (if X ∈ U then w354588 y m else 0) + if w280460 U X then w821038 p i y m else 0 := rfl
    rw [e, mul_div_assoc, mul_comm (2 : ℝ), mul_assoc]
    constructor <;> refine mul_le_mul_of_nonneg_left ?_ hN <;> split_ifs <;> linarith
  · obtain ⟨σ, h1, h2⟩ := w982000 hgh
    rw [← h1, ← h2, w978802 σ fun V Y => z V m Y]
  · obtain ⟨σ, h1⟩ := w397085 (p := p)
    obtain rfl : U' = v825352 σ U := by
      ext Y
      obtain ⟨Z, rfl⟩ := σ.1.surjective Y
      rw [w079738, h1, hU']
    rw [← h1, w978802 σ fun V Y => z V m Y]

end
end w461327.w926895
