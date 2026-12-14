import P.M74948
import P.M00333

set_option autoImplicit false
noncomputable section
namespace w228282.w205746
open Matrix Complex NumberField w810138 w810138.w645496
open w228282.w642562 (w902915 w886607 w958879 w022064 ht w703009 v019152)
open w230523 (w707904 w277309)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem w117918 (h0 : v019152) {κ : Type} [Fintype κ] {k : w642562.w870640} [NumberField k] {x : κ → ℂ} (ne : x ≠ 0) {y : κ × κ → k}
    (hy : ∀ i, (y i : ℂ) = w022064 x i) : 0 ≤ ht y ∧ w958879 (w022064 x) ≤ 2 * Fintype.card (κ × κ) * ht y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  refine ⟨(Real.sInf_nonneg fun t h => ((h0.1 _ x).1 t h).2).trans ((h0.1 _ x).2.2.2 k y ne hy).1,
    ((h0.1 _ (w022064 x)).2.2.2 k (fun p => y p.1 / y p.2) (Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩) fun p => by
      rw [IntermediateField.coe_div, hy, hy]; rfl).1.trans ?_⟩
  rw [ht, ht, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((Finset.sum_le_sum (g := fun p => Height.logHeight₁ (y p.1) + Height.logHeight₁ (y p.2))
    fun p _ => ?_).trans_eq ?_) (Nat.cast_nonneg _)
  · rw [div_eq_mul_inv, ← Height.logHeight₁_inv (y p.2)]
    exact Height.logHeight₁_mul_le _ _
  · rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    ring

theorem w997471 (h0 : v019152) (h1 : v998734) {M : ℕ} {𝒯} (w841755 : w521616 g r M 𝒯) : ∃ a : ℕ, ∀ (T : w300491 (g + r)) (k : w642562.w870640) [NumberField k]
    y (γ : w467740 (g + r)) (X : ℕ), w703009 M T k y → w419489 γ → v089970 γ.1 T ∈ w982834 g r → Module.finrank ℚ k + ht y ≤ X →
      0 ≤ ht y ∧ ∃ k', w322564 M (v089970 γ.1 T) k' (a * X : ℕ) := by
  obtain ⟨e, e0, w097175⟩ := w841755.mono
  refine ⟨e + 2 * Fintype.card (w247873 g r M × w247873 g r M), fun T k _ y γ X ⟨hT, w973183, hy⟩ hγ hT' hX => ?_⟩
  obtain ⟨π, ζ, w617143, -, w097175⟩ := w097175 γ hγ
  obtain ⟨s, -, w097175⟩ := w097175 T hT
  replace w097175 : ∀ i, ∃ j, co M (v089970 γ.1 T) i = s * ζ j * co M T j := fun i =>
    ⟨(i.1, (π i.1).symm i.2), by rw [← w097175, Equiv.apply_symm_apply]⟩
  choose ρ w097175 using w097175
  obtain ⟨c, hc⟩ := (w841755.off _ hT').2 none
  have n1 := mul_ne_zero_iff.1 (w097175 _ ▸ hc)
  have ne : co M T ≠ 0 := Function.ne_iff.2 ⟨_, n1.2⟩
  have q : ∀ i j, co M (v089970 γ.1 T) i / co M (v089970 γ.1 T) j = ζ (ρ i) / ζ (ρ j) * w022064 (co M T) (ρ i, ρ j) := fun i j => by
    rw [w097175, w097175, mul_assoc, mul_assoc, mul_div_mul_left _ _ (left_ne_zero_of_mul n1.1), mul_div_mul_comm, w022064]
  obtain ⟨k', _, le, hz, d⟩ := w231087 k e0
  have : NeZero e := ⟨e0.ne'⟩
  have w476996 : ∀ j, ζ j ∈ k' := fun j => by
    obtain ⟨i, -, h⟩ := (w922891 e0).eq_pow_of_pow_eq_one (w617143 j)
    exact h ▸ pow_mem hz i
  have rk : w816339 k (co M T) := fun i j => (show _ = co M T i / co M T j from hy (i, j)) ▸ (y (i, j)).2
  obtain ⟨w253539, b⟩ := w117918 h0 ne hy
  have w583709 := ((h1.1 _ _ (w022064 (co M (v089970 γ.1 T))) _ 0 (w510856 fun p => ⟨_, e, _, e0.ne', by
    rw [div_pow, w617143, w617143, div_one], q p.1 p.2⟩)).2 (w382528 h0 rk ne) (Function.ne_iff.2 ⟨((none, c), (none, c)),
      div_ne_zero hc hc⟩)).2
  replace d : (Module.finrank ℚ k' : ℝ) ≤ e * Module.finrank ℚ k := by exact_mod_cast d
  refine ⟨w253539, k', hT', inferInstance, le w973183, fun i j => q i j ▸ mul_mem (div_mem (w476996 _) (w476996 _)) (le (rk _ _)), ?_⟩
  push_cast at w583709 ⊢
  have p1 := Nat.cast_nonneg (α := ℝ) e
  have p2 := Nat.cast_nonneg (α := ℝ) (Fintype.card (w247873 g r M × w247873 g r M))
  have w042049 := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)
  clear * - p1 p2 w042049 b w583709 d w253539 hX
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hX p1, mul_le_mul_of_nonneg_left hX p2, mul_nonneg p1 w253539,
    mul_nonneg p2 w253539, mul_nonneg p1 w042049, mul_nonneg p2 w042049]

theorem w219862 {p q : w228282.w772616 g r ℝ} {a b : ℝ} (hp : ∀ i j, |p i j| ≤ a) (hq : ∀ i j, |q i j| ≤ b) (i j : Fin r) :
    |(pᵀ * J (Fin g) ℝ * q) i j| ≤ Fintype.card (w613553 g) ^ 2 * (a * b) :=
  (w047976 (f := (pᵀ * J (Fin g) ℝ) i) (fun l => w047976 (f := pᵀ i) (g := fun m => J (Fin g) ℝ m l) (b := 1)
    (fun m => hp m i) fun m => by
      rcases l with l | l <;> rcases m with m | m <;> simp [J, one_apply] <;> split_ifs <;> simp)
    fun l => hq l j).trans_eq (by ring)

theorem w309039 {c : ℝ} {T : w300491 (g + r)} (h : w869835 c T) {q p : ℕ} (q0 : 0 < q) {v : w228282.w772616 g r ℤ} (w573381 : ∀ i j, |v i j| ≤ p)
    (i j : Fin r) : |(v873229 T (w733864 q v) i j).re| ≤ (1 + Fintype.card (w613553 g) ^ 2 * p : ℕ) := by
  have b : ∀ i j, |w343542 (w733864 q v) i j| ≤ p := fun i j => by
    rw [show w343542 (w733864 q v) i j = (q : ℝ)⁻¹ * v i j by simp [w343542, w733864], abs_mul, abs_inv, Nat.abs_cast]
    exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (by exact_mod_cast q0))).trans
      (by exact_mod_cast w573381 i j)
  have a1 := abs_le.1 (w219862 b h.2.2.1 i j)
  have a2 := abs_le.1 (w219862 h.2.2.1 b i j)
  have a3 := abs_le.1 (h.2.2.2 i j)
  rw [show (v873229 T (w733864 q v) i j).re = (w833695 T i j).re + 2⁻¹ * (((w340883 T)ᵀ * J (Fin g) ℝ * w343542 (w733864 q v)) i j -
    ((w343542 (w733864 q v))ᵀ * J (Fin g) ℝ * w340883 T) i j) from rfl, abs_le]
  push_cast
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

theorem w310524 {U : Submodule ℚ (v460876 g ℚ)} {X : ℝ} {Y : ℕ} (h : w230523.v721114 (U : Set (v460876 g ℚ)) X) (le : X ≤ Y) : w591806 U Y :=
  fun _ hx => Submodule.span_mono (fun _ h => And.intro h.1 (h.2.imp fun _ h =>
    And.intro (fun i j => by exact_mod_cast (h.2 i j).trans le) h.1.symm)) (h hx)

theorem w542243 (x : Ext) {γ : w467740 (g + r)} (hγ : w419489 γ) {T : w300491 (g + r)} (hT : T ∈ w982834 g r) {N : ℕ}
    (h : w591806 (w902915 ⊥ (v089970 γ.1 T)).toSubmodule N) : w117227 (w902915 ⊥ T) N := by
  obtain ⟨f, -, -, ⟨-, w066881, -, -, w743280, w399601, -⟩, -⟩ := x
  have w837989 := ((w066881 g r).2.2.1 γ hγ).1
  have u := SymplecticGroup.symplectic_det w837989.1
  have c := w278286 w743280 w399601 w837989 ((w399601 g r _ w837989).2.2.1 ⊥ T hT)
  rw [← (f.hL2 _).1] at c
  refine ((w399601 g r _ (w399601 g r _ w837989).1).2.2.2 (w902915 ⊥ (v089970 γ.1 T)) _ fun A => ?_).1 γ⁻¹ (inv_eq_left_inv (by
    rw [← w645496.T.w231131, ← Submonoid.coe_mul, inv_mul_cancel]; exact w645496.T.w545080)) N ⟨1, fun j => one_mulVec _,
      h.trans (Submodule.span_mono fun A h => And.intro h.1 (h.2.imp fun B h => And.intro h.1 ?_))⟩
  · refine Iff.trans ?_ (c _).symm
    simp only [nonsing_inv_nonsing_inv _ u, mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv _ u, mul_one]
    rfl
  · rw [inv_one, show v886128 (1 : w467740 (g + r)).1 = 1 from w645496.T.w545080, one_mul, mul_one]
    exact h.2

theorem w611457 : w746711 := by
  intro x h0 h1 w274081 beta c2 w022702 w060591 w285836 w916375 g
  have f := x.fr
  obtain ⟨m1, w066881, w894543, -, w743280, w399601, -⟩ := x.w222759
  obtain ⟨c, c0, red⟩ := f.w440415 g
  refine w188696 (w258983 (w258983 (w916375 g c c0) (beta g)) (x.b.2.2.2.1 g)) ?_
  rintro M - ⟨⟨w916375, beta⟩, c', 𝒯, w113447⟩ r
  obtain ⟨a, pr⟩ := w997471 h0 h1 (x.b.2.2.2.2.1 g r M c' 𝒯 w113447)
  obtain ⟨e₁, w916375⟩ := w916375 r
  obtain ⟨e₂, c2⟩ := c2 g r
  obtain ⟨e₃, beta⟩ := beta r
  obtain ⟨e₄, w274081⟩ := w274081 (r * r)
  obtain ⟨e₅, w285836⟩ := w285836 g r
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (a * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ, Y = fun x => (p x + 2) ^ e₂ + p x := ⟨_, rfl⟩
  obtain ⟨Z, w512847⟩ : ∃ Z : ℕ → ℕ, Z = fun x => a * x * (a * x * (Y x + 2) ^ e₃) ^ Fintype.card (Fin (r * r)) +
    (Y x + 2) ^ e₃ * (a * x + 1) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ, W = fun x => (Z x + 2) ^ e₄ + (Y x + 2) ^ e₃ + p x + (1 + Fintype.card (w613553 g) ^ 2 * p x) :=
    ⟨_, rfl⟩
  obtain ⟨e, he⟩ := v505362.v029958 (f := fun x => ((W x + 2) ^ e₂ + p x + 2) ^ e₅) (by subst hW w512847 hY hp; fun_prop)
  refine ⟨e, fun T k _ y hy => ?_⟩
  obtain ⟨γ, hγ, hr⟩ := (w894543 g r).2.2.2.2.2.2 c red T hy.1
  obtain ⟨w253539, k', hk⟩ := pr T k y γ _ hy hγ hr.1 (Nat.le_ceil _)
  refine ⟨_, w542243 x hγ hy.1 ?_, he _ (by positivity)⟩
  clear he pr w253539 w113447 red hγ
  generalize ⌈Module.finrank ℚ k + ht y⌉₊ = X at hk ⊢
  generalize v089970 γ.1 T = T' at hr hk ⊢
  clear hy y T γ
  replace hp := congrFun hp X
  replace hY := congrFun hY X
  replace w512847 := congrFun w512847 X
  replace hW := congrFun hW X
  beta_reduce at hp hY w512847 hW
  generalize p X = p at *
  generalize Y X = Y at *
  generalize Z X = Z at *
  generalize W X = W at *
  generalize a * X = X at *
  obtain ⟨𝔩, q, v₀, U, hl, s1', s2, q0, w747348, w583709, w462446, mU⟩ := w916375 T' k' X hr hk
  clear w916375
  rw [← hp] at w747348 w462446
  replace w583709 : ∀ i j, |v₀ i j| ≤ p := fun i j => (w583709 i j).trans_eq (by exact_mod_cast hp.symm)
  have w119351 : ((X : ℝ) + 2) ^ e₁ ≤ ((W + 2) ^ e₂ + p : ℕ) := by exact_mod_cast hp.ge.trans (Nat.le_add_left p _)
  obtain ⟨χ, hχ, c2⟩ := c2 U p w462446
  obtain ⟨n, n0, w791763, beta⟩ := beta T' k' X Y q v₀ U hk q0 (by omega) (w799569 w462446 (by omega))
    (w141811 f.w229907 hr.2.1.1 mU.1) mU.2.1
  replace beta := fun l => beta (χ l) (hχ l).1 fun i j => ((hχ l).2 i j).trans (by
    exact_mod_cast (hY ▸ Nat.le_add_right _ p : (p + 2) ^ e₂ ≤ Y))
  have := hk.2.1
  have dX : Module.finrank ℚ k' ≤ X := Nat.cast_le.1 hk.2.2.2.2.1
  obtain ⟨K, _, -, w635076, hK⟩ := w117498 k' (b := X * (Y + 2) ^ e₃)
    (P := fun l K => ex (n * ((χ l).map Int.cast * v873229 T' (w733864 q v₀)).trace) ∈ K) fun l => (beta l).imp fun K h =>
      ⟨h.1, h.2.2.1.trans (Nat.mul_le_mul_right _ dX), fun _ le => le h.2.2.2.1⟩
  have : NumberField K := {}
  have R := w274081 K Z _ (Nat.cast_le.2 (w635076.trans ((Nat.mul_le_mul_right _ dX).trans (by omega)))) fun l => ⟨hK l,
    (beta l).elim fun _ h => h.2.2.2.2.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hk.2.2.2.2.2 1)
      (by positivity)).trans (by exact_mod_cast (by omega : (Y + 2) ^ e₃ * (X + 1) ≤ Z)))⟩
  clear beta w274081 hK w635076
  obtain ⟨q', s₀, L, w087246, d1, d2, d3, w250711⟩ := c2 (v873229 T' (w733864 q v₀)) W n n0 (by omega) (((w894543 g r).1 T' hr.1).2.1.add
    ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _).map _)) (by omega)
    (fun i j => (w309039 hr q0 w583709 i j).trans (Nat.cast_le.2 (by omega)))
    (R.mono (by exact_mod_cast (by omega : (Z + 2) ^ e₄ ≤ W)))
  clear c2 R
  have A2 := w060591 g r _ 𝔩 U L hl ⟨((f.w229907 g).2.2.2.2 _ hr.2.1.1).1.2.1, w250711.2.1, mU.1, w250711.2.2.1⟩
  obtain ⟨𝔢, w050562⟩ : ∃ 𝔢 : Submodule ℚ (v460876 g ℚ), (𝔢 : Set (v460876 g ℚ)) = w707904 (-w040329 (v918804 T')) :=
    ⟨Subalgebra.toSubmodule (Subalgebra.centralizer ℚ (v512875 (w810138.v804134 (v918804 T')))), Set.ext fun a => (w768367 f hr.2.1.1 a).symm⟩
  rw [← w050562] at A2 s2
  refine w285836 𝔩.toSubmodule 𝔢 U L _ q q' v₀ s₀ _ (w310524 s1' w119351) (w310524 s2 w119351) (w799569 w462446 (by omega))
    (w799569 d3 (by omega)) q0 (by omega) w087246 (by omega) (fun i j => (w583709 i j).trans (by exact_mod_cast Nat.le_add_left _ _))
    (fun i j => (d2 i j).trans (by exact_mod_cast Nat.le_add_right _ _)) (Matrix.ext fun i j => ?_) fun A => ?_
  · simpa [w733864, w087246.ne'] using w250711.1.apply i j
  · rw [w902915, w547785 m1]
    exact (w278286 w743280 w399601 (w132985 w066881 _ w250711.1) (w022702 g r T' hr.1 _ U _ L mU w250711) A).trans (A2 _)

end w228282.w205746
