import P.M57049
import P.M13270
import P.M29272
import P.M13423
import P.M12715
import P.M78420
set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w980100
open Matrix Complex w581521.L NormedSpace
open w964983 (v930430)
open w964983.G (w600122 w634777)
def w912355 : Prop := ∀ (D : w063846) M, 0 < M → 3 ∣ M → ∃ U, D.v970510 U D.y₀ ∧ D.v460018 U D.y₀ = D.X ∧
  ∀ x ∈ U, ad D.L ℚ x ∈ Submodule.span ℚ ((fun γ => w430843 γ - 1) '' (D.w499190 M : Set (w473129 D.n)))
theorem w236842 (bs : w006228) (w548667 : v286093) (al : w655437) (w331580 : F.w410663) (w485162 : F.w814132) : w912355 := fun D M M0 w654583 => by
  obtain ⟨r, θ, 𝒯, hB⟩ := bs D M M0 w654583
  have ho : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have n0 : D.w496948 ⊤ D.y₀ := ⟨ho, fun _ _ _ _ => trivial, fun _ _ => w889875⟩
  have hW := (al D M _ θ 𝒯 M0 w654583 hB _ _ n0).1
  obtain ⟨B, h, U, -, h1, ⟨y₁, m1, n1⟩, h2, -, h3, h4⟩ := w548667 D M _ θ 𝒯 M0 w654583 hB _ hW
  obtain ⟨-, -, y, hy, -⟩ := h2 _ m1 n1
  obtain ⟨t, sub⟩ := h3 y hy
  have h5 := (hW.2.2 _ {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} (al D M _ θ 𝒯 M0 w654583 hB _ _ t.1).1.1
    ⟨_, Set.singleton_subset_iff.2 h1, rfl⟩ fun x m => (ne_or_eq (h x) 0).imp
      (fun k => (h2 x m k).imp fun _ k => ⟨k.1, k.2.imp fun _ k => ⟨sub k.1, k.2⟩⟩)
      fun k => ⟨hW.1.elim fun _ e => (e.2.le m).1, fun f e => e ▸ k⟩).resolve_right fun k => n1 ((k m1).2 h rfl)
  obtain ⟨γ, hγ, w911673⟩ := (w331580 D U y t.1).2 M _ _ n0 fun x m => h5 ⟨1, one_mem _, x, m,
    ((congrArg (· *ᵥ x) w533388).trans (one_mulVec x)).symm⟩
  have h7 : D.X ⊆ D.v460018 U y := by
    have := Set.image_mono (f := v089970 γ⁻¹) (show D.X ⊆ _ from fun x m => w911673 ⟨m, w889875⟩)
    rwa [(((w229411 D M).1 _).1 (inv_mem hγ)).1.2, ← w963817, inv_mul_cancel, v834731] at this
  refine ⟨U, ((w485162 D U y).2 t).1 _ (h7 ho), Set.ext fun x => ⟨And.left, fun m => ⟨m, ?_⟩⟩, fun x m => ?_⟩
  · exact sub_sub_sub_cancel_right x D.y₀ y ▸ sub_mem (h7 m).2 (h7 ho).2
  · obtain ⟨_, c, γ, a, e⟩ := h4 x m
    exact e ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ i, (a i).1, rfl⟩)

variable {D : w063846} {e : w427199 D.n ℝ} {w : w295602 D.n ℝ}
theorem w629629 (h : ∀ y ∈ D.X, w ⬝ᵥ w825663 D.L ℝ *ᵥ (y - D.y₀) = 0) : ∀ y ∈ D.X, ad D.L ℝ y *ᵥ w = 0 := fun y hy =>
  w964983.G.w371773 (w915505 hy) (by
    generalize w178655 D.L y *ᵥ _ = v
    have := w634777 (ad D.L ℝ v) (w ᵥ* w825663 D.L ℝ) y 0
    rw [show (fun s : ℝ => _) = fun _ => w ⬝ᵥ w825663 D.L ℝ *ᵥ D.y₀ from funext fun s => by
      have := h _ (w421469 (s • v) hy)
      rwa [mulVec_sub, dotProduct_sub, sub_eq_zero, w758509, dotProduct_mulVec] at this] at this
    have := this.unique (hasDerivAt_const _ _)
    rw [zero_smul, NormedSpace.exp_zero, one_mulVec, ← dotProduct_mulVec] at this
    rw [w519622, w605519 y v, mulVec_neg, dotProduct_neg, this, neg_zero, neg_zero])
theorem w929126 (f670928 : w348088) (h : w705121 D e) (v : w295602 D.n ℝ) : ad D.L ℝ v * e = ad D.L ℝ (e *ᵥ v) :=
  Matrix.map_injective ofReal_injective (by
    have := ((f670928 D e h).2.1 (v337716 v)).2
    rw [← w801708, w108612, w108612] at this
    exact (Matrix.map_mul (f := ofRealHom)).trans this)
theorem w265309 (f670928 : w348088) (h : w705121 D e) (k : ∀ y ∈ D.X, ad D.L ℝ y *ᵥ w = 0) : e *ᵥ w = 0 :=
  w128633 D.mem (mulVec_injective (funext fun v => by
    rw [← w929126 f670928 h, ← mulVec_mulVec, zero_mulVec]
    exact Submodule.span_le (p := LinearMap.ker (ad D.L ℝ w).mulVecLin) |>.2 (fun y hy =>
      (w605519 w y).trans (neg_eq_zero.2 (k y hy))) (h.2 v).1))
theorem w939099 (f670928 : w348088) (h : w705121 D e) {e'} (h' : w705121 D e') : e = e' := mulVec_injective (funext fun v => by
  have := w265309 f670928 h (h'.2 v).2
  rw [mulVec_sub, sub_eq_zero] at this
  exact this.trans (Submodule.span_le (p := LinearMap.eqLocus e.mulVecLin LinearMap.id) |>.2 h.1 (h'.2 v).1))
abbrev ι {n : ℕ} : w427199 n ℚ →+* w427199 n ℂ := (Rat.castHom ℂ).mapMatrix
theorem w831575 {n : ℕ} (B : w427199 n ℚ) : (w343542 B).map ofReal = ι B := Matrix.ext fun _ _ => ofReal_ratCast _
theorem w320267 {n : ℕ} (B : w427199 n ℚ) (v : w295602 n ℚ) : ι B *ᵥ v337716 (w729349 v) = v337716 (w729349 (B *ᵥ v)) := by rw [← w831575, ← w801708, w506176]
theorem w553219 (v : w295602 D.n ℚ) : ι (ad D.L ℚ v) = ad D.L ℂ (v337716 (w729349 v)) := by rw [w108612, w691207, w831575]
theorem w245651 {n : ℕ} {A B : w427199 n ℂ} (h : ∀ j, A *ᵥ v337716 (w729349 (Pi.single j 1)) = B *ᵥ v337716 (w729349 (Pi.single j 1))) : A = B :=
  Matrix.ext_of_mulVec_single fun j => by
    rw [← show v337716 (w729349 (Pi.single j 1)) = Pi.single j 1 from funext fun k => by
      by_cases e : k = j <;> simp [v337716, w729349, e]]
    exact h j
theorem w314679 (w924829 : F.w311857) (f670928 : w612598) (w720830 : w348088) (h : w705121 D e) {U : w508236 D.n} (t : D.v970510 U D.y₀) (s : D.v460018 U D.y₀ = D.X) :
    ∃ π : w427199 D.n ℚ, (∀ v, π *ᵥ v ∈ U) ∧ e.map ofReal * ι π = e.map ofReal ∧ (∀ v, e *ᵥ w729349 v = 0 → π *ᵥ v = 0) ∧
      (∀ B B', e.map ofReal * ι B = e.map ofReal * ι B' → π * B = π * B') ∧
      ∀ v, π * ad D.L ℚ v = ad D.L ℚ v * π ∧ ad D.L ℚ (π *ᵥ v) = π * ad D.L ℚ v := by
  obtain ⟨N, w314287, hN⟩ := (w924829 D U _ t.1).1
  have h0 : ∀ j, ∃ u ∈ U, ∀ x ∈ U, (Pi.single j 1 - u) ⬝ᵥ w825663 D.L ℚ *ᵥ x = 0 := fun j => by
    obtain ⟨b, m, k⟩ := hN (Pi.single j 1)
    refine ⟨_, U.smul_mem (N : ℚ)⁻¹ m, fun x i => ?_⟩
    rw [← smul_zero (N : ℚ)⁻¹, ← k x i, ← smul_dotProduct, smul_sub, inv_smul_smul₀ (Nat.cast_ne_zero.2 w314287.ne'),
      show w684624 (Pi.single j 1) = Pi.single j 1 from funext fun k => by by_cases e : k = j <;> simp [w684624, e]]
  choose u u1 w780697 using h0
  obtain ⟨π, hπ⟩ : ∃ π : w427199 D.n ℚ, ∀ j, π *ᵥ Pi.single j 1 = u j := ⟨(of u)ᵀ, fun j => mulVec_single_one _ j⟩
  have p1 : ∀ v, π *ᵥ v ∈ U := fun v => by
    rw [pi_eq_sum_univ' v, mulVec_sum]
    exact sum_mem fun j _ => by rw [mulVec_smul, hπ]; exact U.smul_mem _ (u1 j)
  have p2 : e.map ofReal * ι π = e.map ofReal := w245651 fun j => by
    have := w265309 w720830 h (w := w729349 (Pi.single j 1 - u j)) (w629629 fun y hy => w934931 (W := LinearMap.ker
      (dotProductBilin ℝ ℝ (w729349 (Pi.single j 1 - u j)) ∘ₗ (w825663 D.L ℝ).mulVecLin)) |>.2 (fun x m => by
        simpa [w729349, dotProduct, mulVec, w825663] using congrArg (Rat.cast : ℚ → ℝ) (w780697 j x m)) (s.ge hy).2)
    rw [show w729349 (Pi.single j 1 - u j) = w729349 _ - w729349 _ from funext fun _ => Rat.cast_sub _ _, mulVec_sub, sub_eq_zero] at this
    rw [← mulVec_mulVec, w320267, hπ, ← w801708, ← w801708, this]
  have w042049 : ∀ v v', e.map ofReal *ᵥ v337716 (w729349 v) = e.map ofReal *ᵥ v337716 (w729349 v') → π *ᵥ v = π *ᵥ v' := fun v v' k => by
    obtain ⟨e', a, -, -, b⟩ := f670928 D
    refine sub_eq_zero.1 ((b U t s).1 _ (sub_mem (p1 v) (p1 v')) ?_)
    rw [← p2, ← mulVec_mulVec, ← mulVec_mulVec, w320267, w320267, ← w801708, ← w801708] at k
    rw [← w939099 w720830 h a, show w729349 (π *ᵥ v - π *ᵥ v') = w729349 _ - w729349 _ from funext fun _ => Rat.cast_sub _ _, mulVec_sub,
      sub_eq_zero]
    exact funext fun i => ofReal_injective (congrFun k i)
  have w182631 : ∀ B B', e.map ofReal * ι B = e.map ofReal * ι B' → π * B = π * B' := fun B B' k =>
    mulVec_injective (funext fun v => by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      exact w042049 _ _ (by rw [← w320267, ← w320267, mulVec_mulVec, mulVec_mulVec, k]))
  have w682313 : w825663 D.L ℚ * π = πᵀ * w825663 D.L ℚ * π := Matrix.ext fun i j => by
    have := w780697 i _ (u1 j)
    rw [sub_dotProduct, sub_eq_zero, ← hπ, ← hπ, ← vecMul_transpose π (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec,
      mulVec_mulVec, ← mul_assoc] at this
    simp only [single_one_dotProduct, mulVec_single_one] at this
    exact this
  have w734003 : πᵀ * w825663 D.L ℚ = w825663 D.L ℚ * π := by
    have := congrArg transpose w682313
    rwa [transpose_mul, transpose_mul, transpose_mul, transpose_transpose, w804354, ← mul_assoc, ← w682313] at this
  have w868376 : ∀ v, π * ad D.L ℚ v = ad D.L ℚ v * π := fun v => by
    have a := w182631 (ad D.L ℚ v * π) (ad D.L ℚ v) (by
      rw [map_mul, w553219, ← mul_assoc, ((w720830 D e h).2.1 _).1, ← ((w720830 D e h).2.1 _).2, mul_assoc, p2])
    have b := congrArg (·ᵀ * w825663 D.L ℚ) a
    simp only [transpose_mul, mul_assoc, w734003] at b
    simp only [← mul_assoc _ (w825663 D.L ℚ), w003932, neg_mul, mul_neg, neg_inj, mul_assoc (w825663 D.L ℚ), w734003, a] at b
    exact ((isUnit_iff_isUnit_det _).2 (w084195 D.mem).isUnit).mul_left_cancel b
  exact ⟨π, p1, p2, fun v k => (w042049 v 0 (by
    rw [← w801708, ← w801708, k, show w729349 (0 : w295602 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero])).trans
    (mulVec_zero _), w182631, fun v => ⟨w868376 v, mulVec_injective (funext fun z => by
      rw [w605519, mulVec_mulVec, ← w868376, ← mulVec_mulVec, ← mulVec_mulVec, w605519 z, mulVec_neg, neg_neg])⟩⟩

theorem v473848 (w924829 : F.w311857) (cn : w964983.w731612) (w236842 : w912355) (w857491 : w896348) (f670928 : w612598) (w720830 : w348088) (ch : w599659) (w648164 : w410158) : w294633 := by
  intro D e c Γ h σ1 hc w379032 hΓ
  obtain ⟨U, t, s, sp⟩ := w236842 D 3 three_pos dvd_rfl
  obtain ⟨π, p1, p2, w042049, w182631, w682313⟩ := w314679 w924829 f670928 w720830 h t s
  obtain ⟨K⟩ := ch D
  have tr := ((w648164 D K c).2.2.2.2.2.2.2.2.1 σ1).1
  obtain ⟨e1, e2, -⟩ := w720830 D e h
  have w694113 : ∀ γ ∈ D.w499190 3, ι (w430843 γ) = v930430 D γ ∧ e.map ofReal * v930430 D γ = v930430 D γ * e.map ofReal := fun γ m => by
    obtain ⟨e', a, -, b, -⟩ := f670928 D
    have := congrArg (·.map ofRealHom) (b _ ((cn D).2.2.1 γ (((w229411 D 3).1 γ).1 m).1))
    simp only [Matrix.map_mul, ← w939099 w720830 h a] at this
    refine ⟨Matrix.ext fun _ _ => Rat.cast_intCast _, ?_⟩
    rw [show v930430 D γ = (γ.1.map (Int.cast : ℤ → ℝ)).map ofRealHom from Matrix.ext fun _ _ => (ofReal_intCast _).symm]
    exact this.symm
  replace e1 : e.map ofReal * e.map ofReal = e.map ofReal :=
    (Matrix.map_mul (f := ofRealHom)).symm.trans (congrArg (·.map ofReal) e1)
  have w445233 : e.map ofReal *ᵥ v337716 c.y = v337716 c.y := by rw [← w801708, h.1 _ c.ok.1]
  have e0 : ∀ v, e.map ofReal *ᵥ v337716 v = 0 → e *ᵥ v = 0 := fun v k =>
    funext fun i => ofReal_injective (congrFun ((w801708 e v).trans k) i)
  have em : ∀ a, (e * w343542 a).map ofReal = e.map ofReal * ι a := fun a =>
    (Matrix.map_mul (f := ofRealHom)).trans (congrArg _ (w831575 a))
  simp only [em]
  generalize e.map ofReal = E at *
  have w033666 := fun x => (e2 x).1.trans (e2 x).2.symm
  obtain ⟨g, u⟩ := ((isUnit_iff_isUnit_det _).2 c.ok.2.2.1.1).exists_right_inv
  have u' := mul_eq_one_comm.1 u
  have hg := w954675.v308409 c.ok.2.2.1.2 u
  have w269027 : g * E = E * g := by rw [← mul_one (g * E), ← u, ← mul_assoc, mul_assoc g, ← hc, ← mul_assoc, u', one_mul]
  have am : ∀ q : ℚ, ι (algebraMap ℚ (w427199 D.n ℚ) q) = q • 1 := fun q => by
    rw [Algebra.algebraMap_eq_smul_one, map_rat_smul, map_one]
  let 𝒜 : Subalgebra ℚ (w427199 D.n ℚ) :=
    { carrier := {A | E * ι A = ι A * E ∧ ∃ B : w427199 D.n ℚ, E * ι A * c.h = E * c.h * ι B}
      mul_mem' := fun ⟨a, B, b⟩ ⟨a', B', b'⟩ => ⟨by rw [map_mul, ← mul_assoc, a, mul_assoc, a', mul_assoc], B * B', by
        rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← b, a, mul_assoc _ E, mul_assoc, b', ← mul_assoc, ← mul_assoc]⟩
      add_mem' := fun ⟨a, B, b⟩ ⟨a', B', b'⟩ => ⟨by rw [map_add, mul_add, add_mul, a, a'], B + B', by
        rw [map_add, map_add, mul_add, add_mul, mul_add, b, b']⟩
      algebraMap_mem' := fun q => ⟨by simp only [am, mul_smul_comm, smul_mul_assoc, mul_one, one_mul], algebraMap _ _ q, by
        simp only [am, mul_smul_comm, smul_mul_assoc, mul_one]⟩ }
  have a1 : ∀ γ ∈ D.w499190 3, w430843 γ ∈ 𝒜 := fun γ m => by
    obtain ⟨d, d0, -, k⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero w379032 m
    obtain ⟨β, b, q⟩ := hΓ _ k
    refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_) (w857491 _ γ d d0 (((w229411 D 3).1 γ).1 m).2)
    rw [show w430843 γ ^ d = w430843 (γ ^ d) from (map_pow (Int.castRingHom ℚ).mapMatrix γ.1 d).symm.trans
      (congrArg _ (Units.val_pow_eq_pow_val γ d).symm)]
    exact ⟨(w694113 _ k.2).1.symm ▸ (w694113 _ k.2).2, w430843 β, by rw [(w694113 _ k.2).1, (w694113 _ b).1, q]⟩
  have a2 : ∀ x, ∃ x', E *ᵥ v337716 (w729349 x') = (E * g) *ᵥ v337716 (w729349 x) := fun x => by
    obtain ⟨-, B, b⟩ := Submodule.span_le (p := 𝒜.toSubmodule) |>.2 (by
      rintro _ ⟨γ, m, rfl⟩
      exact 𝒜.sub_mem (a1 γ m) 𝒜.one_mem) (sp _ (p1 x))
    have w747348 : E * ι B = E * ad D.L ℂ (g *ᵥ v337716 (w729349 x)) := by
      rw [(w682313 x).2, map_mul, ← mul_assoc, p2, w553219, ← hc] at b
      rw [hg.w819044 u', ← mul_assoc, ← mul_assoc, ← w269027, mul_assoc g, mul_assoc g, b, ← mul_assoc, ← mul_assoc, u', one_mul]
    rw [← mulVec_mulVec]
    generalize g *ᵥ v337716 (w729349 x) = z at w747348
    obtain ⟨x', k⟩ := w492796 D.mem (δ := π * B) fun v => by
      rw [← mulVec_mulVec, (w682313 _).2, ← mul_assoc, ← (w682313 v).1, mul_assoc, mul_assoc, ← mul_sub]
      refine w182631 _ _ ?_
      rw [map_sub, map_mul, map_mul, w553219, w553219, (e2 _).1, ← w320267, mulVec_mulVec, w747348, ← mulVec_mulVec, ← (e2 _).1, w343292,
        mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, w747348, w033666 (v337716 (w729349 v)), mul_assoc _ E, mul_assoc _ E, w747348]
    exact ⟨x', w304938 D.mem (by rw [← (e2 _).1, ← (e2 _).1, ← w553219, ← k, map_mul, ← mul_assoc, p2, w747348])⟩
  obtain ⟨b, w747348, w583709, w462446⟩ : ∃ b : w427199 D.n ℚ, E * ι b = E * g ∧ (1 - π) * b = 1 - π ∧ b * (1 - π) = 1 - π := by
    choose f hf using a2
    have k : E * ι (of fun j => f (Pi.single j 1))ᵀ = E * g := w245651 fun j => by
      rw [← hf, ← mulVec_mulVec, w320267, mulVec_single_one]
      rfl
    generalize (of fun j => f (Pi.single j 1))ᵀ = b at k
    have i := w182631 π 1 (by rw [p2, map_one, mul_one])
    have j := w182631 (b * π) b (by rw [map_mul, ← mul_assoc, k, ← w269027, mul_assoc, p2])
    refine ⟨π * b + (1 - π), by rw [map_add, map_mul, map_sub, mul_add, mul_sub, ← mul_assoc, p2, k, map_one, mul_one,
      sub_self, add_zero], ?_, ?_⟩
    · linear_combination (norm := noncomm_ring) i - i * b
    · linear_combination (norm := noncomm_ring) i - j
  have w810668 : w954675 D.L b := fun v => by
    have i := w182631 (b * ad D.L ℚ v) (ad D.L ℚ (b *ᵥ v) * b) (by
      rw [map_mul, map_mul, w553219, w553219, ← mul_assoc, ← mul_assoc, w747348, mul_assoc, hg, (e2 _).1, ← w320267, mulVec_mulVec, w747348,
        ← mulVec_mulVec, ← (e2 _).2, mul_assoc, w747348, ← mul_assoc, w033666, mul_assoc])
    have j := congrArg (fun M => ad D.L ℚ (M *ᵥ v)) w583709
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, w550753, (w682313 _).2] at j
    linear_combination (norm := noncomm_ring) i + w583709 * ad D.L ℚ v - j - ad D.L ℚ (b *ᵥ v) * w583709 + (w682313 (b *ᵥ v)).1 * b -
      (w682313 (b *ᵥ v)).1
  obtain ⟨a, v⟩ := (mulVec_injective_iff_isUnit.1 ((injective_iff_map_eq_zero b.mulVecLin).2 fun v (k : b *ᵥ v = 0) => by
    have i := congrArg (· *ᵥ v) w583709
    simp only [← mulVec_mulVec, k, mulVec_zero, sub_mulVec, one_mulVec] at i
    rwa [w042049 v (e0 _ (by
      rw [← one_mul E, ← u, mul_assoc, w269027, ← w747348, ← mulVec_mulVec, ← mulVec_mulVec, w320267, k,
        show v337716 (w729349 (0 : w295602 D.n ℚ)) = 0 from funext fun _ => by simp [v337716, w729349], mulVec_zero, mulVec_zero])), sub_zero,
      eq_comm] at i)).exists_right_inv
  have v' := mul_eq_one_comm.1 v
  have c1 : E * ι a = E * c.h := by
    rw [← hc, ← mul_one (c.h * E), ← map_one ι, ← v, map_mul, mul_assoc, ← mul_assoc E, w747348, ← w269027, ← mul_assoc, ← mul_assoc, u,
      one_mul]
  have c2 : w954675 D.L (w343542 a) := fun x => by
    rw [pi_eq_sum_univ' x, mulVec_sum, w963047, w963047, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show Pi.single j (1 : ℝ) = w729349 (Pi.single j 1) from funext fun k => by by_cases e : k = j <;> simp [w729349, e],
      mulVec_smul, w758509, w758509, w506176, w691207, w691207, mul_smul_comm, smul_mul_assoc, ← w932100, ← w932100, w810668.v308409 v]
  have w915672 : c.y' = w343542 a *ᵥ c.y := w964983.Y.w341187 (by
    have i : ι a *ᵥ v337716 c.y = c.h *ᵥ v337716 c.y := w304938 D.mem (by
      have j : w954675 D.L (ι a) := w831575 a ▸ w964983.G.w302944 c2
      conv_rhs => rw [← w445233, mulVec_mulVec, hc, ← c1, ← mulVec_mulVec, ← (e2 _).2]
      rw [j.w819044 (g' := ι b) (by rw [← map_mul, v', map_one]), ← w445233, ← (e2 _).2]
      simp only [mul_assoc, w747348]
      rw [w269027, ← mul_assoc E, e1])
    rw [N.w165337, w831575, i]
    exact tr)
  refine ⟨a, ⟨⟨(rank_of_isUnit _ (IsUnit.of_mul_eq_one _ v')).trans (Fintype.card_fin _), rfl, w810668.v308409 v, fun x m => ?_⟩,
    fun x k => ?_⟩, c1, w915672.symm⟩
  · exact (connectedComponentIn_eq c.ok.2.1).ge ((isPreconnected_connectedComponentIn.image (w343542 a *ᵥ ·)
      (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn (F := w715738 D.L)
      ⟨_, c.ok.1, w915672.symm⟩ (Set.image_subset_iff.2 fun z m => c2.w715738 (g' := w343542 b) (by rw [← w932100, v', w261683])
        (w915505 m)) ⟨x, m, rfl⟩)
  · have i := congrArg (fun M => a *ᵥ M *ᵥ x) w462446
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, w042049 x (w265309 w720830 h k), sub_zero] at i
    rw [← i, mulVec_mulVec, v', one_mulVec]
end w581521.w240050.w980100
