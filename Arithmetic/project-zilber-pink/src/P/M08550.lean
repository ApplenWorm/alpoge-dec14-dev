import Mathlib
import P.M67464
import P.M92900
import P.M82588
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w228282.w468798
open Matrix Complex Filter Topology Metric w810138 w810138.w468798
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w153496 {g r : ℕ} {R : Type} [Field R] (x y : w772616 g r R) : w601501 x (y - x) = w601501 x y := by
  simp only [w601501, transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
  abel

theorem w085446 {m n : Type} {L : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℝ} (h : x ∈ w821985 ℝ L) : v708981 x ∈ w821985 ℂ L := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    exact Submodule.subset_span ⟨a, ha, by ext i j; simp [v708981]⟩
  | zero => exact (show v708981 (0 : Matrix m n ℝ) = 0 by ext i j; simp [v708981]) ▸ Submodule.zero_mem _
  | add y z _ _ hy hz => exact (show v708981 y + v708981 z = v708981 (y + z) by ext i j; simp [v708981]) ▸ Submodule.add_mem _ hy hz
  | smul t y _ hy => exact (show (t : ℂ) • v708981 y = v708981 (t • y) by ext i j; simp [v708981]) ▸ Submodule.smul_mem _ _ hy

theorem w751382 {G : ℕ} (γ : w467740 G) : v886128 γ.1 * v886128 γ⁻¹.1 = 1 := by
  have : (γ.1 * γ⁻¹.1).map (Int.castRingHom ℚ) = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [Matrix.map_mul] at this
  exact this
theorem w973586 {G : ℕ} (γ : w467740 G) : (v886128 γ.1)⁻¹ = v886128 γ⁻¹.1 := Matrix.inv_eq_right_inv (w751382 γ)

theorem w270263 {g r : ℕ} {β β' Y : v460876 (g + r) ℚ} (h : v879467 β) (h' : v879467 β') (hb : β * β' = 1) (hY : w155687 Y) :
    w155687 (β * Y * β') := by
  obtain ⟨h1, c, h2⟩ := hY
  refine ⟨?_, c, fun j => by rw [← mulVec_mulVec, ← mulVec_mulVec, h'.2, h2, mulVec_smul, h.2]⟩
  have w513829 := SymplecticGroup.mem_iff'.1 h.1
  have e1 : βᵀ * J (Fin (g + r)) ℚ = J (Fin (g + r)) ℚ * β' := by
    conv_rhs => rw [← w513829, Matrix.mul_assoc, hb, Matrix.mul_one]
  have e2 : J (Fin (g + r)) ℚ * β = β'ᵀ * J (Fin (g + r)) ℚ := by
    conv_rhs => rw [← w513829, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hb, transpose_one, Matrix.one_mul]
  unfold w238469 at h1 ⊢
  calc _ = β'ᵀ * Yᵀ * (βᵀ * J _ ℚ) + J _ ℚ * β * Y * β' := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = β'ᵀ * (Yᵀ * J _ ℚ + J _ ℚ * Y) * β' := by
        rw [e1, e2]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [h1, Matrix.mul_zero, Matrix.zero_mul]

section
variable {g r : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (w052118 (g + r) d e)}
  {Γ : Subgroup (w467740 (g + r))}
def w418446 (X : w237768 h S Γ g r) (x : w541248 (g + r)) : w300491 (g + r) := v749107 (sym (X.pr x)) (X.v x) (v708981 (X.s₁ x) + I • v708981 (X.s₂ x))
def v514832 (X : w237768 h S Γ g r) (v : w772616 g r ℚ) (s : w599178 r ℚ) : Prop := s.IsSymm ∧
  (∀ p ∈ S, sym p.2.1 = w913766 (v453658 1 v s) (w418446 X p.2.1)) ∧
    ∀ γ : Γ, v886128 γ.1.1 * v453658 1 v s = v453658 1 v s * v453658 (w154094 ℚ (X.π γ)) (X.b γ) (X.c γ)
theorem w487714 (X : w237768 h S Γ g r) {p : w052118 (g + r) d e} (hp : p ∈ S) :
    (v708981 (X.s₁ p.2.1) + I • v708981 (X.s₂ p.2.1)).IsSymm :=
  ((X.ran p hp).2.2.2.1.map _).add (((X.ran p hp).2.2.2.2.map _).smul I)
theorem w679962 (w702562 : w867821) (v : w772616 g r ℚ) {s : w599178 r ℚ} (hs : s.IsSymm) : v879467 (v453658 1 v s) :=
  (((w702562 g r).1 ℚ).1 _).2 ⟨1, one_mem _, v, s, hs, rfl⟩

theorem w762004 (w079641 : v972529) (w239941 : w819929) (w702562 : w867821) (w759168 : w907858) (w349973 : w781981) {X Y : w237768 h S Γ g r} {v v₀ : w772616 g r ℚ}
    {s : w599178 r ℚ} (hT : w062698 X Y v₀) (hF : v514832 X v s) : ∃ v' s', v514832 Y v' s' := by
  have hmul := ((w702562 g r).1 ℚ).2.2
  have e0 := (hmul 1 (one_mem _) v s).2.1 1 v₀ 0
  rw [Matrix.mul_one] at e0
  have hpr : Y.pr = X.pr := congrArg w949109.pr hT.1
  have hπ : Y.π = X.π := congrArg w949109.π hT.1
  refine ⟨v + (1 : v460876 g ℚ) * v₀, s + 0 + (2 : ℚ)⁻¹ • w601501 v ((1 : v460876 g ℚ) * v₀),
    (hF.1.add isSymm_zero).add (((w239941 g r).1 ℚ 0 0 0 0 0 v ((1 : v460876 g ℚ) * v₀) 0 0).2.2.2.1.smul _),
    fun p hp => ?_, fun γ => ?_⟩
  · obtain ⟨hm, -, -, -, hact⟩ := (w759168 g r).2.1 _ (Y.w464246 p hp).2 (Y.v p.2.1) _ (w487714 Y hp)
    rw [← e0, w418446, ((w349973 g r _ hm).2.2.2 _ (w679962 w702562 v₀ isSymm_zero)).2.2 _ (w679962 w702562 v hF.1),
      hact 1 (one_mem _) v₀ 0 isSymm_zero, hF.2.1 p hp, w418446, ((w079641 g).2.2.1 _).1, hpr,
      show toR (1 : v460876 g ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mul,
      (hT.2.1 _).1, (hT.2.1 _).2.1, (hT.2.1 _).2.2, sub_add_cancel, w153496]
    congr 2
    ext i j
    simp [v708981, w343542]
    ring
  · rw [← e0, ← Matrix.mul_assoc, hF.2.2, Matrix.mul_assoc, Matrix.mul_assoc,
      (hmul (w154094 ℚ (X.π γ)) ((w079641 g).2.1 (X.π γ)).1 _ _).2.1, (hmul 1 (one_mem _) _ _).2.1 (w154094 ℚ (Y.π γ)), hπ, (hT.2.2 γ).1,
      (hT.2.2 γ).2]
    simp only [Matrix.one_mul, Matrix.mul_one, w153496]
    congr 2 <;> abel
end

theorem w317432 : w653333 := by
  intro w079641 w599009 w239941 w702562 w759168 w349973 w677475 w750348 w345179 mon w983705 w764216 w323419 w713064 w247127 w187560 span g r d e _ _ h S Γ hM
  obtain ⟨X, hX1, hX2⟩ := w713064 g r d e h S Γ hM
  obtain ⟨v₀, Y, B, y, hT, hW⟩ := w247127 _ g r d e h S Γ hM.w511153 hM.conn X
  obtain ⟨𝔫, w143865⟩ := mon _ d e h S Γ hM.w511153 hM.conn g Y.tow949109
  obtain ⟨v₁, Z, L, hT', w512847, -⟩ := w187560 _ g r d e h S Γ hM.w511153 hM.conn Y B y hW 𝔫 w143865
  have w886642 : ∀ p ∈ S, sym (X.pr p.2.1) = v918804 (sym p.2.1) := fun p hp => by
    rw [(hX1 _).1]; exact w809892 (hM.mem p hp).2.1
  have hF0 : v514832 X 0 0 := by
    refine ⟨isSymm_zero, fun p hp => ?_, fun γ => ?_⟩
    · rw [((w702562 g r).1 ℚ).2.1, ((w079641 _).2.2.1 _).1, w418446, w886642 p hp, (hX1 _).2.1, (hX1 _).2.2.1, (hX1 _).2.2.2]
      conv_lhs => rw [← ((w759168 g r).1 _ (hM.mem p hp)).1]
      congr 1
      ext i j
      simp [v708981, mul_comm I]
    · rw [((w702562 g r).1 ℚ).2.1, Matrix.mul_one, Matrix.one_mul]
      exact (hX2 γ).2
  obtain ⟨_, _, w203289⟩ := w762004 w079641 w239941 w702562 w759168 w349973 hT hF0
  obtain ⟨v, s, hs, w167635, w709065⟩ := w762004 w079641 w239941 w702562 w759168 w349973 hT' w203289
  have hper : Z.tow949109 = X.tow949109 := hT'.1.trans hT.1
  have hτ : ∀ p ∈ S, v918804 (sym p.2.1) = sym (Z.pr p.2.1) := fun p hp => by
    rw [show Z.pr = X.pr from congrArg w949109.pr hper, w886642 p hp]
  have hα := w679962 w702562 v hs
  set α := v453658 1 v s with w970509
  have hu : IsUnit α.det := SymplecticGroup.symplectic_det hα.1
  obtain ⟨𝔩, w303194⟩ := (w599009 _ α hα.1).1 (mk false 𝔫 B L)
  obtain ⟨w062960, e0, e1, e2⟩ := (w239941 g r).2.2.2 false 𝔫 B L w512847.w881442
  have hn := w512847.mon
  have w282190 : ∀ p ∈ S, w810138.w496948 𝔫 (sym (Z.pr p.2.1)) := fun p hp => ⟨(Z.w464246 p hp).2, hn.sp, fun A hA =>
    hn.normal _ ⟨p, hp, rfl⟩ _ (Submodule.subset_span ⟨A, hA, rfl⟩)⟩
  have w125194 : ∀ p ∈ S, ∀ q ∈ S, sym (Z.pr q.2.1) ∈ w810138.v460018 𝔫 (sym (Z.pr p.2.1)) := fun p hp q hq =>
    ⟨(Z.w464246 q hq).2, hn.diff _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩⟩
  have hc : ∀ p ∈ S, w418446 Z p.2.1 ∈ w982834 g r ∧ v918804 (w418446 Z p.2.1) = sym (Z.pr p.2.1) ∧ w340883 (w418446 Z p.2.1) = Z.v p.2.1 ∧
      w833695 (w418446 Z p.2.1) = v708981 (Z.s₁ p.2.1) + I • v708981 (Z.s₂ p.2.1) := fun p hp => by
    obtain ⟨a, b, c, d, -⟩ := (w759168 g r).2.1 _ (Z.w464246 p hp).2 (Z.v p.2.1) _ (w487714 Z hp)
    exact ⟨a, b, c, d⟩
  have w504272 : ∀ p ∈ S, w228282.w496948 (mk false 𝔫 B L) (w418446 Z p.2.1) := fun p hp => by
    rw [((w750348 g r _ (hc p hp).1).2.1 𝔫 B L w512847.w881442).2, (hc p hp).2.1, (hc p hp).2.2.1]
    exact ⟨w282190 p hp, w512847.w831843 p hp⟩
  have hww : v599993 g r ∈ (mk false 𝔫 B L).normalizer := by
    rw [LieSubalgebra.mem_normalizer_iff]
    intro A hA
    obtain ⟨c, hc0, a, ha, x, hx, T, hT, rfl⟩ := (w062960 A).1 hA
    rw [hc0 rfl, Ring.lie_def, v599993, ((w239941 g r).1 ℚ 1 0 0 0 a 0 x 0 T).2.2.2.2 (by simp [w238469]) (w512847.w881442.1 a ha), w062960]
    refine ⟨0, fun _ => rfl, _, ?_, _, ?_, _, ?_, rfl⟩
    · simp
    · simpa using hx
    · simpa [w601501] using L.smul_mem 2 hT
  have hws : ∀ p ∈ S, ∀ q ∈ S, w418446 Z q.2.1 ∈ w228282.v460018 (mk false 𝔫 B L) (w418446 Z p.2.1) := fun p hp q hq => by
    rw [(((w750348 g r _ (hc p hp).1).2.2.1 _ (w504272 p hp).2.1 hww).2.2.2 (w504272 p hp)).2.1, e0, e1, e2]
    obtain ⟨a1, a2, a3, w560602⟩ := hc q hq
    obtain ⟨-, w583709, w462446, w810668⟩ := hc p hp
    obtain ⟨d1, d2, d3⟩ := w512847.w301269 q hq p hp
    refine ⟨a1, by rw [a2, w583709]; exact w125194 p hp q hq, by rw [a3, w462446]; exact d1, ?_⟩
    rw [w560602, w810668]
    convert Submodule.add_mem _ (w085446 d2) (Submodule.smul_mem _ I (w085446 d3)) using 1
    ext i j
    simp [v708981]
    ring
  obtain ⟨w560020, w057948⟩ := w323419 _ d e h S Γ hM.w511153 hM.conn g Z.tow949109 𝔫 hn
  refine ⟨𝔩, 𝔫, ?_, fun A hA => ?_, ⟨v, s, B, L, hs, w512847.w881442, w303194⟩, w560020, fun γ hγ => ⟨hM.w462907 γ hγ, ?_, fun A => ?_⟩,
    fun 𝔪 hm => hn.least 𝔪 ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨w456038, -, w303567, -⟩ := ((w677475 g r α hα).2.2.2 _ _ w303194).2.2 _ (hc p hp).1
    rw [← w167635 p hp] at w456038 w303567
    refine ⟨w456038 (w504272 p hp), ?_, ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact w303567 ▸ ⟨_, hws p hp q hq, (w167635 q hq).symm⟩
    · rw [hτ p hp]
      exact ⟨w282190 p hp, fun 𝔪 hm => w983705 _ d e h S Γ hM.w511153 hM.conn g Z.tow949109 𝔫 hn p hp 𝔪
        (by rw [w845290] at hm; exact hm)⟩
    · rintro _ ⟨q, hq, rfl⟩
      rw [hτ p hp, hτ q hq]
      exact w125194 p hp q hq
  · have h1 : α * α⁻¹ = 1 := mul_nonsing_inv _ hu
    have h2 : α⁻¹ * α = 1 := nonsing_inv_mul _ hu
    have hk : ∀ Y : v460876 (g + r) ℚ, α * (α⁻¹ * Y * α) * α⁻¹ = Y := fun Y => by
      simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
      rw [Matrix.mul_assoc, h1, Matrix.mul_one]
    obtain ⟨c, hc0, a, ha, x, hx, T, hT, w671926⟩ := (w062960 _).1 ((w303194 (α⁻¹ * A * α)).2 (by rwa [hk]))
    rw [hc0 rfl] at w671926
    obtain ⟨s', t, hst⟩ := span g r Γ Z.π Z.b Z.c B L w512847.w159225 a (w512847.w881442.1 a ha)
      ((w764216 _ d e h S Γ hM.w511153 hM.conn g Z.tow949109).2 𝔫 hn a ha) x hx T hT
    refine ⟨s'.card, fun j => t (s'.equivFin.symm j), fun j => (s'.equivFin.symm j).1.1,
      fun j => (s'.equivFin.symm j).1.2, fun Y hY => ?_⟩
    have h3 := congrArg (fun W => α * W * α⁻¹) (hst _ (w270263 (w677475 g r α hα).1 hα h2 hY))
    have h4 : ∀ γ : Γ, v453658 (w154094 ℚ (Z.π γ)) (Z.b γ) (Z.c γ) = α⁻¹ * v886128 γ.1.1 * α := fun γ => by
      rw [Matrix.mul_assoc, w709065, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    have h5 : ∀ P Q : v460876 (g + r) ℚ, α⁻¹ * P * α * (α⁻¹ * Q * α) = α⁻¹ * (P * Q) * α := fun P Q => by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc α, h1, Matrix.one_mul]
    have w911673 : ∀ γ : Γ, (α⁻¹ * v886128 γ.1.1 * α)⁻¹ = α⁻¹ * v886128 γ.1⁻¹.1 * α := fun γ =>
      Matrix.inv_eq_right_inv (by rw [h5, w751382, Matrix.mul_one, h2])
    simp only [← w671926, h4, w911673, h5, Matrix.mul_sub, Matrix.sub_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, hk] at h3
    rw [h3, ← Finset.sum_coe_sort, ← s'.equivFin.symm.sum_comp]
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hM.w511153.w050415 _ hγ p hp, ((w345179 _ _).2 _ ((hM.w511153.mem p hp).2 _ hγ)).2.1⟩
  · have h1 : w769232 γ.1 = (Z.π ⟨γ, hγ⟩).1 := by
      rw [show Z.π = X.π from congrArg w949109.π hper]; exact (hX2 ⟨γ, hγ⟩).1.symm
    rw [h1, w973586]
    refine ⟨w057948 ⟨γ, hγ⟩ A, fun hA => ?_⟩
    have h2 := w057948 (⟨γ, hγ⟩ : Γ)⁻¹ _ hA
    have h3 := w751382 (Z.π ⟨γ, hγ⟩)⁻¹
    rw [inv_inv] at h3
    rw [map_inv, w919917, inv_inv] at h2
    change v886128 _ * _ * v886128 _ ∈ 𝔫 at h2
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, h3, Matrix.one_mul, Matrix.mul_assoc, h3, Matrix.mul_one] at h2
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have := hm _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩
    rwa [hτ p hp, hτ q hq] at this

end w228282.w468798
