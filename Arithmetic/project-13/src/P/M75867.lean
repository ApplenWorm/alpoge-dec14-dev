import P.M31223
import P.M87874

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961 Module

namespace w150210
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
  (M : w322504.{0} ℚ)

def w721014 (_b : Basis n ℚ 𝔽) (M : w322504.{0} ℚ) : Type := n → M.W

instance : AddCommGroup (w721014 b M) := inferInstanceAs (AddCommGroup (n → M.W))
instance : Module ℚ (w721014 b M) := inferInstanceAs (Module ℚ (n → M.W))

def w604848 : 𝔽 →+* Module.End ℚ (w721014 b M) where
  toFun a := v089970 M.W (Algebra.leftMulMatrix b a)
  map_one' := by rw [map_one, w115685]; rfl
  map_mul' a c := by rw [map_mul, w108821]; rfl
  map_zero' := by rw [map_zero, w603256]; rfl
  map_add' a c := by rw [map_add, w515163]; rfl

instance : Module 𝔽 (w721014 b M) := Module.compHom _ (w604848 b M)

instance : IsScalarTower ℚ 𝔽 (w721014 b M) :=
  ⟨fun q a w => by
    change (v089970 M.W (Algebra.leftMulMatrix b (q • a))) w =
        q • (v089970 M.W (Algebra.leftMulMatrix b a)) w
    rw [map_smul, w064716]
    rfl⟩

variable {ι κ : Type}

def v431274 (y : ι → w721014 b M) : ι × n → M.W := fun p => y p.1 p.2

def w290274 (x : ι × n → M.W) : ι → w721014 b M := fun i k => x (i, k)

def w394472 (ι : Type) : (ι × n → M.W) →ₗ[ℚ] (ι → w721014 b M) where
  toFun := w290274 b M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def w451605 (A : Submodule 𝔽 (ι → w721014 b M)) : Submodule ℚ (ι × n → M.W) :=
  (A.restrictScalars ℚ).comap (w394472 b M ι)

theorem w219356 {A : Submodule 𝔽 (ι → w721014 b M)} {x : ι × n → M.W} :
    x ∈ w451605 b M A ↔ w290274 b M x ∈ A := Iff.rfl

theorem w476477 [Fintype ι] (t : Matrix κ ι 𝔽) (y : ι → w721014 b M) :
    v431274 b M (v089970 (w721014 b M) t y) = v089970 M.W (v110816 b t) (v431274 b M y) := by
  funext p
  calc v431274 b M (v089970 (w721014 b M) t y) p
      = Pi.evalAddMonoidHom (fun _ : n => M.W) p.2 (∑ i, t p.1 i • y i : w721014 b M) := rfl
    _ = ∑ i, ∑ l, v110816 b t p (i, l) • v431274 b M y (i, l) :=
      (map_sum (Pi.evalAddMonoidHom (fun _ : n => M.W) p.2)
          (fun i => (t p.1 i • y i : w721014 b M))
        Finset.univ).trans rfl
    _ = v089970 M.W (v110816 b t) (v431274 b M y) p :=
      (Fintype.sum_prod_type fun q : ι × n => v110816 b t p q • v431274 b M y q).symm.trans rfl

theorem w393891 {A B : Submodule 𝔽 (ι → w721014 b M)} : w451605 b M A ≤ w451605 b M B ↔
    A ≤ B :=
  ⟨fun h y hy => @h (v431274 b M y) hy, fun h _ hx => h hx⟩

theorem w656799 : w451605 b M (⊥ : Submodule 𝔽 (ι → w721014 b M)) = ⊥ := by
  ext x
  rw [w219356, Submodule.mem_bot, Submodule.mem_bot]
  refine ⟨fun h => funext fun p => congrFun (congrFun h p.1) p.2, ?_⟩
  rintro rfl
  rfl

theorem w699363 : w451605 b M (⊤ : Submodule 𝔽 (ι → w721014 b M)) = ⊤ :=
  eq_top_iff.2 fun _ _ => Submodule.mem_top

theorem w359430 (A B : Submodule 𝔽 (ι → w721014 b M)) :
    w451605 b M (A ⊓ B) = w451605 b M A ⊓ w451605 b M B := by
  ext x
  exact Iff.rfl

theorem w699898 (A B : Submodule 𝔽 (ι → w721014 b M)) :
    w451605 b M (A ⊔ B) = w451605 b M A ⊔ w451605 b M B := by
  ext x
  rw [w219356, Submodule.mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, e⟩
    exact ⟨v431274 b M y, hy, v431274 b M z, hz, congrArg (v431274 b M) e⟩
  · rintro ⟨u, hu, v, w573381, rfl⟩
    exact ⟨w290274 b M u, hu, w290274 b M v, w573381, rfl⟩

theorem w889488 [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽)
    (A : Submodule 𝔽 (ι → w721014 b M)) :
    w451605 b M (A.map (v089970 (w721014 b M) t)) =
        (w451605 b M A).map (v089970 M.W (v110816 b t)) := by
  ext x
  constructor
  · rintro ⟨y, hy, e⟩
    refine ⟨v431274 b M y, hy, ?_⟩
    rw [← w476477, e]
    rfl
  · rintro ⟨z, hz, rfl⟩
    exact ⟨w290274 b M z, hz, congrArg (w290274 b M) (w476477 b M t (w290274 b M z))⟩

theorem w645800 [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽)
    (B : Submodule 𝔽 (κ → w721014 b M)) :
    w451605 b M (B.comap (v089970 (w721014 b M) t)) =
        (w451605 b M B).comap (v089970 M.W (v110816 b t)) := by
  ext x
  have e := congrArg (w290274 b M) (w476477 b M t (w290274 b M x))
  exact iff_of_eq (congrArg (· ∈ B) e)

def w650614 [Fintype ι] [DecidableEq ι] (S : Submodule ℚ (ι × n → M.W))
    (hS : ∀ a : 𝔽, S.map (v089970 M.W (v110816 b (a • (1 : Matrix ι ι 𝔽)))) ≤ S) :
    Submodule 𝔽 (ι → w721014 b M) where
  carrier := {y | v431274 b M y ∈ S}
  add_mem' hy hz := S.add_mem hy hz
  zero_mem' := S.zero_mem
  smul_mem' a y hy := by
    have h := hS a ⟨_, hy, rfl⟩
    rw [← w476477, w744018, v834731] at h
    exact h

theorem w182504 [Fintype ι] [DecidableEq ι] (S : Submodule ℚ (ι × n → M.W))
    (hS : ∀ a : 𝔽, S.map (v089970 M.W (v110816 b (a • (1 : Matrix ι ι 𝔽)))) ≤ S) :
        w451605 b M (w650614 b M S hS) = S := by
  ext x
  exact Iff.rfl

theorem w627219 : w520108 𝔽 (w721014 b M) fun ι => {A | w451605 b M A ∈ M.D (ι × n)} where
  bot_mem ι _ := by
    change w451605 b M ⊥ ∈ M.D (ι × n)
    rw [w656799]
    exact M.bot_mem _
  inf_mem hA hB := by
    change w451605 b M _ ∈ M.D _
    rw [w359430]
    exact M.inf_mem hA hB
  sup_mem hA hB := by
    change w451605 b M _ ∈ M.D _
    rw [w699898]
    exact M.sup_mem hA hB
  map_mem t _ hA := by
    change w451605 b M _ ∈ M.D _
    rw [w889488]
    exact M.map_mem _ hA
  w570603 t _ hB := by
    change w451605 b M _ ∈ M.D _
    rw [w645800]
    exact M.w570603 _ hB

def w156804 : v747052.{0} 𝔽 := v747052.v376620 (w721014 b M) (fun ι => {A | w451605 b M A ∈ M.D (ι × n)})
    (w627219 b M)

def w474394 (A : (w156804 b M).Sub ι) : M.Sub (ι × n) := ⟨w451605 b M A.1, A.2⟩

variable [Fintype ι] [Fintype κ]

theorem w835624 {A B : (w156804 b M).Sub ι} : w474394 b M A ≤ w474394 b M B ↔
    A ≤ B :=
  w393891 b M

theorem w627078 : Monotone (w474394 b M (ι := ι)) :=
  fun _ _ h => (w835624 b M).2 h

theorem w580799 (A B : (w156804 b M).Sub ι) :
    w474394 b M (A ⊔ B) = w474394 b M A ⊔ w474394 b M B :=
        Subtype.ext (w699898 b M A.1 B.1)

theorem w651209 (A B : (w156804 b M).Sub ι) :
    w474394 b M (A ⊓ B) = w474394 b M A ⊓ w474394 b M B :=
        Subtype.ext (w359430 b M A.1 B.1)

theorem w277729 : w474394 b M (⊥ : (w156804 b M).Sub ι) = ⊥ :=
  Subtype.ext (w656799 b M)

theorem w299834 : w474394 b M (⊤ : (w156804 b M).Sub ι) = ⊤ :=
  Subtype.ext (w699363 b M)

theorem w550516 (t : Matrix κ ι 𝔽) (A : (w156804 b M).Sub ι) :
    w474394 b M (A.map t) = (w474394 b M A).map (v110816 b t) :=
        Subtype.ext (w889488 b M t A.1)

theorem w624525 (t : Matrix κ ι 𝔽) (B : (w156804 b M).Sub κ) :
    w474394 b M (B.v663963 t) = (w474394 b M B).v663963 (v110816 b t) :=
        Subtype.ext (w645800 b M t B.1)

theorem w477175 [DecidableEq ι] (A : Submodule 𝔽 (ι → w721014 b M)) (a : 𝔽) :
    (w451605 b M A).map (v089970 M.W (v110816 b (a • (1 : Matrix ι ι 𝔽)))) ≤ w451605 b M A := by
  rw [← w889488]
  refine (w393891 b M).2 ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [w744018, v834731]
  exact A.smul_mem a hy

theorem w792633 [DecidableEq ι] (A : (w156804 b M).Sub ι) (a : 𝔽) :
    (w474394 b M A).map (v110816 b (a • (1 : Matrix ι ι 𝔽))) ≤ w474394 b M A :=
  w477175 b M A.1 a

theorem w417207 [DecidableEq ι] (S : M.Sub (ι × n))
    (hS : ∀ a : 𝔽, S.map (v110816 b (a • (1 : Matrix ι ι 𝔽))) ≤ S) : ∃ S', w474394 b M S' = S :=
  ⟨⟨w650614 b M S.1 hS, Eq.mpr (congrArg (· ∈ M.D (ι × n)) (w182504 b M S.1 hS)) S.2⟩,
    Subtype.ext (w182504 b M S.1 hS)⟩

theorem w317990 {r : Matrix ι ι ℚ} {A : ℕ → M.Sub ι} {B : M.Sub ι}
    (hA : ∀ k, (A k).map r ≤ A k)
    (hB : Tendsto (fun k => M.rel (A k) B + M.rel B (A k)) atTop (𝓝 0)) : B.map r ≤ B := by
  refine M.strict (le_zero_iff.1 (ge_of_tendsto' hB fun k => (M.w668624 _ (A k) B).trans ?_))
  rw [add_comm, ← M.tow924590.w899563 (B.map r), M.rel_map]
  exact add_le_add le_rfl (M.tow924590.w895721 B fun x hx => hA k ⟨x, hx, rfl⟩)

theorem w288633 {A : ℕ → (w156804 b M).Sub ι} {B : M.Sub (ι × n)}
    (hB : Tendsto (fun k => M.rel (w474394 b M (A k)) B + M.rel B (w474394 b M (A k))) atTop
        (𝓝 0)) :
    ∃ B', w474394 b M B' = B := by
  classical
  exact w417207 b M B fun a =>
      w317990 M (fun k => w792633 b M (A k) a) hB
variable (n) in
omit [DecidableEq n] in
theorem w344164 : (Fintype.card n : ℝ≥0∞)⁻¹ ≠ 0 :=
  ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)

include b in
omit [DecidableEq n] in
theorem w452860 : (Fintype.card n : ℝ≥0∞)⁻¹ ≠ ∞ := by
  have := b.index_nonempty
  exact ENNReal.inv_ne_top.2 (by exact_mod_cast Fintype.card_ne_zero)

variable (n) in
omit [DecidableEq n] in
theorem v660265 {f : ℕ → ℝ≥0∞} (h : (⨆ k, (Fintype.card n : ℝ≥0∞)⁻¹ * f k) ≠ ∞) :
    (⨆ k, f k) ≠ ∞ := by
  rw [← ENNReal.mul_iSup] at h
  exact fun e => h (by rw [e, ENNReal.mul_top (w344164 n)])

def w131605 (A B : (w156804 b M).Sub ι) : ℝ≥0∞ :=
  (Fintype.card n : ℝ≥0∞)⁻¹ * M.rel (w474394 b M A) (w474394 b M B)

omit [Fintype ι] [Fintype κ] in
theorem w066950 : w433160 (w156804 b M) fun A B => w131605 b M A B where
  w644840 h := by rw [w131605, M.w644840 ((w835624 b M).2 h), mul_zero]
  w961613 A B := by rw [w131605, w131605, w651209, M.w961613]
  rel_add h h' := by
    rw [w131605, w131605, w131605,
        M.rel_add ((w835624 b M).2 h) ((w835624 b M).2 h'),
      mul_add]
  rel_map t A B := by rw [w131605, w131605, w580799, w550516, w624525,
                        M.rel_map]

def w183418 : w924590.{0} 𝔽 := w924590.v376620 (w156804 b M) (fun A B => w131605 b M A B)
    (w066950 b M)

omit [Fintype ι] [Fintype κ] in
theorem w444403 : w788805 (w183418 b M) where
  strict h := (w835624 b M).1 (M.strict
      ((mul_eq_zero.1 h).resolve_left (w344164 n)))
  complete :=
    { up := fun A mono fin => by
        obtain ⟨B, hB0, hB⟩ := M.complete.up (fun k => w474394 b M (A k))
            ((w627078 b M).comp mono)
          (v660265 n (f := fun k => M.rel (w474394 b M (A k)) (w474394 b M (A 0))) fin)
        obtain ⟨B', rfl⟩ := w288633 b M (A := A) (B := B)
            (by simpa only [hB0, zero_add] using hB)
        have lim := ENNReal.Tendsto.const_mul hB (Or.inr (w452860 b))
        rw [mul_zero] at lim
        exact ⟨B', fun k => (congrArg _ (hB0 k)).trans (mul_zero _), lim⟩
      down := fun A anti fin => by
        obtain ⟨B, hB0, hB⟩ := M.complete.down (fun k => w474394 b M (A k))
          ((w627078 b M).comp_antitone anti)
          (v660265 n (f := fun k => M.rel (w474394 b M (A 0)) (w474394 b M (A k))) fin)
        obtain ⟨B', rfl⟩ := w288633 b M (A := A) (B := B)
            (by simpa only [hB0, add_zero] using hB)
        have lim := ENNReal.Tendsto.const_mul hB (Or.inr (w452860 b))
        rw [mul_zero] at lim
        exact ⟨B', fun k => (congrArg _ (hB0 k)).trans (mul_zero _), lim⟩ }
  fin := ENNReal.mul_ne_top (w452860 b) (w322504.w306537 _ _)

def w496528 : w322504.{0} 𝔽 := w322504.v376620 (w183418 b M) (w444403 b M)

omit [Fintype κ] in
theorem w533615 (S : (w496528 b M).Sub ι) :
    w322504.w553964 (w474394 b M S) = Fintype.card n * w322504.w553964 S := by
  have := b.index_nonempty
  change _ = _ * ((Fintype.card n : ℝ≥0∞)⁻¹ * M.rel (w474394 b M S) (w474394 b M ⊥)).toReal
  rw [w277729, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
  rfl

def w300639 : w558936 b M (w496528 b M) where
  e _ _ :=
    { toFun := w474394 b M
      map_sup' := w580799 b M
      map_inf' := w651209 b M
      map_top' := w299834 b M
      map_bot' := w277729 b M }
  w553964 S := w533615 b M S
  map t S := w550516 b M t S
  comap t S := w624525 b M t S
  w069986 S hS := w417207 b M S hS

end w150210

open w150210 in
theorem w970749 : w578047 :=
  fun _ _ _ _ _ _ b M => ⟨w496528 b M, ⟨w300639 b M⟩⟩

end w439130.w906888
