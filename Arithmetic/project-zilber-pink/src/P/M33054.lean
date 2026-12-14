import P.M66699
import P.M80590
import P.M37063

set_option autoImplicit false
noncomputable section
namespace w581521.N.w931005
open Matrix Complex Filter Topology w581521.L
open NormedSpace (exp)
variable (D : w063846)

scoped instance w797567 : LieRing (w295602 D.n ℝ) where
  toAddCommGroup := Pi.addCommGroup
  bracket x y := ad D.L ℝ x *ᵥ y
  add_lie x y z := (congrArg (· *ᵥ z) (w512220 x y)).trans (add_mulVec _ _ _)
  lie_add _ _ _ := mulVec_add _ _ _
  lie_self := w567354
  leibniz_lie := v511422
scoped instance la : LieAlgebra ℝ (w295602 D.n ℝ) where
  toModule := Pi.Function.module (Fin D.n) ℝ ℝ
  lie_smul _ _ _ := mulVec_smul _ _ _
def w374330 : w295602 D.n ℝ →ₗ[ℝ] w295602 D.n ℝ →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ (fun x y => x ⬝ᵥ w825663 D.L ℝ *ᵥ y)
  (fun _ _ _ => add_dotProduct _ _ _) (fun _ _ _ => smul_dotProduct _ _ _)
  (fun _ _ _ => by simp only [mulVec_add, dotProduct_add]) fun _ _ _ => by simp only [mulVec_smul, dotProduct_smul]
def v401834 (y : w295602 D.n ℝ) : w295602 D.n ℝ →ₗ[ℝ] w295602 D.n ℝ := (w178655 D.L y).mulVecLin
def w790841 (Z : w295602 D.n ℝ) : w295602 D.n ℝ →ₗ[ℝ] w295602 D.n ℝ := (exp (ad D.L ℝ Z)).mulVecLin
abbrev w271337 : Prop := A.v441415 (w374330 D) (v401834 D) (w790841 D) D.X (fun y _ e => w693728 D y e) fun Y => D.w062698 (I • v337716 Y)
def w687699 (φ : ℝ →ₗ[ℚ] ℚ) : w295602 D.n ℝ →+ w295602 D.n ℝ := .mk' (fun x => w729349 (φ ∘ x)) fun x y => funext fun i => by simp [w729349]
variable {D}
def w582664 (S : Submodule ℝ (w295602 D.n ℝ)) : w508236 D.n := (S.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _)

theorem w058698 {S : Submodule ℝ (w295602 D.n ℝ)} (h : A.w283858 (w687699 D) S) : w398963 (w582664 S) = S :=
  le_antisymm (w934931.2 fun _ => id) fun x m => w990276.2 fun φ => h φ x m
theorem w022064 : ∃ φ, A.w816339 (w687699 D) φ := by
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  refine ⟨φ, fun S x h => (w934931 (U := w582664 S)).2 (fun _ => id) (w990276.2 h), fun φ ψ u x => ?_,
    fun ψ u => congrArg w729349 (funext fun i => LinearMap.congr_fun e (ψ (u i)))⟩
  show w729349 (φ ∘ (ad D.L ℝ (w729349 (ψ ∘ u)) *ᵥ x)) = ad D.L ℝ (w729349 (ψ ∘ u)) *ᵥ w729349 (φ ∘ x)
  rw [w412362, w691207, w717446]

theorem w128473 (y u v : w295602 D.n ℝ) : A.w553413 (w374330 D) (v401834 D y) u v = u ⬝ᵥ D.w569409 y *ᵥ v := by
  rw [w063846.w569409, neg_mulVec, dotProduct_neg, ← mulVec_mulVec]
  rfl
theorem w094945 {y : w295602 D.n ℝ} (h : y ∈ w715738 D.L) : A.w111766 (w374330 D) (v401834 D y) where
  tr x z := (w891079 x z).trans ((trace_toLin'_eq _).symm.trans
    (congrArg _ (LinearMap.ext fun v => (mulVec_mulVec v _ _).symm)))
  sq := v594492 h
  lie := (w582246 h.1).w059037
  iso x z := by
    show (w178655 D.L y *ᵥ x) ⬝ᵥ w825663 D.L ℝ *ᵥ z = x ⬝ᵥ w825663 D.L ℝ *ᵥ w178655 D.L y *ᵥ z
    rw [← vecMul_transpose _ x, ← dotProduct_mulVec, mulVec_mulVec, w220697 h, mulVec_mulVec]
  pos x n := neg_pos.1 (((w396750 h).dotProduct_mulVec_pos n).trans_eq (w128473 y x x).symm)

theorem w144029 (Z x : w295602 D.n ℝ) : SemiconjBy ((exp (ad D.L ℝ Z)).map ofReal) (D.w046811 x) (D.w046811 (exp (ad D.L ℝ Z) *ᵥ x)) := by
  rw [w063846.w046811, w063846.w046811, w108612, w108612]
  exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (w206903 Z x)).trans
    (Matrix.map_mul (f := ofRealHom)))
theorem w601178 {g : w427199 D.n ℂ} {x y : w295602 D.n ℝ} (h : w165337 D g x y) (Z : w295602 D.n ℝ) :
    w165337 D ((exp (ad D.L ℝ Z)).map ofReal * g) x (exp (ad D.L ℝ Z) *ᵥ y) :=
  ⟨w421469 Z h.1, (w298448 (w915505 (w421469 Z h.1))).2 (by
    rw [w801708, ← mulVec_mulVec, ← mulVec_sub, mulVec_mulVec, ← (w144029 Z y).eq, ← mulVec_mulVec, (w298448 (w915505 h.1)).1 h.2,
      mulVec_smul])⟩

theorem w646030 (sp : w701412) {y : w295602 D.n ℝ} (h : y ∈ D.X) : A.w806778 (w374330 D) (v401834 D y) y fun _ e => w693728 D y e := by
  refine ⟨w094945 (w915505 h), w805931, fun _ => w203036 (w915505 h), fun H m => ?_⟩
  obtain ⟨r, e, l, a, b, o, k⟩ := sp D y h H ((w925571 (w915505 h)).2 m)
  refine ⟨r, e, fun i => l i / 2, fun _ _ u => div_lt_div_of_pos_right (a u) two_pos, fun i => ⟨half_pos (b i).1, (b i).2⟩, o,
    ⟨fun i j => (o.w067924 i j).1, fun i j => (o.w067924 i j).2, o.w433116, fun i => (smul_lie _ _ _).trans
      ((congrArg ((-4 : ℝ) • ·) (o.sl2 i)).trans ?_)⟩, k.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  · exact (smul_smul _ _ _).trans (congrArg (· • e i) (by norm_num))
  · exact (congrArg (· • w059037 D ℝ (e i) (w456816 D y *ᵥ e i)) (by ring)).trans (smul_smul (l i / 2) (-4 : ℝ) _).symm

theorem w754151 (Z Y x y : w295602 D.n ℝ) (h : D.w062698 (I • v337716 Y) x y) : D.w062698 (I • v337716 (w790841 D Z Y)) (w790841 D Z x) (w790841 D Z y) := by
  have s : SemiconjBy ((exp (ad D.L ℝ Z)).map ofReal) (ad D.L ℂ (I • v337716 Y)) (ad D.L ℂ (I • v337716 (w790841 D Z Y))) := by
    rw [w758509, w758509]
    exact (w144029 Z Y).smul_right I
  have s' : SemiconjBy _ (D.e2 (I • v337716 Y)) (D.e2 (I • v337716 (w790841 D Z Y))) :=
    ((SemiconjBy.one_right _).add_right s).add_right ((s.pow_right 2).smul_right _)
  have := w601178 (g := D.e2 (I • v337716 Y)) h Z
  rw [s'.eq, w165337, ← mulVec_mulVec, ← w801708 _ x] at this
  exact this

theorem w293545 (sp : w701412) (s2 : w310994) (tr : w033972) (ev : w216394) (lt : LT) : w271337 D where
  w646030 _ := w646030 sp
  w456816 y v := by
    show w178655 D.L y *ᵥ v = v + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v
    rw [w178655, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
  wt y h _ e o m x n k := (s2 D _ e y h o m x n k).imp_right fun a i => (a i).1
  w066701 y h _ e t o := tr D _ e t y h o
  lie Z := (w206903 Z).w059037
  iso Z x y := by
    show (exp (ad D.L ℝ Z) *ᵥ x) ⬝ᵥ w825663 D.L ℝ *ᵥ exp (ad D.L ℝ Z) *ᵥ y = x ⬝ᵥ w825663 D.L ℝ *ᵥ y
    rw [← vecMul_transpose _ x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, (w206903 Z).w825663 (w755093 _)]
  mem Z _ := w421469 Z
  inv Z v := by
    show exp (ad D.L ℝ Z) *ᵥ exp (ad D.L ℝ (-Z)) *ᵥ v = v
    rw [mulVec_mulVec, w846479, w755093, one_mulVec]
  w648953 _ := (ev.1 _ _).1
  w457624 _ := (ev.1 _ _).2.1
  cont _ := (ev.2 D).1.matrix_mulVec continuous_const
  w754151 := w754151
  cl := (w062206 D.mem).2
  lt S h := (lt D S h).imp_left fun k y m O o => by
    obtain ⟨ε, a, b⟩ := Metric.mem_nhds_iff.1 o
    exact (k y m ε a).mono fun x ⟨Z, u, v, w⟩ => ⟨Z, u, b (mem_ball_zero_iff.2 v), w⟩

theorem v040221 (s2 : w810138.w649985) (P : w473129 D.n) {c : ℝ} (c0 : 0 < c) : ∃ (bs : Module.Basis (Fin D.n) ℝ (w295602 D.n ℝ))
    (χ : w295602 D.n ℝ → Option (Fin D.n) → ℝ) (C : ℝ), (∀ φ x i, bs.repr x i = 0 → bs.repr (w687699 D φ x) i = 0) ∧
    (∀ y, χ y none = 1) ∧ ∀ y, D.v035323 P c y → ((∀ i, 0 < χ y i) ∧
      (∀ i, c * A.w553413 (w374330 D) (v401834 D y) (bs i) (bs i) ≤ χ y (some i)) ∧
      ∀ x i, c * (χ y (some i) * bs.repr x i ^ 2) ≤ A.w553413 (w374330 D) (v401834 D y) x x) ∧ ∀ v (t ν : ℝ), 0 < t →
        A.w553413 (w374330 D) (v401834 D y) v v ≤ ν → (∀ i, t * χ y (some i) < 1 → A.w553413 (w374330 D) (v401834 D y) (bs i) v = 0) →
          ∀ i, bs.repr v i ^ 2 ≤ C * ν * t := by
  obtain ⟨C, hC⟩ := s2 (Fin D.n) c c0
  obtain ⟨bs, w747348, w583709⟩ : ∃ bs : Module.Basis (Fin D.n) ℝ (w295602 D.n ℝ), (∀ x i, bs.repr x i = (w656176 ℝ P⁻¹ *ᵥ x) i) ∧
      ∀ i, bs i = w656176 ℝ P *ᵥ Pi.single i 1 := ⟨.ofEquivFun (toLin'OfInv (w619373 P).1 (w619373 P).2), fun _ _ => rfl,
    fun i => congrFun (Module.Basis.coe_ofEquivFun _) i⟩
  choose! χ hχ using fun y (h : D.v035323 P c y) => h.2
  refine ⟨bs, fun y o => o.elim 1 (χ y), C, fun φ x i h => ?_, fun _ => rfl, fun y h => ?_⟩
  · have e : w656176 ℝ P⁻¹ = w343542 (w656176 ℚ P⁻¹) := Matrix.ext fun i j => (Rat.cast_intCast _).symm
    rw [w747348, e] at h ⊢
    refine (congrFun ((w506176 _ _).trans (congrArg w729349 (w717446 φ _ x).symm)) i).trans ?_
    rw [w729349, Function.comp_apply, h, map_zero, Rat.cast_zero]
  have w := hχ y h
  have k : ∀ a v, A.w553413 (w374330 D) (v401834 D y) (w656176 ℝ P *ᵥ a) v = a ⬝ᵥ ((w656176 ℝ P)ᵀ * D.w569409 y * w656176 ℝ P) *ᵥ w656176 ℝ P⁻¹ *ᵥ v := fun a v => by
    rw [w128473, mulVec_mulVec, mul_assoc, (w619373 P).1, mul_one, ← vecMul_transpose _ a, ← dotProduct_mulVec, mulVec_mulVec]
  have w456038 := fun v => k (w656176 ℝ P⁻¹ *ᵥ v) v
  simp only [mulVec_mulVec _ (w656176 ℝ P), (w619373 P).1, one_mulVec] at w456038
  simp only [w747348, w583709]
  refine ⟨⟨fun o => o.rec one_pos w.2.1, fun i => le_trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (le_abs_self _)) c0.le)
    (w.2.2.1 i i), fun x i => le_trans (mul_le_mul_of_nonneg_left ?_ c0.le) ((w.2.2.2 _).trans_eq (w456038 x).symm)⟩,
    fun v t ν t0 a b => hC _ _ _ t ν w t0 ((w456038 v).ge.trans a) fun i u => ?_⟩
  · rw [k, mulVec_mulVec _ (w656176 ℝ P⁻¹), (w619373 P).2, one_mulVec, single_dotProduct, one_mul, mulVec_single_one]
    rfl
  · exact Finset.single_le_sum (f := fun i => χ y i * (w656176 ℝ P⁻¹ *ᵥ x) i ^ 2)
      (fun j _ => mul_nonneg (w.2.1 j).le (sq_nonneg _)) (Finset.mem_univ i)
  · have := b i u
    rwa [k, single_dotProduct, one_mul] at this

end w581521.N.w931005
