import P.M23094
import P.M62294

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w002806
open Matrix Finset w581521.L w581521.Top.U
open W (w039537 w093127 w137743 v699051 w748115)
open E.w344946 (v325187 w327887 w112261 w413334 w155052 w144121)
variable {F : Type} [Field F] [NumberField F] {n m k : ℕ} {ε : w427199 n F} {P : Matrix (Fin n) (Fin m) F}
abbrev w205635 (F : Type) [Field F] [NumberField F] : F →ₗ[ℚ] ℚ := Algebra.trace ℚ F
theorem v869812 {A B : Matrix (Fin n) (Fin m) F} (h : ∀ f : F, (f • A).map (w205635 F) = (f • B).map (w205635 F)) : A = B := Matrix.ext fun i j =>
  sub_eq_zero.1 ((traceForm_nondegenerate ℚ F).1 _ fun f => by
    rw [Algebra.traceForm_apply, mul_comm, mul_sub, map_sub, sub_eq_zero]; exact congrFun₂ (h f) i j)
variable (P) in
def w287700 : Subalgebra ℚ (w427199 n F × w427199 m ℚ) := ((w731930 P).restrictScalars ℚ).comap ((AlgHom.id ℚ _).prodMap (w626589 F))
theorem w072722 {A B} : (A, B) ∈ w287700 P ↔ P * w246276 F B = A * P := .rfl
theorem w034225 (τ : F →+* ℝ) {A B} (h : (A, B) ∈ w287700 P) : P.map τ * w093127 B = A.map τ * P.map τ := by
  rw [← Matrix.map_mul, ← w072722.1 h, Matrix.map_mul, w582862]; rfl
variable (P) in
def w357546 (ψ : w427199 n ℚ) : w427199 m ℚ := (Pᵀ * w246276 F ψ * P).map (w205635 F)
theorem v179057 {ψ : w427199 n ℚ} {A B A' B'} (h : (A, B) ∈ w287700 P) (h' : (A', B') ∈ w287700 P) (e : Aᵀ * w246276 F ψ = w246276 F ψ * A') :
    Bᵀ * w357546 P ψ = w357546 P ψ * B' := by
  rw [w357546, ← w272220, ← w763502, Matrix.mul_assoc _ P, w072722.1 h', ← Matrix.mul_assoc (_ * _), Matrix.mul_assoc _ _ A', ← e, ← Matrix.mul_assoc Pᵀ,
    ← transpose_mul, ← w072722.1 h, transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]; rfl
theorem w182955 {κ : Type} [Fintype κ] {τ : κ → F →+* ℝ} (h : ∀ x, (w205635 F x : ℝ) = ∑ i, τ i x) (ψ : w427199 n ℚ) :
    w093127 (w357546 P ψ) = ∑ i, (P.map (τ i))ᵀ * w093127 ψ * P.map (τ i) := Matrix.ext fun a b => (h _).trans (by
  rw [Matrix.sum_apply]
  exact sum_congr rfl fun i _ => by rw [show w093127 ψ = _ from (w582862 (τ i) ψ).symm, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]; rfl)
variable (ε P) in
structure w915273 : Prop where
  fix : ε * P = P
  inj : ∀ x, P *ᵥ w972854 F x = 0 → x = 0
  w069986 : ∀ w, ∃ x, P *ᵥ w972854 F x = ε *ᵥ w
namespace w915273
variable (h : w915273 ε P)
include h
theorem w115801 {x y : w295602 m ℚ} (e : P *ᵥ w972854 F x = P *ᵥ w972854 F y) : x = y := sub_eq_zero.1 (h.inj _ (by rw [w144121, mulVec_sub, e, sub_self]))
theorem w376731 {A B : Matrix (Fin m) (Fin k) ℚ} (e : P * w246276 F A = P * w246276 F B) : A = B :=
  ext_iff_mulVec.2 fun v => h.w115801 (by rw [← w172034, ← w172034, mulVec_mulVec, mulVec_mulVec, e])
theorem w268028 (A : Matrix (Fin n) (Fin k) F) : ∃ B : Matrix (Fin m) (Fin k) ℚ, P * w246276 F B = ε * A := by
  choose x hx using fun j => h.w069986 fun i => A i j
  exact ⟨of fun a j => x j a, Matrix.ext fun i j => congrFun (hx j) i⟩
theorem w215329 {A B : w427199 n F} (e : A * P = B * P) : A * ε = B * ε := by
  obtain ⟨C, c⟩ := h.w268028 (1 : w427199 n F)
  rw [← mul_one ε, ← c, ← Matrix.mul_assoc, e, Matrix.mul_assoc]
theorem v011996 : ε * ε = ε := (h.w215329 (h.fix.trans (Matrix.one_mul P).symm)).trans (one_mul ε)
theorem ex {A : w427199 n F} (c : Commute A ε) : ∃ B, (A, B) ∈ w287700 P :=
  (h.w268028 (A * P)).imp fun _ e => w072722.2 (e.trans (by rw [← Matrix.mul_assoc, ← c.eq, Matrix.mul_assoc, h.fix]))
variable {A A' : w427199 n F} {B B' : w427199 m ℚ}
theorem w145165 (a : (A, B) ∈ w287700 P) (b : (A', B') ∈ w287700 P) (e : A = A') : B = B' := h.w376731 ((w072722.1 a).trans (e ▸ (w072722.1 b).symm))
theorem w067924 (a : (A, B) ∈ w287700 P) (b : (A', B') ∈ w287700 P) (e : Commute A A') : B * B' = B' * B := h.w145165 (w052607 a b) (w052607 b a) e
theorem w072517 (a : (A, B) ∈ w287700 P) (b : (A', B') ∈ w287700 P) (c : A * ε = A) (c' : Commute A' ε) (e : B * B' = B' * B) : A * A' = A' * A := by
  have := h.w215329 ((w072722.1 (w052607 a b :)).symm.trans ((congrArg (P * w246276 F ·) e).trans (w072722.1 (w052607 b a :))))
  rwa [mul_assoc, c'.eq, ← mul_assoc, c, mul_assoc, c] at this
theorem v159054 (e : (A, B) ∈ w287700 P) : B.trace = w205635 F (A * ε).trace := by
  let T : w295602 m ℚ →ₗ[ℚ] w295602 n F := P.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ F).compLeft (Fin m)
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h.inj)
  have s : ∀ x, S (P *ᵥ w972854 F x) = x := LinearMap.congr_fun hS
  have : toLin' B = (S ∘ₗ ε.mulVecLin.restrictScalars ℚ) ∘ₗ (A.mulVecLin.restrictScalars ℚ ∘ₗ T) := LinearMap.ext fun x => by
    change B *ᵥ x = S (ε *ᵥ A *ᵥ P *ᵥ w972854 F x)
    rw [mulVec_mulVec _ A, ← w072722.1 e, ← mulVec_mulVec, mulVec_mulVec _ ε, h.fix, w172034, s]
  rw [← trace_toLin'_eq, this, LinearMap.trace_comp_comm', ← E.w344946.w602206]
  refine congrArg _ (LinearMap.ext fun w => ?_)
  change A *ᵥ P *ᵥ w972854 F (S (ε *ᵥ w)) = (A * ε) *ᵥ w
  obtain ⟨x, hx⟩ := h.w069986 w
  rw [← hx, s, hx, mulVec_mulVec]
theorem v757872 {ψ : w427199 n ℚ} (s : εᵀ * w246276 F ψ = w246276 F ψ * ε) {C : Matrix (Fin m) (Fin n) ℚ} {f : F} (e : P * w246276 F C = f • ε) :
    (f • (w246276 F ψ * P)).map (w205635 F) = Cᵀ * w357546 P ψ := by
  rw [w357546, ← w272220, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show w246276 F Cᵀ = (w246276 F C)ᵀ from rfl, ← transpose_mul, e, transpose_smul,
    Matrix.smul_mul, Matrix.smul_mul, s, Matrix.mul_assoc, h.fix]
theorem det {ψ : w427199 n ℚ} (s : εᵀ * w246276 F ψ = w246276 F ψ * ε) (d : ψ.det ≠ 0) : (w357546 P ψ).det ≠ 0 := fun z => by
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 z
  have : w246276 F ψ * P * w246276 F (replicateCol (Fin 1) x) = 0 := v869812 fun f => by
    obtain ⟨C, c⟩ := h.w268028 (f • 1 : w427199 n F)
    rw [← Matrix.smul_mul, w763502, h.v757872 s (c.trans (by rw [mul_smul_comm, mul_one])), Matrix.mul_assoc, ← replicateCol_mulVec, e]
    simp
  refine x0 (h.inj x (mulVec_injective_of_isUnit (((isUnit_iff_isUnit_det ψ).2 d.isUnit).map (w626589 F)) ?_))
  rw [mulVec_mulVec, mulVec_zero]
  exact funext fun i => congrFun₂ this i 0
theorem v105279 {c : w427199 m ℚ} (o : ∀ f : F, ∃ Ω, (f • 1, Ω) ∈ w287700 P ∧ c * Ω = Ω * c) : ∃ C, (C, c) ∈ w287700 P ∧ C * ε = C := by
  obtain ⟨C, e⟩ := h.w268028 (1 : w427199 n F)
  rw [mul_one] at e
  have : ∀ w, ∃ x, P *ᵥ w972854 F x = ε *ᵥ w ∧ (P * w246276 F (c * C)) *ᵥ w = P *ᵥ w972854 F (c *ᵥ x) := fun w => w566004 (W :=
    { carrier := {w | ∃ x, P *ᵥ w972854 F x = ε *ᵥ w ∧ (P * w246276 F (c * C)) *ᵥ w = P *ᵥ w972854 F (c *ᵥ x)}
      add_mem' := fun ⟨x, a, b⟩ ⟨y, a', b'⟩ => ⟨x + y, by
        simp only [mulVec_add, show ∀ x y : w295602 m ℚ, w972854 F (x + y) = w972854 F x + w972854 F y from fun _ _ => funext fun _ => Rat.cast_add _ _, a, b, a', b',
          and_self]⟩
      zero_mem' := ⟨0, by simp [show w972854 F (0 : w295602 m ℚ) = 0 from funext fun _ => Rat.cast_zero]⟩
      smul_mem' := fun f w ⟨x, a, b⟩ => let ⟨Ω, u, v⟩ := o f; ⟨Ω *ᵥ x, by
        rw [mulVec_mulVec _ c, v, ← mulVec_mulVec _ Ω, mulVec_smul, mulVec_smul, ← a, b, ← w172034 Ω, ← w172034 Ω, mulVec_mulVec, mulVec_mulVec,
          w072722.1 u]
        simp [smul_mulVec]⟩ }) fun φ => ⟨C *ᵥ (φ ∘ w), by rw [← w172034, mulVec_mulVec, e]; rfl, by
      rw [mulVec_mulVec _ c, ← w172034, mulVec_mulVec]; rfl⟩
  have k : P * w246276 F c = P * w246276 F (c * C) * P := Matrix.ext fun i j => by
    obtain ⟨x, a, b⟩ := this (P *ᵥ w972854 F (Pi.single j 1))
    rw [mulVec_mulVec, h.fix] at a
    rw [h.w115801 a, ← w172034, mulVec_mulVec, mulVec_mulVec, E.w344946.w480835, mulVec_single_one, mulVec_single_one] at b
    exact (congrFun b i).symm
  exact ⟨_, w072722.2 k, by rw [← e, ← Matrix.mul_assoc, ← k, w675402, Matrix.mul_assoc]⟩
end w915273
structure w141995 (D₀ D : w063846) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (ω : F →+* w427199 D.n ℚ) (ε : w427199 D₀.n F) (G : Matrix (Fin D₀.n) (Fin D.n) F) :
    Prop where
  w481399 : ∀ c, c ∈ w137743 D ↔ ∃ x, ω x = c
  g : w915273 ε G
  c : ε ∈ v325187 D₀.L F
  i : G * w246276 F ι = ε
  o : ∀ f, G * w246276 F (ω f) = f • G
  l : w949582 D.L D₀.L G
variable {D₀ D : w063846} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ} {ω : F →+* w427199 D.n ℚ}
theorem w065420 (s₀ : v699051 D₀) (b : w748115 D₀ D ι N X) (h : ∀ c, c ∈ w137743 D ↔ ∃ x, ω x = c) : ∃ ε G, w141995 D₀ D ι ω ε G := by
  have c : ∀ f, ω f ∈ w137743 D := fun f => (h _).2 ⟨f, rfl⟩
  have u := (w084195 (R := ℚ) D₀.mem).isUnit
  obtain ⟨M, hM⟩ : ∃ M, w825663 D₀.L ℚ * M = ιᵀ * w825663 D.L ℚ := ⟨_, mul_nonsing_inv_cancel_left _ _ u⟩
  obtain ⟨H, hH⟩ : ∃ H : Matrix _ _ F, ∀ f : F, (f • H).map (w205635 F) = M * ω f := ⟨of fun i j =>
    ((Algebra.traceForm ℚ F).toDual (traceForm_nondegenerate ℚ F)).symm ((entryAddMonoidHom ℚ i j).comp
      ((addMonoidHomMulLeft M).comp ω.toAddMonoidHom)).toRatLinearMap, fun f => Matrix.ext fun i j =>
      (congrArg (w205635 F) (mul_comm _ _)).trans (LinearMap.BilinForm.apply_toDual_symm_apply (hB := traceForm_nondegenerate ℚ F) _ f)⟩
  have ho : ∀ f, H * w246276 F (ω f) = f • H := fun f => v869812 fun g => by
    rw [← Matrix.smul_mul, w763502, smul_smul, hH, hH, map_mul, Matrix.mul_assoc]
  have w731930 : ∀ A₀ A A₀' A', ι * A₀' = A' * ι → A₀'ᵀ * w825663 D₀.L ℚ = w825663 D₀.L ℚ * A₀ → A'ᵀ * w825663 D.L ℚ = w825663 D.L ℚ * A →
      (∀ f, ω f * A = A * ω f) → H * w246276 F A = w246276 F A₀ * H := fun A₀ A A₀' A' e e₀ e₁ k => v869812 fun f => by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, w763502, w272220, hH, Matrix.mul_assoc, k, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← nonsing_inv_mul_cancel_left _ (M * A) u, ← Matrix.mul_assoc _ M, hM, Matrix.mul_assoc ιᵀ, ← e₁, ← Matrix.mul_assoc ιᵀ, ← transpose_mul, ← e,
      transpose_mul, Matrix.mul_assoc A₀'ᵀ, ← hM, ← Matrix.mul_assoc A₀'ᵀ, e₀, Matrix.mul_assoc _ A₀, nonsing_inv_mul_cancel_left _ _ u]
  have ha : ∀ x, H * w246276 F (ad D.L ℚ (ι *ᵥ x)) = w246276 F (ad D₀.L ℚ x) * H := fun x => w731930 _ _ (-_) (-_)
    (by rw [Matrix.mul_neg, Matrix.neg_mul, b.2.2.1 x]) (by rw [transpose_neg, neg_mul, w003932, neg_neg])
    (by rw [transpose_neg, neg_mul, w003932, neg_neg]) fun f => c f _
  have hi : ∀ x, H *ᵥ w972854 F x = 0 → x = 0 := fun x e => eq_zero_of_mulVec_eq_zero (w084195 D.mem) (dotProduct_eq_zero _ fun v =>
    w708367.gen b (P := LinearMap.ker (dotProductBilin ℚ ℚ (w825663 D.L ℚ *ᵥ x))) (fun w m y => by
      obtain ⟨f, rfl⟩ := (h w).1 m
      have : (M * ω f) *ᵥ x = 0 := funext fun i => by
        simpa [← hH, mulVec, dotProduct, w972854, mul_sum, mul_comm _ ((x _ : ℚ) : F), mul_left_comm f, pm, mul_comm (x _)] using
          congrArg (fun v => w205635 F (f * v i)) e
      refine (dotProduct_comm (w825663 D.L ℚ *ᵥ x) _).trans ?_
      rw [ mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, transpose_mul, Matrix.mul_assoc,
        (w708367.v276023 m).w825663, ← Matrix.mul_assoc, ← hM, Matrix.mul_assoc, ← mulVec_mulVec, this, mulVec_zero, dotProduct_zero]) v)
  have i0 : H * w246276 F ι ≠ 0 := fun e => (w708367.w951349 s₀).ne' (by
    rw [← b.2.1, show ι = 0 from ext_iff_mulVec.2 fun x => (hi _ (by rw [← w172034, mulVec_mulVec, e, zero_mulVec])).trans (zero_mulVec _).symm,
      rank_zero])
  have h0 : H ≠ 0 := fun e => i0 (by rw [e, Matrix.zero_mul])
  have : ∀ a ∈ v325187 D₀.L ℚ, ∃ f : F, w246276 F a * H = f • H := fun a m => by
    obtain ⟨w, m', e⟩ := w708367.w810760 s₀ b (w327887.1 m)
    obtain ⟨f, rfl⟩ := (h w).1 m'
    exact ⟨f, (w731930 _ _ _ _ e (w708367.v276023 (w327887.1 m)).w825663 (w708367.v276023 m').w825663 fun g => by rw [← map_mul, mul_comm, map_mul]).symm.trans (ho f)⟩
  choose! j hj using this
  obtain ⟨ε, e1, e2, w694113, w033666, w574061⟩ := E.w344946.v252668 s₀ j (smul_left_injective F h0 ((hj 1 (one_mem _)).symm.trans (by simp [w568596])))
    fun a p a' q => ⟨smul_left_injective F h0 ((hj _ (add_mem p q)).symm.trans (by
      rw [w138751, map_add, Matrix.add_mul, ← w138751, ← w138751, hj a p, hj a' q]; exact (add_smul _ _ _).symm)),
      smul_left_injective F h0 ((hj _ (mul_mem p q)).symm.trans (by
        rw [w675402, Matrix.mul_assoc, hj a' q, Matrix.mul_smul, hj a p, smul_smul, mul_comm]))⟩
  have fx : ε * H = H := by
    obtain ⟨t, a, b⟩ := w663472 (X := ε) {
      carrier := {X | ∃ t : F, X * H = t • H ∧ X * ε = t • ε}
      add_mem' := fun ⟨t, a, b⟩ ⟨s, a', b'⟩ => ⟨t + s, by simp only [Matrix.add_mul, add_smul, a, b, a', b', and_self]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun f _ ⟨t, a, b⟩ => ⟨f * t, by simp only [Matrix.smul_mul, smul_smul, a, b, and_self]⟩ } fun φ =>
      have := w327887.2 (w831059 φ e1); ⟨_, hj _ this, w033666 _ this⟩
    rw [a, smul_left_injective F w694113 (b.symm.trans (e2.trans (one_smul F ε).symm)), one_smul]
  have c1 : H * w246276 F ι ∈ v325187 D₀.L F := E.w344946.w062211 fun x => by
    rw [Matrix.mul_assoc, ← w675402, b.2.2.1, w675402, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  obtain ⟨t, ht⟩ := w574061 _ c1
  rw [w155052 D₀.mem c1 e1, ← Matrix.mul_assoc, fx] at ht
  have t0 : t ≠ 0 := fun e => i0 (by rw [ht, e, zero_smul])
  have g1 : t⁻¹ • H * w246276 F ι = ε := by rw [Matrix.smul_mul, ht, inv_smul_smul₀ t0]
  have g2 : ∀ f, t⁻¹ • H * w246276 F (ω f) = f • t⁻¹ • H := fun f => by rw [Matrix.smul_mul, ho, smul_comm]
  have w731638 : ε * t⁻¹ • H = t⁻¹ • H := by rw [Matrix.mul_smul, fx]
  have w969539 : ∀ x, t⁻¹ • H * w246276 F (ad D.L ℚ (ι *ᵥ x)) = w246276 F (ad D₀.L ℚ x) * t⁻¹ • H := fun x => by rw [Matrix.smul_mul, Matrix.mul_smul, ha]
  have w120277 : ∀ x, (t⁻¹ • H) *ᵥ w972854 F x = 0 → x = 0 := fun x e => hi x ((smul_eq_zero.1 ((smul_mulVec _ _ _).symm.trans e)).resolve_left
    (inv_ne_zero t0))
  generalize t⁻¹ • H = G at g1 g2 w731638 w969539 w120277
  let W : Submodule F (w295602 D.n F) := LinearMap.eqLocus (mulLinearMap F G ∘ₗ w447472 D.L F)
    ((mulLinearMap F).flip G ∘ₗ w447472 D₀.L F ∘ₗ G.mulVecLin)
  refine ⟨ε, G, h, ⟨w731638, w120277, fun w => w566004 (W :=
    { carrier := {w | ∃ x, G *ᵥ w972854 F x = ε *ᵥ w}
      add_mem' := fun ⟨x, a⟩ ⟨y, a'⟩ => ⟨x + y, by rw [mulVec_add, ← a, ← a', ← mulVec_add]; exact congrArg _ (funext fun _ => Rat.cast_add _ _)⟩
      zero_mem' := ⟨0, by simp [show w972854 F (0 : w295602 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero]⟩
      smul_mem' := fun f w ⟨x, a⟩ => ⟨ω f *ᵥ x, by rw [← w172034, mulVec_mulVec, g2, smul_mulVec, a, mulVec_smul]⟩ }) fun φ =>
    ⟨ι *ᵥ (φ ∘ w), by rw [← w172034, mulVec_mulVec, g1]; rfl⟩⟩, e1, g1, g2, fun x => w566004 (W := W) fun φ => w708367.gen b
      (P := (W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ F).compLeft _)) (fun w m y => ?_) (φ ∘ x)⟩
  obtain ⟨f, rfl⟩ := (h w).1 m
  change G * ad D.L F (w972854 F _) = ad D₀.L F (G *ᵥ w972854 F _) * G
  rw [w824640, (w708367.v276023 m).ad, w675402, ← Matrix.mul_assoc, g2, Matrix.smul_mul, w969539, ← w172034, ← w172034, mulVec_mulVec, mulVec_mulVec, g2,
    Matrix.smul_mul, g1, smul_mulVec, w758509, w112261 e1, w327887.1 e1, Matrix.smul_mul, Matrix.mul_assoc, w731638, w824640]
variable {ε : w427199 D₀.n F} {G : Matrix (Fin D₀.n) (Fin D.n) F} (g : w141995 D₀ D ι ω ε G)
include g
theorem w141995.v062926 (x) : ε *ᵥ G *ᵥ x = G *ᵥ x := by rw [mulVec_mulVec, g.g.fix]
theorem w141995.v407895 (f) : (f • 1, ω f) ∈ w287700 G := w072722.2 ((g.o f).trans (by simp))
theorem w141995.w825663 : w825663 D.L ℚ = w357546 G (w825663 D₀.L ℚ) := Matrix.ext fun i j => by
  have k := fun i => (w072722 (A := ad D₀.L F (G *ᵥ Pi.single i 1))).2 (by rw [← g.l, ← w824640, E.w344946.w480835])
  have := g.g.v159054 (w052607 (k i) (k j))
  rw [← w891079, mul_assoc, ← w327887.1 g.c, ← w112261 g.c, g.v062926, ← w891079, ← vecMul_transpose G (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec] at this
  rw [w357546, show w246276 F (w581521.w825663 D₀.L ℚ) = w581521.w825663 D₀.L F from Matrix.ext fun _ _ => Rat.cast_intCast _]
  simpa using this
variable (b : w748115 D₀ D ι N X)
include b
theorem w141995.w731930 {t₀ t} (e : t * ι = ι * t₀) (c : ∀ w ∈ w137743 D, w * t = t * w) (c₀ : ∀ w ∈ w137743 D₀, w * t₀ = t₀ * w) :
    (w246276 F t₀, t) ∈ w287700 G ∧ Commute (w246276 F t₀) ε := by
  have k : Commute (w246276 F t₀) ε := w663472 (LinearMap.eqLocus (.mulLeft F (w246276 F t₀)) (.mulRight F (w246276 F t₀))) fun φ =>
    Commute.map (c₀ _ (w831059 φ g.c)).symm (w626589 F)
  obtain ⟨t', h⟩ := g.g.ex k
  refine ⟨w708367.v584265 b (fun w m => ?_) c (g.g.w376731 ?_) ▸ h, k⟩
  · obtain ⟨f, rfl⟩ := (g.w481399 w).1 m
    exact g.g.w067924 (g.v407895 f) h ((Commute.one_left _).smul_left f)
  · rw [e, w675402, w675402, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w072722.1 h, Matrix.mul_assoc, g.i, k.eq]
variable (s₀ : v699051 D₀)
include s₀
theorem w141995.v879376 {c} (m : c ∈ w137743 D₀) : ∃ f, ι * c = ω f * ι ∧ ε * w246276 F c = f • ε := by
  obtain ⟨w, m', e⟩ := w708367.w810760 s₀ b m
  obtain ⟨f, rfl⟩ := (g.w481399 w).1 m'
  exact ⟨f, e, by rw [← g.i, Matrix.mul_assoc, ← w675402, e, w675402, ← Matrix.mul_assoc, g.o, Matrix.smul_mul]⟩
theorem w141995.v075571 (s : v699051 D) : (D₀.n : ℚ) • ε.map (w205635 F) = (D.n : ℚ) • 1 := sub_eq_zero.1 (E.w344946.v253188 s₀ (sub_mem
    (Subalgebra.smul_mem _ (w327887.2 (w831059 _ g.c)) _) (Subalgebra.smul_mem _ (one_mem _) _)) fun c m => by
  obtain ⟨f, e, k⟩ := g.v879376 b s₀ (w327887.1 m)
  have t := w708367.w058865 s₀ s b (A₀ := w343542 c) (A := w343542 (ω f)) (by rw [← w932100, ← e, w932100]) fun P p => p.v473848 (w708367.w234448 ((g.w481399 _).2 ⟨f, rfl⟩))
  have q : ∀ {n} (A : w427199 n ℚ), (w343542 A).trace = A.trace := fun A => (AddMonoidHom.map_trace (Rat.castHom ℝ) A).symm
  rw [q, q, g.g.v159054 (g.v407895 f), smul_mul_assoc, one_mul, ← k, AddMonoidHom.map_trace (w205635 F), w763502] at t
  rw [sub_mul, trace_sub, smul_mul_assoc, smul_mul_assoc, one_mul, trace_smul, trace_smul, sub_eq_zero]
  exact_mod_cast t)

end w581521.w569026.w002806
