import P.M49019

section

open w403962.v724242
namespace w595962

open Matrix NumberField CategoryTheory AlgebraicGeometry

abbrev w200342 : Type := ∀ N : ℕ+, ZMod N

abbrev v589840 (g : ℕ) : Type := Fin g ⊕ Fin g

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {G : Type} [Group G]

structure w223412 (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (k : ℕ) : Prop where
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  exponent : ∃ E' : Matrix κ κ ℤ, E' * E = k • 1

def w071226 (j : Matrix κ κ ℝ) (d : ℕ) : Prop :=
  ∀ φ : w731685 j →+ ℤ, ∃ b : w731685 j, ∀ a : w731685 j, (a * b : Matrix κ κ ℤ).trace = d * φ a

def v551114 (j j' : Matrix κ κ ℝ) (a : Matrix κ κ ℤ) : Prop := a.map (↑) * j = j' * a.map (↑)

def w290905 (r r' : Matrix κ κ w200342) (a a' : Matrix κ κ ℤ) : Prop :=
  r' * a.map (↑) = a'.map (↑) * r

def w403993 (r : Matrix κ κ w200342) (c : w200342) (E E' : Matrix κ κ ℤ) : Prop :=
  rᵀ * E'.map (↑) * r = c • E.map (↑)

def w130651 (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ w200342) (χ : G →* w200342)
    (E : Matrix κ κ ℤ) : Prop :=
  (∀ s, ∃ E' : Matrix κ κ ℤ, E'ᵀ = -E' ∧ (jᵀ * E'.map ((↑) : ℤ → ℝ)).PosDef ∧
    w403993 (ρ s) (χ s) E E') ∧
    ∀ s, (ρ s).map (· 16) = 1 → χ s 16 = 1 → w403993 (ρ s) (χ s) E E

end

def w063272 {K : w158202} (χ : w115993 K →* w200342) : Prop :=
  ∀ (s : w115993 K) (N : ℕ+) (ζ : w687479), ζ ^ (N : ℕ) = 1 → s.1 ζ = ζ ^ (χ s N).val

structure w683817 {K : w158202} (A : w440208 K) (e : w687479 →+* ℂ) (g : ℕ) where
  w667821 : A.X.left.Opens
  parameter : Fin g → Γ(A.X.left, w667821)
  exp : (Fin g → ℂ) →+ w511088 A (e.comp (algebraMap K w687479))
  period : Matrix (Fin g) (v589840 g) ℂ
  complex : Matrix (v589840 g) (v589840 g) ℝ
  torsion : (v589840 g → ℚ) →+ w620177 A
  law : w115993 K →* Matrix (v589840 g) (v589840 g) w200342
  dim_eq : w752377 A = g
  w930496 : w573454 parameter exp
  w154870 : w836993 period complex
  kernel : ∀ z, exp z = 0 ↔ ∃ m : v589840 g → ℤ, z = period *ᵥ fun i => (m i : ℂ)
  map_torsion : ∀ q, w511088.w560990 A e rfl (torsion q) = exp (period *ᵥ fun i => (q i : ℂ))
  w151986 : ∀ (s : w115993 K) (N : ℕ+) (m m' : v589840 g → ℤ),
    s • torsion (fun i => m i / N) = torsion (fun i => m' i / N) ↔
      (law s).map (· N) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N)

def w506796 : Prop :=
  ∀ (K : w158202) [NumberField K], (∃ χ : w115993 K →* w200342, w063272 χ) ∧
  ∀ (A : w440208 K) (e : w687479 →+* ℂ), Nonempty (w683817 A e (w752377 A)) ∧
    ∀ g (F : w683817 A e g) (N : ℕ+),
    ∃ Z : Finset w687479, ∀ s : w115993 K, (∀ z ∈ Z, s.1 z = z) → (F.law s).map (· N) = 1

def v314152 : Prop :=
  ∀ (K : w158202) [NumberField K] (A B : w440208 K) (e : w687479 →+* ℂ) (g : ℕ)
  (F : w683817 A e g)
  (F' : w683817 B e g) (a : Matrix (v589840 g) (v589840 g) ℤ), v551114 F.complex F'.complex a →
    (∀ s, ∃ a', v551114 F.complex F'.complex a' ∧ w290905 (F.law s) (F'.law s) a a') ∧
      (IsUnit a → (∀ s, w290905 (F.law s) (F'.law s) a a) →
        ∃ (f : A.X ≅ B.X) (φ : w620177 A →+ w620177 B),
        (∀ P, (φ P).w361092 = P.w361092 ≫ f.hom) ∧ ∀ q,
          φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q))

def w637974 : Prop :=
  ∀ (K : w158202) [NumberField K] (A : w440208 K) (e : w687479 →+* ℂ) (g : ℕ)
  (F : w683817 A e g) χ,
  w063272 χ → ∀ E k, w223412 F.complex E k → w130651 F.complex F.law χ E

def w002739 : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  [Fintype G] (j : Matrix κ κ ℝ) (α : G →* RingAut (w731685 j)) (E : G → Matrix κ κ ℤ) (t : ℕ),
    Fintype.card κ ≤ t →
  Fintype.card G ≤ t → w071226 j t.factorial → (∀ s, w223412 j (E s) t.factorial) →
  (∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) →
  (∀ γ s u (a b : w731685 j), E u * b = (a : Matrix κ κ ℤ)ᵀ * E s →
    E (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * E (γ * s)) →
  ∃ (r : ℕ) (y : Fin r → w731685 j),
    w223412 j (∑ k, ∑ s, (α s (y k) : Matrix κ κ ℤ)ᵀ * E s * α s (y k)) (H t).factorial

def v434344 : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ w200342) (χ : G →* w200342) (E : Matrix κ κ ℤ) (t : ℕ),
  Fintype.card κ ≤ t → w071226 j t.factorial → w223412 j E t.factorial →
    w130651 j ρ χ E →
  (∀ s a, v551114 j j a → ∃ a', v551114 j j a' ∧ w290905 (ρ s) (ρ s) a a') →
  ∃ E', w223412 j E' (H t).factorial ∧ ∀ s, w403993 (ρ s) (χ s) E' E'

end w595962

end

section

open w403962.v724242 w403962.w732699
namespace w595962

open Matrix NumberField

def w418149 (b n : ℕ) (P : ∀ {K : w158202} {A : w440208 K} {e g},
    w683817 A e g → Prop) : Prop :=
  ∀ (K : w158202) [NumberField K] (A : w440208 K) (e : w687479 →+* ℂ) (g : ℕ)
    (F : w683817 A e g),
    Module.finrank ℚ K ≤ b → g ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : w745039 K) (E : w758628 w), n < E.p → w145920 A w) → P F

def w041200 {g : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin g) (Fin g) ℂ) (k : ℕ) : Prop :=
  w021954 Ω ∧
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ v610481 Ω) ∧ ∀ z ∈ v610481 Ω,
    k • N *ᵥ z ∈ Λ

end w595962

end

section

open w403962.w864268 w403962.v227629 w403962.w732699
namespace w595962

open Matrix CategoryTheory

section
open AlgebraicGeometry

variable {K : w982096} {A B : w667230 K} {e : w456366 →+* ℂ} {U : A.X.left.Opens}
    {U' : B.X.left.Opens}
  {t : Fin (w997497 A) → Γ(A.X.left, U)} {t' : Fin (w997497 B) → Γ(B.X.left, U')}
  {u : (Fin (w997497 A) → ℂ) →+ w552837.w967473 A e} {u' : (Fin (w997497 B) →
    ℂ) →+ w552837.w967473 B e}

theorem w035832 {φ : w316265 A →+ w316265 B} (h : w480440 φ)
    (x : w420814 (U := U) t u)
    (x' : w420814 (U := U') t' u') :
      ∃ T : Matrix _ _ ℂ, ∀ z, w736953 h e rfl rfl (u z) = u' (T *ᵥ z) :=
  let ⟨_, k⟩ := w552837.w421622 h ⟨U, t, fun σ =>
    w214854 _ _ _ _ _ σ _ x⟩
    ⟨U', t', fun σ => w214854 _ _ _ _ _ σ _ x'⟩
  ⟨_, k e _ _ rfl rfl u u' x x'⟩

theorem w420026 {V} {s : Fin (w997497 A) →
    _} {v : _ →+ w552837.w967473 A e} (x : w420814 (U := U) t u)
    (y : w420814 (U := V) s v) : ∃ T : Matrix _ _ ℂ, ∀ z, u z = v (T *ᵥ z) := by
  refine (w035832 (w096549 A) x y).imp fun T h z =>
    Eq.trans (w765524.ext ?_) (h z)
  have : w552870 (w096549 A) = Limits.pullback.fst _ _ := w307366
    ((w782563 _).trans Limits.pullback.condition.symm) fun P =>
      (w487887 _ P).trans (w057494 _ _ _).symm
  change _ = w795208 e rfl (u z) ≫ w552870 (w096549 A)
  rw [this, w057494]

theorem w302840 [NumberField K] (x : w420814 (U := U) t u)
    (x' : w420814 (U := U') t' u')
    {T : Matrix (Fin (w997497 B)) (Fin (w997497 A)) ℂ} (k : ∀ z, u z = 0 →
      u' (T *ᵥ z) = 0) : ∃ φ : w316265 A →+ w316265 B,
      w480440 φ ∧ ∀ P z, w765524.w560990 A e rfl P = u z →
        w765524.w560990 B e rfl (φ P) = u' (T *ᵥ z) := by
  obtain ⟨ε, hε⟩ := w418408.w587706 e
  obtain ⟨_, _, X, _, b⟩ := w552837.w799215 A hε rfl
  obtain ⟨_, _, Y, _, b'⟩ := w552837.w799215 B hε rfl
  obtain ⟨j, r, -⟩ := b.w464246
  obtain ⟨j', r', -⟩ := b'.w464246
  obtain ⟨_, _, v, N, y, -, hj⟩ := r.exp
  obtain ⟨_, _, v', N', y', N₀, hj'⟩ := r'.exp
  obtain ⟨J, w513829⟩ := w420026 y x
  obtain ⟨J', hJ'⟩ := w420026 x' y'
  obtain ⟨f, hf⟩ : ∃ f : w552837.w967473 A e →+ w552837.w967473 B e, ∀ z,
    f (u z) = u' (T *ᵥ z) :=
    ⟨_, u.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv x.surj)
      ⟨u'.comp T.mulVecLin.toAddMonoidHom, k⟩⟩
  obtain ⟨φ, a, c⟩ :=
    w552837.w181650 f fun σ s =>
    r.w362885 r' Y.w457948 (N := N'⁻¹ * (J' * (T * (J * N)))) (fun a a' q => by
    rw [hj, w513829, hf, hJ', hj', q, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      mul_nonsing_inv_cancel_left _ _ (Ne.isUnit N₀), Matrix.mul_assoc, Matrix.mul_assoc]) s
  exact ⟨φ, a, fun P z h => by rw [c, h, hf]⟩

theorem w136485 {φ ψ : w316265 A →+ w316265 B} (h : w480440 φ)
    (k : w480440 ψ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = ψ P) : φ = ψ :=
  add_neg_eq_zero.1 (w552837.w028156 (h.add k.v480196) fun P p =>
    add_neg_eq_zero.2 (z P p))

end

variable {g : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {P P' : Matrix (Fin g) κ ℂ}
    {j j' : Matrix κ κ ℝ}

omit [DecidableEq κ] in
private theorem w229515 (M : Matrix κ κ ℝ) (x : κ → ℝ) :
    (M.map ((↑) : ℝ → ℂ) *ᵥ fun i => (x i : ℂ)) = fun i => ((M *ᵥ x) i : ℂ) := by
  funext i
  simp [mulVec, dotProduct]

theorem w072622 (p : w836993 P j) (p' : w836993 P' j') {a : Matrix κ κ ℤ} :
    v551114 j j' a ↔ ∃ T : Matrix (Fin g) (Fin g) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  have cast : a.map ((↑) : ℤ → ℂ) = (a.map ((↑) : ℤ → ℝ)).map Complex.ofReal := by
    ext
    simp
  have mul : ∀ M N : Matrix κ κ ℝ, (M * N).map ((↑) : ℝ →
    ℂ) = M.map Complex.ofReal * N.map Complex.ofReal := fun M N =>
    Matrix.map_mul (f := Complex.ofRealHom)
  rw [v551114, cast]
  generalize a.map ((↑) : ℤ → ℝ) = c
  refine ⟨fun h => ?_, fun ⟨T, h⟩ => Matrix.ext_iff_mulVec.2 fun x => p'.2.1 ?_⟩
  · have key : ∀ x : κ → ℂ, P *ᵥ x = 0 → (P' * c.map Complex.ofReal) *ᵥ x = 0 := fun x hx => by
      have split : ∀ Q : Matrix (Fin g) κ ℂ, Q * j.map Complex.ofReal = Complex.I • Q →
          Q *ᵥ x = Q *ᵥ fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) :=
            fun Q q => by
        have : (fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) : κ → ℂ) =
            (fun i => ((x i).re : ℂ)) + j.map Complex.ofReal *ᵥ fun i => ((x i).im : ℂ) := by
          rw [w229515]
          funext i
          simp
        rw [this, mulVec_add, mulVec_mulVec, q, smul_mulVec, ← mulVec_smul, ← mulVec_add]
        congr 1
        funext i
        simp [mul_comm Complex.I]
      rw [split _ (by
        rw [Matrix.mul_assoc, ← mul, h, mul, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul]),
        p.2.1 (a₂ := 0) (((split P p.1).symm.trans hx).trans (mulVec_zero P).symm)]
      exact mulVec_zero _
    choose R hR using fun k : Fin g => p.2.2 (Pi.single k 1)
    have right : P * (of fun i k => (R k i : ℂ)) = 1 := by
      ext i k
      exact (congrFun (hR k) i).trans (by simp [Pi.single_apply, one_apply])
    refine ⟨P' * c.map Complex.ofReal * of fun i k => (R k i : ℂ), Matrix.ext_iff_mulVec.2 fun x =>
      sub_eq_zero.1 ?_⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec _ (P' * _), ← mulVec_sub]
    exact key _ (by rw [mulVec_sub, mulVec_mulVec, right, one_mulVec, sub_self])
  · simp only [← w229515, mulVec_mulVec]
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mul, mul,
      ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← h, p'.1, Matrix.smul_mul, ← h, Matrix.mul_assoc, p.1, Matrix.mul_smul]

end w595962

end

section

open w403962.w864268 w403962.v724242
namespace w595962

open Matrix CategoryTheory

variable {K : w158202} {A B : w440208 K} {e : w687479 →+* ℂ} {g g' : ℕ}

abbrev w633309 (φ : w620177 A →+ w620177 B) : Prop :=
  w480440 (A := w552837.w209709 A) (B := w552837.w209709 B) φ

private theorem v439727 :
    Function.Injective (w511088.w560990 A e rfl : w620177 A →+ _) :=
    w973172 (w552837.w209709 A) e rfl

namespace w683817

private theorem w227578 (F : w683817 A e g) (F' : w683817 B e g')
    {φ : w620177 A →+ w620177 B}
    (h : w633309 φ) : ∃ T : Matrix _ _ ℂ, ∀ P z, w511088.w560990 A e rfl P = F.exp z →
      w511088.w560990 B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  obtain ⟨T, k⟩ :=
    w035832 (A := w552837.w209709 A) (B := w552837.w209709 B) (e := e)
    (t := F.parameter) (t' := F'.parameter)
    (u := F.exp) (u' := F'.exp) h ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩
    ⟨F'.w930496.1, F'.w930496.2, F'.w930496.3, F'.w930496.4⟩
  exact ⟨T, fun P z p => (w757386 h rfl rfl P).symm.trans ((congrArg _ p).trans (k z))⟩

private theorem w364122 [NumberField K] (F : w683817 A e g) (F' : w683817 B e g')
    {T : Matrix _ _ ℂ}
    (k : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
      ∃ φ : w620177 A →+ w620177 B, w633309 φ ∧
      ∀ P z, w511088.w560990 A e rfl P = F.exp z →
        w511088.w560990 B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  exact w302840 (A := w552837.w209709 A) (B := w552837.w209709 B) (u := F.exp) (u' :=
    F'.exp)
    ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩ ⟨F'.w930496.1, F'.w930496.2, F'.w930496.3, F'.w930496.4⟩ k

variable (F : w683817 A e g) (F' : w683817 B e g) {a a' : Matrix (v589840 g) (v589840 g) ℤ}
    {φ φ' : w620177 A →+ w620177 B}

def w433431 (φ : w620177 A →+ w620177 B) (a : Matrix (v589840 g) (v589840 g) ℤ) : Prop :=
  ∀ q, φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q)

private theorem w044188 {T : Matrix _ _ ℂ} (h : T * F.period = F'.period * a.map ((↑) : ℤ → ℂ))
    (k : ∀ P z, w511088.w560990 A e rfl P = F.exp z →
      w511088.w560990 B e rfl (φ P) = F'.exp (T *ᵥ z)) : w433431 F F' φ a :=
  fun q => v439727 (e := e) (by
    rw [k _ _ (F.map_torsion q), F'.map_torsion, mulVec_mulVec, h, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct])

theorem w546581 [NumberField K] (h : v551114 F.complex F'.complex a) :
    ∃ φ, w633309 φ ∧ w433431 F F' φ a := by
  obtain ⟨T, hT⟩ := (w072622 F.w154870 F'.w154870).1 h
  obtain ⟨φ, p, k⟩ := w364122 F F' (T := T) fun z hz => by
    obtain ⟨m, rfl⟩ := (F.kernel z).1 hz
    refine (F'.kernel _).2 ⟨a *ᵥ m, ?_⟩
    rw [mulVec_mulVec, hT, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  exact ⟨φ, p, w044188 F F' hT k⟩

theorem w228207 (h : w633309 φ) :
    ∃ a, v551114 F.complex F'.complex a ∧ w433431 F F' φ a := by
  obtain ⟨T, k⟩ := w227578 F F' h
  choose c hc using fun l : v589840 g => (F'.kernel _).1 ((k 0 _ ((map_zero _).trans
    ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩).symm)).symm.trans (by rw [map_zero, map_zero]))
  have hT : T * F.period = F'.period * (of fun i l => c l i).map ((↑) : ℤ → ℂ) := by
    ext i l
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i
  exact ⟨_, (w072622 F.w154870 F'.w154870).2 ⟨T, hT⟩, w044188 F F' hT k⟩

theorem w405378 {P : w620177 A} (h : IsOfFinAddOrder P) :
    ∃ (N : ℕ+) (m : v589840 g → ℤ), F.torsion (fun i => m i / N) = P := by
  obtain ⟨n, n₀, hn⟩ := h.exists_nsmul_eq_zero
  obtain ⟨z, hz⟩ := F.w930496.surj (w511088.w560990 A e rfl P)
  obtain ⟨m, hm⟩ := (F.kernel (n • z)).1 (by rw [map_nsmul, hz, ← map_nsmul, hn, map_zero])
  refine ⟨⟨n, n₀⟩, m,
    v439727 (e := e) ((F.map_torsion _).trans ((congrArg F.exp ?_).trans hz))⟩
  refine nsmul_right_injective n₀.ne' (Eq.trans ?_ hm.symm)
  beta_reduce
  rw [← mulVec_smul]
  congr 1
  funext i
  simp [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 n₀.ne' : (n : ℂ) ≠ 0)]

variable {F F'}

theorem w951574 (h : w433431 F F' φ a) (h' : w433431 F F' φ' a') (s : w115993 K) :
    w290905 (F.law s) (F'.law s) a a' ↔ ∀ (N : ℕ+) (m : v589840 g → ℤ),
      s • φ (F.torsion fun i => m i / N) = φ' (s • F.torsion fun i => m i / N) := by
  have div : ∀ (c : Matrix (v589840 g) (v589840 g) ℤ) (N : ℚ) (m : v589840 g → ℤ),
      (c.map ((↑) : ℤ → ℚ) *ᵥ fun i => (m i : ℚ) / N) = fun i => ((c *ᵥ m) i : ℚ) / N :=
        fun c N m => by
    funext i
    simp [mulVec, dotProduct, add_div, Finset.sum_div, mul_div_assoc]
  have cast : ∀ (c : Matrix (v589840 g) (v589840 g) ℤ) (N : ℕ+) (m : v589840 g → ℤ),
    (fun i => ((c *ᵥ m) i : ZMod N)) =
      (c.map ((↑) : ℤ → w200342)).map (· N) *ᵥ fun i => (m i : ZMod N) := fun c N m => by
    funext i
    simp [mulVec, dotProduct]
  have mul : ∀ (N : ℕ+) (x y : Matrix (v589840 g) (v589840 g) w200342),
    (x * y).map (· N) = x.map (· N) * y.map (· N) :=
    fun N x y => Matrix.map_mul (f := Pi.evalRingHom (fun N : ℕ+ => ZMod N) N)
  have key : ∀ (N : ℕ+) (m : v589840 g → ℤ), s • φ (F.torsion fun i =>
    m i / N) = φ' (s • F.torsion fun i => m i / N) ↔
      (F'.law s * a.map ((↑) : ℤ → w200342)).map (· N) *ᵥ (fun i => (m i : ZMod N)) =
        (a'.map ((↑) : ℤ → w200342) * F.law s).map (· N) *ᵥ fun i => (m i : ZMod N) :=
          fun N m => by
    choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i =>
      (m i : ZMod N)) i)
    rw [(F.w151986 s N m n).2 (funext hn).symm, h, h', div, div, F'.w151986, cast, cast,
      funext hn, mul,
      mul, mulVec_mulVec, ← mulVec_mulVec _ _ ((F.law s).map _)]
  simp only [key]
  refine ⟨fun k N m => by rw [show _ = _ from k], fun k => Matrix.ext fun i l => funext fun N => ?_⟩
  simpa [mulVec, dotProduct, Pi.single_apply] using congrFun (k N (Pi.single l 1)) i

private theorem v378741 {b : Matrix (v589840 g) (v589840 g) ℤ} {ψ : w620177 B →+ w620177 A}
    (p : w633309 φ)
    (q : w633309 ψ) (h : w433431 F F' φ a) (k : w433431 F' F ψ b) (one : b * a = 1)
      (P : w620177 A) :
    ψ (φ P) = P :=
  DFunLike.congr_fun (w136485 (q.comp p) (w096549 _) fun P t => by
    obtain ⟨N, m, rfl⟩ := F.w405378 t
    change ψ (φ _) = _
    rw [h, k, mulVec_mulVec, show b.map ((↑) : ℤ → ℚ) * a.map (↑) = (b * a).map (↑) from
      (Matrix.map_mul (f := Int.castRingHom ℚ)).symm, one,
        Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl) P

end w683817

open w683817 in
theorem w842965 : v314152 := by
  intro K _ A B e g F F' a linear
  obtain ⟨φ, p, h⟩ := F.w546581 F' linear
  refine ⟨fun s => ?_, fun unit fixed => ?_⟩
  · obtain ⟨a', l', h'⟩ := F.w228207 F' (w765547 p s)
    exact ⟨a', l', (w951574 h h' s).2 fun N m =>
      congrArg (s • φ ·) (inv_smul_smul s _).symm⟩
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  have mul : ∀ x y : Matrix (v589840 g) (v589840 g) ℤ, x * y = 1 → x.map ((↑) : ℤ → ℝ) * y.map (↑) = 1 :=
    fun x y k =>
    (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans
      (k ▸ Matrix.map_one _ Int.cast_zero Int.cast_one)
  obtain ⟨ψ, q, k⟩ := F'.w546581 F (a := b) (by
    rw [v551114, ← Matrix.mul_one (_ * F'.complex), ← mul a b right, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ F'.complex, ← show _ = _ from linear, ← Matrix.mul_assoc, mul b a left,
        Matrix.one_mul])
  have smul : ∀ (s : w115993 K) P, φ (s • P) = s • φ P := fun s P => by
    have := w136485 (w765547 p s⁻¹) p fun P t => by
      obtain ⟨N, m, rfl⟩ := F.w405378 t
      change s⁻¹ • φ (s⁻¹⁻¹ • _) = φ _
      rw [inv_inv, ← (w951574 h h s).1 (fixed s), inv_smul_smul]
    have : s⁻¹ • φ (s⁻¹⁻¹ • P) = φ P := DFunLike.congr_fun this P
    rw [← this, inv_inv, smul_inv_smul]
  have one := v378741 p q h k left
  have two := v378741 q p k h right
  have w687812 : ∀ (s : w115993 K) P, ψ (s • P) = s • ψ P :=
    fun s P => by rw [← two P, ← smul, one, one]
  obtain ⟨f, hf⟩ :=
    w656545 (A := w552837.w209709 A) (B := w552837.w209709 B) (φ := φ) ⟨p, smul⟩
  obtain ⟨f', hf'⟩ :=
    w656545 (A := w552837.w209709 B) (B := w552837.w209709 A) (φ := ψ) ⟨q, w687812⟩
  refine ⟨⟨f, f', w682004 (A := w552837.w209709 A) (B := w552837.w209709 A) fun P =>
    ?_,
    w682004 (A := w552837.w209709 B) (B := w552837.w209709 B) fun P => ?_⟩, φ, hf,
      h⟩
  · rw [← Category.assoc, ← hf, ← hf', Category.comp_id]
    exact congrArg _ (one P)
  · rw [← Category.assoc, ← hf', ← hf, Category.comp_id]
    exact congrArg _ (two P)

end w595962

end
