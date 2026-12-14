import P.M14432
import P.M16882

section

open w403962.v724242 w403962.w732699
namespace w595962

open Matrix NumberField

variable {κ : Type} [Fintype κ] {g : ℕ}

noncomputable def w841060 (Ω : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin (g * 4)) ((Fin g ⊕ Fin g) × Fin 4) ℂ :=
  (blockDiagonal fun _ : Fin 4 => w382696 Ω).submatrix finProdFinEquiv.symm id

def w232148 (P : Matrix (Fin g) κ ℂ) (W : Matrix (Fin g) (Fin g) ℂ) : Prop := w021954 W ∧
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ z, z ∈ v610481 W ↔ ∃ m : κ → ℤ,
    N *ᵥ z = P *ᵥ fun i => (m i : ℂ)

end w595962

end

section

open w403962 w403962.w864268 w403962.v724242 w403962.v227629 w403962.w732699 w403962.w814108
namespace w595962

open Matrix NumberField Module

theorem w370119 {h : ℕ} (Ω : Matrix (Fin h) (Fin h) ℂ) (v) :
    v ∈ v610481 (w102873 Ω) ↔ ∃ m : _ → ℤ, v = w841060 Ω *ᵥ fun i => (m i : ℂ) := by
  let s : Fin (h * 4) ≃ Fin h × Fin 4 := finProdFinEquiv.symm
  let c := (s.sumCongr s).trans (Equiv.sumProdDistrib _ _ _).symm
  have e : fromCols (w102873 Ω) 1 = (w841060 Ω).submatrix id c := by
    ext a b
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective a
    rcases b with b | b <;> obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective b <;>
      simp [c, s, w102873, w393395, w841060, blockDiagonal_apply, blockDiagonal'_apply,
        one_apply, ← ite_and,
        and_comm, -finProdFinEquiv_symm_apply]
  refine (c.arrowCongr (Equiv.refl ℤ)).exists_congr fun m => ?_
  change (fromCols (w102873 Ω) 1 *ᵥ fun i => (m i : ℂ)) = v ↔ _
  rw [e, submatrix_mulVec_equiv, eq_comm]
  rfl

end w595962

end

section

open w403962.v724242
namespace w595962

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ}
    {N t k g : ℕ}

theorem w687449.mono (h : w687449 j E t) (le : t ≤ k) : w687449 j E k := by
  intro T hT
  obtain ⟨n, hn, h⟩ := h T hT
  refine ⟨n, hn, AddSubgroup.closure_mono (fun S hS => ?_) h⟩
  exact ⟨hS.1, hS.2.trans (by exact_mod_cast le)⟩

end w595962

end

section

open w403962.v724242 w403962.v050459 w403962.w732699
namespace w595962

open Matrix Module Height NumberField

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {g M H : ℕ}
  {P : Matrix (Fin g) κ ℂ}

omit [DecidableEq κ] in
theorem w836993.v547014 (h : w836993 P j) : Fintype.card κ = Fintype.card (Fin g ⊕ Fin g) := by
  let f : (κ → ℝ) →ₗ[ℝ] Fin g → ℂ :=
    P.mulVecLin.restrictScalars ℝ ∘ₗ Complex.ofRealAm.toLinearMap.compLeft κ
  simpa [finrank_pi_fintype, mul_two] using (LinearEquiv.ofBijective f h.2).finrank_eq

theorem w836993.w450085 (h : w836993 P j) {U : Matrix κ κ ℤ} {A : Matrix (Fin g) (Fin g) ℂ}
    (k : P * U.map ((↑) : ℤ → ℂ) = A * P) : U ∈ w731685 j := by
  have m (X Y : Matrix κ κ ℝ) :
    (X * Y).map ((↑) : ℝ → ℂ) = X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have e : P * (j * U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) =
      P * (U.map ((↑) : ℤ → ℝ) * j).map ((↑) : ℝ → ℂ) := by
    rw [m, m, show (U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = U.map (↑) from rfl, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h.1, k, Matrix.smul_mul, k, Matrix.mul_assoc, h.1, Matrix.mul_smul]
  refine Subring.mem_centralizer_iff.2 ?_
  rintro _ rfl
  ext a b
  exact congrFun (h.2.1 (a₁ := fun a => _) (a₂ := fun a => _) (funext fun i =>
    congrFun (congrFun e i) b)) a

omit [DecidableEq κ] in
theorem w836993.v440608 {Ω : Matrix (Fin g) (Fin g) ℂ} {j} (h : w836993 (w382696 Ω) j) :
    w836993 (w841060 Ω) (blockDiagonal fun _ : Fin 4 => j) := by
  refine ⟨?_, ?_⟩
  · rw [blockDiagonal_map _ _ Complex.ofReal_zero]
    change ((blockDiagonal fun _ : Fin 4 => w382696 Ω) * blockDiagonal fun _ : Fin 4 =>
      j.map ((↑) : ℝ → ℂ)).submatrix finProdFinEquiv.symm id =
        (Complex.I • blockDiagonal fun _ : Fin 4 =>
          w382696 Ω).submatrix finProdFinEquiv.symm id
    rw [← blockDiagonal_mul, h.1, ← blockDiagonal_smul]
    rfl
  have e (x : (Fin g ⊕ Fin g) × Fin 4 → ℝ) (i k) :
    (w841060 Ω *ᵥ fun i => (x i : ℂ)) (finProdFinEquiv (i, k)) =
      (w382696 Ω *ᵥ fun a => (x (a, k) : ℂ)) i := by
    simp [w841060, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply,
      -Fintype.sum_sum_type]
  refine ⟨fun x y q => funext fun ⟨a, k⟩ =>
    congrFun (h.2.1 (a₁ := fun a => x (a, k)) (a₂ := fun a => y (a, k))
    (funext fun i => (e x i k).symm.trans ((congrFun q _).trans (e y i k)))) a, fun z => ?_⟩
  choose x hx using fun k => h.2.2 fun i => z (finProdFinEquiv (i, k))
  refine ⟨fun a => x a.2 a.1, funext fun i => ?_⟩
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  exact (e _ i k).trans (congrFun (hx k) i)

theorem v431334.w789526 (h : w836993 P j) (p : v431334 j E) :
    ∃ (W N : Matrix (Fin g) (Fin g) ℂ) (C : Matrix (Fin g ⊕ Fin g) κ ℤ)
      (D : Matrix κ (Fin g ⊕ Fin g) ℤ),
      w232148 P W ∧ N.det ≠ 0 ∧ N * (w382696 W * C.map ((↑) : ℤ → ℂ)) = P ∧
        Cᵀ * -J (Fin g) ℤ * C = E ∧
        C * D = 1 := by
  obtain ⟨W, N, C, s, d, e, f⟩ := w756920 h p.alternating p.positive
  have inv : C * (E⁻¹ * (Cᵀ * -J (Fin g) ℤ)) = 1 :=
    (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq h.v547014)).1 (by
    rw [Matrix.mul_assoc, f, nonsing_inv_mul _ p.w650114])
  have cast (m : κ → ℤ) : (P *ᵥ fun i => (m i : ℂ)) = N *ᵥ w382696 W *ᵥ fun i =>
    ((C *ᵥ m) i : ℂ) := by
    rw [← e, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct]
  refine ⟨W, N, C, _, ⟨s, N, d, fun z => ⟨?_, ?_⟩⟩, d, e, f, inv⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_ *ᵥ a, by rw [cast, mulVec_mulVec a, inv, one_mulVec]; rfl⟩
  · rintro ⟨m, q⟩
    exact ⟨C *ᵥ m, (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit)
      (q.trans (cast m))).symm⟩

theorem w137852 (M₀ : M ≠ 0) (w376869 : 8 ∣ M) {n : ℕ} (hn : w015496 g M H ≤ n)
    (L : Fin (n + 1) → Type)
    [∀ i, Field (L i)] [∀ i, NumberField (L i)] (z : ∀ i, w644027 g M (L i)) (hd : ∀ i,
      finrank ℚ (L i) ≤ H)
    (hy : ∀ i, mulHeight (z i).y ≤ H) :
      ∃ a b, a ≠ b ∧ ∃ c : ℂ, w071700 M (z b).Ω = c • w071700 M (z a).Ω := by
  classical
  obtain ⟨Z, c, m⟩ := w881394 (w227343 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  obtain ⟨a, -, b, -, ne, q⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ)
    (t := Fintype.piFinset fun _ => Z)
    (f := fun i (b : v892385 (Fin g) M × v892385 (Fin g) M) =>
      w071700 M (z i).Ω b.1 / w071700 M (z i).Ω b.2)
    (by simpa [Nat.lt_succ_iff] using (Nat.pow_le_pow_left c _).trans hn) fun i _ => by
      refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun b => ?_)
      obtain ⟨κ, w568087, e⟩ := (z i).w799957
      obtain ⟨l, a, o, r⟩ :=
        w474886 (z i).i (hd i) ((w747388 (z i).y b.1 b.2).trans (hy i))
      refine m _ l a o ?_
      simpa only [e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ w568087,
        Function.comp_apply] using r
  obtain ⟨r, hr⟩ :=
    Function.ne_iff.1 (w971493 (z b).w499241 (even_iff_two_dvd.2 (.trans (by decide) w376869)) M₀ 0)
  replace hr : w071700 M (z b).Ω r ≠ 0 := fun q => hr (by
    rw [w944069 (z b).w499241, w360844, zero_add,
      show w498431 _ _ = 0 from q, mul_zero, Pi.zero_apply])
  refine ⟨a, b, ne, w071700 M (z b).Ω r / w071700 M (z a).Ω r, funext fun s => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show _ / _ = _ / _ from congrFun q (s, r),
    div_mul_cancel₀ _ hr]

theorem w836993.w211260 (h : w836993 P j) (M₀ : M ≠ 0) (w376869 : 8 ∣ M)
    (level : w586307 g ∣ M) {n : ℕ}
    (hn : w015496 g M H ≤ n) (k : ∀ W, w232148 P W →
      ∃ (L : w158202) (_ : NumberField L) (z : w644027 g M L),
      z.Ω = W ∧ finrank ℚ L ≤ H ∧ mulHeight z.y ≤ H) : w715752 j n := fun F p => by
  choose W N C D form det w443008 w455305 inv using fun i => (p i).w789526 h
  choose L _ z e hd hy using fun i => k _ (form i)
  obtain ⟨a, b, ne, c, q⟩ := w137852 M₀ w376869 hn (fun i => L i) z hd hy
  obtain ⟨T, U, t, u⟩ := w877295 (z b) M₀ level (z a).w499241 q
  rw [e, e] at t
  have m {α β γ : Type} [Fintype β] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
      (X * Y).map ((↑) : ℤ → ℂ) = X.map ((↑) : ℤ → ℂ) * Y.map ((↑) : ℤ → ℂ) :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  obtain ⟨X, cancel⟩ : ∃ X : Matrix κ κ ℤ, C a * X = U * C b :=
    ⟨D a * (U * C b), by rw [← Matrix.mul_assoc, inv, Matrix.one_mul]⟩
  refine ⟨a, b, ne, X, h.w450085 (A := N a * T * (N b)⁻¹) ?_, ?_⟩
  · conv_lhs => rw [← w443008 a, Matrix.mul_assoc, Matrix.mul_assoc, ← m, cancel, m,
      ← Matrix.mul_assoc _ (U.map _), ← t]
    conv_rhs => rw [← w443008 b, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (det b).isUnit]
    simp only [Matrix.mul_assoc]
  · rw [← w455305 a, ← w455305 b, Matrix.mul_assoc, Matrix.mul_assoc, cancel, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← transpose_mul, cancel, transpose_mul]
    conv_rhs => rw [← u]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]

end w595962

end
