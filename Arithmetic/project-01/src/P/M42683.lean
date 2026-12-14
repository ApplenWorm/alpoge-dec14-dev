import P.M77845
import P.M40100
import P.M25111
import P.M60084

namespace w595962

open w242173.K Matrix Module Height NumberField

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {g M H : ℕ}
  {P : Matrix (Fin g) κ ℂ}

omit [DecidableEq κ] in
theorem w836993.v547014 (h : w836993 P j) : Fintype.card κ = Fintype.card (Fin g ⊕ Fin g) := by
  let f : (κ → ℝ) →ₗ[ℝ] Fin g → ℂ := P.mulVecLin.restrictScalars ℝ ∘ₗ Complex.ofRealAm.toLinearMap.compLeft κ
  simpa [finrank_pi_fintype, mul_two] using (LinearEquiv.ofBijective f h.2).finrank_eq

theorem w836993.w450085 (h : w836993 P j) {U : Matrix κ κ ℤ} {A : Matrix (Fin g) (Fin g) ℂ}
    (k : P * U.map ((↑) : ℤ → ℂ) = A * P) : U ∈ w731685 j := by
  have m (X Y : Matrix κ κ ℝ) : (X * Y).map ((↑) : ℝ → ℂ) = X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have e : P * (j * U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) =
      P * (U.map ((↑) : ℤ → ℝ) * j).map ((↑) : ℝ → ℂ) := by
    rw [m, m, show (U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = U.map (↑) from rfl, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h.1, k, Matrix.smul_mul, k, Matrix.mul_assoc, h.1, Matrix.mul_smul]
  refine Subring.mem_centralizer_iff.2 ?_
  rintro _ rfl
  ext a b
  exact congrFun (h.2.1 (a₁ := fun a => _) (a₂ := fun a => _) (funext fun i => congrFun (congrFun e i) b)) a

omit [DecidableEq κ] in
theorem w836993.v440608 {Ω : Matrix (Fin g) (Fin g) ℂ} {j} (h : w836993 (w382696 Ω) j) :
    w836993 (w841060 Ω) (blockDiagonal fun _ : Fin 4 => j) := by
  refine ⟨?_, ?_⟩
  · rw [blockDiagonal_map _ _ Complex.ofReal_zero]
    change ((blockDiagonal fun _ : Fin 4 => w382696 Ω) * blockDiagonal fun _ : Fin 4 =>
      j.map ((↑) : ℝ → ℂ)).submatrix finProdFinEquiv.symm id =
        (Complex.I • blockDiagonal fun _ : Fin 4 => w382696 Ω).submatrix finProdFinEquiv.symm id
    rw [← blockDiagonal_mul, h.1, ← blockDiagonal_smul]
    rfl
  have e (x : (Fin g ⊕ Fin g) × Fin 4 → ℝ) (i k) : (w841060 Ω *ᵥ fun i => (x i : ℂ)) (finProdFinEquiv (i, k)) =
      (w382696 Ω *ᵥ fun a => (x (a, k) : ℂ)) i := by
    simp [w841060, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, -Fintype.sum_sum_type]
  refine ⟨fun x y q => funext fun ⟨a, k⟩ => congrFun (h.2.1 (a₁ := fun a => x (a, k)) (a₂ := fun a => y (a, k))
    (funext fun i => (e x i k).symm.trans ((congrFun q _).trans (e y i k)))) a, fun z => ?_⟩
  choose x hx using fun k => h.2.2 fun i => z (finProdFinEquiv (i, k))
  refine ⟨fun a => x a.2 a.1, funext fun i => ?_⟩
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  exact (e _ i k).trans (congrFun (hx k) i)

theorem v431334.w789526 (h : w836993 P j) (p : v431334 j E) :
    ∃ (W N : Matrix (Fin g) (Fin g) ℂ) (C : Matrix (Fin g ⊕ Fin g) κ ℤ) (D : Matrix κ (Fin g ⊕ Fin g) ℤ),
      w232148 P W ∧ N.det ≠ 0 ∧ N * (w382696 W * C.map ((↑) : ℤ → ℂ)) = P ∧ Cᵀ * -J (Fin g) ℤ * C = E ∧
        C * D = 1 := by
  obtain ⟨W, N, C, s, d, e, f⟩ := w756920 h p.alternating p.positive
  have inv : C * (E⁻¹ * (Cᵀ * -J (Fin g) ℤ)) = 1 := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq h.v547014)).1 (by
    rw [Matrix.mul_assoc, f, nonsing_inv_mul _ p.w650114])
  have cast (m : κ → ℤ) : (P *ᵥ fun i => (m i : ℂ)) = N *ᵥ w382696 W *ᵥ fun i => ((C *ᵥ m) i : ℂ) := by
    rw [← e, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct]
  refine ⟨W, N, C, _, ⟨s, N, d, fun z => ⟨?_, ?_⟩⟩, d, e, f, inv⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_ *ᵥ a, by rw [cast, mulVec_mulVec a, inv, one_mulVec]; rfl⟩
  · rintro ⟨m, q⟩
    exact ⟨C *ᵥ m, (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) (q.trans (cast m))).symm⟩

def w015496 (g M H : ℕ) : ℕ := ((w227343 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum ^
  (M ^ g * M ^ g * (M ^ g * M ^ g))

theorem w137852 (M₀ : M ≠ 0) (w376869 : 8 ∣ M) {n : ℕ} (hn : w015496 g M H ≤ n) (L : Fin (n + 1) → Type)
    [∀ i, Field (L i)] [∀ i, NumberField (L i)] (z : ∀ i, w644027 g M (L i)) (hd : ∀ i, finrank ℚ (L i) ≤ H)
    (hy : ∀ i, mulHeight (z i).y ≤ H) : ∃ a b, a ≠ b ∧ ∃ c : ℂ, w071700 M (z b).Ω = c • w071700 M (z a).Ω := by
  classical
  obtain ⟨Z, c, m⟩ := w881394 (w227343 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  obtain ⟨a, -, b, -, ne, q⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ)
    (t := Fintype.piFinset fun _ => Z)
    (f := fun i (b : w529675 (Fin g) M × w529675 (Fin g) M) => w071700 M (z i).Ω b.1 / w071700 M (z i).Ω b.2)
    (by simpa [Nat.lt_succ_iff] using (Nat.pow_le_pow_left c _).trans hn) fun i _ => by
      refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun b => ?_)
      obtain ⟨κ, w568087, e⟩ := (z i).w799957
      obtain ⟨l, a, o, r⟩ := w474886 (z i).i (hd i) ((w747388 (z i).y b.1 b.2).trans (hy i))
      refine m _ l a o ?_
      simpa only [e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ w568087, Function.comp_apply] using r
  obtain ⟨r, hr⟩ := Function.ne_iff.1 (w971493 (z b).w499241 (even_iff_two_dvd.2 (.trans (by decide) w376869)) M₀ 0)
  replace hr : w071700 M (z b).Ω r ≠ 0 := fun q => hr (by
    rw [w791820 (z b).w499241, v159054, zero_add, show w385834 _ _ = 0 from q, mul_zero, Pi.zero_apply])
  refine ⟨a, b, ne, w071700 M (z b).Ω r / w071700 M (z a).Ω r, funext fun s => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show _ / _ = _ / _ from congrFun q (s, r), div_mul_cancel₀ _ hr]

theorem w836993.w211260 (h : w836993 P j) (M₀ : M ≠ 0) (w376869 : 8 ∣ M) (level : w586307 g ∣ M) {n : ℕ}
    (hn : w015496 g M H ≤ n) (k : ∀ W, w232148 P W → ∃ (L : w807688.w870640) (_ : NumberField L) (z : w644027 g M L),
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
  · conv_lhs => rw [← w443008 a, Matrix.mul_assoc, Matrix.mul_assoc, ← m, cancel, m, ← Matrix.mul_assoc _ (U.map _), ← t]
    conv_rhs => rw [← w443008 b, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (det b).isUnit]
    simp only [Matrix.mul_assoc]
  · rw [← w455305 a, ← w455305 b, Matrix.mul_assoc, Matrix.mul_assoc, cancel, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← transpose_mul, cancel, transpose_mul]
    conv_rhs => rw [← u]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]

theorem w463539 {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (p : w853788) (hM : Computable M) (hC : Computable₂ C)
    (h : w528229 M C) (level : ∀ g, w586307 g ∣ M g) : w701240 := by
  obtain ⟨D, hD, p⟩ := p
  obtain ⟨E, hE, e⟩ : ∃ E : ℕ × ℕ → ℕ, Computable E ∧ ∀ n g, E (n, g) = D (n + M g) :=
    ⟨_, (by fun_prop : Computable fun x : ℕ × ℕ => D (x.1 + M x.2)), fun _ _ => rfl⟩
  obtain ⟨B, hB, b⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ x, ∀ i ≤ E x, C x.2 i ≤ B x :=
    ⟨fun x => ((List.range (E x + 1)).map (C x.2)).sum, w217432.w686899.w980339 (w217432.w686899.map (by fun_prop)
      (hC.comp (Computable.snd.comp .fst) .snd)), fun x _ => w312143 _⟩
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((w227343 ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, w217432.w686899.w980339 (w217432.w686899.map w935250 (w217432.w686899.v563674 .snd)), fun _ => rfl⟩
  obtain ⟨R, hR, r⟩ : ∃ R : ℕ × ℕ → ℕ, Computable R ∧
      ∀ x, R x = w015496 x.2 (M x.2) (3 ^ ((B x + 1) * (1 + E x))) :=
    ⟨_, (by fun_prop : Computable fun x : ℕ × ℕ => W (3 ^ ((B x + 1) * (1 + E x))) ^
      (M x.2 ^ x.2 * M x.2 ^ x.2 * (M x.2 ^ x.2 * M x.2 ^ x.2))), fun _ => by rw [w, w015496]⟩
  refine ⟨fun n => ((List.range (8 * n * 4 + 1)).map fun g => R (n, g)).sum, by fun_prop,
    fun n K _ A σ U t u hK hA good x => ?_⟩
  obtain ⟨M₀, w376869, θ⟩ := h (8 * w807688.dim A * 4)
  obtain ⟨Ω, f, k⟩ := p n _ M₀ w376869 K A σ U t u hK hA good x
  refine ⟨Ω, f, fun j q => q.v440608.w211260 M₀ w376869 (level _) ((r (n, _)).ge.trans
    (w312143 (fun g => R (n, g)) (by gcongr))) fun V s => ?_⟩
  obtain ⟨L, _, z, rfl, deg, w739387⟩ := k V s
  rw [← e] at deg w739387
  have : 0 ≤ Real.log |(discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  refine ⟨L, ‹_›, z, rfl, (deg.trans (by nlinarith)).trans (Nat.lt_pow_self (by decide)).le,
    w741426 ((θ L z).trans ?_)⟩
  push_cast
  gcongr
  exact_mod_cast (b _ _ deg).trans (Nat.le_succ _)

end w595962
