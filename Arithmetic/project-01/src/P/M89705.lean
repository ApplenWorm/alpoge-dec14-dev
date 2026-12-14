import P.M44862
import P.M19542

set_option autoImplicit false
noncomputable section
namespace w872523.P.v667774
open Matrix w581521 w581521.v405338.w542701 w581521.w234091.w475849 Polynomial
open w230523 (w277309)

abbrev w283547 {ι : Type} (a : Matrix ι ι ℤ) : Matrix ι ι ℝ := a.map Int.cast

theorem v569334 {n R : ℕ} (g : w299695.w524132 R) (l : n ≤ R) : ∃ c ≤ w299695.E 1 R, w176945 n c := by
  obtain ⟨c, lc, H⟩ := w230523.Z.w267543 (Fin n) R g ((Fintype.card_fin n).trans_le l)
  refine ⟨c, lc, fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : w427199 n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (w684624 s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ w230523.w065835 _ from fun _ => w230523.Z.w418647 (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (w277309 z) (w684624 s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩

def w816339 (m x : ℕ) (t : ℝ) : Prop := ∃ (q : ℤ[X]) (τ : Fin m → ℂ), (q.Monic ∧ q.natDegree ≤ 1 + m) ∧ (∀ μ : ℂ, aeval μ q = 0 → μ.re = 0 ∧ ‖μ‖ ≤ (m * x : ℕ)) ∧
  (∀ k, aeval (τ k) q = 0) ∧ ∑ k, τ k = Complex.I / 2 * t

theorem w429480 {m x : ℕ} {J Q : w427199 m ℝ} {B : w427199 m ℤ} (j : J * J = -1) (c : J * w283547 B = w283547 B * J) (p : Q.PosDef) (s : (w283547 B)ᵀ * Q = -(Q * w283547 B))
    (b : ∀ i j, |B i j| ≤ x) : w816339 m x (J * w283547 B).trace := by
  let f : w427199 m ℝ →+* w427199 m ℂ := Complex.ofRealHom.mapMatrix
  have e : f (w283547 B) = B.map (algebraMap ℤ ℂ) := Matrix.ext fun _ _ => by simp [f]
  have w589363 : ∀ A, (f A).trace = (A.trace : ℝ) := fun A => by simp [f, trace]
  have j' : f J * f J = -1 := by rw [← map_mul, j, map_neg, map_one]
  have c' : Commute (f J) (f (w283547 B)) := Commute.map c f
  obtain ⟨τ, t1, t2⟩ := w481299 (e := (1 / 2 : ℂ) • (1 + Complex.I • f J)) (B := f (w283547 B)) (by
    have : Complex.I • f J * Complex.I • f J = 1 := by rw [smul_mul_smul_comm, j', Complex.I_mul_I, neg_smul_neg, one_smul]
    generalize Complex.I • f J = K at this
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, this]
    module) (((Commute.one_left _).add_left (c'.smul_left _)).smul_left _)
  have r : ∀ μ : ℂ, aeval μ (X * B.charpoly) = 0 → μ.re = 0 ∧ ‖μ‖ ≤ (m * x : ℕ) := fun μ z => by
    simp only [map_mul, aeval_X, mul_eq_zero, ← w242902] at z
    rcases z with rfl | z
    exacts [⟨rfl, norm_zero.trans_le (Nat.cast_nonneg _)⟩, ⟨w398549 p s (show w820043 (f (w283547 B)) μ from e ▸ z), w783725 b z⟩]
  have z : ∀ k, aeval (τ k) (X * B.charpoly) = 0 := fun k => by
    simp only [map_mul, aeval_X, mul_eq_zero, ← w242902, ← e]
    exact t2 k
  refine ⟨_, τ, ⟨monic_X.mul (charpoly_monic _), natDegree_mul_le.trans (add_le_add natDegree_X_le (by simp))⟩, r, z, Complex.ext ?_ ?_⟩
  · simp [fun k => (r _ (z k)).1]
  · rw [← t1, smul_mul_assoc, add_mul, one_mul, smul_mul_assoc, ← map_mul, trace_smul, trace_add, trace_smul, w589363, w589363]
    simp

variable {ι : Type}
theorem v122109 [Fintype ι] [DecidableEq ι] {m x : ℕ} (e : Fin m ≃ ι) {J Q : Matrix ι ι ℝ} {B : Matrix ι ι ℤ} (j : J * J = -1) (c : J * w283547 B = w283547 B * J) (p : Q.PosDef)
    (s : (w283547 B)ᵀ * Q = -(Q * w283547 B)) (b : ∀ i j, |B i j| ≤ x) : w816339 m x (J * w283547 B).trace := by
  have z : w283547 (B.submatrix e e) = (w283547 B).submatrix e e := rfl
  have := w429480 (J := J.submatrix e e) (Q := Q.submatrix e e) (B := B.submatrix e e) (by rw [submatrix_mul_equiv, j, ← submatrix_one_equiv e]; rfl)
    (by rw [z, submatrix_mul_equiv, submatrix_mul_equiv, c]) (p.submatrix e.injective)
    (by rw [z, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, s]; rfl) fun i j => b _ _
  rw [z, submatrix_mul_equiv] at this
  rwa [show ((J * w283547 B).submatrix e e).trace = (J * w283547 B).trace from e.sum_comp (J * w283547 B).diag] at this

def w382937 {n : ℕ} (ε : ι × ι ≃ Fin n) : w295602 n ℚ →ₗ[ℚ] Matrix ι ι ℚ := ⟨⟨fun v => of fun a b => v (ε (a, b)), fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem w481118 {n : ℕ} (ε : ι × ι ≃ Fin n) (v : w295602 n ℚ) (a b : ι) : w382937 ε v a b = v (ε (a, b)) := rfl

theorem w395834 {n x : ℕ} (ε : ι × ι ≃ Fin n) {V : Submodule ℚ (Matrix ι ι ℚ)} (h : w230523.v721114 (V : Set (Matrix ι ι ℚ)) x) : w234091.w591806 (V.comap (w382937 ε)) x := fun v w573381 => by
  obtain ⟨w, hw, e⟩ := (Submodule.span_le (p := (Submodule.span ℚ {v ∈ V.comap (w382937 ε) | ∃ a, v = w684624 a ∧ ∀ i, |a i| ≤ x}).map (w382937 ε))).2 (by
    rintro _ ⟨m, z, rfl, b⟩
    have e : w382937 ε (w684624 fun k => z (ε.symm k).1 (ε.symm k).2) = w277309 z := Matrix.ext fun a b => by simp [w481118, w684624, w277309]
    exact ⟨_, Submodule.subset_span ⟨Submodule.mem_comap.2 (e ▸ m), _, rfl, fun i => by exact_mod_cast b _ _⟩, e⟩) (h w573381)
  rwa [show v = w from funext fun k => by obtain ⟨⟨a, b⟩, rfl⟩ := ε.surjective k; exact (congrFun (congrFun e a) b).symm]

theorem w750059 {n x y : ℕ} (ε : ι × ι ≃ Fin n) {V : Submodule ℚ (Matrix ι ι ℚ)} (h : w234091.w591806 (V.comap (w382937 ε)) x) (l : x ≤ y) : w230523.v721114 (V : Set (Matrix ι ι ℚ)) y := fun z hz => by
  obtain ⟨v, rfl⟩ : ∃ v, w382937 ε v = z := ⟨fun k => z (ε.symm k).1 (ε.symm k).2, Matrix.ext fun a b => by simp [w481118]⟩
  refine Submodule.mem_comap.1 (v777704 h (fun a m b => ?_) hz)
  exact Submodule.subset_span ⟨m, of fun i j => a (ε (i, j)), rfl, fun i j => by exact_mod_cast (b _).trans (Int.ofNat_le.2 l)⟩

theorem v952775 (n m c x : ℕ) : n * (((1 + m) ^ (n * m) * (m * (m * x)) ^ 2 + 2) ^ c * x) ≤ (x + 2) ^ (n + (((1 + m) ^ (n * m) * m ^ 4 + 2) * c + 1)) := by
  have a : ∀ k, k < (x + 2) ^ k := fun k => Nat.lt_pow_self (by omega)
  rw [pow_add (x + 2), pow_succ (x + 2), pow_mul (x + 2)]
  refine Nat.mul_le_mul (a n).le (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ c) (by omega))
  rw [show (1 + m) ^ (n * m) * (m * (m * x)) ^ 2 = (1 + m) ^ (n * m) * m ^ 4 * x ^ 2 by ring, pow_add (x + 2)]
  generalize (1 + m) ^ (n * m) * m ^ 4 = K
  exact le_trans (show _ ≤ (K + 1) * (x + 2) ^ 2 by nlinarith [Nat.zero_le (K * x), Nat.zero_le (x ^ 2)]) (Nat.mul_le_mul_right ((x + 2) ^ 2) (a K))

open w810138 w299695 in
theorem v044035 (h R x : ℕ) (τ : w300491 h) (U : Submodule ℚ (v460876 h ℚ)) (w641148 : w299695.w524132 R) (hR : 4 * h ≤ R) (hτ : τ ∈ w499241 h)
    (hU : ∀ z ∈ U, w238469 z ∧ w040329 τ * toR z = toR z * w040329 τ) (hs : w230523.v721114 (U : Set (v460876 h ℚ)) x) :
    w230523.v721114 {z | z ∈ U ∧ (w040329 τ * toR z).trace = 0} ((x + 2) ^ E 5 R : ℕ) := by
  obtain ⟨w630743, w367541, w030712, -⟩ := (w550940 h).1 τ hτ
  obtain ⟨m, hm, ⟨e⟩⟩ : ∃ m ≤ R, Nonempty (Fin m ≃ w613553 h) := ⟨h + h, by omega, ⟨finSumFinEquiv.symm⟩⟩
  let ε : w613553 h × w613553 h ≃ Fin (m * m) := (e.prodCongr e).symm.trans finProdFinEquiv
  obtain ⟨c, lc, w484959⟩ := v569334 (n := m * m) (w641148.E 1) (w938564 w641148 (.mul (.v570375 hm) (.v570375 hm)))
  rw [w579519] at lc
  obtain ⟨A, a1, a2, a3⟩ := w002935 (w395834 ε hs)
  let l : v460876 h ℚ →ₗ[ℚ] ℝ := AddMonoidHom.toRatLinearMap (AddMonoidHom.mk' (fun z => (w040329 τ * toR z).trace) fun a b => by
    rw [← trace_add, ← mul_add]; congr 2; ext; simp [toR])
  have r : ∀ j, w816339 m x (l (w382937 ε (w684624 (A j)))) := fun j => by
    have z : toR (w382937 ε (w684624 (A j))) = w283547 (of fun a b => A j (ε (a, b))) := Matrix.ext fun a b => by simp [toR, w481118, w684624]
    obtain ⟨u1, w780697⟩ := hU _ (a2 j)
    have w991243 : w238469 (toR (w382937 ε (w684624 (A j)))) := by
      have := congrArg (Rat.castHom ℝ).mapMatrix u1
      rw [map_add, map_mul, map_mul, map_zero, show (Rat.castHom ℝ).mapMatrix (J (Fin h) ℚ) = J (Fin h) ℝ by simp [J, fromBlocks_map, Matrix.map_neg]] at this
      exact this
    change w816339 m x (w040329 τ * toR _).trace
    rw [z] at w780697 w991243 ⊢
    refine v122109 e w630743 w780697 w030712 ?_ fun _ _ => a1 _ _
    rw [w238469] at w991243
    rw [w810138.w814766]
    linear_combination (norm := noncomm_ring) -(w991243 * w040329 τ) - J (Fin h) ℝ * w780697
  choose q t w087246 w105579 w358612 w862949 using r
  obtain ⟨G, g1, g2⟩ := w581521.v405338.w542701.rel q w087246 w105579 (fun p => t p.1 p.2) fun p => w358612 p.1 p.2
  rw [Fintype.card_fin] at g1
  have hm' := hm.trans (w633640 2 R)
  refine w750059 (V := U ⊓ LinearMap.ker l) ε (w581521.v405338.w542701.v121055 w484959 _ A G x _ a1 g1 (fun v w573381 => (a3 v).1 w573381.1) fun s => ?_) ((v952775 _ m c x).trans
    (Nat.pow_le_pow_right (by omega) (up (v791119 (k := 2) w641148 (.add (.mul (.v570375 hm') (.v570375 hm')) (.add (.mul (.add (.mul (.pow (.add .v952775 (.v570375 hm'))
      (.mul (.mul (.v570375 hm') (.v570375 hm')) (.v570375 hm'))) (.pow (.v570375 hm') .v952775)) .v952775) (.v570375 lc)) .v952775))))))
  rw [← g2]
  have : ∑ j, s j • ∑ k, t j k = Complex.I / 2 * (l (w382937 ε (s ᵥ* w230523.w277309 A)) : ℝ) := by
    simp only [w951490, map_sum, map_smul, w862949, Rat.smul_def]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, mul_eq_zero, or_iff_right (by simp), Complex.ofReal_eq_zero]
  exact and_iff_right ((a3 _).2 ⟨s, rfl⟩)

end w872523.P.v667774
