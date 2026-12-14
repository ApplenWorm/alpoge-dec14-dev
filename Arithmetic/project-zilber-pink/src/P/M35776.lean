import P.M76053
import P.M70898
import P.M39962

set_option autoImplicit false
noncomputable section
namespace w581521.w209888.R
open Matrix Complex w581521.L w581521.w234091 w581521.E w581521.LT w581521.LT.M
open NormedSpace (exp)
open w926680 (w871141)
open Lie (Ab w038703 w296332)
variable {n : ℕ} (L : w148367 n) {ι : Type} [Fintype ι] [DecidableEq ι] (R : w295602 n ℂ →ₗ[ℂ] Matrix ι ι ℂ) (S : Submodule ℂ (w295602 n ℂ))

def w027524 : Prop := ∀ a ∈ S, ∀ b ∈ S, R (w059037 L a b) = R a * R b - R b * R a
def w534253 (y : w295602 n ℝ) : Prop := ∀ σ : ℂ ≃+* ℂ, ∃ X, X * X = -1 ∧ ∀ b ∈ S, X * R b - R b * X = (2 * I) • R (w059037 L (σ ∘ (-I • v337716 y)) b)
variable {L R S}
attribute [local instance 100] LieRing.ofAssociativeRing in
theorem w881498 {r J E} {A : Matrix (Fin r) (Fin r) ℤ} (P : Lie.w290982 L J E A ⊤) (w513829 : J ∈ w715738 L) (cm : w296332 E) (z : J ≠ 0) (h : w027524 L R (v015092 ⊤))
    (d : R ≠ 0) (t : w534253 L R (v015092 ⊤) J) : Ab A (Set.range P.μ) := by
  have lie : ∀ x y, ⁅R x, R y⁆ = R (ad L ℂ x *ᵥ y) := fun x y => (h x (Top.U.w205845 x) y (Top.U.w205845 y)).symm
  obtain ⟨σ, i₀, n0⟩ : ∃ (σ : ℂ ≃+* ℂ) (i : _), R (σ ∘ P.e i) ≠ 0 := by
    by_contra! k
    exact d (LinearMap.ext (w369169.gen P (LinearMap.ker R) (fun x (u : R x = 0) y _ => (lie x y).symm.trans (by rw [u, zero_lie])) k))
  have w072722 : v667774 A (fun i => R (σ ∘ P.e i)) fun i => R (σ ∘ P.f i) :=
    have r := (w369169.w072722 P cm σ).2
    ⟨fun i j => by rw [lie, lie, ← map_zsmul]; exact congrArg R (r.he i j), fun i j => by
      rw [lie, lie, ← map_zsmul]; exact congrArg R (r.hf i j), fun i j d => by rw [lie, ← R.map_zero]; exact congrArg R (r.w160708 i j d)⟩
  have ne : ∀ i, R (σ ∘ P.e i) ≠ 0 := fun i => (P.w133764.1.con {i | R (σ ∘ P.e i) ≠ 0} ⟨i₀, n0⟩ fun i u j v w =>
    smul_ne_zero (Int.cast_ne_zero.2 v) u ((Int.cast_smul_eq_zsmul ℂ _ _).trans ((w072722.he i j).symm.trans
      (by simp only [w, zero_lie])))).ge (Set.mem_univ i)
  obtain ⟨l, w702372, v, v0, q⟩ := w072722.wt (V := ι → ℂ) P.w133764.1.two ne i₀ fun q =>
    n0 (ext_of_mulVec_single fun i => (LinearMap.congr_fun q _).trans (zero_mulVec _).symm)
  have w731930 : ∀ τ, Lie.v033979 A l (P.μ τ) := fun τ => by
    obtain ⟨x, sq, e⟩ := t (τ.symm.trans σ)
    have w273546 : ∀ (y : w295602 n ℂ) (m : ℤ), ad L ℂ (v337716 J) *ᵥ τ ∘ y = (I * m) • τ ∘ y → ⁅x, R (σ ∘ y)⁆ = (m * (2 * I)) • R (σ ∘ y) :=
      fun y m u => (e _ (Top.U.w205845 _)).trans (by
        rw [show σ ∘ y = τ.symm.trans σ ∘ τ ∘ y from congrArg (σ ∘ ·) (w229302 τ y).symm, w059037, ← w059512, w758509, smul_mulVec, u, smul_smul,
          w287225, map_smul, smul_smul, show -I * (I * m) = m by rw [← mul_assoc, neg_mul, I_mul_I]; ring, map_intCast, mul_comm])
    have a := fun i => And.intro (w273546 _ _ (P.w375690 τ i)) ((w273546 _ (-P.μ τ i) (by simpa using w369169.v229546 P cm τ i)).trans
      (congrArg (· • _) (by push_cast; ring : _ = -(P.μ τ i * (2 * I)))))
    obtain ⟨c, w⟩ := w600207.z (A := A) a v0 q
    have k : ∀ m, w038703 A l m → w600207 (ι → ℂ) x c A _ _ (P.μ τ) l m := fun m o => by
      induction o with
      | z => exact w
      | s m i _ ih => exact ih.s w072722 P.w133764.1.two ne a i
    exact fun m m' o o' => (k m o).v224196 (fun w => (mulVec_mulVec _ _ _).trans (by rw [sq, neg_mulVec, one_mulVec])) (k m' o')
  obtain ⟨τ, u⟩ := Top.U.w653426 P w513829 z
  exact ⟨l, ⟨w702372, w835020 P.w133764.1 u (w731930 τ)⟩, Set.forall_mem_range.2 w731930⟩
theorem w274570 (w457948 : Lie.v824674) {𝔰 : Type} [LieRing 𝔰] [LieAlgebra ℂ 𝔰] [FiniteDimensional ℂ 𝔰] [LieAlgebra.IsSimple ℂ 𝔰]
    {H : LieSubalgebra ℂ 𝔰} {r : ℕ} (b : LieAlgebra.Basis (Fin r) H) {𝓥} (a : Ab b.A 𝓥) : ∃ (s : Finset (Fin r → ℤ))
    (ρ : 𝔰 →ₗ[ℂ] Matrix s s ℂ), ρ ≠ 0 ∧ (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧ ∀ x : H, ∀ μ ∈ 𝓥, w550987 b x μ →
      ∃ X, X * X = -1 ∧ ∀ y, X * ρ y - ρ y * X = (2 * I) • ρ ⁅x.1, y⁆ := by
  obtain ⟨ϖ, w, a⟩ := a
  obtain ⟨s, ρ, s1, s2, w624511⟩ := w457948 𝔰 H r b ϖ w
  refine ⟨s, ρ, fun z => w.1 (funext fun i => by_contra fun d => ?_), s2, fun x μ m v => ?_⟩
  · have k : ∀ m m' : s, m'.1 ≠ m.1 + Pi.single i 1 := fun m m' e => by simpa [z, e] using congrFun₂ (w624511 i).1 m m'
    have := abs_le.1 (w754493 w.2 i)
    have o := (s1 _).2 (.s 0 i .z)
    rw [Pi.zero_apply] at d
    obtain e | e : ϖ i = 1 ∨ ϖ i = -1 := by omega
    exacts [k ⟨0, (s1 0).2 .z⟩ ⟨_, o⟩ (by simp [e]), k ⟨_, o⟩ ⟨0, (s1 0).2 .z⟩ (by simp [e, Pi.single_neg])]
  obtain ⟨k, hk⟩ := w552020 (ν := fun m : s => m.1 ⬝ᵥ μ) fun p q => sub_dotProduct p.1 q.1 μ ▸ a μ m _ _ ((s1 _).1 p.2) ((s1 _).1 q.2)
  refine ⟨diagonal fun m => I * (2 * k + 1 - 2 * (m.1 ⬝ᵥ μ : ℤ)), ?_, fun y => ?_⟩
  · rw [diagonal_mul_diagonal, ← diagonal_one, diagonal_neg]
    exact congrArg _ (funext fun m => by rcases hk m with e | e <;> rw [e] <;> push_cast <;> linear_combination I_mul_I)
  have := (w751243.w160708 (b' := b) (f := LieHom.id) (x := x.1) (z := x) fun _ => rfl)
  simp only [LieHom.id_apply, v _] at this
  induction b.span_ef.ge (LieSubalgebra.mem_top y) using LieSubalgebra.lieSpan_induction with
  | zero => simp
  | add _ _ _ _ u v => rw [lie_add, map_add, map_add, smul_add, ← u, ← v]; noncomm_ring
  | smul _ _ _ u => rw [lie_smul, map_smul, map_smul, smul_comm, ← u, mul_smul_comm, smul_mul_assoc, smul_sub]
  | lie _ _ _ _ u v =>
    rw [leibniz_lie, map_add, s2 _ ⁅_, _⁆, s2 ⁅_, _⁆, smul_add, smul_sub, smul_sub, ← smul_mul_assoc, ← mul_smul_comm, ← mul_smul_comm,
      ← smul_mul_assoc, ← u, ← v, s2]
    noncomm_ring
  | mem y u =>
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := u <;> ext m m' <;>
      simp only [this, map_smul, w624511, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, transpose_apply, of_apply,
        smul_eq_mul] <;> split_ifs with e <;> simp [e] <;> ring

variable {D : w063846} {R : w295602 D.n ℂ →ₗ[ℂ] Matrix ι ι ℂ} {U V : w508236 D.n} {x y Y : w295602 D.n ℝ}
theorem w961782 (s : D.Sub V) (m : Y ∈ w398963 V) (u : y ∈ w398963 V) : exp (ad D.L ℝ Y) *ᵥ y ∈ w398963 V :=
  sub_add_cancel (_ *ᵥ y) y ▸ add_mem (w763171.w179394 (w383338 s Y m) (w383338 s Y m y u)) u
open scoped Matrix.Norms.Operator in
theorem w026383 (s : D.Sub V) (m : Y ∈ w398963 V) (h : w027524 D.L R (v015092 V)) : ∃ G G', G' * G = 1 ∧
    ∀ b ∈ v015092 V, G' * R ((exp (ad D.L ℝ Y)).map ofReal *ᵥ b) * G = R b := by
  have k : ∀ G G' A, (∀ b ∈ V, G' * R (A *ᵥ w512442 D.n b) * G = R (w512442 D.n b)) → ∀ b ∈ v015092 V, G' * R (A *ᵥ b) * G = R b := fun G G' A =>
    (w121806 (S := LinearMap.eqLocus ((LinearMap.mulLeftRight ℂ (G', G)).comp (R.comp A.mulVecLin)) R)).2
  refine ⟨exp (R (v337716 Y)), exp (-R (v337716 Y)), w035104 ℝ _, k _ _ _ fun b u => ?_⟩
  let Φ : w427199 D.n ℝ →ₗ[ℝ] Matrix ι ι ℂ := (R.restrictScalars ℝ).comp ((ofRealCLM.toLinearMap.compLeft _).comp
    ((mulVecBilin ℝ ℝ).flip (w729349 b)))
  have e : ∀ A, Φ A = R (v337716 (A *ᵥ w729349 b)) := fun _ => rfl
  have := w064944 (R (v337716 Y)) (φ := fun t : ℝ => Φ (exp (t • ad D.L ℝ Y))) fun t =>
    (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' _ t)).congr_deriv ((e _).trans (by
      rw [e, ← mulVec_mulVec, w801708, ← w108612, ← w758509]
      exact h _ (w318149 m) _ (w318149 (w961782 s (Submodule.smul_mem _ t m) (w663332 u)))))
  rw [w962482, ← w801708]
  simp only [e, one_smul, zero_smul, NormedSpace.exp_zero, one_mulVec] at this
  exact this
theorem w534253.move (a : D.w668408 V y) (m : x ∈ D.v460018 V y) (h : w027524 D.L R (v015092 V)) (t : w534253 D.L R (v015092 V) x) : w534253 D.L R (v015092 V) y := fun σ => by
  obtain ⟨Y, o, rfl⟩ := (w763171.w564908 D V y (w115923 a) x).1 m
  obtain ⟨X, sq, e⟩ := t σ
  obtain ⟨G, G', g1, g2⟩ : ∃ G G', G' * G = 1 ∧ ∀ b ∈ v015092 V, G' * R (σ ∘ ((exp (ad D.L ℝ Y)).map ofReal *ᵥ b)) * G = R (σ ∘ b) := by
    let φ : Matrix ι ι ℂ ≃+* Matrix ι ι ℂ := σ.mapMatrix
    obtain ⟨G, G', g1, g2⟩ := w026383 (R := ⟨⟨fun b => φ.symm (R (σ ∘ b)), fun b c => by
      rw [← map_add, ← map_add]; exact congrArg (fun z => φ.symm (R z)) (funext fun _ => map_add σ _ _)⟩, fun c b =>
      show φ.symm (R (σ ∘ (c • b))) = c • φ.symm (R (σ ∘ b)) by rw [w287225, map_smul]; ext; simp [φ]⟩)
      a.2.1 o fun b u c v => show φ.symm _ = φ.symm _ * φ.symm _ - φ.symm _ * φ.symm _ by
        rw [w059037, w059512, h _ (w400170 σ u) _ (w400170 σ v), map_sub, map_mul, map_mul]
    exact ⟨φ G, φ G', by rw [← map_mul, g1, map_one], fun b u => by simpa using congrArg φ (g2 b u)⟩
  have w731638 := mul_eq_one_comm.1 g1
  refine ⟨G' * X * G, by rw [← g1]; linear_combination (norm := noncomm_ring) G' * X * w731638 * X * G + G' * sq * G,
    w560509 σ fun b u => ?_⟩
  replace u : b ∈ v015092 V := w229302 σ b ▸ w400170 σ.symm u
  have k := e _ (w400170 σ (w210872 (A := (exp (ad D.L ℝ Y)).map ofReal) (fun c v => by
    rw [w962482, ← w801708]; exact w318149 (w961782 a.2.1 o (w663332 v))) b u))
  have l : Matrix.map _ ofReal * Matrix.map _ ofReal = Matrix.map _ ofReal * Matrix.map _ ofReal := (Matrix.map_mul
    (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (w206903 (L := D.L) Y y)).trans (Matrix.map_mul (f := ofRealHom)))
  rw [w059037, ← w059512, w758509, smul_mulVec, w108612, mulVec_mulVec, ← l, ← mulVec_mulVec, ← mulVec_smul] at k
  rw [w059037, ← w059512, ← g2 b u, ← g2 _ (w190160 a.2.1 _ (Submodule.smul_mem _ _ (w318149 a.2.2)) b u), ← smul_mul_assoc, ← mul_smul_comm,
    w059037, w758509, smul_mulVec, w108612, show (2 * I) • R _ = _ from k.symm]
  generalize R _ = Z
  linear_combination (norm := noncomm_ring) G' * X * w731638 * Z * G - G' * Z * w731638 * X * G
theorem w369181 (w924829 : F.w311857) (w497427 : F.w973823) (w485162 : F.w814132) : ∀ U, D.v970510 U y → U ≤ D.v804134 y → ¬ U ≤ V → ∃ U' ≤ U, w988684 D y U' ∧ ¬ U' ≤ V :=
  fun U => by
    induction U using WellFoundedLT.induction with | _ U ih =>
    intro t l d
    obtain ⟨A, B, a1, a2, -, rfl, w531508⟩ := split w924829 w497427 w485162 t l fun e => d (e.le.trans bot_le)
    by_cases c : A ≤ V
    · exact (ih B w531508 a2 (w531508.le.trans l) fun e => d (sup_le c e)).imp fun _ u => ⟨u.1.trans w531508.le, u.2⟩
    · exact ⟨A, le_sup_left, a1, c⟩
theorem w279171 {S : w911996} (X : Ext S) (w924829 : F.w311857) (w497427 : F.w973823) (w485162 : F.w814132) (on : w174642.w242089) (e : w767836 D U y) (l : U ≤ V)
    (h : w027524 D.L R (v015092 V)) (t : w534253 D.L R (v015092 V) y) : ∀ a ∈ v015092 U, R a = 0 := by
  refine (w121806 (S := LinearMap.ker R)).2 (by_contra fun d => ?_)
  obtain ⟨U', u1, w780697, w991243⟩ := w369181 w924829 w497427 w485162 (V := ((LinearMap.ker R).restrictScalars ℚ).comap (w512442 D.n)) U e.1 e.2.1 d
  obtain ⟨D₁, φ, s, em, f1, f2, -⟩ := X.w996693.2.2.1 D U' y w780697
  obtain rfl := Top.w782741.w352397 f1
  have o := w763171.w013440 (D := D₁) (mem_connectedComponentIn D₁.mem)
  rw [w550753, Matrix.sub_mul, sub_eq_zero, Lie.w041377, ← Top.w782741.w075682 em.2, ← Top.w782741.w891840] at f2
  have w : w379601 D₁ D ⊤ (w277309 φ) D₁.y₀ y := ⟨e.1.1.1, fun a _ => ⟨fun b _ => by
    rw [mulVec_mulVec, mulVec_mulVec, Top.w782741.w075682 em.2], by rw [← w506176, mulVec_mulVec, mulVec_mulVec, f2]⟩⟩
  have c1 : ∀ a b, w871141 (w277309 φ) *ᵥ w059037 D₁.L a b = w059037 D.L (w871141 (w277309 φ) *ᵥ a) (w871141 (w277309 φ) *ᵥ b) := fun a b => by
    rw [show w871141 (w277309 φ) = φ.map Int.cast from Matrix.ext fun _ _ => Rat.cast_intCast _, w059037, w059037, mulVec_mulVec b, mulVec_mulVec b,
      Top.w782741.w075682 em.2]
  have c2 : ∀ a ∈ v015092 ⊤, w871141 (w277309 φ) *ᵥ a ∈ v015092 V := w210872 fun a _ => w342161 _ a ▸ w451526 (l (u1 ⟨a, trivial, rfl⟩))
  have h' : w027524 D₁.L (R.comp (w871141 (w277309 φ)).mulVecLin) (v015092 ⊤) := fun a u b v => (congrArg R (c1 a b)).trans (h _ (c2 a u) _ (c2 b v))
  have t' : w534253 D₁.L (R.comp (w871141 (w277309 φ)).mulVecLin) (v015092 ⊤) D₁.y₀ := fun σ => (t σ).imp fun X k => ⟨k.1, w560509 σ fun b u =>
    (k.2 _ (c2 _ u)).trans (congrArg (fun z => (2 * I) • R z) (by
      have := congrArg (·.map ofRealHom) f2
      simp only [Matrix.map_mul] at this
      rw [mulVecLin_apply, w059037, w059037, ← w059512, ← w420481 σ, ← w768982, ← w768982, ← w059512, w758509, w758509, smul_mulVec, smul_mulVec,
        mulVec_smul, mulVec_mulVec, mulVec_mulVec, w108612, w108612]
      exact congrArg (fun A => σ ∘ (-I • A *ᵥ b)) this))⟩
  obtain ⟨J, w630743, E, r, A, cm, P, -⟩ := X.lie.1 _ _ _ D₁.mem ⟨Nat.pos_of_ne_zero fun e => s.1 (funext fun i => (Fin.cast e i).elim0), s.2⟩
  obtain ⟨g, m, ⟨C⟩⟩ := (X.lie.2.1 _ _ J (v286093.w409743 w630743) E r A P cm).1 (or_iff_not_imp_left.2 fun z => w881498 P (v286093.w409743 w630743) cm z h'
    (fun k => w991243 (Submodule.map_le_iff_le_comap.2 fun a _ => (congrArg R (w342161 _ a).symm).trans (LinearMap.congr_fun k _)))
    (t'.move ⟨w630743, o.2.1, w889875⟩ ⟨o.1, w889875⟩ h'))
  obtain ⟨β, w747348, w583709⟩ := w.symm o fun a _ k => ((s.2 (LinearMap.ker (w277309 φ).mulVecLin) fun b c (v : _ *ᵥ c = 0) =>
    ((w.2 b trivial).1 c trivial).trans (by rw [v, mulVec_zero])).resolve_right fun z => w780697.1.2 (by
      rw [LinearMap.ker_eq_top.1 z, Submodule.map_zero])).le k
  exact (w445198.1 e).2.2 _ u1 w780697.1.2 w780697.1.1 (w583709.v331752 (U' := ⊤) (w660168 fun a _ k => by
    rw [(w747348 a trivial).symm.trans k, map_zero]) (fun _ _ => trivial) (w970353 on C ((connectedComponentIn_eq w630743).le o.1)))

end w581521.w209888.R
