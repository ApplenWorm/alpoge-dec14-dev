import P.M42851
import P.M69088
import P.M66295
import P.M80079
import P.M46480

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w256058
open Matrix Complex w581521.L w581521.LT w581521.LT.A

theorem w230358 (w777923 : w209888.w220970) (cm : w234091.w294633) : w438664.w673385 := fun D p hp y hy t h => by
  obtain ⟨c, hc⟩ := w777923 D
  obtain ⟨B, hB⟩ := Finite.exists_le fun i => (t i).natAbs
  obtain ⟨G, q, m, ⟨m0, q0, -⟩, ⟨w271445, w630743⟩, a⟩ := (hc y hy t B h).1 fun i => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hB i))
  rw [← Polynomial.coeff_zero_eq_eval_zero] at q0
  obtain ⟨z, N, z0, n1, n0, k⟩ := w727134 hp (mul_ne_zero (Int.natCast_ne_zero.2 m0.ne') q0) q0 w271445 w630743
  obtain ⟨a1, a2, a3⟩ := a z z0
  obtain ⟨w456038, w475049, w303567, w824431⟩ := k _ rfl
  rw [show (ad D.L ℤ t).map Int.cast = ad D.L ℚ (w684624 t) from Matrix.ext fun i j => by
    simp only [ad, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, w684624]; simp] at w824431
  refine ⟨_, N, n1, K.w991203.2 ⟨n0, w456038, a1.2.2, ⟨w954675.v308409 a1.2.2.1 w456038, fun x b => ?_⟩, w475049, w303567⟩, a2, w824431 a3⟩
  obtain ⟨x, b, rfl⟩ := (cm D D _ a1).1.ge b
  show w343542 _ *ᵥ _ ∈ _
  rwa [mulVec_mulVec, ← w932100, mul_eq_one_comm.1 w456038, w261683, one_mulVec]

theorem v395425 {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (c : Lie.w661643 A) (s : Aᵀ = A) (h : 2 ≤ r) {μ : Fin r → ℤ} (z : μ ≠ 0) :
    ∃ μ', Lie.w464435 A μ μ' ∧ μ' ≠ μ ∧ μ' ≠ -μ := by
  by_contra! k
  have w : ∀ i, μ i ≠ 0 → A *ᵥ Pi.single i (μ i) = μ + μ := fun i a => by
    have := k _ ⟨_, .s 0 i .z, rfl⟩ fun e => a (by simpa [c.two] using congrFun e i)
    rw [zero_vecMul, sub_zero, zero_add, sub_eq_iff_eq_add, eq_comm, neg_add_eq_iff_eq_add] at this
    exact this
  obtain ⟨i, a⟩ := Function.ne_iff.1 z
  obtain ⟨d, -, p⟩ := c.pos
  have := Fin.nontrivial_iff_two_le.2 h
  refine Set.singleton_ne_univ i (c.con {i} ⟨i, rfl⟩ ?_)
  rintro _ rfl j b
  have e : μ j ≠ 0 := fun e => b (by simpa [e, show μ _ ≠ 0 from a, show A j _ = A _ j from (congrFun₂ s j _).symm] using congrFun (w _ a) j)
  by_contra n
  have := eq_zero_of_mulVec_eq_zero (left_ne_zero_of_mul (det_mul A _ ▸ p.det_pos.ne')) ((mulVec_sub _ _ _).trans
    (sub_eq_zero.2 ((w j e).trans (w _ a).symm)))
  exact e (by simpa [Pi.single_eq_of_ne (show j ≠ _ from n)] using congrFun this j)

theorem w190975 (w384715 : w926680.w356848) : w438664.w224932 := by
  rintro D ⟨E, ⟨m, r, A, U, P, cm, ⟨s1, s2⟩, ty⟩, al⟩ ⟨n0, w233073⟩
  have : Nonempty (Fin D.n) := ⟨⟨0, n0⟩⟩
  obtain ⟨j, u⟩ := not_forall.1 (mt iSup_eq_bot.2 (s1.trans_ne top_ne_bot))
  have hU : U j = ⊤ := (w233073 _ fun x y b => (show ⊤ ≤ (U j).comap (-(ad D.L ℚ y).mulVecLin) from s1.ge.trans (iSup_le fun i x a => by
    show -(ad D.L ℚ y *ᵥ x) ∈ U j
    by_cases e : i = j
    · subst e
      obtain ⟨φ, f⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
      have := w395428.1 ((P i).gen.1.1 _ (Submodule.subset_span ⟨y, b, rfl⟩) _ (Submodule.subset_span ⟨x, a, rfl⟩)) φ
      exact neg_mem (Eq.mp (congrArg (· ∈ U i) ((congrArg (φ ∘ ·) (w894268 y x).symm).trans (funext fun k => LinearMap.congr_fun f _))) this)
    · rw [w860166.1 (s2 i j e a) y b, neg_zero]; exact zero_mem _)) trivial |> Eq.mpr (congrArg (· ∈ U j) (w605519 x y))).resolve_left u
  replace al := al j
  obtain ⟨F, w419095, r2, σ, z⟩ := ty j
  dsimp only at al
  generalize P j = P at al F z
  generalize U j = U at hU P al F z
  subst hU
  have t := w881442 P
  refine w384715 D ⟨fun e => z (funext fun i => w333080 ((w375690 P σ i).symm.trans ?_) (w699584 (t.e0 i))), w233073⟩ (by_contra fun b => ?_)
    ⟨_, mem_connectedComponentIn D.mem, E, _, _, P, cm, F, w419095, r2⟩
  · rw [show v337716 D.y₀ = 0 from funext fun k => by simp [v337716, e]]; simp
  obtain ⟨μ', w, w247127, w187560⟩ := v395425 P.w133764.1 w419095 r2 z
  obtain ⟨ρ, rfl⟩ := al σ _ w
  have w951349 : ¬ v921748 E σ ρ := fun h => (h.v224196 cm).elim (fun h => w247127 (w390467 P h)) fun h => w187560 (w826265 P h)
  obtain ⟨π, p1, p2, w042049, w182631, -⟩ := w314679 D.mem P t cm
  have k : ∀ φ : ℂ →ₗ[ℚ] ℚ, ∃ q : ℚ, (LinearMap.toMatrix' π).map φ = q • 1 := fun φ => by_contra fun h => b ⟨_, fun z => by
    have : LinearMap.toMatrix' π * ad D.L ℂ (w512442 _ z) = ad D.L ℂ (w512442 _ z) * LinearMap.toMatrix' π := ext_iff_mulVec.2 fun v => by
      simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]; exact (w182631 _ v).trans (w042049 _ v)
    ext i j
    simpa [w953561, mul_apply, mul_comm (π _ _), ← Rat.smul_def, mul_comm (φ _)] using congrArg φ (congrFun₂ this i j), not_exists.1 h⟩
  obtain ⟨o⟩ := this
  have e : LinearMap.toMatrix' π = LinearMap.toMatrix' π o o • 1 := Matrix.ext fun a a' => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
      obtain ⟨q, h⟩ := k φ
      have h : ∀ a a', φ (LinearMap.toMatrix' π a a') = (q • (1 : w427199 D.n ℚ)) a a' := congrFun₂ h
      generalize LinearMap.toMatrix' π = M at h
      by_cases e : a = a' <;> simp [e, h])
  generalize LinearMap.toMatrix' π o o = s at e
  have e' : ∀ x, π x = s • x := fun x => by rw [← LinearMap.toMatrix'_mulVec, e, smul_mulVec, one_mulVec]
  let i : Fin (r j) := ⟨0, P.w133764.2⟩
  obtain rfl : s = 1 := smul_left_injective ℂ (t.e0 i) ((e' _).symm.trans ((p2 _ (w706950 i)).trans (one_smul _ _).symm))
  have a : ∀ x, x ∈ w492572 D.L P.e P.f := fun x => by simpa [e'] using p1 x
  exact t.v750528 i (by simpa only [w233855] using t.w067924 F w951349 (a (S σ.symm (P.e i))) (a (S ρ.symm (P.f i))))

end w581521.w380013.w256058
