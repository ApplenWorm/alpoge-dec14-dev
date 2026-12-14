import P.M99347
import P.M39994

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w544176
open Matrix Complex w581521.L w581521.w926680 w581521.w926680.A
open W (w997872 v699051 w409063 w093127 w039537)
open w964983 (w379299 v376252 w731612 v930430)
open w964983.P (w350410)
open Z.w384949 (w818455)

variable {H D : w063846} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : w295602 D.n ℝ} {q : ℚ} {l : w427199 D.n ℚ} {γ : w473129 D.n} {γ' : w473129 H.n}
theorem w978337 {a b : ℕ} {φ : Matrix (Fin a) (Fin b) ℚ} (r : φ.rank = b) : ∃ ψ : Matrix (Fin b) (Fin a) ℚ, ψ * φ = 1 := by
  obtain ⟨s, e⟩ := φ.mulVecLin.exists_leftInverse_of_injective (Submodule.finrank_eq_zero.1 (by
    have := φ.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun, show Module.finrank ℚ _ = b from r] at this
    omega))
  exact ⟨LinearMap.toMatrix' s, mulVec_injective (funext fun v => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun e v)⟩
theorem w770129 (D : w063846) : w343542 (w825663 D.L ℚ) = w825663 D.L ℝ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem w555943 {n : ℕ} (γ : w473129 n) : w343542 (w277309 γ) = w656176 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem w636683 (γ : w473129 D.n) : v930430 D γ = (w656176 ℝ γ).map ofReal := Matrix.ext fun _ _ => (ofReal_intCast _).symm
theorem w264008 {y : w295602 D.n ℝ} (hy : y ∈ D.X) {M : ℕ} (g : γ ∈ D.w499190 M) : γ ∈ (w964983.P.w744003 hy).w499190 M :=
  let p := ((w229411 D M).1 γ).1 g
  Subgroup.subset_closure ⟨⟨p.1.1, (w770728 hy).symm ▸ p.1.2⟩, p.2⟩
theorem w477189 (r : φ.rank = H.n) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (c : ∀ x, ad D.L ℝ z *ᵥ w729349 (φ *ᵥ x) = 0)
    (m : ∀ y ∈ H.X, w343542 φ *ᵥ y + z ∈ D.X) (k : φᵀ * w825663 D.L ℚ * φ = q • w825663 H.L ℚ) : w842049 H D (w343542 φ) z q where
  hom x := by
    induction (w889875 : x ∈ _) using Submodule.span_induction with
    | mem x b =>
      obtain ⟨x, -, rfl⟩ := b
      rw [w506176, w691207, w691207, ← w932100, ← a, w932100]
    | zero => simp [w611040]
    | add x z _ _ a b => rw [mulVec_add, w512220, w512220, w190283 a b]
    | smul c x _ a => rw [mulVec_smul, w758509, w758509, w102928 c a]
  w684624 := Matrix.ext fun i j => by simpa [w729349, w343542, mul_apply, mulVec, dotProduct, Pi.single_apply] using congrFun (c (Pi.single j 1)) i
  mem := m
  inj := let ⟨ψ, e⟩ := w978337 r
    Function.LeftInverse.injective (g := (w343542 ψ).mulVec) fun v => by rw [mulVec_mulVec, ← w932100, e, w261683, one_mulVec]
  w825663 := by
    rw [← w770129, ← w770129, show (w343542 φ)ᵀ = w343542 φᵀ from rfl, ← w932100, ← w932100, k]
    exact Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem w850773 (s : w651324 D l H φ z) (k : φᵀ * w825663 D.L ℚ * φ = q • w825663 H.L ℚ) : w842049 H D (w343542 φ) z q :=
  w477189 s.hom.2.1 (fun x => (s.hom.2.2 x).1) (fun x => (s.hom.2.2 x).2) (fun y m => (s.w373349.subset ⟨y, m, rfl⟩).1) k
theorem w261572 (s : w651324 D l H φ z) (k : φᵀ * w825663 D.L ℚ * φ = q • w825663 H.L ℚ) : 0 < q := by
  obtain ⟨q', p, k'⟩ := s.w825663
  have : NeZero H.n := ⟨(w708367.w951349 s.hom.1).ne'⟩
  rwa [smul_left_injective ℚ (fun e => w084195 (R := ℚ) H.mem (by rw [e, det_zero])) (k.symm.trans k')]
theorem v105279 (w857745 : w260610) (s : v699051 H) (r : φ.rank = H.n) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (m : γ ∈ D.w499190 3)
    (e : w277309 γ * φ = φ * w277309 γ') (p : ∀ y ∈ H.X, v089970 γ' y ∈ H.X) : w656176 ℝ γ' ∈ w997872 H := by
  obtain ⟨ψ, i⟩ := w978337 r
  have c : ∀ A B : w427199 H.n ℚ, φ * A = φ * B → A = B := fun A B k => by
    rw [← one_mul A, ← i, Matrix.mul_assoc, k, ← Matrix.mul_assoc, i, one_mul]
  obtain ⟨B, hB⟩ := v395425 m
  refine w555943 γ' ▸ w857745 H (w277309 γ') 1 s ⟨w708367.v791575.2 (.of_mul_eq_one _ (w619373 γ').1), rfl, fun x => c _ _ ?_, fun y k => (congrArg (· *ᵥ y)
    (w555943 γ')).symm ▸ p y k⟩ (by decide) ?_
  · rw [← w206999 e (a x).symm, ← w206999 (a _).symm e, ← w555077 e]
    exact congrArg (· * φ) (w787498 (((w229411 D 3).1 γ).1 m).1 _)
  · refine ⟨B.charpoly, B.charpoly_monic, c _ _ ?_⟩
    have k : ∀ P : Polynomial ℤ, Polynomial.aeval (B.map (Int.castRingHom ℚ)) P * φ =
        φ * Polynomial.aeval ((((1 : ℕ) : ℚ) / 3) • (w277309 γ' - 1)) P := fun P => by
      induction P using Polynomial.induction_on with
      | C a => rw [Polynomial.aeval_C, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          Matrix.smul_mul, w883966, Matrix.mul_smul]
      | add _ _ u v => rw [map_add, map_add, w190283 u v]
      | monomial _ _ u =>
        rw [pow_succ, ← mul_assoc, map_mul, map_mul _ (_ * _), Polynomial.aeval_X, Polynomial.aeval_X]
        refine w206999 u ((congrArg (· * φ) (Matrix.ext fun i j => ?_)).trans (w102928 _ (w665977 e w883966)))
        simp [w277309, hB, one_apply, -zsmul_eq_mul]
    refine (k _).symm.trans ?_
    rw [show B.map _ = (Int.castRingHom ℚ).mapMatrix.toIntAlgHom B from rfl, Polynomial.aeval_algHom_apply, aeval_self_charpoly]
    simp
theorem w057925 (s : w651324 D l H φ z) (m : γ ∈ D.w499190 3) (e : w277309 γ * φ = φ * w277309 γ') (f : w277309 γ * l = l * w277309 γ) {y : w295602 H.n ℝ} (hy : y ∈ H.X) :
    (w656176 ℝ γ * w343542 φ = w343542 φ * w656176 ℝ γ' ∧ w656176 ℝ γ *ᵥ z = z) ∧ v089970 γ' y ∈ H.X := by
  obtain ⟨q, -, k⟩ := s.w825663
  have h := w850773 s k
  have a := (((w229411 D 3).1 γ).1 m).1
  have e' : w656176 ℝ γ * w343542 φ = w343542 φ * w656176 ℝ γ' := by rw [← w555943, ← w555943, ← w932100, e, w932100]
  have f' : w343542 l * w656176 ℝ γ = w656176 ℝ γ * w343542 l := by rw [← w555943, ← w932100, ← f, w932100]
  obtain ⟨x, hx, t⟩ := s.w373349.superset (show w656176 ℝ γ *ᵥ (w343542 φ *ᵥ y + z) ∈ w409063 D (w093127 l) from ⟨(w818455 a).2 _ (h.mem y hy),
    (w555077 f' _).trans (congrArg _ (s.w373349.subset ⟨y, hy, rfl⟩).2)⟩)
  replace t : w343542 φ *ᵥ (x - w656176 ℝ γ' *ᵥ y) = w656176 ℝ γ *ᵥ z - z := by
    rw [mulVec_sub, ← w555077 e', sub_eq_sub_iff_add_eq_add, ← mulVec_add, add_comm z]; exact t
  have u : x - w656176 ℝ γ' *ᵥ y = 0 := w128633 H.mem (w382937 fun v => h.inj (by
    rw [← w555077 (h.hom _), t, w550753, sub_mulVec, mulVec_mulVec v (ad _ _ z), h.w684624, ← one_mulVec v, ← (w619373 γ').1, ← mulVec_mulVec,
      ← w555077 e', w555077 (w787498 a z).symm, mulVec_mulVec _ (ad _ _ z), h.w684624]
    simp))
  rw [u, mulVec_zero] at t
  exact ⟨⟨e', sub_eq_zero.1 t.symm⟩, (sub_eq_zero.1 u ▸ hx :)⟩
theorem up (k : w738794) (s : w651324 D l H φ z) (i : D.v463352 D l) (w446746 : l * l = 1) {f : w295602 H.n ℝ → ℂ} (a : H.w750543 f) :
    ∃ F, D.w750543 F ∧ ∀ y ∈ H.X, f y = F (w039537 φ y + z) := by
  obtain ⟨q, -, t⟩ := s.w825663
  have h := w850773 s t
  obtain ⟨ψ, e⟩ := w978337 s.hom.2.1
  obtain ⟨F, p, r⟩ := a
  have w253539 := s.w373349.subset ⟨_, w350410, rfl⟩
  have I : Is D.L D.L (w343542 l) (w343542 l) := ⟨by rw [← w932100, w446746, w261683], w381899 i.2.2⟩
  have c : ∀ x, D.co (w343542 φ *ᵥ H.y₀ + z) (w343542 l *ᵥ x) = (w343542 l).map ofReal *ᵥ D.co (w343542 φ *ᵥ H.y₀ + z) x := fun x =>
    (congrArg (D.co · _) w253539.2).symm.trans (I.co _ x)
  have b : ∀ y ∈ H.X, (w343542 ψ).map ofReal *ᵥ D.co (w343542 φ *ᵥ H.y₀ + z) (w343542 φ *ᵥ y + z) = H.co H.y₀ y := fun y m => by
    rw [h.co w350410 m, mulVec_mulVec, ← w709852, ← w932100, e, w261683]; simp
  let T := ((w343542 ψ).map ofReal).mulVecLin ∘ₗ ((2 : ℂ)⁻¹ • (LinearMap.id + ((w343542 l).map ofReal).mulVecLin))
  refine ⟨_, ((k D _ w253539.1).1 _).2 ⟨F ∘ T, p.comp (LinearMap.toContinuousLinearMap T).differentiableOn ?_, fun _ _ => rfl⟩,
    fun y m => (r y m).trans (congrArg F ((b y m).symm.trans (congrArg _ ?_)))⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨w, hw, o⟩ := R.w026007 w253539.1 ⟨x, hx, rfl⟩ ⟨_, i.2.2.2 x hx, c x⟩ (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num) (by norm_num)
    replace o : D.co (w343542 φ *ᵥ H.y₀ + z) w = (2 : ℂ)⁻¹ • (D.co (w343542 φ *ᵥ H.y₀ + z) x + (w343542 l).map ofReal *ᵥ D.co (w343542 φ *ᵥ H.y₀ + z) x) :=
      o.trans (funext fun i => by simp [mul_add]; rfl)
    obtain ⟨y, m, rfl⟩ := s.w373349.superset ⟨hw, R.w890760 w253539.1 (i.2.2.2 w hw) hw ((c w).trans ((by
      rw [o, mulVec_smul, mulVec_add, mulVec_mulVec, I.w382967, one_mulVec, add_comm] : _ = D.co (w343542 φ *ᵥ H.y₀ + z) w)))⟩
    exact ⟨y, m, (b y m).symm.trans (congrArg _ o)⟩
  · have := c (w343542 φ *ᵥ y + z)
    rw [show w343542 l *ᵥ (w343542 φ *ᵥ y + z) = w343542 φ *ᵥ y + z from (s.w373349.subset ⟨y, m, rfl⟩).2] at this
    change _ = (2 : ℂ)⁻¹ • (D.co (w343542 φ *ᵥ H.y₀ + z) (w343542 φ *ᵥ y + z) + _ *ᵥ D.co (w343542 φ *ᵥ H.y₀ + z) (w343542 φ *ᵥ y + z))
    rw [← this]; module
theorem w377887 (cn : w731612) (k : w738794) (w857745 : w260610) : w894958 := fun n q => by
  refine ⟨q.den * n.factorial, max 1 q.num.natAbs * n.factorial, by positivity, by positivity, fun D H l φ z w807418 _ i w446746 s t => ?_⟩
  have h := w850773 s t
  have q0 := Rat.num_pos.2 (w261572 s t)
  have w085426 : (q.den : ℝ) * q = (max 1 q.num.natAbs : ℕ) := by
    rw [max_eq_right (Int.natAbs_pos.2 q0.ne'), Nat.cast_natAbs, abs_of_pos q0]
    exact_mod_cast q.den_mul_eq_num
  obtain ⟨u, u1, w780697, w991243⟩ := w101469 h cn k
  refine ⟨fun f => ⟨up k s i w446746, fun ⟨F, a, b⟩ => (h.w499379 k a).imp fun G c => ⟨c.1, fun y m => (b y m).trans (c.2 y m)⟩⟩,
    u ^ (q.den * n.factorial), pow_mem (S := w964983.P.w902096 H) u1 _, w964983.P.w887782 (pow_mem (S := w964983.P.w902096 H) w780697 _)
      fun y _ => (inv_pow _ _).symm, fun y m => ⟨?_, fun γ g γ' e f => ?_⟩⟩
  · rw [pow_mul (v376252 H y), ← h.w744003.v376252 cn rfl w085426 m, ← pow_mul, Pi.pow_apply, norm_pow, pow_right_comm, ← mul_pow, (w991243 y m).2.1]
    rfl
  have a := w818455 (((w229411 D 3).1 γ).1 g).1
  have b := w057925 s g e f m
  have c := (w991243 y m).2.2 _ (v089970 γ' y) (Z.w384949.w731153 a.1) (w678249 b.1 y ▸ Z.w384949.w104969 a (h.mem y m))
  have d := w532367 (D := w964983.P.w744003 (h.mem _ w350410)) h.w744003 cn rfl w085426 (w264008 _ g)
    (v105279 w857745 s.hom.1 s.hom.2.1 (fun x => (s.hom.2.2 x).1) g e fun y m => (w057925 s g e f m).2) b.1 w807418 m
  rw [w636683, w636683, Pi.pow_apply, Pi.pow_apply, ← mul_pow]
  exact (congrArg (· ^ _) c).trans ((mul_pow _ _ _).trans (congrArg (· * _) d))
end w581521.w569026.w544176
