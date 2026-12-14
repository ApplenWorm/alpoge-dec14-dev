import P.M45429

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w449706
open Matrix w581521.L w581521.w926680 w581521.w926680.A w581521.w926680.U w581521.w569026.w708367 Submodule
open w240050.w620167 (w823596 w347119 v959090 w287158)
open W (w137743 w093127 w039537 v699051 w748115 w921278 w213904 w739545 w467740 w409063 w997872 w056596)
open N.A (w553413 w111766 w857025)
open N.w931005 (w374330 v401834 w128473)
open NormedSpace (exp)
open scoped N.w931005
section
variable {D₀ H₀ D H : w063846} {t₀ : w427199 D₀.n ℚ} {φ₀ : Matrix (Fin D₀.n) (Fin H₀.n) ℚ} {w652736 : Matrix (Fin H₀.n) (Fin D₀.n) ℚ} {c₀ : w295602 D₀.n ℝ}
  {q : ℚ} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {l π : w427199 D.n ℚ} {N X : ℕ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
  {ψ : Matrix (Fin H.n) (Fin D.n) ℚ}
theorem w238144 {n : ℕ} : Function.Injective (w729349 (n := n)) := fun _ _ e => funext fun i => Rat.cast_injective (congrFun e i)
theorem w004446 {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) : ∃ N, w921278 N A := ⟨_, _, Finset.prod_pos fun p _ => (A p.1 p.2).pos, le_rfl,
  fun i j => Finset.dvd_prod_of_mem (fun p : Fin a × Fin b => (A p.1 p.2).den) (Finset.mem_univ (i, j))⟩
theorem w694301 {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} {k : ℕ} (p : 0 < k) (l : k ≤ N) (h : ∀ x, ∃ y, w684624 y = (k : ℚ) • A *ᵥ w684624 x) :
    w921278 N A := w773418.2 ⟨k, p, l, fun i j => let ⟨y, e⟩ := h (Pi.single j 1)
  Subring.mem_bot.2 ⟨y i, (congrFun e i).trans (by rw [w360149]; simp)⟩⟩
theorem w093005 (h : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (e : ψ * φ = 1) (q : ℚ) (u v) :
    ((1 - q • (φ * ψ)) * ad D.L ℚ (φ *ᵥ u) * ad D.L ℚ (φ *ᵥ v)).trace = u ⬝ᵥ (φᵀ * w825663 D.L ℚ * φ - q • w825663 H.L ℚ) *ᵥ v := by
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    w891079, w891079, sub_mul, sub_mul, trace_sub, one_mul, smul_mul_assoc, smul_mul_assoc, trace_smul, Matrix.mul_assoc φ,
    Matrix.mul_assoc φ, trace_mul_comm φ, Matrix.mul_assoc _ _ φ, ← h, ← Matrix.mul_assoc, Matrix.mul_assoc ψ, ← h, ← Matrix.mul_assoc, e, one_mul]
theorem w122443 (A B : w427199 D.n ℚ) (u v) : (1 * ad D.L ℚ (A *ᵥ u) * ad D.L ℚ (B *ᵥ v)).trace = u ⬝ᵥ (Aᵀ * w825663 D.L ℚ * B) *ᵥ v := by
  rw [one_mul, ← w891079, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
variable (Y : w915273 D₀ H₀ t₀ φ₀ w652736 c₀ q)
section
include Y
theorem w915273.v958648 : ∀ ω ∈ w137743 D₀, ω * (φ₀ * w652736) = φ₀ * w652736 * ω := fun ω w => by
  obtain ⟨ω', w', e⟩ := Y.S.w481399.1 ω w
  rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc, v179057 Y.q0.ne' Y.p (w708367.v276023 w).w825663 (w708367.v276023 w').w825663 e]
theorem w915273.w846178 : ∃ R : ℕ, c₀ ∈ span ℝ (w381933 D₀ t₀ R) := by
  have : c₀ ∈ w398963 (w581521.N.w931005.w582664 (w065886 D₀ t₀)) := w990276.2 fun f => ⟨(w506176 _ _).trans (congrArg w729349 ((w717446 f _ _).symm.trans (congrArg _ Y.w207706))),
    fun a e => v940888 (w922871 (W := ⊥) (fun a e => (w412362 _ a).trans ((congrArg w729349 ((w194913 f c₀ a).symm.trans (congrArg _ (Y.w337210
      ((w506176 _ a).trans (congrArg w729349 e)))))).trans (funext fun i => by simp [w729349]))) a (w073904 e))⟩
  clear Y
  induction this using span_induction with
  | zero => exact ⟨0, zero_mem _⟩
  | smul _ _ _ a => exact a.imp fun _ => smul_mem _ _
  | add _ _ _ _ a b => exact let ⟨i, a⟩ := a; let ⟨j, b⟩ := b; ⟨_, add_mem (w768379 (le_max_left i j) a) (w768379 (le_max_right i j) b)⟩
  | mem _ a =>
    obtain ⟨z, a, rfl⟩ := a
    obtain ⟨k, w450000, -, e⟩ := w528726 (w004446 (diagonal z)).choose_spec
    exact ⟨_, (smul_mem_iff _ (Nat.cast_ne_zero.2 w450000.ne' : (k : ℝ) ≠ 0)).1 (subset_span ⟨(e 1).imp fun y e => (congrArg w729349 e).trans
      (funext fun i => by simp [w729349, w684624, mulVec_diagonal]), smul_mem _ _ a, Nat.le_ceil _⟩)⟩
end
variable (tt : t₀ * t₀ = 1) (s₀ : v699051 D₀) (s : v699051 D) (b : w748115 D₀ D ι N X) (xl : w060009 ι l t₀) (w555256 : w060009 ι π (φ₀ * w652736))
include tt
theorem w383868 (v) : w343542 t₀ *ᵥ w343542 (1 + t₀) *ᵥ v = w343542 (1 + t₀) *ᵥ v := by rw [mulVec_mulVec, ← w932100, mul_add, mul_one, tt, add_comm]
include b xl
theorem w402252 {a} (h : w729349 a ∈ w065886 D₀ t₀) : w343542 ι *ᵥ w729349 a ∈ w065886 D l := ⟨(w365676 xl.1 _).trans (congrArg _ h.1), fun v e => by
  have := congrArg (w343542 · *ᵥ v) (w060009.eq b ((w060009.ad b a).mul (w060009.v122109.add xl)) (w060009.v122109.smul 0) (w148765 (w246276 fun u => by
    rw [w932100, ← mulVec_mulVec, ← w691207, w088065, Rat.cast_zero, zero_smul, zero_mulVec]; exact v940888 (h.2 _ (w383868 tt u)))))
  simp only [w932100, ← mulVec_mulVec, ← w691207, ← w506176, w088065] at this
  rw [w283705, add_mulVec, w261683, one_mulVec, e, Rat.cast_zero, zero_smul, zero_mulVec, ← two_smul ℝ v, mulVec_smul] at this
  exact v940888 ((smul_eq_zero_iff_right two_ne_zero).1 this)⟩
include Y
theorem w215005 : l * l = 1 ∧ D.v463352 D l := by
  have w446746 := w060009.eq b (xl.mul xl) .v122109 tt
  have w168457 : w954675 D.L l := fun x => by simpa using w060009.w463762 b xl .v122109 .v122109 .v122109 xl xl (fun x => by simpa using Y.i.2.2.1 x) x
  have m := b.2.2.2.1 _ (Y.v509008 w347119).1
  exact ⟨w446746, v791575.2 (.of_mul_eq_one _ w446746), rfl, w168457, fun y => v959090 (g := w343542 l) (w904604 w168457) (g' := w343542 l) (by rw [← w932100, w446746, w261683]) m
    (Set.mem_of_eq_of_mem ((w365676 xl.1 _).trans (congrArg _ (Y.v509008 w347119).2)) m)⟩
include w555256 in
theorem v708161 (w924829 : F.w311857) (sp : w234091.w792789) : ∃ (H : w063846) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (ψ : Matrix (Fin H.n) (Fin D.n) ℚ),
    φ * ψ = π ∧ ψ * φ = 1 ∧ w921278 1 φ ∧ (∀ k N (B : Matrix (Fin H.n) (Fin k) ℚ), w921278 N (φ * B) → w921278 N B) ∧
    (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ ∧ ad D.L ℝ (w343542 ι *ᵥ c₀) *ᵥ w729349 (φ *ᵥ x) = 0) ∧
    w343542 φ *ᵥ H.y₀ = w343542 ι *ᵥ w343542 φ₀ *ᵥ H₀.y₀ ∧ (fun x => w039537 φ x + w343542 ι *ᵥ c₀) '' H.X = w409063 D (w093127 l) := by
  have pf : φ₀ * w652736 * φ₀ = φ₀ := by rw [Matrix.mul_assoc, Y.v414535, Matrix.mul_one]
  have pp := w060009.eq b (w555256.mul w555256) w555256 (by rw [← Matrix.mul_assoc, pf])
  have lp := w060009.eq b (xl.mul w555256) w555256 (by rw [← Matrix.mul_assoc, Y.v725549])
  have w437510 := w060009.w463762 b w555256 w555256 (w060009.v122109.add xl) .v122109 w555256 (w060009.v122109.add xl) fun x => w148765 (w246276 fun v => by
    simp only [one_mul, w932100, ← mulVec_mulVec, ← w691207, ← w506176]
    rw [w605519, show ad D₀.L ℝ _ *ᵥ _ = _ from Y.w816711 (w383868 tt v) _, ← mulVec_neg, Y.v385814])
  have w542547 : ∀ v ∈ LinearMap.range π.mulVecLin, ∀ a, l *ᵥ a = a → ad D.L ℚ v *ᵥ a ∈ LinearMap.range π.mulVecLin := by
    rintro _ ⟨u, rfl⟩ a e
    have := congrArg (· *ᵥ a) (w437510 u)
    simp only [← mulVec_mulVec, add_mulVec, one_mulVec, e, ← two_smul ℚ a, mulVec_smul] at this
    exact ⟨_, smul_right_injective _ two_ne_zero this⟩
  have w917840 : ∀ v ∈ w398963 (LinearMap.range π.mulVecLin), ∀ a, w343542 l *ᵥ a = a → ⁅a, v⁆ ∈ w398963 (LinearMap.range π.mulVecLin) := fun v m a e =>
    lie_skew a v ▸ neg_mem (w359305 (fun v m a e => w663332 (w542547 v m a e)) v m a (w073904 e))
  have fr : ∀ v ∈ w398963 (LinearMap.range π.mulVecLin), w343542 l *ᵥ v = v := fun v m => by
    obtain ⟨u, rfl⟩ := w306287.1 m
    rw [mulVec_mulVec, ← w932100, lp]
  obtain ⟨x₀, x1, w838305, w862646⟩ : ∃ x ∈ D.X, w343542 l *ᵥ x = x ∧ x = w343542 ι *ᵥ w343542 φ₀ *ᵥ H₀.y₀ + w343542 ι *ᵥ c₀ :=
    ⟨_, b.2.2.2.1 _ (Y.v509008 w347119).1, (w365676 xl.1 _).trans (congrArg _ (Y.v509008 w347119).2), mulVec_add _ _ _⟩
  have w684624 : w343542 ι *ᵥ c₀ ∈ w065886 D l := (span_le (p := (w065886 D l).comap (w343542 ι).mulVecLin)).2 (by
    rintro _ ⟨⟨_, rfl⟩, a, -⟩; exact w402252 tt b xl a) Y.w846178.choose_spec
  generalize w343542 ι *ᵥ c₀ = c at w862646 w684624
  have w831843 : D.w496948 (LinearMap.range π.mulVecLin) x₀ := ⟨x1, fun v m a k => w542547 v m a (w238144 ((w506176 _ _).symm.trans (fr _ (w663332 k)))),
    fun v m => w917840 _ (w663332 m) _ w838305⟩
  have mU : ∀ ω ∈ w137743 D, ∀ a, ω *ᵥ ι *ᵥ φ₀ *ᵥ a ∈ LinearMap.range π.mulVecLin := fun ω w a =>
    ⟨_, (w555256.v481252 w _).trans (by rw [mulVec_mulVec a, pf])⟩
  have w107538 : D.w107538 (LinearMap.range π.mulVecLin) = _ := le_antisymm (span_le.2 fun _ ⟨u, p, v, r, e⟩ => e ▸ w831843.2.1 u p v r) (by
    rintro _ ⟨v, rfl⟩
    refine gen b (P := (D.w107538 _).comap π.mulVecLin) (fun ω w x => show π *ᵥ _ ∈ D.w107538 _ from ?_) v
    rw [w555256.v481252 w, ← mulVec_mulVec]
    refine (span_le (p := (D.w107538 _).comap (ω.mulVecLin ∘ₗ ι.mulVecLin ∘ₗ φ₀.mulVecLin))).2 ?_ ((w053672 Y.S.hom.1).ge (mem_top (x := w652736 *ᵥ x)))
    rintro _ ⟨u, -, v, -, rfl⟩
    refine subset_span ⟨_, mU ω w u, _, mU 1 v439092 v, show ω *ᵥ ι *ᵥ φ₀ *ᵥ _ = _ from ?_⟩
    rw [mulVec_mulVec v, (Y.S.hom.2.2 u).1, ← mulVec_mulVec, mulVec_mulVec _ ι, b.2.2.1, ← mulVec_mulVec, (w708367.v276023 w).ad, one_mulVec,
      ← mulVec_mulVec])
  obtain ⟨H, Φ, w674330, w399631, w514551, w532452⟩ := Top.w782741.w852375 w924829 sp w831843 w107538
  have w094317 := (Top.w782741.w352397 w514551).trans (LinearMap.range_eq_map _).symm
  have inj : Function.Injective (w622489 Φ).mulVec := LinearMap.ker_eq_bot.1 (Top.w782741.w544209 w674330)
  choose f e using fun j => w094317.le ⟨Pi.single j 1, rfl⟩
  have e1 : w622489 Φ * (of f)ᵀ = π := Matrix.ext fun i j => (congrFun (e j) i).trans (by simp)
  have h := Top.w782741.w075682 w399631 ℚ
  have m : ∀ u, w343542 (w622489 Φ) *ᵥ u ∈ w398963 (LinearMap.range π.mulVecLin) := fun u => w094317 ▸ w306287.2 ⟨u, rfl⟩
  have w552650 : w343542 ι *ᵥ w343542 φ₀ *ᵥ H₀.y₀ ∈ w398963 (LinearMap.range π.mulVecLin) := w306287.2 ⟨_, (w365676 w555256.1 (w343542 φ₀ *ᵥ H₀.y₀)).trans
    (by rw [mulVec_mulVec H₀.y₀ (w343542 (φ₀ * w652736)), ← w932100, pf])⟩
  have w253539 : w343542 (w622489 Φ) *ᵥ H.y₀ = w343542 ι *ᵥ w343542 φ₀ *ᵥ H₀.y₀ := (sub_eq_zero.1 (Top.w782741.w304827 sp w831843 w107538 (sub_mem w552650 (m H.y₀))
    (w796401.2 fun v k => by
      obtain ⟨u, rfl⟩ := w306287.1 (w094317 ▸ k :)
      refine (add_zero _).symm.trans ((congrArg _ (w684624.2 _ (fr _ k)).symm).trans ((mulVec_add _ _ _).symm.trans
        (v940888 ((mulVec_mulVec _ _ _).trans ?_))))
      rw [sub_add_eq_add_sub, ← w862646, Top.w782741.w891840, w532452, zero_mulVec]))).symm
  have ex : ∀ v, exp (ad D.L ℝ (w343542 (w622489 Φ) *ᵥ v)) *ᵥ x₀ = w343542 (w622489 Φ) *ᵥ exp (ad H.L ℝ v) *ᵥ H.y₀ + c := fun v => by
    rw [w862646, mulVec_add, ← w253539, w028914 (w904604 h v), sub_eq_zero.1 (w234091.w763171.w179394 (V := ⊥) (fun _ z => by
      rw [(mem_bot ℝ).1 z, mulVec_zero]; rfl) (w684624.2 _ (fr _ (m v))))]
  refine ⟨H, w622489 Φ, _, e1, v745273 inj (w246276 fun u => ?_), w328507 _, fun k N B d => ?_, fun x => ⟨h x, w506176 _ x ▸ v940888 (w684624.2 _ (fr _ (m _)))⟩,
    w253539, Set.Subset.antisymm ?_ fun x a => ?_⟩
  · obtain ⟨w, k⟩ := w094317.ge ⟨u, rfl⟩
    rw [← Matrix.mul_assoc, e1, Matrix.mul_one, ← mulVec_mulVec, ← show π *ᵥ w = w622489 Φ *ᵥ u from k, mulVec_mulVec, pp]
  · obtain ⟨k, w450000, w456038, d⟩ := w528726 d
    refine w694301 w450000 w456038 fun x => ?_
    obtain ⟨y, d⟩ := d x
    rw [← mulVec_mulVec, ← mulVec_smul] at d
    obtain ⟨z, rfl⟩ := (w514551 y).1 (w094317.ge ⟨_, d.symm⟩)
    exact ⟨z, inj (Eq.trans (funext fun i => by simp [w581521.w684624, mulVec, dotProduct]) d)⟩
  · rintro _ ⟨y, k, rfl⟩
    obtain ⟨v, -, rfl, -⟩ := w224524 w347119 k
    exact ⟨(ex v ▸ w421469 _ x1 :), (mulVec_add _ _ _).trans (congrArg₂ _ (fr _ (m _)) w684624.1)⟩
  obtain ⟨v, p, rfl, k⟩ := w224524 x1 a.1
  have w456038 : ⁅x₀, v⁆ ∈ w398963 (LinearMap.range π.mulVecLin) := by
    have := k _ (w873925 (w215005 Y tt b xl).2) a.2 w838305
    rw [← lie_skew, w862646, lie_add, w684624.2 v this, add_zero, ← w253539]
    exact neg_mem (w917840 _ (m _) _ this)
  obtain ⟨u, rfl⟩ := w306287.1 (w094317 ▸ (show -⁅x₀, ⁅x₀, v⁆⁆ = v by
    linear_combination (norm := module) (-2⁻¹ : ℝ) • ((w530703 D).w456816 x₀ v).symm.trans p) ▸ neg_mem (w917840 _ w456038 _ w838305) :)
  exact ⟨_, w421469 u w347119, (ex u).symm⟩
end
variable {D₀ H₀ D H : w063846} {t₀ : w427199 D₀.n ℚ} {φ₀ : Matrix (Fin D₀.n) (Fin H₀.n) ℚ} {w652736 : Matrix (Fin H₀.n) (Fin D₀.n) ℚ} {c₀ : w295602 D₀.n ℝ}
  {q : ℚ} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {l π : w427199 D.n ℚ} {N X : ℕ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
  {ψ : Matrix (Fin H.n) (Fin D.n) ℚ}
theorem w287734 {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} (h : A.rank = b) : Function.Injective (w343542 A).mulVec :=
  Top.w782741.w287734 (LinearMap.ker_eq_bot.2 (v857391.1 h))
theorem w387164 (Y : w915273 D₀ H₀ t₀ φ₀ w652736 c₀ q) (tt : t₀ * t₀ = 1) (s₀ : v699051 D₀) (s : v699051 D) (b : w748115 D₀ D ι N X) (xl : w060009 ι l t₀)
    (w555256 : w060009 ι (φ * ψ) (φ₀ * w652736)) (e2 : ψ * φ = 1)
    (hm : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ ∧ ad D.L ℝ (w343542 ι *ᵥ c₀) *ᵥ w729349 (φ *ᵥ x) = 0)
    (w253539 : w343542 φ *ᵥ H.y₀ = w343542 ι *ᵥ w343542 φ₀ *ᵥ H₀.y₀) (w373349 : (fun x => w039537 φ x + w343542 ι *ᵥ c₀) '' H.X = w409063 D (w093127 l)) :
    w915273 D H l φ ψ (w343542 ι *ᵥ c₀) q ∧ φ * (ψ * ι * φ₀) = ι * φ₀ ∧
      ∀ N' X' : ℕ, w921278 N' (ψ * ι * φ₀) → |(w825663 H.L ℤ).det| ≤ X' → w748115 H₀ H (ψ * ι * φ₀) N' X' := by
  have f1 : ∀ u, ψ *ᵥ φ *ᵥ u = u := fun u => by rw [mulVec_mulVec, e2, one_mulVec]
  have inj : Function.Injective φ.mulVec := Function.LeftInverse.injective f1
  have pf : φ * ψ * φ = φ := by rw [Matrix.mul_assoc, e2, Matrix.mul_one]
  have w694113 : φ * (ψ * ι * φ₀) = ι * φ₀ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, w555256.1, Matrix.mul_assoc, Matrix.mul_assoc, Y.v414535, Matrix.mul_one]
  have k : φᵀ * w825663 D.L ℚ * φ = q • w825663 H.L ℚ := sub_eq_zero.1 (w307637 fun u v => by
    have := w761350 b s₀ s (w060009.v122109.v121055 (w555256.smul q)) w555256 w555256 (fun x y => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, w093005 (fun x => (Y.S.hom.2.2 x).1) Y.v414535, Y.k]; simp) (φ *ᵥ u) (φ *ᵥ v)
    rw [mulVec_mulVec, mulVec_mulVec, pf, w093005 (fun x => (hm x).1) e2] at this
    simpa using this)
  have p : q • w825663 H.L ℚ * ψ = φᵀ * w825663 D.L ℚ := by
    have := congrArg (φᵀ * ·) (w307637 (B := 0) fun u v => (w122443 _ _ u v).symm.trans ((w761350 b s₀ s .v122109 w555256 (w060009.v122109.v121055 w555256) (fun x y => by
      rw [w122443, transpose_mul, Matrix.mul_assoc w652736ᵀ, ← Y.p, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc w652736, Y.v414535]
      simp) u v).trans (by simp)))
    simp only [← Matrix.mul_assoc, ← transpose_mul, pf, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_zero, k] at this
    exact (sub_eq_zero.1 this).symm
  have c1 : ∀ ω ∈ w137743 D, ω * φ = φ * (ψ * ω * φ) := fun ω w => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← w555256.2 ω w, Matrix.mul_assoc, pf]
  have c2 : ∀ ω ∈ w137743 D, ψ * ω * φ ∈ w137743 H := fun ω w z => v745273 inj (by
    rw [← Matrix.mul_assoc, ← c1 ω w, Matrix.mul_assoc, (hm z).1, ← Matrix.mul_assoc, w, ← Matrix.mul_assoc φ, (hm z).1,
      Matrix.mul_assoc _ φ, ← c1 ω w, Matrix.mul_assoc])
  generalize ψ * ι * φ₀ = ι' at w694113
  have w033666 : ∀ u, φ *ᵥ ι' *ᵥ u = ι *ᵥ φ₀ *ᵥ u := fun u => by rw [mulVec_mulVec, w694113, mulVec_mulVec]
  have hg : ∀ P : w508236 H.n, (∀ ω ∈ w137743 D, ∀ x, (ψ * ω * φ) *ᵥ ι' *ᵥ x ∈ P) → ∀ v, v ∈ P := fun P h v =>
    f1 v ▸ gen b (P := P.comap ψ.mulVecLin) (fun ω w x => show ψ *ᵥ _ ∈ P by
      rw [← f1 (ψ *ᵥ _), mulVec_mulVec _ φ, w555256.v481252 w, ← mulVec_mulVec, ← w033666]
      simpa only [← mulVec_mulVec] using h ω w _) (φ *ᵥ v)
  have w910061 : ∀ N' X' : ℕ, w921278 N' ι' → |(w825663 H.L ℤ).det| ≤ X' → w748115 H₀ H ι' N' X' := fun N' X' d o => ⟨d,
    v857391.2 fun u v e => v857391.1 Y.S.hom.2.1 (v857391.1 b.2.1 (by rw [← w033666, ← w033666]; exact congrArg _ e)), fun x => v745273 inj (by
      rw [← Matrix.mul_assoc, w694113, Matrix.mul_assoc, (Y.S.hom.2.2 x).1, ← Matrix.mul_assoc, b.2.2.1, ← Matrix.mul_assoc φ, (hm _).1,
        Matrix.mul_assoc _ φ, w694113, w033666, Matrix.mul_assoc]), fun y m => by
      obtain ⟨y', m', e⟩ := w373349.ge ⟨b.2.2.2.1 _ (Y.v509008 m).1, (w365676 xl.1 _).trans (congrArg _ (Y.v509008 m).2)⟩
      exact (w287734 (v857391.2 inj) ((add_right_cancel (e.trans (mulVec_add _ _ _))).trans (by
        change w343542 ι *ᵥ _ = w343542 φ *ᵥ w343542 ι' *ᵥ y
        rw [mulVec_mulVec, mulVec_mulVec, ← w932100, ← w932100, w694113])) ▸ m' :), o,
    fun v _ => hg _ (fun ω w x => subset_span (by exact ⟨_, x, c2 ω w, rfl⟩)) v⟩
  have w915672 : ∀ ω' ∈ w137743 H, ∃ ω ∈ w137743 D, ω * φ = φ * ω' := fun ω' w' => by
    have b' := w910061 _ _ (w004446 ι').choose_spec (Int.natCast_natAbs _).ge
    obtain ⟨x, σ, x0, s1, s2, w624511⟩ := v532100 Y.S.hom.1
    obtain ⟨t, t1, t2, -⟩ := (w708367.ext Y.S.hom.1 s1).choose_spec H ι' _ _ b'
    obtain ⟨ω, w, e⟩ := hg (((w176785 D).toSubmodule.map (ψ.mulVecLin ∘ₗ toLin'.toLinearMap.flip (φ *ᵥ ι' *ᵥ x))).comap t.mulVecLin)
      (fun ω w z => by
      obtain ⟨α, a, a1⟩ := w624511 z
      obtain ⟨α', a', a2⟩ := Y.S.w481399.2 α a
      obtain ⟨β, a, a3⟩ := w810760 s₀ b a'
      refine ⟨_, v015092.2 (w040872 w a), show ψ *ᵥ (ω * β) *ᵥ _ = t *ᵥ _ from ?_⟩
      rw [w060009.v481252 ⟨t1, t2⟩ (c2 ω w), ← a1, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, w033666, w033666, mulVec_mulVec _ β, ← a3,
        mulVec_mulVec x φ₀, ← a2, ← mulVec_mulVec, ← mulVec_mulVec]) (ω' *ᵥ ι' *ᵥ x)
    have k := w042137 w' (c2 ω (v015092.1 w))
    refine ⟨ω, v015092.1 w, (c1 ω (v015092.1 w)).trans (congrArg _ (sub_eq_zero.1 (v584265 b' (fun _ u => (w708367.v276023 u).v473848 (w708367.v276023 k)) (by simp)
      ((w105234 Y.S.hom.1 (fun z => ⟨_, by rw [Matrix.mul_assoc, b'.2.2.1, ← Matrix.mul_assoc, k, Matrix.mul_assoc]⟩) x0 ?_).trans
        (Matrix.zero_mul _).symm))).symm)⟩
    rw [← mulVec_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_eq_zero]
    exact (e.trans ((w060009.v481252 ⟨t1, t2⟩ w' x).trans (by rw [s2]))).symm
  refine ⟨⟨⟨⟨⟨fun e => Y.S.hom.1.1 (w287734 Y.S.hom.2.1 (w287734 b.2.1 (by simp only [← w253539, e, mulVec_zero]))), fun U h => ?_⟩, v857391.2 inj, hm⟩,
    w373349, ⟨fun ω w => ⟨_, c2 ω w, c1 ω w⟩, w915672⟩, q, Y.q0, k⟩, (w215005 Y tt b xl).2, Y.q0, k, p⟩, w694113, w910061⟩
  obtain ⟨ρ, r1, r2, w080042⟩ := w314679 (V := U) fun w m k => w238144 ((w585499 ⟨w347119, fun x _ => h x, fun x m => w359305 (U := ⊤)
    (fun a _ x m => w663332 (h a x m)) _ w889875 _ (w663332 m)⟩ _ (w663332 m) (w630102 k)).trans (funext fun _ => Rat.cast_zero.symm))
  obtain ⟨ω, w, e⟩ := w915672 ρ fun z => (w080042 _ (-ad H.L ℚ z) (by rw [w003932, mul_neg]) fun u m =>
    ⟨h z u m, by rw [neg_mulVec]; exact neg_mem (h z u m)⟩).symm
  replace e : ∀ u, ω *ᵥ φ *ᵥ u = φ *ᵥ ρ *ᵥ u := fun u => by rw [mulVec_mulVec, e, mulVec_mulVec]
  refine (eq_or_ne ω 0).imp (fun z => eq_bot_iff.2 fun u m => inj ?_) fun z => eq_top_iff.2 fun u _ =>
    inj (w084680 s w z (by rw [e, e, r2 _ (r1 u)]) : φ *ᵥ ρ *ᵥ u = φ *ᵥ u) ▸ r1 u
  rw [← r2 u m, ← e, z, zero_mulVec, mulVec_zero]

end w581521.w569026.w449706
