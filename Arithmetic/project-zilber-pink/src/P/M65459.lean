import P.M95075

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w209888.w771673
open Matrix Filter Topology w581521.L w581521.E.w590302 w581521.Z.v080436
open w581521.E (w265173 w625294 v734540)
open w581521.w692049 (w277309 w962158)
open w581521.H (v481252)
open w581521.W (v699051)
variable {n l M N : ℕ} {D : w063846} {α β : w427199 D.n ℚ}

theorem w379283 {H H' a : w427199 n ℝ} (p : H.PosDef) (i : H * H' = 1) (e : (a * (H' * aᵀ * H)).trace = 0) : a = 0 := by
  obtain ⟨B, rfl⟩ : ∃ B : w427199 n ℝ, H = Bᵀ * B := by
    open scoped MatrixOrder in exact CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.posSemidef.nonneg
  have w674330 : B * H' * Bᵀ = 1 := mul_eq_one_comm.1 (by rwa [← mul_assoc])
  have w399631 : H' * Bᵀ * B = 1 := by rw [mul_assoc]; exact mul_eq_one_comm.1 i
  have s : H'ᵀ = H' := left_inv_eq_right_inv (a := Bᵀ * B) (by
    rw [← transpose_one, ← i, transpose_mul, transpose_mul, transpose_transpose]) i
  have : B * a * (H' * Bᵀ) = 0 := trace_mul_conjTranspose_self_eq_zero_iff.1 (by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, s, mul_assoc,
      ← mul_assoc (H' * Bᵀ), ← mul_assoc (H' * Bᵀ), w399631, one_mul, mul_assoc, trace_mul_comm, ← e]
    simp only [mul_assoc])
  rw [← one_mul a, ← mul_one a, ← w399631, mul_assoc _ B, ← mul_assoc a, ← mul_assoc B, ← mul_assoc B, this, zero_mul, mul_zero]
theorem w643822 (S : Submonoid (w427199 D.n ℚ)) (i : ∀ α ∈ S, D.v463352 D α) (s : ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ (S : Set (w427199 D.n ℚ)))
    (m : α ∈ Submodule.span ℚ (S : Set (w427199 D.n ℚ))) (e : ∀ β ∈ S, (α * β).trace = 0) : α = 0 := by
  obtain ⟨A, hA⟩ : ∃ A : Subalgebra ℚ (w427199 D.n ℚ), ∀ a, a ∈ A ↔ a ∈ Submodule.span ℚ (S : Set (w427199 D.n ℚ)) :=
    ⟨Algebra.adjoin ℚ S, fun a => by rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq]⟩
  have k := nonsing_inv_mul _ (w084195 (R := ℚ) D.mem).isUnit
  have m' : (w825663 D.L ℚ)⁻¹ * αᵀ * w825663 D.L ℚ ∈ A := by
    clear e
    induction m using Submodule.span_induction with
    | zero => simpa using zero_mem A
    | add a b _ _ p q => simpa only [transpose_add, mul_add, add_mul] using add_mem p q
    | smul c a _ p => simpa only [transpose_smul, mul_smul_comm, smul_mul_assoc] using A.smul_mem p c
    | mem a p =>
      have u : (w825663 D.L ℚ)⁻¹ * aᵀ * w825663 D.L ℚ * a = 1 := by rw [mul_assoc _ aᵀ, mul_assoc, w973862 (i a p), k]
      obtain ⟨b, hb⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (LinearMap.mulLeft ℚ
        (⟨a, (hA a).2 (Submodule.subset_span p)⟩ : A)) from fun x y z => Subtype.ext
          (((isUnit_iff_isUnit_det a).2 (w823828 (i a p))).mul_left_cancel (congrArg Subtype.val z))) 1
      rw [left_inv_eq_right_inv u (congrArg Subtype.val hb)]
      exact b.2
  obtain ⟨A', a1, a2⟩ : ∃ A' : Subalgebra ℝ (w427199 D.n ℝ), (∀ a ∈ A, v083616 ℝ a ∈ A') ∧ ∀ b ∈ A', (v083616 ℝ α * b).trace = 0 := by
    refine ⟨Algebra.adjoin ℝ (A.toSubmonoid.map (v083616 ℝ)), fun a p => Algebra.subset_adjoin ⟨a, p, rfl⟩, fun b p => ?_⟩
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at p
    refine (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ (v083616 ℝ α)))).2 ?_ p
    rintro _ ⟨a, q, rfl⟩
    have : (α * a).trace = 0 := (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ α))).2
      e ((hA a).1 q)
    exact (congrArg Matrix.trace (map_mul (v083616 ℝ) α a)).symm.trans ((map_sum (Rat.castHom ℝ) _ _).symm.trans
      ((congrArg _ this).trans (map_zero _)))
  have t : w178655 D.L D.y₀ ∈ A' := add_mem (one_mem _) (A'.smul_mem (pow_mem (show ad D.L ℝ D.y₀ ∈ A' by
    rw [w945512]
    exact (w934931 (U := ⊤) (W := A'.toSubmodule.comap (w447472 D.L ℝ))).2 (fun x _ => show w447472 D.L ℝ (w729349 x) ∈ A' by
      rw [← w945512, w691207]; exact a1 _ ((hA _).2 (s x))) w889875) 2) 2)
  have e1 := a2 _ (mul_mem (mul_mem t (a1 _ m')) t)
  have w456038 := congrArg (v083616 ℝ) (mul_eq_one_comm.1 k)
  rw [map_mul, map_mul, w367697] at e1
  rw [map_mul, map_one, w367697] at w456038
  refine Matrix.map_injective (f := Rat.castHom ℝ) Rat.cast_injective ((w379283 (H := -(w825663 D.L ℝ * w178655 D.L D.y₀))
    (H' := -(w178655 D.L D.y₀ * v083616 ℝ (w825663 D.L ℚ)⁻¹)) (a := v083616 ℝ α) D.mem.2 (by
      rw [neg_mul_neg, mul_assoc, ← mul_assoc (w178655 D.L D.y₀), w310680 D.mem.1, one_mul, w456038]) ?_).trans (map_zero (v083616 ℝ)).symm)
  rw [neg_mul, neg_mul_neg, ← e1]
  simp only [mul_assoc]
  rfl

variable [Fact l.Prime]
theorem w998394 (h : α ∈ w265173 D l M) : D.v463352 D α := w971319 h.2.1.choose_spec.2.1.isUnit h.1.1 h.1.2
theorem w492209 (h : α ∈ w265173 D l M) (h' : β ∈ w265173 D l M) : α * β ∈ w265173 D l M := by
  obtain ⟨γ, m, e⟩ := (v482476 l D M).mul_mem ⟨α, h, rfl⟩ ⟨β, h', rfl⟩
  rwa [show α * β = γ from Matrix.map_injective (f := Rat.castHom ℚ_[l]) Rat.cast_injective ((map_mul (v083616 ℚ_[l]) α β).trans e)]
theorem w112410 (h : α ∈ w265173 D l M) : w231743 (w447730 l) α := let ⟨_, _, _, _, a, _⟩ := (w933283 (Fact.out : l.Prime).pos).1 h; a
theorem w203602 (h : α ∈ w265173 D l M) : α⁻¹ ∈ w265173 D l M := by
  obtain ⟨-, α', B, i, a, a', b, e⟩ := (w933283 (Fact.out : l.Prime).pos).1 h
  obtain rfl := inv_eq_right_inv i
  refine (w933283 (Fact.out : l.Prime).pos).2 ⟨(w886663 (w998394 h)).2.2, α, -(B * α⁻¹), mul_eq_one_comm.1 i, a', a,
    fun p q => neg_mem (b.mul a' p q), ?_⟩
  generalize α⁻¹ = α' at i
  rw [e, add_mul, one_mul, smul_mul_assoc] at i
  rw [smul_neg, ← i, add_neg_cancel_right]
theorem w226720 {A : w427199 n ℚ} (h : w231743 (w447730 l) A) {c : ℚ} (m : c ∈ w447730 l) (d : ‖(c : ℚ_[l])‖ * ‖v083616 ℚ_[l] A‖ ≤ 1) : ∃ B, w277309 B = c • A := by
  choose B hB using fun i j => w573527 (mul_mem m (h i j)) (by
    rw [Rat.cast_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left ((w968726 (norm_nonneg _)).1 le_rfl i j) (norm_nonneg _)).trans d)
  exact ⟨of B, Matrix.ext fun i j => (hB i j).symm⟩
theorem w789942 (c : M.Coprime l) (h : α ∈ w265173 D l M) {j : ℕ} (d : ‖v083616 ℚ_[l] α - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ j) :
    ∃ γ ∈ D.w499190 (M * l ^ j), w430843 γ = α := by
  obtain ⟨-, -, B, -, -, -, b, e⟩ := (w933283 (Fact.out : l.Prime).pos).1 h
  have q0 : (l : ℚ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  rw [e, map_add, map_one, add_sub_cancel_left, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul,
    Padic.norm_natCast_eq_one_iff.2 c.symm, one_mul] at d
  obtain ⟨S, hS⟩ := w226720 b (c := ((l : ℚ) ^ j)⁻¹) ⟨j, 1, by rw [mul_inv_cancel₀ q0, Int.cast_one]⟩ (by
    rw [Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast, norm_inv, norm_pow]; exact (inv_mul_le_one₀ (pow_pos w575353 j)).2 d)
  exact w728312 (w998394 h) ⟨S, hS⟩ (by
    rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_mul, Nat.cast_pow, mul_smul, smul_inv_smul₀ q0]; exact e)
theorem w811600 {A : Set (w427199 D.n ℚ)} {R : ℝ} (h : ∀ α ∈ A, α ∈ w265173 D l M ∧ ‖v083616 ℚ_[l] α‖ ≤ R) : w083006 (l := l) A := by
  obtain ⟨j, a, b⟩ := ((v952861 (l := l) R one_pos).and (v952861 (l := l) (‖v083616 ℚ_[l] (w825663 D.L ℚ)⁻¹‖ * R * ‖v083616 ℚ_[l] (w825663 D.L ℚ)‖)
    one_pos)).exists
  refine ⟨j, fun α m => ?_⟩
  obtain ⟨u, r⟩ := h α m
  have k : ∀ {A : w427199 D.n ℚ} {R : ℝ}, w231743 (w447730 l) A → ‖v083616 ℚ_[l] A‖ ≤ R → ‖(l : ℚ_[l])‖ ^ j * R < 1 →
      ∃ B, w277309 B = ((l ^ j : ℕ) : ℚ) • A := fun p q s => w226720 p (natCast_mem _ _) (by
    rw [Rat.cast_natCast, Nat.cast_pow, norm_pow]; exact (mul_le_mul_of_nonneg_left q (by positivity)).trans s.le)
  obtain ⟨B, hB⟩ := k (w112410 u) r a
  obtain ⟨B', hB'⟩ := k (w112410 (w203602 u)) (by
    rw [inv_eq_left_inv (A := α) (B := (w825663 D.L ℚ)⁻¹ * αᵀ * w825663 D.L ℚ) (by
      rw [mul_assoc _ αᵀ, mul_assoc, w973862 (w998394 u), nonsing_inv_mul _ (w084195 D.mem).isUnit]), map_mul, map_mul]
    have w669257 := (norm_nonneg _).trans r
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((w968726 w669257).2 fun i j => (w968726 w669257).1 r j i) (norm_nonneg _))) (norm_nonneg _))) b
  exact ⟨pow_pos (Fact.out : l.Prime).pos j, (w823828 (w998394 u)).ne_zero, B, B', hB, hB'⟩

theorem w187647 (w236842 : w240050.w980100.w912355) (ta : w646979) (bu : w243012) (id : w660895) (s : v699051 D) (M0 : 0 < M) (c : M.Coprime l) {j : ℕ}
    (w654583 : 3 ∣ M * l ^ j) {𝒲} (cl : w234091.w056596 D (M * l ^ j) 𝒲) (ne : 𝒲.Nonempty) (w974855 : 𝒲 ≠ D.X) :
    w083006 (l := l) {α ∈ w265173 D l M | v481252 D α '' 𝒲 ⊆ 𝒲} := by
  have p0 := (Fact.out : l.Prime).pos
  have w314287 : 0 < M * l ^ j := by positivity
  have lv : ∀ γ ∈ D.w499190 (M * l ^ j), w430843 γ ∈ w265173 D l M ∧ v481252 D (w430843 γ) '' 𝒲 ⊆ 𝒲 := fun γ g =>
    ⟨w573008 p0 (w234091.w912113 (dvd_mul_right _ _) g), Set.image_subset_iff.2 fun y m => cl.2.le ⟨γ, g, y, m, w442933 γ y⟩⟩
  obtain ⟨S, hS⟩ : ∃ S : Submonoid (w427199 D.n ℚ), ∀ α, α ∈ S ↔ α ∈ w265173 D l M ∧ v481252 D α '' 𝒲 ⊆ 𝒲 :=
    ⟨⟨⟨{α ∈ w265173 D l M | v481252 D α '' 𝒲 ⊆ 𝒲}, fun a b => ⟨w492209 a.1 b.1, Set.image_subset_iff.2 fun y m =>
      a.2 ⟨_, b.2 ⟨y, m, rfl⟩, (w873907 _ _ y).symm⟩⟩⟩, Set.mem_of_eq_of_mem w533388.symm (lv 1 (one_mem _))⟩, fun _ => Iff.rfl⟩
  have sp := w907363 w236842 (w597550 s) w314287 w654583
  obtain ⟨R, hR⟩ := bu ℚ_[l] D.n (S.map (v083616 ℚ_[l])) (fun a m e => Matrix.ext fun p q =>
      (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun₂ (w643822 S (fun α m => w998394 ((hS α).1 m).1) (fun x =>
        Submodule.span_le.2 (by
          rintro _ ⟨γ, g, rfl⟩
          exact sub_mem (Submodule.subset_span ((hS _).2 (lv γ g))) (Submodule.subset_span (one_mem S))) (sp x)) (α := a.map φ) (by
        clear e
        induction m using Submodule.span_induction generalizing φ with
        | zero => exact Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => map_zero φ) (zero_mem _)
        | add a b _ _ u v => exact Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => map_add φ _ _) (add_mem (u φ) (v φ))
        | smul c a _ u => exact u (φ ∘ₗ LinearMap.mulLeft ℚ c)
        | mem a u =>
          obtain ⟨α, u, rfl⟩ := u
          exact Set.mem_of_eq_of_mem (Matrix.ext fun p q => (congrArg φ (Rat.smul_one_eq_cast ℚ_[l] _).symm).trans
            ((map_smul φ _ _).trans (mul_comm _ _))) (Submodule.smul_mem _ (φ 1) (Submodule.subset_span u))) fun β m => by
        refine Eq.trans ?_ ((congrArg φ (e _ ⟨β, m, rfl⟩)).trans (map_zero φ))
        simp only [Matrix.trace, diag, mul_apply, map_sum]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => (mul_comm _ _).trans ((map_smul φ _ _).symm.trans
          (congrArg φ ((Rat.smul_def _ _).trans (mul_comm _ _))))) p q) (by
    rintro _ ⟨α, m, rfl⟩
    obtain ⟨C, hC, C0⟩ : ∃ C : Submonoid (w427199 D.n ℚ_[l]), (∀ g, g ∈ C ↔ ∀ ε > 0, ∃ α ∈ S, ‖v083616 ℚ_[l] α - g‖ < ε) ∧
        v083616 ℚ_[l] α ∈ C := ⟨(S.map (v083616 ℚ_[l])).topologicalClosure, fun g => Metric.mem_closure_iff.trans (forall₂_congr fun ε e =>
      ⟨fun ⟨_, ⟨α, m, e1⟩, d⟩ => ⟨α, m, by rwa [dist_comm, dist_eq_norm, ← e1] at d⟩,
        fun ⟨α, m, d⟩ => ⟨_, ⟨α, m, rfl⟩, by rwa [dist_comm, dist_eq_norm]⟩⟩), subset_closure ⟨α, m, rfl⟩⟩
    obtain ⟨ε, e, e1, w382577⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ g, w954675 D.L g → ‖g - 1‖ < ε → g ∈ C := by
      obtain ⟨ε, e, H⟩ := E.w541783.w955998 D l _ (w234091.w912113 w654583) sp
      refine ⟨min ε 1, lt_min e one_pos, min_le_right _ _, fun g a d => (hC g).2 fun ε' e' => ?_⟩
      obtain ⟨g', i, -⟩ := w244725 (d.trans_le (min_le_right _ _))
      obtain ⟨γ, m, d'⟩ := H g ⟨IsUnit.of_mul_eq_one _ i, a⟩ ((w015743 e).1 (d.trans_le (min_le_left _ _))) ε' e'
      exact ⟨_, (hS _).2 (lv γ m), (w015743 e').2 d'⟩
    have w563869 : ∀ g, Lie.v298013 D.L g → w625294 ε g 1 → g ∈ C ∧ ∃ g' ∈ C, g * g' = 1 ∧ ‖g'‖ ≤ 1 := fun g a d => by
      replace d := (w015743 e).2 d
      obtain ⟨g', i, -, n'⟩ := w244725 (d.trans_le e1)
      refine ⟨w382577 g a.2 d, g', w382577 g' (w954675.v308409 a.2 i) ?_, i, n'⟩
      rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
      exact (w962180 n' _).trans_lt d
    have w430405 := w998394 ((hS α).1 m).1
    obtain ⟨E, h, σ, k, k', R, w465394, t, w834037, fx, w075445, w919495, cm, eq, hR⟩ := v989340 D.mem (g := v083616 ℚ_[l] α) (g' := v083616 ℚ_[l] α⁻¹)
      (w473014 _ w430405.2.2.1) (by rw [← map_mul, mul_nonsing_inv _ (w823828 w430405), map_one])
    obtain ⟨ν, w095620, w131916⟩ := w838750 (isCompact_closedBall (0 : w427199 D.n ℚ_[l]) R) w919495 fun m =>
      ⟨mem_closedBall_zero_iff.2 (hR m).1, mem_closedBall_zero_iff.2 (hR m).2⟩
    obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.1 w131916 ε e).exists
    have w450665 := w095620 i
    generalize ν i = ν at hi w450665
    have m1 : σ ^ ν ∈ C := by
      have := C.mul_mem (C.pow_mem (C.pow_mem C0 E) ν) (w382577 _ (w011938 w075445 ν) (by rwa [dist_eq_norm] at hi))
      rwa [eq, cm.mul_pow, mul_assoc, pow_mul_pow_eq_one ν (mul_eq_one_comm.1 w919495), mul_one] at this
    obtain ⟨a, sq, ha⟩ := v675756 (K := ℚ_[l]) D.mem h
    obtain ⟨τ, w966285, J, v, w, w847787, el, w691979, w661122, w269440, w080424, e2, w364621⟩ := ta D l M (σ ^ ν) a M0 c ⟨w834037.1.pow ν, w011938 w834037.2 ν⟩ sq
      (fun b hb => ⟨by
        obtain ⟨r, hr⟩ := (ha b hb).1
        clear hi w450665 m1
        induction ν with
        | zero => rw [pow_zero, one_mulVec]
        | succ ν ih => rw [pow_succ, ← mulVec_mulVec, fx b (w450790 t r hr), ih], (ha b hb).2⟩) ε e
    obtain ⟨w456755, v', w998745, w136914, -⟩ := w563869 v w691979 w269440
    obtain ⟨w383109, w', -, w507647, w851052⟩ := w563869 w w661122 w080424
    have w694113 : v083616 ℚ_[l] τ = v * ((σ ^ ν) ^ J * w) * v' := by rw [← mul_assoc v, ← e2, mul_assoc, w136914, mul_one]; rfl
    have q0 : 0 < ‖v083616 ℚ_[l] τ⁻¹‖ + 1 := by positivity
    obtain ⟨β, w142726, d⟩ := (hC _).1 (w694113 ▸ C.mul_mem (C.mul_mem w456755 (C.mul_mem (C.pow_mem m1 J) w383109)) w998745 : v083616 ℚ_[l] τ ∈ C) _
      (div_pos (pow_pos (w575353 (l := l)) j) q0)
    have w664350 := w823828 (w998394 w966285)
    obtain ⟨γ, g, w033666⟩ := w789942 c (w492209 ((hS β).1 w142726).1 (w203602 w966285)) (j := j) (by
      rw [show v083616 ℚ_[l] (β * τ⁻¹) - 1 = (v083616 ℚ_[l] β - v083616 ℚ_[l] τ) * v083616 ℚ_[l] τ⁻¹ by
        rw [sub_mul, ← map_mul, ← map_mul, mul_nonsing_inv _ w664350, map_one]]
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans
        ((le_div_iff₀ q0).1 d.le)))
    obtain ⟨r, w228715, hr⟩ := isOfFinOrder_iff_pow_eq_one.1 (by_contra fun o => w974855 (id D _ 𝒲 τ s w314287 w654583 cl ne (w998394 w966285) el o
      (Set.image_subset_iff.2 fun y u => cl.2.le ⟨γ⁻¹, inv_mem g, _, ((hS β).1 w142726).2 ⟨y, u, rfl⟩, by
        rw [← nonsing_inv_mul_cancel_right τ β w664350, ← w033666, w873907, w442933, w234091.w303234]; rfl⟩)))
    have w574061 : ((σ ^ ν) ^ J) ^ r = w' ^ r := by
      have := congrArg (fun x => v' * v083616 ℚ_[l] x * v) hr
      simp only [map_pow, map_one, w694113, w833109 w136914 (mul_eq_one_comm.1 w136914), (Commute.pow_left w364621 J).mul_pow] at this
      rw [mul_one, mul_assoc, mul_assoc _ v', mul_eq_one_comm.1 w136914, mul_one, ← mul_assoc, mul_eq_one_comm.1 w136914, one_mul] at this
      exact left_inv_eq_right_inv this (pow_mul_pow_eq_one r w507647)
    refine w307144 (e := E * (ν * J * r)) (by positivity) (R := R) fun m => ?_
    rw [pow_mul, eq, cm.mul_pow, (cm.pow_pow _ _).mul_pow, pow_mul σ, pow_mul σ, w574061, ← pow_mul, ← pow_mul]
    refine (w110838 ?_ _).trans (hR _).2
    induction r * m with
    | zero => exact v551004
    | succ r ih => rw [pow_succ]; exact (w962180 w851052 _).trans ih)
  exact w811600 (R := max R 0) fun α m => ⟨m.1, (w968726 (le_max_right _ _)).2 fun p q =>
    (hR _ ⟨α, (hS α).2 m, rfl⟩ p q).trans (le_max_left _ _)⟩
omit [Fact l.Prime] in
theorem w404101 (w236842 : w240050.w980100.w912355) (ta : w646979) (bu : w243012) (id : w660895) : w820824 := fun D l _ M ε s w654583 c d _ j 𝒲 cl ne w974855 =>
  (w187647 w236842 ta bu id s (by omega) c (d.trans (mul_dvd_mul_left M (dvd_pow_self l j.succ_ne_zero))) cl ne w974855).imp
    fun _ h α m => h α ⟨m.1.1, m.2⟩

end w581521.w209888.w771673
