import P.M24307

set_option autoImplicit false
noncomputable section
namespace w581521.w011635
open Matrix Finset w581521.L
open W (w039537 w093127 w137743 v699051 w997872 Pair w921278 w748115 w213904)
open w926680 (w277309 w300119 w704127 w651324 w871141 w373212 w697109 w055914)
open w926680.A w569026 w569026.w708367
open w569026.v747052 hiding M
variable {D H H' : w063846} {m : ℕ} {ρ : Fin D.n → w427199 m ℚ} {ψ a f : w427199 m ℚ} {z : w427199 m ℝ} {t : Fin 2 → w427199 D.n ℚ} {e : Fin 2 → w427199 m ℚ}
  {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {φ' : Matrix (Fin H.n) (Fin H'.n) ℚ} {c y₀ : w295602 D.n ℝ} {y : w295602 H.n ℝ} {l α : w427199 D.n ℚ}
theorem w481604 (i : Fin D.n) : w600159 ρ (Pi.single i 1) = ρ i := by simp [w600159]
theorem w971333 : w413139 (H := D) ρ a 1 = insert a (Set.range ρ) := by simp only [w413139, one_mulVec, w481604]
theorem w455613 (x : w295602 H.n ℚ) : w373212 ρ (w871141 φ *ᵥ fun i => (x i : ℂ)) = up ℂ (w600159 ρ (φ *ᵥ x)) := (w744206 _).trans (by
  rw [show w600159 ρ (φ *ᵥ x) = _ from w744206 (Z := ℚ) (ρ := ρ) (φ := φ) x]
  simp only [map_sum, map_smul, Rat.cast_smul_eq_qsmul, w554895])
theorem w233240 {X : w427199 m ℂ} : X ∈ w697109 ρ a φ ↔ ∀ s ∈ w413139 ρ a φ, Commute (up ℂ s) X :=
  ⟨fun h => Set.forall_mem_insert.2 ⟨h.1.symm, Set.forall_mem_range.2 fun _ => w455613 (ρ := ρ) (φ := φ) _ ▸ (h.2 _).symm⟩,
    fun h => ⟨(h _ (.inl rfl)).symm, w415854 (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ X) (LinearMap.mulRight ℂ X))
      fun i => (h _ (.inr ⟨i, rfl⟩)).symm⟩⟩
theorem w255117 (x : w295602 H.n ℚ) : w600159 ρ (φ *ᵥ x) ∈ Algebra.adjoin ℚ (w413139 ρ a φ) :=
  w415854 (Z := ℚ) (ρ := ρ) (φ := φ) (W := (Algebra.adjoin ℚ (w413139 ρ a φ)).toSubmodule) (fun j => Algebra.subset_adjoin (.inr ⟨j, rfl⟩)) x
theorem w443216 (h : f ∈ Subalgebra.centralizer ℚ (w413139 ρ a φ)) (x : w295602 H.n ℚ) : Commute f (w600159 ρ (φ *ᵥ x)) :=
  Algebra.commute_of_mem_adjoin_of_forall_mem_commute (w255117 x) fun s k => (h s k).symm
theorem w875734 (p : Pair D m ρ ψ a z t e) (x : w295602 D.n ℚ) : w600159 ρ x ∈ B a :=
  Commute.sum_right univ (fun k => x k • ρ k) a fun k _ => Commute.smul_right (p.lie k k).2.2 _
theorem w971534 (d : w704127 ρ ψ a y₀ z t e) (k : v010796 ρ ψ z y₀) (u : w725258 H D φ c) (hy : w343542 φ *ᵥ y + c ∈ D.X)
    (h : ∀ b ∈ w697109 ρ a φ, b * w871141 f = w871141 f * b) (U : w055914 ρ ψ a (w343542 φ *ᵥ y + c) (φ * φ') f) :
    (∃ Ψ, w710034 ψ a f (Algebra.adjoin ℚ (w413139 ρ a φ)) (Subalgebra.centralizer ℚ (w413139 ρ a (φ * φ'))) ![LinearMap.range (w600159 ρ),
      LinearMap.range (w600159 ρ ∘ₗ (φ * φ').mulVecLin)] Ψ) ∧ B a = Algebra.adjoin ℚ (insert a (Set.range ρ)) ∧
    (∀ b ∈ Subalgebra.centralizer ℚ (w413139 ρ a (φ * φ')), f * b * f = b → Commute (up ℝ b) (w258383 ρ (w343542 φ *ᵥ y + c))) ∧
    ∀ x, w600159 ρ ((φ * φ') *ᵥ x) * f = 0 → x = 0 := by
  have p := d.pair.1
  have sk := w436895 p
  have w456038 := w366948 p d.cut.w996675.2.2.2 k hy
  have le : ∀ {H : w063846} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}, Algebra.adjoin ℚ (w413139 ρ a φ) ≤ B a :=
    @fun _ _ => Algebra.adjoin_le (Set.insert_subset (Commute.refl a) (Set.range_subset_iff.2 fun _ => w875734 p _))
  have n1 := w078375 p (w132305 d.cut.w996675.1) (y := y₀) (by simpa [w261683] using d.cut.w996675.2.2.2) (by simpa [w261683] using k)
  have w051283 : ∀ b, (∀ x ∈ Algebra.adjoin ℚ (w413139 (H := D) ρ a 1), Commute x b) → b ∈ Algebra.adjoin ℚ {a} := fun b r => d.w051283 b
    (r a (Algebra.subset_adjoin (.inl rfl))).symm fun i => (r _ (Algebra.subset_adjoin (w971333.ge (.inr ⟨i, rfl⟩)))).symm
  have hS : B a = Algebra.adjoin ℚ (w413139 (H := D) ρ a 1) := le_antisymm (fun x r => w742459 n1 fun b s => w542506 (Commute.symm r) (w051283 b s)) le
  have cm : ∀ {H : w063846} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {b}, b ∈ Subalgebra.centralizer ℚ (w413139 ρ a φ) ↔ w871141 b ∈ w697109 ρ a φ :=
    (forall₂_congr fun s _ => ⟨fun r => Commute.map r (up ℂ), Commute.of_map w853170⟩).trans w233240.symm
  have w187845 : ∀ {b}, f * b * f = b → w871141 f * w871141 b * w871141 f = w871141 b := fun r => by simpa only [map_mul] using! congrArg (up ℂ) r
  have iso : ∀ b ∈ Subalgebra.centralizer ℚ (w413139 ρ a (φ * φ')), f * b * f = b → Commute (up ℝ b) (w258383 ρ (w343542 φ *ᵥ y + c)) := fun b r s => by
    refine Commute.of_map (f := Complex.ofRealHom.mapMatrix) (Matrix.map_injective Complex.ofReal_injective) ?_
    have := U.iso _ (cm.1 r)
    rwa [w187845 s, show ∀ v, w373212 ρ (v337716 v) = Complex.ofRealHom.mapMatrix (w258383 ρ v) from fun v => Matrix.ext fun _ _ => by
      simp [w373212, w258383, Fintype.linearCombination_apply, Matrix.sum_apply, v337716, w093127, w871141], ← show _ = w871141 b from w383175 Complex.ofRealHom b] at this
  obtain ⟨Ψ, hΨ⟩ := U.ext
  have w464974 := cm.2 U.w319400.2.2.1
  refine ⟨⟨Ψ, ⟨sk, w787245 p, d.pair.2, fun b r => ⟨w051283 b (hS ▸ r), w397363 p.cm.2.2.2.1 (w051283 b (hS ▸ r))⟩, hS ▸ n1⟩, ⟨le, fun x r =>
    r a (.inl rfl), fun s r => Commute.symm (le (Algebra.subset_adjoin r)), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩, w078375 p u hy w456038, fun b r => ⟨?_,
    (Commute.of_map w853170 (h _ (cm.1 fun s k => r s (Algebra.subset_adjoin k)))).symm⟩, ⟨U.w319400.1, sk.iff.2 U.w319400.2.1, w464974⟩, fun b r s k =>
    sk.w067924 ?_ (r s k), fun b r s w277002 => ?_, fun g g1 g2 w731638 w969539 w120277 => ?_⟩, w971333 (ρ := ρ) ▸ hS, iso, fun x r => funext fun i =>
    Rat.cast_eq_zero.1 (congrFun (U.w319400.2.2.2 (fun i => x i) (by simpa only [w455613, map_mul, map_zero] using! congrArg (up ℂ) r)) i)⟩
  · rintro _ ⟨x, rfl⟩; exact w875734 p _
  · rintro _ ⟨x, rfl⟩; exact w875734 p _
  · rintro _ (rfl | ⟨i, rfl⟩)
    exacts [r _ (Algebra.subset_adjoin (.inl rfl)), r _ (mulVec_mulVec _ φ φ' ▸ w255117 (φ' *ᵥ Pi.single i 1) :)]
  · obtain rfl | ⟨i, rfl⟩ := k
    exacts [w787245 p, w407230 p _]
  · have := w603763 p w456038 _ (w544379 p (Commute.map (r a (.inl rfl)) (up ℝ)).symm (iso b r s)).symm
    rw [w187716, ← map_mul, w137381] at this
    exact Rat.cast_pos.1 (this.1.lt_of_ne' fun z => w277002 (w853170 ((this.2 z).trans (map_zero _).symm)))
  obtain ⟨h1, h2, h3, h4, h5, w911673⟩ := hΨ g _ rfl (sk.w317477.2 g1) g2 (fun b r => (Submodule.span_le (p := LinearMap.eqLocus
    (LinearMap.mulRight ℂ g ∘ₗ LinearMap.mulLeftRight ℂ (w871141 f, w871141 f)) (LinearMap.mulLeft ℂ g ∘ₗ LinearMap.mulLeftRight ℂ (w871141 f, w871141 f)))).2
    (by
      rintro _ ⟨b, r, rfl⟩
      simpa only [map_mul] using! (w731638 _ (mul_mem (mul_mem w464974 r) w464974) (by simp only [← mul_assoc, U.w319400.1, mul_assoc _ f f])).eq)
    (w171608 (w233240.1 r))) w969539 w120277
  refine ⟨h1, h2, sk.w317477.1 h3, fun b r => h4 _ (cm.1 r), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;> rintro _ ⟨x, rfl⟩
  · obtain ⟨x', r⟩ := h5 (w871141 1 *ᵥ fun i => x i)
    rw [w455613, one_mulVec] at r
    exact ⟨_, sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, w481604 i⟩, rfl⟩), r⟩
  obtain ⟨x', r⟩ := w911673 fun i => x i
  rw [w455613] at r
  exact ⟨_, w415854 (ρ := ρ) (φ := φ * φ') (fun i => by exact Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩) x', r⟩
theorem w965663 (p : Pair D m ρ ψ a z t e) {h : w427199 D.n ℝ} {A : w427199 m ℝ} (u : Lift ρ ψ a h A) :
    v201174 ψ A * A = 1 ∧ A * v201174 ψ A = 1 ∧ ∀ v, A * w258383 ρ v * v201174 ψ A = w258383 ρ (h *ᵥ v) :=
  have i := mul_eq_one_comm.1 ((w436895 p).w317477.1 u.1)
  ⟨(w436895 p).w317477.1 u.1, i, fun v => (congrArg (· * _) (u.2.2 v)).trans (by rw [mul_assoc, i, mul_one]; rfl)⟩
theorem w043961 {A A' x y : w427199 m ℝ} (i : A' * A = 1) : Commute (A * x * A') (A * y * A') ↔ Commute x y := by
  simp only [Commute, SemiconjBy, mul_assoc, ← mul_assoc A' A, i, one_mul, (IsUnit.of_mul_eq_one_right _ i).mul_right_inj]
  simp only [← mul_assoc, (IsUnit.of_mul_eq_one _ i).mul_left_inj]
theorem w057009 (p : Pair D m ρ ψ a z t e) {i : Fin 2} (b : D.v463352 D α) (h : l * α = α * t i) {A : w427199 m ℝ} (u : Lift ρ ψ a (w093127 α) A)
    (v : w295602 D.n ℝ) : w343542 l *ᵥ v = v ↔ Commute (A * up ℝ (e i) * v201174 ψ A) (w258383 ρ v) := by
  obtain ⟨v, rfl⟩ : ∃ w, w093127 α *ᵥ w = v := ⟨_, (v258651 b).symm.v153197 v⟩
  have k := (p.inv i).2.2.2.2.2.2
  rw [← (w965663 p u).2.2, w043961 (w965663 p u).1, v481252 (show w343542 l * w093127 α = w093127 α * w343542 (t i) from (w932100 l α).symm.trans (h ▸ w932100 _ _))]
  refine (Function.LeftInverse.injective (v258651 b).v153197).eq_iff.trans ⟨fun r => (w934931 (U := LinearMap.eqLocus (t i).mulVecLin .id)
    (W := (w459012 _).toSubmodule.comap (w258383 ρ))).2 (fun x s => show Commute _ (w258383 ρ (w729349 x)) from w926562 (ρ := ρ) x ▸
      (Commute.map ((k x).1 s) (up ℝ)).symm) (w990276.2 fun g => (w717446 g _ v).symm.trans (congrArg (g ∘ ·) r)), fun r =>
    w989982 (S := {e i}) (W := LinearMap.eqLocus (w343542 (t i)).mulVecLin .id) (by rintro _ rfl; exact r) fun x s =>
      (w506176 _ x).trans (congrArg w729349 ((k x).2 (s _ rfl).symm))⟩
theorem w668169 {g g' L : w427199 D.n ℝ} (h : w954675 D.L g) (i : g * g' = 1) (k : w954675 D.L L) (j : L * L = 1)
    (s : ∀ v, L *ᵥ g *ᵥ v = g *ᵥ v ↔ L *ᵥ v = v) : g * L = L * g := by
  have o : ∀ v, L *ᵥ (1 + L) *ᵥ v = (1 + L) *ᵥ v := fun v => by rw [mulVec_mulVec, mul_add, mul_one, j, add_comm]
  have u : L * (g * (1 + L)) = g * (1 + L) := mulVec_injective (funext fun v => by simpa only [mulVec_mulVec] using (s _).2 (o v))
  have w := congrArg transpose (show L * (g' * (1 + L)) = g' * (1 + L) from mulVec_injective (funext fun v => by
    simpa only [mulVec_mulVec] using (s (g' *ᵥ (1 + L) *ᵥ v)).1 (by rw [v481252 (A' := 1) (B' := 1) (i.trans (one_mul 1).symm), one_mulVec,
      one_mulVec, o])))
  have w456038 : Lᵀ * w825663 D.L ℝ = w825663 D.L ℝ * L := by rw [← congrArg (· * L) (k.w825663 j), mul_assoc, j, mul_one]
  have w475049 : g'ᵀ * w825663 D.L ℝ = w825663 D.L ℝ * g := by
    rw [← congrArg (· * g) ((h.v308409 i).w825663 (mul_eq_one_comm.1 i)), mul_assoc, mul_eq_one_comm.1 i, mul_one]
  simp only [transpose_mul, transpose_add, transpose_one] at w
  refine w772506 two_pos (((isUnit_iff_isUnit_det _).2 (w084195 (R := ℝ) D.mem).isUnit).mul_left_cancel ?_)
  simp only [two_smul]
  linear_combination (norm := noncomm_ring) w * w825663 D.L ℝ - w825663 D.L ℝ * u - (1 + Lᵀ) * g'ᵀ * w456038 - (1 + Lᵀ) * w475049 * (L - 1) - w456038 * g * (L - 1)
theorem w725258.v163401 (u : w725258 H D φ c) {g : w427199 D.n ℝ} (h : w954675 D.L g) (i : Function.Injective g.mulVec) (k : ∀ v, ∃ w, w343542 φ *ᵥ w = g *ᵥ w343542 φ *ᵥ v)
    (gc : g *ᵥ c = c) {x x' : w295602 H.n ℝ} (p : x ∈ H.X) (p' : x' ∈ H.X) (e : g *ᵥ (w343542 φ *ᵥ x + c) = w343542 φ *ᵥ x' + c) :
    (g *ᵥ ·) '' ((w343542 φ *ᵥ · + c) '' H.X) = (w343542 φ *ᵥ · + c) '' H.X := by
  choose w hw using fun j => k (Pi.single j 1)
  have s := v481252 (show w343542 φ * (of w)ᵀ = g * w343542 φ from Matrix.ext fun i j => by
    simpa only [mulVec_mulVec, mulVec_single_one] using! congrFun (hw j) i)
  generalize (of w)ᵀ = g' at s
  have m : w954675 H.L g' := fun x => mulVec_injective (funext fun v => u.inj (by simp only [← mulVec_mulVec, ← u.hom, s, h.w059037]))
  obtain ⟨g'', j⟩ := (mulVec_injective_iff_isUnit.1 fun x y (r : g' *ᵥ x = g' *ᵥ y) => u.inj (i (by rw [← s, ← s, r]))).exists_right_inv
  rw [mulVec_add, gc, ← s] at e
  obtain rfl := u.inj (add_right_cancel e)
  simp only [Set.image_image, mulVec_add, gc, ← s]
  rw [← Set.image_image (w343542 φ *ᵥ · + c), Set.Subset.antisymm (b := H.X) (Set.image_subset_iff.2 fun _ => w240050.w620167.v959090 m j p p') fun v r => ⟨g'' *ᵥ v,
    w240050.w620167.v959090 (m.v308409 j) (mul_eq_one_comm.1 j) p' (by rwa [mulVec_mulVec, mul_eq_one_comm.1 j, one_mulVec]) r, by
      simp only [mulVec_mulVec, j, one_mulVec]⟩]
theorem w040872 {ι : Type} [Fintype ι] (r : ι → ℕ) {T : ℕ} (h : ∀ i, 0 < r i ∧ r i ≤ T) : ∃ q, 0 < q ∧ q ≤ T ^ Fintype.card ι ∧ ∀ i, r i ∣ q :=
  ⟨∏ i, r i, prod_pos fun i _ => (h i).1, prod_le_pow_card _ _ _ fun i _ => (h i).2, fun i => dvd_prod_of_mem r (mem_univ i)⟩
theorem w833574 {i j N : ℕ} {x : Matrix (Fin i) (Fin j) ℚ} (h : w921278 N x) : ∃ r : ℕ, (0 < r ∧ r ≤ N) ∧ ∀ q, r ∣ q →
    ∃ y : Matrix (Fin i) (Fin j) ℤ, y.map Int.cast = q • x := by
  obtain ⟨r, w575353, r1, k⟩ := w773418.1 h
  choose y hy using fun i j => Subring.mem_bot.1 (k i j)
  exact ⟨r, ⟨w575353, r1⟩, fun _ ⟨s, e⟩ => ⟨s • of y, Matrix.ext fun _ _ => by simp [hy, e, mul_comm r, mul_assoc]⟩⟩
theorem w954871 {q : ℕ} (h : ∃ y : w427199 m ℤ, y.map Int.cast = q • f) : q • up ℝ f ∈ Λ m :=
  h.imp fun _ k => ((map_nsmul (up ℝ) q f).symm.trans (k ▸ Matrix.ext fun _ _ => Rat.cast_intCast _)).symm
theorem w283547 {q : ℕ} (k : ∀ i, q • up ℝ (ρ i) ∈ Λ m) (h : ∃ y : Matrix _ _ ℤ, y.map Int.cast = q • φ) (i : Fin H.n) :
    q ^ 2 • up ℝ (w600159 ρ (φ *ᵥ Pi.single i 1)) ∈ Λ m := by
  obtain ⟨y, h⟩ := h
  rw [sq, mul_smul, ← map_nsmul (up ℝ) q, ← map_nsmul (w600159 ρ), ← smul_mulVec, ← h]
  simpa only [w600159, Fintype.linearCombination_apply, mulVec_single_one, map_sum, smul_sum, col_apply, map_apply, Int.cast_smul_eq_zsmul,
    map_zsmul, smul_comm q] using (Λ m).sum_mem (t := univ) fun j _ => zsmul_mem (k j) (y j i)

variable {J J' E g k u : w427199 m ℝ} (h : w579530 ψ)
include h
theorem w220432 (p : v071449 ψ J) (e1 : E * E = E) (e2 : v201174 ψ E = E) (a : Commute J k) (b : Commute J E) (c : Commute k E) :
    (v201174 ψ (k * E) * (k * E)).trace ≤ (v201174 ψ k * k).trace := by
  have := (p _ (a.sub_right (a.mul_right b))).1
  simp only [map_sub, h.mul, e2, mul_sub, sub_mul, trace_sub, mul_assoc, trace_mul_comm E, e1] at this ⊢
  linarith
variable (g1 : v201174 ψ g * g = 1) (g2 : g * (1 - E) = 1 - E) (e2 : v201174 ψ E = E)
include g1 g2 e2
theorem w269027 : g * E = E * g := by
  have := congrArg (v201174 ψ) (show v201174 ψ g * (1 - E) = 1 - E by rw [← g2, ← mul_assoc, g1, one_mul, g2])
  rw [h.mul, h.w396367, map_sub, h.v122109, e2] at this
  linear_combination (norm := noncomm_ring) this - g2
variable (b : Commute J E) (w731638 : g * (J * E) = J' * E * g) (w456038 : k * E = k) (w475049 : E * k = k) (c' : Commute J' k)
include b w731638 w456038 w475049 c'
theorem w707046 : Commute J (v201174 ψ g * k * g) := by
  have i := mul_eq_one_comm.1 g1
  have s := w269027 h g1 g2 e2
  refine (IsUnit.of_mul_eq_one _ i).mul_left_cancel ?_
  have e1 : v201174 ψ g * k = E * v201174 ψ g * k := by rw [← one_mul E, ← g1, mul_assoc _ g, s, ← mul_assoc, mul_assoc _ g, i, mul_one, mul_assoc, w475049]
  linear_combination (norm := noncomm_ring) g * J * e1 * g + w731638 * v201174 ψ g * k * g + J' * E * i * k * g + J' * w475049 * g - J' * w456038 * g +
    c'.eq * E * g - k * w731638 + k * g * b.eq + k * s * J + w456038 * g * J - i * k * g * J
theorem w863670 (p : v071449 ψ J) (c : Commute J k) {q N : ℕ} (w314287 : 0 < N) (w398810 : ∀ x ∈ Λ m, q • v201174 ψ x ∈ Λ m) (eg : g = 1 + (q ^ 13 * N) • u)
    (hu : u ∈ Λ m) (hk : q • k ∈ Λ m) (l : 2 * (v201174 ψ k * k).trace < q) : Commute k g := by
  have i := mul_eq_one_comm.1 g1
  have w187119 : g ∈ Λ m := eg ▸ add_mem (one_mem _) (nsmul_mem hu _)
  have := w383868 h p c (w707046 h g1 g2 e2 b w731638 w456038 w475049 c') (N := q ^ 9 * N) (by
    simp only [h.mul, h.w396367, mul_assoc, trace_mul_comm (v201174 ψ g), i, mul_one, ← mul_assoc g, one_mul])
    (?_ : _ = _ • -(q • v201174 ψ (q • k) * (q • v201174 ψ u * q • k * g + q • (q • k * u))))
    (neg_mem (mul_mem (w398810 _ hk) (add_mem (mul_mem (mul_mem (w398810 _ hu) hk) w187119) (nsmul_mem (mul_mem hk hu) q))))
    (l.trans_le (Nat.cast_le.2 ((Nat.le_self_pow (by norm_num) q).trans (Nat.le_mul_of_pos_right _ w314287))))
  · simpa only [← mul_assoc, i, one_mul] using! (congrArg (g * ·) this).symm
  rw [congrArg (v201174 ψ) eg, map_add, h.v122109, add_mul, add_mul, one_mul, congrArg (k * ·) eg]
  simp only [map_nsmul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm]
  module

end w581521.w011635
