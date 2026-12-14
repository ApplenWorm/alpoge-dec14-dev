import P.M25747
import P.M96860
import P.M20525
import P.M99357
import P.M57893
import P.M76441

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.A
open Matrix Finset Filter Topology w581521.w851932 w581521.L
open E (w870640)
open w692049 (Eqv)

variable {l n m : ℕ} [hl : Fact l.Prime]
section
variable {u u' : ℕ → w427199 n ℤ} {g g' X : w427199 n ℚ_[l]}
abbrev w954871 (l : ℕ) [Fact l.Prime] (A : Matrix (Fin n) (Fin m) ℤ) : Matrix (Fin n) (Fin m) ℚ_[l] := A.map (Int.castRingHom _)
abbrev w161593 (R : Type) [Field R] [CharZero R] (a : w295602 n ℚ) : w295602 n R := fun i => a i
theorem w968726 {a : ℤ} {k : ℕ} (h : ((l ^ k : ℕ) : ℤ) ∣ a) : ‖(a : ℚ_[l])‖ ≤ ((l : ℝ) ^ k)⁻¹ := by
  simpa using (Padic.norm_int_le_pow_iff_dvd a k).2 (by simpa using h)
theorem w575353 : Tendsto (fun k : ℕ => ((l : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hl.out.one_lt)).inv_tendsto_atTop
theorem w265582 (k : ℕ) : 0 < l ^ k := pow_pos hl.out.pos k
theorem w317680 {a b : ℕ → ℤ} {c : ℚ_[l]} (h : ∀ k, ((l ^ k : ℕ) : ℤ) ∣ a k - b k) (t : Tendsto (fun k => (a k : ℚ_[l])) atTop (𝓝 c)) :
    Tendsto (fun k => (b k : ℚ_[l])) atTop (𝓝 c) := by
  simpa using t.sub (squeeze_zero_norm (fun k => w968726 (h k)) w575353)
def w842519 (u : ℕ → w427199 n ℤ) (g : w427199 n ℚ_[l]) : Prop := Tendsto (fun k => w954871 l (u (l ^ k))) atTop (𝓝 g)
theorem w842519.v694194 (t : w842519 u g) (h : ∀ N, 0 < N → w217210 N (u N) (u' N)) : w842519 u' g := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
  w317680 (fun k => h _ (w265582 k) i j) (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j)
theorem w842519.mul (t : w842519 u g) (t' : w842519 u' g') : w842519 (fun N => u N * u' N) (g * g') := (Tendsto.mul t t').congr fun _ => Matrix.map_mul.symm
theorem w842519.v481252 (t : w842519 u g) {a : w295602 n ℤ} {b : ℕ → w295602 n ℤ} (h : ∀ k i, ((l ^ k : ℕ) : ℤ) ∣ (u (l ^ k) *ᵥ a - b k) i) :
    Tendsto (fun k => w161593 ℚ_[l] (w684624 (b k))) atTop (𝓝 (g *ᵥ w161593 _ (w684624 a))) := tendsto_pi_nhds.2 fun i =>
  (w317680 (fun k => h k i) ((tendsto_pi_nhds.1 (((continuous_id.matrix_mulVec continuous_const).tendsto g).comp t) i).congr fun k => by
    simp [mulVec, dotProduct, w684624, w161593])).congr fun _ => (Rat.cast_intCast _).symm
theorem w842519.int (t : w842519 u g) (i j : Fin n) : ‖g i j‖ ≤ 1 :=
  le_of_tendsto' (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j).norm fun _ => Padic.norm_int_le_one _
theorem w655263 (h : w977758 u g) : w842519 u g := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => (norm_sub_rev _ _).trans_le (h k i j)) w575353)
theorem w842519.v048702 (t : w842519 u g) {ψ : ℕ → w427199 n ℚ} (h : ∀ k, ∃ q, l.Coprime q ∧ Eqv q (l ^ k) (ψ k) (w692049.w277309 (u (l ^ k)))) :
    Tendsto (fun k => (ψ k).map (Rat.castHom ℚ_[l])) atTop (𝓝 g) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
  simpa using (squeeze_zero_norm (f := fun k => (ψ k i j - u (l ^ k) i j : ℚ_[l])) (fun k => by
    obtain ⟨q, c, s, A, e⟩ := h k
    have := w968726 (l := l) (dvd_mul_right ((l ^ k : ℕ) : ℤ) (A i j))
    replace e := congrArg (Rat.cast : ℚ → ℚ_[l]) (congrFun (congrFun e i) j)
    simp only [w692049.w277309, Matrix.smul_apply, Matrix.sub_apply, map_apply, smul_eq_mul] at e
    push_cast at e this
    rwa [← e, norm_mul, norm_pow, Padic.norm_natCast_eq_one_iff.2 c, one_pow, one_mul] at this) w575353).add
    (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j)
section
variable (c : ∀ N N', 0 < N' → N ∣ N' → w217210 N (u N) (u N'))
include c
theorem w555095 {k k' : ℕ} (a : k ≤ k') (i j : Fin n) : ‖(u (l ^ k') i j - u (l ^ k) i j : ℚ_[l])‖ ≤ ((l : ℝ) ^ k)⁻¹ := by
  simpa [norm_sub_rev] using w968726 (c _ _ (w265582 k') (pow_dvd_pow l a) i j)
theorem w842519.v054060 (t : w842519 u g) : w977758 u g := fun k i j => le_of_tendsto
  ((tendsto_pi_nhds.1 (tendsto_pi_nhds.1 t i) j).sub_const _).norm (eventually_atTop.2 ⟨k, fun _ a => w555095 c a i j⟩)
theorem w943884 : ∃ g : w427199 n ℚ_[l], w842519 u g := by
  choose g h using fun i j => cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun k => (u (l ^ k) i j : ℚ_[l])) _
    (fun _ _ a => (dist_eq_norm' _ _).trans_le (w555095 c a i j)) w575353)
  exact ⟨of g, tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 (h i)⟩
end
theorem w479395 {r s : ℝ} (h : ∀ i j, ‖g i j‖ ≤ r) (h' : ∀ i j, ‖g' i j‖ ≤ s) (i j : Fin n) : ‖(g * g') i j‖ ≤ r * s :=
  have w575353 := (norm_nonneg _).trans (h i j)
  (congrArg norm mul_apply).trans_le (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg w575353 ((norm_nonneg _).trans (h' i j))) fun c _ => (norm_mul _ _).trans_le (mul_le_mul (h i c) (h' c j) (norm_nonneg _) w575353))
theorem w557363 {a a' : w427199 n ℚ_[l]} (h : w435135 g X) (e : a * a' = 1) (i : ∀ i j, ‖a i j‖ ≤ 1) (i' : ∀ i j, ‖a' i j‖ ≤ 1) :
    w435135 (a * g * a') (a * X * a') := by
  have s : a * g * a' - 1 = a * (g - 1) * a' := by rw [mul_sub, sub_mul, mul_one, e]
  refine ⟨fun x y => s ▸ (w479395 (w479395 i h.1) i' x y).trans_eq (by ring), ((h.2.mul_left a).mul_right a').congr_fun fun k => ?_⟩
  rw [s, mul_smul_comm, smul_mul_assoc]
  exact congrArg _ (Units.conj_pow ⟨a, a', e, mul_eq_one_comm.1 e⟩ _ _)
def v593690 {F : Type} [NormedField F] (l : ℕ) (g X : w427199 n F) : Prop :=
  Tendsto (fun k : ℕ => ((l : F) ^ k)⁻¹ • (g ^ l ^ k - 1)) atTop (𝓝 X)
theorem v593690.map {F : Type} [NormedField F] (h : v593690 l g X) {J : ℚ_[l] →+* F} (c : Continuous J) : v593690 l (g.map J) (X.map J) :=
  (((continuous_id.matrix_map c).tendsto X).comp h).congr fun k => by
    rw [← J.mapMatrix_apply, ← map_pow, ← map_one J.mapMatrix, ← map_sub]
    exact Matrix.ext fun i j => by simp
theorem v593690.int {g' X' : w427199 m ℚ_[l]} (h : v593690 l g X) (h' : v593690 l g' X') {B : Matrix (Fin m) (Fin n) ℚ_[l]} {W : Submodule ℚ_[l] (w295602 n ℚ_[l])}
    (e : ∀ a ∈ W, g *ᵥ a ∈ W ∧ g' *ᵥ B *ᵥ a = B *ᵥ g *ᵥ a) {a : w295602 n ℚ_[l]} (w : a ∈ W) : X *ᵥ a ∈ W ∧ X' *ᵥ B *ᵥ a = B *ᵥ X *ᵥ a := by
  have p : ∀ k : ℕ, g ^ k *ᵥ a ∈ W ∧ g' ^ k *ᵥ B *ᵥ a = B *ᵥ g ^ k *ᵥ a := fun k => by
    induction k with
    | zero => simpa using w
    | succ k ih => simp only [pow_succ', ← mulVec_mulVec, ih.2]; exact e _ ih.1
  have t := ((continuous_id.matrix_mulVec (continuous_const (y := a))).tendsto X).comp h
  refine ⟨W.closed_of_finiteDimensional.mem_of_tendsto t (.of_forall fun k => ?_), tendsto_nhds_unique
    (((continuous_id.matrix_mulVec continuous_const).tendsto X').comp h')
    ((((continuous_const.matrix_mulVec continuous_id).tendsto _).comp t).congr fun k => ?_)⟩ <;>
    simp only [Function.comp, id, smul_mulVec, sub_mulVec, one_mulVec, mulVec_smul, mulVec_sub, (p _).2]
  exact W.smul_mem _ (sub_mem (p _).1 w)
theorem v593690.v407508 (h : v593690 l g X) {a : w295602 n ℚ_[l]} (e : g *ᵥ a = a) : X *ᵥ a = 0 := by
  simpa using ((show v593690 l (1 : w427199 n ℚ_[l]) 0 by simp [v593690]).int h (B := 1) (W := LinearMap.eqLocus g.mulVecLin LinearMap.id)
    (fun a e => by simpa using e) e).2
def v657442 (l : ℕ) [Fact l.Prime] (U : w508236 n) : Submodule ℚ_[l] (w295602 n ℚ_[l]) := .span _ (w161593 _ '' U)
theorem w225901 {U : w508236 n} {W : Submodule ℚ_[l] (w295602 n ℚ_[l])} (h : ∀ a, w684624 a ∈ U → w161593 _ (w684624 a) ∈ W) : v657442 l U ≤ W :=
  Submodule.span_le.2 (Set.forall_mem_image.2 fun a m => by
    obtain ⟨d, A, -, d0, e, -⟩ := w234091.w404253 a a
    have := h A (e ▸ U.smul_mem _ m)
    rwa [e, show w161593 ℚ_[l] ((d : ℚ) • a) = (d : ℚ_[l]) • w161593 _ a from funext fun i => by simp [w161593],
      W.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne')] at this)
theorem w842519.w133764 (t : w842519 u g) {U : w508236 n} (h : v743419 u U U) : ∀ a ∈ v657442 l U, g *ᵥ a ∈ v657442 l U :=
  w225901 (W := (v657442 l U).comap g.mulVecLin) fun a m => by
    choose b w747348 w583709 using fun k => h _ (w265582 (l := l) k) a m
    exact (v657442 l U).closed_of_finiteDimensional.mem_of_tendsto (t.v481252 w583709) (.of_forall fun k => Submodule.subset_span ⟨_, w747348 k, rfl⟩)
theorem w346008 (j : ℚ_[l] →+* ℂ) {U : w508236 n} {a : w295602 n ℚ_[l]} (h : a ∈ v657442 l U) : j ∘ a ∈ v015092 U := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨a, h, rfl⟩ := h; exact Submodule.subset_span ⟨a, h, funext fun i => (map_ratCast j _).symm⟩
  | zero => exact (funext fun _ => map_zero j : j ∘ (0 : w295602 n ℚ_[l]) = 0) ▸ zero_mem _
  | add a b _ _ x y => exact (funext fun _ => map_add j _ _ : j ∘ (a + b) = j ∘ a + j ∘ b) ▸ add_mem x y
  | smul c a _ x => exact (funext fun _ => map_mul j _ _ : j ∘ (c • a) = j c • j ∘ a) ▸ Submodule.smul_mem _ _ x
end
omit hl in
theorem v620471 {R S : Type} [CommRing R] [CommRing S] {L : w148367 n} (φ : R →+* S) (x : w295602 n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply]
omit hl in
theorem w026722 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A : Matrix (Fin m) (Fin n) R) (x : w295602 n R) :
    φ ∘ (A *ᵥ x) = A.map φ *ᵥ (φ ∘ x) := funext fun i => φ.map_mulVec A x i
theorem w957165 (j : ℚ_[l] →+* ℂ) (a : w295602 n ℚ) : j ∘ w161593 _ a = w161593 ℂ a := funext fun _ => map_ratCast j _

variable {D : w063846} (C : D.v410370) (y : w295602 D.n ℝ) {σ σ' : w509195} {g g' X : w427199 D.n ℚ_[l]} {x x' : w295602 D.n ℚ_[l]} {k k' : w870640}
def w646213 (σ : w509195) (g : w427199 D.n ℚ_[l]) : Prop := ∃ u, C.w180751 σ y y u ∧ w842519 u g
def w892023 (σ : w509195) (g : w427199 D.n ℚ_[l]) (x : w295602 D.n ℚ_[l]) : Prop := w646213 C y σ g ∧ w435135 g (ad D.L _ x)
variable {C y}
theorem w087556 {P : v921748 l} {W : w943200 D.n ℂ} : v750528 C k y P ≤ W ↔ ∀ σ g x, v050344 k σ → w892023 C y σ g x → P.j ∘ x ∈ W := Submodule.span_le.trans
  ⟨fun h σ g x f ⟨⟨u, m, t⟩, e⟩ => h ⟨u, g, x, ⟨σ, f, m⟩, t.v054060 (C.wf _ _ _ _ m).2.2.2.1, e, rfl⟩,
    fun h _ ⟨u, g, x, ⟨σ, f, m⟩, t, e, z⟩ => z ▸ h σ g x f ⟨⟨u, m, w655263 t⟩, e⟩⟩
theorem w646213.mul : w646213 C y σ g → w646213 C y σ' g' → w646213 C y (σ * σ') (g * g') := fun ⟨_, m, t⟩ ⟨_, m', t'⟩ =>
  ⟨_, C.mul _ _ _ _ _ _ _ m' m, t.mul t'⟩
theorem w646213.pow (h : w646213 C y σ g) (m : ℕ) : w646213 C y (σ ^ (m + 1)) (g ^ (m + 1)) := by
  induction m with
  | zero => rwa [zero_add, pow_one, pow_one]
  | succ m ih => rw [pow_succ, pow_succ g]; exact ih.mul h
theorem w646213.v308409 : w646213 C y σ g → ∃ g', w646213 C y σ⁻¹ g' ∧ g * g' = 1 := fun ⟨u, m, t⟩ => by
  obtain ⟨u', m', e⟩ := C.inv _ _ _ _ m
  obtain ⟨g', t'⟩ := w943884 (l := l) (C.wf _ _ _ _ m').2.2.2.1
  exact ⟨g', ⟨u', m', t'⟩, mul_eq_one_comm.1 (tendsto_nhds_unique ((t'.mul t).v694194 (u' := fun _ => 1) e)
    (tendsto_const_nhds.congr fun _ => (Matrix.map_one _ (map_zero _) (map_one _)).symm))⟩
theorem w646213.v080706 : w646213 C y σ g → w954675 D.L g := fun ⟨u, m, t⟩ x => by
  refine w225901 (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulLeft _ g ∘ₗ w447472 D.L _)
    (LinearMap.mulRight _ g ∘ₗ w447472 D.L _ ∘ₗ g.mulVecLin)) (fun a _ => ?_) (w395428.2 fun _ => trivial)
  have e : ∀ a, w954871 l (ad D.L ℤ a) = ad D.L _ (w161593 ℚ_[l] (w684624 a)) := fun a =>
    (v620471 _ a).trans (congrArg _ (funext fun _ => (Rat.cast_intCast _).symm))
  exact tendsto_nhds_unique ((t.mul (u' := fun _ => ad D.L ℤ a) (tendsto_const_nhds.congr fun _ => (e a).symm)).v694194 fun N p =>
    ((C.wf _ _ _ _ m).2.2.2.2 N p a).1) (w842519.mul (u := fun N => ad D.L ℤ (u N *ᵥ a))
      ((((w447472 D.L ℚ_[l]).continuous_of_finiteDimensional.tendsto _).comp (t.v481252 fun k i => by
        rw [sub_self]; exact dvd_zero _)).congr fun k => (e _).symm) t)
theorem w646213.v062926 (t1 : w700457) : w646213 C y σ g → ∀ a ∈ D.w481399 (D.v804134 y), g *ᵥ w161593 _ a = w161593 _ a := fun ⟨u, m, t⟩ a h =>
  w225901 (W := LinearMap.eqLocus g.mulVecLin LinearMap.id) (fun a h => tendsto_nhds_unique (t.v481252 (b := fun _ => a) fun k i =>
    t1 D C σ y u m a (w796401.1 (w663332 h) y (w958473 (C.wf _ _ _ _ m).1).2.2) _ i (w265582 k)) tendsto_const_nhds)
    (Submodule.subset_span ⟨a, h, rfl⟩)
variable (w553964 : w938007) (P : v921748 l)
include w553964 P
theorem v201174 {g X : w427199 n ℚ_[l]} (h : w435135 g X) : v593690 l g X := ((w553964 l _ P.j).2.1 g X h).2.2
theorem deep (w748634 : w234091.w276988) (fin : w383877) (h : C.w231743 k y) : ∃ E : w870640, FiniteDimensional ℚ E ∧ k ≤ E ∧ ∀ σ, v050344 E σ →
    ∃ (g : w427199 D.n ℚ_[l]) (x : _), w892023 C y σ g x := by
  obtain ⟨E, _, hE⟩ := (fin D C k y h _ (w265582 (l := l) 2)).2
  have := h.2.1
  refine ⟨k ⊔ E, inferInstance, le_sup_left, fun σ f => ?_⟩
  obtain ⟨u, m⟩ := (w748634 D C k y h).2.1 σ fun a x => f a (le_sup_left (b := E) x)
  obtain ⟨g, t⟩ := w943884 (l := l) (C.wf _ _ _ _ m).2.2.2.1
  obtain ⟨X, e⟩ := (w553964 l _ P.j).1 g fun i j => (congrArg _ (by simp [one_apply])).trans_le ((Padic.nonarchimedean _ _).trans
    (max_le (t.v054060 (C.wf _ _ _ _ m).2.2.2.1 2 i j) (w968726 (hE σ u (fun a x => f a (le_sup_right (a := k) x)) m i j))))
  have d := v201174 w553964 P e
  obtain ⟨x, rfl⟩ := w492796 (v286093.w409743 h.1) (δ := X) fun a => by
    have z := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := l))).smul d).add_const 1
    rw [zero_smul, zero_add] at z
    refine (mul_one _).symm.trans (tendsto_nhds_unique ((((w447472 D.L ℚ_[l] ∘ₗ toLin'.toLinearMap.flip a
      ).continuous_of_finiteDimensional.tendsto X).comp d).mul z) (((d.mul_const _).sub (d.const_mul _)).congr fun s => ?_))
    obtain ⟨r, x⟩ := Nat.exists_eq_succ_of_ne_zero (w265582 (l := l) s).ne'
    have := (w646213.pow ⟨u, m, t⟩ r).v080706 a
    rw [← show l ^ s = r + 1 from x] at this
    rw [smul_inv_smul₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero)), sub_add_cancel]
    change _ = ad D.L _ ((_ • _) *ᵥ a) * _
    rw [smul_mulVec, sub_mulVec, one_mulVec, w758509, w550753, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul (ad _ _ _),
      ← this]
    exact congrArg _ (by noncomm_ring)
  exact ⟨g, x, ⟨u, m, t⟩, e⟩
theorem w814196 (a : k ≤ k') [FiniteDimensional ℚ k'] : v750528 C k' y P = v750528 C k y P := by
  obtain ⟨_ | N, w314287, hN⟩ := w012059 k'
  · exact w314287.false.elim
  refine (w087556.2 fun σ g x f => w087556.1 le_rfl σ g x fun b m => f b (a m)).antisymm (w087556.2 fun σ g x _ h => ?_)
  have := w087556.1 (le_refl (v750528 C k' y P)) _ _ (((N + 1 : ℕ) : ℚ_[l]) • x) (hN σ) ⟨h.1.pow N, by
    rw [w758509, Nat.cast_smul_eq_nsmul]; exact ((w553964 l _ P.j).2.1 _ _ h.2).2.1 _⟩
  rwa [show P.j ∘ (((N + 1 : ℕ) : ℚ_[l]) • x) = ((N + 1 : ℕ) : ℂ) • P.j ∘ x from funext fun i => by simp,
    Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 w314287.ne')] at this
theorem w826854 : Lie.Sub D.L (v750528 C k y P) := fun a ha b hb => by
  rw [Lie.w059037, w605519, neg_mem_iff]
  refine (w087556 (W := (v750528 C k y P).comap (ad D.L ℂ b).mulVecLin)).2 (fun σ g x f h => ?_) ha
  rw [Submodule.mem_comap, mulVecLin_apply, w605519, neg_mem_iff, ← v620471]
  obtain ⟨g', h', e⟩ := h.1.v308409
  have st : ∀ b ∈ v750528 C k y P, g.map P.j *ᵥ b ∈ v750528 C k y P :=
    (w087556 (W := (v750528 C k y P).comap (g.map P.j).mulVecLin)).2 fun τ c z f' w => (w026722 P.j g z ▸ w087556.1 le_rfl _ _ _
      ((v817048 k).mul_mem ((v817048 k).mul_mem f f') ((v817048 k).inv_mem f)) ⟨(h.1.mul w.1).mul h', h.1.v080706.w819044 e z ▸
        w557363 w.2 e h.1.choose_spec.2.int h'.choose_spec.2.int⟩ : g.map P.j *ᵥ _ ∈ _)
  have := ((w553964 l _ P.j).2.1 _ _ h.2).1.ge (Algebra.self_mem_adjoin_singleton _ _)
  generalize ad D.L _ x = X at this
  induction this using Algebra.adjoin_induction generalizing b with
  | mem _ z => exact z ▸ st b hb
  | algebraMap r => rw [algebraMap_eq_diagonal, diagonal_map (map_zero _)]; exact (congrArg (· ∈ v750528 C k y P)
      (funext fun i => mulVec_diagonal (fun _ => P.j r) b i)).mpr (Submodule.smul_mem _ (P.j r) hb)
  | add _ _ _ _ p q => rw [Matrix.map_add _ (map_add _), add_mulVec]; exact add_mem (p b hb) (q b hb)
  | mul _ _ _ _ p q => rw [Matrix.map_mul, ← mulVec_mulVec]; exact p _ (q b hb)

end w581521.w260135.A
