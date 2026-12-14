import P.M73504
import P.M42150
import P.M48103

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w175273.v071449
open Matrix Complex w581521 w581521.L w175273.S Set Filter Topology
open w228282 (w221971 v708981)
section
variable {ι κ κ' w976281 : Type} {𝓡 : Subalgebra ℂ (ι → ℂ)} {M M' : ι → Matrix κ κ' ℂ} {v v' : ι → κ → ℂ}
def w347849 (𝓡 : Subalgebra ℂ (ι → ℂ)) (M : ι → Matrix κ κ' ℂ) : Prop := ∀ i j, (fun x => M x i j) ∈ 𝓡
def w245186 (𝓡 : Subalgebra ℂ (ι → ℂ)) (v : ι → κ → ℂ) : Prop := ∀ i, (fun x => v x i) ∈ 𝓡
theorem w220534 (z : ℂ) : (fun _ => z) ∈ 𝓡 := 𝓡.algebraMap_mem z
theorem w473002 {s : Finset κ} {f : κ → ι → ℂ} (h : ∀ i, f i ∈ 𝓡) : (fun x => ∑ i ∈ s, f i x) ∈ 𝓡 := Finset.sum_fn s f ▸ sum_mem fun i _ => h i
theorem w347849.c (A : Matrix κ κ' ℂ) : w347849 𝓡 fun _ => A := fun _ _ => w220534 _
theorem w245186.c (A : κ → ℂ) : w245186 𝓡 fun _ => A := fun _ => w220534 _
theorem w347849.v159054 (h : w347849 𝓡 M) : w347849 𝓡 fun x => (M x)ᵀ := fun i j => h j i
theorem w347849.add (h : w347849 𝓡 M) (h' : w347849 𝓡 M') : w347849 𝓡 fun x => M x + M' x := fun i j => add_mem (h i j) (h' i j)
theorem w347849.w942729 (h : w347849 𝓡 M) (c : ℂ) : w347849 𝓡 fun x => c • M x := fun i j => mul_mem (w220534 c) (h i j)
theorem w245186.add (h : w245186 𝓡 v) (h' : w245186 𝓡 v') : w245186 𝓡 fun x => v x + v' x := fun i => add_mem (h i) (h' i)
theorem w245186.v121055 (h : w245186 𝓡 v) (h' : w245186 𝓡 v') : w245186 𝓡 fun x => v x - v' x := fun i => sub_mem (h i) (h' i)
theorem w245186.w942729 (h : w245186 𝓡 v) (c : ℂ) : w245186 𝓡 fun x => c • v x := fun i => mul_mem (w220534 c) (h i)
theorem w245186.ad {n : ℕ} (L : w148367 n) {v : ι → w295602 n ℂ} (h : w245186 𝓡 v) : w347849 𝓡 fun x => ad L ℂ (v x) := fun i j => by
  simp only [w581521.ad, Matrix.sum_apply]; exact w473002 fun l => mul_mem (h l) (w220534 _)
variable [Fintype κ']
theorem w347849.mul {N : ι → Matrix κ' w976281 ℂ} (h : w347849 𝓡 M) (h' : w347849 𝓡 N) : w347849 𝓡 fun x => M x * N x := fun i j => w473002 fun l => mul_mem (h i l) (h' l j)
theorem w347849.v481252 {u : ι → κ' → ℂ} (h : w347849 𝓡 M) (h' : w245186 𝓡 u) : w245186 𝓡 fun x => M x *ᵥ u x := fun i => w473002 fun l => mul_mem (h i l) (h' l)
variable [DecidableEq κ'] {N : ι → Matrix κ' κ' ℂ}
theorem w347849.det (h : w347849 𝓡 N) : (fun x => (N x).det) ∈ 𝓡 := by
  simp only [det_apply']
  exact w473002 fun σ => mul_mem (w220534 _) (Finset.prod_fn Finset.univ (fun i x => N x (σ i) i) ▸ prod_mem fun i _ => h _ i)
theorem w347849.v308409 (h : w347849 𝓡 N) (d : (fun x => (N x).det⁻¹) ∈ 𝓡) : w347849 𝓡 fun x => (N x)⁻¹ := fun i j => by
  have : w347849 𝓡 fun x => (N x).updateRow j (Pi.single i 1) := fun p q => by
    simp only [updateRow_apply]
    split_ifs
    exacts [w220534 _, h p q]
  rw [show (fun x => (N x)⁻¹ i j) = fun x => (N x).det⁻¹ * ((N x).updateRow j (Pi.single i 1)).det from funext fun x => by
    rw [Matrix.inv_def, Matrix.smul_apply, adjugate_apply, Ring.inverse_eq_inv', smul_eq_mul]]
  exact mul_mem d this.det
def w464246 {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (x : X) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  mul_mem' := AnalyticAt.mul
  add_mem' := AnalyticAt.add
  algebraMap_mem' _ := analyticAt_const
def w605533 (S : Set ι) (t : ι → ℝ) : Subalgebra ℂ (ι → ℂ) where
  carrier := {f | ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ x ∈ S, ‖f x‖ ≤ C * max 1 (t x) ^ k}
  algebraMap_mem' z := ⟨‖z‖, 0, norm_nonneg _, fun _ _ => by simp⟩
  mul_mem' := fun ⟨C, k, p, h⟩ ⟨C', k', p', h'⟩ => ⟨C * C', k + k', mul_nonneg p p', fun y u => by
    rw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h y u) (h' y u) (norm_nonneg _) ((norm_nonneg _).trans (h y u))⟩
  add_mem' := fun ⟨C, k, p, h⟩ ⟨C', k', p', h'⟩ => ⟨C + C', k + k', add_nonneg p p', fun y u => by
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((h y u).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (k.le_add_right k')) p))
      ((h' y u).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (k'.le_add_left k)) p')))⟩
theorem w229559 {S : Set ι} {t : ι → ℝ} {f : ι → ℂ} (C : ℝ) (k : ℕ) (p : 0 ≤ C) (h : ∀ x ∈ S, ‖f x‖ ≤ C * max 1 (t x) ^ k) : f ∈ w605533 S t :=
  ⟨C, k, p, h⟩
theorem w206433 {S : Set ι} {t : ι → ℝ} {f f' : ι → ℂ} (h : f' ∈ w605533 S t) (u : ∀ x ∈ S, ‖f x‖ ≤ ‖f' x‖) : f ∈ w605533 S t :=
  let ⟨C, k, p, q⟩ := h; ⟨C, k, p, fun x v => (u x v).trans (q x v)⟩
theorem w783452 {S : Set ι} {t : ι → ℝ} {u : ι → κ' → ℂ} (h : w245186 (w605533 S t) u) (C : ℝ) (N : ℕ) :
    (fun x => ((C * (1 + ‖u x‖) ^ N : ℝ) : ℂ)) ∈ w605533 S t := by
  push_cast
  refine mul_mem (w220534 _) (pow_mem (add_mem (w220534 _) (w206433 (w473002 (s := Finset.univ) fun i => w206433 (f := fun x => (‖u x i‖ : ℂ)) (h i)
    fun _ _ => by simp) fun x _ => ?_)) N)
  rw [← ofReal_sum, norm_real, norm_real, norm_norm]
  exact ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => Finset.single_le_sum (f := fun i => ‖u x i‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)).trans (le_abs_self _)
end
variable {n : ℕ} {D : w194980 n} {μ₀ μ μ' x y s : w295602 n ℂ} {J : w295602 n ℝ} {a b : w427199 n ℝ} {B B' B₁ : w196953 D μ₀} {χ : w295602 n ℚ}
  {A : Matrix (Fin n) (Fin (w293545 D μ₀)) ℂ}
theorem v236714 {m : ℕ} {N : w427199 n ℂ} {F : Matrix (Fin n) (Fin m) ℂ} (h : N * F = 0) (r : F.rank = n - N.rank) (u : N *ᵥ x = 0) : ∃ c, F *ᵥ c = x := by
  have := N.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at this
  exact (Submodule.eq_of_le_of_finrank_eq (S₁ := F.mulVecLin.range) (S₂ := N.mulVecLin.ker) (by
    rintro _ ⟨c, rfl⟩; exact (mulVec_mulVec c N F).trans (by rw [h, zero_mulVec])) (r.trans (by rw [rank]; omega))).ge u
theorem w872844 (h : w012146 D μ₀ μ B) : (ad D.L ℂ μ + 1)ᵀ * of B = 0 := by
  rw [transpose_add, transpose_one, Matrix.add_mul, h.2.1, Matrix.one_mul, neg_add_cancel]
theorem w865828 (w244467 : w442062) (h : μ ∈ v202846 D μ₀) : v202846 D μ = v202846 D μ₀ ∧ w293545 D μ = w293545 D μ₀ := by
  have k : ∀ μ₀ μ, μ ∈ v202846 D μ₀ → w293545 D μ₀ ≤ w293545 D μ := fun μ₀ μ u => by
    obtain ⟨B₀, A, Ω, Φ, -, -, c, -, -, -, -, f, -⟩ := w244467 n D μ₀ (connectedComponentIn_nonempty_iff.1 ⟨μ, u⟩)
    obtain ⟨w, v, rfl⟩ := c.surjOn u
    have := rank_add_rank_le_card_of_mul_eq_zero (w872844 (f w v))
    rw [(f w v).2.2, rank_transpose, Fintype.card_fin] at this
    exact Nat.le_sub_of_add_le' this
  have e : v202846 D μ = v202846 D μ₀ := (connectedComponentIn_eq h).symm
  exact ⟨e, le_antisymm (k _ _ (e ▸ mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨μ, h⟩))) (k _ _ h)⟩
theorem w040329 (w244467 : w442062) (aut : w781405) (h : μ₀ ∈ w715738 D) : w632472 D μ₀ := by
  obtain ⟨B₀, A, Ω, Φ, -, -, c, -, -, -, -, f, -⟩ := w244467 n D μ₀ h
  refine ⟨(aut n D μ₀ h).1, fun μ u => ((aut n D μ₀ h).2.1 μ u).1, fun μ u => (c.surjOn u).elim fun w v => ⟨_, v.2 ▸ f w v.1⟩,
    fun μ B B' u u' => ?_⟩
  choose g e using fun j => v236714 (x := fun i => B' i j) (w872844 u) (by rw [u.2.2, rank_transpose, ← (w865828 w244467 u.1).2, w293545])
    (funext fun i => congrFun₂ (w872844 u') i j)
  have e' : of B' = of B * of fun i j => g j i := Matrix.ext fun i j => (congrFun (e j) i).symm
  refine ⟨_, ((isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (S := (of fun i j => g j i).mulVecLin.range) (le_antisymm (Submodule.finrank_le _) ?_))))).ne_zero, e'⟩
  rw [Module.finrank_fin_fun]
  exact u'.2.2.ge.trans (e' ▸ rank_mul_le_right _ _)
theorem w465068 (w244467 : w442062) (aut : w781405) : w610082 := fun _ _ _ h _ W A => (w040329 w244467 aut h).w465068 A W
theorem w894543 (h : v229830 D J) (x) : ad D.L ℂ (w412334 D J) *ᵥ ad D.L ℂ (w412334 D J) *ᵥ ad D.L ℂ (w412334 D J) *ᵥ x = ad D.L ℂ (w412334 D J) *ᵥ x := by
  rw [← v989340 (D := D) x]
  simp only [mulVec_add, w564255 h (v674970 x), (w093938 h (v881710 x)).1.2, w991370 h (w066881 x), mulVec_neg, neg_neg]
theorem w189047 (h : v229830 D J) (u : ad D.L ℂ (w412334 D J) *ᵥ x = -x) (v : ad D.L ℂ (w412334 D J) *ᵥ y = -y) : ad D.L ℂ x *ᵥ y = 0 := by
  have e : ad D.L ℂ (w412334 D J) *ᵥ ad D.L ℂ x *ᵥ y = (-2 : ℂ) • ad D.L ℂ x *ᵥ y := by rw [v511422, u, v, w846479, neg_mulVec, mulVec_neg]; module
  have := w894543 h (ad D.L ℂ x *ᵥ y)
  simp only [e, mulVec_smul] at this
  linear_combination (norm := module) -(6 : ℂ)⁻¹ • this
theorem w100594 (h : v229830 D J) (u : s ∈ G D ℂ 2) : v885041 D s *ᵥ w412334 D J = w412334 D J + s := by rw [v885041, add_mulVec, one_mulVec, w605519, w991370 h u, neg_neg]
theorem w098123 {χ : w295602 n ℝ} (P : w704041 D J χ) : ∃ c : ℝ, 0 < c ∧ ∀ x, w915289 D J x → c * ‖x‖ ^ 2 ≤ -w810378 D χ x := by
  refine (((isCompact_sphere (0 : w295602 n ℂ) 1).inter_right (t := {x | w915289 D J x}) ((G D ℂ 1).closed_of_finiteDimensional.inter
    (isClosed_eq (by fun_prop) (by fun_prop)))).exists_forall_le' (f := fun x => -w810378 D χ x) (Continuous.continuousOn (by
      unfold w810378 ad; fun_prop)) fun x u => neg_pos.2 (lt_of_not_ge fun v => by simpa [u.2.v480196 P v] using u.1)).imp fun c q => ⟨q.1, fun x u => ?_⟩
  by_cases z : x = 0
  · simp [z, w810378]
  have p := norm_pos_iff.2 z
  have := q.2 (((‖x‖ : ℂ))⁻¹ • x) ⟨by simp [norm_smul, p.ne'], Submodule.smul_mem _ _ u.1, by rw [mulVec_smul, u.2, smul_neg]⟩
  rwa [w230939, norm_inv, norm_real, norm_norm, inv_pow, ← mul_neg, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at this
structure w672824 (J : w295602 n ℝ) (A : Matrix (Fin n) (Fin (w293545 D μ₀)) ℂ) (B₁ : w196953 D μ₀) : Prop extends w632472 D μ₀ where
  pu : v229830 D J
  fr : w012146 D μ₀ (w412334 D J) B₁
  hA : ∀ c, ad D.L ℂ (w412334 D J) *ᵥ A *ᵥ c = -(A *ᵥ c)
  one : ∀ c, (of B₁)ᵀ *ᵥ A *ᵥ c = c
  w020667 : ∀ x, ad D.L ℂ (w412334 D J) *ᵥ x = -x → ∃ c, A *ᵥ c = x
  tr : ∀ B ∈ v869863 D μ₀, ((of B)ᵀ * A).det ≠ 0
  pt : ∀ μ ∈ v202846 D μ₀, ∃ J' ∈ w686899 D J, v132881 D ℂ *ᵥ μ = w412334 D J'
  size : ∃ (C : ℝ) (N : ℕ), ∀ a, w323984 D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖v708981 a *ᵥ w412334 D J‖) ^ N
def w364621 (J : w295602 n ℝ) (A : Matrix (Fin n) (Fin (w293545 D μ₀)) ℂ) (B : w196953 D μ₀) : w295602 (w293545 D μ₀) ℂ := ((of B)ᵀ * A)⁻¹ *ᵥ (of B)ᵀ *ᵥ w412334 D J
def w845117 (A : Matrix (Fin n) (Fin (w293545 D μ₀)) ℂ) (B : w196953 D μ₀) : ℂ := ((of B)ᵀ * A).det⁻¹
def ex (J : w295602 n ℝ) (A : Matrix (Fin n) (Fin (w293545 D μ₀)) ℂ) (χ : w295602 n ℚ) (B : w196953 D μ₀) : ℂ := w221971 (v508012 ℂ χ ⬝ᵥ w260135 D ℂ *ᵥ A *ᵥ w364621 J A B)
theorem w943339 (h : w427199 n ℂ) : (of (v481252 h B))ᵀ = (of B)ᵀ * h := (transpose_mul hᵀ (of B)).trans (by rw [transpose_transpose])
theorem w576984 (g) : (of (w894435 B g))ᵀ = gᵀ * (of B)ᵀ := transpose_mul (of B) g
theorem w363240 {ι : Type} {𝓡 : Subalgebra ℂ (ι → ℂ)} {β : ι → w196953 D μ₀} (h : w347849 𝓡 fun x => of (β x)) (d : (fun x => w845117 A (β x)) ∈ 𝓡) :
    w245186 𝓡 fun x => w364621 J A (β x) := ((h.v159054.mul (.c A)).v308409 d).v481252 (h.v159054.v481252 (.c _))
variable (K : w672824 J A B₁)
include K
theorem w672824.w216193 (m : B ∈ v869863 D μ₀) {c} : w364621 J A B = c ↔ (of B)ᵀ *ᵥ A *ᵥ c = (of B)ᵀ *ᵥ w412334 D J :=
  ⟨fun e => by rw [← e, w364621, mulVec_mulVec, mulVec_mulVec, mul_nonsing_inv _ (K.tr B m).isUnit, one_mulVec], fun e => by
    rw [w364621, ← e, mulVec_mulVec c, mulVec_mulVec, nonsing_inv_mul _ (K.tr B m).isUnit, one_mulVec]⟩
theorem w672824.w104755 (u : s ∈ G D ℂ 2) : v885041 D s * A = A := w231635 fun c => by
  rw [← mulVec_mulVec, v885041, add_mulVec, one_mulVec, w605519, w372472 K.pu (K.hA c) u, neg_zero, add_zero]
theorem w672824.w481950 (m : B ∈ v869863 D μ₀) {g} (d : g.det ≠ 0) : w364621 J A (w894435 B g) = w364621 J A B := by
  obtain ⟨μ, u⟩ := m
  rw [K.w216193 ⟨μ, w664489 d u⟩, w576984, ← mulVec_mulVec, ← mulVec_mulVec, (K.w216193 ⟨μ, u⟩).1 rfl]
theorem w672824.w019740 (m : B ∈ v869863 D μ₀) (u : s ∈ G D ℂ 2) : A *ᵥ w364621 J A (v481252 (v885041 D s) B) = A *ᵥ w364621 J A B + s := by
  obtain ⟨σ, rfl⟩ := K.w020667 s (w991370 K.pu u)
  rw [← mulVec_add, (K.w216193 (m.elim fun _ v => ⟨_, K.w665059 u v⟩) (c := w364621 J A B + σ)).2]
  rw [w943339, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ _ A, K.w104755 u, w100594 K.pu u, mulVec_add, mulVec_add, mulVec_add, (K.w216193 m).1 rfl]
theorem w672824.w464246 (m : B ∈ v869863 D μ₀) : w845117 A ∈ w464246 B ∧ w245186 (w464246 B) (w364621 J A) :=
  have h : w347849 (v071449.w464246 B) fun x => of x := w341602 B
  have d : w845117 A ∈ v071449.w464246 B := AnalyticAt.inv (h.v159054.mul (.c A)).det (K.tr B m)
  ⟨d, w363240 h d⟩
theorem w672824.w821346 : w380327 D μ₀ 1 0 (w845117 A) := ⟨fun _ m => AnalyticAt.analyticWithinAt (K.w464246 m).1, fun B _ g d => by
  rw [w845117, w576984, Matrix.mul_assoc, det_mul, det_transpose, pow_one, mul_inv, mul_right_comm, inv_mul_cancel₀ d, one_mul, w845117], fun s u B _ => by
  rw [w845117, w943339, Matrix.mul_assoc, K.w104755 u, w845117]; simp [w221971, v508012, dotProduct]⟩
theorem w672824.w426419 (χ) : w380327 D μ₀ 0 χ (ex J A χ) := ⟨fun _ m => (AnalyticAt.cexp' (analyticAt_const.mul (show _ ∈ v071449.w464246 _ from
  w473002 fun i => mul_mem (w220534 _) ((w347849.c _).v481252 ((w347849.c A).v481252 (K.w464246 m).2) i)))).analyticWithinAt, fun B m g d => by
  rw [ex, K.w481950 m d, pow_zero, mul_one, ex], fun s u B m => by
  rw [ex, K.w019740 m u, mulVec_add, (w730162 u).2.2, dotProduct_add, w232222, mul_comm, ex]⟩
theorem w672824.w109143 (u : w323984 D μ₀ a) : w509195 D a := ⟨u.2.1, fun _ => w781904 u, by
  obtain ⟨J', -, e⟩ := K.pt _ (w748455 u K.fr.1)
  have := congrArg star e
  rw [← w979309.1, w273037, w273037, w167445, w167445, w979309.1, mulVec_sub, mulVec_sub, e, mulVec_neg, mulVec_neg] at this
  exact neg_injective (sub_left_injective this)⟩
theorem w672824.w837989 (x) : A *ᵥ (of B₁)ᵀ *ᵥ x = (2 : ℂ)⁻¹ • (ad D.L ℂ (w412334 D J) *ᵥ ad D.L ℂ (w412334 D J) *ᵥ x - ad D.L ℂ (w412334 D J) *ᵥ x) := by
  obtain ⟨c, e⟩ := K.w020667 ((2 : ℂ)⁻¹ • (ad D.L ℂ (w412334 D J) *ᵥ ad D.L ℂ (w412334 D J) *ᵥ x - ad D.L ℂ (w412334 D J) *ᵥ x))
    (by rw [mulVec_smul, mulVec_sub, w894543 K.pu]; module)
  have z : ∀ y, (of B₁)ᵀ *ᵥ ad D.L ℂ (w412334 D J) *ᵥ y = -((of B₁)ᵀ *ᵥ y) := fun y => by
    rw [mulVec_mulVec, ← transpose_transpose (ad _ _ _), ← transpose_mul, K.fr.2.1, transpose_neg, neg_mulVec]
  rw [← e, ← K.one c, e, mulVec_smul, mulVec_sub, z, z]
  congr 1; module
theorem w672824.w596958 (cone : w964983.w731612) : ∃ C : ℝ, ∀ a b, w323984 D μ₀ a → w323984 D μ₀ b → a * b = 1 → ∃ J' η, v229830 D J' ∧
    v132881 D ℂ *ᵥ v708981 a *ᵥ w412334 D J = w412334 D J' ∧ ‖w845117 A (v481252 (v708981 b) B₁)‖ ≤ 1 ∧ ‖J'‖ ≤ C * ‖w845117 A (v481252 (v708981 b) B₁)‖⁻¹ ^ 2 ∧ w915289 D J η ∧
    (∀ χ, w704041 D J (v508012 ℝ (-χ)) → ‖ex J A χ (v481252 (v708981 b) B₁)‖ ≤ Real.exp (w810378 D (v508012 ℝ (-χ)) η)) ∧
    ad D.L ℂ (w412334 D J') *ᵥ (w047994 D ℂ *ᵥ v708981 a *ᵥ v508012 ℂ D.w + η) = 0 := by
  obtain ⟨C, c⟩ := w375192 K.pu cone
  refine ⟨|C|, fun a b u v e => ?_⟩
  obtain ⟨J', p, q⟩ := K.pt _ (w748455 u K.fr.1)
  obtain ⟨c1, c2⟩ := c a b J' (K.w109143 u) (K.w109143 v) e p q
  have w915672 := w756253 K.pu (K.w109143 v)
  obtain ⟨g1, g2, w731638⟩ := w290733 K.pu (K.w109143 u) (K.w109143 v) e (η := -(A *ᵥ w364621 J A (v481252 (v708981 b) B₁))) (by rw [mulVec_neg, K.hA]) (by
    have := K.w837989 (v708981 b *ᵥ (w412334 D J + -(A *ᵥ w364621 J A (v481252 (v708981 b) B₁))))
    rw [mulVec_mulVec _ _ (v708981 b), ← w943339, mulVec_add (of _)ᵀ, mulVec_neg, (K.w216193 (w478022 v ⟨_, K.fr⟩)).1 rfl, add_neg_cancel, mulVec_zero] at this
    linear_combination (norm := module) -(2 : ℂ) • this)
  have d : ‖w845117 A (v481252 (v708981 b) B₁)‖⁻¹ = ‖(1 + v556037 D J * (v708981 b - 1)).det‖ * ‖(1 + w087246 D J * (v708981 b - 1)).det‖ := by
    rw [w845117, norm_inv, inv_inv, ← norm_mul, ← w576756 K.pu (K.w109143 v), show v556037 D J + w087246 D J + w260135 D ℂ = A * (of B₁)ᵀ from w231635 fun x => by
      rw [← mulVec_mulVec, K.w837989]
      conv_rhs => rw [← v989340 (D := D) x]
      simp only [v556037, w087246, add_mulVec, ← mulVec_mulVec, smul_mulVec, sub_mulVec, neg_mulVec, one_mulVec, mulVec_add, (w093938 K.pu (v881710 x)).1.2,
        w991370 K.pu (w066881 x), mulVec_neg]
      module, Matrix.mul_assoc, det_one_add_mul_comm, w943339, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      show (of B₁)ᵀ * A = 1 from w231635 fun c => by rw [← mulVec_mulVec, K.one, one_mulVec], add_sub_cancel]
  refine ⟨J', _, w686899.v451400 p, q, by rw [← inv_inv ‖_‖, d]; exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le c1 w915672), c2.trans ?_, g1,
    fun χ P => ?_, q ▸ w731638⟩
  · rw [d]
    exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) (le_mul_of_one_le_right (norm_nonneg _) w915672) 2) (by positivity)
      (abs_nonneg C)
  · have := g2 _ P
    rw [show v337716 (v508012 ℝ (-χ)) = -v508012 ℂ χ from funext fun i => by simp [v337716, v508012], mulVec_neg _ (w260135 D ℂ), neg_dotProduct_neg] at this
    rw [ex, w149672, Real.exp_le_exp]
    nlinarith [g1.le P, Real.pi_gt_three]
theorem w672824.w187125 (cone : w964983.w731612) (P : w704041 D J (v508012 ℝ (-χ))) : w558391 B₁ 0 χ (ex J A χ) := ⟨K.w426419 χ, 1, 0, fun b v => by
  obtain ⟨_, c⟩ := K.w596958 cone
  obtain ⟨_, η, -, -, -, -, e1, e2, -⟩ := c _ b (K.grp b b v v).2 v (nonsing_inv_mul _ v.1.isUnit)
  simpa using (e2 χ P).trans (Real.exp_le_one_iff.2 (e1.le P))⟩
theorem w672824.w827209 (cone : w964983.w731612) (i) : w558391 B₁ 0 0 fun B => ((1 - w260135 D ℂ) *ᵥ A *ᵥ w364621 J A B) i := by
  refine ⟨⟨fun _ m => AnalyticAt.analyticWithinAt ((w347849.c _).v481252 ((w347849.c A).v481252 (K.w464246 m).2) i), fun B m g d => by
    rw [K.w481950 m d, pow_zero, mul_one], fun s u B m => by
    rw [K.w019740 m u, mulVec_add, sub_mulVec _ _ s, (w730162 u).2.2]; simp [w221971, v508012, dotProduct]⟩, ?_⟩
  obtain ⟨_, c⟩ := K.w596958 cone
  obtain ⟨C, N, -, q⟩ := (w347849.c (1 - w260135 D ℂ)).v481252 ((w347849.c A).v481252 (w363240 (J := J) (A := A) (𝓡 := w605533 {a | w323984 D μ₀ a} v115716) (β := fun a => v481252 (v708981 a) B₁)
    (w347849.mul (w347849.v159054 (M := v708981) fun i j => w229559 1 1 zero_le_one fun a _ => by simpa [v708981] using .inr (w678616 a i j)) (.c (of B₁)))
    ⟨1, 0, zero_le_one, fun b v => by
      obtain ⟨_, _, -, -, e, -⟩ := c _ b (K.grp b b v v).2 v (nonsing_inv_mul _ v.1.isUnit)
      simpa using e⟩)) i
  exact ⟨C, N, fun a v => max_eq_right (w415075 a) ▸ q a v⟩
theorem w672824.v989340 (cone : w964983.w731612) (P : w704041 D J (v508012 ℝ (-χ))) : ∃ (C : ℝ) (N : ℕ), ∀ a, w323984 D μ₀ a → ∃ s ∈ G D ℝ 2,
    v115716 (a * v885041 D s) * ‖(w845117 A * ex J A χ) (v481252 (v708981 a) B₁)‖ ^ (N + 1) ≤ C ∧ v115716 (a * v885041 D s)⁻¹ * ‖(w845117 A * ex J A χ) (v481252 (v708981 a) B₁)‖ ^ (N + 1) ≤ C := by
  obtain ⟨C, c⟩ := K.w596958 cone
  obtain ⟨κ, w269957, q⟩ := w098123 P
  obtain ⟨Z, N, z⟩ := K.size
  choose! Y η c1 c2 w915672 w905775 w383179 w550517 w548892 using fun b (v : w323984 D μ₀ b) => c _ b (K.grp b b v v).2 v (nonsing_inv_mul _ v.1.isUnit)
  obtain ⟨ε, e⟩ : ∃ ε : w427199 n ℝ → ℝ, ∀ a, ‖(w845117 A * ex J A χ) (v481252 (v708981 a) B₁)‖ = ε a := ⟨_, fun _ => rfl⟩
  have t : ∀ b, w323984 D μ₀ b → 0 < ε b ∧ ε b ≤ 1 ∧ ‖Y b‖ ≤ |C| * max 1 (ε b)⁻¹ ^ 2 ∧ ‖η b‖ ≤ (1 + κ⁻¹) * max 1 (ε b)⁻¹ ^ 1 := fun b v => by
    have d0 : 0 < ‖w845117 A (v481252 (v708981 b) B₁)‖ := norm_pos_iff.2 (inv_ne_zero (K.tr _ (w478022 v ⟨_, K.fr⟩)))
    have x0 : 0 < ‖ex J A χ (v481252 (v708981 b) B₁)‖ := norm_pos_iff.2 (w335586 _)
    have x1 := w550517 b v χ P
    have w838305 := x1.trans (Real.exp_le_one_iff.2 ((w383179 b v).le P))
    have w862646 := w915672 b v
    have w023185 := (le_inv_mul_iff₀ w269957).2 ((q _ (w383179 b v)).trans (((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)).trans
      ((Real.exp_neg _).trans_le ((inv_anti₀ (mul_pos d0 x0) ((mul_le_of_le_one_left x0.le w862646).trans x1)).trans (le_max_right 1 _)))))
    rw [← e, Pi.mul_apply, norm_mul]
    exact ⟨mul_pos d0 x0, mul_le_one₀ w862646 x0.le w838305, (w905775 b v).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (inv_pos.2 d0).le
      (le_max_of_le_right (inv_anti₀ (mul_pos d0 x0) (mul_le_of_le_one_right d0.le w838305))) 2) (sq_nonneg _) (abs_nonneg C)), by
      nlinarith [le_max_left 1 (‖w845117 A (v481252 (v708981 b) B₁)‖ * ‖ex J A χ (v481252 (v708981 b) B₁)‖)⁻¹, sq_nonneg (‖η b‖ - 1), norm_nonneg (η b)]⟩
  simp only [e]
  have v1 : w245186 (w605533 {a | w323984 D μ₀ a} fun a => (ε a)⁻¹) fun b => w412334 D (Y b) := (w245186.w942729 (v := fun b => v337716 (Y b)) (fun i => w229559 _ 2 (abs_nonneg C)
    fun b v => (norm_real _).trans_le ((norm_le_pi_norm _ i).trans (t b v).2.2.1)) _).v121055 (.c _)
  have v2 := (v1.ad D.L).v481252 (u := η) fun i => ⟨_, 1, by positivity, fun b v => (norm_le_pi_norm _ i).trans (t b v).2.2.2⟩
  have v3 : w245186 (w605533 {a | w323984 D μ₀ a} fun a => (ε a)⁻¹) fun b => w047994 D ℂ *ᵥ v708981 b⁻¹ *ᵥ v508012 ℂ D.w := fun i => w206433 (add_mem (v2 i)
    (w206433 (f := fun b => star (ad D.L ℂ (w412334 D (Y b)) *ᵥ η b) i) (v2 i) fun _ _ => (norm_star _).le)) fun b v => le_of_eq (by
      have k := w548892 b v
      rw [mulVec_add] at k
      have k' := congrArg star k
      rw [star_add, w579423, ← w979309.2.1, w273037, w273037, ← w118588, w158416, w118588, w979309.2.1, w167445, w550753, w846479, sub_mulVec, neg_mulVec, ← W,
        w306240.1 (v881710 _), star_zero] at k'
      exact congrArg (‖· i‖) (show w047994 D ℂ *ᵥ v708981 b⁻¹ *ᵥ v508012 ℂ D.w = ad D.L ℂ (w412334 D (Y b)) *ᵥ η b + star (ad D.L ℂ (w412334 D (Y b)) *ᵥ η b) by
        linear_combination (norm := module) -k - k'))
  obtain ⟨X, r, w214124, x⟩ := w783452 ((v1.add ((v1.ad D.L).v481252 v3)).v121055 (((v3.ad D.L).v481252 ((v1.ad D.L).v481252 v3)).w942729 2⁻¹)) Z N
  refine ⟨1 + n * (n * X), r, fun b v => ?_⟩
  have u := (K.grp b b v v).2
  have m := (G D ℝ 2).smul_mem 2⁻¹ (w066881 (b⁻¹ *ᵥ v508012 ℝ D.w))
  have u' := (K.grp _ _ u (K.v905798 m)).1
  have k := (K.w109143 u).w059037 (v508012 ℂ D.w) (w412334 D J)
  rw [← W, w306240.1 (w745922 K.pu), Nat.cast_zero, zero_smul, mulVec_zero] at k
  have w456038 := congrArg (w047994 D ℂ *ᵥ ·) k
  have w475049 := congrArg (w260135 D ℂ *ᵥ ·) k
  simp only [(w162415 (v708981 b⁻¹ *ᵥ _) _).2, (K.w109143 u).w, ← W.eq_1, c2 b v, w306240.1 (v881710 _), w306240.1 (w066881 _), mulVec_zero, w605519 _ (w412334 D (Y b)),
    w991370 (c1 b v) (w066881 _), Nat.cast_one, one_smul] at w456038 w475049
  have w617143 := z _ u'
  rw [w024719, w837064, ← mulVec_mulVec, w100594 K.pu (w147126 m), mulVec_add, w781904 u (w147126 m), ← S.v989340 (D := D) (v708981 b⁻¹ *ᵥ _), c2 b v, add_assoc,
    show w260135 D ℂ *ᵥ _ + v337716 _ = -((2 : ℂ)⁻¹ • ad D.L ℂ (w047994 D ℂ *ᵥ v708981 b⁻¹ *ᵥ v508012 ℂ D.w) *ᵥ w047994 D ℂ *ᵥ v708981 b⁻¹ *ᵥ w412334 D J) by
      rw [show v337716 _ = (2 : ℂ)⁻¹ • w260135 D ℂ *ᵥ v708981 b⁻¹ *ᵥ v508012 ℂ D.w by
        rw [← w118588, ← w979309.2.2, v708981, v708981, ← w801708, ← w801708]; exact funext fun i => by simp [v337716, -mulVec_mulVec]]
      linear_combination (norm := module) -(2 : ℂ)⁻¹ • w475049, add_neg_eq_zero.1 w456038.symm, ← sub_eq_add_neg] at w617143
  obtain ⟨t1, t2, -⟩ := t b v
  have x1 := ((le_abs_self _).trans (norm_real _).ge).trans (x b v)
  rw [max_eq_right ((one_le_inv₀ t1).2 t2), inv_pow, ← div_eq_mul_inv] at x1
  have f : ∀ a : w427199 n ℝ, (∀ i j, |a i j| ≤ X / ε b ^ r) → v115716 a * ε b ^ (r + 1) ≤ 1 + n * (n * X) := fun a w => by
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => Finset.sum_le_sum (s := Finset.univ) fun j _ => w i j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ (pow_pos t1 r)] at this
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one t1.le t2 r.le_succ) (zero_le_one.trans (w415075 a))).trans ?_
    rw [v115716, add_mul, one_mul]
    exact add_le_add (pow_le_one₀ t1.le t2) this
  refine ⟨_, neg_mem m, ?_⟩
  generalize (2 : ℝ)⁻¹ • w260135 D ℝ *ᵥ b⁻¹ *ᵥ v508012 ℝ D.w = σ at m u' w617143
  rw [show b * v885041 D (-σ) = (b⁻¹ * v885041 D σ)⁻¹ from (inv_eq_right_inv (by
    rw [show b * v885041 D (-σ) = v885041 D (-σ) * b by rw [v885041, mul_add, add_mul, v.2.1, v.2.2.1 _ (neg_mem m), mul_one, one_mul], mul_assoc,
      ← mul_assoc (v885041 D σ), w469098 m, one_mul, nonsing_inv_mul _ v.1.isUnit])).symm, nonsing_inv_nonsing_inv _ u'.1.isUnit]
  exact ⟨f _ fun i j => ((le_add_of_nonneg_left (abs_nonneg _)).trans (w617143 i j)).trans x1,
    f _ fun i j => ((le_add_of_nonneg_right (abs_nonneg _)).trans (w617143 i j)).trans x1⟩
omit K
theorem w018902 {ψ : w295602 n ℚ} (P : w704041 D J (v508012 ℝ (-ψ))) (χ : w295602 n ℚ) : ∀ᶠ m : ℕ in atTop, w704041 D J (v508012 ℝ (-(χ + m • ψ))) := by
  have := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (v508012 ℝ χ)).const_sub (v508012 ℝ (-ψ))
  rw [zero_smul, sub_zero] at this
  filter_upwards [this.eventually (w400953 P), eventually_gt_atTop 0] with m u m0 v w z
  have p : (0 : ℝ) < m := Nat.cast_pos.2 m0
  rw [show v508012 ℝ (-(χ + m • ψ)) = (m : ℝ) • (v508012 ℝ (-ψ) - (m : ℝ)⁻¹ • v508012 ℝ χ) from funext fun i => by
    simp [v508012, p.ne', sub_eq_add_neg, mul_add], smul_dotProduct]
  exact mul_pos p (u v w z)
def w151962 (D : w194980 n) (μ : w295602 n ℂ) (X : Set (w295602 n ℂ)) (m : ℕ) : Prop := ∃ (B₀ A : Matrix (Fin n) (Fin m) ℂ) (Ω : Set (w295602 m ℂ)) (Φ : _ → w295602 n ℂ),
  IsOpen Ω ∧ BijOn Φ Ω X ∧ ad D.L ℂ μ * A = -A ∧ Aᵀ * B₀ = 1 ∧ ∀ w ∈ Ω, ContinuousAt Φ w ∧
    (ad D.L ℂ (Φ w))ᵀ * ((e2 D (-(A *ᵥ w)))ᵀ * B₀) = -((e2 D (-(A *ᵥ w)))ᵀ * B₀) ∧ ((e2 D (-(A *ᵥ w)))ᵀ * B₀).rank = m
theorem v233583 (cone : w964983.w731612) (w244467 : w442062) (aut : w781405) (h : μ₀ ∈ w715738 D) : ∃ B₀ : w196953 D μ₀, ∃ k χ E, v870906 B₀ k χ E := by
  have c := w040329 w244467 aut h
  obtain ⟨J, v₀, s₀, pu, w573381, hs, e0⟩ := id h
  have dq := fun μ => w176196 (μ := μ) pu w573381 hs
  rw [← show μ₀ = w539019 D J v₀ s₀ from e0] at dq
  have m : w412334 D J ∈ v202846 D μ₀ := (dq _).2 ⟨J, mem_connectedComponentIn pu, 0, zero_mem _, 0, zero_mem _, by
    obtain ⟨a, b, c⟩ := w175670 pu (zero_mem (G D ℝ 1)) (zero_mem (G D ℂ 2))
    rw [← S.v989340 (D := D) (w539019 D J 0 0), a, b, c, show v337716 (0 : w295602 n ℝ) = 0 from funext fun _ => ofReal_zero, w412334]; simp⟩
  obtain ⟨de, w396367⟩ := w865828 w244467 m
  obtain ⟨B₀, A, Ω, Φ, op, w723868, hA, w085426, f⟩ : w151962 D (w412334 D J) (v202846 D μ₀) (w293545 D μ₀) := by
    rw [← de, ← w396367]
    obtain ⟨B₀, A, Ω, Φ, a1, -, a2, a3, -, w560602, w531508, w142267, -⟩ := w244467 n D _ (connectedComponentIn_subset _ _ m)
    exact ⟨B₀, A, Ω, Φ, a1, a2, w560602, w531508, fun w v => ⟨(a3 w v).continuousAt, (w142267 w v).2⟩⟩
  have tr := fun μ u => ((aut n D _ (connectedComponentIn_subset _ _ m)).2.1 μ u).2.1
  simp only [show ∀ a, w323984 D (w412334 D J) a ↔ w323984 D μ₀ a from fun a => by simp only [w323984, de], de] at tr
  have hA' : ∀ c, ad D.L ℂ (w412334 D J) *ᵥ A *ᵥ c = -(A *ᵥ c) := fun c => by rw [mulVec_mulVec, hA, neg_mulVec]
  have w925231 : ∀ c, B₀ᵀ *ᵥ A *ᵥ c = c := fun c => by rw [mulVec_mulVec, ← transpose_transpose A, ← transpose_mul, w085426, transpose_one, one_mulVec]
  obtain ⟨fb, w975834, w511031, f1, f2⟩ : ∃ fb : _ → w196953 D μ₀, (∀ x, AnalyticAt ℂ fb x) ∧ (∀ w ∈ Ω, w012146 D μ₀ (Φ w) (fb w)) ∧
      (∀ w c, (of (fb w))ᵀ *ᵥ A *ᵥ c = c) ∧ ∀ w, (of (fb w))ᵀ *ᵥ w412334 D J = B₀ᵀ *ᵥ w412334 D J - w := by
    refine ⟨fun w => v481252 (e2 D (-(A *ᵥ w))) (of.symm B₀), fun x => AnalyticAt.pi fun i => AnalyticAt.pi fun j => ?_,
      fun w v => ⟨w723868.mapsTo v, (f w v).2⟩, fun w c => ?_, fun w => ?_⟩
    · have a : w347849 (w464246 x) fun w => ad D.L ℂ (-(A *ᵥ w)) := w245186.ad _ fun i => neg_mem
        ((w347849.c A).v481252 (u := id) (fun i => analyticAt_pi_iff.1 analyticAt_id i) i)
      simp only [e2, pow_two]
      exact ((((w347849.c 1).add a).add ((a.mul a).w942729 _)).v159054.mul (.c B₀)) i j
    all_goals simp only [w943339, Equiv.apply_symm_apply, w925231, sub_eq_add_neg, e2, pow_two, ← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec, w846479, neg_mulVec, mulVec_neg,
      w189047 pu (hA' _) (hA' _), w605519 _ (w412334 D J), hA', neg_neg, neg_zero, mulVec_zero, smul_zero, add_zero, mulVec_add]
  have w207706 : ∀ w, (of (fb w))ᵀ * A = 1 := fun w => w231635 fun c => by rw [← mulVec_mulVec, f1, one_mulVec]
  have st : ∀ μ B, w012146 D μ₀ μ B → ∃ w ∈ Ω, Φ w = μ ∧ ((of B)ᵀ * A)ᵀ.det ≠ 0 ∧ B = w894435 (fb w) ((of B)ᵀ * A)ᵀ := fun μ B u => by
    obtain ⟨w, v, rfl⟩ := w723868.surjOn u.1
    obtain ⟨g, d, rfl⟩ := c.two _ _ _ (w511031 w v) u
    rw [w576984, Matrix.mul_assoc, w207706, Matrix.mul_one, transpose_transpose]
    exact ⟨w, v, rfl, d, rfl⟩
  obtain ⟨w₀, o, e1⟩ := w723868.surjOn m
  have K : w672824 J A (fb w₀) := ⟨c, pu, e1 ▸ w511031 w₀ o, hA', f1 w₀, fun x u => v236714 (N := ad D.L ℂ (w412334 D J) + 1)
    (by rw [Matrix.add_mul, hA, Matrix.one_mul, neg_add_cancel]) ((le_antisymm (rank_le_width A) (by
      simpa [w207706] using rank_mul_le_right (of (fb w₀))ᵀ A)).trans w396367.symm) (by rw [add_mulVec, u, one_mulVec, neg_add_cancel]),
    fun B ⟨μ, u⟩ => (st μ B u).elim fun _ v => det_transpose ((of B)ᵀ * A) ▸ v.2.2.1,
    fun μ u => let ⟨y, a, _, b, _, d, e⟩ := (dq μ).1 u; ⟨y, a, e ▸ (w175670 (w686899.v451400 a) b d).1⟩, ((aut n D μ₀ h).2.1 _ m).2.2⟩
  replace st : ∀ μ B, w012146 D μ₀ μ B → B₀ᵀ *ᵥ w412334 D J - w364621 J A B ∈ Ω ∧ Φ (B₀ᵀ *ᵥ w412334 D J - w364621 J A B) = μ ∧ ((of B)ᵀ * A)ᵀ.det ≠ 0 ∧
      B = w894435 (fb (B₀ᵀ *ᵥ w412334 D J - w364621 J A B)) ((of B)ᵀ * A)ᵀ := fun μ B u => by
    obtain ⟨w, v⟩ := st μ B u
    rwa [show w364621 J A B = B₀ᵀ *ᵥ w412334 D J - w by
      rw [v.2.2.2, K.w481950 ⟨_, w511031 w v.1⟩ v.2.2.1, K.w216193 ⟨_, w511031 w v.1⟩, f1, f2], sub_sub_cancel]
  obtain ⟨ψ, P⟩ := (DenseRange.piMap fun _ : Fin n => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds
    (w400953 (show w704041 D J _ from fun v m => (pu.2.2.1.choose_spec v m).2))
  replace P : w704041 D J (v508012 ℝ (- -ψ)) := (neg_neg ψ).symm ▸ P
  refine ⟨fb w₀, 1, -ψ, w845117 A * ex J A (-ψ), c, ⟨_, K.fr⟩, ⟨Ω, fb, fun B => B₀ᵀ *ᵥ w412334 D J - w364621 J A B, fun B => ((of B)ᵀ * A)ᵀ, op, w975834,
    fun w v => ⟨_, w511031 w v⟩, fun B ⟨μ, u⟩ => ⟨AnalyticAt.pi ((w245186.c _).v121055 (K.w464246 ⟨μ, u⟩).2), ((w347849.v159054 (𝓡 := w464246 B) (M := fun x => of x)
      (w341602 B)).mul (.c A)).v159054.det, (st μ B u).1, (st μ B u).2.2⟩, fun x u => ?_⟩, by simpa using K.w821346.mul (K.w426419 (-ψ)),
    fun B u => mul_ne_zero (inv_ne_zero (K.tr B u)) (w335586 _), K.v989340 cone P, fun μ μ' B B' u u' ne => by_contra fun z => ?_, fun χ => ?_⟩
  · obtain ⟨Z, N, z⟩ := K.size
    obtain ⟨X, r, w214124, q⟩ := (((w347849.c (of (fb w₀))ᵀ).mul (N := fun a => v708981 a⁻¹) (𝓡 := w605533 {a | w323984 D μ₀ a} fun a => 1 + ‖v708981 a *ᵥ w412334 D J‖)
      fun i j => ⟨|Z|, N, abs_nonneg Z, fun a v => (norm_real _).trans_le (((le_add_of_nonneg_left (abs_nonneg _)).trans (z a v i j)).trans
        (mul_le_mul (le_abs_self Z) (pow_le_pow_left₀ (by positivity) (le_max_right _ _) N) (by positivity) (abs_nonneg Z)))⟩).mul (.c A)).det
    obtain ⟨R, -, w⟩ := w931134 (φ := fun μ : w295602 n ℂ => max ‖-((2 : ℂ)⁻¹ • ad D.L ℂ μ *ᵥ star μ)‖
      (X * max 1 (1 + ‖μ - (2 : ℂ)⁻¹ • ad D.L ℂ μ *ᵥ star μ‖) ^ r)) (by unfold ad; fun_prop) (‖Φ x‖ + 1)
    refine ⟨R, ((f x u).1.norm.eventually_lt_const (lt_add_one _)).mp (mem_of_superset (op.mem_nhds u) fun y v t => ?_)⟩
    obtain ⟨a, s, a1, s1, e⟩ := tr _ (w723868.mapsTo v)
    obtain ⟨p, p1, t', t1, rfl⟩ := w889286 s1
    have a2 := (c.grp _ _ a1 (c.v905798 p1)).1
    have s2 := (G D ℂ 2).smul_mem I (w147126 t1)
    have w833695 : star (I • v337716 t') = -(I • v337716 t') := by rw [star_smul, w158416, star_def, conj_I, neg_smul]
    rw [← v885041, ← w222806 (w147126 p1) s2, ← w837064, ← mul_assoc, ← v708981, ← w024719] at e
    generalize a * v885041 D p = a' at a2 e
    generalize I • v337716 t' = σ at s2 w833695 e
    have e' : (2 : ℂ)⁻¹ • ad D.L ℂ (Φ y) *ᵥ star (Φ y) = σ := by
      rw [e, ← mulVec_mulVec, w273037, ← (K.w109143 a2).w059037, w100594 pu s2, star_add, w833695, w167445, ← mulVec_smul]
      refine Eq.trans (congrArg _ ?_) (w781904 a2 s2)
      simp only [w512220, add_mulVec, mulVec_add, mulVec_sub, mulVec_neg, w567354, w212288 (w745922 pu), w212288 s2, w991370 pu s2, w605519 σ (w412334 D J)]
      module
    have w223984 := c.w665059 (neg_mem s2) (w281198 (w302944 (c.grp _ _ a2 a2).2.2.1) (w985350 (c.grp _ _ a2 a2).2) (w748455 a2 m)
      (by rw [mulVec_mulVec, ← w024719, nonsing_inv_mul _ a2.1.isUnit, w178345, one_mulVec]; exact K.fr))
    rw [neg_neg, mulVec_mulVec, ← w694766 a2 s2, ← e] at w223984
    obtain ⟨g, d, y2⟩ := c.two _ _ _ w223984 (w511031 y v)
    have w501625 := congrArg det (w207706 y)
    rw [y2, w576984, w943339, w943339, Matrix.mul_assoc, Matrix.mul_assoc, K.w104755 (neg_mem s2), det_mul, det_transpose, det_one] at w501625
    have w822701 := w _ t.le
    rw [e', max_le_iff, e, ← mulVec_mulVec, w100594 pu s2, mulVec_add, w781904 a2 s2, add_sub_cancel_right] at w822701
    exact ⟨_, _, g, ⟨(c.grp _ _ a2 a2).2, neg_mem s2, d, y2⟩, w822701.1, (inv_eq_of_mul_eq_one_right w501625).symm ▸ (q _ a2).trans w822701.2⟩
  · have s : A *ᵥ w364621 J A B' - A *ᵥ w364621 J A B ∈ G D ℂ 2 := by
      have : (1 - w260135 D ℂ) *ᵥ A *ᵥ w364621 J A B = (1 - w260135 D ℂ) *ᵥ A *ᵥ w364621 J A B' := funext fun i => not_not.1 fun v => z ⟨_, K.w827209 cone i, v⟩
      rw [sub_mulVec, sub_mulVec, one_mulVec, one_mulVec] at this
      rw [show _ - _ = w260135 D ℂ *ᵥ (A *ᵥ w364621 J A B' - A *ᵥ w364621 J A B) by rw [mulVec_sub]; linear_combination (norm := module) -this]
      exact w066881 _
    have := (st _ _ (c.w665059 s u)).2.1
    rw [← w925231 (w364621 _ _ _), K.w019740 ⟨_, u⟩ s, add_sub_cancel, w925231, (st _ _ u').2.1] at this
    exact ne _ s (by rw [this, mulVec_mulVec, w469098 s, one_mulVec])
  · obtain ⟨j, u, v⟩ := ((w018902 P χ).and (w018902 P 0)).exists
    rw [zero_add] at v
    exact ⟨j, _, _, K.w187125 cone u, K.w187125 cone v, fun _ _ => w335586 _, fun _ _ => w335586 _⟩
theorem w495388 (cone : w964983.w731612) (w244467 : w442062) (aut : w781405) : w594480 := fun _ _ _ h _ A => let ⟨_, _, _, _, K⟩ := v233583 cone w244467 aut h; K.w398010 A
end w175273.v071449
