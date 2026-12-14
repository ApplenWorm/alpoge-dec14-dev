import Mathlib
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace w399838.w561525.w105255
open Matrix Finset Function
open Module (finrank)
section
variable {K J : Type} [Field K] [Fintype J] {n : ℕ} {d : J → ℕ} {π : ∀ j, Matrix (Fin (d j)) (Fin n) K}
  {ι : ∀ j, Matrix (Fin n) (Fin (d j)) K} (o : ∀ j, π j * ι j = 1) (z : ∀ i j, i ≠ j → π i * ι j = 0)
include o z
theorem w383890 {c : ℕ} (B : ∀ j, Matrix (Fin (d j)) (Fin c) K) (i : J) : π i * ∑ j, ι j * B j = B i := by
  rw [Matrix.mul_sum, sum_eq_single i (fun j _ e => by rw [← Matrix.mul_assoc, z i j e.symm, Matrix.zero_mul]) (by simp),
    ← Matrix.mul_assoc, o, Matrix.one_mul]
theorem w571868 (x : ∀ j, Fin (d j) → K) (i : J) : π i *ᵥ ∑ j, ι j *ᵥ x j = x i := by
  rw [mulVec_sum, sum_eq_single i (fun j _ e => by rw [mulVec_mulVec, z i j e.symm, zero_mulVec]) (by simp),
    mulVec_mulVec, o, one_mulVec]
theorem w686464 (N : ∀ j, Matrix (Fin (d j)) (Fin (d j)) K) (s : Finset J) :
    (1 + ∑ j ∈ s, ι j * (N j * π j)).det = ∏ j ∈ s, (1 + N j).det := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih =>
    have : ι a * (N a * π a) * ∑ j ∈ s, ι j * (N j * π j) = 0 := by
      rw [Finset.mul_sum]
      exact sum_eq_zero fun j m => by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (π a), z a j fun e => h (e ▸ m)]; simp
    rw [sum_insert h, prod_insert h, ← ih, ← show (1 + ι a * (N a * π a)).det = (1 + N a).det by
      rw [det_one_add_mul_comm, Matrix.mul_assoc, o, Matrix.mul_one], ← det_mul, mul_add, mul_one, add_mul, one_mul, this,
      add_zero, add_assoc]
theorem w069380 {M Y T : Matrix (Fin n) (Fin n) K} {N : ∀ j, Matrix (Fin (d j)) (Fin (d j)) K} (i : ∀ j, N j * π j = π j * M)
    (e : M = 1 + Y * T) (p : ∑ j, ι j * (π j * Y) = Y) : M.det = ∏ j, (N j).det := by
  have := w686464 o z (fun j => N j - 1) univ
  simp only [add_sub_cancel, Matrix.sub_mul, i, e, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul, add_sub_cancel_left] at this
  rw [e, ← p, ← this]; simp only [Finset.sum_mul, Matrix.mul_assoc]
theorem w105579 (T : Matrix (Fin n) (Fin n) K) (B : ∀ j, Matrix (Fin (d j)) (Fin n) K) :
    (1 - ∑ j, ι j * π j) * (T + ∑ j, ι j * B j) = (1 - ∑ j, ι j * π j) * T := by
  rw [mul_add, add_eq_left, sub_mul, one_mul, Finset.sum_mul]
  simp only [Matrix.mul_assoc, w383890 o z, sub_self]
omit o z in
theorem w861673 {A B : Matrix (Fin n) (Fin n) K} (h : ∀ i, π i * A = π i * B)
    (q : (1 - ∑ j, ι j * π j) * A = (1 - ∑ j, ι j * π j) * B) : A = B := by
  simpa only [sub_mul, one_mul, Finset.sum_mul, Matrix.mul_assoc, h, sub_left_inj] using q
theorem w925716 {A : Matrix (Fin n) (Fin n) K} {B : ∀ j, Matrix (Fin (d j)) (Fin (d j)) K} (h : ∀ j, A * ι j = ι j * B j) :
    ∑ j, (B j).rank ≤ A.rank := by
  obtain ⟨f, e⟩ : ∃ f : (∀ j, LinearMap.range (B j).mulVecLin) →ₗ[K] Fin n → K, ∀ v, f v = ∑ j, ι j *ᵥ (v j).1 :=
    ⟨∑ j, (ι j).mulVecLin ∘ₗ Submodule.subtype _ ∘ₗ .proj j, fun v => by simp⟩
  refine (Module.finrank_pi_fintype K).ge.trans (LinearMap.finrank_le_finrank_of_injective
    (f := f.codRestrict (LinearMap.range A.mulVecLin) fun v => ?_) fun v w c => funext fun j => Subtype.ext ?_)
  · rw [e]
    refine sum_mem fun j _ => (v j).2.elim fun w c => ⟨ι j *ᵥ w, ?_⟩
    rw [← c, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, h]
  rw [← w571868 o z (fun j => (v j).1), ← e, show f v = f w from congrArg Subtype.val c, e, w571868 o z fun j => (w j).1]
end
theorem w775305 {a b : ℕ} {G G' κ : Matrix (Fin a) (Fin a) ℚ} {φ : Matrix (Fin a) (Fin b) ℚ} {ψ : Matrix (Fin b) (Fin a) ℚ}
    (i : G * G' = 1) (k : Gᵀ * κ * G = κ) (s : κᵀ = κ) (p : φᵀ * κ * (φ * ψ) = φᵀ * κ) (N : ℚ) (x w) :
    (N • x - (G * N • (φ * ψ) * G') *ᵥ x) ⬝ᵥ κ *ᵥ G *ᵥ φ *ᵥ w = 0 := by
  rw [show N • x - (G * N • (φ * ψ) * G') *ᵥ x = G *ᵥ N • (1 - φ * ψ) *ᵥ G' *ᵥ x by
    simp [mulVec_smul, smul_mulVec, sub_mul, sub_mulVec, smul_sub, mulVec_sub, i, Matrix.mul_assoc], ← vecMul_transpose,
    ← dotProduct_mulVec, mulVec_mulVec _ Gᵀ, mulVec_mulVec _ (Gᵀ * κ), k, mulVec_mulVec _ κ, dotProduct_mulVec, ← mulVec_transpose,
    transpose_mul, s, mulVec_smul, mulVec_mulVec, Matrix.mul_sub, p]
  simp
theorem w638888 {a b e q : ℕ} {κ : Matrix (Fin a) (Fin a) ℤ} {μ : Matrix (Fin b) (Fin b) ℤ} {φ : Matrix (Fin a) (Fin b) ℚ}
    (e0 : 0 < e) (n : μ.det ≠ 0) (k : φᵀ * κ.map (Int.cast : ℤ → ℚ) * φ = (e : ℚ) • μ.map (Int.cast : ℤ → ℚ))
    (h : ∀ i j, (q : ℚ) * φ i j ∈ (⊥ : Subring ℚ)) : ∃ ψ : Matrix (Fin b) (Fin a) ℚ, ψ * φ = 1 ∧
      φᵀ * κ.map (Int.cast : ℤ → ℚ) * (φ * ψ) = φᵀ * κ.map (Int.cast : ℤ → ℚ) ∧
      ∀ i j, ((e * μ.det.natAbs ^ 2 * q : ℕ) : ℚ) * ψ i j ∈ (⊥ : Subring ℚ) := by
  have n' : (e * μ.det : ℚ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 e0.ne') (Int.cast_ne_zero.2 n)
  have u : ∀ A B : Matrix (Fin b) (Fin b) ℤ, A * B = μ.det • 1 →
      A.map (Int.cast : ℤ → ℚ) * B.map (Int.cast : ℤ → ℚ) = (μ.det : ℚ) • (1 : Matrix _ _ ℚ) :=
    fun A B c => (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans (by rw [c]; ext i j; rw [map_apply, Matrix.smul_apply]; simp [one_apply])
  refine ⟨(e * μ.det : ℚ)⁻¹ • (μ.adjugate.map (Int.cast : ℤ → ℚ) * (φᵀ * κ.map (Int.cast : ℤ → ℚ))), ?_, ?_, fun i j => ?_⟩
  · rw [Matrix.smul_mul, Matrix.mul_assoc, k, Matrix.mul_smul, u _ _ (adjugate_mul μ), smul_smul (e : ℚ), inv_smul_smul₀ n']
  · rw [← Matrix.mul_assoc, k, Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.smul_mul, u _ _ (mul_adjugate μ), smul_smul (e : ℚ),
      Matrix.smul_mul, inv_smul_smul₀ n', Matrix.one_mul]
  convert mul_mem (intCast_mem _ μ.det) (sum_mem (t := univ) fun u _ => mul_mem (intCast_mem _ (μ.adjugate i u))
    (sum_mem (t := univ) fun v _ => mul_mem (h v u) (intCast_mem _ (κ v j)))) using 1
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, Matrix.smul_apply, mul_apply, smul_eq_mul, Finset.mul_sum,
    map_apply, transpose_apply]
  have := right_ne_zero_of_mul n'
  have := left_ne_zero_of_mul n'
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by field_simp
theorem w848327 {n : ℕ} {γ η : GL (Fin n) ℤ} {v : Matrix (Fin n) (Fin n) ℤ} {c : ℕ} (h : ∀ i j, ((2 * c + 1 : ℕ) : ℤ) ∣ (γ.1 - 1) i j)
    (a : ∀ i j, |(η.1 * v * η⁻¹.1) i j| ≤ c) (b : ∀ i j, |((η * γ).1 * v * (η * γ)⁻¹.1) i j| ≤ c) : γ.1 * v = v * γ.1 := by
  obtain ⟨f, e⟩ : ∃ f : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) (ZMod (2 * c + 1)), ∀ A, f A = 0 ↔
    ∀ i j, ((2 * c + 1 : ℕ) : ℤ) ∣ A i j := ⟨(Int.castRingHom _).mapMatrix, fun A => Matrix.ext_iff.symm.trans
      (forall₂_congr fun i j => ZMod.intCast_zmod_eq_zero_iff_dvd (A i j) (2 * c + 1))⟩
  have g : f γ.1 = 1 := by simpa [sub_eq_zero] using (e _).2 h
  have g' : f γ⁻¹.1 = 1 := by rw [← one_mul (f _), ← g, ← map_mul, γ.mul_inv, map_one, g]
  have : η.1 * v * η⁻¹.1 = (η * γ).1 * v * (η * γ)⁻¹.1 := Matrix.ext fun i j => sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd
    ((e (η.1 * v * η⁻¹.1 - (η * γ).1 * v * (η * γ)⁻¹.1)).1 (by
      simp only [map_sub, _root_.mul_inv_rev, Units.val_mul, map_mul, g, g', mul_one, one_mul, sub_self]) i j)
    ((abs_sub _ _).trans_lt (by have := a i j; have := b i j; omega)))
  rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul, ← mul_assoc, Units.mul_left_inj, mul_assoc, mul_assoc, Units.mul_right_inj,
    ← mul_assoc, Units.eq_mul_inv_iff_mul_eq] at this
  exact this.symm
theorem w347113 {a b c e : Type} [Fintype b] [Fintype c] {α : Matrix a b ℚ} {B : Matrix b c ℚ} {β : Matrix c e ℚ} {d d' N : ℕ}
    (h : ∀ i j, (d : ℚ) * α i j ∈ (⊥ : Subring ℚ)) (h' : ∀ i j, (d' : ℚ) * β i j ∈ (⊥ : Subring ℚ))
    (k : ∀ i j, ∃ m : ℤ, B i j = (N * (d * d') : ℕ) * m) (i j) : ∃ m : ℤ, (α * (B * β)) i j = N * m := by
  choose Z z using k
  obtain ⟨m, t⟩ := Subring.mem_bot.1 (sum_mem (t := univ) fun u _ => mul_mem (h i u) (sum_mem (t := univ) fun v _ =>
    mul_mem (intCast_mem _ (Z u v)) (h' v j)))
  refine ⟨m, ?_⟩
  simp only [t, mul_apply, Finset.mul_sum, z]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by push_cast; ring

section
variable {J : Type} [Fintype J] [DecidableEq J] {A : J → Type} {X T : ∀ j, Set (A j)}
theorem v777704 {P : (∀ j, A j) → Prop} {x₀ x : ∀ j, A j} (h : P x₀) (k : ∀ y j, P y → P (update y j (x j))) : P x := by
  rw [← piecewise_univ x x₀]
  induction (univ : Finset J) using Finset.induction_on with
  | empty => rwa [piecewise_empty]
  | insert a s _ ih => rw [piecewise_insert]; exact k _ _ ih
theorem w215508 {x : ∀ j, A j} (h : ∀ j, x j ∈ X j) {j : J} {t : A j} (m : t ∈ X j) : ∀ i, update x j t i ∈ X i :=
  (forall_update_iff x fun i a => a ∈ X i).2 ⟨m, fun i _ => h i⟩
theorem w623496 (l : ∀ j, T j ⊆ X j) {ω : ∀ j, A j → ℝ} {f : (∀ j, A j) → ℝ} {q : ℝ → Prop}
    (h : ∀ j x c, (∀ i, x i ∈ X i) → q c → (∀ t ∈ T j, f (update x j t) ≤ c) → f x ≤ c * ω j (x j))
    (k : ∀ c j a, q c → q (c * ω j a)) {c : ℝ} (a : q c) (b : ∀ x, (∀ i, x i ∈ T i) → f x ≤ c) (x) (m : ∀ i, x i ∈ X i) :
    f x ≤ c * ∏ j, ω j (x j) := by
  suffices ∀ s : Finset J, ∀ x : ∀ j, A j, q (c * ∏ j ∈ s, ω j (x j)) ∧ ((∀ i, x i ∈ X i) → (∀ i ∉ s, x i ∈ T i) →
    f x ≤ c * ∏ j ∈ s, ω j (x j)) from (this univ x).2 m (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun x => by simpa using ⟨a, fun _ => b x⟩
  | insert j s n ih =>
    intro x
    rw [prod_insert n, mul_comm (ω j _), ← mul_assoc]
    refine ⟨k _ _ _ (ih x).1, fun m r => h j x _ m (ih x).1 fun t u => ((ih _).2 (w215508 m (l j u))
      ((forall_update_iff x fun i a => i ∉ s → a ∈ T i).2 ⟨fun _ => u, fun i e v => r i (by simp [e, v])⟩)).trans_eq ?_⟩
    exact congrArg _ (prod_congr rfl fun i v => by rw [update_of_ne (ne_of_mem_of_not_mem v n)])
theorem w746703 (l : ∀ j, T j ⊆ X j) {f : (∀ j, A j) → ℂ}
    (h : ∀ j x, (∀ i, x i ∈ X i) → (∀ t ∈ T j, f (update x j t) = 0) → f x = 0) (b : ∀ x, (∀ i, x i ∈ T i) → f x = 0) (x)
    (m : ∀ i, x i ∈ X i) : f x = 0 := by
  simpa using w623496 l (ω := fun _ _ => 0) (f := fun x => ‖f x‖) (q := (· = 0)) (fun j x c m e r => by
    simpa using h j x m (by simpa [e] using r)) (fun _ _ _ _ => mul_zero _) rfl (by simpa using b) x m
end
theorem w317477 {A : Type} (W : Submodule ℂ (A → ℂ)) (X : Set A) {d : ℕ} (hd : ∀ n (f : A → Fin n → ℂ), (∀ i, (f · i) ∈ W) →
    LinearIndependent ℂ (fun i (y : X) => f y i) → n ≤ d) : ∃ (T : Finset A) (h : A → A → ℂ), ↑T ⊆ X ∧ T.card ≤ d ∧
      (∀ t, h t ∈ W) ∧ ∀ f ∈ W, ∀ y ∈ X, f y = ∑ t ∈ T, f t * h t y := by
  classical
  obtain ⟨S, e⟩ : ∃ S : Set ℕ, S = {n | ∃ (T : Finset A) (h : A → A → ℂ), T.card = n ∧ ↑T ⊆ X ∧ (∀ t, h t ∈ W) ∧
    ∀ t ∈ T, ∀ s ∈ T, h t s = if t = s then 1 else 0} := ⟨_, rfl⟩
  have b : d ∈ upperBounds S := by
    rw [e]
    rintro _ ⟨T, h, rfl, a, b, c⟩
    refine hd _ (fun y i => h (T.equivFin.symm i) y) (fun _ => b _) (Fintype.linearIndependent_iff.2 fun g z i => ?_)
    simpa [c, Subtype.val_inj] using congrFun z ⟨_, a (T.equivFin.symm i).2⟩
  have m := Nat.sSup_mem (s := S) ⟨0, by rw [e]; exact ⟨∅, 0, rfl, by simp, fun _ => zero_mem _, by simp⟩⟩ ⟨d, b⟩
  obtain ⟨T, h, c, h1, h2, h3⟩ := e.subset m
  refine ⟨T, h, h1, c.trans_le (b m), h2, fun f w y u => by_contra fun n => ?_⟩
  obtain ⟨g, g1, g2, w731638⟩ : ∃ g ∈ W, g y = 1 ∧ ∀ s ∈ T, g s = 0 := ⟨(f y - ∑ t ∈ T, f t * h t y)⁻¹ • (f - ∑ t ∈ T, f t • h t),
    W.smul_mem _ (sub_mem w (sum_mem fun t _ => W.smul_mem _ (h2 t))), by simpa using inv_mul_cancel₀ (sub_ne_zero.2 n),
    fun s v => mul_eq_zero_of_right _ (by
      simp +contextual [sum_congr rfl fun t r => congrArg (f t * ·) (h3 t r s v), v])⟩
  have k : y ∉ T := fun v => one_ne_zero (g2.symm.trans (w731638 y v))
  refine (le_csSup ⟨d, b⟩ (e.superset ⟨insert y T, fun t => if t = y then g else h t - h t y • g, rfl, by
    simpa [Set.insert_subset_iff] using ⟨u, h1⟩, fun t => ?_, fun t a s r => ?_⟩)).not_gt (by rw [card_insert_of_notMem k]; omega)
  · beta_reduce
    split_ifs
    exacts [g1, sub_mem (h2 t) (W.smul_mem _ g1)]
  obtain rfl | a' := mem_insert.1 a <;> obtain rfl | r' := mem_insert.1 r
  · simp [g2]
  · simp [w731638 s r', (ne_of_mem_of_not_mem r' k).symm]
  · simp [g2, ne_of_mem_of_not_mem a' k]
  · simp [w731638 s r', h3 t a' s r', ne_of_mem_of_not_mem a' k]

section
variable {G H : Type} [Group G] [Group H] (S : Subgroup (G × H)) (K : Subgroup G) (Γ : Subgroup H)
def v024928 : Subgroup G := (S ⊓ K.prod Γ).map (MonoidHom.fst G H)
variable {S K Γ} {L : Subgroup H}
theorem w081282 {a : G} : a ∈ v024928 S K Γ ↔ a ∈ K ∧ ∃ b ∈ Γ, (a, b) ∈ S :=
  ⟨by rintro ⟨p, ⟨a, b, c⟩, rfl⟩; exact ⟨b, p.2, c, a⟩, fun ⟨k, b, c, s⟩ => ⟨(a, b), ⟨s, k, c⟩, rfl⟩⟩
theorem v498322 (h : ∀ a ∈ K, ∃ b ∈ L, (a, b) ∈ S) (n : Γ.relIndex L ≠ 0) :
    (v024928 S K Γ).relIndex K ≠ 0 ∧ (v024928 S K Γ).relIndex K ≤ Γ.relIndex L := by
  choose b w747348 w583709 using fun a : K => h a a.2
  have : Finite (L ⧸ Γ.subgroupOf L) := Nat.finite_of_card_ne_zero n
  have i : Injective fun q : K ⧸ (v024928 S K Γ).subgroupOf K => (QuotientGroup.mk ⟨b q.out, w747348 _⟩ : L ⧸ Γ.subgroupOf L) :=
    fun q r e => by
      rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' r]
      exact QuotientGroup.eq.2 (w081282.2 ⟨(q.out⁻¹ * r.out).2, _, (QuotientGroup.eq.1 e :), mul_mem (inv_mem (w583709 _)) (w583709 _)⟩)
  have := Finite.of_injective _ i
  exact ⟨Nat.card_pos.ne', Nat.card_le_card_of_injective _ i⟩
end

section
variable {J : Type} [Fintype J] [DecidableEq J] {κ : J → Type} {a : J → ℕ} {v w : ∀ j, κ j → ℂ}
variable (a v) in
def w482155 (I : ∀ j, Fin (a j) → κ j) : ℂ := ∏ j, ∏ l, v j (I j l)
omit [DecidableEq J] in
theorem w464590 {c : J → ℂ} (h : ∀ j i, w j i = c j * v j i) (I) : w482155 a w I = (∏ j, c j ^ a j) * w482155 a v I := by
  simp [w482155, h, prod_mul_distrib]
omit [DecidableEq J] in
theorem w039350 (h : ∀ j, v j ≠ 0) : w482155 a v ≠ 0 := by
  choose i n using fun j => ne_iff.1 (h j)
  exact ne_iff.2 ⟨fun j _ => i j, prod_ne_zero_iff.2 fun j _ => prod_ne_zero_iff.2 fun _ _ => n j⟩
theorem w591593 [∀ j, Fintype (κ j)] (h : ∀ j, v j ≠ 0) : ∏ j, ‖v j‖ ^ a j ≤ ‖w482155 a v‖ := by
  choose i _ n using fun j => exists_max_image univ (fun t => ‖v j t‖) ⟨(ne_iff.1 (h j)).choose, mem_univ _⟩
  refine le_trans ?_ (norm_le_pi_norm _ fun j _ => i j)
  simp only [w482155, norm_prod, prod_const, card_univ, Fintype.card_fin, norm_pow]
  exact prod_le_prod₀ (fun _ _ => by positivity) fun j _ => pow_le_pow_left₀ (norm_nonneg _)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun t => n j t (mem_univ _)) _
theorem w523322 (p : ∀ j, 0 < a j) (h : ∀ j, v j ≠ 0) {s : ℂ} (s0 : s ≠ 0) (e : w482155 a w = s • w482155 a v) (j : J) :
    ∃ c : ℂ, c ≠ 0 ∧ w j = c • v j := by
  obtain ⟨I, n⟩ := ne_iff.1 (w039350 (a := a) h)
  obtain ⟨r, k⟩ : ∃ r : (∀ j, κ j → ℂ) → ℂ, ∀ v t, w482155 a v (update I j (update (I j) ⟨0, p j⟩ t)) = v j t * r v := by
    refine ⟨fun v => (∏ l ∈ univ.erase ⟨0, p j⟩, v j (I j l)) * ∏ i ∈ univ.erase j, ∏ l, v i (I i l), fun v t => ?_⟩
    rw [w482155, ← mul_prod_erase _ _ (mem_univ j), update_self, ← mul_prod_erase _ _ (mem_univ ⟨0, p j⟩), update_self, mul_assoc]
    exact congrArg _ (congrArg₂ _ (prod_congr rfl fun l m => by rw [update_of_ne (ne_of_mem_erase m)])
      (prod_congr rfl fun l m => by rw [update_of_ne (ne_of_mem_erase m)]))
  have w450000 := fun v => k v (I j ⟨0, p j⟩)
  simp only [update_eq_self] at w450000
  have w575353 := right_ne_zero_of_mul (((w450000 w).symm.trans (congrFun e I)).trans_ne (mul_ne_zero s0 n))
  refine ⟨s * r v / r w, div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul ((w450000 v).symm.trans_ne n))) w575353, funext fun t => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff w575353, ← k, e, Pi.smul_apply, k, smul_eq_mul]; ring
end

end w399838.w561525.w105255
