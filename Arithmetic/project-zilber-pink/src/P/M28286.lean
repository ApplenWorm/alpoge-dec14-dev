import Mathlib
set_option autoImplicit false
noncomputable section
namespace w581521.w209888.w559729
open Matrix Polynomial
variable {n : ℕ}
abbrev M (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
section
variable {R : Type} [CommRing R] {P g g' : M n R}
def v592540 (P g : M n R) : R := (P * g * P + (1 - P)).det
theorem w739174 (i : P * P = P) (h : P * g = P * g * P ∨ g' * P = P * g' * P) : v592540 P (g * g') = v592540 P g * v592540 P g' := by
  have i' : ∀ A, P * (P * A) = P * A := fun A => by rw [← mul_assoc, i]
  have e : P * (g * (g' * P)) = P * (g * (P * (g' * P))) := h.elim (fun h => by rw [← mul_assoc, h]; simp only [mul_assoc])
    fun h => by rw [← mul_assoc P g', ← h]
  rw [v592540, v592540, v592540, ← det_mul]
  congr 1
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, i, i', ← e]
  abel
theorem w198713 (i : P * P = P) : v592540 P 1 = 1 := by rw [v592540, mul_one, i, add_sub_cancel, det_one]
theorem w036397 {R' : Type} [CommRing R'] (φ : R →+* R') (P g : M n R) : φ (v592540 P g) = v592540 (φ.mapMatrix P) (φ.mapMatrix g) := by
  rw [v592540, RingHom.map_det, map_add, map_mul, map_mul, map_sub, map_one, v592540]
variable (R) in
def v777704 (p : Fin n → Prop) [DecidablePred p] : M n R := diagonal fun a => if p a then 1 else 0
variable {p : Fin n → Prop} [DecidablePred p]
theorem w415353 : v777704 R p * v777704 R p = v777704 R p := by
  rw [v777704, diagonal_mul_diagonal]; congr 1; funext a; split_ifs <;> simp
theorem w576049 {R' : Type} [CommRing R'] (φ : R →+* R') : φ.mapMatrix (v777704 R p) = v777704 R' p := by
  rw [v777704, RingHom.mapMatrix_apply, diagonal_map (map_zero φ)]; congr 1; funext a; split_ifs <;> simp
theorem w950257 (h : ∀ a b, p a → ¬p b → g a b = 0) : v777704 R p * g = v777704 R p * g * v777704 R p := Matrix.ext fun a b => by
  rw [v777704, mul_diagonal, diagonal_mul]
  by_cases s : p a <;> by_cases t : p b <;> simp [s, t, h]
theorem w604639 (h : ∀ a b, ¬p a → p b → g a b = 0) : g * v777704 R p = v777704 R p * g * v777704 R p := Matrix.ext fun a b => by
  rw [v777704, mul_diagonal, mul_diagonal, diagonal_mul]
  by_cases s : p a <;> by_cases t : p b <;> simp [s, t, h]
variable (ht : Fin n → ℤ) (I : Finset ℤ)
def w449706 (g : M n R) : R := ∏ c ∈ I, v592540 (v777704 R fun a => c ≤ ht a) g
variable {ht I}
theorem w209075 (h : (∀ a b, ht b < ht a → g a b = 0) ∨ ∀ a b, ht a < ht b → g' a b = 0) : w449706 ht I (g * g') = w449706 ht I g * w449706 ht I g' := by
  rw [w449706, w449706, w449706, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun c _ => w739174 w415353 (h.imp (fun h => w950257 fun a b s t => h a b (by omega))
    fun h => w604639 fun a b s t => h a b (by omega))
theorem w489330 : w449706 ht I (1 : M n R) = 1 := Finset.prod_eq_one fun _ _ => w198713 w415353
theorem w748092 {R' : Type} [CommRing R'] (φ : R →+* R') (g : M n R) : φ (w449706 ht I g) = w449706 ht I (φ.mapMatrix g) := by
  simp only [w449706, map_prod, w036397, w576049]
theorem w494723 {S : Subring R} (h : ∀ a b, g a b ∈ S) : w449706 ht I g ∈ S := by
  have := w748092 (ht := ht) (I := I) S.subtype (of fun a b => ⟨g a b, h a b⟩)
  exact (show _ = w449706 ht I g from this) ▸ Subtype.mem _
theorem w138027 {S : Subring R} (h : ∀ a b, g a b ∈ S) (h' : ∀ a b, g' a b ∈ S) (a b) : (g * g') a b ∈ S := by
  rw [Matrix.mul_apply]; exact sum_mem fun s _ => mul_mem (h _ _) (h' _ _)
theorem w107673 (W : M n R[X]) : (w449706 ht I (1 + (X : R[X]) • W)).coeff 0 = 1 ∧
    (w449706 ht I (1 + (X : R[X]) • W)).coeff 1 = ∑ c ∈ I, ∑ a, if c ≤ ht a then (W a a).coeff 0 else 0 := by
  induction I using Finset.cons_induction with
  | empty => simp [w449706, coeff_one]
  | cons c I h ih =>
    have e : ∀ P : M n R[X], P * P = P → ∃ q, v592540 P (1 + (X : R[X]) • W) = 1 + (P * W).trace * X + q * X * X := fun P i => ⟨_, by
      rw [v592540, mul_add, add_mul, mul_one, i, mul_smul_comm, smul_mul_assoc, add_right_comm, add_sub_cancel, det_one_add_smul,
        trace_mul_comm, ← mul_assoc, i, pow_two, ← mul_assoc]⟩
    obtain ⟨q, e⟩ := e (v777704 _ fun a => c ≤ ht a) w415353
    rw [w449706] at ih ⊢
    rw [Finset.prod_cons, Finset.sum_cons, mul_coeff_zero, mul_coeff_one, ih.1, ih.2, e]
    have : ((v777704 R[X] fun a => c ≤ ht a) * W).trace.coeff 0 = ∑ a, if c ≤ ht a then (W a a).coeff 0 else 0 := by
      rw [trace, finset_sum_coeff]
      exact Finset.sum_congr rfl fun a _ => by rw [diag_apply, v777704, diagonal_mul]; split_ifs <;> simp
    simp [coeff_one, coeff_mul_X, this, add_comm]
end
variable {K : Type} [NormedField K] {ι : Type}
variable (ι K) in
def w439279 : Subring (ι → K) where
  carrier := {f | ∃ C, ∀ i, ‖f i‖ ≤ C}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨C, a⟩ ⟨D, b⟩ => ⟨C + D, fun i => norm_add_le_of_le (a i) (b i)⟩
  neg_mem' := fun ⟨C, a⟩ => ⟨C, fun i => (norm_neg _).trans_le (a i)⟩
  mul_mem' := fun ⟨C, a⟩ ⟨D, b⟩ => ⟨C * D, fun i => norm_mul_le_of_le (a i) (b i)⟩
theorem w108655 (c : K) : (fun _ => c) ∈ w439279 K ι := ⟨‖c‖, fun _ => le_rfl⟩
theorem w052791 {κ : Type} {s : Set κ} (hs : s.Finite) {f : κ → ι → K} {p : ι → κ} (hp : ∀ i, p i ∈ s) (h : ∀ q ∈ s, f q ∈ w439279 K ι) :
    (fun i => f (p i) i) ∈ w439279 K ι := by
  haveI := hs.to_subtype
  choose C hC using fun q : s => h q.1 q.2
  obtain ⟨D, hD⟩ := Finite.exists_le C
  exact ⟨D, fun i => (hC ⟨_, hp i⟩ i).trans (hD _)⟩
theorem w603073 {κ : Type} (s : Finset κ) {f : κ → ι → K} (h : ∀ q ∈ s, f q ∈ w439279 K ι) : (fun i => ∑ q ∈ s, f q i) ∈ w439279 K ι := by
  convert sum_mem h using 1; funext i; simp
theorem w583675 {f g : ι → K} (a : f ∈ w439279 K ι) (b : g ∈ w439279 K ι) : (fun i => f i * g i) ∈ w439279 K ι := mul_mem a b
theorem w548009 [CharZero K] (p : (ι → K)[X]) (h : ∀ s : ℕ, p.eval (s : ι → K) ∈ w439279 K ι) : p.coeff 1 ∈ w439279 K ι := by
  classical
  convert w603073 (Finset.range (p.natDegree + 1)) fun s _ => w583675 (h s)
    (w108655 ((Lagrange.basis (Finset.range (p.natDegree + 1)) (Nat.cast : ℕ → K) s).coeff 1)) using 1
  funext i
  have := congrArg (·.coeff 1) (Lagrange.eq_interpolate (s := Finset.range (p.natDegree + 1)) (v := (Nat.cast : ℕ → K))
    (f := p.map (Pi.evalRingHom (fun _ => K) i)) Nat.cast_injective.injOn (by
      rw [Finset.card_range]; exact degree_map_le.trans_lt (degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _))))
  simp only [Lagrange.interpolate_apply, finset_sum_coeff, coeff_C_mul, coeff_map, eval_natCast_map] at this
  exact this
def w989057 (g : ι → M n K) : Prop := ∀ a b, (fun i => g i a b) ∈ w439279 K ι
variable {g g' : ι → M n K}
theorem w989057.mul (h : w989057 g) (h' : w989057 g') : w989057 fun i => g i * g' i := fun a b => by
  simp only [Matrix.mul_apply]; exact w603073 _ fun s _ => w583675 (h a s) (h' s b)
theorem w989057.const (A : M n K) : w989057 fun _ : ι => A := fun _ _ => w108655 _
theorem w989057.fin {s : Set (M n K)} (hs : s.Finite) (h : ∀ i, g i ∈ s) : w989057 g := fun a b =>
  w052791 hs (f := fun A _ => A a b) h fun _ _ => w108655 _
theorem w989057.v159054 (h : w989057 g) : w989057 fun i => (g i)ᵀ := fun a b => h b a
theorem w548654 : w989057 g ↔ ∃ C, ∀ i a b, ‖g i a b‖ ≤ C := by
  refine ⟨fun h => ?_, fun ⟨C, h⟩ a b => ⟨C, fun i => h i a b⟩⟩
  choose C hC using h
  obtain ⟨D, hD⟩ := Finite.exists_le fun p : Fin n × Fin n => C p.1 p.2
  exact ⟨D, fun i a b => (hC a b i).trans (hD (a, b))⟩
theorem v739766 [CharZero K] {ht : Fin n → ℤ} {I : Finset ℤ} {N : ℕ} (n0 : ∀ i, g i ^ N = 0)
    (h : ∀ s : ℕ, (fun i => w449706 ht I (IsNilpotent.exp ((s : K) • g i))) ∈ w439279 K ι) :
    (fun i => ∑ c ∈ I, ∑ a, if c ≤ ht a then g i a a else 0) ∈ w439279 K ι := by
  let W : M n (ι → K)[X] := of fun a b => ∑ k ∈ Finset.range (N + 1), C (fun i => ((((k + 1).factorial : ℕ) : ℚ)⁻¹ • g i ^ (k + 1)) a b) * X ^ k
  have := w548009 (w449706 ht I (1 + (X : (ι → K)[X]) • W)) fun s => by
    convert h s using 1
    funext i
    refine (w748092 ((Pi.evalRingHom (fun _ => K) i).comp (evalRingHom (s : ι → K))) _).trans (congrArg _ ?_)
    rw [IsNilpotent.exp_eq_sum (k := N + 1 + 1) (by rw [_root_.smul_pow, pow_succ (g i), pow_succ (g i), n0,
      zero_mul, zero_mul, smul_zero]), Finset.sum_range_succ', map_add, map_one, add_comm]
    congr 1
    · ext a b
      simp only [W, RingHom.mapMatrix_apply, map_apply, Matrix.smul_apply, of_apply, smul_eq_mul, map_mul, map_sum, map_pow, RingHom.comp_apply,
        coe_evalRingHom, eval_X, eval_C, Pi.evalRingHom_apply, Pi.natCast_apply, Matrix.sum_apply, Finset.mul_sum, _root_.smul_pow, Rat.smul_def]
      exact Finset.sum_congr rfl fun k _ => by ring
    · simp
  rw [(w107673 W).2] at this
  convert this using 1
  funext i
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · simp [W, Finset.sum_range_succ']
  · rfl
variable {Y : Type}
variable (ι K Y) in
def w036667 : Subring (ι → Y → K) where
  carrier := {f | ∃ W : Submodule K (Y → K), W.FG ∧ ∀ i, f i ∈ W}
  zero_mem' := ⟨⊥, Submodule.fg_bot, fun _ => zero_mem _⟩
  one_mem' := ⟨_, Submodule.fg_span_singleton 1, fun _ => Submodule.mem_span_singleton_self _⟩
  add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.sup c, fun i => Submodule.add_mem_sup (b i) (d i)⟩
  neg_mem' := fun ⟨W, a, b⟩ => ⟨W, a, fun i => neg_mem (b i)⟩
  mul_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.mul c, fun i => Submodule.mul_mem_mul (b i) (d i)⟩
theorem v202846 {φ : ι → Y → K} (h : φ ∈ w036667 K ι Y) (nz : ∀ y, ∃ i, φ i y ≠ 0) : ∃ (s : Set ι) (p : Y → ι), s.Finite ∧ (∀ y, p y ∈ s) ∧
    (∀ y, φ (p y) y ≠ 0) ∧ ∀ i, (fun y => φ i y / φ (p y) y) ∈ w439279 K Y := by
  obtain ⟨W, a, b⟩ := h
  obtain ⟨t, t1, t2⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range φ)).1
    (a.of_le (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact b i)))
  obtain ⟨s, s1, s2⟩ := t.finite_toSet.exists_subset_finite_image_eq (s := Set.univ) (f := φ) (by rwa [Set.image_univ]) |>.imp fun _ h => h.2
  have k : ∀ {P : (Y → K) → Prop}, (∀ j ∈ s, P (φ j)) → P 0 → (∀ f g, P f → P g → P (f + g)) → (∀ (c : K) f, P f → P (c • f)) → ∀ i, P (φ i) :=
    fun {P} p1 p2 w042049 w182631 i => Submodule.span_induction (p := fun f _ => P f) (by rw [← s2]; rintro _ ⟨j, q, rfl⟩; exact p1 j q) p2
      (fun f g _ _ => w042049 f g) (fun c f _ => w182631 c f) (t2 ▸ Submodule.subset_span ⟨i, rfl⟩ : φ i ∈ Submodule.span K (t : Set (Y → K)))
  have z : ∀ y, ∃ j ∈ s, φ j y ≠ 0 := fun y => by
    by_contra! f
    obtain ⟨i, e⟩ := nz y
    exact e (k (P := fun f => f y = 0) f rfl (fun _ _ a b => by simp [a, b]) (fun _ _ a => by simp [a]) i)
  choose p p1 p2 using fun y => Set.exists_max_image s (fun j => ‖φ j y‖) s1 ((z y).imp fun _ h => h.1)
  refine ⟨s, p, s1, p1, fun y e => ?_, k (P := fun f => (fun y => f y / φ (p y) y) ∈ w439279 K Y) (fun j q => ⟨1, fun y => ?_⟩)
    ⟨0, by simp⟩ (fun f g a b => ?_) fun c f a => ?_⟩
  · obtain ⟨j, q, r⟩ := z y
    exact r (by simpa [e] using p2 y j q)
  · rw [norm_div]; exact div_le_one_of_le₀ (p2 y j q) (norm_nonneg _)
  · convert add_mem a b using 1; funext y; exact add_div _ _ _
  · convert w583675 (w108655 c) a using 1; funext y; exact mul_div_assoc _ _ _
theorem w425550 {ht : Fin n → ℤ} {I : Finset ℤ} (k k' : ι → M n K) (g : Y → M n K) : (fun i y => w449706 ht I (k i * g y * k' i)) ∈ w036667 K ι Y := by
  have c : ∀ f : ι → K, (fun i _ => f i) ∈ w036667 K ι Y := fun f => ⟨_, Submodule.fg_span_singleton 1, fun i =>
    Submodule.mem_span_singleton.2 ⟨f i, funext fun _ => by simp⟩⟩
  have c' : ∀ f : Y → K, (fun _ => f) ∈ w036667 K ι Y := fun f => ⟨_, Submodule.fg_span_singleton f, fun _ => Submodule.mem_span_singleton_self _⟩
  obtain ⟨Z, w617143, w020316⟩ : ∃ Z : M n (ι → Y → K), (∀ a b, Z a b ∈ w036667 K ι Y) ∧ ∀ i y a b, Z a b i y = (k i * g y * k' i) a b :=
    ⟨of fun a b => ∑ t, (∑ s, (fun i _ => k i a s) * fun _ y => g y s t) * fun i _ => k' i t b, fun a b => by
      rw [of_apply]; exact sum_mem fun t _ => mul_mem (sum_mem fun s _ => mul_mem (c _) (c' _)) (c _), fun i y a b => by
      simp only [of_apply, Finset.sum_apply, Pi.mul_apply, Matrix.mul_apply]⟩
  rw [show (fun i y => w449706 ht I (k i * g y * k' i)) = w449706 ht I Z from funext fun i => funext fun y => ((w748092
    ((Pi.evalRingHom (fun _ => K) y).comp (Pi.evalRingHom (fun _ => Y → K) i)) Z).trans (congrArg _ (Matrix.ext (w020316 i y)))).symm]
  exact w494723 w617143
theorem w115587 {K : Type} [NontriviallyNormedField K] [ProperSpace K] (V : Submodule K (M n K)) {δ : M n K → K} (c : Continuous δ) {N : ℕ}
    (w314287 : N ≠ 0) (h : ∀ (t : K) x, δ (t • x) = t ^ N * δ x) (nz : ∀ x ∈ V, x ≠ 0 → δ x ≠ 0) {g : ι → M n K} (hg : ∀ i, g i ∈ V)
    (b : (fun i => δ (g i)) ∈ w439279 K ι) : w989057 g := by
  letI : NormedAddCommGroup (M n K) := Matrix.normedAddCommGroup
  letI : NormedSpace K (M n K) := Matrix.normedSpace
  haveI : ProperSpace (M n K) := FiniteDimensional.proper K _
  obtain ⟨μ, m0, hμ⟩ := ((isCompact_sphere (0 : M n K) 1).inter_left V.closed_of_finiteDimensional).exists_forall_le' c.norm.continuousOn
    (a := 0) fun x p => norm_pos_iff.2 (nz x p.1 fun e => by simpa [e] using p.2)
  obtain ⟨C, hC⟩ := b
  refine w548654.2 ⟨max 1 (C / μ), fun i a b => ?_⟩
  haveI : Nonempty (Fin n × Fin n) := ⟨(a, b)⟩
  obtain ⟨q, hq⟩ := Finite.exists_max fun q : Fin n × Fin n => ‖g i q.1 q.2‖
  refine (hq (a, b)).trans ((le_or_gt _ 1).elim le_max_of_le_left fun o => le_max_of_le_right ?_)
  have t0 : g i q.1 q.2 ≠ 0 := norm_pos_iff.1 (one_pos.trans o)
  have e : ‖g i‖ = ‖g i q.1 q.2‖ := le_antisymm ((Matrix.norm_le_iff (norm_nonneg _)).2 fun a b => hq (a, b))
    (Matrix.norm_entry_le_entrywise_sup_norm _)
  have := hμ ((g i q.1 q.2)⁻¹ • g i) ⟨V.smul_mem _ (hg i), by rw [mem_sphere_zero_iff_norm, norm_smul, e, ← norm_mul, inv_mul_cancel₀ t0, norm_one]⟩
  have f : ‖δ (g i)‖ ≤ C := hC i
  rw [← smul_inv_smul₀ t0 (g i), h, norm_mul, norm_pow] at f
  exact (le_div_iff₀ m0).2 ((mul_le_mul (le_self_pow₀ o.le w314287) this m0.le (by positivity)).trans f)

end w581521.w209888.w559729
