import P.M50531

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.M
open Matrix Polynomial Finset
open IsNilpotent (exp exp_eq_sum exp_add_of_commute)
section
variable {A : Type} [Ring A] [Algebra ℚ A] {E F H Y Y₁ Y₂ g a b : A}
theorem w144029 (h : g * a = b * g) (ha : IsNilpotent a) (hb : IsNilpotent b) : g * exp a = exp b * g := by
  obtain ⟨k, e⟩ := ha
  obtain ⟨l, f⟩ := hb
  rw [exp_eq_sum (pow_eq_zero_of_le (Nat.le_add_right k l) e), exp_eq_sum (pow_eq_zero_of_le (Nat.le_add_left l k) f), mul_sum, sum_mul]
  exact sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_mul_assoc, (SemiconjBy.pow_right h i).eq]
theorem w796393 (hE : IsNilpotent E) (h1 : E * Y - Y * E = Y₁) (h2 : E * Y₁ - Y₁ * E = Y₂ + Y₂) (h3 : E * Y₂ = Y₂ * E) :
    exp E * Y = (Y + Y₁ + Y₂) * exp E := by
  obtain ⟨k, e⟩ := hE
  have l : LinearMap.mulLeft ℚ E ^ k = 0 := by ext; simp [e]
  have r : LinearMap.mulRight ℚ E ^ k = 0 := by ext; simp [e]
  have c := LinearMap.commute_mulLeft_right (R := ℚ) E E
  have n := c.isNilpotent_sub ⟨k, l⟩ ⟨k, r⟩
  have s := exp_add_of_commute ((c.symm).sub_right (Commute.refl _)) ⟨k, r⟩ n
  generalize hδ : LinearMap.mulLeft ℚ E - LinearMap.mulRight ℚ E = δ at n
  have d : ∀ Z, δ Z = E * Z - Z * E := fun Z => hδ ▸ rfl
  have x : exp δ Y = Y + Y₁ + Y₂ := (IsNilpotent.exp_smul_eq_sum (m := Y) (k := 3) (by
      change δ (δ (δ Y)) = 0
      rw [d Y, h1, d Y₁, h2, map_add, d, h3, sub_self, add_zero]) n).trans (by
    simp only [sum_range_succ, range_zero, sum_empty, pow_succ, pow_zero, one_mul, Module.End.smul_def, Module.End.mul_apply,
      Module.End.one_apply, d Y, h1, d Y₁, h2]
    norm_num [Nat.factorial]
    module)
  have := LinearMap.congr_fun s Y
  rw [add_sub_cancel, hδ, Module.End.mul_apply, x, exp_eq_sum l, exp_eq_sum r] at this
  simpa [exp_eq_sum e, sum_mul, mul_sum, LinearMap.sum_apply] using this
theorem w665538 (h : E * F - F * E = H) (c : Commute H E) (c' : Commute H F) (hE : IsNilpotent E) : IsNilpotent H := by
  have k : ∀ m : ℕ, E ^ (m + 1) * F - F * E ^ (m + 1) = ((m : ℚ) + 1) • (H * E ^ m) := fun m => by
    induction m with
    | zero => simpa using h
    | succ m ih =>
      have : E ^ (m + 2) * F - F * E ^ (m + 2) = E * (E ^ (m + 1) * F - F * E ^ (m + 1)) + (E * F - F * E) * E ^ (m + 1) := by
        rw [pow_succ' E (m + 1)]; noncomm_ring
      rw [this, ih, h, mul_smul_comm, ← mul_assoc, ← c.eq, mul_assoc, ← pow_succ', Nat.cast_succ, add_smul (_ + 1), one_smul]
  obtain ⟨m, e⟩ := hE
  suffices ∀ m j : ℕ, H ^ j * E ^ m = 0 → IsNilpotent H from this m 0 (by rw [e, mul_zero])
  intro m
  induction m with
  | zero => exact fun j e => ⟨j, by simpa using e⟩
  | succ m ih =>
    refine fun j e => ih (j + 1) ((smul_eq_zero_iff_right (show (m : ℚ) + 1 ≠ 0 by positivity)).1 ?_)
    rw [pow_succ, mul_assoc, ← mul_smul_comm, ← k, mul_sub, ← mul_assoc, e, ← mul_assoc, (c'.pow_left j).eq, mul_assoc F, e]
    simp
theorem v102653 (hE : IsNilpotent E) (hF : IsNilpotent F) (h : E * F - F * E = H) (c : Commute H E) (c' : Commute H F) :
    exp E * exp F = exp F * exp E * exp H := by
  have n := w665538 h c c' hE
  have a := w796393 hE h (Y₂ := 0) (by rw [c.eq, sub_self, add_zero]) (by simp)
  rw [add_zero] at a
  rw [w144029 a hF (c'.symm.isNilpotent_add hF n), exp_add_of_commute c'.symm hF n, mul_assoc, mul_assoc,
    ← exp_add_of_commute c n hE, add_comm, exp_add_of_commute c.symm hE n]
theorem w649723 (hE : IsNilpotent E) (hF : IsNilpotent F) (h : E * F - F * E = H) (e : H * E - E * H = E + E) (f : H * F - F * H = -(F + F)) :
    exp (-E) * exp F * exp (-E) * H = -H * (exp (-E) * exp F * exp (-E)) := by
  have a := w796393 hE.neg (Y := H) (Y₁ := E + E) (Y₂ := 0) (by linear_combination (norm := noncomm_ring) e) (by noncomm_ring) (by simp)
  have b := w796393 hF (Y := H + (E + E) + 0) (Y₁ := F + F - (H + H)) (Y₂ := -(F + F))
    (by linear_combination (norm := noncomm_ring) -f - h - h) (by linear_combination (norm := noncomm_ring) f + f) (by noncomm_ring)
  have c := w796393 hE.neg (Y := H + (E + E) + 0 + (F + F - (H + H)) + -(F + F)) (Y₁ := -(E + E)) (Y₂ := 0)
    (by linear_combination (norm := noncomm_ring) -e) (by noncomm_ring) (by simp)
  rw [mul_assoc, a, ← mul_assoc, mul_assoc (exp (-E)), b, ← mul_assoc, c]
  noncomm_ring
end

section
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {E F H : Module.End K V}
omit [CharZero K] in
theorem w493415 {A : Type} [Ring A] [Algebra K A] {g a b : A} (h : g * a = b * g) (p : K[X]) : g * aeval a p = aeval b p * g := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, mul_sum, sum_mul]
  exact sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_mul_assoc, (SemiconjBy.pow_right h i).eq]
omit [CharZero K] in
theorem w073250 {p q : K[X]} {c : K} (c0 : c ≠ 0) (e : p + q = C c) : IsCoprime p q :=
  ⟨C c⁻¹, C c⁻¹, by rw [← mul_add, e, ← map_mul, inv_mul_cancel₀ c0, map_one]⟩
variable (h : E * F - F * E = H) (e : H * E - E * H = E + E) (f : H * F - F * H = -(F + F))
include h e f
theorem low (k : ℕ) : ∀ v, E (F v) = 0 → (E ^ k) v = 0 → aeval H (∏ i ∈ range k, (X + C (i : K))) v = 0 := by
  have w621253 : ∀ w, F (E w) = E (F w) - H w := fun w => by rw [← h]; simp
  have he : ∀ w, H (E w) = E (H w) + (E w + E w) := fun w => sub_eq_iff_eq_add'.1 (LinearMap.congr_fun e w)
  have hf : ∀ w, F (H w) = H (F w) + (F w + F w) := fun w =>
    sub_eq_iff_eq_add'.1 (neg_injective ((neg_sub _ _).trans (LinearMap.congr_fun f w)))
  have hp : ∀ (k : ℕ) w, H ((E ^ k) w) = (E ^ k) (H w) + (2 * k : K) • (E ^ k) w := fun k w => by
    induction k with
    | zero => simp
    | succ k ih => simp only [pow_succ', Module.End.mul_apply, he, ih, map_add, map_smul]; push_cast; module
  have w548667 : ∀ v, E (F v) = 0 → ∀ k : ℕ, F ((E ^ (k + 1)) v) = -(k + 1 : K) • (E ^ k) (H v + (k : K) • v) := fun v z k => by
    induction k with
    | zero => simp [w621253, z]
    | succ k ih =>
      rw [pow_succ' E (k + 1), Module.End.mul_apply, w621253, ih, hp]
      simp only [pow_succ', Module.End.mul_apply, map_add, map_smul]; push_cast; module
  induction k with
  | zero => exact fun v _ z => by simpa using z
  | succ k ih =>
    intro v z p
    have := w548667 v z k
    rw [p, map_zero, eq_comm, smul_eq_zero_iff_right (neg_ne_zero.2 (Nat.cast_add_one_ne_zero k))] at this
    have := ih _ (by simpa [hf, z] using (he (F v)).symm) this
    rw [prod_range_succ, map_mul, Module.End.mul_apply]
    simpa [Nat.cast_smul_eq_nsmul] using this
theorem inj (hE : IsNilpotent E) (hF : IsNilpotent F) (v : V) (z : E (F v) = 0) : F v = 0 := by
  obtain ⟨k, a⟩ := hE
  obtain ⟨l, b⟩ := hF
  have p1 := LinearMap.congr_fun (w493415 (g := F) (a := H) (b := aeval H (X + C (2 : K))) (by
    rw [map_add, aeval_X, aeval_C, add_mul, ← Algebra.smul_def, two_smul]; linear_combination (norm := noncomm_ring) -f)
    (∏ i ∈ range k, (X + C (i : K)))) v
  rw [Module.End.mul_apply, low h e f k v z (by simp [a]), map_zero, ← aeval_comp, Polynomial.prod_comp] at p1
  have p2 := low (E := F) (F := E) (H := aeval H (-X : K[X])) (by simp [← h]) (by
    rw [map_neg, aeval_X]; linear_combination (norm := noncomm_ring) -f) (by
    rw [map_neg, aeval_X]; linear_combination (norm := noncomm_ring) -e) l (F v) (by simp [z]) (by simp [b])
  rw [← aeval_comp, Polynomial.prod_comp] at p2
  rw [Module.End.mul_apply, eq_comm, ← LinearMap.mem_ker] at p1
  refine Submodule.disjoint_def.1 (disjoint_ker_aeval_of_isCoprime H ?_) _ p1 (LinearMap.mem_ker.2 p2)
  exact IsCoprime.prod_left fun i _ => IsCoprime.prod_right fun j _ => w073250 (c := 2 + (i : K) + (j : K))
    (by exact_mod_cast (by omega : 2 + i + j ≠ 0)) (by simp only [add_comp, X_comp, C_comp, map_add]; ring)
theorem v930599 [FiniteDimensional K V] (hE : IsNilpotent E) (hF : IsNilpotent F) : ⨆ m : ℤ, H.eigenspace m = ⊤ := by
  have w595371 : ∀ k, LinearMap.ker (aeval H (∏ i ∈ range k, (X + C (i : K)))) ≤ ⨆ m : ℤ, H.eigenspace m := fun k => by
    induction k with
    | zero => exact fun v z => (show v = 0 by simpa using z) ▸ zero_mem _
    | succ k ih =>
      rw [prod_range_succ, ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime H (IsCoprime.prod_left fun i m => (IsCoprime.neg_right_iff _ _).1
        (w073250 (sub_ne_zero.2 (Nat.cast_injective.ne (mem_range.1 m).ne)) (by rw [map_sub]; ring)))]
      exact sup_le ih (le_iSup_of_le (-k) fun v z => Module.End.mem_eigenspace_iff.2 (by simpa [add_eq_zero_iff_eq_neg, Nat.cast_smul_eq_nsmul] using z))
  have st : ∀ v ∈ ⨆ m : ℤ, H.eigenspace m, E v ∈ ⨆ m : ℤ, H.eigenspace m :=
    iSup_le (a := (⨆ m : ℤ, H.eigenspace m).comap E) fun m v z => Submodule.mem_iSup_of_mem (m + 2) (Module.End.mem_eigenspace_iff.2 (by
      rw [show H (E v) = E (H v) + (E v + E v) from sub_eq_iff_eq_add'.1 (LinearMap.congr_fun e v), Module.End.mem_eigenspace_iff.1 z,
        map_smul]; push_cast; module))
  have w592866 := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero ((F * E).restrict (p := LinearMap.range F)
    (q := LinearMap.range F) fun x _ => ⟨E x, rfl⟩)).2 fun ⟨_, y, rfl⟩ z => Subtype.ext (inj h e f hE hF y (inj (E := F) (F := E) (H := -H)
      (by simp [← h]) (by linear_combination (norm := noncomm_ring) -f) (by linear_combination (norm := noncomm_ring) -e) hF hE _
        (congrArg Subtype.val z))))
  obtain ⟨N, a⟩ := hE
  have : ∀ (k : ℕ) v, ∃ y, v - (E ^ k) y ∈ ⨆ m : ℤ, H.eigenspace m := fun k => by
    induction k with
    | zero => exact fun v => ⟨v, by simp⟩
    | succ k ih =>
      intro v
      obtain ⟨x, hx⟩ := w592866 ⟨F v, v, rfl⟩
      obtain ⟨y, hy⟩ := ih x
      have := add_mem (w595371 N (low h e f N (v - E x) (by rw [map_sub, show F (E x) = F v from congrArg Subtype.val hx]; simp) (by simp [a])))
        (st _ hy)
      exact ⟨y, by simpa [pow_succ'] using this⟩
  exact eq_top_iff.2 fun v _ => (this N v).elim fun y m => by simpa [a] using m
end

theorem w725644 : w507658 := by
  intro K _ _ n E F H hE hF h x
  refine ⟨fun c c' => ⟨w665538 h c c' hE, v102653 hE hF h c c'⟩, fun e f => ?_⟩
  rw [two_smul] at e f
  have d : ⨆ m : ℤ, Module.End.eigenspace H.mulVecLin m = ⊤ := v930599 (E := toLinAlgEquiv' E) (F := toLinAlgEquiv' F)
    (H := toLinAlgEquiv' H) (by simp only [← map_mul, ← map_sub, h]) (by simp only [← map_mul, ← map_sub, e, map_add])
    (by simp only [← map_mul, ← map_sub, f, map_add, map_neg]) (hE.map _) (hF.map _)
  refine ⟨d, fun t m v t0 w573381 => ?_⟩
  have ext : ∀ {A B : w427199 n K}, (∀ (m : ℤ) v, H *ᵥ v = (m : K) • v → A *ᵥ v = B *ᵥ v) → A = B := fun {A B} a =>
    toLin'.injective (LinearMap.eqLocus_eq_top.1 (eq_top_iff.2 (d ▸ iSup_le fun m v z => a m v (Module.End.mem_eigenspace_iff.1 z))))
  obtain ⟨D, hD⟩ : ∃ D : w427199 n K, ∀ (m : ℤ) v, H *ᵥ v = (m : K) • v → D *ᵥ v = t ^ (m / 2) • v := by
    classical
    have fin := (Module.End.finite_hasEigenvalue H.mulVecLin).preimage (Int.cast_injective (α := K)).injOn
    refine ⟨toLin'.symm (aeval H.mulVecLin (Lagrange.interpolate fin.toFinset Int.cast fun m => t ^ (m / 2))), fun m v z => ?_⟩
    obtain rfl | v0 := eq_or_ne v 0
    · simp
    have ev : Module.End.HasEigenvector H.mulVecLin m v := ⟨Module.End.mem_eigenspace_iff.2 z, v0⟩
    rw [← toLin'_apply, LinearEquiv.apply_symm_apply, Module.End.aeval_apply_of_hasEigenvector ev, Lagrange.eval_interpolate_at_node _
      Int.cast_injective.injOn (fin.mem_toFinset.2 (Module.End.hasEigenvalue_of_hasEigenvector ev))]
  have sh : ∀ (A : w427199 n K) (s : ℤ), H * A = A * H + (2 * s : K) • A → D * A = t ^ s • A * D := fun A s a => ext fun m v z => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hD m v z, hD (m + s * 2) (A *ᵥ v) (by
      rw [mulVec_mulVec, a, add_mulVec, ← mulVec_mulVec, z, mulVec_smul, smul_mulVec]; push_cast; module),
      Int.add_mul_ediv_right _ _ two_ne_zero, zpow_add₀ t0, mulVec_smul, smul_mulVec, mul_smul]
  have a := w144029 (b := t • E) (by simpa using sh E 1 (by rw [sub_eq_iff_eq_add'.1 e]; push_cast; module)) hE (hE.smul t)
  have b := w144029 (g := D) (a := -F) (b := -t⁻¹ • F) (by
    simpa using sh F (-1) (by rw [sub_eq_iff_eq_add'.1 f]; push_cast; module)) hF.neg (hF.smul _)
  have w : x (t • E) * x (-t⁻¹ • F) * x (t • E) * D * (x (-E) * x F * x (-E)) = D := by
    have i := hE.exp_mul_exp_neg_self
    have j := hF.exp_neg_mul_exp_self
    rw [mul_assoc _ _ D, ← a, ← mul_assoc _ D, mul_assoc _ _ D, ← b, ← mul_assoc _ D, ← a]
    linear_combination (norm := noncomm_ring) D * exp E * exp (-F) * i * exp F * exp (-E) + D * exp E * j * exp (-E) + D * i
  have u := hD (-m) ((x (-E) * x F * x (-E)) *ᵥ v) (by
    rw [mulVec_mulVec, ← neg_neg H, neg_mul (-H), ← w649723 hE hF h e f, neg_mulVec, ← mulVec_mulVec, w573381, mulVec_smul, Int.cast_neg, neg_smul])
  refine smul_right_injective _ (zpow_ne_zero (-m / 2) t0) ?_
  beta_reduce
  rw [← mulVec_mulVec, ← mulVec_smul, ← u, mulVec_mulVec, mulVec_mulVec, w, hD m v w573381, smul_smul, ← zpow_add₀ t0]
  congr 2; omega

end w581521.w926680.M
