import P.M54230
import P.M32929
set_option autoImplicit false
noncomputable section
namespace w581521.w240050.w172291
open Matrix Filter Topology w581521.L Polynomial

theorem w951711 {F A ι : Type} [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A] (f : ι → A) (T : Set ι) {a : A}
    (h : a ∈ Algebra.adjoin F (f '' T)) : a ∈ Submodule.span F
      {b | ∃ w : List ι, (∀ x ∈ w, x ∈ T) ∧ w.length ≤ Module.finrank F A ∧ b = (w.map f).prod} := by
  let W := fun m => Submodule.span F {b | ∃ w : List ι, (∀ x ∈ w, x ∈ T) ∧ w.length ≤ m ∧ b = (w.map f).prod}
  have w097175 : ∀ m, W m ≤ W (m + 1) := fun m => Submodule.span_mono fun _ ⟨w, a, b, c⟩ => ⟨w, a, b.trans m.le_succ, c⟩
  have st : ∀ m, ∀ x ∈ T, ∀ b ∈ W m, f x * b ∈ W (m + 1) := fun m x hx =>
    (Submodule.span_le (p := (W (m + 1)).comap (LinearMap.mulLeft F (f x)))).2 fun _ ⟨w, a, b, c⟩ =>
      Submodule.subset_span ⟨x :: w, List.forall_mem_cons.2 ⟨hx, a⟩, Nat.succ_le_succ b, by rw [c]; simp⟩
  have o : ∀ m, 1 ∈ W m := fun m => Submodule.subset_span ⟨[], by simp, m.zero_le, rfl⟩
  have all : ∀ m, W (m + 1) ≤ W m → ∀ w : List ι, (∀ x ∈ w, x ∈ T) → (w.map f).prod ∈ W m := fun m s w => by
    induction w with
    | nil => exact fun _ => o m
    | cons x w ih => exact fun a => s (st m x (a x List.mem_cons_self) _ (ih fun y hy => a y (List.mem_cons_of_mem _ hy)))
  have P : ∀ m, W (m + 1) ≤ W m ∨ m < Module.finrank F (W (m + 1)) := fun m => by
    induction m with
    | zero => exact (em _).imp_right fun n => (Nat.zero_le _).trans_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (w097175 0) n))
    | succ m ih =>
      rcases ih with s | s
      · exact .inl (Submodule.span_le.2 fun _ ⟨w, a, _, c⟩ => c ▸ w097175 m (all m s w a))
      · exact (em _).imp_right fun n => (Nat.succ_le_of_lt s).trans_lt (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (w097175 _) n))
  have s := (P _).resolve_right (Submodule.finrank_le _).not_gt
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at h
  refine Submodule.span_le.2 (fun b hb => ?_) h
  induction hb using Submonoid.closure_induction_left with
  | one => exact o _
  | mul_left _ hx _ _ ih => obtain ⟨x, hx, rfl⟩ := hx; exact s (st _ x hx _ ih)

variable {D : w063846} {R S : Type} [CommRing R] [CommRing S]
theorem w600122 (f : R →+* S) (x : w295602 D.n R) : f.mapMatrix (ad D.L R x) = ad D.L S (f ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply]
theorem w101144 {n : ℕ} (f : R →+* S) (A : w427199 n R) (x : w295602 n R) : f.mapMatrix A *ᵥ (f ∘ x) = f ∘ (A *ᵥ x) :=
  funext fun i => (f.map_mulVec A x i).symm
theorem w818388 {n : ℕ} (f : R →+* S) (i : Fin n) : f ∘ (Pi.single i 1 : w295602 n R) = Pi.single i 1 :=
  funext fun k => by by_cases e : k = i <;> simp [e]
theorem top {n : ℕ} (W : Submodule S (w295602 n S)) (f : R →+* S) (h : ∀ x, f ∘ x ∈ W) (x : w295602 n S) : x ∈ W := by
  rw [pi_eq_sum_univ' x]
  exact sum_mem fun i _ => W.smul_mem _ (w818388 f i ▸ h _)
theorem w046210 [Algebra ℚ R] : Function.Injective (ad D.L R) := (injective_iff_map_eq_zero (w447472 D.L R)).2 fun x e => by
  have u : IsUnit (w825663 D.L R) := by
    rw [show w825663 D.L R = (algebraMap ℚ R).mapMatrix (w825663 D.L ℚ) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℚ R) _).symm]
    exact ((isUnit_iff_isUnit_det _).2 (w084195 D.mem).isUnit).map _
  obtain ⟨v, w573381⟩ := u.exists_left_inv
  rw [← one_mulVec x, ← w573381, ← mulVec_mulVec, show w825663 D.L R *ᵥ x = 0 from funext fun i => by
    rw [← single_one_dotProduct i (_ *ᵥ x), w891079, show ad D.L R x = 0 from e, mul_zero, trace_zero]; rfl, mulVec_zero]
variable (D R) in
abbrev v074069 : Subalgebra R (w427199 D.n R) := Algebra.adjoin R (Set.range (ad D.L R))
theorem w683787 (x : w295602 D.n R) : ad D.L R x ∈ v074069 D R := Algebra.subset_adjoin ⟨x, rfl⟩
abbrev w246276 (R : Type) [CommRing R] [Algebra ℚ R] {n : ℕ} : w427199 n ℚ →ₐ[ℚ] w427199 n R := (Algebra.ofId ℚ R).mapMatrix
theorem w355513 [Algebra ℚ R] (x : w295602 D.n ℚ) : w246276 R (ad D.L ℚ x) = ad D.L R (algebraMap ℚ R ∘ x) := w600122 (algebraMap ℚ R) x
theorem w965151 [Algebra ℚ R] {T : Set (w427199 D.n ℚ)} (B : Subalgebra R (w427199 D.n R)) (h : ∀ a ∈ T, w246276 R a ∈ B) {a}
    (ha : a ∈ Algebra.adjoin ℚ T) : w246276 R a ∈ B := Algebra.adjoin_le (S := (B.restrictScalars ℚ).comap (w246276 R)) h ha
structure w823596 (p : w427199 D.n R) : Prop where
  id : p * p = p
  l : ∀ x, p * ad D.L R x = ad D.L R (p *ᵥ x)
  r : ∀ x, ad D.L R x * p = ad D.L R (p *ᵥ x)
variable {p : w427199 D.n R}
theorem w823596.map (h : w823596 p) (f : R →+* S) : w823596 (f.mapMatrix p) := ⟨by rw [← map_mul, h.id],
  top (LinearMap.eqLocus (LinearMap.mulLeft S _ ∘ₗ w447472 D.L S) (w447472 D.L S ∘ₗ mulVecLin _)) f fun x => by
    show f.mapMatrix p * ad D.L S (f ∘ x) = ad D.L S (f.mapMatrix p *ᵥ (f ∘ x))
    rw [w101144, ← w600122, ← w600122, ← map_mul, h.l],
  top (LinearMap.eqLocus (LinearMap.mulRight S _ ∘ₗ w447472 D.L S) (w447472 D.L S ∘ₗ mulVecLin _)) f fun x => by
    show ad D.L S (f ∘ x) * f.mapMatrix p = ad D.L S (f.mapMatrix p *ᵥ (f ∘ x))
    rw [w101144, ← w600122, ← w600122, ← map_mul, h.r]⟩
theorem w823596.w067924 (h : w823596 p) {c} (hc : c ∈ v074069 D R) : p * c = c * p :=
  Algebra.commute_of_mem_adjoin_of_forall_mem_commute hc (by rintro _ ⟨x, rfl⟩; exact (h.l x).trans (h.r x).symm)
theorem w823596.mul (h : w823596 p) {c} (hc : c ∈ v074069 D R) (d) : p * (c * d) = p * c * (p * d) := by
  rw [← mul_assoc (p * c), mul_assoc p c p, ← h.w067924 hc, ← mul_assoc p p, h.id, mul_assoc]
theorem w823596.w059037 (h : w823596 p) (x y) : p *ᵥ ad D.L R x *ᵥ y = ad D.L R (p *ᵥ x) *ᵥ p *ᵥ y := by
  rw [mulVec_mulVec, mulVec_mulVec, h.r, mulVec_mulVec, h.id, h.l]
theorem w823596.v777704 (h : w823596 p) (W : Submodule R (w427199 D.n R)) (h1 : p ∈ W) (h2 : ∀ x, p * ad D.L R x ∈ W)
    (h3 : ∀ c ∈ v074069 D R, ∀ d ∈ v074069 D R, p * c ∈ W → p * d ∈ W → p * c * (p * d) ∈ W) {c} (hc : c ∈ v074069 D R) : p * c ∈ W := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨x, rfl⟩ := hx; exact h2 x
  | algebraMap q => rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]; exact W.smul_mem _ h1
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | mul x y a b hx hy => rw [h.mul a]; exact h3 x a y b hx hy

theorem v905798 [Algebra ℚ R] (h : w823596 p) (ψ : w427199 D.n R ≃ₗ[R] w427199 D.n R) (h1 : ψ p = p)
    (h2 : ∀ c ∈ v074069 D R, ∀ d ∈ v074069 D R, ψ (p * c * (p * d)) = ψ (p * c) * ψ (p * d))
    (h3 : ∀ x, ∃ x', ψ (ad D.L R (p *ᵥ x)) = ad D.L R (p *ᵥ x')) :
    ∃ u, N.v298013 D u ∧ u * p = p * u ∧ u * (1 - p) = 1 - p ∧ ∀ c ∈ v074069 D R, ψ (p * c) * u = u * (p * c) := by
  choose v w573381 using h3
  obtain ⟨m, hm⟩ : ∃ m : w427199 D.n R, ∀ i, m *ᵥ Pi.single i 1 = v (Pi.single i 1) :=
    ⟨(of fun i => v (Pi.single i 1))ᵀ, fun i => mulVec_single_one _ i⟩
  obtain ⟨w, w247127, w187560⟩ : ∃ w : w427199 D.n R, p * w = w ∧ ∀ x, ψ (ad D.L R (p *ᵥ x)) = ad D.L R (w *ᵥ x) :=
    ⟨p * m, by rw [← mul_assoc, h.id], fun x => by
      rw [pi_eq_sum_univ' x]
      simp only [mulVec_sum, mulVec_smul, w963047, w758509, map_sum, map_smul, w573381, ← mulVec_mulVec, hm]⟩
  have w850106 : w * p = w := mulVec_injective (funext fun x => w046210 (by
    rw [← mulVec_mulVec, ← w187560, ← w187560, mulVec_mulVec, h.id]))
  have w392929 : ∀ x, w * ad D.L R x = ad D.L R (w *ᵥ x) * w := fun x => mulVec_injective (funext fun y => w046210 (by
    rw [← mulVec_mulVec, ← mulVec_mulVec, w343292, ← w187560, ← w187560, ← w187560, h.w059037, w343292, map_sub, ← h.l, ← h.l,
      h2 _ (w683787 x) _ (w683787 y), h2 _ (w683787 y) _ (w683787 x)]))
  have u1 : (w + (1 - p)) * p = w := by rw [add_mul, sub_mul, w850106, one_mul, h.id, sub_self, add_zero]
  have w780697 : p * (w + (1 - p)) = w := by rw [mul_add, mul_sub, w247127, mul_one, h.id, sub_self, add_zero]
  have w991243 : (w + (1 - p)) * (1 - p) = 1 - p := by rw [mul_sub, u1, mul_one, add_sub_cancel_left]
  have w705478 : ∀ x, ad D.L R (w *ᵥ x) * (w + (1 - p)) = w * ad D.L R x := fun x => by
    rw [w392929, ← w247127, ← mulVec_mulVec, ← h.r, w247127, mul_assoc, w780697, mul_assoc, w247127]
  refine ⟨w + (1 - p), ⟨(isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 fun x => ?_), fun x => ?_⟩,
    u1.trans w780697.symm, w991243, fun c hc => ?_⟩
  · let W := LinearMap.range (w447472 D.L R ∘ₗ mulVecLin p)
    have a : W ≤ W.comap ψ.toLinearMap := by rintro _ ⟨x, rfl⟩; exact ⟨_, (w573381 x).symm⟩
    have b := OrzechProperty.injective_of_surjective_endomorphism (W.mapQ W _ a) fun z => by
      obtain ⟨z, rfl⟩ := W.mkQ_surjective z
      exact ⟨W.mkQ (ψ.symm z), congrArg W.mkQ (ψ.apply_symm_apply z)⟩
    obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero W).1 ((injective_iff_map_eq_zero _).1 b
      (W.mkQ (ψ.symm (ad D.L R (p *ᵥ x)))) ((Submodule.Quotient.mk_eq_zero W).2 ⟨x, (ψ.apply_symm_apply _).symm⟩))
    have c := w046210 ((w187560 z).symm.trans (ψ.eq_symm_apply.1 hz))
    exact ⟨p *ᵥ z + (1 - p) *ᵥ x, by
      rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, u1, w991243, c, sub_mulVec, one_mulVec, add_sub_cancel]⟩
  · rw [add_mulVec, w512220, add_mul (ad _ _ _), w705478, add_mul, sub_mulVec, one_mulVec, w550753, ← h.r, ← mul_one_sub, mul_assoc,
      one_sub_mul p (w + _), w780697, add_sub_cancel_left, mul_one_sub, one_sub_mul, h.l, h.r]
  · refine h.v777704 (LinearMap.eqLocus (LinearMap.mulRight R _ ∘ₗ ψ.toLinearMap) (LinearMap.mulLeft R _)) ?_ (fun x => ?_)
      (fun c a d b e f => ?_) hc
    · show ψ p * _ = _ * p
      rw [h1, u1, w780697]
    · show ψ _ * _ = _ * (p * _)
      rw [← mul_assoc, u1, h.l, w187560, w705478]
    · have e : ψ _ * _ = _ * _ := e
      have f : ψ _ * _ = _ * _ := f
      show ψ _ * _ = _ * _
      rw [h2 c a d b, mul_assoc, f, ← mul_assoc, e, mul_assoc]

theorem gen (el : w159209) [Algebra ℚ R] {U c S O} (t : D.v970510 U D.y₀) (s : D.v460018 U D.y₀ = D.X) (hc : c ∈ D.X) (hS : S ∈ 𝓝[D.X] c)
    (hO : O ∈ 𝓝 (1 : w427199 D.n ℝ)) (W : Submodule R (w295602 D.n R)) (b : ∀ x ∈ W, ∀ y ∈ W, ad D.L R x *ᵥ y ∈ W)
    (h : ∀ α, ∀ y ∈ S, ∀ x, w901829 D α y x → w343542 α ∈ O → algebraMap ℚ R ∘ x ∈ W) : ∀ x ∈ U, algebraMap ℚ R ∘ x ∈ W :=
  ((el D).2.2.2.2 U t s c hc).2 S hS ((W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ R).compLeft _))
    (fun x hx y hy => by
      have := b _ hx _ hy
      rwa [show ((Algebra.linearMap ℚ R).compLeft _) x = algebraMap ℚ R ∘ x from rfl, ← w600122,
        show ((Algebra.linearMap ℚ R).compLeft _) y = algebraMap ℚ R ∘ y from rfl, w101144] at this)
    fun y hy cm x hx => (((el D).1 y cm).2.1 x hx O hO).elim fun α a => h α y hy x a.1 a.2

end w581521.w240050.w172291
