import P.M67319
import P.M08509
import P.M92333
import P.M99357

set_option autoImplicit false
noncomputable section
namespace w581521.w569026.w002806
open Matrix Finset v747052 w581521.L w581521.Top.U
open W (w039537 w093127 w137743 v699051 Pair)
open w926680 (w770535)
open E.w344946 (v325187 w327887)
variable {R R' : Type} [Field R] [CharZero R] [Field R'] [CharZero R'] {b c d m : ℕ}
theorem w566004 {κ : Type} [Fintype κ] {W : Submodule R (κ → R)} {x : κ → R} (h : ∀ φ : R →ₗ[ℚ] ℚ, (fun i => (φ (x i) : R)) ∈ W) : x ∈ W := by
  classical
  let b := Module.Free.chooseBasis ℚ R
  rw [show x = ∑ j ∈ univ.biUnion fun i => (b.repr (x i)).support, b j • fun i => (b.coord j (x i) : R) from funext fun i => by
    rw [Finset.sum_apply, ← sum_subset (subset_biUnion_of_mem (fun i => (b.repr (x i)).support) (mem_univ i)) fun j _ n => by
      simp [Finsupp.notMem_support_iff.1 n]]
    exact (b.linearCombination_repr (x i)).symm.trans (sum_congr rfl fun j _ => by simp [Rat.smul_def, mul_comm])]
  exact sum_mem fun j _ => W.smul_mem _ (h _)
theorem w663472 (W : Submodule R (Matrix (Fin b) (Fin c) R)) {X : Matrix (Fin b) (Fin c) R} (h : ∀ φ : R →ₗ[ℚ] ℚ, w246276 R (X.map φ) ∈ W) : X ∈ W :=
  w566004 (W := W.comap (LinearEquiv.curry R R _ _).toLinearMap) (x := fun i : Fin b × Fin c => X i.1 i.2) h
theorem pm (φ : R →ₗ[ℚ] ℚ) (x : R) (a : ℚ) : φ (a * x) = a * φ x := by rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem w763502 (φ : R →ₗ[ℚ] ℚ) (X : Matrix (Fin b) (Fin c) R) (A : Matrix (Fin c) (Fin d) ℚ) : (X * w246276 R A).map φ = X.map φ * A :=
  Matrix.ext fun i k => by simp only [map_apply, mul_apply, w246276, map_sum, mul_comm (X i _), pm, mul_comm (φ _)]
theorem w272220 (φ : R →ₗ[ℚ] ℚ) (X : Matrix (Fin b) (Fin c) R) (A : Matrix (Fin d) (Fin b) ℚ) : (w246276 R A * X).map φ = A * X.map φ :=
  Matrix.ext fun i k => by simp only [map_apply, mul_apply, w246276, map_sum, pm]
theorem w677960 (φ : R →ₗ[ℚ] ℚ) (x : w295602 b R) (A : Matrix (Fin d) (Fin b) ℚ) : φ ∘ (w246276 R A *ᵥ x) = A *ᵥ (φ ∘ x) :=
  funext fun i => by simp only [Function.comp, mulVec, dotProduct, map_apply, w246276, map_sum, pm]
theorem w613096 (φ : R →ₗ[ℚ] ℚ) {X : w427199 m R} {A : w427199 m ℚ} (h : X * w246276 R A = w246276 R A * X) : X.map φ * A = A * X.map φ := by
  rw [← w763502, h, w272220]
variable (R) in
def w626589 : w427199 m ℚ →ₐ[ℚ] w427199 m R := (Algebra.ofId ℚ R).mapMatrix
theorem w138751 (A : w427199 m ℚ) : w246276 R A = w626589 R A := rfl
theorem w582862 (τ : R →+* R') (A : Matrix (Fin b) (Fin c) ℚ) : (w246276 R A).map τ = w246276 R' A := Matrix.ext fun _ _ => map_ratCast τ _
theorem w189860 {a x : w427199 m ℚ} (h : x ∈ Algebra.adjoin ℚ {a}) : w246276 R x ∈ Algebra.adjoin R {w246276 R a} :=
  Algebra.adjoin_le (S := ((Algebra.adjoin R {w246276 R a}).restrictScalars ℚ).comap (w626589 R)) (Set.singleton_subset_iff.2
    (Algebra.self_mem_adjoin_singleton R _)) h
theorem w025394 (φ : R →ₗ[ℚ] ℚ) {a : w427199 m ℚ} {x : w427199 m R} (h : x ∈ Algebra.adjoin R {w246276 R a}) : x.map φ ∈ Algebra.adjoin ℚ {a} := by
  obtain ⟨P, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ h
  rw [Polynomial.aeval_eq_sum_range, show ∀ x : w427199 m R, x.map φ = φ.mapMatrix x from fun _ => rfl, map_sum]
  refine sum_mem fun i _ => ?_
  rw [w138751, ← map_pow, show φ.mapMatrix (P.coeff i • w626589 R (a ^ i)) = φ (P.coeff i) • a ^ i from Matrix.ext fun _ _ =>
    (congrArg φ (mul_comm _ _)).trans ((pm φ _ _).trans (mul_comm _ _))]
  exact Subalgebra.smul_mem _ (pow_mem (Algebra.self_mem_adjoin_singleton ℚ a) _) _
theorem w301901 {S A : Type} [CommRing S] [Ring A] [Algebra S A] {a x : A} (h : x ∈ Algebra.adjoin S {a * a}) : x ∈ Algebra.adjoin S {a} :=
  Algebra.adjoin_le (Set.singleton_subset_iff.2 (mul_mem (Algebra.self_mem_adjoin_singleton S a) (Algebra.self_mem_adjoin_singleton S a))) h
theorem w158120 {S : Type} [CommRing S] {ψ a x : w427199 m S} (s : aᵀ * ψ = -(ψ * a)) (h : x ∈ Algebra.adjoin S {a * a}) : xᵀ * ψ = ψ * x := by
  induction h using Algebra.adjoin_induction with
  | mem x h => rw [h, transpose_mul, mul_assoc, s, mul_neg, ← mul_assoc, s, neg_mul, neg_neg, mul_assoc]
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | add x y _ _ u v => rw [transpose_add, add_mul, mul_add, u, v]
  | mul x y p q u v => rw [transpose_mul, mul_assoc, u, ← mul_assoc, v, mul_assoc, w542506 (w542506 rfl p).symm q]
variable (R) in
def w371417 (ρ : Fin b → w427199 m ℚ) : w295602 b R →ₗ[R] w427199 m R := Fintype.linearCombination R fun k => w246276 R (ρ k)
section
variable (ρ : Fin b → w427199 m ℚ)
theorem w298797 (u : w295602 b R) : w371417 R ρ u = ∑ k, u k • w246276 R (ρ k) := rfl
theorem w298162 (x : w295602 b ℚ) : w246276 R (∑ k, x k • ρ k) = w371417 R ρ (w972854 R x) := Matrix.ext fun i j => by simp [w298797, w246276, w972854, Matrix.sum_apply]
theorem w817179 (φ : R →ₗ[ℚ] ℚ) (u : w295602 b R) : (w371417 R ρ u).map φ = ∑ k, φ (u k) • ρ k := Matrix.ext fun i j => by
  simp [w298797, w246276, Matrix.sum_apply, mul_comm (u _), pm, mul_comm (φ _)]
theorem w683921 (τ : R →+* R') (u : w295602 b R) : (w371417 R ρ u).map τ = w371417 R' ρ (τ ∘ u) := Matrix.ext fun i j => by simp [w298797, w246276, Matrix.sum_apply]
theorem w478753 (k) : w371417 R ρ (Pi.single k 1) = w246276 R (ρ k) := by simp [w371417]
theorem w326904 (S : Matrix (Fin b) (Fin c) R) (x : w295602 c R) : w371417 R ρ (S *ᵥ x) = ∑ k, x k • w371417 R ρ (Sᵀ k) := by
  simp only [← map_smul, ← map_sum]; congr 1; ext; simp [mulVec, dotProduct, mul_comm]
variable {ρ} in
theorem v957874 {ρ' : Fin c → w427199 d ℚ} {W : Matrix (Fin m) (Fin d) R} {S : Matrix (Fin b) (Fin c) R}
    (h : ∀ k, W * w246276 R (ρ' k) = w371417 R ρ (Sᵀ k) * W) (x : w295602 c R) : W * w371417 R ρ' x = w371417 R ρ (S *ᵥ x) * W := by
  simp only [w326904, w298797 ρ', Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h]
variable (R) in
def v840495 : Subalgebra R (w427199 b R × w427199 m R) where
  carrier := {x | ∀ u, w371417 R ρ (x.1 *ᵥ u) = x.2 * w371417 R ρ u}
  mul_mem' {x y} p q u := by rw [Prod.fst_mul, Prod.snd_mul, ← mulVec_mulVec, p, q, mul_assoc]
  add_mem' {x y} p q u := by rw [Prod.fst_add, Prod.snd_add, add_mulVec, map_add, p, q, add_mul]
  algebraMap_mem' r u := by simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
variable {ρ} in
theorem w151392 (τ : R →+* R') {X Y} (h : (X, Y) ∈ v840495 R ρ) : (X.map τ, Y.map τ) ∈ v840495 R' ρ := fun u => by
  rw [w326904, w298797, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, ← w582862 τ, ← Matrix.map_mul, ← w478753, ← h, w683921, mulVec_single_one]; rfl
variable {ρ} in
theorem w774360 {B : Fin b → w427199 m ℚ} (h : ∑ k, ρ k * B k = 1) {x y : w427199 m R} (e : ∀ u, x * w371417 R ρ u = y * w371417 R ρ u) : x = y := by
  rw [← mul_one x, ← mul_one y, ← w568596, ← h]
  simp only [w442127, w675402, mul_sum, ← mul_assoc, ← w478753, e]
end
variable {D : w063846} {ρ : Fin D.n → w427199 m ℚ} {ψ a : w427199 m ℚ} {z : w427199 m ℝ} {t : Fin 2 → w427199 D.n ℚ} {e : Fin 2 → w427199 m ℚ} {y v : w295602 D.n ℝ}
theorem w831059 (φ : R →ₗ[ℚ] ℚ) {X : w427199 D.n R} (h : X ∈ v325187 D.L R) : X.map φ ∈ w137743 D := fun x => w613096 φ (w824640 (R := R) x ▸ w327887.1 h _)
theorem w568010 (h : w728383 D.L y v) (u) : u ⬝ᵥ D.w569409 y *ᵥ v = u ⬝ᵥ w825663 D.L ℝ *ᵥ v := by rw [v286093.w928618, h, mulVec_neg, dotProduct_neg, neg_neg]
theorem w576490 (h : y ∈ D.X) : v ∈ D.pp y ↔ w728383 D.L y v := ⟨fun k => w936305.2 (w769347 h k), fun k => ⟨-_, (mulVec_neg _ _).trans (neg_eq_iff_eq_neg.2 (w936305.1 k))⟩⟩
theorem w652130 {T : w427199 D.n ℝ} {r : w295602 D.n ℝ →ₗ[ℝ] w427199 m ℝ} (w059037 : ∀ x y, r (ad D.L ℝ x *ᵥ y) = r x * r y - r y * r x) {E ζ : w427199 m ℝ} (l : ℝ)
    (w221971 : E * E = E) (w879939 : ∀ x, T *ᵥ x = x → Commute (r x) E) (w187785 : ∀ x, Commute (r x) ζ) (w112077 : Commute E ζ) {𝔭 : Set (w295602 D.n ℝ)}
    (j : ((l • r y + ζ) * E) ^ 3 = -((l • r y + ζ) * E)) {y'} (m : y' ∈ Submodule.span ℝ (Set.image2 (ad D.L ℝ · *ᵥ ·) 𝔭 𝔭))
    (f : T *ᵥ y = y) (f' : T *ᵥ y' = y') (h : ∀ v ∈ 𝔭, T *ᵥ v = v ∧ ad D.L ℝ v *ᵥ (y - y') = 0) :
    ∃ q : ℚ, l ^ 2 * (r y' * r y * E).trace = q := by
  have k : ∀ X, (∀ v ∈ 𝔭, Commute (r v) X) → Commute (r y') X ∧ (r y' * X).trace = 0 := fun X c => by
    clear f' h
    induction m using Submodule.span_induction with
    | mem x m =>
      obtain ⟨v, p, w, q, rfl⟩ := m
      rw [w059037, sub_mul, trace_sub, mul_assoc, trace_mul_comm, mul_assoc, ← (c v p).eq, mul_assoc, sub_self]
      exact ⟨((c v p).mul_left (c w q)).sub_left ((c w q).mul_left (c v p)), rfl⟩
    | zero => simp
    | add x y _ _ u v => rw [map_add, add_mul, trace_add, u.2, v.2]; exact ⟨u.1.add_left v.1, add_zero _⟩
    | smul c x _ u => rw [map_smul, smul_mul_assoc, trace_smul, u.2]; exact ⟨u.1.smul_left c, smul_zero _⟩
  have c1 : ∀ v ∈ 𝔭, Commute (r v) ((l • r (y - y') + ζ) * E) := fun v p => (((show Commute (r v) (r (y - y')) from sub_eq_zero.1 (by
    rw [← w059037, (h v p).2, map_zero])).smul_right l).add_right (w187785 v)).mul_right (w879939 v (h v p).1)
  have c2 : Commute E ((l • r (y - y') + ζ) * E) :=
    (((w879939 _ (by rw [mulVec_sub, f, f'])).symm.smul_right l).add_right w112077).mul_right (.refl E)
  have e1 : (l • r y + ζ) * E - (l • r (y - y') + ζ) * E = l • (r y' * E) := by
    rw [← sub_mul, add_sub_add_right_eq_sub, ← smul_sub, ← map_sub, sub_sub_cancel, smul_mul_assoc]
  refine (w104207 (eq_add_of_sub_eq e1 ▸ (((k _ c1).1.mul_left c2).smul_left l).add_left (.refl _)) j fun i => by
    rw [e1, smul_mul_assoc, mul_assoc, trace_smul, (k _ fun v p => (w879939 v (h v p).1).mul_right ((c1 v p).pow_right i)).2, smul_zero]).imp
    fun q e => ?_
  rw [← e, e1, smul_mul_assoc, mul_assoc _ E, ← mul_assoc E, (((w879939 y f).symm.smul_right l).add_right w112077).eq, mul_assoc _ E, w221971, add_mul, mul_add,
    trace_smul, trace_add, (k _ fun v p => (w187785 v).mul_right (w879939 v (h v p).1)).2, add_zero, smul_mul_assoc, mul_smul_comm, trace_smul,
    smul_smul, pow_two, mul_assoc (r y'), smul_eq_mul]
variable (p : Pair D m ρ ψ a z t e)
include p
theorem w978064 (x y : w295602 D.n R) : w371417 R ρ (ad D.L R x *ᵥ y) = w371417 R ρ x * w371417 R ρ y - w371417 R ρ y * w371417 R ρ x := w357368 _ (fun i j => by
  simpa only [w138751, map_sub, map_mul, map_sum, Int.cast_smul_eq_zsmul, map_zsmul] using congrArg (w626589 R) (p.lie i j).1) x y
omit p in
theorem w966118 {x : w427199 m ℚ} (h : xᵀ * ψ + ψ * x = 0) : (w246276 R x)ᵀ * w246276 R ψ = -(w246276 R ψ * w246276 R x) := eq_neg_of_add_eq_zero_left (by
  have := congrArg (w626589 R) h
  rwa [map_add, map_mul, map_mul, map_zero] at this)
theorem w828682 (x : w295602 D.n R) : (w371417 R ρ x)ᵀ * w246276 R ψ = -(w246276 R ψ * w371417 R ρ x) := by
  simp only [w298797, transpose_sum, transpose_smul, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, ← sum_neg_distrib, ← smul_neg,
    fun k => w966118 (R := R) (p.lie k k).2.1]
theorem w183173 (x : w295602 D.n R) : Commute (w371417 R ρ x) (w246276 R a) := w298797 ρ x ▸ Commute.sum_left _ _ _ fun k _ => Commute.smul_left
  (Commute.map (p.lie k k).2.2.symm (w626589 R)) _
theorem hat : ∃ ω ∈ w137743 D, (w246276 R ω, w246276 R a * w246276 R a) ∈ v840495 R ρ ∧ ∀ X ∈ v325187 D.L R, ∃ Y ∈ Algebra.adjoin R {w246276 R a * w246276 R a}, (X, Y) ∈ v840495 R ρ := by
  obtain ⟨ω, c, h, k⟩ := p.cm.2.2.2.2.2.2
  have : (w246276 R ω, w246276 R a * w246276 R a) ∈ v840495 R ρ := fun u => by
    rw [w326904, w298797, mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_smul_comm, ← w675402, ← w675402, ← h, w298162]; rfl
  refine ⟨ω, c, this, fun X m => ?_⟩
  obtain ⟨P, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ (w663472 (Algebra.adjoin R {w246276 R ω}).toSubmodule fun φ => w189860 (k (w831059 φ m)))
  exact ⟨_, Polynomial.aeval_mem_adjoin_singleton _ _, w757506 this P⟩
theorem w905116 (i) (u : w295602 D.n R) : w246276 R (t i) *ᵥ u = u ↔ Commute (w371417 R ρ u) (w246276 R (e i)) :=
  have k := (p.inv i).2.2.2.2.2.2
  ⟨fun h => w566004 (W := LinearMap.eqLocus (LinearMap.mulRight R (w246276 R (e i)) ∘ₗ w371417 R ρ) (LinearMap.mulLeft R (w246276 R (e i)) ∘ₗ w371417 R ρ)) fun φ =>
    (w298162 (R := R) ρ (φ ∘ u) ▸ Commute.map ((k (φ ∘ u)).1 (by rw [← w677960, h])) (w626589 R) : Commute (w371417 R ρ _) _),
  fun h => w566004 (W := LinearMap.eqLocus (w246276 R (t i)).mulVecLin .id) fun φ => (w172034 _ _).trans (congrArg (w972854 R) ((k (φ ∘ u)).2
    (w817179 ρ φ u ▸ w613096 φ h)))⟩
theorem w277343 (hy : y ∈ D.X) (f : ∀ i, w039537 (t i) y = y) : ∃ q : ℚ, 0 < q ∧ ∀ i, ∀ v ∈ D.pp y, w039537 (t i) v = v →
    (v647467 ρ v ^ 2 * w093127 (e i)).trace = q * (v ⬝ᵥ w825663 D.L ℝ *ᵥ v) := by
  by_cases o : ∀ i, ∀ v ∈ D.pp y, w039537 (t i) v = v → v = 0
  · exact ⟨1, one_pos, fun i v a b => by simp [o i v a b, v647467]⟩
  push Not at o
  obtain ⟨i, v₀, a0, w277002, c0⟩ := o
  obtain ⟨q, q0, h⟩ := p.prop
  suffices ∃ q' : ℚ, q = q' by obtain ⟨q, rfl⟩ := this; exact ⟨q, Rat.cast_pos.1 q0, fun i => h i y hy (f i)⟩
  replace h : ∀ v ∈ D.pp y, w093127 (t i) *ᵥ v = v → (w371417 ℝ ρ v ^ 2 * w093127 (e i)).trace = q * (v ⬝ᵥ w825663 D.L ℝ *ᵥ v) := h i y hy (f i)
  let 𝔭 := D.pp y ⊓ LinearMap.eqLocus (w093127 (t i)).mulVecLin .id
  have hT : w954675 D.L (w093127 (t i)) := w381899 (p.inv i).1.2.2
  have hθ := w582246 (w915505 hy).1
  have w971534 : w093127 (t i) *ᵥ y = y := f i
  have s : ∀ c, w178655 D.L y *ᵥ c = c → w093127 (t i) *ᵥ c = c → ∀ v ∈ 𝔭, ad D.L ℝ v *ᵥ c ∈ 𝔭 := fun c a b v m =>
    ⟨(w576490 hy).2 ((hθ.w059037 _ _).trans (by rw [a, (w576490 hy).1 m.1, w846479, neg_mulVec])), (hT.w059037 _ _).trans (by rw [b, show _ *ᵥ v = v from m.2]; rfl)⟩
  have w879939 := fun x => (w905116 (R := ℝ) p i x).1
  have k : ∀ x ∈ Submodule.span ℝ (Set.image2 (ad D.L ℝ · *ᵥ ·) (𝔭 : Set _) 𝔭), w178655 D.L y *ᵥ x = x ∧ w093127 (t i) *ᵥ x = x ∧
      (w371417 ℝ ρ x * w371417 ℝ ρ y * w093127 (e i)).trace = q * (x ⬝ᵥ w825663 D.L ℝ *ᵥ y) := fun x m => by
    induction m using Submodule.span_induction with
    | mem x m =>
      obtain ⟨v, a, w, b, rfl⟩ := m
      refine ⟨(hθ.w059037 _ _).trans (by rw [(w576490 hy).1 a.1, (w576490 hy).1 b.1, w846479, neg_mulVec, mulVec_neg, neg_neg]),
        (hT.w059037 _ _).trans (by rw [show _ *ᵥ v = v from a.2, show _ *ᵥ w = w from b.2]), ?_⟩
      have c := s y w805931 w971534 v a
      have w419095 : ∀ X, (w371417 ℝ ρ v * X * w093127 (e i)).trace = (X * w371417 ℝ ρ v * w093127 (e i)).trace := fun X => by
        rw [mul_assoc, trace_mul_comm, mul_assoc, mul_assoc]; exact congrArg (fun Y => (X * Y).trace) (w879939 v a.2).symm
      have s2 : (w371417 ℝ ρ (ad D.L ℝ v *ᵥ y) * w371417 ℝ ρ w * w093127 (e i)).trace = (w371417 ℝ ρ w * w371417 ℝ ρ (ad D.L ℝ v *ᵥ y) * w093127 (e i)).trace := by
        rw [mul_assoc, trace_mul_comm, mul_assoc, mul_assoc]; exact congrArg (fun Y => (w371417 ℝ ρ w * Y).trace) (w879939 _ c.2).symm
      have h1 := h _ (add_mem b c).1 (add_mem b c).2
      have h2 := h _ b.1 b.2
      have h3 := h _ c.1 c.2
      have h4 := congrArg (fun Y => (w371417 ℝ ρ w * Y * w093127 (e i)).trace) (w978064 p v y)
      have := w419095 (w371417 ℝ ρ w * w371417 ℝ ρ y)
      simp only [map_add, pow_two, add_mul, mul_add, trace_add, mulVec_add, add_dotProduct, dotProduct_add, s2, w198395 _ w, mul_sub,
        sub_mul, trace_sub, ← mul_assoc] at h1 h2 h3 h4 this
      rw [w519622, w978064 p, sub_mul, sub_mul, trace_sub]
      linear_combination this - (h1 - h2 - h3) / 2 + h4
    | zero => simp
    | add x y _ _ u v => simp only [map_add, add_mul, mul_add, trace_add, mulVec_add, add_dotProduct, u, v, and_self]
    | smul c x _ u => simp only [map_smul, smul_mul_assoc, trace_smul, mulVec_smul, smul_dotProduct, u, mul_smul_comm, and_self]
  obtain ⟨y', m, o⟩ := proj (v286093.w716345 hy) (Submodule.span ℝ (Set.image2 (ad D.L ℝ · *ᵥ ·) (𝔭 : Set _) 𝔭)) y
  replace o : ∀ x ∈ _, (y - y') ⬝ᵥ w825663 D.L ℝ *ᵥ x = 0 := fun x m => neg_eq_zero.1 ((k x m).1 ▸ v286093.w928618 _ x ▸ o x m)
  obtain ⟨w456038, w475049, w303567⟩ := k y' m
  have c : ∀ v ∈ 𝔭, w093127 (t i) *ᵥ v = v ∧ ad D.L ℝ v *ᵥ (y - y') = 0 := fun v a => ⟨a.2, by_contra fun n => by
    have b := s (y - y') (by rw [mulVec_sub, w805931, w456038]) (by rw [mulVec_sub, w971534, w475049]) v a
    have := (v286093.w716345 hy).dotProduct_mulVec_pos n
    rw [star_trivial, w568010 ((w576490 hy).1 b.1), w519622, o _ (Submodule.subset_span ⟨_, a, _, b, rfl⟩), neg_zero] at this
    exact this.false⟩
  have w986238 := Commute.map (p.inv i).2.2.2.2.2.1.symm w735801
  have w221971 : w093127 (e i) * w093127 (e i) = w093127 (e i) := (map_mul w735801 _ _).symm.trans (congrArg w735801 (p.inv i).2.2.2.1)
  obtain ⟨w087246, e1⟩ := w652130 (w978064 p) 2 w221971 w879939 (fun x => w542506 (w183173 p x) p.cm.2.2.2.2.2.1) (w542506 w986238 p.cm.2.2.2.2.2.1) (by
    have : Commute (w269734 ρ z y) (w093127 (e i)) := (w544379 p w986238 (w879939 y w971534).symm).symm
    exact (this.mul_pow 3).trans (by
      rw [IsIdempotentElem.pow_succ_eq 2 w221971, pow_succ', mul_assoc, show w269734 ρ z y ^ 2 * _ = _ from (p.two i y hy (f i)).1, mul_neg]; rfl)) m w971534 w475049 c
  obtain ⟨w105579, e2⟩ := w652130 (r := w447472 D.L ℝ) w343292 1 (mul_one 1) (fun _ _ => .one_right _) (fun _ => .zero_right _) (.zero_right _)
    (by simpa [← w945512] using (w915505 hy).1) m w971534 w475049 c
  rw [one_pow, one_mul, mul_one, ← w945512, ← w945512, ← w891079] at e2
  refine ⟨w087246 / 4 / w105579, ?_⟩
  push_cast
  rw [← e1, w303567, e2, eq_div_iff fun n => c0 ?_]
  · ring
  have : y' = 0 := by_contra fun n' => by
    have := (v286093.w716345 hy).dotProduct_mulVec_pos n'
    rw [star_trivial, v286093.w928618, w456038, ← sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (o _ m)), w198395, e2, n, neg_zero] at this
    exact this.false
  have b := (c v₀ ⟨a0, w277002⟩).2
  rw [this, sub_zero] at b
  exact neg_eq_zero.1 ((w769347 hy a0).symm.trans (by rw [w605519 y v₀, b, neg_zero, mulVec_zero]))
variable (k : v010796 ρ ψ z y)
include k
theorem v480196 (a0 : a ≠ 0) {P : w427199 m ℝ} {c : ℝ} (h : w093127 a * w093127 a * P = c • P) (n : P ≠ 0) : c < 0 := by
  obtain ⟨v, w573381⟩ := not_forall.1 (mt ext_iff_mulVec.2 n)
  rw [zero_mulVec] at w573381
  have k : (w093127 ψ * w961203 ρ z y).PosDef := k
  have h1 := k.dotProduct_mulVec_pos (x := w093127 a *ᵥ P *ᵥ v) fun e => w573381 (mulVec_injective_of_isUnit
    ((w397363 p.cm.2.2.2.1 (Algebra.self_mem_adjoin_singleton _ _) a0).map w735801) (e.trans (mulVec_zero _).symm))
  rw [star_trivial, ← vecMul_transpose (w093127 a) (P *ᵥ v), ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec _ _ᵀ, ← mul_assoc, w161975 p, neg_mul,
    mul_assoc, (w175835 p (.refl _) (w220290 p y).symm).eq, neg_mulVec, ← mul_assoc, ← mulVec_mulVec _ _ (w093127 a), mulVec_mulVec _ (w093127 a),
    mulVec_mulVec v, h, smul_mulVec, mulVec_smul, dotProduct_neg, dotProduct_smul, neg_pos] at h1
  exact neg_of_mul_neg_left h1 (k.dotProduct_mulVec_pos w573381).le
theorem w181772 (s : ∀ c : w427199 m ℚ, c * a = a * c → (∀ i, c * ρ i = ρ i * c) → c ∈ Algebra.adjoin ℚ {a}) (w253539 : D.y₀ ≠ 0) :
    ∃ B : Fin D.n → w427199 m ℚ, ∑ k, ρ k * B k = 1 := by
  let Φ : (Fin D.n → w295602 m ℚ) →ₗ[ℚ] w295602 m ℚ := ∑ k, (ρ k).mulVecLin ∘ₗ .proj k
  have hΦ : ∀ v, Φ v = ∑ k, ρ k *ᵥ v k := fun v => LinearMap.sum_apply _ _ _
  have h1 : ∀ i v, ρ i *ᵥ v ∈ LinearMap.range Φ := fun i v => ⟨Pi.single i v, by simp [hΦ, Pi.single_apply, apply_ite (mulVec _)]⟩
  rcases w555515 p k s (LinearMap.range Φ) (by
    rintro _ ⟨v, rfl⟩
    rw [hΦ, mulVec_sum]
    exact sum_mem fun i _ => by rw [mulVec_mulVec, (p.lie i i).2.2, ← mulVec_mulVec]; exact h1 _ _) fun i v _ => h1 i v with h | h
  · have r : ∀ i, ρ i = 0 := fun i => ext_iff_mulVec.2 fun v => (h.le (h1 i v)).trans (zero_mulVec _).symm
    have f : ∀ u, w039537 (t 0) u = u := fun u => (w905116 p 0 u).2 (by simp [w298797, r, w757076])
    obtain ⟨q, q0, h⟩ := p.prop
    refine (w253539 (w128633 D.mem (ext_iff_mulVec.2 fun w => (zero_mulVec w).symm ▸ by_contra fun n => ?_))).elim
    have := h 0 _ w240050.w620167.w347119 (f _) _ ⟨w, rfl⟩ (f _)
    exact (mul_pos q0 ((v286093.w716345 w240050.w620167.w347119).dotProduct_mulVec_pos n)).ne' ((congrArg _ (w568010 (w383314 D.mem w) _)).trans
      (this.symm.trans (by simp [r, w093127])))
  choose v w573381 using fun j => h.ge (Submodule.mem_top (x := Pi.single j 1))
  exact ⟨fun k => of fun i j => v j k i, Matrix.ext fun i j => by
    simpa [hΦ, Matrix.sum_apply, one_apply, Pi.single_apply, mul_apply, mulVec, dotProduct] using congrFun (w573381 j) i⟩

end w581521.w569026.w002806
