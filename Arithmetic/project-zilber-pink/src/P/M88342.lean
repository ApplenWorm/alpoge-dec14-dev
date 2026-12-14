import P.M31849
import P.M57893

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w977758
open Matrix Filter
open L (w954675 w395428 w101330 w447472)
open w209888 (v208099 w570455)
open w926680 (w871141)
section
variable {n : ℕ} {L : w148367 n} {K K' : Type} [Field K] [Field K'] {g : GL (Fin n) K}
def w011396 {ι : Type} (R : Type) [CommRing R] (a : ι → ℤ) : ι → R := fun i => a i
theorem den {ι : Type} [Fintype ι] (x : ι → ℚ) : ∃ d : ℕ, 0 < d ∧ ∃ a : ι → ℤ, ∀ i, (a i : ℚ) = d * x i := by
  refine ⟨∏ i, (x i).den, Finset.prod_pos fun i _ => (x i).pos, ?_⟩
  have : ∀ i, ∃ a : ℤ, (a : ℚ) = (∏ i, (x i).den : ℕ) * x i := fun i => by
    obtain ⟨k, e⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
    exact ⟨k * (x i).num, by rw [e]; push_cast; rw [← Rat.mul_den_eq_num]; ring⟩
  choose a h using this
  exact ⟨a, h⟩
theorem w837870 [CharZero K] {U : w508236 n} {P : Submodule K (w295602 n K)} (h : ∀ a, w684624 a ∈ U → w011396 K a ∈ P) :
    Submodule.span K ((fun x i => (x i : K)) '' (U : Set (w295602 n ℚ))) ≤ P := Submodule.span_le.2 (by
  rintro _ ⟨x, m, rfl⟩
  obtain ⟨d, d0, a, e⟩ := den x
  have e1 : w684624 a = (d : ℚ) • x := funext e
  have e2 : w011396 K a = (d : K) • fun i => (x i : K) := funext fun i => by
    have := congrArg (Rat.cast : ℚ → K) (e i)
    simpa [w011396] using this
  exact (P.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne' : (d : K) ≠ 0)).1 (e2 ▸ h a (e1 ▸ U.smul_mem _ m)))
theorem w593519 [CharZero K] {M : Type} [AddCommGroup M] [Module K M] (f f' : w295602 n K →ₗ[K] M) (h : ∀ a, f (w011396 K a) = f' (w011396 K a)) (x) :
    f x = f' x := w837870 (U := ⊤) (P := f.eqLocus f') (fun a _ => h a) (w395428.2 fun _ => trivial)
theorem w600122 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : w295602 n R) : ad L S (f ∘ x) = (ad L R x).map f := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]
theorem w379943 (R : Type) [CommRing R] (a : w295602 n ℤ) : ad L R (w011396 R a) = w622489 R (ad L ℤ a) := w600122 (Int.castRingHom R) a
theorem w865032 {a b c : Type} [Fintype b] (R : Type) [CommRing R] (A : Matrix a b ℤ) (B : Matrix b c ℤ) :
    w622489 R (A * B) = w622489 R A * w622489 R B := Matrix.map_mul (f := Int.castRingHom R)
theorem w384788 {a b : Type} (κ : K →+* K') (A : Matrix a b ℤ) : (w622489 K A).map κ = w622489 K' A := Matrix.ext fun _ _ => map_intCast κ _
theorem w085035 {a b : Type} [Fintype b] (κ : K →+* K') (A : Matrix a b K) (x : b → ℤ) : A.map κ *ᵥ w011396 K' x = κ ∘ (A *ᵥ w011396 K x) :=
  funext fun i => by simp [mulVec, dotProduct, map_sum, w011396]
theorem w644702 {a b : Type} [Fintype a] [Fintype b] (κ : K →+* K') {g' : Matrix a a K} {g : Matrix b b K} {A B : Matrix a b ℤ} {x}
    (e : (g' * w622489 K A) *ᵥ w011396 K x = (w622489 K B * g) *ᵥ w011396 K x) : g'.map κ *ᵥ w622489 K' A *ᵥ w011396 K' x = w622489 K' B *ᵥ g.map κ *ᵥ w011396 K' x := by
  rw [mulVec_mulVec, mulVec_mulVec, ← w384788 κ A, ← w384788 κ B, ← Matrix.map_mul, ← Matrix.map_mul, w085035, w085035, e]
theorem w033987 [CharZero K] {A : w427199 n K} (h : ∀ a, A * ad L K (w011396 K a) = ad L K (A *ᵥ w011396 K a) * A) : w954675 L A :=
  w593519 (LinearMap.mulLeft K A ∘ₗ w447472 L K) (LinearMap.mulRight K A ∘ₗ w447472 L K ∘ₗ A.mulVecLin) h
theorem w629629 [CharZero K] {A : w427199 n K} (h : ∀ a, A * w622489 K (ad L ℤ a) = w622489 K (ad L ℤ a) * A) : A ∈ w481399 L K :=
  w593519 (LinearMap.mulLeft K A ∘ₗ w447472 L K) (LinearMap.mulRight K A ∘ₗ w447472 L K) fun a => by
    have := h a
    rwa [← w379943] at this
theorem w399618 [CharZero K] {P : Submodule K (w427199 n K)} (h : ∀ z : w427199 n ℤ, (∀ a, z * ad L ℤ a = ad L ℤ a * z) → w622489 K z ∈ P) :
    ∀ z ∈ w481399 L K, z ∈ P := fun z m => by
  classical
  have k : ∀ φ : K →ₗ[ℚ] ℚ, (z.map fun t => (φ t : K)) ∈ P := fun φ => by
    obtain ⟨d, d0, w, e⟩ := den fun p : Fin n × Fin n => φ (z p.1 p.2)
    have s : ∀ (x : K) (m : ℤ), φ (m * x) = m * φ x := fun x m => by rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul]
    have := h (of fun i j => w (i, j)) fun a => Matrix.ext fun i j => by
      have := congrArg (fun t => (d : ℚ) * φ t) (congrFun₂ (m (w011396 K a)) i j)
      simp only [w379943, Matrix.mul_apply, map_sum, w622489, Matrix.map_apply, mul_comm (z i _), s, Finset.mul_sum] at this
      apply Int.cast_injective (α := ℚ)
      simp only [Matrix.mul_apply, of_apply, Int.cast_sum, Int.cast_mul, e]
      convert this using 2 <;> ring
    rw [show w622489 K (of fun i j => w (i, j)) = (d : K) • z.map fun t => (φ t : K) from Matrix.ext fun i j => by
      simpa [w622489] using congrArg (Rat.cast : ℚ → K) (e (i, j))] at this
    exact (P.smul_mem_iff (Nat.cast_ne_zero.2 d0.ne' : (d : K) ≠ 0)).1 this
  have b := Module.Basis.ofVectorSpace ℚ K
  have e : z = ∑ k ∈ Finset.univ.biUnion fun p : Fin n × Fin n => (b.repr (z p.1 p.2)).support,
      b k • z.map fun t => (b.coord k t : K) := Matrix.ext fun i j =>
    (b.linearCombination_repr (z i j)).symm.trans ((Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
      (fun p : Fin n × Fin n => (b.repr (z p.1 p.2)).support) (Finset.mem_univ (i, j))) _ fun _ _ => by simp).trans
        (by simp [Matrix.sum_apply, Rat.smul_def, mul_comm]))
  rw [e]
  exact sum_mem fun i _ => P.smul_mem _ (k _)
theorem w540420 [CharZero K] {A : w427199 n K} (h : ∀ z : w427199 n ℤ, (∀ a, z * ad L ℤ a = ad L ℤ a * z) → w622489 K z * A = A * w622489 K z) :
    ∀ z ∈ w481399 L K, z * A = A * z := w399618 (P := (LinearMap.mulRight K A).eqLocus (LinearMap.mulLeft K A)) h
theorem w163699 {S : Set (w427199 n K)} : g ∈ v888293 S ↔ ∀ z ∈ S, z * g.1 = g.1 * z :=
  ⟨fun h => h.1, fun h => ⟨h, fun z m => Commute.units_inv_right (h z m)⟩⟩
theorem w282474 {x : w295602 n K} : g ∈ v817048 x ↔ g.1 *ᵥ x = x :=
  ⟨fun h => h.1, fun h => ⟨h, show g⁻¹.1 *ᵥ x = x by conv_lhs => rw [← h, mulVec_mulVec, Units.inv_mul, one_mulVec]⟩⟩
theorem w306240 : g ∈ G L K ↔ w954675 L g.1 ∧ ∀ z ∈ w481399 L K, z * g.1 = g.1 * z :=
  ⟨fun h => ⟨h.1.1, h.2.1⟩, fun h => ⟨⟨h.1, h.1.v308409 g.mul_inv⟩, w163699.2 h.2⟩⟩
theorem w498036 [CharZero K] [CharZero K'] (κ : K →+* K') (h : g ∈ G L K) : GeneralLinearGroup.map κ g ∈ G L K' := by
  refine w306240.2 ⟨w033987 (A := g.1.map κ) fun a => ?_, w540420 (A := g.1.map κ) fun z m => ?_⟩
  · rw [w085035, w600122, w379943, ← w384788 κ, ← Matrix.map_mul, ← Matrix.map_mul, ← w379943, (w306240.1 h).1]
  · rw [← w384788 κ, ← Matrix.map_mul, ← Matrix.map_mul, (w306240.1 h).2 _ (w629629 fun a => by rw [← w865032, ← w865032, m])]
theorem w533319 {v : Val K} {A : w427199 n K} (h : w779333 v 1 A) : w779333 v 1 (A - 1) := by
  rw [sub_eq_add_neg]
  exact h.add fun i j => (v.ν.map_neg _).trans_le (w770000 i j)
end

section
variable {l : ℕ} [Fact l.Prime] {x y : ℚ_[l]} {u w : ℕ → ℤ} {a b c : Type}
theorem v253188 {N : ℕ} {z : ℤ} (h : (N : ℤ) ∣ z) : ‖(z : ℚ_[l])‖ ≤ ‖(N : ℚ_[l])‖ := by
  obtain ⟨k, rfl⟩ := h
  push_cast
  exact (norm_mul _ _).trans_le (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ k))
theorem w750059 {ε : ℝ} (h : 0 < ε) : ∃ N : ℕ, 0 < N ∧ ‖(N : ℚ_[l])‖ < ε := by
  obtain ⟨k, e⟩ := exists_pow_lt_of_lt_one h (Padic.norm_p_lt_one (p := l))
  exact ⟨l ^ k, pow_pos (Fact.out : l.Prime).pos k, by rwa [Nat.cast_pow, norm_pow]⟩
theorem w550453 {r : ℝ} {z : ℚ_[l]} (h : ‖x‖ ≤ r) (h' : ‖y‖ ≤ r) (e : z = x + y) : ‖z‖ ≤ r :=
  e ▸ (IsUltrametricDist.norm_add_le_max x y).trans (max_le h h')
def v644959 (x : ℚ_[l]) (u : ℕ → ℤ) : Prop := ∀ N : ℕ, 0 < N → ‖x - u N‖ ≤ ‖(N : ℚ_[l])‖
theorem v644959.v694194 (h : v644959 x u) (e : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ u N - w N) : v644959 x w := fun N p =>
  w550453 (h N p) (v253188 (e N p)) (by push_cast; ring)
theorem v644959.eq (h : v644959 x u) (h' : v644959 y w) (e : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ u N - w N) : x = y := by
  by_contra d
  obtain ⟨N, p, q⟩ := w750059 (l := l) (norm_pos_iff.2 (sub_ne_zero.2 d))
  exact q.not_ge (w550453 (h.v694194 e N p) ((norm_neg _).trans_le (h' N p)) (by ring))
theorem v644959.v122109 (h : v644959 x u) : ‖x‖ ≤ 1 :=
  w550453 ((h 1 one_pos).trans (by simp)) (IsUltrametricDist.norm_intCast_le_one _ (u 1)) (by ring)
theorem w353326 (z : ℤ) : v644959 (z : ℚ_[l]) fun _ => z := fun N _ => by simp
theorem v644959.mul (h : v644959 x u) (h' : v644959 y w) : v644959 (x * y) fun N => u N * w N := fun N p =>
  w550453 (x := x * (y - (w N : ℚ_[l]))) (y := (x - (u N : ℚ_[l])) * (w N : ℚ_[l]))
    ((norm_mul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _) h.v122109).trans (h' N p)))
    ((norm_mul _ _).trans_le ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans (h N p)))
    (by push_cast; ring)
theorem v644959.v078602 [Fintype a] {x : a → ℚ_[l]} {u : a → ℕ → ℤ} (h : ∀ i, v644959 (x i) (u i)) : v644959 (∑ i, x i) fun N => ∑ i, u i N := fun N p => by
  rw [Int.cast_sum, ← Finset.sum_sub_distrib]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => h i N p
theorem w249838 (h : ∀ N : ℕ, 0 < N → ∀ N' : ℕ, N' ∣ N → (N' : ℤ) ∣ u N' - u N) : ∃ x : ℚ_[l], v644959 x u := by
  have k : ∀ N : ℕ, 0 < N → ∀ k ≥ N, ‖(u k.factorial : ℚ_[l]) - u N‖ ≤ ‖(N : ℚ_[l])‖ := fun N p k q => by
    rw [norm_sub_rev, ← Int.cast_sub]
    exact v253188 (h _ k.factorial_pos N (Nat.dvd_factorial p q))
  obtain ⟨x, t⟩ := cauchySeq_tendsto_of_complete (u := fun k : ℕ => (u k.factorial : ℚ_[l])) (Metric.cauchySeq_iff.2 fun ε e => by
    obtain ⟨N, p, q⟩ := w750059 (l := l) e
    refine ⟨N, fun i hi j hj => lt_of_le_of_lt ?_ q⟩
    rw [dist_eq_norm]
    exact w550453 (k N p i hi) ((norm_neg _).trans_le (k N p j hj)) (by ring))
  exact ⟨x, fun N p => le_of_tendsto (t.sub_const _).norm (eventually_atTop.2 ⟨N, k N p⟩)⟩
def w294945 (x : a → ℚ_[l]) (u : ℕ → a → ℤ) : Prop := ∀ i, v644959 (x i) fun N => u N i
def w056814 (A : Matrix a b ℚ_[l]) (u : ℕ → Matrix a b ℤ) : Prop := ∀ i j, v644959 (A i j) fun N => u N i j
theorem w506142 (A : Matrix a b ℤ) : w056814 (w622489 ℚ_[l] A) fun _ => A := fun _ _ => w353326 _
variable {A A' : Matrix a b ℚ_[l]} {s s' : ℕ → Matrix a b ℤ}
theorem w056814.eq (h : w056814 A s) (h' : w056814 A' s') (e : ∀ N : ℕ, 0 < N → ∀ i j, (N : ℤ) ∣ (s N - s' N) i j) : A = A' :=
  Matrix.ext fun i j => (h i j).eq (h' i j) fun N p => e N p i j
theorem w056814.mul [Fintype b] {B : Matrix b c ℚ_[l]} {t} (h : w056814 A s) (h' : w056814 B t) : w056814 (A * B) fun N => s N * t N :=
  fun i j => v644959.v078602 fun k => (h i k).mul (h' k j)
theorem w056814.v821038 [Fintype b] (h : w056814 A s) (z : b → ℤ) : w294945 (A *ᵥ w011396 _ z) fun N => s N *ᵥ z :=
  fun i => v644959.v078602 fun k => (h i k).mul (w353326 (z k))
theorem w294945.ad {n : ℕ} (L : w148367 n) {x : w295602 n ℚ_[l]} {u} (h : w294945 x u) : w056814 (ad L _ x) fun N => ad L ℤ (u N) := fun i j => by
  simp only [w581521.ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_id]
  exact v644959.v078602 fun k => (h k).mul (w353326 _)
end

variable {D D' : w063846} {Γ : Type} [Group Γ] {ρ : Γ → ℕ → w427199 D.n ℤ} {ρ' : Γ → ℕ → w427199 D'.n ℤ} {l : ℕ} [Fact l.Prime]
  {ϱ : Γ →* w872068 D.n l} {w457498 : Γ →* w872068 D'.n l}
theorem ex (l : ℕ) [Fact l.Prime] (h : v208099 D ρ) : ∃ ϱ : Γ →* w872068 D.n l, w670450 ρ ϱ := by
  have : ∀ g i j, ∃ x : ℚ_[l], v644959 x fun N => ρ g N i j := fun g i j => w249838 fun N p N' q => ((h g).2 N p).2.1 N' q i j
  choose m₀ hm₀ using this
  obtain ⟨m, hm⟩ : ∃ m : Γ → w427199 D.n ℚ_[l], ∀ g, w056814 (m g) (ρ g) := ⟨m₀, hm₀⟩
  have o : w622489 ℚ_[l] (1 : w427199 D.n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  let f : Γ →* w427199 D.n ℚ_[l] := ⟨⟨m, ((hm 1).eq (w506142 1) fun N p => ((h 1).2 N p).1).trans o⟩,
    fun g g' => (hm _).eq ((hm g).mul (hm g')) fun N p => ((h g).2 N p).2.2.1 g'⟩
  have k : ∀ g, w779333 (w972854 l) 1 (m g) ∧ w779333 (w972854 l) |‖(3 : ℚ_[l])‖| (m g - 1) := fun g => ⟨fun i j => (hm g i j).v122109, fun i j => by
    rw [abs_norm, ← o]
    exact (w550453 (hm g i j 3 three_pos) (v253188 ((h g).1 i j)) (by
      simp only [w622489, Matrix.sub_apply, Matrix.map_apply, Int.cast_sub]; ring)).trans_eq (by simp)⟩
  refine ⟨f.toHomUnits, fun g => ⟨⟨w306240.2 ⟨w033987 (A := m g) fun a => ?_, w540420 (A := m g) fun z q => ?_⟩, k g, k g⁻¹⟩,
    fun N p i j => hm g i j N p⟩⟩
  · rw [w379943]
    exact ((hm g).mul (w506142 _)).eq ((((hm g).v821038 a).ad D.L).mul (hm g)) fun N p => ((h g).2 N p).2.2.2.1 a
  · exact (((hm g).mul (w506142 z)).eq ((w506142 z).mul (hm g)) fun N p => ((h g).2 N p).2.2.2.2 z fun a _ =>
      ⟨trivial, fun b _ => by rw [mulVec_mulVec, q, mulVec_mulVec]⟩).symm
variable (h : w670450 ρ ϱ) (v : v921748 l) (g : Γ) {U : w508236 D.n}
include h
theorem v104270 : w056814 (ϱ g).1 (ρ g) := fun i j N p => (h g).2 N p i j
theorem int : w779333 v.toVal 1 (w320304 v (ϱ g)).1 := fun i j => (v.nm _).trans_le (v104270 h g i j).v122109
theorem w595371 : w320304 v (ϱ g) ∈ w943703 D.L v.toVal 1 := by
  have k : ∀ g, w779333 v.toVal 1 (w320304 v (ϱ g)).1 ∧ w779333 v.toVal |1| ((w320304 v (ϱ g)).1 - 1) := fun g =>
    ⟨int h v g, by rw [abs_one]; exact w533319 (int h v g)⟩
  have := k g⁻¹
  rw [map_inv, map_inv] at this
  exact ⟨w498036 v.κ (h g).1.1, k g, this⟩
theorem v062926 (f : w570455 U (ρ g)) : ∀ a ∈ v015092 U, (w320304 v (ϱ g)).1 *ᵥ a = a :=
  w837870 (K := ℂ) (P := (w320304 v (ϱ g)).1.mulVecLin.eqLocus LinearMap.id) fun a m => (w085035 v.κ (ϱ g).1 a).trans (funext fun i =>
    (congrArg v.κ (((v104270 h g).v821038 a i).eq (w353326 (a i)) fun N p => f N p a m i)).trans (map_intCast _ _))
theorem w133764 (f : v743419 (ρ g) U U) : ∀ a ∈ v015092 U, (w320304 v (ϱ g)).1 *ᵥ a ∈ v015092 U :=
  w837870 (K := ℂ) (P := (v015092 U).comap (w320304 v (ϱ g)).1.mulVecLin) fun a m => by
    have k : (ϱ g).1 *ᵥ w011396 _ a ∈ Submodule.span ℚ_[l] ((fun x i => (x i : ℚ_[l])) '' (U : Set (w295602 D.n ℚ))) := by
      refine (Submodule.closed_of_finiteDimensional _).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
      obtain ⟨N, p, q⟩ := w750059 (l := l) e
      obtain ⟨b, w747348, w583709⟩ := f N p a m
      refine ⟨_, Submodule.subset_span ⟨w684624 b, w747348, rfl⟩, (dist_pi_lt_iff e).2 fun i => lt_of_le_of_lt ?_ q⟩
      rw [dist_eq_norm]
      exact w550453 ((v104270 h g).v821038 a i N p) (v253188 (w583709 i)) (by simp [w684624])
    show (ϱ g).1.map v.κ *ᵥ w011396 ℂ a ∈ v015092 U
    rw [w085035]
    exact w101330.2 fun φ => w395428.1 k (φ.comp v.κ.toRatAlgHom.toLinearMap)
theorem w265582 (h' : w670450 ρ' w457498) {β} (f : w234091.w693517 (ρ g) (ρ' g) U β β) :
    ∀ a ∈ v015092 U, (w320304 v (w457498 g)).1 *ᵥ w871141 β *ᵥ a = w871141 β *ᵥ (w320304 v (ϱ g)).1 *ᵥ a := by
  obtain ⟨d, A, B, d0, a1, w747348, f⟩ := f
  have k : ∀ A : Matrix _ _ ℤ, A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β → w622489 ℂ A = (d : ℂ) • w871141 β := fun A e =>
    Matrix.ext fun i j => by simpa [w622489, w871141] using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ e i j)
  refine w837870 (K := ℂ) (P := ((w320304 v (w457498 g)).1.mulVecLin ∘ₗ (w871141 β).mulVecLin).eqLocus
    ((w871141 β).mulVecLin ∘ₗ (w320304 v (ϱ g)).1.mulVecLin)) fun a m => ?_
  have e : ((w457498 g).1 * w622489 _ A) *ᵥ w011396 _ a = (w622489 _ B * (ϱ g).1) *ᵥ w011396 ℚ_[l] a := funext fun i =>
    (((v104270 h' g).mul (w506142 A)).v821038 a i).eq (((w506142 B).mul (v104270 h g)).v821038 a i) fun N p => by
      have := f N p a m i
      rwa [sub_mulVec] at this
  have e' := w644702 v.κ e
  rw [k A a1, k B w747348, smul_mulVec, smul_mulVec, mulVec_smul] at e'
  exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℂ) ≠ 0) e'
omit h
theorem v054060 : w719631 := fun _ _ _ _ l _ v r => (ex l r).imp fun _ h => ⟨h, fun g => ⟨w595371 h v g, fun _ =>
  ⟨fun f a m => w282474.2 (v062926 h v g f a m), w133764 h v g, fun _ _ _ _ h' f => w265582 h v g h' f⟩⟩⟩
end w581521.w608183.w977758
