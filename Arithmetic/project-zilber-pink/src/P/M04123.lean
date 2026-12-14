import P.M16108
import P.M00471
import P.M65118
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.G
open Matrix Complex w810138 Filter Topology
open w810138.w468798 (w154094 w919917)
open w810138.w527224 (w488775 w385141 w889322 w416691 w411305 w678029 w869456 w387423 w419497 v481252 w046834 v968609)
open w810138.w527224.G hiding v482476 v537254
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section span
variable {K : Type} [Field K] [CharZero K] [Algebra ℚ K] {m n k : Type}
abbrev w292559 (K : Type) [Field K] (A : Matrix m n ℚ) : Matrix m n K := A.map (Rat.cast : ℚ → K)
omit [CharZero K] in
theorem v228444 (l : K →ₗ[ℚ] ℚ) (q : ℚ) (y : K) : l ((q : K) * y) = q * l y := by
  rw [← eq_ratCast (algebraMap ℚ K) q, ← Algebra.smul_def, map_smul, smul_eq_mul]
omit [CharZero K] in
theorem w978221 [Fintype n] (l : K →ₗ[ℚ] ℚ) (A : Matrix m n ℚ) (Y : Matrix n k K) : (w292559 K A * Y).map l = A * Y.map l := by
  ext i j; simp only [map_apply, Matrix.mul_apply, map_sum, v228444]
omit [CharZero K] in
theorem w944517 [Fintype n] (l : K →ₗ[ℚ] ℚ) (Y : Matrix m n K) (A : Matrix n k ℚ) : (Y * w292559 K A).map l = Y.map l * A := by
  ext i j; simp only [map_apply, Matrix.mul_apply, map_sum, mul_comm (Y _ _), v228444, mul_comm (A _ _)]
omit [CharZero K] in
theorem w862172 (l : K →ₗ[ℚ] ℚ) (Y Z : Matrix m n K) : (Y - Z).map l = Y.map l - Z.map l := by ext; simp
omit [CharZero K] in
theorem w414085 (l : K →ₗ[ℚ] ℚ) (Y Z : Matrix m n K) : (Y + Z).map l = Y.map l + Z.map l := by ext; simp
omit [CharZero K] in
theorem w190640 (l : K →ₗ[ℚ] ℚ) (c : K) (A : Matrix m n ℚ) : (c • w292559 K A).map l = l c • A := by
  ext i j; simp only [map_apply, Matrix.smul_apply, smul_eq_mul, mul_comm c, v228444, mul_comm (l c)]
omit [Algebra ℚ K] in
theorem w838420 [Fintype n] (A : Matrix m n ℚ) (B : Matrix n k ℚ) : w292559 K (A * B) = w292559 K A * w292559 K B :=
  Matrix.map_mul (f := Rat.castHom K)
omit [Algebra ℚ K] in
theorem w230349 (A B : Matrix m n ℚ) : w292559 K (A - B) = w292559 K A - w292559 K B := by ext; simp
omit [Algebra ℚ K] in
theorem w683034 (A B : Matrix m n ℚ) : w292559 K (A + B) = w292559 K A + w292559 K B := by ext; simp
omit [Algebra ℚ K] in
theorem w416185 (c : ℚ) (A : Matrix m n ℚ) : w292559 K (c • A) = (c : K) • w292559 K A := by ext; simp
omit [Algebra ℚ K] in
theorem w337954 {A B : Matrix m n ℚ} (h : w292559 K A = w292559 K B) : A = B := by
  ext i j; exact Rat.cast_injective (α := K) (congrFun (congrFun h i) j)
omit [CharZero K] [Algebra ℚ K] in
theorem w884746 : w292559 K (0 : Matrix m n ℚ) = 0 := by ext; simp
omit [CharZero K] [Algebra ℚ K] in
theorem w911321 [DecidableEq n] : w292559 K (1 : Matrix n n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
omit [CharZero K] [Algebra ℚ K] in
theorem w796599 (G : ℕ) : w292559 K (J (Fin G) ℚ) = J (Fin G) K := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite (Rat.cast : ℚ → K)]
omit [CharZero K] [Algebra ℚ K] in
theorem w476561 {G : ℕ} (γ : w467740 G) : w292559 K (w154094 ℚ γ) = w154094 K γ := by ext; simp [w154094]
omit [CharZero K] [Algebra ℚ K] in
theorem w756336 {U : Submodule ℚ (Matrix m n ℚ)} {A : Matrix m n ℚ} (h : A ∈ U) : w292559 K A ∈ w821985 K U :=
  Submodule.subset_span ⟨A, h, rfl⟩
omit [CharZero K] [Algebra ℚ K] in
theorem w983115 {W : Type} [AddCommGroup W] [Module K W] {U : Submodule ℚ (Matrix m n ℚ)} (f : Matrix m n K →ₗ[K] W)
    (V : Submodule K W) (h : ∀ A ∈ U, f (w292559 K A) ∈ V) : ∀ Y ∈ w821985 K U, f Y ∈ V := fun _ hy =>
  (Submodule.span_le (p := V.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
omit [CharZero K] in
theorem w713244 [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n K} :
    Y ∈ w821985 K U ↔ ∀ l : K →ₗ[ℚ] ℚ, Y.map l ∈ U := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      intro l
      have := w190640 l 1 A
      rw [one_smul] at this
      exact this ▸ U.smul_mem _ hA
    | zero => intro l; rw [Matrix.map_zero _ (map_zero l)]; exact zero_mem _
    | add x y _ _ hx hy => intro l; rw [w414085]; exact add_mem (hx l) (hy l)
    | smul a x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ a)
  · let b := Module.Basis.ofVectorSpace ℚ K
    have e : Y = ∑ i ∈ Finset.univ.biUnion fun p : m × n => (b.repr (Y p.1 p.2)).support,
        b i • w292559 K (Y.map (b.coord i)) := by
      ext a c
      conv_lhs => rw [← b.linearCombination_repr (Y a c), Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
          (fun p : m × n => (b.repr (Y p.1 p.2)).support) (Finset.mem_univ (a, c))) _ (by simp)]
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, eq_ratCast, mul_comm]; rfl
    rw [e]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (w756336 (h _))
theorem w426307 (K : Type) [Field K] [Algebra ℚ K] : ∃ l : K →ₗ[ℚ] ℚ, l 1 = 1 := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap ℚ K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ K).injective)
  exact ⟨l, by simpa using LinearMap.congr_fun hl 1⟩
omit [CharZero K] in
theorem w230034 [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {A : Matrix m n ℚ} (h : w292559 K A ∈ w821985 K U) :
    A ∈ U := by
  obtain ⟨l, hl⟩ := w426307 K
  have e := w190640 l 1 A
  rw [one_smul, hl, one_smul] at e
  exact e ▸ w713244.1 h l
omit [Algebra ℚ K] in
theorem w593714 [Fintype n] [DecidableEq n] {U V W : Submodule ℚ (Matrix n n ℚ)}
    (h : ∀ A ∈ U, ∀ B ∈ V, A * B - B * A ∈ W) : ∀ Y ∈ w821985 K U, ∀ Z ∈ w821985 K V, Y * Z - Z * Y ∈ w821985 K W := fun Y hY Z w512847 =>
  w983115 (LinearMap.mulRight K Z - LinearMap.mulLeft K Z) _ (fun A hA =>
    w983115 (LinearMap.mulLeft K (w292559 K A) - LinearMap.mulRight K (w292559 K A)) _ (fun B hB => by
      have := w756336 (K := K) (h A hA B hB)
      rwa [w230349, w838420, w838420] at this) Z w512847) Y hY
omit [CharZero K] in
theorem w508148 {G : ℕ} (l : K →ₗ[ℚ] ℚ) (γ : w467740 G) (Y : v460876 G K) : (w919917 K γ Y).map l = w919917 ℚ γ (Y.map l) := by
  rw [w919917, ← w476561 (K := K) γ, ← w476561 (K := K) γ⁻¹, w944517, w978221]; rfl
omit [Algebra ℚ K] in
theorem w807792 {G : ℕ} (γ : w467740 G) (A : v460876 G ℚ) : w292559 K (w919917 ℚ γ A) = w919917 K γ (w292559 K A) := by
  rw [w919917, w838420, w838420, w476561, w476561]; rfl
end span
theorem w085446 {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℝ} :
    v708981 Y ∈ w821985 ℂ U ↔ Y ∈ w821985 ℝ U := by
  simp only [w713244]
  exact ⟨fun h l => h (l ∘ₗ reLm.restrictScalars ℚ), fun h l => h (l ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)⟩

def w249103 {G : ℕ} (P : v460876 G ℚ → Prop) (h0 : P 0) (ha : ∀ a b, P a → P b → P (a + b)) (hs : ∀ (c : ℚ) a, P a → P (c • a))
    (hb : ∀ a b, P a → P b → P (a * b - b * a)) : Lie G where
  carrier := {a | P a}
  zero_mem' := h0
  add_mem' := ha _ _
  smul_mem' := hs
  lie_mem' := hb _ _
theorem w922871 {G : ℕ} {𝔩 : Lie G} {a b : v460876 G ℚ} (h : a ∈ 𝔩) (k : b ∈ 𝔩) : a * b - b * a ∈ 𝔩 := 𝔩.lie_mem h k
theorem w960584 {G : ℕ} {𝔩 : Lie G} {a : v460876 G ℚ} : a ∈ 𝔩.normalizer ↔ ∀ b ∈ 𝔩, a * b - b * a ∈ 𝔩 :=
  LieSubalgebra.mem_normalizer_iff _ _
def v512875 {G : ℕ} (A : v460876 G ℚ) (𝔪 : Lie G) : Lie G := w249103 (fun y => y ∈ 𝔪 ∧ A * y - y * A ∈ 𝔪) (by simp)
  (fun a b h k => ⟨add_mem h.1 k.1, by convert add_mem h.2 k.2 using 1; noncomm_ring⟩)
  (fun c a h => ⟨𝔪.smul_mem c h.1, by convert 𝔪.smul_mem c h.2 using 1; simp [smul_sub]⟩)
  fun a b h k => ⟨w922871 h.1 k.1, by convert add_mem (w922871 h.2 k.1) (w922871 h.1 k.2) using 1; noncomm_ring⟩
theorem w110118 {K : Type} [Field K] [Algebra ℚ K] {G : ℕ} {A : v460876 G ℚ} {𝔪 : Lie G} {Y : v460876 G K}
    (h : Y ∈ w821985 K 𝔪.toSubmodule) (k : w292559 K A * Y - Y * w292559 K A ∈ w821985 K 𝔪.toSubmodule) : Y ∈ w821985 K (v512875 A 𝔪).toSubmodule :=
  w713244.2 fun l => ⟨w713244.1 h l, by
    have := w713244.1 k l
    rwa [w862172, w978221, w944517] at this⟩
section
variable {R : Type} [CommRing R] {G : ℕ}
theorem w998033 (γ : w467740 G) (x y : v460876 G R) : w919917 R γ (x + y) = w919917 R γ x + w919917 R γ y := by
  simp only [w919917]; noncomm_ring
theorem w080670 (γ : w467740 G) (c : R) (x : v460876 G R) : w919917 R γ (c • x) = c • w919917 R γ x := by simp [w919917]
theorem w999405 (γ : w467740 G) : w919917 R γ (0 : v460876 G R) = 0 := by simp [w919917]
theorem w053835 (γ : w467740 G) (x y : v460876 G R) :
    w919917 R γ (x * y - y * x) = w919917 R γ x * w919917 R γ y - w919917 R γ y * w919917 R γ x := by rw [w560700, w501556, w501556]
theorem w852698 {x y : v460876 G R} (h : w238469 x) (k : w238469 y) : w238469 (x + y) := by
  simp only [w238469, transpose_add] at h k ⊢
  linear_combination (norm := noncomm_ring) h + k
theorem w826335 (c : R) {x : v460876 G R} (h : w238469 x) : w238469 (c • x) := by
  simp only [w238469, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add] at h ⊢
  rw [h, smul_zero]
theorem w770359 : w238469 (0 : v460876 G R) := by simp [w238469]
end
def w659328 {G : ℕ} {ι : Type} (σ : ι → w467740 G) (𝔩 : Lie G) : Lie G := w249103 (fun A => ∀ i, w919917 ℚ (σ i) A ∈ 𝔩)
  (fun i => by rw [w999405]; exact zero_mem _) (fun a b h k i => by rw [w998033]; exact add_mem (h i) (k i))
  (fun c a h i => by rw [w080670]; exact 𝔩.smul_mem c (h i)) fun a b h k i => by rw [w053835]; exact w922871 (h i) (k i)
theorem w237743 {G : ℕ} {α : w467740 G} {𝔩 w431854 : Lie G} (h : ∀ A, A ∈ 𝔩 ↔ w919917 ℚ α A ∈ w431854) : w810138.w773707 (v886128 α.1) 𝔩 w431854 := fun A => by
  rw [h A, show (v886128 α.1)⁻¹ = w154094 ℚ α⁻¹ from w155566 α]; rfl
theorem w648601 {G : ℕ} (α : w467740 G) (𝔩 : Lie G) : ∃ w431854, w810138.w773707 (v886128 α.1) 𝔩 w431854 :=
  ⟨w659328 (fun _ : Unit => α⁻¹) 𝔩, w237743 fun A => ⟨fun h _ => by rwa [w195912], fun h => by
    have := h (); rwa [w195912] at this⟩⟩
theorem w117261 {G : ℕ} {α : w467740 G} {𝔩 w431854 : Lie G} (h : w810138.w773707 (v886128 α.1) 𝔩 w431854) (Y : v460876 G ℂ) :
    Y ∈ w228282.v015092 𝔩 ↔ w919917 ℂ α Y ∈ w228282.v015092 w431854 :=
  (w713244 (U := 𝔩.toSubmodule)).trans (.trans (forall_congr' fun l => by rw [w508148]; exact w998303 h _)
    (w713244 (U := w431854.toSubmodule)).symm)

section par
variable (g r) (R : Type) [CommRing R]
def w396367 (i : Fin (g + r)) : R := Fin.addCases (motive := fun _ => R) (fun _ => 0) (fun _ => 1) i
def v385319 : v460876 (g + r) R := diagonal (Sum.elim (w396367 g r R) 0)
def pp : v460876 (g + r) R := diagonal (Sum.elim 0 (w396367 g r R))
theorem w567767 (i : Fin (g + r)) : w396367 g r R i * w396367 g r R i = w396367 g r R i := by
  induction i using Fin.addCases <;> simp [w396367]
theorem w369079 : v385319 g r R * v385319 g r R = v385319 g r R := by
  rw [v385319, diagonal_mul_diagonal]; congr 1; ext (i | i) <;> simp [w567767]
theorem w529629 : pp g r R * pp g r R = pp g r R := by
  rw [pp, diagonal_mul_diagonal]; congr 1; ext (i | i) <;> simp [w567767]
theorem w349640 : pp g r R * v385319 g r R = 0 := by
  rw [pp, v385319, diagonal_mul_diagonal, ← diagonal_zero]; congr 1; ext (i | i) <;> simp
theorem w252972 : v385319 g r R * pp g r R = 0 := by
  rw [pp, v385319, diagonal_mul_diagonal, ← diagonal_zero]; congr 1; ext (i | i) <;> simp
theorem w590894 : (v385319 g r R)ᵀ = v385319 g r R := diagonal_transpose _
theorem w043010 : (pp g r R)ᵀ = pp g r R := diagonal_transpose _
theorem w094199 : J (Fin (g + r)) R * v385319 g r R = pp g r R * J (Fin (g + r)) R := by
  ext (i | i) (j | j) <;> simp [v385319, pp, J, one_apply]
  split_ifs with h <;> simp [h]
theorem w387719 : J (Fin (g + r)) R * pp g r R = v385319 g r R * J (Fin (g + r)) R := by
  ext (i | i) (j | j) <;> simp [v385319, pp, J, one_apply]
  split_ifs with h <;> simp [h]
variable {g r R}
theorem w329511 {A : v460876 (g + r) R} {c : R} :
    (∀ j, A *ᵥ low R g j = c • low R g j) ↔ A * v385319 g r R = c • v385319 g r R := by
  refine ⟨fun h => ?_, fun h j => ?_⟩
  · ext a (b | b)
    · induction b using Fin.addCases with
      | left b => by_cases e : a = .inl (Fin.castAdd r b) <;> simp [v385319, w396367, diagonal_apply, e]
      | right b =>
        have := congrFun (h b) a
        by_cases e : a = .inl (Fin.natAdd g b) <;> simpa [v385319, w396367, low, diagonal_apply, e] using this
    · by_cases e : a = .inr b <;> simp [v385319, diagonal_apply, e]
  · ext a
    have := congrFun (congrFun h a) (.inl (Fin.natAdd g j))
    by_cases e : a = .inl (Fin.natAdd g j) <;> simpa [v385319, w396367, low, diagonal_apply, e] using this
def w642604 (c : R) (A : v460876 (g + r) R) : Prop := w238469 A ∧ A * v385319 g r R = c • v385319 g r R
theorem w642604.p {c : R} {A : v460876 (g + r) R} (h : w642604 c A) : pp g r R * A = -(c • pp g r R) := by
  have h1 := h.1
  have h2 := congrArg transpose h.2
  have h3 := w387719 g r R
  have h4 := J_squared (Fin (g + r)) R
  rw [transpose_mul, transpose_smul, w590894] at h2
  have h5 : J (Fin (g + r)) R * (c • pp g r R) = (c • v385319 g r R) * J (Fin (g + r)) R := by
    rw [mul_smul_comm, smul_mul_assoc, h3]
  unfold w238469 at h1
  generalize c • pp g r R = P at *
  generalize c • v385319 g r R = Q at *
  generalize J (Fin (g + r)) R = j at *
  linear_combination (norm := noncomm_ring) h4 * (pp g r R * A + P) - j * h3 * A - j * h5 - j * v385319 g r R * h1 + j * h2 * j
theorem w642604.v121055 {c d : R} {A B : v460876 (g + r) R} (h : w642604 c A) (k : w642604 d B) : w642604 (c - d) (A - B) :=
  ⟨w253527 h.1 k.1, by rw [sub_mul, h.2, k.2, sub_smul]⟩
theorem w642604.add {c d : R} {A B : v460876 (g + r) R} (h : w642604 c A) (k : w642604 d B) : w642604 (c + d) (A + B) :=
  ⟨w852698 h.1 k.1, by rw [add_mul, h.2, k.2, add_smul]⟩
theorem w642604.smul {c : R} {A : v460876 (g + r) R} (h : w642604 c A) (d : R) : w642604 (d * c) (d • A) :=
  ⟨w826335 d h.1, by rw [smul_mul_assoc, h.2, smul_smul]⟩
theorem w642604.w059037 {c d : R} {A B : v460876 (g + r) R} (h : w642604 c A) (k : w642604 d B) : w642604 0 (A * B - B * A) :=
  ⟨w133299 h.1 k.1, by
    rw [sub_mul, mul_assoc, mul_assoc, h.2, k.2, mul_smul_comm, mul_smul_comm, h.2, k.2, smul_comm, sub_self, zero_smul]⟩
theorem w463813 : w642604 (0 : R) (0 : v460876 (g + r) R) := ⟨w770359, by simp⟩
theorem w621178 {S : Type} [CommRing S] (f : R →+* S) : (v385319 g r R).map f = v385319 g r S := by
  rw [v385319, diagonal_map (map_zero f)]; congr 1
  ext (i | i)
  · induction i using Fin.addCases <;> simp [w396367]
  · simp
theorem w084451 {S : Type} [CommRing S] (f : R →+* S) : (pp g r R).map f = pp g r S := by
  rw [pp, diagonal_map (map_zero f)]; congr 1
  ext (i | i)
  · simp
  · induction i using Fin.addCases <;> simp [w396367]
theorem w257371 {γ : w467740 (g + r)} : w419489 γ ↔ γ.1 * v385319 g r ℤ = v385319 g r ℤ := by
  have := w329511 (A := γ.1) (c := 1)
  simp only [one_smul] at this
  exact this
theorem w862482 {γ : w467740 (g + r)} (h : w419489 γ) : w154094 R γ * v385319 g r R = v385319 g r R := by
  have := congrArg (fun M : v460876 (g + r) ℤ => M.map (Int.castRingHom R)) (w257371.1 h)
  simp only [Matrix.map_mul, w621178] at this
  exact this
theorem w698765 {γ δ : w467740 (g + r)} (h : w419489 γ) (k : w419489 δ) : w419489 (γ * δ) :=
  w257371.2 (by rw [Submonoid.coe_mul, mul_assoc, w257371.1 k, w257371.1 h])
theorem w208700 {γ : w467740 (g + r)} (h : w419489 γ) : w419489 γ⁻¹ :=
  w257371.2 (by linear_combination (norm := noncomm_ring) w596642 γ * v385319 g r ℤ - (γ⁻¹).1 * w257371.1 h)
theorem w893815 : w419489 (1 : w467740 (g + r)) := w257371.2 (one_mul _)
theorem w596382 {γ : w467740 (g + r)} (h : w419489 γ) : pp g r R * w154094 R γ = pp g r R := by
  have h1 := w435973 (R := R) γ
  have h2 := congrArg transpose (w862482 (R := R) h)
  have h3 := w387719 g r R
  have h4 := J_squared (Fin (g + r)) R
  rw [transpose_mul, w590894] at h2
  generalize J (Fin (g + r)) R = j at *
  generalize w154094 R γ = a at *
  linear_combination (norm := noncomm_ring) h4 * (pp g r R * a - pp g r R) - j * h3 * (a - 1) - j * v385319 g r R * h1
    + j * h2 * j * a
theorem w642604.w691908 {c : R} {A : v460876 (g + r) R} (h : w642604 c A) {γ : w467740 (g + r)} (k : w419489 γ) : w642604 c (w919917 R γ A) :=
  ⟨w929157 _ _ h.1, by rw [w919917, mul_assoc, w862482 (w208700 k), mul_assoc, h.2, mul_smul_comm, w862482 k]⟩
theorem w392626 (A B : v460876 (g + r) R) : w769232 (A - B) = w769232 A - w769232 B := rfl
theorem w558366 (A B : v460876 (g + r) R) : w769232 (A + B) = w769232 A + w769232 B := rfl
theorem w234853 (c : R) (A : v460876 (g + r) R) : w769232 (c • A) = c • w769232 A := rfl
theorem w594174 : w769232 (1 : v460876 (g + r) R) = 1 :=
  submatrix_one _ (Function.Injective.sumMap (Fin.castAdd_injective _ _) (Fin.castAdd_injective _ _))
theorem w350752 {A B X Y : v460876 (g + r) R} (h : A * v385319 g r R = v385319 g r R * X) (k : pp g r R * B = Y * pp g r R) :
    w769232 (A * B) = w769232 A * w769232 B := by
  ext a b
  have h1 : ∀ j, A (Sum.map (Fin.castAdd r) (Fin.castAdd r) a) (.inl (Fin.natAdd g j)) = 0 := fun j => by
    have := congrFun (congrFun h (Sum.map (Fin.castAdd r) (Fin.castAdd r) a)) (.inl (Fin.natAdd g j))
    rcases a with a | a <;> simpa [v385319, w396367] using this
  have h2 : ∀ j, B (.inr (Fin.natAdd g j)) (Sum.map (Fin.castAdd r) (Fin.castAdd r) b) = 0 := fun j => by
    have := congrFun (congrFun k (.inr (Fin.natAdd g j))) (Sum.map (Fin.castAdd r) (Fin.castAdd r) b)
    rcases b with b | b <;> simpa [pp, w396367] using this
  simp [w769232, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_add, h1, h2]
theorem w987482 {c d : R} {A B : v460876 (g + r) R} (h : w642604 c A) (k : w642604 d B) : w769232 (A * B) = w769232 A * w769232 B :=
  w350752 (X := c • 1) (Y := -(d • 1)) (by simp [h.2]) (by simp [k.p])
theorem w093053 {c : R} {A : v460876 (g + r) R} (h : w642604 c A) (k : w769232 A = 0) :
    A = A * pp g r R + v385319 g r R * A - v385319 g r R * A * pp g r R := by
  have e : (1 - pp g r R - v385319 g r R) * A * (1 - pp g r R - v385319 g r R) = 0 := by
    rw [pp, v385319, ← diagonal_one, diagonal_sub, diagonal_sub]
    ext (a | a) (b | b) <;> induction a using Fin.addCases <;> induction b using Fin.addCases <;> simp [w396367]
    exacts [congrFun (congrFun k (.inl _)) (.inl _), congrFun (congrFun k (.inl _)) (.inr _),
      congrFun (congrFun k (.inr _)) (.inl _), congrFun (congrFun k (.inr _)) (.inr _)]
  have a1 : v385319 g r R * (A * v385319 g r R) = A * v385319 g r R := by rw [h.2, mul_smul_comm, w369079]
  have a2 : pp g r R * (A * v385319 g r R) = 0 := by rw [h.2, mul_smul_comm, w349640, smul_zero]
  have a3 : pp g r R * A * pp g r R = pp g r R * A := by rw [h.p, neg_mul, smul_mul_assoc, w529629]
  linear_combination (norm := noncomm_ring) e - a1 - a2 - a3
theorem w165835 {c : R} {A : v460876 (g + r) R} (h : w642604 c A) {γ : w467740 (g + r)} (k : w419489 γ) {γ₀ : w467740 g} (e : γ₀.1 = w769232 γ.1) :
    w769232 (w919917 R γ A) = w919917 R γ₀ (w769232 A) := by
  have e1 : w154094 R γ₀ = w769232 (w154094 R γ) := by rw [w154094, e]; rfl
  have h1 : w769232 (w919917 R γ A * w154094 R γ) = w769232 (w919917 R γ A) * w154094 R γ₀ :=
    e1 ▸ w350752 (X := c • 1) (Y := 1) (by simp [(h.w691908 k).2]) (by simp [w596382 k])
  have h2 : w769232 (w154094 R γ * A) = w154094 R γ₀ * w769232 A :=
    e1 ▸ w350752 (X := 1) (Y := -(c • 1)) (by simp [w862482 k]) (by simp [h.p])
  have h3 : w919917 R γ A * w154094 R γ = w154094 R γ * A := by rw [w919917, mul_assoc, w428556, mul_one]
  rw [h3, h2] at h1
  generalize w769232 (w919917 R γ A) = X at *
  rw [w919917, h1, mul_assoc, w886952, mul_one]
end par
theorem w294847 {A : v460876 (g + r) ℚ} : w155687 A ↔ ∃ c, w642604 c A := by simp only [w155687, w642604, w329511, exists_and_left]

end w228282.w642562.G
