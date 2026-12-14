import P.M81515
import P.M23520
import P.M72723
import P.M67993

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.w892023
open Matrix Complex w581521.L w581521.w418758 W
open w810138 (v460876 toR w040329)
open w245920 (w509195)
open Lie (w059037)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {n g : ℕ} {L : w148367 n} {ι κ K K' : Type} [Fintype ι] [DecidableEq ι] [Field K] [Field K']
theorem w437417 (f : K →+* K') {s : Set (Matrix ι ι K)} {B : Subalgebra K' (Matrix ι ι K')} (h : ∀ a ∈ s, a.map f ∈ B) {x}
    (m : x ∈ Algebra.adjoin K s) : x.map f ∈ B := by
  change f.mapMatrix x ∈ B
  induction m using Algebra.adjoin_induction with
  | mem x m => exact h x m
  | algebraMap r => exact Set.mem_of_eq_of_mem (Matrix.diagonal_map (map_zero f)) (B.algebraMap_mem (f r))
  | add x y _ _ p q => rw [map_add]; exact add_mem p q
  | mul x y _ _ p q => rw [map_mul]; exact mul_mem p q
omit [Fintype ι] [DecidableEq ι] in
theorem w504422 [CharZero K] [CharZero K'] (f : K →+* K') (ρ : w295602 n ℚ →ₗ[ℚ] Matrix ι ι ℚ) (x : w295602 n K) :
    (w541791 ρ K x).map f = w541791 ρ K' (f ∘ x) := by
  ext i j; simp [w541791, Fintype.linearCombination_apply, Matrix.sum_apply]
theorem w313207 (f : K →+* K') (c : K) (x : κ → K) : f ∘ (c • x) = f c • (f ∘ x) := funext fun _ => map_mul f _ _
def v024928 (f : K →+* K') (W : Submodule K' (κ → K')) : Submodule K (κ → K) where
  carrier := {x | f ∘ x ∈ W}
  add_mem' {a b} p q := show f ∘ (a + b) ∈ W from (funext fun _ => map_add f _ _ : f ∘ (a + b) = f ∘ a + f ∘ b) ▸ add_mem p q
  zero_mem' := Set.mem_of_eq_of_mem (x := f ∘ (0 : κ → K)) (funext fun _ => map_zero f) W.zero_mem
  smul_mem' c x p := show f ∘ (c • x) ∈ W from w313207 f c x ▸ W.smul_mem _ p
theorem w951401 {f : K →+* K'} {W : Submodule K' (κ → K')} {x z} (e : f ∘ x = z) (m : z ∈ W) : x ∈ v024928 f W := show f ∘ x ∈ W from e ▸ m
theorem w993863 [CharZero K] (f : K →+* ℂ) (x : w295602 n ℚ) : (f ∘ fun i => (x i : K)) = v337716 (w729349 x) :=
  funext fun _ => (map_ratCast f _).trans (ofReal_ratCast _).symm
theorem w382815 {U : w508236 n} {x} (m : x ∈ U) : v337716 (w729349 x) ∈ v015092 U := Submodule.subset_span ⟨x, m, rfl⟩
theorem w819045 {U V : w508236 n} (h : U ≤ V) : v015092 U ≤ v015092 V := w121806 fun _ m => w382815 (h m)
theorem w492529 {M : Type} [AddCommGroup M] [Module ℂ M] {U V : w508236 n} (B : w295602 n ℂ →ₗ[ℂ] w295602 n ℂ →ₗ[ℂ] M)
    (h : ∀ x ∈ U, ∀ z ∈ V, B (v337716 (w729349 x)) (v337716 (w729349 z)) = 0) : ∀ x ∈ v015092 U, ∀ z ∈ v015092 V, B x z = 0 := fun x a _ b =>
  w121806 (W := LinearMap.ker (B x)) (fun z b => w121806 (W := LinearMap.ker (B.flip _)) (fun x a => h x a z b) a) b
variable (L) in
def w298333 : w295602 n ℂ →ₗ[ℂ] w295602 n ℂ →ₗ[ℂ] w295602 n ℂ := mulVecBilin ℂ ℂ ∘ₗ w447472 L ℂ
theorem w577260 (x z : w295602 n ℚ) : ad L ℂ (v337716 (w729349 x)) *ᵥ v337716 (w729349 z) = v337716 (w729349 (ad L ℚ x *ᵥ z)) := by rw [← w412362, w807479, w059037]
theorem w717016 {U V : w508236 n} (h : ∀ x ∈ U, ∀ z ∈ V, ad L ℚ z *ᵥ x = 0) : ∀ x ∈ v015092 U, ∀ z ∈ v015092 V, ad L ℂ x *ᵥ z = 0 :=
  w492529 (w298333 L) fun x a z b => (w577260 x z).trans (by rw [w605519, h x a z b, neg_zero, w572096]; exact funext fun _ => Rat.cast_zero)
theorem w653197 {V : w943200 n ℂ} (h : w922546 L V) : w322339 L V := ⟨h.1, fun I l s a => eq_bot_iff.2 fun x m => h.2 x (l m) fun y p =>
  a x m _ (w605519 (L := L) x y ▸ neg_mem (s y p x m))⟩

variable {D : w063846} {y : w295602 D.n ℝ} {U : w508236 D.n} {ρ : w295602 D.n ℚ →ₗ[ℚ] v460876 g ℚ} {τ : w810138.w300491 g} {i : v460876 g ℚ}
theorem w502533 (h : ∀ x ∈ U, ∀ x' ∈ U, ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) : ∀ x ∈ v015092 U, ∀ z ∈ v015092 U,
    w541791 ρ ℂ (ad D.L ℂ x *ᵥ z) = w541791 ρ ℂ x * w541791 ρ ℂ z - w541791 ρ ℂ z * w541791 ρ ℂ x := fun x a z b => sub_eq_zero.1
  (w492529 ((w298333 D.L).compr₂ (w541791 ρ ℂ) - LinearMap.compl₁₂ (LinearMap.mul ℂ (v460876 g ℂ) - (LinearMap.mul ℂ _).flip) (w541791 ρ ℂ) (w541791 ρ ℂ)) (fun x a z b =>
    sub_eq_zero.2 (by
      change w541791 ρ ℂ (ad D.L ℂ _ *ᵥ _) = w541791 ρ ℂ _ * w541791 ρ ℂ _ - w541791 ρ ℂ _ * w541791 ρ ℂ _
      rw [w577260]; simp only [w572096, w356792, h x a z b]
      exact (map_sub (Rat.castHom ℂ).mapMatrix _ _).trans (by rw [map_mul, map_mul]; rfl))) x a z b)
theorem w682707 [CharZero K] (f : K →+* ℂ) {Λ : v460876 g K} {w : w295602 D.n K} (h : ∀ x ∈ U, Λ * w541791 ρ K (fun i => x i) -
    w541791 ρ K (fun i => x i) * Λ = w541791 ρ K (ad D.L K w *ᵥ fun i => x i)) : ∀ x ∈ v015092 U,
      Λ.map f * w541791 ρ ℂ x - w541791 ρ ℂ x * Λ.map f = w541791 ρ ℂ (ad D.L ℂ (f ∘ w) *ᵥ x) :=
  w121806 (W := LinearMap.eqLocus ((LinearMap.mulLeft ℂ _ - LinearMap.mulRight ℂ _) ∘ₗ w541791 ρ ℂ) (w541791 ρ ℂ ∘ₗ w298333 D.L (f ∘ w))) fun x m => by
    have := congrArg f.mapMatrix (h x m)
    simp only [map_sub, map_mul, RingHom.mapMatrix_apply, w504422, w608453, w993863] at this
    exact this
theorem w783970 (φ : ℂ →ₗ[ℚ] ℚ) (A : w427199 n ℚ) (x : w295602 n ℂ) : φ ∘ (A.map (Rat.castHom ℂ) *ᵥ x) = A *ᵥ (φ ∘ x) :=
  funext fun i => by simp [mulVec, dotProduct, ← Rat.smul_def]
theorem w145796 (h : y ∈ D.X) (t : ∀ b ∈ w398963 U, ad D.L ℝ y *ᵥ b ∈ w398963 U) (x : w295602 D.n ℂ) (p : ∀ b ∈ v015092 U, ad D.L ℂ b *ᵥ x = 0)
    (q : ∀ z, (∀ b ∈ v015092 U, ad D.L ℂ b *ᵥ z = 0) → (ad D.L ℂ x * ad D.L ℂ z).trace = 0) : x = 0 := by
  have k : ∀ z ∈ w398963 (D.w481399 U), ad D.L ℝ y *ᵥ z ∈ w398963 (D.w481399 U) := fun z m => w796401.2 fun b o => by
    rw [v511422, w796401.1 m b o, w796401.1 m _ (w605519 (L := D.L) b y ▸ neg_mem (t b o)), mulVec_zero, add_zero]
  refine funext fun j => (Module.Basis.ofVectorSpace ℚ ℂ).ext_elem fun o => ?_
  change (Module.Basis.ofVectorSpace ℚ ℂ).coord o _ = (Module.Basis.ofVectorSpace ℚ ℂ).coord o 0
  generalize (Module.Basis.ofVectorSpace ℚ ℂ).coord o = φ
  have m : w729349 (φ ∘ x) ∈ w398963 (D.w481399 U) := w663332 (w860166.2 fun b o => by
    rw [← w783970, w600122, show Rat.castHom ℂ ∘ b = v337716 (w729349 b) from (w572096 b).symm, p _ (w382815 o)]; exact funext fun _ => map_zero φ)
  refine (Rat.cast_eq_zero (α := ℝ).1 (congrFun (by_contra fun n => (w702100 h n).ne ?_ : w729349 (φ ∘ x) = 0) j)).trans (map_zero φ).symm
  refine (w934931 (W := LinearMap.ker (dotProductBilin ℝ ℝ (w729349 (φ ∘ x)) ∘ₗ (w825663 D.L ℝ).mulVecLin))).2 (fun w o => ?_)
    (w076155 (y := y) _ ▸ add_mem m (Submodule.smul_mem _ _ (k _ (k _ m))))
  have := congrArg (fun c => (φ c : ℝ)) ((w891079 _ _).trans (q _ fun b u => (w605519 _ _).trans (neg_eq_zero.2
    (w717016 (fun x a z b => w860166.1 a z b) _ (w382815 o) b u))))
  change w729349 (φ ∘ x) ⬝ᵥ w825663 D.L ℝ *ᵥ w729349 w = 0
  rw [show w825663 D.L ℂ *ᵥ v337716 (w729349 w) = fun i => ((w825663 D.L ℚ *ᵥ w) i : ℂ) by ext; simp [w825663, mulVec, dotProduct, v337716, w729349]] at this
  rw [show w825663 D.L ℝ *ᵥ w729349 w = fun i => ((w825663 D.L ℚ *ᵥ w) i : ℝ) by ext; simp [w825663, mulVec, dotProduct, w729349]]
  rw [dotProduct_comm] at this ⊢
  simp only [dotProduct, ← Rat.smul_def, map_sum, map_smul, map_zero] at this
  simpa [dotProduct, w729349] using this
theorem w959192 (h : w265173 y U ρ τ i) : ∀ x ∈ v015092 U, i.map Rat.cast * w541791 ρ ℂ x = w541791 ρ ℂ x * i.map Rat.cast := fun x m => sub_eq_zero.1
  ((w682707 (Rat.castHom ℂ) (w := 0) (fun x m => by
    rw [w611040, zero_mulVec, map_zero, w356792]; exact sub_eq_zero.2 (h.im.2.2 x m)) x m).trans (by
      rw [show Rat.castHom ℂ ∘ (0 : w295602 D.n ℚ) = 0 from funext fun _ => map_zero _, w611040, zero_mulVec, map_zero]))
theorem w010303 (h : w265173 y U ρ τ i) {m : ℕ} {σ : w295602 D.n ℂ →ₗ[ℂ] w427199 m ℂ} (s : w060384 y U σ) {S : Set (w295602 D.n ℂ)} (l : S ⊆ v015092 U) {x}
    (a : x ∈ v015092 U) (b : w541791 ρ ℂ x ∈ Algebra.adjoin ℂ (w541791 ρ ℂ '' S ∪ {i.map Rat.cast})) : σ x ∈ Algebra.adjoin ℂ (σ '' S) := by
  have u := h.un m σ s 1
  rw [one_smul] at u
  set F := FreeAlgebra.lift ℂ fun x : U => (ρ x).map (Rat.cast : ℚ → ℂ)
  set F' := FreeAlgebra.lift ℂ fun x : U => σ (v337716 (w729349 x))
  set j := i.map (Rat.cast : ℚ → ℂ)
  have k : ∀ x ∈ v015092 U, ∃ p, F p = w541791 ρ ℂ x ∧ F' p = σ x := fun x a => (w121806 (W := (LinearMap.range (F.toLinearMap.prod
    F'.toLinearMap)).comap ((w541791 ρ ℂ).prod σ)) (fun x m => ⟨FreeAlgebra.ι ℂ ⟨x, m⟩, Prod.ext ((FreeAlgebra.lift_ι_apply _ _).trans
      ((congrArg _ (w572096 x)).trans (w356792 ρ ℂ x)).symm) (FreeAlgebra.lift_ι_apply _ _)⟩) a).imp fun _ => Prod.ext_iff.1
  have c : ∀ p, Commute (1 + I • j) (F p) := fun p => (Commute.one_left _).add_left (Commute.smul_left (by
    induction p with
    | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right _ _
    | grade1 x => rw [FreeAlgebra.lift_ι_apply, ← w356792, ← w572096]; exact w959192 h _ (w382815 x.2)
    | mul a b p q => rw [map_mul]; exact p.mul_right q
    | add a b p q => rw [map_add]; exact p.add_right q) I)
  have w403562 : j * j = -1 := (map_mul (Rat.castHom ℂ).mapMatrix i i).symm.trans (by rw [h.im.1, map_neg, map_one])
  have z : ∀ b ∈ Algebra.adjoin ℂ (w541791 ρ ℂ '' S ∪ {j}), ∃ p, (1 + I • j) * b = (1 + I • j) * F p ∧ F' p ∈ Algebra.adjoin ℂ (σ '' S) :=
    fun b m => by
      induction m using Algebra.adjoin_induction with
      | mem x m =>
        obtain ⟨x, m, rfl⟩ | rfl := m
        · exact (k x (l m)).imp fun p e => ⟨by rw [e.1], Algebra.subset_adjoin ⟨x, m, by rw [e.2]⟩⟩
        · refine ⟨-I • 1, ?_, by rw [map_smul, map_one]; exact Subalgebra.smul_mem _ (one_mem _) _⟩
          rw [map_smul, map_one, mul_smul_comm, mul_one, add_mul, one_mul, smul_mul_assoc, w403562, smul_add, smul_smul, neg_mul, I_mul_I]; module
      | algebraMap r => exact ⟨algebraMap _ _ r, by rw [AlgHom.commutes], by rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r⟩
      | add x y _ _ p q =>
        obtain ⟨p, a, b⟩ := p; obtain ⟨q, a', b'⟩ := q
        exact ⟨p + q, by rw [map_add, mul_add, mul_add, a, a'], map_add F' p q ▸ add_mem b b'⟩
      | mul x y _ _ p q =>
        obtain ⟨p, a, b⟩ := p; obtain ⟨q, a', b'⟩ := q
        exact ⟨p * q, by rw [map_mul, ← mul_assoc, a, (c p).eq, mul_assoc, a', ← mul_assoc, ← (c p).eq, mul_assoc],
          map_mul F' p q ▸ mul_mem b b'⟩
  obtain ⟨p, e, o⟩ := z _ b
  obtain ⟨q, e1, e2⟩ := k x a
  rwa [← e2, sub_eq_zero.1 ((map_sub F' q p).symm.trans (u _ (by rw [map_sub, mul_sub, e1, e, sub_self])))]
theorem w719129 (h : y ∈ D.X) {x : w295602 D.n ℂ} : D.v132842 y *ᵥ x = x ∨ D.pm y *ᵥ x = x ↔
    ad D.L ℂ (I • v337716 y) *ᵥ x = x ∨ ad D.L ℂ (I • v337716 y) *ᵥ x = -x := by
  have c := w906345 (w929834 h)
  rw [w957593, w992889, w758509, ← v926915, or_comm]
  refine ⟨Or.imp (fun e => by conv_lhs => rw [← e, mulVec_mulVec, w055057 c, e]) (w938593.wt c), Or.imp (fun e => ?_) fun e => ?_⟩
  · rw [w415392, smul_mulVec, add_mulVec, ← mulVec_mulVec, e, e]; module
  · rw [w804872, smul_mulVec, sub_mulVec, ← mulVec_mulVec, e, mulVec_neg, e]; module
def w168457 {V : w943200 n ℂ} (s : Lie.Sub L V) (σ : w295602 n ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (h : ∀ x ∈ V, ∀ z ∈ V, σ (ad L ℂ x *ᵥ z) = σ x * σ z - σ z * σ x) : w582664 s →ₗ⁅ℂ⁆ Matrix ι ι ℂ :=
  ⟨σ ∘ₗ V.subtype, fun {x y} => h _ x.2 _ y.2⟩
theorem w148149 {ω} (o : ω ∈ w581521.W.w137743 D) (z v : w295602 D.n ℂ) :
    ad D.L ℂ z *ᵥ ω.map (Rat.castHom ℂ) *ᵥ v = ω.map (Rat.castHom ℂ) *ᵥ ad D.L ℂ z *ᵥ v := by
  refine (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) ?_).trans (mulVec_mulVec _ _ _).symm)
  refine w121806 (U := ⊤) (W := LinearMap.eqLocus (LinearMap.mulRight ℂ _ ∘ₗ w447472 D.L ℂ) (LinearMap.mulLeft ℂ _ ∘ₗ w447472 D.L ℂ))
    (fun q _ => ?_) (w101330.2 fun _ => trivial)
  change ad D.L ℂ _ * _ = _ * ad D.L ℂ _
  rw [← w993863 (Rat.castHom ℂ), ← w600122, ← Matrix.map_mul, ← Matrix.map_mul]
  rw [o]
theorem w419095 (t : w509195) (x : w295602 n ℂ) : t ∘ t.symm ∘ x = x := funext fun _ => t.apply_symm_apply _
theorem w778835 (hy : y ∈ D.X) (t : w509195) (z : w295602 D.n ℂ) : w059037 D.L ℂ (t ∘ (I • v337716 y)) (w059037 D.L ℂ (t ∘ (I • v337716 y))
    (w059037 D.L ℂ (t ∘ (I • v337716 y)) z)) = w059037 D.L ℂ (t ∘ (I • v337716 y)) z := by
  have := congrArg (fun A => t ∘ (A *ᵥ (t.symm ∘ z))) (w906345 (w929834 hy))
  simp only [v926915, ← w758509, ← mulVec_mulVec] at this
  change t ∘ w059037 _ _ _ (w059037 _ _ _ (w059037 _ _ _ _)) = t ∘ w059037 _ _ _ _ at this
  simpa only [w638486, w419095] using this
theorem w566256 {Z E H V W : w943200 D.n ℂ} (w392221 : w922546 D.L V) (s : v568754 (𝔤 := G D.L ℂ) Z E H (w582664 w392221.1)) (w717726 : v015092 U = Z ⊔ (E ⊔ V)) (t : w509195)
    {l : List (w427199 D.n ℂ)} (l1 : ∀ A ∈ l, ∃ Z ∈ v015092 U, ad D.L ℂ Z ^ 3 = 0 ∧ A = D.e2 Z)
    (w079641 : ∀ w, t ∘ w ∈ W → t ∘ ((l.prod * v926915 D.L (v337716 y) * l.prod⁻¹) *ᵥ w) ∈ W) : ∃ α α' : Module.End ℂ (G D.L ℂ),
    w300119 (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : w943200 D.n ℂ) (w582664 w392221.1) α ∧
    w300119 (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : w943200 D.n ℂ) (w582664 w392221.1) α' ∧ α * α' = 1 ∧ α' * α = 1 ∧
      ∀ w ∈ W, w059037 D.L ℂ (α (t ∘ (I • v337716 y))) w ∈ W := by
  have := w392221.w825663
  let ψ : w427199 D.n ℂ →* Module.End ℂ (G D.L ℂ) := (Matrix.toLinAlgEquiv' (R := ℂ)).toMonoidHom.comp (t : ℂ →+* ℂ).mapMatrix.toMonoidHom
  have k : ∀ x ∈ v015092 U, ad D.L ℂ x ^ 3 = 0 →
      w300119 (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : w943200 D.n ℂ) (w582664 w392221.1) (ψ (w651116 (ad D.L ℂ x))) := fun Z p q => by
    have q' : ad D.L ℂ (t ∘ Z) ^ 3 = 0 := (congrArg (· ^ 3) (w600122 (t : ℂ →+* ℂ) Z)).symm.trans
      ((map_pow (t : ℂ →+* ℂ).mapMatrix _ 3).symm.trans (by rw [q, map_zero]))
    have e : ∀ z, ψ (w651116 (ad D.L ℂ Z)) z = w651116 (ad D.L ℂ (t ∘ Z)) *ᵥ z := fun z => congrArg (· *ᵥ z)
      (show (t : ℂ →+* ℂ).mapMatrix _ = _ by
        rw [w651116, w651116, map_add, map_add, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul _),
          Matrix.map_pow, w600122, map_inv₀, map_ofNat]; rfl)
    refine s.w857745 (w717726.le (w125576 t p)) (fun z : w295602 D.n ℂ => ?_) (fun z : w295602 D.n ℂ => (e z).trans ?_) fun u v => ?_
    · have := congrArg (· *ᵥ z) q'
      simp only [pow_three, ← mulVec_mulVec, zero_mulVec] at this
      exact this
    · rw [w651116, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]; rfl
    · rw [e, e, e]; exact (w226215 q').w059037 u v
  obtain ⟨g', e, o, w674330, w399631⟩ := List.prod_induction (fun A => ∃ A', A * A' = 1 ∧ w954675 D.L A ∧
    w300119 (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : w943200 D.n ℂ) (w582664 w392221.1) (ψ A) ∧
    w300119 (𝔤 := G D.L ℂ) (Z ⊔ (E ⊔ V) : w943200 D.n ℂ) (w582664 w392221.1) (ψ A'))
    (fun A B ⟨A', e, o, p, q⟩ ⟨B', e', o', p', q'⟩ => ⟨B' * A', by rw [mul_assoc, ← mul_assoc B, e', one_mul, e], o.mul o',
      map_mul ψ A B ▸ p.mul s.v481252 p', map_mul ψ B' A' ▸ q'.mul s.v481252 q⟩)
    ⟨1, mul_one _, fun x => by simp, map_one ψ ▸ w300119.v122109, map_one ψ ▸ w300119.v122109⟩ fun A u => by
      obtain ⟨Z, p, q, rfl⟩ := l1 A u
      exact ⟨_, w083234 q, w226215 q, k Z p q, w846479 (L := D.L) Z ▸ k _ (neg_mem p) (by rw [w846479, neg_pow, q, mul_zero])⟩
  refine ⟨_, _, w674330, w399631, by rw [← map_mul, e, map_one], by rw [← map_mul, mul_eq_one_comm.1 e, map_one], fun z p => ?_⟩
  have := w079641 _ ((w419095 t z).symm ▸ p)
  rw [inv_eq_right_inv e, v926915, ← w758509, ← o.w819044 e, ← w059037, w638486, w419095] at this
  exact Set.mem_of_eq_of_mem (congrArg (w059037 D.L ℂ · z) (w101144 (t : ℂ →+* ℂ) _ _).symm) this
set_option maxHeartbeats 800000 in
theorem v569708 (fx : w693383) (w085608 : ∀ c : ℂ, (∀ σ : w509195, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) {𝔢 : w508236 D.n} (d : w070497 y U 𝔢)
    (m : D.v804134 y = w476996 y ⊔ D.w107538 (D.v804134 y)) (ke : w322339 D.L (v015092 𝔢)) (w450018 : w322339 D.L (v015092 U)) (h : w265173 y U ρ τ i) {H : w943200 D.n ℂ}
    (h1 : Lie.Sub D.L H) (h2 : H ≤ v015092 (D.v804134 y))
    (rk : ∀ x ∈ 𝔢, v337716 (w729349 x) ∈ Submodule.span ℂ {b | ∃ ω ∈ w581521.W.w137743 D, ∃ a ∈ H, b = ω.map (Rat.castHom ℂ) *ᵥ a})
    (ht : ∀ W ≤ v015092 (D.w107538 (D.v804134 y)), (∀ a ∈ H, ∀ w ∈ W, ad D.L ℂ a *ᵥ w ∈ W) → ∀ t : w509195, ∃ l : List (w427199 D.n ℂ),
      (∀ A ∈ l, ∃ Z ∈ v015092 (D.v804134 y), ad D.L ℂ Z ^ 3 = 0 ∧ A = D.e2 Z) ∧
        ∀ w, t ∘ w ∈ W → t ∘ ((l.prod * v926915 D.L (v337716 y) * l.prod⁻¹) *ᵥ w) ∈ W)
    (ar : ∀ (N : Submodule ℂ (v460876 g ℂ)) (B : Subalgebra ℂ (v460876 g ℂ)), 1 ∈ N → (∀ a ∈ N, ∀ b ∈ N, a * b - b * a ∈ N) →
      (∀ t : w509195, ∀ a ∈ N, a.map t ∈ N) → (w040329 τ).map ofReal ∈ N → (∀ Λ ∈ N, ∀ x ∈ H,
        (∀ z ∈ v015092 U, Λ * w541791 ρ ℂ z - w541791 ρ ℂ z * Λ = w541791 ρ ℂ (ad D.L ℂ x *ᵥ z)) → Λ ∈ B) → ∀ x ∈ v015092 U, w541791 ρ ℂ x ∈ B) :
    ∀ 𝔰, 𝔰 = v015092 (D.w107538 (D.v804134 y)) ⊓ (H ⊔ v015092 (w476996 y)) → w322339 D.L 𝔰 ∧ 𝔰 ≤ H ∧
      (∀ a, w697109 D.L a (v015092 (w476996 y) ⊔ v015092 𝔢 ⊔ 𝔰) → w697109 D.L a (v015092 U)) ∧ ∀ m (σ : w295602 D.n ℂ →ₗ[ℂ] w427199 m ℂ), w060384 y U σ →
        ∀ x ∈ v015092 U, σ x ∈ Algebra.adjoin ℂ (σ '' ↑(v015092 U ⊓ (𝔰 ⊔ v015092 𝔢))) := by
  have hy := d.2.1.1.1
  have w204465 : U ≤ D.v804134 y := (le_sup_right.trans d.2.2.1.le).trans (le_sup_right.trans m.ge)
  have zc : ∀ x ∈ w476996 y, ∀ z ∈ D.v804134 y, ad D.L ℚ z *ᵥ x = 0 := fun x u => w860166.1 u.2
  have w717726 : v015092 (D.v804134 y) = v015092 (w476996 y) ⊔ (v015092 𝔢 ⊔ v015092 U) := by rw [← Ab.w908449, ← Ab.w908449, d.2.2.1, ← m]
  obtain ⟨w, w247127, a₀, a1, e0⟩ := Submodule.mem_sup.1 (show y ∈ w398963 (w476996 y ⊔ 𝔢) ⊔ w398963 U by
    rw [← w384980, sup_assoc, d.2.2.1, ← m]; exact (w958473 hy).2.2)
  rw [← d.2.2.1, Ab.w908449] at ht ⊢
  rintro _ rfl
  have w392221 := w567578 w450018
  have := w392221.w825663
  have s : v568754 (𝔤 := G D.L ℂ) (v015092 (w476996 y)) (v015092 𝔢) H (w582664 w392221.1) := ⟨fun a p b q => w717016 zc a p b (w717726.ge q),
    w717016 fun x u z v => w860166.1 (d.2.2.2.1 u) z v, w567578 ke, h1, h2.trans w717726.le⟩
  have hom := w502533 fun x a => (h.re.2.2.2.1 x a).2
  have inj := Ab.w842981 h.re.2.2.1
  have a2 : ∀ (t : w509195) (r : ℂ), t ∘ (r • v337716 a₀) ∈ v015092 U := fun t r => w125576 t (Submodule.smul_mem _ r (w318149.2 a1))
  have w187560 : ∀ (t : w509195) (r : ℂ), t ∘ (r • v337716 w) ∈ v015092 (w476996 y) ⊔ v015092 𝔢 ∧ t ∘ (r • v337716 y) = t ∘ (r • v337716 w) + t ∘ (r • v337716 a₀) := fun t r =>
    ⟨Ab.w908449.le (w125576 t (Submodule.smul_mem _ r (w318149.2 w247127))), funext fun j => by simp [← congrFun e0 j, v337716, mul_add]⟩
  have key : ∀ (t : w509195) (r : ℂ), ∀ x ∈ v015092 U, ad D.L ℂ (t ∘ (r • v337716 y)) *ᵥ x = ad D.L ℂ (t ∘ (r • v337716 a₀)) *ᵥ x := fun t r x p =>
    (congrArg (ad D.L ℂ · *ᵥ x) (w187560 t r).2).trans (s.w011396.eq (w187560 t r).1 p _)
  have sc : ∀ (t : w509195) (r : ℂ), t ∘ (r • v337716 a₀) = t (r * -I) • t ∘ (I • v337716 a₀) := fun t r => funext fun j =>
    (congrArg t (show r * _ = r * -I * (I * _) by linear_combination r * v337716 a₀ j * I_mul_I)).trans (map_mul t _ _)
  let a : w509195 → w582664 w392221.1 := fun t => ⟨_, a2 t I⟩
  have w731930 : ∀ t : w509195, ∀ x (p : x ∈ v015092 U), D.v132842 y *ᵥ x = x ∨ D.pm y *ᵥ x = x ↔ ⁅a t, (⟨_, w125576 t p⟩ : w582664 w392221.1)⁆ = ⟨_, w125576 t p⟩ ∨
      ⁅a t, (⟨_, w125576 t p⟩ : w582664 w392221.1)⁆ = -⟨_, w125576 t p⟩ := fun t x p => by
    have e := (w638486 t _ _).trans (key t I _ (w125576 t p))
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact (w719129 hy).trans (or_congr (t.injective.comp_left.eq_iff.symm.trans e.congr_left)
      (t.injective.comp_left.eq_iff.symm.trans (Eq.congr e (funext fun _ => map_neg t _))))
  have sp : ∀ m (σ : w295602 D.n ℂ →ₗ[ℂ] w427199 m ℂ) (p : w060384 y U σ), w565168 (Set.range a) (w168457 w392221.1 σ fun x u => (p x u).1) :=
    fun m σ p => Set.forall_mem_range.2 fun t x e => by
      obtain ⟨x, u, rfl⟩ : ∃ x', ∃ u : x' ∈ v015092 U, x = ⟨_, w125576 t u⟩ := ⟨_, w125576 t.symm x.2, Subtype.ext (w419095 t _).symm⟩
      exact (p x u).2 ((w731930 t x u).2 e) t
  let c : w509195 → v460876 g ℂ := fun t => (w040329 τ).map ((t : ℂ →+* ℂ).comp ofRealHom) - w541791 ρ ℂ (t ∘ ((2 : ℂ) • v337716 a₀))
  have c1 : ∀ t : w509195, c t ∈ Algebra.adjoin ℂ {w541791 ρ ℂ (t ∘ (I • v337716 a₀)), i.map Rat.cast} := fun t => by
    have k : ∀ r : ℂ, w541791 ρ ℂ (t ∘ (r • v337716 a₀)) ∈ Algebra.adjoin ℂ {w541791 ρ ℂ (t ∘ (I • v337716 a₀)), i.map Rat.cast} := fun r => by
      rw [sc t r, map_smul]; exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_insert _ _)) _
    refine sub_mem (w437417 _ ?_ (h.w040329 a₀ a1 (sub_eq_of_eq_add e0.symm ▸ w156905.2 (sup_le
      (fun x u => w860166.2 fun z v => zc x u z (w204465 v)) d.2.2.2.1) w247127))) (k 2)
    rintro _ (rfl | rfl)
    · exact Set.mem_of_eq_of_mem ((w504422 _ ρ a₀).trans (by rw [one_smul]; rfl)) (k 1)
    · exact Algebra.subset_adjoin (Or.inr (Matrix.ext fun _ _ => map_ratCast ((t : ℂ →+* ℂ).comp ofRealHom) _))
  have c2 : ∀ t, ∀ x ∈ v015092 U, Commute (w541791 ρ ℂ x) (c t) := fun t x p => by
    have := w682707 ((t : ℂ →+* ℂ).comp ofRealHom) (w := (2 : ℝ) • y) (fun x p => (Ab.w708108 h.re (w663332 p)).trans (by
      rw [w758509, smul_mulVec, map_smul]; rfl)) x p
    rw [show _ ∘ ((2 : ℝ) • y) = t ∘ ((2 : ℂ) • v337716 y) from funext fun _ => congrArg t (by simp [v337716]), key t 2 x p,
      hom _ (a2 t 2) x p] at this
    change _ * (_ - _) = (_ - _) * _
    linear_combination (norm := noncomm_ring) -this
  have w929975 : ∀ x ∈ v015092 U, ∀ p ∈ Algebra.adjoin ℂ (Set.range c), Commute (w541791 ρ ℂ x) p := fun x u p v =>
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute v (Set.forall_mem_range.2 fun t => c2 t x u)
  have w010438 : ∀ p ∈ Algebra.adjoin ℂ (Set.range c), ∀ q ∈ Algebra.adjoin ℂ (Set.range c), Commute p q := fun p u q v =>
    Algebra.commute_of_mem_adjoin_of_forall_mem_commute v (Set.forall_mem_range.2 fun t =>
      Algebra.commute_of_mem_adjoin_of_forall_mem_commute (c1 t) (by
        rintro _ (rfl | rfl)
        · exact (w929975 _ (a2 t I) p u).symm
        · exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute u (Set.forall_mem_range.2 fun t =>
            Algebra.commute_of_mem_adjoin_of_forall_mem_commute (c1 t) (by
              rintro _ (rfl | rfl)
              exacts [w959192 h _ (a2 t I), Commute.refl _]))).symm))
  refine And.elim (fun r1 r => ?_) (v537254 fx s ((w121806 rk).trans (Submodule.span_le.2 fun _ ⟨ω, o, b, u, e⟩ =>
    Submodule.subset_span (M := G D.L ℂ) ⟨(ω.map (Rat.castHom ℂ)).mulVecLin, b, u, w148149 o, e⟩)) (μ := fun t : w509195 => t ∘ (I • v337716 y)) (a := a)
    (R := w168457 w392221.1 _ hom) (fun x z e => Subtype.ext (inj x.2 z.2 e)) (c := c)
    (fun t => ⟨Set.mem_of_eq_of_mem (sub_eq_of_eq_add (w187560 t I).2) (w187560 t I).1, w778835 hy t⟩) (fun t => (ht _ inf_le_left
      (fun a p b q => (s.v840495 a (le_sup_left (a := H) p) b q).1) t).elim fun _ l => w566256 w392221 s w717726 t l.1 l.2)
    (fun t => ⟨c1 t, fun x => (c2 t _ x.2).symm⟩) (fun x => w959192 h _ x.2) (fun x => ar ((v015092 U).map (w541791 ρ ℂ) ⊔
      (Algebra.adjoin ℂ (Set.range c)).toSubmodule) _ (Submodule.mem_sup_right (one_mem (Algebra.adjoin ℂ _))) (fun p u₀ q v₀ => ?_)
        (fun t p u₀ => ?_) ?_ (fun Λ u₀ z v e => ?_) _ x.2) (fun m σ p x q => ?_)
    (d.2.2.2.2.imp fun m ⟨σ, p, q⟩ => ⟨_, sp m σ p, fun x z e => Subtype.ext (q x.2 z.2 e)⟩) (fun W l b k x p => ?_)
    ⟨w447472 D.L ℂ, fun {x y} => w343292 x y⟩ fun x p q => w145796 (U := w476996 y ⊔ 𝔢) hy (fun b u => w318149.1 (w807479 (L := D.L) y b ▸ Ab.w908449.ge
      (s.w646542.sup₂ s.w470490 _ (w717726.le (w318149.2 (w958473 hy).2.2)) _ (Ab.w908449.le (w318149.2 u))))) x (fun b u => p b (Ab.w908449.le u))
        fun z u => q z fun b v => u b (Ab.w908449.ge v))
  · exact ⟨w653197 ⟨fun a p b q => (s.v840495 a p.2 b q).1, r1⟩, r.1, r.2.1, fun m σ p x u => Algebra.adjoin_mono
      (by rintro _ ⟨z, v, rfl⟩; exact ⟨z.1, ⟨z.2, v⟩, rfl⟩) (r.2.2 m _ (sp m σ p) ⟨x, u⟩)⟩
  · obtain ⟨_, ⟨x, u, rfl⟩, p, u', rfl⟩ := Submodule.mem_sup.1 u₀
    obtain ⟨_, ⟨z, v, rfl⟩, q, v', rfl⟩ := Submodule.mem_sup.1 v₀
    refine Submodule.mem_sup_left ⟨_, w392221.1 x u z v, (hom x u z v).trans ?_⟩
    linear_combination (norm := noncomm_ring) (w929975 z v p u').eq - (w929975 x u q v').eq - (w010438 p u' q v').eq
  · obtain ⟨_, ⟨x, u, rfl⟩, p, u', rfl⟩ := Submodule.mem_sup.1 u₀
    refine Set.mem_of_eq_of_mem (map_add (t : ℂ →+* ℂ).mapMatrix _ _) (Submodule.add_mem_sup ⟨_, w125576 t u, (w504422 (t : ℂ →+* ℂ) ρ x).symm⟩
      (w437417 (t : ℂ →+* ℂ) (B := Algebra.adjoin ℂ (Set.range c)) (Set.forall_mem_range.2 fun t' => Algebra.subset_adjoin ⟨t'.trans t, ?_⟩) u'))
    exact (congrArg (_ - ·) (w504422 (t : ℂ →+* ℂ) ρ _).symm).trans (map_sub (t : ℂ →+* ℂ).mapMatrix _ _).symm
  · exact Set.mem_of_eq_of_mem (add_sub_cancel _ _).symm (Submodule.add_mem_sup ⟨_, a2 1 2, rfl⟩ (Algebra.subset_adjoin ⟨1, rfl⟩))
  · obtain ⟨_, ⟨x, u, rfl⟩, p, u', rfl⟩ := Submodule.mem_sup.1 u₀
    obtain ⟨b, o, q, o', rfl⟩ := Submodule.mem_sup.1 ((sup_assoc (v015092 (w476996 y)) _ _).ge (w717726.le (h2 v)))
    have k : ∀ z ∈ v015092 U, ad D.L ℂ (x - q) *ᵥ z = 0 := fun z r => by
      rw [w550753, sub_mulVec, sub_eq_zero]
      refine inj (w392221.1 x u z r) (w392221.1 q o' z r) ((hom x u z r).trans (.trans ?_ ((e z r).trans (congrArg _ (s.w011396.eq o r q)))))
      linear_combination (norm := noncomm_ring) (w929975 z r p u').eq
    obtain rfl := sub_eq_zero.1 (w392221.2 _ (sub_mem u o') fun z r => by rw [k z r, mulVec_zero])
    exact add_mem (Algebra.subset_adjoin (Or.inl ⟨⟨x, u⟩, s.toh (le_sup_left (a := H) v) u
      (Set.mem_of_eq_of_mem (add_sub_cancel_right b x) o), rfl⟩)) (Algebra.adjoin_mono Set.subset_union_right u')
  · obtain ⟨σ', e⟩ := LinearMap.exists_extend (p := v015092 U) σ.toLinearMap
    replace e : ∀ x : w582664 w392221.1, σ' x.1 = σ x := LinearMap.congr_fun e
    refine e x ▸ Algebra.adjoin_mono ?_ (w010303 h (S := Subtype.val '' (s.v674267 : Set (w582664 w392221.1))) (fun x u => ⟨fun z v => ?_, fun o t => ?_⟩)
      (fun _ ⟨z, _, r⟩ => r ▸ z.2) x.2 (Set.image_comp _ _ _ ▸ q))
    · rintro _ ⟨_, ⟨z, v, rfl⟩, rfl⟩
      exact ⟨z, v, (e z).symm⟩
    · rw [e ⟨x, u⟩, e ⟨z, v⟩]; exact (e ⁅⟨x, u⟩, ⟨z, v⟩⁆).trans (σ.map_lie _ _)
    · exact (congrArg (· ^ 2) (e ⟨_, w125576 t u⟩)).trans (p _ ⟨t, rfl⟩ _ ((w731930 t x u).1 o))
  · have m768693 := fun {x} => Submodule.mem_iInf (x := x) fun t : w509195 => v024928 (κ := Fin D.n) (t : ℂ →+* ℂ) W
    refine m768693.1 (w308451 w085608 d.2.1 (fun u p v q => m768693.2 fun t => w951401 (w638486 t u v) (b _ (l (m768693.1 p t)) _ (m768693.1 q t)))
      (fun t' u p => m768693.2 fun t => w951401 (z := t'.trans t ∘ u) rfl (m768693.1 p (t'.trans t))) (fun u p => m768693.2 fun t => ?_) p) 1
    have r := w125576 t (w318149.2 (neg_mem (w922871 d.2.1.1.2.2 u p.1)))
    refine w951401 (.trans ?_ (key t 1 _ r)) (b.symm _ (Set.mem_of_eq_of_mem (sc t 1) (W.smul_mem _ (k t))) _ r)
    rw [one_smul, ← w059037, ← w638486, ← w807479, mulVec_neg, w769347 hy p.2, neg_neg]; rfl

end w581521.w260135.w892023
