import P.M57893
import P.M99357

set_option autoImplicit false
noncomputable section
namespace w581521.w406886
open Matrix w581521.L
variable {n n' : ℕ} {R : Type} [CommRing R]

abbrev w221971 (n n' : ℕ) : Fin n ⊕ Fin n' ≃ Fin (n + n') := finSumFinEquiv
variable (R) in
def w601501 : (w427199 n R × w427199 n' R) →ₐ[R] w427199 (n + n') R := (reindexAlgEquiv R R (w221971 n n')).toAlgHom.comp (AlgHom.ofLinearMap
  ⟨⟨fun p => fromBlocks p.1 0 0 p.2, fun p q => by simp [fromBlocks_add]⟩, fun c p => by simp [fromBlocks_smul]⟩
  fromBlocks_one fun p q => by simp [fromBlocks_multiply])
def w426023 {α : Type} (x : Fin n → α) (x' : Fin n' → α) : Fin (n + n') → α := Sum.elim x x' ∘ (w221971 n n').symm
theorem w968964 (p : w427199 n R × w427199 n' R) : w601501 R p = reindex (w221971 n n') (w221971 n n') (fromBlocks p.1 0 0 p.2) := rfl
theorem w970106 (p : w427199 n R × w427199 n' R) (a b) : w601501 R p (w221971 n n' a) (w221971 n n' b) = fromBlocks p.1 0 0 p.2 a b := by
  simp only [w968964, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
section
variable {α β : Type} (x y : Fin n → α) (x' y' : Fin n' → α)
theorem w932835 (a) : w426023 x x' (w221971 n n' a) = Sum.elim x x' a := by simp only [w426023, Function.comp_apply, Equiv.symm_apply_apply]
theorem w781746 {u v : Fin (n + n') → α} (h : ∀ a, u (w221971 n n' (.inl a)) = v (w221971 n n' (.inl a)))
    (h' : ∀ a, u (w221971 n n' (.inr a)) = v (w221971 n n' (.inr a))) : u = v := funext fun i => by
  obtain ⟨a | a, rfl⟩ := (w221971 n n').surjective i
  exacts [h a, h' a]
theorem w133794 (u : Fin (n + n') → α) : ∃ x x', u = w426023 x x' :=
  ⟨fun a => u (w221971 n n' (.inl a)), fun a => u (w221971 n n' (.inr a)), w781746 (fun _ => by rw [w932835]; rfl) fun _ => by rw [w932835]; rfl⟩
theorem w584070 : w426023 x x' = w426023 y y' ↔ x = y ∧ x' = y' :=
  ⟨fun h => ⟨funext fun a => by simpa only [w932835, Sum.elim_inl] using congrFun h (w221971 n n' (.inl a)),
    funext fun a => by simpa only [w932835, Sum.elim_inr] using congrFun h (w221971 n n' (.inr a))⟩, fun h => by rw [h.1, h.2]⟩
theorem w626122 (f : α → β) : (fun i => f (w426023 x x' i)) = w426023 (fun i => f (x i)) fun i => f (x' i) :=
  w781746 (fun _ => by simp only [w932835, Sum.elim_inl]) fun _ => by simp only [w932835, Sum.elim_inr]
end
variable (R) in
def w900012 : (w295602 n R × w295602 n' R) →ₗ[R] w295602 (n + n') R where
  toFun p := w426023 p.1 p.2
  map_add' _ _ := w781746 (fun _ => by simp only [Pi.add_apply, w932835]; rfl) fun _ => by simp only [Pi.add_apply, w932835]; rfl
  map_smul' c p := (w626122 p.1 p.2 (c • ·)).symm
variable (x y : w295602 n R) (x' y' : w295602 n' R) (p : w427199 n R × w427199 n' R)
theorem w910076 : w426023 (0 : w295602 n R) (0 : w295602 n' R) = 0 := (w900012 R).map_zero
theorem w155990 : w426023 x x' - w426023 y y' = w426023 (x - y) (x' - y') := ((w900012 R).map_sub (x, x') (y, y')).symm
theorem w760793 : w426023 x x' ⬝ᵥ w426023 y y' = x ⬝ᵥ y + x' ⬝ᵥ y' := by
  simp only [dotProduct, ← (w221971 n n').sum_comp, w932835, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
theorem w150287 : w601501 R p *ᵥ w426023 x x' = w426023 (p.1 *ᵥ x) (p.2 *ᵥ x') := by
  refine w781746 (fun a => ?_) fun a => ?_ <;>
    simp only [mulVec, dotProduct, ← (w221971 n n').sum_comp, w932835, w970106, Fintype.sum_sum_type] <;> simp [mulVec, dotProduct]
theorem w777498 : Function.Injective (w601501 R (n := n) (n' := n')) := fun p q h =>
  let e := fromBlocks_inj.1 ((reindex (w221971 n n') (w221971 n n')).injective h); Prod.ext e.1 e.2.2.2
theorem w527365 : (w601501 R p).det = p.1.det * p.2.det := by rw [w968964, det_reindex_self, det_fromBlocks_zero₂₁]
theorem w430179 : (w601501 R p).trace = p.1.trace + p.2.trace := by
  simp only [trace, diag, ← (w221971 n n').sum_comp, w970106, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₂₂]
theorem w448506 {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) : (w601501 R p).map f = w601501 S (p.1.map f, p.2.map f) := by
  rw [w968964, w968964, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h, Matrix.map_zero f h]
theorem w583002 (M : Fin n → w427199 n R) (M' : Fin n' → w427199 n' R) :
    ∑ k, w426023 x x' k • w426023 (fun a => w601501 R (M a, 0)) (fun b => w601501 R (0, M' b)) k = w601501 R (∑ a, x a • M a, ∑ b, x' b • M' b) := by
  simp only [← (w221971 n n').sum_comp, w932835, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← map_smul, ← map_sum, ← map_add]
  exact congrArg _ (Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum]))
theorem w964333 (j) : (fun k => w601501 R p k (w221971 n n' j)) =
    w426023 (fun a => fromBlocks p.1 0 0 p.2 (.inl a) j) fun b => fromBlocks p.1 0 0 p.2 (.inr b) j :=
  w781746 (fun _ => by rw [w970106, w932835]; rfl) fun _ => by rw [w970106, w932835]; rfl
theorem w102739 {g : w427199 (n + n') R} (h : g * w601501 R (1, 0) = w601501 R (1, 0) * g) : ∃ p, g = w601501 R p := by
  obtain ⟨G, rfl⟩ := (reindexAlgEquiv R R (w221971 n n')).surjective g
  have e : G * fromBlocks 1 0 0 0 = fromBlocks 1 0 0 0 * G :=
    (reindexAlgEquiv R R (w221971 n n')).injective (by rw [map_mul, map_mul]; exact h)
  rw [← fromBlocks_toBlocks G] at e ⊢
  simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, fromBlocks_inj] at e
  exact ⟨(G.toBlocks₁₁, G.toBlocks₂₂), by rw [← e.2.1, e.2.2.1]; rfl⟩
theorem w657525 (p : w427199 n ℝ × w427199 n' ℝ) : (w601501 ℝ p).PosDef ↔ p.1.PosDef ∧ p.2.PosDef := by
  have t : (w601501 ℝ p)ᴴ = w601501 ℝ (p.1ᴴ, p.2ᴴ) := by
    rw [w968964, w968964, conjTranspose_reindex, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero]
  simp only [posDef_iff_dotProduct_mulVec, IsHermitian, t, w777498.eq_iff, Prod.ext_iff, star_trivial]
  refine ⟨fun h => ⟨⟨h.1.1, fun v e => ?_⟩, h.1.2, fun v e => ?_⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, fun u e => ?_⟩⟩
  · simpa [w150287, w760793] using h.2 (x := w426023 v 0) fun z => e ((w584070 _ _ _ _).1 (z.trans w910076.symm)).1
  · simpa [w150287, w760793] using h.2 (x := w426023 0 v) fun z => e ((w584070 _ _ _ _).1 (z.trans w910076.symm)).2
  · obtain ⟨v, w, rfl⟩ := w133794 u
    rw [w150287, w760793]
    by_cases a : v = 0
    · rw [a, zero_dotProduct, zero_add]; exact h.2.2 fun b => e (by rw [a, b, w910076])
    by_cases b : w = 0
    · rw [b, zero_dotProduct, add_zero]; exact h.1.2 a
    exact add_pos (h.1.2 a) (h.2.2 b)

def w066048 (L : w148367 n) (L' : w148367 n') : w148367 (n + n') where
  c := w426023 (fun a => w601501 ℤ (L.c a, 0)) fun b => w601501 ℤ (0, L'.c b)
  alt i j k := by
    obtain ⟨i, rfl⟩ := (w221971 n n').surjective i
    obtain ⟨j, rfl⟩ := (w221971 n n').surjective j
    obtain ⟨k, rfl⟩ := (w221971 n n').surjective k
    rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;>
      simp only [w932835, Sum.elim_inl, Sum.elim_inr, w970106] <;> first | exact L.alt i j k | exact L'.alt i j k | rfl
  jac i j := by
    obtain ⟨i, rfl⟩ := (w221971 n n').surjective i
    obtain ⟨j, rfl⟩ := (w221971 n n').surjective j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [w932835, Sum.elim_inl, Sum.elim_inr, fun p j k => congrFun (w964333 (R := ℤ) (n := n) (n' := n') p j) k, w583002,
        ← map_mul, ← map_sub] <;> exact congrArg _ (Prod.ext (by simp [L.jac]) (by simp [L'.jac]))
variable {L : w148367 n} {L' : w148367 n'}
theorem w091808 : ad (w066048 L L') R (w426023 x x') = w601501 R (ad L R x, ad L' R x') := by
  rw [ad, ad, ad, ← w583002]
  refine Finset.sum_congr rfl fun k _ => congrArg _ ((congrFun (w626122 _ _ fun A : w427199 (n + n') ℤ => A.map (Int.cast : ℤ → R)) k).trans ?_)
  simp only [w448506 _ _ (Int.cast_zero (R := R)), Matrix.map_zero _ (Int.cast_zero (R := R))]
theorem w773595 : w825663 (w066048 L L') R = w601501 R (w825663 L R, w825663 L' R) := w307637 fun u v => by
  obtain ⟨a, a', rfl⟩ := w133794 u
  obtain ⟨b, b', rfl⟩ := w133794 v
  rw [w891079, w150287, w760793, w891079, w891079, w091808, w091808, ← map_mul, w430179]
  rfl
theorem w927769 (x : w295602 n ℝ) (x' : w295602 n' ℝ) : w426023 x x' ∈ w715738 (w066048 L L') ↔ x ∈ w715738 L ∧ x' ∈ w715738 L' := by
  simp only [w715738, Set.mem_ofPred_eq]
  rw [w091808, w773595, ← map_one (w601501 ℝ), ← map_pow, ← map_pow, ← map_smul, ← map_add, ← map_mul, ← map_neg, ← map_neg,
    w777498.eq_iff, w657525, Prod.ext_iff]
  exact and_and_and_comm

def w184345 (D D' : w063846) : w063846 := ⟨D.n + D'.n, w066048 D.L D'.L, w426023 D.y₀ D'.y₀, (w927769 _ _).2 ⟨D.mem, D'.mem⟩⟩
variable {D D' : w063846}
theorem w719340 (x : w295602 D.n ℝ) (x' : w295602 D'.n ℝ) : w426023 x x' ∈ (w184345 D D').X ↔ x ∈ D.X ∧ x' ∈ D'.X := by
  have m := fun D : w063846 => (mem_connectedComponentIn D.mem : D.y₀ ∈ D.X)
  have c := fun D : w063846 => (isPreconnected_connectedComponentIn : IsPreconnected D.X)
  have k : ∀ (F : w063846) (f : Fin F.n → Fin D.n ⊕ Fin D'.n), Sum.elim D.y₀ D'.y₀ ∘ f = F.y₀ →
      (∀ a ∈ w715738 D.L, ∀ b ∈ w715738 D'.L, Sum.elim a b ∘ f ∈ w715738 F.L) → w426023 x x' ∈ (w184345 D D').X → Sum.elim x x' ∘ f ∈ F.X :=
    fun F f e s h => ((c (w184345 D D')).image (fun u : w295602 (D.n + D'.n) ℝ => fun a => u (w221971 _ _ (f a)))
      (continuous_pi fun a => continuous_apply _).continuousOn).subset_connectedComponentIn
      ⟨_, m _, (funext fun a => w932835 _ _ (f a)).trans e⟩ (by
        rintro _ ⟨u, hu, rfl⟩
        obtain ⟨a, b, rfl⟩ := w133794 (n := D.n) (n' := D'.n) u
        have := (w927769 a b).1 (v286093.w409743 hu)
        simp only [w932835]
        exact s a this.1 b this.2) ⟨_, h, funext fun a => w932835 _ _ (f a)⟩
  refine ⟨fun h => ⟨k D .inl rfl (fun _ a _ _ => a) h, k D' .inr rfl (fun _ _ _ b => b) h⟩, fun h => ?_⟩
  exact (((c D).prod (c D')).image (w900012 ℝ) (w900012 ℝ).continuous_of_finiteDimensional.continuousOn).subset_connectedComponentIn
    ⟨(D.y₀, D'.y₀), ⟨m D, m D'⟩, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact (w927769 _ _).2 ⟨v286093.w409743 hu.1, v286093.w409743 hu.2⟩) ⟨(x, x'), h, rfl⟩
theorem w875476 (D D' : w063846) : ∃ (E : w063846) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n),
    (∀ (R : Type) [CommRing R] x x', ad E.L R (Sum.elim x x' ∘ e.symm) =
      reindex e e (fromBlocks (ad D.L R x) 0 0 (ad D'.L R x'))) ∧
    ∀ x x', Sum.elim x x' ∘ e.symm ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X :=
  ⟨w184345 D D', w221971 _ _, fun _ _ x x' => w091808 x x', w719340⟩

def v908891 (γ : w473129 n) (δ : w473129 n') : w473129 (n + n') := ⟨w601501 ℤ (γ.1, δ.1), w601501 ℤ (γ⁻¹.1, δ⁻¹.1),
  by rw [← map_mul, Prod.mk_mul_mk, γ.mul_inv, δ.mul_inv]; exact map_one (w601501 ℤ),
  by rw [← map_mul, Prod.mk_mul_mk, γ.inv_mul, δ.inv_mul]; exact map_one (w601501 ℤ)⟩
theorem w957479 (γ : w473129 n) (δ : w473129 n') : (v908891 γ δ).1.map (Int.cast : ℤ → R) =
    w601501 R (γ.1.map (Int.cast : ℤ → R), δ.1.map (Int.cast : ℤ → R)) := w448506 _ _ Int.cast_zero
theorem w055416 (γ : w473129 n) (δ : w473129 n') (x : w295602 n ℝ) (x' : w295602 n' ℝ) : v089970 (v908891 γ δ) (w426023 x x') = w426023 (v089970 γ x) (v089970 δ x') := by
  rw [v089970, w957479, w150287]; rfl
theorem w616405 (M : ℕ) (γ : w473129 n) (δ : w473129 n') : w217210 M (v908891 γ δ).1 1 ↔ w217210 M γ.1 1 ∧ w217210 M δ.1 1 := by
  have e : (v908891 γ δ).1 - 1 = w601501 ℤ (γ.1 - 1, δ.1 - 1) := by
    rw [← map_one (w601501 ℤ)]; exact (map_sub (w601501 ℤ) (γ.1, δ.1) 1).symm
  simp only [w217210, e, (w221971 n n').surjective.forall, w970106, Sum.forall, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, dvd_zero, implies_true, and_true, true_and]
theorem w825361 (γ : w473129 D.n) (δ : w473129 D'.n) :
    w323984 (w184345 D D').L (w184345 D D').y₀ (v908891 γ δ) ↔ w323984 D.L D.y₀ γ ∧ w323984 D'.L D'.y₀ δ := by
  have m := fun D : w063846 => (mem_connectedComponentIn D.mem : D.y₀ ∈ D.X)
  have k : ∀ a b, w601501 ℤ (γ.1, δ.1) * ad (w066048 D.L D'.L) ℤ (w426023 a b) = ad (w066048 D.L D'.L) ℤ (w601501 ℤ (γ.1, δ.1) *ᵥ w426023 a b) * w601501 ℤ (γ.1, δ.1) ↔
      γ.1 * ad D.L ℤ a = ad D.L ℤ (γ.1 *ᵥ a) * γ.1 ∧ δ.1 * ad D'.L ℤ b = ad D'.L ℤ (δ.1 *ᵥ b) * δ.1 := fun a b => by
    rw [w150287, w091808, w091808, ← map_mul, ← map_mul, w777498.eq_iff, Prod.ext_iff]; rfl
  have i : ∀ a b, w426023 a b ∈ v089970 (v908891 γ δ) '' (w184345 D D').X ↔ a ∈ v089970 γ '' D.X ∧ b ∈ v089970 δ '' D'.X := fun a b => by
    constructor
    · rintro ⟨u, hu, e⟩
      obtain ⟨v, w, rfl⟩ := w133794 (n := D.n) (n' := D'.n) u
      rw [w055416, w584070] at e
      exact ⟨⟨v, ((w719340 v w).1 hu).1, e.1⟩, w, ((w719340 v w).1 hu).2, e.2⟩
    · rintro ⟨⟨v, w573381, rfl⟩, w, hw, rfl⟩
      exact ⟨w426023 v w, (w719340 v w).2 ⟨w573381, hw⟩, w055416 γ δ v w⟩
  refine ⟨fun h => ?_, fun h => ⟨fun u => ?_, Set.ext fun u => ?_⟩⟩
  · have j := fun a b => ((i a b).symm.trans (Set.ext_iff.1 h.2 _)).trans (w719340 a b)
    have w271445 := (j _ _).2 ⟨m D, m D'⟩
    exact ⟨⟨fun a => ((k a 0).1 (h.1 _)).1, Set.ext fun a => ⟨fun s => ((j a _).1 ⟨s, w271445.2⟩).1, fun s => ((j a _).2 ⟨s, m D'⟩).1⟩⟩,
      fun b => ((k 0 b).1 (h.1 _)).2, Set.ext fun b => ⟨fun s => ((j _ b).1 ⟨w271445.1, s⟩).2, fun s => ((j _ b).2 ⟨m D, s⟩).2⟩⟩
  · obtain ⟨a, b, rfl⟩ := w133794 (n := D.n) (n' := D'.n) u
    exact (k a b).2 ⟨h.1.1 a, h.2.1 b⟩
  · obtain ⟨a, b, rfl⟩ := w133794 (n := D.n) (n' := D'.n) u
    exact ((i a b).trans (and_congr (Set.ext_iff.1 h.1.2 a) (Set.ext_iff.1 h.2.2 b))).trans (w719340 a b).symm
theorem w682231 {J : w295602 n ℝ} (w513829 : J ∈ w715738 L) {ε g g' : w427199 n ℤ} (id : ε * ε = ε)
    (hε : ∀ x, ad L ℤ (ε *ᵥ x) = ε * ad L ℤ x ∧ ad L ℤ (ε *ᵥ x) = ad L ℤ x * ε) (hg : w954675 L g) (e : g * g' = 1) (c : w217210 3 g 1) :
    g * ε = ε * g := by
  have e' := mul_eq_one_comm.1 e
  have inj : ∀ u v, ad L ℤ u = ad L ℤ v → u = v := fun u v h => by
    have k : ∀ u, ad L ℚ (w684624 u) = (ad L ℤ u).map (Int.cast : ℤ → ℚ) := fun u => by
      ext i j; simp only [ad, w684624, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
    exact funext fun i => Int.cast_injective (α := ℚ) (congrFun (w304938 w513829 (a₁ := w684624 u) (a₂ := w684624 v) (by rw [k, k, h])) i)
  have h1 : ∀ x, ad L ℤ ((g * ε * g') *ᵥ x) = ad L ℤ x * (g * ε * g') := fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hg.w819044 e, (hε _).2, (hg.v308409 e).w819044 e']
    simp only [← mul_assoc, e, one_mul]
  have id' : g * ε * g' * (g * ε * g') = g * ε * g' := by
    rw [mul_assoc (g * ε), ← mul_assoc g', ← mul_assoc g', e', one_mul, ← mul_assoc, mul_assoc g, id]
  choose a ha using c
  have eg : g = 1 + (3 : ℤ) • Matrix.of a := sub_eq_iff_eq_add'.1 (Matrix.ext ha)
  have d3 : g * ε * g' - ε = (3 : ℤ) • ((Matrix.of a * ε - ε * Matrix.of a) * g') := by
    rw [← smul_mul_assoc, show (3 : ℤ) • (Matrix.of a * ε - ε * Matrix.of a) = g * ε - ε * g by rw [eg]; noncomm_ring,
      sub_mul, mul_assoc ε, e, mul_one]
  suffices z : g * ε * g' - ε = 0 by rw [← congrArg (· * g) (sub_eq_zero.1 z), mul_assoc, e', mul_one]
  generalize g * ε * g' = η at h1 id' d3
  have cm : ε * η = η * ε := ext_of_mulVec_single fun i => inj _ _ (by
    rw [← mulVec_mulVec, ← mulVec_mulVec, (hε _).1, h1, h1, (hε _).1, mul_assoc])
  have w778835 : (η - ε) * (η - ε) * (η - ε) = η - ε := by
    have u : η * ε * η = η * ε := by rw [mul_assoc, cm, ← mul_assoc, id']
    have v : η * ε * ε = η * ε := by rw [mul_assoc, id]
    simp only [mul_sub, sub_mul, id, id', cm, u, v]
    abel
  generalize η - ε = d at d3 w778835
  generalize (Matrix.of a * ε - ε * Matrix.of a) * g' = A at d3
  have w269440 : ∀ k : ℕ, ∃ B, d = (3 : ℤ) ^ k • B := fun k => by
    induction k with
    | zero => exact ⟨d, by rw [pow_zero, one_smul]⟩
    | succ k ih =>
      obtain ⟨B, hB⟩ := ih
      exact ⟨B * A * d, by rw [← smul_mul_assoc, pow_succ, ← smul_mul_smul_comm, ← hB, ← d3, w778835]⟩
  ext i j
  obtain ⟨B, hB⟩ := w269440 (d i j).natAbs
  refine Int.eq_zero_of_abs_lt_dvd ⟨B i j, congrFun (congrFun hB i) j⟩ ?_
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Nat.lt_pow_self (by norm_num)
theorem w005403 (lv : F.w249175) {M : ℕ} (h3 : 3 ∣ M) (γ : w473129 (D.n + D'.n)) :
    γ ∈ (w184345 D D').w499190 M ↔ ∃ α ∈ D.w499190 M, ∃ β ∈ D'.w499190 M, γ = v908891 α β := by
  have k : ∀ α β, v908891 α β ∈ (w184345 D D').w499190 M ↔ α ∈ D.w499190 M ∧ β ∈ D'.w499190 M := fun α β =>
    (((lv (w184345 D D') M).1 _).trans ((and_congr (w825361 α β) (w616405 M α β)).trans and_and_and_comm)).trans
      (and_congr ((lv D M).1 α) ((lv D' M).1 β)).symm
  refine ⟨fun h => ?_, by rintro ⟨α, a, β, b, rfl⟩; exact (k α β).2 ⟨a, b⟩⟩
  have b : ∀ γ : w473129 (D.n + D'.n), γ ∈ (w184345 D D').w499190 M → ∃ p, γ.1 = w601501 ℤ p := fun γ h => by
    obtain ⟨a, c⟩ := ((lv (w184345 D D') M).1 γ).1 h
    refine w102739 (w682231 (L := w066048 D.L D'.L) (w184345 D D').mem (by rw [← map_mul, Prod.mk_mul_mk, mul_one, mul_zero]) (fun u => ?_)
      a.1 γ.mul_inv fun i j => (Int.natCast_dvd_natCast.2 h3).trans (c i j))
    obtain ⟨v, w, rfl⟩ := w133794 u
    simp only [w150287, w091808, ← map_mul, Prod.mk_mul_mk, one_mulVec, zero_mulVec, w611040, mul_one, one_mul, mul_zero, zero_mul,
      and_self]
  obtain ⟨p, hp⟩ := b γ h
  obtain ⟨q, hq⟩ := b γ⁻¹ (((w184345 D D').w499190 M).inv_mem h)
  have e1 : p * q = 1 := w777498 (by rw [map_mul, map_one, ← hp, ← hq, γ.mul_inv])
  have e2 : q * p = 1 := w777498 (by rw [map_mul, map_one, ← hp, ← hq, γ.inv_mul])
  obtain rfl : γ = v908891 ⟨p.1, q.1, congrArg Prod.fst e1, congrArg Prod.fst e2⟩ ⟨p.2, q.2, congrArg Prod.snd e1, congrArg Prod.snd e2⟩ :=
    Units.ext hp
  exact ⟨_, ((k _ _).1 h).1, _, ((k _ _).1 h).2, rfl⟩

end w581521.w406886
