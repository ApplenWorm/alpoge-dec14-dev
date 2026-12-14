import P.M62121
import P.M58596

set_option autoImplicit false
noncomputable section
namespace w581521.w234091.w544874
open Matrix w581521.L
variable {n n' m : ℕ} {R : Type} [CommRing R] {e : Fin n ⊕ Fin n' ≃ Fin m}

variable (e R) in
def w601501 : (w427199 n R × w427199 n' R) →ₐ[R] w427199 m R := (reindexAlgEquiv R R e).toAlgHom.comp (AlgHom.ofLinearMap
  ⟨⟨fun p => fromBlocks p.1 0 0 p.2, fun p q => by simp [fromBlocks_add]⟩, fun c p => by simp [fromBlocks_smul]⟩
  fromBlocks_one fun p q => by simp [fromBlocks_multiply])
variable (e) in
def w426023 {α : Type} (x : Fin n → α) (x' : Fin n' → α) : Fin m → α := Sum.elim x x' ∘ e.symm
theorem w968964 (p : w427199 n R × w427199 n' R) : w601501 R e p = reindex e e (fromBlocks p.1 0 0 p.2) := rfl
theorem w970106 (p : w427199 n R × w427199 n' R) (a b) : w601501 R e p (e a) (e b) = fromBlocks p.1 0 0 p.2 a b := by
  simp only [w968964, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
section
variable {α β : Type} (x y : Fin n → α) (x' y' : Fin n' → α)
theorem w932835 (a) : w426023 e x x' (e a) = Sum.elim x x' a := by simp only [w426023, Function.comp_apply, Equiv.symm_apply_apply]
variable (e) in
theorem w781746 {u v : Fin m → α} (h : ∀ a, u (e (.inl a)) = v (e (.inl a)))
    (h' : ∀ a, u (e (.inr a)) = v (e (.inr a))) : u = v := funext fun i => by
  obtain ⟨a | a, rfl⟩ := e.surjective i
  exacts [h a, h' a]
theorem w243096 : (fun i => w426023 e x x' (e (.inl i))) = x := funext fun _ => w932835 _ _ _
theorem w878830 : (fun i => w426023 e x x' (e (.inr i))) = x' := funext fun _ => w932835 _ _ _
variable (e) in
theorem w133794 (u : Fin m → α) : ∃ x x', u = w426023 e x x' :=
  ⟨fun a => u (e (.inl a)), fun a => u (e (.inr a)), w781746 e (fun _ => by rw [w932835]; rfl) fun _ => by rw [w932835]; rfl⟩
theorem w584070 : w426023 e x x' = w426023 e y y' ↔ x = y ∧ x' = y' :=
  ⟨fun h => ⟨by rw [← w243096 (e := e) x x', h, w243096], by rw [← w878830 (e := e) x x', h, w878830]⟩, fun h => by rw [h.1, h.2]⟩
theorem w626122 (f : α → β) : (fun i => f (w426023 e x x' i)) = w426023 e (fun i => f (x i)) fun i => f (x' i) :=
  w781746 e (fun _ => by simp only [w932835, Sum.elim_inl]) fun _ => by simp only [w932835, Sum.elim_inr]
end
variable (e R) in
def w900012 : (w295602 n R × w295602 n' R) →ₗ[R] w295602 m R where
  toFun p := w426023 e p.1 p.2
  map_add' _ _ := w781746 e (fun _ => by simp only [Pi.add_apply, w932835]; rfl) fun _ => by simp only [Pi.add_apply, w932835]; rfl
  map_smul' c p := (w626122 p.1 p.2 (c • ·)).symm
section
variable (x y : w295602 n R) (x' y' : w295602 n' R) (p : w427199 n R × w427199 n' R)
theorem w910076 : w426023 e (0 : w295602 n R) (0 : w295602 n' R) = 0 := (w900012 R e).map_zero
theorem w416178 : w426023 e x x' + w426023 e y y' = w426023 e (x + y) (x' + y') := ((w900012 R e).map_add (x, x') (y, y')).symm
theorem w155990 : w426023 e x x' - w426023 e y y' = w426023 e (x - y) (x' - y') := ((w900012 R e).map_sub (x, x') (y, y')).symm
theorem w621325 (c : R) : c • w426023 e x x' = w426023 e (c • x) (c • x') := ((w900012 R e).map_smul c (x, x')).symm
theorem w150287 : w601501 R e p *ᵥ w426023 e x x' = w426023 e (p.1 *ᵥ x) (p.2 *ᵥ x') := by
  refine w781746 e (fun a => ?_) fun a => ?_ <;>
    simp only [mulVec, dotProduct, ← e.sum_comp, w932835, w970106, Fintype.sum_sum_type] <;> simp [mulVec, dotProduct]
theorem w777498 : Function.Injective (w601501 R e) := fun _ _ h =>
  let k := fromBlocks_inj.1 ((reindex e e).injective h); Prod.ext k.1 k.2.2.2
theorem w527365 : (w601501 R e p).det = p.1.det * p.2.det := by rw [w968964, det_reindex_self, det_fromBlocks_zero₂₁]
theorem w448506 {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) : (w601501 R e p).map f = w601501 S e (p.1.map f, p.2.map f) := by
  rw [w968964, w968964, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero f h, Matrix.map_zero f h]
theorem w102739 {g : w427199 m R} (h : g * w601501 R e (1, 0) = w601501 R e (1, 0) * g) : ∃ p, g = w601501 R e p := by
  obtain ⟨G, rfl⟩ := (reindexAlgEquiv R R e).surjective g
  have k : G * fromBlocks 1 0 0 0 = fromBlocks 1 0 0 0 * G :=
    (reindexAlgEquiv R R e).injective (by rw [map_mul, map_mul]; exact h)
  rw [← fromBlocks_toBlocks G] at k ⊢
  simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, fromBlocks_inj] at k
  exact ⟨(G.toBlocks₁₁, G.toBlocks₂₂), by rw [← k.2.1, k.2.2.1]; rfl⟩
end
theorem w541725 {A : w427199 n ℂ} {B : w427199 n' ℂ} (a : A.det ≠ 0) (b : B.det ≠ 0) : (w601501 ℂ e (A, B))⁻¹ = w601501 ℂ e (A⁻¹, B⁻¹) :=
  inv_eq_left_inv (by rw [← map_mul, Prod.mk_mul_mk, nonsing_inv_mul _ a.isUnit, nonsing_inv_mul _ b.isUnit]; exact map_one (w601501 ℂ e))
theorem w457470 (x : w295602 n ℝ) (x' : w295602 n' ℝ) : v337716 (w426023 e x x') = w426023 e (v337716 x) (v337716 x') := w626122 x x' fun t : ℝ => (t : ℂ)
theorem w829578 (x : w295602 n ℚ) (x' : w295602 n' ℚ) : w729349 (w426023 e x x') = w426023 e (w729349 x) (w729349 x') := w626122 x x' fun t : ℚ => (t : ℝ)
theorem w939346 (x : w295602 n ℤ) (x' : w295602 n' ℤ) : w684624 (w426023 e x x') = w426023 e (w684624 x) (w684624 x') := w626122 x x' fun t : ℤ => (t : ℚ)
theorem w382892 (M : ℕ) (p q : w427199 n ℤ × w427199 n' ℤ) : w217210 M (w601501 ℤ e p) (w601501 ℤ e q) ↔ w217210 M p.1 q.1 ∧ w217210 M p.2 q.2 := by
  simp only [w217210, ← map_sub, e.surjective.forall, w970106, Sum.forall, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.zero_apply, dvd_zero, implies_true, and_true, true_and, Prod.fst_sub, Prod.snd_sub]
variable (e) in
def v908891 (γ : w473129 n) (δ : w473129 n') : w473129 m := ⟨w601501 ℤ e (γ.1, δ.1), w601501 ℤ e (γ⁻¹.1, δ⁻¹.1),
  by rw [← map_mul, Prod.mk_mul_mk, γ.mul_inv, δ.mul_inv]; exact map_one (w601501 ℤ e),
  by rw [← map_mul, Prod.mk_mul_mk, γ.inv_mul, δ.inv_mul]; exact map_one (w601501 ℤ e)⟩
theorem w957479 (γ : w473129 n) (δ : w473129 n') : (v908891 e γ δ).1.map (Int.cast : ℤ → R) =
    w601501 R e (γ.1.map (Int.cast : ℤ → R), δ.1.map (Int.cast : ℤ → R)) := w448506 _ _ Int.cast_zero
theorem w055416 (γ : w473129 n) (δ : w473129 n') (x : w295602 n ℝ) (x' : w295602 n' ℝ) : v089970 (v908891 e γ δ) (w426023 e x x') = w426023 e (v089970 γ x) (v089970 δ x') := by
  rw [v089970, w957479, w150287]; rfl
theorem w616405 (M : ℕ) (γ : w473129 n) (δ : w473129 n') : w217210 M (v908891 e γ δ).1 1 ↔ w217210 M γ.1 1 ∧ w217210 M δ.1 1 := by
  rw [← map_one (w601501 ℤ e)]; exact w382892 M _ _
theorem w484171 (x : w295602 n ℝ) (x' : w295602 n' ℝ) : 1 + ‖w426023 e x x'‖ ≤ (1 + ‖x‖) * (1 + ‖x'‖) := by
  have a := norm_nonneg x
  have b := norm_nonneg x'
  have : ‖w426023 e x x'‖ ≤ ‖x‖ + ‖x'‖ := (pi_norm_le_iff_of_nonneg (add_nonneg a b)).2 fun i => by
    obtain ⟨i | i, rfl⟩ := e.surjective i
    · rw [w932835]; exact (norm_le_pi_norm x i).trans (le_add_of_nonneg_right b)
    · rw [w932835]; exact (norm_le_pi_norm x' i).trans (le_add_of_nonneg_left a)
  nlinarith [mul_nonneg a b]
theorem w155421 : Differentiable ℂ fun p : w295602 n ℂ × w295602 n' ℂ => w426023 e p.1 p.2 :=
  (LinearMap.toContinuousLinearMap (w900012 ℂ e)).differentiable

end w581521.w234091.w544874
namespace w581521.w234091.w544874
open Matrix w581521.L
open w581521.w406886 (w350410)
variable {D D' E : w063846} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {R : Type} [CommRing R]

theorem w005883 {α : Type} (x : w295602 D.n α) (x' : w295602 D'.n α) : v780494 e x x' = w426023 e x x' := rfl
theorem w083674 (A : w427199 D.n R) (B : w427199 D'.n R) : w283160 e A B = w601501 R e (A, B) := rfl
variable (h : w028215 e)
include h
theorem w091808 (x : w295602 D.n R) (x' : w295602 D'.n R) : ad E.L R (w426023 e x x') = w601501 R e (ad D.L R x, ad D'.L R x') := h.1 R x x'
theorem w936440 (x y : w295602 D.n R) (x' y' : w295602 D'.n R) :
    ad E.L R (w426023 e x x') *ᵥ w426023 e y y' = w426023 e (ad D.L R x *ᵥ y) (ad D'.L R x' *ᵥ y') := by rw [w091808 h, w150287]
theorem w719340 (x : w295602 D.n ℝ) (x' : w295602 D'.n ℝ) : w426023 e x x' ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X := h.2.1 x x'
theorem w906657 : E.y₀ = w426023 e D.y₀ D'.y₀ := h.2.2
theorem w825361 (γ : w473129 D.n) (δ : w473129 D'.n) :
    w323984 E.L E.y₀ (v908891 e γ δ) ↔ w323984 D.L D.y₀ γ ∧ w323984 D'.L D'.y₀ δ := by
  have k : ∀ a b, w601501 ℤ e (γ.1, δ.1) * ad E.L ℤ (w426023 e a b) = ad E.L ℤ (w601501 ℤ e (γ.1, δ.1) *ᵥ w426023 e a b) * w601501 ℤ e (γ.1, δ.1) ↔
      γ.1 * ad D.L ℤ a = ad D.L ℤ (γ.1 *ᵥ a) * γ.1 ∧ δ.1 * ad D'.L ℤ b = ad D'.L ℤ (δ.1 *ᵥ b) * δ.1 := fun a b => by
    rw [w150287, w091808 h, w091808 h, ← map_mul, ← map_mul, w777498.eq_iff, Prod.ext_iff]; rfl
  have i : ∀ a b, w426023 e a b ∈ v089970 (v908891 e γ δ) '' E.X ↔ a ∈ v089970 γ '' D.X ∧ b ∈ v089970 δ '' D'.X := fun a b => by
    constructor
    · rintro ⟨u, hu, q⟩
      obtain ⟨v, w, rfl⟩ := w133794 e u
      rw [w055416, w584070] at q
      exact ⟨⟨v, ((w719340 h v w).1 hu).1, q.1⟩, w, ((w719340 h v w).1 hu).2, q.2⟩
    · rintro ⟨⟨v, w573381, rfl⟩, w, hw, rfl⟩
      exact ⟨w426023 e v w, (w719340 h v w).2 ⟨w573381, hw⟩, w055416 γ δ v w⟩
  refine ⟨fun t => ?_, fun t => ⟨fun u => ?_, Set.ext fun u => ?_⟩⟩
  · have j := fun a b => ((i a b).symm.trans (Set.ext_iff.1 t.2 _)).trans (w719340 h a b)
    have w271445 := (j _ _).2 ⟨w350410 D, w350410 D'⟩
    exact ⟨⟨fun a => ((k a 0).1 (t.1 _)).1, Set.ext fun a => ⟨fun s => ((j a _).1 ⟨s, w271445.2⟩).1, fun s => ((j a _).2 ⟨s, w350410 D'⟩).1⟩⟩,
      fun b => ((k 0 b).1 (t.1 _)).2, Set.ext fun b => ⟨fun s => ((j _ b).1 ⟨w271445.1, s⟩).2, fun s => ((j _ b).2 ⟨w350410 D, s⟩).2⟩⟩
  · obtain ⟨a, b, rfl⟩ := w133794 e u
    exact (k a b).2 ⟨t.1.1 a, t.2.1 b⟩
  · obtain ⟨a, b, rfl⟩ := w133794 e u
    exact ((i a b).trans (and_congr (Set.ext_iff.1 t.1.2 a) (Set.ext_iff.1 t.2.2 b))).trans (w719340 h a b).symm
theorem w005403 (lv : F.w249175) {M : ℕ} (h3 : 3 ∣ M) (γ : w473129 E.n) :
    γ ∈ E.w499190 M ↔ ∃ α ∈ D.w499190 M, ∃ β ∈ D'.w499190 M, γ = v908891 e α β := by
  have k : ∀ α β, v908891 e α β ∈ E.w499190 M ↔ α ∈ D.w499190 M ∧ β ∈ D'.w499190 M := fun α β =>
    (((lv E M).1 _).trans ((and_congr (w825361 h α β) (w616405 M α β)).trans and_and_and_comm)).trans
      (and_congr ((lv D M).1 α) ((lv D' M).1 β)).symm
  refine ⟨fun t => ?_, by rintro ⟨α, a, β, b, rfl⟩; exact (k α β).2 ⟨a, b⟩⟩
  have b : ∀ γ : w473129 E.n, γ ∈ E.w499190 M → ∃ p, γ.1 = w601501 ℤ e p := fun γ t => by
    obtain ⟨a, c⟩ := ((lv E M).1 γ).1 t
    refine w102739 (w406886.w682231 (L := E.L) E.mem (by rw [← map_mul, Prod.mk_mul_mk, mul_one, mul_zero]) (fun u => ?_)
      a.1 γ.mul_inv fun i j => (Int.natCast_dvd_natCast.2 h3).trans (c i j))
    obtain ⟨v, w, rfl⟩ := w133794 e u
    simp only [w150287, w091808 h, ← map_mul, Prod.mk_mul_mk, one_mulVec, zero_mulVec, w611040, mul_one, one_mul, mul_zero, zero_mul,
      and_self]
  obtain ⟨p, hp⟩ := b γ t
  obtain ⟨q, hq⟩ := b γ⁻¹ ((E.w499190 M).inv_mem t)
  have e1 : p * q = 1 := w777498 (e := e) (by rw [map_mul, map_one, ← hp, ← hq, γ.mul_inv])
  have e2 : q * p = 1 := w777498 (e := e) (by rw [map_mul, map_one, ← hp, ← hq, γ.inv_mul])
  obtain rfl : γ = v908891 e ⟨p.1, q.1, congrArg Prod.fst e1, congrArg Prod.fst e2⟩ ⟨p.2, q.2, congrArg Prod.snd e1, congrArg Prod.snd e2⟩ :=
    Units.ext hp
  exact ⟨_, ((k _ _).1 t).1, _, ((k _ _).1 t).2, rfl⟩
theorem w495680 (x : w295602 D.n ℝ) (x' : w295602 D'.n ℝ) : E.w046811 (w426023 e x x') = w601501 ℂ e (D.w046811 x, D'.w046811 x') :=
  (congrArg (ad E.L ℂ) (w457470 x x')).trans (w091808 h _ _)
theorem w742614 (x : w295602 D.n ℝ) (x' : w295602 D'.n ℝ) : E.pm (w426023 e x x') = w601501 ℂ e (D.pm x, D'.pm x') := by
  rw [w063846.pm, w495680 h, ← map_pow, ← map_smul, ← map_sub, ← map_smul]; rfl
theorem w675887 (x : w295602 D.n ℝ) (x' : w295602 D'.n ℝ) : E.v132842 (w426023 e x x') = w601501 ℂ e (D.v132842 x, D'.v132842 x') := by
  rw [w063846.v132842, w495680 h, ← map_pow, ← map_smul, ← map_add, ← map_smul, ← map_neg]; rfl
theorem w205718 (x : w295602 D.n ℂ) (x' : w295602 D'.n ℂ) : E.e2 (w426023 e x x') = w601501 ℂ e (D.e2 x, D'.e2 x') := by
  rw [w063846.e2, w091808 h, ← map_pow, ← map_smul, ← map_one (w601501 ℂ e), ← map_add, ← map_add]; rfl
variable (ch : N.w722121) {y x : w295602 D.n ℝ} {y' x' : w295602 D'.n ℝ}
include ch
theorem w211931 (a : y ∈ D.X) (b : x ∈ D.X) (a' : y' ∈ D'.X) (b' : x' ∈ D'.X) :
    E.co (w426023 e y y') (w426023 e x x') = w426023 e (D.co y x) (D'.co y' x') := by
  have i := w541725 (e := e) (((ch D).1 y a).2 x b).2.2.1 (((ch D').1 y' a').2 x' b').2.2.1
  rw [w063846.co, w742614 h, w742614 h, w457470, ← map_one (w601501 ℂ e), ← map_sub, ← map_sub, ← map_mul, ← map_mul, ← map_add]
  refine (congrArg (fun M => Complex.I • (M *ᵥ (w601501 ℂ e (D.pm x, D'.pm x') *ᵥ w426023 e (v337716 y) (v337716 y')))) i).trans ?_
  rw [w150287, w150287, w621325]; rfl
theorem w378067 (b : x ∈ D.X) (b' : x' ∈ D'.X) : E.co E.y₀ (w426023 e x x') = w426023 e (D.co D.y₀ x) (D'.co D'.y₀ x') := by
  rw [w906657 h]; exact w211931 h ch (w350410 D) b (w350410 D') b'
theorem w649772 (b : x ∈ D.X) (b' : x' ∈ D'.X) (g : w427199 D.n ℂ) (g' : w427199 D'.n ℂ) :
    E.w825404 (w601501 ℂ e (g, g')) (w426023 e x x') = D.w825404 g x * D'.w825404 g' x' := by
  rw [w063846.w825404, w378067 h ch b b', w205718 h, w906657 h, w675887 h, ← map_one (w601501 ℂ e), ← map_sub, ← map_mul, ← map_mul, ← map_mul,
    ← map_add, w527365]; rfl
omit h ch
theorem v592540 : v499387 := fun D D' => ⟨w406886.w184345 D D', w406886.w221971 _ _, fun _ _ x x' => w406886.w091808 x x', w406886.w719340, rfl⟩
theorem v023688 (ch : N.w722121) (lv : F.w249175) : w689893 := fun _ _ _ e h =>
  ⟨fun _ γ h3 => (w005403 h lv h3 γ).trans ⟨fun ⟨a, b, c, d, k⟩ => ⟨a, b, c, d, congrArg Units.val k⟩,
      fun ⟨a, b, c, d, k⟩ => ⟨a, b, c, d, Units.ext k⟩⟩, fun a b => ⟨v908891 e a b, rfl⟩,
    fun _ b _ b' => ⟨w378067 h ch b b', w649772 h ch b b'⟩⟩

end w581521.w234091.w544874
