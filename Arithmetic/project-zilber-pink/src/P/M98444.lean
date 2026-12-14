import P.M30023
import P.M88561
import P.M76016

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w175273.w738394
open Matrix Complex w581521 w581521.L w175273.S w892357
open w810138 (w613553 v460876 w300491 w238469 w805591 w073643)
open w228282 (v602622 w601501 w772616 w599178 w819929 w867821 w907858 w781981 w694113 v708981)

variable {n g r k : ℕ} {D : w194980 n} {μ₀ μ x y s s' : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r} (e : v200799 D μ₀ r B 𝔲)
theorem v777704 {P : w295602 n ℂ → Prop} (h : ∀ x, P (v508012 ℂ x)) (a : ∀ x y (t : ℂ), P x → P y → P (x + t • y)) (x : w295602 n ℂ) : P x := by
  have z : P 0 := by convert h 0; ext; simp [v508012]
  rw [pi_eq_sum_univ' x]
  refine Finset.sum_induction _ _ (fun x y p q => by simpa using a x y 1 p q) z fun i _ => ?_
  have := a 0 _ (x i) z (h (Pi.single i 1))
  rw [zero_add] at this
  convert this; ext j; simp [v508012, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
def w373212 : w295602 n ℂ →ₗ[ℂ] v460876 (g + r) ℂ := Fintype.linearCombination ℂ fun i => w228282.toC (e.ρ (Pi.single i 1))
theorem w865924 (φ : ℂ →ₗ[ℚ] ℚ) (x : w295602 n ℂ) : (w373212 e x).map φ = e.ρ (φ ∘ x) := by
  conv_rhs => rw [pi_eq_sum_univ' (φ ∘ x), map_sum]
  ext a b
  simp [w373212, Fintype.linearCombination_apply, Matrix.sum_apply, w228282.toC, mul_comm (x _), ← Rat.smul_def, mul_comm (φ _)]
theorem w866457 (x : w295602 n ℚ) : w373212 e (v508012 ℂ x) = w246276 ℂ (e.ρ x) := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  ext a b; simp [w373212, Fintype.linearCombination_apply, Matrix.sum_apply, w228282.toC, w246276, v508012]
theorem w522853 (x y : w295602 n ℂ) : w373212 e (ad D.L ℂ x *ᵥ y) = w373212 e x * w373212 e y - w373212 e y * w373212 e x := by
  induction x using v777704 with
  | h x =>
    refine w577332 fun φ => ?_
    rw [w865924, show ad D.L ℂ (v508012 ℂ x) = w246276 ℂ (ad D.L ℚ x) from (w600122 (Rat.castHom ℂ) x).symm, w783970, (e.w059037 x).2.2,
      Matrix.map_sub _ (map_sub φ), w866457, w222755, w565251, w865924]
  | a x z t p q =>
    rw [w512220, w758509, add_mulVec, smul_mulVec, map_add, map_smul, p, q, map_add, map_smul]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]; abel
theorem w410993 (x : w295602 n ℂ) : w246276 ℂ e.α * ad D.L ℂ x = ad B.D.L ℂ (w246276 ℂ e.α *ᵥ x) * w246276 ℂ e.α :=
  w577332 fun φ => by rw [w222755, w565251, S.w194913, S.w194913, w783970, (e.w059037 _).2.1]
theorem w241923 (x y : w295602 n ℂ) : w246276 ℂ e.α *ᵥ ad D.L ℂ x *ᵥ y = ad B.D.L ℂ (w246276 ℂ e.α *ᵥ x) *ᵥ w246276 ℂ e.α *ᵥ y := by
  rw [mulVec_mulVec, w410993, mulVec_mulVec]
theorem w933500 (h : w373212 e x = 0) (h' : w246276 ℂ e.α *ᵥ x = 0) : x = 0 := w967535 fun φ => e.inj.2.1 _
  (by rw [← w865924, h]; exact Matrix.map_zero _ (map_zero φ)) (by rw [← w783970, h']; exact funext fun _ => map_zero φ)
theorem inj (h : w373212 e x = w373212 e y) (h' : w246276 ℂ e.α *ᵥ x = w246276 ℂ e.α *ᵥ y) : x = y :=
  sub_eq_zero.1 (w933500 e (by rw [map_sub, h, sub_self]) (by rw [mulVec_sub, h', sub_self]))
theorem w248185 (x : w295602 n ℂ) : w238469 (w373212 e x) ∧ ∃ c : ℂ, ∀ j, w373212 e x *ᵥ w228282.low ℂ g j = -c • w228282.low ℂ g j := by
  induction x using v777704 with
  | h x =>
    obtain ⟨a, c, b⟩ := (e.w059037 x).1
    rw [w866457]
    refine ⟨w666946 (Rat.castHom ℂ) a, -c, fun j => funext fun i => ?_⟩
    have := congrFun (b j) i
    simp [w228282.low, w246276, Pi.single_apply] at this ⊢
    rw [this]; split_ifs <;> simp
  | a x z t p q =>
    obtain ⟨p, c, p'⟩ := p
    obtain ⟨q, c', q'⟩ := q
    rw [map_add, map_smul]
    refine ⟨?_, c + t * c', fun j => by rw [add_mulVec, smul_mulVec, p', q']; module⟩
    rw [w238469, transpose_add, transpose_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, add_add_add_comm, ← smul_add,
      show _ + _ = _ from p, show _ + _ = _ from q, smul_zero, add_zero]
theorem w667952 : ∃ β : Matrix (Fin n) (Fin B.D.n) ℂ, w246276 ℂ e.α * β = 1 :=
  (w569985 (e.inj.1.trans (Fintype.card_fin _).symm)).elim fun β b => ⟨w246276 ℂ β, by rw [← w675402, b, w568596]⟩
theorem w509841 (h : x ∈ G D ℂ (k + 1)) : w246276 ℂ e.α *ᵥ x = 0 := by
  obtain ⟨β, b⟩ := w667952 e
  have key : ∀ j, ∀ u ∈ G D ℂ j, (w246276 ℂ e.α *ᵥ x) ⬝ᵥ w825663 B.D.L ℂ *ᵥ w246276 ℂ e.α *ᵥ u = 0 := fun j u m => by
    have := w519622 (L := B.D.L) (w246276 ℂ e.α *ᵥ v508012 ℂ D.w) (w246276 ℂ e.α *ᵥ x) (w246276 ℂ e.α *ᵥ u)
    rw [← w241923, ← w241923, show ad D.L ℂ (v508012 ℂ D.w) *ᵥ x = _ from h, show ad D.L ℂ (v508012 ℂ D.w) *ᵥ u = _ from m] at this
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at this
    exact (mul_eq_zero.1 (by push_cast at this ⊢; linear_combination this)).resolve_left
      (Nat.cast_ne_zero.2 (by omega) : ((k + 1 + j : ℕ) : ℂ) ≠ 0)
  refine eq_zero_of_mulVec_eq_zero (w084195 B.D.mem) (funext fun i => ?_)
  rw [← single_one_dotProduct i (_ *ᵥ _), w198395, ← one_mulVec (Pi.single i 1), ← b, ← mulVec_mulVec, ← v989340 (D := D) (β *ᵥ _)]
  simp only [mulVec_add, dotProduct_add, key _ _ (v674970 _), key _ _ (v881710 _), key _ _ (w066881 _), add_zero, Pi.zero_apply]
theorem v918797 (a : ad D.L ℂ μ *ᵥ x = -x) (h : w246276 ℂ e.α *ᵥ x = 0) : v132881 D ℂ *ᵥ x = 0 := by
  rw [← v989340 (D := D) x, mulVec_add, mulVec_add, w509841 e (v881710 x), w509841 e (w066881 x), add_zero, add_zero] at h
  have : ad D.L ℂ (v132881 D ℂ *ᵥ x) * w246276 ℂ (v132881 D ℚ) = 0 := w577332 fun φ => by
    rw [w565251, S.w194913, Matrix.map_zero _ (map_zero φ)]
    refine w231635 fun v => ?_
    rw [← mulVec_mulVec, zero_mulVec]
    exact e.inj.2.2.2 _ (by rw [← w362457, w783970]; exact v674970 _) (by rw [← w783970, h]; exact funext fun _ => map_zero φ) _ (v674970 v)
  rw [w362457] at this
  rw [← neg_eq_zero, ← mulVec_neg, ← a, (w162415 μ x).1, w605519, mulVec_mulVec, this, zero_mulVec, neg_zero]
section
variable (M : w819929)
include M
theorem v477196 (x : w295602 n ℂ) : ∃ c a v S, w238469 a ∧ w373212 e x = v602622 c a v S := by
  obtain ⟨p, c, q⟩ := w248185 e x
  obtain ⟨a, v, S, h, -, h'⟩ := ((M g r).2.1 ℂ _ c).1 ⟨p, q⟩
  exact ⟨c, a, v, S, h, h'⟩
theorem w021946 {c a v S} (p : w238469 a) (h : w373212 e x = v602622 c a v S) : w373212 e (W D ℂ *ᵥ x) = v602622 0 0 v ((2 : ℂ) • S) := by
  have : w373212 e (v508012 ℂ D.w) = v602622 (-1) 0 0 0 := by
    rw [w866457, e.inj.2.2.1, w246276, Matrix.map_neg _ Rat.cast_neg, ← neg_one_smul ℂ, w228282.v599993,
      show Matrix.map _ Rat.cast = _ from w728194 (Rat.castHom ℂ) _ _ _ _, w658901 _ _ _ _ M]
    simp
  rw [W, w522853, this, h, ((M g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 w728920 p]
  simp [w601501]
theorem v321794 (h : x ∈ G D ℂ 1) : ∃ v S, w373212 e x = v602622 0 0 v S := by
  obtain ⟨c, a, v, S, p, q⟩ := v477196 e M x
  exact ⟨_, _, by rw [← w021946 e M p q, w306240.1 h, Nat.cast_one, one_smul]⟩
theorem v113116 (h : x ∈ G D ℂ 2) : ∃ S, w373212 e x = v602622 0 0 0 S := by
  obtain ⟨c, a, v, S, p, q⟩ := v477196 e M x
  have b := w021946 e M p q
  rw [w306240.1 h, map_smul, Nat.cast_ofNat] at b
  obtain rfl : v = 0 := Matrix.ext fun i j => by
    have := congrFun (congrFun b (w694113 g r (.inl i))) (w694113 g r (.inr (.inr j)))
    rw [Matrix.smul_apply, q, w974510, w974510, smul_eq_mul] at this
    rw [Matrix.zero_apply]; linear_combination this
  exact ⟨S, smul_right_injective _ (two_ne_zero' ℂ) (b.trans (by simp [w658901 _ _ _ _ M]))⟩
end
theorem w273317 (h : μ ∈ v202846 D μ₀) : (e.σ μ).1 ∈ w228282.w982834 g r ∧ (e.σ μ).2 ∈ B.D.X ∧ w246276 ℂ e.α *ᵥ μ = -I • v337716 (e.σ μ).2 ∧
    w228282.w779923 (e.σ μ).1 = (2 * I) • w373212 e μ := by
  obtain ⟨a, b, c⟩ := (e.pt μ _).1 ⟨h, rfl⟩
  exact ⟨a.1, a.2, by rw [b, smul_smul]; simp [w246276], c⟩
theorem w516401 (l : w810138.v804937) (h : μ ∈ v202846 D μ₀) : w238469 (v708981 (w810138.w040329 (w228282.v918804 (e.σ μ).1))) :=
  w666946 ofRealHom ((l g).1 _ (w273317 e h).1.2).2.1
theorem w932084 : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
theorem w626879 (h : μ ∈ v202846 D μ₀) (x : w295602 n ℂ) :
    w228282.w779923 (e.σ μ).1 * w373212 e x - w373212 e x * w228282.w779923 (e.σ μ).1 = (2 * I) • w373212 e (ad D.L ℂ μ *ᵥ x) := by
  rw [(w273317 e h).2.2.2, w522853, smul_mul_assoc, mul_smul_comm, smul_sub]
def Y (T : w300491 (g + r)) : w295602 n ℂ →ₗ[ℂ] w300491 (g + r) where
  toFun x := w805591 T * w373212 e x * w073643 T
  map_add' x y := by rw [map_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' t x := by rw [map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem w800080 (T : w300491 (g + r)) (x : w295602 n ℂ) : Y e T x = w805591 T * w373212 e x * w073643 T := rfl
section
variable (M : w781981) (h : μ ∈ v202846 D μ₀)
include M h
theorem w632412 : w228282.w779923 (e.σ μ).1 * w228282.w779923 (e.σ μ).1 = -1 := by
  have u := (M g r _ (w273317 e h).1).1.isUnit
  have d : (fromBlocks (I • 1) 0 0 (-I • 1) * fromBlocks (I • 1) 0 0 (-I • 1) : v460876 (g + r) ℂ) = -1 := by
    rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]; simp [smul_smul]
  rw [w228282.w779923, mul_assoc, mul_assoc (w228282.w676138 _) _ (w228282.w676138 _)⁻¹, nonsing_inv_mul_cancel_left _ _ u, mul_assoc, ← mul_assoc (fromBlocks _ _ _ _), d,
    neg_mul, one_mul, mul_neg, mul_nonsing_inv _ u]
theorem w263994 : w228282.w779923 (e.σ μ).1 * w073643 (e.σ μ).1 = I • w073643 (e.σ μ).1 := (((M g r _ (w273317 e h).1).2.1 _).2 rfl).1
include e in
theorem split (x : w295602 n ℂ) : ∃ x' z, ad D.L ℂ μ *ᵥ x' = -x' ∧ x = x' + (ad D.L ℂ μ + 1) *ᵥ z := by
  have c : ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ x = ad D.L ℂ μ *ᵥ x := by
    refine inj e ?_ ?_
    · have q := w632412 e M h
      rw [(w273317 e h).2.2.2, smul_mul_smul_comm, show 2 * I * (2 * I) = -4 by linear_combination 4 * I_mul_I, neg_smul, neg_inj,
        ← eq_inv_smul_iff₀ (by norm_num)] at q
      simp only [w522853]
      generalize w373212 e μ = X at q ⊢
      generalize w373212 e x = Z
      calc _ = X * X * (X * Z) - 3 • (X * X * (Z * X)) + 3 • (X * Z * (X * X)) - Z * X * (X * X) := by noncomm_ring
        _ = _ := by simp only [q, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
    · have q := w178239 (v568754.v749107 (w273317 e h).2.1)
      simp only [w241923, (w273317 e h).2.2.1, w758509, smul_mulVec, mulVec_smul, smul_smul]
      rw [mulVec_mulVec, mulVec_mulVec, ← pow_three' (ad _ _ _), q, neg_mulVec, smul_neg, ← neg_smul]
      congr 1; linear_combination I * I_mul_I
  refine ⟨(2 : ℂ)⁻¹ • (ad D.L ℂ μ *ᵥ ad D.L ℂ μ *ᵥ x - ad D.L ℂ μ *ᵥ x), x - (2 : ℂ)⁻¹ • ad D.L ℂ μ *ᵥ x, ?_, ?_⟩ <;>
    simp only [mulVec_smul, mulVec_sub, add_mulVec, one_mulVec, c] <;> module
theorem w726020 (z : w295602 n ℂ) : Y e (e.σ μ).1 ((ad D.L ℂ μ + 1) *ᵥ z) = 0 := by
  have s : w238469 (w228282.w779923 (e.σ μ).1) := by rw [(w273317 e h).2.2.2, ← map_smul]; exact (w248185 e _).1
  have l := w353303 (w273317 e h).1.1 s
  rw [w263994 e M h, transpose_smul, Matrix.smul_mul, ← w219570 (w273317 e h).1.1] at l
  refine (smul_eq_zero.1 ?_).resolve_left w932084
  rw [add_mulVec, one_mulVec, map_add, smul_add, ← map_smul, w800080, map_smul, ← w626879 e h, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, l, Matrix.mul_assoc _ (w228282.w779923 _), w263994 e M h, w800080]
  simp only [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul]; module
theorem w628211 (a : ad D.L ℂ μ *ᵥ x = -x) (b : Y e (e.σ μ).1 x = 0) : w373212 e x = 0 := by
  have p := w626879 e h x
  have q := w632412 e M h
  have o := w263994 e M h
  have l := w353303 (w273317 e h).1.1 (w248185 e x).1
  rw [a, map_neg] at p
  rw [w800080] at b
  generalize w373212 e x = Z at *
  generalize w228282.w779923 (e.σ μ).1 = X at *
  have c : X * Z = -I • Z := by
    have : (2 * I) • (X * Z + Z * X) = 0 := by
      calc _ = -(X * ((2 * I) • -Z) + ((2 * I) • -Z) * X) := by
            simp only [smul_mul_assoc, mul_smul_comm, mul_neg, neg_mul]; module
        _ = Z * (X * X) - X * X * Z := by rw [← p]; noncomm_ring
        _ = 0 := by rw [q]; noncomm_ring
    linear_combination (norm := module) (2 : ℂ)⁻¹ • p + (2 : ℂ)⁻¹ • (smul_eq_zero.1 this).resolve_left w932084
  have k : ∀ u, w805591 (e.σ μ).1 *ᵥ Z *ᵥ u = 0 → Z *ᵥ u = 0 := fun u => w812288 o (by rw [mulVec_mulVec, c, smul_mulVec])
  have z : Z * w073643 (e.σ μ).1 = 0 := w231635 fun u => by
    rw [← mulVec_mulVec, zero_mulVec]; exact k _ (by rw [mulVec_mulVec, mulVec_mulVec, b, zero_mulVec])
  exact w231635 fun u => (k u (by rw [mulVec_mulVec, l, z]; simp)).trans (zero_mulVec u).symm
include e in
theorem v310244 (M' : w819929) (l : w810138.v804937) (m : s ∈ G D ℂ 2) : ad D.L ℂ μ *ᵥ s = -s := by
  obtain ⟨S, q⟩ := v113116 e M' m
  refine inj e (smul_right_injective _ w932084 ((w626879 e h s).symm.trans ?_)) (by rw [w241923, mulVec_neg, w509841 e m]; simp)
  rw [(M g r _ (w273317 e h).1).2.2.1, q, ((M' g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (w516401 e l h) w728920]
  beta_reduce
  rw [map_neg, q, smul_neg, ← neg_smul, w658901 _ _ _ _ M']
  simp [w601501]
end
section
variable {w664428 : w581521.w196953 B.D.L B.D.y₀} (h : μ ∈ v202846 D μ₀) (f : w581521.w012146 B.D.L B.D.y₀ (e.σ μ).2 w664428)
include h f
theorem w443470 : (of w664428)ᵀ * w825663 B.D.L ℂ * w246276 ℂ e.α * (ad D.L ℂ μ + 1) = 0 := by
  have a := congrArg (fun Z => Zᵀ * w825663 B.D.L ℂ * w246276 ℂ e.α) f.2.1
  simp only [← w108612, transpose_mul, transpose_smul, Matrix.smul_mul, Matrix.mul_assoc (of w664428)ᵀ, w003932, Matrix.neg_mul,
    Matrix.mul_neg, neg_eq_iff_eq_neg] at a
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc _ _ (ad D.L ℂ μ), w410993, (w273317 e h).2.2.1, w758509, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (w825663 _ _), a, Matrix.mul_assoc, smul_neg, smul_smul]
  simp
theorem w778277 (hc : Lie.w725101) (a : ad D.L ℂ μ *ᵥ x = -x) (b : ((of w664428)ᵀ * w825663 B.D.L ℂ * w246276 ℂ e.α) *ᵥ x = 0) : w246276 ℂ e.α *ᵥ x = 0 := by
  have p := v568754.w852472 (v568754.w865828 hc f.1) (v568754.v749107 f.1) f.2.1 f.2.2
  have c := w241923 e μ x
  rw [a, mulVec_neg, (w273317 e h).2.2.1, w758509, neg_smul, neg_mulVec, neg_inj, smul_mulVec] at c
  rw [← mulVec_mulVec] at b
  generalize w246276 ℂ e.α *ᵥ x = z at *
  have d : ad B.D.L ℂ (v337716 (e.σ μ).2) *ᵥ z = -I • z := by
    conv_rhs => rw [c, smul_smul]
    simp
  have q : ((B.D.v132842 (e.σ μ).2)ᵀ * w825663 B.D.L ℂ) *ᵥ z = 0 := by
    rw [p, transpose_mul, Matrix.mul_assoc, ← mulVec_mulVec, b, mulVec_zero]
  refine eq_zero_of_mulVec_eq_zero (w084195 B.D.mem) (Eq.trans ?_ q)
  simp only [w063846.v132842, w063846.w046811, transpose_neg, transpose_smul, transpose_add, pow_two, transpose_mul, neg_mul, smul_mul_assoc, add_mul,
    mul_assoc, w003932, mul_neg]
  rw [← mul_assoc _ᵀ, w003932]
  simp only [neg_mul, neg_mulVec, smul_mulVec, add_mulVec, ← mulVec_mulVec, d, mulVec_smul, neg_neg, smul_neg, smul_smul]
  simp only [mul_neg, I_mul_I, neg_neg]; module
end
section
variable {R : Type} [Field R] [CharZero R] {s s' : w295602 n R}
theorem w407332 (h : s ∈ G D R 2) (v : w295602 n R) : ad D.L R s *ᵥ v ∈ G D R 2 := by
  rw [← v989340 (D := D) v, mulVec_add, mulVec_add, w156768 h (v881710 v), w612142 h (w066881 v), add_zero, add_zero]; simpa only [add_zero] using w361513 h (v674970 v)
theorem w584623 (h : s ∈ G D R 2) (h' : s' ∈ G D R 2) : ad D.L R s * ad D.L R s' = 0 :=
  w231635 fun v => by rw [← mulVec_mulVec, w612142 h (w407332 h' v), zero_mulVec]
theorem w115207 (h : s ∈ G D R 2) : w954675 D.L (1 + ad D.L R s) ∧ (1 + ad D.L R s) * (1 + ad D.L R (-s)) = 1 := ⟨fun x => by
    rw [add_mulVec, one_mulVec, w512220, add_mul (ad D.L R x), mul_add (ad D.L R (_ *ᵥ _)), w584623 (w407332 h x) h, w343292]
    noncomm_ring, by
  rw [add_mul, mul_add (ad D.L R s), w584623 h (neg_mem h), w846479]; noncomm_ring⟩
end
theorem w923417 (x : w295602 n ℂ) : x = v337716 (re ∘ x) + I • v337716 (im ∘ x) := funext fun i => by simp [v337716, mul_comm I]
theorem w985619 {a b c : Type} [Fintype b] (A : Matrix a b ℝ) (A' : Matrix b c ℝ) : (A * A').map ofReal = A.map ofReal * A'.map ofReal :=
  Matrix.map_mul (f := ofRealHom)
theorem w219173 {a : w427199 n ℝ} (h : w323984 D μ₀ a) : w954675 D.L (a.map ofReal) ∧ a.map ofReal * a⁻¹.map ofReal = 1 := ⟨fun x => by
    have e : ∀ u, a.map ofReal * ad D.L ℂ (v337716 u) = ad D.L ℂ (a.map ofReal *ᵥ v337716 u) * a.map ofReal := fun u => by
      rw [← w801708, w108612, w108612, ← w985619, ← w985619, h.2.1]
    rw [w923417 x]
    simp only [mulVec_add, mulVec_smul, w512220, w758509, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, e], by
  rw [← w985619, mul_nonsing_inv _ h.1.isUnit]; exact Matrix.map_one _ ofReal_zero ofReal_one⟩
theorem w783093 {c c' : w427199 n ℂ} (h : w954675 D.L c ∧ c * c' = 1) : (ad D.L ℂ (c *ᵥ μ) + 1).rank = (ad D.L ℂ μ + 1).rank := by
  rw [← rank_mul_eq_right_of_isUnit_det c (ad D.L ℂ μ + 1) (isUnit_det_of_right_inverse h.2),
    ← rank_mul_eq_left_of_isUnit_det c' (c * _) (isUnit_det_of_left_inverse h.2), h.1.w819044 h.2, mul_add, add_mul, mul_one, h.2]
theorem v857391 (w109143 : w781405) (h₀ : μ₀ ∈ w715738 D) (h : μ ∈ v202846 D μ₀) : (ad D.L ℂ μ + 1).rank + w293545 D μ₀ = n := by
  obtain ⟨a, s, p, q, rfl⟩ := ((w109143 n D μ₀ h₀).2.1 μ h).2.1
  rw [← mulVec_mulVec, w783093 (w219173 p), w783093 (w115207 q), w293545, Nat.add_sub_cancel' (rank_le_width _)]
theorem w543323 (w109143 : w781405) (h₀ : μ₀ ∈ w715738 D) {F : w196953 D μ₀} (f : w012146 D μ₀ μ F) :
    (of F)ᵀ *ᵥ x = 0 ↔ ∃ z, (ad D.L ℂ μ + 1) *ᵥ z = x := by
  have : LinearMap.range (ad D.L ℂ μ + 1).mulVecLin = LinearMap.ker (of F)ᵀ.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨z, rfl⟩
      have := congrArg transpose f.2.1
      rw [transpose_mul, transpose_transpose, transpose_neg] at this
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, Matrix.mul_add, this, Matrix.mul_one,
        neg_add_cancel, zero_mulVec]
    · have a := (of F)ᵀ.mulVecLin.finrank_range_add_finrank_ker
      have b := v857391 w109143 h₀ f.1
      have c := (rank_transpose (of F)).trans f.2.2
      rw [Module.finrank_fin_fun] at a
      unfold rank at b c
      omega
  exact (SetLike.ext_iff.1 this x).symm
theorem w697000 {c c' : w427199 n ℂ} (h : w954675 D.L c ∧ c * c' = 1) {F : w196953 D μ₀} (f : w012146 D μ₀ μ F) (m : c *ᵥ μ ∈ v202846 D μ₀) :
    w012146 D μ₀ (c *ᵥ μ) (c'ᵀ * of F :) := by
  refine ⟨m, ?_, (rank_mul_eq_right_of_isUnit_det _ _ (by rw [det_transpose]; exact isUnit_det_of_left_inverse h.2)).trans f.2.2⟩
  change _ * (c'ᵀ * of F) = -(c'ᵀ * of F)
  rw [h.1.w819044 h.2, ← Matrix.mul_assoc, ← transpose_mul, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 h.2, one_mul, transpose_mul,
    Matrix.mul_assoc, f.2.1, Matrix.mul_neg]
end w175273.w738394
