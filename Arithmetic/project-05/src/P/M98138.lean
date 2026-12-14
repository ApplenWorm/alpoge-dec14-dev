import Mathlib.Topology.UniformSpace.Uniformizable
import P.M55407

namespace w403962.w732699

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}
section

theorem w449147 {Z : Type} (R : ℕ) (f : Fin R → Z → ℂ) (h : ∀ i, Summable fun l =>
    ‖f i l‖) :
    (Summable fun L : Fin R → Z => ‖∏ i, f i (L i)‖) ∧
      ∑' L : Fin R → Z, ∏ i, f i (L i) = ∏ i, ∑' l, f i l := by
  induction R with
  | zero => exact ⟨.of_finite, by simp⟩
  | succ R ih =>
    obtain ⟨a, b⟩ := ih (fun i => f i.succ) fun i => h _
    have e : ∀ t : Z × (Fin R → Z), ∏ i, f i (Fin.consEquiv (fun _ => Z) t i) =
        f 0 t.1 * ∏ i : Fin R, f i.succ (t.2 i) := fun t => Fin.prod_univ_succ _
    constructor
    · refine (Fin.consEquiv fun _ => Z).summable_iff.1 ?_
      simp only [Function.comp_def, e]
      exact Summable.mul_norm (f := f 0) (g := fun L : Fin R → Z => ∏ i : Fin R, f i.succ (L i))
        (h 0) a
    · rw [← (Fin.consEquiv fun _ => Z).tsum_eq, Fin.prod_univ_succ, ← b]
      simp only [e]
      exact (tsum_mul_tsum_of_summable_norm (f := f 0)
        (g := fun L : Fin R → Z => ∏ i : Fin R, f i.succ (L i)) (h 0) a).symm

def w436902 (Ω : Matrix n n ℂ) (m y x : n → ℂ) : ℂ := m ⬝ᵥ Ω *ᵥ m + 2 * m ⬝ᵥ y - x ⬝ᵥ y

theorem w395553 (h : w021954 Ω) {R : ℕ} (a : Fin R → w882018 n) :
    HasSum (fun L : Fin R → n → ℤ =>
    w244397 (∑ i, w436902 Ω ((fun j => (L i j : ℂ)) + fun j => ((a i).1 j : ℂ)) (fun j =>
      (a i).2 j)
      fun j => (a i).1 j)) (∏ i, w498431 Ω (w940000 (a i))) := by
  obtain ⟨c, c0, hc⟩ := w141359 h.2
  obtain ⟨s, e⟩ :=
    w449147 R (fun i (l : n → ℤ) =>
    w244397 (w903786 (w940000 (a i)).1 ⬝ᵥ w635763 Ω (w940000 (a i))) *
    w244397 ((fun j => (l j : ℂ)) ⬝ᵥ (Ω *ᵥ (fun j => (l j : ℂ)) + 2 • w635763 Ω
      (w940000 (a i))))) fun i => by
      simp only [norm_mul]
      exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (w658486 (half_pos c0)
        (fun x => by simpa [mul_div_cancel₀] using hc x) (fun i j => by
          simpa using (half_pos c0).le)
        fun j => (Complex.abs_im_le_norm _).trans (norm_le_pi_norm _ j))
        (w685938.mul_left _)).mul_left _
  simp only [tsum_mul_left] at e
  have := s.of_norm.hasSum
  rw [e] at this
  refine this.congr_fun fun L => ?_
  rw [w980224]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← w928827]
  congr 1
  have e1 : w903786 (w940000 (a i)).1 = fun j => ((a i).1 j : ℂ) := by
    funext j; simp [w903786, w940000]
  have e2 : w903786 (w940000 (a i)).2 = fun j => ((a i).2 j : ℂ) := by
    funext j; simp [w903786, w940000]
  rw [w436902, w635763, e1, e2]
  generalize (fun j => ((a i).1 j : ℂ)) = x
  generalize (fun j => ((a i).2 j : ℂ)) = y
  generalize (fun j => (L i j : ℂ)) = l
  have : x ⬝ᵥ Ω *ᵥ l = l ⬝ᵥ Ω *ᵥ x := by
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, h.1]
  simp only [mulVec_add, dotProduct_add, add_dotProduct, two_smul, this]
  ring

omit [DecidableEq n] in
theorem w136083 {r : ℕ} (hr : r ≠ 0) (M : (n → ℂ) →ₗ[ℂ] n →
    ℂ) (u v : Fin (2 * r) → n → ℂ) :
    ∑ i, (u i - (r : ℂ)⁻¹ • ∑ j, u j) ⬝ᵥ M (v i - (r : ℂ)⁻¹ • ∑ j, v j) = ∑ i, u i ⬝ᵥ M (v i) := by
  have : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  simp only [map_sub, map_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    Finset.sum_sub_distrib, smul_eq_mul, ← Finset.mul_sum, Finset.sum_const]
  simp only [← sum_dotProduct, ← dotProduct_sum, ← map_sum, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  field_simp
  ring

omit [DecidableEq n] in
theorem w060174 {r : ℕ} (hr : r ≠ 0) (m y x : Fin (2 * r) → n → ℂ) :
    ∑ i, w436902 Ω (m i - (r : ℂ)⁻¹ • ∑ j, m j) (y i - (r : ℂ)⁻¹ • ∑ j, y j)
      (x i - (r : ℂ)⁻¹ • ∑ j, x j) = ∑ i, w436902 Ω (m i) (y i) (x i) := by
  simp only [w436902, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact congrArg₂ _ (congrArg₂ _ (w136083 hr Ω.mulVecLin m m)
    (congrArg _ (w136083 hr .id m y)))
    (w136083 hr .id x y)

theorem w627439 {r : ℕ} (hr : r ≠ 0) (w : n → ℤ) :
    ∑ b : n → Fin r, w244397 (∑ j, 2 * (w j : ℂ) / r * (b j : ℕ)) =
      if ∀ j, (r : ℤ) ∣ w j then (r : ℂ) ^ Fintype.card n else 0 := by
  have w575353 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have w857491 : ∀ (t : ℂ) (k : ℕ), w244397 (t * k) = w244397 t ^ k := fun t k => by
    rw [w244397, w244397, ← Complex.exp_nat_mul]; congr 1; ring
  simp only [w980224, w857491]
  rw [← Fintype.prod_sum fun j (k : Fin r) => w244397 (2 * (w j : ℂ) / r) ^ (k : ℕ)]
  split_ifs with H
  · rw [← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun j _ => ?_
    obtain ⟨u, hu⟩ := H j
    rw [hu, show 2 * ((r * u : ℤ) : ℂ) / r = 2 * u by push_cast; field_simp, w487193]
    simp
  · obtain ⟨j, hj⟩ := not_forall.1 H
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [Fin.sum_univ_eq_sum_range (fun k => w244397 (2 * (w j : ℂ) / r) ^ k), geom_sum_eq, ← w857491,
      div_mul_cancel₀ _ w575353, w487193, sub_self, zero_div]
    intro e
    obtain ⟨u, hu⟩ := Complex.exp_eq_one_iff.1 e
    refine hj ⟨u, Int.cast_injective (α := ℂ) ?_⟩
    have p0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    push_cast
    field_simp at hu
    linear_combination hu

end

theorem w280147 (h : w021954 Ω) {r : ℕ} (hr : r ≠ 0) :
    w282979 r (fun t => w244397 t) fun a => w498431 Ω (w940000 a) := by
  have := NeZero.mk hr
  have w575353 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  refine ⟨fun s t => by rw [Rat.cast_add, w928827], by simpa using w755702 1,
    fun a => ?_, fun a l hl => ?_, 0, fun a => ?_⟩
  · rw [← w109532]
    congr 1
    ext <;> simp [w940000]
  · choose k₁ h₁ using fun i => AddSubgroup.mem_zmultiples_iff.1 (hl.1 i trivial)
    choose k₂ h₂ using fun i => AddSubgroup.mem_zmultiples_iff.1 (hl.2 i trivial)
    obtain rfl : l = (fun i => (k₁ i : ℚ), fun i => (k₂ i : ℚ)) := by
      ext i
      · simpa using (h₁ i).symm
      · simpa using (h₂ i).symm
    have := congrFun (h.w065110 (k₁, k₂)) (w940000 a)
    rw [w360844, ← w755702, Pi.smul_apply, smul_eq_mul,
      ← eq_inv_mul_iff_mul_eq₀ (w232323 _),
      ← mul_assoc, w244397, ← Complex.exp_neg, w244397, ← Complex.exp_add] at this
    refine (congrArg _ (by ext <;> simp [w940000, w099752])).trans (this.trans ?_)
    rw [w244397]
    congr 2
    simp [w126535, w040172, w940000, w099752, dotProduct, mul_comm]
    ring
  let x : Fin (2 * r) → n → ℂ := fun i j => (a i).1 j
  let y : Fin (2 * r) → n → ℂ := fun i j => (a i).2 j
  let G : (Fin (2 * r) → n → ℂ) → ℂ := fun d => w244397 (∑ i, w436902 Ω (d i + x i) (y i) (x i))
  let c : (n → ℤ) → n → ℂ := fun l j => l j
  have cs : ∀ L : Fin (2 * r) → n → ℤ, c (∑ i, L i) = ∑ i, c (L i) := fun L => by
    funext j
    simp [c]
  have lhs : HasSum (fun L : Fin (2 * r) → n → ℤ => G fun i => c (L i) - (r : ℂ)⁻¹ • ∑ j, c (L j))
      (∏ i, w498431 Ω (w940000 (a i - (r : ℚ)⁻¹ • ∑ j, a j))) := by
    convert w395553 h fun i => a i - (r : ℚ)⁻¹ • ∑ j, a j using 2 with L
    refine congrArg w244397 ((w060174 hr _ _ _).symm.trans
      (Finset.sum_congr rfl fun i _ => ?_))
    congr 1 <;> funext j <;> simp [x, y, c, Finset.sum_add_distrib, Prod.fst_sum, Prod.snd_sum]
    field_simp
    ring
  have rhs : ∀ b : v892385 n r, HasSum (fun K : Fin (2 * r) → n → ℤ =>
      w244397 (∑ j, 2 * ((∑ i, K i j + b.1 j : ℤ) : ℂ) / r * (b.2 j : ℕ)) *
        G fun i j => K i j + (b.1 j : ℕ) / r)
      (w244397 ((0 : v892385 n r → ℚ) b + w126535 (w560311 b) (∑ j,
        a j) : ℚ) * ∏ i, w498431 Ω (w940000 (a i + w560311 b))) := fun b => by
    refine ((w395553 h fun i => a i + w560311 b).mul_left _).congr_fun fun K =>
      ?_
    rw [← w928827, ← w928827]
    congr 1
    simp only [w436902, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have : ∀ i, ((fun j => (K i j : ℂ) + (b.1 j : ℕ) / r) + x i) =
        (fun j => (K i j : ℂ)) + fun j => (((a i + w560311 b).1 j : ℚ) : ℂ) := fun i => by
      funext j
      simp [x, w560311]
      ring
    simp only [this]
    rw [← sub_eq_zero]
    generalize (∑ i : Fin (2 * r), (_ : n → ℂ) ⬝ᵥ Ω *ᵥ _) = q
    simp only [dotProduct, Finset.mul_sum,
      Finset.sum_comm (s := (Finset.univ : Finset (Fin (2 * r))))]
    simp only [w126535, w560311, x, y, dotProduct, Prod.fst_sum, Prod.snd_sum,
      Finset.sum_apply, Pi.add_apply,
      Pi.zero_apply, zero_add, Prod.fst_add, Prod.snd_add]
    push_cast
    suffices e : ∀ A B C D E S T : n → ℂ, (∀ j, A j + B j - C j = S j - T j + D j - E j) →
      ∑ j, A j + (q + ∑ j, B j - ∑ j, C j) - (∑ j, S j - ∑ j, T j + (q + ∑ j, D j - ∑ j,
        E j)) = 0 from
      e _ _ _ _ _ _ _ fun j => by
        simp only [add_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring
    intro A B C D E S T e
    have := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => e j
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at this
    linear_combination this
  let w : (Fin (2 * r) → n → ℤ) → n → Fin r := fun L j =>
    ⟨((-∑ i, L i j) % r).toNat, by
      have := Int.emod_lt_of_pos (-∑ i, L i j) (Int.natCast_pos.2 (Nat.pos_of_ne_zero hr))
      omega⟩
  have hw : ∀ L j, ((w L j : ℕ) : ℤ) = (-∑ i, L i j) % r := fun L j =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hr))
  let J : (Fin (2 * r) → n → ℤ) → (n → Fin r) × (Fin (2 * r) → n → ℤ) := fun L =>
    (w L, fun i j => L i j + (-∑ i, L i j) / r)
  have w527557 : ∀ L j, ∑ i, (J L).2 i j + (J L).1 j = r * ((-∑ i, L i j) / r) := fun L j => by
    simp only [J, hw, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    linear_combination Int.emod_add_mul_ediv (-∑ i, L i j) r
  have inj : Function.Injective J := fun L L' e => funext₂ fun i j => by
    have a := w527557 L j
    rw [e, w527557, mul_right_inj' (Int.natCast_ne_zero.2 hr)] at a
    have := congrFun₂ (congrArg Prod.snd e) i j
    simp only [J] at this
    omega
  let F : (n → Fin r) × (Fin (2 * r) → n → ℤ) → ℂ := fun t => ∑ b : n → Fin r,
    w244397 (∑ j, 2 * ((∑ i, t.2 i j + t.1 j : ℤ) : ℂ) / r * (b j : ℕ)) *
      G fun i j => t.2 i j + (t.1 j : ℕ) / r
  have tot : HasSum F (r ^ Fintype.card n * ∏ i, w498431 Ω (w940000 (a i - (r : ℚ)⁻¹ • ∑ j,
    a j))) := by
    refine (inj.hasSum_iff fun t ht => ?_).1 ?_
    · simp only [F, ← Finset.sum_mul, w627439 hr]
      rw [ite_eq_right fun H => ht ?_, zero_mul]
      choose u hu using H
      have s : ∀ j, -∑ i, (t.2 i j - u j) = t.1 j + r * u j := fun j => by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        linear_combination -hu j
      have lt : ∀ j, ((t.1 j : ℕ) : ℤ) < r := fun j => Int.ofNat_lt.2 (t.1 j).2
      refine ⟨fun i j => t.2 i j - u j, Prod.ext (funext fun j =>
        Fin.ext (Nat.cast_injective (R := ℤ) ?_))
        (funext₂ fun i j => ?_)⟩
      · refine (hw (fun i j => t.2 i j - u j) j).trans ?_
        rw [s, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (lt j)]
      · simp only [J]
        rw [s, Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.2 hr),
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (lt j), zero_add, sub_add_cancel]
    · refine (lhs.mul_left _).congr_fun fun L => ?_
      simp only [Function.comp_apply, F, ← Finset.sum_mul, w627439 hr]
      rw [ite_eq_left fun j => ⟨_, w527557 L j⟩]
      congr 2
      funext i j
      have := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv (-∑ i, L i j) r)
      rw [← hw] at this
      simp only [J, c, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      push_cast at this ⊢
      field_simp
      linear_combination this
  rw [Fintype.sum_prod_type]
  exact (tot.prod_fiberwise fun b₁ => hasSum_sum fun b₂ _ => rhs (b₁, b₂)).unique
    (hasSum_fintype _)

theorem w282979.v074346 {R k k' : Type} [CommRing R] [Field k] [Field k'] {f : R →+* k}
    (hf : Function.Injective f) (g : R →+* k') {r : ℕ} {e : ℚ → R} {θ : w882018 n → R} {c : k}
    (hc : c ≠ 0) (h : w282979 r (fun t => f (e t)) fun a => c * f (θ a)) :
    w282979 r (fun t => g (e t)) fun a => g (θ a) := by
  refine ⟨fun s t => ?_, ?_, fun a => ?_, fun a l hl => ?_, h.w833144.imp fun d hd a => ?_⟩
  · rw [← map_mul]
    exact congrArg g (hf ((h.add s t).trans (map_mul f _ _).symm))
  · rw [show e 1 = -1 from hf (h.one.trans (by simp)), map_neg, map_one]
  · exact congrArg g (hf (mul_left_cancel₀ hc (h.even a)))
  · rw [← map_mul]
    exact congrArg g (hf (mul_left_cancel₀ hc ((h.w443008 a l hl).trans (by rw [map_mul]; ring))))
  · have : (r : R) ^ Fintype.card n * ∏ i, θ (a i - (r : ℚ)⁻¹ • ∑ j, a j) =
        ∑ b, e (d b + w126535 (w560311 b) (∑ j, a j)) * ∏ i,
          θ (a i + w560311 b) :=
      hf (mul_left_cancel₀ (pow_ne_zero (2 * r) hc) (by
        have := hd a
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, mul_left_comm _ (c ^ _), ← Finset.mul_sum] at this
        simpa only [map_mul, map_pow, map_natCast, map_prod, map_sum] using this))
    simpa only [map_mul, map_pow, map_natCast, map_prod, map_sum] using congrArg g this

end w403962.w732699

section
open w403962.w864268 w403962.w393261 w403962.v227629
namespace w403962.w732699

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : w982096} {e : w456366 →+* ℂ} {B : w667230 M}
    {w : B.X ⟶ B.X}
  {j : w340506 (Fin g) →+ w765524 B (e.comp (algebraMap M w456366))} {σ : RingAut ℂ}

theorem w012640 {k : Type} [CommRing k] (A : Matrix (Fin g) (Fin g) k)
    (u v : Fin g → k) :
    A *ᵥ u ⬝ᵥ v = u ⬝ᵥ Aᵀ *ᵥ v := by
  rw [dotProduct_mulVec, vecMul_transpose]

theorem w502292 {m : ℕ} {r : ℂ} (F : Matrix (Fin g) (Fin g) ℂ)
    (A A' : Fin m → Matrix (Fin g) (Fin g) ℂ)
    (h : ∀ i u v, A i *ᵥ u ⬝ᵥ F *ᵥ v = u ⬝ᵥ F *ᵥ A' i *ᵥ v)
    (h' : ∀ v, ∑ i, A' i *ᵥ A' i *ᵥ v = (2 * r) • v) {u v : Fin m → Fin g → ℂ} {μ η : Fin g → ℂ}
    (hu : r • μ = ∑ i, A i *ᵥ u i) (w573381 : r • η = ∑ i, A' i *ᵥ v i) :
    ∑ i, (u i - A i *ᵥ μ) ⬝ᵥ F *ᵥ (v i - A' i *ᵥ η) = ∑ i, u i ⬝ᵥ F *ᵥ v i := by
  have e₁ : ∑ i, u i ⬝ᵥ F *ᵥ A' i *ᵥ η = r * μ ⬝ᵥ F *ᵥ η := by
    simp only [← h]
    rw [← sum_dotProduct, ← hu, smul_dotProduct, smul_eq_mul]
  have e₂ : ∑ i, A i *ᵥ μ ⬝ᵥ F *ᵥ v i = r * μ ⬝ᵥ F *ᵥ η := by
    simp only [h]
    rw [← dotProduct_sum, ← mulVec_sum, ← w573381, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have e₃ : ∑ i, A i *ᵥ μ ⬝ᵥ F *ᵥ A' i *ᵥ η = 2 * r * μ ⬝ᵥ F *ᵥ η := by
    simp only [h]
    rw [← dotProduct_sum, ← mulVec_sum, h', mulVec_smul, dotProduct_smul, smul_eq_mul]
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, Finset.sum_sub_distrib, e₁, e₂, e₃]
  ring

noncomputable def w796689 : (Fin g → ℚ) →+ Fin g → ℂ :=
  (Rat.castHom ℂ).toAddMonoidHom.compLeft _

def w422916 : (Fin g → ℤ) →+ Fin g → ℂ := (Int.castRingHom ℂ).toAddMonoidHom.compLeft _

private theorem w046454 (u : Fin g → ℚ) (i) : w796689 u i = u i := rfl

private theorem w671663 (u : Fin g → ℤ) (i) : w422916 u i = u i := rfl

theorem w773748 (A : Matrix (Fin g) (Fin g) ℤ) (u : Fin g → ℚ) :
    w796689 (A.map (↑) *ᵥ u) = A.map (↑) *ᵥ w796689 u := by
  funext i
  simp [w046454, mulVec, dotProduct]

theorem w799401 (A : Matrix (Fin g) (Fin g) ℤ) (u : Fin g → ℤ) :
    w422916 (A *ᵥ u) = A.map (↑) *ᵥ w422916 u := by
  funext i
  simp [w671663, mulVec, dotProduct]

theorem w281313 (h : w021954 Ω) {r m : ℕ} (hr : r ≠ 0) (S : Fin m →
    Matrix (Fin g) (Fin g) ℤ)
    (hS : ∑ i, S i * S i = (2 * r : ℤ) • 1)
    (w067924 : ∀ i, Ω * (S i).map (↑) = (S i)ᵀ.map (↑) * Ω) (a : Fin m →
      w882018 (Fin g)) (τ : w882018 (Fin g))
    (hτ : r • τ = ∑ i, w081463 (S i) (a i)) :
    r ^ Fintype.card (Fin g) * ∏ i, w498431 Ω (w940000 (a i - w081463 (S i) τ)) =
      ∑ b : v892385 (Fin g) r, w244397 (w126535 (w560311 b) (r • τ) : ℚ) * ∏ i,
        w498431 Ω (w940000 (a i + w081463 (S i) (w560311 b))) := by
  have := NeZero.mk hr
  have w575353 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  let A : Fin m → Matrix (Fin g) (Fin g) ℂ := fun i => (S i).map (↑)
  have w588642 : ∀ i, (S i)ᵀ.map (↑) = (A i)ᵀ := fun _ => rfl
  have w975141 : ∑ i, A i * A i = (2 * r : ℂ) • 1 := by
    have := congrArg (Int.castRingHom ℂ).mapMatrix hS
    rw [map_sum, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℂ] at this
    simp only [map_mul] at this
    exact_mod_cast this
  have s₁ : ∀ v, ∑ i, A i *ᵥ A i *ᵥ v = (2 * r : ℂ) • v := fun v => by
    simp only [mulVec_mulVec]
    rw [← sum_mulVec, w975141, smul_mulVec, one_mulVec]
  have s₂ : ∀ v, ∑ i, (A i)ᵀ *ᵥ (A i)ᵀ *ᵥ v = (2 * r : ℂ) • v := fun v => by
    simp only [mulVec_mulVec, ← transpose_mul]
    rw [← sum_mulVec, ← transpose_sum, w975141, transpose_smul, transpose_one, smul_mulVec, one_mulVec]
  have s₃ : ∀ v, ∑ i, S i *ᵥ S i *ᵥ v = (2 * r : ℤ) • v := fun v => by
    simp only [mulVec_mulVec]
    rw [← sum_mulVec, hS, smul_mulVec, one_mulVec]
  have w775305 : ∀ {u y x : Fin m → Fin g → ℂ} {μ η ξ : Fin g → ℂ}, (r : ℂ) • μ = ∑ i, A i *ᵥ u i →
      (r : ℂ) • η = ∑ i, (A i)ᵀ *ᵥ y i → (r : ℂ) • ξ = ∑ i, A i *ᵥ x i →
      ∑ i, w436902 Ω (u i - A i *ᵥ μ) (y i - (A i)ᵀ *ᵥ η) (x i - A i *ᵥ ξ) =
        ∑ i, w436902 Ω (u i) (y i) (x i) := fun hu hy hx => by
    have o₁ := w502292 Ω A A (fun i u v => by
      rw [w012640, mulVec_mulVec, mulVec_mulVec, w067924]; rfl) s₁ hu hu
    have o := fun {u μ} hu => w502292 1 A (fun i => (A i)ᵀ) (fun i u v => by
      rw [w012640, one_mulVec, one_mulVec]) s₂ (u := u) (μ := μ) hu hy
    simp only [one_mulVec] at o
    simp only [w436902, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, o₁,
      o hu, o hx]
  let x : Fin m → Fin g → ℂ := fun i => w796689 (a i).1
  let y : Fin m → Fin g → ℂ := fun i => w796689 (a i).2
  have hx : (r : ℂ) • w796689 τ.1 = ∑ i, A i *ᵥ x i := by
    have := congrArg (fun z => w796689 z.1) hτ
    simpa only [Prod.smul_fst, Prod.fst_sum, map_nsmul, map_sum, w081463, w773748,
      ← Nat.cast_smul_eq_nsmul ℂ] using this
  have hy : (r : ℂ) • w796689 τ.2 = ∑ i, (A i)ᵀ *ᵥ y i := by
    have := congrArg (fun z => w796689 z.2) hτ
    simp only [Prod.smul_snd, Prod.snd_sum, map_nsmul, map_sum, w081463, w773748,
      ← Nat.cast_smul_eq_nsmul ℂ] at this
    exact this
  let G : (Fin m → Fin g → ℂ) → ℂ := fun d => w244397 (∑ i, w436902 Ω (d i + x i) (y i) (x i))
  let W : (Fin m → Fin g → ℤ) → Fin g → ℤ := fun L => ∑ i, S i *ᵥ L i
  have hW : ∀ L, w422916 (W L) = ∑ i, A i *ᵥ w422916 (L i) := fun L => by
    simp only [W, map_sum, w799401, A]
  have pt : ∀ a : Fin m → w882018 (Fin g), HasSum (fun L : Fin m → Fin g → ℤ =>
      w244397 (∑ i, w436902 Ω (w422916 (L i) + w796689 (a i).1) (w796689 (a i).2)
        (w796689 (a i).1)))
      (∏ i, w498431 Ω (w940000 (a i))) := w395553 h
  have lhs : HasSum (fun L : Fin m → Fin g → ℤ =>
      G fun i => w422916 (L i) - A i *ᵥ (r : ℂ)⁻¹ • w422916 (W L))
      (∏ i, w498431 Ω (w940000 (a i - w081463 (S i) τ))) := by
    refine (pt fun i => a i - w081463 (S i) τ).congr_fun fun L => congrArg w244397 ?_
    rw [← w775305 (μ := w796689 τ.1 - (r : ℂ)⁻¹ • w422916 (W L)) ?_ hy hx]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Prod.fst_sub, Prod.snd_sub, map_sub, w081463, w773748,
        mulVec_sub]
      congr 1
      simp only [x, A]
      abel
    · simp only [mulVec_add, mulVec_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, s₁, ← hx,
        ← hW, smul_sub, smul_smul]
      rw [mul_inv_cancel₀ w575353, mul_assoc, mul_inv_cancel₀ w575353]
      module
  let β : (Fin g → Fin r) → Fin g → ℂ := fun b j => (b j : ℕ) / r
  have rhs : ∀ b : v892385 (Fin g) r, HasSum (fun K : Fin m → Fin g → ℤ =>
      w244397 (∑ j, 2 * ((W K j + b.1 j : ℤ) : ℂ) / r * (b.2 j : ℕ)) *
        G fun i => w422916 (K i) + A i *ᵥ β b.1)
      (w244397 (w126535 (w560311 b) (r • τ) : ℚ) * ∏ i,
        w498431 Ω (w940000 (a i + w081463 (S i) (w560311 b)))) := fun b => by
    refine ((pt fun i => a i + w081463 (S i) (w560311 b)).mul_left
      _).congr_fun fun K => ?_
    rw [← w928827, ← w928827]
    congr 1
    have b₁ : w796689 (w560311 b).1 = β b.1 :=
      funext fun j => by simp [w046454, w560311, β]
    have b₂ : w796689 (w560311 b).2 = β b.2 :=
      funext fun j => by simp [w046454, w560311, β]
    have c₁ : ∑ j, 2 * ((W K j + b.1 j : ℤ) : ℂ) / r * (b.2 j : ℕ) =
        2 * (w422916 (W K) ⬝ᵥ β b.2 + r * β b.1 ⬝ᵥ β b.2) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, β, w671663]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      field_simp
    have c₂ : ((w126535 (w560311 b) (r • τ) : ℚ) : ℂ) =
        r * β b.1 ⬝ᵥ w796689 τ.2 - r * w796689 τ.1 ⬝ᵥ β b.2 := by
      rw [← b₁, ← b₂]
      simp only [w126535, dotProduct, Finset.mul_sum, w046454, Prod.smul_fst,
        Prod.smul_snd,
        Pi.smul_apply]
      simp only [nsmul_eq_mul]
      push_cast
      congr 1 <;> exact Finset.sum_congr rfl fun j _ => by ring
    have e₁ : ∑ i, x i ⬝ᵥ (A i)ᵀ *ᵥ β b.2 = r * w796689 τ.1 ⬝ᵥ β b.2 := by
      simp only [← w012640]
      rw [← sum_dotProduct, ← hx, smul_dotProduct, smul_eq_mul]
    have e₂ : ∑ i, A i *ᵥ β b.1 ⬝ᵥ y i = r * β b.1 ⬝ᵥ w796689 τ.2 := by
      simp only [w012640]
      rw [← dotProduct_sum, ← hy, dotProduct_smul, smul_eq_mul]
    have e₃ : ∑ i, A i *ᵥ β b.1 ⬝ᵥ (A i)ᵀ *ᵥ β b.2 = 2 * r * β b.1 ⬝ᵥ β b.2 := by
      simp only [w012640]
      rw [← dotProduct_sum, s₂, dotProduct_smul, smul_eq_mul]
    have e₄ : ∑ i, w422916 (K i) ⬝ᵥ (A i)ᵀ *ᵥ β b.2 = w422916 (W K) ⬝ᵥ β b.2 := by
      simp only [← w012640]
      rw [← sum_dotProduct, ← hW]
    simp only [Prod.fst_add, Prod.snd_add, map_add, w081463, w773748, b₁, b₂, c₁,
      c₂, w588642]
    change _ = _ + ∑ i, w436902 Ω (w422916 (K i) + (x i + A i *ᵥ β b.1))
      (y i + (A i)ᵀ *ᵥ β b.2)
      (x i + A i *ᵥ β b.1)
    simp only [show ∀ i, w422916 (K i) + (x i + A i *ᵥ β b.1) = w422916
      (K i) + A i *ᵥ β b.1 + x i from
      fun i => by abel, w436902, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    generalize (∑ i : Fin m, (_ : Fin g → ℂ) ⬝ᵥ Ω *ᵥ _) = q
    simp only [add_dotProduct, dotProduct_add, ← Finset.mul_sum, Finset.sum_add_distrib,
      e₁, e₂, e₃, e₄]
    ring
  let w : (Fin m → Fin g → ℤ) → Fin g → Fin r := fun L j =>
    ⟨((-W L j) % r).toNat, by
      have := Int.emod_lt_of_pos (-W L j) (Int.natCast_pos.2 (Nat.pos_of_ne_zero hr))
      omega⟩
  have hw : ∀ L j, ((w L j : ℕ) : ℤ) = (-W L j) % r := fun L j =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hr))
  have w989068 : ∀ L v j, W (fun i => L i + S i *ᵥ v) j = W L j + 2 * r * v j := fun L v j => by
    simp only [W, mulVec_add, Finset.sum_add_distrib, s₃]
    rfl
  let J : (Fin m → Fin g → ℤ) → (Fin g → Fin r) × (Fin m → Fin g → ℤ) := fun L =>
    (w L, fun i => L i + S i *ᵥ fun j => (-W L j) / r)
  have w527557 : ∀ L j, W (J L).2 j + (J L).1 j = r * ((-W L j) / r) := fun L j => by
    simp only [J, hw, w989068]
    linear_combination Int.emod_add_mul_ediv (-W L j) r
  have inj : Function.Injective J := fun L L' e => funext fun i => by
    have a : (fun j => (-W L j) / r) = fun j => (-W L' j) / r := funext fun j => by
      have a := w527557 L j
      rw [e, w527557, mul_right_inj' (Int.natCast_ne_zero.2 hr)] at a
      exact a.symm
    have := congrFun (congrArg Prod.snd e) i
    simp only [J, a] at this
    exact add_right_cancel this
  let F : (Fin g → Fin r) × (Fin m → Fin g → ℤ) → ℂ := fun t => ∑ b : Fin g → Fin r,
    w244397 (∑ j, 2 * ((W t.2 j + t.1 j : ℤ) : ℂ) / r * (b j : ℕ)) *
      G fun i => w422916 (t.2 i) + A i *ᵥ β t.1
  have tot : HasSum F (r ^ Fintype.card (Fin g) * ∏ i,
    w498431 Ω (w940000 (a i - w081463 (S i) τ))) := by
    refine (inj.hasSum_iff fun t ht => ?_).1 ?_
    · simp only [F, ← Finset.sum_mul, w627439 hr]
      rw [ite_eq_right fun H => ht ?_, zero_mul]
      choose u hu using H
      have s : ∀ j, -W (fun i => t.2 i + S i *ᵥ (-u)) j = t.1 j + r * u j := fun j => by
        rw [w989068, Pi.neg_apply]
        linear_combination -hu j
      have lt : ∀ j, ((t.1 j : ℕ) : ℤ) < r := fun j => Int.ofNat_lt.2 (t.1 j).2
      refine ⟨fun i => t.2 i + S i *ᵥ (-u),
        Prod.ext (funext fun j => Fin.ext (Nat.cast_injective (R := ℤ) ?_)) (funext fun i => ?_)⟩
      · refine (hw _ j).trans ?_
        rw [s, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (lt j)]
      · have : (fun j => -W (fun i => t.2 i + S i *ᵥ (-u)) j / r) = u := funext fun j => by
          rw [s, Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.2 hr),
            Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (lt j), zero_add]
        simp only [J, this]
        rw [mulVec_neg, neg_add_cancel_right]
    · refine (lhs.mul_left _).congr_fun fun L => ?_
      simp only [Function.comp_apply, F, ← Finset.sum_mul, w627439 hr]
      rw [ite_eq_left fun j => ⟨_, w527557 L j⟩]
      congr 2
      funext i
      simp only [J, map_add, w799401]
      rw [add_assoc, ← mulVec_add, sub_eq_add_neg, ← mulVec_neg]
      congr 2
      funext j
      have := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv (-W L j) r)
      rw [← hw] at this
      simp only [β, w671663, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      push_cast at this ⊢
      field_simp
      linear_combination this
  rw [Fintype.sum_prod_type]
  exact (tot.prod_fiberwise fun b₁ => hasSum_sum fun b₂ _ => rhs (b₁, b₂)).unique
    (hasSum_fintype _)

theorem w384830 (a : w882018 (Fin g)) : w081463 1 a = a := by
  simp [w081463]

end w403962.w732699

end
