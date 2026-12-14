import P.M19499
import P.M99462
import P.M08025
import P.M94939
import P.M18476

noncomputable section

open Set

namespace w439130.v518328

open MvPolynomial V.w052580 w705092 w705092.Cone w705092.v746865 w213825
open w772194 (w685947)

theorem w597223 {K ι : Type} [Field K] [CharZero K] [Finite ι] {n : ℕ} (h : w555688) (A : w712604 ℚ K n)
    (model : Nonempty (v827334 ℚ K)) (t : ι → K) : ∃ (R : Subalgebra ℚ K) (U : w166840 (w703009 R) n),
      w126579 U A.v932159 A.D ∧ A.w077896 R ∧ ∀ i, t i ∈ R ∧ (t i)⁻¹ ∈ R := by
  let g : Fin A.M ⊕ (Fin 2 × Fin 2) ⊕ Fin A.N ⊕ (Fin A.N × Fin n) ⊕ ι → K := Sum.elim A.w
    (Sum.elim (fun p => ![0, 1] p.1 - ![0, 1] p.2) (Sum.elim A.w907786 (Sum.elim (fun p => A.z p.1 p.2) t)))
  obtain ⟨R, U, real, hg⟩ := h ℚ K _ n A.v932159 A.D (Sum.elim g fun i => (g i)⁻¹) model A.basis A.dual
  refine ⟨R, U, real, ⟨fun i => hg (.inl (.inl i)), fun i => ⟨?_, fun j => hg (.inr (.inr (.inl (i, j))))⟩, fun b =>
    ⟨hg (.inr (.inl (A.s b))), hg (.inl (.inr (.inr (.inl b)))), hg (.inr (.inr (.inr (.inl b)))),
      fun i => hg (.inr (.inr (.inr (.inr (.inl (b, i))))))⟩⟩,
    fun i => ⟨hg (.inl (.inr (.inr (.inr (.inr i))))), hg (.inr (.inr (.inr (.inr (.inr i)))))⟩⟩
  fin_cases i
  exacts [R.zero_mem, R.one_mem]

theorem w625894 (h : w486896) (atlas : w493140) (cocycles : w376658) (frame : w151349)
    (principal : w525041) (w150829 : w789266) (w641148 : w589155) (form : w781345) (w044104 : w568348) :
    v570895 := by
  rintro M r N m k B e X v hB ⟨j₀, ne⟩ ⟨s, q, s₀, q₀, sec⟩
  by_cases all : ∀ i, v i = 0
  · exact ⟨1, one_ne_zero, fun i O b a c d => (sec i O b a c d).imp fun u hu => ⟨hu.1, by simp [all], hu.2.2⟩⟩
  obtain ⟨i₀, hi₀⟩ := not_forall.1 all
  obtain ⟨L, ε, w069986⟩ : ∃ (L : ℕ) (ε : Fin L → Fin N × Fin r × Fin (M + 1)), Function.Surjective ε :=
    ⟨_, (Fintype.equivFin _).symm, Equiv.surjective _⟩
  choose η hη using w069986
  let P : v056680 X.K := ⟨L, ![fun l => v (ε l).1, fun _ => 1, fun l => X.x (ε l).2.2 ^ ∑ j, e j,
    fun l => X.w303964 B e (ε l).2.1 (ε l).2.2, fun l => X.x (ε l).2.2], 1⟩
  have w₀ : ∀ z, P.w 0 (η z) = v z.1 := fun z => show v (ε (η z)).1 = _ by rw [hη]
  have w₂ : ∀ z, P.w 2 (η z) = X.x z.2.2 ^ ∑ j, e j := fun z => show X.x (ε (η z)).2.2 ^ ∑ j, e j = _ by rw [hη]
  have w₃ : ∀ z, P.w 3 (η z) = X.w303964 B e z.2.1 z.2.2 := fun z =>
    show X.w303964 B e (ε (η z)).2.1 (ε (η z)).2.2 = _ by rw [hη]
  have w₄ : ∀ z, P.w 4 (η z) = X.x z.2.2 := fun z => show X.x (ε (η z)).2.2 = _ by rw [hη]
  have model : Nonempty (v827334 ℚ X.K) :=
    let Y := w933120.v908891 X.one X.top X.D hB ⟨j₀, ne⟩
    ⟨⟨M, Y.x, Y.x_zero, Y.x_ne, Y.w501751⟩⟩
  have trdeg : w502629 ℚ X.K X.n := ⟨_, X.basis⟩
  obtain ⟨A, a, l, w104601⟩ := atlas ℚ X.K X.n P model trdeg (fun i => ⟨η (i₀, j₀, 0), by
    fin_cases i
    exacts [(w₀ _).trans_ne hi₀, one_ne_zero, (w₂ _).trans_ne (by simp [X.one]),
      (w₃ _).trans_ne (by simpa [w379801.w303964, X.one] using ne), (w₄ _).trans_ne (by simp [X.one])]⟩) fun l O _ => by
    obtain ⟨b, hb, hx⟩ := X.w196662 O
    exact ⟨η (i₀, j₀, b), (X.w797469 hB O hb hx _ _).trans ((mul_le_of_le_one_left'
      ((O.valuation_le_one_iff _).2 (w713358 O hx _))).trans_eq (congrArg _ (w₂ (i₀, j₀, b)).symm))⟩
  obtain ⟨c, glue, w907786, lead⟩ := cocycles ℚ X.K X.n P A a l w104601
  obtain ⟨γ, γ₀, hγ⟩ := ((h.w107538 ℚ X.K X.n).2 A.D).2.2 X.D
  have hz := fun b i => (A.w667821 b).2.mem i
  have regular : ∀ b i, v i ^ s * q / (P.w 4 (l b 4) ^ (k * s) * (γ * w569275 A a b) ^ (m * s)) ∈ A.ring b := by
    intro b i
    obtain ⟨D, dual⟩ := (h.w107538 ℚ X.K X.n).1 (A.z b) (glue.2 b).2.1
    obtain ⟨δ, -, hδ⟩ := ((h.w107538 ℚ X.K X.n).2 D).2.2 A.D
    have eq : δ = A.w907786 b := by
      have h₁ := w998386 A.D fun i => (hz b i).2
      rw [hδ, mul_left_comm, w998386 D fun i => (hz b i).2,
        show (Matrix.of fun i j => D j (A.z b i)) = 1 from Matrix.ext fun i j => dual i j, Matrix.det_one, mul_one] at h₁
      exact h₁
    have mono := mul_mem (show _ ∈ A.ring b from (w104601 b).2.2.2)
      (show _ ∈ A.ring b from ((w104601 b).1 2).2 (η (i₀, j₀, (ε (l b 4)).2.2)))
    rw [w₂, div_div_eq_mul_div, div_mul_div_comm, mul_right_comm, mul_div_mul_right _ _ ((w104601 b).1 2).1] at mono
    rw [w569275, ← mul_div_assoc]
    exact (sec i).v509008 w044104 hB (A.ring b) (Subalgebra.fg_def.2 ⟨_, finite_range _, rfl⟩) (A.w667821 b).1
      (glue.2 b).2.2.1 (glue.2 b).2.1 (fun i => (hz b i).1) (A.w667821 b).2.span D dual
      (fun u => by rw [← w294797, hγ, hδ, eq, mul_assoc]) (a b) ((w104601 b).1 4).1
      (fun i => w₄ (i₀, j₀, i) ▸ ((w104601 b).1 4).2 _) ((w104601 b).1 3).1 mono
  let T : Fin X.n → Fin L := fun i => η (i₀, j₀, X.T i)
  have w788740 : v511422 A.D (P.w 4 ∘ T) ≠ 0 := (((h.w107538 ℚ X.K X.n).2 A.D).2.1 trdeg _).1
    ((funext fun i => w₄ (i₀, j₀, X.T i) : P.w 4 ∘ T = X.x ∘ X.T) ▸ X.basis)
  obtain ⟨R, U, real, w117456, ht⟩ := w597223 h.w207695 A model (ι := (Fin 5 × Fin L) ⊕ Fin A.N ⊕ Fin 2)
    (Sum.elim (fun p => P.w p.1 p.2) (Sum.elim (fun b => A.σ b ^ c * w569275 A a b)
      ![q / γ ^ (m * s), v511422 A.D (P.w 4 ∘ T)]))
  have hw : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R := fun i l => ht (.inl (i, l))
  obtain ⟨b₀, -⟩ := glue.1 ⊤ fun _ => trivial
  have w243037 : U.w618655 (target A P a U c m 1 0 k) := by
    refine ⟨s, s₀, ?_⟩
    have eq : (s : ℝ) • target A P a U c m 1 0 k = target A P a U c (m * s) s 0 (k * s) := by
      funext φ
      simp only [target, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [eq]
    refine w884202 A P a c _ s _ real w117456.1 hw (fun b => (ht (.inr (.inl b))).1) b₀ (ht (.inr (.inl b₀))).2
      (mul_ne_zero (pow_ne_zero _ (A.ne b₀)) (w907786 b₀).1) ((w₀ (i₀, j₀, 0)).trans_ne hi₀) rfl (q := q / γ ^ (m * s))
      (ht (.inr (.inr 0))).1 (ht (.inr (.inr 0))).2 (div_ne_zero q₀ (pow_ne_zero _ γ₀)) fun z O hO => ?_
    obtain ⟨b, hb⟩ := glue.1 O hO
    have σ₀ : A.σ b ≠ 0 := A.ne b
    have w644953 := (w907786 b).1
    have x₀ := ((w104601 b).1 4).1
    refine ⟨(b, l b 4), (w347846 O (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ σ₀) w644953))
      (pow_ne_zero _ x₀))).1 ?_⟩
    convert mul_mem (hb _ (regular b (ε z.1).1))
      (pow_mem (hb (A.w (A.o z.2) / A.σ b) (Algebra.subset_adjoin ⟨A.o z.2, rfl⟩)) (c * (m * s))) using 1
    rw [show P.w 0 z.1 = v (ε z.1).1 from rfl]
    simp only [mul_pow, div_pow, ← pow_mul]
    field_simp
  have w483221 := w533627 h principal w150829 ℚ X.K X.n c P A a l R U w104601 glue w907786 lead w117456 hw real one_pos
  obtain ⟨g, hg, g₀⟩ := w641148 X.n L (w703009 R) U (fun i => w703009.val (P.w 4 i)) T _ real.w023062
    (fun i => real.w998366 _ (hw 4 i).1) (h.projection ℚ X.K X.n R U A.v932159 (P.w 4 ∘ T) A.D real (fun i => (hw 4 _).1)
      w788740 (ht (.inr (.inr 1))).2).1 (w483221 m 1 k).1 w243037
  have eq : target A P a U c m 1 0 k + ((X.n : ℝ) + 1) • (fun φ => Real.log (1 + v728589 (fun i => w703009.val (P.w 4 i)) φ)) =
      target A P a U c m 1 0 (k + (X.n + 1)) := by
    funext φ
    have w573381 : (fun i => w703009.val (P.w 4 i) φ) = w703009.v821038 (P.w 4) φ := rfl
    simp only [target, v056680.w641148, w705092.v728589, w573381, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [eq] at hg
  obtain ⟨f, f₀, hf⟩ := form ℚ X.K X.n c P A a l R U w104601 glue w907786 lead w117456 hw real one_pos (m + 1) 1 0 _
    ⟨g, (w483221 m 1 _).2 hg, g₀⟩
  refine ⟨f * γ ^ (m + 1), mul_ne_zero f₀ (pow_ne_zero _ γ₀), fun i O b hO hb hx => ?_⟩
  obtain ⟨d, hd⟩ := glue.1 O hO.1
  obtain ⟨u, units, hu⟩ := frame ℚ X.K X.n (A.z d) (a d) A.D O fun i => ⟨hd _ (hz d i).1, (hz d i).2⟩
  replace hu : O.valuation (X.v542752 u) = O.valuation γ * O.valuation (w569275 A a d) := by
    rw [← w294797, hγ, map_mul, hu]
    rfl
  have u₀ : X.v542752 u ≠ 0 := (map_ne_zero O.valuation).1
    (hu ▸ mul_ne_zero ((map_ne_zero _).2 γ₀) ((map_ne_zero _).2 (w907786 d).1))
  have le := fun i => (w347846 O hb).1 (hx i)
  refine ⟨u, u₀, (w347846 O (mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ u₀))).2 ?_, fun ⟨j, hj⟩ => units ?_⟩
  · obtain ⟨l', hl'⟩ := hf O d hd _ (by simpa [X.one] using le 0) (fun p => le _) (η (i, j₀, 0)) (η (i, j₀, 0))
    rw [w₀, pow_one, pow_zero, mul_one, show P.w 1 l' = 1 from rfl, map_one, one_pow, one_mul] at hl'
    rw [← mul_assoc, map_mul, map_mul O.valuation (_ ^ _), map_pow, map_pow, map_pow, hu, mul_pow,
      mul_comm (O.valuation γ ^ _), ← mul_assoc]
    exact mul_le_mul' hl' le_rfl
  · have h₃ := (w347846 O ((w104601 d).1 3).1).1 (hd _ (((w104601 d).1 3).2 (η (i, j, b))))
    rw [w₃, X.w956339 hB O hb, hj, div_self hb, map_one, one_pow, one_mul, one_mul, map_pow] at h₃
    refine le_trans ?_ ((w347846 O (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hz d i).2)).1
      (hd _ (w104601 d).2.2.1))
    rw [map_div₀, one_le_div₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((w104601 d).1 2).1))]
    exact ((map_pow _ _ _).trans_le (pow_le_pow_left' (le _) _)).trans h₃

end w439130.v518328
