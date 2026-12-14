import P.M24643

set_option autoImplicit false
noncomputable section
namespace w581521.w441269
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : w719592 r} {s : Finset (w719592 r)} {col I : Finset (Fin r)} {i : Fin r}
variable {n : ℕ} {g : Fin n → Fin r} (w : w977970 A ϖ s col) (c : A.submatrix g g = CartanMatrix.A n)
include w c
theorem w478181 {η : Fin r → ℂ} (w512593 : ∀ i, η i ≠ 0) (m₀ : w719592 r) (x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (d : x.det = 1) :
    (∀ m ∈ s, v157470 A ϖ g m = {0} → v071449 A ϖ s g x * w139207 s g m = w139207 s g m * x) ∧
    (∀ C, w145145 (v817012 A ϖ s col (univ.image g)) C → C * v071449 A ϖ s g x = v071449 A ϖ s g x * C) ∧
    (∀ W : Submodule ℂ (w892880 s), (∀ X ∈ v817012 A ϖ s col (univ.image g), v568754 X W) → ∃ G', G' * v071449 A ϖ s g x = 1 ∧ w536022 W (v071449 A ϖ s g x) G') ∧
    ∀ y, yᵀ * (diagonal fun k => ∏ i, η i ^ (m₀ + w614456 g k) i) * x = (diagonal fun k => ∏ i, η i ^ (m₀ + w614456 g k) i) →
      (v071449 A ϖ s g y)ᵀ * (diagonal fun p : s => ∏ i, η i ^ p.1 i) * v071449 A ϖ s g x = diagonal fun p : s => ∏ i, η i ^ p.1 i := by
  have ad : ∀ u v : w719592 r, ∏ i, η i ^ (u + v) i = (∏ i, η i ^ u i) * ∏ i, η i ^ v i := fun u v => by
    simp only [Pi.add_apply, zpow_add₀ (w512593 _), prod_mul_distrib]
  have nz : ∀ u : w719592 r, ∏ i, η i ^ u i ≠ 0 := fun u => prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (w512593 i)
  revert x
  refine w529078 ?_ fun a b t x w085426 ⟨w674330, w399631, w514551, w532452⟩ => ?_
  · rw [w990885 w c]
    refine ⟨by simp, by simp, fun W _ => ⟨1, by simp [w536022]⟩, fun y e => ?_⟩
    rw [transpose_eq_one.1 ((isUnit_diagonal.2 (Pi.isUnit_iff.2 fun k => (nz _).isUnit)).mul_right_cancel
      ((mul_one _).symm.trans (e.trans (one_mul _).symm))), w990885 w c]
    simp
  have ne : a ≠ b := by rintro rfl; simp [v393366] at w085426
  obtain ⟨n1, w570428⟩ := w890721 (g := g) w w085426
  rw [w384479 w c w085426]
  refine ⟨fun m u e => ?_, fun C k => Commute.mul_right (w399631 C k) ((Commute.one_right C).add_right (Commute.smul_right (k _ n1) t)),
    fun W k => ?_, fun y e => ?_⟩
  · rw [Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, w375998 w c u e ne, ← Matrix.mul_assoc, ← w674330 m u e,
      Matrix.mul_assoc, transvection, Matrix.mul_add _ 1, Matrix.mul_one, ← Matrix.mul_smul, smul_single, smul_eq_mul, mul_one]
  · obtain ⟨G', g1, g2⟩ := w514551 W k
    refine ⟨_, ?_, g2.mul (w381272 (k _ n1) w570428 t)⟩
    rw [mul_assoc, ← mul_assoc G', g1, one_mul]
    simp [add_mul, mul_add, w570428]
  have k := w835834 (s := s) (g := g) (a := a) (b := b) (d := fun p => ∏ i, η i ^ p.1 i)
    (d' := (∏ i, η i ^ (w614456 g b - w614456 g a) i) • fun p => ∏ i, η i ^ p.1 i) fun p q e => by rw [e, ad, mul_comm]; rfl
  have k' : ∏ i, η i ^ (m₀ + w614456 g b) i = (∏ i, η i ^ (m₀ + w614456 g a) i) * ∏ i, η i ^ (w614456 g b - w614456 g a) i := by
    rw [← ad, add_add_sub_cancel]
  have z := nz (w614456 g b - w614456 g a)
  generalize ∏ i, η i ^ (w614456 g b - w614456 g a) i = κ at k k' z
  have := w532452 (y * transvection b a (t / κ)) (by
    have := congrArg (· * transvection a b (-t)) e
    simp only [mul_assoc, transvection_mul_transvection_same _ _ ne, add_neg_cancel, transvection_zero, mul_one] at this
    rw [transpose_mul, mul_assoc, mul_assoc, this]
    ext i j
    simp only [transvection, transpose_add, transpose_one, transpose_single, mul_add, add_mul, mul_one, one_mul, ← mul_assoc,
      single_mul_mul_single, diagonal_apply_ne _ ne.symm, Matrix.add_apply, mul_diagonal, diagonal_mul, single_apply]
    grind)
  rw [← mul_one y, ← transvection_zero b a, ← add_neg_cancel (t / κ), ← transvection_mul_transvection_same _ _ ne.symm,
    ← mul_assoc y, w384479 w c w085426.symm, transpose_mul, mul_assoc _ _ᵀ, mul_assoc, ← mul_assoc _ (v071449 A ϖ s g x), this]
  simp only [transpose_add, transpose_one, transpose_smul, w170330, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc,
    mul_smul_comm, ← mul_assoc, k, diagonal_smul]
  simp only [mul_assoc, w570428, mul_zero, smul_zero]
  match_scalars <;> field_simp <;> ring

omit w c
theorem v034202 : w600981 := by
  intro r A ϖ s col E η μ w hη _ I' π n g ⟨⟨c, _, w015617⟩, ⟨m₀, h₀, e₀, s₀⟩, sep, iso⟩ cn
  have w512593 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  have c₀ : v157470 A ϖ g m₀ = {0} := Finset.ext fun k => by
    have a := fun i => (s₀ i).symm.trans (w236289 w c h₀ i)
    have b := a ⟨0, by omega⟩
    induction k using Fin.induction with
    | zero => simp at b; grind
    | succ i ih => have := a i; simp at this ih ⊢; grind
  have o : ∀ m a b, w875373 I' (m + (w614456 g b - w614456 g a)) = w875373 I' m := fun m a b => w225935.trans (add_eq_left.2 (sum_eq_zero
    fun j u => w770147 j fun v => mem_compl.1 u (forall_mem_image (p := (· ∈ I')).2 (fun i _ => w015617 i) j v)))
  have o' : ∀ m k, w875373 I' (m + w614456 g k) = w875373 I' m := fun m k => by simpa [w947562] using o m 0 k
  let U' : Finset s := {p | Even (w875373 I' p.1 + π) ∧ #(v157470 A ϖ g p) = 1}
  have mU : ∀ p, p ∈ U' ↔ Even (w875373 I' p.1 + π) ∧ #(v157470 A ϖ g p) = 1 := by simp [U']
  have w685942 : ∀ p ∈ U', ∃ k, ∃ m ∈ s, (Even (w875373 I' m + π) ∧ v157470 A ϖ g m = {0}) ∧ v157470 A ϖ g p = {k} ∧ p.1 = m + w614456 g k := fun p u => by
    obtain ⟨k, e⟩ := card_eq_one.1 ((mU p).1 u).2
    exact ⟨k, _, (w323197 w c p.2 e 0).1, ⟨(o _ _ _).symm ▸ ((mU p).1 u).1, (w323197 w c p.2 e 0).2⟩, e, by simp [w947562]⟩
  have pB : ∀ m ∈ s, Even (w875373 I' m + π) → v157470 A ϖ g m = {0} → v424999 U' * w139207 s g m = w139207 s g m := fun m a b e => Matrix.ext fun p k => by
    rw [v424999, diagonal_mul, w139207, of_apply]
    by_cases q : p.1 = m + w614456 g k
    · rw [if_pos ((mU p).2 (by rw [q, o', (v381367 w c a e k).2]; exact ⟨b, rfl⟩)), one_mul]
    · rw [if_neg q, mul_zero]
  have w364621 : ∀ C, w145145 (v817012 A ϖ s col (univ.image g)) C → ∀ p q, C p q ≠ 0 → v157470 A ϖ g p = v157470 A ϖ g q := fun C k p q z =>
    w849160 fun i => (w.w743703 (k _ (w838024 (w.w093693 (mem_image_of_mem g (mem_univ i))).2)) z).1
  have w441057 : w145145 (v817012 A ϖ s col (univ.image g)) (v424999 U') := w071588 w fun a b ne => (w835834 fun p q e => by
    have := (w898987 w c p.2 ne).1 (e ▸ q.2)
    simp only [mU, e, o, w566976 w c p.2 ne (e ▸ q.2), card_insert_of_notMem (mt mem_of_mem_erase this.2), card_erase_add_one this.1]).symm
  let u : Fin (n + 1) → s := fun k => ⟨_, (v381367 w c h₀ c₀ k).1⟩
  have w283160 : ∀ x : w892880 s, x.submatrix u u = (w139207 s g m₀)ᵀ * x * w139207 s g m₀ := fun x => Matrix.ext fun a b =>
    ((w734432 w c h₀ c₀ _ a b).trans ((congrFun₂ (transpose_mul xᵀ _) a _).symm.trans (w734432 w c h₀ c₀ _ _ a))).symm
  refine ⟨U', ⟨fun p a => w744000.2 ((mU p).1 a).1, w441057, fun C k => w337623 fun p q z => ?_, fun X m z => ?_⟩, fun σ C k =>
    w337623 fun p q z => ?_, v071449 A ϖ s g (of fun a b => .X (u a, u b)), ?_⟩
  · have a := fun j m => (w.w743703 (k _ (w838024 (w.w093693 (i := j) m).2)) z).1
    have := sep _ p.2 _ q.2 a
    simp only [mU, w849160 fun i => a _ (w015617 i)]
    grind
  · refine (((w.w942729 cn).min (_ ⊓ LinearMap.ker (LinearMap.mulRight ℂ (v424999 U'))) inf_le_left fun Y a Z b => ⟨w.v056009 Y a Z b.1, ?_⟩).resolve_right
      fun e => ?_).le ⟨m, z⟩
    · show (Y * Z - Z * Y) * v424999 U' = 0
      rw [sub_mul, mul_assoc, mul_assoc, ← w441057 Y a, ← mul_assoc Z, show Z * v424999 U' = 0 from b.2, mul_zero, zero_mul, sub_zero]
    · have := congrFun₂ (e.ge (w838024 (w.w093693 (mem_image_of_mem g (mem_univ ⟨0, by omega⟩))).2)).2 ⟨m₀, h₀⟩ ⟨m₀, h₀⟩
      simp [w805358, v424999, mU, e₀, c₀, s₀ _] at this
  · simp only [v424999, mul_diagonal, diagonal_mul, mul_ne_zero_iff, ite_ne_right_iff] at z
    obtain ⟨⟨w456038, m, a1, a2, a3, w560602⟩, l, m', w747348, w583709, w462446, w810668⟩ := And.intro (w685942 p z.1.1.1) (w685942 q z.2.1)
    have st : ∀ m ∈ s, v157470 A ϖ g m = {0} → Std A ϖ g 0 m := fun m a e i => by simp [w236289 w c a, e]
    simp only [w560602, w810668, add_dotProduct, singleton_injective (a3.symm.trans ((w364621 C k p q z.1.2).trans w462446)),
      iso _ ⟨σ, rfl⟩ m a1 m' w747348 a2.1 w583709.1 (st m a1 a2.2) (st m' w747348 w583709.2)]
  intro G
  have w659517 : ∀ x, G x = v071449 A ϖ s g (x.submatrix u u) := fun x => Matrix.ext fun p q => by
    simp only [G, v071449, map_apply, of_apply]
    split_ifs
    · refine (w660983 (MvPolynomial.aeval (R := ℤ) fun i : s × s => x i.1 i.2).toRingHom _ _ _).trans ?_
      congr 1
      ext a b
      simp
    · exact map_zero _
  simp only [w659517]
  refine ⟨by rw [w283160, Matrix.mul_one, w469781 w c h₀ c₀, w990885 w c], fun x x1 w838305 w862646 w023185 => ?_⟩
  have w625762 : ∀ m ∈ s, Even (w875373 I' m + π) → v157470 A ϖ g m = {0} → x * w139207 s g m = w139207 s g m * x.submatrix u u := fun m a b e => by
    have t := congrArg transpose (pB _ h₀ e₀ c₀)
    rw [transpose_mul, v424999, diagonal_transpose] at t
    have := congrArg (· * w139207 s g m₀) (w838305 (w139207 s g m * (w139207 s g m₀)ᵀ) (w071588 w fun a' b' ne => by
      rw [← Matrix.mul_assoc, w375998 w c a e ne, Matrix.mul_assoc, ← w170330, ← transpose_mul, w375998 w c h₀ c₀ ne.symm, transpose_mul,
        transpose_single, Matrix.mul_assoc]))
    rw [← Matrix.mul_assoc (v424999 U'), pB m a b e, Matrix.mul_assoc (w139207 s g m), v424999, t] at this
    simpa only [w283160, Matrix.mul_assoc, w469781 w c h₀ c₀, Matrix.mul_one] using this.symm
  have d1 : (x.submatrix u u).det = 1 := by
    refine w023185 _ (Set.mem_of_eq_of_mem (det_eq_prod_roots_charpoly _) (multiset_prod_mem (S := Submonoid.closure _) _
      fun t a => Submonoid.subset_closure ?_)) ?_
    · obtain ⟨v, v0, v1⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ t).symm.trans (Polynomial.isRoot_of_mem_roots a))
      refine fun k => v0 ?_
      rw [← one_mulVec v, ← w469781 w c h₀ c₀, ← mulVec_mulVec, mulVec_injective_iff_isUnit.2 k (a₁ := w139207 s g m₀ *ᵥ v) (a₂ := 0) (by
        rw [mulVec_mulVec, Matrix.sub_mul, w625762 _ h₀ e₀ c₀, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
          smul_eq_mul_diagonal, ← Matrix.mul_sub, ← mulVec_mulVec, mulVec_zero]
        exact (congrArg _ v1).trans (mulVec_zero _)), mulVec_zero]
    let M := {p : s // Even (w875373 I' p.1 + π) ∧ v157470 A ϖ g p = {0}}
    let e : Fin (n + 1) × M → {p : s // Even (w875373 I' p.1 + π) ∧ #(v157470 A ϖ g p) = 1} := fun z => ⟨⟨_, (v381367 w c z.2.1.2 z.2.2.2 z.1).1⟩,
      (o' _ _).symm ▸ z.2.2.1, congrArg card (v381367 w c z.2.1.2 z.2.2.2 z.1).2⟩
    have w070244 : ∀ (a b : M) k l, a.1.1 + w614456 g k = b.1.1 + w614456 g l ↔ l = k ∧ a = b := fun a b k l => ⟨fun z => by
      obtain rfl := singleton_injective ((v381367 w c a.1.2 a.2.2 k).2.symm.trans ((congrArg _ z).trans (v381367 w c b.1.2 b.2.2 l).2))
      exact ⟨rfl, Subtype.ext (Subtype.ext (add_right_cancel z))⟩, fun z => by rw [z.1, z.2]⟩
    have w330657 : ∀ p q : s, ¬ (Even (w875373 I' q.1 + π) ∧ #(v157470 A ϖ g q) = 1) → x p q = (1 : w892880 s) p q := fun p q z => by
      have := congrFun₂ (x1.trans (one_mul _).symm) p q
      rwa [v424999, ← diagonal_one, diagonal_sub, mul_diagonal, mul_diagonal, if_neg (mt (mU q).1 z), sub_zero, mul_one, mul_one] at this
    rw [twoBlockTriangular_det' x _ fun p a q b => (w330657 p q b).trans (one_apply_ne fun z => b (z ▸ a)),
      show x.toSquareBlockProp (fun p : s => ¬ (Even (w875373 I' p.1 + π) ∧ #(v157470 A ϖ g p) = 1)) = 1 from Matrix.ext fun p q =>
        (w330657 _ _ q.2).trans (if_congr Subtype.ext_iff.symm rfl rfl), det_one,
      mul_one, ← det_submatrix_equiv_self (Equiv.ofBijective e ⟨fun a b z => have := (w070244 _ _ _ _).1 (congrArg (·.1.1) z)
        Prod.ext this.1.symm this.2, fun p => let ⟨k, m, a1, a2, _, w560602⟩ := w685942 _ ((mU _).2 p.2)
          ⟨(k, ⟨⟨m, a1⟩, a2⟩), Subtype.ext (Subtype.ext w560602.symm)⟩⟩)] at w862646
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨#(univ : Finset M), card_pos.2 ⟨⟨⟨m₀, h₀⟩, e₀, c₀⟩, mem_univ _⟩, ?_⟩
    rw [← prod_const, ← det_blockDiagonal fun _ : M => x.submatrix u u]
    refine (congrArg det (Matrix.ext fun a b => Eq.trans ?_ ((congrFun₂ (w625762 _ b.2.1.2 b.2.2.1 b.2.2.2) (e a).1 b.1).symm.trans
      (w734432 w c b.2.1.2 b.2.2.2 x _ b.1)))).trans w862646
    simp [mul_apply, w139207, e, w070244, ite_and, blockDiagonal_apply]
  obtain ⟨p1, p2, w042049, w182631⟩ := w478181 w c w512593 m₀ _ d1
  refine ⟨Matrix.ext fun p q => ?_, p2, w042049, fun y e => w182631 _ ?_⟩
  · rw [v424999, mul_diagonal, mul_diagonal]
    split_ifs with a
    · obtain ⟨k, m, a1, a2, -, w560602⟩ := w685942 q a
      rw [show q = ⟨_, (v381367 w c a1 a2.2 k).1⟩ from Subtype.ext w560602, ← w734432 w c a1 a2.2 x, ← w734432 w c a1 a2.2 (v071449 A ϖ s g _),
        p1 m a1 a2.2, w625762 m a1 a2.1 a2.2]
    · simp
  have hB : (w139207 s g m₀ * diagonal fun k => ∏ i, (η i : ℂ) ^ (m₀ + w614456 g k) i) = (diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) *
      w139207 s g m₀ := Matrix.ext fun p k => by
    simp only [mul_diagonal, diagonal_mul, w139207, of_apply]
    split_ifs with a <;> simp [*]
  rw [transpose_submatrix, w283160 yᵀ, Matrix.mul_assoc _ (w139207 s g m₀), hB, Matrix.mul_assoc, Matrix.mul_assoc _ (w139207 s g m₀),
    ← w625762 _ h₀ e₀ c₀, Matrix.mul_assoc, ← Matrix.mul_assoc yᵀ, ← Matrix.mul_assoc (yᵀ * _), e, ← hB, ← Matrix.mul_assoc,
    w469781 w c h₀ c₀, Matrix.one_mul]

end w581521.w441269
