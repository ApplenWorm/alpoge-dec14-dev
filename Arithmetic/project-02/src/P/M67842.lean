module
public import P.M32997
public import P.M35996
public import P.M06258
public import P.M88644
public import P.M24542
public import P.M96831
public import P.M37512
public import P.M62920

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v879065
namespace w990610
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.v262029.w374723.Field.v155653
open Fintype (card)

section Point
variable {K F : Type} [Field K] [Field F] (z : v294081 K F)

theorem v939105 {p q : K} (hp : p ∈ z.A) (hq : q ∈ z.A) : z.val (p * q) = z.val p * z.val q := by
  rw [w206751.w557432 z hp, w206751.w557432 z hq,
    w206751.w557432 z (z.A.mul_mem hp hq)]
  exact z.φ.map_mul ⟨p, hp⟩ ⟨q, hq⟩

theorem v511997 : z.val 1 = 1 := by
  rw [w206751.w557432 z z.A.one_mem]
  exact z.φ.map_one

theorem w642609 {p : K} (hp : p ∈ z.A) (hi : p⁻¹ ∈ z.A) (h : z.val p = 0) : p = 0 := by
  by_contra w713276
  have := v939105 z hp hi
  rw [mul_inv_cancel₀ w713276, v511997, h, zero_mul] at this
  exact one_ne_zero this

theorem v122144 {p : K} (hp : p ∈ z.A) (hi : p⁻¹ ∈ z.A) : z.val p⁻¹ = (z.val p)⁻¹ := by
  by_cases h0 : p = 0
  · subst h0
    have h0 : z.val (0 : K) = 0 := by
      rw [w206751.w557432 z z.A.zero_mem]
      exact z.φ.map_zero
    rw [inv_zero, h0, inv_zero]
  · have := v939105 z hp hi
    rw [mul_inv_cancel₀ h0, v511997] at this
    exact (eq_inv_of_mul_eq_one_right this.symm)


theorem v767216 : z.val 0 = 0 := by
  rw [w206751.w557432 z z.A.zero_mem]
  exact z.φ.map_zero

end Point

theorem w627024 {F B B' ι ι' : Type} [Field F] [NumberField F] (j : B → F) (u : B → ι → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B) (j' : B' → F) (u' : B' → ι' → F)
    (a' : InfinitePlace F → B') (b' : FinitePlace F → B') (ha : ∀ w, j (a w) = j' (a' w))
    (hb : ∀ w, j (b w) = j' (b' w)) (hu : ∀ w : FinitePlace F, (∃ i, w (u (b w) i) ≠ 1) ↔ ∃ i, w (u' (b' w) i) ≠ 1) :
    w449595 j u a b = w449595 j' u' a' b' := by
  unfold w449595
  congr 1
  · exact Finset.sum_congr rfl fun w _ => by rw [ha w]
  · refine finsum_congr fun w => ?_
    rw [hb w]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((hu w).1 h1) h2
    · exact absurd ((hu w).2 h2) h1
    · rfl


theorem w195268 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : v992012 e P) : v992012 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem w244170 {τ K : Type} [CommRing K] {y : τ → K} {p : K} {e e' : ℕ} (h : e ≤ e')
    (hp : w854558 e y p) : w854558 e' y p := by
  obtain ⟨P, hP0, hPb, hPe⟩ := hp
  exact ⟨P, hP0, w195268 h hPb, hPe⟩

theorem w552000 {F : Type} [Field F] [NumberField F] (p : F) : 0 ≤ ht p :=
  div_nonneg (Height.zero_le_logHeight₁ p) (Nat.cast_nonneg _)

def w171812 {ι : Type} (n : ℕ) (α : Fin n → ι) : MvPolynomial (ι ⊕ Unit) ℤ :=
  ∑ k : Fin n, X (.inl (α k)) * X (.inr ()) ^ (k : ℕ)

theorem w785812 {ι : Type} (n : ℕ) (α : Fin n → ι) : v992012 (n + n) (w171812 n α) := by
  obtain ⟨-, -, hX, -⟩ := w951798 (ι ⊕ Unit) (Fin n) 0 0 0 0
  have w220495 : ∀ k : Fin n, v992012 n (X (.inl (α k)) * X (.inr ()) ^ (k : ℕ) : MvPolynomial (ι ⊕ Unit) ℤ) := by
    intro k
    obtain ⟨-, -, -, -, -, -, -, w462571, -⟩ := w951798 (ι ⊕ Unit) (Fin n) 1 0 (X (.inr ())) 0
    obtain ⟨-, -, -, -, -, -, hmul, -⟩ :=
      w951798 (ι ⊕ Unit) (Fin n) 1 ((k : ℕ) * 1) (X (.inl (α k))) (X (.inr ()) ^ (k : ℕ))
    obtain ⟨hmono, -⟩ := w951798 (ι ⊕ Unit) (Fin n) (1 + (k : ℕ) * 1) n
      (X (.inl (α k)) * X (.inr ()) ^ (k : ℕ)) 0
    exact hmono (by have := k.2; omega) (hmul (hX _) (w462571 (hX _) k))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := w951798 (ι ⊕ Unit) (Fin n) n 0 0 0
  have := (hsum Finset.univ _ fun k _ => w220495 k).1
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem w130613 {ι F : Type} [Field F] [CharZero F] (P : Polynomial ℚ) (n : ℕ) (hn : P.natDegree < n)
    (α : Fin n → ι)
    (c : ι → F) (hc : ∀ k, c (α k) = (P.coeff k : F)) (t : F) :
    aeval (Sum.elim c fun _ : Unit => t) (w171812 n α) = Polynomial.aeval t P ∧
      aeval (Sum.elim c fun _ : Unit => t) (pderiv (.inr ()) (w171812 n α)) =
        Polynomial.aeval t (Polynomial.derivative P) := by
  constructor
  · rw [Polynomial.aeval_eq_sum_range' hn, ← Fin.sum_univ_eq_sum_range (fun i => P.coeff i • t ^ i)]
    simp [w171812, hc, Algebra.smul_def]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← Polynomial.derivative_map,
      Polynomial.derivative_eval, Polynomial.sum_over_range' _ (fun _ => by simp) n
        ((Polynomial.natDegree_map_le).trans_lt hn),
      ← Fin.sum_univ_eq_sum_range (fun i => (P.map (algebraMap ℚ F)).coeff i * (i : F) * t ^ (i - 1))]
    simp [w171812, hc, mul_assoc]

theorem w294624 {σ ι K F : Type} [Fintype σ] [DecidableEq σ] [Field K] [Field F] (z : v294081 K F)
    (x' : ι → K) (v' : σ → ι → K) (x : ι → F) (v : σ → ι → F) (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l)
    (hxi : ∀ l, (x' l)⁻¹ ∈ z.A) (w573381 : ∀ s l, v' s l ∈ z.A ∧ z.val (v' s l) = v s l) (I : σ → ι) :
    w015344 x' v' I ∈ z.A ∧ z.val (w015344 x' v' I) = w015344 x v I := by
  set W : σ × σ → K := fun p => v' p.1 (I p.2) / x' (I p.2)
  have hW : ∀ p, W p ∈ z.A ∧ z.val (W p) = v p.1 (I p.2) / x (I p.2) := fun p => by
    simp only [W, div_eq_mul_inv]
    refine ⟨z.A.mul_mem (w573381 _ _).1 (hxi _), ?_⟩
    rw [v939105 z (w573381 _ _).1 (hxi _), v122144 z (hx _).1 (hxi _), (w573381 _ _).2, (hx _).2]
  have h := w206751.w958761 z W _ hW
    (Matrix.of fun s t => (X (s, t) : MvPolynomial (σ × σ) ℤ)).det
  rw [w314936.w760376, w314936.w760376] at h
  simpa [w015344, W] using h

theorem w621913 (w703352 : Field.w116457) {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → K)
    (hzero' : ∀ i, aeval x' (ρ i) = 0) (hdet' : (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0)
    (hind : AlgebraicIndependent ℚ (x' ∘ .inl)) :
    ∃ (v' : σ → σ ⊕ ν → K) (w107538 : Basis (Fin (card σ)) (gen x') (Derivation ℚ (gen x') (gen x'))),
      v732650 ρ x' v' ∧ ∀ I : σ → σ ⊕ ν, algebraMap (gen x') K
        (w693344 w107538 (w256736.v243971 x' ∘ I ∘ (Fintype.equivFin σ).symm)) = w015344 x' v' I := by
  open w256736 in
  set ι : gen x' →+* K := algebraMap (gen x') K
  have hinj : Function.Injective ι := ι.injective
  set x₀ := v243971 x'
  have hcomp : ι ∘ x₀ = x' := w424186 x'
  have w000881 : ∀ p : MvPolynomial (σ ⊕ ν) ℤ, ι (aeval x₀ p) = aeval x' p := fun p => by
    rw [w104209, hcomp]
  have w579418 : ∀ i, aeval x₀ (ρ i) = 0 := fun i => hinj (by rw [w000881, hzero', map_zero])
  have w557112 : (Matrix.of fun i j => aeval x₀ (pderiv (.inr j) (ρ i))).det ≠ 0 := by
    intro h
    apply hdet'
    have := congrArg ι h
    rw [RingHom.map_det, map_zero] at this
    rw [← this]
    congr 1
    ext i j
    simp [w000881]
  have w835209 : AlgebraicIndependent ℚ (x₀ ∘ .inl) :=
    AlgebraicIndependent.of_comp (gen x').val (by exact hind)
  obtain ⟨w107538, w197245⟩ := w703352 σ ν (gen x') ρ x₀ (w908455 x') w579418 w557112 w835209
  obtain ⟨-, -, hδ, hsum⟩ := w197245
  refine ⟨fun s l => ι (w107538 s (x₀ l)), w107538.reindex (Fintype.equivFin σ), ⟨hzero', hdet', fun s t => ?_, fun s i => ?_⟩,
    fun I => ?_⟩
  · have h := hδ s t
    simp only at h ⊢
    rw [h]
    split_ifs <;> simp
  · have := congrArg ι (hsum s i)
    rw [map_zero, map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, w000881]
  · rw [w693344, RingHom.map_det, w015344, ← Matrix.det_submatrix_equiv_self (Fintype.equivFin σ).symm]
    congr 1
    ext a i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
      Basis.reindex_apply, Function.comp_apply, map_div₀]
    rfl

end w990610

open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.v262029.w374723.Field.v155653 w990610
open Fintype (card)

theorem w931174 : w211310 := by
  classical
  intro w696391 w694619 hMin w703352 G G₁ H G' w447083 w727006 w082438 w756927 w869244 w736958 g σ ν _ _ _ _ ρ hcard hρ F _ _ w795580 x v a b hT
    hS w110581 w246939 w677666
  obtain ⟨w831488, hGH, hL2⟩ := w447083
  have hG : w767388 G := w831488.1
  have hH : w767388 H := hL2.1
  have w182306 : ∀ k c, G^[k] c ≤ H^[k] c := fun k c =>
    hG.1.iterate_le_of_le (fun c => (hG.w324033 (i := 1) (j := 99) (by norm_num) le_rfl).trans
      ((w831488.2 c).trans (hGH c))) k c
  set g₀ := 2 * (g + 1) * (g + 1) with w810167
  have hg₀ : g₀ ≤ H^[3] g := by
    have h1 : g + 1 ≤ H^[1] g := hH.v269580 g
    have h2 : 2 ≤ H^[1] g := le_trans (by omega) (hH.w188650 g)
    exact hH.v904578 (hH.v904578 h2 h1) (hH.up h1 (by norm_num))
  have w076259 : H g₀ ≤ H^[4] g := hH.v073861 hg₀
  set S : ℝ := ∑ l, ht (x l) with w457018
  have w158879 : (H g₀ : ℝ) ≤ S :=
    le_trans (by exact_mod_cast (hH.up w076259 (by norm_num : 4 ≤ 99)).trans (hL2.2 g)) hS
  have hS1 : (1 : ℝ) ≤ S := le_trans (by exact_mod_cast (by have := hH.w188650 g₀; omega : 1 ≤ H g₀)) w158879
  have hxS : ∀ l, ht (x l) ≤ S := fun l =>
    Finset.single_le_sum (f := fun l => ht (x l)) (fun l _ => w552000 _) (Finset.mem_univ l)
  have w496416 : card σ ≤ g := by have := hcard; rw [Fintype.card_sum] at this; omega
  let ω : (σ ⊕ ν) × Fin (g + 1) → ℚ := fun t => (minpoly ℚ (x t.1)).coeff t.2
  have hτ : card ((σ ⊕ ν) × Fin (g + 1)) ≤ g₀ := by
    rw [Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul_right (g + 1) hcard
    nlinarith
  have hω : ∀ t, ht (ω t) ≤ g₀ * S := by
    intro t
    have h := hMin F (x t.1) t.2
    have hd : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast w795580
    have hx0 := w552000 (x t.1)
    have hxt := hxS t.1
    have w436955 : (g₀ : ℝ) = 2 * (g + 1) * (g + 1) := by push_cast [w810167]; ring
    have hgr : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    calc ht (ω t) ≤ finrank ℚ F * (ht (x t.1) + 1) := h
      _ ≤ g * (S + 1) := mul_le_mul hd (by linarith) (by linarith) hgr
      _ ≤ g * (2 * S) := mul_le_mul_of_nonneg_left (by linarith) hgr
      _ ≤ g₀ * S := by
        have h2 : (g : ℝ) * 2 ≤ 2 * (g + 1) * (g + 1) := by nlinarith
        rw [w436955]
        nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ S)]
  obtain ⟨X₀, w640087⟩ := w694619
  obtain ⟨X, -, g₁, ⟨α, hα, -⟩, w205802, hg₁, hX⟩ := w736958 X₀ g₀ S _ ω hτ hω (w640087 H g₀ S w158879)
  have w618864 : g ≤ g₁ := le_trans (by nlinarith) w205802
  have w269988 : g₁ ≤ H^[4] g := hg₁.trans w076259
  have hbound : ∀ k ≤ 95, G^[k] g₁ ≤ G' g := fun k hk =>
    (w182306 k g₁).trans ((hH.1.iterate k w269988).trans (by
      rw [← Function.iterate_add_apply]
      exact (hH.w324033 (by omega) le_rfl).trans (hL2.2 g)))
  have hXs : X.v074912 g₁ := hX.1
  have w982746 : ∀ l, (minpoly ℚ (x l)).natDegree < g + 1 := fun l =>
    (minpoly.natDegree_le (x l)).trans_lt (by omega)
  have hfx := fun l => w130613 (minpoly ℚ (x l)) (g + 1) (w982746 l) (fun k => α (l, k))
    (fun k => ((X.z.val (X.w k) : ℚ) : F)) (fun k => by rw [hα]) (x l)
  obtain ⟨K₁, _, _, _, 𝒯, x', z, w257393, hD, hx', w107972, hgen⟩ := w756927 X g₁ (σ ⊕ ν) F x
    (fun l => w171812 (g + 1) fun k => α (l, k)) hXs
    (fun l => w195268 (by nlinarith) (w785812 _ _))
    (fun l => ⟨(hfx l).1.trans (minpoly.aeval ℚ (x l)), by
      rw [(hfx l).2]
      exact Polynomial.Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable ℚ (x l))
        (minpoly.aeval ℚ (x l))⟩) (hcard.trans w618864)
  set g₂ := G^[3] g₁
  have w845670 : ∀ k, k ≤ 96 → X.w262278 G (G^[k] g₁) S := fun k hk =>
    w696391 G G₁ X g₁ (G^[k] g₁) k S hG (hG.w016201 k g₁) le_rfl
      (fun c _ => (hG.w324033 (by omega) le_rfl).trans (w831488.2 c)) hX
  have hX₂ : X.w262278 G g₂ S := w845670 3 (by norm_num)
  have w713276 : ¬ w536890 (G (G g₂)) (X.z.val ∘ X.y) := by
    obtain ⟨-, -, g', -, -, w358325⟩ := w845670 4 (by norm_num)
    exact fun h => w358325 (Or.inl h)
  have w319278 : w845992 (G g₂) (algebraMap X.K K₁ ∘ X.y) z :=
    (hgen (G g₂) (hG.w016201 4 g₁)).resolve_left w713276
  have w380773 : AlgebraicIndependent ℚ (algebraMap X.K K₁ ∘ X.y) :=
    hXs.indep.map' (f := (algebraMap X.K K₁).toRatAlgHom) (algebraMap X.K K₁).injective
  let E : w198150 := ⟨K₁, Fin X.m ⊕ Fin X.s, algebraMap X.K K₁ ∘ X.y, w380773⟩
  have w155328 : card E.τ ≤ g₁ := by have := hXs.card_le; change card (Fin X.m ⊕ Fin X.s) ≤ g₁; omega
  have hsx : ∀ l, w854558 (G g₁) E.y (x' l) := fun l => (hx' l).1
  have w301586 : ∀ l, w854558 (G (G g₁)) E.y (x' l)⁻¹ := fun l =>
    (w727006.1 E (G g₁) _ _ (hsx l) (hsx l)).2.2.2.1
  have w313712 : v992012 (G g₁) (1 : MvPolynomial (σ ⊕ ν) ℤ) := by
    have := (w951798 (σ ⊕ ν) Unit (G g₁) 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
    rwa [map_one] at this
  have hr : ∀ i, w854558 (G (G g₁)) E.y (aeval x' (ρ i)) := fun i =>
    (w727006.2.1 E (G g₁) (σ ⊕ ν)).1 x' _ hsx
      ⟨ρ i, 1, w195268 (w618864.trans (hG.w016201 1 g₁)) (hρ i), w313712, by simp, by simp⟩
  have hri : ∀ i, w854558 (G (G (G g₁))) E.y (aeval x' (ρ i))⁻¹ := fun i =>
    (w727006.1 E _ _ _ (hr i) (hr i)).2.2.2.1
  have hmem : ∀ (k : ℕ) (p : K₁), k ≤ 4 → w854558 (G^[k] g₁) E.y p → p ∈ z.A := fun k p hk hp =>
    w319278 p (w244170 (hG.w324033 (i := k) (j := 4) hk le_rfl) hp)
  have hxA : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l := fun l => ⟨hmem 1 _ (by norm_num) (hsx l), (hx' l).2⟩
  have w171864 : ∀ l, (x' l)⁻¹ ∈ z.A := fun l => hmem 2 _ (by norm_num) (w301586 l)
  have hzero' : ∀ i, aeval x' (ρ i) = 0 := fun i =>
    w642609 z (w206751.w958761 z x' x hxA (ρ i)).1 (hmem 3 _ (by norm_num) (hri i))
      (by rw [(w206751.w958761 z x' x hxA (ρ i)).2, hT.1 i])
  have hspec : w440010 x' x := fun p hp => by
    rw [← (w206751.w958761 z x' x hxA p).2, hp, v767216]
  have hdet' := w610986 σ ν K₁ F ρ x' x hspec hT.2.1
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · obtain ⟨P, hP0, hPb, hPx⟩ := w727006.2.2.1 E (G g₁) σ (x' ∘ .inl)
      ⟨w155328.trans (hG.w016201 1 g₁), w496416.trans (w618864.trans (hG.w016201 1 g₁)), fun l => hsx _⟩ hind
    refine ⟨P, hP0, w195268 (hbound 2 (by norm_num)) hPb, ?_⟩
    have := (w206751.w958761 z (x' ∘ .inl) (x ∘ .inl) (fun l => hxA _) P).2
    rw [hPx, v767216] at this
    exact this.symm
  exfalso
  obtain ⟨v', w107538, w867311, w463900⟩ := w621913 w703352 ρ x' hzero' hdet' hind
  obtain ⟨-, w008990, w602861⟩ := w082438 g₁ σ ν K₁ ρ x' v' (hcard.trans w618864) (fun i => w195268 w618864 (hρ i)) w867311
  have w401429 : ∀ s l, w854558 (G (G g₁)) E.y (v' s l) := fun s l =>
    (w727006.2.1 E (G g₁) (σ ⊕ ν)).1 x' _ hsx (w008990 s l)
  have hsj : ∀ I, w854558 (G (G g₁)) E.y (w015344 x' v' I) := fun I =>
    (w727006.2.1 E (G g₁) (σ ⊕ ν)).1 x' _ hsx (w602861 I)
  have w057364 : ∀ s l, v' s l ∈ z.A := fun s l => hmem 2 _ (by norm_num) (w401429 s l)
  have w920957 := w025412 w183879 σ ν K₁ F ρ z x' v' x v w867311 hT hxA w057364
  have w513829 := fun I => w294624 z x' v' x v hxA w171864 (fun s l => ⟨w057364 s l, w920957 s l⟩) I
  let B := {I : σ → σ ⊕ ν // w015344 x v I ≠ 0}
  let u : B → Fin (card σ) → gen x' := fun β => w256736.v243971 x' ∘ β.1 ∘ (Fintype.equivFin σ).symm
  have w382820 : card σ + card (σ ⊕ ν) + card B ≤ g₂ := by
    have hB : card B ≤ G^[1] g₁ := by
      refine (Fintype.card_subtype_le _).trans ?_
      rw [Fintype.card_fun]
      calc card (σ ⊕ ν) ^ card σ ≤ (g + 2) ^ (g + 2) :=
            (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
        _ ≤ G g := hG.2 g
        _ ≤ G g₁ := hG.1 w618864
    have h2 : card σ + card (σ ⊕ ν) ≤ G^[1] g₁ :=
      hG.v707039 (i := 0) (w496416.trans w618864) (hcard.trans w618864)
    exact hG.up (hG.v707039 h2 hB) (by norm_num)
  have hle : ∀ {k p}, k ≤ 3 → w854558 (G^[k] g₁) E.y p → w854558 g₂ E.y p := fun hk hp =>
    w244170 (hG.w324033 hk le_rfl) hp
  have hfr := w869244 X g₂ S K₁ 𝒯 (gen x') (σ ⊕ ν) (algebraMap (gen x') K₁) (w256736.v243971 x')
    (card σ) w107538 B u hX₂ w257393 hD (w256736.w908455 x') w382820
    (fun l => hle (k := 1) (by norm_num) (hsx l)) (fun β k => hle (k := 1) (by norm_num) (hsx _))
    (fun β => ⟨fun h0 => β.2 (by
        have h := (w513829 β.1).2
        rw [← w463900 β.1] at h
        change z.val (algebraMap (gen x') K₁ (w693344 w107538 (u β))) = _ at h
        rw [h0, map_zero, v767216] at h
        exact h.symm), by
      change w854558 g₂ E.y (algebraMap (gen x') K₁ (w693344 w107538 (w256736.v243971 x' ∘ β.1 ∘ _)))
      rw [w463900 β.1]
      exact hle (k := 2) (by norm_num) (hsj _)⟩)
    F z w319278 (fun y hy => (w107972 y hy).2) (fun w => ⟨a w, w110581 w⟩) (fun w => ⟨b w, w246939 w⟩)
  have heq : w449595 (w015344 x v) (fun I s => x (I s)) a b =
      w449595 (fun β => z.val (algebraMap (gen x') K₁ (w693344 w107538 (u β))))
        (fun β k => z.val (algebraMap (gen x') K₁ (u β k))) (fun w => ⟨a w, w110581 w⟩) (fun w => ⟨b w, w246939 w⟩) := by
    refine w627024 _ _ _ _ _ _ _ _ (fun w => ?_) (fun w => ?_) (fun w => ⟨fun ⟨i, hi⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩)
    · change _ = z.val (algebraMap (gen x') K₁ (w693344 w107538 (w256736.v243971 x' ∘ a w ∘ _)))
      rw [w463900, (w513829 _).2]
    · change _ = z.val (algebraMap (gen x') K₁ (w693344 w107538 (w256736.v243971 x' ∘ b w ∘ _)))
      rw [w463900, (w513829 _).2]
    · refine ⟨Fintype.equivFin σ i, ?_⟩
      change w (z.val (x' (b w ((Fintype.equivFin σ).symm (Fintype.equivFin σ i))))) ≠ 1
      rwa [Equiv.symm_apply_apply, (hx' _).2]
    · refine ⟨(Fintype.equivFin σ).symm k, ?_⟩
      change w (z.val (x' (b w ((Fintype.equivFin σ).symm k)))) ≠ 1 at hk
      rwa [(hx' _).2] at hk
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum : ∑ l, logHeight₁ (x l) = finrank ℚ F * S := by
    rw [w457018, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ht, mul_div_cancel₀ _ hd.ne']
  have hg₂ : (g : ℝ) ≤ g₂ := by exact_mod_cast w618864.trans (hG.w016201 3 g₁)
  have h1 : (1 : ℝ) / ((g₂ : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have w317364 : 0 ≤ (finrank ℚ F : ℝ) * S := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 w317364
  rw [heq, hsum] at w677666
  have h3 : (finrank ℚ F : ℝ) * (S / ((g₂ : ℝ) + 1)) = finrank ℚ F * S * (1 / ((g₂ : ℝ) + 1)) := by ring
  nlinarith

end w439130.V.w214750.v879065
