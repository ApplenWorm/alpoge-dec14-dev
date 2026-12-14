module
public import P.M14027
public import P.M35244

@[expose] public section

noncomputable section
namespace w439130.w056610.w142954
open w351061 NumberField MvPolynomial w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w564828

variable {G : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : w854558 g y x) (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, he⟩

private theorem w804391 (hP : w260337 g P T) : P.n ≤ g := by
  have h1 := Fintype.card_le_of_injective T fun a b h => hP.2.1.injective (congrArg P.x h)
  simp only [Fintype.card_fin] at h1
  obtain ⟨j, -⟩ := P.proper
  have h2 := hP.1
  have h3 := j.pos
  omega

theorem w940957 (hG : w767388 G) (hS : v074912.v602443 G) (hD : w798481.w360299 P T) {m k N : ℕ}
    {f : Fin N → P.K} (hf : w906782 g P T m k f) :
    (∀ i, w854558 (G^[6] g) (P.x ∘ T) (f i) ∧ w854558 (G^[6] g) (P.x ∘ T) (f i)⁻¹) ∧
    ∀ J : P.K, w854558 (G^[6] g) (P.x ∘ T) J → ∀ i b,
      w854558 (G^[8] g) (P.x ∘ T) (P.x b ^ k * J ^ m / f i) := by
  classical
  obtain ⟨w571516, w890316, -⟩ := hS
  obtain ⟨hP, w062960, hq⟩ := hf
  have hmono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun hij => hG.w324033 hij le_rfl
  have hs : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have hind : AlgebraicIndependent ℚ (P.x ∘ T) := hP.2.1
  let E := w198646 P T hind
  have hx : ∀ b, w854558 g (P.x ∘ T) (P.x b) := hP.2.2.1
  have up : ∀ {i j : ℕ} {a : P.K}, w854558 (G^[i] g) (P.x ∘ T) a → i ≤ j →
      w854558 (G^[j] g) (P.x ∘ T) a :=
    fun h hij => w968506 h (hmono hij)
  have mul : ∀ {i} {a b : P.K}, w854558 (G^[i] g) (P.x ∘ T) a → w854558 (G^[i] g) (P.x ∘ T) b →
      w854558 (G^[i + 1] g) (P.x ∘ T) (a * b) := fun ha hb => by
    rw [← hs]; exact (w571516 E _ _ _ ha hb).2.1
  have inv : ∀ {i} {a : P.K}, w854558 (G^[i] g) (P.x ∘ T) a →
      w854558 (G^[i + 1] g) (P.x ∘ T) a⁻¹ :=
    fun ha => by rw [← hs]; exact (w571516 E _ _ _ ha ha).2.2.2.1
  have hxi : ∀ i b, w854558 (G^[i] g) (P.x ∘ T) (P.x b) := fun i b =>
    up (i := 0) (hx b) (Nat.zero_le i)
  have zero : ∀ i, w854558 (G^[i + 1] g) (P.x ∘ T) (0 : P.K) := fun i => by
    have h := (w571516 E _ _ _ (hxi i 0) (hxi i 0)).2.2.2.2.2 0 (by simp)
    rw [hs, Int.cast_zero] at h
    exact h
  have det : ∀ {i} {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι P.K),
      Fintype.card ι ≤ G^[i] g → (∀ a b, w854558 (G^[i] g) (P.x ∘ T) (A a b)) →
      w854558 (G^[i + 1] g) (P.x ∘ T) A.det := fun A hc hA => by
    rw [← hs]; exact (w890316 E _ _).2 A hc hA
  have diag : ∀ (i : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → P.K),
      Fintype.card ι ≤ G^[i + 1] g →
      (∀ a, w854558 (G^[i + 1] g) (P.x ∘ T) (v a)) →
      w854558 (G^[i + 2] g) (P.x ∘ T) (Matrix.diagonal v).det := fun i _ _ _ v hc w573381 => by
    refine det (i := i + 1) _ hc fun a b => ?_
    rw [Matrix.diagonal_apply]
    split_ifs
    · exact w573381 a
    · exact zero i
  have w513829 : P.w965591 (P.x ∘ T) = (∏ i, P.x (T i))⁻¹ := w635253 hD
  have w632629 : P.w965591 (P.x ∘ T) ^ m ≠ 0 := by
    rw [w513829]
    exact pow_ne_zero _ (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => P.x_ne _))
  have w812727 : P.w965591 (P.x ∘ T) ^ m =
      (Matrix.diagonal fun p : Fin P.n × Fin m => (P.x (T p.1))⁻¹).det := by
    rw [Matrix.det_diagonal, Fintype.prod_prod_type, w513829]
    simp [Finset.prod_pow, Finset.prod_inv_distrib]
  have hJs : w854558 (G^[2] g) (P.x ∘ T) (P.w965591 (P.x ∘ T) ^ m) := by
    rw [w812727]
    refine diag 0 _ ?_ fun p => ?_
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact hG.v904578 (i := 0) (w804391 hP) (by simp; omega)
    · exact inv (i := 0) (hx _)
  have hf1 : ∀ i, w854558 (G^[3] g) (P.x ∘ T) (f i) := fun i => by
    have w751579 : w854558 (G^[1] g) (P.x ∘ T) (f i / P.w965591 (P.x ∘ T) ^ m) := by
      rw [Function.iterate_one]; exact (w890316 E g _).1 P.x _ hx (hq i)
    have h := mul (up w751579 (by norm_num)) hJs
    rwa [div_mul_cancel₀ _ w632629] at h
  have hf : ∀ i, w854558 (G^[6] g) (P.x ∘ T) (f i) ∧ w854558 (G^[6] g) (P.x ∘ T) (f i)⁻¹ :=
    fun i => ⟨up (hf1 i) (by norm_num), up (inv (hf1 i)) (by norm_num)⟩
  refine ⟨hf, fun J w358188 i b => ?_⟩
  have w728137 : P.x b ^ k * J ^ m / f i = (Matrix.diagonal (Sum.elim (fun _ : Fin k => P.x b)
      (Sum.elim (fun _ : Fin m => J) fun _ : Unit => (f i)⁻¹))).det := by
    rw [Matrix.det_diagonal, Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp [div_eq_mul_inv, mul_assoc]
  rw [w728137]
  refine up (diag 5 _ ?_ fun a => ?_) (by norm_num)
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    have := hG.w877084 (5 + 1) g
    omega
  · rcases a with a | a | a
    · exact hxi _ b
    · exact w358188
    · exact (hf i).2

theorem w956610 (hG : w767388 G) (hS : v074912.v602443 G) (hD : w798481.w360299 P T) {m k N t : ℕ}
    {f : Fin N → P.K} (hf : w906782 g P T m k f) (ht : t ≤ g) {u : Fin t → P.K}
    (hu : ∀ l, w913216 g P.x (u l)) :
    v686540 P T (G^[8] g) m k u f := by
  obtain ⟨hc, hr, hu', hj, w365541⟩ := w032657 hG hS hf.1 hD u hu
  obtain ⟨w114966, hquot⟩ := w940957 hG hS hD hf
  have up : ∀ {a : P.K}, w854558 (G^[6] g) (P.x ∘ T) a → w854558 (G^[8] g) (P.x ∘ T) a :=
    fun h => w968506 h (hG.w324033 (by norm_num) le_rfl)
  have hM : P.M ≤ g := by have := hf.1.1; omega
  exact {
    card := w462602 hG (w804391 hf.1) hM ht
    coord := fun b => ⟨up (hc b).1, up (hc b).2⟩
    ratio := fun i b => up (hr i b)
    unit := fun l => ⟨up (hu' l).1, up (hu' l).2⟩
    jac := fun I I' => ⟨up (hj I I').1, up (hj I I').2.1, up (hj I I').2.2⟩
    form := fun j b => ⟨up (w365541 j b).1, up (w365541 j b).2⟩
    sec := fun i => ⟨up (w114966 i).1, up (w114966 i).2⟩
    quot := fun I b i => hquot _ (hj I I).1 i b }

end w439130.w056610.w142954
