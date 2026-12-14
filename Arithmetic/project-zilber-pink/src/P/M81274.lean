import P.M83473
import P.M27646

set_option autoImplicit false
noncomputable section
namespace w581521.w418758.w167404
open Matrix w581521.L w260135
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : w063846} {y : w295602 D.n ℝ} {U : w508236 D.n} {Γ : Subring ℚ}

def w340883 {K : Type} (T : Matrix ι ι K) : ι × ι → K := fun p => T p.1 p.2
theorem w054785 {K : Type} [Field K] (A B T : Matrix ι ι K) : (A ⊗ₖ B) *ᵥ w340883 T = w340883 (A * T * Bᵀ) := funext fun p => by
  simp only [w340883, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem w650806 {K : Type} [Field K] (S T : Matrix ι ι K) : w340883 Sᵀ ⬝ᵥ w340883 T = (S * T).trace := by
  simp only [w340883, dotProduct, Fintype.sum_prod_type, trace, diag_apply, mul_apply, transpose_apply]
  rw [Finset.sum_comm]
theorem w325084 {K : Type} [Field K] {S T : Matrix ι ι K} (h : w340883 S = w340883 T) : S = T := Matrix.ext fun a b => congrFun h (a, b)
theorem w237795 {K : Type} [Field K] {Γ : Subring K} {c : K} {x : Matrix ι ι K} (a : c ∈ Γ) (h : x ∈ Γ.matrix) : c • x ∈ Γ.matrix :=
  fun i j => Γ.mul_mem a (h i j)
theorem w430380 {K : Type} [Field K] {Γ : Subring K} {x : Matrix ι ι K} {v : ι → K} (h : x ∈ Γ.matrix) (a : ∀ j, v j ∈ Γ) (j : ι) :
    (x *ᵥ v) j ∈ Γ := sum_mem fun k _ => Γ.mul_mem (h j k) (a k)
theorem w952027 (j k : ι) : (Pi.single j 1 : ι → ℚ) k ∈ Γ := by
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]

theorem v424999 {N : ℕ} (h : D.v699124 U N) (u : (N : ℚ)⁻¹ ∈ Γ) : ∃ p ∈ Γ.matrix, w071842 U p (w825663 D.L ℚ)⁻¹ := by
  choose b p q using fun j => h.2 (Pi.single j 1)
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  let P : w427199 D.n ℚ := of fun i j => (N : ℚ)⁻¹ * b j i
  have e : ∀ z, P *ᵥ z = ∑ j, z j • (N : ℚ)⁻¹ • w684624 (b j) := fun z => funext fun i => by
    simp [P, mulVec, dotProduct, w684624, mul_comm]
  have m : ∀ z, P *ᵥ z ∈ U := fun z => e z ▸ sum_mem fun j _ => U.smul_mem _ (U.smul_mem _ (p j))
  have a : ∀ x ∈ U, ∀ z, x ⬝ᵥ w825663 D.L ℚ *ᵥ P *ᵥ z = x ⬝ᵥ w825663 D.L ℚ *ᵥ z := fun x hx z => by
    rw [w198395, w198395 x, e, sum_dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := q j x hx
    rw [sub_dotProduct, sub_eq_zero, smul_dotProduct, show w684624 (Pi.single j 1) = Pi.single j 1 from
      funext fun i => by by_cases e : i = j <;> simp [w684624, e], single_dotProduct] at this
    rw [smul_dotProduct, smul_dotProduct, ← this]; simp [n]
  refine ⟨P, fun i j => Γ.mul_mem u (intCast_mem Γ _), m, fun x hx => sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero
    (w084195 D.mem) (funext fun i => ?_)), a, mul_nonsing_inv _ (w084195 D.mem).isUnit⟩
  have : Pi.single i 1 ⬝ᵥ w825663 D.L ℚ *ᵥ P *ᵥ x = Pi.single i 1 ⬝ᵥ w825663 D.L ℚ *ᵥ x := by
    rw [w198395, ← a _ (m x), w198395, a _ (m _), w198395, a _ hx, w198395]
  rw [single_dotProduct, single_dotProduct, one_mul, one_mul] at this
  rw [mulVec_sub, Pi.sub_apply, this, sub_self]; rfl

def v080706 {K : Type} [Field K] (A B : Matrix ι ι K) : Matrix (ι × ι) (ι × ι) K := A ⊗ₖ 1 - 1 ⊗ₖ Bᵀ
theorem w945616 {K : Type} [Field K] (A B T : Matrix ι ι K) : v080706 A B *ᵥ w340883 T = w340883 (A * T - T * B) := by
  rw [v080706, sub_mulVec, w054785, w054785]; simp; rfl
theorem w820941 {K : Type} [Field K] {A B : Matrix (ι × ι) (ι × ι) K} (h : ∀ T, A *ᵥ w340883 T = B *ᵥ w340883 T) : A = B :=
  toLin'.injective (LinearMap.ext fun v => h (of fun a b => v (a, b)))
theorem w804571 {K : Type} [Field K] (S T : Matrix ι ι K) : w340883 S - w340883 T = w340883 (S - T) := rfl
theorem w746994 {K : Type} [Field K] (A B : Matrix ι ι K) : (v080706 A B)ᵀ = v080706 Aᵀ Bᵀ := by
  rw [v080706, v080706, transpose_sub, ← kroneckerMap_transpose, ← kroneckerMap_transpose, transpose_one]

structure w765278 (y : w295602 D.n ℝ) (U : w508236 D.n) (Γ : Subring ℚ) (ρ : w295602 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ) : Prop where
  r : ∀ x ∈ U, ∀ z ∈ U, ρ (ad D.L ℚ x *ᵥ z) = ρ x * ρ z - ρ z * ρ x
  q : ∃ Q : Matrix ι ι ℝ, Q.PosDef ∧ ∀ x ∈ w398963 U, (w541791 ρ ℝ x)ᵀ * Q = -(Q * w541791 ρ ℝ (w178655 D.L y *ᵥ x))
  m : ∀ x ∈ U, (∀ j, x j ∈ Γ) → ρ x ∈ Γ.matrix

theorem w755921 (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (w924829 : F.w311857) (w485162 : F.w814132) (t : D.v970510 U y)
    {N : ℕ} (h : D.v699124 U N) (u : (N : ℚ)⁻¹ ∈ Γ) (k : (w825663 D.L ℚ)⁻¹ ∈ Γ.matrix)
    (u' : ∀ a : ℕ, a ≤ w591178 D.n (Fintype.card (ι × ι)) → (a : ℚ)⁻¹ ∈ Γ) {ρ₁ ρ₂ : w295602 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ}
    (r₁ : w765278 y U Γ ρ₁) (r₂ : w765278 y U Γ ρ₂) : ∃ π : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ, ∀ T, (T ∈ Γ.matrix → π T ∈ Γ.matrix) ∧
      (∀ x ∈ U, π T * ρ₁ x = ρ₂ x * π T) ∧ ∀ ψ, (∀ x ∈ U, ψ * ρ₂ x = ρ₁ x * ψ) → (ψ * π T).trace = (ψ * T).trace := by
  obtain ⟨p, p1, p2⟩ := v424999 h u
  obtain ⟨a, a1, a2⟩ := (w924829 D U y t.1).2.2.1
  obtain ⟨Q₁, w087246, w255098⟩ := r₁.q
  obtain ⟨Q₂, w105579, w344523⟩ := r₂.q
  let X : w295602 D.n ℚ →ₗ[ℚ] Matrix (ι × ι) (ι × ι) ℚ :=
    { toFun := fun x => v080706 (ρ₂ x) (ρ₁ x)
      map_add' := fun x z => by simp only [v080706, map_add, add_kronecker, kronecker_add, transpose_add]; abel
      map_smul' := fun c x => by
        simp only [v080706, map_smul, smul_kronecker, kronecker_smul, transpose_smul, smul_sub, RingHom.id_apply] }
  have w379932 : ∀ x, X x = v080706 (ρ₂ x) (ρ₁ x) := fun _ => rfl
  have w804753 : ∀ x, w541791 X ℝ x = v080706 (w541791 ρ₂ ℝ x) (w541791 ρ₁ ℝ x) := fun x => by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [w541791, Fintype.linearCombination_apply, Matrix.sum_apply, w379932, v080706, Matrix.smul_apply, map_apply,
      Matrix.sub_apply,
      kroneckerMap_apply, transpose_apply, one_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [mul_sub]
  have w790841 : ∀ x, (∀ j, x j ∈ Γ) → X (p *ᵥ x) ∈ Γ.matrix := fun x hx i j =>
    Γ.sub_mem (Γ.mul_mem (r₂.m _ (p2.m x) (w430380 p1 hx) _ _) (Γ.matrix.one_mem _ _))
      (Γ.mul_mem (Γ.matrix.one_mem _ _) (r₁.m _ (p2.m x) (w430380 p1 hx) _ _))
  obtain ⟨π, w553975, w358770, w716309⟩ := w780968 (X := X) fx t ((w485162 D U y).2 t).2.1 a1 (fun x e => by
      have := w796401.1 a2 x e
      rw [w605519, neg_eq_zero, w550753, sub_mulVec, sub_eq_zero] at this
      exact this.symm) p2 (fun x e z f => w820941 fun T => by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      simp only [w379932, w945616, w804571, r₁.r x e z f, r₂.r x e z f]
      congr 1; noncomm_ring) (w105579.kronecker w087246.inv) (fun x e => w820941 fun T => by
      have s : Q₁ᵀ = Q₁ := w087246.1
      have i : IsUnit Q₁.det := w087246.det_pos.ne'.isUnit
      have : Q₁⁻¹ * (w541791 ρ₁ ℝ x)ᵀ = -(w541791 ρ₁ ℝ (w178655 D.L y *ᵥ x) * Q₁⁻¹) := by
        rw [← mul_nonsing_inv_cancel_right _ (w541791 ρ₁ ℝ x)ᵀ i, w255098 x e, neg_mul, mul_neg, mul_assoc,
          nonsing_inv_mul_cancel_left _ _ i]
      rw [neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, w804753, w804753, w746994, w054785, w945616, w945616, w054785, transpose_nonsing_inv, s,
        mul_assoc _ Q₁⁻¹, this, ← mul_assoc, ← mul_assoc, w344523 x e]
      refine congrArg w340883 (a₂ := -_) ?_
      noncomm_ring) Γ u' fun j => ⟨w790841 _ (w952027 j), w790841 _ (w430380 k (w952027 j))⟩
  refine ⟨{ toFun := fun T => of fun a b => (π *ᵥ w340883 T) (a, b)
            map_add' := fun S T => w325084 (mulVec_add π (w340883 S) (w340883 T))
            map_smul' := fun c T => w325084 (mulVec_smul π c (w340883 T)) }, fun T => ⟨fun m a b => w430380 w553975 (fun j => m _ _) _,
    fun x e => (sub_eq_zero.1 (w325084 ((w945616 _ _ _).symm.trans ?_))).symm, fun ψ e => ?_⟩⟩
  · exact (mulVec_mulVec (w340883 T) (X x) π).trans (by rw [w358770 x e, zero_mulVec]; rfl)
  · refine (w650806 ψ _).symm.trans (((dotProduct_mulVec _ π (w340883 T)).trans ?_).trans (w650806 ψ T))
    rw [w716309 _ fun x f => by
      rw [← mulVec_transpose, w379932, w746994, w945616, ← transpose_mul, ← transpose_mul, e x f, sub_self]; rfl]

theorem v761929 {ρ : w295602 D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ} {i : Matrix ι ι ℚ} (w674330 : i * i = -1) (w399631 : ∀ x ∈ U, i * ρ x = ρ x * i)
    (w662402 : i ∈ Γ.matrix) (u : ((2 : ℕ) : ℚ)⁻¹ ∈ Γ) {B : Subalgebra ℚ (Matrix ι ι ℚ)}
    (hB : B = Subalgebra.centralizer ℚ (insert i (ρ '' U))) (n : ∀ a ∈ B, (∀ c ∈ B, (a * c).trace = 0) → a = 0)
    {π : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ} (p : ∀ T, (T ∈ Γ.matrix → π T ∈ Γ.matrix) ∧
      (∀ x ∈ U, π T * ρ x = ρ x * π T) ∧ ∀ ψ, (∀ x ∈ U, ψ * ρ x = ρ x * ψ) → (ψ * π T).trace = (ψ * T).trace) :
    ∃ b b' : ι × ι → Matrix ι ι ℚ, w015127 B.toSubmodule b b' ∧ ∀ j, b j ∈ Γ.matrix ∧ b' j ∈ Γ.matrix := by
  let E : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ := ((2 : ℕ) : ℚ)⁻¹ • (π - LinearMap.mulLeft ℚ i ∘ₗ LinearMap.mulRight ℚ i ∘ₗ π)
  have e0 : ∀ T, E T = ((2 : ℕ) : ℚ)⁻¹ • (π T - i * (π T * i)) := fun _ => rfl
  have e1 : ∀ T, E T ∈ B := fun T => B.smul_mem (x := π T - i * (π T * i)) (by
    rw [hB]
    rintro a (e | ⟨x, e, rfl⟩)
    · rw [e, mul_sub, sub_mul, ← mul_assoc, w674330, mul_assoc, mul_assoc, w674330]; noncomm_ring
    · rw [mul_sub, sub_mul, ← mul_assoc, ← w399631 x e, mul_assoc, mul_assoc, mul_assoc, w399631 x e, ← mul_assoc (π T),
        (p T).2.1 x e, mul_assoc]) _
  have w694113 : ∀ a ∈ B, ∀ T, (a * E T).trace = (a * T).trace := fun a o T => by
    rw [hB] at o
    have k := (p T).2.2 a fun x e => (o _ (.inr ⟨x, e, rfl⟩)).symm
    rw [e0, mul_smul_comm, trace_smul, mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_comm _ i, ← mul_assoc,
      ← o i (.inl rfl), ← mul_assoc, w674330, neg_one_mul, neg_mul, trace_neg, k, smul_eq_mul]
    push_cast; ring
  have w337609 : ∀ a b, E (single a b 1) ∈ Γ.matrix := fun a b => by
    have k := (p (single a b 1)).1 fun s t => by
      rw [single_apply]; split_ifs; exacts [Γ.one_mem, Γ.zero_mem]
    exact w237795 u (sub_mem k (mul_mem w662402 (mul_mem k w662402)))
  exact ⟨_, _, w279350 (A := B.toSubmodule) E e1 (fun a o => sub_eq_zero.1 (n _ (sub_mem (e1 a) o) fun c k => by
    rw [trace_mul_comm, mul_sub, trace_sub, w694113 c k, sub_self])) w694113, fun j => ⟨w337609 _ _, w337609 _ _⟩⟩

theorem v463997 {B : Subalgebra ℚ (Matrix ι ι ℚ)} {κ : Type} [Fintype κ] {b b' : κ → Matrix ι ι ℚ} (d : w015127 B.toSubmodule b b')
    {w : Matrix ι ι ℚ} (w187560 : w ∈ B) (w850106 : ∀ a ∈ B, a * w = w * a) (w392929 : w * ∑ j, b j * b' j = 1) (γ₁ γ₂ : (Matrix ι ι ℚ)ˣ)
    (S φ : Matrix ι ι ℚ) (f : φ = ∑ j, γ₂.1 * b j * γ₂⁻¹.1 * S * (γ₁.1 * (b' j * w) * γ₁⁻¹.1)) :
    (∀ a ∈ B, φ * (γ₁.1 * a * γ₁⁻¹.1) = γ₂.1 * a * γ₂⁻¹.1 * φ) ∧
      (∀ ψ, (∀ a ∈ B, ψ * (γ₂.1 * a * γ₂⁻¹.1) = γ₁.1 * a * γ₁⁻¹.1 * ψ) → (ψ * φ).trace = (ψ * S).trace) ∧
      ∀ x₁ x₂, S * x₁ = x₂ * S → (∀ a ∈ B, γ₁.1 * a * γ₁⁻¹.1 * x₁ = x₁ * (γ₁.1 * a * γ₁⁻¹.1)) →
        (∀ a ∈ B, γ₂.1 * a * γ₂⁻¹.1 * x₂ = x₂ * (γ₂.1 * a * γ₂⁻¹.1)) → φ * x₁ = x₂ * φ := by
  have f' : φ = γ₂.1 * ((∑ j, b j * (γ₂⁻¹.1 * S * γ₁.1) * b' j) * w) * γ₁⁻¹.1 := by
    simp only [f, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  refine ⟨fun a o => ?_, fun ψ k => ?_, fun x₁ x₂ q c₁ c₂ => ?_⟩
  · have k := d.w481399 o (γ₂⁻¹.1 * S * γ₁.1)
    generalize ∑ j, b j * (γ₂⁻¹.1 * S * γ₁.1) * b' j = R at k f'
    simp only [f', mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc a, k, ← mul_assoc w, ← w850106 a o]
    simp only [mul_assoc]
  · have s : ∀ a ∈ B, a * (γ₁⁻¹.1 * ψ * γ₂.1) = γ₁⁻¹.1 * ψ * γ₂.1 * a := fun a o => by
      have := congrArg (γ₁⁻¹.1 * · * γ₂.1) (k a o)
      simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] using this.symm
    have t := d.w730706 (γ₂⁻¹.1 * S * γ₁.1) (w * (γ₁⁻¹.1 * ψ * γ₂.1)) fun a o => by
      rw [← mul_assoc, w850106 a o, mul_assoc, s a o, mul_assoc w]
    generalize ∑ j, b j * (γ₂⁻¹.1 * S * γ₁.1) * b' j = R at t f'
    calc _ = (ψ * γ₂.1 * (R * (w * γ₁⁻¹.1))).trace := by simp only [f', mul_assoc]
      _ = (R * (w * (γ₁⁻¹.1 * ψ * γ₂.1))).trace := by rw [trace_mul_comm]; simp only [mul_assoc]
      _ = (γ₂⁻¹.1 * (S * ψ * γ₂.1)).trace := by
        rw [t, s w w187560, mul_assoc _ w, w392929, mul_one]; simp only [mul_assoc, Units.mul_inv_cancel_left]
      _ = _ := by rw [trace_mul_comm, Units.mul_inv_cancel_right, trace_mul_comm]
  · rw [f, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, c₁ _ (mul_mem (d.m' j).2 w187560), ← mul_assoc, mul_assoc _ S, q, ← mul_assoc _ x₂, c₂ _ (d.m' j).1]
    simp only [mul_assoc]

abbrev w447730 (l : ℕ) [Fact l.Prime] : Subring ℚ := (PadicInt.subring l).comap (Rat.castHom ℚ_[l])
theorem w368934 {l : ℕ} [Fact l.Prime] {a : ℕ} (h : ¬l ∣ a) : (a : ℚ)⁻¹ ∈ w447730 l := by
  show ‖(((a : ℚ)⁻¹ : ℚ) : ℚ_[l])‖ ≤ 1
  rw [Rat.cast_inv, Rat.cast_natCast, norm_inv, Padic.norm_natCast_eq_one_iff.2
    ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h), inv_one]
theorem w459611 (k : Matrix ι ι ℚ) (u : ∀ a ≤ ∑ p : ι × ι, (k p.1 p.2).den, (a : ℚ)⁻¹ ∈ Γ) : k ∈ Γ.matrix := fun a b => by
  rw [← Rat.num_div_den (k a b), div_eq_mul_inv]
  exact Γ.mul_mem (intCast_mem _ _) (u _ (Finset.single_le_sum (f := fun p : ι × ι => (k p.1 p.2).den)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (a, b))))

end w581521.w418758.w167404
