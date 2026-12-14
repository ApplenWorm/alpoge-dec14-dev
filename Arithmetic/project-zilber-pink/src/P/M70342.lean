import P.M70693
import P.M45508

set_option autoImplicit false
noncomputable section
namespace w581521.LT.R
open Matrix LieAlgebra Finset
attribute [-simp] zsmul_eq_mul
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {ω : κ → ι → ℤ} {x v : ι → ℤ} {ρ : (ι → ℤ) → Prop}

structure w536022 (A : Matrix ι ι ℤ) (ρ : (ι → ℤ) → Prop) : Prop where
  two : ∀ i, A i i = 2
  pos : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ A *ᵥ v
  iff : ∀ {v}, ρ v ↔ v ⬝ᵥ A *ᵥ v = 2
abbrev w229605 (ρ : (ι → ℤ) → Prop) (x : ι → ℤ) : Prop := ∀ v, ρ v → |v ⬝ᵥ x| ≤ 1
abbrev w534253 (O : (ι → ℤ) → Prop) (x : ι → ℤ) : Prop := ∀ m m', O m → O m' → (m - m') ⬝ᵥ x ≤ 1
omit [DecidableEq ι] [Fintype κ] in
theorem w775124 (w022064 : ∀ k, ω k ≠ 0 → ρ (ω k)) (ex : ∀ v, ρ v → ∃ k, ω k = v) : w988684 ω x ↔ w229605 ρ x :=
  ⟨fun h v r => let ⟨k, e⟩ := ex v r; e ▸ abs_le.2 (h k), fun h k => (eq_or_ne (ω k) 0).elim (fun z => by simp [z])
    fun z => abs_le.1 (h _ (w022064 k z))⟩
theorem w963056 {α : Type} (p : α → Prop) [DecidablePred p] (L : List α) : (L.map fun l => v777704 (p l)).sum = L.countP p := by
  induction L with
  | nil => rfl
  | cons a L i => by_cases h : p a <;> simp [v777704, h, add_comm] at i ⊢ <;> exact i
theorem w647299 {n d : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {L : List (List ℤ)} {g : ℤ} (t : w189047 M L g d) (e : ι ≃ Fin n)
    (h : w536022 (M.submatrix e e) ρ) (rc : ∀ P : (ι → ℤ) → Prop, (∀ i, P (Pi.single i 1)) →
      (∀ v i, P v → P (v - Pi.single i ((v ᵥ* M.submatrix e e) i))) → ∀ v, ρ v → P v) (w022064 : ∀ k, ω k ≠ 0 → ρ (ω k))
    (ex : ∀ v, ρ v → ∃ k, ω k = v) (inj : ∀ k k', ω k = ω k' → ω k ≠ 0 → k = k')
    (cd : #{k | ω k = 0} = n) (num : g = 24 ∧ d = 16 ∧ n + L.length = 78 ∨ g = 36 ∧ d = 27 ∧ n + L.length = 133) : w213904 ω g d := by
  have w410163 : ∀ u : Fin n → ℤ, (u ∘ e) ∘ e.symm = u := fun u => funext fun i => by simp
  have w302158 : ∀ u : ι → ℤ, w589363 n (List.ofFn (u ∘ e.symm)) ∘ e = u := fun u => funext fun i => by simp [w877276]
  have w951490 : ∀ (u : ι → ℤ) i, (u ᵥ* M.submatrix e e) i = ((u ∘ e.symm) ᵥ* M) (e i) := fun u i => by rw [submatrix_vecMul_equiv]; rfl
  have sg : ∀ i (c : ℤ), (Pi.single i c : ι → ℤ) ∘ e.symm = Pi.single (e i) c := fun i c => funext fun j => by
    simp [Pi.single_apply, e.symm_apply_eq]
  have a : ∀ v, ρ v → List.ofFn (v ∘ e.symm) ∈ L := rc _ (fun i => by rw [sg]; exact t.one _) fun v i m => by
      have := t.w785338 _ m (e i)
      rwa [w877276, ← w951490, ← sg] at this
  have b : ∀ l ∈ L, ∃ k, ω k ≠ 0 ∧ ω k = w589363 n l ∘ e := fun l m => by
    have q : (w589363 n l ∘ e) ⬝ᵥ M.submatrix e e *ᵥ (w589363 n l ∘ e) = 2 := by
      rw [submatrix_mulVec_equiv, w410163, comp_equiv_dotProduct_comp_equiv, (t.nd.2 l m).2]
    exact (ex _ (h.iff.2 q)).imp fun k a => ⟨fun z => by simp [← a, z] at q, a⟩
  have S : ∀ F : (ι → ℤ) → ℤ, ∑ k, F (ω k) = n * F 0 + (L.map fun l => F (w589363 n l ∘ e)).sum := fun F => by
    rw [← sum_filter_add_sum_filter_not _ fun k => ω k = 0, sum_congr rfl fun k m => congrArg F (mem_filter.1 m).2, sum_const, cd,
      nsmul_eq_mul, ← List.sum_toFinset _ t.nd.1]
    refine congrArg _ (sum_bij (fun k _ => List.ofFn (ω k ∘ e.symm)) (fun k m => List.mem_toFinset.2 (a _ (w022064 k (mem_filter.1 m).2)))
      (fun k m k' _ q => inj k k' (by rw [← w302158 (ω k), q, w302158]) (mem_filter.1 m).2) (fun l m => ?_) fun k _ => by rw [w302158])
    obtain ⟨k, p, q⟩ := b l (List.mem_toFinset.1 m)
    exact ⟨k, mem_filter.2 ⟨mem_univ _, p⟩, by rw [q, w410163, (t.nd.2 l (List.mem_toFinset.1 m)).1]⟩
  have K : ∀ v x, Q ω (M.submatrix e e *ᵥ v) x = g * v ⬝ᵥ x := fun v x => Eq.trans (b := (g • dotProductBilin ℤ ℤ) v x) (LinearMap.congr_fun₂ (LinearMap.ext_basis
    (B := Q ω ∘ₗ (M.submatrix e e).mulVecLin) (B' := g • dotProductBilin ℤ ℤ) (Pi.basisFun ℤ ι) (Pi.basisFun ℤ ι) fun i j => by
      refine (S fun u => u ⬝ᵥ (M.submatrix e e *ᵥ Pi.basisFun ℤ ι i) * u ⬝ᵥ Pi.basisFun ℤ ι j).trans ?_
      simp only [Pi.basisFun_apply, dotProduct_mulVec, dotProduct_single, mul_one, w951490, w410163, Function.comp_apply, t.w825663]
      simp [Pi.single_apply, eq_comm]) v x) (by simp)
  have w287158 : ∀ l x, v409239 l (List.ofFn (x ∘ e.symm)) = (w589363 n l ∘ e) ⬝ᵥ x := fun l x => by rw [w607615, dotProduct_comp_equiv_symm]
  refine ⟨fun k z => ⟨_, ⟨trivial, h.iff.1 (w022064 k z), fun x _ => by rw [K, K, h.iff.1 (w022064 k z)]; ring⟩, by
    rw [K, h.iff.1 (w022064 k z), mul_comm]⟩, fun k => (eq_or_ne (ω k) 0).elim (fun z => ⟨k, by simp [z]⟩)
    fun z => ex _ (h.iff.2 (by simpa [mulVec_neg] using h.iff.1 (w022064 k z))), fun x z m => ?_, ?_⟩
  · obtain q | q := t.min _ (w905996 (x ∘ e.symm) fun i => abs_le.1 (by
      simpa using (w775124 w022064 ex).1 m (Pi.single (e.symm i) 1) (h.iff.2 (by simpa using h.two (e.symm i))))) fun l a => by
      obtain ⟨k, -, q⟩ := b l a
      exact w287158 l x ▸ q ▸ m k
    · exact (z (by rw [← w302158 x, q, ← List.ofFn_const, w877276]; rfl)).elim
    rw [w361913, S fun u => v777704 (u ⬝ᵥ x = 1), ← q, ← w963056]
    simp only [w287158, zero_dotProduct]
    rw [show v777704 ((0 : ℤ) = 1) = 0 from if_neg zero_ne_one, mul_zero, zero_add]
  have := S fun _ => 1
  simp at this
  omega

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {M : Matrix ι σ ℤ} {u ξ : σ → ℤ}
omit [DecidableEq σ] in
theorem w466488 (h : ∀ i, |ξ i| ≤ 1) : |u ⬝ᵥ ξ| ≤ u ⬝ᵥ u := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
  have := Int.le_self_sq |u i|
  rw [abs_mul, ← abs_mul_abs_self]
  nlinarith [h i, abs_nonneg (u i)])
omit [DecidableEq σ] [DecidableEq ι] in
theorem w303403 (v : ι → ℤ) : v ⬝ᵥ (M * Mᵀ) *ᵥ v = (v ᵥ* M) ⬝ᵥ (v ᵥ* M) := by rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
variable {O : (ι → ℤ) → (ι → ℤ) → Prop} (w138154 : ∀ (P : (ι → ℤ) → Prop) ϖ m, O ϖ m → P 0 →
  (∀ m i, P m → P (m + Pi.single i ((ϖ - m ᵥ* (M * Mᵀ)) i))) → P m)
include w138154
omit [DecidableEq σ] in
theorem w619921 (two : ∀ i, (M * Mᵀ) i i = 2) {t : ℤ} {ϖ m : ι → ℤ} (h : M *ᵥ u = t • ϖ) (o : O ϖ m) :
    (u - t • m ᵥ* M) ⬝ᵥ (u - t • m ᵥ* M) = u ⬝ᵥ u := w138154 (fun m => (u - t • m ᵥ* M) ⬝ᵥ (u - t • m ᵥ* M) = u ⬝ᵥ u) ϖ m o (by simp)
  fun m i ih => by
    have e : M.row i ⬝ᵥ (u - t • m ᵥ* M) = t * (ϖ - m ᵥ* (M * Mᵀ)) i := by
      change (M *ᵥ _) i = _
      rw [mulVec_sub, mulVec_smul, h, ← vecMul_vecMul, vecMul_transpose, ← smul_sub]; rfl
    rw [add_vecMul, single_vecMul, smul_add, ← sub_sub, ← ih]
    generalize u - t • m ᵥ* M = y at e
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm y (M.row i), e,
      show M.row i ⬝ᵥ M.row i = 2 from two i]
    ring
theorem w338832 (h : w536022 (M * Mᵀ) ρ) (i₀ : σ)
    (w502884 : ∀ i j, (∃ v, v ᵥ* M = Pi.single i 1 + Pi.single j 1) ∧ ∃ v, v ᵥ* M = Pi.single i 1 - Pi.single j 1) [Nontrivial σ] :
    ∃ P : Matrix σ ι ℤ, (∀ x, M *ᵥ P *ᵥ x = (2 : ℤ) • x) ∧ (∀ u, (u ᵥ* P) ᵥ* M = (2 : ℤ) • u) ∧ 
      (M *ᵥ Pi.single i₀ 1 ≠ 0 ∧ w229605 ρ (M *ᵥ Pi.single i₀ 1)) ∧
      (∃ ϖ, (ϖ ≠ 0 ∧ w229605 ρ ϖ) ∧ ∀ x, w229605 ρ x → ¬ w534253 (O ϖ) x → ∀ i, P i ⬝ᵥ x ≠ 0) ∧ ∀ x, w229605 ρ x →
      (¬ w534253 (O (M *ᵥ Pi.single i₀ 1)) x → Even (P i₀ ⬝ᵥ x)) ∧
        (Even (P i₀ ⬝ᵥ x) → ∀ i, P i ⬝ᵥ x ≠ 0 → P *ᵥ x = Pi.single i (P i ⬝ᵥ x)) := by
  choose P p using fun i => (w502884 i i).1
  have p1 : ∀ u, (u ᵥ* of P) ᵥ* M = (2 : ℤ) • u := fun u => by
    rw [vecMul_vecMul, show of P * M = 1 + 1 from Matrix.ext fun i j => (congrFun (p i) j).trans (by
      simp [Pi.single_apply, one_apply, eq_comm]), vecMul_add, vecMul_one, two_smul]
  have w287158 : ∀ v x, (v ᵥ* M) ⬝ᵥ of P *ᵥ x = 2 * v ⬝ᵥ x := fun v x => by
    rw [dotProduct_mulVec, sub_eq_zero.1 (by_contra fun z : ¬ (v ᵥ* M) ᵥ* of P - (2 : ℤ) • v = 0 => (h.pos _ z).ne' (by
      rw [w303403, sub_vecMul, p1, smul_vecMul, sub_self, zero_dotProduct])), smul_dotProduct, smul_eq_mul]
  have w383109 : ∀ (t : ℤ) u ϖ, M *ᵥ u = t • ϖ → u i₀ ≠ 0 → (∀ y c, y ⬝ᵥ y = 2 → y ⬝ᵥ u = t * c → |c| ≤ 1) → (ϖ ≠ 0 ∧ w229605 ρ ϖ) :=
    fun t u ϖ a b c => ⟨fun z => b (by simpa [a, z, p] using (dotProduct_mulVec (P i₀) M u).symm), fun v r => c (v ᵥ* M) _
      ((w303403 v).symm.trans (h.iff.1 r)) (by rw [← dotProduct_mulVec, a, dotProduct_smul, smul_eq_mul])⟩
  have w236842 : ∀ x, w229605 ρ x → ∀ i j, i ≠ j → (∃ a, |a| ≤ 1 ∧ P i ⬝ᵥ x + P j ⬝ᵥ x = 2 * a) ∧
      ∃ a, |a| ≤ 1 ∧ P i ⬝ᵥ x - P j ⬝ᵥ x = 2 * a := fun x m i j d => by
    obtain ⟨⟨v, a⟩, w, b⟩ := w502884 i j
    exact ⟨⟨_, m v (h.iff.2 (by simp [w303403, a, d, d.symm])), by simpa [a] using! w287158 v x⟩,
      _, m w (h.iff.2 (by simp [w303403, b, d, d.symm])), by simpa [b] using! w287158 w x⟩
  have w747348 : ∀ x, w229605 ρ x → ∀ i, |P i ⬝ᵥ x| ≤ 2 ∧ (Even (P i ⬝ᵥ x) ↔ Even (P i₀ ⬝ᵥ x)) := fun x m i => by
    obtain ⟨j, d⟩ := exists_ne i
    obtain ⟨⟨a, a1, a2⟩, b, w747348, w583709⟩ := w236842 x m j i d
    refine ⟨by rw [abs_le] at *; omega, (eq_or_ne i i₀).elim (· ▸ Iff.rfl) fun d => ?_⟩
    obtain ⟨⟨a, -, a2⟩, -⟩ := w236842 x m _ _ d
    simp only [Int.even_iff]
    omega
  have w583709 : ∀ x, w229605 ρ x → Even (P i₀ ⬝ᵥ x) → ∀ i, P i ⬝ᵥ x ≠ 0 → of P *ᵥ x = Pi.single i (P i ⬝ᵥ x) :=
    fun x m e i z => funext fun j => by
    rcases eq_or_ne j i with rfl | d
    · rw [Pi.single_eq_same]; rfl
    obtain ⟨⟨a, a1, a2⟩, b, w277002, w583709⟩ := w236842 x m j i d
    have := Int.even_iff.1 ((w747348 x m i).2.2 e)
    rw [Pi.single_eq_of_ne d, abs_le] at *
    exact (by omega : P j ⬝ᵥ x = 0)
  have w731930 : ∀ (t : ℤ) u ϖ x, 0 < t → (∀ m, O ϖ m → |(u - t • m ᵥ* M) ⬝ᵥ of P *ᵥ x| ≤ t) → w534253 (O ϖ) x :=
    fun t u ϖ x l a m m' o o' => by
    have p := abs_le.1 (a m o)
    have q := abs_le.1 (a m' o')
    rw [sub_dotProduct, smul_dotProduct, w287158, smul_eq_mul] at p q
    rw [sub_dotProduct]
    nlinarith
  choose ϖ s using fun a => show Even (∑ i, M a i * (M a i - 1)) from even_sum _ fun i _ => Int.even_mul_pred_self _
  have s1 : M *ᵥ 1 = (2 : ℤ) • (1 - ϖ) := funext fun a => by
    have := s a
    have t : ∑ i, M a i * M a i = 2 := h.two a
    simp only [mul_sub, sum_sub_distrib, t] at this
    exact (by omega : ∑ i, M a i * 1 = 2 * (1 - ϖ a))
  refine ⟨of P, fun x => funext fun a => by simpa [-mulVec_mulVec] using! w287158 (Pi.single a 1) x, p1, w383109 1 _ _ (one_smul _ _).symm (by simp) fun y c a b => ?_,
    ⟨_, w383109 2 _ _ s1 one_ne_zero fun y c a b => ?_, fun x m n i z => n (w731930 2 1 _ x two_pos fun k o => ?_)⟩,
    fun x m => ⟨fun n => by_contra fun e => n (w731930 1 (Pi.single i₀ 1) _ x one_pos fun k o => (w466488 fun i => ?_).trans_eq
      ((w619921 w138154 h.two (one_smul _ _).symm o).trans (by simp))), w583709 x m⟩⟩
  · have := (single_le_sum (f := fun i => y i * y i) (fun _ _ => mul_self_nonneg _) (mem_univ i₀)).trans_eq a
    rw [show y i₀ = c by simpa using b] at this
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · have := w466488 (u := y) (ξ := 1) fun _ => le_rfl
    rw [a, b, abs_le] at this
    rw [abs_le]; omega
  · rcases eq_or_ne (of P *ᵥ x) 0 with q | q
    · simp [q]
    obtain ⟨j, q⟩ := Function.ne_iff.1 q
    have := (sum_eq_sum_iff_of_le (f := fun i => (1 : σ → ℤ) i * (1 : σ → ℤ) i) fun i _ => Int.add_one_le_of_lt (mul_self_pos.2
      (by omega : 1 - 2 * (k ᵥ* M) i ≠ 0))).1 (w619921 w138154 h.two s1 o).symm j (mem_univ _)
    rw [w583709 x m ((w747348 x m i).2.1 (z ▸ Even.zero)) j q, dotProduct_single, abs_mul,
      show |(1 - (2 : ℤ) • k ᵥ* M) j| = 1 from abs_eq_abs.2 (mul_self_eq_one_iff.1 this.symm), one_mul]
    exact (w747348 x m j).1
  have := w747348 x m i
  change ¬ Even (P i₀ ⬝ᵥ x) at e
  simp only [Int.even_iff, abs_le, e, iff_false] at this ⊢
  exact (by omega : -1 ≤ P i ⬝ᵥ x ∧ P i ⬝ᵥ x ≤ 1)
end

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] {H 𝔥 : LieSubalgebra ℂ 𝔤}
theorem w103184 (b : Basis ι H) (B : Module.Basis κ ℂ 𝔤) (w648953 : ∀ (x : H) j, ⁅x.1, B j⁆ = (∑ k, ω j k * b.baseSupp k x) • B j)
    (tor : ∀ k, ω k = 0 → B k ∈ H) (inj : ∀ k k', ω k = ω k' → ω k ≠ 0 → k = k') (w453116 : ∀ i, ∃ k, ω k = Pi.single i 1)
    (ex : ∀ ν : ι → ℂ, ∃ x : H, ∀ i, b.baseSupp i x = ν i) (un : ∀ x : H, (∀ i, b.baseSupp i x = 0) → x = 0) :
    ∃ R : w816339 H ι κ, R.ω = ω ∧ ∀ (x : H) (p : ι → ℤ), (∀ i, b.baseSupp i x = p i) → R.w337609 p = x := by
  have : IsAddTorsionFree 𝔤 := .of_isTorsionFree ℂ 𝔤
  choose α e using fun i => LinearMap.exists_extend (p := H.toSubmodule) (b.baseSupp i)
  replace e : ∀ i (x : H), α i x = b.baseSupp i x := fun i x => LinearMap.congr_fun (e i) x
  choose t p using fun i => ex (Pi.single i 1)
  have q : ∀ y i, b.baseSupp i (Fintype.linearCombination ℂ t y) = y i := fun y i => by
    simp [Fintype.linearCombination_apply, p, Pi.single_apply]
  have u : ∀ (x : H) y, (∀ i, b.baseSupp i x = y i) → (Fintype.linearCombination ℂ t y).1 = x := fun x y a =>
    congrArg Subtype.val (sub_eq_zero.1 (un _ fun i => by rw [map_sub, q, a, sub_self]))
  have s : ∀ v (x : H), Fintype.linearCombination ℤ α v x = ∑ k, v k * b.baseSupp k x := fun v x => by
    simp [Fintype.linearCombination_apply, e, zsmul_eq_mul]
  have := b.isLieAbelian_cartan
  exact ⟨⟨(Fintype.linearCombination ℤ α).toAddMonoidHom, H.toSubmodule.subtype ∘ₗ Fintype.linearCombination ℂ t, B, ω,
    fun x => ⟨fun m => ⟨_, u ⟨x, m⟩ _ fun _ => rfl⟩, fun ⟨_, a⟩ => a ▸ Subtype.prop _⟩, fun v y => (s v _).trans (by simp only [q]),
    fun k x m => (w648953 ⟨x, m⟩ k).trans (congrArg (· • _) (s _ ⟨x, m⟩).symm),
    fun x m y n => congrArg Subtype.val (trivial_lie_zero H H ⟨x, m⟩ ⟨y, n⟩), tor, inj, w453116⟩, rfl,
    fun x p a => u x _ a⟩

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {M : Matrix ι σ ℤ} {P : Matrix σ ι ℤ} {R : w816339 H ι κ} {i₀ : σ}
  (p1 : ∀ x, M *ᵥ P *ᵥ x = (2 : ℤ) • x)
include p1
attribute [local instance 100] LieRing.ofAssociativeRing in
theorem w484690 (p2 : ∀ u, (u ᵥ* P) ᵥ* M = (2 : ℤ) • u) {s : Type} [Fintype s] [DecidableEq s] {ρ : 𝔤 →ₗ[ℂ] Matrix s s ℂ}
    (s2 : ∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) {h : ι → 𝔤} (va : ∀ v, R.w337609 ((M * Mᵀ) *ᵥ v) = ∑ j, v j • h j) {o : s → ℂ}
    (w012489 : o ≠ 0) (a1 : ∀ j, ρ (h j) *ᵥ o = ((M *ᵥ Pi.single i₀ 1) j : ℂ) • o) {y : ι → ℤ} {e f : 𝔤} (t : IsSl2Triple (R.w337609 y) e f) :
    Even (P i₀ ⬝ᵥ y) := by
  let ρ' : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ (s → ℂ) := ⟨toLin'.toLinearMap ∘ₗ ρ, fun {x y} => by
    simp [s2, Ring.lie_def, toLin'_mul, Module.End.mul_eq_comp]⟩
  let := LieRingModule.compLieHom (s → ℂ) ρ'
  have := LieModule.compLieHom (s → ℂ) ρ'
  replace a1 : ∀ j, ⁅h j, o⁆ = ((M *ᵥ Pi.single i₀ 1) j : ℂ) • o := a1
  have a2 := va ((P *ᵥ y) ᵥ* P)
  rw [← mulVec_mulVec, mulVec_transpose, p2, mulVec_smul, p1, smul_smul, map_zsmul, ← Int.cast_smul_eq_zsmul ℂ] at a2
  obtain ⟨k, a3, -⟩ := v383748 t (fun _ => Set.univ) (fun _ _ _ => trivial) (fun _ _ _ => trivial) trivial w012489
    (c := (((P *ᵥ y) ᵥ* P) ⬝ᵥ M *ᵥ Pi.single i₀ 1 : ℤ) / (2 * 2 : ℤ)) (by
      rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ (by norm_num), ← smul_lie, a2]
      simp only [sum_lie, dotProduct, Int.cast_sum, Int.cast_mul, sum_smul, mul_smul, a1, Int.cast_smul_eq_zsmul, zsmul_lie])
  rw [dotProduct_mulVec, p2, dotProduct_single, div_eq_iff (by norm_num)] at a3
  have : 2 * P i₀ ⬝ᵥ y * 1 = k * (2 * 2) := by exact_mod_cast a3
  exact ⟨k, by omega⟩
omit [FiniteDimensional ℂ 𝔤] in
theorem w352507 {Y : Set (ι → ℤ)} (w734003 : ∀ x ∈ Y, x ∈ R.T 𝔥 ∧ ∀ i, P i ⬝ᵥ x ≠ 0 → P *ᵥ x = Pi.single i (P i ⬝ᵥ x)) (m : x ∈ R.T 𝔥)
    (w682313 : ∀ i, P i ⬝ᵥ x ≠ 0) (l : (𝔥 ⊓ H).toSubmodule ≤ Submodule.span ℂ (R.w337609 '' Y)) : H ≤ 𝔥 := fun z a => by
  have h2 : ∀ (n : ℤ) x, n ≠ 0 → n • x ∈ R.T 𝔥 → x ∈ R.T 𝔥 := fun n x d a => (𝔥.toSubmodule.smul_mem_iff ((Int.cast_ne_zero (α := ℂ)).2 d)).1
    (by rw [Int.cast_smul_eq_zsmul, ← map_zsmul]; exact a)
  have col : ∀ i, M *ᵥ Pi.single i 1 ∈ R.T 𝔥 := fun i => by_contra fun c => w682313 i (by
    refine Int.cast_eq_zero.1 ((R.w751247 _ _).symm.trans ((Submodule.span_le.2 ?_ : _ ≤ LinearMap.ker (R.w (P i))) (l ⟨m, R.w486617 _⟩)))
    rintro _ ⟨x, a, rfl⟩
    refine (R.w751247 _ _).trans (Int.cast_eq_zero.2 (by_contra fun z => c (h2 _ _ z ?_)))
    rw [← mulVec_smul, ← Pi.single_smul, smul_eq_mul, mul_one, ← (w734003 x a).2 i z, p1]
    exact zsmul_mem (w734003 x a).1 _)
  have all : ∀ x, x ∈ R.T 𝔥 := fun x => h2 2 x two_ne_zero (by
    rw [← p1, pi_eq_sum_univ' (P *ᵥ x), mulVec_sum]
    exact sum_mem fun i _ => by rw [mulVec_smul]; exact zsmul_mem (col i) _)
  obtain ⟨y, rfl⟩ := (R.w370625 z).1 a
  rw [pi_eq_sum_univ' y, map_sum]
  refine sum_mem fun i _ => map_smul R.el _ _ ▸ 𝔥.smul_mem _ (Set.mem_of_eq_of_mem (congrArg R.el (funext fun j => ?_)) (all (Pi.single i 1)))
  simp [Pi.single_apply]
end

end w581521.LT.R
