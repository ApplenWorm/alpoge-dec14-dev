module
public import P.M43764

@[expose] public section

noncomputable section
namespace w387988.w897473
open Module Polynomial IntermediateField Finset
open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin

namespace w440462

variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem w688759 (D : Derivation k K K) {t c : K} (ht : D t = 1) (hc : D c = 0) (n : ℕ) :
    ∀ (N : ℕ) (q : Fin n → k[X]), ∑ j, (q j).natDegree = N → q ≠ 0 →
      ∑ j, aeval t (q j) * c ^ (j : ℕ) = 0 → IsAlgebraic k c := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro q hN hq hrel
  have w197245 : ∑ j, aeval t (derivative (q j)) * c ^ (j : ℕ) = 0 := by
    have := congrArg D hrel
    simp only [map_sum, Derivation.leibniz, Derivation.map_aeval, Derivation.leibniz_pow, hc, ht, map_zero, smul_eq_mul, mul_one] at this
    simpa [mul_comm] using this
  by_cases hq' : (fun j => derivative (q j)) = 0
  · have hC : ∀ j, q j = C ((q j).coeff 0) := fun j =>
      eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp (congrFun hq' j))
    obtain ⟨j₀, w095346⟩ : ∃ j, q j ≠ 0 := by
      by_contra h; push Not at h; exact hq (funext h)
    refine ⟨∑ j : Fin n, monomial (j : ℕ) ((q j).coeff 0), fun h0 => w095346 ?_, ?_⟩
    · have := congrArg (fun p => p.coeff (j₀ : ℕ)) h0
      simp only [finsetSum_coeff, coeff_monomial, coeff_zero] at this
      rw [Finset.sum_eq_single j₀ (fun b _ hb => by simp [Fin.val_eq_val, hb])
        (fun h => absurd (Finset.mem_univ _) h)] at this
      simp only [ite_true] at this
      rw [hC j₀, this, map_zero]
    · rw [← hrel]
      simp only [map_sum, aeval_monomial]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_rhs => rw [hC j]
      simp [aeval_C]
  · have hlt : ∑ j, (derivative (q j)).natDegree < N := by
      rw [← hN]
      obtain ⟨j₀, w095346⟩ : ∃ j, derivative (q j) ≠ 0 := by
        by_contra h; push Not at h; exact hq' (funext h)
      refine Finset.sum_lt_sum (fun j _ => (natDegree_derivative_le _).trans (Nat.sub_le _ _))
        ⟨j₀, Finset.mem_univ _, natDegree_derivative_lt fun h => w095346 (derivative_of_natDegree_zero h)⟩
    exact ih _ hlt _ rfl hq' w197245

theorem w280556 (hK : w030724 k K) (𝓑 : v354052 k K) {c : K} (hc : 𝓑.D c = 0) :
    c ∈ Set.range (algebraMap k K) := by
  have : FiniteDimensional k⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hF : IsAlgebraic k⟮𝓑.t⟯ c := Algebra.IsAlgebraic.isAlgebraic c
  obtain ⟨p, hp, hpc⟩ := (IsFractionRing.isAlgebraic_iff (Algebra.adjoin k {𝓑.t}) k⟮𝓑.t⟯ K).mpr hF
  have hcoeff : ∀ j, ∃ r : k[X], aeval 𝓑.t r = (p.coeff j : K) := fun j => by
    obtain ⟨r, hr⟩ := (Algebra.adjoin_singleton_eq_range_aeval k 𝓑.t).le (p.coeff j).2
    exact ⟨r, hr⟩
  choose q hq using hcoeff
  have hrel : ∑ j : Fin (p.natDegree + 1), aeval 𝓑.t (q j) * c ^ (j : ℕ) = 0 := by
    rw [← hpc, aeval_eq_sum_range, ← Fin.sum_univ_eq_sum_range (fun j => p.coeff j • c ^ j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hq, Algebra.smul_def]
    rfl
  have w713276 : (fun j : Fin (p.natDegree + 1) => q j) ≠ 0 := by
    intro h
    have h1 := hq p.natDegree
    rw [show q p.natDegree = 0 from congrFun h ⟨p.natDegree, Nat.lt_succ_self _⟩, map_zero] at h1
    exact leadingCoeff_ne_zero.mpr hp (Subtype.ext (by simpa using h1.symm))
  exact hK.2 c (w688759 𝓑.D 𝓑.w308399 hc _ _ _ rfl w713276 hrel)

section Wronskian
variable {k K : Type} [Field k] [Field K] [Algebra k K] (D : Derivation k K K)

theorem w116159 (hD : ∀ c, D c = 0 → c ∈ Set.range (algebraMap k K)) :
    ∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → ∀ γ : Fin n → K,
      (∀ m < n, ∑ b, γ b * (⇑D)^[m] (f b) = 0) → γ = 0 := by
  intro n
  induction n with
  | zero => intro f _ γ _; exact funext fun b => b.elim0
  | succ n ih =>
  intro f hf γ hγ
  have hf₀ : LinearIndependent k (f ∘ Fin.castSucc) := hf.comp _ (Fin.castSucc_injective n)
  by_cases hlast : γ (Fin.last n) = 0
  · have h₀ : γ ∘ Fin.castSucc = 0 := ih _ hf₀ _ fun m hm => by
      have := hγ m (Nat.lt_succ_of_lt hm)
      rwa [Fin.sum_univ_castSucc, hlast, zero_mul, add_zero] at this
    funext b
    refine Fin.lastCases hlast (fun b => congrFun h₀ b) b
  · exfalso
    set δ : Fin (n + 1) → K := fun b => γ b * (γ (Fin.last n))⁻¹ with hδ
    have hδ₁ : δ (Fin.last n) = 1 := mul_inv_cancel₀ hlast
    have w792096 : ∀ m < n + 1, ∑ b, δ b * (⇑D)^[m] (f b) = 0 := fun m hm => by
      simp only [hδ, mul_right_comm _ (γ (Fin.last n))⁻¹, ← Finset.sum_mul, hγ m hm, zero_mul]
    have w197245 : ∀ m < n, ∑ b, D (δ b) * (⇑D)^[m] (f b) = 0 := fun m hm => by
      have h1 := congrArg D (w792096 m (Nat.lt_succ_of_lt hm))
      have h2 := w792096 (m + 1) (Nat.succ_lt_succ hm)
      simp only [map_sum, Derivation.leibniz, smul_eq_mul, map_zero, Finset.sum_add_distrib] at h1
      simp only [Function.iterate_succ_apply'] at h2
      rw [h2, zero_add] at h1
      simpa [mul_comm] using h1
    have w048634 : (fun b => D (δ b)) ∘ Fin.castSucc = 0 := ih _ hf₀ _ fun m hm => by
      have := w197245 m hm
      rwa [Fin.sum_univ_castSucc, hδ₁, Derivation.map_one_eq_zero, zero_mul, add_zero] at this
    have hconst : ∀ b, D (δ b) = 0 := fun b =>
      Fin.lastCases (by rw [hδ₁, Derivation.map_one_eq_zero]) (fun b => congrFun w048634 b) b
    choose a ha using fun b => hD _ (hconst b)
    have hsum : ∑ b, a b • f b = 0 := by
      have := w792096 0 (Nat.succ_pos n)
      simp only [Function.iterate_zero, id] at this
      rw [← this]
      exact Finset.sum_congr rfl fun b _ => by rw [Algebra.smul_def, ha]
    have := Fintype.linearIndependent_iff.mp hf a hsum (Fin.last n)
    rw [← ha, this, map_zero] at hδ₁
    exact zero_ne_one hδ₁

theorem w000563 (hD : ∀ c, D c = 0 → c ∈ Set.range (algebraMap k K)) {n : ℕ} (f : Fin n → K)
    (hf : LinearIndependent k f) : (Matrix.of fun m b : Fin n => (⇑D)^[m] (f b)).det ≠ 0 := by
  intro h
  obtain ⟨v, w573381, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  refine w573381 (w116159 D hD n f hf v fun m hm => ?_)
  have := congrFun hmul ⟨m, hm⟩
  simpa [Matrix.mulVec, dotProduct, mul_comm] using this

variable {L : Type} [Field L] [Algebra k L] (pd : Derivation k L L) (x : K →ₐ[k] L)

theorem w187544 (hx : ∀ f, pd (x f) = x (D f)) (m : ℕ) (f : K) : (⇑pd)^[m] (x f) = x ((⇑D)^[m] f) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hx]

theorem w414711 {ι : Type} (s : Finset ι) (γ y : ι → L) (hγ : ∀ b, pd (γ b) = 0) (m : ℕ) :
    (⇑pd)^[m] (∑ b ∈ s, γ b * y b) = ∑ b ∈ s, γ b * (⇑pd)^[m] (y b) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ih, map_sum, Derivation.leibniz, hγ, smul_eq_mul, mul_zero, add_zero]

theorem v450144 (hD : ∀ c, D c = 0 → c ∈ Set.range (algebraMap k K))
    (hx : ∀ f, pd (x f) = x (D f)) {ι : Type} [Fintype ι] (f : ι → K) (hf : LinearIndependent k f) (γ : ι → L)
    (hγ : ∀ b, pd (γ b) = 0) (hsum : ∑ b, γ b * x (f b) = 0) : γ = 0 := by
  set e := Fintype.equivFin ι
  have w557112 := w000563 D hD (f ∘ e.symm) (hf.comp _ e.symm.injective)
  have hdet' : ((Matrix.of fun m b : Fin (Fintype.card ι) => (⇑D)^[m] ((f ∘ e.symm) b)).map x).det ≠ 0 := by
    intro h0
    apply w557112
    apply x.toRingHom.injective
    rw [RingHom.map_det, map_zero]
    exact h0
  have w573381 := Matrix.eq_zero_of_mulVec_eq_zero hdet' (v := γ ∘ e.symm) (funext fun m => by
    have h1 : ∑ b, γ b * x (f b) = ∑ b, (γ ∘ e.symm) b * x ((f ∘ e.symm) b) :=
      (e.symm.sum_comp (fun b => γ b * x (f b))).symm
    have h2 := w414711 pd Finset.univ (γ ∘ e.symm) (fun b => x ((f ∘ e.symm) b)) (fun b => hγ _) m
    rw [← h1, hsum, Function.iterate_fixed (map_zero pd)] at h2
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Pi.zero_apply]
    rw [h2]
    exact Finset.sum_congr rfl fun b _ => by rw [w187544 D pd x hx, mul_comm])
  funext b
  simpa using congrFun w573381 (e b)

end Wronskian

section w406757
variable {L : Type} [Field L]

def v996365 {k : Type} [CommRing k] [Algebra k L] (pd : Derivation k L L) : Subfield L where
  carrier := {x | pd x = 0}
  mul_mem' {a b} ha hb := by simp_all [Derivation.leibniz]
  one_mem' := Derivation.map_one_eq_zero pd
  add_mem' ha hb := by simp_all
  zero_mem' := map_zero pd
  neg_mem' ha := by simp_all
  inv_mem' a ha := by simp_all [Derivation.leibniz_inv]

variable {n : Type} [Fintype n] [DecidableEq n]

theorem w835024 (S : Subfield L) (A : Matrix n n L) (h : ∀ a b, A a b ∈ S) : A.det ∈ S := by
  set B : Matrix n n S := Matrix.of fun a b => ⟨A a b, h a b⟩
  have e : A.det = S.subtype B.det := by rw [RingHom.map_det]; rfl
  rw [e]
  exact B.det.2

theorem v400669 (S : Subfield L) (A : Matrix n n L) (h : ∀ a b, A a b ∈ S) (a b : n) : A⁻¹ a b ∈ S := by
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  refine mul_mem (S.inv_mem (w835024 S A h)) (w835024 S _ fun c d => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    exacts [S.one_mem, S.zero_mem]
  · exact h _ _

theorem w106082 (A : Matrix n n L) (v : n → L) (a : n) :
    Matrix.mulVec A⁻¹ v a = (A.det)⁻¹ * (A.updateCol a v).det := by
  rw [Matrix.inv_def, Matrix.smul_mulVec, Pi.smul_apply, ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply,
    Ring.inverse_eq_inv', smul_eq_mul]

end w406757

section Power
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {M : Type} [DecidableEq M]
  (P : v499093 𝓑.D (𝓑.v185394 ⊕ M))

theorem w542055 {pd : Derivation k P.L P.L} {x : P.L} : x ∈ v996365 pd ↔ pd x = 0 := Iff.rfl

def v761929 (e : 𝓑.v185394 → M) : Matrix 𝓑.v185394 𝓑.v185394 P.L := Matrix.of fun b c => v821038 P (.inr (e c)) b

theorem w617528 (w378007 : w963766) (hs : LinearIndependent k 𝓑.s) (e : 𝓑.v185394 ↪ M) :
    (v761929 P e).det ≠ 0 := by
  have := w378007 k K 𝓑.D (𝓑.v185394 ⊕ M) 𝓑.v185394 P (e.trans Function.Embedding.inr) 𝓑.s hs
  rw [← Matrix.det_transpose]
  exact this

theorem w555928 {p q : M} (hpq : p ≠ q) (b : 𝓑.v185394) : v821038 P (.inr q) b ∈ v996365 (P.pd (.inr p)) := by
  rw [w542055, v821038, P.w981607]
  simp [hpq]

variable (j : 𝓑.v185394 ↪ M)

theorem w481339 {p q : M} (hp : p ∉ Set.range j) (hpq : p ≠ q) (a : 𝓑.v185394) :
    w495069 P j a q ∈ v996365 (P.pd (.inr p)) := by
  have hA : ∀ b c, v761929 P j b c ∈ v996365 (P.pd (.inr p)) :=
    fun b c => w555928 P (fun h => hp ⟨c, h.symm⟩) b
  exact sum_mem fun b _ => mul_mem (v400669 _ (v761929 P j) hA a b) (w555928 P hpq b)

theorem w821842 {p : M} (hp : p ∉ Set.range j) (a b : 𝓑.v185394) :
    w006719 P j a b ∈ v996365 (P.pd (.inr p)) :=
  v400669 _ (v761929 P j) (fun b c => w555928 P (fun h => hp ⟨c, h.symm⟩) b) a b

theorem w609623 (w378007 : w963766) (hs : LinearIndependent k 𝓑.s) (a : 𝓑.v185394) {i : M}
    (hi : i ∉ Set.range j) : w495069 P j a i ≠ 0 := by
  have hinj : Function.Injective (Function.update j a i) := fun x y hxy => by
    by_cases hx : x = a <;> by_cases hy : y = a <;>
      simp only [Function.update_apply, hx, hy, ite_true, ite_false] at hxy
    · exact hx.trans hy.symm
    · exact absurd ⟨y, hxy.symm⟩ hi
    · exact absurd ⟨x, hxy⟩ hi
    · exact j.injective hxy
  have hcol : (v761929 P j).updateCol a (v821038 P (.inr i)) = v761929 P (Function.update j a i) := by
    ext b c
    by_cases h : c = a
    · subst h; simp [v761929]
    · simp [v761929, Function.update_apply, h]
  change Matrix.mulVec (v761929 P j)⁻¹ (v821038 P (.inr i)) a ≠ 0
  rw [w106082, hcol]
  exact mul_ne_zero (inv_ne_zero (w617528 P w378007 hs j))
    (w617528 P w378007 hs ⟨_, hinj⟩)

theorem w237097 {p o : M} (a₀ a : 𝓑.v185394) {i : M} (hp : p ∉ Set.range j) (hpo : p ≠ o) (hpi : p ≠ i) :
    v455516 P j o a₀ a i ∈ v996365 (P.pd (.inr p)) :=
  div_mem (div_mem (w481339 P j hp hpi a) (w481339 P j hp hpo a))
    (div_mem (w481339 P j hp hpi a₀) (w481339 P j hp hpo a₀))

end Power
end w440462

open w440462 in
theorem w956430 : w440462 := by
  intro w875129 w378007 k K _ _ _ _ hK 𝓑 M _ P j
  have hs := (w875129 k K 𝓑).1
  have w573381 : ∀ a, ∀ i ∉ Set.range j, w495069 P j a i ≠ 0 := fun a i hi => w609623 P j w378007 hs a hi
  refine ⟨w573381, fun o ho a₀ a₁ w254759 i hi => ⟨?_, fun i' hi' hii' =>
    w237097 P j a₀ a₁ (fun h => hi' (Or.inr h)) (fun h => hi' (Or.inl h)) hii'⟩⟩
  have w152338 : i ≠ o := fun h => hi (Or.inl h)
  have hij : i ∉ Set.range j := fun h => hi (Or.inr h)
  refine div_ne_zero (fun h0 => ?_) (w573381 a₀ i hij)
  set ρ := v455516 P j o a₀ a₁ i * (w495069 P j a₁ o / w495069 P j a₀ o) with w782590
  have hρ : ρ ∈ v996365 (P.pd (.inr i)) :=
    mul_mem h0 (div_mem (w481339 P j hij w152338 a₁) (w481339 P j hij w152338 a₀))
  have w694965 : w495069 P j a₁ i = ρ * w495069 P j a₀ i := by
    rw [w782590, v455516]
    field_simp [w573381 a₀ o ho, w573381 a₁ o ho, w573381 a₀ i hij]
  have hγ := v450144 𝓑.D (P.pd (.inr i)) (P.x (.inr i))
    (fun c hc => w280556 hK 𝓑 hc) (fun f => by simp [P.w981607]) 𝓑.s hs
    (fun b => w006719 P j a₁ b - ρ * w006719 P j a₀ b)
    (fun b => sub_mem (w821842 P j hij a₁ b) (mul_mem hρ (w821842 P j hij a₀ b))) (by
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      exact sub_eq_zero.mpr w694965)
  have w908846 : ∀ b, (v761929 P j)⁻¹ a₁ b = ρ * (v761929 P j)⁻¹ a₀ b := fun b => sub_eq_zero.mp (congrFun hγ b)
  have hI := Matrix.nonsing_inv_mul (v761929 P j) (isUnit_iff_ne_zero.mpr (w617528 P w378007 hs j))
  have e1 := congrFun (congrFun hI a₁) a₁
  have e0 := congrFun (congrFun hI a₀) a₁
  simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne w254759, w908846, mul_assoc,
    ← Finset.mul_sum] at e1 e0
  rw [e0, mul_zero] at e1
  exact zero_ne_one e1
end w387988.w897473
