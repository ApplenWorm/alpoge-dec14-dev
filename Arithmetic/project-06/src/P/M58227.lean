import P.M04187
import P.M48751

noncomputable section
namespace w439130.V.w121505
open MvPolynomial
open w439130.w966260.w930355 (v721114 w526300)
open w439130.V.w618655 (v732650 w991101)
open w439130.V.w214750.v126221 (subst)
open Fintype (card)

namespace w246683

section w410055

theorem v281080 {α : Type} {X b : ℕ} : v721114 X b (0 : MvPolynomial α ℤ) :=
  ⟨by simp, by simp [w526300]⟩

theorem w723486 {α β : Type} {f : α → β} (hf : Function.Injective f) {X b : ℕ} {P : MvPolynomial α ℤ}
    (h : v721114 X b P) : v721114 X b (rename f P) := by
  classical
  have hn : w526300 (rename f P) = w526300 P := by
    unfold w526300
    rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
    simp [coeff_rename_mapDomain f hf]
  exact ⟨(totalDegree_rename_le f P).trans h.1, hn.trans_le h.2⟩

theorem w983447 {π ι F : Type} [CommRing F] (p : π → F) (Q : MvPolynomial ι ℤ) :
    subst p (rename Sum.inr Q) = map (algebraMap ℤ F) Q := by
  unfold subst
  rw [aeval_rename, Sum.elim_comp_inr]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X q k hq => simp only [map_mul, hq, aeval_X, map_X]

theorem w859042 {α β F : Type} [Fintype α] [Fintype β] [DecidableEq β] [CommRing F] {f : α → β}
    (hf : Function.Injective f) (u x : β → F) (P : MvPolynomial α ℤ) :
    ∑ l, u l * aeval x (pderiv l (rename f P)) = ∑ o, u (f o) * aeval (x ∘ f) (pderiv o P) := by
  symm
  refine Fintype.sum_of_injective f hf _ _ (fun l hl => ?_) (fun o => ?_)
  · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
    intro hl'
    obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 (vars_rename f P hl')
    exact hl ⟨o, rfl⟩
  · rw [pderiv_rename hf, aeval_rename]

theorem w936188 {ι K : Type} [Fintype ι] [Field K] [CharZero K] (d : Derivation ℚ K K) (y : ι → K)
    (Q : MvPolynomial ι ℤ) : d (aeval y Q) = ∑ l, aeval y (pderiv l Q) * d (y l) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hx : ∀ l, aeval y (pderiv l (p * X i)) = (if i = l then aeval y p else 0) + y i * aeval y (pderiv l p) := by
      intro l
      rw [Derivation.leibniz, pderiv_X, Pi.single_apply]
      split_ifs with h <;> simp [smul_eq_mul]
    simp only [hx, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring

end w410055

section System
variable {σ : Type} {s r : ℕ} (e : Fin s ↪ σ)

def w667821 (i : σ) (o : Option (Fin s)) : σ ⊕ Fin r := .inl (o.elim i e)

theorem w344054 (i : σ) : w667821 (r := r) e i none = .inl i := rfl

theorem w268424 (i : σ) (j : Fin s) : w667821 (r := r) e i (some j) = .inl (e j) := rfl

theorem w636737 {i : σ} (hi : i ∉ Set.range e) : Function.Injective (w667821 (r := r) e i) := by
  rintro (_ | j) (_ | j') h <;> simp only [w667821, Option.elim, Sum.inl.injEq] at h
  · rfl
  · exact absurd ⟨j', h.symm⟩ hi
  · exact absurd ⟨j, h⟩ hi
  · rw [e.injective h]

def v456095 : Finset (σ ⊕ Fin r) := Finset.univ.map (e.trans (Function.Embedding.inl))

theorem w398803 {i : σ} : (.inl i : σ ⊕ Fin r) ∈ v456095 e ↔ i ∈ Set.range e := by
  simp [v456095]

theorem w930944 (k : Fin r) : (.inr k : σ ⊕ Fin r) ∉ v456095 e := by
  simp [v456095]

def w768681 : Fin s ≃ v456095 (r := r) e :=
  Equiv.ofBijective (fun i => ⟨.inl (e i), (w398803 e).2 ⟨i, rfl⟩⟩)
    ⟨fun i i' h => e.injective (Sum.inl_injective (congrArg Subtype.val h)), fun ⟨l, hl⟩ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hl
      exact ⟨i, rfl⟩⟩

open Classical in
def w215121 (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) :
    σ ⊕ Fin r → MvPolynomial (σ ⊕ Fin r) ℤ :=
  Sum.elim (fun i => if i ∈ Set.range e then 0 else rename (w667821 e i) (P i)) ρ

theorem w224413 (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) {i : σ}
    (hi : i ∉ Set.range e) : w215121 e ρ P (.inl i) = rename (w667821 e i) (P i) := by
  simp [w215121, hi]

theorem w642348 (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (P : σ → MvPolynomial (Option (Fin s)) ℤ) (k : Fin r) :
    w215121 e ρ P (.inr k) = ρ k := rfl

theorem w215318 {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {P : σ → MvPolynomial (Option (Fin s)) ℤ} {X b : ℕ}
    (hρ : ∀ k, v721114 X b (ρ k)) (hP : ∀ i ∉ Set.range e, v721114 X b (P i)) (l : σ ⊕ Fin r) :
    v721114 X b (w215121 e ρ P l) := by
  classical
  rcases l with i | k
  · by_cases hi : i ∈ Set.range e
    · simp only [w215121, Sum.elim_inl, hi, if_true]
      exact v281080
    · rw [w224413 e ρ P hi]
      exact w723486 (w636737 e hi) (hP i hi)
  · exact hρ k

end System

section Tangent
variable {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] {s r : ℕ} {e : Fin s ↪ σ}
  {ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ} {P : σ → MvPolynomial (Option (Fin s)) ℤ} {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F}

theorem w454819 (hT : v732650 ρ x V)
    (hP : ∀ i ∉ Set.range e, aeval (x ∘ w667821 e i) (pderiv none (P i)) ≠ 0) (u : σ ⊕ Fin r → F)
    (he : ∀ j, u (.inl (e j)) = 0)
    (hu : ∀ i ∉ Set.range e, ∑ o, u (w667821 e i o) * aeval (x ∘ w667821 e i) (pderiv o (P i)) = 0)
    (hρ : ∀ k, ∑ l, u l * aeval x (pderiv l (ρ k)) = 0) : u = 0 := by
  have hl : ∀ i, u (.inl i) = 0 := by
    intro i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      exact he j
    · have h := hu i hi
      rw [Fintype.sum_option] at h
      simp only [w344054, w268424, he, zero_mul, Finset.sum_const_zero, add_zero] at h
      exact (mul_eq_zero.1 h).resolve_right (hP i hi)
  have hr : (fun k => u (.inr k)) = 0 := by
    have hM : (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 := hT.2.1
    refine Matrix.eq_zero_of_mulVec_eq_zero hM (funext fun k => ?_)
    have h := hρ k
    rw [Fintype.sum_sum_type] at h
    simp only [hl, zero_mul, Finset.sum_const_zero, zero_add] at h
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  funext l
  rcases l with l | l
  · exact hl l
  · exact congrFun hr l

theorem w707541 (hT : v732650 ρ x V)
    (hP : ∀ i ∉ Set.range e, aeval (x ∘ w667821 e i) (P i) = 0 ∧ aeval (x ∘ w667821 e i) (pderiv none (P i)) ≠ 0) :
    w991101 (v456095 e) (fun l => map (algebraMap ℤ F) (w215121 e ρ P l)) x := by
  refine ⟨?_, fun v w961853 w573381 => w454819 hT (fun i hi => (hP i hi).2) v
    (fun j => w961853 _ ((w398803 e).2 ⟨j, rfl⟩)) (fun i hi => ?_) (fun k => ?_)⟩
  · rintro (i | k) hl
    · have hi : i ∉ Set.range e := fun h => hl ((w398803 e).2 h)
      rw [aeval_map_algebraMap, w224413 e ρ P hi, aeval_rename]
      exact (hP i hi).1
    · rw [aeval_map_algebraMap, w642348]
      exact hT.1 k
  · have h := w573381 (.inl i) fun h => hi ((w398803 e).1 h)
    simp only [pderiv_map, aeval_map_algebraMap, w224413 e ρ P hi] at h
    rwa [w859042 (w636737 e hi)] at h
  · have h := w573381 (.inr k) (w930944 e k)
    simpa only [pderiv_map, aeval_map_algebraMap, w642348] using h

theorem w028383 (hT : v732650 ρ x V) (b : σ → F) (k : Fin r) :
    ∑ l, (∑ t, b t * V t l) * aeval x (pderiv l (ρ k)) = 0 := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, hT.2.2.2, mul_zero, Finset.sum_const_zero]

end Tangent

theorem w792693 {F : Type} [Field F] (𝒢 : Germ F) {a X L : ℕ} (h : 𝒢.w131981 a X L 3) :
    𝒢.w131981 a X (L + w353121 a 1) 2 := by
  have h1 : w353121 a 1 ≤ w353121 a 2 := w220571 a (by norm_num)
  have h2 : 2 * w353121 a 2 ≤ w353121 a 3 := w415844 a 2
  refine ⟨h.1, h.2.1.trans (Nat.le_add_right _ _), h.2.2.1, fun H hH hs => h.2.2.2 H hH ?_⟩
  exact w920146 (by have := h.2.2.1; omega) le_rfl (w666759 (by omega)) hs

end w246683

open w246683 in
theorem w793163 : w246683 := by
  intro hreg w855606 w448920 F σ _ _ _ _ a X L r s e ρ P x V A hσ w073567 hX hx hρ hT w030833 hA1 hP
  have hP' : ∀ i ∉ Set.range e, v721114 X (size L) (P i) ∧ aeval (x ∘ w667821 e i) (P i) = 0 ∧
      aeval (x ∘ w667821 e i) (pderiv none (P i)) ≠ 0 ∧
      ∀ k, ∑ o, aeval (x ∘ w667821 e i) (pderiv o (P i)) * A k (w667821 e i o) = 0 := hP
  obtain ⟨w862875, hs₀, -⟩ := w855606.2
  haveI : IsEmpty (Fin w862875.s) := by rw [hs₀]; infer_instance
  have hcard : card (σ ⊕ Fin r) ≤ a := by simpa [Fintype.card_sum] using hσ
  obtain ⟨𝒢, ε, ξ, e', hξ, -, hT', w579418⟩ := w448920 ℚ F w862875 a X L Empty (σ ⊕ Fin r) Empty.elim (v456095 e)
    (fun l => rename Sum.inr (w215121 e ρ P l)) x (by omega) w073567 hX
    (by simpa using w039982 hcard) (fun k => k.elim)
    (fun l => w723486 Sum.inr_injective (w215318 e hρ (fun i hi => (hP' i hi).1) l))
    (by
      simp only [w983447]
      exact w707541 hT fun i hi => ⟨(hP' i hi).2.1, (hP' i hi).2.2.1⟩)
  have w138866 : ∀ i ∉ Set.range e, aeval (ξ ∘ w667821 e i) (P i) = 0 := fun i hi => by
    have h := w579418 (.inl i) fun h => hi ((w398803 e).1 h)
    rwa [aeval_rename, Sum.elim_comp_inr, w224413 e ρ P hi, aeval_rename] at h
  have hzρ : ∀ k, aeval ξ (ρ k) = 0 := fun k => by
    have h := w579418 (.inr k) (w930944 e k)
    rwa [aeval_rename, Sum.elim_comp_inr, w642348] at h
  let j : Fin s ≃ Fin 𝒢.s := (w768681 e).trans ((Equiv.emptySum (Fin w862875.s) _).symm.trans e')
  have hj : ∀ i, 𝒢.T (j i) = ξ (.inl (e i)) := fun i => hT' (w768681 e i)
  refine ⟨𝒢, j, ξ, ⟨hcard, fun l => ⟨(hξ l).1, by rw [(hξ l).2]; exact hx l⟩⟩, funext fun l => (hξ l).2,
    funext fun i => (hj i).symm, hzρ, fun w262821 i => ?_⟩
  have hR := hreg F 𝒢 a X (L + w353121 a 1)
  have w799057 : ∀ l, 𝒢.D (j i) (ξ l) ∈ 𝒢.z.A := fun l =>
    (hR.2.2.2.2.2.1 (ξ l) (𝒢.D (j i)) (w792693 𝒢 w262821) (hξ l).1 fun i' => (hR.2.1 hX).1.2 (j i) i').1
  have hmem : ∀ l, ξ l ∈ 𝒢.z.A := fun l => (hξ l).1.1
  have hdiff : ∀ {ι : Type} [Fintype ι] (f : ι → σ ⊕ Fin r) (Q : MvPolynomial ι ℤ), aeval (ξ ∘ f) Q = 0 →
      ∑ o, 𝒢.z.val (𝒢.D (j i) (ξ (f o))) * aeval (x ∘ f) (pderiv o Q) = 0 := by
    intro ι _ f Q hQ
    have hy : ∀ o, (ξ ∘ f) o ∈ 𝒢.z.A := fun o => hmem (f o)
    have hxf : 𝒢.z.val ∘ (ξ ∘ f) = x ∘ f := funext fun o => (hξ (f o)).2
    have w220495 : ∀ o, aeval (ξ ∘ f) (pderiv o Q) * 𝒢.D (j i) ((ξ ∘ f) o) ∈ 𝒢.z.A := fun o =>
      𝒢.z.A.mul_mem (w921950 𝒢.z _ hy _).1 (w799057 (f o))
    have h0 : 𝒢.z.val (𝒢.D (j i) (aeval (ξ ∘ f) Q)) = 0 := by rw [hQ, map_zero, v767216]
    rw [w936188, (v082918 𝒢.z Finset.univ _ fun o _ => w220495 o).2] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [v939105 𝒢.z (w921950 𝒢.z _ hy _).1 (show 𝒢.D (j i) ((ξ ∘ f) o) ∈ 𝒢.z.A from w799057 (f o)),
      (w921950 𝒢.z _ hy _).2, hxf, mul_comm]
    rfl
  have w908846 : ∀ l, A i l = ∑ t, A i (.inl t) * V t l := fun l => by
    simpa [Matrix.mul_apply] using congrFun (congrFun w030833 i) l
  have hu := w454819 hT (fun i' hi => (hP' i' hi).2.2.1)
    (fun l => 𝒢.z.val (𝒢.D (j i) (ξ l)) - A i l) (fun j' => ?_) (fun i' hi => ?_) (fun k => ?_)
  · funext l
    exact sub_eq_zero.1 (congrFun hu l)
  · rw [← hj, 𝒢.dual, show A i (.inl (e j')) = (1 : Matrix (Fin s) (Fin s) F) i j' from congrFun (congrFun hA1 i) j']
    by_cases h : i = j'
    · subst h
      simp [v511997]
    · simp [h, v767216]
  · simp only [sub_mul, Finset.sum_sub_distrib, hdiff (w667821 e i') (P i') (w138866 i' hi), zero_sub, neg_eq_zero]
    exact (Finset.sum_congr rfl fun o _ => mul_comm _ _).trans ((hP' i' hi).2.2.2 i)
  · have hA : ∑ l, A i l * aeval x (pderiv l (ρ k)) = 0 :=
      (Finset.sum_congr rfl fun l _ => by rw [w908846 l]).trans (w028383 hT _ k)
    simp only [sub_mul, Finset.sum_sub_distrib, hA, sub_zero]
    exact hdiff id (ρ k) (hzρ k)

end w439130.V.w121505
