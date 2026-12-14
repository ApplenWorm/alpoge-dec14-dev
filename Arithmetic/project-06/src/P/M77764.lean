module
public import P.M86687

@[expose] public section


noncomputable section
namespace w439130.v262029.w988133.v645707
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.v817492
open Fintype (card)

namespace w818727

theorem w268920 {K : Type} [Field K] [CharZero K] {ι : Type} (u : Finset ι) (g : ι → K)
    (δ : ι → Derivation ℚ K K) (x : K) : (∑ i ∈ u, g i • δ i) x = ∑ i ∈ u, g i * δ i x := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
      Derivation.smul_apply, smul_eq_mul]

theorem w458437 (w543663 : w850248.w248227) (w855606 : w850248.w469660)
    {Ω L : Type} [Field Ω] [CharZero Ω] [Field L] [CharZero L] [Algebra Ω L] {ι : Type} (T : ι → L)
    (hT : AlgebraicIndependent Ω T) (κ : IntermediateField ℚ Ω) (hfg : κ.FG) (D : Derivation ℚ κ κ) :
    ∃ D' : Derivation ℚ L L, (∀ x : κ, D' (algebraMap κ L x) = algebraMap κ L (D x)) ∧ ∀ j, D' (T j) = 0 := by
  classical
  have : Algebra.EssFiniteType ℚ κ := IntermediateField.essFiniteType_iff.2 hfg
  obtain ⟨B, hB⟩ := exists_finset_isTranscendenceBasis ℚ κ
  have w957993 : AlgebraicIndependent κ T := hT.restrictScalars (algebraMap κ Ω).injective
  have hind : AlgebraicIndependent ℚ (Sum.elim T (algebraMap κ L ∘ (Subtype.val : B → κ))) :=
    hB.1.sumElim_comp w957993
  set f := Sum.elim T (algebraMap κ L ∘ (Subtype.val : B → κ)) with hf
  have hfinj : Function.Injective f := hind.injective
  obtain ⟨U, hU, w623420⟩ := exists_isTranscendenceBasis_superset hind.to_subtype_range
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ L) (Subtype.val : U → L) :=
    (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).1 w623420
  obtain ⟨δ, -, hδ⟩ := w543663 L ⊥ U Subtype.val hbot
  have hfU : ∀ a, f a ∈ U := fun a => hU ⟨a, rfl⟩
  let D' : Derivation ℚ L L := ∑ b : B, algebraMap κ L (D b) • δ ⟨f (Sum.inr b), hfU _⟩
  have hD' : ∀ a, D' (f a) = ∑ b : B, algebraMap κ L (D b) * if Sum.inr b = a then 1 else 0 := by
    intro a
    simp only [D', w268920]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show f a = ((⟨f a, hfU a⟩ : U) : L) from rfl, hδ]
    congr 1
    exact if_congr (by rw [Subtype.mk.injEq, hfinj.eq_iff]) rfl rfl
  have hκ : ∀ b : B, D' (algebraMap κ L b) = algebraMap κ L (D b) := by
    intro b
    simpa [hf] using hD' (Sum.inr b)
  refine ⟨D', ?_, fun j => by simpa [hf] using hD' (Sum.inl j)⟩
  let d₁ : Derivation ℚ κ L := Derivation.mk' (D'.toLinearMap ∘ₗ (IsScalarTower.toAlgHom ℚ κ L).toLinearMap)
    (fun a b => by simp [Algebra.smul_def, Derivation.leibniz])
  let d₂ : Derivation ℚ κ L := (Algebra.linearMap κ L).compDer D
  have w579418 : d₁ - d₂ = 0 := by
    refine w855606 κ ⊥ L B Subtype.val ((Algebra.IsIntegral.isTranscendenceBasis_iff ℚ _).1 hB) _ (fun x hx => ?_)
      (fun b => ?_)
    · obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ q
    · simpa [d₁, d₂, sub_eq_zero] using hκ b
  intro x
  simpa [d₁, d₂, sub_eq_zero] using congrArg (fun d : Derivation ℚ κ L => d x) w579418

end w818727

namespace w818727

theorem w936188 {L ι : Type} [Field L] [CharZero L] [Fintype ι] [DecidableEq ι] (d : Derivation ℚ L L)
    (x : ι → L) (q : MvPolynomial ι ℤ) : d (aeval x q) = ∑ l, aeval x (pderiv l q) * d (x l) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_X, map_add,
      add_mul, Finset.sum_add_distrib, smul_eq_mul, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm]

theorem w361681 (w784412 : w564701) {γ σ L : Type} [Fintype γ] [Fintype σ] [DecidableEq σ]
    [Field L] [CharZero L] {s r : ℕ} (𝒮 : w156643 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
    (c : γ → L) (t : Fin s → L) (ϑ : L) (z : γ → L) (d : Derivation ℚ L L) (hc : ∀ k, d (c k) = z k)
    (ht : ∀ j, d (t j) = 0) (hreg : 𝒮.v703907 c t ϑ) (hρ : ∀ i, aeval (𝒮.v724479 c t ϑ) (ρ i) = 0) :
    𝒮.w679957 ρ c t ϑ z := by
  obtain ⟨hW, hW', hx⟩ := hreg
  have w399197 : Sum.elim (d.restrictScalars ℤ ∘ c) (d.restrictScalars ℤ ∘ t) = Sum.elim z 0 := by
    funext k
    cases k with
    | inl k => simp [hc]
    | inr j => simp [ht]
  have hs : ∀ f, d (w930919 c t ϑ f) = 𝒮.v739766 c t ϑ (Sum.elim z 0) f := fun f => by
    simpa [w399197] using w784412 γ σ L s r 𝒮 (d.restrictScalars ℤ) c t ϑ f hW hW'
  have w721131 : ∀ l, d (𝒮.v724479 c t ϑ l) = 𝒮.v724479 c t ϑ l * 𝒮.w481404 c t ϑ (Sum.elim z 0) l := by
    intro l
    obtain ⟨hA, hB⟩ := div_ne_zero_iff.1 (hx l)
    simp only [w156643.v724479, w156643.w481404, Derivation.leibniz_div, hs, smul_eq_mul]
    field_simp
  intro i
  have h := congrArg d (hρ i)
  rw [w936188, map_zero] at h
  simpa [w721131] using h

end w818727

namespace w818727
variable {Ω : Type} [Field Ω] {s : ℕ}

def w809924 {S : Type} [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S) :
    Polynomial (MvPolynomial (Fin s) Ω) →+* S :=
  Polynomial.eval₂RingHom (aeval t).toRingHom ϑ

variable (Ω s) in
abbrev w143274 : Type 1 := ∀ (S : Type) [Field S] [Algebra Ω S], (Fin s → S) → S → S

def w865603 (u : Polynomial (MvPolynomial (Fin s) Ω)) (e : w143274 Ω s) : Prop :=
  ∃ (n : ℕ) (p : Polynomial (MvPolynomial (Fin s) Ω)), ∀ (S : Type) [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S),
    w809924 t ϑ u ≠ 0 → w809924 t ϑ u ^ n * e S t ϑ = w809924 t ϑ p

namespace w865603
variable {u : Polynomial (MvPolynomial (Fin s) Ω)} {e e' : w143274 Ω s}

theorem w809924 (p : Polynomial (MvPolynomial (Fin s) Ω)) :
    w865603 u fun _ _ _ t ϑ => w818727.w809924 t ϑ p :=
  ⟨0, p, fun _ _ _ _ _ _ => by simp⟩

theorem congr (h : w865603 u e) (h' : ∀ (S : Type) [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S),
    w818727.w809924 t ϑ u ≠ 0 → e' S t ϑ = e S t ϑ) : w865603 u e' := by
  obtain ⟨n, p, hp⟩ := h
  exact ⟨n, p, fun S _ _ t ϑ hu => by rw [h' S t ϑ hu, hp S t ϑ hu]⟩

theorem v456241 (a : ℤ) : w865603 u fun S _ _ _ _ => (a : S) :=
  (w865603.w809924 (a : Polynomial (MvPolynomial (Fin s) Ω))).congr fun S _ _ t ϑ _ => by simp

theorem add (h : w865603 u e) (h' : w865603 u e') : w865603 u fun S _ _ t ϑ => e S t ϑ + e' S t ϑ := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨n', p', hp'⟩ := h'
  refine ⟨n + n', p * u ^ n' + p' * u ^ n, fun S _ _ t ϑ hu => ?_⟩
  rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hp S t ϑ hu, ← hp' S t ϑ hu]
  ring

theorem v121055 (h : w865603 u e) (h' : w865603 u e') : w865603 u fun S _ _ t ϑ => e S t ϑ - e' S t ϑ := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨n', p', hp'⟩ := h'
  refine ⟨n + n', p * u ^ n' - p' * u ^ n, fun S _ _ t ϑ hu => ?_⟩
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, ← hp S t ϑ hu, ← hp' S t ϑ hu]
  ring

theorem mul (h : w865603 u e) (h' : w865603 u e') : w865603 u fun S _ _ t ϑ => e S t ϑ * e' S t ϑ := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨n', p', hp'⟩ := h'
  refine ⟨n + n', p * p', fun S _ _ t ϑ hu => ?_⟩
  rw [map_mul, ← hp S t ϑ hu, ← hp' S t ϑ hu]
  ring

theorem v964276 (h : w865603 u e) (v : Polynomial (MvPolynomial (Fin s) Ω)) (hvu : v ∣ u) :
    w865603 u fun S _ _ t ϑ => e S t ϑ / w818727.w809924 t ϑ v := by
  obtain ⟨n, p, hp⟩ := h
  obtain ⟨w, hu⟩ := hvu
  refine ⟨n + 1, p * w, fun S _ _ t ϑ hu' => ?_⟩
  have w573381 : w818727.w809924 t ϑ v ≠ 0 := by
    rw [hu, map_mul] at hu'
    exact left_ne_zero_of_mul hu'
  rw [map_mul, ← hp S t ϑ hu', hu, map_mul]
  field_simp
  ring

theorem v078602 {ι : Type} (F : Finset ι) (e : ι → w143274 Ω s) (h : ∀ i, w865603 u (e i)) :
    w865603 u fun S _ _ t ϑ => ∑ i ∈ F, e i S t ϑ := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using v456241 (u := u) 0
  | insert a F ha ih => simpa [Finset.sum_insert ha] using (h a).add ih

theorem aeval {ι : Type} (q : MvPolynomial ι ℤ) (x : ι → w143274 Ω s) (h : ∀ l, w865603 u (x l)) :
    w865603 u fun S _ _ t ϑ => MvPolynomial.aeval (fun l => x l S t ϑ) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using v456241 (u := u) a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p l hp => simpa using hp.mul (h l)

end w865603
end w818727

namespace w818727
variable {γ σ Ω : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field Ω] {s r : ℕ}

def w434912 (c : γ → Ω) : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) Ω :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun k => C (c k)) X)

omit [Fintype γ] in
theorem w524868 (c : γ → Ω) {S : Type} [Field S] [Algebra Ω S] (t : Fin s → S) (ϑ : S)
    (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    w809924 t ϑ (h.map (w434912 c)) = w930919 (algebraMap Ω S ∘ c) t ϑ h := by
  simp only [w809924, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, w930919]
  congr 1
  refine MvPolynomial.ringHom_ext (fun a => by simp) (fun k => ?_)
  cases k <;> simp [w434912, w021680]

def v796865 (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → Ω) : Polynomial (MvPolynomial (Fin s) Ω) :=
  (Polynomial.derivative 𝒮.W).map (w434912 c) * ∏ l, ((𝒮.A l).map (w434912 c) * 𝒮.B.map (w434912 c))

omit [Fintype γ] [DecidableEq σ] in
theorem w376664 (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → Ω) {S : Type} [Field S] [Algebra Ω S] (t : Fin s → S)
    (ϑ : S) : 𝒮.v703907 (algebraMap Ω S ∘ c) t ϑ ↔
      w809924 t ϑ (𝒮.W.map (w434912 c)) = 0 ∧ w809924 t ϑ (v796865 𝒮 c) ≠ 0 := by
  simp [w156643.v703907, w156643.v724479, v796865, w524868, Finset.prod_ne_zero_iff]

def w978851 (𝒮 : w156643 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c z : γ → Ω) (i : Fin r) :
    w143274 Ω s := fun S _ _ t ϑ => ∑ l, MvPolynomial.aeval (𝒮.v724479 (algebraMap Ω S ∘ c) t ϑ) (pderiv l (ρ i)) *
      (𝒮.v724479 (algebraMap Ω S ∘ c) t ϑ l * 𝒮.w481404 (algebraMap Ω S ∘ c) t ϑ (Sum.elim (algebraMap Ω S ∘ z) 0) l)

omit [Fintype γ] [DecidableEq σ] in
theorem w499106 (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → Ω) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    w865603 (v796865 𝒮 c) fun S _ _ t ϑ => w930919 (algebraMap Ω S ∘ c) t ϑ h :=
  (w865603.w809924 (h.map (w434912 c))).congr fun _ _ _ t ϑ _ => (w524868 c t ϑ h).symm

omit [Fintype γ] [DecidableEq σ] in
theorem w556799 (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → Ω) (l : σ ⊕ Fin r) :
    (𝒮.A l).map (w434912 c) ∣ v796865 𝒮 c ∧ 𝒮.B.map (w434912 c) ∣ v796865 𝒮 c := by
  have h := Finset.dvd_prod_of_mem (fun l => (𝒮.A l).map (w434912 c) * 𝒮.B.map (w434912 c))
    (Finset.mem_univ l)
  exact ⟨((dvd_mul_right _ _).trans h).trans (dvd_mul_left _ _),
    ((dvd_mul_left _ _).trans h).trans (dvd_mul_left _ _)⟩

omit [Fintype γ] [DecidableEq σ] in
theorem w538599 (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → Ω) (l : σ ⊕ Fin r) :
    w865603 (v796865 𝒮 c) fun S _ _ t ϑ => 𝒮.v724479 (algebraMap Ω S ∘ c) t ϑ l :=
  ((w499106 𝒮 c (𝒮.A l)).v964276 _ (w556799 𝒮 c l).2).congr fun _ _ _ t ϑ _ => by
    rw [w524868]; rfl

omit [DecidableEq σ] in
theorem w576177 (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c z : γ → Ω) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    w865603 (v796865 𝒮 c) fun S _ _ t ϑ =>
      𝒮.v739766 (algebraMap Ω S ∘ c) t ϑ (Sum.elim (algebraMap Ω S ∘ z) 0) f := by
  have hz : ∀ k : γ ⊕ Fin s, w865603 (v796865 𝒮 c) fun S _ _ _ _ => Sum.elim (algebraMap Ω S ∘ z) 0 k := fun k =>
    (w865603.w809924 (Polynomial.C (MvPolynomial.C (Sum.elim z 0 k)))).congr fun _ _ _ t ϑ _ => by
      cases k <;> simp [w809924]
  have hd : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), w865603 (v796865 𝒮 c) fun S _ _ t ϑ =>
      ∑ k : γ ⊕ Fin s, Sum.elim (algebraMap Ω S ∘ z) 0 k *
        w930919 (algebraMap Ω S ∘ c) t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b)) := fun h =>
    w865603.v078602 _ _ fun k => (hz k).mul (w499106 𝒮 c _)
  have hW' := (dvd_mul_right ((Polynomial.derivative 𝒮.W).map (w434912 c)) _ : _ ∣ v796865 𝒮 c)
  refine ((hd f).v121055 (((w499106 𝒮 c (Polynomial.derivative f)).mul (hd 𝒮.W)).v964276 _ hW')).congr
    fun _ _ _ t ϑ _ => ?_
  simp only [w156643.v739766, w524868]

omit [DecidableEq σ] in
theorem w991458 (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c z : γ → Ω) (l : σ ⊕ Fin r) :
    w865603 (v796865 𝒮 c) fun S _ _ t ϑ =>
      𝒮.w481404 (algebraMap Ω S ∘ c) t ϑ (Sum.elim (algebraMap Ω S ∘ z) 0) l :=
  (((w576177 𝒮 c z (𝒮.A l)).v964276 _ (w556799 𝒮 c l).1).v121055
    ((w576177 𝒮 c z 𝒮.B).v964276 _ (w556799 𝒮 c l).2)).congr fun _ _ _ t ϑ _ => by
      simp only [w156643.w481404, w524868]

omit [DecidableEq σ] in
theorem w434111 (𝒮 : w156643 γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c z : γ → Ω)
    (i : Fin r) : w865603 (v796865 𝒮 c) (w978851 𝒮 ρ c z i) :=
  w865603.v078602 _ _ fun l => (w865603.aeval _ _ (w538599 𝒮 c)).mul
    ((w538599 𝒮 c l).mul (w991458 𝒮 c z l))

end w818727

namespace w818727

theorem w364666 {Ω : Type} [Field Ω] {s : ℕ} (ϑ : AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))
    (p : Polynomial (MvPolynomial (Fin s) Ω)) :
    w809924 (fun j => algebraMap (MvPolynomial (Fin s) Ω) _ (X j)) ϑ p = Polynomial.aeval ϑ p := by
  rw [Polynomial.aeval_def, w809924, Polynomial.coe_eval₂RingHom]
  congr 1
  exact congrArg AlgHom.toRingHom
    (MvPolynomial.aeval_unique (IsScalarTower.toAlgHom Ω (MvPolynomial (Fin s) Ω) _)).symm

theorem w638314 (Ω : Type) [Field Ω] (s : ℕ) : AlgebraicIndependent Ω
    fun j : Fin s => algebraMap (MvPolynomial (Fin s) Ω) (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))
      (X j) := by
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin s) Ω)
      (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin s) Ω) (FractionRing (MvPolynomial (Fin s) Ω)), RingHom.coe_comp]
    exact (algebraMap (FractionRing (MvPolynomial (Fin s) Ω))
      (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω)))).injective.comp (IsFractionRing.injective _ _)
  exact (MvPolynomial.algebraicIndependent_X (Fin s) Ω).map'
    (f := IsScalarTower.toAlgHom Ω (MvPolynomial (Fin s) Ω) (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω))))
    hinj

end w818727

open w818727 in
theorem w299577 : w587623 := by
  intro w543663 w855606 w784412 hroots γ σ Ω _ _ _ _ _ _ s r 𝒮 ρ e c κ hc D hfg hvalid S' _ _ t ϑ hreg i
  let z : γ → Ω := fun k => (D ⟨c k, hc k⟩ : Ω)
  obtain ⟨n, p, hp⟩ := w434111 𝒮 ρ c z i
  let L := AlgebraicClosure (FractionRing (MvPolynomial (Fin s) Ω))
  let T : Fin s → L := fun j => algebraMap (MvPolynomial (Fin s) Ω) L (X j)
  obtain ⟨d, w826431, w958299⟩ := w458437 w543663 w855606 T (w638314 Ω s) κ hfg D
  have hgen : ∀ w769879 : L, Polynomial.aeval w769879 (𝒮.W.map (w434912 c)) = 0 →
      Polynomial.aeval w769879 (p * v796865 𝒮 c) = 0 := by
    intro w769879 hW
    rw [← w364666] at hW ⊢
    by_cases hu : w809924 T w769879 (v796865 𝒮 c) = 0
    · rw [map_mul, hu, mul_zero]
    have w537471 := (w376664 𝒮 c T w769879).2 ⟨hW, hu⟩
    have htan := w361681 w784412 𝒮 ρ (algebraMap Ω L ∘ c) T w769879 (algebraMap Ω L ∘ z) d
      (fun k => by
        simpa [IsScalarTower.algebraMap_apply κ Ω L] using w826431 ⟨c k, hc k⟩)
      w958299 w537471 (hvalid L T w769879 w537471).1 i
    have h := hp L T w769879 hu
    rw [show w978851 𝒮 ρ c z i L T w769879 = 0 from htan, mul_zero] at h
    rw [map_mul, ← h, zero_mul]
  obtain ⟨hW, hu⟩ := (w376664 𝒮 c t ϑ).1 hreg
  have hP := hroots Ω s _ _ (𝒮.monic.map _) hgen S' t ϑ hW
  have hp0 : w809924 t ϑ p = 0 := by
    have : w809924 t ϑ (p * v796865 𝒮 c) = 0 := hP
    simpa [hu] using this
  have h := hp S' t ϑ hu
  rw [hp0] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hu)

end w439130.v262029.w988133.v645707
