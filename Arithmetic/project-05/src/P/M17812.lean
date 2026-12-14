module
public import P.M86413
public import P.M10844
public import P.M12867

@[expose] public section

noncomputable section
namespace w387988.w430892.w840643
open MvPolynomial Module

variable (S : w192698) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  (k' : IntermediateField ℚ Ω) (ξ : Fin (S.r + 1) → Ω)

def w401966 : Fin (S.r + 1) → IntermediateField.adjoin k' (Set.range ξ) :=
  fun l => ⟨ξ l, IntermediateField.subset_adjoin k' _ ⟨l, rfl⟩⟩

theorem w954897 (f : S.k →+* k') (hf : ∀ a, (f a : Ω) = algebraMap S.k Ω a)
    (p : MvPolynomial (Fin (S.r + 1)) S.k) :
    ((aeval (w401966 S k' ξ) (map f p) : IntermediateField.adjoin k' (Set.range ξ)) : Ω) = aeval ξ p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [hf]
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, map_X, aeval_X, IntermediateField.coe_mul, hp]; rfl

theorem w091602 (D : Derivation S.E Ω Ω) (hk : ∀ x ∈ k', D x = 0)
    (hξ : ∀ l, D (ξ l) ∈ IntermediateField.adjoin k' (Set.range ξ)) {x : Ω}
    (hx : x ∈ IntermediateField.adjoin k' (Set.range ξ)) : D x ∈ IntermediateField.adjoin k' (Set.range ξ) := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact hξ l
  | algebraMap c =>
    rw [show D (algebraMap k' Ω c) = 0 from hk _ c.2]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

set_option maxHeartbeats 800000 in
theorem w019431 (w190408 : w215539) (hΛ : ∀ b, S.ω.Λ b = ∅) (K : Type) [Field K]
    [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K) (hgen : S.ω.v079265 o₁ ζ)
    {P : S.G.v294081 Ω} {o : Fin (S.r + 1)} (w660186 : S.ω.w402805 o ξ) (hP : P.v753664 ξ) (f : S.k →+* k')
    (hf : ∀ a, (f a : Ω) = algebraMap S.k Ω a) {n : ℕ} (D : Fin n → Derivation S.E Ω Ω)
    (e : Fin n → Fin S.ω.g → S.E) (σ : Fin n → Fin S.ω.g) (hδ : ∀ i j, e i (σ j) = if i = j then 1 else 0)
    (he : ∀ i a, algebraMap S.E Ω (e i a) ∈ k')
    (w863052 : ∀ i, S.w911943 (D i) P = fun a => algebraMap S.E Ω (e i a)) (w732115 : ∀ i, ∀ x ∈ k', D i x = 0)
    (w477261 : ∀ D' : Derivation S.E Ω Ω, (∀ x ∈ k', D' x = 0) → D' = ∑ s, S.w911943 D' P (σ s) • D s) :
    ∃ (Φ : (S.ω.v288993 f).w126505 o (w401966 S k' ξ)) (a : Fin Φ.n → Fin S.ω.g),
      (∀ i j, Φ.e i (a j) = if i = j then 1 else 0) ∧
        ∀ i l, ∃ j, (Φ.D i (w401966 S k' ξ l) : Ω) = D j (ξ l) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  let K' := IntermediateField.adjoin k' (Set.range ξ)
  let w005195 := w401966 S k' ξ
  have w000881 := w954897 S k' ξ f hf
  have w012825 : (S.ω.v288993 f).w402805 o w005195 :=
    ⟨w660186.1, Subtype.ext w660186.2.1, fun i => Subtype.ext ((w000881 (S.ρ i)).trans (w660186.2.2 i))⟩
  obtain ⟨d, hd⟩ := w190408 S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.spanning S.closed K o₁ ζ hgen o (hΛ o)
  have w258240 : ∀ i l, D i (ξ l) ∈ K' := by
    intro i l
    have h := hd Ω ξ w660186 ((D i).restrictScalars S.k) l
    simp only [Derivation.coe_restrictScalars] at h
    rw [h]
    refine K'.sum_mem fun a _ => K'.mul_mem ?_ ?_
    · have w573381 : S.ω.v080867 a o ξ (D i) = algebraMap S.E Ω (e i a) := by
        rw [← congrFun (w863052 i) a, w120989 S w660186 hP]
        rfl
      rw [w573381]
      exact K'.algebraMap_mem (⟨_, he i a⟩ : k')
    · rw [← w000881]
      exact (aeval w005195 (map f (d a l))).2
  have w730030 : ∀ i, ∀ x ∈ K', D i x ∈ K' := fun i x hx =>
    w091602 S k' ξ (D i) (w732115 i) (w258240 i) hx
  let R : Fin n → Derivation k' K' K' := fun i =>
    { toFun := fun x => ⟨D i x, w730030 i x x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (D i) (x : Ω) y)
      map_smul' := fun c x => Subtype.ext (by
        change D i ((c : Ω) * x) = (c : Ω) * D i x
        rw [Derivation.leibniz, w732115 i _ c.2, smul_zero, add_zero, smul_eq_mul])
      map_one_eq_zero' := Subtype.ext (D i).map_one_eq_zero
      leibniz' := fun x y => Subtype.ext (by
        change D i ((x : Ω) * y) = (x : Ω) * D i y + (y : Ω) * D i x
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]) }
  have w012739 : ∀ (E : Derivation k' K' K') a,
      (((S.ω.v288993 f).v080867 a o w005195 E : K') : Ω) = ∑ l, aeval ξ (S.ω.c a o l) * (E (w005195 l) : Ω) := by
    intro E a
    have hc : ∀ l, (S.ω.v288993 f).c a o l = map f (S.ω.c a o l) := fun l => rfl
    have w597734 : ∀ p, ((aeval w005195 (map f p) : K') : Ω) = aeval ξ p := w000881
    unfold w473788.v080867
    rw [IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [IntermediateField.coe_mul, hc, w597734]
  let e' : Fin n → Fin S.ω.g → k' := fun i a => ⟨_, he i a⟩
  have w422789 : ∀ i j, e' i (σ j) = if i = j then 1 else 0 := fun i j => by
    apply Subtype.ext
    change algebraMap S.E Ω (e i (σ j)) = _
    rw [hδ i j]
    split_ifs <;> simp
  have w263418 : ∀ i a, (S.ω.v288993 f).v080867 a o w005195 (R i) = algebraMap k' K' (e' i a) := by
    intro i a
    apply Subtype.ext
    rw [w012739, IntermediateField.coe_algebraMap_apply]
    have h1 : ∑ l, aeval ξ (S.ω.c a o l) * ((R i (w005195 l) : K') : Ω) = ∑ l, aeval ξ (S.ω.c a o l) * D i (ξ l) := rfl
    rw [h1, ← w120989 S w660186 hP (D i) a, w863052 i]
    rfl
  let val : Derivation k' K' K' →ₗ[K'] (Fin S.ω.g → K') :=
    { toFun := fun E a => (S.ω.v288993 f).v080867 a o w005195 E
      map_add' := fun E E' => by
        funext a
        simp [w473788.v080867, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c E => by
        funext a
        simp [w473788.v080867, Finset.mul_sum, mul_left_comm] }
  have hli : LinearIndependent K' R := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrFun (congrArg val hc) (σ j)
    have hR : ∀ i, val (R i) (σ j) = if i = j then 1 else 0 := fun i => by
      refine (w263418 i (σ j)).trans ?_
      rw [w422789]
      split_ifs <;> simp
    simpa [map_sum, hR] using h
  have w881833 : ∀ (c : Fin n → Ω) (t : Ω), (∑ s, c s • D s) t = ∑ s, c s * D s t := fun c t => by
    change ((∑ s, c s • D s : Derivation S.E Ω Ω) : Ω →ₗ[S.E] Ω) t = _
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    rfl
  have w591984 : ∀ (c : Fin n → K') (x : K'), ((∑ s, c s • R s) x : Ω) = ∑ s, (c s : Ω) * D s x := by
    intro c x
    change (((∑ s, c s • R s : Derivation k' K' K') : K' →ₗ[k'] K') x : Ω) = _
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply, IntermediateField.coe_sum]
    rfl
  have w217862 : ⊤ ≤ Submodule.span K' (Set.range R) := by
    intro E _
    obtain ⟨D₁, w731726⟩ := w671996.w924966 (E := k') (C := K') (K := Ω) E
    have w855273 : ∀ s : S.E, D₁.restrictScalars ℚ (algebraMap S.E Ω s) = 0 := fun s => by
      have hs : IsAlgebraic S.k (algebraMap S.E Ω s) := (Algebra.IsAlgebraic.isAlgebraic s).algebraMap
      exact w671996.w787316 (D₁.restrictScalars ℚ) (hs.restrictScalars_of_isIntegral ℚ)
    obtain ⟨D', hD'⟩ := w671996.w141057 (E := ℚ) (C := S.E) (K := Ω) (D₁.restrictScalars ℚ) w855273
    have w149569 : ∀ x ∈ k', D' x = 0 := fun x hx => by
      rw [hD']
      exact D₁.map_algebraMap (⟨x, hx⟩ : k')
    have w153236 : ∀ s, S.w911943 D' P (σ s) = (val E (σ s) : Ω) := by
      intro s
      rw [w120989 S w660186 hP]
      refine Eq.trans ?_ (w012739 E (σ s)).symm
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hD']
      exact congrArg _ (w731726 (w005195 l))
    have hE : E = ∑ s, val E (σ s) • R s := by
      ext x
      rw [w591984]
      have h := congrArg (fun D'' : Derivation S.E Ω Ω => D'' x) (w477261 D' w149569)
      rw [hD', w881833] at h
      have h2 : D₁ (x : Ω) = (E x : Ω) := w731726 x
      have h3 : (D₁.restrictScalars ℚ) (x : Ω) = D₁ x := rfl
      rw [← h2, ← h3, h]
      exact Finset.sum_congr rfl fun s _ => by rw [w153236]
    rw [hE]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have hadj : IntermediateField.adjoin k' (Set.range w005195) = ⊤ :=
    w067298 K'.val w005195 fun z => z.2
  have w214820 := w473788.w705280 w190408 S.homogeneous S.ω S.G S.spanning S.closed K o₁ ζ hgen hΛ f o w005195
    w012825
  have w008990 : ∀ i a, (S.ω.v288993 f).v080867 a o w005195 (Basis.mk hli w217862 i) = algebraMap k' K' (e' i a) := by
    intro i a
    rw [Basis.mk_apply]
    exact w263418 i a
  have hreg : ∀ b, (S.ω.v288993 f).Λ b = ∅ → ∀ i l,
      Basis.mk hli w217862 i (w005195 l / w005195 b) ∈ Algebra.adjoin k' (Set.range fun j => w005195 j / w005195 b) := by
    intro b _ i l
    rw [Basis.mk_apply]
    exact w214820 (R i) (fun a => ⟨e' i a, (w263418 i a).symm⟩) b l
  have hind : LinearIndependent k' e' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    have := congrFun hc (σ s)
    simpa [Finset.sum_apply, w422789] using this
  exact ⟨⟨w012825, hadj, n, Basis.mk hli w217862, e', hind, w008990, hreg⟩, σ, w422789, fun i l =>
    ⟨i, by rw [Basis.mk_apply]; rfl⟩⟩

end w387988.w430892.w840643
