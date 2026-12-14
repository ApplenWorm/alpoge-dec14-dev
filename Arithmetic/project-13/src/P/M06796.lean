import P.M69566

section

noncomputable section
namespace w439130.V.v801307.w739217
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217

section Substitution
variable {γ α α' ι S T : Type} [CommRing S] [CommRing T]

theorem w283736 (k : α → α') (f : ι → MvPolynomial α S) (P : MvPolynomial ι ℤ) :
    rename k (aeval f P) = aeval (rename k ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

theorem w420577 (f : S →+* T) (c : γ → S) (P : MvPolynomial (γ ⊕ α) ℤ) :
    map f (specialize c P) = specialize (f ∘ c) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specialize]
  | add P Q hP hQ => simp_all [specialize]
  | mul_X P i hP =>
    rcases i with g | l <;> simp_all [specialize]

theorem w380003 (c : γ → S) (k : α → α') (P : MvPolynomial (γ ⊕ α) ℤ) :
    specialize c (rename (Sum.map id k) P) = rename k (specialize c P) := by
  simp only [specialize, aeval_rename, w283736]
  refine congrArg (fun f => aeval f P) ?_
  funext x
  rcases x with g | a <;> simp

theorem w071000 {σ : Type} (c : γ → S) (k : σ → α) (Q : MvPolynomial σ ℤ) :
    specialize c (rename (Sum.inr ∘ k) Q) = rename k (map (Int.castRingHom S) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [specialize]
  | add P Q hP hQ => simp_all [specialize]
  | mul_X P i hP => simp_all [specialize]

end Substitution

section w988133
variable {γ α β σ μ R : Type} [CommRing R]

def w824710 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
    (a E : ℕ)
    (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (γ ⊕ v409706 α β μ) ℤ
  | .inl l => rename (Sum.map id (Sum.inl ∘ Sum.inl)) den * X (.inr (.inl (.inr l))) -
      rename (Sum.map id (Sum.inl ∘ Sum.inl)) (num l)
  | .inr (.inl false) => X (.inr (.inr (.inl 1))) - X (.inr (.inr (.inl 0))) * rename
                           (Sum.map id (Sum.inl ∘ Sum.inl)) den
  | .inr (.inl true) => X (.inr (.inr (.inl 2))) - X (.inr (.inl (.inl u))) ^ a * X
                          (.inr (.inr (.inl 1))) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (.inr (b, i, true))))) -
      (X (.inr (.inr (.inr (.inl b)))) * rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e)
          (monomial (mon i) 1) +
        X (.inr (.inr (.inl 3))) * X (.inr (.inr (.inr (.inr (b, i, false))))))

theorem w878584 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α)
    (a E : ℕ) (mon : μ → σ →₀ ℕ) (c : γ → R) (q : β ⊕ Bool ⊕ μ × μ) :
    specialize c (w824710 den num e u a E mon q) =
      w101214 (specialize c den) (fun l => specialize c (num l)) e u a E mon q := by
  have hX : ∀ v : v409706 α β μ, specialize c
      (X (Sum.inr v) : MvPolynomial (γ ⊕ v409706 α β μ) ℤ) = X v := fun v => by
    simp [specialize]
  have hsub : ∀ P Q : MvPolynomial (γ ⊕ v409706 α β μ) ℤ, specialize c (P - Q) =
      specialize c P - specialize c Q :=
    fun P Q => map_sub _ P Q
  have w081924 : ∀ P Q : MvPolynomial (γ ⊕ v409706 α β μ) ℤ, specialize c (P + Q) =
      specialize c P + specialize c Q :=
    fun P Q => map_add _ P Q
  have hmul : ∀ P Q : MvPolynomial (γ ⊕ v409706 α β μ) ℤ, specialize c (P * Q) =
      specialize c P * specialize c Q :=
    fun P Q => map_mul _ P Q
  have w462571 : ∀ (P : MvPolynomial (γ ⊕ v409706 α β μ) ℤ) (m : ℕ), specialize c (P ^ m) =
      specialize c P ^ m :=
    fun P m => map_pow _ P m
  rcases q with l | b | ⟨b, i⟩
  · simp only [w824710, w101214, hsub, hmul, hX, w380003]
  · cases b <;> simp only [w824710, w101214, hsub, hmul, w462571, hX, w380003]
  · simp only [w824710, w101214, hsub, w081924, hmul, hX]
    rw [show (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e : σ → γ ⊕ v409706 α β μ) =
        Sum.inr ∘ (Sum.inl ∘ Sum.inl ∘ e) from rfl,
      w071000]
    simp

end w988133

end w439130.V.v801307.w739217

end

end

section

noncomputable section
namespace w439130.V.v801307
open MvPolynomial NumberField Module w351061 w439130.w966260.v542217 Height
open w439130.v896959 (w168457 w627752)

namespace w817985

section Height
variable {F : Type} [Field F] [NumberField F]

theorem w570976 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos

theorem w695033 : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
  exact_mod_cast totalWeight_eq_finrank F

theorem w158926 : ht (0 : F) = 0 := by unfold ht; rw [logHeight₁_zero, zero_div]

theorem w658758 : ht (1 : F) = 0 := by unfold ht; rw [logHeight₁_one, zero_div]

theorem w080101 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := w570976 (F := F)
  have h := logHeight₁_add_le x y
  rw [w695033] at h
  unfold ht
  rw [show Real.log 2 = finrank ℚ F * Real.log 2 / finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

theorem w748277 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le x y

theorem w212495 (x : F) : ht x⁻¹ = ht x := by unfold ht; rw [logHeight₁_inv]

theorem w879351 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  have h := w748277 x y⁻¹
  rwa [w212495] at h

end Height

theorem w648566 {γ S : Type} [Fintype γ] [CommSemiring S] {g : MvPolynomial γ S}
    {a : γ →₀ ℕ}
    (ha : a ∈ g.support) : a.degree ≤ g.totalDegree := by
  have h := le_totalDegree ha
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  rwa [Finsupp.degree_eq_sum]

theorem w371208 {γ S R : Type} [Fintype γ] [CommSemiring S] [CommRing R] (f : S →+* R)
    (g : MvPolynomial γ S) (D : ℕ) (hD : g.totalDegree ≤ D) (N : R) (x : γ → R) :
    N ^ D * eval₂ f x g = ∑ a ∈ g.support, f (g.coeff a) * N ^ (D - a.degree) * ∏ i,
        (N * x i) ^ a i := by
  rw [eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have w795580 : a.degree ≤ D := (w648566 ha).trans hD
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
  rw [show N ^ D = N ^ (D - a.degree) * N ^ a.degree by rw [← pow_add, Nat.sub_add_cancel w795580]]
  ring

theorem w890621 {F γ ι : Type} [Field F] [NumberField F] (c : γ → 𝓞 F) (x : ι → 𝓞 F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    algebraMap (𝓞 F) F (w021680 c x P) = w021680 (fun g => algebraMap (𝓞 F) F (c g))
        (fun l => algebraMap (𝓞 F) F (x l)) P := by
  unfold w021680
  simp only [coe_eval₂Hom]
  rw [eval₂_comp_left, Sum.comp_elim]
  congr 1

theorem w302894 {σ F : Type} [Fintype σ] [Field F] [NumberField F] (w727006 : w291650)
    {κ : ℕ} {r : ℝ}
    (P : Option σ → 𝓞 F) (N : 𝓞 F) (hN : N ≠ 0) (y : σ → 𝓞 F) (t : σ → F) (hP0 : P none = N)
    (hPs : ∀ l, P (some l) = y l) (hy : ∀ l, algebraMap (𝓞 F) F (y l) = algebraMap (𝓞 F) F N * t l)
    (h : w094033 κ r P) : w739731 κ r t := by
  classical
  obtain ⟨H, w152520, w725063, w069535, w189446⟩ := h
  have w795580 : ∀ a ∈ H.support, a.degree = κ := fun a ha =>
    by_contra fun w713276 => (mem_support_iff.mp ha) (w725063.coeff_eq_zero w713276)
  have hsplit : ∀ a : Option σ →₀ ℕ, a.degree = a none + ∑ l, a.some l := fun a => by
    rw [Finsupp.degree_eq_sum, Fintype.sum_option]
    simp only [Finsupp.some_apply]
  have hinj : ∀ a ∈ H.support, ∀ b ∈ H.support, a.some = b.some → a = b := by
    intro a ha b hb hab
    ext o
    cases o with
    | none =>
      have h1 := hsplit a
      have h2 := hsplit b
      rw [w795580 a ha, hab] at h1
      rw [w795580 b hb] at h2
      omega
    | some l => rw [← Finsupp.some_apply, hab, Finsupp.some_apply]
  set H' : MvPolynomial σ F := ∑ a ∈ H.support,
      monomial a.some (algebraMap (𝓞 F) F (H.coeff a)) with w837062
  have hcoeff : ∀ b, H'.coeff b = 0 ∨ ∃ a ∈ H.support, H'.coeff b =
      algebraMap (𝓞 F) F (H.coeff a) := by
    intro b
    rw [w837062, coeff_sum]
    by_cases hb : ∃ a ∈ H.support, a.some = b
    · obtain ⟨a0, ha0, hab⟩ := hb
      refine Or.inr ⟨a0, ha0, ?_⟩
      rw [Finset.sum_eq_single_of_mem a0 ha0 fun a ha w713276 => ?_]
      · rw [coeff_monomial, ite_eq_left hab]
      · rw [coeff_monomial, ite_eq_right fun h => w713276 (hinj a ha a0 ha0 (h.trans hab.symm))]
    · refine Or.inl (Finset.sum_eq_zero fun a ha => ?_)
      rw [coeff_monomial, ite_eq_right fun h => hb ⟨a, ha, h⟩]
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 ∈ H.support := by
    obtain ⟨a0, h⟩ := ne_zero_iff.mp w152520
    exact ⟨a0, mem_support_iff.mpr h⟩
  have hr : 0 ≤ r := (((w727006 F).2 (H.coeff a0) 0).2.2.2.1).trans (w069535 a0)
  refine ⟨H', ?_, ?_, ?_, ?_⟩
  · intro h0
    have hc : H'.coeff a0.some = (0 : MvPolynomial σ F).coeff a0.some := by rw [h0]
    rw [w837062, coeff_sum, Finset.sum_eq_single_of_mem a0 ha0 fun a ha w713276 => ?_, coeff_monomial,
        ite_eq_left rfl] at hc
    · exact (mem_support_iff.mp ha0) (IsFractionRing.injective (𝓞 F) F (by rw [hc]; simp))
    · rw [coeff_monomial, ite_eq_right fun h => w713276 (hinj a ha a0 ha0 h)]
  · refine (totalDegree_finsetSum _ _).trans
        (Finset.sup_le fun a ha => (totalDegree_monomial_le _ _).trans ?_)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← w795580 a ha, hsplit a]
    simp only [id_eq]
    omega
  · intro b
    rcases hcoeff b with h | ⟨a, _, h⟩
    · rw [h, w817985.w158926]; exact hr
    · rw [h]; exact (((w727006 F).2 (H.coeff a) 0).2.2.2.2.2.1).trans (w069535 a)
  · have key : algebraMap (𝓞 F) F (eval P H) = algebraMap (𝓞 F) F N ^ κ * eval t H' := by
      rw [eval_eq', map_sum, w837062, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, map_prod,
          Fintype.prod_option]
      simp only [map_pow, hP0, hPs, hy, Finsupp.some_apply, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      have hk : a none + ∑ l, a (some l) = κ := by
        rw [← w795580 a ha, hsplit a]; simp only [Finsupp.some_apply]
      rw [← hk, pow_add]
      ring
    rw [w189446, map_zero] at key
    have hN' : algebraMap (𝓞 F) F N ≠ 0 :=
        fun h => hN (IsFractionRing.injective (𝓞 F) F (by rw [h, map_zero]))
    exact (mul_eq_zero.mp key.symm).resolve_left (pow_ne_zero _ hN')

theorem w980571 {ι φ F : Type} [Fintype φ] [Field F] (A : ℕ) (x : v810589 ι φ → F) (D : F)
    (B : φ → F)
    (hD : D ≠ 0) (hB : ∀ f, B f ≠ 0) (j : Fin 4) (s : Bool) :
    w604323 A x D B j s = (∏ f, B f) * ∑ f,
        x (.inr (.inl (f, j))) * x (v810589.v796865 f s) ^ A / (B f / D) := by
  classical
  unfold w604323
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ f)]
  field_simp [hB f, hD]

end w817985

end w439130.V.v801307

end

end
