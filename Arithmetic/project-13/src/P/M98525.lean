import P.M22686
import P.M13424

section

noncomputable section
namespace w439130.v262029.w988133.w233111
open MvPolynomial

namespace w681319

theorem w881683 {R K : Type} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [Field K]
    (f : R →+* K) (hf : Function.Injective f) {ϑ : K} {p b : Polynomial R} (hp : Irreducible p)
    (hp0 : 0 < p.natDegree) (w898904 : p.eval₂ f ϑ = 0) (hb : b ≠ 0) (w640696 : b.eval₂ f ϑ = 0) :
    p.natDegree ≤ b.natDegree := by
  let : Algebra (FractionRing R) K := (IsFractionRing.lift hf).toAlgebra
  have hcomp : ∀ q : Polynomial R,
      Polynomial.aeval ϑ (q.map (algebraMap R (FractionRing R))) = q.eval₂ f ϑ := by
    intro q
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    congr 1
    ext r
    exact IsFractionRing.lift_algebraMap hf r
  have hinj : Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective _ _
  have hirr : Irreducible (p.map (algebraMap R (FractionRing R))) :=
    ((hp.isPrimitive hp0.ne').irreducible_iff_irreducible_map_fraction_map).1 hp
  have w159613 := minpoly.eq_of_irreducible hirr (by rw [hcomp]; exact w898904)
  have hb' : b.map (algebraMap R (FractionRing R)) ≠ 0 := by
    rwa [Ne, Polynomial.map_eq_zero_iff hinj]
  have hle := minpoly.degree_le_of_ne_zero (FractionRing R) ϑ hb' (by rw [hcomp]; exact w640696)
  have hlc : (p.map (algebraMap R (FractionRing R))).leadingCoeff⁻¹ ≠ 0 :=
    inv_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hirr.ne_zero)
  rw [← w159613, Polynomial.degree_mul_C hlc] at hle
  have := Polynomial.natDegree_le_natDegree hle
  rwa [Polynomial.natDegree_map_eq_of_injective hinj,
      Polynomial.natDegree_map_eq_of_injective hinj] at this

theorem w809890 {A K : Type} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A]
    [Field K] (φ : A →+* K) {W : A} (hW : W ≠ 0) (hφ : φ W = 0) :
    ∃ V, Irreducible V ∧ V ∣ W ∧ φ V = 0 := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hW
  have hu' : φ (UniqueFactorizationMonoid.factors W).prod = 0 := by
    rw [← hu, map_mul] at hφ
    exact (mul_eq_zero.1 hφ).resolve_right (u.isUnit.map φ).ne_zero
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hu'
  obtain ⟨V, hV, hV0⟩ := hu'
  exact ⟨V, UniqueFactorizationMonoid.irreducible_of_factor V hV,
    UniqueFactorizationMonoid.dvd_of_mem_factors hV, hV0⟩

theorem w468602 {s : ℕ} {F K : Type} [Field F] [Field K] [Algebra F K] (ϑ : K)
    (t : Fin s → K)
    (V : MvPolynomial (Option (Fin s)) F) :
    (optionEquivLeft F (Fin s) V).eval₂ (aeval t).toRingHom ϑ =
        aeval (fun o : Option (Fin s) => o.elim ϑ t) V := by
  have key : (Polynomial.eval₂RingHom (aeval t).toRingHom ϑ).comp
      (optionEquivLeft F (Fin s)).toRingEquiv.toRingHom =
          (aeval (fun o : Option (Fin s) => o.elim ϑ t)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
    · simp [optionEquivLeft_C]
    · cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact congrArg (fun g : MvPolynomial (Option (Fin s)) F →+* K => g V) key

end w681319

open w681319 in
theorem w711272 : w681319 := by
  intro s F K _ _ _ W ϑ t hW ht w074644
  set φ := aeval (R := F) (fun o : Option (Fin s) => o.elim ϑ t) with hφ
  obtain ⟨V₀, w675621, w252441, w846249⟩ := w809890 φ.toRingHom hW w074644
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 w675621.ne_zero
  set V := C (V₀.coeff α)⁻¹ * V₀ with w885043
  have hunit : IsUnit (C (V₀.coeff α)⁻¹ : MvPolynomial (Option (Fin s)) F) :=
    (isUnit_iff_ne_zero.2 (inv_ne_zero hα)).map C
  have hirr : Irreducible V := (irreducible_isUnit_mul hunit).2 w675621
  have w993341 : φ V = 0 := by
    rw [w885043, map_mul]
    exact mul_eq_zero_of_right _ w846249
  have hinj : Function.Injective (aeval (R := F) t) := ht
  set p := optionEquivLeft F (Fin s) V with hp
  have hpdeg : p.natDegree = V.degreeOf none := natDegree_optionEquivLeft F V
  have w898904 : p.eval₂ (aeval t).toRingHom ϑ = 0 := by rw [hp, w468602]; exact w993341
  have w184845 : Irreducible p := (MulEquiv.irreducible_iff
      (optionEquivLeft F (Fin s)).toMulEquiv).2 hirr
  have hpos : 0 < V.degreeOf none := by
    rw [← hpdeg, Nat.pos_iff_ne_zero]
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C] at w898904
    have hc : p.coeff 0 = 0 := hinj (by simpa using w898904)
    have : p = 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    exact w184845.ne_zero this
  refine ⟨V, ?_, ⟨α, ?_⟩, w993341, hpos, fun b w303083 w640696 => ?_⟩
  · refine dvd_trans ⟨C (V₀.coeff α), ?_⟩ w252441
    rw [w885043, mul_comm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hα, map_one, one_mul]
  · rw [w885043, coeff_C_mul, inv_mul_cancel₀ hα]
  · by_contra hb
    have := w881683 (aeval t).toRingHom hinj w184845 (hpdeg ▸ hpos) w898904 hb w640696
    omega

end w439130.v262029.w988133.w233111

end

end

section

noncomputable section
namespace w439130.v262029.w988133.w233111
open MvPolynomial NumberField w351061 w439130.V w439130.V.w618655 w439130.V.v817492 w439130.V.v621234 w439130.V.w972680
open w439130.V.w214750.v126221 (subst w030355)
open w439130.V.w214750 (v547350)
open w439130.w966260.Core (v827334)
open Fintype (card)

def w732440 : Prop := w030355 →
    ∀ (F γ ι : Type) (s : ℕ) [Field F] [NumberField F] [Fintype ι]
  (c : γ → F) (e : Fin s ↪ ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F),
  w991101 (Finset.univ.map e) (fun i => subst c (ρ i)) x →
    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x' : ι → K) (z : v294081 K F), v547350 z ∧
      (∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f) ∧
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) ∧
      w991101 (Finset.univ.map e) (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' ∧
          AlgebraicIndependent F (x' ∘ e)

def w424204 : Prop := ∀ (g s : ℕ) (F γ : Type) [Field F] [NumberField F] [Fintype γ]
    (c : γ → F)
  (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F), v992012 g q → subst c q ≠ 0 →
      aeval t (subst c q) = 0 →
    w739731 g ((g + 1) * (1 + ∑ k, ht (c k))) t

def w642445 (G : ℕ → ℕ) : Prop := ∀ (g s : ℕ) (F K γ ι Ψ : Type) [Field F] [CharZero F]
    [Field K] [Algebra F K]
  [Fintype γ] [Fintype ι] [Fintype Ψ] (c : γ → F) (e : Fin s ↪ ι) (x : ι → K)
      (θ : MvPolynomial (γ ⊕ ι) ℤ)
  (W B : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (A : ι → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
  (num den : Ψ → MvPolynomial (γ ⊕ ι) ℤ), 0 < s → card γ + card ι + card Ψ ≤ g → v992012 g θ →
      w596923 g W →
  w596923 g B → (∀ l, w596923 g (A l)) → W.Monic → AlgebraicIndependent F (x ∘ e) →
      (∀ l, x l ≠ 0) →
  (∀ f, v992012 g (num f) ∧ v992012 g (den f) ∧ w021680 (algebraMap F K ∘ c) x (num f) ≠ 0 ∧
    w021680 (algebraMap F K ∘ c) x (den f) ≠ 0) →
  w930919 (algebraMap F K ∘ c) (x ∘ e) (w021680 (algebraMap F K ∘ c) x θ) W = 0 →
  v896987 (algebraMap F K ∘ c) (x ∘ e) (w021680 (algebraMap F K ∘ c) x θ) W →
  w930919 (algebraMap F K ∘ c) (x ∘ e) (w021680 (algebraMap F K ∘ c) x θ) B ≠ 0 →
  (∀ l, w930919 (algebraMap F K ∘ c) (x ∘ e) (w021680 (algebraMap F K ∘ c) x θ) B * x l =
    w930919 (algebraMap F K ∘ c) (x ∘ e) (w021680 (algebraMap F K ∘ c) x θ) (A l)) →
    ∃ (Φ : Type) (_ : Fintype Φ) (𝓜 : v827334 γ s Φ Unit) (v : Φ → K) (co : ι → Φ) (sym : Ψ → Φ),
      v225906 (G^[4] g) 𝓜 (v064536 c) ∧ 𝓜.W = W ∧
      w884527 𝓜 (algebraMap F K ∘ c) (x ∘ e) (w021680 (algebraMap F K ∘ c) x θ) v ∧ v ∘ co = x ∧
      ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
          w094771 (v064536 c) c'' →
        w884527 𝓜 c'' T Θ v' → v' ∘ co ∘ e = T ∧
          (∀ f, IsUnit (w021680 c'' (v' ∘ co) (den f)) ∧
            v' (sym f) * w021680 c'' (v' ∘ co) (den f) = w021680 c'' (v' ∘ co) (num f)) ∧
          ∀ h, w021680 (algebraMap F K ∘ c) x h = 0 → w021680 c'' (v' ∘ co) h = 0

def w238437 : Prop := w556898 → w123252 → ∀ a G, w976274 a G →
    w481856 G → w642445 G

end w439130.v262029.w988133.w233111

end

end

section

noncomputable section
namespace w439130.v262029.w988133.w233111
open MvPolynomial Matrix w439130.V w439130.V.w618655
open w439130.V.w214750.v126221 (subst w030355)
open w439130.V.w214750 (v547350)

namespace w895891

def v882934 {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F]
    (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) : Matrix {l // l ∉ T} {l // l ∉ T} F :=
  Matrix.of fun i j => aeval x (pderiv (j : ι) (ρ i))

theorem w732418 {ι K : Type} [Fintype ι] [DecidableEq ι] [CommRing K] (T : Finset ι)
    (v a : ι → K)
    (w573381 : ∀ l ∈ T, v l = 0) : ∑ l, v l * a l = ∑ l : {l // l ∉ T}, v l * a l := by
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T),
      Finset.sum_eq_zero (fun l _ => by rw [w573381 l l.2, zero_mul]),
    zero_add]

theorem w725636 {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F] [Algebra R F]
    (T : Finset ι)
    (ρ : ι → MvPolynomial ι R) (x : ι → F) :
    w991101 T ρ x ↔ (∀ i ∉ T, aeval x (ρ i) = 0) ∧ (v882934 T ρ x).det ≠ 0 := by
  have key : ∀ v : ι → F, (∀ l ∈ T, v l = 0) → ∀ i : {l // l ∉ T},
      ∑ l, v l * aeval x (pderiv l (ρ i)) = (v882934 T ρ x *ᵥ fun l => v l) i := by
    intro v w573381 i
    rw [w732418 T v _ w573381]
    simp only [v882934, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine and_congr_right fun _ => ⟨fun h w557112 => ?_, fun w557112 v w573381 hrows => ?_⟩
  · obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr w557112
    set v : ι → F := fun l => if hl : l ∈ T then 0 else w ⟨l, hl⟩
    have w674706 : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have hvw : (fun l : {l // l ∉ T} => v l) = w := funext fun l => by simp [v, l.2]
    have w573381 : v = 0 := h v w674706 fun i hi => by rw [key v w674706 ⟨i, hi⟩, hvw, hw]; rfl
    exact hw0 (funext fun j => by simpa [v, j.2] using congrFun w573381 j)
  · have hw : (v882934 T ρ x *ᵥ fun l => v l) = 0 := funext fun i => by
      rw [← key v w573381 i]; exact hrows i i.2
    have hw0 : (fun l : {l // l ∉ T} => v l) = 0 := by
      by_contra w713276
      exact w557112 (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, w713276, hw⟩)
    funext l
    by_cases hl : l ∈ T
    · exact w573381 l hl
    · exact congrFun hw0 ⟨l, hl⟩

theorem w164211 {π ι K : Type} [CommRing K] (p : π → K) (x : ι → K)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    aeval x (subst p f) = aeval (Sum.elim p x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => simp only [subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf => simp only [subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem w772353 {π ι F K : Type} [CommRing F] [CommRing K] [Algebra F K] (c : π → F)
    (f : MvPolynomial (π ⊕ ι) ℤ) : subst (algebraMap F K ∘ c) f =
        map (algebraMap F K) (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add f g hf hg => simp only [subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf => simp only [subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem w958761 {F K ι : Type} [Field F] [Field K] [Algebra F K] (z : v294081 K F) (x : ι → F)
    (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (P : MvPolynomial ι F) :
    aeval x' P ∈ z.A ∧ z.val (aeval x' P) = aeval x P := by
  have w107972 : ∀ a : z.A, z.val a = z.φ a := fun a => by simp [v294081.val]
  let ev : MvPolynomial ι F →+* z.A :=
    eval₂Hom ((algebraMap F K).codRestrict z.A fun f => (hc f).1) fun l => ⟨x' l, (hx' l).1⟩
  have h1 : z.A.subtype.comp ev = (aeval x').toRingHom := by
    apply MvPolynomial.ringHom_ext <;> intro <;> simp [ev]
  have h2 : z.φ.comp ev = (aeval x).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro f
      rw [RingHom.comp_apply, ← w107972]
      simpa [ev] using (hc f).2
    · intro l
      rw [RingHom.comp_apply, ← w107972]
      simpa [ev] using (hx' l).2
  have e1 : (ev P : K) = aeval x' P := DFunLike.congr_fun h1 P
  have e2 : z.φ (ev P) = aeval x P := DFunLike.congr_fun h2 P
  rw [← e1, w107972, e2]
  exact ⟨(ev P).2, rfl⟩

def v208572 (F : Type) [Field F] : v294081 F F := ⟨⊤, (⊤ : Subring F).subtype⟩

theorem w124999 {F : Type} [Field F] (f : F) : (v208572 F).val f = f := by
  unfold v294081.val
  split_ifs with h
  · rfl
  · exact (h (Subring.mem_top f)).elim

theorem w986580 (F : Type) [Field F] : Subfield.closure ((v208572 F).A : Set F) = ⊤ := by
  simp [v208572]

theorem w569047 {F K γ ι : Type} [Fintype ι] [DecidableEq ι] [Field F] [Field K] [Algebra F K]
    (z : v294081 K F)
    {T : Finset ι} (c : γ → F) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F) (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l)
    (w579418 : ∀ i ∉ T, aeval (Sum.elim (algebraMap F K ∘ c) x') (ρ i) = 0)
    (hx : w991101 T (fun i => subst c (ρ i)) x) :
    w991101 T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' := by
  rw [w725636] at hx ⊢
  refine ⟨fun i hi => by rw [w164211]; exact w579418 i hi, fun h => hx.2 ?_⟩
  let Q : Matrix {l // l ∉ T} {l // l ∉ T} (MvPolynomial ι F) :=
    Matrix.of fun i j => pderiv (j : ι) (subst c (ρ i))
  have hJ' : v882934 T (fun i => subst (algebraMap F K ∘ c) (ρ i)) x' =
      (aeval x').mapMatrix Q := by
    ext i j
    simp [v882934, Q, w772353, pderiv_map, aeval_map_algebraMap]
  have w513829 : v882934 T (fun i => subst c (ρ i)) x = (aeval x).mapMatrix Q := by
    ext i j
    simp [v882934, Q]
  rw [hJ', ← AlgHom.map_det] at h
  rw [w513829, ← AlgHom.map_det, ← (w958761 z x x' hc hx' Q.det).2, h]
  simp only [v294081.val, zero_mem, dite_true]
  exact z.φ.map_zero

end w895891

theorem w469724 : w732440 := by
  intro hlift F γ ι s _ _ _ c e ρ x hx
  classical
  have hcomp : (w895891.v208572 F).val ∘ c = c :=
      funext fun k => w895891.w124999 (c k)
  obtain ⟨K, w087953, w028184, x', z, hloc, hconst, w721131, w579418, hind, -⟩ :=
    hlift F F γ ι (w895891.v208572 F) c (Finset.univ.map e) ρ x (fun _ => Subring.mem_top _)
      (w895891.w986580 F) (by rwa [hcomp])
  have hconst' : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f := fun f => by
    simpa [w895891.w124999] using hconst f (Subring.mem_top _)
  have w468319 := w895891.w569047 z c ρ x x' hconst' w721131 w579418 hx
  let g : Fin s → Finset.univ.map e := fun k =>
      ⟨e k, Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩
  have w105903 := hind.comp g fun a b hab => e.injective (congrArg Subtype.val hab)
  have w990265 : (fun t : Finset.univ.map e => x' t) ∘ g = x' ∘ e := rfl
  rw [w990265] at w105903
  exact ⟨K, w087953, w028184, x', z, hloc, hconst', w721131, w468319, w105903⟩

end w439130.v262029.w988133.w233111

end

end
