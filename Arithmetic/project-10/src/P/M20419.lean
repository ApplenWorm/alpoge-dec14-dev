module
public import P.M18985

@[expose] public section

noncomputable section
namespace w439130.V.v756704
open MvPolynomial w439130.V
open w439130.w966260.Core (v827334)
open w439130.w966260.w738162 (w875186)

namespace w482132

variable {γ Φ B : Type} {s : ℕ} {Λ : Type} [CommRing Λ] (c : γ → Λ)

def w666359 {ι : Type} : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι Λ :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (c g)) X)

theorem w578729 {ι A : Type} [CommRing A] (f : Λ →+* A) (x : ι → A) (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    w021680 (f ∘ c) x φ = eval₂ f x (w666359 c φ) := by
  have h : w021680 (f ∘ c) x = (eval₂Hom f x).comp (w666359 c) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_int ((w021680 (f ∘ c) x).comp C)
        (((eval₂Hom f x).comp (w666359 c)).comp C)) r
    · rintro (g | i) <;> simp [w021680, w666359]
  exact RingHom.congr_fun h φ

theorem w028490 {ι : Type} (o : ι) (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    w666359 c (pderiv (Sum.inr o) φ) = pderiv o (w666359 c φ) := by
  classical
  induction φ using MvPolynomial.induction_on with
  | C a => simp [w666359, pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    have hX : w666359 c (pderiv (Sum.inr o) (X n)) = pderiv o (w666359 c (X n)) := by
      rcases n with g | j
      · simp [w666359, pderiv_X, Pi.single_apply]
      · by_cases h : j = o
        · subst h; simp [w666359, pderiv_X]
        · simp [w666359, pderiv_X, Pi.single_apply, h]
    simp only [pderiv_mul, map_add, map_mul, hp, hX]

theorem w350139 {ι : Type} (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    (w666359 c φ).totalDegree ≤ φ.totalDegree := by
  classical
  conv_lhs => rw [φ.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine le_trans ?_ (le_totalDegree hd)
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  refine (totalDegree_mul _ _).trans ?_
  have hC : (w666359 c (C (φ.coeff d) : MvPolynomial (γ ⊕ ι) ℤ)).totalDegree = 0 := by
    rw [w666359, coe_eval₂Hom, eval₂_C, eq_intCast, ← map_intCast (C : Λ →+* MvPolynomial ι Λ), totalDegree_C]
  rw [hC, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_pow]
  refine (totalDegree_pow _ _).trans ?_
  have hX : (w666359 c (X i : MvPolynomial (γ ⊕ ι) ℤ)).totalDegree ≤ 1 := by
    rcases i with g | j
    · simp [w666359]
    · simpa [w666359, X] using totalDegree_monomial_le (Finsupp.single j 1) (1 : Λ)
  calc d i * _ ≤ d i * 1 := Nat.mul_le_mul_left _ hX
    _ = d i := mul_one _

theorem w807605 {A : Type} [CommRing A] (k : Λ →+* A) {I : Ideal (MvPolynomial γ ℤ)}
    (hc : w094771 I c) : w094771 I (k ∘ c) := by
  intro g hg
  have h : aeval (k ∘ c) g = k (aeval c g) := by
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    exact RingHom.ext_int _ _
  rw [h, hc g hg, map_zero]

variable (𝓜 : v827334 γ s Φ B)

def den : MvPolynomial (Fin s) Λ := w666359 c 𝓜.dl

abbrev Loc : Type := Localization.Away (den c 𝓜)

def v215978 : MvPolynomial (γ ⊕ Fin s) ℤ →+* Loc c 𝓜 := (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜)).comp (w666359 c)

def v294300 : Polynomial (Loc c 𝓜) := 𝓜.W.map (v215978 c 𝓜)

abbrev v209447 : Type := AdjoinRoot (v294300 c 𝓜)

def v377247 : MvPolynomial (γ ⊕ Fin s) ℤ →+* v209447 c 𝓜 := (AdjoinRoot.of _).comp (v215978 c 𝓜)

def w113716 (i : Fin s) : v209447 c 𝓜 := AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜) (X i))

def v384309 : v209447 c 𝓜 := AdjoinRoot.root _

theorem w179177 : IsUnit (v377247 c 𝓜 𝓜.dl) :=
  (IsLocalization.Away.algebraMap_isUnit (den c 𝓜)).map (AdjoinRoot.of _)

def w777966 : v209447 c 𝓜 := ↑(w179177 c 𝓜).unit⁻¹

def gen (f : Φ) : v209447 c 𝓜 := w777966 c 𝓜 * (𝓜.el f).eval₂ (v377247 c 𝓜) (v384309 c 𝓜)

theorem w805562 (a : Λ) :
    algebraMap Λ (v209447 c 𝓜) a = AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜) (C a)) := by
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply,
    IsScalarTower.algebraMap_apply Λ (MvPolynomial (Fin s) Λ) (Loc c 𝓜), MvPolynomial.algebraMap_eq]

theorem w041224 : w021680 (algebraMap Λ (v209447 c 𝓜) ∘ c) (w113716 c 𝓜) = v377247 c 𝓜 := by
  apply MvPolynomial.ringHom_ext
  · intro r
    exact RingHom.congr_fun (RingHom.ext_int ((w021680 (algebraMap Λ (v209447 c 𝓜) ∘ c) (w113716 c 𝓜)).comp C)
      ((v377247 c 𝓜).comp C)) r
  · rintro (g | i)
    · simp [w021680, v377247, v215978, w666359, w805562]
    · simp [w021680, v377247, v215978, w666359, w113716]

theorem w547685 {ι A : Type} [CommRing A] [Algebra Λ A] (x : ι → A) (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (w666359 c φ) = w021680 (algebraMap Λ A ∘ c) x φ := by
  rw [aeval_def, w578729]

theorem w569057 (φ : MvPolynomial (γ ⊕ Fin s) ℤ) :
    aeval (w113716 c 𝓜) (w666359 c φ) = v377247 c 𝓜 φ := by
  rw [w547685, w041224]

theorem w351569 : 𝓜.W.eval₂ (v377247 c 𝓜) (v384309 c 𝓜) = 0 := by
  rw [v377247, ← Polynomial.eval₂_map]
  exact AdjoinRoot.eval₂_root _

theorem w448723 (f : Φ) :
    v377247 c 𝓜 𝓜.dl * gen c 𝓜 f = (𝓜.el f).eval₂ (v377247 c 𝓜) (v384309 c 𝓜) := by
  rw [gen, w777966, ← mul_assoc, IsUnit.mul_val_inv, one_mul]

theorem w765667 {I : Ideal (MvPolynomial γ ℤ)} (w644785 : w072041 𝓜 I) (hc : w094771 I c) :
    IsUnit (w930919 (algebraMap Λ (v209447 c 𝓜) ∘ c) (w113716 c 𝓜) (v384309 c 𝓜) (Polynomial.derivative 𝓜.W)) ∧
    (∀ f, gen c 𝓜 f * gen c 𝓜 (𝓜.inv f) = 1) ∧ (∀ i, gen c 𝓜 (𝓜.fr 𝓜.root i) = w113716 c 𝓜 i) ∧
    gen c 𝓜 (𝓜.w353116 𝓜.root) = ∏ i, w113716 c 𝓜 i ∧
    ∀ β ≠ 𝓜.root, w021680 (algebraMap Λ (v209447 c 𝓜) ∘ c) (𝓜.arg (gen c 𝓜) β) (𝓜.P β) = 0 ∧
      gen c 𝓜 (𝓜.u β) *
        w021680 (algebraMap Λ (v209447 c 𝓜) ∘ c) (𝓜.arg (gen c 𝓜) β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      gen c 𝓜 (𝓜.u' β) * w021680 (algebraMap Λ (v209447 c 𝓜) ∘ c) (𝓜.arg (gen c 𝓜) β)
        (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      gen c 𝓜 (𝓜.w353116 β) * gen c 𝓜 (𝓜.fr (𝓜.par β) (𝓜.pos β)) * gen c 𝓜 (𝓜.u' β) =
        -(gen c 𝓜 (𝓜.w353116 (𝓜.par β)) * gen c 𝓜 (𝓜.fr β (𝓜.pos β)) * gen c 𝓜 (𝓜.u β)) :=
  w644785 (v209447 c 𝓜) (algebraMap Λ (v209447 c 𝓜) ∘ c) (w113716 c 𝓜) (v384309 c 𝓜) (gen c 𝓜)
    (w807605 c _ hc) (by rw [w041224]; exact w179177 c 𝓜)
    (by rw [w930919, w041224]; exact w351569 c 𝓜)
    (fun f => by rw [w930919, w041224]; exact w448723 c 𝓜 f)

def v706487 (f : Φ) (a : ℕ) : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  (𝓜.el f * Polynomial.X ^ a) %ₘ 𝓜.W

def v258190 [Fintype Φ] [Fintype B] : ℕ :=
  (∑ β, (𝓜.P β).totalDegree) + 𝓜.dl.totalDegree +
    (∑ f, ∑ a : Fin (𝓜.W.natDegree + 1), ∑ b : Fin (𝓜.W.natDegree + 1),
      ((v706487 𝓜 f a).coeff b).totalDegree) + 1

theorem w667108 {ι : Type} [Fintype ι] (h : ι → ℕ) (i : ι) : h i ≤ ∑ j, h j :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem w004104 (f : Φ) (a : ℕ) :
    v377247 c 𝓜 𝓜.dl * gen c 𝓜 f * v384309 c 𝓜 ^ a = ∑ b : Fin (𝓜.W.natDegree + 1),
      v377247 c 𝓜 ((v706487 𝓜 f a).coeff b) * v384309 c 𝓜 ^ (b : ℕ) := by
  have hm := 𝓜.monic.1
  have key : (𝓜.el f * Polynomial.X ^ a).eval₂ (v377247 c 𝓜) (v384309 c 𝓜) =
      (v706487 𝓜 f a).eval₂ (v377247 c 𝓜) (v384309 c 𝓜) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div (𝓜.el f * Polynomial.X ^ a) 𝓜.W]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, w351569, zero_mul, add_zero]
    rfl
  have h1 : (𝓜.el f).eval₂ (v377247 c 𝓜) (v384309 c 𝓜) * v384309 c 𝓜 ^ a =
      (𝓜.el f * Polynomial.X ^ a).eval₂ (v377247 c 𝓜) (v384309 c 𝓜) := by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  have w795580 : (v706487 𝓜 f a).natDegree < 𝓜.W.natDegree + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ hm)
  rw [w448723, h1, key, Polynomial.eval₂_eq_sum_range' (v377247 c 𝓜) w795580, Finset.sum_range]

section Fintype
variable [Fintype Φ] [Fintype B] {I : Ideal (MvPolynomial γ ℤ)} (w644785 : w072041 𝓜 I) (hc : w094771 I c)
include w644785 hc

theorem w075627 : gen c 𝓜 (𝓜.w353116 𝓜.root) * ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr 𝓜.root i)) = 1 := by
  obtain ⟨-, hinv, w432456, hph, -⟩ := w765667 c 𝓜 w644785 hc
  rw [hph, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← w432456 i, hinv]

theorem w270071 (β : B) (hβ : β ≠ 𝓜.root) :
    gen c 𝓜 (𝓜.w353116 β) * (∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * gen c 𝓜 (𝓜.u' β) =
      -(gen c 𝓜 (𝓜.w353116 (𝓜.par β)) * (∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) i))) * gen c 𝓜 (𝓜.u β)) := by
  obtain ⟨-, hinv, -, -, hst⟩ := w765667 c 𝓜 w644785 hc
  obtain ⟨-, -, -, h⟩ := hst β hβ
  have e1 := (Finset.mul_prod_erase Finset.univ (fun i => gen c 𝓜 (𝓜.inv (𝓜.fr β i)))
    (Finset.mem_univ (𝓜.pos β))).symm
  have e2 : ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) i)) = gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) (𝓜.pos β))) *
      ∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (𝓜.pos β))]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [(𝓜.step β hβ).2 i (Finset.ne_of_mem_erase hi)]
  rw [e1, e2]
  linear_combination (gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) (𝓜.pos β))) * gen c 𝓜 (𝓜.inv (𝓜.fr β (𝓜.pos β))) *
      ∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * h -
    (gen c 𝓜 (𝓜.w353116 β) * gen c 𝓜 (𝓜.inv (𝓜.fr β (𝓜.pos β))) *
      (∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * gen c 𝓜 (𝓜.u' β)) *
      hinv (𝓜.fr (𝓜.par β) (𝓜.pos β)) -
    (gen c 𝓜 (𝓜.w353116 (𝓜.par β)) * gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) (𝓜.pos β))) *
      (∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * gen c 𝓜 (𝓜.u β)) *
      hinv (𝓜.fr β (𝓜.pos β))

theorem w724682 (φ : MvPolynomial (γ ⊕ Fin s) ℤ) :
    aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (w666359 c φ) = v377247 c 𝓜 φ := by
  have h : (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) = w113716 c 𝓜 := funext (w765667 c 𝓜 w644785 hc).2.2.1
  rw [h, w569057]

theorem rel (β : B) (hβ : β ≠ 𝓜.root) :
    aeval (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)))
        (w666359 c (𝓜.P β)) = 0 ∧
      gen c 𝓜 (𝓜.u β) * aeval (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)))
        (pderiv none (w666359 c (𝓜.P β))) = 1 ∧
      gen c 𝓜 (𝓜.u' β) * aeval (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)))
        (pderiv (some (𝓜.pos β)) (w666359 c (𝓜.P β))) = 1 := by
  have w379370 : (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β))) =
      𝓜.arg (gen c 𝓜) β := by
    funext o; cases o <;> rfl
  obtain ⟨h0, h1, h2, -⟩ := (w765667 c 𝓜 w644785 hc).2.2.2.2 β hβ
  rw [w379370, ← w028490, ← w028490, w547685, w547685, w547685]
  exact ⟨h0, h1, h2⟩

theorem v513519 (x : Φ) (a : Fin (𝓜.W.natDegree + 1)) :
    ∃ μ : Fin (𝓜.W.natDegree + 1) → MvPolynomial (Fin s) Λ, (∀ b, (μ b).totalDegree ≤ v258190 𝓜) ∧
      aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (den c 𝓜) * gen c 𝓜 x * v384309 c 𝓜 ^ (a : ℕ) =
        ∑ b, aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (μ b) * v384309 c 𝓜 ^ (b : ℕ) := by
  refine ⟨fun b => w666359 c ((v706487 𝓜 x a).coeff b), fun b => ?_, ?_⟩
  · have h1 := w350139 c ((v706487 𝓜 x a).coeff b)
    have h2 : ((v706487 𝓜 x a).coeff b).totalDegree ≤ ∑ f, ∑ a : Fin (𝓜.W.natDegree + 1),
        ∑ b : Fin (𝓜.W.natDegree + 1), ((v706487 𝓜 f a).coeff b).totalDegree :=
      (w667108 (fun b : Fin _ => ((v706487 𝓜 x a).coeff b).totalDegree) b).trans
        ((w667108 (fun a : Fin _ => ∑ b : Fin _, ((v706487 𝓜 x a).coeff b).totalDegree) a).trans
          (w667108 (fun f => ∑ a : Fin _, ∑ b : Fin _, ((v706487 𝓜 f a).coeff b).totalDegree) x))
    dsimp only
    unfold v258190
    omega
  · simp only [den, w724682 c 𝓜 w644785 hc]
    exact w004104 c 𝓜 x a

def w542192 : w875186 Λ (v209447 c 𝓜) s (v258190 𝓜) 𝓜.W.natDegree Φ B where
  gen := gen c 𝓜
  fr := 𝓜.fr
  fr' β i := 𝓜.inv (𝓜.fr β i)
  inv β i := (w765667 c 𝓜 w644785 hc).2.1 _
  root := 𝓜.root
  par := 𝓜.par
  rk := 𝓜.rk
  pos := 𝓜.pos
  w768924 := 𝓜.w768924
  w947049 := 𝓜.w947049
  step := 𝓜.step
  P β := w666359 c (𝓜.P β)
  u := 𝓜.u
  u' := 𝓜.u'
  deg β := by
    have h1 := w350139 c (𝓜.P β)
    have h2 : (𝓜.P β).totalDegree ≤ ∑ β, (𝓜.P β).totalDegree := w667108 (fun β => (𝓜.P β).totalDegree) β
    unfold v258190
    omega
  rel := rel c 𝓜 w644785 hc
  jac β := gen c 𝓜 (𝓜.w353116 β) * ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr β i))
  w075627 := w075627 c 𝓜 w644785 hc
  w270071 := w270071 c 𝓜 w644785 hc
  δ := den c 𝓜
  ω a := v384309 c 𝓜 ^ (a : ℕ)
  w692732 := pow_zero _
  w657911 := by
    refine ⟨?_, ?_⟩
    · show IsUnit (aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (w666359 c 𝓜.dl))
      rw [w724682 c 𝓜 w644785 hc]
      exact w179177 c 𝓜
    · have := w350139 c 𝓜.dl
      show (w666359 c 𝓜.dl).totalDegree ≤ v258190 𝓜
      unfold v258190
      omega
  table := v513519 c 𝓜 w644785 hc

theorem v135744 : w517946 𝓜 c (w542192 c 𝓜 w644785 hc) := by
  obtain ⟨-, hinv, -⟩ := w765667 c 𝓜 w644785 hc
  refine ⟨rfl, rfl, fun β => ?_, ?_⟩
  · show (gen c 𝓜 (𝓜.w353116 β) * ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * ∏ i, gen c 𝓜 (𝓜.fr β i) =
      gen c 𝓜 (𝓜.w353116 β)
    rw [mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one (fun i _ => by rw [mul_comm]; exact hinv _), mul_one]
  · intro S _ τ T Θ v hu hW w573381
    have w549795 : ∀ φ, eval₂Hom τ T (w666359 c φ) = w021680 (τ ∘ c) T φ := fun φ => (w578729 c τ T φ).symm
    have hu0 : IsUnit (eval₂Hom τ T (den c 𝓜)) := by rw [den, w549795]; exact hu
    obtain ⟨w981708, w831488, hL2⟩ : ∃ w981708 : Loc c 𝓜 →+* S, w981708.comp (v215978 c 𝓜) = w021680 (τ ∘ c) T ∧
        ∀ a, w981708 (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜) (C a)) = τ a :=
      ⟨IsLocalization.Away.lift (den c 𝓜) hu0,
        RingHom.ext fun φ => by rw [RingHom.comp_apply, v215978, RingHom.comp_apply, IsLocalization.Away.lift_eq, w549795],
        fun a => by rw [IsLocalization.Away.lift_eq]; exact eval₂_C _ _ _⟩
    have hW' : (v294300 c 𝓜).eval₂ w981708 Θ = 0 := by
      rw [v294300, Polynomial.eval₂_map, w831488]
      exact hW
    obtain ⟨χ, w561876, hθ, halg⟩ : ∃ χ : v209447 c 𝓜 →+* S, χ.comp (v377247 c 𝓜) = w021680 (τ ∘ c) T ∧
        χ (v384309 c 𝓜) = Θ ∧ ∀ a, χ (algebraMap Λ (v209447 c 𝓜) a) = τ a :=
      ⟨AdjoinRoot.lift w981708 Θ hW',
        RingHom.ext fun φ => by rw [RingHom.comp_apply, v377247, RingHom.comp_apply, AdjoinRoot.lift_of, ← w831488]; rfl,
        AdjoinRoot.lift_root hW',
        fun a => by rw [w805562, AdjoinRoot.lift_of, hL2]⟩
    refine ⟨χ, halg, fun f => ?_⟩
    have h1 : χ (v377247 c 𝓜 𝓜.dl) * χ (w777966 c 𝓜) = 1 := by
      rw [← map_mul, w777966, IsUnit.mul_val_inv, map_one]
    have h2 : χ ((𝓜.el f).eval₂ (v377247 c 𝓜) (v384309 c 𝓜)) = w021680 (τ ∘ c) T 𝓜.dl * v f := by
      rw [Polynomial.hom_eval₂, hθ, w561876]
      exact (w573381 f).symm
    have h3 : χ (v377247 c 𝓜 𝓜.dl) = w021680 (τ ∘ c) T 𝓜.dl := by rw [← w561876]; rfl
    show χ (gen c 𝓜 f) = v f
    rw [gen, map_mul, h2, ← h3, ← mul_assoc, mul_comm (χ (w777966 c 𝓜)), h1, one_mul]

end Fintype
end w482132

theorem w613253 : w138618 := by
  intro γ Φ B _ _ s 𝓜
  refine ⟨w482132.v258190 𝓜, 𝓜.W.natDegree, fun I w644785 Λ _ c hc => ?_⟩
  exact ⟨w482132.v209447 c 𝓜, inferInstance, inferInstance, w482132.w542192 c 𝓜 w644785 hc,
    w482132.v135744 c 𝓜 w644785 hc⟩

end w439130.V.v756704
