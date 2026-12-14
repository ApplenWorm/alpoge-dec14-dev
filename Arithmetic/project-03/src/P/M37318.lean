module
public import P.M19729
public import P.M03227
public import P.M64983
public import P.M05564
public import P.M19931
public import P.M03637
public import P.M27878
public import P.M07421

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669
open v160468 Matrix

namespace w133341

section Slot
variable {k : Type} [Field k] {𝒮 : w192698 k} {T : Type} [CommRing T] [Algebra k T] (M : v827334 𝒮 T)

private theorem w724933 (l : v493898 𝒮) (ω : M.w335355.w382262) : w238639 M l ω =
    ((Matrix.of fun i j : Option (Fin 𝒮.rank) =>
      M.w823243.form (l.2 i) (j.elim 0 fun b => M.w335355.v690442 (M.w823243.func (l.1 b)))).updateCol none
      fun i => M.w823243.form (l.2 i) ω).det := by
  unfold w238639
  congr 1
  ext i j
  cases j <;> simp [Matrix.updateCol_apply]

private def w257629 (l : v493898 𝒮) : M.w335355.w382262 →ₗ[T] T where
  toFun := w238639 M l
  map_add' ω ω' := by
    rw [w724933, w724933, w724933, ← Matrix.det_updateCol_add]
    congr 2
    ext i
    simp
  map_smul' t ω := by
    rw [w724933, w724933, RingHom.id_apply, smul_eq_mul, ← Matrix.det_updateCol_smul]
    congr 2
    ext i
    simp

private theorem w627228 (l : v493898 𝒮) (ω ω' : M.w335355.w382262) : w238639 M l (ω + ω') = w238639 M l ω + w238639 M l ω' :=
  (w257629 M l).map_add ω ω'

private theorem w614324 (l : v493898 𝒮) (t : T) (ω : M.w335355.w382262) : w238639 M l (t • ω) = t * w238639 M l ω :=
  (w257629 M l).map_smul t ω

private theorem w477862 (l : v493898 𝒮) {κ : Type} (s : Finset κ) (ω : κ → M.w335355.w382262) :
    w238639 M l (∑ i ∈ s, ω i) = ∑ i ∈ s, w238639 M l (ω i) :=
  map_sum (w257629 M l) ω s

private theorem w928759 (l : v493898 𝒮) (z : M.w335355.v124024 𝒮.order) :
    w238639 M l (M.w335355.v690442 z) = 0 := by
  have h := M.w903289 (fun j => ((finSuccEquiv 𝒮.rank) j).elim z fun b => M.w823243.func (l.1 b))
    (fun i => l.2 ((finSuccEquiv 𝒮.rank) i))
  rw [w238639, ← Matrix.det_submatrix_equiv_self (finSuccEquiv 𝒮.rank).symm.symm]
  convert h using 2
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_symm]
  cases (finSuccEquiv 𝒮.rank) j <;> rfl

end Slot

private theorem w175084 {B E : Type} [CommRing B] {g : ℕ} (η : E → Fin g → B) (D : (Fin g → E) → B)
    (w557112 : ∀ I, (Matrix.of fun i => η (I i)).det = D I) (I : Fin g → E) (e : E) (a : Fin g) :
    D I * η e a = ∑ j, D (Function.update I j e) * η (I j) a := by
  have h := congrFun (Matrix.mulVec_cramer (Matrix.of fun i => η (I i))ᵀ (η e)) a
  rw [Matrix.det_transpose, w557112] at h
  rw [← smul_eq_mul, ← Pi.smul_apply, ← h, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Matrix.cramer_apply, Matrix.updateCol_transpose, Matrix.det_transpose, ← w557112]
  refine congrArg₂ (· * ·) (congrArg Matrix.det ?_) rfl
  ext i b
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.updateRow_apply, hij, Function.update_of_ne hij]

private theorem w248358 {A : Type} [CommRing A] {s : Set A} (hs : Ideal.span s = ⊤)
    {u v : A} (h : ∀ c ∈ s, algebraMap A (Localization.Away c) u = algebraMap A _ v) : u = v :=
  Localization.algebraMap_injective_of_span_eq_top s hs (funext fun c => h c c.2)

section w738162
variable {p g n n' : ℕ} {ι B S R K σ : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] {𝒟 : w194980 g n n' ι B S R K}

private theorem w829055 [Fact p.Prime] [CharP R p] [CharP K p] [Fintype σ]
    [DecidableEq σ] (w733848 : w155399) (hT : v652689) {f' : σ → B} {W' : B}
    (F' : w114334 ℤ f' W') {δ : B → R} {w226659 : Fin g → 𝒟.w382262} {w778160 : σ → Fin g → 𝒟.w382262}
    (hδ : w221475 p 𝒟.base 1 δ) (hF' : 𝒟.w909234 p F' δ w226659 w778160) {ε : R} {j : B → R}
    {w453093 : Fin g → 𝒟.w382262} (hj : w221475 p 𝒟.base ε j) (w837517 : 𝒟.w026080 p ε j w453093) (a : Fin g) :
    ∃ z : 𝒟.v124024 n, 𝒟.base W' ^ p • w453093 a =
      ε • w226659 a + ∑ s, j (f' s) • w778160 s a + 𝒟.v690442 z := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨-, -, -, -, w554030⟩ := w733848 p B R σ f' W' F' 𝒟.base δ hδ
  obtain ⟨z, hz⟩ := hT p g n n' ι B S R K B S R K (Option σ) 𝒟 𝒟 (.v419109 𝒟)
    (Option.elim · (𝒟.base W' ^ p) fun _ => 0)
    (Option.elim · (F'.w900221 p 𝒟.base δ) (F'.w293335 p 𝒟.base))
    (Option.elim · w226659 w778160) ε j w453093 (Option.elim · ε fun s => j (f' s)) (𝒟.base W' ^ p)
    (fun i => by cases i <;> simp [hF'.1, hF'.2]) w837517.v419109
    (by simp [w194980.w556910.v419109, Fintype.sum_option, mul_comm])
    (fun b => by
      simpa [w194980.w556910.v419109, Fintype.sum_option] using
        w554030 R (.id R) ε j (by rwa [RingHom.id_comp]) b) a
  refine ⟨z, ?_⟩
  simp only [w194980.w556910.w786458] at hz
  simpa [w194980.w556910.v419109, Fintype.sum_option, Matrix.one_apply, ite_pow, zero_pow hp] using hz

end w738162

private theorem w701321 {A G τ : Type} [CommRing A] [Fintype G] [Fintype τ] (w w' : A) (c : G → A)
    (S₀ S₀' : G → A) (S S' : τ → G → A) (d d' b₀ : τ → A) (b : τ → τ → A)
    (h₀ : ∀ a, w' * S₀ a = w * S₀' a + ∑ s, b₀ s * S' s a)
    (h : ∀ i a, w' * S i a = ∑ s, b i s * S' s a)
    (hd : ∀ s, w * d' s = b₀ s + ∑ i, d i * b i s) :
    w' * (∑ a, c a * S₀ a + ∑ i, (∑ a, c a * S i a) * d i) =
      w * (∑ a, c a * S₀' a + ∑ s, (∑ a, c a * S' s a) * d' s) := by
  have hrw : ∀ (U₀ : G → A) (U : τ → G → A) (e : τ → A),
      ∑ a, c a * U₀ a + ∑ i, (∑ a, c a * U i a) * e i = ∑ a, c a * (U₀ a + ∑ i, e i * U i a) := by
    intro U₀ U e
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hrw, hrw, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_left_comm, mul_left_comm w]
  congr 1
  have e1 : ∀ i, w' * (d i * S i a) = d i * ∑ s, b i s * S' s a := fun i => by rw [mul_left_comm, h]
  have e2 : ∀ s, w * (d' s * S' s a) = (b₀ s + ∑ i, d i * b i s) * S' s a := fun s => by
    rw [← mul_assoc, hd]
  rw [mul_add, h₀, Finset.mul_sum, mul_add, Finset.mul_sum]
  simp only [e1, e2, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, add_assoc]
  congr 2
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {p : ℕ} [hp : Fact p.Prime] {k E Θ : Type} [Field k] [CharP k p] [Fintype E] [DecidableEq E]
  [Fintype Θ] {𝒮 : w192698 k}

private theorem w774224 {T : Type} [CommRing T] [Nontrivial T] [Algebra k T] (M : v827334 𝒮 T)
    {Λ : w673210 𝒮.Base E Θ 𝒮.dim} (η : w677178 M Λ) (l : v493898 𝒮) (ϖ : Fin 𝒮.dim → M.w335355.w382262)
    (I : Fin 𝒮.dim → E) (e : E) :
    M.coord (𝒮.red (Λ.D I)) ^ p * w158790 M p l (η.η e) ϖ =
      ∑ j, M.coord (𝒮.red (Λ.D (Function.update I j e))) ^ p * w158790 M p l (η.η (I j)) ϖ := by
  have : CharP T p := charP_of_injective_algebraMap (algebraMap k T).injective p
  have hc : ∀ a, M.coord (𝒮.red (Λ.D I)) ^ p * M.w335355.base (η.η e a) ^ p =
      ∑ j, M.coord (𝒮.red (Λ.D (Function.update I j e))) ^ p * M.w335355.base (η.η (I j) a) ^ p := by
    intro a
    have h := congrArg (frobenius T p ∘ M.w335355.base)
      (w175084 η.η (fun I => algebraMap _ _ (Λ.D I)) η.det_eq I e a)
    simp only [Function.comp_apply, map_mul, map_sum] at h
    simpa only [frobenius_def, M.w698718] using h
  simp only [w158790, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, hc a, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

variable {𝒜 : v420879 𝒮} {Λ : w673210 𝒮.Base E Θ 𝒮.dim} {η : w750797 𝒜 Λ}
  {P₀ : v493898 𝒮 → 𝒮.Frame → E → 𝒮.Red} {P : v493898 𝒮 → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red}

private theorem w089286 (hD : w116216 η p P₀ P) : w725442 Λ p P₀ P := by
  obtain ⟨δ₀, w287526, ϖ, -, -, w944823⟩ := hD.1
  have e₀ := fun l f e => (w944823 l f e).1
  have e₁ := fun l f e => (w944823 l f e).2
  intro l f e I
  refine ⟨𝒜.w927926 ?_, fun i => 𝒜.w927926 ?_⟩
  · simp only [map_mul, map_pow, map_sum, e₀]
    exact w774224 𝒜.gen η.gen l (w287526 f) I e
  · simp only [map_mul, map_pow, map_sum, e₁]
    exact w774224 𝒜.gen η.gen l (ϖ f i) I e

private theorem w832515 (hD : w116216 η p P₀ P) {A : Type} [CommRing A] (x : 𝒮.Red →+* A)
    (δ : 𝒮.Base → A) (hδ : w221475 p (x.comp 𝒮.red) 1 δ) (c : A) (a : 𝒜.Index)
    (y : 𝒜.Loc a →+* Localization.Away c) (hy : ∀ w, y ((𝒜.loc a).coord w) = algebraMap A _ (x w))
    (l : v493898 𝒮) (f f' : 𝒮.Frame) (e : E) :
    algebraMap A (Localization.Away c) (x (𝒮.red (𝒮.jacobian f')) ^ p *
        (x (P₀ l f e) + ∑ i, x (P l f e i) * δ (𝒮.frame f i))) =
      algebraMap A (Localization.Away c) (x (𝒮.red (𝒮.jacobian f)) ^ p *
        (x (P₀ l f' e) + ∑ i, x (P l f' e i) * δ (𝒮.frame f' i))) := by
  nontriviality Localization.Away c
  have := y.domain_nontrivial
  have : CharP (𝒜.Loc a) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  have : CharP (Localization.Away c) p := (CharP.charP_iff_prime_eq_zero hp.out).2 <| by
    rw [← map_natCast y, CharP.cast_eq_zero, map_zero]
  have : CharP (𝒜.loc a).Total p := charP_of_injective_ringHom (𝒜.loc a).w335355.injective p
  have := (𝒜.loc a).w778950
  obtain ⟨δ', w472162, w855606⟩ := w715811 (w573042 w911861) p 𝒮.Base
    (𝒜.loc a).w270233 (Localization.Away c) (y.comp (𝒜.loc a).w335355.base) 1
    (fun t => algebraMap A _ (δ t)) <| by
      convert hδ.map (algebraMap A (Localization.Away c)) using 2
      · ext t; simp [(𝒜.loc a).w698718, hy]
      · exact (map_one _).symm
  obtain ⟨δ₀, w287526, ϖ, hδ₀, hF, w944823⟩ := hD.2 a
  have w733848 := w140864 w059550
  have hT := w555968 (w368577 w059550)
  obtain ⟨hb, w998640, -, -, -⟩ := w733848 p _ _ _ _ _ ((𝒜.loc a).w802952 f) (𝒜.loc a).w335355.base δ₀ hδ₀
  obtain ⟨-, -, -, -, w554030⟩ := w733848 p _ _ _ _ _ ((𝒜.loc a).w802952 f) (𝒜.loc a).w335355.base δ₀ hδ₀
  have h₀ : ∀ b, y ((𝒜.loc a).w335355.base (algebraMap _ _ (𝒮.jacobian f'))) ^ p *
      y (w238639 (𝒜.loc a) l (w287526 f b)) = y ((𝒜.loc a).w335355.base (algebraMap _ _ (𝒮.jacobian f))) ^ p *
      y (w238639 (𝒜.loc a) l (w287526 f' b)) + ∑ s, y (((𝒜.loc a).w802952 f).w900221 p (𝒜.loc a).w335355.base δ₀
        (algebraMap _ _ (𝒮.frame f' s))) * y (w238639 (𝒜.loc a) l (ϖ f' s b)) := fun b => by
    obtain ⟨z, hz⟩ := w829055 w733848 hT ((𝒜.loc a).w802952 f') hδ₀ (hF f') hb (hF f).1 b
    have := congrArg (fun ω => y (w238639 (𝒜.loc a) l ω)) hz
    simpa only [w627228, w614324, w477862, w928759, add_zero, map_mul, map_pow, map_add,
      map_sum] using this
  have h₁ : ∀ i b, y ((𝒜.loc a).w335355.base (algebraMap _ _ (𝒮.jacobian f'))) ^ p *
      y (w238639 (𝒜.loc a) l (ϖ f i b)) = ∑ s, y (((𝒜.loc a).w802952 f).w293335 p (𝒜.loc a).w335355.base i
        (algebraMap _ _ (𝒮.frame f' s))) * y (w238639 (𝒜.loc a) l (ϖ f' s b)) := fun i b => by
    obtain ⟨z, hz⟩ := w829055 w733848 hT ((𝒜.loc a).w802952 f') hδ₀ (hF f') (w998640 i)
      ((hF f).2 i) b
    have := congrArg (fun ω => y (w238639 (𝒜.loc a) l ω)) hz
    simpa only [w627228, w614324, w477862, w928759, add_zero, zero_mul, zero_add, map_mul,
      map_pow, map_add, map_sum, map_zero] using this
  have hd : ∀ s, y ((𝒜.loc a).w335355.base (algebraMap _ _ (𝒮.jacobian f))) ^ p *
      δ' (algebraMap _ _ (𝒮.frame f' s)) = y (((𝒜.loc a).w802952 f).w900221 p (𝒜.loc a).w335355.base δ₀
        (algebraMap _ _ (𝒮.frame f' s))) + ∑ i, δ' (algebraMap _ _ (𝒮.frame f i)) *
        y (((𝒜.loc a).w802952 f).w293335 p (𝒜.loc a).w335355.base i (algebraMap _ _ (𝒮.frame f' s))) :=
    fun s => by simpa only [one_mul] using w554030 _ y 1 δ' w472162 (algebraMap _ _ (𝒮.frame f' s))
  have e₀ := fun l f e => (w944823 l f e).1
  have e₁ := fun l f e => (w944823 l f e).2
  simp only [map_mul, map_pow, map_add, map_sum, ← hy, e₀, e₁, ← (𝒜.loc a).w698718, ← w855606, w158790]
  exact w701321 _ _ _ _ _ _ _ _ _ _ _ h₀ h₁ hd

end w133341

open w133341 in
public theorem w496321 : w133341 := by
  intro p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η _ P₀ P hD
  refine ⟨w089286 hD, fun A _ x δ hx hδ l f f' e => ?_⟩
  obtain ⟨s, hs, hc⟩ := hx
  refine w248358 hs fun c hcs => ?_
  obtain ⟨a, y, hy⟩ := hc c hcs
  exact w832515 hD x δ hδ c a y hy l f f' e

end w439130.w611278.w960669
