import P.M68366

section

noncomputable section
namespace w403962.w820376.w233111
open w439130 MvPolynomial Matrix w439130.V w439130.V.w618655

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
    aeval x (w408800.v126221.subst p f) = aeval (Sum.elim p x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [w408800.v126221.subst]
  | add f g hf hg => simp only [w408800.v126221.subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf
      => simp only [w408800.v126221.subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem w772353 {π ι F K : Type} [CommRing F] [CommRing K] [Algebra F K] (c : π → F)
    (f : MvPolynomial (π ⊕ ι) ℤ) : w408800.v126221.subst (algebraMap F K ∘ c) f =
        map (algebraMap F K) (w408800.v126221.subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [w408800.v126221.subst]
  | add f g hf hg => simp only [w408800.v126221.subst, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf
      => simp only [w408800.v126221.subst, map_mul] at hf ⊢; rw [hf]; cases k <;> simp

theorem w958761 {F K ι : Type} [Field F] [Field K] [Algebra F K] (z : w439130.V.v294081 K F)
    (x : ι → F) (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (P : MvPolynomial ι F) :
    aeval x' P ∈ z.A ∧ z.val (aeval x' P) = aeval x P := by
  have w107972 : ∀ a : z.A, z.val a = z.φ a := fun a => by simp [w439130.V.v294081.val]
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

def v208572 (F : Type) [Field F] : w439130.V.v294081 F F := ⟨⊤, (⊤ : Subring F).subtype⟩

theorem w124999 {F : Type} [Field F] (f : F) : (v208572 F).val f = f := by
  unfold w439130.V.v294081.val
  split_ifs with h
  · rfl
  · exact (h (Subring.mem_top f)).elim

theorem w986580 (F : Type) [Field F] : Subfield.closure ((v208572 F).A : Set F) = ⊤ := by
  simp [v208572]

theorem w569047 {F K γ ι : Type} [Fintype ι] [DecidableEq ι] [Field F] [Field K] [Algebra F K]
    (z : w439130.V.v294081 K F)
    {T : Finset ι} (c : γ → F) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (x : ι → F) (x' : ι → K)
    (hc : ∀ f : F, algebraMap F K f ∈ z.A ∧ z.val (algebraMap F K f) = f)
    (hx' : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l)
    (w579418 : ∀ i ∉ T, aeval (Sum.elim (algebraMap F K ∘ c) x') (ρ i) = 0)
    (hx : w991101 T (fun i => w408800.v126221.subst c (ρ i)) x) :
    w991101 T (fun i => w408800.v126221.subst (algebraMap F K ∘ c) (ρ i)) x' := by
  rw [w725636] at hx ⊢
  refine ⟨fun i hi => by rw [w164211]; exact w579418 i hi, fun h => hx.2 ?_⟩
  let Q : Matrix {l // l ∉ T} {l // l ∉ T} (MvPolynomial ι F) :=
    Matrix.of fun i j => pderiv (j : ι) (w408800.v126221.subst c (ρ i))
  have hJ' : v882934 T (fun i => w408800.v126221.subst (algebraMap F K ∘ c) (ρ i)) x' =
      (aeval x').mapMatrix Q := by
    ext i j
    simp [v882934, Q, w772353, pderiv_map, aeval_map_algebraMap]
  have w513829 : v882934 T
      (fun i => w408800.v126221.subst c (ρ i)) x = (aeval x).mapMatrix Q := by
    ext i j
    simp [v882934, Q]
  rw [hJ', ← AlgHom.map_det] at h
  rw [w513829, ← AlgHom.map_det, ← (w958761 z x x' hc hx' Q.det).2, h]
  simp only [w439130.V.v294081.val, zero_mem, dite_true]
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

end w403962.w820376.w233111
