module

public import P.M89446
import P.M13501

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380
open w322504 v747052

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {M : w322504.{0} (w646443 p)} {c : ℕ}

def w720778 (p : ℕ) (j s : B → ℕ) : Type :=
  {I : w846893.v174850 (w088082 j) // ∀ β, w846893.w731930 p I β ≤ s β}
instance (j s : B → ℕ) : Fintype (w720778 p j s) := (w440747 p (Fact.out : p.Prime).pos j s).fintype
def w353206 {s : B → ℕ} (ξ : w846893.w300491 p B (w646443 p)) (x : w720778 p j s → M.tov747052.W) : M.tov747052.W :=
  ∑ I, w846893.ev (w646443 p) (w088082 j) ξ (MvPolynomial.monomial I.1 1) • x I
theorem w642609 {V : Type} [AddCommGroup V] [Module (w646443 p) V]
    (x : w846893.v174850 (w088082 j) →₀ V)
    (h : ∀ ξ : w846893.w300491 p B (w646443 p), (x.sum fun I v => w846893.ev (w646443 p) (w088082 j)
        ξ (MvPolynomial.monomial I 1) • v) = 0) :
    x = 0 :=
  w582013.w703864 (p := p) fun ξ => (h ξ).trans (map_zero _).symm
theorem w448273 {V : Type} [AddCommGroup V] [Module (w646443 p) V] (x : w846893.v174850 (w088082
    j) →₀ V) (J : w846893.v174850 (w088082 j)) :
    x J ∈ Submodule.span (w646443 p) (Set.range fun ξ : w846893.w300491 p B (w646443 p) =>
      x.sum fun I v => w846893.ev (w646443 p) (w088082 j) ξ (MvPolynomial.monomial I 1) • v) :=
  w582013.v616541 (p := p) LinearMap.id (fun ξ => Submodule.subset_span
      (Set.mem_range_self ξ)) J
private def ext {s : B → ℕ} (x : w720778 p j s → M.tov747052.W) : w846893.v174850 (w088082 j) →₀ M.tov747052.W :=
    ∑ I, Finsupp.single I.1 (x I)
private theorem w075074 {s : B → ℕ} (ξ : w846893.w300491 p B (w646443 p)) (x : w720778 p j s → M.tov747052.W) :
    w582013.w161593 ξ (ext x) = w353206 ξ x := by
  simp [ext, w353206, w582013.w142029]
private theorem w857233 {s : B → ℕ} (x : w720778 p j s → M.tov747052.W) (I : w720778 p j s) : ext x I.1 = x I :=
    by
  rw [ext, Finsupp.finsetSum_apply, Finset.sum_eq_single I
    (fun b _ hb => Finsupp.single_eq_of_ne fun e => hb (Subtype.ext e.symm)) (by simp)]
  exact Finsupp.single_eq_same
private theorem w348123 {s : B → ℕ} (x : w720778 p j s → M.tov747052.W)
    {I : w846893.v174850 (w088082 j)}
    (hI : ¬ ∀ β, w846893.w731930 p I β ≤ s β) : ext x I = 0 := by
  simp only [ext, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  exact Finset.sum_eq_zero fun b _ => if_neg fun (e : b.1 = I) => hI (e ▸ b.2)
theorem w551226 {s : B → ℕ} {x : w720778 p j s → M.tov747052.W} (h : ∀ ξ : w846893.w300491 p B (w646443 p),
    w353206 ξ x = 0) : x = 0 := by
  funext I
  rw [← w857233 x I, w642609 (ext x) fun ξ => (w075074 ξ x).trans (h ξ)]
  rfl
open Classical in
def v501792.v201174 (w : v501792 M j c) (s d : B → ℕ) : Matrix (w720778 p j s) (w720778 p j s) M.tov747052.w775052 :=
  Matrix.diagonal fun I => w.G.v780494 {h | ∀ β, h β * p ^ j β + s β = d β + w846893.w731930 p I.1 β}

structure v089376 (w : v501792 M j c) (s : B → ℕ) where
  𝕄 : M.Sub (w720778 p j fun β => s β + c * p ^ j β)
  τ : w846893.v174850 (w088082 j) →₀ Matrix (w720778 p j fun β => s β + c * p ^ j β) (w720778 p j fun β => s
      β + c * p ^ j β) M.tov747052.w775052
  base : ∀ x, (∀ I, ¬ (∀ β, w846893.w731930 p I.1 β ≤ s β) → x I = 0) → x ∈ 𝕄.1
  w006465 : ∀ J, 𝕄.w499642 (τ J) ≤ 𝕄
  zero : ∀ x ∈ 𝕄.1, w965147 (τ 0) x = x
  val : ∀ x ∈ 𝕄.1, ∀ ξ ε : w846893.w300491 p B (w646443 p),
    w353206 ξ (τ.sum fun J t => w846893.ev (w646443 p) (w088082 j) ε (MvPolynomial.monomial J 1) •
            w965147 t x) =
      ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (w353206 (ξ + ε) x)
  w582376 : ∀ d, 𝕄.w499642 (w.v201174 _ d) ≤ 𝕄
  hom : ∀ x ∈ 𝕄.1, ∀ J d, w965147 (τ J) (w965147 (w.v201174 _ d) x) = w965147 (w.v201174 _ (d +
      w846893.w731930 p J)) (w965147 (τ J) x)

section Proof
open w582013
variable (w : v501792 M j c) {b : B → ℕ}

private theorem w941090 {_ : DecidableEq (w720778 p j b)} (f : w720778 p j b → M.tov747052.w775052)
    (x : w720778 p j b → M.tov747052.W)
    (I : w720778 p j b) : w965147 (Matrix.diagonal f) x I = (f I).1 (x I) := by
  rw [w442151, Finset.sum_eq_single I
    (fun i _ hi => by simp [Matrix.diagonal_apply_ne _ hi.symm]) (by simp),
        Matrix.diagonal_apply_eq]
private def v644959 (x : w720778 p j b → M.tov747052.W) :
    Matrix (w720778 p j b) (w720778 p j b) M.tov747052.w775052 →ₗ[w646443 p] (w720778 p j b → M.tov747052.W) where
  toFun t := w965147 t x
  map_add' t t' := by
    funext I
    simp [w442151, Finset.sum_add_distrib]
  map_smul' r t := by
    funext I
    simp [w442151, Finset.smul_sum]

variable (b) in
open Classical in
private def v918804 : w846893.v174850 (w088082 j) →₀ Matrix (w720778 p j b) (w720778 p j b) M.tov747052.w775052 :=
  Finsupp.onFinset (Finset.univ.biUnion fun I : w720778 p j b => (v345744 w I.1).support)
    (fun J => Matrix.of fun I' I => v345744 w I.1 J I'.1) fun J h => by
      by_contra w513829
      refine h (Matrix.ext fun I' I => ?_)
      have : v345744 w I.1 J = 0 := by
        by_contra w713276
        exact w513829 (Finset.mem_biUnion.2 ⟨I, Finset.mem_univ I, Finsupp.mem_support_iff.2 w713276⟩)
      rw [Matrix.of_apply, this]
      rfl
private theorem w067215 (J : w846893.v174850 (w088082 j)) (I' I : w720778 p j b) : v918804 w b J I' I =
    v345744 w I.1 J I'.1 := rfl

private def v594492 (ε : w846893.w300491 p B (w646443 p)) : Module.End (w646443 p) (w720778 p j b → M.tov747052.W) :=
    w965147 (w161593 ε (v918804 w b))

private theorem w319978 (ε : w846893.w300491 p B (w646443 p)) (x : w720778 p j b → M.tov747052.W) : v594492 w ε x =
    (v918804 w b).sum fun J t => w846893.ev (w646443 p) (w088082 j) ε (MvPolynomial.monomial J 1) •
        w965147 t x := by
  change v644959 x (w161593 ε (v918804 w b)) = _
  rw [w272823, map_finsuppSum]
  simp only [map_smul]
  rfl

private def w262619 (v : M.tov747052.W) : M.tov747052.w775052 →ₗ[w646443 p] M.tov747052.W :=
  LinearMap.applyₗ v ∘ₗ M.tov747052.w775052.val.toLinearMap

private def v034729 (ε : w846893.w300491 p B (w646443 p)) (y : w720778 p j b → M.tov747052.W) :
    w846893.v174850 (w088082 j) →₀ M.tov747052.W :=
  ∑ I, Finsupp.mapRange (w262619 (y I)) (map_zero _) (w161593 ε (v345744 w I.1))

private theorem w397822 (ε : w846893.w300491 p B (w646443 p)) (y : w720778 p j b → M.tov747052.W) (I' :
    w846893.v174850 (w088082 j)) :
    v034729 w ε y I' = ∑ I, (w161593 ε (v345744 w I.1) I').1 (y I) := by
  simp only [v034729, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.mapRange_apply]
  rfl

private theorem w219775 (ξ ε : w846893.w300491 p B (w646443 p)) (y : w720778 p j b → M.tov747052.W) :
    w161593 ξ (v034729 w ε y) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (w353206 (ξ + ε) y) := by
  simp only [v034729, w353206, map_sum, ← w306969, w763711, map_smul]
  rfl

private theorem w531725 (ε : w846893.w300491 p B (w646443 p)) (y : w720778 p j b → M.tov747052.W)
    (I' : w720778 p j b) : v594492 w ε y I' = v034729 w ε y I'.1 := by
  have e : ∀ I, w161593 ε (v918804 w b) I' I = w161593 ε (v345744 w I.1) I'.1 := fun I => by
    change Matrix.entryLinearMap (w646443 p) _ I' I (w161593 ε (v918804 w b)) =
      Finsupp.lapply (R := w646443 p) I'.1 (w161593 ε (v345744 w I.1))
    rw [w306969, w306969]
    congr 1
    ext
    simp [w067215]
  simp only [v594492, w442151, e, w397822]

private theorem w168950 {ε : w846893.w300491 p B (w646443 p)} {y z : w720778 p j b → M.tov747052.W}
    (h : ∀ ξ, w353206 ξ z = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (w353206 (ξ + ε) y)) : v594492 w ε y = z := by
  have e : v034729 w ε y = ext z := w703864 (p := p) fun ξ => by rw [w219775, w075074, h]
  funext I'
  rw [w531725, e, w857233]

private theorem w480371 (y : w720778 p j b → M.tov747052.W) : w965147 (v918804 w b 0) y = y := by
  have := w168950 w (ε := 0) (y := y) (z := y) fun ξ => by simp
  rwa [v594492, w211143] at this

private theorem w544399 (ξ : w846893.w300491 p B (w646443 p)) (x y : w720778 p j b → M.tov747052.W) : w353206 ξ (x
    + y) = w353206 ξ x + w353206 ξ y := by
  simp [w353206, smul_add, Finset.sum_add_distrib]
private theorem w807907 (ξ : w846893.w300491 p B (w646443 p)) (r : w646443 p) (x : w720778 p j b → M.tov747052.W) :
    w353206 ξ (r • x) = r • w353206 ξ x := by
  rw [w353206, w353206, Finset.smul_sum]
  exact Finset.sum_congr rfl fun I _ => smul_comm _ _ _

variable (b) in
private def w104601 : Submodule (w646443 p) (w720778 p j b → M.tov747052.W) where
  carrier := {y | ∀ ξ ε, w353206 ξ (v594492 w ε y) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (w353206 (ξ + ε) y)}
  add_mem' hx hy ξ ε := by rw [map_add, w544399, w544399, map_add, hx, hy]
  zero_mem' ξ ε := by simp [w353206]
  smul_mem' r x hx ξ ε := by rw [map_smul, w807907, w807907, map_smul, hx]

private theorem w246358 {y : w720778 p j b → M.tov747052.W} (hy : y ∈ w104601 w b)
    (ξ ε ε' : w846893.w300491 p B (w646443 p)) :
    w353206 ξ (v594492 w (ε' + ε) y) = ((w.U ξ)⁻¹ * w.U (ξ + ε')).1.1 (w353206 (ξ + ε') (v594492 w ε y)) := by
  rw [hy ξ, hy (ξ + ε'), ← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul,
    mul_assoc, mul_inv_cancel_left, add_assoc]

private theorem w940620 {y : w720778 p j b → M.tov747052.W} (hy : y ∈ w104601 w b)
    (ε ε' : w846893.w300491 p B (w646443 p)) :
    v594492 w ε' (v594492 w ε y) = v594492 w (ε' + ε) y :=
  w168950 w fun ξ => w246358 w hy ξ ε ε'

private theorem w387751 {N : Submodule (w646443 p) (w720778 p j b → M.tov747052.W)} {y : w720778 p j b → M.tov747052.W}
    (h : ∀ ε, v594492 w ε y ∈ N) (J : w846893.v174850 (w088082 j)) : w965147 (v918804 w b J) y ∈ N :=
  v616541 (p := p) (v644959 y) h J

private theorem w032961 {s : B → ℕ} (hb : ∀ β, s β + c * p ^ j β ≤ b β) {y : w720778 p j b → M.tov747052.W}
    (hy : ∀ I, ¬ (∀ β, w846893.w731930 p I.1 β ≤ s β) → y I = 0) : y ∈ w104601 w b := fun ξ ε => by
  have e : ext (v594492 w ε y) = v034729 w ε y := Finsupp.ext fun I' => by
    by_cases hI' : ∀ β, w846893.w731930 p I' β ≤ b β
    · exact (w857233 _ ⟨I', hI'⟩).trans (w531725 w ε y ⟨I', hI'⟩)
    rw [w348123 _ hI', w397822]
    refine (Finset.sum_eq_zero fun I _ => ?_).symm
    by_cases hs : ∀ β, w846893.w731930 p I.1 β ≤ s β
    · obtain ⟨β, hβ⟩ := not_forall.1 hI'
      have h0 := w244268 (N := ⊥) (Finsupp.lapply (R := w646443 p) I') (x := v345744 w I.1) (fun J => by
        rw [Finsupp.lapply_apply, w725316 w (β := β) (by have := hs β; have := hb β; omega)];
            exact zero_mem _) ε
      rw [← Finsupp.lapply_apply (R := w646443 p), (Submodule.mem_bot _).1 h0]
      rfl
    rw [hy I hs, map_zero]
  rw [← w075074, e, w219775]

open Classical in
private theorem w797285 (J : w846893.v174850 (w088082 j)) (d : B → ℕ) (x : w720778 p j b → M.tov747052.W) :
    w965147 (w.v201174 b d) (w965147 (v918804 w b J) x) = w965147 (v918804 w b J) fun I =>
      (w.G.v780494 {h | ∀ β, h β * p ^ j β + w846893.w731930 p J β + b β =
        d β + w846893.w731930 p I.1 β}).1 (x I) := by
  funext I'
  rw [v501792.v201174, w941090]
  simp only [w442151, map_sum, w067215]
  refine Finset.sum_congr rfl fun I _ => (LinearMap.congr_fun (congrArg Subtype.val
    (w363392 w.G fun h' h w713276 => forall_congr' fun β => ?_)) (x I)).symm
  have := w106233 w w713276 β
  omega

open Classical in
private def small (M : w322504.{0} (w646443 p)) (s b : B → ℕ) : M.Sub (w720778 p j b) :=
  Sub.w499642 (Matrix.diagonal fun I : w720778 p j b =>
    if ∀ β, w846893.w731930 p I.1 β ≤ s β then 1 else 0) ⊤

private theorem w802350 {s : B → ℕ} {x : w720778 p j b → M.tov747052.W} :
    x ∈ (small M s b).1 ↔ ∀ I, ¬ (∀ β, w846893.w731930 p I.1 β ≤ s β) → x I = 0 := by
  refine ⟨?_, fun h => ⟨x, trivial, funext fun I => ?_⟩⟩
  · rintro ⟨z, -, rfl⟩ I hI
    rw [w941090, if_neg hI]
    rfl
  rw [w941090]
  split_ifs with hI
  · rfl
  exact (h I hI).symm

variable (b) in
private def v718188 (s : B → ℕ) : M.Sub (w720778 p j b) :=
  (v918804 w b).support.sup fun J => (small M s b).w499642 (v918804 w b J)

private theorem w636166 {s : B → ℕ} {x : w720778 p j b → M.tov747052.W} (hx : x ∈ (small M s b).1)
    (J : w846893.v174850 (w088082 j)) : w965147 (v918804 w b J) x ∈ (v718188 w b s).1 := by
  by_cases w513829 : J ∈ (v918804 w b).support
  · exact Finset.le_sup (f := fun J => (small M s b).w499642 (v918804 w b J)) w513829 ⟨x, hx, rfl⟩
  rw [Finsupp.notMem_support_iff.1 w513829]
  convert (v718188 w b s).1.zero_mem
  funext I
  simp [w442151]

private theorem w576476 {s : B → ℕ} {N : Submodule (w646443 p) (w720778 p j b → M.tov747052.W)}
    (h : ∀ x ∈ (small M s b).1, ∀ J, w965147 (v918804 w b J) x ∈ N) : (v718188 w b s).1 ≤ N :=
  Finset.sup_induction (p := fun A : M.Sub _ => A.1 ≤ N) bot_le (fun _ h₁ _ h₂ => sup_le h₁ h₂)
    fun J _ => by rintro _ ⟨x, hx, rfl⟩; exact h x hx J
end Proof

theorem w855205 (w : v501792 M j c) (s : B → ℕ) : Nonempty (v089376 w s) := by
  have hf : ∀ {x}, x ∈ (small M s fun β => s β + c * p ^ j β).1 → x ∈ w104601 w _ :=
    fun hx => w032961 w (fun _ => le_rfl) (w802350.1 hx)
  have w604799 : (v718188 w _ s).1 ≤ w104601 w _ :=
    w576476 w fun x hx => w387751 w fun ε ξ ε' => by rw [w940620 w (hf hx), w246358 w (hf hx)]
  refine ⟨⟨v718188 w _ s, v918804 w _, fun x hx => ?_, fun J => ?_, fun x _ => w480371 w x,
    fun x hx ξ ε => ?_, fun d => ?_, fun x _ J d => ?_⟩⟩
  · have := w636166 w (w802350.2 hx) 0
    rwa [w480371] at this
  · refine Submodule.map_le_iff_le_comap.2 (w576476 w fun x hx J' => w387751 w (fun ε => ?_) J')
    refine Submodule.mem_comap.2 (w387751 w (fun ε' => ?_) J)
    rw [w940620 w (hf hx)]
    exact w582013.w244268 (v644959 x) (w636166 w hx) _
  · rw [← w319978]
    exact w604799 hx ξ ε
  · refine Submodule.map_le_iff_le_comap.2 (w576476 w fun x hx J => ?_)
    rw [Submodule.mem_comap, w797285]
    exact w636166 w (w802350.2 fun I hI => by rw [w802350.1 hx I hI, map_zero]) J
  rw [w797285]
  refine congrArg (w965147 (v918804 w _ J)) (funext fun I => ?_)
  rw [v501792.v201174, w941090]
  refine congrArg (fun S => (w.G.v780494 S).1 (x I)) (Set.ext fun h => ?_)
  simp only [Set.mem_setOf_eq, Pi.add_apply]
  exact forall_congr' fun β => by omega

end w357961.w560388.w779380
