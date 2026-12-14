module

public import P.M33397
public import P.M08625
public import P.M32697

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380.w921888
open w322504 v747052

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : w322504.{0} (w646443 p)} {c : ℕ}

section Values
variable {s : B → ℕ}

theorem w556636 (ξ : w846893.w300491 p B (w646443 p)) (x x' : w720778 p j s → M.tov747052.W) : w353206 ξ (x - x') = w353206 ξ x - w353206 ξ x' := by
  simp only [w353206, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem w611447 {x x' : w720778 p j s → M.tov747052.W} (h : ∀ ξ : w846893.w300491 p B (w646443 p), w353206 ξ x = w353206 ξ x') : x = x' :=
  sub_eq_zero.1 (w551226 fun ξ => by rw [w556636, h, sub_self])

theorem w952198 (ξ : w846893.w300491 p B (w646443 p)) (f : M.tov747052.w775052) (x : w720778 p j s → M.tov747052.W) :
    w353206 ξ (fun I => f.1 (x I)) = f.1 (w353206 ξ x) := by
  simp only [w353206, map_sum, map_smul]

theorem w524540 {S : M.Sub Unit} {x : w720778 p j s → M.tov747052.W} (h : ∀ I, (fun _ : Unit => x I) ∈ S.1)
    (ξ : w846893.w300491 p B (w646443 p)) : (fun _ : Unit => w353206 ξ x) ∈ S.1 := by
  have sum := S.1.sum_mem (t := Finset.univ) fun I _ =>
    S.1.smul_mem (w846893.ev (w646443 p) (w088082 j) ξ (MvPolynomial.monomial I.1 1)) (h I)
  exact Set.mem_of_eq_of_mem (funext fun _ => by simp only [w353206, Finset.sum_apply, Pi.smul_apply]) sum

theorem w784349 {ι : Type} (G : w420888 M ι) {H : Set ι} {x : w720778 p j s → M.tov747052.W}
    (h : ∀ ξ : w846893.w300491 p B (w646443 p), (fun _ : Unit => w353206 ξ x) ∈ (G.v121055 H).1) (I : w720778 p j s) :
    (fun _ : Unit => x I) ∈ (G.v121055 H).1 :=
  (v609111 G).2 (congrFun (w611447 fun ξ => (w952198 ξ (G.v780494 H) x).trans ((v609111 G).1 (h ξ))) I)
end Values

section Degree
variable (w : v501792 M j c) {s : B → ℕ}

theorem w135772 (d : B → ℕ) (x : w720778 p j s → M.tov747052.W) (I : w720778 p j s) : w965147 (w.v201174 s d) x I =
    (w.G.v780494 {h | ∀ β, h β * p ^ j β + s β = d β + w846893.w731930 p I.1 β}).1 (x I) := by
  classical
  rw [w442151, Finset.sum_eq_single I (fun I' _ hI => ?_) fun h => absurd (Finset.mem_univ I) h]
  · rw [v501792.v201174, Matrix.diagonal_apply_eq]
  · rw [v501792.v201174, Matrix.diagonal_apply_ne _ hI.symm]
    rfl

def w238530 (I : w720778 p j s) (h : B → ℕ) : B → ℕ := fun β => h β * p ^ j β + s β - w846893.w731930 p I.1 β

theorem w881665 (d : B → ℕ) (x : w720778 p j s → M.tov747052.W) (I : w720778 p j s) :
    w965147 (w.v201174 s d) x I = (w.G.v780494 {h | w238530 I h = d}).1 (x I) := by
  have w118672 : {h : B → ℕ | ∀ β, h β * p ^ j β + s β = d β + w846893.w731930 p I.1 β} = {h | w238530 I h = d} := by
    ext h
    simp only [Set.mem_ofPred_eq, w238530, funext_iff]
    exact forall_congr' fun β => by have := I.2 β; omega
  rw [w135772, w118672]

omit [Fintype B] [Fact p.Prime] in
theorem w269995 (I : w720778 p j s) (h : B → ℕ) (β : B) :
    h β * p ^ j β ≤ w238530 I h β ∧ w238530 I h β ≤ h β * p ^ j β + s β := by
  have := I.2 β
  simp only [w238530]
  omega

variable {A : M.Sub (w720778 p j s)} {r : ℝ} (Z : w156643 A r)

theorem w435265 (hA : ∀ d, A.w499642 (w.v201174 s d) ≤ A) :
    ∃ G : w420888 Z.N (B → ℕ), ∀ d y, Z.rep ((G.π d).1 y) = w965147 (w.v201174 s d) (Z.rep y) := by
  classical
  choose g hg using fun d => Z.op (w.v201174 s d) (hA d)
  let D : Finset (B → ℕ) := Finset.image₂ w238530 (Finset.univ : Finset (w720778 p j s)) w.G.π.support
  have off : ∀ d, g d ≠ 0 → d ∈ D := fun d => Not.imp_symm fun hd => Z.w673703 fun y => funext fun I => by
    have zero : w.G.v780494 {h | w238530 I h = d} = 0 := w996276 w.G fun h hh (e : w238530 I h = d) =>
      hd (e ▸ Finset.mem_image₂_of_mem (Finset.mem_univ I) hh)
    rw [hg, w881665, zero]
    exact (congrFun Z.rep.map_zero I).symm
  have mul : ∀ d d' y I, Z.rep ((g d * g d').1 y) I =
      (w.G.v780494 ({h | w238530 I h = d} ∩ {h | w238530 I h = d'})).1 (Z.rep y I) := fun d d' y I => by
    rw [← w666139, ← w881665, ← w881665, ← hg, ← hg]
    rfl
  refine ⟨⟨Finsupp.onFinset D g off, fun d => Z.w673703 fun y => funext fun I => ?_,
    fun d d' hd => Z.w673703 fun y => funext fun I => ?_, Z.w673703 fun y => funext fun I => ?_⟩, hg⟩
  · rw [Finsupp.onFinset_apply, mul, Set.inter_self, hg, w881665]
  · have empty : {h | w238530 I h = d} ∩ {h | w238530 I h = d'} = ∅ :=
      Set.eq_empty_of_forall_notMem fun h hh => hd (hh.1.symm.trans hh.2)
    rw [Finsupp.onFinset_apply, Finsupp.onFinset_apply, mul, empty, w612514]
    exact (congrFun Z.rep.map_zero I).symm
  · have total := w949258 w.G (w238530 I) (D := D) fun h hh => Finset.mem_image₂_of_mem (Finset.mem_univ I) hh
    rw [Finsupp.onFinset_sum _ fun _ => rfl, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum,
      Finset.sum_apply]
    simp only [hg, w881665]
    rw [← LinearMap.sum_apply, ← AddSubmonoidClass.coe_finsetSum, total]
    rfl
end Degree

variable {w : v501792 M j c} {s : B → ℕ} (C : v089376 w s) {r : ℝ} (Z : w156643 C.𝕄 r)

structure v814805 (a : w979351 Z.N j) : Prop where
  w454723 : ∀ d y, Z.rep ((a.G.π d).1 y) = w965147 (w.v201174 _ d) (Z.rep y)
  val : ∀ (ξ ε : w846893.w300491 p B (w646443 p)) y,
    w353206 ξ (Z.rep ((w165243 a.T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (w353206 (ξ + ε) (Z.rep y))

theorem w752993 : ∃ T : w846893.v174850 (w088082 j) →₀ Z.N.tov747052.w775052,
    (∀ J y, Z.rep ((T J).1 y) = w965147 (C.τ J) (Z.rep y)) ∧ ∀ (ξ ε : w846893.w300491 p B (w646443 p)) y,
      w353206 ξ (Z.rep ((w165243 T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (w353206 (ξ + ε) (Z.rep y)) := by
  choose g hg using fun J => Z.op (C.τ J) (C.w006465 J)
  have off : ∀ J, g J ≠ 0 → J ∈ C.τ.support := fun J => Not.imp_symm fun w513829 => Z.w673703 fun y => by
    rw [hg, Finsupp.notMem_support_iff.1 w513829]
    exact funext fun I => by simp [w442151]
  refine ⟨Finsupp.onFinset _ g off, hg, fun ξ ε y => ?_⟩
  rw [← C.val _ (Z.rep_mem y), w165243, w846893.val, Finsupp.onFinset_sum _ fun _ => smul_zero _,
    AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum, Finsupp.sum]
  refine congrArg _ (Finset.sum_congr rfl fun J _ => ?_)
  rw [← hg, ← map_smul]
  rfl

theorem w237794 : ∃ a : w979351 Z.N j, v814805 C Z a := by
  obtain ⟨G, hG⟩ := w435265 w Z C.w582376
  obtain ⟨T, hT, val⟩ := w752993 C Z
  refine ⟨⟨G, T, ⟨Z.w673703 fun y => (hT 0 y).trans (C.zero _ (Z.rep_mem y)), fun ε ε' => ?_⟩, fun J d => ?_⟩,
    hG, val⟩
  · refine Z.w673703 fun y => w611447 fun ξ => (val ξ _ y).trans (Eq.symm ?_)
    have cocycle : (w.U ξ)⁻¹ * w.U (ξ + ε) * ((w.U (ξ + ε))⁻¹ * w.U (ξ + ε + ε')) =
        (w.U ξ)⁻¹ * w.U (ξ + ε + ε') := by group
    refine (val ξ ε ((w165243 T ε').1 y)).trans ?_
    rw [val, ← add_assoc, ← cocycle]
    rfl
  · refine Z.w673703 fun y => ((hT J _).trans ?_).trans (hG _ _).symm
    rw [hG, hT]
    exact C.hom _ (Z.rep_mem y) J d

end w357961.w560388.w779380.w921888
