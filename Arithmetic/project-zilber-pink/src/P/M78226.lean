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

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {M : w322504.{0} (w646443 p)} {c : ℕ}

section Values
variable {s : B → ℕ}

theorem w611447 {x x' : w720778 p j s → M.tov747052.W}
    (h : ∀ ξ : w846893.w300491 p B (w646443 p), w353206 ξ x = w353206 ξ x') : x = x' :=
  sub_eq_zero.1 <| w551226 fun ξ => by simpa [w353206, smul_sub, sub_eq_zero] using h ξ

theorem w952198 (ξ : w846893.w300491 p B (w646443 p)) (f : M.tov747052.w775052)
    (x : w720778 p j s → M.tov747052.W) :
    w353206 ξ (fun I => f.1 (x I)) = f.1 (w353206 ξ x) := by
  simp [w353206, map_sum]

theorem w524540 {S : M.Sub Unit} {x : w720778 p j s → M.tov747052.W} (h : ∀ I, (fun _ : Unit => x I) ∈ S.1)
    (ξ : w846893.w300491 p B (w646443 p)) : (fun _ : Unit => w353206 ξ x) ∈ S.1 := by
  convert S.1.sum_mem fun I (_ : I ∈ Finset.univ) =>
    S.1.smul_mem (w846893.ev (w646443 p) (w088082 j) ξ (MvPolynomial.monomial I.1 1)) (h I) using 1
  funext
  simp [w353206]

theorem w784349 {ι : Type} (G : w420888 M ι) {H : Set ι} {x : w720778 p j s → M.tov747052.W}
    (h : ∀ ξ : w846893.w300491 p B (w646443 p), (fun _ : Unit => w353206 ξ x) ∈ (G.v121055 H).1)
    (I : w720778 p j s) :
    (fun _ : Unit => x I) ∈ (G.v121055 H).1 := by
  rw [v609111 G]
  exact congrFun (w611447 (x := fun I => (G.v780494 H).1 (x I)) fun ξ => by
    rw [w952198, (v609111 G).1 (h ξ)]) I
end Values

section Degree
variable (w : v501792 M j c) {s : B → ℕ}

def w238530 (I : w720778 p j s) (h : B → ℕ) : B → ℕ :=
  fun β => h β * p ^ j β + s β - w846893.w731930 p I.1 β

theorem w881665 (d : B → ℕ) (x : w720778 p j s → M.tov747052.W) (I : w720778 p j s) :
    w965147 (w.v201174 s d) x I = (w.G.v780494 {h | w238530 I h = d}).1 (x I) := by
  classical
  have e : {h : B → ℕ | ∀ β, h β * p ^ j β + s β = d β + w846893.w731930 p I.1 β} =
      {h | w238530 I h = d} := by
    ext h
    simp only [Set.mem_ofPred_eq, funext_iff, w238530]
    exact forall_congr' fun β => by have := I.2 β; omega
  rw [w442151, Finset.sum_eq_single I
    (fun I' _ hI => by simp [v501792.v201174, Matrix.diagonal_apply_ne _ hI.symm]) (by simp),
    v501792.v201174, Matrix.diagonal_apply_eq, e]

omit [Fintype B] [Fact p.Prime] in
theorem w269995 (I : w720778 p j s) (h : B → ℕ) (β : B) :
    h β * p ^ j β ≤ w238530 I h β ∧ w238530 I h β ≤ h β * p ^ j β + s β := by
  have := I.2 β
  constructor <;> simp only [w238530] <;> omega

variable {A : M.Sub (w720778 p j s)} {r : ℝ} (Z : w156643 A r)

theorem w435265 (hA : ∀ d, A.w499642 (w.v201174 s d) ≤ A) :
    ∃ G : w420888 Z.N (B → ℕ), ∀ d y, Z.rep ((G.π d).1 y) = w965147 (w.v201174 s d) (Z.rep y) := by
  classical
  choose g hg using fun d => Z.op _ (hA d)
  let D := Finset.image₂ (w238530 (p := p) (j := j) (s := s)) Finset.univ w.G.π.support
  have w888466 I h (hh : h ∈ w.G.π.support) : w238530 I h ∈ D :=
    Finset.mem_image₂_of_mem (Finset.mem_univ I) hh
  have w511638 d y I : Z.rep ((g d).1 y) I = (w.G.v780494 {h | w238530 I h = d}).1 (Z.rep y I) := by
    rw [hg, w881665]
  have mul d d' y I : Z.rep ((g d * g d').1 y) I =
      (w.G.v780494 ({h | w238530 I h = d} ∩ {h | w238530 I h = d'})).1 (Z.rep y I) := by
    show Z.rep ((g d).1 ((g d').1 y)) I = _
    rw [w511638, w511638, w666139]
  have off d (hd : d ∉ D) : g d = 0 := Z.w673703 fun y => funext fun I => by
    rw [w511638, w996276 (s := {h | w238530 I h = d}) _ fun h hh e => hd (e ▸ w888466 I h hh)]
    simp
  refine ⟨{ π := Finsupp.onFinset D g fun d hd => by_contra fun h => hd (off d h)
            idem := fun d => ?_, w775305 := fun d d' hdd' => ?_, total := ?_ }, hg⟩
  · exact Z.w673703 fun y => funext fun I => by
      rw [Finsupp.onFinset_apply, mul, Set.inter_self, w511638]
  · refine Z.w673703 fun y => funext fun I => ?_
    rw [Finsupp.onFinset_apply, Finsupp.onFinset_apply, mul,
      Set.eq_empty_of_forall_notMem (s := {h | w238530 I h = d} ∩ {h | w238530 I h = d'})
        fun h e => hdd' (e.1.symm.trans e.2), w612514]
    simp
  · rw [Finsupp.onFinset_sum _ fun _ => rfl]
    refine Z.w673703 fun y => funext fun I => ?_
    have e := LinearMap.congr_fun (congrArg Subtype.val (w949258 w.G _ (w888466 I))) (Z.rep y I)
    simp only [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum, Finset.sum_apply,
      w511638] at e ⊢
    simp [e]
end Degree

variable {w : v501792 M j c} {s : B → ℕ} (C : v089376 w s) {r : ℝ} (Z : w156643 C.𝕄 r)

structure v814805 (a : w979351 Z.N j) : Prop where
  w454723 : ∀ d y, Z.rep ((a.G.π d).1 y) = w965147 (w.v201174 _ d) (Z.rep y)
  val : ∀ (ξ ε : w846893.w300491 p B (w646443 p)) y,
    w353206 ξ (Z.rep ((w165243 a.T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (w353206 (ξ + ε) (Z.rep y))

theorem w752993 : ∃ T : w846893.v174850 (w088082 j) →₀ Z.N.tov747052.w775052,
    (∀ J y, Z.rep ((T J).1 y) = w965147 (C.τ J) (Z.rep y)) ∧
      ∀ (ξ ε : w846893.w300491 p B (w646443 p)) y,
      w353206 ξ (Z.rep ((w165243 T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (w353206 (ξ + ε) (Z.rep y)) := by
  classical
  choose t ht using fun J => Z.op (C.τ J) (C.w006465 J)
  have hT J (w513829 : t J ≠ 0) : J ∈ C.τ.support := Finsupp.mem_support_iff.2 fun h0 =>
    w513829 (Z.w673703 fun y => by rw [ht, h0]; funext I; simp [w442151])
  refine ⟨Finsupp.onFinset _ t hT, ht, fun ξ ε y => ?_⟩
  rw [← C.val _ (Z.rep_mem y) ξ ε, w165243, w846893.val,
    Finsupp.onFinset_sum _ fun _ => smul_zero _]
  simp [Finsupp.sum, map_sum, ht]

theorem w237794 : ∃ a : w979351 Z.N j, v814805 C Z a := by
  obtain ⟨G, hG⟩ := w435265 w Z C.w582376
  obtain ⟨T, w857782, w944431⟩ := w752993 C Z
  refine ⟨⟨G, T, ⟨?_, fun ε ε' => ?_⟩, fun I d => ?_⟩, ⟨hG, w944431⟩⟩
  · exact Z.w673703 fun y => by rw [w857782, C.zero _ (Z.rep_mem y)]; rfl
  · refine Z.w673703 fun y => w611447 fun ξ => ?_
    change w353206 ξ (Z.rep ((w165243 T (ε + ε')).1 y)) = w353206 ξ (Z.rep ((w165243 T ε).1 ((w165243 T ε').1 y)))
    rw [w944431, w944431, w944431, ← add_assoc]
    conv_lhs => rw [← mul_inv_cancel_left (w.U (ξ + ε)) (w.U (ξ + ε + ε')), ← mul_assoc]
    rfl
  · refine Z.w673703 fun y => ?_
    change Z.rep ((T I).1 ((G.π d).1 y)) = Z.rep ((G.π _).1 ((T I).1 y))
    simp only [w857782, hG]
    exact C.hom _ (Z.rep_mem y) I d

end w357961.w560388.w779380.w921888
