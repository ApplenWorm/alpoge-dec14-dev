module

public import P.M78226

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380.w921888
open w322504 v747052

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : w322504.{0} (w646443 p)} {c : ℕ}
  {w : v501792 M j c} {s : B → ℕ} {C : v089376 w s} {r : ℝ} {Z : w156643 C.𝕄 r} {a : w979351 Z.N j}

namespace v814805
variable (ha : v814805 C Z a)
include ha

theorem v616541 {d : B → ℕ} {y : Z.N.tov747052.W} (hy : (fun _ : Unit => y) ∈ (a.G.v121055 {d}).1) (I) :
    (fun _ : Unit => Z.rep y I) ∈ (w.G.v121055 {h | w238530 I h = d}).1 := by
  have fixed : (a.G.π d).1 y = y := by rwa [v609111, a.G.w861796] at hy
  rw [← fixed, ha.w454723, w881665]
  exact w778424 _ _ _

theorem w575121 {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (d : B → ℕ) :
    a.G.v121055 {d} ≤ Z.lift (w.G.v121055 {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t}) := fun y hy => by
  refine (Z.mem_lift _ y).2 fun I => w.G.w020777 ?_ (ha.v616541 hy I)
  rintro h rfl - β
  exact ⟨(w269995 I h β).1, (w269995 I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩

theorem w380272 {t : ℕ} (ht : ∀ β, s β + c * p ^ j β ≤ t) (H : Set (B → ℕ)) : Z.lift (w.G.v121055 H) ≤
    a.G.v121055 {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + t} := fun y hy => by
  refine w971984 a.G (v := y ()) fun d hd => Z.inj (funext fun I => ?_)
  have empty : {h | w238530 I h = d} ∩ H = ∅ := Set.eq_empty_of_forall_notMem fun h ⟨e, hh⟩ =>
    hd ⟨h, hh, fun β => e ▸ ⟨(w269995 I h β).1, (w269995 I h β).2.trans (Nat.add_le_add_left (ht β) _)⟩⟩
  rw [ha.w454723, w881665, ← (v609111 w.G).1 ((Z.mem_lift _ y).1 hy I), w666139, empty, w612514, map_zero]
  rfl

theorem move (ε : w846893.w300491 p B (w646443 p)) (d : B → ℕ) : (a.G.v121055 {d}).v945542 (w165243 a.T ε) ≤
    Z.lift ((w.G.v121055 {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).v945542 (w.U ε).1) := by
  rintro _ ⟨y, hy, rfl⟩
  have low : ∀ I, (fun _ : Unit => Z.rep (y ()) I) ∈ (w.G.v121055 {h | ∀ β, h β * p ^ j β ≤ d β}).1 := fun I => by
    refine w.G.w020777 ?_ (ha.v616541 hy I)
    rintro h rfl - β
    exact (w269995 I h β).1
  have values : ∀ ξ : w846893.w300491 p B (w646443 p),
      (fun _ : Unit => w353206 ξ fun I => (w.U ε)⁻¹.1.1 (Z.rep ((w165243 a.T ε).1 (y ())) I)) ∈
        (w.G.v121055 {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).1 := fun ξ => by
    rw [w952198, ha.val]
    refine w179639 w.G (f := ((w.U ε)⁻¹ * (w.U ξ)⁻¹ * w.U (ξ + ε)).1) (fun h hh h' hh' => ?_)
      (w524540 low (ξ + ε))
    obtain ⟨β, hβ⟩ := not_forall.1 hh'
    refine w.w692588 ξ ε h h' β (Nat.lt_of_mul_lt_mul_right (a := p ^ j β) ?_)
    have := hh β
    rw [add_mul]
    omega
  refine (Z.mem_lift _ _).2 fun I => ⟨_, w784349 w.G values I, funext fun _ => ?_⟩
  exact LinearMap.congr_fun (congrArg Subtype.val (w.U ε).mul_inv) _
end v814805

end w357961.w560388.w779380.w921888
