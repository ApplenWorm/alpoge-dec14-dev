module
public import P.M48696
public import P.M20935

@[expose] public section

noncomputable section
namespace w439130.w250134
open w563048.V w655421 Polynomial w274735
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (w274735 p k) A] [CharP K p] [IsAlgClosed k] [w523590 k K]

omit [CharP K p] [IsAlgClosed k] in
structure w901597 (M : w794575 p k K A) (E : α → A) where
  lift : v921748 k K → M.Lift
  isRegular : ∀ P, M.v024771 E P (lift P)
  w890813 : (fun P => (lift P).v645221 M.coord) ∈ w365380 k K

variable {M : w794575 p k K A} {E : α → A}

omit [CharP K p] in
theorem w463788 [Finite α] (h : ∀ P : v921748 k K, ∃ φ : M.Lift, M.v024771 E P φ) :
    Nonempty (w901597 M E) := by
  classical
  obtain ⟨φ₀⟩ := M.w254683
  let L : v921748 k K → M.Lift := fun P => if M.v024771 E P φ₀ then φ₀ else (h P).choose
  have hL : ∀ P, M.v024771 E P (L P) := fun P => by
    by_cases hP : M.v024771 E P φ₀
    · simp [L, hP]
    · simpa only [L, hP, ite_false] using (h P).choose_spec
  have hfin : {P : v921748 k K | ¬P.1 ((L P).v645221 M.coord - φ₀.v645221 M.coord) ≤ 1}.Finite := by
    refine (w794575.w507697 (M := M) (E := E) φ₀).subset fun P hP hreg => hP ?_
    simp [L, hreg]
  refine ⟨⟨L, hL, ?_⟩⟩
  convert add_mem (w929163 hfin) (w726293 (φ₀.v645221 M.coord)) using 1
  funext P
  simp

namespace w901597
variable (F : w901597 M E)

def w938631 : v921748 k K → K := fun P => (F.lift P).v645221 M.coord

omit [CharP K p] in
theorem w237269 : F.w938631 ∈ w365380 k K := F.w890813

def w342140 (h : K) : k := w081683 k M.v929462 (h • F.w938631)

variable (hx : w903725 k M.v929462)
include hx

omit [CharP K p] in
theorem w846174 (h h' : K) : F.w342140 (h + h') = F.w342140 h + F.w342140 h' := by
  unfold w342140
  rw [add_smul, w028457 hx (Submodule.smul_mem _ h F.w237269) (Submodule.smul_mem _ h' F.w237269)]

omit [CharP K p] in
theorem w738183 (c : k) (h : K) : F.w342140 (c • h) = c * F.w342140 h := by
  unfold w342140
  rw [smul_assoc, w115373 hx (Submodule.smul_mem _ h F.w237269)]

variable (hc : ∀ P : v921748 k K, M.w636625 E P)
include hc

theorem w832497 : w143574 k p M.v929462 F.w938631 :=
  ⟨F.w890813, fun P => w794575.v024771.w064146 hx (hc P) (F.isRegular P)⟩

theorem w422514 (F' : w901597 M E) {h : K} (hh : h ∈ w943667 k M.v929462 (p + 1)) :
    F.w342140 h = F'.w342140 h := by
  have hmem : h • F.w938631 - h • F'.w938631 ∈ w691908 (w963748 k M.v929462) := fun P => by
    have h1 : P.1 h ≤ WithZero.exp ((((p + 1 : ℕ) : ℤ) • w963748 k M.v929462) P) := w459524.1 hh P
    have h2 := w794575.v024771.v796781 hx (hc P) (F.isRegular P) (F'.isRegular P)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← mul_sub, map_mul]
    rw [Valuation.map_sub_swap]
    calc _ ≤ WithZero.exp ((((p + 1 : ℕ) : ℤ) • w963748 k M.v929462) P) *
          WithZero.exp (-(p * w963748 k M.v929462 P)) := mul_le_mul' h1 h2
      _ = _ := by
        rw [← WithZero.exp_add]
        congr 1
        simp only [Finsupp.smul_apply, smul_eq_mul]
        push_cast
        ring
  unfold w342140
  rw [← sub_eq_zero,
    ← w020672 hx (Submodule.smul_mem _ h F.w237269) (Submodule.smul_mem _ h F'.w237269),
    w333774 hx hmem]

theorem w712899 {h : K} (hh : h ∈ w943667 k M.v929462 (p + 1)) {u : A} (hu : w903725 k (M.red u))
    {ψ : v921748 k K → M.Lift} (hψ : ∀ P, M.v024771 E P (ψ P)) (hfin : {P | (ψ P).v645221 u ≠ 0}.Finite) :
    F.w342140 h =
      w081683 k (M.red u) ((h / w093574 k M.v929462 (M.red u) ^ (p + 1)) • fun P => (ψ P).v645221 u) := by
  have hu' : w093574 k M.v929462 (M.red u) ≠ 0 := (w646193 hx).1 hu
  have hd : w093574 k M.v929462 M.v929462 = 1 := w853243 hx
  obtain ⟨w318943, w196696⟩ := M.w603344 hu'
  have key : ∀ P, (ψ P).v645221 u =
      w093574 k M.v929462 (M.red u) ^ p * ((ψ P).v645221 M.coord - w318943.v645221 M.coord) := fun P => by
    have := M.w947995 hd w318943 (ψ P) u
    rwa [w196696, sub_zero] at this
  have w539228 : {P : v921748 k K | ¬P.1 ((ψ P).v645221 M.coord - w318943.v645221 M.coord) ≤ 1}.Finite := by
    refine hfin.subset fun P hP h0 => hP ?_
    rw [key P, mul_eq_zero] at h0
    simp [h0.resolve_left (pow_ne_zero _ hu')]
  let G : w901597 M E := ⟨ψ, hψ, by
    convert add_mem (w929163 w539228) (w726293 (w318943.v645221 M.coord)) using 1
    funext P
    simp⟩
  rw [F.w422514 hx hc G hh, w864344 hx hu]
  have w990265 : w093574 k M.v929462 (M.red u) • (h / w093574 k M.v929462 (M.red u) ^ (p + 1)) •
      (fun P => (ψ P).v645221 u) = h • G.w938631 - fun _ => h * w318943.v645221 M.coord := by
    funext P
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, key P, w938631, G]
    field_simp
    ring
  rw [w990265, w020672 hx (Submodule.smul_mem _ h G.w237269) (w726293 _), w196726 hx, sub_zero]
  rfl

end w901597
end w439130.w250134
