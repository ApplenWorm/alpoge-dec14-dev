import P.M92955
import P.M03498
import P.M76670
import P.M69477

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

namespace v349236

open Inter

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]
  [Algebra F K] [w030724 Ω F] {t : Ω}

def v341924 (b : Valuation Ω ℝ≥0) (P : w877358 Ω F) (g : F) : ℝ≥0 := b (P.val (g / P.v901826 ^ P.v121985 g))

variable (hC : w325526) {b : Valuation Ω ℝ≥0} {P : w877358 Ω F}
include hC

theorem w424092 {g : F} (hg : g ≠ 0) : v341924 b P g ≠ 0 := (map_ne_zero b).2 (w376332 hC P hg).2.2

theorem w617659 {g g' : F} (hg : g ≠ 0) (hg' : g' ≠ 0) : v341924 b P (g * g') = v341924 b P g * v341924 b P g' := by
  unfold v341924
  rw [hC.w633397 Ω F P g g' hg hg', zpow_add₀ (P.w211839 hC.w477299), mul_div_mul_comm,
    P.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (Or.inr (w376332 hC P hg).2.1.ge)
      (Or.inr (w376332 hC P hg').2.1.ge), map_mul]

theorem w528939 (hm : w476863 L t) {ι : Type} [Fintype ι] {s : ι → F} (hs : s ≠ 0) (P : w877358 Ω F) :
    v114827 fun b : w267866 L t => w553964 (v807956 s P b.1) := by
  obtain ⟨i, hi, h⟩ := w363027 hs P
  simp only [v807956, w658344 _ fun i => P.val (s i / P.v901826 ^ low s P)]
  exact w186840 hm _ _ ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h ▸ (w376332 hC P hi).2.2⟩⟩
    fun j hj => (Finset.mem_filter.1 hj).2

variable {V : ValuationSubring K} (hV : ∀ a : F, algebraMap F K a ∈ V ↔ P.v494659 0 a ∧ b (P.val a) ≤ 1)
include hV

theorem le {a g : F} (hg : g ≠ 0) (h : V.valuation (algebraMap F K a) ≤ V.valuation (algebraMap F K g)) :
    P.v494659 (P.v121985 g) a ∧ b (P.val (a / P.v901826 ^ P.v121985 g)) ≤ v341924 b P g := by
  obtain ⟨h1, h2⟩ := (hV (a / g)).1 ((V.valuation_le_one_iff _).1 (by
    rw [map_div₀, map_div₀]
    exact div_le_one_of_le₀ h zero_le'))
  refine ⟨by simpa [hg] using P.w058150 hC.w633397 h1 (b := g) (Or.inr le_rfl), ?_⟩
  rw [← div_mul_div_cancel₀ hg, P.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 h1
    (Or.inr (w376332 hC P hg).2.1.ge), map_mul]
  exact mul_le_of_le_one_left' h2

theorem eq {g g' : F} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (h : V.valuation (algebraMap F K g) = V.valuation (algebraMap F K g')) :
    P.v121985 g = P.v121985 g' ∧ v341924 b P g = v341924 b P g' := by
  obtain ⟨a1, a2⟩ := le hC hV hg' h.le
  obtain ⟨w747348, w583709⟩ := le hC hV hg h.ge
  have e : P.v121985 g = P.v121985 g' := le_antisymm ((P.w428718 hg').1 w747348) ((P.w428718 hg).1 a1)
  exact ⟨e, le_antisymm (by rwa [← e] at a2) (by rwa [e] at w583709)⟩

theorem top [IsAlgClosed K] {S : Finset F} (hS : w534867 S) : ∃ g, g ≠ 0 ∧ V.valuation (algebraMap F K g) = v115716 (v510590 K S) V ∧
    P.v121985 g = -w269440 Ω S P ∧ v341924 b P g = v807956 (fun s : S => (s : F)) P b := by
  obtain ⟨g, hg, e⟩ := w859990 (K := K) hS V
  have h0 : g ≠ 0 := fun h => w781220 (v510590 K S) V (by simp [← e, h])
  have h1 := fun s : S => le hC hV h0 (e ▸ w356637 hS V s.2)
  have h2 : P.v121985 g = low (fun s : S => (s : F)) P := by
    obtain ⟨i, hi, h⟩ := w363027 hS.v164908 P
    exact le_antisymm (h ▸ (P.w428718 hi).1 (h1 i).1) (w750345 (s := fun s : S => (s : F)) P (i := ⟨g, hg⟩) h0)
  refine ⟨g, h0, e, by rw [w269440, w095609 hC hS.v164908, neg_neg, h2], ?_⟩
  rw [v807956, ← h2, v341924]
  exact le_antisymm (Finset.le_sup (f := fun s : S => b (P.val (s / P.v901826 ^ P.v121985 g))) (Finset.mem_univ (⟨g, hg⟩ : S)))
    (Finset.sup_le fun s _ => (h1 s).2)

end v349236

theorem w244005 : w035431 := by
  intro ⟨hC, hA⟩ w525422 _ hK L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy
  have := hx.closed
  have hm := hA.mean L Ω t ht
  obtain ⟨b₀, -⟩ := w525422 L Ω t ht ⊤ fun _ => trivial
  choose V v1 v2 using hK L Ω K t x ht hx F
  have hD : ∀ N : v445937 K, v282432 L Ω F N → ∃ S T : Finset F, w534867 S ∧ w534867 T ∧ w694117 L Ω N (v510590 K S - v510590 K T) := fun _ h => h
  choose! S T hS hT hN using hD
  have ex : ∀ N, v282432 L Ω F N → ∀ P b, ∃ g, g ≠ 0 ∧ (V P b).valuation (algebraMap F K g) = v115716 N (V P b) ∧
      P.v121985 g = -(w269440 Ω (S N) - w269440 Ω (T N)) P ∧ v349236.v341924 b.1 P g =
        v807956 (fun s : S N => (s : F)) P b.1 / v807956 (fun s : T N => (s : F)) P b.1 := fun N h P b => by
    obtain ⟨g, a0, a1, a2, a3⟩ := v349236.top hC (v2 P b) (hS N h)
    obtain ⟨g', w277002, w747348, w583709, w462446⟩ := v349236.top hC (v2 P b) (hT N h)
    refine ⟨g / g', div_ne_zero a0 w277002, by rw [hN N h _ (v1 P b).over, w247293, map_div₀, map_div₀, a1, w747348], ?_, ?_⟩
    · rw [P.w620740 hC.w633397 a0 w277002, a2, w583709, Finsupp.sub_apply]
      ring
    · rw [← a3, ← w462446, eq_div_iff (v349236.w424092 hC w277002), ← v349236.w617659 hC (div_ne_zero a0 w277002) w277002, div_mul_cancel₀ _ w277002]
  refine ⟨fun N => w269440 Ω (S N) - w269440 Ω (T N),
    fun N P b => v807956 (fun s : S N => (s : F)) P b.1 / v807956 (fun s : T N => (s : F)) P b.1, fun N N' N'' h h' e => ?_,
    fun R hR => ?_, fun N h P => ⟨fun b => ?_, ?_⟩, fun N h => ?_, fun N h b a ha => ?_⟩
  · suffices key : ∀ P b, _ ∧ _ from
      ⟨Finsupp.ext fun P => (key P b₀).1, funext fun P => funext fun b => (key P b).2⟩
    intro P b
    obtain ⟨g, a0, a1, a2, a3⟩ := ex N h P b
    obtain ⟨g', w277002, w747348, w583709, w462446⟩ := ex N' h' P b
    obtain ⟨g'', c0, c1, c2, w915672⟩ := ex N'' ((h.add h').congr e) P b
    have := v349236.eq hC (v2 P b) c0 (mul_ne_zero a0 w277002) (by
      rw [c1, e _ (v1 P b).over, w962835, map_mul, map_mul, a1, w747348])
    rw [hC.w633397 Ω F P _ _ a0 w277002, v349236.w617659 hC a0 w277002, a2, a3, w583709, w462446, c2, w915672, ← neg_add, neg_inj] at this
    exact this
  · suffices key : ∀ P b, _ ∧ _ from
      ⟨Finsupp.ext fun P => (key P b₀).1, fun P b => (key P b).2⟩
    intro P b
    obtain ⟨g, a0, a1, a2, a3⟩ := v349236.top hC (v2 P b) hR
    obtain ⟨g', w277002, w747348, w583709, w462446⟩ := ex _ (w673287 hR) P b
    have := v349236.eq hC (v2 P b) w277002 a0 (w747348.trans a1.symm)
    rw [a2, a3, w583709, w462446, neg_inj] at this
    exact this
  · obtain ⟨g, a0, -, -, a3⟩ := ex N h P b
    exact ⟨_, (Inter.w376332 hC P a0).2.2, a3⟩
  · have := hm.map₂ (· - ·) _ _ (by simp) (v349236.w528939 hC hm (hS N h).v164908 P) (v349236.w528939 hC hm (hT N h).v164908 P)
    refine (congrArg v114827 (funext fun b => ?_)).mp this
    beta_reduce
    rw [div_eq_mul_inv, w309752 (Inter.w061981 hC (hS N h).v164908 P _)
      (inv_ne_zero (Inter.w061981 hC (hT N h).v164908 P _)), w012748, sub_eq_add_neg]
  · rw [v580090, w900565.right hB (hN N h).v957874, map_sub, mul_sub, v211053.w670036, Int.cast_sub]
    exact congrArg₂ _ (hB.w482450 F y hy _ _ (hS N h).v164908).fibre (hB.w482450 F y hy _ _ (hT N h).v164908).fibre
  · suffices key : ∀ P, _ ∧ _ from
      ⟨(hC.w335429 Ω F _ _).2 fun P => (key P).1, fun P => (key P).2⟩
    intro P
    obtain ⟨g, a0, a1, a2, a3⟩ := ex N h P b
    have := v349236.le hC (v2 P b) a0 (le_of_le_of_eq (ha _ (v1 P b)) a1.symm)
    rw [a3, a2, zpow_neg, div_inv_eq_mul] at this
    exact this

end w439130.w893729.w657597
