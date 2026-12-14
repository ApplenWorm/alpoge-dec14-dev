module

public import P.M57263
public import P.M09775
import P.M56375
import P.M50951
import P.M18360
import P.M33384

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w839857
open w903466 w322504 v747052 v747052.Sub
variable {K : Type} [Field K] {M N : w322504.{0} K} {ι : Type} [Fintype ι] {a b : M.F}

def w560901 (a b : M.F) (e : M.tov747052.w775052) : Prop := e * e = e ∧ ∀ U, w560912.w911999 a b U → U.v945542 e ≤ U

def v916798 (a b : M.F) (S : M.Sub ι) : Prop := ∀ e, w560901 a b e → S.v945542 e ≤ S

theorem w270464 : v916798 a b (⊥ : M.Sub ι) := fun e _ => (w257148 e).le

theorem v916798.v479243 {S T : M.Sub ι} (hS : v916798 a b S) (hT : v916798 a b T) : v916798 a b (S ⊔ T) := fun e he =>
  (w772535 e S T).trans_le (sup_le_sup (hS e he) (hT e he))

theorem w897183 (v : ι → K) {U : M.Sub Unit} (hU : w560912.w911999 a b U) : v916798 a b (U.v345744 v) := fun e he =>
  (w312588 e _ U).trans_le (v146988 _ (he.2 U hU))

theorem w621171 (h : w560912.w880964 a b) (t : ℝ) : ∃ e, w560901 a b e ∧ v945542 e ⊤ = a.step t := by
  have comm : w560912.w469112 (fun _ : Unit => a) fun _ => b := ⟨fun _ => h, fun _ _ => ⟨h.w472739, h.w190929⟩⟩
  obtain ⟨C, cell, w990904⟩ := comm.w957648
  obtain ⟨e, -, inter, -, image, w050415⟩ := w074632 C
  have w766448 : MeasurableSet {p : Unit → ℝ | t ≤ p ()} := measurableSet_le measurable_const (measurable_pi_apply ())
  refine ⟨e _, ⟨?_, fun U hU => (w050415 U).1 (w990904 U fun _ => hU) _ w766448⟩, (image _ w766448).trans (cell () t).1⟩
  rw [← inter _ _ w766448 w766448, Set.inter_self]

theorem w870834 {c c' : M.Sub Unit} (h : c' ≤ c) {e : M.tov747052.w775052} (he : e * e = e)
    (image : v945542 e ⊤ = c') {S T : M.Sub ι} (hS : S.v945542 e ≤ S) (hT : T.v945542 e ≤ T) :
    w991543 h ι S ⊓ w991543 h ι T = w991543 h ι (S ⊓ T) := by
  have mem : ∀ {x : ι → M.W}, x ∈ (c'.pow ι).1 ↔ ∀ i, e.1 (x i) = x i := by
    intro x
    simp only [v998217, ← image, w275936 he, forall_const]
  have idem : ∀ w, e.1 (e.1 w) = e.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val he) w
  have w124723 : w991543 h ι T ≤ w991543 h ι (T ⊓ c.pow ι ⊔ c'.pow ι) :=
    (w122591 h).2 (le_sup_of_le_left (le_inf le_sup_left inf_le_right))
  refine le_antisymm ((inf_le_inf_left _ w124723).trans ?_) ((w991543 h ι).mono.map_inf_le S T)
  rw [← w965844 h le_sup_right, w122591]
  rintro x ⟨⟨hxS, w254762⟩, hxc⟩
  obtain ⟨t, ⟨ht, -⟩, β, hβ, rfl⟩ := Submodule.mem_sup.1 w254762
  have low : (fun i => e.1 ((t + β) i)) ∈ (c'.pow ι).1 := mem.2 fun i => idem _
  have w118672 : (t + β - fun i => e.1 ((t + β) i)) = t - fun i => e.1 (t i) := by
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, map_add, mem.1 hβ i, add_sub_add_right_eq_sub]
  refine Submodule.mem_sup.2 ⟨_, ⟨⟨sub_mem hxS (w457725.1 hS _ hxS), ?_⟩,
    sub_mem hxc (w671133 h low)⟩, _, low, sub_add_cancel _ _⟩
  rw [w118672]
  exact sub_mem ht (w457725.1 hT _ ht)

theorem w797580 (h : w560912.w880964 a b) (C : M.w392143) (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ t, C.c j = a.step t)
    {S T : M.Sub ι} (hS : v916798 a b S) (hT : v916798 a b T) : w553964 (C.w911254 ι S ⊓ C.w911254 ι T) = w553964 (S ⊓ T) := by
  have w130417 : ∀ j, ∃ e, w560901 a b e ∧ v945542 e ⊤ = C.c j := fun j => by
    rcases hC j with e | e | ⟨t, e⟩ <;> rw [e]
    · exact ⟨1, ⟨mul_one 1, fun U _ => (w830938 U).le⟩, w830938 ⊤⟩
    · exact ⟨0, ⟨mul_zero 0, fun U _ => (w661116 U).trans_le bot_le⟩, w661116 ⊤⟩
    · exact w621171 h t
  rw [← C.w954380.w554937 ι (S ⊓ T), ← inf_idem (C.w954380.w779923 ι (S ⊓ T))]
  refine (C.w797580 S T).trans (Eq.trans ?_ (C.w797580 _ _).symm)
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨e, he, image⟩ := w130417 j.succ
  rw [inf_idem, w870834 _ he.1 image (hS e he) (hT e he)]

theorem w109997 (a : M.F) : ∃ (N : w322504.{0} K) (d : w976979 M N) (a' : N.F), w344565 d a a' ∧
    ∀ b, w560912.w880964 a b → ∀ (ι : Type) [Fintype ι] (S T : M.Sub ι), v916798 a b S → v916798 a b T →
      d.w779923 ι (S ⊔ T) = d.w779923 ι S ⊔ d.w779923 ι T := by
  obtain ⟨C, 𝒰, N, U, a', -, hC, -, w779923, -⟩ := w733367 M a (w696799.triv Unit M) fun _ => rfl
  refine ⟨N, _, a', w779923, fun b h ι _ S T hS hT => ?_⟩
  set d := U.w954380 fun i => (C i).w954380
  have meet : w553964 (d.w779923 ι S ⊓ d.w779923 ι T) = w553964 (S ⊓ T) := by
    rw [U.w258618, U.w258618, ← U.w341674, U.w303562]
    exact (congrArg _ (funext fun i => w797580 h (C i) (hC i) hS hT)).trans (w644400 _)
  refine (w919496.w088851 ((d.w779923 ι).mono.le_map_sup S T) ?_).symm
  have := w863387 (d.w779923 ι S) (d.w779923 ι T)
  rw [w230914, w230914, d.w554937]
  rw [meet, d.w554937, d.w554937] at this
  linarith [w863387 S T]

theorem w742829 {v : ι → K} (w573381 : v ≠ 0) (U : M.Sub Unit) : w553964 (M := M) (U.v345744 v) = w553964 U := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.1 w573381
  refine w669972 (v751309 (s := Matrix.of fun _ k => if k = i then (v i)⁻¹ else 0) ?_) U
  ext
  simp [Matrix.mul_apply, inv_mul_cancel₀ hi]

theorem w693407 (d : w976979 M N) (v : ι → K) (U : M.Sub Unit) : d.w779923 ι (U.v345744 v) = (d.w779923 Unit U).v345744 v := by
  refine (w919496.w088851 (L := N.Sub ι) (d.map_le _ U) ?_).symm
  rcases eq_or_ne v 0 with rfl | w573381
  · rw [show (Matrix.of fun i (_ : Unit) => (0 : ι → K) i) = 0 from rfl, w679744, w679744, d.w119263]
  · exact ((d.w554937 ι _).trans ((w742829 w573381 U).trans ((d.w554937 Unit U).symm.trans (w742829 w573381 _).symm))).le

section Sum
variable {d : w976979 M N} (sup : ∀ S T : M.Sub ι, v916798 a b S → v916798 a b T → d.w779923 ι (S ⊔ T) = d.w779923 ι S ⊔ d.w779923 ι T)
include sup

theorem w820406 {κ : Type} [Fintype κ] (v : κ → ι → K) {U : κ → M.Sub Unit} (hU : ∀ i, w560912.w911999 a b (U i)) :
    v916798 a b (⨆ i, (U i).v345744 (v i) : M.Sub ι) ∧
      d.w779923 ι (⨆ i, (U i).v345744 (v i)) = ⨆ i, ((d.w779923 Unit (U i)).v345744 (v i) : N.Sub ι) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact ⟨w270464, d.w119263⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact ⟨(w897183 _ (hU i)).v479243 ih.1, by rw [sup _ _ (w897183 _ (hU i)) ih.1, ih.2, w693407]⟩
end Sum

section w265480
variable {d : w976979 M N} {a' : N.F} (w779923 : w344565 d a a') (h : w560912.w880964 a b)
include w779923 h

theorem w972831 : d.w392085 b = a' := by
  have w224517 : w560912.w880964 (d.w392085 a) (d.w392085 b) :=
    d.w996781 h (w560912.w327571 _ _ _ ((w044525 _ _).trans ((w779923.w360990 b).trans (w044525 _ _))))
  exact w779923.w224517.v193183 (w779923.w990904 b) w779923.w224517.w190929 (Eq.trans w224517.symm (Eq.symm w779923.w224517.symm))

theorem w766564 {y : M.F} (hy : w560912.w746031 a b y) : d.w392085 (y ⊞₂ b) = d.w392085 y ⊞₂ a' := by
  rw [d.w939713, w972831 w779923 h]
  rw [w972831 w779923 h, w779923.w224517.w860340 (w779923.w990904 y), w779923.w360990, h.w860340 hy]
end w265480

theorem w855575 {a b b' : M.F} (h : w560912.w880964 a b) (h' : w560912.w880964 a b') {ρ κ κ' : Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x : κ → M.F) (y : κ' → M.F) (hx : ∀ i, w560912.w746031 a b (x i) ∧ w560912.w746031 a b' (x i))
    (hy : ∀ k, w560912.w746031 a b (y k) ∧ w560912.w746031 a b' (y k)) (v : κ → ρ → K) (v' : κ' → ρ → K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    w553964 (M := M) ((⨆ i, v345744 (v i) ((x i).step (α i))) ⊔ (⨆ k, v345744 (v' k) ((y k ⊞₂ b).step (β k)))) =
    w553964 (M := M) ((⨆ i, v345744 (v i) ((x i).step (α i))) ⊔ (⨆ k, v345744 (v' k) ((y k ⊞₂ b').step (β k)))) := by
  obtain ⟨N, d, a', w779923, sup⟩ := w109997 a
  have read : ∀ c, w560912.w880964 a c → (∀ i, w560912.w746031 a c (x i)) → (∀ k, w560912.w746031 a c (y k)) →
      w553964 (M := M) ((⨆ i, v345744 (v i) ((x i).step (α i))) ⊔ (⨆ k, v345744 (v' k) ((y k ⊞₂ c).step (β k)))) =
      w553964 (M := N) ((⨆ i, v345744 (v i) ((d.w392085 (x i)).step (α i))) ⊔
        (⨆ k, v345744 (v' k) ((d.w392085 (y k) ⊞₂ a').step (β k)))) := fun c hc w349351 w983981 => by
    obtain ⟨w705803, e₁⟩ := w820406 (sup c hc ρ) v fun i => w349351 i (α i)
    obtain ⟨w520245, e₂⟩ := w820406 (sup c hc ρ) v' fun k => hc.w867545 (w983981 k) hc.w190929 (β k)
    rw [← d.w554937, sup c hc ρ _ _ w705803 w520245, e₁, e₂]
    simp only [← d.w120855, w766564 w779923 hc (w983981 _)]
  rw [read b h (fun i => (hx i).1) fun k => (hy k).1, read b' h' (fun i => (hx i).2) fun k => (hy k).2]

end w357961.w080701.w839857
