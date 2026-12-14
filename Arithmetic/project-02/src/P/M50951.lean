module

public import P.M18542

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace w357961
universe u

namespace v747052
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

namespace Sub
theorem w457725 {f : M.w775052} {A B : M.Sub ι} :
    A.v945542 f ≤ B ↔ ∀ x ∈ A.1, (fun i => f.1 (x i)) ∈ B.1 :=
  ⟨fun h x hx => h ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, e⟩ => e ▸ h x hx⟩

theorem w772535 (f : M.w775052) (A B : M.Sub ι) : (A ⊔ B).v945542 f = A.v945542 f ⊔ B.v945542 f :=
  (w702029 f).l_sup

theorem w257148 (f : M.w775052) : (⊥ : M.Sub ι).v945542 f = ⊥ := (w702029 f).l_bot

theorem w245241 (c : R) (f : M.w775052) (A : M.Sub ι) : A.v945542 (c • f) ≤ A.v945542 f :=
  w457725.2 fun x hx => (A.v945542 f).1.smul_mem c ⟨x, hx, rfl⟩

theorem w676411 (f : M.w775052) (A : M.Sub ι) : A.v945542 (-f) = A.v945542 f := by
  have le : ∀ g : M.w775052, A.v945542 (-g) ≤ A.v945542 g := fun g => by simpa using w245241 (-1) g A
  exact le_antisymm (le f) (by simpa using le (-f))

theorem w712659 (f g : M.w775052) (A : M.Sub ι) : A.v945542 (f - g) ≤ A.v945542 f ⊔ A.v945542 g := by
  rw [sub_eq_add_neg, ← w676411 g]
  exact w588601 f (-g) A

theorem w962122 {J : Type*} {s : Finset J} {f : J → M.w775052} {A B : M.Sub ι}
    (h : ∀ j ∈ s, A.v945542 (f j) ≤ B) : A.v945542 (∑ j ∈ s, f j) ≤ B :=
  Finset.sum_induction f (fun g => A.v945542 g ≤ B) (fun g g' hg hg' => (w588601 g g' A).trans (sup_le hg hg'))
    ((w661116 A).trans_le bot_le) h

theorem w571547 (f g : M.w775052) : (⊤ : M.Sub ι).v945542 (f * g) ≤ (⊤ : M.Sub ι).v945542 f := by
  rw [w135733]
  exact w316784 f le_top

theorem w924329 {f : M.w775052} : (⊤ : M.Sub Unit).v945542 f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ w661116 ⊤⟩
  exact congrFun (v860310.1 (w457725.1 h.le (fun _ => w) trivial)) ()

theorem w508141 (u : M.w775052ˣ) (A : M.Sub ι) : (A.v945542 u.1).v945542 u⁻¹.1 = A := by
  rw [← w135733, Units.inv_mul, w830938]

theorem w412393 (u : M.w775052ˣ) (A : M.Sub ι) : (A.v945542 u⁻¹.1).v945542 u.1 = A := by
  rw [← w135733, Units.mul_inv, w830938]

theorem w275936 {e : M.w775052} (he : e * e = e) {x : ι → M.W} :
    x ∈ ((⊤ : M.Sub ι).v945542 e).1 ↔ ∀ i, e.1 (x i) = x i := by
  refine ⟨?_, fun h => ⟨x, trivial, funext h⟩⟩
  rintro ⟨y, -, rfl⟩ i
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem w827412 {e f : M.w775052} (he : e * e = e) :
    (⊤ : M.Sub Unit).v945542 f ≤ (⊤ : M.Sub Unit).v945542 e ↔ e * f = f := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ w571547 e f⟩
  exact (w275936 he).1 (h ⟨fun _ => w, trivial, rfl⟩) ()

theorem w111516 {e e' : M.w775052} (he : e * e = e) (w681963 : e' * e' = e') (h : e * e' = e' * e) :
    (⊤ : M.Sub ι).v945542 e ⊓ (⊤ : M.Sub ι).v945542 e' = (⊤ : M.Sub ι).v945542 (e * e') := by
  refine le_antisymm (fun x hx => ⟨x, trivial, funext fun i => ?_⟩)
    (le_inf (w571547 e e') (h ▸ w571547 e' e))
  change e.1 (e'.1 (x i)) = x i
  rw [(w275936 w681963).1 hx.2, (w275936 he).1 hx.1]

theorem w551292 {e : M.w775052} (he : e * e = e) :
    IsCompl ((⊤ : M.Sub ι).v945542 e) ((⊤ : M.Sub ι).v945542 (1 - e)) := by
  have w681963 : IsIdempotentElem e := he
  refine ⟨disjoint_iff.2 ?_, codisjoint_iff.2 (top_le_iff.1 ?_)⟩
  · rw [w111516 he w681963.one_sub (by noncomm_ring), w681963.mul_one_sub_self, w661116]
  · simpa only [add_sub_cancel, w830938] using w588601 e (1 - e) (⊤ : M.Sub ι)

end Sub
end v747052

namespace w322504
open v747052
variable {R : Type} [CommRing R] {M : w322504.{u} R} {ι : Type} [Fintype ι]

theorem w047163 (f : M.tov747052.w775052) (S : M.Sub ι) : w553964 (M := M) (S.v945542 f) ≤ w553964 S := by
  linarith [w193360 f S, w847496 (M := M) (S ⊓ Sub.w884235 f ⊥)]

theorem w454661 (f : M.tov747052.w775052) {S T : M.Sub ι} (h : T ≤ S) :
    w553964 (M := M) (S.v945542 f) - w553964 (M := M) (T.v945542 f) ≤ w553964 S - w553964 T := by
  linarith [w193360 f S, w193360 f T, w168669 (M := M) (inf_le_inf_right (Sub.w884235 f ⊥) h)]

theorem w989222 {J : Sort*} (f : M.tov747052.w775052) (A : J → M.Sub ι) :
    (⨆ j, A j : M.Sub ι).v945542 f = ⨆ j, (A j).v945542 f :=
  GaloisConnection.l_iSup (α := M.Sub ι) (β := M.Sub ι) (Sub.w702029 f)

theorem w617414 (A B : M.Sub ι) : w553964 (A ⊔ B) ≤ w553964 A + w553964 B := by
  linarith [w863387 A B, w847496 (A ⊓ B)]

theorem w472516 {A B : M.Sub Unit} (h : IsCompl A B) : w553964 A + w553964 B = M.v296260 := by
  rw [← w863387, h.sup_eq_top, h.inf_eq_bot, w629957, add_zero, v296260]

theorem w372272 {α : Type*} {l : Filter α} [l.NeBot] {A B : M.Sub ι} {T : α → M.Sub ι}
    (hT : Tendsto (fun n => w553964 (T n)) l (𝓝 0)) (h : ∀ᶠ n in l, A ≤ B ⊔ T n) : A ≤ B := by
  refine sup_eq_right.1 (w481802 le_sup_right ?_).symm
  refine ge_of_tendsto (by simpa using hT.const_add (w553964 B)) (h.mono fun n hn => ?_)
  exact (w168669 (sup_le hn le_sup_left)).trans (w617414 B (T n))
end w322504

end w357961
