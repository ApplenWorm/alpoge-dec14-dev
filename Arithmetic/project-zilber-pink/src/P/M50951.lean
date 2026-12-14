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
    A.v945542 f ≤ B ↔ ∀ x ∈ A.1, (fun i => f.1 (x i)) ∈ B.1 := by
  rw [Sub.v186788]
  refine ⟨fun h x hx => h (Sub.w046610.2 ⟨x, hx, rfl⟩), fun h y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Sub.w046610.1 hy
  exact h x hx

theorem w772535 (f : M.w775052) (A B : M.Sub ι) : (A ⊔ B).v945542 f = A.v945542 f ⊔ B.v945542 f :=
  (Sub.w702029 f).l_sup

theorem w257148 (f : M.w775052) : (⊥ : M.Sub ι).v945542 f = ⊥ :=
  (Sub.w702029 f).l_bot

theorem w245241 (c : R) (f : M.w775052) (A : M.Sub ι) : A.v945542 (c • f) ≤ A.v945542 f :=
  w457725.2 fun x hx => (A.v945542 f).1.smul_mem c (Sub.w046610.2 ⟨x, hx, rfl⟩)

theorem w676411 (f : M.w775052) (A : M.Sub ι) : A.v945542 (-f) = A.v945542 f := by
  refine le_antisymm ?_ (by simpa using w245241 (-1) (-f) A)
  simpa using w245241 (-1) f A

theorem w712659 (f g : M.w775052) (A : M.Sub ι) :
    A.v945542 (f - g) ≤ A.v945542 f ⊔ A.v945542 g := by
  simpa only [sub_eq_add_neg, w676411] using Sub.w588601 f (-g) A

theorem w962122 {J : Type*} {s : Finset J} {f : J → M.w775052} {A B : M.Sub ι}
    (h : ∀ j ∈ s, A.v945542 (f j) ≤ B) : A.v945542 (∑ j ∈ s, f j) ≤ B := by
  refine Finset.sum_induction f (fun g => A.v945542 g ≤ B)
    (fun a b ha hb => (Sub.w588601 _ _ _).trans (sup_le ha hb)) ?_ h
  simp [Sub.w661116]

theorem w571547 (f g : M.w775052) :
    (⊤ : M.Sub ι).v945542 (f * g) ≤ (⊤ : M.Sub ι).v945542 f := by
  rw [Sub.w135733]
  exact Sub.w316784 f le_top

theorem w924329 {f : M.w775052} : (⊤ : M.Sub Unit).v945542 f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ Sub.w661116 _⟩
  have hw : (fun _ : Unit => f.1 w) ∈ ((⊤ : M.Sub Unit).v945542 f).1 :=
    Sub.w046610.2 ⟨fun _ => w, by simp, rfl⟩
  rw [h, Sub.v254729, Submodule.mem_bot] at hw
  exact congrFun hw ()

theorem w508141 (u : M.w775052ˣ) (A : M.Sub ι) : (A.v945542 u.1).v945542 u⁻¹.1 = A := by
  rw [← Sub.w135733, Units.inv_mul, Sub.w830938]

theorem w412393 (u : M.w775052ˣ) (A : M.Sub ι) : (A.v945542 u⁻¹.1).v945542 u.1 = A := by
  rw [← Sub.w135733, Units.mul_inv, Sub.w830938]

theorem w275936 {e : M.w775052} (he : e * e = e) {x : ι → M.W} :
    x ∈ ((⊤ : M.Sub ι).v945542 e).1 ↔ ∀ i, e.1 (x i) = x i := by
  refine ⟨fun hx => ?_, fun h => Sub.w046610.2 ⟨x, by simp, funext h⟩⟩
  obtain ⟨y, -, rfl⟩ := Sub.w046610.1 hx
  exact fun i => LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem w827412 {e f : M.w775052} (he : e * e = e) :
    (⊤ : M.Sub Unit).v945542 f ≤ (⊤ : M.Sub Unit).v945542 e ↔ e * f = f := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ w571547 e f⟩
  have hw := h (Sub.w046610.2 ⟨fun _ : Unit => w, by simp, rfl⟩)
  exact (w275936 he).1 hw ()

theorem w111516 {e e' : M.w775052} (he : e * e = e) (w681963 : e' * e' = e')
    (h : e * e' = e' * e) :
    (⊤ : M.Sub ι).v945542 e ⊓ (⊤ : M.Sub ι).v945542 e' = (⊤ : M.Sub ι).v945542 (e * e') := by
  refine le_antisymm (Sub.v186788.2 fun x hx => ?_)
    (le_inf (w571547 e e') (by rw [h]; exact w571547 e' e))
  rw [Sub.v105341, Submodule.mem_inf, w275936 he, w275936 w681963] at hx
  exact Sub.w046610.2
    ⟨x, by simp, funext fun i => show e.1 (e'.1 (x i)) = x i by rw [hx.2, hx.1]⟩

theorem w551292 {e : M.w775052} (he : e * e = e) :
    IsCompl ((⊤ : M.Sub ι).v945542 e) ((⊤ : M.Sub ι).v945542 (1 - e)) := by
  refine ⟨disjoint_iff_inf_le.2 (Sub.v186788.2 fun x hx => ?_),
    codisjoint_iff_le_sup.2 (Sub.v186788.2 fun x _ => ?_)⟩
  · rw [Sub.v105341, Submodule.mem_inf, w275936 he,
      w275936 (IsIdempotentElem.one_sub he)] at hx
    rw [Sub.v254729, Submodule.mem_bot]
    exact funext fun i => by simpa [hx.1 i] using (hx.2 i).symm
  · rw [Sub.v836936]
    exact Submodule.mem_sup.2 ⟨_, Sub.w046610.2 ⟨x, by simp, rfl⟩,
      _, Sub.w046610.2 ⟨x, by simp, rfl⟩, funext fun i => by simp⟩

end Sub
end v747052

namespace w322504
open v747052
variable {R : Type} [CommRing R] {M : w322504.{u} R} {ι : Type} [Fintype ι]

theorem w047163 (f : M.tov747052.w775052) (S : M.Sub ι) : w553964 (M := M) (S.v945542 f) ≤ w553964 S := by
  linarith [w193360 f S, w847496 (S ⊓ v747052.Sub.w884235 f ⊥)]

theorem w454661 (f : M.tov747052.w775052) {S T : M.Sub ι} (h : T ≤ S) :
    w553964 (M := M) (S.v945542 f) - w553964 (M := M) (T.v945542 f) ≤ w553964 S - w553964 T := by
  linarith [w193360 f S, w193360 f T,
    w367611.monotone (inf_le_inf_right (v747052.Sub.w884235 f ⊥) h)]

theorem w989222 {J : Sort*} (f : M.tov747052.w775052) (A : J → M.Sub ι) :
    (⨆ j, A j : M.Sub ι).v945542 f = ⨆ j, (A j).v945542 f :=
  (v747052.Sub.w702029 f).l_iSup

theorem w617414 (A B : M.Sub ι) : w553964 (A ⊔ B) ≤ w553964 A + w553964 B := by
  linarith [w863387 A B, w847496 (A ⊓ B)]

theorem w472516 {A B : M.Sub Unit} (h : IsCompl A B) : w553964 A + w553964 B = M.v296260 := by
  have := w863387 A B
  rw [h.sup_eq_top, h.inf_eq_bot, w629957, add_zero] at this
  exact this.symm

theorem w372272 {α : Type*} {l : Filter α} [l.NeBot] {A B : M.Sub ι} {T : α → M.Sub ι}
    (hT : Tendsto (fun n => w553964 (T n)) l (𝓝 0)) (h : ∀ᶠ n in l, A ≤ B ⊔ T n) : A ≤ B := by
  have hle : w553964 (A ⊔ B) ≤ w553964 B := ge_of_tendsto (by simpa using hT.const_add (w553964 B)) (h.mono
    fun n hn => (w367611.monotone (sup_le hn le_sup_left)).trans (w617414 B (T n)))
  exact sup_eq_right.1
    (by_contra fun w713276 => not_le.2 (w367611 (le_sup_right.lt_of_ne' w713276)) hle)
end w322504

end w357961
