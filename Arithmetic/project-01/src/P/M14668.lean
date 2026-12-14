import P.M24009
import P.M41899

set_option autoImplicit false
namespace w258468.w058555
open MvPolynomial IntermediateField
theorem w477336 {ι K L : Type} [Fintype ι] [Field K] [Field L] (φ : K →+* L) {n : ℕ} {y : ι → K} {t : L} : w341306.w618655.w787591 n (φ ∘ y) t → ∃ u, φ u = t := fun ⟨s, o, ⟨P, _, p⟩, Q, _, q⟩ =>
  ⟨aeval y Q / aeval y P, by rw [map_div₀, show φ (aeval y Q) = _ from (comp_aeval_apply y φ.toIntAlgHom Q).trans q, show φ (aeval y P) = _ from (comp_aeval_apply y φ.toIntAlgHom P).trans p,
    mul_div_cancel_left₀ _ o]⟩
theorem w780112 (w142557 : w258468.w332352) (w185353 : w258468.w811810) : w258468.w617897 := fun ⟨c, cc, h⟩ => ⟨c, cc, fun σ k _ _ _ L _ _ m C N s r ξ W κ η f ⟨φ⟩ l w015032 => by
  let ψ : k →+* ℂ := φ.comp (algebraMap k L)
  let χ : ∀ i, W i →+* ℂ := fun i => φ.comp (algebraMap _ L)
  have w208323 : ∀ i, ψ = (χ i).comp (algebraMap k _) := fun i => RingHom.ext fun _ => rfl
  let u := Fin.ofNat (c σ + 1)
  let e : ℕ → k := fun n => if h : n.unpair.2 < C then κ (u n.unpair.1) ⟨_, h⟩ else 0
  have w382967 : ∀ i, v345744 C (ψ ∘ e) i = ψ ∘ κ (u i) := fun i => funext fun l => by simp [v345744, e]
  obtain ⟨n, ln, i, li, o⟩ := h σ m C N s r (ψ ∘ e) (φ ∘ ξ) (fun i => χ _ ∘ η (u i)) (fun i => χ _ ∘ f (u i)) l
  obtain ⟨c1, cf⟩ := w142557 k L φ _ (pre e n)
  obtain o | ⟨A, a, b, o⟩ | ⟨v, o⟩ | ⟨j, w526082, ne, ⟨a, a1, a2⟩, o⟩ := o
  · rw [w382967] at o
    exact (o (v706521 φ (w015032 (u i)).2.2.2.1)).elim
  · obtain ⟨Q, -, rfl⟩ := (cf _).1 n A b
    refine (a ?_).elim
    rw [(w015032 (u i)).2.2.1.eq_zero_of_aeval_eq_zero Q ((w733208 (χ _) (w208323 _) _ Q).1 ((congrArg (eval · _) (funext fun l => map_div₀ (χ _) _ _)).trans o)), map_zero]
  · exact ((w015032 (u i)).2.2.2.2 v (w185353 k _ (χ _) _ (pre e n) s r _ n m _ (w015032 _).1 (w015032 _).2.1 o)).elim
  choose a' w986238 using fun l => c1 n _ (a1 l)
  obtain rfl : ψ ∘ a' = a := funext w986238
  have le : ∀ i j, (∀ o, w341306.w618655.w787591 n (Sum.elim (ψ ∘ a') (χ i ∘ η i)) (χ j (η j o))) → W j ≤ W i := fun i j q x m =>
    ((w015032 j).1.ge.trans (adjoin_le_iff.2 (Set.range_subset_iff.2 fun o => (w477336 (χ i) (y := Sum.elim (algebraMap k _ ∘ a') (η i)) (by rw [Sum.comp_elim]; exact q o)).elim fun w e =>
      Set.mem_of_eq_of_mem (s := (W i : Set L)) (φ.injective e).symm w.2)) : ⊤ ≤ (W i).comap (W j).val) (mem_top (x := ⟨x, m⟩))
  refine ⟨u i, u j, fun z => ne ?_, le_antisymm (le _ _ fun o => (a2 o).2) (le _ _ fun o => (a2 o).1), o.imp (fun z o => φ.injective (congrFun z o)) fun ⟨P, b, p, q⟩ z => ?_⟩
  · have := congrArg Fin.val z
    rwa [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), eq_comm] at this
  · obtain ⟨Q, -, rfl⟩ := (cf _).1 n P b
    exact q ((w733208 (χ _) (w208323 _) _ Q).2 (z.le ((w733208 (χ _) (w208323 _) _ Q).1 p)))⟩
end w258468.w058555
