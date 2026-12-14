import P.M41489
import P.M56709
import P.M05644
import P.M07005
set_option autoImplicit false

namespace w858682.P
end w858682.P
namespace w438756.P
open w858682 w858682.P
variable [v139598]
open MvPolynomial w955610 E291425 w740347 w456828 w439130.V.w618655 Sum
open Fintype (card)

theorem w114293.v498200 {σ τ K : Type} [CommRing K] {e e' : ℕ} {t : σ → K} {t' : τ → K} (g : τ → σ) (s : g.Surjective) (l : e ≤ e')
    (h : ∀ a, t' a = t (g a)) : w536890 e t → w536890 e' t' := fun ⟨H, a, b, c⟩ =>
  ⟨rename (Function.surjInv s) H, (map_ne_zero_iff _ (rename_injective _ (Function.injective_surjInv s))).2 a,
    (w283160 τ τ e e' _ 0).1 l ((w283160 σ τ e 0 H 0).2.2.2.2.2.2.2.2.2.1 b _), by
      rw [aeval_rename, ← c]
      exact congrArg (aeval · H) (_root_.funext fun i => (h _).trans (congrArg t (Function.surjInv_eq s i)))⟩
theorem w114293.w942729 {M κ δ l : ℕ} {D : w886607 M κ δ} {z : w480226 M} (h : z ∈ D.P l) {c : v641076} (n : (c : w687479) ≠ 0) : (c : w687479) • z ∈ D.P l :=
  ⟨smul_ne_zero n h.1, w740347.w886707.w174310 D.hom h.2.1 _, fun j => (h.2.2.1 j).elim fun q e => ⟨c * q, by rw [Pi.smul_apply, e]; rfl⟩, D.w146118 n h.2.2.2⟩
attribute [local irreducible] T in
theorem w960752 : w697402 := fun M κ δ k j G U D R _ _ e le => by
  refine ⟨⟨Fin.elim0, Fin.elim0, (·.elim0), mt (w114293.v498200 inl (by rintro (a | p); exacts [⟨a, rfl⟩, p.1.elim0]) le fun _ => rfl) R.gen⟩,
    fun l x ⟨c, y, hy, ne⟩ => ?_⟩
  have w087246 := Fintype.card_le_of_embedding R.S
  have w105579 := Fintype.card_le_of_embedding R.e
  have w358612 := R.le
  simp only [Fintype.card_fin, add_le_add_iff_right] at w087246 w105579
  have w862949 := Nat.mul_le_mul_left l w105579
  obtain ⟨Γ, d, w586492, g1, g2, w731638⟩ := not_not.1 (mt (B.w472507.v122109 (ν := κ) (Y := {x | ¬ _}) B.w472507.w074208 ne (k := e + k + (l + 1) * M) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, add_mul]; omega)) fun ⟨x, m, h⟩ => m h)
  obtain ⟨w802905, d', w538570, w179563⟩ := R.off
  refine ⟨R.Δ * rename R.e (map (algebraMap v641076 w687479) Γ), ⟨fun m => (D.prime.mem_or_mem m).elim w802905 fun m =>
    w586492 ((map_eq_zero_iff _ (map_injective _ (RingHom.injective _))).1 (R.ind _ m)), d' + d,
      w560616 1 12 ((Le.v570375 (w718892 12)).add (.v570375 g2)), w179563.mul (g1.map _).rename_isHomogeneous⟩, fun z m n => ?_⟩
  choose r hr using m.2.2.1
  obtain rfl : z = algebraMap v641076 w687479 ∘ r := _root_.funext hr
  rw [map_mul, mul_ne_zero_iff, eval_rename, Function.comp_assoc, ← map_eval, map_ne_zero (algebraMap v641076 w687479)] at n
  obtain ⟨w575353, ex⟩ := not_not.1 fun m => w731638 (r ∘ R.e) m n.2
  replace w575353 : r (R.e 0) ≠ 0 := w575353
  have i0 : (((r (R.e 0))⁻¹ : v641076) : w687479) ≠ 0 := (map_ne_zero (algebraMap v641076 w687479)).2 (inv_ne_zero w575353)
  have e1 : (fun l => ((r l / r (R.e 0) : v641076) : w687479)) = (((r (R.e 0))⁻¹ : v641076) : w687479) • (algebraMap v641076 w687479 ∘ r) :=
    _root_.funext fun l => congrArg Subtype.val (div_eq_inv_mul _ _)
  refine ⟨Fin.snoc c (r (R.e 0)), Fin.snoc y fun l => r l / r (R.e 0), fun i => ?_, mt (w114293.v498200
    (Sum.elim (fun a => inr (.last l, a)) (Sum.map id fun p => (p.1.castSucc, p.2))) ?_ le_rfl ?_) ex⟩
  · induction i using Fin.lastCases with
    | cast i => simpa only [Fin.snoc_castSucc] using hy i
    | last =>
      simp only [Fin.snoc_last, e1]
      exact ⟨(map_ne_zero (algebraMap v641076 w687479)).2 w575353, (smul_inv_smul₀ ((map_ne_zero (algebraMap v641076 w687479)).2 w575353) _).symm, w114293.w942729 m i0,
        div_self w575353, (B.w472507.w615984 w179563 _ _).trans_ne (mul_ne_zero (pow_ne_zero _ i0) n.1)⟩
  · rintro (a | ⟨i, a⟩)
    · exact ⟨inr (inl a), rfl⟩
    exact i.lastCases ⟨inl a, rfl⟩ fun i => ⟨inr (inr (i, a)), rfl⟩
  rintro (a | a | ⟨i, a⟩) <;> simp [w899098]

end w438756.P
