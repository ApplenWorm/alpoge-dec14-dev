import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M11823
import P.M76893
import P.M29070
import P.M65448
import P.M72952
import P.M24090
import P.M57673
import P.M88834
import P.M34837
import P.M92979

set_option linter.unusedSectionVars false
open Module Matrix w242173.K w123946 w217432 w357067 w357067.K
noncomputable section
namespace w442744

theorem w931788 {g r : ℕ} (P : ℕ → Prop) : w313887 (fun b => P (w899098 g r b)) ↔
    ∀ a < r ^ g * r ^ g, ∃ b < r ^ g * r ^ g, w716689 g r a b ∧ P b := by
  refine ⟨fun h a u => ?_, fun h a => ?_⟩
  · obtain ⟨b, v, w⟩ := h ((w899098 g r).symm ⟨a, u⟩)
    exact ⟨_, (w899098 g r b).2, (w204162 ⟨a, u⟩ _).1 (by rwa [Equiv.symm_apply_apply]), w⟩
  · obtain ⟨b, u, v, w⟩ := h _ (w899098 g r a).2
    refine ⟨(w899098 g r).symm ⟨b, u⟩, ?_, by simpa using w⟩
    have := (w204162 (w899098 g r a) ⟨b, u⟩).2 v
    rwa [Equiv.symm_apply_apply] at this

theorem w126275 {Ω : Type} [Field Ω] (e : w340002 →+* Ω)
    {A : (w340002 × ℕ × ℕ) × ℕ × ℕ → List (List (List ℕ × w340002))} (ζ : w340002) (g r D N : ℕ)
    (hA : ∀ (l : ℕ) (x : List ℕ → Ω),
      (∀ w ∈ A ((ζ, g, r), l, N), (w.map fun t => x t.1 * e t.2).sum = 0) ↔
        ∀ M : Fin g → Fin g → ℤ, (∑ i, M i i).toNat ≤ N →
          ∑ m : Fin l → w529675 (Fin g) r, x (List.ofFn fun j => w899098 g r (m j)) * row m (e ζ) M = 0)
    (Y : ℕ → Ω) (n : ℕ) (hn : n = r ^ g * r ^ g) :
    (∀ l < D + 1, ∀ x : ℕ → Ω,
      (∀ w ∈ A ((ζ, g, r), l, N), (w.map fun t => x (Encodable.encode t.1) * e t.2).sum = 0) →
      ((List.range (n ^ l)).map fun j =>
        x (Encodable.encode ((List.range l).map fun i => j / n ^ i % n)) *
        (((List.range l).map fun i => j / n ^ i % n).map Y).prod).sum = 0) ↔
      w273579 (e ζ) D N fun b => Y (w899098 g r b) := by
  subst hn
  refine forall_congr' fun l => imp_congr Nat.lt_succ_iff ?_
  have j : Function.Injective fun m : Fin l → w529675 (Fin g) r =>
      Encodable.encode (List.ofFn fun j => (w899098 g r (m j) : ℕ)) := fun m m' h =>
    _root_.funext fun j => (w899098 g r).injective
      (Fin.ext (congrFun (List.ofFn_injective (Encodable.encode_injective h)) j))
  rw [j.surjective_comp_right.forall]
  refine forall_congr' fun x => imp_congr ?_ ?_
  · simpa only [Nat.cast_le, Function.comp_apply] using hA l fun s => x (Encodable.encode s)
  · rw [← w604814 g r l fun s => x (Encodable.encode s) * (s.map Y).prod]
    simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]

attribute [local irreducible] Computable

open w247045.U in
theorem w530827 [Primcodable w340002] {e : w262670} (he : w052514 e) :
    w247045.U.w673381 e fun (a : (w340002 × ℕ × ℕ) × ℕ × ℕ) l _ V =>
      w313887 (fun b => V 0 (w899098 a.1.2.1 a.1.2.2 b) ≠ 0) ∧
        w273579 (e l a.1.1) a.2.1 a.2.2 fun b => V 0 (w899098 a.1.2.1 a.1.2.2 b) := by
  have := he.w692093
  obtain ⟨A, hA, h⟩ := w397392
  obtain ⟨n, en⟩ : ∃ n : (w340002 × ℕ × ℕ) × ℕ × ℕ → ℕ,
    n = fun a => a.1.2.2 ^ a.1.2.1 * a.1.2.2 ^ a.1.2.1 := ⟨_, rfl⟩
  have hn : Computable n := by rw [en]; fun_prop
  have r : ComputablePred fun z : (((w340002 × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ =>
      w716689 z.1.1.1.2.1 z.1.1.1.2.2 z.1.2 z.2 :=
    w686899.w536098 w099507 (g := fun z : (((w340002 × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ => (z.1.1.1.2, z.1.2, z.2))
      (by fun_prop)
  have a₁ : w673381 e fun (a : (w340002 × ℕ × ℕ) × ℕ × ℕ) l _ V => ∀ i < n a, ∃ j < n a,
      w716689 a.1.2.1 a.1.2.2 i j ∧ ¬ V 0 j = 0 :=
    .w242823 hn (.w818259 (hn.comp .fst) (.v873474 (.const r) ((w193074.v910903 0 Computable.snd).eq .v665726).v560486))
  have h₁ : Computable fun x : ((w340002 × ℕ × ℕ) × ℕ × ℕ) × ℕ => A (x.1.1, x.2, x.1.2.2) :=
    hA.comp (by fun_prop)
  have a₃ : w673381 e fun (x : ((w340002 × ℕ × ℕ) × ℕ × ℕ) × ℕ) l _ V => ∀ w ∈ A (x.1.1, x.2, x.1.2.2),
      (w.map fun t => V 0 (Encodable.encode t.1) * e l t.2).sum = 0 :=
    .w785399 h₁ ((w193074.v945294 ((w193074.v910903 0 (w686899.v299010 (Computable.fst.comp .snd))).mul
      (.const (Computable.snd.comp .snd))) .snd).eq .v665726)
  have h₂ : Computable fun z : (((w340002 × ℕ × ℕ) × ℕ × ℕ) × ℕ) × ℕ =>
      (List.range z.1.2).map fun i => z.2 / n z.1.1 ^ i % n z.1.1 := by fun_prop
  have h₃ : Computable fun x : ((w340002 × ℕ × ℕ) × ℕ × ℕ) × ℕ => List.range (n x.1 ^ x.2) := by
    fun_prop
  have a₄ : w673381 e fun (x : ((w340002 × ℕ × ℕ) × ℕ × ℕ) × ℕ) l _ V =>
      ((List.range (n x.1 ^ x.2)).map fun j =>
        V 0 (Encodable.encode ((List.range x.2).map fun i => j / n x.1 ^ i % n x.1)) *
        (((List.range x.2).map fun i => j / n x.1 ^ i % n x.1).map (V 1)).prod).sum = 0 :=
    (w193074.v945294 ((w193074.v910903 0 (w686899.v299010 h₂)).mul (w193074.v967958 (w193074.v910903 1 Computable.snd) h₂)) h₃).eq
      .v665726
  have a₅ : w673381 e fun (a : (w340002 × ℕ × ℕ) × ℕ × ℕ) l _ V => ∀ k < a.2.1 + 1, ∀ x : ℕ → PadicAlgCl l,
      (∀ w ∈ A (a.1, k, a.2.2), (w.map fun t => x (Encodable.encode t.1) * e l t.2).sum = 0) →
      ((List.range (n a ^ k)).map fun j =>
        x (Encodable.encode ((List.range k).map fun i => j / n a ^ i % n a)) *
        (((List.range k).map fun i => j / n a ^ i % n a).map (V 0)).prod).sum = 0 :=
    .w242823 (by fun_prop) (.all (a₃.v817128 a₄))
  refine (a₁.v873474 a₅).w587039 ?_
  rintro ⟨⟨ζ, g, r⟩, D, N⟩ l _ V
  subst en
  exact and_congr (w931788 fun j => V 0 j ≠ 0).symm
    (w126275 _ ζ g r D N (fun k x => h ζ g r k N _ _ x) (V 0) _ rfl)

open w247045.U in
theorem w668301 [Primcodable w340002] {e : w262670} (he : w052514 e) :
    ComputablePred fun a : ((w340002 × ℕ × ℕ) × ℕ × ℕ) × List w340002 =>
      w313887 (fun b => a.2.getD (w899098 a.1.1.2.1 a.1.1.2.2 b) 0 ≠ 0) ∧
        w273579 a.1.1.1 a.1.2.1 a.1.2.2 fun b => a.2.getD (w899098 a.1.1.2.1 a.1.1.2.2 b) 0 := by
  have := he.w692093
  have hn : Computable fun a : ((w340002 × ℕ × ℕ) × ℕ × ℕ) × List w340002 =>
      a.1.1.2.2 ^ a.1.1.2.1 * a.1.1.2.2 ^ a.1.1.2.1 := by fun_prop
  have hc : Computable fun x : (((w340002 × ℕ × ℕ) × ℕ × ℕ) × List w340002) × ℕ => x.1.2.getD x.2 0 := by
    fun_prop
  have d : w673381 e fun (a : ((w340002 × ℕ × ℕ) × ℕ × ℕ) × List w340002) l _ _ => ∀ w : ℕ → PadicAlgCl l,
      (∀ i < a.1.1.2.2 ^ a.1.1.2.1 * a.1.1.2.2 ^ a.1.1.2.1, w i = e l (a.2.getD i 0)) →
      w313887 (fun b => w (w899098 a.1.1.2.1 a.1.1.2.2 b) ≠ 0) ∧
        w273579 (e l a.1.1.1) a.1.2.1 a.1.2.2 fun b => w (w899098 a.1.1.2.1 a.1.1.2.2 b) :=
    .all ((w673381.w242823 hn ((w193074.v910903 0 Computable.snd).eq (.const hc))).v817128 ((w530827 he).comp .fst))
  refine (w686899.w536098 (d.w617252 he) (g := fun a => (a, 2)) (by fun_prop)).of_eq ?_
  rintro ⟨⟨⟨ζ, g, r⟩, D, N⟩, L⟩
  have k : (w313887 (fun b => e 2 (L.getD (w899098 g r b) 0) ≠ 0) ∧
      w273579 (e 2 ζ) D N fun b => e 2 (L.getD (w899098 g r b) 0)) ↔
      w313887 (fun b => L.getD (w899098 g r b) 0 ≠ 0) ∧ w273579 ζ D N fun b => L.getD (w899098 g r b) 0 := by
    rw [w576002]
    simp only [_root_.map_ne_zero, ← map_prod, ← map_mul, ← map_sum, _root_.map_eq_zero, K.w273579]
  refine ⟨fun ⟨_, h⟩ => k.1 (h _ fun _ _ => rfl), fun h => ⟨inferInstance, fun w hw => ?_⟩⟩
  simp only [fun b : w529675 (Fin g) r => hw _ (w899098 g r b).2]
  exact k.2 h

end w442744

end
