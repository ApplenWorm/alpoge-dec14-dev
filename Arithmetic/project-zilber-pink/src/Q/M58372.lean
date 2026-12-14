module
public import Q.M10576
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

namespace w933934
open Finset w552359
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
variable {D D' D'' X X' Y Z : Type} [Fintype D] [Fintype D'] [Fintype D''] [Fintype X]
  [AddCommGroup Z]

def w145145 (e : Y × Z ≃ X) : Subgroup (Equiv.Perm X) :=
  Subgroup.centralizer (Set.range fun w : Z => w313531 e (fun _ => 1) (Equiv.addRight w))
lemma w724078 {e : Y × Z ≃ X} {p : Equiv.Perm X} :
    p ∈ w145145 e ↔ ∃ (σ : Y → Y) (v : Y → Z), ∀ y w, p (e (y, w)) = e (σ y, w + v y) := by
  rw [w145145, Subgroup.mem_centralizer_iff]
  constructor
  · intro hp
    choose o u hg using fun y => Prod.exists.1 (e.surjective (p (e (y, 0))))
    refine ⟨o, u, fun y w => ?_⟩
    simpa [← hg, add_comm] using (congrArg (· (e (y, 0))) (hp _ ⟨w, rfl⟩)).symm
  · rintro ⟨σ, v, hp⟩ _ ⟨w, rfl⟩
    ext x
    obtain ⟨⟨y, u⟩, rfl⟩ := e.surjective x
    simp [hp, add_right_comm]
def v735472 (n s : ℕ) (π : D → Equiv.Perm X) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (e : Y × v188849 s ≃ X), Fintype.card Y ≤ n ∧ ∀ k, π k ∈ w145145 e

lemma w381272 {ι : Type} [Fintype ι] {s : ℕ} (h : Fintype.card ι < 2 ^ s) (f : ℕ) (b : ι → v188849 s)
    (b' : ι → v188849 f) : ∃ φ : v188849 f →+ v188849 s, ∀ i, b i = φ (b' i) → b' i = 0 := by
  induction f with
  | zero => exact ⟨0, fun i _ => Subsingleton.elim _ _⟩
  | succ f ih =>
    obtain ⟨φ, hφ⟩ := ih fun i => Fin.tail (b' i)
    obtain ⟨u, -, hu⟩ := exists_mem_notMem_of_card_lt_card
      (s := univ.image fun i => b i - φ (Fin.tail (b' i))) (t := univ)
      (card_image_le.trans_lt (by simpa))
    refine ⟨.mk' (fun x => x 0 • u + φ (Fin.tail x)) fun x y => ?_, fun i hi => ?_⟩
    · rw [Pi.add_apply, add_smul, add_add_add_comm, ← map_add]; rfl
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (b' i 0) with h0 | h1
    · simp only [AddMonoidHom.mk'_apply, h0, zero_smul, zero_add] at hi
      exact funext fun j => Fin.cases h0 (congrFun (hφ i hi)) j
    · exact (hu (mem_image.2 ⟨i, mem_univ _, by simp [hi, h1]⟩)).elim

lemma unfold {F : Type} [AddCommGroup F] [Module (ZMod 2) F] [Finite F] {n s : ℕ} [Nonempty X]
    {π : D → Equiv.Perm X} (h : v735472 n (s + Module.finrank (ZMod 2) F) π)
    (hs : Fintype.card D * n < 2 ^ s) : ∃ (X' : Type) (_ : Fintype X') (_ : Nonempty X')
    (π' : D → Equiv.Perm X') (ε : X' × F ≃ X) (v : _), Lift π π' ε v ∧ v735472 n s π' := by
  obtain ⟨Y, _, e, hY, hπ⟩ := h
  choose σ v w573381 using fun k => w724078.1 (hπ k)
  let q := (Module.finBasis (ZMod 2) F).equivFun
  obtain ⟨t⟩ : Nonempty (v188849 (s + Module.finrank (ZMod 2) F) ≃ₗ[ZMod 2] v188849 s × F) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simp)
  obtain ⟨φ, hφ⟩ := w381272
    ((Fintype.card_prod D Y).trans_lt ((Nat.mul_le_mul_left _ hY).trans_lt hs)) _
    (fun z => (t (v z.1 z.2)).1) fun z => q (t (v z.1 z.2)).2
  let ε : (Y × v188849 s) × F ≃ X := (Equiv.prodAssoc _ _ _).trans <| ((Equiv.refl Y).prodCongr
    ((⟨fun a => (a.1 + φ (q a.2), a.2), fun a => (a.1 - φ (q a.2), a.2), fun _ => by simp,
      fun _ => by simp⟩ : v188849 s × F ≃ _).trans t.symm.toEquiv)).trans e
  let c k y := (t (v k y)).1 - φ (q (t (v k y)).2)
  let p k (o : Y × v188849 s) := (σ k o.1, o.2 + c k o.1)
  have hp k o d : π k (ε (o, d)) = ε (p k o, d + (t (v k o.1)).2) := by
    show π k (e _) = e _
    rw [w573381]
    congr 2
    apply t.injective
    ext : 1 <;> simp [p, c, map_add] <;> abel
  refine ⟨_, inferInstance, ⟨((e.symm (Classical.arbitrary X)).1, 0)⟩, fun k => .ofBijective (p k)
    (Finite.injective_iff_bijective.1 fun o o' ho => congrArg Prod.fst
        (ε.injective ((π k).injective (a₁ := ε (o, (t (v k o'.1)).2)) (a₂ := ε (o', _))
    (by rw [hp, hp, ho, add_comm])))), ε,
    fun k o => (t (v k o.1)).2, ⟨hp, fun k ⟨y, a⟩ ho => ?_⟩, Y, inferInstance, .refl _, hY,
    fun k => w724078.2 ⟨σ k, c k, fun _ _ => rfl⟩⟩
  have h2 : a + c k y = a := congrArg Prod.snd ho
  exact q.map_eq_zero_iff.1 (hφ (k, y) (sub_eq_zero.1 (add_eq_left.1 h2)))

end
end w933934
