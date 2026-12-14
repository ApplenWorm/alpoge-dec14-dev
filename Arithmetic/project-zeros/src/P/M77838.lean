module
public import P.M63206

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace w920300.w196431

open w357961 w883580.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

theorem w010057 (N : w322504.{0} O)
    (h : ∀ a ∈ 𝔓, (⊤ : N.Sub Unit).map (Matrix.of fun _ _ : Unit => a) = ⊥) {a : O} (ha : a ∈ 𝔓)
    (x : N.W) : a • x = 0 := by
  have hx : (fun _ : Unit => a • x) ∈ ((⊤ : N.Sub Unit).map (Matrix.of fun _ _ : Unit => a)).1 := by
    refine Submodule.mem_map.2 ⟨fun _ => x, Submodule.mem_top, ?_⟩
    funext k
    simp [w830422]
  rw [h a ha] at hx
  change _ ∈ (⊥ : Submodule O (Unit → N.W)) at hx
  exact congrFun ((Submodule.mem_bot O).1 hx) ()

theorem w118164 (N : w322504.{0} O)
    (h : ∀ a ∈ 𝔓, (⊤ : N.Sub Unit).map (Matrix.of fun _ _ : Unit => a) = ⊥) :
    ∃ N' : w322504.{0} (O ⧸ 𝔓), Nonempty (w322504.w196431 N N') := by
  have hT : Module.IsTorsionBySet O N.W (𝔓 : Set O) := fun x a => w010057 N h a.2 x
  letI : Module (O ⧸ 𝔓) N.W := hT.module
  haveI : IsScalarTower O (O ⧸ 𝔓) N.W := ⟨fun a s x => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
    change (a * b) • x = a • (b • x)
    exact mul_smul a b x⟩
  haveI : SMulCommClass (O ⧸ 𝔓) O N.W := ⟨fun s a x => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
    change b • (a • x) = a • (b • x)
    exact smul_comm b a x⟩
  have w799057 : ∀ s : O ⧸ 𝔓, N.tov747052.w689323 (DistribSMul.toLinearMap O N.W s) := by
    intro s
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
    have e : DistribSMul.toLinearMap O N.W (Ideal.Quotient.mk 𝔓 b) =
        algebraMap O (Module.End O N.W) b := by
      ext x
      rw [Module.algebraMap_end_apply, ← Ideal.Quotient.algebraMap_eq]
      exact algebraMap_smul (O ⧸ 𝔓) b x
    rw [e]
    exact v747052.w645144 (M := N.tov747052) b
  have hact : ∀ {ι κ : Type} [Fintype ι] (t : Matrix κ ι O) (y : ι → N.W),
      v089970 N.W (t.map (algebraMap O (O ⧸ 𝔓))) y = v089970 N.W t y := by
    intro ι κ _ t y
    funext k
    simp only [w830422, Matrix.map_apply, algebraMap_smul]
  let up : ∀ {ι : Type}, Submodule O (ι → N.W) → Submodule (O ⧸ 𝔓) (ι → N.W) := fun A =>
    { carrier := A
      add_mem' := A.add_mem
      zero_mem' := A.zero_mem
      smul_mem' := fun s x hx => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective s
        rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
        exact A.smul_mem b hx }
  have hres : ∀ {ι : Type} (A : Submodule O (ι → N.W)), (up A).restrictScalars O = A :=
    fun A => Submodule.ext fun _ => Iff.rfl
  let e : ∀ (ι : Type) [Fintype ι], N.Sub ι ≃o (w322504.w933175 N w799057).Sub ι := fun ι _ =>
    { toFun := fun A => ⟨up A.1, by change (up A.1).restrictScalars O ∈ N.D ι; rw [hres]; exact A.2⟩
      invFun := fun B => w322504.w267037 N w799057 B
      left_inv := fun A => Subtype.ext (Submodule.ext fun _ => Iff.rfl)
      right_inv := fun B => Subtype.ext (Submodule.ext fun _ => Iff.rfl)
      map_rel_iff' := ⟨fun hle _ hx => hle hx, fun hle _ hx => hle hx⟩ }
  refine ⟨w322504.w933175 N w799057, ⟨{ app := e, w694423 := ?_, w169061 := ?_, w884161 := ?_ }⟩⟩
  · intro ι _ A
    have h1 : w322504.w267037 N w799057 (e ι A) = A := Subtype.ext (Submodule.ext fun _ => Iff.rfl)
    change (N.rel (w322504.w267037 N w799057 (e ι A)) (w322504.w267037 N w799057 ⊥)).toReal = (N.rel A ⊥).toReal
    rw [h1]
    exact congrArg (fun X => (N.rel A X).toReal) (Subtype.ext (Submodule.ext fun _ => Iff.rfl))
  · intro ι κ _ _ t A
    refine Subtype.ext (Submodule.ext fun x => ?_)
    change x ∈ A.1.map (v089970 N.W t) ↔ x ∈ (up A.1).map (v089970 N.W (t.map (algebraMap O (O ⧸ 𝔓))))
    change (∃ y, y ∈ A.1 ∧ v089970 N.W t y = x) ↔
      ∃ y, y ∈ A.1 ∧ v089970 N.W (t.map (algebraMap O (O ⧸ 𝔓))) y = x
    simp only [hact]
  · intro ι κ _ _ t B
    refine Subtype.ext (Submodule.ext fun x => ?_)
    change x ∈ B.1.comap (v089970 N.W t) ↔ x ∈ (up B.1).comap (v089970 N.W (t.map (algebraMap O (O ⧸ 𝔓))))
    change v089970 N.W t x ∈ B.1 ↔ v089970 N.W (t.map (algebraMap O (O ⧸ 𝔓))) x ∈ up B.1
    exact Iff.of_eq (congrArg (fun y => y ∈ B.1) (hact t x).symm)

theorem w514072.v407508 {B : v640539 𝔽 O M P 𝔓} (l : w514072 B) :
    ∀ a ∈ 𝔓, (⊤ : l.N.Sub Unit).map (Matrix.of fun _ _ : Unit => a) = ⊥ := by
  intro a ha
  have hrange : ∀ X : l.N.Sub Unit, l.above X ∈ B.T.C Unit ∧ w431610.low B.T Unit ≤ l.above X ∧
      l.above X ≤ B.T.o.pow Unit := fun X => (l.range (l.above X)).1 ⟨X, rfl⟩
  have hbot : l.above (⊥ : l.N.Sub Unit) = w431610.low B.T Unit := by
    obtain ⟨X₀, w640087⟩ := (l.range (w431610.low B.T Unit)).2
      ⟨w431610.w619282, le_rfl, w431610.w671802⟩
    refine le_antisymm ?_ (hrange ⊥).2.1
    rw [← w640087]
    exact l.above.monotone bot_le
  apply l.above.injective
  rw [hbot, l.map]
  refine sup_eq_right.2 ?_
  by_cases h0 : a = 0
  · subst h0
    have hz : ((B.iso Unit).symm (l.above ⊤)).map (Matrix.of fun _ _ : Unit => (0 : O)) = ⊥ := by
      refine Subtype.ext ?_
      change Submodule.map (v089970 _ (0 : Matrix Unit Unit O)) _ = ⊥
      rw [w603256, Submodule.map_zero]
    change B.iso Unit (((B.iso Unit).symm (l.above ⊤)).map _) ≤ _
    rw [hz, (B.iso Unit).map_bot]
    exact bot_le
  · have ht : (Matrix.of fun _ _ : Unit => a) = a • (1 : Matrix Unit Unit O) := by
      ext ⟨⟩ ⟨⟩
      simp
    have w107972 : 1 ≤ B.val a := (B.w086193 a h0 1).1 (by simpa using ha)
    change B.iso Unit (((B.iso Unit).symm (l.above ⊤)).map _) ≤ _
    rw [ht, B.scalar a h0 _ (hrange ⊤).1]
    calc B.T.w857491 (B.val a : ℝ) (l.above ⊤) ≤ B.T.w857491 1 (l.above ⊤) :=
          v556251.w884251 (by exact_mod_cast w107972) (hrange ⊤).1
      _ ≤ B.T.w857491 1 (B.T.o.pow Unit) :=
          (v556251.w369498 1 (hrange ⊤).1 v556251.w909028).2 (hrange ⊤).2.2

end w920300.w196431
