module
public import P.M01468

@[expose] public section

noncomputable section
namespace w387988.w430892
namespace w736352
open MvPolynomial w473788
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : w473788 ρ}

theorem w687823 (E : Type) {L : Type} [Field E] [Field L] [Algebra E L] (y : Fin (r + 1) → L) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range y)) ≤ ((r + 1 : ℕ) : Cardinal) := by
  let F := IntermediateField.adjoin E (Set.range y)
  let y' : Fin (r + 1) → F := fun l => ⟨y l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
  have htop : IntermediateField.adjoin E (Set.range y') = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  haveI : Algebra.IsAlgebraic (Algebra.adjoin E (Set.range y')) F := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    refine ⟨fun a => ?_⟩
    exact isAlgebraic_algebraMap (⟨a, htop ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin E (Set.range y'))
  calc Algebra.trdeg E F ≤ Cardinal.mk (Set.range y') := Algebra.IsAlgebraic.trdeg_le_cardinalMk E (Set.range y')
    _ ≤ Cardinal.mk (Fin (r + 1)) := Cardinal.mk_range_le
    _ = ((r + 1 : ℕ) : Cardinal) := Cardinal.mk_fin _

theorem w278811 (G : ω.w606158) (hρ : v178736 ρ) (E : Type) [Field E] [Algebra k E] :
    ∃ (d : ℕ) (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra E L) (_ : IsScalarTower k E L)
      (W : G.v294081 L) (b : Fin (r + 1)) (y : Fin (r + 1) → L), ω.w402805 b y ∧ W.v753664 y ∧
      (d : Cardinal) ≤ Algebra.trdeg E (IntermediateField.adjoin E (Set.range y)) ∧
      ∀ (L' : Type) [Field L'] [Algebra k L'] [Algebra E L'] [IsScalarTower k E L'] (W' : G.v294081 L')
        (b' : Fin (r + 1)) (y' : Fin (r + 1) → L'), W'.v753664 y' → ω.w402805 b' y' →
        Algebra.trdeg E (IntermediateField.adjoin E (Set.range y')) ≤ d := by
  classical
  let S : ℕ → Prop := fun n => ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra E L)
    (_ : IsScalarTower k E L) (W : G.v294081 L) (b : Fin (r + 1)) (y : Fin (r + 1) → L), ω.w402805 b y ∧ W.v753664 y ∧
      (n : Cardinal) ≤ Algebra.trdeg E (IntermediateField.adjoin E (Set.range y))
  have hS0 : S 0 := by
    obtain ⟨b, y, hy, hW⟩ := v294081.w940428 hρ (0 : G.v294081 E)
    exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, 0, b, y, hy, hW, by simp⟩
  have w886785 : ∀ n, S n → n ≤ r + 1 := by
    rintro n ⟨L, _, _, _, _, W, b, y, -, -, hn⟩
    exact_mod_cast hn.trans (w687823 E y)
  have hSd : S (Nat.findGreatest S (r + 1)) := Nat.findGreatest_spec (P := S) (Nat.zero_le _) hS0
  obtain ⟨L, _, _, _, _, W, b, y, hy, hW, hd⟩ := hSd
  refine ⟨Nat.findGreatest S (r + 1), L, inferInstance, inferInstance, inferInstance, inferInstance, W, b, y, hy, hW,
    hd, ?_⟩
  intro L' _ _ _ _ W' b' y' hW' hc'
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 ((w687823 E y').trans_lt Cardinal.natCast_lt_aleph0)
  rw [hm] at hlt
  have hdm : Nat.findGreatest S (r + 1) < m := by exact_mod_cast hlt
  have hS1 : S (Nat.findGreatest S (r + 1) + 1) :=
    ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, W', b', y', hc', hW', by
      rw [hm]; exact_mod_cast hdm⟩
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (w886785 _ hS1) hS1

theorem w107072 (G : ω.w606158) (hρ : v178736 ρ) {E L : Type} [Field E] [Field L] [Algebra k E]
    [Algebra k L] [Algebra E L] [IsScalarTower k E L] {W : G.v294081 L} {x : Fin (r + 1) → L} (hW : W.v753664 x)
    (c : G.v294081 E) {y : Fin (r + 1) → L} {b : Fin (r + 1)}
    (hy : (G.map hρ (IsScalarTower.toAlgHom k E L) c - W).v753664 y) (hb : y b = 1) (l : Fin (r + 1)) :
    y l ∈ IntermediateField.adjoin E (Set.range x) := by
  let F := IntermediateField.adjoin E (Set.range x)
  let w943003 : Fin (r + 1) → F := fun l => ⟨x l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
  let cF : Fin (r + 1) → F := fun l => algebraMap E F (c.1.rep l)
  have w916902 : (G.map hρ (IsScalarTower.toAlgHom k E L) c).v753664 fun l => (F.val.restrictScalars k) (cF l) :=
    G.w508735 hρ (IsScalarTower.toAlgHom k E L) (v294081.w627354 c)
  have hWx : W.v753664 fun l => (F.val.restrictScalars k) (w943003 l) := hW
  obtain ⟨z, hz, -⟩ := G.w518514 (F.val.restrictScalars k) Subtype.val_injective
    (F.val.restrictScalars k) cF w943003 w916902 hWx w916902 hWx
  obtain ⟨u, -, hyz⟩ := hz.w317189 hy
  have hb' : u * ((z b : F) : L) = 1 := by
    have := congrFun hyz b
    rw [hb] at this
    simpa using this.symm
  have huF : u ∈ F := by
    rw [eq_inv_of_mul_eq_one_left hb']
    exact inv_mem (z b).2
  rw [congrFun hyz l]
  exact mul_mem huF (z l).2

theorem w488274 (G : ω.w606158) (hρ : v178736 ρ) {E L : Type} [Field E] [Field L] [Algebra k E]
    [Algebra k L] [Algebra E L] [IsScalarTower k E L] {W : G.v294081 L} {x : Fin (r + 1) → L} (hW : W.v753664 x)
    (c : G.v294081 E) {y : Fin (r + 1) → L} {b : Fin (r + 1)}
    (hy : (G.map hρ (IsScalarTower.toAlgHom k E L) c - W).v753664 y) (hb : y b = 1) :
    Algebra.trdeg E (IntermediateField.adjoin E (Set.range y)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range x)) :=
  trdeg_le_of_injective (IntermediateField.inclusion (IntermediateField.adjoin_le_iff.2
    (Set.range_subset_iff.2 fun l => w107072 G hρ hW c hy hb l)))
    (IntermediateField.inclusion_injective _)

end w736352
end w387988.w430892
