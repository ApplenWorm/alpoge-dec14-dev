import P.M36587
import P.M07212
set_option autoImplicit false

noncomputable section
namespace w258468.w824401
open GT w803620 w740347.w196953.J
open IntermediateField (adjoin adjoin_le_iff subset_adjoin)
variable {k K : Type} [Field k] [Field K] [Algebra k K] {m : ℕ}

theorem w667854 {n : ℕ} {D : Fin n → Derivation k K K} {g : K} (h : v703907 D m g) : g ∈ w392597 D m := w106561.2 fun O o => by
  obtain ⟨a, u, e⟩ := h O o.1 o.2
  refine ⟨fun i => u i, fun i => (u i).2, ?_⟩
  rw [one_mul, ← map_pow]
  exact (O.valuation_le_iff _ _).2 ⟨a, e.symm⟩

theorem w499190 (m0 : 0 < m) (h : v080436 k K m) : v752461 m k K := by
  obtain ⟨σ, _, _, z, D, w357546, g, w586492, hg⟩ := h
  have e := (Fintype.equivFin σ).symm
  have r : ∀ a, w161820 D m (fun _ => 1) a → v703907 (D ∘ e) m a := fun a ha => v675756 fun O o => by
    obtain ⟨u, hu, le⟩ := ha O o
    refine ⟨u ∘ e, fun i => hu _, ?_⟩
    rwa [show w707046 (D ∘ e) (u ∘ e) = w707046 D u from Matrix.det_submatrix_equiv_self e (Matrix.of fun a b => D a (u b))]
  refine ⟨_, z ∘ e, D ∘ e, m, g, (isTranscendenceBasis_equiv e).2 w357546.tb, Matrix.ext fun a b => (w357546.dual _ _).trans ?_, m0, le_rfl, w586492,
    r g fun O o => (hg O o).mono ((inv_le_one₀ (w414510 z O)).2 (w017923 z O)), fun i => ?_⟩
  · simp [Matrix.one_apply]
  · rw [mul_comm]
    exact r _ fun O o => (hg O o).smul ((mul_inv_le_iff₀ (w414510 z O)).2 ((w647261 z O (e i)).trans_eq (one_mul _).symm))

theorem w563670 (w761743 : w803620.w942037) : w258468.w756060 := by
  intro bdd N
  choose m₀ hm using bdd
  obtain ⟨m, m0, mm⟩ : ∃ m > 0, ∀ n ≤ N, m₀ n ≤ m := ⟨∑ n ∈ Finset.range (N + 1), m₀ n + 1, Nat.succ_pos _, fun n h =>
    (Finset.single_le_sum (f := m₀) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le h))).trans (Nat.le_succ _)⟩
  refine ⟨m, fun k K _ _ _ _ _ t gt => w499190 m0 ?_⟩
  obtain ⟨fg, n, z, D, _, _, tb, w293545, -⟩ := id gt
  have nN : n ≤ N := by
    rw [← tb.cardinalMk_eq_trdeg, Cardinal.mk_fin] at t
    exact_mod_cast t
  have gen : ∀ B : IntermediateField k K, (∀ g ∈ w392597 D m, ∀ g' ∈ w392597 D m, g / g' ∈ B) → ∀ x, x ∈ B := fun B hB x =>
    ((hm n m (mm n nN) k K z D w803620.w824401.w281695 gt tb w293545).ge.trans (adjoin_le_iff.2 (by
      rintro _ ⟨g, g', r, r', rfl⟩
      exact hB g (w667854 r) g' (w667854 r')))) IntermediateField.mem_top
  refine (w761743 k K fg (Fin n) z D ⟨fg, tb, fun a b => congrFun (congrFun w293545 a) b⟩ m).2.2.2.1.2 ⟨fun b => ?_,
    ⟨fun x => isAlgebraic_algebraMap (⟨x, gen _ (fun g r g' r' => subset_adjoin _ _ (Set.mem_setOf.2 ⟨g, r, g', r', rfl⟩)) x⟩ :
      adjoin k {a | ∃ g ∈ w392597 D m, ∃ g' ∈ w392597 D m, a = g / g'})⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | p
  · exact one_ne_zero ((Submodule.eq_bot_iff _).1 b 1 (w667854 fun O _ _ => ⟨1, Fin.elim0, by simp⟩))
  · obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (gen ⊥ (fun g r g' _ => by
      rw [(Submodule.eq_bot_iff _).1 b g r, zero_div]
      exact zero_mem _) (z ⟨0, p⟩))
    exact tb.1.transcendental ⟨0, p⟩ (by rw [← hc]; exact isAlgebraic_algebraMap c)
end w258468.w824401
