import P.M45289
import P.M62016
set_option autoImplicit false

namespace w675311.E
open MvPolynomial w341306 w341306.w618655

theorem w399778.small {s N d : ℕ} {K : Type} [Field K] {F : w572068 s N K} (m : w294144 d F) {α : v973332 s N →₀ ℕ} (n : F.coeff α ≠ 0)
    (q : v973332 s N) : α q ≤ d :=
  (Finset.single_le_sum (f := fun i => α (q.1, i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q.2)).trans_eq
    ((Finset.mem_filter.1 (m (mem_support_iff.2 n))).2 q.1)

attribute [local irreducible] w141595 w547636 w770926

theorem w432654 : v119115 → w990209 → w429736 w155721 → w724677 := by
  intro o e f
  obtain ⟨c1, h1, H1⟩ := f (fun _ _ => 0) (Computable.const 0)
  obtain ⟨c2, h2, H2⟩ := e.w155424
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have w674330 : Computable fun σ : ℕ => σ + 1 := Computable.succ
  have w399631 : Computable fun σ : ℕ => (σ + 1) ^ ((σ + 1) * σ) := ((e.w382273 _ _).2 w674330 ((e.w382273 _ _).2 w674330 i0).2.1).2.2.1
  have w514551 : Computable fun σ : ℕ => σ + 2 * (σ + 1) ^ ((σ + 1) * σ) :=
    ((e.w382273 _ _).2 i0 ((e.w382273 _ _).2 (Computable.const 2) w399631).2.1).1
  obtain ⟨u, w144888, hu⟩ : ∃ u : ℕ → ℕ, Computable u ∧ ∀ σ, σ + 2 * (σ + 1) ^ ((σ + 1) * σ) ≤ u σ := ⟨_, w514551, fun _ => le_rfl⟩
  have w532452 : Computable fun σ : ℕ => c1 (u σ) + u σ := ((e.w382273 _ _).2 (h1.comp w144888) w144888).1
  refine ⟨fun σ => c2 (c1 (u σ) + u σ), h2.comp w532452, ?_⟩
  intro σ s N n d a b K _ _ F l _ w281695 g H H0 sz i j
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  have w574477 := ((o.w149801 s N n d a b K F).2 ℂ φ).2 w281695
  obtain ⟨G, w659517, hG⟩ := o.w669462 s N n d a b ℂ _ w574477
  obtain ⟨T, y, w864910, w223984, y2⟩ := w399778.v828609 d (fun b α => cond b (F.coeff α) ((w547636 g.val F).coeff α)) (by
    rintro (_ | _) α m
    · exact w399778.small (((o.w547636 s N K F).2.2.2.1 d w281695.w248965).1 g.val) m
    · exact w399778.small w281695.w248965 m)
  have w826075 := w864910.trans (w399778.size (σ := σ) (by omega) (by omega) (by omega))
  have hσ := hu σ
  have en : ∀ t : K, (t = 0 ∨ ∃ i, y i = t) → φ t ∈ w536605 (φ ∘ y) := fun t h =>
    h.imp (fun z => (congrArg φ z).trans (map_zero φ)) fun ⟨i, z⟩ => ⟨i, congrArg φ z⟩
  obtain ⟨k, w265582, w044465⟩ := H1 (u σ) ⟨s, N, n, d, a, b, 0, T, G, φ ∘ y, g.val.map φ⟩
    ⟨show s + N + n + d + a + b + 0 + T ≤ u σ by omega,
      fun j => ((hG _).1 (Submodule.subset_span ⟨j, rfl⟩)).2.totalDegree_le.trans (by omega)⟩
  have p1 : (g.val.map φ).det ≠ 0 := fun z => g.det_ne_zero ((map_eq_zero φ).1 ((φ.map_det g.val).trans z))
  have p2 : ∀ Y, w393319 Y (w258717 G) = 0 → Y = 0 := fun Y z => by
    obtain ⟨I, t⟩ := w574477.trans
    rw [← w659517] at z
    have w := Matrix.eq_zero_of_mulVec_eq_zero t (v := fun r => Y r.1 r.2) (_root_.funext fun q =>
      ((o.w547636 s N ℂ (map φ F)).2.2.2.2.2.2.1 Y I q).symm.trans (by rw [z]; rfl))
    exact Matrix.ext fun p q => congrFun w (p, q)
  have w042049 : ∀ α, (w258717 G).coeff α ∈ w536605 (φ ∘ y) := fun α => by
    rw [← w659517, coeff_map]
    exact en _ (w223984 true α)
  have w182631 : ∀ α, (w547636 (g.val.map φ) (w258717 G)).coeff α ∈ w536605 (φ ∘ y) := fun α => by
    rw [← w659517, ← ((o.w547636 s N K F).2.2.2.2.2.1 ℂ φ).1, coeff_map]
    exact en _ (w223984 false α)
  refine H2 _ k (by omega) T (by omega) K y _ H H0 (fun t => ?_)
    (((e.transfer _ K ℂ φ 0 k 0 y).1 (g.val i j)).1 (w044465 p1 p2 w042049 w182631 i j))
  obtain ⟨_ | _, α, z⟩ := y2 t
  · exact z ▸ (sz α).2
  · exact z ▸ (sz α).1

end w675311.E
