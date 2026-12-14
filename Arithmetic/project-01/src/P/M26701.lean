import P.M95326
import P.M63904
import P.M79011

set_option autoImplicit false
noncomputable section
namespace w258468.w149684
open MvPolynomial Set IntermediateField GT w803620.w181412
open w848704 (w687479)

theorem w441847 (w676138 : w803620.w846000) (w790521 : w803620.w992987) (w761743 : w803620.w942037) {K F R L : Type} [Field K] [CharZero K] [Field F] [CharZero F] [Field R] [Field L] [Algebra K F] [Algebra K R] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] [Algebra.IsAlgebraic K F] (j : R →ₐ[K] L) (ge : w803620.v775441 K R) (fr : w803620.v810589 F j) {n m δ : ℕ} {z : Fin n → R}
    {D : Fin n → Derivation K R R} (b : IsTranscendenceBasis K z) (du : (Matrix.of fun i j => D i (z j)) = 1) (m0 : 0 < m) (le : m ≤ δ) {s : R} {w : Fin (n + 1) → R} (s0 : s ≠ 0)
    (hs : v703907 D m s) (hw : ∀ i, v703907 D m (s * w i)) (top : adjoin K (range w) = ⊤) : v752461 δ F L := by
  have w504903 := up j fr.1 top
  have f : (⊤ : IntermediateField F L).FG := w504903 ▸ fg_adjoin_of_finite (finite_range _)
  obtain ⟨D', w357546, -⟩ := (w676138 F L f _ (j ∘ z) (v042171 j b fr.2)).1
  have e := w790521 K F L R j ge fr _ z D D' m ⟨top ▸ fg_adjoin_of_finite (finite_range _), b, fun a c => (Matrix.ext_iff.2 du a c).trans Matrix.one_apply⟩ w357546
  have mem : ∀ g, v703907 D m g → j g ∈ w803620.w392597 D' m := fun g h => e.ge (Submodule.subset_span ⟨g, w824401.w667854 h, rfl⟩)
  have w271445 : j s ≠ 0 := (map_ne_zero j).2 s0
  obtain ⟨n', z', D'', m', g, a1, a2, a3, w560602, w531508⟩ := w824401.w499190 m0 ((w761743 F L f _ _ D' w357546 m).2.2.2.1.2 ⟨(Submodule.ne_bot_iff _).2 ⟨_, mem s hs, w271445⟩,
    w797073 (top_le_iff.1 (w504903.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨_, mem _ (hw i), _, mem s hs, by
      rw [map_mul, mul_div_cancel_left₀ _ w271445, Function.comp_apply]⟩))))⟩)
  exact ⟨n', z', D'', m', g, a1, a2, a3, w560602.trans le, w531508⟩

theorem w711549 (w676138 : w803620.w846000) (w401430 : w803620.w357598) (w790521 : w803620.w992987) (w761743 : w803620.w942037) : w258468.w881677 := by
  rintro ⟨G, cG, un⟩
  obtain ⟨δ, w439957, hδ⟩ := size
  refine ⟨_, v122109 cG w439957, fun σ n hn m hm K R _ _ _ _ z D r ψ hd ge b du w573381 hψ ht => ⟨_, le_rfl, ?_⟩⟩
  obtain ⟨d1, d2⟩ := hδ σ n m hn.2 hm.1 hm.2
  have w145665 : n + 1 ≤ δ σ := (Nat.succ_le_succ hn.2).trans d2
  have mem : ∀ g, g ∈ Submodule.span K (range ψ) ↔ v703907 D m g := Set.ext_iff.1 hψ
  obtain ⟨w085608, f1⟩ := v704198 ht
  obtain ⟨s, hs, s0, w, hw, w465623, top⟩ := gen hn.1 b w085608 (Submodule.span K (range ψ)) f1
  obtain ⟨_, E, _, hE, w597002⟩ := v602423 K (hd.trans (Nat.le_of_succ_le d2))
  obtain ⟨E', w277091, mE'⟩ := w585816 (k := w687479) E
  obtain ⟨L, _, _, _, _, j, fr⟩ := w401430.2 K R w085608 w687479
  have w504903 := up j fr.1 top
  have f : (⊤ : IntermediateField w687479 L).FG := w504903 ▸ fg_adjoin_of_finite (finite_range _)
  have g2 : v752461 (δ σ) w687479 (⊤ : IntermediateField w687479 L) := w441847 w676138 w790521 w761743
    ((((topEquiv (F := w687479) (E := L)).symm : L →ₐ[w687479] (⊤ : IntermediateField w687479 L)).restrictScalars K).comp j) ge
    ⟨up _ (w150785 f).2 fr.1, (topEquiv (F := w687479) (E := L)).trdeg_eq.trans fr.2⟩ b du hm.1 (hm.2.trans (Nat.le_of_succ_le d2)) s0 ((mem _).1 hs) (fun i => (mem _).1 (hw i)) top
  have w760190 := w969160 (F := w687479) j w465623
  obtain ⟨a, c, w015032, w271599, w986238, nb⟩ := v202846 hn.1 w145665 (j ∘ w) w504903 w760190
  refine v537254 j (w401430.1 K w687479 L R j w085608 ge fr).2.1 (fun j => {g | v703907 D j g}) (fun O _ _ => ⟨1, 0, by simp⟩)
    (fun _ _ _ _ p q O o c => w534775 O (fun u : Fin n → O => (Matrix.of fun i j => D i (u j)).det) (p O o c) (q O o c)) hm.1 ψ hψ hs s0 w hw w760190 w573381
    fun P₀ w237790 g => ?_
  obtain ⟨P, p, ⟨x, q, q'⟩, e⟩ := un w687479 (δ σ) (n + 1) w145665 ∅ algebraicIndependent_empty E' (w277091.trans_le hE) {x | eval x P₀ = 0}
    ⟨{P₀}, fun A hA => by rw [hA]; exact w237790.trans d1, by simp⟩ ⟨L, _, _, j ∘ w, a, c, ⊤, g, w015032, w271599, w986238, nb, g2⟩
  exact ⟨P, p, ⟨x, q, q'⟩, fun y hy => e _ ⟨hy, fun i => mE' _ (w597002 (y i))⟩⟩
end w258468.w149684
