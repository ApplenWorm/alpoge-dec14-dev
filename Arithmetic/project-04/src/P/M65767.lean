import P.M16746
import P.M69354
import P.M73481
set_option autoImplicit false

noncomputable section
namespace w258468.w547169.Y
open MvPolynomial Set w258468.W w258468.Y w258468.w838288.W
open w756626 (v071449 U)
open w848704 (w687479)
theorem w428105 (s : ℕ) : w488775 20 6 s (v115716 s) :=
  have m : w488775 20 2 s ((s + 1) ^ s) := .pow (.v639272 .v570375) .v570375
  show w488775 20 6 s ((s + 1) ^ s * (s + 1) ^ s + s * s + s + 1) from .v639272 (.add (.add (.mul m m) (.mul .v570375 .v570375)) .v570375)
theorem w411932 (z x : ℕ) : (U 30 ∘ fun n => U 9 (w199358 19 (100 ^ 4) (n + z))) x ≤ w199358 19 (101 ^ 4) (x + z) := by
  have a : w488775 19 (100 ^ 4) (x + z) (w199358 19 (100 ^ 4) (x + z)) := le_rfl
  rw [Function.comp_apply]
  exact (w488775.v987712 (w847157 30 _) (w488775.v987712 (w847157 9 _) a)).mono
theorem w856426 (w853816 : w258468.Y.w273120) (w087040 : w258468.Y.w232692) (w877684 : w258468.Y.w218252) (w641148 : w756626.w710439) (w296653 : w756626.w126738) (sub : w803620.w456900) (w401430 : w803620.w357598) : w258468.Y.w182884 := by
  intro w269440 wp
  obtain ⟨C₁, b₁, w087040⟩ := w087040 w269440
  obtain ⟨C₂, b₂, w877684⟩ := w877684 w269440 wp
  refine ⟨_, fun _ => le_rfl, fun s k _ _ _ N l t ht S ⟨T, d, hS⟩ ⟨e, dom⟩ => ?_⟩
  obtain ⟨n, hn, g, w674759, hg⟩ := w258468.w144492.w312980 T fun A m => (d A m).1
  obtain rfl : {x | ∀ i, eval x (g i) = 0} = S := Set.ext fun x => ⟨fun r => hS.ge (hg x r), fun r i => hS.le r _ (w674759 i)⟩
  choose a am ha using fun i => w546092 (d _ (w674759 i)).1
  have : Algebra.IsAlgebraic ℚ w687479 := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra w687479 k := (IsAlgClosed.lift (R := ℚ) (S := w687479) (M := k)).toRingHom.toAlgebra
  obtain ⟨K, _, _, _, _, _, _, -⟩ := w641148 w687479 k
  have p : (s + 1) ^ N ≤ (s + 1) ^ s := Nat.pow_le_pow_right s.succ_pos l
  have p2 := Nat.mul_le_mul (hn.trans p) p
  have w042049 := Nat.le_mul_self ((s + 1) ^ s)
  have w182631 := Nat.mul_le_mul_right s l
  have w603763 (i : Fin n) : v071449 (v115716 s) (map (Int.castRingHom w687479) (w317477 N s i)) :=
    ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((w731898 i).trans (by unfold v115716; omega)), fun m => by
      rw [coeff_map]
      exact w756626.w431187 ((w075628 i m).trans_lt (by unfold v115716; omega))⟩
  have cd : Fintype.card (Fin n × (Fin N → Fin (s + 1))) + N + 1 ≤ v115716 s := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    unfold v115716
    omega
  have ev (E : Type) [Field E] [Algebra k E] [Algebra w687479 E] (i x) :
      aeval (Sum.elim (fun q : Fin n × (Fin N → Fin (s + 1)) => algebraMap k E (a q.1 q.2)) x) (map (Int.castRingHom w687479) (w317477 N s i)) = aeval x (g i) := by
    rw [ha i, w546453]
    simp
  have mem (q : Fin n × (Fin N → Fin (s + 1))) : a q.1 q.2 ∈ IntermediateField.adjoin ℚ t := (am _ _).elim fun α r => r ▸ (d _ (w674759 _)).2 α
  have w621253 (E : Type) [Field E] [Algebra k E] [Algebra w687479 E] : v795964 (range fun i : Fin n => map (Int.castRingHom w687479) (w317477 N s i)) (fun q => algebraMap k E (a q.1 q.2)) = {x | ∀ i, aeval x (g i) = 0} :=
    Set.ext fun x => forall_mem_range.trans (forall_congr' fun i => by rw [ev])
  obtain ⟨m, hm, η, w942729, gp⟩ := w853816 K _ (fun n => U 9 (w199358 19 (100 ^ 4) (n + v115716 s))) (fun _ _ h => w756626.w185369 le_rfl (w235323 le_rfl le_rfl (Nat.add_le_add_right h _)))
    (fun n => ((Nat.le_add_right n _).trans w027287).trans (w756626.w187501 _ _)) fun q : Fin n × (Fin N → Fin (s + 1)) => algebraMap k K (a q.1 q.2)
  have w485854 : ∀ A ∈ range fun i : Fin n => map (Int.castRingHom w687479) (w317477 N s i), v071449 (m + v115716 s) A := forall_mem_range.2 fun i => (w603763 i).mono (Nat.le_add_left _ _)
  replace w942729 := w942729.mono (Nat.le_add_right m (v115716 s))
  obtain ⟨r, hr, P, w462872, ⟨x, w790841, xz⟩, w684590⟩ := w877684 (m + v115716 s) K _ N _ η (by omega) w485854 w942729 (w087040 (m + v115716 s) K _ N _ _ (by omega) w485854 η w942729
    (gp.v034485 (((b₁ _).trans (w235323 (by omega) (by norm_num) le_rfl)).trans (w756626.w187501 _ _)))
    ⟨e, (congrArg (w803620.v893965.w685947 e) (w621253 K)).mpr (w910061 sub w401430 dom)⟩)
  have c₂ : w488775 19 (100 ^ 3) (m + v115716 s) (C₂ (m + v115716 s)) := b₂ _
  have c₁ : w488775 19 (100 ^ 3) (m + v115716 s) N := .v570375
  have c₀ : w488775 19 (100 ^ 3 + 1) (m + v115716 s) (Fintype.card (Fin n × (Fin N → Fin (s + 1)))) := .v570375
  have c₃ : w488775 19 (100 ^ 4) (m + v115716 s) (Fintype.card (Fin n × (Fin N → Fin (s + 1))) + r * N + 1) := (w488775.v639272 (b := 1) (c₀.add (w488775.mul (hr.trans c₂) c₁))).mono
  have c₄ : w488775 19 (100 ^ 4) (m + v115716 s) (C₂ (m + v115716 s)) := c₂.mono
  have w319233 : w488775 20 6 s (101 ^ 4) := .pow .v952775 .v952775
  have c₆ : w488775 20 10 s (100 ^ 3) := .pow .v952775 .v952775
  have w114470 : w488775 20 (100 ^ 1) s (w199358 19 (100 ^ 3) (m + v115716 s)) := (bound (w428105 s) w319233 c₆ (w411932 _) (by omega) hm).mono
  exact (congrArg (v820467 _ _) (w621253 k)).mp (v537254 w296653 ht mem (fun A v => (w485854 A v).mono w027287) gp c₃ (w462872.mono c₄) (w462872.1.trans (c₂.trans w114470)) w790841 xz w684590)
end w258468.w547169.Y
