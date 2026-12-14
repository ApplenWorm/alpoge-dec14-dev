module
public import P.M07945
public import P.M05742
public import P.M55048
public import P.M10284

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w990366.w512535

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

variable {w : w883580.w178017}

theorem w874514 {r n : ℕ} : w192414 n (0 : w228079 r) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem w808271 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ))
    (n : ℕ) (a : Φ → w228079 r) (ha : ∀ φ, w192414 n (a φ)) (E : w131897 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n))
    (hE : w369767 E) (v : v617641) :
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    w225675 ((w.core P).v133105 (v173046.w720366 (w := w) P n a E v)) ^ 2 = ∑ φ, w183652 (P : ℕ) n (a φ) (a φ) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set S := w.sys P h7
  set Z : Φ → w131897 → Fin (r + 1) → ZMod ((P : ℕ) ^ n) := fun φ o l => E o (φ, l) with w508491
  have w131366 : w369767 fun o φ => Z φ o := by
    have := w063112.w523873 hE (Equiv.curry Φ (Fin (r + 1)) (ZMod ((P : ℕ) ^ n)))
    exact this
  obtain ⟨w336062, w222497⟩ := w834876.1 w131366
  let K : Φ → Set (w.core P).W'.M.F := fun φ => {y | ∃ b : w228079 r, w192414 n b ∧ y = w497057 S n b (Z φ) v}
  have h0 : ∀ φ, w497057 S n (0 : w228079 r) (Z φ) v = 0 := by
    intro φ
    have h := w802653 S (w874514 (r := r) (n := n)) (0 : ℝ≥0) (w336062 φ) v
    have h' : ((0 : ℝ≥0) • (0 : w228079 r)) = 0 := by ext; simp
    rw [h'] at h
    rw [h]
    simp
  have hK : ∀ φ, w848504 (K φ) := by
    intro φ
    refine ⟨⟨0, w874514, (h0 φ).symm⟩, ?_, ?_⟩
    · rintro c y ⟨b, hb, rfl⟩
      exact ⟨c • b, fun i => w883580.w467794.w540474 (hb i) c, (w802653 S hb c (w336062 φ) v).symm⟩
    · rintro y ⟨b, hb, rfl⟩ z ⟨b', hb', rfl⟩
      exact ⟨b + b', fun i => w883580.w043370.w390647 (hb i) (hb' i), (w758648 S hb hb' (w336062 φ) v).symm⟩
  have hN : ∀ φ, ∀ y ∈ K φ, w521195 y ∧ v050344 (Z φ) y := by
    rintro φ y ⟨b, hb, rfl⟩
    exact ⟨w328026 S hb (w336062 φ) v, w119199 S hb (w336062 φ) v⟩
  have hind : Indep (fun o φ => Z φ o) fun _ => () := v724198.w873154 (Loc.v361912 w222497.1)
  have w830639 : v050344 (fun _ : w131897 => ()) (0 : (w.core P).W'.M.F) := fun g _ => w834850 g
  obtain ⟨-, hd, -, -⟩ := w890687 (W := (w.core P).W') w222497 hind hK hN
    (x := fun φ => w497057 S n (a φ) (Z φ) v) (x' := fun _ => 0)
    (fun φ => ⟨a φ, ha φ, rfl⟩) (fun φ => (hK φ).zero) w830639 w830639
  have w055743 : (w381257 Finset.univ fun _ : Φ => (0 : (w.core P).W'.M.F)) = 0 := by
    unfold w381257
    generalize (Finset.univ : Finset Φ).toList = l
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, List.foldr_cons, ih, w360789]
  simp only [w360789, w055743, dist_self] at hd
  have hT : v173046.w720366 (w := w) P n a E v = w381257 Finset.univ fun φ => w497057 S n (a φ) (Z φ) v := by
    unfold v173046.w720366
    simp only [h7, ↓reduceDIte]
    rfl
  rw [← w206583, ((w.core P).w870966 _ _).1, w206583, hT]
  change dist _ 0 ^ 2 = _
  rw [hd]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  refine Finset.sum_congr rfl fun φ _ => ?_
  change w225675 _ ^ 2 = _
  rw [← w206583]
  exact w157749 S (ha φ) (ha φ) (w336062 φ) v

end w920300.v468098.w990366.w512535
