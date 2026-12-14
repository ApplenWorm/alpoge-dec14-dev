module
public import P.M00706
import P.M76041

@[expose] public section
noncomputable section
namespace w357961.w560388
open Filter w080701 w080701.w703576
variable {p m : ℕ}

private theorem w680537 {d : ℕ} {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) (l₀ : Fin d) :
    ∀ l, Function.update j l₀ (j l₀ - 1) l ≤ m + 1 := fun l => by
  have := hj l; have := hj l₀; rw [Function.update_apply]; split_ifs <;> omega

private theorem w707779 (d : ℕ) :
    low p m d = v930599 (1 : w234091 p m) fun _ : Fin d => m + 1 := by
  simp only [v930599, v642264, tsub_self, pow_zero, one_smul, ← Submodule.span_iUnion, low,
    Finsupp.supported_eq_span_single]
  congr 1; ext; simp [v099498, Fin.exists_iff, eq_comm]

variable [Fact p.Prime] {N N₀ : w943200 p m}

private theorem w684164 (hN : N.FG) (le : N₀ ≤ N) :
    Relation.ReflTransGen (· ⋖ ·) N₀ N := by
  have : Finite N := w738029.1 hN
  refine w901268.w566990 (Set.Finite.of_finite_image (f := fun K : w943200 p m =>
    {x : N | (x : w617383 p m) ∈ K}) (Set.toFinite _) fun K hK K' hK' e => SetLike.ext fun x =>
      ⟨fun hx => (Set.ext_iff.1 e ⟨x, hK.2 hx⟩).1 hx,
        fun hx => (Set.ext_iff.1 e ⟨x, hK'.2 hx⟩).2 hx⟩) le

theorem w859952 {d : ℕ} (h : N ≤ low p m d) : ∃ (g : w234091 p m) (j : Fin d → ℕ),
    w666990.w231743 g d ∧ w666990.w231743 g⁻¹ d ∧ (∀ l, j l ≤ m + 1) ∧ N = v930599 g j := by
  refine (w684164 (w458535 d) h).head_induction_on ⟨1, fun _ => m + 1, w008213 d,
    w435398 (w008213 d), fun _ => le_rfl, w707779 d⟩ ?_
  rintro K _ w511153 - ⟨g, j, hg, -, hj, rfl⟩
  obtain ⟨k, l₀, hk, -, -, rfl⟩ := w901268.w005695 hj w511153
  exact ⟨g * k, _, w051850 hg hk, w435398 (w051850 hg hk), w680537 hj l₀, rfl⟩

theorem w480725.w528022 (h : w480725 N) : ∃ g, v265048 g N := by
  rcases h with fg | cof
  · obtain ⟨d, le⟩ := w049001.1 fg
    obtain ⟨g, j, -, -, hj, rfl⟩ := w859952 le
    exact ⟨g, d, j, hj, .inl rfl⟩
  · obtain ⟨d, hd⟩ := eventually_atTop.1 cof
    obtain ⟨g, j, hg, -, hj, e⟩ := w859952 (inf_le_right : N ⊓ low p m d ≤ _)
    refine ⟨g, d, j, hj, .inr ?_⟩
    rw [← e, show w278090 g d = w278090 1 d by
      simp only [w278090]; congr 1; exact Set.image_congr fun l (hl : d ≤ l) => hg.1 l hl]
    exact w024065 hd

theorem w617117 (hN : N.FG) (le : N₀ ≤ N) {P : w943200 p m → Prop} (h₀ : P N₀)
    (step : ∀ (g : w234091 p m) (d : ℕ) (j : Fin d → ℕ) (l : Fin d), (∀ l, j l ≤ m + 1) →
      j l ≤ m → N₀ ≤ v930599 g j → P (v930599 g j) →
      P (v930599 g (Function.update j l (j l + 1)))) : P N := by
  obtain ⟨d, hd⟩ := w049001.1 hN
  refine ((w684164 hN le).rec (motive := fun K _ => K ≤ N → N₀ ≤ K ∧ P K)
    (fun _ => ⟨le_rfl, h₀⟩) (fun _ w511153 ih hK' => ?_) le_rfl).2
  obtain ⟨w797214, hP⟩ := ih (w511153.le.trans hK')
  obtain ⟨g, j, -, -, hj, rfl⟩ := w859952 (hK'.trans hd)
  obtain ⟨k, l₀, -, pos, e, rfl⟩ := w901268.w005695 hj w511153
  have := step (g * k) d _ l₀ (w680537 hj l₀) (by have := hj l₀; simp; omega) w797214 hP
  exact ⟨w797214.trans w511153.le, e ▸ by simpa [Nat.sub_add_cancel pos] using this⟩

end w357961.w560388
