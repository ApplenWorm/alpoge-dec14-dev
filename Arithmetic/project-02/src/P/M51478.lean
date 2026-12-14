import P.M35364
import P.M82969

noncomputable section
namespace w439130.w285463
open Module NumberField

theorem w181075 {N : ℕ} (c : Fin N → ℝ) : ∃ b, ∀ i, c i ≤ b :=
  (Set.finite_range c).bddAbove.imp fun _ h i => h ⟨i, rfl⟩

theorem w984395 (all : v875870) (cmp : v497744) (split : w665982) : w738975 := by
  classical
  intro γ n hn hyp
  obtain ⟨N, Φ, hΦ⟩ := all γ (n - 1) (by omega)
  choose! i w hw using hΦ
  have deg : ∀ (Ψ : w903946) (F : Type) [Field F] [NumberField F] (P : Pair F) v,
      Ψ.w749004 Ψ.s Ψ.r Ψ.k (n - 1) P v → P.v838020 = n - 1 := by
    rintro Ψ F _ _ P v ⟨E, _, _, _, σ, -⟩
    exact ((split F P E).1 _ σ).symm
  have main : w467316 γ n (fun F _ _ P => w F P) := fun Ψ => by
    choose c hc using fun j => cmp (Φ j) Ψ γ (n - 1) (by omega)
    choose c' hc' using fun j => cmp Ψ (Φ j) γ (n - 1) (by omega)
    obtain ⟨b, hb⟩ := w181075 c
    obtain ⟨b', hb'⟩ := w181075 c'
    refine ⟨max b b', fun F _ _ P v gen w573381 => ?_⟩
    have e := deg Ψ F P v w573381
    have h₁ := hc _ F P _ v gen (hw F P gen e) w573381
    have h₂ := hc' _ F P v _ gen w573381 (hw F P gen e)
    exact abs_le.2 ⟨by linarith [hb' (i F P gen e), le_max_right b b'],
      by linarith [hb (i F P gen e), le_max_left b b']⟩
  refine ⟨_, main, fun h' => ⟨fun H => ?_, fun ⟨c, hc⟩ Ψ => ?_⟩⟩
  · choose c hc using fun j => H (Φ j)
    obtain ⟨b, hb⟩ := w181075 c
    exact ⟨b, fun F _ _ P gen e => (hc _ F P _ gen (hw F P gen e)).trans (hb _)⟩
  · obtain ⟨c', hc'⟩ := main Ψ
    exact ⟨c + c', fun F _ _ P v gen w573381 => (abs_sub_le _ _ _).trans
      (add_le_add (hc F P gen (deg Ψ F P v w573381)) (hc' F P v gen w573381))⟩

theorem w860556 {G : ℕ → ℕ} (all : v875870) (w551448 : w871506) (w739387 : w245319 G) :
    w304701 G := by
  intro γ n hn hyp h H
  obtain ⟨N, Φ, hΦ⟩ := all γ (n - 1) (by omega)
  choose c hc using fun j => H (Φ j)
  choose c' hc' using fun j => w551448 γ (n - 1) (by omega) (Φ j).tow945100 _ _ _ _ _ (Φ j).w649625 (Φ j).pos
    (Φ j).presentation
  obtain ⟨b, hb⟩ := w181075 c
  obtain ⟨b', hb'⟩ := w181075 c'
  refine ⟨b + b', fun s F _ _ deg le P gen e => ?_⟩
  obtain ⟨j, w, hw⟩ := hΦ F P gen e
  have h₁ := (abs_le.1 (hc j F P w gen hw)).2
  have h₂ := hc' j F P w gen hw _ (w739387 s F P deg (by omega))
  linarith [hb j, hb' j]

theorem Pair.w160169 {F : Type} [Field F] [NumberField F] (P : Pair F) : 0 ≤ P.v579723 := by
  refine div_nonneg (add_nonneg (finsum_nonneg fun l => finsum_nonneg fun _ => Real.log_natCast_nonneg _) ?_)
    (Nat.cast_nonneg _)
  rw [Real.log_abs]
  exact Real.log_intCast_nonneg _

theorem w775429 {G : ℕ → ℕ} (H : w304701 G) : w083630 := by
  intro γ n r hn _ hyp ε hε h hh
  obtain ⟨c, hc⟩ := H γ n hn hyp h hh
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨G (t + r + γ + n) + c, fun F _ _ deg P gen e => ?_⟩
  have h₁ := hc (t + r + γ + n) F (by omega) (by omega) P gen e
  have h₂ : 1 / (((t + r + γ + n : ℕ) : ℝ) + 1) ≤ 1 / ((t : ℝ) + 1) := by
    gcongr
    omega
  nlinarith [P.w160169]

theorem w818305 (cmp : v497744) (split : w665982) : w513719 := by
  rintro γ n hn hyp h ⟨Φ, ν, ν', s, r, k, c, w649625, -, pos, w063158, all⟩ Ψ
  obtain ⟨c₁, h₁⟩ := cmp ⟨Φ, ν, ν', s, r, k, w649625, pos, w063158⟩ Ψ γ (n - 1) (by omega)
  obtain ⟨c₂, h₂⟩ := cmp Ψ ⟨Φ, ν, ν', s, r, k, w649625, pos, w063158⟩ γ (n - 1) (by omega)
  refine ⟨c + max c₁ c₂, fun F _ _ P v gen w573381 => ?_⟩
  have e : P.v838020 = n - 1 := by
    obtain ⟨E, _, _, _, σ, -⟩ := w573381
    exact ((split F P E).1 _ σ).symm
  obtain ⟨w, hw, w305471⟩ := all F P gen e
  have := abs_le.1 w305471
  exact abs_le.2 ⟨by linarith [h₂ F P v w gen w573381 hw, le_max_right c₁ c₂],
    by linarith [h₁ F P w v gen hw w573381, le_max_left c₁ c₂]⟩

end w439130.w285463
