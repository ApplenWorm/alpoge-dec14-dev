import P.M12978
import P.M84160

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v033979
open w357961 w357961.w075803 w357961.w560388 w357961.w560388.w779380 w731238 w731238.w893160

open E.w497490 in
theorem w630916 : w847755 :=
  have w721853 : w805905 := w786023 w860076
  have count : w069973 := w178845 w721853
  have total : w821714 := w936789 (w309361 w860076)
  have w626286 : w978796 := w445424 total (w681762 (w718229 w860076))
  let ⟨h₁, h₂, h₃, h₄, h₅, h₆, _⟩ := w247946
  w945706 h₃ (w920498 (w466211 h₁ h₂ h₃ h₄ w422206 w070720 w897160 w220298)
    w439707 w668568 w955024
    (h₆ w544663 (h₅ w626286 w721853 count) (w949944 w626286 w721853 count) (w324108 w626286 total count) w626286 total))

theorem w700763 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n a k : ℕ) (w713276 : Nonempty ι)
    (w578199 : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι ≤ a) (hn : n ≤ a) (hk : 1 ≤ k) :
    ∃ s : w816080, s.A ≤ E.w497490.w472919 (a ^ 2) a k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ E.w497490.w472919 (a ^ 2) a k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (ζ : w745122 W n) (ξ : w672285 W n) (σ : ℝ) (l : ℝ≥0)
      {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ n)) (w : G.w536022 dep → A → v608917 p) {V : Type}
      (y : V → ι → v608917 p), w565755 ζ ξ (σ ^ 2) l → w369767 (fun ω α => Z α ω) → w012146 (Matrix.of w) → E.w497490.w472919 (a ^ 2) a k ≤ σ →
      σ ^ 3 ≤ p → 1 ≤ E.w497490.w472919 (a ^ 2) a k * w640548 ξ Z w σ s ∧ ∀ x x' : w689164 (w667447 ι V), x.v783589 (w667447.v364617 k) → x'.v783589 (w667447.v364617 k) →
        w756867 x + w756867 x' ≤ k →
        |w919496.rel (w914613 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
            (w914613 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
          w640548 ξ Z w σ s * w957111 p dep (s.N * σ) y x x'| ≤ 1 / k * w640548 ξ Z w σ s := by
  have hnum : E.w497490.w689155 := E.w497490.w047735 E.w497490.w944859
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := w713276
    exact le_trans (w578199 l).1 (w578199 l).2
  have : Nonempty (w846893.v973332 dep) := by
    obtain ⟨l⟩ := w713276
    exact ⟨⟨(l, 0), (w578199 l).1⟩⟩
  have hb1 : 1 ≤ E.w497490.o097893 dep := Fintype.card_pos
  have w051119 : E.w497490.o097893 dep ≤ a ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : w846893.v973332 dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (w578199 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc E.w497490.o097893 dep ≤ Fintype.card ι * n := h
      _ ≤ a * a := Nat.mul_le_mul hι hn
      _ = a ^ 2 := (sq a).symm
  have w472461 : ∀ β : w846893.v973332 dep, w957165 dep β + 1 ≤ n :=
    fun β => lt_of_lt_of_le β.2 (w578199 β.1.1).2
  obtain ⟨hε0, w316566, w441724, w936743⟩ := E.w497490.w944859.2 (E.w497490.o097893 dep) k hk
  obtain ⟨hA1, hN, hAF, w498977, w001928⟩ := hnum (E.w497490.o097893 dep) n k hb1 hn1 hk
  obtain ⟨hA, w573381, par⟩ := E.w497490.w439829 (w846893.v973332 dep) (w957165 dep) n
    (E.w497490.w791079 (E.w497490.o097893 dep) k) hε0 w441724 hn1 w472461
  have core := w630916 dep n k w713276 w578199 hk (E.w497490.w791079 (E.w497490.o097893 dep) k) hε0 w316566 w441724 w936743
    (E.w497490.w378876 (E.w497490.o097893 dep) n (E.w497490.w791079 (E.w497490.o097893 dep) k))
    (E.w497490.w700949 (E.w497490.o097893 dep) n (E.w497490.w791079 (E.w497490.o097893 dep) k))
    (E.w497490.w224414 (E.w497490.o097893 dep) n (E.w497490.w791079 (E.w497490.o097893 dep) k))
    (E.w497490.w784673 (E.w497490.o097893 dep) n (E.w497490.w791079 (E.w497490.o097893 dep) k)) hA w573381 par
  have hmono : (E.w497490.w472919 (E.w497490.o097893 dep) n k : ℝ) ≤ E.w497490.w472919 (a ^ 2) a k := by
    exact_mod_cast E.w497490.w177330 _ _ _ _ _ _ w051119 hn le_rfl
  refine ⟨⟨E.w497490.w378876 (E.w497490.o097893 dep) n (E.w497490.w791079 (E.w497490.o097893 dep) k), E.w497490.w791079 (E.w497490.o097893 dep) k, hA, hε0⟩,
    hAF.trans hmono, w316566, ?_, ?_, ?_⟩
  · show E.w497490.w791079 (E.w497490.o097893 dep) k / E.w497490.w378876 (E.w497490.o097893 dep) n (E.w497490.w791079 (E.w497490.o097893 dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (E.w497490.w472919 (a ^ 2) a k : ℝ) *
      (E.w497490.w791079 (E.w497490.o097893 dep) k / E.w497490.w378876 (E.w497490.o097893 dep) n (E.w497490.w791079 (E.w497490.o097893 dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ ξ σ l A _ _ Z w V y hC hU hw hσ hp
    obtain ⟨hl, w218117⟩ := core p W ζ ξ σ l Z w y hC hU hw ((w001928.trans hmono).trans hσ) hp
    refine ⟨?_, w218117⟩
    calc (1 : ℝ) ≤ E.w497490.w472919 (E.w497490.o097893 dep) n k *
          (E.w497490.w224414 (E.w497490.o097893 dep) n (E.w497490.w791079 (E.w497490.o097893 dep) k) / 2) := w498977
      _ ≤ E.w497490.w472919 (a ^ 2) a k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)

end w439130.w906888.v033979
