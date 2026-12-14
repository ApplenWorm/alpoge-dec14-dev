import P.M70878
import P.M52981
import P.M52513
import P.M65702
import P.M38757
import P.M13961
import P.M73392
import P.M74546
import P.M72994
import P.M31573
import P.M60053
import P.M96158
import P.M56307
import P.M35059
import P.M31552
import P.M90600

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w949381.v686540
open w357961 MvPolynomial w439130.E w439130.E.w735106

theorem w939518 [v074912] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k Q : ℕ}
    (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k)
    (hL : w885911 ι κ φ n s k)
    (hF : ∀ x : v167553 ι φ s k, (w834666 ι κ φ n s k x).v855993 → (∀ l, (w834666 ι κ φ n s k x).τ l ≤ 1) →
      w555833 (w834666 ι κ φ n s k x) Q Q) :
    w157367 ι κ φ n s k ((Q + 1) * v074912.sz k) ((Q + 1) * v074912.sz k) := by
  intro J pl w g τ γ M w513829 hτ w618899 hM w354958
  have hs := hL.le
  have w578897 : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := w923383 ι κ φ n s k hι hκ hφ hn hnk hL
  have w786317 : 1 ≤ v074912.sz k := le_trans w578897 hk.le
  have w281186 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) w786317) w513829
  obtain ⟨x, hA, hG, -⟩ := w301847 ι φ s k hι hφ w578897 hs g τ γ (fun j f => v023688 (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((w618899 j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) w281186.le, by
      rw [div_le_iff₀ w281186]; linarith [((w618899 j hj).1 f).2.2.2]⟩, (w618899 j hj).2.2.1, (w618899 j hj).2.2.2⟩)
  have hM' : v023688 M ≤ ((w834666 ι κ φ n s k x).k : ℝ) * J :=
    w354958.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) w281186.le)
  have w632629 : (Q : ℝ) ≤ J := by
    refine le_trans ?_ w513829
    exact_mod_cast (show Q ≤ (Q + 1) * v074912.sz k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ w786317))
  obtain ⟨q, hq, w780477, w423175, w264725⟩ := hF x (hwf x) (w053833 ι κ φ n s k x w578897) J w632629 M hM hM'
  refine ⟨q, hq, w780477, w423175, ?_⟩
  intro y e ρ w446436 hρ w294486
  obtain ⟨p, hp, N, w062196, hkp, w844260, w360284, w927163⟩ := w264725 _ _
    (w883166 w136027 ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y e ρ x w513829 hτ
      (fun j hj => ⟨(w618899 j hj).1, (w618899 j hj).2.1⟩) w780477 w446436 (fun i => (hρ i).1) w294486 hA)
  refine ⟨p, hp, w062196, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => w062196 (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, w157548⟩ := w399896 ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) w294486 hz
  exact w064530 v452230 w250032 w055321 v799816 (w936489 w055321 w972435 w039961 w479726 w798603 w538717) w564439 ι κ φ n s k hι hκ hφ hn hnk hL z ρ (fun j f => X (pl j f)) g τ γ x p N
    (w491099 (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => v023688 (w565859 (s := s) (k := k) n y w ρ pl v l) / J)
    (fun i f => v023688 (w i f) / J)
    (fun c => ⟨(hρ c).1.1, w157548 c⟩) (fun j _ f => by rw [totalDegree_X]; exact w578897) hkp w844260 w360284
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (w927163 _ hrep) hA

end w439130.w949381.v686540
