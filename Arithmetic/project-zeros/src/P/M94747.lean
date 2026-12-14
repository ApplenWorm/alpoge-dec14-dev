module
public import P.M09698
import P.M71475
import P.M88041
import P.M85816
import P.M16491
import P.M65648
import P.M15384
import P.M16323
import P.M73646
import P.M77057
import P.M07653

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w604823

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w775305 (hH : w416668) : ∃ C c : ℕ, ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ 𝓔 : Finset (w536022 κ m → ℤ), Function.Injective (w877402 𝓔 N) →
    ∀ w223642 : ℝ, (∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) → Real.log w223642 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, w223642 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : w536022 κ m, w.w514595 sc (Q α.2) (w437361 g i₀ kl w202795 α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 →
    ∀ (X₀ : w131897 → w799124 𝓔 N) (D : w131897 → (w536022 κ m → ZMod N₁)), w369767 (fun o => (X₀ o, D o)) →
    ∀ u : w.A.M.F, u.v463997 = 0 → v050344 X₀ u →
      w530770 ((w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322).Y fun o => w137588 (X₀ o) (D o)) u ≤
        w648824.v670591 sc 4 * w225675 u := by
  obtain ⟨w779472, cs, hS2⟩ := w795819.w707212 hH
  obtain ⟨w201609, cf, w392273⟩ := w712560.w448494 hH
  obtain ⟨w145145, cm, hM⟩ := w426691.w810685 hH
  obtain ⟨w632472, w040329, hX⟩ := w268935.w305557 hH
  obtain ⟨ce, hE⟩ := w268293.w536605
  refine ⟨w779472 + w201609 + w145145 + w632472, cs + cf + cm + w040329 + ce + 11, ?_⟩
  intro w sc g w556666 ε Θ r κ m N w595136 ϖ i₀ kl w202795 hS 𝓔 hinj w223642 w526254 w594416 Q w307765 w146387 w376242 J N₁ w832989 hN₁ hN₁' X₀ D
    hXD u hu0 hu
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨B', w015004⟩ := w966104.w215328 (Q := Q) X₀ D hXD
  obtain ⟨hUX, w609733, w970660, w278404, w854179, hi₁, hi₂, hf₁, hf₂⟩ := w620648.v993887 X₀ D B' w015004
  have hQ' : ∀ c' : ℕ, c' ≤ cs + cf + cm + w040329 + ce + 11 → ∀ i, w223642 * sc.T ^ c' ≤ Q i :=
    fun c' hc' i => w371727 sc (Nat.cast_nonneg _) hc' (w146387 i)
  have w414016 : ((w201609 : ℝ) / ε) ^ r * sc.T ^ cf ≤ N₁ := by
    have h1 := w106515 (C := w779472 + w201609 + w145145 + w632472) (C' := w201609) (c := cs + cf + cm + w040329 + ce + 11)
      (c' := cf + 11) (r := r) sc hS.ε_pos (by omega) (by omega)
    have h2 := hS.w265841
    set A : ℝ := ((w201609 : ℝ) / ε) ^ r * sc.T ^ cf with hA
    have w671926 : 0 ≤ A := by
      have := hS.ε_pos
      positivity
    have e : ((w201609 : ℝ) / ε) ^ r * sc.T ^ (cf + 11) = A * sc.T ^ 10 * sc.T := by
      rw [hA]; ring
    rw [e] at h1
    have h3 : A * sc.T ^ 10 * sc.T ≤ 2 * N₁ * sc.T ^ 10 := by linarith
    have hp : 0 < sc.T ^ 10 := by positivity
    have h4 : (A * sc.T) * sc.T ^ 10 ≤ (2 * N₁) * sc.T ^ 10 := by linarith
    have h5 : A * sc.T ≤ 2 * N₁ := le_of_mul_le_mul_right h4 hp
    have w384054 : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
    nlinarith
  have hst := hS2 w sc g (w556666.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795 (hS.mono (by omega) (by omega)) 𝓔 hinj w223642
    w526254 w594416 Q (hQ' cs (by omega)) w376242 J B' (fun o => w137588 (X₀ o) (D o)) hUX
  have w245098 := hM w sc g (w556666.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795 (hS.mono (by omega) (by omega)) 𝓔 hinj w223642
    w526254 w594416 Q (hQ' cm (by omega)) w376242 J N₁ hN₁ hN₁' X₀ D B' w015004
  have w346592 := (w392273 w sc g (w556666.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795 (hS.mono (by omega) (by omega)) 𝓔 hinj
    w223642 w526254 w594416 Q (hQ' cf (by omega)) w376242 J N₁ hN₁ w414016 X₀ D B' w015004).1
  obtain ⟨hx0, w254376, hxF, w029106, w369937⟩ := hX w sc g (w556666.mono (by omega)) ε Θ r κ m N ϖ i₀ kl w202795
    (hS.mono (by omega) (by omega)) 𝓔 hinj w223642 w526254 w594416 Q (hQ' w040329 (by omega)) w376242 J N₁ hN₁ hN₁' X₀ D B' w015004
  obtain ⟨w921091, w252779⟩ := hE (w779472 + w201609 + w145145 + w632472) sc g ε Θ r κ m N ϖ i₀ kl w202795 (hS.mono le_rfl (by omega)) 𝓔 hinj w223642
    w526254 w594416 Q w376242
  have hd : dist (((w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322).Y fun o => w137588 (X₀ o) (D o)) ⊞₂ w851296 w.A.tow058570 B') (((w889322.v361912 fun α => (J α).tow223076.tow889322).Y
            (fun o => w961946 (Q := fun α : w536022 κ m => Q α.2) (q := fun _ => N₁) (w345773 1 (B' o) (X₀ o)) (D o))) ⊞₂ w851296 w.A.tow058570 B') ≤ 2 * w648824.v670591 sc 2 := by
    have ht := dist_triangle (((w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322).Y fun o => w137588 (X₀ o) (D o)) ⊞₂ w851296 w.A.tow058570 B')
      ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y (fun o => w345773 1 (B' o) (w137588 (X₀ o) (D o))) ⊞₂ w851296 w.A.tow058570 B')
      (((w889322.v361912 fun α => (J α).tow223076.tow889322).Y
            (fun o => w961946 (Q := fun α : w536022 κ m => Q α.2) (q := fun _ => N₁) (w345773 1 (B' o) (X₀ o)) (D o))) ⊞₂ w851296 w.A.tow058570 B')
    have h1 : dist (((w518276 (N := N) 𝓔 fun α => (J α).tow223076.tow889322).Y fun o => w137588 (X₀ o) (D o)) ⊞₂ w851296 w.A.tow058570 B')
      ((w889322.v361912 fun α => (J α).tow223076.tow889322).Y (fun o => w345773 1 (B' o) (w137588 (X₀ o) (D o))) ⊞₂ w851296 w.A.tow058570 B') ≤ w648824.v670591 sc 2 := hst
    linarith
  have hΛ : (1 : ℝ) ≤ sc.T ^ (1 / 18 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have key := v476208.w192588.w503223 w.A w609733 w970660 w278404 w854179 hi₁ hi₂ hf₁ hf₂ (w921091 X₀ w609733) (w252779 B' w278404)
    (w252779 _ w854179) hx0 w254376 hxF w029106 w369937 (by linarith [w354834 sc 2]) (w354834 sc 1) hΛ hd w346592 u hu0 hu
  exact key.trans (mul_le_mul_of_nonneg_right (w099045.v952775 sc w556666.w350050) (w603083 u))

end w920300.Filter.w604823
