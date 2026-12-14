module
public import P.M24467
public import P.M67785
public import P.M14048
public import P.M59365
public import P.M63204
public import P.M63372
public import P.M89178
public import P.M59787

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

set_option maxHeartbeats 800000 in
theorem w422470 : ∃ C : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {g : w566519} {κ m k N w990750 N₁ : ℕ} [NeZero N]
    [NeZero w990750] [NeZero N₁] {𝓔 : Finset (w536022 κ m → ℤ)} {w563352 : Finset (w536022 κ k → ℤ)} {ϖ : ℝ≥0} {R R₀ i₀ kl w202795 : ℕ}
    {δ δ' o e S τ : ℝ}, w648824.w841544 sc → k < m → 0 < ϖ → 100 / (ϖ : ℝ) ≤ o → S ≤ sc.T ^ (1 / 1000 : ℝ) →
    Function.Injective (w877402 𝓔 N) → Function.Injective (w877402 w563352 w990750) → w563352.Nonempty →
    (∀ v, v477383.w790130 (w889322.smul (w364621 v) (v211162 (w := w) m v (w877402 𝓔 N))) (R / ϖ) o) →
    (∀ v, v477383.w790130 (w889322.smul (w364621 v) (v477383.w062687 (w945523 m k v) id (v211162 (w := w) k v (w877402 w563352 w990750)))) (R / ϖ) o) →
    (∀ v, v477383.w790130 (w889322.smul (w364621 v) (v211162 (w := w) k v (w877402 w563352 w990750))) (R / ϖ) o) → 0 ≤ δ' → 0 ≤ δ → 0 ≤ e →
    (∀ v, Le (w897904 𝓔 N w563352 w990750) (v211162 (w := w) m v (w877402 𝓔 N))
      (v477383.w062687 (w945523 m k v) id (v211162 (w := w) k v (w877402 w563352 w990750))) δ') →
    v477383.v974137 (w204465 (w := w) 𝓔 N ϖ R) S (100 * m) e → 0 ≤ τ → τ ≤ 1 → ((κ * (k + 1) * N₁ : ℕ) : ℝ) ≤ τ * w990750 →
    v477383.w790130 (w889322.w780036 (w := w) (Γ := w799124 w563352 w990750) 1) (R₀ / ϖ) o →
    v477383.w623087 (w954675 (w := w) w563352 w990750 ϖ R) (v477383.w062687 (5 * k : ℝ≥0) id (w204465 w563352 w990750 ϖ R)) o →
    ∀ ζ : ∀ α : w536022 κ k, w551197 w sc N₁ (w437361 g i₀ kl w202795 α), (∀ α, w648824.w464626 (ζ α)) →
    Le (w137588 (𝓔 := w563352) (N₁ := N₁)) (w204465 (w := w) w563352 w990750 ϖ R)
      (w889322.smul (5 * k : ℝ≥0) (w889322.v361912 fun α => (ζ α).tow889322)) δ →
    Le (w275601 (k := k) 𝓔 N (N₁ := N₁)) (w204465 (w := w) 𝓔 N ϖ R)
      (v477383.add (w889322.w780036 ((m - k : ℕ) : ℝ≥0)) (w889322.smul ((4 * m + k : ℕ) : ℝ≥0) (w889322.v361912 fun α => (ζ α).tow889322)))
      (C * (δ + δ' + e + (m + 1) * o) + 100 * m * w001460 τ S) := by
  refine ⟨1000, ?_⟩
  intro w sc g κ m k N w990750 N₁ _ _ _ 𝓔 w563352 ϖ R R₀ i₀ kl w202795 δ δ' o e S τ hT w815056 hϖ w365454 hS hinj w411925 w713276 w624829 w103586
    w227189 w472162 hδ he hle hM w551961 hτ1 hτ hF w993545 ζ hζ hsup
  have w010919 : (0 : ℝ) < ϖ := by exact_mod_cast hϖ
  have ho : 0 < o := lt_of_lt_of_le (by positivity) w365454
  have w167635 : v477383.w318935 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have hL : ∀ i : Fin 3, Le (w897904 𝓔 N w563352 w990750)
      (w889322.smul (w364621 (w071925 i)) (v211162 (w := w) m (w071925 i) (w877402 𝓔 N)))
      (w889322.smul (w364621 (w071925 i)) (v477383.w062687 (w945523 m k (w071925 i)) id
        (v211162 (w := w) k (w071925 i) (w877402 w563352 w990750)))) (4 * δ') := by
    intro i
    refine v477383.w879698 (v477383.w196144 (hle _) _) ?_
    have hc : ((w364621 (w071925 i) : ℝ≥0) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [w364621, w071925] <;> norm_num
    exact mul_le_mul_of_nonneg_right hc w472162
  have h1 : Le (w897904 𝓔 N w563352 w990750) (w954675 (w := w) 𝓔 N ϖ R)
      (w966174 ϖ R fun v => v477383.w062687 (w945523 m k v) id (v211162 (w := w) k v (w877402 w563352 w990750)))
      ((3 : ℝ≥0) * (4 * δ' + 20 * o + 100 / ϖ)) :=
    v477383.w196144 (v477383.w322387 w999859 w167635 (by norm_num) hϖ hL (fun i => w624829 _) (fun i => w103586 _)) 3
  set ρ : Fin 3 → ℕ := ![0, 3 * (m - k), 3 * (m - k)] with hρ
  set z : Fin 3 → w889322 w (w799124 w563352 w990750) := fun i =>
    w889322.smul (w364621 (w071925 i)) (v211162 (w := w) k (w071925 i) (w877402 w563352 w990750)) with hz
  have w153730 : ∀ i, w889322.smul (w364621 (w071925 i)) (v477383.w062687 (w945523 m k (w071925 i)) id
      (v211162 (w := w) k (w071925 i) (w877402 w563352 w990750))) = v477383.w062687 (ρ i : ℝ≥0) id (z i) := by
    intro i
    rw [w467935.w931413]
    congr 1
    fin_cases i <;> simp [hρ, w364621, w945523, w071925]
  have hN1 := w920300.v173046.w614230 w999859 w167635 (by norm_num) hϖ ρ z (fun i => w227189 _)
    (fun i => by rw [← w153730 i]; exact w103586 _) hF
  have hsum : (∑ v, ρ v) = 6 * (m - k) := by
    simp [hρ, Fin.sum_univ_three]
    ring
  set s : ℝ := ∑ v, (ρ v : ℝ) with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  have w940935 : s ≤ 6 * m := by
    have : s = ((∑ v, ρ v : ℕ) : ℝ) := by rw [hs]; push_cast; rfl
    rw [this, hsum]
    exact_mod_cast Nat.mul_le_mul_left 6 (Nat.sub_le m k)
  have w539097 : (w966174 ϖ R fun v => v477383.w062687 (w945523 m k v) id (v211162 (w := w) k v (w877402 w563352 w990750))) =
      w889322.smul 3 (v477383.w482450 w999859 (1, 0) ϖ R fun i => v477383.w062687 (ρ i : ℝ≥0) id (z i)) := by
    show w889322.smul 3 (v477383.w482450 w999859 (1, 0) ϖ R fun i => w889322.smul (w364621 (w071925 i))
      (v477383.w062687 (w945523 m k (w071925 i)) id (v211162 (w := w) k (w071925 i) (w877402 w563352 w990750)))) = _
    simp only [w153730]
  have w119781 : w954675 (w := w) w563352 w990750 ϖ R = w889322.smul 3 (v477383.w482450 w999859 (1, 0) ϖ R z) := rfl
  have w639332 : (3 : ℝ≥0) * (((∑ v, ρ v : ℕ) : ℝ≥0) / ((3 : ℕ) : ℝ≥0)) = ((6 * (m - k) : ℕ) : ℝ≥0) := by
    rw [hsum]
    apply NNReal.eq
    push_cast
    ring
  have h2 : v477383.w623087 (w966174 ϖ R fun v => v477383.w062687 (w945523 m k v) id (v211162 (w := w) k v (w877402 w563352 w990750)))
      (v477383.w062687 ((6 * (m - k) : ℕ) : ℝ≥0) id (w954675 (w := w) w563352 w990750 ϖ R))
      ((3 : ℝ≥0) * (10 * (1 + s) * o + 100 * (1 + s) / ϖ)) := by
    have := v477383.w623087.smul 3 hN1
    rw [w467935.w931413, w639332, ← w539097, ← w119781] at this
    exact this
  have hd : ∃ d, m = k + d := ⟨m - k, by omega⟩
  obtain ⟨d, w424745⟩ := hd
  have w062960 : m - k = d := by omega
  have h3 : v477383.w623087 (v477383.w062687 ((6 * (m - k) : ℕ) : ℝ≥0) id (w954675 (w := w) w563352 w990750 ϖ R))
      (v477383.w062687 ((5 * m : ℝ≥0) + ((m - k : ℕ) : ℝ≥0)) id (w204465 (w := w) w563352 w990750 ϖ R)) o := by
    have := v477383.w623087.w062687 ((6 * (m - k) : ℕ) : ℝ≥0) id w993545
    rw [w467935.w633227] at this
    have hc : (5 * k : ℝ≥0) + ((6 * (m - k) : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) + ((m - k : ℕ) : ℝ≥0) := by
      rw [w062960, w424745]
      push_cast
      ring
    rw [hc] at this
    exact this
  have w406685 : (0 : ℝ≥0) < 5 * m := by
    have : (0 : ℝ≥0) < m := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le k) w815056
    positivity
  have w469651 := w467935.w134492 (5 * m : ℝ≥0) ((5 * m : ℝ≥0) + ((m - k : ℕ) : ℝ≥0)) w406685 le_self_add
    (w204465 (w := w) w563352 w990750 ϖ R)
  rw [add_tsub_cancel_left] at w469651
  have w752278 := w467935.w503970
    (v477383.w623087.w145985 (5 * m : ℝ≥0) (w467935.w503970 h2 h3)) w469651
  have h4 : Le (w897904 𝓔 N w563352 w990750) (w204465 (w := w) 𝓔 N ϖ R)
      (v477383.w062687 ((m - k : ℕ) : ℝ≥0) id (w204465 (w := w) w563352 w990750 ϖ R))
      ((3 : ℝ≥0) * (4 * δ' + 20 * o + 100 / ϖ) +
        2 * ((3 : ℝ≥0) * (10 * (1 + s) * o + 100 * (1 + s) / ϖ) + o + 0)) :=
    v477383.w958393 (v477383.w920738 h1 (5 * m : ℝ≥0)) w752278
  have hp : Le (w137588 (𝓔 := w563352) (N₁ := N₁)) (w889322.w780036 ((m - k : ℕ) : ℝ≥0) : w889322 w (w799124 w563352 w990750))
      (w889322.w780036 ((m - k : ℕ) : ℝ≥0) : w889322 w (w536022 κ k → ZMod N₁)) 0 := by
    have := v477383.w461069 hsup.1 ((m - k : ℕ) : ℝ≥0) (id : w799124 w563352 w990750 → w799124 w563352 w990750)
      (id : (w536022 κ k → ZMod N₁) → (w536022 κ k → ZMod N₁)) (fun d a => w137588 a d) (fun d => (hsup.1 d).1)
      (fun a d => rfl) (w := w)
    rw [← w467935.w389968, ← w467935.w389968] at this
    exact this
  have h5 : Le (w137588 (𝓔 := w563352) (N₁ := N₁)) (v477383.w062687 ((m - k : ℕ) : ℝ≥0) id (w204465 (w := w) w563352 w990750 ϖ R))
      (v477383.add (w889322.w780036 ((m - k : ℕ) : ℝ≥0))
        (w889322.smul ((4 * m + k : ℕ) : ℝ≥0) (w889322.v361912 fun α => (ζ α).tow889322))) (0 + δ) := by
    have := v477383.v455543 (v477383.v637389 hp hsup)
      (w889322.smul ((4 * (m - k) : ℕ) : ℝ≥0) (w889322.v361912 fun α => (ζ α).tow889322))
    rw [w467935.w146564,
      ← w467935.w037723 ((m - k : ℕ) : ℝ≥0) (w204465 (w := w) w563352 w990750 ϖ R)] at this
    have hc : (5 * k : ℝ≥0) + ((4 * (m - k) : ℕ) : ℝ≥0) = ((4 * m + k : ℕ) : ℝ≥0) := by
      rw [w062960, w424745]
      push_cast
      ring
    rw [hc] at this
    exact this
  have w294764 : ∀ D : w536022 κ k → ZMod N₁, Function.Bijective fun a : w799124 𝓔 N => w275601 (k := k) 𝓔 N a D := by
    intro D
    refine ⟨fun a b h => ?_, fun y => ⟨(y.1, fun α => y.2 α -
      (w269484 k (fun β => ((D β).val : ℤ)) α : ZMod N)), ?_⟩⟩
    · have w860464 := congrArg Prod.fst h
      have h2' := congrArg Prod.snd h
      simp only [w275601] at w860464 h2'
      exact Prod.ext w860464 (funext fun α => add_right_cancel (congrFun h2' α))
    · simp [w275601]
  haveI : Nonempty (w799124 w563352 w990750) := ⟨(⟨w713276.choose, w713276.choose_spec⟩, 0)⟩
  have hw := w056180.w250805 (N := N) (N₁ := N₁) 𝓔 w563352 hτ
  have hchain := v477383.w544287 h4 h5 w294764 w551961 hτ1 (by convert hw) hM
  refine v477383.w879698 hchain ?_
  have w180622 : 100 * (1 + s) / (ϖ : ℝ) = (1 + s) * (100 / ϖ) := by ring
  have w747348 : (1 + s) * (100 / (ϖ : ℝ)) ≤ (1 + s) * o := mul_le_mul_of_nonneg_left w365454 (by linarith)
  have w583709 : s * o ≤ 6 * m * o := mul_le_mul_of_nonneg_right w940935 ho.le
  rw [w180622]
  simp only [NNReal.coe_ofNat, Nat.cast_ofNat]
  nlinarith [w747348, w583709, w365454, ho, hs0, hδ, w472162, he]

end w920300.v193216
