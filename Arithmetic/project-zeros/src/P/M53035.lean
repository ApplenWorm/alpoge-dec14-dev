module

public import P.M87586
public import P.M53721

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w305454
open v747052 v747052.Sub

section Closed
variable {T : v556251} {ρ : Type} [Fintype ρ]

theorem w724029 (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) : U.v345744 v ∈ T.C ρ :=
  T.w944867 _ U h
theorem w909028 : T.o ∈ T.C Unit := by
  simpa only [v556251.w972527] using v556251.w909028 (T := T) (ι := Unit)
theorem w762394 (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) :
    T.w857491 t (U.v345744 v) = (T.w857491 t U).v345744 v :=
  v556251.w956639 t _ h
theorem w048390 {P P' V : T.Sub ρ} (hP : T.v229830 P) (hP' : T.v229830 P') (hV : V ∈ T.C ρ)
    (hVo : V ≤ T.o.pow ρ)
    {φ ϑ : ℝ} (hφ : 0 ≤ φ) (w370961 : 0 ≤ ϑ) : T.rel P' (T.w247121 ϑ (P ⊔ V)) =
      T.rel (T.w857491 φ P') (P ⊔ (T.w857491 φ V ⊔ T.w857491 (φ + ϑ) (T.o.pow ρ))) := by
  have ho := v556251.w909028 (T := T) (ι := ρ)
  have w161318 := (T.C ρ).sup_mem hP.1 hV
  rw [v556251.w247121, ← v556251.w530617 φ hP'.1 ((T.C ρ).sup_mem w161318 (T.w647272 ϑ _ ho)),
    v556251.w268126 φ w161318 (T.w647272 ϑ _ ho), v556251.w268126 φ hP.1 hV, ← v556251.w571527 φ ϑ ho,
    sup_assoc]
  refine T.v518576 ?_
  rw [← hP.2.2 φ hφ, inf_comm P, inf_sup_assoc_of_le P (sup_le ((v556251.w369498 φ hV ho).2 hVo)
    (v556251.w884251 (by linarith) ho)), ← inf_assoc,
    inf_eq_left.2 ((v556251.w369498 φ hP'.1 ho).2 hP'.2.1)]
def low {n : ℕ} (P : T.Sub ρ) (V : Fin n → T.Sub ρ) (ϑ : ℝ) : T.Sub ρ :=
  (P ⊔ Finset.univ.sup fun i : Fin n => T.w857491 (ϑ * ((i : ℕ) + 1)) (V i)) ⊔
    T.w857491 (ϑ * (n + 1)) (T.o.pow ρ)

theorem w540314 {n : ℕ} {P : ℕ → T.Sub ρ} {V : Fin n → T.Sub ρ} (hP : ∀ k, T.v229830 (P k))
    (mono : ∀ i k, i ≤ k → k ≤ n → P i ≤ P k) (hV : ∀ i, V i ∈ T.C ρ)
    (w685455 : ∀ i : Fin n, V i ≤ P (i + 1))
    {ϑ : ℝ} (w370961 : 0 ≤ ϑ) {B : T.Sub ρ} (hB : ∀ k ≤ n, T.w857491 (ϑ * k) (P k) ≤ B) :
    ∑ i : Fin n, T.rel (P (i + 1)) (T.w247121 ϑ (P i ⊔ V i)) ≤ T.rel B (low (P 0) V ϑ) := by
  have ho := v556251.w909028 (T := T) (ι := ρ)
  obtain ⟨F, hF⟩ : ∃ F : ℕ → T.Sub ρ, F = fun k =>
      low (P 0) V ϑ ⊔ (Finset.range k).sup fun j => T.w857491 (ϑ * ((j : ℝ) + 1)) (P (j + 1)) := ⟨_, rfl⟩
  have hFs : ∀ k, F (k + 1) = F k ⊔ T.w857491 (ϑ * ((k : ℝ) + 1)) (P (k + 1)) := fun k => by
    simp only [hF, Finset.range_add_one, Finset.sup_insert]
    ac_rfl
  have hmono : Monotone F := monotone_nat_of_le_succ fun k => by rw [hFs]; exact le_sup_left
  have h0 : F 0 = low (P 0) V ϑ := by simp [hF]
  have hlast : F n ≤ B ⊔ low (P 0) V ϑ := by
    rw [hF]
    exact sup_le le_sup_right (Finset.sup_le fun j hj =>
      le_sup_of_le_left (by exact_mod_cast hB (j + 1) (Finset.mem_range.1 hj)))
  have w220495 : ∀ i : Fin n, T.rel (P (i + 1)) (T.w247121 ϑ (P i ⊔ V i)) ≤ T.rel (F (i + 1)) (F i) := by
    intro i
    have hi : (i : ℕ) < n := i.2
    have hφ : 0 ≤ ϑ * (((i : ℕ) : ℝ) + 1) := mul_nonneg w370961 (by positivity)
    have w660186 : (((i : ℕ) : ℝ) + 1) ≤ n := by exact_mod_cast hi
    rw [w048390 (hP i) (hP (i + 1)) (hV i) ((w685455 i).trans (hP _).2.1) hφ w370961, hFs,
      sup_comm (F _), T.w899563]
    refine T.w895721 _ ?_
    rw [hF]
    simp only [low]
    refine sup_le (sup_le (sup_le ?_ (Finset.sup_le fun j _ => ?_)) ?_)
      (Finset.sup_le fun j hj => ?_)
    · exact le_sup_of_le_left (mono 0 i (Nat.zero_le _) hi.le)
    · rcases lt_trichotomy (j : ℕ) i with h | h | h
      · refine le_sup_of_le_left ((T.w181628 _ (mul_nonneg w370961 (by positivity)) _ (hV j)).trans
          ((w685455 j).trans (mono _ _ (by omega) hi.le)))
      · obtain rfl : j = i := Fin.ext h
        exact le_sup_of_le_right le_sup_left
      · have hji : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
        refine le_sup_of_le_right (le_sup_of_le_right
          (((v556251.w369498 _ (hV j) ho).2 ((w685455 j).trans (hP _).2.1)).trans
            (v556251.w884251 ?_ ho)))
        nlinarith
    · exact le_sup_of_le_right (le_sup_of_le_right (v556251.w884251 (by nlinarith) ho))
    · have hj' := Finset.mem_range.1 hj
      exact le_sup_of_le_left ((T.w181628 _ (mul_nonneg w370961 (by positivity)) _ (hP _).1).trans
        (mono _ _ (by omega) hi.le))
  refine (Finset.sum_le_sum fun i _ => w220495 i).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => T.rel (F (i + 1)) (F i)) n, w474998 _ hmono n, h0,
    ← T.w899563 B]
  exact T.w473026 hlast _
theorem w211685 {M : w322504.{0} ℚ} (b : w530795 M T) (v : ρ → ℤ) (U : M.Sub Unit) :
    (b.w199037 U).v345744 v ≤ b.w199037 (U.v345744 fun j => (v j : ℚ)) :=
  b.map (Matrix.of fun j _ => v j) U
end Closed

variable {Z : v359527} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.v349236 ℓ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ]

theorem w398514 {s : w911996 v642603 ρ κ} (hs : s.v225906 w142571.v818032) :
    Z.J s = w083718 s.v (fun i => Z.F (s.x i)) s.β :=
  ((w694990 Z.F s).symm.trans (Z.rep.deg s hs)).symm
include hℓ in
theorem w975088 {s : w911996 v642603 ρ κ} (hs : s.v225906 w142571.v818032) : ∃ B : D.R.T.Sub ρ,
    (∀ a, D.R.T.w857491 (-a) (D.w546284.w199037 (w752587 s.v (fun i => Z.F (s.x i)) s.β a)) ≤ B) ∧
    D.R.T.rel B (v814383 s.v fun i => D.R.T.w857491 (-s.β i) (D.R.U (s.x i))) =
      ENNReal.ofReal (Z.J s - Z.Δ ℓ s) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ → D.R.T.Sub ρ,
      A = fun a => D.w546284.w199037 (w752587 s.v (fun i => Z.F (s.x i)) s.β a) := ⟨_, rfl⟩
  have pure : ∀ a, D.R.T.v229830 (A a) := fun a => by rw [hA]; exact (D.w546284.pure _).1
  have anti : Antitone A := fun a a' h => by
    rw [hA]; exact D.w546284.w199037.monotone (w836522 _ _ _ h)
  have rk : ∀ b, D.R.T.v857391 (A b) - (if b < 0 then (Fintype.card ρ : ℝ) else 0) =
      w704412 s.v (fun i => Z.F (s.x i)) s.β b := fun b => by
    rw [w305454.w619263, hA, (D.w546284.pure _).2]
  have int : Integrable fun b => D.R.T.v857391 (A b) - if b < 0 then (Fintype.card ρ : ℝ) else 0 := by
    simpa only [rk] using w356496 Z.rep.mass hs.2 (fun i => Z.F (s.x i)) s.β
  obtain ⟨n, hn, sup, w907786⟩ := v556251.w817543 pure anti int
  have w929843 : n ∈ D.R.T.C ρ := D.R.T.w455080 ρ hn
  refine ⟨n, fun a => by simpa only [hA] using sup.2.1 _ ⟨a, rfl⟩, ?_⟩
  have hU : ∀ i, D.R.U (s.x i) ∈ D.R.T.C Unit := fun i => D.R.mem _ (hs.1 i)
  have le : v814383 s.v (fun i => D.R.T.w857491 (-s.β i) (D.R.U (s.x i))) ≤ n := by
    refine v011502 fun i => ?_
    have hx := hs.1 i
    have csup := D.R.w807556 w982588 (Z.model.w025881 hℓ).w727006 (Z.w344248 hℓ D.R) hx
    have mem : ∀ b, D.R.w617739 (s.x i) b ∈ D.R.T.C Unit := fun b => by
      rw [← D.w820058 _ b hx]
      exact (D.w546284.pure _).1.1
    have hn' := D.R.T.w647272 (s.β i) n w929843
    have w389279 : (D.R.U (s.x i)).v345744 (fun j => s.v j i) ≤ D.R.T.w857491 (s.β i) n := by
      refine w122697.2 ((csup.2.2 _ (D.R.T.w088030 _ _ (hU i) _ hn')
        (Set.forall_mem_range.2 fun b => le_inf (csup.2.1 _ ⟨b, rfl⟩) (w122697.1 ?_))).trans
          inf_le_right)
      change (D.R.T.w857491 (-b) (D.R.w617739 (s.x i) b)).v345744 (fun j => s.v j i) ≤ _
      have col : (D.R.w617739 (s.x i) b).v345744 (fun j => s.v j i) ≤ A (b + s.β i) := by
        rw [← D.w820058 _ b hx, hA]
        refine (w211685 D.w546284 _ _).trans (D.w546284.w199037.monotone ?_)
        simpa only [add_sub_cancel_right] using
          w128012 s.v (fun i => Z.F (s.x i)) s.β (b + s.β i) i
      rw [← w762394 (-b) _ (mem b)]
      refine ((v556251.w369498 _ (w724029 _ (mem b)) (pure _).1).2 col).trans ?_
      rw [show -b = s.β i + -(b + s.β i) by ring, v556251.w571527 _ _ (pure _).1]
      exact (v556251.w369498 _ (D.R.T.w647272 _ _ (pure _).1) w929843).2 (sup.2.1 _ ⟨_, rfl⟩)
    have w356441 := (v556251.w369498 (-s.β i) (w724029 _ (hU i)) hn').2 w389279
    rw [← v556251.w571527 _ _ w929843, neg_add_cancel, v556251.w033000 w929843] at w356441
    exact (w762394 _ _ (hU i)).ge.trans w356441
  have w477261 : v814383 s.v (fun i => D.R.T.w857491 (-s.β i) (D.R.U (s.x i))) ∈ D.R.T.L ρ :=
    D.R.T.tow738040.w119062 (w191138 hs.2) fun i => v556251.w366062 _ (D.R.w213857 (hs.1 i))
  have hvol : D.R.T.tow738040.w907786 n = Z.J s := by
    rw [w907786, w398514 hs, w083718]
    exact integral_congr_ae (Filter.Eventually.of_forall rk)
  have fin : D.R.T.rel n (v814383 s.v fun i => D.R.T.w857491 (-s.β i) (D.R.U (s.x i))) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(D.R.T.fin n hn).1, (D.R.T.fin _ w477261).2⟩)
      (D.R.T.w668624 _ _ _)
  have e := v556251.w629995 hn w477261
  rw [v556251.v498322, D.R.T.w644840 le, ENNReal.toReal_zero, sub_zero, hvol, D.R.value s hs] at e
  rw [← e, ENNReal.ofReal_toReal fin]
end w305454
end w357961
