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

theorem w724029 (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) : U.v345744 v ∈ T.C ρ := T.w944867 _ U h

theorem w909028 : T.o ∈ T.C Unit := by
  have h : T.o.pow Unit ∈ T.C Unit := v556251.w909028
  rwa [w972527] at h

theorem w762394 (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) :
    T.w857491 t (U.v345744 v) = (T.w857491 t U).v345744 v := v556251.w956639 t _ h

theorem w048390 {P P' V : T.Sub ρ} (hP : T.v229830 P) (hP' : T.v229830 P') (hV : V ∈ T.C ρ) (hVo : V ≤ T.o.pow ρ)
    {φ ϑ : ℝ} (hφ : 0 ≤ φ) (w370961 : 0 ≤ ϑ) : T.rel P' (T.w247121 ϑ (P ⊔ V)) =
      T.rel (T.w857491 φ P') (P ⊔ (T.w857491 φ V ⊔ T.w857491 (φ + ϑ) (T.o.pow ρ))) := by
  have ho : T.o.pow ρ ∈ T.C ρ := v556251.w909028
  have w507970 := T.w647272 ϑ _ ho
  have w161318 : P ⊔ V ∈ T.C ρ := (T.C ρ).sup_mem hP.1 hV
  have hX : T.w857491 φ V ⊔ T.w857491 (φ + ϑ) (T.o.pow ρ) ≤ T.w857491 φ (T.o.pow ρ) :=
    sup_le ((v556251.w369498 φ hV ho).2 hVo) (v556251.w884251 (by linarith) ho)
  have e : (P ⊔ (T.w857491 φ V ⊔ T.w857491 (φ + ϑ) (T.o.pow ρ))) ⊓ T.w857491 φ (T.o.pow ρ) = T.w857491 φ (T.w247121 ϑ (P ⊔ V)) := by
    rw [sup_comm P, sup_inf_assoc_of_le _ hX, hP.2.2 φ hφ, v556251.w247121, v556251.w268126 φ w161318 w507970,
      v556251.w268126 φ hP.1 hV, v556251.w571527 φ ϑ ho]
    ac_rfl
  have hle : T.w857491 φ P' ≤ T.w857491 φ (T.o.pow ρ) := (v556251.w369498 φ hP'.1 ho).2 hP'.2.1
  have w054873 : T.w247121 ϑ (P ⊔ V) ∈ T.C ρ := (T.C ρ).sup_mem w161318 w507970
  rw [← v556251.w530617 φ hP'.1 w054873, ← e]
  refine T.tow924590.v518576 ?_
  rw [inf_comm _ (T.w857491 φ (T.o.pow ρ)), ← inf_assoc, inf_eq_left.2 hle]

def low {n : ℕ} (P : T.Sub ρ) (V : Fin n → T.Sub ρ) (ϑ : ℝ) : T.Sub ρ :=
  (P ⊔ Finset.univ.sup fun i : Fin n => T.w857491 (ϑ * ((i : ℕ) + 1)) (V i)) ⊔ T.w857491 (ϑ * (n + 1)) (T.o.pow ρ)

theorem w540314 {n : ℕ} {P : ℕ → T.Sub ρ} {V : Fin n → T.Sub ρ} (hP : ∀ k, T.v229830 (P k))
    (mono : ∀ i k, i ≤ k → k ≤ n → P i ≤ P k) (hV : ∀ i, V i ∈ T.C ρ) (w685455 : ∀ i : Fin n, V i ≤ P (i + 1))
    {ϑ : ℝ} (w370961 : 0 ≤ ϑ) {B : T.Sub ρ} (hB : ∀ k ≤ n, T.w857491 (ϑ * k) (P k) ≤ B) :
    ∑ i : Fin n, T.rel (P (i + 1)) (T.w247121 ϑ (P i ⊔ V i)) ≤ T.rel B (low (P 0) V ϑ) := by
  have ho : T.o.pow ρ ∈ T.C ρ := v556251.w909028
  have hVo : ∀ i, V i ≤ T.o.pow ρ := fun i => (w685455 i).trans (hP _).2.1
  set N := low (P 0) V ϑ with hN
  let A : ℕ → T.Sub ρ := fun k => N ⊔ (Finset.range (k + 1)).sup fun i => T.w857491 (ϑ * i) (P i)
  have hA : Monotone A := fun k k' h =>
    sup_le_sup_left (Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))) N
  have up : ∀ i : Fin n, A i ≤ P i ⊔ (T.w857491 (ϑ * ((i : ℕ) + 1)) (V i) ⊔
      T.w857491 (ϑ * ((i : ℕ) + 1) + ϑ) (T.o.pow ρ)) := fun i => by
    have w278090 : ∀ m : ℕ, (i : ℕ) < m → T.w857491 (ϑ * (m + 1)) (T.o.pow ρ) ≤ T.w857491 (ϑ * ((i : ℕ) + 1) + ϑ) (T.o.pow ρ) :=
      fun m hm => v556251.w884251 (by
        have : ((i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hm
        nlinarith) ho
    refine sup_le (sup_le (sup_le (le_sup_of_le_left (mono 0 i i.1.zero_le i.2.le)) (Finset.sup_le fun k _ => ?_))
      (le_sup_of_le_right (le_sup_of_le_right (w278090 n i.2)))) (Finset.sup_le fun k hk => le_sup_of_le_left ?_)
    · rcases lt_trichotomy k i with h | rfl | h
      · exact le_sup_of_le_left ((T.w181628 _ (by positivity) _ (hV k)).trans ((w685455 k).trans (mono _ _ h i.2.le)))
      · exact le_sup_of_le_right le_sup_left
      · exact le_sup_of_le_right (le_sup_of_le_right (((v556251.w369498 _ (hV k) ho).2 (hVo k)).trans (w278090 k h)))
    · exact (T.w181628 _ (by positivity) _ (hP k).1).trans
        (mono k i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) i.2.le)
  have term : ∀ i : Fin n, T.rel (P (i + 1)) (T.w247121 ϑ (P i ⊔ V i)) ≤ T.rel (A (i + 1)) (A i) := fun i => by
    rw [w048390 (hP i) (hP (i + 1)) (hV i) (hVo i) (φ := ϑ * ((i : ℕ) + 1)) (by positivity) w370961]
    refine (T.tow924590.w895721 _ (up i)).trans (T.tow924590.w473026 (le_sup_of_le_right ?_) _)
    have h := Finset.le_sup (f := fun k : ℕ => T.w857491 (ϑ * k) (P k)) (Finset.self_mem_range_succ (i + 1))
    simpa only [Nat.cast_add, Nat.cast_one] using h
  calc _ ≤ ∑ i : Fin n, T.rel (A (i + 1)) (A i) := Finset.sum_le_sum fun i _ => term i
    _ = T.rel (A n) (A 0) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => T.rel (A (i + 1)) (A i)), w474998 T.tow924590 hA]
    _ ≤ T.rel (N ⊔ B) N := (T.tow924590.w895721 _ le_sup_left).trans <| T.tow924590.w473026
      (sup_le_sup_left (Finset.sup_le fun k hk => hB k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))) N) N
    _ = _ := T.tow924590.w190774 B N

theorem w211685 {M : w322504.{0} ℚ} (b : w530795 M T) (v : ρ → ℤ) (U : M.Sub Unit) :
    (b.w199037 U).v345744 v ≤ b.w199037 (U.v345744 fun j => (v j : ℚ)) := b.map (Matrix.of fun j _ => v j) U
end Closed

variable {Z : v359527} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.v349236 ℓ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]

theorem w398514 {s : w911996 v642603 ρ κ} (hs : s.v225906 w142571.v818032) : Z.J s = w083718 s.v (fun i => Z.F (s.x i)) s.β :=
  (Z.rep.deg s hs).symm.trans (w694990 Z.F s)

include hℓ in
theorem w975088 {s : w911996 v642603 ρ κ} (hs : s.v225906 w142571.v818032) : ∃ B : D.R.T.Sub ρ,
    (∀ a, D.R.T.w857491 (-a) (D.w546284.w199037 (w752587 s.v (fun i => Z.F (s.x i)) s.β a)) ≤ B) ∧
    D.R.T.rel B (v814383 s.v fun i => D.R.T.w857491 (-s.β i) (D.R.U (s.x i))) = ENNReal.ofReal (Z.J s - Z.Δ ℓ s) := by
  have w573381 : w803745 s.v := hs.2
  have hrk : (fun a => D.R.T.v857391 (D.w546284.w199037 (w752587 s.v (fun i => Z.F (s.x i)) s.β a)) -
      if a < 0 then (Fintype.card ρ : ℝ) else 0) = w704412 s.v (fun i => Z.F (s.x i)) s.β :=
    funext fun a => by rw [w619263, (D.w546284.pure _).2]
  obtain ⟨B, w482950, hB, hvol⟩ := v556251.w817543
    (A := fun a => D.w546284.w199037 (w752587 s.v (fun i => Z.F (s.x i)) s.β a)) (fun a => (D.w546284.pure _).1)
    (fun _ _ h => D.w546284.w199037.monotone (w836522 s.v (fun i => Z.F (s.x i)) s.β h))
    (by rw [hrk]; exact w356496 Z.rep.mass w573381 _ _)
  have w974735 := fun a => hB.2.1 _ ⟨a, rfl⟩
  have w844436 : ∀ i, D.R.U (s.x i) ∈ D.R.T.L Unit := fun i => D.R.w213857 (hs.1 i)
  have hn := D.R.T.tow738040.w119062 (w191138 w573381) fun i => v556251.w366062 (-s.β i) (w844436 i)
  have hle : (v814383 s.v fun i => D.R.T.w857491 (-s.β i) (D.R.U (s.x i))) ≤ B := v011502 fun i => by
    have hU := D.R.T.w455080 _ (w844436 i)
    have hsup := D.R.w807556 w982588 (Z.model.w025881 hℓ).w727006 (Z.w344248 hℓ D.R) (hs.1 i)
    have hB' := D.R.T.w647272 (s.β i) _ hB.1
    have h₁ : D.R.U (s.x i) ≤ D.R.U (s.x i) ⊓ (D.R.T.w857491 (s.β i) B).v663963 (Matrix.of fun j _ => s.v j i) := by
      refine hsup.2.2 _ (D.R.T.w088030 _ _ hU _ hB') ?_
      rintro _ ⟨a, rfl⟩
      refine le_inf (hsup.2.1 _ ⟨a, rfl⟩) (w122697.1 ?_)
      have hb := (D.w546284.pure ((Z.F (s.x i)).step a)).1.1
      have hS := (D.w546284.pure (w752587 s.v (fun i => Z.F (s.x i)) s.β (a + s.β i))).1.1
      have h₂ : (D.w546284.w199037 ((Z.F (s.x i)).step a)).v345744 (fun j => s.v j i) ≤
          D.w546284.w199037 (w752587 s.v (fun i => Z.F (s.x i)) s.β (a + s.β i)) := by
        refine (w211685 D.w546284 _ _).trans (D.w546284.w199037.monotone ?_)
        simpa only [add_sub_cancel_right] using w128012 s.v (fun i => Z.F (s.x i)) s.β (a + s.β i) i
      calc v345744 (fun j => s.v j i) (D.R.T.w857491 (-a) (D.R.w617739 (s.x i) a))
          = D.R.T.w857491 (-a) ((D.w546284.w199037 ((Z.F (s.x i)).step a)).v345744 fun j => s.v j i) := by
            rw [w762394 _ _ hb, D.w820058 _ _ (hs.1 i)]
        _ ≤ D.R.T.w857491 (-a) (D.w546284.w199037 (w752587 s.v (fun i => Z.F (s.x i)) s.β (a + s.β i))) :=
            (v556251.w369498 _ (w724029 _ hb) hS).2 h₂
        _ = D.R.T.w857491 (s.β i) (D.R.T.w857491 (-(a + s.β i)) _) := by
            rw [← v556251.w571527 _ _ hS]
            congr 1
            ring
        _ ≤ _ := (v556251.w369498 _ (D.R.T.w647272 _ _ hS) hB.1).2 (w974735 _)
    have h₃ : (D.R.U (s.x i)).v345744 (fun j => s.v j i) ≤ D.R.T.w857491 (s.β i) B := w122697.2 (h₁.trans inf_le_right)
    rw [← w762394 _ _ hU]
    refine ((v556251.w369498 _ (w724029 _ hU) hB').2 h₃).trans_eq ?_
    rw [← v556251.w571527 _ _ hB.1, neg_add_cancel, v556251.w033000 hB.1]
  refine ⟨B, w974735, ?_⟩
  have hidx := v556251.w629995 w482950 hn
  rw [v556251.v498322, D.R.T.w644840 hle, ENNReal.toReal_zero, sub_zero, D.R.value s hs, hvol, hrk, ← w083718,
    ← w398514 hs] at hidx
  have hfin := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.2 ⟨(D.R.T.fin B w482950).1, (D.R.T.fin _ hn).2⟩) (D.R.T.tow924590.w668624 _ _ _)
  rw [← hidx, ENNReal.ofReal_toReal hfin]

end w305454
end w357961
