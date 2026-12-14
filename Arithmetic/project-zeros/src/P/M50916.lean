module
public import P.M48605
import P.M54380
import P.M09177
import P.M87874

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560

namespace w530795
variable {M : w322504.{0} ℚ} {T : v556251} (b : w530795 M T) {K : Type} [Field K] (r : T.w507421 K)
  {ι κ : Type} [Fintype ι] [Fintype κ]

private def v040221 : M.Sub ι →o r.M.Sub ι := r.ρ.comp b.w199037

private theorem v509008 (S : M.Sub ι) : b.w199037 S ∈ T.C ι := (b.pure S).1.1
private theorem w665029 (S : M.Sub ι) : b.w199037 S ≤ T.o.pow ι := (b.pure S).1.2.1
private theorem w575364 (S : M.Sub ι) : w322504.w553964 (b.v040221 r S) = w322504.w553964 S :=
  (r.w640717 _ (b.v509008 S) (b.w665029 S)).trans (b.pure S).2

private theorem w099784 (S : M.Sub ι) (S' : M.Sub κ) :
    b.v040221 r (S.w530411 S' : M.Sub (ι ⊕ κ)) = (b.v040221 r S).w530411 (b.v040221 r S') := by
  show r.ρ (b.w199037 _) = (r.ρ (b.w199037 S)).w530411 (r.ρ (b.w199037 S'))
  rw [b.w530411, r.w734335 _ (b.v509008 S) (b.w665029 S) _ (b.v509008 S') (b.w665029 S')]

private theorem w738573 (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    (b.v040221 r S).map (w837720 K t) ≤ b.v040221 r (S.map (w837720 ℚ t)) ∧
    r.M.rel (b.v040221 r (S.map (w837720 ℚ t))) ((b.v040221 r S).map (w837720 K t)) ≤
      T.rel (b.w199037 (S.map (w837720 ℚ t))) ((b.w199037 S).map t) := by
  show (r.ρ (b.w199037 S)).map _ ≤ r.ρ (b.w199037 _) ∧ r.M.rel (r.ρ (b.w199037 _)) ((r.ρ (b.w199037 S)).map _) ≤ _
  rw [← r.w271187 t _ (b.v509008 S) (b.w665029 S)]
  refine ⟨r.ρ.monotone (b.map t S), ?_⟩
  rw [r.w666669 (b.v509008 _) (b.w665029 _) (T.w944867 t _ (b.v509008 S)) ((b.map t S).trans (b.w665029 _))]
  exact w924590.w895721 _ _ le_sup_left

private theorem w741772 {S S' : M.Sub ι} (h : b.w199037 (S ⊔ S') = b.w199037 S ⊔ b.w199037 S') :
    w322504.w553964 (b.v040221 r S ⊓ b.v040221 r S') = w322504.w553964 (S ⊓ S') := by
  have e : b.v040221 r S ⊔ b.v040221 r S' = b.v040221 r (S ⊔ S') := by
    show r.ρ _ ⊔ r.ρ _ = r.ρ (b.w199037 _)
    rw [h, r.w195692 _ (b.v509008 S) (b.w665029 S) _ (b.v509008 S') (b.w665029 S')]
  have h1 := w322504.w863387 (b.v040221 r S) (b.v040221 r S')
  have h2 := w322504.w863387 S S'
  rw [e, b.w575364 r, b.w575364 r, b.w575364 r] at h1
  linarith

private theorem w368517 (v : Matrix ι κ ℤ) (U : κ → M.Sub Unit) :
    w322504.w553964 (M := r.M) (⨆ i, v747052.Sub.v345744 (fun j => w837720 K v j i) (b.v040221 r (U i))) =
      T.v857391 (v747052.Sub.v814383 v fun i => b.w199037 (U i)) := by
  have hV : ∀ i, b.w199037 (U i) ∈ T.C Unit ∧ b.w199037 (U i) ≤ T.o.pow Unit := fun i => ⟨b.v509008 _, b.w665029 _⟩
  have hs : v747052.Sub.v814383 v (fun i => b.w199037 (U i)) ≤ T.o.pow ι :=
    Finset.sup_le fun i _ => (b.map (Matrix.of fun j _ => v j i) (U i)).trans (b.w665029 _)
  rw [← r.w640717 _ (T.w603950 v fun i => (hV i).1) hs, r.w722569 v hV, v747052.Sub.v814383,
    Finset.sup_univ_eq_iSup]
  rfl

end w530795

namespace v359527.v349236
variable {Z : v359527} {P : ℕ} [hP : Fact P.Prime] (D : Z.v349236 P) (r : D.R.T.w507421 (ZMod P))

private theorem v735729 {a : w322504.w696799 (w354531 v642603) r.M}
    (ha : ∀ g S, (a.hom g).app Unit (D.w546284.v040221 r S) = D.w546284.v040221 r ((Z.w554418.act.hom g).app Unit S)) :
    Z.w554418.v660065 r.M (D.w546284.v040221 r) a where
  w553964 := D.w546284.w575364 r
  top := by
    show r.ρ (D.w546284.w199037 (⊤ : Z.M.Sub Unit)) = ⊤
    rw [D.w546284.w557385 Z.w554418.mass, r.w492905]
  act := ha
  pair x x' hx hx' c c' := by
    rw [w322504.w230914, w322504.w230914]
    exact D.w546284.w741772 r (D.w984169 Fact.out hx hx' c c')
  power cp ρ' κ' _ _ v x a' h := by
    obtain ⟨w, rfl⟩ : ∃ w : Matrix _ _ ℤ, w837720 (ZMod P) w = v :=
      ⟨Matrix.of fun i j => (v i j).cast, by ext i j; simp [w837720]⟩
    have e1 : ∀ i, D.w546284.w199037 ((Z.F (cp.pow (x i))).step (a' i)) = D.R.w617739 _ _ :=
      fun i => D.w820058 _ _ (cp.w908295 (h i)).1
    have e2 : ∀ i, D.w546284.w199037 ((Z.F (w142571.w849374 (List.ofFn (x i)))).step (a' i)) = D.R.w617739 _ _ :=
      fun i => D.w820058 _ _ (cp.w908295 (h i)).2
    have w456038 := D.w546284.w368517 r w fun i => (Z.F (cp.pow (x i))).step (a' i)
    have w475049 := D.w546284.w368517 r w fun i => (Z.F (w142571.w849374 (List.ofFn (x i)))).step (a' i)
    simp only [e1, e2] at w456038 w475049
    exact w456038.trans ((D.w133243 Fact.out cp w x a' h).trans w475049.symm)

theorem w683437 : Nonempty (v760493 Z.w554418 D.w546284 (ZMod P)) := by
  obtain ⟨r⟩ := D.R.T.w554955 P (D.w391798 Fact.out)
  obtain ⟨a, hlg, ha⟩ := r.w677320 ZMod.intCast_surjective D.act
  have hact : ∀ g ι [Fintype ι] (S : Z.M.Sub ι),
      (a.hom g).app ι (D.w546284.v040221 r S) = D.w546284.v040221 r ((Z.w554418.act.hom g).app ι S) :=
    fun g ι _ S => (ha g ι _ (D.w546284.v509008 S) (D.w546284.w665029 S)).trans
      (congrArg r.ρ (D.w774904 Fact.out g S))
  have hc := D.v735729 r (a := ⟨a, hlg⟩) (hact · Unit)
  exact ⟨⟨hc.v452872, D.w546284.v040221 r, D.w546284.w575364 r, fun _ _ _ => rfl, fun g ι _ S => (hact g ι S).symm,
    D.w546284.w099784 r, D.w546284.w738573 r⟩⟩
end v359527.v349236

end w357961
