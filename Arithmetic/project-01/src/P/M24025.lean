import P.M82881

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

section Blocks
open w357961.w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {Dg : v873289 W} [W.IsDense] (S : w911996 Dg) {U : Set ℝ} {lam : ℝ≥0}
  (ok : v364617 p (w868153 U) lam)
include ok

private theorem w518605 {m : ℕ} (ι : ℕ ↪ ℕ) (g : w080701.w328301) {a : w617383 p m} (ha : w820074 a) {i : ℕ}
    (hi : i ≤ m + 1) : g • S.w966821 (w868153 U) lam ι (v642264 a i) = S.G (w868153 U) (m + 1) i (w205776 g (w357546 ι a)) := by
  rw [S.w530185 (w616680 a i), S.w930692 ok.pf ha hi, (S.w907751 ok.pf hi).eqv g _ (w308142 ha)]

private theorem w299696 {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : w943200 p m} {N' : w943200 p m'}
    (hN : w480725 N) (hN' : w480725 N') : w530770 (S.w966821 (w868153 U) lam ι N) (S.w966821 (w868153 U) lam ι' N') = 0 :=
  let ⟨_, _, on⟩ := S.w563457 ok hN
  let ⟨_, _, w937026⟩ := S.w563457 ok hN'
  w080701.w450247 (w689074 h _ _ _ _) (S.w563457 ok hN).1 on w937026

variable [NeZero p]

private theorem w098630 {m n : ℕ} (hm : m < n) {L : w131897 → ZMod (p ^ n)} (hL : w369767 fun ω (_ : Unit) => L ω)
    {i : Fin n} (hi : (i : ℕ) ≤ m) : S.G (w868153 U) (m + 1) (i + 1) (w080701.v040221 p (m + 1) ∘ L) =
      S.v248192 (w868153 U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.w092956 ok.pf hL, ← S.w122130 (Nat.succ_le_succ hi) hm]

private def w725167 {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {j : σ → ℕ} {E : σ × Bool → w131897 → ZMod (p ^ n)}
    (hj : ∀ β, j β < n) (hE : w369767 fun ω α => E α ω) (ι : σ → ℕ ↪ ℕ) (g : w080701.w328301)
    (sep : ∀ β β' l l', ι β l = ι β' l' → β = β')
    (hg : ∀ β b, w205776 g (w080701.v724479 (p ^ (j β + 1)) (ι β (Bool.toNat b))) = w080701.v040221 p (j β + 1) ∘ E (β, b))
    (Ω : σ → w322504.{0} (w702044 p)) (X : ∀ β, w248723 (j β) (Ω β) (w025060 p (w868153 U) (w868153 U)))
    (φ : ∀ β, (Ω β).tov747052.Hom W.M.tov747052) (hφ : ∀ β, w322504.w289513 (φ β))
    (e : ∀ β N, w480725 N → w322504.w842033 (φ β) (hφ β Unit) ((X β).ζ N) = S.w966821 (w868153 U) lam (ι β) N) :
    v741353 (S.v248192 (w868153 U) n) (w025060 p (w868153 U) (w868153 U)) j E :=
  have val : ∀ β N, w480725 N → w322504.w842033 ((W.act.hom g).comp (φ β)) (((hφ β).comp (W.w610832 g)) Unit) ((X β).ζ N) =
      g • S.w966821 (w868153 U) lam (ι β) N := fun β N hN => by
    rw [← e β N hN]
    rfl
  { Ω := Ω, X := X, φ := fun β => (W.act.hom g).comp (φ β), w553964 := fun β => (hφ β).comp (W.w610832 g)
    w775305 := fun β β' N N' ne hN hN' => by
      rw [val β N hN, val β' N' hN', w446982]
      exact w299696 S ok (fun l l' e => ne (sep _ _ _ _ e)) hN hN'
    w166783 := fun β y i hi => by
      rw [val β _ (.inl (w616680 _ _)), w518605 S ok _ g (w070819 _) (Nat.succ_le_succ hi),
        ← w098630 S ok (hj β) (w817473 hE β y) hi]
      congr 1
      funext ω
      have Z := congrFun (hg β false) ω
      have X := congrFun (hg β true) ω
      simp only [Function.comp_apply, Bool.toNat_false, Bool.toNat_true] at Z X
      simp only [w357546, w964112, w246463, w037283, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        w080701.w315292 (hj β), w080701.w574632 (hj β), Z, X]
    w919275 := fun β i hi => by
      rw [val β _ (.inl (w616680 _ _)), w518605 S ok _ g w470982 (Nat.succ_le_succ hi),
        ← w098630 S ok (hj β) (w816477 hE β) hi, w357546, w037283, ← hg β true, Bool.toNat_true] }

end Blocks

section Action
variable {p : ℕ} [Fact p.Prime]

private theorem w176953 (z : v608917 p) : w012146 (w306335 z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [w306335] at this

private theorem w431916 {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : v608917 p) :
    w012146 (w442346 β z) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h (β, false)
  simp [w442346] at this

private def v918387 {σ : Type} [DecidableEq σ] (β : σ) : Matrix Bool (σ × Bool) ℤ :=
  fun b α => if α = (β, b) then 1 else 0

private theorem w959465 {σ : Type} [Fintype σ] [DecidableEq σ] (β : σ) (z : v608917 p) :
    w306335 z * (v918387 β).map (Int.cast : ℤ → v608917 p) = w442346 β z := by
  refine Matrix.ext fun u ⟨γ, b⟩ => ?_
  by_cases h : γ = β <;> cases b <;> simp [Matrix.mul_apply, w306335, w442346, v918387, h]

private theorem w594032 {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} (β : σ) (Z : σ × Bool → w131897 → ZMod q)
    (b : Bool) (ω : w131897) : ∑ α, ((v918387 β b α : ℤ) : ZMod q) * Z α ω = Z (β, b) ω := by
  simp [v918387]

end Action

theorem w216673 : w770545 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree w572015 ξ hξ σ _ _ j hj E hE
  obtain ⟨ι, g, sep, hg⟩ := w731748 hj hE
  choose Ω X φ hφ e using fun β => S.w308583 hU hI ok (j β) (ι β)
  refine ⟨w725167 S ok hj hE ι g sep hg Ω X φ hφ e, fun β z => ?_⟩
  obtain ⟨w005195, w474137⟩ := full (j β)
  obtain ⟨c, hc⟩ := w572015 (j β) w005195 (ι β) (Ω β) (X β) (φ β) (hφ β) w474137 (e β) z
  have w512847 : w369767 fun ω α => w080701.v040221 p (j β + 1) (E α ω) := w095198 hE fun _ => hj β
  have w286148 : w369767 fun ω b => w080701.v040221 p (j β + 1) (E (β, b) ω) :=
    w512847.comp (w080701.w904530 (AddMonoidHom.pi fun b : Bool =>
      Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ (j β + 1))) (β, b)) fun c =>
        ⟨fun α => if α.1 = β then c α.2 else 0, funext fun b => by simp⟩)
  have w290885 : ∀ b ω, w523928 (w357546 (ι β) (v663444 0 : w617383 p (j β))) (w357546 (ι β) (v663444 1 : w617383 p (j β))) 0 b (g.1.symm ω) =
      w080701.v040221 p (j β + 1) (E (β, b) ω) := fun b ω => by
    have := congrFun (hg β b) ω
    cases b <;> simpa [w523928, w357546, w080701.w037283] using this
  have hV0 : w369767 fun ω b => w523928 (w357546 (ι β) (v663444 0 : w617383 p (j β))) (w357546 (ι β) (v663444 1 : w617383 p (j β))) 0 b ω := by
    convert w286148.w205776 g⁻¹ using 1
    funext ω b
    simp [← w290885, Equiv.Perm.inv_def]
  have rhs : ξ E (w442346 β z) (Pi.single ((), ⟨j β, hj β⟩) 1) =
      g • w005195 (w523928 (w357546 (ι β) (v663444 0 : w617383 p (j β))) (w357546 (ι β) (v663444 1 : w617383 p (j β))) 0) (w306335 z)
        (Pi.single ((), Fin.last (j β)) 1) := by
    calc ξ E (w442346 β z) (Pi.single ((), ⟨j β, hj β⟩) 1)
        = w005195 (fun α ω => w080701.v040221 p (j β + 1) (E α ω)) (w442346 β z) (Pi.single ((), Fin.last (j β)) 1) :=
          (agree (j β) (hj β) ξ w005195 hξ w474137 E (w442346 β z) hE (w431916 β z) trivial).symm
      _ = w005195 (fun α ω => w080701.v040221 p (j β + 1) (E α ω)) (w306335 z * (v918387 β).map (Int.cast : ℤ → v608917 p))
          (Pi.single ((), Fin.last (j β)) 1) := by rw [w959465]
      _ = w005195 (fun b ω => ∑ α, ((v918387 β b α : ℤ) : ZMod (p ^ (j β + 1))) * w080701.v040221 p (j β + 1) (E α ω))
          (w306335 z) (Pi.single ((), Fin.last (j β)) 1) :=
          (w474137.2.pull _ _ _ _ w512847 (by convert w286148 using 1; funext ω b; exact w594032 β (fun α ω => w080701.v040221 p (j β + 1) (E α ω)) b ω) (w176953 z)).symm
      _ = w005195 (fun b => w205776 g (w523928 (w357546 (ι β) (v663444 0 : w617383 p (j β))) (w357546 (ι β) (v663444 1 : w617383 p (j β))) 0 b))
          (w306335 z) (Pi.single ((), Fin.last (j β)) 1) := by
          congr 1
          funext b ω
          exact (w594032 β (fun α ω => w080701.v040221 p (j β + 1) (E α ω)) b ω).trans (w290885 b ω).symm
      _ = _ := (w474137.2.w163620 _ _ _ g hV0 (w176953 z)).symm
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  have w305471 := (w088271 (W.w610832 g)).2 (hD x hx)
  rw [w166058 (W.w610832 g), w698757 _ _ (W.w610832 g)] at w305471
  beta_reduce
  rw [rhs]
  exact w305471

end w439130.w906888.w565755
