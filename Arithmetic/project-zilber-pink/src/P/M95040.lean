module
public import P.M30539
public import P.M81277
public import P.M49262
import P.M76533

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} [W.IsDense] (S : w911996 D) {U : Set ℝ}
  (hU : IsOpen U) (hI : U ⊆ v383305 p) {lam : ℝ≥0} (ok : v364617 p (w868153 U) lam)
namespace w911996
include hU hI ok

theorem w067482 (m : ℕ) (ι : ℕ ↪ ℕ) : w760996 m (w025060 p (w868153 U) (w868153 U)) (S.w966821 (w868153 U) lam ι) :=
  ⟨S.w370950 ok, S.w720872 ok, S.w599761 ok, fun g => (S.v929462 hU hI ok g).1,
    fun g => (S.v929462 hU hI ok g).2⟩

theorem w308583 (m : ℕ) (ι : ℕ ↪ ℕ) :
    ∃ (Ω : w322504.{0} (w702044 p)) (X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))) (φ : Ω.tov747052.Hom W.M.tov747052)
      (hφ : w322504.w289513 φ),
      ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = S.w966821 (w868153 U) lam ι N :=
  w560388.w308583 (S.w067482 hU hI ok m ι) (S.w172235 ok) fun l _ hj => S.w535709 ok l hj

omit hU hI in
private theorem w518605 {m : ℕ} (ι : ℕ ↪ ℕ) (g : w328301) {a : w617383 p m} (ha : w820074 a) {i : ℕ}
    (hi : i ≤ m + 1) :
    g • S.w966821 (w868153 U) lam ι (v642264 a i) = S.G (w868153 U) (m + 1) i (w205776 g (w357546 ι a)) := by
  rw [S.w530185 (w616680 _ _), S.w930692 ok.pf ha hi]
  exact (S.w907751 ok.pf hi).eqv g _ (w308142 (ι := ι) ha)

omit hU hI in
private theorem w299696 {m m' : ℕ} {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') {N : w943200 p m}
    {N' : w943200 p m'} (hN : w480725 N) (hN' : w480725 N') :
    w530770 (S.w966821 (w868153 U) lam ι N) (S.w966821 (w868153 U) lam ι' N') = 0 := by
  obtain ⟨w252960, d, on⟩ := S.w563457 (ι := ι) ok hN
  obtain ⟨-, d', w937026⟩ := S.w563457 (ι := ι') ok hN'
  exact w450247 (w689074 h _ _ d d') w252960 on w937026

variable [NeZero p]

omit hU hI in
private theorem w098630 {m n : ℕ} (hm : m < n) {L : w131897 → ZMod (p ^ n)}
    (hL : w369767 fun ω (_ : Unit) => L ω) {i : Fin n} (hi : (i : ℕ) ≤ m) :
    S.G (w868153 U) (m + 1) (i + 1) (v040221 p (m + 1) ∘ L) =
      S.v248192 (w868153 U) n (fun _ : Unit => L) (Pi.single ((), i) 1) := by
  rw [S.w092956 ok.pf hL, ← S.w122130 (Nat.succ_le_succ hi) hm]

theorem v208223 {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] (j : σ → ℕ)
    (E : σ × Bool → w131897 → ZMod (p ^ n)) (hj : ∀ β, j β < n) (hE : w369767 fun ω α => E α ω) :
    Nonempty (v741353 (S.v248192 (w868153 U) n) (w025060 p (w868153 U) (w868153 U)) j E) := by
  obtain ⟨ι, g, sep, hg⟩ := w731748 hj hE
  choose Ω X φ hφ e using fun β => S.w308583 hU hI ok (j β) (ι β)
  have move : ∀ β N, w480725 N → w322504.w842033 ((W.act.hom g).comp (φ β)) ((hφ β).comp (W.w610832 g) Unit)
      ((X β).ζ N) = g • S.w966821 (w868153 U) lam (ι β) N := fun β N hN => by rw [← e β N hN]; rfl
  have w809962 : ∀ β, w205776 g (w357546 (ι β) (v663444 1 : w617383 p (j β))) = v040221 p (j β + 1) ∘ E (β, true) :=
    fun β => by rw [w357546, w037283]; exact hg β true
  refine ⟨⟨Ω, X, fun β => (W.act.hom g).comp (φ β), fun β => (hφ β).comp (W.w610832 g),
    fun β β' N N' ne hN hN' => ?_, fun β y i hi => ?_, fun β i hi => ?_⟩⟩
  · rw [move β N hN, move β' N' hN', w446982]
    exact S.w299696 ok (fun l l' h => ne (sep β β' l l' h)) hN hN'
  · rw [move β _ (.inl (w616680 _ _)), S.w518605 ok _ g (w070819 _) (Nat.succ_le_succ hi),
      ← S.w098630 ok (hj β) (w817473 hE β y) hi]
    refine congrArg _ (funext fun ω => ?_)
    have h0 := congrFun (hg β false) ω
    have h1 := congrFun (hg β true) ω
    simp only [w357546, w964112, w246463, w037283, w205776, Function.comp_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Bool.toNat_false, Bool.toNat_true] at h0 h1 ⊢
    rw [w315292 (hj β), w574632 (hj β), h0, h1]
  · rw [move β _ (.inl (w616680 _ _)), S.w518605 ok _ g w470982 (Nat.succ_le_succ hi), w809962]
    exact S.w098630 ok (hj β) (w816477 hE β) hi

theorem exact (n : ℕ) : v307400 (S.v248192 (w868153 U) n) (w025060 p (w868153 U) (w868153 U)) :=
  ⟨ok.pos, ⟨_, _, S.w870895 ok.pf ok.le⟩, fun _ a hE => S.w826521 ok.pf hE a,
    fun j E hj hE => S.v208223 hU hI ok j E hj hE⟩

end w911996
end w357961.w560388
