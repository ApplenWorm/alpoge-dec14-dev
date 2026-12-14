module
public import P.M12741
public import P.M47848
public import P.M07851
import P.M61607
import all P.M07851

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w080701
variable {p m : ℕ} [Fact p.Prime]

theorem w308583 {M : w322504.{0} (w702044 p)} {κ : ℝ} {ζ : w943200 p m → M.F} (h : w760996 m κ ζ)
    (inv : w855494.w736978 (fun N : {N : w943200 p m // w480725 N} => ζ N.1)
      fun (g : w234091 p m) N => ⟨v481252 g N.1, N.2.v481252 g⟩)
    (w517237 : ∀ l j, j ≤ m + 1 → ∃ o, w560912.w880964 (ζ (v642264 (w080701.v099498 (1 : w234091 p m) l) j)) o ∧
      ∀ N, (∃ j' ≤ j, N = v642264 (w080701.v099498 (1 : w234091 p m) l) j') ∨ w858603 1 l N →
        w560912.w746031 (ζ (v642264 (w080701.v099498 (1 : w234091 p m) l) j)) o (ζ N)) :
    ∃ (Ω : w322504.{0} (w702044 p)) (X : w248723 m Ω κ) (φ : Ω.tov747052.Hom M.tov747052) (hφ : w322504.w289513 φ),
      ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (X.ζ N) = ζ N := by
  obtain ⟨Ω, φ, hφ, a, x, mass, hx, move⟩ := w855494.w816513
    (fun N => Subtype.ext (w129485 N.1)) (fun g g' N => Subtype.ext (w873907 g g' N.1)) inv
    (o := ⟨⊥, .inl Submodule.fg_bot⟩) fun g => by simpa only [w232185] using h.bot
  classical
  let w183258 : w943200 p m → Ω.F := fun N => if hN : w480725 N then x ⟨N, hN⟩ else 0
  have e₀ : ∀ N (hN : w480725 N), w183258 N = x ⟨N, hN⟩ := fun N hN => dite_eq_left hN
  have e : ∀ N, w480725 N → w322504.w842033 φ (hφ Unit) (w183258 N) = ζ N := fun N hN => by rw [e₀ N hN, hx]
  refine ⟨Ω, ⟨⟨a.tow696799, a.w553964⟩, w183258, h.pull φ (hφ Unit) e mass, fun g N hN => ?_, fun g l j hj => ?_⟩,
    φ, hφ, e⟩
  · rw [e₀ N hN, e₀ _ (hN.v481252 g)]; exact move g _
  obtain ⟨o, w224517, w990904⟩ := w517237 l j hj
  have kl : w322504.w289513 (φ.comp (a.hom g⁻¹)) := fun ι _ S => (hφ ι _).trans (a.w553964 g⁻¹ ι S)
  have back : ∀ N, w480725 N → w322504.w842033 _ (kl Unit) (w183258 N) = ζ (v481252 g⁻¹ N) := fun N hN => by
    rw [← e _ (hN.v481252 g⁻¹), e₀ N hN, e₀ _ (hN.v481252 g⁻¹), ← move g⁻¹ ⟨N, hN⟩]
    rfl
  have w495259 : ∀ i, v481252 g⁻¹ (v642264 (w080701.v099498 g l) i) = v642264 (w080701.v099498 1 l) i := fun i => by
    rw [w295315, ← inv_mul_cancel g]; rfl
  have hg : ∀ i, w480725 (v642264 (w080701.v099498 g l) i) := fun _ => w550323 (Set.toFinite _)
  refine ⟨M, _, kl, o, by rw [back _ (hg j), w495259]; exact w224517, fun N hN => ?_⟩
  have hN' : w480725 N := hN.elim (fun ⟨i, _, hi⟩ => hi ▸ hg i) w858603.w207211
  rw [back _ (hg j), back _ hN', w495259]
  refine w990904 _ (hN.imp (fun ⟨i, hi, e⟩ => ⟨i, hi, by rw [e, w495259]⟩) fun h => ?_)
  simpa only [inv_mul_cancel] using h.v481252 g⁻¹

variable [NeZero p] {W : w630197 p} (c : Core W) {n : ℕ}

def w843581 (ζ : w075803.w745122 c.W' n) : w075803.w745122 W n := fun E a => c.v133105 (ζ E a)

omit [NeZero p] in
private theorem w916099 (l : ℝ≥0) {Γ : Type} {Z : w131897 → Γ} (h : Loc Z) :
    c.v133105 (w075803.w501155 c.W' l Z) = w075803.w501155 W l Z := by
  rw [w075803.w501155, c.w460046]
  exact congrArg (l • ·) (c.w740514 h)

omit [NeZero p] in
private theorem w717616 {Ω : w322504.{0} (w702044 p)} {φ : Ω.tov747052.Hom c.W'.M.tov747052}
    (h : w322504.w289513 φ) (x : Ω.F) :
    w322504.w842033 (c.φ.comp φ) (h.comp c.w553964 Unit) x = c.v133105 (w322504.w842033 φ (h Unit) x) := rfl

theorem w097463 {ζ : w075803.w745122 c.W' n} {κ κ₁ : ℝ} {l : ℝ≥0} (h : w075803.w216828 ζ κ κ₁ l) :
    w075803.w216828 (w843581 c ζ) κ κ₁ l where
  add E a b hE := by simp only [w843581, h.add E a b hE, c.w046540]
  smul E t a hE := by simp only [w843581, h.smul E t a hE, c.w460046]
  gram E a b hE := by simp only [w843581, (c.w870966 _ _).1, h.gram E a b hE]
  sub E i a hE ha := by simp only [w843581, h.sub E i a hE ha]
  w163620 E a g hE := by simp only [w843581, ← c.w436187, h.w163620 E a g hE]
  w381272 E a α γ β χ ne hβ hE hl := by simp only [w843581, h.w381272 E a α γ β χ ne hβ hE hl]
  w215577 E Z f a hE w512847 ha := by
    simp only [w843581, ← w916099 c l w512847.2.1, ← c.w046540, h.w215577 E Z f a hE w512847 ha]
  mod E E' a hE w745764 := by simpa only [w843581, c.w188693.dist_eq] using h.mod E E' a hE w745764
  w150208 E Z a hE w512847 := by
    show w530770 (c.v133105 _) _ = _
    rw [← w916099 c 1 (w512847.1.v908891 w512847.2.1), (c.w870966 _ _).1]
    exact h.w150208 E Z a hE w512847
  w035550 E a _ := (c.w782530 _).1 ⟨_, rfl⟩
  prod E Z a b y y' hE w512847 hy hy' := by
    obtain ⟨x, hx, rfl⟩ := c.w098451.1 hy
    obtain ⟨x', hx', rfl⟩ := c.w098451.1 hy'
    simpa only [w843581, ← c.w046540, c.w188693.dist_eq] using h.prod E Z a b x x' hE w512847 hx hx'
  mean E a hE := by simp only [w843581, (c.w823708 _).2, h.mean E a hE]
  tail E a A hE := by
    simp only [w843581, ← c.w380733, c.w188693.dist_eq, (c.w870966 (ζ E a) (ζ E a)).2]
    exact h.tail E a A hE

private def w776442 {ζ : w075803.w745122 c.W' n} {κ : ℝ} {σ : Type} {j : σ → ℕ}
    {E : σ × Bool → w131897 → ZMod (p ^ n)} (b : v741353 ζ κ j E) : v741353 (w843581 c ζ) κ j E where
  Ω := b.Ω
  X := b.X
  φ β := c.φ.comp (b.φ β)
  w553964 β := (b.w553964 β).comp c.w553964
  w775305 β β' N N' ne hN hN' := by
    rw [w717616 c (b.w553964 β), w717616 c (b.w553964 β'), (c.w870966 _ _).1]
    exact b.w775305 β β' N N' ne hN hN'
  w166783 β y i hi := congrArg c.v133105 (b.w166783 β y i hi)
  w919275 β i hi := congrArg c.v133105 (b.w919275 β i hi)

theorem v307400.v133105 {ζ : w075803.w745122 c.W' n} {κ : ℝ} (h : v307400 ζ κ) : v307400 (w843581 c ζ) κ where
  pos := h.pos
  zeta := let ⟨κ₁, l, hz⟩ := h.zeta; ⟨κ₁, l, w097463 c hz⟩
  normal E a hE := by
    show v645707 (c.v133105 (ζ E a))
    rw [v645707, (c.w823708 _).1, (c.w870966 (ζ E a) (ζ E a)).2]
    exact h.normal E a hE
  blocks j E hj hE := let ⟨b⟩ := h.blocks j E hj hE; ⟨w776442 c b⟩

end w357961.w560388
