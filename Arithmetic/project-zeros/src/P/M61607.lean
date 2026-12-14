module
public import P.M12741
public import P.M69934

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w080701 w322504
variable {p m : ℕ} [Fact p.Prime] {Ω M : w322504.{0} (w702044 p)} (φ : Ω.tov747052.Hom M.tov747052)
  (h : ∀ A : Ω.Sub Unit, w553964 (M := M) (φ.app Unit A) = w553964 A)

theorem w134785 (x : Ω.F) : w225675 (w842033 φ h x) = w225675 x := by
  rw [w225675, w225675, ← (w483992 φ h).dist_eq x 0, w322504.w608777]

theorem w017938 {x : Ω.F} : v645707 (w842033 φ h x) ↔ v645707 x := by
  rw [v645707, v645707, w322504.w186187, w134785]

theorem Cone.w842033 {gen : Set Ω.F} {w941395 : Set M.F} (e : ∀ y ∈ gen, w842033 φ h y ∈ w941395)
    {y : Ω.F} (hy : Cone gen y) : Cone w941395 (w842033 φ h y) := by
  induction hy with
  | gen hg => exact .gen (e _ hg)
  | zero => exact w322504.w608777 φ h ▸ .zero
  | box _ _ ih ih' => exact w322504.w127528 φ h _ _ ▸ .box ih ih'
  | smul c _ ih => exact w322504.w919229 φ h c _ ▸ .smul c ih

theorem w409114 (a b c : Ω.F) :
    (fun v => w842033 φ h (w741632 a b c v)) = w741632 (w842033 φ h a) (w842033 φ h b) (w842033 φ h c) := by
  ext1 v; unfold w741632; split_ifs <;> rfl

theorem w607673 {N : Finset (OnePoint (w702044 p))} {z z' : OnePoint (w702044 p) → Ω.F}
    (e : v090231 p N (fun v => w842033 φ h (z v)) = v090231 p N fun v => w842033 φ h (z' v)) :
    v090231 p N z = v090231 p N z' := by
  refine w904492.w628217.w028829 _ _ fun s => (w483992 φ h).injective ?_
  simpa only [w865830, w761758] using congrArg (w904492.w628217.v892529 · s) e

omit [Fact p.Prime] in
theorem w550323 {s : Set (w617383 p m)} (hs : s.Finite) : w480725 (Submodule.span _ s : w943200 p m) :=
  Or.inl (Submodule.fg_def.2 ⟨s, hs, rfl⟩)

omit [Fact p.Prime] in
theorem w274813 (g : w234091 p m) (s : ZMod (p ^ (m + 1))) : w480725 (w788448 g s) :=
  w550323 ((Set.finite_singleton _).insert _)

variable {κ : ℝ} {w183258 : w943200 p m → Ω.F} {ζ : w943200 p m → M.F}
  (e : ∀ N, w480725 N → w842033 φ h (w183258 N) = ζ N)
include e

private theorem w020657 {N : w943200 p m} (hN : w480725 N) {y : Ω.F} (hy : ζ N = w842033 φ h y) :
    w183258 N = y :=
  (w483992 φ h).injective ((e N hN).trans hy)

private theorem w682691 {N N' : w943200 p m} (hN : w480725 N) (hN' : w480725 N') :
    w530770 (w183258 N) (w183258 N') = w530770 (ζ N) (ζ N') := by
  rw [← e N hN, ← e N' hN', w322504.w948989]

private theorem w588122 (s : Set (w617383 p m)) [Finite s] :
    w842033 φ h (w183258 (Submodule.span _ s)) = ζ (Submodule.span _ s) :=
  e _ (w550323 (Set.toFinite s))

theorem w199202.pull (mass : Ω.v296260 = M.v296260) (z : w199202 m κ ζ) : w199202 m κ w183258 where
  mass := mass.trans z.mass
  pos := z.pos
  bot := w020657 φ h e (.inl Submodule.fg_bot) (z.bot.trans (w322504.w608777 φ h).symm)
  top := w020657 φ h e (.inr w529565) (z.top.trans (w322504.w608777 φ h).symm)
  mod N N' hN hN' := (w483992 φ h).injective <| by
    rw [w322504.w127528, w322504.w127528, e N hN, e N' hN', e _ (hN.v479243 hN'), e _ (hN.v467638 hN')]
    exact z.mod N N' hN hN'
  w361286 N N' hN hN' := (w682691 φ h e (.inl hN) (.inl hN')).trans (z.w361286 N N' hN hN')
  w107468 N C hN hC := (w682691 φ h e (.inl hN) (.inr hC)).trans (z.w107468 N C hN hC)
  w871252 C C' hC hC' := (w682691 φ h e (.inr hC) (.inr hC')).trans (z.w871252 C C' hC hC')

theorem w935898 (g : w234091 p m) {y : Ω.F} (hy : Cone (w183258 '' {N | v265048 g N}) y) :
    Cone (ζ '' {N | v265048 g N}) (w842033 φ h y) := by
  refine Cone.w842033 φ h ?_ hy
  rintro _ ⟨N, hN, rfl⟩
  exact ⟨N, hN, (e N hN.w207211).symm⟩

theorem w760996.pull (mass : Ω.v296260 = M.v296260) (z : w760996 m κ ζ) : w760996 m κ w183258 where
  tow199202 := w199202.pull φ h e mass z.tow199202
  flat g :=
    { zero := .zero
      smul a _ := .smul a
      box _ hx _ := .box hx
      add _ hx _ hy _ hw := by
        simpa only [← w322504.w127528, w322504.w948989] using (z.flat g).add _
          (w935898 φ h e g hx) _ (w935898 φ h e g hy) _ (w935898 φ h e g hw) }
  normal g y hy := (w017938 φ h).1 (z.normal g _ (w935898 φ h e g hy))
  base g := w607673 φ h <| by
    simpa only [w409114, w788448, w588122 φ h e] using z.base g
  w445052 g s := (w483992 φ h).injective <| by
    simpa only [← w761758, w409114, w322504.w127528, w788448, w588122 φ h e] using
      z.w445052 g s

end w357961.w560388
