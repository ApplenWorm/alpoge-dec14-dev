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
  rw [w225675, ← w322504.w608777 φ h, (w483992 φ h).dist_eq, w225675]

theorem w017938 {x : Ω.F} : v645707 (w842033 φ h x) ↔ v645707 x := by
  rw [v645707, v645707, w322504.w186187, w134785]

theorem Cone.w842033 {gen : Set Ω.F} {w941395 : Set M.F} (e : ∀ y ∈ gen, w842033 φ h y ∈ w941395) {y : Ω.F} (hy : Cone gen y) :
    Cone w941395 (w842033 φ h y) := by
  induction hy with
  | gen hy => exact .gen (e _ hy)
  | zero => rw [w322504.w608777]; exact .zero
  | box _ _ a b => rw [w322504.w127528]; exact .box a b
  | smul c _ a => rw [w322504.w919229]; exact .smul c a

theorem w409114 (a b c : Ω.F) :
    (fun v => w842033 φ h (w741632 a b c v)) = w741632 (w842033 φ h a) (w842033 φ h b) (w842033 φ h c) := by
  funext v
  simp only [w741632, apply_ite (w842033 φ h)]

theorem w607673 {N : Finset (OnePoint (w702044 p))} {z z' : OnePoint (w702044 p) → Ω.F}
    (e : v090231 p N (fun v => w842033 φ h (z v)) = v090231 p N fun v => w842033 φ h (z' v)) : v090231 p N z = v090231 p N z' :=
  w904492.w628217.w028829 _ _ fun s => (w483992 φ h).injective <| by
    rw [w865830, w865830, ← w761758, ← w761758, ← w865830, ← w865830, e]

omit [Fact p.Prime] in
theorem w550323 {s : Set (w617383 p m)} (hs : s.Finite) : w480725 (Submodule.span _ s : w943200 p m) :=
  .inl (Submodule.fg_span hs)

omit [Fact p.Prime] in
theorem w274813 (g : w234091 p m) (s : ZMod (p ^ (m + 1))) : w480725 (w788448 g s) := w550323 (Set.toFinite _)

variable {κ : ℝ} {w183258 : w943200 p m → Ω.F} {ζ : w943200 p m → M.F} (e : ∀ N, w480725 N → w842033 φ h (w183258 N) = ζ N)
include e

theorem w199202.pull (mass : Ω.v296260 = M.v296260) (z : w199202 m κ ζ) : w199202 m κ w183258 where
  mass := mass.trans z.mass
  pos := z.pos
  bot := (w483992 φ h).injective (by rw [e _ (.inl Submodule.fg_bot), z.bot, w322504.w608777])
  top := (w483992 φ h).injective (by rw [e _ (.inr w529565), z.top, w322504.w608777])
  mod N N' a b := (w483992 φ h).injective <| by
    rw [w322504.w127528, w322504.w127528, e _ a, e _ b, e _ (a.v479243 b), e _ (a.v467638 b), z.mod N N' a b]
  w361286 N N' a b := by rw [← w322504.w314965 φ h, e _ (.inl a), e _ (.inl b), z.w361286 N N' a b]
  w107468 N N' a b := by rw [← w322504.w314965 φ h, e _ (.inl a), e _ (.inr b), z.w107468 N N' a b]
  w871252 N N' a b := by rw [← w322504.w314965 φ h, e _ (.inr a), e _ (.inr b), z.w871252 N N' a b]

theorem w935898 (g : w234091 p m) {y : Ω.F} (hy : Cone (w183258 '' {N | v265048 g N}) y) :
    Cone (ζ '' {N | v265048 g N}) (w842033 φ h y) :=
  hy.w842033 φ h (by rintro _ ⟨N, hN, rfl⟩; exact ⟨N, hN, (e N hN.w207211).symm⟩)

theorem w760996.pull (mass : Ω.v296260 = M.v296260) (z : w760996 m κ ζ) : w760996 m κ w183258 where
  tow199202 := z.tow199202.pull φ h e mass
  flat g :=
    { zero := .zero
      smul := fun a _ hx => .smul a hx
      box := fun _ hx _ hy => .box hx hy
      add := fun x hx y hy w hw => by
        rw [← w322504.w314965 φ h, ← w322504.w314965 φ h w x, ← w322504.w314965 φ h w y, w322504.w127528]
        exact (z.flat g).add _ (w935898 φ h e g hx) _ (w935898 φ h e g hy) _ (w935898 φ h e g hw) }
  normal g y hy := (w017938 φ h).1 (z.normal g _ (w935898 φ h e g hy))
  base g := by
    refine w607673 φ h ?_
    rw [w409114, w409114, e _ (w274813 g 0), e _ (w274813 g 1), e _ (w550323 (Set.finite_singleton _)),
      e _ (w550323 (Set.finite_singleton _)), e _ (w550323 (Set.finite_singleton _))]
    exact z.base g
  w445052 g s := by
    refine (w483992 φ h).injective ?_
    rw [← w761758, w409114, w322504.w127528, e _ (w274813 g _), e _ (w274813 g _),
      e _ (w550323 (Set.finite_singleton _)), e _ (w550323 (Set.finite_singleton _)),
      e _ (w550323 (Set.toFinite _))]
    exact z.w445052 g s

end w357961.w560388
